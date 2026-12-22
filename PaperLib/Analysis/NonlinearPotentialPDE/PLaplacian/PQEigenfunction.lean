/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.AsymptoticRayleigh
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakToViscosity

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.W1p.Convex
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Variational `(p, q)`-Eigenfunctions and Existence of Nonnegative Minimizers

This module develops the nonlinear `(p, q)`-eigenvalue problem
`-Δ_p u = Λ_{p,q}(Ω) ‖u‖_{L^q(Ω)}^{p - q} |u|^{q - 2} u` in `W^{1,p}_0(Ω, m)` under standard
Lean axioms:

1. The reaction nonlinearity `pqReaction`, the weak eigenfunction predicate `IsPQEigenfunction`,
   the exact energy identity `∫_Ω ‖∇u‖^p dm = Λ_{p,q}(Ω) ‖u‖_{L^q(Ω)}^p`, uniform Morrey `L^∞` and
   Hölder estimates, general `liminf`-Lipschitz pre-compactness as `p_k → ∞`, and the unit
   `L^{q_k}`-normalized `p_k, q_k → ∞` specialization yielding a globally `λ_{1,∞}(Ω)`-Lipschitz
   limit with `L^∞`-norm `1`.
2. Direct-method existence of nonnegative `L^q`-normalized minimizers attaining `Λ_{p,q}(Ω)` in
   the supercritical regime `finrank ℝ E < p < ∞`, `1 < q < ∞`, together with their Euler–Lagrange
   weak PDE `IsPQEigenfunction`.

## Main declarations

* `PaperLib.PDE.pqReaction`, `PaperLib.PDE.pqReaction_def`, `PaperLib.PDE.pqReaction_zero`,
  `PaperLib.PDE.pqReaction_neg`, `PaperLib.PDE.pqReaction_of_nonneg`,
  `PaperLib.PDE.pqReaction_smul_of_nonneg`, `PaperLib.PDE.continuous_pqReaction`,
  `PaperLib.PDE.pqReaction_mul_self`.
* `PaperLib.PDE.IsPQEigenfunction`, `PaperLib.PDE.isPQEigenfunction_iff`,
  `PaperLib.PDE.IsPQEigenfunction.ne_zero`,
  `PaperLib.PDE.IsPQEigenfunction.isWeakPLaplaceSolOn`, `PaperLib.PDE.isPQEigenfunction_neg_iff`.
* `PaperLib.PDE.pqEigenfunction_energy_eq_of_memLp`, `PaperLib.PDE.pqEigenfunction_energy_eq`,
  `PaperLib.PDE.pqEigenfunction_norm_gradient_eq`, `PaperLib.PDE.pqEigenfunction_morrey_bounds`,
  `PaperLib.PDE.pqEigenfunction_subseq_lipschitz_limit`,
  `PaperLib.PDE.pqEigenfunction_subseq_lipschitz_limit_of_norm_eq_one`.
* `PaperLib.PDE.exists_nonneg_pqEigenfunction`.

## References

* P. Juutinen, P. Lindqvist, and J. J. Manfredi, *The ∞-eigenvalue problem*,
  Arch. Ration. Mech. Anal. 148 (1999), 89–105, doi:10.1007/s002050050157.
* P. Juutinen, P. Lindqvist, and J. J. Manfredi, *On the equivalence of viscosity solutions and
  weak solutions for a quasi-linear equation*, SIAM J. Math. Anal. 33 (2001), 699–717,
  doi:10.1137/s0036141000372179.
* P. Lindqvist, *Notes on the Stationary p-Laplace Equation*, SpringerBriefs in Mathematics,
  Springer, 2019, doi:10.1007/978-3-030-14501-9.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2011, doi:10.1007/978-0-387-70914-7.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace PaperLib.PDE

/-! ### 1. `(p, q)`-Reaction Nonlinearity, Eigenfunctions, Energy Identity, and Morrey Bounds -/

section ReactionAndDefs

/-- The `(p, q)`-eigenvalue reaction nonlinearity
`g(s) = lam * uNorm ^ (p - q) * |s| ^ (q - 2) * s`. -/
def pqReaction (lam uNorm p q s : ℝ) : ℝ :=
  lam * uNorm ^ (p - q) * |s| ^ (q - 2) * s

/-- Definitional unfolding of `pqReaction`. -/
theorem pqReaction_def (lam uNorm p q s : ℝ) :
    pqReaction lam uNorm p q s = lam * uNorm ^ (p - q) * |s| ^ (q - 2) * s := by rfl

@[simp, grind =]
theorem pqReaction_zero (lam uNorm p q : ℝ) : pqReaction lam uNorm p q 0 = 0 := by
  simp [pqReaction_def]

@[simp, grind =]
theorem pqReaction_neg (lam uNorm p q s : ℝ) :
    pqReaction lam uNorm p q (-s) = -pqReaction lam uNorm p q s := by
  simp [pqReaction_def]

/-- For `1 < q` and `0 ≤ s`, `pqReaction lam uNorm p q s = lam * uNorm ^ (p - q) * s ^ (q - 1)`. -/
theorem pqReaction_of_nonneg {lam uNorm p q s : ℝ} (hq : 1 < q) (hs : 0 ≤ s) :
    pqReaction lam uNorm p q s = lam * uNorm ^ (p - q) * s ^ (q - 1) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [pqReaction_def, Real.zero_rpow (sub_pos.mpr hq).ne']
  · rw [pqReaction_def, abs_of_pos hs_pos, mul_assoc, ← Real.rpow_add_one hs_pos.ne']
    congr 2; ring

/-- Homogeneity of degree `p - 1` of `pqReaction` under simultaneous nonnegative scaling of
`(uNorm, s)` for `1 < p`. -/
theorem pqReaction_smul_of_nonneg {lam uNorm p q c : ℝ} (hp : 1 < p)
    (hc : 0 ≤ c) (hu : 0 ≤ uNorm) (s : ℝ) :
    pqReaction lam (c * uNorm) p q (c * s) = c ^ (p - 1) * pqReaction lam uNorm p q s := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [Real.zero_rpow (sub_pos.mpr hp).ne']
  · rw [pqReaction_def, pqReaction_def, Real.mul_rpow hc_pos.le hu, abs_mul,
      abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg s)]
    have hc_pow : c ^ (p - q) * c ^ (q - 2) * c = c ^ (p - 1) := by
      rw [← Real.rpow_add hc_pos, ← Real.rpow_add_one hc_pos.ne']; congr 1; ring
    rw [← hc_pow]; ring

/-- Continuity of `s ↦ pqReaction lam uNorm p q s` on `ℝ` for `1 < q`. -/
theorem continuous_pqReaction {lam uNorm p q : ℝ} (hq : 1 < q) :
    Continuous (pqReaction lam uNorm p q) := by
  rw [show pqReaction lam uNorm p q = fun s : ℝ ↦ (lam * uNorm ^ (p - q)) * pLaplaceVec q s from
    funext fun s ↦ by simp [pqReaction_def, pLaplaceVec_def, Real.norm_eq_abs, mul_assoc]]
  exact continuous_const.mul (continuous_pLaplaceVec (E := ℝ) hq)

/-- Multiplying `pqReaction lam uNorm p q s` by `s` yields `lam * uNorm ^ (p - q) * |s| ^ q` for
`1 < q`. -/
theorem pqReaction_mul_self {lam uNorm p q s : ℝ} (hq : 1 < q) :
    pqReaction lam uNorm p q s * s = lam * uNorm ^ (p - q) * |s| ^ q := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Real.zero_rpow (zero_lt_one.trans hq).ne']
  · have h1 : |s| ^ (q - 2) * (s * s) = |s| ^ q := by
      rw [← sq, ← sq_abs, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hs), sub_add_cancel]
    rw [pqReaction_def, show lam * uNorm ^ (p - q) * |s| ^ (q - 2) * s * s =
      lam * uNorm ^ (p - q) * (|s| ^ (q - 2) * (s * s)) by ring, h1]

end ReactionAndDefs

section EigenfunctionPredicate

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- A nonzero function `u ∈ W^{1,p}_0(Ω, m)` is a weak `(p, q)`-eigenfunction associated with
`Λ_{p,q}(Ω)` if it solves `-Δ_p u = Λ_{p,q}(Ω) ‖u‖_{L^q(Ω)}^{p - q} |u|^{q - 2} u` weakly on `Ω`. -/
def IsPQEigenfunction (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] (u : W1p0 m Ω p) : Prop :=
  u ≠ 0 ∧ IsWeakPLaplaceSolOn m Ω p
    (pqReaction (pqFirstEigenvalue m Ω p q)
      (eLpNorm (W1p.value (u : W1p m Ω p)) q (m.restrict Ω)).toReal p.toReal q.toReal)
    (u : W1p m Ω p)

section API

variable {m : Measure E} [m.IsAddHaarMeasure] {Ω : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
  {u : W1p0 m Ω p}

/-- Definitional characterization of `IsPQEigenfunction`. -/
@[grind =]
theorem isPQEigenfunction_iff :
    IsPQEigenfunction m Ω p q u ↔
      u ≠ 0 ∧ IsWeakPLaplaceSolOn m Ω p
        (pqReaction (pqFirstEigenvalue m Ω p q)
          (eLpNorm (W1p.value (u : W1p m Ω p)) q (m.restrict Ω)).toReal p.toReal q.toReal)
        (u : W1p m Ω p) := by rfl

/-- Every `(p, q)`-eigenfunction is nonzero. -/
theorem IsPQEigenfunction.ne_zero (hu : IsPQEigenfunction m Ω p q u) : u ≠ 0 := hu.1

/-- Every `(p, q)`-eigenfunction is a weak solution of the `(p, q)`-eigenvalue PDE. -/
theorem IsPQEigenfunction.isWeakPLaplaceSolOn (hu : IsPQEigenfunction m Ω p q u) :
    IsWeakPLaplaceSolOn m Ω p
      (pqReaction (pqFirstEigenvalue m Ω p q)
        (eLpNorm (W1p.value (u : W1p m Ω p)) q (m.restrict Ω)).toReal p.toReal q.toReal)
      (u : W1p m Ω p) := hu.2

/-- Negation invariance: `-u` is a `(p, q)`-eigenfunction if and only if `u` is. -/
theorem isPQEigenfunction_neg_iff :
    IsPQEigenfunction m Ω p q (-u) ↔ IsPQEigenfunction m Ω p q u := by
  have hnorm : eLpNorm (W1p.value ((-u : W1p0 m Ω p) : W1p m Ω p)) q (m.restrict Ω) =
      eLpNorm (W1p.value (u : W1p m Ω p)) q (m.restrict Ω) := by
    change eLpNorm (W1p.value (-(u : W1p m Ω p))) q (m.restrict Ω) = _
    rw [eLpNorm_congr_ae (W1p.value_neg_ae (u : W1p m Ω p)), eLpNorm_neg]
  rw [isPQEigenfunction_iff, isPQEigenfunction_iff, neg_ne_zero, hnorm]
  refine and_congr_right fun _ ↦ ?_
  change IsWeakPLaplaceSolOn m Ω p _ (-(u : W1p m Ω p)) ↔ _
  rw [isWeakPLaplaceSolOn_neg_iff, neg_neg, show (fun s ↦ -pqReaction (pqFirstEigenvalue m Ω p q)
    (eLpNorm (W1p.value (u : W1p m Ω p)) q (m.restrict Ω)).toReal p.toReal q.toReal (-s)) =
    pqReaction (pqFirstEigenvalue m Ω p q)
      (eLpNorm (W1p.value (u : W1p m Ω p)) q (m.restrict Ω)).toReal p.toReal q.toReal from
    funext fun s ↦ by simp]

end API

end EigenfunctionPredicate

section EnergyAndMorrey

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]

/-- On a bounded open set `Ω` with `finrank ℝ E < p`, every `u ∈ W^{1,p}_0(Ω, m)` belongs to
`L^q(Ω, m)` for every `q : ℝ≥0∞`. -/
private lemma memLp_value_of_supercritical {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : (finrank ℝ E : ℝ≥0) < p)
    (u : W1p0 m Ω (p : ℝ≥0∞)) (q : ℝ≥0∞) :
    MemLp (W1p.value (u : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω) := by
  have : IsFiniteMeasure (m.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨B, hB⟩ := (hΩ.isCompact_closure.image_of_continuousOn
    (continuous_abs.comp (W1p0.continuous_morreyRep hp u)).continuousOn).bddAbove
  refine MemLp.of_bound (Lp.aestronglyMeasurable _) B ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    W1p0.value_ae_eq_morreyRep hp u] with x hx hval
  rw [hval, Real.norm_eq_abs]; exact hB ⟨x, subset_closure hx, rfl⟩

/-- **Energy identity (general `MemLp` form)**: if `1 < p < ∞`, `1 < q < ∞`, `u ∈ W^{1,p}_0(Ω, m)`
with `u ∈ L^q(Ω, m)` solves `-Δ_p u = lam ‖u‖_{L^q(Ω)}^{p - q} |u|^{q - 2} u` weakly, then
`∫_Ω ‖∇u‖^p dm = lam * ‖u‖_{L^q(Ω)}^p`. -/
theorem pqEigenfunction_energy_eq_of_memLp {Ω : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞) {lam : ℝ}
    {u : W1p0 m Ω p} (hmem : MemLp (W1p.value (u : W1p m Ω p)) q (m.restrict Ω))
    (hsol : IsWeakPLaplaceSolOn m Ω p
      (pqReaction lam (eLpNorm (W1p.value (u : W1p m Ω p)) q (m.restrict Ω)).toReal
        p.toReal q.toReal) (u : W1p m Ω p)) :
    ∫ x in Ω, ‖W1p.gradient (u : W1p m Ω p) x‖ ^ p.toReal ∂m =
      lam * (eLpNorm (W1p.value (u : W1p m Ω p)) q (m.restrict Ω)).toReal ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hq_gt : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq1
  set uNorm : ℝ := (eLpNorm (W1p.value (u : W1p m Ω p)) q (m.restrict Ω)).toReal
  have htest := isWeakPLaplaceSolOn_iff.mp hsol u
  rw [pLaplacePairing_self hp1 hp_top,
    ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.gradient (u : W1p m Ω p))] at htest
  rw [htest, integral_congr_ae (Eventually.of_forall fun _ ↦ pqReaction_mul_self hq_gt),
    integral_const_mul]
  have hint_q : ∫ x in Ω, |W1p.value (u : W1p m Ω p) x| ^ q.toReal ∂m = uNorm ^ q.toReal := by
    let _ : Fact (1 ≤ q) := ⟨hq1.le⟩
    set vq := hmem.toLp (W1p.value (u : W1p m Ω p))
    have hvq : ‖vq‖ = uNorm := by rw [Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp]
    rw [← hvq, ← Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top vq]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun _ hx ↦ by
      dsimp only; rw [hx, Real.norm_eq_abs])
  rw [hint_q]
  rcases eq_or_lt_of_le (show 0 ≤ uNorm from ENNReal.toReal_nonneg) with h0 | hpos
  · rw [← h0, Real.zero_rpow (zero_lt_one.trans hq_gt).ne', mul_zero,
      Real.zero_rpow (ENNReal.toReal_pos hp0 hp_top).ne', mul_zero]
  · rw [mul_assoc, ← Real.rpow_add hpos, sub_add_cancel]

/-- **Energy identity in the supercritical regime**: on a bounded open set `Ω` with
`finrank ℝ E < p < ∞` and `1 < q < ∞`, any weak solution `u ∈ W^{1,p}_0(Ω, m)` of
`-Δ_p u = lam ‖u‖_{L^q(Ω)}^{p - q} |u|^{q - 2} u` satisfies
`∫_Ω ‖∇u‖^p dm = lam * ‖u‖_{L^q(Ω)}^p`. -/
theorem pqEigenfunction_energy_eq [Nontrivial E] {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : (finrank ℝ E : ℝ≥0) < p)
    {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞) {lam : ℝ} {u : W1p0 m Ω (p : ℝ≥0∞)}
    (hsol : IsWeakPLaplaceSolOn m Ω (p : ℝ≥0∞)
      (pqReaction lam (eLpNorm (W1p.value (u : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω)).toReal
        (p : ℝ) q.toReal) (u : W1p m Ω (p : ℝ≥0∞))) :
    ∫ x in Ω, ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞)) x‖ ^ (p : ℝ) ∂m =
      lam * (eLpNorm (W1p.value (u : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω)).toReal ^ (p : ℝ) := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by
    exact_mod_cast (show (1 : ℝ≥0) ≤ (finrank ℝ E : ℝ≥0) by
      exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))).trans_lt hp
  simpa only [ENNReal.coe_toReal] using
    pqEigenfunction_energy_eq_of_memLp hp1 ENNReal.coe_ne_top hq1 hq_top
      (memLp_value_of_supercritical hΩ hp u q) (by simpa only [ENNReal.coe_toReal] using hsol)

/-- **Gradient `L^p`-norm identity**: under the hypotheses of `pqEigenfunction_energy_eq` with
`0 ≤ lam`, `‖∇u‖_{L^p(Ω)} = lam ^ (1 / p) * ‖u‖_{L^q(Ω)}`. -/
theorem pqEigenfunction_norm_gradient_eq [Nontrivial E] {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : (finrank ℝ E : ℝ≥0) < p)
    {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞) {lam : ℝ} (hlam : 0 ≤ lam)
    {u : W1p0 m Ω (p : ℝ≥0∞)}
    (hsol : IsWeakPLaplaceSolOn m Ω (p : ℝ≥0∞)
      (pqReaction lam (eLpNorm (W1p.value (u : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω)).toReal
        (p : ℝ) q.toReal) (u : W1p m Ω (p : ℝ≥0∞))) :
    ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞))‖ =
      lam ^ (1 / (p : ℝ)) *
        (eLpNorm (W1p.value (u : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω)).toReal := by
  have hp_pos_nn : (0 : ℝ≥0) < p := zero_le.trans_lt hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos_nn
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp_pos_nn.ne'
  have hnorm_pow : ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞))‖ ^ (p : ℝ) =
      lam * (eLpNorm (W1p.value (u : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω)).toReal ^ (p : ℝ) := by
    simpa only [ENNReal.coe_toReal] using
      (Lp.integral_norm_rpow_eq_norm_rpow hp0 ENNReal.coe_ne_top _).symm.trans
        (pqEigenfunction_energy_eq hΩ hp hq1 hq_top hsol)
  rw [← Real.rpow_rpow_inv (norm_nonneg (W1p.gradient (u : W1p m Ω (p : ℝ≥0∞)))) hp_pos.ne',
    hnorm_pow, Real.mul_rpow hlam (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    Real.rpow_rpow_inv ENNReal.toReal_nonneg hp_pos.ne', one_div]

/-- **Uniform Morrey `L^∞` and Hölder estimates for `(p, q)`-eigenfunctions**: for `n < p₀ ≤ p < ∞`,
`1 < q < ∞`, and bounded open `Ω`, every weak solution `u ∈ W^{1,p}_0(Ω, m)` of the
`(p, q)`-eigenvalue equation satisfies `p`-uniform `L^∞` and Morrey Hölder bounds controlled by
`Λ_{p,q}(Ω)^{1/p} ‖u‖_{L^q(Ω)}`. -/
theorem pqEigenfunction_morrey_bounds [Nontrivial E] {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {p₀ p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp₀ : (finrank ℝ E : ℝ≥0) < p₀) (hp₀p : p₀ ≤ p)
    {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞) {u : W1p0 m Ω (p : ℝ≥0∞)}
    (hsol : IsWeakPLaplaceSolOn m Ω (p : ℝ≥0∞)
      (pqReaction (pqFirstEigenvalue m Ω (p : ℝ≥0∞) q)
        (eLpNorm (W1p.value (u : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω)).toReal
        (p : ℝ) q.toReal) (u : W1p m Ω (p : ℝ≥0∞))) :
    (∀ x : E, |W1p0.morreyRep (hp₀.trans_le hp₀p) u x| ≤
      (morreyUniformConst E m p₀ : ℝ) * max 1 (Metric.diam (Ω : Set E)) *
        pqFirstEigenvalue m Ω (p : ℝ≥0∞) q ^ (1 / (p : ℝ)) *
        (eLpNorm (W1p.value (u : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω)).toReal) ∧
    (∀ x y : E,
      |W1p0.morreyRep (hp₀.trans_le hp₀p) u x - W1p0.morreyRep (hp₀.trans_le hp₀p) u y| ≤
        (morreyConst E m p : ℝ) *
          pqFirstEigenvalue m Ω (p : ℝ≥0∞) q ^ (1 / (p : ℝ)) *
          (eLpNorm (W1p.value (u : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω)).toReal *
          ‖x - y‖ ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ))) ∧
    (∀ x y : E,
      |W1p0.morreyRep (hp₀.trans_le hp₀p) u x - W1p0.morreyRep (hp₀.trans_le hp₀p) u y| ≤
        (morreyUniformConst E m p₀ : ℝ) *
          pqFirstEigenvalue m Ω (p : ℝ≥0∞) q ^ (1 / (p : ℝ)) *
          (eLpNorm (W1p.value (u : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω)).toReal *
          ‖x - y‖ ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ))) := by
  have hp := hp₀.trans_le hp₀p
  have hgrad := pqEigenfunction_norm_gradient_eq hΩ hp hq1 hq_top
    (pqFirstEigenvalue_nonneg m Ω (p : ℝ≥0∞) q) hsol
  have hC : (morreyConst E m p : ℝ) ≤ (morreyUniformConst E m p₀ : ℝ) := by
    exact_mod_cast morreyConst_le_morreyUniformConst (m := m) hp₀ hp₀p
  have h2 : ∀ x y : E,
      |W1p0.morreyRep hp u x - W1p0.morreyRep hp u y| ≤
        (morreyConst E m p : ℝ) * pqFirstEigenvalue m Ω (p : ℝ≥0∞) q ^ (1 / (p : ℝ)) *
          (eLpNorm (W1p.value (u : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω)).toReal *
          ‖x - y‖ ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ)) := fun x y ↦ by
    have h := W1p0.abs_morreyRep_sub_le hp u x y; rw [hgrad] at h; linarith
  refine ⟨fun x ↦ ?_, h2, fun x y ↦ (h2 x y).trans ?_⟩
  · have h1 := W1p0.abs_morreyRep_le_uniform_diam hp₀ hp₀p hΩ u x; rw [hgrad] at h1; linarith
  · have hnn1 : 0 ≤ pqFirstEigenvalue m Ω (p : ℝ≥0∞) q ^ (1 / (p : ℝ)) :=
      Real.rpow_nonneg (pqFirstEigenvalue_nonneg m Ω _ _) _
    have hnn2 : 0 ≤ (eLpNorm (W1p.value (u : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω)).toReal :=
      ENNReal.toReal_nonneg
    have hnn3 : 0 ≤ ‖x - y‖ ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ)) :=
      Real.rpow_nonneg (norm_nonneg _) _
    gcongr

/-- **Lipschitz pre-compactness for sequences of `(p_k, q_k)`-eigenfunctions**: on a bounded open
set `Ω`, any sequence `u_k ∈ W^{1,p_k}_0(Ω, m)` of weak `(p_k, q_k)`-eigenfunctions with
`n < p₀ ≤ p_k → ∞`, `1 < q_k < ∞`, and uniformly bounded `Λ_{p_k, q_k}(Ω)^{1/p_k} ‖u_k‖_{L^{q_k}}`
admits a subsequence whose Morrey representatives converge uniformly on `closure Ω` (and on all
of `E`) to a globally Lipschitz function vanishing outside `Ω`, with exact Lipschitz constant at
most `liminf_{k → ∞} (Λ_{p_k, q_k}(Ω)^{1/p_k} ‖u_k‖_{L^{q_k}(Ω)})`. -/
theorem pqEigenfunction_subseq_lipschitz_limit [Nontrivial E] {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E)) {p₀ : ℝ≥0} (hp₀ : (finrank ℝ E : ℝ≥0) < p₀)
    {ps : ℕ → ℝ≥0} [∀ k, Fact (1 ≤ (ps k : ℝ≥0∞))]
    (hps_ge : ∀ k, p₀ ≤ ps k) (hps_top : Tendsto (fun k ↦ (ps k : ℝ)) atTop atTop)
    {qs : ℕ → ℝ≥0∞} (hqs1 : ∀ k, 1 < qs k) (hqs_top : ∀ k, qs k ≠ ∞)
    (us : ∀ k, W1p0 m Ω (ps k : ℝ≥0∞))
    (hsol : ∀ k, IsWeakPLaplaceSolOn m Ω (ps k : ℝ≥0∞)
      (pqReaction (pqFirstEigenvalue m Ω (ps k : ℝ≥0∞) (qs k))
        (eLpNorm (W1p.value (us k : W1p m Ω (ps k : ℝ≥0∞))) (qs k) (m.restrict Ω)).toReal
        (ps k : ℝ) (qs k).toReal)
      (us k : W1p m Ω (ps k : ℝ≥0∞)))
    {M : ℝ} (hM : ∀ k, pqFirstEigenvalue m Ω (ps k : ℝ≥0∞) (qs k) ^ (1 / (ps k : ℝ)) *
      (eLpNorm (W1p.value (us k : W1p m Ω (ps k : ℝ≥0∞))) (qs k) (m.restrict Ω)).toReal ≤ M) :
    ∃ (φ : ℕ → ℕ) (u_lim : E → ℝ), StrictMono φ ∧
      (∀ x ∉ (Ω : Set E), u_lim x = 0) ∧
      Continuous u_lim ∧
      TendstoUniformlyOn
        (fun j ↦ W1p0.morreyRep (hp₀.trans_le (hps_ge (φ j))) (us (φ j)))
        u_lim atTop (closure (Ω : Set E)) ∧
      TendstoUniformly
        (fun j ↦ W1p0.morreyRep (hp₀.trans_le (hps_ge (φ j))) (us (φ j)))
        u_lim atTop ∧
      LipschitzWith
        (Real.toNNReal (Filter.liminf (fun k ↦
          pqFirstEigenvalue m Ω (ps k : ℝ≥0∞) (qs k) ^ (1 / (ps k : ℝ)) *
            (eLpNorm (W1p.value (us k : W1p m Ω (ps k : ℝ≥0∞))) (qs k) (m.restrict Ω)).toReal)
          atTop))
        u_lim := by
  have hgrad : ∀ k, ‖W1p.gradient (us k : W1p m Ω (ps k : ℝ≥0∞))‖ =
      pqFirstEigenvalue m Ω (ps k : ℝ≥0∞) (qs k) ^ (1 / (ps k : ℝ)) *
        (eLpNorm (W1p.value (us k : W1p m Ω (ps k : ℝ≥0∞))) (qs k) (m.restrict Ω)).toReal :=
    fun k ↦ pqEigenfunction_norm_gradient_eq hΩ (hp₀.trans_le (hps_ge k)) (hqs1 k) (hqs_top k)
      (pqFirstEigenvalue_nonneg m Ω _ _) (hsol k)
  simpa only [hgrad] using
    W1p0.exists_subseq_tendstoUniformlyOn_lipschitz_exact (m := m) hΩ hp₀ hps_ge hps_top us
      (fun k ↦ (hgrad k).le.trans (hM k))

/-- **Normalized asymptotic Lipschitz pre-compactness for `(p_k, q_k)`-eigenfunctions**: on a
bounded nonempty open set `Ω`, along any sequences of finite exponents `p_k, q_k → ∞` with
`finrank ℝ E < p_k` and `1 < q_k`, any sequence of unit `L^{q_k}`-normalized weak
`(p_k, q_k)`-eigenfunctions `u_k ∈ W^{1,p_k}_0(Ω, m)` admits a subsequence whose Morrey
representatives converge uniformly on `closure Ω` (and on all of `E`) to a globally
`λ_{1,∞}(Ω)`-Lipschitz function `u_lim : E → ℝ` vanishing outside `Ω` with
`sSup ((fun x ↦ |u_lim x|) '' Ω) = 1`. -/
theorem pqEigenfunction_subseq_lipschitz_limit_of_norm_eq_one [Nontrivial E] {Ω : Opens E}
    (hΩ_ne : (Ω : Set E).Nonempty) (hΩ_bdd : IsBounded (Ω : Set E))
    {ps : ℕ → ℝ≥0} [∀ k, Fact (1 ≤ (ps k : ℝ≥0∞))]
    (hps_gt : ∀ k, (finrank ℝ E : ℝ≥0) < ps k)
    (hps_top : Tendsto (fun k ↦ (ps k : ℝ)) atTop atTop)
    {qs : ℕ → ℝ≥0∞} (hqs1 : ∀ k, 1 < qs k) (hqs_top : ∀ k, qs k ≠ ∞)
    (hqs_top_real : Tendsto (fun k ↦ (qs k).toReal) atTop atTop)
    (us : ∀ k, W1p0 m Ω (ps k : ℝ≥0∞))
    (hnorm : ∀ k, eLpNorm (W1p.value (us k : W1p m Ω (ps k : ℝ≥0∞))) (qs k) (m.restrict Ω) = 1)
    (hsol : ∀ k, IsWeakPLaplaceSolOn m Ω (ps k : ℝ≥0∞)
      (pqReaction (pqFirstEigenvalue m Ω (ps k : ℝ≥0∞) (qs k))
        (eLpNorm (W1p.value (us k : W1p m Ω (ps k : ℝ≥0∞))) (qs k) (m.restrict Ω)).toReal
        (ps k : ℝ) (qs k).toReal)
      (us k : W1p m Ω (ps k : ℝ≥0∞))) :
    ∃ (φ : ℕ → ℕ) (u_lim : E → ℝ), StrictMono φ ∧
      (∀ x ∉ (Ω : Set E), u_lim x = 0) ∧
      Continuous u_lim ∧
      TendstoUniformlyOn
        (fun j ↦ W1p0.morreyRep (hps_gt (φ j)) (us (φ j)))
        u_lim atTop (closure (Ω : Set E)) ∧
      TendstoUniformly
        (fun j ↦ W1p0.morreyRep (hps_gt (φ j)) (us (φ j)))
        u_lim atTop ∧
      LipschitzWith (Real.toNNReal (infinityFirstEigenvalue (Ω : Set E))) u_lim ∧
      sSup ((fun x ↦ |u_lim x|) '' (Ω : Set E)) = 1 := by
  have hlam_lim : Tendsto (fun k ↦ pqFirstEigenvalue m Ω (ps k : ℝ≥0∞) (qs k) ^ (1 / (ps k : ℝ)))
      atTop (𝓝 (infinityFirstEigenvalue (Ω : Set E))) := by
    simpa only [ENNReal.coe_toReal] using
      tendsto_pqFirstEigenvalue_rpow_seq (m := m) hΩ_ne hΩ_bdd
        (ps := fun k ↦ (ps k : ℝ≥0∞)) (qs := qs) (fun _ ↦ ENNReal.coe_ne_top)
        (fun k ↦ (hqs1 k).le) hqs_top (by simpa only [ENNReal.coe_toReal] using hps_top)
        hqs_top_real
  set p₀ : ℝ≥0 := (finrank ℝ E : ℝ≥0) + 1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((hps_top.eventually (eventually_ge_atTop (p₀ : ℝ))).and
      (hlam_lim.eventually (Iio_mem_nhds (lt_add_one (infinityFirstEigenvalue (Ω : Set E))))))
  let ps' : ℕ → ℝ≥0 := fun k ↦ ps (k + N₀)
  let qs' : ℕ → ℝ≥0∞ := fun k ↦ qs (k + N₀)
  let us' : ∀ k, W1p0 m Ω (ps' k : ℝ≥0∞) := fun k ↦ us (k + N₀)
  have hps'_ge : ∀ k, p₀ ≤ ps' k := fun k ↦ by
    exact_mod_cast (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1
  have hM' : ∀ k, pqFirstEigenvalue m Ω (ps' k : ℝ≥0∞) (qs' k) ^ (1 / (ps' k : ℝ)) *
      (eLpNorm (W1p.value (us' k : W1p m Ω (ps' k : ℝ≥0∞))) (qs' k) (m.restrict Ω)).toReal ≤
      infinityFirstEigenvalue (Ω : Set E) + 1 := fun k ↦ by
    rw [hnorm (k + N₀), ENNReal.toReal_one, mul_one]
    exact (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2.le
  obtain ⟨φ', u_lim, hφ'_mono, hu_zero, hu_cont, hu_unif_cl, hu_unif, hu_lip⟩ :=
    pqEigenfunction_subseq_lipschitz_limit (m := m) hΩ_bdd (lt_add_one _) hps'_ge
      (hps_top.comp (tendsto_add_atTop_nat N₀)) (fun k ↦ hqs1 (k + N₀))
      (fun k ↦ hqs_top (k + N₀)) us' (fun k ↦ hsol (k + N₀)) hM'
  let φ : ℕ → ℕ := fun j ↦ φ' j + N₀
  have hφ_mono : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hφ'_mono hab) N₀
  rw [show Filter.liminf (fun k ↦
      pqFirstEigenvalue m Ω (ps' k : ℝ≥0∞) (qs' k) ^ (1 / (ps' k : ℝ)) *
        (eLpNorm (W1p.value (us' k : W1p m Ω (ps' k : ℝ≥0∞))) (qs' k) (m.restrict Ω)).toReal)
      atTop = infinityFirstEigenvalue (Ω : Set E) by
    simpa only [ps', qs', us', hnorm, ENNReal.toReal_one, mul_one, Function.comp_def] using
      (hlam_lim.comp (tendsto_add_atTop_nat N₀)).liminf_eq] at hu_lip
  have hu_sup : sSup ((fun x ↦ |u_lim x|) '' (Ω : Set E)) = 1 :=
    sSup_eq_one_of_tendstoUniformlyOn_norm_eq_one (m := m) hΩ_bdd hΩ_ne
      (qs := fun j ↦ qs (φ j)) (fun j ↦ (hqs1 (φ j)).le) (fun j ↦ hqs_top (φ j))
      (hqs_top_real.comp hφ_mono.tendsto_atTop)
      (fun j ↦ (W1p0.continuous_morreyRep (hps_gt (φ j)) (us (φ j))).continuousOn)
      (fun j ↦ by
        rw [← eLpNorm_congr_ae (W1p0.value_ae_eq_morreyRep (hps_gt (φ j)) (us (φ j)))]
        exact hnorm (φ j))
      hu_unif_cl
  exact ⟨φ, u_lim, hφ_mono, hu_zero, hu_cont, hu_unif_cl, hu_unif, hu_lip, hu_sup⟩

end EnergyAndMorrey

/-! ### 2. Direct-Method Existence of Nonnegative Normalized `(p, q)`-Minimizers -/

section MinimizerExistence

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]

/-- Absolute value `|u| = u⁺ + (-u)⁺` inside `W^{1,p}_0(Ω, m)` for `1 ≤ p < ∞`. -/
private def w1p0Abs {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (u : W1p0 m Ω p) : W1p0 m Ω p :=
  ⟨W1p.posPart hp_top (u : W1p m Ω p) + W1p.posPart hp_top (-(u : W1p m Ω p)),
    Submodule.add_mem _ (W1p.posPart_mem_w1p0Submodule hp_top u.property)
      (W1p.posPart_mem_w1p0Submodule hp_top (Submodule.neg_mem _ u.property))⟩

private lemma value_w1p0Abs_ae {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (u : W1p0 m Ω p) :
    (W1p.value (w1p0Abs hp_top u : W1p m Ω p) : E → ℝ) =ᵐ[m.restrict Ω]
      fun x ↦ |W1p.value (u : W1p m Ω p) x| := by
  filter_upwards [W1p.value_add_ae (W1p.posPart hp_top (u : W1p m Ω p))
      (W1p.posPart hp_top (-(u : W1p m Ω p))),
    W1p.value_posPart hp_top (u : W1p m Ω p) ▸ Lp.coeFn_posPart (W1p.value (u : W1p m Ω p)),
    W1p.value_posPart hp_top (-(u : W1p m Ω p)) ▸ Lp.coeFn_posPart (W1p.value (-(u : W1p m Ω p))),
    W1p.value_neg_ae (u : W1p m Ω p)] with x hadd hp1 hn1 hneg
  change W1p.value (W1p.posPart hp_top (u : W1p m Ω p) +
    W1p.posPart hp_top (-(u : W1p m Ω p))) x = _
  rw [hadd, Pi.add_apply, hp1, hn1, hneg, Pi.neg_apply]
  rcases le_total 0 (W1p.value (u : W1p m Ω p) x) with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_add, abs_of_nonpos hx]

private lemma integral_norm_gradient_w1p0Abs_le {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (u : W1p0 m Ω p) :
    ∫ x in Ω, ‖W1p.gradient (w1p0Abs hp_top u : W1p m Ω p) x‖ ^ p.toReal ∂m ≤
      ∫ x in Ω, ‖W1p.gradient (u : W1p m Ω p) x‖ ^ p.toReal ∂m := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hgrad_add : (W1p.gradient (w1p0Abs hp_top u : W1p m Ω p) : E → E) =ᵐ[m.restrict Ω]
      (W1p.gradient (W1p.posPart hp_top (u : W1p m Ω p)) : E → E) +
        (W1p.gradient (W1p.posPart hp_top (-(u : W1p m Ω p))) : E → E) :=
    W1p.gradient_add_ae (W1p.posPart hp_top (u : W1p m Ω p))
      (W1p.posPart hp_top (-(u : W1p m Ω p)))
  refine integral_mono_ae ((Lp.memLp _).integrable_norm_rpow hp0 hp_top)
    ((Lp.memLp _).integrable_norm_rpow hp0 hp_top) ?_
  filter_upwards [hgrad_add, W1p.gradient_posPart_ae hp_top (u : W1p m Ω p),
    W1p.gradient_posPart_ae hp_top (-(u : W1p m Ω p)),
    W1p.value_neg_ae (u : W1p m Ω p), W1p.gradient_neg_ae (u : W1p m Ω p)] with
    x hadd hp1 hn1 hvneg hgneg
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ ENNReal.toReal_nonneg
  rw [hadd, Pi.add_apply, hp1, hn1]
  rcases lt_trichotomy (W1p.value (u : W1p m Ω p) x) 0 with hlt | heq | hgt
  · rw [indicator_of_notMem (not_lt.mpr hlt.le),
      indicator_of_mem (show 0 < W1p.value (-(u : W1p m Ω p)) x by
        rw [hvneg, Pi.neg_apply]; exact neg_pos.mpr hlt),
      zero_add, hgneg, Pi.neg_apply, norm_neg]
  · rw [indicator_of_notMem (show ¬ 0 < W1p.value (u : W1p m Ω p) x by rw [heq]; exact lt_irrefl 0),
      indicator_of_notMem (show ¬ 0 < W1p.value (-(u : W1p m Ω p)) x by
        rw [hvneg, Pi.neg_apply, heq, neg_zero]; exact lt_irrefl 0),
      add_zero, norm_zero]
    exact norm_nonneg _
  · rw [indicator_of_mem hgt,
      indicator_of_notMem (show ¬ 0 < W1p.value (-(u : W1p m Ω p)) x by
        rw [hvneg, Pi.neg_apply]; exact not_lt.mpr (neg_nonpos.mpr hgt.le)),
      add_zero]

private lemma morreyRep_w1p0Abs_nonneg {Ω : Opens E} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (finrank ℝ E : ℝ≥0) < p) (u : W1p0 m Ω (p : ℝ≥0∞)) (x : E) :
    0 ≤ W1p0.morreyRep hp (w1p0Abs ENNReal.coe_ne_top u) x := by
  by_cases hx : x ∈ (Ω : Set E)
  · by_contra hneg; push Not at hneg
    have hpos_m := (Ω.isOpen.inter ((W1p0.continuous_morreyRep hp
      (w1p0Abs ENNReal.coe_ne_top u)).isOpen_preimage _ isOpen_Iio)).measure_pos m ⟨x, hx, hneg⟩
    have hae_nn : ∀ᵐ y ∂m.restrict Ω,
        0 ≤ W1p0.morreyRep hp (w1p0Abs ENNReal.coe_ne_top u) y := by
      filter_upwards [W1p0.value_ae_eq_morreyRep hp (w1p0Abs ENNReal.coe_ne_top u),
        value_w1p0Abs_ae ENNReal.coe_ne_top u] with y h1 h2
      rw [← h1, h2]; exact abs_nonneg _
    rw [ae_restrict_iff' Ω.isOpen.measurableSet] at hae_nn
    exact hpos_m.ne' (measure_mono_null (t := {y | ¬(y ∈ (Ω : Set E) →
      0 ≤ W1p0.morreyRep hp (w1p0Abs ENNReal.coe_ne_top u) y)})
      (fun _ hy h ↦ not_le.mpr hy.2 (h hy.1)) (ae_iff.1 hae_nn))
  · rw [W1p0.morreyRep_eq_zero_of_notMem hp _ hx]

/-- Existence of a unit-`L^q`-norm element in `W^{1,p}_0(Ω, m)` on a bounded nonempty open set. -/
private lemma exists_w1p0_eLpNorm_eq_one [Nontrivial E] {Ω : Opens E}
    (hΩ_ne : (Ω : Set E).Nonempty) (hΩ_bdd : IsBounded (Ω : Set E))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hq0 : q ≠ 0) :
    ∃ u : W1p0 m Ω p, eLpNorm (W1p.value (u : W1p m Ω p)) q (m.restrict Ω) = 1 := by
  let b := boundaryDistW1p0 (m := m) (Ω := Ω) (p := p) hp_top hΩ_bdd
  have hb_eLp : eLpNorm (W1p.value (b : W1p m Ω p)) q (m.restrict Ω) =
      eLpNorm (Metric.boundaryDist (Ω : Set E)) q (m.restrict Ω) :=
    eLpNorm_congr_ae (value_boundaryDistW1p0_ae hp_top hΩ_bdd)
  have : IsFiniteMeasure (m.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ_bdd.measure_lt_top.ne
  have hb_fin : eLpNorm (W1p.value (b : W1p m Ω p)) q (m.restrict Ω) < ∞ :=
    hb_eLp ▸ (MemLp.of_bound (Metric.continuous_boundaryDist _).aestronglyMeasurable
      (domainInradius (Ω : Set E)) ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (Metric.boundaryDist_nonneg _ x)]
        exact boundaryDist_le_domainInradius hΩ_bdd hx)).eLpNorm_lt_top
  have hb_pos : 0 < eLpNorm (W1p.value (b : W1p m Ω p)) q (m.restrict Ω) := by
    rw [hb_eLp, pos_iff_ne_zero]; intro h0
    have hcompl : ((Ω : Set E)ᶜ).Nonempty := by
      obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : E)).mp hΩ_bdd
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      refine ⟨((max R 0 + 1) / ‖v‖) • v, fun hm ↦ ?_⟩
      have hmem := mem_closedBall_zero_iff.mp (hR hm)
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity) (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)] at hmem
      linarith [le_max_left R 0]
    have hnebot : NeBot (ae (m.restrict (Ω : Set E))) := ae_neBot.mpr fun hmr ↦
      (Ω.isOpen.measure_pos m hΩ_ne).ne' (by simpa using congrArg (fun μ : Measure E ↦ μ univ) hmr)
    obtain ⟨_, hx0, hxpos⟩ := (((eLpNorm_eq_zero_iff hq0).1 h0).and
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ ↦
        Metric.boundaryDist_pos_of_isOpen Ω.isOpen hcompl)).exists
    exact hxpos.ne' hx0
  set c : ℝ := (eLpNorm (W1p.value (b : W1p m Ω p)) q (m.restrict Ω)).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hb_pos.ne' hb_fin.ne
  refine ⟨c⁻¹ • b, ?_⟩
  rw [Submodule.coe_smul_of_tower, eLpNorm_congr_ae (W1p.value_smul_ae c⁻¹ (b : W1p m Ω p)),
    eLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hc_pos.le),
    ← ENNReal.ofReal_toReal hb_fin.ne, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le),
    inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one]

/-- Euler–Lagrange first variation: any `L^q`-normalized minimizer `u ∈ W^{1,p}_0(Ω, m)` of
`pqFirstEigenvalue m Ω p q` (`finrank ℝ E < p < ∞`, `1 < q < ∞`) is a weak
`(p, q)`-eigenfunction. -/
private lemma isPQEigenfunction_of_minimizer [Nontrivial E] {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E)) {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (finrank ℝ E : ℝ≥0) < p) {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {u : W1p0 m Ω (p : ℝ≥0∞)}
    (hu_norm : eLpNorm (W1p.value (u : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω) = 1)
    (hu_energy : ∫ x in Ω, ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞)) x‖ ^ (p : ℝ) ∂m =
      pqFirstEigenvalue m Ω (p : ℝ≥0∞) q) :
    IsPQEigenfunction m Ω (p : ℝ≥0∞) q u := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by
    exact_mod_cast (show (1 : ℝ≥0) ≤ (finrank ℝ E : ℝ≥0) by
      exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))).trans_lt hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (zero_le.trans_lt hp)
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hq_gt : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq1
  have hq_pos : 0 < q.toReal := zero_lt_one.trans hq_gt
  have : IsFiniteMeasure (m.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hu_ne : u ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have hval0 : W1p.value (u : W1p m Ω (p : ℝ≥0∞)) = 0 := by
      rw [h0, ZeroMemClass.coe_zero, map_zero]
    have := hu_norm
    rwa [hval0, eLpNorm_congr_ae (Lp.coeFn_zero ℝ (p : ℝ≥0∞) (m.restrict Ω)),
      eLpNorm_zero] at this
  rw [isPQEigenfunction_iff]
  refine ⟨hu_ne, isWeakPLaplaceSolOn_iff.mpr fun η ↦ ?_⟩
  set lam : ℝ := pqFirstEigenvalue m Ω (p : ℝ≥0∞) q
  set u_c : E → ℝ := W1p0.morreyRep hp u
  set η_c : E → ℝ := W1p0.morreyRep hp η
  obtain ⟨B₁, hB₁⟩ := (hΩ.isCompact_closure.image_of_continuousOn
    (continuous_abs.comp (W1p0.continuous_morreyRep hp u)).continuousOn).bddAbove
  obtain ⟨B₂, hB₂⟩ := (hΩ.isCompact_closure.image_of_continuousOn
    (continuous_abs.comp (W1p0.continuous_morreyRep hp η)).continuousOn).bddAbove
  set M : ℝ := max B₁ 0 + max B₂ 0
  let F : ℝ → E → ℝ := fun t x ↦ |u_c x + t * η_c x| ^ q.toReal / q.toReal
  let F' : ℝ → E → ℝ := fun t x ↦
    |u_c x + t * η_c x| ^ (q.toReal - 2) * (u_c x + t * η_c x) * η_c x
  let G : ℝ → ℝ := fun t ↦ ∫ x in Ω, F t x ∂m
  have hG_deriv : HasDerivAt G (∫ x in Ω, F' 0 x ∂m) 0 := by
    have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (m.restrict Ω) :=
      Eventually.of_forall fun t ↦
        ((((W1p0.continuous_morreyRep hp u).add (continuous_const.mul
          (W1p0.continuous_morreyRep hp η))).abs).rpow_const
          fun _ ↦ Or.inr hq_pos.le).div_const q.toReal |>.aestronglyMeasurable
    have hF_int : Integrable (F 0) (m.restrict Ω) := by
      refine Integrable.of_bound hF_meas.self_of_nhds (M ^ q.toReal / q.toReal) ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have h1 : |u_c x| ≤ M := (hB₁ ⟨x, subset_closure hx, rfl⟩).trans
        ((le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _)))
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hq_pos.le)]
      simpa only [zero_mul, add_zero] using div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) h1 hq_pos.le) hq_pos.le
    have hF'_cont : Continuous (F' 0) := by
      rw [show F' 0 = fun x ↦ pLaplaceVec q.toReal (u_c x) * η_c x from funext fun x ↦ by
        simp [F', pLaplaceVec_def, Real.norm_eq_abs]]
      exact ((continuous_pLaplaceVec (E := ℝ) hq_gt).comp (W1p0.continuous_morreyRep hp u)).mul
        (W1p0.continuous_morreyRep hp η)
    have hbound : ∀ᵐ x ∂m.restrict Ω, ∀ t ∈ ball (0 : ℝ) 1,
        ‖F' t x‖ ≤ M ^ (q.toReal - 1) * max B₂ 0 := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx t ht
      have ht_le : |t| ≤ 1 := (mem_ball_zero_iff.mp ht).le
      have hx1 : |u_c x| ≤ max B₁ 0 := (hB₁ ⟨x, subset_closure hx, rfl⟩).trans (le_max_left _ _)
      have hx2 : |η_c x| ≤ max B₂ 0 := (hB₂ ⟨x, subset_closure hx, rfl⟩).trans (le_max_left _ _)
      have hsum : |u_c x + t * η_c x| ≤ M :=
        (abs_add_le _ _).trans (by rw [abs_mul]; dsimp only [M]; nlinarith [abs_nonneg (η_c x)])
      have hnp : ‖|u_c x + t * η_c x| ^ (q.toReal - 2) * (u_c x + t * η_c x)‖ =
          |u_c x + t * η_c x| ^ (q.toReal - 1) := by
        simpa [pLaplaceVec_def, Real.norm_eq_abs] using
          norm_pLaplaceVec (E := ℝ) hq_gt (u_c x + t * η_c x)
      rw [show F' t x = (|u_c x + t * η_c x| ^ (q.toReal - 2) * (u_c x + t * η_c x)) * η_c x
          from rfl, norm_mul, hnp, Real.norm_eq_abs]
      exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hsum (sub_pos.mpr hq_gt).le) hx2
        (abs_nonneg _) (Real.rpow_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) _)
    have hdiff : ∀ᵐ x ∂m.restrict Ω, ∀ t ∈ ball (0 : ℝ) 1, HasDerivAt (F · x) (F' t x) t :=
      Eventually.of_forall fun x t _ ↦ by
        have hderiv : HasDerivAt (fun s : ℝ ↦ |s| ^ q.toReal / q.toReal)
            (|u_c x + t * η_c x| ^ (q.toReal - 2) * (u_c x + t * η_c x)) (u_c x + t * η_c x) := by
          refine (((hasFDerivAt_norm_rpow (E := ℝ) (u_c x + t * η_c x) hq_gt).hasDerivAt).div_const
            q.toReal |>.congr_of_eventuallyEq
            (Eventually.of_forall fun s ↦ by simp [Real.norm_eq_abs])).congr_deriv ?_
          simp only [smul_apply, innerSL_apply_apply, RCLike.inner_apply, conj_trivial, one_mul,
            Real.norm_eq_abs, smul_eq_mul]; field_simp [hq_pos.ne']
        have hlin : HasDerivAt (fun s : ℝ ↦ u_c x + s * η_c x) (η_c x) t := by
          simpa only [one_mul, id_eq] using ((hasDerivAt_id t).mul_const (η_c x)).const_add (u_c x)
        exact hderiv.comp t hlin
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds (0 : ℝ) zero_lt_one)
      hF_meas hF_int hF'_cont.aestronglyMeasurable hbound (integrable_const _) hdiff).2
  have hG_eq_norm : ∀ t : ℝ, q.toReal * G t =
      (eLpNorm (W1p.value ((u + t • η : W1p0 m Ω (p : ℝ≥0∞)) : W1p m Ω (p : ℝ≥0∞)))
        q (m.restrict Ω)).toReal ^ q.toReal := fun t ↦ by
    have hmem_t := memLp_value_of_supercritical hΩ hp (u + t • η) q
    let _ : Fact (1 ≤ q) := ⟨hq1.le⟩
    set vt := hmem_t.toLp (W1p.value ((u + t • η : W1p0 m Ω (p : ℝ≥0∞)) : W1p m Ω (p : ℝ≥0∞)))
    have hvt : ‖vt‖ = (eLpNorm (W1p.value
        ((u + t • η : W1p0 m Ω (p : ℝ≥0∞)) : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω)).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae hmem_t.coeFn_toLp]
    rw [← hvt, ← Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top vt]
    dsimp only [G, F]; rw [integral_div, mul_div_cancel₀ _ hq_pos.ne']
    refine integral_congr_ae ?_
    filter_upwards [W1p0.value_ae_eq_morreyRep hp (u + t • η), hmem_t.coeFn_toLp] with x h1 h2
    rw [h2, h1, W1p0.morreyRep_add, W1p0.morreyRep_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs]
  have hG0 : q.toReal * G 0 = 1 := by
    simpa only [zero_smul, add_zero, hu_norm, ENNReal.toReal_one, Real.one_rpow] using hG_eq_norm 0
  let Φ : ℝ → ℝ := fun t ↦
    pDirichletEnergy ((u : W1p m Ω (p : ℝ≥0∞)) + t • (η : W1p m Ω (p : ℝ≥0∞))) -
      (lam / (p : ℝ)) * (q.toReal * G t) ^ ((p : ℝ) / q.toReal)
  have hΦ0 : Φ 0 = 0 := by
    simp only [Φ, zero_smul, add_zero, hG0, Real.one_rpow, mul_one,
      pDirichletEnergy_eq_integral ENNReal.coe_ne_top, ENNReal.coe_toReal, hu_energy, sub_self]
  have hΦ_nonneg : ∀ᶠ t in 𝓝 (0 : ℝ), Φ 0 ≤ Φ t := by
    filter_upwards [(continuousAt_const.mul hG_deriv.continuousAt).eventually
      (Ioi_mem_nhds (show 0 < q.toReal * G 0 by rw [hG0]; exact zero_lt_one))] with t ht_pos
    rw [hΦ0, sub_nonneg]
    set ut : W1p0 m Ω (p : ℝ≥0∞) := u + t • η
    have hut_fin : eLpNorm (W1p.value (ut : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω) < ∞ :=
      (memLp_value_of_supercritical hΩ hp ut q).eLpNorm_lt_top
    have hut_pos : 0 < eLpNorm (W1p.value (ut : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω) := by
      rw [pos_iff_ne_zero]; intro h0
      have hEq := hG_eq_norm t
      have ht_pos' : 0 < q.toReal * G t := ht_pos
      rw [h0, ENNReal.toReal_zero, Real.zero_rpow hq_pos.ne'] at hEq; linarith
    have hray := pqFirstEigenvalue_le_of_eLpNorm_ne_zero ut hut_pos hut_fin
    simp only [ENNReal.coe_toReal] at hray
    have hray_mul := (le_div_iff₀ (Real.rpow_pos_of_pos
      (ENNReal.toReal_pos hut_pos.ne' hut_fin.ne) _)).mp hray
    rw [hG_eq_norm t, ← Real.rpow_mul ENNReal.toReal_nonneg, mul_div_cancel₀ _ hq_pos.ne',
      show pDirichletEnergy ((u : W1p m Ω (p : ℝ≥0∞)) + t • (η : W1p m Ω (p : ℝ≥0∞))) =
        (∫ x in Ω, ‖W1p.gradient (ut : W1p m Ω (p : ℝ≥0∞)) x‖ ^ (p : ℝ) ∂m) / (p : ℝ) by
        simpa only [ut, Submodule.coe_add, Submodule.coe_smul_of_tower, ENNReal.coe_toReal] using
          pDirichletEnergy_eq_integral ENNReal.coe_ne_top (ut : W1p m Ω (p : ℝ≥0∞)),
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hray_mul hp_pos.le
  have hpow_deriv : HasDerivAt (fun t ↦ (q.toReal * G t) ^ ((p : ℝ) / q.toReal))
      ((p : ℝ) * ∫ x in Ω, F' 0 x ∂m) 0 := by
    refine ((hG_deriv.const_mul q.toReal).rpow_const (p := (p : ℝ) / q.toReal)
      (Or.inl (by rw [hG0]; exact one_ne_zero))).congr_deriv ?_
    rw [hG0, Real.one_rpow, mul_one]; field_simp [hq_pos.ne']
  have hΦ_deriv : HasDerivAt Φ (pLaplacePairing (u : W1p m Ω (p : ℝ≥0∞)) (η : W1p m Ω (p : ℝ≥0∞)) -
      lam * ∫ x in Ω, F' 0 x ∂m) 0 := by
    refine ((hasDerivAt_pDirichletEnergy_line hp1 ENNReal.coe_ne_top
      (u : W1p m Ω (p : ℝ≥0∞)) (η : W1p m Ω (p : ℝ≥0∞))).sub
        (hpow_deriv.const_mul (lam / (p : ℝ)))).congr_deriv ?_
    field_simp [hp_pos.ne']
  have hzero := IsLocalMin.hasDerivAt_eq_zero hΦ_nonneg hΦ_deriv
  have hrhs_eq : lam * ∫ x in Ω, F' 0 x ∂m = ∫ x in Ω, pqReaction lam
      (eLpNorm (W1p.value (u : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω)).toReal
      ((p : ℝ≥0∞)).toReal q.toReal (W1p.value (u : W1p m Ω (p : ℝ≥0∞)) x) *
      W1p.value (η : W1p m Ω (p : ℝ≥0∞)) x ∂m := by
    rw [hu_norm, ENNReal.toReal_one, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [W1p0.value_ae_eq_morreyRep hp u, W1p0.value_ae_eq_morreyRep hp η] with x h1 h2
    simp only [F', zero_mul, add_zero, pqReaction_def, Real.one_rpow, mul_one, h1, h2]; ring
  linarith

/-- Weak sequential compactness of bounded sequences in `W^{1,p}_0(Ω, m)` for `1 < p < ∞`. -/
private lemma w1p0_weak_subseq {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) {us : ℕ → W1p0 m Ω p} (hus_bdd : IsBounded (range us)) :
    ∃ (u₀ : W1p0 m Ω p) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (W1p0 m Ω p) (us (ψ j)))
        atTop (𝓝 (toWeakSpace ℝ (W1p0 m Ω p) u₀)) := by
  have : UniformConvexSpace (Sobolev1JetLp m Ω p) := MeasureTheory.Lp.uniformConvexSpace hp1 hp_top
  have : UniformConvexSpace (W1p m Ω p) := Submodule.uniformConvexSpace _
  have : UniformConvexSpace (W1p0 m Ω p) := Submodule.uniformConvexSpace _
  have : CompleteSpace (W1p0 m Ω p) := (w1p0Submodule m Ω p).isClosed.completeSpace_coe
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p0 m Ω p)) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  exact TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hus_bdd) (fun k ↦ mem_range_self k)

omit [MeasurableSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma exists_subseq_tendstoUniformlyOn_of_holder {K : Set E} (hK : IsCompact K)
    {f : ℕ → E → ℝ} {B L α : ℝ} (hL : 0 ≤ L) (hα : 0 < α) (hf_cont : ∀ k, Continuous (f k))
    (hf_bdd : ∀ k, ∀ x ∈ K, |f k x| ≤ B)
    (hf_hol : ∀ k, ∀ x ∈ K, ∀ y ∈ K, |f k x - f k y| ≤ L * ‖x - y‖ ^ α) :
    ∃ (v : E → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ ContinuousOn v K ∧
      TendstoUniformlyOn (fun j ↦ f (σ j)) v atTop K := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let g : ℕ → (K →ᵇ ℝ) := fun k ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun x : K ↦ f k x, (hf_cont k).comp continuous_subtypeVal⟩
  have hA_in : ∀ (h : K →ᵇ ℝ) (x : K), h ∈ range g → h x ∈ Icc (-B) B := by
    rintro _ x ⟨k, rfl⟩; exact abs_le.1 (hf_bdd k x x.property)
  have hA_eqcont : Equicontinuous ((↑) : range g → K → ℝ) := fun x ↦ by
    rw [Metric.equicontinuousAt_iff_pair]; intro ε hε
    set δ : ℝ := (ε / (2 * (L + 1))) ^ (1 / α)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    refine ⟨Metric.ball x (δ / 2), Metric.ball_mem_nhds x (half_pos hδ_pos),
      fun y hy z hz ⟨_, k, rfl⟩ ↦ ?_⟩
    have hdyz : ‖(y : E) - (z : E)‖ ≤ δ := by
      have htri := (dist_triangle_right y z x).trans_lt (add_lt_add hy hz)
      rw [add_halves, Subtype.dist_eq, dist_eq_norm] at htri; exact htri.le
    have hrpow : ‖(y : E) - (z : E)‖ ^ α ≤ ε / (2 * (L + 1)) :=
      (Real.rpow_le_rpow (norm_nonneg _) hdyz hα.le).trans_eq (by
        dsimp only [δ]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne',
          Real.rpow_one])
    change dist (f k y) (f k z) < ε; rw [Real.dist_eq]
    exact ((hf_hol k y y.property z z.property).trans (mul_le_mul
        (le_add_of_nonneg_right zero_le_one) hrpow
      (Real.rpow_nonneg (norm_nonneg _) _) (by positivity))).trans_lt
      (by rw [show (L + 1) * (ε / (2 * (L + 1))) = ε / 2 by field_simp]; exact half_lt_self hε)
  obtain ⟨g_lim, _, σ, hσ_mono, hσ_lim⟩ :=
    (BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc (range g)
      hA_in hA_eqcont).tendsto_subseq (fun k ↦ subset_closure ⟨k, rfl⟩)
  let v : E → ℝ := fun x ↦ if hx : x ∈ K then g_lim ⟨x, hx⟩ else 0
  refine ⟨v, σ, hσ_mono, ?_, Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict,
      show K.domRestrict v = fun x : K ↦ g_lim x from funext fun x ↦ dite_eq_left x.property]
    exact g_lim.continuous
  · obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hσ_lim) ε hε
    refine eventually_atTop.2 ⟨N, fun j hj x hx ↦ ?_⟩
    rw [show v x = g_lim ⟨x, hx⟩ from dite_eq_left hx, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist ⟨x, hx⟩).trans_lt (hN j hj)

/-- Extract a subsequence of a gradient-bounded sequence in `W^{1,p}_0(Ω, m)`
(`finrank ℝ E < p < ∞`) converging weakly in `W^{1,p}_0(Ω, m)` and uniformly on `closure Ω` via
Morrey representatives. -/
private lemma exists_subseq_weak_and_uniform [Nontrivial E] {Ω : Opens E}
    (hΩ_bdd : IsBounded (Ω : Set E)) {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (finrank ℝ E : ℝ≥0) < p) {us : ℕ → W1p0 m Ω (p : ℝ≥0∞)} {M_grad : ℝ}
    (hgrad_le : ∀ k, ‖W1p.gradient (us k : W1p m Ω (p : ℝ≥0∞))‖ ≤ M_grad) :
    ∃ (u₀ : W1p0 m Ω (p : ℝ≥0∞)) (v : E → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (W1p0 m Ω (p : ℝ≥0∞)) (us (φ j)))
        atTop (𝓝 (toWeakSpace ℝ (W1p0 m Ω (p : ℝ≥0∞)) u₀)) ∧
      ContinuousOn v (closure (Ω : Set E)) ∧
      TendstoUniformlyOn (fun j ↦ W1p0.morreyRep hp (us (φ j))) v atTop (closure (Ω : Set E)) := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by
    exact_mod_cast (show (1 : ℝ≥0) ≤ (finrank ℝ E : ℝ≥0) by
      exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))).trans_lt hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (zero_le.trans_lt hp)
  have hM_nn : 0 ≤ M_grad := (norm_nonneg _).trans (hgrad_le 0)
  have : IsFiniteMeasure (m.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ_bdd.measure_lt_top.ne
  set B_val : ℝ := (morreyUniformConst E m p : ℝ) * max 1 (Metric.diam (Ω : Set E)) * M_grad
  have hB_nn : 0 ≤ B_val := mul_nonneg
    (mul_nonneg (NNReal.coe_nonneg _) (zero_le_one.trans (le_max_left _ _))) hM_nn
  have hus_bdd : IsBounded (range us) := by
    refine isBounded_iff_forall_norm_le.2
      ⟨(m.real (Ω : Set E)) ^ (1 / (p : ℝ)) * B_val + M_grad, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hae : ∀ᵐ x ∂m.restrict Ω, ‖W1p.value (us k : W1p m Ω (p : ℝ≥0∞)) x‖ ≤ B_val := by
      filter_upwards [W1p0.value_ae_eq_morreyRep hp (us k)] with x hx
      rw [hx, Real.norm_eq_abs]
      exact (W1p0.abs_morreyRep_le_uniform_diam hp le_rfl hΩ_bdd (us k) x).trans
        (mul_le_mul_of_nonneg_left (hgrad_le k)
          (mul_nonneg (NNReal.coe_nonneg _) (zero_le_one.trans (le_max_left _ _))))
    have hval_lp : ‖W1p.value (us k : W1p m Ω (p : ℝ≥0∞))‖ ≤
        (m.real (Ω : Set E)) ^ (1 / (p : ℝ)) * B_val := by
      have h1 := Lp.norm_le_of_ae_bound hB_nn hae
      rwa [show ((measureUnivNNReal (m.restrict (Ω : Set E)) : ℝ≥0) : ℝ) = m.real (Ω : Set E) by
        rw [← ENNReal.coe_toReal, coe_measureUnivNNReal, Measure.restrict_apply_univ,
          Measure.real_def], ENNReal.coe_toReal, ← one_div] at h1
    exact (W1p.norm_le_norm_value_add_norm_gradient (us k : W1p m Ω (p : ℝ≥0∞))).trans
      (add_le_add hval_lp (hgrad_le k))
  obtain ⟨u₀, ψ, hψ_mono, hu₀_weak⟩ := w1p0_weak_subseq hp1 ENNReal.coe_ne_top hus_bdd
  obtain ⟨v, σ, hσ_mono, hv_cont, hv_unif⟩ := exists_subseq_tendstoUniformlyOn_of_holder
    hΩ_bdd.isCompact_closure (B := B_val) (L := (morreyConst E m p : ℝ) * M_grad)
    (α := 1 - (finrank ℝ E : ℝ) / (p : ℝ)) (mul_nonneg (NNReal.coe_nonneg _) hM_nn)
    (sub_pos.mpr ((div_lt_one hp_pos).2 (by exact_mod_cast hp)))
    (fun k ↦ W1p0.continuous_morreyRep hp (us (ψ k)))
    (fun k x _ ↦ (W1p0.abs_morreyRep_le_uniform_diam hp le_rfl hΩ_bdd (us (ψ k)) x).trans
      (mul_le_mul_of_nonneg_left (hgrad_le (ψ k))
        (mul_nonneg (NNReal.coe_nonneg _) (zero_le_one.trans (le_max_left _ _)))))
    (fun k x _ y _ ↦ (W1p0.abs_morreyRep_sub_le hp (us (ψ k)) x y).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hgrad_le (ψ k)) (NNReal.coe_nonneg _))
        (Real.rpow_nonneg (norm_nonneg _) _)))
  exact ⟨u₀, v, ψ ∘ σ, hψ_mono.comp hσ_mono, hu₀_weak.comp hσ_mono.tendsto_atTop, hv_cont, hv_unif⟩

/-- If `u_j ⇀ u₀` weakly in `W^{1,p}_0(Ω, m)` and `morreyRep (u_j) → v` uniformly on `closure Ω`
with `‖u_j‖_{L^q(Ω)} = 1`, then `‖u₀‖_{L^q(Ω)} = 1`. -/
private lemma eLpNorm_eq_one_of_weak_and_uniform {Ω : Opens E}
    (hΩ_ne : (Ω : Set E).Nonempty) (hΩ_bdd : IsBounded (Ω : Set E))
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : (finrank ℝ E : ℝ≥0) < p)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ∞)
    {us : ℕ → W1p0 m Ω (p : ℝ≥0∞)} {u₀ : W1p0 m Ω (p : ℝ≥0∞)} {v : E → ℝ}
    (hweak : Tendsto (fun j ↦ toWeakSpace ℝ (W1p0 m Ω (p : ℝ≥0∞)) (us j))
      atTop (𝓝 (toWeakSpace ℝ (W1p0 m Ω (p : ℝ≥0∞)) u₀)))
    (hv_cont : ContinuousOn v (closure (Ω : Set E)))
    (hus_norm : ∀ j, eLpNorm (W1p.value (us j : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω) = 1)
    (hv_unif : TendstoUniformlyOn (fun j ↦ W1p0.morreyRep hp (us j)) v atTop
      (closure (Ω : Set E))) :
    eLpNorm (W1p.value (u₀ : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω) = 1 := by
  have : IsFiniteMeasure (m.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ_bdd.measure_lt_top.ne
  have hmem : ∀ {r : ℝ≥0∞} {g : E → ℝ}, ContinuousOn g (closure (Ω : Set E)) →
      MemLp g r (m.restrict Ω) := fun hg ↦ by
    obtain ⟨B, hB⟩ := (hΩ_bdd.isCompact_closure.image_of_continuousOn
      (continuous_abs.comp_continuousOn hg)).bddAbove
    refine MemLp.of_bound ((hg.mono subset_closure).aestronglyMeasurable
      Ω.isOpen.measurableSet) B ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs]; exact hB ⟨x, subset_closure hx, rfl⟩
  have hdiff_zero : ∀ {r : ℝ≥0∞}, 1 ≤ r → r ≠ ∞ →
      Tendsto (fun j ↦ (eLpNorm (fun x ↦ W1p0.morreyRep hp (us j) x - v x)
        r (m.restrict Ω)).toReal) atTop (𝓝 0) := fun {r} hr1 hr_top ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    set c : ℝ := max 1 ((m (Ω : Set E)).toReal ^ (1 / r.toReal))
    have hc_pos : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.1 hv_unif (ε / (2 * c))
      (by positivity)).exists_forall_of_atTop
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    have hsup : sSup ((fun x ↦ |W1p0.morreyRep hp (us j) x - v x|) '' (Ω : Set E)) ≤
        ε / (2 * c) := csSup_le (hΩ_ne.image _) fun _ ⟨x, hx, hr⟩ ↦ hr ▸ by
      have hd := (hN j hj x (subset_closure hx)).le; rwa [dist_comm, Real.dist_eq] at hd
    exact ((eLpNorm_le_mul_sSup (m := m) hΩ_bdd
      ((W1p0.continuous_morreyRep hp (us j)).continuousOn.sub hv_cont) hr1 hr_top).trans
      ((mul_le_mul_of_nonneg_left hsup (Real.rpow_nonneg ENNReal.toReal_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)))).trans_lt
      (by rw [show c * (ε / (2 * c)) = ε / 2 by field_simp]; exact half_lt_self hε)
  have hv_memLp_p : MemLp v (p : ℝ≥0∞) (m.restrict Ω) := hmem hv_cont
  let vLp := hv_memLp_p.toLp v
  have hval_weak : Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ (p : ℝ≥0∞) (m.restrict Ω))
      (W1p.value (us j : W1p m Ω (p : ℝ≥0∞)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ (p : ℝ≥0∞) (m.restrict Ω))
        (W1p.value (u₀ : W1p m Ω (p : ℝ≥0∞))))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak ⊢; intro f
    simpa only [ContinuousLinearMap.comp_apply, W1p0.valueL_apply] using
      hweak (f.comp (W1p0.valueL (mu := m) (Omega := Ω) (p := (p : ℝ≥0∞))))
  have hval_strong : Tendsto (fun j ↦ W1p.value (us j : W1p m Ω (p : ℝ≥0∞))) atTop (𝓝 vLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (hdiff_zero (Fact.out : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞)) ENNReal.coe_ne_top).congr fun j ↦ ?_
    rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (W1p.value (us j : W1p m Ω (p : ℝ≥0∞))) vLp,
      W1p0.value_ae_eq_morreyRep hp (us j), hv_memLp_p.coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hu₀_eq : W1p.value (u₀ : W1p m Ω (p : ℝ≥0∞)) = vLp :=
    (toWeakSpace ℝ (Lp ℝ (p : ℝ≥0∞) (m.restrict Ω))).injective (tendsto_nhds_unique hval_weak
      (((toWeakSpaceCLM ℝ (Lp ℝ (p : ℝ≥0∞) (m.restrict Ω))).continuous.tendsto vLp).comp
        hval_strong))
  rw [hu₀_eq, eLpNorm_congr_ae hv_memLp_p.coeFn_toLp]
  let _ : Fact (1 ≤ q) := ⟨hq1⟩
  have hmem_v : MemLp v q (m.restrict Ω) := hmem hv_cont
  have htri : ∀ j, |(eLpNorm v q (m.restrict Ω)).toReal - 1| ≤
      (eLpNorm (fun x ↦ W1p0.morreyRep hp (us j) x - v x) q (m.restrict Ω)).toReal := fun j ↦ by
    have hmem_f := hmem (r := q) (W1p0.continuous_morreyRep hp (us j)).continuousOn
    set fj := hmem_f.toLp (W1p0.morreyRep hp (us j))
    set vj := hmem_v.toLp v
    have hfj_n : ‖fj‖ = 1 := by
      rw [Lp.norm_def, eLpNorm_congr_ae hmem_f.coeFn_toLp,
        ← eLpNorm_congr_ae (W1p0.value_ae_eq_morreyRep hp (us j)), hus_norm j, ENNReal.toReal_one]
    have hsub_n : ‖fj - vj‖ =
        (eLpNorm (fun x ↦ W1p0.morreyRep hp (us j) x - v x) q (m.restrict Ω)).toReal := by
      rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub fj vj, hmem_f.coeFn_toLp, hmem_v.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [← show ‖vj‖ = (eLpNorm v q (m.restrict Ω)).toReal by
        rw [Lp.norm_def, eLpNorm_congr_ae hmem_v.coeFn_toLp],
      ← hfj_n, ← hsub_n, abs_sub_comm]
    exact abs_norm_sub_norm_le fj vj
  rw [← ENNReal.ofReal_toReal hmem_v.eLpNorm_lt_top.ne,
    sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' (hdiff_zero hq1 hq_top) htri)),
    ENNReal.ofReal_one]

/-- **Direct-method existence of nonnegative normalized `(p, q)`-minimizers**:
for any bounded nonempty open set `Ω` in a nontrivial finite-dimensional real inner product space
`E`, supercritical exponent `finrank ℝ E < p < ∞`, and `1 < q < ∞`, there exists a minimizer
`u ∈ W^{1,p}_0(Ω, m)` satisfying `‖u‖_{L^q(Ω)} = 1`, `∫_Ω ‖∇u‖^p dm = Λ_{p,q}(Ω)`,
`0 ≤ W1p0.morreyRep hp u` everywhere on `E`, and `IsPQEigenfunction m Ω p q u`. -/
theorem exists_nonneg_pqEigenfunction [Nontrivial E] {Ω : Opens E}
    (hΩ_ne : (Ω : Set E).Nonempty) (hΩ_bdd : IsBounded (Ω : Set E))
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : (finrank ℝ E : ℝ≥0) < p)
    {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞) :
    ∃ u : W1p0 m Ω (p : ℝ≥0∞),
      eLpNorm (W1p.value (u : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω) = 1 ∧
      ∫ x in Ω, ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞)) x‖ ^ (p : ℝ) ∂m =
        pqFirstEigenvalue m Ω (p : ℝ≥0∞) q ∧
      (∀ x : E, 0 ≤ W1p0.morreyRep hp u x) ∧
      IsPQEigenfunction m Ω (p : ℝ≥0∞) q u := by
  have hp_pos_nn : (0 : ℝ≥0) < p := zero_le.trans_lt hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos_nn
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp_pos_nn.ne'
  set lam : ℝ := pqFirstEigenvalue m Ω (p : ℝ≥0∞) q
  have hS_ne : { r : ℝ | ∃ u : W1p0 m Ω (p : ℝ≥0∞),
      eLpNorm (W1p.value (u : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω) = 1 ∧
      r = ∫ x in Ω, ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞)) x‖ ^
        ((p : ℝ≥0∞)).toReal ∂m }.Nonempty := by
    obtain ⟨w, hw⟩ := exists_w1p0_eLpNorm_eq_one (m := m) (p := (p : ℝ≥0∞))
      hΩ_ne hΩ_bdd ENNReal.coe_ne_top (zero_lt_one.trans hq1).ne'
    exact ⟨_, w, hw, rfl⟩
  have hmin_seq : ∀ k : ℕ, ∃ u : W1p0 m Ω (p : ℝ≥0∞),
      eLpNorm (W1p.value (u : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω) = 1 ∧
      ∫ x in Ω, ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞)) x‖ ^ (p : ℝ) ∂m <
        lam + 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hlt : pqFirstEigenvalue m Ω (p : ℝ≥0∞) q < lam + 1 / ((k : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    rw [pqFirstEigenvalue_def] at hlt
    obtain ⟨_, ⟨u, hu1, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨u, hu1, by simpa only [ENNReal.coe_toReal] using hr⟩
  choose us hus_norm hus_energy using hmin_seq
  have hgrad_bound : ∀ k, ‖W1p.gradient (us k : W1p m Ω (p : ℝ≥0∞))‖ ≤
      (lam + 1 / ((k : ℝ) + 1)) ^ (1 / (p : ℝ)) := fun k ↦ by
    rw [← Real.rpow_rpow_inv (norm_nonneg (W1p.gradient (us k : W1p m Ω (p : ℝ≥0∞)))) hp_pos.ne',
      ← one_div]
    refine Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) ?_ (by positivity)
    rw [← ENNReal.coe_toReal (r := p), ← Lp.integral_norm_rpow_eq_norm_rpow hp0 ENNReal.coe_ne_top]
    simpa only [ENNReal.coe_toReal] using (hus_energy k).le
  have hgrad_le : ∀ k, ‖W1p.gradient (us k : W1p m Ω (p : ℝ≥0∞))‖ ≤ (lam + 1) ^ (1 / (p : ℝ)) :=
    fun k ↦ (hgrad_bound k).trans (Real.rpow_le_rpow
      (by have := pqFirstEigenvalue_nonneg m Ω (p : ℝ≥0∞) q; positivity)
      (by have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
          linarith) (by positivity))
  obtain ⟨u₀, v, φ, hφ_mono, hu₀_weak', hv_cont, hv_unif⟩ :=
    exists_subseq_weak_and_uniform hΩ_bdd hp hgrad_le
  have hu₀_norm : eLpNorm (W1p.value (u₀ : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω) = 1 :=
    eLpNorm_eq_one_of_weak_and_uniform hΩ_ne hΩ_bdd hp hq1.le hq_top hu₀_weak' hv_cont
      (fun j ↦ hus_norm (φ j)) hv_unif
  have hu₀_energy_le : ∫ x in Ω, ‖W1p.gradient (u₀ : W1p m Ω (p : ℝ≥0∞)) x‖ ^ (p : ℝ) ∂m ≤ lam := by
    have hsum_lim : Tendsto (fun j : ℕ ↦ lam + 1 / ((φ j : ℝ) + 1)) atTop (𝓝 lam) := by
      simpa only [add_zero, Function.comp_def] using (tendsto_const_nhds (x := lam)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
    have hlim_rhs : Tendsto (fun j ↦ (lam + 1 / ((φ j : ℝ) + 1)) ^ (1 / (p : ℝ)))
        atTop (𝓝 (lam ^ (1 / (p : ℝ)))) :=
      ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))).tendsto lam).comp
        hsum_lim
    have hgrad_u0 : ‖W1p.gradient (u₀ : W1p m Ω (p : ℝ≥0∞))‖ ≤ lam ^ (1 / (p : ℝ)) :=
      (W1p0.norm_gradient_le_liminf_of_tendsto_toWeakSpace hu₀_weak').trans
        (hlim_rhs.liminf_eq ▸ Filter.liminf_le_liminf
          (Eventually.of_forall fun j ↦ hgrad_bound (φ j))
          ⟨0, eventually_map.2 (Eventually.of_forall fun _ ↦ norm_nonneg _)⟩
          hlim_rhs.isCoboundedUnder_ge)
    rw [← ENNReal.coe_toReal (r := p), Lp.integral_norm_rpow_eq_norm_rpow hp0 ENNReal.coe_ne_top,
      ENNReal.coe_toReal]
    exact (Real.rpow_le_rpow (norm_nonneg _) hgrad_u0 hp_pos.le).trans_eq
      (by rw [one_div, Real.rpow_inv_rpow (pqFirstEigenvalue_nonneg m Ω _ _) hp_pos.ne'])
  let u : W1p0 m Ω (p : ℝ≥0∞) := w1p0Abs ENNReal.coe_ne_top u₀
  have hu_norm : eLpNorm (W1p.value (u : W1p m Ω (p : ℝ≥0∞))) q (m.restrict Ω) = 1 := by
    rw [eLpNorm_congr_ae (value_w1p0Abs_ae ENNReal.coe_ne_top u₀),
      show (fun x ↦ |W1p.value (u₀ : W1p m Ω (p : ℝ≥0∞)) x|) =
        fun x ↦ ‖W1p.value (u₀ : W1p m Ω (p : ℝ≥0∞)) x‖ from funext fun _ ↦ rfl,
      eLpNorm_norm _ (Lp.aestronglyMeasurable _), hu₀_norm]
  have hu_energy : ∫ x in Ω, ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞)) x‖ ^ (p : ℝ) ∂m = lam := by
    have hle : ∫ x in Ω, ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞)) x‖ ^ (p : ℝ) ∂m ≤
        ∫ x in Ω, ‖W1p.gradient (u₀ : W1p m Ω (p : ℝ≥0∞)) x‖ ^ (p : ℝ) ∂m := by
      simpa only [ENNReal.coe_toReal] using integral_norm_gradient_w1p0Abs_le ENNReal.coe_ne_top u₀
    have hge := pqFirstEigenvalue_le_of_eLpNorm_ne_zero u (by rw [hu_norm]; exact zero_lt_one)
      (by rw [hu_norm]; exact ENNReal.one_lt_top)
    rw [hu_norm, ENNReal.toReal_one, ENNReal.coe_toReal, Real.one_rpow, div_one] at hge
    exact le_antisymm (hle.trans hu₀_energy_le) hge
  exact ⟨u, hu_norm, hu_energy, morreyRep_w1p0Abs_nonneg hp u₀,
    isPQEigenfunction_of_minimizer hΩ_bdd hp hq1 hq_top hu_norm hu_energy⟩

end MinimizerExistence

/-! ### 3. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/- Non-tautology witness: the zero function in `W^{1,p}_0(B(0, 1))` is never a
`(p, q)`-eigenfunction. -/
private example {p q : ℝ≥0∞} [Fact (1 ≤ p)] :
    ¬ IsPQEigenfunction (volume : Measure (EuclideanSpace ℝ (Fin 1))) unitIntervalBallR1 p q 0 :=
  fun h ↦ h.ne_zero rfl

/- Non-vacuity witness: on `unitIntervalBallR1 = B(0, 1) ⊂ EuclideanSpace ℝ (Fin 1)`, for every
supercritical finite exponent `p > 1` and `1 < q < ∞`, there exists a concrete nonnegative
`L^q`-normalized `(p, q)`-eigenfunction attaining `pqFirstEigenvalue`. -/
private example {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ≥0) < p)
    {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞) :
    ∃ u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 1))) unitIntervalBallR1 (p : ℝ≥0∞),
      eLpNorm (W1p.value (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 1))) unitIntervalBallR1
        (p : ℝ≥0∞))) q ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict
        unitIntervalBallR1) = 1 ∧
      (∀ x, 0 ≤ W1p0.morreyRep hp u x) ∧
      IsPQEigenfunction (volume : Measure (EuclideanSpace ℝ (Fin 1))) unitIntervalBallR1
        (p : ℝ≥0∞) q u := by
  have hne : (unitIntervalBallR1 : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    ⟨0, by simp [unitIntervalBallR1_def]⟩
  have hbdd : IsBounded (unitIntervalBallR1 : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [unitIntervalBallR1_def]; exact Metric.isBounded_ball
  obtain ⟨u, hnorm, _, hnn, heig⟩ := exists_nonneg_pqEigenfunction
    (m := (volume : Measure (EuclideanSpace ℝ (Fin 1)))) hne hbdd hp hq1 hq_top
  exact ⟨u, hnorm, hnn, heig⟩

end Witnesses

end PaperLib.PDE
