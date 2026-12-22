module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.InfinityEigenvalue
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.MorreyZero
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.W1p.Convex
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.TendstoExponentTop
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Asymptotic `(p, q)`-Rayleigh Quotients and Convergence to the First Infinity-Eigenvalue

This module establishes weak lower semicontinuity of norms and Sobolev gradients, continuous
exponent-lowering maps on zero-boundary Sobolev spaces `W^{1,p}_0(Ω, m)`, the exact-constant
Lipschitz regularity of uniform limits of `W^{1,p_k}_0(Ω, m)` sequences as `p_k → ∞`, the
asymptotic eigenvalue convergence `lim_{p, q → ∞} Λ_{p,q}(Ω)^{1/p} = λ_{1,∞}(Ω)`, and the
asymptotic `L^∞` unit-norm preservation for uniformly convergent `L^{q_k}`-normalized sequences.

## Main declarations

* `TauCeti.PDE.norm_le_liminf_of_tendsto_toWeakSpace`,
  `TauCeti.PDE.W1p.norm_gradient_le_liminf_of_tendsto_toWeakSpace`,
  `TauCeti.PDE.W1p0.norm_gradient_le_liminf_of_tendsto_toWeakSpace`:
  weak sequential lower semicontinuity of norms and Sobolev gradients.
* `TauCeti.PDE.W1p0.value_ofExponentLEL_ae`, `TauCeti.PDE.W1p0.gradient_ofExponentLEL_ae`,
  `TauCeti.PDE.W1p0.norm_gradient_ofExponentLEL_le`:
  value, weak-gradient, and Hölder gradient-norm corollaries for the upstream exponent-lowering
  map `TauCeti.W1p0.ofExponentLEL : W^{1,q}_0(Ω, m) →L[ℝ] W^{1,p}_0(Ω, m)` for `1 ≤ p ≤ q` on
  finite-measure domains.
* `TauCeti.PDE.W1p0.exists_subseq_tendstoUniformlyOn_lipschitz_exact`:
  sharp exact-constant Lipschitz limit for bounded-gradient sequences in `W^{1,p_k}_0(Ω, m)` as
  `p_k → ∞`, with Lipschitz constant at most `liminf ‖∇ u_k‖_{L^{p_k}(Ω)}`.
* `TauCeti.PDE.sSup_eq_one_of_tendstoUniformlyOn_norm_eq_one`:
  if `u_k` are continuous on `closure Ω` with `‖u_k‖_{L^{q_k}(Ω)} = 1`, `q_k → ∞`, and
  `u_k → v` uniformly on `closure Ω`, then `sup_{x ∈ Ω} |v x| = 1`.
* `TauCeti.PDE.infinityFirstEigenvalue_le_liminf_pqFirstEigenvalue_rpow`,
  `TauCeti.PDE.eventually_le_pqFirstEigenvalue_rpow`,
  `TauCeti.PDE.tendsto_pqFirstEigenvalue_rpow_seq`,
  `TauCeti.PDE.tendsto_pqFirstEigenvalue_rpow`,
  `TauCeti.PDE.tendsto_firstPEigenvalue_rpow_seq`:
  asymptotic lower bound and full limit `Λ_{p,q}(Ω)^{1/p} → λ_{1,∞}(Ω)` as `p, q → ∞`.
* `TauCeti.PDE.tendsto_pqFirstEigenvalue_rpow_unitIntervalBallR1`:
  non-vacuity witness showing `Λ_{p,q}(B(0, 1))^{1/p} → 1` on `unitIntervalBallR1`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Weak lower semicontinuity of norms and Sobolev gradients -/

section WeakLowerSemicontinuity

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Sequential weak lower semicontinuity of the norm**: if `u_k ⇀ u_∞` in a real seminormed
space `X`, then `‖u_∞‖ ≤ liminf_{k → ∞} ‖u_k‖`. -/
theorem norm_le_liminf_of_tendsto_toWeakSpace {u : ℕ → X} {u_lim : X}
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X u_lim))) :
    ‖u_lim‖ ≤ Filter.liminf (fun k ↦ ‖u k‖) atTop := by
  obtain ⟨g, hg_norm, hg_eval⟩ := exists_dual_vector'' ℝ u_lim
  have hg_lim : Tendsto (fun k ↦ g (u k)) atTop (𝓝 (g u_lim)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hlim) g
  have hbdd : IsBounded (range u) := hlim.isBounded_range_of_toWeakSpace
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖u k‖) :=
    IsCoboundedUnder.of_frequently_le (a := M)
      (Frequently.of_forall fun k ↦ hM (u k) (mem_range_self k))
  have hle : ∀ k, g (u k) ≤ ‖u k‖ := fun k ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ g.le_opNorm (u k)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hg_norm))
  calc
    ‖u_lim‖ = g u_lim := hg_eval.symm
    _ = Filter.liminf (fun k ↦ g (u k)) atTop := hg_lim.liminf_eq.symm
    _ ≤ Filter.liminf (fun k ↦ ‖u k‖) atTop :=
      Filter.liminf_le_liminf (Eventually.of_forall hle)
        (hg_lim.isBoundedUnder_ge)
        hcobdd

end WeakLowerSemicontinuity

section SobolevWeakLSC

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [FiniteDimensional ℝ E] in
/-- Weak convergence in `W^{1,p}(Ω, m)` implies weak lower semicontinuity of the gradient `L^p`
norm: `‖∇ u_∞‖_{L^p(Ω)} ≤ liminf_{k → ∞} ‖∇ u_k‖_{L^p(Ω)}`. -/
theorem W1p.norm_gradient_le_liminf_of_tendsto_toWeakSpace {u : ℕ → W1p m Ω p}
    {u_lim : W1p m Ω p}
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ (W1p m Ω p) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (W1p m Ω p) u_lim))) :
    ‖W1p.gradient u_lim‖ ≤ Filter.liminf (fun k ↦ ‖W1p.gradient (u k)‖) atTop := by
  have hgrad : Tendsto (fun k ↦ toWeakSpace ℝ (Lp E p (m.restrict Ω)) (W1p.gradient (u k)))
      atTop (𝓝 (toWeakSpace ℝ (Lp E p (m.restrict Ω)) (W1p.gradient u_lim))) :=
    (W1p.gradient (mu := m) (Omega := Ω) (p := p)).tendsto_toWeakSpace_comp hlim
  exact norm_le_liminf_of_tendsto_toWeakSpace hgrad

/-- Weak convergence in `W^{1,p}_0(Ω, m)` implies weak lower semicontinuity of the gradient `L^p`
norm: `‖∇ u_∞‖_{L^p(Ω)} ≤ liminf_{k → ∞} ‖∇ u_k‖_{L^p(Ω)}`. -/
theorem W1p0.norm_gradient_le_liminf_of_tendsto_toWeakSpace {u : ℕ → W1p0 m Ω p}
    {u_lim : W1p0 m Ω p}
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ (W1p0 m Ω p) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (W1p0 m Ω p) u_lim))) :
    ‖W1p.gradient (u_lim : W1p m Ω p)‖ ≤
      Filter.liminf (fun k ↦ ‖W1p.gradient (u k : W1p m Ω p)‖) atTop := by
  have hsub : Tendsto (fun k ↦ toWeakSpace ℝ (W1p m Ω p) (u k : W1p m Ω p)) atTop
      (𝓝 (toWeakSpace ℝ (W1p m Ω p) (u_lim : W1p m Ω p))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hlim ⊢
    intro ℓ
    simpa only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype] using hlim (ℓ.comp (w1p0Submodule m Ω p).toSubmodule.subtypeL)
  exact W1p.norm_gradient_le_liminf_of_tendsto_toWeakSpace hsub

end SobolevWeakLSC

/-! ### 2. Continuous exponent inclusions on `W^{1,p}(Ω, m)` and `W^{1,p}_0(Ω, m)` -/

section ExponentInclusion

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
  {Ω : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [IsFiniteMeasure (m.restrict (Ω : Set E))]

/-- Nonnegativity of `1 / p.toReal - 1 / q.toReal` when `1 ≤ p ≤ q`. -/
private lemma inv_toReal_sub_nonneg (hpq : p ≤ q) :
    0 ≤ 1 / p.toReal - 1 / q.toReal := by
  rw [sub_nonneg]
  rcases eq_or_ne q ∞ with rfl | hq_top
  · simp only [ENNReal.toReal_top, div_zero]
    positivity
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
    have hp_top : p ≠ ∞ := ne_top_of_le_ne_top hq_top hpq
    exact one_div_le_one_div_of_le (ENNReal.toReal_pos hp0 hp_top) (ENNReal.toReal_mono hq_top hpq)

/-- Lowering the exponent in `W^{1,p}_0` preserves the value almost everywhere on `Ω`. -/
theorem W1p0.value_ofExponentLEL_ae (hpq : p ≤ q) (u : W1p0 m Ω q) :
    ⇑(W1p.value (W1p0.ofExponentLEL hpq u : W1p m Ω p)) =ᵐ[m.restrict Ω]
      W1p.value (u : W1p m Ω q) := by
  rw [W1p0.coe_ofExponentLEL]
  exact EventuallyEq.of_eq (W1p.coeFn_value_ofExponentLE hpq (u : W1p m Ω q))

/-- Lowering the exponent in `W^{1,p}_0` preserves the weak gradient almost everywhere on `Ω`. -/
theorem W1p0.gradient_ofExponentLEL_ae (hpq : p ≤ q) (u : W1p0 m Ω q) :
    ⇑(W1p.gradient (W1p0.ofExponentLEL hpq u : W1p m Ω p)) =ᵐ[m.restrict Ω]
      W1p.gradient (u : W1p m Ω q) := by
  rw [W1p0.coe_ofExponentLEL]
  exact EventuallyEq.of_eq (W1p.coeFn_gradient_ofExponentLE hpq (u : W1p m Ω q))

/-- Hölder norm bound for the weak gradient under `W1p0.ofExponentLEL`:
`‖∇(ofExponentLEL hpq u)‖_{L^p(Ω)} ≤ m(Ω)^{1/p - 1/q} ‖∇ u‖_{L^q(Ω)}`. -/
theorem W1p0.norm_gradient_ofExponentLEL_le (hpq : p ≤ q) (u : W1p0 m Ω q) :
    ‖W1p.gradient (W1p0.ofExponentLEL hpq u : W1p m Ω p)‖ ≤
      (m.real (Ω : Set E)) ^ (1 / p.toReal - 1 / q.toReal) *
        ‖W1p.gradient (u : W1p m Ω q)‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hexp : 0 ≤ 1 / p.toReal - 1 / q.toReal := inv_toReal_sub_nonneg hpq
  have hm_fin : m (Ω : Set E) ≠ ∞ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (m.restrict (Ω : Set E)) univ
  have hle : eLpNorm (W1p.gradient (W1p0.ofExponentLEL hpq u : W1p m Ω p)) p (m.restrict Ω) ≤
      eLpNorm (W1p.gradient (u : W1p m Ω q)) q (m.restrict Ω) *
        (m.restrict Ω univ) ^ (1 / p.toReal - 1 / q.toReal) := by
    rw [eLpNorm_congr_ae (W1p0.gradient_ofExponentLEL_ae hpq u)]
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hpq (pos_iff_ne_zero.2 hp0)
  have hfin_rhs :
      eLpNorm (W1p.gradient (u : W1p m Ω q)) q (m.restrict Ω) *
        (m.restrict Ω univ) ^ (1 / p.toReal - 1 / q.toReal) ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _)
      (ENNReal.rpow_ne_top_of_nonneg hexp
        (by simpa only [Measure.restrict_apply_univ] using hm_fin))
  have hto := ENNReal.toReal_mono hfin_rhs hle
  rw [ENNReal.toReal_mul, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow,
    ← Lp.norm_def, ← Lp.norm_def, mul_comm] at hto
  exact hto

end ExponentInclusion

/-! ### 3. Sharp exact-constant Lipschitz limit for `W^{1,p_k}_0(Ω, m)` as `p_k → ∞` -/

/-- Uniform convergence on a set is preserved under precomposition of the index sequence by a
diverging map `g : ℕ → ℕ`. -/
private lemma tendstoUniformlyOn_comp_index {α : Type*} {f : ℕ → α → ℝ} {v : α → ℝ}
    {s : Set α} (hunif : TendstoUniformlyOn f v atTop s) {g : ℕ → ℕ}
    (hg : Tendsto g atTop atTop) :
    TendstoUniformlyOn (fun j ↦ f (g j)) v atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  exact hg.eventually (hunif ε hε)

section ExactLipschitzLimit

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]
  {m : Measure E} [m.IsAddHaarMeasure]

omit [Nontrivial E] in
/-- Weak sequential compactness of `W^{1,p}_0(Ω, m)` for `1 < p < ∞`. -/
private lemma w1p0_exists_subseq_tendsto_toWeakSpace {Ω : Opens E} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) {u : ℕ → W1p0 m Ω p}
    (hu : IsBounded (range u)) :
    ∃ (w : W1p0 m Ω p) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (W1p0 m Ω p) (u (ψ j))) atTop
        (𝓝 (toWeakSpace ℝ (W1p0 m Ω p) w)) := by
  have hucJet : UniformConvexSpace (Sobolev1JetLp m Ω p) :=
    MeasureTheory.Lp.uniformConvexSpace hp1 hp_top
  have hucW : UniformConvexSpace (W1p m Ω p) := Submodule.uniformConvexSpace _
  have huc0 : UniformConvexSpace (W1p0 m Ω p) := Submodule.uniformConvexSpace _
  have hcomp : CompleteSpace (W1p0 m Ω p) := (w1p0Submodule m Ω p).isClosed.completeSpace_coe
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p0 m Ω p)) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  exact TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hu) (fun k ↦ mem_range_self k)

omit [Nontrivial E] in
/-- On a bounded open set `Ω`, a continuous function `v` and an element `w ∈ W^{1,p}_0(Ω)`
agree a.e. on `Ω` if `u_j ∈ W^{1,p}_0(Ω)` converges weakly to `w` while continuous
representatives `f_j` of `u_j` converge uniformly on `closure Ω` to `v`. -/
private lemma value_ae_eq_of_tendsto_toWeakSpace_of_tendstoUniformlyOn {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {u : ℕ → W1p0 m Ω p} {w : W1p0 m Ω p}
    (hw : Tendsto (fun j ↦ toWeakSpace ℝ (W1p0 m Ω p) (u j)) atTop
      (𝓝 (toWeakSpace ℝ (W1p0 m Ω p) w)))
    {f : ℕ → E → ℝ} {v : E → ℝ}
    (hf_ae : ∀ j, W1p.value (u j : W1p m Ω p) =ᵐ[m.restrict Ω] f j)
    (hv_cont : ContinuousOn v (closure (Ω : Set E)))
    (hunif : TendstoUniformlyOn f v atTop (closure (Ω : Set E))) :
    W1p.value (w : W1p m Ω p) =ᵐ[m.restrict Ω] v := by
  have : IsFiniteMeasure (m.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hv_mem : MemLp v p (m.restrict Ω) := by
    obtain ⟨B, hB⟩ := (hΩ.isCompact_closure.image_of_continuousOn
      (continuous_abs.comp_continuousOn hv_cont)).bddAbove
    refine MemLp.of_bound ((hv_cont.mono subset_closure).aestronglyMeasurable
      Ω.isOpen.measurableSet) B ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hxB : |v x| ≤ B := hB ⟨x, subset_closure hx, rfl⟩
    rwa [Real.norm_eq_abs]
  let vLp : Lp ℝ p (m.restrict Ω) := hv_mem.toLp v
  have hval_weak : Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ p (m.restrict Ω))
      (W1p.value (u j : W1p m Ω p))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p (m.restrict Ω)) (W1p.value (w : W1p m Ω p)))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw ⊢
    intro ℓ
    simpa only [ContinuousLinearMap.comp_apply, W1p0.valueL_apply] using
      hw (ℓ.comp (W1p0.valueL (mu := m) (Omega := Ω) (p := p)))
  have hval_strong : Tendsto (fun j ↦ W1p.value (u j : W1p m Ω p)) atTop (𝓝 vLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hmΩ_fin : m (Ω : Set E) ≠ ∞ := hΩ.measure_lt_top.ne
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    set c : ℝ := max 1 ((m.real (Ω : Set E)) ^ (1 / p.toReal))
    have hc_pos : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.1 hunif (ε / (2 * c))
      (by positivity)).exists_forall_of_atTop
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hdiff_ae : ∀ᵐ x ∂m.restrict Ω,
        ‖(W1p.value (u j : W1p m Ω p) - vLp : Lp ℝ p (m.restrict Ω)) x‖ ≤
          ε / (2 * c) := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
        Lp.coeFn_sub (W1p.value (u j : W1p m Ω p)) vLp, hf_ae j, hv_mem.coeFn_toLp]
        with x hx hsub hfj hvj
      rw [hsub, Pi.sub_apply, hfj, hvj, ← dist_eq_norm, dist_comm]
      exact (hN j hj x (subset_closure hx)).le
    have hle_norm : ‖W1p.value (u j : W1p m Ω p) - vLp‖ ≤
        (m.real (Ω : Set E)) ^ (1 / p.toReal) * (ε / (2 * c)) := by
      have h1 := Lp.norm_le_of_ae_bound (by positivity) hdiff_ae
      have hm_eq : ((measureUnivNNReal (m.restrict (Ω : Set E)) : ℝ≥0) : ℝ) =
          m.real (Ω : Set E) := by
        rw [← ENNReal.coe_toReal, coe_measureUnivNNReal, Measure.restrict_apply_univ,
          Measure.real_def]
      rwa [hm_eq, ← one_div] at h1
    calc
      ‖W1p.value (u j : W1p m Ω p) - vLp‖
          ≤ (m.real (Ω : Set E)) ^ (1 / p.toReal) * (ε / (2 * c)) := hle_norm
      _ ≤ c * (ε / (2 * c)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have hval_weak2 : Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ p (m.restrict Ω))
      (W1p.value (u j : W1p m Ω p))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p (m.restrict Ω)) vLp)) :=
    ((toWeakSpaceCLM ℝ (Lp ℝ p (m.restrict Ω))).continuous.tendsto vLp).comp hval_strong
  have heq : W1p.value (w : W1p m Ω p) = vLp :=
    (toWeakSpace ℝ (Lp ℝ p (m.restrict Ω))).injective
      (tendsto_nhds_unique hval_weak hval_weak2)
  rw [heq]
  exact hv_mem.coeFn_toLp

omit [Nontrivial E] in
/-- If `u : W^{1,p_0}_0(Ω, m)` has continuous representative `u_c` vanishing off `Ω` and its
weak gradient satisfies `‖∇ u x‖ ≤ L` a.e. on `Ω` (with `0 ≤ L`), then `u_c` is globally
`L`-Lipschitz on `E` with exact constant `L`. -/
private lemma lipschitzWith_of_ae_norm_gradient_le {Ω : Opens E} {p₀ : ℝ≥0∞}
    [Fact (1 ≤ p₀)] {u : W1p0 m Ω p₀} {u_c : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hcont : Continuous u_c) (hzero : ∀ x ∉ (Ω : Set E), u_c x = 0)
    (hae_val : W1p.value (u : W1p m Ω p₀) =ᵐ[m.restrict Ω] u_c)
    (hae_grad : ∀ᵐ x ∂m.restrict Ω, ‖W1p.gradient (u : W1p m Ω p₀) x‖ ≤ L)
    (hΩ : IsBounded (Ω : Set E)) :
    LipschitzWith (Real.toNNReal L) u_c := by
  let g_ext : E → E := (Ω : Set E).indicator (W1p.gradient (u : W1p m Ω p₀) : E → E)
  have hu_ext_ae :
      (Ω : Set E).indicator (W1p.value (u : W1p m Ω p₀) : E → ℝ) =ᵐ[m] u_c := by
    have h1 : ∀ᵐ x ∂m, x ∈ (Ω : Set E) → W1p.value (u : W1p m Ω p₀) x = u_c x :=
      (ae_restrict_iff' Ω.isOpen.measurableSet).1 hae_val
    filter_upwards [h1] with x hx
    by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hxΩ, hx hxΩ]
    · rw [indicator_of_notMem hxΩ, hzero x hxΩ]
  have hweak_top : HasWeakFDerivOn m ⊤ u_c (fun x ↦ innerSL ℝ (g_ext x)) :=
    (W1p0.hasWeakFDerivOn_indicator (le_top : Ω ≤ ⊤) u).congr_ae
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using hu_ext_ae)
  have hu_bdd : ∃ B : ℝ, ∀ x : E, ‖u_c x‖ ≤ B := by
    obtain ⟨B, hB⟩ := (hΩ.isCompact_closure.image_of_continuousOn
      (continuous_abs.comp_continuousOn hcont.continuousOn)).bddAbove
    refine ⟨max B 0, fun x ↦ ?_⟩
    by_cases hxΩ : x ∈ (Ω : Set E)
    · have hxB : |u_c x| ≤ B := hB ⟨x, subset_closure hxΩ, rfl⟩
      exact (Real.norm_eq_abs (u_c x) ▸ hxB).trans (le_max_left _ _)
    · rw [hzero x hxΩ, norm_zero]
      exact le_max_right _ _
  obtain ⟨B, hB⟩ := hu_bdd
  have hu_memInf : MemLp u_c ∞ (m.restrict ((⊤ : Opens E) : Set E)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact memLp_top_of_bound hcont.aestronglyMeasurable B (Eventually.of_forall hB)
  have hg_ae_le : ∀ᵐ x ∂m, ‖g_ext x‖ ≤ L := by
    have h1 := (ae_restrict_iff' Ω.isOpen.measurableSet).1 hae_grad
    filter_upwards [h1] with x hx
    by_cases hxΩ : x ∈ (Ω : Set E)
    · simpa only [g_ext, indicator_of_mem hxΩ] using hx hxΩ
    · simp only [g_ext, indicator_of_notMem hxΩ, norm_zero, hL]
  have hg_meas : AEStronglyMeasurable g_ext m := by
    have h1 : AEStronglyMeasurable
        ((Ω : Set E).indicator (W1p.gradient (u : W1p m Ω p₀) : E → E)) m :=
      (aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).2
        (Lp.aestronglyMeasurable (W1p.gradient (u : W1p m Ω p₀)))
    exact h1
  have hg_memInf : MemLp g_ext ∞ (m.restrict ((⊤ : Opens E) : Set E)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact memLp_top_of_bound hg_meas L hg_ae_le
  let u_inf : W1p m ⊤ ∞ :=
    W1p.mk (hu_memInf.toLp u_c) (hg_memInf.toLp g_ext) <| by
      refine (hweak_top.congr_ae hu_memInf.coeFn_toLp.symm).congr_ae_deriv ?_
      filter_upwards [hg_memInf.coeFn_toLp] with x hx
      rw [hx]
  have hgrad_le : ‖W1p.gradient u_inf‖ ≤ L := by
    refine Lp.norm_le_of_ae_bound_top hL ?_
    have hcoe : (W1p.gradient u_inf : E → E) =ᵐ[m.restrict ((⊤ : Opens E) : Set E)]
        g_ext := by
      simpa only [u_inf, W1p.gradient_mk] using hg_memInf.coeFn_toLp
    have hg_ae_top : ∀ᵐ x ∂m.restrict ((⊤ : Opens E) : Set E), ‖g_ext x‖ ≤ L := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hg_ae_le
    filter_upwards [hcoe, hg_ae_top] with x hx hle
    rwa [hx]
  have hlip_prec : LipschitzWith ‖W1p.gradient u_inf‖₊
      (TauCeti.MeasureTheory.preciseRepresentative m (W1p.value u_inf)) :=
    W1p.lipschitzWith_preciseRepresentative u_inf
  have hprec_eq : TauCeti.MeasureTheory.preciseRepresentative m (W1p.value u_inf) = u_c := by
    refine (Continuous.ae_eq_iff_eq m hlip_prec.continuous hcont).1 ?_
    have h1 : (W1p.value u_inf : E → ℝ) =ᵐ[m]
        TauCeti.MeasureTheory.preciseRepresentative m (W1p.value u_inf) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        W1p.ae_eq_preciseRepresentative u_inf
    have h2 : (W1p.value u_inf : E → ℝ) =ᵐ[m] u_c := by
      have h2' : (W1p.value u_inf : E → ℝ) =ᵐ[m.restrict ((⊤ : Opens E) : Set E)] u_c := by
        simpa only [u_inf, W1p.value_mk] using hu_memInf.coeFn_toLp
      simpa only [Opens.coe_top, Measure.restrict_univ] using h2'
    exact h1.symm.trans h2
  rw [hprec_eq] at hlip_prec
  have hnn : ‖W1p.gradient u_inf‖₊ ≤ Real.toNNReal L := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L hL]
    exact hgrad_le
  exact hlip_prec.weaken hnn

/-- **Exact-constant Lipschitz limit for `W^{1,p_k}_0(Ω, m)` as `p_k → ∞`**: given a bounded
open set `Ω`, finite exponents `p_k → ∞` with `finrank ℝ E < p₀ ≤ p_k`, and functions
`u_k ∈ W^{1,p_k}_0(Ω, m)` with `‖∇ u_k‖_{L^{p_k}(Ω)} ≤ M` uniformly, let
`L := liminf_{k → ∞} ‖∇ u_k‖_{L^{p_k}(Ω)}`. Then there exist a strictly increasing
subsequence `φ` and a globally `L`-Lipschitz function `u_lim : E → ℝ` (exact constant `L`,
no Morrey factor) vanishing on `Ωᶜ` with `W1p0.morreyRep _ (u (φ j)) → u_lim` uniformly on
`closure Ω` and on all of `E`. -/
theorem W1p0.exists_subseq_tendstoUniformlyOn_lipschitz_exact {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E)) {p₀ : ℝ≥0} (hp₀ : (finrank ℝ E : ℝ≥0) < p₀)
    {ps : ℕ → ℝ≥0} [∀ k, Fact (1 ≤ (ps k : ℝ≥0∞))]
    (hps_ge : ∀ k, p₀ ≤ ps k) (hps_top : Tendsto (fun k ↦ (ps k : ℝ)) atTop atTop)
    (us : ∀ k, W1p0 m Ω (ps k : ℝ≥0∞)) {M : ℝ}
    (hM : ∀ k, ‖W1p.gradient (us k : W1p m Ω (ps k : ℝ≥0∞))‖ ≤ M) :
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
        (Real.toNNReal
          (Filter.liminf (fun k ↦ ‖W1p.gradient (us k : W1p m Ω (ps k : ℝ≥0∞))‖)
            atTop))
        u_lim := by
  have : IsFiniteMeasure (m.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  set L : ℝ :=
    Filter.liminf (fun k ↦ ‖W1p.gradient (us k : W1p m Ω (ps k : ℝ≥0∞))‖) atTop
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop
      (fun k ↦ ‖W1p.gradient (us k : W1p m Ω (ps k : ℝ≥0∞))‖) :=
    IsCoboundedUnder.of_frequently_le (a := M) (Frequently.of_forall hM)
  have hbdd_grad : IsBoundedUnder (· ≥ ·) atTop
      (fun k ↦ ‖W1p.gradient (us k : W1p m Ω (ps k : ℝ≥0∞))‖) :=
    ⟨0, eventually_map.2 (Eventually.of_forall fun k ↦ norm_nonneg _)⟩
  have hL_nonneg : 0 ≤ L :=
    Filter.le_liminf_of_le hcobdd (Eventually.of_forall fun k ↦ norm_nonneg _)
  have hL_le_M : L ≤ M :=
    Filter.liminf_le_of_frequently_le (Frequently.of_forall hM) hbdd_grad
  -- Step 1: Extract a subsequence `ψ` along which `‖∇(us (ψ k))‖ → L`.
  obtain ⟨ψ, hψ_mono, hψ_lim⟩ : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ ‖W1p.gradient (us (ψ k) : W1p m Ω (ps (ψ k) : ℝ≥0∞))‖)
        atTop (𝓝 L) := by
    have hfreq : ∀ n : ℕ, ∃ᶠ k in atTop,
        |‖W1p.gradient (us k : W1p m Ω (ps k : ℝ≥0∞))‖ - L| < 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h1 : ∃ᶠ k in atTop,
          ‖W1p.gradient (us k : W1p m Ω (ps k : ℝ≥0∞))‖ < L + 1 / ((n : ℝ) + 1) :=
        Filter.frequently_lt_of_liminf_lt hcobdd (by linarith)
      have h2 : ∀ᶠ k in atTop,
          L - 1 / ((n : ℝ) + 1) < ‖W1p.gradient (us k : W1p m Ω (ps k : ℝ≥0∞))‖ :=
        Filter.eventually_lt_of_lt_liminf (by linarith) hbdd_grad
      exact (h1.and_eventually h2).mono fun k ⟨hk1, hk2⟩ ↦
        abs_lt.2 ⟨by linarith, by linarith⟩
    have hstep : ∀ n m₀ : ℕ, ∃ k, m₀ < k ∧
        |‖W1p.gradient (us k : W1p m Ω (ps k : ℝ≥0∞))‖ - L| < 1 / ((n : ℝ) + 1) :=
      fun n m₀ ↦
        ((hfreq n).and_eventually (eventually_gt_atTop m₀)).exists.imp
          fun k ⟨hk1, hk2⟩ ↦ ⟨hk2, hk1⟩
    choose next hnext_gt hnext_lt using hstep
    let ψ : ℕ → ℕ := Nat.rec (next 0 0) (fun n prev ↦ next (n + 1) prev)
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦ hnext_gt (n + 1) (ψ n)
    have hψ_bound : ∀ n,
        |‖W1p.gradient (us (ψ n) : W1p m Ω (ps (ψ n) : ℝ≥0∞))‖ - L| <
          1 / ((n : ℝ) + 1) := fun n ↦ by
      cases n with
      | zero => exact hnext_lt 0 0
      | succ n => exact hnext_lt (n + 1) (ψ n)
    refine ⟨ψ, hψ_mono, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    exact (hψ_bound n).trans_le (hle.trans hN.le)
  -- Step 2: Apply Arzelà–Ascoli compactness (`MorreyZero`) along `ψ` to obtain a further
  -- subsequence `φ₁` and uniform limit `u_lim` vanishing on `Ωᶜ`.
  have hpsψ_ge : ∀ k, p₀ ≤ ps (ψ k) := fun k ↦ hps_ge (ψ k)
  have hpsψ_top : Tendsto (fun k ↦ (ps (ψ k) : ℝ)) atTop atTop :=
    hps_top.comp hψ_mono.tendsto_atTop
  obtain ⟨φ₁, u_lim, hφ₁_mono, hu_zero, hu_unif_cl, hu_unif, hu_lip_rough⟩ :=
    W1p0.exists_subseq_tendstoUniformlyOn_lipschitz (m := m) hΩ hp₀ hpsψ_ge hpsψ_top
      (fun k ↦ us (ψ k)) (fun k ↦ hM (ψ k))
  let φ : ℕ → ℕ := ψ ∘ φ₁
  have hφ_mono : StrictMono φ := hψ_mono.comp hφ₁_mono
  have hφ_lim : Tendsto
      (fun j ↦ ‖W1p.gradient (us (φ j) : W1p m Ω (ps (φ j) : ℝ≥0∞))‖)
      atTop (𝓝 L) :=
    hψ_lim.comp hφ₁_mono.tendsto_atTop
  have hpsφ_top : Tendsto (fun j ↦ (ps (φ j) : ℝ)) atTop atTop :=
    hps_top.comp hφ_mono.tendsto_atTop
  have hu_cont : Continuous u_lim := by
    have hK : ∀ x y : E, dist (u_lim x) (u_lim y) ≤
        ((morreyUniformConst E m p₀ : ℝ) *
          Filter.limsup
            (fun j ↦ ‖W1p.gradient (us (φ j) : W1p m Ω (ps (φ j) : ℝ≥0∞))‖) atTop) *
          dist x y := fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact hu_lip_rough x y
    exact (LipschitzWith.of_dist_le_mul (K := Real.toNNReal _) fun x y ↦
      (hK x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)).continuous
  -- Step 3: Embed `us (φ j)` into `W^{1,p₀}_0(Ω)` and extract a weak limit `u_∞`
  -- whose value equals `u_lim` a.e. on `Ω`.
  have hn_pos : (1 : ℝ≥0) ≤ (finrank ℝ E : ℝ≥0) := by
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have hp₀_gt1 : (1 : ℝ≥0∞) < (p₀ : ℝ≥0∞) := by
    exact_mod_cast (hn_pos.trans_lt hp₀)
  have : Fact (1 ≤ (p₀ : ℝ≥0∞)) := ⟨hp₀_gt1.le⟩
  have hbdd_at_exp : ∀ (r : ℝ≥0) [Fact (1 ≤ (r : ℝ≥0∞))] (N : ℕ)
      (hN : ∀ j ≥ N, r ≤ ps (φ j)),
      ∃ C : ℝ, ∀ j,
        ‖W1p0.ofExponentLEL (mu := m) (Omega := Ω) (p := (r : ℝ≥0∞))
          (q := (ps (φ (j + N)) : ℝ≥0∞))
          (by exact_mod_cast (hN (j + N) (Nat.le_add_left N j)))
          (us (φ (j + N)))‖ ≤ C := by
    intro r _ N hN
    set B_val : ℝ := (morreyUniformConst E m p₀ : ℝ) * max 1 (Metric.diam (Ω : Set E)) * M
    have hB_nonneg : 0 ≤ B_val :=
      mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (zero_le_one.trans (le_max_left _ _))) hM_nonneg
    refine ⟨(m.real (Ω : Set E)) ^ (1 / (r : ℝ)) * B_val +
      max 1 (m.real (Ω : Set E)) ^ (1 / (r : ℝ)) * M, fun j ↦ ?_⟩
    set k := φ (j + N)
    have hr_le : (r : ℝ≥0∞) ≤ (ps k : ℝ≥0∞) := by
      exact_mod_cast hN (j + N) (Nat.le_add_left N j)
    let w := W1p0.ofExponentLEL (mu := m) (Omega := Ω) hr_le (us k)
    have hr1 : (1 : ℝ≥0∞) ≤ (r : ℝ≥0∞) := Fact.out
    have hr_pos : 0 < (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith
    have hval_le : ‖W1p.value (w : W1p m Ω (r : ℝ≥0∞))‖ ≤
        (m.real (Ω : Set E)) ^ (1 / (r : ℝ)) * B_val := by
      have hae : ∀ᵐ x ∂m.restrict Ω,
          ‖W1p.value (w : W1p m Ω (r : ℝ≥0∞)) x‖ ≤ B_val := by
        filter_upwards [W1p0.value_ofExponentLEL_ae hr_le (us k),
          W1p0.value_ae_eq_morreyRep (hp₀.trans_le (hps_ge k)) (us k)] with x hx1 hx2
        rw [hx1, hx2, Real.norm_eq_abs]
        exact (W1p0.abs_morreyRep_le_uniform_diam hp₀ (hps_ge k) hΩ (us k) x).trans
          (mul_le_mul_of_nonneg_left (hM k)
            (mul_nonneg (NNReal.coe_nonneg _) (zero_le_one.trans (le_max_left _ _))))
      have h1 := Lp.norm_le_of_ae_bound hB_nonneg hae
      have hm_eq : ((measureUnivNNReal (m.restrict (Ω : Set E)) : ℝ≥0) : ℝ) =
          m.real (Ω : Set E) := by
        rw [← ENNReal.coe_toReal, coe_measureUnivNNReal, Measure.restrict_apply_univ,
          Measure.real_def]
      rwa [hm_eq, ENNReal.coe_toReal, ← one_div] at h1
    have hgrad_le : ‖W1p.gradient (w : W1p m Ω (r : ℝ≥0∞))‖ ≤
        max 1 (m.real (Ω : Set E)) ^ (1 / (r : ℝ)) * M := by
      have h1 := W1p0.norm_gradient_ofExponentLEL_le hr_le (us k)
      have hexp_nonneg : 0 ≤ 1 / ((r : ℝ≥0∞)).toReal - 1 / ((ps k : ℝ≥0∞)).toReal :=
        inv_toReal_sub_nonneg hr_le
      have hexp_le :
          1 / ((r : ℝ≥0∞)).toReal - 1 / ((ps k : ℝ≥0∞)).toReal ≤ 1 / (r : ℝ) := by
        simp only [ENNReal.coe_toReal]
        have : 0 ≤ 1 / (ps k : ℝ) := by positivity
        linarith
      have hpow_le : (m.real (Ω : Set E)) ^
          (1 / ((r : ℝ≥0∞)).toReal - 1 / ((ps k : ℝ≥0∞)).toReal) ≤
            max 1 (m.real (Ω : Set E)) ^ (1 / (r : ℝ)) :=
        (Real.rpow_le_rpow ENNReal.toReal_nonneg (le_max_right _ _) hexp_nonneg).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hexp_le)
      exact h1.trans (mul_le_mul hpow_le (hM k) (norm_nonneg _)
        (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _))
    exact (W1p.norm_le_norm_value_add_norm_gradient (w : W1p m Ω (r : ℝ≥0∞))).trans
      (add_le_add hval_le hgrad_le)
  -- Extract weak limit `u_∞ ∈ W^{1,p₀}_0(Ω)`
  let v₀ : ℕ → W1p0 m Ω (p₀ : ℝ≥0∞) := fun j ↦
    W1p0.ofExponentLEL (mu := m) (Omega := Ω) (by exact_mod_cast hps_ge (φ j)) (us (φ j))
  have hv₀_bdd : IsBounded (range v₀) := by
    obtain ⟨C, hC⟩ := hbdd_at_exp p₀ 0 (fun j _ ↦ hps_ge (φ j))
    exact isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨j, rfl⟩; simpa [v₀] using hC j⟩
  obtain ⟨u_inf, σ₀, hσ₀_mono, hu_inf_weak⟩ :=
    w1p0_exists_subseq_tendsto_toWeakSpace hp₀_gt1 ENNReal.coe_ne_top hv₀_bdd
  have hu_inf_val : W1p.value (u_inf : W1p m Ω (p₀ : ℝ≥0∞)) =ᵐ[m.restrict Ω] u_lim :=
    value_ae_eq_of_tendsto_toWeakSpace_of_tendstoUniformlyOn hΩ ENNReal.coe_ne_top hu_inf_weak
      (fun j ↦ (W1p0.value_ofExponentLEL_ae _ (us (φ (σ₀ j)))).trans
        (W1p0.value_ae_eq_morreyRep (hp₀.trans_le (hps_ge (φ (σ₀ j)))) (us (φ (σ₀ j)))))
      hu_cont.continuousOn (tendstoUniformlyOn_comp_index hu_unif_cl hσ₀_mono.tendsto_atTop)
  -- Step 4: For every `r ≥ p₀`, bound `eLpNorm (∇ u_inf) r` by `m(Ω)^{1/r} * L`.
  have hgrad_r_le : ∀ r : ℝ≥0, p₀ ≤ r →
      eLpNorm (W1p.gradient (u_inf : W1p m Ω (p₀ : ℝ≥0∞))) (r : ℝ≥0∞)
        (m.restrict Ω) ≤
        ENNReal.ofReal ((m.real (Ω : Set E)) ^ (1 / (r : ℝ)) * L) := by
    intro r hr_ge
    have hr_gt1 : (1 : ℝ≥0∞) < (r : ℝ≥0∞) :=
      hp₀_gt1.trans_le (by exact_mod_cast hr_ge)
    have : Fact (1 ≤ (r : ℝ≥0∞)) := ⟨hr_gt1.le⟩
    have hr_pos : 0 < (r : ℝ) := by
      have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr_gt1
      linarith
    obtain ⟨N, hN⟩ := (Filter.eventually_atTop.1
      (hpsφ_top.eventually (eventually_ge_atTop (r : ℝ))))
    have hN_nn : ∀ j ≥ N, r ≤ ps (φ j) := fun j hj ↦ by exact_mod_cast hN j hj
    let vr : ℕ → W1p0 m Ω (r : ℝ≥0∞) := fun j ↦
      W1p0.ofExponentLEL (mu := m) (Omega := Ω)
        (by exact_mod_cast hN_nn (j + N) (Nat.le_add_left N j)) (us (φ (j + N)))
    have hvr_bdd : IsBounded (range vr) := by
      obtain ⟨C, hC⟩ := hbdd_at_exp r N hN_nn
      exact isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨j, rfl⟩; exact hC j⟩
    obtain ⟨wr, σr, hσr_mono, hwr_weak⟩ :=
      w1p0_exists_subseq_tendsto_toWeakSpace hr_gt1 ENNReal.coe_ne_top hvr_bdd
    have hwr_val : W1p.value (wr : W1p m Ω (r : ℝ≥0∞)) =ᵐ[m.restrict Ω] u_lim :=
      value_ae_eq_of_tendsto_toWeakSpace_of_tendstoUniformlyOn hΩ ENNReal.coe_ne_top hwr_weak
        (fun j ↦ (W1p0.value_ofExponentLEL_ae _ (us (φ (σr j + N)))).trans
          (W1p0.value_ae_eq_morreyRep
            (hp₀.trans_le (hps_ge (φ (σr j + N)))) (us (φ (σr j + N)))))
        hu_cont.continuousOn
        (tendstoUniformlyOn_comp_index hu_unif_cl
          ((tendsto_add_atTop_nat N).comp hσr_mono.tendsto_atTop))
    have hwr_eq_uinf :
        W1p0.ofExponentLEL (mu := m) (Omega := Ω) (by exact_mod_cast hr_ge) wr = u_inf := by
      apply Subtype.ext
      apply W1p.ext_value
      apply Lp.ext
      exact (W1p0.value_ofExponentLEL_ae (by exact_mod_cast hr_ge) wr).trans
        (hwr_val.trans hu_inf_val.symm)
    have hgrad_ae_eq :
        (W1p.gradient (u_inf : W1p m Ω (p₀ : ℝ≥0∞)) : E → E) =ᵐ[m.restrict Ω]
          (W1p.gradient (wr : W1p m Ω (r : ℝ≥0∞)) : E → E) := by
      rw [← hwr_eq_uinf]
      exact W1p0.gradient_ofExponentLEL_ae (by exact_mod_cast hr_ge) wr
    have hnorm_wr_le : ‖W1p.gradient (wr : W1p m Ω (r : ℝ≥0∞))‖ ≤
        (m.real (Ω : Set E)) ^ (1 / (r : ℝ)) * L := by
      have hlsc := W1p0.norm_gradient_le_liminf_of_tendsto_toWeakSpace hwr_weak
      have hterm : ∀ j, ‖W1p.gradient (vr (σr j) : W1p m Ω (r : ℝ≥0∞))‖ ≤
          (m.real (Ω : Set E)) ^ (1 / (r : ℝ) - 1 / (ps (φ (σr j + N)) : ℝ)) *
            ‖W1p.gradient
              (us (φ (σr j + N)) : W1p m Ω (ps (φ (σr j + N)) : ℝ≥0∞))‖ := fun j ↦ by
        have h1 := W1p0.norm_gradient_ofExponentLEL_le (m := m) (Ω := Ω) (p := (r : ℝ≥0∞))
          (by exact_mod_cast hN_nn (σr j + N) (Nat.le_add_left N (σr j)))
          (us (φ (σr j + N)))
        simpa only [vr, ENNReal.coe_toReal] using h1
      have hshift : Tendsto (fun j ↦ σr j + N) atTop atTop :=
        (tendsto_add_atTop_nat N).comp hσr_mono.tendsto_atTop
      have hlim_exp : Tendsto (fun j ↦ (1 : ℝ) / (r : ℝ) - 1 / (ps (φ (σr j + N)) : ℝ))
          atTop (𝓝 (1 / (r : ℝ))) := by
        simpa only [Function.comp_def, sub_zero] using
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (hpsφ_top.comp hshift))
      have hlim_rhs : Tendsto (fun j ↦
          (m.real (Ω : Set E)) ^ (1 / (r : ℝ) - 1 / (ps (φ (σr j + N)) : ℝ)) *
            ‖W1p.gradient
              (us (φ (σr j + N)) : W1p m Ω (ps (φ (σr j + N)) : ℝ≥0∞))‖)
          atTop (𝓝 ((m.real (Ω : Set E)) ^ (1 / (r : ℝ)) * L)) := by
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := m (Ω : Set E))) with hm0 | hm_pos
        · have hm0' : m.real (Ω : Set E) = 0 := hm0.symm
          have h0_rhs : (m.real (Ω : Set E)) ^ (1 / (r : ℝ)) * L = 0 := by
            rw [hm0', Real.zero_rpow (by positivity), zero_mul]
          rw [h0_rhs]
          have hpow0 : ∀ᶠ j in atTop,
              (m.real (Ω : Set E)) ^ (1 / (r : ℝ) - 1 / (ps (φ (σr j + N)) : ℝ)) *
                ‖W1p.gradient
                  (us (φ (σr j + N)) : W1p m Ω (ps (φ (σr j + N)) : ℝ≥0∞))‖ = 0 := by
            filter_upwards [hlim_exp.eventually
              (Ioi_mem_nhds (by positivity : (0 : ℝ) < 1 / (r : ℝ)))] with j hj
            rw [hm0', Real.zero_rpow (ne_of_gt hj), zero_mul]
          exact tendsto_const_nhds.congr' (hpow0.mono fun _ h ↦ h.symm)
        · have hm_pos' : 0 < m.real (Ω : Set E) := hm_pos
          exact ((Real.continuousAt_const_rpow hm_pos'.ne').tendsto.comp hlim_exp).mul
            (hφ_lim.comp hshift)
      refine hlsc.trans ?_
      rw [← hlim_rhs.liminf_eq]
      exact Filter.liminf_le_liminf (Eventually.of_forall hterm)
        ⟨0, eventually_map.2 (Eventually.of_forall fun _ ↦ norm_nonneg _)⟩
        hlim_rhs.isCoboundedUnder_ge
    rw [eLpNorm_congr_ae hgrad_ae_eq, ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hnorm_wr_le
  -- Step 5: Let `r → ∞` via `eLpNorm_exponent_top_le_liminf` to get `‖∇ u_inf‖ ≤ L`.
  have hgrad_ae_L : ∀ᵐ x ∂m.restrict Ω,
      ‖W1p.gradient (u_inf : W1p m Ω (p₀ : ℝ≥0∞)) x‖ ≤ L := by
    have hinf_le : eLpNorm (W1p.gradient (u_inf : W1p m Ω (p₀ : ℝ≥0∞))) ∞
        (m.restrict Ω) ≤ ENNReal.ofReal L := by
      refine TauCeti.eLpNorm_exponent_top_le_liminf.trans ?_
      have hlim_r : Tendsto (fun r : ℝ≥0 ↦
          ENNReal.ofReal ((m.real (Ω : Set E)) ^ (1 / (r : ℝ)) * L)) atTop
          (𝓝 (ENNReal.ofReal L)) := by
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := m (Ω : Set E))) with hm0 | hm_pos
        · have hm0' : m.real (Ω : Set E) = 0 := hm0.symm
          have hΩ_empty : (Ω : Set E) = ∅ := by
            by_contra hne
            have hpos : 0 < m.real (Ω : Set E) :=
              ENNReal.toReal_pos (Ω.isOpen.measure_pos m (Set.ne_empty_iff_nonempty.1 hne)).ne'
                hΩ.measure_lt_top.ne
            linarith
          have h0 : L = 0 := by
            have hzero_k : ∀ k,
                ‖W1p.gradient (us k : W1p m Ω (ps k : ℝ≥0∞))‖ = 0 := fun k ↦ by
              have hm0_res : m.restrict (Ω : Set E) = 0 := by
                rw [hΩ_empty, Measure.restrict_empty]
              rw [Lp.norm_def]
              let g : E → E := W1p.gradient (us k : W1p m Ω (ps k : ℝ≥0∞))
              change (eLpNorm g (ps k : ℝ≥0∞) (m.restrict (Ω : Set E))).toReal = 0
              rw [hm0_res, eLpNorm_measure_zero, ENNReal.toReal_zero]
            have hL0 : L = Filter.liminf (fun _ : ℕ ↦ (0 : ℝ)) atTop := by
              simp only [L, hzero_k]
            rw [hL0, Filter.liminf_const]
          simp [h0]
        · have hm_pos' : 0 < m.real (Ω : Set E) := hm_pos
          have hreal : Tendsto (fun r : ℝ≥0 ↦ (m.real (Ω : Set E)) ^ (1 / (r : ℝ)) * L)
              atTop (𝓝 L) := by
            have hr_top : Tendsto (fun r : ℝ≥0 ↦ (r : ℝ)) atTop atTop :=
              NNReal.tendsto_coe_atTop.2 tendsto_id
            have hpow : Tendsto (fun r : ℝ≥0 ↦ (m.real (Ω : Set E)) ^ (1 / (r : ℝ)))
                atTop (𝓝 1) := by
              have h := (Real.continuousAt_const_rpow hm_pos'.ne').tendsto.comp
                ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hr_top)
              simpa only [Function.comp_def, Real.rpow_zero] using h
            simpa only [one_mul] using hpow.mul_const L
          exact ENNReal.continuous_ofReal.tendsto L |>.comp hreal
      rw [← hlim_r.liminf_eq]
      exact Filter.liminf_le_liminf (Filter.eventually_ge_atTop p₀ |>.mono hgrad_r_le)
        (by isBoundedDefault) (by isBoundedDefault)
    have hmeas := Lp.aestronglyMeasurable (W1p.gradient (u_inf : W1p m Ω (p₀ : ℝ≥0∞)))
    rw [eLpNorm_exponent_top hmeas] at hinf_le
    filter_upwards [ae_le_eLpNormEssSup (f := W1p.gradient (u_inf : W1p m Ω (p₀ : ℝ≥0∞)))
      (μ := m.restrict Ω)] with x hx
    have hx' :
        ‖W1p.gradient (u_inf : W1p m Ω (p₀ : ℝ≥0∞)) x‖ₑ ≤ ENNReal.ofReal L :=
      hx.trans hinf_le
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hL_nonneg] at hx'
  -- Step 6: Deduce exact `L`-Lipschitz regularity of `u_lim` via `preciseRepresentative`.
  exact ⟨φ, u_lim, hφ_mono, hu_zero, hu_cont, hu_unif_cl, hu_unif,
    lipschitzWith_of_ae_norm_gradient_le hL_nonneg hu_cont hu_zero hu_inf_val hgrad_ae_L hΩ⟩

end ExactLipschitzLimit

/-! ### 4. Unit `L^∞`-norm preservation for `L^{q_k}`-normalized sequences -/

section LqNormalizationLimit

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]

/-- **Unit `L^∞`-norm preservation under `L^{q_k}` normalization**: if `Ω` is a bounded nonempty
open set, `u_k : E → ℝ` are continuous on `closure Ω` with `‖u_k‖_{L^{q_k}(Ω)} = 1` along
exponents `q_k → ∞` (`1 ≤ q_k < ∞`), and `u_k → v` uniformly on `closure Ω`, then
`sSup ((|v ·|) '' Ω) = 1`. -/
theorem sSup_eq_one_of_tendstoUniformlyOn_norm_eq_one {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E)) (hne : (Ω : Set E).Nonempty)
    {qs : ℕ → ℝ≥0∞} (hqs1 : ∀ k, 1 ≤ qs k) (hqs_top : ∀ k, qs k ≠ ∞)
    (hqs_lim : Tendsto (fun k ↦ (qs k).toReal) atTop atTop)
    {u : ℕ → E → ℝ} {v : E → ℝ}
    (hu_cont : ∀ k, ContinuousOn (u k) (closure (Ω : Set E)))
    (hu_norm : ∀ k, eLpNorm (u k) (qs k) (m.restrict Ω) = 1)
    (hunif : TendstoUniformlyOn u v atTop (closure (Ω : Set E))) :
    sSup ((fun x ↦ |v x|) '' (Ω : Set E)) = 1 := by
  have : IsFiniteMeasure (m.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hv_cont : ContinuousOn v (closure (Ω : Set E)) :=
    hunif.continuousOn (Frequently.of_forall hu_cont)
  have hmΩ_pos : 0 < m.real (Ω : Set E) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos m hne).ne' hΩ.measure_lt_top.ne
  have hmΩ_pow_one :
      Tendsto (fun k ↦ (m.real (Ω : Set E)) ^ (1 / (qs k).toReal)) atTop (𝓝 1) := by
    have h := (Real.continuousAt_const_rpow hmΩ_pos.ne').tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hqs_lim)
    simpa only [Function.comp_def, Real.rpow_zero] using h
  -- Bound 1: `1 ≤ sSup |v|` from `1 = ‖u_k‖_{L^{q_k}} ≤ m(Ω)^{1/q_k} * sSup |u_k|`.
  have hbdd_v : BddAbove ((fun x ↦ |v x|) '' (Ω : Set E)) :=
    (hΩ.isCompact_closure.image_of_continuousOn
      (continuous_abs.comp_continuousOn hv_cont)).bddAbove.mono (image_mono subset_closure)
  have hge_one : 1 ≤ sSup ((fun x ↦ |v x|) '' (Ω : Set E)) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := (Metric.tendstoUniformlyOn_iff.1 hunif (ε / 2)
      (half_pos hε)).exists_forall_of_atTop
    have hlim_rhs : Tendsto (fun k ↦ (m.real (Ω : Set E)) ^ (1 / (qs k).toReal) *
        (sSup ((fun x ↦ |v x|) '' (Ω : Set E)) + ε / 2)) atTop
        (𝓝 (sSup ((fun x ↦ |v x|) '' (Ω : Set E)) + ε / 2)) := by
      simpa only [one_mul] using hmΩ_pow_one.mul_const _
    have hev_le : ∀ᶠ k in atTop,
        (1 : ℝ) ≤ (m.real (Ω : Set E)) ^ (1 / (qs k).toReal) *
          (sSup ((fun x ↦ |v x|) '' (Ω : Set E)) + ε / 2) := by
      filter_upwards [eventually_ge_atTop N₁] with k hk
      have hsup_uk : sSup ((fun x ↦ |u k x|) '' (Ω : Set E)) ≤
          sSup ((fun x ↦ |v x|) '' (Ω : Set E)) + ε / 2 := by
        refine csSup_le (hne.image _) fun r ⟨x, hx, hrx⟩ ↦ hrx ▸ ?_
        have hdist : |u k x - v x| < ε / 2 := by
          simpa only [Real.dist_eq, dist_comm] using hN₁ k hk x (subset_closure hx)
        have htri : |u k x| ≤ |v x| + |u k x - v x| := by
          have := abs_sub_abs_le_abs_sub (u k x) (v x)
          linarith
        linarith [le_csSup hbdd_v ⟨x, hx, rfl⟩]
      have h1 := eLpNorm_le_mul_sSup (m := m) hΩ (hu_cont k) (hqs1 k) (hqs_top k)
      rw [hu_norm k, ENNReal.toReal_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hsup_uk (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    have hlim_le := ge_of_tendsto hlim_rhs hev_le
    linarith
  -- Bound 2: `sSup |v| ≤ 1` from `‖v‖_{L^r} ≤ m(Ω)^{1/r}` for `r ≥ 1`, as `r → ∞`.
  have hle_one : sSup ((fun x ↦ |v x|) '' (Ω : Set E)) ≤ 1 := by
    have hv_r_le : ∀ r : ℝ, 1 ≤ r →
        (eLpNorm v (ENNReal.ofReal r) (m.restrict Ω)).toReal ≤
          (m.real (Ω : Set E)) ^ (1 / r) := by
      intro r hr1
      have hr_pos : 0 < r := zero_lt_one.trans_le hr1
      have hr_e1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr1
      have hr_e0 : ENNReal.ofReal r ≠ 0 := (zero_lt_one.trans_le hr_e1).ne'
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlim_pow : Tendsto (fun k ↦ (m.real (Ω : Set E)) ^ (1 / r - 1 / (qs k).toReal))
          atTop (𝓝 ((m.real (Ω : Set E)) ^ (1 / r))) := by
        have hexp : Tendsto (fun k ↦ 1 / r - 1 / (qs k).toReal) atTop (𝓝 (1 / r)) := by
          simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hqs_lim)
        exact (Real.continuousAt_const_rpow hmΩ_pos.ne').tendsto.comp hexp
      have hev_pow : ∀ᶠ k in atTop,
          (m.real (Ω : Set E)) ^ (1 / r - 1 / (qs k).toReal) <
            (m.real (Ω : Set E)) ^ (1 / r) + ε / 2 :=
        hlim_pow.eventually (Iio_mem_nhds (by linarith))
      have hev_ge : ∀ᶠ k in atTop, r ≤ (qs k).toReal :=
        hqs_lim.eventually (eventually_ge_atTop r)
      have hev_unif : ∀ᶠ k in atTop, ∀ x ∈ closure (Ω : Set E),
          |u k x - v x| < (ε / 2) / max 1 ((m.real (Ω : Set E)) ^ (1 / r)) := by
        have hpos : 0 < (ε / 2) / max 1 ((m.real (Ω : Set E)) ^ (1 / r)) :=
          div_pos (half_pos hε) (zero_lt_one.trans_le (le_max_left _ _))
        exact (Metric.tendstoUniformlyOn_iff.1 hunif _ hpos).mono fun k hk x hx ↦ by
          simpa only [Real.dist_eq, dist_comm] using hk x hx
      obtain ⟨k, hk_pow, hk_ge, hk_unif⟩ := (hev_pow.and (hev_ge.and hev_unif)).exists
      have hle_q : ENNReal.ofReal r ≤ qs k := by
        rw [← ENNReal.ofReal_toReal (hqs_top k)]
        exact ENNReal.ofReal_le_ofReal hk_ge
      have huk_le : (eLpNorm (u k) (ENNReal.ofReal r) (m.restrict Ω)).toReal ≤
          (m.real (Ω : Set E)) ^ (1 / r - 1 / (qs k).toReal) := by
        have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := u k)
          (μ := m.restrict Ω) hle_q (pos_iff_ne_zero.2 hr_e0)
        rw [hu_norm k, one_mul, Measure.restrict_apply_univ, ENNReal.toReal_ofReal hr_pos.le] at h1
        have hhexp : 0 ≤ 1 / r - 1 / (qs k).toReal := by
          rw [sub_nonneg]
          exact one_div_le_one_div_of_le hr_pos hk_ge
        have hfin_r : m (Ω : Set E) ^ (1 / r - 1 / (qs k).toReal) ≠ ∞ :=
          ENNReal.rpow_ne_top_of_nonneg hhexp hΩ.measure_lt_top.ne
        have hto := ENNReal.toReal_mono hfin_r h1
        rwa [← ENNReal.toReal_rpow, ← Measure.real_def] at hto
      have hdiff_le : (eLpNorm (fun x ↦ v x - u k x) (ENNReal.ofReal r) (m.restrict Ω)).toReal
          ≤ ε / 2 := by
        have h1 := eLpNorm_le_mul_sSup (m := m) hΩ (hv_cont.sub (hu_cont k)) hr_e1
          ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal hr_pos.le] at h1
        have hsup_diff : sSup ((fun x ↦ |v x - u k x|) '' (Ω : Set E)) ≤
            (ε / 2) / max 1 ((m.real (Ω : Set E)) ^ (1 / r)) := by
          refine csSup_le (hne.image _) fun y ⟨x, hx, hy⟩ ↦ hy ▸ ?_
          dsimp only
          rw [abs_sub_comm]
          exact (hk_unif x (subset_closure hx)).le
        have hmul : (m.real (Ω : Set E)) ^ (1 / r) *
            ((ε / 2) / max 1 ((m.real (Ω : Set E)) ^ (1 / r))) ≤ ε / 2 := by
          calc
            (m.real (Ω : Set E)) ^ (1 / r) *
                ((ε / 2) / max 1 ((m.real (Ω : Set E)) ^ (1 / r)))
                ≤ max 1 ((m.real (Ω : Set E)) ^ (1 / r)) *
                  ((ε / 2) / max 1 ((m.real (Ω : Set E)) ^ (1 / r))) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _)
                (div_nonneg (half_pos hε).le (zero_le_one.trans (le_max_left _ _)))
            _ = ε / 2 :=
              mul_div_cancel₀ _ (zero_lt_one.trans_le (le_max_left _ _)).ne'
        exact h1.trans ((mul_le_mul_of_nonneg_left hsup_diff
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)).trans hmul)
      have htri_e : eLpNorm v (ENNReal.ofReal r) (m.restrict Ω) ≤
          eLpNorm (u k) (ENNReal.ofReal r) (m.restrict Ω) +
            eLpNorm (fun x ↦ v x - u k x) (ENNReal.ofReal r) (m.restrict Ω) := by
        have heq : v = (u k) + (fun x ↦ v x - u k x) := by ext x; simp
        conv_lhs => rw [heq]
        exact eLpNorm_add_le hr_e1
      have huk_fin : eLpNorm (u k) (ENNReal.ofReal r) (m.restrict Ω) ≠ ∞ := by
        have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := u k)
          (μ := m.restrict Ω) hle_q (pos_iff_ne_zero.2 hr_e0)
        rw [hu_norm k, one_mul, Measure.restrict_apply_univ, ENNReal.toReal_ofReal hr_pos.le] at h1
        have hhexp : 0 ≤ 1 / r - 1 / (qs k).toReal := by
          rw [sub_nonneg]; exact one_div_le_one_div_of_le hr_pos hk_ge
        exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hhexp hΩ.measure_lt_top.ne) h1
      have hdiff_fin :
          eLpNorm (fun x ↦ v x - u k x) (ENNReal.ofReal r) (m.restrict Ω) ≠ ∞ := by
        obtain ⟨B, hB⟩ := (hΩ.isCompact_closure.image_of_continuousOn
          (continuous_abs.comp_continuousOn (hv_cont.sub (hu_cont k)))).bddAbove
        have hmem : MemLp (fun x ↦ v x - u k x) (ENNReal.ofReal r) (m.restrict Ω) := by
          refine MemLp.of_bound
            (((hv_cont.sub (hu_cont k)).mono subset_closure).aestronglyMeasurable
              Ω.isOpen.measurableSet) B ?_
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
          have hxB : |v x - u k x| ≤ B := hB ⟨x, subset_closure hx, rfl⟩
          rwa [Real.norm_eq_abs]
        exact hmem.eLpNorm_lt_top.ne
      have htri := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨huk_fin, hdiff_fin⟩) htri_e
      rw [ENNReal.toReal_add huk_fin hdiff_fin] at htri
      linarith
    have hlim_lhs := tendsto_eLpNorm_toReal_atTop (m := m) hΩ hne hv_cont
    have hlim_rhs : Tendsto (fun r : ℝ ↦ (m.real (Ω : Set E)) ^ (1 / r)) atTop (𝓝 1) := by
      have h := (Real.continuousAt_const_rpow hmΩ_pos.ne').tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
      simpa only [Function.comp_def, id_eq, Real.rpow_zero] using h
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (eventually_ge_atTop 1 |>.mono hv_r_le)
  exact le_antisymm hle_one hge_one

end LqNormalizationLimit

/-! ### 5. Convergence of `(p, q)`-eigenvalues to `λ_{1,∞}(Ω)` -/

section EigenvalueConvergence

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]
  {m : Measure E} [m.IsAddHaarMeasure]

/-- **Sequential lower bound for `(p, q)`-eigenvalues**: along any sequences of finite exponents
`p_k → ∞` and `q_k → ∞` (`1 ≤ p_k < ∞`, `1 ≤ q_k < ∞`),
`λ_{1,∞}(Ω) ≤ liminf_{k → ∞} Λ_{p_k, q_k}(Ω)^{1/p_k}`. -/
theorem infinityFirstEigenvalue_le_liminf_pqFirstEigenvalue_rpow {Ω : Opens E}
    (hΩ_ne : (Ω : Set E).Nonempty) (hΩ_bdd : IsBounded (Ω : Set E))
    {ps qs : ℕ → ℝ≥0∞} [∀ k, Fact (1 ≤ ps k)]
    (hps_top : ∀ k, ps k ≠ ∞) (hqs1 : ∀ k, 1 ≤ qs k) (hqs_top : ∀ k, qs k ≠ ∞)
    (hps_lim : Tendsto (fun k ↦ (ps k).toReal) atTop atTop)
    (hqs_lim : Tendsto (fun k ↦ (qs k).toReal) atTop atTop) :
    infinityFirstEigenvalue (Ω : Set E) ≤
      Filter.liminf (fun k ↦ pqFirstEigenvalue m Ω (ps k) (qs k) ^ (1 / (ps k).toReal))
        atTop := by
  -- Pick tail `N₀` where `finrank ℝ E + 1 ≤ ps k` and `Λ_{p,q}^{1/p} ≤ λ_{1,∞} + 1`.
  set p₀ : ℝ≥0 := (finrank ℝ E : ℝ≥0) + 1
  have hp₀ : (finrank ℝ E : ℝ≥0) < p₀ := lt_add_one _
  obtain ⟨M₁, hM₁⟩ :=
    eventually_pqFirstEigenvalue_rpow_le (m := m) hΩ_ne hΩ_bdd 1 zero_lt_one
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    ((hps_lim.eventually (eventually_ge_atTop (max M₁ (p₀ : ℝ)))).and
      (hqs_lim.eventually (eventually_ge_atTop M₁)))
  -- Shift sequences by `N₀` so `p₀ ≤ ps (k + N₀)` for all `k`.
  let ps' : ℕ → ℝ≥0 := fun k ↦ (ps (k + N₀)).toNNReal
  have hps'_coe : ∀ k, (ps' k : ℝ≥0∞) = ps (k + N₀) := fun k ↦
    ENNReal.coe_toNNReal (hps_top (k + N₀))
  have hps'_real : ∀ k, (ps' k : ℝ) = (ps (k + N₀)).toReal := fun k ↦
    ENNReal.coe_toNNReal_eq_toReal (ps (k + N₀))
  have hps'_ge : ∀ k, p₀ ≤ ps' k := fun k ↦ by
    rw [← NNReal.coe_le_coe, hps'_real k]
    exact (le_max_right M₁ (p₀ : ℝ)).trans (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1
  have hps'_fact : ∀ k, Fact (1 ≤ (ps' k : ℝ≥0∞)) := fun k ↦ by
    rw [hps'_coe k]; infer_instance
  -- Choose almost-minimizer `u_k ∈ W^{1, ps (k + N₀)}_0(Ω)` with `‖u_k‖_{L^q} = 1`
  -- and `‖∇ u_k‖_{L^p} ≤ Λ_{p, q}^{1/p} + 1/(k + 1)`.
  have hmin : ∀ k : ℕ, ∃ u : W1p0 m Ω (ps' k : ℝ≥0∞),
      eLpNorm (W1p.value (u : W1p m Ω (ps' k : ℝ≥0∞))) (qs (k + N₀))
        (m.restrict Ω) = 1 ∧
      ‖W1p.gradient (u : W1p m Ω (ps' k : ℝ≥0∞))‖ ≤
        pqFirstEigenvalue m Ω (ps (k + N₀)) (qs (k + N₀)) ^ (1 / (ps (k + N₀)).toReal) +
          1 / ((k : ℝ) + 1) := by
    intro k
    set pk := ps (k + N₀)
    set qk := qs (k + N₀)
    have hpk0 : pk ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ pk)).ne'
    have hpk_pos : 0 < pk.toReal := ENNReal.toReal_pos hpk0 (hps_top (k + N₀))
    have hlam_nonneg : 0 ≤ pqFirstEigenvalue m Ω pk qk := pqFirstEigenvalue_nonneg m Ω pk qk
    set tgt : ℝ :=
      (pqFirstEigenvalue m Ω pk qk ^ (1 / pk.toReal) + 1 / ((k : ℝ) + 1)) ^ pk.toReal
    have hlt_tgt : pqFirstEigenvalue m Ω pk qk < tgt := by
      have h1 : pqFirstEigenvalue m Ω pk qk ^ (1 / pk.toReal) <
          pqFirstEigenvalue m Ω pk qk ^ (1 / pk.toReal) + 1 / ((k : ℝ) + 1) :=
        lt_add_of_pos_right _ (by positivity)
      have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hlam_nonneg _) h1 hpk_pos
      have hpow_id : (pqFirstEigenvalue m Ω pk qk ^ (1 / pk.toReal)) ^ pk.toReal =
          pqFirstEigenvalue m Ω pk qk := by
        rw [one_div, Real.rpow_inv_rpow hlam_nonneg hpk_pos.ne']
      rwa [hpow_id] at h2
    -- Show the infimum set is nonempty using `boundaryDistW1p0`.
    have hS_ne : { r : ℝ | ∃ u : W1p0 m Ω pk,
        eLpNorm (W1p.value (u : W1p m Ω pk)) qk (m.restrict Ω) = 1 ∧
        r = ∫ x in Ω, ‖W1p.gradient (u : W1p m Ω pk) x‖ ^ pk.toReal ∂m }.Nonempty := by
      let b := boundaryDistW1p0 (m := m) (Ω := Ω) (p := pk) (hps_top (k + N₀)) hΩ_bdd
      have hb_eLp : eLpNorm (W1p.value (b : W1p m Ω pk)) qk (m.restrict Ω) =
          eLpNorm (Metric.boundaryDist (Ω : Set E)) qk (m.restrict Ω) :=
        eLpNorm_congr_ae (value_boundaryDistW1p0_ae (hps_top (k + N₀)) hΩ_bdd)
      have hq0 : qk ≠ 0 := (zero_lt_one.trans_le (hqs1 (k + N₀))).ne'
      have hb_fin : eLpNorm (W1p.value (b : W1p m Ω pk)) qk (m.restrict Ω) < ∞ := by
        rw [hb_eLp]
        have : IsFiniteMeasure (m.restrict (Ω : Set E)) :=
          isFiniteMeasure_restrict.2 hΩ_bdd.measure_lt_top.ne
        refine (MemLp.of_bound (Metric.continuous_boundaryDist _).aestronglyMeasurable
          (domainInradius (Ω : Set E)) ?_).eLpNorm_lt_top
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        rw [Real.norm_of_nonneg (Metric.boundaryDist_nonneg _ x)]
        exact boundaryDist_le_domainInradius hΩ_bdd hx
      have hb_pos : 0 < eLpNorm (W1p.value (b : W1p m Ω pk)) qk (m.restrict Ω) := by
        rw [hb_eLp, pos_iff_ne_zero]
        intro h0
        have hae0 : Metric.boundaryDist (Ω : Set E) =ᵐ[m.restrict Ω] 0 :=
          (eLpNorm_eq_zero_iff hq0).1 h0
        have hpos_ae : ∀ᵐ x ∂m.restrict Ω, 0 < Metric.boundaryDist (Ω : Set E) x := by
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
          have hcompl : ((Ω : Set E)ᶜ).Nonempty := by
            obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : E)).mp hΩ_bdd
            obtain ⟨v, hv⟩ := exists_ne (0 : E)
            refine ⟨((max R 0 + 1) / ‖v‖) • v, fun hm ↦ ?_⟩
            have hmem := mem_closedBall_zero_iff.mp (hR hm)
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity) (norm_nonneg _)),
              div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)] at hmem
            linarith [le_max_left R 0]
          exact Metric.boundaryDist_pos_of_isOpen Ω.isOpen hcompl hx
        have hnebot : NeBot (ae (m.restrict (Ω : Set E))) :=
          ae_neBot.mpr fun hmr ↦ (Ω.isOpen.measure_pos m hΩ_ne).ne' (by
            simpa only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] using
              congrArg (fun μ : Measure E ↦ μ univ) hmr)
        obtain ⟨x, hx0, hxpos⟩ := (hae0.and hpos_ae).exists
        exact hxpos.ne' hx0
      set c : ℝ := (eLpNorm (W1p.value (b : W1p m Ω pk)) qk (m.restrict Ω)).toReal
      have hc_pos : 0 < c := ENNReal.toReal_pos hb_pos.ne' hb_fin.ne
      refine ⟨_, c⁻¹ • b, ?_, rfl⟩
      have hv_val : W1p.value ((c⁻¹ • b : W1p0 m Ω pk) : W1p m Ω pk) =
          c⁻¹ • W1p.value (b : W1p m Ω pk) := by
        change W1p.value (c⁻¹ • (b : W1p m Ω pk)) = _
        rw [map_smul]
      have hsmul_ae :
          (W1p.value ((c⁻¹ • b : W1p0 m Ω pk) : W1p m Ω pk) : E → ℝ) =ᵐ[m.restrict Ω]
            c⁻¹ • (W1p.value (b : W1p m Ω pk) : E → ℝ) :=
        hv_val ▸ Lp.coeFn_smul c⁻¹ (W1p.value (b : W1p m Ω pk))
      rw [eLpNorm_congr_ae hsmul_ae, eLpNorm_const_smul,
        Real.eNorm_eq_ofReal (inv_nonneg.mpr hc_pos.le), ← ENNReal.ofReal_toReal hb_fin.ne,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
        ENNReal.ofReal_one]
    rw [pqFirstEigenvalue_def] at hlt_tgt
    obtain ⟨r, ⟨u, hu_norm, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt_tgt
    have hnorm_le : ‖W1p.gradient (u : W1p m Ω pk)‖ ≤
        pqFirstEigenvalue m Ω pk qk ^ (1 / pk.toReal) + 1 / ((k : ℝ) + 1) := by
      have hpow : ‖W1p.gradient (u : W1p m Ω pk)‖ ^ pk.toReal ≤ tgt := by
        rw [← Lp.integral_norm_rpow_eq_norm_rpow hpk0 (hps_top (k + N₀))]
        exact hr_lt.le
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow
        (one_div_nonneg.mpr hpk_pos.le)
      rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hpk_pos.ne',
        Real.rpow_rpow_inv (add_nonneg (Real.rpow_nonneg hlam_nonneg _) (by positivity))
          hpk_pos.ne'] at h1
      exact h1
    have hcast : ∀ {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
        (heq : p₁ = p₂) (v : W1p0 m Ω p₁),
        eLpNorm (W1p.value (v : W1p m Ω p₁)) qk (m.restrict Ω) = 1 →
        ‖W1p.gradient (v : W1p m Ω p₁)‖ ≤
          pqFirstEigenvalue m Ω pk qk ^ (1 / pk.toReal) + 1 / ((k : ℝ) + 1) →
        ∃ w : W1p0 m Ω p₂,
          eLpNorm (W1p.value (w : W1p m Ω p₂)) qk (m.restrict Ω) = 1 ∧
          ‖W1p.gradient (w : W1p m Ω p₂)‖ ≤
            pqFirstEigenvalue m Ω pk qk ^ (1 / pk.toReal) + 1 / ((k : ℝ) + 1) := by
      rintro p₁ _ _ _ rfl v hv1 hv2
      exact ⟨v, hv1, hv2⟩
    exact hcast (hps'_coe k).symm u hu_norm hnorm_le
  choose us hus_norm hus_grad using hmin
  have hus_bdd : ∀ k, ‖W1p.gradient (us k : W1p m Ω (ps' k : ℝ≥0∞))‖ ≤
      infinityFirstEigenvalue (Ω : Set E) + 2 := fun k ↦ by
    have h1 := hM₁ (ps (k + N₀)) (qs (k + N₀)) (hps_top (k + N₀)) (hqs_top (k + N₀))
      ((le_max_left M₁ (p₀ : ℝ)).trans (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1)
      (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2
    have h2 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith [hus_grad k]
  have hps'_top : Tendsto (fun k ↦ (ps' k : ℝ)) atTop atTop := by
    have h := hps_lim.comp (tendsto_add_atTop_nat N₀)
    exact h.congr fun k ↦ (hps'_real k).symm
  -- Apply the exact-constant Lipschitz limit theorem!
  obtain ⟨φ, u_lim, hφ_mono, hu_zero, hu_cont, hu_unif_cl, _, hu_lip⟩ :=
    W1p0.exists_subseq_tendstoUniformlyOn_lipschitz_exact (m := m) hΩ_bdd hp₀ hps'_ge hps'_top
      us hus_bdd
  -- Identify `sSup |u_lim| = 1` via `sSup_eq_one_of_tendstoUniformlyOn_norm_eq_one`.
  have hsup_eq_one : sSup ((fun x ↦ |u_lim x|) '' (Ω : Set E)) = 1 := by
    refine sSup_eq_one_of_tendstoUniformlyOn_norm_eq_one (m := m) hΩ_bdd hΩ_ne
      (fun j ↦ hqs1 (φ j + N₀)) (fun j ↦ hqs_top (φ j + N₀))
      (hqs_lim.comp ((tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop))
      (fun j ↦ (W1p0.continuous_morreyRep
        (hp₀.trans_le (hps'_ge (φ j))) (us (φ j))).continuousOn)
      (fun j ↦ ?_) hu_unif_cl
    rw [← eLpNorm_congr_ae
      (W1p0.value_ae_eq_morreyRep (hp₀.trans_le (hps'_ge (φ j))) (us (φ j)))]
    exact hus_norm (φ j)
  -- Apply the Lipschitz Rayleigh inequality `λ_{1,∞}(Ω) * sSup |u_lim| ≤ L`.
  set L_grad : ℝ := Filter.liminf
    (fun k ↦ ‖W1p.gradient (us k : W1p m Ω (ps' k : ℝ≥0∞))‖) atTop
  have hL_grad_nonneg : 0 ≤ L_grad :=
    Filter.le_liminf_of_le
      (IsCoboundedUnder.of_frequently_le (a := infinityFirstEigenvalue (Ω : Set E) + 2)
        (Frequently.of_forall hus_bdd))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hray : infinityFirstEigenvalue (Ω : Set E) ≤ L_grad := by
    have h1 := infinityFirstEigenvalue_mul_sSup_le_of_lipschitzOn Ω.isOpen hΩ_ne hΩ_bdd
      (hu_lip.lipschitzOnWith (s := closure (Ω : Set E)))
      (fun y hy ↦ hu_zero y (by simpa only [Ω.isOpen.interior_eq] using hy.2))
    rw [hsup_eq_one, mul_one, Real.coe_toNNReal L_grad hL_grad_nonneg] at h1
    exact h1
  -- Compare `L_grad` with `liminf Λ_{p_k, q_k}^{1/p_k}`.
  have hL_grad_le : L_grad ≤
      Filter.liminf (fun k ↦ pqFirstEigenvalue m Ω (ps k) (qs k) ^ (1 / (ps k).toReal))
        atTop := by
    set a : ℕ → ℝ := fun k ↦ pqFirstEigenvalue m Ω (ps (k + N₀)) (qs (k + N₀)) ^
      (1 / (ps (k + N₀)).toReal)
    have hshift_eq : Filter.liminf a atTop =
        Filter.liminf (fun k ↦ pqFirstEigenvalue m Ω (ps k) (qs k) ^ (1 / (ps k).toReal))
          atTop :=
      Filter.liminf_nat_add
        (fun k ↦ pqFirstEigenvalue m Ω (ps k) (qs k) ^ (1 / (ps k).toReal)) N₀
    rw [← hshift_eq]
    have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦
      Real.rpow_nonneg (pqFirstEigenvalue_nonneg m Ω _ _) _
    have ha_le : ∀ k, a k ≤ infinityFirstEigenvalue (Ω : Set E) + 1 := fun k ↦
      hM₁ (ps (k + N₀)) (qs (k + N₀)) (hps_top (k + N₀)) (hqs_top (k + N₀))
        ((le_max_left M₁ (p₀ : ℝ)).trans (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1)
        (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2
    have hbi : IsBoundedUnder (· ≥ ·) atTop a :=
      ⟨0, eventually_map.2 (Eventually.of_forall ha_nonneg)⟩
    have hci : IsCoboundedUnder (· ≥ ·) atTop a :=
      IsCoboundedUnder.of_frequently_le (a := infinityFirstEigenvalue (Ω : Set E) + 1)
        (Frequently.of_forall ha_le)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ k in atTop,
        ‖W1p.gradient (us k : W1p m Ω (ps' k : ℝ≥0∞))‖ ≤ a k + ε := by
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (Iio_mem_nhds hε)] with k hk
      linarith [hus_grad k]
    have hci_eps : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ a k + ε) :=
      IsCoboundedUnder.of_frequently_le (a := infinityFirstEigenvalue (Ω : Set E) + 1 + ε)
        (Frequently.of_forall fun k ↦ by linarith [ha_le k])
    have hbi_eps : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ a k + ε) :=
      ⟨ε, eventually_map.2 (Eventually.of_forall fun k ↦ by linarith [ha_nonneg k])⟩
    have h1 : L_grad ≤ Filter.liminf (fun k ↦ a k + ε) atTop :=
      Filter.liminf_le_liminf hev
        ⟨0, eventually_map.2 (Eventually.of_forall fun _ ↦ norm_nonneg _)⟩
        hci_eps
    have hle1 : Filter.liminf (fun k ↦ a k + ε) atTop ≤ Filter.liminf a atTop + ε := by
      refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      have hfreq : ∃ᶠ k in atTop, a k < Filter.liminf a atTop + δ / 2 :=
        Filter.frequently_lt_of_liminf_lt hci (by linarith)
      have hle' :
          Filter.liminf (fun k ↦ a k + ε) atTop ≤ Filter.liminf a atTop + δ / 2 + ε :=
        Filter.liminf_le_of_frequently_le
          (hfreq.mono fun k hk ↦ by linarith) hbi_eps
      linarith
    exact h1.trans hle1
  exact hray.trans hL_grad_le

/-- **Asymptotic lower bound for `(p, q)`-eigenvalues**: for any bounded nonempty open set `Ω`
in a nontrivial finite-dimensional real inner product space,
`λ_{1,∞}(Ω) - ε ≤ Λ_{p,q}(Ω)^{1/p}` for sufficiently large finite exponents `p, q`. -/
theorem eventually_le_pqFirstEigenvalue_rpow {Ω : Opens E}
    (hΩ_ne : (Ω : Set E).Nonempty) (hΩ_bdd : IsBounded (Ω : Set E)) :
    ∀ ε > 0, ∃ M : ℝ, ∀ p q : ℝ≥0∞, [Fact (1 ≤ p)] →
      p ≠ ∞ → 1 ≤ q → q ≠ ∞ → M ≤ p.toReal → M ≤ q.toReal →
      infinityFirstEigenvalue (Ω : Set E) - ε ≤
        pqFirstEigenvalue m Ω p q ^ (1 / p.toReal) := by
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hbad : ∀ k : ℕ, ∃ p q : ℝ≥0∞, ∃ _ : Fact (1 ≤ p),
      p ≠ ∞ ∧ 1 ≤ q ∧ q ≠ ∞ ∧
      ((k : ℝ) + 1) ≤ p.toReal ∧ ((k : ℝ) + 1) ≤ q.toReal ∧
      pqFirstEigenvalue m Ω p q ^ (1 / p.toReal) <
        infinityFirstEigenvalue (Ω : Set E) - ε :=
    fun k ↦ by
      obtain ⟨p, q, hp, hp_top, hq1, hq_top, hpM, hqM, hlt⟩ := hnot ((k : ℝ) + 1)
      exact ⟨p, q, hp, hp_top, hq1, hq_top, hpM, hqM, hlt⟩
  choose ps qs hps_fact hps_top hqs1 hqs_top hps_ge hqs_ge hlt using hbad
  have hps_lim : Tendsto (fun k ↦ (ps k).toReal) atTop atTop :=
    tendsto_atTop_mono hps_ge
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hqs_lim : Tendsto (fun k ↦ (qs k).toReal) atTop atTop :=
    tendsto_atTop_mono hqs_ge
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hlower := infinityFirstEigenvalue_le_liminf_pqFirstEigenvalue_rpow (m := m) hΩ_ne hΩ_bdd
    hps_top hqs1 hqs_top hps_lim hqs_lim
  have hupper : Filter.liminf (fun k ↦ pqFirstEigenvalue m Ω (ps k) (qs k) ^ (1 / (ps k).toReal))
      atTop ≤ infinityFirstEigenvalue (Ω : Set E) - ε :=
    Filter.liminf_le_of_frequently_le (Frequently.of_forall fun k ↦ (hlt k).le)
      ⟨0, eventually_map.2 (Eventually.of_forall fun k ↦
        Real.rpow_nonneg (pqFirstEigenvalue_nonneg m Ω (ps k) (qs k)) _)⟩
  linarith

/-- **Asymptotic `(p, q)`-eigenvalue limit (sequential form)**: for any bounded nonempty open set
`Ω` in a nontrivial finite-dimensional real inner product space and any sequences of finite
exponents `p_k, q_k → ∞` (`1 ≤ p_k < ∞`, `1 ≤ q_k < ∞`),
`Λ_{p_k, q_k}(Ω)^{1/p_k} → λ_{1,∞}(Ω)`. -/
theorem tendsto_pqFirstEigenvalue_rpow_seq {Ω : Opens E}
    (hΩ_ne : (Ω : Set E).Nonempty) (hΩ_bdd : IsBounded (Ω : Set E))
    {ps qs : ℕ → ℝ≥0∞} [∀ k, Fact (1 ≤ ps k)]
    (hps_top : ∀ k, ps k ≠ ∞) (hqs1 : ∀ k, 1 ≤ qs k) (hqs_top : ∀ k, qs k ≠ ∞)
    (hps_lim : Tendsto (fun k ↦ (ps k).toReal) atTop atTop)
    (hqs_lim : Tendsto (fun k ↦ (qs k).toReal) atTop atTop) :
    Tendsto (fun k ↦ pqFirstEigenvalue m Ω (ps k) (qs k) ^ (1 / (ps k).toReal))
      atTop (𝓝 (infinityFirstEigenvalue (Ω : Set E))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := eventually_pqFirstEigenvalue_rpow_le (m := m) hΩ_ne hΩ_bdd (ε / 2)
    (half_pos hε)
  obtain ⟨M₂, hM₂⟩ := eventually_le_pqFirstEigenvalue_rpow (m := m) hΩ_ne hΩ_bdd (ε / 2)
    (half_pos hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((hps_lim.eventually (eventually_ge_atTop (max M₁ M₂))).and
      (hqs_lim.eventually (eventually_ge_atTop (max M₁ M₂))))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hpk := (hN k hk).1
  have hqk := (hN k hk).2
  have hup := hM₁ (ps k) (qs k) (hps_top k) (hqs_top k)
    ((le_max_left _ _).trans hpk) ((le_max_left _ _).trans hqk)
  have hlo := hM₂ (ps k) (qs k) (hps_top k) (hqs1 k) (hqs_top k)
    ((le_max_right _ _).trans hpk) ((le_max_right _ _).trans hqk)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Asymptotic `(p, q)`-eigenvalue limit (product-filter form)**: for any bounded nonempty open
set `Ω` in a nontrivial finite-dimensional real inner product space,
`Λ_{p, q}(Ω)^{1/p} → λ_{1,∞}(Ω)` as `(p, q) → (∞, ∞)` over `1 ≤ p, q < ∞`. -/
theorem tendsto_pqFirstEigenvalue_rpow {Ω : Opens E}
    (hΩ_ne : (Ω : Set E).Nonempty) (hΩ_bdd : IsBounded (Ω : Set E)) :
    Tendsto
      (fun pq : { p : ℝ≥0 // 1 ≤ p } × { q : ℝ≥0 // 1 ≤ q } ↦
        have : Fact (1 ≤ ((pq.1.val : ℝ≥0) : ℝ≥0∞)) := ⟨by exact_mod_cast pq.1.property⟩
        pqFirstEigenvalue m Ω (pq.1.val : ℝ≥0∞) (pq.2.val : ℝ≥0∞) ^ (1 / (pq.1.val : ℝ)))
      (atTop ×ˢ atTop) (𝓝 (infinityFirstEigenvalue (Ω : Set E))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := eventually_pqFirstEigenvalue_rpow_le (m := m) hΩ_ne hΩ_bdd (ε / 2)
    (half_pos hε)
  obtain ⟨M₂, hM₂⟩ := eventually_le_pqFirstEigenvalue_rpow (m := m) hΩ_ne hΩ_bdd (ε / 2)
    (half_pos hε)
  set M : ℝ≥0 := Real.toNNReal (max (max M₁ M₂) 1)
  have hM1 : (1 : ℝ≥0) ≤ M := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
    exact le_max_right _ _
  let Msub : { p : ℝ≥0 // 1 ≤ p } := ⟨M, hM1⟩
  refine Filter.mem_prod_iff.2 ⟨Ici Msub, eventually_ge_atTop Msub,
    Ici Msub, eventually_ge_atTop Msub, fun ⟨p, q⟩ ⟨hp, hq⟩ ↦ ?_⟩
  have : Fact (1 ≤ ((p.val : ℝ≥0) : ℝ≥0∞)) := ⟨by exact_mod_cast p.property⟩
  have hp_ge : max M₁ M₂ ≤ (p.val : ℝ) := by
    have h1 : (M : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast hp
    have h2 : max M₁ M₂ ≤ (M : ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity)]
      exact le_max_left _ _
    exact h2.trans h1
  have hq_ge : max M₁ M₂ ≤ (q.val : ℝ) := by
    have h1 : (M : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast hq
    have h2 : max M₁ M₂ ≤ (M : ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity)]
      exact le_max_left _ _
    exact h2.trans h1
  have hup := hM₁ (p.val : ℝ≥0∞) (q.val : ℝ≥0∞) ENNReal.coe_ne_top ENNReal.coe_ne_top
    (by simpa only [ENNReal.coe_toReal] using (le_max_left M₁ M₂).trans hp_ge)
    (by simpa only [ENNReal.coe_toReal] using (le_max_left M₁ M₂).trans hq_ge)
  have hlo := hM₂ (p.val : ℝ≥0∞) (q.val : ℝ≥0∞) ENNReal.coe_ne_top (by exact_mod_cast q.property)
    ENNReal.coe_ne_top
    (by simpa only [ENNReal.coe_toReal] using (le_max_right M₁ M₂).trans hp_ge)
    (by simpa only [ENNReal.coe_toReal] using (le_max_right M₁ M₂).trans hq_ge)
  simp only [ENNReal.coe_toReal] at hup hlo
  change dist (pqFirstEigenvalue m Ω (p.val : ℝ≥0∞) (q.val : ℝ≥0∞) ^ (1 / (p.val : ℝ)))
      (infinityFirstEigenvalue (Ω : Set E)) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Asymptotic first `p`-Laplace eigenvalue limit**: along any sequence `p_k → ∞`
(`1 ≤ p_k < ∞`), `λ_{1,p_k}(Ω)^{1/p_k} → λ_{1,∞}(Ω)`. -/
theorem tendsto_firstPEigenvalue_rpow_seq {Ω : Opens E}
    (hΩ_ne : (Ω : Set E).Nonempty) (hΩ_bdd : IsBounded (Ω : Set E))
    {ps : ℕ → ℝ≥0∞} [∀ k, Fact (1 ≤ ps k)]
    (hps_top : ∀ k, ps k ≠ ∞)
    (hps_lim : Tendsto (fun k ↦ (ps k).toReal) atTop atTop) :
    Tendsto (fun k ↦ firstPEigenvalue m Ω (ps k) ^ (1 / (ps k).toReal))
      atTop (𝓝 (infinityFirstEigenvalue (Ω : Set E))) := by
  simpa only [firstPEigenvalue_def] using
    tendsto_pqFirstEigenvalue_rpow_seq (m := m) hΩ_ne hΩ_bdd hps_top
      (fun k ↦ (Fact.out : (1 : ℝ≥0∞) ≤ ps k)) hps_top hps_lim hps_lim

end EigenvalueConvergence

/-! ### 6. Non-vacuity witness on the unit ball in `EuclideanSpace ℝ (Fin 1)` -/

section Witness

/-- Non-vacuity witness: on `unitIntervalBallR1 = B(0, 1) ⊂ EuclideanSpace ℝ (Fin 1)`, the
asymptotic `(p, q)`-eigenvalue limit `Λ_{p, q}(B(0, 1))^{1/p} → 1` holds unconditionally. -/
theorem tendsto_pqFirstEigenvalue_rpow_unitIntervalBallR1 :
    Tendsto
      (fun pq : { p : ℝ≥0 // 1 ≤ p } × { q : ℝ≥0 // 1 ≤ q } ↦
        have : Fact (1 ≤ ((pq.1.val : ℝ≥0) : ℝ≥0∞)) := ⟨by exact_mod_cast pq.1.property⟩
        pqFirstEigenvalue (volume : Measure (EuclideanSpace ℝ (Fin 1))) unitIntervalBallR1
          (pq.1.val : ℝ≥0∞) (pq.2.val : ℝ≥0∞) ^ (1 / (pq.1.val : ℝ)))
      (atTop ×ˢ atTop) (𝓝 1) := by
  have hne : (unitIntervalBallR1 : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    ⟨0, by simp [unitIntervalBallR1_def]⟩
  have hbdd : IsBounded (unitIntervalBallR1 : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [unitIntervalBallR1_def]
    exact Metric.isBounded_ball
  have hlim := tendsto_pqFirstEigenvalue_rpow
    (m := (volume : Measure (EuclideanSpace ℝ (Fin 1)))) hne hbdd
  have hval :
      infinityFirstEigenvalue (unitIntervalBallR1 : Set (EuclideanSpace ℝ (Fin 1))) = 1 := by
    rw [unitIntervalBallR1_def]
    exact infinityFirstEigenvalue_unitBall
  rwa [hval] at hlim

end Witness

end TauCeti.PDE
