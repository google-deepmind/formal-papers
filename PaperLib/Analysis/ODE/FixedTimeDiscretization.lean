/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.FixedTimeStability
public import PaperLib.Analysis.ODE.PerturbedInclusion
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Clarke Regularity, AC Fixed-Time Tangent Bounds, and Euler Discretization

This module develops nonsmooth Lyapunov theory for differential inclusions via Clarke regularity,
Bolte–Pauwels conservative fields, absolutely continuous fixed-time tangent envelopes, and explicit
forward Euler discretization bounds:

1. **Clarke regularity and conservative Clarke gradient fields** (`ODE.IsClarkeRegularAt`,
   `ODE.IsClarkeRegular`, `HasStrictFDerivAt.isClarkeRegularAt`,
   `ODE.isClarkeRegular_of_hasStrictFDerivAt`,
   `ODE.isConservativeField_clarkeGradSubdiff_of_isClarkeRegular`): directional right-limit
   regularity and the chain rule establishing that the Hilbert-space Clarke generalized gradient
   of a locally Lipschitz Clarke-regular function is a conservative set-valued field.
2. **Clarke inclusion derivative and Marchaud bridges** (`ODE.clarkeInclusionDeriv`,
   `ODE.isMarchaudMap_of_upperSemicontinuous`, `ODE.isMarchaudMap_neg_of_upperSemicontinuous`):
   set-valued Lyapunov derivative along $\dot{z} \in \Psi(z)$ and Marchaud regularity from
   upper semicontinuity with nonempty compact convex values.
3. **Absolutely continuous fixed-time tangent envelope** (`ODE.scalar_fixedTime_tan_bound_of_ac`):
   exact tangent trajectory envelope and finite-time settling bound `V t = 0` for `t ≥ tReach`
   along absolutely continuous functions satisfying a.e. two-term power dissipation.
4. **Explicit forward Euler discretization theorems and witnesses**
   (`ODE.exists_stepsize_bound_fixedTime_euler`, `ODE.exists_stepsize_bound_fixedTime_euler_of_usc`,
   `ODE.exists_stepsize_bound_fixedTime_euler_singleValued`): small-stepsize trajectory envelope
   and ultimate accuracy bounds for explicit Euler discretizations of fixed-time convergent
   differential inclusions and `C¹` single-valued ODEs, together with active and large-step
   overshoot witnesses.

## Main declarations

- `ODE.IsClarkeRegularAt`, `ODE.IsClarkeRegular`, `HasStrictFDerivAt.isClarkeRegularAt`,
  `ODE.isClarkeRegular_of_hasStrictFDerivAt`, `ODE.isClarkeRegular_of_hasFDerivAt`,
  `ODE.isConservativeField_clarkeGradSubdiff_of_isClarkeRegular`.
- `ODE.clarkeInclusionDeriv`, `ODE.clarkeInclusionDeriv_def`, `ODE.mem_clarkeInclusionDeriv_iff`,
  `ODE.clarkeInclusionDeriv_singleton_of_hasStrictFDerivAt`,
  `ODE.isMarchaudMap_of_upperSemicontinuous`, `ODE.isMarchaudMap_neg_of_upperSemicontinuous`.
- `ODE.scalar_fixedTime_tan_bound_of_ac`.
- `ODE.exists_stepsize_bound_fixedTime_euler`, `ODE.exists_stepsize_bound_fixedTime_euler_of_usc`,
  `ODE.exists_stepsize_bound_fixedTime_euler_singleValued`,
  `ODE.exists_stepsize_bound_fixedTime_euler_witness`,
  `ODE.euler_large_step_overshoot_witness`.

## Source correspondence

- Clarke nonsmooth calculus and regularity: Clarke (1990), *Optimization and Nonsmooth Analysis*,
  Ch. 2; Rockafellar–Wets (1998), *Variational Analysis*, Ch. 8–9.
- Conservative set-valued fields: Bolte–Pauwels (2021), *Conservative set valued fields, automatic
  differentiation, stochastic gradient methods and deep learning*, Math. Program. 188, 19–51.
- Differential inclusions and upper semicontinuous set-valued maps: Aubin–Cellina (1984),
  *Differential Inclusions*, Ch. 1–2.
- Fixed-time Lyapunov stability and tangent envelope: Polyakov (2012), *Nonlinear feedback design
  for fixed-time stabilization of linear control systems*, IEEE Trans. Autom. Control 57(8).

## References

* Nam Van Tran, *A novel neural network with predefined-time stability for solving generalized
  monotone inclusion problems with applications*, arXiv:2601.20338 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace ODE

/-! ## 1. Clarke Regularity and Conservative Clarke Gradient Fields -/

section ClarkeRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `Ξ : E → ℝ` is *Clarke regular at `z : E`* when its one-sided directional
derivative `(Ξ (z + t • w) - Ξ z) / t` along `𝓝[>] (0 : ℝ)` converges to
`(VariationalAnalysis.clarkeDirDeriv Ξ z w).toReal` in every direction `w : E`.
When `Ξ` is locally Lipschitz at `z`, `VariationalAnalysis.clarkeDirDeriv Ξ z w` is finite, so
this matches Clarke's directional regularity condition. -/
def IsClarkeRegularAt (Ξ : E → ℝ) (z : E) : Prop :=
  ∀ w : E, Filter.Tendsto (fun t : ℝ ↦ (Ξ (z + t • w) - Ξ z) / t)
    (𝓝[>] (0 : ℝ)) (𝓝 (VariationalAnalysis.clarkeDirDeriv Ξ z w).toReal)

/-- Definitional unfolding of `ODE.IsClarkeRegularAt`. -/
theorem isClarkeRegularAt_def (Ξ : E → ℝ) (z : E) :
    IsClarkeRegularAt Ξ z =
      (∀ w : E, Filter.Tendsto (fun t : ℝ ↦ (Ξ (z + t • w) - Ξ z) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (VariationalAnalysis.clarkeDirDeriv Ξ z w).toReal)) :=
  rfl

/-- Logical characterization of `ODE.IsClarkeRegularAt`. -/
theorem isClarkeRegularAt_iff {Ξ : E → ℝ} {z : E} :
    IsClarkeRegularAt Ξ z ↔
      ∀ w : E, Filter.Tendsto (fun t : ℝ ↦ (Ξ (z + t • w) - Ξ z) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (VariationalAnalysis.clarkeDirDeriv Ξ z w).toReal) :=
  Iff.rfl

/-- A function `Ξ : E → ℝ` is *Clarke regular* on `E` when it is Clarke regular at every point. -/
def IsClarkeRegular (Ξ : E → ℝ) : Prop :=
  ∀ z : E, IsClarkeRegularAt Ξ z

/-- Definitional unfolding of `ODE.IsClarkeRegular`. -/
theorem isClarkeRegular_def (Ξ : E → ℝ) :
    IsClarkeRegular Ξ = (∀ z : E, IsClarkeRegularAt Ξ z) :=
  rfl

/-- Logical characterization of `ODE.IsClarkeRegular`. -/
theorem isClarkeRegular_iff {Ξ : E → ℝ} :
    IsClarkeRegular Ξ ↔ ∀ z : E, IsClarkeRegularAt Ξ z :=
  Iff.rfl

/-- Every function strictly Fréchet differentiable at `z` is Clarke regular at `z`. -/
theorem _root_.HasStrictFDerivAt.isClarkeRegularAt
    {Ξ : E → ℝ} {Ξ' : E →L[ℝ] ℝ} {z : E} (hΞ : HasStrictFDerivAt Ξ Ξ' z) :
    IsClarkeRegularAt Ξ z := by
  intro w
  rw [hΞ.clarkeDirDeriv_eq w, EReal.toReal_coe]
  have haff : HasDerivAt (fun t : ℝ ↦ z + t • w) w (0 : ℝ) := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z
  have hline : HasDerivAt (fun t : ℝ ↦ Ξ (z + t • w)) (Ξ' w) (0 : ℝ) :=
    (by simpa using hΞ.hasFDerivAt : HasFDerivAt Ξ Ξ' (z + (0 : ℝ) • w)).comp_hasDerivAt
      (0 : ℝ) haff
  refine hline.tendsto_slope_zero_right.congr fun t ↦ ?_
  simp [smul_eq_mul, div_eq_inv_mul]

/-- Every everywhere strictly Fréchet differentiable function is Clarke regular. -/
theorem isClarkeRegular_of_hasStrictFDerivAt
    {Ξ : E → ℝ} {Ξ' : E → E →L[ℝ] ℝ} (hΞ : ∀ z : E, HasStrictFDerivAt Ξ (Ξ' z) z) :
    IsClarkeRegular Ξ :=
  fun z ↦ (hΞ z).isClarkeRegularAt

/-- Every `C¹` function (`HasFDerivAt Ξ (Ξ' z) z` everywhere with continuous `Ξ'`) is Clarke
regular. -/
theorem isClarkeRegular_of_hasFDerivAt
    {Ξ : E → ℝ} {Ξ' : E → E →L[ℝ] ℝ}
    (hΞ : ∀ z : E, HasFDerivAt Ξ (Ξ' z) z) (hΞ' : Continuous Ξ') :
    IsClarkeRegular Ξ := fun z ↦
  (hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (x := z)
    (Eventually.of_forall hΞ) hΞ'.continuousAt).isClarkeRegularAt

end ClarkeRegularity

section ConservativeClarke

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma deriv_comp_eq_toReal_clarkeDirDeriv {Ξ : H → ℝ} {x v : H} {γ : ℝ → H} {t r : ℝ}
    (hΞ_lip : VariationalAnalysis.IsLocallyLipschitzAt Ξ x)
    (hΞ_reg : IsClarkeRegularAt Ξ x) (hγ0 : γ t = x) (hγ : HasDerivAt γ v t)
    (hcomp : HasDerivAt (Ξ ∘ γ) r t) :
    r = (VariationalAnalysis.clarkeDirDeriv Ξ x v).toReal := by
  obtain ⟨K, _, U, hU, hlip⟩ := hΞ_lip
  have h1 : Tendsto (fun h : ℝ ↦ (Ξ (γ (t + h)) - Ξ (γ t)) / h) (𝓝[>] (0 : ℝ)) (𝓝 r) :=
    hcomp.tendsto_slope_zero_right.congr fun h ↦ by simp [smul_eq_mul, div_eq_inv_mul, add_comm t h]
  have hdiff : Tendsto (fun h : ℝ ↦
      (Ξ (γ (t + h)) - Ξ (γ t)) / h - (Ξ (x + h • v) - Ξ x) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hadd0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] (0 : ℝ)) (𝓝 (t + 0)) :=
      (continuous_const_add t).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds)
    rw [add_zero] at hadd0
    have hγ_cont : Tendsto (fun h : ℝ ↦ γ (t + h)) (𝓝[>] (0 : ℝ)) (𝓝 x) :=
      hγ0 ▸ hγ.continuousAt.tendsto.comp hadd0
    have hv_cont : Tendsto (fun h : ℝ ↦ x + h • v) (𝓝[>] (0 : ℝ)) (𝓝 x) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).trans (by simp)
    have hslope_γ : Tendsto (fun h : ℝ ↦ h⁻¹ • (γ (t + h) - γ t) - v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hγ.tendsto_slope_zero_right.congr fun h ↦ by simp [add_comm t h]).sub
        (tendsto_const_nhds (x := v))
    have hbound : Tendsto (fun h : ℝ ↦ K * ‖h⁻¹ • (γ (t + h) - γ t) - v‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using hslope_γ.norm.const_mul K
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound)
    filter_upwards [hγ_cont.eventually hU, hv_cont.eventually hU,
      self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with h hγU hvU (hh : 0 < h)
    rw [Real.norm_eq_abs, hγ0,
      show (Ξ (γ (t + h)) - Ξ x) / h - (Ξ (x + h • v) - Ξ x) / h =
        (Ξ (γ (t + h)) - Ξ (x + h • v)) / h by ring,
      abs_div, abs_of_pos hh, div_le_iff₀ hh]
    calc |Ξ (γ (t + h)) - Ξ (x + h • v)|
        ≤ K * ‖γ (t + h) - (x + h • v)‖ := hlip _ hγU _ hvU
      _ = K * (h * ‖h⁻¹ • (γ (t + h) - γ t) - v‖) := by
        congr 1
        have heq : γ (t + h) - (x + h • v) = h • (h⁻¹ • (γ (t + h) - γ t) - v) := by
          rw [smul_sub, smul_inv_smul₀ hh.ne', hγ0]; abel
        rw [heq, norm_smul, Real.norm_of_nonneg hh.le]
      _ = K * ‖h⁻¹ • (γ (t + h) - x) - v‖ * h := by rw [hγ0]; ring
  have h1' := (hdiff.add (hΞ_reg v)).congr fun h ↦ sub_add_cancel _ _
  rw [zero_add] at h1'
  exact tendsto_nhds_unique h1 h1'

/-- **Bolte–Pauwels conservative field theorem for Clarke-regular functions**: if `Ξ : H → ℝ` is
locally Lipschitz and Clarke regular everywhere on a Hilbert space `H`, then its Hilbert Clarke
generalized gradient `VariationalAnalysis.clarkeGradSubdiff Ξ` is a conservative set-valued field
for `Ξ`. -/
theorem isConservativeField_clarkeGradSubdiff_of_isClarkeRegular [CompleteSpace H]
    {Ξ : H → ℝ} (hΞ_lip : ∀ z : H, VariationalAnalysis.IsLocallyLipschitzAt Ξ z)
    (hΞ_reg : IsClarkeRegular Ξ) :
    IsConservativeField Ξ (VariationalAnalysis.clarkeGradSubdiff Ξ) := by
  intro T hT γ v _ hv hrep
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 T := by
    have hint := hv.absolutelyContinuousOnInterval_intervalIntegral' (c := 0) left_mem_uIcc
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ γ 0) 0 T :=
      (LipschitzWith.const (γ 0)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact (hconst.add hint).congr fun t ht ↦ by rw [uIcc_of_le hT.le] at ht; exact (hrep t ht).symm
  have hΞ_loc : LocallyLipschitzOn Set.univ Ξ := by
    intro x _; obtain ⟨K, hK0, U, hU, hlip⟩ := hΞ_lip x
    refine ⟨⟨K, hK0⟩, U, mem_nhdsWithin_of_mem_nhds hU, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
    intro y hy z hz; rw [Real.dist_eq, dist_eq_norm]; exact hlip y hy z hz
  have hcomp_ac : AbsolutelyContinuousOnInterval (Ξ ∘ γ) 0 T :=
    hΞ_loc.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hγ_ac
  refine ⟨deriv (Ξ ∘ γ), hcomp_ac.intervalIntegrable_deriv, fun t ht ↦ ?_, ?_⟩
  · have hsub : AbsolutelyContinuousOnInterval (Ξ ∘ γ) 0 t :=
      hcomp_ac.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2)
    have hftc := hsub.integral_deriv_eq_sub
    simp only [Function.comp_apply] at hftc; linarith
  · have hae_diff : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), DifferentiableAt ℝ (Ξ ∘ γ) t := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hcomp_ac.ae_differentiableAt] with t ht _
      exact ht (by rwa [uIcc_of_le hT.le])
    filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep, hae_diff]
      with t hdt hdiff d hd
    obtain ⟨K, hK⟩ := hΞ_lip (γ t)
    have hright : deriv (Ξ ∘ γ) t =
        (VariationalAnalysis.clarkeDirDeriv Ξ (γ t) (v t)).toReal :=
      deriv_comp_eq_toReal_clarkeDirDeriv ⟨K, hK⟩ (hΞ_reg (γ t)) rfl hdt hdiff.hasDerivAt
    have hleft : -deriv (Ξ ∘ γ) t =
        (VariationalAnalysis.clarkeDirDeriv Ξ (γ t) (-v t)).toReal := by
      let φ : ℝ → ℝ := fun s ↦ 2 * t - s
      have hφt : φ t = t := by dsimp only [φ]; ring
      have hφd : HasDerivAt φ (-1) t := by simpa using (hasDerivAt_id' t).const_sub (2 * t)
      have hγ_rev : HasDerivAt (γ ∘ φ) (-v t) t := by
        have h := (by simpa [hφt] using hdt : HasDerivAt γ (v t) (φ t)).scomp t hφd
        rwa [neg_one_smul] at h
      have hcomp_rev : HasDerivAt (Ξ ∘ (γ ∘ φ)) (-deriv (Ξ ∘ γ) t) t := by
        have h := (by simpa [hφt] using hdiff.hasDerivAt :
          HasDerivAt (Ξ ∘ γ) (deriv (Ξ ∘ γ) t) (φ t)).scomp t hφd
        rwa [smul_eq_mul, neg_one_mul] at h
      exact deriv_comp_eq_toReal_clarkeDirDeriv ⟨K, hK⟩ (hΞ_reg (γ t))
        (by simp [hφt]) hγ_rev hcomp_rev
    have hmem := VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.mp hd
    have hle : ⟪d, v t⟫_ℝ ≤ deriv (Ξ ∘ γ) t := by
      rw [hright, ← EReal.coe_le_coe_iff, hK.coe_toReal_clarkeDirDeriv]; exact hmem (v t)
    have hge : deriv (Ξ ∘ γ) t ≤ ⟪d, v t⟫_ℝ := by
      have hneg := hmem (-v t)
      rw [← hK.coe_toReal_clarkeDirDeriv, EReal.coe_le_coe_iff, ← hleft, inner_neg_right] at hneg
      linarith
    exact le_antisymm hge hle

end ConservativeClarke

/-! ## 2. Clarke Inclusion Derivative and Upper Semicontinuous Marchaud Bridges -/

section InclusionAndUSC

/-- **Clarke inclusion derivative**: the set of inner products `⟪v, w⟫_ℝ` shared across all
Clarke generalized gradients `v ∈ VariationalAnalysis.clarkeGradSubdiff Ξ z` for some velocity
selection `w ∈ Ψ z`. -/
def clarkeInclusionDeriv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ψ : H → Set H) (Ξ : H → ℝ) (z : H) : Set ℝ :=
  {x : ℝ | ∃ w ∈ Ψ z, ∀ v ∈ VariationalAnalysis.clarkeGradSubdiff Ξ z, ⟪v, w⟫_ℝ = x}

/-- Definitional unfolding of `ODE.clarkeInclusionDeriv`. -/
theorem clarkeInclusionDeriv_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ψ : H → Set H) (Ξ : H → ℝ) (z : H) :
    clarkeInclusionDeriv Ψ Ξ z =
      {x : ℝ | ∃ w ∈ Ψ z, ∀ v ∈ VariationalAnalysis.clarkeGradSubdiff Ξ z, ⟪v, w⟫_ℝ = x} :=
  rfl

/-- Membership characterization for `ODE.clarkeInclusionDeriv`. -/
theorem mem_clarkeInclusionDeriv_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ψ : H → Set H} {Ξ : H → ℝ} {z : H} {x : ℝ} :
    x ∈ clarkeInclusionDeriv Ψ Ξ z ↔
      ∃ w ∈ Ψ z, ∀ v ∈ VariationalAnalysis.clarkeGradSubdiff Ξ z, ⟪v, w⟫_ℝ = x :=
  Iff.rfl

/-- For a strictly Fréchet differentiable function `Ξ` at `z` (`HasStrictFDerivAt Ξ Ξ' z`) and a
single-valued vector field `f`, `ODE.clarkeInclusionDeriv (fun y ↦ {f y}) Ξ z` collapses to the
singleton `{Ξ' (f z)}`. -/
theorem clarkeInclusionDeriv_singleton_of_hasStrictFDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → H) {Ξ : H → ℝ} {Ξ' : H →L[ℝ] ℝ} {z : H}
    (hΞ : HasStrictFDerivAt Ξ Ξ' z) :
    clarkeInclusionDeriv (fun y ↦ {f y}) Ξ z = {Ξ' (f z)} := by
  let g : H := (InnerProductSpace.toDual ℝ H).symm Ξ'
  have hg : InnerProductSpace.toDual ℝ H g = Ξ' :=
    LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℝ H) Ξ'
  have hstrict_g : HasStrictFDerivAt Ξ (innerSL ℝ g) z := by
    convert hΞ using 1
    ext v
    exact DFunLike.congr_fun hg v
  ext x
  simp only [mem_clarkeInclusionDeriv_iff, Set.mem_singleton_iff, exists_eq_left,
    hstrict_g.clarkeGradSubdiff_eq_singleton, Set.mem_singleton_iff, forall_eq]
  rw [show ⟪g, f z⟫_ℝ = InnerProductSpace.toDual ℝ H g (f z) from rfl, hg, eq_comm]

/-- Any upper semicontinuous set-valued map `Ψ : E → Set E` with nonempty, convex, compact
values is a Marchaud map. -/
theorem isMarchaudMap_of_upperSemicontinuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : E → Set E}
    (hne : ∀ z : E, (Ψ z).Nonempty) (hconv : ∀ z : E, Convex ℝ (Ψ z))
    (hcomp : ∀ z : E, IsCompact (Ψ z))
    (husc : ∀ z : E, ∀ U : Set E, IsOpen U → Ψ z ⊆ U → ∀ᶠ y in 𝓝 z, Ψ y ⊆ U) :
    IsMarchaudMap Ψ := by
  rw [isMarchaudMap_iff]
  refine ⟨hne, hconv, ?_, ?_⟩
  · rw [hasClosedGraphSetValued_iff, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨z, v⟩ hnv
    have hnv' : v ∉ Ψ z := hnv
    have hr : 0 < Metric.infDist v (Ψ z) / 2 :=
      half_pos (((hcomp z).isClosed.notMem_iff_infDist_pos (hne z)).mp hnv')
    let r : ℝ := Metric.infDist v (Ψ z) / 2
    let U : Set E := Metric.thickening r (Ψ z)
    have hW : {y : E | Ψ y ⊆ U} ∈ 𝓝 z :=
      husc z U Metric.isOpen_thickening (Metric.self_subset_thickening hr (Ψ z))
    refine Filter.mem_of_superset (prod_mem_nhds hW (Metric.ball_mem_nhds v hr)) ?_
    rintro ⟨y, w⟩ ⟨hy, hw⟩ hmem
    obtain ⟨u, hu, hwu⟩ := Metric.mem_thickening_iff.mp (hy hmem)
    have hinf := Metric.infDist_le_dist_of_mem (x := v) hu
    have htri := dist_triangle v w u
    rw [dist_comm v w] at htri
    have hwv : dist w v < r := Metric.mem_ball.mp hw
    dsimp only [r] at hwu hwv
    linarith
  · rw [isLocallyBoundedSetValued_iff]
    intro z
    obtain ⟨R, hR⟩ := (hcomp z).isBounded.subset_ball 0
    refine ⟨{y : E | Ψ y ⊆ Metric.ball 0 R},
      husc z (Metric.ball 0 R) Metric.isOpen_ball hR, max R 0, fun y hy v hv ↦ ?_⟩
    have hball : dist v 0 < R := Metric.mem_ball.mp (hy hv)
    rw [dist_zero_right] at hball
    exact hball.le.trans (le_max_left R 0)

private lemma isMarchaudMap_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : E → Set E} (hΨ : IsMarchaudMap Ψ) : IsMarchaudMap (fun z ↦ -Ψ z) := by
  rw [isMarchaudMap_iff]
  refine ⟨fun z ↦ (hΨ.nonempty z).neg, fun z ↦ (hΨ.convex z).neg, ?_, ?_⟩
  · rw [hasClosedGraphSetValued_iff]
    exact hΨ.hasClosedGraph.preimage (continuous_fst.prodMk continuous_snd.neg)
  · rw [isLocallyBoundedSetValued_iff]
    intro z
    obtain ⟨U, hU, M, hM⟩ := hΨ.isLocallyBounded z
    exact ⟨U, hU, M, fun y hy v hv ↦ by simpa using hM y hy (-v) hv⟩

/-- The negated set-valued map `fun z ↦ -Ψ z` of an upper semicontinuous map `Ψ` with nonempty,
convex, compact values is a Marchaud map. -/
theorem isMarchaudMap_neg_of_upperSemicontinuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : E → Set E}
    (hne : ∀ z : E, (Ψ z).Nonempty) (hconv : ∀ z : E, Convex ℝ (Ψ z))
    (hcomp : ∀ z : E, IsCompact (Ψ z))
    (husc : ∀ z : E, ∀ U : Set E, IsOpen U → Ψ z ⊆ U → ∀ᶠ y in 𝓝 z, Ψ y ⊆ U) :
    IsMarchaudMap (fun z ↦ -Ψ z) :=
  isMarchaudMap_neg (isMarchaudMap_of_upperSemicontinuous hne hconv hcomp husc)

end InclusionAndUSC

/-! ## 3. Absolutely Continuous Fixed-Time Tangent Envelope -/

section ACComparison

private lemma hasDerivAt_arctan_barrier {M₁ M₂ p : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hp : 0 < p)
    {ξ : ℝ} (hξ : 0 < ξ) : HasDerivAt (fun x : ℝ ↦
      (1 / (p * Real.sqrt (M₁ * M₂))) * Real.arctan (Real.sqrt (M₂ / M₁) * x ^ p))
      (1 / (M₁ * ξ ^ (1 - p) + M₂ * ξ ^ (1 + p))) ξ := by
  let c₁ : ℝ := 1 / (p * Real.sqrt (M₁ * M₂))
  let c₂ : ℝ := Real.sqrt (M₂ / M₁)
  have hu : HasDerivAt (fun x : ℝ ↦ c₂ * x ^ p) (c₂ * (p * ξ ^ (p - 1))) ξ :=
    (Real.hasDerivAt_rpow_const (Or.inl hξ.ne')).const_mul c₂
  refine (((Real.hasDerivAt_arctan (c₂ * ξ ^ p)).comp ξ hu).const_mul c₁).congr_deriv ?_
  have hpref : c₁ * c₂ * p = 1 / M₁ := by
    dsimp only [c₁, c₂]; rw [Real.sqrt_mul hM₁.le M₂, Real.sqrt_div hM₂.le M₁]
    field_simp; rw [Real.sq_sqrt hM₁.le]
  have hsq : (c₂ * ξ ^ p) ^ 2 = (M₂ / M₁) * ξ ^ (2 * p) := by
    dsimp only [c₂]; rw [mul_pow, Real.sq_sqrt (div_pos hM₂ hM₁).le,
      ← Real.rpow_two, ← Real.rpow_mul hξ.le, mul_comm p 2]
  have hscale : 0 < M₁ * ξ ^ (1 - p) := mul_pos hM₁ (Real.rpow_pos_of_pos hξ _)
  have hnum : ((1 / M₁) * ξ ^ (p - 1)) * (M₁ * ξ ^ (1 - p)) = 1 := by
    calc ((1 / M₁) * ξ ^ (p - 1)) * (M₁ * ξ ^ (1 - p))
        = (M₁ / M₁) * (ξ ^ (p - 1) * ξ ^ (1 - p)) := by ring
      _ = 1 := by rw [div_self hM₁.ne', ← Real.rpow_add hξ,
          show (p - 1) + (1 - p) = 0 by ring, Real.rpow_zero, one_mul]
  have hden : (1 + (M₂ / M₁) * ξ ^ (2 * p)) * (M₁ * ξ ^ (1 - p)) =
      M₁ * ξ ^ (1 - p) + M₂ * ξ ^ (1 + p) := by
    calc (1 + (M₂ / M₁) * ξ ^ (2 * p)) * (M₁ * ξ ^ (1 - p))
        = M₁ * ξ ^ (1 - p) + M₂ * ((M₁ / M₁) * (ξ ^ (2 * p) * ξ ^ (1 - p))) := by ring
      _ = M₁ * ξ ^ (1 - p) + M₂ * ξ ^ (1 + p) := by
          rw [div_self hM₁.ne', ← Real.rpow_add hξ, show 2 * p + (1 - p) = 1 + p by ring, one_mul]
  calc c₁ * (1 / (1 + (c₂ * ξ ^ p) ^ 2) * (c₂ * (p * ξ ^ (p - 1))))
      = ((c₁ * c₂ * p) * ξ ^ (p - 1)) / (1 + (c₂ * ξ ^ p) ^ 2) := by ring
    _ = ((1 / M₁) * ξ ^ (p - 1)) / (1 + (M₂ / M₁) * ξ ^ (2 * p)) := by rw [hpref, hsq]
    _ = (((1 / M₁) * ξ ^ (p - 1)) * (M₁ * ξ ^ (1 - p))) /
          ((1 + (M₂ / M₁) * ξ ^ (2 * p)) * (M₁ * ξ ^ (1 - p))) :=
        (mul_div_mul_right _ _ hscale.ne').symm
    _ = 1 / (M₁ * ξ ^ (1 - p) + M₂ * ξ ^ (1 + p)) := by rw [hnum, hden]

private lemma tan_envelope_of_barrier_le {M₁ M₂ α y θ B : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hα : 0 < α) (hy_nn : 0 ≤ y) (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 2)
    (hθ_eq : (Real.sqrt (M₁ * M₂) / α) * B = θ) (hB : 0 < y →
      (1 / ((1 / α) * Real.sqrt (M₁ * M₂))) * Real.arctan (Real.sqrt (M₂ / M₁) * y ^ (1 / α)) ≤ B) :
    y ≤ (Real.sqrt (M₁ / M₂) * Real.tan θ) ^ α := by
  rcases eq_or_lt_of_le hy_nn with rfl | hy_pos
  · exact Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt).le) _
  · let ω : ℝ := Real.sqrt (M₁ * M₂) / α
    have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr (mul_pos hM₁ hM₂)) hα
    have hatan_le : Real.arctan (Real.sqrt (M₂ / M₁) * y ^ (1 / α)) ≤ θ := by
      have hmul := mul_le_mul_of_nonneg_left (hB hy_pos) hω_pos.le
      have hleft : ω * ((1 / ((1 / α) * Real.sqrt (M₁ * M₂))) *
          Real.arctan (Real.sqrt (M₂ / M₁) * y ^ (1 / α))) =
          Real.arctan (Real.sqrt (M₂ / M₁) * y ^ (1 / α)) := by dsimp only [ω]; field_simp
      linarith
    have htan_le : Real.sqrt (M₂ / M₁) * y ^ (1 / α) ≤ Real.tan θ := by
      have h := Real.strictMonoOn_tan.monotoneOn
        ⟨Real.neg_pi_div_two_lt_arctan _, hatan_le.trans_lt hθ_lt⟩
        ⟨by linarith [Real.pi_pos], hθ_lt⟩ hatan_le
      rwa [Real.tan_arctan] at h
    have hs_pos : 0 < Real.sqrt (M₂ / M₁) := Real.sqrt_pos.mpr (div_pos hM₂ hM₁)
    have hrpow_le : y ^ (1 / α) ≤ Real.sqrt (M₁ / M₂) * Real.tan θ := by
      calc y ^ (1 / α) = (Real.sqrt (M₂ / M₁))⁻¹ * (Real.sqrt (M₂ / M₁) * y ^ (1 / α)) := by
            rw [inv_mul_cancel_left₀ hs_pos.ne']
        _ ≤ (Real.sqrt (M₂ / M₁))⁻¹ * Real.tan θ :=
            mul_le_mul_of_nonneg_left htan_le (inv_pos.mpr hs_pos).le
        _ = Real.sqrt (M₁ / M₂) * Real.tan θ := by rw [← Real.sqrt_inv, inv_div]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hy_pos.le _) hrpow_le hα.le
    rwa [← Real.rpow_mul hy_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one] at hpow

private lemma antitoneOn_of_ac_nonpos_on_pos
    {V g : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hg_int : IntervalIntegrable g volume 0 T)
    (hV_rep' : ∀ t ∈ Set.Icc 0 T, V t = V 0 + ∫ s in (0 : ℝ)..t, g s)
    (hV_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ V t)
    (hg_nonpos : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), 0 < V s → g s ≤ 0) :
    AntitoneOn V (Set.Icc 0 T) := by
  have hV_cont : ContinuousOn V (Set.Icc 0 T) :=
    IsAbsolutelyContinuousOn.continuousOn hT.le ⟨g, hg_int, hV_rep'⟩
  intro a ha b hb hab; by_contra hlt; push Not at hlt
  let S : Set ℝ := Set.Icc a b ∩ V ⁻¹' Set.Iic (V a)
  have hS_closed : IsClosed S :=
    (hV_cont.mono (Set.Icc_subset_Icc ha.1 hb.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
  let τ : ℝ := sSup S
  have hτ_mem : τ ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, le_rfl⟩ hS_bdd
  have hτb : τ < b := lt_of_le_of_ne hτ_mem.1.2 fun h ↦ by
    have hVb : V b ≤ V a := h ▸ hτ_mem.2; linarith
  have hτ_Icc : τ ∈ Set.Icc 0 T := ⟨ha.1.trans hτ_mem.1.1, hτ_mem.1.2.trans hb.2⟩
  have hV_pos_Ioo : ∀ u ∈ Set.Ioo τ b, 0 < V u := fun u hu ↦ by
    have hu_not : u ∉ S := fun h ↦ absurd (le_csSup hS_bdd h) (not_le.mpr hu.1)
    have hVa_lt : V a < V u := not_le.mp fun hle ↦
      hu_not ⟨⟨hτ_mem.1.1.trans hu.1.le, hu.2.le⟩, hle⟩
    exact (hV_nonneg a ha).trans_lt hVa_lt
  have hsub_int : V b - V τ = ∫ s in τ..b, g s := by
    rw [hV_rep' b hb, hV_rep' τ hτ_Icc, add_sub_add_left_eq_sub]
    have h1 : IntervalIntegrable g volume 0 τ := hg_int.mono_set (by
      rw [uIcc_of_le hτ_Icc.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right hτ_Icc.2)
    have h2 : IntervalIntegrable g volume τ b := hg_int.mono_set (by
      rw [uIcc_of_le hτb.le, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc hτ_Icc.1 hb.2)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]
  have hint_nonpos : ∫ s in τ..b, g s ≤ 0 := by
    rw [intervalIntegral.integral_of_le hτb.le]
    refine setIntegral_nonpos_ae measurableSet_Ioc ?_
    rw [ae_restrict_iff' measurableSet_Icc] at hg_nonpos
    have hae_ne : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hg_nonpos, hae_ne] with s hs hsb hsmem
    exact hs ⟨hτ_Icc.1.trans hsmem.1.le, hsmem.2.trans hb.2⟩
      (hV_pos_Ioo s ⟨hsmem.1, hsmem.2.lt_of_ne hsb⟩)
  have hVτ_le : V τ ≤ V a := hτ_mem.2; linarith

/-- **Absolutely continuous scalar fixed-time comparison bound**: if `V : ℝ → ℝ` is nonnegative
and absolutely continuous on `[0, T]` with Bochner derivative `g` satisfying
`g s ≤ -(M₁ * (V s) ^ (1 - 1 / α) + M₂ * (V s) ^ (1 + 1 / α))` almost everywhere on
`{s ∈ [0, T] | 0 < V s}` (`0 < M₁`, `0 < M₂`, `1 < α`), then `V` is antitone on `[0, T]`, obeys
the exact tangent trajectory envelope on `(0, α * π / (2 √(M₁ * M₂))) ∩ [0, T]`, and vanishes
for all `t ∈ [0, T]` with `t ≥ α * π / (2 √(M₁ * M₂))`. -/
theorem scalar_fixedTime_tan_bound_of_ac
    {V g : ℝ → ℝ} {T M₁ M₂ α : ℝ} (hT : 0 < T)
    (hg_int : IntervalIntegrable g volume 0 T)
    (hV_rep : ∀ t ∈ Set.Icc 0 T, V t - V 0 = ∫ s in (0 : ℝ)..t, g s)
    (hV_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ V t)
    (hg_ineq : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      0 < V s → g s ≤ -(M₁ * (V s) ^ (1 - 1 / α) + M₂ * (V s) ^ (1 + 1 / α)))
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hα : 1 < α) :
    (∀ t ∈ Set.Icc 0 T, 0 < t → t < α * Real.pi / (2 * Real.sqrt (M₁ * M₂)) →
      V t ≤ (Real.sqrt (M₁ / M₂) *
        Real.tan (Real.pi / 2 - (Real.sqrt (M₁ * M₂) / α) * t)) ^ α) ∧
    (∀ t ∈ Set.Icc 0 T, α * Real.pi / (2 * Real.sqrt (M₁ * M₂)) ≤ t → V t = 0) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hp : 0 < 1 / α := div_pos one_pos hα_pos
  have hV_rep' : ∀ t ∈ Set.Icc 0 T, V t = V 0 + ∫ s in (0 : ℝ)..t, g s :=
    fun t ht ↦ by linarith [hV_rep t ht]
  have hV_ac : AbsolutelyContinuousOnInterval V 0 T := by
    have hint := hg_int.absolutelyContinuousOnInterval_intervalIntegral' (c := 0) left_mem_uIcc
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ V 0) 0 T :=
      (LipschitzWith.const (V 0)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact (hconst.add hint).congr fun t ht ↦ by
      rw [uIcc_of_le hT.le] at ht; exact (hV_rep' t ht).symm
  have hg_nonpos : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), 0 < V s → g s ≤ 0 := by
    filter_upwards [hg_ineq] with s hs hVs_pos
    have hsum_nn : 0 ≤ M₁ * (V s) ^ (1 - 1 / α) + M₂ * (V s) ^ (1 + 1 / α) := by positivity
    linarith [hs hVs_pos]
  have hV_anti : AntitoneOn V (Set.Icc 0 T) :=
    antitoneOn_of_ac_nonpos_on_pos hT hg_int hV_rep' hV_nonneg hg_nonpos
  let F : ℝ → ℝ := fun ξ ↦
    (1 / ((1 / α) * Real.sqrt (M₁ * M₂))) * Real.arctan (Real.sqrt (M₂ / M₁) * ξ ^ (1 / α))
  let Tmax : ℝ := α * Real.pi / (2 * Real.sqrt (M₁ * M₂))
  have hF_bound : ∀ t ∈ Set.Icc 0 T, 0 < V t → F (V t) ≤ F (V 0) - t := by
    intro t ht hVt; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · linarith
    have hV_pos_Icc : ∀ s ∈ Set.Icc 0 t, 0 < V s := fun s hs ↦
      hVt.trans_le (hV_anti ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2)
    have hV_sub_ac : AbsolutelyContinuousOnInterval V 0 t :=
      hV_ac.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2)
    have hcomp_ac : AbsolutelyContinuousOnInterval (F ∘ V) 0 t :=
      hV_sub_ac.comp_of_contDiffAt fun _ ⟨s, hs, hEq⟩ ↦ by
        rw [uIcc_of_le ht.1] at hs; rw [← hEq]
        exact contDiffAt_const.mul (ContDiffAt.comp (g := Real.arctan)
          (f := fun x : ℝ ↦ Real.sqrt (M₂ / M₁) * x ^ (1 / α)) (V s)
          Real.contDiff_arctan.contDiffAt
          (contDiffAt_const.mul (Real.contDiffAt_rpow_const (Or.inl (hV_pos_Icc s hs).ne'))))
    have hftc : ∫ s in (0 : ℝ)..t, deriv (F ∘ V) s = F (V t) - F (V 0) := by
      simpa only [Function.comp_apply] using hcomp_ac.integral_deriv_eq_sub
    have hae_le : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)), deriv (F ∘ V) s ≤ -1 := by
      have hae_v := IsAbsolutelyContinuousOn.ae_hasDerivAt ht.1
        (hg_int.mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2))
        (fun s hs ↦ hV_rep' s ⟨hs.1, hs.2.trans ht.2⟩)
      have hae_g := ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) hg_ineq
      filter_upwards [hae_v, hae_g, ae_restrict_mem measurableSet_Icc] with s hds hgs hsmem
      have hVs_pos : 0 < V s := hV_pos_Icc s hsmem
      rw [((hasDerivAt_arctan_barrier hM₁ hM₂ hp hVs_pos).comp s hds).deriv]
      have hD_pos : 0 < M₁ * (V s) ^ (1 - 1 / α) + M₂ * (V s) ^ (1 + 1 / α) := by positivity
      calc (1 / (M₁ * (V s) ^ (1 - 1 / α) + M₂ * (V s) ^ (1 + 1 / α))) * g s
          ≤ (1 / (M₁ * (V s) ^ (1 - 1 / α) + M₂ * (V s) ^ (1 + 1 / α))) *
              -(M₁ * (V s) ^ (1 - 1 / α) + M₂ * (V s) ^ (1 + 1 / α)) :=
            mul_le_mul_of_nonneg_left (hgs hVs_pos) (div_pos one_pos hD_pos).le
        _ = -1 := by field_simp
    have hint_le : ∫ s in (0 : ℝ)..t, deriv (F ∘ V) s ≤ ∫ _ in (0 : ℝ)..t, (-1 : ℝ) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact setIntegral_mono_ae_restrict hcomp_ac.intervalIntegrable_deriv.1
        (intervalIntegrable_const (c := (-1 : ℝ))).1
        (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hae_le)
    rw [hftc, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le; linarith
  have hTmax_pos : 0 < Tmax := div_pos (mul_pos hα_pos Real.pi_pos) (by positivity)
  have hF_V0_lt : F (V 0) < Tmax := by
    calc F (V 0) < (1 / ((1 / α) * Real.sqrt (M₁ * M₂))) * (Real.pi / 2) :=
          mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two _) (by positivity)
      _ = Tmax := by dsimp only [Tmax]; field_simp
  have hzero_ge : ∀ t ∈ Set.Icc 0 T, Tmax ≤ t → V t = 0 := by
    intro t ht hge
    have hTmax_Icc : Tmax ∈ Set.Icc 0 T := ⟨hTmax_pos.le, hge.trans ht.2⟩
    have hVTmax_zero : V Tmax = 0 := by
      by_contra hne
      have hVT_pos : 0 < V Tmax := lt_of_le_of_ne (hV_nonneg Tmax hTmax_Icc) (Ne.symm hne)
      have hle := hF_bound Tmax hTmax_Icc hVT_pos
      have hF_VT_pos : 0 < F (V Tmax) := mul_pos (by positivity) (Real.arctan_pos.mpr
        (mul_pos (Real.sqrt_pos.mpr (div_pos hM₂ hM₁)) (Real.rpow_pos_of_pos hVT_pos _)))
      linarith
    exact le_antisymm (hVTmax_zero ▸ hV_anti hTmax_Icc ht hge) (hV_nonneg t ht)
  refine ⟨fun t ht ht_pos ht_lt ↦ ?_, hzero_ge⟩
  let ω : ℝ := Real.sqrt (M₁ * M₂) / α
  have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr (mul_pos hM₁ hM₂)) hα_pos
  have hω_prod : ω * Tmax = Real.pi / 2 := by dsimp only [ω, Tmax]; field_simp
  refine tan_envelope_of_barrier_le hM₁ hM₂ hα_pos (hV_nonneg t ht)
    (by linarith [mul_lt_mul_of_pos_left ht_lt hω_pos]) (by linarith [mul_pos hω_pos ht_pos])
    (by change ω * (Tmax - t) = Real.pi / 2 - ω * t; rw [mul_sub, hω_prod])
    (fun hVt_pos ↦ by linarith [hF_bound t ht hVt_pos])

end ACComparison

/-! ## 4. Explicit Forward Euler Discretization Bounds and Witnesses -/

section EulerDiscretization

private lemma lyapunov_tan_bound_of_isDiffInclusionSolOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {Ψ : H → Set H} (hΨ : IsMarchaudMap Ψ) {zStar : H} {Ξ : H → ℝ}
    (hΞ_zero : Ξ zStar = 0) (hΞ_pos : ∀ z ≠ zStar, 0 < Ξ z)
    (hΞ_lip : ∀ z : H, VariationalAnalysis.IsLocallyLipschitzAt Ξ z)
    (hΞ_reg : IsClarkeRegular Ξ)
    {M₁ M₂ α : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hα : 1 < α)
    (hΞ_ineq : ∀ z ≠ zStar, ∀ x ∈ clarkeInclusionDeriv Ψ Ξ z,
      x ≤ -(M₁ * (Ξ z) ^ (1 - 1 / α) + M₂ * (Ξ z) ^ (1 + 1 / α)))
    {T : ℝ} (hT : 0 < T) {γ : ℝ → H} (hγ : IsDiffInclusionSolOn (fun z ↦ -Ψ z) T γ) :
    (∀ t ∈ Set.Icc 0 T, Ξ (γ t) ≤ Ξ (γ 0)) ∧
    (∀ t ∈ Set.Icc 0 T, 0 < t → t < α * Real.pi / (2 * Real.sqrt (M₁ * M₂)) →
      Ξ (γ t) ≤ (Real.sqrt (M₁ / M₂) *
        Real.tan (Real.pi / 2 - (Real.sqrt (M₁ * M₂) / α) * t)) ^ α) ∧
    (∀ t ∈ Set.Icc 0 T, α * Real.pi / (2 * Real.sqrt (M₁ * M₂)) ≤ t → Ξ (γ t) = 0) := by
  obtain ⟨v, hv_int, hγ_rep, hv_ae⟩ := hγ
  obtain ⟨M, hM_lip⟩ := IsDiffInclusionSolOn.lipschitzOnWith_of_isLocallyBounded
    (isMarchaudMap_neg hΨ).isLocallyBounded hT.le ⟨v, hv_int, hγ_rep, hv_ae⟩
  have hae_vbdd : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ M := by
    have hae_ne : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), t ≠ T := by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact (show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff, measure_singleton]).mono fun _ ht _ ↦ ht
    filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv_int hγ_rep,
      ae_restrict_mem measurableSet_Icc, hae_ne] with t hdt htmem htT
    have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (γ (t + h) - γ t)) (𝓝[>] 0) (𝓝 (v t)) :=
      hdt.tendsto_slope_zero_right.congr fun h ↦ by simp [add_comm t h]
    refine le_of_tendsto hslope.norm ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (htmem.2.lt_of_ne htT))] with h ⟨hh0, hhb⟩
    have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hM_lip)
      (t + h) ⟨htmem.1.trans (by linarith), by linarith⟩ t htmem
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh0]
    rw [dist_eq_norm, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh0] at hdist
    exact (mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hh0.le)).trans_eq
      (by field_simp [hh0.ne'])
  obtain ⟨g, hg_int, hΞ_rep, hg_ae⟩ :=
    isConservativeField_clarkeGradSubdiff_of_isClarkeRegular hΞ_lip hΞ_reg T hT γ v
      ⟨M, hae_vbdd⟩ hv_int hγ_rep
  have hV_rep : ∀ t ∈ Set.Icc 0 T, Ξ (γ t) - Ξ (γ 0) = ∫ s in (0 : ℝ)..t, g s :=
    fun t ht ↦ by linarith [hΞ_rep t ht]
  have hV_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ Ξ (γ t) := fun t _ ↦ by
    by_cases hz : γ t = zStar
    · rw [hz, hΞ_zero]
    · exact (hΞ_pos (γ t) hz).le
  have hg_ineq : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      0 < Ξ (γ s) → g s ≤ -(M₁ * (Ξ (γ s)) ^ (1 - 1 / α) + M₂ * (Ξ (γ s)) ^ (1 + 1 / α)) := by
    filter_upwards [hv_ae, hg_ae] with s hvs hgs hVs_pos
    have hne : γ s ≠ zStar := fun h ↦ by rw [h, hΞ_zero] at hVs_pos; exact lt_irrefl 0 hVs_pos
    exact hΞ_ineq (γ s) hne (g s) ⟨v s, by simpa using hvs, fun d hd ↦ (hgs d hd).symm⟩
  have hg_nonpos : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), 0 < Ξ (γ s) → g s ≤ 0 := by
    filter_upwards [hg_ineq] with s hs hVs_pos
    have hsum_nn : 0 ≤ M₁ * (Ξ (γ s)) ^ (1 - 1 / α) + M₂ * (Ξ (γ s)) ^ (1 + 1 / α) := by positivity
    linarith [hs hVs_pos]
  obtain ⟨htan, hzero⟩ :=
    scalar_fixedTime_tan_bound_of_ac hT hg_int hV_rep hV_nn hg_ineq hM₁ hM₂ hα
  have hanti := antitoneOn_of_ac_nonpos_on_pos hT hg_int
    (fun t ht ↦ by linarith [hV_rep t ht]) hV_nn hg_nonpos
  exact ⟨fun t ht ↦ hanti ⟨le_rfl, hT.le⟩ ht ht.1, htan, hzero⟩

private def radialCutoff {H : Type*} [NormedAddCommGroup H] (zStar : H) (R : ℝ) (x : H) : ℝ :=
  max 0 (min 1 (R + 1 - ‖x - zStar‖))

private lemma continuous_radialCutoff {H : Type*} [NormedAddCommGroup H] (zStar : H) (R : ℝ) :
    Continuous (radialCutoff zStar R) :=
  continuous_const.max (continuous_const.min
    (continuous_const.sub (continuous_norm.comp (continuous_id.sub continuous_const))))

private lemma radialCutoff_nonneg {H : Type*} [NormedAddCommGroup H] (zStar : H) (R : ℝ) (x : H) :
    0 ≤ radialCutoff zStar R x := le_max_left 0 _

private lemma radialCutoff_le_one {H : Type*} [NormedAddCommGroup H] (zStar : H) (R : ℝ) (x : H) :
    radialCutoff zStar R x ≤ 1 := max_le zero_le_one (min_le_left 1 _)

private lemma radialCutoff_eq_one_of_le {H : Type*} [NormedAddCommGroup H] {zStar : H} {R : ℝ}
    {x : H} (hx : ‖x - zStar‖ ≤ R) : radialCutoff zStar R x = 1 := by
  dsimp only [radialCutoff]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma radialCutoff_eq_zero_of_ge {H : Type*} [NormedAddCommGroup H] {zStar : H} {R : ℝ}
    {x : H} (hx : R + 1 ≤ ‖x - zStar‖) : radialCutoff zStar R x = 0 := by
  dsimp only [radialCutoff]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma isMarchaudMap_smul_radialCutoff {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {F : H → Set H} (hF : IsMarchaudMap F) (zStar : H) (R : ℝ) :
    IsMarchaudMap (fun x ↦ (radialCutoff zStar R x) • F x) := by
  rw [isMarchaudMap_iff]
  refine ⟨fun x ↦ (hF.nonempty x).smul_set, fun x ↦ (hF.convex x).smul _, ?_, ?_⟩
  · rw [hasClosedGraphSetValued_iff, ← isSeqClosed_iff_isClosed]
    intro seq p hmem hlim
    have hx_lim : Tendsto (fun n ↦ (seq n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
    have hw_lim : Tendsto (fun n ↦ (seq n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
    have hχ_lim : Tendsto (fun n ↦ radialCutoff zStar R (seq n).1) atTop
        (𝓝 (radialCutoff zStar R p.1)) :=
      (continuous_radialCutoff zStar R).continuousAt.tendsto.comp hx_lim
    rcases eq_or_lt_of_le (radialCutoff_nonneg zStar R p.1) with hχ0 | hχ_pos
    · obtain ⟨U, hU, M, hM⟩ := hF.isLocallyBounded p.1
      have hw0 : Tendsto (fun n ↦ (seq n).2) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (by simpa [← hχ0] using hχ_lim.abs.const_mul (max M 0))
        filter_upwards [hx_lim.eventually hU] with n hxn
        obtain ⟨v, hv, hvw⟩ := hmem n
        rw [← hvw, norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left ((hM _ hxn v hv).trans (le_max_left M 0))
          (abs_nonneg _)).trans_eq (mul_comm _ _)
      obtain ⟨v₀, hv₀⟩ := hF.nonempty p.1
      exact ⟨v₀, hv₀, by simp [← hχ0, tendsto_nhds_unique hw_lim hw0]⟩
    · have hev_pos : ∀ᶠ n in atTop, 0 < radialCutoff zStar R (seq n).1 :=
        hχ_lim.eventually (Ioi_mem_nhds hχ_pos)
      let vs : ℕ → H := fun n ↦ (radialCutoff zStar R (seq n).1)⁻¹ • (seq n).2
      have hvs_mem : ∀ᶠ n in atTop, vs n ∈ F (seq n).1 := by
        filter_upwards [hev_pos] with n hn
        obtain ⟨v, hv, hvw⟩ := hmem n
        dsimp only [vs]; rwa [← hvw, inv_smul_smul₀ hn.ne']
      obtain ⟨N, hN⟩ := eventually_atTop.mp hvs_mem
      exact ⟨(radialCutoff zStar R p.1)⁻¹ • p.2,
        hF.hasClosedGraph.mem_of_tendsto (hx_lim.comp (tendsto_add_atTop_nat N))
          (((hχ_lim.inv₀ hχ_pos.ne').smul hw_lim).comp (tendsto_add_atTop_nat N))
          fun k ↦ hN (k + N) (Nat.le_add_left N k),
        smul_inv_smul₀ hχ_pos.ne' p.2⟩
  · rw [isLocallyBoundedSetValued_iff]
    intro x; obtain ⟨U, hU, M, hM⟩ := hF.isLocallyBounded x
    refine ⟨U, hU, max M 0, fun y hy w hw ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := hw
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg zStar R y)]
    exact (mul_le_mul (radialCutoff_le_one zStar R y) ((hM y hy v hv).trans (le_max_left M 0))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma norm_sub_lt_of_lyapunov_lt {H : Type*} [NormedAddCommGroup H]
    {z zStar : H} {Ξ : H → ℝ} {c E ε : ℝ} (hc : 0 < c) (hE : 0 ≤ E) (hε : 0 < ε)
    (hgrowth : c * ‖z - zStar‖ ^ 2 ≤ Ξ z) (hlt : Ξ z < E ^ 2 + c * ε ^ 2) :
    ‖z - zStar‖ < E / Real.sqrt c + ε := by
  have hdiv : ‖z - zStar‖ ^ 2 < (E ^ 2 + c * ε ^ 2) / c :=
    (lt_div_iff₀' hc).mpr (hgrowth.trans_lt hlt)
  have hsq1 : ‖z - zStar‖ ^ 2 < (E / Real.sqrt c) ^ 2 + ε ^ 2 := by
    rw [div_pow, Real.sq_sqrt hc.le]; convert hdiv using 1; field_simp
  have hnn : 0 ≤ (E / Real.sqrt c) * ε := mul_nonneg (div_nonneg hE (Real.sqrt_nonneg c)) hε.le
  have hsum_nn : 0 ≤ E / Real.sqrt c + ε :=
    add_nonneg (div_nonneg hE (Real.sqrt_nonneg c)) hε.le
  exact lt_of_pow_lt_pow_left₀ 2 hsum_nn (by nlinarith)

private lemma norm_sub_lt_of_lyapunov_lt_zero {H : Type*} [NormedAddCommGroup H]
    {z zStar : H} {Ξ : H → ℝ} {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hgrowth : c * ‖z - zStar‖ ^ 2 ≤ Ξ z) (hlt : Ξ z < c * ε ^ 2) :
    ‖z - zStar‖ < ε := by
  simpa using norm_sub_lt_of_lyapunov_lt hc le_rfl hε hgrowth (by simpa using hlt)

private lemma exists_padded_euler_traj
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ψ : H → Set H} (hΨ : IsMarchaudMap Ψ) {zStar : H} {R M₂ β : ℝ} (hβ : 0 < β)
    (hM₂_bnd : ∀ x ∈ Metric.closedBall zStar (R + 2),
      ∀ d ∈ (radialCutoff zStar R x) • (-Ψ x), ‖d‖ ≤ M₂)
    (hβM : β * M₂ ≤ 1)
    {z : ℕ → H} (hz_step : ∀ n : ℕ, z (n + 1) ∈ (fun w ↦ {w} + (β • Ψ w)) (z n))
    {k₀ m : ℕ} (hk₀ : z k₀ ∈ Metric.closedBall zStar R)
    (hm_mem : ∀ i < m, z (k₀ + i) ∈ Metric.closedBall zStar R) :
    ∃ (w d : ℕ → H),
      (∀ k ≤ m, w k = z (k₀ + k)) ∧
      (∀ k : ℕ, w (k + 1) = w k - β • d k) ∧
      (∀ k : ℕ, w k ∈ Metric.closedBall zStar (R + 2)) ∧
      (∀ k : ℕ, d k ∈ (radialCutoff zStar R (w k)) • (-Ψ (w k))) := by
  classical
  let H₂ : H → Set H := fun x ↦ (radialCutoff zStar R x) • (-Ψ x)
  have hH₂ : IsMarchaudMap H₂ := isMarchaudMap_smul_radialCutoff (isMarchaudMap_neg hΨ) zStar R
  have hstep_ex : ∀ n : ℕ, ∃ v ∈ Ψ (z n), z (n + 1) = z n + β • v := fun n ↦ by
    obtain ⟨_, hmem_eq, u, ⟨v, hv, rfl⟩, hplus⟩ := hz_step n
    rw [Set.mem_singleton_iff] at hmem_eq; exact ⟨v, hv, by rw [← hplus, hmem_eq]⟩
  let d_pref : ℕ → H := fun k ↦ -(hstep_ex (k₀ + k)).choose
  have hd_pref : ∀ k < m, d_pref k ∈ H₂ (z (k₀ + k)) ∧
      z (k₀ + k + 1) = z (k₀ + k) - β • d_pref k := fun k hk ↦ by
    have hle : ‖z (k₀ + k) - zStar‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hm_mem k hk
    refine ⟨?_, ?_⟩
    · dsimp only [H₂, d_pref]; rw [radialCutoff_eq_one_of_le hle, one_smul]
      exact Set.neg_mem_neg.mpr (hstep_ex (k₀ + k)).choose_spec.1
    · dsimp only [d_pref]; rw [smul_neg, sub_neg_eq_add]
      exact (hstep_ex (k₀ + k)).choose_spec.2
  let seq : ℕ → H × H := Nat.rec
    (z k₀, if h0 : 0 < m then d_pref 0 else (hH₂.nonempty (z k₀)).some)
    fun k p ↦
      let w_next := p.1 - β • p.2
      (w_next, if hk : k + 1 < m then d_pref (k + 1) else (hH₂.nonempty w_next).some)
  let w : ℕ → H := fun k ↦ (seq k).1
  let d : ℕ → H := fun k ↦ (seq k).2
  have hw_pref : ∀ k ≤ m, w k = z (k₀ + k) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; have hk_lt : k < m := Nat.lt_of_succ_le hk
      change w k - β • d k = z (k₀ + (k + 1))
      rw [ih hk_lt.le, show d k = d_pref k by cases k <;> simp [d, seq, hk_lt],
        ← (hd_pref k hk_lt).2, Nat.add_assoc]
  have hd_mem : ∀ k : ℕ, d k ∈ H₂ (w k) := by
    intro k; cases k with
    | zero =>
      dsimp only [d, w, seq]; by_cases h0 : 0 < m
      · rw [dite_eq_left h0]; exact (hd_pref 0 h0).1
      · rw [dite_eq_right h0]; exact (hH₂.nonempty (z k₀)).some_mem
    | succ k =>
      dsimp only [d, w, seq]; by_cases hk : k + 1 < m
      · rw [dite_eq_left hk]
        exact (show (seq k).1 - β • (seq k).2 = z (k₀ + (k + 1)) from hw_pref (k + 1) hk.le) ▸
          (hd_pref (k + 1) hk).1
      · rw [dite_eq_right hk]; exact (hH₂.nonempty _).some_mem
  have hw_K₂ : ∀ k : ℕ, w k ∈ Metric.closedBall zStar (R + 2) := by
    intro k; induction k with
    | zero => exact Metric.closedBall_subset_closedBall (by linarith) hk₀
    | succ k ih =>
      change w k - β • d k ∈ Metric.closedBall zStar (R + 2)
      by_cases hle : ‖w k - zStar‖ ≤ R + 1
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hd_norm := hM₂_bnd (w k) ih (d k) (hd_mem k)
        have hstep_norm : ‖(w k - zStar) - β • d k‖ ≤ ‖w k - zStar‖ + β * ‖d k‖ :=
          (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hβ.le])
        rw [show w k - β • d k - zStar = (w k - zStar) - β • d k by abel]
        linarith [mul_le_mul_of_nonneg_left hd_norm hβ.le]
      · push Not at hle
        have hd0 : d k = 0 := by
          have hmem := hd_mem k; dsimp only [H₂] at hmem
          rw [radialCutoff_eq_zero_of_ge hle.le,
            Set.zero_smul_set (hΨ.nonempty (w k)).neg] at hmem
          exact Set.mem_singleton_iff.mp hmem
        rw [hd0, smul_zero, sub_zero]; exact ih
  exact ⟨w, d, hw_pref, fun _ ↦ rfl, hw_K₂, hd_mem⟩

/-- **Explicit forward Euler fixed-time discretization theorem (Marchaud differential inclusions)**:
if `Ψ : H → Set H` is a Marchaud map on a finite-dimensional real inner product space `H` with
`0 ∈ Ψ zStar`, and `Ξ : H → ℝ` is continuous, positive definite, radially unbounded, locally
Lipschitz, Clarke regular, quadratically lower-bounded (`c * ‖z - zStar‖ ^ 2 ≤ Ξ z`), and
satisfies the two-term Clarke inclusion dissipation
`x ≤ -(M₁ * (Ξ z) ^ (1 - 1 / α) + M₂ * (Ξ z) ^ (1 + 1 / α))` for all `z ≠ zStar` and
`x ∈ ODE.clarkeInclusionDeriv Ψ Ξ z` (`0 < M₁, M₂`, `1 < α`), then for every `z₀ : H` and `ε > 0`,
for all sufficiently small step sizes `β ∈ Set.Ioc 0 βStar`, every explicit forward Euler sequence
`z (n + 1) ∈ {z n} + β • Ψ (z n)` with `z 0 = z₀` obeys the tangent decay envelope for
`1 ≤ n < nStar` and satisfies `‖z n - zStar‖ < ε` for all `n ≥ nStar`, where
`nStar = Nat.ceil (α * Real.pi / (2 * β * Real.sqrt (M₁ * M₂)))`. -/
theorem exists_stepsize_bound_fixedTime_euler
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {Ψ : H → Set H} (hΨ : IsMarchaudMap Ψ) {zStar : H} (hzStar : (0 : H) ∈ Ψ zStar)
    {Ξ : H → ℝ} (hΞ_cont : Continuous Ξ) (hΞ_zero : Ξ zStar = 0)
    (hΞ_pos : ∀ z ≠ zStar, 0 < Ξ z)
    (hΞ_rad : ∀ R : ℝ, ∃ r > 0, ∀ z : H, r ≤ ‖z - zStar‖ → R ≤ Ξ z)
    (hΞ_lip : ∀ z : H, VariationalAnalysis.IsLocallyLipschitzAt Ξ z)
    (hΞ_reg : IsClarkeRegular Ξ)
    {c M₁ M₂ α : ℝ} (hc : 0 < c) (hΞ_growth : ∀ z : H, c * ‖z - zStar‖ ^ 2 ≤ Ξ z)
    (hΞ_ineq : ∀ z ≠ zStar, ∀ x ∈ clarkeInclusionDeriv Ψ Ξ z,
      x ≤ -(M₁ * (Ξ z) ^ (1 - 1 / α) + M₂ * (Ξ z) ^ (1 + 1 / α)))
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hα : 1 < α)
    (z₀ : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ βStar > (0 : ℝ), ∀ β ∈ Set.Ioc (0 : ℝ) βStar, ∀ z : ℕ → H,
      z 0 = z₀ → (∀ n : ℕ, z (n + 1) ∈ (fun w ↦ {w} + (β • Ψ w)) (z n)) →
      let nStar : ℕ := Nat.ceil (α * Real.pi / (2 * β * Real.sqrt (M₁ * M₂)))
      (∀ n : ℕ, 1 ≤ n → n < nStar →
        ‖z n - zStar‖ < (1 / Real.sqrt c) *
          (Real.sqrt (M₁ / M₂) *
            Real.tan (Real.pi / 2 - (Real.sqrt (M₁ * M₂) / α) * (β * (n : ℝ)))) ^ (α / 2) + ε) ∧
      (∀ n : ℕ, nStar ≤ n → ‖z n - zStar‖ < ε) := by
  have _ := hzStar
  have hα_pos : 0 < α := zero_lt_one.trans hα
  let Tmax : ℝ := α * Real.pi / (2 * Real.sqrt (M₁ * M₂))
  have hTmax_pos : 0 < Tmax := div_pos (mul_pos hα_pos Real.pi_pos) (by positivity)
  let T : ℝ := Tmax + 1
  have hT_pos : 0 < T := by linarith
  let η_Ξ : ℝ := min 1 ((c * ε ^ 2) / 2)
  have hη_Ξ_pos : 0 < η_Ξ := lt_min one_pos (by positivity)
  have hη_Ξ_le1 : η_Ξ ≤ 1 := min_le_left _ _
  have hη_Ξ_lt_c : η_Ξ < c * ε ^ 2 :=
    (min_le_right _ _).trans_lt (half_lt_self (by positivity))
  let V₀ : ℝ := max (Ξ z₀) (c * ε ^ 2) + 2
  obtain ⟨r_rad, _, hrad⟩ := hΞ_rad (V₀ + 2)
  have hsublevel : ∀ z : H, Ξ z ≤ V₀ + 1 → z ∈ Metric.closedBall zStar r_rad := by
    intro z hz; rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hgt; push Not at hgt; have := hrad z hgt.le; linarith
  let R : ℝ := r_rad + 1
  let K₂ : Set H := Metric.closedBall zStar (R + 2)
  have hK₂ : IsCompact K₂ := isCompact_closedBall zStar (R + 2)
  obtain ⟨η_dist, hη_dist_pos, hη_dist⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK₂.uniformContinuousOn_of_continuous hΞ_cont.continuousOn)
      (η_Ξ / 2) (half_pos hη_Ξ_pos)
  let η : ℝ := min (1 / 2) η_dist
  have hη_pos : 0 < η := lt_min (by norm_num) hη_dist_pos
  let H₂ : H → Set H := fun x ↦ (radialCutoff zStar R x) • (-Ψ x)
  have hH₂ : IsMarchaudMap H₂ := isMarchaudMap_smul_radialCutoff (isMarchaudMap_neg hΨ) zStar R
  obtain ⟨ε_ub, hε_ub_pos, δ, hδ_pos, happrox⟩ :=
    exists_stepsize_approx_diffInclusionSolOn hH₂ hK₂ hT_pos hη_pos
  obtain ⟨M₂_bnd, hM₂_nn, hM₂_bnd⟩ := hH₂.isLocallyBounded.exists_bound_on_isCompact hK₂
  let βStar : ℝ := min (min ε_ub (1 / 3)) ((1 / 4) / (M₂_bnd + 1))
  have hβStar_pos : 0 < βStar :=
    lt_min (lt_min hε_ub_pos (by norm_num)) (div_pos (by norm_num) (by linarith))
  refine ⟨βStar, hβStar_pos, fun β hβ z hz₀ hz_step ↦ ?_⟩
  have hβ_pos : 0 < β := hβ.1
  have hβ_le_ub : β ≤ ε_ub := hβ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hβ_le_third : β ≤ 1 / 3 := hβ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hβM_quarter : β * M₂_bnd ≤ 1 / 4 := by
    have hle : β ≤ (1 / 4) / (M₂_bnd + 1) := hβ.2.trans (min_le_right _ _)
    calc β * M₂_bnd ≤ ((1 / 4) / (M₂_bnd + 1)) * (M₂_bnd + 1) :=
          mul_le_mul hle (by linarith) hM₂_nn (by positivity)
      _ = 1 / 4 := by field_simp
  have hβM : β * M₂_bnd ≤ 1 := by linarith
  let nStar : ℕ := Nat.ceil (α * Real.pi / (2 * β * Real.sqrt (M₁ * M₂)))
  have hnStar_eq : nStar = Nat.ceil (Tmax / β) := by dsimp only [nStar, Tmax]; congr 1; ring
  have hnStar_pos : 1 ≤ nStar := by
    rw [hnStar_eq, Nat.one_le_iff_ne_zero]
    exact (Nat.ceil_pos.mpr (div_pos hTmax_pos hβ_pos)).ne'
  have hTmax_le_nStar : Tmax ≤ β * (nStar : ℝ) := by
    rw [hnStar_eq]; exact (div_le_iff₀' hβ_pos).mp (Nat.le_ceil _)
  have hnStar_succ_lt : β * ((nStar + 1 : ℕ) : ℝ) < T := by
    have hlt : ((nStar : ℕ) : ℝ) < Tmax / β + 1 := by
      rw [hnStar_eq]; exact Nat.ceil_lt_add_one (div_pos hTmax_pos hβ_pos).le
    have hmul := mul_lt_mul_of_pos_left hlt hβ_pos
    rw [mul_add, mul_div_cancel₀ _ hβ_pos.ne', mul_one] at hmul; push_cast; linarith
  have hblock : ∀ k₀ : ℕ, Ξ (z k₀) ≤ V₀ →
      (∀ j ≤ nStar + 1, Ξ (z (k₀ + j)) ≤ Ξ (z k₀) + η_Ξ) ∧
      (∀ j : ℕ, 1 ≤ j → j < nStar →
        Ξ (z (k₀ + j)) < (Real.sqrt (M₁ / M₂) *
          Real.tan (Real.pi / 2 - (Real.sqrt (M₁ * M₂) / α) * (β * (j : ℝ)))) ^ α +
          c * ε ^ 2) ∧
      (∀ j : ℕ, nStar ≤ j → j ≤ nStar + 1 → Ξ (z (k₀ + j)) < c * ε ^ 2) := by
    intro k₀ hk₀
    have hstep_pos : ∀ _ : ℕ, 0 < β := fun _ ↦ hβ_pos
    have hstep_div : ¬ Summable (fun _ : ℕ ↦ β) :=
      fun hs ↦ hβ_pos.ne' ((summable_const_iff (a := β)).mp hs)
    have hprefix : ∀ m ≤ nStar + 1, Ξ (z (k₀ + m)) ≤ Ξ (z k₀) + η_Ξ ∧
        (1 ≤ m → β * (m : ℝ) < Tmax →
          Ξ (z (k₀ + m)) < (Real.sqrt (M₁ / M₂) *
            Real.tan (Real.pi / 2 - (Real.sqrt (M₁ * M₂) / α) * (β * (m : ℝ)))) ^ α +
            c * ε ^ 2) ∧
        (Tmax ≤ β * (m : ℝ) → Ξ (z (k₀ + m)) < c * ε ^ 2) := by
      intro m; induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm_le; cases m with
        | zero =>
          refine ⟨by simp [hη_Ξ_pos.le], fun h1 _ ↦ by omega, fun hge ↦ by
            simp only [Nat.cast_zero, mul_zero] at hge; linarith⟩
        | succ m' =>
          have hm'_le : m' ≤ nStar + 1 := Nat.le_of_succ_le hm_le
          have hmem_pref : ∀ i < m' + 1, z (k₀ + i) ∈ Metric.closedBall zStar R := fun i hi ↦
            Metric.closedBall_subset_closedBall (by linarith)
              (hsublevel _ (by linarith [(ih i hi (hi.le.trans hm_le)).1]))
          have hk₀_R : z k₀ ∈ Metric.closedBall zStar R := by
            simpa using hmem_pref 0 (Nat.zero_lt_succ m')
          obtain ⟨w, d, hw_pref, hstep_w, hw_K₂, hd_mem⟩ :=
            exists_padded_euler_traj hΨ hβ_pos hM₂_bnd hβM hz_step hk₀_R hmem_pref
          obtain ⟨γ, hγ_sol, hγ_K₂, hγ_dist⟩ :=
            happrox w d (fun _ ↦ β) hstep_pos hstep_div (fun _ ↦ hβ_le_ub) hstep_w hw_K₂
              (fun k ↦ subset_setValuedEnlargement hδ_pos.le (w k) (hd_mem k))
          have htm_pos : 0 < β * ((m' + 1 : ℕ) : ℝ) := by positivity
          have htm_le_T : β * ((m' + 1 : ℕ) : ℝ) ≤ T :=
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hm_le) hβ_pos.le).trans
              hnStar_succ_lt.le
          have hclk : ∀ k : ℕ, ProbabilityTheory.stepClock (fun _ : ℕ ↦ β) k = β * (k : ℝ) := by
            intro k; rw [ProbabilityTheory.stepClock_def, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]; ring
          have hw_ball : ∀ i ≤ m' + 1, w i ∈ Metric.closedBall zStar (r_rad + 1 / 4) := by
            intro i hi; rcases Nat.lt_or_eq_of_le hi with hi_lt | rfl
            · rw [hw_pref i hi_lt.le]
              exact Metric.closedBall_subset_closedBall (by linarith)
                (hsublevel _ (by linarith [(ih i hi_lt (hi_lt.le.trans hm_le)).1]))
            · have hwm'_mem : w m' ∈ Metric.closedBall zStar r_rad := by
                rw [hw_pref m' (Nat.le_succ m')]
                exact hsublevel _ (by linarith [(ih m' (Nat.lt_succ_self m') hm'_le).1])
              rw [Metric.mem_closedBall, dist_eq_norm] at hwm'_mem ⊢; rw [hstep_w m']
              have hd_norm := hM₂_bnd (w m') (hw_K₂ m') (d m') (hd_mem m')
              have hstep_norm : ‖(w m' - zStar) - β • d m'‖ ≤ ‖w m' - zStar‖ + β * ‖d m'‖ :=
                (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hβ_pos.le])
              rw [show w m' - β • d m' - zStar = (w m' - zStar) - β • d m' by abel]
              linarith [mul_le_mul_of_nonneg_left hd_norm hβ_pos.le]
          have hγ_R : ∀ t ∈ Set.Icc 0 (β * ((m' + 1 : ℕ) : ℝ)),
              γ t ∈ Metric.closedBall zStar R := by
            intro t ht
            have hint_mem : ProbabilityTheory.interpolatedPath (fun _ : ℕ ↦ β) w t ∈
                Metric.closedBall zStar (r_rad + 1 / 4) := by
              rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
              · rw [ProbabilityTheory.interpolatedPath_zero]; exact hw_ball 0 (Nat.zero_le _)
              · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
                · rw [← hclk (m' + 1), ProbabilityTheory.interpolatedPath_stepClock hstep_pos]
                  exact hw_ball (m' + 1) le_rfl
                · set j := ProbabilityTheory.stepClockIndex (fun _ : ℕ ↦ β) t
                  have hcell := ProbabilityTheory.stepClockIndex_spec hstep_pos hstep_div ht_pos
                  have hj_lt : j < m' + 1 := by
                    have hlt_clk : ProbabilityTheory.stepClock (fun _ : ℕ ↦ β) j <
                        ProbabilityTheory.stepClock (fun _ : ℕ ↦ β) (m' + 1) := by
                      rw [hclk (m' + 1)]; exact hcell.1.trans_lt ht_lt
                    exact (ProbabilityTheory.stepClock_strictMono hstep_pos).lt_iff_lt.mp hlt_clk
                  rw [ProbabilityTheory.interpolatedPath_eq_on_Icc hstep_pos w
                    ⟨hcell.1, hcell.2.le⟩, hclk j]
                  let θ : ℝ := (t - β * (j : ℝ)) / β
                  have hθ_nn : 0 ≤ θ := div_nonneg (sub_nonneg.mpr (hclk j ▸ hcell.1)) hβ_pos.le
                  have hθ_le1 : θ ≤ 1 := by
                    rw [div_le_one hβ_pos]; have h2 := hcell.2.le; rw [hclk (j + 1)] at h2
                    push_cast at h2; linarith
                  rw [show w j + θ • (w (j + 1) - w j) = (1 - θ) • w j + θ • w (j + 1) by
                    rw [sub_smul, one_smul, smul_sub]; abel]
                  exact (convex_closedBall zStar (r_rad + 1 / 4)) (hw_ball j hj_lt.le)
                    (hw_ball (j + 1) hj_lt) (sub_nonneg.mpr hθ_le1) hθ_nn (sub_add_cancel 1 θ)
            have hd_t :
                dist (ProbabilityTheory.interpolatedPath (fun _ : ℕ ↦ β) w t) (γ t) ≤ 1 / 2 :=
              (hγ_dist t ⟨ht.1, ht.2.trans htm_le_T⟩).le.trans (min_le_left _ _)
            rw [Metric.mem_closedBall, dist_eq_norm] at hint_mem ⊢
            rw [dist_eq_norm, norm_sub_rev] at hd_t
            have htri : ‖γ t - zStar‖ ≤
                ‖γ t - ProbabilityTheory.interpolatedPath (fun _ : ℕ ↦ β) w t‖ +
                ‖ProbabilityTheory.interpolatedPath (fun _ : ℕ ↦ β) w t - zStar‖ :=
              (norm_add_le _ _).trans_eq' (by abel_nf)
            dsimp only [R]; linarith
          have hγ_orig : IsDiffInclusionSolOn (fun x ↦ -Ψ x) (β * ((m' + 1 : ℕ) : ℝ)) γ := by
            obtain ⟨v, hv_int, hγ_rep, hv_ae⟩ := hγ_sol.mono htm_pos.le htm_le_T
            refine ⟨v, hv_int, hγ_rep, ?_⟩
            filter_upwards [hv_ae, ae_restrict_mem measurableSet_Icc] with t hvt htmem
            have hle : ‖γ t - zStar‖ ≤ R := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hγ_R t htmem
            have hH₂_eq : H₂ (γ t) = -Ψ (γ t) := by
              dsimp only [H₂]; rw [radialCutoff_eq_one_of_le hle, one_smul]
            rwa [← hH₂_eq]
          obtain ⟨hγ_noninc, hγ_tan, hγ_zero⟩ := lyapunov_tan_bound_of_isDiffInclusionSolOn
            hΨ hΞ_zero hΞ_pos hΞ_lip hΞ_reg hM₁ hM₂ hα hΞ_ineq htm_pos hγ_orig
          have hd0 : dist (z k₀) (γ 0) < η_dist := by
            have h := hγ_dist 0 ⟨le_rfl, hT_pos.le⟩
            rw [ProbabilityTheory.interpolatedPath_zero, hw_pref 0 (Nat.zero_le _),
              Nat.add_zero] at h
            exact h.trans_le (min_le_right _ _)
          have hΞ0_diff : |Ξ (z k₀) - Ξ (γ 0)| < η_Ξ / 2 :=
            hη_dist (z k₀) (Metric.closedBall_subset_closedBall (by linarith) hk₀_R)
              (γ 0) (hγ_K₂ 0 ⟨le_rfl, hT_pos.le⟩) hd0
          have hdtm : dist (z (k₀ + (m' + 1))) (γ (β * ((m' + 1 : ℕ) : ℝ))) < η_dist := by
            have h := hγ_dist (β * ((m' + 1 : ℕ) : ℝ)) ⟨htm_pos.le, htm_le_T⟩
            rw [← hclk (m' + 1), ProbabilityTheory.interpolatedPath_stepClock hstep_pos,
              hw_pref (m' + 1) le_rfl, hclk (m' + 1)] at h
            exact h.trans_le (min_le_right _ _)
          have hΞm_diff : |Ξ (z (k₀ + (m' + 1))) - Ξ (γ (β * ((m' + 1 : ℕ) : ℝ)))| < η_Ξ / 2 :=
            hη_dist (z (k₀ + (m' + 1))) (hw_pref (m' + 1) le_rfl ▸ hw_K₂ (m' + 1))
              (γ (β * ((m' + 1 : ℕ) : ℝ))) (hγ_K₂ _ ⟨htm_pos.le, htm_le_T⟩) hdtm
          have h1 := (abs_lt.mp hΞ0_diff).1
          have h2 := (abs_lt.mp hΞm_diff).2
          refine ⟨by linarith [hγ_noninc (β * ((m' + 1 : ℕ) : ℝ)) ⟨htm_pos.le, le_rfl⟩],
            fun _ htm_lt ↦ by
              linarith [hγ_tan (β * ((m' + 1 : ℕ) : ℝ)) ⟨htm_pos.le, le_rfl⟩ htm_pos htm_lt],
            fun htm_ge ↦ by
              linarith [hγ_zero (β * ((m' + 1 : ℕ) : ℝ)) ⟨htm_pos.le, le_rfl⟩ htm_ge]⟩
    refine ⟨fun j hj ↦ (hprefix j hj).1, fun j hj1 hjn ↦ (hprefix j (by omega)).2.1 hj1 ?_,
      fun j hjn1 hjn2 ↦ (hprefix j hjn2).2.2 ?_⟩
    · rw [hnStar_eq] at hjn; exact (lt_div_iff₀' hβ_pos).mp (Nat.lt_ceil.mp hjn)
    · exact hTmax_le_nStar.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hjn1) hβ_pos.le)
  have hΞ0_le : Ξ (z 0) ≤ V₀ := by
    rw [hz₀]; dsimp only [V₀]; linarith [le_max_left (Ξ z₀) (c * ε ^ 2)]
  have hΞ_all_le : ∀ m : ℕ, Ξ (z m) ≤ V₀ := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases le_or_gt m nStar with hm_le | hm_gt
      · have h1 := (hblock 0 hΞ0_le).1 m (by omega); rw [Nat.zero_add, hz₀] at h1
        dsimp only [V₀]; linarith [le_max_left (Ξ z₀) (c * ε ^ 2)]
      · have h3 :=
          (hblock (m - nStar) (ih (m - nStar) (by omega))).2.2 nStar le_rfl (Nat.le_succ nStar)
        rw [Nat.sub_add_cancel hm_gt.le] at h3
        dsimp only [V₀]; linarith [le_max_right (Ξ z₀) (c * ε ^ 2)]
  refine ⟨fun n hn1 hnn ↦ ?_, fun n hnn ↦ ?_⟩
  · have htan_n := (hblock 0 hΞ0_le).2.1 n hn1 hnn; rw [Nat.zero_add] at htan_n
    let θ : ℝ := Real.pi / 2 - (Real.sqrt (M₁ * M₂) / α) * (β * (n : ℝ))
    have htn_lt : β * (n : ℝ) < Tmax := by
      change n < nStar at hnn; rw [hnStar_eq] at hnn
      exact (lt_div_iff₀' hβ_pos).mp (Nat.lt_ceil.mp hnn)
    let ω : ℝ := Real.sqrt (M₁ * M₂) / α
    have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr (mul_pos hM₁ hM₂)) hα_pos
    have hω_prod : ω * Tmax = Real.pi / 2 := by dsimp only [ω, Tmax]; field_simp
    have hθ_pos : 0 < θ := by
      change 0 < Real.pi / 2 - ω * (β * (n : ℝ)); linarith [mul_lt_mul_of_pos_left htn_lt hω_pos]
    have hθ_lt : θ < Real.pi / 2 := by
      change Real.pi / 2 - ω * (β * (n : ℝ)) < Real.pi / 2
      linarith [mul_pos hω_pos (show 0 < β * (n : ℝ) by positivity)]
    let B : ℝ := Real.sqrt (M₁ / M₂) * Real.tan θ
    have hB_nn : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _)
      (Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt).le
    have hpow_eq : B ^ α = (B ^ (α / 2)) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul hB_nn]; congr 1; ring
    rw [one_div_mul_eq_div]
    exact norm_sub_lt_of_lyapunov_lt hc (Real.rpow_nonneg hB_nn _) hε
      (hΞ_growth (z n)) (by rwa [← hpow_eq])
  · have hzero_n :=
      (hblock (n - nStar) (hΞ_all_le (n - nStar))).2.2 nStar le_rfl (Nat.le_succ nStar)
    rw [Nat.sub_add_cancel hnn] at hzero_n
    exact norm_sub_lt_of_lyapunov_lt_zero hc hε (hΞ_growth (z n)) hzero_n

/-- **Explicit forward Euler fixed-time discretization theorem (upper semicontinuous inclusions)**:
specialization of `ODE.exists_stepsize_bound_fixedTime_euler` to an upper semicontinuous set-valued
map `Ψ : H → Set H` with nonempty, convex, compact values. -/
theorem exists_stepsize_bound_fixedTime_euler_of_usc
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {Ψ : H → Set H} (hne : ∀ z : H, (Ψ z).Nonempty)
    (hconv : ∀ z : H, Convex ℝ (Ψ z)) (hcomp : ∀ z : H, IsCompact (Ψ z))
    (husc : ∀ z : H, ∀ U : Set H, IsOpen U → Ψ z ⊆ U → ∀ᶠ y in 𝓝 z, Ψ y ⊆ U)
    {zStar : H} (hzStar : (0 : H) ∈ Ψ zStar)
    {Ξ : H → ℝ} (hΞ_cont : Continuous Ξ) (hΞ_zero : Ξ zStar = 0)
    (hΞ_pos : ∀ z ≠ zStar, 0 < Ξ z)
    (hΞ_rad : ∀ R : ℝ, ∃ r > 0, ∀ z : H, r ≤ ‖z - zStar‖ → R ≤ Ξ z)
    (hΞ_lip : ∀ z : H, VariationalAnalysis.IsLocallyLipschitzAt Ξ z)
    (hΞ_reg : IsClarkeRegular Ξ)
    {c M₁ M₂ α : ℝ} (hc : 0 < c) (hΞ_growth : ∀ z : H, c * ‖z - zStar‖ ^ 2 ≤ Ξ z)
    (hΞ_ineq : ∀ z ≠ zStar, ∀ x ∈ clarkeInclusionDeriv Ψ Ξ z,
      x ≤ -(M₁ * (Ξ z) ^ (1 - 1 / α) + M₂ * (Ξ z) ^ (1 + 1 / α)))
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hα : 1 < α)
    (z₀ : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ βStar > (0 : ℝ), ∀ β ∈ Set.Ioc (0 : ℝ) βStar, ∀ z : ℕ → H,
      z 0 = z₀ → (∀ n : ℕ, z (n + 1) ∈ (fun w ↦ {w} + (β • Ψ w)) (z n)) →
      let nStar : ℕ := Nat.ceil (α * Real.pi / (2 * β * Real.sqrt (M₁ * M₂)))
      (∀ n : ℕ, 1 ≤ n → n < nStar → ‖z n - zStar‖ < (1 / Real.sqrt c) *
        (Real.sqrt (M₁ / M₂) *
          Real.tan (Real.pi / 2 - (Real.sqrt (M₁ * M₂) / α) * (β * (n : ℝ)))) ^ (α / 2) + ε) ∧
      (∀ n : ℕ, nStar ≤ n → ‖z n - zStar‖ < ε) :=
  exists_stepsize_bound_fixedTime_euler
    (isMarchaudMap_of_upperSemicontinuous hne hconv hcomp husc) hzStar
    hΞ_cont hΞ_zero hΞ_pos hΞ_rad hΞ_lip hΞ_reg hc hΞ_growth hΞ_ineq hM₁ hM₂ hα z₀ hε

/-- **Explicit forward Euler fixed-time discretization theorem (`C¹` single-valued vector fields)**:
specialization of `ODE.exists_stepsize_bound_fixedTime_euler_of_usc` to a continuous single-valued
vector field `f : H → H` with `f zStar = 0` and a `C¹` Lyapunov function `Ξ : H → ℝ` satisfying
`Ξ' z (f z) ≤ -(M₁ * (Ξ z) ^ (1 - 1 / α) + M₂ * (Ξ z) ^ (1 + 1 / α))` for all `z ≠ zStar`. -/
theorem exists_stepsize_bound_fixedTime_euler_singleValued
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} (hf_cont : Continuous f) {zStar : H} (hf_zero : f zStar = 0)
    {Ξ : H → ℝ} {Ξ' : H → H →L[ℝ] ℝ} (hΞ_zero : Ξ zStar = 0)
    (hΞ_pos : ∀ z ≠ zStar, 0 < Ξ z)
    (hΞ_rad : ∀ R : ℝ, ∃ r > 0, ∀ z : H, r ≤ ‖z - zStar‖ → R ≤ Ξ z)
    (hΞ_deriv : ∀ z : H, HasFDerivAt Ξ (Ξ' z) z) (hΞ'_cont : Continuous Ξ')
    {c M₁ M₂ α : ℝ} (hc : 0 < c) (hΞ_growth : ∀ z : H, c * ‖z - zStar‖ ^ 2 ≤ Ξ z)
    (hΞ_ineq : ∀ z ≠ zStar,
      Ξ' z (f z) ≤ -(M₁ * (Ξ z) ^ (1 - 1 / α) + M₂ * (Ξ z) ^ (1 + 1 / α)))
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hα : 1 < α)
    (z₀ : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ βStar > (0 : ℝ), ∀ β ∈ Set.Ioc (0 : ℝ) βStar, ∀ z : ℕ → H,
      z 0 = z₀ → (∀ n : ℕ, z (n + 1) = z n + β • f (z n)) →
      let nStar : ℕ := Nat.ceil (α * Real.pi / (2 * β * Real.sqrt (M₁ * M₂)))
      (∀ n : ℕ, 1 ≤ n → n < nStar → ‖z n - zStar‖ <
        (1 / Real.sqrt c) * (Real.sqrt (M₁ / M₂) *
          Real.tan (Real.pi / 2 - (Real.sqrt (M₁ * M₂) / α) * (β * (n : ℝ)))) ^ (α / 2) + ε) ∧
      (∀ n : ℕ, nStar ≤ n → ‖z n - zStar‖ < ε) := by
  have hΞ_lip : ∀ z : H, VariationalAnalysis.IsLocallyLipschitzAt Ξ z := by
    intro z₀'
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hΞ'_cont.continuousAt 1 one_pos
    have hlip_on : LipschitzOnWith ⟨1 + ‖Ξ' z₀'‖, by positivity⟩ Ξ (Metric.ball z₀' r) :=
      (convex_ball z₀' r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun z _ ↦ (hΞ_deriv z).hasFDerivWithinAt) fun z hz ↦ by
          change ‖Ξ' z‖ ≤ 1 + ‖Ξ' z₀'‖
          have hd : ‖Ξ' z - Ξ' z₀'‖ ≤ 1 := by simpa [dist_eq_norm] using (hball hz).le
          have htri := norm_add_le (Ξ' z - Ξ' z₀') (Ξ' z₀')
          rw [sub_add_cancel] at htri
          linarith
    refine ⟨1 + ‖Ξ' z₀'‖, by positivity, Metric.ball z₀' r, Metric.ball_mem_nhds z₀' hr,
      fun y hy w hw ↦ ?_⟩
    rw [← Real.dist_eq, ← dist_eq_norm]; exact hlip_on.dist_le_mul y hy w hw
  have hΞ_strict : ∀ z : H, HasStrictFDerivAt Ξ (Ξ' z) z := fun z ↦
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (Eventually.of_forall hΞ_deriv)
      hΞ'_cont.continuousAt
  obtain ⟨βStar, hβStar, hmain⟩ := exists_stepsize_bound_fixedTime_euler_of_usc
    (Ψ := fun w ↦ {f w}) (fun _ ↦ Set.singleton_nonempty _) (fun _ ↦ convex_singleton _)
    (fun _ ↦ isCompact_singleton)
    (fun z U hU hsub ↦ (hf_cont.continuousAt.tendsto.eventually
      (hU.mem_nhds (Set.singleton_subset_iff.mp hsub))).mono fun y hy ↦
        Set.singleton_subset_iff.mpr hy)
    (Set.mem_singleton_iff.mpr hf_zero.symm)
    (continuous_iff_continuousAt.mpr fun z ↦ (hΞ_deriv z).continuousAt)
    hΞ_zero hΞ_pos hΞ_rad hΞ_lip
    (isClarkeRegular_of_hasFDerivAt hΞ_deriv hΞ'_cont) hc hΞ_growth
    (fun z hz x hx ↦ by
      rw [clarkeInclusionDeriv_singleton_of_hasStrictFDerivAt f (hΞ_strict z),
        Set.mem_singleton_iff] at hx
      exact hx ▸ hΞ_ineq z hz)
    hM₁ hM₂ hα z₀ hε
  refine ⟨βStar, hβStar, fun β hβ z hz₀ hz_step ↦ hmain β hβ z hz₀ fun n ↦ ?_⟩
  exact ⟨z n, Set.mem_singleton _, β • f (z n),
    Set.smul_mem_smul_set (Set.mem_singleton _), (hz_step n).symm⟩

/-- **Non-vacuity witness for explicit Euler fixed-time discretization**: on `ℝ`, the Polyakov
vector field `ODE.polyakovField` (`f(x) = -(|x|^(-1/2) + |x|^(1/2)) * x`) satisfies all hypotheses
of `ODE.exists_stepsize_bound_fixedTime_euler_singleValued` with `Ξ(x) = x ^ 2`, `c = 1`,
`M₁ = 2`, `M₂ = 2`, and `α = 4`. -/
theorem exists_stepsize_bound_fixedTime_euler_witness (x₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ βStar > (0 : ℝ), ∀ β ∈ Set.Ioc (0 : ℝ) βStar, ∀ z : ℕ → ℝ,
      z 0 = x₀ → (∀ n : ℕ, z (n + 1) = z n + β • polyakovField (z n)) →
      let nStar : ℕ := Nat.ceil (4 * Real.pi / (2 * β * Real.sqrt (2 * 2)))
      (∀ n : ℕ, 1 ≤ n → n < nStar →
        ‖z n - 0‖ < (1 / Real.sqrt 1) *
          (Real.sqrt (2 / 2) *
            Real.tan (Real.pi / 2 - (Real.sqrt (2 * 2) / 4) * (β * (n : ℝ)))) ^ ((4 : ℝ) / 2) +
            ε) ∧
      (∀ n : ℕ, nStar ≤ n → ‖z n - 0‖ < ε) := by
  let Ξ : ℝ → ℝ := fun x ↦ x ^ 2
  let Ξ' : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * x)
  have hΞ'_cont : Continuous Ξ' := by
    rw [Metric.continuous_iff]; intro x δ hδ
    refine ⟨δ / 2, half_pos hδ, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have hsub : Ξ' y - Ξ' x = ContinuousLinearMap.toSpanSingleton ℝ (2 * (y - x)) := by
      ext; simp [Ξ', mul_sub]
    rw [hsub]
    have hnorm_le : ‖ContinuousLinearMap.toSpanSingleton ℝ (2 * (y - x))‖ ≤ 2 * ‖y - x‖ :=
      (by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs,
          abs_mul]
        exact (by norm_num; ring : |v| * (|2| * |y - x|) = 2 * |y - x| * |v|).le)
    linarith
  refine exists_stepsize_bound_fixedTime_euler_singleValued (Ξ := Ξ) (Ξ' := Ξ')
    continuous_polyakovField polyakovField_zero (by norm_num) (fun x hx ↦ sq_pos_of_ne_zero hx)
    (fun R ↦ ⟨max 1 (Real.sqrt (max R 0)), lt_of_lt_of_le one_pos (le_max_left _ _), fun x hx ↦ by
      rw [sub_zero, Real.norm_eq_abs] at hx
      have h1 : Real.sqrt (max R 0) ≤ |x| := (le_max_right _ _).trans hx
      exact (le_max_left R 0).trans (by
        simpa [Ξ, Real.sqrt_sq_eq_abs, sq_abs] using pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2)⟩)
    (fun x ↦ (by simpa using hasDerivAt_pow 2 x :
      HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x).hasFDerivAt)
    hΞ'_cont one_pos (fun x ↦ by simp [Ξ]) (fun x hx ↦ ?_) two_pos two_pos (by norm_num) x₀ hε
  have hx_sq : x ^ 2 = |x| ^ (2 : ℝ) := by rw [← sq_abs, ← Real.rpow_two]
  have hp1 : (x ^ 2) ^ (1 - 1 / (4 : ℝ)) = |x| ^ (3 / 2 : ℝ) := by
    rw [hx_sq, ← Real.rpow_mul (abs_nonneg x)]; norm_num
  have hp2 : (x ^ 2) ^ (1 + 1 / (4 : ℝ)) = |x| ^ (5 / 2 : ℝ) := by
    rw [hx_sq, ← Real.rpow_mul (abs_nonneg x)]; norm_num
  have hm1 : |x| ^ (-1 / 2 : ℝ) * x ^ 2 = |x| ^ (3 / 2 : ℝ) := by
    rw [hx_sq, ← Real.rpow_add (abs_pos.mpr hx)]; norm_num
  have hm2 : |x| ^ (1 / 2 : ℝ) * x ^ 2 = |x| ^ (5 / 2 : ℝ) := by
    rw [hx_sq, ← Real.rpow_add (abs_pos.mpr hx)]; norm_num
  simp only [Ξ', Ξ, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hp1, hp2]
  have hmul : polyakovField x * (2 * x) =
      -(2 * |x| ^ (3 / 2 : ℝ) + 2 * |x| ^ (5 / 2 : ℝ)) := by
    rw [polyakovField_apply, show -(|x| ^ (-1 / 2 : ℝ) + |x| ^ (1 / 2 : ℝ)) * x * (2 * x) =
      -2 * (|x| ^ (-1 / 2 : ℝ) * x ^ 2 + |x| ^ (1 / 2 : ℝ) * x ^ 2) by ring, hm1, hm2]; ring
  exact hmul.le

/-- **Step-size sharpness witness (large-step explicit Euler overshoot)**: for every fixed step
size `β > 0`, explicit forward Euler discretization `z (n + 1) = z n + β • ODE.polyakovField (z n)`
starting from `x₀ = max 1 ((2 / β) ^ 2)` strictly amplifies the distance to the origin at every
step (`x₀ ≤ ‖z n‖` and `‖z n‖ < ‖z (n + 1)‖` for all `n : ℕ`), so no single step size `β > 0`
yields global convergence to `0`. -/
theorem euler_large_step_overshoot_witness {β : ℝ} (hβ : 0 < β) :
    let x₀ : ℝ := max 1 ((2 / β) ^ 2)
    ∀ z : ℕ → ℝ, z 0 = x₀ → (∀ n : ℕ, z (n + 1) = z n + β • polyakovField (z n)) →
      (∀ n : ℕ, x₀ ≤ ‖z n‖) ∧ (∀ n : ℕ, ‖z n‖ < ‖z (n + 1)‖) ∧ (∀ n : ℕ, 1 ≤ ‖z n - 0‖) := by
  intro x₀ z hz₀ hz_step
  have hamp : ∀ y : ℝ, (2 / β) ^ 2 ≤ ‖y‖ → ‖y‖ < ‖y + β • polyakovField y‖ := by
    intro y hy; rw [Real.norm_eq_abs] at hy ⊢; rw [smul_eq_mul]
    have hy_pos : 0 < |y| := lt_of_lt_of_le (sq_pos_of_pos (div_pos two_pos hβ)) hy
    have hsqrt_le : 2 / β ≤ |y| ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (sq_nonneg _) hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_two, ← Real.rpow_mul (div_pos two_pos hβ).le,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h1
    have hprod_gt : 2 < β * (|y| ^ (-1 / 2 : ℝ) + |y| ^ (1 / 2 : ℝ)) := by
      have := mul_lt_mul_of_pos_left
        (by linarith [Real.rpow_pos_of_pos hy_pos (-1 / 2 : ℝ)] :
          2 / β < |y| ^ (-1 / 2 : ℝ) + |y| ^ (1 / 2 : ℝ)) hβ
      rwa [mul_div_cancel₀ _ hβ.ne'] at this
    let m : ℝ := 1 - β * (|y| ^ (-1 / 2 : ℝ) + |y| ^ (1 / 2 : ℝ))
    have hm_abs : 1 < |m| := by
      rw [abs_of_neg (by dsimp only [m]; linarith)]; dsimp only [m]; linarith
    have heq : y + β * polyakovField y = m * y := by
      dsimp only [m]; rw [polyakovField_apply]; ring
    rw [heq, Real.norm_eq_abs, abs_mul]; nlinarith
  have hge_x₀ : ∀ n : ℕ, x₀ ≤ ‖z n‖ := by
    intro n; induction n with
    | zero => rw [hz₀, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))]
    | succ n ih => rw [hz_step n]; exact ih.trans (hamp (z n) ((le_max_right _ _).trans ih)).le
  refine ⟨hge_x₀, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [hz_step n]; exact hamp (z n) ((le_max_right _ _).trans (hge_x₀ n))
  · rw [sub_zero]; exact (le_max_left _ _).trans (hge_x₀ n)

end EulerDiscretization

end ODE
