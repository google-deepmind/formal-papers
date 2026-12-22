module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_3.WeakIntegral
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import TauCeti.Analysis.Contour.Winding.Number.Basic

import PaperLib.Analysis.LocallyConvex.Bornological
import Mathlib.Analysis.Asymptotics.TVS
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Contour.Cauchy.HomologyFormula
import TauCeti.Analysis.Contour.HomologyCauchy

/-!
# Holomorphic Functions Valued in Quasi-Complete Locally Convex Spaces

Let `E` be a quasi-complete Hausdorff locally convex complex topological vector space and
`Ω ⊆ ℂ` be open. This module develops the foundational holomorphic theory for `E`-valued
functions `f : ℂ → E`, using Mathlib's genuine topological-vector-space differentiability
(`HasDerivAt`, `DifferentiableAt`, `DifferentiableOn`, and `deriv`):

* Weak holomorphy (`∀ ℓ : StrongDual ℂ E, DifferentiableOn ℂ (fun z ↦ ℓ (f z)) Ω`) is equivalent
  to strong holomorphy (`DifferentiableOn ℂ f Ω`).
* Holomorphic functions into `E` are infinitely complex differentiable (`deriv^[n] f`), satisfy the
  Cauchy integral formula on circles and on general closed piecewise-`C¹` null-homologous curves in
  `Ω`, and admit locally uniformly convergent Taylor series on every open disk contained in `Ω`.
* Bounded (or `z ↦ (z - z₀) • f z → 0`) isolated singularities are removable, and continuous
  `ℂ`-linear operators commute with all derivatives and Taylor coefficients.

## Main results

* `LocallyConvex.hasDerivAt_iff_tendsto_slope`: slope characterization of `HasDerivAt` in a
  complex topological vector space.
* `LocallyConvex.continuousOn_of_forall_strongDual_differentiableOn`: weak holomorphy implies
  continuity via Mackey's dual boundedness theorem.
* `LocallyConvex.hasDerivAt_lcsCircleIntegral_sub_zpow_smul`: complex differentiability of
  `E`-valued Cauchy-type circle integrals.
* `LocallyConvex.differentiableOn_iff_forall_strongDual`: equivalence of strong and weak
  holomorphy on an open set `Ω ⊆ ℂ`.
* `LocallyConvex.differentiableOn_iterated_deriv`: all iterated derivatives `deriv^[n] f` are
  holomorphic on `Ω`.
* `LocallyConvex.map_iterated_deriv`: continuous `ℂ`-linear maps commute with `deriv^[n]`.
* `LocallyConvex.lcsContourIntegral_eq_zero_of_isNullHomologous`: homology Cauchy theorem in `E`.
* `LocallyConvex.lcsContourIntegral_div_pow_eq_iterated_deriv`: homology Cauchy integral formula
  for all derivatives in `E`.
* `LocallyConvex.tendstoUniformlyOn_taylorSeries_of_differentiableOn`: uniform convergence of the
  Taylor series of `f` on compact subsets of any open disk `Metric.ball c R ⊆ Ω`.
* `LocallyConvex.exists_differentiableOn_extension_of_punctured`: removable singularity criterion
  for `E`-valued holomorphic functions.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

namespace LocallyConvex

/-! ### Topological vector space derivative API -/

section TVSDeriv

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E]

/-- Slope characterization of `HasDerivAt` for functions `ℂ → E` valued in a complex topological
vector space. -/
theorem hasDerivAt_iff_tendsto_slope {f : ℂ → E} {f' : E} {z₀ : ℂ} :
    HasDerivAt f f' z₀ ↔
      Tendsto (fun z ↦ (z - z₀)⁻¹ • (f z - f z₀)) (𝓝[≠] z₀) (𝓝 f') := by
  have h0 : ∀ᶠ p : ℂ × ℂ in 𝓝 z₀ ×ˢ pure z₀, p.1 - p.2 = 0 →
      f p.1 - f p.2 - ContinuousLinearMap.toSpanSingleton ℂ f' (p.1 - p.2) = 0 := by
    filter_upwards [Filter.mem_prod_iff.2 ⟨univ, univ_mem, {z₀}, mem_pure.2 rfl, Subset.rfl⟩]
      with p hp hsub
    have hp2 : p.2 = z₀ := hp.2
    have hp1 : p.1 = p.2 := sub_eq_zero.1 hsub
    simp [hp1, hp2]
  rw [hasDerivAt_iff_hasFDerivAt, HasFDerivAt, hasFDerivAtFilter_iff_isLittleOTVS,
    Asymptotics.isLittleOTVS_iff_tendsto_inv_smul h0, Filter.prod_pure, Filter.tendsto_map'_iff]
  change Tendsto (fun z ↦ (z - z₀)⁻¹ • (f z - f z₀ - (z - z₀) • f')) (𝓝 z₀) (𝓝 0) ↔ _
  have hrewrite :
      (fun z ↦ (z - z₀)⁻¹ • (f z - f z₀ - (z - z₀) • f')) =ᶠ[𝓝[≠] z₀]
        (fun z ↦ (z - z₀)⁻¹ • (f z - f z₀) - f') := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hne : z - z₀ ≠ 0 := sub_ne_zero.2 hz
    rw [smul_sub, inv_smul_smul₀ hne]
  have hzero_at : (z₀ - z₀)⁻¹ • (f z₀ - f z₀ - (z₀ - z₀) • f') = 0 := by simp
  constructor
  · intro h
    have hne : Tendsto (fun z ↦ (z - z₀)⁻¹ • (f z - f z₀ - (z - z₀) • f')) (𝓝[≠] z₀) (𝓝 0) :=
      h.mono_left nhdsWithin_le_nhds
    have hsub : Tendsto (fun z ↦ (z - z₀)⁻¹ • (f z - f z₀) - f') (𝓝[≠] z₀) (𝓝 0) :=
      hne.congr' hrewrite
    simpa [sub_add_cancel] using hsub.add_const f'
  · intro h
    have hsub : Tendsto (fun z ↦ (z - z₀)⁻¹ • (f z - f z₀) - f') (𝓝[≠] z₀) (𝓝 0) := by
      simpa [sub_self] using h.sub_const f'
    have hne : Tendsto (fun z ↦ (z - z₀)⁻¹ • (f z - f z₀ - (z - z₀) • f')) (𝓝[≠] z₀) (𝓝 0) :=
      hsub.congr' hrewrite.symm
    have hself :
        Tendsto (fun z ↦ (z - z₀)⁻¹ • (f z - f z₀ - (z - z₀) • f')) (pure z₀) (𝓝 0) := by
      rw [tendsto_pure_left]
      intro s hs
      simpa [hzero_at] using mem_of_mem_nhds hs
    have hsup : 𝓝[≠] z₀ ⊔ pure z₀ = 𝓝 z₀ := by
      rw [← nhdsWithin_singleton, ← nhdsWithin_union, compl_union_self, nhdsWithin_univ]
    rw [← hsup]
    exact hne.sup hself

/-- Continuous linear maps preserve `HasDerivAt` for functions `ℂ → E`. -/
theorem hasDerivAt_clm_comp {E₂ : Type*} [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂]
    [IsTopologicalAddGroup E₂] [ContinuousSMul ℂ E₂]
    (T : E →L[ℂ] E₂) {f : ℂ → E} {f' : E} {z₀ : ℂ} (hf : HasDerivAt f f' z₀) :
    HasDerivAt (fun z ↦ T (f z)) (T f') z₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have h := (T.continuous.tendsto f').comp hf
  refine h.congr fun z ↦ ?_
  simp only [Function.comp_apply, map_smul, map_sub]

/-- Continuous linear maps preserve `DifferentiableAt` on `ℂ → E`. -/
theorem differentiableAt_clm_comp {E₂ : Type*} [AddCommGroup E₂] [Module ℂ E₂]
    [TopologicalSpace E₂] [IsTopologicalAddGroup E₂] [ContinuousSMul ℂ E₂]
    (T : E →L[ℂ] E₂) {f : ℂ → E} {z₀ : ℂ} (hf : DifferentiableAt ℂ f z₀) :
    DifferentiableAt ℂ (fun z ↦ T (f z)) z₀ := by
  obtain ⟨f', hf'⟩ := hf
  exact (hasDerivAt_clm_comp T hf'.hasDerivAt).hasFDerivAt.differentiableAt

/-- Continuous linear maps preserve `DifferentiableOn` on an open set `Ω ⊆ ℂ`. -/
theorem differentiableOn_clm_comp_of_isOpen {E₂ : Type*} [AddCommGroup E₂] [Module ℂ E₂]
    [TopologicalSpace E₂] [IsTopologicalAddGroup E₂] [ContinuousSMul ℂ E₂]
    (T : E →L[ℂ] E₂) {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) :
    DifferentiableOn ℂ (fun z ↦ T (f z)) Ω := fun _ hz ↦
  (differentiableAt_clm_comp T (hf.differentiableAt (hΩ.mem_nhds hz))).differentiableWithinAt

/-- Uniqueness of `HasDerivAt` and computation of `deriv` in a Hausdorff complex TVS. -/
theorem hasDerivAt_deriv_eq [T2Space E] {f : ℂ → E} {f' : E} {z₀ : ℂ} (hf : HasDerivAt f f' z₀) :
    deriv f z₀ = f' := by
  rw [deriv, hf.hasFDerivAt.fderiv]
  simp

/-- Continuous linear maps commute with `deriv` at points of differentiability. -/
theorem map_deriv_of_differentiableAt {E₂ : Type*} [AddCommGroup E₂] [Module ℂ E₂]
    [TopologicalSpace E₂] [IsTopologicalAddGroup E₂] [ContinuousSMul ℂ E₂] [T2Space E₂]
    (T : E →L[ℂ] E₂) {f : ℂ → E} {z₀ : ℂ} (hf : DifferentiableAt ℂ f z₀) :
    T (deriv f z₀) = deriv (fun z ↦ T (f z)) z₀ := by
  have h1 : HasDerivAt f (deriv f z₀) z₀ := hf.hasFDerivAt.hasDerivAt
  exact (hasDerivAt_deriv_eq (hasDerivAt_clm_comp T h1)).symm

/-- `HasDerivAt` is preserved by eventual equality near `z₀`. -/
theorem hasDerivAt_congr_of_eventuallyEq {f g : ℂ → E} {f' : E} {z₀ : ℂ}
    (hf : HasDerivAt f f' z₀) (hfg : g =ᶠ[𝓝 z₀] f) :
    HasDerivAt g f' z₀ := by
  have hfz : g z₀ = f z₀ := hfg.eq_of_nhds
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  refine hf.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hfg] with z hz
  rw [hz, hfz]

/-- `deriv` depends only on the germ of `f` at `z₀`. -/
theorem deriv_congr_of_eventuallyEq [T2Space E] {f g : ℂ → E} {z₀ : ℂ} (hfg : f =ᶠ[𝓝 z₀] g) :
    deriv f z₀ = deriv g z₀ := by
  by_cases hf : DifferentiableAt ℂ f z₀
  · have hg : HasDerivAt g (deriv f z₀) z₀ :=
      hasDerivAt_congr_of_eventuallyEq hf.hasFDerivAt.hasDerivAt hfg.symm
    exact (hasDerivAt_deriv_eq hg).symm
  · have hg : ¬DifferentiableAt ℂ g z₀ := fun hg ↦
      hf (hasDerivAt_congr_of_eventuallyEq
        hg.hasFDerivAt.hasDerivAt hfg).hasFDerivAt.differentiableAt
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hg]

/-- Iterated `deriv^[n]` depends only on the germ of `f` at `z₀`. -/
theorem iterated_deriv_congr_of_eventuallyEq [T2Space E] {f g : ℂ → E} {z₀ : ℂ}
    (hfg : f =ᶠ[𝓝 z₀] g) (n : ℕ) :
    deriv^[n] f z₀ = deriv^[n] g z₀ := by
  induction n generalizing z₀ with
  | zero => exact hfg.eq_of_nhds
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine deriv_congr_of_eventuallyEq ?_
    obtain ⟨U, hU, hUopen, hUeq⟩ := eventually_nhds_iff.1 hfg
    refine eventually_nhds_iff.2 ⟨U, fun z hz ↦ ih (eventually_nhds_iff.2 ⟨U, hU, hUopen, hz⟩),
      hUopen, hUeq⟩

/-- `HasDerivAt` for sums of `E`-valued functions. -/
theorem hasDerivAt_add_tvs {f g : ℂ → E} {f' g' : E} {z₀ : ℂ}
    (hf : HasDerivAt f f' z₀) (hg : HasDerivAt g g' z₀) :
    HasDerivAt (fun z ↦ f z + g z) (f' + g') z₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hf hg ⊢
  refine (hf.add hg).congr fun z ↦ ?_
  rw [← smul_add]
  congr 1
  abel

/-- `HasDerivAt` for constant scalar multiples of `E`-valued functions. -/
theorem hasDerivAt_const_smul_tvs (c : ℂ) {f : ℂ → E} {f' : E} {z₀ : ℂ}
    (hf : HasDerivAt f f' z₀) :
    HasDerivAt (fun z ↦ c • f z) (c • f') z₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  refine (hf.const_smul c).congr fun z ↦ ?_
  rw [← smul_sub, smul_comm]

/-- `HasDerivAt` for scalar-function times vector-function multiplication `z ↦ φ z • f z`. -/
theorem hasDerivAt_smul_tvs {φ : ℂ → ℂ} {φ' : ℂ} {f : ℂ → E} {f' : E} {z₀ : ℂ}
    (hφ : HasDerivAt φ φ' z₀) (hf : HasDerivAt f f' z₀) :
    HasDerivAt (fun z ↦ φ z • f z) (φ' • f z₀ + φ z₀ • f') z₀ := by
  have hcont : Tendsto φ (𝓝[≠] z₀) (𝓝 (φ z₀)) :=
    hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope] at hφ hf ⊢
  have h1 : Tendsto (fun z ↦ ((z - z₀)⁻¹ * (φ z - φ z₀)) • f z₀) (𝓝[≠] z₀) (𝓝 (φ' • f z₀)) :=
    hφ.smul_const (f z₀)
  have h2 : Tendsto (fun z ↦ φ z • ((z - z₀)⁻¹ • (f z - f z₀))) (𝓝[≠] z₀) (𝓝 (φ z₀ • f')) :=
    hcont.smul hf
  refine (h1.add h2).congr fun z ↦ ?_
  rw [smul_comm (φ z), mul_smul, ← smul_add]
  congr 1
  simp only [smul_sub, sub_smul]
  abel

/-- `HasDerivAt` for a constant `E`-valued function. -/
theorem hasDerivAt_const_tvs (v : E) (z₀ : ℂ) :
    HasDerivAt (fun _ : ℂ ↦ v) 0 z₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  simp [tendsto_const_nhds]

end TVSDeriv

/-! ### Weak holomorphy implies continuity (via Mackey's theorem) -/

section WeakHolomorphy

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [T2Space E]

omit [T2Space E] in
/-- A function `f : ℂ → E` that is weakly complex differentiable at `z₀` within `s` is continuous at
`z₀` within `s` (for the strong locally convex topology on `E`). -/
theorem continuousWithinAt_of_forall_strongDual {f : ℂ → E} {s : Set ℂ} {z₀ : ℂ}
    (hf : ∀ ℓ : StrongDual ℂ E, DifferentiableWithinAt ℂ (fun z ↦ ℓ (f z)) s z₀) :
    ContinuousWithinAt f s z₀ := by
  have : PolynormableSpace ℂ E := polynormableSpace_complex
  have hws := PolynormableSpace.withSeminorms ℂ E
  rw [ContinuousWithinAt, hws.tendsto_nhds f (f z₀)]
  intro p ε hε
  -- Show by contradiction using a sequence `z n → z₀` in `s` with `p (f (z n) - f z₀) ≥ ε`.
  by_contra hnot
  have hseq : ∃ z : ℕ → ℂ, (∀ n, z n ∈ s ∧ dist (z n) z₀ < (1 : ℝ) / (n + 1 : ℕ) ∧
      ε ≤ p.val (f (z n) - f z₀)) := by
    refine Classical.axiomOfChoice (r := fun (n : ℕ) (z : ℂ) ↦
      z ∈ s ∧ dist z z₀ < (1 : ℝ) / (n + 1 : ℕ) ∧ ε ≤ p.val (f z - f z₀)) fun n ↦ ?_
    have hnhds : s ∩ Metric.ball z₀ ((1 : ℝ) / (n + 1 : ℕ)) ∈ 𝓝[s] z₀ :=
      inter_mem_nhdsWithin s (Metric.ball_mem_nhds z₀ (by positivity))
    by_contra hnone
    push Not at hnone
    apply hnot
    filter_upwards [hnhds] with z ⟨hzs, hzball⟩
    exact hnone z hzs (Metric.mem_ball.1 hzball)
  obtain ⟨z, hz⟩ := hseq
  have hztend : Tendsto z atTop (𝓝[s] z₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, .of_forall fun n ↦ (hz n).1⟩
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    exact eventually_atTop.2 ⟨N, fun n hn ↦
      lt_of_lt_of_le (hz n).2.1 ((one_div_le_one_div (by positivity) (by positivity)).2
        (by exact_mod_cast Nat.add_le_add_right hn 1) |>.trans hN.le)⟩
  -- Difference quotients `w n = ‖z n - z₀‖⁻¹ • (f (z n) - f z₀)` are weakly bounded, hence
  -- von Neumann bounded by Mackey's theorem.
  let w : ℕ → E := fun n ↦ ((‖z n - z₀‖ : ℂ))⁻¹ • (f (z n) - f z₀)
  have hvb : Bornology.IsVonNBounded ℂ (range w) := by
    rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded]
    intro ℓ
    obtain ⟨C, hC⟩ := (hf ℓ).isBigO_sub.bound
    have hev : ∀ᶠ n in atTop, ‖ℓ (w n)‖ ≤ max C 0 := by
      filter_upwards [hztend.eventually hC] with n hn
      simp only [w, map_smul, map_sub]
      rcases eq_or_ne (z n) z₀ with heq | hne
      · simp [heq]
      · have hpos : 0 < ‖z n - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
        rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀ hpos, mul_comm]
        exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
    obtain ⟨B, hB⟩ := (IsBoundedUnder.bddAbove_range (f := fun n ↦ ‖ℓ (w n)‖) ⟨max C 0, hev⟩)
    rw [isBounded_iff_forall_norm_le]
    refine ⟨B, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact hB ⟨n, rfl⟩
  obtain ⟨M, hM⟩ := hws.isVonNBounded_iff_seminorm_bddAbove.1 hvb p
  have hle : ∀ n, p.val (f (z n) - f z₀) ≤ max M 0 * ‖z n - z₀‖ := fun n ↦ by
    rcases eq_or_ne (z n) z₀ with heq | hne
    · simp [heq]
    · have hpos : 0 < ‖z n - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have hwM : p.val (w n) ≤ max M 0 := (hM ⟨w n, ⟨n, rfl⟩, rfl⟩).trans (le_max_left _ _)
      simp only [w, map_smul_eq_mul, norm_inv, Complex.norm_real, norm_norm] at hwM
      rwa [inv_mul_le_iff₀ hpos, mul_comm] at hwM
  have hlim : Tendsto (fun n ↦ max M 0 * ‖z n - z₀‖) atTop (𝓝 0) := by
    have hzn : Tendsto (fun n ↦ ‖z n - z₀‖) atTop (𝓝 0) := by
      simpa using ((tendsto_nhdsWithin_iff.1 hztend).1.sub_const z₀).norm
    simpa using hzn.const_mul (max M 0)
  have hsmall : ∀ᶠ n in atTop, max M 0 * ‖z n - z₀‖ < ε := (tendsto_order.1 hlim).2 ε hε
  obtain ⟨n, hn⟩ := hsmall.exists
  linarith [(hz n).2.2, hle n]

omit [T2Space E] in
/-- A weakly holomorphic function `f : ℂ → E` on `Ω` is continuous on `Ω`. -/
theorem continuousOn_of_forall_strongDual_differentiableOn {f : ℂ → E} {Ω : Set ℂ}
    (hf : ∀ ℓ : StrongDual ℂ E, DifferentiableOn ℂ (fun z ↦ ℓ (f z)) Ω) :
    ContinuousOn f Ω := fun z hz ↦
  continuousWithinAt_of_forall_strongDual fun ℓ ↦ hf ℓ z hz

/-! ### Complex differentiability of `E`-valued Cauchy-type circle integrals -/

/-- For a continuous function `f : ℂ → E` on `Metric.sphere c |R|` into a quasi-complete Hausdorff
locally convex complex space `E`, the Cauchy-type circle integral
`w ↦ lcsCircleIntegral (fun z ↦ (z - w) ^ n • f z) c R` is complex differentiable at every
`w ∉ Metric.sphere c |R|`, with derivative
`(-n : ℂ) • lcsCircleIntegral (fun z ↦ (z - w) ^ (n - 1) • f z) c R`. -/
theorem hasDerivAt_lcsCircleIntegral_sub_zpow_smul [QuasiCompleteSpace ℂ E] {f : ℂ → E}
    {c w : ℂ} {R : ℝ} {n : ℤ}
    (hf : ContinuousOn f (Metric.sphere c |R|)) (hw : w ∉ Metric.sphere c |R|) :
    HasDerivAt (fun x ↦ lcsCircleIntegral (fun z ↦ (z - x) ^ n • f z) c R)
      ((-n : ℂ) • lcsCircleIntegral (fun z ↦ (z - w) ^ (n - 1) • f z) c R) w := by
  have : PolynormableSpace ℂ E := polynormableSpace_complex
  have hws := PolynormableSpace.withSeminorms ℂ E
  -- Distance from `w` to the compact sphere is strictly positive.
  have hclosed : IsClosed (Metric.sphere c |R|) := Metric.isClosed_sphere
  obtain ⟨δ, hδ, hball_disj⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl w hw
  have hdist_ge : ∀ x ∈ Metric.ball w (δ / 2), ∀ z ∈ Metric.sphere c |R|, δ / 2 ≤ ‖z - x‖ := by
    intro x hx z hz
    have hzw : δ ≤ ‖z - w‖ := by
      by_contra hlt
      exact hball_disj (Metric.mem_ball.2 (by rw [dist_eq_norm]; linarith)) hz
    have hxw : ‖x - w‖ < δ / 2 := by rwa [← dist_eq_norm, ← Metric.mem_ball]
    have htri : ‖z - w‖ ≤ ‖z - x‖ + ‖x - w‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - x) (x - w)
    linarith
  have hcont_pow : ∀ (m : ℤ) (x : ℂ), x ∈ Metric.ball w (δ / 2) →
      ContinuousOn (fun z ↦ (z - x) ^ m • f z) (Metric.sphere c |R|) := by
    intro m x hx
    refine ContinuousOn.smul ?_ hf
    refine ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m fun z hz ↦ Or.inl ?_
    have := hdist_ge x hx z hz
    exact norm_pos_iff.1 (by dsimp; linarith)
  rw [hasDerivAt_iff_tendsto_slope, hws.tendsto_nhds]
  intro p ε hε
  -- `p ∘ f` is bounded on the compact sphere.
  have hp_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.sphere c |R|, p.val (f z) ≤ M := by
    rcases (Metric.sphere c |R|).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun z hz ↦ by simp [hemp] at hz⟩
    · obtain ⟨z₀, _, hz₀⟩ := (isCompact_sphere c |R|).exists_isMaxOn hne
        (p.property.comp_continuousOn hf)
      exact ⟨max (p.val (f z₀)) 0, le_max_right _ _, fun z hz ↦ (hz₀ hz).trans (le_max_left _ _)⟩
  obtain ⟨M, hM, hpM⟩ := hp_bdd
  -- For `x` near `w`, express the slope minus the derivative as a single circle integral of
  -- `((x - w)⁻¹ * ((z - x)^n - (z - w)^n) - (-n) * (z - w)^(n - 1)) • f z`.
  let φ : ℂ → ℂ → ℂ := fun z x ↦
    (x - w)⁻¹ * ((z - x) ^ n - (z - w) ^ n) - (-n : ℂ) * (z - w) ^ (n - 1)
  have hdiff_eq : ∀ x ∈ Metric.ball w (δ / 2) \ {w},
      (x - w)⁻¹ •
          (lcsCircleIntegral (fun z ↦ (z - x) ^ n • f z) c R -
            lcsCircleIntegral (fun z ↦ (z - w) ^ n • f z) c R) -
        (-n : ℂ) • lcsCircleIntegral (fun z ↦ (z - w) ^ (n - 1) • f z) c R =
      lcsCircleIntegral (fun z ↦ φ z x • f z) c R := by
    intro x ⟨hxball, hxw⟩
    have hcont_φ : ContinuousOn (fun z ↦ φ z x • f z) (Metric.sphere c |R|) := by
      refine ContinuousOn.smul ?_ hf
      have h1 : ContinuousOn (fun z ↦ (z - x) ^ n) (Metric.sphere c |R|) :=
        ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) n fun z hz ↦ Or.inl <|
          norm_pos_iff.1 (by dsimp; linarith [hdist_ge x hxball z hz])
      have h2 : ContinuousOn (fun z ↦ (z - w) ^ n) (Metric.sphere c |R|) :=
        ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) n fun z hz ↦ Or.inl <|
          norm_pos_iff.1 (by
            dsimp; linarith [hdist_ge w (Metric.mem_ball_self (by positivity)) z hz])
      have h3 : ContinuousOn (fun z ↦ (z - w) ^ (n - 1)) (Metric.sphere c |R|) :=
        ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) (n - 1) fun z hz ↦ Or.inl <|
          norm_pos_iff.1 (by
            dsimp; linarith [hdist_ge w (Metric.mem_ball_self (by positivity)) z hz])
      exact (continuousOn_const.mul (h1.sub h2)).sub (continuousOn_const.mul h3)
    rw [eq_iff_forall_strongDual]
    intro ℓ
    have hcx := hcont_pow n x hxball
    have hcw := hcont_pow n w (Metric.mem_ball_self (by positivity))
    have hcw1 := hcont_pow (n - 1) w (Metric.mem_ball_self (by positivity))
    rw [map_sub, map_smul, map_sub, map_smul, map_lcsCircleIntegral hcx ℓ,
      map_lcsCircleIntegral hcw ℓ, map_lcsCircleIntegral hcw1 ℓ, map_lcsCircleIntegral hcont_φ ℓ]
    have hi_x : CircleIntegrable (fun z ↦ ℓ ((z - x) ^ n • f z)) c R :=
      (ℓ.continuous.comp_continuousOn hcx).circleIntegrable'
    have hi_w : CircleIntegrable (fun z ↦ ℓ ((z - w) ^ n • f z)) c R :=
      (ℓ.continuous.comp_continuousOn hcw).circleIntegrable'
    have hi_w1 : CircleIntegrable (fun z ↦ ℓ ((z - w) ^ (n - 1) • f z)) c R :=
      (ℓ.continuous.comp_continuousOn hcw1).circleIntegrable'
    have hi_lhs :
        CircleIntegrable (fun z ↦ (x - w)⁻¹ • (ℓ ((z - x) ^ n • f z) - ℓ ((z - w) ^ n • f z)))
          c R := by
      have hc : ContinuousOn
          (fun z ↦ (x - w)⁻¹ • (ℓ ((z - x) ^ n • f z) - ℓ ((z - w) ^ n • f z)))
          (Metric.sphere c |R|) :=
        (continuousOn_const (c := (x - w)⁻¹)).smul
          ((ℓ.continuous.comp_continuousOn hcx).sub (ℓ.continuous.comp_continuousOn hcw))
      exact hc.circleIntegrable'
    have hi_rhs : CircleIntegrable (fun z ↦ (-n : ℂ) • ℓ ((z - w) ^ (n - 1) • f z)) c R := by
      have hc : ContinuousOn (fun z ↦ (-n : ℂ) • ℓ ((z - w) ^ (n - 1) • f z))
          (Metric.sphere c |R|) :=
        (continuousOn_const (c := (-n : ℂ))).smul (ℓ.continuous.comp_continuousOn hcw1)
      exact hc.circleIntegrable'
    rw [← circleIntegral.integral_sub hi_x hi_w, ← circleIntegral.integral_smul,
      ← circleIntegral.integral_smul, ← circleIntegral.integral_sub hi_lhs hi_rhs]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [φ, map_smul, smul_eq_mul]
    ring
  -- Extend `φ` continuously to `sphere c |R| × closedBall w (δ / 4)` by `ψ (z, w) = 0`.
  let ψ : ℂ × ℂ → ℂ := fun q ↦
    if q.2 = w then 0 else φ q.1 q.2
  have hψ_cont : ContinuousOn ψ (Metric.sphere c |R| ×ˢ Metric.closedBall w (δ / 4)) := by
    intro ⟨z, x⟩ ⟨hz, hx⟩
    have hxball : x ∈ Metric.ball w (δ / 2) :=
      Metric.closedBall_subset_ball (by linarith) hx
    have hzx : z - x ≠ 0 := norm_pos_iff.1 (by linarith [hdist_ge x hxball z hz])
    have hzw : z - w ≠ 0 :=
      norm_pos_iff.1 (by linarith [hdist_ge w (Metric.mem_ball_self (by positivity)) z hz])
    rcases eq_or_ne x w with hxw_eq | hxw
    · -- At `(z, w)`: use the mean-value inequality along the segment from `w` to `x'`.
      rw [hxw_eq]
      rw [ContinuousWithinAt, show ψ (z, w) = 0 by simp [ψ], Metric.tendsto_nhds]
      intro η hη
      have hderiv_cont :
          ContinuousAt (fun q : ℂ × ℂ ↦ (-n : ℂ) * (q.1 - q.2) ^ (n - 1)) (z, w) := by
        refine continuousAt_const.mul (ContinuousAt.zpow₀ ?_ (n - 1) (Or.inl hzw))
        exact continuousAt_fst.sub continuousAt_snd
      have hderiv_cont2 :
          ContinuousAt (fun q : ℂ × ℂ ↦ (-n : ℂ) * (q.1 - w) ^ (n - 1)) (z, w) := by
        refine continuousAt_const.mul (ContinuousAt.zpow₀ ?_ (n - 1) (Or.inl hzw))
        exact continuousAt_fst.sub continuousAt_const
      have hdiff_cont :
          ContinuousAt
            (fun q : ℂ × ℂ ↦ (-n : ℂ) * (q.1 - q.2) ^ (n - 1) - (-n : ℂ) * (q.1 - w) ^ (n - 1))
            (z, w) := hderiv_cont.sub hderiv_cont2
      have hdiff_at :
          Tendsto
            (fun q : ℂ × ℂ ↦ (-n : ℂ) * (q.1 - q.2) ^ (n - 1) - (-n : ℂ) * (q.1 - w) ^ (n - 1))
            (𝓝 (z, w)) (𝓝 0) := by
        simpa [sub_self] using hdiff_cont.tendsto
      obtain ⟨r, hr, hr_bound⟩ := Metric.tendsto_nhds_nhds.1 hdiff_at (η / 2) (half_pos hη)
      let r' : ℝ := min r (δ / 4)
      have hr' : 0 < r' := lt_min hr (by positivity)
      refine Filter.mem_of_superset (nhdsWithin_le_nhds (Metric.ball_mem_nhds (z, w) hr')) ?_
      rintro ⟨z', x'⟩ hq
      have hdist_q : dist (z', x') (z, w) < r' := Metric.mem_ball.1 hq
      have hdz : dist z' z < r' := lt_of_le_of_lt (le_max_left _ _) hdist_q
      have hdx : dist x' w < r' := lt_of_le_of_lt (le_max_right _ _) hdist_q
      change dist (ψ (z', x')) 0 < η
      rw [dist_zero_right]
      by_cases hx'w : x' = w
      · simp [ψ, hx'w, hη]
      · simp only [ψ, ite_eq_right hx'w, φ]
        let γ : ℝ → ℂ := fun t ↦ w + (t : ℂ) * (x' - w)
        let G : ℝ → ℂ := fun t ↦
          (z' - γ t) ^ n - (-n : ℂ) * (z' - w) ^ (n - 1) * ((t : ℂ) * (x' - w))
        have hγ_ne : ∀ t ∈ Icc (0 : ℝ) 1, z' - γ t ≠ 0 := by
          intro t ht
          have hzw_ge : δ / 2 ≤ ‖z - w‖ := hdist_ge w (Metric.mem_ball_self (by positivity)) z hz
          have h1 : ‖γ t - w‖ ≤ ‖x' - w‖ := by
            simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ht.1]
            exact mul_le_of_le_one_left (norm_nonneg _) ht.2
          have h2 : ‖z' - γ t‖ ≥ ‖z - w‖ - ‖z' - z‖ - ‖γ t - w‖ := by
            have htri1 : ‖z - w‖ ≤ ‖z - z'‖ + ‖z' - w‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (z - z') (z' - w)
            have htri2 : ‖z' - w‖ ≤ ‖z' - γ t‖ + ‖γ t - w‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (z' - γ t) (γ t - w)
            rw [norm_sub_rev z z'] at htri1
            linarith
          have hz'_lt : ‖z' - z‖ < δ / 4 :=
            lt_of_lt_of_le (by rwa [← dist_eq_norm]) (min_le_right _ _)
          have hx'_lt : ‖x' - w‖ < δ / 4 :=
            lt_of_lt_of_le (by rwa [← dist_eq_norm]) (min_le_right _ _)
          exact norm_pos_iff.1 (by linarith)
        have hG_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
            HasDerivAt G
              (((-n : ℂ) * (z' - γ t) ^ (n - 1) - (-n : ℂ) * (z' - w) ^ (n - 1)) * (x' - w)) t := by
          intro t ht
          have hγ' : HasDerivAt (fun s : ℝ ↦ z' - γ s) (-(x' - w)) t := by
            have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (x' - w)) (1 * (x' - w)) t :=
              (Complex.ofRealCLM.hasDerivAt).mul_const (x' - w)
            have hsub := (hasDerivAt_const t z').sub ((hasDerivAt_const t w).add hlin)
            convert hsub using 1
            ring
          have hpow : HasDerivAt (fun s : ℝ ↦ (z' - γ s) ^ n)
              ((n : ℂ) * (z' - γ t) ^ (n - 1) * (-(x' - w))) t := by
            have h1 : HasFDerivAt (fun u : ℂ ↦ u ^ n)
                (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((n : ℂ) * (z' - γ t) ^ (n - 1)))
                (z' - γ t) :=
              (hasDerivAt_zpow n (z' - γ t) (Or.inl (hγ_ne t ht))).hasFDerivAt
            have h2 := (h1.restrictScalars ℝ).comp t hγ'.hasFDerivAt
            refine h2.hasDerivAt.congr_deriv ?_
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
              ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
              ContinuousLinearMap.toSpanSingleton_apply, one_smul]
            ring
          have hlin2 : HasDerivAt (fun s : ℝ ↦ (-n : ℂ) * (z' - w) ^ (n - 1) * ((s : ℂ) * (x' - w)))
              ((-n : ℂ) * (z' - w) ^ (n - 1) * (1 * (x' - w))) t :=
            ((Complex.ofRealCLM.hasDerivAt).mul_const (x' - w)).const_mul _
          convert hpow.sub hlin2 using 1
          ring
        have hG_bound : ∀ t ∈ Icc (0 : ℝ) 1,
            ‖(((-n : ℂ) * (z' - γ t) ^ (n - 1) - (-n : ℂ) * (z' - w) ^ (n - 1)) * (x' - w))‖ ≤
              (η / 2) * ‖x' - w‖ := by
          intro t ht
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hd_γ : dist (z', γ t) (z, w) < r := by
            rw [Prod.dist_eq, max_lt_iff]
            refine ⟨lt_of_lt_of_le hdz (min_le_left _ _), ?_⟩
            rw [dist_eq_norm]
            have h1 : ‖γ t - w‖ ≤ ‖x' - w‖ := by
              simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg ht.1]
              exact mul_le_of_le_one_left (norm_nonneg _) ht.2
            exact lt_of_le_of_lt h1 (lt_of_lt_of_le (by rwa [← dist_eq_norm]) (min_le_left _ _))
          simpa [dist_zero_right] using (hr_bound hd_γ).le
        have hmvt : ‖G 1 - G 0‖ ≤ (η / 2) * ‖x' - w‖ * ‖(1 : ℝ) - 0‖ :=
          Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun t ht ↦ (hG_deriv t ht).hasDerivWithinAt)
            hG_bound (convex_Icc 0 1) (by simp) (by simp)
        have hG_eval : G 1 - G 0 =
            ((z' - x') ^ n - (z' - w) ^ n) - (-n : ℂ) * (z' - w) ^ (n - 1) * (x' - w) := by
          simp only [G, γ, Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero,
            zero_mul, add_zero, mul_zero, sub_zero]
          ring
        rw [hG_eval, sub_zero, norm_one, mul_one] at hmvt
        have hxw_pos : 0 < ‖x' - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hx'w)
        have hfactor :
            (x' - w)⁻¹ * ((z' - x') ^ n - (z' - w) ^ n) - (-n : ℂ) * (z' - w) ^ (n - 1) =
              (x' - w)⁻¹ *
                (((z' - x') ^ n - (z' - w) ^ n) - (-n : ℂ) * (z' - w) ^ (n - 1) * (x' - w)) := by
          have hne : x' - w ≠ 0 := sub_ne_zero.2 hx'w
          field_simp
        rw [hfactor, norm_mul, norm_inv]
        have hle' : ‖x' - w‖⁻¹ *
            ‖((z' - x') ^ n - (z' - w) ^ n) - (-n : ℂ) * (z' - w) ^ (n - 1) * (x' - w)‖ ≤
              η / 2 := by
          rw [inv_mul_le_iff₀ hxw_pos, mul_comm ‖x' - w‖ (η / 2)]
          exact hmvt
        linarith
    · -- Away from `x = w`: `ψ = φ` on a neighborhood of `(z, x)`, which is continuous there.
      have hopen : IsOpen {q : ℂ × ℂ | q.2 ≠ w} := isOpen_ne.preimage continuous_snd
      have hφ_at : ContinuousAt (fun q : ℂ × ℂ ↦ φ q.1 q.2) (z, x) := by
        have h1 : ContinuousAt (fun q : ℂ × ℂ ↦ (q.2 - w)⁻¹) (z, x) :=
          (continuousAt_snd.sub continuousAt_const).inv₀ (sub_ne_zero.2 hxw)
        have h2 : ContinuousAt (fun q : ℂ × ℂ ↦ (q.1 - q.2) ^ n) (z, x) :=
          ContinuousAt.zpow₀ (continuousAt_fst.sub continuousAt_snd) n (Or.inl hzx)
        have h3 : ContinuousAt (fun q : ℂ × ℂ ↦ (q.1 - w) ^ n) (z, x) :=
          ContinuousAt.zpow₀ (continuousAt_fst.sub continuousAt_const) n (Or.inl hzw)
        have h4 : ContinuousAt (fun q : ℂ × ℂ ↦ (q.1 - w) ^ (n - 1)) (z, x) :=
          ContinuousAt.zpow₀ (continuousAt_fst.sub continuousAt_const) (n - 1) (Or.inl hzw)
        exact (h1.mul (h2.sub h3)).sub (continuousAt_const.mul h4)
      refine (hφ_at.congr ?_).continuousWithinAt
      filter_upwards [hopen.mem_nhds hxw] with q hq
      simp [ψ, hq]
  -- Uniform continuity of `ψ` on the compact product gives `‖φ z x‖ < η` uniformly on the sphere.
  have huc : UniformContinuousOn ψ (Metric.sphere c |R| ×ˢ Metric.closedBall w (δ / 4)) :=
    ((isCompact_sphere c |R|).prod
      (isCompact_closedBall w (δ / 4))).uniformContinuousOn_of_continuous hψ_cont
  let η : ℝ := ε / (2 * Real.pi * |R| * M + 1)
  have hη : 0 < η := by positivity
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨r, hr, hr_bound⟩ := huc η hη
  have hmem_nhds : Metric.ball w (min r (δ / 4)) \ {w} ∈ 𝓝[≠] w := by
    rw [mem_nhdsWithin]
    exact ⟨Metric.ball w (min r (δ / 4)), Metric.isOpen_ball,
      Metric.mem_ball_self (lt_min hr (by positivity)), Subset.rfl⟩
  filter_upwards [hmem_nhds] with x ⟨hxball, hxw⟩
  have hxw_ne : x ≠ w := Set.mem_singleton_iff.not.1 hxw
  have hx_cb : x ∈ Metric.closedBall w (δ / 4) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_right _ _) hxball)
  have hx_b2 : x ∈ Metric.ball w (δ / 2) :=
    Metric.closedBall_subset_ball (by linarith) hx_cb
  rw [hdiff_eq x ⟨hx_b2, hxw⟩]
  have hcont_φ : ContinuousOn (fun z ↦ φ z x • f z) (Metric.sphere c |R|) := by
    refine ContinuousOn.smul ?_ hf
    have h1 : ContinuousOn (fun z ↦ (z - x) ^ n) (Metric.sphere c |R|) :=
      ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) n fun z hz ↦ Or.inl <|
        norm_pos_iff.1 (by dsimp; linarith [hdist_ge x hx_b2 z hz])
    have h2 : ContinuousOn (fun z ↦ (z - w) ^ n) (Metric.sphere c |R|) :=
      ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) n fun z hz ↦ Or.inl <|
        norm_pos_iff.1 (by dsimp; linarith [hdist_ge w (Metric.mem_ball_self (by positivity)) z hz])
    have h3 : ContinuousOn (fun z ↦ (z - w) ^ (n - 1)) (Metric.sphere c |R|) :=
      ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) (n - 1) fun z hz ↦ Or.inl <|
        norm_pos_iff.1 (by dsimp; linarith [hdist_ge w (Metric.mem_ball_self (by positivity)) z hz])
    exact (continuousOn_const.mul (h1.sub h2)).sub (continuousOn_const.mul h3)
  have hbound_sphere : ∀ z ∈ Metric.sphere c |R|, p.val (φ z x • f z) ≤ η * M := by
    intro z hz
    rw [map_smul_eq_mul]
    have hφ_lt : ‖φ z x‖ < η := by
      have hdist_prod : dist (z, x) (z, w) < r := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact lt_of_lt_of_le (Metric.mem_ball.1 hxball) (min_le_left _ _)
      have h := hr_bound (z, x) ⟨hz, hx_cb⟩ (z, w) ⟨hz, Metric.mem_closedBall_self (by positivity)⟩
        hdist_prod
      simpa [ψ, hxw_ne, dist_zero_right] using h
    exact mul_le_mul hφ_lt.le (hpM z hz) (apply_nonneg p.val _) hη.le
  have hci := seminorm_lcsCircleIntegral_le hcont_φ p.val p.property hbound_sphere
  calc
    p.val (lcsCircleIntegral (fun z ↦ φ z x • f z) c R)
      ≤ 2 * Real.pi * |R| * (η * M) := hci
    _ = (2 * Real.pi * |R| * M) * η := by ring
    _ < (2 * Real.pi * |R| * M + 1) * η := by nlinarith
    _ = ε := by
        dsimp [η]
        have hpos : 0 < 2 * Real.pi * |R| * M + 1 := by positivity
        field_simp

/-- Iterated derivatives of the Cauchy-type circle integral
`w ↦ (2πi)⁻¹ • lcsCircleIntegral (fun z ↦ (z - w)⁻¹ • f z) c R` inside `Metric.ball c R`. -/
theorem iterated_deriv_lcsCircleIntegral_cauchy [QuasiCompleteSpace ℂ E] {f : ℂ → E}
    {c : ℂ} {R : ℝ} (hf : ContinuousOn f (Metric.sphere c |R|)) (n : ℕ) :
    EqOn (deriv^[n] (fun w ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        lcsCircleIntegral (fun z ↦ (z - w)⁻¹ • f z) c R))
      (fun w ↦ (n.factorial : ℂ) • (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        lcsCircleIntegral (fun z ↦ ((z - w) ^ (n + 1))⁻¹ • f z) c R)
      (Metric.ball c |R|) := by
  induction n with
  | zero =>
    intro w _
    simp
  | succ n ih =>
    intro w hw
    have hw_not : w ∉ Metric.sphere c |R| := fun h ↦ by
      rw [Metric.mem_ball] at hw
      rw [Metric.mem_sphere] at h
      linarith
    rw [Function.iterate_succ_apply']
    have hev :
        deriv^[n] (fun x ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
            lcsCircleIntegral (fun z ↦ (z - x)⁻¹ • f z) c R) =ᶠ[𝓝 w]
          fun x ↦ (n.factorial : ℂ) • (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
            lcsCircleIntegral (fun z ↦ ((z - x) ^ (n + 1))⁻¹ • f z) c R :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) ih
    rw [deriv_congr_of_eventuallyEq hev]
    have hraw := hasDerivAt_lcsCircleIntegral_sub_zpow_smul (n := -((n + 1 : ℕ) : ℤ)) hf hw_not
    have hfun_eq :
        (fun x ↦ lcsCircleIntegral (fun z ↦ (z - x) ^ (-((n + 1 : ℕ) : ℤ)) • f z) c R) =
          (fun x ↦ lcsCircleIntegral (fun z ↦ ((z - x) ^ (n + 1))⁻¹ • f z) c R) := by
      ext x
      refine congrArg (fun g ↦ lcsCircleIntegral g c R) (funext fun z ↦ ?_)
      rw [zpow_neg, zpow_natCast]
    have hval_eq :
        lcsCircleIntegral (fun z ↦ (z - w) ^ (-((n + 1 : ℕ) : ℤ) - 1) • f z) c R =
          lcsCircleIntegral (fun z ↦ ((z - w) ^ (n + 1 + 1))⁻¹ • f z) c R := by
      refine congrArg (fun g ↦ lcsCircleIntegral g c R) (funext fun z ↦ ?_)
      have hexp : -((n + 1 : ℕ) : ℤ) - 1 = -((n + 1 + 1 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast]
    rw [hfun_eq, hval_eq] at hraw
    have hd := hasDerivAt_const_smul_tvs (n.factorial : ℂ)
      (hasDerivAt_const_smul_tvs (2 * (Real.pi : ℂ) * Complex.I)⁻¹ hraw)
    rw [hasDerivAt_deriv_eq hd]
    rw [smul_comm (2 * (Real.pi : ℂ) * Complex.I)⁻¹, smul_smul, Nat.factorial_succ]
    push_cast
    ring_nf

/-- **Cauchy integral formula on circles** for weakly holomorphic `E`-valued functions on a set
`Ω ⊆ ℂ`. -/
theorem eq_two_pi_I_inv_smul_lcsCircleIntegral [QuasiCompleteSpace ℂ E] {f : ℂ → E} {Ω : Set ℂ}
    (hf : ∀ ℓ : StrongDual ℂ E, DifferentiableOn ℂ (fun z ↦ ℓ (f z)) Ω)
    {c w : ℂ} {R : ℝ} (hR : 0 < R) (hball : Metric.closedBall c R ⊆ Ω)
    (hw : w ∈ Metric.ball c R) :
    f w = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      lcsCircleIntegral (fun z ↦ (z - w)⁻¹ • f z) c R := by
  have hcont : ContinuousOn f Ω := continuousOn_of_forall_strongDual_differentiableOn hf
  have hsphere : Metric.sphere c |R| ⊆ Ω := by
    rw [abs_of_pos hR]
    exact Metric.sphere_subset_closedBall.trans hball
  have hcont_int : ContinuousOn (fun z ↦ (z - w)⁻¹ • f z) (Metric.sphere c |R|) := by
    refine ContinuousOn.smul ?_ (hcont.mono hsphere)
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦ ?_
    rw [abs_of_pos hR, Metric.mem_sphere] at hz
    rw [Metric.mem_ball] at hw
    intro hzw
    have : z = w := sub_eq_zero.1 hzw
    subst this
    linarith
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_smul, map_lcsCircleIntegral hcont_int ℓ]
  have hdiff : DiffContOnCl ℂ (fun z ↦ ℓ (f z)) (Metric.ball c R) :=
    ⟨(hf ℓ).mono (Metric.ball_subset_closedBall.trans hball),
      (hf ℓ).continuousOn.mono (by rw [closure_ball c hR.ne']; exact hball)⟩
  have hcf := hdiff.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw
  simpa [map_smul, smul_eq_mul] using hcf.symm

/-- **Weak holomorphy equals strong holomorphy** on an open subset `Ω ⊆ ℂ` for functions valued in
a quasi-complete Hausdorff locally convex complex topological vector space `E`. -/
theorem differentiableOn_iff_forall_strongDual [QuasiCompleteSpace ℂ E] {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) :
    DifferentiableOn ℂ f Ω ↔ ∀ ℓ : StrongDual ℂ E, DifferentiableOn ℂ (fun z ↦ ℓ (f z)) Ω := by
  refine ⟨fun hf ℓ ↦ differentiableOn_clm_comp_of_isOpen ℓ hΩ hf, fun hf z hz ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ z hz
  let R : ℝ := ε / 2
  have hR : 0 < R := half_pos hε
  have hcb : Metric.closedBall z R ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hcont : ContinuousOn f (Metric.sphere z |R|) :=
    (continuousOn_of_forall_strongDual_differentiableOn hf).mono
      (by rw [abs_of_pos hR]; exact Metric.sphere_subset_closedBall.trans hcb)
  have heq : f =ᶠ[𝓝 z] fun w ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      lcsCircleIntegral (fun ζ ↦ (ζ - w)⁻¹ • f ζ) z R :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds z hR) fun w hw ↦
      eq_two_pi_I_inv_smul_lcsCircleIntegral hf hR hcb hw
  have hnot : z ∉ Metric.sphere z |R| := by
    rw [Metric.mem_sphere, dist_self, abs_of_pos hR]
    exact hR.ne
  have hraw := hasDerivAt_lcsCircleIntegral_sub_zpow_smul (n := -1) hcont hnot
  have hfun :
      (fun w ↦ lcsCircleIntegral (fun ζ ↦ (ζ - w) ^ (-1 : ℤ) • f ζ) z R) =
        (fun w ↦ lcsCircleIntegral (fun ζ ↦ (ζ - w)⁻¹ • f ζ) z R) := by
    ext w
    refine congrArg (fun g ↦ lcsCircleIntegral g z R) (funext fun ζ ↦ ?_)
    rw [zpow_neg_one]
  rw [hfun] at hraw
  have hd : HasDerivAt (fun w ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      lcsCircleIntegral (fun ζ ↦ (ζ - w)⁻¹ • f ζ) z R) _ z :=
    hasDerivAt_const_smul_tvs (2 * (Real.pi : ℂ) * Complex.I)⁻¹ hraw
  exact (hasDerivAt_congr_of_eventuallyEq
    hd heq).hasFDerivAt.differentiableAt.differentiableWithinAt

/-- Every holomorphic `E`-valued function on an open set `Ω ⊆ ℂ` has holomorphic iterated
derivatives `deriv^[n] f` of all orders `n : ℕ`. -/
theorem differentiableOn_iterated_deriv [QuasiCompleteSpace ℂ E] {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (n : ℕ) :
    DifferentiableOn ℂ (deriv^[n] f) Ω := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [Function.iterate_succ']
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ z hz
    let R : ℝ := ε / 2
    have hR : 0 < R := half_pos hε
    have hcb : Metric.closedBall z R ⊆ Ω :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    have hcont : ContinuousOn (deriv^[n] f) (Metric.sphere z |R|) :=
      (continuousOn_of_forall_strongDual_differentiableOn
        ((differentiableOn_iff_forall_strongDual hΩ).1 ih)).mono
        (by rw [abs_of_pos hR]; exact Metric.sphere_subset_closedBall.trans hcb)
    have hd_eq : deriv (deriv^[n] f) =ᶠ[𝓝 z] fun w ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        lcsCircleIntegral (fun ζ ↦ ((ζ - w) ^ 2)⁻¹ • deriv^[n] f ζ) z R := by
      have h1 := iterated_deriv_lcsCircleIntegral_cauchy hcont 1
      refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds z hR) fun w hw ↦ ?_
      have heq_w : deriv^[n] f =ᶠ[𝓝 w] fun x ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          lcsCircleIntegral (fun ζ ↦ (ζ - x)⁻¹ • deriv^[n] f ζ) z R :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) fun x hx ↦
          eq_two_pi_I_inv_smul_lcsCircleIntegral
            ((differentiableOn_iff_forall_strongDual hΩ).1 ih) hR hcb hx
      rw [deriv_congr_of_eventuallyEq heq_w]
      have h1w := h1 (by rwa [abs_of_pos hR])
      simpa using h1w
    have hnot : z ∉ Metric.sphere z |R| := by
      rw [Metric.mem_sphere, dist_self, abs_of_pos hR]
      exact hR.ne
    have hraw := hasDerivAt_lcsCircleIntegral_sub_zpow_smul (n := -2) hcont hnot
    have hfun :
        (fun w ↦ lcsCircleIntegral (fun ζ ↦ (ζ - w) ^ (-2 : ℤ) • deriv^[n] f ζ) z R) =
          (fun w ↦ lcsCircleIntegral (fun ζ ↦ ((ζ - w) ^ 2)⁻¹ • deriv^[n] f ζ) z R) := by
      ext w
      refine congrArg (fun g ↦ lcsCircleIntegral g z R) (funext fun ζ ↦ ?_)
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    rw [hfun] at hraw
    have hd := hasDerivAt_const_smul_tvs (2 * (Real.pi : ℂ) * Complex.I)⁻¹ hraw
    exact (hasDerivAt_congr_of_eventuallyEq
      hd hd_eq).hasFDerivAt.differentiableAt.differentiableWithinAt

/-- Continuous `ℂ`-linear maps commute with iterated derivatives `deriv^[n]` of holomorphic
`E`-valued functions on an open set `Ω ⊆ ℂ`. -/
theorem map_iterated_deriv [QuasiCompleteSpace ℂ E] {E₂ : Type*} [AddCommGroup E₂] [Module ℂ E₂]
    [TopologicalSpace E₂] [IsTopologicalAddGroup E₂] [ContinuousSMul ℂ E₂] [T2Space E₂]
    (T : E →L[ℂ] E₂) {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    (n : ℕ) {z : ℂ} (hz : z ∈ Ω) :
    T (deriv^[n] f z) = deriv^[n] (fun w ↦ T (f w)) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hdiff : DifferentiableAt ℂ (deriv^[n] f) z :=
      (differentiableOn_iterated_deriv hΩ hf n).differentiableAt (hΩ.mem_nhds hz)
    rw [map_deriv_of_differentiableAt T hdiff]
    refine deriv_congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) fun w hw ↦ ih hw

/-- Scalar functionals identify `ℓ (deriv^[n] f z)` with Mathlib's `iteratedDeriv n (ℓ ∘ f) z`. -/
theorem map_iterated_deriv_eq_iteratedDeriv [QuasiCompleteSpace ℂ E] {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (ℓ : StrongDual ℂ E) (n : ℕ) {z : ℂ}
    (hz : z ∈ Ω) :
    ℓ (deriv^[n] f z) = iteratedDeriv n (fun w ↦ ℓ (f w)) z := by
  rw [map_iterated_deriv ℓ hΩ hf n hz]
  have hscalar : ∀ (k : ℕ) (w : ℂ), deriv^[k] (fun u ↦ ℓ (f u)) w =
      iteratedDeriv k (fun u ↦ ℓ (f u)) w := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [Function.iterate_succ_apply', iteratedDeriv_succ]
      exact congrArg (fun g ↦ deriv g w) (funext ih)
  exact hscalar n z

/-! ### Homology Cauchy theorem, Cauchy integral formula, and Taylor series -/

/-- **Homology Cauchy theorem** for holomorphic `E`-valued functions in a quasi-complete Hausdorff
locally convex complex space `E`. -/
theorem lcsContourIntegral_eq_zero_of_isNullHomologous [QuasiCompleteSpace ℂ E] {f : ℂ → E}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω) (hclosed : γ a = γ b)
    (hnull : TauCeti.Contour.IsNullHomologous γ a b Ω) :
    lcsContourIntegral f γ a b = 0 := by
  have hcont : ContinuousOn f (γ '' uIcc a b) :=
    hf.continuousOn.mono (by rintro _ ⟨t, ht, rfl⟩; exact hγΩ t ht)
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsContourIntegral hγ hcont ℓ, map_zero]
  exact TauCeti.Contour.homologyCauchyTheorem hΩ γ a b hγ.absolutelyContinuousOnInterval hγΩ hclosed
    (differentiableOn_clm_comp_of_isOpen ℓ hΩ hf) hnull

/-- **Homology Cauchy integral formula for iterated derivatives** in a quasi-complete Hausdorff
locally convex complex space `E`. -/
theorem lcsContourIntegral_div_pow_eq_iterated_deriv [QuasiCompleteSpace ℂ E] {f : ℂ → E}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω) (hclosed : γ a = γ b)
    (hnull : TauCeti.Contour.IsNullHomologous γ a b Ω) (hoff : ∀ t ∈ uIcc a b, γ t ≠ z)
    (hz : z ∈ Ω) (k : ℕ) :
    lcsContourIntegral (fun w ↦ ((w - z) ^ (k + 1))⁻¹ • f w) γ a b =
      (2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.windingNumber γ a b z *
        (k.factorial : ℂ)⁻¹) • deriv^[k] f z := by
  have hcont : ContinuousOn (fun w ↦ ((w - z) ^ (k + 1))⁻¹ • f w) (γ '' uIcc a b) := by
    refine ContinuousOn.smul ?_ (hf.continuousOn.mono (by rintro _ ⟨t, ht, rfl⟩; exact hγΩ t ht))
    refine ((continuousOn_id.sub continuousOn_const).pow (k + 1)).inv₀ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact pow_ne_zero _ (sub_ne_zero.2 (hoff t ht))
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsContourIntegral hγ hcont ℓ, map_smul,
    map_iterated_deriv_eq_iteratedDeriv hΩ hf ℓ k hz]
  have hcf := TauCeti.Contour.cauchyIntegralFormula_iteratedDeriv_nullHomologous hΩ
    (differentiableOn_clm_comp_of_isOpen ℓ hΩ hf) hγ.absolutelyContinuousOnInterval hγΩ hclosed
    hnull hoff k
  convert hcf using 1
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [map_smul, div_eq_inv_mul]
  · simp only [smul_eq_mul, div_eq_mul_inv]
    ring

/-- Circle Cauchy integral formula for the `k`-th Taylor coefficient of a holomorphic `E`-valued
function. -/
theorem taylorCoeff_eq_two_pi_I_inv_smul_lcsCircleIntegral [QuasiCompleteSpace ℂ E] {f : ℂ → E}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hcb : Metric.closedBall c R ⊆ Ω) (k : ℕ) :
    (k.factorial : ℂ)⁻¹ • deriv^[k] f c =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        lcsCircleIntegral (fun z ↦ ((z - c) ^ (k + 1))⁻¹ • f z) c R := by
  have hc : c ∈ Metric.ball c |R| := by
    rw [Metric.mem_ball, dist_self, abs_of_pos hR]
    exact hR
  have hcont : ContinuousOn f (Metric.sphere c |R|) :=
    hf.continuousOn.mono (by rw [abs_of_pos hR]; exact Metric.sphere_subset_closedBall.trans hcb)
  have heq : f =ᶠ[𝓝 c] fun w ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      lcsCircleIntegral (fun ζ ↦ (ζ - w)⁻¹ • f ζ) c R :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds c hR) fun w hw ↦
      eq_two_pi_I_inv_smul_lcsCircleIntegral
        ((differentiableOn_iff_forall_strongDual hΩ).1 hf) hR hcb hw
  rw [iterated_deriv_congr_of_eventuallyEq heq k,
    iterated_deriv_lcsCircleIntegral_cauchy hcont k hc, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)), one_smul]

/-- **Uniform convergence of the Taylor series** of a holomorphic `E`-valued function on every
compact subset of an open disk `Metric.ball c R ⊆ Ω`. -/
theorem tendstoUniformlyOn_taylorSeries_of_differentiableOn [QuasiCompleteSpace ℂ E] {f : ℂ → E}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hball : Metric.ball c R ⊆ Ω) {K : Set ℂ} (hK : IsCompact K) (hKR : K ⊆ Metric.ball c R) :
    TendstoUniformlyOn
      (fun N z ↦ ∑ k ∈ Finset.range N, ((z - c) ^ k * (k.factorial : ℂ)⁻¹) • deriv^[k] f c)
      f atTop K := by
  have : PolynormableSpace ℂ E := polynormableSpace_complex
  have hws := PolynormableSpace.withSeminorms ℂ E
  -- Find `0 ≤ r₀ < r₁ < R` with `K ⊆ closedBall c r₀`.
  obtain ⟨r₀, hr₀_nonneg, hr₀_lt, hKr₀⟩ :
      ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ < R ∧ ∀ z ∈ K, ‖z - c‖ ≤ r₀ := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, le_rfl, hR, fun _ h ↦ h.elim⟩
    · obtain ⟨z₀, hz₀K, hmax⟩ := hK.exists_isMaxOn hKne
        (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
      refine ⟨‖z₀ - c‖, norm_nonneg _, ?_, fun z hz ↦ hmax hz⟩
      simpa [Metric.mem_ball, dist_eq_norm] using hKR hz₀K
  let r₁ : ℝ := (r₀ + R) / 2
  have hr₀r₁ : r₀ < r₁ := by dsimp [r₁]; linarith
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₁_lt : r₁ < R := by dsimp [r₁]; linarith
  have hcb : Metric.closedBall c r₁ ⊆ Ω := (Metric.closedBall_subset_ball hr₁_lt).trans hball
  have hcont_sph : ContinuousOn f (Metric.sphere c |r₁|) :=
    hf.continuousOn.mono
      (by rw [abs_of_pos hr₁_pos]; exact Metric.sphere_subset_closedBall.trans hcb)
  -- Express the Taylor remainder at `z ∈ K` as a single circle integral over `C(c, r₁)`.
  have hrem : ∀ (N : ℕ) (z : ℂ), z ∈ K →
      f z - ∑ k ∈ Finset.range N, ((z - c) ^ k * (k.factorial : ℂ)⁻¹) • deriv^[k] f c =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          lcsCircleIntegral
            (fun ζ ↦ (((z - c) / (ζ - c)) ^ N * (ζ - z)⁻¹) • f ζ) c r₁ := by
    intro N z hzK
    have hz_ball : z ∈ Metric.ball c r₁ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (hKr₀ z hzK) hr₀r₁
    have hcont_rem :
        ContinuousOn (fun ζ ↦ (((z - c) / (ζ - c)) ^ N * (ζ - z)⁻¹) • f ζ)
          (Metric.sphere c |r₁|) := by
      refine ContinuousOn.smul ?_ hcont_sph
      have h1 : ContinuousOn (fun ζ ↦ ((z - c) / (ζ - c)) ^ N) (Metric.sphere c |r₁|) := by
        refine (continuousOn_const.div (continuousOn_id.sub continuousOn_const) ?_).pow N
        intro ζ hζ
        rw [abs_of_pos hr₁_pos, Metric.mem_sphere, dist_eq_norm] at hζ
        exact norm_pos_iff.1 (by dsimp; linarith)
      have h2 : ContinuousOn (fun ζ ↦ (ζ - z)⁻¹) (Metric.sphere c |r₁|) := by
        refine (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ ↦ ?_
        rw [abs_of_pos hr₁_pos, Metric.mem_sphere, dist_eq_norm] at hζ
        have hzc : ‖z - c‖ ≤ r₀ := hKr₀ z hzK
        have htri : ‖ζ - c‖ ≤ ‖ζ - z‖ + ‖z - c‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (ζ - z) (z - c)
        exact norm_pos_iff.1 (by dsimp; linarith)
      exact h1.mul h2
    rw [eq_iff_forall_strongDual]
    intro ℓ
    have hfz := eq_two_pi_I_inv_smul_lcsCircleIntegral
      ((differentiableOn_iff_forall_strongDual hΩ).1 hf) hr₁_pos hcb hz_ball
    rw [hfz, map_sub, map_smul, map_sum, map_smul, map_lcsCircleIntegral hcont_rem ℓ]
    have hcont_c : ContinuousOn (fun ζ ↦ (ζ - z)⁻¹ • f ζ) (Metric.sphere c |r₁|) := by
      refine ContinuousOn.smul ?_ hcont_sph
      refine (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ ↦ ?_
      rw [abs_of_pos hr₁_pos, Metric.mem_sphere, dist_eq_norm] at hζ
      have htri : ‖ζ - c‖ ≤ ‖ζ - z‖ + ‖z - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (ζ - z) (z - c)
      exact norm_pos_iff.1 (by dsimp; linarith [hKr₀ z hzK])
    rw [map_lcsCircleIntegral hcont_c ℓ]
    have hterm : ∀ k ∈ Finset.range N,
        ℓ (((z - c) ^ k * (k.factorial : ℂ)⁻¹) • deriv^[k] f c) =
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            ∮ ζ in C(c, r₁), ((z - c) ^ k * ((ζ - c) ^ (k + 1))⁻¹) * ℓ (f ζ) := by
      intro k _
      rw [mul_smul, taylorCoeff_eq_two_pi_I_inv_smul_lcsCircleIntegral hΩ hf hr₁_pos hcb k,
        map_smul, map_smul]
      have hck : ContinuousOn (fun ζ ↦ ((ζ - c) ^ (k + 1))⁻¹ • f ζ) (Metric.sphere c |r₁|) := by
        refine ContinuousOn.smul ?_ hcont_sph
        refine ((continuousOn_id.sub continuousOn_const).pow (k + 1)).inv₀ fun ζ hζ ↦ ?_
        rw [abs_of_pos hr₁_pos, Metric.mem_sphere, dist_eq_norm] at hζ
        exact pow_ne_zero _ (norm_pos_iff.1 (by dsimp; linarith))
      rw [map_lcsCircleIntegral hck ℓ]
      simp only [smul_eq_mul, map_smul]
      rw [mul_left_comm, ← circleIntegral.integral_const_mul]
      congr 1
      refine circleIntegral.integral_congr hr₁_pos.le fun ζ _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    simp only [smul_eq_mul]
    rw [← mul_sub]
    congr 1
    have hcont_k : ∀ k : ℕ, ContinuousOn
        (fun ζ ↦ ((z - c) ^ k * ((ζ - c) ^ (k + 1))⁻¹) * ℓ (f ζ)) (Metric.sphere c |r₁|) := by
      intro k
      have hinv : ContinuousOn (fun ζ ↦ ((ζ - c) ^ (k + 1))⁻¹) (Metric.sphere c |r₁|) := by
        refine ((continuousOn_id.sub continuousOn_const).pow (k + 1)).inv₀ fun ζ hζ ↦ ?_
        rw [abs_of_pos hr₁_pos, Metric.mem_sphere, dist_eq_norm] at hζ
        exact pow_ne_zero _ (norm_pos_iff.1 (by dsimp; linarith))
      exact (continuousOn_const.mul hinv).mul (ℓ.continuous.comp_continuousOn hcont_sph)
    have hcont_sum : ∀ s : Finset ℕ, ContinuousOn
        (fun ζ ↦ ∑ k ∈ s, ((z - c) ^ k * ((ζ - c) ^ (k + 1))⁻¹) * ℓ (f ζ))
        (Metric.sphere c |r₁|) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a s ha ih =>
        have : (fun ζ ↦ ∑ k ∈ insert a s, ((z - c) ^ k * ((ζ - c) ^ (k + 1))⁻¹) * ℓ (f ζ)) =
            (fun ζ ↦ ((z - c) ^ a * ((ζ - c) ^ (a + 1))⁻¹) * ℓ (f ζ) +
              ∑ k ∈ s, ((z - c) ^ k * ((ζ - c) ^ (k + 1))⁻¹) * ℓ (f ζ)) := by
          ext ζ; exact Finset.sum_insert ha
        rw [this]
        exact (hcont_k a).add ih
    have hsum_ci :
        ∑ k ∈ Finset.range N,
            (∮ ζ in C(c, r₁), ((z - c) ^ k * ((ζ - c) ^ (k + 1))⁻¹) * ℓ (f ζ)) =
          ∮ ζ in C(c, r₁),
            ∑ k ∈ Finset.range N, ((z - c) ^ k * ((ζ - c) ^ (k + 1))⁻¹) * ℓ (f ζ) := by
      have hgen : ∀ s : Finset ℕ,
          ∑ k ∈ s, (∮ ζ in C(c, r₁), ((z - c) ^ k * ((ζ - c) ^ (k + 1))⁻¹) * ℓ (f ζ)) =
            ∮ ζ in C(c, r₁), ∑ k ∈ s, ((z - c) ^ k * ((ζ - c) ^ (k + 1))⁻¹) * ℓ (f ζ) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [circleIntegral]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, ih]
          have ha_int : CircleIntegrable
              (fun ζ ↦ ((z - c) ^ a * ((ζ - c) ^ (a + 1))⁻¹) * ℓ (f ζ)) c r₁ :=
            (hcont_k a).circleIntegrable'
          have hs_int : CircleIntegrable
              (fun ζ ↦ ∑ k ∈ s, ((z - c) ^ k * ((ζ - c) ^ (k + 1))⁻¹) * ℓ (f ζ)) c r₁ :=
            (hcont_sum s).circleIntegrable'
          rw [← circleIntegral.integral_add ha_int hs_int]
          refine circleIntegral.integral_congr hr₁_pos.le fun ζ _ ↦ ?_
          rw [Finset.sum_insert ha]
      exact hgen (Finset.range N)
    rw [hsum_ci]
    have hint_c : CircleIntegrable (fun ζ ↦ ℓ ((ζ - z)⁻¹ • f ζ)) c r₁ :=
      (ℓ.continuous.comp_continuousOn hcont_c).circleIntegrable'
    have hint_s : CircleIntegrable
        (fun ζ ↦ ∑ k ∈ Finset.range N, ((z - c) ^ k * ((ζ - c) ^ (k + 1))⁻¹) * ℓ (f ζ)) c r₁ :=
      (hcont_sum (Finset.range N)).circleIntegrable'
    rw [← circleIntegral.integral_sub hint_c hint_s]
    refine circleIntegral.integral_congr hr₁_pos.le fun ζ hζ ↦ ?_
    rw [Metric.mem_sphere, dist_eq_norm] at hζ
    have hζc : ζ - c ≠ 0 := norm_pos_iff.1 (by linarith)
    have hζz : ζ - z ≠ 0 := by
      have htri : ‖ζ - c‖ ≤ ‖ζ - z‖ + ‖z - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (ζ - z) (z - c)
      exact norm_pos_iff.1 (by linarith [hKr₀ z hzK])
    have hratio : (z - c) / (ζ - c) ≠ 1 := by
      intro h1
      have : z - c = ζ - c := (div_eq_one_iff_eq hζc).1 h1
      exact hζz (by linear_combination -this)
    have hgeom :
        ∑ k ∈ Finset.range N, ((z - c) / (ζ - c)) ^ k =
          (1 - ((z - c) / (ζ - c)) ^ N) / (1 - (z - c) / (ζ - c)) := by
      have := geom_sum_eq hratio N
      rw [this, ← neg_div_neg_eq]
      ring
    have hsub_ratio : 1 - (z - c) / (ζ - c) = (ζ - z) / (ζ - c) := by
      field_simp
      ring
    simp only [map_smul, smul_eq_mul]
    rw [← Finset.sum_mul, ← sub_mul]
    congr 1
    have hsum_rewrite :
        ∑ k ∈ Finset.range N, (z - c) ^ k * ((ζ - c) ^ (k + 1))⁻¹ =
          (ζ - c)⁻¹ * ∑ k ∈ Finset.range N, ((z - c) / (ζ - c)) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [div_pow, pow_succ, mul_inv, div_eq_mul_inv]
      ring
    rw [hsum_rewrite, hgeom, hsub_ratio]
    field_simp
    ring
  -- Now prove uniform convergence on `K` using the seminorm basis of `E`.
  rw [IsTopologicalAddGroup.tendstoUniformlyOn_iff _ _ _ _
    (IsUniformAddGroup.rightUniformSpace_eq (G := E))]
  intro U hU
  obtain ⟨W, hW_basis, hWU⟩ := hws.hasBasis.mem_iff.1 hU
  rw [SeminormFamily.basisSets_iff] at hW_basis
  obtain ⟨s, ε, hε, rfl⟩ := hW_basis
  let P : Seminorm ℂ E := s.sup (fun p : {p : Seminorm ℂ E // Continuous p} ↦ p.val)
  have hP_cont : Continuous P :=
    Seminorm.continuous_finsetSup (fun p _ ↦ p.property)
  have hP_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ ∈ Metric.sphere c |r₁|, P (f ζ) ≤ M := by
    have hne : (Metric.sphere c |r₁|).Nonempty := by
      refine ⟨circleMap c r₁ 0, circleMap_mem_sphere' c r₁ 0⟩
    obtain ⟨ζ₀, _, hζ₀⟩ := (isCompact_sphere c |r₁|).exists_isMaxOn hne
      (hP_cont.comp_continuousOn hcont_sph)
    exact ⟨max (P (f ζ₀)) 0, le_max_right _ _, fun ζ hζ ↦ (hζ₀ hζ).trans (le_max_left _ _)⟩
  obtain ⟨M, hM, hPM⟩ := hP_bdd
  have hq_nonneg : 0 ≤ r₀ / r₁ := div_nonneg hr₀_nonneg hr₁_pos.le
  have hq_lt : r₀ / r₁ < 1 := (div_lt_one hr₁_pos).2 hr₀r₁
  have hlim :
      Tendsto (fun N : ℕ ↦ (r₁ / (r₁ - r₀)) * M * (r₀ / r₁) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (r₁ / (r₁ - r₀)) * M)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt)
  filter_upwards [(tendsto_order.1 hlim).2 ε hε] with N hN z hzK
  apply hWU
  change _ ∈ P.ball 0 ε
  rw [Seminorm.mem_ball_zero]
  rw [← map_neg_eq_map, neg_sub, hrem N z hzK, map_smul_eq_mul, norm_inv, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_I, mul_one]
  have hcont_rem :
      ContinuousOn (fun ζ ↦ (((z - c) / (ζ - c)) ^ N * (ζ - z)⁻¹) • f ζ)
        (Metric.sphere c |r₁|) := by
    refine ContinuousOn.smul ?_ hcont_sph
    have h1 : ContinuousOn (fun ζ ↦ ((z - c) / (ζ - c)) ^ N) (Metric.sphere c |r₁|) := by
      refine (continuousOn_const.div (continuousOn_id.sub continuousOn_const) ?_).pow N
      intro ζ hζ
      rw [abs_of_pos hr₁_pos, Metric.mem_sphere, dist_eq_norm] at hζ
      exact norm_pos_iff.1 (by dsimp; linarith)
    have h2 : ContinuousOn (fun ζ ↦ (ζ - z)⁻¹) (Metric.sphere c |r₁|) := by
      refine (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ ↦ ?_
      rw [abs_of_pos hr₁_pos, Metric.mem_sphere, dist_eq_norm] at hζ
      have htri : ‖ζ - c‖ ≤ ‖ζ - z‖ + ‖z - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (ζ - z) (z - c)
      exact norm_pos_iff.1 (by dsimp; linarith [hKr₀ z hzK])
    exact h1.mul h2
  have hbound : ∀ ζ ∈ Metric.sphere c |r₁|,
      P ((((z - c) / (ζ - c)) ^ N * (ζ - z)⁻¹) • f ζ) ≤
        ((r₀ / r₁) ^ N * (r₁ - r₀)⁻¹) * M := by
    intro ζ hζ
    rw [map_smul_eq_mul, norm_mul, norm_pow, norm_div, norm_inv]
    have hζ_norm : ‖ζ - c‖ = r₁ := by
      simpa [abs_of_pos hr₁_pos, Metric.mem_sphere, dist_eq_norm] using hζ
    have hζz_ge : r₁ - r₀ ≤ ‖ζ - z‖ := by
      have htri : ‖ζ - c‖ ≤ ‖ζ - z‖ + ‖z - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (ζ - z) (z - c)
      linarith [hKr₀ z hzK]
    have h1 : (‖z - c‖ / ‖ζ - c‖) ^ N ≤ (r₀ / r₁) ^ N := by
      rw [hζ_norm]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hKr₀ z hzK) hr₁_pos.le) N
    have h2 : ‖ζ - z‖⁻¹ ≤ (r₁ - r₀)⁻¹ := inv_anti₀ (sub_pos.2 hr₀r₁) hζz_ge
    exact mul_le_mul (mul_le_mul h1 h2 (inv_nonneg.2 (norm_nonneg _)) (by positivity))
      (hPM ζ hζ) (apply_nonneg P _) (by positivity)
  have hci := seminorm_lcsCircleIntegral_le hcont_rem P hP_cont hbound
  rw [abs_of_pos hr₁_pos] at hci
  calc
    (2 * Real.pi)⁻¹ *
        P (lcsCircleIntegral (fun ζ ↦ (((z - c) / (ζ - c)) ^ N * (ζ - z)⁻¹) • f ζ) c r₁)
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r₁ * (((r₀ / r₁) ^ N * (r₁ - r₀)⁻¹) * M)) :=
        mul_le_mul_of_nonneg_left hci (by positivity)
    _ = (r₁ / (r₁ - r₀)) * M * (r₀ / r₁) ^ N := by
        have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
        field_simp
    _ < ε := hN

/-! ### Removable singularities -/

/-- **Removable singularity theorem** for `E`-valued holomorphic functions: if `f` is holomorphic
on `Ω \ {ξ₀}` (with `Ω` open, `ξ₀ ∈ Ω`) and `(z - ξ₀) • f z → 0` as `z → ξ₀` along `𝓝[≠] ξ₀`,
then `f` extends uniquely to a holomorphic function on `Ω`. -/
theorem exists_differentiableOn_extension_of_tendsto_smul_zero [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {Ω : Set ℂ} {ξ₀ : ℂ} (hΩ : IsOpen Ω) (hξ₀ : ξ₀ ∈ Ω)
    (hf : DifferentiableOn ℂ f (Ω \ {ξ₀}))
    (hlim : Tendsto (fun z ↦ (z - ξ₀) • f z) (𝓝[≠] ξ₀) (𝓝 0)) :
    ∃ g : ℂ → E, DifferentiableOn ℂ g Ω ∧ EqOn f g (Ω \ {ξ₀}) := by
  -- Pick a small circle `C(ξ₀, R)` inside `Ω` and define `g ξ₀` by its Cauchy integral.
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ ξ₀ hξ₀
  let R : ℝ := ε / 2
  have hR : 0 < R := half_pos hε
  have hcb : Metric.closedBall ξ₀ R ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hsphere : Metric.sphere ξ₀ |R| ⊆ Ω \ {ξ₀} := by
    intro z hz
    rw [abs_of_pos hR, Metric.mem_sphere, dist_eq_norm] at hz
    refine ⟨hcb (Metric.mem_closedBall.2 (by rw [dist_eq_norm, hz])), ?_⟩
    intro hzeq
    rw [Set.mem_singleton_iff] at hzeq
    subst hzeq
    simp at hz
    linarith
  have hcont_sph : ContinuousOn f (Metric.sphere ξ₀ |R|) := hf.continuousOn.mono hsphere
  have hcont_c : ContinuousOn (fun z ↦ (z - ξ₀)⁻¹ • f z) (Metric.sphere ξ₀ |R|) := by
    refine ContinuousOn.smul ?_ hcont_sph
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦ ?_
    rw [abs_of_pos hR, Metric.mem_sphere, dist_eq_norm] at hz
    exact norm_pos_iff.1 (by dsimp; linarith)
  let v₀ : E := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    lcsCircleIntegral (fun z ↦ (z - ξ₀)⁻¹ • f z) ξ₀ R
  let g : ℂ → E := Function.update f ξ₀ v₀
  refine ⟨g, ?_, fun z hz ↦ (Function.update_of_ne hz.2 v₀ f).symm⟩
  rw [differentiableOn_iff_forall_strongDual hΩ]
  intro ℓ
  -- For each `ℓ`, `ℓ ∘ f` has a removable singularity at `ξ₀` by Mathlib's theorem, and its
  -- holomorphic extension has value `ℓ v₀` at `ξ₀` by Cauchy's integral formula.
  have hℓ_diff : DifferentiableOn ℂ (fun z ↦ ℓ (f z)) (Ω \ {ξ₀}) :=
    differentiableOn_clm_comp_of_isOpen ℓ (hΩ.sdiff isClosed_singleton) hf
  have hℓ_lim : Tendsto (fun z ↦ (z - ξ₀) * ℓ (f z)) (𝓝[≠] ξ₀) (𝓝 0) := by
    have h := (ℓ.continuous.tendsto 0).comp hlim
    simpa [map_zero, map_smul, Function.comp_def] using h
  have hℓ_sub_lim : Tendsto (fun z ↦ (z - ξ₀) * (ℓ (f z) - ℓ (f ξ₀))) (𝓝[≠] ξ₀) (𝓝 0) := by
    have h2 : Tendsto (fun z ↦ (z - ξ₀) * ℓ (f ξ₀)) (𝓝[≠] ξ₀) (𝓝 0) := by
      have hsub : Tendsto (fun z ↦ z - ξ₀) (𝓝[≠] ξ₀) (𝓝 0) := by
        simpa [sub_self] using
          ((tendsto_id (x := 𝓝 ξ₀)).mono_left (nhdsWithin_le_nhds (s := {ξ₀}ᶜ))).sub
            (tendsto_const_nhds (x := ξ₀))
      simpa using hsub.mul_const (ℓ (f ξ₀))
    simpa [mul_sub] using hℓ_lim.sub h2
  have hℓ_ext := Complex.differentiableOn_update_limUnder_of_isLittleO (hΩ.mem_nhds hξ₀)
    hℓ_diff (by
      rw [Asymptotics.isLittleO_iff_tendsto' (by
        filter_upwards [self_mem_nhdsWithin] with z hz hinv
        exact absurd (inv_eq_zero.1 hinv) (sub_ne_zero.2 hz))]
      simpa [div_inv_eq_mul, mul_comm] using hℓ_sub_lim)
  have hℓ_update_eq : Function.update (fun z ↦ ℓ (f z)) ξ₀ (limUnder (𝓝[≠] ξ₀) (fun z ↦ ℓ (f z))) =
      fun z ↦ ℓ (g z) := by
    ext z
    by_cases hz : z = ξ₀
    · rw [hz]
      simp only [Function.update_self, g]
      have hdiff_cl : DiffContOnCl ℂ
          (Function.update (fun w ↦ ℓ (f w)) ξ₀ (limUnder (𝓝[≠] ξ₀) (fun w ↦ ℓ (f w))))
          (Metric.ball ξ₀ R) :=
        ⟨hℓ_ext.mono (Metric.ball_subset_closedBall.trans hcb),
          hℓ_ext.continuousOn.mono (by rw [closure_ball ξ₀ hR.ne']; exact hcb)⟩
      have hcf := hdiff_cl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
        (Metric.mem_ball_self hR)
      rw [Function.update_self] at hcf
      rw [← hcf, map_smul, map_lcsCircleIntegral hcont_c ℓ]
      congr 1
      refine circleIntegral.integral_congr hR.le fun w hw ↦ ?_
      have hne : w ≠ ξ₀ := by
        rw [Metric.mem_sphere, dist_eq_norm] at hw
        exact sub_ne_zero.1 (norm_pos_iff.1 (by linarith))
      simp [Function.update_of_ne hne, map_smul, smul_eq_mul]
    · simp [g, Function.update_of_ne hz]
  rwa [← hℓ_update_eq]

/-! ### Algebraic closure, Taylor-shift invariance, and local vanishing -/

/-- Sum of two holomorphic functions on an open set `Ω ⊆ ℂ` into `E` is holomorphic. -/
theorem differentiableOn_add_tvs [QuasiCompleteSpace ℂ E] {f g : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω) :
    DifferentiableOn ℂ (fun z ↦ f z + g z) Ω := by
  rw [differentiableOn_iff_forall_strongDual hΩ] at hf hg ⊢
  intro ℓ
  simpa [map_add] using (hf ℓ).fun_add (hg ℓ)

/-- Scalar multiple of a holomorphic function on an open set `Ω ⊆ ℂ` into `E` is holomorphic. -/
theorem differentiableOn_const_smul_tvs [QuasiCompleteSpace ℂ E] {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (c : ℂ) (hf : DifferentiableOn ℂ f Ω) :
    DifferentiableOn ℂ (fun z ↦ c • f z) Ω := by
  rw [differentiableOn_iff_forall_strongDual hΩ] at hf ⊢
  intro ℓ
  simpa [map_smul, smul_eq_mul] using (hf ℓ).const_mul c

/-- Product of a scalar holomorphic function and an `E`-valued holomorphic function on an open
set `Ω ⊆ ℂ` is holomorphic. -/
theorem differentiableOn_smul_tvs [QuasiCompleteSpace ℂ E] {φ : ℂ → ℂ} {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hφ : DifferentiableOn ℂ φ Ω) (hf : DifferentiableOn ℂ f Ω) :
    DifferentiableOn ℂ (fun z ↦ φ z • f z) Ω := by
  rw [differentiableOn_iff_forall_strongDual hΩ] at hf ⊢
  intro ℓ
  simpa [map_smul, smul_eq_mul] using hφ.fun_mul (hf ℓ)

/-- Iterated derivative of a sum of two holomorphic functions on an open set `Ω ⊆ ℂ`. -/
theorem iterated_deriv_add_of_differentiableOn [QuasiCompleteSpace ℂ E] {f g : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω)
    (n : ℕ) {z : ℂ} (hz : z ∈ Ω) :
    deriv^[n] (fun w ↦ f w + g w) z = deriv^[n] f z + deriv^[n] g z := by
  rw [eq_iff_forall_strongDual]
  intro ℓ
  have hfg := differentiableOn_add_tvs hΩ hf hg
  rw [map_iterated_deriv_eq_iteratedDeriv hΩ hfg ℓ n hz, map_add,
    map_iterated_deriv_eq_iteratedDeriv hΩ hf ℓ n hz,
    map_iterated_deriv_eq_iteratedDeriv hΩ hg ℓ n hz]
  have hℓf : DifferentiableOn ℂ (fun w ↦ ℓ (f w)) Ω :=
    differentiableOn_clm_comp_of_isOpen ℓ hΩ hf
  have hℓg : DifferentiableOn ℂ (fun w ↦ ℓ (g w)) Ω :=
    differentiableOn_clm_comp_of_isOpen ℓ hΩ hg
  have hfun : (fun w ↦ ℓ (f w + g w)) = (fun w ↦ ℓ (f w)) + (fun w ↦ ℓ (g w)) := by
    ext w; simp [map_add]
  rw [hfun]
  exact iteratedDeriv_add ((hℓf.analyticAt (hΩ.mem_nhds hz)).contDiffAt.of_le le_top)
    ((hℓg.analyticAt (hΩ.mem_nhds hz)).contDiffAt.of_le le_top)

/-- Iterated derivative of a constant scalar multiple of a holomorphic function on open `Ω ⊆ ℂ`. -/
theorem iterated_deriv_const_smul_of_differentiableOn [QuasiCompleteSpace ℂ E] {f : ℂ → E}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (c : ℂ) (hf : DifferentiableOn ℂ f Ω)
    (n : ℕ) {z : ℂ} (hz : z ∈ Ω) :
    deriv^[n] (fun w ↦ c • f w) z = c • deriv^[n] f z := by
  rw [eq_iff_forall_strongDual]
  intro ℓ
  have hcf := differentiableOn_const_smul_tvs hΩ c hf
  rw [map_iterated_deriv_eq_iteratedDeriv hΩ hcf ℓ n hz, map_smul,
    map_iterated_deriv_eq_iteratedDeriv hΩ hf ℓ n hz]
  have hfun : (fun w ↦ ℓ (c • f w)) = c • (fun w ↦ ℓ (f w)) := by
    ext w; simp [map_smul]
  rw [hfun, iteratedDeriv_const_smul_field]

/-- **Taylor-shift invariance for LCS-valued holomorphic functions**: multiplying a holomorphic
function `h : ℂ → E` by `(z - ξ₀) ^ p` shifts its Taylor coefficients at `ξ₀` up by `p`. -/
theorem inv_factorial_smul_iterated_deriv_pow_sub_smul [QuasiCompleteSpace ℂ E]
    {h : ℂ → E} {Ω : Set ℂ} {ξ₀ : ℂ} (hΩ : IsOpen Ω) (hξ₀ : ξ₀ ∈ Ω)
    (hh : DifferentiableOn ℂ h Ω) (p i : ℕ) :
    (((p + i).factorial : ℂ)⁻¹ • deriv^[p + i] (fun z ↦ (z - ξ₀) ^ p • h z) ξ₀) =
      ((i.factorial : ℂ)⁻¹ • deriv^[i] h ξ₀) := by
  have hph : DifferentiableOn ℂ (fun z ↦ (z - ξ₀) ^ p • h z) Ω :=
    differentiableOn_smul_tvs hΩ ((differentiableOn_id.sub (differentiableOn_const ξ₀)).pow p) hh
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_smul, map_smul, map_iterated_deriv_eq_iteratedDeriv hΩ hph ℓ (p + i) hξ₀,
    map_iterated_deriv_eq_iteratedDeriv hΩ hh ℓ i hξ₀]
  have hℓh : DifferentiableOn ℂ (fun z ↦ ℓ (h z)) Ω :=
    differentiableOn_clm_comp_of_isOpen ℓ hΩ hh
  have hcd : ContDiffAt ℂ (p + i) (fun z ↦ ℓ (h z)) ξ₀ :=
    (hℓh.analyticAt (hΩ.mem_nhds hξ₀)).contDiffAt.of_le le_top
  simpa [map_smul] using TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul p i hcd

/-- The derivatives of order `j < p` of `z ↦ (z - ξ₀) ^ p • h z` vanish at `ξ₀`. -/
theorem iterated_deriv_pow_sub_smul_eq_zero_of_lt [QuasiCompleteSpace ℂ E]
    {h : ℂ → E} {Ω : Set ℂ} {ξ₀ : ℂ} (hΩ : IsOpen Ω) (hξ₀ : ξ₀ ∈ Ω)
    (hh : DifferentiableOn ℂ h Ω) {p j : ℕ} (hjp : j < p) :
    deriv^[j] (fun z ↦ (z - ξ₀) ^ p • h z) ξ₀ = 0 := by
  have hph : DifferentiableOn ℂ (fun z ↦ (z - ξ₀) ^ p • h z) Ω :=
    differentiableOn_smul_tvs hΩ ((differentiableOn_id.sub (differentiableOn_const ξ₀)).pow p) hh
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_iterated_deriv_eq_iteratedDeriv hΩ hph ℓ j hξ₀, map_zero]
  have hℓh : DifferentiableOn ℂ (fun z ↦ ℓ (h z)) Ω :=
    differentiableOn_clm_comp_of_isOpen ℓ hΩ hh
  have hcd : ContDiffAt ℂ j (fun z ↦ ℓ (h z)) ξ₀ :=
    (hℓh.analyticAt (hΩ.mem_nhds hξ₀)).contDiffAt.of_le le_top
  have hfun : (fun z ↦ ℓ ((z - ξ₀) ^ p • h z)) =
      (fun z : ℂ ↦ (z - ξ₀) ^ p) • (fun z ↦ ℓ (h z)) := by
    ext z; simp [map_smul]
  rw [hfun]
  have hleib := iteratedDerivWithin_smul (Set.mem_univ ξ₀) uniqueDiffOn_univ (n := j)
    (f := fun z : ℂ ↦ (z - ξ₀) ^ p) (by fun_prop) hcd.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at hleib
  rw [hleib]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkp : k < p := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) hjp
  have hpow : iteratedDeriv k (fun z : ℂ ↦ (z - ξ₀) ^ p) ξ₀ = 0 := by
    have h0 := congrFun (iteratedDeriv_comp_sub_const k (fun w : ℂ ↦ w ^ p) ξ₀) ξ₀
    have hsub : p - k ≠ 0 := Nat.sub_ne_zero_of_lt hkp
    simpa [sub_self, iteratedDeriv_fun_pow_zero, hsub] using h0
  rw [hpow, zero_smul, smul_zero]

/-- **Local vanishing theorem**: if `h : ℂ → E` is holomorphic on an open disk `Metric.ball ξ₀ R`
and all its iterated derivatives vanish at `ξ₀`, then `h` vanishes identically on the disk. -/
theorem eq_zero_on_ball_of_forall_iterated_deriv_eq_zero [QuasiCompleteSpace ℂ E]
    {h : ℂ → E} {ξ₀ : ℂ} {R : ℝ} (hR : 0 < R) (hh : DifferentiableOn ℂ h (Metric.ball ξ₀ R))
    (hzero : ∀ n : ℕ, deriv^[n] h ξ₀ = 0) {z : ℂ} (hz : z ∈ Metric.ball ξ₀ R) :
    h z = 0 := by
  have hunif := tendstoUniformlyOn_taylorSeries_of_differentiableOn Metric.isOpen_ball hh hR
    (Subset.refl _) isCompact_singleton (Set.singleton_subset_iff.2 hz)
  have ht := hunif.tendsto_at (Set.mem_singleton z)
  have h0 : (fun N ↦ ∑ n ∈ Finset.range N, ((z - ξ₀) ^ n * (n.factorial : ℂ)⁻¹) • deriv^[n] h ξ₀) =
      fun _ ↦ (0 : E) := by
    ext N
    exact Finset.sum_eq_zero fun n _ ↦ by rw [hzero n, smul_zero]
  rw [h0] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end WeakHolomorphy

end LocallyConvex
