module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
public import TauCeti.Analysis.ODE.LyapunovPerron.VectorField

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.LyapunovForm.Inertia
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.Normed.Module.Complexification
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.Linear
import TauCeti.Dynamics.Flow.OfLipschitz
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Measure-Zero Stable Sets and Instability of Unstable Hyperbolic Equilibria

For a $C^1$ autonomous vector field $V \colon E \to E$ on a finite-dimensional real normed space
$E$ with a hyperbolic equilibrium $x_0$ ($V(x_0) = 0$) whose linearization $A = D V(x_0)$ has at
least one eigenvalue with strictly positive real part, this module proves:

1. **Zero Haar measure of the local stable graph**: whenever a projection $P$ for an exponential
   dichotomy of $A$ satisfies $\mathrm{range}(P) \neq \top$, any Lipschitz graph over
   $\mathrm{range}(P)$ has $\mu$-measure zero for any additive Haar measure $\mu$ on $E$
   (`Dynamics.measure_graph_submodule_ne_top_eq_zero`).
2. **Nontrivial unstable directions from spectral or Lyapunov-inertia witnesses**: if $A$ admits
   a complex eigenvalue (root of $\chi_A$) with positive real part, then any forward
   exponential-dichotomy projection $P$ satisfies $\mathrm{range}(P) \neq \top$
   (`Dynamics.range_ne_top_of_dichotomy_of_charpoly_re_pos`). Equivalently, on a real inner
   product space, a symmetric Lyapunov form $S$ with $c \lVert v \rVert^2 \le \langle S A v,
   v \rangle$ ($c > 0$) and $\langle S v_0, v_0 \rangle > 0$ forces hyperbolicity and a positive
   eigenvalue (`Dynamics.measure_stableSet_eq_zero_of_lyapunovForm`,
   `Dynamics.not_lyapunovStable_of_lyapunovForm`).
3. **Instability and Haar-null global basin of attraction**:
   * `Dynamics.not_lyapunovStable_of_hyperbolic_unstable`: $x_0$ is Lyapunov unstable — there is
     $r > 0$ such that every open ball $B(x_0, \delta)$ contains initial states $y_0$ admitting no
     forward solution staying in $\overline{B}(x_0, r)$.
   * `Dynamics.measure_stableSet_eq_zero_of_hyperbolic_unstable`: the global basin of attraction
     $\{y_0 \in E \mid \exists y \text{ forward solution of } V,\; y(0) = y_0 \text{ and }
     y(t) \to x_0\}$ has $\mu$-measure zero for every additive Haar measure $\mu$ on $E$, proved
     without requiring $V$ to be globally Lipschitz via finite-horizon radial retractions and
     Lipschitz pullback.
4. **Positive and sharpness witnesses**: the planar saddle $V(x, y) = (x, -y)$ has Haar-null basin
   at $(0, 0)$, whereas the scalar sink $V(x) = -x$ has infinite-measure basin $\mathbb{R}$.

## Main declarations

* `Dynamics.measure_graph_submodule_ne_top_eq_zero`
* `Dynamics.range_ne_top_of_dichotomy_of_charpoly_re_pos`
* `Dynamics.measure_localStableSet_eq_zero_of_hyperbolic_unstable`
* `Dynamics.not_lyapunovStable_of_hyperbolic_unstable`
* `Dynamics.measure_stableSet_eq_zero_of_hyperbolic_unstable`
* `Dynamics.hyperbolic_and_unstable_of_lyapunovForm`
* `Dynamics.not_lyapunovStable_of_lyapunovForm`
* `Dynamics.measure_stableSet_eq_zero_of_lyapunovForm`
* `Dynamics.planarSaddle_stableSet_volume_zero_witness`
* `Dynamics.scalarSink_stableSet_volume_top_witness`

## References

* Ali Tayyebi, Florian Dörfler, *Hybrid Angle Control and Almost Global Stability of
  Non-synchronous Hybrid AC/DC Power Grids*, arXiv:2203.12256 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Metric MeasureTheory Module Polynomial Set Topology
open scoped NNReal InnerProductSpace

namespace Dynamics

section GraphNull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A Lipschitz perturbation `(z ↦ z + g z)` of a subset of a proper linear subspace `S ≠ ⊤` in a
finite-dimensional real normed space has measure zero for every additive Haar measure. -/
theorem measure_graph_submodule_ne_top_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    {S : Submodule ℝ E} (hS : S ≠ ⊤) {g : E → E} {C : ℝ≥0} (hg : LipschitzWith C g)
    (A : Set E) (hA : A ⊆ (S : Set E)) :
    μ ((fun z : E ↦ z + g z) '' A) = 0 := by
  have hS_null : μ (S : Set E) = 0 := Measure.addHaar_submodule μ S hS
  have hA_null : μ A = 0 := measure_mono_null hA hS_null
  have hLip : LipschitzOnWith (1 + C) (fun z : E ↦ z + g z) A :=
    (LipschitzWith.id.add hg).lipschitzOnWith
  exact hLip.addHaar_image_eq_zero μ μ le_rfl hA_null

end GraphNull

section DichotomyUnstable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `A : E →L[ℝ] E` has a complex eigenvalue `z` (a root of `A.charpoly`) with `0 < z.re`,
then any projection `P` satisfying the forward exponential dichotomy decay bound
`‖exp (t • A) (P v)‖ ≤ K * exp (-α * t) * ‖v‖` (`0 < α`, `0 ≤ t`) cannot have `range P = ⊤`. -/
theorem range_ne_top_of_dichotomy_of_charpoly_re_pos {A P : E →L[ℝ] E} {K α : ℝ≥0}
    (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    {z : ℂ} (hz : aeval z (A : E →ₗ[ℝ] E).charpoly = 0) (hzre : 0 < z.re) :
    LinearMap.range (P : E →ₗ[ℝ] E) ≠ ⊤ := by
  intro htop
  -- If `range P = ⊤`, then every `v : E` satisfies `exp (t • A) v → 0` as `t → +∞`.
  have hdecay : ∀ v : E, Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • A) v) atTop (𝓝 0) := by
    intro v
    obtain ⟨u, hPu⟩ : v ∈ LinearMap.range (P : E →ₗ[ℝ] E) := htop ▸ Submodule.mem_top
    have hbound : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A) v‖ ≤ K * Real.exp (-α * t) * ‖u‖ := by
      intro t ht
      rw [← hPu]
      exact hs t ht u
    have htend : Tendsto (fun t : ℝ ↦ (K : ℝ) * Real.exp (-(α : ℝ) * t) * ‖u‖) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(α : ℝ) * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
      simpa using (tendsto_const_nhds.mul hexp).mul tendsto_const_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' ?_ ?_ htend)
    · exact Eventually.of_forall fun _ ↦ norm_nonneg _
    · exact (eventually_ge_atTop 0).mono fun t ht ↦ hbound t ht
  -- On the other hand, `aeval z A.charpoly = 0` yields a complex eigenvector of `A.complexify`.
  have heig : Module.End.HasEigenvalue (A.toLinearMap.baseChange ℂ) z := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.mem_spectrum_iff_isRoot_charpoly,
      LinearMap.charpoly_baseChange, Polynomial.IsRoot.def, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact hz
  obtain ⟨w_ten, hw_mem, hw_ne⟩ := heig.exists_hasEigenvector
  let w : TauCeti.Complexification E := TauCeti.tensorEquivComplexification E w_ten
  have hw0 : w ≠ 0 := by
    intro h0
    apply hw_ne
    exact (TauCeti.tensorEquivComplexification E).injective (by simpa [w] using h0)
  have hAw : A.complexify w = z • w := by
    have hten : (A.toLinearMap.baseChange ℂ) w_ten = z • w_ten :=
      Module.End.mem_eigenspace_iff.mp hw_mem
    have := congrArg (TauCeti.tensorEquivComplexification E) hten
    rw [LinearMap.tensorEquivComplexification_baseChange, ← ContinuousLinearMap.coe_complexify,
      map_smul] at this
    exact this
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) :=
    .restrictScalars ℚ ℂ _
  have := FiniteDimensional.completeSpace ℝ E
  have : FiniteDimensional ℝ (TauCeti.Complexification E) :=
    (TauCeti.Complexification.equivProd E).symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℂ (TauCeti.Complexification E) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have := FiniteDimensional.completeSpace ℂ (TauCeti.Complexification E)
  have hexp_smul : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • A.complexify) w =
      Complex.exp ((t : ℂ) * z) • w := by
    intro t
    have hsm : ((t : ℂ) • A.complexify) w = ((t : ℂ) * z) • w := by
      rw [FunLike.coe_smul, Pi.smul_apply, hAw, smul_smul]
    simpa [Complex.exp_eq_exp_ℂ] using
      ContinuousLinearMap.exp_apply_of_apply_eq_smul ((t : ℂ) • A.complexify) hsm
  have hexp_real : ∀ t : ℝ, (NormedSpace.exp (t • A)).complexify w =
      Complex.exp ((t : ℂ) * z) • w := by
    intro t
    have hexp : (NormedSpace.exp (t • A)).complexify =
        NormedSpace.exp ((t : ℂ) • A.complexify) := by
      rw [← ContinuousLinearMap.complexifyAlgHom_apply,
        NormedSpace.map_exp (ContinuousLinearMap.complexifyAlgHom E)
          ContinuousLinearMap.continuous_complexifyAlgHom,
        ContinuousLinearMap.complexifyAlgHom_apply]
      congr 1
      ext u <;> simp
    rw [hexp, hexp_smul t]
  have hw_tend : Tendsto (fun t : ℝ ↦ (NormedSpace.exp (t • A)).complexify w) atTop (𝓝 0) := by
    have hre : Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • A) w.re) atTop (𝓝 0) := hdecay w.re
    have him : Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • A) w.im) atTop (𝓝 0) := hdecay w.im
    have hsum : Tendsto (fun t : ℝ ↦
        (TauCeti.Complexification.equivProd E).symm
          (NormedSpace.exp (t • A) w.re, NormedSpace.exp (t • A) w.im))
        atTop (𝓝 ((TauCeti.Complexification.equivProd E).symm (0, 0))) :=
      ((TauCeti.Complexification.equivProd E).symm.continuous.tendsto (0, 0)).comp
        (hre.prodMk_nhds him)
    have hzero :
        (TauCeti.Complexification.equivProd E).symm (0, 0) = (0 : TauCeti.Complexification E) :=
      map_zero _
    rw [hzero] at hsum
    refine hsum.congr fun t ↦ ?_
    ext <;> simp
  have hnorm_tend : Tendsto (fun t : ℝ ↦ ‖(NormedSpace.exp (t • A)).complexify w‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hw_tend
  have hnorm_grow : Tendsto (fun t : ℝ ↦ ‖Complex.exp ((t : ℂ) * z) • w‖) atTop atTop := by
    have hexp_norm : ∀ t : ℝ, ‖Complex.exp ((t : ℂ) * z) • w‖ =
        Real.exp (t * z.re) * ‖w‖ := by
      intro t
      rw [norm_smul, Complex.norm_exp]
      simp [Complex.mul_re]
    simp_rw [hexp_norm]
    have hmul : Tendsto (fun t : ℝ ↦ t * z.re) atTop atTop :=
      tendsto_id.atTop_mul_const hzre
    exact (Real.tendsto_exp_atTop.comp hmul).atTop_mul_const (norm_pos_iff.mpr hw0)
  have hnorm_grow' : Tendsto (fun t : ℝ ↦ ‖(NormedSpace.exp (t • A)).complexify w‖) atTop atTop :=
    hnorm_grow.congr fun t ↦ by rw [hexp_real t]
  exact not_tendsto_atTop_of_tendsto_nhds hnorm_tend hnorm_grow'

end DichotomyUnstable

section LocalAndGlobalStableNull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Local stable-set confinement has Haar measure zero** for a hyperbolic equilibrium `x₀` of a
`C¹` vector field `V` whose linearization `A` admits a complex eigenvalue with positive real part:
there exists `r > 0` such that the set of initial states `y₀` admitting a forward solution staying
in `closedBall x₀ r` has `μ`-measure zero for any additive Haar measure `μ`. -/
theorem measure_localStableSet_eq_zero_of_hyperbolic_unstable
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {V : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hV : ContDiffAt ℝ 1 V x₀) (hx₀ : V x₀ = 0) (hA : HasFDerivAt V A x₀)
    (hhyp : ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0)
    (hunstable : ∃ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    ∃ r > (0 : ℝ),
      μ {y₀ : E | ∃ y : ℝ → E, IsIntegralCurveOn y (fun _ w ↦ V w) (Set.Ici 0) ∧
        y 0 = y₀ ∧ MapsTo y (Set.Ici 0) (closedBall x₀ r)} = 0 := by
  obtain ⟨P, hP, hAP, K, α, _, hα, hs, hu⟩ :=
    A.exists_projection_exponential_bounds_of_charpoly hhyp
  obtain ⟨z₀, hz₀, hz₀_re⟩ := hunstable
  have hP_ne_top : LinearMap.range (P : E →ₗ[ℝ] E) ≠ ⊤ :=
    range_ne_top_of_dichotomy_of_charpoly_re_pos hα hs hz₀ hz₀_re
  obtain ⟨r, hr, _, ρ, hρ, g, C, hg, _, _, _, _, _, hgraph, _⟩ :=
    ContinuousLinearMap.exists_localStableGraph_of_contDiffAt A P hs hu hα hP hAP
      le_rfl hV hx₀ hA zero_lt_one
  let r' : ℝ := min r (ρ / (‖P‖ + 1))
  have hr' : 0 < r' := lt_min hr (div_pos hρ (by positivity))
  refine ⟨r', hr', ?_⟩
  let W_disp : Set E := (fun z : E ↦ z + g z) '' (Set.range P ∩ closedBall 0 ρ)
  have hW_disp_null : μ W_disp = 0 := by
    refine measure_graph_submodule_ne_top_eq_zero μ hP_ne_top hg (Set.range P ∩ closedBall 0 ρ) ?_
    exact inter_subset_left
  have hW_shift_null : μ ((fun w : E ↦ x₀ + w) '' W_disp) = 0 := by
    have hLip : LipschitzOnWith (0 + 1) (fun w : E ↦ x₀ + w) W_disp :=
      (LipschitzWith.const x₀ |>.add LipschitzWith.id).lipschitzOnWith
    exact hLip.addHaar_image_eq_zero μ μ le_rfl hW_disp_null
  refine measure_mono_null ?_ hW_shift_null
  rintro y₀ ⟨y, hy_ic, rfl, hy_maps⟩
  let w : ℝ → E := fun t ↦ y t - x₀
  have hw_ic : IsIntegralCurveOn w (fun _ u ↦ V (x₀ + u)) (Set.Ici 0) := by
    intro t ht
    have hdt := hy_ic t ht
    have hdx : HasDerivWithinAt w (V (y t)) (Set.Ici 0) t := hdt.sub_const x₀
    simpa [w, add_sub_cancel] using hdx
  have hw_maps : MapsTo w (Set.Ici 0) (closedBall 0 r) := by
    intro t ht
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact (mem_closedBall.mp (hy_maps ht)).trans (min_le_left _ _)
  have hPnorm : ‖P (y 0 - x₀)‖ ≤ ρ := by
    have h0 : ‖y 0 - x₀‖ ≤ r' := by
      rw [← dist_eq_norm]
      exact mem_closedBall.mp (hy_maps (mem_Ici.mpr le_rfl))
    have h0' : ‖y 0 - x₀‖ ≤ ρ / (‖P‖ + 1) := h0.trans (min_le_right _ _)
    calc ‖P (y 0 - x₀)‖ ≤ ‖P‖ * ‖y 0 - x₀‖ := P.le_opNorm _
      _ ≤ (‖P‖ + 1) * (ρ / (‖P‖ + 1)) := by
          gcongr
          linarith [norm_nonneg P]
      _ = ρ := mul_div_cancel₀ ρ (by positivity)
  have hw0_mem : w 0 ∈ (fun z : E ↦ z + g z) '' (Set.range P ∩ closedBall 0 ρ) := by
    rw [← hgraph]
    exact ⟨⟨w, hw_ic, rfl, hw_maps⟩, hPnorm⟩
  exact ⟨w 0, hw0_mem, by simp [w]⟩

/-- **Lyapunov instability of a hyperbolic equilibrium with an unstable eigenvalue**:
there exists `r > 0` such that every open neighborhood `ball x₀ δ` contains a point `y₀`
admitting no forward solution of `y' = V(y)` staying inside `closedBall x₀ r` for all `t ≥ 0`. -/
theorem not_lyapunovStable_of_hyperbolic_unstable
    {V : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hV : ContDiffAt ℝ 1 V x₀) (hx₀ : V x₀ = 0) (hA : HasFDerivAt V A x₀)
    (hhyp : ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0)
    (hunstable : ∃ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    ∃ r > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ y₀ ∈ ball x₀ δ,
      ¬ ∃ y : ℝ → E, IsIntegralCurveOn y (fun _ w ↦ V w) (Set.Ici 0) ∧
        y 0 = y₀ ∧ MapsTo y (Set.Ici 0) (closedBall x₀ r) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  obtain ⟨r, hr, hnull⟩ :=
    measure_localStableSet_eq_zero_of_hyperbolic_unstable μ hV hx₀ hA hhyp hunstable
  refine ⟨r, hr, fun δ hδ ↦ ?_⟩
  have hball_pos : 0 < μ (ball x₀ δ) := IsOpen.measure_pos μ isOpen_ball ⟨x₀, mem_ball_self hδ⟩
  by_contra hnot
  push Not at hnot
  have hle : μ (ball x₀ δ) ≤ μ {y₀ : E | ∃ y : ℝ → E,
      IsIntegralCurveOn y (fun _ w ↦ V w) (Set.Ici 0) ∧
      y 0 = y₀ ∧ MapsTo y (Set.Ici 0) (closedBall x₀ r)} :=
    measure_mono fun y₀ hy₀ ↦ hnot y₀ hy₀
  rw [hnull] at hle
  exact not_lt_of_ge hle hball_pos

/-- **Global basin of attraction has Haar measure zero** for any `C¹` vector field `V : E → E`
on a finite-dimensional real normed space `E` at a hyperbolic equilibrium `x₀` whose linearization
`A` admits an eigenvalue with strictly positive real part. Does not require `V` to be globally
Lipschitz: trajectories are partitioned by horizon `N` and ball radius `M`, and pulled back via
global flows of radially retracted vector fields. -/
theorem measure_stableSet_eq_zero_of_hyperbolic_unstable
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {V : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hV : ContDiff ℝ 1 V) (hx₀ : V x₀ = 0) (hA : HasFDerivAt V A x₀)
    (hhyp : ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0)
    (hunstable : ∃ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    μ {y₀ : E | ∃ y : ℝ → E, IsIntegralCurveOn y (fun _ w ↦ V w) (Set.Ici 0) ∧
      y 0 = y₀ ∧ Tendsto y atTop (𝓝 x₀)} = 0 := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨r, hr, hWloc_null⟩ :=
    measure_localStableSet_eq_zero_of_hyperbolic_unstable μ hV.contDiffAt hx₀ hA hhyp hunstable
  let Wloc : Set E := {y₀ : E | ∃ y : ℝ → E,
    IsIntegralCurveOn y (fun _ w ↦ V w) (Set.Ici 0) ∧
    y 0 = y₀ ∧ MapsTo y (Set.Ici 0) (closedBall x₀ r)}
  -- Decomposition into countable pieces `S_NM` indexed by `(N, M) : ℕ × ℕ`:
  let S_NM : ℕ → ℕ → Set E := fun N M ↦ {y₀ : E | ∃ y : ℝ → E,
    IsIntegralCurveOn y (fun _ w ↦ V w) (Set.Ici 0) ∧ y 0 = y₀ ∧
    MapsTo y (Icc (0 : ℝ) N) (closedBall 0 (M : ℝ)) ∧ y (N : ℝ) ∈ Wloc}
  have hcover : {y₀ : E | ∃ y : ℝ → E, IsIntegralCurveOn y (fun _ w ↦ V w) (Set.Ici 0) ∧
      y 0 = y₀ ∧ Tendsto y atTop (𝓝 x₀)} ⊆ ⋃ (N : ℕ) (M : ℕ), S_NM N M := by
    rintro y₀ ⟨y, hy_ic, rfl, hy_lim⟩
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hy_lim r hr
    obtain ⟨N, hTN⟩ := exists_nat_ge (max T 0)
    have hN0 : T ≤ (N : ℝ) := (le_max_left T 0).trans hTN
    have hyN_Wloc : y (N : ℝ) ∈ Wloc := by
      refine ⟨fun s ↦ y ((N : ℝ) + s), fun s hs ↦ ?_, by simp, fun s hs ↦ ?_⟩
      · have hs' : (N : ℝ) + s ∈ Set.Ici (0 : ℝ) := add_nonneg (Nat.cast_nonneg N) hs
        have hd : HasDerivWithinAt y (V (y ((N : ℝ) + s))) (Set.Ici 0) ((N : ℝ) + s) :=
          hy_ic ((N : ℝ) + s) hs'
        have hshift : HasDerivWithinAt (fun t : ℝ ↦ (N : ℝ) + t) 1 (Set.Ici 0) s := by
          simpa using ((hasDerivAt_id s).const_add (N : ℝ)).hasDerivWithinAt
        have hmaps : MapsTo (fun t : ℝ ↦ (N : ℝ) + t) (Set.Ici 0) (Set.Ici 0) :=
          fun t ht ↦ add_nonneg (Nat.cast_nonneg N) ht
        simpa [Function.comp_def] using hd.scomp s hshift hmaps
      · exact mem_closedBall.mpr (hT ((N : ℝ) + s) (by linarith [mem_Ici.mp hs])).le
    have hy_cont : ContinuousOn y (Icc (0 : ℝ) N) := fun t ht ↦
      (hy_ic t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
    obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hy_cont).isBounded.exists_norm_le
    obtain ⟨M, hCM⟩ := exists_nat_ge C
    refine mem_iUnion.mpr ⟨N, mem_iUnion.mpr ⟨M, ⟨y, hy_ic, rfl, fun t ht ↦ ?_, hyN_Wloc⟩⟩⟩
    exact mem_closedBall_zero_iff.mpr ((hC (y t) ⟨t, ht, rfl⟩).trans hCM)
  refine measure_mono_null hcover (measure_iUnion_null fun N ↦ measure_iUnion_null fun M ↦ ?_)
  -- On `closedBall 0 (M + 1)`, `V` is Lipschitz; extend globally by radial retraction.
  have hLipOn : ∃ K : ℝ≥0, LipschitzOnWith K V (closedBall (0 : E) ((M : ℝ) + 1)) := by
    have hcomp : IsCompact (closedBall (0 : E) ((M : ℝ) + 1)) :=
      isCompact_closedBall 0 ((M : ℝ) + 1)
    have hcont : ContinuousOn (fderiv ℝ V) (closedBall (0 : E) ((M : ℝ) + 1)) :=
      (hV.continuous_fderiv one_ne_zero).continuousOn
    obtain ⟨B, hB⟩ := (hcomp.image_of_continuousOn hcont).isBounded.exists_norm_le
    let K : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
    refine ⟨K, (convex_closedBall (0 : E) ((M : ℝ) + 1)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ hV.differentiable one_ne_zero x) fun x hx ↦ ?_⟩
    exact (hB (fderiv ℝ V x) ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  obtain ⟨K, hKV⟩ := hLipOn
  let VM : E → E := V ∘ TauCeti.centeredRadialRetraction (0 : E) ((M : ℝ) + 1)
  have hVM_lip : LipschitzWith (K * 2) VM :=
    hKV.comp_centeredRadialRetraction (by positivity)
  have hVM_eq : EqOn VM V (closedBall (0 : E) ((M : ℝ) + 1)) := fun z hz ↦ by
    simp only [VM, Function.comp_apply, TauCeti.centeredRadialRetraction_of_mem_closedBall hz]
  let φ := TauCeti.flowOfLipschitz VM hVM_lip
  have hsub : S_NM N M ⊆ (φ (-(N : ℝ))) '' Wloc := by
    rintro y₀ ⟨y, hy_ic, rfl, hy_maps, hyN_Wloc⟩
    have hy_VM : IsIntegralCurveOn y (fun _ w ↦ VM w) (Icc (0 : ℝ) N) := by
      intro t ht
      have hz : y t ∈ closedBall (0 : E) ((M : ℝ) + 1) :=
        closedBall_subset_closedBall (by linarith) (hy_maps ht)
      change HasDerivWithinAt y (VM (y t)) (Icc 0 (N : ℝ)) t
      rw [hVM_eq hz]
      exact (hy_ic t ht.1).mono Icc_subset_Ici_self
    have hyN_eq : y (N : ℝ) = φ (N : ℝ) (y 0) := by
      have hst : uIcc (0 : ℝ) N ⊆ Icc (0 : ℝ) N := by
        rw [uIcc_of_le (Nat.cast_nonneg N)]
      exact TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hVM_lip hy_VM hst
    refine ⟨y (N : ℝ), hyN_Wloc, ?_⟩
    rw [hyN_eq, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
  refine measure_mono_null hsub ?_
  have hφ_lip : LipschitzOnWith (Real.exp ((K * 2 : ℝ≥0) * |(-(N : ℝ))|)).toNNReal
      (φ (-(N : ℝ))) Wloc :=
    (TauCeti.lipschitzWith_flowOfLipschitz hVM_lip (-(N : ℝ))).lipschitzOnWith
  exact hφ_lip.addHaar_image_eq_zero μ μ le_rfl hWloc_null

end LocalAndGlobalStableNull

section LyapunovFormCriterion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- From a symmetric Lyapunov form `S` (`c ‖v‖^2 ≤ ⟪S (A v), v⟫`, `c > 0`) with a vector
`v₀` satisfying `0 < ⟪S v₀, v₀⟫`, deduce both hyperbolicity of `A` and existence of a complex
eigenvalue with positive real part. -/
theorem hyperbolic_and_unstable_of_lyapunovForm {A S : E →L[ℝ] E} {c : ℝ}
    (hS : (S : E →ₗ[ℝ] E).IsSymmetric) (hc : 0 < c)
    (hcS : ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ)
    (hv₀ : ∃ v₀ : E, 0 < ⟪S v₀, v₀⟫_ℝ) :
    (∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0) ∧
      ∃ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re := by
  have hL : A.HasLyapunovForm := ContinuousLinearMap.hasLyapunovForm_iff.mpr ⟨S, hS, c, hc, hcS⟩
  have hhyp : ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0 := by
    intro z hz hre
    have heig : Module.End.HasEigenvalue (A.toLinearMap.baseChange ℂ) z := by
      rw [Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.mem_spectrum_iff_isRoot_charpoly,
        LinearMap.charpoly_baseChange, Polynomial.IsRoot.def, Polynomial.eval_map,
        ← Polynomial.aeval_def]
      exact hz
    obtain ⟨w_ten, hw_mem, hw_ne⟩ := heig.exists_hasEigenvector
    let w : TauCeti.Complexification E := TauCeti.tensorEquivComplexification E w_ten
    have hw0 : w ≠ 0 := fun h0 ↦ hw_ne ((TauCeti.tensorEquivComplexification E).injective
      (by simpa [w] using h0))
    have hAw : A.complexify w = z • w := by
      have hten : (A.toLinearMap.baseChange ℂ) w_ten = z • w_ten :=
        Module.End.mem_eigenspace_iff.mp hw_mem
      have := congrArg (TauCeti.tensorEquivComplexification E) hten
      rwa [LinearMap.tensorEquivComplexification_baseChange, ← ContinuousLinearMap.coe_complexify,
        map_smul] at this
    have hre' : A w.re = -z.im • w.im := by
      simpa [hre] using congrArg TauCeti.Complexification.re hAw
    have him' : A w.im = z.im • w.re := by
      simpa [hre] using congrArg TauCeti.Complexification.im hAw
    obtain ⟨h1, h2⟩ := hL.eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul hre' him'
    exact hw0 (TauCeti.Complexification.ext h1 h2)
  refine ⟨hhyp, ?_⟩
  -- If all roots of `charpoly` satisfied `z.re ≤ 0` (hence `z.re < 0` by `hhyp`), then
  -- `exp (t • A) v → 0` as `t → +∞` for all `v : E`, forcing `A.stableSubspace = ⊤` and
  -- `A.unstableSubspace = ⊥`, contradicting `0 < finrank ℝ A.unstableSubspace` from
  -- `0 < ⟪S v₀, v₀⟫`.
  by_contra hall
  push Not at hall
  have hneg : ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re < 0 := fun z hz ↦
    lt_of_le_of_ne (hall z hz) (hhyp z hz)
  have hp : Polynomial.aeval A (A : E →ₗ[ℝ] E).charpoly = 0 := by
    refine ContinuousLinearMap.coe_injective ?_
    have hmap : (((Polynomial.aeval A) (A : E →ₗ[ℝ] E).charpoly : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        Polynomial.aeval (A : E →ₗ[ℝ] E) (A : E →ₗ[ℝ] E).charpoly := by
      let φ : (E →L[ℝ] E) →ₐ[ℝ] (E →ₗ[ℝ] E) :=
        { toFun := ContinuousLinearMap.toLinearMap
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl
          commutes' := fun _ ↦ rfl }
      exact (Polynomial.aeval_algHom_apply φ A _).symm
    change (((Polynomial.aeval A) (A : E →ₗ[ℝ] E).charpoly : E →L[ℝ] E) : E →ₗ[ℝ] E) = 0
    rw [hmap]
    exact LinearMap.aeval_self_charpoly _
  obtain ⟨K, α, hK, hα, hdec⟩ := A.exists_norm_exp_smul_le_of_aeval_eq_zero hp hneg
  have hst_top : A.stableSubspace = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    rw [ContinuousLinearMap.mem_stableSubspace]
    have htend : Tendsto (fun t : ℝ ↦ K * Real.exp (-α * t) * ‖v‖) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
      simpa using (tendsto_const_nhds.mul hexp).mul tendsto_const_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' ?_ ?_ htend)
    · exact Eventually.of_forall fun _ ↦ norm_nonneg _
    · exact (eventually_ge_atTop 0).mono fun t ht ↦ by
        calc ‖NormedSpace.exp (t • A) v‖ ≤ ‖NormedSpace.exp (t • A)‖ * ‖v‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ K * Real.exp (-α * t) * ‖v‖ := by gcongr; exact hdec t ht
  obtain ⟨v₀, hv₀_pos⟩ := hv₀
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_pos
  have hv₀_st' : v₀ ∈ A.stableSubspace := hst_top ▸ Submodule.mem_top
  have hneg_v₀ :=
    ContinuousLinearMap.inner_apply_self_neg_of_mem_stableSubspace hS hc hcS hv₀_st' hv₀_ne
  linarith

/-- **Lyapunov-form Lyapunov instability**: if `V x₀ = 0`, `HasFDerivAt V A x₀`, `A` has a
symmetric Lyapunov form `S` (`c ‖v‖^2 ≤ ⟪S (A v), v⟫`, `c > 0`), and `∃ v₀, 0 < ⟪S v₀, v₀⟫`,
then `x₀` is Lyapunov unstable. -/
theorem not_lyapunovStable_of_lyapunovForm
    {V : E → E} {x₀ : E} {A S : E →L[ℝ] E} {c : ℝ}
    (hV : ContDiffAt ℝ 1 V x₀) (hx₀ : V x₀ = 0) (hA : HasFDerivAt V A x₀)
    (hS : (S : E →ₗ[ℝ] E).IsSymmetric) (hc : 0 < c)
    (hcS : ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ)
    (hv₀ : ∃ v₀ : E, 0 < ⟪S v₀, v₀⟫_ℝ) :
    ∃ r > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ y₀ ∈ ball x₀ δ,
      ¬ ∃ y : ℝ → E, IsIntegralCurveOn y (fun _ w ↦ V w) (Set.Ici 0) ∧
        y 0 = y₀ ∧ MapsTo y (Set.Ici 0) (closedBall x₀ r) := by
  obtain ⟨hhyp, hunstable⟩ := hyperbolic_and_unstable_of_lyapunovForm hS hc hcS hv₀
  exact not_lyapunovStable_of_hyperbolic_unstable hV hx₀ hA hhyp hunstable

/-- **Lyapunov-form criterion for measure-zero stable sets**: on a finite-dimensional real inner
product space `E`, if a continuous-time linearization `A` has a symmetric Lyapunov form `S`
(`∀ v, c * ‖v‖^2 ≤ ⟪S (A v), v⟫` with `c > 0`) and admits a vector `v₀` with `0 < ⟪S v₀, v₀⟫`,
then every `C¹` field with `V x₀ = 0` and `HasFDerivAt V A x₀` has a Haar-null global basin
of attraction. -/
theorem measure_stableSet_eq_zero_of_lyapunovForm
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {V : E → E} {x₀ : E} {A S : E →L[ℝ] E} {c : ℝ}
    (hV : ContDiff ℝ 1 V) (hx₀ : V x₀ = 0) (hA : HasFDerivAt V A x₀)
    (hS : (S : E →ₗ[ℝ] E).IsSymmetric) (hc : 0 < c)
    (hcS : ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ)
    (hv₀ : ∃ v₀ : E, 0 < ⟪S v₀, v₀⟫_ℝ) :
    μ {y₀ : E | ∃ y : ℝ → E, IsIntegralCurveOn y (fun _ w ↦ V w) (Set.Ici 0) ∧
      y 0 = y₀ ∧ Tendsto y atTop (𝓝 x₀)} = 0 := by
  obtain ⟨hhyp, hunstable⟩ := hyperbolic_and_unstable_of_lyapunovForm hS hc hcS hv₀
  exact measure_stableSet_eq_zero_of_hyperbolic_unstable μ hV hx₀ hA hhyp hunstable

end LyapunovFormCriterion

section Witnesses

/-- **Positive planar saddle witness**: for the planar linear saddle `V(x, y) = (x, -y)` on
`EuclideanSpace ℝ (Fin 2)`, `0` is hyperbolic with positive eigenvalue `1`, hence Lyapunov unstable,
and its global basin of attraction has Lebesgue measure zero. -/
theorem planarSaddle_stableSet_volume_zero_witness :
    let V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![z 0, -z 1]
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      {y₀ | ∃ y : ℝ → EuclideanSpace ℝ (Fin 2),
        IsIntegralCurveOn y (fun _ w ↦ V w) (Set.Ici 0) ∧
          y 0 = y₀ ∧ Tendsto y atTop (𝓝 0)} = 0 := by
  intro V
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := V
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [V]; ring
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [V] }
  let S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ WithLp.toLp 2 ![z 0, -z 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
  have hS : (S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric := by
    intro x y
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [S]
  have hcS : ∀ v : EuclideanSpace ℝ (Fin 2), 1 * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ := by
    intro v
    rw [one_mul, PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [S, A, V]
  have hv₀ : ∃ v₀ : EuclideanSpace ℝ (Fin 2), 0 < ⟪S v₀, v₀⟫_ℝ := by
    refine ⟨WithLp.toLp 2 ![1, 0], ?_⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [S]
  have hV_cont : ContDiff ℝ 1 V := by
    change ContDiff ℝ 1 (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    exact A.contDiff
  have hA_deriv : HasFDerivAt V A 0 := by
    change HasFDerivAt (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) A 0
    exact A.hasFDerivAt
  have hV0 : V 0 = 0 := by ext i; fin_cases i <;> simp [V]
  exact measure_stableSet_eq_zero_of_lyapunovForm volume hV_cont hV0 hA_deriv hS one_pos hcS hv₀

/-- **Sharpness witness (scalar sink)**: for `V(x) = -x` on `ℝ`, every initial condition decays to
`0`, so the global basin of attraction equals `Set.univ` and has measure `⊤ ≠ 0`, showing the
unstable-eigenvalue hypothesis is essential. -/
theorem scalarSink_stableSet_volume_top_witness :
    (volume : Measure ℝ)
      {y₀ : ℝ | ∃ y : ℝ → ℝ, IsIntegralCurveOn y (fun _ w ↦ -w) (Set.Ici 0) ∧
        y 0 = y₀ ∧ Tendsto y atTop (𝓝 0)} = ⊤ := by
  have huniv : {y₀ : ℝ | ∃ y : ℝ → ℝ, IsIntegralCurveOn y (fun _ w ↦ -w) (Set.Ici 0) ∧
      y 0 = y₀ ∧ Tendsto y atTop (𝓝 0)} = Set.univ := by
    ext y₀
    refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨fun t ↦ y₀ * Real.exp (-t), fun t _ ↦ ?_, by simp, ?_⟩⟩
    · have hd : HasDerivAt (fun s : ℝ ↦ y₀ * Real.exp (-s)) (-(y₀ * Real.exp (-t))) t := by
        simpa [mul_neg] using ((hasDerivAt_neg t).exp.const_mul y₀)
      exact hd.hasDerivWithinAt
    · simpa using (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot))
  rw [huniv, Real.volume_univ]

end Witnesses

end Dynamics
