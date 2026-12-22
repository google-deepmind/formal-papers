module

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral

/-!
# Analytic Local-Order Theory for Non-Autonomous Runge–Kutta Methods

Linear-invariant preservation, analytic local truncation order `HasLocalOrderAt`, smoothness
bootstrapping for non-autonomous ODE solutions, normed-space Taylor and stage-increment asymptotic
lemmas via autonomization, and sufficiency of classical order-1 and order-2 Butcher conditions for
analytic orders 1 and 2 (`HasOrder 1`, `HasOrder 2`).

## Main declarations

- `ButcherTableau.stageOutNonauto_preserves_linear`,
  `ButcherTableau.explicitStepNonauto_preserves_linear`.
- `ButcherTableau.HasLocalOrderAt` (`hasLocalOrderAt_def`, `hasLocalOrderAt_iff`, `mono`,
  `congr_eventuallyEq`), `ButcherTableau.contDiffAt_solution_of_hasDerivAt`,
  `ButcherTableau.HasOrder` (`hasOrder_def`, `hasOrder_iff`, `hasLocalOrderAt_of_le`),
  `ButcherTableau.IsExplicit.tendsto_explicitStagesNonauto`,
  `ButcherTableau.HasOrder.explicitStepNonauto`.
- `ButcherTableau.isBigO_taylorMap`, `ButcherTableau.isBigO_multilinearDiagSub`,
  `ButcherTableau.autonomizedField`, `ButcherTableau.contDiffAt_autonomizedField`,
  `ButcherTableau.autonomizedCurve_hasDerivAt`, `ButcherTableau.stageShift`,
  `ButcherTableau.stageShift_isBigO_one`, `ButcherTableau.stageShift_bootstrap`,
  `ButcherTableau.stageOutNonauto_hasLocalOrderAt_of_stageApprox`,
  `ButcherTableau.odeSolution_iteratedDeriv_one_two`, `ButcherTableau.stageApprox_order_two`.
- `ButcherTableau.IsOrderOne.hasLocalOrderAt_one`, `ButcherTableau.IsOrderTwo.hasLocalOrderAt_two`,
  `ButcherTableau.IsOrderOne.hasOrder_one`, `ButcherTableau.IsOrderTwo.hasOrder_two`,
  `ButcherTableau.forwardEulerTableau_hasOrder_one`, `ButcherTableau.heunTableau_hasOrder_two`.

## References

* Abhijit Biswas, David I. Ketcheson, *Multiple-Relaxation Runge Kutta Methods for Conservative
  Dynamical Systems*, arXiv:2302.05235 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Asymptotics Topology

/-! ### Linear Invariants, Local Order, and Analytic Butcher Order -/

namespace ButcherTableau

section LinearInvariants
variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Any non-autonomous Runge–Kutta readout `T.stageOutNonauto` preserves every linear functional
`I : E →ₗ[ℝ] ℝ` annihilating the vector field `f`. -/
theorem stageOutNonauto_preserves_linear (T : ButcherTableau s) (I : E →ₗ[ℝ] ℝ)
    (f : ℝ → E → E) (hf : ∀ t u, I (f t u) = 0) (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E) :
    I (T.stageOutNonauto f t₀ h y₀ Y) = I y₀ := by
  rw [stageOutNonauto_apply, map_add, map_smul, map_sum]; simp [hf]

/-- Any explicit non-autonomous Runge–Kutta step `T.explicitStepNonauto` preserves every linear
functional `I : E →ₗ[ℝ] ℝ` annihilating the vector field `f`. -/
theorem explicitStepNonauto_preserves_linear (T : ButcherTableau s) (I : E →ₗ[ℝ] ℝ)
    (f : ℝ → E → E) (hf : ∀ t u, I (f t u) = 0) (t₀ h : ℝ) (y₀ : E) :
    I (T.explicitStepNonauto f t₀ h y₀) = I y₀ := by
  rw [explicitStepNonauto_apply]; exact T.stageOutNonauto_preserves_linear I f hf t₀ h y₀ _

end LinearInvariants

section AnalyticOrder

/-- A one-step map `h ↦ Φ h` approximates a curve `u : ℝ → E` at `t₀` to local order `p` if
`Φ h - u (t₀ + h) = O(h ^ (p + 1))` as `h → 0⁺`. -/
@[expose] def HasLocalOrderAt {E : Type*} [NormedAddCommGroup E] (Φ : ℝ → E) (u : ℝ → E)
    (t₀ : ℝ) (p : ℕ) : Prop :=
  (fun h : ℝ ↦ Φ h - u (t₀ + h)) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ (p + 1)

/-- Definitional unfolding of `ButcherTableau.HasLocalOrderAt`. -/
lemma hasLocalOrderAt_def {E : Type*} [NormedAddCommGroup E] (Φ : ℝ → E) (u : ℝ → E)
    (t₀ : ℝ) (p : ℕ) :
    HasLocalOrderAt Φ u t₀ p =
      ((fun h : ℝ ↦ Φ h - u (t₀ + h)) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ (p + 1)) := by rfl

/-- Characterization of `ButcherTableau.HasLocalOrderAt` via `Asymptotics.IsBigO`. -/
@[simp, grind =] lemma hasLocalOrderAt_iff {E : Type*} [NormedAddCommGroup E] (Φ : ℝ → E)
    (u : ℝ → E) (t₀ : ℝ) (p : ℕ) :
    HasLocalOrderAt Φ u t₀ p ↔
      (fun h : ℝ ↦ Φ h - u (t₀ + h)) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ (p + 1) := by exact Iff.rfl

/-- Local approximation order `HasLocalOrderAt` is monotone downward in `p`. -/
theorem HasLocalOrderAt.mono {E : Type*} [NormedAddCommGroup E] {Φ : ℝ → E} {u : ℝ → E}
    {t₀ : ℝ} {p q : ℕ} (hqp : q ≤ p) (hΦ : HasLocalOrderAt Φ u t₀ p) :
    HasLocalOrderAt Φ u t₀ q := by
  rw [hasLocalOrderAt_iff] at hΦ ⊢
  refine hΦ.trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with
    h hh0 hh1
  simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ h from hh0)] using
    pow_le_pow_of_le_one hh0 (le_of_lt hh1) (Nat.add_le_add_right hqp 1)

/-- `HasLocalOrderAt` is invariant under eventual equality of the step map on `𝓝[≥] 0`. -/
theorem HasLocalOrderAt.congr_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    {Φ Ψ : ℝ → E} {u : ℝ → E} {t₀ : ℝ} {p : ℕ}
    (hΦ : HasLocalOrderAt Φ u t₀ p) (heq : Φ =ᶠ[𝓝[≥] 0] Ψ) :
    HasLocalOrderAt Ψ u t₀ p :=
  hΦ.congr' (heq.mono fun _ hh ↦ congrArg (· - u _) hh) Filter.EventuallyEq.rfl

/-- Smoothness bootstrapping for non-autonomous ODEs on any real normed space: if
`Function.uncurry f` is `C^n` at `(t₀, u t₀)` and `u` solves `u'(t) = f t (u t)` on a neighborhood
of `t₀`, then `u` is `C^(n + 1)` at `t₀`. -/
theorem contDiffAt_solution_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ n (Function.uncurry f) (t₀, u t₀))
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t) :
    ContDiffAt ℝ (n + 1 : ℕ) u t₀ := by
  let Φ : E →L[ℝ] (ℝ →L[ℝ] E) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).toContinuousLinearMap
  have hF : ∃ U ∈ 𝓝 t₀, ∀ t ∈ U, HasFDerivAt u (Φ (f t (u t))) t := by
    rcases Filter.eventually_iff_exists_mem.mp hu with ⟨U, hU, huU⟩
    exact ⟨U, hU, fun t ht ↦ (huU t ht).hasFDerivAt⟩
  have hk : ∀ k : ℕ, k ≤ n → ContDiffAt ℝ k u t₀ := by
    intro k
    induction k with
    | zero =>
      intro _
      rcases Filter.eventually_iff_exists_mem.mp hu with ⟨U, hU, huU⟩
      exact contDiffAt_zero.mpr ⟨U, hU, fun t ht ↦ (huU t ht).continuousAt.continuousWithinAt⟩
    | succ k ih =>
      intro hkn
      have hcomp : ContDiffAt ℝ k (fun t ↦ Φ (f t (u t))) t₀ := by
        change ContDiffAt ℝ k (Φ ∘ (Function.uncurry f ∘ fun t ↦ (t, u t))) t₀
        exact Φ.contDiff.contDiffAt.comp t₀
          ((hf.of_le (by exact_mod_cast Nat.le_of_succ_le hkn)).comp t₀
            (contDiffAt_id.prodMk (ih (Nat.le_of_succ_le hkn))))
      exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_, hF, hcomp⟩
  have hcomp : ContDiffAt ℝ n (fun t ↦ Φ (f t (u t))) t₀ := by
    change ContDiffAt ℝ n (Φ ∘ (Function.uncurry f ∘ fun t ↦ (t, u t))) t₀
    exact Φ.contDiff.contDiffAt.comp t₀
      (hf.comp t₀ (contDiffAt_id.prodMk (hk n le_rfl)))
  exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_, hF, hcomp⟩

/-- Analytic local order `p` for a Butcher tableau `T` at universe level `u`: for every real
normed space `E : Type u`, every `C^(max p 1)` vector field `f`, every local ODE solution `u` near
`t₀`, and every branch of stage solutions `Y h → fun _ ↦ u t₀` as `h → 0⁺`, the stage readout has
local order `p` at `t₀`. -/
@[expose] def HasOrder.{u} {s : ℕ} (T : ButcherTableau s) (p : ℕ) : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ} {Y : ℝ → Fin s → E},
    ContDiffAt ℝ (max p 1 : ℕ) (Function.uncurry f) (t₀, u t₀) →
    (∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t) →
    (∀ᶠ h in 𝓝[≥] 0, T.IsStageSolutionNonauto f t₀ h (u t₀) (Y h)) →
    Filter.Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u t₀)) →
    HasLocalOrderAt (fun h ↦ T.stageOutNonauto f t₀ h (u t₀) (Y h)) u t₀ p

/-- Definitional unfolding of `ButcherTableau.HasOrder`. -/
lemma hasOrder_def.{u} {s : ℕ} (T : ButcherTableau s) (p : ℕ) :
    T.HasOrder.{u} p =
      (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ} {Y : ℝ → Fin s → E},
        ContDiffAt ℝ (max p 1 : ℕ) (Function.uncurry f) (t₀, u t₀) →
        (∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t) →
        (∀ᶠ h in 𝓝[≥] 0, T.IsStageSolutionNonauto f t₀ h (u t₀) (Y h)) →
        Filter.Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u t₀)) →
        HasLocalOrderAt (fun h ↦ T.stageOutNonauto f t₀ h (u t₀) (Y h)) u t₀ p) := by rfl

/-- Characterization of `ButcherTableau.HasOrder`. -/
@[simp, grind =] lemma hasOrder_iff.{u} {s : ℕ} {T : ButcherTableau s} {p : ℕ} :
    T.HasOrder.{u} p ↔
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ} {Y : ℝ → Fin s → E},
        ContDiffAt ℝ (max p 1 : ℕ) (Function.uncurry f) (t₀, u t₀) →
        (∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t) →
        (∀ᶠ h in 𝓝[≥] 0, T.IsStageSolutionNonauto f t₀ h (u t₀) (Y h)) →
        Filter.Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u t₀)) →
        HasLocalOrderAt (fun h ↦ T.stageOutNonauto f t₀ h (u t₀) (Y h)) u t₀ p := by exact Iff.rfl

/-- Any tableau of analytic order `p` induces local order `q` for every `q ≤ p` under the
`C^(max p 1)` regularity of `f`. -/
theorem HasOrder.hasLocalOrderAt_of_le.{u} {s : ℕ} {T : ButcherTableau s} {p q : ℕ}
    (hp : T.HasOrder.{u} p) (hqp : q ≤ p)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ} {Y : ℝ → Fin s → E}
    (hf : ContDiffAt ℝ (max p 1 : ℕ) (Function.uncurry f) (t₀, u t₀))
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t)
    (hY : ∀ᶠ h in 𝓝[≥] 0, T.IsStageSolutionNonauto f t₀ h (u t₀) (Y h))
    (hYt : Filter.Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u t₀))) :
    HasLocalOrderAt (fun h ↦ T.stageOutNonauto f t₀ h (u t₀) (Y h)) u t₀ q :=
  (hp hf hu hY hYt).mono hqp

/-- For an explicit tableau `T`, if `Function.uncurry f` is continuous at `(t₀, u₀)`, then the
recursive stage vector `T.explicitStagesNonauto f t₀ h u₀` converges to `fun _ ↦ u₀` as
`h → 0`. -/
theorem IsExplicit.tendsto_explicitStagesNonauto {s : ℕ} {T : ButcherTableau s}
    (hT : T.IsExplicit) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {t₀ : ℝ} {u₀ : E}
    (hf : ContinuousAt (Function.uncurry f) (t₀, u₀)) :
    Filter.Tendsto (fun h ↦ T.explicitStagesNonauto f t₀ h u₀) (𝓝 0) (𝓝 (fun _ ↦ u₀)) := by
  rw [tendsto_pi_nhds]; intro i
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k →
      Filter.Tendsto (fun h ↦ T.explicitStagesNonauto f t₀ h u₀ m) (𝓝 0) (𝓝 u₀) from
    hrec i.val i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    have heq : (fun h ↦ T.explicitStagesNonauto f t₀ h u₀ m) = fun h ↦
        u₀ + h • ∑ j : Fin s,
          T.matrix m j • f (t₀ + h * T.nodes j) (T.explicitStagesNonauto f t₀ h u₀ j) := by
      ext h; exact (isStageSolutionNonauto_iff_forall.mp
        (T.isStageSolutionNonauto_explicitStagesNonauto hT f t₀ h u₀) m).symm
    rw [heq]
    have hsum : Filter.Tendsto (fun h ↦ ∑ j : Fin s,
        T.matrix m j • f (t₀ + h * T.nodes j) (T.explicitStagesNonauto f t₀ h u₀ j)) (𝓝 0)
        (𝓝 (∑ j : Fin s, if j.val < m.val then T.matrix m j • f t₀ u₀ else 0)) := by
      refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      by_cases hj : j.val < m.val
      · simp only [hj, ↓reduceIte]
        have ht_t : Filter.Tendsto (fun h : ℝ ↦ t₀ + h * T.nodes j) (𝓝 0) (𝓝 t₀) := by
          simpa using tendsto_const_nhds.add
            ((continuousAt_id (x := (0 : ℝ))).tendsto.mul tendsto_const_nhds)
        exact tendsto_const_nhds.smul
          (hf.tendsto.comp (ht_t.prodMk_nhds (ih j.val (hm ▸ hj) j rfl)))
      · have hij : m ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
        simp only [hj, ↓reduceIte, (isExplicit_iff.mp hT) m j hij, zero_smul]
        exact tendsto_const_nhds
    simpa using tendsto_const_nhds.add ((continuousAt_id (x := (0 : ℝ))).tendsto.smul hsum)

/-- An explicit Butcher tableau of analytic order `p` produces explicit steps
`T.explicitStepNonauto` of local order `p`. -/
theorem HasOrder.explicitStepNonauto.{u} {s : ℕ} {T : ButcherTableau s} {p : ℕ}
    (hp : T.HasOrder.{u} p) (hT : T.IsExplicit)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ}
    (hf : ContDiffAt ℝ (max p 1 : ℕ) (Function.uncurry f) (t₀, u t₀))
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t) :
    HasLocalOrderAt (fun h ↦ T.explicitStepNonauto f t₀ h (u t₀)) u t₀ p := by
  have heq : (fun h ↦ T.explicitStepNonauto f t₀ h (u t₀)) =
      (fun h ↦ T.stageOutNonauto f t₀ h (u t₀) (T.explicitStagesNonauto f t₀ h (u t₀))) := by
    ext h; exact T.explicitStepNonauto_apply f t₀ h (u t₀)
  rw [heq]; exact hp hf hu (Filter.Eventually.of_forall fun h ↦
      T.isStageSolutionNonauto_explicitStagesNonauto hT f t₀ h (u t₀))
    ((hT.tendsto_explicitStagesNonauto hf.continuousAt).mono_left nhdsWithin_le_nhds)

/-! #### Taylor Remainder, Autonomization, and Stage-Bootstrapping Lemmas -/

private lemma taylor_poly_remainder_bound {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : G → H} {x₀ : G} (n : ℕ) (hF : ContDiffAt ℝ (n + 1 : ℕ) F x₀) :
    ∃ ρ > 0, ∃ C ≥ 0, ∀ v : G, ‖v‖ < ρ →
      ‖F (x₀ + v) - ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k F x₀ (fun _ ↦ v)‖ ≤ C * ‖v‖ ^ (n + 1) := by
  have hev : ∀ᶠ z in 𝓝 x₀, ContDiffAt ℝ (n + 1 : ℕ) F z := hF.eventually (by simp)
  have hcont : ContinuousAt (iteratedFDeriv ℝ (n + 1) F) x₀ :=
    hF.continuousAt_iteratedFDeriv (by exact_mod_cast le_rfl)
  have hbd : ∀ᶠ z in 𝓝 x₀,
      ‖iteratedFDeriv ℝ (n + 1) F z‖ ≤ ‖iteratedFDeriv ℝ (n + 1) F x₀‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hcont.tendsto 1 zero_lt_one] with z hz
    rw [dist_eq_norm] at hz
    linarith [norm_sub_norm_le (iteratedFDeriv ℝ (n + 1) F z) (iteratedFDeriv ℝ (n + 1) F x₀)]
  rcases Metric.eventually_nhds_iff_ball.mp (hev.and hbd) with ⟨ρ, hρ, hball⟩
  refine ⟨ρ, hρ, (‖iteratedFDeriv ℝ (n + 1) F x₀‖ + 1) / (n.factorial : ℝ), by positivity,
    fun v hv ↦ ?_⟩
  let g : ℝ → H := fun t ↦ F (x₀ + t • v)
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + t • v ∈ Metric.ball x₀ ρ := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using hv)
  have hg_cd : ContDiffOn ℝ (n + 1 : ℕ) g (Set.Icc 0 1) := fun t ht ↦
    ((hball _ (hmem t ht)).1.comp t
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))).contDiffWithinAt
  have hderiv : ∀ k ≤ n + 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin k g (Set.Icc 0 1) t = iteratedFDeriv ℝ k F (x₀ + t • v) (fun _ ↦ v) := by
    intro k; induction k with
    | zero => intro _ t _; simp [g, iteratedDerivWithin_zero]
    | succ k ih =>
      intro hk t ht
      rw [iteratedDerivWithin_succ, derivWithin_congr
        (fun s hs ↦ ih (Nat.le_of_succ_le hk) s hs) (ih (Nat.le_of_succ_le hk) t ht)]
      have hcd_k : ContDiffAt ℝ (k + 1) F (x₀ + t • v) :=
        (hball _ (hmem t ht)).1.of_le (by exact_mod_cast hk)
      have hdiff_s : DifferentiableAt ℝ
          (fun s ↦ iteratedFDeriv ℝ k F (x₀ + s • v) (fun _ ↦ v)) t :=
        ((hcd_k.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)).comp t
          (differentiableAt_const _ |>.add
            (differentiableAt_id.smul_const v))).continuousMultilinear_apply_const (fun _ ↦ v)
      rw [hdiff_s.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      exact hcd_k.deriv_fderiv_add_smul
  have htaylor : taylorWithinEval g n (Set.Icc 0 1) 0 1 =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k F x₀ (fun _ ↦ v) := by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hderiv k (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) 0
      (Set.left_mem_Icc.2 zero_le_one), zero_smul, add_zero, sub_zero, one_pow, mul_one]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (n + 1) g (Set.Icc 0 1) t‖ ≤
        (‖iteratedFDeriv ℝ (n + 1) F x₀‖ + 1) * ‖v‖ ^ (n + 1) := fun t ht ↦ by
    rw [hderiv (n + 1) le_rfl t ht]; refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_fin]
    exact mul_le_mul_of_nonneg_right (hball _ (hmem t ht)).2 (pow_nonneg (norm_nonneg _) _)
  have hrem := taylor_mean_remainder_bound hg_cd (Set.right_mem_Icc.2 zero_le_one) hbound
  have hg1 : g 1 = F (x₀ + v) := by simp [g]
  rw [hg1, htaylor] at hrem; refine hrem.trans_eq ?_; simp only [sub_zero, one_pow, mul_one]; ring

private lemma isBigO_taylor_curve {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {γ : ℝ → G} {t₀ : ℝ} (n : ℕ) (hγ : ContDiffAt ℝ (n + 1 : ℕ) γ t₀) :
    (fun h : ℝ ↦ γ (t₀ + h) -
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * h ^ k) • iteratedDeriv k γ t₀) =O[𝓝[≥] 0]
      fun h : ℝ ↦ h ^ (n + 1) := by
  obtain ⟨ρ, hρ, C, _, hbd⟩ := taylor_poly_remainder_bound n hγ
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hρ)] with h hh
  rw [mem_ball_zero_iff] at hh
  have hterm := hbd h hh
  have hsum : (∑ k ∈ Finset.range (n + 1),
      (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k γ t₀ (fun _ ↦ h)) =
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * h ^ k) • iteratedDeriv k γ t₀ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsm : (fun _ : Fin k ↦ h) = fun _ : Fin k ↦ h • (1 : ℝ) := by ext; simp
    rw [hsm, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin,
      ← iteratedDeriv_eq_iteratedFDeriv, smul_smul]
  rw [hsum] at hterm; simpa [norm_pow] using hterm

/-- Taylor polynomial remainder of order `n` for a `C^(n+1)` map `F : G → H` evaluated at
`x₀ + z h` with `z h = O(h)` as `h → 0⁺`. -/
theorem isBigO_taylorMap {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : G → H} {x₀ : G} (n : ℕ) (hF : ContDiffAt ℝ (n + 1 : ℕ) F x₀)
    {z : ℝ → G} (hz : z =O[𝓝[≥] 0] fun h : ℝ ↦ h) :
    (fun h : ℝ ↦ F (x₀ + z h) -
      ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k F x₀ (fun _ ↦ z h))
      =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ (n + 1) := by
  obtain ⟨ρ, hρ, C, hC, hbd⟩ := taylor_poly_remainder_bound n hF
  obtain ⟨Cz, hz_bd⟩ := Asymptotics.isBigO_iff.mp hz
  have hz0 : Filter.Tendsto z (𝓝[≥] 0) (𝓝 0) := by
    have h0 : Filter.Tendsto (fun h : ℝ ↦ Cz * ‖h‖) (𝓝 (0 : ℝ)) (𝓝 (Cz * ‖(0 : ℝ)‖)) :=
      (continuous_const.mul (continuous_norm (E := ℝ))).continuousAt.tendsto
    have hlim : Filter.Tendsto (fun h : ℝ ↦ Cz * ‖h‖) (𝓝[≥] 0) (𝓝 0) := by
      simpa using h0.mono_left nhdsWithin_le_nhds
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hz_bd hlim)
  have hmem : ∀ᶠ h in 𝓝[≥] 0, ‖z h‖ < ρ := by
    filter_upwards [hz0 (Metric.ball_mem_nhds (0 : G) hρ)] with h hh
    simpa [mem_ball_zero_iff] using hh
  refine Asymptotics.IsBigO.of_bound (C * |Cz| ^ (n + 1)) ?_
  filter_upwards [hmem, hz_bd] with h hh hzh
  have hpow : ‖z h‖ ^ (n + 1) ≤ (|Cz| * ‖h‖) ^ (n + 1) :=
    pow_le_pow_left₀ (norm_nonneg _)
      (hzh.trans (mul_le_mul_of_nonneg_right (le_abs_self Cz) (norm_nonneg _))) (n + 1)
  calc ‖F (x₀ + z h) - ∑ k ∈ Finset.range (n + 1),
          (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k F x₀ (fun _ ↦ z h)‖
      ≤ C * ‖z h‖ ^ (n + 1) := hbd (z h) hh
    _ ≤ C * (|Cz| * ‖h‖) ^ (n + 1) := mul_le_mul_of_nonneg_left hpow hC
    _ = C * |Cz| ^ (n + 1) * ‖h ^ (n + 1)‖ := by rw [mul_pow, norm_pow]; ring

private lemma isBigO_h_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {k : ℕ} (hf : f =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ k) :
    (fun h : ℝ ↦ h • f h) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ (k + 1) := by
  simpa [pow_succ'] using (Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝[≥] 0)).smul hf

private lemma isBigO_clm_sub {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : G →L[ℝ] H)
    {f₁ f₂ : ℝ → G} {k : ℕ} (h : (fun h : ℝ ↦ f₁ h - f₂ h) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ k) :
    (fun h : ℝ ↦ L (f₁ h) - L (f₂ h)) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ k := by
  simpa only [← map_sub] using (L.isBigO_comp (fun h ↦ f₁ h - f₂ h) (𝓝[≥] 0)).trans h

private lemma isBigO_const_smul_pow {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : G) (c : ℝ) (k : ℕ) :
    (fun h : ℝ ↦ (c * h ^ k) • v) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ k := by
  refine Asymptotics.IsBigO.of_bound (|c| * ‖v‖) (Filter.Eventually.of_forall fun h ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul]; exact le_of_eq (by rw [Real.norm_eq_abs]; ring)

/-- Telescoping diagonal stability bound for continuous `(n + 1)`-linear maps: if `x, y = O(h)`
and `y h - x h = O(h^k)`, then `M (fun _ ↦ y h) - M (fun _ ↦ x h) = O(h^(k + n))`. -/
theorem isBigO_multilinearDiagSub {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {n k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) ↦ G) H)
    {x y : ℝ → G} (hx : x =O[𝓝[≥] 0] fun h : ℝ ↦ h) (hy : y =O[𝓝[≥] 0] fun h : ℝ ↦ h)
    (hxy : (fun h ↦ y h - x h) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ k) :
    (fun h ↦ M (fun _ ↦ y h) - M (fun _ ↦ x h)) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ (k + n) := by
  obtain ⟨Cx, hCx⟩ := Asymptotics.isBigO_iff.mp hx
  obtain ⟨Cy, hCy⟩ := Asymptotics.isBigO_iff.mp hy
  obtain ⟨Cd, hCd⟩ := Asymptotics.isBigO_iff.mp hxy
  let K : ℝ := max |Cx| |Cy|
  refine Asymptotics.IsBigO.of_bound ((n + 1 : ℕ) * ‖M‖ * |Cd| * K ^ n) ?_
  filter_upwards [hCx, hCy, hCd] with h hx' hy' hd'
  let v : ℕ → Fin (n + 1) → G := fun r j ↦ if j.val < r then x h else y h
  have hv0 : v 0 = fun _ ↦ y h := by ext j; simp [v]
  have hvn : v (n + 1) = fun _ ↦ x h := by ext j; simp [v, j.isLt]
  have hteles : M (fun _ ↦ y h) - M (fun _ ↦ x h) =
      ∑ r ∈ Finset.range (n + 1), (M (v r) - M (v (r + 1))) := by
    rw [← hv0, ← hvn, Finset.sum_range_sub']
  have hterm : ∀ r ∈ Finset.range (n + 1),
      ‖M (v r) - M (v (r + 1))‖ ≤ ‖M‖ * |Cd| * K ^ n * ‖h ^ (k + n)‖ := by
    intro r hr
    let rFin : Fin (n + 1) := ⟨r, Finset.mem_range.mp hr⟩
    have hv_eq : v (r + 1) = Function.update (v r) rFin (x h) := by
      ext j; by_cases hj : j = rFin
      · subst hj; simp [v, rFin]
      · have hjne : j.val ≠ r := fun h0 ↦ hj (Fin.ext h0)
        have hiff : j.val < r + 1 ↔ j.val < r := by omega
        simp [v, Function.update_of_ne hj, hiff]
    have hvr_eq : v r = Function.update (v r) rFin (y h) :=
      (Function.update_eq_self_iff.mpr (by simp [v, rFin])).symm
    have hsub : M (v r) - M (v (r + 1)) = M (Function.update (v r) rFin (y h - x h)) := by
      conv_lhs => rw [hvr_eq, hv_eq, ← M.map_update_sub]
    rw [hsub]; refine (M.le_opNorm _).trans ?_
    have hprod_le : (∏ j : Fin (n + 1), ‖Function.update (v r) rFin (y h - x h) j‖) ≤
        ∏ j : Fin (n + 1), (if j = rFin then |Cd| * ‖h ^ k‖ else K * ‖h‖) := by
      gcongr with j _; by_cases hj : j = rFin
      · subst hj
        simpa using hd'.trans (mul_le_mul_of_nonneg_right (le_abs_self Cd) (norm_nonneg _))
      · simp only [Function.update_of_ne hj, hj, ↓reduceIte, v]; split_ifs
        · exact hx'.trans (mul_le_mul_of_nonneg_right ((le_abs_self Cx).trans (le_max_left _ _))
            (norm_nonneg _))
        · exact hy'.trans (mul_le_mul_of_nonneg_right ((le_abs_self Cy).trans (le_max_right _ _))
            (norm_nonneg _))
    have hprod_eq : (∏ j : Fin (n + 1), (if j = rFin then |Cd| * ‖h ^ k‖ else K * ‖h‖)) =
        (|Cd| * ‖h ^ k‖) * (K * ‖h‖) ^ n := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ rFin)]; simp only [↓reduceIte]
      congr 1
      have herase : (∏ j ∈ Finset.univ.erase rFin,
          if j = rFin then |Cd| * ‖h ^ k‖ else K * ‖h‖) =
          ∏ _ ∈ Finset.univ.erase rFin, K * ‖h‖ :=
        Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ rFin),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    refine (mul_le_mul_of_nonneg_left (hprod_le.trans_eq hprod_eq) (norm_nonneg M)).trans_eq ?_
    rw [mul_pow, pow_add, norm_mul, norm_pow, norm_pow]; ring
  rw [hteles]; refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Autonomous augmented vector field `F(t, v) = (1, f t v)` on `ℝ × E`. -/
def autonomizedField {E : Type*} (f : ℝ → E → E) : ℝ × E → ℝ × E :=
  fun q ↦ (1, Function.uncurry f q)

/-- Evaluation formula for `autonomizedField`. -/
@[simp, grind =] lemma autonomizedField_apply {E : Type*} (f : ℝ → E → E) (q : ℝ × E) :
    autonomizedField f q = (1, f q.1 q.2) := by rfl

/-- Stage-increment vector `(c_i h, Y_i(h) - u₀)` in the autonomized space `ℝ × E`. -/
def stageShift {s : ℕ} {E : Type*} [Sub E] (T : ButcherTableau s) (u₀ : E)
    (Y : ℝ → Fin s → E) (i : Fin s) (h : ℝ) : ℝ × E :=
  (h * T.nodes i, Y h i - u₀)

/-- Evaluation formula for `stageShift`. -/
@[simp, grind =] lemma stageShift_apply {s : ℕ} {E : Type*} [Sub E] (T : ButcherTableau s)
    (u₀ : E) (Y : ℝ → Fin s → E) (i : Fin s) (h : ℝ) :
    stageShift T u₀ Y i h = (h * T.nodes i, Y h i - u₀) := by rfl

/-- Regularity transfer from `Function.uncurry f` to `autonomizedField f`. -/
theorem contDiffAt_autonomizedField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {x₀ : ℝ × E} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n (Function.uncurry f) x₀) : ContDiffAt ℝ n (autonomizedField f) x₀ :=
  contDiffAt_const.prodMk hf

private lemma sum_weights_smul_scalar {s : ℕ} {G : Type*} [AddCommGroup G] [Module ℝ G]
    (T : ButcherTableau s) (sPow : ℝ) (α : Fin s → ℝ) (v : G) :
    ∑ i : Fin s, T.weights i • (sPow • (α i • v)) =
      (sPow * ∑ i : Fin s, T.weights i * α i) • v := by
  simp only [smul_smul, Finset.mul_sum, ← Finset.sum_smul]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Lifting a non-autonomous ODE solution `u'(t) = f(t, u(t))` to `(t, u(t))' = F(t, u(t))`. -/
theorem autonomizedCurve_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ}
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t) :
    ∀ᶠ t in 𝓝 t₀, HasDerivAt (fun s ↦ (s, u s)) (autonomizedField f (t, u t)) t :=
  hu.mono fun t ht ↦ (hasDerivAt_id t).prodMk ht

/-- First and second iterated derivatives of an autonomous ODE solution `γ'(t) = F(γ(t))`. -/
theorem odeSolution_iteratedDeriv_one_two {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : G → G} {γ : ℝ → G} {t₀ : ℝ} (hF : ContDiffAt ℝ 1 F (γ t₀))
    (hode : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (F (γ t)) t) :
    iteratedDeriv 1 γ t₀ = F (γ t₀) ∧ iteratedDeriv 2 γ t₀ = fderiv ℝ F (γ t₀) (F (γ t₀)) := by
  have h1_ev : ∀ᶠ t in 𝓝 t₀, iteratedDeriv 1 γ t = F (γ t) :=
    hode.mono fun t ht ↦ by rw [iteratedDeriv_one]; exact ht.deriv
  have h2 : HasDerivAt (iteratedDeriv 1 γ) (fderiv ℝ F (γ t₀) (F (γ t₀))) t₀ :=
    ((hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t₀
      hode.self_of_nhds).congr_of_eventuallyEq h1_ev
  exact ⟨h1_ev.self_of_nhds, by rw [iteratedDeriv_succ, h2.deriv]⟩

/-- Every convergent stage solution has `O(h)` autonomized stage increments `stageShift`. -/
theorem stageShift_isBigO_one {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ButcherTableau s) {f : ℝ → E → E} {t₀ : ℝ} {u₀ : E} {Y : ℝ → Fin s → E}
    (hf : ContinuousAt (Function.uncurry f) (t₀, u₀))
    (hY : ∀ᶠ h in 𝓝[≥] 0, T.IsStageSolutionNonauto f t₀ h u₀ (Y h))
    (hYt : Filter.Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u₀))) (i : Fin s) :
    stageShift T u₀ Y i =O[𝓝[≥] 0] fun h : ℝ ↦ h := by
  have hfbd : ∀ᶠ h in 𝓝[≥] 0,
      ∀ j : Fin s, ‖f (t₀ + h * T.nodes j) (Y h j)‖ ≤ ‖f t₀ u₀‖ + 1 := by
    refine Filter.eventually_all.mpr fun j ↦ ?_
    have ht : Filter.Tendsto (fun h : ℝ ↦ t₀ + h * T.nodes j) (𝓝[≥] 0) (𝓝 t₀) := by
      simpa using (tendsto_const_nhds.add
        ((continuousAt_id (x := (0 : ℝ))).tendsto.mul tendsto_const_nhds)).mono_left
        nhdsWithin_le_nhds
    have hYj := hf.tendsto.comp (ht.prodMk_nhds ((tendsto_pi_nhds.mp hYt) j))
    filter_upwards [Metric.tendsto_nhds.mp hYj 1 zero_lt_one] with h hh
    rw [dist_eq_norm] at hh
    have hh' : ‖f (t₀ + h * T.nodes j) (Y h j) - f t₀ u₀‖ < 1 := hh
    linarith [norm_sub_norm_le (f (t₀ + h * T.nodes j) (Y h j)) (f t₀ u₀)]
  let C : ℝ := max |T.nodes i| ((∑ j : Fin s, |T.matrix i j|) * (‖f t₀ u₀‖ + 1))
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hY, hfbd] with h hYh hbd
  have hYi : Y h i - u₀ = h • ∑ j : Fin s, T.matrix i j • f (t₀ + h * T.nodes j) (Y h j) := by
    rw [(isStageSolutionNonauto_iff_forall.mp hYh i).symm, add_sub_cancel_left]
  dsimp [stageShift]
  refine max_le ?_ ?_
  · rw [abs_mul, mul_comm |h|]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg h)
  · rw [hYi, norm_smul, Real.norm_eq_abs, mul_comm |h|]
    refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (abs_nonneg h)
    calc ∑ j : Fin s, ‖T.matrix i j • f (t₀ + h * T.nodes j) (Y h j)‖
        = ∑ j : Fin s, |T.matrix i j| * ‖f (t₀ + h * T.nodes j) (Y h j)‖ := by simp [norm_smul]
      _ ≤ ∑ j : Fin s, |T.matrix i j| * (‖f t₀ u₀‖ + 1) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbd j) (abs_nonneg _)
      _ ≤ C := by rw [← Finset.sum_mul]; exact le_max_right _ _

/-- Stage-increment bootstrapping under node consistency: an `O(h^k)` approximation `K_approx j`
to `autonomizedField f ((t₀, u₀) + stageShift T u₀ Y j h)` yields an `O(h^(k+1))` approximation
to `stageShift T u₀ Y i h`. -/
theorem stageShift_bootstrap {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ButcherTableau s} (hc : T.IsNodeConsistent) {f : ℝ → E → E} {t₀ : ℝ} {u₀ : E}
    {Y : ℝ → Fin s → E} (hY : ∀ᶠ h in 𝓝[≥] 0, T.IsStageSolutionNonauto f t₀ h u₀ (Y h))
    {K_approx : Fin s → ℝ → ℝ × E} {k : ℕ}
    (hK : ∀ j : Fin s,
      (fun h ↦ autonomizedField f ((t₀, u₀) + stageShift T u₀ Y j h) - K_approx j h)
        =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ k) (i : Fin s) :
    (fun h ↦ stageShift T u₀ Y i h - h • ∑ j : Fin s, T.matrix i j • K_approx j h)
      =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ (k + 1) := by
  have hsum : (fun h ↦ ∑ j : Fin s, T.matrix i j •
      (autonomizedField f ((t₀, u₀) + stageShift T u₀ Y j h) - K_approx j h)) =O[𝓝[≥] 0]
      fun h : ℝ ↦ h ^ k :=
    (Asymptotics.IsBigO.sum (s := Finset.univ) fun j _ ↦
      (hK j).const_smul_left (T.matrix i j)).congr'
      (Filter.Eventually.of_forall fun h ↦ by simp) Filter.EventuallyEq.rfl
  refine (isBigO_h_smul hsum).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hY] with h hYh
  have heq : stageShift T u₀ Y i h =
      h • ∑ j : Fin s, T.matrix i j • autonomizedField f ((t₀, u₀) + stageShift T u₀ Y j h) := by
    have hYi : Y h i - u₀ =
        h • ∑ j : Fin s, T.matrix i j • f (t₀ + h * T.nodes j) (Y h j) := by
      rw [(isStageSolutionNonauto_iff_forall.mp hYh i).symm, add_sub_cancel_left]
    ext
    · simp [stageShift_apply, autonomizedField_apply, isNodeConsistent_iff.mp hc i,
        Finset.mul_sum, Prod.fst_sum]
    · simp [stageShift_apply, autonomizedField_apply, hYi, Prod.snd_sum]
  rw [heq, ← smul_sub, ← Finset.sum_sub_distrib]; simp_rw [smul_sub]

/-- Matching an `O(h^p)` stage-vector approximation `K_approx` weighted by `T.weights` against the
degree-`p` Taylor polynomial of `t ↦ (t, u t)` yields `HasLocalOrderAt ... u t₀ p`. -/
theorem stageOutNonauto_hasLocalOrderAt_of_stageApprox {s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ButcherTableau s} (h1 : T.IsOrderOne)
    {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ} {Y : ℝ → Fin s → E} (p : ℕ)
    (hγ : ContDiffAt ℝ (p + 1 : ℕ) (fun t ↦ (t, u t)) t₀) {K_approx : Fin s → ℝ → ℝ × E}
    (hK : ∀ i : Fin s,
      (fun h ↦ autonomizedField f ((t₀, u t₀) + stageShift T (u t₀) Y i h) - K_approx i h)
        =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ p)
    (hpoly : ∀ h : ℝ,
      (t₀, u t₀) + h • ∑ i : Fin s, T.weights i • K_approx i h =
        ∑ k ∈ Finset.range (p + 1),
          ((k.factorial : ℝ)⁻¹ * h ^ k) • iteratedDeriv k (fun t ↦ (t, u t)) t₀) :
    HasLocalOrderAt (fun h ↦ T.stageOutNonauto f t₀ h (u t₀) (Y h)) u t₀ p := by
  rw [hasLocalOrderAt_iff]
  have hsum : (fun h ↦ ∑ i : Fin s, T.weights i •
      (autonomizedField f ((t₀, u t₀) + stageShift T (u t₀) Y i h) - K_approx i h))
      =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ p :=
    (Asymptotics.IsBigO.sum (s := Finset.univ) fun i _ ↦
      (hK i).const_smul_left (T.weights i)).congr'
      (Filter.Eventually.of_forall fun h ↦ by simp) Filter.EventuallyEq.rfl
  have hnum : (fun h : ℝ ↦
      (t₀ + h, T.stageOutNonauto f t₀ h (u t₀) (Y h)) -
        ((t₀, u t₀) + h • ∑ i : Fin s, T.weights i • K_approx i h)) =O[𝓝[≥] 0]
      fun h : ℝ ↦ h ^ (p + 1) := by
    refine (isBigO_h_smul hsum).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with h
    have hout : (t₀ + h, T.stageOutNonauto f t₀ h (u t₀) (Y h)) =
        (t₀, u t₀) + h • ∑ i : Fin s, T.weights i •
          autonomizedField f ((t₀, u t₀) + stageShift T (u t₀) Y i h) := by
      ext
      · simp [autonomizedField_apply, Prod.fst_sum, isOrderOne_iff.mp h1]
      · simp [stageOutNonauto_apply, autonomizedField_apply, stageShift_apply, Prod.snd_sum]
    rw [hout, add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]; simp_rw [smul_sub]
  have hpair : (fun h : ℝ ↦
      (t₀ + h, T.stageOutNonauto f t₀ h (u t₀) (Y h)) - (t₀ + h, u (t₀ + h))) =O[𝓝[≥] 0]
      fun h : ℝ ↦ h ^ (p + 1) := by
    refine (hnum.sub (isBigO_taylor_curve p hγ)).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with h; rw [hpoly h]; abel
  refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound 1 ?_) hpair
  filter_upwards with h; simp

private lemma stageApprox_order_one {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ButcherTableau s) {f : ℝ → E → E} {t₀ : ℝ} {u₀ : E} {Y : ℝ → Fin s → E}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (t₀, u₀))
    (hY : ∀ᶠ h in 𝓝[≥] 0, T.IsStageSolutionNonauto f t₀ h u₀ (Y h))
    (hYt : Filter.Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u₀))) (i : Fin s) :
    (fun h ↦ autonomizedField f ((t₀, u₀) + stageShift T u₀ Y i h) - autonomizedField f (t₀, u₀))
      =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ 1 := by
  have htm := isBigO_taylorMap 0 (contDiffAt_autonomizedField hf)
    (stageShift_isBigO_one T hf.continuousAt hY hYt i)
  simp only [zero_add, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    iteratedFDeriv_zero_apply] at htm
  exact htm

/-- Second-order stage-increment and stage-vector asymptotic expansion under node consistency. -/
theorem stageApprox_order_two {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ButcherTableau s} (hc : T.IsNodeConsistent) {f : ℝ → E → E} {t₀ : ℝ} {u₀ : E}
    {Y : ℝ → Fin s → E} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t₀, u₀))
    (hY : ∀ᶠ h in 𝓝[≥] 0, T.IsStageSolutionNonauto f t₀ h u₀ (Y h))
    (hYt : Filter.Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u₀))) (i : Fin s) :
    let x₀ : ℝ × E := (t₀, u₀)
    let v₀ := autonomizedField f x₀
    let v₁ := fderiv ℝ (autonomizedField f) x₀ v₀
    ((fun h ↦ stageShift T u₀ Y i h - (T.nodes i * h) • v₀) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ 2) ∧
      ((fun h ↦ autonomizedField f (x₀ + stageShift T u₀ Y i h) -
        (v₀ + h • (T.nodes i • v₁))) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ 2) := by
  intro x₀ v₀ v₁
  have hF : ContDiffAt ℝ 2 (autonomizedField f) x₀ := contDiffAt_autonomizedField hf
  have hK1 := stageApprox_order_one T (hf.of_le (by norm_num)) hY hYt
  have hz_err : ∀ j : Fin s,
      (fun h ↦ stageShift T u₀ Y j h - (T.nodes j * h) • v₀) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ 2 := by
    intro j; refine (stageShift_bootstrap hc hY hK1 j).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with h
    rw [← Finset.sum_smul, ← isNodeConsistent_iff.mp hc j, smul_smul, mul_comm h]
  refine ⟨hz_err i, ?_⟩
  have htay : (fun h ↦ autonomizedField f (x₀ + stageShift T u₀ Y i h) -
      (v₀ + fderiv ℝ (autonomizedField f) x₀ (stageShift T u₀ Y i h))) =O[𝓝[≥] 0]
      fun h : ℝ ↦ h ^ 2 := by
    have htm := isBigO_taylorMap 1 hF (stageShift_isBigO_one T hf.continuousAt hY hYt i)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htm
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, one_add_one_eq_two] at htm
    exact htm
  have hlin : (fun h ↦ fderiv ℝ (autonomizedField f) x₀ (stageShift T u₀ Y i h) -
      h • (T.nodes i • v₁)) =O[𝓝[≥] 0] fun h : ℝ ↦ h ^ 2 := by
    simpa [v₁, map_smul, smul_smul, mul_comm] using
      isBigO_clm_sub (fderiv ℝ (autonomizedField f) x₀) (hz_err i)
  refine (htay.add hlin).congr' ?_ Filter.EventuallyEq.rfl; filter_upwards with h; abel

/-! #### Sufficient Conditions for Analytic Order 1 and Order 2 -/

/-- Classical order-1 Butcher condition (`IsOrderOne`) implies analytic local order 1
(without requiring node consistency). -/
theorem IsOrderOne.hasLocalOrderAt_one {s : ℕ} {T : ButcherTableau s} (h1 : T.IsOrderOne)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ} {Y : ℝ → Fin s → E}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (t₀, u t₀))
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t)
    (hY : ∀ᶠ h in 𝓝[≥] 0, T.IsStageSolutionNonauto f t₀ h (u t₀) (Y h))
    (hYt : Filter.Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u t₀))) :
    HasLocalOrderAt (fun h ↦ T.stageOutNonauto f t₀ h (u t₀) (Y h)) u t₀ 1 := by
  have hu_cd := contDiffAt_solution_of_hasDerivAt 1 hf hu
  have hγ_cd : ContDiffAt ℝ (1 + 1 : ℕ) (fun t ↦ (t, u t)) t₀ := contDiffAt_id.prodMk hu_cd
  have hder := odeSolution_iteratedDeriv_one_two (contDiffAt_autonomizedField hf)
    (autonomizedCurve_hasDerivAt hu)
  refine stageOutNonauto_hasLocalOrderAt_of_stageApprox h1 1 hγ_cd
    (stageApprox_order_one T hf hY hYt) fun h ↦ ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one, iteratedDeriv_zero, hder.1]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_mul, one_smul,
    Nat.factorial_one, pow_one, ← Finset.sum_smul, isOrderOne_iff.mp h1]

/-- Classical order-2 Butcher conditions (`IsOrderTwo`) together with node consistency imply
analytic local order 2. -/
theorem IsOrderTwo.hasLocalOrderAt_two {s : ℕ} {T : ButcherTableau s}
    (h2 : T.IsOrderTwo) (hc : T.IsNodeConsistent)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ} {Y : ℝ → Fin s → E}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t₀, u t₀))
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t)
    (hY : ∀ᶠ h in 𝓝[≥] 0, T.IsStageSolutionNonauto f t₀ h (u t₀) (Y h))
    (hYt : Filter.Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u t₀))) :
    HasLocalOrderAt (fun h ↦ T.stageOutNonauto f t₀ h (u t₀) (Y h)) u t₀ 2 := by
  have hu_cd := contDiffAt_solution_of_hasDerivAt 2 hf hu
  have hγ_cd : ContDiffAt ℝ (2 + 1 : ℕ) (fun t ↦ (t, u t)) t₀ := contDiffAt_id.prodMk hu_cd
  have hder := odeSolution_iteratedDeriv_one_two
    (contDiffAt_autonomizedField (hf.of_le (by norm_num))) (autonomizedCurve_hasDerivAt hu)
  refine stageOutNonauto_hasLocalOrderAt_of_stageApprox h2.isOrderOne 2 hγ_cd
    (fun i ↦ (stageApprox_order_two hc hf hY hYt i).2) fun h ↦ ?_
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    iteratedDeriv_zero, hder.1, hder.2]
  simp only [smul_add, Finset.sum_add_distrib, sum_weights_smul_scalar]
  rw [← Finset.sum_smul, isOrderOne_iff.mp h2.isOrderOne, (isOrderTwo_iff.mp h2).2]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, inv_one, pow_zero, pow_one, mul_one, one_mul, one_smul]
  rw [show (2 : ℝ)⁻¹ * h ^ 2 = (1 / 2 : ℝ) * h ^ 2 by norm_num]
  module

/-- Classical order-1 Butcher condition (`IsOrderOne`) implies analytic order 1 (`HasOrder 1`). -/
theorem IsOrderOne.hasOrder_one.{u} {s : ℕ} {T : ButcherTableau s} (h1 : T.IsOrderOne) :
    T.HasOrder.{u} 1 := fun hf hu hY hYt ↦ h1.hasLocalOrderAt_one hf hu hY hYt

/-- Classical order-2 Butcher conditions (`IsOrderTwo`) together with node consistency imply
analytic order 2 (`HasOrder 2`). -/
theorem IsOrderTwo.hasOrder_two.{u} {s : ℕ} {T : ButcherTableau s} (h2 : T.IsOrderTwo)
    (hc : T.IsNodeConsistent) : T.HasOrder.{u} 2 :=
  fun hf hu hY hYt ↦ h2.hasLocalOrderAt_two hc hf hu hY hYt

end AnalyticOrder

section OrderOneTwoWitnesses

/-- Forward Euler has analytic order 1 (`HasOrder 1`). -/
theorem forwardEulerTableau_hasOrder_one.{u} : forwardEulerTableau.HasOrder.{u} 1 :=
  forwardEulerTableau_isOrderOne.hasOrder_one

/-- The 2-stage explicit Heun tableau has analytic order 2 (`HasOrder 2`). -/
theorem heunTableau_hasOrder_two.{u} : heunTableau.HasOrder.{u} 2 :=
  heunTableau_isOrderTwo.hasOrder_two heunTableau_isNodeConsistent

end OrderOneTwoWitnesses

end ButcherTableau
