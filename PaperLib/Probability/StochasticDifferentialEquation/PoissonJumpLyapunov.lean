module

public import PaperLib.Probability.StochasticDifferentialEquation.PoissonJumpMoments
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Infinitesimal Generators and Pathwise Itô--Poisson Chain Rule

This module develops infinitesimal generators, the pathwise Itô--Poisson integral chain rule,
and generator integrability and right-continuity for multi-channel and single-channel Poisson
jump-driven stochastic differential equations on real Banach spaces:

1. **Infinitesimal generator** (`ProbabilityTheory.multiPoissonJumpGenerator`,
   `ProbabilityTheory.poissonJumpGenerator`): for $V \in C^1(E, \mathbb{R})$,
   $(\mathcal{L}V)(t, x) = \mathrm{D}V(x)[f(t, x)] +
   \sum_{k \in \kappa} r_k (V(x + g_k(t, x)) - V(x))$.
2. **Pathwise Itô--Poisson differentiation rule**
   (`ProbabilityTheory.ito_poisson_pathwise_integral`): along any simple disjoint counting sample
   path, $V(X_t) - V(x_0)$ decomposes into the continuous integral of
   $\mathrm{D}V(X_u)[f(u, X_u)]$ plus the discrete sum of jump increments
   $V(X_{\tau_{j+1}-} + g_k(\tau_{j+1}, X_{\tau_{j+1}-})) - V(X_{\tau_{j+1}-})$.
3. **Generator bounds, integrability, and right-continuity**
   (`ProbabilityTheory.integrable_lyapunov_at_time`,
   `ProbabilityTheory.abs_multiPoissonJumpGenerator_le`,
   `ProbabilityTheory.integrable_generator_at_time`,
   `ProbabilityTheory.generator_uniform_ae_dom_on_Icc`,
   `ProbabilityTheory.continuousWithinAt_expectation_generator_right`):
   under global Lipschitz and linear-growth conditions on $f, g$ and quadratic growth of
   $(V, \mathrm{D}V)$, $V(X_t)$ and $(\mathcal{L}V)(t, X_t)$ are integrable, uniformly dominated on
   compact intervals by a single $L^1(P)$ envelope, and
   $u \mapsto \mathbb{E}[(\mathcal{L}V)(u, X_u)]$ is right-continuous on $[t_0, \infty)$.

## Main declarations

* `ProbabilityTheory.multiPoissonJumpGenerator`,
  `ProbabilityTheory.multiPoissonJumpGenerator_def`,
  `ProbabilityTheory.multiPoissonJumpGenerator_apply`,
  `ProbabilityTheory.poissonJumpGenerator`, `ProbabilityTheory.poissonJumpGenerator_def`,
  `ProbabilityTheory.poissonJumpGenerator_apply`.
* `ProbabilityTheory.ito_poisson_pathwise_integral`.
* `ProbabilityTheory.integrable_lyapunov_at_time`,
  `ProbabilityTheory.abs_multiPoissonJumpGenerator_le`,
  `ProbabilityTheory.integrable_generator_at_time`,
  `ProbabilityTheory.generator_uniform_ae_dom_on_Icc`,
  `ProbabilityTheory.continuousWithinAt_expectation_generator_right`.

## References

* Marc Weber, John Paul Strachan, Christian Ebenbauer, *A Poisson Jump-driven SDE Approach to
  Distributed Gradient Descent with Sparse Communication*, arXiv:2511.06379 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset Function Metric
open scoped ENNReal Nat NNReal Topology Interval

namespace ProbabilityTheory

/-! ### Infinitesimal generator and Dynkin expectation evolution -/

section GeneratorAndDynkin

/-- Multi-channel infinitesimal generator
$(\mathcal{L}V)(t, x) = \mathrm{D}V(x)[f(t, x)] + \sum_{k \in \kappa} r_k (V(x + g_k(t, x)) -
V(x))$ of a Poisson jump-driven SDE. -/
def multiPoissonJumpGenerator {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite κ]
    (f : ℝ → E → E) (g : κ → ℝ → E → E) (r : κ → ℝ≥0) (V : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  by
    classical
    let _ : Fintype κ := Fintype.ofFinite κ
    exact fderiv ℝ V x (f t x) + ∑ k : κ, (r k : ℝ) * (V (x + g k t x) - V x)

/-- Definitional expansion of `ProbabilityTheory.multiPoissonJumpGenerator`. -/
theorem multiPoissonJumpGenerator_def {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype κ] (f : ℝ → E → E) (g : κ → ℝ → E → E) (r : κ → ℝ≥0) (V : E → ℝ) (t : ℝ)
    (x : E) :
    multiPoissonJumpGenerator f g r V t x =
      fderiv ℝ V x (f t x) + ∑ k : κ, (r k : ℝ) * (V (x + g k t x) - V x) := by
  unfold multiPoissonJumpGenerator
  have hfin : Fintype.ofFinite κ = ‹Fintype κ› := Subsingleton.elim _ _
  rw [hfin]

/-- Pointwise evaluation of `ProbabilityTheory.multiPoissonJumpGenerator`. -/
@[simp]
theorem multiPoissonJumpGenerator_apply {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype κ] (f : ℝ → E → E) (g : κ → ℝ → E → E) (r : κ → ℝ≥0) (V : E → ℝ) (t : ℝ)
    (x : E) :
    multiPoissonJumpGenerator f g r V t x =
      fderiv ℝ V x (f t x) + ∑ k : κ, (r k : ℝ) * (V (x + g k t x) - V x) :=
  multiPoissonJumpGenerator_def f g r V t x

/-- Single-channel autonomous infinitesimal generator
$(\mathcal{L}V)(x) = \mathrm{D}V(x)[f(x)] + r (V(x + g(x)) - V(x))$. -/
def poissonJumpGenerator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → E) (r : ℝ≥0) (V : E → ℝ) (x : E) : ℝ :=
  multiPoissonJumpGenerator (fun _ y ↦ f y) (fun (_ : Unit) _ y ↦ g y) (fun _ : Unit ↦ r) V 0 x

/-- Definitional expansion of `ProbabilityTheory.poissonJumpGenerator`. -/
theorem poissonJumpGenerator_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → E) (r : ℝ≥0) (V : E → ℝ) (x : E) :
    poissonJumpGenerator f g r V x =
      fderiv ℝ V x (f x) + (r : ℝ) * (V (x + g x) - V x) := by
  unfold poissonJumpGenerator
  rw [multiPoissonJumpGenerator_def]
  simp

/-- Pointwise evaluation of `ProbabilityTheory.poissonJumpGenerator`. -/
@[simp]
theorem poissonJumpGenerator_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → E) (r : ℝ≥0) (V : E → ℝ) (x : E) :
    poissonJumpGenerator f g r V x =
      fderiv ℝ V x (f x) + (r : ℝ) * (V (x + g x) - V x) :=
  poissonJumpGenerator_def f g r V x

private lemma multiPoissonJumpSDEFlow_sum_sub_self_eq_jumpSum {Ω E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype κ]
    {f : ℝ → E → E} (hfc : ∀ x, Continuous fun s ↦ f s x)
    {Lf : ℝ≥0} (hf_lip : ∀ s, LipschitzWith Lf (f s))
    (g : κ → ℝ → E → E) (N : κ → ℝ≥0 → Ω → ℕ)
    {ω : Ω} (hpath : IsSimpleDisjointCounting (fun k s ↦ N k s ω))
    {t₀ t : ℝ≥0} (ht₀t : t₀ ≤ t) (x₀ : E) (V : E → ℝ)
    (hV : ContDiff ℝ 1 V) :
    let X := multiPoissonJumpSDEFlow f g N t₀ x₀
    let M := fun s ↦ ∑ k : κ, N k s ω
    let m := M t - M t₀
    IntervalIntegrable (fun u : ℝ ↦ fderiv ℝ V (X (Real.toNNReal u) ω)
        (f u (X (Real.toNNReal u) ω))) volume (t₀ : ℝ) (t : ℝ) ∧
      V (X t ω) - V x₀ =
        (∫ u in (t₀ : ℝ)..(t : ℝ), fderiv ℝ V (X (Real.toNNReal u) ω)
          (f u (X (Real.toNNReal u) ω))) +
        ∑ j ∈ Finset.range m,
          let τ₁ := jumpTimeSeq M t₀ t j
          let τ₂ := jumpTimeSeq M t₀ t (j + 1)
          let xM := ODE.nonautonomousSolution f hfc hf_lip (τ₁ : ℝ) (X τ₁ ω) (τ₂ : ℝ)
          @dite ℝ (∃ k : κ, ∀ s < τ₂, N k s ω < N k τ₂ ω) (Classical.propDecidable _)
            (fun h ↦ V (xM + g h.choose (τ₂ : ℝ) xM) - V xM)
            (fun _ ↦ 0) := by
  classical
  dsimp only
  let X := multiPoissonJumpSDEFlow f g N t₀ x₀
  let M := fun s ↦ ∑ k : κ, N k s ω
  let m := M t - M t₀
  have hpath' := hpath
  rw [isSimpleDisjointCounting_iff] at hpath'
  have hτ_mono : ∀ j, jumpTimeSeq M t₀ t j ≤ jumpTimeSeq M t₀ t (j + 1) :=
    fun j ↦ monotone_jumpTimeSeq M t₀ t (Nat.le_succ j)
  have hτ_le_t : ∀ j, jumpTimeSeq M t₀ t j ≤ t := fun j ↦ (jumpTimeSeq_mem_Icc M ht₀t j).2
  have hτ_ge_t₀ : ∀ j, t₀ ≤ jumpTimeSeq M t₀ t j := fun j ↦ (jumpTimeSeq_mem_Icc M ht₀t j).1
  have hV_diff : Differentiable ℝ V := hV.differentiable (by decide)
  have hfderiv_cont : Continuous (fderiv ℝ V) := hV.continuous_fderiv (by decide)
  let Φ : ℝ → ℝ := fun u ↦ fderiv ℝ V (X (Real.toNNReal u) ω) (f u (X (Real.toNNReal u) ω))
  have hseg_ode : ∀ a b : ℝ≥0, a ≤ b →
      (∀ u, a ≤ u → u < b →
        X u ω = ODE.nonautonomousSolution f hfc hf_lip (a : ℝ) (X a ω) (u : ℝ)) →
      IntervalIntegrable Φ volume (a : ℝ) (b : ℝ) ∧
        V (ODE.nonautonomousSolution f hfc hf_lip (a : ℝ) (X a ω) (b : ℝ)) - V (X a ω) =
          ∫ u in (a : ℝ)..(b : ℝ), Φ u := by
    intro a b hab hagree
    let y : ℝ → E := ODE.nonautonomousSolution f hfc hf_lip (a : ℝ) (X a ω)
    have hcomp_deriv : ∀ u : ℝ,
        HasDerivAt (fun s ↦ V (y s)) (fderiv ℝ V (y u) (f u (y u))) u := fun u ↦
      (hV_diff (y u)).hasFDerivAt.comp_hasDerivAt u
        (ODE.hasDerivAt_nonautonomousSolution f hfc hf_lip (a : ℝ) (X a ω) u)
    have hint_cont : Continuous (fun u : ℝ ↦ fderiv ℝ V (y u) (f u (y u))) := by
      have hy_cont : Continuous y :=
        ODE.continuous_nonautonomousSolution_apply f hfc hf_lip (a : ℝ) (X a ω)
      have hfy_cont : Continuous (fun u : ℝ ↦ f u (y u)) := by
        rw [continuous_iff_continuousAt]
        intro u₀
        rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero
          (g := fun u ↦ (Lf : ℝ) * dist (y u) (y u₀) + dist (f u (y u₀)) (f u₀ (y u₀)))
          (fun _ ↦ dist_nonneg) (fun u ↦ ?_) ?_
        · exact (dist_triangle (f u (y u)) (f u (y u₀)) (f u₀ (y u₀))).trans
            (add_le_add ((hf_lip u).dist_le_mul (y u) (y u₀)) le_rfl)
        · simpa using
            ((tendsto_iff_dist_tendsto_zero.mp (hy_cont.continuousAt (x := u₀))).const_mul
              (Lf : ℝ)).add
              (tendsto_iff_dist_tendsto_zero.mp ((hfc (y u₀)).continuousAt (x := u₀)))
      exact (hfderiv_cont.comp hy_cont).clm_apply hfy_cont
    have hiy : IntervalIntegrable (fun u : ℝ ↦ fderiv ℝ V (y u) (f u (y u)))
        volume (a : ℝ) (b : ℝ) := hint_cont.intervalIntegrable _ _
    have hab' : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab
    have hae_mem : ∀ᵐ u ∂volume, u ∈ Set.uIoc (a : ℝ) (b : ℝ) →
        fderiv ℝ V (y u) (f u (y u)) = Φ u := by
      have hne_b : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ (b : ℝ) :=
        ae_iff.mpr (by simp)
      filter_upwards [hne_b] with u (hne : u ≠ (b : ℝ)) hu_mem
      rw [Set.uIoc_of_le hab'] at hu_mem
      have hu_lt_real : u < (b : ℝ) := lt_of_le_of_ne hu_mem.2 hne
      have hcoe_u : ((Real.toNNReal u : ℝ≥0) : ℝ) = u :=
        Real.coe_toNNReal u (le_trans a.val_nonneg hu_mem.1.le)
      have hu_lt_b : Real.toNNReal u < b :=
        NNReal.coe_lt_coe.mp (hcoe_u.symm ▸ hu_lt_real)
      have ha_le_u : a ≤ Real.toNNReal u :=
        NNReal.coe_le_coe.mp (hcoe_u.symm ▸ hu_mem.1.le)
      dsimp only [Φ]
      rw [hagree (Real.toNNReal u) ha_le_u hu_lt_b, hcoe_u]
    have hae_eq : ∀ᵐ u ∂volume.restrict (Set.uIoc (a : ℝ) (b : ℝ)),
        fderiv ℝ V (y u) (f u (y u)) = Φ u :=
      (ae_restrict_iff' measurableSet_uIoc).mpr hae_mem
    refine ⟨hiy.congr_ae hae_eq, ?_⟩
    have hftc : ∫ u in (a : ℝ)..(b : ℝ), fderiv ℝ V (y u) (f u (y u)) = V (y b) - V (y a) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hcomp_deriv u) hiy
    dsimp only [y] at hftc
    rw [ODE.nonautonomousSolution_self] at hftc
    rw [← hftc]
    exact intervalIntegral.integral_congr_ae hae_mem
  have hprefix : ∀ j ≤ m,
      IntervalIntegrable Φ volume (t₀ : ℝ) (jumpTimeSeq M t₀ t j : ℝ) ∧
        V (X (jumpTimeSeq M t₀ t j) ω) - V x₀ =
          (∫ u in (t₀ : ℝ)..(jumpTimeSeq M t₀ t j : ℝ), Φ u) +
          ∑ i ∈ Finset.range j,
            let τ₁ := jumpTimeSeq M t₀ t i
            let τ₂ := jumpTimeSeq M t₀ t (i + 1)
            let xM := ODE.nonautonomousSolution f hfc hf_lip (τ₁ : ℝ) (X τ₁ ω) (τ₂ : ℝ)
            @dite ℝ (∃ k : κ, ∀ s < τ₂, N k s ω < N k τ₂ ω) (Classical.propDecidable _)
              (fun h ↦ V (xM + g h.choose (τ₂ : ℝ) xM) - V xM)
              (fun _ ↦ 0) := by
    intro j hj
    induction j with
    | zero =>
      rw [jumpTimeSeq_zero M ht₀t]
      have hX0 : X t₀ ω = x₀ := multiPoissonJumpSDEFlow_self f g N t₀ x₀ ω
      rw [hX0]
      exact ⟨IntervalIntegrable.refl, by simp⟩
    | succ j ih =>
      have hj' : j ≤ m := Nat.le_of_succ_le hj
      obtain ⟨hi_prev, heq_prev⟩ := ih hj'
      let τ₁ := jumpTimeSeq M t₀ t j
      let τ₂ := jumpTimeSeq M t₀ t (j + 1)
      let xM := ODE.nonautonomousSolution f hfc hf_lip (τ₁ : ℝ) (X τ₁ ω) (τ₂ : ℝ)
      obtain ⟨hi_seg, hseg⟩ := hseg_ode τ₁ τ₂ (hτ_mono j)
        (fun u h1 h2 ↦ multiPoissonJumpSDEFlow_eq_nonautonomousSolution_of_mem_Ico hfc hf_lip
          g N hpath ht₀t x₀ hj' h1 (le_trans (le_of_lt h2) (hτ_le_t (j + 1))) (fun _ ↦ h2))
      have hreset := multiPoissonJumpSDEFlow_jump_reset hfc hf_lip g N hpath ht₀t x₀ hj
      obtain ⟨⟨k₀, hk₀, _⟩, hk_all⟩ := hreset
      obtain ⟨hX_eq, _, _⟩ := hk_all k₀ hk₀
      have hex : ∃ k : κ, ∀ s < τ₂, N k s ω < N k τ₂ ω := ⟨k₀, hk₀⟩
      have hchoose : hex.choose = k₀ := by
        by_contra hne
        have hτ₂_pos : 0 < τ₂ := by
          by_contra h0
          have hτ0 : τ₂ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
          have hτ₁0 : τ₁ = 0 := nonpos_iff_eq_zero.mp (hτ0 ▸ hτ_mono j)
          obtain ⟨_, hk_step, _⟩ := hk_all k₀ hk₀
          change N k₀ τ₂ ω = N k₀ τ₁ ω + 1 at hk_step
          rw [hτ0, hτ₁0] at hk_step
          omega
        obtain ⟨s, hs_lt, _⟩ := hpath'.2.2.2.2 k₀ hex.choose (Ne.symm hne) τ₂ hτ₂_pos hk₀
        exact absurd (hex.choose_spec s hs_lt) (by omega)
      have hX_eq' : X τ₂ ω = xM + g k₀ (τ₂ : ℝ) xM := hX_eq
      have hjump_term :
          (@dite ℝ (∃ k : κ, ∀ s < τ₂, N k s ω < N k τ₂ ω) (Classical.propDecidable _)
            (fun h ↦ V (xM + g h.choose (τ₂ : ℝ) xM) - V xM) (fun _ ↦ 0)) =
          V (X τ₂ ω) - V xM := by
        rw [dite_eq_left hex, hX_eq', hchoose]
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi_prev hi_seg
      refine ⟨hi_prev.trans hi_seg, ?_⟩
      change V (X τ₂ ω) - V x₀ = (∫ u in (t₀ : ℝ)..(τ₂ : ℝ), Φ u) +
        ∑ i ∈ Finset.range (j + 1), _
      rw [Finset.sum_range_succ]
      change V (X τ₂ ω) - V x₀ = (∫ u in (t₀ : ℝ)..(τ₂ : ℝ), Φ u) +
        ((∑ i ∈ Finset.range j, _) +
          @dite ℝ (∃ k : κ, ∀ s < τ₂, N k s ω < N k τ₂ ω) (Classical.propDecidable _)
            (fun h ↦ V (xM + g h.choose (τ₂ : ℝ) xM) - V xM) (fun _ ↦ 0))
      rw [hjump_term, ← hadd]
      linarith [heq_prev, hseg]
  obtain ⟨hi_m, heq_m⟩ := hprefix m le_rfl
  obtain ⟨hi_tail, htail⟩ := hseg_ode (jumpTimeSeq M t₀ t m) t (hτ_le_t m)
    (fun u h1 h2 ↦ multiPoissonJumpSDEFlow_eq_nonautonomousSolution_of_mem_Ico hfc hf_lip g N
      hpath ht₀t x₀ le_rfl h1 (le_of_lt h2) (fun hlt ↦ absurd hlt (lt_irrefl m)))
  have htail_X : X t ω =
      ODE.nonautonomousSolution f hfc hf_lip
        (jumpTimeSeq M t₀ t m : ℝ) (X (jumpTimeSeq M t₀ t m) ω) (t : ℝ) :=
    multiPoissonJumpSDEFlow_eq_nonautonomousSolution_of_mem_Ico hfc hf_lip g N hpath ht₀t x₀
      le_rfl (hτ_le_t m) le_rfl (fun hlt ↦ absurd hlt (lt_irrefl m))
  have hadd_m := intervalIntegral.integral_add_adjacent_intervals hi_m hi_tail
  refine ⟨hi_m.trans hi_tail, ?_⟩
  rw [← htail_X] at htail
  linarith

/-- **Pathwise Itô--Poisson integral rule**: along any simple disjoint counting sample path $\omega$
for which $N_k(t, \omega)$ is piecewise constant with unit jumps at distinct positive times,
$t \mapsto f_{\mathrm{deriv}}(V)(X_u)(f(u, X_u))$ is interval integrable on $[t_0, t]$ and
\[
  V(X(t, \omega)) - V(x_0)
  = \int_{t_0}^{t} \mathrm{D}V(X_u)[f(u, X_u)]\,\mathrm{d}u
  + \sum_{k \in \kappa} \sum_{j=0}^{m-1}
    \mathbf{1}_{\{\text{ch. } k \text{ jumps at } \tau_{j+1}\}}
    \bigl(V(X_{\tau_{j+1}-} + g_k(\tau_{j+1}, X_{\tau_{j+1}-})) - V(X_{\tau_{j+1}-})\bigr).
\]
-/
theorem ito_poisson_pathwise_integral {Ω E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Finite κ]
    {f : ℝ → E → E} (hfc : ∀ x, Continuous fun s ↦ f s x)
    {Lf : ℝ≥0} (hf_lip : ∀ s, LipschitzWith Lf (f s))
    (g : κ → ℝ → E → E) (N : κ → ℝ≥0 → Ω → ℕ)
    {ω : Ω} (hpath : IsSimpleDisjointCounting (fun k s ↦ N k s ω))
    {t₀ t : ℝ≥0} (ht₀t : t₀ ≤ t) (x₀ : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V) :
    let X := multiPoissonJumpSDEFlow f g N t₀ x₀
    let _ : Fintype κ := Fintype.ofFinite κ
    let M := fun s ↦ ∑ k : κ, N k s ω
    let m := M t - M t₀
    IntervalIntegrable (fun u : ℝ ↦ fderiv ℝ V (X (Real.toNNReal u) ω)
        (f u (X (Real.toNNReal u) ω))) volume (t₀ : ℝ) (t : ℝ) ∧
      V (X t ω) - V x₀ =
        (∫ u in (t₀ : ℝ)..(t : ℝ), fderiv ℝ V (X (Real.toNNReal u) ω)
          (f u (X (Real.toNNReal u) ω))) +
        ∑ j ∈ Finset.range m,
          let τ₁ := jumpTimeSeq M t₀ t j
          let τ₂ := jumpTimeSeq M t₀ t (j + 1)
          let xM := ODE.nonautonomousSolution f hfc hf_lip (τ₁ : ℝ) (X τ₁ ω) (τ₂ : ℝ)
          @dite ℝ (∃ k : κ, ∀ s < τ₂, N k s ω < N k τ₂ ω) (Classical.propDecidable _)
            (fun h ↦ V (xM + g h.choose (τ₂ : ℝ) xM) - V xM)
            (fun _ ↦ 0) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hsub : (Fintype.ofFinite κ) = ‹Fintype κ› := Subsingleton.elim _ _
  dsimp only
  rw [hsub]
  exact multiPoissonJumpSDEFlow_sum_sub_self_eq_jumpSum hfc hf_lip g N
    hpath ht₀t x₀ V hV

private lemma abs_fderiv_apply_le_of_quad_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → ℝ) {KD : ℝ≥0} (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖))
    (x v : E) :
    |fderiv ℝ V x v| ≤ (KD : ℝ) * (1 + ‖x‖) * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  calc ‖fderiv ℝ V x v‖ ≤ ‖fderiv ℝ V x‖ * ‖v‖ := (fderiv ℝ V x).le_opNorm v
    _ ≤ ((KD : ℝ) * (1 + ‖x‖)) * ‖v‖ := mul_le_mul_of_nonneg_right (hV_grad x) (norm_nonneg v)

/-- $P$-integrability of $V(X(t_0, x_0, t))$ under global Lipschitz and linear-growth bounds on
$f, g$ and quadratic growth of $V$. -/
theorem integrable_lyapunov_at_time {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0}
    (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖)
    (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r)
    (t₀ : ℝ≥0) (x₀ : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V)
    {KV : ℝ≥0} (hV_quad : ∀ x, |V x| ≤ KV * (1 + ‖x‖ ^ 2)) (t : ℝ≥0) :
    Integrable (fun ω ↦ V (multiPoissonJumpSDEFlow f g N t₀ x₀ t ω)) P := by
  have hasm :=
    aestronglyMeasurable_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero hg_cont hN t₀ x₀ t
  have hmem :=
    memLp_two_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN t₀ x₀ t
  have hsq : Integrable (fun ω ↦ ‖multiPoissonJumpSDEFlow f g N t₀ x₀ t ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hasm).mp hmem
  have hint_bnd :
      Integrable (fun ω ↦ (KV : ℝ) * (1 + ‖multiPoissonJumpSDEFlow f g N t₀ x₀ t ω‖ ^ 2)) P :=
    ((integrable_const (1 : ℝ)).add hsq).const_mul (KV : ℝ)
  have hVc : Continuous V := hV.continuous
  refine hint_bnd.mono' (hVc.comp_aestronglyMeasurable hasm) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hV_quad _

/-- Pointwise quadratic growth bound for `ProbabilityTheory.multiPoissonJumpGenerator`. -/
theorem abs_multiPoissonJumpGenerator_le {E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0}
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖)
    (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    (r : κ → ℝ≥0) (V : E → ℝ) {KV KD : ℝ≥0}
    (hV_quad : ∀ x, |V x| ≤ KV * (1 + ‖x‖ ^ 2))
    (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖))
    (s : ℝ) (x : E) :
    |multiPoissonJumpGenerator f g r V s x| ≤
      ((KD : ℝ) * ((Lf : ℝ) + (Bf : ℝ) + 1) +
        (∑ k : κ, (r k : ℝ)) * (KV : ℝ) * (2 + 2 * ((Lg : ℝ) + (Bg : ℝ) + 1) ^ 2)) * 2 *
        (1 + ‖x‖ ^ 2) := by
  rw [multiPoissonJumpGenerator_def]
  have hf_norm : ‖f s x‖ ≤ (Lf : ℝ) * ‖x‖ + (Bf : ℝ) :=
    (norm_le_norm_sub_add _ _).trans
      (add_le_add (by simpa only [sub_zero] using hf_lip s x 0) (hf_zero s))
  have h1 : |fderiv ℝ V x (f s x)| ≤ (KD : ℝ) * (1 + ‖x‖) * ((Lf : ℝ) * ‖x‖ + (Bf : ℝ)) :=
    (abs_fderiv_apply_le_of_quad_bound V hV_grad x (f s x)).trans
      (mul_le_mul_of_nonneg_left hf_norm (by positivity))
  have h1' : (KD : ℝ) * (1 + ‖x‖) * ((Lf : ℝ) * ‖x‖ + (Bf : ℝ)) ≤
      2 * (KD : ℝ) * ((Lf : ℝ) + (Bf : ℝ) + 1) * (1 + ‖x‖ ^ 2) := by
    have hlin : (Lf : ℝ) * ‖x‖ + (Bf : ℝ) ≤ ((Lf : ℝ) + (Bf : ℝ) + 1) * (1 + ‖x‖) := by
      nlinarith [NNReal.coe_nonneg Lf, NNReal.coe_nonneg Bf, norm_nonneg x]
    have h1a : (1 + ‖x‖) * ((Lf : ℝ) * ‖x‖ + (Bf : ℝ)) ≤
        ((Lf : ℝ) + (Bf : ℝ) + 1) * (1 + ‖x‖) ^ 2 := by
      calc (1 + ‖x‖) * ((Lf : ℝ) * ‖x‖ + (Bf : ℝ))
          ≤ (1 + ‖x‖) * (((Lf : ℝ) + (Bf : ℝ) + 1) * (1 + ‖x‖)) :=
              mul_le_mul_of_nonneg_left hlin (by positivity)
        _ = ((Lf : ℝ) + (Bf : ℝ) + 1) * (1 + ‖x‖) ^ 2 := by ring
    have h1b : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖x‖)]
    calc (KD : ℝ) * (1 + ‖x‖) * ((Lf : ℝ) * ‖x‖ + (Bf : ℝ))
        = (KD : ℝ) * ((1 + ‖x‖) * ((Lf : ℝ) * ‖x‖ + (Bf : ℝ))) := by ring
      _ ≤ (KD : ℝ) * (((Lf : ℝ) + (Bf : ℝ) + 1) * (1 + ‖x‖) ^ 2) :=
          mul_le_mul_of_nonneg_left h1a KD.val_nonneg
      _ ≤ (KD : ℝ) * (((Lf : ℝ) + (Bf : ℝ) + 1) * (2 * (1 + ‖x‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1b (by positivity)) KD.val_nonneg
      _ = 2 * (KD : ℝ) * ((Lf : ℝ) + (Bf : ℝ) + 1) * (1 + ‖x‖ ^ 2) := by ring
  have h2 : |∑ k : κ, (r k : ℝ) * (V (x + g k s x) - V x)| ≤
      (∑ k : κ, (r k : ℝ)) * (KV : ℝ) * (2 + 2 * ((Lg : ℝ) + (Bg : ℝ) + 1) ^ 2) *
        (1 + ‖x‖ ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k : κ, |(r k : ℝ) * (V (x + g k s x) - V x)| ≤
        (r k : ℝ) * ((KV : ℝ) * (2 + 2 * ((Lg : ℝ) + (Bg : ℝ) + 1) ^ 2) * (1 + ‖x‖ ^ 2)) := by
      intro k
      rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg (r k))]
      refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg (r k))
      have hg_norm : ‖x + g k s x‖ ≤ ((Lg : ℝ) + (Bg : ℝ) + 1) * (1 + ‖x‖) := by
        have hg0 : ‖g k s x‖ ≤ (Lg : ℝ) * ‖x‖ + (Bg : ℝ) :=
          (norm_le_norm_sub_add _ _).trans
            (add_le_add (by simpa only [sub_zero] using hg_lip k s x 0) (hg_zero k s))
        calc ‖x + g k s x‖ ≤ ‖x‖ + ‖g k s x‖ := norm_add_le _ _
          _ ≤ ‖x‖ + (Lg : ℝ) * ‖x‖ + (Bg : ℝ) := by linarith
          _ ≤ ((Lg : ℝ) + (Bg : ℝ) + 1) * (1 + ‖x‖) := by
              nlinarith [NNReal.coe_nonneg Lg, NNReal.coe_nonneg Bg, norm_nonneg x]
      have hsq_xg : ‖x + g k s x‖ ^ 2 ≤ 2 * ((Lg : ℝ) + (Bg : ℝ) + 1) ^ 2 * (1 + ‖x‖ ^ 2) := by
        have h1s : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖x‖)]
        calc ‖x + g k s x‖ ^ 2 ≤ (((Lg : ℝ) + (Bg : ℝ) + 1) * (1 + ‖x‖)) ^ 2 :=
              sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hg_norm
          _ = ((Lg : ℝ) + (Bg : ℝ) + 1) ^ 2 * (1 + ‖x‖) ^ 2 := by ring
          _ ≤ ((Lg : ℝ) + (Bg : ℝ) + 1) ^ 2 * (2 * (1 + ‖x‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left h1s (by positivity)
          _ = 2 * ((Lg : ℝ) + (Bg : ℝ) + 1) ^ 2 * (1 + ‖x‖ ^ 2) := by ring
      calc |V (x + g k s x) - V x| ≤ |V (x + g k s x)| + |V x| := abs_sub _ _
        _ ≤ (KV : ℝ) * (1 + ‖x + g k s x‖ ^ 2) + (KV : ℝ) * (1 + ‖x‖ ^ 2) :=
            add_le_add (hV_quad _) (hV_quad _)
        _ ≤ (KV : ℝ) * (1 + 2 * ((Lg : ℝ) + (Bg : ℝ) + 1) ^ 2 * (1 + ‖x‖ ^ 2)) +
            (KV : ℝ) * (1 + ‖x‖ ^ 2) := by gcongr
        _ ≤ (KV : ℝ) * ((1 + ‖x‖ ^ 2) + 2 * ((Lg : ℝ) + (Bg : ℝ) + 1) ^ 2 * (1 + ‖x‖ ^ 2)) +
            (KV : ℝ) * (1 + ‖x‖ ^ 2) := by
            gcongr; exact le_add_of_nonneg_right (sq_nonneg ‖x‖)
        _ = (KV : ℝ) * (2 + 2 * ((Lg : ℝ) + (Bg : ℝ) + 1) ^ 2) * (1 + ‖x‖ ^ 2) := by ring
    calc ∑ k : κ, |(r k : ℝ) * (V (x + g k s x) - V x)|
        ≤ ∑ k : κ, (r k : ℝ) * ((KV : ℝ) * (2 + 2 * ((Lg : ℝ) + (Bg : ℝ) + 1) ^ 2) *
            (1 + ‖x‖ ^ 2)) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (∑ k : κ, (r k : ℝ)) * (KV : ℝ) * (2 + 2 * ((Lg : ℝ) + (Bg : ℝ) + 1) ^ 2) *
            (1 + ‖x‖ ^ 2) := by
            rw [← Finset.sum_mul]; ring
  have hsum_nn : 0 ≤ (∑ k : κ, (r k : ℝ)) * (KV : ℝ) * (2 + 2 * ((Lg : ℝ) + (Bg : ℝ) + 1) ^ 2) *
      (1 + ‖x‖ ^ 2) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun k _ ↦ (r k).val_nonneg) KV.val_nonneg)
        (by positivity))
      (by positivity)
  calc |fderiv ℝ V x (f s x) + ∑ k : κ, (r k : ℝ) * (V (x + g k s x) - V x)|
      ≤ |fderiv ℝ V x (f s x)| + |∑ k : κ, (r k : ℝ) * (V (x + g k s x) - V x)| :=
          abs_add_le _ _
    _ ≤ 2 * (KD : ℝ) * ((Lf : ℝ) + (Bf : ℝ) + 1) * (1 + ‖x‖ ^ 2) +
        (∑ k : κ, (r k : ℝ)) * (KV : ℝ) * (2 + 2 * ((Lg : ℝ) + (Bg : ℝ) + 1) ^ 2) *
          (1 + ‖x‖ ^ 2) := add_le_add (h1.trans h1') h2
    _ ≤ ((KD : ℝ) * ((Lf : ℝ) + (Bf : ℝ) + 1) +
          (∑ k : κ, (r k : ℝ)) * (KV : ℝ) * (2 + 2 * ((Lg : ℝ) + (Bg : ℝ) + 1) ^ 2)) * 2 *
          (1 + ‖x‖ ^ 2) := by linarith

/-- $P$-integrability of $(\mathcal{L}V)(t, X(t_0, x_0, t))$ at every time $t \ge 0$. -/
theorem integrable_generator_at_time {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0}
    (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖)
    (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r)
    (t₀ : ℝ≥0) (x₀ : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V)
    {KV KD : ℝ≥0}
    (hV_quad : ∀ x, |V x| ≤ KV * (1 + ‖x‖ ^ 2))
    (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖)) (t : ℝ≥0) :
    Integrable (fun ω ↦
      multiPoissonJumpGenerator f g r V (t : ℝ) (multiPoissonJumpSDEFlow f g N t₀ x₀ t ω)) P := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hasm :=
    aestronglyMeasurable_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero hg_cont hN t₀ x₀ t
  have hmem :=
    memLp_two_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN t₀ x₀ t
  have hsq : Integrable (fun ω ↦ ‖multiPoissonJumpSDEFlow f g N t₀ x₀ t ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hasm).mp hmem
  have hfderiv_cont : Continuous (fderiv ℝ V) := hV.continuous_fderiv (by decide)
  have hV_cont : Continuous V := hV.continuous
  have hf_t_cont : Continuous (f (t : ℝ)) := hf_cont.comp (continuous_const.prodMk continuous_id)
  have hg_t_cont : ∀ k, Continuous (g k (t : ℝ)) := fun k ↦
    (hg_cont k).comp (continuous_const.prodMk continuous_id)
  have hcont_gen : Continuous (fun x : E ↦ multiPoissonJumpGenerator f g r V (t : ℝ) x) := by
    have heq : (fun x : E ↦ multiPoissonJumpGenerator f g r V (t : ℝ) x) =
        fun x : E ↦ fderiv ℝ V x (f (t : ℝ) x) +
          ∑ k : κ, (r k : ℝ) * (V (x + g k (t : ℝ) x) - V x) := by
      ext x; exact multiPoissonJumpGenerator_def f g r V (t : ℝ) x
    rw [heq]
    refine (hfderiv_cont.clm_apply hf_t_cont).add (continuous_finsetSum Finset.univ fun k _ ↦ ?_)
    exact continuous_const.mul ((hV_cont.comp (continuous_id.add (hg_t_cont k))).sub hV_cont)
  let C : ℝ := ((KD : ℝ) * ((Lf : ℝ) + (Bf : ℝ) + 1) +
    (∑ k : κ, (r k : ℝ)) * (KV : ℝ) * (2 + 2 * ((Lg : ℝ) + (Bg : ℝ) + 1) ^ 2)) * 2
  refine (((integrable_const (1 : ℝ)).add hsq).const_mul C).mono'
    (hcont_gen.comp_aestronglyMeasurable hasm) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_multiPoissonJumpGenerator_le hf_lip hf_zero hg_lip hg_zero r V hV_quad hV_grad
    (t : ℝ) _

/-- Uniform $L^1(P)$ envelope dominating $|(\mathcal{L}V)(s, X(t_0, x_0, s))|$ almost surely across
all $s \in [t_0, T]$. -/
theorem generator_uniform_ae_dom_on_Icc {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0}
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖)
    (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r)
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) (x₀ : E) (V : E → ℝ)
    {KV KD : ℝ≥0}
    (hV_quad : ∀ x, |V x| ≤ KV * (1 + ‖x‖ ^ 2))
    (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖)) :
    ∃ (G : Ω → ℝ), Integrable G P ∧ ∀ᵐ ω ∂P, ∀ {s : ℝ≥0}, t₀ ≤ s → s ≤ T →
      |multiPoissonJumpGenerator f g r V (s : ℝ)
          (multiPoissonJumpSDEFlow f g N t₀ x₀ s ω)| ≤ G ω := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let C : ℝ := ((KD : ℝ) * ((Lf : ℝ) + (Bf : ℝ) + 1) +
    (∑ k : κ, (r k : ℝ)) * (KV : ℝ) * (2 + 2 * ((Lg : ℝ) + (Bg : ℝ) + 1) ^ 2)) * 2
  let M₀ : ℝ := (1 + ‖x₀‖) * Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((T : ℝ) - (t₀ : ℝ)))
  let b : ℝ := 1 + (Lg : ℝ) + (Bg : ℝ)
  let c : ℝ := 2 * Real.log b
  let A : ℝ := C * (1 + M₀ ^ 2)
  have hC : 0 ≤ C := by positivity
  have hM₀ : 0 ≤ M₀ := by positivity
  have hb_ge_one : 1 ≤ b := by
    dsimp [b]
    linarith [NNReal.coe_nonneg Lg, NNReal.coe_nonneg Bg]
  have hb_pos : 0 < b := by linarith
  have hlaw := hasLaw_sum_sub_poissonMeasure hN ht₀T
  have hint_exp :
      Integrable (fun ω ↦ Real.exp (c * ((∑ k : κ, (N k T ω - N k t₀ ω) : ℕ) : ℝ))) P := by
    refine hlaw.integrable_comp (f := fun n : ℕ ↦ Real.exp (c * (n : ℝ))) ?_
    exact (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure
      ((∑ k : κ, r k) * (T - t₀)) c).comp_measurable (measurable_of_countable Nat.cast)
  refine ⟨fun ω ↦ A * Real.exp (c * ((∑ k : κ, (N k T ω - N k t₀ ω) : ℕ) : ℝ)),
    hint_exp.const_mul A, ?_⟩
  filter_upwards [ae_isSimpleDisjointCounting hN] with ω hpath s ht₀s hsT
  have hm_path : ∀ k, Monotone (fun u ↦ N k u ω) := (isSimpleDisjointCounting_iff _).mp hpath |>.2.1
  have hbound := abs_multiPoissonJumpGenerator_le hf_lip hf_zero hg_lip hg_zero r V hV_quad
    hV_grad (s : ℝ) (multiPoissonJumpSDEFlow f g N t₀ x₀ s ω)
  have hfc : ∀ x, Continuous fun u ↦ f u x := fun x ↦
    hf_cont.comp (continuous_id.prodMk continuous_const)
  have hf_lip' : ∀ u, LipschitzWith Lf (f u) := fun u ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by simpa only [dist_eq_norm] using hf_lip u x y
  have hnorm := norm_multiPoissonJumpSDEFlow_le hfc hf_lip' hf_zero hg_lip hg_zero N ht₀s x₀ ω
  have hexp_le : Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((s : ℝ) - (t₀ : ℝ))) ≤
      Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((T : ℝ) - (t₀ : ℝ))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [NNReal.coe_le_coe.mpr hsT])
      (by positivity))
  have hsum_le : ∑ k : κ, N k s ω - ∑ k : κ, N k t₀ ω ≤ ∑ k : κ, (N k T ω - N k t₀ ω) := by
    rw [Finset.sum_tsub_distrib _ (fun k _ ↦ hm_path k ht₀T)]
    exact Nat.sub_le_sub_right (Finset.sum_le_sum fun k _ ↦ hm_path k hsT) _
  have hpow : b ^ (∑ k : κ, N k s ω - ∑ k : κ, N k t₀ ω) ≤
      b ^ (∑ k : κ, (N k T ω - N k t₀ ω)) := pow_le_pow_right₀ hb_ge_one hsum_le
  have hnx : ‖multiPoissonJumpSDEFlow f g N t₀ x₀ s ω‖ ≤
      M₀ * b ^ (∑ k : κ, (N k T ω - N k t₀ ω)) := by
    have h0 : 1 + ‖multiPoissonJumpSDEFlow f g N t₀ x₀ s ω‖ ≤
        M₀ * b ^ (∑ k : κ, (N k T ω - N k t₀ ω)) :=
      hnorm.trans (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hpow
        (pow_nonneg hb_pos.le _) (by positivity))
    linarith
  have hb_ge1 : 1 ≤ b ^ (∑ k : κ, (N k T ω - N k t₀ ω)) := one_le_pow₀ hb_ge_one
  have hsq : 1 + ‖multiPoissonJumpSDEFlow f g N t₀ x₀ s ω‖ ^ 2 ≤
      (1 + M₀ ^ 2) * (b ^ (∑ k : κ, (N k T ω - N k t₀ ω))) ^ 2 := by
    have h1 : 1 ≤ (b ^ (∑ k : κ, (N k T ω - N k t₀ ω))) ^ 2 := one_le_pow₀ hb_ge1
    have h2 : ‖multiPoissonJumpSDEFlow f g N t₀ x₀ s ω‖ ^ 2 ≤
        M₀ ^ 2 * (b ^ (∑ k : κ, (N k T ω - N k t₀ ω))) ^ 2 := by
      nlinarith [norm_nonneg (multiPoissonJumpSDEFlow f g N t₀ x₀ s ω),
        show 0 ≤ M₀ * b ^ (∑ k : κ, (N k T ω - N k t₀ ω)) by positivity]
    linarith
  have hexp_eq : (b ^ (∑ k : κ, (N k T ω - N k t₀ ω))) ^ 2 =
      Real.exp (c * ((∑ k : κ, (N k T ω - N k t₀ ω) : ℕ) : ℝ)) := by
    rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hb_pos,
      Nat.cast_mul, Nat.cast_ofNat]
    congr 1; dsimp [c]; ring
  calc |multiPoissonJumpGenerator f g r V (s : ℝ) (multiPoissonJumpSDEFlow f g N t₀ x₀ s ω)|
      ≤ C * (1 + ‖multiPoissonJumpSDEFlow f g N t₀ x₀ s ω‖ ^ 2) := hbound
    _ ≤ C * ((1 + M₀ ^ 2) * (b ^ (∑ k : κ, (N k T ω - N k t₀ ω))) ^ 2) := by gcongr
    _ = A * Real.exp (c * ((∑ k : κ, (N k T ω - N k t₀ ω) : ℕ) : ℝ)) := by
        rw [hexp_eq]; dsimp [A]; ring

/-- Right-continuity of $u \mapsto \mathbb{E}[(\mathcal{L}V)(u, X(t_0, x_0, u))]$ at every
$t \ge t_0$. -/
theorem continuousWithinAt_expectation_generator_right {Ω E κ : Type*}
    {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0}
    (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖)
    (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r)
    (t₀ : ℝ≥0) (x₀ : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V)
    {KV KD : ℝ≥0}
    (hV_quad : ∀ x, |V x| ≤ KV * (1 + ‖x‖ ^ 2))
    (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖))
    {t : ℝ≥0} (ht₀t : t₀ ≤ t) :
    ContinuousWithinAt (fun u : ℝ ↦ ∫ ω, multiPoissonJumpGenerator f g r V u
        (multiPoissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω) ∂P)
      (Set.Ici (t : ℝ)) (t : ℝ) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hfderiv_cont : Continuous (fderiv ℝ V) := hV.continuous_fderiv (by decide)
  have hV_cont : Continuous V := hV.continuous
  have hcont_joint : Continuous (fun p : ℝ × E ↦ multiPoissonJumpGenerator f g r V p.1 p.2) := by
    have heq : (fun p : ℝ × E ↦ multiPoissonJumpGenerator f g r V p.1 p.2) =
        fun p : ℝ × E ↦ fderiv ℝ V p.2 (f p.1 p.2) +
          ∑ k : κ, (r k : ℝ) * (V (p.2 + g k p.1 p.2) - V p.2) := by
      ext p; exact multiPoissonJumpGenerator_def f g r V p.1 p.2
    rw [heq]
    refine ((hfderiv_cont.comp continuous_snd).clm_apply hf_cont).add
      (continuous_finsetSum Finset.univ fun k _ ↦ ?_)
    exact continuous_const.mul ((hV_cont.comp (continuous_snd.add (hg_cont k))).sub
      (hV_cont.comp continuous_snd))
  obtain ⟨G, hG_int, hG_bound⟩ := generator_uniform_ae_dom_on_Icc hf_cont hf_lip hf_zero
    hg_lip hg_zero hN (ht₀t.trans (le_add_of_nonneg_right zero_le_one : t ≤ t + 1))
    x₀ V hV_quad hV_grad
  refine continuousWithinAt_of_dominated (bound := G) ?_ ?_ hG_int ?_
  · refine eventually_nhdsWithin_of_forall fun u (_ : (t : ℝ) ≤ u) ↦ ?_
    have hasm := aestronglyMeasurable_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero hg_cont hN
      t₀ x₀ (Real.toNNReal u)
    exact (hcont_joint.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable hasm
  · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨1 / 2, by norm_num, fun u hu (htu : (t : ℝ) ≤ u) ↦ ?_⟩
    have hu_coe : ((Real.toNNReal u : ℝ≥0) : ℝ) = u :=
      Real.coe_toNNReal u (le_trans t.val_nonneg htu)
    have hu_le : Real.toNNReal u ≤ t + 1 := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htu)] at hu
      rw [← NNReal.coe_le_coe, hu_coe, NNReal.coe_add, NNReal.coe_one]
      linarith
    have ht_le : t ≤ Real.toNNReal u := NNReal.coe_le_coe.mp (hu_coe.symm ▸ htu)
    filter_upwards [hG_bound] with ω hω
    simpa only [Real.norm_eq_abs, hu_coe] using hω (ht₀t.trans ht_le) hu_le
  · have ht_coe : Real.toNNReal (t : ℝ) = t := Real.toNNReal_coe
    filter_upwards [ae_tendsto_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero g hN t₀ x₀ ht₀t]
      with ω hω
    have htend : Tendsto (fun u : ℝ ↦
        (u, multiPoissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω))
        (𝓝[Set.Ici (t : ℝ)] (t : ℝ)) (𝓝 ((t : ℝ), multiPoissonJumpSDEFlow f g N t₀ x₀ t ω)) := by
      refine Tendsto.prodMk_nhds (continuousWithinAt_id.tendsto) ?_
      have hsub : Tendsto (fun u : ℝ ↦ Real.toNNReal u) (𝓝[Set.Ici (t : ℝ)] (t : ℝ))
          (𝓝[≥] t) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have htend_nn :=
            (continuous_real_toNNReal.continuousAt (x := (t : ℝ))).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Set.Ici (t : ℝ)))
          simpa [ht_coe] using htend_nn
        · filter_upwards [self_mem_nhdsWithin] with u (hu : (t : ℝ) ≤ u)
          exact NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal u
              (le_trans t.val_nonneg hu)]; exact hu)
      exact hω.comp hsub
    have hcomp := hcont_joint.continuousAt.tendsto.comp htend
    rw [ContinuousWithinAt, ht_coe]
    exact hcomp

end GeneratorAndDynkin

end ProbabilityTheory
