module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Probability.MarkovChain.SmallStep.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Projected Mean-Field Flow and Positive Invariance

This module constructs the global flow `ProbabilityTheory.normanFlow` associated with a vector
field $w : E \to E$ that is Lipschitz on a nonempty closed convex subset $I \subseteq E$ of a
real Hilbert space, via composition with the canonical Hilbert projection
`GameTheory.hilbertProjection`:

1. **Projected vector field and flow** (`ProbabilityTheory.lipschitzWith_comp_hilbertProjection`,
   `ProbabilityTheory.normanFlow`): global $B$-Lipschitz extension $w \circ \Pi_I$ and its flow
   via `TauCeti.flowOfLipschitz`, with `@[simp]` semigroup identities, congruence in the
   Lipschitz witness, global Lipschitz growth bound, differential/integral equations, and
   uniqueness for integral curves staying inside $I$.
2. **Positive invariance from small-step subtangentiality**
   (`ProbabilityTheory.normanFlow_mem_of_mem`, `ProbabilityTheory.normanFlow_mem_of_euler_mem`):
   invariance $\varphi(t, x) \in I$ for all $t \ge 0$ and $x \in I$ whenever
   $\mathrm{dist}(y + h w(y), I) \le C_0 h^2$ for small $h > 0$, proved by subdividing $[0, t]$
   into $N$ equal steps and letting $N \to \infty$.

## Main declarations

* `ProbabilityTheory.lipschitzWith_comp_hilbertProjection`: composition with
  `GameTheory.hilbertProjection` preserves the Lipschitz constant on $I$.
* `ProbabilityTheory.normanFlow`: global flow of $w \circ \Pi_I$ on $E$.
* `ProbabilityTheory.normanFlow_zero`, `ProbabilityTheory.normanFlow_add`: flow group laws.
* `ProbabilityTheory.hasDerivAt_normanFlow`, `ProbabilityTheory.normanFlow_eq_add_integral`,
  `ProbabilityTheory.normanFlow_sub_eq_integral`, `ProbabilityTheory.eq_normanFlow_of_mem_I`: ODE
  characterization and uniqueness on $I$.
* `ProbabilityTheory.normanFlow_mem_of_mem`, `ProbabilityTheory.normanFlow_mem_of_euler_mem`:
  positive invariance of $I$ under `normanFlow`.

## References

* Johann Bauer, Sheldon West, Eduardo Alonso, Mark Broom, *Mutation-Bias Learning in Games*,
  arXiv:2405.18190 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal

namespace ProbabilityTheory

section NormanFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Composition of a `LipschitzOnWith` field on $I$ with the Hilbert nearest-point projection onto
$I$ is globally Lipschitz on $E$ with the same constant. -/
theorem lipschitzWith_comp_hilbertProjection (I : Set E) (hI_ne : I.Nonempty)
    (hI_closed : IsClosed I) (hI_conv : Convex ℝ I) {w : E → E} {B : ℝ≥0}
    (hw : LipschitzOnWith B w I) :
    LipschitzWith B (w ∘ GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv) := by
  have h1 : LipschitzWith 1 (GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv) :=
    GameTheory.lipschitzWith_one_hilbertProjection I hI_ne hI_closed.isComplete hI_conv
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  calc
    dist (w (GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv u))
        (w (GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv v))
        ≤ (B : ℝ) * dist (GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv u)
            (GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv v) :=
      hw.dist_le_mul _ (GameTheory.hilbertProjection_mem I hI_ne hI_closed.isComplete hI_conv u) _
        (GameTheory.hilbertProjection_mem I hI_ne hI_closed.isComplete hI_conv v)
    _ ≤ (B : ℝ) * ((1 : ℝ) * dist u v) := by
      gcongr
      simpa using h1.dist_le_mul u v
    _ = (B : ℝ) * dist u v := by ring

/-- Global flow of the projected vector field $w \circ \Pi_I$ on $E$, agreeing with the ODE
$\gamma' = w \circ \gamma$ inside $I$. -/
def normanFlow (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I)
    (hI_conv : Convex ℝ I) (w : E → E) (hw : ∃ B : ℝ≥0, LipschitzOnWith B w I) :
    ℝ → E → E :=
  TauCeti.flowOfLipschitz (w ∘ GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv)
    (lipschitzWith_comp_hilbertProjection I hI_ne hI_closed hI_conv hw.choose_spec)

/-- At time $0$, `normanFlow` is the identity map. -/
@[simp]
theorem normanFlow_zero (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I)
    (hI_conv : Convex ℝ I) (w : E → E) (hw : ∃ B : ℝ≥0, LipschitzOnWith B w I) (x : E) :
    normanFlow I hI_ne hI_closed hI_conv w hw 0 x = x := by
  simp [normanFlow]

/-- Semigroup/group law for `normanFlow`: advancing by $t_1 + t_2$ equals advancing by $t_2$
followed by $t_1$. -/
@[simp]
theorem normanFlow_add (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I)
    (hI_conv : Convex ℝ I) (w : E → E) (hw : ∃ B : ℝ≥0, LipschitzOnWith B w I)
    (t₁ t₂ : ℝ) (x : E) :
    normanFlow I hI_ne hI_closed hI_conv w hw (t₁ + t₂) x =
      normanFlow I hI_ne hI_closed hI_conv w hw t₁
        (normanFlow I hI_ne hI_closed hI_conv w hw t₂ x) := by
  rw [normanFlow]
  exact (TauCeti.flowOfLipschitz
    (w ∘ GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv)
    (lipschitzWith_comp_hilbertProjection I hI_ne hI_closed hI_conv hw.choose_spec)).map_add'
      t₁ t₂ x

/-- Independence of `normanFlow` from the choice of `LipschitzOnWith` witness. -/
theorem normanFlow_congr (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I)
    (hI_conv : Convex ℝ I) (w : E → E) (hw hw' : ∃ B : ℝ≥0, LipschitzOnWith B w I) :
    normanFlow I hI_ne hI_closed hI_conv w hw = normanFlow I hI_ne hI_closed hI_conv w hw' := by
  have hflow := TauCeti.flowOfLipschitz_congr
    (lipschitzWith_comp_hilbertProjection I hI_ne hI_closed hI_conv hw.choose_spec)
    (lipschitzWith_comp_hilbertProjection I hI_ne hI_closed hI_conv hw'.choose_spec)
  funext t x
  exact congrFun (congrArg (fun φ : Flow ℝ E ↦ φ t) hflow) x

/-- Joint continuity of `normanFlow` on $\mathbb{R} \times E$. -/
theorem continuous_normanFlow (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I)
    (hI_conv : Convex ℝ I) (w : E → E) (hw : ∃ B : ℝ≥0, LipschitzOnWith B w I) :
    Continuous (Function.uncurry (normanFlow I hI_ne hI_closed hI_conv w hw)) := by
  change Continuous fun p : ℝ × E ↦ normanFlow I hI_ne hI_closed hI_conv w hw p.1 p.2
  simp only [normanFlow]
  exact (TauCeti.flowOfLipschitz
    (w ∘ GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv)
    (lipschitzWith_comp_hilbertProjection I hI_ne hI_closed hI_conv hw.choose_spec)).continuous
      continuous_fst continuous_snd

/-- Continuity of a trajectory $t \mapsto \varphi(t, x)$ of `normanFlow`. -/
theorem continuous_normanFlow_apply (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I)
    (hI_conv : Convex ℝ I) (w : E → E) (hw : ∃ B : ℝ≥0, LipschitzOnWith B w I) (x : E) :
    Continuous (fun t ↦ normanFlow I hI_ne hI_closed hI_conv w hw t x) :=
  (continuous_normanFlow I hI_ne hI_closed hI_conv w hw).comp
    (continuous_id.prodMk continuous_const)

/-- `normanFlow` satisfies the projected ODE $\partial_t \varphi(t, x) = w(\Pi_I(\varphi(t, x)))$
everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_normanFlow_proj (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I)
    (hI_conv : Convex ℝ I) (w : E → E) (hw : ∃ B : ℝ≥0, LipschitzOnWith B w I)
    (x : E) (t : ℝ) :
    HasDerivAt (fun s ↦ normanFlow I hI_ne hI_closed hI_conv w hw s x)
      (w (GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv
        (normanFlow I hI_ne hI_closed hI_conv w hw t x))) t :=
  TauCeti.hasDerivAt_flowOfLipschitz _ x t

/-- Whenever $\varphi(t, x) \in I$, `normanFlow` satisfies the unprojected ODE
$\partial_t \varphi(t, x) = w(\varphi(t, x))$. -/
theorem hasDerivAt_normanFlow (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I)
    (hI_conv : Convex ℝ I) (w : E → E) (hw : ∃ B : ℝ≥0, LipschitzOnWith B w I)
    {x : E} {t : ℝ} (ht : normanFlow I hI_ne hI_closed hI_conv w hw t x ∈ I) :
    HasDerivAt (fun s ↦ normanFlow I hI_ne hI_closed hI_conv w hw s x)
      (w (normanFlow I hI_ne hI_closed hI_conv w hw t x)) t := by
  have h := hasDerivAt_normanFlow_proj I hI_ne hI_closed hI_conv w hw x t
  rwa [GameTheory.hilbertProjection_eq_self hI_ne hI_closed.isComplete hI_conv ht] at h

/-- Integral equation for `normanFlow` from time $0$ to time $t$. -/
theorem normanFlow_eq_add_integral (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I)
    (hI_conv : Convex ℝ I) (w : E → E) (hw : ∃ B : ℝ≥0, LipschitzOnWith B w I)
    (x : E) (t : ℝ) :
    normanFlow I hI_ne hI_closed hI_conv w hw t x =
      x + ∫ τ in (0 : ℝ)..t, w (GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv
        (normanFlow I hI_ne hI_closed hI_conv w hw τ x)) :=
  TauCeti.flowOfLipschitz_eq_add_integral _ x t

/-- Integral difference formula $\varphi(b, x) - \varphi(a, x) = \int_a^b w(\Pi_I(\varphi(\tau,
x)))\,d\tau$ for `normanFlow`. -/
theorem normanFlow_sub_eq_integral (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I)
    (hI_conv : Convex ℝ I) (w : E → E) (hw : ∃ B : ℝ≥0, LipschitzOnWith B w I)
    (x : E) (a b : ℝ) :
    normanFlow I hI_ne hI_closed hI_conv w hw b x -
        normanFlow I hI_ne hI_closed hI_conv w hw a x =
      ∫ τ in a..b, w (GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv
        (normanFlow I hI_ne hI_closed hI_conv w hw τ x)) := by
  have hderiv : ∀ τ ∈ uIcc a b,
      HasDerivAt (fun s ↦ normanFlow I hI_ne hI_closed hI_conv w hw s x)
        (w (GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv
          (normanFlow I hI_ne hI_closed hI_conv w hw τ x))) τ :=
    fun τ _ ↦ hasDerivAt_normanFlow_proj I hI_ne hI_closed hI_conv w hw x τ
  have hcont : Continuous fun τ ↦ w
      (GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv
        (normanFlow I hI_ne hI_closed hI_conv w hw τ x)) := by
    have hlip := lipschitzWith_comp_hilbertProjection I hI_ne hI_closed hI_conv hw.choose_spec
    exact hlip.continuous.comp (continuous_normanFlow_apply I hI_ne hI_closed hI_conv w hw x)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)).symm

/-- Spatial Lipschitz growth bound $e^{B|t|}$ for `normanFlow` at time $t$. -/
theorem lipschitzWith_normanFlow (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I)
    (hI_conv : Convex ℝ I) (w : E → E) {B : ℝ≥0} (hwB : LipschitzOnWith B w I) (t : ℝ) :
    LipschitzWith (Real.exp ((B : ℝ) * |t|)).toNNReal
      (normanFlow I hI_ne hI_closed hI_conv w ⟨B, hwB⟩ t) := by
  let hw : ∃ B₀ : ℝ≥0, LipschitzOnWith B₀ w I := ⟨B, hwB⟩
  have hcongr : (TauCeti.flowOfLipschitz
      (w ∘ GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv)
      (lipschitzWith_comp_hilbertProjection I hI_ne hI_closed hI_conv hw.choose_spec)) =
      TauCeti.flowOfLipschitz
        (w ∘ GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv)
        (lipschitzWith_comp_hilbertProjection I hI_ne hI_closed hI_conv hwB) :=
    TauCeti.flowOfLipschitz_congr _ _
  have hfun : normanFlow I hI_ne hI_closed hI_conv w hw t =
      (TauCeti.flowOfLipschitz
        (w ∘ GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv)
        (lipschitzWith_comp_hilbertProjection I hI_ne hI_closed hI_conv hwB) : ℝ → E → E) t := by
    rw [normanFlow]
    exact congrArg (fun φ : Flow ℝ E ↦ φ t) hcongr
  rw [hfun]
  exact TauCeti.lipschitzWith_flowOfLipschitz
    (lipschitzWith_comp_hilbertProjection I hI_ne hI_closed hI_conv hwB) t

/-- Uniqueness for integral curves inside $I$: any integral curve $\gamma$ of $w$ staying in $I$
along $[0, t]$ coincides with `normanFlow` at time $t$. -/
theorem eq_normanFlow_of_mem_I (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I)
    (hI_conv : Convex ℝ I) (w : E → E) (hw : ∃ B : ℝ≥0, LipschitzOnWith B w I)
    {γ : ℝ → E} {s : Set ℝ} (hγ : IsIntegralCurveOn γ (fun _ y ↦ w y) s) {t : ℝ}
    (hst : uIcc 0 t ⊆ s) (hmem : ∀ τ ∈ uIcc 0 t, γ τ ∈ I) :
    γ t = normanFlow I hI_ne hI_closed hI_conv w hw t (γ 0) := by
  have hγ' : IsIntegralCurveOn γ
      (fun _ y ↦ w (GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv y))
      (uIcc 0 t) := by
    intro τ hτ
    have hproj : GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv (γ τ) = γ τ :=
      GameTheory.hilbertProjection_eq_self hI_ne hI_closed.isComplete hI_conv (hmem τ hτ)
    simpa [hproj] using (hγ τ (hst hτ)).mono hst
  exact TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn
    (lipschitzWith_comp_hilbertProjection I hI_ne hI_closed hI_conv hw.choose_spec) hγ' le_rfl

private theorem dist_eq_infDist_hilbertProjection (I : Set E) (hI_ne : I.Nonempty)
    (hI_closed : IsClosed I) (hI_conv : Convex ℝ I) (u : E) :
    dist u (GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv u) =
      Metric.infDist u I := by
  rw [dist_eq_norm, GameTheory.norm_sub_hilbertProjection_eq_iInf, Metric.infDist_eq_iInf]
  exact iInf_congr fun y ↦ (dist_eq_norm u y.val).symm

/-- Positive invariance of $I$ under `normanFlow` when $w$ satisfies a quadratic subtangential
Euler approximation $\mathrm{dist}(y + h w(y), I) \le C_0 h^2$ on $I$, proved by subdividing
$[0, t]$ into $N$ equal steps. -/
theorem normanFlow_mem_of_mem (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I)
    (hI_conv : Convex ℝ I) (w : E → E) (hw : ∃ B : ℝ≥0, LipschitzOnWith B w I)
    (hsubtan : ∃ C₀ ≥ 0, ∃ h₀ > 0, ∀ y ∈ I, ∀ h ∈ Ioo 0 h₀,
      Metric.infDist (y + h • w y) I ≤ C₀ * h ^ 2)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ I) :
    normanFlow I hI_ne hI_closed hI_conv w hw t x ∈ I := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa using hx
  obtain ⟨B, hwB⟩ := hw
  obtain ⟨C₀, hC₀, h₀, hh₀, hsub⟩ := hsubtan
  let projI : E → E := GameTheory.hilbertProjection I hI_ne hI_closed.isComplete hI_conv
  let φ : ℝ → E := fun τ ↦ normanFlow I hI_ne hI_closed hI_conv w ⟨B, hwB⟩ τ x
  let ψ : ℝ → ℝ := fun τ ↦ Metric.infDist (φ τ) I
  have hlip : LipschitzWith B (w ∘ projI) :=
    lipschitzWith_comp_hilbertProjection I hI_ne hI_closed hI_conv hwB
  have hcont_vf : Continuous fun τ ↦ w (projI (φ τ)) :=
    hlip.continuous.comp (continuous_normanFlow_apply I hI_ne hI_closed hI_conv w ⟨B, hwB⟩ x)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_vf.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM_bdd : ∀ τ ∈ Icc 0 t, ‖w (projI (φ τ))‖ ≤ M :=
    fun τ hτ ↦ (hM₀ τ hτ).trans (le_max_left _ _)
  let C : ℝ := C₀ + (B : ℝ) * M
  have hC_nonneg : 0 ≤ C := by positivity
  have hstep : ∀ s h : ℝ, 0 ≤ s → 0 < h → h < h₀ → s + h ≤ t →
      ψ (s + h) ≤ ψ s + C * h ^ 2 := by
    intro s h hs hh_pos hh_lt hsh_le
    have hdiff_sub : ∀ τ ∈ Icc s (s + h), ‖φ τ - φ s‖ ≤ M * h := by
      intro τ hτ
      rw [normanFlow_sub_eq_integral]
      have hsub_Icc : uIcc s τ ⊆ Icc 0 t := by
        rw [uIcc_of_le hτ.1]
        intro u hu
        exact ⟨hs.trans hu.1, (hu.2.trans hτ.2).trans hsh_le⟩
      have hle_M : ∀ u ∈ uIoc s τ, ‖w (projI (φ u))‖ ≤ M :=
        fun u hu ↦ hM_bdd u (hsub_Icc (uIoc_subset_uIcc hu))
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle_M
      have hlen : |τ - s| ≤ h := by
        rw [abs_of_nonneg (sub_nonneg.2 hτ.1)]
        linarith [hτ.2]
      exact hint.trans (mul_le_mul_of_nonneg_left hlen hM_nonneg)
    have hvf_diff : ∀ τ ∈ uIoc s (s + h),
        ‖w (projI (φ τ)) - w (projI (φ s))‖ ≤ (B : ℝ) * M * h := by
      intro τ hτ
      have hτ' : τ ∈ Icc s (s + h) := by
        have := uIoc_subset_uIcc hτ
        rwa [uIcc_of_le (by linarith)] at this
      have h1 : ‖w (projI (φ τ)) - w (projI (φ s))‖ ≤ (B : ℝ) * ‖φ τ - φ s‖ := by
        simpa [dist_eq_norm] using hlip.dist_le_mul (φ τ) (φ s)
      exact h1.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hdiff_sub τ hτ') B.coe_nonneg)
    have heuler : ‖φ (s + h) - (φ s + h • w (projI (φ s)))‖ ≤ (B : ℝ) * M * h ^ 2 := by
      let v₀ := w (projI (φ s))
      have hint_eq : φ (s + h) - (φ s + h • v₀) =
          ∫ τ in s..(s + h), (w (projI (φ τ)) - v₀) := by
        have h1 : φ (s + h) - φ s = ∫ τ in s..(s + h), w (projI (φ τ)) :=
          normanFlow_sub_eq_integral I hI_ne hI_closed hI_conv w ⟨B, hwB⟩ x s (s + h)
        have h2 : h • v₀ = ∫ _ in s..(s + h), v₀ := by
          simp [intervalIntegral.integral_const]
        rw [show φ (s + h) - (φ s + h • v₀) = (φ (s + h) - φ s) - h • v₀ by abel, h1, h2,
          ← intervalIntegral.integral_sub (hcont_vf.intervalIntegrable _ _)
            intervalIntegrable_const]
      rw [hint_eq]
      have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hvf_diff
      have hlen : |(s + h) - s| = h := by
        rw [add_sub_cancel_left, abs_of_pos hh_pos]
      rw [hlen] at hbound
      exact hbound.trans_eq (by ring)
    set p := projI (φ s)
    have hp_mem : p ∈ I := GameTheory.hilbertProjection_mem I hI_ne hI_closed.isComplete hI_conv _
    set q := projI (p + h • w p)
    have hq_mem : q ∈ I := GameTheory.hilbertProjection_mem I hI_ne hI_closed.isComplete hI_conv _
    have hq_dist : dist (p + h • w p) q ≤ C₀ * h ^ 2 := by
      rw [dist_eq_infDist_hilbertProjection I hI_ne hI_closed hI_conv]
      exact hsub p hp_mem h ⟨hh_pos, hh_lt⟩
    have hp_dist : dist (φ s) p = ψ s :=
      dist_eq_infDist_hilbertProjection I hI_ne hI_closed hI_conv (φ s)
    calc
      ψ (s + h) ≤ dist (φ (s + h)) q := Metric.infDist_le_dist_of_mem hq_mem
      _ ≤ dist (φ (s + h)) (φ s + h • w p) + dist (φ s + h • w p) q := dist_triangle _ _ _
      _ ≤ (B : ℝ) * M * h ^ 2 + ‖(φ s - p) + (p + h • w p - q)‖ := by
          refine add_le_add (by simpa [dist_eq_norm] using heuler) ?_
          rw [dist_eq_norm]
          exact le_of_eq (congrArg norm (by abel))
      _ ≤ (B : ℝ) * M * h ^ 2 + (dist (φ s) p + dist (p + h • w p) q) := by
          gcongr
          simpa [dist_eq_norm] using norm_add_le (φ s - p) (p + h • w p - q)
      _ ≤ (B : ℝ) * M * h ^ 2 + (ψ s + C₀ * h ^ 2) := by
          rw [hp_dist]
          gcongr
      _ = ψ s + C * h ^ 2 := by
          dsimp [C]
          ring
  have hstep_N : ∀ N : ℕ, 0 < N → t / (N : ℝ) < h₀ →
      ψ t ≤ C * t ^ 2 / (N : ℝ) := by
    intro N hN_pos hN_lt
    let h : ℝ := t / (N : ℝ)
    have hh_pos : 0 < h := div_pos ht_pos (Nat.cast_pos.2 hN_pos)
    have hwalk : ∀ k : ℕ, k ≤ N → ψ ((k : ℝ) * h) ≤ (k : ℝ) * (C * h ^ 2) := by
      intro k hk
      induction k with
      | zero =>
        have hψ0 : ψ 0 = 0 := by
          simp only [ψ, φ, normanFlow_zero]
          exact Metric.infDist_zero_of_mem hx
        simpa using hψ0.le
      | succ k ih =>
        have hk_le : k ≤ N := Nat.le_of_succ_le hk
        have hih := ih hk_le
        have hsh : (k : ℝ) * h + h ≤ t := by
          have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
          calc
            (k : ℝ) * h + h = ((k : ℝ) + 1) * (t / (N : ℝ)) := by ring
            _ ≤ (N : ℝ) * (t / (N : ℝ)) := mul_le_mul_of_nonneg_right hk1 hh_pos.le
            _ = t := mul_div_cancel₀ t (Nat.cast_ne_zero.2 hN_pos.ne')
        have hs_nonneg : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
        have hloc := hstep ((k : ℝ) * h) h hs_nonneg hh_pos hN_lt hsh
        have hcast : (((k + 1 : ℕ) : ℝ) * h) = (k : ℝ) * h + h := by
          push_cast
          ring
        rw [hcast]
        push_cast
        linarith
    have hN := hwalk N le_rfl
    have hNt : (N : ℝ) * h = t := mul_div_cancel₀ t (Nat.cast_ne_zero.2 hN_pos.ne')
    rw [hNt] at hN
    refine hN.trans_eq ?_
    dsimp [h]
    field_simp
  have h_ev : ∀ᶠ N : ℕ in atTop, ψ t ≤ C * t ^ 2 / (N : ℝ) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (div_pos hh₀ ht_pos)
    rw [eventually_atTop]
    refine ⟨N₀ + 1, fun N hN ↦ hstep_N N (by omega) ?_⟩
    have hN1 : (N₀ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
    have hdiv1 : (1 : ℝ) / ((N : ℝ)) ≤ 1 / ((N₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hN1
    have hmul := mul_le_mul_of_nonneg_left hdiv1 ht_pos.le
    calc
      t / (N : ℝ) = t * (1 / (N : ℝ)) := div_eq_mul_one_div t _
      _ ≤ t * (1 / ((N₀ : ℝ) + 1)) := hmul
      _ < t * (h₀ / t) := mul_lt_mul_of_pos_left hN₀ ht_pos
      _ = h₀ := mul_div_cancel₀ h₀ ht_pos.ne'
  have h_tend : Tendsto (fun N : ℕ ↦ C * t ^ 2 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hψ_le : ψ t ≤ 0 := ge_of_tendsto h_tend h_ev
  exact (hI_closed.mem_iff_infDist_zero hI_ne).2 (le_antisymm hψ_le Metric.infDist_nonneg)

/-- Corollary of `normanFlow_mem_of_mem` when the Euler step $y + h w(y)$ lies strictly in $I$
for small $h > 0$. -/
theorem normanFlow_mem_of_euler_mem (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I)
    (hI_conv : Convex ℝ I) (w : E → E) (hw : ∃ B : ℝ≥0, LipschitzOnWith B w I)
    (heuler : ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ y ∈ I, ∀ h ∈ Ioo 0 h₀, y + h • w y ∈ I)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ I) :
    normanFlow I hI_ne hI_closed hI_conv w hw t x ∈ I := by
  obtain ⟨h₀, hh₀, hmem⟩ := heuler
  refine normanFlow_mem_of_mem I hI_ne hI_closed hI_conv w hw
    ⟨0, le_rfl, h₀, hh₀, fun y hy h hh ↦ ?_⟩ ht hx
  rw [Metric.infDist_zero_of_mem (hmem y hy h hh), zero_mul]

end NormanFlow

end ProbabilityTheory
