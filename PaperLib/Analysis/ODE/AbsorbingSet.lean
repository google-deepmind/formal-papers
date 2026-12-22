module

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# Norm-Coercive Lyapunov Functions, Global Boundedness, and Compact Absorbing Sets

Reusable continuous-time Lyapunov theory on real normed, Banach, Hilbert, and proper spaces,
establishing global boundedness of dissipative trajectories and existence of compact absorbing
sets via norm-coercive Fréchet-differentiable Lyapunov functionals:

1. **Norm-coercive real functions (`ODE.IsCoercive`)**: `Filter.Tendsto v (Bornology.cobounded E)
   Filter.atTop` on any `NormedAddCommGroup E` (valid in both finite-dimensional and
   infinite-dimensional spaces), with `_def`/`_iff` characterizations, norm-threshold equivalence,
   algebraic closure under domination, sums, constant shifts, positive scaling, and compositions
   with antilipschitz maps and continuous linear equivalences, sublevel boundedness and compactness,
   and global minimum attainment on proper spaces.
2. **Gradient–Fréchet inner bridge and non-increasing Lyapunov confinement**: the identity
   `⟪w, ∇ v x⟫_ℝ = v' w` for `HasFDerivAt v v' x`, chain rule along local and global forward ODE
   solutions, trajectory-level non-increasing Lyapunov bounds and uniform time-boundedness without
   Lipschitz or properness assumptions, and existence/uniqueness of uniformly bounded global forward
   solutions for locally Lipschitz vector fields on proper inner product spaces.
3. **Compact absorbing sets (`ODE.IsAbsorbingSet`) and Lyapunov absorbing theorem**: compact
   attractivity of all global forward trajectories in `Metric.infDist`, nearest-point attainment on
   nonempty compact sets, exponential Grönwall sublevel decay
   `v (x t) ≤ b + (v x₀ - b) * exp (-t / α)`, sublevel nonemptiness without sign restriction on
   `b`, compact-contradiction convergence `Metric.infDist (x t) {z | v z ≤ b} → 0`, full
   `ODE.IsAbsorbingSet` theorem via compact trapping in `{z | v z ≤ max (v x₀) b}`, and
   nonnegative Lyapunov normalization by subtracting the global minimum.
4. **Nontrivial, infinite-dimensional, and sharpness witnesses**: active witness `f(x) = -x` with
   `{0}` absorbing set on proper inner product spaces and `ℝ²`, infinite-dimensional `ℓ²(ℕ)`
   coercive confinement witness, antilipschitz quadratic coercivity witness, and sharpness
   counterexamples `f(x) = x` and `f(x) = 0`.

All results are proved in Lean with standard axioms.

## Main declarations

* `ODE.IsCoercive`, `ODE.isCoercive_def`, `ODE.isCoercive_iff`,
  `ODE.isCoercive_iff_forall_exists_norm_le`, `ODE.isCoercive_iff_forall_exists_norm_lt`,
  `ODE.IsCoercive.of_le`, `ODE.IsCoercive.comp_tendsto`, `ODE.IsCoercive.add`,
  `ODE.IsCoercive.add_of_bddBelow`, `ODE.IsCoercive.add_const`, `ODE.IsCoercive.sub_const`,
  `ODE.IsCoercive.const_smul`, `ODE.IsCoercive.comp_antilipschitz`,
  `ODE.IsCoercive.comp_continuousLinearEquiv`, `ODE.isCoercive_norm`, `ODE.isCoercive_norm_sq`,
  `ODE.isCoercive_norm_sq_add_const_of_antilipschitz`,
  `ODE.isCoercive_norm_sq_add_const_of_continuousLinearEquiv`, `ODE.IsCoercive.isBounded_sublevel`,
  `ODE.IsCoercive.isCompact_sublevel`, `ODE.IsCoercive.exists_isMinOn_univ`.
* `ODE.inner_gradient_eq_fderiv_apply`, `ODE.gradient_inner_eq_fderiv_apply`,
  `ODE.hasDerivWithinAt_comp_localForwardODESol`, `ODE.hasDerivWithinAt_comp_globalForwardODESol`,
  `ODE.antitoneOn_comp_of_isGlobalForwardODESol_dissipative`,
  `ODE.lyapunov_le_init_of_isGlobalForwardODESol`, `ODE.isBounded_range_of_lyapunov_sublevel`,
  `ODE.isBounded_range_of_isGlobalForwardODESol_of_coercive_dissipative`,
  `ODE.existsUnique_globalForwardODESol_of_coercive_dissipative`.
* `ODE.IsAbsorbingSet`, `ODE.isAbsorbingSet_def`, `ODE.isAbsorbingSet_iff`,
  `ODE.exists_mem_dist_eq_infDist_of_isCompact_nonempty`,
  `ODE.lyapunov_exp_decay_of_isLocalForwardODESol`,
  `ODE.lyapunov_exp_decay_of_isGlobalForwardODESol`,
  `ODE.nonempty_sublevel_of_coercive_dissipative`,
  `ODE.tendsto_infDist_sublevel_zero_of_isGlobalForwardODESol`,
  `ODE.existsUnique_globalForwardODESol_of_coercive_exp_dissipative`,
  `ODE.isAbsorbingSet_sublevel_of_lyapunov`, `ODE.exists_nonneg_lyapunov_of_coercive`,
  `ODE.exists_nonneg_lyapunov_dissipative_shift`.
* `ODE.isAbsorbingSet_neg_id_singleton_zero`, `ODE.isAbsorbingSet_neg_id_finTwo_witness`,
  `ODE.isCoercive_and_bounded_neg_id_lpTwo_witness`, `ODE.isCoercive_two_smul_add_const_witness`,
  `ODE.not_exists_isAbsorbingSet_id_real`, `ODE.not_coercive_dissipative_id_real`,
  `ODE.not_exists_isAbsorbingSet_zero_real`.

## References

* Albert Alcalde, Giovanni Fantuzzi, *Data-driven discovery of polynomial ODEs with provably
  bounded solutions*, arXiv:2604.26933 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function Metric Set
open scoped Gradient InnerProductSpace NNReal Topology

namespace ODE

/-! ## 1. Norm-Coercive Real Functions -/

section CoerciveDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- A function `v : E → ℝ` on a normed additive commutative group is **norm-coercive** if
`v x → +∞` along the cobounded filter `Bornology.cobounded E` (equivalently, `‖x‖ → +∞`). This
notion is valid in both finite-dimensional and infinite-dimensional normed spaces. -/
def IsCoercive (v : E → ℝ) : Prop :=
  Tendsto v (cobounded E) atTop

/-- Defining equality for `ODE.IsCoercive`. -/
theorem isCoercive_def (v : E → ℝ) :
    IsCoercive v = Tendsto v (cobounded E) atTop := rfl

/-- Characterization of `ODE.IsCoercive`. -/
@[simp, grind =]
theorem isCoercive_iff {v : E → ℝ} :
    IsCoercive v ↔ Tendsto v (cobounded E) atTop := Iff.rfl

/-- Threshold characterization of `ODE.IsCoercive` with nonstrict norm cutoff `R ≤ ‖x‖`. -/
theorem isCoercive_iff_forall_exists_norm_le {v : E → ℝ} :
    IsCoercive v ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ v x := by
  rw [isCoercive_iff, Filter.tendsto_atTop]
  refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
  · obtain ⟨R, _, hR⟩ := (Filter.hasBasis_cobounded_norm (E := E)).eventually_iff.mp (h M)
    exact ⟨R, fun x hx ↦ hR hx⟩
  · obtain ⟨R, hR⟩ := h M
    exact (Filter.hasBasis_cobounded_norm (E := E)).eventually_iff.mpr
      ⟨R, trivial, fun _ hx ↦ hR _ hx⟩

/-- Threshold characterization of `ODE.IsCoercive` with strict norm cutoff `R < ‖x‖`. -/
theorem isCoercive_iff_forall_exists_norm_lt {v : E → ℝ} :
    IsCoercive v ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R < ‖x‖ → M ≤ v x := by
  rw [isCoercive_iff_forall_exists_norm_le]
  refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
  · obtain ⟨R, hR⟩ := h M
    exact ⟨R, fun x hx ↦ hR x hx.le⟩
  · obtain ⟨R, hR⟩ := h M
    exact ⟨R + 1, fun x hx ↦ hR x (lt_of_lt_of_le (lt_add_one R) hx)⟩

end CoerciveDefs

section CoerciveAlgebra

variable {E F : Type*} [NormedAddCommGroup E]

/-- Monotonicity of `ODE.IsCoercive` under pointwise domination `u ≤ v`. -/
theorem IsCoercive.of_le {u v : E → ℝ} (hu : IsCoercive u) (huv : ∀ x, u x ≤ v x) :
    IsCoercive v :=
  tendsto_atTop_mono huv hu

/-- Postcomposition of a norm-coercive function with `g : ℝ → ℝ` tending to `+∞` at `+∞` is
norm-coercive. -/
theorem IsCoercive.comp_tendsto {v : E → ℝ} {g : ℝ → ℝ} (hv : IsCoercive v)
    (hg : Tendsto g atTop atTop) : IsCoercive (g ∘ v) :=
  hg.comp hv

/-- The sum of two norm-coercive functions is norm-coercive. -/
theorem IsCoercive.add {u v : E → ℝ} (hu : IsCoercive u) (hv : IsCoercive v) :
    IsCoercive (fun x ↦ u x + v x) :=
  Filter.tendsto_atTop.mpr fun M ↦ by
    filter_upwards [(isCoercive_iff.mp hu).eventually_ge_atTop M,
      (isCoercive_iff.mp hv).eventually_ge_atTop 0] with x hx1 hx2
    linarith

/-- Adding a globally bounded-below perturbation preserves `ODE.IsCoercive`. -/
theorem IsCoercive.add_of_bddBelow {u v : E → ℝ} (hu : IsCoercive u) (hv : ∃ C : ℝ, ∀ x, C ≤ v x) :
    IsCoercive (fun x ↦ u x + v x) := by
  obtain ⟨C, hC⟩ := hv
  exact IsCoercive.of_le ((isCoercive_iff.mp hu).atTop_add tendsto_const_nhds)
    fun x ↦ add_le_add_right (hC x) (u x)

/-- Adding a constant preserves `ODE.IsCoercive`. -/
theorem IsCoercive.add_const {v : E → ℝ} (hv : IsCoercive v) (c : ℝ) :
    IsCoercive (fun x ↦ v x + c) :=
  (isCoercive_iff.mp hv).atTop_add tendsto_const_nhds

/-- Subtracting a constant preserves `ODE.IsCoercive`. -/
theorem IsCoercive.sub_const {v : E → ℝ} (hv : IsCoercive v) (c : ℝ) :
    IsCoercive (fun x ↦ v x - c) := by
  simpa only [sub_eq_add_neg] using hv.add_const (-c)

/-- Positive scalar multiplication preserves `ODE.IsCoercive`. -/
theorem IsCoercive.const_smul {v : E → ℝ} (hv : IsCoercive v) {c : ℝ} (hc : 0 < c) :
    IsCoercive (fun x ↦ c * v x) :=
  hv.const_mul_atTop hc

/-- Pullback of a norm-coercive function along an antilipschitz map is norm-coercive. -/
theorem IsCoercive.comp_antilipschitz [NormedAddCommGroup F] {Φ : E → F} {K : ℝ≥0}
    (hΦ : AntilipschitzWith K Φ) {v : F → ℝ} (hv : IsCoercive v) :
    IsCoercive (fun x ↦ v (Φ x)) :=
  hv.comp hΦ.tendsto_cobounded

/-- Pullback of a norm-coercive function along a continuous linear equivalence is
norm-coercive. -/
theorem IsCoercive.comp_continuousLinearEquiv [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : F → ℝ} (hv : IsCoercive v) (e : E ≃L[ℝ] F) :
    IsCoercive (fun x ↦ v (e x)) :=
  hv.comp_antilipschitz e.antilipschitzWith

/-- The norm `x ↦ ‖x‖` is norm-coercive on any normed additive commutative group. -/
theorem isCoercive_norm : IsCoercive (fun x : E ↦ ‖x‖) :=
  tendsto_norm_cobounded_atTop

/-- The squared norm `x ↦ ‖x‖ ^ 2` is norm-coercive on any normed additive commutative group. -/
theorem isCoercive_norm_sq : IsCoercive (fun x : E ↦ ‖x‖ ^ 2) :=
  isCoercive_norm.comp_tendsto (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))

/-- The shifted squared norm `x ↦ ‖x - x₀‖ ^ 2` is norm-coercive. -/
theorem isCoercive_norm_sq_sub (x₀ : E) : IsCoercive (fun x : E ↦ ‖x - x₀‖ ^ 2) :=
  isCoercive_norm_sq.comp_antilipschitz
    ((antilipschitzWith_iff_le_mul_dist (K := 1)).mpr fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_sub_right])

/-- For any antilipschitz map `Λ : E → F` and shift `μ : F`, the quadratic functional
`x ↦ ‖Λ x + μ‖ ^ 2` is norm-coercive. -/
theorem isCoercive_norm_sq_add_const_of_antilipschitz [NormedAddCommGroup F] {Λ : E → F} {K : ℝ≥0}
    (hΛ : AntilipschitzWith K Λ) (μ : F) :
    IsCoercive (fun x ↦ ‖Λ x + μ‖ ^ 2) := by
  have hshift : AntilipschitzWith K (fun x ↦ Λ x + μ) :=
    antilipschitzWith_iff_le_mul_dist.mpr fun x y ↦ by
      simpa only [dist_add_right] using hΛ.le_mul_dist x y
  exact isCoercive_norm_sq.comp_antilipschitz hshift

/-- For any continuous linear equivalence `Λ : E ≃L[ℝ] F` and shift `μ : F`, the quadratic
functional `x ↦ ‖Λ x + μ‖ ^ 2` is norm-coercive. -/
theorem isCoercive_norm_sq_add_const_of_continuousLinearEquiv [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Λ : E ≃L[ℝ] F) (μ : F) :
    IsCoercive (fun x ↦ ‖Λ x + μ‖ ^ 2) :=
  isCoercive_norm_sq_add_const_of_antilipschitz Λ.antilipschitzWith μ

end CoerciveAlgebra

section CoerciveSublevel

variable {E : Type*} [NormedAddCommGroup E]

/-- Every sublevel set `{x : E | v x ≤ c}` of a norm-coercive function is bounded, in arbitrary
(possibly infinite-dimensional) normed spaces. -/
theorem IsCoercive.isBounded_sublevel {v : E → ℝ} (hv : IsCoercive v) (c : ℝ) :
    IsBounded {x : E | v x ≤ c} := by
  obtain ⟨R, hR⟩ := isCoercive_iff_forall_exists_norm_lt.mp hv (c + 1)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨R, fun x hx ↦ ?_⟩
  by_contra hnot
  have hlt : R < ‖x‖ := not_le.mp hnot
  have := hR x hlt
  linarith [show v x ≤ c from hx]

/-- On a proper normed space, every sublevel set `{x : E | v x ≤ c}` of a continuous norm-coercive
function is compact. -/
theorem IsCoercive.isCompact_sublevel [ProperSpace E] {v : E → ℝ} (hv : IsCoercive v)
    (hcont : Continuous v) (c : ℝ) : IsCompact {x : E | v x ≤ c} :=
  isCompact_of_isClosed_isBounded (isClosed_le hcont continuous_const) (hv.isBounded_sublevel c)

/-- A continuous norm-coercive function on a proper normed space is bounded below. -/
theorem IsCoercive.bddBelow_range [ProperSpace E] {v : E → ℝ} (hv : IsCoercive v)
    (hcont : Continuous v) : BddBelow (Set.range v) := by
  have hcocomp : Tendsto v (cocompact E) atTop := cobounded_eq_cocompact (α := E) ▸ hv
  obtain ⟨x₀, hx₀⟩ := hcont.exists_forall_le hcocomp
  exact ⟨v x₀, by rintro _ ⟨y, rfl⟩; exact hx₀ y⟩

/-- **Minimum attainment for coercive continuous functions**: on a proper normed space, every
continuous norm-coercive function attains its global minimum on `Set.univ`. -/
theorem IsCoercive.exists_isMinOn_univ [ProperSpace E] {v : E → ℝ} (hv : IsCoercive v)
    (hcont : Continuous v) : ∃ x₀ : E, IsMinOn v univ x₀ := by
  have hcocomp : Tendsto v (cocompact E) atTop := cobounded_eq_cocompact (α := E) ▸ hv
  obtain ⟨x₀, hx₀⟩ := hcont.exists_forall_le hcocomp
  exact ⟨x₀, fun y _ ↦ hx₀ y⟩

end CoerciveSublevel

/-! ## 2. Gradient–Fréchet Inner Bridge and Global Lyapunov Boundedness -/

section GradientBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Bridge between the Hilbert-space gradient and the Fréchet derivative: if `HasFDerivAt v v' x`,
then `⟪w, ∇ v x⟫_ℝ = v' w` for every `w : E`. -/
theorem inner_gradient_eq_fderiv_apply {v : E → ℝ} {v' : E →L[ℝ] ℝ} {x : E}
    (hv : HasFDerivAt v v' x) (w : E) : ⟪w, ∇ v x⟫_ℝ = v' w := by
  rw [inner_gradient_right, hv.fderiv]; rfl

/-- Symmetric gradient–Fréchet bridge: if `HasFDerivAt v v' x`, then `⟪∇ v x, w⟫_ℝ = v' w`. -/
theorem gradient_inner_eq_fderiv_apply {v : E → ℝ} {v' : E →L[ℝ] ℝ} {x : E}
    (hv : HasFDerivAt v v' x) (w : E) : ⟪∇ v x, w⟫_ℝ = v' w := by
  rw [real_inner_comm]; exact inner_gradient_eq_fderiv_apply hv w

/-- Right-hand derivative chain rule along a local forward ODE solution in `Set.univ`: if `x` is
a local forward solution on `[0, T]` and `v` is Fréchet differentiable everywhere, then `v ∘ x`
has right-hand derivative `⟪f (x t), ∇ v (x t)⟫_ℝ` at every `t ∈ [0, T)`. -/
theorem hasDerivWithinAt_comp_localForwardODESol {f : E → E} {v : E → ℝ} {v' : E → E →L[ℝ] ℝ}
    {x₀ : E} {T : ℝ} {x : ℝ → E} (hx : IsLocalForwardODESol f univ x₀ T x)
    (hv : ∀ z, HasFDerivAt v (v' z) z) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (v ∘ x) ⟪f (x t), ∇ v (x t)⟫_ℝ (Ici t) t := by
  rw [inner_gradient_eq_fderiv_apply (hv (x t))]
  exact (hv (x t)).comp_hasDerivWithinAt t (hx.hasDerivWithinAt_Ici ht)

/-- Right-hand derivative chain rule along a global forward ODE solution in `Set.univ`: if `x` is
a global forward solution on `[0, ∞)` and `v` is Fréchet differentiable everywhere, then `v ∘ x`
has right-hand derivative `⟪f (x t), ∇ v (x t)⟫_ℝ` at every `t ≥ 0`. -/
theorem hasDerivWithinAt_comp_globalForwardODESol {f : E → E} {v : E → ℝ} {v' : E → E →L[ℝ] ℝ}
    {x₀ : E} {x : ℝ → E} (hx : IsGlobalForwardODESol f univ x₀ x)
    (hv : ∀ z, HasFDerivAt v (v' z) z) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt (v ∘ x) ⟪f (x t), ∇ v (x t)⟫_ℝ (Ici t) t := by
  rw [inner_gradient_eq_fderiv_apply (hv (x t))]
  exact (hv (x t)).comp_hasDerivWithinAt t (hx.hasDerivWithinAt_Ici ht)

end GradientBridge

section GlobalBoundedness

/-- Trajectory-level sublevel confinement implies uniform time-boundedness in any normed space
whenever `v` is norm-coercive. -/
theorem isBounded_range_of_lyapunov_sublevel {E : Type*} [NormedAddCommGroup E]
    {v : E → ℝ} {x : ℝ → E} {c : ℝ} (hcoerc : IsCoercive v)
    (hbound : ∀ t ≥ (0 : ℝ), v (x t) ≤ c) :
    IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} ↦ x t)) :=
  (hcoerc.isBounded_sublevel c).subset (by rintro _ ⟨t, rfl⟩; exact hbound t.val t.property)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Along any local forward ODE solution `x` on `[0, T]` under nonpositive Lyapunov dissipation
`0 ≤ -⟪f z, ∇ v z⟫_ℝ`, `v ∘ x` is antitone on `[0, T]` and `v (x t) ≤ v x₀`. -/
theorem antitoneOn_comp_of_isLocalForwardODESol_dissipative [CompleteSpace E] {f : E → E}
    {v : E → ℝ} {v' : E → E →L[ℝ] ℝ} {x₀ : E} {T : ℝ} {x : ℝ → E}
    (hx : IsLocalForwardODESol f univ x₀ T x) (hv : ∀ z, HasFDerivAt v (v' z) z)
    (hdiss : ∀ z, 0 ≤ -⟪f z, ∇ v z⟫_ℝ) :
    AntitoneOn (v ∘ x) (Icc 0 T) := by
  have hcont : Continuous v := continuous_iff_continuousAt.mpr fun z ↦ (hv z).continuousAt
  intro a ha b hb hab
  have hsub : Icc a b ⊆ Icc 0 T := fun _ hs ↦ ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
  have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hcont.comp_continuousOn (hx.continuousOn.mono hsub))
    (fun s hs ↦
      hasDerivWithinAt_comp_localForwardODESol hx hv ⟨ha.1.trans hs.1, hs.2.trans_le hb.2⟩)
    (fun s _ ↦ by simpa using hdiss (x s)) ⟨hab, le_rfl⟩
  simpa using hle

/-- Along any global forward ODE solution `x` on `[0, ∞)` under nonpositive Lyapunov dissipation
`0 ≤ -⟪f z, ∇ v z⟫_ℝ` (with no Lipschitz or properness assumption), `v ∘ x` is antitone on
`[0, ∞)`. -/
theorem antitoneOn_comp_of_isGlobalForwardODESol_dissipative [CompleteSpace E] {f : E → E}
    {v : E → ℝ} {v' : E → E →L[ℝ] ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsGlobalForwardODESol f univ x₀ x) (hv : ∀ z, HasFDerivAt v (v' z) z)
    (hdiss : ∀ z, 0 ≤ -⟪f z, ∇ v z⟫_ℝ) :
    AntitoneOn (v ∘ x) (Ici 0) := by
  have hcont : Continuous v := continuous_iff_continuousAt.mpr fun z ↦ (hv z).continuousAt
  have hVx_cont : ContinuousOn (v ∘ x) (Ici 0) := hcont.comp_continuousOn hx.continuousOn
  have hpair := antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier (B := v x₀ + 1) hVx_cont
    (fun s hs ↦ hasDerivWithinAt_comp_globalForwardODESol hx hv hs)
    (by simp [hx.apply_zero]) (fun s _ _ ↦ by linarith [hdiss (x s)])
  exact hpair.2

/-- **Non-increasing Lyapunov confinement along any global forward trajectory**: under
`0 ≤ -⟪f z, ∇ v z⟫_ℝ`, every global forward solution satisfies `v (x t) ≤ v x₀` for all `t ≥ 0`. -/
theorem lyapunov_le_init_of_isGlobalForwardODESol [CompleteSpace E] {f : E → E}
    {v : E → ℝ} {v' : E → E →L[ℝ] ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsGlobalForwardODESol f univ x₀ x) (hv : ∀ z, HasFDerivAt v (v' z) z)
    (hdiss : ∀ z, 0 ≤ -⟪f z, ∇ v z⟫_ℝ) {t : ℝ} (ht : 0 ≤ t) :
    v (x t) ≤ v x₀ := by
  have hanti := antitoneOn_comp_of_isGlobalForwardODESol_dissipative hx hv hdiss
  simpa [hx.apply_zero] using hanti le_rfl ht ht

/-- **Trajectory-level global boundedness (no Lipschitz assumption)**: on any Hilbert
space (even infinite-dimensional), if `v` is norm-coercive, Fréchet differentiable everywhere, and
satisfies `0 ≤ -⟪f z, ∇ v z⟫_ℝ`, then every global forward ODE solution `x` satisfies
`v (x t) ≤ v x₀` for all `t ≥ 0` and has bounded forward range. -/
theorem isBounded_range_of_isGlobalForwardODESol_of_coercive_dissipative [CompleteSpace E]
    {f : E → E} {v : E → ℝ} {v' : E → E →L[ℝ] ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsGlobalForwardODESol f univ x₀ x) (hcoerc : IsCoercive v)
    (hv : ∀ z, HasFDerivAt v (v' z) z) (hdiss : ∀ z, 0 ≤ -⟪f z, ∇ v z⟫_ℝ) :
    (∀ t ≥ (0 : ℝ), v (x t) ≤ v x₀) ∧
      IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} ↦ x t)) :=
  let hle : ∀ t ≥ (0 : ℝ), v (x t) ≤ v x₀ := fun _ ht ↦
    lyapunov_le_init_of_isGlobalForwardODESol hx hv hdiss ht
  ⟨hle, isBounded_range_of_lyapunov_sublevel hcoerc hle⟩

/-- **Existence, uniqueness, and uniform boundedness under coercive Lyapunov dissipation**: on a
proper real inner product space, if `f` is locally Lipschitz on `E`, `v` is norm-coercive and
Fréchet differentiable everywhere with `0 ≤ -⟪f z, ∇ v z⟫_ℝ`, then every initial state `x₀` admits
a unique global forward ODE solution `x`, satisfying `v (x t) ≤ v x₀` for all `t ≥ 0` and uniform
time-boundedness. -/
theorem existsUnique_globalForwardODESol_of_coercive_dissipative [ProperSpace E]
    {f : E → E} {v : E → ℝ} {v' : E → E →L[ℝ] ℝ} (hf : LocallyLipschitzOn univ f)
    (hcoerc : IsCoercive v) (hv : ∀ z, HasFDerivAt v (v' z) z)
    (hdiss : ∀ z, 0 ≤ -⟪f z, ∇ v z⟫_ℝ) (x₀ : E) :
    ∃ x : ℝ → E, IsGlobalForwardODESol f univ x₀ x ∧
      (∀ t ≥ (0 : ℝ), v (x t) ≤ v x₀) ∧
      IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} ↦ x t)) ∧
      ∀ y : ℝ → E, IsGlobalForwardODESol f univ x₀ y → EqOn y x (Ici 0) := by
  have hcont : Continuous v := continuous_iff_continuousAt.mpr fun z ↦ (hv z).continuousAt
  have hK : IsCompact {z : E | v z ≤ v x₀} := hcoerc.isCompact_sublevel hcont (v x₀)
  have hsub : {z ∈ (univ : Set E) | v z ≤ v x₀} ⊆ {z : E | v z ≤ v x₀} := fun _ hz ↦ hz.2
  have hfdiss : ∀ z ∈ (univ : Set E), v' z (f z) ≤ 0 := fun z _ ↦ by
    rw [← inner_gradient_eq_fderiv_apply (hv z)]
    linarith [hdiss z]
  obtain ⟨x, hx, _, hle, huniq⟩ := exists_globalForwardODESol_of_lyapunov_hasFDerivAt
    isOpen_univ hf hK (subset_univ _) (mem_univ x₀) hsub (fun z _ ↦ hv z) hfdiss
  exact ⟨x, hx, hle, isBounded_range_of_lyapunov_sublevel hcoerc hle, huniq⟩

end GlobalBoundedness

/-! ## 3. Compact Absorbing Sets and Lyapunov Absorbing Theorem -/

section AbsorbingSetDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- A subset `A : Set E` is a **compact absorbing set** for an autonomous vector field `f : E → E`
if `A` is nonempty and compact, every initial state `x₀ : E` admits at least one global forward
ODE solution on `[0, ∞)`, and every global forward solution `x` satisfies
`Metric.infDist (x t) A → 0` as `t → +∞`. -/
def IsAbsorbingSet [NormedSpace ℝ E] (f : E → E) (A : Set E) : Prop :=
  A.Nonempty ∧ IsCompact A ∧
    ∀ x₀ : E, (∃ x : ℝ → E, IsGlobalForwardODESol f univ x₀ x) ∧
      ∀ x : ℝ → E, IsGlobalForwardODESol f univ x₀ x →
        Tendsto (fun t ↦ Metric.infDist (x t) A) atTop (𝓝 0)

/-- Defining equality for `ODE.IsAbsorbingSet`. -/
theorem isAbsorbingSet_def [NormedSpace ℝ E] (f : E → E) (A : Set E) :
    IsAbsorbingSet f A =
      (A.Nonempty ∧ IsCompact A ∧
        ∀ x₀ : E, (∃ x : ℝ → E, IsGlobalForwardODESol f univ x₀ x) ∧
          ∀ x : ℝ → E, IsGlobalForwardODESol f univ x₀ x →
            Tendsto (fun t ↦ Metric.infDist (x t) A) atTop (𝓝 0)) := rfl

/-- Characterization of `ODE.IsAbsorbingSet`. -/
@[grind =]
theorem isAbsorbingSet_iff [NormedSpace ℝ E] {f : E → E} {A : Set E} :
    IsAbsorbingSet f A ↔
      A.Nonempty ∧ IsCompact A ∧
        ∀ x₀ : E, (∃ x : ℝ → E, IsGlobalForwardODESol f univ x₀ x) ∧
          ∀ x : ℝ → E, IsGlobalForwardODESol f univ x₀ x →
            Tendsto (fun t ↦ Metric.infDist (x t) A) atTop (𝓝 0) := Iff.rfl

theorem IsAbsorbingSet.nonempty [NormedSpace ℝ E] {f : E → E} {A : Set E}
    (hA : IsAbsorbingSet f A) : A.Nonempty := hA.1

theorem IsAbsorbingSet.isCompact [NormedSpace ℝ E] {f : E → E} {A : Set E}
    (hA : IsAbsorbingSet f A) : IsCompact A := hA.2.1

theorem IsAbsorbingSet.exists_globalForwardODESol [NormedSpace ℝ E] {f : E → E} {A : Set E}
    (hA : IsAbsorbingSet f A) (x₀ : E) :
    ∃ x : ℝ → E, IsGlobalForwardODESol f univ x₀ x := (hA.2.2 x₀).1

theorem IsAbsorbingSet.tendsto_infDist_zero [NormedSpace ℝ E] {f : E → E} {A : Set E}
    (hA : IsAbsorbingSet f A) {x₀ : E} {x : ℝ → E} (hx : IsGlobalForwardODESol f univ x₀ x) :
    Tendsto (fun t ↦ Metric.infDist (x t) A) atTop (𝓝 0) := (hA.2.2 x₀).2 x hx

/-- Distance-attaining bridge on nonempty compact sets: `Metric.infDist z A` is achieved at some
point `y ∈ A` and minimizes `‖z - w‖` over `w ∈ A`. -/
theorem exists_mem_dist_eq_infDist_of_isCompact_nonempty {A : Set E}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) (z : E) :
    ∃ y ∈ A, ‖z - y‖ = Metric.infDist z A ∧ ∀ w ∈ A, Metric.infDist z A ≤ ‖z - w‖ := by
  obtain ⟨y, hyA, hyd⟩ := hA_comp.exists_infDist_eq_dist hA_ne z
  exact ⟨y, hyA, (dist_eq_norm z y).symm.trans hyd.symm,
    fun w hw ↦ (Metric.infDist_le_dist_of_mem hw).trans_eq (dist_eq_norm z w)⟩

end AbsorbingSetDefs

section AbsorbingSetTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Exponential Grönwall sublevel decay (local forward solution)**: if `0 < α` and
`0 ≤ b - v z - α * ⟪f z, ∇ v z⟫_ℝ` everywhere on `E`, then any local forward solution `x` on
`[0, T]` satisfies `v (x t) ≤ b + (v x₀ - b) * Real.exp (-t / α)` and `v (x t) ≤ max (v x₀) b`
for every `t ∈ [0, T]`. -/
theorem lyapunov_exp_decay_of_isLocalForwardODESol [CompleteSpace E] {f : E → E} {v : E → ℝ}
    {v' : E → E →L[ℝ] ℝ} {α b T : ℝ} {x₀ : E} {x : ℝ → E}
    (hv : ∀ z, HasFDerivAt v (v' z) z) (hα : 0 < α)
    (hdiss : ∀ z, 0 ≤ b - v z - α * ⟪f z, ∇ v z⟫_ℝ)
    (hx : IsLocalForwardODESol f univ x₀ T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    v (x t) ≤ b + (v x₀ - b) * Real.exp (-t / α) ∧ v (x t) ≤ max (v x₀) b := by
  have hcont : Continuous v := continuous_iff_continuousAt.mpr fun z ↦ (hv z).continuousAt
  let W : ℝ → ℝ := fun s ↦ v (x s) - b
  have hW_cont : ContinuousOn W (Icc 0 T) :=
    (hcont.comp_continuousOn hx.continuousOn).sub continuousOn_const
  have hWd : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt W ⟪f (x s), ∇ v (x s)⟫_ℝ (Ici s) s := fun s hs ↦
    (hasDerivWithinAt_comp_localForwardODESol hx hv hs).sub_const b
  have hWle : ∀ s ∈ Ico 0 T, ⟪f (x s), ∇ v (x s)⟫_ℝ ≤ -α⁻¹ * W s := fun s _ ↦ by
    have hmul : α * ⟪f (x s), ∇ v (x s)⟫_ℝ ≤ -(W s) := by dsimp [W]; linarith [hdiss (x s)]
    calc ⟪f (x s), ∇ v (x s)⟫_ℝ = α⁻¹ * (α * ⟪f (x s), ∇ v (x s)⟫_ℝ) := by field_simp [hα.ne']
      _ ≤ α⁻¹ * (-(W s)) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hα.le)
      _ = -α⁻¹ * W s := by ring
  have hgr := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hW_cont hWd hWle ht
  have hexp_eq : -(α⁻¹ * (t - 0)) = -t / α := by ring
  rw [hexp_eq] at hgr
  have hdec : v (x t) ≤ b + (v x₀ - b) * Real.exp (-t / α) := by
    dsimp [W] at hgr; rw [hx.apply_zero] at hgr; linarith
  have hexp_pos : 0 ≤ Real.exp (-t / α) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-t / α) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1) hα.le)
  have hmax : v (x t) ≤ max (v x₀) b := by
    rcases le_total (v x₀) b with hle | hge
    · have hnp : (v x₀ - b) * Real.exp (-t / α) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hexp_pos
      linarith [le_max_right (v x₀) b]
    · have hmul : (v x₀ - b) * Real.exp (-t / α) ≤ v x₀ - b := by
        nlinarith [sub_nonneg.mpr hge]
      linarith [le_max_left (v x₀) b]
  exact ⟨hdec, hmax⟩

/-- **Exponential Grönwall sublevel decay (global forward solution)**: if `0 < α`,
`0 ≤ b - v z - α * ⟪f z, ∇ v z⟫_ℝ`, and `x` is a global forward ODE solution starting at `x₀`,
then `v (x t) ≤ b + (v x₀ - b) * Real.exp (-t / α)` for all `t ≥ 0`. -/
theorem lyapunov_exp_decay_of_isGlobalForwardODESol [CompleteSpace E] {f : E → E} {v : E → ℝ}
    {v' : E → E →L[ℝ] ℝ} {α b : ℝ} {x₀ : E} {x : ℝ → E}
    (hv : ∀ z, HasFDerivAt v (v' z) z) (hα : 0 < α)
    (hdiss : ∀ z, 0 ≤ b - v z - α * ⟪f z, ∇ v z⟫_ℝ)
    (hx : IsGlobalForwardODESol f univ x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    v (x t) ≤ b + (v x₀ - b) * Real.exp (-t / α) := by
  have hcont : Continuous v := continuous_iff_continuousAt.mpr fun z ↦ (hv z).continuousAt
  have hVx_cont : ContinuousOn (v ∘ x) (Ici 0) := hcont.comp_continuousOn hx.continuousOn
  have hle : ∀ s ∈ Ici (0 : ℝ), ⟪f (x s), ∇ v (x s)⟫_ℝ ≤ -α⁻¹ * (v ∘ x) s + (b * α⁻¹) :=
    fun s _ ↦ by
      have hmul : α * ⟪f (x s), ∇ v (x s)⟫_ℝ ≤ b - (v ∘ x) s := by
        dsimp [Function.comp_def]; linarith [hdiss (x s)]
      calc ⟪f (x s), ∇ v (x s)⟫_ℝ = α⁻¹ * (α * ⟪f (x s), ∇ v (x s)⟫_ℝ) := by field_simp [hα.ne']
        _ ≤ α⁻¹ * (b - (v ∘ x) s) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hα.le)
        _ = -α⁻¹ * (v ∘ x) s + b * α⁻¹ := by ring
  have hgr := le_affine_exp_of_hasDerivWithinAt_le_nonneg (inv_pos.mpr hα) hVx_cont
    (fun s hs ↦ hasDerivWithinAt_comp_globalForwardODESol hx hv hs) hle ht
  have hdiv : (b * α⁻¹) / α⁻¹ = b := by field_simp [hα.ne']
  have hexp : -α⁻¹ * t = -t / α := by ring
  rw [Function.comp_apply, Function.comp_apply, hx.apply_zero, hdiv, hexp] at hgr
  linarith

/-- **Sublevel nonemptiness**: on a proper inner product space, if `v` is norm-coercive and
Fréchet differentiable everywhere, `0 < α`, and `0 ≤ b - v z - α * ⟪f z, ∇ v z⟫_ℝ` for all `z`,
then `{z : E | v z ≤ b}` is nonempty (at the global minimizer `x_*` of `v`, `∇ v x_* = 0` gives
`v x_* ≤ b`, without requiring `0 ≤ b`). -/
theorem nonempty_sublevel_of_coercive_dissipative [ProperSpace E] {f : E → E} {v : E → ℝ}
    {v' : E → E →L[ℝ] ℝ} {α b : ℝ} (hcoerc : IsCoercive v)
    (hv : ∀ z, HasFDerivAt v (v' z) z) (_hα : 0 < α)
    (hdiss : ∀ z, 0 ≤ b - v z - α * ⟪f z, ∇ v z⟫_ℝ) :
    {z : E | v z ≤ b}.Nonempty := by
  have hcont : Continuous v := continuous_iff_continuousAt.mpr fun z ↦ (hv z).continuousAt
  obtain ⟨xStar, hxStar_min⟩ := hcoerc.exists_isMinOn_univ hcont
  have hloc : IsLocalMin v xStar := Eventually.of_forall fun y ↦ hxStar_min (mem_univ y)
  have hgrad0 : ∇ v xStar = 0 := by rw [gradient, hloc.fderiv_eq_zero, map_zero]
  have hd := hdiss xStar
  rw [hgrad0, inner_zero_right, mul_zero, sub_zero] at hd
  exact ⟨xStar, show v xStar ≤ b by linarith⟩

/-- **Absorbing-set convergence along any global forward solution**: on a proper inner product
space, under `IsCoercive v`, everywhere Fréchet differentiability of `v`, `0 < α`, and
`0 ≤ b - v z - α * ⟪f z, ∇ v z⟫_ℝ`, every global forward ODE solution `x` satisfies
`Metric.infDist (x t) {z : E | v z ≤ b} → 0` as `t → +∞` (with no Lipschitz assumption on `f`). -/
theorem tendsto_infDist_sublevel_zero_of_isGlobalForwardODESol [ProperSpace E] {f : E → E}
    {v : E → ℝ} {v' : E → E →L[ℝ] ℝ} {α b : ℝ} {x₀ : E} {x : ℝ → E}
    (hcoerc : IsCoercive v) (hv : ∀ z, HasFDerivAt v (v' z) z) (hα : 0 < α)
    (hdiss : ∀ z, 0 ≤ b - v z - α * ⟪f z, ∇ v z⟫_ℝ)
    (hx : IsGlobalForwardODESol f univ x₀ x) :
    Tendsto (fun t ↦ Metric.infDist (x t) {z : E | v z ≤ b}) atTop (𝓝 0) := by
  let A : Set E := {z : E | v z ≤ b}
  have hcont : Continuous v := continuous_iff_continuousAt.mpr fun z ↦ (hv z).continuousAt
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases le_or_gt (v x₀) b with hle | hgt
  · refine ⟨0, fun t ht ↦ ?_⟩
    have hdec := lyapunov_exp_decay_of_isGlobalForwardODESol hv hα hdiss hx ht
    have hxA : x t ∈ A := by
      have hnp : (v x₀ - b) * Real.exp (-t / α) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (Real.exp_pos _).le
      exact show v (x t) ≤ b by linarith
    rw [Real.dist_eq, sub_zero, Metric.infDist_zero_of_mem hxA, abs_zero]
    exact hε
  · let B : Set E := {z : E | v z ≤ v x₀ ∧ ε ≤ Metric.infDist z A}
    have hK_comp : IsCompact {z : E | v z ≤ v x₀} := hcoerc.isCompact_sublevel hcont (v x₀)
    have hB_closed : IsClosed B :=
      (isClosed_le hcont continuous_const).inter
        (isClosed_le continuous_const (Metric.continuous_infDist_pt A))
    have hB_comp : IsCompact B := hK_comp.of_isClosed_subset hB_closed fun _ hz ↦ hz.1
    have hv_le_init : ∀ t ≥ (0 : ℝ), v (x t) ≤ v x₀ := fun t ht ↦ by
      have hdec := lyapunov_exp_decay_of_isGlobalForwardODESol hv hα hdiss hx ht
      have hexp : Real.exp (-t / α) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hα.le)
      have hmul : (v x₀ - b) * Real.exp (-t / α) ≤ v x₀ - b := by nlinarith
      linarith
    rcases B.eq_empty_or_nonempty with hB_emp | hB_ne
    · refine ⟨0, fun t ht ↦ ?_⟩
      have hnotB : x t ∉ B := by rw [hB_emp]; exact notMem_empty _
      have hinf_lt : Metric.infDist (x t) A < ε := by
        by_contra hge
        exact hnotB ⟨hv_le_init t ht, not_lt.mp hge⟩
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    · obtain ⟨zStar, hzStar_B, hzStar_min⟩ := hB_comp.exists_isMinOn hB_ne hcont.continuousOn
      have hzStar_notA : zStar ∉ A := fun hzA ↦ by
        have hzero : Metric.infDist zStar A = 0 := Metric.infDist_zero_of_mem hzA
        linarith [hzStar_B.2]
      have hgt_b : b < v zStar := lt_of_not_ge hzStar_notA
      have htend : Tendsto (fun t : ℝ ↦ b + (v x₀ - b) * Real.exp (-t / α)) atTop (𝓝 b) := by
        have hdiv : Tendsto (fun t : ℝ ↦ (-1 / α) * t) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (by norm_num) hα)
        have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t / α)) atTop (𝓝 0) := by
          rw [show (fun t : ℝ ↦ Real.exp (-t / α)) = Real.exp ∘ fun t ↦ (-1 / α) * t by
            ext t; simp only [Function.comp_apply]; ring_nf]
          exact Real.tendsto_exp_atBot.comp hdiv
        simpa [mul_zero] using tendsto_const_nhds.add ((tendsto_const_nhds).mul hexp)
      obtain ⟨T, hT⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hgt_b))
      refine ⟨max T 0, fun t ht ↦ ?_⟩
      have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
      have hdec := lyapunov_exp_decay_of_isGlobalForwardODESol hv hα hdiss hx ht0
      have hv_lt : v (x t) < v zStar := hdec.trans_lt (hT t ((le_max_left T 0).trans ht))
      have hnotB : x t ∉ B := fun hxB ↦ not_le_of_gt hv_lt (hzStar_min hxB)
      have hinf_lt : Metric.infDist (x t) A < ε := by
        by_contra hge
        exact hnotB ⟨hv_le_init t ht0, not_lt.mp hge⟩
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]

/-- **Global existence, uniqueness, and exponential decay under coercive exponential-dissipative
Lyapunov conditions**: on a proper inner product space, if `f` is locally Lipschitz on `E`, `v` is
norm-coercive and Fréchet differentiable everywhere, `0 < α`, and
`0 ≤ b - v z - α * ⟪f z, ∇ v z⟫_ℝ`, then every initial state `x₀` admits a unique global forward
ODE solution `x`, trapped in `{z | v z ≤ max (v x₀) b}` and satisfying exponential decay. -/
theorem existsUnique_globalForwardODESol_of_coercive_exp_dissipative [ProperSpace E]
    {f : E → E} {v : E → ℝ} {v' : E → E →L[ℝ] ℝ} {α b : ℝ}
    (hf : LocallyLipschitzOn univ f) (hcoerc : IsCoercive v)
    (hv : ∀ z, HasFDerivAt v (v' z) z) (hα : 0 < α)
    (hdiss : ∀ z, 0 ≤ b - v z - α * ⟪f z, ∇ v z⟫_ℝ) (x₀ : E) :
    ∃ x : ℝ → E, IsGlobalForwardODESol f univ x₀ x ∧
      (∀ t ≥ (0 : ℝ), v (x t) ≤ b + (v x₀ - b) * Real.exp (-t / α)) ∧
      (∀ t ≥ (0 : ℝ), v (x t) ≤ max (v x₀) b) ∧
      ∀ y : ℝ → E, IsGlobalForwardODESol f univ x₀ y → EqOn y x (Ici 0) := by
  have hcont : Continuous v := continuous_iff_continuousAt.mpr fun z ↦ (hv z).continuousAt
  let K : Set E := {z : E | v z ≤ max (v x₀) b}
  have hK_comp : IsCompact K := hcoerc.isCompact_sublevel hcont (max (v x₀) b)
  have htrap : ∀ T ≥ (0 : ℝ), ∀ x : ℝ → E, IsLocalForwardODESol f univ x₀ T x →
      ∀ t ∈ Icc 0 T, x t ∈ K := fun _ _ _ hx _ ht ↦
    (lyapunov_exp_decay_of_isLocalForwardODESol hv hα hdiss hx ht).2
  obtain ⟨x, hx, hxK, huniq⟩ := existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ hf hK_comp (subset_univ K) (le_max_left (v x₀) b) htrap
  exact ⟨x, hx, fun _ ht ↦ lyapunov_exp_decay_of_isGlobalForwardODESol hv hα hdiss hx ht,
    hxK, huniq⟩

/-- **Lyapunov compact absorbing-set theorem**: on a proper real inner product space,
if `f` is locally Lipschitz on `E`, `v` is norm-coercive and Fréchet differentiable everywhere,
`0 < α`, and `0 ≤ b - v z - α * ⟪f z, ∇ v z⟫_ℝ` for all `z : E`, then `{z : E | v z ≤ b}` is a
compact absorbing set for `f`. -/
theorem isAbsorbingSet_sublevel_of_lyapunov [ProperSpace E] {f : E → E} {v : E → ℝ}
    {v' : E → E →L[ℝ] ℝ} {α b : ℝ} (hf : LocallyLipschitzOn univ f)
    (hcoerc : IsCoercive v) (hv : ∀ z, HasFDerivAt v (v' z) z) (hα : 0 < α)
    (hdiss : ∀ z, 0 ≤ b - v z - α * ⟪f z, ∇ v z⟫_ℝ) :
    IsAbsorbingSet f {z : E | v z ≤ b} := by
  have hcont : Continuous v := continuous_iff_continuousAt.mpr fun z ↦ (hv z).continuousAt
  refine ⟨nonempty_sublevel_of_coercive_dissipative hcoerc hv hα hdiss,
    hcoerc.isCompact_sublevel hcont b, fun x₀ ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
  · obtain ⟨x, hx, _⟩ :=
      existsUnique_globalForwardODESol_of_coercive_exp_dissipative hf hcoerc hv hα hdiss x₀
    exact ⟨x, hx⟩
  · exact tendsto_infDist_sublevel_zero_of_isGlobalForwardODESol hcoerc hv hα hdiss hx

/-- **Nonnegative Lyapunov normalization**: subtracting the global minimum `c = v x_*` of a
norm-coercive Fréchet-differentiable function `v` yields a globally nonnegative function
`z ↦ v z - c` with the same gradient, the same Fréchet derivatives, preserved coercivity, and
unchanged sublevel sets `{z | v z - c ≤ b - c} = {z | v z ≤ b}`. -/
theorem exists_nonneg_lyapunov_of_coercive [ProperSpace E] {v : E → ℝ} {v' : E → E →L[ℝ] ℝ}
    (hcoerc : IsCoercive v) (hv : ∀ z, HasFDerivAt v (v' z) z) :
    ∃ c : ℝ, (∀ z, 0 ≤ v z - c) ∧ IsCoercive (fun z ↦ v z - c) ∧
      (∀ z, HasFDerivAt (fun z ↦ v z - c) (v' z) z) ∧
      (∀ z, ∇ (fun y ↦ v y - c) z = ∇ v z) ∧
      (∀ b : ℝ, {z : E | v z - c ≤ b - c} = {z : E | v z ≤ b}) := by
  have hcont : Continuous v := continuous_iff_continuousAt.mpr fun z ↦ (hv z).continuousAt
  obtain ⟨xStar, hxStar_min⟩ := hcoerc.exists_isMinOn_univ hcont
  refine ⟨v xStar, fun z ↦ sub_nonneg.mpr (hxStar_min (mem_univ z)), hcoerc.sub_const (v xStar),
    fun z ↦ (hv z).sub_const (v xStar), fun z ↦ ?_, fun b ↦ ?_⟩
  · rw [gradient, gradient, ((hv z).sub_const (v xStar)).fderiv, (hv z).fderiv]
  · ext z; simp only [mem_ofPred_eq, sub_le_sub_iff_right]

/-- **Nonnegative Lyapunov dissipative shift**: under the absorbing-set hypotheses of
`ODE.isAbsorbingSet_sublevel_of_lyapunov`, subtracting `c = v x_*` also yields `0 ≤ b - c` and
preserves the dissipative inequality `0 ≤ (b - c) - (v z - c) - α * ⟪f z, ∇ (v · - c) z⟫_ℝ`. -/
theorem exists_nonneg_lyapunov_dissipative_shift [ProperSpace E] {f : E → E} {v : E → ℝ}
    {v' : E → E →L[ℝ] ℝ} {α b : ℝ} (hcoerc : IsCoercive v) (hv : ∀ z, HasFDerivAt v (v' z) z)
    (hα : 0 < α) (hdiss : ∀ z, 0 ≤ b - v z - α * ⟪f z, ∇ v z⟫_ℝ) :
    ∃ c : ℝ, 0 ≤ b - c ∧ (∀ z, 0 ≤ v z - c) ∧ IsCoercive (fun z ↦ v z - c) ∧
      (∀ z, HasFDerivAt (fun z ↦ v z - c) (v' z) z) ∧
      (∀ z, 0 ≤ (b - c) - (v z - c) - α * ⟪f z, ∇ (fun y ↦ v y - c) z⟫_ℝ) ∧
      {z : E | v z - c ≤ b - c} = {z : E | v z ≤ b} := by
  obtain ⟨c, hnn, hcoerc', hv', hgrad, hset⟩ := exists_nonneg_lyapunov_of_coercive hcoerc hv
  obtain ⟨z₀, hz₀⟩ := nonempty_sublevel_of_coercive_dissipative hcoerc hv hα hdiss
  have hbc : 0 ≤ b - c := by
    have : v z₀ ≤ b := hz₀
    have : 0 ≤ v z₀ - c := hnn z₀
    linarith
  refine ⟨c, hbc, hnn, hcoerc', hv', fun z ↦ ?_, hset b⟩
  rw [hgrad z]
  linarith [hdiss z]

end AbsorbingSetTheorems

/-! ## 4. Active, Infinite-Dimensional, and Sharpness Witnesses -/

section Witnesses

/-- **Active absorbing-set witness**: on any proper real inner product space `E`, the linear
damped field `f(z) = -z` admits `{0}` as a compact absorbing set via the quadratic Lyapunov
function `v(z) = ‖z‖ ^ 2` (`α = 1 / 2`, `b = 0`). -/
theorem isAbsorbingSet_neg_id_singleton_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] :
    IsAbsorbingSet (fun z : E ↦ -z) {(0 : E)} := by
  have hf : LocallyLipschitzOn univ (fun z : E ↦ -z) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, neg_sub_neg,
        norm_sub_rev]).locallyLipschitz.locallyLipschitzOn
  let v : E → ℝ := fun z ↦ ‖z‖ ^ 2
  let v' : E → E →L[ℝ] ℝ := fun z ↦ (2 : ℝ) • innerSL ℝ z
  have hv : ∀ z : E, HasFDerivAt v (v' z) z := fun z ↦ by
    simpa [v, v', two_smul] using (hasFDerivAt_id z).norm_sq
  have hdiss : ∀ z : E, 0 ≤ (0 : ℝ) - v z - (1 / 2 : ℝ) * ⟪-z, ∇ v z⟫_ℝ := fun z ↦ by
    have hgrad : ⟪-z, ∇ v z⟫_ℝ = -2 * ‖z‖ ^ 2 := by
      rw [inner_gradient_eq_fderiv_apply (hv z)]
      simp [v', innerSL_apply_apply, inner_neg_right]
    dsimp [v]; rw [hgrad]; linarith
  have hsub : {z : E | v z ≤ 0} = {(0 : E)} := by
    ext z
    simp only [v, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))),
      fun h ↦ by rw [h, norm_zero]; norm_num⟩
  rw [← hsub]
  exact isAbsorbingSet_sublevel_of_lyapunov hf isCoercive_norm_sq hv (by norm_num) hdiss

/-- **Active nontrivial `ℝ²` absorbing-set witness**: on `EuclideanSpace ℝ (Fin 2)`, `{0}` is a
compact absorbing set for `f(z) = -z`, and the non-equilibrium trajectory
`x t = Real.exp (-t) • WithLp.toLp 2 ![1, 0]` solves the ODE globally and converges to `{0}`. -/
theorem isAbsorbingSet_neg_id_finTwo_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let x₀ : E := WithLp.toLp 2 ![1, 0]
    let x : ℝ → E := fun t ↦ Real.exp (-t) • x₀
    IsAbsorbingSet (fun z : E ↦ -z) {(0 : E)} ∧
      x₀ ∉ ({0} : Set E) ∧
      IsGlobalForwardODESol (fun z : E ↦ -z) univ x₀ x ∧
      Tendsto (fun t ↦ Metric.infDist (x t) {(0 : E)}) atTop (𝓝 0) := by
  intro E x₀ x
  have hAbs : IsAbsorbingSet (fun z : E ↦ -z) {(0 : E)} :=
    isAbsorbingSet_neg_id_singleton_zero
  have hx₀ : x₀ ∉ ({0} : Set E) := fun h ↦ by
    have h0 := congrArg (fun v : E ↦ v 0) (mem_singleton_iff.mp h)
    simp [x₀] at h0
  have hxSol : IsGlobalForwardODESol (fun z : E ↦ -z) univ x₀ x := by
    refine ⟨by simp [x], fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
    have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    exact ((hd.smul_const x₀).congr_deriv (by simp [x, neg_smul])).hasDerivWithinAt
  exact ⟨hAbs, hx₀, hxSol, hAbs.tendsto_infDist_zero hxSol⟩

/-- **Infinite-dimensional Hilbert-space witness**: in `ℓ²(ℕ)` (which is not proper),
`z ↦ ‖z‖ ^ 2` is norm-coercive, and the trajectory `x t = Real.exp (-t) • e₀` of `f(z) = -z`
satisfies `IsGlobalForwardODESol`, non-increasing Lyapunov confinement `‖x t‖ ^ 2 ≤ ‖x₀‖ ^ 2`, and
uniform boundedness in time via
`ODE.isBounded_range_of_isGlobalForwardODESol_of_coercive_dissipative`. -/
theorem isCoercive_and_bounded_neg_id_lpTwo_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let x₀ : H := lp.single 2 0 (1 : ℝ)
    let x : ℝ → H := fun t ↦ Real.exp (-t) • x₀
    IsCoercive (fun z : H ↦ ‖z‖ ^ 2) ∧
      IsGlobalForwardODESol (fun z : H ↦ -z) univ x₀ x ∧
      (∀ t ≥ (0 : ℝ), ‖x t‖ ^ 2 ≤ ‖x₀‖ ^ 2) ∧
      IsBounded (Set.range (fun t : {t : ℝ // 0 ≤ t} ↦ x t)) := by
  intro H x₀ x
  let v : H → ℝ := fun z ↦ ‖z‖ ^ 2
  let v' : H → H →L[ℝ] ℝ := fun z ↦ (2 : ℝ) • innerSL ℝ z
  have hv : ∀ z : H, HasFDerivAt v (v' z) z := fun z ↦ by
    simpa [v, v', two_smul] using (hasFDerivAt_id z).norm_sq
  have hdiss : ∀ z : H, 0 ≤ -⟪-z, ∇ v z⟫_ℝ := fun z ↦ by
    rw [inner_gradient_eq_fderiv_apply (hv z)]
    simp only [v', smul_apply, innerSL_apply_apply, smul_eq_mul, inner_neg_right,
      real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖z‖]
  have hxSol : IsGlobalForwardODESol (fun z : H ↦ -z) univ x₀ x := by
    refine ⟨by simp [x], fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
    have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    exact ((hd.smul_const x₀).congr_deriv (by simp [x, neg_smul])).hasDerivWithinAt
  obtain ⟨hle, hbdd⟩ := isBounded_range_of_isGlobalForwardODESol_of_coercive_dissipative
    hxSol isCoercive_norm_sq hv hdiss
  exact ⟨isCoercive_norm_sq, hxSol, hle, hbdd⟩

/-- **Antilipschitz quadratic coercivity witness**: on any real normed space `E`,
`z ↦ ‖(2 : ℝ) • z + μ‖ ^ 2` is norm-coercive via
`ODE.isCoercive_norm_sq_add_const_of_antilipschitz`. -/
theorem isCoercive_two_smul_add_const_witness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : E) : IsCoercive (fun z : E ↦ ‖(2 : ℝ) • z + μ‖ ^ 2) := by
  have hAnti : AntilipschitzWith 1 (fun z : E ↦ (2 : ℝ) • z) :=
    (antilipschitzWith_iff_le_mul_dist (K := 1)).mpr fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
      linarith [norm_nonneg (x - y)]
  exact isCoercive_norm_sq_add_const_of_antilipschitz hAnti μ

/-- **Sharpness counterexample (expanding field)**: `f(z) = z` on `ℝ` admits no compact absorbing
set. -/
theorem not_exists_isAbsorbingSet_id_real :
    ¬ ∃ A : Set ℝ, IsAbsorbingSet (fun z : ℝ ↦ z) A := by
  rintro ⟨A, hA⟩
  obtain ⟨R, hR⟩ := hA.isCompact.isBounded.exists_norm_le
  let x₀ : ℝ := max R 0 + 1
  let x : ℝ → ℝ := fun t ↦ x₀ * Real.exp t
  have hxSol : IsGlobalForwardODESol (fun z : ℝ ↦ z) univ x₀ x :=
    ⟨by simp [x], fun _ _ ↦ trivial, fun t _ ↦
      ((Real.hasDerivAt_exp t).const_mul x₀).hasDerivWithinAt⟩
  have htend := hA.tendsto_infDist_zero hxSol
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  let t : ℝ := max T 0
  have htT : T ≤ t := le_max_left T 0
  have ht0 : 0 ≤ t := le_max_right T 0
  have h1 : x₀ ≤ x t := by
    have hexp : 1 ≤ Real.exp t := Real.one_le_exp ht0
    have hx₀ : 0 ≤ x₀ := by positivity
    nlinarith
  have hinf : 1 ≤ Metric.infDist (x t) A := by
    obtain ⟨y₀, hy₀A, hy₀_eq, _⟩ := exists_mem_dist_eq_infDist_of_isCompact_nonempty
      hA.nonempty hA.isCompact (x t)
    have hy₀_norm : |y₀| ≤ R := by simpa [Real.norm_eq_abs] using hR y₀ hy₀A
    have hdist : 1 ≤ ‖x t - y₀‖ := by
      rw [Real.norm_eq_abs]
      have hsub : 1 ≤ x t - y₀ := by linarith [le_max_left R 0, (abs_le.mp hy₀_norm).2]
      exact hsub.trans (le_abs_self _)
    linarith [hy₀_eq]
  have hlt := hT t htT
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hlt
  linarith

/-- **Sharpness counterexample (no coercive Lyapunov function for `f(z) = z`)**: no
Fréchet-differentiable norm-coercive function `v : ℝ → ℝ` can satisfy the absorbing dissipation
inequality `0 ≤ b - v z - α * ⟪z, ∇ v z⟫_ℝ` (`α > 0`) for `f(z) = z`. -/
theorem not_coercive_dissipative_id_real {v : ℝ → ℝ} {v' : ℝ → ℝ →L[ℝ] ℝ} {α b : ℝ}
    (hcoerc : IsCoercive v) (hv : ∀ z, HasFDerivAt v (v' z) z) (hα : 0 < α) :
    ¬ ∀ z : ℝ, 0 ≤ b - v z - α * ⟪z, ∇ v z⟫_ℝ := by
  intro hdiss
  let x : ℝ → ℝ := fun t ↦ Real.exp t
  have hxSol : IsGlobalForwardODESol (fun z : ℝ ↦ z) univ 1 x :=
    ⟨by simp [x], fun _ _ ↦ trivial, fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt⟩
  have hbound : ∀ t ≥ (0 : ℝ), v (x t) ≤ max (v 1) b := fun t ht ↦ by
    have hdec := lyapunov_exp_decay_of_isGlobalForwardODESol hv hα hdiss hxSol ht
    have hexp : Real.exp (-t / α) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hα.le)
    rcases le_total (v 1) b with hle | hge
    · have : (v 1 - b) * Real.exp (-t / α) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (Real.exp_pos _).le
      linarith [le_max_right (v 1) b]
    · have : (v 1 - b) * Real.exp (-t / α) ≤ v 1 - b := by nlinarith
      linarith [le_max_left (v 1) b]
  obtain ⟨R, hR⟩ := isCoercive_iff_forall_exists_norm_lt.mp hcoerc (max (v 1) b + 1)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (Real.tendsto_exp_atTop.eventually_gt_atTop (max R 0))
  let t : ℝ := max T 0
  have hgt : R < ‖x t‖ := by
    have hexp : max R 0 < Real.exp t := hT t (le_max_left T 0)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
    exact (le_max_left R 0).trans_lt hexp
  linarith [hR (x t) hgt, hbound t (le_max_right T 0)]

/-- **Sharpness counterexample separating boundedness from absorbing sets**: the zero vector field
`f(z) = 0` on `ℝ` satisfies nonpositive Lyapunov dissipation (`0 ≤ -⟪0, ∇ (·^2) z⟫_ℝ`, so every
trajectory is bounded), yet admits no compact absorbing set because `0 ≤ b - v z` fails at
infinity. -/
theorem not_exists_isAbsorbingSet_zero_real :
    ¬ ∃ A : Set ℝ, IsAbsorbingSet (fun _ : ℝ ↦ (0 : ℝ)) A := by
  rintro ⟨A, hA⟩
  obtain ⟨R, hR⟩ := hA.isCompact.isBounded.exists_norm_le
  let x₀ : ℝ := max R 0 + 1
  let x : ℝ → ℝ := fun _ ↦ x₀
  have hxSol : IsGlobalForwardODESol (fun _ : ℝ ↦ (0 : ℝ)) univ x₀ x :=
    ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦ (hasDerivAt_const t x₀).hasDerivWithinAt⟩
  have htend := hA.tendsto_infDist_zero hxSol
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  obtain ⟨y, hyA, hy_eq, _⟩ := exists_mem_dist_eq_infDist_of_isCompact_nonempty
    hA.nonempty hA.isCompact x₀
  have hy_norm : |y| ≤ R := by simpa [Real.norm_eq_abs] using hR y hyA
  have hinf : 1 ≤ Metric.infDist x₀ A := by
    have hsub : 1 ≤ ‖x₀ - y‖ := by
      rw [Real.norm_eq_abs]
      have hdiff : 1 ≤ x₀ - y := by linarith [le_max_left R 0, (abs_le.mp hy_norm).2]
      exact hdiff.trans (le_abs_self _)
    linarith [hy_eq]
  have hlt := hT T le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hlt
  linarith

end Witnesses

end ODE
