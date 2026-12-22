module

public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import Mathlib.Analysis.Complex.HasPrimitives

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# One-Parameter Holomorphic Semigroups and Infinitesimal Generators on the Unit Disc

This module develops continuous one-parameter holomorphic semigroups on `Metric.ball (0 : ℂ) 1` and
their infinitesimal generators: semigroup and generator predicates with uniqueness and equilibrium
invariance, the Berkson–Porta representation and its full uniqueness at interior and boundary
Denjoy–Wolff points, the normalized generator class $\mathcal{G}_0$, and the starlike Koenigs
linearizer with the canonical ODE-constructed semigroup and `List.TFAE` characterization of
$\mathcal{G}_0$.

## Main declarations

- `Complex.IsHolomorphicSemigroup`, `Complex.IsInfinitesimalGeneratorOf`,
  `Complex.IsInfinitesimalGenerator`, `Complex.IsInfinitesimalGeneratorOf.eqOn`,
  `Complex.IsInfinitesimalGeneratorOf.apply_eq_of_map_eq_zero`, `Complex.expNegSemigroup`:
  holomorphic semigroups, infinitesimal generators, uniqueness, equilibrium invariance, and
  positive/negative witnesses.
- `Complex.HasBerksonPortaRepr`, `Complex.HasBerksonPortaRepr.tau_eq_of_ne_zero`,
  `Complex.HasBerksonPortaRepr.eqOn_of_ne_zero`: the Berkson–Porta factorization and full
  uniqueness on `Metric.closedBall 0 1` whenever `f` is not identically zero on `Metric.ball 0 1`.
- `Complex.IsNormalizedGenerator`, `Complex.isNormalizedGenerator_iff_re_div_pos`,
  `Complex.isNormalizedGenerator_iff_hasBerksonPortaRepr_zero`: the normalized generator class
  $\mathcal{G}_0$ and its Carathéodory / Berkson–Porta characterizations.
- `Complex.starlikeLinearizer`, `Complex.mul_deriv_starlikeLinearizer_eq`,
  `Complex.exists_rotated_ode_flow_of_re_exp_mul_nonneg`, `Complex.injOn_starlikeLinearizer`,
  `Complex.exp_neg_mul_starlikeLinearizer_mem_image`, `Complex.semigroupOfCaratheodory`,
  `Complex.isHolomorphicSemigroup_semigroupOfCaratheodory`,
  `Complex.IsNormalizedGenerator.isInfinitesimalGeneratorOf_semigroupOfCaratheodory`,
  `Complex.eq_semigroupOfCaratheodory_of_isInfinitesimalGeneratorOf`,
  `Complex.isNormalizedGenerator_iff_exists_semigroup`, `Complex.isNormalizedGenerator_tfae`:
  starlike Koenigs linearization, rotated ODE flows, univalence and sector invariance, canonical
  semigroup construction and uniqueness, and the `List.TFAE` characterization of $\mathcal{G}_0$.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Complex

/-! ### Auxiliary ODE helpers -/

section Helpers

private lemma exists_lipschitzOnWith_closedBall_of_differentiableOn {v : ℂ → ℂ}
    (hv : DifferentiableOn ℂ v (Metric.ball 0 1)) {r : ℝ} (hr : r < 1) :
    ∃ K : ℝ≥0, LipschitzOnWith K v (Metric.closedBall 0 r) := by
  have hsub := closedBall_subset_ball (x := (0 : ℂ)) hr
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    ((hv.deriv isOpen_ball).continuousOn.mono hsub)
  refine ⟨⟨max K 0, le_max_right K 0⟩,
    (convex_closedBall (0 : ℂ) r).lipschitzOnWith_of_nnNorm_deriv_le
      (fun w hw ↦ hv.differentiableAt (isOpen_ball.mem_nhds (hsub hw))) fun w hw ↦ ?_⟩
  exact_mod_cast (hK w hw).trans (le_max_left K 0)

private lemma ode_eq_of_differentiableOn_ball {v : ℂ → ℂ}
    (hv : DifferentiableOn ℂ v (Metric.ball 0 1)) {T : ℝ} (hT : 0 ≤ T) {γ₁ γ₂ : ℝ → ℂ}
    (hc₁ : ContinuousOn γ₁ (Icc 0 T)) (hc₂ : ContinuousOn γ₂ (Icc 0 T))
    (hm₁ : ∀ t ∈ Icc 0 T, γ₁ t ∈ Metric.ball 0 1) (hm₂ : ∀ t ∈ Icc 0 T, γ₂ t ∈ Metric.ball 0 1)
    (hd₁ : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ₁ (v (γ₁ t)) (Ici t) t)
    (hd₂ : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ₂ (v (γ₂ t)) (Ici t) t)
    (h0 : γ₁ 0 = γ₂ 0) : ∀ t ∈ Icc 0 T, γ₁ t = γ₂ t := by
  let Kset : Set ℂ := (γ₁ '' Icc 0 T) ∪ (γ₂ '' Icc 0 T)
  have hKsub : Kset ⊆ Metric.ball 0 1 := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩); exacts [hm₁ t ht, hm₂ t ht]
  obtain ⟨w₀, hw₀K, hw₀max⟩ := ((isCompact_Icc.image_of_continuousOn hc₁).union
    (isCompact_Icc.image_of_continuousOn hc₂)).exists_isMaxOn
    ⟨γ₁ 0, Or.inl ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩ continuous_norm.continuousOn
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_closedBall_of_differentiableOn hv
    (mem_ball_zero_iff.mp (hKsub hw₀K))
  intro t ht
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ w ↦ v w)
    (s := fun _ ↦ Metric.closedBall (0 : ℂ) ‖w₀‖) (K := K) (δ := 0) (fun _ _ ↦ hK) hc₁ hd₁
    (fun s hs ↦ mem_closedBall_zero_iff.mpr (hw₀max (Or.inl ⟨s, Ico_subset_Icc_self hs, rfl⟩)))
    hc₂ hd₂
    (fun s hs ↦ mem_closedBall_zero_iff.mpr (hw₀max (Or.inr ⟨s, Ico_subset_Icc_self hs, rfl⟩)))
    (by simp [h0]) t ht
  rw [zero_mul] at hdist
  exact dist_le_zero.mp hdist

end Helpers

/-! ### One-parameter holomorphic semigroups and infinitesimal generators -/

section SemigroupAndGenerator

/-- A continuous one-parameter holomorphic semigroup on `Metric.ball (0 : ℂ) 1`. -/
def IsHolomorphicSemigroup (φ : ℝ → ℂ → ℂ) : Prop :=
  (∀ t ≥ 0, DifferentiableOn ℂ (φ t) (Metric.ball 0 1) ∧
    Set.MapsTo (φ t) (Metric.ball 0 1) (Metric.ball 0 1)) ∧
  Set.EqOn (φ 0) id (Metric.ball 0 1) ∧
  (∀ t ≥ 0, ∀ s ≥ 0, Set.EqOn (φ (t + s)) (φ t ∘ φ s) (Metric.ball 0 1)) ∧
  TendstoLocallyUniformlyOn φ id (𝓝[≥] 0) (Metric.ball 0 1)

/-- Definitional characterization of `Complex.IsHolomorphicSemigroup`. -/
@[simp, grind =]
theorem isHolomorphicSemigroup_iff {φ : ℝ → ℂ → ℂ} :
    IsHolomorphicSemigroup φ ↔
      (∀ t ≥ 0, DifferentiableOn ℂ (φ t) (Metric.ball 0 1) ∧
        Set.MapsTo (φ t) (Metric.ball 0 1) (Metric.ball 0 1)) ∧
      Set.EqOn (φ 0) id (Metric.ball 0 1) ∧
      (∀ t ≥ 0, ∀ s ≥ 0, Set.EqOn (φ (t + s)) (φ t ∘ φ s) (Metric.ball 0 1)) ∧
      TendstoLocallyUniformlyOn φ id (𝓝[≥] 0) (Metric.ball 0 1) := Iff.rfl

section SemigroupAPI

variable {φ : ℝ → ℂ → ℂ}

/-- Holomorphicity of `φ t` (`t ≥ 0`) on `Metric.ball 0 1`. -/
theorem IsHolomorphicSemigroup.differentiableOn (hφ : IsHolomorphicSemigroup φ) {t : ℝ}
    (ht : 0 ≤ t) : DifferentiableOn ℂ (φ t) (Metric.ball 0 1) := (hφ.1 t ht).1

/-- Self-map property of `φ t` (`t ≥ 0`) on `Metric.ball 0 1`. -/
theorem IsHolomorphicSemigroup.mapsTo (hφ : IsHolomorphicSemigroup φ) {t : ℝ} (ht : 0 ≤ t) :
    Set.MapsTo (φ t) (Metric.ball 0 1) (Metric.ball 0 1) := (hφ.1 t ht).2

/-- Pointwise self-map property `φ t z ∈ Metric.ball 0 1` for `t ≥ 0`. -/
theorem IsHolomorphicSemigroup.mem_ball (hφ : IsHolomorphicSemigroup φ) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : φ t z ∈ Metric.ball (0 : ℂ) 1 := hφ.mapsTo ht hz

/-- Identity law `φ 0 z = z` on `Metric.ball 0 1`. -/
theorem IsHolomorphicSemigroup.zero_apply (hφ : IsHolomorphicSemigroup φ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : φ 0 z = z := hφ.2.1 hz

/-- Semigroup law `φ (t + s) z = φ t (φ s z)` for `t, s ≥ 0` and `z ∈ Metric.ball 0 1`. -/
theorem IsHolomorphicSemigroup.add_apply (hφ : IsHolomorphicSemigroup φ) {t s : ℝ} (ht : 0 ≤ t)
    (hs : 0 ≤ s) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : φ (t + s) z = φ t (φ s z) :=
  hφ.2.2.1 t ht s hs hz

/-- Local uniform convergence `φ t → id` on `Metric.ball 0 1` as `t → 0⁺`. -/
theorem IsHolomorphicSemigroup.tendstoLocallyUniformlyOn (hφ : IsHolomorphicSemigroup φ) :
    TendstoLocallyUniformlyOn φ id (𝓝[≥] 0) (Metric.ball 0 1) := hφ.2.2.2

/-- Pointwise right-continuity `φ t z → z` as `t → 0⁺` for `z ∈ Metric.ball 0 1`. -/
theorem IsHolomorphicSemigroup.tendsto_zero (hφ : IsHolomorphicSemigroup φ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : Tendsto (fun t : ℝ ↦ φ t z) (𝓝[≥] 0) (𝓝 z) :=
  hφ.tendstoLocallyUniformlyOn.tendsto_at hz

end SemigroupAPI

/-- The infinitesimal generator relation on `Metric.ball (0 : ℂ) 1` with sign convention
`∂_t φ_t(z) = -f(φ_t(z))` and `f(z) = lim_{t → 0⁺} t⁻¹ (z - φ_t(z))`. -/
def IsInfinitesimalGeneratorOf (f : ℂ → ℂ) (φ : ℝ → ℂ → ℂ) : Prop :=
  IsHolomorphicSemigroup φ ∧
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧
  (∀ z ∈ Metric.ball (0 : ℂ) 1,
    Filter.Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (z - φ t z)) (𝓝[>] 0) (𝓝 (f z))) ∧
  (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ≥ 0,
    HasDerivWithinAt (fun s : ℝ ↦ φ s z) (-f (φ t z)) (Set.Ici 0) t)

/-- A map `f : ℂ → ℂ` is an infinitesimal generator on `Metric.ball (0 : ℂ) 1` if it generates
some continuous one-parameter holomorphic semigroup. -/
def IsInfinitesimalGenerator (f : ℂ → ℂ) : Prop :=
  ∃ φ : ℝ → ℂ → ℂ, IsInfinitesimalGeneratorOf f φ

/-- Definitional characterization of `Complex.IsInfinitesimalGeneratorOf`. -/
@[simp, grind =]
theorem isInfinitesimalGeneratorOf_iff {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} :
    IsInfinitesimalGeneratorOf f φ ↔
      IsHolomorphicSemigroup φ ∧
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        Filter.Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (z - φ t z)) (𝓝[>] 0) (𝓝 (f z))) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ≥ 0,
        HasDerivWithinAt (fun s : ℝ ↦ φ s z) (-f (φ t z)) (Set.Ici 0) t) := Iff.rfl

/-- Definitional characterization of `Complex.IsInfinitesimalGenerator`. -/
@[simp, grind =]
theorem isInfinitesimalGenerator_iff {f : ℂ → ℂ} :
    IsInfinitesimalGenerator f ↔ ∃ φ : ℝ → ℂ → ℂ, IsInfinitesimalGeneratorOf f φ := Iff.rfl

section GeneratorAPI

variable {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ}

/-- Semigroup projection of `Complex.IsInfinitesimalGeneratorOf`. -/
theorem IsInfinitesimalGeneratorOf.isHolomorphicSemigroup (h : IsInfinitesimalGeneratorOf f φ) :
    IsHolomorphicSemigroup φ := h.1

/-- Holomorphicity of an infinitesimal generator on `Metric.ball 0 1`. -/
theorem IsInfinitesimalGeneratorOf.differentiableOn (h : IsInfinitesimalGeneratorOf f φ) :
    DifferentiableOn ℂ f (Metric.ball 0 1) := h.2.1

/-- Right difference-quotient limit recovering `f z` as `t → 0⁺`. -/
theorem IsInfinitesimalGeneratorOf.tendsto_generator (h : IsInfinitesimalGeneratorOf f φ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Filter.Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (z - φ t z)) (𝓝[>] 0) (𝓝 (f z)) := h.2.2.1 z hz

/-- Trajectory ODE `∂_t φ_t(z) = -f(φ_t(z))` within `Set.Ici 0` for `t ≥ 0`. -/
theorem IsInfinitesimalGeneratorOf.hasDerivWithinAt (h : IsInfinitesimalGeneratorOf f φ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ φ s z) (-f (φ t z)) (Set.Ici 0) t := h.2.2.2 z hz t ht

/-- Witness projection to `Complex.IsInfinitesimalGenerator`. -/
theorem IsInfinitesimalGeneratorOf.isInfinitesimalGenerator (h : IsInfinitesimalGeneratorOf f φ) :
    IsInfinitesimalGenerator f := ⟨φ, h⟩

/-- For `t > 0`, the semigroup orbit `s ↦ φ s z` has two-sided derivative `-f (φ t z)` at `t`. -/
theorem IsInfinitesimalGeneratorOf.hasDerivAt (h : IsInfinitesimalGeneratorOf f φ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ φ s z) (-f (φ t z)) t :=
  (h.hasDerivWithinAt hz ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- For every `z ∈ Metric.ball 0 1`, the trajectory `s ↦ φ s z` is continuous on `Set.Ici 0`. -/
theorem IsInfinitesimalGeneratorOf.continuousOn_t (h : IsInfinitesimalGeneratorOf f φ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ContinuousOn (fun s : ℝ ↦ φ s z) (Set.Ici 0) :=
  fun _ ht ↦ (h.hasDerivWithinAt hz ht).continuousWithinAt

/-- **Equilibrium invariance.** If `f` generates `φ` and `f z = 0` for `z ∈ Metric.ball 0 1`, then
`φ t z = z` for all `t ≥ 0`. -/
theorem IsInfinitesimalGeneratorOf.apply_eq_of_map_eq_zero (h : IsInfinitesimalGeneratorOf f φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hfz : f z = 0) {t : ℝ} (ht : 0 ≤ t) :
    φ t z = z :=
  ode_eq_of_differentiableOn_ball (v := fun w ↦ -f w) h.differentiableOn.neg ht
    ((h.continuousOn_t hz).mono Icc_subset_Ici_self) continuousOn_const
    (fun _ hs ↦ h.isHolomorphicSemigroup.mem_ball hs.1 hz) (fun _ _ ↦ hz)
    (fun _ hs ↦ (h.hasDerivWithinAt hz hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s _ ↦ by rw [hfz, neg_zero]; exact hasDerivWithinAt_const s (Ici s) z)
    (h.isHolomorphicSemigroup.zero_apply hz) t ⟨ht, le_rfl⟩

end GeneratorAPI

/-- **Uniqueness of the infinitesimal generator.** Two generators of the same holomorphic semigroup
`φ` agree on `Metric.ball 0 1`. -/
theorem IsInfinitesimalGeneratorOf.eqOn {f₁ f₂ : ℂ → ℂ} {φ : ℝ → ℂ → ℂ}
    (h₁ : IsInfinitesimalGeneratorOf f₁ φ) (h₂ : IsInfinitesimalGeneratorOf f₂ φ) :
    Set.EqOn f₁ f₂ (Metric.ball 0 1) := fun _ hz ↦
  tendsto_nhds_unique (h₁.tendsto_generator hz) (h₂.tendsto_generator hz)

private lemma re_conj_mul_nonneg_of_isInfinitesimalGeneratorOf {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ}
    (hφ : IsInfinitesimalGeneratorOf f φ) (hf0 : f 0 = 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 ≤ (starRingEnd ℂ z * f z).re := by
  have hnorm_le : ∀ t ≥ 0, ‖φ t z‖ ≤ ‖z‖ := fun t ht ↦
    IsSchwarzMap.norm_le_norm (isSchwarzMap_iff.mpr
      ⟨hφ.isHolomorphicSemigroup.differentiableOn ht, hφ.isHolomorphicSemigroup.mapsTo ht,
        hφ.apply_eq_of_map_eq_zero (mem_ball_self one_pos) hf0 ht⟩) hz
  have hd0 : HasDerivWithinAt (fun s : ℝ ↦ φ s z) (-f z) (Set.Ici 0) 0 := by
    simpa [hφ.isHolomorphicSemigroup.zero_apply hz] using hφ.hasDerivWithinAt hz (le_refl 0)
  have hnsq := hd0.norm_sq
  rw [hφ.isHolomorphicSemigroup.zero_apply hz, Complex.inner, mul_comm (-f z)] at hnsq
  have hd_nonpos : 2 * (starRingEnd ℂ z * -f z).re ≤ 0 :=
    le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hnsq).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := Ici 0 \ {0}) fun _ ht ↦ ⟨ht.le, ht.ne'⟩))
      (by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [slope_def_field, sub_zero, hφ.isHolomorphicSemigroup.zero_apply hz]
        exact div_nonpos_of_nonpos_of_nonneg
          (by nlinarith [hnorm_le t ht.le, norm_nonneg (φ t z), norm_nonneg z]) ht.le)
  rw [mul_neg, neg_re] at hd_nonpos
  linarith

/-- The canonical dilation semigroup `φ_t(z) = exp (-t) * z` on `Metric.ball 0 1`. -/
noncomputable def expNegSemigroup (t : ℝ) (z : ℂ) : ℂ := Complex.exp (-(t : ℂ)) * z

/-- Definitional formula for `Complex.expNegSemigroup`. -/
theorem expNegSemigroup_def :
    expNegSemigroup = fun (t : ℝ) (z : ℂ) ↦ Complex.exp (-(t : ℂ)) * z := by rfl

/-- Pointwise evaluation formula for `Complex.expNegSemigroup`. -/
@[simp, grind =]
theorem expNegSemigroup_apply (t : ℝ) (z : ℂ) :
    expNegSemigroup t z = Complex.exp (-(t : ℂ)) * z := by rfl

/-- Positive witness: `Complex.expNegSemigroup` is a one-parameter holomorphic semigroup. -/
theorem isHolomorphicSemigroup_expNegSemigroup : IsHolomorphicSemigroup expNegSemigroup := by
  refine ⟨fun t ht ↦ ⟨differentiableOn_id.const_mul _, fun z hz ↦ ?_⟩, fun z _ ↦ by simp,
    fun t _ s _ z _ ↦ by simp [Complex.exp_add, mul_assoc]; ring, ?_⟩
  · rw [mem_ball_zero_iff, expNegSemigroup_apply, norm_mul, Complex.norm_exp,
      show (-(t : ℂ)).re = -t by simp]
    nlinarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith), mem_ball_zero_iff.mp hz,
      norm_nonneg z]
  · refine TendstoUniformlyOn.tendstoLocallyUniformlyOn (Metric.tendstoUniformlyOn_iff.mpr ?_)
    intro ε hε
    have hlim : Tendsto (fun t : ℝ ↦ ‖Complex.exp (-(t : ℂ)) - 1‖) (𝓝[≥] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ ‖Complex.exp (-(t : ℂ)) - 1‖) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with t ht z hz
    rw [dist_comm, dist_eq_norm, expNegSemigroup_apply, id_eq,
      show Complex.exp (-(t : ℂ)) * z - z = (Complex.exp (-(t : ℂ)) - 1) * z by ring, norm_mul]
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg (Complex.exp (-(t : ℂ)) - 1), norm_nonneg z]

/-- Positive witness: `id` is the infinitesimal generator of `Complex.expNegSemigroup`. -/
theorem isInfinitesimalGeneratorOf_id_expNegSemigroup :
    IsInfinitesimalGeneratorOf id expNegSemigroup := by
  refine ⟨isHolomorphicSemigroup_expNegSemigroup, differentiableOn_id, fun z _ ↦ ?_,
    fun z _ t _ ↦ ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ))) (-1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.neg).cexp
    have hsl := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := {0}ᶜ) fun _ hs ↦ ne_of_gt hs)).neg
    simp only [neg_neg] at hsl
    have hsl' : Tendsto (fun s : ℝ ↦ (s : ℂ)⁻¹ * (1 - Complex.exp (-(s : ℂ)))) (𝓝[>] 0) (𝓝 1) :=
      hsl.congr' (eventually_nhdsWithin_of_forall fun _ _ ↦ by
        simp only [slope_def_module, sub_zero, ofReal_zero, neg_zero, Complex.exp_zero,
          Complex.real_smul, ofReal_inv]; ring)
    simpa [expNegSemigroup_apply, mul_sub, sub_mul, mul_assoc] using hsl'.mul_const z
  · have h1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ))) (-Complex.exp (-(t : ℂ))) t := by
      simpa [mul_neg_one] using ((hasDerivAt_id t).ofReal_comp.neg).cexp
    simpa [expNegSemigroup_apply, neg_mul] using (h1.mul_const z).hasDerivWithinAt

/-- Positive witness: `id` is an infinitesimal generator on `Metric.ball 0 1`. -/
theorem isInfinitesimalGenerator_id : IsInfinitesimalGenerator id :=
  isInfinitesimalGeneratorOf_id_expNegSemigroup.isInfinitesimalGenerator

/-- Negative witness: the constant family `1` is not a holomorphic semigroup. -/
theorem not_isHolomorphicSemigroup_const_one : ¬ IsHolomorphicSemigroup (fun _ _ ↦ (1 : ℂ)) :=
  fun h ↦ one_ne_zero (h.zero_apply (mem_ball_self one_pos))

/-- Negative witness: `-id` is not an infinitesimal generator on `Metric.ball 0 1`. -/
theorem not_isInfinitesimalGenerator_neg_id : ¬ IsInfinitesimalGenerator (-id) := by
  rintro ⟨φ, hφ⟩
  have h12 : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hnn := re_conj_mul_nonneg_of_isInfinitesimalGeneratorOf hφ (by simp) h12
  simp only [Pi.neg_apply, id_eq, map_div₀, map_one, map_ofNat] at hnn
  norm_num at hnn

/-- Positive non-vacuity witness for `Complex.IsHolomorphicSemigroup`. -/
theorem exists_isHolomorphicSemigroup : ∃ φ : ℝ → ℂ → ℂ, IsHolomorphicSemigroup φ :=
  ⟨expNegSemigroup, isHolomorphicSemigroup_expNegSemigroup⟩

/-- Negative non-tautology witness for `Complex.IsHolomorphicSemigroup`. -/
theorem exists_not_isHolomorphicSemigroup : ∃ φ : ℝ → ℂ → ℂ, ¬ IsHolomorphicSemigroup φ :=
  ⟨fun _ _ ↦ 1, not_isHolomorphicSemigroup_const_one⟩

/-- Positive non-vacuity witness for `Complex.IsInfinitesimalGenerator`. -/
theorem exists_isInfinitesimalGenerator : ∃ f : ℂ → ℂ, IsInfinitesimalGenerator f :=
  ⟨id, isInfinitesimalGenerator_id⟩

/-- Negative non-tautology witness for `Complex.IsInfinitesimalGenerator`. -/
theorem exists_not_isInfinitesimalGenerator : ∃ f : ℂ → ℂ, ¬ IsInfinitesimalGenerator f :=
  ⟨-id, not_isInfinitesimalGenerator_neg_id⟩

end SemigroupAndGenerator

/-! ### Berkson–Porta representation and full uniqueness -/

section BerksonPorta

/-- Berkson–Porta representation of `f : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1` with Denjoy–Wolff point
`τ ∈ Metric.closedBall 0 1` and Carathéodory factor `q`:
`f z = (z - τ) * (1 - z * starRingEnd ℂ τ) * q z`. -/
def HasBerksonPortaRepr (f : ℂ → ℂ) (τ : ℂ) (q : ℂ → ℂ) : Prop :=
  τ ∈ Metric.closedBall (0 : ℂ) 1 ∧ IsCaratheodoryOnDisc q ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (z - τ) * (1 - z * starRingEnd ℂ τ) * q z

/-- Definitional characterization of `Complex.HasBerksonPortaRepr`. -/
@[simp, grind =]
theorem hasBerksonPortaRepr_iff {f : ℂ → ℂ} {τ : ℂ} {q : ℂ → ℂ} :
    HasBerksonPortaRepr f τ q ↔
      τ ∈ Metric.closedBall (0 : ℂ) 1 ∧ IsCaratheodoryOnDisc q ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (z - τ) * (1 - z * starRingEnd ℂ τ) * q z := Iff.rfl

section BerksonPortaAPI

variable {f : ℂ → ℂ} {τ : ℂ} {q : ℂ → ℂ}

/-- Denjoy–Wolff point membership `τ ∈ Metric.closedBall 0 1`. -/
theorem HasBerksonPortaRepr.tau_mem_closedBall (h : HasBerksonPortaRepr f τ q) :
    τ ∈ Metric.closedBall (0 : ℂ) 1 := h.1

/-- Carathéodory class projection of `Complex.HasBerksonPortaRepr`. -/
theorem HasBerksonPortaRepr.isCaratheodoryOnDisc (h : HasBerksonPortaRepr f τ q) :
    IsCaratheodoryOnDisc q := h.2.1

/-- Pointwise Berkson–Porta factorization on `Metric.ball 0 1`. -/
theorem HasBerksonPortaRepr.apply_eq (h : HasBerksonPortaRepr f τ q) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : f z = (z - τ) * (1 - z * starRingEnd ℂ τ) * q z :=
  h.2.2 z hz

/-- Every function admitting a Berkson–Porta representation is holomorphic on `Metric.ball 0 1`. -/
theorem HasBerksonPortaRepr.differentiableOn (h : HasBerksonPortaRepr f τ q) :
    DifferentiableOn ℂ f (Metric.ball 0 1) :=
  (((differentiableOn_id.sub (differentiableOn_const τ)).mul
    ((differentiableOn_const 1).sub (differentiableOn_id.mul (differentiableOn_const _)))).mul
    (isCaratheodoryOnDisc_iff.mp h.isCaratheodoryOnDisc).1).congr fun _ hz ↦ h.apply_eq hz

private lemma q_ne_zero_of_hasBerksonPortaRepr (h : HasBerksonPortaRepr f τ q)
    (hne : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, f z₀ ≠ 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    q z ≠ 0 := by
  rcases h.isCaratheodoryOnDisc.re_pos_or_eq_im_mul_I with hpos | ⟨b, hb⟩
  · intro h0; have := hpos z hz; rw [h0, zero_re] at this; exact lt_irrefl 0 this
  · obtain ⟨z₀, hz₀, hfz₀⟩ := hne
    have hbne : b ≠ 0 := fun hb0 ↦ hfz₀ (by rw [h.apply_eq hz₀, hb z₀ hz₀, hb0]; simp)
    rw [hb z hz]; exact mul_ne_zero (ofReal_ne_zero.mpr hbne) I_ne_zero

end BerksonPortaAPI

private lemma tau_eq_of_norm_lt_one {f : ℂ → ℂ} {τ₁ τ₂ : ℂ} {q₁ q₂ : ℂ → ℂ}
    (h₁ : HasBerksonPortaRepr f τ₁ q₁) (h₂ : HasBerksonPortaRepr f τ₂ q₂)
    (hne : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, f z₀ ≠ 0) (hlt₁ : ‖τ₁‖ < 1) : τ₁ = τ₂ := by
  have hτ₁ : τ₁ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt₁
  have hf0 : f τ₁ = 0 := by rw [h₁.apply_eq hτ₁]; simp
  rw [h₂.apply_eq hτ₁] at hf0
  have hden : 1 - τ₁ * starRingEnd ℂ τ₂ ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one (by
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [mem_closedBall_zero_iff.mp h₂.tau_mem_closedBall, norm_nonneg τ₁,
        norm_nonneg τ₂])).ne_zero
  rcases mul_eq_zero.mp hf0 with hfac | hq0
  · exact (mul_eq_zero.mp hfac).elim sub_eq_zero.mp fun hd ↦ absurd hd hden
  · exact absurd hq0 (q_ne_zero_of_hasBerksonPortaRepr h₂ hne hτ₁)

private lemma boundary_arc_estimates {u : ℂ} (hu_norm : ‖u‖ = 1) (hu_ne : u ≠ 1) :
    let P : ℂ → ℂ := fun w ↦ (w - starRingEnd ℂ u) * (1 - u * w)
    let ε : ℝ := min (1 / 2) (‖1 - u‖ ^ 2 / 64)
    let wt : ℝ → ℂ := fun t ↦ 1 - (ε : ℂ) * (1 + (t : ℂ) * I)
    let H : ℝ → ℂ := fun t ↦ -P (wt t) / (1 - wt t) ^ 2
    (∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), wt t ∈ Metric.ball (0 : ℂ) 1) ∧
    (∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), (H t).re < 0) ∧
    (H (-(1 / 2))).im < 0 ∧ 0 < (H (1 / 2)).im ∧
    ContinuousOn (fun t ↦ (H t).im) (Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
  intro P ε wt H
  let A : ℝ := ‖1 - u‖ ^ 2
  have hA_pos : 0 < A := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne.symm))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε_leA : 16 * ε ≤ A / 4 := by linarith [min_le_right (1 / 2 : ℝ) (A / 64)]
  have hu_mul : u * starRingEnd ℂ u = 1 := by rw [mul_conj', hu_norm]; norm_num
  have hP1 : P 1 = (A : ℂ) := by
    dsimp only [P, A]
    rw [mul_one, ← normSq_eq_norm_sq, normSq_eq_conj_mul_self, map_sub, map_one]
  have hP_diff : ∀ w : ℂ, P w - P 1 = (w - 1) * (2 - u * (w + 1)) := fun w ↦ by
    dsimp only [P]; linear_combination (w - 1) * hu_mul
  have hwt_mem : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), wt t ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff]
    have hnsq : ‖wt t‖ ^ 2 = 1 - 2 * ε + ε ^ 2 * (1 + t ^ 2) := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp only [wt, sub_re, sub_im, one_re, one_im, mul_re, mul_im, add_re, add_im, ofReal_re,
        ofReal_im, I_re, I_im]; ring
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
    nlinarith [norm_nonneg (wt t)]
  let G : ℝ → ℂ := fun t ↦ ((1 - t ^ 2 : ℝ) - (2 * t : ℝ) * I) * P (wt t)
  have hH_eq : ∀ t : ℝ, H t = -(((ε ^ 2 * (1 + t ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) * G t := fun t ↦ by
    have hpos : (ε ^ 2 * (1 + t ^ 2) ^ 2 : ℝ) ≠ 0 := by positivity
    have hden : (1 - wt t) ^ 2 * (((1 - t ^ 2 : ℝ) : ℂ) - (2 * t : ℝ) * I) =
        ((ε ^ 2 * (1 + t ^ 2) ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [wt, pow_two] <;> ring
    have h1w_ne : (1 - wt t) ^ 2 ≠ 0 := fun h0 ↦
      ofReal_ne_zero.mpr hpos (by rw [← hden, h0, zero_mul])
    have hinv : ((1 - wt t) ^ 2)⁻¹ =
        (((1 - t ^ 2 : ℝ) : ℂ) - (2 * t : ℝ) * I) * (((ε ^ 2 * (1 + t ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) := by
      have hcast : (((ε ^ 2 * (1 + t ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) =
          (((ε ^ 2 * (1 + t ^ 2) ^ 2 : ℝ) : ℂ))⁻¹ := by push_cast; rfl
      rw [hcast]
      exact (eq_mul_inv_iff_mul_eq₀ (ofReal_ne_zero.mpr hpos)).mpr
        (by rw [← hden, inv_mul_cancel_left₀ h1w_ne])
    dsimp only [H, G]
    rw [div_eq_mul_inv, hinv]
    ring
  have hG_dist : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      ‖G t - ((1 - t ^ 2 : ℝ) - (2 * t : ℝ) * I) * (A : ℂ)‖ ≤ A / 4 := fun t ht ↦ by
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
    have hw1 : ‖wt t‖ ≤ 1 := (mem_ball_zero_iff.mp (hwt_mem t ht)).le
    have hsub : G t - ((1 - t ^ 2 : ℝ) - (2 * t : ℝ) * I) * (A : ℂ) =
        ((1 - t ^ 2 : ℝ) - (2 * t : ℝ) * I) * (P (wt t) - P 1) := by dsimp only [G]; rw [hP1]; ring
    rw [hsub, norm_mul, hP_diff, norm_mul]
    have hnorm_fac : ‖((1 - t ^ 2 : ℝ) : ℂ) - (2 * t : ℝ) * I‖ ≤ 2 := by
      have hsq : ‖((1 - t ^ 2 : ℝ) : ℂ) - (2 * t : ℝ) * I‖ ^ 2 = (1 + t ^ 2) ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]
        simp only [sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]; ring
      nlinarith [norm_nonneg (((1 - t ^ 2 : ℝ) : ℂ) - (2 * t : ℝ) * I)]
    have hw_sub : ‖wt t - 1‖ ≤ 2 * ε := by
      have hsq : ‖wt t - 1‖ ^ 2 = ε ^ 2 * (1 + t ^ 2) := by
        rw [← normSq_eq_norm_sq, normSq_apply]
        simp only [wt, sub_re, sub_im, one_re, one_im, mul_re, mul_im, add_re, add_im, ofReal_re,
          ofReal_im, I_re, I_im]; ring
      nlinarith [norm_nonneg (wt t - 1), sq_nonneg ε]
    have hbd : ‖2 - u * (wt t + 1)‖ ≤ 4 := by
      calc ‖2 - u * (wt t + 1)‖ ≤ ‖(2 : ℂ)‖ + ‖u * (wt t + 1)‖ := norm_sub_le _ _
        _ = 2 + ‖wt t + 1‖ := by rw [norm_mul, hu_norm, one_mul]; norm_num
        _ ≤ 2 + (‖wt t‖ + ‖(1 : ℂ)‖) := by gcongr; exact norm_add_le _ _
        _ ≤ 4 := by rw [norm_one]; linarith
    have h1 : ‖wt t - 1‖ * ‖2 - u * (wt t + 1)‖ ≤ 8 * ε := by
      nlinarith [norm_nonneg (wt t - 1), norm_nonneg (2 - u * (wt t + 1))]
    nlinarith [norm_nonneg (((1 - t ^ 2 : ℝ) : ℂ) - (2 * t : ℝ) * I),
      mul_nonneg (norm_nonneg (wt t - 1)) (norm_nonneg (2 - u * (wt t + 1)))]
  have hG0 : ∀ t : ℝ, (((1 - t ^ 2 : ℝ) - (2 * t : ℝ) * I) * (A : ℂ)).re = A * (1 - t ^ 2) ∧
      (((1 - t ^ 2 : ℝ) - (2 * t : ℝ) * I) * (A : ℂ)).im = -(2 * t * A) := fun t ↦ by
    simp only [mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im]
    constructor <;> ring
  refine ⟨hwt_mem, fun t ht ↦ ?_, ?_, ?_, ?_⟩
  · have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
    have hre := (abs_le.mp ((abs_re_le_norm _).trans (hG_dist t ht))).1
    rw [sub_re, (hG0 t).1] at hre
    have hGre : 0 < (G t).re := by nlinarith
    rw [hH_eq, neg_mul, neg_re, re_ofReal_mul]
    nlinarith [show (0 : ℝ) < (ε ^ 2 * (1 + t ^ 2) ^ 2)⁻¹ by positivity]
  · have hm := (abs_le.mp ((abs_im_le_norm _).trans (hG_dist (-(1 / 2)) (by norm_num)))).1
    rw [sub_im, (hG0 _).2] at hm
    have hGim : 0 < (G (-(1 / 2))).im := by linarith
    rw [hH_eq, neg_mul, neg_im, im_ofReal_mul]
    nlinarith [show (0 : ℝ) < (ε ^ 2 * (1 + (-(1 / 2 : ℝ)) ^ 2) ^ 2)⁻¹ by positivity]
  · have hp := (abs_le.mp ((abs_im_le_norm _).trans (hG_dist (1 / 2) (by norm_num)))).2
    rw [sub_im, (hG0 _).2] at hp
    have hGim : (G (1 / 2)).im < 0 := by linarith
    rw [hH_eq, neg_mul, neg_im, im_ofReal_mul]
    nlinarith [show (0 : ℝ) < (ε ^ 2 * (1 + (1 / 2 : ℝ) ^ 2) ^ 2)⁻¹ by positivity]
  · rw [show (fun t ↦ (H t).im) = fun t ↦ (-(((ε ^ 2 * (1 + t ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) * G t).im from
      funext fun t ↦ by rw [hH_eq]]
    exact (Continuous.continuousOn (by
      have hne : ∀ t : ℝ, ε ^ 2 * (1 + t ^ 2) ^ 2 ≠ 0 := fun _ ↦ by positivity
      fun_prop (disch := assumption)))

private lemma boundary_tau_contradiction {f : ℂ → ℂ} {τ₁ τ₂ : ℂ} {q₁ q₂ : ℂ → ℂ}
    (h₁ : HasBerksonPortaRepr f τ₁ q₁) (h₂ : HasBerksonPortaRepr f τ₂ q₂)
    (hne : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, f z₀ ≠ 0)
    (hn₁ : ‖τ₁‖ = 1) (hn₂ : ‖τ₂‖ = 1) (hτne : τ₁ ≠ τ₂) : False := by
  let u : ℂ := τ₁ * starRingEnd ℂ τ₂
  have hτ₁_mul : τ₁ * starRingEnd ℂ τ₁ = 1 := by rw [mul_conj', hn₁]; norm_num
  have hτ₂_mul : starRingEnd ℂ τ₂ * τ₂ = 1 := by rw [conj_mul', hn₂]; norm_num
  have hu_norm : ‖u‖ = 1 := by simp [u, hn₁, hn₂]
  have hu_ne : u ≠ 1 := fun hu1 ↦ hτne (by
    calc τ₁ = τ₁ * (starRingEnd ℂ τ₂ * τ₂) := by rw [hτ₂_mul, mul_one]
      _ = u * τ₂ := by simp only [u, mul_assoc]
      _ = τ₂ := by rw [hu1, one_mul])
  let P : ℂ → ℂ := fun w ↦ (w - starRingEnd ℂ u) * (1 - u * w)
  have hratio : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      q₁ (τ₁ * w) = (-P w / (1 - w) ^ 2) * q₂ (τ₁ * w) := fun w hw ↦ by
    have hz : τ₁ * w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, hn₁, one_mul]; exact mem_ball_zero_iff.mp hw
    have hτ₁_ne : τ₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hn₁; norm_num at hn₁
    have hfeq := (h₁.apply_eq hz).symm.trans (h₂.apply_eq hz)
    have hf1 : (τ₁ * w - τ₁) * (1 - τ₁ * w * starRingEnd ℂ τ₁) = -τ₁ * (1 - w) ^ 2 := by
      linear_combination -(τ₁ * w - τ₁) * w * hτ₁_mul
    have hf2 : (τ₁ * w - τ₂) * (1 - τ₁ * w * starRingEnd ℂ τ₂) = τ₁ * P w := by
      have hsub : τ₁ * starRingEnd ℂ u = τ₂ := by
        simp only [u, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        linear_combination τ₂ * hτ₁_mul
      dsimp only [P]
      calc (τ₁ * w - τ₂) * (1 - τ₁ * w * starRingEnd ℂ τ₂)
          = (τ₁ * w - τ₁ * starRingEnd ℂ u) * (1 - u * w) := by rw [hsub]; ring
        _ = τ₁ * ((w - starRingEnd ℂ u) * (1 - u * w)) := by ring
    rw [hf1, hf2] at hfeq
    have hmul : -(1 - w) ^ 2 * q₁ (τ₁ * w) = P w * q₂ (τ₁ * w) :=
      mul_left_cancel₀ hτ₁_ne (by linear_combination hfeq)
    have hsq : (1 - w) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hw)).ne_zero
    rw [div_mul_eq_mul_div, eq_div_iff hsq]
    linear_combination -hmul
  let ε : ℝ := min (1 / 2) (‖1 - u‖ ^ 2 / 64)
  let wt : ℝ → ℂ := fun t ↦ 1 - (ε : ℂ) * (1 + (t : ℂ) * I)
  let H : ℝ → ℂ := fun t ↦ -P (wt t) / (1 - wt t) ^ 2
  obtain ⟨hwt_mem, hH_re_neg, hH_im_neg, hH_im_pos, hcont⟩ := boundary_arc_estimates hu_norm hu_ne
  have htau_mem : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), τ₁ * wt t ∈ Metric.ball (0 : ℂ) 1 :=
    fun t ht ↦ by
      rw [mem_ball_zero_iff, norm_mul, hn₁, one_mul]
      exact mem_ball_zero_iff.mp (hwt_mem t ht)
  rcases h₁.isCaratheodoryOnDisc.re_pos_or_eq_im_mul_I with hpos₁ | ⟨b₁, hb₁⟩
  · rcases h₂.isCaratheodoryOnDisc.re_pos_or_eq_im_mul_I with hpos₂ | ⟨b₂, hb₂⟩
    · obtain ⟨t₀, ht₀, ht₀_im⟩ :=
        intermediate_value_Icc (by norm_num) hcont ⟨hH_im_neg.le, hH_im_pos.le⟩
      have hz₀ := htau_mem t₀ ht₀
      have hqeq : q₁ (τ₁ * wt t₀) = H t₀ * q₂ (τ₁ * wt t₀) := hratio (wt t₀) (hwt_mem t₀ ht₀)
      have hre1 : (q₁ (τ₁ * wt t₀)).re = (H t₀).re * (q₂ (τ₁ * wt t₀)).re := by
        rw [hqeq, mul_re, show (H t₀).im = 0 from ht₀_im, zero_mul, sub_zero]
      nlinarith [hpos₁ _ hz₀, hpos₂ _ hz₀, hH_re_neg t₀ ht₀]
    · have hb₂_ne : b₂ ≠ 0 := fun hb0 ↦ q_ne_zero_of_hasBerksonPortaRepr h₂ hne
        (mem_ball_self one_pos) (by rw [hb₂ 0 (mem_ball_self one_pos), hb0]; simp)
      have hq_re : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), 0 ≤ -(b₂ * (H t).im) := fun t ht ↦ by
        have hz := htau_mem t ht
        have hqeq : q₁ (τ₁ * wt t) = H t * q₂ (τ₁ * wt t) := hratio (wt t) (hwt_mem t ht)
        have hre : (q₁ (τ₁ * wt t)).re = -(b₂ * (H t).im) := by
          rw [hqeq, hb₂ _ hz, mul_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
        rw [← hre]; exact (hpos₁ _ hz).le
      rcases lt_or_gt_of_ne hb₂_ne with hlt | hgt <;>
        nlinarith [hq_re (-(1 / 2)) (by norm_num), hq_re (1 / 2) (by norm_num)]
  · have hb₁_ne : b₁ ≠ 0 := fun hb0 ↦ q_ne_zero_of_hasBerksonPortaRepr h₁ hne
      (mem_ball_self one_pos) (by rw [hb₁ 0 (mem_ball_self one_pos), hb0]; simp)
    have hq_re : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), 0 ≤ b₁ * (H t).im := fun t ht ↦ by
      have hz := htau_mem t ht
      have hHne : H t ≠ 0 := fun h0 ↦ by
        have hlt : (H t).re < 0 := hH_re_neg t ht
        rw [h0, zero_re] at hlt; exact lt_irrefl 0 hlt
      have hqeq : q₁ (τ₁ * wt t) = H t * q₂ (τ₁ * wt t) := hratio (wt t) (hwt_mem t ht)
      have hq2 : q₂ (τ₁ * wt t) = ((b₁ : ℂ) * I) / H t :=
        eq_div_of_mul_eq hHne (by rw [mul_comm, ← hb₁ _ hz]; exact hqeq.symm)
      have hre : (q₂ (τ₁ * wt t)).re = b₁ * (H t).im / normSq (H t) := by
        rw [hq2, div_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
      have hnn := (isCaratheodoryOnDisc_iff.mp h₂.isCaratheodoryOnDisc).2 _ hz
      rw [hre, div_nonneg_iff] at hnn
      exact hnn.elim And.left fun h ↦ by linarith [normSq_pos.mpr hHne]
    rcases lt_or_gt_of_ne hb₁_ne with hlt | hgt <;>
      nlinarith [hq_re (-(1 / 2)) (by norm_num), hq_re (1 / 2) (by norm_num)]

/-- **Uniqueness of the Denjoy–Wolff point in the Berkson–Porta representation.** Whenever `f` does
not vanish identically on `Metric.ball 0 1`, any two Berkson–Porta representations of `f` share the
same parameter `τ₁ = τ₂` (whether interior or on the unit circle). -/
theorem HasBerksonPortaRepr.tau_eq_of_ne_zero {f : ℂ → ℂ} {τ₁ τ₂ : ℂ} {q₁ q₂ : ℂ → ℂ}
    (h₁ : HasBerksonPortaRepr f τ₁ q₁) (h₂ : HasBerksonPortaRepr f τ₂ q₂)
    (hne : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, f z₀ ≠ 0) : τ₁ = τ₂ := by
  rcases (mem_closedBall_zero_iff.mp h₁.tau_mem_closedBall).lt_or_eq with hlt₁ | heq₁
  · exact tau_eq_of_norm_lt_one h₁ h₂ hne hlt₁
  · rcases (mem_closedBall_zero_iff.mp h₂.tau_mem_closedBall).lt_or_eq with hlt₂ | heq₂
    · exact (tau_eq_of_norm_lt_one h₂ h₁ hne hlt₂).symm
    · by_contra hτne; exact boundary_tau_contradiction h₁ h₂ hne heq₁ heq₂ hτne

/-- **Uniqueness of the Carathéodory factor in the Berkson–Porta representation.** Whenever `f` does
not vanish identically on `Metric.ball 0 1`, the Carathéodory factors of any two Berkson–Porta
representations agree on `Metric.ball 0 1`. -/
theorem HasBerksonPortaRepr.eqOn_of_ne_zero {f : ℂ → ℂ} {τ₁ τ₂ : ℂ} {q₁ q₂ : ℂ → ℂ}
    (h₁ : HasBerksonPortaRepr f τ₁ q₁) (h₂ : HasBerksonPortaRepr f τ₂ q₂)
    (hne : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, f z₀ ≠ 0) : Set.EqOn q₁ q₂ (Metric.ball 0 1) := by
  have hτ : τ₁ = τ₂ := h₁.tau_eq_of_ne_zero h₂ hne
  subst hτ
  have heq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ τ₁ → q₁ z = q₂ z := fun z hz hzne ↦
    mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hzne)
      (isUnit_one_sub_of_norm_lt_one (by
        rw [norm_mul, RCLike.norm_conj]
        nlinarith [mem_ball_zero_iff.mp hz, mem_closedBall_zero_iff.mp h₁.tau_mem_closedBall,
          norm_nonneg z, norm_nonneg τ₁])).ne_zero)
      ((h₁.apply_eq hz).symm.trans (h₂.apply_eq hz))
  intro z hz
  by_cases hzne : z = τ₁
  · subst hzne
    have hc₁ := ((isCaratheodoryOnDisc_iff.mp h₁.isCaratheodoryOnDisc).1.differentiableAt
      (isOpen_ball.mem_nhds hz)).continuousAt
    have hc₂ := ((isCaratheodoryOnDisc_iff.mp h₂.isCaratheodoryOnDisc).1.differentiableAt
      (isOpen_ball.mem_nhds hz)).continuousAt
    have hev : q₂ =ᶠ[𝓝[≠] z] q₁ := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz), self_mem_nhdsWithin] with w
        hw hne'
      exact (heq_ne w hw hne').symm
    exact tendsto_nhds_unique (hc₁.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc₂.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
  · exact heq_ne z hz hzne

/-- Positive witness: `id` has the Berkson–Porta representation with `τ = 0` and `q = 1`. -/
theorem hasBerksonPortaRepr_id : HasBerksonPortaRepr id 0 (fun _ ↦ 1) :=
  ⟨mem_closedBall_self zero_le_one,
    isCaratheodoryOnDisc_iff.mpr ⟨differentiableOn_const 1, fun _ _ ↦ by simp⟩,
    fun z _ ↦ by simp⟩

/-- Negative witness: `-id` admits no Berkson–Porta representation. -/
theorem not_hasBerksonPortaRepr_neg_id : ¬ ∃ τ q, HasBerksonPortaRepr (-id) τ q := by
  rintro ⟨τ, q, h⟩
  have h12 : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hne : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, (-id) z₀ ≠ 0 := ⟨1 / 2, h12, by simp⟩
  by_cases hτ : τ = 0
  · subst hτ
    have hq := h.apply_eq h12
    simp only [Pi.neg_apply, id_eq, sub_zero, map_zero, mul_zero] at hq
    have hq12 : q (1 / 2) = -1 :=
      mul_left_cancel₀ (show (1 / 2 : ℂ) ≠ 0 by norm_num) (by linear_combination -hq)
    have hre := (isCaratheodoryOnDisc_iff.mp h.isCaratheodoryOnDisc).2 (1 / 2) h12
    rw [hq12] at hre; norm_num at hre
  · have h0 := h.apply_eq (mem_ball_self one_pos)
    simp only [Pi.neg_apply, id_eq, neg_zero, zero_sub, zero_mul, sub_zero, mul_one] at h0
    exact (mul_eq_zero.mp h0.symm).elim (fun hnt ↦ hτ (neg_eq_zero.mp hnt))
      (q_ne_zero_of_hasBerksonPortaRepr h hne (mem_ball_self one_pos))

/-- Positive non-vacuity witness for `Complex.HasBerksonPortaRepr`. -/
theorem exists_hasBerksonPortaRepr : ∃ f τ q, HasBerksonPortaRepr f τ q :=
  ⟨id, 0, fun _ ↦ 1, hasBerksonPortaRepr_id⟩

/-- Negative non-tautology witness for `Complex.HasBerksonPortaRepr`. -/
theorem exists_not_hasBerksonPortaRepr : ∃ f : ℂ → ℂ, ∀ τ q, ¬ HasBerksonPortaRepr f τ q :=
  ⟨-id, fun τ q h ↦ not_hasBerksonPortaRepr_neg_id ⟨τ, q, h⟩⟩

end BerksonPorta

/-! ### Normalized generator class $\mathcal{G}_0$, starlike linearizer, and canonical semigroup -/

section NormalizedGeneratorAndLinearizer

/-- The normalized generator class $\mathcal{G}_0$: normalized analytic functions `f` on
`Metric.ball (0 : ℂ) 1` whose difference quotient `dslope f 0` lies in
`Complex.IsNormalizedCaratheodory`. -/
def IsNormalizedGenerator (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ IsNormalizedCaratheodory (dslope f 0)

/-- Definitional characterization of `Complex.IsNormalizedGenerator`. -/
@[simp, grind =]
theorem isNormalizedGenerator_iff {f : ℂ → ℂ} :
    IsNormalizedGenerator f ↔ IsNormalizedAnalytic f ∧ IsNormalizedCaratheodory (dslope f 0) :=
  Iff.rfl

section NormalizedGeneratorAPI

variable {f : ℂ → ℂ}

/-- Normalized analytic projection of `Complex.IsNormalizedGenerator`. -/
theorem IsNormalizedGenerator.isNormalizedAnalytic (hf : IsNormalizedGenerator f) :
    IsNormalizedAnalytic f := hf.1

/-- Normalized Carathéodory projection of `dslope f 0`. -/
theorem IsNormalizedGenerator.isNormalizedCaratheodory_dslope (hf : IsNormalizedGenerator f) :
    IsNormalizedCaratheodory (dslope f 0) := hf.2

/-- Every normalized generator is holomorphic on `Metric.ball 0 1`. -/
theorem IsNormalizedGenerator.differentiableOn (hf : IsNormalizedGenerator f) :
    DifferentiableOn ℂ f (Metric.ball 0 1) := hf.isNormalizedAnalytic.differentiableOn

/-- Every normalized generator vanishes at `0`. -/
theorem IsNormalizedGenerator.map_zero (hf : IsNormalizedGenerator f) : f 0 = 0 :=
  hf.isNormalizedAnalytic.map_zero

/-- Every normalized generator has derivative `1` at `0`. -/
theorem IsNormalizedGenerator.deriv_zero (hf : IsNormalizedGenerator f) : deriv f 0 = 1 :=
  hf.isNormalizedAnalytic.deriv_zero

/-- Every normalized generator satisfies `0 < (f z / z).re` for `z ∈ Metric.ball 0 1 \ {0}`. -/
theorem IsNormalizedGenerator.re_div_pos (hf : IsNormalizedGenerator f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hne : z ≠ 0) : 0 < (f z / z).re := by
  rw [← hf.isNormalizedAnalytic.dslope_eq_div hne]
  exact hf.isNormalizedCaratheodory_dslope.re_pos hz

/-- Characterization of `Complex.IsNormalizedGenerator` via `0 < (f z / z).re` on
`Metric.ball 0 1 \ {0}`. -/
theorem isNormalizedGenerator_iff_re_div_pos (hf : IsNormalizedAnalytic f) :
    IsNormalizedGenerator f ↔ ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, 0 < (f z / z).re := by
  refine ⟨fun h _ hz ↦ h.re_div_pos hz.1 hz.2, fun hpos ↦ ⟨hf, isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_iff.mpr ⟨hf.differentiableOn_dslope, fun z hz ↦ ?_⟩, hf.dslope_zero⟩⟩⟩
  by_cases hz0 : z = 0
  · subst hz0; rw [hf.dslope_zero]; norm_num
  · rw [hf.dslope_eq_div hz0]; exact (hpos z ⟨hz, hz0⟩).le

/-- Characterization of `Complex.IsNormalizedGenerator` via Berkson–Porta representations at
`τ = 0`. -/
theorem isNormalizedGenerator_iff_hasBerksonPortaRepr_zero (hf : IsNormalizedAnalytic f) :
    IsNormalizedGenerator f ↔ ∃ q : ℂ → ℂ, HasBerksonPortaRepr f 0 q := by
  refine ⟨fun h ↦ ⟨dslope f 0, mem_closedBall_self zero_le_one,
    (isNormalizedCaratheodory_iff.mp h.isNormalizedCaratheodory_dslope).1,
    fun z _ ↦ by simpa using hf.eq_mul_dslope z⟩, ?_⟩
  rintro ⟨q, hq⟩
  refine ⟨hf, isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_iff.mpr ⟨hf.differentiableOn_dslope, fun z hz ↦ ?_⟩, hf.dslope_zero⟩⟩
  by_cases hz0 : z = 0
  · subst hz0; rw [hf.dslope_zero]; norm_num
  · have hfz := hq.apply_eq hz
    simp only [sub_zero, map_zero, mul_zero, mul_one] at hfz
    rw [hf.dslope_eq_div hz0, hfz, mul_div_cancel_left₀ _ hz0]
    exact (isCaratheodoryOnDisc_iff.mp hq.isCaratheodoryOnDisc).2 z hz

end NormalizedGeneratorAPI

/-- Positive witness: `id` belongs to `Complex.IsNormalizedGenerator`. -/
theorem isNormalizedGenerator_id : IsNormalizedGenerator id :=
  (isNormalizedGenerator_iff_re_div_pos isNormalizedAnalytic_id).mpr fun _ hz ↦ by
    simp [div_self hz.2]

/-- Negative witness: `1` does not belong to `Complex.IsNormalizedGenerator`. -/
theorem not_isNormalizedGenerator_const_one : ¬ IsNormalizedGenerator (fun _ ↦ 1) :=
  fun h ↦ not_isNormalizedAnalytic_const 1 h.isNormalizedAnalytic

/-- Positive non-vacuity witness for `Complex.IsNormalizedGenerator`. -/
theorem exists_isNormalizedGenerator : ∃ f : ℂ → ℂ, IsNormalizedGenerator f :=
  ⟨id, isNormalizedGenerator_id⟩

/-- Negative non-tautology witness for `Complex.IsNormalizedGenerator`. -/
theorem exists_not_isNormalizedGenerator : ∃ f : ℂ → ℂ, ¬ IsNormalizedGenerator f :=
  ⟨fun _ ↦ 1, not_isNormalizedGenerator_const_one⟩

/-- The starlike Koenigs linearizer `h(z) = z * exp (∫_0^z dslope (p⁻¹) 0)` solving
`h'(z) * z * p(z) = h(z)` with `h(0) = 0` and `h'(0) = 1`. -/
noncomputable def starlikeLinearizer (p : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * Complex.exp (Complex.wedgeIntegral 0 z (dslope (fun w ↦ (p w)⁻¹) 0))

/-- Definitional formula for `Complex.starlikeLinearizer`. -/
theorem starlikeLinearizer_def (p : ℂ → ℂ) (z : ℂ) :
    starlikeLinearizer p z =
      z * Complex.exp (Complex.wedgeIntegral 0 z (dslope (fun w ↦ (p w)⁻¹) 0)) := by rfl

/-- The starlike linearizer vanishes at `0`. -/
@[simp, grind =]
theorem starlikeLinearizer_zero (p : ℂ → ℂ) : starlikeLinearizer p 0 = 0 := by
  simp [starlikeLinearizer_def]

private lemma hasDerivAt_starlikeLinearizer {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (starlikeLinearizer p)
      (Complex.exp (Complex.wedgeIntegral 0 z (dslope (fun w ↦ (p w)⁻¹) 0)) * (p z)⁻¹) z := by
  have hq : DifferentiableOn ℂ (dslope (fun w ↦ (p w)⁻¹) 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp.inv).1).1
  have hd : HasDerivAt (starlikeLinearizer p) _ z :=
    (hasDerivAt_id z).mul (hq.isConservativeOn.hasDerivAt_wedgeIntegral hq.continuousOn hz).cexp
  refine hd.congr_deriv ?_
  have hslope := sub_smul_dslope (fun w ↦ (p w)⁻¹) 0 z
  rw [sub_zero, smul_eq_mul, (isNormalizedCaratheodory_iff.mp hp).2, inv_one] at hslope
  rw [← show 1 + z * dslope (fun w ↦ (p w)⁻¹) 0 z = (p z)⁻¹ by linear_combination hslope]
  simp only [id_eq]; ring

/-- For `IsNormalizedCaratheodory p`, `starlikeLinearizer p` is holomorphic on `Metric.ball 0 1`.
-/
theorem differentiableOn_starlikeLinearizer {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    DifferentiableOn ℂ (starlikeLinearizer p) (Metric.ball 0 1) := fun _ hz ↦
  (hasDerivAt_starlikeLinearizer hp hz).differentiableAt.differentiableWithinAt

/-- For `IsNormalizedCaratheodory p`, `deriv (starlikeLinearizer p) 0 = 1`. -/
theorem deriv_starlikeLinearizer_zero {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    deriv (starlikeLinearizer p) 0 = 1 := by
  rw [(hasDerivAt_starlikeLinearizer hp (mem_ball_self one_pos)).deriv,
    show Complex.wedgeIntegral 0 0 (dslope (fun w ↦ (p w)⁻¹) 0) = 0 by
      simp [Complex.wedgeIntegral], (isNormalizedCaratheodory_iff.mp hp).2]
  simp

/-- **Linearizer differential equation.** For `IsNormalizedCaratheodory p` and
`z ∈ Metric.ball 0 1`, `deriv (starlikeLinearizer p) z * (z * p z) = starlikeLinearizer p z`. -/
theorem mul_deriv_starlikeLinearizer_eq {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (starlikeLinearizer p) z * (z * p z) = starlikeLinearizer p z := by
  rw [(hasDerivAt_starlikeLinearizer hp hz).deriv, starlikeLinearizer_def]
  calc Complex.exp (Complex.wedgeIntegral 0 z (dslope (fun w ↦ (p w)⁻¹) 0)) * (p z)⁻¹ *
        (z * p z)
      = z * Complex.exp (Complex.wedgeIntegral 0 z (dslope (fun w ↦ (p w)⁻¹) 0)) *
          ((p z)⁻¹ * p z) := by ring
    _ = z * Complex.exp (Complex.wedgeIntegral 0 z (dslope (fun w ↦ (p w)⁻¹) 0)) := by
        rw [inv_mul_cancel₀ (hp.ne_zero hz), mul_one]

private lemma exists_lipschitzOnWith_rotated_vf {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    (β : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ R : ℝ, 0 ≤ R ∧ R < 1 ∧ r ≤ R ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fun w ↦ -(Complex.exp ((β : ℂ) * I) * (w * p w)))
        (Metric.closedBall 0 R) := by
  have hv_diff : DifferentiableOn ℂ (fun w ↦ -(Complex.exp ((β : ℂ) * I) * (w * p w)))
      (Metric.ball 0 1) :=
    ((differentiableOn_id.mul
      (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1).const_mul _).neg
  obtain ⟨K, hv_lip⟩ := exists_lipschitzOnWith_closedBall_of_differentiableOn hv_diff
    (show (1 + r) / 2 < 1 by linarith)
  exact ⟨(1 + r) / 2, by linarith, by linarith, by linarith, K, hv_lip⟩

private lemma globalSolution_rotated_ode_spec {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {β : ℝ} (hβ : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (Complex.exp ((β : ℂ) * I) * p w).re)
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) {K : ℝ≥0}
    (hv_lip : LipschitzOnWith K (fun w ↦ -(Complex.exp ((β : ℂ) * I) * (w * p w)))
      (Metric.closedBall 0 R))
    {z : ℂ} (hzR : ‖z‖ ≤ R) :
    let v_cut := (fun w ↦ -(Complex.exp ((β : ℂ) * I) * (w * p w))) ∘ TauCeti.radialRetraction R
    let hv_cut := hv_lip.comp_radialRetraction hR0
    let γ := ODE.globalSolution v_cut hv_cut z
    γ 0 = z ∧ (∀ t ≥ 0, ‖γ t‖ ≤ ‖z‖) ∧
      (∀ t ≥ 0, HasDerivAt γ (-(Complex.exp ((β : ℂ) * I) * (γ t * p (γ t)))) t) ∧
      (∀ t ≥ 0, starlikeLinearizer p (γ t) =
        Complex.exp (-(t : ℂ) * Complex.exp ((β : ℂ) * I)) * starlikeLinearizer p z) := by
  intro v_cut hv_cut γ
  have hγ0 : γ 0 = z := ODE.globalSolution_zero v_cut hv_cut z
  have hN_anti : Antitone (fun s ↦ ‖γ s‖ ^ 2) :=
    antitone_of_deriv_nonpos (fun t ↦
      (ODE.hasDerivAt_globalSolution v_cut hv_cut z t).norm_sq.differentiableAt)
      fun t ↦ by
        rw [(ODE.hasDerivAt_globalSolution v_cut hv_cut z t).norm_sq.deriv, Complex.inner,
          mul_comm (v_cut _)]
        let u := γ t; let uR := TauCeti.radialRetraction R u; let c : ℝ := min 1 (R / ‖u‖)
        have hc_nn : 0 ≤ c := le_min zero_le_one (div_nonneg hR0 (norm_nonneg u))
        have huR_mem := closedBall_subset_ball hR1 (TauCeti.radialRetraction_mem_closedBall hR0 u)
        have hret : uR = (c : ℂ) * u := by
          rw [show uR = TauCeti.radialRetraction R u from rfl, TauCeti.radialRetraction_def,
            Complex.real_smul]
        have huu : starRingEnd ℂ u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by rw [conj_mul']; push_cast; rfl
        have hmul : starRingEnd ℂ u * v_cut u =
            -(((c * ‖u‖ ^ 2 : ℝ) : ℂ) * (Complex.exp ((β : ℂ) * I) * p uR)) :=
          calc starRingEnd ℂ u * v_cut u
              = starRingEnd ℂ u * -(Complex.exp ((β : ℂ) * I) * (uR * p uR)) := rfl
            _ = starRingEnd ℂ u * -(Complex.exp ((β : ℂ) * I) * (((c : ℂ) * u) * p uR)) :=
                congrArg (fun x ↦
                  starRingEnd ℂ u * -(Complex.exp ((β : ℂ) * I) * (x * p uR))) hret
            _ = -(starRingEnd ℂ u * u * (c : ℂ) * (Complex.exp ((β : ℂ) * I) * p uR)) := by ring
            _ = -(((c * ‖u‖ ^ 2 : ℝ) : ℂ) * (Complex.exp ((β : ℂ) * I) * p uR)) := by
                rw [huu]; push_cast; ring
        rw [hmul, neg_re, re_ofReal_mul]
        nlinarith [hβ _ huR_mem, mul_nonneg hc_nn (sq_nonneg ‖u‖)]
  have hnorm_le : ∀ t ≥ 0, ‖γ t‖ ≤ ‖z‖ := fun t ht ↦ by
    have hsq : ‖γ t‖ ^ 2 ≤ ‖z‖ ^ 2 := by simpa [hγ0] using hN_anti ht
    nlinarith [norm_nonneg (γ t), norm_nonneg z]
  have hderiv : ∀ t ≥ 0,
      HasDerivAt γ (-(Complex.exp ((β : ℂ) * I) * (γ t * p (γ t)))) t := fun t ht ↦ by
    refine (ODE.hasDerivAt_globalSolution v_cut hv_cut z t).congr_deriv ?_
    have hfix := TauCeti.radialRetraction_of_norm_le ((hnorm_le t ht).trans hzR)
    change -(Complex.exp ((β : ℂ) * I) *
      (TauCeti.radialRetraction R (γ t) * p (TauCeti.radialRetraction R (γ t)))) = _
    rw [hfix]
  refine ⟨hγ0, hnorm_le, hderiv, fun t ht ↦ ?_⟩
  let cβ : ℂ := Complex.exp ((β : ℂ) * I)
  let F : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * cβ) * starlikeLinearizer p (γ s)
  have hF_deriv : ∀ s ≥ 0, HasDerivAt F 0 s := fun s hs ↦ by
    have hγs : γ s ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr ((hnorm_le s hs).trans_lt (hzR.trans_lt hR1))
    have hd1 : HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * cβ))
        (Complex.exp ((s : ℂ) * cβ) * cβ) s := by
      simpa using (((hasDerivAt_id s).ofReal_comp.mul_const cβ).cexp)
    have hd2 : HasDerivAt (fun r : ℝ ↦ starlikeLinearizer p (γ r))
        (-(cβ * starlikeLinearizer p (γ s))) s :=
      ((hasDerivAt_starlikeLinearizer hp hγs).scomp s (hderiv s hs)).congr_deriv (by
        rw [smul_eq_mul, ← (hasDerivAt_starlikeLinearizer hp hγs).deriv]
        linear_combination -cβ * mul_deriv_starlikeLinearizer_eq hp hγs)
    exact (hd1.mul hd2).congr_deriv (by ring)
  have hFt : F t = F 0 :=
    (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hF_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ((hF_deriv s hs).hasFDerivAt.hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_Ici 0 s hs) ▸ by simp) ht (le_refl 0)
  dsimp only [F] at hFt
  rw [ofReal_zero, zero_mul, Complex.exp_zero, one_mul, hγ0] at hFt
  calc starlikeLinearizer p (γ t)
      = Complex.exp (-(t : ℂ) * cβ) * (Complex.exp ((t : ℂ) * cβ) *
          starlikeLinearizer p (γ t)) := by
        rw [← mul_assoc, ← Complex.exp_add, show -(t : ℂ) * cβ + (t : ℂ) * cβ = 0 by ring,
          Complex.exp_zero, one_mul]
    _ = Complex.exp (-(t : ℂ) * cβ) * starlikeLinearizer p z := by rw [hFt]

/-- **Rotated ODE flow for a normalized Carathéodory function.** If `IsNormalizedCaratheodory p`
and `0 ≤ (Complex.exp (β * I) * p w).re` on `Metric.ball 0 1`, then through every
`z ∈ Metric.ball 0 1` there is a forward-invariant trajectory `γ` staying in
`Metric.closedBall 0 ‖z‖`, solving `γ' t = -(exp (β * I) * γ t * p (γ t))`, and linearized by
`starlikeLinearizer p`. -/
theorem exists_rotated_ode_flow_of_re_exp_mul_nonneg {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {β : ℝ}
    (hβ : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (Complex.exp ((β : ℂ) * I) * p w).re)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ∃ γ : ℝ → ℂ, γ 0 = z ∧
      (∀ t ≥ 0, ‖γ t‖ ≤ ‖z‖) ∧
      (∀ t ≥ 0, HasDerivAt γ (-(Complex.exp ((β : ℂ) * I) * (γ t * p (γ t)))) t) ∧
      (∀ t ≥ 0, starlikeLinearizer p (γ t) =
        Complex.exp (-(t : ℂ) * Complex.exp ((β : ℂ) * I)) * starlikeLinearizer p z) := by
  obtain ⟨R, hR0, hR1, hzR, K, hv_lip⟩ :=
    exists_lipschitzOnWith_rotated_vf hp β (norm_nonneg z) (mem_ball_zero_iff.mp hz)
  exact ⟨_, globalSolution_rotated_ode_spec hp hβ hR0 hR1 hv_lip hzR⟩

private lemma norm_sq_decay_of_ode {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) {z : ℂ} {γ : ℝ → ℂ} (hzR : ‖z‖ ≤ R) (hγ0 : γ 0 = z)
    (hγn : ∀ t ≥ 0, ‖γ t‖ ≤ ‖z‖)
    (hγd : ∀ t ≥ 0, HasDerivAt γ (-(Complex.exp (((0 : ℝ) : ℂ) * I) * (γ t * p (γ t)))) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖γ t‖ ^ 2 ≤ Real.exp (-(2 * ((1 - R) / (1 + R)) * t)) * ‖z‖ ^ 2 := by
  let c : ℝ := (1 - R) / (1 + R)
  let E : ℝ → ℝ := fun s ↦ Real.exp (2 * c * s) * ‖γ s‖ ^ 2
  have hEd : ∀ s ≥ 0, HasDerivAt E
      (Real.exp (2 * c * s) * (2 * c * ‖γ s‖ ^ 2 - 2 * ‖γ s‖ ^ 2 * (p (γ s)).re)) s :=
    fun s hs ↦ by
      have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * c * r))
          (Real.exp (2 * c * s) * (2 * c)) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 * c)).exp
      have hd2 : HasDerivAt (fun r ↦ ‖γ r‖ ^ 2) (-(2 * ‖γ s‖ ^ 2 * (p (γ s)).re)) s := by
        refine (hγd s hs).norm_sq.congr_deriv ?_
        have huu : starRingEnd ℂ (γ s) * γ s = ((‖γ s‖ ^ 2 : ℝ) : ℂ) := by
          rw [conj_mul']; push_cast; rfl
        have hmul : starRingEnd ℂ (γ s) * -(Complex.exp (((0 : ℝ) : ℂ) * I) * (γ s * p (γ s))) =
            -(((‖γ s‖ ^ 2 : ℝ) : ℂ) * p (γ s)) := by
          simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
          linear_combination -p (γ s) * huu
        rw [Complex.inner, mul_comm (-_), hmul, neg_re, re_ofReal_mul]; ring
      exact (hd1.mul hd2).congr_deriv (by ring)
  have hE_anti : AntitoneOn E (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s hs ↦ (hEd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hEd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs0 : 0 ≤ s := interior_subset hs
        rw [(hEd s hs0).deriv]
        have h1 := (isNormalizedCaratheodory_iff.mp hp).1.re_zero_mul_one_sub_div_one_add_le_re
          (mem_ball_zero_iff.mpr ((hγn s hs0).trans_lt (hzR.trans_lt hR1)))
        rw [(isNormalizedCaratheodory_iff.mp hp).2, one_re, one_mul] at h1
        have hp_lb : c ≤ (p (γ s)).re := le_trans (by
          dsimp only [c]; rw [div_le_div_iff₀ (by linarith) (by linarith [norm_nonneg (γ s)])]
          nlinarith [(hγn s hs0).trans hzR]) h1
        nlinarith [mul_le_mul_of_nonneg_left hp_lb (sq_nonneg ‖γ s‖), Real.exp_pos (2 * c * s)]
  have hle : E t ≤ E 0 := hE_anti (le_refl 0) ht ht
  dsimp only [E] at hle; rw [mul_zero, Real.exp_zero, one_mul, hγ0] at hle
  calc ‖γ t‖ ^ 2 = Real.exp (-(2 * c * t)) * (Real.exp (2 * c * t) * ‖γ t‖ ^ 2) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(2 * c * t)) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- **Global univalence of the starlike linearizer.** For every `IsNormalizedCaratheodory p`,
`starlikeLinearizer p` is injective on `Metric.ball 0 1`. -/
theorem injOn_starlikeLinearizer {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    Set.InjOn (starlikeLinearizer p) (Metric.ball 0 1) := by
  have hcont_d : ContinuousAt (deriv (starlikeLinearizer p)) 0 :=
    (((differentiableOn_starlikeLinearizer hp).deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((Complex.continuous_re.continuousAt.comp hcont_d).eventually
      (lt_mem_nhds (by rw [deriv_starlikeLinearizer_zero hp]; norm_num :
        0 < (deriv (starlikeLinearizer p) 0).re)))
  have hlocal_inj := (convex_ball (0 : ℂ) δ).injOn_of_re_mul_deriv_pos (1 : ℂ) fun w hw ↦ by
    simpa using hδ_ball w hw
  intro z₁ hz₁ z₂ hz₂ hlin_eq
  obtain ⟨R, hR0, hR1, hmaxR, K, hv_lip⟩ := exists_lipschitzOnWith_rotated_vf hp 0
    (le_trans (norm_nonneg z₁) (le_max_left _ _))
    (max_lt (mem_ball_zero_iff.mp hz₁) (mem_ball_zero_iff.mp hz₂))
  have hz₁R : ‖z₁‖ ≤ R := (le_max_left _ _).trans hmaxR
  have hz₂R : ‖z₂‖ ≤ R := (le_max_right _ _).trans hmaxR
  have hβ0 : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      0 ≤ (Complex.exp (((0 : ℝ) : ℂ) * I) * p w).re := fun w hw ↦ by
    simpa using (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).2 w hw
  let v_cut := (fun w ↦ -(Complex.exp (((0 : ℝ) : ℂ) * I) * (w * p w))) ∘
    TauCeti.radialRetraction R
  let hv_cut := hv_lip.comp_radialRetraction hR0
  let γ₁ := ODE.globalSolution v_cut hv_cut z₁; let γ₂ := ODE.globalSolution v_cut hv_cut z₂
  obtain ⟨hγ₁0, hγ₁_norm, hγ₁_deriv, hγ₁_lin⟩ :=
    globalSolution_rotated_ode_spec hp hβ0 hR0 hR1 hv_lip hz₁R
  obtain ⟨hγ₂0, hγ₂_norm, hγ₂_deriv, hγ₂_lin⟩ :=
    globalSolution_rotated_ode_spec hp hβ0 hR0 hR1 hv_lip hz₂R
  have hc_pos : 0 < (1 - R) / (1 + R) := div_pos (by linarith) (by linarith)
  have hlim_exp : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * ((1 - R) / (1 + R)) * t)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * ((1 - R) / (1 + R)))))
  obtain ⟨T, hT_mem⟩ :=
    (hlim_exp.eventually (gt_mem_nhds (by positivity : 0 < δ ^ 2))).exists_forall_of_atTop
  let T₀ : ℝ := max T 0
  have hT₀_nn : 0 ≤ T₀ := le_max_right T 0
  have hT₀_lt := hT_mem T₀ (le_max_left T 0)
  have hmem_δ : ∀ (z : ℂ) (γ : ℝ → ℂ), z ∈ Metric.ball (0 : ℂ) 1 → ‖z‖ ≤ R → γ 0 = z →
      (∀ t ≥ 0, ‖γ t‖ ≤ ‖z‖) →
      (∀ t ≥ 0, HasDerivAt γ (-(Complex.exp (((0 : ℝ) : ℂ) * I) * (γ t * p (γ t)))) t) →
      γ T₀ ∈ Metric.ball (0 : ℂ) δ := fun z γ hz hzR h0 hn hd ↦ by
    rw [mem_ball_zero_iff]
    have hsq := norm_sq_decay_of_ode hp hR0 hR1 hzR h0 hn hd hT₀_nn
    have h1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    nlinarith [norm_nonneg (γ T₀), Real.exp_pos (-(2 * ((1 - R) / (1 + R)) * T₀))]
  have hγ_eq : γ₁ T₀ = γ₂ T₀ := hlocal_inj
    (hmem_δ z₁ γ₁ hz₁ hz₁R hγ₁0 hγ₁_norm hγ₁_deriv)
    (hmem_δ z₂ γ₂ hz₂ hz₂R hγ₂0 hγ₂_norm hγ₂_deriv)
    (by rw [hγ₁_lin T₀ hT₀_nn, hγ₂_lin T₀ hT₀_nn, hlin_eq])
  calc z₁ = γ₁ (T₀ + (-T₀)) := by simp [γ₁]
    _ = ODE.globalSolution v_cut hv_cut (γ₁ T₀) (-T₀) :=
        ODE.globalSolution_add v_cut hv_cut z₁ T₀ (-T₀)
    _ = ODE.globalSolution v_cut hv_cut (γ₂ T₀) (-T₀) := by rw [hγ_eq]
    _ = γ₂ (T₀ + (-T₀)) := (ODE.globalSolution_add v_cut hv_cut z₂ T₀ (-T₀)).symm
    _ = z₂ := by simp [γ₂]

/-- **Sector invariance of the starlike image.** If `IsNormalizedCaratheodory p` and
`0 ≤ (Complex.exp (β * I) * p w).re` on `Metric.ball 0 1`, then for `t ≥ 0` and
`z ∈ Metric.ball 0 1`, `Complex.exp (-t * exp (β * I)) * starlikeLinearizer p z` lies in
`starlikeLinearizer p '' Metric.ball 0 1`. -/
theorem exp_neg_mul_starlikeLinearizer_mem_image {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {β : ℝ} (hβ : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (Complex.exp ((β : ℂ) * I) * p w).re)
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.exp (-(t : ℂ) * Complex.exp ((β : ℂ) * I)) * starlikeLinearizer p z ∈
      starlikeLinearizer p '' Metric.ball (0 : ℂ) 1 := by
  obtain ⟨γ, _, hnorm, _, hlin⟩ := exists_rotated_ode_flow_of_re_exp_mul_nonneg hp hβ hz
  exact ⟨γ t, mem_ball_zero_iff.mpr ((hnorm t ht).trans_lt (mem_ball_zero_iff.mp hz)), hlin t ht⟩

private lemma exp_neg_mul_starlikeLinearizer_mem_image_zero {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.exp (-(t : ℂ)) * starlikeLinearizer p z ∈
      starlikeLinearizer p '' Metric.ball (0 : ℂ) 1 := by
  simpa using exp_neg_mul_starlikeLinearizer_mem_image hp (β := 0)
    (fun w hw ↦ by simpa using (isCaratheodoryOnDisc_iff.mp
      (isNormalizedCaratheodory_iff.mp hp).1).2 w hw) ht hz

/-- The canonical holomorphic semigroup associated to `p`, defined via the starlike linearizer as
`φ_t(z) = h⁻¹(exp(-t) * h(z))`. -/
noncomputable def semigroupOfCaratheodory (p : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  Function.invFunOn (starlikeLinearizer p) (Metric.ball 0 1)
    (Complex.exp (-(t : ℂ)) * starlikeLinearizer p z)

/-- Definitional formula for `Complex.semigroupOfCaratheodory`. -/
theorem semigroupOfCaratheodory_def (p : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    semigroupOfCaratheodory p t z =
      Function.invFunOn (starlikeLinearizer p) (Metric.ball 0 1)
        (Complex.exp (-(t : ℂ)) * starlikeLinearizer p z) := by rfl

section SemigroupOfCaratheodoryAPI

variable {p : ℂ → ℂ}

/-- At `t = 0`, `semigroupOfCaratheodory p 0` is the identity on `Metric.ball 0 1`. -/
theorem semigroupOfCaratheodory_zero_left (hp : IsNormalizedCaratheodory p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : semigroupOfCaratheodory p 0 z = z := by
  rw [semigroupOfCaratheodory_def]; simpa using (injOn_starlikeLinearizer hp).leftInvOn_invFunOn hz

/-- Every time-`t` map of `semigroupOfCaratheodory p` fixes `0`. -/
theorem semigroupOfCaratheodory_zero_right (hp : IsNormalizedCaratheodory p) (t : ℝ) :
    semigroupOfCaratheodory p t 0 = 0 := by
  rw [semigroupOfCaratheodory_def, starlikeLinearizer_zero, mul_zero]
  simpa [starlikeLinearizer_zero] using
    (injOn_starlikeLinearizer hp).leftInvOn_invFunOn (mem_ball_self one_pos)

/-- For `t ≥ 0` and `z ∈ Metric.ball 0 1`, `semigroupOfCaratheodory p t z ∈ Metric.ball 0 1`. -/
theorem semigroupOfCaratheodory_mem_ball (hp : IsNormalizedCaratheodory p) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    semigroupOfCaratheodory p t z ∈ Metric.ball (0 : ℂ) 1 :=
  Function.invFunOn_mem (exp_neg_mul_starlikeLinearizer_mem_image_zero hp ht hz)

/-- For `t ≥ 0`, `semigroupOfCaratheodory p t` maps `Metric.ball 0 1` into itself. -/
theorem mapsTo_semigroupOfCaratheodory (hp : IsNormalizedCaratheodory p) {t : ℝ} (ht : 0 ≤ t) :
    Set.MapsTo (semigroupOfCaratheodory p t) (Metric.ball 0 1) (Metric.ball 0 1) :=
  fun _ hz ↦ semigroupOfCaratheodory_mem_ball hp ht hz

/-- For `t ≥ 0`, `semigroupOfCaratheodory p t` is holomorphic on `Metric.ball 0 1`. -/
theorem differentiableOn_semigroupOfCaratheodory (hp : IsNormalizedCaratheodory p) {t : ℝ}
    (ht : 0 ≤ t) : DifferentiableOn ℂ (semigroupOfCaratheodory p t) (Metric.ball 0 1) :=
  ((differentiableOn_starlikeLinearizer hp).invFunOn isOpen_ball
    (injOn_starlikeLinearizer hp)).comp
    ((differentiableOn_starlikeLinearizer hp).const_mul (Complex.exp (-(t : ℂ))))
    fun _ hz ↦ exp_neg_mul_starlikeLinearizer_mem_image_zero hp ht hz

/-- Koenigs conjugation identity for `Complex.semigroupOfCaratheodory`. -/
theorem starlikeLinearizer_semigroupOfCaratheodory (hp : IsNormalizedCaratheodory p) {t : ℝ}
    (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    starlikeLinearizer p (semigroupOfCaratheodory p t z) =
      Complex.exp (-(t : ℂ)) * starlikeLinearizer p z :=
  Function.invFunOn_eq (exp_neg_mul_starlikeLinearizer_mem_image_zero hp ht hz)

/-- Semigroup additivity law for `Complex.semigroupOfCaratheodory`. -/
theorem semigroupOfCaratheodory_add (hp : IsNormalizedCaratheodory p) {t s : ℝ} (ht : 0 ≤ t)
    (hs : 0 ≤ s) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    semigroupOfCaratheodory p (t + s) z =
      semigroupOfCaratheodory p t (semigroupOfCaratheodory p s z) := by
  apply injOn_starlikeLinearizer hp
    (semigroupOfCaratheodory_mem_ball hp (add_nonneg ht hs) hz)
    (semigroupOfCaratheodory_mem_ball hp ht (semigroupOfCaratheodory_mem_ball hp hs hz))
  rw [starlikeLinearizer_semigroupOfCaratheodory hp (add_nonneg ht hs) hz,
    starlikeLinearizer_semigroupOfCaratheodory hp ht (semigroupOfCaratheodory_mem_ball hp hs hz),
    starlikeLinearizer_semigroupOfCaratheodory hp hs hz, ← mul_assoc, ← Complex.exp_add]
  push_cast; ring_nf

/-- Schwarz contraction bound `‖semigroupOfCaratheodory p t z‖ ≤ ‖z‖` for `t ≥ 0`. -/
theorem norm_semigroupOfCaratheodory_le (hp : IsNormalizedCaratheodory p) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖semigroupOfCaratheodory p t z‖ ≤ ‖z‖ :=
  IsSchwarzMap.norm_le_norm (isSchwarzMap_iff.mpr
    ⟨differentiableOn_semigroupOfCaratheodory hp ht, mapsTo_semigroupOfCaratheodory hp ht,
      semigroupOfCaratheodory_zero_right hp t⟩) hz

/-- **Existence of the canonical holomorphic semigroup.** For every normalized Carathéodory
function `p`, `semigroupOfCaratheodory p` is a continuous one-parameter holomorphic semigroup on
`Metric.ball 0 1`. -/
theorem isHolomorphicSemigroup_semigroupOfCaratheodory (hp : IsNormalizedCaratheodory p) :
    IsHolomorphicSemigroup (semigroupOfCaratheodory p) := by
  refine ⟨fun t ht ↦ ⟨differentiableOn_semigroupOfCaratheodory hp ht,
      mapsTo_semigroupOfCaratheodory hp ht⟩,
    fun _ hz ↦ semigroupOfCaratheodory_zero_left hp hz,
    fun _ ht _ hs _ hz ↦ semigroupOfCaratheodory_add hp ht hs hz, ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro S hSsub hSc
  by_cases hSne : S.Nonempty
  · obtain ⟨w₀, hw₀S, hw₀max⟩ := hSc.exists_isMaxOn hSne continuous_norm.continuousOn
    obtain ⟨R, hR0, hR1, hw₀R, K, hv_lip⟩ := exists_lipschitzOnWith_rotated_vf hp 0
      (norm_nonneg w₀) (mem_ball_zero_iff.mp (hSsub hw₀S))
    have hβ0 : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        0 ≤ (Complex.exp (((0 : ℝ) : ℂ) * I) * p w).re := fun w hw ↦ by
      simpa using (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).2 w hw
    let v : ℂ → ℂ := fun w ↦ -(Complex.exp (((0 : ℝ) : ℂ) * I) * (w * p w))
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      ((((differentiableOn_id.mul (isCaratheodoryOnDisc_iff.mp
        (isNormalizedCaratheodory_iff.mp hp).1).1).const_mul _).neg.continuousOn).mono
        (closedBall_subset_ball hR1))
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hε hM'_pos))] with t ht hlt z hzS
    have hzR : ‖z‖ ≤ R := (hw₀max hzS).trans hw₀R
    obtain ⟨_, hnorm, _, hlin⟩ := globalSolution_rotated_ode_spec hp hβ0 hR0 hR1 hv_lip hzR
    have heq_ode : semigroupOfCaratheodory p t z =
        ODE.globalSolution (v ∘ TauCeti.radialRetraction R)
          (hv_lip.comp_radialRetraction hR0) z t := by
      apply injOn_starlikeLinearizer hp (semigroupOfCaratheodory_mem_ball hp ht (hSsub hzS))
        (mem_ball_zero_iff.mpr ((hnorm t ht).trans_lt (hzR.trans_lt hR1)))
      rw [starlikeLinearizer_semigroupOfCaratheodory hp ht (hSsub hzS), hlin t ht]; simp
    rw [dist_comm, dist_eq_norm, id_eq, heq_ode, ODE.globalSolution_eq_integral,
      add_sub_cancel_left]
    have hint : ‖∫ s in (0 : ℝ)..t, (v ∘ TauCeti.radialRetraction R)
        (ODE.globalSolution (v ∘ TauCeti.radialRetraction R)
          (hv_lip.comp_radialRetraction hR0) z s)‖ ≤ M' * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
        (hM _ (TauCeti.radialRetraction_mem_closedBall hR0 _)).trans (le_max_left M 1)
    rw [sub_zero, abs_of_nonneg ht] at hint
    calc ‖∫ s in (0 : ℝ)..t, _‖ ≤ M' * t := hint
      _ < M' * (ε / M') := mul_lt_mul_of_pos_left hlt hM'_pos
      _ = ε := mul_div_cancel₀ ε hM'_pos.ne'
  · rw [not_nonempty_iff_eq_empty.mp hSne]; exact tendstoUniformlyOn_empty

end SemigroupOfCaratheodoryAPI

/-- **Generator theorem for $\mathcal{G}_0$.** Every normalized generator `f` is the infinitesimal
generator of `semigroupOfCaratheodory (dslope f 0)`. -/
theorem IsNormalizedGenerator.isInfinitesimalGeneratorOf_semigroupOfCaratheodory {f : ℂ → ℂ}
    (hf : IsNormalizedGenerator f) :
    IsInfinitesimalGeneratorOf f (semigroupOfCaratheodory (dslope f 0)) := by
  let p := dslope f 0
  have hp : IsNormalizedCaratheodory p := hf.isNormalizedCaratheodory_dslope
  have hhd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s : ℝ ↦ semigroupOfCaratheodory p s z)
        (-f (semigroupOfCaratheodory p t z)) (Set.Ici 0) t := fun z hz t ht ↦ by
    obtain ⟨γ, _, hnorm, hderiv, hlin⟩ := exists_rotated_ode_flow_of_re_exp_mul_nonneg hp (β := 0)
      (fun w hw ↦ by simpa using (isCaratheodoryOnDisc_iff.mp
        (isNormalizedCaratheodory_iff.mp hp).1).2 w hw) hz
    have hcongr : ∀ s ∈ Set.Ici (0 : ℝ), semigroupOfCaratheodory p s z = γ s := fun s hs ↦ by
      apply injOn_starlikeLinearizer hp (semigroupOfCaratheodory_mem_ball hp hs hz)
        (mem_ball_zero_iff.mpr ((hnorm s hs).trans_lt (mem_ball_zero_iff.mp hz)))
      rw [starlikeLinearizer_semigroupOfCaratheodory hp hs hz, hlin s hs]; simp
    refine ((hderiv t ht).hasDerivWithinAt.congr hcongr (hcongr t ht)).congr_deriv ?_
    rw [← hcongr t ht, ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
      ← hf.isNormalizedAnalytic.eq_mul_dslope]
  refine ⟨isHolomorphicSemigroup_semigroupOfCaratheodory hp, hf.differentiableOn,
    fun z hz ↦ ?_, hhd⟩
  have hd0 := hhd z hz 0 (le_refl 0)
  rw [semigroupOfCaratheodory_zero_left hp hz] at hd0
  have hsl := ((hasDerivWithinAt_iff_tendsto_slope.mp hd0).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := Ici 0 \ {0}) fun _ ht ↦ ⟨ht.le, ht.ne'⟩)).neg
  simp only [neg_neg] at hsl
  refine hsl.congr' (eventually_nhdsWithin_of_forall fun _ _ ↦ ?_)
  simp only [slope_def_module, sub_zero, semigroupOfCaratheodory_zero_left hp hz,
    Complex.real_smul, ofReal_inv]; ring

/-- **Uniqueness of the generated semigroup for $\mathcal{G}_0$.** Any semigroup generated by
`IsNormalizedGenerator f` agrees with `semigroupOfCaratheodory (dslope f 0)` on `Metric.ball 0 1`
for all `t ≥ 0`. -/
theorem eq_semigroupOfCaratheodory_of_isInfinitesimalGeneratorOf {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ}
    (hf : IsNormalizedGenerator f) (hφ : IsInfinitesimalGeneratorOf f φ) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    φ t z = semigroupOfCaratheodory (dslope f 0) t z := by
  have hcan := hf.isInfinitesimalGeneratorOf_semigroupOfCaratheodory
  exact ode_eq_of_differentiableOn_ball (v := fun w ↦ -f w) hf.differentiableOn.neg ht
    ((hφ.continuousOn_t hz).mono Icc_subset_Ici_self)
    ((hcan.continuousOn_t hz).mono Icc_subset_Ici_self)
    (fun _ hs ↦ hφ.isHolomorphicSemigroup.mem_ball hs.1 hz)
    (fun _ hs ↦ hcan.isHolomorphicSemigroup.mem_ball hs.1 hz)
    (fun _ hs ↦ (hφ.hasDerivWithinAt hz hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun _ hs ↦ (hcan.hasDerivWithinAt hz hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (by rw [hφ.isHolomorphicSemigroup.zero_apply hz, hcan.isHolomorphicSemigroup.zero_apply hz])
    t ⟨ht, le_rfl⟩

/-- **Semigroup existence characterization of $\mathcal{G}_0$.** A normalized analytic function `f`
belongs to `Complex.IsNormalizedGenerator` if and only if there exists a continuous one-parameter
holomorphic semigroup with infinitesimal generator `f`. -/
theorem isNormalizedGenerator_iff_exists_semigroup {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    IsNormalizedGenerator f ↔ ∃ φ : ℝ → ℂ → ℂ, IsInfinitesimalGeneratorOf f φ := by
  refine ⟨fun h ↦ ⟨semigroupOfCaratheodory (dslope f 0),
    h.isInfinitesimalGeneratorOf_semigroupOfCaratheodory⟩, ?_⟩
  rintro ⟨φ, hφ⟩
  refine ⟨hf, isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_iff.mpr ⟨hf.differentiableOn_dslope, fun z hz ↦ ?_⟩, hf.dslope_zero⟩⟩
  by_cases hz0 : z = 0
  · subst hz0; rw [hf.dslope_zero]; norm_num
  · have hre_nn := re_conj_mul_nonneg_of_isInfinitesimalGeneratorOf hφ hf.map_zero hz
    have hdiv : f z / z = (starRingEnd ℂ z * f z) / ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      have hzz : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [conj_mul']; push_cast; rfl
      rw [← hzz, mul_div_mul_left _ _ (by simpa using hz0)]
    rw [hf.dslope_eq_div hz0, hdiv, div_ofReal_re]
    exact div_nonneg hre_nn (sq_nonneg ‖z‖)

/-- **Equivalence characterization (`List.TFAE`) of $\mathcal{G}_0$.** For every normalized analytic
function `f`, membership in `Complex.IsNormalizedGenerator`, positivity of `Re(f(z) / z)` on
`Metric.ball 0 1 \ {0}`, and being an infinitesimal generator are pairwise equivalent. -/
theorem isNormalizedGenerator_tfae {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    List.TFAE
      [IsNormalizedGenerator f,
       ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, 0 < (f z / z).re,
       IsInfinitesimalGenerator f] := by
  tfae_have 1 ↔ 2 := isNormalizedGenerator_iff_re_div_pos hf
  tfae_have 1 ↔ 3 := by
    rw [isInfinitesimalGenerator_iff]
    exact isNormalizedGenerator_iff_exists_semigroup hf
  tfae_finish

end NormalizedGeneratorAndLinearizer

end Complex
