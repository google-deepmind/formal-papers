module

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Analysis.Variational.WeakStarCompactness

import PaperLib.Analysis.ODE.PeriodicPoincare
import PaperLib.Analysis.ODE.PerturbedInclusion
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Admissible Measurable Controls, Weak-`L²` Limit Passage, and Filippov–Cesari Existence

This module establishes the variational existence foundation of continuous-time optimal control on
compact intervals `[a, b]` in real normed and Hilbert spaces:

1. **Admissible Lebesgue-measurable controls** (`ODE.IsAdmissibleControlOn`):
   controls `u : ℝ → W` that are almost-everywhere measurable on `Icc a b` and satisfy `u t ∈ U`
   for all `t ∈ Icc a b`, closed under constant controls, measurable switching, and convex
   combinations, admitting everywhere-`U`-valued Borel regularizations on null sets, and enjoying
   strong measurability, `MemLp _ 2`, and `IntegrableOn` bounds on bounded constraint sets.
2. **Weak-`L²` closure, integral convex semicontinuity, and control-affine limit passage**:
   norm closure, convexity, and Mazur sequential weak closure of
   `{v : Lp W 2 μ | ∀ᵐ t ∂μ, v t ∈ U}`, sequential weak lower semicontinuity of integral convex
   control costs `∫ t in a..b, Ψ (v t)`, and uniform trajectory limit passage along control-affine
   dynamics `x' = f x + G x u`.
3. **Carathéodory well-posedness on invariant compact sets and Filippov–Cesari existence**:
   global existence and uniqueness on subinterval-invariant compact sets via `ODE.radialProj`
   (`ODE.existsUnique_controlAffine_sol_of_compact_invariance`) and the Filippov–Cesari existence
   theorem (`ODE.exists_optimal_controlAffine_on_Icc`) producing a Borel-measurable optimal control
   minimizing `∫ t in a..b, (L₀ (x t) + Ψ (u t))` over all admissible controls and trajectories.

## Main declarations

* `ODE.IsAdmissibleControlOn`, `ODE.isAdmissibleControlOn_def`, `ODE.isAdmissibleControlOn_iff`,
  `ODE.isAdmissibleControlOn_const`, `ODE.IsAdmissibleControlOn.piecewise_measurableSet`,
  `ODE.IsAdmissibleControlOn.convexComb`, `ODE.IsAdmissibleControlOn.exists_measurable_ae_eq`,
  `ODE.IsAdmissibleControlOn.aestronglyMeasurable`, `ODE.IsAdmissibleControlOn.norm_le`.
* `ODE.isClosed_setOf_ae_mem_Lp`, `ODE.convex_setOf_ae_mem_Lp`,
  `ODE.isWeakSeqClosed_setOf_ae_mem_Lp`, `ODE.integral_le_liminf_of_tendsto_toWeakSpace_Lp`,
  `ODE.integral_le_of_tendsto_toWeakSpace_Lp_of_tendsto`,
  `ODE.exists_subseq_tendstoUniformlyOn_controlAffine_of_tendsto_toWeakSpace_Lp`.
* `ODE.existsUnique_controlAffine_sol_of_compact_invariance`,
  `ODE.exists_optimal_controlAffine_on_Icc`.

## References

* Alissen Peterson, Jhoana P. Romero-Leiton, Pablo Aguirre, Kamal R. Acharya, Bouchra Nasri,
  *Assessing the Impact of Mutations and Horizontal Gene Transfer on the AMR Control: A
  Mathematical Model*, arXiv:2302.02280 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace ODE

/-! ### 1. Admissible Lebesgue-Measurable Controls -/

section AdmissibleControls

section MeasurableCarrier

variable {W : Type*} [MeasurableSpace W]

/-- A control `u : ℝ → W` is **admissible** on `[a, b]` with values in `U : Set W` if it is
almost-everywhere measurable with respect to `volume.restrict (Icc a b)` and satisfies `u t ∈ U`
for every `t ∈ Icc a b`. -/
def IsAdmissibleControlOn (U : Set W) (a b : ℝ) (u : ℝ → W) : Prop :=
  AEMeasurable u (volume.restrict (Icc a b)) ∧ ∀ t ∈ Icc a b, u t ∈ U

/-- Definitional unfolding of `ODE.IsAdmissibleControlOn`. -/
theorem isAdmissibleControlOn_def (U : Set W) (a b : ℝ) (u : ℝ → W) :
    IsAdmissibleControlOn U a b u =
      (AEMeasurable u (volume.restrict (Icc a b)) ∧ ∀ t ∈ Icc a b, u t ∈ U) := rfl

@[simp, grind =]
theorem isAdmissibleControlOn_iff {U : Set W} {a b : ℝ} {u : ℝ → W} :
    IsAdmissibleControlOn U a b u ↔
      AEMeasurable u (volume.restrict (Icc a b)) ∧ ∀ t ∈ Icc a b, u t ∈ U := Iff.rfl

theorem IsAdmissibleControlOn.aemeasurable {U : Set W} {a b : ℝ} {u : ℝ → W}
    (hu : IsAdmissibleControlOn U a b u) : AEMeasurable u (volume.restrict (Icc a b)) := hu.1

theorem IsAdmissibleControlOn.mem {U : Set W} {a b : ℝ} {u : ℝ → W}
    (hu : IsAdmissibleControlOn U a b u) {t : ℝ} (ht : t ∈ Icc a b) : u t ∈ U := hu.2 t ht

theorem IsAdmissibleControlOn.mono_set {U V : Set W} {a b : ℝ} {u : ℝ → W}
    (hu : IsAdmissibleControlOn U a b u) (hUV : U ⊆ V) : IsAdmissibleControlOn V a b u :=
  ⟨hu.1, fun t ht ↦ hUV (hu.2 t ht)⟩

theorem IsAdmissibleControlOn.mono_Icc {U : Set W} {a b c d : ℝ} {u : ℝ → W}
    (hu : IsAdmissibleControlOn U a b u) (hsub : Icc c d ⊆ Icc a b) :
    IsAdmissibleControlOn U c d u :=
  ⟨hu.1.mono_set hsub, fun t ht ↦ hu.2 t (hsub ht)⟩

/-- Every constant control taking a value `w ∈ U` is admissible on `[a, b]`. -/
theorem isAdmissibleControlOn_const {U : Set W} (a b : ℝ) {w : W} (hw : w ∈ U) :
    IsAdmissibleControlOn U a b (fun _ ↦ w) :=
  ⟨aemeasurable_const, fun _ _ ↦ hw⟩

/-- Switching between two admissible controls along a measurable set `s : Set ℝ` preserves
admissibility. -/
theorem IsAdmissibleControlOn.piecewise {U : Set W} {a b : ℝ} {u₁ u₂ : ℝ → W} {s : Set ℝ}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s)
    (hu₁ : IsAdmissibleControlOn U a b u₁) (hu₂ : IsAdmissibleControlOn U a b u₂) :
    IsAdmissibleControlOn U a b (s.piecewise u₁ u₂) := by
  have hm : AEMeasurable (s.piecewise u₁ u₂) (volume.restrict (Icc a b)) := by
    refine ⟨s.piecewise (hu₁.1.mk u₁) (hu₂.1.mk u₂),
      Measurable.piecewise hs hu₁.1.measurable_mk hu₂.1.measurable_mk, ?_⟩
    filter_upwards [hu₁.1.ae_eq_mk, hu₂.1.ae_eq_mk] with t ht₁ ht₂
    by_cases hts : t ∈ s <;> simp [hts, ht₁, ht₂]
  refine ⟨hm, fun t ht ↦ ?_⟩
  by_cases hts : t ∈ s <;> simp [hts, hu₁.2 t ht, hu₂.2 t ht]

/-- Switching an admissible control `u` to a constant value `w ∈ U` on a measurable set `s`
preserves admissibility. -/
theorem IsAdmissibleControlOn.piecewise_measurableSet {U : Set W} {a b : ℝ} {u : ℝ → W}
    {s : Set ℝ} [DecidablePred (· ∈ s)] {w : W} (hw : w ∈ U) (hs : MeasurableSet s)
    (hu : IsAdmissibleControlOn U a b u) :
    IsAdmissibleControlOn U a b (s.piecewise (fun _ ↦ w) u) :=
  (isAdmissibleControlOn_const a b hw).piecewise hs hu

/-- **Borel modification of an admissible control.** Every `u` satisfying
`IsAdmissibleControlOn U a b u` admits a Borel-measurable function `u' : ℝ → W` with
`∀ t ∈ Icc a b, u' t ∈ U` (hence `IsAdmissibleControlOn U a b u'`) and
`u' =ᵐ[volume.restrict (Icc a b)] u`. -/
theorem IsAdmissibleControlOn.exists_measurable_ae_eq {U : Set W} {a b : ℝ} {u : ℝ → W}
    (hu : IsAdmissibleControlOn U a b u) :
    ∃ u' : ℝ → W, Measurable u' ∧ (∀ t ∈ Icc a b, u' t ∈ U) ∧
      u' =ᵐ[volume.restrict (Icc a b)] u := by
  classical
  let v : ℝ → W := hu.1.mk u
  have hv_meas : Measurable v := hu.1.measurable_mk
  have hv_ae : u =ᵐ[volume.restrict (Icc a b)] v := hu.1.ae_eq_mk
  rcases lt_or_ge b a with hba | hab
  · have hempty : Icc a b = ∅ := Icc_eq_empty (not_le_of_gt hba)
    refine ⟨v, hv_meas, fun t ht ↦ by simp [hempty] at ht, hv_ae.symm⟩
  · have hw₀ : u a ∈ U := hu.2 a (left_mem_Icc.mpr hab)
    have hnull : volume.restrict (Icc a b) {t | u t ≠ v t} = 0 := ae_iff.mp hv_ae
    obtain ⟨E, hsubE, hE_meas, hE_zero⟩ := exists_measurable_superset_of_null hnull
    let u' : ℝ → W := E.piecewise (fun _ ↦ u a) v
    have hu'_meas : Measurable u' := Measurable.piecewise hE_meas measurable_const hv_meas
    have hu'_mem : ∀ t ∈ Icc a b, u' t ∈ U := fun t ht ↦ by
      by_cases htE : t ∈ E
      · simp [u', htE, hw₀]
      · have huv : u t = v t := by
          by_contra hne
          exact htE (hsubE hne)
        simp [u', htE, ← huv, hu.2 t ht]
    have hu'_ae_v : u' =ᵐ[volume.restrict (Icc a b)] v := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun t ht ↦ ?_) hE_zero
      by_contra htE
      exact ht (by simp [u', htE])
    exact ⟨u', hu'_meas, hu'_mem, hu'_ae_v.trans hv_ae.symm⟩

end MeasurableCarrier

section NormedBounds

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W]

/-- Pointwise uniform norm bound on `Icc a b` for an admissible control when `U` is bounded by
`R_U`. -/
theorem IsAdmissibleControlOn.norm_le {U : Set W} {a b R_U : ℝ} {u : ℝ → W}
    (hu : IsAdmissibleControlOn U a b u) (hU : ∀ w ∈ U, ‖w‖ ≤ R_U) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖u t‖ ≤ R_U :=
  hU (u t) (hu.2 t ht)

/-- Almost-everywhere uniform norm bound on `Icc a b` for an admissible control when `U` is bounded
by `R_U`. -/
theorem IsAdmissibleControlOn.ae_norm_le {U : Set W} {a b R_U : ℝ} {u : ℝ → W}
    (hu : IsAdmissibleControlOn U a b u) (hU : ∀ w ∈ U, ‖w‖ ≤ R_U) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ‖u t‖ ≤ R_U := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hu.norm_le hU ht

end NormedBounds

section SecondCountableNormed

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]

/-- On a second-countable Borel normed space `W`, every admissible control is
`AEStronglyMeasurable` on `Icc a b`. -/
theorem IsAdmissibleControlOn.aestronglyMeasurable {U : Set W} {a b : ℝ} {u : ℝ → W}
    (hu : IsAdmissibleControlOn U a b u) :
    AEStronglyMeasurable u (volume.restrict (Icc a b)) :=
  hu.1.aestronglyMeasurable

/-- Every admissible control taking values in a norm-bounded set `U` belongs to
`Lp W 2 (volume.restrict (Icc a b))`. -/
theorem IsAdmissibleControlOn.memLp_two {U : Set W} {a b R_U : ℝ} {u : ℝ → W}
    (hu : IsAdmissibleControlOn U a b u) (hU : ∀ w ∈ U, ‖w‖ ≤ R_U) :
    MemLp u 2 (volume.restrict (Icc a b)) :=
  MemLp.of_bound hu.aestronglyMeasurable R_U (hu.ae_norm_le hU)

/-- Every admissible control taking values in a norm-bounded set `U` is Bochner-integrable on
`Icc a b`. -/
theorem IsAdmissibleControlOn.integrableOn {U : Set W} {a b R_U : ℝ} {u : ℝ → W}
    (hu : IsAdmissibleControlOn U a b u) (hU : ∀ w ∈ U, ‖w‖ ≤ R_U) :
    IntegrableOn u (Icc a b) :=
  (hu.memLp_two hU).integrable one_le_two

variable [NormedSpace ℝ W]

/-- Convex combinations `(1 - θ) • u₁ + θ • u₂` (`0 ≤ θ ≤ 1`) of admissible controls on a convex
control set `U` are admissible. -/
theorem IsAdmissibleControlOn.convexComb {U : Set W} {a b θ : ℝ} {u₁ u₂ : ℝ → W}
    (hU : Convex ℝ U) (hu₁ : IsAdmissibleControlOn U a b u₁)
    (hu₂ : IsAdmissibleControlOn U a b u₂) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    IsAdmissibleControlOn U a b (fun t ↦ (1 - θ) • u₁ t + θ • u₂ t) :=
  ⟨(hu₁.1.const_smul (1 - θ)).add (hu₂.1.const_smul θ),
    fun t ht ↦ hU (hu₁.2 t ht) (hu₂.2 t ht) (sub_nonneg.mpr hθ₁) hθ₀ (sub_add_cancel 1 θ)⟩

end SecondCountableNormed

end AdmissibleControls

/-! ### 2. Weak-`L²` Closure, Integral Convex Semicontinuity, and Control-Affine Limit Passage -/

section WeakL2AndLimitPassage

section LpConstraintSet

variable {α W : Type*} [MeasurableSpace α] {μ : Measure α}

/-- When `U : Set W` is closed, `{v : Lp W 2 μ | ∀ᵐ t ∂μ, v t ∈ U}` is norm-closed in
`Lp W 2 μ`. -/
theorem isClosed_setOf_ae_mem_Lp [NormedAddCommGroup W] {U : Set W} (hU : IsClosed U) :
    IsClosed {v : Lp W 2 μ | ∀ᵐ t ∂μ, v t ∈ U} := by
  refine isSeqClosed_iff_isClosed.mp fun u v hu hlim ↦ ?_
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr fun k ↦ hu (φ k), hφ] with t htu hφt
  exact hU.mem_of_tendsto hφt (Eventually.of_forall htu)

/-- When `U : Set W` is convex, `{v : Lp W 2 μ | ∀ᵐ t ∂μ, v t ∈ U}` is `ℝ`-convex in
`Lp W 2 μ`. -/
theorem convex_setOf_ae_mem_Lp [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set W}
    (hU : Convex ℝ U) : Convex ℝ {v : Lp W 2 μ | ∀ᵐ t ∂μ, v t ∈ U} := by
  intro v₁ hv₁ v₂ hv₂ c d hc hd hcd
  change ∀ᵐ t ∂μ, (c • v₁ + d • v₂) t ∈ U
  filter_upwards [Lp.coeFn_add (c • v₁) (d • v₂), Lp.coeFn_smul c v₁, Lp.coeFn_smul d v₂,
    hv₁, hv₂] with t hadd hc₁ hd₂ ht₁ ht₂
  rw [hadd, Pi.add_apply, hc₁, hd₂, Pi.smul_apply, Pi.smul_apply]
  exact hU ht₁ ht₂ hc hd hcd

/-- Mazur weak sequential closure: when `U : Set W` is closed and convex,
`{v : Lp W 2 μ | ∀ᵐ t ∂μ, v t ∈ U}` is sequentially weakly closed in `Lp W 2 μ`. -/
theorem isWeakSeqClosed_setOf_ae_mem_Lp [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set W}
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U) :
    IsSeqClosed (toWeakSpace ℝ (Lp W 2 μ) '' {v : Lp W 2 μ | ∀ᵐ t ∂μ, v t ∈ U}) :=
  ((convex_setOf_ae_mem_Lp hU_conv).isClosed_toWeakSpace_image ℝ
    (isClosed_setOf_ae_mem_Lp hU_closed)).isSeqClosed

end LpConstraintSet

section IntegralConvexWeakLSC

variable {α W : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private lemma integrable_comp_of_ae_mem_Lp {U : Set W} (hU_closed : IsClosed U)
    (hU_bdd : IsBounded U) {Ψ : W → ℝ} (hΨ_cont : ContinuousOn Ψ U)
    {v : Lp W 2 μ} (hv : ∀ᵐ t ∂μ, v t ∈ U) :
    Integrable (fun t ↦ Ψ (v t)) μ := by
  classical
  borelize W
  have hU_comp : IsCompact U := Metric.isCompact_of_isClosed_isBounded hU_closed hU_bdd
  obtain ⟨M, hM⟩ := hU_comp.exists_bound_of_continuousOn hΨ_cont
  rcases U.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · have hμ0 : μ = 0 := by
      have huniv : μ univ = 0 := by
        simpa only [mem_empty_iff_false, not_false_eq_true, Set.ofPred_true] using ae_iff.mp hv
      exact Measure.measure_univ_eq_zero.mp huniv
    subst hμ0
    exact integrable_zero_measure
  · obtain ⟨v_mk, hv_sm, hv_eq⟩ := Lp.aestronglyMeasurable v
    have hv_mk_mem : ∀ᵐ t ∂μ, v_mk t ∈ U := by
      filter_upwards [hv, hv_eq] with t ht heq
      rwa [← heq]
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ :=
      exists_measurable_superset_of_null (ae_iff.mp hv_mk_mem)
    let v_reg : α → W := N.piecewise (fun _ ↦ w₀) v_mk
    have hv_reg_meas : Measurable v_reg :=
      Measurable.piecewise hN_meas measurable_const hv_sm.measurable
    have hv_reg_mem : ∀ t, v_reg t ∈ U := fun t ↦ by
      by_cases ht : t ∈ N
      · simp [v_reg, ht, hw₀]
      · have hmem : v_mk t ∈ U := by
          by_contra hnot
          exact ht (hN_sub hnot)
        simp [v_reg, ht, hmem]
    have hv_reg_ae : v_reg =ᵐ[μ] v := by
      have h1 : v_reg =ᵐ[μ] v_mk := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun t ht ↦ ?_) hN_zero
        by_contra htN
        exact ht (by simp [v_reg, htN])
      exact h1.trans hv_eq.symm
    let v_sub : α → U := fun t ↦ ⟨v_reg t, hv_reg_mem t⟩
    have hv_sub_meas : Measurable v_sub := hv_reg_meas.subtype_mk
    have hΨ_sub_cont : Continuous (U.domRestrict Ψ) :=
      continuousOn_iff_continuous_domRestrict.mp hΨ_cont
    have hΨ_reg_meas : AEStronglyMeasurable (fun t ↦ Ψ (v_reg t)) μ :=
      (hΨ_sub_cont.measurable.comp hv_sub_meas).aestronglyMeasurable
    have hΨ_meas : AEStronglyMeasurable (fun t ↦ Ψ (v t)) μ :=
      hΨ_reg_meas.congr (hv_reg_ae.mono fun t ht ↦ congrArg Ψ ht)
    refine (integrable_const (max M 0)).mono' hΨ_meas ?_
    filter_upwards [hv] with t ht
    exact (hM (v t) ht).trans (le_max_left M 0)

/-- Continuity of the integral functional `v ↦ ∫ t, Ψ (v t) ∂μ` on
`{v : Lp W 2 μ | ∀ᵐ t ∂μ, v t ∈ U}` for continuous `Ψ` on a closed bounded set `U` in a
finite-dimensional real Hilbert space. -/
theorem continuousOn_integral_setOf_ae_mem_Lp {U : Set W} (hU_closed : IsClosed U)
    (hU_bdd : IsBounded U) {Ψ : W → ℝ} (hΨ_cont : ContinuousOn Ψ U) :
    ContinuousOn (fun v : Lp W 2 μ ↦ ∫ t, Ψ (v t) ∂μ) {v : Lp W 2 μ | ∀ᵐ t ∂μ, v t ∈ U} := by
  have hU_comp : IsCompact U := Metric.isCompact_of_isClosed_isBounded hU_closed hU_bdd
  obtain ⟨M, hM⟩ := hU_comp.exists_bound_of_continuousOn hΨ_cont
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun u v₀ hlim ↦ ?_
  have hlim_val : Tendsto (fun n ↦ (u n : Lp W 2 μ)) atTop (𝓝 (v₀ : Lp W 2 μ)) :=
    continuous_subtypeVal.tendsto v₀ |>.comp hlim
  refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
  obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
  have hsub_Lp : Tendsto (fun k ↦ (u (ν (σ k)) : Lp W 2 μ)) atTop (𝓝 (v₀ : Lp W 2 μ)) :=
    hlim_val.comp hνσ.tendsto_atTop
  obtain ⟨τ, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hsub_Lp).exists_seq_tendsto_ae
  refine ⟨fun j ↦ σ (τ j), ?_⟩
  change Tendsto (fun j ↦ ∫ t, Ψ ((u (ν (σ (τ j))) : Lp W 2 μ) t) ∂μ) atTop
    (𝓝 (∫ t, Ψ ((v₀ : Lp W 2 μ) t) ∂μ))
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M 0)
    (fun j ↦ (integrable_comp_of_ae_mem_Lp hU_closed hU_bdd hΨ_cont
      (u (ν (σ (τ j)))).property).aestronglyMeasurable)
    (integrable_const (max M 0))
    (fun j ↦ ?_) ?_
  · filter_upwards [(u (ν (σ (τ j)))).property] with t ht
    exact (hM _ ht).trans (le_max_left M 0)
  · filter_upwards [ae_all_iff.mpr fun j ↦ (u (ν (σ
      (τ j)))).property, v₀.property, hae] with t htu ht0 htlim
    exact (hΨ_cont _ ht0).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htlim
        (Eventually.of_forall htu))

/-- Convexity of the integral functional `v ↦ ∫ t, Ψ (v t) ∂μ` on
`{v : Lp W 2 μ | ∀ᵐ t ∂μ, v t ∈ U}` when `U` is closed and bounded and `Ψ` is continuous and
convex on `U`. -/
theorem convexOn_integral_setOf_ae_mem_Lp {U : Set W} (hU_closed : IsClosed U)
    (hU_bdd : IsBounded U) {Ψ : W → ℝ} (hΨ_cont : ContinuousOn Ψ U)
    (hΨ_conv : ConvexOn ℝ U Ψ) :
    ConvexOn ℝ {v : Lp W 2 μ | ∀ᵐ t ∂μ, v t ∈ U} (fun v : Lp W 2 μ ↦ ∫ t, Ψ (v t) ∂μ) := by
  refine ⟨convex_setOf_ae_mem_Lp hΨ_conv.1, fun v₁ hv₁ v₂ hv₂ c d hc hd hcd ↦ ?_⟩
  have hmem := convex_setOf_ae_mem_Lp hΨ_conv.1 hv₁ hv₂ hc hd hcd
  have hi₁ := integrable_comp_of_ae_mem_Lp hU_closed hU_bdd hΨ_cont hv₁
  have hi₂ := integrable_comp_of_ae_mem_Lp hU_closed hU_bdd hΨ_cont hv₂
  have hi₁₂ := integrable_comp_of_ae_mem_Lp hU_closed hU_bdd hΨ_cont hmem
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi₁.const_mul c) (hi₂.const_mul d)]
  refine integral_mono_ae hi₁₂ ((hi₁.const_mul c).add (hi₂.const_mul d)) ?_
  filter_upwards [Lp.coeFn_add (c • v₁) (d • v₂), Lp.coeFn_smul c v₁, Lp.coeFn_smul d v₂,
    hv₁, hv₂] with t hadd hc₁ hd₂ ht₁ ht₂
  simp only [hadd, hc₁, hd₂, Pi.add_apply, Pi.smul_apply]
  exact hΨ_conv.2 ht₁ ht₂ hc hd hcd

/-- Sequential weak lower semicontinuity of `v ↦ ((∫ t, Ψ (v t) ∂μ : ℝ) : EReal)` on
`{v : Lp W 2 μ | ∀ᵐ t ∂μ, v t ∈ U}`. -/
theorem isWeakSeqLowerSemicontinuousOn_integral_Lp {U : Set W} (hU_closed : IsClosed U)
    (hU_bdd : IsBounded U) {Ψ : W → ℝ} (hΨ_cont : ContinuousOn Ψ U)
    (hΨ_conv : ConvexOn ℝ U Ψ) :
    TauCeti.SeqLowerSemicontinuousOn
      (fun w : WeakSpace ℝ (Lp W 2 μ) ↦
        ((∫ t, Ψ (((toWeakSpace ℝ (Lp W 2 μ)).symm w) t) ∂μ : ℝ) : EReal))
      (toWeakSpace ℝ (Lp W 2 μ) '' {v : Lp W 2 μ | ∀ᵐ t ∂μ, v t ∈ U}) :=
  continuous_coe_real_ereal.comp_seqLowerSemicontinuousOn
    ((convexOn_integral_setOf_ae_mem_Lp hU_closed hU_bdd hΨ_cont
      hΨ_conv).quasiconvexOn.lowerSemicontinuousOn_comp_toWeakSpace_symm (𝕜 := ℝ)
      (continuousOn_integral_setOf_ae_mem_Lp hU_closed hU_bdd
        hΨ_cont).lowerSemicontinuousOn).seqLowerSemicontinuousOn
    EReal.coe_strictMono.monotone

/-- **Integral convex weak lower semicontinuity (`liminf` form on `[a, b]`).** If `v_n ⇀ v₀`
weakly in `Lp W 2 (volume.restrict (Icc a b))` with `v_n t ∈ U` a.e. for a closed bounded convex
set `U ⊆ W` and continuous convex `Ψ : W → ℝ` on `U`, then `v₀ t ∈ U` a.e. and
`∫ t in a..b, Ψ (v₀ t) ≤ liminf (fun n ↦ ∫ t in a..b, Ψ (v n t)) atTop`. -/
theorem integral_le_liminf_of_tendsto_toWeakSpace_Lp {a b : ℝ} (hab : a ≤ b) {U : Set W}
    (hU_closed : IsClosed U) (hU_bdd : IsBounded U) {Ψ : W → ℝ} (hΨ_cont : ContinuousOn Ψ U)
    (hΨ_conv : ConvexOn ℝ U Ψ) {v : ℕ → Lp W 2 (volume.restrict (Icc a b))}
    {v₀ : Lp W 2 (volume.restrict (Icc a b))}
    (hv_mem : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b), v n t ∈ U)
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ (Lp W 2 (volume.restrict (Icc a b))) (v n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp W 2 (volume.restrict (Icc a b))) v₀))) :
    (∀ᵐ t ∂volume.restrict (Icc a b), v₀ t ∈ U) ∧
      (∫ t in a..b, Ψ (v₀ t)) ≤ liminf (fun n ↦ ∫ t in a..b, Ψ (v n t)) atTop := by
  let μ := volume.restrict (Icc a b)
  have hv₀_mem : ∀ᵐ t ∂μ, v₀ t ∈ U :=
    (TauCeti.isSeqClosed_toWeakSpace_image_iff.mp
      (isWeakSeqClosed_setOf_ae_mem_Lp hU_closed hΨ_conv.1)) hv_mem hlim
  have hU_comp : IsCompact U := Metric.isCompact_of_isClosed_isBounded hU_closed hU_bdd
  obtain ⟨M, hM⟩ := hU_comp.exists_bound_of_continuousOn hΨ_cont
  have hconv_I := convexOn_integral_setOf_ae_mem_Lp (μ := μ) hU_closed hU_bdd hΨ_cont hΨ_conv
  have hlsc_I := (continuousOn_integral_setOf_ae_mem_Lp (μ := μ) hU_closed hU_bdd
    hΨ_cont).lowerSemicontinuousOn
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ∫ t, Ψ (v n t) ∂μ) := by
    refine IsCoboundedUnder.of_frequently_le (a := (b - a) * max M 0)
      (Frequently.of_forall fun n ↦ ?_)
    have hi := integrable_comp_of_ae_mem_Lp (μ := μ) hU_closed hU_bdd hΨ_cont (hv_mem n)
    calc ∫ t, Ψ (v n t) ∂μ ≤ ∫ _, max M 0 ∂μ := by
          refine integral_mono_ae hi (integrable_const (max M 0)) ?_
          filter_upwards [hv_mem n] with t ht
          exact ((le_abs_self _).trans (hM _ ht)).trans (le_max_left M 0)
      _ = (b - a) * max M 0 := by
          rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
  have hle_boch : (∫ t, Ψ (v₀ t) ∂μ) ≤ liminf (fun n ↦ ∫ t, Ψ (v n t) ∂μ) atTop :=
    hconv_I.le_liminf_of_tendsto_toWeakSpace hlsc_I hv₀_mem hv_mem hlim hcobdd
  have heq_iv (w : Lp W 2 μ) : (∫ t in a..b, Ψ (w t)) = ∫ t, Ψ (w t) ∂μ := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  simpa only [heq_iv] using And.intro hv₀_mem hle_boch

/-- **Integral convex weak lower semicontinuity (`Tendsto` form avoiding `ℝ` `liminf`).** If
`v_n ⇀ v₀` weakly in `Lp W 2 (volume.restrict (Icc a b))` with `v_n t ∈ U` a.e. and
`∫ t in a..b, Ψ (v n t) → I`, then `∫ t in a..b, Ψ (v₀ t) ≤ I`. -/
theorem integral_le_of_tendsto_toWeakSpace_Lp_of_tendsto {a b I : ℝ} (hab : a ≤ b) {U : Set W}
    (hU_closed : IsClosed U) (hU_bdd : IsBounded U) {Ψ : W → ℝ} (hΨ_cont : ContinuousOn Ψ U)
    (hΨ_conv : ConvexOn ℝ U Ψ) {v : ℕ → Lp W 2 (volume.restrict (Icc a b))}
    {v₀ : Lp W 2 (volume.restrict (Icc a b))}
    (hv_mem : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b), v n t ∈ U)
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ (Lp W 2 (volume.restrict (Icc a b))) (v n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp W 2 (volume.restrict (Icc a b))) v₀)))
    (hI : Tendsto (fun n ↦ ∫ t in a..b, Ψ (v n t)) atTop (𝓝 I)) :
    (∫ t in a..b, Ψ (v₀ t)) ≤ I :=
  (integral_le_liminf_of_tendsto_toWeakSpace_Lp hab hU_closed hU_bdd hΨ_cont hΨ_conv hv_mem
    hlim).2.trans_eq hI.liminf_eq

end IntegralConvexWeakLSC

section ControlAffineLimitPassage

private lemma exists_subseq_tendstoUniformlyOn_Icc {E : Type*} [PseudoMetricSpace E]
    {x : ℕ → ℝ → E} {K : Set E} {M : ℝ≥0} {a b : ℝ} (hab : a ≤ b) (hK : IsCompact K)
    (hmem : ∀ n, ∀ t ∈ Icc a b, x n t ∈ K)
    (hlip : ∀ n, LipschitzOnWith M (x n) (Icc a b)) :
    ∃ (φ : ℕ → ℕ) (x_star : ℝ → E), StrictMono φ ∧ (∀ t ∈ Icc a b, x_star t ∈ K) ∧
      LipschitzOnWith M x_star (Icc a b) ∧
      TendstoUniformlyOn (fun k ↦ x (φ k)) x_star atTop (Icc a b) := by
  let clamp : ℝ → ℝ := fun s ↦ a + min (max s 0) (b - a)
  let γ : ℕ → ℝ → E := fun n s ↦ x n (clamp s)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have harg_mem (s : ℝ) : clamp s ∈ Icc a b :=
    ⟨by linarith [le_min (le_max_right s 0) hba], by linarith [min_le_right (max s 0) (b - a)]⟩
  have hγ_mem : ∀ n, ∀ s ≥ (0 : ℝ), γ n s ∈ K := fun n s _ ↦ hmem n _ (harg_mem s)
  have hclamp_lip : LipschitzWith 1 clamp := by
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
    simp only [clamp, NNReal.coe_one, one_mul, Real.dist_eq, add_sub_add_left_eq_sub]
    have h1 := ((LipschitzWith.id.max_const 0).min_const (b - a)).dist_le_mul s₁ s₂
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, id_eq] using h1
  have hγ_lip : ∀ n, LipschitzOnWith M (γ n) (Ici 0) := fun n ↦ by
    change LipschitzOnWith M (x n ∘ clamp) (Ici 0)
    simpa only [mul_one] using (hlip n).comp hclamp_lip.lipschitzOnWith (fun s _ ↦ harg_mem s)
  obtain ⟨φ, γ_lim, hφ, hlim_K, hlim_lip, hunif⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith hK hγ_mem hγ_lip
  let shift : ℝ → ℝ := fun t ↦ t - a
  let x_star : ℝ → E := γ_lim ∘ shift
  have hsub_maps : MapsTo shift (Icc a b) (Icc 0 (b - a)) :=
    fun t ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
  have hx_K : ∀ t ∈ Icc a b, x_star t ∈ K := fun t ht ↦ hlim_K (t - a) (sub_nonneg.mpr ht.1)
  have hshift_lip : LipschitzWith 1 shift :=
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by simp [shift, Real.dist_eq]
  have hx_lip : LipschitzOnWith M x_star (Icc a b) := by
    have hmono : LipschitzOnWith M γ_lim (Icc 0 (b - a)) := hlim_lip.mono fun _ hs ↦ hs.1
    simpa only [mul_one] using hmono.comp hshift_lip.lipschitzOnWith hsub_maps
  have hx_unif : TendstoUniformlyOn (fun k ↦ x (φ k)) x_star atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hunif (b - a) hba) ε hε] with k hk t ht
    have hclamp_eq : clamp (t - a) = t := by
      simp only [clamp, max_eq_left (sub_nonneg.mpr ht.1),
        min_eq_left (sub_le_sub_right ht.2 a), add_sub_cancel]
    simpa only [γ, x_star, shift, Function.comp_apply, hclamp_eq] using hk (t - a) (hsub_maps ht)
  exact ⟨φ, x_star, hφ, hx_K, hx_lip, hx_unif⟩

variable {H W : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- **Control-affine trajectory limit passage under weak-`L²` control convergence.**
Given continuous `f : H → H` and `G : H → W →L[ℝ] H`, compact `K ⊆ H`, and nonempty closed convex
bounded `U ⊆ W`, if admissible controls `u_n` on `[a, b]` converge weakly in `Lp W 2 μ` to `v₀`
and continuous trajectories `x_n` solving
`x_n t = x₀ + ∫ s in a..t, (f (x_n s) + G (x_n s) (u_n s))` stay in `K` on `Icc a b`, then `(x_n)`
is uniformly Lipschitz on `Icc a b` and admits a subsequence converging uniformly on `Icc a b` to
an AC trajectory `x_star` driven by a Borel-measurable admissible control `u_star` a.e. equal to
`v₀`. -/
theorem exists_subseq_tendstoUniformlyOn_controlAffine_of_tendsto_toWeakSpace_Lp
    {a b : ℝ} (hab : a ≤ b) {K : Set H} (hK : IsCompact K) {U : Set W}
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U) (hU_bdd : IsBounded U)
    {f : H → H} (hf : Continuous f) {G : H → W →L[ℝ] H} (hG : Continuous G) {x₀ : H}
    {u : ℕ → ℝ → W} (hu : ∀ n, IsAdmissibleControlOn U a b (u n))
    {v₀ : Lp W 2 (volume.restrict (Icc a b))}
    (hu_weak : ∃ hm : ∀ n, MemLp (u n) 2 (volume.restrict (Icc a b)),
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp W 2 (volume.restrict (Icc a b))) ((hm n).toLp (u n)))
        atTop (𝓝 (toWeakSpace ℝ (Lp W 2 (volume.restrict (Icc a b))) v₀)))
    {x : ℕ → ℝ → H} (hx_cont : ∀ n, ContinuousOn (x n) (Icc a b))
    (hx_K : ∀ n, ∀ t ∈ Icc a b, x n t ∈ K)
    (hx_sol : ∀ n, ∀ t ∈ Icc a b, x n t = x₀ + ∫ s in a..t, (f (x n s) + G (x n s) (u n s))) :
    (∃ M : ℝ≥0, ∀ n, LipschitzOnWith M (x n) (Icc a b)) ∧
      ∃ (φ : ℕ → ℕ) (x_star : ℝ → H) (u_star : ℝ → W),
        StrictMono φ ∧ Measurable u_star ∧ IsAdmissibleControlOn U a b u_star ∧
        (u_star =ᵐ[volume.restrict (Icc a b)] v₀) ∧
        AbsolutelyContinuousOnInterval x_star a b ∧
        (∀ t ∈ Icc a b, x_star t ∈ K) ∧
        TendstoUniformlyOn (fun k ↦ x (φ k)) x_star atTop (Icc a b) ∧
        ∀ t ∈ Icc a b, x_star t = x₀ + ∫ s in a..t, (f (x_star s) + G (x_star s) (u_star s)) := by
  let μ := volume.restrict (Icc a b)
  obtain ⟨R_U, hR_U⟩ := isBounded_iff_forall_norm_le.mp hU_bdd
  set R₁ : ℝ := max R_U 0
  have hU_norm : ∀ w ∈ U, ‖w‖ ≤ R₁ := fun w hw ↦ (hR_U w hw).trans (le_max_left R_U 0)
  obtain ⟨M_f, hM_f⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨M_G, hM_G⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  set C_vel : ℝ := max M_f 0 + max M_G 0 * R₁
  have hC_vel0 : 0 ≤ C_vel := by positivity
  let M_lip : ℝ≥0 := ⟨C_vel, hC_vel0⟩
  let evalCLM : (W →L[ℝ] H) →L[ℝ] W →L[ℝ] H := ContinuousLinearMap.id ℝ (W →L[ℝ] H)
  have hvel_int_aux {z : ℝ → H} {v : ℝ → W} (hz_cont : ContinuousOn z (Icc a b))
      (hz_K : ∀ t ∈ Icc a b, z t ∈ K) (hv : IsAdmissibleControlOn U a b v) :
      IntegrableOn (fun s ↦ f (z s) + G (z s) (v s)) (Icc a b) := by
    have hf_m : AEStronglyMeasurable (fun s ↦ f (z s)) μ :=
      (hf.comp_continuousOn hz_cont).aestronglyMeasurable measurableSet_Icc
    have hG_m : AEStronglyMeasurable (fun s ↦ G (z s)) μ :=
      (hG.comp_continuousOn hz_cont).aestronglyMeasurable measurableSet_Icc
    have hGu_m : AEStronglyMeasurable (fun s ↦ G (z s) (v s)) μ :=
      evalCLM.aestronglyMeasurable_comp₂ hG_m hv.aestronglyMeasurable
    refine (integrableOn_const (C := C_vel) (hs := measure_Icc_lt_top.ne)).mono'
      (hf_m.add hGu_m) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    calc ‖f (z s) + G (z s) (v s)‖
        ≤ ‖f (z s)‖ + ‖G (z s)‖ * ‖v s‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl ((G (z s)).le_opNorm _))
      _ ≤ max M_f 0 + max M_G 0 * R₁ := add_le_add
          ((hM_f _ (hz_K s hs)).trans (le_max_left _ _))
          (mul_le_mul ((hM_G _ (hz_K s hs)).trans (le_max_left _ _))
            (hv.norm_le hU_norm hs) (norm_nonneg _) (le_max_right _ _))
  have hvel_int (n : ℕ) := hvel_int_aux (hx_cont n) (hx_K n) (hu n)
  have hlip_all : ∀ n, LipschitzOnWith M_lip (x n) (Icc a b) := fun n ↦ by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, dist_comm s t]; exact this t ht s hs (le_of_not_ge hst)
    have h1 : IntervalIntegrable (fun τ ↦ f (x n τ) + G (x n τ) (u n τ)) volume a s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        ((hvel_int n).mono_set (Icc_subset_Icc_right hs.2))
    have h2 : IntervalIntegrable (fun τ ↦ f (x n τ) + G (x n τ) (u n τ)) volume s t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
        ((hvel_int n).mono_set (Icc_subset_Icc hs.1 ht.2))
    have hdiff : x n t - x n s = ∫ τ in s..t, (f (x n τ) + G (x n τ) (u n τ)) := by
      rw [hx_sol n t ht, hx_sol n s hs, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      abel
    rw [dist_comm, dist_eq_norm, hdiff, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hst)]
    calc ‖∫ τ in s..t, (f (x n τ) + G (x n τ) (u n τ))‖
        ≤ ∫ _ in s..t, (M_lip : ℝ) := intervalIntegral.norm_integral_le_of_norm_le hst
          (Eventually.of_forall fun τ hτ ↦ by
            have hτI : τ ∈ Icc a b := ⟨hs.1.trans hτ.1.le, hτ.2.trans ht.2⟩
            calc ‖f (x n τ) + G (x n τ) (u n τ)‖
                ≤ ‖f (x n τ)‖ + ‖G (x n τ)‖ * ‖u n τ‖ :=
                  (norm_add_le _ _).trans (add_le_add le_rfl ((G (x n τ)).le_opNorm _))
              _ ≤ max M_f 0 + max M_G 0 * R₁ := add_le_add
                  ((hM_f _ (hx_K n τ hτI)).trans (le_max_left _ _))
                  (mul_le_mul ((hM_G _ (hx_K n τ hτI)).trans (le_max_left _ _))
                    ((hu n).norm_le hU_norm hτI) (norm_nonneg _) (le_max_right _ _)))
          intervalIntegrable_const
      _ = (M_lip : ℝ) * (t - s) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  refine ⟨⟨M_lip, hlip_all⟩, ?_⟩
  obtain ⟨φ, x_star, hφ, hx_star_K, hx_star_lip, hx_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc hab hK hx_K hlip_all
  obtain ⟨hm, hweak⟩ := hu_weak
  have hv_mem_U (n : ℕ) : ∀ᵐ t ∂μ, (hm n).toLp (u n) t ∈ U := by
    filter_upwards [(hm n).coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t heq ht
    rw [heq]; exact (hu n).2 t ht
  have hv₀_mem_U : ∀ᵐ t ∂μ, v₀ t ∈ U :=
    (TauCeti.isSeqClosed_toWeakSpace_image_iff.mp
      (isWeakSeqClosed_setOf_ae_mem_Lp hU_closed hU_conv)) hv_mem_U hweak
  obtain ⟨w₀, hw₀⟩ := hU_ne
  let v₀_mk : ℝ → W := (Lp.aestronglyMeasurable v₀).mk v₀
  have hv₀_mk_meas : Measurable v₀_mk := (Lp.aestronglyMeasurable v₀).measurable_mk
  have hv₀_mk_ae : (v₀ : ℝ → W) =ᵐ[μ] v₀_mk := (Lp.aestronglyMeasurable v₀).ae_eq_mk
  let u_star : ℝ → W := by
    classical
    exact {t | v₀_mk t ∈ U}.piecewise v₀_mk (fun _ ↦ w₀)
  have hu_star_meas : Measurable u_star := by
    classical
    exact Measurable.piecewise (hU_closed.measurableSet.preimage hv₀_mk_meas) hv₀_mk_meas
      measurable_const
  have hu_star_U_all : ∀ t, u_star t ∈ U := fun t ↦ by
    classical
    by_cases ht : v₀_mk t ∈ U <;> simp [u_star, ht, hw₀]
  have hu_star_adm : IsAdmissibleControlOn U a b u_star :=
    ⟨hu_star_meas.aemeasurable, fun t _ ↦ hu_star_U_all t⟩
  have hu_star_ae : u_star =ᵐ[μ] v₀ := by
    filter_upwards [hv₀_mem_U, hv₀_mk_ae] with t htU heq
    have hmkU : v₀_mk t ∈ U := heq ▸ htU
    classical
    simp [u_star, hmkU, heq]
  have hx_star_cont : ContinuousOn x_star (Icc a b) := hx_star_lip.continuousOn
  have hvel_star_int := hvel_int_aux hx_star_cont hx_star_K hu_star_adm
  have hu_Lp_bound (n : ℕ) : ∀ᵐ s ∂μ, ‖(hm n).toLp (u n) s‖ ≤ R₁ := by
    filter_upwards [(hm n).coeFn_toLp, (hu n).ae_norm_le hU_norm] with s heq hb
    rwa [heq]
  have hx_star_sol : ∀ t ∈ Icc a b,
      x_star t = x₀ + ∫ s in a..t, (f (x_star s) + G (x_star s) (u_star s)) := by
    intro t ht
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hsub_oc : Ioc a t ⊆ Icc a b := Ioc_subset_Icc_self.trans hsub
    have h1_lim : Tendsto (fun k ↦ ∫ s in a..t, f (x (φ k) s)) atTop
        (𝓝 (∫ s in a..t, f (x_star s))) := by
      simp_rw [intervalIntegral.integral_of_le ht.1]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M_f 0)
        (fun k ↦ ((hf.comp_continuousOn (hx_cont (φ k))).aestronglyMeasurable
          measurableSet_Icc).mono_set hsub_oc)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun k ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hM_f _ (hx_K (φ k) s (hsub_oc hs))).trans (le_max_left _ _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hf.tendsto _).comp (hx_unif.tendsto_at (hsub_oc hs))
    have h2_lim : Tendsto (fun k ↦ ∫ s in a..t, (G (x (φ k) s) - G (x_star s)) (u (φ k) s))
        atTop (𝓝 0) := by
      have hnorm_G : Tendsto (fun k ↦ ∫ s in a..t, ‖G (x (φ k) s) - G (x_star s)‖ * R₁) atTop
          (𝓝 (∫ _ in a..t, (0 : ℝ))) := by
        simp_rw [intervalIntegral.integral_of_le ht.1]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * max M_G 0 * R₁)
          (fun k ↦ (((((hG.comp_continuousOn (hx_cont (φ k))).sub
            (hG.comp_continuousOn hx_star_cont)).norm).mul continuousOn_const).aestronglyMeasurable
            measurableSet_Icc).mono_set hsub_oc)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (fun k ↦ ?_) ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (le_max_right _ _))]
          refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
          calc ‖G (x (φ k) s) - G (x_star s)‖
              ≤ ‖G (x (φ k) s)‖ + ‖G (x_star s)‖ := norm_sub_le _ _
            _ ≤ max M_G 0 + max M_G 0 := add_le_add
                ((hM_G _ (hx_K (φ k) s (hsub_oc hs))).trans (le_max_left _ _))
                ((hM_G _ (hx_star_K s (hsub_oc hs))).trans (le_max_left _ _))
            _ = 2 * max M_G 0 := by ring
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hg0_raw := (((hG.tendsto _).comp (hx_unif.tendsto_at (hsub_oc hs))).sub_const
            (G (x_star s))).norm
          have hg0 : Tendsto (fun k ↦ ‖G (x (φ k) s) - G (x_star s)‖) atTop (𝓝 0) := by
            simpa only [Function.comp_apply, sub_self, norm_zero] using hg0_raw
          simpa only [zero_mul] using hg0.mul_const R₁
      rw [intervalIntegral.integral_zero] at hnorm_G
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) hnorm_G)
      rw [sub_zero]
      exact intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun s hs ↦
          ((G (x (φ k) s) - G (x_star s)).le_opNorm (u (φ k) s)).trans
            (mul_le_mul_of_nonneg_left ((hu (φ k)).norm_le hU_norm (hsub_oc hs)) (norm_nonneg _)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr <|
          ((((hG.comp_continuousOn (hx_cont (φ k))).sub
            (hG.comp_continuousOn hx_star_cont)).norm).mul
              continuousOn_const).integrableOn_Icc.mono_set hsub)
    have h3_lim : Tendsto (fun k ↦ ∫ s in a..t, G (x_star s) (u (φ k) s)) atTop
        (𝓝 (∫ s in a..t, G (x_star s) (u_star s))) := by
      let bH := stdOrthonormalBasis ℝ H
      have hGu_int (v : ℝ → W) (hv : IsAdmissibleControlOn U a b v) :
          IntegrableOn (fun s ↦ G (x_star s) (v s)) (Ioc a t) := by
        have hG_m : AEStronglyMeasurable (fun s ↦ G (x_star s)) μ :=
          (hG.comp_continuousOn hx_star_cont).aestronglyMeasurable measurableSet_Icc
        have hGu_Icc : IntegrableOn (fun s ↦ G (x_star s) (v s)) (Icc a b) := by
          refine (integrableOn_const (C := max M_G 0 * R₁)
            (hs := measure_Icc_lt_top.ne)).mono'
            (evalCLM.aestronglyMeasurable_comp₂ hG_m hv.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact ((G (x_star s)).le_opNorm (v s)).trans (mul_le_mul
            ((hM_G _ (hx_star_K s hs)).trans (le_max_left _ _)) (hv.norm_le hU_norm hs)
            (norm_nonneg _) (le_max_right _ _))
        exact hGu_Icc.mono_set hsub_oc
      have hcoord (i : Fin (Module.finrank ℝ H)) :
          Tendsto (fun k ↦ ⟪bH i, ∫ s in a..t, G (x_star s) (u (φ k) s)⟫_ℝ) atTop
            (𝓝 ⟪bH i, ∫ s in a..t, G (x_star s) (u_star s)⟫_ℝ) := by
        let ψ : ℝ → W := (Ioc a t).indicator fun s ↦ (G (x_star s)).adjoint (bH i)
        have hψ_int : Integrable ψ μ := by
          have hcont_adj : ContinuousOn (fun s ↦ (G (x_star s)).adjoint (bH i)) (Icc a b) :=
            ((ContinuousLinearMap.apply ℝ W (bH i)).continuous.comp
              ContinuousLinearMap.adjoint.continuous).comp_continuousOn
              (hG.comp_continuousOn hx_star_cont)
          exact hcont_adj.integrableOn_Icc.indicator measurableSet_Ioc
        have hpair_eq (v : ℝ → W) (hv : IsAdmissibleControlOn U a b v) :
            ⟪bH i, ∫ s in a..t, G (x_star s) (v s)⟫_ℝ = ∫ s, ⟪v s, ψ s⟫_ℝ ∂μ := by
          rw [intervalIntegral.integral_of_le ht.1]
          have hcomm := ((innerSL ℝ (bH i)).integral_comp_comm (hGu_int v hv)).symm
          simp only [innerSL_apply_apply] at hcomm
          rw [hcomm]
          have hind_eq : ∫ s in Ioc a t, ⟪bH i, G (x_star s) (v s)⟫_ℝ =
              ∫ s, (Ioc a t).indicator (fun τ ↦ ⟪bH i, G (x_star τ) (v τ)⟫_ℝ) s ∂μ := by
            rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub_oc]
          rw [hind_eq]
          refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          by_cases hs : s ∈ Ioc a t
          · simp only [ψ, hs, indicator_of_mem]
            rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
          · simp [ψ, hs]
        have hweak_sub : Tendsto
            (fun k ↦ toWeakSpace ℝ (Lp W 2 μ) ((hm (φ k)).toLp (u (φ k)))) atTop
            (𝓝 (toWeakSpace ℝ (Lp W 2 μ) v₀)) := hweak.comp hφ.tendsto_atTop
        have hws := TauCeti.tendsto_integral_inner_of_ae_norm_le_of_tendsto_toWeakSpace_Lp
          (fun k ↦ hu_Lp_bound (φ k)) hweak_sub hψ_int
        have hws' : Tendsto (fun k ↦ ∫ s, ⟪u (φ k) s, ψ s⟫_ℝ ∂μ) atTop
            (𝓝 (∫ s, ⟪u_star s, ψ s⟫_ℝ ∂μ)) := by
          refine (hws.congr fun k ↦ integral_congr_ae ?_).trans_eq (congrArg 𝓝 ?_)
          · filter_upwards [(hm (φ k)).coeFn_toLp] with s hs; simp [hs]
          · refine integral_congr_ae ?_
            filter_upwards [hu_star_ae] with s hs; simp [hs]
        simpa only [hpair_eq _ (hu _), hpair_eq _ hu_star_adm] using hws'
      have hfin_sum : ∀ S : Finset (Fin (Module.finrank ℝ H)),
          Tendsto (fun k ↦ ∑ i ∈ S, ⟪bH i, ∫ s in a..t, G (x_star s) (u (φ k) s)⟫_ℝ • bH i) atTop
            (𝓝 (∑ i ∈ S, ⟪bH i, ∫ s in a..t, G (x_star s) (u_star s)⟫_ℝ • bH i)) := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert j S hj ih =>
          simp_rw [Finset.sum_insert hj]
          exact ((hcoord j).smul_const (bH j)).add ih
      simpa only [bH.sum_repr'] using hfin_sum Finset.univ
    have hsplit (k : ℕ) :
        (∫ s in a..t, (f (x (φ k) s) + G (x (φ k) s) (u (φ k) s))) =
          (∫ s in a..t, f (x (φ k) s)) +
            (∫ s in a..t, (G (x (φ k) s) - G (x_star s)) (u (φ k) s)) +
            (∫ s in a..t, G (x_star s) (u (φ k) s)) := by
      have hi_f : IntervalIntegrable (fun s ↦ f (x (φ k) s)) volume a t :=
        ((hf.comp_continuousOn (hx_cont (φ k))).integrableOn_Icc.mono_set hsub)
          |> (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      have hi_Gu_k : IntervalIntegrable (fun s ↦ G (x (φ k) s) (u (φ k) s)) volume a t := by
        have htot := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hvel_int (φ k)).mono_set hsub)
        simpa only [add_sub_cancel_left] using htot.sub hi_f
      have hi_Gu_s : IntervalIntegrable (fun s ↦ G (x_star s) (u (φ k) s)) volume a t := by
        have hf_s : IntervalIntegrable (fun s ↦ f (x_star s)) volume a t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            ((hf.comp_continuousOn hx_star_cont).integrableOn_Icc.mono_set hsub)
        have htot_s := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hvel_int_aux hx_star_cont hx_star_K (hu (φ k))).mono_set hsub)
        simpa only [add_sub_cancel_left] using htot_s.sub hf_s
      rw [intervalIntegral.integral_add hi_f hi_Gu_k]
      have hdiff_Gu : (∫ s in a..t, (G (x (φ k) s) - G (x_star s)) (u (φ k) s)) =
          (∫ s in a..t, G (x (φ k) s) (u (φ k) s)) -
            (∫ s in a..t, G (x_star s) (u (φ k) s)) := by
        simp_rw [FunLike.coe_sub, Pi.sub_apply]
        exact intervalIntegral.integral_sub hi_Gu_k hi_Gu_s
      rw [hdiff_Gu]
      abel
    have hi_f_star : IntervalIntegrable (fun s ↦ f (x_star s)) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hf.comp_continuousOn hx_star_cont).integrableOn_Icc.mono_set hsub)
    have hi_Gu_star : IntervalIntegrable (fun s ↦ G (x_star s) (u_star s)) volume a t := by
      have htot := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hvel_star_int.mono_set hsub)
      simpa only [add_sub_cancel_left] using htot.sub hi_f_star
    have hrhs_lim : Tendsto
        (fun k ↦ x₀ + ∫ s in a..t, (f (x (φ k) s) + G (x (φ k) s) (u (φ k) s))) atTop
        (𝓝 (x₀ + ∫ s in a..t, (f (x_star s) + G (x_star s) (u_star s)))) := by
      have hsum := ((h1_lim.add h2_lim).add h3_lim).const_add x₀
      rw [add_zero, ← intervalIntegral.integral_add hi_f_star hi_Gu_star] at hsum
      exact hsum.congr fun k ↦ by rw [hsplit k]
    have hlhs_lim : Tendsto (fun k ↦ x (φ k) t) atTop (𝓝 (x_star t)) := hx_unif.tendsto_at ht
    exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun k ↦ (hx_sol (φ k) t ht).symm)
  have hx_star_a : x_star a = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using
      hx_star_sol a (left_mem_Icc.mpr hab)
  have hx_star_ac : AbsolutelyContinuousOnInterval x_star a b :=
    ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      hvel_star_int).mpr fun t ht ↦ by rw [hx_star_a]; exact hx_star_sol t ht).1
  exact ⟨φ, x_star, u_star, hφ, hu_star_meas, hu_star_adm, hu_star_ae, hx_star_ac, hx_star_K,
    hx_unif, hx_star_sol⟩

end ControlAffineLimitPassage

end WeakL2AndLimitPassage

/-! ### 3. Carathéodory Well-Posedness on Invariant Sets & Filippov–Cesari Existence -/

section FilippovCesari

/-- **Global Carathéodory existence and uniqueness for control-affine systems on invariant compact
sets.** Let `f : H → H` and `G : H → W →L[ℝ] H` be locally Lipschitz on a finite-dimensional real
Hilbert space `H`, `K ⊆ H` compact with `x₀ ∈ K`, and `U ⊆ W` bounded. If every continuous
subinterval trajectory on `[a, c]` (`c ∈ Icc a b`) stays in `K`, then for every admissible control
`u` on `[a, b]`, there exists an AC trajectory `x` on `[a, b]` staying in `K` and uniquely solving
`x t = x₀ + ∫ s in a..t, (f (x s) + G (x s) (u s))` on `Icc a b`. -/
theorem existsUnique_controlAffine_sol_of_compact_invariance
    {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [SecondCountableTopology W]
    {a b : ℝ} (hab : a ≤ b) {K : Set H} (hK : IsCompact K) {x₀ : H} (hx₀ : x₀ ∈ K)
    {U : Set W} (hU_bdd : IsBounded U) {f : H → H} (hf_lip : LocallyLipschitz f)
    {G : H → W →L[ℝ] H} (hG_lip : LocallyLipschitz G)
    (hK_inv : ∀ u : ℝ → W, IsAdmissibleControlOn U a b u → ∀ c ∈ Icc a b, ∀ y : ℝ → H,
      ContinuousOn y (Icc a c) →
      (∀ t ∈ Icc a c, y t = x₀ + ∫ s in a..t, (f (y s) + G (y s) (u s))) →
      ∀ t ∈ Icc a c, y t ∈ K)
    {u : ℝ → W} (hu : IsAdmissibleControlOn U a b u) :
    ∃ x : ℝ → H, AbsolutelyContinuousOnInterval x a b ∧ (∀ t ∈ Icc a b, x t ∈ K) ∧
      (∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, (f (x s) + G (x s) (u s))) ∧
      ∀ y : ℝ → H, ContinuousOn y (Icc a b) →
        (∀ t ∈ Icc a b, y t = x₀ + ∫ s in a..t, (f (y s) + G (y s) (u s))) →
        EqOn y x (Icc a b) := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  set R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hK_sub_ball : K ⊆ closedBall (0 : H) R := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    linarith [hR₀ z hz, le_max_left R₀ 0]
  have hB_comp : IsCompact (closedBall (0 : H) R) := isCompact_closedBall 0 R
  obtain ⟨L_f, hLf⟩ := hf_lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hB_comp
  obtain ⟨L_G, hLG⟩ := hG_lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hB_comp
  obtain ⟨R_U, hR_U⟩ := isBounded_iff_forall_norm_le.mp hU_bdd
  set R₁ : ℝ := max R_U 0
  have hU_norm : ∀ w ∈ U, ‖w‖ ≤ R₁ := fun w hw ↦ (hR_U w hw).trans (le_max_left R_U 0)
  set L_tot : ℝ := (L_f : ℝ) + (L_G : ℝ) * R₁
  have hL_tot0 : 0 ≤ L_tot := by positivity
  let F_clamp : ℝ → H → H := fun t z ↦
    f (radialProj 0 R z) + G (radialProj 0 R z) (u t)
  have hCara : IsCaratheodoryLipschitzOn F_clamp a b (fun _ ↦ L_tot) := by
    refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hL_tot0, fun z ↦ ?_, ?_, ?_⟩
    · exact aestronglyMeasurable_const.add
        ((G (radialProj 0 R z)).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    · have h0 : (0 : H) ∈ closedBall (0 : H) R := mem_closedBall_self hR_pos.le
      have hm : AEStronglyMeasurable (fun t ↦ F_clamp t 0) (volume.restrict (Icc a b)) :=
        aestronglyMeasurable_const.add
          ((G (radialProj 0 R 0)).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      refine (integrableOn_const (C := ‖f 0‖ + ‖G 0‖ * R₁)
        (hs := measure_Icc_lt_top.ne)).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp only [F_clamp, radialProj_eq_self h0]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        (((G 0).le_opNorm (u t)).trans
          (mul_le_mul_of_nonneg_left (hu.norm_le hU_norm ht) (norm_nonneg _))))
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht z₁ z₂
      set p₁ := radialProj 0 R z₁
      set p₂ := radialProj 0 R z₂
      have hp₁ : p₁ ∈ closedBall 0 R := radialProj_mem_closedBall hR_pos.le z₁
      have hp₂ : p₂ ∈ closedBall 0 R := radialProj_mem_closedBall hR_pos.le z₂
      have hp_lip : ‖p₁ - p₂‖ ≤ ‖z₁ - z₂‖ := by
        simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
          (lipschitzWith_one_radialProj (0 : H) hR_pos.le).dist_le_mul z₁ z₂
      have hf_diff : ‖f p₁ - f p₂‖ ≤ (L_f : ℝ) * ‖p₁ - p₂‖ := by
        simpa only [dist_eq_norm] using hLf.dist_le_mul p₁ hp₁ p₂ hp₂
      have hG_diff : ‖G p₁ - G p₂‖ ≤ (L_G : ℝ) * ‖p₁ - p₂‖ := by
        simpa only [dist_eq_norm] using hLG.dist_le_mul p₁ hp₁ p₂ hp₂
      calc ‖F_clamp t z₁ - F_clamp t z₂‖
          = ‖(f p₁ - f p₂) + (G p₁ - G p₂) (u t)‖ := by
              congr 1; simp only [F_clamp, p₁, p₂, FunLike.coe_sub, Pi.sub_apply]; abel
        _ ≤ ‖f p₁ - f p₂‖ + ‖(G p₁ - G p₂) (u t)‖ := norm_add_le _ _
        _ ≤ (L_f : ℝ) * ‖p₁ - p₂‖ + ‖G p₁ - G p₂‖ * ‖u t‖ :=
            add_le_add hf_diff ((G p₁ - G p₂).le_opNorm _)
        _ ≤ (L_f : ℝ) * ‖p₁ - p₂‖ + ((L_G : ℝ) * ‖p₁ - p₂‖) * R₁ :=
            add_le_add le_rfl (mul_le_mul hG_diff (hu.norm_le hU_norm ht)
              (norm_nonneg _) (mul_nonneg L_G.val_nonneg (norm_nonneg _)))
        _ = L_tot * ‖p₁ - p₂‖ := by ring
        _ ≤ L_tot * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_left hp_lip hL_tot0
  let x := hCara.forwardSol x₀
  have hx_cont : ContinuousOn x (Icc a b) := hCara.continuousOn_forwardSol x₀
  have hx_ac : AbsolutelyContinuousOnInterval x a b :=
    hCara.absolutelyContinuousOnInterval_forwardSol x₀
  have hx_clamp_sol : ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, F_clamp s (x s) :=
    hCara.forwardSol_eq_add_intervalIntegral x₀
  let S : Set ℝ := {c ∈ Icc a b | ∀ t ∈ Icc a c, x t ∈ K}
  have ha_mem : a ∈ S := ⟨left_mem_Icc.mpr hab, fun t ht ↦ by
    rw [le_antisymm ht.2 ht.1]; change hCara.forwardSol x₀ a ∈ K
    rw [hCara.forwardSol_initial]; exact hx₀⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hc ↦ hc.1.2⟩
  set T : ℝ := sSup S
  have hT_Icc : T ∈ Icc a b :=
    ⟨le_csSup hS_bdd ha_mem, csSup_le ⟨a, ha_mem⟩ fun _ hc ↦ hc.1.2⟩
  have hT_S : T ∈ S := by
    refine ⟨hT_Icc, fun t ht ↦ ?_⟩
    rcases ht.2.eq_or_lt with rfl | htT
    · by_contra hnot
      obtain ⟨δ, hδ_pos, hδ_disj⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hnot)
      obtain ⟨η, hη_pos, hη_cont⟩ := Metric.continuousWithinAt_iff.mp (hx_cont T hT_Icc) δ hδ_pos
      obtain ⟨c, hcS, hc_gt⟩ := exists_lt_of_lt_csSup ⟨a, ha_mem⟩ (sub_lt_self T hη_pos)
      have hcT : c ≤ T := le_csSup hS_bdd hcS
      have hdist : dist (x c) (x T) < δ := hη_cont hcS.1 (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hcT)]; linarith)
      exact hδ_disj hdist (hcS.2 c ⟨hcS.1.1, le_rfl⟩)
    · obtain ⟨c, hcS, htc⟩ := exists_lt_of_lt_csSup ⟨a, ha_mem⟩ htT
      exact hcS.2 t ⟨ht.1, htc.le⟩
  have hTb : T = b := by
    by_contra hne
    have hTb_lt : T < b := lt_of_le_of_ne hT_Icc.2 hne
    obtain ⟨η, hη_pos, hη_close⟩ :=
      Metric.continuousWithinAt_iff.mp (hx_cont T hT_Icc) (1 / 2) (by norm_num)
    set c : ℝ := min b (T + η / 2)
    have hc_gt : T < c := lt_min hTb_lt (by linarith)
    have hc_Icc : c ∈ Icc a b := ⟨hT_Icc.1.trans hc_gt.le, min_le_left _ _⟩
    have hx_ball_ac : ∀ s ∈ Icc a c, x s ∈ closedBall (0 : H) R := fun s hs ↦ by
      rcases le_or_gt s T with hsT | hTs
      · exact hK_sub_ball (hT_S.2 s ⟨hs.1, hsT⟩)
      · have hs_Icc : s ∈ Icc a b := ⟨hs.1, hs.2.trans hc_Icc.2⟩
        have hs_dist : dist s T < η := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hTs.le)]
          linarith [min_le_right b (T + η / 2), hs.2]
        have hx_dist : ‖x s - x T‖ < 1 / 2 := by
          simpa only [dist_eq_norm] using hη_close hs_Icc hs_dist
        have hxT_norm : ‖x T‖ ≤ max R₀ 0 :=
          (hR₀ (x T) (hT_S.2 T ⟨hT_Icc.1, le_rfl⟩)).trans (le_max_left R₀ 0)
        rw [mem_closedBall_zero_iff]
        linarith [norm_sub_norm_le (x s) (x T)]
    have hx_unclamped_ac : ∀ t ∈ Icc a c,
        x t = x₀ + ∫ s in a..t, (f (x s) + G (x s) (u s)) := fun t ht ↦ by
      rw [hx_clamp_sol t ⟨ht.1, ht.2.trans hc_Icc.2⟩]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      simp only [F_clamp, radialProj_eq_self (hx_ball_ac s ⟨hs.1, hs.2.trans ht.2⟩)]
    have hc_in_S : c ∈ S := ⟨hc_Icc,
      hK_inv u hu c hc_Icc x (hx_cont.mono (Icc_subset_Icc_right hc_Icc.2)) hx_unclamped_ac⟩
    exact (not_le_of_gt hc_gt) (le_csSup hS_bdd hc_in_S)
  have hx_K : ∀ t ∈ Icc a b, x t ∈ K := hTb ▸ hT_S.2
  have hx_sol : ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, (f (x s) + G (x s) (u s)) := fun t ht ↦ by
    rw [hx_clamp_sol t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [F_clamp, radialProj_eq_self (hK_sub_ball (hx_K s ⟨hs.1, hs.2.trans ht.2⟩))]
  refine ⟨x, hx_ac, hx_K, hx_sol, fun y hy_cont hy_sol ↦ ?_⟩
  have hy_K : ∀ t ∈ Icc a b, y t ∈ K := hK_inv u hu b (right_mem_Icc.mpr hab) y hy_cont hy_sol
  refine hCara.eqOn_forwardSol_of_eq_add_intervalIntegral hy_cont fun t ht ↦ ?_
  rw [hy_sol t ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  simp only [F_clamp, radialProj_eq_self (hK_sub_ball (hy_K s ⟨hs.1, hs.2.trans ht.2⟩))]

/-- **Filippov–Cesari optimal control existence theorem on `[a, b]`.**
Let `H` and `W` be finite-dimensional real Hilbert spaces, `K ⊆ H` compact with `x₀ ∈ K`, and
`U ⊆ W` nonempty, closed, convex, and bounded. If `f : H → H` and `G : H → W →L[ℝ] H` are locally
Lipschitz and `K` is subinterval-invariant on `[a, b]`, `L₀ : H → ℝ` is continuous on `K`, and
`Ψ : W → ℝ` is continuous and convex on `U`, then there exist a Borel-measurable admissible
control `u_star` and AC state trajectory `x_star` in `K` minimizing
`∫ t in a..b, (L₀ (x t) + Ψ (u t))` over **all** admissible controls `u` and their trajectories. -/
theorem exists_optimal_controlAffine_on_Icc
    {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {a b : ℝ} (hab : a ≤ b) {K : Set H} (hK : IsCompact K) {x₀ : H} (hx₀ : x₀ ∈ K)
    {U : Set W} (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (hU_bdd : IsBounded U) {f : H → H} (hf_lip : LocallyLipschitz f)
    {G : H → W →L[ℝ] H} (hG_lip : LocallyLipschitz G)
    (hK_inv : ∀ u : ℝ → W, IsAdmissibleControlOn U a b u → ∀ c ∈ Icc a b, ∀ y : ℝ → H,
      ContinuousOn y (Icc a c) →
      (∀ t ∈ Icc a c, y t = x₀ + ∫ s in a..t, (f (y s) + G (y s) (u s))) →
      ∀ t ∈ Icc a c, y t ∈ K)
    {L₀ : H → ℝ} (hL₀ : ContinuousOn L₀ K)
    {Ψ : W → ℝ} (hΨ_cont : ContinuousOn Ψ U) (hΨ_conv : ConvexOn ℝ U Ψ) :
    ∃ (x_star : ℝ → H) (u_star : ℝ → W),
      Measurable u_star ∧ IsAdmissibleControlOn U a b u_star ∧
      AbsolutelyContinuousOnInterval x_star a b ∧
      (∀ t ∈ Icc a b, x_star t ∈ K) ∧
      (∀ t ∈ Icc a b, x_star t = x₀ + ∫ s in a..t, (f (x_star s) + G (x_star s) (u_star s))) ∧
      ∀ (x : ℝ → H) (u : ℝ → W), IsAdmissibleControlOn U a b u →
        ContinuousOn x (Icc a b) →
        (∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, (f (x s) + G (x s) (u s))) →
        (∫ t in a..b, (L₀ (x_star t) + Ψ (u_star t))) ≤
          ∫ t in a..b, (L₀ (x t) + Ψ (u t)) := by
  let μ := volume.restrict (Icc a b)
  have hU_comp : IsCompact U := Metric.isCompact_of_isClosed_isBounded hU_closed hU_bdd
  obtain ⟨R_U, hR_U⟩ := isBounded_iff_forall_norm_le.mp hU_bdd
  set R₁ : ℝ := max R_U 0
  have hU_norm : ∀ w ∈ U, ‖w‖ ≤ R₁ := fun w hw ↦ (hR_U w hw).trans (le_max_left R_U 0)
  obtain ⟨M_L, hM_L⟩ := hK.exists_bound_of_continuousOn hL₀
  obtain ⟨M_Ψ, hM_Ψ⟩ := hU_comp.exists_bound_of_continuousOn hΨ_cont
  have hL₀_int {x : ℝ → H} (hx_cont : ContinuousOn x (Icc a b)) (hx_K : ∀ t ∈ Icc a b, x t ∈ K) :
      IntervalIntegrable (fun t ↦ L₀ (x t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hL₀.comp hx_cont hx_K).integrableOn_Icc
  have hΨ_int {u : ℝ → W} (hu : IsAdmissibleControlOn U a b u) :
      IntervalIntegrable (fun t ↦ Ψ (u t)) volume a b := by
    have hm := hu.memLp_two hU_norm
    have hmem : ∀ᵐ t ∂μ, hm.toLp u t ∈ U := by
      filter_upwards [hm.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t heq ht
      rw [heq]; exact hu.2 t ht
    have hint_lp := integrable_comp_of_ae_mem_Lp hU_closed hU_bdd hΨ_cont hmem
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hint_lp.congr ?_)
    filter_upwards [hm.coeFn_toLp] with t heq; rw [heq]
  let V : Set ℝ := {r : ℝ | ∃ (x : ℝ → H) (u : ℝ → W), IsAdmissibleControlOn U a b u ∧
    ContinuousOn x (Icc a b) ∧
    (∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, (f (x s) + G (x s) (u s))) ∧
    r = ∫ t in a..b, (L₀ (x t) + Ψ (u t))}
  have hV_ne : V.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hU_ne
    have hu₀ := isAdmissibleControlOn_const a b hw₀
    obtain ⟨x_init, hx_ac, _, hx_sol, -⟩ :=
      existsUnique_controlAffine_sol_of_compact_invariance hab hK hx₀ hU_bdd hf_lip hG_lip
        hK_inv hu₀
    have hx_init_cont : ContinuousOn x_init (Icc a b) := uIcc_of_le hab ▸ hx_ac.continuousOn
    exact ⟨_, x_init, fun _ ↦ w₀, hu₀, hx_init_cont, hx_sol, rfl⟩
  set B_low : ℝ := -((b - a) * (max M_L 0 + max M_Ψ 0))
  have hV_bdd : BddBelow V := by
    refine ⟨B_low, ?_⟩
    rintro r ⟨x, u, hu, hx_cont, hx_sol, rfl⟩
    have hx_K := hK_inv u hu b (right_mem_Icc.mpr hab) x hx_cont hx_sol
    have hconst : B_low = ∫ _ in a..b, -(max M_L 0 + max M_Ψ 0) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [B_low]; ring
    rw [hconst]
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
      ((hL₀_int hx_cont hx_K).add (hΨ_int hu)) fun t ht ↦ ?_
    have h1 : -(max M_L 0) ≤ L₀ (x t) :=
      neg_le_of_abs_le ((hM_L _ (hx_K t ht)).trans (le_max_left _ _))
    have h2 : -(max M_Ψ 0) ≤ Ψ (u t) :=
      neg_le_of_abs_le ((hM_Ψ _ (hu.2 t ht)).trans (le_max_left _ _))
    linarith
  set I_opt : ℝ := sInf V
  have hex_seq (n : ℕ) : ∃ (x : ℝ → H) (u : ℝ → W), IsAdmissibleControlOn U a b u ∧
      ContinuousOn x (Icc a b) ∧
      (∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, (f (x s) + G (x s) (u s))) ∧
      (∫ t in a..b, (L₀ (x t) + Ψ (u t))) < I_opt + 1 / ((n : ℝ) + 1) := by
    have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨r, ⟨x, u, hu, hxc, hxs, rfl⟩, hr⟩ :=
      exists_lt_of_csInf_lt hV_ne (lt_add_of_pos_right I_opt hpos_n)
    exact ⟨x, u, hu, hxc, hxs, hr⟩
  choose x_seq u_seq hu_seq hx_cont_seq hx_sol_seq hcost_lt using hex_seq
  have hx_K_seq (n : ℕ) : ∀ t ∈ Icc a b, x_seq n t ∈ K :=
    hK_inv (u_seq n) (hu_seq n) b (right_mem_Icc.mpr hab) (x_seq n) (hx_cont_seq n) (hx_sol_seq n)
  have hcost_ge (n : ℕ) : I_opt ≤ ∫ t in a..b, (L₀ (x_seq n t) + Ψ (u_seq n t)) :=
    csInf_le hV_bdd ⟨x_seq n, u_seq n, hu_seq n, hx_cont_seq n, hx_sol_seq n, rfl⟩
  have hcost_lim : Tendsto (fun n ↦ ∫ t in a..b, (L₀ (x_seq n t) + Ψ (u_seq n t)))
      atTop (𝓝 I_opt) := by
    have hup : Tendsto (fun n : ℕ ↦ I_opt + 1 / ((n : ℝ) + 1)) atTop (𝓝 I_opt) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := I_opt)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hcost_ge
      fun n ↦ (hcost_lt n).le
  obtain ⟨v_raw, -, -, ψ, hψ, ⟨hm_seq, hv_raw_mem, hweak_ψ⟩, -⟩ :=
    TauCeti.exists_subseq_weakStar_of_ae_norm_le (μ := μ)
      (fun n ↦ (hu_seq n).aestronglyMeasurable) (fun n ↦ (hu_seq n).ae_norm_le hU_norm)
  obtain ⟨-, φ, x_star, u_star, hφ, hu_star_meas, hu_star_adm, hu_star_ae, hx_star_ac, hx_star_K,
      hx_unif, hx_star_sol⟩ :=
    exists_subseq_tendstoUniformlyOn_controlAffine_of_tendsto_toWeakSpace_Lp hab hK hU_ne
      hU_closed hU_conv hU_bdd hf_lip.continuous hG_lip.continuous (fun k ↦ hu_seq (ψ k))
      ⟨fun k ↦ hm_seq (ψ k), hweak_ψ⟩ (fun k ↦ hx_cont_seq (ψ k))
      (fun k ↦ hx_K_seq (ψ k)) (fun k ↦ hx_sol_seq (ψ k))
  have hL₀_lim : Tendsto (fun j ↦ ∫ t in a..b, L₀ (x_seq (ψ (φ j)) t)) atTop
      (𝓝 (∫ t in a..b, L₀ (x_star t))) := by
    simp_rw [intervalIntegral.integral_of_le hab]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M_L 0)
      (fun j ↦ ((hL₀.comp (hx_cont_seq (ψ (φ j))) (hx_K_seq (ψ (φ j)))).aestronglyMeasurable
        measurableSet_Icc).mono_set Ioc_subset_Icc_self)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun j ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hM_L _ (hx_K_seq (ψ (φ j)) t (Ioc_subset_Icc_self ht))).trans (le_max_left _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have htI : t ∈ Icc a b := Ioc_subset_Icc_self ht
      exact (hL₀ _ (hx_star_K t htI)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hx_unif.tendsto_at htI)
          (Eventually.of_forall fun j ↦ hx_K_seq (ψ (φ j)) t htI))
  have htot_sub : Tendsto
      (fun j ↦ ∫ t in a..b, (L₀ (x_seq (ψ (φ j)) t) + Ψ (u_seq (ψ (φ j)) t)))
      atTop (𝓝 I_opt) := hcost_lim.comp (hψ.comp hφ).tendsto_atTop
  have hΨ_lim : Tendsto (fun j ↦ ∫ t in a..b, Ψ ((hm_seq (ψ (φ j))).toLp (u_seq (ψ (φ j))) t))
      atTop (𝓝 (I_opt - ∫ t in a..b, L₀ (x_star t))) := by
    have hsub_lim := htot_sub.sub hL₀_lim
    refine hsub_lim.congr fun j ↦ ?_
    have hiL := hL₀_int (hx_cont_seq (ψ (φ j))) (hx_K_seq (ψ (φ j)))
    have hiΨ := hΨ_int (hu_seq (ψ (φ j)))
    rw [intervalIntegral.integral_add hiL hiΨ, add_sub_cancel_left]
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_restrict_iff' measurableSet_Icc |>.mp
      (hm_seq (ψ (φ j))).coeFn_toLp] with t ht htoc
    rw [ht (Ioc_subset_Icc_self htoc)]
  have hv_mem_sub (j : ℕ) : ∀ᵐ t ∂μ, (hm_seq (ψ (φ j))).toLp (u_seq (ψ (φ j))) t ∈ U := by
    filter_upwards [(hm_seq (ψ (φ j))).coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t heq ht
    rw [heq]; exact (hu_seq (ψ (φ j))).2 t ht
  have hΨ_le := integral_le_of_tendsto_toWeakSpace_Lp_of_tendsto hab hU_closed hU_bdd hΨ_cont
    hΨ_conv hv_mem_sub (hweak_ψ.comp hφ.tendsto_atTop) hΨ_lim
  have hΨ_star_eq : (∫ t in a..b, Ψ (u_star t)) =
      ∫ t in a..b, Ψ ((hv_raw_mem.toLp v_raw) t) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_star_ae] with t ht htoc
    rw [ht (Ioc_subset_Icc_self htoc)]
  have hx_star_cont : ContinuousOn x_star (Icc a b) := uIcc_of_le hab ▸ hx_star_ac.continuousOn
  have hstar_le_I : (∫ t in a..b, (L₀ (x_star t) + Ψ (u_star t))) ≤ I_opt := by
    rw [intervalIntegral.integral_add (hL₀_int hx_star_cont hx_star_K)
      (hΨ_int hu_star_adm), hΨ_star_eq]
    linarith
  refine ⟨x_star, u_star, hu_star_meas, hu_star_adm, hx_star_ac, hx_star_K, hx_star_sol,
    fun x u hu hx_cont hx_sol ↦ hstar_le_I.trans (csInf_le hV_bdd ⟨x, u, hu, hx_cont, hx_sol, rfl⟩)⟩

end FilippovCesari

end ODE
