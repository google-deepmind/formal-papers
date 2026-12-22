/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Ekeland Control Metric Space and Needle-Variation Sensitivity Calculus

Complete Ekeland metric space of measurable controls on `[a, b]` and first-order sensitivity
calculus for nonlinear autonomous $C^1$ controlled ODEs on real Banach and Hilbert spaces,
providing the variational foundation for the nonlinear and free-horizon Pontryagin Maximum
Principle.

## Main declarations

* `Dynamics.IsRegularControlField`, `Dynamics.isRegularControlField_def`,
  `Dynamics.isRegularControlField_iff`, `Dynamics.IsRegularControlField.lipschitz_state`,
  `Dynamics.IsRegularControlField.isCaratheodoryLipschitzOn_control`.
* `Dynamics.EkelandControl`, `Dynamics.EkelandControl.mk`, `Dynamics.EkelandControl.ofAEMeasurable`,
  `Dynamics.EkelandControl.const`, `Dynamics.EkelandControl.rep`, `Dynamics.EkelandControl.needle`,
  `Dynamics.instMetricSpaceEkelandControl`, `Dynamics.EkelandControl.dist_eq`,
  `Dynamics.EkelandControl.dist_mk_mk`, `Dynamics.EkelandControl.dist_needle_le`,
  `Dynamics.instCompleteSpaceEkelandControl`.
* `Dynamics.controlTraj`, `Dynamics.controlTraj_initial`, `Dynamics.continuousOn_controlTraj`,
  `Dynamics.absolutelyContinuousOnInterval_controlTraj`,
  `Dynamics.controlTraj_eq_add_intervalIntegral`, `Dynamics.ae_hasDerivAt_controlTraj`,
  `Dynamics.eqOn_controlTraj_of_eq_add_intervalIntegral`, `Dynamics.norm_controlTraj_sub_le`,
  `Dynamics.continuous_controlTraj_eval`.
* `Dynamics.controlJacobian`, `Dynamics.aestronglyMeasurable_controlJacobian`,
  `Dynamics.norm_controlJacobian_le`, `Dynamics.integrableOn_norm_controlJacobian`,
  `Dynamics.existsUnique_controlAdjoint`, `Dynamics.tendsto_inner_initial_variation`,
  `Dynamics.tendsto_inner_needle_variation_of_lebesguePoint`,
  `Dynamics.ae_forall_tendsto_inner_needle_variation`, `Dynamics.ae_tendsto_inner_needle_variation`.
* `Dynamics.isRegularControlField_sin_add_control`, `Dynamics.not_isRegularControlField_state_id`.

## References

* Giovanni Fusco, Monica Motta, Richard Vinter, *Optimal impulsive control for time delay
  systems*, arXiv:2402.11591 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace Dynamics

/-! ### Regular autonomous $C^1$ controlled vector fields -/

section RegularControlField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Type*} [TopologicalSpace U]

/-- An autonomous controlled vector field `f : E × U → E` is **regular** with uniform bound `M`
and state-Jacobian bound `L` if `0 ≤ M`, `0 ≤ L`, `f` is jointly continuous, `x ↦ f (x, u)` is
`C¹` for every `u`, `(x, u) ↦ D_x f (x, u)` is jointly continuous, `‖f (x, u)‖ ≤ M`, and
`‖D_x f (x, u)‖ ≤ L` for all `(x, u)`. -/
@[expose] def IsRegularControlField (f : E × U → E) (M L : ℝ) : Prop :=
  0 ≤ M ∧ 0 ≤ L ∧ Continuous f ∧ (∀ u, ContDiff ℝ 1 (fun x ↦ f (x, u))) ∧
    Continuous (fun p : E × U ↦ fderiv ℝ (fun x ↦ f (x, p.2)) p.1) ∧
    (∀ x u, ‖f (x, u)‖ ≤ M) ∧ (∀ x u, ‖fderiv ℝ (fun y ↦ f (y, u)) x‖ ≤ L)

/-- Definitional unfolding of `Dynamics.IsRegularControlField`. -/
theorem isRegularControlField_def (f : E × U → E) (M L : ℝ) :
    IsRegularControlField f M L =
      (0 ≤ M ∧ 0 ≤ L ∧ Continuous f ∧ (∀ u, ContDiff ℝ 1 (fun x ↦ f (x, u))) ∧
        Continuous (fun p : E × U ↦ fderiv ℝ (fun x ↦ f (x, p.2)) p.1) ∧
        (∀ x u, ‖f (x, u)‖ ≤ M) ∧ (∀ x u, ‖fderiv ℝ (fun y ↦ f (y, u)) x‖ ≤ L)) := rfl

@[simp, grind =]
theorem isRegularControlField_iff (f : E × U → E) (M L : ℝ) :
    IsRegularControlField f M L ↔
      0 ≤ M ∧ 0 ≤ L ∧ Continuous f ∧ (∀ u, ContDiff ℝ 1 (fun x ↦ f (x, u))) ∧
        Continuous (fun p : E × U ↦ fderiv ℝ (fun x ↦ f (x, p.2)) p.1) ∧
        (∀ x u, ‖f (x, u)‖ ≤ M) ∧ (∀ x u, ‖fderiv ℝ (fun y ↦ f (y, u)) x‖ ≤ L) := Iff.rfl

section Accessors
variable {f : E × U → E} {M L : ℝ}

theorem IsRegularControlField.nonneg_bound (hf : IsRegularControlField f M L) : 0 ≤ M := hf.1

theorem IsRegularControlField.nonneg_lip (hf : IsRegularControlField f M L) : 0 ≤ L := hf.2.1

theorem IsRegularControlField.continuous (hf : IsRegularControlField f M L) : Continuous f :=
  hf.2.2.1

theorem IsRegularControlField.contDiff_state (hf : IsRegularControlField f M L) (u : U) :
    ContDiff ℝ 1 (fun x ↦ f (x, u)) := hf.2.2.2.1 u

theorem IsRegularControlField.differentiable_state (hf : IsRegularControlField f M L) (u : U) :
    Differentiable ℝ (fun x ↦ f (x, u)) := (hf.contDiff_state u).differentiable one_ne_zero

theorem IsRegularControlField.continuous_fderiv (hf : IsRegularControlField f M L) :
    Continuous (fun p : E × U ↦ fderiv ℝ (fun x ↦ f (x, p.2)) p.1) := hf.2.2.2.2.1

theorem IsRegularControlField.norm_le (hf : IsRegularControlField f M L) (x : E) (u : U) :
    ‖f (x, u)‖ ≤ M := hf.2.2.2.2.2.1 x u

theorem IsRegularControlField.norm_fderiv_le (hf : IsRegularControlField f M L) (x : E) (u : U) :
    ‖fderiv ℝ (fun y ↦ f (y, u)) x‖ ≤ L := hf.2.2.2.2.2.2 x u

/-- Uniform global state-Lipschitz bound from the mean value theorem. -/
theorem IsRegularControlField.lipschitz_state (hf : IsRegularControlField f M L)
    (x₁ x₂ : E) (u : U) : ‖f (x₁, u) - f (x₂, u)‖ ≤ L * ‖x₁ - x₂‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hf.differentiable_state u x)
    (fun x _ ↦ hf.norm_fderiv_le x u) (mem_univ x₂) (mem_univ x₁)

/-- A regular controlled vector field paired with an `AEStronglyMeasurable` control is
$L^1$-Carathéodory-Lipschitz on `[a, b]` with constant Lipschitz weight `L`. -/
theorem IsRegularControlField.isCaratheodoryLipschitzOn_control {a b : ℝ}
    (hf : IsRegularControlField f M L) (hab : a ≤ b) {u : ℝ → U}
    (hu : AEStronglyMeasurable u (volume.restrict (Icc a b))) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f (x, u t)) a b (fun _ ↦ L) := by
  have hmeas : ∀ x : E,
      AEStronglyMeasurable (fun t ↦ f (x, u t)) (volume.restrict (Icc a b)) := fun x ↦
    (hf.continuous.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable hu
  exact ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hf.nonneg_lip, hmeas,
    (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono' (hmeas 0)
      (Eventually.of_forall fun t ↦ hf.norm_le 0 (u t)),
    Eventually.of_forall fun t x y ↦ hf.lipschitz_state x y (u t)⟩

end Accessors
end RegularControlField

/-! ### Ekeland control metric space -/

section EkelandControlSpace

/-- The **Ekeland control space** on `[a, b]` with values in `U`: equivalence classes of
almost-everywhere strongly measurable controls `u : ℝ → U` modulo a.e. equality on `[a, b]`,
equipped with the Ekeland metric `d(u, v) = volume({t ∈ [a, b] | u(t) ≠ v(t)})`. -/
@[ext]
structure EkelandControl (a b : ℝ) (U : Type*) [TopologicalSpace U] where ofAEEqFun ::
  /-- Underlying `MeasureTheory.AEEqFun` equivalence class on `volume.restrict (Icc a b)`. -/
  toAEEqFun : ℝ →ₘ[volume.restrict (Icc a b)] U

variable {a b : ℝ} {U : Type*} [TopologicalSpace U]

/-- Construct an Ekeland control on `[a, b]` from an `AEStronglyMeasurable` function `u : ℝ → U`. -/
noncomputable def EkelandControl.mk (u : ℝ → U)
    (hu : AEStronglyMeasurable u (volume.restrict (Icc a b))) : EkelandControl a b U :=
  ⟨AEEqFun.mk u hu⟩

/-- Construct an Ekeland control on `[a, b]` from an `AEMeasurable` function into a
second-countable Borel metrizable space. -/
noncomputable def EkelandControl.ofAEMeasurable [PseudoMetrizableSpace U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    (u : ℝ → U) (hu : AEMeasurable u (volume.restrict (Icc a b))) : EkelandControl a b U :=
  EkelandControl.mk u hu.aestronglyMeasurable

/-- The constant Ekeland control on `[a, b]` taking value `v : U`. -/
noncomputable def EkelandControl.const (a b : ℝ) (v : U) : EkelandControl a b U :=
  ⟨AEEqFun.const ℝ v⟩

/-- Canonical strongly measurable representative `ℝ → U` of an Ekeland control. -/
noncomputable def EkelandControl.rep (u : EkelandControl a b U) : ℝ → U := u.toAEEqFun

theorem EkelandControl.stronglyMeasurable_rep (u : EkelandControl a b U) :
    StronglyMeasurable u.rep := u.toAEEqFun.stronglyMeasurable

theorem EkelandControl.aestronglyMeasurable_rep (u : EkelandControl a b U) :
    AEStronglyMeasurable u.rep (volume.restrict (Icc a b)) :=
  u.stronglyMeasurable_rep.aestronglyMeasurable

theorem EkelandControl.rep_mk_ae (u : ℝ → U)
    (hu : AEStronglyMeasurable u (volume.restrict (Icc a b))) :
    (EkelandControl.mk (a := a) (b := b) u hu).rep =ᵐ[volume.restrict (Icc a b)] u :=
  AEEqFun.coeFn_mk u hu

theorem EkelandControl.rep_const_ae (v : U) :
    (EkelandControl.const a b v).rep =ᵐ[volume.restrict (Icc a b)] fun _ ↦ v :=
  AEEqFun.coeFn_const ℝ v

@[simp, grind =]
theorem EkelandControl.mk_eq_mk_iff {u v : ℝ → U}
    (hu : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hv : AEStronglyMeasurable v (volume.restrict (Icc a b))) :
    EkelandControl.mk (a := a) (b := b) u hu = EkelandControl.mk v hv ↔
      u =ᵐ[volume.restrict (Icc a b)] v := by rw [EkelandControl.ext_iff]; exact AEEqFun.mk_eq_mk

/-- **Needle variation** of `u` at time `τ` of width `ε` with value `v : U`, replacing `u` by `v`
on `(τ - ε, τ]`. -/
noncomputable def EkelandControl.needle (u : EkelandControl a b U) (τ ε : ℝ) (v : U) :
    EkelandControl a b U :=
  EkelandControl.mk (fun t ↦ if t ∈ Ioc (τ - ε) τ then v else u.rep t)
    (stronglyMeasurable_const.ite measurableSet_Ioc u.stronglyMeasurable_rep).aestronglyMeasurable

theorem EkelandControl.rep_needle_ae (u : EkelandControl a b U) (τ ε : ℝ) (v : U) :
    (u.needle τ ε v).rep =ᵐ[volume.restrict (Icc a b)]
      fun t ↦ if t ∈ Ioc (τ - ε) τ then v else u.rep t := EkelandControl.rep_mk_ae _ _

/-- A needle variation of nonpositive width `ε ≤ 0` leaves the control unchanged. -/
theorem EkelandControl.needle_of_nonpos (u : EkelandControl a b U) {τ ε : ℝ} (hε : ε ≤ 0)
    (v : U) : u.needle τ ε v = u := by
  refine EkelandControl.ext (AEEqFun.ext ?_)
  filter_upwards [u.rep_needle_ae τ ε v] with t ht
  have hnot : t ∉ Ioc (τ - ε) τ := fun h ↦ by linarith [h.1, h.2]
  simpa only [EkelandControl.rep, hnot, ↓reduceIte] using ht

private lemma measure_restrict_Icc_ne_top (a b : ℝ) (s : Set ℝ) :
    volume.restrict (Icc a b) s ≠ ⊤ :=
  ((measure_mono (subset_univ s)).trans_lt
    (by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top)).ne

/-- The **Ekeland metric** on `EkelandControl a b U`:
`dist u v = (volume.restrict (Icc a b) {t | u.rep t ≠ v.rep t}).toReal`. -/
noncomputable instance instMetricSpaceEkelandControl : MetricSpace (EkelandControl a b U) where
  dist u v := (volume.restrict (Icc a b) {t | u.rep t ≠ v.rep t}).toReal
  dist_self u := by simp
  dist_comm u v := congrArg ENNReal.toReal
    (congrArg (volume.restrict (Icc a b)) (by ext t; exact ne_comm))
  dist_triangle u v w := by
    have hsub : {t | u.rep t ≠ w.rep t} ⊆
        {t | u.rep t ≠ v.rep t} ∪ {t | v.rep t ≠ w.rep t} := fun t ht ↦ by
      by_cases h : u.rep t = v.rep t
      · exact Or.inr (fun heq ↦ ht (h.trans heq))
      · exact Or.inl h
    have hf1 := measure_restrict_Icc_ne_top a b {t | u.rep t ≠ v.rep t}
    have hf2 := measure_restrict_Icc_ne_top a b {t | v.rep t ≠ w.rep t}
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))).trans_eq (ENNReal.toReal_add hf1 hf2)
  eq_of_dist_eq_zero := by
    intro u v h
    have h0 : volume.restrict (Icc a b) {t | u.rep t ≠ v.rep t} = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_restrict_Icc_ne_top a b _)
    exact EkelandControl.ext (AEEqFun.ext (by rw [Filter.EventuallyEq, ae_iff]; exact h0))

/-- Definitional formula for the Ekeland distance on `EkelandControl a b U`. -/
theorem EkelandControl.dist_eq (u v : EkelandControl a b U) :
    dist u v = (volume.restrict (Icc a b) {t | u.rep t ≠ v.rep t}).toReal := rfl

@[simp, grind =]
theorem EkelandControl.dist_mk_mk {u v : ℝ → U}
    (hu : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hv : AEStronglyMeasurable v (volume.restrict (Icc a b))) :
    dist (EkelandControl.mk (a := a) (b := b) u hu) (EkelandControl.mk v hv) =
      (volume.restrict (Icc a b) {t | u t ≠ v t}).toReal := by
  rw [EkelandControl.dist_eq]; congr 1; refine measure_congr ?_
  filter_upwards [EkelandControl.rep_mk_ae (a := a) (b := b) u hu,
    EkelandControl.rep_mk_ae (a := a) (b := b) v hv] with t htu htv
  simp only [htu, htv]

/-- Quantitative Ekeland distance bound for a needle variation:
`dist (u.needle τ ε v) u ≤ max ε 0`. -/
theorem EkelandControl.dist_needle_le (u : EkelandControl a b U) (τ ε : ℝ) (v : U) :
    dist (u.needle τ ε v) u ≤ max ε 0 := by
  have hmeas_eq : volume.restrict (Icc a b) {t | (u.needle τ ε v).rep t ≠ u.rep t} =
      volume.restrict (Icc a b) {t | (if t ∈ Ioc (τ - ε) τ then v else u.rep t) ≠ u.rep t} := by
    refine measure_congr ?_
    filter_upwards [u.rep_needle_ae τ ε v] with t ht
    simp only [ht]
  have hsub : {t | (if t ∈ Ioc (τ - ε) τ then v else u.rep t) ≠ u.rep t} ⊆ Ioc (τ - ε) τ :=
    fun _ ht ↦ by by_contra hnot; exact ht (by simp only [hnot, ↓reduceIte])
  rw [EkelandControl.dist_eq, hmeas_eq]
  exact (ENNReal.toReal_mono measure_Ioc_lt_top.ne
    ((measure_mono hsub).trans (Measure.restrict_apply_le _ _))).trans_eq
    (by rw [Real.volume_Ioc, sub_sub_cancel, ENNReal.toReal_ofReal'])

/-- **Completeness of the Ekeland control metric space** (via Borel–Cantelli on a fast Cauchy
subsequence). -/
instance instCompleteSpaceEkelandControl [PseudoMetrizableSpace U] :
    CompleteSpace (EkelandControl a b U) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_; classical
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let N : ℕ → ℕ := fun k ↦
    Classical.choose (Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ k) (by positivity))
  have hN : ∀ k, ∀ m ≥ N k, ∀ n ≥ N k, dist (u m) (u n) < (1 / 2 : ℝ) ^ k :=
    fun k ↦ Classical.choose_spec (Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ k) (by positivity))
  let φ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
  have hN_le : ∀ k, N k ≤ φ k := fun k ↦ by cases k <;> [exact le_rfl; exact le_max_right _ _]
  let f : ℕ → ℝ → U := fun k ↦ (u (φ k)).rep
  let A : ℕ → Set ℝ := fun k ↦ {t | f k t ≠ f (k + 1) t}
  have hμA : ∀ k, μ (A k) ≤ (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
    rw [← ENNReal.ofReal_toReal (measure_restrict_Icc_ne_top a b (A k))]
    exact (ENNReal.ofReal_le_ofReal (hN k (φ k) (hN_le k) (φ (k + 1))
      ((hN_le k).trans (hφ_strict (Nat.lt_succ_self k)).le)).le).trans_eq (by
        rw [ENNReal.ofReal_pow (by positivity), one_div,
          ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat])
  have hsum_ne_top : ∑' k, μ (A k) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric]; exact ENNReal.inv_ne_top.mpr (by norm_num))
      (tsum_le_tsum hμA)
  have hae_stab : ∀ᵐ t ∂μ, ∀ᶠ k in atTop, f k t = f (k + 1) t := by
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_)
      (MeasureTheory.measure_limsup_atTop_eq_zero hsum_ne_top)
    rw [mem_ofPred_eq, eventually_atTop] at ht; push Not at ht
    simp only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion]
    intro m; obtain ⟨k, hk, hne⟩ := ht m; exact ⟨k, hk, hne⟩
  let g : ℝ → U := fun t ↦
    if h : ∃ m, ∀ k ≥ m, f k t = f m t then f (Nat.find h) t else f 0 t
  have hconst : ∀ {t m}, (∀ k ≥ m, f k t = f (k + 1) t) → ∀ k ≥ m, f k t = f m t := by
    intro t m h k hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simp
    | succ d ih =>
        rw [← Nat.add_assoc, ← h (m + d) (Nat.le_add_right m d), ih (Nat.le_add_right m d)]
  have hg_meas : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (u (φ k)).aestronglyMeasurable_rep) (by
      filter_upwards [hae_stab] with t ht
      obtain ⟨m, hm⟩ := eventually_atTop.mp ht
      have hex : ∃ m, ∀ k ≥ m, f k t = f m t := ⟨m, hconst hm⟩
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨Nat.find hex, fun k hk ↦ ?_⟩)
      simp only [g, hex, ↓reduceDIte]; exact (Nat.find_spec hex k hk).symm)
  let v : EkelandControl a b U := EkelandControl.mk g hg_meas
  refine ⟨v, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_strict.tendsto_atTop ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const 2)) ε hε
  refine ⟨K, fun k hk ↦ ?_⟩
  have hsub : {t | f k t ≠ g t} ⊆ ⋃ j : ℕ, A (k + j) := fun t ht ↦ by
    by_contra hnot; simp only [mem_iUnion, not_exists, A, mem_ofPred_eq, not_not] at hnot
    have hstep_k : ∀ j ≥ k, f j t = f (j + 1) t := fun j hj ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; exact hnot d
    have hex : ∃ m, ∀ j ≥ m, f j t = f m t := ⟨k, hconst hstep_k⟩
    exact ht (by
      simp only [g, hex, ↓reduceDIte]
      exact (hconst hstep_k (max k (Nat.find hex)) (le_max_left _ _)).symm.trans
        (Nat.find_spec hex (max k (Nat.find hex)) (le_max_right _ _)))
  have hle_enn : μ {t | f k t ≠ g t} ≤ (2⁻¹ : ℝ≥0∞) ^ k * 2 := by
    calc μ {t | f k t ≠ g t}
      _ ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + j) :=
          ((measure_mono hsub).trans (measure_iUnion_le _)).trans (tsum_le_tsum fun j ↦ hμA (k + j))
      _ = (2⁻¹ : ℝ≥0∞) ^ k * ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j := by
          simp_rw [pow_add]; rw [ENNReal.tsum_mul_left]
      _ = (2⁻¹ : ℝ≥0∞) ^ k * 2 := by
          rw [ENNReal.tsum_geometric]; congr 1
          rw [show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by
            rw [show (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ by
              rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)],
              ENNReal.add_sub_cancel_left (by norm_num)], inv_inv]
  have hmeas_eq : μ {t | (u (φ k)).rep t ≠ v.rep t} = μ {t | f k t ≠ g t} := by
    refine measure_congr ?_
    filter_upwards [EkelandControl.rep_mk_ae (a := a) (b := b) g hg_meas] with t ht
    simp only [f, v, ht]
  have hdist_le : dist (u (φ k)) v ≤ (1 / 2 : ℝ) ^ k * 2 := by
    rw [EkelandControl.dist_eq, hmeas_eq]
    exact (ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (by norm_num)) hle_enn).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, one_div])
  have hK' := hK k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK'
  exact hdist_le.trans_lt hK'

end EkelandControlSpace

/-! ### Controlled state trajectories and joint Lipschitz continuity -/

section ControlledTrajectories

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {U : Type*} [TopologicalSpace U] {f : E × U → E} {M L a b : ℝ}

/-- The unique global Carathéodory controlled trajectory on `[a, b]` solving
`x(t) = x₀ + ∫ s in a..t, f (x(s), u(s))` for `x₀ : E` and `u : EkelandControl a b U`. -/
noncomputable def controlTraj (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ : E) (u : EkelandControl a b U) : ℝ → E :=
  (hf.isCaratheodoryLipschitzOn_control hab u.aestronglyMeasurable_rep).forwardSol x₀

@[simp, grind =]
theorem controlTraj_initial (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ : E) (u : EkelandControl a b U) : controlTraj hf hab x₀ u a = x₀ :=
  (hf.isCaratheodoryLipschitzOn_control hab u.aestronglyMeasurable_rep).forwardSol_initial x₀

/-- Continuity of `controlTraj hf hab x₀ u` on `[a, b]`. -/
theorem continuousOn_controlTraj (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ : E) (u : EkelandControl a b U) : ContinuousOn (controlTraj hf hab x₀ u) (Icc a b) :=
  (hf.isCaratheodoryLipschitzOn_control hab u.aestronglyMeasurable_rep).continuousOn_forwardSol x₀

/-- Absolute continuity of `controlTraj hf hab x₀ u` on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_controlTraj (hf : IsRegularControlField f M L)
    (hab : a ≤ b) (x₀ : E) (u : EkelandControl a b U) :
    AbsolutelyContinuousOnInterval (controlTraj hf hab x₀ u) a b :=
  (hf.isCaratheodoryLipschitzOn_control hab
    u.aestronglyMeasurable_rep).absolutelyContinuousOnInterval_forwardSol x₀

/-- Integral equation satisfied by `controlTraj hf hab x₀ u` on `[a, b]`. -/
theorem controlTraj_eq_add_intervalIntegral (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ : E) (u : EkelandControl a b U) :
    ∀ t ∈ Icc a b, controlTraj hf hab x₀ u t =
      x₀ + ∫ s in a..t, f (controlTraj hf hab x₀ u s, u.rep s) :=
  (hf.isCaratheodoryLipschitzOn_control hab
    u.aestronglyMeasurable_rep).forwardSol_eq_add_intervalIntegral x₀

/-- Integral equation for `controlTraj hf hab x₀ u` using any a.e.-equivalent representative. -/
theorem controlTraj_eq_add_intervalIntegral_of_ae_eq (hf : IsRegularControlField f M L)
    (hab : a ≤ b) (x₀ : E) (u : EkelandControl a b U) {v : ℝ → U}
    (hv : v =ᵐ[volume.restrict (Icc a b)] u.rep) :
    ∀ t ∈ Icc a b, controlTraj hf hab x₀ u t =
      x₀ + ∫ s in a..t, f (controlTraj hf hab x₀ u s, v s) := fun t ht ↦ by
  rw [controlTraj_eq_add_intervalIntegral hf hab x₀ u t ht]; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hv] with s hs hst
  rw [hs (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hst) |>.imp_right (·.trans ht.2))]

/-- Almost-everywhere differential equation satisfied by `controlTraj hf hab x₀ u` on `[a, b]`. -/
theorem ae_hasDerivAt_controlTraj (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ : E) (u : EkelandControl a b U) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (controlTraj hf hab x₀ u) (f (controlTraj hf hab x₀ u t, u.rep t)) t :=
  (hf.isCaratheodoryLipschitzOn_control hab u.aestronglyMeasurable_rep).ae_hasDerivAt_forwardSol x₀

/-- Uniqueness of continuous controlled integral trajectories on `[a, b]`. -/
theorem eqOn_controlTraj_of_eq_add_intervalIntegral (hf : IsRegularControlField f M L)
    (hab : a ≤ b) {x₀ : E} {u : EkelandControl a b U} {x : ℝ → E}
    (hx : ContinuousOn x (Icc a b))
    (hsol : ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, f (x s, u.rep s)) :
    EqOn x (controlTraj hf hab x₀ u) (Icc a b) :=
  (hf.isCaratheodoryLipschitzOn_control hab
    u.aestronglyMeasurable_rep).eqOn_forwardSol_of_eq_add_intervalIntegral hx hsol

private lemma controlTraj_eq_add_intervalIntegral_from (hf : IsRegularControlField f M L)
    (hab : a ≤ b) (x₀ : E) (u : EkelandControl a b U) {c t : ℝ}
    (hc : c ∈ Icc a b) (ht : t ∈ Icc c b) :
    controlTraj hf hab x₀ u t =
      controlTraj hf hab x₀ u c + ∫ s in c..t, f (controlTraj hf hab x₀ u s, u.rep s) := by
  have hint := (hf.isCaratheodoryLipschitzOn_control hab
    u.aestronglyMeasurable_rep).integrableOn_comp (continuousOn_controlTraj hf hab x₀ u)
  rw [controlTraj_eq_add_intervalIntegral hf hab x₀ u t ⟨hc.1.trans ht.1, ht.2⟩,
    controlTraj_eq_add_intervalIntegral hf hab x₀ u c hc, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hc.1).mpr
        (hint.mono_set (Icc_subset_Icc_right hc.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hint.mono_set (Icc_subset_Icc hc.1 ht.2)))]

/-- **Joint Lipschitz continuity of controlled trajectories** in initial state `x₀` and Ekeland
control `u`: `‖x₁(t) - x₂(t)‖ ≤ (‖x₁ - x₂‖ + 2 M · dist(u₁, u₂)) · exp(L (b - a))`. -/
theorem norm_controlTraj_sub_le (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₁ x₂ : E) (u₁ u₂ : EkelandControl a b U) :
    ∀ t ∈ Icc a b,
      ‖controlTraj hf hab x₁ u₁ t - controlTraj hf hab x₂ u₂ t‖ ≤
        (‖x₁ - x₂‖ + 2 * M * dist u₁ u₂) * Real.exp (L * (b - a)) := by
  intro t ht
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let c₁ := hf.isCaratheodoryLipschitzOn_control hab u₁.aestronglyMeasurable_rep
  let c₂ := hf.isCaratheodoryLipschitzOn_control hab u₂.aestronglyMeasurable_rep
  set y₂ := controlTraj hf hab x₂ u₂
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₂ := fun s z ↦ f (z, u₂.rep s)) c₁
    (continuousOn_controlTraj hf hab x₁ u₁) (continuousOn_controlTraj hf hab x₂ u₂)
    (c₂.integrableOn_comp (continuousOn_controlTraj hf hab x₂ u₂))
    (fun r hr ↦ by
      rw [controlTraj_initial]; exact controlTraj_eq_add_intervalIntegral hf hab x₁ u₁ r hr)
    (fun r hr ↦ by
      rw [controlTraj_initial]; exact controlTraj_eq_add_intervalIntegral hf hab x₂ u₂ r hr) t ht
  rw [controlTraj_initial, controlTraj_initial] at hgr
  let g : ℝ → ℝ := fun s ↦ ‖f (y₂ s, u₁.rep s) - f (y₂ s, u₂.rep s)‖
  have hg_int : IntegrableOn g (Icc a b) :=
    ((c₁.integrableOn_comp (continuousOn_controlTraj hf hab x₂ u₂)).sub
      (c₂.integrableOn_comp (continuousOn_controlTraj hf hab x₂ u₂))).norm
  let T : Set ℝ := {s | hg_int.aestronglyMeasurable.mk g s ≠ 0}
  have hT_meas : MeasurableSet T :=
    hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable (measurableSet_singleton 0).compl
  have hT_sub_ae : (T : Set ℝ) ≤ᵐ[μ] {s | u₁.rep s ≠ u₂.rep s} :=
    hg_int.aestronglyMeasurable.ae_eq_mk.mono fun _ hs hTs heq ↦ hTs (by rw [← hs]; simp [g, heq])
  have hint_le : (∫ s in a..t, g s) ≤ 2 * M * dist u₁ u₂ := by
    rw [intervalIntegral.integral_of_le ht.1]
    have hle_ind : ∀ᵐ s ∂μ, g s ≤ T.indicator (fun _ ↦ 2 * M) s := by
      filter_upwards [hg_int.aestronglyMeasurable.ae_eq_mk] with s hs
      by_cases hTs : s ∈ T
      · rw [Set.indicator_of_mem hTs]
        linarith [norm_sub_le (f (y₂ s, u₁.rep s)) (f (y₂ s, u₂.rep s)),
          hf.norm_le (y₂ s) (u₁.rep s), hf.norm_le (y₂ s) (u₂.rep s)]
      · rw [Set.indicator_of_notMem hTs]; linarith [hs.trans (not_ne_iff.mp hTs)]
    calc (∫ s in Ioc a t, g s)
      _ ≤ ∫ s, g s ∂μ := setIntegral_mono_set hg_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩)
      _ ≤ ∫ s, T.indicator (fun _ ↦ (2 * M : ℝ)) s ∂μ :=
          integral_mono_ae hg_int ((integrable_const (2 * M)).indicator hT_meas) hle_ind
      _ = (μ T).toReal * (2 * M) := by
          rw [integral_indicator_const _ hT_meas, smul_eq_mul, Measure.real]
      _ ≤ dist u₁ u₂ * (2 * M) := mul_le_mul_of_nonneg_right
          (ENNReal.toReal_mono (measure_restrict_Icc_ne_top a b _) (measure_mono_ae hT_sub_ae))
          (by linarith [hf.nonneg_bound])
      _ = 2 * M * dist u₁ u₂ := mul_comm _ _
  have hexp_le : Real.exp (∫ _ in a..t, L) ≤ Real.exp (L * (b - a)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact Real.exp_le_exp.mpr (by nlinarith [hf.nonneg_lip, ht.2])
  exact hgr.trans (mul_le_mul (add_le_add le_rfl hint_le) hexp_le (Real.exp_nonneg _)
    (add_nonneg (norm_nonneg _) (mul_nonneg (by linarith [hf.nonneg_bound]) dist_nonneg)))

/-- Joint continuity of `(x₀, u) ↦ controlTraj hf hab x₀ u t` on `E × EkelandControl a b U`. -/
theorem continuous_controlTraj_eval (hf : IsRegularControlField f M L) (hab : a ≤ b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Continuous (fun p : E × EkelandControl a b U ↦ controlTraj hf hab p.1 p.2 t) := by
  let K : ℝ := (1 + 2 * M) * Real.exp (L * (b - a))
  refine (LipschitzWith.of_dist_le_mul
    (K := ⟨K, mul_nonneg (by linarith [hf.nonneg_bound]) (Real.exp_nonneg _)⟩)
    fun p₁ p₂ ↦ ?_).continuous
  rw [dist_eq_norm]
  have h1 : ‖p₁.1 - p₂.1‖ ≤ dist p₁ p₂ := by rw [← dist_eq_norm]; exact le_max_left _ _
  have h2 : dist p₁.2 p₂.2 ≤ dist p₁ p₂ := le_max_right _ _
  exact (norm_controlTraj_sub_le hf hab p₁.1 p₂.1 p₁.2 p₂.2 t ht).trans (by
    calc (‖p₁.1 - p₂.1‖ + 2 * M * dist p₁.2 p₂.2) * Real.exp (L * (b - a))
      _ ≤ (dist p₁ p₂ + 2 * M * dist p₁ p₂) * Real.exp (L * (b - a)) := by
          gcongr; linarith [hf.nonneg_bound]
      _ = K * dist p₁ p₂ := by dsimp only [K]; ring)

end ControlledTrajectories

/-! ### Linearized state Jacobian, backward adjoint, and first-order sensitivity -/

section Sensitivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {U : Type*} [TopologicalSpace U] {f : E × U → E} {M L a b : ℝ}

/-- Linearized state Jacobian `A(t) = D_x f(x(t), u(t))` along `x = controlTraj hf hab x₀ u`. -/
@[expose] noncomputable def controlJacobian (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ : E) (u : EkelandControl a b U) (t : ℝ) : E →L[ℝ] E :=
  fderiv ℝ (fun y ↦ f (y, u.rep t)) (controlTraj hf hab x₀ u t)

/-- Definitional unfolding of `Dynamics.controlJacobian`. -/
theorem controlJacobian_def (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ : E) (u : EkelandControl a b U) (t : ℝ) :
    controlJacobian hf hab x₀ u t =
      fderiv ℝ (fun y ↦ f (y, u.rep t)) (controlTraj hf hab x₀ u t) := rfl

/-- Strong measurability of `controlJacobian hf hab x₀ u` on `[a, b]`. -/
theorem aestronglyMeasurable_controlJacobian (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ : E) (u : EkelandControl a b U) :
    AEStronglyMeasurable (controlJacobian hf hab x₀ u) (volume.restrict (Icc a b)) :=
  hf.continuous_fderiv.comp_aestronglyMeasurable
    (((continuousOn_controlTraj hf hab x₀ u).aestronglyMeasurable measurableSet_Icc).prodMk
      u.aestronglyMeasurable_rep)

/-- Operator-norm bound `‖controlJacobian hf hab x₀ u t‖ ≤ L`. -/
theorem norm_controlJacobian_le (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ : E) (u : EkelandControl a b U) (t : ℝ) :
    ‖controlJacobian hf hab x₀ u t‖ ≤ L := hf.norm_fderiv_le _ _

/-- Integrability of `t ↦ ‖controlJacobian hf hab x₀ u t‖` on `[a, b]`. -/
theorem integrableOn_norm_controlJacobian (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ : E) (u : EkelandControl a b U) :
    IntegrableOn (fun t ↦ ‖controlJacobian hf hab x₀ u t‖) (Icc a b) :=
  (integrableOn_const (C := L) (hs := measure_Icc_lt_top.ne)).mono'
    (aestronglyMeasurable_controlJacobian hf hab x₀ u).norm
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_controlJacobian_le hf hab x₀ u t)

/-- Global existence and uniqueness for the homogeneous backward adjoint ODE
`p(t) = p_b + ∫ s in t..b, (D_x f(x(s), u(s)))^* p(s)` along a controlled trajectory. -/
theorem existsUnique_controlAdjoint (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ : E) (u : EkelandControl a b U) (p_b : E) :
    ∃ p : ℝ → E,
      AbsolutelyContinuousOnInterval p a b ∧ p b = p_b ∧
      (∀ t ∈ Icc a b, p t = p_b + ∫ s in t..b, (controlJacobian hf hab x₀ u s).adjoint (p s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt p (-(controlJacobian hf hab x₀ u t).adjoint (p t)) t) ∧
      ∀ q : ℝ → E, ContinuousOn q (Icc a b) →
        (∀ t ∈ Icc a b, q t = p_b + ∫ s in t..b, (controlJacobian hf hab x₀ u s).adjoint (q s)) →
        EqOn q p (Icc a b) := by
  obtain ⟨p, h_ac, h_pb, h_int, h_deriv, h_uniq⟩ := ODE.existsUnique_backwardAdjointSol hab
    (aestronglyMeasurable_controlJacobian hf hab x₀ u)
    (integrableOn_norm_controlJacobian hf hab x₀ u) (integrableOn_zero (μ := volume)) p_b
  exact ⟨p, h_ac, h_pb, fun t ht ↦ by simpa only [Pi.zero_apply, add_zero] using h_int t ht,
    h_deriv.mono fun t ht ↦ by simpa only [Pi.zero_apply, sub_zero] using ht,
    fun q hq hq_sol ↦ h_uniq q hq fun t ht ↦ by
      simpa only [Pi.zero_apply, add_zero] using hq_sol t ht⟩

private lemma tendsto_integral_linearization_remainder (hf : IsRegularControlField f M L)
    (hab : a ≤ b) {x₀ : E} {u : EkelandControl a b U} {c C : ℝ} (hc : c ∈ Icc a b)
    (hc_car : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f (x, u.rep t)) c b (fun _ ↦ L))
    (hfx_int : IntegrableOn (fun s ↦ f (controlTraj hf hab x₀ u s, u.rep s)) (Icc c b))
    (hlin : ODE.IsCaratheodoryLipschitzOn (fun t z ↦ controlJacobian hf hab x₀ u t z + 0) c b
      (fun t ↦ ‖controlJacobian hf hab x₀ u t‖))
    {x_fam : ℝ → ℝ → E}
    (hx_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (x_fam ε) (Icc c b))
    (hx_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ t ∈ Icc c b, ‖x_fam ε t - controlTraj hf hab x₀ u t‖ ≤ C * ε) :
    Tendsto (fun ε : ℝ ↦ ∫ s in Ioc c b,
        ‖ε⁻¹ • (f (x_fam ε s, u.rep s) - f (controlTraj hf hab x₀ u s, u.rep s) -
          controlJacobian hf hab x₀ u s (x_fam ε s - controlTraj hf hab x₀ u s))‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set x := controlTraj hf hab x₀ u; set A := controlJacobian hf hab x₀ u
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1
  have hmeas_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun s ↦
      ‖ε⁻¹ • (f (x_fam ε s, u.rep s) - f (x s, u.rep s) - A s (x_fam ε s - x s))‖)
      (volume.restrict (Ioc c b)) := by
    filter_upwards [hx_cont] with ε hε_cont
    have h3 : AEStronglyMeasurable (fun s ↦ A s (x_fam ε s - x s)) (volume.restrict (Icc c b)) := by
      simpa only [Pi.sub_apply, Pi.zero_apply, add_zero] using
        (hlin.integrableOn_comp
          (hε_cont.sub ((continuousOn_controlTraj hf hab x₀ u).mono hsub))).aestronglyMeasurable
    exact (((((hc_car.integrableOn_comp hε_cont).aestronglyMeasurable.sub
      hfx_int.aestronglyMeasurable).sub h3).const_smul ε⁻¹).norm).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have h_dc := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * L * C)
    hmeas_ev
    (by
      filter_upwards [self_mem_nhdsWithin, hx_bound] with ε hε hbd
      have hε_pos : (0 : ℝ) < ε := hε
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
      have hdiff : ‖f (x_fam ε s, u.rep s) - f (x s, u.rep s) - A s (x_fam ε s - x s)‖ ≤
          2 * L * ‖x_fam ε s - x s‖ := by
        have h1 := hf.lipschitz_state (x_fam ε s) (x s) (u.rep s)
        have h2 := ((A s).le_opNorm (x_fam ε s - x s)).trans
          (mul_le_mul_of_nonneg_right (norm_controlJacobian_le hf hab x₀ u s) (norm_nonneg _))
        linarith [norm_sub_le (f (x_fam ε s, u.rep s) - f (x s, u.rep s)) (A s (x_fam ε s - x s))]
      exact (mul_le_mul_of_nonneg_left
        (hdiff.trans (mul_le_mul_of_nonneg_left (hbd s (Ioc_subset_Icc_self hs))
          (by linarith [hf.nonneg_lip]))) (inv_nonneg.mpr hε_pos.le)).trans_eq
        (by field_simp [hε_pos.ne']))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hbigO : (fun ε : ℝ ↦ x_fam ε s - x s) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
        rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
        filter_upwards [self_mem_nhdsWithin, hx_bound] with ε hε hbd
        rw [Real.norm_of_nonneg (le_of_lt hε)]; exact hbd s (Ioc_subset_Icc_self hs)
      have hx_tend : Tendsto (fun ε ↦ x_fam ε s) (𝓝[>] (0 : ℝ)) (𝓝 (x s)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hx_bound.mono fun ε hbd ↦ hbd s (Ioc_subset_Icc_self hs))
          (by simpa only [id_eq, mul_zero] using
            (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul C)
      have hlo : (fun ε : ℝ ↦ f (x_fam ε s, u.rep s) - f (x s, u.rep s) -
          A s (x_fam ε s - x s)) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
        (((hf.differentiable_state (u.rep s) (x s)).hasFDerivAt).isLittleO.comp_tendsto
          hx_tend).trans_isBigO hbigO
      refine hlo.norm_left.tendsto_div_nhds_zero.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hε)), div_eq_inv_mul])
  simpa only [integral_zero] using h_dc

private lemma tendsto_inner_adjoint_sub_of_family (hf : IsRegularControlField f M L) (hab : a ≤ b)
    {x₀ p_b : E} {u : EkelandControl a b U} {p : ℝ → E} {c C : ℝ}
    (hc : c ∈ Icc a b) (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ t ∈ Icc a b,
      p t = p_b + ∫ s in t..b, (controlJacobian hf hab x₀ u s).adjoint (p s))
    {x_fam : ℝ → ℝ → E}
    (hx_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (x_fam ε) (Icc c b))
    (hx_sol : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ t ∈ Icc c b, x_fam ε t = x_fam ε c + ∫ s in c..t, f (x_fam ε s, u.rep s))
    (hx_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ t ∈ Icc c b, ‖x_fam ε t - controlTraj hf hab x₀ u t‖ ≤ C * ε) :
    Tendsto (fun ε : ℝ ↦
        ε⁻¹ * inner ℝ p_b (x_fam ε b - controlTraj hf hab x₀ u b) -
          ε⁻¹ * inner ℝ (p c) (x_fam ε c - controlTraj hf hab x₀ u c))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set x := controlTraj hf hab x₀ u; set A := controlJacobian hf hab x₀ u
  let r : ℝ → ℝ → E := fun ε s ↦
    ε⁻¹ • (f (x_fam ε s, u.rep s) - f (x s, u.rep s) - A s (x_fam ε s - x s))
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1
  have hpb_eq : p b = p_b := by
    simpa only [intervalIntegral.integral_same, add_zero] using hp_sol b (right_mem_Icc.mpr hab)
  have hA_meas := (aestronglyMeasurable_controlJacobian hf hab x₀ u).mono_measure
    (Measure.restrict_mono hsub le_rfl)
  have hA_norm := (integrableOn_norm_controlJacobian hf hab x₀ u).mono_set hsub
  have hc_car := hf.isCaratheodoryLipschitzOn_control hc.2
    (u.aestronglyMeasurable_rep.mono_measure (Measure.restrict_mono hsub le_rfl))
  have hfx_int : IntegrableOn (fun s ↦ f (x s, u.rep s)) (Icc c b) :=
    ((hf.isCaratheodoryLipschitzOn_control hab u.aestronglyMeasurable_rep).integrableOn_comp
      (continuousOn_controlTraj hf hab x₀ u)).mono_set hsub
  have hlin := ODE.isCaratheodoryLipschitzOn_linear hc.2 hA_meas hA_norm
    (integrableOn_zero (μ := volume))
  obtain ⟨Kp, hKp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  let K : ℝ := max Kp 0
  have hp_bd : ∀ s ∈ Icc c b, ‖p s‖ ≤ K := fun s hs ↦ (hKp s (hsub hs)).trans (le_max_left Kp 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero] using (tendsto_integral_linearization_remainder hf hab hc hc_car
      hfx_int hlin hx_cont hx_bound).const_mul K)
  filter_upwards [self_mem_nhdsWithin, hx_cont, hx_sol] with ε _ hε_cont hε_sol
  let q : ℝ → E := fun t ↦ ε⁻¹ • (x_fam ε t - x t)
  have hfxε_int := hc_car.integrableOn_comp hε_cont
  have hAx_int : IntegrableOn (fun s ↦ A s (x_fam ε s - x s)) (Icc c b) := by
    simpa only [Pi.sub_apply, Pi.zero_apply, add_zero] using
      hlin.integrableOn_comp (hε_cont.sub ((continuousOn_controlTraj hf hab x₀ u).mono hsub))
  have hr_int : IntegrableOn (r ε) (Icc c b) := ((hfxε_int.sub hfx_int).sub hAx_int).smul ε⁻¹
  have hq_sol : ∀ t ∈ Icc c b, q t = q c + ∫ s in c..t, (A s (q s) + r ε s) := fun t ht ↦ by
    have hcongr : ∀ s, A s (q s) + r ε s = ε⁻¹ • (f (x_fam ε s, u.rep s) - f (x s, u.rep s)) :=
      fun s ↦ by dsimp only [q, r]; rw [map_smul, ← smul_add, add_sub_cancel]
    have hx_from : x t = x c + ∫ s in c..t, f (x s, u.rep s) :=
      controlTraj_eq_add_intervalIntegral_from hf hab x₀ u hc ht
    simp_rw [hcongr, intervalIntegral.integral_smul, intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hfxε_int.mono_set (Icc_subset_Icc_right ht.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hfx_int.mono_set (Icc_subset_Icc_right ht.2)))]
    dsimp only [q]; rw [hε_sol t ht, hx_from, ← smul_add]; congr 1; abel
  have hdual := ODE.inner_adjoint_sub_eq_integral (y := q) hc.2 hA_meas hA_norm hr_int
    (integrableOn_zero (μ := volume))
    (continuousOn_const.smul (hε_cont.sub ((continuousOn_controlTraj hf hab x₀ u).mono hsub)))
    (hp_cont.mono hsub) hq_sol
    (fun t ht ↦ by rw [hpb_eq]; simp only [add_zero]; exact hp_sol t (hsub ht))
  simp only [hpb_eq, q, inner_smul_right, inner_zero_left, mul_zero, sub_zero] at hdual
  rw [hdual, intervalIntegral.integral_of_le hc.2]
  have hinner_int : IntegrableOn (fun s ↦ inner ℝ (p s) (r ε s)) (Icc c b) :=
    (hr_int.norm.const_mul K).mono'
      (continuous_inner.comp_aestronglyMeasurable
        (((hp_cont.mono hsub).aestronglyMeasurable measurableSet_Icc).prodMk
          hr_int.aestronglyMeasurable))
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hp_bd s hs) (norm_nonneg _)))
  calc ‖∫ s in Ioc c b, inner ℝ (p s) (r ε s)‖
    _ ≤ ∫ s in Ioc c b, ‖inner ℝ (p s) (r ε s)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioc c b, K * ‖r ε s‖ :=
        setIntegral_mono_on (hinner_int.mono_set Ioc_subset_Icc_self).norm
          ((hr_int.mono_set Ioc_subset_Icc_self).norm.const_mul K) measurableSet_Ioc
          fun s hs ↦ (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hp_bd s (Ioc_subset_Icc_self hs)) (norm_nonneg _))
    _ = K * ∫ s in Ioc c b, ‖r ε s‖ := integral_const_mul K _

/-- **First-order initial-state variation sensitivity and adjoint pairing.**
For any `δx₀ : E` and any backward adjoint `p` along `(x₀, u)`,
`ε⁻¹ · ⟪p_b, x(x₀ + ε δx₀, u)(b) - x(x₀, u)(b)⟫ → ⟪p(a), δx₀⟫` as `ε → 0⁺`. -/
theorem tendsto_inner_initial_variation (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ δx₀ p_b : E) (u : EkelandControl a b U) {p : ℝ → E}
    (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ t ∈ Icc a b,
      p t = p_b + ∫ s in t..b, (controlJacobian hf hab x₀ u s).adjoint (p s)) :
    Tendsto (fun ε : ℝ ↦
        ε⁻¹ * inner ℝ p_b (controlTraj hf hab (x₀ + ε • δx₀) u b - controlTraj hf hab x₀ u b))
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ (p a) δx₀)) := by
  let C : ℝ := ‖δx₀‖ * Real.exp (L * (b - a))
  have hdiff := tendsto_inner_adjoint_sub_of_family hf hab (C := C) (left_mem_Icc.mpr hab)
    hp_cont hp_sol (x_fam := fun ε ↦ controlTraj hf hab (x₀ + ε • δx₀) u)
    (Eventually.of_forall fun ε ↦ continuousOn_controlTraj hf hab (x₀ + ε • δx₀) u)
    (Eventually.of_forall fun ε t ht ↦ by
      rw [controlTraj_initial]; exact controlTraj_eq_add_intervalIntegral hf hab _ u t ht)
    (by
      filter_upwards [self_mem_nhdsWithin] with ε hε t ht
      have hbd := norm_controlTraj_sub_le hf hab (x₀ + ε • δx₀) x₀ u u t ht
      rw [add_sub_cancel_left, dist_self, mul_zero, add_zero, norm_smul,
        Real.norm_of_nonneg (le_of_lt hε)] at hbd
      exact hbd.trans_eq (by dsimp only [C]; ring))
  have hconst : Tendsto (fun ε : ℝ ↦
      ε⁻¹ * inner ℝ (p a) (controlTraj hf hab (x₀ + ε • δx₀) u a - controlTraj hf hab x₀ u a))
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ (p a) δx₀)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [controlTraj_initial, controlTraj_initial, add_sub_cancel_left, inner_smul_right,
      inv_mul_cancel_left₀ (ne_of_gt hε)]
  simpa only [zero_add, sub_add_cancel] using hdiff.add hconst

omit [CompleteSpace E] in
private lemma tendsto_inv_smul_integral_Ioc_of_hasDerivAt {g : ℝ → E} {τ : ℝ}
    (hg : IntervalIntegrable g volume a b) (hτ : τ ∈ Ioo a b)
    (hderiv : HasDerivAt (fun t ↦ ∫ s in a..t, g s) (g τ) τ) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ • ∫ s in (τ - ε)..τ, g s) (𝓝[>] (0 : ℝ)) (𝓝 (g τ)) := by
  have hneg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [id_eq, neg_zero] using
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).neg)
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact neg_ne_zero.mpr (ne_of_gt hε))
  refine (hderiv.tendsto_slope_zero.comp hneg).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hτ.1)] with ε hε
  have hτ_ε : τ - ε ∈ Icc a b := ⟨by linarith [hε.2], by linarith [hε.1, hτ.2]⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le (hτ.1.le.trans hτ.2.le) ▸ hτ_ε)))
    (hg.mono_set (uIcc_subset_uIcc (uIcc_of_le (hτ.1.le.trans hτ.2.le) ▸ hτ_ε)
      (uIcc_of_le (hτ.1.le.trans hτ.2.le) ▸ Ioo_subset_Icc_self hτ)))
  change (-ε)⁻¹ • ((∫ s in a..(τ + -ε), g s) - ∫ s in a..τ, g s) = _
  rw [← sub_eq_add_neg, ← hsplit, sub_add_cancel_left, inv_neg, neg_smul, smul_neg, neg_neg]

private lemma intervalIntegral_needle_eq_of_disjoint (hf : IsRegularControlField f M L)
    (hab : a ≤ b) (x₀ : E) (u : EkelandControl a b U) {τ ε c d : ℝ} (v : U)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d)
    (hdisj : ∀ s ∈ Ioc c d, s ∉ Ioc (τ - ε) τ) :
    (∫ s in c..d, f (controlTraj hf hab x₀ (u.needle τ ε v) s, (u.needle τ ε v).rep s)) =
      ∫ s in c..d, f (controlTraj hf hab x₀ (u.needle τ ε v) s, u.rep s) := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (u.rep_needle_ae τ ε v)] with s hs hst
  rw [uIoc_of_le hcd] at hst
  rw [hs ⟨hc.1.trans hst.1.le, hst.2.trans hd.2⟩]; simp only [hdisj s hst, ↓reduceIte]

private lemma controlTraj_needle_eq_left (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ : E) (u : EkelandControl a b U) {τ ε : ℝ} (v : U) (hτ : τ ∈ Icc a b)
    (hτε_a : a ≤ τ - ε) (hτε_τ : τ - ε ≤ τ) :
    controlTraj hf hab x₀ (u.needle τ ε v) (τ - ε) = controlTraj hf hab x₀ u (τ - ε) := by
  have hsub : Icc a (τ - ε) ⊆ Icc a b := Icc_subset_Icc_right (hτε_τ.trans hτ.2)
  have hc_l := hf.isCaratheodoryLipschitzOn_control hτε_a
    (u.aestronglyMeasurable_rep.mono_measure (Measure.restrict_mono hsub le_rfl))
  exact (hc_l.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((continuousOn_controlTraj hf hab x₀ (u.needle τ ε v)).mono hsub)
    (fun t ht ↦ by
      rw [controlTraj_eq_add_intervalIntegral hf hab x₀ (u.needle τ ε v) t (hsub ht),
        intervalIntegral_needle_eq_of_disjoint hf hab x₀ u v (left_mem_Icc.mpr hab) (hsub ht)
          ht.1 (fun _ hs hmem ↦ not_lt.mpr (hs.2.trans ht.2) hmem.1)])
    (right_mem_Icc.mpr hτε_a)).trans
    (hc_l.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((continuousOn_controlTraj hf hab x₀ u).mono hsub)
      (fun t ht ↦ controlTraj_eq_add_intervalIntegral hf hab x₀ u t (hsub ht))
      (right_mem_Icc.mpr hτε_a)).symm

/-- **Needle-variation sensitivity and adjoint pairing at a Lebesgue point.**
At any `τ ∈ (a, b)` where `t ↦ ∫ s in a..t, f (x(s), u(s))` has derivative `f (x(τ), u(τ))`,
for every `v : U` and every backward adjoint `p` along `(x₀, u)`,
`ε⁻¹ · ⟪p_b, x(x₀, u.needle τ ε v)(b) - x(x₀, u)(b)⟫ → ⟪p(τ), f(x(τ), v) - f(x(τ), u(τ))⟫`
as `ε → 0⁺`. -/
theorem tendsto_inner_needle_variation_of_lebesguePoint (hf : IsRegularControlField f M L)
    (hab : a ≤ b) (x₀ p_b : E) (u : EkelandControl a b U) {p : ℝ → E}
    (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ t ∈ Icc a b,
      p t = p_b + ∫ s in t..b, (controlJacobian hf hab x₀ u s).adjoint (p s))
    {τ : ℝ} (hτ : τ ∈ Ioo a b)
    (hτ_leb : HasDerivAt (fun t ↦ ∫ s in a..t, f (controlTraj hf hab x₀ u s, u.rep s))
      (f (controlTraj hf hab x₀ u τ, u.rep τ)) τ) (v : U) :
    Tendsto (fun ε : ℝ ↦
        ε⁻¹ * inner ℝ p_b (controlTraj hf hab x₀ (u.needle τ ε v) b - controlTraj hf hab x₀ u b))
      (𝓝[>] (0 : ℝ))
      (𝓝 (inner ℝ (p τ)
        (f (controlTraj hf hab x₀ u τ, v) - f (controlTraj hf hab x₀ u τ, u.rep τ)))) := by
  let x := controlTraj hf hab x₀ u
  let x_ε : ℝ → ℝ → E := fun ε ↦ controlTraj hf hab x₀ (u.needle τ ε v)
  let C : ℝ := 2 * M * Real.exp (L * (b - a))
  have hτ_Icc : τ ∈ Icc a b := Ioo_subset_Icc_self hτ
  have hbound_all : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc a b, ‖x_ε ε t - x t‖ ≤ C * ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε t ht
    have hbd := norm_controlTraj_sub_le hf hab x₀ x₀ (u.needle τ ε v) u t ht
    rw [sub_self, norm_zero, zero_add] at hbd
    have hd : dist (u.needle τ ε v) u ≤ ε :=
      (u.dist_needle_le τ ε v).trans_eq (max_eq_left (le_of_lt hε))
    exact hbd.trans (by
      calc 2 * M * dist (u.needle τ ε v) u * Real.exp (L * (b - a))
        _ ≤ 2 * M * ε * Real.exp (L * (b - a)) := by gcongr; linarith [hf.nonneg_bound]
        _ = C * ε := by dsimp only [C]; ring)
  have hdiff := tendsto_inner_adjoint_sub_of_family hf hab hτ_Icc hp_cont hp_sol (x_fam := x_ε)
    (Eventually.of_forall fun ε ↦
      (continuousOn_controlTraj hf hab x₀ (u.needle τ ε v)).mono (Icc_subset_Icc_left hτ_Icc.1))
    (by
      filter_upwards [self_mem_nhdsWithin] with ε _ t ht
      dsimp only [x_ε]
      rw [controlTraj_eq_add_intervalIntegral_from hf hab x₀ (u.needle τ ε v) hτ_Icc ht,
        intervalIntegral_needle_eq_of_disjoint hf hab x₀ u v hτ_Icc ⟨hτ.1.le.trans ht.1, ht.2⟩
          ht.1 (fun _ hs hmem ↦ not_lt.mpr hmem.2 hs.1)])
    (hbound_all.mono fun ε hbd t ht ↦ hbd t ⟨hτ_Icc.1.trans ht.1, ht.2⟩)
  have hfv_cont : ContinuousOn (fun s ↦ f (x s, v)) (Icc a b) :=
    hf.continuous.comp_continuousOn
      ((continuousOn_controlTraj hf hab x₀ u).prodMk continuousOn_const)
  have hfv_int : IntervalIntegrable (fun s ↦ f (x s, v)) volume a b :=
    hfv_cont.intervalIntegrable_of_Icc hab
  have hfv_deriv : HasDerivAt (fun t ↦ ∫ s in a..t, f (x s, v)) (f (x τ, v)) τ :=
    intervalIntegral.integral_hasDerivAt_right
      (hfv_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ hτ_Icc)))
      ((hfv_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
      (hfv_cont.continuousAt (Icc_mem_nhds hτ.1 hτ.2))
  have hfu_int : IntervalIntegrable (fun s ↦ f (x s, u.rep s)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((hf.isCaratheodoryLipschitzOn_control hab u.aestronglyMeasurable_rep).integrableOn_comp
        (continuousOn_controlTraj hf hab x₀ u))
  have hterm1 : Tendsto (fun ε : ℝ ↦ ε⁻¹ • ∫ s in (τ - ε)..τ, (f (x_ε ε s, v) - f (x s, v)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [id_eq, mul_zero] using
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul (L * C))
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hτ.1), hbound_all] with ε hε hbd
    have hε_pos : (0 : ℝ) < ε := hε.1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
    have hle_int : ‖∫ s in (τ - ε)..τ, (f (x_ε ε s, v) - f (x s, v))‖ ≤ L * C * ε * ε := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L * (C * ε))
        fun s hs ↦ ?_).trans_eq (by rw [sub_sub_cancel, abs_of_pos hε_pos]; ring)
      rw [uIoc_of_le (by linarith : τ - ε ≤ τ)] at hs
      exact (hf.lipschitz_state _ _ v).trans (mul_le_mul_of_nonneg_left
        (hbd s ⟨by linarith [hε.2, hs.1], hs.2.trans hτ.2.le⟩) hf.nonneg_lip)
    exact (mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hε_pos.le)).trans_eq
      (by field_simp [hε_pos.ne'])
  have hqτ_tend : Tendsto (fun ε : ℝ ↦ ε⁻¹ • (x_ε ε τ - x τ))
      (𝓝[>] (0 : ℝ)) (𝓝 (f (x τ, v) - f (x τ, u.rep τ))) := by
    have hcomb :=
      (hterm1.add (tendsto_inv_smul_integral_Ioc_of_hasDerivAt hfv_int hτ hfv_deriv)).sub
        (tendsto_inv_smul_integral_Ioc_of_hasDerivAt hfu_int hτ hτ_leb)
    rw [zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hτ.1)] with ε hε
    have hτε_a : a ≤ τ - ε := by linarith [hε.2]
    have hτε_τ : τ - ε ≤ τ := by linarith [hε.1]
    have hτε_Icc : τ - ε ∈ Icc a b := ⟨hτε_a, hτε_τ.trans hτ.2.le⟩
    have hxε_step : x_ε ε τ = x_ε ε (τ - ε) + ∫ s in (τ - ε)..τ, f (x_ε ε s, v) := by
      dsimp only [x_ε]
      rw [controlTraj_eq_add_intervalIntegral_from hf hab x₀ (u.needle τ ε v) hτε_Icc
        ⟨hτε_τ, hτ_Icc.2⟩]
      congr 1; refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (u.rep_needle_ae τ ε v)]
        with s hs hst
      rw [uIoc_of_le hτε_τ] at hst
      rw [hs ⟨hτε_a.trans hst.1.le, hst.2.trans hτ_Icc.2⟩]; simp only [hst, ↓reduceIte]
    have hfxε_v_int : IntervalIntegrable (fun s ↦ f (x_ε ε s, v)) volume (τ - ε) τ :=
      (hf.continuous.comp_continuousOn
        (((continuousOn_controlTraj hf hab x₀ (u.needle τ ε v)).mono
          (Icc_subset_Icc hτε_a hτ_Icc.2)).prodMk continuousOn_const)).intervalIntegrable_of_Icc
        hτε_τ
    have hx_step : x τ = x (τ - ε) + ∫ s in (τ - ε)..τ, f (x s, u.rep s) :=
      controlTraj_eq_add_intervalIntegral_from hf hab x₀ u hτε_Icc ⟨hτε_τ, hτ_Icc.2⟩
    have hx_eq_left : x_ε ε (τ - ε) = x (τ - ε) :=
      controlTraj_needle_eq_left hf hab x₀ u v hτ_Icc hτε_a hτε_τ
    rw [hxε_step, hx_step, hx_eq_left, add_sub_add_left_eq_sub, ← smul_add, ← smul_sub,
      intervalIntegral.integral_sub hfxε_v_int
        (hfv_int.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ hτε_Icc) (uIcc_of_le hab ▸ hτ_Icc))),
      sub_add_cancel]
  have hinner_τ : Tendsto (fun ε : ℝ ↦ ε⁻¹ * inner ℝ (p τ) (x_ε ε τ - x τ)) (𝓝[>] (0 : ℝ))
      (𝓝 (inner ℝ (p τ) (f (x τ, v) - f (x τ, u.rep τ)))) := by
    simpa only [Function.comp_def, innerSL_apply_apply, inner_smul_right] using
      ((innerSL ℝ (p τ)).continuous.tendsto _).comp hqτ_tend
  simpa only [x, x_ε, zero_add, sub_add_cancel] using hdiff.add hinner_τ

/-- **Universal a.e. needle-variation sensitivity and adjoint pairing.**
There is a single full-measure set of times `τ ∈ (a, b)` at which the first-order needle-variation
adjoint pairing holds simultaneously for **all** control values `v : U`. -/
theorem ae_forall_tendsto_inner_needle_variation (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ p_b : E) (u : EkelandControl a b U) {p : ℝ → E}
    (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ t ∈ Icc a b,
      p t = p_b + ∫ s in t..b, (controlJacobian hf hab x₀ u s).adjoint (p s)) :
    ∀ᵐ τ ∂volume.restrict (Ioo a b), ∀ v : U,
      Tendsto (fun ε : ℝ ↦
          ε⁻¹ * inner ℝ p_b (controlTraj hf hab x₀ (u.needle τ ε v) b - controlTraj hf hab x₀ u b))
        (𝓝[>] (0 : ℝ))
        (𝓝 (inner ℝ (p τ)
          (f (controlTraj hf hab x₀ u τ, v) - f (controlTraj hf hab x₀ u τ, u.rep τ)))) := by
  have hfu_int : IntervalIntegrable (fun s ↦ f (controlTraj hf hab x₀ u s, u.rep s)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((hf.isCaratheodoryLipschitzOn_control hab u.aestronglyMeasurable_rep).integrableOn_comp
        (continuousOn_controlTraj hf hab x₀ u))
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hfu_int.ae_hasDerivAt_integral] with τ hτ_deriv hτ v
  exact tendsto_inner_needle_variation_of_lebesguePoint hf hab x₀ p_b u hp_cont hp_sol hτ
    (hτ_deriv (uIcc_of_le hab ▸ Ioo_subset_Icc_self hτ) a left_mem_uIcc) v

/-- **Almost-everywhere needle-variation sensitivity and adjoint pairing** for a fixed `v : U`. -/
theorem ae_tendsto_inner_needle_variation (hf : IsRegularControlField f M L) (hab : a ≤ b)
    (x₀ p_b : E) (u : EkelandControl a b U) {p : ℝ → E}
    (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ t ∈ Icc a b,
      p t = p_b + ∫ s in t..b, (controlJacobian hf hab x₀ u s).adjoint (p s)) (v : U) :
    ∀ᵐ τ ∂volume.restrict (Ioo a b),
      Tendsto (fun ε : ℝ ↦
          ε⁻¹ * inner ℝ p_b (controlTraj hf hab x₀ (u.needle τ ε v) b - controlTraj hf hab x₀ u b))
        (𝓝[>] (0 : ℝ))
        (𝓝 (inner ℝ (p τ)
          (f (controlTraj hf hab x₀ u τ, v) - f (controlTraj hf hab x₀ u τ, u.rep τ)))) :=
  (ae_forall_tendsto_inner_needle_variation hf hab x₀ p_b u hp_cont hp_sol).mono fun _ h ↦ h v

end Sensitivity

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- **Positive nonlinear witness:** `f(x, u) = sin(x) + u` on `ℝ × [0, 1]` is a regular controlled
vector field with uniform bound `M = 2` and state-Jacobian bound `L = 1`. -/
theorem isRegularControlField_sin_add_control :
    IsRegularControlField (fun p : ℝ × Icc (0 : ℝ) 1 ↦ Real.sin p.1 + (p.2 : ℝ)) 2 1 := by
  have hfderiv : ∀ (x : ℝ) (u : Icc (0 : ℝ) 1),
      fderiv ℝ (fun y : ℝ ↦ Real.sin y + (u : ℝ)) x =
        Real.cos x • ContinuousLinearMap.id ℝ ℝ := fun x u ↦ by
    have hd := (Real.hasDerivAt_sin x).add_const (u : ℝ); ext1; simp [hd.hasFDerivAt.fderiv]
  refine ⟨by norm_num, by norm_num,
    (Real.continuous_sin.comp continuous_fst).add (continuous_subtypeVal.comp continuous_snd),
    fun _ ↦ by dsimp only; exact Real.contDiff_sin.add contDiff_const, ?_, ?_, ?_⟩
  · have heq : (fun p : ℝ × Icc (0 : ℝ) 1 ↦ fderiv ℝ (fun y : ℝ ↦ Real.sin y + (p.2 : ℝ)) p.1) =
        fun p ↦ Real.cos p.1 • ContinuousLinearMap.id ℝ ℝ := by ext p : 1; exact hfderiv p.1 p.2
    rw [heq]; exact (Real.continuous_cos.comp continuous_fst).smul continuous_const
  · intro x u; rw [Real.norm_eq_abs]
    calc |Real.sin x + (u : ℝ)|
      _ ≤ |Real.sin x| + |(u : ℝ)| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one x)
          (by rw [abs_of_nonneg u.property.1]; exact u.property.2)
      _ = 2 := by norm_num
  · intro x u
    rw [hfderiv x u, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]
    exact Real.abs_cos_le_one x

/-- **Negative unbounded witness:** `f(x, u) = x` on `ℝ × [0, 1]` is not a regular controlled
vector field for any bounds `M, L : ℝ`. -/
theorem not_isRegularControlField_state_id (M L : ℝ) :
    ¬ IsRegularControlField (fun p : ℝ × Icc (0 : ℝ) 1 ↦ p.1) M L := by
  intro hf
  have hle := hf.norm_le (M + 1) ⟨0, by norm_num, by norm_num⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hf.nonneg_bound])] at hle; linarith

end Witnesses

end Dynamics
