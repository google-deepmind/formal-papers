module

public import PaperLib.Analysis.Viscosity.Semijet
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Continuous-Time Infinite-Horizon Optimal Control and HJB Equations

Continuous-time infinite-horizon discounted optimal control over real normed spaces `E` (and
real Hilbert spaces for the HJB equations and feedback verification) and arbitrary control
spaces `U`:

1. **Admissible trajectories, discounted cost, splitting, and DPP** (`Dynamics.IsAdmissibleCtsCtrl`,
   `Dynamics.ctsCost`, `Dynamics.IsFiniteAdmissibleCtsCtrl`, `Dynamics.ctsValueFun`,
   `Dynamics.ctsCost_split`, `Dynamics.ctsValueFun_le_split`, `Dynamics.ctsValueFun_dpp`).
2. **Classical $C^1$ HJB equation** (`Dynamics.hjb_sub_of_hasGradientAt_ctsValueFun`,
   `Dynamics.hjb_sub_sup_of_hasGradientAt_ctsValueFun`,
   `Dynamics.hjb_sup_of_hasGradientAt_ctsValueFun`, `Dynamics.hjb_of_hasGradientAt_ctsValueFun`).
3. **Viscosity HJB solution** (`Dynamics.isViscosityHJSubsol_ctsValueFun`,
   `Dynamics.isViscosityHJSupersol_ctsValueFun`) via `TauCeti.PDE.TouchesFromAboveOn` and
   `TauCeti.PDE.TouchesFromBelowOn`.
4. **Feedback verification** (`Dynamics.isMin_ctsCost_of_hjb_feedback`) via
   `AbsolutelyContinuousOnInterval`.
5. **Witness** (`Dynamics.quadratic1D_hjb_and_verification_witness`).

## Main declarations

- `Dynamics.IsAdmissibleCtsCtrl`, `Dynamics.isAdmissibleCtsCtrl_def`,
  `Dynamics.isAdmissibleCtsCtrl_iff`, `Dynamics.IsAdmissibleCtsCtrl.shift`,
  `Dynamics.IsAdmissibleCtsCtrl.piecewise`, `Dynamics.ctsCost`, `Dynamics.ctsCost_def`,
  `Dynamics.ctsCost_apply`, `Dynamics.IsFiniteAdmissibleCtsCtrl`,
  `Dynamics.isFiniteAdmissibleCtsCtrl_def`, `Dynamics.isFiniteAdmissibleCtsCtrl_iff`,
  `Dynamics.IsFiniteAdmissibleCtsCtrl.shift`, `Dynamics.IsFiniteAdmissibleCtsCtrl.piecewise`,
  `Dynamics.ctsValueFun`, `Dynamics.ctsValueFun_def`, `Dynamics.ctsValueFun_apply`,
  `Dynamics.ctsValueFun_le`, `Dynamics.le_ctsValueFun`, `Dynamics.ctsCost_split`,
  `Dynamics.ctsValueFun_le_split`, `Dynamics.ctsValueFun_dpp`.
- `Dynamics.hjb_sub_of_hasGradientAt_ctsValueFun`,
  `Dynamics.hjb_sub_sup_of_hasGradientAt_ctsValueFun`,
  `Dynamics.hjb_sup_of_hasGradientAt_ctsValueFun`, `Dynamics.hjb_of_hasGradientAt_ctsValueFun`.
- `Dynamics.isViscosityHJSubsol_ctsValueFun`, `Dynamics.isViscosityHJSupersol_ctsValueFun`.
- `Dynamics.isMin_ctsCost_of_hjb_feedback`.
- `Dynamics.quadratic1D_hjb_and_verification_witness`.

## References

* Viktoriya Nikitina, Sergejs Rogovs, Matthias Gerdts, *Piecewise linear value function
  approximations in nonlinear dynamic scheduling problems with VTOLs*, arXiv:2303.03351 (2023)
  (source licensed under CC BY 4.0).
-/

namespace Dynamics

open Filter MeasureTheory Set Topology

/-! ### Private measure-theoretic and calculus helpers -/

section Helpers

private lemma mp_add_Ici (τ : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ s + τ) (volume.restrict (Ici 0)) (volume.restrict (Ici τ)) :=
  (show (fun s : ℝ ↦ s + τ) ⁻¹' Ici τ = Ici 0 by ext s; simp) ▸
    (measurePreserving_add_right volume τ).restrict_preimage (s := Ici τ) measurableSet_Ici

private lemma mp_add_Ioi (τ : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ s + τ) (volume.restrict (Ioi 0)) (volume.restrict (Ioi τ)) :=
  (show (fun s : ℝ ↦ s + τ) ⁻¹' Ioi τ = Ioi 0 by ext s; simp) ▸
    (measurePreserving_add_right volume τ).restrict_preimage (s := Ioi τ) measurableSet_Ioi

private lemma mp_sub_Ici (τ : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ s - τ) (volume.restrict (Ici τ)) (volume.restrict (Ici 0)) :=
  (show (fun s : ℝ ↦ s - τ) ⁻¹' Ici 0 = Ici τ by ext s; simp) ▸
    (measurePreserving_sub_right volume τ).restrict_preimage (s := Ici 0) measurableSet_Ici

private lemma mp_sub_Ioi (τ : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ s - τ) (volume.restrict (Ioi τ)) (volume.restrict (Ioi 0)) :=
  (show (fun s : ℝ ↦ s - τ) ⁻¹' Ioi 0 = Ioi τ by ext s; simp) ▸
    (measurePreserving_sub_right volume τ).restrict_preimage (s := Ioi 0) measurableSet_Ioi

private lemma ioi_ae_eq_ioo_union_ioi {τ : ℝ} (hτ : 0 ≤ τ) :
    (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Ioo (0 : ℝ) τ ∪ Ioi τ : Set ℝ) := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (t := {τ}) (fun t ⟨ht0, hn⟩ ↦ ?_) Real.volume_singleton,
    measure_mono_null (t := ∅) (fun t ⟨ht, hn⟩ ↦ ?_) measure_empty⟩
  · simp only [mem_union, mem_Ioo, mem_Ioi, not_or, not_and, not_lt] at hn
    exact mem_singleton_iff.2 (le_antisymm hn.2 (hn.1 ht0))
  · exact ht.elim (fun h ↦ hn h.1) (fun h ↦ hn (lt_of_le_of_lt hτ h))

private lemma ici_ae_eq_ico_union_ici {τ : ℝ} (hτ : 0 ≤ τ) :
    (Ici (0 : ℝ) : Set ℝ) =ᵐ[volume] (Ico (0 : ℝ) τ ∪ Ici τ : Set ℝ) := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (t := ∅) (fun t ⟨ht0, hn⟩ ↦ ?_) measure_empty,
    measure_mono_null (t := ∅) (fun t ⟨ht, hn⟩ ↦ ?_) measure_empty⟩
  · simp only [mem_union, mem_Ico, mem_Ici, not_or, not_and, not_lt, not_le] at hn
    exact absurd (hn.1 ht0) hn.2.not_ge
  · exact ht.elim (fun h ↦ hn h.1) (fun h ↦ hn (hτ.trans h))

private lemma hasDerivWithinAt_Ici_zero_of_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {x : ℝ → E} {x₀ v : E} {g : ℝ → E} (hx0 : x 0 = x₀)
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable g volume 0 t ∧ x t = x₀ + ∫ s in (0 : ℝ)..t, g s)
    (hg : Tendsto g (𝓝[>] 0) (𝓝 v)) : HasDerivWithinAt x v (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε; obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.1 hg (ε / 2) (half_pos hε)
  refine ⟨δ, hδ0, fun t ht htdist ↦ ?_⟩
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht.2)
  have htlt : t < δ := by simpa [Real.dist_eq, abs_of_pos htpos] using htdist
  rw [slope_def_module, hx0, (hint t htpos.le).2, add_sub_cancel_left, sub_zero]
  have hsub : t⁻¹ • (∫ s in (0 : ℝ)..t, g s) - v = t⁻¹ • ∫ s in (0 : ℝ)..t, (g s - v) := by
    rw [intervalIntegral.integral_sub (hint t htpos.le).1 intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ htpos.ne',
      one_smul]
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos)]
  have hbound : ‖∫ s in (0 : ℝ)..t, (g s - v)‖ ≤ (ε / 2) * t := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (b := t) (C := ε / 2) ?_).trans_eq
      (by rw [sub_zero, abs_of_pos htpos, mul_comm])
    intro s hs; rw [uIoc_of_le htpos.le] at hs; rw [← dist_eq_norm]
    exact (hδ hs.1 (by simpa [Real.dist_eq, abs_of_pos hs.1] using hs.2.trans_lt htlt)).le
  calc t⁻¹ * ‖∫ s in (0 : ℝ)..t, (g s - v)‖ ≤ t⁻¹ * ((ε / 2) * t) :=
        mul_le_mul_of_nonneg_left hbound (inv_pos.mpr htpos).le
    _ = ε / 2 := by field_simp [htpos.ne']
    _ < ε := half_lt_self hε

private lemma tendsto_inv_mul_integral_Ioo_zero {g : ℝ → ℝ} {c : ℝ}
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable g volume 0 t) (hg : Tendsto g (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in Ioo (0 : ℝ) t, g s) (𝓝[>] 0) (𝓝 c) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε; obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.1 hg (ε / 2) (half_pos hε)
  refine ⟨δ, hδ0, fun t ht htdist ↦ ?_⟩
  have htpos : 0 < t := ht
  have htlt : t < δ := by simpa [Real.dist_eq, abs_of_pos htpos] using htdist
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htpos.le]
  have hsub : t⁻¹ * (∫ s in (0 : ℝ)..t, g s) - c = t⁻¹ * ∫ s in (0 : ℝ)..t, (g s - c) := by
    rw [intervalIntegral.integral_sub (hint t htpos.le) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [htpos.ne']
  rw [Real.dist_eq, hsub, abs_mul, abs_of_pos (inv_pos.mpr htpos)]
  have hbound : |∫ s in (0 : ℝ)..t, (g s - c)| ≤ (ε / 2) * t := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (b := t) (C := ε / 2) ?_).trans_eq
      (by rw [sub_zero, abs_of_pos htpos, mul_comm])
    intro s hs; rw [uIoc_of_le htpos.le] at hs; rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (hδ hs.1 (by simpa [Real.dist_eq, abs_of_pos hs.1] using hs.2.trans_lt htlt)).le
  calc t⁻¹ * |∫ s in (0 : ℝ)..t, (g s - c)| ≤ t⁻¹ * ((ε / 2) * t) :=
        mul_le_mul_of_nonneg_left hbound (inv_pos.mpr htpos).le
    _ = ε / 2 := by field_simp [htpos.ne']
    _ < ε := half_lt_self hε

end Helpers

end Dynamics

@[expose] public section

namespace Dynamics

open Filter MeasureTheory Set Topology
open scoped Gradient InnerProductSpace

/-! ### Admissible trajectories, discounted cost, time splitting, and DPP -/

section AdmissibleAndDPP

variable {E U : Type*}

section AdmissibleDefs

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An open-loop pair `(x, u)` is **admissible** from `x₀ : E` for dynamics `F` and constraint
`ctrlSet` if `x 0 = x₀`, `x` is continuous on `[0, ∞)`, `u t ∈ ctrlSet (x t)` a.e. on `[0, ∞)`,
and `x t = x₀ + ∫_0^t F (x s) (u s) ds` with interval-integrable integrand on `0..t` for `t ≥ 0`.
-/
def IsAdmissibleCtsCtrl (F : E → U → E) (ctrlSet : E → Set U) (x₀ : E) (x : ℝ → E)
    (u : ℝ → U) : Prop :=
  x 0 = x₀ ∧ ContinuousOn x (Ici 0) ∧
    (∀ᵐ t ∂volume.restrict (Ici 0), u t ∈ ctrlSet (x t)) ∧
    ∀ t : ℝ, 0 ≤ t →
      IntervalIntegrable (fun s ↦ F (x s) (u s)) volume 0 t ∧
        x t = x₀ + ∫ s in (0 : ℝ)..t, F (x s) (u s)

/-- Definitional unfolding of `Dynamics.IsAdmissibleCtsCtrl`. -/
theorem isAdmissibleCtsCtrl_def (F : E → U → E) (ctrlSet : E → Set U) (x₀ : E) (x : ℝ → E)
    (u : ℝ → U) : IsAdmissibleCtsCtrl F ctrlSet x₀ x u =
      (x 0 = x₀ ∧ ContinuousOn x (Ici 0) ∧
        (∀ᵐ t ∂volume.restrict (Ici 0), u t ∈ ctrlSet (x t)) ∧
        ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun s ↦ F (x s) (u s)) volume 0 t ∧
          x t = x₀ + ∫ s in (0 : ℝ)..t, F (x s) (u s)) := rfl

/-- Unfolding equivalence for `Dynamics.IsAdmissibleCtsCtrl`. -/
lemma isAdmissibleCtsCtrl_iff {F : E → U → E} {ctrlSet : E → Set U} {x₀ : E} {x : ℝ → E}
    {u : ℝ → U} : IsAdmissibleCtsCtrl F ctrlSet x₀ x u ↔
      x 0 = x₀ ∧ ContinuousOn x (Ici 0) ∧
        (∀ᵐ t ∂volume.restrict (Ici 0), u t ∈ ctrlSet (x t)) ∧
        ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun s ↦ F (x s) (u s)) volume 0 t ∧
          x t = x₀ + ∫ s in (0 : ℝ)..t, F (x s) (u s) := Iff.rfl

/-- Time-shift invariance for `Dynamics.IsAdmissibleCtsCtrl` at `τ ≥ 0`. -/
theorem IsAdmissibleCtsCtrl.shift {F : E → U → E} {ctrlSet : E → Set U} {x₀ : E}
    {x : ℝ → E} {u : ℝ → U} (h : IsAdmissibleCtsCtrl F ctrlSet x₀ x u) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsAdmissibleCtsCtrl F ctrlSet (x τ) (fun t ↦ x (t + τ)) (fun t ↦ u (t + τ)) := by
  refine ⟨by dsimp only; rw [zero_add], h.2.1.comp (continuous_id.add continuous_const).continuousOn
    (fun t ht ↦ add_nonneg ht hτ), ?_, fun t ht ↦ ?_⟩
  · exact (mp_add_Ici τ).quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hτ) h.2.2.1)
  · have hi_sub : IntervalIntegrable (fun s ↦ F (x s) (u s)) volume (0 + τ) (t + τ) :=
      (h.2.2.2 (t + τ) (add_nonneg ht hτ)).1.mono_set (by
        rw [uIcc_of_le (add_nonneg ht hτ), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc (by linarith) le_rfl)
    refine ⟨by simpa only [add_sub_cancel_right] using hi_sub.comp_add_right τ, ?_⟩
    dsimp only
    rw [intervalIntegral.integral_comp_add_right (fun s ↦ F (x s) (u s)) τ, zero_add]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (h.2.2.2 τ hτ).1
      (by simpa only [zero_add] using hi_sub)
    rw [(h.2.2.2 (t + τ) (add_nonneg ht hτ)).2, (h.2.2.2 τ hτ).2, ← hadj, add_assoc]

/-- Piecewise concatenation of two admissible trajectory-control pairs at `τ ≥ 0`. -/
theorem IsAdmissibleCtsCtrl.piecewise {F : E → U → E} {ctrlSet : E → Set U} {x₀ : E}
    {x₁ x₂ : ℝ → E} {u₁ u₂ : ℝ → U} (h₁ : IsAdmissibleCtsCtrl F ctrlSet x₀ x₁ u₁)
    {τ : ℝ} (hτ : 0 ≤ τ) (h₂ : IsAdmissibleCtsCtrl F ctrlSet (x₁ τ) x₂ u₂) :
    IsAdmissibleCtsCtrl F ctrlSet x₀ (fun t ↦ if t < τ then x₁ t else x₂ (t - τ))
      (fun t ↦ if t < τ then u₁ t else u₂ (t - τ)) := by
  let x := fun t ↦ if t < τ then x₁ t else x₂ (t - τ)
  let u := fun t ↦ if t < τ then u₁ t else u₂ (t - τ)
  have hx_le : ∀ t ∈ Icc 0 τ, x t = x₁ t := fun t ht ↦
    ht.2.eq_or_lt.elim (fun h ↦ by simp [x, h, h₂.1]) (fun h ↦ by simp [x, h])
  have hx_ge : ∀ t ∈ Ici τ, x t = x₂ (t - τ) := fun t ht ↦ ite_eq_right (not_lt.2 ht)
  refine ⟨by change x 0 = x₀; rw [hx_le 0 ⟨le_rfl, hτ⟩, h₁.1], ?_, ?_, fun t ht ↦ ?_⟩
  · exact ((h₁.2.1.mono Icc_subset_Ici_self).congr hx_le).union_of_isClosed
      ((h₂.2.1.comp (continuous_id.sub continuous_const).continuousOn
        (fun t ht ↦ sub_nonneg.mpr ht)).congr hx_ge) isClosed_Icc isClosed_Ici |>.mono
      fun t ht ↦ (le_total t τ).elim (fun h ↦ Or.inl ⟨ht, h⟩) Or.inr
  · have hμ : volume.restrict (Ici (0 : ℝ)) =
        volume.restrict (Ico (0 : ℝ) τ) + volume.restrict (Ici τ) := by
      rw [Measure.restrict_congr_set (ici_ae_eq_ico_union_ici hτ)]
      exact Measure.restrict_union
        (disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h2 h1.2) measurableSet_Ici
    rw [hμ, ae_add_measure_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset Ico_subset_Ici_self h₁.2.2.1,
        ae_restrict_mem measurableSet_Ico] with t ht hm
      simpa only [x, u, ite_eq_left hm.2] using ht
    · filter_upwards [(mp_sub_Ici τ).quasiMeasurePreserving.ae h₂.2.2.1,
        ae_restrict_mem measurableSet_Ici] with t ht hm
      simpa only [x, u, ite_eq_right (not_lt.2 hm)] using ht
  · rcases le_total t τ with htτ | hτt
    · have hae : (fun s ↦ F (x s) (u s)) =ᵐ[volume.restrict (uIoc 0 t)]
          (fun s ↦ F (x₁ s) (u₁ s)) := by
        rw [uIoc_of_le ht]
        filter_upwards [ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ s ∂volume, s ≠ τ),
          ae_restrict_mem measurableSet_Ioc] with s hne hm
        simp only [x, u, ite_eq_left (lt_of_le_of_ne (hm.2.trans htτ) hne)]
      refine ⟨(h₁.2.2.2 t ht).1.congr_ae hae.symm, ?_⟩
      change x t = x₀ + _
      rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 hae),
        ← (h₁.2.2.2 t ht).2, hx_le t ⟨ht, htτ⟩]
    · have hae1 : (fun s ↦ F (x s) (u s)) =ᵐ[volume.restrict (uIoc 0 τ)]
          (fun s ↦ F (x₁ s) (u₁ s)) := by
        rw [uIoc_of_le hτ]
        filter_upwards [ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ s ∂volume, s ≠ τ),
          ae_restrict_mem measurableSet_Ioc] with s hne hm
        simp only [x, u, ite_eq_left (lt_of_le_of_ne hm.2 hne)]
      have hae2 : ∀ s ∈ uIoc τ t, F (x s) (u s) = F (x₂ (s - τ)) (u₂ (s - τ)) := fun s hm ↦ by
        rw [uIoc_of_le hτt] at hm; simp only [x, u, ite_eq_right (not_lt.2 hm.1.le)]
      have hi1 := (h₁.2.2.2 τ hτ).1.congr_ae hae1.symm
      have hi2_sub : IntervalIntegrable (fun s ↦ F (x₂ (s - τ)) (u₂ (s - τ))) volume τ t := by
        simpa only [zero_add, sub_add_cancel] using
          ((h₂.2.2.2 (t - τ) (sub_nonneg.mpr hτt)).1).comp_sub_right τ
      have hi2 := hi2_sub.congr_ae ((ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦
        (hae2 s hs).symm)
      refine ⟨hi1.trans hi2, ?_⟩
      change x t = x₀ + _
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 hae1),
        intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict
          ((ae_restrict_mem measurableSet_uIoc).mono hae2)),
        intervalIntegral.integral_comp_sub_right (fun s ↦ F (x₂ s) (u₂ s)) τ, sub_self,
        ← add_assoc, ← (h₁.2.2.2 τ hτ).2, ← (h₂.2.2.2 (t - τ) (sub_nonneg.mpr hτt)).2,
        hx_ge t hτt]

end AdmissibleDefs

/-- Infinite-horizon discounted cost `∫ t in Ioi 0, Real.exp (-lam * t) * C (x t) (u t)`. -/
noncomputable def ctsCost (C : E → U → ℝ) (lam : ℝ) (x : ℝ → E) (u : ℝ → U) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * C (x t) (u t)

/-- Definitional identity for `Dynamics.ctsCost`. -/
theorem ctsCost_def (C : E → U → ℝ) (lam : ℝ) (x : ℝ → E) (u : ℝ → U) :
    ctsCost C lam x u = ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * C (x t) (u t) := rfl

/-- Pointwise evaluation of `Dynamics.ctsCost`. -/
@[simp, grind =]
lemma ctsCost_apply (C : E → U → ℝ) (lam : ℝ) (x : ℝ → E) (u : ℝ → U) :
    ctsCost C lam x u = ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * C (x t) (u t) := rfl

/-- Time-splitting identity (Bellman semigroup decomposition) for `Dynamics.ctsCost` at `τ ≥ 0`.
-/
theorem ctsCost_split {C : E → U → ℝ} {lam τ : ℝ} (hτ : 0 ≤ τ) {x : ℝ → E} {u : ℝ → U}
    (hint : IntegrableOn (fun t ↦ Real.exp (-lam * t) * C (x t) (u t)) (Ioi 0) volume) :
    ctsCost C lam x u =
      (∫ t in Ioo (0 : ℝ) τ, Real.exp (-lam * t) * C (x t) (u t)) +
        Real.exp (-lam * τ) * ctsCost C lam (fun t ↦ x (t + τ)) (fun t ↦ u (t + τ)) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * C (x t) (u t)
  have hsplit : (∫ t in Ioi (0 : ℝ), g t) =
      (∫ t in Ioo (0 : ℝ) τ, g t) + (∫ t in Ioi τ, g t) := by
    rw [setIntegral_congr_set (ioi_ae_eq_ioo_union_ioi hτ)]
    exact setIntegral_union (disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h2.le h1.2)
      measurableSet_Ioi (hint.mono_set Ioo_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hτ))
  rw [ctsCost_apply, hsplit]; congr 1
  rw [← (mp_add_Ioi τ).integral_comp (measurableEmbedding_addRight τ), ctsCost_apply,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  dsimp only [g]; rw [show -lam * (s + τ) = -lam * τ + -lam * s by ring, Real.exp_add, mul_assoc]

section FiniteAdmissibleAndDPP

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Admissible pair `(x, u)` whose discounted running cost is integrable on `(0, ∞)`. -/
def IsFiniteAdmissibleCtsCtrl (F : E → U → E) (C : E → U → ℝ) (ctrlSet : E → Set U) (lam : ℝ)
    (x₀ : E) (x : ℝ → E) (u : ℝ → U) : Prop :=
  IsAdmissibleCtsCtrl F ctrlSet x₀ x u ∧
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * C (x t) (u t)) (Ioi 0) volume

/-- Definitional unfolding of `Dynamics.IsFiniteAdmissibleCtsCtrl`. -/
theorem isFiniteAdmissibleCtsCtrl_def (F : E → U → E) (C : E → U → ℝ) (ctrlSet : E → Set U)
    (lam : ℝ) (x₀ : E) (x : ℝ → E) (u : ℝ → U) :
    IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u =
      (IsAdmissibleCtsCtrl F ctrlSet x₀ x u ∧
        IntegrableOn (fun t ↦ Real.exp (-lam * t) * C (x t) (u t)) (Ioi 0) volume) := rfl

/-- Unfolding equivalence for `Dynamics.IsFiniteAdmissibleCtsCtrl`. -/
lemma isFiniteAdmissibleCtsCtrl_iff {F : E → U → E} {C : E → U → ℝ} {ctrlSet : E → Set U}
    {lam : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U} :
    IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u ↔
      IsAdmissibleCtsCtrl F ctrlSet x₀ x u ∧
        IntegrableOn (fun t ↦ Real.exp (-lam * t) * C (x t) (u t)) (Ioi 0) volume := Iff.rfl

/-- Time-shift invariance for `Dynamics.IsFiniteAdmissibleCtsCtrl`. -/
theorem IsFiniteAdmissibleCtsCtrl.shift {F : E → U → E} {C : E → U → ℝ} {ctrlSet : E → Set U}
    {lam : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U}
    (h : IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsFiniteAdmissibleCtsCtrl F C ctrlSet lam (x τ) (fun t ↦ x (t + τ)) (fun t ↦ u (t + τ)) := by
  refine ⟨h.1.shift hτ, ?_⟩
  have hint_s : Integrable (fun s ↦ Real.exp (-lam * (s + τ)) * C (x (s + τ)) (u (s + τ)))
      (volume.restrict (Ioi 0)) :=
    ((mp_add_Ioi τ).integrable_comp_emb (measurableEmbedding_addRight τ)).mpr
      (h.2.mono_set (Ioi_subset_Ioi hτ))
  have heq : (fun s ↦ Real.exp (-lam * s) * C (x (s + τ)) (u (s + τ))) =
      fun s ↦ Real.exp (lam * τ) * (Real.exp (-lam * (s + τ)) * C (x (s + τ)) (u (s + τ))) := by
    ext s; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [IntegrableOn, heq]; exact hint_s.const_mul _

/-- Piecewise concatenation invariance for `Dynamics.IsFiniteAdmissibleCtsCtrl` at `τ ≥ 0`. -/
theorem IsFiniteAdmissibleCtsCtrl.piecewise {F : E → U → E} {C : E → U → ℝ} {ctrlSet : E → Set U}
    {lam : ℝ} {x₀ : E} {x₁ x₂ : ℝ → E} {u₁ u₂ : ℝ → U}
    (h₁ : IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x₁ u₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (h₂ : IsFiniteAdmissibleCtsCtrl F C ctrlSet lam (x₁ τ) x₂ u₂) :
    IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀
      (fun t ↦ if t < τ then x₁ t else x₂ (t - τ))
      (fun t ↦ if t < τ then u₁ t else u₂ (t - τ)) := by
  refine ⟨h₁.1.piecewise hτ h₂.1, ?_⟩
  let g := fun t ↦ Real.exp (-lam * t) *
    C (if t < τ then x₁ t else x₂ (t - τ)) (if t < τ then u₁ t else u₂ (t - τ))
  have hg1 : IntegrableOn g (Ioo 0 τ) volume :=
    (h₁.2.mono_set Ioo_subset_Ioi_self).congr_fun (fun t ht ↦ by simp [g, ht.2]) measurableSet_Ioo
  have hg2 : IntegrableOn g (Ioi τ) volume := by
    have hsub : IntegrableOn (fun t ↦ Real.exp (-lam * τ) *
        (Real.exp (-lam * (t - τ)) * C (x₂ (t - τ)) (u₂ (t - τ)))) (Ioi τ) volume :=
      (((mp_sub_Ioi τ).integrable_comp_emb (measurableEmbedding_subRight τ)).mpr h₂.2).const_mul _
    refine hsub.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [g, ite_eq_right (not_lt.2 ht.le), ← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [integrableOn_congr_set_ae (ioi_ae_eq_ioo_union_ioi hτ)]; exact hg1.union hg2

/-- Optimal infinite-horizon discounted value function `sInf { v | ∃ x u, ... ∧ v = ctsCost ... }`.
-/
noncomputable def ctsValueFun (F : E → U → E) (C : E → U → ℝ) (ctrlSet : E → Set U) (lam : ℝ)
    (x₀ : E) : ℝ :=
  sInf { v | ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u ∧ v = ctsCost C lam x u }

/-- Definitional identity for `Dynamics.ctsValueFun`. -/
theorem ctsValueFun_def (F : E → U → E) (C : E → U → ℝ) (ctrlSet : E → Set U) (lam : ℝ)
    (x₀ : E) :
    ctsValueFun F C ctrlSet lam x₀ =
      sInf { v | ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u ∧
        v = ctsCost C lam x u } := rfl

/-- Pointwise evaluation of `Dynamics.ctsValueFun`. -/
lemma ctsValueFun_apply (F : E → U → E) (C : E → U → ℝ) (ctrlSet : E → Set U) (lam : ℝ)
    (x₀ : E) :
    ctsValueFun F C ctrlSet lam x₀ =
      sInf { v | ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u ∧
        v = ctsCost C lam x u } := rfl

/-- Every finite-admissible pair `(x, u)` provides an upper bound on `Dynamics.ctsValueFun`. -/
theorem ctsValueFun_le {F : E → U → E} {C : E → U → ℝ} {ctrlSet : E → Set U} {lam : ℝ} {x₀ : E}
    (hb : BddBelow { v | ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u ∧
      v = ctsCost C lam x u })
    {x : ℝ → E} {u : ℝ → U} (h : IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u) :
    ctsValueFun F C ctrlSet lam x₀ ≤ ctsCost C lam x u := csInf_le hb ⟨x, u, h, rfl⟩

/-- Lower-bound introduction for `Dynamics.ctsValueFun`. -/
theorem le_ctsValueFun {F : E → U → E} {C : E → U → ℝ} {ctrlSet : E → Set U} {lam : ℝ} {x₀ : E}
    (hne : ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u) {a : ℝ}
    (ha : ∀ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u → a ≤ ctsCost C lam x u) :
    a ≤ ctsValueFun F C ctrlSet lam x₀ :=
  le_csInf (let ⟨x, u, h⟩ := hne; ⟨ctsCost C lam x u, x, u, h, rfl⟩)
    fun _ ⟨x, u, h, hv⟩ ↦ hv ▸ ha x u h

private lemma piecewise_split_aux {F : E → U → E} {C : E → U → ℝ} {ctrlSet : E → Set U}
    {lam τ : ℝ} (hτ : 0 ≤ τ) {x₀ : E} {x₁ x₂ : ℝ → E} {u₁ u₂ : ℝ → U}
    (h₁ : IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x₁ u₁)
    (h₂ : IsFiniteAdmissibleCtsCtrl F C ctrlSet lam (x₁ τ) x₂ u₂) :
    ctsCost C lam (fun t ↦ if t < τ then x₁ t else x₂ (t - τ))
        (fun t ↦ if t < τ then u₁ t else u₂ (t - τ)) =
      (∫ t in Ioo (0 : ℝ) τ, Real.exp (-lam * t) * C (x₁ t) (u₁ t)) +
        Real.exp (-lam * τ) * ctsCost C lam x₂ u₂ := by
  rw [ctsCost_split hτ (h₁.piecewise hτ h₂).2]
  have h1_eq : (∫ t in Ioo (0 : ℝ) τ, Real.exp (-lam * t) *
        C (if t < τ then x₁ t else x₂ (t - τ)) (if t < τ then u₁ t else u₂ (t - τ))) =
      ∫ t in Ioo (0 : ℝ) τ, Real.exp (-lam * t) * C (x₁ t) (u₁ t) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by simp [ht.2]
  have h2_eq : ctsCost C lam (fun t ↦ if t + τ < τ then x₁ (t + τ) else x₂ (t + τ - τ))
        (fun t ↦ if t + τ < τ then u₁ (t + τ) else u₂ (t + τ - τ)) = ctsCost C lam x₂ u₂ :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [not_lt.2 (mem_Ioi.1 ht).le]
  rw [h1_eq, h2_eq]

private lemma bddBelow_tail {F : E → U → E} {C : E → U → ℝ} {ctrlSet : E → Set U}
    {lam τ : ℝ} (hτ : 0 ≤ τ) {x₀ : E} {x₁ : ℝ → E} {u₁ : ℝ → U}
    (h₁ : IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x₁ u₁)
    {L : ℝ} (hL : L ∈ lowerBounds { v | ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u ∧
      v = ctsCost C lam x u }) :
    BddBelow { v | ∃ x₂ u₂, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam (x₁ τ) x₂ u₂ ∧
        v = ctsCost C lam x₂ u₂ } ∧
      L ≤ (∫ t in Ioo (0 : ℝ) τ, Real.exp (-lam * t) * C (x₁ t) (u₁ t)) +
        Real.exp (-lam * τ) * ctsValueFun F C ctrlSet lam (x₁ τ) := by
  have hexp : 0 < Real.exp (-lam * τ) := Real.exp_pos _
  have hlow : ∀ x₂ u₂, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam (x₁ τ) x₂ u₂ →
      L ≤ (∫ t in Ioo (0 : ℝ) τ, Real.exp (-lam * t) * C (x₁ t) (u₁ t)) +
        ctsCost C lam x₂ u₂ * Real.exp (-lam * τ) := fun x₂ u₂ h₂ ↦ by
    have hcost := hL ⟨_, _, h₁.piecewise hτ h₂, rfl⟩
    rw [piecewise_split_aux hτ h₁ h₂, mul_comm (Real.exp (-lam * τ))] at hcost; exact hcost
  have hbdd_tail : BddBelow { v | ∃ x₂ u₂,
      IsFiniteAdmissibleCtsCtrl F C ctrlSet lam (x₁ τ) x₂ u₂ ∧ v = ctsCost C lam x₂ u₂ } :=
    ⟨(L - ∫ t in Ioo (0 : ℝ) τ, Real.exp (-lam * t) * C (x₁ t) (u₁ t)) / Real.exp (-lam * τ),
      fun _ ⟨x₂, u₂, h₂, hv⟩ ↦ by rw [hv, div_le_iff₀ hexp]; linarith [hlow x₂ u₂ h₂]⟩
  refine ⟨hbdd_tail, ?_⟩
  have hle : (L - ∫ t in Ioo (0 : ℝ) τ, Real.exp (-lam * t) * C (x₁ t) (u₁ t)) /
      Real.exp (-lam * τ) ≤ ctsValueFun F C ctrlSet lam (x₁ τ) :=
    le_ctsValueFun ⟨_, _, h₁.shift hτ⟩ fun x₂ u₂ h₂ ↦ by
      rw [div_le_iff₀ hexp]; linarith [hlow x₂ u₂ h₂]
  have hmul := mul_le_mul_of_nonneg_left hle hexp.le
  rw [mul_div_cancel₀ _ hexp.ne'] at hmul; linarith

/-- Suboptimality half of the Dynamic Programming Principle at `τ ≥ 0`. -/
theorem ctsValueFun_le_split {F : E → U → E} {C : E → U → ℝ} {ctrlSet : E → Set U}
    {lam τ : ℝ} (hτ : 0 ≤ τ) {x₀ : E}
    (hb : BddBelow { v | ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u ∧
      v = ctsCost C lam x u })
    {x : ℝ → E} {u : ℝ → U} (h : IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u) :
    ctsValueFun F C ctrlSet lam x₀ ≤
      (∫ t in Ioo (0 : ℝ) τ, Real.exp (-lam * t) * C (x t) (u t)) +
        Real.exp (-lam * τ) * ctsValueFun F C ctrlSet lam (x τ) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hexp : 0 < Real.exp (-lam * τ) := Real.exp_pos _
  have hne_tail : { v | ∃ x₂ u₂, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam (x τ) x₂ u₂ ∧
      v = ctsCost C lam x₂ u₂ }.Nonempty := ⟨_, _, _, h.shift hτ, rfl⟩
  obtain ⟨_, ⟨x₂, u₂, h₂, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne_tail
    (lt_add_of_pos_right _ (div_pos hε hexp))
  rw [← ctsValueFun_apply] at hlt
  have hle := ctsValueFun_le hb (h.piecewise hτ h₂)
  rw [piecewise_split_aux hτ h h₂] at hle
  have hmul := mul_le_mul_of_nonneg_left hlt.le hexp.le
  rw [mul_add, mul_div_cancel₀ _ hexp.ne'] at hmul; linarith

/-- **Dynamic Programming Principle**: for `τ ≥ 0`, whenever a finite-admissible pair exists from
`x₀` and the cost set is bounded below, `ctsValueFun` equals the horizon-`τ` Bellman infimum. -/
theorem ctsValueFun_dpp {F : E → U → E} {C : E → U → ℝ} {ctrlSet : E → Set U} {lam τ : ℝ}
    (hτ : 0 ≤ τ) {x₀ : E}
    (hne : ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u)
    (hb : BddBelow { v | ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u ∧
      v = ctsCost C lam x u }) :
    ctsValueFun F C ctrlSet lam x₀ =
      sInf { v | ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u ∧
        v = (∫ t in Ioo (0 : ℝ) τ, Real.exp (-lam * t) * C (x t) (u t)) +
          Real.exp (-lam * τ) * ctsValueFun F C ctrlSet lam (x τ) } := by
  obtain ⟨L, hL⟩ := hb
  have hS_ne : { v | ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u ∧
      v = (∫ t in Ioo (0 : ℝ) τ, Real.exp (-lam * t) * C (x t) (u t)) +
        Real.exp (-lam * τ) * ctsValueFun F C ctrlSet lam (x τ) }.Nonempty :=
    let ⟨x, u, h⟩ := hne; ⟨_, x, u, h, rfl⟩
  refine le_antisymm (le_csInf hS_ne fun _ ⟨x, u, h, hv⟩ ↦ hv ▸
    ctsValueFun_le_split hτ ⟨L, hL⟩ h) (le_ctsValueFun hne fun x₁ u₁ h₁ ↦ ?_)
  have hb_split' : BddBelow { v | ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u ∧
      v = (∫ t in Ioo (0 : ℝ) τ, Real.exp (-lam * t) * C (x t) (u t)) +
        Real.exp (-lam * τ) * ctsValueFun F C ctrlSet lam (x τ) } :=
    ⟨L, fun _ ⟨x, u, h, hv⟩ ↦ hv ▸ (bddBelow_tail hτ h hL).2⟩
  have htail := ctsValueFun_le (bddBelow_tail hτ h₁ hL).1 (h₁.shift hτ)
  have hcs := csInf_le hb_split' ⟨x₁, u₁, h₁, rfl⟩
  rw [ctsCost_split hτ h₁.2]
  linarith [mul_le_mul_of_nonneg_left htail (Real.exp_pos (-lam * τ)).le]

end FiniteAdmissibleAndDPP

end AdmissibleAndDPP

/-! ### Classical and viscosity HJB equations -/

section HJBEq

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hjb_sub_test_ineq {F : E → U → E} {C : E → U → ℝ} {ctrlSet : E → Set U}
    {lam : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U} {u₀ : U} {δ : ℝ} (hδ : 0 < δ)
    (hfin : IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u)
    (hu_const : ∀ t ∈ Icc 0 δ, u t = u₀) (hF_cont : ContinuousAt (fun y ↦ F y u₀) x₀)
    (hC_cont : ContinuousAt (fun y ↦ C y u₀) x₀)
    (hb : BddBelow { v | ∃ x' u', IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x' u' ∧
      v = ctsCost C lam x' u' })
    {φ : E → ℝ} {g : E} (hφ : HasGradientAt φ g x₀)
    (hφ_x₀ : ctsValueFun F C ctrlSet lam x₀ = φ x₀)
    (hφ_le : ∀ᶠ y in 𝓝 x₀, ctsValueFun F C ctrlSet lam y ≤ φ y) :
    lam * ctsValueFun F C ctrlSet lam x₀ - ⟪g, F x₀ u₀⟫_ℝ - C x₀ u₀ ≤ 0 := by
  have hx_cont0 : Tendsto x (𝓝[>] 0) (𝓝 x₀) := by
    rw [← hfin.1.1]
    exact (hfin.1.2.1 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hF_lim : Tendsto (fun t ↦ F (x t) (u t)) (𝓝[>] 0) (𝓝 (F x₀ u₀)) :=
    (hF_cont.tendsto.comp hx_cont0).congr'
      (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun t ht ↦ by
        dsimp only [Function.comp_def]; rw [hu_const t ⟨ht.1.le, ht.2.le⟩])
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ ↦ Real.exp (-lam * t)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hC_lim : Tendsto (fun t ↦ Real.exp (-lam * t) * C (x t) (u t)) (𝓝[>] 0) (𝓝 (C x₀ u₀)) := by
    have hCu := hexp0.mul (hC_cont.tendsto.comp hx_cont0); rw [one_mul] at hCu
    exact hCu.congr' (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun t ht ↦ by
      dsimp only [Function.comp_def]; rw [hu_const t ⟨ht.1.le, ht.2.le⟩])
  have hx_deriv := hasDerivWithinAt_Ici_zero_of_integral hfin.1.1 hfin.1.2.2.2 hF_lim
  have hφx_deriv : HasDerivWithinAt (fun t ↦ φ (x t)) ⟪g, F x₀ u₀⟫_ℝ (Ici 0) 0 := by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hfin.1.1 ▸ hφ.hasFDerivAt).comp_hasDerivWithinAt 0 hx_deriv
  have hφx_lim : Tendsto (fun t ↦ t⁻¹ * (φ (x t) - φ x₀)) (𝓝[>] 0) (𝓝 ⟪g, F x₀ u₀⟫_ℝ) :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp hφx_deriv).mono_left
      (nhdsWithin_mono 0 fun t ht ↦ ⟨(mem_Ioi.1 ht).le, (mem_Ioi.1 ht).ne'⟩)).congr
      fun t ↦ by rw [slope_def_field, sub_zero, inv_mul_eq_div, hfin.1.1]
  have hcost_lim := tendsto_inv_mul_integral_Ioo_zero (fun t ht ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hfin.2.mono_set fun _ hs ↦ hs.1))
    hC_lim
  have hexp_deriv : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-lam * t)) lam 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam * Real.exp (-lam * 0)) 0 := by
      simpa using ((hasDerivAt_id 0).const_mul (-lam)).exp
    simpa using (hasDerivAt_const 0 (1 : ℝ)).fun_sub h1
  have hexp_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (1 - Real.exp (-lam * t))) (𝓝[>] 0) (𝓝 lam) :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp hexp_deriv.hasDerivWithinAt).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ⟨mem_univ _, (mem_Ioi.1 ht).ne'⟩)).congr
      fun t ↦ by simp [slope_def_field, sub_zero, inv_mul_eq_div]
  have hlhs_lim : Tendsto (fun t : ℝ ↦
      t⁻¹ * (1 - Real.exp (-lam * t)) * φ x₀ - Real.exp (-lam * t) * (t⁻¹ * (φ (x t) - φ x₀)))
      (𝓝[>] 0) (𝓝 (lam * φ x₀ - ⟪g, F x₀ u₀⟫_ℝ)) := by
    simpa using (hexp_lim.mul_const (φ x₀)).sub (hexp0.mul hφx_lim)
  have hev_ineq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ * (1 - Real.exp (-lam * t)) * φ x₀ - Real.exp (-lam * t) * (t⁻¹ * (φ (x t) - φ x₀)) ≤
        t⁻¹ * ∫ s in Ioo (0 : ℝ) t, Real.exp (-lam * s) * C (x s) (u s) := by
    filter_upwards [hx_cont0.eventually hφ_le, self_mem_nhdsWithin] with t htφ ht0
    have hV_split := ctsValueFun_le_split (le_of_lt ht0) hb hfin
    have hmul := mul_le_mul_of_nonneg_left htφ (Real.exp_pos (-lam * t)).le
    have hineq : (1 - Real.exp (-lam * t)) * φ x₀ - Real.exp (-lam * t) * (φ (x t) - φ x₀) ≤
        ∫ s in Ioo (0 : ℝ) t, Real.exp (-lam * s) * C (x s) (u s) := by linarith
    exact le_trans (by linarith) (mul_le_mul_of_nonneg_left hineq (inv_pos.mpr ht0).le)
  rw [hφ_x₀]; linarith [le_of_tendsto_of_tendsto hlhs_lim hcost_lim hev_ineq]

/-- **Classical HJB subsolution inequality** at a single control `u₀`. -/
theorem hjb_sub_of_hasGradientAt_ctsValueFun {F : E → U → E} {C : E → U → ℝ}
    {ctrlSet : E → Set U} {lam : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U} {u₀ : U} {δ : ℝ}
    (hδ : 0 < δ) (hfin : IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u)
    (hu_const : ∀ t ∈ Icc 0 δ, u t = u₀) (hF_cont : ContinuousAt (fun y ↦ F y u₀) x₀)
    (hC_cont : ContinuousAt (fun y ↦ C y u₀) x₀)
    (hb : BddBelow { v | ∃ x' u', IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x' u' ∧
      v = ctsCost C lam x' u' })
    {g : E} (hgrad : HasGradientAt (ctsValueFun F C ctrlSet lam) g x₀) :
    lam * ctsValueFun F C ctrlSet lam x₀ - ⟪g, F x₀ u₀⟫_ℝ - C x₀ u₀ ≤ 0 :=
  hjb_sub_test_ineq hδ hfin hu_const hF_cont hC_cont hb hgrad rfl (.of_forall fun _ ↦ le_rfl)

/-- **Classical HJB subsolution inequality (supremum form)**. -/
theorem hjb_sub_sup_of_hasGradientAt_ctsValueFun {F : E → U → E} {C : E → U → ℝ}
    {ctrlSet : E → Set U} {lam : ℝ} {x₀ : E} (hne_ctrl : (ctrlSet x₀).Nonempty)
    (hext : ∀ u₀ ∈ ctrlSet x₀, ∃ (x : ℝ → E) (u : ℝ → U) (δ : ℝ), 0 < δ ∧
      IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u ∧ (∀ t ∈ Icc 0 δ, u t = u₀) ∧
      ContinuousAt (fun y ↦ F y u₀) x₀ ∧ ContinuousAt (fun y ↦ C y u₀) x₀)
    (hb : BddBelow { v | ∃ x' u', IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x' u' ∧
      v = ctsCost C lam x' u' })
    {g : E} (hgrad : HasGradientAt (ctsValueFun F C ctrlSet lam) g x₀) :
    lam * ctsValueFun F C ctrlSet lam x₀ +
        sSup { r | ∃ u ∈ ctrlSet x₀, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u } ≤ 0 := by
  have hS_ne : { r | ∃ u ∈ ctrlSet x₀, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u }.Nonempty :=
    let ⟨u₀, hu₀⟩ := hne_ctrl; ⟨_, u₀, hu₀, rfl⟩
  have hsup : sSup { r | ∃ u ∈ ctrlSet x₀, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u } ≤
      -(lam * ctsValueFun F C ctrlSet lam x₀) := by
    refine csSup_le hS_ne fun _ ⟨u₀, hu₀, _⟩ ↦ ?_
    obtain ⟨x, u, δ, hδ, hfin, huc, hFc, hCc⟩ := hext u₀ hu₀
    linarith [hjb_sub_of_hasGradientAt_ctsValueFun hδ hfin huc hFc hCc hb hgrad]
  linarith

omit [CompleteSpace E] in
private lemma trajectory_ball_of_local_bound {F : E → U → E} {ctrlSet : E → Set U} {x₀ : E}
    {x : ℝ → E} {u : ℝ → U} (hadm : IsAdmissibleCtsCtrl F ctrlSet x₀ x u)
    {r₀ M_F τ : ℝ} (hr₀ : 0 < r₀) (hM0 : 0 ≤ M_F) (hMτ : M_F * τ < r₀)
    (hF_bd : ∀ y, ‖y - x₀‖ < r₀ → ∀ w ∈ ctrlSet y, ‖F y w‖ ≤ M_F) :
    ∀ t ∈ Icc 0 τ, ‖x t - x₀‖ ≤ M_F * t ∧ ‖x t - x₀‖ < r₀ := by
  have hnot : ∀ t ∈ Icc 0 τ, ‖x t - x₀‖ < r₀ := by
    by_contra hbad; push Not at hbad
    let S_exit : Set ℝ := { t ∈ Icc 0 τ | r₀ ≤ ‖x t - x₀‖ }
    have hS_ne : S_exit.Nonempty := let ⟨t, ht, hle⟩ := hbad; ⟨t, ht, hle⟩
    have hS_bdd : BddBelow S_exit := ⟨0, fun _ ht ↦ ht.1.1⟩
    let t₀ := sInf S_exit
    have hclosed : IsClosed S_exit := by
      have hpre : (Icc 0 τ ∩ (fun t ↦ ‖x t - x₀‖) ⁻¹' Ici r₀) = S_exit := by ext t; simp [S_exit]
      rw [← hpre]
      exact ((hadm.2.1.mono Icc_subset_Ici_self).sub
        continuousOn_const).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have ht₀_mem : t₀ ∈ S_exit := hclosed.csInf_mem hS_ne hS_bdd
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun heq ↦ by
      have h0 := ht₀_mem.2; rw [← heq, hadm.1, sub_self, norm_zero] at h0; linarith
    have hae_bd : ∀ᵐ s ∂volume.restrict (Ioc 0 t₀), ‖F (x s) (u s)‖ ≤ M_F := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ hs.1.le) hadm.2.2.1,
        ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ s ∂volume, s ≠ t₀),
        ae_restrict_mem measurableSet_Ioc] with s hs hne hm
      exact hF_bd (x s) (by
        by_contra hge
        exact (csInf_le hS_bdd ⟨⟨hm.1.le, hm.2.trans ht₀_mem.1.2⟩, not_lt.1 hge⟩).not_gt
          (lt_of_le_of_ne hm.2 hne)) (u s) hs
    have hnorm_le : ‖x t₀ - x₀‖ ≤ M_F * t₀ := by
      rw [(hadm.2.2.2 t₀ ht₀_pos.le).2, add_sub_cancel_left,
        intervalIntegral.integral_of_le ht₀_pos.le]
      calc ‖∫ s in Ioc 0 t₀, F (x s) (u s)‖ ≤ ∫ s in Ioc 0 t₀, ‖F (x s) (u s)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioc 0 t₀, M_F :=
            integral_mono_ae ((hadm.2.2.2 t₀ ht₀_pos.le).1.1.norm)
              (integrableOn_const measure_Ioc_lt_top.ne) hae_bd
        _ = M_F * t₀ := by simp [ht₀_pos.le, mul_comm]
    exact (hnorm_le.trans_lt ((mul_le_mul_of_nonneg_left ht₀_mem.1.2 hM0).trans_lt hMτ)).not_ge
      ht₀_mem.2
  intro t ht; refine ⟨?_, hnot t ht⟩
  have hae_bd : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖F (x s) (u s)‖ ≤ M_F := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ hs.1.le) hadm.2.2.1,
      ae_restrict_mem measurableSet_Ioc] with s hs hm
    exact hF_bd (x s) (hnot s ⟨hm.1.le, hm.2.trans ht.2⟩) (u s) hs
  rw [(hadm.2.2.2 t ht.1).2, add_sub_cancel_left, intervalIntegral.integral_of_le ht.1]
  calc ‖∫ s in Ioc 0 t, F (x s) (u s)‖ ≤ ∫ s in Ioc 0 t, ‖F (x s) (u s)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioc 0 t, M_F :=
        integral_mono_ae ((hadm.2.2.2 t ht.1).1.1.norm)
          (integrableOn_const measure_Ioc_lt_top.ne) hae_bd
    _ = M_F * t := by simp [ht.1, mul_comm]

private lemma hjb_sup_test_ineq {F : E → U → E} {C : E → U → ℝ} {ctrlSet : E → Set U}
    {lam : ℝ} {x₀ : E}
    (hne : ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u)
    (hb : BddBelow { v | ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u ∧
      v = ctsCost C lam x u })
    (hF_bd : ∃ r₀ > 0, ∃ M_F : ℝ, ∀ y, ‖y - x₀‖ < r₀ → ∀ w ∈ ctrlSet y, ‖F y w‖ ≤ M_F)
    (hC_bd : ∃ M_C : ℝ, ∀ w ∈ ctrlSet x₀, |C x₀ w| ≤ M_C)
    (hFC_cont : ∀ η > 0, ∃ r > 0, ∀ y, ‖y - x₀‖ < r → ∀ w ∈ ctrlSet y,
      ∃ w₀ ∈ ctrlSet x₀, ‖F y w - F x₀ w₀‖ ≤ η ∧ |C y w - C x₀ w₀| ≤ η)
    {φ : E → ℝ} {g : E} (hφ : HasGradientAt φ g x₀)
    (hφ_x₀ : ctsValueFun F C ctrlSet lam x₀ = φ x₀)
    (hφ_le : ∀ᶠ y in 𝓝 x₀, φ y ≤ ctsValueFun F C ctrlSet lam y) :
    0 ≤ lam * ctsValueFun F C ctrlSet lam x₀ +
      sSup { r | ∃ u ∈ ctrlSet x₀, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u } := by
  obtain ⟨r₀, hr₀, M_F_raw, hF_bd'⟩ := hF_bd; obtain ⟨M_C_raw, hC_bd'⟩ := hC_bd
  let M_F := max M_F_raw 0; let M_C := max M_C_raw 0
  have hM0 : 0 ≤ M_F := le_max_right _ _
  have hF_bd'' : ∀ y, ‖y - x₀‖ < r₀ → ∀ w ∈ ctrlSet y, ‖F y w‖ ≤ M_F :=
    fun y hy w hw ↦ (hF_bd' y hy w hw).trans (le_max_left _ _)
  have hH_bdd : BddAbove { r | ∃ u ∈ ctrlSet x₀, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u } := by
    refine ⟨‖g‖ * M_F + M_C, fun _ ⟨w₀, hw₀, hr⟩ ↦ hr ▸ ?_⟩
    have hin : -⟪g, F x₀ w₀⟫_ℝ ≤ ‖g‖ * M_F := (neg_le_abs _).trans
      ((abs_real_inner_le_norm g _).trans (mul_le_mul_of_nonneg_left
        (hF_bd'' x₀ (by simpa using hr₀) w₀ hw₀) (norm_nonneg g)))
    linarith [(abs_le.mp ((hC_bd' w₀ hw₀).trans (le_max_left M_C_raw 0))).1]
  let H_sup := sSup { r | ∃ u ∈ ctrlSet x₀, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u }
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ := min (ε / (8 * (‖g‖ + 1))) (ε / 8)
  have hη : 0 < η := lt_min (div_pos hε (by positivity)) (by positivity)
  obtain ⟨r₁, hr₁, hFC⟩ := hFC_cont η hη
  obtain ⟨r₂, hr₂, hr₂_spec⟩ := Metric.eventually_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hφ.hasFDerivAt).bound
      (by positivity : (0 : ℝ) < ε / (16 * (M_F + 1))))
  obtain ⟨r₃, hr₃, hr₃_spec⟩ := Metric.eventually_nhds_iff.mp hφ_le
  let r := min r₀ (min r₁ (min r₂ r₃))
  have hr : 0 < r := lt_min hr₀ (lt_min hr₁ (lt_min hr₂ hr₃))
  have hexp_c : ContinuousAt (fun s : ℝ ↦ Real.exp (-lam * s)) 0 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.mp hexp_c
    (min 1 (ε / (8 * (M_C + η + ‖g‖ * M_F + 1)))) (by positivity)
  have hexp_d : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-lam * t)) lam 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam * Real.exp (-lam * 0)) 0 := by
      simpa using ((hasDerivAt_id 0).const_mul (-lam)).exp
    simpa using (hasDerivAt_const 0 (1 : ℝ)).fun_sub h1
  have hexp_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (1 - Real.exp (-lam * t))) (𝓝[>] 0) (𝓝 lam) :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp hexp_d.hasDerivWithinAt).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ⟨mem_univ _, (mem_Ioi.1 ht).ne'⟩)).congr
      fun t ↦ by simp [slope_def_field, sub_zero, inv_mul_eq_div]
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.tendsto_nhdsWithin_nhds.1 hexp_lim
    (ε / (8 * (|φ x₀| + 1))) (by positivity)
  let τ := (1 / 2 : ℝ) * min (r / (M_F + 1)) (min δ₁ δ₂)
  have hτ : 0 < τ := by positivity
  have hτ_r : (M_F + 1) * τ < r := by
    have hMF : M_F + 1 ≠ 0 := by positivity
    calc (M_F + 1) * τ ≤ (M_F + 1) * ((1 / 2 : ℝ) * (r / (M_F + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
            (by positivity)
      _ = r / 2 := by field_simp [hMF]
      _ < r := half_lt_self hr
  have hτ_δ₁ : τ < δ₁ := (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)).trans_lt (by linarith)
  have hτ_δ₂ : τ < δ₂ := (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)).trans_lt (by linarith)
  have hS_split_ne : { v | ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u ∧
      v = (∫ t in Ioo (0 : ℝ) τ, Real.exp (-lam * t) * C (x t) (u t)) +
        Real.exp (-lam * τ) * ctsValueFun F C ctrlSet lam (x τ) }.Nonempty :=
    let ⟨x, u, h⟩ := hne; ⟨_, x, u, h, rfl⟩
  obtain ⟨_, ⟨x, u, hfin, rfl⟩, hdpp⟩ := exists_lt_of_csInf_lt hS_split_ne
    (lt_add_of_pos_right _ (mul_pos (div_pos hε (by norm_num : (0 : ℝ) < 8)) hτ))
  rw [← ctsValueFun_dpp hτ.le hne hb, hφ_x₀] at hdpp
  have hball := trajectory_ball_of_local_bound hfin.1 hr₀ hM0
    ((mul_le_mul_of_nonneg_right (by linarith : M_F ≤ M_F + 1) hτ.le).trans_lt
      (hτ_r.trans_le (min_le_left _ _))) hF_bd''
  have hxτ_mem := hball τ ⟨hτ.le, le_rfl⟩
  have hxτ_r : ‖x τ - x₀‖ < r :=
    hxτ_mem.1.trans_lt ((mul_le_mul_of_nonneg_right (by linarith) hτ.le).trans_lt hτ_r)
  have hφ_xτ : φ (x τ) ≤ ctsValueFun F C ctrlSet lam (x τ) := hr₃_spec (by
    simpa [dist_eq_norm] using hxτ_r.trans_le
      (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_right _ _))))
  have hφ_err : |φ (x τ) - φ x₀ - ⟪g, x τ - x₀⟫_ℝ| ≤ (ε / 16) * τ := by
    have hr2' : dist (x τ - x₀) 0 < r₂ := by
      simpa [dist_zero_right] using hxτ_r.trans_le
        (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_left _ _)))
    have hφ_tay : |φ (x τ) - φ x₀ - ⟪g, x τ - x₀⟫_ℝ| ≤ (ε / (16 * (M_F + 1))) * ‖x τ - x₀‖ := by
      simpa [add_sub_cancel, Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] using
        hr₂_spec hr2'
    have hMF : M_F + 1 ≠ 0 := by positivity
    have hbound : ‖x τ - x₀‖ ≤ (M_F + 1) * τ :=
      hxτ_mem.1.trans (mul_le_mul_of_nonneg_right (by linarith) hτ.le)
    exact hφ_tay.trans ((mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq
      (by field_simp [hMF]))
  have hinner_int : Real.exp (-lam * τ) * ⟪g, x τ - x₀⟫_ℝ =
      ∫ s in Ioo (0 : ℝ) τ, Real.exp (-lam * τ) * ⟪g, F (x s) (u s)⟫_ℝ := by
    have hcomm := (innerSL ℝ g).intervalIntegral_comp_comm (hfin.1.2.2.2 τ hτ.le).1
    simp only [innerSL_apply_apply] at hcomm
    rw [(hfin.1.2.2.2 τ hτ.le).2, add_sub_cancel_left, ← hcomm,
      ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hτ.le,
      integral_Ioc_eq_integral_Ioo]
  have hC_int : IntegrableOn (fun s ↦ Real.exp (-lam * s) * C (x s) (u s)) (Ioo 0 τ) volume :=
    hfin.2.mono_set Ioo_subset_Ioi_self
  have hG_int : IntegrableOn (fun s ↦ Real.exp (-lam * τ) * ⟪g, F (x s) (u s)⟫_ℝ)
      (Ioo 0 τ) volume := by
    have hi_inner : IntegrableOn (fun s ↦ ⟪g, F (x s) (u s)⟫_ℝ) (Ioc 0 τ) volume :=
      (innerSL ℝ g).integrable_comp (hfin.1.2.2.2 τ hτ.le).1.1
    exact (hi_inner.mono_set Ioo_subset_Ioc_self).const_mul _
  have hae_H : ∀ᵐ s ∂volume.restrict (Ioo 0 τ),
      -(H_sup + ε / 2) ≤ Real.exp (-lam * s) * C (x s) (u s) +
        Real.exp (-lam * τ) * ⟪g, F (x s) (u s)⟫_ℝ := by
    have hres := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self : Ioo (0 : ℝ) τ ⊆ Ici 0) hfin.1.2.2.1
    filter_upwards [hres, ae_restrict_mem measurableSet_Ioo] with s hs_ctrl hm
    have hs_mem := hball s ⟨hm.1.le, hm.2.le⟩
    have hs_r : ‖x s - x₀‖ < r :=
      hs_mem.1.trans_lt ((mul_le_mul (by linarith : M_F ≤ M_F + 1) hm.2.le hm.1.le
        (by positivity)).trans_lt hτ_r)
    obtain ⟨w₀, hw₀, hFw, hCw⟩ := hFC (x s) (hs_r.trans_le (min_le_right _ _ |>.trans
      (min_le_left _ _))) (u s) hs_ctrl
    have hCw_bd : |C (x s) (u s)| ≤ M_C + η := by
      have h0 : |C x₀ w₀| ≤ M_C := (hC_bd' w₀ hw₀).trans (le_max_left M_C_raw 0)
      have htri : |C (x s) (u s)| ≤ |C (x s) (u s) - C x₀ w₀| + |C x₀ w₀| := by
        simpa [sub_add_cancel] using abs_add_le (C (x s) (u s) - C x₀ w₀) (C x₀ w₀)
      linarith
    have hexp_s : |Real.exp (-lam * s) - 1| ≤ ε / (8 * (M_C + η + ‖g‖ * M_F + 1)) := by
      have hs_dist : dist s 0 < δ₁ := by
        simpa only [Real.dist_eq, sub_zero, abs_of_pos hm.1] using hm.2.trans hτ_δ₁
      simpa [Real.dist_eq, mul_zero, Real.exp_zero] using
        (hδ₁_spec hs_dist).le.trans (min_le_right _ _)
    have hexp_τ : |Real.exp (-lam * τ) - 1| ≤ ε / (8 * (M_C + η + ‖g‖ * M_F + 1)) := by
      have hτ_dist : dist τ 0 < δ₁ := by
        simpa only [Real.dist_eq, sub_zero, abs_of_pos hτ] using hτ_δ₁
      simpa [Real.dist_eq, mul_zero, Real.exp_zero] using
        (hδ₁_spec hτ_dist).le.trans (min_le_right _ _)
    have hpos_den : 0 < M_C + η + ‖g‖ * M_F + 1 := by positivity
    have h1 : |Real.exp (-lam * s) - 1| * |C (x s) (u s)| ≤ ε / 8 := by
      calc |Real.exp (-lam * s) - 1| * |C (x s) (u s)|
          ≤ (ε / (8 * (M_C + η + ‖g‖ * M_F + 1))) * (M_C + η + ‖g‖ * M_F + 1) :=
            mul_le_mul hexp_s (by linarith [mul_nonneg (norm_nonneg g) hM0]) (abs_nonneg _)
              (by positivity)
        _ = ε / 8 := by field_simp [hpos_den.ne']
    have h2 : |Real.exp (-lam * τ) - 1| * |⟪g, F (x s) (u s)⟫_ℝ| ≤ ε / 8 := by
      have hin : |⟪g, F (x s) (u s)⟫_ℝ| ≤ ‖g‖ * M_F := (abs_real_inner_le_norm g _).trans
        (mul_le_mul_of_nonneg_left (hF_bd'' (x s) hs_mem.2 (u s) hs_ctrl) (norm_nonneg g))
      calc |Real.exp (-lam * τ) - 1| * |⟪g, F (x s) (u s)⟫_ℝ|
          ≤ (ε / (8 * (M_C + η + ‖g‖ * M_F + 1))) * (M_C + η + ‖g‖ * M_F + 1) :=
            mul_le_mul hexp_τ (by linarith [hη.le, le_max_right M_C_raw 0]) (abs_nonneg _)
              (by positivity)
        _ = ε / 8 := by field_simp [hpos_den.ne']
    have hH_w₀ : -⟪g, F x₀ w₀⟫_ℝ - C x₀ w₀ ≤ H_sup := le_csSup hH_bdd ⟨w₀, hw₀, rfl⟩
    have hin_diff : |⟪g, F (x s) (u s) - F x₀ w₀⟫_ℝ| ≤ ‖g‖ * η :=
      (abs_real_inner_le_norm g _).trans (mul_le_mul_of_nonneg_left hFw (norm_nonneg g))
    have hη_bd1 : ‖g‖ * η ≤ ε / 8 := by
      have hgn : ‖g‖ + 1 ≠ 0 := by positivity
      calc ‖g‖ * η ≤ (‖g‖ + 1) * (ε / (8 * (‖g‖ + 1))) :=
            mul_le_mul (by linarith) (min_le_left _ _) hη.le (by positivity)
        _ = ε / 8 := by field_simp [hgn]
    have hη_bd2 : η ≤ ε / 8 := min_le_right _ _
    have hbase : -(H_sup + ε / 4) ≤ C (x s) (u s) + ⟪g, F (x s) (u s)⟫_ℝ := by
      rw [inner_sub_right] at hin_diff; linarith [(abs_le.mp hin_diff).1, (abs_le.mp hCw).1]
    have herr_s := (abs_le.mp ((abs_mul (Real.exp (-lam * s) - 1) (C (x s) (u s))).symm ▸ h1)).1
    have herr_τ := (abs_le.mp
      ((abs_mul (Real.exp (-lam * τ) - 1) ⟪g, F (x s) (u s)⟫_ℝ).symm ▸ h2)).1
    linarith
  have hint_lower : -(H_sup + ε / 2) * τ ≤
      (∫ s in Ioo (0 : ℝ) τ, Real.exp (-lam * s) * C (x s) (u s)) +
        Real.exp (-lam * τ) * ⟪g, x τ - x₀⟫_ℝ := by
    rw [hinner_int, ← integral_add hC_int hG_int]
    exact le_trans (by simp [hτ.le, mul_comm])
      (integral_mono_ae (integrableOn_const measure_Ioo_lt_top.ne) (hC_int.add hG_int) hae_H)
  have hexp_φ_val : (1 - Real.exp (-lam * τ)) * φ x₀ ≤ (lam * φ x₀ + ε / 8) * τ := by
    have h1 := hδ₂_spec hτ (by simpa [Real.dist_eq, abs_of_pos hτ] using hτ_δ₂)
    rw [Real.dist_eq] at h1
    have hpos : |φ x₀| + 1 ≠ 0 := by positivity
    have hexp_φ : |τ⁻¹ * (1 - Real.exp (-lam * τ)) - lam| * |φ x₀| ≤ ε / 8 := calc
      |τ⁻¹ * (1 - Real.exp (-lam * τ)) - lam| * |φ x₀|
          ≤ (ε / (8 * (|φ x₀| + 1))) * (|φ x₀| + 1) :=
            mul_le_mul h1.le (by linarith) (abs_nonneg _) (by positivity)
      _ = ε / 8 := by field_simp [hpos]
    have h2 := (abs_le.mp ((abs_mul (τ⁻¹ * (1 - Real.exp (-lam * τ)) - lam) (φ x₀)).symm ▸
      hexp_φ)).2
    have hmul := mul_le_mul_of_nonneg_left (by linarith : τ⁻¹ * (1 - Real.exp (-lam * τ)) * φ x₀ ≤
      lam * φ x₀ + ε / 8) hτ.le
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul] at hmul; linarith
  have hmain : -(H_sup + ε / 2) * τ ≤ (lam * φ x₀ + 3 * ε / 8) * τ := by
    have htail_le := mul_le_mul_of_nonneg_left hφ_xτ (Real.exp_pos (-lam * τ)).le
    have hexp_τ_le2 : Real.exp (-lam * τ) ≤ 2 := by
      have hτ_dist : dist τ 0 < δ₁ := by
        simpa only [Real.dist_eq, sub_zero, abs_of_pos hτ] using hτ_δ₁
      have h1 := (hδ₁_spec hτ_dist).le.trans (min_le_left _ _)
      rw [Real.dist_eq, mul_zero, Real.exp_zero] at h1; linarith [(abs_le.mp h1).2]
    have hdiff_bd : Real.exp (-lam * τ) * ⟪g, x τ - x₀⟫_ℝ ≤
        Real.exp (-lam * τ) * (φ (x τ) - φ x₀) + (ε / 8) * τ := by
      have hm := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hφ_err).1] :
        ⟪g, x τ - x₀⟫_ℝ ≤ (φ (x τ) - φ x₀) + (ε / 16) * τ) (Real.exp_pos (-lam * τ)).le
      have hε2 := mul_le_mul_of_nonneg_right hexp_τ_le2 (by positivity : 0 ≤ (ε / 16) * τ)
      linarith
    linarith
  dsimp only [H_sup] at hmain
  rw [hφ_x₀]
  refine le_of_mul_le_mul_right ?_ hτ
  have hετ : 0 < ε * τ := mul_pos hε hτ
  ring_nf at hmain ⊢; linarith

/-- **Classical HJB supersolution inequality**. -/
theorem hjb_sup_of_hasGradientAt_ctsValueFun {F : E → U → E} {C : E → U → ℝ}
    {ctrlSet : E → Set U} {lam : ℝ} {x₀ : E}
    (hne : ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u)
    (hb : BddBelow { v | ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u ∧
      v = ctsCost C lam x u })
    (hF_bd : ∃ r₀ > 0, ∃ M_F : ℝ, ∀ y, ‖y - x₀‖ < r₀ → ∀ w ∈ ctrlSet y, ‖F y w‖ ≤ M_F)
    (hC_bd : ∃ M_C : ℝ, ∀ w ∈ ctrlSet x₀, |C x₀ w| ≤ M_C)
    (hFC_cont : ∀ η > 0, ∃ r > 0, ∀ y, ‖y - x₀‖ < r → ∀ w ∈ ctrlSet y,
      ∃ w₀ ∈ ctrlSet x₀, ‖F y w - F x₀ w₀‖ ≤ η ∧ |C y w - C x₀ w₀| ≤ η)
    {g : E} (hgrad : HasGradientAt (ctsValueFun F C ctrlSet lam) g x₀) :
    0 ≤ lam * ctsValueFun F C ctrlSet lam x₀ +
      sSup { r | ∃ u ∈ ctrlSet x₀, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u } :=
  hjb_sup_test_ineq hne hb hF_bd hC_bd hFC_cont hgrad rfl (.of_forall fun _ ↦ le_rfl)

/-- **Classical $C^1$ HJB equation**: `lam * V x₀ + sSup_{u} (-⟪g, F x₀ u⟫ - C x₀ u) = 0`. -/
theorem hjb_of_hasGradientAt_ctsValueFun {F : E → U → E} {C : E → U → ℝ}
    {ctrlSet : E → Set U} {lam : ℝ} {x₀ : E} (hne_ctrl : (ctrlSet x₀).Nonempty)
    (hext : ∀ u₀ ∈ ctrlSet x₀, ∃ (x : ℝ → E) (u : ℝ → U) (δ : ℝ), 0 < δ ∧
      IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u ∧ (∀ t ∈ Icc 0 δ, u t = u₀) ∧
      ContinuousAt (fun y ↦ F y u₀) x₀ ∧ ContinuousAt (fun y ↦ C y u₀) x₀)
    (hb : BddBelow { v | ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u ∧
      v = ctsCost C lam x u })
    (hF_bd : ∃ r₀ > 0, ∃ M_F : ℝ, ∀ y, ‖y - x₀‖ < r₀ → ∀ w ∈ ctrlSet y, ‖F y w‖ ≤ M_F)
    (hC_bd : ∃ M_C : ℝ, ∀ w ∈ ctrlSet x₀, |C x₀ w| ≤ M_C)
    (hFC_cont : ∀ η > 0, ∃ r > 0, ∀ y, ‖y - x₀‖ < r → ∀ w ∈ ctrlSet y,
      ∃ w₀ ∈ ctrlSet x₀, ‖F y w - F x₀ w₀‖ ≤ η ∧ |C y w - C x₀ w₀| ≤ η)
    {g : E} (hgrad : HasGradientAt (ctsValueFun F C ctrlSet lam) g x₀) :
    lam * ctsValueFun F C ctrlSet lam x₀ +
      sSup { r | ∃ u ∈ ctrlSet x₀, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u } = 0 := by
  obtain ⟨u₀, hu₀⟩ := hne_ctrl; obtain ⟨x, u, _, _, hfin, _⟩ := hext u₀ hu₀
  exact le_antisymm
    (hjb_sub_sup_of_hasGradientAt_ctsValueFun ⟨u₀, hu₀⟩ hext hb hgrad)
    (hjb_sup_of_hasGradientAt_ctsValueFun ⟨x, u, hfin⟩ hb hF_bd hC_bd hFC_cont hgrad)

/-- **Viscosity HJB subsolution property** of `ctsValueFun` via `TauCeti.PDE.TouchesFromAboveOn`. -/
theorem isViscosityHJSubsol_ctsValueFun {F : E → U → E} {C : E → U → ℝ} {ctrlSet : E → Set U}
    {lam : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {x₀ : E} {φ : E → ℝ} {g : E}
    (htouch : TauCeti.PDE.TouchesFromAboveOn Ω (ctsValueFun F C ctrlSet lam) φ x₀)
    (hφ : HasGradientAt φ g x₀) {x : ℝ → E} {u : ℝ → U} {u₀ : U} {δ : ℝ} (hδ : 0 < δ)
    (hfin : IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u)
    (hu_const : ∀ t ∈ Icc 0 δ, u t = u₀) (hF_cont : ContinuousAt (fun y ↦ F y u₀) x₀)
    (hC_cont : ContinuousAt (fun y ↦ C y u₀) x₀)
    (hb : BddBelow { v | ∃ x' u', IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x' u' ∧
      v = ctsCost C lam x' u' }) :
    lam * ctsValueFun F C ctrlSet lam x₀ - ⟪g, F x₀ u₀⟫_ℝ - C x₀ u₀ ≤ 0 := by
  rw [TauCeti.PDE.touchesFromAboveOn_iff, nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds htouch.1)] at htouch
  exact hjb_sub_test_ineq hδ hfin hu_const hF_cont hC_cont hb hφ htouch.2.1 htouch.2.2

/-- **Viscosity HJB supersolution property** of `ctsValueFun` via
`TauCeti.PDE.TouchesFromBelowOn`. -/
theorem isViscosityHJSupersol_ctsValueFun {F : E → U → E} {C : E → U → ℝ} {ctrlSet : E → Set U}
    {lam : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {x₀ : E} {φ : E → ℝ} {g : E}
    (htouch : TauCeti.PDE.TouchesFromBelowOn Ω (ctsValueFun F C ctrlSet lam) φ x₀)
    (hφ : HasGradientAt φ g x₀)
    (hne : ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u)
    (hb : BddBelow { v | ∃ x u, IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u ∧
      v = ctsCost C lam x u })
    (hF_bd : ∃ r₀ > 0, ∃ M_F : ℝ, ∀ y, ‖y - x₀‖ < r₀ → ∀ w ∈ ctrlSet y, ‖F y w‖ ≤ M_F)
    (hC_bd : ∃ M_C : ℝ, ∀ w ∈ ctrlSet x₀, |C x₀ w| ≤ M_C)
    (hFC_cont : ∀ η > 0, ∃ r > 0, ∀ y, ‖y - x₀‖ < r → ∀ w ∈ ctrlSet y,
      ∃ w₀ ∈ ctrlSet x₀, ‖F y w - F x₀ w₀‖ ≤ η ∧ |C y w - C x₀ w₀| ≤ η) :
    0 ≤ lam * ctsValueFun F C ctrlSet lam x₀ +
      sSup { r | ∃ u ∈ ctrlSet x₀, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u } := by
  rw [TauCeti.PDE.touchesFromBelowOn_iff, nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds htouch.1)] at htouch
  exact hjb_sup_test_ineq hne hb hF_bd hC_bd hFC_cont hφ htouch.2.1 htouch.2.2

end HJBEq

/-! ### Feedback verification theorem -/

section Verification

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma ac_of_integral {g : ℝ → E} {x : ℝ → E} {x₀ : E} {T : ℝ} (hT : 0 ≤ T)
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable g volume 0 t ∧ x t = x₀ + ∫ s in (0 : ℝ)..t, g s) :
    AbsolutelyContinuousOnInterval x 0 T := by
  have hiT := (hint T hT).1
  have hA_ac := hiT.norm.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp [hT])
  let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ‖g s‖
  refine squeeze_zero' (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) ?_ hA_ac
  rw [eventually_inf_principal]; filter_upwards with E_seq hE
  refine Finset.sum_le_sum fun i hi ↦ ?_
  obtain ⟨h1, h2⟩ := hE.1 i hi; rw [uIcc_of_le hT] at h1 h2
  have heq : x (E_seq.2 i).1 - x (E_seq.2 i).2 = ∫ s in (E_seq.2 i).2..(E_seq.2 i).1, g s := by
    rw [(hint _ h1.1).2, (hint _ h2.1).2, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hint _ h1.1).1 (hint _ h2.1).1]
  rw [dist_eq_norm, heq, Real.dist_eq,
    show A (E_seq.2 i).1 - A (E_seq.2 i).2 = ∫ s in (E_seq.2 i).2..(E_seq.2 i).1, ‖g s‖ from
      intervalIntegral.integral_interval_sub_left (hint _ h1.1).1.norm (hint _ h2.1).1.norm]
  rcases le_total (E_seq.2 i).2 (E_seq.2 i).1 with hba | hab
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hba fun _ _ ↦ norm_nonneg _)]
    exact intervalIntegral.norm_integral_le_integral_norm hba
  · rw [intervalIntegral.integral_symm, norm_neg,
      intervalIntegral.integral_symm (a := (E_seq.2 i).1), abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)]
    exact intervalIntegral.norm_integral_le_integral_norm hab

private lemma ac_comp_of_continuous_gradient [CompleteSpace E] {W : E → ℝ} {gW : E → E}
    (hW : ∀ y, HasGradientAt W (gW y) y) (hgW : Continuous gW) {x : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hx_ac : AbsolutelyContinuousOnInterval x 0 T) :
    AbsolutelyContinuousOnInterval (W ∘ x) 0 T := by
  have hx_cont : ContinuousOn x (Icc 0 T) := by rw [← uIcc_of_le hT]; exact hx_ac.continuousOn
  have hK_cpt : IsCompact (x '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hx_cont
  have hloc : ∀ z ∈ x '' Icc 0 T, ∃ r > 0, ∀ y ∈ Metric.ball z r, ‖gW y‖ ≤ ‖gW z‖ + 1 := by
    intro z _
    obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp (hgW.continuousAt (x := z)) 1 zero_lt_one
    refine ⟨r, hr0, fun y hy ↦ ?_⟩
    have htri : ‖gW y‖ ≤ ‖gW y - gW z‖ + ‖gW z‖ := by
      simpa [sub_add_cancel] using norm_add_le (gW y - gW z) (gW z)
    linarith [show ‖gW y - gW z‖ < 1 by simpa [dist_eq_norm] using hr hy]
  choose rad hrad_pos hrad_bd using hloc
  obtain ⟨S₀, hS₀_cov⟩ := hK_cpt.elim_finite_subcover
    (fun z : x '' Icc 0 T ↦ Metric.ball z.val (rad z.val z.property / 2))
    (fun _ ↦ Metric.isOpen_ball) (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩,
      Metric.mem_ball_self (half_pos (hrad_pos y hy))⟩)
  have hS₀_ne : S₀.Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty.mp hE] at hS₀_cov
    have hm := hS₀_cov (a := x 0) ⟨0, ⟨le_rfl, hT⟩, rfl⟩; simp at hm
  let r₀ : ℝ := S₀.inf' hS₀_ne (fun z ↦ rad z.val z.property / 2)
  have hr₀ : 0 < r₀ :=
      (Finset.lt_inf'_iff hS₀_ne).mpr fun z _ ↦ half_pos (hrad_pos z.val z.property)
  let L_W : ℝ := S₀.sup' hS₀_ne (fun z ↦ ‖gW z.val‖ + 1)
  have hL_W0 : 0 ≤ L_W := by
    obtain ⟨z, hz⟩ := hS₀_ne
    exact le_trans (by positivity) (Finset.le_sup' (fun z : x '' Icc 0 T ↦ ‖gW z.val‖ + 1) hz)
  have hloc_lip : ∀ y₁ ∈ x '' Icc 0 T, ∀ y₂, ‖y₂ - y₁‖ < r₀ →
      |W y₁ - W y₂| ≤ L_W * ‖y₁ - y₂‖ := fun y₁ hy₁ y₂ hy₂ ↦ by
    obtain ⟨z, hz, hy₁_ball⟩ := Set.mem_iUnion₂.mp (hS₀_cov hy₁)
    have hy₂_in : y₂ ∈ Metric.ball z.val (rad z.val z.property) := by
      rw [Metric.mem_ball] at hy₁_ball ⊢
      calc dist y₂ z.val ≤ ‖y₂ - y₁‖ + dist y₁ z.val := by
            rw [← dist_eq_norm]; exact dist_triangle _ _ _
        _ < r₀ + rad z.val z.property / 2 := add_lt_add hy₂ hy₁_ball
        _ ≤ rad z.val z.property := by
            linarith [Finset.inf'_le (fun z : x '' Icc 0 T ↦ rad z.val z.property / 2) hz]
    have hdiff : ∀ y ∈ Metric.ball z.val (rad z.val z.property),
        HasFDerivWithinAt W (InnerProductSpace.toDual ℝ E (gW y)) (Metric.ball z.val
            (rad z.val z.property))
          y ∧ ‖InnerProductSpace.toDual ℝ E (gW y)‖ ≤ L_W := fun y hy ↦
      ⟨(hW y).hasFDerivAt.hasFDerivWithinAt, by
        rw [(InnerProductSpace.toDual ℝ E).norm_map]
        exact (hrad_bd z.val z.property y hy).trans
          (Finset.le_sup' (fun z : x '' Icc 0 T ↦ ‖gW z.val‖ + 1) hz)⟩
    have hm := (convex_ball z.val
        (rad z.val z.property)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hdiff y hy).1) (fun y hy ↦ (hdiff y hy).2) hy₂_in
      (Metric.ball_subset_ball (half_le_self (hrad_pos z.val z.property).le) hy₁_ball)
    simpa only [Real.norm_eq_abs] using hm
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hx_cont) r₀ hr₀
  rw [absolutelyContinuousOnInterval_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := (absolutelyContinuousOnInterval_iff x 0 T).mp hx_ac
    (ε / (L_W + 1)) (by positivity)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun E_seq hE₁ hE₂ ↦ ?_⟩
  have hsum_bd : ∑ i ∈ Finset.range E_seq.1, dist ((W ∘ x) (E_seq.2 i).1) ((W ∘ x) (E_seq.2 i).2) ≤
      L_W * ∑ i ∈ Finset.range E_seq.1, dist (x (E_seq.2 i).1) (x (E_seq.2 i).2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hmem := hE₁.1 i hi; rw [uIcc_of_le hT] at hmem
    have hdi := (Finset.single_le_sum (fun j _ ↦ dist_nonneg) hi).trans_lt
      (hE₂.trans_le (min_le_left _ _))
    have hdx : ‖x (E_seq.2 i).2 - x (E_seq.2 i).1‖ < r₀ := by
      rw [← dist_eq_norm, dist_comm]; exact hδ₀_spec _ hmem.1 _ hmem.2 hdi
    simpa [Function.comp_apply, Real.dist_eq, dist_eq_norm] using
      hloc_lip (x (E_seq.2 i).1) ⟨(E_seq.2 i).1, hmem.1, rfl⟩ (x (E_seq.2 i).2) hdx
  have hLW1 : L_W + 1 ≠ 0 := by positivity
  calc ∑ i ∈ Finset.range E_seq.1, dist ((W ∘ x) (E_seq.2 i).1) ((W ∘ x) (E_seq.2 i).2) ≤
        L_W * (ε / (L_W + 1)) := (mul_le_mul_of_nonneg_left
          (hδ₁_spec E_seq hE₁ (hE₂.trans_le (min_le_right _ _))).le hL_W0).trans' hsum_bd
    _ < (L_W + 1) * (ε / (L_W + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = ε := by field_simp [hLW1]

private lemma finite_horizon_verification_identity [CompleteSpace E] {F : E → U → E}
    {C : E → U → ℝ} {ctrlSet : E → Set U} {lam : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U}
    (hfin : IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u)
    {W : E → ℝ} {gW : E → E} (hW : ∀ y, HasGradientAt W (gW y) y) (hgW : Continuous gW)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * C (x t) (u t)) +
        Real.exp (-lam * T) * W (x T) - W x₀ =
      ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) *
        (C (x t) (u t) + ⟪gW (x t), F (x t) (u t)⟫_ℝ - lam * W (x t)) := by
  have hiF := (hfin.1.2.2.2 T hT).1
  have hexp_cd : ContDiffOn ℝ 1 (fun t : ℝ ↦ Real.exp (-lam * t)) (uIcc 0 T) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hG_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (-lam * t) * W (x t)) 0 T :=
    hexp_cd.absolutelyContinuousOnInterval.mul
      (ac_comp_of_continuous_gradient hW hgW hT (ac_of_integral hT hfin.1.2.2.2))
  have hae_deriv : ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
      deriv (fun t ↦ Real.exp (-lam * t) * W (x t)) t =
        Real.exp (-lam * t) * (-lam * W (x t) + ⟪gW (x t), F (x t) (u t)⟫_ℝ) := by
    filter_upwards [hiF.ae_hasDerivAt_integral] with t ht hmem
    have hmem' : t ∈ uIoc 0 T := hmem
    rw [uIoc_of_le hT] at hmem
    have hx_d : HasDerivAt x (F (x t) (u t)) t :=
      ((ht (uIoc_subset_uIcc hmem') 0 (by simp [hT])).const_add x₀).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hmem.1) fun s hs ↦ (hfin.1.2.2.2 s hs.le).2)
    have hWx_d : HasDerivAt (W ∘ x) ⟪gW (x t), F (x t) (u t)⟫_ℝ t := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        (hW (x t)).hasFDerivAt.comp_hasDerivAt t hx_d
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-lam)).exp
    have hGd := (hexp_d.mul hWx_d).deriv
    change deriv (fun t ↦ Real.exp (-lam * t) * W (x t)) t = _ at hGd
    dsimp only [Function.comp_def] at hGd; rw [hGd]; ring
  have hG_int_eq := intervalIntegral.integral_congr_ae hae_deriv
  have hiC : IntervalIntegrable (fun t ↦ Real.exp (-lam * t) * C (x t) (u t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hfin.2.mono_set fun _ hs ↦ hs.1)
  have hiG' : IntervalIntegrable
      (fun t ↦ Real.exp (-lam * t) * (-lam * W (x t) + ⟪gW (x t), F (x t) (u t)⟫_ℝ))
      volume 0 T :=
    hG_ac.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae_deriv)
  have hcon : (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * C (x t) (u t) +
        Real.exp (-lam * t) * (-lam * W (x t) + ⟪gW (x t), F (x t) (u t)⟫_ℝ)) =
      ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) *
        (C (x t) (u t) + ⟪gW (x t), F (x t) (u t)⟫_ℝ - lam * W (x t)) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  have htot : (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * C (x t) (u t)) +
      (Real.exp (-lam * T) * W (x T) - W x₀) =
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * C (x t) (u t)) +
        ∫ t in (0 : ℝ)..T,
          Real.exp (-lam * t) * (-lam * W (x t) + ⟪gW (x t), F (x t) (u t)⟫_ℝ) := by
    rw [← hG_int_eq, hG_ac.integral_deriv_eq_sub]; simp [hfin.1.1]
  rw [← intervalIntegral.integral_add hiC hiG'] at htot
  rw [← hcon]; linarith [htot]

/-- **Feedback verification theorem**: if `W` is $C^1$ (`HasGradientAt W (gW y) y` with continuous
`gW`) and satisfies `0 ≤ C y u + ⟪gW y, F y u⟫ - lam * W y` for all `y, u ∈ ctrlSet y`, and
`(x_star, u_star)` achieves equality a.e. on `(0, ∞)` with transversality
`e^{-λ T} W(x_star T) → 0`, then `ctsCost C lam x_star u_star ≤ ctsCost C lam x u` for any
transversal competitor `(x, u)`. -/
theorem isMin_ctsCost_of_hjb_feedback [CompleteSpace E] {F : E → U → E} {C : E → U → ℝ}
    {ctrlSet : E → Set U} {lam : ℝ} {x₀ : E} {W : E → ℝ} {gW : E → E}
    (hW : ∀ y, HasGradientAt W (gW y) y) (hgW : Continuous gW)
    (hHJB : ∀ y, ∀ w ∈ ctrlSet y, 0 ≤ C y w + ⟪gW y, F y w⟫_ℝ - lam * W y)
    {x_star : ℝ → E} {u_star : ℝ → U}
    (hstar : IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x_star u_star)
    (hstar_eq : ∀ᵐ t ∂volume.restrict (Ioi 0),
      C (x_star t) (u_star t) + ⟪gW (x_star t), F (x_star t) (u_star t)⟫_ℝ -
        lam * W (x_star t) = 0)
    (hstar_trans : Tendsto (fun T : ℝ ↦ Real.exp (-lam * T) * W (x_star T)) atTop (𝓝 0))
    {x : ℝ → E} {u : ℝ → U} (hcomp : IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u)
    (hcomp_trans : Tendsto (fun T : ℝ ↦ Real.exp (-lam * T) * W (x T)) atTop (𝓝 0)) :
    ctsCost C lam x_star u_star = W x₀ ∧ ctsCost C lam x_star u_star ≤ ctsCost C lam x u := by
  have hstar_fin : ∀ T, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * C (x_star t) (u_star t)) +
        Real.exp (-lam * T) * W (x_star T) = W x₀ := fun T hT ↦ by
    have hid := finite_horizon_verification_identity hstar hW hgW hT
    have hz : (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) *
        (C (x_star t) (u_star t) + ⟪gW (x_star t), F (x_star t) (u_star t)⟫_ℝ -
          lam * W (x_star t))) = 0 := by
      trans ∫ t in (0 : ℝ)..T, (0 : ℝ)
      · refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict ?_)
        rw [uIoc_of_le hT]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hstar_eq]
          with t ht; rw [ht, mul_zero]
      · simp
    linarith
  have hstar_val : ctsCost C lam x_star u_star = W x₀ := by
    rw [ctsCost_apply]
    have hconst : Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T,
        Real.exp (-lam * t) * C (x_star t) (u_star t)) + Real.exp (-lam * T) * W (x_star T))
        atTop (𝓝 (W x₀)) := tendsto_const_nhds.congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ (hstar_fin T hT).symm)
    simpa only [add_zero] using tendsto_nhds_unique
      ((intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hstar.2 tendsto_id).add hstar_trans)
      hconst
  have hcomp_fin : ∀ T, 0 ≤ T → W x₀ ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * C (x t) (u t)) +
        Real.exp (-lam * T) * W (x T) := fun T hT ↦ by
    have hid := finite_horizon_verification_identity hcomp hW hgW hT
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) *
        (C (x t) (u t) + ⟪gW (x t), F (x t) (u t)⟫_ℝ - lam * W (x t)) := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict hT ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ hs.1) hcomp.1.2.2.1]
        with t ht
      exact mul_nonneg (Real.exp_pos _).le (hHJB (x t) (u t) ht)
    linarith
  have hcomp_le : W x₀ ≤ ctsCost C lam x u := by
    rw [ctsCost_apply]
    simpa only [add_zero] using ge_of_tendsto
      ((intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hcomp.2 tendsto_id).add hcomp_trans)
      ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ hcomp_fin T hT)
  exact ⟨hstar_val, hstar_val ▸ hcomp_le⟩

end Verification

/-! ### Non-vacuity witness -/

section Witnesses

/-- Concrete 1D linear-quadratic-exponential witness: for `F x u = u`, `C x u = x^2 + u^2`,
`lam = 3 / 2`, `W x = (1 / 2) * x^2`, `x_star t = x₀ * exp (-t / 2)`,
`u_star t = -(x₀ / 2) * exp (-t / 2)`: `W` solves the HJB PDE, `(x_star, u_star)` is
finite-admissible with `ctsCost = W x₀`, and minimizes `ctsCost` over all transversal competitors.
-/
theorem quadratic1D_hjb_and_verification_witness (x₀ : ℝ) :
    let F : ℝ → ℝ → ℝ := fun _ u ↦ u
    let C : ℝ → ℝ → ℝ := fun x u ↦ x ^ 2 + u ^ 2
    let ctrlSet : ℝ → Set ℝ := fun _ ↦ Set.univ
    let lam : ℝ := 3 / 2
    let W : ℝ → ℝ := fun x ↦ (1 / 2) * x ^ 2
    let x_star : ℝ → ℝ := fun t ↦ x₀ * Real.exp (-t / 2)
    let u_star : ℝ → ℝ := fun t ↦ -(x₀ / 2) * Real.exp (-t / 2)
    (∀ y, HasGradientAt W y y) ∧
    (∀ y, lam * W y + sSup { r : ℝ | ∃ u ∈ ctrlSet y, r = -⟪y, F y u⟫_ℝ - C y u } = 0) ∧
    IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x_star u_star ∧
    ctsCost C lam x_star u_star = W x₀ ∧
    (∀ (x u : ℝ → ℝ), IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u →
      Tendsto (fun T : ℝ ↦ Real.exp (-lam * T) * W (x T)) atTop (𝓝 0) →
      ctsCost C lam x_star u_star ≤ ctsCost C lam x u) := by
  intro F C ctrlSet lam W x_star u_star
  have hW : ∀ y : ℝ, HasGradientAt W y y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd : HasDerivAt W y y := by
      simpa [W] using (hasDerivAt_pow 2 y).const_mul (1 / 2 : ℝ)
    exact hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun z ↦ by
      simp [InnerProductSpace.toDual_apply_apply, mul_comm])
  have hHJB : ∀ y : ℝ, lam * W y +
      sSup { r : ℝ | ∃ u ∈ ctrlSet y, r = -⟪y, F y u⟫_ℝ - C y u } = 0 := fun y ↦ by
    have hset_le : ∀ u : ℝ, -⟪y, F y u⟫_ℝ - C y u ≤ -(lam * W y) := fun u ↦ by
      simp only [F, C, W, lam, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (u + y / 2)]
    have hsup : sSup { r : ℝ | ∃ u ∈ ctrlSet y, r = -⟪y, F y u⟫_ℝ - C y u } = -(lam * W y) :=
      le_antisymm (csSup_le ⟨_, 0, mem_univ _, rfl⟩ fun _ ⟨u, _, hr⟩ ↦ hr ▸ hset_le u)
        (le_csSup ⟨-(lam * W y), fun _ ⟨u, _, hr⟩ ↦ hr ▸ hset_le u⟩
          ⟨-(y / 2), mem_univ _, by simp [F, C, W, lam]; ring⟩)
    linarith
  have hadm_star : IsAdmissibleCtsCtrl F ctrlSet x₀ x_star u_star := by
    refine ⟨by simp [x_star], (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_neg).div_const 2))).continuousOn, Eventually.of_forall fun _ ↦ mem_univ _,
      fun t ht ↦ ?_⟩
    have hi : IntervalIntegrable u_star volume 0 t :=
      (continuous_const.mul
        (Real.continuous_exp.comp ((continuous_neg).div_const 2))).intervalIntegrable 0 t
    refine ⟨hi, ?_⟩
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt x_star (u_star s) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ -r / 2) (-1 / 2) s := by
        simpa using (hasDerivAt_id s).neg.div_const 2
      refine (h1.exp.const_mul x₀).congr_deriv (by dsimp only [u_star]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi
    simp only [x_star, neg_zero, zero_div, Real.exp_zero, mul_one] at hftc
    dsimp only [x_star]; linarith
  have hfin_star : IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x_star u_star := by
    refine ⟨hadm_star, ?_⟩
    have heq : (fun t : ℝ ↦ Real.exp (-lam * t) * C (x_star t) (u_star t)) =
        fun t : ℝ ↦ ((5 / 4 : ℝ) * x₀ ^ 2) * Real.exp (-(5 / 2 : ℝ) * t) := by
      ext t
      have hadd : Real.exp (-lam * t) * (Real.exp (-t / 2)) ^ 2 = Real.exp (-(5 / 2 : ℝ) * t) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; simp only [lam]; ring
      dsimp only [C, x_star, u_star]
      calc Real.exp (-lam * t) *
              ((x₀ * Real.exp (-t / 2)) ^ 2 + (-(x₀ / 2) * Real.exp (-t / 2)) ^ 2)
          = ((5 / 4 : ℝ) * x₀ ^ 2) * (Real.exp (-lam * t) * (Real.exp (-t / 2)) ^ 2) := by ring
        _ = ((5 / 4 : ℝ) * x₀ ^ 2) * Real.exp (-(5 / 2 : ℝ) * t) := by rw [hadd]
    rw [heq]; exact (integrableOn_exp_mul_Ioi (by norm_num : -(5 / 2 : ℝ) < 0) 0).const_mul _
  have hstar_trans : Tendsto (fun T : ℝ ↦ Real.exp (-lam * T) * W (x_star T)) atTop (𝓝 0) := by
    have heq : (fun T : ℝ ↦ Real.exp (-lam * T) * W (x_star T)) =
        fun T : ℝ ↦ ((1 / 2 : ℝ) * x₀ ^ 2) * Real.exp (-(5 / 2 : ℝ) * T) := by
      ext T
      have hadd : Real.exp (-lam * T) * (Real.exp (-T / 2)) ^ 2 = Real.exp (-(5 / 2 : ℝ) * T) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; simp only [lam]; ring
      dsimp only [W, x_star]
      calc Real.exp (-lam * T) * ((1 / 2) * (x₀ * Real.exp (-T / 2)) ^ 2)
          = ((1 / 2 : ℝ) * x₀ ^ 2) * (Real.exp (-lam * T) * (Real.exp (-T / 2)) ^ 2) := by ring
        _ = ((1 / 2 : ℝ) * x₀ ^ 2) * Real.exp (-(5 / 2 : ℝ) * T) := by rw [hadd]
    rw [heq]
    have htend : Tendsto (fun T : ℝ ↦ Real.exp (-(5 / 2 : ℝ) * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by norm_num) tendsto_id)
    simpa only [mul_zero] using htend.const_mul ((1 / 2 : ℝ) * x₀ ^ 2)
  have hver : ∀ (x u : ℝ → ℝ), IsFiniteAdmissibleCtsCtrl F C ctrlSet lam x₀ x u →
      Tendsto (fun T : ℝ ↦ Real.exp (-lam * T) * W (x T)) atTop (𝓝 0) →
      ctsCost C lam x_star u_star = W x₀ ∧ ctsCost C lam x_star u_star ≤ ctsCost C lam x u :=
    fun x u hcomp hcomp_t ↦ isMin_ctsCost_of_hjb_feedback (E := ℝ) (U := ℝ) hW continuous_id
      (fun y w _ ↦ by
        simp only [F, C, W, lam, RCLike.inner_apply, conj_trivial]
        nlinarith [sq_nonneg (w + y / 2)])
      hfin_star
      (Eventually.of_forall fun t ↦ by
        simp only [F, C, W, lam, x_star, u_star, RCLike.inner_apply, conj_trivial]; ring)
      hstar_trans hcomp hcomp_t
  obtain ⟨hc_eq, _⟩ := hver x_star u_star hfin_star hstar_trans
  exact ⟨hW, hHJB, hfin_star, hc_eq, fun x u hcomp hcomp_t ↦ (hver x u hcomp hcomp_t).2⟩

end Witnesses

end Dynamics
