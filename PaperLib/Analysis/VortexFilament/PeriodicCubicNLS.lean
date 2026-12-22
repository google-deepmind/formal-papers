module

public import PaperLib.Analysis.VortexFilament.PeriodicCurve
public import PaperLib.Analysis.VortexFilament.PeriodicSchrodingerGroup
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Sobolev.Circle.Basic

import PaperLib.Analysis.VortexFilament.PeriodicSobolevTools
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Global $H^4$ Well-Posedness and Uniform $H^2$ Approximation for Periodic 1D Cubic NLS

Global classical $H^4(\mathbb{T}_L; \mathbb{C})$ well-posedness and uniform $H^2$ approximation by
global classical $H^4$ solutions for the one-dimensional periodic focusing cubic nonlinear
Schr\"odinger equation
$$u_t = \mathrm{i} \partial_s^2 u + \frac{\mathrm{i}}{2} |u|^2 u$$
on $\mathbb{T}_L$ ($L > 0$). All results are proved under standard Lean axioms.

## Main declarations

- **Classical solution predicate**:
  `VortexFilament.IsPeriodicCubicNLSClassicalSolution`,
  `VortexFilament.isPeriodicCubicNLSClassicalSolution_def`,
  `VortexFilament.isPeriodicCubicNLSClassicalSolution_iff`.
- **Global classical $H^4$ existence**:
  `VortexFilament.exists_periodicCubicNLS_classical`.
- **Global $H^2$ solution via uniform $H^4$ approximation**:
  `VortexFilament.exists_periodicCubicNLS_h2_approx`.
-/

public section

namespace VortexFilament

open Complex Filter Real TauCeti TauCeti.CircleSobolev

open scoped Topology

/-! ### 1. Classical Solution Predicate and Duhamel Formulation -/

section Definitions

/-- Global classical $H^4(\mathbb{T}_L; \mathbb{C})$ solution predicate for the periodic focusing
cubic nonlinear Schr\"odinger equation
$u_t = \mathrm{i} \partial_s^2 u + \frac{\mathrm{i}}{2} |u|^2 u$ with initial datum $u_0$. -/
def IsPeriodicCubicNLSClassicalSolution (L : ℝ) [Fact (0 < L)]
    (u : ℝ → CircleSobolev 4 ℂ) (u₀ : CircleSobolev 4 ℂ) : Prop :=
  u 0 = u₀ ∧
    Continuous u ∧
    ∀ t : ℝ, HasDerivAt
      (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u τ))
      (Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u t) +
        cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u t)))
      t

theorem isPeriodicCubicNLSClassicalSolution_def (L : ℝ) [Fact (0 < L)]
    (u : ℝ → CircleSobolev 4 ℂ) (u₀ : CircleSobolev 4 ℂ) :
    IsPeriodicCubicNLSClassicalSolution L u u₀ ↔
      u 0 = u₀ ∧
        Continuous u ∧
        ∀ t : ℝ, HasDerivAt
          (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u τ))
          (Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u t) +
            cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
              (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u t)))
          t :=
  Iff.rfl

@[simp] theorem isPeriodicCubicNLSClassicalSolution_iff (L : ℝ) [Fact (0 < L)]
    (u : ℝ → CircleSobolev 4 ℂ) (u₀ : CircleSobolev 4 ℂ) :
    IsPeriodicCubicNLSClassicalSolution L u u₀ ↔
      u 0 = u₀ ∧
        Continuous u ∧
        ∀ t : ℝ, HasDerivAt
          (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u τ))
          (Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u t) +
            cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
              (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u t)))
          t :=
  Iff.rfl

end Definitions

section DuhamelCore

/-- Internal Duhamel mild solution predicate on $[0, T]$ in $H^s(\mathbb{T}_L; \mathbb{C})$, written
with $S(t)$ factored outside the Bochner integral. -/
private def IsDuhamelSolution (L : ℝ) {s : ℝ} (hs : 1 / 2 < s) (T : ℝ)
    (u : ℝ → CircleSobolev s ℂ) (u₀ : CircleSobolev s ℂ) : Prop :=
  ContinuousOn u (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T,
      u t = schrodingerGroup L s t
        (u₀ + ∫ τ in (0 : ℝ)..t, schrodingerGroup L s (-τ) (cubicNLSRHS hs (u τ)))

private lemma continuousOn_duhamelIntegrand (L : ℝ) {s : ℝ} (hs : 1 / 2 < s)
    {T : ℝ} {u : ℝ → CircleSobolev s ℂ} (hu : ContinuousOn u (Set.Icc 0 T)) :
    ContinuousOn (fun τ ↦ schrodingerGroup L s (-τ) (cubicNLSRHS hs (u τ))) (Set.Icc 0 T) :=
  (continuous_schrodingerGroup L s).comp_continuousOn
    (continuous_neg.continuousOn.prodMk ((continuous_cubicNLSRHS hs).comp_continuousOn hu))

private lemma intervalIntegrable_duhamelIntegrand (L : ℝ) {s : ℝ} (hs : 1 / 2 < s)
    {T : ℝ} {u : ℝ → CircleSobolev s ℂ} (hu : ContinuousOn u (Set.Icc 0 T))
    {a b : ℝ} (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun τ ↦ schrodingerGroup L s (-τ) (cubicNLSRHS hs (u τ)))
      MeasureTheory.volume a b :=
  ((continuousOn_duhamelIntegrand L hs hu).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma continuousOn_duhamelMap (L : ℝ) {s : ℝ} (hs : 1 / 2 < s)
    {T : ℝ} (hT : 0 ≤ T) (u₀ : CircleSobolev s ℂ) {u : ℝ → CircleSobolev s ℂ}
    (hu : ContinuousOn u (Set.Icc 0 T)) :
    ContinuousOn
      (fun t ↦ schrodingerGroup L s t
        (u₀ + ∫ τ in (0 : ℝ)..t, schrodingerGroup L s (-τ) (cubicNLSRHS hs (u τ))))
      (Set.Icc 0 T) := by
  have hint : MeasureTheory.IntegrableOn
      (fun τ ↦ schrodingerGroup L s (-τ) (cubicNLSRHS hs (u τ)))
      (Set.uIcc 0 T) MeasureTheory.volume := by
    rw [Set.uIcc_of_le hT]; exact (continuousOn_duhamelIntegrand L hs hu).integrableOn_Icc
  have hprim : ContinuousOn
      (fun t ↦ ∫ τ in (0 : ℝ)..t, schrodingerGroup L s (-τ) (cubicNLSRHS hs (u τ)))
      (Set.Icc 0 T) := by
    simpa [Set.uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := T) hint
  exact (continuous_schrodingerGroup L s).comp_continuousOn
    (continuousOn_id.prodMk (continuousOn_const.add hprim))

private lemma isDuhamelSolution_at_zero {L : ℝ} {s : ℝ} {hs : 1 / 2 < s}
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → CircleSobolev s ℂ} {u₀ : CircleSobolev s ℂ}
    (h : IsDuhamelSolution L hs T u u₀) : u 0 = u₀ := by
  simpa using h.2 0 ⟨le_rfl, hT⟩

private lemma isDuhamelSolution_mono {L : ℝ} {s : ℝ} {hs : 1 / 2 < s}
    {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) {u : ℝ → CircleSobolev s ℂ} {u₀ : CircleSobolev s ℂ}
    (h : IsDuhamelSolution L hs T₂ u u₀) : IsDuhamelSolution L hs T₁ u u₀ :=
  ⟨h.1.mono (Set.Icc_subset_Icc_right hT), fun t ht ↦ h.2 t (Set.Icc_subset_Icc_right hT ht)⟩

private lemma isDuhamelSolution_inclusion {L : ℝ} {s t : ℝ}
    (ht : 1 / 2 < t) (hle : t ≤ s) {T : ℝ} {u : ℝ → CircleSobolev s ℂ}
    {u₀ : CircleSobolev s ℂ} (h : IsDuhamelSolution L (ht.trans_le hle) T u u₀) :
    IsDuhamelSolution L ht T (fun τ ↦ CircleSobolev.inclusion hle (u τ))
      (CircleSobolev.inclusion hle u₀) := by
  refine ⟨(CircleSobolev.inclusion hle).continuous.comp_continuousOn h.1, fun τ hτ ↦ ?_⟩
  dsimp only
  rw [h.2 τ hτ, inclusion_schrodingerGroup, map_add]
  congr 2
  have hint := intervalIntegrable_duhamelIntegrand L (ht.trans_le hle) h.1
    ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ
  have hcomm := ((CircleSobolev.inclusion hle).restrictScalars ℝ).intervalIntegral_comp_comm hint
  change ((CircleSobolev.inclusion hle).restrictScalars ℝ) _ = _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  change CircleSobolev.inclusion hle _ = _
  rw [inclusion_schrodingerGroup, cubicNLSRHS_inclusion ht hle]

/-- Difference Gr\"onwall bound for two Duhamel solutions on $[0, T]$ bounded in $H^s$ by $R$. -/
private lemma duhamel_diff_le {L : ℝ} {s : ℝ} {hs : 1 / 2 < s}
    {T R : ℝ} (hR : 0 ≤ R) {u v : ℝ → CircleSobolev s ℂ} {u₀ v₀ : CircleSobolev s ℂ}
    (hu : IsDuhamelSolution L hs T u u₀) (hv : IsDuhamelSolution L hs T v v₀)
    (huR : ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ R) (hvR : ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ R)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖u t - v t‖ ≤ ‖u₀ - v₀‖ * Real.exp ((3 / 2 * mulConst s ^ 2 * R ^ 2) * t) := by
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  let M : ℝ := 3 / 2 * mulConst s ^ 2 * R ^ 2
  refine volterra_le_exp (T := T) (M := M) (A := ‖u₀ - v₀‖) (by positivity)
    (u := fun τ ↦ ‖u τ - v τ‖) (hu.1.sub hv.1).norm (fun x hx ↦ ?_) ht
  have hint_u := intervalIntegrable_duhamelIntegrand L hs hu.1 ⟨le_rfl, hT0⟩ hx
  have hint_v := intervalIntegrable_duhamelIntegrand L hs hv.1 ⟨le_rfl, hT0⟩ hx
  have hsub : u x - v x = schrodingerGroup L s x
      ((u₀ - v₀) + ∫ τ in (0 : ℝ)..x,
        schrodingerGroup L s (-τ) (cubicNLSRHS hs (u τ) - cubicNLSRHS hs (v τ))) := by
    rw [hu.2 x hx, hv.2 x hx, ← map_sub]
    congr 1
    rw [add_sub_add_comm, ← intervalIntegral.integral_sub hint_u hint_v]
    congr 1
    exact intervalIntegral.integral_congr fun τ _ ↦ (map_sub _ _ _).symm
  rw [hsub, LinearIsometryEquiv.norm_map]
  have hint_norm : IntervalIntegrable (fun τ ↦ ‖u τ - v τ‖) MeasureTheory.volume 0 x :=
    ((hu.1.sub hv.1).norm.mono (Set.uIcc_subset_Icc ⟨le_rfl, hT0⟩ hx)).intervalIntegrable
  have hbd : ‖∫ τ in (0 : ℝ)..x,
        schrodingerGroup L s (-τ) (cubicNLSRHS hs (u τ) - cubicNLSRHS hs (v τ))‖ ≤
      M * ∫ τ in (0 : ℝ)..x, ‖u τ - v τ‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hx.1 ?_ (hint_norm.const_mul M)
    refine Filter.Eventually.of_forall fun τ hτ ↦ ?_
    have hτ' : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.trans hx.2⟩
    rw [LinearIsometryEquiv.norm_map]
    have hmc : 0 ≤ mulConst s := by linarith [one_le_mulConst (s := s)]
    have hquad : ‖u τ‖ ^ 2 + ‖u τ‖ * ‖v τ‖ + ‖v τ‖ ^ 2 ≤ 3 * R ^ 2 := by
      nlinarith [huR τ hτ', hvR τ hτ', norm_nonneg (u τ), norm_nonneg (v τ)]
    calc ‖cubicNLSRHS hs (u τ) - cubicNLSRHS hs (v τ)‖
        ≤ (1 / 2) * mulConst s ^ 2 * (‖u τ‖ ^ 2 + ‖u τ‖ * ‖v τ‖ + ‖v τ‖ ^ 2) * ‖u τ - v τ‖ :=
          norm_cubicNLSRHS_sub_le hs (u τ) (v τ)
      _ ≤ (1 / 2) * mulConst s ^ 2 * (3 * R ^ 2) * ‖u τ - v τ‖ := by gcongr
      _ = M * ‖u τ - v τ‖ := by simp only [M]; ring
  have htri := norm_add_le (u₀ - v₀)
    (∫ τ in (0 : ℝ)..x, schrodingerGroup L s (-τ) (cubicNLSRHS hs (u τ) - cubicNLSRHS hs (v τ)))
  linarith

/-- Uniqueness of Duhamel solutions on $[0, T]$. -/
private lemma duhamel_eq_on_Icc {L : ℝ} {s : ℝ} {hs : 1 / 2 < s}
    {T : ℝ} {u v : ℝ → CircleSobolev s ℂ} {u₀ : CircleSobolev s ℂ}
    (hu : IsDuhamelSolution L hs T u u₀) (hv : IsDuhamelSolution L hs T v u₀)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : u t = v t := by
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.1
  have hle := duhamel_diff_le (R := max (max R₁ R₂) 0) (le_max_right _ _) hu hv
    (fun x hx ↦ (hR₁ x hx).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (fun x hx ↦ (hR₂ x hx).trans ((le_max_right _ _).trans (le_max_left _ _))) ht
  rw [sub_self, norm_zero, zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Concatenation of two Duhamel solutions on $[0, T_1]$ and $[0, T_2]$. -/
private lemma duhamel_concat {L : ℝ} {s : ℝ} {hs : 1 / 2 < s}
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {u v : ℝ → CircleSobolev s ℂ} {u₀ : CircleSobolev s ℂ}
    (hu : IsDuhamelSolution L hs T₁ u u₀) (hv : IsDuhamelSolution L hs T₂ v (u T₁)) :
    IsDuhamelSolution L hs (T₁ + T₂) (fun t ↦ if t ≤ T₁ then u t else v (t - T₁)) u₀ := by
  let w : ℝ → CircleSobolev s ℂ := fun t ↦ if t ≤ T₁ then u t else v (t - T₁)
  have hv0 : v 0 = u T₁ := isDuhamelSolution_at_zero hT₂ hv
  have hwL : ∀ t ∈ Set.Icc 0 T₁, w t = u t := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
  have hwR : ∀ t ∈ Set.Icc T₁ (T₁ + T₂), w t = v (t - T₁) := fun t ht ↦ by
    by_cases hle : t ≤ T₁
    · obtain rfl : t = T₁ := le_antisymm hle ht.1; simp [w, hv0]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hle
  have hw_cont : ContinuousOn w (Set.Icc 0 (T₁ + T₂)) := by
    have hunion : Set.Icc 0 (T₁ + T₂) = Set.Icc 0 T₁ ∪ Set.Icc T₁ (T₁ + T₂) := by
      ext x; simp only [Set.mem_Icc, Set.mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ (le_total x T₁).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩),
        fun h ↦ h.elim (fun ⟨a, b⟩ ↦ ⟨a, by linarith⟩) (fun ⟨a, b⟩ ↦ ⟨by linarith, b⟩)⟩
    rw [hunion]
    exact ContinuousOn.union_of_isClosed (hu.1.congr hwL)
      ((hv.1.comp (continuous_sub_right T₁).continuousOn fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr hwR) isClosed_Icc isClosed_Icc
  refine ⟨hw_cont, fun t ht ↦ ?_⟩
  change w t = schrodingerGroup L s t
    (u₀ + ∫ τ in (0 : ℝ)..t, schrodingerGroup L s (-τ) (cubicNLSRHS hs (w τ)))
  rcases le_total t T₁ with hle | hle
  · rw [hwL t ⟨ht.1, hle⟩, hu.2 t ⟨ht.1, hle⟩]
    congr 2
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hτ; rw [hwL τ ⟨hτ.1, hτ.2.trans hle⟩]
  · have hsub_mem : t - T₁ ∈ Set.Icc 0 T₂ := ⟨by linarith, by linarith [ht.2]⟩
    have hcomm :=
      ((schrodingerGroup L s (-T₁)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
        ℝ).intervalIntegral_comp_comm
        (intervalIntegrable_duhamelIntegrand L hs hv.1 ⟨le_rfl, hT₂⟩ hsub_mem)
    have hS_split : schrodingerGroup L s (t - T₁)
        (u T₁ + ∫ σ in (0 : ℝ)..(t - T₁), schrodingerGroup L s (-σ) (cubicNLSRHS hs (v σ))) =
        schrodingerGroup L s t
          (schrodingerGroup L s (-T₁) (u T₁) +
            ∫ σ in (0 : ℝ)..(t - T₁),
              schrodingerGroup L s (-(σ + T₁)) (cubicNLSRHS hs (v σ))) := by
      rw [show t - T₁ = t + -T₁ from sub_eq_add_neg t T₁, schrodingerGroup_add, map_add]
      congr 2
      have hcomm' : ((schrodingerGroup L s (-T₁)).toContinuousLinearEquiv.toContinuousLinearMap
          |>.restrictScalars ℝ)
            (∫ σ in (0 : ℝ)..(t + -T₁), schrodingerGroup L s (-σ) (cubicNLSRHS hs (v σ))) =
          ∫ σ in (0 : ℝ)..(t + -T₁),
            schrodingerGroup L s (-T₁) (schrodingerGroup L s (-σ) (cubicNLSRHS hs (v σ))) := by
        simpa [sub_eq_add_neg] using hcomm.symm
      rw [show schrodingerGroup L s (-T₁)
          (∫ σ in (0 : ℝ)..(t + -T₁), schrodingerGroup L s (-σ) (cubicNLSRHS hs (v σ))) =
          ((schrodingerGroup L s (-T₁)).toContinuousLinearEquiv.toContinuousLinearMap
            |>.restrictScalars ℝ)
            (∫ σ in (0 : ℝ)..(t + -T₁), schrodingerGroup L s (-σ) (cubicNLSRHS hs (v σ))) from rfl,
        hcomm']
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      rw [← schrodingerGroup_add]; congr 2; ring
    have hinv : schrodingerGroup L s (-T₁) (u T₁) =
        u₀ + ∫ τ in (0 : ℝ)..T₁, schrodingerGroup L s (-τ) (cubicNLSRHS hs (u τ)) := by
      rw [hu.2 T₁ ⟨hT₁, le_rfl⟩, ← schrodingerGroup_add, neg_add_cancel, schrodingerGroup_zero]
    have hshift : (∫ σ in (0 : ℝ)..(t - T₁),
          schrodingerGroup L s (-(σ + T₁)) (cubicNLSRHS hs (v σ))) =
        ∫ τ in T₁..t, schrodingerGroup L s (-τ) (cubicNLSRHS hs (w τ)) := by
      have h1 := intervalIntegral.integral_comp_add_right
        (f := fun τ ↦ schrodingerGroup L s (-τ) (cubicNLSRHS hs (v (τ - T₁))))
        (a := (0 : ℝ)) (b := t - T₁) T₁
      simp only [zero_add, sub_add_cancel] at h1
      have h2 : (∫ σ in (0 : ℝ)..(t - T₁),
            schrodingerGroup L s (-(σ + T₁)) (cubicNLSRHS hs (v σ))) =
          ∫ σ in (0 : ℝ)..(t - T₁),
            schrodingerGroup L s (-(σ + T₁)) (cubicNLSRHS hs (v (σ + T₁ - T₁))) :=
        intervalIntegral.integral_congr fun σ _ ↦ by rw [add_sub_cancel_right]
      rw [h2, h1]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hle] at hτ; rw [hwR τ ⟨hτ.1, hτ.2.trans ht.2⟩]
    have hu_to_w : (∫ τ in (0 : ℝ)..T₁, schrodingerGroup L s (-τ) (cubicNLSRHS hs (u τ))) =
        ∫ τ in (0 : ℝ)..T₁, schrodingerGroup L s (-τ) (cubicNLSRHS hs (w τ)) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hT₁] at hτ; rw [hwL τ hτ]
    rw [hwR t ⟨hle, ht.2⟩, hv.2 (t - T₁) hsub_mem, hS_split, hinv, hu_to_w, hshift, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_duhamelIntegrand L hs hw_cont ⟨le_rfl, by linarith⟩ ⟨hT₁, by linarith⟩)
        (intervalIntegrable_duhamelIntegrand L hs hw_cont ⟨hT₁, by linarith⟩ ht)]

end DuhamelCore

/-! ### 2. Local Contraction Mapping in $H^4(\mathbb{T}_L; \mathbb{C})$ -/

section LocalExistence

private noncomputable def localStep (R : ℝ) : ℝ :=
  (4 * mulConst 4 ^ 2 * (2 * R + 1) ^ 2 + 1)⁻¹

private lemma localStep_pos (R : ℝ) : 0 < localStep R := by
  unfold localStep; positivity

/-- Local existence of an $H^4$ Duhamel solution on $[0, \delta(R)]$ for any initial datum
with $\|u_0\|_{H^4} \le R$. -/
private lemma exists_local_duhamel_h4 (L : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (u₀ : CircleSobolev 4 ℂ) (hu₀ : ‖u₀‖ ≤ R) :
    ∃ u : ℝ → CircleSobolev 4 ℂ,
      IsDuhamelSolution L (by norm_num : (1 / 2 : ℝ) < 4) (localStep R) u u₀ := by
  set δ : ℝ := localStep R
  set B : ℝ := 2 * R + 1
  have hδ : 0 < δ := localStep_pos R
  have hB : 0 < B := by positivity
  have hmc : 0 ≤ mulConst 4 := by linarith [one_le_mulConst (s := 4)]
  have hδ_mul : 4 * mulConst 4 ^ 2 * B ^ 2 * δ ≤ 1 := by
    have hden : 0 < 4 * mulConst 4 ^ 2 * B ^ 2 + 1 := by positivity
    calc 4 * mulConst 4 ^ 2 * B ^ 2 * δ ≤ (4 * mulConst 4 ^ 2 * B ^ 2 + 1) * δ := by nlinarith
      _ = 1 := mul_inv_cancel₀ hden.ne'
  let ext (v : C(Set.Icc (0 : ℝ) δ, CircleSobolev 4 ℂ)) (t : ℝ) : CircleSobolev 4 ℂ :=
    v ⟨max 0 (min t δ), ⟨le_max_left _ _, max_le hδ.le (min_le_right _ _)⟩⟩
  have hext_cont (v : C(Set.Icc (0 : ℝ) δ, CircleSobolev 4 ℂ)) : Continuous (ext v) :=
    v.continuous.comp ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _)
  have hext_eq (v : C(Set.Icc (0 : ℝ) δ, CircleSobolev 4 ℂ)) (t : Set.Icc (0 : ℝ) δ) :
      ext v t.val = v t := by
    simp only [ext]; congr 1; apply Subtype.ext; dsimp only
    rw [min_eq_left t.property.2, max_eq_right t.property.1]
  let Φ : C(Set.Icc (0 : ℝ) δ, CircleSobolev 4 ℂ) → C(Set.Icc (0 : ℝ) δ, CircleSobolev 4 ℂ) :=
    fun v ↦
      ⟨fun t ↦ schrodingerGroup L 4 t.val
          (u₀ + ∫ τ in (0 : ℝ)..t.val,
            schrodingerGroup L 4 (-τ) (cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 4) (ext v τ))),
        continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_duhamelMap L (by norm_num : (1 / 2 : ℝ) < 4) hδ.le u₀
            (hext_cont v).continuousOn)⟩
  let S : Set C(Set.Icc (0 : ℝ) δ, CircleSobolev 4 ℂ) := Metric.closedBall 0 B
  have hmaps : Set.MapsTo Φ S S := by
    intro v hv; rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
    rw [ContinuousMap.norm_le _ hB.le]; intro t
    change ‖schrodingerGroup L 4 t.val (u₀ + _)‖ ≤ B; rw [LinearIsometryEquiv.norm_map]
    have hbd : ∀ τ ∈ Set.uIoc (0 : ℝ) t.val,
        ‖schrodingerGroup L 4 (-τ) (cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 4) (ext v τ))‖ ≤
          (1 / 2) * mulConst 4 ^ 2 * B ^ 3 := fun τ _ ↦ by
      rw [LinearIsometryEquiv.norm_map]
      have h2 : ‖ext v τ‖ ≤ B := (ContinuousMap.norm_coe_le_norm v _).trans hv
      exact (norm_cubicNLSRHS_le _ _).trans (by gcongr)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [sub_zero, abs_of_nonneg t.property.1] at hint_le
    have hterm : ((1 / 2) * mulConst 4 ^ 2 * B ^ 3) * t.val ≤ B / 2 := by
      calc (1 / 2) * mulConst 4 ^ 2 * B ^ 3 * t.val
          ≤ (1 / 2) * mulConst 4 ^ 2 * B ^ 3 * δ := by gcongr; exact t.property.2
        _ = (1 / 8) * (4 * mulConst 4 ^ 2 * B ^ 2 * δ) * B := by ring
        _ ≤ (1 / 8) * 1 * B := by gcongr
        _ ≤ B / 2 := by linarith
    calc ‖u₀ + ∫ τ in (0 : ℝ)..t.val, _‖ ≤ ‖u₀‖ + ‖∫ τ in (0 : ℝ)..t.val, _‖ := norm_add_le _ _
      _ ≤ R + B / 2 := by linarith
      _ ≤ B := by simp only [B]; linarith
  have hlip : ContractingWith (1 / 2 : NNReal) (hmaps.restrict Φ S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
    have hv₁ : ‖v₁.val‖ ≤ B := by
      simpa [dist_zero_right] using Metric.mem_closedBall.mp v₁.property
    have hv₂ : ‖v₂.val‖ ≤ B := by
      simpa [dist_zero_right] using Metric.mem_closedBall.mp v₂.property
    change dist (Φ v₁.val) (Φ v₂.val) ≤ (1 / 2 : ℝ) * dist v₁.val v₂.val
    rw [dist_eq_norm, dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]; intro t
    change ‖Φ v₁.val t - Φ v₂.val t‖ ≤ (1 / 2 : ℝ) * ‖v₁.val - v₂.val‖
    have hint1 := intervalIntegrable_duhamelIntegrand L (by norm_num : (1 / 2 : ℝ) < 4)
      (hext_cont v₁.val).continuousOn ⟨le_rfl, hδ.le⟩ t.property
    have hint2 := intervalIntegrable_duhamelIntegrand L (by norm_num : (1 / 2 : ℝ) < 4)
      (hext_cont v₂.val).continuousOn ⟨le_rfl, hδ.le⟩ t.property
    have hdiff : Φ v₁.val t - Φ v₂.val t = schrodingerGroup L 4 t.val
        (∫ τ in (0 : ℝ)..t.val, schrodingerGroup L 4 (-τ)
          (cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 4) (ext v₁.val τ) -
            cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 4) (ext v₂.val τ))) := by
      change schrodingerGroup L 4 t.val (u₀ + _) - schrodingerGroup L 4 t.val (u₀ + _) = _
      rw [← map_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint1 hint2]
      congr 1; exact intervalIntegral.integral_congr fun τ _ ↦ (map_sub _ _ _).symm
    rw [hdiff, LinearIsometryEquiv.norm_map]
    have hbd : ∀ τ ∈ Set.uIoc (0 : ℝ) t.val,
        ‖schrodingerGroup L 4 (-τ)
          (cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 4) (ext v₁.val τ) -
            cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 4) (ext v₂.val τ))‖ ≤
          (3 / 2) * mulConst 4 ^ 2 * B ^ 2 * ‖v₁.val - v₂.val‖ := fun τ _ ↦ by
      rw [LinearIsometryEquiv.norm_map]
      have h1 : ‖ext v₁.val τ‖ ≤ B := (ContinuousMap.norm_coe_le_norm v₁.val _).trans hv₁
      have h2 : ‖ext v₂.val τ‖ ≤ B := (ContinuousMap.norm_coe_le_norm v₂.val _).trans hv₂
      have h3 : ‖ext v₁.val τ - ext v₂.val τ‖ ≤ ‖v₁.val - v₂.val‖ :=
        ContinuousMap.norm_coe_le_norm (v₁.val - v₂.val) _
      have hq : ‖ext v₁.val τ‖ ^ 2 + ‖ext v₁.val τ‖ * ‖ext v₂.val τ‖ +
          ‖ext v₂.val τ‖ ^ 2 ≤ 3 * B ^ 2 := by
        nlinarith [norm_nonneg (ext v₁.val τ), norm_nonneg (ext v₂.val τ)]
      calc ‖cubicNLSRHS _ (ext v₁.val τ) - cubicNLSRHS _ (ext v₂.val τ)‖
          ≤ (1 / 2) * mulConst 4 ^ 2 *
              (‖ext v₁.val τ‖ ^ 2 + ‖ext v₁.val τ‖ * ‖ext v₂.val τ‖ + ‖ext v₂.val τ‖ ^ 2) *
              ‖ext v₁.val τ - ext v₂.val τ‖ := norm_cubicNLSRHS_sub_le _ _ _
        _ ≤ (1 / 2) * mulConst 4 ^ 2 * (3 * B ^ 2) * ‖v₁.val - v₂.val‖ := by gcongr
        _ = (3 / 2) * mulConst 4 ^ 2 * B ^ 2 * ‖v₁.val - v₂.val‖ := by ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [sub_zero, abs_of_nonneg t.property.1] at hint_le
    calc ‖∫ τ in (0 : ℝ)..t.val, _‖
        ≤ ((3 / 2) * mulConst 4 ^ 2 * B ^ 2 * ‖v₁.val - v₂.val‖) * t.val := hint_le
      _ ≤ ((3 / 2) * mulConst 4 ^ 2 * B ^ 2 * ‖v₁.val - v₂.val‖) * δ := by
          gcongr; exact t.property.2
      _ = (3 / 8) * (4 * mulConst 4 ^ 2 * B ^ 2 * δ) * ‖v₁.val - v₂.val‖ := by ring
      _ ≤ (3 / 8) * 1 * ‖v₁.val - v₂.val‖ := by gcongr
      _ ≤ (1 / 2) * ‖v₁.val - v₂.val‖ := by linarith [norm_nonneg (v₁.val - v₂.val)]
  have : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty S := ⟨⟨0, by simp [S, Metric.mem_closedBall, hB.le]⟩⟩
  let v : C(Set.Icc (0 : ℝ) δ, CircleSobolev 4 ℂ) :=
    (hlip.fixedPoint (hmaps.restrict Φ S S)).val
  have hv_eq : Φ v = v := congrArg Subtype.val hlip.fixedPoint_isFixedPt
  refine ⟨ext v, (hext_cont v).continuousOn, fun t ht ↦ ?_⟩
  have hev := congrArg (fun f : C(Set.Icc (0 : ℝ) δ, CircleSobolev 4 ℂ) ↦ f ⟨t, ht⟩) hv_eq
  rw [← hext_eq v ⟨t, ht⟩] at hev; exact hev.symm

end LocalExistence

/-! ### 3. Differentiability of $H^4$ Duhamel Solutions in $H^2$ -/

section DuhamelToPDE

private lemma hasDerivAt_inclusion_schrodingerGroup_h4 (L : ℝ) [Fact (0 < L)] (t : ℝ)
    (u : CircleSobolev 4 ℂ) :
    HasDerivAt
      (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (schrodingerGroup L 4 τ u))
      (Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (schrodingerGroup L 4 t u))
      t := by
  have hd := hasDerivAt_inclusion_schrodingerGroup L 2 t
    (CircleSobolev.inclusion (by norm_num : (2 : ℝ) + 2 ≤ 4) u)
  have hfun : (fun τ ↦ CircleSobolev.inclusion (by linarith : (2 : ℝ) ≤ 2 + 2)
      (schrodingerGroup L (2 + 2) τ (CircleSobolev.inclusion (by norm_num : (2 : ℝ) + 2 ≤ 4) u))) =
      fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (schrodingerGroup L 4 τ u) :=
    funext fun τ ↦ by rw [← inclusion_schrodingerGroup, inclusion_inclusion]
  have hval : derivIter L 2 (by push_cast; linarith : (2 : ℝ) + (2 : ℕ) ≤ 2 + 2)
      (schrodingerGroup L (2 + 2) t (CircleSobolev.inclusion (by norm_num : (2 : ℝ) + 2 ≤ 4) u)) =
      derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (schrodingerGroup L 4 t u) := by
    rw [← inclusion_schrodingerGroup, derivIter_inclusion]
  rwa [hfun, hval] at hd

private lemma hasDerivWithinAt_inclusion_schrodingerGroup_comp (L : ℝ) [Fact (0 < L)]
    {w : ℝ → CircleSobolev 4 ℂ} {w' : CircleSobolev 4 ℂ} {s : Set ℝ} {t : ℝ}
    (hw : HasDerivWithinAt w w' s t) :
    HasDerivWithinAt
      (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (schrodingerGroup L 4 τ (w τ)))
      (Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (schrodingerGroup L 4 t (w t)) +
        CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (schrodingerGroup L 4 t w'))
      s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hS_slope := (hasDerivAt_iff_tendsto_slope.mp
    (hasDerivAt_inclusion_schrodingerGroup_h4 L t (w t))).mono_left
      (nhdsWithin_mono t (show s \ {t} ⊆ ({t} : Set ℝ)ᶜ from fun _ hx ↦ hx.2))
  have hterm1 : Tendsto
      (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)
        (schrodingerGroup L 4 τ (slope w t τ)))
      (𝓝[s \ {t}] t)
      (𝓝 (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (schrodingerGroup L 4 t w'))) :=
    ((CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)).continuous.comp
      (continuous_schrodingerGroup L 4)).continuousAt.tendsto.comp
        ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
          (hasDerivWithinAt_iff_tendsto_slope.mp hw))
  refine (hS_slope.add hterm1).congr' (Filter.Eventually.of_forall fun τ ↦ ?_)
  simp only [slope_def_module]
  have h1 : schrodingerGroup L 4 τ ((τ - t)⁻¹ • (w τ - w t)) =
      (τ - t)⁻¹ • (schrodingerGroup L 4 τ (w τ) - schrodingerGroup L 4 τ (w t)) := by
    rw [← Complex.coe_smul, map_smul, map_sub, Complex.coe_smul]
  have h2 : CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)
        ((τ - t)⁻¹ • (schrodingerGroup L 4 τ (w τ) - schrodingerGroup L 4 τ (w t))) =
      (τ - t)⁻¹ • (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)
          (schrodingerGroup L 4 τ (w τ)) -
        CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)
          (schrodingerGroup L 4 τ (w t))) := by
    rw [← Complex.coe_smul, map_smul, map_sub, Complex.coe_smul]
  rw [h1, h2, ← smul_add]
  congr 1; abel

private lemma hasDerivAt_of_isDuhamelSolution {L : ℝ} [Fact (0 < L)]
    {T : ℝ} {u : ℝ → CircleSobolev 4 ℂ} {u₀ : CircleSobolev 4 ℂ}
    (hu : IsDuhamelSolution L (by norm_num : (1 / 2 : ℝ) < 4) T u u₀)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt
      (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u τ))
      (Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u t) +
        cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u t)))
      t := by
  let g : ℝ → CircleSobolev 4 ℂ := fun τ ↦
    schrodingerGroup L 4 (-τ) (cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 4) (u τ))
  have hg_cont := continuousOn_duhamelIntegrand L (by norm_num : (1 / 2 : ℝ) < 4) hu.1
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_duhamelIntegrand L (by norm_num : (1 / 2 : ℝ) < 4) hu.1
      ⟨le_rfl, (ht.1.trans ht.2).le⟩ (Set.Ioo_subset_Icc_self ht))
    ((hg_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hcomp := hasDerivWithinAt_inclusion_schrodingerGroup_comp L
    ((hftc.const_add u₀).hasDerivWithinAt (s := Set.univ))
  rw [hasDerivWithinAt_univ, (hu.2 t (Set.Ioo_subset_Icc_self ht)).symm,
    show schrodingerGroup L 4 t (g t) = cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 4) (u t) by
      simp only [g, ← schrodingerGroup_add, add_neg_cancel, schrodingerGroup_zero],
    ← cubicNLSRHS_inclusion (by norm_num : (1 / 2 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 4)] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ
  rw [hu.2 τ hτ]

private lemma hasDerivWithinAt_zero_of_isDuhamelSolution {L : ℝ} [Fact (0 < L)]
    {T : ℝ} (hT : 0 < T) {u : ℝ → CircleSobolev 4 ℂ} {u₀ : CircleSobolev 4 ℂ}
    (hu : IsDuhamelSolution L (by norm_num : (1 / 2 : ℝ) < 4) T u u₀) :
    HasDerivWithinAt
      (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u τ))
      (Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u 0) +
        cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u 0)))
      (Set.Ici 0) 0 := by
  let g : ℝ → CircleSobolev 4 ℂ := fun τ ↦
    schrodingerGroup L 4 (-τ) (cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 4) (u τ))
  have hg_cont := continuousOn_duhamelIntegrand L (by norm_num : (1 / 2 : ℝ) < 4) hu.1
  have hmem : Set.Icc (0 : ℝ) T ∈ 𝓝[Set.Ici 0] (0 : ℝ) := Icc_mem_nhdsGE hT
  have hftc : HasDerivWithinAt (fun τ ↦ ∫ σ in (0 : ℝ)..τ, g σ) (g 0) (Set.Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
    intro ε hε
    have hcont0 : ContinuousWithinAt g (Set.Icc 0 T) 0 := hg_cont 0 ⟨le_rfl, hT.le⟩
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hcont0 (ε / 2) (half_pos hε)
    have hmem_Ioo : Set.Ioo (0 : ℝ) (min δ T) ∈ 𝓝[Set.Ici (0 : ℝ) \ {0}] (0 : ℝ) := by
      have heq : Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
        ext x; simp [lt_iff_le_and_ne, ne_comm]
      rw [heq]
      exact Ioo_mem_nhdsGT (lt_min hδ hT)
    filter_upwards [hmem_Ioo] with τ hτ
    have hτ_le_T : τ ≤ T := hτ.2.le.trans (min_le_right _ _)
    have hint_g : IntervalIntegrable g MeasureTheory.volume 0 τ :=
      intervalIntegrable_duhamelIntegrand L (by norm_num : (1 / 2 : ℝ) < 4) hu.1
        ⟨le_rfl, hT.le⟩ ⟨hτ.1.le, hτ_le_T⟩
    have hslope : slope (fun τ ↦ ∫ σ in (0 : ℝ)..τ, g σ) 0 τ - g 0 =
        τ⁻¹ • ∫ σ in (0 : ℝ)..τ, (g σ - g 0) := by
      rw [slope_def_module, sub_zero, intervalIntegral.integral_same, sub_zero,
        intervalIntegral.integral_sub hint_g intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_sub, inv_smul_smul₀ hτ.1.ne']
    rw [dist_eq_norm, hslope, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hτ.1]
    have hbd : ∀ σ ∈ Set.uIoc (0 : ℝ) τ, ‖g σ - g 0‖ ≤ ε / 2 := fun σ hσ ↦ by
      rw [Set.uIoc_of_le hτ.1.le] at hσ; rw [← dist_eq_norm]
      refine le_of_lt (hclose ⟨hσ.1.le, hσ.2.trans hτ_le_T⟩ ?_)
      rw [Real.dist_eq, sub_zero, abs_of_pos hσ.1]
      exact hσ.2.trans_lt (hτ.2.trans_le (min_le_left _ _))
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [sub_zero, abs_of_pos hτ.1] at hint_le
    calc τ⁻¹ * ‖∫ σ in (0 : ℝ)..τ, (g σ - g 0)‖
        ≤ τ⁻¹ * ((ε / 2) * τ) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hτ.1.le)
      _ = ε / 2 := by field_simp [hτ.1.ne']
      _ < ε := half_lt_self hε
  have hcomp := hasDerivWithinAt_inclusion_schrodingerGroup_comp L (hftc.const_add u₀)
  rw [(hu.2 0 ⟨le_rfl, hT.le⟩).symm,
    show schrodingerGroup L 4 0 (g 0) = cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 4) (u 0) by
      simp only [g, neg_zero, schrodingerGroup_zero],
    ← cubicNLSRHS_inclusion (by norm_num : (1 / 2 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 4)] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_ (by rw [← hu.2 0 ⟨le_rfl, hT.le⟩])
  filter_upwards [hmem] with τ hτ; rw [hu.2 τ hτ]

end DuhamelToPDE

/-! ### 4. Mass and Energy Conservation and A Priori $H^1$, $H^2$, $H^4$ Bounds -/

section ConservationAndAPriori

/-- Normalized scalar $L^2(\mathbb{T}_L; \mathbb{C})$ inner product equals the interval integral on
$(0, L)$ for $s > 1/2$. -/
private lemma l2Inner_eq_intervalIntegral_scalar (L : ℝ) [hL : Fact (0 < L)] {s : ℝ}
    (hs : 1 / 2 < s) (u v : CircleSobolev s ℂ) :
    l2Inner L (CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) u)
        (CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) v) =
      ∫ x in (0 : ℝ)..L,
        inner ℂ (toContinuousMap L hs u (x : AddCircle L))
          (toContinuousMap L hs v (x : AddCircle L)) := by
  let F := toContinuousMap L hs u; let G := toContinuousMap L hs v
  let F₂ := ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := L)) ℂ F
  let G₂ := ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := L)) ℂ G
  have hparseval := lp.hasSum_inner (𝕜 := ℂ) (AddCircle.fourierBasis.repr F₂)
    (AddCircle.fourierBasis.repr G₂)
  rw [LinearIsometryEquiv.inner_map_map] at hparseval
  have hint_eq : inner ℂ F₂ G₂ =
      ∫ θ : AddCircle L, inner ℂ (F θ) (G θ) ∂AddCircle.haarAddCircle := by
    rw [MeasureTheory.L2.inner_def]; refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toAEEqFun (AddCircle.haarAddCircle (T := L)) F,
      ContinuousMap.coeFn_toAEEqFun (AddCircle.haarAddCircle (T := L)) G] with θ hθf hθg
    change inner ℂ ((ContinuousMap.toAEEqFun AddCircle.haarAddCircle F) θ)
      ((ContinuousMap.toAEEqFun AddCircle.haarAddCircle G) θ) = inner ℂ (F θ) (G θ)
    rw [hθf, hθg]
  rw [hint_eq] at hparseval
  have hinner_eq : inner ℂ (CircleSobolev.inclusion (show (0 : ℝ) ≤ s by linarith) u)
        (CircleSobolev.inclusion (show (0 : ℝ) ≤ s by linarith) v) =
      ∫ θ : AddCircle L, inner ℂ (F θ) (G θ) ∂AddCircle.haarAddCircle := by
    refine (CircleSobolev.hasSum_inner _ _).unique (hparseval.congr_fun fun n ↦ ?_)
    simp only [mul_zero, weight_zero_left, Complex.ofReal_one, one_mul, coeff_inclusion,
      AddCircle.fourierBasis_repr, AddCircle.fourierCoeff_toLp, fourierCoeff_toContinuousMap,
      F₂, G₂, F, G]
  rw [l2Inner_def, hinner_eq, AddCircle.integral_haarAddCircle, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hL.out.ne', Complex.ofReal_one, one_mul,
    ← AddCircle.intervalIntegral_preimage L 0, zero_add]

private lemma eq_of_continuousOn_Icc_of_hasDerivAt_zero {T : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 T)) (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt f 0 t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : f t = f 0 := by
  have hint := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le f (fun _ ↦ 0)
    ht.1 Set.countable_empty (hcont.mono (Set.Icc_subset_Icc_right ht.2))
    (fun s hs ↦ hderiv s ⟨hs.1.1, hs.1.2.trans_le ht.2⟩) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  exact sub_eq_zero.mp hint.symm

private lemma clm_comp_hasDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ T (f τ)) (T f') t :=
  ((T.restrictScalars ℝ).hasFDerivAt (x := f t)).comp_hasDerivAt t hf

private lemma isBoundedBilinearMap_mul_sobolev {s : ℝ} [Fact (1 / 2 < s)] :
    IsBoundedBilinearMap ℝ
      (fun p : CircleSobolev s ℂ × CircleSobolev s ℂ ↦ p.1 * p.2) where
  add_left := add_mul
  smul_left r x y := by
    change ((r : ℂ) • x) * y = (r : ℂ) • (x * y)
    rw [mul_def, mul_def, map_smul, smul_apply]
  add_right := mul_add
  smul_right r x y := by
    change x * ((r : ℂ) • y) = (r : ℂ) • (x * y)
    rw [mul_def, mul_def, map_smul]
  bound := ⟨mulConst s, by linarith [one_le_mulConst (s := s)], norm_mul_le_mulConst⟩

private lemma re_I_mul_l2Inner_self (L : ℝ) (x : CircleSobolev 0 ℂ) :
    (Complex.I * l2Inner L x x).re = 0 := by
  rw [l2Inner_def, inner_self_eq_norm_sq_to_K, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have hpow : ((RCLike.ofReal (K := ℂ) ‖x‖) ^ 2).im = 0 := by
    change ((‖x‖ : ℂ) ^ 2).im = 0
    rw [← Complex.ofReal_pow, Complex.ofReal_im]
  rw [hpow]; ring

/-- **Mass conservation** for $H^4$ Duhamel solutions on $[0, T]$. -/
private lemma mass_eq_of_isDuhamelSolution {L : ℝ} [hL : Fact (0 < L)]
    {T : ℝ} {u : ℝ → CircleSobolev 4 ℂ} {u₀ : CircleSobolev 4 ℂ}
    (hu : IsDuhamelSolution L (by norm_num : (1 / 2 : ℝ) < 4) T u u₀)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u t)) ^ 2 =
      l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u 0)) ^ 2 := by
  have hL0 : 0 ≤ L := hL.out.le
  let M : ℝ → ℝ := fun τ ↦
    l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u τ)) ^ 2
  have hM_cont : ContinuousOn M (Set.Icc 0 T) :=
    (continuousOn_const.mul ((CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4)).continuous
      |>.comp_continuousOn hu.1).norm).pow 2
  refine eq_of_continuousOn_Icc_of_hasDerivAt_zero hM_cont (fun τ hτ ↦ ?_) ht
  have hd2 := hasDerivAt_of_isDuhamelSolution hu hτ
  let u₂ : CircleSobolev 2 ℂ := CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u τ)
  let u₂' : CircleSobolev 2 ℂ :=
    Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u τ) +
      cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2) u₂
  have hd0 : HasDerivAt (fun σ ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u σ))
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂') τ := by
    have h := clm_comp_hasDerivAt (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)) hd2
    have hfun : (fun σ ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
        (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u σ))) =
        fun σ ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u σ) :=
      funext fun σ ↦ inclusion_inclusion _ _ _
    rwa [hfun] at h
  rw [show M = fun σ ↦ L * ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u σ)‖ ^ 2 from
    funext fun σ ↦ l2Norm_sq hL0 _]
  refine (hd0.norm_sq.const_mul L).congr_deriv ?_
  rw [CircleSobolev.real_inner_eq_re_inner,
    show L * (2 * (inner ℂ (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u τ))
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂')).re) =
      2 * (l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u τ))
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂')).re by
      rw [l2Inner_def, Complex.re_ofReal_mul]; ring]
  have hlin_zero : (l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u τ))
      (Complex.I • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
        (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u τ)))).re = 0 := by
    have hibp := l2Inner_derivative_right L
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (u τ))
      (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) (u τ))
    have h1 : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (u τ)) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u τ) := inclusion_inclusion _ _ _
    have h2 : CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) (u τ)) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u τ)) :=
      CircleSobolev.ext (funext fun n ↦ by simp [sq]; ring)
    have h3 : CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (u τ)) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) (u τ)) :=
      CircleSobolev.ext (funext fun n ↦ by simp)
    rw [h1, h2, h3] at hibp
    rw [l2Inner_def, inner_smul_right, ← mul_assoc, mul_comm (L : ℂ) Complex.I, mul_assoc,
      ← l2Inner_def, hibp, mul_neg, Complex.neg_re, re_I_mul_l2Inner_self, neg_zero]
  have hnl_zero : (l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u τ))
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
        (cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2) u₂))).re = 0 := by
    rw [show CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u τ) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤
          2) u₂ from (inclusion_inclusion _ _ _).symm,
      l2Inner_eq_intervalIntegral_scalar L (by norm_num : (1 / 2 : ℝ) < 2)]
    have hint_cont : Continuous fun x : ℝ ↦
        inner ℂ (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u₂ (x : AddCircle L))
          (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2)
            (cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2) u₂) (x : AddCircle L)) :=
      ((toContinuousMap L _ u₂).continuous.comp QuotientAddGroup.continuous_mk).inner
        ((toContinuousMap L _ _).continuous.comp QuotientAddGroup.continuous_mk)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm
      (hint_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 L)]
    refine (intervalIntegral.integral_congr fun x _ ↦ ?_).trans intervalIntegral.integral_zero
    set z : ℂ := toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u₂ (x : AddCircle L)
    change (inner ℂ z (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2)
      (cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2) u₂) (x : AddCircle L))).re = 0
    rw [toContinuousMap_cubicNLSRHS, RCLike.inner_apply]
    have hmul : (Complex.I / 2 * ↑(Complex.normSq z) * z) * starRingEnd ℂ z =
        (Complex.I / 2) * ((Complex.normSq z ^ 2 : ℝ) : ℂ) := by
      push_cast
      calc (Complex.I / 2 * ↑(Complex.normSq z) * z) * starRingEnd ℂ z
          = Complex.I / 2 * ↑(Complex.normSq z) * (z * starRingEnd ℂ z) := by ring
        _ = Complex.I / 2 * ↑(Complex.normSq z) * ↑(Complex.normSq z) := by rw [Complex.mul_conj]
        _ = Complex.I / 2 * (↑(Complex.normSq z) ^ 2) := by ring
    change ((Complex.I / 2 * ↑(Complex.normSq z) * z) * starRingEnd ℂ z).re = 0
    rw [hmul, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
      show (Complex.I / 2 : ℂ).re = 0 by simp, zero_mul]
  have hsplit : l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u τ))
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂') =
      l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u τ))
        (Complex.I • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u τ))) +
      l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u τ))
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2) u₂)) := by
    simp only [u₂', map_add, map_smul, l2Inner_def, inner_add_right, mul_add]
  rw [hsplit, Complex.add_re, hlin_zero, hnl_zero, add_zero, mul_zero]

/-- **Energy conservation** for $H^4$ Duhamel solutions on $[0, T]$. -/
private lemma energy_eq_of_isDuhamelSolution {L : ℝ} [hL : Fact (0 < L)]
    {T : ℝ} {u : ℝ → CircleSobolev 4 ℂ} {u₀ : CircleSobolev 4 ℂ}
    (hu : IsDuhamelSolution L (by norm_num : (1 / 2 : ℝ) < 4) T u u₀)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (1 / 2) * l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 4) (u t)) ^ 2 -
      (1 / 8) * (∫ ξ in (0 : ℝ)..L,
        ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4) (u t) (ξ : AddCircle L)‖ ^ 4) =
    (1 / 2) * l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 4) (u 0)) ^ 2 -
      (1 / 8) * (∫ ξ in (0 : ℝ)..L,
        ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4) (u 0) (ξ : AddCircle L)‖ ^ 4) := by
  have : Fact ((1 / 2 : ℝ) < 2) := ⟨by norm_num⟩
  have : Fact ((1 / 2 : ℝ) < 4) := ⟨by norm_num⟩
  have hL0 : 0 ≤ L := hL.out.le
  rw [intervalIntegral_norm_toContinuousMap_scalar_pow_four L (u t),
    intervalIntegral_norm_toContinuousMap_scalar_pow_four L (u 0), ← mul_assoc, ← mul_assoc]
  let E : ℝ → ℝ := fun τ ↦
    (1 / 2) * l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 4) (u τ)) ^ 2 -
      (1 / 8) * L * ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u τ * u τ)‖ ^ 2
  have hE_cont : ContinuousOn E (Set.Icc 0 T) :=
    (continuousOn_const.mul ((continuousOn_const.mul
      ((CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 4)).continuous.comp_continuousOn
        hu.1).norm).pow 2)).sub
      (continuousOn_const.mul (((CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4)).continuous
        |>.comp_continuousOn (hu.1.mul hu.1)).norm.pow 2))
  refine eq_of_continuousOn_Icc_of_hasDerivAt_zero hE_cont (fun τ hτ ↦ ?_) ht
  have hd2 := hasDerivAt_of_isDuhamelSolution hu hτ
  let u₂ : CircleSobolev 2 ℂ := CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u τ)
  let v : CircleSobolev 2 ℂ :=
    derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u τ) +
      (1 / 2 : ℂ) • (u₂ * u₂ * conjSobolev u₂)
  let u₂' : CircleSobolev 2 ℂ :=
    Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u τ) +
      cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2) u₂
  have hu₂'_eq : u₂' = Complex.I • v := by
    simp only [u₂', v, cubicNLSRHS_def, smul_add, smul_smul]; congr 2; ring
  have hd_kin : HasDerivAt
      (fun σ ↦ (1 / 2) *
        l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 4) (u σ)) ^ 2)
      (-(l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u τ)))
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂')).re) τ := by
    rw [show (fun σ ↦ (1 / 2) *
          l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 4) (u σ)) ^ 2) =
        fun σ ↦ ((1 / 2) * L) *
          ‖CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 2)
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u σ))‖ ^ 2 from
      funext fun σ ↦ by rw [l2Norm_sq hL0, derivative_inclusion]; ring]
    refine ((clm_comp_hasDerivAt
      (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 2)) hd2).norm_sq.const_mul
        ((1 / 2) * L)).congr_deriv ?_
    rw [CircleSobolev.real_inner_eq_re_inner,
      show (1 / 2) * L * (2 * (inner ℂ
          (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 2) u₂)
          (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 2) u₂')).re) =
        (l2Inner L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 2) u₂)
          (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 2) u₂')).re by
        rw [l2Inner_def, Complex.re_ofReal_mul]; ring]
    have hibp := l2Inner_derivative_right L
      (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) (u τ))
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂')
    have h1 : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) (u τ)) =
        CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 2) u₂ :=
      CircleSobolev.ext (funext fun n ↦ by simp [u₂])
    have h2 : CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂') =
        CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 2) u₂' :=
      CircleSobolev.ext (funext fun n ↦ by simp)
    have h3 : CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) (u τ)) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u τ)) :=
      CircleSobolev.ext (funext fun n ↦ by simp [sq]; ring)
    have h4 : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂') =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂' := inclusion_inclusion _ _ _
    rw [h1, h2, h3, h4] at hibp; rw [hibp, Complex.neg_re]
  have hd_pot : HasDerivAt
      (fun σ ↦ (1 / 8) * L *
        ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u σ * u σ)‖ ^ 2)
      ((l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          ((1 / 2 : ℂ) • (u₂ * u₂ * conjSobolev u₂)))
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂')).re) τ := by
    rw [show (fun σ ↦ (1 / 8) * L *
          ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u σ * u σ)‖ ^ 2) =
        fun σ ↦ ((1 / 8) * L) *
          ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u σ) *
              CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u σ))‖ ^ 2 from
      funext fun σ ↦ by
        rw [← inclusion_inclusion (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4),
          mul_def, mul_def, convolution_inclusion (by norm_num : (1 / 2 : ℝ) < 2)
            (by norm_num : (2 : ℝ) ≤ 4)]]
    have hmul_d : HasDerivAt
        (fun σ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u σ) *
          CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u σ))
        ((2 : ℂ) • (u₂ * u₂')) τ := by
      refine ((isBoundedBilinearMap_mul_sobolev (s := 2).hasFDerivAt (u₂, u₂)).comp_hasDerivAt τ
        (HasDerivAt.prodMk hd2 hd2)).congr_deriv ?_
      simp only [IsBoundedBilinearMap.deriv_apply]; rw [two_smul, mul_comm u₂' u₂]
    refine ((clm_comp_hasDerivAt
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)) hmul_d).norm_sq.const_mul
        ((1 / 8) * L)).congr_deriv ?_
    have hre2 : (1 / 8) * L * (2 * inner ℝ
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u₂ * u₂))
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) ((2 : ℂ) • (u₂ * u₂')))) =
        (1 / 2) * (l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u₂ * u₂))
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u₂ * u₂'))).re := by
      rw [CircleSobolev.real_inner_eq_re_inner, map_smul, inner_smul_right,
        l2Inner_def, Complex.re_ofReal_mul]
      have h2re : ((2 : ℂ) * inner ℂ
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u₂ * u₂))
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u₂ * u₂'))).re =
          2 * (inner ℂ (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u₂ * u₂))
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u₂ * u₂'))).re := by simp
      rw [h2re]; ring
    rw [hre2]
    have hcub : l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u₂ * u₂))
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u₂ * u₂')) =
        l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u₂ * u₂ * conjSobolev u₂))
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂') := by
      rw [l2Inner_eq_intervalIntegral_scalar L (by norm_num : (1 / 2 : ℝ) < 2),
        l2Inner_eq_intervalIntegral_scalar L (by norm_num : (1 / 2 : ℝ) < 2)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [toContinuousMap_mul, toContinuousMap_mul, toContinuousMap_mul, toContinuousMap_mul,
        mul_apply, mul_apply, mul_apply, mul_apply, toContinuousMap_conjSobolev, RCLike.inner_apply,
        RCLike.inner_apply]
      change _ * starRingEnd ℂ _ = _ * starRingEnd ℂ _
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    have hsmul_l2 : l2Inner L
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          ((1 / 2 : ℂ) • (u₂ * u₂ * conjSobolev u₂)))
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂') =
        ((1 / 2 : ℝ) : ℂ) * l2Inner L
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u₂ * u₂ * conjSobolev u₂))
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂') := by
      rw [map_smul, l2Inner_def, l2Inner_def, inner_smul_left]
      have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
        simp only [map_div₀, map_one, map_ofNat, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_ofNat]
      rw [hhalf]; ring
    rw [hcub, hsmul_l2, Complex.re_ofReal_mul]
  refine (hd_kin.sub hd_pot).congr_deriv ?_
  have hv_zero : (l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) v)
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂')).re = 0 := by
    rw [hu₂'_eq, map_smul, l2Inner_def, inner_smul_right, ← mul_assoc,
      mul_comm (L : ℂ) Complex.I, mul_assoc, ← l2Inner_def, re_I_mul_l2Inner_self]
  have hsplit : l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) v)
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂') =
      l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u τ)))
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂') +
      l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          ((1 / 2 : ℂ) • (u₂ * u₂ * conjSobolev u₂)))
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂') := by
    simp only [v, map_add, l2Inner_def, inner_add_left, mul_add]
  rw [hsplit, Complex.add_re] at hv_zero; linarith

/-- Explicit uniform $H^1$ a priori bound depending only on $L$ and an upper bound $r \ge 0$ on
$\|u_0\|_{H^1}$. -/
private noncomputable def h1APrioriBound (L r : ℝ) : ℝ :=
  Real.sqrt ((2 / L) * (L * r ^ 2) +
    (2 * L / (4 * π ^ 2)) *
      (2 * L * (2 * π / L) ^ 2 * r ^ 2 +
        (1 / (2 * L)) * (L * r ^ 2) ^ 2 + (1 / 4) * (L * r ^ 2) ^ 3))

/-- Uniform $H^1$ a priori bound on $[0, T]$ from conserved mass and energy. -/
private lemma norm_h1_le_of_isDuhamelSolution {L : ℝ} [hL : Fact (0 < L)]
    {T r : ℝ} {u : ℝ → CircleSobolev 4 ℂ} {u₀ : CircleSobolev 4 ℂ}
    (hu : IsDuhamelSolution L (by norm_num : (1 / 2 : ℝ) < 4) T u u₀)
    (hu₀ : ‖CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) u₀‖ ≤ r)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (u t)‖ ≤ h1APrioriBound L r := by
  have hL0 : 0 < L := hL.out
  have hu_zero : u 0 = u₀ := isDuhamelSolution_at_zero (ht.1.trans ht.2) hu
  have hmass := mass_eq_of_isDuhamelSolution hu ht
  have henergy := energy_eq_of_isDuhamelSolution hu ht
  rw [hu_zero] at hmass henergy
  set a : ℝ := l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u t))
  set b : ℝ := l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 4) (u t))
  set M₀ : ℝ := l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) u₀) ^ 2
  set I₄t : ℝ := ∫ ξ in (0 : ℝ)..L,
    ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4) (u t) (ξ : AddCircle L)‖ ^ 4
  set I₄0 : ℝ := ∫ ξ in (0 : ℝ)..L,
    ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4) u₀ (ξ : AddCircle L)‖ ^ 4
  set E₀ : ℝ := (1 / 2) *
      l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 4) u₀) ^ 2 -
    (1 / 8) * I₄0
  have hM₀_le : M₀ ≤ L * r ^ 2 := by
    rw [show M₀ = L * ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) u₀‖ ^ 2 from
      l2Norm_sq hL0.le _]
    have hle : ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) u₀‖ ≤ r := by
      rw [← inclusion_inclusion (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 4)]
      exact (norm_inclusion_le _ _).trans hu₀
    gcongr
  have hE₀_le : 4 * E₀ ≤ 2 * L * (2 * π / L) ^ 2 * r ^ 2 := by
    have hI₄0_nonneg : 0 ≤ I₄0 :=
      intervalIntegral.integral_nonneg hL0.le fun _ _ ↦ pow_nonneg (norm_nonneg _) 4
    have hkin0 : l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 4) u₀) ^ 2 ≤
        L * (2 * π / L) ^ 2 * r ^ 2 := by
      rw [l2Norm_sq hL0.le, ← derivative_inclusion (T := L) (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (by norm_num : (1 : ℝ) ≤ 4)]
      have hle : ‖CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) u₀)‖ ≤ (2 * π / L) * r :=
        (CircleSobolev.norm_derivative_le (T := L) (by norm_num : (0 : ℝ) + 1 ≤ 1) _).trans
          (mul_le_mul_of_nonneg_left hu₀ (by positivity))
      calc L * ‖_‖ ^ 2 ≤ L * ((2 * π / L) * r) ^ 2 := by gcongr
        _ = L * (2 * π / L) ^ 2 * r ^ 2 := by ring
    have hE₀_def : E₀ = (1 / 2) *
        l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 4) u₀) ^ 2 -
        (1 / 8) * I₄0 := rfl
    linarith
  have hgn := l2Norm_sq_mul_self_le L (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (u t))
  have hl4_eq : I₄t = ∫ ξ in (0 : ℝ)..L,
        ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (u t)) (ξ : AddCircle L)‖ ^ 4 :=
    intervalIntegral.integral_congr fun ξ _ ↦ by rw [toContinuousMap_inclusion]
  have hinc01 : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (u t)) =
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u t) := inclusion_inclusion _ _ _
  have hder01 : CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (u t)) =
      CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 4) (u t) :=
    derivative_inclusion (T := L) (by norm_num : (0 : ℝ) + 1 ≤ 1) (by norm_num : (1 : ℝ) ≤ 4) (u t)
  rw [hinc01, hder01, ← hl4_eq] at hgn
  have hb_sq_le : b ^ 2 ≤ 4 * E₀ + (1 / (2 * L)) * M₀ ^ 2 + (1 / 4) * M₀ ^ 3 := by
    have hyoung : (1 / 4) * a ^ 3 * b ≤ (1 / 4) * b ^ 2 + (1 / 16) * a ^ 6 := by
      nlinarith [sq_nonneg (b / 2 - a ^ 3 / 4)]
    have ha4 : a ^ 4 = M₀ ^ 2 := by rw [← hmass]; ring
    have ha6 : a ^ 6 = M₀ ^ 3 := by rw [← hmass]; ring
    have h18 : (1 / 8) * I₄t ≤ (1 / (8 * L)) * a ^ 4 + (1 / 4) * a ^ 3 * b := by
      calc (1 / 8) * I₄t ≤ (1 / 8) * ((1 / L) * a ^ 4 + 2 * a ^ 3 * b) := by linarith [hgn]
        _ = (1 / (8 * L)) * a ^ 4 + (1 / 4) * a ^ 3 * b := by field_simp [hL0.ne']; ring
    rw [ha4] at h18; rw [ha6] at hyoung
    have h4L : 4 * ((1 / (8 * L)) * M₀ ^ 2) = (1 / (2 * L)) * M₀ ^ 2 := by
      field_simp [hL0.ne']; ring
    linarith
  have hb_sq_bound : b ^ 2 ≤ 2 * L * (2 * π / L) ^ 2 * r ^ 2 +
      (1 / (2 * L)) * (L * r ^ 2) ^ 2 + (1 / 4) * (L * r ^ 2) ^ 3 := by
    have hM2 : M₀ ^ 2 ≤ (L * r ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hM₀_le 2
    have hM3 : M₀ ^ 3 ≤ (L * r ^ 2) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) hM₀_le 3
    have hinv : 0 ≤ 1 / (2 * L) := by positivity
    nlinarith
  have hnorm1 := CircleSobolev.norm_sq_le_of_derivative (T := L) (s := 0) (t := 1) (by norm_num)
    (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (u t))
  rw [hinc01, hder01,
    show ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u t)‖ ^ 2 = a ^ 2 / L by
      have h := l2Norm_sq hL0.le (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u t))
      field_simp [hL0.ne']; linarith,
    show ‖CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 4) (u t)‖ ^ 2 = b ^ 2 / L by
      have h := l2Norm_sq hL0.le (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 4) (u t))
      field_simp [hL0.ne']; linarith] at hnorm1
  refine Real.le_sqrt_of_sq_le ?_
  have hrew : 2 * (a ^ 2 / L) + 2 * (L / (2 * π)) ^ 2 * (b ^ 2 / L) =
      (2 / L) * a ^ 2 + (2 * L / (4 * π ^ 2)) * b ^ 2 := by
    field_simp [hL0.ne', Real.pi_pos.ne']; ring
  rw [hrew, hmass] at hnorm1
  have hc1 : 0 ≤ 2 / L := by positivity
  have hc2 : 0 ≤ 2 * L / (4 * π ^ 2) := by positivity
  nlinarith

/-- Tame $H^s$ Gr\"onwall bound ($1 \le s \le 4$) for $H^4$ Duhamel solutions on $[0, T]$. -/
private lemma norm_hs_le_of_isDuhamelSolution {L : ℝ} [Fact (0 < L)]
    {s : ℝ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    ∃ K > 0, ∀ {T r : ℝ} {u : ℝ → CircleSobolev 4 ℂ} {u₀ : CircleSobolev 4 ℂ},
      IsDuhamelSolution L (by norm_num : (1 / 2 : ℝ) < 4) T u u₀ →
      ‖CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) u₀‖ ≤ r →
      ∀ t ∈ Set.Icc 0 T,
        ‖CircleSobolev.inclusion hs4 (u t)‖ ≤
          ‖CircleSobolev.inclusion hs4 u₀‖ * Real.exp (K * h1APrioriBound L r ^ 2 * t) := by
  obtain ⟨K, hK, htame⟩ := tame_norm_cubicNLSRHS_le (s := s) hs1
  refine ⟨K, hK, fun {T r u u₀} hu hu₀ t ht ↦ ?_⟩
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hs_half : 1 / 2 < s := by linarith
  have hus := isDuhamelSolution_inclusion hs_half hs4 hu
  let M : ℝ := K * h1APrioriBound L r ^ 2
  refine volterra_le_exp (T := T) (M := M) (A := ‖CircleSobolev.inclusion hs4 u₀‖) (by positivity)
    (u := fun τ ↦ ‖CircleSobolev.inclusion hs4 (u τ)‖) hus.1.norm (fun x hx ↦ ?_) ht
  have hx_eq := hus.2 x hx; dsimp only at hx_eq; rw [hx_eq, LinearIsometryEquiv.norm_map]
  have hint_norm : IntervalIntegrable (fun τ ↦ ‖CircleSobolev.inclusion hs4 (u τ)‖)
      MeasureTheory.volume 0 x :=
    (hus.1.norm.mono (Set.uIcc_subset_Icc ⟨le_rfl, hT0⟩ hx)).intervalIntegrable
  have hbd : ‖∫ τ in (0 : ℝ)..x, schrodingerGroup L s (-τ)
        (cubicNLSRHS hs_half (CircleSobolev.inclusion hs4 (u τ)))‖ ≤
      M * ∫ τ in (0 : ℝ)..x, ‖CircleSobolev.inclusion hs4 (u τ)‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hx.1 ?_ (hint_norm.const_mul M)
    refine Filter.Eventually.of_forall fun τ hτ ↦ ?_
    rw [LinearIsometryEquiv.norm_map]
    have h1 := htame (CircleSobolev.inclusion hs4 (u τ))
    rw [inclusion_inclusion] at h1
    have hh1 := norm_h1_le_of_isDuhamelSolution hu hu₀ ⟨hτ.1.le, hτ.2.trans hx.2⟩
    exact h1.trans (by dsimp only [M]; gcongr)
  have htri := norm_add_le (CircleSobolev.inclusion hs4 u₀)
    (∫ τ in (0 : ℝ)..x, schrodingerGroup L s (-τ)
      (cubicNLSRHS hs_half (CircleSobolev.inclusion hs4 (u τ))))
  linarith

end ConservationAndAPriori

/-! ### 5. Global Forward $H^4$ Existence and Time-Reversal Extension to $\mathbb{R}$ -/

section GlobalExistence

private lemma exists_forward_duhamel_h4 (L : ℝ) [Fact (0 < L)] (u₀ : CircleSobolev 4 ℂ) :
    ∃ u : ℝ → CircleSobolev 4 ℂ,
      ∀ T : ℝ, 0 ≤ T →
        IsDuhamelSolution L (by norm_num : (1 / 2 : ℝ) < 4) T u u₀ := by
  obtain ⟨K₄, hK₄, hbd4⟩ := norm_hs_le_of_isDuhamelSolution (L := L) (s := 4) (by norm_num) le_rfl
  have hexists_T : ∀ T : ℝ, 0 ≤ T →
      ∃ u : ℝ → CircleSobolev 4 ℂ,
        IsDuhamelSolution L (by norm_num : (1 / 2 : ℝ) < 4) T u u₀ := by
    intro T hT
    set r : ℝ := ‖CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) u₀‖
    set R : ℝ := ‖u₀‖ * Real.exp (K₄ * h1APrioriBound L r ^ 2 * T)
    set δ : ℝ := localStep R
    have hδ : 0 < δ := localStep_pos R
    have hstep : ∀ n : ℕ, ∃ u : ℝ → CircleSobolev 4 ℂ,
        IsDuhamelSolution L (by norm_num : (1 / 2 : ℝ) < 4) (min T ((n : ℝ) * δ)) u u₀ := by
      intro n
      induction n with
      | zero =>
        refine ⟨fun _ ↦ u₀, ?_⟩
        rw [Nat.cast_zero, zero_mul, min_eq_right hT]
        exact ⟨continuousOn_const, fun t ht ↦ by obtain rfl : t = 0 := le_antisymm ht.2 ht.1; simp⟩
      | succ n ih =>
        obtain ⟨u, hu⟩ := ih
        by_cases hle : T ≤ (n : ℝ) * δ
        · rw [min_eq_left hle] at hu
          rw [min_eq_left (show T ≤ ((n + 1 : ℕ) : ℝ) * δ by push_cast; nlinarith)]
          exact ⟨u, hu⟩
        · push Not at hle
          rw [min_eq_right hle.le] at hu
          have hTn : 0 ≤ (n : ℝ) * δ := by positivity
          have hu_norm : ‖u ((n : ℝ) * δ)‖ ≤ R := by
            have hb := hbd4 hu le_rfl ((n : ℝ) * δ) ⟨hTn, le_rfl⟩
            simp only [inclusion_refl] at hb; exact hb.trans (by dsimp only [R]; gcongr)
          obtain ⟨v, hv⟩ := exists_local_duhamel_h4 L (by positivity) (u ((n : ℝ) * δ)) hu_norm
          exact ⟨_, isDuhamelSolution_mono
            ((min_le_right _ _).trans (by push_cast; linarith))
            (duhamel_concat hTn hδ.le hu hv)⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
    obtain ⟨u, hu⟩ := hstep N
    rw [min_eq_left (by linarith [(div_lt_iff₀ hδ).mp hN])] at hu
    exact ⟨u, hu⟩
  choose sol hsol using fun N : ℕ ↦ hexists_T (N : ℝ) (Nat.cast_nonneg N)
  let u : ℝ → CircleSobolev 4 ℂ := fun t ↦ sol (Nat.ceil (max t 0)) t
  have hu_eq : ∀ (N : ℕ) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) N → u t = sol N t := by
    intro N t ht
    let M : ℕ := Nat.ceil (max t 0)
    have hM_ge : t ≤ (M : ℝ) := (le_max_left t 0).trans (Nat.le_ceil _)
    rcases le_total M N with hMN | hNM
    · exact duhamel_eq_on_Icc (hsol M) (isDuhamelSolution_mono (Nat.cast_le.mpr hMN) (hsol N))
        ⟨ht.1, hM_ge⟩
    · exact duhamel_eq_on_Icc (isDuhamelSolution_mono (Nat.cast_le.mpr hNM) (hsol M)) (hsol N) ht
  refine ⟨u, fun T hT ↦ ?_⟩
  let N : ℕ := Nat.ceil T
  have hTN : T ≤ (N : ℝ) := Nat.le_ceil T
  have hN := isDuhamelSolution_mono hTN (hsol N)
  have hcongr : ∀ t ∈ Set.Icc 0 T, u t = sol N t := fun t ht ↦ hu_eq N ⟨ht.1, ht.2.trans hTN⟩
  refine ⟨hN.1.congr hcongr, fun t ht ↦ ?_⟩
  rw [hcongr t ht, hN.2 t ht]; congr 2
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hτ; rw [hcongr τ ⟨hτ.1, hτ.2.trans ht.2⟩]

private noncomputable def conjSobolevCLM {s : ℝ} :
    CircleSobolev s ℂ →L[ℝ] CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun := conjSobolev
      map_add' := conjSobolev_add
      map_smul' := fun r u ↦ by
        change conjSobolev ((r : ℂ) • u) = (r : ℂ) • conjSobolev u
        rw [conjSobolev_smul, Complex.conj_ofReal] }
    1 (fun u ↦ by change ‖conjSobolev u‖ ≤ 1 * ‖u‖; rw [one_mul, norm_conjSobolev])

private lemma derivIter_two_conjSobolev (L : ℝ) [Fact (0 < L)] {s t : ℝ} (h : s + (2 : ℕ) ≤ t)
    (u : CircleSobolev t ℂ) :
    derivIter L 2 h (conjSobolev u) = conjSobolev (derivIter L 2 h u) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp only [coeff_derivIter, coeff_conjSobolev, smul_eq_mul, map_mul, map_pow, map_div₀,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat, Int.cast_neg, map_neg, map_intCast]
  congr 1; ring

private lemma conjSobolev_cubicNLSRHS {s : ℝ} (hs : 1 / 2 < s) (u : CircleSobolev s ℂ) :
    conjSobolev (cubicNLSRHS hs u) = -cubicNLSRHS hs (conjSobolev u) := by
  have : Fact (1 / 2 < s) := ⟨hs⟩
  rw [cubicNLSRHS_def, cubicNLSRHS_def, conjSobolev_smul, conjSobolev_mul, conjSobolev_mul,
    conjSobolev_conjSobolev, ← neg_smul]
  congr 1; simp [neg_div, map_ofNat]

private lemma exists_global_classical_with_duhamel (L : ℝ) [Fact (0 < L)]
    (u₀ : CircleSobolev 4 ℂ) :
    ∃ (u uPos uNeg : ℝ → CircleSobolev 4 ℂ),
      IsPeriodicCubicNLSClassicalSolution L u u₀ ∧
      (∀ t, 0 ≤ t → u t = uPos t) ∧
      (∀ t, t ≤ 0 → u t = conjSobolev (uNeg (-t))) ∧
      (∀ T, 0 ≤ T → IsDuhamelSolution L (by norm_num : (1 / 2 : ℝ) < 4) T uPos u₀) ∧
      (∀ T, 0 ≤ T →
        IsDuhamelSolution L (by norm_num : (1 / 2 : ℝ) < 4) T uNeg (conjSobolev u₀)) := by
  obtain ⟨uPos, huPos⟩ := exists_forward_duhamel_h4 L u₀
  obtain ⟨uNeg, huNeg⟩ := exists_forward_duhamel_h4 L (conjSobolev u₀)
  let u : ℝ → CircleSobolev 4 ℂ := fun t ↦ if 0 ≤ t then uPos t else conjSobolev (uNeg (-t))
  have huPos0 : uPos 0 = u₀ := isDuhamelSolution_at_zero le_rfl (huPos 0 le_rfl)
  have huNeg0 : uNeg 0 = conjSobolev u₀ := isDuhamelSolution_at_zero le_rfl (huNeg 0 le_rfl)
  have hu_pos : ∀ t, 0 ≤ t → u t = uPos t := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hu_neg : ∀ t, t ≤ 0 → u t = conjSobolev (uNeg (-t)) := fun t ht ↦ by
    by_cases h0 : 0 ≤ t
    · obtain rfl : t = 0 := le_antisymm ht h0; simp [u, huPos0, huNeg0]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h h0
  have hu_cont : Continuous u := by
    rw [continuous_iff_continuousAt]; intro t₀
    set R : ℝ := |t₀| + 1
    have hR : 0 ≤ R := by positivity
    have hunion : Set.Icc (-R) R = Set.Icc (-R) 0 ∪ Set.Icc 0 R := by
      ext x; simp only [Set.mem_Icc, Set.mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ (le_total x 0).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩),
        fun h ↦ h.elim (fun ⟨a, b⟩ ↦ ⟨a, by linarith⟩) (fun ⟨a, b⟩ ↦ ⟨by linarith, b⟩)⟩
    have hIcc : ContinuousOn u (Set.Icc (-R) R) := by
      rw [hunion]
      exact ContinuousOn.union_of_isClosed
        ((continuous_conjSobolev.comp_continuousOn
          ((huNeg R hR).1.comp continuous_neg.continuousOn fun t ht ↦
            ⟨by linarith [ht.2], by linarith [ht.1]⟩)).congr fun t ht ↦ hu_neg t ht.2)
        ((huPos R hR).1.congr fun t ht ↦ hu_pos t ht.1) isClosed_Icc isClosed_Icc
    exact hIcc.continuousAt
      (Icc_mem_nhds (by linarith [neg_abs_le t₀]) (by linarith [le_abs_self t₀]))
  have hrev_rhs (v : CircleSobolev 4 ℂ) :
      -(conjSobolevCLM (Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) v +
        cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) v))) =
      Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (conjSobolev v) +
        cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (conjSobolev v)) := by
    change -(conjSobolev _) = _
    rw [conjSobolev_add, conjSobolev_smul, Complex.conj_I, neg_smul,
      conjSobolev_cubicNLSRHS, neg_add, neg_neg, neg_neg,
      derivIter_two_conjSobolev, conjSobolev_inclusion]
  have hu_deriv : ∀ t : ℝ, HasDerivAt
      (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u τ))
      (Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u t) +
        cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u t))) t := by
    intro t
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hd_comp : HasDerivAt
          (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uNeg (-τ)))
          (-(Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (uNeg (-t)) +
            cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
              (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uNeg (-t))))) t := by
        simpa only [Function.comp_def, neg_smul, one_smul] using
          (hasDerivAt_of_isDuhamelSolution (huNeg (-t + 1) (by linarith))
            (t := -t) ⟨by linarith, by linarith⟩).scomp t (hasDerivAt_neg t)
      have hd_conj := conjSobolevCLM.hasFDerivAt.comp_hasDerivAt t hd_comp
      rw [map_neg, hrev_rhs] at hd_conj
      rw [hu_neg t hlt.le]
      refine hd_conj.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with τ hτ
      change CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u τ) =
        conjSobolev (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uNeg (-τ)))
      rw [hu_neg τ hτ.le, conjSobolev_inclusion]
    · have hd_right : HasDerivWithinAt
          (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u τ))
          (Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u 0) +
            cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
              (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u 0)))
          (Set.Ici 0) 0 := by
        have h0 := hasDerivWithinAt_zero_of_isDuhamelSolution (T := 1) zero_lt_one
          (huPos 1 zero_le_one)
        rw [← hu_pos 0 le_rfl] at h0
        exact h0.congr (fun τ hτ ↦ by rw [hu_pos τ hτ]) (by rw [hu_pos 0 le_rfl])
      have hd_left : HasDerivWithinAt
          (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u τ))
          (Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u 0) +
            cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
              (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u 0)))
          (Set.Iic 0) 0 := by
        have hneg_map : Set.MapsTo (fun τ : ℝ ↦ -τ) (Set.Iic 0) (Set.Ici 0) :=
          fun τ hτ ↦ neg_nonneg.mpr hτ
        have hcomp0 : HasDerivWithinAt
            (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uNeg (-τ)))
            (-(Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (uNeg 0) +
              cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
                (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uNeg 0))))
            (Set.Iic 0) 0 := by
          have h0 : HasDerivWithinAt
              (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uNeg τ))
              (Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (uNeg 0) +
                cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
                  (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uNeg 0)))
              (Set.Ici 0) (-(0 : ℝ)) := by
            simpa only [neg_zero] using
              hasDerivWithinAt_zero_of_isDuhamelSolution (T := 1) zero_lt_one (huNeg 1 zero_le_one)
          simpa only [Function.comp_def, neg_smul, one_smul] using h0.scomp (0 : ℝ)
            ((hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt (s := Set.Iic 0)) hneg_map
        have hd_conj := conjSobolevCLM.hasFDerivAt.comp_hasDerivWithinAt 0 hcomp0
        rw [map_neg, hrev_rhs, show conjSobolev (uNeg 0) = u 0 by rw [hu_neg 0 le_rfl, neg_zero]]
          at hd_conj
        refine hd_conj.congr (fun τ hτ ↦ ?_) ?_
        · change CircleSobolev.inclusion _ (u τ) = conjSobolev (CircleSobolev.inclusion _ _)
          rw [hu_neg τ hτ, conjSobolev_inclusion]
        · change CircleSobolev.inclusion _ (u 0) = conjSobolev (CircleSobolev.inclusion _ _)
          rw [hu_neg 0 le_rfl, conjSobolev_inclusion]
      have hunion := hd_left.union hd_right
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · have hd_pos := hasDerivAt_of_isDuhamelSolution (huPos (t + 1) (by linarith))
        (t := t) ⟨hgt, by linarith⟩
      rw [← hu_pos t hgt.le] at hd_pos
      refine hd_pos.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with τ hτ
      rw [hu_pos τ hτ.le]
  exact ⟨u, uPos, uNeg, ⟨by rw [hu_pos 0 le_rfl, huPos0], hu_cont, hu_deriv⟩,
    hu_pos, hu_neg, huPos, huNeg⟩

/-- **Global classical $H^4$ well-posedness** for the periodic 1D focusing cubic nonlinear
Schr\"odinger equation: for every $u_0 \in H^4(\mathbb{T}_L; \mathbb{C})$, there exists a global
classical solution $u \in C(\mathbb{R}; H^4) \cap C^1(\mathbb{R}; H^2)$ with $u(0) = u_0$. -/
theorem exists_periodicCubicNLS_classical (L : ℝ) [Fact (0 < L)] (u₀ : CircleSobolev 4 ℂ) :
    ∃ u : ℝ → CircleSobolev 4 ℂ, IsPeriodicCubicNLSClassicalSolution L u u₀ := by
  obtain ⟨u, _, _, hsol, _⟩ := exists_global_classical_with_duhamel L u₀
  exact ⟨u, hsol⟩

end GlobalExistence

/-! ### 6. Uniform $H^2$ Approximation by Global Classical $H^4$ Solutions -/

section H2Approximation

private noncomputable def fourierTrunc4 (u₀ : CircleSobolev 2 ℂ) (k : ℕ) : CircleSobolev 4 ℂ :=
  ∑ n ∈ Finset.Icc (-(k : ℤ)) k, CircleSobolev.single n (u₀.coeff n)

private lemma coeff_fourierTrunc4 (u₀ : CircleSobolev 2 ℂ) (k : ℕ) (n : ℤ) :
    (fourierTrunc4 u₀ k).coeff n =
      if n ∈ Finset.Icc (-(k : ℤ)) k then u₀.coeff n else 0 := by
  unfold fourierTrunc4
  rw [coeff_sum, Finset.sum_apply]
  by_cases hn : n ∈ Finset.Icc (-(k : ℤ)) k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, Finset.sum_eq_single n]
    · simp
    · intro m _ hmn; simp [Pi.single_eq_of_ne (Ne.symm hmn)]
    · intro h; exact absurd hn h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hnm : n ≠ m := fun h ↦ hn (h ▸ hm)
    simp [Pi.single_eq_of_ne hnm]

private lemma norm_inclusion_fourierTrunc4_le {s : ℝ} (hs2 : s ≤ 2) (u₀ : CircleSobolev 2 ℂ)
    (k : ℕ) :
    ‖CircleSobolev.inclusion (hs2.trans (by norm_num : (2 : ℝ) ≤ 4)) (fourierTrunc4 u₀ k)‖ ≤
      ‖CircleSobolev.inclusion hs2 u₀‖ := by
  simpa only [one_mul] using CircleSobolev.norm_le_of_forall_le
    (a := CircleSobolev.inclusion hs2 u₀)
    (b := CircleSobolev.inclusion (hs2.trans (by norm_num : (2 : ℝ) ≤ 4)) (fourierTrunc4 u₀ k))
    (C := 1) fun n ↦ by
      rw [one_mul, coeff_inclusion, coeff_inclusion, coeff_fourierTrunc4]
      split_ifs
      · exact le_rfl
      · rw [norm_zero, mul_zero]; exact mul_nonneg (weight_nonneg _ _) (norm_nonneg _)

private lemma tendsto_inclusion_fourierTrunc4 (u₀ : CircleSobolev 2 ℂ) :
    Tendsto
      (fun k : ℕ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (fourierTrunc4 u₀ k))
      atTop (𝓝 u₀) := by
  refine tendsto_of_tendsto_coeff
    (bound := fun n ↦ weight (2 * (2 : ℝ)) n * ‖u₀.coeff n‖ ^ 2)
    (hasSum_norm_sq u₀).summable (fun n ↦ ?_) (Filter.Eventually.of_forall fun k n ↦ ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop n.natAbs] with k hk
    rw [coeff_inclusion, coeff_fourierTrunc4, ite_eq_left_iff.mpr]
    intro hmem
    refine absurd (Finset.mem_Icc.mpr ?_) hmem
    have habs : (n.natAbs : ℤ) ≤ (k : ℤ) := Int.ofNat_le.mpr hk
    constructor <;> omega
  · have hws : weight 2 n ^ 2 = weight (2 * (2 : ℝ)) n := by rw [sq, ← weight_add, two_mul]
    rw [mul_pow, hws, coeff_inclusion, coeff_fourierTrunc4]
    split_ifs
    · rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (weight_nonneg _ _) (sq_nonneg _)
    · rw [zero_sub, norm_neg]

/-- **Global $H^2$ solution via uniform $H^4$ approximation**: for every $u_0 \in H^2(\mathbb{T}_L;
\mathbb{C})$, there exists $u \in C(\mathbb{R}; H^2)$ with $u(0) = u_0$ approximated uniformly on
every compact time interval $[-T, T]$ by global classical $H^4$ solutions. -/
theorem exists_periodicCubicNLS_h2_approx (L : ℝ) [Fact (0 < L)] (u₀ : CircleSobolev 2 ℂ) :
    ∃ (u : ℝ → CircleSobolev 2 ℂ) (uSeq : ℕ → ℝ → CircleSobolev 4 ℂ)
      (u₀Seq : ℕ → CircleSobolev 4 ℂ),
      u 0 = u₀ ∧
      Continuous u ∧
      (∀ k, IsPeriodicCubicNLSClassicalSolution L (uSeq k) (u₀Seq k)) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Set.Icc (-T) T,
        ‖CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uSeq k t) - u t‖ < ε) := by
  let u₀Seq : ℕ → CircleSobolev 4 ℂ := fourierTrunc4 u₀
  choose uSeq uPos uNeg hsol hpos hneg hduhPos hduhNeg using
    fun k : ℕ ↦ exists_global_classical_with_duhamel L (u₀Seq k)
  obtain ⟨K₂, hK₂, hbd2⟩ := norm_hs_le_of_isDuhamelSolution (L := L) (s := 2)
    (by norm_num) (by norm_num)
  set r₁ : ℝ := ‖CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₀‖
  have hu₀_h1 (k : ℕ) : ‖CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (u₀Seq k)‖ ≤ r₁ :=
    norm_inclusion_fourierTrunc4_le (by norm_num : (1 : ℝ) ≤ 2) u₀ k
  have hu₀_h2 (k : ℕ) : ‖CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u₀Seq k)‖ ≤ ‖u₀‖ := by
    simpa only [inclusion_refl] using norm_inclusion_fourierTrunc4_le le_rfl u₀ k
  have hconv0 := tendsto_inclusion_fourierTrunc4 u₀
  have hdiff_unif : ∀ T : ℝ, 0 ≤ T →
      ∃ C > 0, ∀ k m : ℕ, ∀ t ∈ Set.Icc (-T) T,
        ‖CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uSeq k t) -
          CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uSeq m t)‖ ≤
        C * ‖CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u₀Seq k) -
          CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u₀Seq m)‖ := by
    intro T hT
    set R₂ : ℝ := ‖u₀‖ * Real.exp (K₂ * h1APrioriBound L r₁ ^ 2 * T)
    set C : ℝ := Real.exp ((3 / 2 * mulConst 2 ^ 2 * R₂ ^ 2) * T)
    refine ⟨C, Real.exp_pos _, fun k m t ht ↦ ?_⟩
    have hR₂_pos (j : ℕ) : ∀ τ ∈ Set.Icc 0 T,
        ‖CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uPos j τ)‖ ≤ R₂ := fun τ hτ ↦
      (hbd2 (hduhPos j T hT) (hu₀_h1 j) τ hτ).trans
        (by dsimp only [R₂]; gcongr; exacts [hu₀_h2 j, hτ.2])
    have hR₂_neg (j : ℕ) : ∀ τ ∈ Set.Icc 0 T,
        ‖CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uNeg j τ)‖ ≤ R₂ := fun τ hτ ↦ by
      have h1j : ‖CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (conjSobolev (u₀Seq j))‖ ≤
          r₁ := by rw [← conjSobolev_inclusion, norm_conjSobolev]; exact hu₀_h1 j
      have h2j : ‖CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (conjSobolev (u₀Seq j))‖ ≤
          ‖u₀‖ := by rw [← conjSobolev_inclusion, norm_conjSobolev]; exact hu₀_h2 j
      exact (hbd2 (hduhNeg j T hT) h1j τ hτ).trans (by dsimp only [R₂]; gcongr; exact hτ.2)
    rcases le_total 0 t with ht_pos | ht_neg
    · rw [hpos k t ht_pos, hpos m t ht_pos]
      have hd := duhamel_diff_le (by positivity)
        (isDuhamelSolution_inclusion (by norm_num : (1 / 2 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 4)
          (hduhPos k T hT))
        (isDuhamelSolution_inclusion (by norm_num : (1 / 2 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 4)
          (hduhPos m T hT)) (hR₂_pos k) (hR₂_pos m) (t := t) ⟨ht_pos, ht.2⟩
      have hexp : Real.exp ((3 / 2 * mulConst 2 ^ 2 * R₂ ^ 2) * t) ≤ C := by
        dsimp only [C]; gcongr; exact ht.2
      rw [mul_comm C]; exact hd.trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
    · rw [hneg k t ht_neg, hneg m t ht_neg, ← conjSobolev_inclusion, ← conjSobolev_inclusion,
        ← conjSobolev_sub, norm_conjSobolev]
      have hd := duhamel_diff_le (by positivity)
        (isDuhamelSolution_inclusion (by norm_num : (1 / 2 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 4)
          (hduhNeg k T hT))
        (isDuhamelSolution_inclusion (by norm_num : (1 / 2 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 4)
          (hduhNeg m T hT)) (hR₂_neg k) (hR₂_neg m) (t := -t) ⟨by linarith, by linarith [ht.1]⟩
      rw [← conjSobolev_inclusion, ← conjSobolev_inclusion, ← conjSobolev_sub,
        norm_conjSobolev] at hd
      have hexp : Real.exp ((3 / 2 * mulConst 2 ^ 2 * R₂ ^ 2) * (-t)) ≤ C := by
        dsimp only [C]; gcongr; linarith [ht.1]
      rw [mul_comm C]; exact hd.trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
  have hpt_conv (t : ℝ) : ∃ y : CircleSobolev 2 ℂ,
      Tendsto (fun k ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uSeq k t))
        atTop (𝓝 y) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨C, hC, hbd⟩ := hdiff_unif |t| (abs_nonneg t)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hconv0.cauchySeq (ε / C) (div_pos hε hC)
    refine ⟨N, fun k hk m hm ↦ ?_⟩; rw [dist_eq_norm]
    calc ‖_‖ ≤ C * ‖CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u₀Seq k) -
            CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u₀Seq m)‖ :=
          hbd k m t ⟨neg_abs_le t, le_abs_self t⟩
      _ < C * (ε / C) := by gcongr; simpa [dist_eq_norm] using hN k hk m hm
      _ = ε := mul_div_cancel₀ ε hC.ne'
  choose u hu_lim using hpt_conv
  have hunif : ∀ T : ℝ, 0 ≤ T → ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Set.Icc (-T) T,
      ‖CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uSeq k t) - u t‖ < ε := by
    intro T hT ε hε; obtain ⟨C, hC, hbd⟩ := hdiff_unif T hT
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv0 (ε / (2 * C)) (by positivity)
    refine ⟨N, fun k hk t ht ↦ ?_⟩
    have hle_lim : ‖CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uSeq k t) - u t‖ ≤
        C * ‖CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u₀Seq k) - u₀‖ :=
      le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (hu_lim t)).norm)
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub hconv0).norm)
        (Filter.Eventually.of_forall fun m ↦ hbd k m t ht)
    have hdist : ‖CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u₀Seq k) - u₀‖ <
        ε / (2 * C) := by simpa [dist_eq_norm] using hN k hk
    calc ‖_‖ ≤ C * ‖CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u₀Seq k) - u₀‖ := hle_lim
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hdist hC
      _ = ε / 2 := by field_simp [hC.ne']
      _ < ε := half_lt_self hε
  have hu0 : u 0 = u₀ := by
    have hlim0 := hu_lim 0
    rw [show (fun k ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uSeq k 0)) =
        fun k ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u₀Seq k) from
      funext fun k ↦ by rw [(hsol k).1]] at hlim0
    exact tendsto_nhds_unique hlim0 hconv0
  have hu_cont : Continuous u := by
    rw [continuous_iff_continuousAt]; intro t₀; set T : ℝ := |t₀| + 1
    have htu : TendstoUniformlyOn
        (fun k t ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uSeq k t))
        u atTop (Set.Icc (-T) T) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨N, hN⟩ := hunif T (by positivity) ε hε
      filter_upwards [Filter.eventually_ge_atTop N] with k hk t ht
      rw [dist_comm, dist_eq_norm]; exact hN k hk t ht
    exact (htu.continuousOn (Filter.Eventually.of_forall fun k ↦
      ((CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)).continuous.comp
        (hsol k).2.1).continuousOn).frequently).continuousAt
      (Icc_mem_nhds (by linarith [neg_abs_le t₀]) (by linarith [le_abs_self t₀]))
  exact ⟨u, uSeq, u₀Seq, hu0, hu_cont, hsol, hunif⟩

end H2Approximation

end VortexFilament

end
