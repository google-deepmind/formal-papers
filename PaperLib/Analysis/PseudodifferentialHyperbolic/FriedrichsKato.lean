module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SobolevOperators
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.PseudodifferentialHyperbolic.HyperbolicEnergy
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Friedrichs–Kato Global `H^s` Well-Posedness for Linear Symmetric Hyperbolic Systems

This module completes the proof of the Friedrichs–Kato theorem on `[0, T] × ℝ^d` for uniformly
coercive smooth linear symmetric hyperbolic systems `(A₀, A, B)` at arbitrary real Sobolev
regularity `s ≥ 1`:

1. **Classical time-derivative operator & integral-limit passage** (`classicalDt`,
   `classicalDt_ae_pde`, `exists_uniform_limit_Icc`, `hasDerivWithinAt_of_uniform_integral_limit`):
   reconstructs `∂_t U = A₀⁻¹ (F - B U - ∑_j A_j ∂_j U)` in `H^{s - 1}` and upgrades uniform
   limits of integral identities to `HasDerivWithinAt` on `[0, T]`.
2. **Smooth-data existence (`H^{s + 2}` → `H^s`)**: solves the Friedrichs-mollified ODEs in
   `H^{s + 2}` for `ε_n = (n + 1)⁻¹` via `exists_linear_ode_solution_Icc`, gets uniform `H^{s + 2}`
   bounds via `exists_uniform_reg_energy_constants`, proves the projected `H^s` approximations are
   uniformly Cauchy in `C([0, T], H^s)` with `O(ε_n + ε_m)` residual via
   `norm_sub_mollifierCLM_le_of_inclusion`, and passes to a classical `H^s` solution obeying the
   exact `(C_E, γ)` energy estimate.
3. **General `H^s` well-posedness** (`friedrichsKato_linear_symmetricHyperbolic_core`,
   `friedrichsKato_linear_symmetricHyperbolic_aux`): lifts general data `(U₀, F)` into `H^{s + 2}`
   using `mollifierLiftCLM`, proves uniform Cauchyness in `C([0, T], H^s)` via
   `unique_classical_solution_core`, `tendsto_mollifierCLM_zero`, and
   `uniform_tendsto_mollifierCLM_on_Icc`, and passes to the unique classical `H^s` solution.

## Main declarations

* `TauCeti.friedrichsKato_linear_symmetricHyperbolic_aux`
-/

noncomputable section

open MeasureTheory Filter Real FourierTransform Set
open BesselPotentialSpace (inclusion besselLineDerivCLM toLpₗᵢ)
open EuclideanSpace (single)
open scoped ENNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace InnerProductSpace
  LineDeriv ContDiff Topology

namespace TauCeti

section FriedrichsKatoProof

variable {d M : ℕ} {T c₀ C₀ : ℝ}
  {A₀ : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
  {A : Fin d → ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
  {B : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}

/-! ### Part 1: Integral-limit helpers and classical `H^{s - 1}` time derivative -/

/-- Fundamental theorem of calculus (integral form) for `HasDerivWithinAt` on `[0, T]` with
continuous derivative in any real Banach space. -/
private lemma eq_add_integral_of_hasDerivWithinAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {g g' : ℝ → X}
    (hg'_cont : ContinuousOn g' (Icc 0 T))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (g' t) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    g t = g 0 + ∫ τ in (0 : ℝ)..t, g' τ := by
  let diff : ℝ → X := fun τ ↦ g τ - (g 0 + ∫ s in (0 : ℝ)..τ, g' s)
  have hd0 : ∀ τ ∈ Icc 0 T, HasDerivWithinAt diff 0 (Icc 0 T) τ := fun τ hτ ↦ by
    have hint := (hasDerivWithinAt_const τ (Icc 0 T) (g 0)).add
      (TauCeti.intervalIntegral.hasDerivWithinAt_integral hg'_cont ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ)
    rw [zero_add] at hint
    have hsub := (hderiv τ hτ).sub (hint.congr (fun _ _ ↦ rfl) rfl)
    rwa [sub_self] at hsub
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd0 (C := 0)
    (fun τ _ ↦ by simp) (convex_Icc 0 T) ⟨le_rfl, ht.1.trans ht.2⟩ ht
  rw [zero_mul] at hmvt
  have hdiff0 : diff 0 = 0 := by simp [diff]
  rw [hdiff0, sub_zero] at hmvt
  have hzero : diff t = 0 := norm_eq_zero.mp (le_antisymm hmvt (norm_nonneg _))
  exact sub_eq_zero.mp hzero

/-- Uniformly Cauchy sequences of `ContinuousOn (·) (Icc 0 T)` functions into a Banach space
converge uniformly on `[0, T]` to a function continuous on `[0, T]`. -/
private lemma exists_uniform_limit_Icc {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (hT : 0 < T) {f : ℕ → ℝ → X} (hf_cont : ∀ n, ContinuousOn (f n) (Icc 0 T))
    (hf_cauchy : ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc 0 T, ‖f n t - f m t‖ < η) :
    ∃ L : ℝ → X, ContinuousOn L (Icc 0 T) ∧
      ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T, ‖f n t - L t‖ < η := by
  let I : Type := Icc (0 : ℝ) T
  let clampI : ℝ → I := Set.projIcc (0 : ℝ) T hT.le
  let seq : ℕ → C(I, X) := fun n ↦
    ⟨fun t ↦ f n t.val, continuousOn_iff_continuous_domRestrict.mp (hf_cont n)⟩
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨N, hN⟩ := hf_cauchy (η / 2) (by linarith)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have hle : ‖seq n - seq m‖ ≤ η / 2 :=
      (ContinuousMap.norm_le (seq n - seq m) (by linarith)).mpr fun t ↦
        (hN n hn m hm t.val t.property).le
    linarith
  obtain ⟨LC, hLC⟩ := cauchySeq_tendsto_of_complete hcauchy
  let L : ℝ → X := fun t ↦ LC (clampI t)
  refine ⟨L, (LC.continuous.comp continuous_projIcc).continuousOn, fun η hη ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hLC η hη
  refine ⟨N, fun n hn t ht ↦ ?_⟩
  have h1 := hN n hn
  rw [dist_eq_norm] at h1
  have hcl : clampI t = ⟨t, ht⟩ := Set.projIcc_of_mem hT.le ht
  have hpt : ‖f n t - L t‖ = ‖(seq n - LC) ⟨t, ht⟩‖ := by
    change ‖f n t - LC (clampI t)‖ = ‖f n t - LC ⟨t, ht⟩‖
    rw [hcl]
  rw [hpt]
  exact (ContinuousMap.norm_coe_le_norm (seq n - LC) ⟨t, ht⟩).trans_lt h1

/-- Passage to the limit in an integral identity on `[0, T]` yields `HasDerivWithinAt`. -/
private lemma hasDerivWithinAt_of_uniform_integral_limit {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hT : 0 < T)
    {g : ℕ → ℝ → X} {dg : ℕ → ℝ → X} {G dG : ℝ → X}
    (hdG_cont : ContinuousOn dG (Icc 0 T))
    (hdg_cont : ∀ n, ContinuousOn (dg n) (Icc 0 T))
    (hint : ∀ n, ∀ t ∈ Icc 0 T, g n t = g n 0 + ∫ τ in (0 : ℝ)..t, dg n τ)
    (hg_unif : ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T, ‖g n t - G t‖ < η)
    (hdg_unif : ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T, ‖dg n t - dG t‖ < η) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt G (dG t) (Icc 0 T) t := by
  have hG_int : ∀ t ∈ Icc 0 T, G t = G 0 + ∫ τ in (0 : ℝ)..t, dG τ := fun t ht ↦ by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [dist_eq_norm]
    obtain ⟨N₁, hN₁⟩ := hg_unif (ε / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := hdg_unif (ε / (3 * (T + 1))) (div_pos hε (by positivity))
    let n : ℕ := max N₁ N₂
    have hn₁ : N₁ ≤ n := le_max_left _ _
    have hn₂ : N₂ ≤ n := le_max_right _ _
    have hdiff : G t - (G 0 + ∫ τ in (0 : ℝ)..t, dG τ) =
        (G t - g n t) + (g n 0 - G 0) +
          ((∫ τ in (0 : ℝ)..t, dg n τ) - ∫ τ in (0 : ℝ)..t, dG τ) := by
      rw [hint n t ht]; abel
    rw [hdiff]
    have h1 : ‖G t - g n t‖ < ε / 3 := by rw [norm_sub_rev]; exact hN₁ n hn₁ t ht
    have h2 : ‖g n 0 - G 0‖ < ε / 3 := hN₁ n hn₁ 0 ⟨le_rfl, hT.le⟩
    have h3 : ‖(∫ τ in (0 : ℝ)..t, dg n τ) - ∫ τ in (0 : ℝ)..t, dG τ‖ ≤ ε / 3 := by
      rw [← intervalIntegral.integral_sub
        (((hdg_cont n).mono (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht)).intervalIntegrable)
        ((hdG_cont.mono (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht)).intervalIntegrable)]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun τ ↦ dg n τ - dG τ) (C := ε / (3 * (T + 1))) (a := (0 : ℝ)) (b := t)
        fun τ hτ ↦ by
          rw [uIoc_of_le ht.1] at hτ
          exact (hN₂ n hn₂ τ ⟨hτ.1.le, hτ.2.trans ht.2⟩).le
      refine hbd.trans ?_
      rw [sub_zero, abs_of_nonneg ht.1]
      have hpos : 0 < 3 * (T + 1) := by positivity
      have hle : t ≤ T + 1 := by linarith [ht.2]
      calc ε / (3 * (T + 1)) * t
          ≤ ε / (3 * (T + 1)) * (T + 1) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = ε / 3 := by field_simp [show T + 1 ≠ 0 by linarith]
    have htri : ∀ a b c : X, ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := fun a b c ↦
      (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
    linarith [htri (G t - g n t) (g n 0 - G 0)
      ((∫ τ in (0 : ℝ)..t, dg n τ) - ∫ τ in (0 : ℝ)..t, dG τ)]
  intro t ht
  have hF_deriv : HasDerivWithinAt (fun s : ℝ ↦ G 0 + ∫ τ in (0 : ℝ)..s, dG τ)
      (dG t) (Icc 0 T) t := by
    have hadd := (hasDerivWithinAt_const t (Icc 0 T) (G 0)).add
      (TauCeti.intervalIntegral.hasDerivWithinAt_integral hdG_cont ⟨le_rfl, hT.le⟩ ht)
    rw [zero_add] at hadd
    exact hadd.congr (fun _ _ ↦ rfl) rfl
  exact hF_deriv.congr (fun s hs ↦ hG_int s hs) (hG_int t ht)

/-- Classical `H^{s - 1}` time derivative reconstructed algebraically from the PDE:
`dtU(t) := A₀(t)⁻¹ (F(t) - B(t) U(t) - ∑_j A_j(t) ∂_j U(t))`. -/
def IsUniformHyperbolic.classicalDt (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {s : ℝ} (hs : 1 ≤ s) (F U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)) (t : ℝ) :
    Fin M → H^{s - 1}(CoordinateSpace d, ℂ) :=
  h.A₀InvMatCLM (sub_nonneg.mpr hs) t
    ((fun α ↦ inclusion (sub_le_self s zero_le_one) (F t α)) -
      h.BMatCLM (sub_nonneg.mpr hs) t (fun α ↦ inclusion (sub_le_self s zero_le_one) (U t α)) -
      ∑ j : Fin d, h.AMatCLM (sub_nonneg.mpr hs) j t
        (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U t β)))

private lemma IsUniformHyperbolic.classicalDt_sub (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {s : ℝ} (hs : 1 ≤ s) (F₁ F₂ U₁ U₂ : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)) (t : ℝ) :
    h.classicalDt hs F₁ U₁ t - h.classicalDt hs F₂ U₂ t =
      h.classicalDt hs (fun σ ↦ F₁ σ - F₂ σ) (fun σ ↦ U₁ σ - U₂ σ) t := by
  rw [IsUniformHyperbolic.classicalDt, IsUniformHyperbolic.classicalDt,
    IsUniformHyperbolic.classicalDt, ← map_sub]
  congr 1
  have h1 : (fun α ↦ inclusion (sub_le_self s zero_le_one) (U₁ t α)) -
      (fun α ↦ inclusion (sub_le_self s zero_le_one) (U₂ t α)) =
      fun α ↦ inclusion (sub_le_self s zero_le_one) ((U₁ t - U₂ t) α) := by
    funext α; simp [map_sub]
  have h2 : ∀ j : Fin d,
      (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₁ t β)) -
      (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₂ t β)) =
      fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) ((U₁ t - U₂ t) β) := fun j ↦ by
    funext β; simp [map_sub]
  have hB : h.BMatCLM (sub_nonneg.mpr hs) t
        (fun α ↦ inclusion (sub_le_self s zero_le_one) (U₁ t α)) -
      h.BMatCLM (sub_nonneg.mpr hs) t
        (fun α ↦ inclusion (sub_le_self s zero_le_one) (U₂ t α)) =
      h.BMatCLM (sub_nonneg.mpr hs) t
        (fun α ↦ inclusion (sub_le_self s zero_le_one) ((U₁ t - U₂ t) α)) := by
    rw [← map_sub, h1]
  have hA : (∑ j : Fin d, h.AMatCLM (sub_nonneg.mpr hs) j t
        (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₁ t β))) -
      (∑ j : Fin d, h.AMatCLM (sub_nonneg.mpr hs) j t
        (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₂ t β))) =
      ∑ j : Fin d, h.AMatCLM (sub_nonneg.mpr hs) j t
        (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) ((U₁ t - U₂ t) β)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← map_sub, h2 j]
  have hF : (fun α ↦ inclusion (sub_le_self s zero_le_one) (F₁ t α)) -
      (fun α ↦ inclusion (sub_le_self s zero_le_one) (F₂ t α)) =
      fun α ↦ inclusion (sub_le_self s zero_le_one) ((F₁ t - F₂ t) α) := by
    funext α; simp [map_sub]
  rw [← hF, ← hB, ← hA]
  abel

private lemma IsUniformHyperbolic.continuousOn_classicalDt (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {s : ℝ} (hs : 1 ≤ s) {F U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    (hF : ContinuousOn F (Icc 0 T)) (hU : ContinuousOn U (Icc 0 T)) :
    ContinuousOn (h.classicalDt hs F U) (Icc 0 T) := by
  have hs_sub : 0 ≤ s - 1 := sub_nonneg.mpr hs
  let incV : (Fin M → H^{s}(CoordinateSpace d, ℂ)) →L[ℂ]
      (Fin M → H^{s - 1}(CoordinateSpace d, ℂ)) :=
    ContinuousLinearMap.pi fun α ↦
      inclusion (sub_le_self s zero_le_one) ∘L ContinuousLinearMap.proj α
  let derV : Fin d → (Fin M → H^{s}(CoordinateSpace d, ℂ)) →L[ℂ]
      (Fin M → H^{s - 1}(CoordinateSpace d, ℂ)) := fun j ↦
    ContinuousLinearMap.pi fun α ↦
      besselLineDerivCLM s (single j (1 : ℝ)) ∘L ContinuousLinearMap.proj α
  have hF_inc : ContinuousOn (fun t ↦ incV (F t)) (Icc 0 T) :=
    incV.continuous.comp_continuousOn hF
  have hU_inc : ContinuousOn (fun t ↦ incV (U t)) (Icc 0 T) :=
    incV.continuous.comp_continuousOn hU
  have hB : ContinuousOn (fun t ↦ h.BMatCLM hs_sub t (incV (U t))) (Icc 0 T) :=
    (h.continuousOn_BMatCLM hs_sub).clm_apply hU_inc
  have hA : ContinuousOn (fun t ↦ ∑ j : Fin d, h.AMatCLM hs_sub j t (derV j (U t))) (Icc 0 T) :=
    continuousOn_finsetSum _ fun j _ ↦
      (h.continuousOn_AMatCLM hs_sub j).clm_apply ((derV j).continuous.comp_continuousOn hU)
  exact (h.continuousOn_A₀InvMatCLM hs_sub).clm_apply ((hF_inc.sub hB).sub hA)

private lemma IsUniformHyperbolic.exists_classicalDt_lip (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {s : ℝ} (hs : 1 ≤ s) :
    ∃ L_dt : ℝ, 0 ≤ L_dt ∧ ∀ (F₁ F₂ U₁ U₂ : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)),
      ∀ t ∈ Icc 0 T,
        ‖h.classicalDt hs F₁ U₁ t - h.classicalDt hs F₂ U₂ t‖ ≤
          L_dt * (‖U₁ t - U₂ t‖ + ‖F₁ t - F₂ t‖) := by
  have hs_sub : 0 ≤ s - 1 := sub_nonneg.mpr hs
  obtain ⟨K, hK0, hK⟩ := h.exists_uniform_coeff_bounds hs_sub
  let C_in : ℝ := 1 + (M : ℝ) * K + (d : ℝ) * (M : ℝ) * K * (2 * π)
  refine ⟨(M : ℝ) * K * C_in, by positivity, fun F₁ F₂ U₁ U₂ t ht ↦ ?_⟩
  let r₁ : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) :=
    (fun α ↦ inclusion (sub_le_self s zero_le_one) (F₁ t α)) -
      h.BMatCLM hs_sub t (fun α ↦ inclusion (sub_le_self s zero_le_one) (U₁ t α)) -
      ∑ j : Fin d, h.AMatCLM hs_sub j t
        (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₁ t β))
  let r₂ : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) :=
    (fun α ↦ inclusion (sub_le_self s zero_le_one) (F₂ t α)) -
      h.BMatCLM hs_sub t (fun α ↦ inclusion (sub_le_self s zero_le_one) (U₂ t α)) -
      ∑ j : Fin d, h.AMatCLM hs_sub j t
        (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₂ t β))
  have hsub : h.classicalDt hs F₁ U₁ t - h.classicalDt hs F₂ U₂ t =
      h.A₀InvMatCLM hs_sub t (r₁ - r₂) := by
    rw [IsUniformHyperbolic.classicalDt, IsUniformHyperbolic.classicalDt, ← map_sub]
  rw [hsub]
  have hr_bd : ‖r₁ - r₂‖ ≤ C_in * (‖U₁ t - U₂ t‖ + ‖F₁ t - F₂ t‖) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun α ↦ ?_
    have hsplit : (r₁ - r₂) α =
        inclusion (sub_le_self s zero_le_one) (F₁ t α - F₂ t α) -
          h.BMatCLM hs_sub t
            (fun β ↦ inclusion (sub_le_self s zero_le_one) (U₁ t β - U₂ t β)) α -
          ∑ j : Fin d, h.AMatCLM hs_sub j t
            (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₁ t β - U₂ t β)) α := by
      have h1 : (fun β ↦ inclusion (sub_le_self s zero_le_one) (U₁ t β)) -
          (fun β ↦ inclusion (sub_le_self s zero_le_one) (U₂ t β)) =
          fun β ↦ inclusion (sub_le_self s zero_le_one) (U₁ t β - U₂ t β) := by
        funext β; simp only [Pi.sub_apply, map_sub]
      have h2 : ∀ j : Fin d, (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₁ t β)) -
          (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₂ t β)) =
          fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₁ t β - U₂ t β) := fun j ↦ by
        funext β; simp only [Pi.sub_apply, map_sub]
      have hBsub : h.BMatCLM hs_sub t (fun β ↦ inclusion (sub_le_self s zero_le_one) (U₁ t β)) α -
          h.BMatCLM hs_sub t (fun β ↦ inclusion (sub_le_self s zero_le_one) (U₂ t β)) α =
          h.BMatCLM hs_sub t
            (fun β ↦ inclusion (sub_le_self s zero_le_one) (U₁ t β - U₂ t β)) α := by
        rw [← Pi.sub_apply, ← map_sub, h1]
      have hAsub : ∀ j : Fin d,
          h.AMatCLM hs_sub j t (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₁ t β)) α -
          h.AMatCLM hs_sub j t (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₂ t β)) α =
          h.AMatCLM hs_sub j t
            (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₁ t β - U₂ t β)) α := fun j ↦ by
        rw [← Pi.sub_apply, ← map_sub, h2 j]
      have hAsum : (∑ j : Fin d, h.AMatCLM hs_sub j t
            (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₁ t β)) α) -
          (∑ j : Fin d, h.AMatCLM hs_sub j t
            (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₂ t β)) α) =
          ∑ j : Fin d, h.AMatCLM hs_sub j t
            (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₁ t β - U₂ t β)) α := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ hAsub j
      simp only [r₁, r₂, Pi.sub_apply, Finset.sum_apply]
      rw [map_sub, ← hBsub, ← hAsum]
      abel
    rw [hsplit]
    have hb1 : ‖inclusion (sub_le_self s zero_le_one) (F₁ t α - F₂ t α)‖ ≤ ‖F₁ t - F₂ t‖ :=
      (BesselPotentialSpace.norm_inclusion_apply_le _ _).trans (norm_le_pi_norm (F₁ t - F₂ t) α)
    have hb2 : ‖h.BMatCLM hs_sub t
          (fun β ↦ inclusion (sub_le_self s zero_le_one) (U₁ t β - U₂ t β)) α‖ ≤
        (M : ℝ) * K * ‖U₁ t - U₂ t‖ := by
      rw [h.BMatCLM_apply]
      calc ‖∑ β : Fin M, h.mulBCLM hs_sub t α β
              (inclusion (sub_le_self s zero_le_one) (U₁ t β - U₂ t β))‖
          ≤ ∑ β : Fin M, ‖h.mulBCLM hs_sub t α β
              (inclusion (sub_le_self s zero_le_one) (U₁ t β - U₂ t β))‖ := norm_sum_le _ _
        _ ≤ ∑ _β : Fin M, K * ‖U₁ t - U₂ t‖ := Finset.sum_le_sum fun β _ ↦
            ((h.mulBCLM hs_sub t α β).le_of_opNorm_le (hK t ht α β).2.2.1 _).trans
              (mul_le_mul_of_nonneg_left
                ((BesselPotentialSpace.norm_inclusion_apply_le _ _).trans
                  (norm_le_pi_norm (U₁ t - U₂ t) β)) hK0)
        _ = (M : ℝ) * K * ‖U₁ t - U₂ t‖ := by simp [mul_assoc]
    have hb3 : ‖∑ j : Fin d, h.AMatCLM hs_sub j t
          (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₁ t β - U₂ t β)) α‖ ≤
        (d : ℝ) * (M : ℝ) * K * (2 * π) * ‖U₁ t - U₂ t‖ := by
      calc ‖∑ j : Fin d, h.AMatCLM hs_sub j t
              (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₁ t β - U₂ t β)) α‖
          ≤ ∑ j : Fin d, ‖h.AMatCLM hs_sub j t
              (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U₁ t β - U₂ t β)) α‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin d, (M : ℝ) * K * (2 * π) * ‖U₁ t - U₂ t‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [h.AMatCLM_apply]
            calc ‖∑ β : Fin M, h.mulACLM hs_sub j t α β
                    (besselLineDerivCLM s (single j (1 : ℝ)) (U₁ t β - U₂ t β))‖
                ≤ ∑ β : Fin M, ‖h.mulACLM hs_sub j t α β
                    (besselLineDerivCLM s (single j (1 : ℝ)) (U₁ t β - U₂ t β))‖ := norm_sum_le _ _
              _ ≤ ∑ _β : Fin M, K * (2 * π * ‖U₁ t - U₂ t‖) := Finset.sum_le_sum fun β _ ↦ by
                  refine ((h.mulACLM hs_sub j t α β).le_of_opNorm_le
                    ((hK t ht α β).2.2.2.2.2.2 j).1 _).trans ?_
                  refine mul_le_mul_of_nonneg_left ?_ hK0
                  have hd1 := (besselLineDerivCLM s (single j (1 : ℝ))).le_of_opNorm_le
                    (BesselPotentialSpace.norm_besselLineDerivCLM_le s (single j (1 : ℝ)))
                    (U₁ t β - U₂ t β)
                  have hsing : ‖single j (1 : ℝ)‖ = 1 := EuclideanSpace.orthonormal_single.1 j
                  rw [hsing, mul_one] at hd1
                  exact hd1.trans
                    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (U₁ t - U₂ t) β) (by positivity))
              _ = (M : ℝ) * K * (2 * π) * ‖U₁ t - U₂ t‖ := by simp; ring
        _ = (d : ℝ) * (M : ℝ) * K * (2 * π) * ‖U₁ t - U₂ t‖ := by simp; ring
    have htri : ∀ x y z : H^{s - 1}(CoordinateSpace d, ℂ), ‖x - y - z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
      fun x y z ↦ (norm_sub_le (x - y) z).trans (add_le_add (norm_sub_le x y) le_rfl)
    have htot := (htri _ _ _).trans (add_le_add (add_le_add hb1 hb2) hb3)
    have hnnU := norm_nonneg (U₁ t - U₂ t)
    have hnnF := norm_nonneg (F₁ t - F₂ t)
    have hMK : 0 ≤ (M : ℝ) * K + (d : ℝ) * (M : ℝ) * K * (2 * π) := by positivity
    dsimp only [C_in]
    nlinarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun α ↦ ?_
  rw [h.A₀InvMatCLM_apply]
  calc ‖∑ β : Fin M, h.mulA₀InvCLM hs_sub t α β ((r₁ - r₂) β)‖
      ≤ ∑ β : Fin M, ‖h.mulA₀InvCLM hs_sub t α β ((r₁ - r₂) β)‖ := norm_sum_le _ _
    _ ≤ ∑ _β : Fin M, K * (C_in * (‖U₁ t - U₂ t‖ + ‖F₁ t - F₂ t‖)) :=
        Finset.sum_le_sum fun β _ ↦
          ((h.mulA₀InvCLM hs_sub t α β).le_of_opNorm_le (hK t ht α β).2.1 _).trans
            (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (r₁ - r₂) β).trans hr_bd) hK0)
    _ = (M : ℝ) * K * C_in * (‖U₁ t - U₂ t‖ + ‖F₁ t - F₂ t‖) := by simp [mul_assoc]

private lemma coeFn_sum_lp_fk {ι : Type*} (s' : Finset ι)
    (g : ι → Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    ((∑ i ∈ s', g i : Lp ℂ 2 volume) : _ → ℂ) =ᵐ[volume] fun x ↦ ∑ i ∈ s', (g i : _ → ℂ) x := by
  classical
  induction s' using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 volume
  | insert a s'' ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s'', g i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- `h.classicalDt hs F U` always satisfies the pointwise-a.e. PDE of
`IsLinearSymmetricHyperbolicSolution` on `[0, T]`. -/
private lemma IsUniformHyperbolic.classicalDt_ae_pde (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {s : ℝ} (hs : 1 ≤ s) (F U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (α : Fin M) :
    ∀ᵐ x : CoordinateSpace d ∂volume,
      (∑ β, A₀ t x α β *
          ((inclusion (sub_nonneg.mpr hs) (h.classicalDt hs F U t β)).toLp : _ → ℂ) x) +
        (∑ j, ∑ β, A j t x α β * ((inclusion (sub_nonneg.mpr hs)
          (besselLineDerivCLM s (single j (1 : ℝ)) (U t β))).toLp : _ → ℂ) x) +
        (∑ β, B t x α β * ((inclusion (zero_le_one.trans hs) (U t β)).toLp : _ → ℂ) x) =
        ((inclusion (zero_le_one.trans hs) (F t α)).toLp : _ → ℂ) x := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hs_sub : 0 ≤ s - 1 := sub_nonneg.mpr hs
  have hpde_hs : h.A₀MatCLM hs_sub t (h.classicalDt hs F U t) +
      (∑ j : Fin d, h.AMatCLM hs_sub j t
        (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (U t β))) +
      h.BMatCLM hs_sub t (fun β ↦ inclusion (sub_le_self s zero_le_one) (U t β)) =
      fun α ↦ inclusion (sub_le_self s zero_le_one) (F t α) := by
    rw [IsUniformHyperbolic.classicalDt, h.A₀MatCLM_apply_A₀InvMatCLM]
    abel
  have hpde_lp :
      (∑ β : Fin M, h.mulA₀L2 t α β (inclusion hs_sub (h.classicalDt hs F U t β)).toLp) +
      (∑ j : Fin d, ∑ β : Fin M, h.mulAL2 j t α β
        (inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (U t β))).toLp) +
      (∑ β : Fin M, h.mulBL2 t α β (inclusion hs0 (U t β)).toLp) =
      (inclusion hs0 (F t α)).toLp := by
    have hpt := congrArg
      (fun z : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) ↦ (inclusion hs_sub (z α)).toLp) hpde_hs
    have hinc_F : inclusion hs_sub (inclusion (sub_le_self s zero_le_one) (F t α)) =
        inclusion hs0 (F t α) := BesselPotentialSpace.ext (by simp)
    have hinc_U : ∀ β, inclusion hs_sub (inclusion (sub_le_self s zero_le_one) (U t β)) =
        inclusion hs0 (U t β) := fun β ↦ BesselPotentialSpace.ext (by simp)
    simp only [Pi.add_apply, Finset.sum_apply, h.A₀MatCLM_apply, h.AMatCLM_apply, h.BMatCLM_apply,
      map_add, map_sum, ← BesselPotentialSpace.toLpₗᵢ_apply] at hpt
    simp only [BesselPotentialSpace.toLpₗᵢ_apply, h.toLp_inclusion_mulA₀CLM,
      h.toLp_inclusion_mulACLM, h.toLp_inclusion_mulBCLM, hinc_F, hinc_U] at hpt
    exact hpt
  let S₁ := ∑ β : Fin M, h.mulA₀L2 t α β (inclusion hs_sub (h.classicalDt hs F U t β)).toLp
  let S₂ := ∑ j : Fin d, ∑ β : Fin M, h.mulAL2 j t α β
    (inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (U t β))).toLp
  let S₃ := ∑ β : Fin M, h.mulBL2 t α β (inclusion hs0 (U t β)).toLp
  have hae_eq : ((S₁ + S₂ + S₃ : Lp ℂ 2 volume) : _ → ℂ) =ᵐ[volume]
      ((inclusion hs0 (F t α)).toLp : _ → ℂ) := by
    rw [hpde_lp]
  filter_upwards [hae_eq, Lp.coeFn_add (S₁ + S₂) S₃, Lp.coeFn_add S₁ S₂,
    coeFn_sum_lp_fk Finset.univ
      (fun β ↦ h.mulA₀L2 t α β (inclusion hs_sub (h.classicalDt hs F U t β)).toLp),
    coeFn_sum_lp_fk Finset.univ (fun j : Fin d ↦ ∑ β : Fin M, h.mulAL2 j t α β
      (inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (U t β))).toLp),
    eventually_all.mpr fun j : Fin d ↦ coeFn_sum_lp_fk Finset.univ (fun β : Fin M ↦
      h.mulAL2 j t α β (inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (U t β))).toLp),
    coeFn_sum_lp_fk Finset.univ (fun β ↦ h.mulBL2 t α β (inclusion hs0 (U t β)).toLp),
    eventually_all.mpr fun β : Fin M ↦
      h.coeFn_mulA₀L2 t α β (inclusion hs_sub (h.classicalDt hs F U t β)).toLp,
    eventually_all.mpr fun j : Fin d ↦ eventually_all.mpr fun β : Fin M ↦
      h.coeFn_mulAL2 j t α β
        (inclusion hs_sub (besselLineDerivCLM s (single j (1 : ℝ)) (U t β))).toLp,
    eventually_all.mpr fun β : Fin M ↦
      h.coeFn_mulBL2 t α β (inclusion hs0 (U t β)).toLp] with x
    heq ha1 ha2 h1 h2 h2j h3 hA0 hAj hB
  rw [← heq, ha1, Pi.add_apply, ha2, Pi.add_apply, h1, h2, h3]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [hA0 β, clampT_of_mem h.hT ht]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [h2j j]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [hAj j β, clampT_of_mem h.hT ht]
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hB β, clampT_of_mem h.hT ht]

/-! ### Part 2: Smooth-data (`H^{s + 2}` → `H^s`) convergence of Friedrichs mollifications -/

/-- `O(ε)` approximation error in `H^s` between the mollified flux `J_ε A_j ∂_j J_ε (inc w₂)`
and the unmollified flux `A_j (∂_j w₂)` for `w₂ ∈ H^{s + 2}`. -/
private lemma IsUniformHyperbolic.exists_mollified_flux_approx_bound
    (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) {s : ℝ} (hs : 1 ≤ s) :
    ∃ C_fl : ℝ, 0 ≤ C_fl ∧ ∀ {ε : ℝ} (hε : 0 < ε) {t : ℝ}, t ∈ Icc 0 T →
      ∀ (j : Fin d) (w₂ : Fin M → H^{s + 2}(CoordinateSpace d, ℂ)) (α : Fin M),
        ‖mollifierCLM s ε
            (h.AMatCLM (zero_le_one.trans hs) j t
              (mollDerivVecCLM s hε j
                (fun β ↦ inclusion (show s ≤ s + 2 by linarith) (w₂ β))) α) -
          h.AMatCLM (zero_le_one.trans hs) j t
            (fun β ↦ inclusion (show s ≤ s + 1 by linarith)
              (inclusion (show s + 1 ≤ s + 2 - 1 by linarith)
                (besselLineDerivCLM (s + 2) (single j (1 : ℝ)) (w₂ β)))) α‖ ≤
          C_fl * ε * vecNorm w₂ := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hs1 : 0 ≤ s + 1 := by linarith
  obtain ⟨K_s, hKs0, hKs⟩ := h.exists_uniform_coeff_bounds hs0
  obtain ⟨K_s1, hKs10, hKs1⟩ := h.exists_uniform_coeff_bounds hs1
  let C_fl : ℝ := (M : ℝ) * (K_s + K_s1) * π
  refine ⟨C_fl, by positivity, fun {ε} hε {t} ht j w₂ α ↦ ?_⟩
  let z₁ : Fin M → H^{s + 1}(CoordinateSpace d, ℂ) := fun β ↦
    inclusion (show s + 1 ≤ s + 2 - 1 by linarith)
      (besselLineDerivCLM (s + 2) (single j (1 : ℝ)) (w₂ β))
  let z_s : Fin M → H^{s}(CoordinateSpace d, ℂ) := fun β ↦
    inclusion (show s ≤ s + 1 by linarith) (z₁ β)
  have hz1_bd : ∀ β : Fin M, ‖z₁ β‖ ≤ 2 * π * vecNorm w₂ := fun β ↦ by
    have h1 := BesselPotentialSpace.norm_inclusion_apply_le (show s + 1 ≤ s + 2 - 1 by linarith)
      (besselLineDerivCLM (s + 2) (single j (1 : ℝ)) (w₂ β))
    have h2 := (besselLineDerivCLM (s + 2) (single j (1 : ℝ))).le_of_opNorm_le
      (BesselPotentialSpace.norm_besselLineDerivCLM_le (s + 2) (single j (1 : ℝ))) (w₂ β)
    have hsing : ‖single j (1 : ℝ)‖ = 1 := EuclideanSpace.orthonormal_single.1 j
    rw [hsing, mul_one] at h2
    exact (h1.trans h2).trans
      (mul_le_mul_of_nonneg_left (norm_apply_le_vecNorm w₂ β) (by positivity))
  have hmoll_eq : ∀ β : Fin M,
      mollDerivCLM s hε j (inclusion (show s ≤ s + 2 by linarith) (w₂ β)) =
        mollifierCLM s ε (z_s β) := fun β ↦ by
    have hinc : inclusion (show s ≤ s + 2 by linarith) (w₂ β) =
        inclusion (show s ≤ s + 1 by linarith)
          (inclusion (show s + 1 ≤ s + 2 by linarith) (w₂ β)) :=
      BesselPotentialSpace.ext (by simp)
    rw [hinc, mollDerivCLM_inclusion_succ]
    congr 1
    exact BesselPotentialSpace.ext (by
      simp [z_s, z₁, BesselPotentialSpace.toDistr_besselLineDerivCLM])
  let mid : H^{s}(CoordinateSpace d, ℂ) := mollifierCLM s ε (h.AMatCLM hs0 j t z_s α)
  have hsplit : mollifierCLM s ε (h.AMatCLM hs0 j t (mollDerivVecCLM s hε j
        (fun β ↦ inclusion (show s ≤ s + 2 by linarith) (w₂ β))) α) -
      h.AMatCLM hs0 j t z_s α =
      (mollifierCLM s ε (h.AMatCLM hs0 j t (mollDerivVecCLM s hε j
          (fun β ↦ inclusion (show s ≤ s + 2 by linarith) (w₂ β))) α) - mid) +
        (mid - h.AMatCLM hs0 j t z_s α) := by abel
  rw [hsplit]
  have h1 : ‖mollifierCLM s ε (h.AMatCLM hs0 j t (mollDerivVecCLM s hε j
        (fun β ↦ inclusion (show s ≤ s + 2 by linarith) (w₂ β))) α) - mid‖ ≤
      (M : ℝ) * K_s * π * ε * vecNorm w₂ := by
    rw [show mid = mollifierCLM s ε (h.AMatCLM hs0 j t z_s α) from rfl, ← map_sub]
    refine ((mollifierCLM s ε).le_of_opNorm_le (norm_mollifierCLM_le_one s ε) _).trans ?_
    rw [one_mul]
    rw [h.AMatCLM_apply, h.AMatCLM_apply, ← Finset.sum_sub_distrib]
    simp_rw [mollDerivVecCLM_apply]
    calc ‖∑ β : Fin M, (h.mulACLM hs0 j t α β
            (mollDerivCLM s hε j (inclusion (show s ≤ s + 2 by linarith) (w₂ β))) -
            h.mulACLM hs0 j t α β (z_s β))‖
        ≤ ∑ β : Fin M, ‖h.mulACLM hs0 j t α β (mollifierCLM s ε (z_s β) - z_s β)‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun β _ ↦ by rw [← map_sub, hmoll_eq β]
      _ ≤ ∑ _β : Fin M, K_s * ((ε / 2) * (2 * π * vecNorm w₂)) := Finset.sum_le_sum fun β _ ↦ by
          refine ((h.mulACLM hs0 j t α β).le_of_opNorm_le
            ((hKs t ht α β).2.2.2.2.2.2 j).1 _).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hKs0
          rw [norm_sub_rev]
          have hap := norm_sub_mollifierCLM_le_of_inclusion s ε (z₁ β)
          rw [abs_of_pos hε] at hap
          exact hap.trans (mul_le_mul_of_nonneg_left (hz1_bd β) (by positivity))
      _ = (M : ℝ) * K_s * π * ε * vecNorm w₂ := by simp; ring
  have h2 : ‖mid - h.AMatCLM hs0 j t z_s α‖ ≤ (M : ℝ) * K_s1 * π * ε * vecNorm w₂ := by
    have hlift : h.AMatCLM hs0 j t z_s α =
        inclusion (show s ≤ s + 1 by linarith) (h.AMatCLM hs1 j t z₁ α) := by
      rw [h.AMatCLM_apply, h.AMatCLM_apply, map_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      exact (h.inclusion_mulACLM hs0 (show s ≤ s + 1 by linarith) j t α β (z₁ β)).symm
    rw [show mid = mollifierCLM s ε (h.AMatCLM hs0 j t z_s α) from rfl, hlift, norm_sub_rev]
    have hap := norm_sub_mollifierCLM_le_of_inclusion s ε (h.AMatCLM hs1 j t z₁ α)
    rw [abs_of_pos hε] at hap
    refine hap.trans ?_
    have hA1 : ‖h.AMatCLM hs1 j t z₁ α‖ ≤ (M : ℝ) * K_s1 * (2 * π * vecNorm w₂) := by
      rw [h.AMatCLM_apply]
      calc ‖∑ β : Fin M, h.mulACLM hs1 j t α β (z₁ β)‖
          ≤ ∑ β : Fin M, ‖h.mulACLM hs1 j t α β (z₁ β)‖ := norm_sum_le _ _
        _ ≤ ∑ _β : Fin M, K_s1 * (2 * π * vecNorm w₂) := Finset.sum_le_sum fun β _ ↦
            ((h.mulACLM hs1 j t α β).le_of_opNorm_le
              ((hKs1 t ht α β).2.2.2.2.2.2 j).1 _).trans
              (mul_le_mul_of_nonneg_left (hz1_bd β) hKs10)
        _ = (M : ℝ) * K_s1 * (2 * π * vecNorm w₂) := by simp [mul_assoc]
    calc ε / 2 * ‖h.AMatCLM hs1 j t z₁ α‖
        ≤ ε / 2 * ((M : ℝ) * K_s1 * (2 * π * vecNorm w₂)) :=
          mul_le_mul_of_nonneg_left hA1 (by positivity)
      _ = (M : ℝ) * K_s1 * π * ε * vecNorm w₂ := by ring
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp only [C_fl]; ring)

/-- Smooth-data (`H^{s + 2}`) existence of a classical `H^s` solution obeying the uniform
`(C_E, γ)` energy estimate. -/
private lemma IsUniformHyperbolic.exists_smooth_data_solution
    (h : IsUniformHyperbolic T c₀ C₀ A₀ A B)
    {s C_E γ : ℝ} (hs : 1 ≤ s) (hCE : 0 < C_E) (hγ : 0 ≤ γ)
    (hReg : ∀ {ε : ℝ} (hε : 0 < ε) {u F : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)},
      ContinuousOn u (Icc 0 T) → ContinuousOn F (Icc 0 T) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt u
        (h.regOpCLM (zero_le_one.trans hs) hε t (u t) +
          h.regForcing (zero_le_one.trans hs) F t) (Icc 0 T) t) →
      ∀ t ∈ Icc 0 T, vecNorm (u t) ≤
        C_E * exp (γ * t) * (vecNorm (u 0) + ∫ τ in (0 : ℝ)..t, vecNorm (F τ)))
    (U₀ : Fin M → H^{s + 2}(CoordinateSpace d, ℂ))
    (F : ℝ → Fin M → H^{s + 2}(CoordinateSpace d, ℂ)) (hF : ContinuousOn F (Icc 0 T)) :
    let U₀_s : Fin M → H^{s}(CoordinateSpace d, ℂ) :=
      fun α ↦ inclusion (show s ≤ s + 2 by linarith) (U₀ α)
    let F_s : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ) :=
      fun t α ↦ inclusion (show s ≤ s + 2 by linarith) (F t α)
    ∃ U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ),
      ContinuousOn U (Icc 0 T) ∧ ContinuousOn (h.classicalDt hs F_s U) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ∀ α, HasDerivWithinAt
        (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α))
        (h.classicalDt hs F_s U t α) (Icc 0 T) t) ∧
      U 0 = U₀_s ∧
      ∀ t ∈ Icc 0 T, vecNorm (U t) ≤
        C_E * exp (γ * t) * (vecNorm U₀_s + ∫ τ in (0 : ℝ)..t, vecNorm (F_s τ)) := by
  intro U₀_s F_s
  have hT0 : 0 ≤ T := h.hT.le
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hs_sub : 0 ≤ s - 1 := sub_nonneg.mpr hs
  have hs2_1 : 1 ≤ s + 2 := by linarith
  have hs2_0 : 0 ≤ s + 2 := by linarith
  let inc2 : (Fin M → H^{s + 2}(CoordinateSpace d, ℂ)) →L[ℂ]
      (Fin M → H^{s}(CoordinateSpace d, ℂ)) :=
    ContinuousLinearMap.pi fun α ↦
      inclusion (show s ≤ s + 2 by linarith) ∘L ContinuousLinearMap.proj α
  have hFs_cont : ContinuousOn F_s (Icc 0 T) := inc2.continuous.comp_continuousOn hF
  let ε : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
  have hε : ∀ n : ℕ, 0 < ε n := fun n ↦ inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  have hode_each : ∀ n : ℕ, ∃ u : ℝ → Fin M → H^{s + 2}(CoordinateSpace d, ℂ),
      ContinuousOn u (Icc 0 T) ∧ u 0 = U₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt u
        (h.regOpCLM hs2_0 (hε n) t (u t) + h.regForcing hs2_0 F t) (Icc 0 T) t := fun n ↦
    exists_linear_ode_solution_Icc h.hT (h.regOpCLM hs2_0 (hε n)) (h.regForcing hs2_0 F)
      (h.continuousOn_regOpCLM hs2_0 (hε n)) (h.continuousOn_regForcing hs2_0 hF) U₀
  choose u hu_cont hu0 hu_deriv using hode_each
  obtain ⟨C₂, γ₂, hC₂0, hγ₂0, hReg₂⟩ := h.exists_uniform_reg_energy_constants hs2_1
  obtain ⟨M_F, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_vecNorm hF)
  let M_F0 : ℝ := max M_F 0
  have hMF0_nn : 0 ≤ M_F0 := le_max_right M_F 0
  have hU0_nn : 0 ≤ vecNorm U₀ := vecNorm_nonneg U₀
  let K₂ : ℝ := C₂ * exp (γ₂ * T) * (vecNorm U₀ + T * M_F0)
  have hK₂_nn : 0 ≤ K₂ := by positivity
  have hu_bd : ∀ n : ℕ, ∀ t ∈ Icc 0 T, vecNorm (u n t) ≤ K₂ := fun n t ht ↦ by
    have hb := hReg₂ (hε n) (hu_cont n) hF (hu_deriv n) t ht
    rw [hu0 n] at hb
    have hint_le : ∫ τ in (0 : ℝ)..t, vecNorm (F τ) ≤ T * M_F0 := by
      have h1 := intervalIntegral.integral_mono_on ht.1
        (((continuousOn_vecNorm hF).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
          ht.1)
        ((continuousOn_const (c := M_F0)).intervalIntegrable_of_Icc (μ := volume) ht.1)
        (fun τ hτ ↦ by
          have hbF := hMF τ ⟨hτ.1, hτ.2.trans ht.2⟩
          rw [Real.norm_of_nonneg (vecNorm_nonneg _)] at hbF
          exact hbF.trans (le_max_left M_F 0))
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ht.2 hMF0_nn)
    have hexp_le : exp (γ₂ * t) ≤ exp (γ₂ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hγ₂0)
    refine hb.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hC₂0.le)
      (add_le_add le_rfl hint_le)
      (add_nonneg (vecNorm_nonneg _)
        (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ vecNorm_nonneg _))
      (by positivity)
  let v : ℕ → ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ) := fun n t ↦ inc2 (u n t)
  have hv_cont : ∀ n, ContinuousOn (v n) (Icc 0 T) := fun n ↦
    inc2.continuous.comp_continuousOn (hu_cont n)
  have hv0 : ∀ n, v n 0 = U₀_s := fun n ↦ by
    funext α
    simp only [v, inc2, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, hu0 n, U₀_s]
  have hinc_reg : ∀ n t (w : Fin M → H^{s + 2}(CoordinateSpace d, ℂ)),
      inc2 (h.regOpCLM hs2_0 (hε n) t w) = h.regOpCLM hs0 (hε n) t (inc2 w) := fun n t w ↦ by
    funext α
    simp only [inc2, h.regOpCLM_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.neg_apply,
      h.A₀InvMatCLM_apply, map_neg, map_sum,
      h.inclusion_mulA₀InvCLM hs0 (show s ≤ s + 2 by linarith)]
    congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    congr 1
    simp only [Pi.add_apply, Finset.sum_apply, mollVecCLM_apply, h.AMatCLM_apply,
      h.BMatCLM_apply, mollDerivVecCLM_apply, map_add, map_sum, inclusion_mollifierCLM,
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      h.inclusion_mulACLM hs0 (show s ≤ s + 2 by linarith),
      h.inclusion_mulBCLM hs0 (show s ≤ s + 2 by linarith),
      inclusion_mollDerivCLM (show s ≤ s + 2 by linarith)]
  have hinc_forc : ∀ t, inc2 (h.regForcing hs2_0 F t) = h.regForcing hs0 F_s t := fun t ↦ by
    funext α
    simp only [inc2, IsUniformHyperbolic.regForcing_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, h.A₀InvMatCLM_apply, map_sum,
      h.inclusion_mulA₀InvCLM hs0 (show s ≤ s + 2 by linarith)]
    rfl
  have hv_deriv : ∀ n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (v n)
      (h.regOpCLM hs0 (hε n) t (v n t) + h.regForcing hs0 F_s t) (Icc 0 T) t := fun n t ht ↦ by
    have hd := (inc2.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hu_deriv n t ht)
    change HasDerivWithinAt (v n)
      (inc2 (h.regOpCLM hs2_0 (hε n) t (u n t) + h.regForcing hs2_0 F t)) (Icc 0 T) t at hd
    rwa [map_add, hinc_reg, hinc_forc] at hd
  obtain ⟨C_fl, hCfl0, hCfl⟩ := h.exists_mollified_flux_approx_bound hs
  let C_res : ℝ := √(M : ℝ) * (d : ℝ) * C_fl * K₂
  have hCres0 : 0 ≤ C_res := by positivity
  have hv_diff : ∀ n m, ∀ t ∈ Icc 0 T,
      vecNorm (v n t - v m t) ≤ C_E * exp (γ * T) * T * C_res * (ε n + ε m) := by
    intro n m t ht
    let G : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ) := fun τ ↦
      ∑ j : Fin d,
        (mollVecCLM s (ε m) (h.AMatCLM hs0 j τ (mollDerivVecCLM s (hε m) j (v m τ))) -
          mollVecCLM s (ε n) (h.AMatCLM hs0 j τ (mollDerivVecCLM s (hε n) j (v m τ))))
    have hG_cont : ContinuousOn G (Icc 0 T) :=
      continuousOn_finsetSum _ fun j _ ↦
        ((mollVecCLM s (ε m)).continuous.comp_continuousOn
          ((h.continuousOn_AMatCLM hs0 j).clm_apply
            ((mollDerivVecCLM s (hε m) j).continuous.comp_continuousOn (hv_cont m)))).sub
        ((mollVecCLM s (ε n)).continuous.comp_continuousOn
          ((h.continuousOn_AMatCLM hs0 j).clm_apply
            ((mollDerivVecCLM s (hε n) j).continuous.comp_continuousOn (hv_cont m))))
    have hw_deriv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun σ ↦ v n σ - v m σ)
        (h.regOpCLM hs0 (hε n) τ (v n τ - v m τ) + h.regForcing hs0 G τ) (Icc 0 T) τ := by
      intro τ hτ
      have hsub := (hv_deriv n τ hτ).sub (hv_deriv m τ hτ)
      refine hsub.congr_deriv ?_
      have hA_eq : h.A₀MatCLM hs0 τ
            ((h.regOpCLM hs0 (hε n) τ (v n τ) + h.regForcing hs0 F_s τ) -
              (h.regOpCLM hs0 (hε m) τ (v m τ) + h.regForcing hs0 F_s τ)) =
          h.A₀MatCLM hs0 τ (h.regOpCLM hs0 (hε n) τ (v n τ - v m τ) + h.regForcing hs0 G τ) := by
        rw [map_sub]
        simp_rw [IsUniformHyperbolic.regForcing_apply, h.A₀MatCLM_apply_reg_rhs]
        simp only [map_sub, Finset.sum_sub_distrib, G]
        abel
      have h1 := congrArg (h.A₀InvMatCLM hs0 τ) hA_eq
      rwa [h.A₀InvMatCLM_apply_A₀MatCLM, h.A₀InvMatCLM_apply_A₀MatCLM] at h1
    have hG_bd : ∀ τ ∈ Icc 0 T, vecNorm (G τ) ≤ C_res * (ε n + ε m) := fun τ hτ ↦ by
      have hpt : ∀ α : Fin M, ‖G τ α‖ ≤ (d : ℝ) * C_fl * K₂ * (ε n + ε m) := fun α ↦ by
        dsimp only [G]
        rw [Finset.sum_apply]
        simp only [Pi.sub_apply, mollVecCLM_apply]
        calc ‖∑ j : Fin d,
                (mollifierCLM s (ε m) (h.AMatCLM hs0 j τ (mollDerivVecCLM s (hε m) j (v m τ)) α) -
                  mollifierCLM s (ε n) (h.AMatCLM hs0 j τ (mollDerivVecCLM s (hε n) j (v m τ)) α))‖
            ≤ ∑ j : Fin d, ‖mollifierCLM s (ε m)
                  (h.AMatCLM hs0 j τ (mollDerivVecCLM s (hε m) j (v m τ)) α) -
                mollifierCLM s (ε n)
                  (h.AMatCLM hs0 j τ (mollDerivVecCLM s (hε n) j (v m τ)) α)‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin d, C_fl * K₂ * (ε n + ε m) := Finset.sum_le_sum fun j _ ↦ by
              let z := h.AMatCLM hs0 j τ (fun β ↦ inclusion (show s ≤ s + 1 by linarith)
                (inclusion (show s + 1 ≤ s + 2 - 1 by linarith)
                  (besselLineDerivCLM (s + 2) (single j (1 : ℝ)) (u m τ β)))) α
              have hvm : v m τ = fun β ↦ inclusion (show s ≤ s + 2 by linarith) (u m τ β) := rfl
              have htri := norm_sub_le_norm_sub_add_norm_sub
                (mollifierCLM s (ε m) (h.AMatCLM hs0 j τ (mollDerivVecCLM s (hε m) j (v m τ)) α))
                z
                (mollifierCLM s (ε n) (h.AMatCLM hs0 j τ (mollDerivVecCLM s (hε n) j (v m τ)) α))
              have hm1 := hCfl (hε m) hτ j (u m τ) α
              have hn1 := hCfl (hε n) hτ j (u m τ) α
              rw [norm_sub_rev z] at htri
              rw [← hvm] at hm1 hn1
              have h1 : C_fl * ε m * vecNorm (u m τ) ≤ C_fl * ε m * K₂ :=
                mul_le_mul_of_nonneg_left (hu_bd m τ hτ) (by positivity)
              have h2 : C_fl * ε n * vecNorm (u m τ) ≤ C_fl * ε n * K₂ :=
                mul_le_mul_of_nonneg_left (hu_bd m τ hτ) (by positivity)
              linarith only [htri, hm1, hn1, h1, h2]
          _ = (d : ℝ) * C_fl * K₂ * (ε n + ε m) := by simp; ring
      have hpi : ‖G τ‖ ≤ (d : ℝ) * C_fl * K₂ * (ε n + ε m) :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr hpt
      exact ((vecNorm_le_sqrt_card_mul_norm (G τ)).trans
        (mul_le_mul_of_nonneg_left hpi (Real.sqrt_nonneg _))).trans_eq (by dsimp only [C_res]; ring)
    have hgr := hReg (hε n) ((hv_cont n).sub (hv_cont m)) hG_cont hw_deriv t ht
    simp only [Pi.sub_apply] at hgr
    have hw0 : vecNorm (v n 0 - v m 0) = 0 := by rw [hv0 n, hv0 m, sub_self, vecNorm_zero]
    rw [hw0, zero_add] at hgr
    have hint_le : ∫ τ in (0 : ℝ)..t, vecNorm (G τ) ≤ T * (C_res * (ε n + ε m)) := by
      have h1 := intervalIntegral.integral_mono_on ht.1
        (((continuousOn_vecNorm hG_cont).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
          ht.1)
        ((continuousOn_const (c := C_res * (ε n + ε m))).intervalIntegrable_of_Icc (μ := volume)
          ht.1)
        (fun τ hτ ↦ hG_bd τ ⟨hτ.1, hτ.2.trans ht.2⟩)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ht.2 (by positivity))
    have hexp_le : exp (γ * t) ≤ exp (γ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hγ)
    refine hgr.trans ?_
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hCE.le) hint_le
      (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ vecNorm_nonneg _) (by positivity)
    exact hmul.trans_eq (by ring)
  have hv_cauchy : ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc 0 T, ‖v n t - v m t‖ < η := by
    intro η hη
    let C_tot : ℝ := C_E * exp (γ * T) * T * C_res + 1
    have hCt : 0 < C_tot := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C_tot / η)
    refine ⟨N, fun n hn m hm t ht ↦ ?_⟩
    have hε_lt : ∀ k ≥ N, ε k < η / (2 * C_tot) := fun k hk ↦ by
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hk_gt : 2 * C_tot / η < ((k + 1 : ℕ) : ℝ) := by
        have h1 : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        push_cast; linarith
      rw [show ε k = 1 / ((k + 1 : ℕ) : ℝ) by simp [ε]]
      rw [div_lt_div_iff₀ hk_pos (by positivity)]
      have h2 := (div_lt_iff₀ hη).mp hk_gt
      linarith
    have hbd := (norm_le_vecNorm (v n t - v m t)).trans (hv_diff n m t ht)
    have h1 := hε_lt n hn
    have h2 := hε_lt m hm
    have hsum_lt : ε n + ε m < η / C_tot := by
      have hadd := add_lt_add h1 h2
      have heq : η / (2 * C_tot) + η / (2 * C_tot) = η / C_tot := by
        have hne : C_tot ≠ 0 := hCt.ne'
        field_simp
        ring
      rwa [heq] at hadd
    have hprod : C_E * exp (γ * T) * T * C_res * (ε n + ε m) < C_tot * (η / C_tot) := by
      have hlt : C_E * exp (γ * T) * T * C_res < C_tot := by dsimp only [C_tot]; linarith
      calc C_E * exp (γ * T) * T * C_res * (ε n + ε m)
          ≤ C_tot * (ε n + ε m) := mul_le_mul_of_nonneg_right hlt.le (by positivity)
        _ < C_tot * (η / C_tot) := mul_lt_mul_of_pos_left hsum_lt hCt
    rw [mul_div_cancel₀ _ hCt.ne'] at hprod
    exact lt_of_le_of_lt hbd hprod
  obtain ⟨U, hU_cont, hU_unif⟩ := exists_uniform_limit_Icc h.hT hv_cont hv_cauchy
  have hU0 : U 0 = U₀_s := by
    refine eq_of_forall_dist_le fun η hη ↦ ?_
    obtain ⟨N, hN⟩ := hU_unif η hη
    rw [dist_eq_norm, norm_sub_rev, ← hv0 N]
    exact (hN N le_rfl 0 ⟨le_rfl, h.hT.le⟩).le
  let inc_sub : (Fin M → H^{s}(CoordinateSpace d, ℂ)) →L[ℂ]
      (Fin M → H^{s - 1}(CoordinateSpace d, ℂ)) :=
    ContinuousLinearMap.pi fun α ↦
      inclusion (sub_le_self s zero_le_one) ∘L ContinuousLinearMap.proj α
  let dv : ℕ → ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun n t ↦
    inc_sub (h.regOpCLM hs0 (hε n) t (v n t) + h.regForcing hs0 F_s t)
  have hdv_cont : ∀ n, ContinuousOn (dv n) (Icc 0 T) := fun n ↦
    inc_sub.continuous.comp_continuousOn <|
      ((h.continuousOn_regOpCLM hs0 (hε n)).clm_apply (hv_cont n)).add
        (h.continuousOn_regForcing hs0 hFs_cont)
  have hdv_int : ∀ n, ∀ t ∈ Icc 0 T,
      inc_sub (v n t) = inc_sub (v n 0) + ∫ τ in (0 : ℝ)..t, dv n τ := fun n t ht ↦
    eq_add_integral_of_hasDerivWithinAt (g := fun τ ↦ inc_sub (v n τ)) (hdv_cont n)
      (fun τ hτ ↦ (inc_sub.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt τ (hv_deriv n τ hτ))
      ht
  have hdtU_cont : ContinuousOn (h.classicalDt hs F_s U) (Icc 0 T) :=
    h.continuousOn_classicalDt hs hFs_cont hU_cont
  have hdv_unif : ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      ‖dv n t - h.classicalDt hs F_s U t‖ < η := by
    obtain ⟨K_sub, hKsub0, hKsub⟩ := h.exists_uniform_coeff_bounds hs_sub
    obtain ⟨L_dt, hLdt0, hLdt⟩ := h.exists_classicalDt_lip hs
    intro η hη
    obtain ⟨N₁, hN₁⟩ := hU_unif (η / (2 * (L_dt + 1))) (div_pos hη (by positivity))
    let C_err : ℝ := (M : ℝ) * K_sub * (d : ℝ) * C_fl * K₂ + 1
    have hCerr : 0 < C_err := by positivity
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * C_err / η)
    refine ⟨max N₁ N₂, fun n hn t ht ↦ ?_⟩
    have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have h1 : ‖h.classicalDt hs F_s (v n) t - h.classicalDt hs F_s U t‖ < η / 2 := by
      have hlip := hLdt F_s F_s (v n) U t ht
      rw [sub_self, norm_zero, add_zero] at hlip
      have hvn := hN₁ n hn₁ t ht
      have hmul := mul_lt_mul_of_pos_left hvn (by positivity : 0 < L_dt + 1)
      have hle : L_dt * ‖v n t - U t‖ ≤ (L_dt + 1) * ‖v n t - U t‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have hdiv_eq : (L_dt + 1) * (η / (2 * (L_dt + 1))) = η / 2 := by
        field_simp [show L_dt + 1 ≠ 0 by positivity]
      rw [hdiv_eq] at hmul
      exact lt_of_le_of_lt (hlip.trans hle) hmul
    have h2 : ‖dv n t - h.classicalDt hs F_s (v n) t‖ < η / 2 := by
      let rem : Fin M → H^{s}(CoordinateSpace d, ℂ) := fun α ↦
        ∑ j : Fin d, (h.AMatCLM hs0 j t
          (fun β ↦ inclusion (show s ≤ s + 1 by linarith)
            (inclusion (show s + 1 ≤ s + 2 - 1 by linarith)
              (besselLineDerivCLM (s + 2) (single j (1 : ℝ)) (u n t β)))) α -
          mollifierCLM s (ε n) (h.AMatCLM hs0 j t (mollDerivVecCLM s (hε n) j (v n t)) α))
      have hdiff_eq : dv n t - h.classicalDt hs F_s (v n) t =
          h.A₀InvMatCLM hs_sub t (inc_sub rem) := by
        have hAeq : h.A₀MatCLM hs_sub t (dv n t - h.classicalDt hs F_s (v n) t) = inc_sub rem := by
          rw [map_sub, IsUniformHyperbolic.classicalDt, h.A₀MatCLM_apply_A₀InvMatCLM]
          have hdv_A0 : h.A₀MatCLM hs_sub t (dv n t) =
              inc_sub (h.A₀MatCLM hs0 t (h.regOpCLM hs0 (hε n) t (v n t) +
                h.regForcing hs0 F_s t)) := by
            funext α
            simp only [dv, inc_sub, h.A₀MatCLM_apply, ContinuousLinearMap.pi_apply,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, map_sum,
              h.inclusion_mulA₀CLM hs_sub (sub_le_self s zero_le_one)]
          rw [hdv_A0, IsUniformHyperbolic.regForcing_apply, h.A₀MatCLM_apply_reg_rhs]
          funext α
          have hB_eq : inclusion (sub_le_self s zero_le_one) (h.BMatCLM hs0 t (v n t) α) =
              h.BMatCLM hs_sub t (fun β ↦ inclusion (sub_le_self s zero_le_one) (v n t β)) α := by
            simp only [h.BMatCLM_apply, map_sum,
              h.inclusion_mulBCLM hs_sub (sub_le_self s zero_le_one)]
          have hA_eq : ∀ j : Fin d,
              inclusion (sub_le_self s zero_le_one)
                (h.AMatCLM hs0 j t (fun β ↦ inclusion (show s ≤ s + 1 by linarith)
                  (inclusion (show s + 1 ≤ s + 2 - 1 by linarith)
                    (besselLineDerivCLM (s + 2) (single j (1 : ℝ)) (u n t β)))) α) =
              h.AMatCLM hs_sub j t (fun β ↦ besselLineDerivCLM s (single j (1 : ℝ)) (v n t β)) α :=
            fun j ↦ by
              simp only [h.AMatCLM_apply, map_sum,
                h.inclusion_mulACLM hs_sub (sub_le_self s zero_le_one)]
              refine Finset.sum_congr rfl fun β _ ↦ ?_
              congr 1
              exact BesselPotentialSpace.ext (by
                simp only [v, inc2, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
                  ContinuousLinearMap.proj_apply, BesselPotentialSpace.toDistr_inclusion,
                  BesselPotentialSpace.toDistr_besselLineDerivCLM])
          simp only [inc_sub, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, Pi.sub_apply, Finset.sum_apply, mollVecCLM_apply,
            map_sub, map_sum, Finset.sum_sub_distrib, rem]
          simp_rw [hB_eq, hA_eq]
          abel
        have h1' := congrArg (h.A₀InvMatCLM hs_sub t) hAeq
        rwa [h.A₀InvMatCLM_apply_A₀MatCLM] at h1'
      rw [hdiff_eq]
      have hrem_bd : ∀ β : Fin M, ‖inc_sub rem β‖ ≤ (d : ℝ) * C_fl * ε n * K₂ := fun β ↦ by
        refine (BesselPotentialSpace.norm_inclusion_apply_le _ _).trans ?_
        calc ‖rem β‖
            ≤ ∑ j : Fin d, ‖h.AMatCLM hs0 j t
                  (fun γ ↦ inclusion (show s ≤ s + 1 by linarith)
                    (inclusion (show s + 1 ≤ s + 2 - 1 by linarith)
                      (besselLineDerivCLM (s + 2) (single j (1 : ℝ)) (u n t γ)))) β -
                mollifierCLM s (ε n) (h.AMatCLM hs0 j t (mollDerivVecCLM s (hε n) j (v n t)) β)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _j : Fin d, C_fl * ε n * K₂ := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_sub_rev]
              have hvn_eq : v n t = fun γ ↦ inclusion (show s ≤ s + 2 by linarith) (u n t γ) := rfl
              rw [hvn_eq]
              exact (hCfl (hε n) ht j (u n t) β).trans
                (mul_le_mul_of_nonneg_left (hu_bd n t ht) (by positivity))
          _ = (d : ℝ) * C_fl * ε n * K₂ := by simp; ring
      have hbd : ‖h.A₀InvMatCLM hs_sub t (inc_sub rem)‖ ≤
          (M : ℝ) * K_sub * ((d : ℝ) * C_fl * ε n * K₂) := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun α ↦ ?_
        rw [h.A₀InvMatCLM_apply]
        calc ‖∑ β : Fin M, h.mulA₀InvCLM hs_sub t α β (inc_sub rem β)‖
            ≤ ∑ β : Fin M, ‖h.mulA₀InvCLM hs_sub t α β (inc_sub rem β)‖ := norm_sum_le _ _
          _ ≤ ∑ _β : Fin M, K_sub * ((d : ℝ) * C_fl * ε n * K₂) := Finset.sum_le_sum fun β _ ↦
              ((h.mulA₀InvCLM hs_sub t α β).le_of_opNorm_le (hKsub t ht α β).2.1 _).trans
                (mul_le_mul_of_nonneg_left (hrem_bd β) hKsub0)
          _ = (M : ℝ) * K_sub * ((d : ℝ) * C_fl * ε n * K₂) := by simp [mul_assoc]
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hn_gt : 2 * C_err / η < ((n + 1 : ℕ) : ℝ) := by
        have hle : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn₂
        push_cast; linarith
      have hε_lt : ε n < η / (2 * C_err) := by
        rw [show ε n = 1 / ((n + 1 : ℕ) : ℝ) by simp [ε],
          div_lt_div_iff₀ hn_pos (by positivity)]
        have hlt := (div_lt_iff₀ hη).mp hn_gt
        linarith
      have hcoeff_lt : (M : ℝ) * K_sub * (d : ℝ) * C_fl * K₂ < C_err := by
        dsimp only [C_err]; linarith
      have hlt2 : (M : ℝ) * K_sub * ((d : ℝ) * C_fl * ε n * K₂) < η / 2 := by
        calc (M : ℝ) * K_sub * ((d : ℝ) * C_fl * ε n * K₂)
            = ((M : ℝ) * K_sub * (d : ℝ) * C_fl * K₂) * ε n := by ring
          _ ≤ C_err * ε n := mul_le_mul_of_nonneg_right hcoeff_lt.le (hε n).le
          _ < C_err * (η / (2 * C_err)) := mul_lt_mul_of_pos_left hε_lt hCerr
          _ = η / 2 := by field_simp [hCerr.ne']
      exact lt_of_le_of_lt hbd hlt2
    calc ‖dv n t - h.classicalDt hs F_s U t‖
        = ‖(dv n t - h.classicalDt hs F_s (v n) t) +
            (h.classicalDt hs F_s (v n) t - h.classicalDt hs F_s U t)‖ := by congr 1; abel
      _ ≤ ‖dv n t - h.classicalDt hs F_s (v n) t‖ +
            ‖h.classicalDt hs F_s (v n) t - h.classicalDt hs F_s U t‖ := norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add h2 h1
      _ = η := add_halves η
  have hU_deriv_vec : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ inc_sub (U τ)) (h.classicalDt hs F_s U t) (Icc 0 T) t :=
    hasDerivWithinAt_of_uniform_integral_limit h.hT hdtU_cont hdv_cont hdv_int
      (fun η hη ↦ by
        obtain ⟨N, hN⟩ := hU_unif η hη
        refine ⟨N, fun n hn t ht ↦ ?_⟩
        rw [← map_sub]
        have hle : ‖inc_sub (v n t - U t)‖ ≤ ‖v n t - U t‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun α ↦ by
            change ‖inclusion (sub_le_self s zero_le_one) ((v n t - U t) α)‖ ≤ ‖v n t - U t‖
            exact (BesselPotentialSpace.norm_inclusion_apply_le _ _).trans
              (norm_le_pi_norm (v n t - U t) α)
        exact lt_of_le_of_lt hle (hN n hn t ht))
      hdv_unif
  refine ⟨U, hU_cont, hdtU_cont, fun t ht α ↦ ?_, hU0, fun t ht ↦ ?_⟩
  · let pr := ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin M ↦ H^{s - 1}(CoordinateSpace d, ℂ)) α
    exact pr.hasFDerivAt.comp_hasDerivWithinAt t (hU_deriv_vec t ht)
  · have hlim : Tendsto (fun n ↦ vecNorm (v n t)) atTop (𝓝 (vecNorm (U t))) := by
      have hpt : Tendsto (fun n ↦ v n t) atTop (𝓝 (U t)) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨N, hN⟩ := hU_unif η hη
        exact ⟨N, fun n hn ↦ by rw [dist_eq_norm]; exact hN n hn t ht⟩
      exact (continuous_vecNorm.tendsto (U t)).comp hpt
    refine le_of_tendsto hlim (.of_forall fun n ↦ ?_)
    have hb := hReg (hε n) (hv_cont n) hFs_cont (hv_deriv n) t ht
    rwa [hv0 n] at hb

/-! ### Part 3: General `H^s` Friedrichs–Kato well-posedness -/

/-- **Core Friedrichs–Kato Global `H^s` Well-Posedness (`s ≥ 1`)**: for every uniformly coercive
smooth linear symmetric hyperbolic system `(A₀, A, B)` on `[0, T] × ℝ^d` and `s ≥ 1`, there exist
uniform `C_E > 0`, `γ ≥ 0` such that for every `U₀ ∈ H^s` and `F ∈ C([0, T], H^s)`, there exists a
unique classical `H^s` solution `U` on `[0, T]` obeying
`vecNorm (U t) ≤ C_E * exp (γ * t) * (vecNorm U₀ + ∫ τ in 0..t, vecNorm (F τ))`. -/
theorem IsUniformHyperbolic.friedrichsKato_linear_symmetricHyperbolic_core
    (h : IsUniformHyperbolic T c₀ C₀ A₀ A B) {s : ℝ} (hs : 1 ≤ s) :
    ∃ (C_E γ : ℝ), 0 < C_E ∧ 0 ≤ γ ∧
      ∀ (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ))
        (F : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)), ContinuousOn F (Icc 0 T) →
        ∃ U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ),
          (∃ dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ),
            ContinuousOn U (Icc 0 T) ∧ ContinuousOn dtU (Icc 0 T) ∧
            (∀ t ∈ Icc 0 T, ∀ α, HasDerivWithinAt
              (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α)) (dtU t α) (Icc 0 T) t) ∧
            U 0 = U₀ ∧ ∀ t ∈ Icc 0 T, ∀ α, ∀ᵐ x : CoordinateSpace d ∂volume,
              (∑ β, A₀ t x α β * ((inclusion (sub_nonneg.mpr hs) (dtU t β)).toLp : _ → ℂ) x) +
                (∑ j, ∑ β, A j t x α β * ((inclusion (sub_nonneg.mpr hs)
                  (besselLineDerivCLM s (single j (1 : ℝ)) (U t β))).toLp : _ → ℂ) x) +
                (∑ β, B t x α β * ((inclusion (zero_le_one.trans hs) (U t β)).toLp : _ → ℂ) x) =
                ((inclusion (zero_le_one.trans hs) (F t α)).toLp : _ → ℂ) x) ∧
          (∀ V : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ),
            (∃ dtV : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ),
              ContinuousOn V (Icc 0 T) ∧ ContinuousOn dtV (Icc 0 T) ∧
              (∀ t ∈ Icc 0 T, ∀ α, HasDerivWithinAt
                (fun τ ↦ inclusion (sub_le_self s zero_le_one) (V τ α)) (dtV t α) (Icc 0 T) t) ∧
              V 0 = U₀ ∧ ∀ t ∈ Icc 0 T, ∀ α, ∀ᵐ x : CoordinateSpace d ∂volume,
                (∑ β, A₀ t x α β * ((inclusion (sub_nonneg.mpr hs) (dtV t β)).toLp : _ → ℂ) x) +
                  (∑ j, ∑ β, A j t x α β * ((inclusion (sub_nonneg.mpr hs)
                    (besselLineDerivCLM s (single j (1 : ℝ)) (V t β))).toLp : _ → ℂ) x) +
                  (∑ β, B t x α β * ((inclusion (zero_le_one.trans hs) (V t β)).toLp : _ → ℂ) x) =
                  ((inclusion (zero_le_one.trans hs) (F t α)).toLp : _ → ℂ) x) →
            ∀ t ∈ Icc 0 T, V t = U t) ∧
          ∀ t ∈ Icc 0 T, vecNorm (U t) ≤
            C_E * exp (γ * t) * (vecNorm U₀ + ∫ τ in (0 : ℝ)..t, vecNorm (F τ)) := by
  obtain ⟨C_E, γ, hCE_pos, hγ0, hReg⟩ := h.exists_uniform_reg_energy_constants hs
  refine ⟨C_E, γ, hCE_pos, hγ0, fun U₀ F hF ↦ ?_⟩
  let ε : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
  have hε : ∀ n : ℕ, 0 < ε n := fun n ↦ inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  let liftV : ∀ n, (Fin M → H^{s}(CoordinateSpace d, ℂ)) →L[ℂ]
      (Fin M → H^{s + 2}(CoordinateSpace d, ℂ)) := fun n ↦
    ContinuousLinearMap.pi fun α ↦ mollifierLiftCLM s (hε n) ∘L ContinuousLinearMap.proj α
  let U₀_n : ℕ → Fin M → H^{s + 2}(CoordinateSpace d, ℂ) := fun n ↦ liftV n U₀
  let F_n : ℕ → ℝ → Fin M → H^{s + 2}(CoordinateSpace d, ℂ) := fun n t ↦ liftV n (F t)
  have hFn_cont : ∀ n, ContinuousOn (F_n n) (Icc 0 T) := fun n ↦
    (liftV n).continuous.comp_continuousOn hF
  have hT0 : 0 ≤ T := h.hT.le
  have hinc_U₀ : ∀ n, (fun α ↦ inclusion (show s ≤ s + 2 by linarith) (U₀_n n α)) =
      mollVecCLM s (ε n) U₀ := fun n ↦ by
    funext α
    dsimp only [U₀_n, liftV]
    rw [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, mollVecCLM_apply, inclusion_mollifierLiftCLM]
  have hinc_F : ∀ n, (fun t α ↦ inclusion (show s ≤ s + 2 by linarith) (F_n n t α)) =
      fun t ↦ mollVecCLM s (ε n) (F t) := fun n ↦ by
    funext t α
    dsimp only [F_n, liftV]
    rw [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, mollVecCLM_apply, inclusion_mollifierLiftCLM]
  have hinc_F_pt : ∀ n τ, (fun α ↦ inclusion (show s ≤ s + 2 by linarith) (F_n n τ α)) =
      mollVecCLM s (ε n) (F τ) := fun n τ ↦ congrFun (hinc_F n) τ
  have hsol_each : ∀ n : ℕ, ∃ U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ),
      ContinuousOn U (Icc 0 T) ∧
      ContinuousOn (h.classicalDt hs (fun t ↦ mollVecCLM s (ε n) (F t)) U) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ∀ α, HasDerivWithinAt
        (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α))
        (h.classicalDt hs (fun t ↦ mollVecCLM s (ε n) (F t)) U t α) (Icc 0 T) t) ∧
      U 0 = mollVecCLM s (ε n) U₀ ∧
      ∀ t ∈ Icc 0 T, vecNorm (U t) ≤
        C_E * exp (γ * t) * (vecNorm (mollVecCLM s (ε n) U₀) +
          ∫ τ in (0 : ℝ)..t, vecNorm (mollVecCLM s (ε n) (F τ))) := fun n ↦ by
    have hsm := h.exists_smooth_data_solution hs hCE_pos hγ0 hReg (U₀_n n) (F_n n) (hFn_cont n)
    simpa only [hinc_U₀ n, hinc_F n, hinc_F_pt n] using hsm
  choose Un hUn_cont hdtUn_cont hUn_deriv hUn0 hUn_bd using hsol_each
  have hUn_diff : ∀ n m : ℕ, ∀ t ∈ Icc 0 T,
      vecNorm (Un n t - Un m t) ≤ C_E * exp (γ * t) *
        (vecNorm (mollVecCLM s (ε n) U₀ - mollVecCLM s (ε m) U₀) +
          ∫ τ in (0 : ℝ)..t, vecNorm (mollVecCLM s (ε n) (F τ) - mollVecCLM s (ε m) (F τ))) := by
    intro n m t ht
    obtain ⟨W, hW_cont, hdtW_cont, hW_deriv, hW0, hW_bd⟩ :=
      h.exists_smooth_data_solution hs hCE_pos hγ0 hReg
        (U₀_n n - U₀_n m) (fun τ ↦ F_n n τ - F_n m τ) ((hFn_cont n).sub (hFn_cont m))
    have hW_U0 : (fun α ↦ inclusion (show s ≤ s + 2 by linarith) ((U₀_n n - U₀_n m) α)) =
        mollVecCLM s (ε n) U₀ - mollVecCLM s (ε m) U₀ := by
      funext α
      simp only [Pi.sub_apply, map_sub, mollVecCLM_apply]
      dsimp only [U₀_n, liftV]
      simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply]
      rw [inclusion_mollifierLiftCLM, inclusion_mollifierLiftCLM]
    have hW_F : (fun τ α ↦ inclusion (show s ≤ s + 2 by linarith) ((F_n n τ - F_n m τ) α)) =
        fun τ ↦ mollVecCLM s (ε n) (F τ) - mollVecCLM s (ε m) (F τ) := by
      funext τ α
      simp only [Pi.sub_apply, map_sub, mollVecCLM_apply]
      dsimp only [F_n, liftV]
      simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply]
      rw [inclusion_mollifierLiftCLM, inclusion_mollifierLiftCLM]
    have hW_F_pt : ∀ τ, (fun α ↦ inclusion (show s ≤ s + 2 by linarith) ((F_n n τ - F_n m τ) α)) =
        mollVecCLM s (ε n) (F τ) - mollVecCLM s (ε m) (F τ) := fun τ ↦ congrFun hW_F τ
    rw [hW_F] at hW_deriv
    rw [hW_U0] at hW0 hW_bd
    simp only [hW_F_pt] at hW_bd
    let Fdiff : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ) := fun σ ↦
      mollVecCLM s (ε n) (F σ) - mollVecCLM s (ε m) (F σ)
    let Udiff : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ) := fun σ ↦ Un n σ - Un m σ
    have hdiff_d : ∀ τ ∈ Icc 0 T, ∀ α,
        HasDerivWithinAt (fun σ ↦ inclusion (sub_le_self s zero_le_one) (Udiff σ α))
          (h.classicalDt hs Fdiff Udiff τ α) (Icc 0 T) τ := fun τ hτ α ↦ by
      have h1 := (hUn_deriv n τ hτ α).sub (hUn_deriv m τ hτ α)
      have hdt := congrFun (h.classicalDt_sub hs
        (fun σ ↦ mollVecCLM s (ε n) (F σ)) (fun σ ↦ mollVecCLM s (ε m) (F σ))
        (Un n) (Un m) τ) α
      rw [Pi.sub_apply] at hdt
      exact (h1.congr (fun σ _ ↦ by simp [Udiff, map_sub]) (by simp [Udiff, map_sub])).congr_deriv
        hdt
    have heq_W : Udiff t = W t :=
      h.unique_classical_solution_core hs (U := W) (V := Udiff) (F := Fdiff)
        hW_deriv hdiff_d hW0
        (by dsimp only [Udiff]; rw [hUn0 n, hUn0 m])
        (fun τ hτ α ↦ h.classicalDt_ae_pde hs Fdiff W hτ α)
        (fun τ hτ α ↦ h.classicalDt_ae_pde hs Fdiff Udiff hτ α)
        t ht
    change vecNorm (Udiff t) ≤ _
    rw [heq_W]
    exact hW_bd t ht
  have hU₀_unif : ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ‖mollVecCLM s (ε n) U₀ - U₀‖ < η := fun η hη ↦ by
    have hcomp : ∀ α : Fin M, ∃ δ > 0, ∀ e : ℝ, |e| < δ → ‖mollifierCLM s e (U₀ α) - U₀ α‖ < η :=
      fun α ↦ by
        have ht := Metric.tendsto_nhds.mp (tendsto_mollifierCLM_zero s (U₀ α)) η hη
        obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp ht
        exact ⟨δ, hδ, fun e he ↦ by
          simpa [dist_eq_norm] using hb (by simpa [dist_zero_right] using he)⟩
    choose δα hδα_pos hδα using hcomp
    have hfin : ∃ δ > 0, ∀ α : Fin M, ∀ e : ℝ, |e| < δ → ‖mollifierCLM s e (U₀ α) - U₀ α‖ < η := by
      have haux : ∀ S : Finset (Fin M),
          ∃ δ > 0, ∀ α ∈ S, ∀ e : ℝ, |e| < δ → ‖mollifierCLM s e (U₀ α) - U₀ α‖ < η := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => exact ⟨1, one_pos, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | insert a S' ha ih =>
          obtain ⟨δ₁, hδ₁, h₁⟩ := ih
          refine ⟨min δ₁ (δα a), lt_min hδ₁ (hδα_pos a), fun α hα e he ↦ ?_⟩
          rcases Finset.mem_insert.mp hα with rfl | hmem
          · exact hδα α e (lt_of_lt_of_le he (min_le_right _ _))
          · exact h₁ α hmem e (lt_of_lt_of_le he (min_le_left _ _))
      obtain ⟨δ, hδ, hall⟩ := haux Finset.univ
      exact ⟨δ, hδ, fun α ↦ hall α (Finset.mem_univ α)⟩
    obtain ⟨δ, hδ, hδ_all⟩ := hfin
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hε_lt : |ε n| < δ := by
      rw [abs_of_pos (hε n), show ε n = 1 / ((n + 1 : ℕ) : ℝ) by simp [ε]]
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hn_gt : 1 / δ < ((n + 1 : ℕ) : ℝ) := by
        have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        push_cast; linarith
      rw [div_lt_iff₀ hn_pos]
      have hlt := (div_lt_iff₀ hδ).mp hn_gt
      linarith
    exact (pi_norm_lt_iff hη).mpr fun α ↦ by
      rw [Pi.sub_apply, mollVecCLM_apply]
      exact hδ_all α (ε n) hε_lt
  have hF_unif : ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      ‖mollVecCLM s (ε n) (F t) - F t‖ < η := fun η hη ↦ by
    have hcomp : ∀ α : Fin M, ∃ δ > 0, ∀ e : ℝ, |e| < δ → ∀ t ∈ Icc 0 T,
        ‖mollifierCLM s e (F t α) - F t α‖ < η := fun α ↦
      uniform_tendsto_mollifierCLM_on_Icc ((continuous_apply α).comp_continuousOn hF) hη
    choose δα hδα_pos hδα using hcomp
    have hfin : ∃ δ > 0, ∀ α : Fin M, ∀ e : ℝ, |e| < δ → ∀ t ∈ Icc 0 T,
        ‖mollifierCLM s e (F t α) - F t α‖ < η := by
      have haux : ∀ S : Finset (Fin M), ∃ δ > 0, ∀ α ∈ S, ∀ e : ℝ, |e| < δ → ∀ t ∈ Icc 0 T,
          ‖mollifierCLM s e (F t α) - F t α‖ < η := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => exact ⟨1, one_pos, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | insert a S' ha ih =>
          obtain ⟨δ₁, hδ₁, h₁⟩ := ih
          refine ⟨min δ₁ (δα a), lt_min hδ₁ (hδα_pos a), fun α hα e he t ht ↦ ?_⟩
          rcases Finset.mem_insert.mp hα with rfl | hmem
          · exact hδα α e (lt_of_lt_of_le he (min_le_right _ _)) t ht
          · exact h₁ α hmem e (lt_of_lt_of_le he (min_le_left _ _)) t ht
      obtain ⟨δ, hδ, hall⟩ := haux Finset.univ
      exact ⟨δ, hδ, fun α ↦ hall α (Finset.mem_univ α)⟩
    obtain ⟨δ, hδ, hδ_all⟩ := hfin
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun n hn t ht ↦ ?_⟩
    have hε_lt : |ε n| < δ := by
      rw [abs_of_pos (hε n), show ε n = 1 / ((n + 1 : ℕ) : ℝ) by simp [ε]]
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hn_gt : 1 / δ < ((n + 1 : ℕ) : ℝ) := by
        have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        push_cast; linarith
      rw [div_lt_iff₀ hn_pos]
      have hlt := (div_lt_iff₀ hδ).mp hn_gt
      linarith
    exact (pi_norm_lt_iff hη).mpr fun α ↦ by
      rw [Pi.sub_apply, mollVecCLM_apply]
      exact hδ_all α (ε n) hε_lt t ht
  have hUn_cauchy : ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc 0 T,
      ‖Un n t - Un m t‖ < η := fun η hη ↦ by
    let C_sc : ℝ := C_E * exp (γ * T) * √(M : ℝ) * (2 + 2 * T) + 1
    have hCsc : 0 < C_sc := by positivity
    obtain ⟨N₁, hN₁⟩ := hU₀_unif (η / C_sc) (div_pos hη hCsc)
    obtain ⟨N₂, hN₂⟩ := hF_unif (η / C_sc) (div_pos hη hCsc)
    refine ⟨max N₁ N₂, fun n hn m hm t ht ↦ ?_⟩
    have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hm₁ : N₁ ≤ m := le_trans (le_max_left _ _) hm
    have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have hm₂ : N₂ ≤ m := le_trans (le_max_right _ _) hm
    have hU0_nm : vecNorm (mollVecCLM s (ε n) U₀ - mollVecCLM s (ε m) U₀) ≤
        √(M : ℝ) * (2 * (η / C_sc)) := by
      refine (vecNorm_le_sqrt_card_mul_norm _).trans
        (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (mollVecCLM s (ε n) U₀) U₀ (mollVecCLM s (ε m) U₀)
      rw [norm_sub_rev U₀] at htri
      linarith [hN₁ n hn₁, hN₁ m hm₁]
    have hF_nm : ∀ τ ∈ Icc 0 T,
        vecNorm (mollVecCLM s (ε n) (F τ) - mollVecCLM s (ε m) (F τ)) ≤
          √(M : ℝ) * (2 * (η / C_sc)) := fun τ hτ ↦ by
      refine (vecNorm_le_sqrt_card_mul_norm _).trans
        (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (mollVecCLM s (ε n) (F τ)) (F τ) (mollVecCLM s (ε m) (F τ))
      rw [norm_sub_rev (F τ)] at htri
      linarith [hN₂ n hn₂ τ hτ, hN₂ m hm₂ τ hτ]
    have hcont_diff : ContinuousOn
        (fun τ ↦ vecNorm (mollVecCLM s (ε n) (F τ) - mollVecCLM s (ε m) (F τ))) (Icc 0 T) :=
      continuousOn_vecNorm <|
        ((mollVecCLM s (ε n)).continuous.comp_continuousOn hF).sub
          ((mollVecCLM s (ε m)).continuous.comp_continuousOn hF)
    have hint_le : ∫ τ in (0 : ℝ)..t,
          vecNorm (mollVecCLM s (ε n) (F τ) - mollVecCLM s (ε m) (F τ)) ≤
        T * (√(M : ℝ) * (2 * (η / C_sc))) := by
      have h1 := intervalIntegral.integral_mono_on ht.1
        ((hcont_diff.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
        ((continuousOn_const (c := √(M : ℝ) * (2 * (η / C_sc)))).intervalIntegrable_of_Icc
          (μ := volume) ht.1)
        (fun τ hτ ↦ hF_nm τ ⟨hτ.1, hτ.2.trans ht.2⟩)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ht.2 (by positivity))
    have hbd := (norm_le_vecNorm (Un n t - Un m t)).trans (hUn_diff n m t ht)
    have hexp_le : exp (γ * t) ≤ exp (γ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hγ0)
    have hle : C_E * exp (γ * t) *
        (vecNorm (mollVecCLM s (ε n) U₀ - mollVecCLM s (ε m) U₀) +
          ∫ τ in (0 : ℝ)..t, vecNorm (mollVecCLM s (ε n) (F τ) - mollVecCLM s (ε m) (F τ))) ≤
        (C_E * exp (γ * T) * √(M : ℝ) * (2 + 2 * T)) * (η / C_sc) := by
      have hsum : vecNorm (mollVecCLM s (ε n) U₀ - mollVecCLM s (ε m) U₀) +
            ∫ τ in (0 : ℝ)..t, vecNorm (mollVecCLM s (ε n) (F τ) - mollVecCLM s (ε m) (F τ)) ≤
          √(M : ℝ) * (2 + 2 * T) * (η / C_sc) := by linarith
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hCE_pos.le) hsum
        (add_nonneg (vecNorm_nonneg _)
          (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ vecNorm_nonneg _))
        (by positivity)
      exact hm.trans_eq (by ring)
    have hlt : (C_E * exp (γ * T) * √(M : ℝ) * (2 + 2 * T)) * (η / C_sc) < C_sc * (η / C_sc) :=
      mul_lt_mul_of_pos_right (by dsimp only [C_sc]; linarith) (div_pos hη hCsc)
    rw [mul_div_cancel₀ _ hCsc.ne'] at hlt
    exact lt_of_le_of_lt (hbd.trans hle) hlt
  obtain ⟨U, hU_cont, hU_unif⟩ := exists_uniform_limit_Icc h.hT hUn_cont hUn_cauchy
  have hU0 : U 0 = U₀ := by
    refine eq_of_forall_dist_le fun η hη ↦ ?_
    obtain ⟨N₁, hN₁⟩ := hU_unif (η / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := hU₀_unif (η / 2) (by linarith)
    let n := max N₁ N₂
    rw [dist_eq_norm]
    have htri := norm_sub_le_norm_sub_add_norm_sub (U 0) (Un n 0) U₀
    rw [norm_sub_rev (U 0) (Un n 0)] at htri
    have h1 := hN₁ n (le_max_left _ _) 0 ⟨le_rfl, h.hT.le⟩
    have h2 := hN₂ n (le_max_right _ _)
    rw [hUn0 n] at htri h1
    linarith
  let inc_sub : (Fin M → H^{s}(CoordinateSpace d, ℂ)) →L[ℂ]
      (Fin M → H^{s - 1}(CoordinateSpace d, ℂ)) :=
    ContinuousLinearMap.pi fun α ↦
      inclusion (sub_le_self s zero_le_one) ∘L ContinuousLinearMap.proj α
  have hdtU_cont : ContinuousOn (h.classicalDt hs F U) (Icc 0 T) :=
    h.continuousOn_classicalDt hs hF hU_cont
  have hUn_int : ∀ n, ∀ t ∈ Icc 0 T, inc_sub (Un n t) = inc_sub (Un n 0) +
      ∫ τ in (0 : ℝ)..t, h.classicalDt hs (fun σ ↦ mollVecCLM s (ε n) (F σ)) (Un n) τ := by
    intro n t ht
    refine eq_add_integral_of_hasDerivWithinAt (g := fun τ ↦ inc_sub (Un n τ))
      (hdtUn_cont n) (fun τ hτ ↦ ?_) ht
    exact hasDerivWithinAt_pi.mpr fun α ↦ hUn_deriv n τ hτ α
  have hdt_unif : ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      ‖h.classicalDt hs (fun σ ↦ mollVecCLM s (ε n) (F σ)) (Un n) t -
        h.classicalDt hs F U t‖ < η := by
    obtain ⟨L_dt, hLdt0, hLdt⟩ := h.exists_classicalDt_lip hs
    intro η hη
    obtain ⟨N₁, hN₁⟩ := hU_unif (η / (2 * (L_dt + 1))) (div_pos hη (by positivity))
    obtain ⟨N₂, hN₂⟩ := hF_unif (η / (2 * (L_dt + 1))) (div_pos hη (by positivity))
    refine ⟨max N₁ N₂, fun n hn t ht ↦ ?_⟩
    have hlip := hLdt (fun σ ↦ mollVecCLM s (ε n) (F σ)) F (Un n) U t ht
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn) t ht
    have h2 := hN₂ n (le_trans (le_max_right _ _) hn) t ht
    have hsum : ‖Un n t - U t‖ + ‖mollVecCLM s (ε n) (F t) - F t‖ < η / (L_dt + 1) := by
      have hadd := add_lt_add h1 h2
      have heq : η / (2 * (L_dt + 1)) + η / (2 * (L_dt + 1)) = η / (L_dt + 1) := by
        have hne : L_dt + 1 ≠ 0 := by positivity
        field_simp
        ring
      rwa [heq] at hadd
    have hle : L_dt * (‖Un n t - U t‖ + ‖mollVecCLM s (ε n) (F t) - F t‖) ≤
        (L_dt + 1) * (‖Un n t - U t‖ + ‖mollVecCLM s (ε n) (F t) - F t‖) :=
      mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hlt : (L_dt + 1) * (‖Un n t - U t‖ + ‖mollVecCLM s (ε n) (F t) - F t‖) < η := by
      have hm := mul_lt_mul_of_pos_left hsum (by positivity : 0 < L_dt + 1)
      rwa [mul_div_cancel₀ _ (by positivity : (L_dt + 1) ≠ 0)] at hm
    exact lt_of_le_of_lt (hlip.trans hle) hlt
  have hU_deriv_vec : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ inc_sub (U τ)) (h.classicalDt hs F U t) (Icc 0 T) t :=
    hasDerivWithinAt_of_uniform_integral_limit h.hT hdtU_cont hdtUn_cont hUn_int
      (fun η hη ↦ by
        obtain ⟨N, hN⟩ := hU_unif η hη
        refine ⟨N, fun n hn t ht ↦ ?_⟩
        rw [← map_sub]
        have hle : ‖inc_sub (Un n t - U t)‖ ≤ ‖Un n t - U t‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun α ↦ by
            change ‖inclusion (sub_le_self s zero_le_one) ((Un n t - U t) α)‖ ≤ ‖Un n t - U t‖
            exact (BesselPotentialSpace.norm_inclusion_apply_le _ _).trans
              (norm_le_pi_norm (Un n t - U t) α)
        exact lt_of_le_of_lt hle (hN n hn t ht))
      hdt_unif
  have hU_deriv_pt : ∀ t ∈ Icc 0 T, ∀ α, HasDerivWithinAt
      (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α))
      (h.classicalDt hs F U t α) (Icc 0 T) t := fun t ht α ↦ by
    let pr := ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin M ↦ H^{s - 1}(CoordinateSpace d, ℂ)) α
    exact pr.hasFDerivAt.comp_hasDerivWithinAt t (hU_deriv_vec t ht)
  refine ⟨U, ⟨h.classicalDt hs F U, hU_cont, hdtU_cont, hU_deriv_pt, hU0,
      fun t ht α ↦ h.classicalDt_ae_pde hs F U ht α⟩, ?_, fun t ht ↦ ?_⟩
  · intro V ⟨dtV, _, _, hV_d, hV0, hV_pde⟩
    exact h.unique_classical_solution_core hs hU_deriv_pt hV_d hU0 hV0
      (fun t ht α ↦ h.classicalDt_ae_pde hs F U ht α) hV_pde
  · have hlim : Tendsto (fun n ↦ vecNorm (Un n t)) atTop (𝓝 (vecNorm (U t))) := by
      have hpt : Tendsto (fun n ↦ Un n t) atTop (𝓝 (U t)) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨N, hN⟩ := hU_unif η hη
        exact ⟨N, fun n hn ↦ by rw [dist_eq_norm]; exact hN n hn t ht⟩
      exact (continuous_vecNorm.tendsto (U t)).comp hpt
    have hmoll_vn : ∀ (e : ℝ) (z : Fin M → H^{s}(CoordinateSpace d, ℂ)),
        vecNorm (mollVecCLM s e z) ≤ vecNorm z := fun e z ↦ by
      rw [vecNorm_eq, vecNorm_eq]
      refine Real.sqrt_le_sqrt <| Finset.sum_le_sum fun α _ ↦ ?_
      rw [mollVecCLM_apply]
      have hm := (mollifierCLM s e).le_of_opNorm_le (norm_mollifierCLM_le_one s e) (z α)
      rw [one_mul] at hm
      exact pow_le_pow_left₀ (norm_nonneg _) hm 2
    refine le_of_tendsto hlim (.of_forall fun n ↦ ?_)
    have hb := hUn_bd n t ht
    have hint_le : ∫ τ in (0 : ℝ)..t, vecNorm (mollVecCLM s (ε n) (F τ)) ≤
        ∫ τ in (0 : ℝ)..t, vecNorm (F τ) :=
      intervalIntegral.integral_mono_on ht.1
        (((continuousOn_vecNorm ((mollVecCLM s (ε n)).continuous.comp_continuousOn hF)).mono
          (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
        (((continuousOn_vecNorm hF).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
          ht.1)
        (fun τ _ ↦ hmoll_vn (ε n) (F τ))
    exact hb.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hmoll_vn (ε n) U₀) hint_le) (by positivity))

end FriedrichsKatoProof

/-- **Friedrichs–Kato Global `H^s` Well-Posedness (`s ≥ 1`, minimal-interface entry point)**:
same statement as `IsUniformHyperbolic.friedrichsKato_linear_symmetricHyperbolic_core`, expressed
purely in terms of `SobolevOperators`, `Matrix.Hermitian`, and `IntervalIntegral.Basic` so that
importing `FriedrichsKato` introduces no extra transitive instances. -/
public theorem friedrichsKato_linear_symmetricHyperbolic_aux {d M : ℕ} {T c₀ C₀ s : ℝ}
    {A₀ : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
    {A : Fin d → ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
    {B : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
    (hT : 0 < T) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ ≤ C₀)
    (hA₀_herm : ∀ t ∈ Icc 0 T, ∀ x, (A₀ t x).IsHermitian)
    (hA_herm : ∀ j t, t ∈ Icc 0 T → ∀ x, (A j t x).IsHermitian)
    (hCoerc : ∀ t ∈ Icc 0 T, ∀ (x : CoordinateSpace d) (v : Fin M → ℂ),
      c₀ * (∑ α, ‖v α‖ ^ 2) ≤ (dotProduct (star v) ((A₀ t x).mulVec v)).re ∧
      (dotProduct (star v) ((A₀ t x).mulVec v)).re ≤ C₀ * (∑ α, ‖v α‖ ^ 2))
    (hSmooth : ∀ α β, ContDiffOn ℝ ∞ (fun p : ℝ × _ ↦ A₀ p.1 p.2 α β) (Icc 0 T ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × _ ↦ B p.1 p.2 α β) (Icc 0 T ×ˢ univ) ∧
      ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × _ ↦ A j p.1 p.2 α β) (Icc 0 T ×ˢ univ))
    (hBdd : ∀ k : ℕ, ∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ t ∈ Icc 0 T, ∀ x α β,
      ‖iteratedFDerivWithin ℝ k (fun p : ℝ × _ ↦ A₀ p.1 p.2 α β) (Icc 0 T ×ˢ univ) (t, x)‖ ≤ M_k ∧
      ‖iteratedFDerivWithin ℝ k (fun p : ℝ × _ ↦ B p.1 p.2 α β) (Icc 0 T ×ˢ univ) (t, x)‖ ≤ M_k ∧
      ∀ j, ‖iteratedFDerivWithin ℝ k (fun p : ℝ × _ ↦ A j p.1 p.2 α β) (Icc 0 T ×ˢ univ) (t, x)‖
        ≤ M_k)
    (hs : 1 ≤ s) :
    ∃ (C_E γ : ℝ), 0 < C_E ∧ 0 ≤ γ ∧
      ∀ (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ))
        (F : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)), ContinuousOn F (Icc 0 T) →
        ∃ U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ),
          (∃ dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ),
            ContinuousOn U (Icc 0 T) ∧ ContinuousOn dtU (Icc 0 T) ∧
            (∀ t ∈ Icc 0 T, ∀ α, HasDerivWithinAt
              (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α)) (dtU t α) (Icc 0 T) t) ∧
            U 0 = U₀ ∧ ∀ t ∈ Icc 0 T, ∀ α, ∀ᵐ x : CoordinateSpace d ∂volume,
              (∑ β, A₀ t x α β * ((inclusion (sub_nonneg.mpr hs) (dtU t β)).toLp : _ → ℂ) x) +
                (∑ j, ∑ β, A j t x α β * ((inclusion (sub_nonneg.mpr hs)
                  (besselLineDerivCLM s (single j (1 : ℝ)) (U t β))).toLp : _ → ℂ) x) +
                (∑ β, B t x α β * ((inclusion (zero_le_one.trans hs) (U t β)).toLp : _ → ℂ) x) =
                ((inclusion (zero_le_one.trans hs) (F t α)).toLp : _ → ℂ) x) ∧
          (∀ V : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ),
            (∃ dtV : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ),
              ContinuousOn V (Icc 0 T) ∧ ContinuousOn dtV (Icc 0 T) ∧
              (∀ t ∈ Icc 0 T, ∀ α, HasDerivWithinAt
                (fun τ ↦ inclusion (sub_le_self s zero_le_one) (V τ α)) (dtV t α) (Icc 0 T) t) ∧
              V 0 = U₀ ∧ ∀ t ∈ Icc 0 T, ∀ α, ∀ᵐ x : CoordinateSpace d ∂volume,
                (∑ β, A₀ t x α β * ((inclusion (sub_nonneg.mpr hs) (dtV t β)).toLp : _ → ℂ) x) +
                  (∑ j, ∑ β, A j t x α β * ((inclusion (sub_nonneg.mpr hs)
                    (besselLineDerivCLM s (single j (1 : ℝ)) (V t β))).toLp : _ → ℂ) x) +
                  (∑ β, B t x α β * ((inclusion (zero_le_one.trans hs) (V t β)).toLp : _ → ℂ) x) =
                  ((inclusion (zero_le_one.trans hs) (F t α)).toLp : _ → ℂ) x) →
            ∀ t ∈ Icc 0 T, V t = U t) ∧
          ∀ t ∈ Icc 0 T, sqrt (∑ α, ‖U t α‖ ^ 2) ≤
            C_E * exp (γ * t) * (sqrt (∑ α, ‖U₀ α‖ ^ 2) +
              ∫ τ in (0 : ℝ)..t, sqrt (∑ α, ‖F τ α‖ ^ 2)) := by
  let h : IsUniformHyperbolic T c₀ C₀ A₀ A B :=
    ⟨hT, hc₀, hc₀C₀, hA₀_herm, hA_herm, hCoerc, hSmooth, hBdd⟩
  obtain ⟨C_E, γ, hCE, hγ, hAll⟩ := h.friedrichsKato_linear_symmetricHyperbolic_core hs
  refine ⟨C_E, γ, hCE, hγ, fun U₀ F hF ↦ ?_⟩
  obtain ⟨U, hSol, hUniq, hEst⟩ := hAll U₀ F hF
  refine ⟨U, hSol, hUniq, fun t ht ↦ ?_⟩
  simpa only [vecNorm_eq] using hEst t ht

end TauCeti

end
