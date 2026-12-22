/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Compatibility

import Mathlib.MeasureTheory.Integral.Prod

/-!
# LSU Moser Exponents and Weak Damped Neumann Solutions

Ladyženskaja–Solonnikov–Ural'ceva (LSU) De Giorgi–Moser forcing threshold exponents
(`lsuBaseExponent`, `lsuMoserThreshold`), weak damped homogeneous Neumann parabolic solutions
(`IsWeakDampedNeumannSolution`), weak time-differentiation bridge, and product `L^p` factorization
on parabolic cylinders, proved under standard Lean axioms.

## Main declarations

In `PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev`:

* `lsuBaseExponent`, `lsuBaseExponent_def`, `lsuBaseExponent_apply`, `lsuMoserThreshold`,
  `lsuMoserThreshold_def`, `lsuMoserThreshold_apply`, `two_le_lsuBaseExponent`,
  `four_le_lsuMoserThreshold`, `lsuMoserThreshold_eq_four_of_le_two`,
  `lsuMoserThreshold_eq_of_two_le`, `one_add_half_lt_lsuMoserThreshold`,
  `lsuMoserThreshold_le_max`, `lsuMoserThreshold_lt_of_max_lt`.
* `IsWeakDampedNeumannSolution`, `isWeakDampedNeumannSolution_iff`,
  `isWeakDampedNeumannSolution_of_time_diff`, `memLp_prod_mul_of_ne_top`.
-/

noncomputable section
namespace PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev

open Filter MeasureTheory Set TopologicalSpace Topology PaperLib.PDE TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Real

/-! ### LSU Moser exponents -/

/-- Critical LSU parabolic Sobolev base exponent `r_N = max 2 (1 + N / 2)`. -/
public def lsuBaseExponent (N : ℕ) : ℝ := max 2 (1 + (N : ℝ) / 2)

/-- Definitional unfolding of `lsuBaseExponent` as `fun N ↦ max 2 (1 + (N : ℝ) / 2)`. -/
public theorem lsuBaseExponent_def :
    lsuBaseExponent = fun N : ℕ ↦ max 2 (1 + (N : ℝ) / 2) := by
  ext N; rw [lsuBaseExponent]

/-- Evaluation formula `lsuBaseExponent N = max 2 (1 + (N : ℝ) / 2)`. -/
@[simp, grind =]
public theorem lsuBaseExponent_apply (N : ℕ) :
    lsuBaseExponent N = max 2 (1 + (N : ℝ) / 2) := by
  rw [lsuBaseExponent]

/-- Critical LSU De Giorgi–Moser forcing threshold `q_LSU(N) = r_N² / (r_N - 1)`. -/
public def lsuMoserThreshold (N : ℕ) : ℝ := lsuBaseExponent N ^ 2 / (lsuBaseExponent N - 1)

/-- Definitional unfolding of `lsuMoserThreshold` as
`fun N ↦ lsuBaseExponent N ^ 2 / (lsuBaseExponent N - 1)`. -/
public theorem lsuMoserThreshold_def :
    lsuMoserThreshold = fun N : ℕ ↦ lsuBaseExponent N ^ 2 / (lsuBaseExponent N - 1) := by
  ext N; rw [lsuMoserThreshold]

/-- Evaluation formula `lsuMoserThreshold N = lsuBaseExponent N ^ 2 / (lsuBaseExponent N - 1)`. -/
@[simp, grind =]
public theorem lsuMoserThreshold_apply (N : ℕ) :
    lsuMoserThreshold N = lsuBaseExponent N ^ 2 / (lsuBaseExponent N - 1) := by
  rw [lsuMoserThreshold]

/-- Lower bound `2 ≤ lsuBaseExponent N` for every `N`. -/
public theorem two_le_lsuBaseExponent (N : ℕ) : 2 ≤ lsuBaseExponent N := by
  rw [lsuBaseExponent_apply]; exact le_max_left 2 _

/-- Universal lower bound `4 ≤ lsuMoserThreshold N` for every `N`. -/
public theorem four_le_lsuMoserThreshold (N : ℕ) : 4 ≤ lsuMoserThreshold N := by
  rw [lsuMoserThreshold_apply, le_div_iff₀ (by linarith [two_le_lsuBaseExponent N])]
  nlinarith [sq_nonneg (lsuBaseExponent N - 2)]

/-- For `N ≤ 2`, `lsuMoserThreshold N = 4`. -/
public theorem lsuMoserThreshold_eq_four_of_le_two {N : ℕ} (hN : N ≤ 2) :
    lsuMoserThreshold N = 4 := by
  have hN' : (N : ℝ) ≤ 2 := by exact_mod_cast hN
  rw [lsuMoserThreshold_apply, show lsuBaseExponent N = 2 by
    rw [lsuBaseExponent_apply, max_eq_left_iff]; linarith]; norm_num

/-- Closed rational formula `lsuMoserThreshold N = (N + 2)² / (2 N)` for `N ≥ 2`. -/
public theorem lsuMoserThreshold_eq_of_two_le {N : ℕ} (hN : 2 ≤ N) :
    lsuMoserThreshold N = ((N : ℝ) + 2) ^ 2 / (2 * N) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [lsuMoserThreshold_apply, show lsuBaseExponent N = 1 + (N : ℝ) / 2 by
    rw [lsuBaseExponent_apply, max_eq_right_iff]; linarith]
  field_simp [show (N : ℝ) ≠ 0 by linarith]; ring

/-- For every dimension `N`, `1 + N / 2 < lsuMoserThreshold N`. -/
public theorem one_add_half_lt_lsuMoserThreshold (N : ℕ) :
    1 + (N : ℝ) / 2 < lsuMoserThreshold N := by
  have hr2 := two_le_lsuBaseExponent N
  exact (show 1 + (N : ℝ) / 2 ≤ lsuBaseExponent N by
    rw [lsuBaseExponent_apply]; exact le_max_right _ _).trans_lt
    (by rw [lsuMoserThreshold_apply, lt_div_iff₀ (by linarith)]; nlinarith)

/-- For every `N ≥ 1`, `lsuMoserThreshold N ≤ max 4 ((N + 2)² / (2 N))`. -/
public theorem lsuMoserThreshold_le_max {N : ℕ} (hN : 1 ≤ N) :
    lsuMoserThreshold N ≤ max 4 (((N : ℝ) + 2) ^ 2 / (2 * N)) := by
  rcases lt_or_ge N 2 with hlt | hge
  · rw [lsuMoserThreshold_eq_four_of_le_two (by omega)]; exact le_max_left _ _
  · rw [lsuMoserThreshold_eq_of_two_le hge]; exact le_max_right _ _

/-- Any `q > max 4 ((N + 2)² / (2 N))` strictly exceeds `lsuMoserThreshold N` for `N ≥ 1`. -/
public theorem lsuMoserThreshold_lt_of_max_lt {N : ℕ} (hN : 1 ≤ N) {q : ℝ}
    (hq : max 4 (((N : ℝ) + 2) ^ 2 / (2 * N)) < q) : lsuMoserThreshold N < q :=
  (lsuMoserThreshold_le_max hN).trans_lt hq

/-! ### Weak damped Neumann solutions and space-time factorization -/

/-- Weak damped homogeneous Neumann parabolic solution of `κ ∂_t u - Δ u + β u = F`, `β ≥ 0`, on
a bounded open domain `Ω` and time interval `(0, T)` (`T > 0`). -/
public def IsWeakDampedNeumannSolution {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (T κ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) (β F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (uLinftyL2 : Lp (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) ⊤
      (volume.restrict (Ioo (0 : ℝ) T)))
    (uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))) : Prop :=
  Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧ 0 < T ∧
  (∀ᵐ z ∂parabolicCylinderMeasure ↑Ω T, 0 ≤ β z) ∧
  Integrable (fun z ↦ β z * u z) (parabolicCylinderMeasure ↑Ω T) ∧
  MemLp u 2 (parabolicCylinderMeasure ↑Ω T) ∧
  (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    (uLinftyL2 t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t)) ∧
  (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    (TauCeti.W1p.value (uH1 t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t)) ∧
  Integrable u₀ (volume.restrict ↑Ω) ∧ Integrable F (parabolicCylinderMeasure ↑Ω T) ∧
  ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → φ T = 0 →
    ∀ (ψ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ 1 ψ →
      -κ * (∫ z, u z * ψ z.1 * deriv φ z.2 ∂parabolicCylinderMeasure ↑Ω T) -
        κ * φ 0 * (∫ x in ↑Ω, u₀ x * ψ x) + (∫ t in Ioo 0 T, φ t * ∫ x in ↑Ω,
          inner ℝ (TauCeti.W1p.gradient (uH1 t) x) (gradient ψ x)) +
        (∫ z, β z * u z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T) =
      ∫ z, F z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T

/-- Characterization of `IsWeakDampedNeumannSolution Ω T κ u₀ β F u uLinftyL2 uH1` via boundedness
of `Ω`, positivity of `T`, nonnegative damping, integrability, slicewise identifications, and the
damped variational identity. -/
@[grind =]
public theorem isWeakDampedNeumannSolution_iff {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T κ : ℝ} {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {β F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uLinftyL2 : Lp (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) ⊤
      (volume.restrict (Ioo (0 : ℝ) T))}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))} :
    IsWeakDampedNeumannSolution Ω T κ u₀ β F u uLinftyL2 uH1 ↔
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧ 0 < T ∧
      (∀ᵐ z ∂parabolicCylinderMeasure ↑Ω T, 0 ≤ β z) ∧
      Integrable (fun z ↦ β z * u z) (parabolicCylinderMeasure ↑Ω T) ∧
      MemLp u 2 (parabolicCylinderMeasure ↑Ω T) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        (uLinftyL2 t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        (TauCeti.W1p.value (uH1 t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t)) ∧
      Integrable u₀ (volume.restrict ↑Ω) ∧ Integrable F (parabolicCylinderMeasure ↑Ω T) ∧
      ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → φ T = 0 →
        ∀ (ψ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ 1 ψ →
          -κ * (∫ z, u z * ψ z.1 * deriv φ z.2 ∂parabolicCylinderMeasure ↑Ω T) -
            κ * φ 0 * (∫ x in ↑Ω, u₀ x * ψ x) + (∫ t in Ioo 0 T, φ t * ∫ x in ↑Ω,
              inner ℝ (TauCeti.W1p.gradient (uH1 t) x) (gradient ψ x)) +
            (∫ z, β z * u z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T) =
          ∫ z, F z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T := by
  rw [IsWeakDampedNeumannSolution]

private lemma integrableOn_mul_continuous_Ioo' {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (L : X →L[ℝ] ℝ)
    (U : Lp X p (volume.restrict (Ioo (0 : ℝ) T))) {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun t ↦ g t * L (U t)) (Ioo 0 T) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hg.continuousOn
  have hg_bd : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ‖g t‖ ≤ max B 0 :=
    ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
      ((ae_restrict_mem isClosed_Icc.measurableSet).mono fun t ht ↦
        (hB t ht).trans (le_max_left _ _))
  exact (L.integrable_comp ((Lp.memLp U).integrable Fact.out)).bdd_mul
    hg.aestronglyMeasurable hg_bd

/-- Weak time-differentiation bridge: differentiating `κ ∂_t ρ - Δ ρ = G` with weak derivative
`∂_t G = -β u + F` yields `IsWeakDampedNeumannSolution` for `u = ∂_t ρ` with initial datum
`κ⁻¹ (Δ_w ρ₀ + G₀)`. -/
public theorem isWeakDampedNeumannSolution_of_time_diff {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : κ ≠ 0) {ρ₀ : TauCeti.Wkp volume Ω 2 2}
    (hρ₀_compat : IsNeumannCompatibleW2p Ω 2 ρ₀)
    {ρ_sp : BochnerW1p T 2 (TauCeti.W1p volume Ω 2)}
    (htr0_sp : bochnerW1pHasTraceZero ρ_sp (TauCeti.Wkp.firstOrder 1 ρ₀))
    {G₀ : EuclideanSpace ℝ (Fin N) → ℝ} (hG₀_int : Integrable G₀ (volume.restrict ↑Ω))
    {G β F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hG_int : Integrable G (parabolicCylinderMeasure ↑Ω T))
    (hβ_nn : ∀ᵐ z ∂parabolicCylinderMeasure ↑Ω T, 0 ≤ β z)
    (hβu_int : Integrable (fun z ↦ β z * u z) (parabolicCylinderMeasure ↑Ω T))
    (hu_l2 : MemLp u 2 (parabolicCylinderMeasure ↑Ω T))
    (hF_int : Integrable F (parabolicCylinderMeasure ↑Ω T))
    {uLinftyL2 : Lp (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) ⊤
      (volume.restrict (Ioo (0 : ℝ) T))}
    (hLinfty : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (uLinftyL2 t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t))
    (hu_sp : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (TauCeti.W1p.value (bochnerW1pDeriv ρ_sp t) : _ → ℝ)
        =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t))
    (hρ_eq : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ψ →
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        κ * (∫ x in ↑Ω, u (x, t) * ψ x) +
          (∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (bochnerW1pValue ρ_sp t) x)
            (gradient ψ x)) = ∫ x in ↑Ω, G (x, t) * ψ x)
    (hG_dt : ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → φ T = 0 →
      ∀ (ψ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ 1 ψ →
        -(∫ z, G z * ψ z.1 * deriv φ z.2 ∂parabolicCylinderMeasure ↑Ω T) -
            φ 0 * (∫ x in ↑Ω, G₀ x * ψ x) =
          ∫ z, (-β z * u z + F z) * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T) :
    IsWeakDampedNeumannSolution Ω T κ
      (fun x ↦ κ⁻¹ * ((wkpWeakLaplacian ρ₀ : _ → ℝ) x + G₀ x))
      β F u uLinftyL2 (bochnerW1pDeriv ρ_sp) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have := isFiniteMeasure_parabolicCylinderMeasure hΩ T; have hu_l1 := hu_l2.integrable one_le_two
  refine ⟨hΩ, hT, hβ_nn, hβu_int, hu_l2, hLinfty, hu_sp,
    (((Lp.memLp (wkpWeakLaplacian ρ₀)).integrable one_le_two).add hG₀_int).const_mul κ⁻¹,
    hF_int, fun φ hφ hφT ψ hψ ↦ ?_⟩
  obtain ⟨Gψ, hG⟩ := exists_w1pGradPairingCLM hΩ 2 hψ
  have hu_slice_int : IntegrableOn (fun t ↦ deriv φ t * (κ * ∫ x in ↑Ω, u (x, t) * ψ x))
      (Ioo 0 T) volume := by
    have hprod := integrable_parabolicCylinder_test_mul hΩ hu_l1 hψ.continuous
      (hφ.continuous_deriv le_rfl); rw [parabolicCylinderMeasure_def] at hprod
    refine (hprod.integral_prod_right.const_mul κ).congr (.of_forall fun t ↦ ?_)
    dsimp only; rw [show (fun x ↦ u (x, t) * ψ x * deriv φ t) =
      fun x ↦ deriv φ t * (u (x, t) * ψ x) by ext x; ring, integral_const_mul]; ring
  have hsum : (∫ t in Ioo 0 T, deriv φ t * (κ * ∫ x in ↑Ω, u (x, t) * ψ x)) +
      (∫ t in Ioo 0 T, deriv φ t * Gψ (bochnerW1pValue ρ_sp t)) =
      ∫ t in Ioo 0 T, deriv φ t * ∫ x in ↑Ω, G (x, t) * ψ x := by
    rw [← integral_add hu_slice_int
      (integrableOn_mul_continuous_Ioo' Gψ (bochnerW1pValue ρ_sp) (hφ.continuous_deriv le_rfl))]
    exact integral_congr_ae ((hρ_eq ψ hψ).mono fun t ht ↦ by
      dsimp only at ht ⊢; rw [← mul_add, hG]; exact congrArg (deriv φ t * ·) ht)
  have hκ_pull : ∫ t in Ioo 0 T, deriv φ t * (κ * ∫ x in ↑Ω, u (x, t) * ψ x) =
      κ * ∫ t in Ioo 0 T, deriv φ t * ∫ x in ↑Ω, u (x, t) * ψ x := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
  have hu₀_pair :
      κ * φ 0 * (∫ x in ↑Ω, (κ⁻¹ * ((wkpWeakLaplacian ρ₀ : _ → ℝ) x + G₀ x)) * ψ x) =
      φ 0 * ((∫ x in ↑Ω, (wkpWeakLaplacian ρ₀ : _ → ℝ) x * ψ x) + ∫ x in ↑Ω, G₀ x * ψ x) := by
    obtain ⟨B, hB⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
    have hMψ : ∀ᵐ x ∂volume.restrict ↑Ω, ‖ψ x‖ ≤ max B 0 :=
      ae_mono (Measure.restrict_mono subset_closure le_rfl)
        ((ae_restrict_mem isClosed_closure.measurableSet).mono fun x hx ↦
          (hB x hx).trans (le_max_left _ _))
    have hi_G₀ : Integrable (fun x ↦ G₀ x * ψ x) (volume.restrict ↑Ω) := by
      simpa [mul_comm] using hG₀_int.bdd_mul hψ.continuous.aestronglyMeasurable hMψ
    have hi_L : Integrable (fun x ↦ (wkpWeakLaplacian ρ₀ : _ → ℝ) x * ψ x)
        (volume.restrict ↑Ω) := by
      simpa [mul_comm] using ((Lp.memLp (wkpWeakLaplacian ρ₀)).integrable one_le_two).bdd_mul
        hψ.continuous.aestronglyMeasurable hMψ
    rw [show (fun x ↦ (κ⁻¹ * ((wkpWeakLaplacian ρ₀ : _ → ℝ) x + G₀ x)) * ψ x) =
        fun x ↦ κ⁻¹ * (((wkpWeakLaplacian ρ₀ : _ → ℝ) x * ψ x) + G₀ x * ψ x) by ext x; ring,
      integral_const_mul, integral_add hi_L hi_G₀]; field_simp [hκ]
  have hG_rhs : ∫ z, (-β z * u z + F z) * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T =
      -(∫ z, β z * u z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T) +
        ∫ z, F z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T := by
    rw [show (fun z ↦ (-β z * u z + F z) * ψ z.1 * φ z.2) =
        fun z ↦ F z * ψ z.1 * φ z.2 - β z * u z * ψ z.1 * φ z.2 by ext z; ring,
      integral_sub (integrable_parabolicCylinder_test_mul hΩ hF_int hψ.continuous hφ.continuous)
        (integrable_parabolicCylinder_test_mul hΩ hβu_int hψ.continuous hφ.continuous),
      sub_eq_neg_add]
  have hgrad_d : (∫ t in Ioo 0 T, φ t * ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient
      (bochnerW1pDeriv ρ_sp t) x) (gradient ψ x)) =
      ∫ t in Ioo 0 T, φ t * Gψ (bochnerW1pDeriv ρ_sp t) :=
    integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [← hG])
  have hstep (uC uI uK gI gC gL g0 l0 gdI gdG bI fI grhs g0I u0P : ℝ)
      (h1 : uC = uI) (h2 : uK = κ * uI) (h3 : uK + gL = gI) (h4 : gL = -φ 0 * g0I - gdG)
      (h5 : g0I = -l0) (h6 : gC = gI) (h7 : -gC - φ 0 * g0 = grhs) (h8 : grhs = -bI + fI)
      (h9 : u0P = φ 0 * (l0 + g0)) (h10 : gdI = gdG) :
      -κ * uC - u0P + gdI + bI = fI := by subst h1 h2 h4 h5 h6 h8 h9 h10; linarith
  exact hstep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (integral_parabolicCylinderMeasure_mul hΩ hu_l1 hψ.continuous (hφ.continuous_deriv le_rfl))
    hκ_pull hsum (bochnerW1p_ibp_clm Gψ htr0_sp hφ hφT)
    ((hG _).trans (isNeumannCompatibleW2p_pairing_of_isBounded hΩ hρ₀_compat hψ))
    (integral_parabolicCylinderMeasure_mul hΩ hG_int hψ.continuous (hφ.continuous_deriv le_rfl))
    (hG_dt φ hφ hφT ψ hψ) hG_rhs hu₀_pair hgrad_d

/-- Product `L^p` membership and norm factorization for separated space-time functions on
`Ω × (0, T)` (`0 < p < ∞`). -/
public theorem memLp_prod_mul_of_ne_top {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    {g : ℝ → ℝ} (hg : MemLp g p (volume.restrict (Ioo (0 : ℝ) T)))
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv : MemLp v p (volume.restrict Ω)) :
    MemLp (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ g z.2 * v z.1) p
        (parabolicCylinderMeasure Ω T) ∧
      lpNorm (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ g z.2 * v z.1) p
        (parabolicCylinderMeasure Ω T) =
        lpNorm g p (volume.restrict (Ioo (0 : ℝ) T)) * lpNorm v p (volume.restrict Ω) := by
  let μ := volume.restrict Ω; let ν := volume.restrict (Ioo (0 : ℝ) T)
  have hmeas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ g z.2 * v z.1)
      (μ.prod ν) :=
    (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (hv.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have hgm : AEMeasurable (fun y ↦ ‖g y‖ₑ ^ p.toReal) ν :=
    hg.aestronglyMeasurable.eNorm.pow_const p.toReal
  have hvm : AEMeasurable (fun x ↦ ‖v x‖ₑ ^ p.toReal) μ :=
    hv.aestronglyMeasurable.eNorm.pow_const p.toReal
  have hp_meas : AEMeasurable (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      ‖g z.2‖ₑ ^ p.toReal * ‖v z.1‖ₑ ^ p.toReal) (μ.prod ν) :=
    (hgm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (hvm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have heq : eLpNorm (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ g z.2 * v z.1) p (μ.prod ν) =
      eLpNorm g p ν * eLpNorm v p μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hmeas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hv.aestronglyMeasurable,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p.toReal)]
    congr 1; rw [lintegral_congr fun z ↦ by
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (ENNReal.toReal_pos hp0 hpt).le],
      lintegral_prod_symm _ hp_meas]
    simp_rw [lintegral_const_mul'' _ hvm, lintegral_mul_const'' _ hgm]; rfl
  refine ⟨?_, ?_⟩
  · rw [parabolicCylinderMeasure_def]
    exact (memLp_iff_eLpNorm_of_ne_zero hp0).mpr
      (heq.trans_lt (ENNReal.mul_lt_top hg.eLpNorm_lt_top hv.eLpNorm_lt_top))
  · rw [lpNorm, lpNorm, lpNorm, parabolicCylinderMeasure_def, heq, ENNReal.toReal_mul]

end PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev
