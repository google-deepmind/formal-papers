module

public import PaperLib.Analysis.ODE.PeriodicPoincare
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Calculus.ContinuousMap.Basic
public import TauCeti.Analysis.Normed.Module.Complexification

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Hadamard Blow-Up, Volterra Implicitization, and Periodic-Orbit Branches

This module develops the functional-analytic reduction of local periodic-orbit bifurcation for
parameter-dependent autonomous ordinary differential equations `x'(t) = f μ (x(t))` around a
smooth branch of equilibria `xStar : ℝ → E`:

1. **Linear Volterra propagator and complexified operator exponential on eigenvectors**:
   for a bounded linear operator `A₀ : E →L[ℝ] E` on a Banach space `E`, the Volterra operator
   `ODE.volterraLinear T₀ A₀ = id - T₀ • (unitIntervalIntegral ∘ postcomp A₀)` on
   `C(unitInterval, E)` is invertible (`ODE.isInvertible_volterraLinear`), and `(exp (t • B))`
   acts on complex eigenvectors by `Complex.exp (μ * t)`
   (`ODE.complexify_exp_smul_apply_of_eq_smul`).
2. **Hadamard blow-up and rescaled Poincaré displacement**:
   given a `C^(k+1)` (`1 ≤ k`) family `f : ℝ → E → E` and equilibrium curve `xStar`, dividing out
   the radial amplitude `ε` via Hadamard integration over `unitInterval` and solving the Volterra
   integral equation on `C(unitInterval, E)` via the Banach-space implicit function theorem yields
   a `C^k` rescaled Poincaré displacement `G(ε, μ, τ, z)` agreeing at `ε = 0` with the linear
   monodromy defect `exp ((T₀ * (1 + τ)) • A μ) z - z` and lifting every zero of `G` with `ε ≠ 0`
   to a genuinely non-constant periodic trajectory (`ODE.exists_rescaled_poincare_displacement`).
3. **Periodic-orbit branch from a two-space spectral splitting**:
   on a finite-dimensional real normed space `E = span ℝ {u₀, v₀} ⊕ W` where `exp (T₀ • A₀)` fixes
   `u₀, v₀` and `exp (T₀ • A₀) - 1` restricts to an automorphism of `W`, transversality
   `deriv (Re ∘ lam) μ₀ ≠ 0` makes the endpoint Fréchet derivative invertible and produces a `C^k`
   branch of non-constant periodic orbits (`ODE.exists_periodicOrbit_branch_of_splitting`).
4. **Non-vacuity and sharpness witnesses**:
   `ODE.harmonicOscillatorField` admits `2π`-periodic trajectories through every nonzero initial
   state (`ODE.harmonicOscillatorField_periodic_witness`), while `ODE.radialContractionField` has
   no nontrivial fixed vector of `exp (T • (-id))` and admits no nonzero periodic orbit
   (`ODE.radialContractionField_no_periodic_witness`).

## Main declarations

- `ODE.volterraLinear`, `ODE.volterraLinear_def`, `ODE.volterraLinear_apply`,
  `ODE.isInvertible_volterraLinear`.
- `ODE.complexify_exp_smul_apply_of_eq_smul`, `ODE.contDiffOn_fderiv_equilibria`.
- `ODE.exists_rescaled_poincare_displacement`: Banach-space Hadamard–Volterra Poincaré map.
- `ODE.exists_periodicOrbit_branch_of_splitting`: periodic-orbit branch under spectral splitting.
- `ODE.harmonicOscillatorField`, `ODE.harmonicOscillatorField_periodic_witness`,
  `ODE.radialContractionField`, `ODE.radialContractionField_no_periodic_witness`.

## References

* Marat Rafikov, Alexandre Molter, João Inácio Moreira Bezerra, Elvira Rafikova, Maria Cristina
  Varriale, *Chaotic dynamics of the sugarcane borer-two parasitoid agroecosystem with
  seasonality*, arXiv:2211.00108 (2022) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory NormedSpace Set Topology
open scoped ContDiff Interval

namespace ODE

/-! ### 1. Linear Volterra Propagator and Complexified Operator Exponential -/

section VolterraLinear

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear Volterra Picard operator `γ ↦ γ - T₀ • ∫₀^· A₀ (γ s) ds` on `C(unitInterval, E)`. -/
noncomputable def volterraLinear (T₀ : ℝ) (A₀ : E →L[ℝ] E) :
    C(unitInterval, E) →L[ℝ] C(unitInterval, E) :=
  ContinuousLinearMap.id ℝ C(unitInterval, E) -
    T₀ • (ContinuousMap.unitIntervalIntegral.comp
      (ContinuousMap.applyContinuousLinearMap (ContinuousMap.const unitInterval A₀)))

/-- Definitional unfolding of `ODE.volterraLinear`. -/
theorem volterraLinear_def (T₀ : ℝ) (A₀ : E →L[ℝ] E) :
    volterraLinear T₀ A₀ =
      ContinuousLinearMap.id ℝ C(unitInterval, E) -
        T₀ • (ContinuousMap.unitIntervalIntegral.comp
          (ContinuousMap.applyContinuousLinearMap (ContinuousMap.const unitInterval A₀))) := by
  rw [volterraLinear]

@[simp, grind =]
theorem volterraLinear_apply (T₀ : ℝ) (A₀ : E →L[ℝ] E) (γ : C(unitInterval, E))
    (t : unitInterval) :
    volterraLinear T₀ A₀ γ t =
      γ t - T₀ • ∫ s in (0 : ℝ)..(t : ℝ), A₀ (γ (Set.projIcc 0 1 zero_le_one s)) := by
  simp [volterraLinear]

private lemma eq_exp_of_volterra_eq [CompleteSpace E] {T : ℝ} {B : E →L[ℝ] E}
    {γ : C(unitInterval, E)} {z₀ : E}
    (hγ : ∀ t : unitInterval,
      γ t = z₀ + T • ∫ s in (0 : ℝ)..(t : ℝ), B (γ (Set.projIcc 0 1 zero_le_one s))) :
    ∀ t : unitInterval, γ t = NormedSpace.exp (((t : ℝ) * T) • B) z₀ := by
  let g_int : ℝ → E := fun s ↦ B (γ (Set.projIcc 0 1 zero_le_one s))
  have hg_cont : Continuous g_int := B.continuous.comp (γ.continuous.comp continuous_projIcc)
  let y : ℝ → E := fun t ↦ z₀ + T • ∫ s in (0 : ℝ)..t, g_int s
  have hy_eq (t : unitInterval) : y (t : ℝ) = γ t := (hγ t).symm
  have hy_hd (t : ℝ) : HasDerivAt y (T • g_int t) t := by
    have hint := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
    simpa [y] using (hint.const_smul T).const_add z₀
  let w : ℝ → E := fun t ↦ NormedSpace.exp ((t * T) • B) z₀
  have hw_hd (t : ℝ) : HasDerivAt w ((T • B) (w t)) t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • (T • B)) z₀)
        ((T • B) (NormedSpace.exp (t • (T • B)) z₀)) t := by
      simpa [mul_apply_eq_comp] using
        (hasDerivAt_exp_smul_const' (T • B) t).clm_apply (hasDerivAt_const t z₀)
    simpa [w, smul_smul, mul_comm] using h1
  intro t
  rw [← hy_eq t]
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ x ↦ (T • B) x) (s := fun _ ↦ Set.univ)
    (K := ‖T • B‖₊) (fun _ _ ↦ (T • B).lipschitzWith.lipschitzOnWith)
    (fun r _ ↦ (hy_hd r).continuousAt.continuousWithinAt)
    (fun r hr ↦ by
      have hproj : g_int r = B (y r) := by
        change B (γ (Set.projIcc 0 1 zero_le_one r)) = B (y r)
        rw [← hy_eq (Set.projIcc 0 1 zero_le_one r), Set.coe_projIcc,
          min_eq_right (hr.2.le.trans t.property.2), max_eq_right hr.1]
      simpa [hproj] using (hy_hd r).hasDerivWithinAt)
    (fun _ _ ↦ mem_univ _)
    (fun r _ ↦ (hw_hd r).continuousAt.continuousWithinAt)
    (fun r _ ↦ (hw_hd r).hasDerivWithinAt)
    (fun _ _ ↦ mem_univ _) (by simp [y, w]) ⟨t.property.1, le_rfl⟩

/-- On a real Banach space `E`, `ODE.volterraLinear T₀ A₀` is invertible as a continuous linear
operator on `C(unitInterval, E)`. -/
theorem isInvertible_volterraLinear [CompleteSpace E] (T₀ : ℝ) (A₀ : E →L[ℝ] E) :
    (volterraLinear T₀ A₀).IsInvertible := by
  let E_pos : C(unitInterval, E →L[ℝ] E) :=
    ⟨fun t ↦ NormedSpace.exp (((t : ℝ) * T₀) • A₀),
      (NormedSpace.contDiff_exp ℝ (k := 1)).continuous.comp
        ((continuous_subtypeVal.mul continuous_const).smul continuous_const)⟩
  let E_neg : C(unitInterval, E →L[ℝ] E) :=
    ⟨fun t ↦ NormedSpace.exp ((-((t : ℝ) * T₀)) • A₀),
      (NormedSpace.contDiff_exp ℝ (k := 1)).continuous.comp
        ((continuous_subtypeVal.mul continuous_const).neg.smul continuous_const)⟩
  let P_A : C(unitInterval, E) →L[ℝ] C(unitInterval, E) :=
    ContinuousMap.applyContinuousLinearMap (ContinuousMap.const unitInterval A₀)
  let R : C(unitInterval, E) →L[ℝ] C(unitInterval, E) :=
    ContinuousLinearMap.id ℝ C(unitInterval, E) +
      T₀ • (ContinuousMap.applyContinuousLinearMap E_pos |>.comp
        (ContinuousMap.unitIntervalIntegral.comp
          ((ContinuousMap.applyContinuousLinearMap E_neg).comp P_A)))
  have hright (ψ : C(unitInterval, E)) : volterraLinear T₀ A₀ (R ψ) = ψ := by
    let ψ_ext : ℝ → E := fun s ↦ ψ (Set.projIcc 0 1 zero_le_one s)
    have hψ_cont : Continuous ψ_ext := ψ.continuous.comp continuous_projIcc
    let g_int : ℝ → E := fun s ↦ NormedSpace.exp ((-(s * T₀)) • A₀) (A₀ (ψ_ext s))
    have hg_cont : Continuous g_int := by
      have hexp_c : Continuous fun s : ℝ ↦ NormedSpace.exp ((-(s * T₀)) • A₀) :=
        (NormedSpace.contDiff_exp ℝ (k := 1)).continuous.comp
          ((continuous_id.mul continuous_const).neg.smul continuous_const)
      exact hexp_c.clm_apply (A₀.continuous.comp hψ_cont)
    let G : ℝ → E := fun t ↦ ∫ s in (0 : ℝ)..t, g_int s
    let Φ : ℝ → E := fun t ↦ T₀ • NormedSpace.exp ((t * T₀) • A₀) (G t)
    have hΦ_eq (t : unitInterval) : R ψ t = ψ t + Φ (t : ℝ) := by
      simp only [R, P_A, E_pos, E_neg, add_apply, ContinuousLinearMap.id_apply, smul_apply,
        ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        ContinuousMap.applyContinuousLinearMap_apply, ContinuousMap.coe_mk,
        ContinuousMap.unitIntervalIntegral_apply, ContinuousMap.const_apply, Φ, G]
      refine congrArg (fun u ↦ ψ t + T₀ • NormedSpace.exp (((t : ℝ) * T₀) • A₀) u)
        (intervalIntegral.integral_congr fun s hs ↦ ?_)
      rw [Set.uIcc_of_le t.property.1] at hs
      have hs_proj : ((Set.projIcc 0 1 zero_le_one s : unitInterval) : ℝ) = s := by
        rw [Set.coe_projIcc, min_eq_right (hs.2.trans t.property.2), max_eq_right hs.1]
      simp [g_int, ψ_ext, hs_proj]
    have hΦ_hd (t : ℝ) : HasDerivAt Φ (T₀ • A₀ (ψ_ext t + Φ t)) t := by
      have hG_hd : HasDerivAt G (g_int t) t :=
        intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
          (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
      have hexp_hd : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((r * T₀) • A₀))
          ((T₀ • A₀).comp (NormedSpace.exp ((t * T₀) • A₀))) t := by
        simpa [smul_smul, mul_comm, ContinuousLinearMap.mul_def] using
          hasDerivAt_exp_smul_const' (T₀ • A₀) t
      have hprod := (hexp_hd.clm_apply hG_hd).const_smul T₀
      refine hprod.congr_deriv ?_
      have hcancel : NormedSpace.exp ((t * T₀) • A₀) (g_int t) = A₀ (ψ_ext t) := by
        simp only [g_int, ← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
          NormedSpace.exp_zero, one_apply_eq_self]
      simp only [Φ, hcancel, ContinuousLinearMap.comp_apply, smul_apply, map_add, map_smul]
      abel_nf
    ext t
    have hΦ_cont : Continuous Φ :=
      continuous_iff_continuousAt.mpr fun s ↦ (hΦ_hd s).continuousAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (t : ℝ))
      (fun s _ ↦ hΦ_hd s)
      (((A₀.continuous.comp (hψ_cont.add hΦ_cont)).const_smul T₀).intervalIntegrable 0 (t : ℝ))
    have hΦ0 : Φ 0 = 0 := by simp [Φ, G]
    rw [hΦ0, sub_zero, intervalIntegral.integral_smul] at hftc
    have hint_eq : (∫ s in (0 : ℝ)..(t : ℝ), A₀ (R ψ (Set.projIcc 0 1 zero_le_one s))) =
        ∫ s in (0 : ℝ)..(t : ℝ), A₀ (ψ_ext s + Φ s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le t.property.1] at hs
      rw [hΦ_eq (Set.projIcc 0 1 zero_le_one s)]
      have hs_proj : ((Set.projIcc 0 1 zero_le_one s : unitInterval) : ℝ) = s := by
        rw [Set.coe_projIcc, min_eq_right (hs.2.trans t.property.2), max_eq_right hs.1]
      simp [ψ_ext, hs_proj]
    rw [volterraLinear_apply, hint_eq, hftc, hΦ_eq t, add_sub_cancel_right]
  have hinj : Function.Injective (volterraLinear T₀ A₀) := by
    intro γ₁ γ₂ h
    have hsub : volterraLinear T₀ A₀ (γ₁ - γ₂) = 0 := by rw [map_sub, h, sub_self]
    have h0 := eq_exp_of_volterra_eq (T := T₀) (B := A₀) (γ := γ₁ - γ₂) (z₀ := (0 : E))
      fun t ↦ by
        have ht := congrArg (· t) hsub
        rw [volterraLinear_apply, zero_apply, sub_eq_zero] at ht
        rw [zero_add]; exact ht
    ext t
    have ht := h0 t
    simp only [sub_apply, map_zero] at ht
    exact sub_eq_zero.mp ht
  let e : C(unitInterval, E) ≃L[ℝ] C(unitInterval, E) :=
    ContinuousLinearEquiv.ofContinuousLinearMap (volterraLinear T₀ A₀) R
      (by ext γ t; exact congrArg (· t) (hright γ))
      (by ext γ t; exact congrArg (· t) (hinj (hright (volterraLinear T₀ A₀ γ))))
  exact ⟨e, rfl⟩

/-- The complexification of `NormedSpace.exp (t • B)` (`0 ≤ t`) acts on any complex eigenvector
`B.complexify z = μ • z` by multiplication by `Complex.exp (μ * t)`. -/
theorem complexify_exp_smul_apply_of_eq_smul [CompleteSpace E]
    (B : E →L[ℝ] E) {z : TauCeti.Complexification E} {μ : ℂ}
    (heig : B.complexify z = μ • z) {t : ℝ} (ht : 0 ≤ t) :
    (NormedSpace.exp (t • B)).complexify z = Complex.exp (μ * t) • z := by
  let g : ℝ → TauCeti.Complexification E := fun s ↦ Complex.exp (μ * (s : ℂ)) • z
  have hcexp (s : ℝ) : HasDerivAt (fun r : ℝ ↦ Complex.exp (μ * (r : ℂ)))
      (Complex.exp (μ * (s : ℂ)) * μ) s :=
    (((hasDerivAt_id s).ofReal_comp).const_mul μ |>.congr_deriv (mul_one μ)).cexp
  have hz_re : B z.re = μ.re • z.re - μ.im • z.im := by
    simpa using congrArg TauCeti.Complexification.re heig
  have hz_im : B z.im = μ.im • z.re + μ.re • z.im := by
    simpa using congrArg TauCeti.Complexification.im heig
  have hg_re (s : ℝ) : HasDerivAt (fun r ↦ (g r).re) (B ((g s).re)) s := by
    have hd_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hcexp s)
    have hd_im := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hcexp s)
    refine ((hd_re.smul_const z.re).sub (hd_im.smul_const z.im)).congr_deriv ?_
    simp [g, hz_re, hz_im]; module
  have hg_im (s : ℝ) : HasDerivAt (fun r ↦ (g r).im) (B ((g s).im)) s := by
    have hd_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hcexp s)
    have hd_im := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hcexp s)
    refine ((hd_im.smul_const z.re).add (hd_re.smul_const z.im)).congr_deriv ?_
    simp [g, hz_re, hz_im]; module
  have hre_eq := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
    (fun s _ ↦ (hg_re s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hg_re s).hasDerivWithinAt) ht
  have him_eq := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
    (fun s _ ↦ (hg_im s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hg_im s).hasDerivWithinAt) ht
  have hg0 : g 0 = z := by simp [g]
  ext
  · rw [ContinuousLinearMap.complexify_apply_re, ← congrArg TauCeti.Complexification.re hg0,
      ← hre_eq]
  · rw [ContinuousLinearMap.complexify_apply_im, ← congrArg TauCeti.Complexification.im hg0,
      ← him_eq]

/-- Along a `C^(k+1)` branch `xStar : ℝ → E` of a `C^(k+1)` vector field `f`, the spatial
Fréchet derivative `A : ℝ → E →L[ℝ] E` is `C^k` on the open set `{μ ∈ U | xStar μ ∈ Ω}`. -/
theorem contDiffOn_fderiv_equilibria
    {U : Set ℝ} {Ω : Set E} {f : ℝ → E → E} {xStar : ℝ → E} {A : ℝ → E →L[ℝ] E} {k : ℕ∞}
    (hU : IsOpen U) (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ (k + 1) (Function.uncurry f) (U ×ˢ Ω))
    (hxStar : ContDiffOn ℝ (k + 1) xStar U)
    (hA : ∀ μ ∈ U, HasFDerivAt (f μ) (A μ) (xStar μ)) :
    IsOpen {μ ∈ U | xStar μ ∈ Ω} ∧ ContDiffOn ℝ k A {μ ∈ U | xStar μ ∈ Ω} := by
  set U' : Set ℝ := {μ ∈ U | xStar μ ∈ Ω}
  have hU'_open : IsOpen U' := isOpen_iff_mem_nhds.mpr fun μ hμ ↦ by
    have hcAt := (hxStar.contDiffAt (hU.mem_nhds hμ.1)).continuousAt
    exact Filter.inter_mem (hU.mem_nhds hμ.1) (hcAt.preimage_mem_nhds (hΩ.mem_nhds hμ.2))
  refine ⟨hU'_open, ?_⟩
  have hf' : ContDiffOn ℝ ((k : ℕ∞ω) + 1) (Function.uncurry f) (U ×ˢ Ω) := by exact_mod_cast hf
  have hfd : ContDiffOn ℝ (k : ℕ∞ω) (fderiv ℝ (Function.uncurry f)) (U ×ˢ Ω) :=
    hf'.fderiv_of_isOpen (hU.prod hΩ) le_rfl
  have hpath : ContDiffOn ℝ (k : ℕ∞ω) (fun μ : ℝ ↦ (μ, xStar μ)) U' :=
    contDiff_id.contDiffOn.prodMk
      (((by exact_mod_cast hxStar : ContDiffOn ℝ ((k : ℕ∞ω) + 1) xStar U).of_le
        le_self_add).mono fun _ (h : _ ∈ U') ↦ h.1)
  let preInr : ((ℝ × E) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.inr ℝ ℝ E).precomp E
  have hcomp : ContDiffOn ℝ (k : ℕ∞ω)
      (preInr ∘ fun μ ↦ fderiv ℝ (Function.uncurry f) (μ, xStar μ)) U' :=
    preInr.contDiff.comp_contDiffOn
      (hfd.comp hpath fun _ (hμ : _ ∈ U') ↦ ⟨hμ.1, hμ.2⟩)
  have hcongr : ContDiffOn ℝ (k : ℕ∞ω) A U' := hcomp.congr fun μ hμ ↦ by
    have hd : DifferentiableAt ℝ (Function.uncurry f) (μ, xStar μ) :=
      (hf'.contDiffAt ((hU.prod hΩ).mem_nhds ⟨hμ.1, hμ.2⟩)).differentiableAt (by simp)
    exact ((hA μ hμ.1).unique (hd.hasFDerivAt.comp (xStar μ) (hasFDerivAt_prodMk_right _ _)))
  exact_mod_cast hcongr

end VolterraLinear

/-! ### 2. Hadamard Blow-Up and Rescaled Poincaré Displacement -/

section HadamardVolterra

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Hadamard–Volterra rescaled Poincaré displacement map.**
Around an equilibrium branch `xStar` of a `C^(k+1)` (`1 ≤ k`) autonomous family `f : ℝ → E → E`
where `exp (T₀ • A μ₀) u₀ = u₀` (`T₀ > 0`) and `A μ₀ u₀ ≠ 0`, there exist an open neighborhood
`V` of `(0, μ₀, 0, u₀)` in `ℝ × ℝ × ℝ × E` and a `C^k` map `G : ℝ × ℝ × ℝ × E → E` coinciding at
`ε = 0` with `exp ((T₀ * (1 + τ)) • A μ) z - z` and lifting every zero `G (ε, μ, τ, z) = 0` to a
`T₀ * (1 + τ)`-periodic trajectory of `f μ` that is non-constant whenever `ε ≠ 0`. -/
theorem exists_rescaled_poincare_displacement [CompleteSpace E]
    {U : Set ℝ} {Ω : Set E} {f : ℝ → E → E} {xStar : ℝ → E} {A : ℝ → E →L[ℝ] E}
    {μ₀ T₀ : ℝ} {u₀ : E} {k : ℕ∞}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hμ₀ : μ₀ ∈ U) (hx₀ : xStar μ₀ ∈ Ω) (hk : 1 ≤ k)
    (hf : ContDiffOn ℝ (k + 1) (Function.uncurry f) (U ×ˢ Ω))
    (hxStar : ContDiffOn ℝ (k + 1) xStar U)
    (hf_eq : ∀ μ ∈ U, f μ (xStar μ) = 0)
    (hA : ∀ μ ∈ U, HasFDerivAt (f μ) (A μ) (xStar μ))
    (hT₀ : 0 < T₀) (hfix : NormedSpace.exp (T₀ • A μ₀) u₀ = u₀) (hAu₀ : A μ₀ u₀ ≠ 0) :
    ∃ (V : Set (ℝ × ℝ × ℝ × E)) (G : ℝ × ℝ × ℝ × E → E),
      IsOpen V ∧ (0, μ₀, 0, u₀) ∈ V ∧ ContDiffOn ℝ k G V ∧ G (0, μ₀, 0, u₀) = 0 ∧
      (∀ μ τ z, (0, μ, τ, z) ∈ V →
        G (0, μ, τ, z) = NormedSpace.exp ((T₀ * (1 + τ)) • A μ) z - z) ∧
      ∀ ε μ τ z, (ε, μ, τ, z) ∈ V → G (ε, μ, τ, z) = 0 →
        μ ∈ U ∧ 0 < T₀ * (1 + τ) ∧
        ∃ orb : ℝ → E,
          Function.Periodic orb (T₀ * (1 + τ)) ∧ orb 0 = xStar μ + ε • z ∧
          (∀ t : ℝ, orb t ∈ Ω ∧ HasDerivAt orb (f μ (orb t)) t) ∧
          (ε ≠ 0 → orb 0 ≠ xStar μ ∧ f μ (orb 0) ≠ 0 ∧ ∃ t : ℝ, orb t ≠ orb 0) := by
  have hk_ne : (k : ℕ∞ω) ≠ 0 := by
    intro h; have hk0 : k = 0 := by exact_mod_cast h
    rw [hk0] at hk; exact absurd hk (by decide)
  obtain ⟨hU'_open, -⟩ := contDiffOn_fderiv_equilibria hU hΩ hf hxStar hA
  set U' : Set ℝ := {μ ∈ U | xStar μ ∈ Ω}
  set g : ℝ × E → E := fun q ↦ f q.1 (xStar q.1 + q.2)
  set Ω_g : Set (ℝ × E) := {q | q.1 ∈ U ∧ xStar q.1 + q.2 ∈ Ω}
  have hΩ_g_open : IsOpen Ω_g := isOpen_iff_mem_nhds.mpr fun q hq ↦ by
    have hcAt : ContinuousAt (fun p : ℝ × E ↦ (p.1, xStar p.1 + p.2)) q :=
      continuousAt_fst.prodMk
        (((hxStar.contDiffAt (hU.mem_nhds hq.1)).continuousAt.comp continuousAt_fst).add
          continuousAt_snd)
    exact hcAt.preimage_mem_nhds ((hU.prod hΩ).mem_nhds ⟨hq.1, hq.2⟩)
  have hg_cd : ContDiffOn ℝ ((k : ℕ∞ω) + 1) g Ω_g := by
    have hf' : ContDiffOn ℝ ((k : ℕ∞ω) + 1) (Function.uncurry f) (U ×ˢ Ω) := by exact_mod_cast hf
    have hx' : ContDiffOn ℝ ((k : ℕ∞ω) + 1) xStar U := by exact_mod_cast hxStar
    exact hf'.comp (contDiff_fst.contDiffOn.prodMk
      ((hx'.comp contDiff_fst.contDiffOn fun _ (hq : _ ∈ Ω_g) ↦ hq.1).add
        contDiff_snd.contDiffOn))
      fun _ (hq : _ ∈ Ω_g) ↦ ⟨hq.1, hq.2⟩
  have hg_zero : ∀ μ ∈ U, g (μ, 0) = 0 := fun μ hμ ↦ by simp [g, hf_eq μ hμ]
  have hg_fd0 : ∀ μ ∈ U', fderiv ℝ g (μ, 0) ∘L ContinuousLinearMap.inr ℝ ℝ E = A μ :=
    fun μ hμ ↦ by
      have hd : DifferentiableAt ℝ g (μ, 0) :=
        (hg_cd.contDiffAt (hΩ_g_open.mem_nhds ⟨hμ.1, by simpa using hμ.2⟩)).differentiableAt
          (by simp)
      have hsl : HasFDerivAt (fun y ↦ g (μ, y)) (A μ) 0 := by
        have hA0 : HasFDerivAt (f μ) (A μ) (xStar μ + (0 : E)) := by simpa using hA μ hμ.1
        simpa [g, Function.comp_def] using
          hA0.comp (0 : E) ((hasFDerivAt_id (0 : E)).const_add (xStar μ))
      exact (hd.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right μ 0)).unique hsl
  set φ_seg : (ℝ × ℝ × E) × ℝ → ℝ × E := fun q ↦ (q.1.2.1, (q.2 * q.1.1) • q.1.2.2)
  have hφ_cd : ContDiff ℝ ∞ φ_seg := by fun_prop
  set W_seg : Set ((ℝ × ℝ × E) × ℝ) := φ_seg ⁻¹' Ω_g
  have hW_seg_open : IsOpen W_seg := hΩ_g_open.preimage hφ_cd.continuous
  set W_H : Set (ℝ × ℝ × E) := {p | ∀ s : unitInterval, (p, (s : ℝ)) ∈ W_seg}
  let segL : (ℝ × ℝ × E) →L[ℝ] C(unitInterval, (ℝ × ℝ × E) × ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun p ↦ ContinuousMap.const unitInterval (p, 0)
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }
      1 fun p ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun _ ↦ by simp
  let segS : C(unitInterval, (ℝ × ℝ × E) × ℝ) :=
    ⟨fun s ↦ (0, (s : ℝ)), continuous_const.prodMk continuous_subtypeVal⟩
  have hW_H_open : IsOpen W_H := isOpen_iff_mem_nhds.mpr fun p hp ↦ by
    have hev := ContinuousMap.eventually_mapsTo isCompact_univ hW_seg_open
      (f := segL p + segS) fun s _ ↦ by simpa [segL, segS] using hp s
    have hc : ContinuousAt (fun q ↦ segL q + segS) p :=
      (segL.continuous.add continuous_const).continuousAt
    filter_upwards [hc.preimage_mem_nhds hev] with q hq s
    simpa [segL, segS] using hq (mem_univ s)
  have h0_WH : ∀ μ ∈ U', ∀ z : E, (0, μ, z) ∈ W_H := fun μ hμ z _ ↦
    ⟨hμ.1, by simpa [φ_seg] using hμ.2⟩
  set H : ℝ × ℝ × E → E := fun p ↦
    ∫ s : unitInterval, (1 : ℝ) • (fderiv ℝ g (p.2.1, ((s : ℝ) * p.1) • p.2.2)) (0, p.2.2)
  have hH_cd : ContDiffOn ℝ k H W_H := by
    have hfd_cd : ContDiffOn ℝ k (fderiv ℝ g) Ω_g := by
      exact_mod_cast hg_cd.fderiv_of_isOpen hΩ_g_open le_rfl
    have hF_cd : ContDiffOn ℝ k
        (fun q : (ℝ × ℝ × E) × ℝ ↦ (fderiv ℝ g (φ_seg q)) (0, q.1.2.2)) W_seg :=
      (hfd_cd.comp (by fun_prop : ContDiff ℝ k φ_seg).contDiffOn fun _ hq ↦ hq).clm_apply
        (by fun_prop : ContDiff ℝ k fun q : (ℝ × ℝ × E) × ℝ ↦ ((0 : ℝ), q.1.2.2)).contDiffOn
    exact TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure unitInterval))
      (integrable_const (1 : ℝ)) continuous_subtypeVal hW_seg_open hF_cd fun _ hp ↦ hp
  have hH_zero : ∀ μ ∈ U', ∀ z : E, H (0, μ, z) = A μ z := fun μ hμ z ↦ by
    simpa [H] using DFunLike.congr_fun (hg_fd0 μ hμ) z
  have hH_smul : ∀ p ∈ W_H, p.1 • H p = g (p.2.1, p.1 • p.2.2) := fun ⟨ε, μ, z⟩ hp ↦ by
    have hμU : μ ∈ U := (hp 0).1
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ ↦ g (μ, (r * ε) • z))
        (ε • (fderiv ℝ g (μ, (s * ε) • z)) (0, z)) s := fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      have hmem : (μ, (s * ε) • z) ∈ Ω_g := hp ⟨s, hs⟩
      have hd : DifferentiableAt ℝ g (μ, (s * ε) • z) :=
        (hg_cd.contDiffAt (hΩ_g_open.mem_nhds hmem)).differentiableAt (by simp)
      have hray : HasDerivAt (fun r : ℝ ↦ (μ, (r * ε) • z)) (0, ε • z) s :=
        (hasDerivAt_const s μ).prodMk
          ((((hasDerivAt_id s).mul_const ε).congr_deriv (one_mul ε)).smul_const z)
      exact (hd.hasFDerivAt.comp_hasDerivAt s hray).congr_deriv (by
        have hp_eq : ((0 : ℝ), ε • z) = ε • ((0 : ℝ), z) := by simp
        rw [hp_eq, map_smul])
    have hcont_fd : ContinuousOn (fderiv ℝ g) Ω_g :=
      (hg_cd.fderiv_of_isOpen hΩ_g_open le_rfl).continuousOn
    have hcont_int : ContinuousOn
        (fun s : ℝ ↦ ε • (fderiv ℝ g (μ, (s * ε) • z)) (0, z)) (Icc 0 1) :=
      ((hcont_fd.comp (by fun_prop : Continuous fun s : ℝ ↦ (μ, (s * ε) • z)).continuousOn
        fun s hs ↦ hp ⟨s, hs⟩).clm_apply continuousOn_const).const_smul ε
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hcont_int.integrableOn_Icc)
    simp only [one_mul, zero_mul, zero_smul, hg_zero μ hμU, sub_zero] at hftc
    rw [← hftc, intervalIntegral.integral_smul, TauCeti.intervalIntegral_eq_integral_unitInterval]
    simp [H]
  -- Superposition and Volterra operator on `(ℝ × ℝ × ℝ × E) × C(unitInterval, E)`
  let embedParam : (ℝ × ℝ) × C(unitInterval, E) →L[ℝ] C(unitInterval, ℝ × ℝ × E) :=
    LinearMap.mkContinuous
      { toFun := fun q ↦ ⟨fun t ↦ (q.1.1, q.1.2, q.2 t), by fun_prop⟩
        map_add' := fun _ _ ↦ by ext t <;> simp
        map_smul' := fun _ _ ↦ by ext t <;> simp }
      1 fun q ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, one_mul,
          Prod.norm_mk, max_le_iff]
        exact ⟨le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
          (q.2.norm_coe_le_norm t).trans (le_max_right _ _)⟩
  let isoE : ULift.{u} E ≃L[ℝ] E := ContinuousLinearEquiv.ulift
  let unliftCLM : C(unitInterval, ULift.{u} E) →L[ℝ] C(unitInterval, E) :=
    ContinuousMap.applyContinuousLinearMap
      (ContinuousMap.const unitInterval isoE.toContinuousLinearMap)
  let N_H : (ℝ × ℝ) × C(unitInterval, E) → C(unitInterval, E) := fun q ↦
    unliftCLM (ContinuousMap.mkD (fun t ↦ isoE.symm (H (embedParam q t))) 0)
  set Ω_N : Set ((ℝ × ℝ) × C(unitInterval, E)) := {q | ∀ t : unitInterval, embedParam q t ∈ W_H}
  have hΩ_N_open : IsOpen Ω_N := isOpen_iff_mem_nhds.mpr fun q hq ↦ by
    have hev := ContinuousMap.eventually_mapsTo isCompact_univ hW_H_open fun t _ ↦ hq t
    filter_upwards [embedParam.continuous.continuousAt.preimage_mem_nhds hev] with q' hq' t
    exact hq' (mem_univ t)
  have hNH_cd : ContDiffOn ℝ (k : ℕ∞ω) N_H Ω_N := fun q hq ↦ by
    have hH_up : ContDiffOn ℝ (k : ℕ∞ω) (fun x ↦ isoE.symm (H x)) W_H :=
      isoE.symm.contDiff.comp_contDiffOn (by exact_mod_cast hH_cd)
    have hmkD := ContinuousMap.contDiffAt_mkD_comp k hW_H_open hH_up hq 0
    exact (unliftCLM.contDiff.contDiffAt.comp q
      (hmkD.comp q embedParam.contDiff.contDiffAt)).contDiffWithinAt
  have hNH_apply : ∀ q ∈ Ω_N, ∀ t : unitInterval, N_H q t = H (q.1.1, q.1.2, q.2 t) :=
    fun q hq t ↦ by
      have hcont : Continuous fun s : unitInterval ↦ isoE.symm (H (embedParam q s)) :=
        isoE.symm.continuous.comp
          (hH_cd.continuousOn.comp_continuous (embedParam q).continuous hq)
      simp only [N_H, unliftCLM, ContinuousMap.applyContinuousLinearMap_apply,
        ContinuousMap.const_apply, ContinuousLinearEquiv.coe_coe]
      rw [ContinuousMap.mkD_apply_of_continuous hcont, ContinuousLinearEquiv.apply_symm_apply]
      rfl
  let constCLM : E →L[ℝ] C(unitInterval, E) :=
    LinearMap.mkContinuous
      { toFun := ContinuousMap.const unitInterval
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
      1 fun x ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun _ ↦ by simp
  let p₀ : ℝ × ℝ × ℝ × E := (0, μ₀, 0, u₀)
  let γ₀ : C(unitInterval, E) :=
    ⟨fun t ↦ NormedSpace.exp (((t : ℝ) * T₀) • A μ₀) u₀,
      ((NormedSpace.contDiff_exp ℝ (k := 1)).continuous.comp
        ((continuous_subtypeVal.mul continuous_const).smul continuous_const)).clm_apply
        continuous_const⟩
  set Ω_F : Set ((ℝ × ℝ × ℝ × E) × C(unitInterval, E)) :=
    {q | ((q.1.1, q.1.2.1), q.2) ∈ Ω_N}
  have hΩ_F_open : IsOpen Ω_F := hΩ_N_open.preimage (by fun_prop)
  have hp₀_mem : (p₀, γ₀) ∈ Ω_F := fun t ↦ h0_WH μ₀ ⟨hμ₀, hx₀⟩ (γ₀ t)
  let F_V : (ℝ × ℝ × ℝ × E) × C(unitInterval, E) → C(unitInterval, E) := fun q ↦
    q.2 - constCLM q.1.2.2.2 -
      (T₀ * (1 + q.1.2.2.1)) • ContinuousMap.unitIntervalIntegral (N_H ((q.1.1, q.1.2.1), q.2))
  have hFV_cd : ContDiffOn ℝ (k : ℕ∞ω) F_V Ω_F := by
    have h1 : ContDiffOn ℝ (k : ℕ∞ω)
        (fun q : (ℝ × ℝ × ℝ × E) × C(unitInterval, E) ↦ q.2 - constCLM q.1.2.2.2) Ω_F :=
      (contDiff_snd.sub (constCLM.contDiff.comp (by fun_prop))).contDiffOn
    have hsc : ContDiffOn ℝ (k : ℕ∞ω)
        (fun q : (ℝ × ℝ × ℝ × E) × C(unitInterval, E) ↦ T₀ * (1 + q.1.2.2.1)) Ω_F :=
      (by fun_prop : ContDiff ℝ (k : ℕ∞ω) _).contDiffOn
    let projFV : (ℝ × ℝ × ℝ × E) × C(unitInterval, E) → (ℝ × ℝ) × C(unitInterval, E) :=
      fun q ↦ ((q.1.1, q.1.2.1), q.2)
    have hprojFV : ContDiff ℝ (k : ℕ∞ω) projFV := by fun_prop
    have hvec : ContDiffOn ℝ (k : ℕ∞ω)
        (fun q : (ℝ × ℝ × ℝ × E) × C(unitInterval, E) ↦
          ContinuousMap.unitIntervalIntegral (N_H ((q.1.1, q.1.2.1), q.2))) Ω_F :=
      (ContinuousMap.unitIntervalIntegral.contDiff.comp_contDiffOn
        (hNH_cd.comp hprojFV.contDiffOn fun _ (hq : _ ∈ Ω_F) ↦ hq)).congr fun _ _ ↦ rfl
    exact h1.sub (hsc.smul hvec)
  have hFV0 : F_V (p₀, γ₀) = 0 := by
    ext t
    have hNH0 : N_H ((0, μ₀), γ₀) =
        ContinuousMap.applyContinuousLinearMap (ContinuousMap.const unitInterval (A μ₀)) γ₀ := by
      ext s; rw [hNH_apply ((0, μ₀), γ₀) hp₀_mem s, hH_zero μ₀ ⟨hμ₀, hx₀⟩]; simp
    simp only [F_V, p₀, hNH0, add_zero, mul_one, sub_apply,
      smul_apply, ContinuousMap.unitIntervalIntegral_apply,
      ContinuousMap.applyContinuousLinearMap_apply, ContinuousMap.const_apply,
      zero_apply]
    have hduh := ContinuousLinearMap.exp_smul_apply_sub_eq_intervalIntegral
      (T₀ • A μ₀) (t : ℝ) u₀
    have hint_eq : (T₀ • ∫ s in (0 : ℝ)..(t : ℝ), A μ₀ (γ₀ (Set.projIcc 0 1 zero_le_one s))) =
        ∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp (s • (T₀ • A μ₀)) ((T₀ • A μ₀) u₀) := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le t.property.1] at hs
      have hs_proj : ((Set.projIcc 0 1 zero_le_one s : unitInterval) : ℝ) = s := by
        rw [Set.coe_projIcc, min_eq_right (hs.2.trans t.property.2), max_eq_right hs.1]
      have hcomm : T₀ • A μ₀ (NormedSpace.exp ((s * T₀) • A μ₀) u₀) =
          NormedSpace.exp (s • (T₀ • A μ₀)) ((T₀ • A μ₀) u₀) := by
        have hd1 := (hasDerivAt_exp_smul_const (T₀ • A μ₀) s).clm_apply (hasDerivAt_const s u₀)
        have hd2 := (hasDerivAt_exp_smul_const' (T₀ • A μ₀) s).clm_apply (hasDerivAt_const s u₀)
        simpa [mul_apply_eq_comp, smul_smul, mul_comm] using (hd1.unique hd2).symm
      simpa [γ₀, hs_proj] using hcomm
    change γ₀ t - u₀ - T₀ • ∫ s in (0 : ℝ)..(t : ℝ), A μ₀ (γ₀ (Set.projIcc 0 1 zero_le_one s)) = 0
    rw [hint_eq, ← hduh]
    simp [γ₀, smul_smul]
  have hslice_eq : (fun γ ↦ F_V (p₀, γ)) = fun γ ↦ volterraLinear T₀ (A μ₀) γ - constCLM u₀ := by
    ext γ t
    have hq_mem : ((0, μ₀), γ) ∈ Ω_N := fun s ↦ h0_WH μ₀ ⟨hμ₀, hx₀⟩ (γ s)
    have hNH_γ : N_H ((0, μ₀), γ) =
        ContinuousMap.applyContinuousLinearMap (ContinuousMap.const unitInterval (A μ₀)) γ := by
      ext s; rw [hNH_apply ((0, μ₀), γ) hq_mem s, hH_zero μ₀ ⟨hμ₀, hx₀⟩]; simp
    simp [F_V, p₀, volterraLinear, hNH_γ, sub_sub]
    abel
  have hD₂FV : fderiv ℝ F_V (p₀, γ₀) ∘L ContinuousLinearMap.inr ℝ _ _ =
      volterraLinear T₀ (A μ₀) := by
    have hsl : HasFDerivAt (fun γ ↦ F_V (p₀, γ)) (volterraLinear T₀ (A μ₀)) γ₀ := by
      rw [hslice_eq]; exact (volterraLinear T₀ (A μ₀)).hasFDerivAt.sub_const _
    exact (((hFV_cd.contDiffAt
      (hΩ_F_open.mem_nhds hp₀_mem)).differentiableAt hk_ne).hasFDerivAt.comp
      γ₀ (hasFDerivAt_prodMk_right p₀ γ₀)).unique hsl
  have hi_FV : (fderiv ℝ F_V (p₀, γ₀) ∘L ContinuousLinearMap.inr ℝ _ _).IsInvertible := by
    rw [hD₂FV]; exact isInvertible_volterraLinear T₀ (A μ₀)
  obtain ⟨U_ift, hU_ift_open, hp₀_ift, hγSol_cd⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hFV_cd hΩ_F_open hp₀_mem hk_ne hi_FV
  set γSol := (hFV_cd.contDiffAt (hΩ_F_open.mem_nhds hp₀_mem)).implicitFunction hk_ne hi_FV
  have hγSol0 : γSol p₀ = γ₀ := ContDiffAt.implicitFunction_apply_self _ hk_ne hi_FV
  have hγSol_ev : ∀ᶠ p in 𝓝 p₀, F_V (p, γSol p) = 0 := by
    simpa [hFV0] using ContDiffAt.eventually_apply_implicitFunction _ hk_ne hi_FV
  obtain ⟨W_sol, hW_sol_sub, hW_sol_open, hp₀_Wsol⟩ := mem_nhds_iff.mp hγSol_ev
  have hγSol_contAt : ContinuousAt γSol p₀ :=
    (hγSol_cd.contDiffAt (hU_ift_open.mem_nhds hp₀_ift)).continuousAt
  have hpair_mem : ∀ᶠ p in 𝓝 p₀, (p, γSol p) ∈ Ω_F :=
    (continuousAt_id.prodMk hγSol_contAt).preimage_mem_nhds
      (hΩ_F_open.mem_nhds (hγSol0.symm ▸ hp₀_mem))
  obtain ⟨W_dom, hW_dom_sub, hW_dom_open, hp₀_Wdom⟩ := mem_nhds_iff.mp hpair_mem
  have hH_ne_ev : ∀ᶠ p : ℝ × ℝ × ℝ × E in 𝓝 p₀, (p.1, p.2.1, p.2.2.2) ∈ W_H ∧
      H (p.1, p.2.1, p.2.2.2) ≠ 0 := by
    have hmem0 : (0, μ₀, u₀) ∈ W_H := h0_WH μ₀ ⟨hμ₀, hx₀⟩ u₀
    have hH0_ne : H (0, μ₀, u₀) ≠ 0 := by rwa [hH_zero μ₀ ⟨hμ₀, hx₀⟩ u₀]
    let projP : ℝ × ℝ × ℝ × E → ℝ × ℝ × E := fun p ↦ (p.1, p.2.1, p.2.2.2)
    have hproj_at : ContinuousAt projP p₀ := (by fun_prop : Continuous projP).continuousAt
    have hH_at : ContinuousAt H (projP p₀) :=
      (hH_cd.contDiffAt (hW_H_open.mem_nhds hmem0)).continuousAt
    filter_upwards [hproj_at.preimage_mem_nhds (hW_H_open.mem_nhds hmem0),
      (ContinuousAt.comp (f := projP) hH_at hproj_at).eventually_ne hH0_ne] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  obtain ⟨W_hne, hW_hne_sub, hW_hne_open, hp₀_Whne⟩ := mem_nhds_iff.mp hH_ne_ev
  set V : Set (ℝ × ℝ × ℝ × E) :=
    U_ift ∩ W_sol ∩ W_dom ∩ W_hne ∩
      {p | p.2.1 ∈ U' ∧ 0 < T₀ * (1 + p.2.2.1)}
  have hV_open : IsOpen V :=
    ((((hU_ift_open.inter hW_sol_open).inter hW_dom_open).inter hW_hne_open).inter
      ((hU'_open.preimage (continuous_fst.comp continuous_snd)).inter
        (isOpen_lt continuous_const
          (continuous_const.mul (continuous_const.add
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))))))
  have hp₀_V : p₀ ∈ V :=
    ⟨⟨⟨⟨hp₀_ift, hp₀_Wsol⟩, hp₀_Wdom⟩, hp₀_Whne⟩, ⟨hμ₀, hx₀⟩, by simp [p₀, hT₀]⟩
  let eval1 : C(unitInterval, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ (1 : unitInterval)
  let G : ℝ × ℝ × ℝ × E → E := fun p ↦ eval1 (γSol p) - p.2.2.2
  have hG_cd : ContDiffOn ℝ k G V := by
    have h1 : ContDiffOn ℝ (k : ℕ∞ω) G V :=
      (eval1.contDiff.comp_contDiffOn
        (hγSol_cd.mono fun _ (hp : _ ∈ V) ↦ hp.1.1.1.1)).sub
          (by fun_prop : ContDiff ℝ _ _).contDiffOn
    exact_mod_cast h1
  have hG0 : G p₀ = 0 := by
    simp [G, eval1, hγSol0, γ₀, hfix, p₀]
  refine ⟨V, G, hV_open, hp₀_V, hG_cd, hG0, ?_, ?_⟩
  · intro μ τ z hpV
    have hsol : F_V ((0, μ, τ, z), γSol (0, μ, τ, z)) = 0 := hW_sol_sub hpV.1.1.1.2
    have hdom : ((0, μ, τ, z), γSol (0, μ, τ, z)) ∈ Ω_F := hW_dom_sub hpV.1.1.2
    have hμU' : μ ∈ U' := hpV.2.1
    have hvol : ∀ t : unitInterval, γSol (0, μ, τ, z) t = z + (T₀ * (1 + τ)) •
        ∫ s in (0 : ℝ)..(t : ℝ), A μ (γSol (0, μ, τ, z) (Set.projIcc 0 1 zero_le_one s)) := by
      intro t
      have ht := congrArg (· t) hsol
      simp only [F_V, sub_apply, smul_apply,
        ContinuousMap.unitIntervalIntegral_apply, zero_apply] at ht
      have hconst : constCLM z t = z := rfl
      rw [hconst, sub_sub, sub_eq_zero] at ht
      rw [ht]
      congr 2
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hNH_apply ((0, μ), γSol (0, μ, τ, z)) hdom _, hH_zero μ hμU']
    have hexp := eq_exp_of_volterra_eq hvol 1
    simp [G, eval1, hexp]
  · intro ε μ τ z hpV hGz
    set p : ℝ × ℝ × ℝ × E := (ε, μ, τ, z)
    set T : ℝ := T₀ * (1 + τ)
    have hT_pos : 0 < T := hpV.2.2
    have hμU : μ ∈ U := hpV.2.1.1
    refine ⟨hμU, hT_pos, ?_⟩
    have hsol : F_V (p, γSol p) = 0 := hW_sol_sub hpV.1.1.1.2
    have hdom : (p, γSol p) ∈ Ω_F := hW_dom_sub hpV.1.1.2
    have hγ1 : γSol p 1 = z := sub_eq_zero.mp hGz
    let h_int : ℝ → E := fun r ↦ H (ε, μ, γSol p (Set.projIcc 0 1 zero_le_one (r / T)))
    have hh_cont : Continuous h_int :=
      hH_cd.continuousOn.comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk
          ((γSol p).continuous.comp (continuous_projIcc.comp
            (continuous_id.div_const T)))))
        fun r ↦ hdom (Set.projIcc 0 1 zero_le_one (r / T))
    let x_seg : ℝ → E := fun t ↦ xStar μ + ε • z + ∫ r in (0 : ℝ)..t, ε • h_int r
    have hx_hd (t : ℝ) : HasDerivAt x_seg (ε • h_int t) t := by
      have hint := intervalIntegral.integral_hasDerivAt_right
        ((hh_cont.const_smul ε).intervalIntegrable 0 t)
        ((hh_cont.const_smul ε).stronglyMeasurableAtFilter volume (𝓝 t))
        (hh_cont.const_smul ε).continuousAt
      simpa [x_seg] using hint.const_add (xStar μ + ε • z)
    have hscale_int (s : ℝ) : (∫ r in (0 : ℝ)..(s * T), h_int r) =
        T • ∫ u in (0 : ℝ)..s, H (ε, μ, γSol p (Set.projIcc 0 1 zero_le_one u)) := by
      let I₁ : ℝ → E := fun u ↦ ∫ r in (0 : ℝ)..(u * T), h_int r
      let I₂ : ℝ → E := fun u ↦
        T • ∫ v in (0 : ℝ)..u, H (ε, μ, γSol p (Set.projIcc 0 1 zero_le_one v))
      have hd₁ (u : ℝ) :
          HasDerivAt I₁ (T • H (ε, μ, γSol p (Set.projIcc 0 1 zero_le_one u))) u := by
        have hi := intervalIntegral.integral_hasDerivAt_right
          (hh_cont.intervalIntegrable 0 (u * T))
          (hh_cont.stronglyMeasurableAtFilter volume (𝓝 (u * T))) hh_cont.continuousAt
        have hmul : HasDerivAt (fun w : ℝ ↦ w * T) T u := by
          simpa using (hasDerivAt_id u).mul_const T
        have hc := hi.scomp u hmul
        simpa [I₁, h_int, Function.comp_def, mul_div_cancel_right₀ u hT_pos.ne'] using hc
      have hh2_cont : Continuous fun v : ℝ ↦ H (ε, μ, γSol p (Set.projIcc 0 1 zero_le_one v)) :=
        hH_cd.continuousOn.comp_continuous
          (continuous_const.prodMk (continuous_const.prodMk
            ((γSol p).continuous.comp continuous_projIcc)))
          fun v ↦ hdom (Set.projIcc 0 1 zero_le_one v)
      have hd₂ (u : ℝ) : HasDerivAt I₂ (T • H (ε, μ, γSol p (Set.projIcc 0 1 zero_le_one u))) u :=
        (intervalIntegral.integral_hasDerivAt_right (hh2_cont.intervalIntegrable 0 u)
          (hh2_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hh2_cont.continuousAt).const_smul T
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
        (f := I₁ - I₂) (f' := fun _ ↦ (0 : E))
        (fun u _ ↦ ((hd₁ u).sub (hd₂ u)).congr_deriv (sub_self _)) intervalIntegrable_const
      simp only [Pi.sub_apply, intervalIntegral.integral_zero, I₁, I₂, zero_mul,
        intervalIntegral.integral_same, smul_zero, sub_self, sub_zero] at hftc
      exact sub_eq_zero.mp hftc.symm
    have hx_val : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
        x_seg t = xStar μ + ε • γSol p ⟨t / T, ⟨div_nonneg ht.1 hT_pos.le,
          (div_le_one hT_pos).mpr ht.2⟩⟩ := fun t ht ↦ by
      set s : unitInterval := ⟨t / T, ⟨div_nonneg ht.1 hT_pos.le, (div_le_one hT_pos).mpr ht.2⟩⟩
      have hsT : (s : ℝ) * T = t := div_mul_cancel₀ t hT_pos.ne'
      have hFV_s := congrArg (· s) hsol
      simp only [F_V, p, sub_apply, smul_apply,
        ContinuousMap.unitIntervalIntegral_apply, zero_apply] at hFV_s
      have hconst : constCLM z s = z := rfl
      rw [hconst, sub_sub, sub_eq_zero] at hFV_s
      have hNH_int : (∫ u in (0 : ℝ)..(s : ℝ),
          N_H ((ε, μ), γSol p) (Set.projIcc 0 1 zero_le_one u)) =
          ∫ u in (0 : ℝ)..(s : ℝ), H (ε, μ, γSol p (Set.projIcc 0 1 zero_le_one u)) :=
        intervalIntegral.integral_congr fun u _ ↦ hNH_apply ((ε, μ), γSol p) hdom _
      simp only [x_seg, ← hsT, intervalIntegral.integral_smul, hscale_int (s : ℝ)]
      rw [← hNH_int]
      have hγs : T • ∫ u in (0 : ℝ)..(s : ℝ),
          N_H ((ε, μ), γSol p) (Set.projIcc 0 1 zero_le_one u) = γSol p s - z := by
        change (T₀ * (1 + τ)) • _ = _
        rw [hFV_s]; abel
      rw [hγs, smul_sub]
      abel
    have hx_mem : ∀ t ∈ Icc (0 : ℝ) (0 + T), x_seg t ∈ Ω := fun t ht ↦ by
      rw [zero_add] at ht
      rw [hx_val t ht]
      exact (hdom ⟨t / T, ⟨div_nonneg ht.1 hT_pos.le, (div_le_one hT_pos).mpr ht.2⟩⟩ 1).2 |>
        fun h ↦ by simpa [φ_seg, embedParam, p] using h
    have hx_ode : IsNonautODESolOn (fun _ ↦ f μ) x_seg (Icc 0 (0 + T)) := fun t ht ↦ by
      rw [zero_add] at ht
      set s : unitInterval := ⟨t / T, ⟨div_nonneg ht.1 hT_pos.le, (div_le_one hT_pos).mpr ht.2⟩⟩
      have hproj : Set.projIcc 0 1 zero_le_one (t / T) = s := by
        ext; rw [Set.coe_projIcc, min_eq_right s.property.2, max_eq_right s.property.1]
      have hrhs : ε • h_int t = f μ (x_seg t) := by
        simp only [h_int, hproj]
        rw [hH_smul (ε, μ, γSol p s) (hdom s), hx_val t ht]
      exact ((hx_hd t).congr_deriv hrhs).hasDerivWithinAt
    have hx0_eq : x_seg 0 = xStar μ + ε • z := by simp [x_seg]
    have hxT_eq : x_seg (0 + T) = x_seg 0 := by
      rw [zero_add, hx_val T ⟨hT_pos.le, le_rfl⟩, hx0_eq]
      have h1 : (⟨T / T, ⟨div_nonneg hT_pos.le hT_pos.le, (div_le_one hT_pos).mpr le_rfl⟩⟩ :
          unitInterval) = 1 := by ext; exact div_self hT_pos.ne'
      rw [h1, hγ1]
    obtain ⟨orb, horb_per, horb_eqOn, horb_mem⟩ :=
      exists_isNonautPeriodicODESol_of_eq_endpoint hT_pos (fun _ _ ↦ rfl) hx_mem hx_ode hxT_eq
    have horb0 : orb 0 = xStar μ + ε • z :=
      (horb_eqOn ⟨le_rfl, by linarith⟩).trans hx0_eq
    refine ⟨orb, horb_per.1, horb0, fun t ↦ ⟨horb_mem t, horb_per.2 t⟩, fun hε ↦ ?_⟩
    have hWhne := hW_hne_sub hpV.1.2
    have hf_ne : f μ (orb 0) ≠ 0 := by
      rw [horb0]
      change g (μ, ε • z) ≠ 0
      rw [← hH_smul (ε, μ, z) hWhne.1]
      exact smul_ne_zero hε hWhne.2
    have horb_ne_eq : orb 0 ≠ xStar μ := fun h ↦ hf_ne (h ▸ hf_eq μ hμU)
    refine ⟨horb_ne_eq, hf_ne, ?_⟩
    by_contra hconst
    push Not at hconst
    have hd0 : HasDerivAt orb 0 0 :=
      (hasDerivAt_const 0 (orb 0)).congr_of_eventuallyEq (Eventually.of_forall hconst)
    exact hf_ne ((horb_per.2 0).unique hd0)

/-- **Periodic-orbit branch from a two-space spectral splitting and transverse eigenpair curve.**
Given a `C^(k+1)` (`1 ≤ k`) family `f : ℝ → F → F` on a finite-dimensional real normed space `F`
with equilibrium curve `xStar`, a splitting `F = span ℝ {u₀, v₀} ⊕ W` at `A₀ = A μ₀` where
`A₀ u₀ = -ω₀ • v₀` (`0 < ω₀`), `exp (T₀ • A₀)` (`T₀ = 2π / ω₀`) fixes `u₀` and maps into `W` via
`exp (T₀ • A₀) - 1` with automorphism restriction `eW : W ≃L[ℝ] W`, and a differentiable eigenpair
curve `(lam, ψ)` through `(I * ω₀, ⟨u₀, v₀⟩)` with `deriv (Re ∘ lam) μ₀ ≠ 0`, there exists a `C^k`
branch of non-constant periodic orbits bifurcating from `(μ₀, xStar μ₀)`. -/
theorem exists_periodicOrbit_branch_of_splitting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set ℝ} {Ω : Set F} {f : ℝ → F → F} {xStar : ℝ → F} {A : ℝ → F →L[ℝ] F}
    {μ₀ ω₀ : ℝ} {k : ℕ∞} {ψ₀ : TauCeti.Complexification F} {W : Submodule ℝ F}
    {eW : W ≃L[ℝ] W} {lam : ℝ → ℂ} {ψ : ℝ → TauCeti.Complexification F}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hμ₀ : μ₀ ∈ U) (hx₀ : xStar μ₀ ∈ Ω)
    (hk : 1 ≤ k) (hω₀ : 0 < ω₀)
    (hf : ContDiffOn ℝ (k + 1) (Function.uncurry f) (U ×ˢ Ω))
    (hxStar : ContDiffOn ℝ (k + 1) xStar U)
    (hf_eq : ∀ μ ∈ U, f μ (xStar μ) = 0)
    (hA : ∀ μ ∈ U, HasFDerivAt (f μ) (A μ) (xStar μ))
    (hAu₀ : A μ₀ ψ₀.re = -ω₀ • ψ₀.im)
    (hli : LinearIndependent ℝ ![ψ₀.re, ψ₀.im])
    (hcompl : IsCompl (Submodule.span ℝ {ψ₀.re, ψ₀.im}) W)
    (hexp_u₀ : NormedSpace.exp ((2 * Real.pi / ω₀) • A μ₀) ψ₀.re = ψ₀.re)
    (hexp_mem_W : ∀ x : F, (NormedSpace.exp ((2 * Real.pi / ω₀) • A μ₀) - 1) x ∈ W)
    (heW : ∀ w : W, (eW w : F) = (NormedSpace.exp ((2 * Real.pi / ω₀) • A μ₀) - 1) (w : F))
    (hlam_d : DifferentiableAt ℝ lam μ₀) (hψ_d : DifferentiableAt ℝ ψ μ₀)
    (hlam0 : lam μ₀ = Complex.I * ω₀) (hψ0 : ψ μ₀ = ψ₀)
    (heig_ev : ∀ᶠ μ in 𝓝 μ₀, (A μ).complexify (ψ μ) = lam μ • ψ μ)
    (htrans : deriv (fun μ ↦ (lam μ).re) μ₀ ≠ 0) :
    ∃ (ε₀ : ℝ) (μBranch TBranch : ℝ → ℝ) (wBranch : ℝ → F) (orb : ℝ → ℝ → F),
      0 < ε₀ ∧
      ContDiffOn ℝ k μBranch (Ioo (-ε₀) ε₀) ∧
      ContDiffOn ℝ k TBranch (Ioo (-ε₀) ε₀) ∧
      ContDiffOn ℝ k wBranch (Ioo (-ε₀) ε₀) ∧
      μBranch 0 = μ₀ ∧ TBranch 0 = 2 * Real.pi / ω₀ ∧ wBranch 0 = 0 ∧
      ∀ ε ∈ Ioo (-ε₀) ε₀,
        μBranch ε ∈ U ∧ 0 < TBranch ε ∧
        Function.Periodic (orb ε) (TBranch ε) ∧
        orb ε 0 = xStar (μBranch ε) + ε • (ψ₀.re + wBranch ε) ∧
        (∀ t : ℝ, orb ε t ∈ Ω ∧ HasDerivAt (orb ε) (f (μBranch ε) (orb ε t)) t) ∧
        (ε ≠ 0 → orb ε 0 ≠ xStar (μBranch ε) ∧ f (μBranch ε) (orb ε 0) ≠ 0 ∧
          ∃ t : ℝ, orb ε t ≠ orb ε 0) := by
  have := FiniteDimensional.completeSpace ℝ F
  have := FiniteDimensional.completeSpace ℝ W
  have hk_ne : (k : ℕ∞ω) ≠ 0 := by
    intro h; have hk0 : k = 0 := by exact_mod_cast h
    rw [hk0] at hk; exact absurd hk (by decide)
  set u₀ := ψ₀.re; set v₀ := ψ₀.im; set T₀ := 2 * Real.pi / ω₀
  have hT₀ : 0 < T₀ := div_pos (by positivity) hω₀
  have hv₀_ne : v₀ ≠ 0 := hli.ne_zero 1
  have hAu₀_ne : A μ₀ u₀ ≠ 0 := by
    rw [hAu₀, neg_smul, neg_ne_zero]; exact smul_ne_zero hω₀.ne' hv₀_ne
  obtain ⟨hU'_open, hA_cd⟩ := contDiffOn_fderiv_equilibria hU hΩ hf hxStar hA
  have hA_diff : DifferentiableAt ℝ A μ₀ :=
    ((by exact_mod_cast hA_cd : ContDiffOn ℝ (k : ℕ∞ω) A _).contDiffAt
      (hU'_open.mem_nhds ⟨hμ₀, hx₀⟩)).differentiableAt hk_ne
  obtain ⟨V, G, hV_open, hp₀_V, hG_cd, hG0, hG_zero, hG_orb⟩ :=
    exists_rescaled_poincare_displacement hU hΩ hμ₀ hx₀ hk hf hxStar hf_eq hA hT₀ hexp_u₀ hAu₀_ne
  set Ω_Ψ : Set (ℝ × (ℝ × ℝ × W)) :=
    {q | (q.1, q.2.1, q.2.2.1, u₀ + (q.2.2.2 : F)) ∈ V}
  have hΩ_Ψ_open : IsOpen Ω_Ψ := hV_open.preimage
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        (continuous_const.add (W.subtypeL.continuous.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))))))
  let q₀ : ℝ × ℝ × W := (μ₀, 0, 0)
  have hq₀_mem : ((0 : ℝ), q₀) ∈ Ω_Ψ := by simpa [Ω_Ψ, q₀] using hp₀_V
  let Ψ : ℝ × (ℝ × ℝ × W) → F := fun q ↦ G (q.1, q.2.1, q.2.2.1, u₀ + (q.2.2.2 : F))
  have hΨ_cd : ContDiffOn ℝ (k : ℕ∞ω) Ψ Ω_Ψ := by
    have hG' : ContDiffOn ℝ (k : ℕ∞ω) G V := by exact_mod_cast hG_cd
    have hemb : ContDiff ℝ (k : ℕ∞ω)
        (fun q : ℝ × (ℝ × ℝ × W) ↦ (q.1, q.2.1, q.2.2.1, u₀ + W.subtypeL q.2.2.2)) := by
      fun_prop
    exact hG'.comp hemb.contDiffOn fun _ hq ↦ hq
  have hΨ0 : Ψ (0, q₀) = 0 := by simpa [Ψ, q₀] using hG0
  -- Partial derivatives of `Φ q := Ψ (0, q)` at `q₀ = (μ₀, 0, 0)`
  let E_op : ℝ → F →L[ℝ] F := fun μ ↦ NormedSpace.exp (T₀ • A μ)
  have hE_diff : DifferentiableAt ℝ E_op μ₀ :=
    ((NormedSpace.contDiff_exp ℝ (k := 1)).differentiable one_ne_zero).differentiableAt.comp μ₀
      (hA_diff.const_smul T₀)
  let reC : TauCeti.Complexification F →L[ℝ] F :=
    LinearMap.mkContinuous
      { toFun := TauCeti.Complexification.re, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ by simp }
      1 fun z ↦ by simpa using TauCeti.Complexification.norm_re_le z
  let imC : TauCeti.Complexification F →L[ℝ] F :=
    LinearMap.mkContinuous
      { toFun := TauCeti.Complexification.im, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ by simp }
      1 fun z ↦ by simpa using TauCeti.Complexification.norm_im_le z
  have hu_hd : HasDerivAt (fun μ ↦ (ψ μ).re) (deriv (fun μ ↦ (ψ μ).re) μ₀) μ₀ :=
    (reC.differentiableAt.comp μ₀ hψ_d).hasDerivAt
  have hv_hd : HasDerivAt (fun μ ↦ (ψ μ).im) (deriv (fun μ ↦ (ψ μ).im) μ₀) μ₀ :=
    (imC.differentiableAt.comp μ₀ hψ_d).hasDerivAt
  have hcexp_hd : HasDerivAt (fun μ ↦ Complex.exp (lam μ * T₀))
      (deriv lam μ₀ * T₀) μ₀ := by
    have hmul : HasDerivAt (fun μ ↦ lam μ * (T₀ : ℂ)) (deriv lam μ₀ * T₀) μ₀ :=
      hlam_d.hasDerivAt.mul_const (T₀ : ℂ)
    have hexp0 : Complex.exp (lam μ₀ * T₀) = 1 := by
      have hm : Complex.I * (ω₀ : ℂ) * (T₀ : ℂ) = 2 * Real.pi * Complex.I := by
        simp only [T₀, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
        field_simp [Complex.ofReal_ne_zero.mpr hω₀.ne']
      rw [hlam0, hm, Complex.exp_two_pi_mul_I]
    simpa [hexp0] using hmul.cexp
  have hlam_re_eq : deriv (fun μ ↦ (lam μ).re) μ₀ = (deriv lam μ₀).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt μ₀ hlam_d.hasDerivAt).deriv
  have hlam_im_eq : deriv (fun μ ↦ (lam μ).im) μ₀ = (deriv lam μ₀).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt μ₀ hlam_d.hasDerivAt).deriv
  have hμ_slice : HasDerivAt (fun μ ↦ Ψ (0, (μ, 0, 0)))
      ((T₀ * deriv (fun μ ↦ (lam μ).re) μ₀) • u₀ -
        (T₀ * deriv (fun μ ↦ (lam μ).im) μ₀) • v₀ -
        (NormedSpace.exp (T₀ • A μ₀) - 1) (deriv (fun μ ↦ (ψ μ).re) μ₀)) μ₀ := by
    have hlhs : HasDerivAt (fun μ ↦ E_op μ (ψ μ).re)
        ((deriv E_op μ₀) u₀ + E_op μ₀ (deriv (fun μ ↦ (ψ μ).re) μ₀)) μ₀ := by
      simpa [hψ0, u₀] using hE_diff.hasDerivAt.clm_apply hu_hd
    have hre_c := Complex.reCLM.hasFDerivAt.comp_hasDerivAt μ₀ hcexp_hd
    have him_c := Complex.imCLM.hasFDerivAt.comp_hasDerivAt μ₀ hcexp_hd
    have hexp0 : Complex.exp (lam μ₀ * T₀) = 1 := by
      have hm : Complex.I * (ω₀ : ℂ) * (T₀ : ℂ) = 2 * Real.pi * Complex.I := by
        simp only [T₀, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
        field_simp [Complex.ofReal_ne_zero.mpr hω₀.ne']
      rw [hlam0, hm, Complex.exp_two_pi_mul_I]
    have hrhs : HasDerivAt
        (fun μ ↦ (Complex.exp (lam μ * T₀)).re • (ψ μ).re -
          (Complex.exp (lam μ * T₀)).im • (ψ μ).im)
        ((T₀ * deriv (fun μ ↦ (lam μ).re) μ₀) • u₀ + deriv (fun μ ↦ (ψ μ).re) μ₀ -
          (T₀ * deriv (fun μ ↦ (lam μ).im) μ₀) • v₀) μ₀ := by
      refine ((hre_c.smul hu_hd).sub (him_c.smul hv_hd)).congr_deriv ?_
      simp [hexp0, hψ0, u₀, v₀, hlam_re_eq, hlam_im_eq, mul_comm T₀]
      abel
    have heq_ev : (fun μ ↦ E_op μ (ψ μ).re) =ᶠ[𝓝 μ₀]
        fun μ ↦ (Complex.exp (lam μ * T₀)).re • (ψ μ).re -
          (Complex.exp (lam μ * T₀)).im • (ψ μ).im := by
      filter_upwards [heig_ev] with μ hμ
      simpa [E_op] using congrArg TauCeti.Complexification.re
        (complexify_exp_smul_apply_of_eq_smul (A μ) hμ hT₀.le)
    have huniq := hlhs.unique (hrhs.congr_of_eventuallyEq heq_ev)
    have hE_u0 : HasDerivAt (fun μ ↦ E_op μ u₀ - u₀) ((deriv E_op μ₀) u₀) μ₀ := by
      simpa using (hE_diff.hasDerivAt.clm_apply (hasDerivAt_const μ₀ u₀)).sub_const u₀
    have hΨ_ev : (fun μ ↦ E_op μ u₀ - u₀) =ᶠ[𝓝 μ₀] fun μ ↦ Ψ (0, (μ, 0, 0)) := by
      have hopen : IsOpen {μ : ℝ | ((0 : ℝ), (μ, (0 : ℝ), (0 : W))) ∈ Ω_Ψ} :=
        hΩ_Ψ_open.preimage (by fun_prop)
      filter_upwards [hopen.mem_nhds hq₀_mem] with μ hμ
      simpa [Ψ, E_op] using (hG_zero μ 0 u₀ (by simpa [Ω_Ψ] using hμ)).symm
    refine (hE_u0.congr_of_eventuallyEq hΨ_ev.symm).congr_deriv ?_
    have hsub : (deriv E_op μ₀) u₀ =
        (T₀ * deriv (fun μ ↦ (lam μ).re) μ₀) • u₀ -
          (T₀ * deriv (fun μ ↦ (lam μ).im) μ₀) • v₀ -
          (E_op μ₀ - 1) (deriv (fun μ ↦ (ψ μ).re) μ₀) := by
      simp only [sub_apply, one_apply_eq_self]
      exact eq_sub_of_add_eq huniq |> fun h ↦ by rw [h]; abel
    exact hsub
  have hτ_slice : HasDerivAt (fun τ ↦ Ψ (0, (μ₀, τ, 0))) (-(2 * Real.pi) • v₀) 0 := by
    have hexp_τ : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((T₀ * (1 + τ)) • A μ₀) u₀ - u₀)
        (-(2 * Real.pi) • v₀) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (T₀ • A μ₀)) u₀)
          (NormedSpace.exp ((1 : ℝ) • (T₀ • A μ₀)) ((T₀ • A μ₀) u₀)) (1 + (0 : ℝ)) := by
        simpa [mul_apply_eq_comp] using
          (hasDerivAt_exp_smul_const (T₀ • A μ₀) 1).clm_apply (hasDerivAt_const 1 u₀)
      have h2 : HasDerivAt (fun τ : ℝ ↦ 1 + τ) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
      have hc := ((h1.scomp (0 : ℝ) h2).sub_const u₀).congr_deriv (by
        have hcomm : NormedSpace.exp (T₀ • A μ₀) ((T₀ • A μ₀) u₀) =
            (T₀ • A μ₀) (NormedSpace.exp (T₀ • A μ₀) u₀) := by
          have hd1 := (hasDerivAt_exp_smul_const (T₀ • A μ₀) 1).clm_apply (hasDerivAt_const 1 u₀)
          have hd2 := (hasDerivAt_exp_smul_const' (T₀ • A μ₀) 1).clm_apply (hasDerivAt_const 1 u₀)
          simpa [mul_apply_eq_comp] using hd1.unique hd2
        have hTω : T₀ * ω₀ = 2 * Real.pi := div_mul_cancel₀ (2 * Real.pi) hω₀.ne'
        rw [one_smul, one_smul, hcomm, smul_apply, hexp_u₀, hAu₀, smul_smul, mul_neg, hTω])
      simpa [Function.comp_def, smul_smul, mul_comm] using hc
    have hΨ_ev : (fun τ ↦ NormedSpace.exp ((T₀ * (1 + τ)) • A μ₀) u₀ - u₀) =ᶠ[𝓝 (0 : ℝ)]
        fun τ ↦ Ψ (0, (μ₀, τ, 0)) := by
      have hopen : IsOpen {τ : ℝ | ((0 : ℝ), (μ₀, τ, (0 : W))) ∈ Ω_Ψ} :=
        hΩ_Ψ_open.preimage (by fun_prop)
      filter_upwards [hopen.mem_nhds hq₀_mem] with τ hτ
      simpa [Ψ] using (hG_zero μ₀ τ u₀ (by simpa [Ω_Ψ] using hτ)).symm
    exact hexp_τ.congr_of_eventuallyEq hΨ_ev.symm
  have hw_slice : HasFDerivAt (fun w : W ↦ Ψ (0, (μ₀, 0, w)))
      (W.subtypeL.comp eW.toContinuousLinearMap) 0 := by
    have hlin : HasFDerivAt (fun w : W ↦ W.subtypeL (eW w))
        (W.subtypeL.comp eW.toContinuousLinearMap) 0 :=
      (W.subtypeL.comp eW.toContinuousLinearMap).hasFDerivAt
    have hΨ_ev : (fun w : W ↦ W.subtypeL (eW w)) =ᶠ[𝓝 (0 : W)]
        fun w ↦ Ψ (0, (μ₀, 0, w)) := by
      have hopen : IsOpen {w : W | ((0 : ℝ), (μ₀, (0 : ℝ), w)) ∈ Ω_Ψ} :=
        hΩ_Ψ_open.preimage (by fun_prop)
      filter_upwards [hopen.mem_nhds hq₀_mem] with w hw
      have hG_w := hG_zero μ₀ 0 (u₀ + (w : F)) (by simpa [Ω_Ψ] using hw)
      simp only [Ψ, hG_w, add_zero, mul_one, map_add, hexp_u₀, W.coe_subtypeL,
        Submodule.coe_subtype]
      rw [heW w]; simp [T₀, sub_apply]
    exact hlin.congr_of_eventuallyEq hΨ_ev.symm
  set L_Ψ : (ℝ × ℝ × W) →L[ℝ] F := fderiv ℝ Ψ (0, q₀) ∘L ContinuousLinearMap.inr ℝ _ _
  have hΨ_diff : DifferentiableAt ℝ Ψ (0, q₀) :=
    (hΨ_cd.contDiffAt (hΩ_Ψ_open.mem_nhds hq₀_mem)).differentiableAt hk_ne
  set α_re : ℝ := T₀ * deriv (fun μ ↦ (lam μ).re) μ₀
  set α_im : ℝ := -(T₀ * deriv (fun μ ↦ (lam μ).im) μ₀)
  let w_rem : W := ⟨-((NormedSpace.exp (T₀ • A μ₀) - 1) (deriv (fun μ ↦ (ψ μ).re) μ₀)),
    W.neg_mem (hexp_mem_W _)⟩
  have hL_apply : ∀ d : ℝ × ℝ × W, L_Ψ d =
      (d.1 * α_re) • u₀ + (d.1 * α_im - d.2.1 * (2 * Real.pi)) • v₀ +
        ((d.1 • w_rem + eW d.2.2 : W) : F) := by
    intro ⟨dμ, dτ, dw⟩
    have hd_μ : L_Ψ (1, 0, 0) = α_re • u₀ + α_im • v₀ + (w_rem : F) := by
      have hc : HasDerivAt (fun μ ↦ Ψ (0, (μ, 0, 0))) (L_Ψ (1, 0, 0)) μ₀ := by
        have hp : HasDerivAt (fun μ : ℝ ↦ ((0 : ℝ), (μ, (0 : ℝ), (0 : W)))) (0, (1, 0, 0)) μ₀ :=
          (hasDerivAt_const μ₀ 0).prodMk
            ((hasDerivAt_id μ₀).prodMk ((hasDerivAt_const μ₀ 0).prodMk (hasDerivAt_const μ₀ 0)))
        simpa [L_Ψ, q₀, Function.comp_def] using hΨ_diff.hasFDerivAt.comp_hasDerivAt μ₀ hp
      rw [hc.unique hμ_slice]
      simp [α_re, α_im, w_rem, neg_smul, sub_eq_add_neg, add_assoc]
    have hd_τ : L_Ψ (0, 1, 0) = -(2 * Real.pi) • v₀ := by
      have hc : HasDerivAt (fun τ ↦ Ψ (0, (μ₀, τ, 0))) (L_Ψ (0, 1, 0)) 0 := by
        have hp : HasDerivAt (fun τ : ℝ ↦ ((0 : ℝ), (μ₀, τ, (0 : W)))) (0, (0, 1, 0)) 0 :=
          (hasDerivAt_const 0 0).prodMk
            ((hasDerivAt_const 0 μ₀).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)))
        simpa [L_Ψ, q₀, Function.comp_def] using hΨ_diff.hasFDerivAt.comp_hasDerivAt 0 hp
      exact hc.unique hτ_slice
    have hd_w : L_Ψ (0, 0, dw) = (eW dw : F) := by
      let embW : W →L[ℝ] ℝ × (ℝ × ℝ × W) :=
        (ContinuousLinearMap.inr ℝ ℝ _).comp
          ((ContinuousLinearMap.inr ℝ ℝ (ℝ × W)).comp (ContinuousLinearMap.inr ℝ ℝ W))
      have hbase : embW 0 + (0, q₀) = (0, q₀) := by ext <;> simp [embW, q₀]
      have hΨ0' : HasFDerivAt Ψ (fderiv ℝ Ψ (0, q₀)) (embW 0 + (0, q₀)) :=
        hbase.symm ▸ hΨ_diff.hasFDerivAt
      have hc : HasFDerivAt (fun w : W ↦ Ψ (0, (μ₀, 0, w)))
          (L_Ψ.comp ((ContinuousLinearMap.inr ℝ ℝ (ℝ × W)).comp
            (ContinuousLinearMap.inr ℝ ℝ W))) 0 := by
        simpa [L_Ψ, q₀, embW, Function.comp_def, ContinuousLinearMap.comp_assoc] using
          hΨ0'.comp (0 : W) (embW.hasFDerivAt.add_const (0, q₀))
      simpa using DFunLike.congr_fun (hc.unique hw_slice) dw
    have hsplit : ((dμ, dτ, dw) : ℝ × ℝ × W) =
        dμ • (1, 0, 0) + dτ • (0, 1, 0) + (0, 0, dw) := by ext <;> simp
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, map_smul, map_smul, hd_μ, hd_τ, hd_w, Submodule.coe_add,
      SetLike.val_smul]
    module
  have hα_re_ne : α_re ≠ 0 := mul_ne_zero hT₀.ne' htrans
  have hL_bij : Function.Bijective L_Ψ := by
    constructor
    · intro d₁ d₂ heq
      have h0 : L_Ψ (d₁ - d₂) = 0 := by rw [map_sub, heq, sub_self]
      set d := d₁ - d₂
      rw [hL_apply] at h0
      have hp_mem : (d.1 * α_re) • u₀ + (d.1 * α_im - d.2.1 * (2 * Real.pi)) • v₀ ∈
          Submodule.span ℝ {u₀, v₀} :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hw_mem : -((d.1 • w_rem + eW d.2.2 : W) : F) ∈ W :=
        W.neg_mem (d.1 • w_rem + eW d.2.2).property
      have heq_neg : (d.1 * α_re) • u₀ + (d.1 * α_im - d.2.1 * (2 * Real.pi)) • v₀ =
          -((d.1 • w_rem + eW d.2.2 : W) : F) := eq_neg_of_add_eq_zero_left h0
      have hp0 : (d.1 * α_re) • u₀ + (d.1 * α_im - d.2.1 * (2 * Real.pi)) • v₀ = 0 :=
        (Submodule.mem_bot ℝ).mp (hcompl.disjoint.le_bot ⟨hp_mem, heq_neg.symm ▸ hw_mem⟩)
      have hlin0 := Fintype.linearIndependent_iff.mp hli
        ![d.1 * α_re, d.1 * α_im - d.2.1 * (2 * Real.pi)]
        (by simpa [Fin.sum_univ_two] using hp0)
      have hd1 : d.1 = 0 := (mul_eq_zero.mp (hlin0 0)).resolve_right hα_re_ne
      have hd2 : d.2.1 = 0 := by
        have h := hlin0 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hd1, zero_mul, zero_sub,
          neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_right (by positivity)
      have hdw : d.2.2 = 0 := by
        rw [hp0, zero_add, hd1, zero_smul, zero_add] at h0
        exact eW.injective (Subtype.ext (by simpa using h0))
      exact sub_eq_zero.mp (Prod.ext hd1 (Prod.ext hd2 hdw))
    · intro y
      obtain ⟨p, hp, w, hw, rfl⟩ := Submodule.mem_sup.mp
        (hcompl.codisjoint.eq_top ▸ Submodule.mem_top : y ∈ Submodule.span ℝ {u₀, v₀} ⊔ W)
      rw [Submodule.mem_span_pair] at hp
      obtain ⟨a, b, rfl⟩ := hp
      let dμ := a / α_re
      let dτ := (dμ * α_im - b) / (2 * Real.pi)
      let dw := eW.symm (⟨w, hw⟩ - dμ • w_rem)
      refine ⟨(dμ, dτ, dw), ?_⟩
      rw [hL_apply]
      have h1 : dμ * α_re = a := div_mul_cancel₀ a hα_re_ne
      have h2 : dμ * α_im - dτ * (2 * Real.pi) = b := by
        dsimp only [dτ]; rw [div_mul_cancel₀ _ (by positivity)]; ring
      have h3 : dμ • w_rem + eW dw = ⟨w, hw⟩ := by simp [dw]
      rw [h1, h2, h3]
  let eL : (ℝ × ℝ × W) ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective L_Ψ
    (LinearMap.ker_eq_bot.mpr hL_bij.1) (LinearMap.range_eq_top.mpr hL_bij.2)
  have hi_Ψ : L_Ψ.IsInvertible := ⟨eL, ContinuousLinearEquiv.coe_ofBijective L_Ψ _ _⟩
  obtain ⟨U_ε, hU_ε_open, h0_Uε, hbr_cd⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hΨ_cd hΩ_Ψ_open hq₀_mem hk_ne hi_Ψ
  set br := (hΨ_cd.contDiffAt (hΩ_Ψ_open.mem_nhds hq₀_mem)).implicitFunction hk_ne hi_Ψ
  have hbr0 : br 0 = q₀ := ContDiffAt.implicitFunction_apply_self _ hk_ne hi_Ψ
  have hbr_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), Ψ (ε, br ε) = 0 := by
    simpa [hΨ0] using ContDiffAt.eventually_apply_implicitFunction _ hk_ne hi_Ψ
  have hbr_contAt : ContinuousAt br 0 :=
    (hbr_cd.contDiffAt (hU_ε_open.mem_nhds h0_Uε)).continuousAt
  have hbr_dom : ∀ᶠ ε in 𝓝 (0 : ℝ), (ε, br ε) ∈ Ω_Ψ :=
    (continuousAt_id.prodMk hbr_contAt).preimage_mem_nhds
      (hΩ_Ψ_open.mem_nhds (hbr0.symm ▸ hq₀_mem))
  have hnhds : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∈ U_ε ∧ (ε, br ε) ∈ Ω_Ψ ∧ Ψ (ε, br ε) = 0 := by
    filter_upwards [hU_ε_open.mem_nhds h0_Uε, hbr_dom, hbr_ev] with ε h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  have hIoo_ball : ∀ ε ∈ Ioo (-ε₀) ε₀, ε ∈ Metric.ball (0 : ℝ) ε₀ := fun ε hε ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hε
  have hbr_Ioo : ContDiffOn ℝ k br (Ioo (-ε₀) ε₀) := by
    have h1 : ContDiffOn ℝ (k : ℕ∞ω) br (Ioo (-ε₀) ε₀) :=
      hbr_cd.mono fun ε hε ↦ (hε₀_sub (hIoo_ball ε hε)).1
    exact_mod_cast h1
  let μBranch : ℝ → ℝ := fun ε ↦ (br ε).1
  let TBranch : ℝ → ℝ := fun ε ↦ T₀ * (1 + (br ε).2.1)
  let wBranch : ℝ → F := fun ε ↦ ((br ε).2.2 : F)
  have hex_orb : ∀ ε : ℝ, ∃ orb : ℝ → F, ε ∈ Ioo (-ε₀) ε₀ →
      Function.Periodic orb (TBranch ε) ∧
      orb 0 = xStar (μBranch ε) + ε • (u₀ + wBranch ε) ∧
      (∀ t : ℝ, orb t ∈ Ω ∧ HasDerivAt orb (f (μBranch ε) (orb t)) t) ∧
      (ε ≠ 0 → orb 0 ≠ xStar (μBranch ε) ∧ f (μBranch ε) (orb 0) ≠ 0 ∧
        ∃ t : ℝ, orb t ≠ orb 0) := fun ε ↦ by
    by_cases hε : ε ∈ Ioo (-ε₀) ε₀
    · obtain ⟨-, hmem, hzero⟩ := hε₀_sub (hIoo_ball ε hε)
      obtain ⟨-, -, orb, hper, horb0, hode, hne⟩ :=
        hG_orb ε (μBranch ε) (br ε).2.1 (u₀ + wBranch ε) hmem hzero
      exact ⟨orb, fun _ ↦ ⟨hper, horb0, hode, hne⟩⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hε⟩
  choose orb horb using hex_orb
  refine ⟨ε₀, μBranch, TBranch, wBranch, orb, hε₀_pos,
    hbr_Ioo.fst,
    (contDiff_const.mul (contDiff_const.add contDiff_id)).comp_contDiffOn hbr_Ioo.snd.fst,
    W.subtypeL.contDiff.comp_contDiffOn hbr_Ioo.snd.snd,
    congrArg Prod.fst hbr0,
    by simp [TBranch, hbr0, q₀, T₀],
    by simp [wBranch, hbr0, q₀],
    fun ε hε ↦ ?_⟩
  obtain ⟨-, hmem, hzero⟩ := hε₀_sub (hIoo_ball ε hε)
  obtain ⟨hμU, hTpos, -⟩ := hG_orb ε (μBranch ε) (br ε).2.1 (u₀ + wBranch ε) hmem hzero
  obtain ⟨hper, horb0, hode, hne⟩ := horb ε hε
  exact ⟨hμU, hTpos, hper, horb0, hode, hne⟩

end HadamardVolterra

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Planar harmonic oscillator vector field `x ↦ ![-x 1, x 0]`. -/
def harmonicOscillatorField (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![-x 1, x 0]

/-- Definitional unfolding of `ODE.harmonicOscillatorField`. -/
theorem harmonicOscillatorField_def (x : Fin 2 → ℝ) :
    harmonicOscillatorField x = ![-x 1, x 0] := by
  rw [harmonicOscillatorField]

@[simp, grind =]
theorem harmonicOscillatorField_zero_coord (x : Fin 2 → ℝ) :
    harmonicOscillatorField x 0 = -x 1 := by
  simp [harmonicOscillatorField]

@[simp, grind =]
theorem harmonicOscillatorField_one_coord (x : Fin 2 → ℝ) :
    harmonicOscillatorField x 1 = x 0 := by
  simp [harmonicOscillatorField]

/-- Positive non-vacuity witness: every nonzero initial state `u₀ : Fin 2 → ℝ` generates a
non-constant `2π`-periodic global trajectory of `ODE.harmonicOscillatorField`. -/
theorem harmonicOscillatorField_periodic_witness {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ≠ 0) :
    ∃ orb : ℝ → Fin 2 → ℝ,
      Function.Periodic orb (2 * Real.pi) ∧ orb 0 = u₀ ∧
      (∀ t : ℝ, HasDerivAt orb (harmonicOscillatorField (orb t)) t) ∧
      ∃ t : ℝ, orb t ≠ orb 0 := by
  let orb : ℝ → Fin 2 → ℝ := fun t ↦
    ![Real.cos t * u₀ 0 - Real.sin t * u₀ 1, Real.sin t * u₀ 0 + Real.cos t * u₀ 1]
  refine ⟨orb, fun t ↦ ?_, ?_, fun t ↦ ?_, Real.pi, ?_⟩
  · ext i; fin_cases i <;> simp [orb, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · ext i; fin_cases i <;> simp [orb]
  · rw [hasDerivAt_pi]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have h := ((Real.hasDerivAt_cos t).mul_const (u₀ 0)).sub
        ((Real.hasDerivAt_sin t).mul_const (u₀ 1))
      exact h.congr_deriv (by simp [orb, harmonicOscillatorField]; ring)
    · have h := ((Real.hasDerivAt_sin t).mul_const (u₀ 0)).add
        ((Real.hasDerivAt_cos t).mul_const (u₀ 1))
      exact h.congr_deriv (by simp [orb, harmonicOscillatorField]; ring)
  · intro heq
    have h0 := congrArg (· 0) heq
    have h1 := congrArg (· 1) heq
    simp only [orb, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi, Real.sin_pi,
      Real.cos_zero, Real.sin_zero] at h0 h1
    exact hu₀ (funext (Fin.forall_fin_two.mpr
      ⟨show u₀ 0 = 0 by linarith, show u₀ 1 = 0 by linarith⟩))

/-- Planar radial contraction vector field `x ↦ -x`. -/
def radialContractionField (x : Fin 2 → ℝ) : Fin 2 → ℝ := -x

/-- Definitional unfolding of `ODE.radialContractionField`. -/
theorem radialContractionField_def (x : Fin 2 → ℝ) :
    radialContractionField x = -x := by
  rw [radialContractionField]

@[simp, grind =]
theorem radialContractionField_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    radialContractionField x i = -x i := by
  simp [radialContractionField]

/-- Sharpness witness: `ODE.radialContractionField` admits no nonzero periodic orbit of any
positive period `T > 0`. -/
theorem radialContractionField_no_periodic_witness :
    ¬ ∃ (T : ℝ) (orb : ℝ → Fin 2 → ℝ),
      0 < T ∧ Function.Periodic orb T ∧
      (∀ t : ℝ, HasDerivAt orb (radialContractionField (orb t)) t) ∧ orb 0 ≠ 0 := by
  rintro ⟨T, orb, hT, hper, hode, hne⟩
  let r : ℝ → ℝ := fun t ↦ (orb t 0) ^ 2 + (orb t 1) ^ 2
  have hr_hd (t : ℝ) : HasDerivAt r (-2 * r t) t := by
    have h0 := (hasDerivAt_pi.mp (hode t)) 0
    have h1 := (hasDerivAt_pi.mp (hode t)) 1
    have hsq := (h0.pow 2).add (h1.pow 2)
    exact hsq.congr_deriv (by simp [r, radialContractionField]; ring)
  have hanti : Antitone r := antitone_of_deriv_nonpos
    (fun t ↦ (hr_hd t).differentiableAt)
    (fun t ↦ by rw [(hr_hd t).deriv]; nlinarith [sq_nonneg (orb t 0), sq_nonneg (orb t 1)])
  have hrT : r T = r 0 := by
    have hp := hper 0; rw [zero_add] at hp; simp [r, hp]
  have hconst_Icc : ∀ t ∈ Icc 0 T, r t = r 0 := fun t ht ↦
    le_antisymm (hanti ht.1) (hrT ▸ hanti ht.2)
  have hd_mid : HasDerivAt r 0 (T / 2) := by
    refine (hasDerivAt_const (T / 2) (r 0)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (half_pos hT) (half_lt_self hT)] with t ht
    exact hconst_Icc t ht
  have hr_mid0 : r (T / 2) = 0 := by linarith [(hr_hd (T / 2)).unique hd_mid]
  have hr0 : r 0 = 0 := (hconst_Icc (T / 2) ⟨(half_pos hT).le, (half_lt_self hT).le⟩).symm.trans
    hr_mid0
  exact hne (funext (Fin.forall_fin_two.mpr
    ⟨show orb 0 0 = 0 by nlinarith [sq_nonneg (orb 0 0), sq_nonneg (orb 0 1), hr0],
      show orb 0 1 = 0 by nlinarith [sq_nonneg (orb 0 0), sq_nonneg (orb 0 1), hr0]⟩))

end Witnesses

end ODE
