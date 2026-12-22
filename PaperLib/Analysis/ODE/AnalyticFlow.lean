/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.Analytic.Complexification.Neighborhood
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Joint Real-Analytic Flows and Semiflows of Autonomous Differential Equations

Joint real-analytic dependence on initial conditions and time for autonomous first-order ordinary
differential equations `x'(t) = v (x t)` on open subsets `U : Set (ι → ℝ)` (`ι : Type`,
`[Fintype ι]`), established unconditionally under standard Lean axioms.

The local theorem `ODE.exists_local_analyticFlow` extends `v` holomorphically to a
conjugation-invariant open neighborhood `W : Set (ι → ℂ)` of `U` via
`AnalyticOnNhd.exists_complexification_pi`, upgrades Volterra integration on
`C(Icc (0 : ℝ) 1, ι → ℂ)` to a continuous `ℂ`-linear operator, and applies the complex Banach-space
implicit function theorem (`ContDiffOn.exists_isOpen_contDiffOn_implicitFunction`) to the
time-rescaled Picard residual `((z, τ), γ) ↦ γ - τ • I(s ↦ V(z + γ s))` around `((a, 0), 0)`.
Finite-dimensional Osgood–Cauchy holomorphy (`DifferentiableOn.analyticOnNhd_of_finiteDimensional`)
certifies complex analyticity in `(z, τ)`, conjugation uniqueness keeps the solution real on real
parameters, and compact-interval autonomous uniqueness
(`ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode`) identifies the unrescaled endpoint map with the
true ODE trajectory. Connectedness of `[0, T]` then propagates local analytic flow tubes along
arbitrary compact trajectories and upgrades global forward semiflows and two-sided flows to joint
real-analyticity.

## Main declarations

- `ODE.exists_local_analyticFlow`: local joint real-analytic flow on `V ×ˢ Ioo (-δ) δ` near `(a, 0)`
  for any `AnalyticOnNhd ℝ v U` on an open set `U : Set (ι → ℝ)`.
- `ODE.exists_analyticFlow_tube_of_trajectory_Icc`: full real-analytic flow tube on
  `V ×ˢ Ioo (-ε) (T + ε)` along any compact trajectory `γ : ℝ → (ι → ℝ)` on `Icc 0 T` in `U`.
- `ODE.exists_analyticFlow_nhds_of_trajectory_Icc`: terminal-time neighborhood real-analytic flow on
  `V ×ˢ Ioo (T - ε) (T + ε)` along a compact trajectory on `Icc 0 T`, with trajectory existence on
  `Icc 0 (T + ε / 2)` and uniqueness against arbitrary trajectories in `U`.
- `ODE.analyticOnNhd_semiflow_of_analyticOnNhd`,
  `ODE.analyticOnNhd_semiflow_apply_of_analyticOnNhd`: joint real-analyticity on `U ×ˢ Ioi 0` and
  fixed-time real-analyticity on `U` for any global forward semiflow of a real-analytic vector field
  on `U`.
- `ODE.analyticOnNhd_flow_of_analyticOnNhd`, `ODE.analyticOnNhd_flow_apply_of_analyticOnNhd`: joint
  real-analyticity on `U ×ˢ univ` and fixed-time real-analyticity on `U` for any global two-sided
  flow of a real-analytic vector field on `U`.
- `ODE.analyticOnNhd_coupledQuadraticFlow_finTwo_witness`,
  `ODE.exists_contDiff_globalFlow_not_analyticAt_finOne_witness`: coupled nonlinear positive witness
  on `Fin 2 → ℝ` and globally Lipschitz `C¹` sharpness counterexample on `Fin 1 → ℝ` failing
  `AnalyticAt ℝ` at `(0, -1 / 2)`.

## References

* Murad Banaji, Balázs Boros, Josef Hofbauer, *The smallest bimolecular mass-action system with
  a vertical Andronov-Hopf bifurcation*, arXiv:2210.06119 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff NNReal

namespace ODE

/-! ### 1. Complexified Volterra Operator and Local Joint Real-Analytic Flow -/

section BasicMaps

variable {ι : Type}

/-- Continuous `ℝ`-linear coordinatewise embedding `(ι → ℝ) →L[ℝ] (ι → ℂ)`. -/
private noncomputable def ofRealPiCLM : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM

@[simp]
private lemma ofRealPiCLM_apply (x : ι → ℝ) (i : ι) : ofRealPiCLM x i = (x i : ℂ) := rfl

private lemma ofRealPiCLM_eq (x : ι → ℝ) : ofRealPiCLM x = fun i ↦ (x i : ℂ) := rfl

/-- Continuous `ℝ`-linear embedding `((ι → ℝ) × ℝ) →L[ℝ] ((ι → ℂ) × ℂ)`. -/
private noncomputable def embedParamCLM : ((ι → ℝ) × ℝ) →L[ℝ] ((ι → ℂ) × ℂ) :=
  ofRealPiCLM.prodMap Complex.ofRealCLM

@[simp]
private lemma embedParamCLM_fst (p : (ι → ℝ) × ℝ) : (embedParamCLM p).1 = ofRealPiCLM p.1 := rfl

@[simp]
private lemma embedParamCLM_snd (p : (ι → ℝ) × ℝ) : (embedParamCLM p).2 = (p.2 : ℂ) := rfl

@[simp]
private lemma embedParamCLM_zero_right (x : ι → ℝ) :
    embedParamCLM (x, (0 : ℝ)) = (ofRealPiCLM x, 0) := by
  ext <;> simp [embedParamCLM]

/-- Continuous `ℝ`-linear coordinatewise real-part projection `(ι → ℂ) →L[ℝ] (ι → ℝ)`. -/
private noncomputable def rePiCLM : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.piMap fun _ ↦ Complex.reCLM

@[simp]
private lemma rePiCLM_apply (z : ι → ℂ) (i : ι) : rePiCLM z i = (z i).re := rfl

@[simp]
private lemma rePiCLM_ofRealPiCLM (x : ι → ℝ) : rePiCLM (ofRealPiCLM x) = x := by
  ext i; simp

/-- Continuous `ℝ`-linear coordinatewise complex conjugation `(ι → ℂ) →L[ℝ] (ι → ℂ)`. -/
private noncomputable def conjPiCLM : (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.piMap fun _ ↦ Complex.conjCLE.toContinuousLinearMap

private lemma conjPiCLM_eq_star (z : ι → ℂ) : conjPiCLM z = star z := rfl

/-- Continuous `ℝ`-linear pointwise conjugation on `C(Icc (0 : ℝ) 1, ι → ℂ)`. -/
private noncomputable def conjPathCLM :
    C(Icc (0 : ℝ) 1, ι → ℂ) →L[ℝ] C(Icc (0 : ℝ) 1, ι → ℂ) :=
  conjPiCLM.compLeftContinuous ℝ (Icc (0 : ℝ) 1)

@[simp]
private lemma conjPathCLM_apply (γ : C(Icc (0 : ℝ) 1, ι → ℂ)) (s : Icc (0 : ℝ) 1) :
    conjPathCLM γ s = star (γ s) := rfl

/-- State path `(z, τ), γ ↦ (s ↦ z + γ s)` as a `ℂ`-linear continuous linear map. -/
private noncomputable def complexStatePath :
    (((ι → ℂ) × ℂ) × C(Icc (0 : ℝ) 1, ι → ℂ)) →L[ℂ] C(Icc (0 : ℝ) 1, ι → ℂ) :=
  ((ContinuousLinearMap.const ℂ (Icc (0 : ℝ) 1)).comp
    ((ContinuousLinearMap.fst ℂ (ι → ℂ) ℂ).comp
      (ContinuousLinearMap.fst ℂ ((ι → ℂ) × ℂ) (C(Icc (0 : ℝ) 1, ι → ℂ))))) +
    ContinuousLinearMap.snd ℂ ((ι → ℂ) × ℂ) (C(Icc (0 : ℝ) 1, ι → ℂ))

@[simp]
private lemma complexStatePath_apply
    (q : ((ι → ℂ) × ℂ) × C(Icc (0 : ℝ) 1, ι → ℂ)) (s : Icc (0 : ℝ) 1) :
    complexStatePath q s = q.1.1 + q.2 s := rfl

private lemma isOpen_complexPicardDomain {W : Set (ι → ℂ)} (hW : IsOpen W) :
    IsOpen {q : ((ι → ℂ) × ℂ) × C(Icc (0 : ℝ) 1, ι → ℂ) |
      ∀ s : Icc (0 : ℝ) 1, q.1.1 + q.2 s ∈ W} := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hnear := (complexStatePath (ι := ι)).continuous.continuousAt.eventually
    (ContinuousMap.eventually_mapsTo isCompact_univ hW (fun s _ ↦ by simpa using hq s))
  filter_upwards [hnear] with q' hq' s
  simpa using hq' (mem_univ s)

end BasicMaps

section LocalAnalyticFlow

variable {ι : Type} [Fintype ι]

/-- Volterra integration on `C(Icc (0 : ℝ) 1, ι → ℂ)` upgraded to a `ℂ`-linear continuous linear
operator. -/
private noncomputable def unitIntervalIntegralℂ :
    C(Icc (0 : ℝ) 1, ι → ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ι → ℂ) where
  toFun := ContinuousMap.unitIntervalIntegral
  map_add' := ContinuousMap.unitIntervalIntegral.map_add
  map_smul' c f := by
    refine ContinuousMap.ext fun t ↦ ?_
    simp only [ContinuousMap.unitIntervalIntegral_apply, smul_apply,
      RingHom.id_apply]
    exact intervalIntegral.integral_smul c fun s ↦ f (projIcc 0 1 zero_le_one s)
  cont := ContinuousMap.unitIntervalIntegral.continuous

@[simp]
private lemma unitIntervalIntegralℂ_apply (f : C(Icc (0 : ℝ) 1, ι → ℂ)) (t : Icc (0 : ℝ) 1) :
    unitIntervalIntegralℂ f t = ∫ s in (0 : ℝ)..t, f (projIcc 0 1 zero_le_one s) :=
  ContinuousMap.unitIntervalIntegral_apply f t

/-- Complex time-rescaled Picard residual `((z, τ), γ) ↦ γ - τ • I(s ↦ V(z + γ s))`. -/
private noncomputable def complexPicardResidual (V : (ι → ℂ) → (ι → ℂ))
    (q : ((ι → ℂ) × ℂ) × C(Icc (0 : ℝ) 1, ι → ℂ)) : C(Icc (0 : ℝ) 1, ι → ℂ) :=
  q.2 - q.1.2 • unitIntervalIntegralℂ (ContinuousMap.mkD (fun s ↦ V (complexStatePath q s)) 0)

private lemma contDiffAt_complexPicardResidual {W : Set (ι → ℂ)} (hW : IsOpen W)
    {V : (ι → ℂ) → (ι → ℂ)} (hV : AnalyticOnNhd ℂ V W)
    {q : ((ι → ℂ) × ℂ) × C(Icc (0 : ℝ) 1, ι → ℂ)}
    (hq : ∀ s : Icc (0 : ℝ) 1, q.1.1 + q.2 s ∈ W) :
    ContDiffAt ℂ 1 (complexPicardResidual V) q := by
  have hVc : ContDiffOn ℂ ((1 : ℕ∞) : ℕ∞ω) V W := hV.contDiffOn_of_completeSpace
  have hmkD : ContDiffAt ℂ ((1 : ℕ∞) : ℕ∞ω)
      (fun η : C(Icc (0 : ℝ) 1, ι → ℂ) ↦ ContinuousMap.mkD (fun s ↦ V (η s)) 0)
      (complexStatePath q) :=
    ContinuousMap.contDiffAt_mkD_comp 1 hW hVc (fun s ↦ by simpa using hq s) 0
  have hmkD' : ContDiffAt ℂ 1
      (fun η : C(Icc (0 : ℝ) 1, ι → ℂ) ↦ ContinuousMap.mkD (fun s ↦ V (η s)) 0)
      (complexStatePath q) := by exact_mod_cast hmkD
  have hcomp : ContDiffAt ℂ 1
      (fun r : ((ι → ℂ) × ℂ) × C(Icc (0 : ℝ) 1, ι → ℂ) ↦
        ContinuousMap.mkD (fun s ↦ V (complexStatePath r s)) 0) q :=
    hmkD'.comp q (complexStatePath (ι := ι)).contDiff.contDiffAt
  have hint : ContDiffAt ℂ 1
      (fun r : ((ι → ℂ) × ℂ) × C(Icc (0 : ℝ) 1, ι → ℂ) ↦
        unitIntervalIntegralℂ (ContinuousMap.mkD (fun s ↦ V (complexStatePath r s)) 0)) q :=
    (unitIntervalIntegralℂ (ι := ι)).contDiff.contDiffAt.comp q hcomp
  exact contDiffAt_snd.sub ((contDiffAt_fst.snd).smul hint)

private lemma isInvertible_fderiv_complexPicardResidual (V : (ι → ℂ) → (ι → ℂ)) (z₀ : ι → ℂ)
    (hR : DifferentiableAt ℂ (complexPicardResidual V) ((z₀, 0), 0)) :
    (fderiv ℂ (complexPicardResidual V) ((z₀, 0), 0) ∘L
      ContinuousLinearMap.inr ℂ ((ι → ℂ) × ℂ) (C(Icc (0 : ℝ) 1, ι → ℂ))).IsInvertible := by
  have hslice : (fun γ : C(Icc (0 : ℝ) 1, ι → ℂ) ↦ complexPicardResidual V ((z₀, 0), γ)) = id := by
    ext γ s; simp [complexPicardResidual]
  have hpart : HasFDerivAt
      (fun γ : C(Icc (0 : ℝ) 1, ι → ℂ) ↦ complexPicardResidual V ((z₀, 0), γ))
      (ContinuousLinearMap.id ℂ (C(Icc (0 : ℝ) 1, ι → ℂ))) 0 := by
    rw [hslice]; exact hasFDerivAt_id 0
  have heq := (hR.hasFDerivAt.comp (0 : C(Icc (0 : ℝ) 1, ι → ℂ))
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) (z₀, (0 : ℂ)) 0)).unique hpart
  rw [heq]
  exact ⟨ContinuousLinearEquiv.refl ℂ _, rfl⟩

private lemma complexPicardResidual_conj {W : Set (ι → ℂ)} {V : (ι → ℂ) → (ι → ℂ)}
    (hV : ContinuousOn V W) (hWstar : ∀ z, star z ∈ W ↔ z ∈ W)
    (hVstar : ∀ z, V (star z) = star (V z)) (p : (ι → ℝ) × ℝ)
    (γ : C(Icc (0 : ℝ) 1, ι → ℂ))
    (hγW : ∀ s : Icc (0 : ℝ) 1, ofRealPiCLM p.1 + γ s ∈ W) :
    (∀ s : Icc (0 : ℝ) 1, ofRealPiCLM p.1 + conjPathCLM γ s ∈ W) ∧
      complexPicardResidual V (embedParamCLM p, conjPathCLM γ) =
        conjPathCLM (complexPicardResidual V (embedParamCLM p, γ)) := by
  have hstar_x : star (ofRealPiCLM p.1) = ofRealPiCLM p.1 := by
    ext i; simp
  have hconjW : ∀ s : Icc (0 : ℝ) 1, ofRealPiCLM p.1 + conjPathCLM γ s ∈ W := fun s ↦ by
    have h1 : ofRealPiCLM p.1 + star (γ s) = star (ofRealPiCLM p.1 + γ s) := by
      rw [star_add, hstar_x]
    simpa [h1] using (hWstar _).2 (hγW s)
  refine ⟨hconjW, ?_⟩
  have hcont₁ : Continuous (fun s : Icc (0 : ℝ) 1 ↦ V (ofRealPiCLM p.1 + γ s)) :=
    hV.comp_continuous (by fun_prop) hγW
  have hcont₂ : Continuous (fun s : Icc (0 : ℝ) 1 ↦ V (ofRealPiCLM p.1 + conjPathCLM γ s)) :=
    hV.comp_continuous (by fun_prop) hconjW
  have hmk₁ : ContinuousMap.mkD
      (fun s : Icc (0 : ℝ) 1 ↦ V (complexStatePath (embedParamCLM p, γ) s)) 0 =
      ⟨fun s ↦ V (ofRealPiCLM p.1 + γ s), hcont₁⟩ :=
    ContinuousMap.mkD_of_continuous hcont₁
  have hmk₂ : ContinuousMap.mkD
      (fun s : Icc (0 : ℝ) 1 ↦ V (complexStatePath (embedParamCLM p, conjPathCLM γ) s)) 0 =
      ⟨fun s ↦ V (ofRealPiCLM p.1 + conjPathCLM γ s), hcont₂⟩ :=
    ContinuousMap.mkD_of_continuous hcont₂
  refine ContinuousMap.ext fun s ↦ ?_
  simp only [complexPicardResidual, embedParamCLM_snd, hmk₁, hmk₂, sub_apply,
    smul_apply, unitIntervalIntegralℂ_apply, conjPathCLM_apply, ContinuousMap.coe_mk]
  have hint_eq : (∫ r in (0 : ℝ)..s,
      V (ofRealPiCLM p.1 + star (γ (projIcc 0 1 zero_le_one r)))) =
      star (∫ r in (0 : ℝ)..s, V (ofRealPiCLM p.1 + γ (projIcc 0 1 zero_le_one r))) := by
    have hfun : (fun r : ℝ ↦ V (ofRealPiCLM p.1 + star (γ (projIcc 0 1 zero_le_one r)))) =
        fun r : ℝ ↦ conjPiCLM (V (ofRealPiCLM p.1 + γ (projIcc 0 1 zero_le_one r))) := by
      ext r
      rw [conjPiCLM_eq_star, ← hVstar, star_add, hstar_x]
    rw [hfun, ← conjPiCLM_eq_star]
    exact (conjPiCLM (ι := ι)).intervalIntegral_comp_comm
      ((hcont₁.comp continuous_projIcc).intervalIntegrable 0 s)
  rw [hint_eq, star_sub]
  congr 1
  ext i
  simp

/-- From a real-valued zero of the complexified Picard residual at `(x, t)`, the real rescaled
path `r ↦ x + Re(γ (projIcc r))` stays in `U` and solves `y'(r) = t • v(y r)` within `Icc 0 1`. -/
private lemma real_rescaled_ode_of_complexPicardResidual {U : Set (ι → ℝ)} {W : Set (ι → ℂ)}
    (hWU : ∀ x : ι → ℝ, ofRealPiCLM x ∈ W ↔ x ∈ U)
    {v : (ι → ℝ) → (ι → ℝ)} (hv_cont : ContinuousOn v U)
    {V : (ι → ℂ) → (ι → ℂ)} (hV_cont : ContinuousOn V W)
    (hVv : ∀ x ∈ U, V (ofRealPiCLM x) = ofRealPiCLM (v x))
    (x : ι → ℝ) (t : ℝ) (γ : C(Icc (0 : ℝ) 1, ι → ℂ))
    (hγW : ∀ s : Icc (0 : ℝ) 1, ofRealPiCLM x + γ s ∈ W)
    (hγR : complexPicardResidual V (embedParamCLM (x, t), γ) = 0)
    (hγconj : conjPathCLM γ = γ) :
    let y : ℝ → (ι → ℝ) := fun r ↦ x + rePiCLM (γ (projIcc 0 1 zero_le_one r))
    y 0 = x ∧ (∀ r : ℝ, y r ∈ U) ∧ Continuous y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (t • v (y s)) (Icc 0 1) s := by
  intro y
  have hγ_real : ∀ s : Icc (0 : ℝ) 1, ofRealPiCLM (rePiCLM (γ s)) = γ s := fun s ↦ by
    ext i
    have hsi : star (γ s i) = γ s i := by
      have := congrArg (fun η : C(Icc (0 : ℝ) 1, ι → ℂ) ↦ η s i) hγconj
      simpa using this
    exact Complex.conj_eq_iff_re.mp hsi
  have hy_ofReal : ∀ r : ℝ, ofRealPiCLM (y r) =
      ofRealPiCLM x + γ (projIcc 0 1 zero_le_one r) := fun r ↦ by
    simp [y, map_add, hγ_real]
  have hy_mem : ∀ r : ℝ, y r ∈ U := fun r ↦
    (hWU (y r)).mp (by rw [hy_ofReal]; exact hγW _)
  have hy_cont : Continuous y := by unfold y; fun_prop
  have hV_comp_cont : Continuous (fun s : Icc (0 : ℝ) 1 ↦ V (ofRealPiCLM x + γ s)) :=
    hV_cont.comp_continuous (by fun_prop) hγW
  have hmk : ContinuousMap.mkD
      (fun s : Icc (0 : ℝ) 1 ↦ V (complexStatePath (embedParamCLM (x, t), γ) s)) 0 =
      ⟨fun s ↦ V (ofRealPiCLM x + γ s), hV_comp_cont⟩ :=
    ContinuousMap.mkD_of_continuous hV_comp_cont
  have hγ0 : γ (0 : Icc (0 : ℝ) 1) = 0 := by
    have h0 := congrArg (fun η : C(Icc (0 : ℝ) 1, ι → ℂ) ↦ η (0 : Icc (0 : ℝ) 1)) hγR
    simpa [complexPicardResidual, hmk] using h0
  have hy0 : y 0 = x := by
    simp [y, projIcc_left, hγ0]
  have hy_int : ∀ s ∈ Icc (0 : ℝ) 1, y s = x + t • ∫ r in (0 : ℝ)..s, v (y r) := by
    intro s hs
    have hs_eq := congrArg (fun η : C(Icc (0 : ℝ) 1, ι → ℂ) ↦ η ⟨s, hs⟩) hγR
    simp only [complexPicardResidual, embedParamCLM_snd, hmk, sub_apply,
      smul_apply, unitIntervalIntegralℂ_apply, ContinuousMap.coe_mk,
      zero_apply, sub_eq_zero] at hs_eq
    have hre := congrArg rePiCLM hs_eq
    have hsmul_re : ∀ w : ι → ℂ, rePiCLM ((t : ℂ) • w) = t • rePiCLM w := fun w ↦ by
      ext i; simp [Complex.mul_re]
    rw [hsmul_re] at hre
    have hint_re : rePiCLM (∫ r in (0 : ℝ)..s,
        V (ofRealPiCLM x + γ (projIcc 0 1 zero_le_one r))) =
        ∫ r in (0 : ℝ)..s, v (y r) := by
      have hint_int : IntervalIntegrable
          (fun r : ℝ ↦ V (ofRealPiCLM x + γ (projIcc 0 1 zero_le_one r)))
          MeasureTheory.volume 0 s :=
        (hV_comp_cont.comp (by fun_prop)).intervalIntegrable 0 s
      rw [← (rePiCLM (ι := ι)).intervalIntegral_comp_comm hint_int]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [← hy_ofReal r, hVv (y r) (hy_mem r), rePiCLM_ofRealPiCLM]
    rw [hint_re] at hre
    simpa [y, projIcc_of_mem zero_le_one hs] using congrArg (x + ·) hre
  have hv_y_cont : Continuous (fun r : ℝ ↦ v (y r)) :=
    hv_cont.comp_continuous hy_cont hy_mem
  refine ⟨hy0, hy_mem, hy_cont, fun s hs ↦ ?_⟩
  have hderiv_rhs : HasDerivAt (fun u : ℝ ↦ x + t • ∫ r in (0 : ℝ)..u, v (y r))
      (t • v (y s)) s :=
    (((hv_y_cont.integral_hasStrictDerivAt 0 s).hasDerivAt).const_smul t).const_add x
  exact hderiv_rhs.hasDerivWithinAt.congr hy_int (hy_int s hs)

/-- Unrescaling helper: given a family of unit-interval rescaled solutions `yPath t` on
`Ioo (-δ) δ` with endpoint map `φ t = yPath t 1`, `φ` solves `φ'(τ) = v (φ τ)` at every `τ ≠ 0` in
`Ioo (-δ) δ`. -/
private lemma hasDerivAt_unrescaled_of_ne_zero {U : Set (ι → ℝ)} {v : (ι → ℝ) → (ι → ℝ)}
    (hv : AnalyticOnNhd ℝ v U) {x : ι → ℝ} {δ : ℝ} (hδ : 0 < δ) {φ : ℝ → (ι → ℝ)}
    {yPath : ℝ → ℝ → (ι → ℝ)}
    (hyPath : ∀ t ∈ Ioo (-δ) δ,
      yPath t 0 = x ∧ yPath t 1 = φ t ∧ (∀ r : ℝ, yPath t r ∈ U) ∧ Continuous (yPath t) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (yPath t) (t • v (yPath t s)) (Icc 0 1) s)
    {τ : ℝ} (hτ : τ ∈ Ioo (-δ) δ) (hτ0 : τ ≠ 0) :
    HasDerivAt φ (v (φ τ)) τ := by
  rcases lt_or_gt_of_ne hτ0 with hneg | hpos
  · let t₂ : ℝ := (τ - δ) / 2
    have ht₂_lt : t₂ < τ := by dsimp [t₂]; linarith [hτ.1]
    have ht₂_neg : t₂ < 0 := ht₂_lt.trans hneg
    have ht₂_mem : t₂ ∈ Ioo (-δ) δ := ⟨by dsimp [t₂]; linarith [hτ.1], ht₂_neg.trans hδ⟩
    obtain ⟨hy₂0, _, hy₂mem, hy₂cont, hy₂ode⟩ := hyPath t₂ ht₂_mem
    let η : ℝ → (ι → ℝ) := fun s ↦ yPath t₂ (s / t₂)
    have hdiv_maps : MapsTo (fun s : ℝ ↦ s / t₂) (Icc t₂ 0) (Icc 0 1) := fun s hs ↦
      ⟨div_nonneg_of_nonpos hs.2 ht₂_neg.le, (div_le_one_of_neg ht₂_neg).mpr hs.1⟩
    have hη_ode : ∀ s ∈ Icc t₂ 0, HasDerivWithinAt η (v (η s)) (Icc t₂ 0) s := by
      intro s hs
      have hlin : HasDerivWithinAt (fun u : ℝ ↦ u / t₂) t₂⁻¹ (Icc t₂ 0) s := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id s).mul_const t₂⁻¹).hasDerivWithinAt
      have hcomp := (hy₂ode (s / t₂) (hdiv_maps hs)).scomp s hlin hdiv_maps
      simpa [η, Function.comp_def, smul_smul, inv_mul_cancel₀ ht₂_neg.ne] using hcomp
    have hη_eq : ∀ s ∈ Icc t₂ 0, η s = φ s := by
      intro s hs
      obtain ⟨hys0, hys1, _, hyscont, hysode⟩ := hyPath s
        ⟨lt_of_lt_of_le ht₂_mem.1 hs.1, lt_of_le_of_lt hs.2 hδ⟩
      have hmul_maps : MapsTo (fun r : ℝ ↦ s * r) (Icc 0 1) (Icc t₂ 0) := fun r hr ↦
        ⟨by nlinarith [hs.1, hs.2, hr.1, hr.2], mul_nonpos_of_nonpos_of_nonneg hs.2 hr.1⟩
      have hη_res : ∀ r ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun u ↦ η (s * u)) (s • v (η (s * r))) (Icc 0 1) r := fun r hr ↦ by
        have hlin : HasDerivWithinAt (fun u : ℝ ↦ s * u) s (Icc 0 1) r := by
          simpa using ((hasDerivAt_id r).const_mul s).hasDerivWithinAt
        simpa [Function.comp_def] using (hη_ode (s * r) (hmul_maps hr)).scomp r hlin hmul_maps
      have heq := ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode
        (P := fun z ↦ s • v z) (Z₁ := fun r ↦ η (s * r)) (Z₂ := yPath s)
        (a := 0) (b := 1) (t₀ := 0) ⟨le_rfl, zero_le_one⟩ (by simp [η, hy₂0, hys0])
        ((hy₂cont.comp (by fun_prop)).continuousOn) hyscont.continuousOn hη_res hysode
        (fun r _ ↦ (hv _ (hy₂mem _)).const_smul (c := s))
      simpa [hys1] using heq ⟨zero_le_one, le_rfl⟩
    have hIcc_nhds : Icc t₂ 0 ∈ 𝓝 τ := Icc_mem_nhds ht₂_lt hneg
    rw [← hη_eq τ ⟨ht₂_lt.le, hneg.le⟩]
    exact ((hη_ode τ ⟨ht₂_lt.le, hneg.le⟩).hasDerivAt hIcc_nhds).congr_of_eventuallyEq
      (Filter.mem_of_superset hIcc_nhds fun s hs ↦ (hη_eq s hs).symm)
  · let t₂ : ℝ := (τ + δ) / 2
    have ht₂_gt : τ < t₂ := by dsimp [t₂]; linarith [hτ.2]
    have ht₂_pos : 0 < t₂ := hpos.trans ht₂_gt
    have ht₂_mem : t₂ ∈ Ioo (-δ) δ := ⟨by linarith, by dsimp [t₂]; linarith [hτ.2]⟩
    obtain ⟨hy₂0, _, hy₂mem, hy₂cont, hy₂ode⟩ := hyPath t₂ ht₂_mem
    let η : ℝ → (ι → ℝ) := fun s ↦ yPath t₂ (s / t₂)
    have hdiv_maps : MapsTo (fun s : ℝ ↦ s / t₂) (Icc 0 t₂) (Icc 0 1) := fun s hs ↦
      ⟨div_nonneg hs.1 ht₂_pos.le, (div_le_one ht₂_pos).mpr hs.2⟩
    have hη_ode : ∀ s ∈ Icc 0 t₂, HasDerivWithinAt η (v (η s)) (Icc 0 t₂) s := by
      intro s hs
      have hlin : HasDerivWithinAt (fun u : ℝ ↦ u / t₂) t₂⁻¹ (Icc 0 t₂) s := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id s).mul_const t₂⁻¹).hasDerivWithinAt
      have hcomp := (hy₂ode (s / t₂) (hdiv_maps hs)).scomp s hlin hdiv_maps
      simpa [η, Function.comp_def, smul_smul, inv_mul_cancel₀ ht₂_pos.ne'] using hcomp
    have hη_eq : ∀ s ∈ Icc 0 t₂, η s = φ s := by
      intro s hs
      obtain ⟨hys0, hys1, _, hyscont, hysode⟩ := hyPath s
        ⟨lt_of_lt_of_le (by linarith) hs.1, lt_of_le_of_lt hs.2 ht₂_mem.2⟩
      have hmul_maps : MapsTo (fun r : ℝ ↦ s * r) (Icc 0 1) (Icc 0 t₂) := fun r hr ↦
        ⟨mul_nonneg hs.1 hr.1, by nlinarith [hs.1, hs.2, hr.1, hr.2]⟩
      have hη_res : ∀ r ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun u ↦ η (s * u)) (s • v (η (s * r))) (Icc 0 1) r := fun r hr ↦ by
        have hlin : HasDerivWithinAt (fun u : ℝ ↦ s * u) s (Icc 0 1) r := by
          simpa using ((hasDerivAt_id r).const_mul s).hasDerivWithinAt
        simpa [Function.comp_def] using (hη_ode (s * r) (hmul_maps hr)).scomp r hlin hmul_maps
      have heq := ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode
        (P := fun z ↦ s • v z) (Z₁ := fun r ↦ η (s * r)) (Z₂ := yPath s)
        (a := 0) (b := 1) (t₀ := 0) ⟨le_rfl, zero_le_one⟩ (by simp [η, hy₂0, hys0])
        ((hy₂cont.comp (by fun_prop)).continuousOn) hyscont.continuousOn hη_res hysode
        (fun r _ ↦ (hv _ (hy₂mem _)).const_smul (c := s))
      simpa [hys1] using heq ⟨zero_le_one, le_rfl⟩
    have hIcc_nhds : Icc 0 t₂ ∈ 𝓝 τ := Icc_mem_nhds hpos ht₂_gt
    rw [← hη_eq τ ⟨hpos.le, ht₂_gt.le⟩]
    exact ((hη_ode τ ⟨hpos.le, ht₂_gt.le⟩).hasDerivAt hIcc_nhds).congr_of_eventuallyEq
      (Filter.mem_of_superset hIcc_nhds fun s hs ↦ (hη_eq s hs).symm)

/-- **Local joint real-analytic flow near `(a, 0)`**: for any real-analytic vector field
`v : (ι → ℝ) → (ι → ℝ)` on an open subset `U : Set (ι → ℝ)` (`ι : Type`, `[Fintype ι]`) and any
basepoint `a ∈ U`, there exist an open neighborhood `V ⊆ U` of `a`, a radius `δ > 0`, and a map
`Φ : (ι → ℝ) × ℝ → (ι → ℝ)` that is jointly real-analytic on `V ×ˢ Ioo (-δ) δ`, satisfies
`Φ (x, 0) = x` on `V`, and solves `s ↦ Φ (x, s)` in `U` on `Ioo (-δ) δ`. -/
theorem exists_local_analyticFlow {U : Set (ι → ℝ)} (hU : IsOpen U)
    {v : (ι → ℝ) → (ι → ℝ)} (hv : AnalyticOnNhd ℝ v U) {a : ι → ℝ} (ha : a ∈ U) :
    ∃ V : Set (ι → ℝ), ∃ δ > 0, ∃ Φ : (ι → ℝ) × ℝ → (ι → ℝ),
      IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
      AnalyticOnNhd ℝ Φ (V ×ˢ Ioo (-δ) δ) ∧
      (∀ x ∈ V, Φ (x, 0) = x) ∧
      (∀ x ∈ V, ∀ t ∈ Ioo (-δ) δ,
        Φ (x, t) ∈ U ∧ HasDerivAt (fun s ↦ Φ (x, s)) (v (Φ (x, t))) t) := by
  obtain ⟨W, hW, hWU, hWstar, Vℂ, hVℂ, hVv, hVstar⟩ := hv.exists_complexification_pi hU
  let Ω : Set (((ι → ℂ) × ℂ) × C(Icc (0 : ℝ) 1, ι → ℂ)) :=
    {q | ∀ s : Icc (0 : ℝ) 1, q.1.1 + q.2 s ∈ W}
  have hΩ : IsOpen Ω := isOpen_complexPicardDomain hW
  let u₀ : ((ι → ℂ) × ℂ) × C(Icc (0 : ℝ) 1, ι → ℂ) := ((ofRealPiCLM a, 0), 0)
  have hu₀ : u₀ ∈ Ω := fun _ ↦ by
    change (fun i ↦ (a i : ℂ)) + 0 ∈ W
    simpa using (hWU a).2 ha
  have hR_c1 : ContDiffOn ℂ 1 (complexPicardResidual Vℂ) Ω := fun q hq ↦
    (contDiffAt_complexPicardResidual hW hVℂ hq).contDiffWithinAt
  have hRu₀ : ContDiffAt ℂ 1 (complexPicardResidual Vℂ) u₀ :=
    hR_c1.contDiffAt (hΩ.mem_nhds hu₀)
  have hinv := isInvertible_fderiv_complexPicardResidual Vℂ (ofRealPiCLM a)
    (hRu₀.differentiableAt one_ne_zero)
  let Γ : (ι → ℂ) × ℂ → C(Icc (0 : ℝ) 1, ι → ℂ) := hRu₀.implicitFunction one_ne_zero hinv
  have hRu₀_zero : complexPicardResidual Vℂ u₀ = 0 := by simp [complexPicardResidual, u₀]
  obtain ⟨Uℂ, hUℂ, hp₀Uℂ, hΓUℂ⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hR_c1 hΩ hu₀ one_ne_zero hinv
  have hΓ_at : ContDiffAt ℂ 1 Γ (ofRealPiCLM a, 0) := hΓUℂ.contDiffAt (hUℂ.mem_nhds hp₀Uℂ)
  have hΓ_self : Γ (ofRealPiCLM a, 0) = 0 := hRu₀.implicitFunction_apply_self one_ne_zero hinv
  let oneIcc : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  let Ψℂ : (ι → ℂ) × ℂ → (ι → ℂ) := fun p ↦ p.1 + ((ContinuousMap.evalCLM ℂ oneIcc) ∘ Γ) p
  have hΨℂ_c1 : ContDiffOn ℂ 1 Ψℂ Uℂ :=
    contDiffOn_fst.add ((ContinuousMap.evalCLM ℂ oneIcc).contDiff.comp_contDiffOn hΓUℂ)
  have hΨℂ_an : AnalyticOnNhd ℂ Ψℂ Uℂ :=
    (hΨℂ_c1.differentiableOn one_ne_zero).analyticOnNhd_of_finiteDimensional hUℂ
  let Φ : (ι → ℝ) × ℝ → (ι → ℝ) := fun q ↦ rePiCLM (Ψℂ (embedParamCLM q))
  have htend_emb : Tendsto (embedParamCLM (ι := ι)) (𝓝 (a, (0 : ℝ))) (𝓝 (ofRealPiCLM a, 0)) := by
    simpa [embedParamCLM_zero_right] using (embedParamCLM (ι := ι)).continuous.tendsto (a, 0)
  have htend_Γ : Tendsto (Γ ∘ embedParamCLM (ι := ι)) (𝓝 (a, 0)) (𝓝 0) := by
    simpa [hΓ_self] using hΓ_at.continuousAt.tendsto.comp htend_emb
  have hev_Uℂ : ∀ᶠ q : (ι → ℝ) × ℝ in 𝓝 (a, 0), embedParamCLM q ∈ Uℂ :=
    htend_emb.eventually (hUℂ.mem_nhds hp₀Uℂ)
  have hev_R0 : ∀ᶠ q : (ι → ℝ) × ℝ in 𝓝 (a, 0),
      complexPicardResidual Vℂ (embedParamCLM q, Γ (embedParamCLM q)) = 0 := by
    filter_upwards [htend_emb.eventually
      (hRu₀.eventually_apply_implicitFunction one_ne_zero hinv)] with q hq
    exact hq.trans hRu₀_zero
  have hev_Ω : ∀ᶠ q : (ι → ℝ) × ℝ in 𝓝 (a, 0), (embedParamCLM q, Γ (embedParamCLM q)) ∈ Ω :=
    (htend_emb.prodMk_nhds htend_Γ).eventually (hΩ.mem_nhds hu₀)
  have hev_uniq : ∀ᶠ q : (ι → ℝ) × ℝ in 𝓝 (a, 0),
      complexPicardResidual Vℂ (embedParamCLM q, conjPathCLM (Γ (embedParamCLM q))) =
        complexPicardResidual Vℂ u₀ ↔
        Γ (embedParamCLM q) = conjPathCLM (Γ (embedParamCLM q)) := by
    have htend_conj :
        Tendsto (conjPathCLM (ι := ι) ∘ (Γ ∘ embedParamCLM (ι := ι))) (𝓝 (a, 0)) (𝓝 0) := by
      simpa using ((conjPathCLM (ι := ι)).continuous.tendsto 0).comp htend_Γ
    exact (htend_emb.prodMk_nhds htend_conj).eventually
      (hRu₀.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv)
  have hev_all := hev_Uℂ.and (hev_Ω.and (hev_R0.and hev_uniq))
  rw [nhds_prod_eq] at hev_all
  obtain ⟨V₁, hV₁_nhds, T₁, hT₁_nhds, hprod⟩ := Filter.mem_prod_iff.mp hev_all
  obtain ⟨V₀, hV₀_sub, hV₀_open, haV₀⟩ := _root_.mem_nhds_iff.mp hV₁_nhds
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hT₁_nhds
  let V : Set (ι → ℝ) := V₀ ∩ U
  have hV_open : IsOpen V := hV₀_open.inter hU
  have haV : a ∈ V := ⟨haV₀, ha⟩
  have hVU : V ⊆ U := inter_subset_right
  have hgood : ∀ x ∈ V, ∀ t ∈ Ioo (-δ) δ,
      embedParamCLM (x, t) ∈ Uℂ ∧
      (embedParamCLM (x, t), Γ (embedParamCLM (x, t))) ∈ Ω ∧
      complexPicardResidual Vℂ (embedParamCLM (x, t), Γ (embedParamCLM (x, t))) = 0 ∧
      conjPathCLM (Γ (embedParamCLM (x, t))) = Γ (embedParamCLM (x, t)) := by
    intro x hx t ht
    have hmem : (x, t) ∈ V₁ ×ˢ T₁ := ⟨hV₀_sub hx.1, hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht)⟩
    obtain ⟨hqUℂ, hqΩ, hqR0, hquniq⟩ := hprod hmem
    refine ⟨hqUℂ, hqΩ, hqR0, ?_⟩
    have hconjR := (complexPicardResidual_conj hVℂ.continuousOn hWstar
      hVstar (x, t) (Γ (embedParamCLM (x, t))) hqΩ).2
    rw [hqR0, map_zero] at hconjR
    exact (hquniq.mp (hconjR.trans hRu₀_zero.symm)).symm
  have hΦ_an : AnalyticOnNhd ℝ Φ (V ×ˢ Ioo (-δ) δ) := fun q hq ↦ by
    have hqUℂ := (hgood q.1 hq.1 q.2 hq.2).1
    exact (rePiCLM (ι := ι)).analyticAt _ |>.comp
      (((hΨℂ_an (embedParamCLM q) hqUℂ).restrictScalars (𝕜 := ℝ)).comp
        ((embedParamCLM (ι := ι)).analyticAt q))
  have hΦ_zero : ∀ x ∈ V, Φ (x, 0) = x := fun x hx ↦ by
    have hR0 := (hgood x hx 0 ⟨by linarith, hδ⟩).2.2.1
    have hΓ0 : Γ (ofRealPiCLM x, 0) = 0 := by
      simpa [complexPicardResidual, embedParamCLM_zero_right] using hR0
    simp [Φ, Ψℂ, hΓ0]
  let yPath (x : ι → ℝ) (t : ℝ) (r : ℝ) : ι → ℝ :=
    x + rePiCLM (Γ (embedParamCLM (x, t)) (projIcc 0 1 zero_le_one r))
  have hyPath_spec : ∀ x ∈ V, ∀ t ∈ Ioo (-δ) δ,
      yPath x t 0 = x ∧ yPath x t 1 = Φ (x, t) ∧
      (∀ r : ℝ, yPath x t r ∈ U) ∧ Continuous (yPath x t) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (yPath x t) (t • v (yPath x t s)) (Icc 0 1) s := by
    intro x hx t ht
    obtain ⟨_, hqΩ, hqR0, hqconj⟩ := hgood x hx t ht
    obtain ⟨hy0, hymem, hycont, hyode⟩ :=
      real_rescaled_ode_of_complexPicardResidual (fun z ↦ by rw [ofRealPiCLM_eq]; exact hWU z)
        hv.continuousOn hVℂ.continuousOn
        (fun z hz ↦ by rw [ofRealPiCLM_eq, ofRealPiCLM_eq]; exact hVv z hz)
        x t (Γ (embedParamCLM (x, t))) hqΩ hqR0 hqconj
    exact ⟨hy0, by simp [yPath, Φ, Ψℂ, oneIcc, projIcc_right, map_add], hymem, hycont, hyode⟩
  refine ⟨V, δ, hδ, Φ, hV_open, haV, hVU, hΦ_an, hΦ_zero, fun x hx t ht ↦ ?_⟩
  have hΦ_mem : Φ (x, t) ∈ U := by
    obtain ⟨_, hy1, hymem, _, _⟩ := hyPath_spec x hx t ht
    rw [← hy1]; exact hymem 1
  refine ⟨hΦ_mem, ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    let φ : ℝ → (ι → ℝ) := fun s ↦ Φ (x, s)
    have hφ_an0 : AnalyticAt ℝ φ 0 :=
      (hΦ_an (x, 0) ⟨hx, ⟨by linarith, hδ⟩⟩).comp (analyticAt_const.prod analyticAt_id)
    have hderiv_cont : ContinuousAt (deriv φ) 0 := by
      have hfun : deriv φ = fun s ↦ fderiv ℝ φ s 1 := by ext s; rfl
      rw [hfun]
      exact hφ_an0.fderiv.continuousAt.clm_apply continuousAt_const
    have hvφ_cont : ContinuousAt (fun s ↦ v (φ s)) 0 :=
      (hv _ (by simpa [φ, hΦ_zero x hx] using hVU hx)).continuousAt.comp hφ_an0.continuousAt
    have hev_eq : deriv φ =ᶠ[𝓝[≠] (0 : ℝ)] fun s ↦ v (φ s) := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ),
        self_mem_nhdsWithin] with s hs hs0
      exact (hasDerivAt_unrescaled_of_ne_zero hv hδ (hyPath_spec x hx) hs hs0).deriv
    have hval : deriv φ 0 = v (φ 0) := tendsto_nhds_unique
      (hderiv_cont.tendsto.mono_left nhdsWithin_le_nhds)
      ((hvφ_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_eq.symm)
    rw [← hval]
    exact hφ_an0.differentiableAt.hasDerivAt
  · exact hasDerivAt_unrescaled_of_ne_zero hv hδ (hyPath_spec x hx) ht ht0

end LocalAnalyticFlow

/-! ### 2. Propagation Along Compact Trajectories `[0, T]` -/

section TrajectoryPropagation

variable {ι : Type} [Fintype ι]

/-- Any trajectory `σ` on `Icc (min t₀ t₁) (max t₀ t₁)` in `U` agreeing at `t₀` with an analytic
flow `Φ (x, ·)` coincides with `Φ (x, ·)` across the entire interval. -/
private lemma eq_analyticFlow_of_ode_on_uIcc {U : Set (ι → ℝ)} {v : (ι → ℝ) → (ι → ℝ)}
    (hv : AnalyticOnNhd ℝ v U) {a b : ℝ} {φ σ : ℝ → (ι → ℝ)}
    (hφ_ode : ∀ s ∈ Ioo a b, φ s ∈ U ∧ HasDerivAt φ (v (φ s)) s)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (ht₁ : t₁ ∈ Ioo a b)
    (hσ_cont : ContinuousOn σ (Icc (min t₀ t₁) (max t₀ t₁)))
    (hσ_ode : ∀ r ∈ Icc (min t₀ t₁) (max t₀ t₁),
      HasDerivWithinAt σ (v (σ r)) (Icc (min t₀ t₁) (max t₀ t₁)) r)
    (hinit : σ t₀ = φ t₀) :
    σ t₁ = φ t₁ := by
  have hsub : Icc (min t₀ t₁) (max t₀ t₁) ⊆ Ioo a b := fun r hr ↦
    ⟨lt_of_lt_of_le (lt_min ht₀.1 ht₁.1) hr.1, lt_of_le_of_lt hr.2 (max_lt ht₀.2 ht₁.2)⟩
  have heq := ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode
    (P := v) (Z₁ := φ) (Z₂ := σ) (a := min t₀ t₁) (b := max t₀ t₁) (t₀ := t₀)
    ⟨min_le_left _ _, le_max_left _ _⟩ hinit.symm
    (fun r hr ↦ (hφ_ode r (hsub hr)).2.continuousAt.continuousWithinAt) hσ_cont
    (fun r hr ↦ (hφ_ode r (hsub hr)).2.hasDerivWithinAt) hσ_ode
    (fun r hr ↦ hv _ (hφ_ode r (hsub hr)).1)
  exact (heq ⟨min_le_right _ _, le_max_right _ _⟩).symm

/-- Gluing a flow tube `Φ₁` on `V₁ ×ˢ Ioo (-ε₁) (u + ε₁)` with a local flow `Ψ` at `Φ₁ (x₀, u)`
extends the real-analytic flow tube across `τ` whenever `|u - τ| < δ / 2`. -/
private lemma exists_glued_analyticFlow_tube {U : Set (ι → ℝ)} {v : (ι → ℝ) → (ι → ℝ)}
    (hv : AnalyticOnNhd ℝ v U) {x₀ : ι → ℝ} {u τ : ℝ} (hu_nonneg : 0 ≤ u)
    {V₁ : Set (ι → ℝ)} {ε₁ : ℝ} (hε₁ : 0 < ε₁) {Φ₁ : (ι → ℝ) × ℝ → (ι → ℝ)}
    (hV₁o : IsOpen V₁) (hx₀V₁ : x₀ ∈ V₁) (hV₁U : V₁ ⊆ U)
    (hΦ₁an : AnalyticOnNhd ℝ Φ₁ (V₁ ×ˢ Ioo (-ε₁) (u + ε₁)))
    (hΦ₁0 : ∀ x ∈ V₁, Φ₁ (x, 0) = x)
    (hΦ₁ode : ∀ x ∈ V₁, ∀ t ∈ Ioo (-ε₁) (u + ε₁),
      Φ₁ (x, t) ∈ U ∧ HasDerivAt (fun s ↦ Φ₁ (x, s)) (v (Φ₁ (x, t))) t)
    {V_loc : Set (ι → ℝ)} {δ : ℝ} (hδ : 0 < δ) {Ψ : (ι → ℝ) × ℝ → (ι → ℝ)}
    (hVloc_o : IsOpen V_loc) (hu_mem_loc : Φ₁ (x₀, u) ∈ V_loc) (hudist : |u - τ| < δ / 2)
    (hΨan : AnalyticOnNhd ℝ Ψ (V_loc ×ˢ Ioo (-δ) δ))
    (hΨ0 : ∀ y ∈ V_loc, Ψ (y, 0) = y)
    (hΨode : ∀ y ∈ V_loc, ∀ s ∈ Ioo (-δ) δ,
      Ψ (y, s) ∈ U ∧ HasDerivAt (fun r ↦ Ψ (y, r)) (v (Ψ (y, s))) s) :
    ∃ V₂ : Set (ι → ℝ), ∃ ε > 0, ∃ Φ : (ι → ℝ) × ℝ → (ι → ℝ),
      IsOpen V₂ ∧ x₀ ∈ V₂ ∧ V₂ ⊆ U ∧
      AnalyticOnNhd ℝ Φ (V₂ ×ˢ Ioo (-ε) (τ + ε)) ∧
      (∀ x ∈ V₂, Φ (x, 0) = x) ∧
      (∀ x ∈ V₂, ∀ t ∈ Ioo (-ε) (τ + ε),
        Φ (x, t) ∈ U ∧ HasDerivAt (fun s ↦ Φ (x, s)) (v (Φ (x, t))) t) := by
  have hu_mem₁ : u ∈ Ioo (-ε₁) (u + ε₁) := ⟨by linarith, by linarith⟩
  have hstep_cont : ContinuousAt (fun x : ι → ℝ ↦ Φ₁ (x, u)) x₀ :=
    (hΦ₁an (x₀, u) ⟨hx₀V₁, hu_mem₁⟩).continuousAt.comp_of_eq
      (continuousAt_id.prodMk (continuousAt_const (y := u))) rfl
  obtain ⟨V₂', hV₂'_sub, hV₂'_o, hx₀V₂'⟩ :=
    _root_.mem_nhds_iff.mp (hstep_cont.preimage_mem_nhds (hVloc_o.mem_nhds hu_mem_loc))
  let V₂ : Set (ι → ℝ) := V₁ ∩ V₂'
  have hV₂o : IsOpen V₂ := hV₁o.inter hV₂'_o
  have hx₀V₂ : x₀ ∈ V₂ := ⟨hx₀V₁, hx₀V₂'⟩
  have hV₂_step : ∀ x ∈ V₂, Φ₁ (x, u) ∈ V_loc := fun x hx ↦ hV₂'_sub hx.2
  let r : ℝ := min ε₁ δ
  have hr : 0 < r := lt_min hε₁ hδ
  let Φ₂ : (ι → ℝ) × ℝ → (ι → ℝ) := fun q ↦ Ψ (Φ₁ (q.1, u), q.2 - u)
  have hagree : ∀ x ∈ V₂, ∀ t ∈ Ioo (u - r) (u + r), Φ₁ (x, t) = Φ₂ (x, t) := by
    intro x hx t ht
    have hsub₁ : Ioo (u - r) (u + r) ⊆ Ioo (-ε₁) (u + ε₁) := fun s hs ↦
      ⟨by linarith [hs.1, hu_nonneg, min_le_left ε₁ δ], by linarith [hs.2, min_le_left ε₁ δ]⟩
    have hsub₂ : ∀ s ∈ Ioo (u - r) (u + r), s - u ∈ Ioo (-δ) δ := fun s hs ↦
      ⟨by linarith [hs.1, min_le_right ε₁ δ], by linarith [hs.2, min_le_right ε₁ δ]⟩
    have hΦ₂_ode : ∀ s ∈ Ioo (u - r) (u + r),
        Φ₂ (x, s) ∈ U ∧ HasDerivAt (fun w ↦ Φ₂ (x, w)) (v (Φ₂ (x, s))) s := by
      intro s hs
      have hd := hΨode (Φ₁ (x, u)) (hV₂_step x hx) (s - u) (hsub₂ s hs)
      exact ⟨hd.1, by
        simpa [Φ₂, Function.comp_def] using hd.2.scomp s ((hasDerivAt_id s).sub_const u)⟩
    exact eq_analyticFlow_of_ode_on_uIcc (t₀ := u) hv hΦ₂_ode ⟨by linarith, by linarith⟩ ht
      (fun w hw ↦ (hΦ₁ode x hx.1 w (hsub₁ ⟨lt_of_lt_of_le (lt_min (by linarith) ht.1) hw.1,
        lt_of_le_of_lt hw.2 (max_lt (by linarith) ht.2)⟩)).2.continuousAt.continuousWithinAt)
      (fun w hw ↦ (hΦ₁ode x hx.1 w (hsub₁ ⟨lt_of_lt_of_le (lt_min (by linarith) ht.1) hw.1,
        lt_of_le_of_lt hw.2 (max_lt (by linarith) ht.2)⟩)).2.hasDerivWithinAt)
      (by simp [Φ₂, hΨ0 (Φ₁ (x, u)) (hV₂_step x hx)])
  classical
  let Φ : (ι → ℝ) × ℝ → (ι → ℝ) := fun q ↦ if q.2 ≤ u then Φ₁ q else Φ₂ q
  let ε : ℝ := min (ε₁ / 2) (δ / 2)
  have hε : 0 < ε := lt_min (half_pos hε₁) (half_pos hδ)
  have heq₁ : EqOn Φ Φ₁ (V₂ ×ˢ Ioo (-ε₁) (u + r)) := fun q hq ↦ by
    simp only [Φ]; split_ifs with hle
    · rfl
    · exact (hagree q.1 hq.1 q.2 ⟨by linarith [not_le.mp hle], hq.2.2⟩).symm
  have heq₂ : EqOn Φ Φ₂ (V₂ ×ˢ Ioo (u - r) (u + δ)) := fun q hq ↦ by
    simp only [Φ]; split_ifs with hle
    · exact hagree q.1 hq.1 q.2 ⟨hq.2.1, by linarith⟩
    · rfl
  have hΦ₂_an : AnalyticOnNhd ℝ Φ₂ (V₂ ×ˢ Ioo (u - r) (u + δ)) := fun q hq ↦ by
    have hinner₁ : AnalyticAt ℝ (fun p : (ι → ℝ) × ℝ ↦ Φ₁ (p.1, u)) q :=
      ((hΦ₁an (q.1, u) ⟨hq.1.1, hu_mem₁⟩).comp_of_eq
        (analyticAt_fst.prod (analyticAt_const (v := u))) rfl).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hshift : q.2 - u ∈ Ioo (-δ) δ :=
      ⟨by linarith [hq.2.1, min_le_right ε₁ δ], by linarith [hq.2.2]⟩
    exact ((hΨan (Φ₁ (q.1, u), q.2 - u) ⟨hV₂_step q.1 hq.1, hshift⟩).comp_of_eq
      (hinner₁.prod (analyticAt_snd.sub (analyticAt_const (v := u)))) rfl).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hlocal : ∀ x ∈ V₂, ∀ t ∈ Ioo (-ε) (τ + ε),
      AnalyticAt ℝ Φ (x, t) ∧ Φ (x, t) ∈ U ∧ HasDerivAt (fun s ↦ Φ (x, s)) (v (Φ (x, t))) t := by
    intro x hx t ht
    by_cases ht_lt : t < u + r
    · have ht₁ : t ∈ Ioo (-ε₁) (u + r) :=
        ⟨by linarith [ht.1, min_le_left (ε₁ / 2) (δ / 2)], ht_lt⟩
      have ht₁' : t ∈ Ioo (-ε₁) (u + ε₁) := ⟨ht₁.1, by linarith [ht_lt, min_le_left ε₁ δ]⟩
      have hev_prod : Φ =ᶠ[𝓝 (x, t)] Φ₁ :=
        Filter.mem_of_superset ((hV₂o.prod isOpen_Ioo).mem_nhds ⟨hx, ht₁⟩) heq₁
      have hev_line : (fun s ↦ Φ (x, s)) =ᶠ[𝓝 t] (fun s ↦ Φ₁ (x, s)) :=
        Filter.mem_of_superset (Ioo_mem_nhds ht₁.1 ht₁.2) fun s hs ↦ heq₁ ⟨hx, hs⟩
      refine ⟨(hΦ₁an (x, t) ⟨hx.1, ht₁'⟩).congr hev_prod.symm, ?_, ?_⟩
      · rw [heq₁ ⟨hx, ht₁⟩]; exact (hΦ₁ode x hx.1 t ht₁').1
      · rw [heq₁ ⟨hx, ht₁⟩]; exact (hΦ₁ode x hx.1 t ht₁').2.congr_of_eventuallyEq hev_line
    · have ht₂ : t ∈ Ioo (u - r) (u + δ) :=
        ⟨by linarith [not_lt.mp ht_lt],
          by linarith [ht.2, (abs_lt.mp hudist).1, min_le_right (ε₁ / 2) (δ / 2)]⟩
      have hshift : t - u ∈ Ioo (-δ) δ :=
        ⟨by linarith [ht₂.1, min_le_right ε₁ δ], by linarith [ht₂.2]⟩
      have hev_prod : Φ =ᶠ[𝓝 (x, t)] Φ₂ :=
        Filter.mem_of_superset ((hV₂o.prod isOpen_Ioo).mem_nhds ⟨hx, ht₂⟩) heq₂
      have hev_line : (fun s ↦ Φ (x, s)) =ᶠ[𝓝 t] (fun s ↦ Φ₂ (x, s)) :=
        Filter.mem_of_superset (Ioo_mem_nhds ht₂.1 ht₂.2) fun s hs ↦ heq₂ ⟨hx, hs⟩
      have hd := hΨode (Φ₁ (x, u)) (hV₂_step x hx) (t - u) hshift
      have hd₂ : HasDerivAt (fun s ↦ Φ₂ (x, s)) (v (Φ₂ (x, t))) t := by
        simpa [Φ₂, Function.comp_def] using hd.2.scomp t ((hasDerivAt_id t).sub_const u)
      refine ⟨(hΦ₂_an (x, t) ⟨hx, ht₂⟩).congr hev_prod.symm, ?_, ?_⟩
      · rw [heq₂ ⟨hx, ht₂⟩]; exact hd.1
      · rw [heq₂ ⟨hx, ht₂⟩]; exact hd₂.congr_of_eventuallyEq hev_line
  exact ⟨V₂, ε, hε, Φ, hV₂o, hx₀V₂, inter_subset_left.trans hV₁U,
    fun q hq ↦ (hlocal q.1 hq.1 q.2 hq.2).1,
    fun x hx ↦ by simp [Φ, hu_nonneg, hΦ₁0 x hx.1],
    fun x hx t ht ↦ (hlocal x hx t ht).2⟩

/-- **Full real-analytic flow tube along a compact trajectory `[0, T]`**: if `γ` solves
`γ'(t) = v (γ t)` on `Icc 0 T` (`0 ≤ T`) inside an open set `U : Set (ι → ℝ)` on which `v` is
real-analytic, then there exist an open neighborhood `V ⊆ U` of `γ 0`, `ε > 0`, and a map
`Φ : (ι → ℝ) × ℝ → (ι → ℝ)` that is jointly real-analytic on `V ×ˢ Ioo (-ε) (T + ε)`, satisfies
`Φ (x, 0) = x` on `V`, agrees with `γ` along `t ↦ Φ (γ 0, t)` on `Icc 0 T`, solves `x' = v(x)` in
`U` on `V ×ˢ Ioo (-ε) (T + ε)`, and agrees with every trajectory in `U` starting in `V`. -/
theorem exists_analyticFlow_tube_of_trajectory_Icc {U : Set (ι → ℝ)} (hU : IsOpen U)
    {v : (ι → ℝ) → (ι → ℝ)} (hv : AnalyticOnNhd ℝ v U) {T : ℝ} (hT : 0 ≤ T)
    {γ : ℝ → (ι → ℝ)} (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hγ_mem : ∀ t ∈ Icc 0 T, γ t ∈ U)
    (hγ_ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (v (γ t)) (Icc 0 T) t) :
    ∃ V : Set (ι → ℝ), ∃ ε > 0, ∃ Φ : (ι → ℝ) × ℝ → (ι → ℝ),
      IsOpen V ∧ γ 0 ∈ V ∧ V ⊆ U ∧
      AnalyticOnNhd ℝ Φ (V ×ˢ Ioo (-ε) (T + ε)) ∧
      (∀ x ∈ V, Φ (x, 0) = x) ∧
      EqOn (fun t ↦ Φ (γ 0, t)) γ (Icc 0 T) ∧
      (∀ x ∈ V, ∀ t ∈ Ioo (-ε) (T + ε),
        Φ (x, t) ∈ U ∧ HasDerivAt (fun s ↦ Φ (x, s)) (v (Φ (x, t))) t) ∧
      (∀ x ∈ V, ∀ s ∈ Ico 0 (T + ε), ∀ σ : ℝ → (ι → ℝ),
        ContinuousOn σ (Icc 0 s) → (∀ r ∈ Icc 0 s, σ r ∈ U) →
        (∀ r ∈ Icc 0 s, HasDerivWithinAt σ (v (σ r)) (Icc 0 s) r) →
        σ 0 = x → EqOn σ (fun r ↦ Φ (x, r)) (Icc 0 s)) := by
  let S : Set (Icc 0 T) := {τ | ∃ V : Set (ι → ℝ), ∃ ε > 0, ∃ Φ : (ι → ℝ) × ℝ → (ι → ℝ),
    IsOpen V ∧ γ 0 ∈ V ∧ V ⊆ U ∧
    AnalyticOnNhd ℝ Φ (V ×ˢ Ioo (-ε) ((τ : ℝ) + ε)) ∧
    (∀ x ∈ V, Φ (x, 0) = x) ∧
    (∀ x ∈ V, ∀ t ∈ Ioo (-ε) ((τ : ℝ) + ε),
      Φ (x, t) ∈ U ∧ HasDerivAt (fun s ↦ Φ (x, s)) (v (Φ (x, t))) t)}
  have h0_mem : (⟨0, left_mem_Icc.mpr hT⟩ : Icc 0 T) ∈ S := by
    obtain ⟨V, δ, hδ, Φ, hVo, h0V, hVU, hΦan, hΦ0, hΦode⟩ :=
      exists_local_analyticFlow hU hv (hγ_mem 0 ⟨le_rfl, hT⟩)
    exact ⟨V, δ, hδ, Φ, hVo, h0V, hVU, by simpa using hΦan, hΦ0, by simpa using hΦode⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro τ ⟨V, ε, hε, Φ, hVo, h0V, hVU, hΦan, hΦ0, hΦode⟩
    filter_upwards [Metric.ball_mem_nhds τ (half_pos hε)] with τ' hτ'
    have hdist : |(τ' : ℝ) - (τ : ℝ)| < ε / 2 := by
      simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hτ'
    have hsub : Ioo (-(ε / 2)) ((τ' : ℝ) + ε / 2) ⊆ Ioo (-ε) ((τ : ℝ) + ε) := fun t ht ↦
      ⟨by linarith [ht.1, hε], by linarith [ht.2, (abs_lt.mp hdist).2]⟩
    exact ⟨V, ε / 2, half_pos hε, Φ, hVo, h0V, hVU,
      hΦan.mono (prod_mono_right hsub), hΦ0, fun x hx t ht ↦ hΦode x hx t (hsub ht)⟩
  have hS_closed : IsClosed S := by
    apply isClosed_of_closure_subset
    intro τ hτ_cl
    obtain ⟨V_loc, δ, hδ, Ψ, hVloc_o, hγτ_mem, _, hΨan, hΨ0, hΨode⟩ :=
      exists_local_analyticFlow hU hv (hγ_mem τ τ.property)
    have hγ_sub : Continuous (fun s : Icc 0 T ↦ γ s) := hγ_cont.domRestrict
    have hnhds : {u : Icc 0 T | γ u ∈ V_loc ∧ |(u : ℝ) - (τ : ℝ)| < δ / 2} ∈ 𝓝 τ := by
      have h1 : {u : Icc 0 T | γ u ∈ V_loc} ∈ 𝓝 τ :=
        hγ_sub.continuousAt.preimage_mem_nhds (hVloc_o.mem_nhds hγτ_mem)
      filter_upwards [h1, Metric.ball_mem_nhds τ (half_pos hδ)] with u hu₁ hu₂
      exact ⟨hu₁, by simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hu₂⟩
    obtain ⟨u, ⟨huV_loc, hudist⟩, V₁, ε₁, hε₁, Φ₁, hV₁o, h0V₁, hV₁U, hΦ₁an, hΦ₁0, hΦ₁ode⟩ :=
      (mem_closure_iff_nhds.mp hτ_cl) _ hnhds
    have hu_nonneg : 0 ≤ (u : ℝ) := u.property.1
    have hΦ₁_γu : Φ₁ (γ 0, u) = γ u := by
      have hsub_u : Icc (0 : ℝ) u ⊆ Icc 0 T := Icc_subset_Icc_right u.property.2
      exact (eq_analyticFlow_of_ode_on_uIcc hv (hΦ₁ode (γ 0) h0V₁)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by simpa [min_eq_left hu_nonneg, max_eq_right hu_nonneg] using hγ_cont.mono hsub_u)
        (by simpa [min_eq_left hu_nonneg, max_eq_right hu_nonneg] using
          fun r hr ↦ (hγ_ode r (hsub_u hr)).mono hsub_u)
        (hΦ₁0 (γ 0) h0V₁).symm).symm
    exact exists_glued_analyticFlow_tube hv hu_nonneg hε₁ hV₁o h0V₁ hV₁U hΦ₁an hΦ₁0 hΦ₁ode
      hδ hVloc_o (hΦ₁_γu ▸ huV_loc) hudist hΨan hΨ0 hΨode
  have : PreconnectedSpace (Icc 0 T) := Subtype.preconnectedSpace isPreconnected_Icc
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨_, h0_mem⟩
  have hT_mem : (⟨T, right_mem_Icc.mpr hT⟩ : Icc 0 T) ∈ S := by rw [hS_univ]; trivial
  obtain ⟨V, ε, hε, Φ, hVo, h0V, hVU, hΦan, hΦ0, hΦode⟩ := hT_mem
  have huniq : ∀ x ∈ V, ∀ s ∈ Ico 0 (T + ε), ∀ σ : ℝ → (ι → ℝ),
      ContinuousOn σ (Icc 0 s) → (∀ r ∈ Icc 0 s, σ r ∈ U) →
      (∀ r ∈ Icc 0 s, HasDerivWithinAt σ (v (σ r)) (Icc 0 s) r) →
      σ 0 = x → EqOn σ (fun r ↦ Φ (x, r)) (Icc 0 s) := by
    intro x hx s hs σ hσ_cont _ hσ_ode hσ0 r hr
    have hr_sub : Icc 0 r ⊆ Icc 0 s := Icc_subset_Icc_right hr.2
    exact eq_analyticFlow_of_ode_on_uIcc hv (hΦode x hx)
      ⟨by linarith, by linarith⟩ ⟨by linarith [hr.1], lt_of_le_of_lt hr.2 hs.2⟩
      (by simpa [min_eq_left hr.1, max_eq_right hr.1] using hσ_cont.mono hr_sub)
      (by simpa [min_eq_left hr.1, max_eq_right hr.1] using
        fun w hw ↦ (hσ_ode w (hr_sub hw)).mono hr_sub)
      (hσ0.trans (hΦ0 x hx).symm)
  have hγ_eq : EqOn (fun t ↦ Φ (γ 0, t)) γ (Icc 0 T) :=
    (huniq (γ 0) h0V T ⟨hT, by linarith⟩ γ hγ_cont hγ_mem hγ_ode rfl).symm
  exact ⟨V, ε, hε, Φ, hVo, h0V, hVU, hΦan, hΦ0, hγ_eq, hΦode, huniq⟩

/-- **Terminal-time neighborhood real-analytic flow along a compact trajectory `[0, T]`**: if `γ`
solves `γ'(t) = v (γ t)` on `Icc 0 T` (`0 ≤ T`) inside an open set `U : Set (ι → ℝ)` on which `v`
is real-analytic, there exist an open neighborhood `V ⊆ U` of `γ 0`, `ε > 0`, and a map
`Φ : (ι → ℝ) × ℝ → (ι → ℝ)` jointly real-analytic on `V ×ˢ Ioo (T - ε) (T + ε)` such that
`Φ (γ 0, T) = γ T`, `Φ` solves `x' = v(x)` in `U` on `V ×ˢ Ioo (T - ε) (T + ε)`, every `x ∈ V`
admits a trajectory `η` on `Icc 0 (T + ε / 2)` in `U` agreeing with `Φ (x, ·)`, and every
trajectory `σ` on `Icc 0 s` (`s ∈ Ioo (T - ε) (T + ε)`, `0 ≤ s`) in `U` starting at `x ∈ V`
satisfies `σ s = Φ (x, s)`. -/
theorem exists_analyticFlow_nhds_of_trajectory_Icc {U : Set (ι → ℝ)} (hU : IsOpen U)
    {v : (ι → ℝ) → (ι → ℝ)} (hv : AnalyticOnNhd ℝ v U) {T : ℝ} (hT : 0 ≤ T)
    {γ : ℝ → (ι → ℝ)} (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hγ_mem : ∀ t ∈ Icc 0 T, γ t ∈ U)
    (hγ_ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (v (γ t)) (Icc 0 T) t) :
    ∃ V : Set (ι → ℝ), ∃ ε > 0, ∃ Φ : (ι → ℝ) × ℝ → (ι → ℝ),
      IsOpen V ∧ γ 0 ∈ V ∧ V ⊆ U ∧
      AnalyticOnNhd ℝ Φ (V ×ˢ Ioo (T - ε) (T + ε)) ∧
      Φ (γ 0, T) = γ T ∧
      (∀ x ∈ V, ∀ t ∈ Ioo (T - ε) (T + ε),
        Φ (x, t) ∈ U ∧ HasDerivAt (fun s ↦ Φ (x, s)) (v (Φ (x, t))) t) ∧
      (∀ x ∈ V, ∃ η : ℝ → (ι → ℝ),
        η 0 = x ∧ ContinuousOn η (Icc 0 (T + ε / 2)) ∧
        (∀ s ∈ Icc 0 (T + ε / 2),
          η s ∈ U ∧ HasDerivWithinAt η (v (η s)) (Icc 0 (T + ε / 2)) s) ∧
        ∀ s ∈ Ioo (T - ε) (T + ε) ∩ Icc 0 (T + ε / 2), η s = Φ (x, s)) ∧
      (∀ x ∈ V, ∀ s ∈ Ioo (T - ε) (T + ε), 0 ≤ s → ∀ σ : ℝ → (ι → ℝ),
        ContinuousOn σ (Icc 0 s) → (∀ r ∈ Icc 0 s, σ r ∈ U) →
        (∀ r ∈ Icc 0 s, HasDerivWithinAt σ (v (σ r)) (Icc 0 s) r) →
        σ 0 = x → σ s = Φ (x, s)) := by
  obtain ⟨V, ε, hε, Φ, hVo, h0V, hVU, hΦan, hΦ0, hγ_eq, hΦode, huniq⟩ :=
    exists_analyticFlow_tube_of_trajectory_Icc hU hv hT hγ_cont hγ_mem hγ_ode
  have hsub : Ioo (T - ε) (T + ε) ⊆ Ioo (-ε) (T + ε) := fun t ht ↦ ⟨by linarith [ht.1, hT], ht.2⟩
  refine ⟨V, ε, hε, Φ, hVo, h0V, hVU, hΦan.mono (prod_mono_right hsub),
    hγ_eq ⟨hT, le_rfl⟩, fun x hx t ht ↦ hΦode x hx t (hsub ht),
    fun x hx ↦ ⟨fun s ↦ Φ (x, s), hΦ0 x hx, ?_, ?_, fun _ _ ↦ rfl⟩,
    fun x hx s hs hs0 σ hσc hσm hσo hσ0 ↦
      huniq x hx s ⟨hs0, hs.2⟩ σ hσc hσm hσo hσ0 ⟨hs0, le_rfl⟩⟩
  · intro s hs
    exact (hΦode x hx s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.continuousAt.continuousWithinAt
  · intro s hs
    have hd := hΦode x hx s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨hd.1, hd.2.hasDerivWithinAt⟩

end TrajectoryPropagation

/-! ### 3. Global Forward Semiflows and Global Two-Sided Flows -/

section GlobalSemiflowAndFlow

variable {ι : Type} [Fintype ι]

/-- **Joint real-analyticity of a global forward semiflow**: if `v` is real-analytic on an open set
`U : Set (ι → ℝ)` and `Φ : ℝ → (ι → ℝ) → (ι → ℝ)` solves `s ↦ Φ s x` on `Ici 0` inside `U` with
`Φ 0 x = x` for every `x ∈ U`, then `(x, t) ↦ Φ t x` is jointly real-analytic on `U ×ˢ Ioi 0`. -/
theorem analyticOnNhd_semiflow_of_analyticOnNhd {U : Set (ι → ℝ)} (hU : IsOpen U)
    {v : (ι → ℝ) → (ι → ℝ)} (hv : AnalyticOnNhd ℝ v U) {Φ : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hΦ_zero : ∀ x ∈ U, Φ 0 x = x)
    (hΦ_cont : ∀ x ∈ U, ContinuousOn (fun t ↦ Φ t x) (Ici 0))
    (hΦ_ode : ∀ x ∈ U, ∀ t ≥ 0,
      Φ t x ∈ U ∧ HasDerivWithinAt (fun s ↦ Φ s x) (v (Φ t x)) (Ici 0) t) :
    AnalyticOnNhd ℝ (fun p : (ι → ℝ) × ℝ ↦ Φ p.2 p.1) (U ×ˢ Ioi 0) := by
  rintro ⟨x₀, T⟩ ⟨hx₀, hT : 0 < T⟩
  obtain ⟨V, ε, hε, Ψ, hVo, h0V, hVU, hΨan, _, _, _, huniq⟩ :=
    exists_analyticFlow_nhds_of_trajectory_Icc hU hv hT.le
      ((hΦ_cont x₀ hx₀).mono Icc_subset_Ici_self)
      (fun t ht ↦ (hΦ_ode x₀ hx₀ t ht.1).1)
      (fun t ht ↦ (hΦ_ode x₀ hx₀ t ht.1).2.mono Icc_subset_Ici_self)
  rw [hΦ_zero x₀ hx₀] at h0V
  let ε' : ℝ := min ε T
  have hε' : 0 < ε' := lt_min hε hT
  have hsub : Ioo (T - ε') (T + ε') ⊆ Ioo (T - ε) (T + ε) := fun s hs ↦
    ⟨by linarith [hs.1, min_le_left ε T], by linarith [hs.2, min_le_left ε T]⟩
  have hev : (fun p : (ι → ℝ) × ℝ ↦ Φ p.2 p.1) =ᶠ[𝓝 (x₀, T)] Ψ := by
    filter_upwards [(hVo.prod isOpen_Ioo).mem_nhds
      ⟨h0V, (⟨by linarith, by linarith⟩ : T ∈ Ioo (T - ε') (T + ε'))⟩] with p hp
    have hs_nonneg : 0 ≤ p.2 := by linarith [hp.2.1, min_le_right ε T]
    exact huniq p.1 hp.1 p.2 (hsub hp.2) hs_nonneg (fun r ↦ Φ r p.1)
      ((hΦ_cont p.1 (hVU hp.1)).mono Icc_subset_Ici_self)
      (fun r hr ↦ (hΦ_ode p.1 (hVU hp.1) r hr.1).1)
      (fun r hr ↦ (hΦ_ode p.1 (hVU hp.1) r hr.1).2.mono Icc_subset_Ici_self)
      (hΦ_zero p.1 (hVU hp.1))
  exact (hΨan (x₀, T) ⟨h0V, by linarith, by linarith⟩).congr hev.symm

/-- For any global forward semiflow `Φ` of a real-analytic vector field `v` on an open set `U`,
every positive-time map `Φ t` (`t > 0`) is real-analytic on `U`. -/
theorem analyticOnNhd_semiflow_apply_of_analyticOnNhd {U : Set (ι → ℝ)} (hU : IsOpen U)
    {v : (ι → ℝ) → (ι → ℝ)} (hv : AnalyticOnNhd ℝ v U) {Φ : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hΦ_zero : ∀ x ∈ U, Φ 0 x = x)
    (hΦ_cont : ∀ x ∈ U, ContinuousOn (fun t ↦ Φ t x) (Ici 0))
    (hΦ_ode : ∀ x ∈ U, ∀ t ≥ 0,
      Φ t x ∈ U ∧ HasDerivWithinAt (fun s ↦ Φ s x) (v (Φ t x)) (Ici 0) t)
    {t : ℝ} (ht : 0 < t) :
    AnalyticOnNhd ℝ (Φ t) U := fun x hx ↦ by
  have hpair : AnalyticAt ℝ (fun y : ι → ℝ ↦ (y, t)) x := analyticAt_id.prod analyticAt_const
  exact ((analyticOnNhd_semiflow_of_analyticOnNhd hU hv hΦ_zero hΦ_cont hΦ_ode
    (x, t) ⟨hx, ht⟩).comp_of_eq hpair rfl).congr (Eventually.of_forall fun _ ↦ rfl)

private lemma analyticAt_flow_nonneg_of_analyticOnNhd {U : Set (ι → ℝ)} (hU : IsOpen U)
    {v : (ι → ℝ) → (ι → ℝ)} (hv : AnalyticOnNhd ℝ v U) {Φ : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hΦ_zero : ∀ x ∈ U, Φ 0 x = x)
    (hΦ_ode : ∀ x ∈ U, ∀ t : ℝ, Φ t x ∈ U ∧ HasDerivAt (fun s ↦ Φ s x) (v (Φ t x)) t)
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ U) {T : ℝ} (hT : 0 ≤ T) :
    AnalyticAt ℝ (fun p : (ι → ℝ) × ℝ ↦ Φ p.2 p.1) (x₀, T) := by
  obtain ⟨V, ε, hε, Ψ, hVo, h0V, hVU, hΨan, hΨ0, _, hΨode, _⟩ :=
    exists_analyticFlow_tube_of_trajectory_Icc hU hv hT
      (fun t _ ↦ (hΦ_ode x₀ hx₀ t).2.continuousAt.continuousWithinAt)
      (fun t _ ↦ (hΦ_ode x₀ hx₀ t).1)
      (fun t _ ↦ (hΦ_ode x₀ hx₀ t).2.hasDerivWithinAt)
  rw [hΦ_zero x₀ hx₀] at h0V
  have hev : (fun p : (ι → ℝ) × ℝ ↦ Φ p.2 p.1) =ᶠ[𝓝 (x₀, T)] Ψ := by
    filter_upwards [(hVo.prod isOpen_Ioo).mem_nhds
      ⟨h0V, (⟨by linarith, by linarith⟩ : T ∈ Ioo (-ε) (T + ε))⟩] with p hp
    exact eq_analyticFlow_of_ode_on_uIcc hv (hΨode p.1 hp.1)
      ⟨by linarith, by linarith⟩ hp.2
      (fun r _ ↦ (hΦ_ode p.1 (hVU hp.1) r).2.continuousAt.continuousWithinAt)
      (fun r _ ↦ (hΦ_ode p.1 (hVU hp.1) r).2.hasDerivWithinAt)
      ((hΦ_zero p.1 (hVU hp.1)).trans (hΨ0 p.1 hp.1).symm)
  exact (hΨan (x₀, T) ⟨h0V, by linarith, by linarith⟩).congr hev.symm

/-- **Joint real-analyticity of a global two-sided flow**: if `v` is real-analytic on an open set
`U : Set (ι → ℝ)` and `Φ : ℝ → (ι → ℝ) → (ι → ℝ)` solves `s ↦ Φ s x` for all `t : ℝ` inside `U`
with `Φ 0 x = x` for every `x ∈ U`, then `(x, t) ↦ Φ t x` is jointly real-analytic on
`U ×ˢ univ`. -/
theorem analyticOnNhd_flow_of_analyticOnNhd {U : Set (ι → ℝ)} (hU : IsOpen U)
    {v : (ι → ℝ) → (ι → ℝ)} (hv : AnalyticOnNhd ℝ v U) {Φ : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hΦ_zero : ∀ x ∈ U, Φ 0 x = x)
    (hΦ_ode : ∀ x ∈ U, ∀ t : ℝ, Φ t x ∈ U ∧ HasDerivAt (fun s ↦ Φ s x) (v (Φ t x)) t) :
    AnalyticOnNhd ℝ (fun p : (ι → ℝ) × ℝ ↦ Φ p.2 p.1) (U ×ˢ univ) := by
  rintro ⟨x₀, T⟩ ⟨hx₀, _⟩
  rcases le_or_gt 0 T with hT | hT
  · exact analyticAt_flow_nonneg_of_analyticOnNhd hU hv hΦ_zero hΦ_ode hx₀ hT
  · let Φ_rev : ℝ → (ι → ℝ) → (ι → ℝ) := fun t x ↦ Φ (-t) x
    have hrev_zero : ∀ x ∈ U, Φ_rev 0 x = x := fun x hx ↦ by simpa [Φ_rev] using hΦ_zero x hx
    have hrev_ode : ∀ x ∈ U, ∀ t : ℝ,
        Φ_rev t x ∈ U ∧ HasDerivAt (fun s ↦ Φ_rev s x) ((-v) (Φ_rev t x)) t := by
      intro x hx t
      have hd := hΦ_ode x hx (-t)
      exact ⟨hd.1, by simpa [Φ_rev, Function.comp_def] using hd.2.scomp t (hasDerivAt_neg t)⟩
    have han_rev := analyticAt_flow_nonneg_of_analyticOnNhd hU hv.neg hrev_zero hrev_ode
      hx₀ (neg_nonneg.mpr hT.le)
    have hinv : AnalyticAt ℝ (fun p : (ι → ℝ) × ℝ ↦ (p.1, -p.2)) (x₀, T) :=
      analyticAt_fst.prod analyticAt_snd.neg
    exact (han_rev.comp_of_eq hinv rfl).congr (Eventually.of_forall fun p ↦ by simp [Φ_rev])

/-- For any global two-sided flow `Φ` of a real-analytic vector field `v` on an open set `U`,
every time-`t` map `Φ t` (`t : ℝ`) is real-analytic on `U`. -/
theorem analyticOnNhd_flow_apply_of_analyticOnNhd {U : Set (ι → ℝ)} (hU : IsOpen U)
    {v : (ι → ℝ) → (ι → ℝ)} (hv : AnalyticOnNhd ℝ v U) {Φ : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hΦ_zero : ∀ x ∈ U, Φ 0 x = x)
    (hΦ_ode : ∀ x ∈ U, ∀ t : ℝ, Φ t x ∈ U ∧ HasDerivAt (fun s ↦ Φ s x) (v (Φ t x)) t)
    (t : ℝ) :
    AnalyticOnNhd ℝ (Φ t) U := fun x hx ↦ by
  have hpair : AnalyticAt ℝ (fun y : ι → ℝ ↦ (y, t)) x := analyticAt_id.prod analyticAt_const
  exact ((analyticOnNhd_flow_of_analyticOnNhd hU hv hΦ_zero hΦ_ode
    (x, t) ⟨hx, trivial⟩).comp_of_eq hpair rfl).congr (Eventually.of_forall fun _ ↦ rfl)

end GlobalSemiflowAndFlow

/-! ### 4. Planar Nonlinear Positive Witness and `C¹` Sharpness Counterexample -/

section Witnesses

/-- **Coupled nonlinear planar positive witness on `Fin 2 → ℝ`**: the polynomial vector field
`v (x₀, x₁) = (-x₀, -x₁ + x₀²)` is real-analytic on `univ` and its global two-sided flow
`Φ t (x₀, x₁) = (exp (-t) * x₀, exp (-t) * x₁ + (exp (-t) - exp (-2 * t)) * x₀²)` satisfies all
hypotheses of `analyticOnNhd_flow_of_analyticOnNhd`, certifying joint real-analyticity on
`univ ×ˢ univ`. -/
theorem analyticOnNhd_coupledQuadraticFlow_finTwo_witness :
    let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![-(x 0), -(x 1) + (x 0) ^ 2]
    let Φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t x ↦
      ![Real.exp (-t) * x 0,
        Real.exp (-t) * x 1 + (Real.exp (-t) - Real.exp (-2 * t)) * (x 0) ^ 2]
    AnalyticOnNhd ℝ v univ ∧
      (∀ x : Fin 2 → ℝ, Φ 0 x = x) ∧
      (∀ x : Fin 2 → ℝ, ∀ t : ℝ, HasDerivAt (fun s ↦ Φ s x) (v (Φ t x)) t) ∧
      AnalyticOnNhd ℝ (fun p : (Fin 2 → ℝ) × ℝ ↦ Φ p.2 p.1) (univ ×ˢ univ) := by
  intro v Φ
  have hv_an : AnalyticOnNhd ℝ v univ := by
    rw [analyticOnNhd_pi_iff]
    refine Fin.forall_fin_two.mpr ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · exact (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).analyticAt x).neg).congr
        (Eventually.of_forall fun y ↦ by simp)
    · have hp0 := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).analyticAt x
      have hp1 := (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).analyticAt x
      exact (hp1.neg.add (hp0.smul hp0)).congr
        (Eventually.of_forall fun y ↦ by simp [sq])
  have hΦ0 : ∀ x : Fin 2 → ℝ, Φ 0 x = x := fun x ↦ by
    ext i; fin_cases i <;> simp [Φ]
  have hΦ_ode : ∀ x : Fin 2 → ℝ, ∀ t : ℝ, HasDerivAt (fun s ↦ Φ s x) (v (Φ t x)) t := by
    intro x t
    rw [hasDerivAt_pi]
    have hexp₁ : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((hasDerivAt_neg t).exp).congr_deriv (by ring)
    have hexp₂ : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      exact hlin.exp.congr_deriv (by ring)
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simpa [Φ, v, neg_mul] using hexp₁.mul_const (x 0)
    · have hd := (hexp₁.mul_const (x 1)).add ((hexp₁.sub hexp₂).mul_const ((x 0) ^ 2))
      refine hd.congr_deriv ?_
      simp only [Φ, v, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, ← Real.exp_natCast_mul]
      have h2t : ((2 : ℕ) : ℝ) * -t = -2 * t := by norm_num
      rw [h2t]; ring
  exact ⟨hv_an, hΦ0, hΦ_ode,
    analyticOnNhd_flow_of_analyticOnNhd isOpen_univ hv_an (fun x _ ↦ hΦ0 x)
      (fun x _ t ↦ ⟨trivial, hΦ_ode x t⟩)⟩

private lemma hasDerivAt_mul_abs (r : ℝ) : HasDerivAt (fun s : ℝ ↦ s * |s|) (2 * |r|) r := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · have hev : (fun s : ℝ ↦ s * |s|) =ᶠ[𝓝 r] fun s : ℝ ↦ s * -s := by
      filter_upwards [Iio_mem_nhds hneg] with s hs
      rw [abs_of_neg hs]
    have hd := (hasDerivAt_id r).mul (hasDerivAt_neg r)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [id]; rw [abs_of_neg hneg]; ring
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with h hh
    have hlt : |h| < ε := by simpa [Real.dist_eq] using Metric.mem_ball.mp hh
    simp only [zero_add, mul_zero, sub_zero, abs_zero, smul_zero, Real.norm_eq_abs]
    rw [abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right hlt.le (abs_nonneg h)
  · have hev : (fun s : ℝ ↦ s * |s|) =ᶠ[𝓝 r] fun s : ℝ ↦ s * s := by
      filter_upwards [Ioi_mem_nhds hpos] with s hs
      rw [abs_of_pos hs]
    have hd := (hasDerivAt_id r).mul (hasDerivAt_id r)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [id]; rw [abs_of_pos hpos]; ring

/-- **Sharpness counterexample on `Fin 1 → ℝ`**: clamping `r ↦ r * |r|` via the primitive
`g r = ∫ s in 0..r, 2 * min |s| 1` produces a globally `2`-Lipschitz `C¹` vector field
`v : (Fin 1 → ℝ) → (Fin 1 → ℝ)` whose global two-sided flow `Φ : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ)`
satisfies `Φ 0 x = x` and `HasDerivAt (fun s ↦ Φ s x) (v (Φ t x)) t` everywhere, yet
`(x, t) ↦ Φ t x` is **not** `AnalyticAt ℝ` at `(0, -1 / 2)`. -/
theorem exists_contDiff_globalFlow_not_analyticAt_finOne_witness :
    ∃ (v : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (Φ : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ)),
      ContDiff ℝ 1 v ∧
      (∀ x : Fin 1 → ℝ, |x 0| ≤ 1 → v x 0 = x 0 * |x 0|) ∧
      (∀ x : Fin 1 → ℝ, Φ 0 x = x) ∧
      (∀ x : Fin 1 → ℝ, ∀ t : ℝ, HasDerivAt (fun s ↦ Φ s x) (v (Φ t x)) t) ∧
      ¬ AnalyticAt ℝ (fun p : (Fin 1 → ℝ) × ℝ ↦ Φ p.2 p.1) (0, -1 / 2) := by
  let g : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, 2 * min |s| 1
  have hg_integrand_cont : Continuous (fun s : ℝ ↦ 2 * min |s| 1) := by fun_prop
  have hg_deriv : ∀ r : ℝ, HasDerivAt g (2 * min |r| 1) r := fun r ↦
    (hg_integrand_cont.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hg_c1 : ContDiff ℝ 1 g :=
    contDiff_one_iff_deriv.mpr ⟨fun r ↦ (hg_deriv r).differentiableAt, by
      have hfun : deriv g = fun r : ℝ ↦ 2 * min |r| 1 := funext fun r ↦ (hg_deriv r).deriv
      rw [hfun]; exact hg_integrand_cont⟩
  have hg_lip : LipschitzWith 2 g := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun r ↦ (hg_deriv r).differentiableAt) fun r ↦ ?_
    rw [(hg_deriv r).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg zero_le_two (le_min (abs_nonneg r) zero_le_one))]
    exact_mod_cast mul_le_of_le_one_right zero_le_two (min_le_right |r| 1)
  have hg_eq : ∀ r : ℝ, |r| ≤ 1 → g r = r * |r| := by
    intro r hr
    have hcongr : ∫ s in (0 : ℝ)..r, 2 * min |s| 1 = ∫ s in (0 : ℝ)..r, 2 * |s| := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_abs : |s| ≤ 1 :=
        abs_le.mpr (uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ (abs_le.mp hr) hs)
      rw [min_eq_left hs_abs]
    dsimp only [g]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_mul_abs s)
      ((continuous_const.mul continuous_abs).intervalIntegrable _ _)]
    ring
  let v : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ g (x 0)
  have hv_c1 : ContDiff ℝ 1 v :=
    contDiff_pi.mpr fun _ ↦ hg_c1.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)
  have hv_lip : LipschitzWith 2 v := fun x y ↦ by
    simp only [edist_pi_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, v]
    exact hg_lip (x 0) (y 0)
  let Φ : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun t x ↦ ODE.globalSolution v hv_lip x t
  refine ⟨v, Φ, hv_c1, fun x hx ↦ hg_eq (x 0) hx, fun x ↦ ODE.globalSolution_zero v hv_lip x,
    fun x t ↦ ODE.hasDerivAt_globalSolution v hv_lip x t, ?_⟩
  have hΦ_val : ∀ c : ℝ, |c| < 1 → Φ (-1 / 2) (fun _ ↦ c) 0 = c / (1 + |c| / 2) := by
    intro c hc
    let u : ℝ → (Fin 1 → ℝ) := fun s _ ↦ c / (1 + s * |c|)
    have hden_pos : ∀ s ∈ Icc (0 : ℝ) (1 / 2), 0 < 1 + s * |c| := fun s hs ↦ by
      nlinarith [hs.1, abs_nonneg c]
    have hu_ode : ∀ s ∈ Icc (0 : ℝ) (1 / 2),
        HasDerivWithinAt u ((-v) (u s)) (Icc 0 (1 / 2)) s := by
      intro s hs
      rw [hasDerivWithinAt_pi]
      intro _
      have hden : HasDerivAt (fun r : ℝ ↦ 1 + r * |c|) |c| s := by
        simpa using ((hasDerivAt_id s).mul_const |c|).const_add 1
      have hq := (hasDerivAt_const s c).div hden (hden_pos s hs).ne'
      have hu_le : |c / (1 + s * |c|)| ≤ 1 := by
        rw [abs_div, abs_of_pos (hden_pos s hs)]
        exact (div_le_self (abs_nonneg c) (by nlinarith [hs.1, abs_nonneg c])).trans hc.le
      refine hq.hasDerivWithinAt.congr_deriv ?_
      simp only [Pi.neg_apply, v, u, hg_eq _ hu_le, zero_mul, zero_sub, abs_div,
        abs_of_pos (hden_pos s hs)]
      have hne : 1 + s * |c| ≠ 0 := (hden_pos s hs).ne'
      field_simp [hne]
    have hrev_ode : ∀ s ∈ Icc (0 : ℝ) (1 / 2),
        HasDerivWithinAt (fun r ↦ Φ (-r) (fun _ ↦ c))
          ((-v) (Φ (-s) (fun _ ↦ c))) (Icc 0 (1 / 2)) s := fun s _ ↦ by
      have hd := ODE.hasDerivAt_globalSolution v hv_lip (fun _ ↦ c) (-s)
      simpa [Φ, Function.comp_def] using (hd.scomp s (hasDerivAt_neg s)).hasDerivWithinAt
    have hneg_lip : LipschitzWith 2 (-v) := fun x y ↦ by simpa [edist_neg_neg] using hv_lip x y
    have heq := ODE_solution_unique (v := fun _ ↦ -v) (K := 2) (a := 0) (b := 1 / 2)
      (fun _ ↦ hneg_lip)
      (fun s hs ↦ (hu_ode s hs).continuousWithinAt)
      (fun s hs ↦ (hu_ode s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hs.1, hs.2⟩))
      (fun s hs ↦ (hrev_ode s hs).continuousWithinAt)
      (fun s hs ↦ (hrev_ode s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hs.1, hs.2⟩))
      (by ext _; simp [u, Φ, ODE.globalSolution_zero])
    have hhalf := congrArg (fun z : Fin 1 → ℝ ↦ z 0) (heq ⟨by norm_num, le_rfl⟩)
    simpa [u, div_eq_mul_inv, mul_comm] using hhalf.symm
  intro han
  let f : ℝ → ℝ := fun c ↦ Φ (-1 / 2) (fun _ ↦ c) 0
  let embed1 : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hf_an : AnalyticAt ℝ f 0 := by
    have hslice : AnalyticAt ℝ (fun c : ℝ ↦ (embed1 c, (-1 / 2 : ℝ))) 0 :=
      (embed1.analyticAt 0).prod analyticAt_const
    have hcomp := han.comp_of_eq hslice (by ext i <;> simp [embed1])
    exact ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).analyticAt _).comp hcomp
  let hpos_fn : ℝ → ℝ := fun c ↦ c / (1 + c / 2)
  have hhpos_an : AnalyticAt ℝ hpos_fn 0 :=
    analyticAt_id.div (analyticAt_const.add (analyticAt_id.div analyticAt_const (by norm_num)))
      (by norm_num)
  have hfreq : ∃ᶠ c in 𝓝[≠] (0 : ℝ), f c = hpos_fn c := by
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    have hev_gt : ∀ᶠ c in 𝓝[>] (0 : ℝ), f c = hpos_fn c :=
      Filter.mem_of_superset hmem fun c hc ↦ by
        change Φ (-1 / 2) (fun _ ↦ c) 0 = c / (1 + c / 2)
        rw [hΦ_val c (abs_lt.mpr ⟨by linarith [hc.1], hc.2⟩), abs_of_pos hc.1]
    exact hev_gt.frequently.filter_mono (nhdsWithin_mono 0 fun c (hc : 0 < c) ↦ hc.ne')
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hf_an.frequently_eq_iff_eventually_eq hhpos_an).mp hfreq)
  let c₀ : ℝ := -(min (r / 2) (1 / 2))
  have hc₀_neg : c₀ < 0 := neg_lt_zero.mpr (lt_min (half_pos hr) (by norm_num))
  have hc₀_dist : dist c₀ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_neg hc₀_neg]
    dsimp [c₀]; rw [neg_neg]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hc₀_abs : |c₀| < 1 := by
    rw [abs_of_neg hc₀_neg]; dsimp [c₀]; rw [neg_neg]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have heval := hball hc₀_dist
  dsimp only [f, hpos_fn] at heval
  rw [hΦ_val c₀ hc₀_abs, abs_of_neg hc₀_neg] at heval
  have hden₁ : 1 + -c₀ / 2 ≠ 0 := by linarith
  have hden₂ : 1 + c₀ / 2 ≠ 0 := by linarith [(abs_lt.mp hc₀_abs).1]
  have hmul : c₀ * (1 + c₀ / 2) = c₀ * (1 + -c₀ / 2) := (div_eq_div_iff hden₁ hden₂).mp heval
  have hc₀_zero : 1 + c₀ / 2 = 1 + -c₀ / 2 := mul_left_cancel₀ hc₀_neg.ne hmul
  linarith

end Witnesses

end ODE
