/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.Analysis.ODE.PlanarNormalForm.ReturnMap

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Planar Poincaré–Andronov–Hopf Bifurcation and Floquet Stability Exchange

General-coordinate planar Poincaré–Andronov–Hopf periodic-orbit bifurcation theorem and Floquet
stability exchange under standard Lean axioms (Guckenheimer–Holmes, *Nonlinear Oscillations,
Dynamical Systems, and Bifurcations of Vector Fields*; Marsden–McCracken, *The Hopf Bifurcation
and Its Applications*; Kuznetsov, *Elements of Applied Bifurcation Theory*).

## Main declarations
* `ODE.firstLyapunovKuznetsov_neg_iff`, `ODE.firstLyapunovKuznetsov_pos_iff`,
  `ODE.integral_trace_canonicalHopf_return_branch`, `ODE.exists_planar_hopf_bifurcation`,
  `ODE.supercritical_and_subcritical_hopf_family_witness`, `ODE.linear_center_hopf_sharpness`.

## References

* Peter Ashwin, Claire Postlethwaite, Jan Sieber, *Local interaction of two systems with
  saddle-node bifurcations: mutualistic and mixed cases*, arXiv:2605.03557 (2026) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped Matrix.Norms.Operator NNReal

namespace ODE

/-! ### 1. Scaled Lyapunov Sign Bridges and Canonical Floquet Trace Asymptotics -/

/-- For `0 < ω`, `ODE.firstLyapunovKuznetsov < 0` iff `ODE.firstLyapunovGH < 0`. -/
@[simp] theorem firstLyapunovKuznetsov_neg_iff (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ) (J :
    Matrix (Fin 2) (Fin 2) ℝ) {ω : ℝ} (hω : 0 < ω) : firstLyapunovKuznetsov f p₀ e₁ J ω < 0 ↔
    firstLyapunovGH f p₀ e₁ J ω < 0 := by
  rw [firstLyapunovKuznetsov_def]; constructor <;> intro h <;> nlinarith

/-- For `0 < ω`, `0 < ODE.firstLyapunovKuznetsov` iff `0 < ODE.firstLyapunovGH`. -/
@[simp] theorem firstLyapunovKuznetsov_pos_iff (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ) (J :
    Matrix (Fin 2) (Fin 2) ℝ) {ω : ℝ} (hω : 0 < ω) : 0 < firstLyapunovKuznetsov f p₀ e₁ J ω ↔ 0 <
    firstLyapunovGH f p₀ e₁ J ω := by
  rw [firstLyapunovKuznetsov_def, mul_pos_iff_of_pos_left (by positivity : 0 < 2 * ω)]

private def trCLM0 : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0)) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (0, 1))

private lemma decomp_prod (u : ℝ × ℝ) :
    u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp

private lemma jet_std {f : ℝ × ℝ → ℝ × ℝ} {ω : ℝ} (hω : 0 < ω) (j k : ℕ) : (hopfJetFst f (0, 0)
    (1, 0) (stdHopfMatrix ω) ω j k, hopfJetSnd f (0, 0) (1, 0) (stdHopfMatrix ω) ω j k) =
    iteratedFDeriv ℝ (j + k) f (0, 0) fun i : Fin (j + k) ↦ if (i : ℕ) < j then (1, 0) else (0,
    1) := by
  have he2 : hopfBasisSecond (stdHopfMatrix ω) ω (1, 0) = (0, 1) := by
    ext <;> simp [hopfBasisSecond_apply, inv_mul_cancel₀ hω.ne']
  have hdet : hopfBasisDet (stdHopfMatrix ω) ω (1, 0) = 1 := by
    rw [hopfBasisDet_def, he2]; norm_num
  rw [hopfJetFst_def, hopfJetSnd_def, hopfCoordFst_def, hopfCoordSnd_def, he2, hdet]
  ext <;> simp

private lemma int_fourier2 (C₀ C₁ S₁ C₂ S₂ : ℝ) : ∫ u in (0 : ℝ)..1, (C₀ + C₁ * Real.cos (2 *
    Real.pi * u) + S₁ * Real.sin (2 * Real.pi * u) + C₂ * Real.cos (4 * Real.pi * u) + S₂ *
    Real.sin (4 * Real.pi * u)) = C₀ := by
  let F u := C₀ * u + C₁ / (2 * Real.pi) * Real.sin (2 * Real.pi * u) - S₁ / (2 * Real.pi) *
      Real.cos (2 * Real.pi * u) + C₂ / (4 * Real.pi) * Real.sin (4 * Real.pi * u) - S₂ / (4 *
      Real.pi) * Real.cos (4 * Real.pi * u)
  have hF (u : ℝ) : HasDerivAt F (C₀ + C₁ * Real.cos (2 * Real.pi * u) + S₁ * Real.sin (2 *
    Real.pi * u) + C₂ * Real.cos (4 * Real.pi * u) + S₂ * Real.sin (4 * Real.pi * u)) u :=
    ((((((hasDerivAt_id u).const_mul C₀).fun_add (((hasDerivAt_id u).const_mul (2 *
    Real.pi)).sin.const_mul _)).fun_sub (((hasDerivAt_id u).const_mul (2 *
    Real.pi)).cos.const_mul _)).fun_add (((hasDerivAt_id u).const_mul (4 *
    Real.pi)).sin.const_mul _)).fun_sub (((hasDerivAt_id u).const_mul (4 *
    Real.pi)).cos.const_mul _)).congr_deriv (by dsimp; field_simp [Real.pi_ne_zero]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF u)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  simp only [F, mul_one, mul_zero, show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.cos_add_two_pi, Real.sin_two_pi, Real.cos_two_pi,
    Real.sin_zero, Real.cos_zero]; ring

private lemma trace_jets {f : ℝ × ℝ → ℝ × ℝ} {ω : ℝ} (hf : ContDiffAt ℝ 3 f (0, 0)) (hω : 0 < ω)
    :
    let φ₀ : ℝ × ℝ → ℝ := fun z ↦ trCLM0 (fderiv ℝ f z)
    let jF := hopfJetFst f (0, 0) (1, 0) (stdHopfMatrix ω) ω
    let jG := hopfJetSnd f (0, 0) (1, 0) (stdHopfMatrix ω) ω
    (∀ w : ℝ × ℝ, fderiv ℝ φ₀ (0, 0) w = (jF 2 0 + jG 1 1) * w.1 + (jF 1 1 + jG 0 2) * w.2) ∧ (∀
    w : ℝ × ℝ, fderiv ℝ (fderiv ℝ φ₀) (0, 0) w w = (jF 3 0 + jG 2 1) * w.1 ^ 2 + 2 * (jF 2 1 + jG
    1 2) * w.1 * w.2 + (jF 1 2 + jG 0 3) * w.2 ^ 2) := by
  intro φ₀ jF jG; let e₁ : ℝ × ℝ := (1, 0); let e₂ : ℝ × ℝ := (0, 1)
  have hf3 (u v : Fin 3 → ℝ × ℝ) (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v :=
    funext fun i ↦ by fin_cases i <;> assumption
  refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · have hfd : fderiv ℝ φ₀ (0, 0) = trCLM0 ∘L fderiv ℝ (fderiv ℝ f) (0, 0) :=
      (trCLM0.hasFDerivAt.comp (0, 0) (hf.hasFDerivAt_fderiv (by norm_num))).fderiv
    let B := fderiv ℝ (fderiv ℝ f) (0, 0)
    have hsym : B e₂ e₁ = B e₁ e₂ := (hf.isSymmSndFDerivAt (by norm_num)).eq _ _
    have hj2 {j k : ℕ} (h : (jF j k, jG j k) = iteratedFDeriv ℝ 2 f (0, 0) fun i ↦ if (i : ℕ) < j
      then e₁ else e₂) : jF j k = (B (if 0 < j then e₁ else e₂) (if 1 < j then e₁ else e₂)).1 ∧
      jG j k = (B (if 0 < j then e₁ else e₂) (if 1 < j then e₁ else e₂)).2 := Prod.ext_iff.mp
      (h.trans (iteratedFDeriv_two_apply f (0, 0) _))
    change fderiv ℝ φ₀ (0, 0) w = _; rw [hfd, ContinuousLinearMap.comp_apply]
    change (B w e₁).1 + (B w e₂).2 = _; conv_lhs => rw [decomp_prod w]
    simp only [map_add, map_smul, add_apply, smul_apply, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, show ((1 : ℝ), (0 : ℝ)) = e₁ from rfl, show ((0
      : ℝ), (1 : ℝ)) = e₂ from rfl, hsym, (hj2 (jet_std hω 2 0)).1, (hj2 (jet_std hω 1 1)).1,
      (hj2 (jet_std hω 1 1)).2, (hj2 (jet_std hω 0 2)).2]; norm_num; ring
  · have htwo := iteratedFDeriv_two_apply (𝕜 := ℝ) φ₀ (0, 0) ![w, w]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at htwo; rw [← htwo]
    change iteratedFDeriv ℝ 2 (trCLM0 ∘ fderiv ℝ f) (0, 0) ![w, w] = _
    rw [trCLM0.iteratedFDeriv_comp_left (hf.fderiv_right (by norm_num)) le_rfl]
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_def, trCLM0,
      add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply]
    let C := iteratedFDeriv ℝ 3 f (0, 0)
    have h3 (d : ℝ × ℝ) : iteratedFDeriv ℝ 2 (fderiv ℝ f) (0, 0) ![w, w] d = C ![w, w, d] := by
      dsimp only [C]; symm; rw [iteratedFDeriv_succ_apply_right, show Fin.init ![w, w, d] = ![w,
        w] from funext fun i ↦ by fin_cases i <;> rfl]; rfl
    have hperm (u v z : ℝ × ℝ) (perm : Equiv.Perm (Fin 3)) : C (![u, v, z] ∘ perm) = C ![u, v, z]
      := ODE.ContDiffAt.iteratedFDeriv_comp_perm hf perm ![u, v, z]
    have hlin (d : ℝ × ℝ) : C ![w, w, d] = (w.1 ^ 2) • C ![e₁, e₁, d] + (2 * w.1 * w.2) • C ![e₁,
        e₂, d] + (w.2 ^ 2) • C ![e₂, e₂, d] := by
      have h0 (b : ℝ × ℝ) : C ![w, b, d] = w.1 • C ![e₁, b, d] + w.2 • C ![e₂, b, d] := by
        rw [hf3 ![w, b, d] (Function.update ![e₁, b, d] 0 (w.1 • e₁ + w.2 • e₂)) (decomp_prod w)
          rfl rfl, C.map_update_add, C.map_update_smul, C.map_update_smul, hf3 (Function.update
          ![e₁, b, d] 0 e₁) ![e₁, b, d] rfl rfl rfl, hf3 (Function.update ![e₁, b, d] 0 e₂) ![e₂,
          b, d] rfl rfl rfl]
      have hsw (a b : ℝ × ℝ) : C ![a, b, d] = C ![b, a, d] := hf3 (![b, a, d] ∘ Equiv.swap 0 1)
        ![a, b, d] rfl rfl rfl ▸ hperm b a d (Equiv.swap 0 1)
      rw [h0 w, hsw e₁ w, h0 e₁, hsw e₂ w, h0 e₂, hsw e₂ e₁, smul_add, smul_add, smul_smul,
        smul_smul, smul_smul, smul_smul]; module
    have hp1 : C ![e₁, e₂, e₁] = C ![e₁, e₁, e₂] := hf3 (![e₁, e₁, e₂] ∘ Equiv.swap 1 2) ![e₁,
      e₂, e₁] rfl rfl rfl ▸ hperm e₁ e₁ e₂ (.swap 1 2)
    have hp2 : C ![e₂, e₂, e₁] = C ![e₁, e₂, e₂] := hf3 (![e₁, e₂, e₂] ∘ Equiv.swap 0 2) ![e₂,
      e₂, e₁] rfl rfl rfl ▸ hperm e₁ e₂ e₂ (.swap 0 2)
    have hj3 {j k : ℕ} (h : (jF j k, jG j k) = C fun i ↦ if (i : ℕ) < j then e₁ else e₂) : jF j k
      = (C ![if 0 < j then e₁ else e₂, if 1 < j then e₁ else e₂, if 2 < j then e₁ else e₂]).1 ∧
      jG j k = (C ![if 0 < j then e₁ else e₂, if 1 < j then e₁ else e₂, if 2 < j then e₁ else
      e₂]).2 := Prod.ext_iff.mp (h.trans (congrArg C (hf3 _ _ rfl rfl rfl)))
    rw [h3 e₁, h3 e₂, hlin e₁, hlin e₂, hp1, hp2]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, (hj3
      (jet_std hω 3 0)).1, (hj3 (jet_std hω 2 1)).1, (hj3 (jet_std hω 2 1)).2, (hj3 (jet_std hω 1
      2)).1, (hj3 (jet_std hω 1 2)).2, (hj3 (jet_std hω 0 3)).2]; norm_num; ring

private lemma iterDeriv2_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ → ℝ} {b
    : ℝ → E} (ha : ContDiffAt ℝ 2 a 0) (hb : ContDiffAt ℝ 2 b 0) : iteratedDeriv 2 (fun r ↦ (a r,
    b r)) 0 = (iteratedDeriv 2 a 0, iteratedDeriv 2 b 0) :=
  Prod.ext ((ContinuousLinearMap.fst ℝ ℝ E).iteratedDeriv_comp_left (ha.prodMk hb) le_rfl).symm
    ((ContinuousLinearMap.snd ℝ ℝ E).iteratedDeriv_comp_left (ha.prodMk hb) le_rfl).symm

/-- **Canonical Floquet trace-integral jet formula**: along a canonical `C^3` periodic branch
`(ν, T, Γ)` of `h`, `I r = ∫ s in 0..(T r), (prodFDerivMatrix (h (ν r)) (Γ r s)).trace` is `C^3`
at `0` with `I 0 = 0`, `deriv I 0 = 0`, and `iteratedDeriv 2 I 0 = (8 * π / ω) * Re(c₁)`. -/
theorem integral_trace_canonicalHopf_return_branch {h : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {ω δ : ℝ} {ν T : ℝ
    → ℝ} {Γ : ℝ → ℝ → ℝ × ℝ} (hh_cd : ContDiffAt ℝ 4 (fun q : ℝ × (ℝ × ℝ) ↦ h q.1 q.2) (0, (0,
    0))) (hh_zero : ∀ᶠ ν' in 𝓝 (0 : ℝ), h ν' (0, 0) = (0, 0)) (hh_J : prodFDerivMatrix (h 0) (0,
    0) = stdHopfMatrix ω) (hω : 0 < ω) (hcross : hopfCrossSpeed h 0 (0, 0) ≠ 0) (hδ : 0 < δ) (hν₀
    : ν 0 = 0) (hT₀ : T 0 = 2 * Real.pi / ω) (hν_cd : ContDiffAt ℝ 3 ν 0) (hT_cd : ContDiffAt ℝ 3
    T 0) (hν_d1 : deriv ν 0 = 0) (hT_d1 : deriv T 0 = 0) (hν_d2 : iteratedDeriv 2 ν 0 = -2 *
    firstLyapunovGH (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω / hopfCrossSpeed h 0 (0, 0)) (hΓ_cdOn
    : ContDiffOn ℝ 3 (fun q : ℝ × ℝ ↦ Γ q.1 q.2) (ball 0 δ ×ˢ univ)) (hΓ₀ : ∀ t : ℝ, Γ 0 t = (0,
    0)) (hΓ_d1 : ∀ t : ℝ, 0 ≤ t → deriv (fun r ↦ Γ r t) 0 = (Real.cos (ω * t), Real.sin (ω * t)))
    (hΓ_d2 : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi / ω), iteratedDeriv 2 (fun r ↦ Γ r t) 0 = u2HopfSol
    (hopfJetFst (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 0) (hopfJetFst (h 0) (0, 0) (1, 0)
    (stdHopfMatrix ω) ω 1 1) (hopfJetFst (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 2) (hopfJetSnd
    (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 0) (hopfJetSnd (h 0) (0, 0) (1, 0) (stdHopfMatrix
    ω) ω 1 1) (hopfJetSnd (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 2) ω t) (hT_pos : ∀ r ∈ ball
    (0 : ℝ) δ, 0 < T r) (hΓ_small : ∀ ρ > 0, ∃ δ' ∈ Ioo 0 δ, ∀ r ∈ ball (0 : ℝ) δ', ∀ t : ℝ, ‖Γ r
    t‖ < ρ) :
    let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..(T r), (prodFDerivMatrix (h (ν r)) (Γ r s)).trace
    ContDiffAt ℝ 3 I 0 ∧ I 0 = 0 ∧ deriv I 0 = 0 ∧ iteratedDeriv 2 I 0 = (8 * Real.pi / ω) *
    firstLyapunovGH (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω := by
  intro I; let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ h q.1 q.2
  let ι := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  let trL : ((ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ℝ := trCLM0.comp (ContinuousLinearMap.precomp (ℝ
      × ℝ) ι); let Φ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ trL (fderiv ℝ G q)
  obtain ⟨Ur, hUr, hGUr⟩ := hh_cd.contDiffOn (m := 4) le_rfl (by simp)
  obtain ⟨ρ_G, hρ_G, hbG⟩ := Metric.mem_nhds_iff.mp hUr
  let U_G : Set (ℝ × (ℝ × ℝ)) := ball (0 : ℝ) ρ_G ×ˢ ball (0 : ℝ × ℝ) ρ_G
  have hGU : ContDiffOn ℝ 4 G U_G := hGUr.mono fun q hq ↦ hbG <| by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨mem_ball.mp hq.1, mem_ball.mp hq.2⟩
  have hΦc : ContDiffOn ℝ 3 Φ U_G := trL.contDiff.comp_contDiffOn (hGU.fderiv_of_isOpen
    (isOpen_ball.prod isOpen_ball) (by norm_num))
  have htrΦ : ∀ q ∈ U_G, (prodFDerivMatrix (h q.1) q.2).trace = Φ q
    | (ν', z), hq => by
      have hfd : HasFDerivAt (h ν') (fderiv ℝ G (ν', z) ∘L ι) z :=
        ((hGU.differentiableOn (by norm_num)).differentiableAt
          ((isOpen_ball.prod isOpen_ball).mem_nhds hq)).hasFDerivAt.comp z
          (hasFDerivAt_prodMk_right ν' z)
      rw [prodFDerivMatrix_def, trace_prodCLMMatrix, hfd.fderiv]; rfl
  obtain ⟨Uν, hUν, hνc⟩ := hν_cd.contDiffOn (m := 3) le_rfl (by simp)
  obtain ⟨UT, hUT, hTc⟩ := hT_cd.contDiffOn (m := 3) le_rfl (by simp)
  obtain ⟨δ_Γ, ⟨hδΓp, hδΓl⟩, hΓ_ρ⟩ := hΓ_small ρ_G hρ_G
  have hν_lt : ∀ᶠ r in 𝓝 (0 : ℝ), |ν r| < ρ_G := ((hν₀ ▸ hν_cd.continuousAt.tendsto).eventually
    (ball_mem_nhds 0 hρ_G)).mono fun _ hr ↦ mem_ball_zero_iff.mp hr
  obtain ⟨δ₀, hδ₀, hbδ₀⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hUν hUT) (inter_mem
    (ball_mem_nhds (0 : ℝ) hδΓp) hν_lt))
  have hδ₀_le : ball (0 : ℝ) δ₀ ⊆ ball (0 : ℝ) δ := fun _ hr ↦ mem_ball_zero_iff.mpr
    ((mem_ball_zero_iff.mp (hbδ₀ hr).2.1).trans hδΓl)
  let W : Set (ℝ × ℝ) := ball (0 : ℝ) δ₀ ×ˢ univ
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ Φ (ν p.1, Γ p.1 (T p.1 * p.2))
  have hΨc : ContDiffOn ℝ 3 Ψ W := by
    have hνW : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ ν p.1) W := (hνc.mono fun _ hr ↦ (hbδ₀
      hr).1.1).comp contDiffOn_fst fun _ hp ↦ hp.1
    have hTW : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ T p.1) W := (hTc.mono fun _ hr ↦ (hbδ₀
      hr).1.2).comp contDiffOn_fst fun _ hp ↦ hp.1
    exact hΦc.comp (hνW.prodMk (hΓ_cdOn.comp (contDiffOn_fst.prodMk (hTW.mul contDiffOn_snd))
      fun _ hp ↦ ⟨hδ₀_le hp.1, mem_univ _⟩)) fun p hp ↦
      ⟨mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs]; exact (hbδ₀ hp.1).2.2),
       mem_ball_zero_iff.mpr (hΓ_ρ p.1 (hbδ₀ hp.1).2.1 _)⟩
  let J₀ : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..1, Ψ (r, u); have hJc : ContDiffAt ℝ 3 J₀ 0 := by
    have hcd_I : ContDiffOn ℝ (3 : ℕ∞) (fun r ↦ ∫ y : unitInterval, (1 : ℝ) • Ψ (r, (y : ℝ))
      ∂(volume : Measure unitInterval)) (ball 0 δ₀) :=
      TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := 3) (integrable_const (1 : ℝ))
      continuous_subtypeVal (isOpen_ball.prod isOpen_univ) (by exact_mod_cast hΨc) fun _ hr _ ↦
      ⟨hr, mem_univ _⟩
    have hJo : ContDiffOn ℝ 3 J₀ (ball 0 δ₀) := by
      exact_mod_cast hcd_I.congr fun r _ ↦ by
        simp [J₀, TauCeti.intervalIntegral_eq_integral_unitInterval]
    exact hJo.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hδ₀))
  have hI_eq (r) (hr : r ∈ ball (0 : ℝ) δ₀) : I r = T r * J₀ r := by
    have hTp := hT_pos r (hδ₀_le hr)
    have hchg := intervalIntegral.integral_comp_mul_left (fun s ↦ (prodFDerivMatrix (h (ν r)) (Γ
      r s)).trace) hTp.ne' (a := 0) (b := 1); simp only [mul_zero, mul_one, smul_eq_mul] at hchg
    dsimp only [J₀, Ψ]; rw [← intervalIntegral.integral_congr fun u _ ↦ htrΦ (ν r, Γ r (T r * u))
      ⟨mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs]; exact (hbδ₀ hr).2.2),
      mem_ball_zero_iff.mpr (hΓ_ρ r (hbδ₀ hr).2.1 _)⟩, hchg, ← mul_assoc, mul_inv_cancel₀
      hTp.ne', one_mul]
  have hI_ev : I =ᶠ[𝓝 (0 : ℝ)] fun r ↦ T r * J₀ r := eventually_of_mem (isOpen_ball.mem_nhds
    (mem_ball_self hδ₀)) hI_eq
  have hΦ₀ : Φ (0, (0, 0)) = 0 := by
    rw [← htrΦ (0, (0, 0)) ⟨mem_ball_self hρ_G, mem_ball_self hρ_G⟩, hh_J]; simp [trace_fin_two]
  have hJ₀ : J₀ 0 = 0 := (by simp [J₀, Ψ, hν₀, hΓ₀, hΦ₀])
  let Ψ₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ Ψ p (1, 0); have hΨ₁c : ContDiffOn ℝ 2 Ψ₁ W :=
    (hΨc.fderiv_of_isOpen (isOpen_ball.prod isOpen_univ) (by norm_num)).clm_apply
      contDiffOn_const
  have hJd1 (r) (hr : r ∈ ball (0 : ℝ) δ₀) : HasDerivAt J₀ (∫ u in (0 : ℝ)..1, Ψ₁ (r, u)) r :=
    (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (isOpen_ball.prod isOpen_univ) (hΨc.of_le
    (by norm_num)) (x₀ := r) (a := 0) (b := 1) fun _ hp ↦ ⟨hp.1.symm ▸ hr, mem_univ _⟩).2
  have hJd2 : HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..1, Ψ₁ (r, u)) (∫ u in (0 : ℝ)..1, fderiv ℝ Ψ₁
    (0, u) (1, 0)) 0 := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (isOpen_ball.prod
    isOpen_univ) (hΨ₁c.of_le (by norm_num)) (x₀ := 0) (a := 0) (b := 1) fun _ hp ↦ ⟨hp.1.symm ▸
    mem_ball_self hδ₀, mem_univ _⟩).2
  have hslice {g : ℝ × ℝ → ℝ} {n : WithTop ℕ∞} (hg : ContDiffOn ℝ n g W) (hn : n ≠ 0) {r : ℝ} (hr
      : r ∈ ball (0 : ℝ) δ₀) (u : ℝ) : deriv (fun s ↦ g (s, u)) r = fderiv ℝ g (r, u) (1, 0) :=
      by
    simpa only [Function.comp_def] using (((hg.differentiableOn hn).differentiableAt
      ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hr, mem_univ u⟩)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r u))).deriv
  have hΨs (u : ℝ) : Ψ₁ (0, u) = deriv (fun r ↦ Ψ (r, u)) 0 ∧ fderiv ℝ Ψ₁ (0, u) (1, 0) =
      iteratedDeriv 2 (fun r ↦ Ψ (r, u)) 0 := by
    have h1 : (fun r ↦ deriv (fun s ↦ Ψ (s, u)) r) =ᶠ[𝓝 (0 : ℝ)] fun r ↦ Ψ₁ (r, u) :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ₀)) fun r hr ↦
        hslice hΨc (by norm_num) hr u
    exact ⟨h1.self_of_nhds.symm, by
      rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq, hslice hΨ₁c (by norm_num)
        (mem_ball_self hδ₀) u]⟩
  let T₀ : ℝ := 2 * Real.pi / ω; have hT₀p : 0 < T₀ := by positivity
  obtain ⟨hφ₀_d1, hφ₀_d2⟩ := trace_jets (f := h 0) ((hh_cd.of_le (by norm_num)).comp (0, 0)
    (contDiffAt_const.prodMk contDiffAt_id)) hω
  let φ₀ : (ℝ × ℝ) → ℝ := fun z ↦ trCLM0 (fderiv ℝ (h 0) z)
  have hΦ2 : ContDiffAt ℝ 2 Φ (0, (0, 0)) := (hΦc.contDiffAt ((isOpen_ball.prod
    isOpen_ball).mem_nhds ⟨mem_ball_self hρ_G, mem_ball_self hρ_G⟩)).of_le (by norm_num)
  have hΦs : (fun z ↦ Φ (0, z)) =ᶠ[𝓝 (0, 0)] φ₀ := eventually_of_mem (isOpen_ball.mem_nhds
    (mem_ball_self hρ_G)) fun z hz ↦ by
      dsimp only; rw [← htrΦ (0, z) ⟨mem_ball_self hρ_G, hz⟩, prodFDerivMatrix_def,
        trace_prodCLMMatrix]; rfl
  have hΦr (w : ℝ × ℝ) : fderiv ℝ Φ (0, (0, 0)) (0, w) = fderiv ℝ φ₀ (0, 0) w := by
    have h1 : HasFDerivAt (fun z ↦ Φ (0, z)) (fderiv ℝ Φ (0, (0, 0)) ∘L ι) (0, 0) :=
      (hΦ2.differentiableAt (by norm_num)).hasFDerivAt.comp (0, 0) (hasFDerivAt_prodMk_right 0 _)
    rw [← hΦs.fderiv_eq, h1.fderiv]; rfl
  have hΦr2 (w : ℝ × ℝ) : fderiv ℝ (fderiv ℝ Φ) (0, (0, 0)) (0, w) (0, w) = fderiv ℝ (fderiv ℝ
      φ₀) (0, 0) w w := by
    rw [← TauCeti.fderiv_fderiv_slice_right_apply hΦ2 w w, hΦs.fderiv.fderiv_eq]
  have hΦl : fderiv ℝ Φ (0, (0, 0)) (1, 0) = 2 * hopfCrossSpeed h 0 (0, 0) := by
    have hev_ν : (fun ν' ↦ (prodFDerivMatrix (h ν') (0, 0)).trace) =ᶠ[𝓝 (0 : ℝ)] fun ν' ↦ Φ (ν',
      (0, 0)) := eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ_G)) fun ν' hν' ↦ htrΦ
      (ν', (0, 0)) ⟨hν', mem_ball_self hρ_G⟩
    have hd_Φ : HasDerivAt (fun ν' ↦ Φ (ν', (0, 0))) (fderiv ℝ Φ (0, (0, 0)) (1, 0)) 0 := by
      simpa only [Function.comp_def] using (hΦ2.differentiableAt
        (by norm_num)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) ((0 : ℝ), (0 : ℝ))))
    exact (hd_Φ.congr_of_eventuallyEq hev_ν).unique
      (hopfCrossSpeed_eq_of_branch (hh_cd.of_le (by norm_num))
        (by rw [hh_J]; simp [det_fin_two, hω.ne'])
        (x := fun _ ↦ (0, 0)) rfl (differentiableAt_const (0, 0)) hh_zero)
  let L := firstLyapunovGH (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω
  let jF := hopfJetFst (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω
  let jG := hopfJetSnd (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω
  let F₂₀ := jF 2 0; let F₁₁ := jF 1 1; let F₀₂ := jF 0 2; let G₂₀ := jG 2 0; let G₁₁ := jG 1 1
  let G₀₂ := jG 0 2; let F₃₀ := jF 3 0; let F₂₁ := jF 2 1; let F₁₂ := jF 1 2; let G₂₁ := jG 2 1
  let G₁₂ := jG 1 2; let G₀₃ := jG 0 3; have hαj (u) (hu : u ∈ Icc (0 : ℝ) 1) :
      let t := T₀ * u; let u₁ : ℝ × ℝ := (Real.cos (ω * t), Real.sin (ω * t));
      let u₂ : ℝ × ℝ := u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω t;
      deriv (fun r ↦ Ψ (r, u)) 0 = (F₂₀ + G₁₁) * u₁.1 + (F₁₁ + G₀₂) * u₁.2 ∧
      iteratedDeriv 2 (fun r ↦ Ψ (r, u)) 0 = -4 * L + ((F₂₀ + G₁₁) * u₂.1 + (F₁₁ + G₀₂) * u₂.2) +
          ((F₃₀ + G₂₁) * u₁.1 ^ 2 + 2 * (F₂₁ + G₁₂) * u₁.1 * u₁.2 + (F₁₂ + G₀₃) * u₁.2 ^ 2) := by
    intro t u₁ u₂
    have ht_mem : t ∈ Icc (0 : ℝ) T₀ := ⟨mul_nonneg hT₀p.le hu.1, (mul_le_mul_of_nonneg_left hu.2
      hT₀p.le).trans_eq (mul_one T₀)⟩
    let Γu : ℝ × ℝ → ℝ × ℝ := fun q ↦ Γ q.1 q.2; let β : ℝ → ℝ × ℝ := fun r ↦ (r, T r * u)
    have hΓ2 : ContDiffAt ℝ 2 Γu (0, t) := (hΓ_cdOn.contDiffAt ((isOpen_ball.prod
      isOpen_univ).mem_nhds ⟨mem_ball_self hδ, mem_univ t⟩)).of_le (by norm_num)
    have hβ2c : ContDiffAt ℝ 2 β 0 := contDiffAt_id.prodMk ((hT_cd.of_le (by norm_num)).mul
      contDiffAt_const); have hβ₀ : β 0 = (0, t) := Prod.ext rfl (by simp [β, t, T₀, hT₀])
    have hβ_d1 : deriv β 0 = (1, 0) := ((hasDerivAt_id' (0 : ℝ)).prodMk
      ((((hT_cd.differentiableAt (by norm_num)).hasDerivAt
        |>.congr_deriv hT_d1).mul_const u).congr_deriv (zero_mul u))).deriv
    have hβ_d2 : iteratedDeriv 2 β 0 = (0, iteratedDeriv 2 (fun r ↦ T r * u) 0) := by
      rw [iterDeriv2_prod contDiffAt_fun_id ((hT_cd.of_le (by norm_num)).mul contDiffAt_const),
        iteratedDeriv_succ, iteratedDeriv_one, deriv_id'', deriv_const]
    have hΓ0 (y : ℝ) : fderiv ℝ Γu (0, t) (0, y) = 0 := by
      have hd : HasDerivAt (fun s ↦ Γu (0, s)) (fderiv ℝ Γu (0, t) (0, 1)) t :=
        (hΓ2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t
        (0 : ℝ)).prodMk (hasDerivAt_id' t))
      have h0 := hd.unique (by simpa [Γu, hΓ₀] using hasDerivAt_const t ((0 : ℝ), (0 : ℝ)))
      rw [show ((0 : ℝ), y) = y • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_smul, h0, smul_zero]
    have hΓ_jet (γ : ℝ → ℝ × ℝ) (hγ : ContDiffAt ℝ 2 γ 0) (h0 : γ 0 = (0, t)) (h1 : deriv γ 0 =
        (1, 0)) : deriv (Γu ∘ γ) 0 = fderiv ℝ Γu (0, t) (1, 0) ∧ iteratedDeriv 2 (Γu ∘ γ) 0 =
        fderiv ℝ (fderiv ℝ Γu) (0, t) (1, 0) (1, 0) + fderiv ℝ Γu (0, t) (iteratedDeriv 2 γ 0) :=
        by
      have hcd_γ0 : ContDiffAt ℝ 2 Γu (γ 0) := h0.symm ▸ hΓ2
      exact ⟨by rw [((hcd_γ0.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
            (hγ.differentiableAt (by norm_num)).hasDerivAt).deriv, h0, h1],
        by rw [TauCeti.iteratedDeriv_two_comp hcd_γ0 hγ, h0, h1]⟩
    let g_u : ℝ → ℝ × ℝ := Γu ∘ β
    have hg2 : ContDiffAt ℝ 2 g_u 0 := (hβ₀.symm ▸ hΓ2).comp 0 hβ2c
    obtain ⟨hβ1, hβ2⟩ := hΓ_jet β hβ2c hβ₀ hβ_d1
    have hl_d1 (r : ℝ) : deriv (fun s : ℝ ↦ (s, t)) r = (1, 0) := ((hasDerivAt_id' r).prodMk
      (hasDerivAt_const r t)).deriv
    have hl_d2 : iteratedDeriv 2 (fun s : ℝ ↦ (s, t)) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, funext hl_d1, deriv_const]
    obtain ⟨hl1, hl2⟩ := hΓ_jet (fun s ↦ (s, t)) (contDiffAt_id.prodMk contDiffAt_const) rfl
      (hl_d1 0); have hgu_d1 : deriv g_u 0 = u₁ := hβ1.trans (hl1.symm.trans (hΓ_d1 t ht_mem.1))
    have hgu_d2 : iteratedDeriv 2 g_u 0 = u₂ := by
      rw [hβ2, hβ_d2, hΓ0, add_zero]
      rw [hl_d2, map_zero, add_zero] at hl2; exact hl2.symm.trans (hΓ_d2 t ht_mem)
    let α : ℝ → ℝ × (ℝ × ℝ) := fun r ↦ (ν r, g_u r)
    have hα2 : ContDiffAt ℝ 2 α 0 := (hν_cd.of_le (by norm_num)).prodMk hg2
    have hα₀ : α 0 = (0, (0, 0)) := Prod.ext hν₀ (hΓ₀ _); have hα_d1 : deriv α 0 = (0, u₁) :=
      (((hν_cd.differentiableAt (by norm_num)).hasDerivAt.congr_deriv hν_d1).prodMk
        ((hg2.differentiableAt (by norm_num)).hasDerivAt.congr_deriv hgu_d1)).deriv
    have hα_d2 : iteratedDeriv 2 α 0 = (iteratedDeriv 2 ν 0, u₂) := by
      rw [iterDeriv2_prod (hν_cd.of_le (by norm_num)) hg2, hgu_d2]
    refine ⟨?_, ?_⟩
    · have hd := ((hα₀ ▸ (hΦ2.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt
        0 (hα2.differentiableAt (by norm_num)).hasDerivAt).deriv
      change deriv (Φ ∘ α) 0 = _; rw [hd, hα₀, hα_d1, hΦr u₁, hφ₀_d1 u₁]
    · change iteratedDeriv 2 (Φ ∘ α) 0 = _
      rw [TauCeti.iteratedDeriv_two_comp (hα₀ ▸ hΦ2) hα2, hα₀, hα_d1, hα_d2, show (iteratedDeriv
        2 ν 0, u₂) = iteratedDeriv 2 ν 0 • ((1 : ℝ), (0 : ℝ × ℝ)) + (0, u₂) by ext <;> simp,
        map_add, map_smul, smul_eq_mul, hΦl, hΦr u₂, hΦr2 u₁,
        hφ₀_d1 u₂, hφ₀_d2 u₁, hν_d2]
      have hcancel : (-2 * L / hopfCrossSpeed h 0 (0, 0)) * (2 * hopfCrossSpeed h 0 (0, 0)) = -4
        * L := by field_simp [hcross]; ring
      dsimp only [L, jF, jG, F₂₀, F₁₁, F₀₂, G₂₀, G₁₁, G₀₂, F₃₀, F₂₁, F₁₂, G₂₁, G₁₂, G₀₃]
        at hcancel ⊢
      rw [hcancel]; ring
  have hωt (u : ℝ) : ω * (T₀ * u) = 2 * Real.pi * u := (by dsimp [T₀]; field_simp [hω.ne'])
  have hJ_d1 : deriv J₀ 0 = 0 := by
    rw [(hJd1 0 (mem_ball_self hδ₀)).deriv, intervalIntegral.integral_congr (g := fun u ↦ 0 +
      (F₂₀ + G₁₁) * Real.cos (2 * Real.pi * u) + (F₁₁ + G₀₂) * Real.sin (2 * Real.pi * u) + 0 *
      Real.cos (4 * Real.pi * u) + 0 * Real.sin (4 * Real.pi * u)) fun u hu ↦ by
      rw [uIcc_of_le zero_le_one] at hu; rw [(hΨs u).1, (hαj u hu).1]; simp [hωt u],
      int_fourier2]
  have hdJ : deriv J₀ =ᶠ[𝓝 (0 : ℝ)] fun r ↦ ∫ u in (0 : ℝ)..1, Ψ₁ (r, u) := eventually_of_mem
    (isOpen_ball.mem_nhds (mem_ball_self hδ₀)) fun r hr ↦ (hJd1 r hr).deriv
  have hJ_d2 : iteratedDeriv 2 J₀ 0 = 4 * L := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdJ.deriv_eq, hJd2.deriv]
    set c0x := -(G₂₀ + G₀₂) / (2 * ω); set c0y := (F₂₀ + F₀₂) / (2 * ω)
    set a2x := ((G₂₀ - G₀₂) / 2 - 2 * F₁₁) / (3 * ω)
    set a2y := -((F₂₀ - F₀₂) / 2 + 2 * G₁₁) / (3 * ω)
    set b2x := (2 * ((F₂₀ - F₀₂) / 2) + G₁₁) / (3 * ω)
    set b2y := (2 * ((G₂₀ - G₀₂) / 2) - F₁₁) / (3 * ω)
    set a1x := -(c0x + a2x); set a1y := -(c0y + a2y)
    let C₀ := -4 * L + (F₂₀ + G₁₁) * c0x + (F₁₁ + G₀₂) * c0y + (F₃₀ + G₂₁) / 2 + (F₁₂ + G₀₃) / 2
    let C₁ := (F₂₀ + G₁₁) * a1x + (F₁₁ + G₀₂) * a1y
    let S₁ := -(F₂₀ + G₁₁) * a1y + (F₁₁ + G₀₂) * a1x
    let C₂ := (F₂₀ + G₁₁) * a2x + (F₁₁ + G₀₂) * a2y + (F₃₀ + G₂₁) / 2 - (F₁₂ + G₀₃) / 2
    let S₂ := (F₂₀ + G₁₁) * b2x + (F₁₁ + G₀₂) * b2y + (F₂₁ + G₁₂)
    rw [intervalIntegral.integral_congr (g := fun u ↦ C₀ + C₁ * Real.cos (2 * Real.pi * u) + S₁ *
      Real.sin (2 * Real.pi * u) + C₂ * Real.cos (4 * Real.pi * u) + S₂ * Real.sin (4 * Real.pi *
      u)) fun u hu ↦ by
      rw [uIcc_of_le zero_le_one] at hu; rw [(hΨs u).2, (hαj u hu).2]
      have hc2 : Real.cos (2 * Real.pi * u) ^ 2 = (1 + Real.cos (4 * Real.pi * u)) / 2 := by
        rw [show 4 * Real.pi * u = 2 * (2 * Real.pi * u) by ring, Real.cos_two_mul]; ring
      have hs2 : Real.sin (2 * Real.pi * u) ^ 2 = (1 - Real.cos (4 * Real.pi * u)) / 2 := by
        have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * u); rw [hc2] at hcs; linarith
      have hcs2 : Real.cos (2 * Real.pi * u) * Real.sin (2 * Real.pi * u) = Real.sin (4 * Real.pi
          * u) / 2 := by
        rw [show 4 * Real.pi * u = 2 * (2 * Real.pi * u) by ring, Real.sin_two_mul]; ring
      simp only [u2HopfSol_def, hωt u, show 2 * (2 * Real.pi * u) = 4 * Real.pi * u by ring]
      dsimp only [C₀, C₁, S₁, C₂, S₂, L, c0x, c0y, a2x, a2y, b2x, b2y, a1x, a1y]
      linear_combination ((F₃₀ + G₂₁) * hc2) + (2 * (F₂₁ + G₁₂) * hcs2) + ((F₁₂ + G₀₃) * hs2),
      int_fourier2]
    dsimp only [C₀, L, c0x, c0y, F₂₀, F₁₁, F₀₂, G₂₀, G₁₁, G₀₂, F₃₀, F₁₂, G₂₁, G₀₃, jF, jG]
    rw [firstLyapunovGH_def]; field_simp [hω.ne']; ring
  refine ⟨(hT_cd.mul hJc).congr_of_eventuallyEq hI_ev,
    by rw [hI_eq 0 (mem_ball_self hδ₀), hJ₀, mul_zero],
    by rw [hI_ev.deriv_eq, deriv_fun_mul (hT_cd.differentiableAt (by norm_num))
      (hJc.differentiableAt (by norm_num)), hJ₀, hT_d1, hJ_d1]; ring, ?_⟩
  have hm := TauCeti.fderiv_fderiv_mul_apply (hT_cd.of_le (by norm_num))
    (hJc.of_le (by norm_num)) 1 1
  simp only [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv] at hm
  simp only [fderiv_apply_one_eq_deriv, smul_eq_mul, mul_one, one_mul, hT₀, hJ₀, hT_d1, hJ_d1,
    hJ_d2] at hm; rw [hI_ev.iteratedDeriv_eq 2, show (fun r ↦ T r * J₀ r) = T * J₀ from rfl, hm]
  dsimp only [L]; field_simp [hω.ne']; ring

/-! ### 2. General-Coordinate Planar Poincaré–Andronov–Hopf Bifurcation Theorem -/

private lemma ev_mul_sub_pos {f : ℝ → ℝ} {a : ℝ} (hf : ContDiffAt ℝ 2 f 0) (hd1 : deriv f 0 = 0)
    (hd2 : 0 < a * iteratedDeriv 2 f 0) : ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → 0 < (f r - f 0) * a := by
  obtain ⟨U, hU, hfU⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨δ, hδ, hsubU⟩ := Metric.mem_nhds_iff.mp hU; let g (r : ℝ) := (f r - f 0) * a
  have hdf (x : ℝ) (hx : x ∈ ball (0 : ℝ) δ) : HasDerivAt g (a * deriv f x) x := (((((hfU.mono
    hsubU).differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds
    hx)).hasDerivAt.sub_const (f 0)).mul_const a).congr_deriv (mul_comm _ _)
  have hd2_f : HasDerivAt (fun x ↦ a * deriv f x) (a * iteratedDeriv 2 f 0) 0 := by
    have h1 := (hf.hasFDerivAt_fderiv_apply le_rfl 1).hasDerivAt
    simp only [ContinuousLinearMap.flip_apply, TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv]
      at h1; simp only [fderiv_apply_one_eq_deriv, mul_one, one_smul] at h1; exact h1.const_mul a
  have hsl : ∀ᶠ x in 𝓝 (0 : ℝ), x ≠ 0 → 0 < x⁻¹ * (a * deriv f x) := eventually_nhdsWithin_iff.mp
    <| ((hasDerivAt_iff_tendsto_slope_zero.mp hd2_f).eventually (Ioi_mem_nhds hd2)).mono fun x hx
    ↦ by simpa [hd1, smul_eq_mul] using hx
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds (0 : ℝ) hδ) hsl)
  have hmem {x : ℝ} (hx : -ε < x ∧ x < ε) : x ∈ ball (0 : ℝ) ε :=
    mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs]; exact abs_lt.mpr hx)
  have hmvt {u v : ℝ} (huv : u < v) (hu : -ε < u) (hv : v < ε) : ∃ c ∈ Ioo u v, g v - g u = a *
      deriv f c * (v - u) := by
    obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ a * deriv f x) huv (fun x hx ↦
      (hdf x (hb (hmem ⟨hu.trans_le hx.1, hx.2.trans_lt hv⟩)).1
        |>.continuousAt.continuousWithinAt))
      (fun x hx ↦ hdf x (hb (hmem ⟨hu.trans hx.1, hx.2.trans hv⟩)).1)
    exact ⟨c, hc, ((eq_div_iff (sub_ne_zero.mpr huv.ne')).mp hsc).symm⟩
  have hsign {c r : ℝ} (hc : -ε < c ∧ c < ε) (hcr : 0 < c * r) : 0 < a * deriv f c * r := by
    have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hcr
    have hpos := mul_pos ((hb (hmem hc)).2 hc0) hcr
    rwa [show c⁻¹ * (a * deriv f c) * (c * r) = a * deriv f c * r by field_simp [hc0]] at hpos
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with r hr hr0
  rcases lt_or_gt_of_ne hr0 with hneg | hpos
  · obtain ⟨c, hc, hsc⟩ := hmvt hneg hr.1 hε
    have := hsign ⟨hr.1.trans hc.1, hc.2.trans hε⟩ (mul_pos_of_neg_of_neg hc.2 hneg)
    dsimp [g] at hsc ⊢; linarith
  · obtain ⟨c, hc, hsc⟩ := hmvt hpos (neg_lt_zero.mpr hε) hr.2
    have := hsign ⟨(neg_lt_zero.mpr hε).trans hc.1, hc.2.trans hr.2⟩ (mul_pos hc.1 hpos)
    dsimp [g] at hsc ⊢; linarith

private lemma cle_lt_half (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) {z : ℝ × ℝ} {ρ : ℝ} (hz : ‖z‖ < ρ / (2 *
    (‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1))) : ‖e z‖ < ρ / 2 := by
  set C := ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖; have hCp : 0 < C + 1 := by positivity
  have h1 : ‖e z‖ ≤ C * ‖z‖ := (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm z
  have h3 : (C + 1) * (ρ / (2 * (C + 1))) = ρ / 2 := (by field_simp [hCp.ne'])
  nlinarith [norm_nonneg z, norm_nonneg (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))]

private lemma cont_prodCLMMat {X : Type*} [TopologicalSpace X] {L : X → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hL : Continuous L) : Continuous fun x ↦ prodCLMMatrix (L x) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [prodCLMMatrix_apply, Fin.zero_eta, Fin.isValue,
      ↓reduceIte, Fin.mk_one, one_ne_zero] <;>
    first | exact (hL.clm_apply continuous_const).fst | exact (hL.clm_apply continuous_const).snd

/-- **Planar Poincaré–Andronov–Hopf Bifurcation and Floquet Stability Exchange Theorem**:
local `C^4` equilibria `x_eq`, `C^3` periodic branch `(μ, T, γ)`, and Floquet stability. -/
theorem exists_planar_hopf_bifurcation {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {μ₀ ω : ℝ} {p₀ e₁ : ℝ × ℝ}
    (hF_cd : ContDiffAt ℝ 4 (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2) (μ₀, p₀)) (hF_eq : F μ₀ p₀ = (0,
    0)) (hHopf : IsHopfLinear (prodFDerivMatrix (F μ₀) p₀) ω) (he₁ : e₁ ≠ (0, 0)) (hcross :
    hopfCrossSpeed F μ₀ p₀ ≠ 0) :
    let J := prodFDerivMatrix (F μ₀) p₀
    ∃ (δ : ℝ) (x_eq : ℝ → ℝ × ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ), 0 < δ ∧ (x_eq μ₀ = p₀ ∧
    ContDiffAt ℝ 4 x_eq μ₀ ∧ ∀ᶠ m in 𝓝 μ₀, F m (x_eq m) = (0, 0)) ∧ (μ 0 = μ₀ ∧ T 0 = 2 * Real.pi
    / ω ∧ ContDiffAt ℝ 3 μ 0 ∧ ContDiffAt ℝ 3 T 0 ∧ deriv μ 0 = 0 ∧ deriv T 0 = 0 ∧ iteratedDeriv
    2 μ 0 = -2 * firstLyapunovGH (F μ₀) p₀ e₁ J ω / hopfCrossSpeed F μ₀ p₀) ∧ (ContDiffOn ℝ 3
    (fun q : ℝ × ℝ ↦ γ q.1 q.2) (ball 0 δ ×ˢ univ) ∧ (∀ t : ℝ, γ 0 t = p₀) ∧ (∀ r ∈ ball (0 : ℝ)
    δ, 0 < T r ∧ Function.Periodic (γ r) (T r) ∧ γ r 0 = x_eq (μ r) + r • e₁ ∧ ∀ t : ℝ,
    HasDerivAt (γ r) (F (μ r) (γ r t)) t) ∧ ∀ r ∈ ball (0 : ℝ) δ, r ≠ 0 → (∃ t₁ t₂ : ℝ, γ r t₁ ≠
    γ r t₂) ∧ ∀ t : ℝ, γ r t ≠ x_eq (μ r)) ∧ (∀ ρ > 0, ∃ δ' ∈ Ioo 0 δ, ∀ r ∈ ball (0 : ℝ) δ', |μ
    r - μ₀| < ρ ∧ ∀ t : ℝ, ‖γ r t - p₀‖ < ρ) ∧
      (let A : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun r t ↦ prodFDerivMatrix (F (μ r)) (γ r t);
        (∀ r ∈ ball (0 : ℝ) δ, r ≠ 0 →
          (let v₀ : Fin 2 → ℝ :=
              fun i ↦ if i = 0 then (F (μ r) (γ r 0)).1 else (F (μ r) (γ r 0)).2;
            v₀ ≠ 0 ∧ TauCeti.monodromyOp (A r) (T r) 0 *ᵥ v₀ = v₀) ∧
          (TauCeti.monodromyOp (A r) (T r) 0).det = Real.exp (∫ s in (0 : ℝ)..(T r), (A r
            s).trace)) ∧
        (firstLyapunovGH (F μ₀) p₀ e₁ J ω ≠ 0 → ∃ δ₁ ∈ Ioo 0 δ, ∀ r ∈ ball (0 : ℝ) δ₁, r ≠ 0 → 0
            < (μ r - μ₀) * (-firstLyapunovGH (F μ₀) p₀ e₁ J ω / hopfCrossSpeed F μ₀ p₀) ∧
            (firstLyapunovGH (F μ₀) p₀ e₁ J ω < 0 → ∫ s in (0 : ℝ)..(T r), (A r s).trace < 0 ∧ 0
            < (TauCeti.monodromyOp (A r) (T r) 0).det ∧ (TauCeti.monodromyOp (A r) (T r) 0).det <
            1) ∧ (0 < firstLyapunovGH (F μ₀) p₀ e₁ J ω → 0 < ∫ s in (0 : ℝ)..(T r), (A r s).trace
            ∧ 1 < (TauCeti.monodromyOp (A r) (T r) 0).det))) := by
  intro J; let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ F q.1 q.2
  let ι := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hGc4 : ContDiffAt ℝ (4 : WithTop ℕ∞) G (μ₀, p₀) := (by exact_mod_cast hF_cd)
  have hfd_G : HasFDerivAt (F μ₀) (fderiv ℝ G (μ₀, p₀) ∘L ι) p₀ :=
    (hGc4.differentiableAt (by norm_num)).hasFDerivAt.comp p₀ (hasFDerivAt_prodMk_right μ₀ p₀)
  have hpfd : fderiv ℝ G (μ₀, p₀) ∘L ι = prodMatrixCLM J := by
    dsimp only [J]; rw [prodFDerivMatrix_def, prodMatrixCLM_prodCLMMatrix, hfd_G.fderiv]
  have hfd_F₀ : HasFDerivAt (F μ₀) (prodMatrixCLM J) p₀ := hpfd ▸ hfd_G
  have hJ_det : J.det ≠ 0 := hHopf.2.2 ▸ pow_ne_zero 2 hHopf.1.ne'
  have hinv : (fderiv ℝ G (μ₀, p₀) ∘L ι).IsInvertible := hpfd ▸
    .of_inverse (ContinuousLinearMap.ext (prodMatrixCLM_mul_inv_cancel hJ_det))
      (ContinuousLinearMap.ext (prodMatrixCLM_inv_mul_cancel hJ_det))
  let x_eq : ℝ → ℝ × ℝ := hGc4.implicitFunction (by norm_num) hinv
  have hx0 : x_eq μ₀ = p₀ := hGc4.implicitFunction_apply_self (by norm_num) hinv
  have hxc4 : ContDiffAt ℝ 4 x_eq μ₀ :=
    by exact_mod_cast hGc4.contDiffAt_implicitFunction (by norm_num) hinv
  have hx_ev : ∀ᶠ m in 𝓝 μ₀, F m (x_eq m) = (0, 0) := by
    simpa [G, hF_eq] using hGc4.eventually_apply_implicitFunction (by norm_num) hinv
  have hx_uniq : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (μ₀, p₀), F q.1 q.2 = (0, 0) → q.2 = x_eq q.1 := by
    filter_upwards [hGc4.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv] with q hiff
      hFq
    exact (hiff.mp (by change F q.1 q.2 = F μ₀ p₀; rw [hFq, hF_eq])).symm
  let e := hopfBasisEquiv J ω e₁ hHopf he₁
  let eL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := e; let eS : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := e.symm
  let h : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun ν z ↦ e.symm (F (μ₀ + ν) (x_eq (μ₀ + ν) + e z))
  have hh_cd : ContDiffAt ℝ 4 (fun q : ℝ × (ℝ × ℝ) ↦ h q.1 q.2) (0, (0, 0)) := by
    let ψ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun q ↦ (μ₀ + q.1, x_eq (μ₀ + q.1) + e q.2)
    have hfst : ContDiffAt ℝ 4 (fun q : ℝ × (ℝ × ℝ) ↦ μ₀ + q.1) (0, (0, 0)) :=
      contDiffAt_const.add contDiffAt_fst
    have hψ : ContDiffAt ℝ 4 ψ (0, (0, 0)) := hfst.prodMk
      ((ContDiffAt.comp (0, (0, 0)) (by simpa only [add_zero] using hxc4) hfst).add
        (e.contDiff.contDiffAt.comp (0, (0, 0)) contDiffAt_snd))
    exact (e.symm.contDiff.contDiffAt (x := (G ∘ ψ) (0, (0, 0)))).comp (0, (0, 0))
      (ContDiffAt.comp (0, (0, 0)) (by
        simp only [ψ, show e (0, 0) = 0 from map_zero e, add_zero, hx0]; exact hF_cd) hψ)
  have hμt0 : Tendsto (fun ν : ℝ ↦ μ₀ + ν) (𝓝 0) (𝓝 μ₀) := by
    simpa only [add_zero] using ((hasDerivAt_id' (0 : ℝ)).const_add μ₀).continuousAt.tendsto
  have hh_zero : ∀ᶠ ν in 𝓝 (0 : ℝ), h ν (0, 0) = (0, 0) :=
    (hμt0.eventually hx_ev).mono fun ν hν ↦ by
      dsimp only [h]; rw [show e (0, 0) = 0 from map_zero e, add_zero, hν]; exact map_zero e.symm
  have hh0_eq : h 0 = fun z ↦ e.symm (F μ₀ (p₀ + e z)) :=
    funext fun z ↦ by dsimp only [h]; rw [add_zero, hx0]
  have hh_J : prodFDerivMatrix (h 0) (0, 0) = stdHopfMatrix ω := by
    rw [hh0_eq]; have hfd0' : HasFDerivAt (F μ₀) (prodMatrixCLM J) (p₀ + e (0, 0)) := by
      rw [show e (0, 0) = 0 from map_zero e, add_zero]; exact hfd_F₀
    have hfdh : HasFDerivAt (fun z ↦ e.symm (F μ₀ (p₀ + e z))) (prodMatrixCLM (stdHopfMatrix ω))
      (0, 0) := (e.symm.hasFDerivAt.comp (0, 0) (hfd0'.comp (0, 0) (e.hasFDerivAt.const_add
      p₀))).congr_fderiv (ContinuousLinearMap.ext fun ⟨X, Y⟩ ↦ by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
          rw [hopfBasisEquiv_symm_prodMatrixCLM hHopf he₁ X Y]; simp [prodMatrixCLM_apply])
    rw [prodFDerivMatrix_def, hfdh.fderiv, prodCLMMatrix_prodMatrixCLM]
  let L := firstLyapunovGH (F μ₀) p₀ e₁ J ω
  have hlye : firstLyapunovGH (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω = L := hh0_eq ▸
    firstLyapunovGH_conj_hopfBasisEquiv hHopf he₁
  let P := prodCLMMatrix eL; let Pinv := prodCLMMatrix eS
  have hPP' : P * Pinv = 1 := prodMatrixCLM_injective <| by
    rw [prodMatrixCLM_mul, prodMatrixCLM_prodCLMMatrix, prodMatrixCLM_prodCLMMatrix,
      prodMatrixCLM_one]; exact ContinuousLinearMap.ext fun p ↦ e.apply_symm_apply p
  obtain ⟨U_F, hUF, hGU_F⟩ := hF_cd.contDiffOn (m := 4) le_rfl (by simp)
  obtain ⟨V_F, hVFs, hVFo, hmVF⟩ := _root_.mem_nhds_iff.mp (inter_mem hUF hx_uniq)
  have hFp_VF (m p) (hmp : (m, p) ∈ V_F) : HasFDerivAt (F m) (prodMatrixCLM (prodFDerivMatrix (F
      m) p)) p ∧ prodFDerivMatrix (F m) p = prodCLMMatrix (fderiv ℝ G (m, p) ∘L ι) := by
    have hd : HasFDerivAt (F m) (fderiv ℝ G (m, p) ∘L ι) p := (((hGU_F.mono fun _ hq ↦ (hVFs
      hq).1).differentiableOn (by norm_num)).differentiableAt (hVFo.mem_nhds
      hmp)).hasFDerivAt.comp p (hasFDerivAt_prodMk_right m p)
    rw [prodFDerivMatrix_def, hd.fderiv]; exact ⟨by rwa [prodMatrixCLM_prodCLMMatrix], rfl⟩
  have hsim (ν : ℝ) (z : ℝ × ℝ) (hmem : (μ₀ + ν, x_eq (μ₀ + ν) + e z) ∈ V_F) : (prodFDerivMatrix
      (h ν) z).trace = (prodFDerivMatrix (F (μ₀ + ν)) (x_eq (μ₀ + ν) + e z)).trace := by
    let p := x_eq (μ₀ + ν) + e z
    have hhz : HasFDerivAt (h ν) (eS ∘L (prodMatrixCLM (prodFDerivMatrix (F (μ₀ + ν)) p) ∘L eL))
      z := e.symm.hasFDerivAt.comp z ((hFp_VF (μ₀ + ν) p hmem).1.comp z (e.hasFDerivAt.const_add
      (x_eq (μ₀ + ν))))
    have hmat : prodFDerivMatrix (h ν) z = Pinv * prodFDerivMatrix (F (μ₀ + ν)) p * P :=
      prodMatrixCLM_injective <| by
        rw [prodFDerivMatrix_def, hhz.fderiv, prodMatrixCLM_prodCLMMatrix, prodMatrixCLM_mul,
          prodMatrixCLM_mul, prodMatrixCLM_prodCLMMatrix, prodMatrixCLM_prodCLMMatrix,
          ContinuousLinearMap.comp_assoc]
    rw [hmat, trace_mul_comm (Pinv * prodFDerivMatrix (F (μ₀ + ν)) p) P, ← Matrix.mul_assoc P
      Pinv, hPP', Matrix.one_mul]
  have hcse : hopfCrossSpeed h 0 (0, 0) = hopfCrossSpeed F μ₀ p₀ := by
    have htr_F := hopfCrossSpeed_eq_of_branch (hF_cd.of_le (by norm_num)) hJ_det hx0
      (hxc4.differentiableAt (by norm_num)) hx_ev
    have htr_h := hopfCrossSpeed_eq_of_branch (hh_cd.of_le (by norm_num))
      (by rw [hh_J]; simp [det_fin_two, hHopf.1.ne'])
      (x := fun _ ↦ (0, 0)) rfl (differentiableAt_const (0, 0)) hh_zero
    have htend : Tendsto (fun ν : ℝ ↦ (μ₀ + ν, x_eq (μ₀ + ν))) (𝓝 0) (𝓝 (μ₀, p₀)) :=
      hμt0.prodMk_nhds ((hx0 ▸ hxc4.continuousAt.tendsto).comp hμt0)
    have htr_ev : (fun ν ↦ (prodFDerivMatrix (h ν) (0, 0)).trace) =ᶠ[𝓝 (0 : ℝ)] fun ν ↦
        (prodFDerivMatrix (F (μ₀ + ν)) (x_eq (μ₀ + ν))).trace :=
      (htend.eventually (hVFo.mem_nhds hmVF)).mono fun ν hν ↦ by
        simpa only [show e (0, 0) = 0 from map_zero e, add_zero] using hsim ν (0, 0)
          (by rw [show e (0, 0) = 0 from map_zero e, add_zero]; exact hν)
    have htrFs : HasDerivAt (fun ν ↦ (prodFDerivMatrix (F (μ₀ + ν)) (x_eq (μ₀ + ν))).trace) (2 *
        hopfCrossSpeed F μ₀ p₀) 0 := by
      simpa only [Function.comp_def, mul_one, one_smul] using
        (by simpa only [add_zero] using htr_F : HasDerivAt _ _ (μ₀ + 0)).scomp 0
          ((hasDerivAt_id' 0).const_add μ₀)
    linarith [(htr_h.congr_of_eventuallyEq htr_ev.symm).unique htrFs]
  have hcsh : hopfCrossSpeed h 0 (0, 0) ≠ 0 := hcse.symm ▸ hcross
  obtain ⟨δ_h, ν, T, Γ, hδh, hν₀, hT₀, hν_cd, hT_cd, hν_d1, hT_d1, hν_d2, hΓ_cdOn, hΓ₀, hΓ_d1,
    hΓ_d2, hΓ_per, hΓ_nc, hΓ_small⟩ := exists_canonicalHopf_return_branch hh_cd hh_zero hh_J
    hHopf.1 hcsh
  obtain ⟨hI_cd, hI₀, hI_d1, hI_d2⟩ := integral_trace_canonicalHopf_return_branch hh_cd hh_zero
    hh_J hHopf.1 hcsh hδh hν₀ hT₀ hν_cd hT_cd hν_d1 hT_d1 hν_d2 hΓ_cdOn hΓ₀ hΓ_d1 hΓ_d2 (fun r hr
    ↦ (hΓ_per r hr).1) hΓ_small
  let μ : ℝ → ℝ := fun r ↦ μ₀ + ν r; let γ : ℝ → ℝ → ℝ × ℝ := fun r t ↦ x_eq (μ r) + e (Γ r t)
  have hμ₀ : μ 0 = μ₀ := (by simp [μ, hν₀])
  have hμ_cd : ContDiffAt ℝ 3 μ 0 := contDiffAt_const.add hν_cd
  have hμ_d1 : deriv μ 0 = 0 := (((hν_cd.differentiableAt (by norm_num)).hasDerivAt.congr_deriv
    hν_d1).const_add μ₀).deriv
  have hμ_d2 : iteratedDeriv 2 μ 0 = -2 * L / hopfCrossSpeed F μ₀ p₀ := by
    have h1 : deriv (deriv ν) 0 = iteratedDeriv 2 ν 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv μ = deriv ν from funext fun _ ↦
      deriv_const_add _, h1, hν_d2, hlye, hcse]
  obtain ⟨Ux, hUx, hxc⟩ := (hxc4.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).contDiffOn le_rfl
    (by simp); obtain ⟨Uμ, hUμ, hμc⟩ := hμ_cd.contDiffOn (m := 3) le_rfl (by simp)
  obtain ⟨ρ_VF, hρ_VF, hbVF⟩ := Metric.mem_nhds_iff.mp (hVFo.mem_nhds hmVF)
  have hμt : Tendsto μ (𝓝 0) (𝓝 μ₀) := hμ₀ ▸ hμ_cd.continuousAt.tendsto
  have hxμt : Tendsto (fun r ↦ x_eq (μ r)) (𝓝 0) (𝓝 p₀) := hx0 ▸ hxc4.continuousAt.tendsto.comp
    hμt
  have hsm (ρ : ℝ) (hρ : 0 < ρ) : ∀ᶠ r in 𝓝 (0 : ℝ), |μ r - μ₀| < ρ ∧ ∀ t : ℝ, ‖γ r t - p₀‖ < ρ
      := by
    obtain ⟨δ_g, ⟨hδgp, _⟩, hΓ_ρ⟩ := hΓ_small (ρ / (2 * (‖eL‖ + 1))) (by positivity)
    filter_upwards [ball_mem_nhds (0 : ℝ) hδgp, hμt.eventually (ball_mem_nhds μ₀ hρ),
      hxμt.eventually (ball_mem_nhds p₀ (half_pos hρ))] with r hr hμr hxr
    refine ⟨mem_ball.mp hμr, fun t ↦ ?_⟩
    calc ‖γ r t - p₀‖ = ‖(x_eq (μ r) - p₀) + e (Γ r t)‖ := by dsimp [γ]; congr 1; abel
      _ ≤ ‖x_eq (μ r) - p₀‖ + ‖e (Γ r t)‖ := norm_add_le _ _
      _ < ρ / 2 + ρ / 2 := add_lt_add (by simpa [mem_ball, dist_eq_norm] using hxr)
          (cle_lt_half e (hΓ_ρ r hr t))
      _ = ρ := add_halves ρ
  obtain ⟨δ, hδ, hbδ⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem (ball_mem_nhds (0 : ℝ) hδh)
    (inter_mem hUμ (hμt.eventually hUx))) (hsm ρ_VF hρ_VF))
  have hγV (r) (hr : r ∈ ball (0 : ℝ) δ) (t : ℝ) : (μ r, γ r t) ∈ V_F := hbVF <| by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [Real.dist_eq]; exact (hbδ hr).2.1,
        by rw [dist_eq_norm]; exact (hbδ hr).2.2 t⟩
  have hγc : ContDiffOn ℝ 3 (fun q : ℝ × ℝ ↦ γ q.1 q.2) (ball 0 δ ×ˢ univ) := by
    have hμW : ContDiffOn ℝ 3 (fun q : ℝ × ℝ ↦ μ q.1) (ball 0 δ ×ˢ univ) := (hμc.mono fun _ hr ↦
      (hbδ hr).1.2.1).comp contDiffOn_fst fun _ hq ↦ hq.1
    exact (hxc.comp hμW fun _ hq ↦ (hbδ hq.1).1.2.2).add (e.contDiff.comp_contDiffOn
      (hΓ_cdOn.mono (prod_mono (fun _ hr ↦ (hbδ hr).1.1) Subset.rfl)))
  have hγ0 (t : ℝ) : γ 0 t = p₀ := by
    dsimp only [γ]; rw [hμ₀, hx0, hΓ₀ t, show e (0, 0) = 0 from map_zero e, add_zero]
  have hγ_orb (r) (hr : r ∈ ball (0 : ℝ) δ) : 0 < T r ∧ Function.Periodic (γ r) (T r) ∧ γ r 0 =
      x_eq (μ r) + r • e₁ ∧ ∀ t : ℝ, HasDerivAt (γ r) (F (μ r) (γ r t)) t := by
    obtain ⟨hTp, hper, h0, hode, _⟩ := hΓ_per r (hbδ hr).1.1
    refine ⟨hTp, fun t ↦ by dsimp only [γ]; rw [hper t], ?_, fun t ↦ ?_⟩
    · dsimp only [γ]; rw [h0, show ((r : ℝ), (0 : ℝ)) = r • ((1 : ℝ), (0 : ℝ)) by ext <;> simp,
        map_smul, show e (1, 0) = e₁ by ext <;> simp [e]]
    · exact ((e.hasFDerivAt.comp_hasDerivAt t (hode t)).const_add (x_eq (μ r))).congr_deriv
        (by dsimp only [h, μ, γ]; exact e.apply_symm_apply _)
  have hγ_nc (r) (hr : r ∈ ball (0 : ℝ) δ) (hr0 : r ≠ 0) : (∃ t₁ t₂ : ℝ, γ r t₁ ≠ γ r t₂) ∧ ∀ t :
      ℝ, γ r t ≠ x_eq (μ r) := by
    obtain ⟨⟨t₁, t₂, hne⟩, hnz⟩ := hΓ_nc r (hbδ hr).1.1 hr0
    exact ⟨⟨t₁, t₂, fun heq ↦ hne (e.injective (add_left_cancel heq))⟩, fun t heq ↦ hnz t
      ((map_eq_zero_iff e e.injective).mp (by dsimp [γ] at heq; simpa using heq))⟩
  have hγ_small (ρ) (hρ : ρ > 0) : ∃ δ' ∈ Ioo 0 δ, ∀ r ∈ ball (0 : ℝ) δ',
      |μ r - μ₀| < ρ ∧ ∀ t : ℝ, ‖γ r t - p₀‖ < ρ := by
    obtain ⟨δ_r, hδ_r, hb⟩ := Metric.mem_nhds_iff.mp (hsm ρ hρ)
    exact ⟨min δ_r (δ / 2), ⟨lt_min hδ_r (half_pos hδ), lt_of_le_of_lt (min_le_right _ _)
      (half_lt_self hδ)⟩, fun r hr ↦ hb (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp
      hr).trans_le (min_le_left _ _)))⟩
  let A : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun r t ↦ prodFDerivMatrix (F (μ r)) (γ r t)
  have hAp (r) (hr : r ∈ ball (0 : ℝ) δ) : Continuous (A r) ∧ Function.Periodic (A r) (T r) ∧ ∀ t
      : ℝ, HasFDerivAt (F (μ r)) (prodMatrixCLM (A r t)) (γ r t) := by
    obtain ⟨_, hper, _, hode⟩ := hγ_orb r hr
    have hGc : Continuous fun t : ℝ ↦ fderiv ℝ G (μ r, γ r t) ∘L ι :=
      (ContinuousLinearMap.precomp (ℝ × ℝ) ι).continuous.comp (((hGU_F.mono fun _ hq ↦ (hVFs
      hq).1).continuousOn_fderiv_of_isOpen hVFo (by norm_num)).comp_continuous
      (continuous_const.prodMk (continuous_iff_continuousAt.mpr fun t ↦ (hode t).continuousAt))
      (hγV r hr))
    refine ⟨?_, fun t ↦ by dsimp only [A]; rw [hper t],
      fun t ↦ (hFp_VF (μ r) (γ r t) (hγV r hr t)).1⟩
    rw [show A r = fun t ↦ prodCLMMatrix (fderiv ℝ G (μ r, γ r t) ∘L ι) from funext fun t ↦
      (hFp_VF (μ r) (γ r t) (hγV r hr t)).2]; exact cont_prodCLMMat hGc
  have hFl (r) (hr : r ∈ ball (0 : ℝ) δ) (hr0 : r ≠ 0) :
      (let v₀ : Fin 2 → ℝ :=
          fun i ↦ if i = 0 then (F (μ r) (γ r 0)).1 else (F (μ r) (γ r 0)).2;
        v₀ ≠ 0 ∧ TauCeti.monodromyOp (A r) (T r) 0 *ᵥ v₀ = v₀) ∧
      (TauCeti.monodromyOp (A r) (T r) 0).det = Real.exp (∫ s in (0 : ℝ)..(T r), (A r s).trace)
          := by
    obtain ⟨hAc, hAper, hA_fd⟩ := hAp r hr; obtain ⟨_, hper, _, hode⟩ := hγ_orb r hr
    obtain ⟨_, havoid⟩ := hγ_nc r hr hr0
    refine ⟨?_, TauCeti.det_monodromyOp_eq_exp_integral_trace hAc hAper 0⟩; intro v₀
    have hF_ne : F (μ r) (γ r 0) ≠ (0, 0) := fun h0 ↦ havoid 0 ((hVFs (hγV r hr 0)).2 h0)
    have hv₀_ne : v₀ ≠ 0 := fun hv ↦ hF_ne <| Prod.ext
      (by simpa [v₀] using congrFun hv 0) (by simpa [v₀] using congrFun hv 1)
    let toF2 : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun i ↦ if i = 0 then
        ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
    let w : ℝ → Fin 2 → ℝ := fun t ↦ toF2 (F (μ r) (γ r t))
    have hwd (t : ℝ) : HasDerivAt w (A r t *ᵥ w t) t := ((toF2.hasFDerivAt.comp_hasDerivAt t
      ((hA_fd t).comp_hasDerivAt t (hode t)))).congr_deriv <| by
          ext i; fin_cases i <;> simp [toF2, w, mulVec, dotProduct, Fin.sum_univ_two,
            prodMatrixCLM_apply]
    have hw_0 : w 0 = v₀ := (by ext i; fin_cases i <;> simp [w, toF2, v₀])
    exact ⟨hv₀_ne, by
      rw [TauCeti.monodromyOp_zero_right, ← hw_0, ← TauCeti.eq_dysonSeriesLeft_mulVec hAc hwd (T
        r)]; dsimp only [w]; rw [show γ r (T r) = γ r 0 by simpa using hper 0]⟩
  have htrI (r) (hr : r ∈ ball (0 : ℝ) δ) : (∫ s in (0 : ℝ)..(T r), (A r s).trace) = ∫ s in (0 :
    ℝ)..(T r), (prodFDerivMatrix (h (ν r)) (Γ r s)).trace := intervalIntegral.integral_congr fun
    s _ ↦ (hsim (ν r) (Γ r s) (hγV r hr s)).symm
  refine ⟨δ, x_eq, μ, T, γ, hδ, ⟨hx0, hxc4, hx_ev⟩, ⟨hμ₀, hT₀, hμ_cd, hT_cd, hμ_d1, hT_d1,
    hμ_d2⟩, ⟨hγc, hγ0, hγ_orb, hγ_nc⟩, hγ_small, hFl, fun hL_ne ↦ ?_⟩
  let c := -L / hopfCrossSpeed F μ₀ p₀
  have hμs : ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → 0 < (μ r - μ₀) * c := by
    simpa only [hμ₀] using ev_mul_sub_pos (hμ_cd.of_le (by norm_num)) hμ_d1 (by
      rw [hμ_d2, show -2 * L / hopfCrossSpeed F μ₀ p₀ = 2 * c by dsimp [c]; ring]
      nlinarith [sq_pos_of_ne_zero (div_ne_zero (neg_ne_zero.mpr hL_ne) hcross)])
  let I_h : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..(T r), (prodFDerivMatrix (h (ν r)) (Γ r s)).trace
  have hIp : ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → 0 < I_h r * L := by
    simpa only [hI₀, sub_zero] using ev_mul_sub_pos (hI_cd.of_le (by norm_num)) hI_d1 (by
      have h8 : 0 < 8 * Real.pi / ω := (by have := hHopf.1; positivity)
      rw [hI_d2, hlye]; nlinarith [sq_pos_of_ne_zero hL_ne])
  obtain ⟨δ_s, hδ_s, hbs⟩ := Metric.mem_nhds_iff.mp (inter_mem hμs hIp)
  refine ⟨min δ_s (δ / 2), ⟨lt_min hδ_s (half_pos hδ), lt_of_le_of_lt (min_le_right _ _)
    (half_lt_self hδ)⟩, fun r hr hr0 ↦ ?_⟩
  have hr_δ : r ∈ ball (0 : ℝ) δ := mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hr).trans
    (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)))
  obtain ⟨hside, hIL⟩ := hbs (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hr).trans_le
    (min_le_left _ _))); refine ⟨hside hr0, fun hneg ↦ ?_, fun hpos ↦ ?_⟩
  · have hIt : (∫ s in (0 : ℝ)..(T r), (A r s).trace) < 0 :=
      (htrI r hr_δ).trans_lt (by nlinarith [hIL hr0])
    exact ⟨hIt, (hFl r hr_δ hr0).2 ▸ Real.exp_pos _, (hFl r hr_δ hr0).2 ▸ Real.exp_lt_one_iff.mpr
      hIt⟩
  · have hIt : 0 < ∫ s in (0 : ℝ)..(T r), (A r s).trace :=
      (htrI r hr_δ).symm ▸ (by nlinarith [hIL hr0])
    exact ⟨hIt, (hFl r hr_δ hr0).2 ▸ Real.one_lt_exp_iff.mpr hIt⟩

/-! ### 3. Active Supercritical/Subcritical and Linear-Center Sharpness Witnesses -/

private def cubicHopf (c : ℝ) (μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (μ * p.1 - p.2 + c * p.1 * (p.1 ^ 2 + p.2 ^ 2), p.1 + μ * p.2 + c * p.2 * (p.1 ^ 2 + p.2 ^ 2))

private lemma cubicHopf_props (c : ℝ) : ContDiff ℝ 4 (fun q : ℝ × (ℝ × ℝ) ↦ cubicHopf c q.1 q.2)
    ∧ cubicHopf c 0 (0, 0) = (0, 0) ∧ prodFDerivMatrix (cubicHopf c 0) (0, 0) = stdHopfMatrix 1 ∧
    hopfCrossSpeed (cubicHopf c) 0 (0, 0) = 1 := by
  let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ; let π₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hcd : ContDiff ℝ 4 (fun q : ℝ × (ℝ × ℝ) ↦ cubicHopf c q.1 q.2) := by
    dsimp [cubicHopf]; fun_prop
  have hfd_μ (μ : ℝ) : HasFDerivAt (cubicHopf c μ) ((μ • π₁ - π₂).prod (π₁ + μ • π₂)) (0, 0) :=
      by
    let L := (μ • π₁ - π₂).prod (π₁ + μ • π₂)
    let q : ℝ × ℝ → ℝ := fun p ↦ c * (p.1 ^ 2 + p.2 ^ 2)
    have hq : DifferentiableAt ℝ q (0, 0) := (by dsimp [q]; fun_prop)
    rw [show cubicHopf c μ = fun p ↦ L p + q p • p by
      funext ⟨x, y⟩; ext <;> simp [cubicHopf, L, q, π₁, π₂] <;> ring]
    exact (L.hasFDerivAt.add (hq.hasFDerivAt.smul (hasFDerivAt_id (0, 0)))).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [L, q])
  have hJ : prodFDerivMatrix (cubicHopf c 0) (0, 0) = stdHopfMatrix 1 := by
    rw [prodFDerivMatrix_def, (hfd_μ 0).fderiv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [prodCLMMatrix_apply, π₁, π₂]
  have hbr := hopfCrossSpeed_eq_of_branch (hcd.of_le (by norm_num)).contDiffAt
    (by rw [hJ]; simp [det_fin_two]) (x := fun _ ↦ (0, 0)) rfl (differentiableAt_const _)
    (.of_forall fun _ ↦ by simp [cubicHopf])
  have htr_μ (μ : ℝ) : (prodFDerivMatrix (cubicHopf c μ) (0, 0)).trace = 2 * μ := by
    rw [prodFDerivMatrix_def, (hfd_μ μ).fderiv, trace_prodCLMMatrix]; simp [π₁, π₂]; ring
  simp_rw [htr_μ] at hbr
  exact ⟨hcd, by simp [cubicHopf], hJ,
    by linarith [hbr.unique (by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 2)]⟩

/-- **Active supercritical and subcritical Hopf family witnesses**: `F_sup` (`Re(c₁) = -1 < 0`)
and `F_sub` (`Re(c₁) = 1 > 0`) yield `0 < μ_sup r`, `0 < det M_sup < 1` vs `μ_sub r < 0`,
`1 < det M_sub`. -/
theorem supercritical_and_subcritical_hopf_family_witness :
    let F_sup : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun μ p ↦ (μ * p.1 - p.2 - p.1 * (p.1 ^ 2 + p.2 ^ 2),
        p.1 + μ * p.2 - p.2 * (p.1 ^ 2 + p.2 ^ 2))
    let F_sub : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun μ p ↦ (μ * p.1 - p.2 + p.1 * (p.1 ^ 2 + p.2 ^ 2),
        p.1 + μ * p.2 + p.2 * (p.1 ^ 2 + p.2 ^ 2))
    (∃ (δ : ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ), 0 < δ ∧ μ 0 = 0 ∧ T 0 = 2 * Real.pi ∧ ∀ r ∈
    ball (0 : ℝ) δ, r ≠ 0 → 0 < T r ∧ Function.Periodic (γ r) (T r) ∧ (∀ t : ℝ, HasDerivAt (γ r)
    (F_sup (μ r) (γ r t)) t) ∧ (∃ t₁ t₂ : ℝ, γ r t₁ ≠ γ r t₂) ∧ 0 < μ r ∧ 0 <
    (TauCeti.monodromyOp (fun t ↦ prodFDerivMatrix (F_sup (μ r)) (γ r t)) (T r) 0).det ∧
    (TauCeti.monodromyOp (fun t ↦ prodFDerivMatrix (F_sup (μ r)) (γ r t)) (T r) 0).det < 1) ∧ (∃
    (δ : ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ), 0 < δ ∧ μ 0 = 0 ∧ T 0 = 2 * Real.pi ∧ ∀ r ∈ ball
    (0 : ℝ) δ, r ≠ 0 → 0 < T r ∧ Function.Periodic (γ r) (T r) ∧ (∀ t : ℝ, HasDerivAt (γ r)
    (F_sub (μ r) (γ r t)) t) ∧ (∃ t₁ t₂ : ℝ, γ r t₁ ≠ γ r t₂) ∧ μ r < 0 ∧ 1 <
    (TauCeti.monodromyOp (fun t ↦ prodFDerivMatrix (F_sub (μ r)) (γ r t)) (T r) 0).det) := by
  intro F_sup F_sub
  let P (c : ℝ) (F_c : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) : Prop := ∃ (δ : ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ ×
      ℝ), 0 < δ ∧ μ 0 = 0 ∧ T 0 = 2 * Real.pi ∧ ∀ r ∈ ball (0 : ℝ) δ, r ≠ 0 →
        let detM := (TauCeti.monodromyOp (fun t ↦ prodFDerivMatrix (F_c (μ r)) (γ r t)) (T r)
            0).det;
        0 < T r ∧ Function.Periodic (γ r) (T r) ∧
        (∀ t : ℝ, HasDerivAt (γ r) (F_c (μ r) (γ r t)) t) ∧ (∃ t₁ t₂ : ℝ, γ r t₁ ≠ γ r t₂) ∧
        0 < μ r * (-c) ∧ 0 < detM ∧ 0 < (1 - detM) * (-c)
  have hbr {c : ℝ} {F_c : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} (heq : F_c = cubicHopf c) (hc : c ≠ 0) (hly :
      firstLyapunovGH (F_c 0) (0, 0) (1, 0) (stdHopfMatrix 1) 1 = c) : P c F_c := by
    obtain ⟨hcd, heq0, hJ, hcs⟩ := cubicHopf_props c
    have hJF : prodFDerivMatrix (F_c 0) (0, 0) = stdHopfMatrix 1 := heq ▸ hJ
    have hly' : firstLyapunovGH (F_c 0) (0, 0) (1, 0) (prodFDerivMatrix (F_c 0) (0, 0)) 1 = c :=
      hJF ▸ hly
    obtain ⟨δ, _, μ, T, γ, _, _, ⟨hμ₀, hT₀, _⟩, ⟨_, _, horb, hnc⟩, _, _, hstab⟩ :=
      exists_planar_hopf_bifurcation (F := F_c) (μ₀ := 0) (ω := 1) (p₀ := (0, 0)) (e₁ := (1, 0))
      (heq ▸ hcd.contDiffAt) (heq ▸ heq0) (hJF ▸ isHopfLinear_stdHopfMatrix one_pos) (by simp)
      (by rw [heq, hcs]; exact one_ne_zero); obtain ⟨δ₁, ⟨hδ₁p, hδ₁l⟩, hδ₁⟩ := hstab (hly' ▸ hc)
    refine ⟨δ₁, μ, T, γ, hδ₁p, hμ₀, by simpa using hT₀, fun r hr hr0 ↦ ?_⟩
    have hr_δ := mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hr).trans hδ₁l)
    obtain ⟨hs, hneg, hpos⟩ := hδ₁ r hr hr0
    rw [hly', show hopfCrossSpeed F_c 0 (0, 0) = 1 by rw [heq, hcs], sub_zero, div_one] at hs
    refine ⟨(horb r hr_δ).1, (horb r hr_δ).2.1, (horb r hr_δ).2.2.2, (hnc r hr_δ hr0).1, hs, ?_⟩
    rcases lt_or_gt_of_ne hc with hn | hp
    · obtain ⟨_, hd0, hd1⟩ := hneg (hly' ▸ hn)
      exact ⟨hd0, mul_pos (sub_pos.mpr hd1) (neg_pos.mpr hn)⟩
    · have hd1 := (hpos (hly' ▸ hp)).2
      exact ⟨by linarith, mul_pos_of_neg_of_neg (sub_neg.mpr hd1) (neg_neg_of_pos hp)⟩
  constructor
  · obtain ⟨δ, μ, T, γ, hδ, hμ₀, hT₀, h⟩ := hbr (F_c := F_sup) (c := -1)
      (by funext μ ⟨x, y⟩; ext <;> simp [F_sup, cubicHopf] <;> ring) (by norm_num)
      (by rw [show F_sup 0 = supercriticalHopfField by funext ⟨x, y⟩; ext <;> simp [F_sup]]
          exact supercriticalHopfField_lyapunov_witness.2.2.1)
    exact ⟨δ, μ, T, γ, hδ, hμ₀, hT₀, fun r hr hr0 ↦
      let ⟨hTp, hper, hode, hnc, hside, hd0, hd1⟩ := h r hr hr0
      ⟨hTp, hper, hode, hnc, by linarith, hd0, by linarith⟩⟩
  · obtain ⟨δ, μ, T, γ, hδ, hμ₀, hT₀, h⟩ := hbr (F_c := F_sub) (c := 1)
      (by funext μ ⟨x, y⟩; ext <;> simp [F_sub, cubicHopf]) one_ne_zero
      (by rw [show F_sub 0 = subcriticalHopfField by funext ⟨x, y⟩; ext <;> simp [F_sub]]
          exact subcriticalHopfField_lyapunov_witness.2.2.1)
    exact ⟨δ, μ, T, γ, hδ, hμ₀, hT₀, fun r hr hr0 ↦
      let ⟨hTp, hper, hode, hnc, hside, _, hd1⟩ := h r hr hr0
      ⟨hTp, hper, hode, hnc, by linarith, by linarith⟩⟩

/-- **Degenerate linear-center sharpness witness (`Re(c₁) = 0`)**: every nonconstant periodic
orbit of `F_lin μ (x, y) = (μ x - y, x + μ y)` forces `μ = 0` and `det M = 1`. -/
theorem linear_center_hopf_sharpness :
    let F_lin : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun μ p ↦ (μ * p.1 - p.2, p.1 + μ * p.2)
    IsHopfLinear (prodFDerivMatrix (F_lin 0) (0, 0)) 1 ∧ hopfCrossSpeed F_lin 0 (0, 0) = 1 ∧
    firstLyapunovGH (F_lin 0) (0, 0) (1, 0) (prodFDerivMatrix (F_lin 0) (0, 0)) 1 = 0 ∧ (∀ (μ T :
    ℝ) (γ : ℝ → ℝ × ℝ), 0 < T → Function.Periodic γ T → (∀ t : ℝ, HasDerivAt γ (F_lin μ (γ t)) t)
    → (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) → μ = 0 ∧ (TauCeti.monodromyOp (fun t ↦ prodFDerivMatrix (F_lin
    μ) (γ t)) T 0).det = 1) ∧ (∀ r : ℝ, r ≠ 0 →
        let γ_r : ℝ → ℝ × ℝ := fun t ↦ (r * Real.cos t, r * Real.sin t)
        IsPeriodicOrbit (F_lin 0) (2 * Real.pi) γ_r ∧ (∃ t₁ t₂ : ℝ, γ_r t₁ ≠ γ_r t₂) ∧
    (TauCeti.monodromyOp (fun t ↦ prodFDerivMatrix (F_lin 0) (γ_r t)) (2 * Real.pi) 0).det = 1)
    := by
  intro F_lin; let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ; let π₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have heq_lin : F_lin = cubicHopf 0 := (by funext μ ⟨x, y⟩; ext <;> simp [F_lin, cubicHopf])
  obtain ⟨_, _, hJ, hcs⟩ := cubicHopf_props 0
  have hJ_lin : prodFDerivMatrix (F_lin 0) (0, 0) = stdHopfMatrix 1 := heq_lin ▸ hJ
  have hA0 (p : ℝ × ℝ) : prodFDerivMatrix (F_lin 0) p = stdHopfMatrix 1 := by
    rw [prodFDerivMatrix_def, show F_lin 0 = (-π₂).prod π₁ by
      funext ⟨x, y⟩; ext <;> simp [F_lin, π₁, π₂], ContinuousLinearMap.fderiv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [prodCLMMatrix_apply, π₁, π₂]
  have hvert (μ T : ℝ) (γ : ℝ → ℝ × ℝ) (hT : 0 < T) (hper : Function.Periodic γ T) (hode : ∀ t :
      ℝ, HasDerivAt γ (F_lin μ (γ t)) t) (hnc : ∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) : μ = 0 ∧
      (TauCeti.monodromyOp (fun t ↦ prodFDerivMatrix (F_lin μ) (γ t)) T 0).det = 1 := by
    obtain ⟨t₁, t₂, hne⟩ := hnc
    let E t := (γ t).1 ^ 2 + (γ t).2 ^ 2; let H t := Real.exp (-2 * μ * t) * E t
    have hH_d (t : ℝ) : HasDerivAt H 0 t := by
      have hE : HasDerivAt E (2 * μ * E t) t :=
        (((π₁.hasFDerivAt.comp_hasDerivAt t (hode t)).pow 2).fun_add
          ((π₂.hasFDerivAt.comp_hasDerivAt t (hode t)).pow 2)).congr_deriv
          (by dsimp [Pi.pow_apply, E, F_lin, π₁, π₂]; ring)
      exact ((((hasDerivAt_id t).const_mul (-2 * μ)).exp).fun_mul hE).congr_deriv (by ring)
    have hHc (t : ℝ) : H t = H 0 := is_const_of_deriv_eq_zero (fun s ↦ (hH_d s).differentiableAt)
      (fun s ↦ (hH_d s).deriv) t 0
    have hE0p : 0 < E 0 := by
      by_contra hle; push Not at hle; have hγ0 (t : ℝ) : γ t = (0, 0) := by
        have ht := hHc t; simp only [H, mul_zero, Real.exp_zero, one_mul] at ht
        have hEt := nonpos_of_mul_nonpos_right (ht.trans_le hle) (Real.exp_pos _)
        exact Prod.ext (by dsimp [E] at hEt; nlinarith [sq_nonneg (γ t).1, sq_nonneg (γ t).2])
          (by dsimp [E] at hEt; nlinarith [sq_nonneg (γ t).1, sq_nonneg (γ t).2])
      exact hne ((hγ0 t₁).trans (hγ0 t₂).symm)
    have hHT := hHc T; simp only [H, mul_zero, Real.exp_zero] at hHT
    rw [show E T = E 0 by dsimp [E]; rw [show γ T = γ 0 by simpa using hper 0]] at hHT
    have h0 := congrArg Real.log (mul_right_cancel₀ hE0p.ne' hHT)
    rw [Real.log_exp, Real.log_one] at h0; obtain rfl : μ = 0 := (by nlinarith); refine ⟨rfl, ?_⟩
    rw [show (fun t ↦ prodFDerivMatrix (F_lin 0) (γ t)) = fun _ ↦ stdHopfMatrix 1 from funext fun
      t ↦ hA0 (γ t), TauCeti.det_monodromyOp_eq_exp_integral_trace continuous_const (fun _ ↦ rfl)
      0, (isHopfLinear_stdHopfMatrix one_pos).2.1]; simp
  refine ⟨hJ_lin ▸ isHopfLinear_stdHopfMatrix one_pos, heq_lin ▸ hcs, by
    rw [hJ_lin, show F_lin 0 = linearCenterField 1 by
      funext ⟨x, y⟩; ext <;> simp [F_lin, linearCenterField_apply]]
    exact (linearCenterField_lyapunov_witness one_pos).2.2.1, hvert, fun r hr0 ↦ ?_⟩
  intro γ_r
  have hper_r : Function.Periodic γ_r (2 * Real.pi) := fun t ↦ by
    dsimp only [γ_r]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hode_r (t : ℝ) : HasDerivAt γ_r (F_lin 0 (γ_r t)) t := (((Real.hasDerivAt_cos t).const_mul
    r).prodMk ((Real.hasDerivAt_sin t).const_mul r)).congr_deriv (by ext <;> simp [F_lin, γ_r])
  have hnc_r : ∃ t₁ t₂ : ℝ, γ_r t₁ ≠ γ_r t₂ := ⟨0, Real.pi, fun h ↦ hr0 (by
    have h1 := congrArg Prod.fst h; simp [γ_r] at h1; linarith)⟩
  exact ⟨⟨by positivity, hper_r, hode_r⟩, hnc_r, (hvert 0 (2 * Real.pi) γ_r (by positivity)
    hper_r hode_r hnc_r).2⟩

end ODE
