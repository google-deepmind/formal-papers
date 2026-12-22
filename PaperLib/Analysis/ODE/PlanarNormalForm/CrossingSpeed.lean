/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.PlanarNormalForm.Bautin
public import PaperLib.Analysis.ODE.PlanarNormalForm.Symmetry

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Planar Hopf Crossing Speed, Affine Conjugacy, and Higher-Order Chain-Rule Helpers

Intrinsic eigenvalue crossing speed, affine eigenbasis invariance, and higher-order parametric
integral / composition calculus helpers supporting the planar Poincaré–Andronov–Hopf theorem:

1. **Intrinsic Hopf crossing speed (`ODE.hopfCrossSpeed`)**: half the derivative of the Jacobian
   trace along the equilibrium branch, proved equal to `(1 / 2) * d/dμ|_{μ₀} Tr(D_p F(μ, x_eq μ))`
   (`ODE.hopfCrossSpeed_eq_of_branch`) and invariant under affine Hopf eigenbasis conjugation
   (`ODE.hopfCrossSpeed_conj_hopfBasisEquiv`, alongside `ODE.firstLyapunovGH_conj_hopfBasisEquiv`).
2. **Matrix and calculus helpers**: trace and inverse product matrix identities
   (`ODE.trace_prodCLMMatrix`, `ODE.prodMatrixCLM_inv_mul_cancel`,
   `ODE.prodMatrixCLM_mul_inv_cancel`), second-order Hadamard integral derivatives
   (`ODE.hadamard_integral_derivs`), and the third-order planar chain rule
   (`ODE.iteratedDeriv_three_comp`).

## Main declarations

* `ODE.hopfCrossSpeed`, `ODE.hopfCrossSpeed_def`, `ODE.hopfCrossSpeed_eq_of_branch`,
  `ODE.firstLyapunovGH_conj_hopfBasisEquiv`, `ODE.hopfCrossSpeed_conj_hopfBasisEquiv`.
* `ODE.trace_prodCLMMatrix`, `ODE.prodMatrixCLM_inv_mul_cancel`,
  `ODE.prodMatrixCLM_mul_inv_cancel`.
* `ODE.hadamard_integral_derivs`, `ODE.iteratedDeriv_three_comp`.

## References

* Peter Ashwin, Claire Postlethwaite, Jan Sieber, *Local interaction of two systems with
  saddle-node bifurcations: mutualistic and mixed cases*, arXiv:2605.03557 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped NNReal

namespace ODE

/-! ### 1. Hopf Crossing Speed and Affine Eigenbasis Invariance -/

section CrossingSpeedAndConjugacy

/-- Real-part eigenvalue crossing speed `d/dμ|_{μ₀} Re(λ(μ))` at a non-degenerate equilibrium
`(μ₀, p₀)` of a `1`-parameter planar family `F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)`, defined intrinsically as
`(1 / 2) * (∂_μ Tr(D_p F) + Tr(D_p^2 F(-(D_p F)⁻¹ ∂_μ F, ·)))`. -/
def hopfCrossSpeed (F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (μ₀ : ℝ) (p₀ : ℝ × ℝ) : ℝ :=
  let J := prodFDerivMatrix (F μ₀) p₀
  let v := -(prodMatrixCLM J⁻¹ (deriv (fun μ ↦ F μ p₀) μ₀))
  (1 / 2 : ℝ) *
    (deriv (fun μ ↦ (prodFDerivMatrix (F μ) p₀).trace) μ₀ +
      ((fderiv ℝ (fderiv ℝ (F μ₀)) p₀ v (1, 0)).1 +
        (fderiv ℝ (fderiv ℝ (F μ₀)) p₀ v (0, 1)).2))

theorem hopfCrossSpeed_def (F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (μ₀ : ℝ) (p₀ : ℝ × ℝ) :
    hopfCrossSpeed F μ₀ p₀ =
      let J := prodFDerivMatrix (F μ₀) p₀
      let v := -(prodMatrixCLM J⁻¹ (deriv (fun μ ↦ F μ p₀) μ₀))
      (1 / 2 : ℝ) *
        (deriv (fun μ ↦ (prodFDerivMatrix (F μ) p₀).trace) μ₀ +
          ((fderiv ℝ (fderiv ℝ (F μ₀)) p₀ v (1, 0)).1 +
            (fderiv ℝ (fderiv ℝ (F μ₀)) p₀ v (0, 1)).2)) := rfl

/-- Trace formula `(ODE.prodCLMMatrix L).trace = (L (1, 0)).1 + (L (0, 1)).2`. -/
theorem trace_prodCLMMatrix (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    (prodCLMMatrix L).trace = (L (1, 0)).1 + (L (0, 1)).2 := by
  rw [Matrix.trace_fin_two]
  simp [prodCLMMatrix_apply]

/-- Left-inverse cancellation `prodMatrixCLM J⁻¹ (prodMatrixCLM J v) = v` when `J.det ≠ 0`. -/
theorem prodMatrixCLM_inv_mul_cancel {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : J.det ≠ 0)
    (v : ℝ × ℝ) : prodMatrixCLM J⁻¹ (prodMatrixCLM J v) = v := by
  rw [← ContinuousLinearMap.comp_apply, ← prodMatrixCLM_mul,
    Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hJ), prodMatrixCLM_one]
  rfl

/-- Right-inverse cancellation `prodMatrixCLM J (prodMatrixCLM J⁻¹ v) = v` when `J.det ≠ 0`. -/
theorem prodMatrixCLM_mul_inv_cancel {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : J.det ≠ 0)
    (v : ℝ × ℝ) : prodMatrixCLM J (prodMatrixCLM J⁻¹ v) = v := by
  rw [← ContinuousLinearMap.comp_apply, ← prodMatrixCLM_mul,
    Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJ), prodMatrixCLM_one]
  rfl

private lemma hasDerivAt_eq_branch_of_contDiffAt {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {μ₀ : ℝ}
    {p₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2) (μ₀, p₀))
    (hdet : (prodFDerivMatrix (F μ₀) p₀).det ≠ 0)
    (hx0 : x μ₀ = p₀) (hxd : DifferentiableAt ℝ x μ₀)
    (heq : ∀ᶠ μ in 𝓝 μ₀, F μ (x μ) = 0) :
    HasDerivAt x (-(prodMatrixCLM (prodFDerivMatrix (F μ₀) p₀)⁻¹ (deriv (fun μ ↦ F μ p₀) μ₀)))
      μ₀ := by
  let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ F q.1 q.2
  have hG_diff : DifferentiableAt ℝ G (μ₀, p₀) := hF.differentiableAt (by norm_num)
  have hG_diff' : DifferentiableAt ℝ G (μ₀, x μ₀) := hx0.symm ▸ hG_diff
  have hG_x : HasDerivAt (fun μ ↦ G (μ, x μ))
      (fderiv ℝ G (μ₀, p₀) (1, deriv x μ₀)) μ₀ := by
    have hpair : HasDerivAt (fun μ ↦ (μ, x μ)) (1, deriv x μ₀) μ₀ :=
      (hasDerivAt_id' μ₀).prodMk hxd.hasDerivAt
    have hd := hG_diff'.hasFDerivAt.comp_hasDerivAt μ₀ hpair
    rwa [hx0] at hd
  have hG0 : fderiv ℝ G (μ₀, p₀) (1, deriv x μ₀) = 0 :=
    hG_x.unique ((hasDerivAt_const μ₀ (0 : ℝ × ℝ)).congr_of_eventuallyEq heq)
  have hμ : deriv (fun μ ↦ F μ p₀) μ₀ = fderiv ℝ G (μ₀, p₀) (1, 0) := by
    change deriv (fun μ ↦ G (μ, p₀)) μ₀ = fderiv ℝ G (μ₀, p₀) (1, 0)
    exact (hG_diff.hasFDerivAt.comp_hasDerivAt μ₀
      ((hasDerivAt_id' μ₀).prodMk (hasDerivAt_const μ₀ p₀))).deriv
  have hp : prodMatrixCLM (prodFDerivMatrix (F μ₀) p₀) =
      fderiv ℝ G (μ₀, p₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) := by
    rw [prodFDerivMatrix_def, prodMatrixCLM_prodCLMMatrix]
    change fderiv ℝ (G ∘ Prod.mk μ₀) p₀ = fderiv ℝ G (μ₀, p₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
    exact (hG_diff.hasFDerivAt.comp p₀ (hasFDerivAt_prodMk_right μ₀ p₀)).fderiv
  have hsplit : (1, deriv x μ₀) = ((1, (0 : ℝ × ℝ)) : ℝ × (ℝ × ℝ)) + (0, deriv x μ₀) := by
    ext <;> simp
  rw [hsplit, map_add, ← hμ,
    show fderiv ℝ G (μ₀, p₀) (0, deriv x μ₀) =
      prodMatrixCLM (prodFDerivMatrix (F μ₀) p₀) (deriv x μ₀) by rw [hp]; rfl] at hG0
  have hJv : prodMatrixCLM (prodFDerivMatrix (F μ₀) p₀) (deriv x μ₀) =
      -deriv (fun μ ↦ F μ p₀) μ₀ := eq_neg_of_add_eq_zero_right hG0
  have hdx : deriv x μ₀ =
      -(prodMatrixCLM (prodFDerivMatrix (F μ₀) p₀)⁻¹ (deriv (fun μ ↦ F μ p₀) μ₀)) := by
    have h1 := congrArg (prodMatrixCLM (prodFDerivMatrix (F μ₀) p₀)⁻¹) hJv
    rwa [prodMatrixCLM_inv_mul_cancel hdet, map_neg] at h1
  rw [← hdx]
  exact hxd.hasDerivAt

/-- **Equilibrium-branch trace derivative bridge**: along any differentiable branch `x` of
equilibria `F μ (x μ) = 0` with `x μ₀ = p₀` and `det D_p F(μ₀, p₀) ≠ 0`, the Jacobian trace
has derivative `2 * ODE.hopfCrossSpeed F μ₀ p₀` at `μ₀`. -/
theorem hopfCrossSpeed_eq_of_branch {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {μ₀ : ℝ} {p₀ : ℝ × ℝ}
    {x : ℝ → ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2) (μ₀, p₀))
    (hdet : (prodFDerivMatrix (F μ₀) p₀).det ≠ 0)
    (hx0 : x μ₀ = p₀) (hxd : DifferentiableAt ℝ x μ₀)
    (heq : ∀ᶠ μ in 𝓝 μ₀, F μ (x μ) = 0) :
    HasDerivAt (fun μ ↦ (prodFDerivMatrix (F μ) (x μ)).trace) (2 * hopfCrossSpeed F μ₀ p₀) μ₀ := by
  let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ F q.1 q.2
  let trCLM : ((ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (0, (1, 0))) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (0, (0, 1)))
  let Φ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ trCLM (fderiv ℝ G q)
  have hG_cd : ContDiffAt ℝ 1 (fderiv ℝ G) (μ₀, p₀) := hF.fderiv_right (by norm_num)
  have hΦ_cd : ContDiffAt ℝ 1 Φ (μ₀, p₀) := trCLM.contDiff.contDiffAt.comp (μ₀, p₀) hG_cd
  have hΦ_diff : DifferentiableAt ℝ Φ (μ₀, p₀) := hΦ_cd.differentiableAt one_ne_zero
  obtain ⟨U, hU_nhds, hGU⟩ := hF.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hVU, hV_open, hmemV⟩ := _root_.mem_nhds_iff.mp hU_nhds
  have hG_ev : ∀ᶠ q in 𝓝 (μ₀, p₀), DifferentiableAt ℝ G q := by
    filter_upwards [hV_open.mem_nhds hmemV] with q hq
    exact ((hGU.mono hVU).differentiableOn (by norm_num)).differentiableAt (hV_open.mem_nhds hq)
  have htrace_eq : ∀ᶠ q in 𝓝 (μ₀, p₀), (prodFDerivMatrix (F q.1) q.2).trace = Φ q := by
    filter_upwards [hG_ev] with q hq
    have hfd : fderiv ℝ (F q.1) q.2 = fderiv ℝ G q ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) := by
      change fderiv ℝ (G ∘ Prod.mk q.1) q.2 = fderiv ℝ G q ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
      exact (hq.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
    rw [prodFDerivMatrix_def, trace_prodCLMMatrix, hfd]
    rfl
  have hpair_tend : Tendsto (fun μ ↦ (μ, x μ)) (𝓝 μ₀) (𝓝 (μ₀, p₀)) :=
    continuousAt_id.tendsto.prodMk_nhds (hx0 ▸ hxd.continuousAt.tendsto)
  have h_branch_ev :
      (fun μ ↦ (prodFDerivMatrix (F μ) (x μ)).trace) =ᶠ[𝓝 μ₀] (fun μ ↦ Φ (μ, x μ)) :=
    hpair_tend.eventually htrace_eq
  have h_fix_ev :
      (fun μ ↦ (prodFDerivMatrix (F μ) p₀).trace) =ᶠ[𝓝 μ₀] (fun μ ↦ Φ (μ, p₀)) :=
    (continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds).eventually htrace_eq
  have hdx := hasDerivAt_eq_branch_of_contDiffAt hF hdet hx0 hxd heq
  set v := -(prodMatrixCLM (prodFDerivMatrix (F μ₀) p₀)⁻¹ (deriv (fun μ ↦ F μ p₀) μ₀))
  have hcomp_branch : HasDerivAt (fun μ ↦ Φ (μ, x μ)) (fderiv ℝ Φ (μ₀, p₀) (1, v)) μ₀ := by
    have hΦ_diff' : DifferentiableAt ℝ Φ (μ₀, x μ₀) := hx0.symm ▸ hΦ_diff
    have hd := hΦ_diff'.hasFDerivAt.comp_hasDerivAt μ₀ ((hasDerivAt_id μ₀).prodMk hdx)
    rwa [hx0] at hd
  have h_deriv_μ : deriv (fun μ ↦ (prodFDerivMatrix (F μ) p₀).trace) μ₀ =
      fderiv ℝ Φ (μ₀, p₀) (1, 0) := by
    rw [h_fix_ev.deriv_eq]
    exact (hΦ_diff.hasFDerivAt.comp_hasDerivAt μ₀
      ((hasDerivAt_id μ₀).prodMk (hasDerivAt_const μ₀ p₀))).deriv
  let preInr : ((ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    ContinuousLinearMap.precomp (ℝ × ℝ) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
  have hf₀_ev : fderiv ℝ (F μ₀) =ᶠ[𝓝 p₀] fun p ↦ preInr (fderiv ℝ G (μ₀, p)) := by
    have hp_ev : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ G (μ₀, p) :=
      (tendsto_const_nhds.prodMk_nhds continuousAt_id.tendsto).eventually hG_ev
    filter_upwards [hp_ev] with p hp
    change fderiv ℝ (G ∘ Prod.mk μ₀) p = preInr (fderiv ℝ G (μ₀, p))
    exact (hp.hasFDerivAt.comp p (hasFDerivAt_prodMk_right μ₀ p)).fderiv
  have hf₀_diff : HasFDerivAt (fun p ↦ fderiv ℝ G (μ₀, p))
      (fderiv ℝ (fderiv ℝ G) (μ₀, p₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) p₀ :=
    (hG_cd.differentiableAt one_ne_zero).hasFDerivAt.comp p₀ (hasFDerivAt_prodMk_right μ₀ p₀)
  have hfderiv_Fμ₀ : fderiv ℝ (fderiv ℝ (F μ₀)) p₀ v =
      fderiv ℝ (fderiv ℝ G) (μ₀, p₀) (0, v) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) := by
    have hfd := ((preInr.hasFDerivAt.comp p₀ hf₀_diff).congr_of_eventuallyEq hf₀_ev).fderiv
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ↦ L v) hfd
  have h_deriv_Φ : fderiv ℝ Φ (μ₀, p₀) = trCLM ∘L fderiv ℝ (fderiv ℝ G) (μ₀, p₀) :=
    (trCLM.hasFDerivAt.comp (μ₀, p₀) (hG_cd.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have h_val_2 : fderiv ℝ Φ (μ₀, p₀) (0, v) =
      (fderiv ℝ (fderiv ℝ (F μ₀)) p₀ v (1, 0)).1 +
        (fderiv ℝ (fderiv ℝ (F μ₀)) p₀ v (0, 1)).2 := by
    rw [h_deriv_Φ, ContinuousLinearMap.comp_apply, hfderiv_Fμ₀]
    rfl
  have hsplit : (1, v) = ((1, (0 : ℝ × ℝ)) : ℝ × (ℝ × ℝ)) + (0, v) := by ext <;> simp
  have hfinal : fderiv ℝ Φ (μ₀, p₀) (1, v) = 2 * hopfCrossSpeed F μ₀ p₀ := by
    rw [hsplit, map_add, ← h_deriv_μ, h_val_2, hopfCrossSpeed_def]
    dsimp only [v]
    ring
  rw [← hfinal]
  exact hcomp_branch.congr_of_eventuallyEq h_branch_ev

/-- **Eigenbasis conjugation invariance of `ODE.firstLyapunovGH`**: conjugating `f` by
`z ↦ e.symm (f (p₀ + e z))` for `e = hopfBasisEquiv J ω e₁ hJ he₁` leaves `firstLyapunovGH`
unchanged, placing the equilibrium at `0` with canonical linearization `stdHopfMatrix ω`. -/
theorem firstLyapunovGH_conj_hopfBasisEquiv {f : (ℝ × ℝ) → (ℝ × ℝ)} {p₀ e₁ : ℝ × ℝ}
    {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ} (hJ : IsHopfLinear J ω) (he₁ : e₁ ≠ 0) :
    let e := hopfBasisEquiv J ω e₁ hJ he₁
    firstLyapunovGH (fun z ↦ e.symm (f (p₀ + e z))) (0, 0) (1, 0) (stdHopfMatrix ω) ω =
      firstLyapunovGH f p₀ e₁ J ω := by
  intro e
  have he1 : e (1, 0) = e₁ := by ext <;> simp [e]
  have he2 : e (0, 1) = hopfBasisSecond J ω e₁ := by ext <;> simp [e]
  have he2_std : hopfBasisSecond (stdHopfMatrix ω) ω (1, 0) = (0, 1) := by
    ext <;> simp [hopfBasisSecond_apply, inv_mul_cancel₀ hJ.1.ne']
  have hdet_std : hopfBasisDet (stdHopfMatrix ω) ω (1, 0) = 1 := by
    rw [hopfBasisDet_def, he2_std]; norm_num
  have hjet : ∀ j k : ℕ,
      hopfJetFst (fun z ↦ e.symm (f (p₀ + e z))) (0, 0) (1, 0) (stdHopfMatrix ω) ω j k =
        hopfJetFst f p₀ e₁ J ω j k ∧
      hopfJetSnd (fun z ↦ e.symm (f (p₀ + e z))) (0, 0) (1, 0) (stdHopfMatrix ω) ω j k =
        hopfJetSnd f p₀ e₁ J ω j k := by
    intro j k
    have hcomp : (fun z ↦ e.symm (f (p₀ + e z))) =
        (e.symm : (ℝ × ℝ) → (ℝ × ℝ)) ∘ ((fun w ↦ f (p₀ + w)) ∘ e) := rfl
    have hid : iteratedFDeriv ℝ (j + k) (fun z ↦ e.symm (f (p₀ + e z))) (0, 0)
        (fun i : Fin (j + k) ↦ if (i : ℕ) < j then (1, 0) else (0, 1)) =
        e.symm (iteratedFDeriv ℝ (j + k) f p₀
          (fun i : Fin (j + k) ↦ if (i : ℕ) < j then e₁ else hopfBasisSecond J ω e₁)) := by
      rw [hcomp, e.symm.iteratedFDeriv_comp_left, ContinuousLinearEquiv.iteratedFDeriv_comp_right,
        ContinuousLinearMap.compContinuousMultilinearMap_coe]
      simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
      rw [show e (0, 0) = 0 from map_zero e, iteratedFDeriv_comp_add_left, add_zero]
      congr 2
      funext i
      split_ifs <;> simp [he1, he2]
    rw [hopfJetFst_def, hopfJetSnd_def, hopfJetFst_def, hopfJetSnd_def, he2_std, hid,
      hopfBasisEquiv_symm_apply]
    simp [hopfCoordFst_def, hopfCoordSnd_def, hdet_std, inv_mul_cancel₀ hJ.1.ne']
  rw [firstLyapunovGH_def, firstLyapunovGH_def]
  simp_rw [(hjet 3 0).1, (hjet 1 2).1, (hjet 2 1).2, (hjet 0 3).2,
    (hjet 1 1).1, (hjet 2 0).1, (hjet 0 2).1, (hjet 1 1).2, (hjet 2 0).2, (hjet 0 2).2]

/-- **Eigenbasis conjugation invariance of `ODE.hopfCrossSpeed`**: conjugating `F` by
`(ν, z) ↦ e.symm (F (μ₀ + ν) (p₀ + e z))` for `e = hopfBasisEquiv J ω e₁ hJ he₁` leaves
`hopfCrossSpeed` unchanged. -/
theorem hopfCrossSpeed_conj_hopfBasisEquiv {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {μ₀ : ℝ}
    {p₀ e₁ : ℝ × ℝ} {ω : ℝ}
    (hF_cd : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2) (μ₀, p₀))
    (hF_eq : F μ₀ p₀ = 0)
    (hJ : IsHopfLinear (prodFDerivMatrix (F μ₀) p₀) ω) (he₁ : e₁ ≠ 0) :
    let e := hopfBasisEquiv (prodFDerivMatrix (F μ₀) p₀) ω e₁ hJ he₁
    hopfCrossSpeed (fun ν z ↦ e.symm (F (μ₀ + ν) (p₀ + e z))) 0 (0, 0) =
      hopfCrossSpeed F μ₀ p₀ := by
  intro e
  let J := prodFDerivMatrix (F μ₀) p₀
  let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ F q.1 q.2
  have hG_cd : ContDiffAt ℝ (2 : WithTop ℕ∞) G (μ₀, p₀) := by exact_mod_cast hF_cd
  have hfd_G : HasFDerivAt (F μ₀) (fderiv ℝ G (μ₀, p₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) p₀ :=
    (hG_cd.differentiableAt (by norm_num)).hasFDerivAt.comp p₀ (hasFDerivAt_prodMk_right μ₀ p₀)
  have hp_fderiv : fderiv ℝ G (μ₀, p₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) =
      prodMatrixCLM J := by
    dsimp only [J]
    rw [prodFDerivMatrix_def, prodMatrixCLM_prodCLMMatrix, hfd_G.fderiv]
  have hfd_F₀ : HasFDerivAt (F μ₀) (prodMatrixCLM J) p₀ := hp_fderiv ▸ hfd_G
  have hJ_det : J.det ≠ 0 := by rw [hJ.2.2]; exact pow_ne_zero 2 hJ.1.ne'
  have hinv_inr : (fderiv ℝ G (μ₀, p₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    rw [hp_fderiv]
    exact .of_inverse (ContinuousLinearMap.ext (prodMatrixCLM_mul_inv_cancel hJ_det))
      (ContinuousLinearMap.ext (prodMatrixCLM_inv_mul_cancel hJ_det))
  let xEq : ℝ → ℝ × ℝ := hG_cd.implicitFunction (by norm_num) hinv_inr
  have hxEq_self : xEq μ₀ = p₀ := hG_cd.implicitFunction_apply_self (by norm_num) hinv_inr
  have hxEq_cd : ContDiffAt ℝ (2 : WithTop ℕ∞) xEq μ₀ :=
    hG_cd.contDiffAt_implicitFunction (by norm_num) hinv_inr
  have hxEq_ev : ∀ᶠ μ in 𝓝 μ₀, F μ (xEq μ) = 0 := by
    simpa [G, hF_eq] using hG_cd.eventually_apply_implicitFunction (by norm_num) hinv_inr
  let g : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun ν z ↦ e.symm (F (μ₀ + ν) (p₀ + e z))
  let zEq : ℝ → ℝ × ℝ := fun ν ↦ e.symm (xEq (μ₀ + ν) - p₀)
  have hzEq_self : zEq 0 = (0, 0) := by
    change e.symm (xEq (μ₀ + 0) - p₀) = (0, 0)
    rw [add_zero, hxEq_self, sub_self, map_zero]
    rfl
  have hzEq_diff : DifferentiableAt ℝ zEq 0 := by
    have hxEq_add : ContDiffAt ℝ (2 : WithTop ℕ∞) (fun ν : ℝ ↦ xEq (μ₀ + ν)) 0 := by
      have hxEq_cd' : ContDiffAt ℝ (2 : WithTop ℕ∞) xEq (μ₀ + 0) := by
        simpa only [add_zero] using hxEq_cd
      exact hxEq_cd'.comp 0 ((contDiffAt_const (c := μ₀)).add contDiffAt_id)
    exact e.symm.differentiableAt.comp 0
      ((hxEq_add.differentiableAt (by norm_num)).sub (differentiableAt_const p₀))
  have hzEq_ev : ∀ᶠ ν in 𝓝 (0 : ℝ), g ν (zEq ν) = 0 := by
    have hshift : Tendsto (fun ν : ℝ ↦ μ₀ + ν) (𝓝 0) (𝓝 μ₀) := by
      have h : ContinuousAt (fun ν : ℝ ↦ μ₀ + ν) 0 := continuousAt_const.add continuousAt_id
      simpa only [add_zero] using h.tendsto
    filter_upwards [hshift.eventually hxEq_ev] with ν hν
    simp [g, zEq, hν]
  have hg_cd : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ g q.1 q.2) (0, (0, 0)) := by
    have hcomp : (fun q : ℝ × (ℝ × ℝ) ↦ g q.1 q.2) =
        fun q ↦ e.symm (G (μ₀ + q.1, p₀ + e q.2)) := rfl
    rw [hcomp]
    have hfst : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ μ₀ + q.1) (0, (0, 0)) :=
      (contDiffAt_const (c := μ₀)).add contDiffAt_fst
    have hsnd : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ p₀ + e q.2) (0, (0, 0)) :=
      (contDiffAt_const (c := p₀)).add (e.contDiff.contDiffAt.comp (0, (0, 0)) contDiffAt_snd)
    have hF_cd' : ContDiffAt ℝ 2 G (μ₀ + 0, p₀ + e (0, 0)) := by
      rw [show e (0, 0) = 0 from map_zero e, add_zero, add_zero]
      exact hF_cd
    have hmid : ContDiffAt ℝ 2
        (G ∘ fun q : ℝ × (ℝ × ℝ) ↦ (μ₀ + q.1, p₀ + e q.2)) (0, (0, 0)) :=
      hF_cd'.comp (0, (0, 0)) (hfst.prodMk hsnd)
    exact e.symm.contDiff.contDiffAt.comp (0, (0, 0)) hmid
  have hg_J : prodFDerivMatrix (g 0) (0, 0) = stdHopfMatrix ω := by
    have hfd0' : HasFDerivAt (F μ₀) (prodMatrixCLM J) (p₀ + e (0, 0)) := by
      rw [show e (0, 0) = 0 from map_zero e, add_zero]
      exact hfd_F₀
    have hc : HasFDerivAt (fun z ↦ e.symm (F μ₀ (p₀ + e z)))
        ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ∘L (prodMatrixCLM J ∘L (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))))
        (0, 0) :=
      e.symm.hasFDerivAt.comp (0, 0) (hfd0'.comp (0, 0) (e.hasFDerivAt.const_add p₀))
    have hfdg : HasFDerivAt (g 0) (prodMatrixCLM (stdHopfMatrix ω)) (0, 0) := by
      change HasFDerivAt (fun z ↦ e.symm (F (μ₀ + 0) (p₀ + e z))) _ (0, 0)
      rw [add_zero]
      refine hc.congr_fderiv (ContinuousLinearMap.ext fun ⟨X, Y⟩ ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [hopfBasisEquiv_symm_prodMatrixCLM hJ he₁ X Y]
      simp [prodMatrixCLM_apply]
    rw [prodFDerivMatrix_def, hfdg.fderiv, prodCLMMatrix_prodMatrixCLM]
  have hg_det : (prodFDerivMatrix (g 0) (0, 0)).det ≠ 0 := by
    rw [hg_J]; simp [Matrix.det_fin_two, hJ.1.ne']
  have htr_F := hopfCrossSpeed_eq_of_branch hF_cd hJ_det hxEq_self
    (hxEq_cd.differentiableAt (by norm_num)) hxEq_ev
  have htr_g := hopfCrossSpeed_eq_of_branch hg_cd hg_det hzEq_self hzEq_diff hzEq_ev
  have htr_eq : (fun ν ↦ (prodFDerivMatrix (g ν) (zEq ν)).trace) =ᶠ[𝓝 0]
      fun ν ↦ (prodFDerivMatrix (F (μ₀ + ν)) (xEq (μ₀ + ν))).trace := by
    have htend : Tendsto (fun ν : ℝ ↦ (μ₀ + ν, xEq (μ₀ + ν))) (𝓝 0) (𝓝 (μ₀, p₀)) := by
      have h1 : ContinuousAt (fun ν : ℝ ↦ μ₀ + ν) 0 := continuousAt_const.add continuousAt_id
      have h2 : ContinuousAt (fun ν : ℝ ↦ xEq (μ₀ + ν)) 0 := by
        have hx0' : ContinuousAt xEq (μ₀ + 0) := by
          simpa only [add_zero] using (hxEq_cd.differentiableAt (by norm_num)).continuousAt
        exact hx0'.comp h1
      simpa only [add_zero, hxEq_self] using (h1.prodMk h2).tendsto
    obtain ⟨U, hU, hGU⟩ := hF_cd.contDiffOn (m := 2) le_rfl (by simp)
    obtain ⟨V, hVU, hV, hmV⟩ := _root_.mem_nhds_iff.mp hU
    have hdiff_ev : ∀ᶠ q in 𝓝 (μ₀, p₀), DifferentiableAt ℝ G q := by
      filter_upwards [hV.mem_nhds hmV] with q hq
      exact ((hGU.mono hVU).differentiableOn (by norm_num)).differentiableAt (hV.mem_nhds hq)
    filter_upwards [htend.eventually hdiff_ev] with ν hν
    have hF_diff : HasFDerivAt (F (μ₀ + ν)) (prodMatrixCLM (prodFDerivMatrix (F (μ₀ + ν))
        (xEq (μ₀ + ν)))) (xEq (μ₀ + ν)) := by
      have hd : HasFDerivAt (G ∘ Prod.mk (μ₀ + ν))
          (fderiv ℝ G (μ₀ + ν, xEq (μ₀ + ν)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
          (xEq (μ₀ + ν)) :=
        hν.hasFDerivAt.comp (xEq (μ₀ + ν)) (hasFDerivAt_prodMk_right (μ₀ + ν) (xEq (μ₀ + ν)))
      change HasFDerivAt (F (μ₀ + ν)) _ _ at hd
      rw [prodFDerivMatrix_def, prodMatrixCLM_prodCLMMatrix, hd.fderiv]
      exact hd
    have harg : p₀ + e (zEq ν) = xEq (μ₀ + ν) := by simp [zEq]
    have hF_diff' : HasFDerivAt (F (μ₀ + ν)) (prodMatrixCLM (prodFDerivMatrix (F (μ₀ + ν))
        (xEq (μ₀ + ν)))) (p₀ + e (zEq ν)) := harg.symm ▸ hF_diff
    have hg_diff : HasFDerivAt (g ν)
        ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ∘L
          (prodMatrixCLM (prodFDerivMatrix (F (μ₀ + ν)) (xEq (μ₀ + ν))) ∘L
            (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))) (zEq ν) :=
      e.symm.hasFDerivAt.comp (zEq ν) (hF_diff'.comp (zEq ν) (e.hasFDerivAt.const_add p₀))
    let P := prodCLMMatrix (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    let Pinv := prodCLMMatrix (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    have hPP' : P * Pinv = 1 := prodMatrixCLM_injective <| by
      rw [prodMatrixCLM_mul, prodMatrixCLM_prodCLMMatrix, prodMatrixCLM_prodCLMMatrix,
        prodMatrixCLM_one]
      exact ContinuousLinearMap.ext fun p ↦ e.apply_symm_apply p
    have hmat : prodFDerivMatrix (g ν) (zEq ν) =
        Pinv * prodFDerivMatrix (F (μ₀ + ν)) (xEq (μ₀ + ν)) * P := prodMatrixCLM_injective <| by
      rw [prodFDerivMatrix_def, hg_diff.fderiv, prodMatrixCLM_prodCLMMatrix,
        prodMatrixCLM_mul, prodMatrixCLM_mul, prodMatrixCLM_prodCLMMatrix,
        prodMatrixCLM_prodCLMMatrix, ContinuousLinearMap.comp_assoc]
    rw [hmat, Matrix.trace_mul_comm (Pinv * prodFDerivMatrix (F (μ₀ + ν)) (xEq (μ₀ + ν))) P,
      ← Matrix.mul_assoc P Pinv, hPP', Matrix.one_mul]
  have htr_F' : HasDerivAt (fun μ ↦ (prodFDerivMatrix (F μ) (xEq μ)).trace)
      (2 * hopfCrossSpeed F μ₀ p₀) (μ₀ + 0) := by simpa only [add_zero] using htr_F
  have htr_F_shift : HasDerivAt (fun ν ↦ (prodFDerivMatrix (F (μ₀ + ν)) (xEq (μ₀ + ν))).trace)
      (2 * hopfCrossSpeed F μ₀ p₀) 0 := by
    simpa only [Function.comp_def, mul_one, one_smul] using
      htr_F'.scomp 0 ((hasDerivAt_id' 0).const_add μ₀)
  have h2 := (htr_g.congr_of_eventuallyEq htr_eq.symm).unique htr_F_shift
  linarith

end CrossingSpeedAndConjugacy

/-! ### 2. Hadamard Integrals and Third-Order Chain Rule -/

section HopfCalculusHelpers

private lemma basis_decomp_prod (u : ℝ × ℝ) :
    u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by
  ext <;> simp

private lemma iteratedDeriv_two_smul {a : ℝ → ℝ} {b : ℝ → ℝ × ℝ} {r₀ : ℝ}
    (ha : ContDiffAt ℝ 2 a r₀) (hb : ContDiffAt ℝ 2 b r₀) :
    iteratedDeriv 2 (fun r ↦ a r • b r) r₀ =
      iteratedDeriv 2 a r₀ • b r₀ + (2 : ℝ) • (deriv a r₀ • deriv b r₀) +
        a r₀ • iteratedDeriv 2 b r₀ := by
  obtain ⟨U, hU, haU⟩ := ha.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hV, hbV⟩ := hb.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨W, hW_sub, hW_open, hr₀⟩ := _root_.mem_nhds_iff.mp (inter_mem hU hV)
  have hev : (fun r ↦ deriv (fun s ↦ a s • b s) r) =ᶠ[𝓝 r₀]
      fun r ↦ deriv a r • b r + a r • deriv b r := by
    filter_upwards [hW_open.mem_nhds hr₀] with r hr
    have hda : DifferentiableAt ℝ a r :=
      ((haU.mono (hW_sub.trans inter_subset_left)).differentiableOn (by norm_num)).differentiableAt
        (hW_open.mem_nhds hr)
    have hdb : DifferentiableAt ℝ b r :=
      ((hbV.mono (hW_sub.trans inter_subset_right)).differentiableOn (by norm_num)).differentiableAt
        (hW_open.mem_nhds hr)
    exact ((hda.hasDerivAt.fun_smul hdb.hasDerivAt).congr_deriv (add_comm _ _)).deriv
  have ha1 : DifferentiableAt ℝ a r₀ := (ha.differentiableAt (by norm_num))
  have hb1 : DifferentiableAt ℝ b r₀ := (hb.differentiableAt (by norm_num))
  have ha2_cd : ContDiffAt ℝ 1 (deriv a) r₀ :=
    ((ha.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).congr_of_eventuallyEq
      (.of_forall fun _ ↦ fderiv_apply_one_eq_deriv)
  have hb2_cd : ContDiffAt ℝ 1 (deriv b) r₀ :=
    ((hb.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).congr_of_eventuallyEq
      (.of_forall fun _ ↦ fderiv_apply_one_eq_deriv)
  have ha2 : DifferentiableAt ℝ (deriv a) r₀ := ha2_cd.differentiableAt one_ne_zero
  have hb2 : DifferentiableAt ℝ (deriv b) r₀ := hb2_cd.differentiableAt one_ne_zero
  have hsum : HasDerivAt (fun r ↦ deriv a r • b r + a r • deriv b r)
      ((deriv (deriv a) r₀ • b r₀ + deriv a r₀ • deriv b r₀) +
        (deriv a r₀ • deriv b r₀ + a r₀ • deriv (deriv b) r₀)) r₀ :=
    ((ha2.hasDerivAt.fun_smul hb1.hasDerivAt).fun_add
      (ha1.hasDerivAt.fun_smul hb2.hasDerivAt)).congr_deriv (by abel)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hsum.deriv,
    ← iteratedDeriv_one (f := a), ← iteratedDeriv_succ,
    ← iteratedDeriv_one (f := b), ← iteratedDeriv_succ]
  simp only [two_smul]
  abel

/-- **Second-order Hadamard integral derivative rule**: for `f : ℝ → ℝ × ℝ` of class `C²`,
`q r := ∫ s in 0..1, f (s * r)` satisfies `q 0 = f 0`, `q'(0) = (1 / 2) • f'(0)`, and
`q''(0) = (1 / 3) • f''(0)`. -/
theorem hadamard_integral_derivs {f : ℝ → ℝ × ℝ} (hf : ContDiff ℝ 2 f) :
    let q : ℝ → ℝ × ℝ := fun r ↦ ∫ s in (0 : ℝ)..1, f (s * r)
    q 0 = f 0 ∧ HasDerivAt q ((1 / 2 : ℝ) • deriv f 0) 0 ∧
      iteratedDeriv 2 q 0 = (1 / 3 : ℝ) • iteratedDeriv 2 f 0 := by
  intro q
  have hG₁ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ f (p.2 * p.1)) univ :=
    ((hf.comp (contDiff_snd.mul contDiff_fst)).of_le (by norm_num)).contDiffOn
  have hderiv1 : ∀ r : ℝ, HasDerivAt q (∫ s in (0 : ℝ)..1, s • deriv f (s * r)) r := fun r ↦ by
    have hd := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG₁
      (x₀ := r) (a := 0) (b := 1) (subset_univ _)).2
    refine hd.congr_deriv (intervalIntegral.integral_congr fun s _ ↦ ?_)
    have hyx : HasDerivAt (fun x : ℝ ↦ s * x) s r := by
      simpa only [mul_one] using (hasDerivAt_id' r).const_mul s
    have hcx : HasDerivAt (fun x ↦ f (s * x)) (s • deriv f (s * r)) r := by
      simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
        (hf.differentiable (by norm_num) (s * r)).hasDerivAt.scomp r hyx
    have hfd := ((hG₁.differentiableOn one_ne_zero).differentiableAt
      (isOpen_univ.mem_nhds (mem_univ (r, s)))).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r s))
    simpa only [Function.comp_def, smul_eq_mul] using hfd.unique hcx
  have h0 : q 0 = f 0 := by
    simp [q, intervalIntegral.integral_const]
  have hd0 : HasDerivAt q ((1 / 2 : ℝ) • deriv f 0) 0 := by
    refine (hderiv1 0).congr_deriv ?_
    simp_rw [mul_zero, intervalIntegral.integral_smul_const, integral_id]
    norm_num
  have hcd1 : ContDiff ℝ 1 (deriv f) := by
    have h := (hf.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiff_const (c := (1 : ℝ)))
    simpa [fderiv_apply_one_eq_deriv] using h
  have hG₂ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.2 • deriv f (p.2 * p.1)) univ :=
    (contDiff_snd.smul (hcd1.comp (contDiff_snd.mul contDiff_fst))).contDiffOn
  have hderiv2 : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..1, s • deriv f (s * r))
      (∫ s in (0 : ℝ)..1, (s ^ 2) • deriv (deriv f) 0) 0 := by
    have hd := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG₂
      (x₀ := 0) (a := 0) (b := 1) (subset_univ _)).2
    refine hd.congr_deriv (intervalIntegral.integral_congr fun s _ ↦ ?_)
    have hyx : HasDerivAt (fun x : ℝ ↦ s * x) s (0 : ℝ) := by
      simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul s
    have hcx : HasDerivAt (fun x ↦ s • deriv f (s * x))
        ((s ^ 2) • deriv (deriv f) 0) (0 : ℝ) := by
      have hd_df :=
        ((hcd1.differentiable one_ne_zero (s * (0 : ℝ))).hasDerivAt.scomp (0 : ℝ) hyx).const_smul s
      change HasDerivAt (fun x ↦ s • deriv f (s * x)) _ (0 : ℝ) at hd_df
      simpa only [Function.comp_def, mul_zero, smul_smul, ← sq] using hd_df
    have hfd := ((hG₂.differentiableOn one_ne_zero).differentiableAt
      (isOpen_univ.mem_nhds (mem_univ ((0 : ℝ), s)))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s))
    simpa only [Function.comp_def] using hfd.unique hcx
  have h20 : iteratedDeriv 2 q 0 = (1 / 3 : ℝ) • iteratedDeriv 2 f 0 := by
    have hdq : deriv q = fun r ↦ ∫ s in (0 : ℝ)..1, s • deriv f (s * r) :=
      funext fun r ↦ (hderiv1 r).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdq, hderiv2.deriv,
      intervalIntegral.integral_smul_const, integral_pow]
    norm_num [iteratedDeriv_succ, iteratedDeriv_one]
  exact ⟨h0, hd0, h20⟩

/-- **Third-order planar chain rule (Faà di Bruno)**: for `C^3` maps `φ : ℝ → ℝ × ℝ` and
`f : (ℝ × ℝ) → (ℝ × ℝ)`, evaluates `iteratedDeriv 3 (f ∘ φ) 0`. -/
theorem iteratedDeriv_three_comp {f : (ℝ × ℝ) → (ℝ × ℝ)} {φ : ℝ → ℝ × ℝ}
    (hf : ContDiffAt ℝ 3 f (φ 0)) (hφ : ContDiffAt ℝ 3 φ 0) :
    iteratedDeriv 3 (f ∘ φ) 0 =
      fderiv ℝ f (φ 0) (iteratedDeriv 3 φ 0) +
        (3 : ℝ) • fderiv ℝ (fderiv ℝ f) (φ 0) (deriv φ 0) (iteratedDeriv 2 φ 0) +
        iteratedFDeriv ℝ 3 f (φ 0) (fun _ ↦ deriv φ 0) := by
  have hφ_cont : ContinuousAt φ 0 := (hφ.differentiableAt (by norm_num)).continuousAt
  have hmem : ∀ᶠ r in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 f (φ r) ∧ ContDiffAt ℝ 3 φ r :=
    (hφ_cont.tendsto.eventually (hf.eventually (by simp))).and (hφ.eventually (by simp))
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  have hev_deriv : deriv (f ∘ φ) =ᶠ[𝓝 (0 : ℝ)]
      fun r ↦ (deriv φ r).1 • fderiv ℝ f (φ r) e₁ + (deriv φ r).2 • fderiv ℝ f (φ r) e₂ := by
    filter_upwards [hmem] with r ⟨hfr, hφr⟩
    have hd : HasDerivAt (f ∘ φ) (fderiv ℝ f (φ r) (deriv φ r)) r :=
      (hfr.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r
        (hφr.differentiableAt (by norm_num)).hasDerivAt
    rw [hd.deriv]
    conv_lhs => rw [basis_decomp_prod (deriv φ r)]
    simp only [map_add, map_smul, e₁, e₂]
  have hφ_cd1 : ContDiffAt ℝ 2 (deriv φ) 0 :=
    ((hφ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).congr_of_eventuallyEq
      (.of_forall fun _ ↦ fderiv_apply_one_eq_deriv)
  have ha1 : ContDiffAt ℝ 2 (fun r ↦ (deriv φ r).1) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt.comp 0 hφ_cd1
  have ha2 : ContDiffAt ℝ 2 (fun r ↦ (deriv φ r).2) 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt.comp 0 hφ_cd1
  have hb : ∀ e : ℝ × ℝ, ContDiffAt ℝ 2 (fun r ↦ fderiv ℝ f (φ r) e) 0 := fun e ↦
    (ContinuousLinearMap.apply ℝ (ℝ × ℝ) e).contDiff.contDiffAt.comp (φ 0)
      (hf.fderiv_right (by norm_num)) |>.comp 0 (hφ.of_le (by norm_num))
  have hb_term : ∀ e : ℝ × ℝ,
      deriv (fun r ↦ fderiv ℝ f (φ r) e) 0 = fderiv ℝ (fderiv ℝ f) (φ 0) (deriv φ 0) e ∧
      iteratedDeriv 2 (fun r ↦ fderiv ℝ f (φ r) e) 0 =
        iteratedFDeriv ℝ 3 f (φ 0) ![deriv φ 0, deriv φ 0, e] +
          fderiv ℝ (fderiv ℝ f) (φ 0) (iteratedDeriv 2 φ 0) e := fun e ↦ by
    let ge : (ℝ × ℝ) → (ℝ × ℝ) := fun z ↦ fderiv ℝ f z e
    have hge_cd : ContDiffAt ℝ 2 ge (φ 0) :=
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ) e).contDiff.contDiffAt.comp (φ 0)
        (hf.fderiv_right (by norm_num))
    have hge_deriv : HasDerivAt (ge ∘ φ) (fderiv ℝ (fderiv ℝ f) (φ 0) (deriv φ 0) e) 0 :=
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) e).hasFDerivAt.comp (φ 0)
        ((hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt
          0 (hφ.differentiableAt (by norm_num)).hasDerivAt
    have h2 := TauCeti.iteratedDeriv_two_comp hge_cd (hφ.of_le (by norm_num))
    have h3 : fderiv ℝ (fderiv ℝ ge) (φ 0) (deriv φ 0) (deriv φ 0) =
        iteratedFDeriv ℝ 3 f (φ 0) ![deriv φ 0, deriv φ 0, e] := by
      have htwo := iteratedFDeriv_two_apply (𝕜 := ℝ) ge (φ 0) ![deriv φ 0, deriv φ 0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at htwo
      rw [← htwo]
      change iteratedFDeriv ℝ 2 ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) e) ∘ fderiv ℝ f) (φ 0)
          ![deriv φ 0, deriv φ 0] = _
      rw [(ContinuousLinearMap.apply ℝ (ℝ × ℝ) e).iteratedFDeriv_comp_left
        (hf.fderiv_right (by norm_num)) le_rfl]
      simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_def,
        ContinuousLinearMap.apply_apply]
      symm
      rw [iteratedFDeriv_succ_apply_right,
        show Fin.init ![deriv φ 0, deriv φ 0, e] = ![deriv φ 0, deriv φ 0] from
          funext fun i ↦ by fin_cases i <;> rfl]
      rfl
    have h1 : fderiv ℝ ge (φ 0) (iteratedDeriv 2 φ 0) =
        fderiv ℝ (fderiv ℝ f) (φ 0) (iteratedDeriv 2 φ 0) e := by
      have hfd := ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) e).hasFDerivAt.comp (φ 0)
        ((hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) e) ∘ fderiv ℝ f) (φ 0)
        (iteratedDeriv 2 φ 0) = _
      exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ L (iteratedDeriv 2 φ 0)) hfd
    refine ⟨hge_deriv.deriv, ?_⟩
    change iteratedDeriv 2 (ge ∘ φ) 0 = _
    rw [h2, h3, h1]
  have hda1 : ∀ k : ℕ, k ≤ 2 → iteratedDeriv k (fun r ↦ (deriv φ r).1) 0 =
      (iteratedDeriv (k + 1) φ 0).1 := fun k hk ↦ by
    have heq : (fun r ↦ (deriv φ r).1) = (ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ deriv φ := rfl
    rw [heq, (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedDeriv_comp_left hφ_cd1 (by exact_mod_cast hk),
      iteratedDeriv_succ' (n := k) (f := φ)]
    rfl
  have hda2 : ∀ k : ℕ, k ≤ 2 → iteratedDeriv k (fun r ↦ (deriv φ r).2) 0 =
      (iteratedDeriv (k + 1) φ 0).2 := fun k hk ↦ by
    have heq : (fun r ↦ (deriv φ r).2) = (ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ deriv φ := rfl
    rw [heq, (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedDeriv_comp_left hφ_cd1 (by exact_mod_cast hk),
      iteratedDeriv_succ' (n := k) (f := φ)]
    rfl
  rw [congrFun (iteratedDeriv_succ' (n := 2) (f := f ∘ φ)) 0,
    hev_deriv.iteratedDeriv_eq 2,
    iteratedDeriv_fun_add (ha1.fun_smul (hb e₁)) (ha2.fun_smul (hb e₂)),
    iteratedDeriv_two_smul ha1 (hb e₁), iteratedDeriv_two_smul ha2 (hb e₂),
    hda1 2 le_rfl, hda2 2 le_rfl,
    ← iteratedDeriv_one (f := fun r ↦ (deriv φ r).1),
    ← iteratedDeriv_one (f := fun r ↦ (deriv φ r).2),
    hda1 1 (by norm_num), hda2 1 (by norm_num)]
  rw [(hb_term e₁).1, (hb_term e₁).2, (hb_term e₂).1, (hb_term e₂).2]
  have hsym : fderiv ℝ (fderiv ℝ f) (φ 0) (iteratedDeriv 2 φ 0) (deriv φ 0) =
      fderiv ℝ (fderiv ℝ f) (φ 0) (deriv φ 0) (iteratedDeriv 2 φ 0) :=
    (hf.isSymmSndFDerivAt (by norm_num)).eq _ _
  have hL1 : (iteratedDeriv 3 φ 0).1 • fderiv ℝ f (φ 0) e₁ +
      (iteratedDeriv 3 φ 0).2 • fderiv ℝ f (φ 0) e₂ =
      fderiv ℝ f (φ 0) (iteratedDeriv 3 φ 0) := by
    conv_rhs => rw [basis_decomp_prod (iteratedDeriv 3 φ 0)]
    simp only [map_add, map_smul, e₁, e₂]
  have hL2 : (iteratedDeriv 2 φ 0).1 • fderiv ℝ (fderiv ℝ f) (φ 0) (deriv φ 0) e₁ +
      (iteratedDeriv 2 φ 0).2 • fderiv ℝ (fderiv ℝ f) (φ 0) (deriv φ 0) e₂ =
      fderiv ℝ (fderiv ℝ f) (φ 0) (deriv φ 0) (iteratedDeriv 2 φ 0) := by
    conv_rhs => rw [basis_decomp_prod (iteratedDeriv 2 φ 0)]
    simp only [map_add, map_smul, e₁, e₂]
  have hL2' : (deriv φ 0).1 • fderiv ℝ (fderiv ℝ f) (φ 0) (iteratedDeriv 2 φ 0) e₁ +
      (deriv φ 0).2 • fderiv ℝ (fderiv ℝ f) (φ 0) (iteratedDeriv 2 φ 0) e₂ =
      fderiv ℝ (fderiv ℝ f) (φ 0) (deriv φ 0) (iteratedDeriv 2 φ 0) := by
    rw [← hsym]
    conv_rhs => rw [basis_decomp_prod (deriv φ 0)]
    simp only [map_add, map_smul, e₁, e₂]
  have hL3 : (deriv φ 0).1 • iteratedFDeriv ℝ 3 f (φ 0) ![deriv φ 0, deriv φ 0, e₁] +
      (deriv φ 0).2 • iteratedFDeriv ℝ 3 f (φ 0) ![deriv φ 0, deriv φ 0, e₂] =
      iteratedFDeriv ℝ 3 f (φ 0) (fun _ ↦ deriv φ 0) := by
    let C := iteratedFDeriv ℝ 3 f (φ 0)
    have h1 : Function.update ![deriv φ 0, deriv φ 0, e₁] 2 e₁ = ![deriv φ 0, deriv φ 0, e₁] :=
      funext fun i ↦ by fin_cases i <;> rfl
    have h2 : Function.update ![deriv φ 0, deriv φ 0, e₁] 2 e₂ = ![deriv φ 0, deriv φ 0, e₂] :=
      funext fun i ↦ by fin_cases i <;> rfl
    have hu : (fun _ : Fin 3 ↦ deriv φ 0) =
        Function.update ![deriv φ 0, deriv φ 0, e₁] 2
          ((deriv φ 0).1 • e₁ + (deriv φ 0).2 • e₂) := funext fun i ↦ by
      fin_cases i
      · rfl
      · rfl
      · change deriv φ 0 = (deriv φ 0).1 • e₁ + (deriv φ 0).2 • e₂
        exact basis_decomp_prod (deriv φ 0)
    change (deriv φ 0).1 • C ![deriv φ 0, deriv φ 0, e₁] +
        (deriv φ 0).2 • C ![deriv φ 0, deriv φ 0, e₂] = C (fun _ ↦ deriv φ 0)
    rw [hu, C.map_update_add, C.map_update_smul, C.map_update_smul, h1, h2]
  calc
    ((iteratedDeriv 3 φ 0).1 • fderiv ℝ f (φ 0) e₁ +
        (2 : ℝ) • ((iteratedDeriv 2 φ 0).1 • fderiv ℝ (fderiv ℝ f) (φ 0) (deriv φ 0) e₁) +
        (deriv φ 0).1 • (iteratedFDeriv ℝ 3 f (φ 0) ![deriv φ 0, deriv φ 0, e₁] +
          fderiv ℝ (fderiv ℝ f) (φ 0) (iteratedDeriv 2 φ 0) e₁)) +
      ((iteratedDeriv 3 φ 0).2 • fderiv ℝ f (φ 0) e₂ +
        (2 : ℝ) • ((iteratedDeriv 2 φ 0).2 • fderiv ℝ (fderiv ℝ f) (φ 0) (deriv φ 0) e₂) +
        (deriv φ 0).2 • (iteratedFDeriv ℝ 3 f (φ 0) ![deriv φ 0, deriv φ 0, e₂] +
          fderiv ℝ (fderiv ℝ f) (φ 0) (iteratedDeriv 2 φ 0) e₂))
      = ((iteratedDeriv 3 φ 0).1 • fderiv ℝ f (φ 0) e₁ +
          (iteratedDeriv 3 φ 0).2 • fderiv ℝ f (φ 0) e₂) +
        ((2 : ℝ) • ((iteratedDeriv 2 φ 0).1 • fderiv ℝ (fderiv ℝ f) (φ 0) (deriv φ 0) e₁ +
          (iteratedDeriv 2 φ 0).2 • fderiv ℝ (fderiv ℝ f) (φ 0) (deriv φ 0) e₂) +
          ((deriv φ 0).1 • fderiv ℝ (fderiv ℝ f) (φ 0) (iteratedDeriv 2 φ 0) e₁ +
          (deriv φ 0).2 • fderiv ℝ (fderiv ℝ f) (φ 0) (iteratedDeriv 2 φ 0) e₂)) +
        ((deriv φ 0).1 • iteratedFDeriv ℝ 3 f (φ 0) ![deriv φ 0, deriv φ 0, e₁] +
          (deriv φ 0).2 • iteratedFDeriv ℝ 3 f (φ 0) ![deriv φ 0, deriv φ 0, e₂]) := by
          simp only [smul_add]; abel
    _ = fderiv ℝ f (φ 0) (iteratedDeriv 3 φ 0) +
          (3 : ℝ) • fderiv ℝ (fderiv ℝ f) (φ 0) (deriv φ 0) (iteratedDeriv 2 φ 0) +
          iteratedFDeriv ℝ 3 f (φ 0) (fun _ ↦ deriv φ 0) := by
          rw [hL1, hL2, hL2', hL3,
            show (2 : ℝ) • fderiv ℝ (fderiv ℝ f) (φ 0) (deriv φ 0) (iteratedDeriv 2 φ 0) +
                fderiv ℝ (fderiv ℝ f) (φ 0) (deriv φ 0) (iteratedDeriv 2 φ 0) =
              (3 : ℝ) • fderiv ℝ (fderiv ℝ f) (φ 0) (deriv φ 0) (iteratedDeriv 2 φ 0) by
            rw [show (3 : ℝ) = 2 + 1 by norm_num, add_smul, one_smul]]

end HopfCalculusHelpers

end ODE

end
