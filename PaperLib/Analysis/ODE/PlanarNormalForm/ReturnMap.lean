/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.PlanarNormalForm.CrossingSpeed
public import PaperLib.Analysis.ODE.PlanarNormalForm.Variational

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.ODE.InitialCondition
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Planar Hopf Hadamard Return Map and Implicit-Function Periodic Branch

Hadamard return map, variational ODE evaluation through third order, and implicit-function
periodic-orbit branch extraction for canonical normalized planar `C^4` Hopf families:

1. **Directional jet and Taylor expansions**: second- and third-order directional expansions in
   canonical coordinates `(1, 0), (0, 1)` (`fderiv_fderiv_prod_expand`,
   `iteratedFDeriv_three_prod_expand`), smooth compactly supported cutoff extension around an
   equilibrium branch (`exists_cutoff_of_eq_zero`), and lower-triangular `2 × 2` invertibility
   (`lowerTriangularCLE`).
2. **Global cutoff flow variational derivatives**: first-, second-, and third-order radial
   variations `u₁, u₂, u₃` and first-order parameter variation `v` evaluated via
   `PaperLib.Analysis.ODE.PlanarNormalForm.Variational`.
3. **Canonical Hopf periodic branch (`ODE.exists_canonicalHopf_return_branch`)**: existence of `C^3`
   period and parameter branches `(ν(r), T(r))` with `ν(0) = 0`, `T(0) = 2π / ω`,
   `ν'(0) = T'(0) = 0`, `ν''(0) = -2 * Re(c₁) / α_cross`, `C^3` orbit family `(r, t) ↦ Γ r t`,
   nonconstancy and origin avoidance for `0 < |r| < δ`, and uniform smallness near `r = 0`.

## Main declarations

* `ODE.exists_canonicalHopf_return_branch`.

## References

* Peter Ashwin, Claire Postlethwaite, Jan Sieber, *Local interaction of two systems with
  saddle-node bifurcations: mutualistic and mixed cases*, arXiv:2605.03557 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped NNReal unitInterval

namespace ODE

/-! ### 1. Directional Taylor Expansions and Cutoff Helpers -/

section Helpers

private lemma hopfJet_std_eq {f : (ℝ × ℝ) → (ℝ × ℝ)} {ω : ℝ} (hω : 0 < ω) (j k : ℕ) :
    hopfJetFst f (0, 0) (1, 0) (stdHopfMatrix ω) ω j k =
      (iteratedFDeriv ℝ (j + k) f (0, 0) fun i : Fin (j + k) ↦
        if (i : ℕ) < j then (1, 0) else (0, 1)).1 ∧
    hopfJetSnd f (0, 0) (1, 0) (stdHopfMatrix ω) ω j k =
      (iteratedFDeriv ℝ (j + k) f (0, 0) fun i : Fin (j + k) ↦
        if (i : ℕ) < j then (1, 0) else (0, 1)).2 := by
  have he2 : hopfBasisSecond (stdHopfMatrix ω) ω (1, 0) = (0, 1) := by
    ext <;> simp [hopfBasisSecond_apply, inv_mul_cancel₀ hω.ne']
  have hdet : hopfBasisDet (stdHopfMatrix ω) ω (1, 0) = 1 := by
    rw [hopfBasisDet_def, he2]; norm_num
  constructor
  · rw [hopfJetFst_def, hopfCoordFst_def, he2, hdet]; simp
  · rw [hopfJetSnd_def, hopfCoordSnd_def, he2, hdet]; simp

private lemma basis_decomp_prod (u : ℝ × ℝ) :
    u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by
  ext <;> simp

private lemma fderiv_fderiv_prod_expand {f : (ℝ × ℝ) → (ℝ × ℝ)} {ω : ℝ}
    (hf : ContDiffAt ℝ 2 f (0, 0)) (hω : 0 < ω) (u w : ℝ × ℝ) :
    let F₂₀ := hopfJetFst f (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 0
    let F₁₁ := hopfJetFst f (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 1
    let F₀₂ := hopfJetFst f (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 2
    let G₂₀ := hopfJetSnd f (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 0
    let G₁₁ := hopfJetSnd f (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 1
    let G₀₂ := hopfJetSnd f (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 2
    fderiv ℝ (fderiv ℝ f) (0, 0) u w =
      (F₂₀ * u.1 * w.1 + F₁₁ * (u.1 * w.2 + u.2 * w.1) + F₀₂ * u.2 * w.2,
       G₂₀ * u.1 * w.1 + G₁₁ * (u.1 * w.2 + u.2 * w.1) + G₀₂ * u.2 * w.2) := by
  let B := fderiv ℝ (fderiv ℝ f) (0, 0)
  have hsym : B ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) = B ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) :=
    (hf.isSymmSndFDerivAt (by norm_num)).eq _ _
  have h20 : B (1, 0) (1, 0) =
      (hopfJetFst f (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 0,
       hopfJetSnd f (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 0) := by
    rw [(hopfJet_std_eq hω 2 0).1, (hopfJet_std_eq hω 2 0).2, iteratedFDeriv_two_apply]
    ext <;> simp [B]
  have h11 : B (1, 0) (0, 1) =
      (hopfJetFst f (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 1,
       hopfJetSnd f (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 1) := by
    rw [(hopfJet_std_eq hω 1 1).1, (hopfJet_std_eq hω 1 1).2, iteratedFDeriv_two_apply]
    ext <;> simp [B]
  have h02 : B (0, 1) (0, 1) =
      (hopfJetFst f (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 2,
       hopfJetSnd f (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 2) := by
    rw [(hopfJet_std_eq hω 0 2).1, (hopfJet_std_eq hω 0 2).2, iteratedFDeriv_two_apply]
    ext <;> simp [B]
  have hexp : B u w = (u.1 * w.1) • B (1, 0) (1, 0) +
      (u.1 * w.2 + u.2 * w.1) • B (1, 0) (0, 1) + (u.2 * w.2) • B (0, 1) (0, 1) := by
    conv_lhs => rw [basis_decomp_prod u, basis_decomp_prod w]
    simp only [map_add, map_smul, add_apply, smul_apply, hsym]
    module
  rw [hexp, h20, h11, h02]
  ext <;> simp <;> ring

private lemma iteratedFDeriv_three_prod_expand {f : (ℝ × ℝ) → (ℝ × ℝ)} {ω : ℝ}
    (hf : ContDiffAt ℝ 3 f (0, 0)) (hω : 0 < ω) (u : ℝ × ℝ) :
    let F₃₀ := hopfJetFst f (0, 0) (1, 0) (stdHopfMatrix ω) ω 3 0
    let F₂₁ := hopfJetFst f (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 1
    let F₁₂ := hopfJetFst f (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 2
    let F₀₃ := hopfJetFst f (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 3
    let G₃₀ := hopfJetSnd f (0, 0) (1, 0) (stdHopfMatrix ω) ω 3 0
    let G₂₁ := hopfJetSnd f (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 1
    let G₁₂ := hopfJetSnd f (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 2
    let G₀₃ := hopfJetSnd f (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 3
    iteratedFDeriv ℝ 3 f (0, 0) (fun _ ↦ u) =
      (F₃₀ * u.1 ^ 3 + 3 * F₂₁ * u.1 ^ 2 * u.2 + 3 * F₁₂ * u.1 * u.2 ^ 2 + F₀₃ * u.2 ^ 3,
       G₃₀ * u.1 ^ 3 + 3 * G₂₁ * u.1 ^ 2 * u.2 + 3 * G₁₂ * u.1 * u.2 ^ 2 + G₀₃ * u.2 ^ 3) := by
  let C := iteratedFDeriv ℝ 3 f (0, 0)
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  have hperm : ∀ v w z : ℝ × ℝ, ∀ perm : Equiv.Perm (Fin 3),
      C (![v, w, z] ∘ perm) = C ![v, w, z] := fun v w z perm ↦
    ODE.ContDiffAt.iteratedFDeriv_comp_perm hf perm ![v, w, z]
  have hp101 : C ![e₁, e₂, e₁] = C ![e₁, e₁, e₂] := by
    have := hperm e₁ e₁ e₂ (Equiv.swap 1 2)
    rwa [show ![e₁, e₁, e₂] ∘ ⇑(Equiv.swap (1 : Fin 3) 2) = ![e₁, e₂, e₁] from
      funext fun i ↦ by fin_cases i <;> rfl] at this
  have hp011 : C ![e₂, e₁, e₁] = C ![e₁, e₁, e₂] := by
    have := hperm e₁ e₁ e₂ (Equiv.swap 0 2)
    rwa [show ![e₁, e₁, e₂] ∘ ⇑(Equiv.swap (0 : Fin 3) 2) = ![e₂, e₁, e₁] from
      funext fun i ↦ by fin_cases i <;> rfl] at this
  have hp010 : C ![e₂, e₁, e₂] = C ![e₁, e₂, e₂] := by
    have := hperm e₁ e₂ e₂ (Equiv.swap 0 1)
    rwa [show ![e₁, e₂, e₂] ∘ ⇑(Equiv.swap (0 : Fin 3) 1) = ![e₂, e₁, e₂] from
      funext fun i ↦ by fin_cases i <;> rfl] at this
  have hp001 : C ![e₂, e₂, e₁] = C ![e₁, e₂, e₂] := by
    have := hperm e₁ e₂ e₂ (Equiv.swap 0 2)
    rwa [show ![e₁, e₂, e₂] ∘ ⇑(Equiv.swap (0 : Fin 3) 2) = ![e₂, e₂, e₁] from
      funext fun i ↦ by fin_cases i <;> rfl] at this
  have hlin0 : ∀ b c : ℝ × ℝ, C ![u, b, c] = u.1 • C ![e₁, b, c] + u.2 • C ![e₂, b, c] := by
    intro b c
    have hu : ![u, b, c] = Function.update ![e₁, b, c] 0 (u.1 • e₁ + u.2 • e₂) := funext fun i ↦ by
      fin_cases i <;> [exact basis_decomp_prod u; rfl; rfl]
    rw [hu, C.map_update_add, C.map_update_smul, C.map_update_smul,
      show Function.update ![e₁, b, c] 0 e₁ = ![e₁, b, c] from
        funext fun i ↦ by fin_cases i <;> rfl,
      show Function.update ![e₁, b, c] 0 e₂ = ![e₂, b, c] from
        funext fun i ↦ by fin_cases i <;> rfl]
  have hlin1 : ∀ a c : ℝ × ℝ, C ![a, u, c] = u.1 • C ![a, e₁, c] + u.2 • C ![a, e₂, c] := by
    intro a c
    have hu : ![a, u, c] = Function.update ![a, e₁, c] 1 (u.1 • e₁ + u.2 • e₂) := funext fun i ↦ by
      fin_cases i <;> [rfl; exact basis_decomp_prod u; rfl]
    rw [hu, C.map_update_add, C.map_update_smul, C.map_update_smul,
      show Function.update ![a, e₁, c] 1 e₁ = ![a, e₁, c] from
        funext fun i ↦ by fin_cases i <;> rfl,
      show Function.update ![a, e₁, c] 1 e₂ = ![a, e₂, c] from
        funext fun i ↦ by fin_cases i <;> rfl]
  have hlin2 : ∀ a b : ℝ × ℝ, C ![a, b, u] = u.1 • C ![a, b, e₁] + u.2 • C ![a, b, e₂] := by
    intro a b
    have hu : ![a, b, u] = Function.update ![a, b, e₁] 2 (u.1 • e₁ + u.2 • e₂) := funext fun i ↦ by
      fin_cases i <;> [rfl; rfl; exact basis_decomp_prod u]
    rw [hu, C.map_update_add, C.map_update_smul, C.map_update_smul,
      show Function.update ![a, b, e₁] 2 e₁ = ![a, b, e₁] from
        funext fun i ↦ by fin_cases i <;> rfl,
      show Function.update ![a, b, e₁] 2 e₂ = ![a, b, e₂] from
        funext fun i ↦ by fin_cases i <;> rfl]
  have heq_const : (fun _ : Fin 3 ↦ u) = ![u, u, u] := funext fun i ↦ by fin_cases i <;> rfl
  have hexp : C (fun _ ↦ u) = (u.1 ^ 3) • C ![e₁, e₁, e₁] +
      (3 * u.1 ^ 2 * u.2) • C ![e₁, e₁, e₂] +
      (3 * u.1 * u.2 ^ 2) • C ![e₁, e₂, e₂] +
      (u.2 ^ 3) • C ![e₂, e₂, e₂] := by
    rw [heq_const, hlin0]
    simp_rw [hlin1, hlin2, smul_add, smul_smul, hp101, hp011, hp010, hp001]
    module
  have h30 : C ![e₁, e₁, e₁] = (hopfJetFst f (0, 0) (1, 0) (stdHopfMatrix ω) ω 3 0,
      hopfJetSnd f (0, 0) (1, 0) (stdHopfMatrix ω) ω 3 0) := by
    rw [(hopfJet_std_eq hω 3 0).1, (hopfJet_std_eq hω 3 0).2,
      show (fun i : Fin 3 ↦ if (i : ℕ) < 3 then e₁ else e₂) = ![e₁, e₁, e₁] from
        funext fun i ↦ by fin_cases i <;> rfl]
  have h21 : C ![e₁, e₁, e₂] = (hopfJetFst f (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 1,
      hopfJetSnd f (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 1) := by
    rw [(hopfJet_std_eq hω 2 1).1, (hopfJet_std_eq hω 2 1).2,
      show (fun i : Fin 3 ↦ if (i : ℕ) < 2 then e₁ else e₂) = ![e₁, e₁, e₂] from
        funext fun i ↦ by fin_cases i <;> rfl]
  have h12 : C ![e₁, e₂, e₂] = (hopfJetFst f (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 2,
      hopfJetSnd f (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 2) := by
    rw [(hopfJet_std_eq hω 1 2).1, (hopfJet_std_eq hω 1 2).2,
      show (fun i : Fin 3 ↦ if (i : ℕ) < 1 then e₁ else e₂) = ![e₁, e₂, e₂] from
        funext fun i ↦ by fin_cases i <;> rfl]
  have h03 : C ![e₂, e₂, e₂] = (hopfJetFst f (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 3,
      hopfJetSnd f (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 3) := by
    rw [(hopfJet_std_eq hω 0 3).1, (hopfJet_std_eq hω 0 3).2,
      show (fun i : Fin 3 ↦ if (i : ℕ) < 0 then e₁ else e₂) = ![e₂, e₂, e₂] from
        funext fun i ↦ by fin_cases i <;> rfl]
  rw [hexp, h30, h21, h12, h03]
  ext <;> simp <;> ring

private lemma exists_cutoff_of_eq_zero {h : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hh_cd : ContDiffAt ℝ 4 (fun q : ℝ × (ℝ × ℝ) ↦ h q.1 q.2) (0, (0, 0)))
    (hh_zero : ∀ᶠ ν in 𝓝 (0 : ℝ), h ν (0, 0) = (0, 0)) :
    ∃ (ρ₀ : ℝ) (hcut : ℝ × (ℝ × ℝ) → ℝ × ℝ),
      0 < ρ₀ ∧ ContDiff ℝ 4 hcut ∧ HasCompactSupport hcut ∧
      (∀ ν : ℝ, hcut (ν, (0, 0)) = (0, 0)) ∧
      (∀ q ∈ closedBall (0 : ℝ) ρ₀ ×ˢ closedBall (0 : ℝ × ℝ) ρ₀, hcut =ᶠ[𝓝 q]
        fun p : ℝ × (ℝ × ℝ) ↦ h p.1 p.2) ∧
      ContDiffOn ℝ 4 (fun p : ℝ × (ℝ × ℝ) ↦ h p.1 p.2)
        (ball (0 : ℝ) (2 * ρ₀) ×ˢ ball (0 : ℝ × ℝ) (2 * ρ₀)) := by
  let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ h q.1 q.2
  obtain ⟨U, hU, hGU⟩ := hh_cd.contDiffOn (m := 4) le_rfl (by simp)
  obtain ⟨δ₁, hδ₁, hballU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ₂, hδ₂, hballZ⟩ := Metric.mem_nhds_iff.mp hh_zero
  let R := min δ₁ δ₂
  have hR : 0 < R := lt_min hδ₁ hδ₂
  let ρ₀ := R / 4
  have hρ₀ : 0 < ρ₀ := by positivity
  let U₀ : Set (ℝ × (ℝ × ℝ)) := ball (0 : ℝ) (2 * ρ₀) ×ˢ ball (0 : ℝ × ℝ) (2 * ρ₀)
  let K₀ : Set (ℝ × (ℝ × ℝ)) := closedBall (0 : ℝ) ρ₀ ×ˢ closedBall (0 : ℝ × ℝ) ρ₀
  have hU₀_sub : U₀ ⊆ U := fun q hq ↦ hballU <| by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hq.1).trans_le (by dsimp [ρ₀]; linarith [min_le_left δ₁ δ₂]),
      (mem_ball.mp hq.2).trans_le (by dsimp [ρ₀]; linarith [min_le_left δ₁ δ₂])⟩
  have hK₀_sub : K₀ ⊆ U₀ :=
    Set.prod_mono (closedBall_subset_ball (by linarith)) (closedBall_subset_ball (by linarith))
  have hGU₀ : ContDiffOn ℝ (4 : ℕ∞) G U₀ := by exact_mod_cast hGU.mono hU₀_sub
  obtain ⟨hcut, hcut_cd, hcut_cpt, hcut_tsupp, hcut_supp, hcut_ev⟩ :=
    hGU₀.exists_contDiff_eventuallyEq_on_isCompact
      ((isCompact_closedBall (0 : ℝ) ρ₀).prod (isCompact_closedBall (0 : ℝ × ℝ) ρ₀))
      (isOpen_ball.prod isOpen_ball) hK₀_sub
  refine ⟨ρ₀, hcut, hρ₀, by exact_mod_cast hcut_cd, hcut_cpt, fun ν ↦ ?_, hcut_ev,
    hGU.mono hU₀_sub⟩
  by_cases hν : ν ∈ ball (0 : ℝ) (2 * ρ₀)
  · have hG0 : G (ν, (0, 0)) = (0, 0) :=
      hballZ (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hν).trans_le
        (by dsimp [ρ₀]; linarith [min_le_right δ₁ δ₂])))
    by_contra hne
    have hmem := hcut_supp hne
    simp only [Function.mem_support] at hmem
    exact hmem hG0
  · by_contra hne
    have hmem := hcut_tsupp (subset_tsupport hcut hne)
    exact hν hmem.1

private lemma lowerTriangularCLE {a b ω : ℝ} (ha : a ≠ 0) (hω : ω ≠ 0) :
    ((a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (b • ContinuousLinearMap.fst ℝ ℝ ℝ + ω • ContinuousLinearMap.snd ℝ ℝ ℝ)).IsInvertible := by
  let Linv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (a⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-b / (a * ω)) • ContinuousLinearMap.fst ℝ ℝ ℝ + ω⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine .of_inverse (g := Linv) (ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_)
    (ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_)
  · ext
    · simp only [Linv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
      field_simp [ha]
    · simp only [Linv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.prod_apply, smul_apply, add_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp [ha, hω]; ring
  · ext
    · simp only [Linv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
      field_simp [ha]
    · simp only [Linv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.prod_apply, smul_apply, add_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp [ha, hω]; ring

end Helpers

/-! ### 2. Global Cutoff Flow and Variational Derivatives -/

section CutoffVariational

private def cutoffProd (hcut : ℝ × (ℝ × ℝ) → ℝ × ℝ) (q : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
  (0, hcut q)

private def cutoffFlow (hcut : ℝ × (ℝ × ℝ) → ℝ × ℝ) {K : ℝ≥0}
    (hV_lip : LipschitzWith K (cutoffProd hcut)) (ν : ℝ) (z : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (globalSolution (cutoffProd hcut) hV_lip (ν, z) t).2

private lemma cutoffFlow_fst {hcut : ℝ × (ℝ × ℝ) → ℝ × ℝ} {K : ℝ≥0}
    (hV_lip : LipschitzWith K (cutoffProd hcut)) (ν : ℝ) (z : ℝ × ℝ) (t : ℝ) :
    (globalSolution (cutoffProd hcut) hV_lip (ν, z) t).1 = ν := by
  have hc : ∀ s : ℝ, HasDerivAt
      (fun r ↦ (globalSolution (cutoffProd hcut) hV_lip (ν, z) r).1) 0 s := fun s ↦
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_globalSolution (cutoffProd hcut) hV_lip (ν, z) s)
  have heq := is_const_of_deriv_eq_zero (fun s ↦ (hc s).differentiableAt)
    (fun s ↦ (hc s).deriv) t 0
  simpa only [globalSolution_zero] using heq

private lemma cutoffFlow_zero_t {hcut : ℝ × (ℝ × ℝ) → ℝ × ℝ} {K : ℝ≥0}
    (hV_lip : LipschitzWith K (cutoffProd hcut)) (ν : ℝ) (z : ℝ × ℝ) :
    cutoffFlow hcut hV_lip ν z 0 = z := by
  simp [cutoffFlow, globalSolution_zero]

private lemma cutoffFlow_deriv {hcut : ℝ × (ℝ × ℝ) → ℝ × ℝ} {K : ℝ≥0}
    (hV_lip : LipschitzWith K (cutoffProd hcut)) (ν : ℝ) (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (cutoffFlow hcut hV_lip ν z) (hcut (ν, cutoffFlow hcut hV_lip ν z t)) t := by
  have hd := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_globalSolution (cutoffProd hcut) hV_lip (ν, z) t)
  have hfst : globalSolution (cutoffProd hcut) hV_lip (ν, z) t =
      (ν, cutoffFlow hcut hV_lip ν z t) :=
    Prod.ext (cutoffFlow_fst hV_lip ν z t) rfl
  change HasDerivAt (cutoffFlow hcut hV_lip ν z) _ t at hd
  exact hd.congr_deriv (by simp [cutoffProd, hfst])

private lemma cutoffFlow_add {hcut : ℝ × (ℝ × ℝ) → ℝ × ℝ} {K : ℝ≥0}
    (hV_lip : LipschitzWith K (cutoffProd hcut)) (ν : ℝ) (z : ℝ × ℝ) (t s : ℝ) :
    cutoffFlow hcut hV_lip ν z (t + s) =
      cutoffFlow hcut hV_lip ν (cutoffFlow hcut hV_lip ν z t) s := by
  have hfst : globalSolution (cutoffProd hcut) hV_lip (ν, z) t =
      (ν, cutoffFlow hcut hV_lip ν z t) :=
    Prod.ext (cutoffFlow_fst hV_lip ν z t) rfl
  dsimp only [cutoffFlow]
  rw [globalSolution_add, hfst]

private lemma cutoffFlow_zero_z {hcut : ℝ × (ℝ × ℝ) → ℝ × ℝ} {K : ℝ≥0}
    (hV_lip : LipschitzWith K (cutoffProd hcut)) (hcut_zero : ∀ ν : ℝ, hcut (ν, (0, 0)) = (0, 0))
    (ν t : ℝ) : cutoffFlow hcut hV_lip ν (0, 0) t = (0, 0) := by
  have hconst : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ (ν, ((0 : ℝ), (0 : ℝ))))
      (cutoffProd hcut (ν, (0, 0))) s := fun s ↦
    (hasDerivAt_const s (ν, ((0 : ℝ), (0 : ℝ)))).congr_deriv (by
      rw [cutoffProd, hcut_zero ν]; rfl)
  have heq := eq_globalSolution (cutoffProd hcut) hV_lip hconst
  have h1 := congrArg Prod.snd (congrFun heq t)
  simpa [cutoffFlow, globalSolution_zero] using h1.symm

private lemma cutoffFlow_contDiff {hcut : ℝ × (ℝ × ℝ) → ℝ × ℝ} {K : ℝ≥0}
    (hV_lip : LipschitzWith K (cutoffProd hcut)) (hcut_cd : ContDiff ℝ 4 hcut) :
    ContDiff ℝ 4 (fun q : (ℝ × (ℝ × ℝ)) × ℝ ↦ cutoffFlow hcut hV_lip q.1.1 q.1.2 q.2) := by
  have hV_cd : ContDiff ℝ 4 (cutoffProd hcut) := contDiff_const.prodMk hcut_cd
  have hgl : ContDiff ℝ 4
      (fun q : (ℝ × (ℝ × ℝ)) × ℝ ↦ globalSolution (cutoffProd hcut) hV_lip q.1 q.2) := by
    exact_mod_cast contDiff_globalSolution (n := (3 : ℕ∞)) (cutoffProd hcut) hV_lip
      (by exact_mod_cast hV_cd)
  exact contDiff_snd.comp hgl

private lemma cutoffFlow_u1_props {hcut : ℝ × (ℝ × ℝ) → ℝ × ℝ} {K : ℝ≥0}
    (hV_lip : LipschitzWith K (cutoffProd hcut)) (hcut_cd : ContDiff ℝ 4 hcut)
    (hcut_zero : ∀ ν : ℝ, hcut (ν, (0, 0)) = (0, 0)) {ω : ℝ} (_hω : 0 < ω)
    (hf₀_J : prodFDerivMatrix (fun z ↦ hcut (0, z)) (0, 0) = stdHopfMatrix ω) :
    ContDiff ℝ 3 (fun t ↦ deriv (fun r ↦ cutoffFlow hcut hV_lip 0 (r, 0) t) 0) ∧
      (∀ t : ℝ, HasDerivAt (fun t ↦ deriv (fun r ↦ cutoffFlow hcut hV_lip 0 (r, 0) t) 0)
        (prodMatrixCLM (stdHopfMatrix ω)
          (deriv (fun r ↦ cutoffFlow hcut hV_lip 0 (r, 0) t) 0)) t) ∧
      (∀ t : ℝ, 0 ≤ t →
        deriv (fun r ↦ cutoffFlow hcut hV_lip 0 (r, 0) t) 0 =
          (Real.cos (ω * t), Real.sin (ω * t))) := by
  let Φ := cutoffFlow hcut hV_lip
  let u₁ : ℝ → ℝ × ℝ := fun t ↦ deriv (fun r ↦ Φ 0 (r, 0) t) 0
  let f₀ : (ℝ × ℝ) → (ℝ × ℝ) := fun z ↦ hcut (0, z)
  have hf₀_cd : ContDiff ℝ 4 f₀ := hcut_cd.comp (contDiff_const.prodMk contDiff_id)
  have hPhi_cd := cutoffFlow_contDiff hV_lip hcut_cd
  have hG₁_cd : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ Φ 0 (p.1, 0) p.2) :=
    hPhi_cd.comp ((contDiff_const.prodMk (contDiff_fst.prodMk contDiff_const)).prodMk contDiff_snd)
  have hu₁_cd : ContDiff ℝ 3 u₁ := by
    have hfd : u₁ = fun t ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ Φ 0 (p.1, 0) p.2) (0, t) (1, 0) :=
      funext fun t ↦ by
        have hp : HasDerivAt (fun r : ℝ ↦ (r, t)) (1, 0) (0 : ℝ) :=
          (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t)
        have hd := ((hG₁_cd.differentiable (by norm_num) ((0 : ℝ), t)).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) hp).deriv
        simpa only [Function.comp_def, u₁] using hd
    rw [hfd]
    exact ((hG₁_cd.fderiv_right (by norm_num)).comp (contDiff_const.prodMk contDiff_id)).clm_apply
      contDiff_const
  have hu₁_ode : ∀ t : ℝ, HasDerivAt u₁ (prodMatrixCLM (stdHopfMatrix ω) (u₁ t)) t := fun t ↦ by
    have hcomm := deriv_deriv_comm (t := t) (x := (0 : ℝ))
      (g := fun q : ℝ × ℝ ↦ Φ 0 (q.2, 0) q.1)
      (hG₁_cd.comp (contDiff_snd.prodMk contDiff_fst) |>.of_le (by norm_num) |>.contDiffAt)
    have hrhs_fn : (fun r ↦ deriv (fun s ↦ Φ 0 (r, 0) s) t) = fun r ↦ f₀ (Φ 0 (r, 0) t) :=
      funext fun r ↦ (cutoffFlow_deriv hV_lip 0 (r, 0) t).deriv
    have h_fderiv_f₀ : HasFDerivAt f₀ (prodMatrixCLM (stdHopfMatrix ω)) (0, 0) := by
      have hf := (hf₀_cd.differentiable (by norm_num) (0, 0)).hasFDerivAt
      rwa [show fderiv ℝ f₀ (0, 0) = prodMatrixCLM (stdHopfMatrix ω) by
        rw [← hf₀_J, prodFDerivMatrix_def, prodMatrixCLM_prodCLMMatrix]] at hf
    have hphi_r : HasDerivAt (fun r ↦ Φ 0 (r, 0) t) (u₁ t) 0 :=
      ((hG₁_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by norm_num) (0 : ℝ)).hasDerivAt
    have h_fderiv_f₀' : HasFDerivAt f₀ (prodMatrixCLM (stdHopfMatrix ω)) (Φ 0 (0, 0) t) := by
      dsimp only [Φ]; rw [cutoffFlow_zero_z hV_lip hcut_zero 0 t]; exact h_fderiv_f₀
    have hd_r : HasDerivAt (fun r ↦ f₀ (Φ 0 (r, 0) t))
        (prodMatrixCLM (stdHopfMatrix ω) (u₁ t)) 0 := by
      simpa only [Function.comp_def] using h_fderiv_f₀'.comp_hasDerivAt (0 : ℝ) hphi_r
    have hder : deriv u₁ t = prodMatrixCLM (stdHopfMatrix ω) (u₁ t) := by
      calc deriv u₁ t = deriv (fun s ↦ deriv (fun r ↦ Φ 0 (r, 0) s) 0) t := rfl
        _ = deriv (fun r ↦ deriv (fun s ↦ Φ 0 (r, 0) s) t) 0 := hcomm
        _ = deriv (fun r ↦ f₀ (Φ 0 (r, 0) t)) 0 := by rw [hrhs_fn]
        _ = prodMatrixCLM (stdHopfMatrix ω) (u₁ t) := hd_r.deriv
    rw [← hder]
    exact (hu₁_cd.differentiable (by norm_num) t).hasDerivAt
  have hu₁_zero : u₁ 0 = (1, 0) := by
    have h0 : (fun r ↦ Φ 0 (r, 0) 0) = fun r ↦ (r, 0) :=
      funext fun r ↦ cutoffFlow_zero_t hV_lip 0 (r, 0)
    have hpair : HasDerivAt (fun r : ℝ ↦ (r, (0 : ℝ))) (1, 0) (0 : ℝ) :=
      (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    change deriv (fun r ↦ Φ 0 (r, 0) 0) 0 = (1, 0)
    rw [h0]
    exact hpair.deriv
  have hu₁_eq : ∀ t : ℝ, 0 ≤ t → u₁ t = (Real.cos (ω * t), Real.sin (ω * t)) := fun t ht ↦ by
    have hrot := eq_rotApply_of_hasDerivAt ω (T := t) (w := u₁) (h := fun _ ↦ (0, 0))
      (fun s _ ↦ (hu₁_ode s).congr_deriv (by ext <;> simp)) continuousOn_const ⟨ht, le_rfl⟩
    rw [hrot, hu₁_zero]
    simp [rotApply_def]
  exact ⟨hu₁_cd, hu₁_ode, hu₁_eq⟩

private lemma cutoffFlow_v_T0_fst {hcut : ℝ × (ℝ × ℝ) → ℝ × ℝ} {K : ℝ≥0}
    (hV_lip : LipschitzWith K (cutoffProd hcut)) (hcut_cd : ContDiff ℝ 4 hcut)
    (hcut_zero : ∀ ν : ℝ, hcut (ν, (0, 0)) = (0, 0)) {ω : ℝ} (hω : 0 < ω)
    (hf₀_J : prodFDerivMatrix (fun z ↦ hcut (0, z)) (0, 0) = stdHopfMatrix ω) :
    ContDiff ℝ 3
        (fun q : ℝ × ℝ ↦ deriv (fun r ↦ cutoffFlow hcut hV_lip q.1 (r, 0) q.2) 0) ∧
      (deriv (fun ν ↦ deriv (fun r ↦ cutoffFlow hcut hV_lip ν (r, 0) (2 * Real.pi / ω)) 0) 0).1 =
        (2 * Real.pi / ω) * hopfCrossSpeed (fun ν z ↦ hcut (ν, z)) 0 (0, 0) := by
  let Φ := cutoffFlow hcut hV_lip
  let W : ℝ → ℝ → ℝ × ℝ := fun ν t ↦ deriv (fun r ↦ Φ ν (r, 0) t) 0
  let v : ℝ → ℝ × ℝ := fun t ↦ deriv (fun ν ↦ W ν t) 0
  let T₀ : ℝ := 2 * Real.pi / ω
  have hT₀_pos : 0 < T₀ := by positivity
  let f₀ : (ℝ × ℝ) → (ℝ × ℝ) := fun z ↦ hcut (0, z)
  have hPhi_cd := cutoffFlow_contDiff hV_lip hcut_cd
  obtain ⟨hu₁_cd, _, hu₁_eq⟩ := cutoffFlow_u1_props hV_lip hcut_cd hcut_zero hω hf₀_J
  let u₁ : ℝ → ℝ × ℝ := fun t ↦ W 0 t
  have hW_cd : ContDiff ℝ 3 (fun q : ℝ × ℝ ↦ W q.1 q.2) := by
    let H : (ℝ × ℝ) → ℝ → ℝ × ℝ := fun q s ↦ Φ q.1 (s, 0) q.2
    have hH_cd : ContDiff ℝ 4 (Function.uncurry H) :=
      hPhi_cd.comp ((contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_const)).prodMk
        contDiff_fst.snd)
    have hf : ContDiff ℝ 3 (fun q : ℝ × ℝ ↦ fderiv ℝ (H q) 0 1) :=
      (hH_cd.fderiv contDiff_const (by norm_num)).clm_apply contDiff_const
    simpa [W, H, fderiv_apply_one_eq_deriv] using hf
  let L : ℝ → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := fun ν ↦ fderiv ℝ (fun z ↦ hcut (ν, z)) (0, 0)
  have hL_cd : ContDiff ℝ 3 L := hcut_cd.fderiv contDiff_const (by norm_num)
  have hL_zero : L 0 = prodMatrixCLM (stdHopfMatrix ω) := by
    change fderiv ℝ f₀ (0, 0) = prodMatrixCLM (stdHopfMatrix ω)
    rw [← hf₀_J, prodFDerivMatrix_def, prodMatrixCLM_prodCLMMatrix]
  have hW_ode : ∀ ν t : ℝ, HasDerivAt (W ν) (L ν (W ν t)) t := fun ν t ↦ by
    have hGν_cd : ContDiff ℝ 4 (fun q : ℝ × ℝ ↦ Φ ν (q.2, 0) q.1) :=
      hPhi_cd.comp
        ((contDiff_const.prodMk (contDiff_snd.prodMk contDiff_const)).prodMk contDiff_fst)
    have hcomm := deriv_deriv_comm (t := t) (x := (0 : ℝ))
      (hGν_cd.of_le (by norm_num)).contDiffAt
    have hrhs_fn : (fun r ↦ deriv (fun s ↦ Φ ν (r, 0) s) t) =
        fun r ↦ hcut (ν, Φ ν (r, 0) t) := funext fun r ↦ (cutoffFlow_deriv hV_lip ν (r, 0) t).deriv
    have hdiff_h : Differentiable ℝ (fun z ↦ hcut (ν, z)) :=
      (hcut_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
    have hdiff_r : HasDerivAt (fun r ↦ Φ ν (r, 0) t) (W ν t) 0 :=
      ((hGν_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
        (0 : ℝ)).hasDerivAt
    have hd_r : HasDerivAt (fun r ↦ hcut (ν, Φ ν (r, 0) t)) (L ν (W ν t)) 0 := by
      have hfd := (hdiff_h (0, 0)).hasFDerivAt
      have hfd' : HasFDerivAt (fun z ↦ hcut (ν, z)) (L ν) (Φ ν (0, 0) t) := by
        dsimp only [Φ, L]; rw [cutoffFlow_zero_z hV_lip hcut_zero ν t]; exact hfd
      simpa only [Function.comp_def] using hfd'.comp_hasDerivAt (0 : ℝ) hdiff_r
    have hder : deriv (W ν) t = L ν (W ν t) := by
      calc deriv (W ν) t = deriv (fun s ↦ deriv (fun r ↦ Φ ν (r, 0) s) 0) t := rfl
        _ = deriv (fun r ↦ deriv (fun s ↦ Φ ν (r, 0) s) t) 0 := hcomm
        _ = deriv (fun r ↦ hcut (ν, Φ ν (r, 0) t)) 0 := by rw [hrhs_fn]
        _ = L ν (W ν t) := hd_r.deriv
    rw [← hder]
    exact ((hW_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by norm_num) t).hasDerivAt
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := prodCLMMatrix (deriv L 0)
  have hL_deriv : HasDerivAt L (prodMatrixCLM A₁) 0 := by
    rw [show prodMatrixCLM A₁ = deriv L 0 from prodMatrixCLM_prodCLMMatrix _]
    exact (hL_cd.differentiable (by norm_num) (0 : ℝ)).hasDerivAt
  have hv_cd : ContDiff ℝ 2 v := by
    have hfd : v = fun t ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ W q.1 q.2) (0, t) (1, 0) := funext fun t ↦ by
      have hp : HasDerivAt (fun r : ℝ ↦ (r, t)) (1, 0) (0 : ℝ) :=
        (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t)
      have hd := ((hW_cd.differentiable (by norm_num) ((0 : ℝ), t)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hp).deriv
      simpa only [Function.comp_def, v] using hd
    rw [hfd]
    exact ((hW_cd.fderiv_right (by norm_num)).comp (contDiff_const.prodMk contDiff_id)).clm_apply
      contDiff_const
  have hv_ode : ∀ t : ℝ,
      HasDerivAt v (prodMatrixCLM (stdHopfMatrix ω) (v t) + prodMatrixCLM A₁ (u₁ t)) t := by
    intro t
    have hcomm := deriv_deriv_comm (t := t) (x := (0 : ℝ))
      (g := fun q : ℝ × ℝ ↦ W q.2 q.1)
      (hW_cd.comp (contDiff_snd.prodMk contDiff_fst) |>.of_le (by norm_num) |>.contDiffAt)
    have hrhs_fn : (fun ν ↦ deriv (fun s ↦ W ν s) t) = fun ν ↦ L ν (W ν t) :=
      funext fun ν ↦ (hW_ode ν t).deriv
    have hW_t : HasDerivAt (fun ν ↦ W ν t) (v t) 0 :=
      ((hW_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
        (0 : ℝ)).hasDerivAt
    have hd_ν : HasDerivAt (fun ν ↦ L ν (W ν t))
        (prodMatrixCLM A₁ (u₁ t) + prodMatrixCLM (stdHopfMatrix ω) (v t)) 0 := by
      have hclm := hL_deriv.clm_apply hW_t
      rwa [show W 0 t = u₁ t from rfl, hL_zero] at hclm
    have hder : deriv v t = prodMatrixCLM (stdHopfMatrix ω) (v t) + prodMatrixCLM A₁ (u₁ t) := by
      calc deriv v t = deriv (fun s ↦ deriv (fun ν ↦ W ν s) 0) t := rfl
        _ = deriv (fun ν ↦ deriv (fun s ↦ W ν s) t) 0 := hcomm
        _ = deriv (fun ν ↦ L ν (W ν t)) 0 := by rw [hrhs_fn]
        _ = prodMatrixCLM (stdHopfMatrix ω) (v t) + prodMatrixCLM A₁ (u₁ t) := by
          rw [hd_ν.deriv, add_comm]
    rw [← hder]
    exact (hv_cd.differentiable (by norm_num) t).hasDerivAt
  have hv_zero : v 0 = (0, 0) := by
    have h0 : (fun ν ↦ W ν 0) = fun _ ↦ (1, 0) := funext fun ν ↦ by
      have h0' : (fun r ↦ Φ ν (r, 0) 0) = fun r ↦ (r, 0) :=
        funext fun r ↦ cutoffFlow_zero_t hV_lip ν (r, 0)
      have hpair : HasDerivAt (fun r : ℝ ↦ (r, (0 : ℝ))) (1, 0) (0 : ℝ) :=
        (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      change deriv (fun r ↦ Φ ν (r, 0) 0) 0 = (1, 0)
      rw [h0']
      exact hpair.deriv
    change deriv (fun ν ↦ W ν 0) 0 = (0, 0)
    rw [h0]
    exact (hasDerivAt_const (0 : ℝ) ((1 : ℝ), (0 : ℝ))).deriv
  have hA₁_trace : A₁.trace = 2 * hopfCrossSpeed (fun ν z ↦ hcut (ν, z)) 0 (0, 0) := by
    have htr_fn : (fun ν ↦ (prodFDerivMatrix (fun z ↦ hcut (ν, z)) (0, 0)).trace) =
        fun ν ↦ (L ν (1, 0)).1 + (L ν (0, 1)).2 := funext fun ν ↦ by
      rw [prodFDerivMatrix_def, trace_prodCLMMatrix]
    have hd_tr : HasDerivAt (fun ν ↦ (L ν (1, 0)).1 + (L ν (0, 1)).2) A₁.trace 0 := by
      have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hL_deriv.clm_apply (hasDerivAt_const (0 : ℝ) ((1 : ℝ), (0 : ℝ))))
      have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hL_deriv.clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ), (1 : ℝ))))
      simpa [map_zero, add_zero, trace_prodCLMMatrix, prodCLMMatrix_prodMatrixCLM, A₁] using
        h1.fun_add h2
    have hbr := hopfCrossSpeed_eq_of_branch
      (F := fun ν z ↦ hcut (ν, z)) (μ₀ := 0) (p₀ := (0, 0)) (x := fun _ ↦ (0, 0))
      (hcut_cd.of_le (by norm_num)).contDiffAt
      (by
        change (prodFDerivMatrix f₀ (0, 0)).det ≠ 0
        rw [hf₀_J]; simp [Matrix.det_fin_two, hω.ne'])
      rfl (differentiableAt_const (0, 0)) (.of_forall fun ν ↦ hcut_zero ν)
    rw [← htr_fn] at hd_tr
    exact hd_tr.unique hbr
  refine ⟨hW_cd, ?_⟩
  have hrot := eq_rotApply_of_hasDerivAt ω (T := T₀) (w := v)
    (h := fun t ↦ prodMatrixCLM A₁ (u₁ t))
    (fun s _ ↦ hv_ode s)
    ((prodMatrixCLM A₁).continuous.comp_continuousOn hu₁_cd.continuous.continuousOn)
    ⟨hT₀_pos.le, le_rfl⟩
  change (v T₀).1 = _
  rw [hrot, hv_zero, show ((0 : ℝ), (0 : ℝ)) +
      ∫ s in (0 : ℝ)..T₀, rotApply (-ω * s) (prodMatrixCLM A₁ (u₁ s)) =
      ∫ s in (0 : ℝ)..T₀, rotApply (-ω * s) (prodMatrixCLM A₁ (u₁ s)) by
    ext <;> simp,
    show ω * T₀ = 2 * Real.pi by dsimp [T₀]; field_simp [hω.ne'],
    rotApply_two_pi]
  have heq_int : ∫ s in (0 : ℝ)..T₀, rotApply (-ω * s) (prodMatrixCLM A₁ (u₁ s)) =
      ∫ s in (0 : ℝ)..T₀, rotApply (-ω * s)
        (prodMatrixCLM A₁ (Real.cos (ω * s), Real.sin (ω * s))) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hT₀_pos.le] at hs
      have hu1s : u₁ s = (Real.cos (ω * s), Real.sin (ω * s)) := hu₁_eq s hs.1
      rw [hu1s]
  rw [heq_int, show T₀ = 2 * Real.pi / ω from rfl, integral_rotApply_mul_rotApply hω A₁, hA₁_trace]
  ring

private lemma cutoffFlow_u2_props {hcut : ℝ × (ℝ × ℝ) → ℝ × ℝ} {K : ℝ≥0}
    (hV_lip : LipschitzWith K (cutoffProd hcut)) (hcut_cd : ContDiff ℝ 4 hcut)
    (hcut_zero : ∀ ν : ℝ, hcut (ν, (0, 0)) = (0, 0)) {ω : ℝ} (hω : 0 < ω)
    (hf₀_J : prodFDerivMatrix (fun z ↦ hcut (0, z)) (0, 0) = stdHopfMatrix ω) :
    ContDiff ℝ 3
        (fun q : ℝ × (ℝ × ℝ) ↦ deriv (fun r ↦ cutoffFlow hcut hV_lip q.2.1 (r, 0) q.2.2) q.1) ∧
      EqOn (fun t ↦ deriv (fun r ↦ deriv (fun u ↦ cutoffFlow hcut hV_lip 0 (u, 0) t) r) 0)
        (u2HopfSol
          (hopfJetFst (fun z ↦ hcut (0, z)) (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 0)
          (hopfJetFst (fun z ↦ hcut (0, z)) (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 1)
          (hopfJetFst (fun z ↦ hcut (0, z)) (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 2)
          (hopfJetSnd (fun z ↦ hcut (0, z)) (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 0)
          (hopfJetSnd (fun z ↦ hcut (0, z)) (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 1)
          (hopfJetSnd (fun z ↦ hcut (0, z)) (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 2) ω)
        (Icc 0 (2 * Real.pi / ω)) := by
  let Φ := cutoffFlow hcut hV_lip
  let f₀ : (ℝ × ℝ) → (ℝ × ℝ) := fun z ↦ hcut (0, z)
  let D₁ : ℝ → ℝ → ℝ → ℝ × ℝ := fun u ν T ↦ deriv (fun r ↦ Φ ν (r, 0) T) u
  let u₂ : ℝ → ℝ × ℝ := fun t ↦ deriv (fun r ↦ D₁ r 0 t) 0
  let T₀ : ℝ := 2 * Real.pi / ω
  have hT₀_pos : 0 < T₀ := by positivity
  have hf₀_cd : ContDiff ℝ 4 f₀ := hcut_cd.comp (contDiff_const.prodMk contDiff_id)
  have hPhi_cd := cutoffFlow_contDiff hV_lip hcut_cd
  have hD₁_cd : ContDiff ℝ 3 (fun q : ℝ × (ℝ × ℝ) ↦ D₁ q.1 q.2.1 q.2.2) := by
    let H : (ℝ × (ℝ × ℝ)) → ℝ → ℝ × ℝ := fun p s ↦ Φ p.2.1 (s, 0) p.2.2
    have hH_cd : ContDiff ℝ 4 (Function.uncurry H) :=
      hPhi_cd.comp ((contDiff_fst.snd.fst.prodMk (contDiff_snd.prodMk contDiff_const)).prodMk
        contDiff_fst.snd.snd)
    have hf : ContDiff ℝ 3 (fun p : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (H p) p.1 1) :=
      (hH_cd.fderiv contDiff_fst (by norm_num)).clm_apply contDiff_const
    simpa [D₁, H, fderiv_apply_one_eq_deriv] using hf
  have hG₁_cd : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ Φ 0 (p.1, 0) p.2) :=
    hPhi_cd.comp ((contDiff_const.prodMk (contDiff_fst.prodMk contDiff_const)).prodMk contDiff_snd)
  obtain ⟨_, _, hu₁_eq⟩ := cutoffFlow_u1_props hV_lip hcut_cd hcut_zero hω hf₀_J
  let u₁ : ℝ → ℝ × ℝ := fun t ↦ D₁ 0 0 t
  have hD1_cd' : ContDiff ℝ 3 (fun q : ℝ × ℝ ↦ D₁ q.2 0 q.1) :=
    hD₁_cd.comp (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst))
  have hu₂_cd : ContDiff ℝ 2 u₂ := by
    have hfd : u₂ = fun t ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ D₁ q.2 0 q.1) (t, 0) (0, 1) :=
      funext fun t ↦ by
        have hp : HasDerivAt (fun r : ℝ ↦ (t, r)) (0, 1) (0 : ℝ) :=
          (hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id' (0 : ℝ))
        have hd := ((hD1_cd'.differentiable (by norm_num) (t, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) hp).deriv
        simpa only [Function.comp_def, u₂] using hd
    rw [hfd]
    exact ((hD1_cd'.fderiv_right (by norm_num)).comp (contDiff_id.prodMk contDiff_const)).clm_apply
      contDiff_const
  let F₂₀ := hopfJetFst f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 0
  let F₁₁ := hopfJetFst f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 1
  let F₀₂ := hopfJetFst f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 2
  let G₂₀ := hopfJetSnd f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 0
  let G₁₁ := hopfJetSnd f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 1
  let G₀₂ := hopfJetSnd f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 2
  have hu₂_ode : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt u₂ (prodMatrixCLM (stdHopfMatrix ω) (u₂ t) +
        (F₂₀ * (u₁ t).1 ^ 2 + 2 * F₁₁ * ((u₁ t).1 * (u₁ t).2) + F₀₂ * (u₁ t).2 ^ 2,
         G₂₀ * (u₁ t).1 ^ 2 + 2 * G₁₁ * ((u₁ t).1 * (u₁ t).2) + G₀₂ * (u₁ t).2 ^ 2)) t := by
    intro t _
    have hcomm1 := deriv_deriv_comm (t := t) (x := (0 : ℝ))
      (hD1_cd'.of_le (by norm_num)).contDiffAt
    have hrhs1 : (fun r ↦ deriv (fun s ↦ D₁ r 0 s) t) =
        fun r ↦ deriv (fun u ↦ f₀ (Φ 0 (u, 0) t)) r := funext fun r ↦ by
      have hcomm2 := deriv_deriv_comm (t := t) (x := r)
        (g := fun q : ℝ × ℝ ↦ Φ 0 (q.2, 0) q.1)
        (hG₁_cd.comp (contDiff_snd.prodMk contDiff_fst) |>.of_le (by norm_num) |>.contDiffAt)
      have hrhs2 : (fun u ↦ deriv (fun s ↦ Φ 0 (u, 0) s) t) = fun u ↦ f₀ (Φ 0 (u, 0) t) :=
        funext fun u ↦ (cutoffFlow_deriv hV_lip 0 (u, 0) t).deriv
      calc deriv (fun s ↦ D₁ r 0 s) t = deriv (fun s ↦ deriv (fun u ↦ Φ 0 (u, 0) s) r) t := rfl
        _ = deriv (fun u ↦ deriv (fun s ↦ Φ 0 (u, 0) s) t) r := hcomm2
        _ = deriv (fun u ↦ f₀ (Φ 0 (u, 0) t)) r := by rw [hrhs2]
    have hphi_t_cd : ContDiffAt ℝ 4 (fun u : ℝ ↦ Φ 0 (u, 0) t) 0 :=
      (hG₁_cd.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
    have h2comp := TauCeti.iteratedDeriv_two_comp
      (hf₀_cd.of_le (by norm_num)).contDiffAt (hphi_t_cd.of_le (by norm_num))
    dsimp only [Φ] at h2comp
    rw [cutoffFlow_zero_z hV_lip hcut_zero 0 t] at h2comp
    have hderiv2_u : iteratedDeriv 2 (fun u ↦ Φ 0 (u, 0) t) 0 = u₂ t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv_u : deriv (fun u ↦ Φ 0 (u, 0) t) 0 = u₁ t := rfl
    have hf₀_lin : fderiv ℝ f₀ (0, 0) (u₂ t) = prodMatrixCLM (stdHopfMatrix ω) (u₂ t) := by
      rw [← hf₀_J, prodFDerivMatrix_def, prodMatrixCLM_prodCLMMatrix]
    have hexp := fderiv_fderiv_prod_expand (hf₀_cd.of_le (by norm_num)).contDiffAt
      hω (u₁ t) (u₁ t)
    have hder : deriv u₂ t = prodMatrixCLM (stdHopfMatrix ω) (u₂ t) +
        (F₂₀ * (u₁ t).1 ^ 2 + 2 * F₁₁ * ((u₁ t).1 * (u₁ t).2) + F₀₂ * (u₁ t).2 ^ 2,
         G₂₀ * (u₁ t).1 ^ 2 + 2 * G₁₁ * ((u₁ t).1 * (u₁ t).2) + G₀₂ * (u₁ t).2 ^ 2) := by
      calc deriv u₂ t = deriv (fun s ↦ deriv (fun r ↦ D₁ r 0 s) 0) t := rfl
        _ = deriv (fun r ↦ deriv (fun s ↦ D₁ r 0 s) t) 0 := hcomm1
        _ = deriv (fun r ↦ deriv (fun u ↦ f₀ (Φ 0 (u, 0) t)) r) 0 := by rw [hrhs1]
        _ = iteratedDeriv 2 (f₀ ∘ fun u ↦ Φ 0 (u, 0) t) 0 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
        _ = fderiv ℝ (fderiv ℝ f₀) (0, 0) (u₁ t) (u₁ t) +
            prodMatrixCLM (stdHopfMatrix ω) (u₂ t) := by
          rw [h2comp, hderiv_u, hderiv2_u, hf₀_lin]
        _ = _ := by rw [hexp, add_comm]; ext <;> dsimp [F₂₀, F₁₁, F₀₂, G₂₀, G₁₁, G₀₂] <;> ring
    rw [← hder]
    exact (hu₂_cd.differentiable (by norm_num) t).hasDerivAt
  have hu₂_zero : u₂ 0 = (0, 0) := by
    have h0 : (fun r ↦ D₁ r 0 0) = fun _ ↦ (1, 0) := funext fun r ↦ by
      have h0' : (fun u ↦ Φ 0 (u, 0) 0) = fun u ↦ (u, 0) :=
        funext fun u ↦ cutoffFlow_zero_t hV_lip 0 (u, 0)
      have hpair : HasDerivAt (fun x : ℝ ↦ (x, (0 : ℝ))) (1, 0) r :=
        (hasDerivAt_id' r).prodMk (hasDerivAt_const r (0 : ℝ))
      change deriv (fun u ↦ Φ 0 (u, 0) 0) r = (1, 0)
      rw [h0']
      exact hpair.deriv
    change deriv (fun r ↦ D₁ r 0 0) 0 = (0, 0)
    rw [h0]
    exact (hasDerivAt_const (0 : ℝ) ((1 : ℝ), (0 : ℝ))).deriv
  refine ⟨hD₁_cd, ?_⟩
  exact eqOn_Icc_of_hasDerivAt_stdHopfMatrix ω
    (fun s hs ↦ by
      have hs1 : u₁ s = (Real.cos (ω * s), Real.sin (ω * s)) := hu₁_eq s hs.1
      refine (hu₂_ode s hs.1).congr_deriv ?_
      rw [hs1])
    (fun s _ ↦ hasDerivAt_u2HopfSol hω.ne' F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ s)
    (hu₂_zero.trans (u2HopfSol_zero _ _ _ _ _ _ _).symm)

private lemma cutoffFlow_u3_T0_fst {hcut : ℝ × (ℝ × ℝ) → ℝ × ℝ} {K : ℝ≥0}
    (hV_lip : LipschitzWith K (cutoffProd hcut)) (hcut_cd : ContDiff ℝ 4 hcut)
    (hcut_zero : ∀ ν : ℝ, hcut (ν, (0, 0)) = (0, 0)) {ω : ℝ} (hω : 0 < ω)
    (hf₀_J : prodFDerivMatrix (fun z ↦ hcut (0, z)) (0, 0) = stdHopfMatrix ω) :
    (iteratedDeriv 2
        (fun r ↦ deriv (fun u ↦ cutoffFlow hcut hV_lip 0 (u, 0) (2 * Real.pi / ω)) r) 0).1 =
      (12 * Real.pi / ω) *
        firstLyapunovGH (fun z ↦ hcut (0, z)) (0, 0) (1, 0) (stdHopfMatrix ω) ω := by
  let Φ := cutoffFlow hcut hV_lip
  let f₀ : (ℝ × ℝ) → (ℝ × ℝ) := fun z ↦ hcut (0, z)
  let D₁ : ℝ → ℝ → ℝ → ℝ × ℝ := fun u ν T ↦ deriv (fun r ↦ Φ ν (r, 0) T) u
  let T₀ : ℝ := 2 * Real.pi / ω
  have hT₀_pos : 0 < T₀ := by positivity
  have hf₀_cd : ContDiff ℝ 4 f₀ := hcut_cd.comp (contDiff_const.prodMk contDiff_id)
  have hPhi_cd := cutoffFlow_contDiff hV_lip hcut_cd
  have hG₁_cd : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ Φ 0 (p.1, 0) p.2) :=
    hPhi_cd.comp ((contDiff_const.prodMk (contDiff_fst.prodMk contDiff_const)).prodMk contDiff_snd)
  obtain ⟨_, _, hu₁_eq⟩ := cutoffFlow_u1_props hV_lip hcut_cd hcut_zero hω hf₀_J
  obtain ⟨hD₁_cd, hu₂_eq⟩ := cutoffFlow_u2_props hV_lip hcut_cd hcut_zero hω hf₀_J
  let u₁ : ℝ → ℝ × ℝ := fun t ↦ D₁ 0 0 t
  let u₂ : ℝ → ℝ × ℝ := fun t ↦ deriv (fun r ↦ D₁ r 0 t) 0
  let D₂ : ℝ → ℝ → ℝ × ℝ := fun r t ↦ deriv (fun u ↦ D₁ u 0 t) r
  have hD1_cd' : ContDiff ℝ 3 (fun q : ℝ × ℝ ↦ D₁ q.2 0 q.1) :=
    hD₁_cd.comp (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst))
  have hD₂_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ D₂ q.1 q.2) := by
    have hfd : (fun q : ℝ × ℝ ↦ D₂ q.1 q.2) =
        fun q ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ D₁ p.2 0 p.1) (q.2, q.1) (0, 1) := funext fun q ↦ by
      have hp : HasDerivAt (fun x : ℝ ↦ (q.2, x)) (0, 1) q.1 :=
        (hasDerivAt_const q.1 q.2).prodMk (hasDerivAt_id' q.1)
      have hd := ((hD1_cd'.differentiable (by norm_num) (q.2, q.1)).hasFDerivAt.comp_hasDerivAt
        q.1 hp).deriv
      simpa only [Function.comp_def, D₂] using hd
    rw [hfd]
    exact ((hD1_cd'.fderiv_right (by norm_num)).comp (contDiff_snd.prodMk contDiff_fst)).clm_apply
      contDiff_const
  let u₃ : ℝ → ℝ × ℝ := fun t ↦ deriv (fun r ↦ D₂ r t) 0
  have hu₃_cd : ContDiff ℝ 1 u₃ := by
    have hD2_cd' : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ D₂ q.2 q.1) :=
      hD₂_cd.comp (contDiff_snd.prodMk contDiff_fst)
    have hfd : u₃ = fun t ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ D₂ q.2 q.1) (t, 0) (0, 1) :=
      funext fun t ↦ by
        have hp : HasDerivAt (fun r : ℝ ↦ (t, r)) (0, 1) (0 : ℝ) :=
          (hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id' (0 : ℝ))
        have hd := ((hD2_cd'.differentiable (by norm_num) (t, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) hp).deriv
        simpa only [Function.comp_def, u₃] using hd
    rw [hfd]
    exact ((hD2_cd'.fderiv_right (by norm_num)).comp (contDiff_id.prodMk contDiff_const)).clm_apply
      contDiff_const
  let F₂₀ := hopfJetFst f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 0
  let F₁₁ := hopfJetFst f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 1
  let F₀₂ := hopfJetFst f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 2
  let G₂₀ := hopfJetSnd f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 0
  let G₁₁ := hopfJetSnd f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 1
  let G₀₂ := hopfJetSnd f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 2
  let F₃₀ := hopfJetFst f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 3 0
  let F₂₁ := hopfJetFst f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 1
  let F₁₂ := hopfJetFst f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 2
  let F₀₃ := hopfJetFst f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 3
  let G₃₀ := hopfJetSnd f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 3 0
  let G₂₁ := hopfJetSnd f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 1
  let G₁₂ := hopfJetSnd f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 2
  let G₀₃ := hopfJetSnd f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 3
  let h₃ : ℝ → ℝ × ℝ := fun s ↦
    (3 : ℝ) • ((F₂₀ * Real.cos (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).1 +
        F₁₁ * (Real.cos (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).2 +
          Real.sin (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).1) +
        F₀₂ * Real.sin (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).2,
      G₂₀ * Real.cos (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).1 +
        G₁₁ * (Real.cos (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).2 +
          Real.sin (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).1) +
        G₀₂ * Real.sin (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).2) : ℝ × ℝ) +
    (F₃₀ * Real.cos (ω * s) ^ 3 + 3 * F₂₁ * Real.cos (ω * s) ^ 2 * Real.sin (ω * s) +
      3 * F₁₂ * Real.cos (ω * s) * Real.sin (ω * s) ^ 2 + F₀₃ * Real.sin (ω * s) ^ 3,
     G₃₀ * Real.cos (ω * s) ^ 3 + 3 * G₂₁ * Real.cos (ω * s) ^ 2 * Real.sin (ω * s) +
      3 * G₁₂ * Real.cos (ω * s) * Real.sin (ω * s) ^ 2 + G₀₃ * Real.sin (ω * s) ^ 3)
  have hu₃_ode : ∀ t ∈ Icc (0 : ℝ) T₀,
      HasDerivAt u₃ (prodMatrixCLM (stdHopfMatrix ω) (u₃ t) + h₃ t) t := fun t ht ↦ by
    have hcomm1 := deriv_deriv_comm (t := t) (x := (0 : ℝ))
      (g := fun q : ℝ × ℝ ↦ D₂ q.2 q.1)
      (hD₂_cd.comp (contDiff_snd.prodMk contDiff_fst) |>.of_le (by norm_num) |>.contDiffAt)
    have hrhs1 : (fun r ↦ deriv (fun s ↦ D₂ r s) t) =
        fun r ↦ iteratedDeriv 2 (fun u ↦ f₀ (Φ 0 (u, 0) t)) r := funext fun r ↦ by
      have hcomm2 := deriv_deriv_comm (t := t) (x := r)
        (g := fun q : ℝ × ℝ ↦ D₁ q.2 0 q.1) (hD1_cd'.of_le (by norm_num) |>.contDiffAt)
      have hrhs2 : (fun u ↦ deriv (fun s ↦ D₁ u 0 s) t) =
          fun u ↦ deriv (fun v ↦ f₀ (Φ 0 (v, 0) t)) u := funext fun u ↦ by
        have hcomm3 := deriv_deriv_comm (t := t) (x := u)
          (g := fun q : ℝ × ℝ ↦ Φ 0 (q.2, 0) q.1)
          (hG₁_cd.comp (contDiff_snd.prodMk contDiff_fst) |>.of_le (by norm_num) |>.contDiffAt)
        have hrhs3 : (fun v ↦ deriv (fun s ↦ Φ 0 (v, 0) s) t) = fun v ↦ f₀ (Φ 0 (v, 0) t) :=
          funext fun v ↦ (cutoffFlow_deriv hV_lip 0 (v, 0) t).deriv
        calc deriv (fun s ↦ D₁ u 0 s) t = deriv (fun s ↦ deriv (fun v ↦ Φ 0 (v, 0) s) u) t := rfl
          _ = deriv (fun v ↦ deriv (fun s ↦ Φ 0 (v, 0) s) t) u := hcomm3
          _ = deriv (fun v ↦ f₀ (Φ 0 (v, 0) t)) u := by rw [hrhs3]
      calc deriv (fun s ↦ D₂ r s) t = deriv (fun s ↦ deriv (fun u ↦ D₁ u 0 s) r) t := rfl
        _ = deriv (fun u ↦ deriv (fun s ↦ D₁ u 0 s) t) r := hcomm2
        _ = deriv (fun u ↦ deriv (fun v ↦ f₀ (Φ 0 (v, 0) t)) u) r := by rw [hrhs2]
        _ = iteratedDeriv 2 (fun u ↦ f₀ (Φ 0 (u, 0) t)) r := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hphi_t_cd : ContDiffAt ℝ 3 (fun u : ℝ ↦ Φ 0 (u, 0) t) 0 :=
      (hG₁_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num) |>.contDiffAt
    have h3comp := iteratedDeriv_three_comp (hf₀_cd.of_le (by norm_num)).contDiffAt hphi_t_cd
    dsimp only [Φ] at h3comp
    rw [cutoffFlow_zero_z hV_lip hcut_zero 0 t] at h3comp
    have hderiv3_u : iteratedDeriv 3 (fun u ↦ Φ 0 (u, 0) t) 0 = u₃ t := by
      rw [iteratedDeriv_succ (n := 2),
        show iteratedDeriv 2 (fun u ↦ Φ 0 (u, 0) t) = fun r ↦ D₂ r t from
          funext fun r ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    have hderiv2_u : iteratedDeriv 2 (fun u ↦ Φ 0 (u, 0) t) 0 = u₂ t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv1_u : deriv (fun u ↦ Φ 0 (u, 0) t) 0 = u₁ t := rfl
    have hf₀_lin : fderiv ℝ f₀ (0, 0) (u₃ t) = prodMatrixCLM (stdHopfMatrix ω) (u₃ t) := by
      rw [← hf₀_J, prodFDerivMatrix_def, prodMatrixCLM_prodCLMMatrix]
    have hexp2 : fderiv ℝ (fderiv ℝ f₀) (0, 0) (u₁ t) (u₂ t) =
        (F₂₀ * (u₁ t).1 * (u₂ t).1 + F₁₁ * ((u₁ t).1 * (u₂ t).2 + (u₁ t).2 * (u₂ t).1) +
            F₀₂ * (u₁ t).2 * (u₂ t).2,
          G₂₀ * (u₁ t).1 * (u₂ t).1 + G₁₁ * ((u₁ t).1 * (u₂ t).2 + (u₁ t).2 * (u₂ t).1) +
            G₀₂ * (u₁ t).2 * (u₂ t).2) :=
      fderiv_fderiv_prod_expand (hf₀_cd.of_le (by norm_num)).contDiffAt hω (u₁ t) (u₂ t)
    have hexp3 : iteratedFDeriv ℝ 3 f₀ (0, 0) (fun _ ↦ u₁ t) =
        (F₃₀ * (u₁ t).1 ^ 3 + 3 * F₂₁ * (u₁ t).1 ^ 2 * (u₁ t).2 +
            3 * F₁₂ * (u₁ t).1 * (u₁ t).2 ^ 2 + F₀₃ * (u₁ t).2 ^ 3,
          G₃₀ * (u₁ t).1 ^ 3 + 3 * G₂₁ * (u₁ t).1 ^ 2 * (u₁ t).2 +
            3 * G₁₂ * (u₁ t).1 * (u₁ t).2 ^ 2 + G₀₃ * (u₁ t).2 ^ 3) :=
      iteratedFDeriv_three_prod_expand (hf₀_cd.of_le (by norm_num)).contDiffAt hω (u₁ t)
    have hu1t : u₁ t = (Real.cos (ω * t), Real.sin (ω * t)) := hu₁_eq t ht.1
    have hu2t : u₂ t = u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω t := hu₂_eq ht
    have hder : deriv u₃ t = prodMatrixCLM (stdHopfMatrix ω) (u₃ t) + h₃ t := by
      calc deriv u₃ t = deriv (fun s ↦ deriv (fun r ↦ D₂ r s) 0) t := rfl
        _ = deriv (fun r ↦ deriv (fun s ↦ D₂ r s) t) 0 := hcomm1
        _ = deriv (fun r ↦ iteratedDeriv 2 (fun u ↦ f₀ (Φ 0 (u, 0) t)) r) 0 := by rw [hrhs1]
        _ = iteratedDeriv 3 (f₀ ∘ fun u ↦ Φ 0 (u, 0) t) 0 := by
          rw [iteratedDeriv_succ (n := 2)]; rfl
        _ = prodMatrixCLM (stdHopfMatrix ω) (u₃ t) +
            (3 : ℝ) • fderiv ℝ (fderiv ℝ f₀) (0, 0) (u₁ t) (u₂ t) +
            iteratedFDeriv ℝ 3 f₀ (0, 0) (fun _ ↦ u₁ t) := by
          dsimp only [Φ] at hderiv3_u hderiv2_u hderiv1_u ⊢
          rw [h3comp, hderiv3_u, hderiv2_u, hderiv1_u, hf₀_lin]
        _ = prodMatrixCLM (stdHopfMatrix ω) (u₃ t) + h₃ t := by
          rw [hexp2, hexp3, hu1t, hu2t, add_assoc]
    rw [← hder]
    exact (hu₃_cd.differentiable (by norm_num) t).hasDerivAt
  have hu₃_zero : u₃ 0 = (0, 0) := by
    have h0 : (fun r ↦ D₂ r 0) = fun _ ↦ (0, 0) := funext fun r ↦ by
      have h0' : (fun u ↦ D₁ u 0 0) = fun _ ↦ (1, 0) := funext fun u ↦ by
        have h0'' : (fun w ↦ Φ 0 (w, 0) 0) = fun w ↦ (w, 0) :=
          funext fun w ↦ cutoffFlow_zero_t hV_lip 0 (w, 0)
        have hpair : HasDerivAt (fun w : ℝ ↦ (w, (0 : ℝ))) (1, 0) u :=
          (hasDerivAt_id' u).prodMk (hasDerivAt_const u (0 : ℝ))
        change deriv (fun w ↦ Φ 0 (w, 0) 0) u = (1, 0)
        rw [h0'']
        exact hpair.deriv
      change deriv (fun u ↦ D₁ u 0 0) r = (0, 0)
      rw [h0']
      exact (hasDerivAt_const r ((1 : ℝ), (0 : ℝ))).deriv
    change deriv (fun r ↦ D₂ r 0) 0 = (0, 0)
    rw [h0]
    exact (hasDerivAt_const (0 : ℝ) ((0 : ℝ), (0 : ℝ))).deriv
  have hh₃_cont : ContinuousOn h₃ (Icc 0 T₀) := by dsimp [h₃]; fun_prop
  have hrot := eq_rotApply_of_hasDerivAt ω (T := T₀) (w := u₃) (h := h₃)
    hu₃_ode hh₃_cont ⟨hT₀_pos.le, le_rfl⟩
  have hu₃_eq : u₃ T₀ = iteratedDeriv 2 (fun r ↦ D₁ r 0 T₀) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  change (iteratedDeriv 2 (fun r ↦ D₁ r 0 T₀) 0).1 = _
  rw [← hu₃_eq, hrot, hu₃_zero, show ((0 : ℝ), (0 : ℝ)) +
      ∫ s in (0 : ℝ)..T₀, rotApply (-ω * s) (h₃ s) =
      ∫ s in (0 : ℝ)..T₀, rotApply (-ω * s) (h₃ s) by ext <;> simp,
    show ω * T₀ = 2 * Real.pi by dsimp [T₀]; field_simp [hω.ne'], rotApply_two_pi]
  dsimp only [T₀]
  have hnsmul : ∀ p : ℝ × ℝ, (3 : ℝ) • p = 3 • p := fun p ↦ by ext <;> simp
  simp_rw [h₃, hnsmul]
  simpa only [firstLyapunovGH_def] using
    integral_hopf_third_variation_fst hω F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ F₃₀ F₂₁ F₁₂ F₀₃ G₃₀ G₂₁ G₁₂ G₀₃

end CutoffVariational

/-! ### 3. Canonical Normalized Hopf Return Map and IFT Branch -/

section CanonicalHopfProof

/-- **Canonical normalized planar Hopf return-map and IFT periodic-orbit branch**: given a `C^4`
family `h` near `(0, (0, 0))` with `h ν (0, 0) = (0, 0)` for `ν` near `0`, canonical linear part
`stdHopfMatrix ω` (`0 < ω`), and `hopfCrossSpeed h 0 (0, 0) ≠ 0`, there exist `δ > 0` and `C^3`
branches `ν, T : ℝ → ℝ`, `Γ : ℝ → ℝ → ℝ × ℝ` of `T r`-periodic orbits of `h (ν r)` satisfying:
- `ν 0 = 0`, `T 0 = 2π / ω`, `ν'(0) = T'(0) = 0`, `ν''(0) = -2 Re(c₁) / α_cross`;
- `(r, t) ↦ Γ r t` is `C^3` on `ball 0 δ × univ`, with `Γ r 0 = (r, 0)`,
  `∂_r Γ(0, t) = (cos(ωt), sin(ωt))`, and `∂_r² Γ(0, t) = u2HopfSol ... ω t` on `[0, 2π / ω]`. -/
theorem exists_canonicalHopf_return_branch
    {h : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {ω : ℝ}
    (hh_cd : ContDiffAt ℝ 4 (fun q : ℝ × (ℝ × ℝ) ↦ h q.1 q.2) (0, (0, 0)))
    (hh_zero : ∀ᶠ ν in 𝓝 (0 : ℝ), h ν (0, 0) = (0, 0))
    (hh_J : prodFDerivMatrix (h 0) (0, 0) = stdHopfMatrix ω)
    (hω : 0 < ω)
    (hcross : hopfCrossSpeed h 0 (0, 0) ≠ 0) :
    ∃ (δ : ℝ) (ν T : ℝ → ℝ) (Γ : ℝ → ℝ → ℝ × ℝ),
      0 < δ ∧ ν 0 = 0 ∧ T 0 = 2 * Real.pi / ω ∧
      ContDiffAt ℝ 3 ν 0 ∧ ContDiffAt ℝ 3 T 0 ∧ deriv ν 0 = 0 ∧ deriv T 0 = 0 ∧
      iteratedDeriv 2 ν 0 =
        -2 * firstLyapunovGH (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω /
          hopfCrossSpeed h 0 (0, 0) ∧
      ContDiffOn ℝ 3 (fun q : ℝ × ℝ ↦ Γ q.1 q.2) (ball 0 δ ×ˢ univ) ∧
      (∀ t : ℝ, Γ 0 t = (0, 0)) ∧
      (∀ t : ℝ, 0 ≤ t → deriv (fun r ↦ Γ r t) 0 = (Real.cos (ω * t), Real.sin (ω * t))) ∧
      (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi / ω), iteratedDeriv 2 (fun r ↦ Γ r t) 0 =
        u2HopfSol
          (hopfJetFst (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 0)
          (hopfJetFst (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 1)
          (hopfJetFst (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 2)
          (hopfJetSnd (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 0)
          (hopfJetSnd (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 1)
          (hopfJetSnd (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 2) ω t) ∧
      (∀ r ∈ ball (0 : ℝ) δ, 0 < T r ∧ Function.Periodic (Γ r) (T r) ∧ Γ r 0 = (r, 0) ∧
        (∀ t : ℝ, HasDerivAt (Γ r) (h (ν r) (Γ r t)) t) ∧
        (∀ t : ℝ, ContDiffAt ℝ 4 (fun q : ℝ × (ℝ × ℝ) ↦ h q.1 q.2) (ν r, Γ r t))) ∧
      (∀ r ∈ ball (0 : ℝ) δ, r ≠ 0 → (∃ t₁ t₂ : ℝ, Γ r t₁ ≠ Γ r t₂) ∧ ∀ t : ℝ, Γ r t ≠ (0, 0)) ∧
      (∀ ρ > 0, ∃ δ' ∈ Ioo 0 δ, ∀ r ∈ ball (0 : ℝ) δ', ∀ t : ℝ, ‖Γ r t‖ < ρ) := by
  obtain ⟨ρ₀, hcut, hρ₀, hcut_cd, hcut_cpt, hcut_zero, hcut_ev, hG_cdOn⟩ :=
    exists_cutoff_of_eq_zero hh_cd hh_zero
  let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ h q.1 q.2
  let f₀ : (ℝ × ℝ) → (ℝ × ℝ) := fun z ↦ hcut (0, z)
  have hcut_loc : hcut =ᶠ[𝓝 ((0 : ℝ), ((0 : ℝ), (0 : ℝ)))] G := hcut_ev (0, (0, 0))
    ⟨mem_closedBall_self hρ₀.le, mem_closedBall_self hρ₀.le⟩
  have hf₀_loc : f₀ =ᶠ[𝓝 (0, 0)] h 0 :=
    (continuousAt_const.prodMk continuousAt_id :
      ContinuousAt (fun z : ℝ × ℝ ↦ ((0 : ℝ), z)) (0, 0)).tendsto.eventually hcut_loc
  have hf₀_J : prodFDerivMatrix f₀ (0, 0) = stdHopfMatrix ω := by
    rw [prodFDerivMatrix_def, hf₀_loc.fderiv_eq, ← prodFDerivMatrix_def, hh_J]
  have hcross_cut :
      hopfCrossSpeed (fun ν z ↦ hcut (ν, z)) 0 (0, 0) = hopfCrossSpeed h 0 (0, 0) := by
    have hν0 : (fun ν : ℝ ↦ hcut (ν, (0, 0))) =ᶠ[𝓝 0] fun ν ↦ h ν (0, 0) :=
      (continuousAt_id.prodMk continuousAt_const :
        ContinuousAt (fun ν : ℝ ↦ (ν, ((0 : ℝ), (0 : ℝ)))) 0).tendsto.eventually hcut_loc
    have htr0 : (fun ν : ℝ ↦ (prodFDerivMatrix (fun z ↦ hcut (ν, z)) (0, 0)).trace) =ᶠ[𝓝 0]
        fun ν ↦ (prodFDerivMatrix (h ν) (0, 0)).trace := by
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hcut_loc
      refine Metric.mem_nhds_iff.mpr ⟨r₁, hr₁, fun ν hν ↦ ?_⟩
      let qν : ℝ × (ℝ × ℝ) := (ν, (0, 0))
      let q0 : ℝ × (ℝ × ℝ) := (0, (0, 0))
      have hν_dist : dist qν q0 < r₁ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨mem_ball.mp hν, by dsimp [qν, q0]; rw [dist_self]; exact hr₁⟩
      have hν_loc : (fun z ↦ hcut (ν, z)) =ᶠ[𝓝 (0, 0)] h ν := by
        have ht : Tendsto (fun z : ℝ × ℝ ↦ (ν, z)) (𝓝 (0, 0)) (𝓝 qν) :=
          (continuousAt_const.prodMk continuousAt_id).tendsto
        have hball_q : ball qν (r₁ - dist qν q0) ⊆
            {q : ℝ × (ℝ × ℝ) | hcut q = G q} := fun q hq ↦ hball₁ <|
          (dist_triangle q qν q0).trans_lt (by
            have hq' : dist q qν < r₁ - dist qν q0 := mem_ball.mp hq
            linarith)
        exact ht.eventually (Metric.mem_nhds_iff.mpr
          ⟨r₁ - dist qν q0, sub_pos.mpr hν_dist, hball_q⟩)
      change (prodFDerivMatrix (fun z ↦ hcut (ν, z)) (0, 0)).trace =
        (prodFDerivMatrix (h ν) (0, 0)).trace
      rw [prodFDerivMatrix_def, hν_loc.fderiv_eq, ← prodFDerivMatrix_def]
    simp only [hopfCrossSpeed_def]
    change (1 / 2 : ℝ) *
        (deriv (fun ν ↦ (prodFDerivMatrix (fun z ↦ hcut (ν, z)) (0, 0)).trace) 0 +
          ((fderiv ℝ (fderiv ℝ f₀) (0, 0) (-(prodMatrixCLM (prodFDerivMatrix f₀ (0, 0))⁻¹
              (deriv (fun ν ↦ hcut (ν, (0, 0))) 0))) (1, 0)).1 +
            (fderiv ℝ (fderiv ℝ f₀) (0, 0) (-(prodMatrixCLM (prodFDerivMatrix f₀ (0, 0))⁻¹
              (deriv (fun ν ↦ hcut (ν, (0, 0))) 0))) (0, 1)).2)) = _
    have hf₀_fderiv2 : fderiv ℝ (fderiv ℝ f₀) (0, 0) = fderiv ℝ (fderiv ℝ (h 0)) (0, 0) :=
      hf₀_loc.fderiv.fderiv_eq
    rw [prodFDerivMatrix_def, hf₀_loc.fderiv_eq, ← prodFDerivMatrix_def, hν0.deriv_eq,
      htr0.deriv_eq, hf₀_fderiv2]
  have hjet_eq : ∀ j k : ℕ,
      hopfJetFst f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω j k =
        hopfJetFst (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω j k ∧
      hopfJetSnd f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω j k =
        hopfJetSnd (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω j k := fun j k ↦ by
    rw [hopfJetFst_def, hopfJetFst_def, hopfJetSnd_def, hopfJetSnd_def,
      (hf₀_loc.iteratedFDeriv ℝ (j + k)).eq_of_nhds]
    exact ⟨rfl, rfl⟩
  have hlyap_cut : firstLyapunovGH f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω =
      firstLyapunovGH (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω := by
    simp only [firstLyapunovGH_def, (hjet_eq 3 0).1, (hjet_eq 1 2).1, (hjet_eq 2 1).2,
      (hjet_eq 0 3).2, (hjet_eq 1 1).1, (hjet_eq 2 0).1, (hjet_eq 0 2).1,
      (hjet_eq 1 1).2, (hjet_eq 2 0).2, (hjet_eq 0 2).2]
  have hV_cd : ContDiff ℝ 4 (cutoffProd hcut) := contDiff_const.prodMk hcut_cd
  have hV_cpt : HasCompactSupport (cutoffProd hcut) :=
    hcut_cpt.mono fun q hq ↦ by simpa [cutoffProd] using hq
  obtain ⟨K_V, hV_lip⟩ := hV_cd.lipschitzWith_of_hasCompactSupport hV_cpt (by norm_num)
  let Φ := cutoffFlow hcut hV_lip
  have hPhi_cd := cutoffFlow_contDiff hV_lip hcut_cd
  let D₁ : ℝ → ℝ → ℝ → ℝ × ℝ := fun u ν T ↦ deriv (fun r ↦ Φ ν (r, 0) T) u
  obtain ⟨_, hu₁_ode, hu₁_eq⟩ := cutoffFlow_u1_props hV_lip hcut_cd hcut_zero hω hf₀_J
  obtain ⟨hW_cd, hv_T₀_fst⟩ := cutoffFlow_v_T0_fst hV_lip hcut_cd hcut_zero hω hf₀_J
  obtain ⟨hD₁_cd, hu₂_eq⟩ := cutoffFlow_u2_props hV_lip hcut_cd hcut_zero hω hf₀_J
  have hu₃_T₀_fst := cutoffFlow_u3_T0_fst hV_lip hcut_cd hcut_zero hω hf₀_J
  rw [hcross_cut] at hv_T₀_fst
  change (iteratedDeriv 2 (fun r ↦ D₁ r 0 (2 * Real.pi / ω)) 0).1 =
    (12 * Real.pi / ω) * firstLyapunovGH f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω at hu₃_T₀_fst
  rw [hlyap_cut] at hu₃_T₀_fst
  let T₀ : ℝ := 2 * Real.pi / ω
  have hT₀_pos : 0 < T₀ := by positivity
  let u₁ : ℝ → ℝ × ℝ := fun t ↦ D₁ 0 0 t
  have hu₁_T₀ : u₁ T₀ = (1, 0) := by
    rw [show u₁ T₀ = deriv (fun r ↦ cutoffFlow hcut hV_lip 0 (r, 0) T₀) 0 from rfl,
      hu₁_eq T₀ hT₀_pos.le, show ω * T₀ = 2 * Real.pi by dsimp [T₀]; field_simp [hω.ne']]
    simp
  have hu₂_T₀ : deriv (fun r ↦ D₁ r 0 T₀) 0 = (0, 0) :=
    (hu₂_eq ⟨hT₀_pos.le, le_rfl⟩).trans (u2HopfSol_two_pi_div hω.ne' _ _ _ _ _ _)
  let Q : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (∫ s in (0 : ℝ)..1, D₁ (s * q.1) q.2.1 q.2.2) - (1, 0)
  have hQ_cd : ContDiff ℝ 3 Q := by
    have hint_g : Integrable (fun _ : I ↦ (1 : ℝ)) (volume : Measure I) := integrable_const (1 : ℝ)
    have hF : ContDiff ℝ 3 (fun p : (ℝ × (ℝ × ℝ)) × ℝ ↦ D₁ (p.2 * p.1.1) p.1.2.1 p.1.2.2) :=
      hD₁_cd.comp ((contDiff_snd.mul contDiff_fst.fst).prodMk
        (contDiff_fst.snd.fst.prodMk contDiff_fst.snd.snd))
    have hcont : ContDiffOn ℝ 3 (fun q : ℝ × (ℝ × ℝ) ↦
        ∫ y : I, (1 : ℝ) • D₁ ((y : ℝ) * q.1) q.2.1 q.2.2 ∂(volume : Measure I)) univ :=
      TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := 3) hint_g continuous_subtypeVal
        isOpen_univ hF.contDiffOn (fun _ _ _ ↦ mem_univ _)
    have hQ_eq : Q = fun q ↦
        (∫ y : I, (1 : ℝ) • D₁ ((y : ℝ) * q.1) q.2.1 q.2.2 ∂(volume : Measure I)) - (1, 0) := by
      funext q; simp [Q, TauCeti.intervalIntegral_eq_integral_unitInterval]
    rw [hQ_eq]
    exact (contDiffOn_univ.mp hcont).sub contDiff_const
  have hHadamard : ∀ r ν T, Φ ν (r, 0) T - (r, 0) = r • Q (r, (ν, T)) := fun r ν T ↦ by
    have hslice : ContDiff ℝ 3 (fun u : ℝ ↦ Φ ν (u, 0) T) :=
      hPhi_cd.comp ((contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).prodMk
        contDiff_const) |>.of_le (by norm_num)
    have hder : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ Φ ν (s * r, 0) T)
        (r • D₁ (s * r) ν T) s := fun s _ ↦ by
      have hds := (hslice.differentiable (by norm_num) (s * r)).hasDerivAt.scomp s
        (by simpa only [one_mul] using (hasDerivAt_id' s).mul_const r)
      simpa only [Function.comp_def, smul_eq_mul, D₁, mul_comm] using hds
    have hcont : Continuous (fun s : ℝ ↦ r • D₁ (s * r) ν T) := by
      have hc : Continuous (fun s : ℝ ↦ (s * r, (ν, T))) :=
        (continuous_id.mul continuous_const).prodMk continuous_const
      exact (continuous_const (y := r)).smul (hD₁_cd.continuous.comp hc)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 1)
    dsimp only [Φ] at hint
    rw [one_mul, zero_mul, cutoffFlow_zero_z hV_lip hcut_zero ν T,
      intervalIntegral.integral_smul] at hint
    dsimp only [Q]
    rw [smul_sub, hint]
    dsimp only [Φ]
    ext <;> simp
  let qBase : (ℝ × (ℝ × ℝ)) := (0, (0, T₀))
  have hQ_base : Q qBase = (0, 0) := by
    have hq0 : (fun s : ℝ ↦ D₁ (s * 0) 0 T₀) = fun _ ↦ (1, 0) := funext fun s ↦ by
      rw [mul_zero]; exact hu₁_T₀
    simp only [Q, qBase, hq0, intervalIntegral.integral_const, sub_zero, one_smul, sub_self]
    rfl
  have hQ_r_slice : ContDiff ℝ 3 (fun r ↦ Q (r, (0, T₀))) :=
    hQ_cd.comp (contDiff_id.prodMk contDiff_const)
  have hD1_r_cd2 : ContDiff ℝ 2 (fun r : ℝ ↦ D₁ r 0 T₀) :=
    (hD₁_cd.comp (contDiff_id.prodMk (contDiff_const (c := ((0 : ℝ), T₀))))).of_le (by norm_num)
  have hQ_r_derivs := hadamard_integral_derivs hD1_r_cd2
  have hQ_dr : HasDerivAt (fun r ↦ Q (r, (0, T₀))) (0, 0) 0 := by
    have h := (hQ_r_derivs.2.1.sub_const ((1 : ℝ), (0 : ℝ)))
    rwa [show (1 / 2 : ℝ) • deriv (fun r ↦ D₁ r 0 T₀) 0 = (0, 0) by
      rw [hu₂_T₀]; ext <;> simp] at h
  have hQ_d2r_fst : (iteratedDeriv 2 (fun r ↦ Q (r, (0, T₀))) 0).1 =
      (4 * Real.pi / ω) * firstLyapunovGH (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω := by
    have hq_cd2 : ContDiffAt ℝ 2 (fun r ↦ ∫ s in (0 : ℝ)..1, D₁ (s * r) 0 T₀) 0 := by
      have hsub_cd : ContDiffAt ℝ 2 (fun r ↦ Q (r, (0, T₀))) 0 :=
        (hQ_r_slice.of_le (by norm_num)).contDiffAt
      simpa [Q] using hsub_cd.add (contDiffAt_const (c := ((1 : ℝ), (0 : ℝ))))
    have hsub2 := iteratedDeriv_fun_sub (x := (0 : ℝ)) (n := 2) hq_cd2
      (contDiffAt_const (c := ((1 : ℝ), (0 : ℝ))))
    change (iteratedDeriv 2
      (fun r ↦ (∫ s in (0 : ℝ)..1, D₁ (s * r) 0 T₀) - ((1 : ℝ), (0 : ℝ))) 0).1 = _
    rw [hsub2, show iteratedDeriv 2 (fun _ : ℝ ↦ ((1 : ℝ), (0 : ℝ))) 0 = 0 by
      rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const], sub_zero,
      hQ_r_derivs.2.2, Prod.smul_fst, smul_eq_mul, hu₃_T₀_fst]
    ring
  have hQ_dν : HasDerivAt (fun ν ↦ Q (0, (ν, T₀))) (deriv (fun ν ↦ D₁ 0 ν T₀) 0) 0 := by
    have h0 : (fun ν ↦ Q (0, (ν, T₀))) = fun ν ↦ D₁ 0 ν T₀ - (1, 0) :=
      funext fun ν ↦ by simp [Q]
    rw [h0]
    exact ((hW_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by norm_num) (0 : ℝ)).hasDerivAt.sub_const (1, 0)
  have hQ_dT : HasDerivAt (fun T ↦ Q (0, (0, T))) (0, ω) T₀ := by
    have h0 : (fun T ↦ Q (0, (0, T))) = fun T ↦ u₁ T - (1, 0) :=
      funext fun T ↦ by simp [Q, u₁]
    rw [h0]
    refine ((hu₁_ode T₀).sub_const (1, 0)).congr_deriv ?_
    change prodMatrixCLM (stdHopfMatrix ω) (u₁ T₀) = (0, ω)
    rw [hu₁_T₀]
    ext <;> simp [prodMatrixCLM_apply]
  have hQ_fderiv_inr : fderiv ℝ Q qBase ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) =
      (((2 * Real.pi / ω) * hopfCrossSpeed h 0 (0, 0)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((deriv (fun ν ↦ D₁ 0 ν T₀) 0).2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ω • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    have hQ_fd : HasFDerivAt Q (fderiv ℝ Q qBase) qBase :=
      (hQ_cd.differentiable (by norm_num) qBase).hasFDerivAt
    have hfst_d : (fderiv ℝ Q qBase ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (1, 0) =
        deriv (fun ν ↦ D₁ 0 ν T₀) 0 := by
      have hp : HasDerivAt (fun x : ℝ ↦ ((0 : ℝ), (x, T₀))) (0, (1, 0)) (0 : ℝ) :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
          ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) T₀))
      have hcomp : HasDerivAt (fun ν ↦ Q (0, (ν, T₀)))
          ((fderiv ℝ Q qBase ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (1, 0)) (0 : ℝ) :=
        hQ_fd.comp_hasDerivAt (0 : ℝ) hp
      exact hcomp.unique hQ_dν
    have hsnd_d : (fderiv ℝ Q qBase ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (0, 1) = (0, ω) := by
      have hp : HasDerivAt (fun y : ℝ ↦ ((0 : ℝ), ((0 : ℝ), y))) (0, (0, 1)) T₀ :=
        (hasDerivAt_const T₀ (0 : ℝ)).prodMk
          ((hasDerivAt_const T₀ (0 : ℝ)).prodMk (hasDerivAt_id' T₀))
      have hcomp : HasDerivAt (fun T ↦ Q (0, (0, T)))
          ((fderiv ℝ Q qBase ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (0, 1)) T₀ :=
        hQ_fd.comp_hasDerivAt T₀ hp
      exact hcomp.unique hQ_dT
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    have hxy : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hxy, map_add, map_smul, map_smul, hfst_d, hsnd_d]
    change (deriv (fun ν ↦ D₁ 0 ν T₀) 0).1 = _ at hv_T₀_fst
    ext <;> simp [hv_T₀_fst] <;> ring
  have ha_ne : (2 * Real.pi / ω) * hopfCrossSpeed h 0 (0, 0) ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω.ne') hcross
  have hinv : (fderiv ℝ Q qBase ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    rw [hQ_fderiv_inr]; exact lowerTriangularCLE ha_ne hω.ne'
  have hQ_cdAt : ContDiffAt ℝ (3 : WithTop ℕ∞) Q qBase := by exact_mod_cast hQ_cd.contDiffAt
  let pBranch : ℝ → ℝ × ℝ := hQ_cdAt.implicitFunction (by norm_num) hinv
  let ν : ℝ → ℝ := fun r ↦ (pBranch r).1
  let T : ℝ → ℝ := fun r ↦ (pBranch r).2
  have hp_self : pBranch 0 = (0, T₀) := hQ_cdAt.implicitFunction_apply_self (by norm_num) hinv
  have hν₀ : ν 0 = 0 := congrArg Prod.fst hp_self
  have hT₀_eq : T 0 = T₀ := congrArg Prod.snd hp_self
  have hp_cd : ContDiffAt ℝ (3 : WithTop ℕ∞) pBranch 0 :=
    hQ_cdAt.contDiffAt_implicitFunction (by norm_num) hinv
  have hν_cd : ContDiffAt ℝ 3 ν 0 := contDiffAt_fst.comp 0 (by exact_mod_cast hp_cd)
  have hT_cd : ContDiffAt ℝ 3 T 0 := contDiffAt_snd.comp 0 (by exact_mod_cast hp_cd)
  have hp_deriv : HasDerivAt pBranch (0, 0) 0 := by
    have hst := hQ_cdAt.hasStrictFDerivAt_implicitFunction (by norm_num) hinv
    have hQ_fd : HasFDerivAt Q (fderiv ℝ Q qBase) qBase :=
      (hQ_cd.differentiable (by norm_num) qBase).hasFDerivAt
    have hinl : fderiv ℝ Q qBase ∘L ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ) = 0 := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      rw [show x = x • (1 : ℝ) by simp, map_smul]
      have hp : HasDerivAt (fun r : ℝ ↦ (r, ((0 : ℝ), T₀))) (1, (0, 0)) (0 : ℝ) :=
        (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) ((0 : ℝ), T₀))
      have hcomp : HasDerivAt (fun r ↦ Q (r, (0, T₀)))
          ((fderiv ℝ Q qBase ∘L ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)) 1) (0 : ℝ) :=
        hQ_fd.comp_hasDerivAt (0 : ℝ) hp
      have hd1 : (fderiv ℝ Q qBase ∘L ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)) 1 = 0 :=
        hcomp.unique hQ_dr
      rw [hd1, smul_zero, zero_apply]
    rw [hinl, ContinuousLinearMap.comp_zero] at hst
    exact hst.hasFDerivAt.hasDerivAt.congr_deriv (by ext <;> simp)
  have hν_deriv : deriv ν 0 = 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hp_deriv).deriv
  have hT_deriv : deriv T 0 = 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hp_deriv).deriv
  have hQ_ev : ∀ᶠ r in 𝓝 (0 : ℝ), Q (r, (ν r, T r)) = (0, 0) := by
    simpa [ν, T, hQ_base] using hQ_cdAt.eventually_apply_implicitFunction (by norm_num) hinv
  have hν_d2 : iteratedDeriv 2 ν 0 =
      -2 * firstLyapunovGH (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω / hopfCrossSpeed h 0 (0, 0) := by
    let γ : ℝ → ℝ × (ℝ × ℝ) := fun r ↦ (r, (ν r, T r))
    have hγ_cd : ContDiffAt ℝ 2 γ 0 :=
      contDiffAt_id.prodMk ((hν_cd.of_le (by norm_num)).prodMk (hT_cd.of_le (by norm_num)))
    have hγ₀ : γ 0 = qBase := Prod.ext rfl hp_self
    have hγ_d1 : deriv γ 0 = (1, (0, 0)) := by
      have hp : HasDerivAt γ (1, (0, 0)) (0 : ℝ) := (hasDerivAt_id' (0 : ℝ)).prodMk hp_deriv
      exact hp.deriv
    have hγ_d2 : iteratedDeriv 2 γ 0 = (0, (iteratedDeriv 2 ν 0, iteratedDeriv 2 T 0)) := by
      have hs := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).iteratedDeriv_comp_left hγ_cd (le_refl 2)
      have hs2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).iteratedDeriv_comp_left hγ_cd (le_refl 2)
      have hs3 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).iteratedDeriv_comp_left hγ_cd (le_refl 2)
      ext
      · change (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (iteratedDeriv 2 γ 0) = 0
        rw [← hs]
        change iteratedDeriv 2 (fun r : ℝ ↦ r) 0 = 0
        rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_id'', deriv_const]
      · change ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (iteratedDeriv 2 γ 0) = iteratedDeriv 2 ν 0
        rw [← hs2]; rfl
      · change ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (iteratedDeriv 2 γ 0) = iteratedDeriv 2 T 0
        rw [← hs3]; rfl
    have hcomp2 := TauCeti.iteratedDeriv_two_comp
      (hQ_cd.of_le (by norm_num)).contDiffAt hγ_cd
    have hzero2 : iteratedDeriv 2 (Q ∘ γ) 0 = (0, 0) := by
      have hQγ_ev : (Q ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ ((0 : ℝ), (0 : ℝ)) := hQ_ev
      rw [hQγ_ev.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one, deriv_const',
        deriv_const]
      rfl
    rw [hγ₀, hγ_d1, hγ_d2] at hcomp2
    have hd2_Q : fderiv ℝ (fderiv ℝ Q) qBase (1, (0, 0)) (1, (0, 0)) =
        iteratedDeriv 2 (fun r ↦ Q (r, (0, T₀))) 0 := by
      let lQ : ℝ → ℝ × (ℝ × ℝ) := fun r ↦ (r, ((0 : ℝ), T₀))
      have hlQ_cd : ContDiffAt ℝ 2 lQ (0 : ℝ) := contDiffAt_id.prodMk contDiffAt_const
      have hline := TauCeti.iteratedDeriv_two_comp (hQ_cd.of_le (by norm_num)).contDiffAt hlQ_cd
      have hl1 : deriv lQ 0 = (1, (0, 0)) := by
        have hp : HasDerivAt lQ (1, (0, 0)) (0 : ℝ) :=
          (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) ((0 : ℝ), T₀))
        exact hp.deriv
      have hl2 : iteratedDeriv 2 lQ 0 = 0 := by
        have hd1 : deriv lQ = fun _ ↦ (1, (0, 0)) := funext fun r ↦ by
          have hp : HasDerivAt lQ (1, (0, 0)) r :=
            (hasDerivAt_id' r).prodMk (hasDerivAt_const r ((0 : ℝ), T₀))
          exact hp.deriv
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
      rw [show lQ 0 = qBase from rfl, hl1, hl2, map_zero, add_zero] at hline
      exact hline.symm
    have hDQ_eval : fderiv ℝ Q qBase (0, (iteratedDeriv 2 ν 0, iteratedDeriv 2 T 0)) =
        (fderiv ℝ Q qBase ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
          (iteratedDeriv 2 ν 0, iteratedDeriv 2 T 0) := rfl
    have hfst_eq := congrArg Prod.fst (hzero2.symm.trans hcomp2)
    change 0 = (fderiv ℝ (fderiv ℝ Q) qBase (1, 0, 0) (1, 0, 0)).1 +
      (fderiv ℝ Q qBase (0, iteratedDeriv 2 ν 0, iteratedDeriv 2 T 0)).1 at hfst_eq
    rw [hd2_Q, hDQ_eval, hQ_fderiv_inr] at hfst_eq
    simp only [ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
      smul_eq_mul, hQ_d2r_fst] at hfst_eq
    have hcoeff : iteratedDeriv 2 ν 0 * ((2 * Real.pi / ω) * hopfCrossSpeed h 0 (0, 0)) =
        -((4 * Real.pi / ω) * firstLyapunovGH (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω) := by
      linarith
    rw [eq_div_of_mul_eq ha_ne hcoeff]
    field_simp [hω.ne', hcross]; ring
  have hh_zero_unique : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (0, 0)), h q.1 q.2 = (0, 0) → q.2 = (0, 0) := by
    have hG4 : ContDiffAt ℝ (4 : WithTop ℕ∞) G (0, (0, 0)) := by exact_mod_cast hh_cd
    have hG_fd : fderiv ℝ G (0, (0, 0)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) =
        prodMatrixCLM (stdHopfMatrix ω) := by
      have hfd := (hG4.differentiableAt (by norm_num)).hasFDerivAt.comp (0, 0)
        (hasFDerivAt_prodMk_right (0 : ℝ) (0, 0))
      have heq : fderiv ℝ (G ∘ Prod.mk (0 : ℝ)) (0, 0) = prodMatrixCLM (stdHopfMatrix ω) := by
        change fderiv ℝ (h 0) (0, 0) = _
        rw [← hh_J, prodFDerivMatrix_def, prodMatrixCLM_prodCLMMatrix]
      exact hfd.fderiv.symm.trans heq
    have hJdet : (stdHopfMatrix ω).det ≠ 0 := by simp [Matrix.det_fin_two, hω.ne']
    have hG_inv : (fderiv ℝ G (0, (0, 0)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
      rw [hG_fd]
      exact .of_inverse (ContinuousLinearMap.ext (prodMatrixCLM_mul_inv_cancel hJdet))
        (ContinuousLinearMap.ext (prodMatrixCLM_inv_mul_cancel hJdet))
    let zEq : ℝ → ℝ × ℝ := hG4.implicitFunction (by norm_num) hG_inv
    have hzEq_iff := hG4.eventually_apply_eq_iff_implicitFunction (by norm_num) hG_inv
    have hG0 : G (0, (0, 0)) = (0, 0) := hh_zero.self_of_nhds
    have hzEq_zero : ∀ᶠ ν : ℝ in 𝓝 0, zEq ν = (0, 0) := by
      have hz_mem : ∀ᶠ ν : ℝ in 𝓝 0, G (ν, (0, 0)) = G (0, (0, 0)) ↔ zEq ν = (0, 0) :=
        (continuousAt_id.prodMk continuousAt_const :
          ContinuousAt (fun ν : ℝ ↦ (ν, ((0 : ℝ), (0 : ℝ)))) 0).tendsto.eventually hzEq_iff
      filter_upwards [hh_zero, hz_mem] with ν hν hiff
      exact hiff.mp (by change h ν (0, 0) = G (0, (0, 0)); rw [hν, hG0])
    filter_upwards [hzEq_iff, continuousAt_fst.tendsto.eventually hzEq_zero] with q hiff hz hhq
    have hqz : zEq q.1 = q.2 := hiff.mp (by change h q.1 q.2 = G (0, (0, 0)); rw [hhq, hG0])
    exact hqz.symm.trans hz
  -- Neighborhood δ extraction and Γ derivatives
  let Γ : ℝ → ℝ → ℝ × ℝ := fun r t ↦ Φ (ν r) (r, 0) t
  obtain ⟨Uν, hUν, hν_cdOn⟩ := hν_cd.contDiffOn (m := 3) le_rfl (by simp)
  obtain ⟨δ_cd, hδ_cd, hball_cd⟩ := Metric.mem_nhds_iff.mp hUν
  obtain ⟨r_uniq, hr_uniq, huniq_ball⟩ := Metric.mem_nhds_iff.mp hh_zero_unique
  have hΓ_cdOn_base : ContDiffOn ℝ 3 (fun q : ℝ × ℝ ↦ Γ q.1 q.2) (ball 0 δ_cd ×ˢ univ) := by
    have hν_ball : ContDiffOn ℝ 3 (fun q : ℝ × ℝ ↦ ν q.1) (ball 0 δ_cd ×ˢ univ) :=
      (hν_cdOn.mono hball_cd).comp contDiffOn_fst fun _ hq ↦ hq.1
    exact (hPhi_cd.of_le (by norm_num)).comp_contDiffOn
      ((hν_ball.prodMk (contDiffOn_fst.prodMk contDiffOn_const)).prodMk contDiffOn_snd)
  have hΓ₀ : ∀ t : ℝ, Γ 0 t = (0, 0) := fun t ↦ by
    dsimp only [Γ, Φ]; rw [hν₀, cutoffFlow_zero_z hV_lip hcut_zero 0 t]
  have htube_ev : ∀ ρ > 0, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) (2 * T₀), ‖Γ r t‖ < ρ := by
    intro ρ hρ
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ ↦ ?_
    have hcont_t : ContinuousAt (fun q : ℝ × ℝ ↦ Γ q.1 q.2) (0, t) :=
      hΓ_cdOn_base.continuousOn.continuousAt
        ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨mem_ball_self hδ_cd, mem_univ t⟩)
    have htend : Tendsto (fun q : ℝ × ℝ ↦ Γ q.1 q.2) (𝓝 (0, t)) (𝓝 0) := by
      have h0t : Γ 0 t = 0 := hΓ₀ t
      simpa only [h0t] using hcont_t.tendsto
    exact (htend.eventually (Metric.ball_mem_nhds 0 hρ)).mono fun q hq ↦ mem_ball_zero_iff.mp hq
  let ρ₁ : ℝ := min (ρ₀ / 2) (r_uniq / 2)
  have hρ₁ : 0 < ρ₁ := lt_min (half_pos hρ₀) (half_pos hr_uniq)
  have hT_range : ∀ᶠ r in 𝓝 (0 : ℝ), T r ∈ Ioo (T₀ / 2) (2 * T₀) :=
    hT_cd.continuousAt.eventually (by rw [hT₀_eq]; exact Ioo_mem_nhds (by linarith) (by linarith))
  have hν_small : ∀ᶠ r in 𝓝 (0 : ℝ), |ν r| < ρ₁ := by
    have htend : Tendsto ν (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [hν₀] using hν_cd.continuousAt.tendsto
    exact (htend.eventually (Metric.ball_mem_nhds (0 : ℝ) hρ₁)).mono fun r hr ↦ by
      simpa only [mem_ball, Real.dist_eq, sub_zero] using hr
  have hall_ev : ∀ᶠ r in 𝓝 (0 : ℝ),
      r ∈ ball (0 : ℝ) δ_cd ∧ Q (r, (ν r, T r)) = (0, 0) ∧
      T r ∈ Ioo (T₀ / 2) (2 * T₀) ∧ |ν r| < ρ₁ ∧
      ∀ t ∈ Icc (0 : ℝ) (2 * T₀), ‖Γ r t‖ < ρ₁ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_cd, hQ_ev, hT_range, hν_small,
      htube_ev ρ₁ hρ₁] with r h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hall_ev
  have hΓ_per : ∀ r ∈ ball (0 : ℝ) δ,
      0 < T r ∧ Function.Periodic (Γ r) (T r) ∧ Γ r 0 = (r, 0) ∧
      ∀ t : ℝ, ‖Γ r t‖ < ρ₁ := fun r hr ↦ by
    obtain ⟨_, hQr, ⟨hT_lo, hT_hi⟩, _, hnorm_Icc⟩ := hδ_ball hr
    have hT_pos : 0 < T r := by linarith
    have hret : Γ r (T r) = (r, 0) := by
      have hh := hHadamard r (ν r) (T r)
      rw [hQr, show r • ((0 : ℝ), (0 : ℝ)) = 0 by ext <;> simp, sub_eq_zero] at hh
      exact hh
    have hper : Function.Periodic (Γ r) (T r) := fun t ↦ by
      dsimp only [Γ, Φ]
      rw [add_comm t (T r), cutoffFlow_add]
      change Φ (ν r) (Γ r (T r)) t = Φ (ν r) (r, 0) t
      rw [hret]
    have hnorm_all : ∀ t : ℝ, ‖Γ r t‖ < ρ₁ := fun t ↦ by
      let k : ℤ := ⌊t / T r⌋
      have hs1 : 0 ≤ t - (k : ℝ) * T r := by
        have := mul_le_mul_of_nonneg_right (Int.floor_le (t / T r)) hT_pos.le
        rw [div_mul_cancel₀ _ hT_pos.ne'] at this; linarith
      have hs2 : t - (k : ℝ) * T r ≤ 2 * T₀ := by
        have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / T r)) hT_pos
        rw [div_mul_cancel₀ _ hT_pos.ne'] at this; linarith
      rw [← hper.sub_int_mul_eq k]
      exact hnorm_Icc _ ⟨hs1, hs2⟩
    exact ⟨hT_pos, hper, cutoffFlow_zero_t hV_lip (ν r) (r, 0), hnorm_all⟩
  have hΓ_d1 : ∀ t : ℝ, 0 ≤ t → deriv (fun r ↦ Γ r t) 0 = (Real.cos (ω * t), Real.sin (ω * t)) := by
    intro t ht
    let ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ Φ p.1 (p.2, 0) t
    have hψ_cd : ContDiff ℝ 4 ψ :=
      hPhi_cd.comp
        ((contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).prodMk contDiff_const)
    let α : ℝ → ℝ × ℝ := fun r ↦ (ν r, r)
    have hα_deriv : HasDerivAt α (0, 1) 0 := by
      have hνd : HasDerivAt ν 0 0 :=
        (hν_cd.differentiableAt (by norm_num)).hasDerivAt.congr_deriv hν_deriv
      exact hνd.prodMk (hasDerivAt_id' (0 : ℝ))
    have hΓ_deriv : HasDerivAt (ψ ∘ α) (fderiv ℝ ψ (0, 0) (0, 1)) 0 := by
      have hfdψ : HasFDerivAt ψ (fderiv ℝ ψ (0, 0)) (α 0) := by
        rw [show α 0 = (0, 0) from Prod.ext hν₀ rfl]
        exact (hψ_cd.differentiable (by norm_num) (0, 0)).hasFDerivAt
      exact hfdψ.comp_hasDerivAt (0 : ℝ) hα_deriv
    have hψ_snd : fderiv ℝ ψ (0, 0) (0, 1) = deriv (fun r ↦ Φ 0 (r, 0) t) 0 := by
      have hp : HasDerivAt (fun r : ℝ ↦ ((0 : ℝ), r)) (0, 1) (0 : ℝ) :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ))
      have hfdψ0 : HasFDerivAt ψ (fderiv ℝ ψ (0, 0)) ((0 : ℝ), (0 : ℝ)) :=
        (hψ_cd.differentiable (by norm_num) (0, 0)).hasFDerivAt
      have hd := (hfdψ0.comp_hasDerivAt (0 : ℝ) hp).deriv
      simpa only [Function.comp_def, ψ] using hd.symm
    change deriv (ψ ∘ α) 0 = _
    rw [hΓ_deriv.deriv, hψ_snd]
    exact hu₁_eq t ht
  have hΓ_d2 : ∀ t ∈ Icc (0 : ℝ) T₀, iteratedDeriv 2 (fun r ↦ Γ r t) 0 =
      u2HopfSol
        (hopfJetFst (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 0)
        (hopfJetFst (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 1)
        (hopfJetFst (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 2)
        (hopfJetSnd (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 0)
        (hopfJetSnd (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 1)
        (hopfJetSnd (h 0) (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 2) ω t := by
    intro t ht
    let ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ Φ p.1 (p.2, 0) t
    have hψ_cd : ContDiff ℝ 4 ψ :=
      hPhi_cd.comp
        ((contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).prodMk contDiff_const)
    let α : ℝ → ℝ × ℝ := fun r ↦ (ν r, r)
    have hα_cd : ContDiffAt ℝ 2 α 0 := (hν_cd.of_le (by norm_num)).prodMk contDiffAt_id
    have hα₀ : α 0 = (0, 0) := Prod.ext hν₀ rfl
    have hα_d1 : deriv α 0 = (0, 1) := by
      have hνd : HasDerivAt ν 0 0 :=
        (hν_cd.differentiableAt (by norm_num)).hasDerivAt.congr_deriv hν_deriv
      have hp : HasDerivAt α (0, 1) (0 : ℝ) := hνd.prodMk (hasDerivAt_id' (0 : ℝ))
      exact hp.deriv
    have hα_d2 : iteratedDeriv 2 α 0 = (iteratedDeriv 2 ν 0, 0) := by
      have hs1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedDeriv_comp_left hα_cd (le_refl 2)
      have hs2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedDeriv_comp_left hα_cd (le_refl 2)
      ext
      · change ContinuousLinearMap.fst ℝ ℝ ℝ (iteratedDeriv 2 α 0) = iteratedDeriv 2 ν 0
        rw [← hs1]; rfl
      · change ContinuousLinearMap.snd ℝ ℝ ℝ (iteratedDeriv 2 α 0) = 0
        rw [← hs2]
        change iteratedDeriv 2 (fun r : ℝ ↦ r) 0 = 0
        rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_id'', deriv_const]
    have hcomp2 := TauCeti.iteratedDeriv_two_comp
      (hψ_cd.of_le (by norm_num)).contDiffAt hα_cd
    rw [hα₀, hα_d1, hα_d2] at hcomp2
    have hψ_fst_zero : fderiv ℝ ψ (0, 0) (iteratedDeriv 2 ν 0, 0) = (0, 0) := by
      have h10 : fderiv ℝ ψ (0, 0) (1, 0) = (0, 0) := by
        let l₀ : ℝ → ℝ × ℝ := fun a ↦ (a, 0)
        have hconst : ψ ∘ l₀ = fun _ ↦ (0, 0) :=
          funext fun a ↦ cutoffFlow_zero_z hV_lip hcut_zero a t
        have hp : HasDerivAt l₀ (1, 0) (0 : ℝ) :=
          (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
        have hfdψ0 : HasFDerivAt ψ (fderiv ℝ ψ (0, 0)) (l₀ 0) :=
          (hψ_cd.differentiable (by norm_num) (0, 0)).hasFDerivAt
        have hd := (hfdψ0.comp_hasDerivAt (0 : ℝ) hp).deriv
        rw [hconst, deriv_const] at hd
        exact hd.symm
      rw [show (iteratedDeriv 2 ν 0, (0 : ℝ)) = iteratedDeriv 2 ν 0 • ((1 : ℝ), (0 : ℝ)) by
        ext <;> simp, map_smul, h10]; ext <;> simp
    have hψ_snd2 : fderiv ℝ (fderiv ℝ ψ) (0, 0) (0, 1) (0, 1) =
        deriv (fun r ↦ D₁ r 0 t) 0 := by
      let lψ : ℝ → ℝ × ℝ := fun r ↦ ((0 : ℝ), r)
      have hlψ_cd : ContDiffAt ℝ 2 lψ (0 : ℝ) := contDiffAt_const.prodMk contDiffAt_id
      have hline := TauCeti.iteratedDeriv_two_comp (hψ_cd.of_le (by norm_num)).contDiffAt hlψ_cd
      have hl1 : deriv lψ 0 = (0, 1) := by
        have hp : HasDerivAt lψ (0, 1) (0 : ℝ) :=
          (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ))
        exact hp.deriv
      have hl2 : iteratedDeriv 2 lψ 0 = 0 := by
        have hd1 : deriv lψ = fun _ ↦ (0, 1) := funext fun r ↦ by
          have hp : HasDerivAt lψ (0, 1) r :=
            (hasDerivAt_const r (0 : ℝ)).prodMk (hasDerivAt_id' r)
          exact hp.deriv
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
      rw [show lψ 0 = (0, 0) from rfl, hl1, hl2, map_zero, add_zero] at hline
      change iteratedDeriv 2 (fun r ↦ Φ 0 (r, 0) t) 0 = _ at hline
      rw [← hline, iteratedDeriv_succ, iteratedDeriv_one]
    have hu2_val : deriv (fun r ↦ D₁ r 0 t) 0 = u2HopfSol
        (hopfJetFst f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 0)
        (hopfJetFst f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 1)
        (hopfJetFst f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 2)
        (hopfJetSnd f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 2 0)
        (hopfJetSnd f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 1 1)
        (hopfJetSnd f₀ (0, 0) (1, 0) (stdHopfMatrix ω) ω 0 2) ω t := hu₂_eq ht
    change iteratedDeriv 2 (ψ ∘ α) 0 = _
    rw [hcomp2, hψ_fst_zero, show fderiv ℝ (fderiv ℝ ψ) (0, 0) (0, 1) (0, 1) + ((0 : ℝ), (0 : ℝ)) =
      fderiv ℝ (fderiv ℝ ψ) (0, 0) (0, 1) (0, 1) by ext <;> simp, hψ_snd2, hu2_val,
      (hjet_eq 2 0).1, (hjet_eq 1 1).1, (hjet_eq 0 2).1,
      (hjet_eq 2 0).2, (hjet_eq 1 1).2, (hjet_eq 0 2).2]
  refine ⟨δ, ν, T, Γ, hδ, hν₀, hT₀_eq, hν_cd, hT_cd, hν_deriv, hT_deriv, hν_d2,
    hΓ_cdOn_base.mono (Set.prod_mono (fun r hr ↦ (hδ_ball hr).1) Subset.rfl),
    hΓ₀, hΓ_d1, hΓ_d2, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨hT_pos, hper, hΓ_0, hnorm_all⟩ := hΓ_per r hr
    have hν_r : |ν r| < ρ₁ := (hδ_ball hr).2.2.2.1
    have hρ₁_ρ₀ : ρ₁ ≤ ρ₀ / 2 := min_le_left _ _
    refine ⟨hT_pos, hper, hΓ_0, fun t ↦ ?_, fun t ↦ ?_⟩
    · have hmemK : (ν r, Γ r t) ∈ closedBall (0 : ℝ) ρ₀ ×ˢ closedBall (0 : ℝ × ℝ) ρ₀ :=
        ⟨mem_closedBall_zero_iff.mpr (by rw [Real.norm_eq_abs]; linarith),
         mem_closedBall_zero_iff.mpr (by linarith [hnorm_all t])⟩
      have hcut_eq : hcut (ν r, Γ r t) = h (ν r) (Γ r t) := (hcut_ev _ hmemK).self_of_nhds
      rw [← hcut_eq]
      exact cutoffFlow_deriv hV_lip (ν r) (r, 0) t
    · have hmemU : (ν r, Γ r t) ∈ ball (0 : ℝ) (2 * ρ₀) ×ˢ ball (0 : ℝ × ℝ) (2 * ρ₀) :=
        ⟨mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs]; linarith),
         mem_ball_zero_iff.mpr (by linarith [hnorm_all t])⟩
      exact hG_cdOn.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hmemU)
  · intro r hr hr0
    obtain ⟨_, _, hΓ_0, hnorm_all⟩ := hΓ_per r hr
    have hν_r : |ν r| < ρ₁ := (hδ_ball hr).2.2.2.1
    have hnonzero : ∀ t : ℝ, Γ r t ≠ (0, 0) := fun t hzt ↦ by
      have hback : (r, (0 : ℝ)) = Φ (ν r) (0, 0) (-t) := by
        calc (r, (0 : ℝ)) = Φ (ν r) (r, 0) 0 := (cutoffFlow_zero_t hV_lip (ν r) (r, 0)).symm
          _ = Φ (ν r) (r, 0) (t + -t) := by rw [add_neg_cancel]
          _ = Φ (ν r) (Γ r t) (-t) := cutoffFlow_add hV_lip (ν r) (r, 0) t (-t)
          _ = Φ (ν r) (0, 0) (-t) := by rw [hzt]
      dsimp only [Φ] at hback
      rw [cutoffFlow_zero_z hV_lip hcut_zero (ν r) (-t)] at hback
      exact hr0 (congrArg Prod.fst hback)
    have hnc : ∃ t₁ t₂ : ℝ, Γ r t₁ ≠ Γ r t₂ := by
      by_contra hconst; push Not at hconst
      have hconst_fn : Γ r = fun _ ↦ (r, 0) := funext fun t ↦ (hconst t 0).trans hΓ_0
      have hρ₁_ρ₀ : ρ₁ ≤ ρ₀ / 2 := min_le_left _ _
      have hρ₁_ru : ρ₁ ≤ r_uniq / 2 := min_le_right _ _
      have hmemK : (ν r, Γ r 0) ∈ closedBall (0 : ℝ) ρ₀ ×ˢ closedBall (0 : ℝ × ℝ) ρ₀ :=
        ⟨mem_closedBall_zero_iff.mpr (by rw [Real.norm_eq_abs]; linarith),
         mem_closedBall_zero_iff.mpr (by linarith [hnorm_all 0])⟩
      have hderiv_0 := cutoffFlow_deriv hV_lip (ν r) (r, 0) 0
      change HasDerivAt (Γ r) (hcut (ν r, Γ r 0)) 0 at hderiv_0
      have hconst_deriv : HasDerivAt (Γ r) (0, 0) 0 := by
        rw [hconst_fn]; exact hasDerivAt_const (0 : ℝ) (r, (0 : ℝ))
      have hh0 : hcut (ν r, Γ r 0) = (0, 0) := hderiv_0.unique hconst_deriv
      rw [(hcut_ev _ hmemK).self_of_nhds, hΓ_0] at hh0
      have hball_u : (ν r, ((r, (0 : ℝ)) : ℝ × ℝ)) ∈ ball ((0 : ℝ), ((0 : ℝ), (0 : ℝ))) r_uniq := by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        have hr_norm : ‖(r, (0 : ℝ))‖ < ρ₁ := by simpa [hΓ_0] using hnorm_all 0
        exact ⟨by rw [Real.dist_eq, sub_zero]; linarith,
          by change dist (r, (0 : ℝ)) 0 < r_uniq; rw [dist_zero_right]; linarith⟩
      have hzero := huniq_ball hball_u hh0
      exact hr0 (congrArg Prod.fst hzero)
    exact ⟨hnc, hnonzero⟩
  · intro ρ hρ
    have htmp_ev : ∀ᶠ r in 𝓝 (0 : ℝ),
        r ∈ ball (0 : ℝ) δ ∧ ∀ t ∈ Icc (0 : ℝ) (2 * T₀), ‖Γ r t‖ < ρ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ, htube_ev ρ hρ] with r h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨δ_tmp, hδ_tmp, hball_tmp⟩ := Metric.mem_nhds_iff.mp htmp_ev
    let δ' := min δ_tmp (δ / 2)
    refine ⟨δ', ⟨lt_min hδ_tmp (half_pos hδ), lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)⟩,
      fun r hr t ↦ ?_⟩
    have hr_δ : r ∈ ball (0 : ℝ) δ :=
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hr).trans (lt_of_le_of_lt (min_le_right _ _)
        (half_lt_self hδ)))
    have hr_tmp : r ∈ ball (0 : ℝ) δ_tmp :=
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hr).trans_le (min_le_left _ _))
    obtain ⟨hT_pos, hper, _, _⟩ := hΓ_per r hr_δ
    obtain ⟨_, hT_hi⟩ := (hδ_ball hr_δ).2.2.1
    let k : ℤ := ⌊t / T r⌋
    have hs1 : 0 ≤ t - (k : ℝ) * T r := by
      have := mul_le_mul_of_nonneg_right (Int.floor_le (t / T r)) hT_pos.le
      rw [div_mul_cancel₀ _ hT_pos.ne'] at this; linarith
    have hs2 : t - (k : ℝ) * T r ≤ 2 * T₀ := by
      have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / T r)) hT_pos
      rw [div_mul_cancel₀ _ hT_pos.ne'] at this; linarith
    rw [← hper.sub_int_mul_eq k]
    exact (hball_tmp hr_tmp).2 _ ⟨hs1, hs2⟩

end CanonicalHopfProof

end ODE

end
