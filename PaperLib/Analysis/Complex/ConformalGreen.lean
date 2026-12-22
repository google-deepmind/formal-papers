/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Equivalence

/-!
# Conformal Green's Function on Simply Connected Domains and Planar Angle Sectors

This module develops the conformal Green's function on simply connected open proper subdomains of
`ℂ` via the Riemann mapping theorem and the Schwarz--Pick lemma, together with planar angle sectors
and the explicit sector Green's function and two-sided growth bounds.

## Main declarations

* `Complex.conformalGreen`, `Complex.conformalGreenReal`: the `EReal`-valued and real-valued
  conformal Green's function on a simply connected open proper subset `Ω ⊂ ℂ`.
* `Complex.conformalGreen_eq_of_bijOn`, `Complex.conformalGreenReal_eq_of_bijOn`: well-definedness
  (independence of the chosen Riemann map onto `Metric.ball 0 1`).
* `Complex.conformalGreen_symm`, `Complex.conformalGreen_nonneg`,
  `Complex.conformalGreenReal_ball_zero`, `Complex.conformalGreen_conformal_invariant`,
  `Complex.conformalGreen_mono`: symmetry, nonnegativity, the unit-disc formula
  `g_𝔻(0, z) = log (1 / ‖z‖)`, conformal invariance, and domain monotonicity.
* `Complex.exists_pos_mul_conformalGreenReal_le_of_bijOn_ball`: pole-comparison inequality for
  two interior poles away from a neighborhood of the reference pole.
* `Complex.openAngleSector`, `Complex.closedAngleSector`, `Complex.halfOpenAngleSectorLeft`,
  `Complex.halfOpenAngleSectorRight`: planar angular sectors, their openness, connectedness,
  simple connectivity, and positive-direction translation invariance.
* `Complex.bijOn_cpow_cayley_openAngleSector`, `Complex.conformalGreenReal_openAngleSector_symm`,
  `Complex.conformalGreenReal_openAngleSector_bounds`: explicit biholomorphism of a symmetric
  sector onto the unit disc, explicit sector Green's function, and two-sided radial-angular bounds.

## References

* Maria Kourou, Eleftherios K. Theodosiadis, Konstantinos Zarvalis, *Eigenvalues for
  Infinitesimal Generators of Semigroups of Composition Operators*, arXiv:2508.00666 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ComplexConjugate Real

namespace Complex

/-! ### Part 1: Conformal Green's Function on Simply Connected Proper Domains -/

section ConformalGreen

private lemma pseudoHyperbolicExpr_bijOn_le {Ω₁ Ω₂ : Set ℂ} (hΩ₁o : IsOpen Ω₁)
    (hsub : Ω₁ ⊆ Ω₂) {f₁ f₂ : ℂ → ℂ} (hf₁ : DifferentiableOn ℂ f₁ Ω₁)
    (hbij₁ : BijOn f₁ Ω₁ (ball 0 1)) (hf₂ : DifferentiableOn ℂ f₂ Ω₂)
    (hmaps₂ : MapsTo f₂ Ω₂ (ball 0 1)) {z w : ℂ} (hz : z ∈ Ω₁) (hw : w ∈ Ω₁) :
    TauCeti.pseudoHyperbolicExpr (f₂ z) (f₂ w) ≤
      TauCeti.pseudoHyperbolicExpr (f₁ z) (f₁ w) := by
  have hinv_diff : DifferentiableOn ℂ (Function.invFunOn f₁ Ω₁) (ball 0 1) := by
    have hinv := DifferentiableOn.invFunOn hf₁ hΩ₁o hbij₁.injOn
    rwa [hbij₁.image_eq] at hinv
  have hinv_maps : MapsTo (Function.invFunOn f₁ Ω₁) (ball 0 1) Ω₁ :=
    hbij₁.surjOn.mapsTo_invFunOn
  have hg_diff : DifferentiableOn ℂ (f₂ ∘ Function.invFunOn f₁ Ω₁) (ball 0 1) :=
    hf₂.comp hinv_diff (hinv_maps.mono_right hsub)
  have hg_maps : MapsTo (f₂ ∘ Function.invFunOn f₁ Ω₁) (ball 0 1) (ball 0 1) :=
    hmaps₂.comp (hinv_maps.mono_right hsub)
  have hsp := TauCeti.pseudoHyperbolicExpr_map_le hg_diff hg_maps
    (hbij₁.mapsTo hz) (hbij₁.mapsTo hw)
  simpa [Function.comp_apply, hbij₁.injOn.leftInvOn_invFunOn hz,
    hbij₁.injOn.leftInvOn_invFunOn hw] using hsp

private lemma pseudoHyperbolicExpr_eq_of_bijOn {Ω : Set ℂ} (hΩo : IsOpen Ω)
    {f₁ f₂ : ℂ → ℂ} (hf₁ : DifferentiableOn ℂ f₁ Ω) (hbij₁ : BijOn f₁ Ω (ball 0 1))
    (hf₂ : DifferentiableOn ℂ f₂ Ω) (hbij₂ : BijOn f₂ Ω (ball 0 1))
    {z w : ℂ} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    TauCeti.pseudoHyperbolicExpr (f₁ z) (f₁ w) =
      TauCeti.pseudoHyperbolicExpr (f₂ z) (f₂ w) :=
  le_antisymm
    (pseudoHyperbolicExpr_bijOn_le hΩo Subset.rfl hf₂ hbij₂ hf₁ hbij₁.mapsTo hz hw)
    (pseudoHyperbolicExpr_bijOn_le hΩo Subset.rfl hf₁ hbij₁ hf₂ hbij₂.mapsTo hz hw)

/-- The conformal Green's function `g_Ω(z, w) : EReal` on a simply connected open proper subset
`Ω ⊂ ℂ`: `⊤` on the diagonal of `Ω`, `-log (pseudoHyperbolicExpr (φ z) (φ w))` for distinct
`z, w ∈ Ω` (independent of the Riemann map `φ : Ω → ball 0 1`), and `0` outside `Ω × Ω` or on
non-simply-connected / improper domains. -/
noncomputable def conformalGreen (Ω : Set ℂ) (z w : ℂ) : EReal :=
  @dite _ (IsOpen Ω ∧ IsSimplyConnected Ω ∧ Ω ≠ univ) (Classical.propDecidable _)
    (fun h =>
      @ite _ (z ∈ Ω ∧ w ∈ Ω) (Classical.propDecidable _)
        (@ite _ (z = w) (Classical.propDecidable _) ⊤
          ((-Real.log (TauCeti.pseudoHyperbolicExpr
            (Classical.choose
              (TauCeti.exists_bijOn_ball_differentiableOn_invFunOn h.1 h.2.1 h.2.2) z)
            (Classical.choose
              (TauCeti.exists_bijOn_ball_differentiableOn_invFunOn h.1 h.2.1 h.2.2) w)) :
            ℝ) : EReal))
        0)
    (fun _ => 0)

/-- Definitional expansion of `Complex.conformalGreen`. -/
theorem conformalGreen_def (Ω : Set ℂ) (z w : ℂ) :
    conformalGreen Ω z w =
      @dite _ (IsOpen Ω ∧ IsSimplyConnected Ω ∧ Ω ≠ univ) (Classical.propDecidable _)
        (fun h =>
          @ite _ (z ∈ Ω ∧ w ∈ Ω) (Classical.propDecidable _)
            (@ite _ (z = w) (Classical.propDecidable _) ⊤
              ((-Real.log (TauCeti.pseudoHyperbolicExpr
                (Classical.choose
                  (TauCeti.exists_bijOn_ball_differentiableOn_invFunOn h.1 h.2.1 h.2.2) z)
                (Classical.choose
                  (TauCeti.exists_bijOn_ball_differentiableOn_invFunOn h.1 h.2.1 h.2.2) w)) :
                ℝ) : EReal))
            0)
        (fun _ => 0) := by
  rfl

/-- The real-valued conformal Green's function `(conformalGreen Ω z w).toReal`, agreeing with
`conformalGreen Ω z w` off the diagonal and taking the totalized default `0` on the diagonal. -/
noncomputable def conformalGreenReal (Ω : Set ℂ) (z w : ℂ) : ℝ :=
  (conformalGreen Ω z w).toReal

/-- Definitional expansion of `Complex.conformalGreenReal`. -/
theorem conformalGreenReal_def (Ω : Set ℂ) (z w : ℂ) :
    conformalGreenReal Ω z w = (conformalGreen Ω z w).toReal := by
  rfl

@[simp]
theorem conformalGreen_self {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsSimplyConnected Ω)
    (hΩ : Ω ≠ univ) {z : ℂ} (hz : z ∈ Ω) :
    conformalGreen Ω z z = ⊤ := by
  rw [conformalGreen_def]
  have hdom : IsOpen Ω ∧ IsSimplyConnected Ω ∧ Ω ≠ univ := ⟨hΩo, hΩc, hΩ⟩
  rw [dite_eq_left hdom, ite_eq_left ⟨hz, hz⟩, ite_eq_left rfl]

@[simp]
theorem conformalGreenReal_self (Ω : Set ℂ) (z : ℂ) :
    conformalGreenReal Ω z z = 0 := by
  rw [conformalGreenReal_def, conformalGreen_def]
  by_cases h : IsOpen Ω ∧ IsSimplyConnected Ω ∧ Ω ≠ univ
  · rw [dite_eq_left h]
    by_cases hz : z ∈ Ω ∧ z ∈ Ω
    · rw [ite_eq_left hz, ite_eq_left rfl, EReal.toReal_top]
    · rw [ite_eq_right hz, EReal.toReal_zero]
  · rw [dite_eq_right h, EReal.toReal_zero]

theorem conformalGreen_eq_zero_of_not_mem_left {Ω : Set ℂ} {z w : ℂ} (hz : z ∉ Ω) :
    conformalGreen Ω z w = 0 := by
  rw [conformalGreen_def]
  by_cases h : IsOpen Ω ∧ IsSimplyConnected Ω ∧ Ω ≠ univ
  · have hmem : ¬(z ∈ Ω ∧ w ∈ Ω) := fun hzw => hz hzw.1
    rw [dite_eq_left h, ite_eq_right hmem]
  · rw [dite_eq_right h]

theorem conformalGreen_eq_zero_of_not_mem_right {Ω : Set ℂ} {z w : ℂ} (hw : w ∉ Ω) :
    conformalGreen Ω z w = 0 := by
  rw [conformalGreen_def]
  by_cases h : IsOpen Ω ∧ IsSimplyConnected Ω ∧ Ω ≠ univ
  · have hmem : ¬(z ∈ Ω ∧ w ∈ Ω) := fun hzw => hw hzw.2
    rw [dite_eq_left h, ite_eq_right hmem]
  · rw [dite_eq_right h]

/-- **Independence of the Riemann map**: for any holomorphic bijection `f : Ω → ball 0 1`,
`conformalGreen Ω z w = ((-Real.log (pseudoHyperbolicExpr (f z) (f w)) : ℝ) : EReal)` for distinct
`z, w ∈ Ω`. -/
theorem conformalGreen_eq_of_bijOn {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsSimplyConnected Ω)
    (hΩ : Ω ≠ univ) {f : ℂ → ℂ} (hbij : BijOn f Ω (ball 0 1)) (hf : DifferentiableOn ℂ f Ω)
    {z w : ℂ} (hz : z ∈ Ω) (hw : w ∈ Ω) (hzw : z ≠ w) :
    conformalGreen Ω z w =
      ((-Real.log (TauCeti.pseudoHyperbolicExpr (f z) (f w)) : ℝ) : EReal) := by
  rw [conformalGreen_def]
  have hdom : IsOpen Ω ∧ IsSimplyConnected Ω ∧ Ω ≠ univ := ⟨hΩo, hΩc, hΩ⟩
  rw [dite_eq_left hdom, ite_eq_left ⟨hz, hw⟩, ite_eq_right hzw]
  have hspec :=
    Classical.choose_spec (TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hΩo hΩc hΩ)
  rw [pseudoHyperbolicExpr_eq_of_bijOn hΩo hspec.2.1 hspec.1 hf hbij hz hw]

/-- Real-valued version of `Complex.conformalGreen_eq_of_bijOn`. -/
theorem conformalGreenReal_eq_of_bijOn {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsSimplyConnected Ω)
    (hΩ : Ω ≠ univ) {f : ℂ → ℂ} (hbij : BijOn f Ω (ball 0 1)) (hf : DifferentiableOn ℂ f Ω)
    {z w : ℂ} (hz : z ∈ Ω) (hw : w ∈ Ω) (hzw : z ≠ w) :
    conformalGreenReal Ω z w = -Real.log (TauCeti.pseudoHyperbolicExpr (f z) (f w)) := by
  rw [conformalGreenReal_def, conformalGreen_eq_of_bijOn hΩo hΩc hΩ hbij hf hz hw hzw,
    EReal.toReal_coe]

/-- Symmetry of the conformal Green's function. -/
theorem conformalGreen_symm (Ω : Set ℂ) (z w : ℂ) :
    conformalGreen Ω z w = conformalGreen Ω w z := by
  rw [conformalGreen_def, conformalGreen_def]
  by_cases h : IsOpen Ω ∧ IsSimplyConnected Ω ∧ Ω ≠ univ
  · rw [dite_eq_left h, dite_eq_left h]
    by_cases hmem : z ∈ Ω ∧ w ∈ Ω
    · have hmem' : w ∈ Ω ∧ z ∈ Ω := ⟨hmem.2, hmem.1⟩
      rw [ite_eq_left hmem, ite_eq_left hmem']
      by_cases hzw : z = w
      · rw [ite_eq_left hzw, ite_eq_left hzw.symm]
      · rw [ite_eq_right hzw, ite_eq_right (Ne.symm hzw), TauCeti.pseudoHyperbolicExpr_comm]
    · have hmem' : ¬(w ∈ Ω ∧ z ∈ Ω) := fun hm => hmem ⟨hm.2, hm.1⟩
      rw [ite_eq_right hmem, ite_eq_right hmem']
  · rw [dite_eq_right h, dite_eq_right h]

/-- Symmetry of `Complex.conformalGreenReal`. -/
theorem conformalGreenReal_symm (Ω : Set ℂ) (z w : ℂ) :
    conformalGreenReal Ω z w = conformalGreenReal Ω w z := by
  rw [conformalGreenReal_def, conformalGreenReal_def, conformalGreen_symm]

/-- Nonnegativity of the conformal Green's function. -/
theorem conformalGreen_nonneg (Ω : Set ℂ) (z w : ℂ) :
    0 ≤ conformalGreen Ω z w := by
  rw [conformalGreen_def]
  by_cases h : IsOpen Ω ∧ IsSimplyConnected Ω ∧ Ω ≠ univ
  · rw [dite_eq_left h]
    by_cases hmem : z ∈ Ω ∧ w ∈ Ω
    · rw [ite_eq_left hmem]
      by_cases hzw : z = w
      · rw [ite_eq_left hzw]; exact le_top
      · rw [ite_eq_right hzw]
        have hspec := Classical.choose_spec
          (TauCeti.exists_bijOn_ball_differentiableOn_invFunOn h.1 h.2.1 h.2.2)
        set φ := Classical.choose
          (TauCeti.exists_bijOn_ball_differentiableOn_invFunOn h.1 h.2.1 h.2.2)
        have hlt : TauCeti.pseudoHyperbolicExpr (φ z) (φ w) < 1 :=
          TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball
            (hspec.1.mapsTo hmem.1) (hspec.1.mapsTo hmem.2)
        have hpos : 0 < TauCeti.pseudoHyperbolicExpr (φ z) (φ w) := by
          refine lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg _ _) ?_
          intro heq
          have hpeq := (TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball
            (hspec.1.mapsTo hmem.1) (hspec.1.mapsTo hmem.2)).mp heq.symm
          exact hzw (hspec.1.injOn hmem.1 hmem.2 hpeq)
        have hlog : Real.log (TauCeti.pseudoHyperbolicExpr (φ z) (φ w)) < 0 :=
          Real.log_neg hpos hlt
        exact EReal.coe_nonneg.mpr (neg_nonneg.mpr hlog.le)
    · rw [ite_eq_right hmem]
  · rw [dite_eq_right h]

/-- Nonnegativity of `Complex.conformalGreenReal`. -/
theorem conformalGreenReal_nonneg (Ω : Set ℂ) (z w : ℂ) :
    0 ≤ conformalGreenReal Ω z w :=
  EReal.toReal_nonneg (conformalGreen_nonneg Ω z w)

/-- Strict positivity of `Complex.conformalGreenReal` for distinct interior points. -/
theorem conformalGreenReal_pos {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsSimplyConnected Ω)
    (hΩ : Ω ≠ univ) {z w : ℂ} (hz : z ∈ Ω) (hw : w ∈ Ω) (hzw : z ≠ w) :
    0 < conformalGreenReal Ω z w := by
  obtain ⟨φ, hφbij, hφd, -⟩ := TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hΩo hΩc hΩ
  rw [conformalGreenReal_eq_of_bijOn hΩo hΩc hΩ hφbij hφd hz hw hzw]
  have hlt : TauCeti.pseudoHyperbolicExpr (φ z) (φ w) < 1 :=
    TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hφbij.mapsTo hz) (hφbij.mapsTo hw)
  have hpos : 0 < TauCeti.pseudoHyperbolicExpr (φ z) (φ w) := by
    refine lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg _ _) ?_
    intro heq
    exact hzw (hφbij.injOn hz hw ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball
      (hφbij.mapsTo hz) (hφbij.mapsTo hw)).mp heq.symm))
  exact neg_pos.mpr (Real.log_neg hpos hlt)

private lemma isSimplyConnected_ball_zero_one : IsSimplyConnected (ball (0 : ℂ) 1) := by
  have : ContractibleSpace (ball (0 : ℂ) 1) := contractibleSpace_ball one_pos
  exact SimplyConnectedSpace.ofContractible _

private lemma ball_zero_one_ne_univ : ball (0 : ℂ) 1 ≠ univ := by
  intro h
  have : (1 : ℂ) ∈ ball (0 : ℂ) 1 := h.symm ▸ mem_univ (1 : ℂ)
  simp at this

/-- On the open unit disc, the real Green's function between distinct points is
`-Real.log (pseudoHyperbolicExpr z w)`. -/
theorem conformalGreenReal_ball_eq {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) (hzw : z ≠ w) :
    conformalGreenReal (ball (0 : ℂ) 1) z w = -Real.log (TauCeti.pseudoHyperbolicExpr z w) :=
  conformalGreenReal_eq_of_bijOn isOpen_ball isSimplyConnected_ball_zero_one ball_zero_one_ne_univ
    (bijOn_id _) differentiableOn_id hz hw hzw

/-- **Unit disc Green's function at the origin**: `g_𝔻(0, z) = log (1 / ‖z‖)` for
`z ∈ ball 0 1 \ {0}`. -/
theorem conformalGreen_ball_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    conformalGreen (ball (0 : ℂ) 1) 0 z = (Real.log (1 / ‖z‖) : EReal) := by
  have hz0 : z ≠ 0 := by simpa using hz.2
  rw [conformalGreen_eq_of_bijOn isOpen_ball isSimplyConnected_ball_zero_one ball_zero_one_ne_univ
    (bijOn_id _) differentiableOn_id (mem_ball_self one_pos) hz.1 hz0.symm]
  simp only [id_eq, TauCeti.pseudoHyperbolicExpr_zero_left, one_div, Real.log_inv]

/-- **Real unit disc Green's function at the origin**: `g_𝔻(0, z) = log (1 / ‖z‖)` for
`z ∈ ball 0 1 \ {0}`. -/
theorem conformalGreenReal_ball_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    conformalGreenReal (ball (0 : ℂ) 1) 0 z = Real.log (1 / ‖z‖) := by
  rw [conformalGreenReal_def, conformalGreen_ball_zero hz, EReal.toReal_coe]

private lemma image_properties_of_bijOn {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁o : IsOpen Ω₁) (hΩ₁c : IsSimplyConnected Ω₁) (hΩ₁ : Ω₁ ≠ univ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω₁) (hbij : BijOn f Ω₁ Ω₂) :
    IsOpen Ω₂ ∧ IsSimplyConnected Ω₂ ∧ Ω₂ ≠ univ := by
  have hΩ₂o : IsOpen Ω₂ := by
    rw [← hbij.image_eq]
    exact TauCeti.isOpen_image_of_differentiableOn_of_injOn hΩ₁o hf hbij.injOn
  have hΩ₂c : IsSimplyConnected Ω₂ := by
    have : SimplyConnectedSpace Ω₁ := hΩ₁c
    exact (hf.toHomeomorphOfBijOn hΩ₁o hbij).symm.toHomotopyEquiv.simplyConnectedSpace
  have hΩ₂ : Ω₂ ≠ univ := by
    intro huniv
    have hinv_diff : Differentiable ℂ (Function.invFunOn f Ω₁) := by
      rw [← differentiableOn_univ, ← huniv, ← hbij.image_eq]
      exact DifferentiableOn.invFunOn hf hΩ₁o hbij.injOn
    have hinv_bij : BijOn (Function.invFunOn f Ω₁) univ Ω₁ := by
      rw [← huniv]
      exact hbij.symm hbij.invOn_invFunOn.symm
    exact TauCeti.not_bijOn_univ_of_isSimplyConnected hinv_diff hΩ₁o hΩ₁c hΩ₁ hinv_bij
  exact ⟨hΩ₂o, hΩ₂c, hΩ₂⟩

/-- **Conformal invariance of the Green's function**: if `f` is holomorphic on `Ω₁` and maps `Ω₁`
bijectively onto `Ω₂`, then `g_{Ω₁}(z, w) = g_{Ω₂}(f z, f w)` for all `z, w ∈ Ω₁`. -/
theorem conformalGreen_conformal_invariant {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁o : IsOpen Ω₁) (hΩ₁c : IsSimplyConnected Ω₁) (hΩ₁ : Ω₁ ≠ univ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω₁) (hbij : BijOn f Ω₁ Ω₂)
    {z w : ℂ} (hz : z ∈ Ω₁) (hw : w ∈ Ω₁) :
    conformalGreen Ω₁ z w = conformalGreen Ω₂ (f z) (f w) := by
  obtain ⟨hΩ₂o, hΩ₂c, hΩ₂⟩ := image_properties_of_bijOn hΩ₁o hΩ₁c hΩ₁ hf hbij
  rcases eq_or_ne z w with rfl | hzw
  · rw [conformalGreen_self hΩ₁o hΩ₁c hΩ₁ hz,
      conformalGreen_self hΩ₂o hΩ₂c hΩ₂ (hbij.mapsTo hz)]
  · obtain ⟨g, hgbij, hgd, -⟩ := TauCeti.riemannMapping hΩ₂o hΩ₂c hΩ₂
    have hne : f z ≠ f w := fun h => hzw (hbij.injOn hz hw h)
    rw [conformalGreen_eq_of_bijOn hΩ₁o hΩ₁c hΩ₁ (hgbij.comp hbij) (hgd.comp hf hbij.mapsTo)
        hz hw hzw,
      conformalGreen_eq_of_bijOn hΩ₂o hΩ₂c hΩ₂ hgbij hgd (hbij.mapsTo hz) (hbij.mapsTo hw) hne]
    rfl

/-- Real-valued conformal invariance of the Green's function. -/
theorem conformalGreenReal_conformal_invariant {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁o : IsOpen Ω₁) (hΩ₁c : IsSimplyConnected Ω₁) (hΩ₁ : Ω₁ ≠ univ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω₁) (hbij : BijOn f Ω₁ Ω₂)
    {z w : ℂ} (hz : z ∈ Ω₁) (hw : w ∈ Ω₁) :
    conformalGreenReal Ω₁ z w = conformalGreenReal Ω₂ (f z) (f w) := by
  rw [conformalGreenReal_def, conformalGreenReal_def,
    conformalGreen_conformal_invariant hΩ₁o hΩ₁c hΩ₁ hf hbij hz hw]

/-- **Domain monotonicity of the conformal Green's function**: if `Ω₁ ⊆ Ω₂`, then
`g_{Ω₁}(z, w) ≤ g_{Ω₂}(z, w)` for all `z, w ∈ Ω₁`. -/
theorem conformalGreen_mono {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁o : IsOpen Ω₁) (hΩ₁c : IsSimplyConnected Ω₁) (hΩ₁ : Ω₁ ≠ univ)
    (hΩ₂o : IsOpen Ω₂) (hΩ₂c : IsSimplyConnected Ω₂) (hΩ₂ : Ω₂ ≠ univ)
    (hsub : Ω₁ ⊆ Ω₂) {z w : ℂ} (hz : z ∈ Ω₁) (hw : w ∈ Ω₁) :
    conformalGreen Ω₁ z w ≤ conformalGreen Ω₂ z w := by
  rcases eq_or_ne z w with rfl | hzw
  · rw [conformalGreen_self hΩ₁o hΩ₁c hΩ₁ hz, conformalGreen_self hΩ₂o hΩ₂c hΩ₂ (hsub hz)]
  · obtain ⟨f₁, hbij₁, hf₁, -⟩ := TauCeti.riemannMapping hΩ₁o hΩ₁c hΩ₁
    obtain ⟨f₂, hbij₂, hf₂, -⟩ := TauCeti.riemannMapping hΩ₂o hΩ₂c hΩ₂
    rw [conformalGreen_eq_of_bijOn hΩ₁o hΩ₁c hΩ₁ hbij₁ hf₁ hz hw hzw,
      conformalGreen_eq_of_bijOn hΩ₂o hΩ₂c hΩ₂ hbij₂ hf₂ (hsub hz) (hsub hw) hzw]
    have hle := pseudoHyperbolicExpr_bijOn_le hΩ₁o hsub hf₁ hbij₁ hf₂ hbij₂.mapsTo hz hw
    have hpos₂ : 0 < TauCeti.pseudoHyperbolicExpr (f₂ z) (f₂ w) := by
      refine lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg _ _) ?_
      intro heq
      exact hzw (hbij₂.injOn (hsub hz) (hsub hw)
        ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball
          (hbij₂.mapsTo (hsub hz)) (hbij₂.mapsTo (hsub hw))).mp heq.symm))
    exact EReal.coe_le_coe_iff.mpr (neg_le_neg (Real.log_le_log hpos₂ hle))

/-- Real-valued domain monotonicity of the conformal Green's function. -/
theorem conformalGreenReal_mono {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁o : IsOpen Ω₁) (hΩ₁c : IsSimplyConnected Ω₁) (hΩ₁ : Ω₁ ≠ univ)
    (hΩ₂o : IsOpen Ω₂) (hΩ₂c : IsSimplyConnected Ω₂) (hΩ₂ : Ω₂ ≠ univ)
    (hsub : Ω₁ ⊆ Ω₂) {z w : ℂ} (hz : z ∈ Ω₁) (hw : w ∈ Ω₁) :
    conformalGreenReal Ω₁ z w ≤ conformalGreenReal Ω₂ z w := by
  rcases eq_or_ne z w with rfl | hzw
  · simp
  · obtain ⟨f₁, hbij₁, hf₁, -⟩ := TauCeti.riemannMapping hΩ₁o hΩ₁c hΩ₁
    obtain ⟨f₂, hbij₂, hf₂, -⟩ := TauCeti.riemannMapping hΩ₂o hΩ₂c hΩ₂
    rw [conformalGreenReal_eq_of_bijOn hΩ₁o hΩ₁c hΩ₁ hbij₁ hf₁ hz hw hzw,
      conformalGreenReal_eq_of_bijOn hΩ₂o hΩ₂c hΩ₂ hbij₂ hf₂ (hsub hz) (hsub hw) hzw]
    have hle := conformalGreen_mono hΩ₁o hΩ₁c hΩ₁ hΩ₂o hΩ₂c hΩ₂ hsub hz hw
    rw [conformalGreen_eq_of_bijOn hΩ₁o hΩ₁c hΩ₁ hbij₁ hf₁ hz hw hzw,
      conformalGreen_eq_of_bijOn hΩ₂o hΩ₂c hΩ₂ hbij₂ hf₂ (hsub hz) (hsub hw) hzw,
      EReal.coe_le_coe_iff] at hle
    exact hle

private lemma conformalGreenReal_ball_pole_comparison {a ζ : ℂ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (ha : ‖a‖ < r) (hζ : ζ ∈ ball (0 : ℂ) 1) (hrζ : r ≤ ‖ζ‖) :
    conformalGreenReal (ball (0 : ℂ) 1) a ζ ≤
      (4 * (1 + ‖a‖) / ((r - ‖a‖) * (1 - ‖a‖))) *
        conformalGreenReal (ball (0 : ℂ) 1) 0 ζ := by
  have ha1 : ‖a‖ < 1 := ha.trans hr1
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have hζ_pos : 0 < ‖ζ‖ := hr0.trans_le hrζ
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp hζ_pos
  have ha_mem : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha1
  have haζ : a ≠ ζ := fun h => by subst h; linarith
  rw [conformalGreenReal_ball_eq ha_mem hζ haζ,
    conformalGreenReal_ball_zero ⟨hζ, mem_compl_singleton_iff.mpr hζ0⟩]
  set p := TauCeti.pseudoHyperbolicExpr a ζ
  have hp_lt : p < 1 := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one ha1 hζ1
  have hnum_ge : r - ‖a‖ ≤ ‖a - ζ‖ := by
    have := norm_sub_norm_le ζ a
    rw [norm_sub_rev] at this
    linarith
  have hden_le : ‖1 - starRingEnd ℂ ζ * a‖ ≤ 2 := by
    calc ‖1 - starRingEnd ℂ ζ * a‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ ζ * a‖ := norm_sub_le _ _
      _ = 1 + ‖ζ‖ * ‖a‖ := by simp
      _ ≤ 1 + 1 * 1 := by gcongr
      _ = 2 := by norm_num
  have hden_pos : 0 < ‖1 - starRingEnd ℂ ζ * a‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one ha1.le hζ1
  have hp_ge : (r - ‖a‖) / 2 ≤ p := by
    dsimp [p]
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
    exact div_le_div₀ (by linarith) hnum_ge hden_pos hden_le
  have hp0_pos : 0 < (r - ‖a‖) / 2 := by linarith
  have hp_pos : 0 < p := hp0_pos.trans_le hp_ge
  have hlog_p : -Real.log p ≤ (1 - p) / ((r - ‖a‖) / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hp_pos)
    rw [one_div, Real.log_inv] at h1
    have h2 : p⁻¹ - 1 = (1 - p) / p := by field_simp
    have h3 : (1 - p) / p ≤ (1 - p) / ((r - ‖a‖) / 2) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hp_lt.le) hp0_pos hp_ge
    linarith
  have h1p_le : 1 - p ≤ 1 - p ^ 2 := by nlinarith
  have hdef : 1 - p ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖ζ‖ ^ 2) / ‖1 - starRingEnd ℂ ζ * a‖ ^ 2 :=
    TauCeti.one_sub_pseudoHyperbolicExpr_sq ha1 hζ1
  have hden_ge : 1 - ‖a‖ ≤ ‖1 - starRingEnd ℂ ζ * a‖ := by
    have htri : 1 - ‖starRingEnd ℂ ζ * a‖ ≤ ‖1 - starRingEnd ℂ ζ * a‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ ζ * a)
    have hmul : ‖starRingEnd ℂ ζ * a‖ ≤ ‖a‖ := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_of_le_one_left (norm_nonneg a) hζ1.le
    linarith
  have h1a_pos : 0 < 1 - ‖a‖ := sub_pos.mpr ha1
  have h1p2_le : 1 - p ^ 2 ≤ 2 * ((1 + ‖a‖) / (1 - ‖a‖)) * (1 - ‖ζ‖) := by
    rw [hdef]
    have hden2 : (1 - ‖a‖) ^ 2 ≤ ‖1 - starRingEnd ℂ ζ * a‖ ^ 2 :=
      pow_le_pow_left₀ h1a_pos.le hden_ge 2
    have hnum_le : (1 - ‖a‖ ^ 2) * (1 - ‖ζ‖ ^ 2) ≤ (1 - ‖a‖ ^ 2) * (2 * (1 - ‖ζ‖)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg a) ha1.le))
      have : 1 - ‖ζ‖ ^ 2 = (1 + ‖ζ‖) * (1 - ‖ζ‖) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hζ1.le)
    have h1a_sq_nonneg : 0 ≤ (1 - ‖a‖ ^ 2) * (2 * (1 - ‖ζ‖)) :=
      mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg a) ha1.le)) (by linarith)
    calc (1 - ‖a‖ ^ 2) * (1 - ‖ζ‖ ^ 2) / ‖1 - starRingEnd ℂ ζ * a‖ ^ 2
        ≤ (1 - ‖a‖ ^ 2) * (2 * (1 - ‖ζ‖)) / (1 - ‖a‖) ^ 2 :=
          div_le_div₀ h1a_sq_nonneg hnum_le (pow_pos h1a_pos 2) hden2
      _ = 2 * ((1 + ‖a‖) / (1 - ‖a‖)) * (1 - ‖ζ‖) := by
          have ha_ne : 1 - ‖a‖ ≠ 0 := h1a_pos.ne'
          field_simp [ha_ne]
          ring
  have hlog_zeta : 1 - ‖ζ‖ ≤ Real.log (1 / ‖ζ‖) := by
    have h1 := Real.log_le_sub_one_of_pos hζ_pos
    rw [one_div, Real.log_inv]
    linarith
  have hconst_nonneg : 0 ≤ 4 * (1 + ‖a‖) / ((r - ‖a‖) * (1 - ‖a‖)) := by
    have : 0 < (r - ‖a‖) * (1 - ‖a‖) := mul_pos (by linarith) h1a_pos
    positivity
  calc -Real.log p ≤ (1 - p) / ((r - ‖a‖) / 2) := hlog_p
    _ ≤ (1 - p ^ 2) / ((r - ‖a‖) / 2) :=
        div_le_div_of_nonneg_right h1p_le hp0_pos.le
    _ ≤ (2 * ((1 + ‖a‖) / (1 - ‖a‖)) * (1 - ‖ζ‖)) / ((r - ‖a‖) / 2) :=
        div_le_div_of_nonneg_right h1p2_le hp0_pos.le
    _ = (4 * (1 + ‖a‖) / ((r - ‖a‖) * (1 - ‖a‖))) * (1 - ‖ζ‖) := by
        have hra_ne : r - ‖a‖ ≠ 0 := by linarith
        have ha_ne : 1 - ‖a‖ ≠ 0 := h1a_pos.ne'
        field_simp [hra_ne, ha_ne]
        norm_num
    _ ≤ (4 * (1 + ‖a‖) / ((r - ‖a‖) * (1 - ‖a‖))) * Real.log (1 / ‖ζ‖) :=
        mul_le_mul_of_nonneg_left hlog_zeta hconst_nonneg

/-- Existence of a biholomorphism `h : ball 0 1 → Ω` sending `0` to a prescribed point `p₁ ∈ Ω`,
obtained by composing a Riemann map with a unit-disc Möbius transformation. -/
theorem exists_bijOn_ball_apply_zero {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsSimplyConnected Ω)
    (hΩ : Ω ≠ univ) {p₁ : ℂ} (hp₁ : p₁ ∈ Ω) :
    ∃ h : ℂ → ℂ, BijOn h (ball 0 1) Ω ∧ DifferentiableOn ℂ h (ball 0 1) ∧
      DifferentiableOn ℂ (Function.invFunOn h (ball 0 1)) Ω ∧ h 0 = p₁ := by
  obtain ⟨φ, hφbij, hφd, hφinvd, hφleft, hφright⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hΩo hΩc hΩ
  set a := φ p₁
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (hφbij.mapsTo hp₁)
  set μ : ℂ → ℂ := fun ζ => (ζ - (-a)) / (1 - starRingEnd ℂ (-a) * ζ)
  have hμd : DifferentiableOn ℂ μ (ball 0 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -a) (by simpa using ha)
  have hμ_maps : MapsTo μ (ball 0 1) (ball 0 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (a := -a) (by simpa using ha)
  set μinv : ℂ → ℂ := fun z => (z - a) / (1 - starRingEnd ℂ a * z)
  have hμinv_maps : MapsTo μinv (ball 0 1) (ball 0 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha
  have hleft : LeftInvOn μinv μ (ball 0 1) := by
    simpa [μ, μinv] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one
      (a := -a) (by simpa using ha)
  have hright : RightInvOn μinv μ (ball 0 1) :=
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha
  have hμbij : BijOn μ (ball 0 1) (ball 0 1) :=
    ⟨hμ_maps, hleft.injOn, hright.surjOn hμinv_maps⟩
  have hφinv_bij : BijOn (Function.invFunOn φ Ω) (ball 0 1) Ω :=
    hφbij.symm ⟨hφright, hφleft⟩
  set h := Function.invFunOn φ Ω ∘ μ
  have hbij : BijOn h (ball 0 1) Ω := hφinv_bij.comp hμbij
  have hd : DifferentiableOn ℂ h (ball 0 1) := hφinvd.comp hμd hμ_maps
  have hinvd : DifferentiableOn ℂ (Function.invFunOn h (ball 0 1)) Ω := by
    have := DifferentiableOn.invFunOn hd isOpen_ball hbij.injOn
    rwa [hbij.image_eq] at this
  refine ⟨h, hbij, hd, hinvd, ?_⟩
  simp only [h, μ, Function.comp_apply, zero_sub, mul_zero, sub_zero, div_one, neg_neg, a]
  exact hφleft hp₁

/-- **Pole-comparison inequality**: for any biholomorphism `h : ball 0 1 → Ω` with `h 0 = p₁`,
any `p₂ ∈ Ω`, and any radius `r ∈ (0, 1)` with `‖h⁻¹ p₂‖ < r`, there exists `c > 0` such that
`g_Ω(p₂, h ζ) ≤ c * g_Ω(p₁, h ζ)` for all `ζ ∈ ball 0 1` with `r ≤ ‖ζ‖`. -/
theorem exists_pos_mul_conformalGreenReal_le_of_bijOn_ball {Ω : Set ℂ}
    (_hΩo : IsOpen Ω) (_hΩc : IsSimplyConnected Ω) (_hΩ : Ω ≠ univ)
    {p₁ p₂ : ℂ} (_hp₁ : p₁ ∈ Ω) (hp₂ : p₂ ∈ Ω)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) (hbij : BijOn h (ball 0 1) Ω)
    (hh0 : h 0 = p₁) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ha : ‖Function.invFunOn h (ball 0 1) p₂‖ < r) :
    ∃ c > 0, ∀ ζ ∈ ball (0 : ℂ) 1, r ≤ ‖ζ‖ →
      conformalGreenReal Ω p₂ (h ζ) ≤ c * conformalGreenReal Ω p₁ (h ζ) := by
  set a := Function.invFunOn h (ball 0 1) p₂
  have ha_mem : a ∈ ball (0 : ℂ) 1 := hbij.surjOn.mapsTo_invFunOn hp₂
  have ha_eq : h a = p₂ := hbij.surjOn.rightInvOn_invFunOn hp₂
  have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr (ha.trans hr1)
  have hra : 0 < r - ‖a‖ := sub_pos.mpr ha
  refine ⟨4 * (1 + ‖a‖) / ((r - ‖a‖) * (1 - ‖a‖)), ?_, fun ζ hζ hrζ => ?_⟩
  · positivity
  · have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    rw [← ha_eq, ← hh0,
      ← conformalGreenReal_conformal_invariant isOpen_ball isSimplyConnected_ball_zero_one
        ball_zero_one_ne_univ hh hbij ha_mem hζ,
      ← conformalGreenReal_conformal_invariant isOpen_ball isSimplyConnected_ball_zero_one
        ball_zero_one_ne_univ hh hbij h0_mem hζ]
    exact conformalGreenReal_ball_pole_comparison hr0 hr1 ha hζ hrζ

end ConformalGreen

/-! ### Part 2: Planar Angle Sectors and Explicit Sector Green's Function -/

section AngleSector

/-- The open angular sector `S(a, b) = {w ∈ ℂ : w ≠ 0 ∧ a < arg w < b}`. -/
noncomputable def openAngleSector (a b : ℝ) : Set ℂ :=
  {w : ℂ | w ≠ 0 ∧ a < w.arg ∧ w.arg < b}

/-- Definitional expansion of `Complex.openAngleSector`. -/
theorem openAngleSector_def (a b : ℝ) :
    openAngleSector a b = {w : ℂ | w ≠ 0 ∧ a < w.arg ∧ w.arg < b} := by
  rfl

/-- Membership characterization for `Complex.openAngleSector`. -/
@[simp, grind =]
theorem mem_openAngleSector_iff {a b : ℝ} {w : ℂ} :
    w ∈ openAngleSector a b ↔ w ≠ 0 ∧ a < w.arg ∧ w.arg < b := by
  rw [openAngleSector_def]
  rfl

/-- The closed angular sector `\overline{S(a, b)}`, defined as the topological closure of
`Complex.openAngleSector a b`. -/
noncomputable def closedAngleSector (a b : ℝ) : Set ℂ :=
  closure (openAngleSector a b)

/-- Definitional expansion of `Complex.closedAngleSector`. -/
theorem closedAngleSector_def (a b : ℝ) :
    closedAngleSector a b = closure (openAngleSector a b) := by
  rfl

/-- The half-open angular sector `S[a, b) = {w ∈ ℂ : w ≠ 0 ∧ a ≤ arg w < b}`. -/
noncomputable def halfOpenAngleSectorLeft (a b : ℝ) : Set ℂ :=
  {w : ℂ | w ≠ 0 ∧ a ≤ w.arg ∧ w.arg < b}

/-- Definitional expansion of `Complex.halfOpenAngleSectorLeft`. -/
theorem halfOpenAngleSectorLeft_def (a b : ℝ) :
    halfOpenAngleSectorLeft a b = {w : ℂ | w ≠ 0 ∧ a ≤ w.arg ∧ w.arg < b} := by
  rfl

/-- Membership characterization for `Complex.halfOpenAngleSectorLeft`. -/
@[simp, grind =]
theorem mem_halfOpenAngleSectorLeft_iff {a b : ℝ} {w : ℂ} :
    w ∈ halfOpenAngleSectorLeft a b ↔ w ≠ 0 ∧ a ≤ w.arg ∧ w.arg < b := by
  rw [halfOpenAngleSectorLeft_def]
  rfl

/-- The half-open angular sector `S(a, b] = {w ∈ ℂ : w ≠ 0 ∧ a < arg w ≤ b}`. -/
noncomputable def halfOpenAngleSectorRight (a b : ℝ) : Set ℂ :=
  {w : ℂ | w ≠ 0 ∧ a < w.arg ∧ w.arg ≤ b}

/-- Definitional expansion of `Complex.halfOpenAngleSectorRight`. -/
theorem halfOpenAngleSectorRight_def (a b : ℝ) :
    halfOpenAngleSectorRight a b = {w : ℂ | w ≠ 0 ∧ a < w.arg ∧ w.arg ≤ b} := by
  rfl

/-- Membership characterization for `Complex.halfOpenAngleSectorRight`. -/
@[simp, grind =]
theorem mem_halfOpenAngleSectorRight_iff {a b : ℝ} {w : ℂ} :
    w ∈ halfOpenAngleSectorRight a b ↔ w ≠ 0 ∧ a < w.arg ∧ w.arg ≤ b := by
  rw [halfOpenAngleSectorRight_def]
  rfl

theorem openAngleSector_subset_closedAngleSector (a b : ℝ) :
    openAngleSector a b ⊆ closedAngleSector a b :=
  subset_closure

theorem openAngleSector_subset_halfOpenAngleSectorLeft (a b : ℝ) :
    openAngleSector a b ⊆ halfOpenAngleSectorLeft a b := by
  intro _ hw
  rw [mem_openAngleSector_iff] at hw
  rw [mem_halfOpenAngleSectorLeft_iff]
  exact ⟨hw.1, hw.2.1.le, hw.2.2⟩

theorem openAngleSector_subset_halfOpenAngleSectorRight (a b : ℝ) :
    openAngleSector a b ⊆ halfOpenAngleSectorRight a b := by
  intro _ hw
  rw [mem_openAngleSector_iff] at hw
  rw [mem_halfOpenAngleSectorRight_iff]
  exact ⟨hw.1, hw.2.1, hw.2.2.le⟩

theorem openAngleSector_subset_slitPlane {a b : ℝ} (hb : b ≤ Real.pi) :
    openAngleSector a b ⊆ slitPlane := by
  intro w hw
  rw [mem_openAngleSector_iff] at hw
  have hlt : w.arg < Real.pi := hw.2.2.trans_le hb
  rw [mem_slitPlane_iff_arg]
  exact ⟨hlt.ne, hw.1⟩

theorem openAngleSector_ne_univ (a b : ℝ) : openAngleSector a b ≠ univ := by
  intro h
  have h0 : (0 : ℂ) ∈ openAngleSector a b := h.symm ▸ mem_univ (0 : ℂ)
  rw [mem_openAngleSector_iff] at h0
  exact h0.1 rfl

/-- For `b ≤ π`, `openAngleSector a b` is open in `ℂ`. -/
theorem isOpen_openAngleSector {a b : ℝ} (hb : b ≤ Real.pi) : IsOpen (openAngleSector a b) := by
  have heq : openAngleSector a b = slitPlane ∩ arg ⁻¹' Ioo a b := by
    ext w
    simp only [mem_openAngleSector_iff, mem_inter_iff, mem_slitPlane_iff_arg, mem_preimage,
      mem_Ioo]
    constructor
    · intro hw
      exact ⟨⟨(hw.2.2.trans_le hb).ne, hw.1⟩, hw.2⟩
    · rintro ⟨⟨_, hw0⟩, hw⟩
      exact ⟨hw0, hw⟩
  rw [heq]
  exact continuousOn_arg.isOpen_inter_preimage isOpen_slitPlane isOpen_Ioo

/-- For `-π ≤ a < b ≤ π`, the midpoint ray `exp (((a + b) / 2) * I)` lies in
`openAngleSector a b`. -/
theorem exp_midpoint_mem_openAngleSector {a b : ℝ} (ha : -Real.pi ≤ a) (hb : b ≤ Real.pi)
    (hab : a < b) :
    Complex.exp (((a + b) / 2 : ℂ) * I) ∈ openAngleSector a b := by
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hIoc : (a + b) / 2 ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
  have harg : Complex.arg (Complex.exp ((((a + b) / 2 : ℝ) : ℂ) * I)) = (a + b) / 2 := by
    have h := Complex.arg_cos_add_sin_mul_I hIoc
    rwa [← Complex.exp_mul_I] at h
  have heq : (((a + b) / 2 : ℂ) * I) = ((((a + b) / 2 : ℝ) : ℂ) * I) := by push_cast; rfl
  rw [mem_openAngleSector_iff, heq, harg]
  exact ⟨Complex.exp_ne_zero _, hmid⟩

private lemma arg_ofReal_mul_exp_ofReal_mul_I {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    Complex.arg ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) = θ := by
  rw [Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I hr hθ

/-- Homeomorphism between `(0, ∞) × (a, b)` and `openAngleSector a b` for `-π ≤ a` and `b ≤ π`. -/
noncomputable def openAngleSectorHomeomorph {a b : ℝ} (ha : -Real.pi ≤ a) (hb : b ≤ Real.pi) :
    (Ioi (0 : ℝ) × Ioo a b) ≃ₜ openAngleSector a b where
  toFun p :=
    ⟨(p.1.val : ℂ) * Complex.exp ((p.2.val : ℂ) * I), by
      have hr : 0 < p.1.val := p.1.property
      have hθ : p.2.val ∈ Ioo a b := p.2.property
      have hIoc : p.2.val ∈ Ioc (-Real.pi) Real.pi :=
        ⟨ha.trans_lt hθ.1, hθ.2.le.trans hb⟩
      rw [mem_openAngleSector_iff]
      refine ⟨mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _), ?_⟩
      rw [arg_ofReal_mul_exp_ofReal_mul_I hr hIoc]
      exact hθ⟩
  invFun w :=
    (⟨‖w.val‖, norm_pos_iff.mpr (mem_openAngleSector_iff.mp w.property).1⟩,
      ⟨w.val.arg, (mem_openAngleSector_iff.mp w.property).2⟩)
  left_inv p := by
    have hr : 0 < p.1.val := p.1.property
    have hθ : p.2.val ∈ Ioo a b := p.2.property
    have hIoc : p.2.val ∈ Ioc (-Real.pi) Real.pi :=
      ⟨ha.trans_lt hθ.1, hθ.2.le.trans hb⟩
    ext
    · simp [Complex.norm_real, abs_of_pos hr]
    · simp [arg_ofReal_mul_exp_ofReal_mul_I hr hIoc]
  right_inv w := by
    ext1
    exact Complex.norm_mul_exp_arg_mul_I w.val
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).mul ?_
    exact Complex.continuous_exp.comp
      ((continuous_ofReal.comp (continuous_subtypeVal.comp continuous_snd)).mul continuous_const)
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact Continuous.subtype_mk (continuous_norm.comp continuous_subtypeVal) _
    · refine Continuous.subtype_mk ?_ _
      exact continuousOn_arg.comp_continuous continuous_subtypeVal
        fun w => openAngleSector_subset_slitPlane hb w.property

theorem isConnected_openAngleSector {a b : ℝ} (ha : -Real.pi ≤ a) (hb : b ≤ Real.pi)
    (hab : a < b) : IsConnected (openAngleSector a b) := by
  have hconn : IsConnected (Ioi (0 : ℝ) ×ˢ Ioo a b) :=
    ((convex_Ioi (0 : ℝ)).isConnected ⟨1, mem_Ioi.mpr one_pos⟩).prod
      ((convex_Ioo a b).isConnected ⟨(a + b) / 2, by constructor <;> linarith⟩)
  let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)
  have hcont : Continuous φ :=
    (continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp ((continuous_ofReal.comp continuous_snd).mul continuous_const))
  have him : φ '' (Ioi (0 : ℝ) ×ˢ Ioo a b) = openAngleSector a b := by
    ext w
    simp only [mem_image, mem_prod, mem_Ioi, mem_Ioo, mem_openAngleSector_iff, Prod.exists]
    constructor
    · rintro ⟨r, θ, ⟨hr, hθ⟩, rfl⟩
      have hIoc : θ ∈ Ioc (-Real.pi) Real.pi := ⟨ha.trans_lt hθ.1, hθ.2.le.trans hb⟩
      refine ⟨mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _), ?_⟩
      simpa [φ, arg_ofReal_mul_exp_ofReal_mul_I hr hIoc] using hθ
    · rintro ⟨hw0, hw⟩
      refine ⟨‖w‖, w.arg, ⟨norm_pos_iff.mpr hw0, hw⟩, Complex.norm_mul_exp_arg_mul_I w⟩
  rw [← him]
  exact hconn.image φ hcont.continuousOn

theorem isSimplyConnected_openAngleSector {a b : ℝ} (ha : -Real.pi ≤ a) (hb : b ≤ Real.pi)
    (hab : a < b) : IsSimplyConnected (openAngleSector a b) := by
  have hprod : ContractibleSpace (Ioi (0 : ℝ) ×ˢ Ioo a b) :=
    ((convex_Ioi (0 : ℝ)).prod (convex_Ioo a b)).contractibleSpace
      ⟨(1, (a + b) / 2), mem_prod.mpr ⟨mem_Ioi.mpr one_pos, by constructor <;> linarith⟩⟩
  have hsc : SimplyConnectedSpace (Ioi (0 : ℝ) ×ˢ Ioo a b) :=
    @SimplyConnectedSpace.ofContractible _ _ hprod
  let e : (Ioi (0 : ℝ) ×ˢ Ioo a b) ≃ₜ openAngleSector a b :=
    (Homeomorph.Set.prod (Ioi (0 : ℝ)) (Ioo a b)).trans (openAngleSectorHomeomorph ha hb)
  exact @ContinuousMap.HomotopyEquiv.simplyConnectedSpace _ _ _ _ hsc e.symm.toHomotopyEquiv

private lemma re_div_norm_lt_of_re_lt {x₁ x₂ y : ℝ} (hx : x₁ < x₂) (hy : y ≠ 0) :
    x₁ / Real.sqrt (x₁ ^ 2 + y ^ 2) < x₂ / Real.sqrt (x₂ ^ 2 + y ^ 2) := by
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hs₁ : 0 < Real.sqrt (x₁ ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs₂ : 0 < Real.sqrt (x₂ ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_div_iff₀ hs₁ hs₂]
  rcases le_or_gt x₁ 0 with hx₁ | hx₁ <;> rcases le_or_gt x₂ 0 with hx₂ | hx₂
  · rw [← neg_lt_neg_iff, ← neg_mul, ← neg_mul]
    rw [← sq_lt_sq₀ (mul_nonneg (neg_nonneg.mpr hx₂) hs₁.le)
      (mul_nonneg (neg_nonneg.mpr hx₁) hs₂.le)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hsq : x₂ ^ 2 < x₁ ^ 2 := by nlinarith
    nlinarith
  · calc x₁ * Real.sqrt (x₂ ^ 2 + y ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx₁ hs₂.le
      _ < x₂ * Real.sqrt (x₁ ^ 2 + y ^ 2) := mul_pos hx₂ hs₁
  · linarith
  · rw [← sq_lt_sq₀ (mul_nonneg hx₁.le hs₂.le) (mul_nonneg hx₂.le hs₁.le)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hsq : x₁ ^ 2 < x₂ ^ 2 := by nlinarith
    nlinarith

/-- **Positive-direction translation invariance**: if `a ≤ 0 ≤ b` (`b ≤ π`), then
`w ∈ openAngleSector a b` implies `w + t ∈ openAngleSector a b` for all `t ≥ 0`. -/
theorem openAngleSector_add_ofReal_nonneg {a b t : ℝ} (hb_pi : b ≤ Real.pi)
    (ha : a ≤ 0) (hb : 0 ≤ b) (ht : 0 ≤ t) {w : ℂ} (hw : w ∈ openAngleSector a b) :
    w + t ∈ openAngleSector a b := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa using hw
  rw [mem_openAngleSector_iff] at hw ⊢
  have hw0 : w ≠ 0 := hw.1
  have hwa : a < w.arg := hw.2.1
  have hwb : w.arg < b := hw.2.2
  have hnorm_w : ‖w‖ = Real.sqrt (w.re ^ 2 + w.im ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
  have hnorm_wt : ‖w + t‖ = Real.sqrt ((w.re + t) ^ 2 + w.im ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
    simp
  rcases lt_trichotomy w.im 0 with him | him | him
  · have hwt_im : (w + t).im < 0 := by simpa using him
    have hwt0 : w + t ≠ 0 := fun h => by rw [h, zero_im] at hwt_im; exact hwt_im.false
    have hlt_quot : w.re / ‖w‖ < (w + t).re / ‖w + t‖ := by
      rw [hnorm_w, hnorm_wt, add_re, ofReal_re]
      exact re_div_norm_lt_of_re_lt (by linarith) him.ne
    have hw_arg : w.arg = -Real.arccos (w.re / ‖w‖) := Complex.arg_of_im_neg him
    have hwt_arg : (w + t).arg = -Real.arccos ((w + t).re / ‖w + t‖) :=
      Complex.arg_of_im_neg hwt_im
    have hmono : Real.arccos ((w + t).re / ‖w + t‖) < Real.arccos (w.re / ‖w‖) :=
      Real.arccos_lt_arccos (abs_le.mp (Complex.abs_re_div_norm_le_one w)).1 hlt_quot
        (abs_le.mp (Complex.abs_re_div_norm_le_one (w + t))).2
    have hwt_neg : (w + t).arg < 0 := Complex.arg_neg_iff.mpr hwt_im
    refine ⟨hwt0, ?_, hwt_neg.trans_le hb⟩
    linarith
  · have harg0 : w.arg = 0 := by
      have hle : w.arg < Real.pi := hwb.trans_le hb_pi
      have hnonneg : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr him.ge
      rcases hnonneg.eq_or_lt with h0 | hpos
      · exact h0.symm
      · exfalso
        have hsin : Real.sin w.arg = 0 := by simp [Complex.sin_arg, him]
        have := Real.sin_pos_of_pos_of_lt_pi hpos hle
        linarith
    have hw_re : 0 < w.re := by
      have := (Complex.arg_eq_zero_iff.mp harg0).1
      rcases this.eq_or_lt with h0 | hpos
      · exfalso; exact hw0 (Complex.ext h0.symm him)
      · exact hpos
    have hwt_re : 0 < (w + t).re := by simp; linarith
    have hwt_im : (w + t).im = 0 := by simp [him]
    have hwt0 : w + t ≠ 0 := fun h => by rw [h, zero_re] at hwt_re; exact hwt_re.false
    have hwt_arg : (w + t).arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hwt_re.le, hwt_im⟩
    rw [harg0] at hwa hwb
    rw [hwt_arg]
    exact ⟨hwt0, hwa, hwb⟩
  · have hwt_im : 0 < (w + t).im := by simpa using him
    have hwt0 : w + t ≠ 0 := fun h => by rw [h, zero_im] at hwt_im; exact hwt_im.false
    have hlt_quot : w.re / ‖w‖ < (w + t).re / ‖w + t‖ := by
      rw [hnorm_w, hnorm_wt, add_re, ofReal_re]
      exact re_div_norm_lt_of_re_lt (by linarith) him.ne'
    have hw_arg : w.arg = Real.arccos (w.re / ‖w‖) := Complex.arg_of_im_pos him
    have hwt_arg : (w + t).arg = Real.arccos ((w + t).re / ‖w + t‖) :=
      Complex.arg_of_im_pos hwt_im
    have hmono : Real.arccos ((w + t).re / ‖w + t‖) < Real.arccos (w.re / ‖w‖) :=
      Real.arccos_lt_arccos (abs_le.mp (Complex.abs_re_div_norm_le_one w)).1 hlt_quot
        (abs_le.mp (Complex.abs_re_div_norm_le_one (w + t))).2
    have hwt_pos : 0 < (w + t).arg := by
      have := Complex.arg_nonneg_iff.mpr hwt_im.le
      rcases this.eq_or_lt with h0 | hpos
      · exfalso; rw [(Complex.arg_eq_zero_iff.mp h0.symm).2] at hwt_im; exact lt_irrefl 0 hwt_im
      · exact hpos
    refine ⟨hwt0, ha.trans_lt hwt_pos, ?_⟩
    linarith

private lemma re_pos_cpow_of_mem_openAngleSector {α : ℝ} (hα : 1 / 2 ≤ α) {w : ℂ}
    (hw : w ∈ openAngleSector (-(Real.pi / (2 * α))) (Real.pi / (2 * α))) :
    0 < (w ^ (α : ℂ)).re := by
  have hα_pos : 0 < α := by linarith
  rw [mem_openAngleSector_iff] at hw
  have hw0 : w ≠ 0 := hw.1
  rw [Complex.cpow_def_of_ne_zero hw0]
  conv_rhs =>
    rw [← Complex.re_add_im (Complex.log w), Complex.log_re, Complex.log_im, add_mul]
  have him_eq : (↑w.arg * I) * (α : ℂ) = (((α * w.arg : ℝ) : ℂ) * I) := by
    push_cast; ring
  have hre_eq : (Real.log ‖w‖ : ℂ) * (α : ℂ) = ((α * Real.log ‖w‖ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hre_eq, him_eq, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, re_ofReal_mul, add_re, ofReal_re, mul_re,
    ofReal_re, I_re, ofReal_im, I_im]
  rw [show Real.cos (α * w.arg) + (Real.sin (α * w.arg) * 0 - 0 * 1) = Real.cos (α * w.arg) by ring]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · have h := hw.2.1
    rw [neg_lt, lt_div_iff₀ (by positivity)] at h
    linarith
  · have h := hw.2.2
    rw [lt_div_iff₀ (by positivity)] at h
    linarith

private lemma re_cayley_pos_of_mem_ball {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    0 < ((1 + ζ) / (1 - ζ)).re := by
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have hden : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hζ1)
  rw [div_re, add_re, one_re, sub_re, one_re, add_im, one_im, sub_im, one_im, zero_add,
    zero_sub, mul_neg]
  have hsq_pos : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.mpr hden
  rw [← add_div]
  refine div_pos ?_ hsq_pos
  have hnormsq : Complex.normSq ζ < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ζ]
  rw [Complex.normSq_apply] at hnormsq
  nlinarith

private lemma norm_sub_div_add_lt_one_of_re_pos {u : ℂ} (hu : 0 < u.re) :
    ‖(u - 1) / (u + 1)‖ < 1 := by
  have hden : u + 1 ≠ 0 := fun h => by
    have := congr_arg Complex.re h
    simp only [add_re, one_re, zero_re] at this
    linarith
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hden), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im,
    add_zero]
  linarith

/-- Explicit holomorphic bijection `w ↦ (w ^ α - 1) / (w ^ α + 1)` from the symmetric sector
`openAngleSector (-π/(2α)) (π/(2α))` (`1 / 2 ≤ α`) onto the open unit disc `ball 0 1`. -/
theorem bijOn_cpow_cayley_openAngleSector {α : ℝ} (hα : 1 / 2 ≤ α) :
    BijOn (fun w : ℂ => (w ^ (α : ℂ) - 1) / (w ^ (α : ℂ) + 1))
      (openAngleSector (-(Real.pi / (2 * α))) (Real.pi / (2 * α))) (ball (0 : ℂ) 1) := by
  have hα_pos : 0 < α := by linarith
  have hb_pi : Real.pi / (2 * α) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  set S := openAngleSector (-(Real.pi / (2 * α))) (Real.pi / (2 * α))
  set f : ℂ → ℂ := fun w => (w ^ (α : ℂ) - 1) / (w ^ (α : ℂ) + 1)
  set g : ℂ → ℂ := fun ζ => ((1 + ζ) / (1 - ζ)) ^ ((α⁻¹ : ℝ) : ℂ)
  have hf_maps : MapsTo f S (ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff]
    exact norm_sub_div_add_lt_one_of_re_pos (re_pos_cpow_of_mem_openAngleSector hα hw)
  have hg_maps : MapsTo g (ball 0 1) S := by
    intro ζ hζ
    set u := (1 + ζ) / (1 - ζ)
    have hu_re : 0 < u.re := re_cayley_pos_of_mem_ball hζ
    have hu0 : u ≠ 0 := fun h => by rw [h, zero_re] at hu_re; exact lt_irrefl 0 hu_re
    have hu_arg : |u.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu_re)
    have hnorm_pos : 0 < ‖u‖ ^ α⁻¹ := Real.rpow_pos_of_pos (norm_pos_iff.mpr hu0) α⁻¹
    have hθ_mem : α⁻¹ * u.arg ∈ Ioo (-(Real.pi / (2 * α))) (Real.pi / (2 * α)) := by
      rw [abs_lt] at hu_arg
      constructor
      · have h1 : α⁻¹ * (-(Real.pi / 2)) < α⁻¹ * u.arg :=
          mul_lt_mul_of_pos_left hu_arg.1 (inv_pos.mpr hα_pos)
        have h2 : α⁻¹ * (-(Real.pi / 2)) = -(Real.pi / (2 * α)) := by field_simp
        linarith
      · have h1 : α⁻¹ * u.arg < α⁻¹ * (Real.pi / 2) :=
          mul_lt_mul_of_pos_left hu_arg.2 (inv_pos.mpr hα_pos)
        have h2 : α⁻¹ * (Real.pi / 2) = Real.pi / (2 * α) := by field_simp
        linarith
    have hθ_Ioc : α⁻¹ * u.arg ∈ Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [hθ_mem.1, hb_pi], hθ_mem.2.le.trans hb_pi⟩
    have hg_eq : g ζ = ((‖u‖ ^ α⁻¹ : ℝ) : ℂ) * Complex.exp (((α⁻¹ * u.arg : ℝ) : ℂ) * I) := by
      change u ^ ((α⁻¹ : ℝ) : ℂ) = _
      rw [Complex.cpow_def_of_ne_zero hu0]
      conv_lhs =>
        rw [← Complex.re_add_im (Complex.log u), Complex.log_re, Complex.log_im, add_mul]
      have hre : (Real.log ‖u‖ : ℂ) * ((α⁻¹ : ℝ) : ℂ) = ((Real.log ‖u‖ * α⁻¹ : ℝ) : ℂ) := by
        push_cast; ring
      have him : (u.arg * I) * ((α⁻¹ : ℝ) : ℂ) = (((α⁻¹ * u.arg : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [hre, him, Complex.exp_add, ← Complex.ofReal_exp,
        ← Real.rpow_def_of_pos (norm_pos_iff.mpr hu0)]
    rw [mem_openAngleSector_iff]
    refine ⟨?_, ?_⟩
    · rw [hg_eq]
      exact mul_ne_zero (ofReal_ne_zero.mpr hnorm_pos.ne') (Complex.exp_ne_zero _)
    · rw [hg_eq, arg_ofReal_mul_exp_ofReal_mul_I hnorm_pos hθ_Ioc]
      exact hθ_mem
  have hleft : LeftInvOn g f S := by
    intro w hw
    have hu_re : 0 < (w ^ (α : ℂ)).re := re_pos_cpow_of_mem_openAngleSector hα hw
    rw [mem_openAngleSector_iff] at hw
    have hadd_ne : w ^ (α : ℂ) + 1 ≠ 0 := fun h => by
      have := congr_arg Complex.re h
      simp only [add_re, one_re, zero_re] at this
      linarith
    have h1f_ne : 1 - f w ≠ 0 := by
      have : 1 - f w = 2 / (w ^ (α : ℂ) + 1) := by
        dsimp [f]; field_simp [hadd_ne]; ring
      rw [this]
      exact div_ne_zero two_ne_zero hadd_ne
    have hcayley : (1 + f w) / (1 - f w) = w ^ (α : ℂ) := by
      dsimp [f]
      field_simp [hadd_ne, h1f_ne]
      ring
    change ((1 + f w) / (1 - f w)) ^ ((α⁻¹ : ℝ) : ℂ) = w
    rw [hcayley, ← Complex.cpow_mul]
    · have hmul : (α : ℂ) * ((α⁻¹ : ℝ) : ℂ) = 1 := by
        norm_cast; exact mul_inv_cancel₀ hα_pos.ne'
      rw [hmul, Complex.cpow_one]
    · have him : (Complex.log w * (α : ℂ)).im = α * w.arg := by
        simp [Complex.log_im, mul_comm]
      rw [him]
      have h := hw.2.1
      rw [neg_lt, lt_div_iff₀ (by positivity)] at h
      linarith [Real.pi_pos]
    · have him : (Complex.log w * (α : ℂ)).im = α * w.arg := by
        simp [Complex.log_im, mul_comm]
      rw [him]
      have h := hw.2.2
      rw [lt_div_iff₀ (by positivity)] at h
      linarith [Real.pi_pos]
  have hright : RightInvOn g f (ball 0 1) := by
    intro ζ hζ
    set u := (1 + ζ) / (1 - ζ)
    have hu_re : 0 < u.re := re_cayley_pos_of_mem_ball hζ
    have hu_arg : |u.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu_re)
    have hpow : (g ζ) ^ (α : ℂ) = u := by
      change (u ^ ((α⁻¹ : ℝ) : ℂ)) ^ (α : ℂ) = u
      rw [← Complex.cpow_mul]
      · have hmul : ((α⁻¹ : ℝ) : ℂ) * (α : ℂ) = 1 := by
          norm_cast; exact inv_mul_cancel₀ hα_pos.ne'
        rw [hmul, Complex.cpow_one]
      · have him : (Complex.log u * ((α⁻¹ : ℝ) : ℂ)).im = α⁻¹ * u.arg := by
          simp [Complex.log_im, mul_comm]
        rw [him]
        rw [abs_lt] at hu_arg
        have hlt1 : -(Real.pi / (2 * α)) < α⁻¹ * u.arg := by
          have : α⁻¹ * (-(Real.pi / 2)) < α⁻¹ * u.arg :=
            mul_lt_mul_of_pos_left hu_arg.1 (inv_pos.mpr hα_pos)
          linarith [show α⁻¹ * (-(Real.pi / 2)) = -(Real.pi / (2 * α)) by field_simp]
        linarith [hb_pi]
      · have him : (Complex.log u * ((α⁻¹ : ℝ) : ℂ)).im = α⁻¹ * u.arg := by
          simp [Complex.log_im, mul_comm]
        rw [him]
        rw [abs_lt] at hu_arg
        have hlt2 : α⁻¹ * u.arg < Real.pi / (2 * α) := by
          have : α⁻¹ * u.arg < α⁻¹ * (Real.pi / 2) :=
            mul_lt_mul_of_pos_left hu_arg.2 (inv_pos.mpr hα_pos)
          linarith [show α⁻¹ * (Real.pi / 2) = Real.pi / (2 * α) by field_simp]
        exact hlt2.le.trans hb_pi
    dsimp [f]
    rw [hpow]
    have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr (by
      rintro rfl; have := mem_ball_zero_iff.mp hζ; norm_num at this)
    have hu1 : u + 1 ≠ 0 := fun h => by
      have := congr_arg Complex.re h
      simp only [add_re, one_re, zero_re] at this
      linarith
    dsimp [u] at hu1 ⊢
    field_simp [h1ζ, hu1]
    ring
  exact InvOn.bijOn ⟨hleft, hright⟩ hf_maps hg_maps

/-- Holomorphy of `w ↦ (w ^ α - 1) / (w ^ α + 1)` on the symmetric sector
`openAngleSector (-π/(2α)) (π/(2α))` (`1 / 2 ≤ α`). -/
theorem differentiableOn_cpow_cayley_openAngleSector {α : ℝ} (hα : 1 / 2 ≤ α) :
    DifferentiableOn ℂ (fun w : ℂ => (w ^ (α : ℂ) - 1) / (w ^ (α : ℂ) + 1))
      (openAngleSector (-(Real.pi / (2 * α))) (Real.pi / (2 * α))) := by
  have hα_pos : 0 < α := by linarith
  have hb_pi : Real.pi / (2 * α) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hcpow : DifferentiableOn ℂ (fun w : ℂ => w ^ (α : ℂ))
      (openAngleSector (-(Real.pi / (2 * α))) (Real.pi / (2 * α))) :=
    differentiableOn_id.cpow_const fun w hw => openAngleSector_subset_slitPlane hb_pi hw
  refine (hcpow.sub (differentiableOn_const 1)).div (hcpow.add (differentiableOn_const 1)) ?_
  intro w hw hzero
  have hu := re_pos_cpow_of_mem_openAngleSector hα hw
  have := congr_arg Complex.re hzero
  simp only [add_re, one_re, zero_re] at this
  linarith

/-- **Explicit sector Green's function**: on the symmetric angular sector
`S = openAngleSector (-π/(2α)) (π/(2α))` (`1 / 2 ≤ α`), for distinct `z₁, z₂ ∈ S`,
`g_S(z₁, z₂) = log (‖z₁ ^ α + star (z₂ ^ α)‖ / ‖z₁ ^ α - z₂ ^ α‖)`. -/
theorem conformalGreenReal_openAngleSector_symm {α : ℝ} (hα : 1 / 2 ≤ α) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ openAngleSector (-(Real.pi / (2 * α))) (Real.pi / (2 * α)))
    (hz₂ : z₂ ∈ openAngleSector (-(Real.pi / (2 * α))) (Real.pi / (2 * α)))
    (hne : z₁ ≠ z₂) :
    conformalGreenReal (openAngleSector (-(Real.pi / (2 * α))) (Real.pi / (2 * α))) z₁ z₂ =
      Real.log (‖z₁ ^ (α : ℂ) + star (z₂ ^ (α : ℂ))‖ / ‖z₁ ^ (α : ℂ) - z₂ ^ (α : ℂ)‖) := by
  have hα_pos : 0 < α := by linarith
  have hb_pi : Real.pi / (2 * α) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have ha_pi : -Real.pi ≤ -(Real.pi / (2 * α)) := by linarith
  have hab : -(Real.pi / (2 * α)) < Real.pi / (2 * α) := by
    have : 0 < Real.pi / (2 * α) := div_pos Real.pi_pos (by positivity)
    linarith
  have hbij := bijOn_cpow_cayley_openAngleSector hα
  have hd := differentiableOn_cpow_cayley_openAngleSector hα
  rw [conformalGreenReal_eq_of_bijOn (isOpen_openAngleSector hb_pi)
    (isSimplyConnected_openAngleSector ha_pi hb_pi hab) (openAngleSector_ne_univ _ _)
    hbij hd hz₁ hz₂ hne]
  set u₁ := z₁ ^ (α : ℂ)
  set u₂ := z₂ ^ (α : ℂ)
  have hu₁_re : 0 < u₁.re := re_pos_cpow_of_mem_openAngleSector hα hz₁
  have hu₂_re : 0 < u₂.re := re_pos_cpow_of_mem_openAngleSector hα hz₂
  have h1 : u₁ + 1 ≠ 0 := fun h => by
    have := congr_arg Complex.re h; simp only [add_re, one_re, zero_re] at this; linarith
  have h2 : u₂ + 1 ≠ 0 := fun h => by
    have := congr_arg Complex.re h; simp only [add_re, one_re, zero_re] at this; linarith
  have h2s : star u₂ + 1 ≠ 0 := by
    have : star u₂ + 1 = star (u₂ + 1) := by simp
    rw [this]; exact star_ne_zero.mpr h2
  have hadd_ne : u₁ + star u₂ ≠ 0 := fun h => by
    have := congr_arg Complex.re h
    simp only [add_re, star_def, conj_re, zero_re] at this
    linarith
  have hsub_ne : u₁ - u₂ ≠ 0 := by
    intro heq
    have hfeq : (u₁ - 1) / (u₁ + 1) = (u₂ - 1) / (u₂ + 1) := by rw [sub_eq_zero.mp heq]
    exact hne (hbij.injOn hz₁ hz₂ hfeq)
  have halg : ((u₁ - 1) / (u₁ + 1) - (u₂ - 1) / (u₂ + 1)) /
      (1 - starRingEnd ℂ ((u₂ - 1) / (u₂ + 1)) * ((u₁ - 1) / (u₁ + 1))) =
      ((u₁ - u₂) * (star u₂ + 1)) / ((u₂ + 1) * (u₁ + star u₂)) := by
    have hstar : starRingEnd ℂ ((u₂ - 1) / (u₂ + 1)) = (star u₂ - 1) / (star u₂ + 1) := by
      simp [map_div₀]
    rw [hstar]
    have hnum : (u₁ - 1) / (u₁ + 1) - (u₂ - 1) / (u₂ + 1) =
        2 * (u₁ - u₂) / ((u₁ + 1) * (u₂ + 1)) := by
      field_simp [h1, h2]; ring
    have hden : 1 - (star u₂ - 1) / (star u₂ + 1) * ((u₁ - 1) / (u₁ + 1)) =
        2 * (u₁ + star u₂) / ((star u₂ + 1) * (u₁ + 1)) := by
      field_simp [h2s, h1]; ring
    rw [hnum, hden]
    field_simp [h1, h2, h2s, hadd_ne]
  have hp_eq : TauCeti.pseudoHyperbolicExpr ((u₁ - 1) / (u₁ + 1)) ((u₂ - 1) / (u₂ + 1)) =
      ‖u₁ - u₂‖ / ‖u₁ + star u₂‖ := by
    rw [TauCeti.pseudoHyperbolicExpr_def, halg, norm_div, norm_mul, norm_mul]
    have hnorm_s : ‖star u₂ + 1‖ = ‖u₂ + 1‖ := by
      have : star u₂ + 1 = star (u₂ + 1) := by simp
      rw [this, norm_star]
    rw [hnorm_s]
    have hn2 : ‖u₂ + 1‖ ≠ 0 := norm_ne_zero_iff.mpr h2
    field_simp [hn2]
  rw [hp_eq, ← Real.log_inv, inv_div]

private lemma arg_exp_mul_of_mem_openAngleSector {a b μ : ℝ}
    (ha : -Real.pi ≤ a) (hb : b ≤ Real.pi) (hab : a < b) (hμ : μ = (a + b) / 2)
    {w : ℂ} (hw : w ∈ openAngleSector a b) :
    Complex.exp ((-μ : ℂ) * I) * w ∈
      openAngleSector (-(Real.pi / (2 * (Real.pi / (b - a)))))
        (Real.pi / (2 * (Real.pi / (b - a)))) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmid : (-(Real.pi / (2 * (Real.pi / (b - a))))) = -(b - a) / 2 := by
    field_simp [hba.ne', Real.pi_ne_zero]
  have hmid' : Real.pi / (2 * (Real.pi / (b - a))) = (b - a) / 2 := by
    field_simp [hba.ne', Real.pi_ne_zero]
  rw [hmid, hmid']
  rw [mem_openAngleSector_iff] at hw ⊢
  have hθ : w.arg - μ ∈ Ioo (-(b - a) / 2) ((b - a) / 2) := by
    subst hμ; constructor <;> linarith [hw.2.1, hw.2.2]
  have hIoc : w.arg - μ ∈ Ioc (-Real.pi) Real.pi := by
    have h1 : -(b - a) / 2 ≥ -Real.pi := by linarith
    have h2 : (b - a) / 2 ≤ Real.pi := by linarith
    exact ⟨h1.trans_lt hθ.1, hθ.2.le.trans h2⟩
  have heq : Complex.exp ((-μ : ℂ) * I) * w =
      (‖w‖ : ℂ) * Complex.exp (((w.arg - μ : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    have hmul : ((-μ : ℂ) * I) + (w.arg * I) = ((w.arg - μ : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [mul_left_comm, ← Complex.exp_add, hmul]
  rw [heq]
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw.1
  refine ⟨mul_ne_zero (ofReal_ne_zero.mpr hwnorm.ne') (Complex.exp_ne_zero _), ?_⟩
  rw [arg_ofReal_mul_exp_ofReal_mul_I hwnorm hIoc]
  exact hθ

private lemma bijOn_rotate_openAngleSector {a b : ℝ} (ha : -Real.pi ≤ a) (hb : b ≤ Real.pi)
    (hab : a < b) :
    BijOn (fun w : ℂ => Complex.exp (((-((a + b) / 2) : ℝ) : ℂ) * I) * w)
      (openAngleSector a b)
      (openAngleSector (-(Real.pi / (2 * (Real.pi / (b - a)))))
        (Real.pi / (2 * (Real.pi / (b - a))))) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set μ := (a + b) / 2
  set α := Real.pi / (b - a)
  set S₁ := openAngleSector a b
  set S₂ := openAngleSector (-(Real.pi / (2 * α))) (Real.pi / (2 * α))
  let rot : ℂ → ℂ := fun w => Complex.exp (((-((a + b) / 2) : ℝ) : ℂ) * I) * w
  let rotInv : ℂ → ℂ := fun z => Complex.exp ((μ : ℂ) * I) * z
  have hmaps₁ : MapsTo rot S₁ S₂ := by
    intro w hw
    have h := arg_exp_mul_of_mem_openAngleSector ha hb hab rfl hw
    have hrot_eq : rot w = Complex.exp ((-μ : ℂ) * I) * w := by
      dsimp [rot, μ]; push_cast; rfl
    simpa only [rot, hrot_eq, α] using h
  have hmaps₂ : MapsTo rotInv S₂ S₁ := by
    intro z hz
    have hmid : -(Real.pi / (2 * α)) = -(b - a) / 2 := by
      dsimp [α]; field_simp [hba.ne', Real.pi_ne_zero]
    have hmid' : Real.pi / (2 * α) = (b - a) / 2 := by
      dsimp [α]; field_simp [hba.ne', Real.pi_ne_zero]
    rw [mem_openAngleSector_iff] at hz
    have hz' : z.arg ∈ Ioo (-(b - a) / 2) ((b - a) / 2) := by
      rw [← hmid, ← hmid']; exact hz.2
    have hθ : z.arg + μ ∈ Ioo a b := by
      dsimp [μ]; constructor <;> linarith [hz'.1, hz'.2]
    have hIoc : z.arg + μ ∈ Ioc (-Real.pi) Real.pi :=
      ⟨ha.trans_lt hθ.1, hθ.2.le.trans hb⟩
    have heq : rotInv z = (‖z‖ : ℂ) * Complex.exp (((z.arg + μ : ℝ) : ℂ) * I) := by
      dsimp [rotInv]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      have hmul : ((μ : ℂ) * I) + (z.arg * I) = ((z.arg + μ : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [mul_left_comm, ← Complex.exp_add, hmul]
    rw [mem_openAngleSector_iff, heq]
    have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz.1
    refine ⟨mul_ne_zero (ofReal_ne_zero.mpr hznorm.ne') (Complex.exp_ne_zero _), ?_⟩
    rw [arg_ofReal_mul_exp_ofReal_mul_I hznorm hIoc]
    exact hθ
  have hleft : LeftInvOn rotInv rot S₁ := by
    intro w _
    dsimp [rotInv, rot]
    rw [← mul_assoc, ← Complex.exp_add]
    have hzero : ((μ : ℂ) * I) + (((-((a + b) / 2) : ℝ) : ℂ) * I) = 0 := by
      dsimp [μ]; push_cast; ring
    rw [hzero, Complex.exp_zero, one_mul]
  have hright : RightInvOn rotInv rot S₂ := by
    intro z _
    dsimp [rotInv, rot]
    rw [← mul_assoc, ← Complex.exp_add]
    have hzero : (((-((a + b) / 2) : ℝ) : ℂ) * I) + ((μ : ℂ) * I) = 0 := by
      dsimp [μ]; push_cast; ring
    rw [hzero, Complex.exp_zero, one_mul]
  exact InvOn.bijOn ⟨hleft, hright⟩ hmaps₁ hmaps₂

private lemma half_log_div_norm_bounds {R ψ : ℝ} (hR : 2 ≤ R)
    (hcos_pos : 0 < Real.cos ψ) (hcos_le : Real.cos ψ ≤ 1) :
    (1 / 2 : ℝ) * R⁻¹ * Real.cos ψ ≤
        1 / 2 * Real.log (‖(R : ℂ) * Complex.exp ((ψ : ℂ) * I) + 1‖ ^ 2 /
          ‖(R : ℂ) * Complex.exp ((ψ : ℂ) * I) - 1‖ ^ 2) ∧
      1 / 2 * Real.log (‖(R : ℂ) * Complex.exp ((ψ : ℂ) * I) + 1‖ ^ 2 /
          ‖(R : ℂ) * Complex.exp ((ψ : ℂ) * I) - 1‖ ^ 2) ≤
        8 * R⁻¹ * Real.cos ψ := by
  have hR_pos : 0 < R := by linarith
  set Z := (R : ℂ) * Complex.exp ((ψ : ℂ) * I)
  have hZ_eq : Z = ((R * Real.cos ψ : ℝ) : ℂ) + ((R * Real.sin ψ : ℝ) : ℂ) * I := by
    dsimp [Z]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hcs : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
  have hZ1_sq : ‖Z + 1‖ ^ 2 = R ^ 2 + 2 * R * Real.cos ψ + 1 := by
    rw [hZ_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, one_re, add_im, mul_im, zero_add, one_im]
    nlinarith
  have hZ2_sq : ‖Z - 1‖ ^ 2 = R ^ 2 - 2 * R * Real.cos ψ + 1 := by
    rw [hZ_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, one_re, sub_im, add_im, mul_im, zero_add, one_im, sub_zero]
    nlinarith
  set A := R ^ 2 + 2 * R * Real.cos ψ + 1
  set B := R ^ 2 - 2 * R * Real.cos ψ + 1
  have hB_ge : (R - 1) ^ 2 ≤ B := by dsimp [B]; nlinarith
  have hB_pos : 0 < B := lt_of_lt_of_le (by nlinarith) hB_ge
  have hA_ge : B ≤ A := by dsimp [A, B]; nlinarith
  have hA_le : A ≤ (R + 1) ^ 2 := by dsimp [A]; nlinarith
  have hA_pos : 0 < A := hB_pos.trans_le hA_ge
  rw [hZ1_sq, hZ2_sq]
  change (1 / 2 : ℝ) * R⁻¹ * Real.cos ψ ≤ 1 / 2 * Real.log (A / B) ∧
    1 / 2 * Real.log (A / B) ≤ 8 * R⁻¹ * Real.cos ψ
  constructor
  · have hlow : 1 - 1 / (A / B) ≤ Real.log (A / B) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hB_pos hA_pos)
      rw [← one_div_div, one_div, Real.log_inv, inv_eq_one_div] at h
      linarith
    have h1 : 1 - 1 / (A / B) = 4 * R * Real.cos ψ / A := by
      rw [one_div_div, one_sub_div hA_pos.ne']
      dsimp [A, B]; ring
    have h2 : 4 * R * Real.cos ψ / (R + 1) ^ 2 ≤ 4 * R * Real.cos ψ / A :=
      div_le_div_of_nonneg_left (by positivity) hA_pos hA_le
    have hR1 : (R + 1) ^ 2 ≤ 4 * R ^ 2 := by nlinarith
    have h3 : (1 / 2 : ℝ) * R⁻¹ * Real.cos ψ ≤ 1 / 2 * (4 * R * Real.cos ψ / (R + 1) ^ 2) := by
      have hdiv : 2 * R * Real.cos ψ / (4 * R ^ 2) ≤ 2 * R * Real.cos ψ / (R + 1) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hR1
      have hlhs : (1 / 2 : ℝ) * R⁻¹ * Real.cos ψ = 2 * R * Real.cos ψ / (4 * R ^ 2) := by
        field_simp [hR_pos.ne']; ring
      have hrhs : 1 / 2 * (4 * R * Real.cos ψ / (R + 1) ^ 2) =
          2 * R * Real.cos ψ / (R + 1) ^ 2 := by ring
      rw [hlhs, hrhs]
      exact hdiv
    linarith
  · have hup : Real.log (A / B) ≤ A / B - 1 := Real.log_le_sub_one_of_pos (div_pos hA_pos hB_pos)
    have h1 : A / B - 1 = 4 * R * Real.cos ψ / B := by
      rw [div_sub_one hB_pos.ne']
      dsimp [A, B]; ring
    have h2 : 4 * R * Real.cos ψ / B ≤ 4 * R * Real.cos ψ / (R - 1) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by nlinarith) hB_ge
    have hR1 : R ^ 2 / 4 ≤ (R - 1) ^ 2 := by nlinarith
    have h3 : 1 / 2 * (4 * R * Real.cos ψ / (R - 1) ^ 2) ≤ 8 * R⁻¹ * Real.cos ψ := by
      have hdiv : 2 * R * Real.cos ψ / (R - 1) ^ 2 ≤ 2 * R * Real.cos ψ / (R ^ 2 / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hR1
      have hlhs : 1 / 2 * (4 * R * Real.cos ψ / (R - 1) ^ 2) =
          2 * R * Real.cos ψ / (R - 1) ^ 2 := by ring
      have hrhs : 8 * R⁻¹ * Real.cos ψ = 2 * R * Real.cos ψ / (R ^ 2 / 4) := by
        field_simp [hR_pos.ne']; ring
      rw [hlhs, hrhs]
      exact hdiv
    linarith

/-- **Two-sided radial-angular bounds** for the conformal Green's function of a general angular
sector `S(a, b)` (`-π ≤ a < b ≤ π`) with base point `p = exp (((a + b) / 2) * I)`: for all
`θ ∈ (a, b)` and `r ≥ 2 ^ ((b - a) / π)`,
`(1 / 2) * r ^ (-π / (b - a)) * cos (π / (b - a) * (θ - (a + b) / 2)) ≤ g_{S(a,b)}(p, r e^{iθ})`
and `g_{S(a,b)}(p, r e^{iθ}) ≤ 8 * r ^ (-π / (b - a)) * cos (π / (b - a) * (θ - (a + b) / 2))`. -/
theorem conformalGreenReal_openAngleSector_bounds {a b r θ : ℝ}
    (ha : -Real.pi ≤ a) (hb : b ≤ Real.pi) (hab : a < b)
    (hr : (2 : ℝ) ^ ((b - a) / Real.pi) ≤ r) (hθ : θ ∈ Ioo a b) :
    (1 / 2 : ℝ) * r ^ (-(Real.pi / (b - a))) *
        Real.cos (Real.pi / (b - a) * (θ - (a + b) / 2)) ≤
      conformalGreenReal (openAngleSector a b)
        (Complex.exp (((a + b) / 2 : ℂ) * I)) (r * Complex.exp ((θ : ℂ) * I)) ∧
    conformalGreenReal (openAngleSector a b)
        (Complex.exp (((a + b) / 2 : ℂ) * I)) (r * Complex.exp ((θ : ℂ) * I)) ≤
      8 * r ^ (-(Real.pi / (b - a))) *
        Real.cos (Real.pi / (b - a) * (θ - (a + b) / 2)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hba_le : b - a ≤ 2 * Real.pi := by linarith
  set μ := (a + b) / 2
  set α := Real.pi / (b - a)
  have hα_ge : 1 / 2 ≤ α := by
    dsimp [α]; rw [le_div_iff₀ hba]; linarith
  have hα_pos : 0 < α := by linarith
  have hR_ge : 2 ≤ r ^ α := by
    have h2 : (2 : ℝ) = ((2 : ℝ) ^ ((b - a) / Real.pi)) ^ α := by
      rw [← Real.rpow_mul (by norm_num)]
      have hexp : (b - a) / Real.pi * α = 1 := by
        dsimp [α]; field_simp [hba.ne', Real.pi_ne_zero]
      rw [hexp, Real.rpow_one]
    rw [h2]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hr hα_pos.le
  set R := r ^ α
  have hr_gt_one : 1 < r := by
    have hgt : 1 < (2 : ℝ) ^ ((b - a) / Real.pi) :=
      Real.one_lt_rpow (by norm_num) (div_pos hba Real.pi_pos)
    exact hgt.trans_le hr
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  let p : ℂ := Complex.exp (((a + b) / 2 : ℂ) * I)
  let w : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
  have hp_mem : p ∈ openAngleSector a b := exp_midpoint_mem_openAngleSector ha hb hab
  have hw_mem : w ∈ openAngleSector a b := by
    have hIoc : θ ∈ Ioc (-Real.pi) Real.pi := ⟨ha.trans_lt hθ.1, hθ.2.le.trans hb⟩
    rw [mem_openAngleSector_iff]
    refine ⟨mul_ne_zero (ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _), ?_⟩
    rw [arg_ofReal_mul_exp_ofReal_mul_I hr_pos hIoc]
    exact hθ
  let rot : ℂ → ℂ := fun z => Complex.exp (((-((a + b) / 2) : ℝ) : ℂ) * I) * z
  have hrot_bij := bijOn_rotate_openAngleSector ha hb hab
  have hrot_diff : DifferentiableOn ℂ rot (openAngleSector a b) :=
    ((differentiable_const _).mul differentiable_id).differentiableOn
  have hinv_eq : conformalGreenReal (openAngleSector a b) p w =
      conformalGreenReal (openAngleSector (-(Real.pi / (2 * α))) (Real.pi / (2 * α)))
        (rot p) (rot w) :=
    conformalGreenReal_conformal_invariant (isOpen_openAngleSector hb)
      (isSimplyConnected_openAngleSector ha hb hab) (openAngleSector_ne_univ a b)
      hrot_diff hrot_bij hp_mem hw_mem
  have hrot_p : rot p = 1 := by
    dsimp [rot, p]
    rw [← Complex.exp_add]
    have : (((-((a + b) / 2) : ℝ) : ℂ) * I) + (((a + b) / 2 : ℂ) * I) = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero]
  have hrot_w : rot w = (r : ℂ) * Complex.exp (((θ - μ : ℝ) : ℂ) * I) := by
    dsimp [rot, w, μ]
    have hmul : (((-((a + b) / 2) : ℝ) : ℂ) * I) + ((θ : ℂ) * I) =
        (((θ - (a + b) / 2 : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [mul_left_comm, ← Complex.exp_add, hmul]
  have hrot_w_ne : rot w ≠ 1 := by
    intro heq
    have hnorm := congr_arg norm heq
    rw [hrot_w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_one] at hnorm
    linarith
  have hrot_p_mem : (1 : ℂ) ∈ openAngleSector (-(Real.pi / (2 * α))) (Real.pi / (2 * α)) := by
    rw [← hrot_p]; exact hrot_bij.mapsTo hp_mem
  have hrot_w_mem : rot w ∈ openAngleSector (-(Real.pi / (2 * α))) (Real.pi / (2 * α)) :=
    hrot_bij.mapsTo hw_mem
  change (1 / 2 : ℝ) * r ^ (-α) * Real.cos (α * (θ - μ)) ≤
      conformalGreenReal (openAngleSector a b) p w ∧
    conformalGreenReal (openAngleSector a b) p w ≤
      8 * r ^ (-α) * Real.cos (α * (θ - μ))
  rw [hinv_eq, hrot_p, conformalGreenReal_symm,
    conformalGreenReal_openAngleSector_symm hα_ge hrot_w_mem hrot_p_mem hrot_w_ne]
  have hθμ_Ioc : θ - μ ∈ Ioc (-Real.pi) Real.pi := by
    dsimp [μ]
    constructor <;> linarith [hθ.1, hθ.2]
  have hw_pow : (rot w) ^ (α : ℂ) = (R : ℂ) * Complex.exp (((α * (θ - μ) : ℝ) : ℂ) * I) := by
    rw [hrot_w]
    set z₀ := (r : ℂ) * Complex.exp (((θ - μ : ℝ) : ℂ) * I)
    have hz₀_ne : z₀ ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
    have hz₀_norm : ‖z₀‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz₀_arg : z₀.arg = θ - μ := arg_ofReal_mul_exp_ofReal_mul_I hr_pos hθμ_Ioc
    rw [Complex.cpow_def_of_ne_zero hz₀_ne]
    conv_lhs =>
      rw [← Complex.re_add_im (Complex.log z₀), Complex.log_re, Complex.log_im,
        hz₀_norm, hz₀_arg, add_mul]
    have hre : (Real.log r : ℂ) * (α : ℂ) = ((Real.log r * α : ℝ) : ℂ) := by push_cast; ring
    have him : ((θ - μ : ℝ) * I) * (α : ℂ) = (((α * (θ - μ) : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [hre, him, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr_pos]
  set ψ := α * (θ - μ)
  have hψ_mem : ψ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have h1 : -((b - a) / 2) < θ - μ := by dsimp [μ]; linarith [hθ.1]
    have h2 : θ - μ < (b - a) / 2 := by dsimp [μ]; linarith [hθ.2]
    constructor
    · calc -(Real.pi / 2) = α * (-((b - a) / 2)) := by
            dsimp [α]; field_simp [hba.ne']
        _ < α * (θ - μ) := mul_lt_mul_of_pos_left h1 hα_pos
    · calc α * (θ - μ) < α * ((b - a) / 2) := mul_lt_mul_of_pos_left h2 hα_pos
        _ = Real.pi / 2 := by dsimp [α]; field_simp [hba.ne']
  have hcos_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo hψ_mem
  have hstar_one : star ((1 : ℂ) ^ (α : ℂ)) = 1 := by simp
  have hone_pow : (1 : ℂ) ^ (α : ℂ) = 1 := Complex.one_cpow _
  rw [hstar_one, hone_pow, hw_pow]
  set Z := (R : ℂ) * Complex.exp ((ψ : ℂ) * I)
  have hlog_eq : Real.log (‖Z + 1‖ / ‖Z - 1‖) = 1 / 2 * Real.log (‖Z + 1‖ ^ 2 / ‖Z - 1‖ ^ 2) := by
    have hsq : (‖Z + 1‖ / ‖Z - 1‖) ^ 2 = ‖Z + 1‖ ^ 2 / ‖Z - 1‖ ^ 2 := div_pow _ _ _
    have hlp := Real.log_pow (‖Z + 1‖ / ‖Z - 1‖) 2
    rw [hsq] at hlp
    norm_num at hlp
    linarith
  have hR_inv : r ^ (-α) = R⁻¹ := Real.rpow_neg hr_pos.le α
  rw [hR_inv, hlog_eq]
  exact half_log_div_norm_bounds hR_ge hcos_pos (Real.cos_le_one ψ)

end AngleSector

/-! ### Part 3: Witnesses -/

section Witnesses

/-- Active witness: `1` lies in the slit plane `openAngleSector (-π) π`. -/
theorem one_mem_openAngleSector_neg_pi_pi : (1 : ℂ) ∈ openAngleSector (-Real.pi) Real.pi := by
  simp [Real.pi_pos]

/-- Negative witness: `0` does not lie in any `openAngleSector a b`. -/
theorem zero_notMem_openAngleSector (a b : ℝ) : (0 : ℂ) ∉ openAngleSector a b :=
  fun h => (mem_openAngleSector_iff.mp h).1 rfl

/-- Explicit witness value: `conformalGreenReal (ball 0 1) 0 (1 / 2) = Real.log 2`. -/
theorem conformalGreenReal_ball_zero_half :
    conformalGreenReal (ball (0 : ℂ) 1) 0 (1 / 2 : ℂ) = Real.log 2 := by
  have hmem : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 \ {0} := by
    simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff, norm_div, norm_one, norm_ofNat]
    norm_num
  rw [conformalGreenReal_ball_zero hmem]
  norm_num

end Witnesses

end Complex
