module

public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Examples
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.PantsGraph
public import PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Homotopy.Basic
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Annulus Crosscut Isotopy and Single-Seam-Crossing Essential Curve Isotopy

This module builds on the disk crosscut isotopy theorem in `PlanarSchoenflies` to establish
seam-fixing ambient isotopy theorems on the compact cylinder `Circle × I`:

## Main declarations

- `TauCeti.annulusQuotMap`, `TauCeti.annulusQuotMap_apply`, `TauCeti.continuous_annulusQuotMap`:
  the standard seam-gluing quotient map `I × I → Circle × I` sending
  `(u, v) ↦ (Circle.exp (2 * π * u), v)`.
- `TauCeti.exists_ambientIsotopy_annulus_of_crosscut`: any two simple crosscuts of `I × I`
  joining `(0, s₀)` to `(1, s₀)` through `Ioo 0 1 ×ˢ Ioo 0 1` are carried onto one another by an
  ambient isotopy of `Circle × I` fixing the boundary circles `Circle × {0, 1}` and the seam
  `{1} × I` pointwise.
- `TauCeti.exists_ambientIsotopy_annulus_of_single_seam_crossing`: any essential simple closed
  curve `J ⊆ Circle × Ioo 0 1` intersecting the seam `{1} × I` in a single point `(1, s₀)` is
  ambiently isotopic on `Circle × I`, relative to `Circle × {0, 1}` and `{1} × I`, to the core
  circle `Circle × {s₀}`.
-/

public section

open Function Metric Set Topology
open scoped unitInterval

namespace TauCeti

section SingleSeamCrossing

private lemma circle_re_sq_add_im_sq' (z : Circle) :
    (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h1 : Complex.normSq (z : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  rw [Complex.normSq_apply] at h1
  nlinarith

private lemma circle_re_mem_Icc' (z : Circle) : (z : ℂ).re ∈ Icc (-1 : ℝ) 1 := by
  have hsq := circle_re_sq_add_im_sq' z
  have him : 0 ≤ (z : ℂ).im ^ 2 := sq_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

/-- The standard seam-gluing quotient map `I × I → Circle × I` sending
`(u, v) ↦ (Circle.exp (2 * π * u), v)`. -/
noncomputable def annulusQuotMap (p : I × I) : Circle × I :=
  (Circle.exp (2 * Real.pi * (p.1 : ℝ)), p.2)

/-- Unfolding lemma for `TauCeti.annulusQuotMap`. -/
theorem annulusQuotMap_apply (p : I × I) :
    annulusQuotMap p = (Circle.exp (2 * Real.pi * (p.1 : ℝ)), p.2) := by rfl

/-- `TauCeti.annulusQuotMap` is continuous. -/
theorem continuous_annulusQuotMap : Continuous annulusQuotMap :=
  (Circle.exp.continuous.comp (continuous_const.mul
    (continuous_subtypeVal.comp continuous_fst))).prodMk continuous_snd

private noncomputable def circleAngleUnit (z : Circle) : ℝ :=
  if 0 ≤ (z : ℂ).im then Real.arccos (z : ℂ).re / (2 * Real.pi)
  else 1 - Real.arccos (z : ℂ).re / (2 * Real.pi)

private lemma circleAngleUnit_mem_I (z : Circle) : circleAngleUnit z ∈ I := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 0 ≤ Real.arccos (z : ℂ).re / (2 * Real.pi) :=
    div_nonneg (Real.arccos_nonneg _) (by positivity)
  have h2 : Real.arccos (z : ℂ).re / (2 * Real.pi) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith [Real.arccos_le_pi (z : ℂ).re]
  dsimp only [circleAngleUnit]
  split_ifs <;> exact ⟨by linarith, by linarith⟩

private lemma circle_exp_two_pi_mul_circleAngleUnit (z : Circle) :
    Circle.exp (2 * Real.pi * circleAngleUnit z) = z := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hre_Icc := circle_re_mem_Icc' z
  have hsq := circle_re_sq_add_im_sq' z
  dsimp only [circleAngleUnit]
  split_ifs with him
  · apply Subtype.ext; apply Complex.ext
    · change (Complex.exp ((2 * Real.pi * (Real.arccos (z : ℂ).re / (2 * Real.pi)) : ℝ) *
        Complex.I)).re = _
      rw [Complex.exp_ofReal_mul_I_re, mul_div_cancel₀ _ (by positivity),
        Real.cos_arccos hre_Icc.1 hre_Icc.2]
    · change (Complex.exp ((2 * Real.pi * (Real.arccos (z : ℂ).re / (2 * Real.pi)) : ℝ) *
        Complex.I)).im = _
      rw [Complex.exp_ofReal_mul_I_im, mul_div_cancel₀ _ (by positivity), Real.sin_arccos]
      have : 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 := by linarith
      rw [this, Real.sqrt_sq him]
  · push Not at him
    have hmul : 2 * Real.pi * (1 - Real.arccos (z : ℂ).re / (2 * Real.pi)) =
        2 * Real.pi - Real.arccos (z : ℂ).re := by field_simp
    apply Subtype.ext; apply Complex.ext
    · change (Complex.exp ((2 * Real.pi * (1 - Real.arccos (z : ℂ).re / (2 * Real.pi)) : ℝ) *
        Complex.I)).re = _
      rw [hmul, Complex.exp_ofReal_mul_I_re, Real.cos_two_pi_sub,
        Real.cos_arccos hre_Icc.1 hre_Icc.2]
    · change (Complex.exp ((2 * Real.pi * (1 - Real.arccos (z : ℂ).re / (2 * Real.pi)) : ℝ) *
        Complex.I)).im = _
      rw [hmul, Complex.exp_ofReal_mul_I_im, Real.sin_two_pi_sub, Real.sin_arccos]
      have : 1 - (z : ℂ).re ^ 2 = (-(z : ℂ).im) ^ 2 := by linarith
      rw [this, Real.sqrt_sq (neg_nonneg.mpr him.le), neg_neg]

private lemma circleAngleUnit_exp_two_pi {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    circleAngleUnit (Circle.exp (2 * Real.pi * u)) = u := by
  have hpi : 0 < Real.pi := Real.pi_pos
  dsimp only [circleAngleUnit]
  change (if 0 ≤ (Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I)).im then
    Real.arccos (Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I)).re / (2 * Real.pi)
    else 1 - Real.arccos (Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I)).re / (2 * Real.pi)) = u
  rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
  by_cases hu : u ≤ 1 / 2
  · have hsin : 0 ≤ Real.sin (2 * Real.pi * u) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
    simp only [hsin, ↓reduceIte]
    rw [Real.arccos_cos (by nlinarith) (by nlinarith)]
    field_simp
  · push Not at hu
    have hsin : Real.sin (2 * Real.pi * u) < 0 := by
      have hpos : 0 < Real.sin (2 * Real.pi * (1 - u)) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
      have heq : Real.sin (2 * Real.pi * u) = -Real.sin (2 * Real.pi * (1 - u)) := by
        have : 2 * Real.pi * u = 2 * Real.pi - 2 * Real.pi * (1 - u) := by ring
        rw [this, Real.sin_two_pi_sub]
      linarith
    simp only [not_le.mpr hsin, ↓reduceIte]
    have hcos : Real.cos (2 * Real.pi * u) = Real.cos (2 * Real.pi * (1 - u)) := by
      have : 2 * Real.pi * u = 2 * Real.pi - 2 * Real.pi * (1 - u) := by ring
      rw [this, Real.cos_two_pi_sub]
    rw [hcos, Real.arccos_cos (by nlinarith) (by nlinarith)]
    field_simp; ring

private lemma circle_exp_two_pi_eq_one_iff (u : I) :
    Circle.exp (2 * Real.pi * (u : ℝ)) = 1 ↔ u = 0 ∨ u = 1 := by
  constructor
  · intro h
    by_cases h1 : (u : ℝ) = 1
    · exact Or.inr (Subtype.ext h1)
    · have hlt : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 h1
      have h0 : circleAngleUnit (Circle.exp (2 * Real.pi * (u : ℝ))) = (u : ℝ) :=
        circleAngleUnit_exp_two_pi u.property.1 hlt
      rw [h] at h0
      have hone : circleAngleUnit 1 = 0 := by simp [circleAngleUnit]
      exact Or.inl (Subtype.ext (h0.symm.trans hone))
  · rintro (rfl | rfl)
    · simp [Circle.exp_zero]
    · apply Subtype.ext
      change Complex.exp ((2 * Real.pi * 1 : ℝ) * Complex.I) = 1
      simp [Complex.exp_two_pi_mul_I]

private lemma circleAngleUnit_mem_Ioo_of_ne_one {z : Circle} (hz : z ≠ 1) :
    circleAngleUnit z ∈ Ioo (0 : ℝ) 1 := by
  have hI := circleAngleUnit_mem_I z
  refine ⟨lt_of_le_of_ne hI.1 fun h0 ↦ hz ?_, lt_of_le_of_ne hI.2 fun h1 ↦ hz ?_⟩
  · have := circle_exp_two_pi_mul_circleAngleUnit z
    rw [← h0, mul_zero, Circle.exp_zero] at this; exact this.symm
  · have := circle_exp_two_pi_mul_circleAngleUnit z
    rw [h1] at this
    have h1' : Circle.exp (2 * Real.pi * 1) = 1 := (circle_exp_two_pi_eq_one_iff 1).mpr (Or.inr rfl)
    rw [h1'] at this; exact this.symm

private lemma surjective_annulusQuotMap : Surjective annulusQuotMap := fun ⟨z, t⟩ ↦
  ⟨(⟨circleAngleUnit z, circleAngleUnit_mem_I z⟩, t),
    Prod.ext (circle_exp_two_pi_mul_circleAngleUnit z) rfl⟩

/-- **Annulus crosscut ambient isotopy.** Given two simple arcs `α, β : I → I × I` connecting
`(0, s₀)` to `(1, s₀)` whose interiors lie in `Ioo 0 1 ×ˢ Ioo 0 1`, there exists an ambient
isotopy `Φ : AmbientIsotopy (Circle × I)` fixing the boundary circles `Circle × {0, 1}` and the
seam `{1} × I` pointwise throughout such that `Φ.finalHomeomorph (annulusQuotMap (α t)) =
annulusQuotMap (β t)` for all `t : I`. -/
theorem exists_ambientIsotopy_annulus_of_crosscut {s₀ : I} {α β : I → I × I}
    (hαc : Continuous α) (hαi : Injective α) (hβc : Continuous β) (hβi : Injective β)
    (hα0 : α 0 = (0, s₀)) (hα1 : α 1 = (1, s₀))
    (hβ0 : β 0 = (0, s₀)) (hβ1 : β 1 = (1, s₀))
    (hαint : α '' Ioo (0 : I) 1 ⊆ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1)
    (hβint : β '' Ioo (0 : I) 1 ⊆ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1) :
    ∃ Φ : AmbientIsotopy (Circle × I),
      (∀ s : I, ∀ p : Circle × I,
        (p.2 = 0 ∨ p.2 = 1 ∨ p.1 = 1) → Φ.toContinuousMap (s, p) = p) ∧
      (∀ t : I, Φ.finalHomeomorph (annulusQuotMap (α t)) = annulusQuotMap (β t)) := by
  let eSq : (I × I) ≃ₜ closedBall (0 : ℂ) 1 := unitSquareHomeomorphClosedBall
  let αD : I → ℂ := fun t ↦ (eSq (α t) : ℂ)
  let βD : I → ℂ := fun t ↦ (eSq (β t) : ℂ)
  have hαDc : Continuous αD := continuous_subtypeVal.comp (eSq.continuous.comp hαc)
  have hαDi : Injective αD := Subtype.val_injective.comp (eSq.injective.comp hαi)
  have hβDc : Continuous βD := continuous_subtypeVal.comp (eSq.continuous.comp hβc)
  have hβDi : Injective βD := Subtype.val_injective.comp (eSq.injective.comp hβi)
  obtain ⟨ΨD, hΨD_fix, hΨD_fin⟩ :=
    exists_ambientIsotopy_closedBall_crosscut_rel_boundary hαDc hαDi hβDc hβDi
      (by simp [αD, βD, hα0, hβ0]) (by simp [αD, βD, hα1, hβ1])
      (by rw [show αD 0 = (eSq (0, s₀) : ℂ) by simp [αD, hα0],
            unitSquareHomeomorphClosedBall_mem_sphere_iff, mem_unitSquareBoundary_iff]
          exact Or.inl rfl)
      (by rw [show αD 1 = (eSq (1, s₀) : ℂ) by simp [αD, hα1],
            unitSquareHomeomorphClosedBall_mem_sphere_iff, mem_unitSquareBoundary_iff]
          exact Or.inr (Or.inl rfl))
      (by rintro _ ⟨t, ht, rfl⟩
          exact (unitSquareHomeomorphClosedBall_mem_ball_iff (α t)).mpr (hαint ⟨t, ht, rfl⟩))
      (by rintro _ ⟨t, ht, rfl⟩
          exact (unitSquareHomeomorphClosedBall_mem_ball_iff (β t)).mpr (hβint ⟨t, ht, rfl⟩))
  let Ψ : AmbientIsotopy (I × I) := ΨD.transport eSq.symm
  have hΨ_fix : ∀ s : I, ∀ p : I × I, p ∈ unitSquareBoundary → Ψ.toContinuousMap (s, p) = p := by
    intro s p hp
    rw [show Ψ.toContinuousMap (s, p) = eSq.symm (ΨD.toContinuousMap (s, eSq p)) from
      ΨD.transport_apply eSq.symm (s, p)]
    rw [hΨD_fix s (eSq p) ((unitSquareHomeomorphClosedBall_mem_sphere_iff p).mpr hp),
      eSq.symm_apply_apply]
  have hΨ_fin : ∀ t : I, Ψ.finalHomeomorph (α t) = β t := by
    intro t
    have hD := hΨD_fin t (eSq (α t)).property
    have hfin : ΨD.finalHomeomorph (eSq (α t)) = eSq (β t) := Subtype.ext hD
    rw [show Ψ.finalHomeomorph (α t) = eSq.symm (ΨD.finalHomeomorph (eSq (α t))) by
      simp [Ψ, AmbientIsotopy.finalHomeomorph_transport]]
    rw [hfin, eSq.symm_apply_apply]
  let liftPt : Circle × I → I × I :=
    fun p ↦ (⟨circleAngleUnit p.1, circleAngleUnit_mem_I p.1⟩, p.2)
  have hq_lift (p : Circle × I) : annulusQuotMap (liftPt p) = p :=
    Prod.ext (circle_exp_two_pi_mul_circleAngleUnit p.1) rfl
  let F : I × (Circle × I) → Circle × I :=
    fun ⟨s, p⟩ ↦ annulusQuotMap (Ψ.toContinuousMap (s, liftPt p))
  have hF_eq : ∀ s : I, ∀ x : I × I,
      F (s, annulusQuotMap x) = annulusQuotMap (Ψ.toContinuousMap (s, x)) := by
    intro s ⟨u, v⟩
    by_cases hu : u = 0 ∨ u = 1
    · have hbd : (u, v) ∈ unitSquareBoundary :=
        mem_unitSquareBoundary_iff.mpr (hu.elim Or.inl (Or.inr ∘ Or.inl))
      have hexp : Circle.exp (2 * Real.pi * (u : ℝ)) = 1 :=
        (circle_exp_two_pi_eq_one_iff u).mpr hu
      have hlift : liftPt (annulusQuotMap (u, v)) = (0, v) := by
        simp [liftPt, annulusQuotMap, hexp, circleAngleUnit]
      have hbd0 : ((0 : I), v) ∈ unitSquareBoundary := mem_unitSquareBoundary_iff.mpr (Or.inl rfl)
      change annulusQuotMap (Ψ.toContinuousMap (s, liftPt (annulusQuotMap (u, v)))) = _
      rw [hlift, hΨ_fix s (0, v) hbd0, hΨ_fix s (u, v) hbd]
      simp [annulusQuotMap, hexp, Circle.exp_zero]
    · have hu1 : u ≠ 1 := fun h ↦ hu (Or.inr h)
      have hult : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 (fun h ↦ hu1 (Subtype.ext h))
      have hlift : liftPt (annulusQuotMap (u, v)) = (u, v) := Prod.ext
        (Subtype.ext (circleAngleUnit_exp_two_pi u.property.1 hult)) rfl
      change annulusQuotMap (Ψ.toContinuousMap (s, liftPt (annulusQuotMap (u, v)))) = _
      rw [hlift]
  let qProd : I × (I × I) → I × (Circle × I) := Prod.map id annulusQuotMap
  have hqProd_cont : Continuous qProd := continuous_id.prodMap continuous_annulusQuotMap
  have hqProd_quot : Topology.IsQuotientMap qProd :=
    hqProd_cont.isClosedMap.isQuotientMap hqProd_cont
      (surjective_id.prodMap surjective_annulusQuotMap)
  have hF_cont : Continuous F := by
    rw [hqProd_quot.continuous_iff]
    have hcomp : F ∘ qProd = fun p ↦ annulusQuotMap (Ψ.toContinuousMap p) :=
      funext fun ⟨s, x⟩ ↦ hF_eq s x
    rw [hcomp]
    exact continuous_annulusQuotMap.comp Ψ.toContinuousMap.continuous
  have hF_fix : ∀ s : I, ∀ p : Circle × I, (p.2 = 0 ∨ p.2 = 1 ∨ p.1 = 1) → F (s, p) = p := by
    intro s ⟨z, v⟩ hp
    have hbd : liftPt (z, v) ∈ unitSquareBoundary := by
      rw [mem_unitSquareBoundary_iff]
      rcases hp with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl (Subtype.ext (by simp [liftPt, circleAngleUnit]))
    change annulusQuotMap (Ψ.toContinuousMap (s, liftPt (z, v))) = (z, v)
    rw [hΨ_fix s (liftPt (z, v)) hbd, hq_lift]
  have hF_zero : ∀ p : Circle × I, F (0, p) = p := by
    intro p
    change annulusQuotMap (Ψ.toContinuousMap (0, liftPt p)) = p
    rw [Ψ.map_zero_left, hq_lift]
  let trackF : I × (Circle × I) → I × (Circle × I) := fun ⟨s, p⟩ ↦ (s, F (s, p))
  have htrackF_bij : Bijective trackF := by
    constructor
    · rintro ⟨s₁, p₁⟩ ⟨s₂, p₂⟩ heq
      have hs : s₁ = s₂ := congrArg Prod.fst heq
      subst hs
      have hF : F (s₁, p₁) = F (s₁, p₂) := congrArg Prod.snd heq
      obtain ⟨x₁, rfl⟩ := surjective_annulusQuotMap p₁
      obtain ⟨x₂, rfl⟩ := surjective_annulusQuotMap p₂
      rw [hF_eq, hF_eq] at hF
      by_cases h1 : (Ψ.toContinuousMap (s₁, x₁)).1 = 0 ∨ (Ψ.toContinuousMap (s₁, x₁)).1 = 1
      · have hbd1 : Ψ.toContinuousMap (s₁, x₁) ∈ unitSquareBoundary :=
          mem_unitSquareBoundary_iff.mpr (h1.elim Or.inl (Or.inr ∘ Or.inl))
        have hx1 : x₁ = Ψ.toContinuousMap (s₁, x₁) :=
          (Ψ.homeomorph s₁).injective (by
            rw [AmbientIsotopy.homeomorph_apply, AmbientIsotopy.homeomorph_apply,
              hΨ_fix s₁ _ hbd1])
        have hq1 : (annulusQuotMap (Ψ.toContinuousMap (s₁, x₁))).1 = 1 :=
          (circle_exp_two_pi_eq_one_iff _).mpr h1
        have hq2 : (annulusQuotMap (Ψ.toContinuousMap (s₁, x₂))).1 = 1 :=
          (congrArg Prod.fst hF).symm.trans hq1
        have h2 : (Ψ.toContinuousMap (s₁, x₂)).1 = 0 ∨ (Ψ.toContinuousMap (s₁, x₂)).1 = 1 :=
          (circle_exp_two_pi_eq_one_iff _).mp hq2
        have hbd2 : Ψ.toContinuousMap (s₁, x₂) ∈ unitSquareBoundary :=
          mem_unitSquareBoundary_iff.mpr (h2.elim Or.inl (Or.inr ∘ Or.inl))
        have hx2 : x₂ = Ψ.toContinuousMap (s₁, x₂) :=
          (Ψ.homeomorph s₁).injective (by
            rw [AmbientIsotopy.homeomorph_apply, AmbientIsotopy.homeomorph_apply,
              hΨ_fix s₁ _ hbd2])
        exact Prod.ext rfl (by rw [hx1, hx2, hF])
      · have hq1 : (annulusQuotMap (Ψ.toContinuousMap (s₁, x₁))).1 ≠ 1 := fun hc ↦
          h1 ((circle_exp_two_pi_eq_one_iff _).mp hc)
        have hq2 : (annulusQuotMap (Ψ.toContinuousMap (s₁, x₂))).1 ≠ 1 := fun hc ↦
          hq1 ((congrArg Prod.fst hF).trans hc)
        have h2 : ¬ ((Ψ.toContinuousMap (s₁, x₂)).1 = 0 ∨ (Ψ.toContinuousMap (s₁, x₂)).1 = 1) :=
          fun hc ↦ hq2 ((circle_exp_two_pi_eq_one_iff _).mpr hc)
        have hlt1 : ((Ψ.toContinuousMap (s₁, x₁)).1 : ℝ) < 1 :=
          lt_of_le_of_ne (Ψ.toContinuousMap (s₁, x₁)).1.property.2 (fun h ↦ h1 (Or.inr
              (Subtype.ext h)))
        have hlt2 : ((Ψ.toContinuousMap (s₁, x₂)).1 : ℝ) < 1 :=
          lt_of_le_of_ne (Ψ.toContinuousMap (s₁, x₂)).1.property.2 (fun h ↦ h2 (Or.inr
              (Subtype.ext h)))
        have hfst : (Ψ.toContinuousMap (s₁, x₁)).1 = (Ψ.toContinuousMap (s₁, x₂)).1 :=
          Subtype.ext <| by
            rw [← circleAngleUnit_exp_two_pi (Ψ.toContinuousMap (s₁, x₁)).1.property.1 hlt1,
              ← circleAngleUnit_exp_two_pi (Ψ.toContinuousMap (s₁, x₂)).1.property.1 hlt2]
            exact congrArg circleAngleUnit (congrArg Prod.fst hF)
        have hsnd : (Ψ.toContinuousMap (s₁, x₁)).2 = (Ψ.toContinuousMap (s₁, x₂)).2 := by
          simpa [annulusQuotMap_apply] using congrArg Prod.snd hF
        have hΨeq : Ψ.toContinuousMap (s₁, x₁) = Ψ.toContinuousMap (s₁, x₂) := Prod.ext hfst hsnd
        have hx : x₁ = x₂ := (Ψ.homeomorph s₁).injective (by
          rw [AmbientIsotopy.homeomorph_apply, AmbientIsotopy.homeomorph_apply]; exact hΨeq)
        exact Prod.ext rfl (congrArg annulusQuotMap hx)
    · rintro ⟨s, p⟩
      obtain ⟨y, rfl⟩ := surjective_annulusQuotMap p
      let x := (Ψ.homeomorph s).symm y
      refine ⟨(s, annulusQuotMap x), Prod.ext rfl ?_⟩
      dsimp only [trackF]
      rw [hF_eq, ← AmbientIsotopy.homeomorph_apply]
      exact congrArg annulusQuotMap ((Ψ.homeomorph s).apply_symm_apply y)
  have htrackF_homeo : IsHomeomorph trackF :=
    ((continuous_fst.prodMk hF_cont).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective trackF htrackF_bij)).isHomeomorph
  let Φ : AmbientIsotopy (Circle × I) :=
    { toContinuousMap := ⟨F, hF_cont⟩
      map_zero_left' := fun p ↦ hF_zero p
      isHomeomorph_total' := htrackF_homeo }
  refine ⟨Φ, hF_fix, fun t ↦ ?_⟩
  rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
  change F (1, annulusQuotMap (α t)) = annulusQuotMap (β t)
  rw [hF_eq, ← AmbientIsotopy.final_apply, ← AmbientIsotopy.finalHomeomorph_apply, hΨ_fin t]

/-- **Single-seam-crossing essential curve isotopy in `Circle × I`.** Any essential simple closed
curve `J ⊆ Circle × Ioo 0 1` intersecting the seam `{1} × I` in a single point `(1, s₀)` is
ambiently isotopic on `Circle × I`, relative to `Circle × {0, 1}` and `{1} × I`, to the core
circle `Circle × {s₀}`. -/
theorem exists_ambientIsotopy_annulus_of_single_seam_crossing {J : Set (Circle × I)}
    (hJess : TopologicalSpace.IsEssentialSimpleClosedCurve J)
    (hJint : J ⊆ univ ×ˢ Ioo (0 : I) 1)
    {s₀ : I} (hJseam : J ∩ ({(1 : Circle)} ×ˢ univ) = {((1 : Circle), s₀)}) :
    ∃ Φ : AmbientIsotopy (Circle × I),
      (∀ s : I, ∀ p : Circle × I,
        (p.2 = 0 ∨ p.2 = 1 ∨ p.1 = 1) → Φ.toContinuousMap (s, p) = p) ∧
      Φ.finalHomeomorph '' J = univ ×ˢ {s₀} := by
  have hs₀_memJ : ((1 : Circle), s₀) ∈ J := (hJseam.symm.subset (mem_singleton _)).1
  have hs₀_Ioo : s₀ ∈ Ioo (0 : I) 1 := (hJint hs₀_memJ).2
  obtain ⟨φ₀⟩ := hJess.1
  let rot : Circle ≃ₜ Circle := Homeomorph.mulLeft (φ₀.symm ⟨(1, s₀), hs₀_memJ⟩)
  let φ : Circle ≃ₜ J := rot.trans φ₀
  have hφ1 : (φ 1 : Circle × I) = (1, s₀) := by
    change (φ₀ (φ₀.symm ⟨(1, s₀), hs₀_memJ⟩ * 1) : Circle × I) = (1, s₀)
    rw [mul_one, φ₀.apply_symm_apply]
  let c : I → Circle × I := fun t ↦ (φ (Circle.exp (2 * Real.pi * (t : ℝ))) : Circle × I)
  have hc_cont : Continuous c := continuous_subtypeVal.comp
    (φ.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal)))
  have hc0 : c 0 = (1, s₀) := by simp [c, Circle.exp_zero, hφ1]
  have hc1 : c 1 = (1, s₀) := by simp [c, hφ1]
  have hc_ne_seam : ∀ t : I, t ∈ Ioo (0 : I) 1 → (c t).1 ≠ 1 := by
    intro t ht h1
    have hmem : c t ∈ J ∩ ({(1 : Circle)} ×ˢ univ) := ⟨(φ _).property, h1, trivial⟩
    rw [hJseam, mem_singleton_iff] at hmem
    have hφeq : φ (Circle.exp (2 * Real.pi * (t : ℝ))) = φ 1 := Subtype.ext (hmem.trans hφ1.symm)
    have hexp1 : Circle.exp (2 * Real.pi * (t : ℝ)) = 1 := φ.injective hφeq
    rcases (circle_exp_two_pi_eq_one_iff t).mp hexp1 with rfl | rfl
    · exact ht.1.ne rfl
    · exact ht.2.ne rfl
  have hc_inj_Ioo : InjOn c (Ioo (0 : I) 1) := by
    intro s hs t ht hst
    have hφeq : Circle.exp (2 * Real.pi * (s : ℝ)) = Circle.exp (2 * Real.pi * (t : ℝ)) :=
      φ.injective (Subtype.ext hst)
    have h1 := circleAngleUnit_exp_two_pi s.property.1 hs.2
    have h2 := circleAngleUnit_exp_two_pi t.property.1 ht.2
    exact Subtype.ext (h1.symm.trans ((congrArg circleAngleUnit hφeq).trans h2))
  have hangle_cont : ContinuousOn circleAngleUnit ({(1 : Circle)}ᶜ) := by
    intro z hz
    let g : I → Circle := fun u ↦ Circle.exp (2 * Real.pi * (u : ℝ))
    have hg_cl : IsClosedMap g :=
      (Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal)).isClosedMap
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    let u₀ : ℝ := circleAngleUnit z
    let K : Set I := {u : I | ε ≤ |(u : ℝ) - u₀|}
    have hK_cl : IsClosed K :=
      isClosed_le continuous_const ((continuous_subtypeVal.sub continuous_const).abs)
    let U : Set Circle := (g '' K)ᶜ
    have hU_open : IsOpen U := (hg_cl K hK_cl).isOpen_compl
    have hzU : z ∈ U := by
      rintro ⟨u, huK, hgu⟩
      by_cases hu1 : u = 1
      · subst hu1
        exact hz (hgu.symm.trans ((circle_exp_two_pi_eq_one_iff 1).mpr (Or.inr rfl)))
      · have hult : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 fun h ↦ hu1 (Subtype.ext h)
        have hueq : (u : ℝ) = u₀ := by
          dsimp only [u₀]; rw [← hgu]; exact (circleAngleUnit_exp_two_pi u.property.1 hult).symm
        have : ε ≤ |(u : ℝ) - u₀| := huK
        rw [hueq, sub_self, abs_zero] at this; linarith
    refine Filter.mem_of_superset (nhdsWithin_le_nhds (hU_open.mem_nhds hzU)) fun w hwU ↦ ?_
    change dist (circleAngleUnit w) u₀ < ε
    rw [Real.dist_eq]
    by_contra hge; push Not at hge
    exact hwU ⟨⟨circleAngleUnit w, circleAngleUnit_mem_I w⟩, hge,
      circle_exp_two_pi_mul_circleAngleUnit w⟩
  let u : I → ℝ := fun t ↦ circleAngleUnit (c t).1
  have hu_contOn : ContinuousOn u (Ioo (0 : I) 1) :=
    hangle_cont.comp (continuous_fst.comp hc_cont).continuousOn fun t ht ↦ hc_ne_seam t ht
  have hu_Ioo : ∀ t ∈ Ioo (0 : I) 1, u t ∈ Ioo (0 : ℝ) 1 :=
    fun t ht ↦ circleAngleUnit_mem_Ioo_of_ne_one (hc_ne_seam t ht)
  have hnear_one : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∃ V ∈ 𝓝 (1 : Circle),
        ∀ z ∈ V, z ≠ 1 → circleAngleUnit z < δ ∨ 1 - δ < circleAngleUnit z := by
    intro δ hδ hδ2
    let g : I → Circle := fun r ↦ Circle.exp (2 * Real.pi * (r : ℝ))
    have hg_cl : IsClosedMap g :=
      (Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal)).isClosedMap
    let K : Set I := {r : I | δ ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1 - δ}
    have hK_cl : IsClosed K :=
      (isClosed_le continuous_const continuous_subtypeVal).inter
        (isClosed_le continuous_subtypeVal continuous_const)
    have h1_notK : (1 : Circle) ∉ g '' K := by
      rintro ⟨r, ⟨hr1, hr2⟩, hgr⟩
      rcases (circle_exp_two_pi_eq_one_iff r).mp hgr with rfl | rfl
      · change δ ≤ (0 : ℝ) at hr1; linarith
      · change (1 : ℝ) ≤ 1 - δ at hr2; linarith
    refine ⟨(g '' K)ᶜ, (hg_cl K hK_cl).isOpen_compl.mem_nhds h1_notK, fun z hzV hzne ↦ ?_⟩
    by_contra hnot; push Not at hnot
    exact hzV ⟨⟨circleAngleUnit z, circleAngleUnit_mem_I z⟩, ⟨hnot.1, hnot.2⟩,
      circle_exp_two_pi_mul_circleAngleUnit z⟩
  have hex_a₀ : ∃ a₀ : I, (a₀ = 0 ∨ a₀ = 1) ∧
      Filter.Tendsto u (𝓝[Ioo (0 : I) 1] 0) (𝓝 (a₀ : ℝ)) := by
    obtain ⟨V₀, hV₀, hV₀_prop⟩ := hnear_one (1 / 4) (by norm_num) (by norm_num)
    have hc0_nhds : Filter.Tendsto (fun t ↦ (c t).1) (𝓝 (0 : I)) (𝓝 (1 : Circle)) := by
      have : (c 0).1 = 1 := congrArg Prod.fst hc0
      rw [← this]; exact (continuous_fst.comp hc_cont).continuousAt
    obtain ⟨η₀, hη₀_pos, hη₀_sub⟩ := Metric.mem_nhds_iff.mp (hc0_nhds hV₀)
    let η₁ : I :=
      ⟨min (η₀ / 2) (1 / 2), ⟨by positivity, le_trans (min_le_right _ _) (by norm_num)⟩⟩
    have hη₁_pos : (0 : I) < η₁ := by
      change (0 : ℝ) < min (η₀ / 2) (1 / 2); exact lt_min (half_pos hη₀_pos) (by norm_num)
    have hη₁_lt : η₁ < 1 := by
      change min (η₀ / 2) (1 / 2) < 1; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hsub₀ : u '' Ioo (0 : I) η₁ ⊆ Iio (1 / 4 : ℝ) ∪ Ioi (3 / 4 : ℝ) := by
      rintro _ ⟨t, ht, rfl⟩
      have htIoo : t ∈ Ioo (0 : I) 1 := ⟨ht.1, ht.2.trans hη₁_lt⟩
      have hdist : dist t (0 : I) < η₀ := by
        rw [Subtype.dist_eq, Real.dist_eq, show ((0 : I) : ℝ) = 0 from rfl, sub_zero,
          abs_of_nonneg t.property.1]
        exact lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (by linarith))
      exact (hV₀_prop (c t).1 (hη₀_sub hdist) (hc_ne_seam t htIoo)).imp id
        (by intro h; change 3 / 4 < u t; linarith)
    have hpre₀ : IsPreconnected (u '' Ioo (0 : I) η₁) :=
      (isPreconnected_Ioo (a := (0 : I)) (b := η₁)).image u
        (hu_contOn.mono fun t ht ↦ ⟨ht.1, ht.2.trans hη₁_lt⟩)
    rcases hpre₀.subset_or_subset isOpen_Iio isOpen_Ioi
        (disjoint_left.mpr fun x hx1 hx2 ↦ by simp only [mem_Iio, mem_Ioi] at hx1 hx2; linarith)
        hsub₀ with hleft | hright
    · refine ⟨0, Or.inl rfl, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
      let δ := min (ε / 2) (1 / 4)
      obtain ⟨V, hV, hV_prop⟩ := hnear_one δ (lt_min (half_pos hε) (by norm_num))
        (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
      obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp (hc0_nhds hV)
      filter_upwards [Filter.inter_mem
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : I) (lt_min hη_pos hη₁_pos)))
        self_mem_nhdsWithin] with t ⟨htball, htIoo⟩
      have ht_lt : (t : ℝ) < min η (η₁ : ℝ) := by
        simpa [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg t.property.1] using htball
      have htη : dist t (0 : I) < η := by
        rw [Subtype.dist_eq, Real.dist_eq, show ((0 : I) : ℝ) = 0 from rfl, sub_zero,
          abs_of_nonneg t.property.1]
        exact lt_of_lt_of_le ht_lt (min_le_left _ _)
      have hu_lt4 : u t < 1 / 4 :=
        hleft ⟨t, ⟨htIoo.1, show (t : ℝ) < η₁ from lt_of_lt_of_le ht_lt (min_le_right _ _)⟩, rfl⟩
      rcases hV_prop (c t).1 (hη_sub htη) (hc_ne_seam t htIoo) with huδ | hu1δ
      · rw [Real.dist_eq, show ((0 : I) : ℝ) = 0 from rfl, sub_zero,
          abs_of_pos (hu_Ioo t htIoo).1]
        exact lt_of_lt_of_le huδ (le_trans (min_le_left _ _) (by linarith))
      · have hδ4 : δ ≤ 1 / 4 := min_le_right _ _; linarith
    · refine ⟨1, Or.inr rfl, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
      let δ := min (ε / 2) (1 / 4)
      obtain ⟨V, hV, hV_prop⟩ := hnear_one δ (lt_min (half_pos hε) (by norm_num))
        (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
      obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp (hc0_nhds hV)
      filter_upwards [Filter.inter_mem
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : I) (lt_min hη_pos hη₁_pos)))
        self_mem_nhdsWithin] with t ⟨htball, htIoo⟩
      have ht_lt : (t : ℝ) < min η (η₁ : ℝ) := by
        simpa [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg t.property.1] using htball
      have htη : dist t (0 : I) < η := by
        rw [Subtype.dist_eq, Real.dist_eq, show ((0 : I) : ℝ) = 0 from rfl, sub_zero,
          abs_of_nonneg t.property.1]
        exact lt_of_lt_of_le ht_lt (min_le_left _ _)
      have hu_gt34 : 3 / 4 < u t :=
        hright ⟨t, ⟨htIoo.1, show (t : ℝ) < η₁ from lt_of_lt_of_le ht_lt (min_le_right _ _)⟩, rfl⟩
      rcases hV_prop (c t).1 (hη_sub htη) (hc_ne_seam t htIoo) with huδ | hu1δ
      · have hδ4 : δ ≤ 1 / 4 := min_le_right _ _; linarith
      · rw [Real.dist_eq, show ((1 : I) : ℝ) = 1 from rfl,
          abs_of_neg (sub_neg.mpr (hu_Ioo t htIoo).2)]
        have hδe : δ ≤ ε / 2 := min_le_left _ _; linarith
  have hex_a₁ : ∃ a₁ : I, (a₁ = 0 ∨ a₁ = 1) ∧
      Filter.Tendsto u (𝓝[Ioo (0 : I) 1] 1) (𝓝 (a₁ : ℝ)) := by
    obtain ⟨V₀, hV₀, hV₀_prop⟩ := hnear_one (1 / 4) (by norm_num) (by norm_num)
    have hc1_nhds : Filter.Tendsto (fun t ↦ (c t).1) (𝓝 (1 : I)) (𝓝 (1 : Circle)) := by
      have : (c 1).1 = 1 := congrArg Prod.fst hc1
      rw [← this]; exact (continuous_fst.comp hc_cont).continuousAt
    obtain ⟨η₀, hη₀_pos, hη₀_sub⟩ := Metric.mem_nhds_iff.mp (hc1_nhds hV₀)
    let η₁ : I := ⟨1 - min (η₀ / 2) (1 / 2),
      ⟨by linarith [min_le_right (η₀ / 2) (1 / 2)],
        by linarith [lt_min (half_pos hη₀_pos) (show (0 : ℝ) < 1 / 2 by norm_num)]⟩⟩
    have hη₁_pos : (0 : I) < η₁ := by
      change (0 : ℝ) < 1 - min (η₀ / 2) (1 / 2); linarith [min_le_right (η₀ / 2) (1 / 2)]
    have hη₁_lt : η₁ < 1 := by
      change 1 - min (η₀ / 2) (1 / 2) < 1
      linarith [lt_min (half_pos hη₀_pos) (show (0 : ℝ) < 1 / 2 by norm_num)]
    have hη₁_sub_pos : 0 < 1 - (η₁ : ℝ) := sub_pos.mpr (show (η₁ : ℝ) < 1 from hη₁_lt)
    have hsub₁ : u '' Ioo η₁ (1 : I) ⊆ Iio (1 / 4 : ℝ) ∪ Ioi (3 / 4 : ℝ) := by
      rintro _ ⟨t, ht, rfl⟩
      have htIoo : t ∈ Ioo (0 : I) 1 := ⟨hη₁_pos.trans ht.1, ht.2⟩
      have hdist : dist t (1 : I) < η₀ := by
        rw [Subtype.dist_eq, Real.dist_eq, show ((1 : I) : ℝ) = 1 from rfl,
          abs_of_neg (sub_neg.mpr (show (t : ℝ) < 1 from ht.2))]
        have h1 : (1 - min (η₀ / 2) (1 / 2) : ℝ) < t := ht.1
        linarith [min_le_left (η₀ / 2) (1 / 2)]
      exact (hV₀_prop (c t).1 (hη₀_sub hdist) (hc_ne_seam t htIoo)).imp id
        (by intro h; change 3 / 4 < u t; linarith)
    have hpre₁ : IsPreconnected (u '' Ioo η₁ (1 : I)) :=
      (isPreconnected_Ioo (a := η₁) (b := (1 : I))).image u
        (hu_contOn.mono fun t ht ↦ ⟨hη₁_pos.trans ht.1, ht.2⟩)
    rcases hpre₁.subset_or_subset isOpen_Iio isOpen_Ioi
        (disjoint_left.mpr fun x hx1 hx2 ↦ by simp only [mem_Iio, mem_Ioi] at hx1 hx2; linarith)
        hsub₁ with hleft | hright
    · refine ⟨0, Or.inl rfl, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
      let δ := min (ε / 2) (1 / 4)
      obtain ⟨V, hV, hV_prop⟩ := hnear_one δ (lt_min (half_pos hε) (by norm_num))
        (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
      obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp (hc1_nhds hV)
      filter_upwards [Filter.inter_mem
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : I) (lt_min hη_pos hη₁_sub_pos)))
        self_mem_nhdsWithin] with t ⟨htball, htIoo⟩
      have ht_lt1 : (t : ℝ) < 1 := htIoo.2
      have ht_lt : 1 - (t : ℝ) < min η (1 - (η₁ : ℝ)) := by
        have hb : |(t : ℝ) - 1| < min η (1 - (η₁ : ℝ)) := by
          simpa [mem_ball, Subtype.dist_eq, Real.dist_eq] using htball
        rw [abs_of_neg (sub_neg.mpr ht_lt1)] at hb; linarith
      have htη : dist t (1 : I) < η := by
        rw [Subtype.dist_eq, Real.dist_eq, show ((1 : I) : ℝ) = 1 from rfl,
          abs_of_neg (sub_neg.mpr ht_lt1)]
        exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
      have hu_lt4 : u t < 1 / 4 := hleft ⟨t, ⟨by
        change (η₁ : ℝ) < t; linarith [min_le_right η (1 - (η₁ : ℝ))], htIoo.2⟩, rfl⟩
      rcases hV_prop (c t).1 (hη_sub htη) (hc_ne_seam t htIoo) with huδ | hu1δ
      · rw [Real.dist_eq, show ((0 : I) : ℝ) = 0 from rfl, sub_zero,
          abs_of_pos (hu_Ioo t htIoo).1]
        exact lt_of_lt_of_le huδ (le_trans (min_le_left _ _) (by linarith))
      · have hδ4 : δ ≤ 1 / 4 := min_le_right _ _; linarith
    · refine ⟨1, Or.inr rfl, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
      let δ := min (ε / 2) (1 / 4)
      obtain ⟨V, hV, hV_prop⟩ := hnear_one δ (lt_min (half_pos hε) (by norm_num))
        (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
      obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp (hc1_nhds hV)
      filter_upwards [Filter.inter_mem
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : I) (lt_min hη_pos hη₁_sub_pos)))
        self_mem_nhdsWithin] with t ⟨htball, htIoo⟩
      have ht_lt1 : (t : ℝ) < 1 := htIoo.2
      have ht_lt : 1 - (t : ℝ) < min η (1 - (η₁ : ℝ)) := by
        have hb : |(t : ℝ) - 1| < min η (1 - (η₁ : ℝ)) := by
          simpa [mem_ball, Subtype.dist_eq, Real.dist_eq] using htball
        rw [abs_of_neg (sub_neg.mpr ht_lt1)] at hb; linarith
      have htη : dist t (1 : I) < η := by
        rw [Subtype.dist_eq, Real.dist_eq, show ((1 : I) : ℝ) = 1 from rfl,
          abs_of_neg (sub_neg.mpr ht_lt1)]
        exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
      have hu_gt34 : 3 / 4 < u t := hright ⟨t, ⟨by
        change (η₁ : ℝ) < t; linarith [min_le_right η (1 - (η₁ : ℝ))], htIoo.2⟩, rfl⟩
      rcases hV_prop (c t).1 (hη_sub htη) (hc_ne_seam t htIoo) with huδ | hu1δ
      · have hδ4 : δ ≤ 1 / 4 := min_le_right _ _; linarith
      · rw [Real.dist_eq, show ((1 : I) : ℝ) = 1 from rfl,
          abs_of_neg (sub_neg.mpr (hu_Ioo t htIoo).2)]
        have hδe : δ ≤ ε / 2 := min_le_left _ _; linarith
  obtain ⟨a₀, ha₀_01, ha₀_lim⟩ := hex_a₀
  obtain ⟨a₁, ha₁_01, ha₁_lim⟩ := hex_a₁
  classical
  let uFull : I → I := fun t ↦
    if t = 0 then a₀ else if t = 1 then a₁ else ⟨u t, circleAngleUnit_mem_I (c t).1⟩
  let γ : I → I × I := fun t ↦ (uFull t, (c t).2)
  have huFull_cont : Continuous uFull := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht0 : t = 0
    · subst ht0
      rw [ContinuousAt, tendsto_subtype_rng, show (uFull 0 : ℝ) = (a₀ : ℝ) by simp [uFull]]
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
        (Metric.tendsto_nhds.mp ha₀_lim ε hε)
      refine Metric.mem_nhds_iff.mpr ⟨min δ (1 / 2), lt_min hδ_pos (by norm_num), fun s hs ↦ ?_⟩
      by_cases hs0 : s = 0
      · subst hs0; simpa [uFull] using hε
      · have hs_lt1 : s < 1 := by
          have hs_lt : (s : ℝ) < min δ (1 / 2) := by
            simpa [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg s.property.1] using hs
          have : (s : ℝ) < 1 / 2 := lt_of_lt_of_le hs_lt (min_le_right δ (1 / 2))
          change (s : ℝ) < 1; linarith
        have hsIoo : s ∈ Ioo (0 : I) 1 := ⟨lt_of_le_of_ne s.property.1 (Ne.symm hs0), hs_lt1⟩
        change dist (uFull s : ℝ) (a₀ : ℝ) < ε
        rw [show (uFull s : ℝ) = u s by simp [uFull, hs0, hs_lt1.ne]]
        exact hδ ⟨Metric.ball_subset_ball (min_le_left _ _) hs, hsIoo⟩
    · by_cases ht1 : t = 1
      · subst ht1
        rw [ContinuousAt, tendsto_subtype_rng, show (uFull 1 : ℝ) = (a₁ : ℝ) by simp [uFull]]
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
          (Metric.tendsto_nhds.mp ha₁_lim ε hε)
        refine Metric.mem_nhds_iff.mpr ⟨min δ (1 / 2), lt_min hδ_pos (by norm_num), fun s hs ↦ ?_⟩
        by_cases hs1 : s = 1
        · subst hs1; simpa [uFull] using hε
        · have hs_gt0 : (0 : I) < s := by
            have hlt' : |(s : ℝ) - 1| < 1 / 2 := lt_of_lt_of_le (by
              simpa [mem_ball, Subtype.dist_eq, Real.dist_eq] using hs) (min_le_right δ (1 / 2))
            rw [abs_of_nonpos (sub_nonpos.mpr s.property.2)] at hlt'
            change (0 : ℝ) < s; linarith
          have hsIoo : s ∈ Ioo (0 : I) 1 := ⟨hs_gt0, lt_of_le_of_ne s.property.2 hs1⟩
          change dist (uFull s : ℝ) (a₁ : ℝ) < ε
          rw [show (uFull s : ℝ) = u s by simp [uFull, hs_gt0.ne', hs1]]
          exact hδ ⟨Metric.ball_subset_ball (min_le_left _ _) hs, hsIoo⟩
      · have htIoo : t ∈ Ioo (0 : I) 1 :=
          ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩
        rw [ContinuousAt, tendsto_subtype_rng]
        have heq_nhds : (fun s ↦ (uFull s : ℝ)) =ᶠ[𝓝 t] u := by
          filter_upwards [isOpen_Ioo.mem_nhds htIoo] with s hs
          simp [uFull, hs.1.ne', hs.2.ne]
        rw [Filter.tendsto_congr' heq_nhds, show (uFull t : ℝ) = u t by simp [uFull, ht0, ht1]]
        exact hu_contOn.continuousAt (isOpen_Ioo.mem_nhds htIoo)
  have hγ_cont : Continuous γ := huFull_cont.prodMk (continuous_snd.comp hc_cont)
  have hγ_quot : ∀ t : I, annulusQuotMap (γ t) = c t := by
    intro t
    by_cases ht0 : t = 0
    · subst ht0; refine Prod.ext ?_ rfl
      rw [annulusQuotMap_apply]
      dsimp only [γ, uFull]
      simp only [↓reduceIte, hc0]; exact (circle_exp_two_pi_eq_one_iff a₀).mpr ha₀_01
    · by_cases ht1 : t = 1
      · subst ht1; refine Prod.ext ?_ rfl
        rw [annulusQuotMap_apply]
        dsimp only [γ, uFull]
        simp only [ht0, ↓reduceIte, hc1]; exact (circle_exp_two_pi_eq_one_iff a₁).mpr ha₁_01
      · refine Prod.ext ?_ rfl
        rw [annulusQuotMap_apply]
        dsimp only [γ]
        rw [show (uFull t : ℝ) = circleAngleUnit (c t).1 by simp [uFull, ht0, ht1, u],
          circle_exp_two_pi_mul_circleAngleUnit]
  have ha₀_ne_a₁ : a₀ ≠ a₁ := by
    intro heq
    have hγ01 : γ 0 = γ 1 := Prod.ext (by simp [γ, uFull, heq]) (by simp [γ, hc0, hc1])
    let expI : I → Circle := fun t ↦ Circle.exp (2 * Real.pi * (t : ℝ))
    have hexpI_cont : Continuous expI :=
      Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal)
    have hexpI_quot : Topology.IsQuotientMap expI :=
      hexpI_cont.isClosedMap.isQuotientMap hexpI_cont
        fun z ↦ ⟨⟨circleAngleUnit z, circleAngleUnit_mem_I z⟩,
          circle_exp_two_pi_mul_circleAngleUnit z⟩
    let γCirc : Circle → I × I := fun z ↦ γ ⟨circleAngleUnit z, circleAngleUnit_mem_I z⟩
    have hγCirc_comp : γCirc ∘ expI = γ := by
      funext t
      by_cases ht1 : t = 1
      · subst ht1
        have h1 : expI 1 = 1 := (circle_exp_two_pi_eq_one_iff 1).mpr (Or.inr rfl)
        dsimp only [Function.comp_apply, γCirc]
        rw [h1, show (⟨circleAngleUnit 1, circleAngleUnit_mem_I 1⟩ : I) = 0 from
          Subtype.ext (by simp [circleAngleUnit]), hγ01]
      · have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 fun h ↦ ht1 (Subtype.ext h)
        dsimp only [Function.comp_apply, γCirc]
        rw [show (⟨circleAngleUnit (expI t), circleAngleUnit_mem_I (expI t)⟩ : I) = t from
          Subtype.ext (circleAngleUnit_exp_two_pi t.property.1 hlt)]
    have hγCirc_cont : Continuous γCirc :=
      hexpI_quot.continuous_iff.mpr (hγCirc_comp.symm ▸ hγ_cont)
    have hγCirc_quot : ∀ z : Circle, annulusQuotMap (γCirc z) = (φ z : Circle × I) := by
      intro z; dsimp only [γCirc]; rw [hγ_quot]; dsimp only [c]
      rw [circle_exp_two_pi_mul_circleAngleUnit z]
    let Hfun : I × J → Circle × I := fun ⟨s, x⟩ ↦
      let p := γCirc (φ.symm x)
      annulusQuotMap (⟨(1 - (s : ℝ)) * (p.1 : ℝ),
          ⟨mul_nonneg (sub_nonneg.mpr s.property.2) p.1.property.1,
            by nlinarith [s.property.1, s.property.2, p.1.property.1, p.1.property.2]⟩⟩,
        ⟨(1 - (s : ℝ)) * (p.2 : ℝ),
          ⟨mul_nonneg (sub_nonneg.mpr s.property.2) p.2.property.1,
            by nlinarith [s.property.1, s.property.2, p.2.property.1, p.2.property.2]⟩⟩)
    have hH_cont : Continuous Hfun := by
      refine continuous_annulusQuotMap.comp (Continuous.prodMk ?_ ?_)
      · refine Continuous.subtype_mk ?_ _
        exact (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
          (continuous_subtypeVal.comp (continuous_fst.comp
            (hγCirc_cont.comp (φ.symm.continuous.comp continuous_snd))))
      · refine Continuous.subtype_mk ?_ _
        exact (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
          (continuous_subtypeVal.comp (continuous_snd.comp
            (hγCirc_cont.comp (φ.symm.continuous.comp continuous_snd))))
    refine hJess.2 ⟨annulusQuotMap (0, 0), ⟨{
      toFun := Hfun
      continuous_toFun := hH_cont
      map_zero_left := fun x ↦ by
        dsimp only [Hfun]
        have hp : (⟨(1 - ((0 : I) : ℝ)) * ((γCirc (φ.symm x)).1 : ℝ),
              ⟨mul_nonneg (sub_nonneg.mpr (0 : I).property.2) (γCirc (φ.symm x)).1.property.1,
                by nlinarith [(0 : I).property.1, (0 : I).property.2,
                  (γCirc (φ.symm x)).1.property.1, (γCirc (φ.symm x)).1.property.2]⟩⟩,
            ⟨(1 - ((0 : I) : ℝ)) * ((γCirc (φ.symm x)).2 : ℝ),
              ⟨mul_nonneg (sub_nonneg.mpr (0 : I).property.2) (γCirc (φ.symm x)).2.property.1,
                by nlinarith [(0 : I).property.1, (0 : I).property.2,
                  (γCirc (φ.symm x)).2.property.1, (γCirc (φ.symm x)).2.property.2]⟩⟩) =
                      γCirc (φ.symm x) :=
          Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
        rw [hp, hγCirc_quot, φ.apply_symm_apply]; rfl
      map_one_left := fun x ↦ by
        dsimp only [Hfun]
        congr 1; exact Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }⟩⟩
  have hex_orient : ∃ α : I → I × I,
      Continuous α ∧ Injective α ∧ α 0 = (0, s₀) ∧ α 1 = (1, s₀) ∧
      α '' Ioo (0 : I) 1 ⊆ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1 ∧
      annulusQuotMap '' range α = J := by
    have hγ_inj : Injective γ := by
      intro s t hst
      by_cases hs0 : s = 0
      · subst hs0
        by_cases ht0 : t = 0
        · exact ht0.symm
        · by_cases ht1 : t = 1
          · subst ht1
            exact (ha₀_ne_a₁ (by simpa [γ, uFull] using congrArg Prod.fst hst)).elim
          · have htIoo : t ∈ Ioo (0 : I) 1 := ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
              lt_of_le_of_ne t.property.2 ht1⟩
            have hq : annulusQuotMap (γ 0) = annulusQuotMap (γ t) := congrArg annulusQuotMap hst
            rw [hγ_quot, hγ_quot, hc0] at hq
            exact (hc_ne_seam t htIoo (congrArg Prod.fst hq).symm).elim
      · by_cases hs1 : s = 1
        · subst hs1
          by_cases ht0 : t = 0
          · subst ht0
            exact (ha₀_ne_a₁.symm (by simpa [γ, uFull] using congrArg Prod.fst hst)).elim
          · by_cases ht1 : t = 1
            · exact ht1.symm
            · have htIoo : t ∈ Ioo (0 : I) 1 := ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
                lt_of_le_of_ne t.property.2 ht1⟩
              have hq : annulusQuotMap (γ 1) = annulusQuotMap (γ t) := congrArg annulusQuotMap hst
              rw [hγ_quot, hγ_quot, hc1] at hq
              exact (hc_ne_seam t htIoo (congrArg Prod.fst hq).symm).elim
        · have hsIoo : s ∈ Ioo (0 : I) 1 := ⟨lt_of_le_of_ne s.property.1 (Ne.symm hs0),
            lt_of_le_of_ne s.property.2 hs1⟩
          by_cases ht0 : t = 0
          · subst ht0
            have hq : annulusQuotMap (γ s) = annulusQuotMap (γ 0) := congrArg annulusQuotMap hst
            rw [hγ_quot, hγ_quot, hc0] at hq
            exact (hc_ne_seam s hsIoo (congrArg Prod.fst hq)).elim
          · by_cases ht1 : t = 1
            · subst ht1
              have hq : annulusQuotMap (γ s) = annulusQuotMap (γ 1) := congrArg annulusQuotMap hst
              rw [hγ_quot, hγ_quot, hc1] at hq
              exact (hc_ne_seam s hsIoo (congrArg Prod.fst hq)).elim
            · have htIoo : t ∈ Ioo (0 : I) 1 := ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
                lt_of_le_of_ne t.property.2 ht1⟩
              exact hc_inj_Ioo hsIoo htIoo (by rw [← hγ_quot, ← hγ_quot, hst])
    have hγ_int : γ '' Ioo (0 : I) 1 ⊆ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1 := by
      rintro _ ⟨t, ht, rfl⟩
      have h1 : (uFull t : ℝ) = u t := by simp [uFull, ht.1.ne', ht.2.ne]
      have h2 := hu_Ioo t ht
      exact ⟨⟨by change (0 : ℝ) < uFull t; rw [h1]; exact h2.1,
        by change (uFull t : ℝ) < 1; rw [h1]; exact h2.2⟩, (hJint (φ _).property).2⟩
    have hγ_img : annulusQuotMap '' range γ = J := by
      rw [← range_comp, show annulusQuotMap ∘ γ = c from funext hγ_quot]
      ext p; simp only [mem_range, c]
      refine ⟨by rintro ⟨t, rfl⟩; exact (φ _).property, fun hp ↦ ?_⟩
      let z := φ.symm ⟨p, hp⟩
      refine ⟨⟨circleAngleUnit z, circleAngleUnit_mem_I z⟩, ?_⟩
      rw [circle_exp_two_pi_mul_circleAngleUnit z]
      exact congrArg Subtype.val (φ.apply_symm_apply ⟨p, hp⟩)
    rcases ha₀_01 with rfl | rfl <;> rcases ha₁_01 with rfl | rfl
    · exact (ha₀_ne_a₁ rfl).elim
    · exact ⟨γ, hγ_cont, hγ_inj,
        Prod.ext (by simp [γ, uFull]) (by simpa [γ] using congrArg Prod.snd hc0),
        Prod.ext (by simp [γ, uFull]) (by simpa [γ] using congrArg Prod.snd hc1), hγ_int, hγ_img⟩
    · let α : I → I × I := fun t ↦ γ (unitInterval.symm t)
      refine ⟨α, hγ_cont.comp unitInterval.continuous_symm,
        hγ_inj.comp (Function.Involutive.injective unitInterval.symm_symm),
        by simp [α, γ, uFull, hc1], by simp [α, γ, uFull, hc0], ?_, ?_⟩
      · rintro _ ⟨t, ht, rfl⟩
        have ht0 : (0 : ℝ) < t := ht.1
        have ht1 : (t : ℝ) < 1 := ht.2
        exact hγ_int ⟨unitInterval.symm t, ⟨by change (0 : ℝ) < 1 - t; linarith,
          by change 1 - (t : ℝ) < 1; linarith⟩, rfl⟩
      · have hrange : range α = range γ := by
          ext x; exact ⟨by rintro ⟨t, rfl⟩; exact ⟨unitInterval.symm t, rfl⟩,
            by rintro ⟨t, rfl⟩; exact ⟨unitInterval.symm t, by simp [α]⟩⟩
        rw [hrange, hγ_img]
    · exact (ha₀_ne_a₁ rfl).elim
  obtain ⟨α, hαc, hαi, hα0, hα1, hαint, hαimg⟩ := hex_orient
  let β : I → I × I := fun t ↦ (t, s₀)
  obtain ⟨Φ, hΦ_fix, hΦ_fin⟩ :=
    exists_ambientIsotopy_annulus_of_crosscut hαc hαi
      (continuous_id.prodMk continuous_const) (fun _ _ h ↦ congrArg Prod.fst h)
      hα0 hα1 rfl rfl hαint
      (by rintro _ ⟨t, ht, rfl⟩; exact ⟨ht, hs₀_Ioo⟩)
  refine ⟨Φ, hΦ_fix, ?_⟩
  rw [← hαimg, image_image, ← range_comp,
    show (fun x ↦ Φ.finalHomeomorph (annulusQuotMap x)) ∘ α = fun t ↦ annulusQuotMap (β t) from
      funext hΦ_fin]
  ext ⟨z, s⟩
  simp only [mem_range, mem_prod, mem_univ, mem_singleton_iff, true_and, β, annulusQuotMap,
    Prod.mk.injEq]
  exact ⟨by rintro ⟨t, -, rfl⟩; rfl,
    fun hs ↦ ⟨⟨circleAngleUnit z, circleAngleUnit_mem_I z⟩,
      circle_exp_two_pi_mul_circleAngleUnit z, hs.symm⟩⟩

end SingleSeamCrossing

end TauCeti
