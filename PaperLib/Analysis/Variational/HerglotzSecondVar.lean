/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.Herglotz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Second Variation of the Herglotz Action

Second-order variational theory for the contact / Herglotz action functional on `[a, b] ⊆ ℝ`
(`a < b`) in a real Hilbert space `E`, building on `PaperLib.Analysis.Variational.Herglotz`:
coordinate-free bilinear forms `P_L`, `Q_L`, `R_{0, L}` (with `ContDiff` regularity and symmetry
of `P_L`), the secondary quadratic Lagrangian `Ω_L`, the second parameter derivative ODE for `C²`
Herglotz action families, exact second variation along Herglotz Euler–Lagrange extremals, and
conservative reduction when `L` is independent of `S`.

## Main declarations

* `Variational.herglotzP`, `Variational.herglotzQ`, `Variational.herglotzR0`,
  `Variational.contDiff_herglotzP`, `Variational.herglotzP_symm`, `Variational.contDiff_herglotzQ`,
  `Variational.contDiff_herglotzR0`: coordinate-free bilinear forms of the Herglotz second
  variation and their regularity/symmetry under standard Lean axioms.
* `Variational.herglotzSecondaryLagrangian`, `Variational.herglotzSecondVar`: secondary quadratic
  Lagrangian `Ω_L` and Herglotz second variation `δ²H`.
* `Variational.hasDerivAt_deriv_herglotzAction_param`, `Variational.herglotzSecondVar_eq_integral`,
  `Variational.exists_herglotzSecondVar_eq_integral`: second parameter derivative ODE and exact
  second variation along Herglotz Euler–Lagrange extremals.
* `Variational.herglotzSecondVar_of_indep_S`: conservative reduction of the second variation when
  `L` does not depend on `S`.

## References

* Joseph Ryan, *When action is not least for systems with action-dependent Lagrangians*,
  arXiv:2205.10318 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped ContDiff Gradient Interval InnerProductSpace Topology

namespace Variational

/-! ### Private Calculus & Integral Helpers -/

section Helpers

private lemma integral_congr_Icc₂ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {f g : ℝ → F} (hab : a ≤ b) (h : ∀ t ∈ Icc a b, f t = g t) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr (uIcc_of_le hab ▸ h)

private lemma derivWithin_Icc_eq_of_subset₂ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b a' b' : ℝ} (ha'b' : a' < b') (ha : a ≤ a') (hb : b' ≤ b) {u : ℝ → F}
    (hu : DifferentiableOn ℝ u (Icc a b)) {t : ℝ} (ht : t ∈ Icc a' b') :
    derivWithin u (Icc a' b') t = derivWithin u (Icc a b) t :=
  ((hu t (Icc_subset_Icc ha hb ht)).hasDerivWithinAt.mono (Icc_subset_Icc ha hb)).derivWithin
    (uniqueDiffOn_Icc ha'b' t ht)

private lemma hasDerivWithinAt_primitive_Icc₂ {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {a b : ℝ} {f : ℝ → F} (hf : ContinuousOn f (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ ∫ s in a..x, f s) (f t) (Icc a b) t :=
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

private lemma continuousOn_jet4_Icc₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {x : ℝ → E} {S₀ : ℝ → ℝ} (hx : ContDiffOn ℝ 1 x (Icc a b))
    (hS₀ : ContinuousOn S₀ (Icc a b)) :
    ContinuousOn (fun t ↦ (t, x t, derivWithin x (Icc a b) t, S₀ t)) (Icc a b) :=
  continuousOn_id.prodMk (hx.continuousOn.prodMk
    ((hx.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).prodMk hS₀))

private lemma fderiv_L_triple_normed₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 1 L) (t : ℝ) (q v : E) (s : ℝ)
    (δq δv : E) (δs : ℝ) :
    fderiv ℝ (fun p : E × E × ℝ ↦ L (t, p.1, p.2.1, p.2.2)) (q, v, s) (δq, δv, δs) =
      fderiv ℝ (fun q' ↦ L (t, q', v, s)) q δq + fderiv ℝ (fun v' ↦ L (t, q, v', s)) v δv +
        herglotzDerivS L (t, q, v, s) * δs := by
  have hd : DifferentiableAt ℝ (fun p : E × E × ℝ ↦ L (t, p.1, p.2.1, p.2.2)) (q, v, s) :=
    (hL.differentiable one_ne_zero (t, q, v, s)).comp (q, v, s)
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have hd₂ : DifferentiableAt ℝ (fun y : E × ℝ ↦ L (t, q, y.1, y.2)) (v, s) :=
    hd.comp (v, s) (hasFDerivAt_prodMk_right q (v, s)).differentiableAt
  rw [TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hd (δq, δv, δs),
    TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hd₂ (δv, δs),
    show fderiv ℝ (fun s' ↦ L (t, q, v, s')) s δs = herglotzDerivS L (t, q, v, s) * δs by
      rw [herglotzDerivS_def, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm], add_assoc]

private lemma continuousOn_of_hasDerivAt_param₂ {a b δ c₀ c₁ : ℝ} {S : ℝ → ℝ → ℝ}
    (hc : Icc c₀ c₁ ⊆ Ioo (-δ) δ) (h0 : c₀ ≤ 0 ∧ 0 ≤ c₁) (hS0 : ContinuousOn (S 0) (Icc a b))
    (hS_diff : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b, DifferentiableAt ℝ (fun r ↦ S r t) ε)
    (hS'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ S r p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ S p.1 p.2) (Icc c₀ c₁ ×ˢ Icc a b) := by
  have hc0c1 : c₀ ≤ c₁ := h0.1.trans h0.2
  let g : ↥(Icc c₀ c₁ ×ˢ Icc a b) → ℝ → ℝ := fun q r ↦
    deriv (fun u ↦ S u q.val.2) (projIcc c₀ c₁ hc0c1 r)
  have hg_cont : Continuous g.uncurry := hS'_cont.comp_continuous
    ((continuous_subtypeVal.comp ((continuous_projIcc (h := hc0c1)).comp continuous_snd)).prodMk
      (continuous_snd.comp (continuous_subtypeVal.comp continuous_fst)))
    fun p ↦ ⟨hc (projIcc c₀ c₁ hc0c1 p.2).property, p.1.property.2⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((hS0.comp_continuous (continuous_snd.comp continuous_subtypeVal) fun q ↦ q.property.2).add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (a₀ := (0 : ℝ)) hg_cont (continuous_fst.comp continuous_subtypeVal))).congr fun q ↦ ?_
  have hcongr : (∫ r in (0 : ℝ)..q.val.1, g q r) =
      ∫ r in (0 : ℝ)..q.val.1, deriv (fun u ↦ S u q.val.2) r :=
    intervalIntegral.integral_congr fun r hr ↦ by
      simp only [g, projIcc_of_mem hc0c1 (uIcc_subset_Icc h0 q.property.1 hr)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := q.val.1)
    (f := fun u ↦ S u q.val.2)
    (fun r hr ↦ (hS_diff r (hc
        (uIcc_subset_Icc h0 q.property.1 hr)) q.val.2 q.property.2).hasDerivAt)
    ((hS'_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨hc (uIcc_subset_Icc h0 q.property.1 hr), q.property.2⟩).intervalIntegrable)
  change S 0 q.val.2 + ∫ r in (0 : ℝ)..q.val.1, g q r = S q.val.1 q.val.2
  rw [hcongr, hftc]; ring

private lemma continuousOn_jet4_param₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c₀ c₁ : ℝ} (hab : a < b) {x y : ℝ → E} {S : ℝ → ℝ → ℝ}
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b))
    (hS_p : ContinuousOn (fun p : ℝ × ℝ ↦ S p.1 p.2) (Icc c₀ c₁ ×ˢ Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, x p.2 + p.1 • y p.2,
      derivWithin x (Icc a b) p.2 + p.1 • derivWithin y (Icc a b) p.2, S p.1 p.2))
      (Icc c₀ c₁ ×ˢ Icc a b) := by
  have hu := uniqueDiffOn_Icc hab
  have hsnd : MapsTo Prod.snd (Icc c₀ c₁ ×ˢ Icc a b) (Icc a b) := fun _ h ↦ h.2
  exact continuousOn_snd.prodMk (((hx.continuousOn.comp continuousOn_snd hsnd).add
    (continuousOn_fst.smul (hy.continuousOn.comp continuousOn_snd hsnd))).prodMk
    (((hx.continuousOn_derivWithin hu le_rfl).comp continuousOn_snd hsnd).add
      (continuousOn_fst.smul ((hy.continuousOn_derivWithin hu le_rfl).comp
        continuousOn_snd hsnd)) |>.prodMk hS_p))

private lemma hasDerivAt_integral_Icc_param₂ {a b c₀ c₁ ε₀ t : ℝ} (ht : t ∈ Icc a b)
    (hc_nhds : Icc c₀ c₁ ∈ 𝓝 ε₀) {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn F.uncurry (Icc c₀ c₁ ×ˢ Icc a b))
    (hF'_cont : ContinuousOn F'.uncurry (Icc c₀ c₁ ×ˢ Icc a b))
    (hderiv : ∀ τ ∈ Ioc a t, ∀ ε ∈ Icc c₀ c₁, HasDerivAt (fun r ↦ F r τ) (F' ε τ) ε) :
    HasDerivAt (fun ε ↦ ∫ τ in a..t, F ε τ) (∫ τ in a..t, F' ε₀ τ) ε₀ := by
  have hε₀ : ε₀ ∈ Icc c₀ c₁ := mem_of_mem_nhds hc_nhds
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF'_cont.norm
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := ε₀)
    (s := Icc c₀ c₁) (bound := fun _ ↦ M) hc_nhds
    (Filter.eventually_of_mem hc_nhds fun ε hε ↦ by
      have hFc : ContinuousOn (F ε) (Icc a t) := hF_cont.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨hε, hsub hτ⟩
      simpa only [uIoc_of_le ht.1] using
        (hFc.intervalIntegrable_of_Icc ht.1).1.aestronglyMeasurable)
    ((hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hτ ↦ ⟨hε₀, hsub hτ⟩).intervalIntegrable_of_Icc ht.1)
    (by
      have hF'c : ContinuousOn (fun τ ↦ F'.uncurry (ε₀, τ)) (Icc a t) := hF'_cont.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨hε₀, hsub hτ⟩
      simpa only [uIoc_of_le ht.1] using
        (hF'c.intervalIntegrable_of_Icc ht.1).1.aestronglyMeasurable)
    (Eventually.of_forall fun τ hτ ε hε ↦ hM (mem_image_of_mem (fun w : ℝ × ℝ ↦ ‖F'.uncurry w‖)
      (mk_mem_prod hε (hsub (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hτ))))))
    intervalIntegrable_const
    (Eventually.of_forall fun τ hτ ε hε ↦ hderiv τ (uIoc_of_le ht.1 ▸ hτ) ε hε)).2

end Helpers

/-! ### 1. Second-Variation Bilinear Forms and Secondary Lagrangian -/

section SecondVariationP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Velocity-velocity Hessian bilinear form `P_L(z) := D²_{vv} L(z)`. -/
def herglotzP (L : ℝ × E × E × ℝ → ℝ) (z : ℝ × E × E × ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (fun v' ↦ L (z.1, z.2.1, v', z.2.2.2))) z.2.2.1

/-- Definitional unfolding of `Variational.herglotzP`. -/
theorem herglotzP_def (L : ℝ × E × E × ℝ → ℝ) (z : ℝ × E × E × ℝ) :
    herglotzP L z = fderiv ℝ (fderiv ℝ (fun v' ↦ L (z.1, z.2.1, v', z.2.2.2))) z.2.2.1 := by rfl

@[simp, grind =] theorem herglotzP_zero (z : ℝ × E × E × ℝ) :
    herglotzP (0 : ℝ × E × E × ℝ → ℝ) z = 0 := by ext u w; simp [herglotzP_def]

private lemma contDiff_fderiv2_slice {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {m : ℕ∞} {φ : A → B → ℝ}
    (hφ : ContDiff ℝ (m + 2) (Function.uncurry φ)) {g : A → B} (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (fun a ↦ fderiv ℝ (fderiv ℝ (φ a)) (g a)) := by
  have hm : ((m : WithTop ℕ∞) + 1) + 1 ≤ (m : WithTop ℕ∞) + 2 := by rw [add_assoc]; rfl
  have hψ : ContDiff ℝ (m + 2) (Function.uncurry fun (p : A × B) (v : B) ↦ φ p.1 v) :=
    hφ.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have h1 : ContDiff ℝ (m + 1) (Function.uncurry fun (a : A) (v : B) ↦ fderiv ℝ (φ a) v) :=
    hψ.fderiv contDiff_snd hm
  exact h1.fderiv hg le_rfl

/-- `C^m` regularity of `Variational.herglotzP` for a `C^(m + 2)` Lagrangian `L`. -/
theorem contDiff_herglotzP {m : ℕ∞} {L : ℝ × E × E × ℝ → ℝ}
    (hL : ContDiff ℝ (m + 2) L) : ContDiff ℝ m (herglotzP L) :=
  contDiff_fderiv2_slice (φ := fun (z : ℝ × E × E × ℝ) (v' : E) ↦ L (z.1, z.2.1, v', z.2.2.2))
    (hL.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk
      (contDiff_snd.prodMk contDiff_fst.snd.snd.snd))))
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))

/-- Symmetry of the velocity-velocity Hessian `Variational.herglotzP` for a `C²` Lagrangian `L`. -/
theorem herglotzP_symm {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 2 L)
    (z : ℝ × E × E × ℝ) (w₁ w₂ : E) : herglotzP L z w₁ w₂ = herglotzP L z w₂ w₁ := by
  have hφ : ContDiff ℝ 2 (fun v' ↦ L (z.1, z.2.1, v', z.2.2.2)) :=
    hL.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)))
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq w₁ w₂

end SecondVariationP

section SecondVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Mixed position-velocity bilinear form `Q_L(z)` in the Herglotz second variation. -/
def herglotzQ (L : ℝ × E × E × ℝ → ℝ) (z : ℝ × E × E × ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (fderiv ℝ (fderiv ℝ (fun p : E × E ↦ L (z.1, p.1, p.2, z.2.2.2)))
    (z.2.1, z.2.2.1)).bilinearComp (inl ℝ E E) (inr ℝ E E) +
  (innerSL ℝ (herglotzGradV L z)).smulRight
    (fderiv ℝ (fun v' ↦ herglotzDerivS L (z.1, z.2.1, v', z.2.2.2)) z.2.2.1)

/-- Definitional unfolding of `Variational.herglotzQ`. -/
theorem herglotzQ_def (L : ℝ × E × E × ℝ → ℝ) (z : ℝ × E × E × ℝ) :
    herglotzQ L z = (fderiv ℝ (fderiv ℝ (fun p : E × E ↦ L (z.1, p.1, p.2, z.2.2.2)))
      (z.2.1, z.2.2.1)).bilinearComp (inl ℝ E E) (inr ℝ E E) +
      (innerSL ℝ (herglotzGradV L z)).smulRight
        (fderiv ℝ (fun v' ↦ herglotzDerivS L (z.1, z.2.1, v', z.2.2.2)) z.2.2.1) := by rfl

@[simp, grind =] theorem herglotzQ_zero (z : ℝ × E × E × ℝ) :
    herglotzQ (0 : ℝ × E × E × ℝ → ℝ) z = 0 := by ext u w; simp [herglotzQ_def]

/-- Position-position bilinear form `R_{0,L}(z)` in the Herglotz second variation. -/
def herglotzR0 (L : ℝ × E × E × ℝ → ℝ) (z : ℝ × E × E × ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  let gv := innerSL ℝ (herglotzGradV L z)
  let dqB := fderiv ℝ (fun q' ↦ herglotzDerivS L (z.1, q', z.2.2.1, z.2.2.2)) z.2.1
  let dSS := deriv (fun s' ↦ herglotzDerivS L (z.1, z.2.1, z.2.2.1, s')) z.2.2.2
  fderiv ℝ (fderiv ℝ (fun q' ↦ L (z.1, q', z.2.2.1, z.2.2.2))) z.2.1 +
    gv.smulRight dqB + dqB.smulRight gv + dSS • (gv.smulRight gv)

/-- Definitional unfolding of `Variational.herglotzR0`. -/
theorem herglotzR0_def (L : ℝ × E × E × ℝ → ℝ) (z : ℝ × E × E × ℝ) :
    herglotzR0 L z =
      let gv := innerSL ℝ (herglotzGradV L z)
      let dqB := fderiv ℝ (fun q' ↦ herglotzDerivS L (z.1, q', z.2.2.1, z.2.2.2)) z.2.1
      let dSS := deriv (fun s' ↦ herglotzDerivS L (z.1, z.2.1, z.2.2.1, s')) z.2.2.2
      fderiv ℝ (fderiv ℝ (fun q' ↦ L (z.1, q', z.2.2.1, z.2.2.2))) z.2.1 +
        gv.smulRight dqB + dqB.smulRight gv + dSS • (gv.smulRight gv) := by rfl

@[simp, grind =] theorem herglotzR0_zero (z : ℝ × E × E × ℝ) :
    herglotzR0 (0 : ℝ × E × E × ℝ → ℝ) z = 0 := by
  ext u w; simp only [herglotzR0_def, add_apply, smul_apply, smulRight_apply, innerSL_apply_apply,
    herglotzGradV_zero, inner_zero_left, zero_mul, smul_eq_mul, mul_zero, add_zero]; simp

/-- Secondary quadratic Lagrangian `Ω_L(z; u, w) = P_L(w, w) + 2 Q_L(u, w) + R_{0,L}(u, u)`. -/
def herglotzSecondaryLagrangian (L : ℝ × E × E × ℝ → ℝ) (z : ℝ × E × E × ℝ) (u w : E) : ℝ :=
  herglotzP L z w w + 2 * herglotzQ L z u w + herglotzR0 L z u u

/-- Definitional unfolding of `Variational.herglotzSecondaryLagrangian`. -/
theorem herglotzSecondaryLagrangian_def (L : ℝ × E × E × ℝ → ℝ) (z : ℝ × E × E × ℝ) (u w : E) :
    herglotzSecondaryLagrangian L z u w =
      herglotzP L z w w + 2 * herglotzQ L z u w + herglotzR0 L z u u := by rfl

@[simp, grind =] theorem herglotzSecondaryLagrangian_zero_left (z : ℝ × E × E × ℝ) (u w : E) :
    herglotzSecondaryLagrangian (0 : ℝ × E × E × ℝ → ℝ) z u w = 0 := by
  simp [herglotzSecondaryLagrangian_def]

@[simp, grind =] theorem herglotzSecondaryLagrangian_zero_dir (L : ℝ × E × E × ℝ → ℝ)
    (z : ℝ × E × E × ℝ) : herglotzSecondaryLagrangian L z 0 0 = 0 := by
  simp [herglotzSecondaryLagrangian_def]

/-- **Second variation of the Herglotz action** along `(x, S₀)` in direction `y` on `[a, b]`. -/
def herglotzSecondVar (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E)
    (a b : ℝ) : ℝ :=
  Real.exp (∫ s in a..b, herglotzDerivS L (s, x s, derivWithin x (Icc a b) s, S₀ s)) *
    ∫ τ in a..b, herglotzSecondaryLagrangian L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)
      (y τ) (derivWithin y (Icc a b) τ) *
      Real.exp (-(∫ s in a..τ, herglotzDerivS L (s, x s, derivWithin x (Icc a b) s, S₀ s)))

/-- Definitional unfolding of `Variational.herglotzSecondVar`. -/
theorem herglotzSecondVar_def (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E)
    (a b : ℝ) :
    herglotzSecondVar L x S₀ y a b =
      Real.exp (∫ s in a..b, herglotzDerivS L (s, x s, derivWithin x (Icc a b) s, S₀ s)) *
        ∫ τ in a..b, herglotzSecondaryLagrangian L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)
          (y τ) (derivWithin y (Icc a b) τ) *
          Real.exp (-(∫ s in a..τ, herglotzDerivS L (s, x s, derivWithin x (Icc a b) s, S₀ s))) :=
  by rfl

@[simp, grind =] theorem herglotzSecondVar_same (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E)
    (S₀ : ℝ → ℝ) (y : ℝ → E) (a : ℝ) : herglotzSecondVar L x S₀ y a a = 0 := by
  simp [herglotzSecondVar_def]

@[simp, grind =] theorem herglotzSecondVar_zero_dir (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E)
    (S₀ : ℝ → ℝ) (a b : ℝ) : herglotzSecondVar L x S₀ 0 a b = 0 := by simp [herglotzSecondVar_def]

@[simp, grind =] theorem herglotzSecondVar_smul_right (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E)
    (S₀ : ℝ → ℝ) (c : ℝ) (y : ℝ → E) (a b : ℝ) :
    herglotzSecondVar L x S₀ (c • y) a b = c ^ 2 * herglotzSecondVar L x S₀ y a b := by
  rw [herglotzSecondVar_def, herglotzSecondVar_def, mul_left_comm (c ^ 2)]
  congr 1; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [herglotzSecondaryLagrangian_def, Pi.smul_apply, derivWithin_const_smul_field,
    map_smul, smul_apply, smul_eq_mul]; ring

/-- `C^m` regularity of `Variational.herglotzQ` for a `C^(m + 2)` Lagrangian `L`. -/
theorem contDiff_herglotzQ {m : ℕ∞} {L : ℝ × E × E × ℝ → ℝ}
    (hL : ContDiff ℝ (m + 2) L) : ContDiff ℝ m (herglotzQ L) := by
  have hm' : (m : WithTop ℕ∞) + 1 ≤ (m : WithTop ℕ∞) + 2 := add_le_add_right (by simp) _
  have hm'' : ((m + 1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ (m : WithTop ℕ∞) + 2 := by
    cases m with | top => simp | coe k => norm_cast
  have hqv_slice : ContDiff ℝ m (fun z : ℝ × E × E × ℝ ↦
      fderiv ℝ (fun q' ↦ fderiv ℝ (fun v' ↦ L (z.1, q', v', z.2.2.2)) z.2.2.1) z.2.1) :=
    ((hL.comp (contDiff_fst.fst.fst.prodMk (contDiff_fst.snd.prodMk
      (contDiff_snd.prodMk contDiff_fst.fst.snd.snd.snd))) :
      ContDiff ℝ (m + 2) (Function.uncurry fun (p : (ℝ × E × E × ℝ) × E) (v' : E) ↦
        L (p.1.1, p.2, v', p.1.2.2.2))).fderiv contDiff_fst.snd.snd.fst hm'').fderiv
      (contDiff_fst.comp contDiff_snd) le_rfl
  have hL2 : ContDiff ℝ 2 L := hL.of_le (by cases m with | top => simp | coe k => simp)
  have hqv_eq : (fun z : ℝ × E × E × ℝ ↦
      fderiv ℝ (fun q' ↦ fderiv ℝ (fun v' ↦ L (z.1, q', v', z.2.2.2)) z.2.2.1) z.2.1) =
      fun z : ℝ × E × E × ℝ ↦
        (fderiv ℝ (fderiv ℝ (fun qv : E × E ↦ L (z.1, qv.1, qv.2, z.2.2.2)))
          (z.2.1, z.2.2.1)).bilinearComp (inl ℝ E E) (inr ℝ E E) := by
    ext z u w
    let φ : E × E → ℝ := fun qv ↦ L (z.1, qv.1, qv.2, z.2.2.2)
    have hφ : ContDiff ℝ 2 φ := hL2.comp (contDiff_const.prodMk (contDiff_fst.prodMk
      (contDiff_snd.prodMk contDiff_const)))
    have h_inner : (fun q' : E ↦ fderiv ℝ (fun v' ↦ φ (q', v')) z.2.2.1) =
        fun q' ↦ ((compL ℝ E (E × E) ℝ).flip (inr ℝ E E)) (fderiv ℝ φ (q', z.2.2.1)) := by
      ext q' v; exact congrArg (fun L' : E →L[ℝ] ℝ ↦ L' v)
        ((hφ.differentiable two_ne_zero (q', z.2.2.1)).hasFDerivAt.comp z.2.2.1
          (hasFDerivAt_prodMk_right q' z.2.2.1)).fderiv
    have hd_outer := (((compL ℝ E (E × E) ℝ).flip (inr ℝ E E)).hasFDerivAt.comp z.2.1
      ((hφ.contDiffAt.hasFDerivAt_fderiv le_rfl).comp z.2.1
        (hasFDerivAt_prodMk_left z.2.1 z.2.2.1))).congr_fderiv (by ext a b; rfl)
    rw [h_inner]
    change fderiv ℝ (((compL ℝ E (E × E) ℝ).flip (inr ℝ E E)) ∘ fderiv ℝ φ ∘
      fun e ↦ (e, z.2.2.1)) z.2.1 u w = _
    rw [hd_outer.fderiv]; rfl
  have hB : ContDiff ℝ (m + 1) (herglotzDerivS L) := contDiff_herglotzDerivS (hL.of_le hm'')
  have hdvB : ContDiff ℝ m (fun z : ℝ × E × E × ℝ ↦
      fderiv ℝ (fun v' ↦ herglotzDerivS L (z.1, z.2.1, v', z.2.2.2)) z.2.2.1) :=
    (hB.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk
      (contDiff_snd.prodMk contDiff_fst.snd.snd.snd))) :
      ContDiff ℝ (m + 1) (Function.uncurry fun (z : ℝ × E × E × ℝ) (v' : E) ↦
        herglotzDerivS L (z.1, z.2.1, v', z.2.2.2))).fderiv
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)) le_rfl
  exact (hqv_eq ▸ hqv_slice).add (((InnerProductSpace.toDual ℝ E).contDiff.comp
    (contDiff_herglotzGradV (m := m) (hL.of_le hm'))).smulRight hdvB)

/-- `C^m` regularity of `Variational.herglotzR0` for a `C^(m + 2)` Lagrangian `L`. -/
theorem contDiff_herglotzR0 {m : ℕ∞} {L : ℝ × E × E × ℝ → ℝ}
    (hL : ContDiff ℝ (m + 2) L) : ContDiff ℝ m (herglotzR0 L) := by
  have hm' : (m : WithTop ℕ∞) + 1 ≤ (m : WithTop ℕ∞) + 2 := add_le_add_right (by simp) _
  have hm'' : ((m + 1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ (m : WithTop ℕ∞) + 2 := by
    cases m with | top => simp | coe k => norm_cast
  have hqq := contDiff_fderiv2_slice
    (φ := fun (z : ℝ × E × E × ℝ) (q' : E) ↦ L (z.1, q', z.2.2.1, z.2.2.2))
    (hL.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk
      (contDiff_fst.snd.snd.fst.prodMk contDiff_fst.snd.snd.snd))))
    (contDiff_fst.comp contDiff_snd)
  have hB : ContDiff ℝ (m + 1) (herglotzDerivS L) := contDiff_herglotzDerivS (hL.of_le hm'')
  have hdqB : ContDiff ℝ m (fun z : ℝ × E × E × ℝ ↦
      fderiv ℝ (fun q' ↦ herglotzDerivS L (z.1, q', z.2.2.1, z.2.2.2)) z.2.1) :=
    (hB.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk
      (contDiff_fst.snd.snd.fst.prodMk contDiff_fst.snd.snd.snd))) :
      ContDiff ℝ (m + 1) (Function.uncurry fun (z : ℝ × E × E × ℝ) (q' : E) ↦
        herglotzDerivS L (z.1, q', z.2.2.1, z.2.2.2))).fderiv
      (contDiff_fst.comp contDiff_snd) le_rfl
  have hdSS : ContDiff ℝ m (fun z : ℝ × E × E × ℝ ↦
      deriv (fun s' ↦ herglotzDerivS L (z.1, z.2.1, z.2.2.1, s')) z.2.2.2) :=
    ((hB.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk
      (contDiff_fst.snd.snd.fst.prodMk contDiff_snd))) :
      ContDiff ℝ (m + 1) (Function.uncurry fun (z : ℝ × E × E × ℝ) (s' : ℝ) ↦
        herglotzDerivS L (z.1, z.2.1, z.2.2.1, s'))).fderiv
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)) le_rfl).clm_apply contDiff_const
  have hgv : ContDiff ℝ m (fun z ↦ innerSL ℝ (herglotzGradV L z)) :=
    (InnerProductSpace.toDual ℝ E).contDiff.comp (contDiff_herglotzGradV (m := m) (hL.of_le hm'))
  have heq : (fun z ↦ (deriv (fun s' ↦ herglotzDerivS L (z.1, z.2.1, z.2.2.1, s')) z.2.2.2 •
        innerSL ℝ (herglotzGradV L z)).smulRight (innerSL ℝ (herglotzGradV L z))) =
      fun z ↦ deriv (fun s' ↦ herglotzDerivS L (z.1, z.2.1, z.2.2.1, s')) z.2.2.2 •
        ((innerSL ℝ (herglotzGradV L z)).smulRight (innerSL ℝ (herglotzGradV L z))) := by
    ext z u w; simp [smul_smul]
  exact ((hqq.add (hgv.smulRight hdqB)).add (hdqB.smulRight hgv)).add
    (heq ▸ (hdSS.smul hgv).smulRight hgv)

private lemma fderiv_fderiv_comp_add_clm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {φ : Y → ℝ} {y₀ : Y} {T : X →L[ℝ] Y} {x₀ : X}
    (hφ : ContDiffAt ℝ 2 φ (y₀ + T x₀)) (u w : X) :
    fderiv ℝ (fderiv ℝ (fun x ↦ φ (y₀ + T x))) x₀ u w =
      fderiv ℝ (fderiv ℝ φ) (y₀ + T x₀) (T u) (T w) := by
  have h1 : ∀ x, fderiv ℝ (fun x' ↦ y₀ + T x') x = T := fun x ↦
    (((hasFDerivAt_const y₀ x).add T.hasFDerivAt).congr_fderiv (by ext; simp)).fderiv
  have h2 : fderiv ℝ (fderiv ℝ (fun x ↦ y₀ + T x)) x₀ = 0 := by simp [funext h1]
  simpa [Function.comp_def, h1 x₀, h2] using TauCeti.fderiv_fderiv_comp_apply (f := φ)
    (φ := fun x ↦ y₀ + T x) hφ (contDiffAt_const.add T.contDiff.contDiffAt) u w

private lemma secondFDeriv_triple_eq_secondary {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 2 L)
    (z : ℝ × E × E × ℝ) (u w : E) :
    fderiv ℝ (fderiv ℝ (fun p : E × E × ℝ ↦ L (z.1, p.1, p.2.1, p.2.2)))
      (z.2.1, z.2.2.1, z.2.2.2) (u, w, ⟪herglotzGradV L z, u⟫_ℝ)
      (u, w, ⟪herglotzGradV L z, u⟫_ℝ) = herglotzSecondaryLagrangian L z u w := by
  let φ : E × E × ℝ → ℝ := fun p ↦ L (z.1, p.1, p.2.1, p.2.2)
  have hφ : ContDiff ℝ 2 φ := hL.comp (contDiff_const.prodMk contDiff_id)
  let p₀ : E × E × ℝ := (z.2.1, z.2.2.1, z.2.2.2)
  have hφ0 : ContDiffAt ℝ 2 φ p₀ := hφ.contDiffAt
  let H := fderiv ℝ (fderiv ℝ φ) p₀
  have hsym : ∀ a b : E × E × ℝ, H a b = H b a := (hφ0.isSymmSndFDerivAt (by simp)).eq
  have hB_eq : ∀ q v s, herglotzDerivS L (z.1, q, v, s) = fderiv ℝ φ (q, v, s) (0, 0, 1) :=
    fun q v s ↦ by
      rw [herglotzDerivS_def]
      exact ((hφ.differentiable two_ne_zero (q, v, s)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s q).prodMk ((hasDerivAt_const s v).prodMk (hasDerivAt_id' s)))).deriv
  have hP : herglotzP L z w w = H (0, w, 0) (0, w, 0) := by
    let Tv : E →L[ℝ] E × E × ℝ := (0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0)
    have hp : (z.2.1, (0 : E), z.2.2.2) + Tv z.2.2.1 = p₀ := by ext <;> simp [Tv, p₀]
    simpa [herglotzP_def, φ, Tv, hp] using fderiv_fderiv_comp_add_clm
      (y₀ := (z.2.1, (0 : E), z.2.2.2)) (T := Tv) (x₀ := z.2.2.1) (hp ▸ hφ0) w w
  have hQ1 : (fderiv ℝ (fderiv ℝ (fun qv : E × E ↦ L (z.1, qv.1, qv.2, z.2.2.2)))
      (z.2.1, z.2.2.1)) (u, 0) (0, w) = H (u, 0, 0) (0, w, 0) := by
    let Tqv : E × E →L[ℝ] E × E × ℝ :=
      (fst ℝ E E).prod ((snd ℝ E E).prod (0 : E × E →L[ℝ] ℝ))
    have hp : ((0 : E), (0 : E), z.2.2.2) + Tqv (z.2.1, z.2.2.1) = p₀ := by ext <;> simp [Tqv, p₀]
    simpa [φ, Tqv, hp] using fderiv_fderiv_comp_add_clm (y₀ := ((0 : E), (0 : E), z.2.2.2))
      (T := Tqv) (x₀ := (z.2.1, z.2.2.1)) (hp ▸ hφ0) (u, 0) (0, w)
  have hR1 : fderiv ℝ (fderiv ℝ (fun q' ↦ L (z.1, q', z.2.2.1, z.2.2.2))) z.2.1 u u =
      H (u, 0, 0) (u, 0, 0) := by
    let Tq : E →L[ℝ] E × E × ℝ := (ContinuousLinearMap.id ℝ E).prod ((0 : E →L[ℝ] E).prod 0)
    have hp : ((0 : E), z.2.2.1, z.2.2.2) + Tq z.2.1 = p₀ := by ext <;> simp [Tq, p₀]
    have hfun : (fun q' ↦ φ (((0 : E), z.2.2.1, z.2.2.2) + Tq q')) =
        fun q' ↦ L (z.1, q', z.2.2.1, z.2.2.2) := by
      ext q'
      have harg : ((0 : E), z.2.2.1, z.2.2.2) + Tq q' = (q', z.2.2.1, z.2.2.2) := by
        ext <;> simp [Tq]
      exact congrArg φ harg
    have hraw := fderiv_fderiv_comp_add_clm (y₀ := ((0 : E), z.2.2.1, z.2.2.2))
      (T := Tq) (x₀ := z.2.1) (hp ▸ hφ0) u u
    rw [hfun, hp] at hraw
    simpa [Tq, H] using hraw
  have hDB := hφ0.hasFDerivAt_fderiv_apply le_rfl (0, 0, 1)
  have hdvB : fderiv ℝ (fun v' ↦ herglotzDerivS L (z.1, z.2.1, v', z.2.2.2)) z.2.2.1 w =
      H (0, w, 0) (0, 0, 1) := by
    simp_rw [hB_eq]
    have hemb : HasFDerivAt (fun v' : E ↦ (z.2.1, v', z.2.2.2))
        ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ))) z.2.2.1 :=
      (hasFDerivAt_const z.2.1 z.2.2.1).prodMk
        ((hasFDerivAt_id z.2.2.1).prodMk (hasFDerivAt_const z.2.2.2 z.2.2.1))
    simpa [H, Function.comp_def] using
      congrArg (fun L' : E →L[ℝ] ℝ ↦ L' w) (hDB.comp z.2.2.1 hemb).fderiv
  have hdqB : fderiv ℝ (fun q' ↦ herglotzDerivS L (z.1, q', z.2.2.1, z.2.2.2)) z.2.1 u =
      H (u, 0, 0) (0, 0, 1) := by
    simp_rw [hB_eq]
    have hemb : HasFDerivAt (fun q' : E ↦ (q', z.2.2.1, z.2.2.2))
        ((ContinuousLinearMap.id ℝ E).prod ((0 : E →L[ℝ] E).prod (0 : E →L[ℝ] ℝ))) z.2.1 :=
      (hasFDerivAt_id z.2.1).prodMk
        ((hasFDerivAt_const z.2.2.1 z.2.1).prodMk (hasFDerivAt_const z.2.2.2 z.2.1))
    simpa [H, Function.comp_def] using
      congrArg (fun L' : E →L[ℝ] ℝ ↦ L' u) (hDB.comp z.2.1 hemb).fderiv
  have hdSS : deriv (fun s' ↦ herglotzDerivS L (z.1, z.2.1, z.2.2.1, s')) z.2.2.2 =
      H (0, 0, 1) (0, 0, 1) := by
    simp_rw [hB_eq]
    simpa [H, Function.comp_def] using (hDB.comp_hasDerivAt z.2.2.2
      ((hasDerivAt_const z.2.2.2 z.2.1).prodMk
        ((hasDerivAt_const z.2.2.2 z.2.2.1).prodMk (hasDerivAt_id' z.2.2.2)))).deriv
  set s : ℝ := ⟪herglotzGradV L z, u⟫_ℝ
  rw [herglotzSecondaryLagrangian_def, hP, herglotzQ_def, herglotzR0_def]
  simp only [add_apply, bilinearComp_apply, inl_apply, inr_apply, smulRight_apply,
    innerSL_apply_apply, smul_apply, smul_eq_mul, hQ1, hR1, hdvB, hdqB, hdSS]
  change H (u, w, s) (u, w, s) = _
  rw [show (u, w, s) = (u, (0 : E), (0 : ℝ)) + ((0, w, 0) + s • (0, 0, 1)) by ext <;> simp]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hsym (0, w, 0) (u, 0, 0),
    hsym (0, 0, 1) (u, 0, 0), hsym (0, 0, 1) (0, w, 0)]; ring

end SecondVariation

/-! ### 2. Second Parameter Derivative ODE and Second Variation Formula -/

section ParamSecondDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_fderiv_triple_apply {φ : E × E × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {γ : ℝ → E × E × ℝ} {γ' : E × E × ℝ} {ε : ℝ} (hγ : HasDerivAt γ γ' ε) {u w : E}
    {s : ℝ → ℝ} {s' : ℝ} (hs : HasDerivAt s s' ε) :
    HasDerivAt (fun r ↦ fderiv ℝ φ (γ r) (u, w, s r))
      (fderiv ℝ (fderiv ℝ φ) (γ ε) γ' (u, w, s ε) + fderiv ℝ φ (γ ε) (0, 0, s')) ε :=
  (((hφ.contDiffAt.hasFDerivAt_fderiv le_rfl).comp_hasDerivAt ε hγ).clm_apply
    ((hasDerivAt_const ε u).prodMk ((hasDerivAt_const ε w).prodMk hs))).congr_deriv (by simp)

/-- **Second-order parameter derivative ODE for `C²` Herglotz action families.** -/
theorem hasDerivAt_deriv_herglotzAction_param {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 2 L)
    {x y : ℝ → E} {a b s₀ δ : ℝ} {S₀ : ℝ → ℝ} {S : ℝ → ℝ → ℝ} (hab : a < b) (hδ : 0 < δ)
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b)) (hS0 : S 0 = S₀)
    (hS_sol : ∀ ε ∈ Ioo (-δ) δ, IsHerglotzActionSolOn L (fun t ↦ x t + ε • y t) a b s₀ (S ε))
    (hS_diff : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b, DifferentiableAt ℝ (fun r ↦ S r t) ε)
    (hS'_diff : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b,
      DifferentiableAt ℝ (fun r ↦ deriv (fun u ↦ S u t) r) ε)
    (hS'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ S r p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc a b))
    (hS''_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ deriv (fun u ↦ S u p.2) r) p.1)
      (Ioo (-δ) δ ×ˢ Icc a b)) :
    let x' := derivWithin x (Icc a b); let y' := derivWithin y (Icc a b)
    let f : ℝ → ℝ := fun τ ↦ deriv (fun ε ↦ S ε τ) 0
    let h : ℝ → ℝ := fun τ ↦ deriv (fun ε ↦ deriv (fun r ↦ S r τ) ε) 0
    (∀ t ∈ Icc a b, HasDerivAt (fun ε ↦ deriv (fun r ↦ S r t) ε)
      (∫ τ in a..t, (fderiv ℝ (fderiv ℝ (fun p : E × E × ℝ ↦ L (τ, p.1, p.2.1, p.2.2)))
        (x τ, x' τ, S₀ τ) (y τ, y' τ, f τ) (y τ, y' τ, f τ) +
        herglotzDerivS L (τ, x τ, x' τ, S₀ τ) * h τ)) 0) ∧
    h a = 0 ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt h
      (fderiv ℝ (fderiv ℝ (fun p : E × E × ℝ ↦ L (t, p.1, p.2.1, p.2.2)))
        (x t, x' t, S₀ t) (y t, y' t, f t) (y t, y' t, f t) +
        herglotzDerivS L (t, x t, x' t, S₀ t) * h t) (Icc a b) t := by
  intro x' y' f h
  have hc_sub : Icc (-δ / 2) (δ / 2) ⊆ Ioo (-δ) δ :=
    fun _ hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hc_nhds : Icc (-δ / 2) (δ / 2) ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  have h0_mem : (0 : ℝ) ∈ Icc (-δ / 2) (δ / 2) := ⟨by linarith, by linarith⟩
  have hjet := continuousOn_jet4_param₂ hab hx hy (continuousOn_of_hasDerivAt_param₂ hc_sub
    ⟨by linarith, by linarith⟩
    (hS0 ▸ (isHerglotzActionSolOn_iff.1 (hS_sol 0 ⟨neg_lt_zero.2 hδ, hδ⟩)).2.1)
    hS_diff hS'_cont)
  let F₁ : ℝ → ℝ → ℝ := fun ε τ ↦ fderiv ℝ (fun p : E × E × ℝ ↦ L (τ, p.1, p.2.1, p.2.2))
    (x τ + ε • y τ, x' τ + ε • y' τ, S ε τ) (y τ, y' τ, deriv (fun r ↦ S r τ) ε)
  let F₂ : ℝ → ℝ → ℝ := fun ε τ ↦
    fderiv ℝ (fderiv ℝ (fun p : E × E × ℝ ↦ L (τ, p.1, p.2.1, p.2.2)))
      (x τ + ε • y τ, x' τ + ε • y' τ, S ε τ) (y τ, y' τ, deriv (fun r ↦ S r τ) ε)
      (y τ, y' τ, deriv (fun r ↦ S r τ) ε) +
    herglotzDerivS L (τ, x τ + ε • y τ, x' τ + ε • y' τ, S ε τ) *
      deriv (fun r ↦ deriv (fun u ↦ S u τ) r) ε
  let φ₀ : ℝ × (E × E × ℝ) → (E × E × ℝ) → ℝ := fun w p ↦ L (w.1, p.1, p.2.1, p.2.2)
  have hD1 : ContDiff ℝ 1 (fun w : ℝ × (E × E × ℝ) ↦ fderiv ℝ (φ₀ w) w.2) :=
    (hL.comp (contDiff_fst.fst.prodMk (contDiff_snd.fst.prodMk
      (contDiff_snd.snd.fst.prodMk contDiff_snd.snd.snd))) :
      ContDiff ℝ 2 (Function.uncurry φ₀)).fderiv contDiff_snd le_rfl
  have hD2_cont : Continuous (fun q : ℝ × (E × E × ℝ) ↦
      fderiv ℝ (fderiv ℝ (fun p : E × E × ℝ ↦ L (q.1, p.1, p.2.1, p.2.2))) q.2) :=
    (contDiff_fderiv2_slice (m := (0 : ℕ∞)) (φ := φ₀)
      (hL.comp (contDiff_fst.fst.prodMk (contDiff_snd.fst.prodMk
        (contDiff_snd.snd.fst.prodMk contDiff_snd.snd.snd))) :
        ContDiff ℝ ((0 : ℕ∞) + 2) (Function.uncurry φ₀))
      (contDiff_snd : ContDiff ℝ 0 (Prod.snd : ℝ × (E × E × ℝ) → E × E × ℝ))).continuous
  have hsnd : MapsTo Prod.snd (Icc (-δ / 2) (δ / 2) ×ˢ Icc a b) (Icc a b) := fun _ hp ↦ hp.2
  have hv_cont : ContinuousOn (fun w : ℝ × ℝ ↦ (y w.2, y' w.2, deriv (fun r ↦ S r w.2) w.1))
      (Icc (-δ / 2) (δ / 2) ×ˢ Icc a b) :=
    (hy.continuousOn.comp continuousOn_snd hsnd).prodMk
      (((hy.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).comp continuousOn_snd
        hsnd).prodMk (hS'_cont.mono (prod_mono_left hc_sub)))
  have hF₁_cont : ContinuousOn F₁.uncurry (Icc (-δ / 2) (δ / 2) ×ˢ Icc a b) :=
    (hD1.continuous.comp_continuousOn (hjet.fst.prodMk hjet.snd)).clm_apply hv_cont
  have hF₂_cont : ContinuousOn F₂.uncurry (Icc (-δ / 2) (δ / 2) ×ˢ Icc a b) :=
    (((hD2_cont.comp_continuousOn hjet).clm_apply hv_cont).clm_apply hv_cont).add
      (((contDiff_herglotzDerivS (m := 0) (hL.of_le (by simp))).continuous.comp_continuousOn
        hjet).mul (hS''_cont.mono (prod_mono_left hc_sub)))
  have hderiv : ∀ t ∈ Icc a b, HasDerivAt (fun ε ↦ deriv (fun r ↦ S r t) ε)
      (∫ τ in a..t, F₂ 0 τ) 0 := fun t ht ↦ by
    have hpt : ∀ τ ∈ Ioc a t, ∀ ε ∈ Icc (-δ / 2) (δ / 2),
        HasDerivAt (fun r ↦ F₁ r τ) (F₂ ε τ) ε := fun τ hτ ε hε ↦ by
      have hτ_ab : τ ∈ Icc a b := Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self hτ)
      have hγ : HasDerivAt (fun r ↦ (x τ + r • y τ, x' τ + r • y' τ, S r τ))
          (y τ, y' τ, deriv (fun r ↦ S r τ) ε) ε :=
        (HasDerivAt.prodMk (((hasDerivAt_id' ε).smul_const (y τ)).const_add (x τ))
          (HasDerivAt.prodMk (((hasDerivAt_id' ε).smul_const (y' τ)).const_add (x' τ))
            (hS_diff ε (hc_sub hε) τ hτ_ab).hasDerivAt)).congr_deriv (by simp)
      refine (hasDerivAt_fderiv_triple_apply (φ := fun p : E × E × ℝ ↦ L (τ, p.1, p.2.1, p.2.2))
        (hL.comp (contDiff_const.prodMk contDiff_id)) hγ
        (hS'_diff ε (hc_sub hε) τ hτ_ab).hasDerivAt (u := y τ) (w := y' τ)).congr_deriv ?_
      simp only [F₂, fderiv_L_triple_normed₂ (hL.of_le (by simp)), map_zero, add_zero, zero_add]
    refine (hasDerivAt_integral_Icc_param₂ ht hc_nhds hF₁_cont hF₂_cont hpt).congr_of_eventuallyEq
      (Filter.eventually_of_mem hc_nhds fun ε hε ↦ (herglotzAction_param_deriv_eq_integral
        (hL.of_le (by simp)) hab hδ hx hy hS0 hS_sol hS_diff hS'_cont (hc_sub hε) ht).deriv)
  have h_eq : ∀ t ∈ Icc a b, h t = ∫ τ in a..t, F₂ 0 τ := fun t ht ↦ by
    simpa [h, F₂, hS0, zero_smul, add_zero] using (hderiv t ht).deriv
  refine ⟨fun t ht ↦ by simpa [F₂, hS0, zero_smul, add_zero] using hderiv t ht,
    by simp [h_eq a (left_mem_Icc.2 hab.le)], fun t ht ↦ ?_⟩
  simpa [F₂, hS0, zero_smul, add_zero] using
    (hasDerivWithinAt_primitive_Icc₂ (hF₂_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hτ ↦ ⟨h0_mem, hτ⟩) ht).congr (fun r hr ↦ h_eq r hr) (h_eq t ht)

end ParamSecondDeriv

section SecondVariationEval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Second variation integral formula** along a Herglotz Euler–Lagrange solution with
`y a = 0`. -/
theorem herglotzSecondVar_eq_integral {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 2 L)
    {x y : ℝ → E} {a b s₀ δ : ℝ} {S₀ : ℝ → ℝ} {S : ℝ → ℝ → ℝ} (hab : a < b) (hδ : 0 < δ)
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b)) (hya : y a = 0)
    (hS0 : S 0 = S₀)
    (hS_sol : ∀ ε ∈ Ioo (-δ) δ, IsHerglotzActionSolOn L (fun t ↦ x t + ε • y t) a b s₀ (S ε))
    (hS_diff : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b, DifferentiableAt ℝ (fun r ↦ S r t) ε)
    (hS'_diff : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b,
      DifferentiableAt ℝ (fun r ↦ deriv (fun u ↦ S u t) r) ε)
    (hS'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ S r p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc a b))
    (hS''_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ deriv (fun u ↦ S u p.2) r) p.1)
      (Ioo (-δ) δ ×ˢ Icc a b))
    (hgv : ContDiffOn ℝ 1
      (fun t ↦ herglotzGradV L (t, x t, derivWithin x (Icc a b) t, S₀ t)) (Icc a b))
    (hEL : ∀ t ∈ Icc a b,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ))
        (Icc a b) t =
      herglotzGradQ L (t, x t, derivWithin x (Icc a b) t, S₀ t) +
        herglotzDerivS L (t, x t, derivWithin x (Icc a b) t, S₀ t) •
          herglotzGradV L (t, x t, derivWithin x (Icc a b) t, S₀ t))
    {t : ℝ} (ht : t ∈ Icc a b) :
    deriv (fun ε ↦ deriv (fun r ↦ S r t) ε) 0 = herglotzSecondVar L x S₀ y a t := by
  have hS₀_cont : ContinuousOn S₀ (Icc a b) :=
    hS0 ▸ (isHerglotzActionSolOn_iff.1 (hS_sol 0 ⟨neg_lt_zero.2 hδ, hδ⟩)).2.1
  have hf_eq : ∀ τ ∈ Icc a b, deriv (fun ε ↦ S ε τ) 0 =
      ⟪herglotzGradV L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ), y τ⟫_ℝ := fun τ hτ ↦
    (hasDerivAt_herglotzAction_param (hL.of_le (by simp)) hab hδ hx hy hS0 hS_sol hS_diff
      hS'_cont hτ).deriv.trans (herglotz_firstVar_eq_inner_momentum (hL.of_le (by simp)) hx
      hS₀_cont hgv hEL hy hya hτ)
  obtain ⟨_, ha0, hode⟩ := hasDerivAt_deriv_herglotzAction_param hL hab hδ hx hy hS0 hS_sol
    hS_diff hS'_diff hS'_cont hS''_cont
  let z := fun τ ↦ (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)
  let A₂ := fun τ ↦ herglotzSecondaryLagrangian L (z τ) (y τ) (derivWithin y (Icc a b) τ)
  let B₂ := fun τ ↦ herglotzDerivS L (z τ)
  have hjet := continuousOn_jet4_Icc₂ hab hx hS₀_cont
  have hy' := hy.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hA₂_cont : ContinuousOn A₂ (Icc a b) :=
    (((contDiff_herglotzP (m := 0) hL).continuous.comp_continuousOn hjet).clm_apply hy' |>.clm_apply
      hy').add (continuousOn_const.mul (((contDiff_herglotzQ (m := 0)
      hL).continuous.comp_continuousOn hjet).clm_apply hy.continuousOn |>.clm_apply hy')) |>.add
      (((contDiff_herglotzR0 (m := 0) hL).continuous.comp_continuousOn hjet).clm_apply
        hy.continuousOn |>.clm_apply hy.continuousOn)
  have hB₂_cont : ContinuousOn B₂ (Icc a b) :=
    (contDiff_herglotzDerivS (m := 0) (hL.of_le (by simp))).continuous.comp_continuousOn hjet
  let h : ℝ → ℝ := fun τ ↦ deriv (fun ε ↦ deriv (fun r ↦ S r τ) ε) 0
  have hh_cont : ContinuousOn h (Icc a b) :=
    hS''_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦
      ⟨⟨neg_lt_zero.2 hδ, hδ⟩, hτ⟩
  have hh_ode : ∀ τ ∈ Icc a b, HasDerivWithinAt h (A₂ τ + B₂ τ * h τ) (Icc a b) τ := fun τ hτ ↦ by
    refine (hode τ hτ).congr_deriv ?_; dsimp only [A₂, B₂, h, z]
    rw [hf_eq τ hτ, secondFDeriv_triple_eq_secondary hL (z τ) (y τ) (derivWithin y (Icc a b) τ)]
  have hsol := eq_exp_integral_mul_add_integral_of_hasDerivWithinAt hab hA₂_cont hB₂_cont hh_cont
    hh_ode t ht
  rw [show h a = 0 from ha0, zero_add] at hsol
  change h t = _
  rw [hsol]
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp
  have hBx : ∀ s ∈ Icc a t, B₂ s =
      herglotzDerivS L (s, x s, derivWithin x (Icc a t) s, S₀ s) := fun s hs ↦ by
    dsimp only [B₂, z]
    rw [derivWithin_Icc_eq_of_subset₂ hat le_rfl ht.2 (hx.differentiableOn one_ne_zero) hs]
  rw [herglotzSecondVar_def, integral_congr_Icc₂ hat.le hBx]
  congr 1; refine integral_congr_Icc₂ hat.le fun τ hτ ↦ ?_
  dsimp only [A₂, z]
  rw [derivWithin_Icc_eq_of_subset₂ hat le_rfl ht.2 (hx.differentiableOn one_ne_zero) hτ,
    derivWithin_Icc_eq_of_subset₂ hat le_rfl ht.2 (hy.differentiableOn one_ne_zero) hτ,
    integral_congr_Icc₂ hτ.1 fun s hs ↦ hBx s (Icc_subset_Icc_right hτ.2 hs)]

/-- **Existence and second-variation formula for the canonical `C²` Herglotz action family.** -/
theorem exists_herglotzSecondVar_eq_integral {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 2 L)
    {x y : ℝ → E} {a b s₀ : ℝ} {S₀ : ℝ → ℝ} (hab : a < b) (hx : ContDiffOn ℝ 1 x (Icc a b))
    (hy : ContDiffOn ℝ 1 y (Icc a b)) (hya : y a = 0) (hS₀ : IsHerglotzActionSolOn L x a b s₀ S₀)
    (hgv : ContDiffOn ℝ 1
      (fun t ↦ herglotzGradV L (t, x t, derivWithin x (Icc a b) t, S₀ t)) (Icc a b))
    (hEL : ∀ t ∈ Icc a b,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ))
        (Icc a b) t =
      herglotzGradQ L (t, x t, derivWithin x (Icc a b) t, S₀ t) +
        herglotzDerivS L (t, x t, derivWithin x (Icc a b) t, S₀ t) •
          herglotzGradV L (t, x t, derivWithin x (Icc a b) t, S₀ t)) :
    ∃ δ > 0, ∃ S : ℝ → ℝ → ℝ,
      S 0 = S₀ ∧
      (∀ ε ∈ Ioo (-δ) δ, IsHerglotzActionSolOn L (fun t ↦ x t + ε • y t) a b s₀ (S ε)) ∧
      (∀ t ∈ Icc a b, ContDiff ℝ 2 (fun ε ↦ S ε t)) ∧
      ∀ t ∈ Icc a b,
        HasDerivAt (fun ε ↦ S ε t) (herglotzFirstVar L x S₀ y a t) 0 ∧
        HasDerivAt (fun ε ↦ deriv (fun r ↦ S r t) ε) (herglotzSecondVar L x S₀ y a t) 0 := by
  obtain ⟨δ, hδ, S, hS0, hS_sol, hS_cd, hS_cont, _, _, _⟩ :=
    exists_contDiffAt_herglotzAction_family (n := (1 : ℕ∞)) hL hab hx hy hS₀
  have hS_cd2 : ∀ t ∈ Icc a b, ContDiff ℝ 2 (fun ε ↦ S ε t) :=
    fun t ht ↦ (hS_cd t ht).of_le (by norm_num)
  have hS_diff : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b, DifferentiableAt ℝ (fun r ↦ S r t) ε :=
    fun ε _ t ht ↦ (hS_cd2 t ht).differentiable two_ne_zero ε
  have hS'_diff : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b,
      DifferentiableAt ℝ (fun r ↦ deriv (fun u ↦ S u t) r) ε :=
    fun ε _ t ht ↦ (hS_cd2 t ht).differentiable_deriv_two ε
  have hS'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ S r p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc a b) := by simpa [iteratedDeriv_one] using hS_cont 1 (by simp)
  have hS''_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ deriv (fun u ↦ S u p.2) r) p.1)
      (Ioo (-δ) δ ×ˢ Icc a b) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hS_cont 2 (by norm_num)
  have h2 := (hasDerivAt_deriv_herglotzAction_param hL hab hδ hx hy hS0 hS_sol hS_diff hS'_diff
    hS'_cont hS''_cont).1
  refine ⟨δ, hδ, S, hS0, hS_sol, hS_cd2, fun t ht ↦ ?_⟩
  have heq2 := herglotzSecondVar_eq_integral hL hab hδ hx hy hya hS0 hS_sol hS_diff hS'_diff
    hS'_cont hS''_cont hgv hEL ht
  exact ⟨hasDerivAt_herglotzAction_param (hL.of_le (by simp)) hab hδ hx hy hS0 hS_sol hS_diff
    hS'_cont ht, heq2 ▸ (h2 t ht).deriv ▸ (h2 t ht)⟩

/-- **Conservative reduction of the second variation** when `L(t, q, v, S) = L₀(t, q, v)`. -/
theorem herglotzSecondVar_of_indep_S {L₀ : ℝ × E × E → ℝ} (hL₀ : ContDiff ℝ 2 L₀)
    (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E) (a b : ℝ) :
    herglotzSecondVar (fun p ↦ L₀ (p.1, p.2.1, p.2.2.1)) x S₀ y a b =
      ∫ τ in a..b, fderiv ℝ (fderiv ℝ (fun p : E × E ↦ L₀ (τ, p.1, p.2)))
        (x τ, derivWithin x (Icc a b) τ)
        (y τ, derivWithin y (Icc a b) τ) (y τ, derivWithin y (Icc a b) τ) := by
  rw [herglotzSecondVar_def]
  simp only [herglotzDerivS_of_indep_S, intervalIntegral.integral_zero, neg_zero, Real.exp_zero,
    one_mul, mul_one]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  let φ : E × E → ℝ := fun p ↦ L₀ (τ, p.1, p.2)
  have hφ : ContDiff ℝ 2 φ := hL₀.comp (contDiff_const.prodMk contDiff_id)
  let q₀ := x τ; let v₀ := derivWithin x (Icc a b) τ
  let u := y τ; let w := derivWithin y (Icc a b) τ; let H := fderiv ℝ (fderiv ℝ φ) (q₀, v₀)
  have hP : herglotzP (fun p ↦ L₀ (p.1, p.2.1, p.2.2.1)) (τ, q₀, v₀, S₀ τ) w w = H (0, w) (0, w) :=
    by simpa [herglotzP_def, φ, H] using fderiv_fderiv_comp_add_clm (y₀ := (q₀, (0 : E)))
        (T := inr ℝ E E) (x₀ := v₀) (by simpa using hφ.contDiffAt (x := (q₀, v₀))) w w
  have hR1 : fderiv ℝ (fderiv ℝ (fun q' ↦ L₀ (τ, q', v₀))) q₀ u u = H (u, 0) (u, 0) := by
    simpa [φ, H] using fderiv_fderiv_comp_add_clm (y₀ := ((0 : E), v₀))
      (T := inl ℝ E E) (x₀ := q₀) (by simpa using hφ.contDiffAt (x := (q₀, v₀))) u u
  have hQ0 : herglotzQ (fun p ↦ L₀ (p.1, p.2.1, p.2.2.1)) (τ, q₀, v₀, S₀ τ) u w =
      H (u, 0) (0, w) := by simp [herglotzQ_def, herglotzDerivS_of_indep_S, φ, H]
  have hR0 : herglotzR0 (fun p ↦ L₀ (p.1, p.2.1, p.2.2.1)) (τ, q₀, v₀, S₀ τ) u u =
      H (u, 0) (u, 0) := by simp [herglotzR0_def, herglotzDerivS_of_indep_S, hR1]
  rw [herglotzSecondaryLagrangian_def, hP, hQ0, hR0]; change _ = H (u, w) (u, w)
  rw [show (u, w) = (u, (0 : E)) + (0, w) by ext <;> simp]; simp only [map_add, add_apply]
  have hsym : H (0, w) (u, 0) = H (u, 0) (0, w) :=
    (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, w) (u, 0)
  linarith

end SecondVariationEval

end Variational
