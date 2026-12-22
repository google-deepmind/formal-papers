/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.TimeQuotient

import PaperLib.Analysis.PDE.NonlinearParabolicRegularity.ParabolicContinuationProof.TimeJetCommutation
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Inductive Time-Difference-Quotient Uniqueness for Parabolic `C^{2, α}` Linear Steps

Proves, under standard Lean axioms, the continuity of the spatial 2-jet along clamped time
extensions and the inductive (`m ≥ 1`) time-difference-quotient identification
`w_next = timeDerivL (w_seq (Fin.last m))` on `closure Q × [0, τ₁]` for arbitrary Hölder
exponents `α ∈ (0, 1]` via time-space derivative commutation, uniform difference-quotient
convergence, and the parabolic Dirichlet maximum-principle bound.

## Main results

* `PaperLib.Analysis.PDE.continuous_jet4Of_projIcc`: continuity of
  `(x, s) ↦ jet4Of w x (projIcc 0 τ₁ s)` for `w ∈ ParabolicC2HolderSpace α`.
* `PaperLib.Analysis.PDE.timeDerivL_eq_of_linear_step`: inductive (`m ≥ 1`) time-quotient
  uniqueness identifying `w_next = timeDerivL (w_seq (Fin.last m))` on `closure Q × [0, τ₁]`.

## References

* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Springer, 1995,
  DOI `10.1007/978-3-0348-0557-5`.
* J. W. Prüss and G. Simonett, *Moving Interfaces and Quasilinear Parabolic Evolution Equations*,
  Birkhäuser, 2016, DOI `10.1007/978-3-319-27698-4`.
* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: I*, Comm. Pure Appl.
  Math. **45** (1992), 27–76, DOI `10.1002/cpa.3160450103`.
-/

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter Function Matrix Metric Set Topology Finset TauCeti TauCeti.PDE ParabolicSpaceTime
open ParabolicC2HolderSpace
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

variable {n : ℕ}

section LinearTimeQuotient

private lemma hessianMatrix_sub' {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    hessianMatrix (f - g) x = hessianMatrix f x - hessianMatrix g x := by
  rw [sub_eq_add_neg, hessianMatrix_add (g := -g) hf hg.neg, hessianMatrix_neg, sub_eq_add_neg]

/-- Continuity of `(x, s) ↦ jet4Of w x (projIcc 0 τ₁ hτ₁.le s)` for
`w ∈ ParabolicC2HolderSpace α`. -/
public lemma continuous_jet4Of_projIcc {α : ℝ≥0} {τ₁ : ℝ} (hτ₁ : 0 < τ₁)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ₁) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      jet4Of w p.1 (projIcc 0 τ₁ hτ₁.le p.2)) := by
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      w (slabMk p.1 (projIcc 0 τ₁ hτ₁.le p.2))) := by
    simpa only [Function.comp_def, timeExtension_def] using
      (continuous_timeExtension hτ₁.le (valueL w).continuous).comp
        (continuous_snd.prodMk continuous_fst)
  have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      gradient (fun y ↦ w (slabMk y (projIcc 0 τ₁ hτ₁.le p.2))) p.1) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          gradient (fun y ↦ w (slabMk y (projIcc 0 τ₁ hτ₁.le p.2))) p.1) =
        fun p ↦ gradOfCLM (timeExtension hτ₁.le (spatialFDerivL w) p.1 p.2) := by
      ext p k
      rw [← gradOfCLM_fderiv, timeExtension_def, (w.hasSpatialFDerivAt _ p.1).fderiv]
    rw [heq]
    simpa only [Function.comp_def] using (gradOfCLM (n := n)).continuous.comp
      ((continuous_timeExtension hτ₁.le (spatialFDerivL w).continuous).comp
        (continuous_snd.prodMk continuous_fst))
  have hc3 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      hessianMatrix (fun y ↦ w (slabMk y (projIcc 0 τ₁ hτ₁.le p.2))) p.1) := by
    change Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      fun i j ↦ hessianMatrix (fun y ↦ w (slabMk y (projIcc 0 τ₁ hτ₁.le p.2))) p.1 i j)
    rw [continuous_pi_iff]; intro i
    rw [continuous_pi_iff]; intro j
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          hessianMatrix (fun y ↦ w (slabMk y (projIcc 0 τ₁ hτ₁.le p.2))) p.1 i j) =
        fun p ↦ timeExtension hτ₁.le (spatialSecondFDerivL w) p.1 p.2
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      ext p
      rw [hessianMatrix_apply, w.fderiv_fderiv_eq, timeExtension_def]
    rw [heq]
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (EuclideanSpace.single i 1)).continuous.comp
          ((continuous_timeExtension hτ₁.le (spatialSecondFDerivL w).continuous).comp
            (continuous_snd.prodMk continuous_fst))))
  have heq_jet : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        jet4Of w p.1 (projIcc 0 τ₁ hτ₁.le p.2)) =
      fun p ↦ (w (slabMk p.1 (projIcc 0 τ₁ hτ₁.le p.2)),
        gradient (fun y ↦ w (slabMk y (projIcc 0 τ₁ hτ₁.le p.2))) p.1,
        hessianMatrix (fun y ↦ w (slabMk y (projIcc 0 τ₁ hτ₁.le p.2))) p.1) := by
    ext p <;> rfl
  rw [heq_jet]
  exact hc1.prodMk (hc2.prodMk hc3)

private lemma fderiv2_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → ℝ} {M₂ : ℝ} (hbd : ∀ q, ‖fderiv ℝ (fderiv ℝ H) q‖ ≤ M₂) (q v₁ v₂ : E) :
    |fderiv ℝ (fderiv ℝ H) q v₁ v₂| ≤ M₂ * ‖v₁‖ * ‖v₂‖ := by
  rw [← Real.norm_eq_abs]
  calc ‖fderiv ℝ (fderiv ℝ H) q v₁ v₂‖
      ≤ ‖fderiv ℝ (fderiv ℝ H) q v₁‖ * ‖v₂‖ := (fderiv ℝ (fderiv ℝ H) q v₁).le_opNorm v₂
    _ ≤ (‖fderiv ℝ (fderiv ℝ H) q‖ * ‖v₁‖) * ‖v₂‖ :=
        mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ H) q).le_opNorm v₁) (norm_nonneg _)
    _ ≤ M₂ * ‖v₁‖ * ‖v₂‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbd q) (norm_nonneg _))
          (norm_nonneg _)

private lemma continuous_fderiv2_eval {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → ℝ} (hH : ContDiff ℝ ∞ H)
    {q q' : X → E} (hq : Continuous q) (hq' : Continuous q') (v : E) :
    Continuous (fun p ↦ fderiv ℝ (fderiv ℝ H) (q p) (q' p) v) :=
  ((((hH.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous.comp
    hq).clm_apply hq').clm_apply continuous_const

private lemma continuous_fderiv_eval_pi {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {Φ : (Fin m → E) → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {q q' : Fin m → X → E} (hq : ∀ i, Continuous (q i)) (hq' : ∀ i, Continuous (q' i)) :
    Continuous (fun p ↦ fderiv ℝ Φ (fun i ↦ q i p) (fun i ↦ q' i p)) :=
  ((hΦ.fderiv_right (m := ∞) (by simp)).continuous.comp (continuous_pi hq)).clm_apply
    (continuous_pi hq')

private lemma hasDerivWithinAt_fderiv_eval_const {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {g' : E} {H : E → ℝ} (hH : ContDiff ℝ ∞ H)
    {s : ℝ} {S : Set ℝ} (hg : HasDerivWithinAt g g' S s) (v : E) :
    HasDerivWithinAt (fun r ↦ fderiv ℝ H (g r) v) (fderiv ℝ (fderiv ℝ H) (g s) g' v) S s := by
  have hfd1 : HasDerivWithinAt (fun r ↦ fderiv ℝ H (g r))
      (fderiv ℝ (fderiv ℝ H) (g s) g') S s :=
    (((hH.fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) _).hasFDerivAt).comp_hasDerivWithinAt s hg
  simpa only [map_zero, add_zero] using hfd1.clm_apply (hasDerivWithinAt_const s S v)

private abbrev TlsPack (n : ℕ) := (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ

private def tlsQ {α : ℝ≥0} {τ₁ : ℝ} (hτ₁ : 0 < τ₁) {m : ℕ}
    (w_seq : Fin (m + 1) → ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ₁)
    (i : Fin m) (y : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) × BootJet4 n :=
  if i.val = 0 then bootJetOf (w_seq 0) y (projIcc 0 τ₁ hτ₁.le s)
  else (0, jet4Of (w_seq ⟨i.val, by omega⟩) y (projIcc 0 τ₁ hτ₁.le s))

private def tlsQ' {α : ℝ≥0} {τ₁ : ℝ} (hτ₁ : 0 < τ₁) {m : ℕ}
    (w_seq : Fin (m + 1) → ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ₁)
    (i : Fin m) (y : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) × BootJet4 n :=
  (0, jet4Of (w_seq ⟨i.val + 1, by omega⟩) y (projIcc 0 τ₁ hτ₁.le s))

private def tlsG {α : ℝ≥0} (F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ)
    {τ₁ : ℝ} (hτ₁ : 0 < τ₁) {m : ℕ} (hm : 1 ≤ m)
    (w_seq : Fin (m + 1) → ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ₁)
    (y : EuclideanSpace ℝ (Fin n)) (s : ℝ) : TlsPack n :=
  let i0 : Fin m := ⟨0, hm⟩
  (fun i j ↦ fderiv ℝ F_ext (tlsQ hτ₁ w_seq i0 y s) (0, 0, 0, Matrix.single i j 1),
   fun i ↦ fderiv ℝ F_ext (tlsQ hτ₁ w_seq i0 y s) (0, 0, EuclideanSpace.single i 1, 0),
   fderiv ℝ F_ext (tlsQ hτ₁ w_seq i0 y s) (0, 1, 0, 0),
   ΦStep F_ext m (fun i ↦ tlsQ hτ₁ w_seq i y s))

private def tlsG' {α : ℝ≥0} (F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ)
    {τ₁ : ℝ} (hτ₁ : 0 < τ₁) {m : ℕ} (hm : 1 ≤ m)
    (w_seq : Fin (m + 1) → ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ₁)
    (y : EuclideanSpace ℝ (Fin n)) (s : ℝ) : TlsPack n :=
  let i0 : Fin m := ⟨0, hm⟩
  (fun i j ↦ fderiv ℝ (fderiv ℝ F_ext) (tlsQ hτ₁ w_seq i0 y s) (tlsQ' hτ₁ w_seq i0 y s)
    (0, 0, 0, Matrix.single i j 1),
   fun i ↦ fderiv ℝ (fderiv ℝ F_ext) (tlsQ hτ₁ w_seq i0 y s) (tlsQ' hτ₁ w_seq i0 y s)
    (0, 0, EuclideanSpace.single i 1, 0),
   fderiv ℝ (fderiv ℝ F_ext) (tlsQ hτ₁ w_seq i0 y s) (tlsQ' hτ₁ w_seq i0 y s) (0, 1, 0, 0),
   fderiv ℝ (ΦStep F_ext m) (fun i ↦ tlsQ hτ₁ w_seq i y s) (fun i ↦ tlsQ' hτ₁ w_seq i y s))

private lemma timeLinearStep_res_alg {n : ℕ} (h : ℝ)
    (A1 A2 A' H1 H2 Hn : Fin n → Fin n → ℝ)
    (B1 B2 B' G1 G2 Gn : Fin n → ℝ)
    (C1 C2 C' W1 W2 Wn P1 P2 P' : ℝ) :
    h⁻¹ * (((∑ i : Fin n, ∑ j : Fin n, A2 i j * H2 i j) +
        (∑ i : Fin n, B2 i * G2 i) + C2 * W2 + P2) -
      ((∑ i : Fin n, ∑ j : Fin n, A1 i j * H1 i j) +
        (∑ i : Fin n, B1 i * G1 i) + C1 * W1 + P1)) -
      ((∑ i : Fin n, ∑ j : Fin n, A1 i j * Hn i j) +
        (∑ i : Fin n, B1 i * Gn i) + C1 * Wn +
        ((∑ i : Fin n, ∑ j : Fin n, A' i j * H1 i j) +
          (∑ i : Fin n, B' i * G1 i) + C' * W1 + P')) -
      (∑ i : Fin n, ∑ j : Fin n, A1 i j * (h⁻¹ * (H2 i j - H1 i j) - Hn i j)) -
      (∑ i : Fin n, B1 i * (h⁻¹ * (G2 i - G1 i) - Gn i)) -
      C1 * (h⁻¹ * (W2 - W1) - Wn) =
    (∑ i : Fin n, ∑ j : Fin n,
      ((h⁻¹ * (A2 i j - A1 i j) - A' i j) * H2 i j + A' i j * (H2 i j - H1 i j))) +
    (∑ i : Fin n,
      ((h⁻¹ * (B2 i - B1 i) - B' i) * G2 i + B' i * (G2 i - G1 i))) +
    ((h⁻¹ * (C2 - C1) - C') * W2 + C' * (W2 - W1)) +
    (h⁻¹ * (P2 - P1) - P') := by
  have hS1 : (∑ i : Fin n, ∑ j : Fin n, A2 i j * H2 i j) -
      (∑ i : Fin n, ∑ j : Fin n, A1 i j * H1 i j) =
      ∑ i : Fin n, ∑ j : Fin n, (A2 i j * H2 i j - A1 i j * H1 i j) := by
    simp only [← Finset.sum_sub_distrib]
  have hS2 : (∑ i : Fin n, B2 i * G2 i) - (∑ i : Fin n, B1 i * G1 i) =
      ∑ i : Fin n, (B2 i * G2 i - B1 i * G1 i) := by
    simp only [← Finset.sum_sub_distrib]
  have hA : (h⁻¹ * ((∑ i : Fin n, ∑ j : Fin n, A2 i j * H2 i j) -
        (∑ i : Fin n, ∑ j : Fin n, A1 i j * H1 i j)) -
        (∑ i : Fin n, ∑ j : Fin n, A1 i j * Hn i j) -
        (∑ i : Fin n, ∑ j : Fin n, A' i j * H1 i j) -
        (∑ i : Fin n, ∑ j : Fin n, A1 i j * (h⁻¹ * (H2 i j - H1 i j) - Hn i j))) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((h⁻¹ * (A2 i j - A1 i j) - A' i j) * H2 i j + A' i j * (H2 i j - H1 i j)) := by
    rw [hS1, Finset.mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hB : (h⁻¹ * ((∑ i : Fin n, B2 i * G2 i) - (∑ i : Fin n, B1 i * G1 i)) -
        (∑ i : Fin n, B1 i * Gn i) - (∑ i : Fin n, B' i * G1 i) -
        (∑ i : Fin n, B1 i * (h⁻¹ * (G2 i - G1 i) - Gn i))) =
      ∑ i : Fin n, ((h⁻¹ * (B2 i - B1 i) - B' i) * G2 i + B' i * (G2 i - G1 i)) := by
    rw [hS2, Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hC : h⁻¹ * (C2 * W2 - C1 * W1) - C1 * Wn - C' * W1 - C1 * (h⁻¹ * (W2 - W1) - Wn) =
      (h⁻¹ * (C2 - C1) - C') * W2 + C' * (W2 - W1) := by ring
  linarith

private lemma timeLinearStep_hstep_bd {α : ℝ≥0} (hα1 : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsSmoothBoundedDomain Q)
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext)
    {τ₁ : ℝ} (hτ₁ : 0 < τ₁) {m : ℕ} (hm : 1 ≤ m)
    (w_seq : Fin (m + 1) → ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ₁)
    (w_next : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ₁)
    (hw0_par_nn : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁, ∀ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ (matrixPartialDeriv (fun R ↦ F_ext (x, (w_seq 0) (slabMk x t),
        gradient (fun y ↦ (w_seq 0) (slabMk y t)) x, R))
        (hessianMatrix (fun y ↦ (w_seq 0) (slabMk y t)) x)).toQuadraticForm' ξ)
    (hw_m_bc : ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ₁,
      w_seq (Fin.last m) (slabMk x t) = 0)
    (hw_m_pde : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
      timeDerivL (w_seq (Fin.last m)) (slabMk x t) -
        (∑ i : Fin n, ∑ j : Fin n,
            fderiv ℝ F_ext (bootJetOf (w_seq 0) x t) (0, 0, 0, Matrix.single i j 1) *
              spatialSecondFDerivL (w_seq (Fin.last m)) (slabMk x t)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i : Fin n,
            fderiv ℝ F_ext (bootJetOf (w_seq 0) x t) (0, 0, EuclideanSpace.single i 1, 0) *
              spatialFDerivL (w_seq (Fin.last m)) (slabMk x t) (EuclideanSpace.single i 1) +
          fderiv ℝ F_ext (bootJetOf (w_seq 0) x t) (0, 1, 0, 0) *
            w_seq (Fin.last m) (slabMk x t)) =
        ΦStep F_ext m (fun i : Fin m ↦
          if i.val = 0 then bootJetOf (w_seq 0) x t
          else (0, jet4Of (w_seq ⟨i.val, by omega⟩) x t)))
    (hw_init0 : ∀ x ∈ closure Q,
      w_next (slabMk x ⟨0, left_mem_Icc.mpr hτ₁.le⟩) =
        timeDerivL (w_seq (Fin.last m)) (slabMk x ⟨0, left_mem_Icc.mpr hτ₁.le⟩))
    (hw_next_bc : ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ₁, w_next (slabMk x t) = 0)
    (hw_next_pde : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
      timeDerivL w_next (slabMk x t) -
        (∑ i : Fin n, ∑ j : Fin n,
            fderiv ℝ F_ext (bootJetOf (w_seq 0) x t) (0, 0, 0, Matrix.single i j 1) *
              spatialSecondFDerivL w_next (slabMk x t)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i : Fin n,
            fderiv ℝ F_ext (bootJetOf (w_seq 0) x t) (0, 0, EuclideanSpace.single i 1, 0) *
              spatialFDerivL w_next (slabMk x t) (EuclideanSpace.single i 1) +
          fderiv ℝ F_ext (bootJetOf (w_seq 0) x t) (0, 1, 0, 0) * w_next (slabMk x t)) =
        ΦStep F_ext (m + 1) (fun i : Fin (m + 1) ↦
          if i.val = 0 then bootJetOf (w_seq 0) x t
          else (0, jet4Of (w_seq ⟨i.val, by omega⟩) x t)))
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hF_bd1 : ∀ q : EuclideanSpace ℝ (Fin n) × BootJet4 n, |fderiv ℝ F_ext q (0, 1, 0, 0)| ≤ M₁)
    (hf2_bd_pt : ∀ q v₁ v₂ : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      |fderiv ℝ (fderiv ℝ F_ext) q v₁ v₂| ≤ M₂ * ‖v₁‖ * ‖v₂‖)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Q)
    {t₀ τ' : ℝ} (hτ'_pos : 0 < τ') (hτ'_lt : τ' < τ₁) (ht₀_mem : t₀ ∈ Icc 0 τ')
    {ε_u δ_u : ℝ} (hεu_pos : 0 < ε_u)
    (hδu : ∀ {τ' : ℝ}, 0 < τ' → τ' < τ₁ → ∀ {h : ℝ}, 0 < h → h < min δ_u (τ₁ - τ') →
      ∀ x ∈ closure Q, ∀ t ∈ Icc 0 τ',
        ‖h⁻¹ • (tlsG F_ext hτ₁ hm w_seq x (t + h) - tlsG F_ext hτ₁ hm w_seq x t) -
          tlsG' F_ext hτ₁ hm w_seq x t‖ ≤ ε_u)
    {h : ℝ} (hh : 0 < h) (hh_lt_min : h < min δ_u (τ₁ - τ')) (hh_τ : h < τ₁ - τ') :
    |h⁻¹ * (timeExtension hτ₁.le (w_seq (Fin.last m)) x (t₀ + h) -
        timeExtension hτ₁.le (w_seq (Fin.last m)) x t₀) -
      w_next (slabMk x ⟨t₀, ht₀_mem.1, ht₀_mem.2.trans hτ'_lt.le⟩)| ≤
      Real.exp (M₁ * τ') * (‖timeDerivL (w_seq (Fin.last m))‖ * h ^ ((α : ℝ) / 2) +
        τ' * (((n : ℝ) ^ 2 + n + 1) * ((‖w_seq (Fin.last m)‖ * ((n : ℝ) + 6) + 1) * ε_u +
          (M₂ * (((n : ℝ) + 2) * ‖w_seq ⟨1, by omega⟩‖)) *
            (((n : ℝ) + 6) * ‖w_seq (Fin.last m)‖) * h ^ ((α : ℝ) / 2)) + ε_u)) := by
  let w_m := w_seq (Fin.last m)
  let K_w1 : ℝ := ((n : ℝ) + 2) * ‖w_seq ⟨1, by omega⟩‖
  let K_wm : ℝ := ((n : ℝ) + 6) * ‖w_m‖
  have hKw1_nn : 0 ≤ K_w1 := by positivity
  have hKwm_nn : 0 ≤ K_wm := by positivity
  let i0 : Fin m := ⟨0, hm⟩
  let q_arg := tlsQ hτ₁ w_seq
  let q_arg' := tlsQ' hτ₁ w_seq
  let G := tlsG F_ext hτ₁ hm w_seq
  let G' := tlsG' F_ext hτ₁ hm w_seq
  let a_fn : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun i j y s ↦ (G y s).1 i j
  let a_fn' : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun i j y s ↦ (G' y s).1 i j
  let b_fn : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun i y s ↦ (G y s).2.1 i
  let b_fn' : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun i y s ↦ (G' y s).2.1 i
  let c_fn : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ (G y s).2.2.1
  let c_fn' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ (G' y s).2.2.1
  let φ_fn : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ (G y s).2.2.2
  let φ_fn' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ (G' y s).2.2.2
  let q_h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
    h⁻¹ * (timeExtension hτ₁.le w_m y (s + h) - timeExtension hτ₁.le w_m y s)
  let δ_h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
    q_h y s - timeExtension hτ₁.le w_next y s
  let dt_δ_h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
    h⁻¹ * (timeExtension hτ₁.le (timeDerivL w_m) y (s + h) -
      timeExtension hτ₁.le (timeDerivL w_m) y s) -
    timeExtension hτ₁.le (timeDerivL w_next) y s
  let a_u : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ := fun y s ↦
    Matrix.of fun i j ↦ a_fn i j y s
  let b_u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) := fun y s ↦
    ∑ i : Fin n, b_fn i y s • EuclideanSpace.single i (1 : ℝ)
  let c_u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ c_fn y s
  have ha_pos : ∀ y ∈ Q, ∀ s ∈ Ioc 0 τ', ∀ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ (a_u y s).toQuadraticForm' ξ := fun y hy s hs ξ ↦ by
    have hs_mem : s ∈ Icc 0 τ₁ := ⟨hs.1.le, hs.2.trans hτ'_lt.le⟩
    have hts_s : projIcc 0 τ₁ hτ₁.le s = ⟨s, hs_mem⟩ := projIcc_of_mem hτ₁.le hs_mem
    have hmat : a_u y s = matrixPartialDeriv (fun R ↦ F_ext (y,
        (w_seq 0) (slabMk y ⟨s, hs_mem⟩),
        gradient (fun z ↦ (w_seq 0) (slabMk z ⟨s, hs_mem⟩)) y, R))
        (hessianMatrix (fun z ↦ (w_seq 0) (slabMk z ⟨s, hs_mem⟩)) y) := by
      ext i j
      dsimp only [a_u, a_fn, G, tlsG]
      rw [Matrix.of_apply]
      change fderiv ℝ F_ext (q_arg i0 y s) (0, 0, 0, Matrix.single i j 1) = _
      have hq0 : q_arg i0 y s = bootJetOf (w_seq 0) y ⟨s, hs_mem⟩ := by
        simp [q_arg, tlsQ, i0, hts_s]
      rw [hq0, ← matrixPartialDeriv_fderiv_eq' hF_cd]
      rfl
    rw [hmat]
    exact hw0_par_nn y (subset_closure hy) ⟨s, hs_mem⟩ ξ
  have hc_le : ∀ y ∈ Q, ∀ s ∈ Ioc 0 τ', c_u y s ≤ M₁ := fun y _ s _ ↦
    (le_abs_self _).trans (hF_bd1 _)
  have hδ_cont : ContinuousOn (uncurry δ_h) (closure Q ×ˢ Icc 0 τ') := by
    have hc_ex : ∀ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ₁,
        Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ timeExtension hτ₁.le w p.1 p.2) :=
      fun w ↦ (continuous_timeExtension hτ₁.le (valueL w).continuous).comp
        (continuous_snd.prodMk continuous_fst)
    exact (((((hc_ex w_m).comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub
      (hc_ex w_m)).const_smul h⁻¹).sub (hc_ex w_next)).continuousOn
  have hδ_c2 : ∀ y ∈ Q, ∀ s ∈ Ioc 0 τ', ContDiffAt ℝ 2 (fun z ↦ δ_h z s) y := fun y _ s hs ↦ by
    have hs_mem : s ∈ Icc 0 τ₁ := ⟨hs.1.le, hs.2.trans hτ'_lt.le⟩
    have hsh_mem : s + h ∈ Icc 0 τ₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have heq_z : (fun z ↦ δ_h z s) = fun z ↦
        h⁻¹ * (w_m (slabMk z ⟨s + h, hsh_mem⟩) - w_m (slabMk z ⟨s, hs_mem⟩)) -
        w_next (slabMk z ⟨s, hs_mem⟩) := funext fun z ↦ by
      simp only [δ_h, q_h, timeExtension_of_mem hτ₁.le w_m z ⟨s + h, hsh_mem⟩,
        timeExtension_of_mem hτ₁.le w_m z ⟨s, hs_mem⟩,
        timeExtension_of_mem hτ₁.le w_next z ⟨s, hs_mem⟩]
    rw [heq_z]
    exact ((((w_m.contDiff_spatialSlice ⟨s + h, hsh_mem⟩).contDiffAt).sub
      ((w_m.contDiff_spatialSlice ⟨s, hs_mem⟩).contDiffAt)).const_smul h⁻¹).sub
      ((w_next.contDiff_spatialSlice ⟨s, hs_mem⟩).contDiffAt)
  have hδ_dt : ∀ y ∈ Q, ∀ s ∈ Ioc 0 τ',
      HasDerivWithinAt (δ_h y) (dt_δ_h y s) (Icc 0 τ') s := fun y _ s hs ↦ by
    have hs_sub : Icc 0 τ' ⊆ Icc 0 τ₁ := Icc_subset_Icc_right hτ'_lt.le
    have hs_mem : s ∈ Icc 0 τ₁ := hs_sub (Ioc_subset_Icc_self hs)
    have hsh_mem : s + h ∈ Icc 0 τ₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hd_sh := hasDerivWithinAt_timeExtension_shift_of_holder hτ₁ hh.le (by linarith) w_m y
      (Ioc_subset_Icc_self hs)
    have hd_s := (w_m.hasTimeDerivWithinAt y ⟨s, hs_mem⟩).mono hs_sub
    have hd_wn := (w_next.hasTimeDerivWithinAt y ⟨s, hs_mem⟩).mono hs_sub
    rw [← timeExtension_of_mem hτ₁.le (timeDerivL w_m) y ⟨s + h, hsh_mem⟩] at hd_sh
    rw [← timeExtension_of_mem hτ₁.le (timeDerivL w_m) y ⟨s, hs_mem⟩] at hd_s
    rw [← timeExtension_of_mem hτ₁.le (timeDerivL w_next) y ⟨s, hs_mem⟩] at hd_wn
    exact ((hd_sh.sub hd_s).const_mul h⁻¹).sub hd_wn
  have hδ_init : ∀ y ∈ closure Q, |δ_h y 0| ≤ ‖timeDerivL w_m‖ * h ^ ((α : ℝ) / 2) :=
    fun y hy ↦ by
      have hh_mem : h ∈ Icc 0 τ₁ := ⟨hh.le, by linarith⟩
      have ht0_mem : (0 : ℝ) ∈ Icc 0 τ₁ := left_mem_Icc.mpr hτ₁.le
      have hsub := timeExtension_sub_eq_integral_of_holder hτ₁ w_m y hh_mem
      have hint_te :
          IntervalIntegrable (timeExtension hτ₁.le (timeDerivL w_m) y)
            MeasureTheory.volume 0 h :=
        ((continuous_timeExtension hτ₁.le (timeDerivL w_m).continuous).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable 0 h
      have h1 : δ_h y 0 = h⁻¹ * ∫ r in (0 : ℝ)..h,
          (timeExtension hτ₁.le (timeDerivL w_m) y r -
            timeDerivL w_m (slabMk y ⟨0, ht0_mem⟩)) := by
        dsimp only [δ_h, q_h]
        rw [zero_add, hsub, timeExtension_of_mem hτ₁.le w_next y ⟨0, ht0_mem⟩, hw_init0 y hy]
        have h_int_sub :
            ∫ r in (0 : ℝ)..h, (timeExtension hτ₁.le (timeDerivL w_m) y r -
              timeDerivL w_m (slabMk y ⟨0, ht0_mem⟩)) =
            (∫ r in (0 : ℝ)..h, timeExtension hτ₁.le (timeDerivL w_m) y r) -
              h * timeDerivL w_m (slabMk y ⟨0, ht0_mem⟩) := by
          rw [intervalIntegral.integral_sub hint_te intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        dsimp only [w_m] at h_int_sub ⊢
        rw [h_int_sub, mul_sub]
        field_simp [hh.ne']
      rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hh)]
      have hint_n : IntervalIntegrable (fun r ↦
          ‖timeExtension hτ₁.le (timeDerivL w_m) y r -
            timeDerivL w_m (slabMk y ⟨0, ht0_mem⟩)‖) MeasureTheory.volume 0 h :=
        ((((continuous_timeExtension hτ₁.le (timeDerivL w_m).continuous).comp
          (continuous_id.prodMk continuous_const)).sub
          continuous_const).norm).intervalIntegrable 0 h
      have hni := intervalIntegral.norm_integral_le_integral_norm
        (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := h)
        (f := fun r ↦ timeExtension hτ₁.le (timeDerivL w_m) y r -
          timeDerivL w_m (slabMk y ⟨0, ht0_mem⟩)) hh.le
      have hmono : (∫ r in (0 : ℝ)..h, ‖timeExtension hτ₁.le (timeDerivL w_m) y r -
          timeDerivL w_m (slabMk y ⟨0, ht0_mem⟩)‖) ≤
          ∫ _ in (0 : ℝ)..h, ‖timeDerivL w_m‖ * h ^ ((α : ℝ) / 2) := by
        refine intervalIntegral.integral_mono_on hh.le hint_n intervalIntegrable_const
          fun r hr ↦ ?_
        have hr_mem : r ∈ Icc 0 τ₁ := ⟨hr.1, hr.2.trans hh_mem.2⟩
        rw [timeExtension_of_mem hτ₁.le (timeDerivL w_m) y ⟨r, hr_mem⟩]
        have hhd := holderSpace_norm_sub_le (timeDerivL w_m) (slabMk y ⟨r, hr_mem⟩)
          (slabMk y ⟨0, ht0_mem⟩)
        have hpd : dist (slabMk y ⟨r, hr_mem⟩) (slabMk y ⟨0, ht0_mem⟩) ^ (α : ℝ) =
            r ^ ((α : ℝ) / 2) := by
          simp only [dist_slab_eq_parabolicDist, parabolicDist_def, space_slabMk,
            time_slabMk, sub_self, norm_zero, zero_add, sub_zero,
            abs_of_nonneg hr.1, Real.sqrt_eq_rpow, ← Real.rpow_mul hr.1]
          ring_nf
        rw [hpd] at hhd
        exact hhd.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hr.1 hr.2 (by positivity)) (norm_nonneg _))
      calc h⁻¹ * |∫ r in (0 : ℝ)..h, _|
          = h⁻¹ * ‖∫ r in (0 : ℝ)..h, _‖ := by simp only [Real.norm_eq_abs]
        _ ≤ h⁻¹ * (∫ _ in (0 : ℝ)..h, ‖timeDerivL w_m‖ * h ^ ((α : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (hni.trans hmono) (inv_nonneg.mpr hh.le)
        _ = ‖timeDerivL w_m‖ * h ^ ((α : ℝ) / 2) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            field_simp [hh.ne']
  have hδ_lat : ∀ y ∈ frontier Q, ∀ s ∈ Icc 0 τ',
      |δ_h y s| ≤ ‖timeDerivL w_m‖ * h ^ ((α : ℝ) / 2) := fun y hy s hs ↦ by
    have hs_mem : s ∈ Icc 0 τ₁ := ⟨hs.1, hs.2.trans hτ'_lt.le⟩
    have hsh_mem : s + h ∈ Icc 0 τ₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    dsimp only [δ_h, q_h]
    rw [timeExtension_of_mem hτ₁.le w_m y ⟨s + h, hsh_mem⟩,
      timeExtension_of_mem hτ₁.le w_m y ⟨s, hs_mem⟩,
      timeExtension_of_mem hτ₁.le w_next y ⟨s, hs_mem⟩,
      hw_m_bc y hy ⟨s + h, hsh_mem⟩, hw_m_bc y hy ⟨s, hs_mem⟩, hw_next_bc y hy ⟨s, hs_mem⟩,
      sub_self, mul_zero, sub_self, abs_zero]
    positivity
  let M_rhs : ℝ := ((n : ℝ) ^ 2 + n + 1) * ((K_wm + 1) * ε_u + (M₂ * K_w1) * K_wm *
    h ^ ((α : ℝ) / 2)) + ε_u
  have hδ_rhs : ∀ y ∈ Q, ∀ s ∈ Ioc 0 τ',
      |dt_δ_h y s - (∑ i, ∑ j, a_u y s i j * hessianMatrix (fun z ↦ δ_h z s) y i j) -
        inner ℝ (b_u y s) (gradient (fun z ↦ δ_h z s) y) - c_u y s * δ_h y s| ≤ M_rhs :=
    fun y hy s hs ↦ by
      have hy_cl : y ∈ closure Q := subset_closure hy
      have hs_mem : s ∈ Icc 0 τ₁ := ⟨hs.1.le, hs.2.trans hτ'_lt.le⟩
      have hsh_mem : s + h ∈ Icc 0 τ₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hts_s : projIcc 0 τ₁ hτ₁.le s = ⟨s, hs_mem⟩ := projIcc_of_mem hτ₁.le hs_mem
      have hts_sh : projIcc 0 τ₁ hτ₁.le (s + h) = ⟨s + h, hsh_mem⟩ :=
        projIcc_of_mem hτ₁.le hsh_mem
      have h_qh_eq : (fun z ↦ q_h z s) = fun z ↦
          h⁻¹ * (w_m (slabMk z ⟨s + h, hsh_mem⟩) - w_m (slabMk z ⟨s, hs_mem⟩)) :=
        funext fun z ↦ by
          simp only [q_h, timeExtension_of_mem hτ₁.le w_m z ⟨s + h, hsh_mem⟩,
            timeExtension_of_mem hτ₁.le w_m z ⟨s, hs_mem⟩]
      have h_δh_eq : (fun z ↦ δ_h z s) = fun z ↦
          q_h z s - w_next (slabMk z ⟨s, hs_mem⟩) := funext fun z ↦ by
        simp only [δ_h, timeExtension_of_mem hτ₁.le w_next z ⟨s, hs_mem⟩]
      have hgrad_qh : gradient (fun z ↦ q_h z s) y =
          h⁻¹ • (gradient (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y -
            gradient (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y) := by
        rw [h_qh_eq]
        have hd1 := (w_m.hasSpatialFDerivAt ⟨s + h, hsh_mem⟩ y).differentiableAt
        have hd2 := (w_m.hasSpatialFDerivAt ⟨s, hs_mem⟩ y).differentiableAt
        have hfn : (fun z ↦ h⁻¹ * (w_m (slabMk z ⟨s + h, hsh_mem⟩) -
            w_m (slabMk z ⟨s, hs_mem⟩))) =
            h⁻¹ • ((fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) -
              (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩))) := rfl
        rw [hfn, ← gradOfCLM_fderiv, fderiv_const_smul (hd1.sub hd2), map_smul,
          gradOfCLM_fderiv, gradient_sub hd1 hd2]
      have hhess_qh : hessianMatrix (fun z ↦ q_h z s) y =
          h⁻¹ • (hessianMatrix (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y -
            hessianMatrix (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y) := by
        rw [h_qh_eq]
        have hc1 := (w_m.contDiff_spatialSlice ⟨s + h, hsh_mem⟩).contDiffAt (x := y)
        have hc2 := (w_m.contDiff_spatialSlice ⟨s, hs_mem⟩).contDiffAt (x := y)
        have hfn : (fun z ↦ h⁻¹ * (w_m (slabMk z ⟨s + h, hsh_mem⟩) -
            w_m (slabMk z ⟨s, hs_mem⟩))) =
            h⁻¹ • ((fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) -
              (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩))) := rfl
        rw [hfn, hessianMatrix_smul, hessianMatrix_sub' hc1 hc2]
      have hgrad_δ : gradient (fun z ↦ δ_h z s) y =
          gradient (fun z ↦ q_h z s) y -
            gradient (fun z ↦ w_next (slabMk z ⟨s, hs_mem⟩)) y := by
        rw [h_δh_eq]
        have hd_q : DifferentiableAt ℝ (fun z ↦ q_h z s) y := by
          rw [h_qh_eq]
          exact (((w_m.hasSpatialFDerivAt ⟨s + h, hsh_mem⟩ y).differentiableAt.sub
            (w_m.hasSpatialFDerivAt ⟨s, hs_mem⟩ y).differentiableAt).const_mul h⁻¹)
        exact gradient_sub hd_q
          (w_next.hasSpatialFDerivAt ⟨s, hs_mem⟩ y).differentiableAt
      have hhess_δ : hessianMatrix (fun z ↦ δ_h z s) y =
          hessianMatrix (fun z ↦ q_h z s) y -
            hessianMatrix (fun z ↦ w_next (slabMk z ⟨s, hs_mem⟩)) y := by
        rw [h_δh_eq]
        have hc_q : ContDiffAt ℝ 2 (fun z ↦ q_h z s) y := by
          rw [h_qh_eq]
          exact (((w_m.contDiff_spatialSlice ⟨s + h, hsh_mem⟩).contDiffAt.sub
            (w_m.contDiff_spatialSlice ⟨s, hs_mem⟩).contDiffAt).const_smul h⁻¹)
        exact hessianMatrix_sub' hc_q
          (w_next.contDiff_spatialSlice ⟨s, hs_mem⟩).contDiffAt
      have hgrad_wm : ∀ r_t : Icc 0 τ₁, ∀ i,
          spatialFDerivL (w_seq (Fin.last m)) (slabMk y r_t) (EuclideanSpace.single i 1) =
            gradient (fun z ↦ w_m (slabMk z r_t)) y i := fun r_t i ↦ by
        have hgd : gradient (fun z ↦ w_m (slabMk z r_t)) y =
            gradOfCLM (spatialFDerivL w_m (slabMk y r_t)) := by
          rw [← gradOfCLM_fderiv, w_m.fderiv_eq]
        rw [hgd, gradOfCLM_apply]
      have hhess_wm : ∀ r_t : Icc 0 τ₁, ∀ i j,
          spatialSecondFDerivL (w_seq (Fin.last m)) (slabMk y r_t)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
            hessianMatrix (fun z ↦ w_m (slabMk z r_t)) y i j := fun r_t i j ↦ by
        rw [hessianMatrix_apply, w_m.fderiv_fderiv_eq]
      have hgrad_wn : ∀ i,
          spatialFDerivL w_next (slabMk y ⟨s, hs_mem⟩) (EuclideanSpace.single i 1) =
            gradient (fun z ↦ w_next (slabMk z ⟨s, hs_mem⟩)) y i := fun i ↦ by
        have hgd : gradient (fun z ↦ w_next (slabMk z ⟨s, hs_mem⟩)) y =
            gradOfCLM (spatialFDerivL w_next (slabMk y ⟨s, hs_mem⟩)) := by
          rw [← gradOfCLM_fderiv, w_next.fderiv_eq]
        rw [hgd, gradOfCLM_apply]
      have hhess_wn : ∀ i j,
          spatialSecondFDerivL w_next (slabMk y ⟨s, hs_mem⟩)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
            hessianMatrix (fun z ↦ w_next (slabMk z ⟨s, hs_mem⟩)) y i j := fun i j ↦ by
        rw [hessianMatrix_apply, w_next.fderiv_fderiv_eq]
      have hwm_s := hw_m_pde y hy_cl ⟨s, hs_mem⟩
      have hwm_sh := hw_m_pde y hy_cl ⟨s + h, hsh_mem⟩
      have hwn_s := hw_next_pde y hy_cl ⟨s, hs_mem⟩
      simp_rw [hgrad_wm ⟨s, hs_mem⟩, hhess_wm ⟨s, hs_mem⟩] at hwm_s
      simp_rw [hgrad_wm ⟨s + h, hsh_mem⟩, hhess_wm ⟨s + h, hsh_mem⟩] at hwm_sh
      simp_rw [hgrad_wn, hhess_wn] at hwn_s
      have hφ_next_decomp :
          ΦStep F_ext (m + 1) (fun i : Fin (m + 1) ↦
            if i.val = 0 then bootJetOf (w_seq 0) y ⟨s, hs_mem⟩
            else (0, jet4Of (w_seq ⟨i.val, by omega⟩) y ⟨s, hs_mem⟩)) =
          (∑ i : Fin n, ∑ j : Fin n,
            a_fn' i j y s * hessianMatrix (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y i j) +
          (∑ i : Fin n,
            b_fn' i y s * gradient (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y i) +
          c_fn' y s * w_m (slabMk y ⟨s, hs_mem⟩) + φ_fn' y s := by
        rcases m with _ | m'
        · omega
        · have hq0_eq : (if (0 : Fin (m' + 2)).val = 0 then bootJetOf (w_seq 0) y ⟨s, hs_mem⟩
              else (0, jet4Of (w_seq ⟨(0 : Fin (m' + 2)).val, by omega⟩) y ⟨s, hs_mem⟩)) =
              q_arg i0 y s := by
            simp only [q_arg, tlsQ, i0, Fin.val_zero, ↓reduceIte, hts_s]
          have hq1_eq : (if (⟨1, by omega⟩ : Fin (m' + 2)).val = 0 then
                bootJetOf (w_seq 0) y ⟨s, hs_mem⟩
              else (0, jet4Of (w_seq ⟨(⟨1, by omega⟩ : Fin (m' + 2)).val, by omega⟩) y
                ⟨s, hs_mem⟩)) = q_arg' i0 y s := by
            simp only [q_arg', tlsQ', i0, hts_s]; rfl
          have hqm_eq : (if (⟨m' + 1, by omega⟩ : Fin (m' + 2)).val = 0 then
                bootJetOf (w_seq 0) y ⟨s, hs_mem⟩
              else (0, jet4Of (w_seq ⟨(⟨m' + 1, by omega⟩ : Fin (m' + 2)).val, by omega⟩) y
                ⟨s, hs_mem⟩)) = (0, jet4Of w_m y ⟨s, hs_mem⟩) := rfl
          have hcast_eq : (fun i : Fin (m' + 1) ↦
              if (⟨i.val, by omega⟩ : Fin (m' + 2)).val = 0 then
                bootJetOf (w_seq 0) y ⟨s, hs_mem⟩
              else (0, jet4Of (w_seq ⟨(⟨i.val, by omega⟩ : Fin (m' + 2)).val, by omega⟩) y
                ⟨s, hs_mem⟩)) = fun i : Fin (m' + 1) ↦ q_arg i y s := by
            funext i; simp only [q_arg, tlsQ, hts_s]
          have hsucc_eq : (fun i : Fin (m' + 1) ↦
              if (⟨i.val + 1, by omega⟩ : Fin (m' + 2)).val = 0 then
                bootJetOf (w_seq 0) y ⟨s, hs_mem⟩
              else (0, jet4Of (w_seq ⟨(⟨i.val + 1, by omega⟩ : Fin (m' + 2)).val, by omega⟩) y
                ⟨s, hs_mem⟩)) = fun i : Fin (m' + 1) ↦ q_arg' i y s := by
            funext i; simp only [q_arg', tlsQ', hts_s]; rfl
          have hclm := clm_bootJet_decomp
            (fderiv ℝ (fderiv ℝ F_ext) (q_arg i0 y s) (q_arg' i0 y s))
            (0, jet4Of w_m y ⟨s, hs_mem⟩) rfl
          conv_lhs =>
            rw [ΦStep_add_two, hq0_eq, hq1_eq, hqm_eq, hcast_eq, hsucc_eq]
            erw [hclm]
          simp only [jet4Of_apply, a_fn', b_fn', c_fn', φ_fn', G', tlsG', q_arg, q_arg', i0]
          rfl
      have hb_dot : ∀ g : EuclideanSpace ℝ (Fin n),
          inner ℝ (b_u y s) g = ∑ i : Fin n, b_fn i y s * g i := fun g ↦ by
        dsimp only [b_u]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_left, PiLp.inner_apply]
        simp [PiLp.single_apply]
      have hres_eq : dt_δ_h y s -
          (∑ i, ∑ j, a_u y s i j * hessianMatrix (fun z ↦ δ_h z s) y i j) -
          inner ℝ (b_u y s) (gradient (fun z ↦ δ_h z s) y) - c_u y s * δ_h y s =
          (∑ i : Fin n, ∑ j : Fin n,
            ((h⁻¹ * (a_fn i j y (s + h) - a_fn i j y s) - a_fn' i j y s) *
              hessianMatrix (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i j +
             a_fn' i j y s * (hessianMatrix (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i j -
              hessianMatrix (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y i j))) +
          (∑ i : Fin n,
            ((h⁻¹ * (b_fn i y (s + h) - b_fn i y s) - b_fn' i y s) *
              gradient (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i +
             b_fn' i y s * (gradient (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i -
              gradient (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y i))) +
          ((h⁻¹ * (c_fn y (s + h) - c_fn y s) - c_fn' y s) *
              w_m (slabMk y ⟨s + h, hsh_mem⟩) +
            c_fn' y s * (w_m (slabMk y ⟨s + h, hsh_mem⟩) - w_m (slabMk y ⟨s, hs_mem⟩))) +
          (h⁻¹ * (φ_fn y (s + h) - φ_fn y s) - φ_fn' y s) := by
        have hdt_m_s : timeDerivL w_m (slabMk y ⟨s, hs_mem⟩) =
            (∑ i : Fin n, ∑ j : Fin n, a_fn i j y s *
              hessianMatrix (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y i j) +
            (∑ i : Fin n, b_fn i y s * gradient (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y i) +
            c_fn y s * w_m (slabMk y ⟨s, hs_mem⟩) + φ_fn y s := by
          have h2 := (eq_add_of_sub_eq hwm_s).trans (add_comm _ _)
          dsimp only [a_fn, b_fn, c_fn, φ_fn, G, tlsG, tlsQ, i0, w_m] at h2 ⊢
          simpa only [Fin.val_zero, ↓reduceIte, hts_s] using h2
        have hdt_m_sh : timeDerivL w_m (slabMk y ⟨s + h, hsh_mem⟩) =
            (∑ i : Fin n, ∑ j : Fin n, a_fn i j y (s + h) *
              hessianMatrix (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i j) +
            (∑ i : Fin n, b_fn i y (s + h) *
              gradient (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i) +
            c_fn y (s + h) * w_m (slabMk y ⟨s + h, hsh_mem⟩) + φ_fn y (s + h) := by
          have h2 := (eq_add_of_sub_eq hwm_sh).trans (add_comm _ _)
          dsimp only [a_fn, b_fn, c_fn, φ_fn, G, tlsG, tlsQ, i0, w_m] at h2 ⊢
          simpa only [Fin.val_zero, ↓reduceIte, hts_sh] using h2
        have hdt_wn_s : timeDerivL w_next (slabMk y ⟨s, hs_mem⟩) =
            (∑ i : Fin n, ∑ j : Fin n, a_fn i j y s *
              hessianMatrix (fun z ↦ w_next (slabMk z ⟨s, hs_mem⟩)) y i j) +
            (∑ i : Fin n, b_fn i y s *
              gradient (fun z ↦ w_next (slabMk z ⟨s, hs_mem⟩)) y i) +
            c_fn y s * w_next (slabMk y ⟨s, hs_mem⟩) +
            ((∑ i : Fin n, ∑ j : Fin n,
                a_fn' i j y s * hessianMatrix (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y i j) +
              (∑ i : Fin n,
                b_fn' i y s * gradient (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y i) +
              c_fn' y s * w_m (slabMk y ⟨s, hs_mem⟩) + φ_fn' y s) := by
          have h2 := (eq_add_of_sub_eq hwn_s).trans (add_comm _ _)
          rw [hφ_next_decomp] at h2
          dsimp only [a_fn, b_fn, c_fn, G, tlsG, tlsQ, i0] at h2 ⊢
          simpa only [Fin.val_zero, ↓reduceIte, hts_s] using h2
        have hdt_eq : dt_δ_h y s = h⁻¹ * (timeDerivL w_m (slabMk y ⟨s + h, hsh_mem⟩) -
            timeDerivL w_m (slabMk y ⟨s, hs_mem⟩)) -
            timeDerivL w_next (slabMk y ⟨s, hs_mem⟩) := by
          simp only [dt_δ_h, timeExtension_of_mem hτ₁.le (timeDerivL w_m) y ⟨s + h, hsh_mem⟩,
            timeExtension_of_mem hτ₁.le (timeDerivL w_m) y ⟨s, hs_mem⟩,
            timeExtension_of_mem hτ₁.le (timeDerivL w_next) y ⟨s, hs_mem⟩]
        have hδ_val : δ_h y s = h⁻¹ * (w_m (slabMk y ⟨s + h, hsh_mem⟩) -
            w_m (slabMk y ⟨s, hs_mem⟩)) - w_next (slabMk y ⟨s, hs_mem⟩) := by
          simp only [δ_h, q_h, timeExtension_of_mem hτ₁.le w_m y ⟨s + h, hsh_mem⟩,
            timeExtension_of_mem hτ₁.le w_m y ⟨s, hs_mem⟩,
            timeExtension_of_mem hτ₁.le w_next y ⟨s, hs_mem⟩]
        rw [hdt_eq, hdt_m_sh, hdt_m_s, hdt_wn_s, hb_dot, hhess_δ, hgrad_δ, hhess_qh, hgrad_qh,
          hδ_val]
        simp only [a_u, Matrix.of_apply, c_u, Matrix.sub_apply, Matrix.smul_apply,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        exact timeLinearStep_res_alg h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      have hG_bd := hδu hτ'_pos hτ'_lt hh hh_lt_min y hy_cl s ⟨hs.1.le, hs.2⟩
      have ha_d : ∀ i j, |h⁻¹ * (a_fn i j y (s + h) - a_fn i j y s) - a_fn' i j y s| ≤ ε_u :=
        fun i j ↦ by
          have h1 : ‖(h⁻¹ • (G y (s + h) - G y s) - G' y s).1‖ ≤ ε_u :=
            (le_max_left _ _).trans hG_bd
          have h3 : ‖(h⁻¹ • (G y (s + h) - G y s) - G' y s).1 i j‖ ≤ ε_u :=
            (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans h1)
          simpa only [a_fn, a_fn', Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, Real.norm_eq_abs] using h3
      have hb_d : ∀ i, |h⁻¹ * (b_fn i y (s + h) - b_fn i y s) - b_fn' i y s| ≤ ε_u :=
        fun i ↦ by
          have h1 : ‖(h⁻¹ • (G y (s + h) - G y s) - G' y s).2.1‖ ≤ ε_u :=
            (le_max_left _ _).trans ((le_max_right _ _).trans hG_bd)
          have h2 : ‖(h⁻¹ • (G y (s + h) - G y s) - G' y s).2.1 i‖ ≤ ε_u :=
            (norm_le_pi_norm _ i).trans h1
          simpa only [b_fn, b_fn', Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] using h2
      have hc_d : |h⁻¹ * (c_fn y (s + h) - c_fn y s) - c_fn' y s| ≤ ε_u := by
        have h1 : ‖(h⁻¹ • (G y (s + h) - G y s) - G' y s).2.2.1‖ ≤ ε_u :=
          (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hG_bd))
        simpa only [c_fn, c_fn', Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst,
          smul_eq_mul, Real.norm_eq_abs] using h1
      have hφ_d : |h⁻¹ * (φ_fn y (s + h) - φ_fn y s) - φ_fn' y s| ≤ ε_u := by
        have h1 : ‖(h⁻¹ • (G y (s + h) - G y s) - G' y s).2.2.2‖ ≤ ε_u :=
          (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hG_bd))
        simpa only [φ_fn, φ_fn', Prod.snd_sub, Prod.smul_snd, smul_eq_mul,
          Real.norm_eq_abs] using h1
      have hq1_bd : ‖q_arg' i0 y s‖ ≤ K_w1 := by
        have h1 := norm_jet4Of_le_of_holder (w_seq ⟨1, by omega⟩) y (projIcc 0 τ₁ hτ₁.le s)
        simpa [q_arg', tlsQ', i0, Prod.norm_def, K_w1] using h1
      have hf2_bd : ∀ v : EuclideanSpace ℝ (Fin n) × BootJet4 n, ‖v‖ ≤ 1 →
          |fderiv ℝ (fderiv ℝ F_ext) (q_arg i0 y s) (q_arg' i0 y s) v| ≤ M₂ * K_w1 := fun v hv ↦ by
        calc |fderiv ℝ (fderiv ℝ F_ext) (q_arg i0 y s) (q_arg' i0 y s) v|
            ≤ M₂ * ‖q_arg' i0 y s‖ * ‖v‖ := hf2_bd_pt _ _ _
          _ ≤ M₂ * K_w1 * 1 := by gcongr
          _ = M₂ * K_w1 := mul_one _
      have ha'_bd : ∀ i j, |a_fn' i j y s| ≤ M₂ * K_w1 := fun i j ↦
        hf2_bd _ (by
          simp only [Prod.norm_def, norm_zero, norm_nonneg, sup_of_le_right]
          rw [Matrix.norm_le_iff zero_le_one]
          intro i' j'
          simp only [Matrix.single_apply]
          split_ifs <;> norm_num)
      have hb'_bd : ∀ i, |b_fn' i y s| ≤ M₂ * K_w1 := fun i ↦
        hf2_bd _ (by simp [Prod.norm_def, PiLp.norm_single])
      have hc'_bd : |c_fn' y s| ≤ M₂ * K_w1 :=
        hf2_bd _ (by simp [Prod.norm_def])
      have hwm_jet_bd : ∀ t_r : Icc 0 τ₁,
          |w_m (slabMk y t_r)| ≤ K_wm + 1 ∧
          (∀ i, |gradient (fun z ↦ w_m (slabMk z t_r)) y i| ≤ K_wm + 1) ∧
          (∀ i j, |hessianMatrix (fun z ↦ w_m (slabMk z t_r)) y i j| ≤ K_wm + 1) :=
        fun t_r ↦ by
          have hjb := (norm_jet4Of_le_of_holder w_m y t_r).trans
            (show ((n : ℝ) + 2) * ‖w_m‖ ≤ K_wm + 1 by
              dsimp only [K_wm]; linarith [norm_nonneg w_m])
          refine ⟨?_, fun i ↦ ?_, fun i j ↦ ?_⟩
          · rw [← Real.norm_eq_abs]
            exact (le_max_left _ _ : ‖w_m (slabMk y t_r)‖ ≤ ‖jet4Of w_m y t_r‖).trans hjb
          · have h1 : |gradient (fun z ↦ w_m (slabMk z t_r)) y i| ≤
                ‖gradient (fun z ↦ w_m (slabMk z t_r)) y‖ := by
              simpa [Real.norm_eq_abs] using
                PiLp.norm_apply_le (gradient (fun z ↦ w_m (slabMk z t_r)) y) i
            exact h1.trans ((le_max_left _ _).trans ((le_max_right _ _).trans hjb))
          · have h1 : |hessianMatrix (fun z ↦ w_m (slabMk z t_r)) y i j| ≤
                ‖hessianMatrix (fun z ↦ w_m (slabMk z t_r)) y‖ := by
              simpa [Real.norm_eq_abs] using
                Matrix.norm_apply_le_norm (hessianMatrix (fun z ↦ w_m (slabMk z t_r)) y)
            exact h1.trans ((le_max_right _ _).trans ((le_max_right _ _).trans hjb))
      have hwm_diff_bd :
          |w_m (slabMk y ⟨s + h, hsh_mem⟩) - w_m (slabMk y ⟨s, hs_mem⟩)| ≤
            K_wm * h ^ ((α : ℝ) / 2) ∧
          (∀ i, |gradient (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i -
            gradient (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y i| ≤
            K_wm * h ^ ((α : ℝ) / 2)) ∧
          (∀ i j, |hessianMatrix (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i j -
            hessianMatrix (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y i j| ≤
            K_wm * h ^ ((α : ℝ) / 2)) := by
        have hhd := holder_jet4Of_time_le_of_holder hα1 w_m y ⟨s + h, hsh_mem⟩ ⟨s, hs_mem⟩
        have hdt_eq : |s + h - s| ^ ((α : ℝ) / 2) = h ^ ((α : ℝ) / 2) := by
          rw [add_sub_cancel_left, abs_of_pos hh]
        rw [hdt_eq] at hhd
        refine ⟨?_, fun i ↦ ?_, fun i j ↦ ?_⟩
        · exact (le_max_left _ _ : ‖(jet4Of w_m y ⟨s + h, hsh_mem⟩ -
            jet4Of w_m y ⟨s, hs_mem⟩).1‖ ≤ _).trans hhd
        · have h1 : |gradient (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i -
              gradient (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y i| ≤
              ‖gradient (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y -
                gradient (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y‖ := by
            simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le
              (gradient (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y -
                gradient (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y) i
          exact h1.trans ((le_max_left _ _).trans ((le_max_right _ _).trans hhd))
        · have h1 : |hessianMatrix (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i j -
              hessianMatrix (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y i j| ≤
              ‖hessianMatrix (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y -
                hessianMatrix (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y‖ := by
            simpa [Real.norm_eq_abs, Matrix.sub_apply] using Matrix.norm_apply_le_norm
              (hessianMatrix (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y -
                hessianMatrix (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y)
          exact h1.trans ((le_max_right _ _).trans ((le_max_right _ _).trans hhd))
      let T_e : ℝ := (K_wm + 1) * ε_u + (M₂ * K_w1) * K_wm * h ^ ((α : ℝ) / 2)
      rw [hres_eq]
      have htri1 :
          |(∑ i : Fin n, ∑ j : Fin n,
              ((h⁻¹ * (a_fn i j y (s + h) - a_fn i j y s) - a_fn' i j y s) *
                hessianMatrix (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i j +
               a_fn' i j y s * (hessianMatrix (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i j -
                hessianMatrix (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y i j))) +
            (∑ i : Fin n,
              ((h⁻¹ * (b_fn i y (s + h) - b_fn i y s) - b_fn' i y s) *
                gradient (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i +
               b_fn' i y s * (gradient (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i -
                gradient (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y i))) +
            ((h⁻¹ * (c_fn y (s + h) - c_fn y s) - c_fn' y s) *
                w_m (slabMk y ⟨s + h, hsh_mem⟩) +
              c_fn' y s * (w_m (slabMk y ⟨s + h, hsh_mem⟩) - w_m (slabMk y ⟨s, hs_mem⟩))) +
            (h⁻¹ * (φ_fn y (s + h) - φ_fn y s) - φ_fn' y s)| ≤
          (∑ i : Fin n, ∑ j : Fin n,
              (|h⁻¹ * (a_fn i j y (s + h) - a_fn i j y s) - a_fn' i j y s| *
                |hessianMatrix (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i j| +
               |a_fn' i j y s| *
                |hessianMatrix (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i j -
                  hessianMatrix (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y i j|)) +
            (∑ i : Fin n,
              (|h⁻¹ * (b_fn i y (s + h) - b_fn i y s) - b_fn' i y s| *
                |gradient (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i| +
               |b_fn' i y s| *
                |gradient (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i -
                  gradient (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y i|)) +
            (|h⁻¹ * (c_fn y (s + h) - c_fn y s) - c_fn' y s| *
                |w_m (slabMk y ⟨s + h, hsh_mem⟩)| +
              |c_fn' y s| *
                |w_m (slabMk y ⟨s + h, hsh_mem⟩) - w_m (slabMk y ⟨s, hs_mem⟩)|) +
            |h⁻¹ * (φ_fn y (s + h) - φ_fn y s) - φ_fn' y s| :=
        (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
                  (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]))))
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
                (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])))))
            ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul]))))
          le_rfl)
      have htri2 :
          (∑ i : Fin n, ∑ j : Fin n,
              (|h⁻¹ * (a_fn i j y (s + h) - a_fn i j y s) - a_fn' i j y s| *
                |hessianMatrix (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i j| +
               |a_fn' i j y s| *
                |hessianMatrix (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i j -
                  hessianMatrix (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y i j|)) +
            (∑ i : Fin n,
              (|h⁻¹ * (b_fn i y (s + h) - b_fn i y s) - b_fn' i y s| *
                |gradient (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i| +
               |b_fn' i y s| *
                |gradient (fun z ↦ w_m (slabMk z ⟨s + h, hsh_mem⟩)) y i -
                  gradient (fun z ↦ w_m (slabMk z ⟨s, hs_mem⟩)) y i|)) +
            (|h⁻¹ * (c_fn y (s + h) - c_fn y s) - c_fn' y s| *
                |w_m (slabMk y ⟨s + h, hsh_mem⟩)| +
              |c_fn' y s| *
                |w_m (slabMk y ⟨s + h, hsh_mem⟩) - w_m (slabMk y ⟨s, hs_mem⟩)|) +
            |h⁻¹ * (φ_fn y (s + h) - φ_fn y s) - φ_fn' y s| ≤
          (∑ _i : Fin n, ∑ _j : Fin n, T_e) + (∑ _i : Fin n, T_e) + T_e + ε_u := by
        refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) hφ_d
        · refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ add_le_add ?_ ?_
          · exact (mul_le_mul (ha_d i j) ((hwm_jet_bd ⟨s + h, hsh_mem⟩).2.2 i j)
              (abs_nonneg _) hεu_pos.le).trans_eq (mul_comm _ _)
          · exact (mul_le_mul (ha'_bd i j) (hwm_diff_bd.2.2 i j) (abs_nonneg _)
              (mul_nonneg hM₂ hKw1_nn)).trans_eq (mul_assoc _ _ _).symm
        · refine Finset.sum_le_sum fun i _ ↦ add_le_add ?_ ?_
          · exact (mul_le_mul (hb_d i) ((hwm_jet_bd ⟨s + h, hsh_mem⟩).2.1 i)
              (abs_nonneg _) hεu_pos.le).trans_eq (mul_comm _ _)
          · exact (mul_le_mul (hb'_bd i) (hwm_diff_bd.2.1 i) (abs_nonneg _)
              (mul_nonneg hM₂ hKw1_nn)).trans_eq (mul_assoc _ _ _).symm
        · exact add_le_add
            ((mul_le_mul hc_d (hwm_jet_bd ⟨s + h, hsh_mem⟩).1
              (abs_nonneg _) hεu_pos.le).trans_eq (mul_comm _ _))
            ((mul_le_mul hc'_bd hwm_diff_bd.1 (abs_nonneg _)
              (mul_nonneg hM₂ hKw1_nn)).trans_eq (mul_assoc _ _ _).symm)
      refine (htri1.trans htri2).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        T_e, M_rhs]
      ring
  have hMrhs_nn : 0 ≤ M_rhs := add_nonneg (mul_nonneg (by positivity) (add_nonneg
    (mul_nonneg (by positivity) hεu_pos.le)
    (mul_nonneg (mul_nonneg (mul_nonneg hM₂ hKw1_nn) hKwm_nn) (Real.rpow_nonneg hh.le _))))
    hεu_pos.le
  have hbd := parabolic_dirichlet_abs_bound hQ.isOpen hQ.isBounded
    ha_pos hc_le (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hh.le _)) hMrhs_nn
    hδ_cont hδ_c2 hδ_dt hδ_init hδ_lat hδ_rhs x hx t₀ ht₀_mem
  have hbd' : |δ_h x t₀| ≤ Real.exp (M₁ * τ') * (‖timeDerivL w_m‖ * h ^ ((α : ℝ) / 2) +
      τ' * M_rhs) := by
    refine hbd.trans ?_
    rw [max_eq_left hM₁, sub_zero]
    exact mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht₀_mem.2 hM₁))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht₀_mem.2 hMrhs_nn))
      (add_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hh.le _))
        (mul_nonneg ht₀_mem.1 hMrhs_nn)) (Real.exp_pos _).le
  have hsub_ex : δ_h x t₀ =
      h⁻¹ * (timeExtension hτ₁.le w_m x (t₀ + h) - timeExtension hτ₁.le w_m x t₀) -
        w_next (slabMk x ⟨t₀, ht₀_mem.1, ht₀_mem.2.trans hτ'_lt.le⟩) := by
    simp only [δ_h, q_h,
      timeExtension_of_mem hτ₁.le w_next x ⟨t₀, ht₀_mem.1, ht₀_mem.2.trans hτ'_lt.le⟩]
  rw [hsub_ex] at hbd'
  refine hbd'.trans_eq ?_
  dsimp only [M_rhs, K_wm, K_w1, w_m]
  ring_nf

/-- Inductive (`m ≥ 1`) time-quotient uniqueness for parabolic Hölder exponent `α ∈ (0, 1]`:
identifies `w_next = timeDerivL (w_seq (Fin.last m))` on `closure Q × [0, τ₁]`. -/
public theorem timeDerivL_eq_of_linear_step {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q V_init : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsSmoothBoundedDomain Q)
    (hcl_V : closure Q ⊆ V_init)
    {Ω_jet V_jet : Set (EuclideanSpace ℝ (Fin n) × BootJet4 n)} (hΩ : IsOpen Ω_jet)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    (hF_cd : ContDiff ℝ ∞ F_ext) (hF_cs : HasCompactSupport F_ext)
    (hV_sub : V_jet ⊆ Ω_jet) (hF_eq : ∀ q ∈ V_jet, F_ext q = F q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hV_open_jet : IsOpen V_jet)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_sm : ∀ x ∈ V_init, ContDiffAt ℝ ∞ u₀ x)
    (hmem₀ : ∀ x ∈ V_init, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ V_jet)
    {τ₁ lam₁ Lam₁ : ℝ} (hτ₁ : 0 < τ₁) (hlam₁ : 0 < lam₁)
    (m : ℕ) (hm : 1 ≤ m)
    (w_seq : Fin (m + 1) → ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ₁)
    (w_next : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ₁)
    (hw0_par : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (fun R ↦ F_ext (x, (w_seq 0) (slabMk x t),
        gradient (fun y ↦ (w_seq 0) (slabMk y t)) x, R))
        (hessianMatrix (fun y ↦ (w_seq 0) (slabMk y t)) x)))
    (hw_init : ∀ j : Fin (m + 1), ∀ x ∈ closure Q,
      w_seq j (slabMk x ⟨0, left_mem_Icc.mpr hτ₁.le⟩) = uCoeff F u₀ j.val x)
    (hw_succ : ∀ j : Fin m, ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
      w_seq j.succ (slabMk x t) = timeDerivL (w_seq j.castSucc) (slabMk x t))
    (hw_m_bc : ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ₁,
      w_seq (Fin.last m) (slabMk x t) = 0)
    (hw_m_pde : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
      timeDerivL (w_seq (Fin.last m)) (slabMk x t) -
        (∑ i : Fin n, ∑ j : Fin n,
            fderiv ℝ F_ext (bootJetOf (w_seq 0) x t) (0, 0, 0, Matrix.single i j 1) *
              spatialSecondFDerivL (w_seq (Fin.last m)) (slabMk x t)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i : Fin n,
            fderiv ℝ F_ext (bootJetOf (w_seq 0) x t) (0, 0, EuclideanSpace.single i 1, 0) *
              spatialFDerivL (w_seq (Fin.last m)) (slabMk x t) (EuclideanSpace.single i 1) +
          fderiv ℝ F_ext (bootJetOf (w_seq 0) x t) (0, 1, 0, 0) *
            w_seq (Fin.last m) (slabMk x t)) =
        ΦStep F_ext m (fun i : Fin m ↦
          if i.val = 0 then bootJetOf (w_seq 0) x t
          else (0, jet4Of (w_seq ⟨i.val, by omega⟩) x t)))
    (hw_next_init : ∀ x ∈ closure Q,
      w_next (slabMk x ⟨0, left_mem_Icc.mpr hτ₁.le⟩) = uCoeff F u₀ (m + 1) x)
    (hw_next_bc : ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ₁, w_next (slabMk x t) = 0)
    (hw_next_pde : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
      timeDerivL w_next (slabMk x t) -
        (∑ i : Fin n, ∑ j : Fin n,
            fderiv ℝ F_ext (bootJetOf (w_seq 0) x t) (0, 0, 0, Matrix.single i j 1) *
              spatialSecondFDerivL w_next (slabMk x t)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i : Fin n,
            fderiv ℝ F_ext (bootJetOf (w_seq 0) x t) (0, 0, EuclideanSpace.single i 1, 0) *
              spatialFDerivL w_next (slabMk x t) (EuclideanSpace.single i 1) +
          fderiv ℝ F_ext (bootJetOf (w_seq 0) x t) (0, 1, 0, 0) * w_next (slabMk x t)) =
        ΦStep F_ext (m + 1) (fun i : Fin (m + 1) ↦
          if i.val = 0 then bootJetOf (w_seq 0) x t
          else (0, jet4Of (w_seq ⟨i.val, by omega⟩) x t))) :
    ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
      w_next (slabMk x t) = timeDerivL (w_seq (Fin.last m)) (slabMk x t) := by
  obtain ⟨_, M₁, M₂, _, hM₁, hM₂, _, hF_bd1, hF_bd2⟩ := exists_fderiv_global_bounds' hF_cd hF_cs
  have hmem_Ω : ∀ x ∈ V_init, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_jet := fun x hx ↦
    hV_sub (hmem₀ x hx)
  have hw_m_t0 : ∀ x ∈ closure Q,
      timeDerivL (w_seq (Fin.last m)) (slabMk x ⟨0, left_mem_Icc.mpr hτ₁.le⟩) =
        uCoeff F u₀ (m + 1) x := fun x hx ↦ by
    let t0 : Icc (0 : ℝ) τ₁ := ⟨0, left_mem_Icc.mpr hτ₁.le⟩
    have hgrad_hess_j : ∀ j : Fin (m + 1),
        gradient (fun y ↦ w_seq j (slabMk y t0)) x = gradient (uCoeff F u₀ j.val) x ∧
        hessianMatrix (fun y ↦ w_seq j (slabMk y t0)) x = hessianMatrix (uCoeff F u₀ j.val) x :=
      fun j ↦ by
        have h1 := eqOn_grad_hess_of_eqOn_closure hQ.isOpen
          (fun y _ ↦ (w_seq j |>.contDiff_spatialSlice t0).contDiffAt.of_le (by simp))
          (fun y hy ↦
            (contDiffAt_uCoeff hΩ hF_sm hu₀_sm hmem_Ω j.val (hcl_V hy)).of_le (by simp))
          (fun y hy ↦ hw_init j y hy)
        exact ⟨h1.1 x hx, h1.2 x hx⟩
    have hFeq_x : F_ext =ᶠ[𝓝 (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x)]
        fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
          Matrix (Fin n) (Fin n) ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2 :=
      Filter.eventually_of_mem (hV_open_jet.mem_nhds (hmem₀ x (hcl_V hx))) hF_eq
    have hu_phi := uCoeff_succ_eq_ΦStep hΩ hF_sm hF_cd hu₀_sm hmem_Ω (hcl_V hx) hFeq_x hm
    dsimp only at hu_phi
    have hpde0 := hw_m_pde x hx t0
    have hJ0 : bootJetOf (w_seq 0) x t0 = (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) := by
      rw [bootJetOf_apply, jet4Of_apply, hw_init 0 x hx, (hgrad_hess_j 0).1, (hgrad_hess_j 0).2]
      rfl
    have hvec_eq : (fun i : Fin m ↦
        if i.val = 0 then bootJetOf (w_seq 0) x t0
        else (0, jet4Of (w_seq ⟨i.val, by omega⟩) x t0)) =
        fun i : Fin m ↦ if i.val = 0 then (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x)
          else (0, uCoeff F u₀ i.val x, gradient (uCoeff F u₀ i.val) x,
            hessianMatrix (uCoeff F u₀ i.val) x) := by
      funext i
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte, hJ0]
      · simp only [hi0, ↓reduceIte, jet4Of_apply]
        rw [hw_init ⟨i.val, by omega⟩ x hx, (hgrad_hess_j ⟨i.val, by omega⟩).1,
          (hgrad_hess_j ⟨i.val, by omega⟩).2]
    have hlin_eq : (∑ i : Fin n, ∑ j : Fin n,
          fderiv ℝ F_ext (bootJetOf (w_seq 0) x t0) (0, 0, 0, Matrix.single i j 1) *
            spatialSecondFDerivL (w_seq (Fin.last m)) (slabMk x t0)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i : Fin n,
          fderiv ℝ F_ext (bootJetOf (w_seq 0) x t0) (0, 0, EuclideanSpace.single i 1, 0) *
            spatialFDerivL (w_seq (Fin.last m)) (slabMk x t0) (EuclideanSpace.single i 1) +
        fderiv ℝ F_ext (bootJetOf (w_seq 0) x t0) (0, 1, 0, 0) *
          w_seq (Fin.last m) (slabMk x t0)) =
        fderiv ℝ F_ext (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x)
          (0, uCoeff F u₀ m x, gradient (uCoeff F u₀ m) x, hessianMatrix (uCoeff F u₀ m) x) := by
      have hdecomp := clm_bootJet_decomp
        (fderiv ℝ F_ext (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x))
        (0, uCoeff F u₀ m x, gradient (uCoeff F u₀ m) x, hessianMatrix (uCoeff F u₀ m) x) rfl
      rw [hJ0, hdecomp]
      have hg_eq : ∀ i, spatialFDerivL (w_seq (Fin.last m)) (slabMk x t0)
            (EuclideanSpace.single i 1) = gradient (uCoeff F u₀ m) x i := fun i ↦ by
        have hgd : gradient (fun y ↦ w_seq (Fin.last m) (slabMk y t0)) x =
            gradOfCLM (spatialFDerivL (w_seq (Fin.last m)) (slabMk x t0)) := by
          rw [← gradOfCLM_fderiv, (w_seq (Fin.last m)).fderiv_eq]
        have h1 := (hgrad_hess_j (Fin.last m)).1
        rw [Fin.val_last] at h1
        rw [← h1, hgd, gradOfCLM_apply]
      have hh_eq : ∀ i j, spatialSecondFDerivL (w_seq (Fin.last m)) (slabMk x t0)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          hessianMatrix (uCoeff F u₀ m) x i j := fun i j ↦ by
        have h2 := (hgrad_hess_j (Fin.last m)).2
        rw [Fin.val_last] at h2
        rw [← h2, hessianMatrix_apply, (w_seq (Fin.last m)).fderiv_fderiv_eq]
      have h0_eq : w_seq (Fin.last m) (slabMk x t0) = uCoeff F u₀ m x := by
        have h0 := hw_init (Fin.last m) x hx
        rwa [Fin.val_last] at h0
      simp_rw [hg_eq, hh_eq, h0_eq]
    have hm_ne : m ≠ 0 := by omega
    rw [hu_phi]
    simp only [↓reduceIte, hm_ne]
    rw [← hvec_eq, ← hlin_eq]
    linarith [hpde0]
  let w_m := w_seq (Fin.last m)
  let ts : ℝ → Icc (0 : ℝ) τ₁ := fun s ↦ projIcc 0 τ₁ hτ₁.le s
  let q_arg := tlsQ hτ₁ w_seq
  let q_arg' := tlsQ' hτ₁ w_seq
  have hq_cont : ∀ i : Fin m, Continuous (uncurry (q_arg i)) := fun i ↦ by
    by_cases hi0 : i.val = 0
    · have heq : uncurry (q_arg i) = fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          (p.1, jet4Of (w_seq 0) p.1 (ts p.2)) := funext fun ⟨y, s⟩ ↦ by
        simp only [uncurry, q_arg, tlsQ, ts, hi0, ↓reduceIte, bootJetOf_apply]
      rw [heq]
      exact continuous_fst.prodMk (continuous_jet4Of_projIcc hτ₁ (w_seq 0))
    · have heq : uncurry (q_arg i) = fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          ((0 : EuclideanSpace ℝ (Fin n)), jet4Of (w_seq ⟨i.val, by omega⟩) p.1 (ts p.2)) :=
        funext fun ⟨y, s⟩ ↦ by
          simp only [uncurry, q_arg, tlsQ, ts, hi0, ↓reduceIte]
      rw [heq]
      exact continuous_const.prodMk (continuous_jet4Of_projIcc hτ₁ (w_seq ⟨i.val, by omega⟩))
  have hq'_cont : ∀ i : Fin m, Continuous (uncurry (q_arg' i)) := fun i ↦ by
    have heq : uncurry (q_arg' i) = fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ((0 : EuclideanSpace ℝ (Fin n)), jet4Of (w_seq ⟨i.val + 1, by omega⟩) p.1 (ts p.2)) :=
      funext fun ⟨y, s⟩ ↦ by
        simp only [uncurry, q_arg', tlsQ', ts]
    rw [heq]
    exact continuous_const.prodMk (continuous_jet4Of_projIcc hτ₁ (w_seq ⟨i.val + 1, by omega⟩))
  have h_to_metric : ∀ f : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × BootJet4 n,
      Continuous f →
      @Continuous (EuclideanSpace ℝ (Fin n) × ℝ) (EuclideanSpace ℝ (Fin n) × BootJet4 n) _
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace f := fun f hf ↦ by
    rw [continuous_iff_continuousAt]
    intro p₀
    change Filter.Tendsto f (𝓝 p₀) (@nhds (EuclideanSpace ℝ (Fin n) × BootJet4 n)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace (f p₀))
    rw [@Metric.tendsto_nhds (EuclideanSpace ℝ (Fin n) × BootJet4 n)
      (EuclideanSpace ℝ (Fin n) × ℝ)
      (inferInstance : PseudoMetricSpace (EuclideanSpace ℝ (Fin n) × BootJet4 n))]
    intro ε hε
    have h1 : ∀ᶠ p in 𝓝 p₀, dist (f p).1 (f p₀).1 < ε :=
      (Metric.tendsto_nhds.mp (continuous_fst.comp hf).continuousAt) ε hε
    have h2 : ∀ᶠ p in 𝓝 p₀, dist (f p).2.1 (f p₀).2.1 < ε :=
      (Metric.tendsto_nhds.mp (continuous_fst.comp (continuous_snd.comp hf)).continuousAt) ε hε
    have h3 : ∀ᶠ p in 𝓝 p₀, dist (f p).2.2.1 (f p₀).2.2.1 < ε :=
      (Metric.tendsto_nhds.mp
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hf))).continuousAt) ε hε
    have h4_all : ∀ᶠ p in 𝓝 p₀, ∀ i j : Fin n, |(f p).2.2.2 i j - (f p₀).2.2.2 i j| < ε :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
        have hcont_ij : Continuous (fun p ↦ (f p).2.2.2 i j) :=
          (continuous_apply j).comp ((continuous_apply i).comp
            (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hf))))
        simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hcont_ij.continuousAt) ε hε
    filter_upwards [h1, h2, h3, h4_all] with p hp1 hp2 hp3 hp4
    rw [dist_eq_norm, Prod.norm_def, max_lt_iff, Prod.norm_def, max_lt_iff, Prod.norm_def,
      max_lt_iff]
    refine ⟨by simpa [dist_eq_norm] using hp1, by simpa [dist_eq_norm] using hp2,
      by simpa [dist_eq_norm] using hp3, ?_⟩
    exact (Matrix.norm_lt_iff hε).mpr fun i j ↦ by
      change |(f p).2.2.2 i j - (f p₀).2.2.2 i j| < ε
      exact hp4 i j
  have hq_cont_m : ∀ i : Fin m,
      @Continuous (EuclideanSpace ℝ (Fin n) × ℝ) (EuclideanSpace ℝ (Fin n) × BootJet4 n) _
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace (uncurry (q_arg i)) := fun i ↦
    h_to_metric _ (hq_cont i)
  have hq'_cont_m : ∀ i : Fin m,
      @Continuous (EuclideanSpace ℝ (Fin n) × ℝ) (EuclideanSpace ℝ (Fin n) × BootJet4 n) _
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace (uncurry (q_arg' i)) := fun i ↦
    h_to_metric _ (hq'_cont i)
  have hq_deriv : ∀ i : Fin m, ∀ y ∈ closure Q, ∀ s ∈ Icc (0 : ℝ) τ₁,
      HasDerivWithinAt (q_arg i y) (q_arg' i y s) (Icc 0 τ₁) s := fun i y hy s hs ↦ by
    have hd_jet : HasDerivWithinAt
        (fun r : ℝ ↦ jet4Of (w_seq i.castSucc) y (ts r))
        (jet4Of (w_seq i.succ) y ⟨s, hs⟩) (Icc 0 τ₁) s :=
      hasDerivWithinAt_jet4Of_of_timeDerivL_eq hα₀ hQ hτ₁ (hw_succ i) hy s hs
    have hts_s : ts s = ⟨s, hs⟩ := projIcc_of_mem hτ₁.le hs
    by_cases hi0 : i.val = 0
    · have h0_eq : i.castSucc = 0 := Fin.ext hi0
      have h1_eq : i.succ = ⟨i.val + 1, by omega⟩ := rfl
      have hfn : q_arg i y = fun r ↦ (y, jet4Of (w_seq i.castSucc) y (ts r)) := funext fun r ↦ by
        simp only [q_arg, tlsQ, ts, hi0, ↓reduceIte, h0_eq, bootJetOf_apply]
      have hrhs : q_arg' i y s = (0, jet4Of (w_seq i.succ) y ⟨s, hs⟩) := by
        simp only [q_arg', tlsQ', ts, hts_s, h1_eq]
      rw [hfn, hrhs]
      exact (hasDerivWithinAt_const s (Icc 0 τ₁) y).prodMk hd_jet
    · have hcast_eq : i.castSucc = ⟨i.val, by omega⟩ := rfl
      have h1_eq : i.succ = ⟨i.val + 1, by omega⟩ := rfl
      have hfn : q_arg i y = fun r ↦
          ((0 : EuclideanSpace ℝ (Fin n)), jet4Of (w_seq i.castSucc) y (ts r)) :=
        funext fun r ↦ by
          simp only [q_arg, tlsQ, ts, hi0, ↓reduceIte, hcast_eq]
      have hrhs : q_arg' i y s = (0, jet4Of (w_seq i.succ) y ⟨s, hs⟩) := by
        simp only [q_arg', tlsQ', ts, hts_s, h1_eq]
      rw [hfn, hrhs]
      exact (hasDerivWithinAt_const s (Icc 0 τ₁) (0 : EuclideanSpace ℝ (Fin n))).prodMk hd_jet
  let i0 : Fin m := ⟨0, hm⟩
  let G := tlsG F_ext hτ₁ hm w_seq
  let G' := tlsG' F_ext hτ₁ hm w_seq
  have hG'_cont : ContinuousOn (uncurry G') (closure Q ×ˢ Icc 0 τ₁) := by
    have ha'_c : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (G' p.1 p.2).1) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        continuous_fderiv2_eval hF_cd (hq_cont_m i0) (hq'_cont_m i0)
          ((0, 0, 0, Matrix.single i j (1 : ℝ)) : EuclideanSpace ℝ (Fin n) × BootJet4 n)
    have hb'_c : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (G' p.1 p.2).2.1) :=
      continuous_pi fun i ↦
        continuous_fderiv2_eval hF_cd (hq_cont_m i0) (hq'_cont_m i0)
          ((0, 0, EuclideanSpace.single i (1 : ℝ), 0) : EuclideanSpace ℝ (Fin n) × BootJet4 n)
    have hc'_c : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (G' p.1 p.2).2.2.1) :=
      continuous_fderiv2_eval hF_cd (hq_cont_m i0) (hq'_cont_m i0)
        ((0, (1 : ℝ), 0, 0) : EuclideanSpace ℝ (Fin n) × BootJet4 n)
    have hφ'_c : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (G' p.1 p.2).2.2.2) :=
      continuous_fderiv_eval_pi (contDiff_ΦStep hF_cd m)
        (fun i ↦ hq_cont_m i) (fun i ↦ hq'_cont_m i)
    exact (ha'_c.prodMk (hb'_c.prodMk (hc'_c.prodMk hφ'_c))).continuousOn
  have hG_deriv : ∀ y ∈ closure Q, ∀ s ∈ Icc (0 : ℝ) τ₁,
      HasDerivWithinAt (G y) (G' y s) (Icc 0 τ₁) s := fun y hy s hs ↦ by
    have ha_d : HasDerivWithinAt (fun r i j ↦ (G y r).1 i j) (fun i j ↦ (G' y s).1 i j)
        (Icc 0 τ₁) s := by
      rw [hasDerivWithinAt_pi]; intro i; rw [hasDerivWithinAt_pi]; intro j
      exact hasDerivWithinAt_fderiv_eval_const hF_cd (hq_deriv i0 y hy s hs)
        ((0, 0, 0, Matrix.single i j (1 : ℝ)) : EuclideanSpace ℝ (Fin n) × BootJet4 n)
    have hb_d : HasDerivWithinAt (fun r i ↦ (G y r).2.1 i) (fun i ↦ (G' y s).2.1 i)
        (Icc 0 τ₁) s := by
      rw [hasDerivWithinAt_pi]; intro i
      exact hasDerivWithinAt_fderiv_eval_const hF_cd (hq_deriv i0 y hy s hs)
        ((0, 0, EuclideanSpace.single i (1 : ℝ), 0) : EuclideanSpace ℝ (Fin n) × BootJet4 n)
    have hc_d : HasDerivWithinAt (fun r ↦ (G y r).2.2.1) (G' y s).2.2.1 (Icc 0 τ₁) s :=
      hasDerivWithinAt_fderiv_eval_const hF_cd (hq_deriv i0 y hy s hs)
        ((0, (1 : ℝ), 0, 0) : EuclideanSpace ℝ (Fin n) × BootJet4 n)
    have hφ_d : HasDerivWithinAt (fun r ↦ (G y r).2.2.2) (G' y s).2.2.2 (Icc 0 τ₁) s :=
      ((contDiff_ΦStep hF_cd m).differentiable (by simp) _).hasFDerivAt.comp_hasDerivWithinAt s
        (hasDerivWithinAt_pi.mpr fun i ↦ hq_deriv i y hy s hs)
    exact ha_d.prodMk (hb_d.prodMk (hc_d.prodMk hφ_d))
  have hF_bd1_pt : ∀ q : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      |fderiv ℝ F_ext q (0, 1, 0, 0)| ≤ M₁ := fun q ↦ by
    have h10 : ‖((0, (1 : ℝ), 0, 0) : EuclideanSpace ℝ (Fin n) × BootJet4 n)‖ ≤ 1 := by
      simp [Prod.norm_def]
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ F_ext q).le_opNorm _).trans
      ((mul_le_mul (hF_bd1 q) h10 (norm_nonneg _) hM₁).trans_eq (mul_one _))
  have hf2_bd_pt : ∀ q v₁ v₂ : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      |fderiv ℝ (fderiv ℝ F_ext) q v₁ v₂| ≤ M₂ * ‖v₁‖ * ‖v₂‖ :=
    fderiv2_norm_le hF_bd2
  have hIco : ∀ x ∈ closure Q, ∀ t₀ : ℝ, ∀ ht₀ : t₀ ∈ Ico (0 : ℝ) τ₁,
      w_next (slabMk x ⟨t₀, Ico_subset_Icc_self ht₀⟩) =
        timeDerivL w_m (slabMk x ⟨t₀, Ico_subset_Icc_self ht₀⟩) := by
    intro x hx t₀ ht₀
    let τ' : ℝ := max ((t₀ + τ₁) / 2) (τ₁ / 2)
    have hτ'_pos : 0 < τ' := lt_of_lt_of_le (half_pos hτ₁) (le_max_right _ _)
    have hτ'_lt : τ' < τ₁ := max_lt (by linarith [ht₀.2]) (by linarith)
    have ht₀_mem : t₀ ∈ Icc 0 τ' := ⟨ht₀.1, le_trans (by linarith [ht₀.2]) (le_max_left _ _)⟩
    suffices h_eps : ∀ η > 0,
        |timeDerivL w_m (slabMk x ⟨t₀, Ico_subset_Icc_self ht₀⟩) -
          w_next (slabMk x ⟨t₀, Ico_subset_Icc_self ht₀⟩)| ≤ η by
      by_contra hne
      have hpos : 0 < |timeDerivL w_m (slabMk x ⟨t₀, Ico_subset_Icc_self ht₀⟩) -
          w_next (slabMk x ⟨t₀, Ico_subset_Icc_self ht₀⟩)| :=
        abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
      linarith [h_eps _ (half_pos hpos)]
    intro η hη
    let K_w1 : ℝ := ((n : ℝ) + 2) * ‖w_seq ⟨1, by omega⟩‖
    let K_wm : ℝ := ((n : ℝ) + 6) * ‖w_m‖
    have hKw1_nn : 0 ≤ K_w1 := by positivity
    have hKwm_nn : 0 ≤ K_wm := by positivity
    let C_exp : ℝ := Real.exp (M₁ * τ')
    have hCexp_pos : 0 < C_exp := Real.exp_pos _
    let C_u : ℝ := C_exp * τ' * (((n : ℝ) ^ 2 + n + 1) * (K_wm + 1) + 1) + 1
    have hCu_pos : 0 < C_u := by positivity
    let ε_u : ℝ := η / (3 * C_u)
    have hεu_pos : 0 < ε_u := div_pos hη (by positivity)
    obtain ⟨δ_u, hδu_pos, hδu⟩ := uniform_diffQuot_tendsto_of_hasDerivWithinAt
      hQ.isCompact_closure hG'_cont hG_deriv ε_u hεu_pos
    let C_t : ℝ := C_exp * (‖timeDerivL w_m‖ + τ' * ((n : ℝ) ^ 2 + n + 1) * (M₂ * K_w1) * K_wm) + 1
    have hCt_pos : 0 < C_t := by positivity
    have hα_pos : (0 : ℝ) < α := hα₀
    let h_cap : ℝ := min (min (δ_u / 2) ((τ₁ - τ') / 2)) ((η / (3 * C_t)) ^ (2 / (α : ℝ)))
    have hh_cap : 0 < h_cap := lt_min (lt_min (half_pos hδu_pos) (by linarith))
      (Real.rpow_pos_of_pos (by positivity) _)
    have hstep_bd : ∀ {h : ℝ}, 0 < h → h ≤ h_cap →
        |h⁻¹ * (timeExtension hτ₁.le w_m x (t₀ + h) - timeExtension hτ₁.le w_m x t₀) -
          w_next (slabMk x ⟨t₀, Ico_subset_Icc_self ht₀⟩)| ≤ 2 * η / 3 := fun {h} hh hh_le ↦ by
      have hh_δu : h < δ_u := by
        have h1 : h ≤ δ_u / 2 := hh_le.trans ((min_le_left _ _).trans (min_le_left _ _))
        linarith
      have hh_τ : h < τ₁ - τ' := by
        have h1 : h ≤ (τ₁ - τ') / 2 := hh_le.trans ((min_le_left _ _).trans (min_le_right _ _))
        linarith
      have hh_lt_min : h < min δ_u (τ₁ - τ') := lt_min hh_δu hh_τ
      have hh_pow : h ^ ((α : ℝ) / 2) ≤ η / (3 * C_t) := by
        have h1 : h ≤ (η / (3 * C_t)) ^ (2 / (α : ℝ)) := hh_le.trans (min_le_right _ _)
        calc h ^ ((α : ℝ) / 2)
            ≤ ((η / (3 * C_t)) ^ (2 / (α : ℝ))) ^ ((α : ℝ) / 2) :=
              Real.rpow_le_rpow hh.le h1 (by positivity)
          _ = (η / (3 * C_t)) ^ ((2 / (α : ℝ)) * ((α : ℝ) / 2)) := by
              rw [← Real.rpow_mul (by positivity)]
          _ = η / (3 * C_t) := by
              rw [div_mul_div_cancel₀ hα_pos.ne', div_self two_ne_zero, Real.rpow_one]
      have hbd' := timeLinearStep_hstep_bd hα₁ hQ hF_cd hτ₁ hm w_seq w_next
        (fun y hy s ξ ↦ by
          rw [toQuadraticForm'_eq_doubleSum]
          exact (mul_nonneg hlam₁.le (sq_nonneg _)).trans
            (((isUniformlyParabolicMatrix_iff).mp (hw0_par y hy s)).2.2.2 ξ |>.1))
        hw_m_bc hw_m_pde
        (fun y hy ↦ by rw [hw_next_init y hy, hw_m_t0 y hy]) hw_next_bc hw_next_pde
        hM₁ hM₂ hF_bd1_pt hf2_bd_pt hx hτ'_pos hτ'_lt ht₀_mem hεu_pos hδu hh hh_lt_min hh_τ
      have hbd_u : C_exp * (τ' * (((n : ℝ) ^ 2 + n + 1) * (K_wm + 1) * ε_u + ε_u)) ≤ η / 3 := by
        calc C_exp * (τ' * (((n : ℝ) ^ 2 + n + 1) * (K_wm + 1) * ε_u + ε_u))
            = (C_exp * τ' * (((n : ℝ) ^ 2 + n + 1) * (K_wm + 1) + 1)) * ε_u := by ring
          _ ≤ C_u * ε_u := by gcongr; dsimp only [C_u]; linarith
          _ = η / 3 := by dsimp only [ε_u]; field_simp [hCu_pos.ne']
      have hbd_t : C_exp * (‖timeDerivL w_m‖ * h ^ ((α : ℝ) / 2) +
            τ' * (((n : ℝ) ^ 2 + n + 1) * ((M₂ * K_w1) * K_wm * h ^ ((α : ℝ) / 2)))) ≤ η / 3 := by
        calc C_exp * (‖timeDerivL w_m‖ * h ^ ((α : ℝ) / 2) +
              τ' * (((n : ℝ) ^ 2 + n + 1) * ((M₂ * K_w1) * K_wm * h ^ ((α : ℝ) / 2))))
            = (C_exp * (‖timeDerivL w_m‖ +
                τ' * ((n : ℝ) ^ 2 + n + 1) * (M₂ * K_w1) * K_wm)) * h ^ ((α : ℝ) / 2) := by ring
          _ ≤ C_t * h ^ ((α : ℝ) / 2) := by gcongr; dsimp only [C_t]; linarith
          _ ≤ C_t * (η / (3 * C_t)) := mul_le_mul_of_nonneg_left hh_pow hCt_pos.le
          _ = η / 3 := by field_simp [hCt_pos.ne']
      refine hbd'.trans ?_
      have h_eq : Real.exp (M₁ * τ') * (‖timeDerivL (w_seq (Fin.last m))‖ * h ^ ((α : ℝ) / 2) +
            τ' * (((n : ℝ) ^ 2 + n + 1) * ((‖w_seq (Fin.last m)‖ * ((n : ℝ) + 6) + 1) * ε_u +
              (M₂ * (((n : ℝ) + 2) * ‖w_seq ⟨1, by omega⟩‖)) *
                (((n : ℝ) + 6) * ‖w_seq (Fin.last m)‖) * h ^ ((α : ℝ) / 2)) + ε_u)) =
          C_exp * (‖timeDerivL w_m‖ * h ^ ((α : ℝ) / 2) +
            τ' * (((n : ℝ) ^ 2 + n + 1) * ((M₂ * K_w1) * K_wm * h ^ ((α : ℝ) / 2)))) +
          C_exp * (τ' * (((n : ℝ) ^ 2 + n + 1) * (K_wm + 1) * ε_u + ε_u)) := by
        dsimp only [C_exp, K_w1, K_wm, w_m]; ring
      rw [h_eq]
      calc _ ≤ η / 3 + η / 3 := add_le_add hbd_t hbd_u
        _ = 2 * η / 3 := by ring
    have hd_lim : Tendsto (fun h : ℝ ↦
          h⁻¹ * (timeExtension hτ₁.le w_m x (t₀ + h) - timeExtension hτ₁.le w_m x t₀))
        (𝓝[>] 0) (𝓝 (timeDerivL w_m (slabMk x ⟨t₀, Ico_subset_Icc_self ht₀⟩))) := by
      have htend_shift : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝[>] (0 : ℝ))
          (𝓝[Icc 0 τ₁ \ {t₀}] t₀) := by
        have h_add : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝[>] (0 : ℝ)) (𝓝 t₀) := by
          simpa using (tendsto_const_nhds (x := t₀)).add
            ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
        refine tendsto_nhdsWithin_iff.mpr ⟨h_add, ?_⟩
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr ht₀.2))] with h hh1 hh2
        simp only [Set.mem_Ioi, Set.mem_Iio] at hh1 hh2
        exact ⟨⟨by linarith [ht₀.1, hh1], by linarith⟩, ne_of_gt (by linarith)⟩
      have hd := (hasDerivWithinAt_iff_tendsto_slope.mp
        (w_m.hasTimeDerivWithinAt x ⟨t₀, Ico_subset_Icc_self ht₀⟩)).comp htend_shift
      simpa [Function.comp_def, slope_def_module, smul_eq_mul, add_sub_cancel_left] using hd
    have h_ev_bd : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        |h⁻¹ * (timeExtension hτ₁.le w_m x (t₀ + h) - timeExtension hτ₁.le w_m x t₀) -
          w_next (slabMk x ⟨t₀, Ico_subset_Icc_self ht₀⟩)| ≤ 2 * η / 3 := by
      have h_mem : Ioo (0 : ℝ) h_cap ∈ 𝓝[>] (0 : ℝ) :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hh_cap))
      exact Filter.eventually_of_mem h_mem fun h hh ↦ hstep_bd hh.1 hh.2.le
    have hlim_bd : |timeDerivL w_m (slabMk x ⟨t₀, Ico_subset_Icc_self ht₀⟩) -
          w_next (slabMk x ⟨t₀, Ico_subset_Icc_self ht₀⟩)| ≤ 2 * η / 3 :=
      le_of_tendsto (hd_lim.sub tendsto_const_nhds).abs h_ev_bd
    linarith
  intro x hx t
  rcases lt_or_eq_of_le t.property.2 with hlt | heq
  · exact hIco x hx t.val ⟨t.property.1, hlt⟩
  · have hcl : t.val ∈ closure (Ico (0 : ℝ) τ₁) := by
      rw [closure_Ico hτ₁.ne]; exact ⟨t.property.1, t.property.2⟩
    have hc1 : ContinuousWithinAt (fun s : ℝ ↦ w_next (slabMk x (projIcc 0 τ₁ hτ₁.le s)))
        (Ico 0 τ₁) t.val := by
      simpa only [Function.comp_def, id_eq, timeExtension_def] using
        ((continuous_timeExtension hτ₁.le (valueL w_next).continuous).comp
          (continuous_id.prodMk continuous_const)).continuousWithinAt
    have hc2 : ContinuousWithinAt (fun s : ℝ ↦ timeDerivL w_m (slabMk x (projIcc 0 τ₁ hτ₁.le s)))
        (Ico 0 τ₁) t.val := by
      simpa only [Function.comp_def, id_eq, timeExtension_def] using
        ((continuous_timeExtension hτ₁.le (timeDerivL w_m).continuous).comp
          (continuous_id.prodMk continuous_const)).continuousWithinAt
    have heq_on : EqOn
        (fun s : ℝ ↦ w_next (slabMk x (projIcc 0 τ₁ hτ₁.le s)))
        (fun s : ℝ ↦ timeDerivL w_m (slabMk x (projIcc 0 τ₁ hτ₁.le s)))
        (Ico 0 τ₁) := fun s hs ↦ by
      dsimp only
      have hpr : projIcc 0 τ₁ hτ₁.le s = ⟨s, Ico_subset_Icc_self hs⟩ :=
        projIcc_of_mem hτ₁.le (Ico_subset_Icc_self hs)
      rw [hpr]; exact hIco x hx s hs
    have hne : (𝓝[Ico 0 τ₁] t.val).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hres := tendsto_nhds_unique hc1 (hc2.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦
      (heq_on hs).symm))
    have hpr_t : projIcc 0 τ₁ hτ₁.le t.val = t := projIcc_of_mem hτ₁.le t.property
    simpa only [hpr_t] using hres

end LinearTimeQuotient

end PaperLib.Analysis.PDE

end
