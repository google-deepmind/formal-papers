module

public import PaperLib.Probability.RandomMatrixUniversality.AiryFredholm
public import PaperLib.Probability.RandomMatrixUniversality.BBP.AiryContour
public import PaperLib.Probability.RandomMatrixUniversality.BBP.AiryDecay
public import PaperLib.Probability.RandomMatrixUniversality.BBP.AiryHankelSign
public import PaperLib.Probability.RandomMatrixUniversality.BBP.FredholmKernel

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Airy Fredholm Determinants and Ferrari--Spohn Factorization (under standard Lean axioms)

This module re-exports the (under standard Lean axioms) Airy vertical-line contour integrals
(`AiryContour`), exponential and super-exponential decay bounds (`AiryDecay`), general Fredholm
determinant machinery and continuity of `F₂` and `F₁` (`FredholmKernel`), nonnegativity of
`F₁` (`AiryHankelSign`), and the canonical Ferrari--Spohn rank-one perturbed Airy kernel
`ProbabilityTheory.airyGOERankOneKernel` (`AiryFredholm`), and proves the exact Ferrari--Spohn
rank-one Fredholm factorization `airyGOERankOneDet s = (tracyWidomGOECdf s) ^ 2` for `s : ℝ`.

## Main declarations

* `ProbabilityTheory.airyGOERankOneKernel`, `ProbabilityTheory.airyGOERankOneDet`: the
  Ferrari--Spohn rank-one perturbed Airy kernel and its Fredholm determinant on `(s, ∞)`.
* `ProbabilityTheory.airyGOERankOneDet_eq_sq`: `airyGOERankOneDet s = (tracyWidomGOECdf s) ^ 2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace ProbabilityTheory

/-- The Fredholm determinant `det(I - (K_Ai + |Ai⟩⟨1 - ∫_·^∞ Ai|))_{L²(s, ∞)}`. -/
def airyGOERankOneDet (s : ℝ) : ℝ :=
  bbpFredDet airyGOERankOneKernel s

/-- Definitional expansion of `ProbabilityTheory.airyGOERankOneDet`. -/
theorem airyGOERankOneDet_def (s : ℝ) :
    airyGOERankOneDet s = bbpFredDet airyGOERankOneKernel s := (rfl)

private lemma bbpFredDet_eq_measureFredholmDet (K : ℝ → ℝ → ℝ) (s : ℝ) :
    bbpFredDet K s = measureFredholmDet (volume.restrict (Set.Ioi s)) K := by
  rw [bbpFredDet_def, measureFredholmDet_def]
  congr 1; funext k; congr 1
  rw [bbp_fhTerm_def, measureFredholmTerm_def]
  congr 1
  change (Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))).restrict
      (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s)) = _
  exact Measure.restrict_pi_pi (μ := fun _ : Fin k ↦ (volume : Measure ℝ))
    (fun _ ↦ Set.Ioi s)

/-- **Ferrari--Spohn rank-one Fredholm factorization**: for every `s : ℝ`,
`airyGOERankOneDet s = (tracyWidomGOECdf s) ^ 2`. -/
theorem airyGOERankOneDet_eq_sq (s : ℝ) :
    airyGOERankOneDet s = (tracyWidomGOECdf s) ^ 2 := by
  have heq : tracyWidomGOECdf s = airyHankelCdf s := by
    rw [tracyWidomGOECdf_def, airyHankelCdf_eq_series]
    simp_rw [airyHankelFredholmTerm_def]
  rw [airyGOERankOneDet_def, bbpFredDet_eq_measureFredholmDet,
    measureFredholmDet_airyGOERankOneKernel_eq_sq, heq]

end ProbabilityTheory
