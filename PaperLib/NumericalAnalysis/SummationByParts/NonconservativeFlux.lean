module

public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Nonconservative Fluctuation-Form Fluxes and Curvilinear Summation-by-Parts Operators

This module develops the discrete entropy and well-balancedness theory for hyperbolic PDE systems
in nonconservative fluctuation form,
$$\partial_t u + \sum_{l=1}^d (\partial_{x_l} f_l(u) + H_l(u)\,\partial_{x_l} g_l(u)) = 0,$$
discretized by two-point conservative numerical fluxes `fNum` paired with nonconservative matrix
evaluations `HNum`, both in three-point finite-volume fluctuation form and in arbitrary spatial
dimension `d` on curvilinear tensor-product summation-by-parts (SBP) grids under standard Lean
axioms.

## Main declarations

* **Generalized Tadmor condition**: `nonconsTadmorLHS`, `IsNonconsEntropyConservative`,
  `IsNonconsEntropyStable`, `isNonconsEntropyConservative_zero_iff`,
  `isNonconsEntropyStable_zero_iff`, `nonconsTadmorLHS_entropyStableFlux`,
  `isNonconsEntropyStable_entropyStableFlux`.
* **Finite-volume fluctuation residual and Tadmor characterizations**: `fvNonconsFluxDiff`,
  `nonconsNumericalEntropyFlux`, `isConsistentFlux_nonconsNumericalEntropyFlux`,
  `dotProduct_fvNonconsFluxDiff_sub_entropyFlux`, `exists_consistent_entropyFlux_eq_iff_tadmor`,
  `exists_consistent_entropyFlux_le_iff_tadmor`.
* **Finite-volume well-balancedness**: `fvNonconsFluxDiff_eq_zero_iff`.
* **Curvilinear SBP nonconservative volume operators, face pairing, and 2D Kopriva metrics**:
  `curvilinearNonconsDiffDir`, `curvilinearNonconsDiff`, `curvilinearVolTerm`,
  `curvilinearVolTerm_eq_zero_of_wellBalanced`, `tensorInner_curvilinearVolTerm_eq_boundary`,
  `nonconsOneSidedFaceTerm`, `nonconsOneSidedFaceTerm_add_flip`, `tensorDiff_comm`,
  `koprivaMetric2D`, `satisfiesMetricIdentities_kopriva2D`, `sum_mul_skew_eq_sum_lt`.
* **Three-component potential-flow witnesses and sharpness counterexamples**:
  `potentialFlowFlux`, `potentialFlowMat`, `potentialFlowState`, `potentialFlowEntropy`,
  `potentialFlowEntropyVar`, `potentialFlowEntropyFlux`, `potentialFlowECFlux`,
  `potentialFlowECMat`, `bernoulliEquilibrium`, `fluxPotential_potentialFlow`,
  `hasFDerivAt_potentialFlowEntropy`, `isNonconsEntropyConservative_potentialFlow`,
  `not_isNonconsEntropyConservative_potentialFlow_zeroMat`,
  `isNonconsEntropyStable_potentialFlow_diss`,
  `not_isNonconsEntropyStable_potentialFlow_antiDiss`, `potentialFlow_wellBalanced_bernoulli`,
  `fvNonconsFluxDiff_potentialFlow_bernoulli_eq_zero`,
  `curvilinearVolTerm_potentialFlow_kopriva2D_eq_zero`.

## References

* Marco Artiano, Kieran Ricardo, Oswald Knoth, Peter Spichtinger, Hendrik Ranocha,
  *Entropy-Stable and Well-Balanced Discontinuous Galerkin Methods for the Compressible Euler
  Equations in Vector-Invariant Form*, arXiv:2610.05820 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace NumericalAnalysis.SummationByParts

open scoped Matrix

/-! ### 1. Generalized Tadmor Fluctuation Form for Nonconservative Hyperbolic Systems -/

section NonconsTadmor

variable {m r : ℕ}
variable {Ω Ω' : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
  {w : (Fin m → ℝ) → (Fin m → ℝ)} {H : (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ}
  {g : (Fin m → ℝ) → (Fin r → ℝ)} {fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
  {HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ}

/-- Left-hand side of the generalized Tadmor shuffle condition for `(fNum, HNum)` acting on `g`:
`(w uR - w uL) ⬝ᵥ fNum uL uR - ((2⁻¹ : ℝ) • (w uL + w uR)) ⬝ᵥ (HNum uL uR *ᵥ (g uR - g uL))`. -/
noncomputable def nonconsTadmorLHS (w : (Fin m → ℝ) → (Fin m → ℝ))
    (g : (Fin m → ℝ) → (Fin r → ℝ)) (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) (uL uR : Fin m → ℝ) : ℝ :=
  (w uR - w uL) ⬝ᵥ fNum uL uR - ((2⁻¹ : ℝ) • (w uL + w uR)) ⬝ᵥ (HNum uL uR *ᵥ (g uR - g uL))

theorem nonconsTadmorLHS_def (w : (Fin m → ℝ) → (Fin m → ℝ)) (g : (Fin m → ℝ) → (Fin r → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) :
    nonconsTadmorLHS w g fNum HNum = fun uL uR ↦
      (w uR - w uL) ⬝ᵥ fNum uL uR -
        ((2⁻¹ : ℝ) • (w uL + w uR)) ⬝ᵥ (HNum uL uR *ᵥ (g uR - g uL)) := by
  rfl

@[simp, grind =]
theorem nonconsTadmorLHS_apply (w : (Fin m → ℝ) → (Fin m → ℝ)) (g : (Fin m → ℝ) → (Fin r → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) (uL uR : Fin m → ℝ) :
    nonconsTadmorLHS w g fNum HNum uL uR =
      (w uR - w uL) ⬝ᵥ fNum uL uR -
        ((2⁻¹ : ℝ) • (w uL + w uR)) ⬝ᵥ (HNum uL uR *ᵥ (g uR - g uL)) := by
  rfl

/-- On identical left and right states, `nonconsTadmorLHS` vanishes. -/
theorem nonconsTadmorLHS_self (w : (Fin m → ℝ) → (Fin m → ℝ)) (g : (Fin m → ℝ) → (Fin r → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) (u : Fin m → ℝ) :
    nonconsTadmorLHS w g fNum HNum u u = 0 := by
  simp [nonconsTadmorLHS_apply]

/-- Skew-symmetry of `nonconsTadmorLHS` under swapping `uL` and `uR` when `fNum` and `HNum`
are symmetric at `(uL, uR)`. -/
theorem nonconsTadmorLHS_symm {uL uR : Fin m → ℝ}
    (hf : fNum uL uR = fNum uR uL) (hH : HNum uL uR = HNum uR uL) :
    nonconsTadmorLHS w g fNum HNum uR uL = -nonconsTadmorLHS w g fNum HNum uL uR := by
  rw [nonconsTadmorLHS_apply, nonconsTadmorLHS_apply, ← hf, ← hH]
  have hw : w uL - w uR = -(w uR - w uL) := by abel
  have hg : g uL - g uR = -(g uR - g uL) := by abel
  rw [hw, hg, add_comm (w uR) (w uL), Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]; ring

/-- A pair `(fNum, HNum)` is **nonconservative entropy-conservative** on `Ω` if `fNum` and `HNum`
are consistent and symmetric on `Ω`, and `nonconsTadmorLHS` equals the jump of `fluxPotential`. -/
def IsNonconsEntropyConservative (Ω : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (H : (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) (g : (Fin m → ℝ) → (Fin r → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) : Prop :=
  IsConsistentFlux Ω f fNum ∧ IsSymmetricFlux Ω fNum ∧
    IsConsistentFlux Ω H HNum ∧ IsSymmetricFlux Ω HNum ∧
    ∀ uL ∈ Ω, ∀ uR ∈ Ω,
      nonconsTadmorLHS w g fNum HNum uL uR = fluxPotential f F w uR - fluxPotential f F w uL

theorem isNonconsEntropyConservative_def (Ω : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (H : (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) (g : (Fin m → ℝ) → (Fin r → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) :
    IsNonconsEntropyConservative Ω f F w H g fNum HNum =
      (IsConsistentFlux Ω f fNum ∧ IsSymmetricFlux Ω fNum ∧
        IsConsistentFlux Ω H HNum ∧ IsSymmetricFlux Ω HNum ∧
        ∀ uL ∈ Ω, ∀ uR ∈ Ω,
          nonconsTadmorLHS w g fNum HNum uL uR =
            fluxPotential f F w uR - fluxPotential f F w uL) := by
  rfl

theorem isNonconsEntropyConservative_iff (Ω : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (H : (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) (g : (Fin m → ℝ) → (Fin r → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) :
    IsNonconsEntropyConservative Ω f F w H g fNum HNum ↔
      IsConsistentFlux Ω f fNum ∧ IsSymmetricFlux Ω fNum ∧
        IsConsistentFlux Ω H HNum ∧ IsSymmetricFlux Ω HNum ∧
        ∀ uL ∈ Ω, ∀ uR ∈ Ω,
          nonconsTadmorLHS w g fNum HNum uL uR =
            fluxPotential f F w uR - fluxPotential f F w uL := by
  rfl

theorem IsNonconsEntropyConservative.isConsistent_flux
    (h : IsNonconsEntropyConservative Ω f F w H g fNum HNum) : IsConsistentFlux Ω f fNum := h.1

theorem IsNonconsEntropyConservative.isSymmetric_flux
    (h : IsNonconsEntropyConservative Ω f F w H g fNum HNum) : IsSymmetricFlux Ω fNum := h.2.1

theorem IsNonconsEntropyConservative.isConsistent_mat
    (h : IsNonconsEntropyConservative Ω f F w H g fNum HNum) :
    IsConsistentFlux Ω H HNum := h.2.2.1

theorem IsNonconsEntropyConservative.isSymmetric_mat
    (h : IsNonconsEntropyConservative Ω f F w H g fNum HNum) : IsSymmetricFlux Ω HNum := h.2.2.2.1

theorem IsNonconsEntropyConservative.tadmor_eq
    (h : IsNonconsEntropyConservative Ω f F w H g fNum HNum) {uL uR : Fin m → ℝ}
    (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    nonconsTadmorLHS w g fNum HNum uL uR = fluxPotential f F w uR - fluxPotential f F w uL :=
  h.2.2.2.2 uL huL uR huR

/-- Nonconservative entropy conservation is preserved under shrinking `Ω`. -/
theorem IsNonconsEntropyConservative.mono
    (h : IsNonconsEntropyConservative Ω f F w H g fNum HNum) (hsub : Ω' ⊆ Ω) :
    IsNonconsEntropyConservative Ω' f F w H g fNum HNum :=
  ⟨h.isConsistent_flux.mono hsub, h.isSymmetric_flux.mono hsub, h.isConsistent_mat.mono hsub,
    h.isSymmetric_mat.mono hsub, fun _ huL _ huR ↦ h.tadmor_eq (hsub huL) (hsub huR)⟩

/-- When `H = 0` and `HNum = 0`, `IsNonconsEntropyConservative` reduces equivalently to
`IsEntropyConservativeFlux`. -/
theorem isNonconsEntropyConservative_zero_iff (Ω : Set (Fin m → ℝ))
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (g : (Fin m → ℝ) → (Fin r → ℝ)) (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) :
    IsNonconsEntropyConservative Ω f F w (0 : (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) g fNum 0 ↔
      IsEntropyConservativeFlux Ω f F w fNum := by
  rw [isNonconsEntropyConservative_iff, isEntropyConservativeFlux_iff]
  refine ⟨fun ⟨hc, hs, _, _, ht⟩ ↦ ⟨hc, hs, fun u hu v hv ↦ ?_⟩,
    fun ⟨hc, hs, ht⟩ ↦ ⟨hc, hs, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun uL huL uR huR ↦ ?_⟩⟩
  · have h := ht v hv u hu
    simp only [nonconsTadmorLHS_apply, Pi.zero_apply, Matrix.zero_mulVec, dotProduct_zero,
      sub_zero] at h
    rwa [hs.apply hv hu] at h
  · have h := ht uL huL uR huR
    have hneg : w uR - w uL = -(w uL - w uR) := by abel
    simp only [nonconsTadmorLHS_apply, Pi.zero_apply, Matrix.zero_mulVec, dotProduct_zero,
      sub_zero, hneg, neg_dotProduct]; linarith

/-- A pair `(fNum, HNum)` is **nonconservative entropy-stable** on `Ω` if `fNum` and `HNum` are
consistent on `Ω` and `nonconsTadmorLHS` is bounded above by the jump of `fluxPotential`. -/
def IsNonconsEntropyStable (Ω : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (H : (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) (g : (Fin m → ℝ) → (Fin r → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) : Prop :=
  IsConsistentFlux Ω f fNum ∧ IsConsistentFlux Ω H HNum ∧
    ∀ uL ∈ Ω, ∀ uR ∈ Ω,
      nonconsTadmorLHS w g fNum HNum uL uR ≤ fluxPotential f F w uR - fluxPotential f F w uL

theorem isNonconsEntropyStable_def (Ω : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (H : (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) (g : (Fin m → ℝ) → (Fin r → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) :
    IsNonconsEntropyStable Ω f F w H g fNum HNum =
      (IsConsistentFlux Ω f fNum ∧ IsConsistentFlux Ω H HNum ∧
        ∀ uL ∈ Ω, ∀ uR ∈ Ω,
          nonconsTadmorLHS w g fNum HNum uL uR ≤
            fluxPotential f F w uR - fluxPotential f F w uL) := by
  rfl

theorem isNonconsEntropyStable_iff (Ω : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (H : (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) (g : (Fin m → ℝ) → (Fin r → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) :
    IsNonconsEntropyStable Ω f F w H g fNum HNum ↔
      IsConsistentFlux Ω f fNum ∧ IsConsistentFlux Ω H HNum ∧
        ∀ uL ∈ Ω, ∀ uR ∈ Ω,
          nonconsTadmorLHS w g fNum HNum uL uR ≤
            fluxPotential f F w uR - fluxPotential f F w uL := by
  rfl

theorem IsNonconsEntropyStable.isConsistent_flux
    (h : IsNonconsEntropyStable Ω f F w H g fNum HNum) : IsConsistentFlux Ω f fNum := h.1

theorem IsNonconsEntropyStable.isConsistent_mat
    (h : IsNonconsEntropyStable Ω f F w H g fNum HNum) : IsConsistentFlux Ω H HNum := h.2.1

theorem IsNonconsEntropyStable.entropy_ineq
    (h : IsNonconsEntropyStable Ω f F w H g fNum HNum) {uL uR : Fin m → ℝ}
    (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    nonconsTadmorLHS w g fNum HNum uL uR ≤ fluxPotential f F w uR - fluxPotential f F w uL :=
  h.2.2 uL huL uR huR

/-- Nonconservative entropy stability is preserved under shrinking `Ω`. -/
theorem IsNonconsEntropyStable.mono
    (h : IsNonconsEntropyStable Ω f F w H g fNum HNum) (hsub : Ω' ⊆ Ω) :
    IsNonconsEntropyStable Ω' f F w H g fNum HNum :=
  ⟨h.isConsistent_flux.mono hsub, h.isConsistent_mat.mono hsub,
    fun _ huL _ huR ↦ h.entropy_ineq (hsub huL) (hsub huR)⟩

/-- Every nonconservative entropy-conservative pair is nonconservative entropy-stable. -/
theorem IsNonconsEntropyConservative.isNonconsEntropyStable
    (h : IsNonconsEntropyConservative Ω f F w H g fNum HNum) :
    IsNonconsEntropyStable Ω f F w H g fNum HNum :=
  ⟨h.isConsistent_flux, h.isConsistent_mat, fun _ huL _ huR ↦ (h.tadmor_eq huL huR).le⟩

/-- When `H = 0` and `HNum = 0`, `IsNonconsEntropyStable` reduces to `IsEntropyStableFlux`. -/
theorem isNonconsEntropyStable_zero_iff (Ω : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ)) (g : (Fin m → ℝ) → (Fin r → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) :
    IsNonconsEntropyStable Ω f F w (0 : (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) g fNum 0 ↔
      IsEntropyStableFlux Ω f F w fNum := by
  rw [isNonconsEntropyStable_iff, isEntropyStableFlux_iff]
  refine ⟨fun ⟨hc, _, hi⟩ ↦ ⟨hc, fun uL huL uR huR ↦ ?_⟩,
    fun ⟨hc, hi⟩ ↦ ⟨hc, fun _ _ ↦ rfl, fun uL huL uR huR ↦ ?_⟩⟩
  · simpa [nonconsTadmorLHS_apply] using hi uL huL uR huR
  · simpa [nonconsTadmorLHS_apply] using hi uL huL uR huR

/-- Augmenting `fEC` by entropy-variable matrix dissipation `entropyStableFlux w fEC Λ` subtracts
`(2⁻¹ : ℝ) * ((w uR - w uL) ⬝ᵥ (Λ uL uR *ᵥ (w uR - w uL)))` from `nonconsTadmorLHS`. -/
theorem nonconsTadmorLHS_entropyStableFlux (w : (Fin m → ℝ) → (Fin m → ℝ))
    (g : (Fin m → ℝ) → (Fin r → ℝ)) (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
    (Λ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) (uL uR : Fin m → ℝ) :
    nonconsTadmorLHS w g (entropyStableFlux w fEC Λ) HNum uL uR =
      nonconsTadmorLHS w g fEC HNum uL uR -
        (2⁻¹ : ℝ) * ((w uR - w uL) ⬝ᵥ (Λ uL uR *ᵥ (w uR - w uL))) := by
  rw [nonconsTadmorLHS_apply, nonconsTadmorLHS_apply, entropyStableFlux_apply, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]; ring

/-- Adding positive-semidefinite matrix dissipation `Λ` to a nonconservative entropy-conservative
pair yields a nonconservative entropy-stable pair. -/
theorem isNonconsEntropyStable_entropyStableFlux
    {Λ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hEC : IsNonconsEntropyConservative Ω f F w H g fNum HNum)
    (hΛ : ∀ uL ∈ Ω, ∀ uR ∈ Ω, 0 ≤ (w uR - w uL) ⬝ᵥ (Λ uL uR *ᵥ (w uR - w uL))) :
    IsNonconsEntropyStable Ω f F w H g (entropyStableFlux w fNum Λ) HNum := by
  refine ⟨isConsistentFlux_entropyStableFlux Λ hEC.isConsistent_flux, hEC.isConsistent_mat,
    fun uL huL uR huR ↦ ?_⟩
  rw [nonconsTadmorLHS_entropyStableFlux, hEC.tadmor_eq huL huR]; linarith [hΛ uL huL uR huR]

end NonconsTadmor

/-! ### 2. Finite-Volume Fluctuation Residual and Tadmor Iff Characterizations -/

section FiniteVolumeTadmor

variable {m r : ℕ}

/-- Three-point finite-volume fluctuation residual on cell `uC` flanked by `uL` and `uR`. -/
noncomputable def fvNonconsFluxDiff (g : (Fin m → ℝ) → (Fin r → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
    (uL uC uR : Fin m → ℝ) : Fin m → ℝ :=
  fNum uC uR - fNum uL uC +
    (2⁻¹ : ℝ) • (HNum uC uR *ᵥ (g uR - g uC) + HNum uL uC *ᵥ (g uC - g uL))

theorem fvNonconsFluxDiff_def (g : (Fin m → ℝ) → (Fin r → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) :
    fvNonconsFluxDiff g fNum HNum = fun uL uC uR ↦
      fNum uC uR - fNum uL uC +
        (2⁻¹ : ℝ) • (HNum uC uR *ᵥ (g uR - g uC) + HNum uL uC *ᵥ (g uC - g uL)) := by
  rfl

@[simp, grind =]
theorem fvNonconsFluxDiff_apply (g : (Fin m → ℝ) → (Fin r → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) (uL uC uR : Fin m → ℝ) :
    fvNonconsFluxDiff g fNum HNum uL uC uR =
      fNum uC uR - fNum uL uC +
        (2⁻¹ : ℝ) • (HNum uC uR *ᵥ (g uR - g uC) + HNum uL uC *ᵥ (g uC - g uL)) := by
  rfl

/-- On a uniform three-cell stencil `(u, u, u)`, `fvNonconsFluxDiff` vanishes identically. -/
theorem fvNonconsFluxDiff_self (g : (Fin m → ℝ) → (Fin r → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) (u : Fin m → ℝ) :
    fvNonconsFluxDiff g fNum HNum u u u = 0 := by
  simp [fvNonconsFluxDiff_apply]

/-- Canonical two-point numerical entropy flux associated with `(fNum, HNum)`. -/
noncomputable def nonconsNumericalEntropyFlux (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ)) (g : (Fin m → ℝ) → (Fin r → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) (uL uR : Fin m → ℝ) : ℝ :=
  ((2⁻¹ : ℝ) • (w uL + w uR)) ⬝ᵥ fNum uL uR -
    (4⁻¹ : ℝ) * ((w uR - w uL) ⬝ᵥ (HNum uL uR *ᵥ (g uR - g uL))) -
    (2⁻¹ : ℝ) * (fluxPotential f F w uL + fluxPotential f F w uR)

theorem nonconsNumericalEntropyFlux_def (f : (Fin m → ℝ) → (Fin m → ℝ)) (F : (Fin m → ℝ) → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (g : (Fin m → ℝ) → (Fin r → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) :
    nonconsNumericalEntropyFlux f F w g fNum HNum = fun uL uR ↦
      ((2⁻¹ : ℝ) • (w uL + w uR)) ⬝ᵥ fNum uL uR -
        (4⁻¹ : ℝ) * ((w uR - w uL) ⬝ᵥ (HNum uL uR *ᵥ (g uR - g uL))) -
        (2⁻¹ : ℝ) * (fluxPotential f F w uL + fluxPotential f F w uR) := by
  rfl

@[simp, grind =]
theorem nonconsNumericalEntropyFlux_apply (f : (Fin m → ℝ) → (Fin m → ℝ)) (F : (Fin m → ℝ) → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (g : (Fin m → ℝ) → (Fin r → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) (uL uR : Fin m → ℝ) :
    nonconsNumericalEntropyFlux f F w g fNum HNum uL uR =
      ((2⁻¹ : ℝ) • (w uL + w uR)) ⬝ᵥ fNum uL uR -
        (4⁻¹ : ℝ) * ((w uR - w uL) ⬝ᵥ (HNum uL uR *ᵥ (g uR - g uL))) -
        (2⁻¹ : ℝ) * (fluxPotential f F w uL + fluxPotential f F w uR) := by
  rfl

/-- Consistency of `nonconsNumericalEntropyFlux` with `F` whenever `fNum` is consistent. -/
theorem isConsistentFlux_nonconsNumericalEntropyFlux {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (g : (Fin m → ℝ) → (Fin r → ℝ)) {fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
    (hcons : IsConsistentFlux Ω f fNum) :
    IsConsistentFlux Ω F (nonconsNumericalEntropyFlux f F w g fNum HNum) := by
  intro u hu
  rw [nonconsNumericalEntropyFlux_apply, hcons.apply hu, fluxPotential_apply]
  have hw : (2⁻¹ : ℝ) • (w u + w u) = w u := by
    rw [← two_smul ℝ (w u), smul_smul]; norm_num
  simp only [hw, sub_self, zero_dotProduct, mul_zero, sub_zero]; ring

/-- **Exact cellwise finite-volume entropy residual identity**: the discrepancy between
`w uC ⬝ᵥ fvNonconsFluxDiff g fNum HNum uL uC uR` and the numerical entropy-flux difference equals
`-(1/2)` times the sum of the two adjacent generalized Tadmor residuals. -/
theorem dotProduct_fvNonconsFluxDiff_sub_entropyFlux (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ)) (g : (Fin m → ℝ) → (Fin r → ℝ))
    (fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) (uL uC uR : Fin m → ℝ) :
    w uC ⬝ᵥ fvNonconsFluxDiff g fNum HNum uL uC uR -
        (nonconsNumericalEntropyFlux f F w g fNum HNum uC uR -
          nonconsNumericalEntropyFlux f F w g fNum HNum uL uC) =
      -(2⁻¹ : ℝ) *
        ((nonconsTadmorLHS w g fNum HNum uC uR -
            (fluxPotential f F w uR - fluxPotential f F w uC)) +
          (nonconsTadmorLHS w g fNum HNum uL uC -
            (fluxPotential f F w uC - fluxPotential f F w uL))) := by
  simp only [fvNonconsFluxDiff_apply, nonconsNumericalEntropyFlux_apply, nonconsTadmorLHS_apply,
    dotProduct_add, dotProduct_sub, dotProduct_smul, add_dotProduct, sub_dotProduct,
    smul_dotProduct, smul_eq_mul]; ring

private lemma twoCell_fvNonconsFluxDiff_sum {f : (Fin m → ℝ) → (Fin m → ℝ)}
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (g : (Fin m → ℝ) → (Fin r → ℝ))
    {fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) {uL uR : Fin m → ℝ}
    (hfL : fNum uL uL = f uL) (hfR : fNum uR uR = f uR) :
    w uL ⬝ᵥ fvNonconsFluxDiff g fNum HNum uL uL uR +
        w uR ⬝ᵥ fvNonconsFluxDiff g fNum HNum uL uR uR =
      -nonconsTadmorLHS w g fNum HNum uL uR + w uR ⬝ᵥ f uR - w uL ⬝ᵥ f uL := by
  simp only [fvNonconsFluxDiff_apply, nonconsTadmorLHS_apply, hfL, hfR, sub_self,
    Matrix.mulVec_zero, add_zero, zero_add, dotProduct_add, dotProduct_sub, dotProduct_smul,
    add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring

/-- **Necessary and sufficient Tadmor characterization of finite-volume entropy conservation**. -/
theorem exists_consistent_entropyFlux_eq_iff_tadmor {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin r → ℝ)} {fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ}
    (hcons : IsConsistentFlux Ω f fNum) :
    (∃ Fhat : (Fin m → ℝ) → (Fin m → ℝ) → ℝ, IsConsistentFlux Ω F Fhat ∧
        ∀ uL ∈ Ω, ∀ uC ∈ Ω, ∀ uR ∈ Ω,
          w uC ⬝ᵥ fvNonconsFluxDiff g fNum HNum uL uC uR = Fhat uC uR - Fhat uL uC) ↔
      (∀ uL ∈ Ω, ∀ uR ∈ Ω,
        nonconsTadmorLHS w g fNum HNum uL uR =
          fluxPotential f F w uR - fluxPotential f F w uL) := by
  refine ⟨fun ⟨Fhat, hFcons, hcell⟩ uL huL uR huR ↦ ?_, fun htad ↦ ?_⟩
  · have h1 := hcell uL huL uL huL uR huR
    have h2 := hcell uL huL uR huR uR huR
    have hsum := twoCell_fvNonconsFluxDiff_sum w g HNum (hcons.apply huL) (hcons.apply huR)
    rw [h1, h2, hFcons.apply huL, hFcons.apply huR] at hsum
    rw [fluxPotential_apply, fluxPotential_apply]; linarith
  · refine ⟨nonconsNumericalEntropyFlux f F w g fNum HNum,
      isConsistentFlux_nonconsNumericalEntropyFlux F w g HNum hcons,
      fun uL huL uC huC uR huR ↦ ?_⟩
    have hid := dotProduct_fvNonconsFluxDiff_sub_entropyFlux f F w g fNum HNum uL uC uR
    rw [htad uC huC uR huR, htad uL huL uC huC] at hid; linarith

/-- **Necessary and sufficient Tadmor characterization of finite-volume entropy stability**. -/
theorem exists_consistent_entropyFlux_le_iff_tadmor {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin r → ℝ)} {fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ}
    (hcons : IsConsistentFlux Ω f fNum) :
    (∃ Fhat : (Fin m → ℝ) → (Fin m → ℝ) → ℝ, IsConsistentFlux Ω F Fhat ∧
        ∀ uL ∈ Ω, ∀ uC ∈ Ω, ∀ uR ∈ Ω,
          Fhat uC uR - Fhat uL uC ≤ w uC ⬝ᵥ fvNonconsFluxDiff g fNum HNum uL uC uR) ↔
      (∀ uL ∈ Ω, ∀ uR ∈ Ω,
        nonconsTadmorLHS w g fNum HNum uL uR ≤
          fluxPotential f F w uR - fluxPotential f F w uL) := by
  refine ⟨fun ⟨Fhat, hFcons, hcell⟩ uL huL uR huR ↦ ?_, fun htad ↦ ?_⟩
  · have h1 := hcell uL huL uL huL uR huR
    have h2 := hcell uL huL uR huR uR huR
    have hsum := twoCell_fvNonconsFluxDiff_sum w g HNum (hcons.apply huL) (hcons.apply huR)
    rw [hFcons.apply huL] at h1; rw [hFcons.apply huR] at h2
    rw [fluxPotential_apply, fluxPotential_apply]; linarith
  · refine ⟨nonconsNumericalEntropyFlux f F w g fNum HNum,
      isConsistentFlux_nonconsNumericalEntropyFlux F w g HNum hcons,
      fun uL huL uC huC uR huR ↦ ?_⟩
    have hid := dotProduct_fvNonconsFluxDiff_sub_entropyFlux f F w g fNum HNum uL uC uR
    have hCR := htad uC huC uR huR; have hLC := htad uL huL uC huC; linarith

end FiniteVolumeTadmor

/-! ### 3. Well-Balancedness Iff Characterization for Symmetric Fluctuation-Form FV Schemes -/

section WellBalancedFV

/-- **Necessary and sufficient well-balancedness characterization** on an equilibrium subset `S`:
for consistent `fNum` and symmetric `(fNum, HNum)`, `fvNonconsFluxDiff` vanishes on all triples in
`S` iff `fNum uL uR + (2⁻¹ : ℝ) • (HNum uL uR *ᵥ (g uR - g uL)) = f uL` for all `uL, uR ∈ S`. -/
theorem fvNonconsFluxDiff_eq_zero_iff {m r : ℕ} {S : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {g : (Fin m → ℝ) → (Fin r → ℝ)}
    {fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {HNum : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ}
    (hcons : IsConsistentFlux S f fNum)
    (hsymF : IsSymmetricFlux S fNum) (hsymH : IsSymmetricFlux S HNum) :
    (∀ uL ∈ S, ∀ uC ∈ S, ∀ uR ∈ S, fvNonconsFluxDiff g fNum HNum uL uC uR = 0) ↔
      (∀ uL ∈ S, ∀ uR ∈ S, fNum uL uR + (2⁻¹ : ℝ) • (HNum uL uR *ᵥ (g uR - g uL)) = f uL) := by
  refine ⟨fun hzero uL huL uR huR ↦ ?_, fun hwb uL huL uC huC uR huR ↦ ?_⟩
  · have h := hzero uL huL uL huL uR huR
    rw [fvNonconsFluxDiff_apply, hcons.apply huL, sub_self, Matrix.mulVec_zero, add_zero] at h
    ext c; have hc := congr_fun h c
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hc ⊢; linarith
  · have hCR := hwb uC huC uR huR; have hCL := hwb uC huC uL huL
    have hg : g uL - g uC = -(g uC - g uL) := by abel
    rw [hsymF.apply huC huL, hsymH.apply huC huL, hg, Matrix.mulVec_neg, smul_neg] at hCL
    ext c; have h1 := congr_fun hCR c; have h2 := congr_fun hCL c
    simp only [fvNonconsFluxDiff_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
      Pi.zero_apply, smul_eq_mul] at h1 h2 ⊢; linarith

end WellBalancedFV

/-! ### 4. Curvilinear SBP Nonconservative Volume Terms, Face Pairing, and 2D Kopriva Metrics -/

section CurvilinearNoncons

/-- Metric-averaged curvilinear nonconservative split-form volume derivative along axis `α`. -/
noncomputable def curvilinearNonconsDiffDir {d N m r : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ) (g : Fin d → (Fin m → ℝ) → (Fin r → ℝ))
    (HVol : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
    (α : Fin d) (q : (Fin d → Fin N) → (Fin m → ℝ)) (idx : Fin d → Fin N) : Fin m → ℝ :=
  fun c ↦ ∑ s : Fin N, D (idx α) s *
    ∑ l : Fin d, ((Ja α l idx + Ja α l (Function.update idx α s)) / 2) *
      (HVol l (q idx) (q (Function.update idx α s)) *ᵥ
        (g l (q (Function.update idx α s)) - g l (q idx))) c

theorem curvilinearNonconsDiffDir_def {d N m r : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ) (g : Fin d → (Fin m → ℝ) → (Fin r → ℝ))
    (HVol : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
    (α : Fin d) (q : (Fin d → Fin N) → (Fin m → ℝ)) (idx : Fin d → Fin N) :
    curvilinearNonconsDiffDir D Ja g HVol α q idx =
      fun c ↦ ∑ s : Fin N, D (idx α) s *
        ∑ l : Fin d, ((Ja α l idx + Ja α l (Function.update idx α s)) / 2) *
          (HVol l (q idx) (q (Function.update idx α s)) *ᵥ
            (g l (q (Function.update idx α s)) - g l (q idx))) c := by
  rfl

@[simp, grind =]
theorem curvilinearNonconsDiffDir_apply {d N m r : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ) (g : Fin d → (Fin m → ℝ) → (Fin r → ℝ))
    (HVol : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
    (α : Fin d) (q : (Fin d → Fin N) → (Fin m → ℝ)) (idx : Fin d → Fin N) (c : Fin m) :
    curvilinearNonconsDiffDir D Ja g HVol α q idx c =
      ∑ s : Fin N, D (idx α) s *
        ∑ l : Fin d, ((Ja α l idx + Ja α l (Function.update idx α s)) / 2) *
          (HVol l (q idx) (q (Function.update idx α s)) *ᵥ
            (g l (q (Function.update idx α s)) - g l (q idx))) c := by
  rfl

/-- Total curvilinear nonconservative split-form volume operator summed over `α : Fin d`. -/
noncomputable def curvilinearNonconsDiff {d N m r : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ) (g : Fin d → (Fin m → ℝ) → (Fin r → ℝ))
    (HVol : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
    (q : (Fin d → Fin N) → (Fin m → ℝ)) (idx : Fin d → Fin N) : Fin m → ℝ :=
  ∑ α : Fin d, curvilinearNonconsDiffDir D Ja g HVol α q idx

theorem curvilinearNonconsDiff_def {d N m r : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ) (g : Fin d → (Fin m → ℝ) → (Fin r → ℝ))
    (HVol : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
    (q : (Fin d → Fin N) → (Fin m → ℝ)) :
    curvilinearNonconsDiff D Ja g HVol q =
      fun idx ↦ ∑ α : Fin d, curvilinearNonconsDiffDir D Ja g HVol α q idx := by
  rfl

@[simp, grind =]
theorem curvilinearNonconsDiff_apply {d N m r : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ) (g : Fin d → (Fin m → ℝ) → (Fin r → ℝ))
    (HVol : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
    (q : (Fin d → Fin N) → (Fin m → ℝ)) (idx : Fin d → Fin N) (c : Fin m) :
    curvilinearNonconsDiff D Ja g HVol q idx c =
      ∑ α : Fin d, curvilinearNonconsDiffDir D Ja g HVol α q idx c := by
  simp [curvilinearNonconsDiff_def]

/-- Combined curvilinear conservative + nonconservative split-form volume operator. -/
noncomputable def curvilinearVolTerm {d N m r : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ) (g : Fin d → (Fin m → ℝ) → (Fin r → ℝ))
    (FVol : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HVol : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
    (q : (Fin d → Fin N) → (Fin m → ℝ)) (idx : Fin d → Fin N) : Fin m → ℝ :=
  curvilinearFluxDiff D Ja FVol q idx + curvilinearNonconsDiff D Ja g HVol q idx

theorem curvilinearVolTerm_def {d N m r : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ) (g : Fin d → (Fin m → ℝ) → (Fin r → ℝ))
    (FVol : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HVol : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
    (q : (Fin d → Fin N) → (Fin m → ℝ)) :
    curvilinearVolTerm D Ja g FVol HVol q = fun idx ↦
      curvilinearFluxDiff D Ja FVol q idx + curvilinearNonconsDiff D Ja g HVol q idx := by
  rfl

@[simp, grind =]
theorem curvilinearVolTerm_apply {d N m r : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ) (g : Fin d → (Fin m → ℝ) → (Fin r → ℝ))
    (FVol : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (HVol : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
    (q : (Fin d → Fin N) → (Fin m → ℝ)) (idx : Fin d → Fin N) :
    curvilinearVolTerm D Ja g FVol HVol q idx =
      curvilinearFluxDiff D Ja FVol q idx + curvilinearNonconsDiff D Ja g HVol q idx := by
  rfl

/-- **Curvilinear high-order well-balancedness**: when `D` has zero row sums, `Ja` satisfies the
discrete contravariant metric identities, `q` takes values in `S`, and each `(FVol l, HVol l)` is
well-balanced on `S`, the curvilinear volume operator vanishes identically. -/
theorem curvilinearVolTerm_eq_zero_of_wellBalanced {d N m r : ℕ}
    {D : Matrix (Fin N) (Fin N) ℝ} {Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ}
    {S : Set (Fin m → ℝ)} {f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)}
    {g : Fin d → (Fin m → ℝ) → (Fin r → ℝ)}
    {FVol : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {HVol : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ}
    {q : (Fin d → Fin N) → (Fin m → ℝ)}
    (hD : ∀ i : Fin N, ∑ s : Fin N, D i s = 0) (hmetric : SatisfiesMetricIdentities D Ja)
    (hq : ∀ idx, q idx ∈ S)
    (hwb : ∀ l : Fin d, ∀ uL ∈ S, ∀ uR ∈ S,
      FVol l uL uR + (2⁻¹ : ℝ) • (HVol l uL uR *ᵥ (g l uR - g l uL)) = f l uL) :
    curvilinearVolTerm D Ja g FVol HVol q = 0 := by
  ext idx c
  rw [Pi.zero_apply, curvilinearVolTerm_apply, Pi.add_apply, curvilinearFluxDiff_apply,
    curvilinearNonconsDiff_apply, ← Finset.sum_add_distrib]
  have hdir : ∀ α : Fin d,
      curvilinearFluxDiffDir D Ja FVol α q idx c +
        curvilinearNonconsDiffDir D Ja g HVol α q idx c =
      ∑ l : Fin d, f l (q idx) c * tensorDiff D α (Ja α l) idx := fun α ↦ by
    rw [curvilinearFluxDiffDir_eq_sum, curvilinearNonconsDiffDir_apply, ← Finset.sum_add_distrib]
    have hpoint : ∀ s : Fin N,
        D (idx α) s * (∑ l : Fin d, (Ja α l idx + Ja α l (Function.update idx α s)) *
            FVol l (q idx) (q (Function.update idx α s)) c) +
          D (idx α) s * (∑ l : Fin d, ((Ja α l idx + Ja α l (Function.update idx α s)) / 2) *
            (HVol l (q idx) (q (Function.update idx α s)) *ᵥ
              (g l (q (Function.update idx α s)) - g l (q idx))) c) =
        ∑ l : Fin d, D (idx α) s * (Ja α l idx + Ja α l (Function.update idx α s)) *
          f l (q idx) c := fun s ↦ by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hwbl := congr_fun (hwb l (q idx) (hq idx) (q (Function.update idx α s)) (hq _)) c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hwbl
      linear_combination D (idx α) s * (Ja α l idx + Ja α l (Function.update idx α s)) * hwbl
    simp_rw [hpoint]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hfactor : ∑ s : Fin N, D (idx α) s * (Ja α l idx + Ja α l (Function.update idx α s)) *
        f l (q idx) c = f l (q idx) c *
          ((∑ s : Fin N, D (idx α) s) * Ja α l idx + tensorDiff D α (Ja α l) idx) := by
      rw [tensorDiff_apply, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hfactor, hD (idx α), zero_mul, zero_add]
  simp_rw [hdir]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun l _ ↦ by rw [← Finset.mul_sum, hmetric l idx, mul_zero]

private def axisSlice {d N : ℕ} (α : Fin d) (j : {β : Fin d // β ≠ α} → Fin N) (s : Fin N) :
    Fin d → Fin N := (Equiv.funSplitAt α (Fin N)).symm (s, j)

private lemma sum_pi_axisSlice {d N : ℕ} (α : Fin d) (G : (Fin d → Fin N) → ℝ) :
    ∑ idx : Fin d → Fin N, G idx =
      ∑ j : ({β : Fin d // β ≠ α} → Fin N), ∑ s : Fin N, G (axisSlice α j s) := by
  rw [← (Equiv.funSplitAt α (Fin N)).symm.sum_comp, Fintype.sum_prod_type_right]; rfl

@[simp]
private lemma axisSlice_self {d N : ℕ} (α : Fin d) (j : {β : Fin d // β ≠ α} → Fin N)
    (s : Fin N) : axisSlice α j s α = s := by
  simp [axisSlice, Equiv.funSplitAt, Equiv.piSplitAt]

@[simp]
private lemma update_axisSlice {d N : ℕ} (α : Fin d) (j : {β : Fin d // β ≠ α} → Fin N)
    (s r : Fin N) : Function.update (axisSlice α j s) α r = axisSlice α j r := by
  ext β; by_cases hβ : β = α <;> simp [axisSlice, Equiv.funSplitAt, Equiv.piSplitAt, hβ]

private lemma prod_erase_axisSlice {d N : ℕ} (ω : Fin N → ℝ) (α : Fin d)
    (j : {β : Fin d // β ≠ α} → Fin N) (s : Fin N) :
    (∏ β ∈ Finset.univ.erase α, ω (axisSlice α j s β)) = ∏ β : {β : Fin d // β ≠ α}, ω (j β) := by
  rw [← Finset.prod_coe_sort (Finset.univ.erase α)]
  exact Fintype.prod_equiv
    { toFun := fun x ↦ ⟨x.val, (Finset.mem_erase.mp x.property).1⟩
      invFun := fun y ↦ ⟨y.val, Finset.mem_erase.mpr ⟨y.property, Finset.mem_univ y.val⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } _ _ fun x ↦ by
    simp [axisSlice, Equiv.funSplitAt, Equiv.piSplitAt, (Finset.mem_erase.mp x.property).1]

private lemma tensorWeight_axisSlice {d N : ℕ} (ω : Fin N → ℝ) (α : Fin d)
    (j : {β : Fin d // β ≠ α} → Fin N) (s : Fin N) :
    tensorWeight ω (axisSlice α j s) = ω s * ∏ β : {β : Fin d // β ≠ α}, ω (j β) := by
  rw [tensorWeight_eq_mul_prod_erase ω α, axisSlice_self, prod_erase_axisSlice]

private lemma oneDim_noncons_entropy_line {N m r : ℕ} {ω b : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)} {fl : (Fin m → ℝ) → (Fin m → ℝ)}
    {Fl : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {Hl : (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ} {gl : (Fin m → ℝ) → (Fin r → ℝ)}
    {FVoll : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {HVoll : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ}
    (hsbp : stiffnessMatrix ω D + (stiffnessMatrix ω D)ᵀ = Matrix.diagonal b)
    (hD : ∀ i : Fin N, ∑ s : Fin N, D i s = 0)
    (hEC : IsNonconsEntropyConservative Ω fl Fl w Hl gl FVoll HVoll)
    (met : Fin N → ℝ) (qLine : Fin N → Fin m → ℝ) (hq : ∀ s, qLine s ∈ Ω) :
    (∑ s : Fin N, ∑ k : Fin N, stiffnessMatrix ω D s k * (met s + met k) *
        (w (qLine s) ⬝ᵥ FVoll (qLine s) (qLine k) +
          (2⁻¹ : ℝ) * (w (qLine s) ⬝ᵥ (HVoll (qLine s) (qLine k) *ᵥ
            (gl (qLine k) - gl (qLine s)))))) =
      (∑ s : Fin N, b s * (met s * Fl (qLine s))) +
        ∑ s : Fin N, ω s * fluxPotential fl Fl w (qLine s) * (∑ k : Fin N, D s k * met k) := by
  let Q := stiffnessMatrix ω D
  let ψ : Fin N → ℝ := fun s ↦ fluxPotential fl Fl w (qLine s)
  let T : Fin N → Fin N → ℝ := fun s k ↦ w (qLine s) ⬝ᵥ FVoll (qLine s) (qLine k) +
    (2⁻¹ : ℝ) * (w (qLine s) ⬝ᵥ (HVoll (qLine s) (qLine k) *ᵥ (gl (qLine k) - gl (qLine s))))
  have hQ_sbp : ∀ s k : Fin N, Q s k + Q k s = if s = k then b s else 0 := fun s k ↦ by
    simpa [Q, Matrix.add_apply, Matrix.transpose_apply, Matrix.diagonal_apply] using
      congr_fun (congr_fun hsbp s) k
  have hQ_row : ∀ s : Fin N, ∑ k : Fin N, Q s k = 0 := fun s ↦ by
    simp_rw [Q, stiffnessMatrix_apply, ← Finset.mul_sum, hD s, mul_zero]
  have hT_diff : ∀ s k : Fin N, T s k - T k s = ψ s - ψ k := fun s k ↦ by
    have htad := hEC.tadmor_eq (hq s) (hq k)
    have hg : gl (qLine s) - gl (qLine k) = -(gl (qLine k) - gl (qLine s)) := by abel
    simp only [T, ψ, hEC.isSymmetric_flux.apply (hq k) (hq s),
      hEC.isSymmetric_mat.apply (hq k) (hq s), hg, Matrix.mulVec_neg, dotProduct_neg]
    simp only [nonconsTadmorLHS_apply, sub_dotProduct, add_dotProduct, smul_dotProduct,
      smul_eq_mul] at htad
    linarith
  have hT_diag : ∀ s : Fin N, T s s = w (qLine s) ⬝ᵥ fl (qLine s) := fun s ↦ by
    simp [T, hEC.isConsistent_flux.apply (hq s)]
  have hdiff : (∑ s : Fin N, ∑ k : Fin N, Q s k * (met s + met k) * T s k) -
      (∑ s : Fin N, ∑ k : Fin N, Q k s * (met s + met k) * T s k) =
      ∑ s : Fin N, ∑ k : Fin N, Q s k * (met s + met k) * (ψ s - ψ k) := by
    have hswap : (∑ s : Fin N, ∑ k : Fin N, Q k s * (met s + met k) * T s k) =
        ∑ s : Fin N, ∑ k : Fin N, Q s k * (met s + met k) * T k s := by
      conv_lhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [add_comm (met k) (met s)]
    rw [hswap, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← mul_sub, hT_diff s k]
  have hsum : (∑ s : Fin N, ∑ k : Fin N, Q s k * (met s + met k) * T s k) +
      (∑ s : Fin N, ∑ k : Fin N, Q k s * (met s + met k) * T s k) =
      2 * ∑ s : Fin N, b s * met s * (w (qLine s) ⬝ᵥ fl (qLine s)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single s]
    · have hss := hQ_sbp s s
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hss; rw [hT_diag s]
      linear_combination (met s + met s) * (w (qLine s) ⬝ᵥ fl (qLine s)) * hss
    · intro k _ hsk; have hsk' := hQ_sbp s k
      rw [ite_eq_right_iff.mpr (fun h ↦ (hsk h.symm).elim)] at hsk'
      linear_combination (met s + met k) * T s k * hsk'
    · intro hmem; exact absurd (Finset.mem_univ s) hmem
  have hpsi_quad : ∑ s : Fin N, ∑ k : Fin N, Q s k * (met s + met k) * (ψ s - ψ k) =
      -2 * (∑ s : Fin N, b s * met s * ψ s) +
        2 * ∑ s : Fin N, ω s * ψ s * (∑ k : Fin N, D s k * met k) := by
    have hsplit_s : ∀ s : Fin N, ∑ k : Fin N, Q s k * (met s + met k) * (ψ s - ψ k) =
        (∑ k : Fin N, Q s k * (met s * ψ s)) + (∑ k : Fin N, Q s k * (met k * ψ s)) +
          ((∑ k : Fin N, Q k s * (met s * ψ k)) + (∑ k : Fin N, Q k s * (met k * ψ k)) -
            ∑ k : Fin N, (if s = k then b s else 0) * ((met s + met k) * ψ k)) := fun s ↦ by
      have hinner : ∀ k : Fin N, Q s k * (met s + met k) * (ψ s - ψ k) =
          (Q s k * (met s * ψ s) + Q s k * (met k * ψ s)) +
            ((Q k s * (met s * ψ k) + Q k s * (met k * ψ k)) -
              (if s = k then b s else 0) * ((met s + met k) * ψ k)) := fun k ↦ by
        linear_combination -((met s + met k) * ψ k) * hQ_sbp s k
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
    simp_rw [hsplit_s]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have ht1 : ∑ s : Fin N, ∑ k : Fin N, Q s k * (met s * ψ s) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by rw [← Finset.sum_mul, hQ_row s, zero_mul]
    have ht2 : ∑ s : Fin N, ∑ k : Fin N, Q s k * (met k * ψ s) =
        ∑ s : Fin N, ω s * ψ s * (∑ k : Fin N, D s k * met k) :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
          simp only [Q, stiffnessMatrix_apply]; ring
    have ht3 : ∑ s : Fin N, ∑ k : Fin N, Q k s * (met s * ψ k) =
        ∑ s : Fin N, ω s * ψ s * (∑ k : Fin N, D s k * met k) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
          simp only [Q, stiffnessMatrix_apply]; ring
    have ht4 : ∑ s : Fin N, ∑ k : Fin N, Q k s * (met k * ψ k) = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun k _ ↦ by
        rw [← Finset.sum_mul, hQ_row k, zero_mul]
    have ht5 : ∑ s : Fin N, ∑ k : Fin N, (if s = k then b s else 0) * ((met s + met k) * ψ k) =
        2 * ∑ s : Fin N, b s * met s * ψ s := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single s]
      · simp; ring
      · intro k _ hsk; simp [hsk.symm]
      · intro hmem; exact absurd (Finset.mem_univ s) hmem
    linarith [ht1, ht2, ht3, ht4, ht5]
  have hF : (∑ s : Fin N, b s * met s * (w (qLine s) ⬝ᵥ fl (qLine s))) -
      (∑ s : Fin N, b s * met s * ψ s) = ∑ s : Fin N, b s * (met s * Fl (qLine s)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by
      linear_combination (b s * met s) * dotProduct_sub_fluxPotential fl Fl w (qLine s)
  change (∑ s : Fin N, ∑ k : Fin N, Q s k * (met s + met k) * T s k) = _
  linarith [hdiff, hsum, hpsi_quad, hF]

/-- **Curvilinear nonconservative volume entropy telescoping**: under diagonal-norm SBP, zero row
sums, `SatisfiesMetricIdentities D Ja`, and nonconservative entropy-conservative directional pairs
`(FVol l, HVol l)`, the discrete volume entropy pairing telescopes to the boundary sum. -/
theorem tensorInner_curvilinearVolTerm_eq_boundary {d N m r : ℕ} {ω b : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {Ja : Fin d → Fin d → (Fin d → Fin N) → ℝ}
    {Ω : Set (Fin m → ℝ)} {f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)}
    {F : Fin d → (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {H : Fin d → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ} {g : Fin d → (Fin m → ℝ) → (Fin r → ℝ)}
    {FVol : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {HVol : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ}
    {q : (Fin d → Fin N) → (Fin m → ℝ)}
    (hsbp : stiffnessMatrix ω D + (stiffnessMatrix ω D)ᵀ = Matrix.diagonal b)
    (hD : ∀ i : Fin N, ∑ s : Fin N, D i s = 0) (hmetric : SatisfiesMetricIdentities D Ja)
    (hEC : ∀ l : Fin d,
      IsNonconsEntropyConservative Ω (f l) (F l) w (H l) (g l) (FVol l) (HVol l))
    (hq : ∀ idx, q idx ∈ Ω) :
    tensorInner ω (fun idx ↦ w (q idx)) (curvilinearVolTerm D Ja g FVol HVol q) =
      ∑ α : Fin d, ∑ idx : Fin d → Fin N,
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) * b (idx α) *
          (∑ l : Fin d, Ja α l idx * F l (q idx)) := by
  have hdir_eq : ∀ α : Fin d,
      tensorInner ω (fun idx ↦ w (q idx))
          (fun idx ↦ curvilinearFluxDiffDir D Ja FVol α q idx +
            curvilinearNonconsDiffDir D Ja g HVol α q idx) =
        (∑ idx : Fin d → Fin N, (∏ β ∈ Finset.univ.erase α, ω (idx β)) * b (idx α) *
            (∑ l : Fin d, Ja α l idx * F l (q idx))) +
          ∑ l : Fin d, ∑ idx : Fin d → Fin N,
            tensorWeight ω idx * fluxPotential (f l) (F l) w (q idx) *
              tensorDiff D α (Ja α l) idx := fun α ↦ by
    rw [tensorInner_def]
    have hpoint : ∀ idx : Fin d → Fin N,
        tensorWeight ω idx * (w (q idx) ⬝ᵥ
            (curvilinearFluxDiffDir D Ja FVol α q idx +
              curvilinearNonconsDiffDir D Ja g HVol α q idx)) =
          ∑ l : Fin d, tensorWeight ω idx *
            ∑ k : Fin N, D (idx α) k * (Ja α l idx + Ja α l (Function.update idx α k)) *
              (w (q idx) ⬝ᵥ FVol l (q idx) (q (Function.update idx α k)) +
                (2⁻¹ : ℝ) * (w (q idx) ⬝ᵥ (HVol l (q idx) (q (Function.update idx α k)) *ᵥ
                  (g l (q (Function.update idx α k)) - g l (q idx))))) := fun idx ↦ by
      calc
        tensorWeight ω idx * (w (q idx) ⬝ᵥ
            (curvilinearFluxDiffDir D Ja FVol α q idx +
              curvilinearNonconsDiffDir D Ja g HVol α q idx))
          = ∑ c : Fin m, ∑ k : Fin N, ∑ l : Fin d,
              tensorWeight ω idx * w (q idx) c * D (idx α) k *
                (Ja α l idx + Ja α l (Function.update idx α k)) *
                (FVol l (q idx) (q (Function.update idx α k)) c +
                  (2⁻¹ : ℝ) * (HVol l (q idx) (q (Function.update idx α k)) *ᵥ
                    (g l (q (Function.update idx α k)) - g l (q idx))) c) := by
            rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Pi.add_apply, curvilinearFluxDiffDir_eq_sum, curvilinearNonconsDiffDir_apply,
              ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ∑ l : Fin d, tensorWeight ω idx *
              ∑ k : Fin N, D (idx α) k * (Ja α l idx + Ja α l (Function.update idx α k)) *
                (w (q idx) ⬝ᵥ FVol l (q idx) (q (Function.update idx α k)) +
                  (2⁻¹ : ℝ) * (w (q idx) ⬝ᵥ (HVol l (q idx) (q (Function.update idx α k)) *ᵥ
                    (g l (q (Function.update idx α k)) - g l (q idx))))) := by
            rw [Finset.sum_comm]
            have hswap :
                (∑ k : Fin N, ∑ c : Fin m, ∑ l : Fin d,
                  tensorWeight ω idx * w (q idx) c * D (idx α) k *
                    (Ja α l idx + Ja α l (Function.update idx α k)) *
                    (FVol l (q idx) (q (Function.update idx α k)) c +
                      (2⁻¹ : ℝ) * (HVol l (q idx) (q (Function.update idx α k)) *ᵥ
                        (g l (q (Function.update idx α k)) - g l (q idx))) c)) =
                ∑ l : Fin d, ∑ k : Fin N, ∑ c : Fin m,
                  tensorWeight ω idx * w (q idx) c * D (idx α) k *
                    (Ja α l idx + Ja α l (Function.update idx α k)) *
                    (FVol l (q idx) (q (Function.update idx α k)) c +
                      (2⁻¹ : ℝ) * (HVol l (q idx) (q (Function.update idx α k)) *ᵥ
                        (g l (q (Function.update idx α k)) - g l (q idx))) c) :=
              (Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm).trans Finset.sum_comm
            refine hswap.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [dotProduct, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun c _ ↦ by ring
    simp_rw [hpoint]; rw [Finset.sum_comm]
    have hper_l : ∀ l : Fin d,
        (∑ idx : Fin d → Fin N, tensorWeight ω idx *
            ∑ k : Fin N, D (idx α) k * (Ja α l idx + Ja α l (Function.update idx α k)) *
              (w (q idx) ⬝ᵥ FVol l (q idx) (q (Function.update idx α k)) +
                (2⁻¹ : ℝ) * (w (q idx) ⬝ᵥ (HVol l (q idx) (q (Function.update idx α k)) *ᵥ
                  (g l (q (Function.update idx α k)) - g l (q idx)))))) =
          (∑ idx : Fin d → Fin N, (∏ β ∈ Finset.univ.erase α, ω (idx β)) * b (idx α) *
              (Ja α l idx * F l (q idx))) +
            ∑ idx : Fin d → Fin N, tensorWeight ω idx * fluxPotential (f l) (F l) w (q idx) *
              tensorDiff D α (Ja α l) idx := fun l ↦ by
      rw [sum_pi_axisSlice α, sum_pi_axisSlice α, sum_pi_axisSlice α, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlineLHS : (∑ s : Fin N, tensorWeight ω (axisSlice α j s) *
          ∑ k : Fin N, D (axisSlice α j s α) k *
            (Ja α l (axisSlice α j s) + Ja α l (Function.update (axisSlice α j s) α k)) *
            (w (q (axisSlice α j s)) ⬝ᵥ
              FVol l (q (axisSlice α j s)) (q (Function.update (axisSlice α j s) α k)) +
              (2⁻¹ : ℝ) * (w (q (axisSlice α j s)) ⬝ᵥ
                (HVol l (q (axisSlice α j s)) (q (Function.update (axisSlice α j s) α k)) *ᵥ
                  (g l (q (Function.update (axisSlice α j s) α k)) -
                    g l (q (axisSlice α j s))))))) =
          (∏ β : {β : Fin d // β ≠ α}, ω (j β)) * ∑ s : Fin N, ∑ k : Fin N,
            stiffnessMatrix ω D s k * (Ja α l (axisSlice α j s) + Ja α l (axisSlice α j k)) *
              (w (q (axisSlice α j s)) ⬝ᵥ FVol l (q (axisSlice α j s)) (q (axisSlice α j k)) +
                (2⁻¹ : ℝ) * (w (q (axisSlice α j s)) ⬝ᵥ
                  (HVol l (q (axisSlice α j s)) (q (axisSlice α j k)) *ᵥ
                    (g l (q (axisSlice α j k)) - g l (q (axisSlice α j s)))))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [tensorWeight_axisSlice, axisSlice_self]
        simp only [update_axisSlice]; rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [stiffnessMatrix_apply]; ring
      rw [hlineLHS, oneDim_noncons_entropy_line hsbp hD (hEC l)
        (fun s ↦ Ja α l (axisSlice α j s)) (fun s ↦ q (axisSlice α j s))
        (fun s ↦ hq (axisSlice α j s)), mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun s _ ↦ by rw [prod_erase_axisSlice, axisSlice_self]; ring
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [tensorWeight_axisSlice, tensorDiff_apply, axisSlice_self]
        simp only [update_axisSlice]; ring
    simp_rw [hper_l, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun idx _ ↦ by rw [← Finset.mul_sum]
  have hsum_dir : tensorInner ω (fun idx ↦ w (q idx)) (curvilinearVolTerm D Ja g FVol HVol q) =
      ∑ α : Fin d, tensorInner ω (fun idx ↦ w (q idx))
        (fun idx ↦ curvilinearFluxDiffDir D Ja FVol α q idx +
          curvilinearNonconsDiffDir D Ja g HVol α q idx) := by
    simp only [tensorInner_def, curvilinearVolTerm_def, curvilinearFluxDiff_def,
      curvilinearNonconsDiff_def, ← Finset.sum_add_distrib, dotProduct_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum_dir]; simp_rw [hdir_eq, Finset.sum_add_distrib]
  have hvanish : (∑ α : Fin d, ∑ l : Fin d, ∑ idx : Fin d → Fin N,
      tensorWeight ω idx * fluxPotential (f l) (F l) w (q idx) * tensorDiff D α (Ja α l) idx) =
      0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun idx _ ↦ by rw [← Finset.mul_sum, hmetric l idx, mul_zero]
  rw [hvanish, add_zero]

/-- One-sided surface entropy residual contributed by an element with interior trace `uL`,
exterior trace `uR`, and outward normal vector `n : Fin d → ℝ`. -/
noncomputable def nonconsOneSidedFaceTerm {d m r : ℕ}
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (ψDir : Fin d → (Fin m → ℝ) → ℝ)
    (g : Fin d → (Fin m → ℝ) → (Fin r → ℝ))
    (fNumDir : (Fin m → ℝ) → (Fin m → ℝ) → (Fin d → ℝ) → (Fin m → ℝ))
    (HNum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
    (uL uR : Fin m → ℝ) (n : Fin d → ℝ) : ℝ :=
  w uL ⬝ᵥ (fNumDir uL uR n +
    (2⁻¹ : ℝ) • ∑ l : Fin d, n l • (HNum l uL uR *ᵥ (g l uR - g l uL))) -
    ∑ l : Fin d, n l * ψDir l uL

theorem nonconsOneSidedFaceTerm_def {d m r : ℕ}
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (ψDir : Fin d → (Fin m → ℝ) → ℝ)
    (g : Fin d → (Fin m → ℝ) → (Fin r → ℝ))
    (fNumDir : (Fin m → ℝ) → (Fin m → ℝ) → (Fin d → ℝ) → (Fin m → ℝ))
    (HNum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ) :
    nonconsOneSidedFaceTerm w ψDir g fNumDir HNum = fun uL uR n ↦
      w uL ⬝ᵥ (fNumDir uL uR n +
        (2⁻¹ : ℝ) • ∑ l : Fin d, n l • (HNum l uL uR *ᵥ (g l uR - g l uL))) -
        ∑ l : Fin d, n l * ψDir l uL := by
  rfl

@[simp, grind =]
theorem nonconsOneSidedFaceTerm_apply {d m r : ℕ}
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (ψDir : Fin d → (Fin m → ℝ) → ℝ)
    (g : Fin d → (Fin m → ℝ) → (Fin r → ℝ))
    (fNumDir : (Fin m → ℝ) → (Fin m → ℝ) → (Fin d → ℝ) → (Fin m → ℝ))
    (HNum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
    (uL uR : Fin m → ℝ) (n : Fin d → ℝ) :
    nonconsOneSidedFaceTerm w ψDir g fNumDir HNum uL uR n =
      w uL ⬝ᵥ (fNumDir uL uR n +
        (2⁻¹ : ℝ) • ∑ l : Fin d, n l • (HNum l uL uR *ᵥ (g l uR - g l uL))) -
        ∑ l : Fin d, n l * ψDir l uL := by
  rfl

/-- **Interface entropy pairing across an interior face**: summing `nonconsOneSidedFaceTerm` over
the two sides `(uL, uR, n)` and `(uR, uL, -n)` yields minus the directional generalized Tadmor
jump residual. -/
theorem nonconsOneSidedFaceTerm_add_flip {d m r : ℕ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)} {ψDir : Fin d → (Fin m → ℝ) → ℝ}
    {g : Fin d → (Fin m → ℝ) → (Fin r → ℝ)}
    {fNumDir : (Fin m → ℝ) → (Fin m → ℝ) → (Fin d → ℝ) → (Fin m → ℝ)}
    {HNum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ}
    {uL uR : Fin m → ℝ} {n : Fin d → ℝ}
    (hf : fNumDir uR uL (-n) = -fNumDir uL uR n)
    (hH : ∀ l : Fin d, HNum l uR uL = HNum l uL uR) :
    nonconsOneSidedFaceTerm w ψDir g fNumDir HNum uL uR n +
        nonconsOneSidedFaceTerm w ψDir g fNumDir HNum uR uL (-n) =
      -((w uR - w uL) ⬝ᵥ fNumDir uL uR n -
        ((2⁻¹ : ℝ) • (w uL + w uR)) ⬝ᵥ
          (∑ l : Fin d, n l • (HNum l uL uR *ᵥ (g l uR - g l uL))) -
        ∑ l : Fin d, n l * (ψDir l uR - ψDir l uL)) := by
  have hsumH : (∑ l : Fin d, (-n) l • (HNum l uR uL *ᵥ (g l uL - g l uR))) =
      ∑ l : Fin d, n l • (HNum l uL uR *ᵥ (g l uR - g l uL)) :=
    Finset.sum_congr rfl fun l _ ↦ by
      have hg : g l uL - g l uR = -(g l uR - g l uL) := by abel
      rw [Pi.neg_apply, hH l, hg, Matrix.mulVec_neg, neg_smul, smul_neg, neg_neg]
  have hsumPsi : (∑ l : Fin d, (-n) l * ψDir l uR) + ∑ l : Fin d, n l * ψDir l uL =
      -∑ l : Fin d, n l * (ψDir l uR - ψDir l uL) := by
    simp_rw [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]; ring
  rw [nonconsOneSidedFaceTerm_apply, nonconsOneSidedFaceTerm_apply, hf, hsumH]
  simp only [dotProduct_add, dotProduct_neg, dotProduct_smul, sub_dotProduct, add_dotProduct,
    smul_dotProduct, smul_eq_mul]
  linarith [hsumPsi]

/-- Tensor-product discrete derivative operators `tensorDiff D α` and `tensorDiff D β` along
distinct coordinate axes `α ≠ β` commute. -/
theorem tensorDiff_comm {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) {α β : Fin d} (hαβ : α ≠ β)
    (Φ : (Fin d → Fin N) → ℝ) (idx : Fin d → Fin N) :
    tensorDiff D α (tensorDiff D β Φ) idx = tensorDiff D β (tensorDiff D α Φ) idx := by
  simp only [tensorDiff_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Function.update_of_ne hαβ.symm, Function.update_of_ne hαβ, Function.update_comm hαβ]; ring

/-- Two-dimensional Kopriva contravariant metric tensor from discrete coordinate maps `X, Y`:
`(0,0) ↦ D_1 Y`, `(0,1) ↦ -D_1 X`, `(1,0) ↦ -D_0 Y`, `(1,1) ↦ D_0 X`. -/
def koprivaMetric2D {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (X Y : (Fin 2 → Fin N) → ℝ) (α l : Fin 2) (idx : Fin 2 → Fin N) : ℝ :=
  if α = 0 then
    if l = 0 then tensorDiff D 1 Y idx else -tensorDiff D 1 X idx
  else
    if l = 0 then -tensorDiff D 0 Y idx else tensorDiff D 0 X idx

theorem koprivaMetric2D_def {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (X Y : (Fin 2 → Fin N) → ℝ) :
    koprivaMetric2D D X Y = fun α l idx ↦
      if α = 0 then
        if l = 0 then tensorDiff D 1 Y idx else -tensorDiff D 1 X idx
      else
        if l = 0 then -tensorDiff D 0 Y idx else tensorDiff D 0 X idx := by
  rfl

@[simp, grind =]
theorem koprivaMetric2D_apply {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (X Y : (Fin 2 → Fin N) → ℝ) (α l : Fin 2) (idx : Fin 2 → Fin N) :
    koprivaMetric2D D X Y α l idx =
      if α = 0 then
        if l = 0 then tensorDiff D 1 Y idx else -tensorDiff D 1 X idx
      else
        if l = 0 then -tensorDiff D 0 Y idx else tensorDiff D 0 X idx := by
  rfl

/-- **2D discrete contravariant metric identities for `koprivaMetric2D`** for every `D, X, Y`. -/
theorem satisfiesMetricIdentities_kopriva2D {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (X Y : (Fin 2 → Fin N) → ℝ) :
    SatisfiesMetricIdentities D (koprivaMetric2D D X Y) := by
  intro l idx
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  fin_cases l <;> rw [Fin.sum_univ_two]
  · change tensorDiff D 0 (koprivaMetric2D D X Y 0 0) idx +
      tensorDiff D 1 (koprivaMetric2D D X Y 1 0) idx = 0
    have h0 : koprivaMetric2D D X Y 0 0 = tensorDiff D 1 Y := by ext; simp [koprivaMetric2D_apply]
    have h1 : koprivaMetric2D D X Y 1 0 = (-1 : ℝ) • tensorDiff D 0 Y := by
      ext; simp [koprivaMetric2D_apply]
    rw [h0, h1, tensorDiff_smul, tensorDiff_comm D h01 Y idx]; ring
  · change tensorDiff D 0 (koprivaMetric2D D X Y 0 1) idx +
      tensorDiff D 1 (koprivaMetric2D D X Y 1 1) idx = 0
    have h0 : koprivaMetric2D D X Y 0 1 = (-1 : ℝ) • tensorDiff D 1 X := by
      ext; simp [koprivaMetric2D_apply]
    have h1 : koprivaMetric2D D X Y 1 1 = tensorDiff D 0 X := by ext; simp [koprivaMetric2D_apply]
    rw [h0, h1, tensorDiff_smul, tensorDiff_comm D h01 X idx]; ring

/-- **Upper-triangular reduction of a bilinear sum against a skew-symmetric kernel**: when
`Φ k i = -Φ i k`, `∑ i, ∑ k, A i k * Φ i k` folds onto strictly upper-triangular pairs `i < k`. -/
theorem sum_mul_skew_eq_sum_lt {N : ℕ} (A Φ : Fin N → Fin N → ℝ)
    (hskew : ∀ i k : Fin N, Φ k i = -Φ i k) :
    (∑ i : Fin N, ∑ k : Fin N, A i k * Φ i k) =
      ∑ i : Fin N, ∑ k ∈ Finset.univ.filter (i < ·), (A i k - A k i) * Φ i k := by
  have hdiag : ∀ i : Fin N, Φ i i = 0 := fun i ↦ by linarith [hskew i i]
  have hsplit : ∀ i : Fin N, (∑ k : Fin N, A i k * Φ i k) =
      (∑ k ∈ Finset.univ.filter (i < ·), A i k * Φ i k) +
        ∑ k ∈ Finset.univ.filter (· < i), A i k * Φ i k := fun i ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·)]
    congr 1
    have hnot : Finset.univ.filter (fun k : Fin N ↦ ¬ i < k) =
        insert i (Finset.univ.filter (· < i)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt]
      exact ⟨fun h ↦ (le_iff_eq_or_lt.mp h).imp id id,
        fun h ↦ h.elim (fun he ↦ he.le) le_of_lt⟩
    rw [hnot, Finset.sum_insert (by simp), hdiag i, mul_zero, zero_add]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hlower : (∑ i : Fin N, ∑ k ∈ Finset.univ.filter (· < i), A i k * Φ i k) =
      ∑ i : Fin N, ∑ k ∈ Finset.univ.filter (i < ·), -(A k i * Φ i k) := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      split_ifs with hik
      · rw [hskew k i]; ring
      · rfl
  rw [hlower, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring

end CurvilinearNoncons

/-! ### 5. Three-Component Potential-Flow Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Physical conservative flux `![ρ v, v^2 / 2, 0]` for the 3-component potential-flow system. -/
noncomputable def potentialFlowFlux (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 0 * u 1, (u 1) ^ 2 / 2, 0]

theorem potentialFlowFlux_def :
    potentialFlowFlux = fun u ↦ ![u 0 * u 1, (u 1) ^ 2 / 2, 0] := by rfl

@[simp, grind =]
theorem potentialFlowFlux_apply (u : Fin 3 → ℝ) :
    potentialFlowFlux u = ![u 0 * u 1, (u 1) ^ 2 / 2, 0] := by rfl

/-- Nonconservative coupling matrix `H = [0, 1, 0]ᵀ` acting on `∂_x φ` in the momentum law. -/
def potentialFlowMat (_ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

theorem potentialFlowMat_def :
    potentialFlowMat = fun _ ↦ Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem potentialFlowMat_apply (u : Fin 3 → ℝ) (i : Fin 3) (j : Fin 1) :
    potentialFlowMat u i j = if i = 1 then 1 else 0 := by rfl

/-- Nonconservative potential state map `g(![ρ, v, φ]) = ![φ]`. -/
def potentialFlowState (u : Fin 3 → ℝ) : Fin 1 → ℝ := ![u 2]

theorem potentialFlowState_def : potentialFlowState = fun u ↦ ![u 2] := by rfl

@[simp, grind =]
theorem potentialFlowState_apply (u : Fin 3 → ℝ) : potentialFlowState u = ![u 2] := by rfl

/-- Total mechanical energy `U(![ρ, v, φ]) = ρ v^2 / 2 + ρ φ` serving as mathematical entropy. -/
noncomputable def potentialFlowEntropy (u : Fin 3 → ℝ) : ℝ := u 0 * (u 1) ^ 2 / 2 + u 0 * u 2

theorem potentialFlowEntropy_def :
    potentialFlowEntropy = fun u ↦ u 0 * (u 1) ^ 2 / 2 + u 0 * u 2 := by rfl

@[simp, grind =]
theorem potentialFlowEntropy_apply (u : Fin 3 → ℝ) :
    potentialFlowEntropy u = u 0 * (u 1) ^ 2 / 2 + u 0 * u 2 := by rfl

/-- Entropy variable vector `w(![ρ, v, φ]) = ∇U = ![v^2 / 2 + φ, ρ v, ρ]`. -/
noncomputable def potentialFlowEntropyVar (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(u 1) ^ 2 / 2 + u 2, u 0 * u 1, u 0]

theorem potentialFlowEntropyVar_def :
    potentialFlowEntropyVar = fun u ↦ ![(u 1) ^ 2 / 2 + u 2, u 0 * u 1, u 0] := by rfl

@[simp, grind =]
theorem potentialFlowEntropyVar_apply (u : Fin 3 → ℝ) :
    potentialFlowEntropyVar u = ![(u 1) ^ 2 / 2 + u 2, u 0 * u 1, u 0] := by rfl

/-- Physical energy flux `F(![ρ, v, φ]) = ρ v (v^2 / 2 + φ)`. -/
noncomputable def potentialFlowEntropyFlux (u : Fin 3 → ℝ) : ℝ :=
  u 0 * u 1 * ((u 1) ^ 2 / 2 + u 2)

theorem potentialFlowEntropyFlux_def :
    potentialFlowEntropyFlux = fun u ↦ u 0 * u 1 * ((u 1) ^ 2 / 2 + u 2) := by rfl

@[simp, grind =]
theorem potentialFlowEntropyFlux_apply (u : Fin 3 → ℝ) :
    potentialFlowEntropyFlux u = u 0 * u 1 * ((u 1) ^ 2 / 2 + u 2) := by rfl

/-- Two-point conservative flux `![(ρL vL + ρR vR) / 2, (vL^2 + vR^2) / 4, 0]`. -/
noncomputable def potentialFlowECFlux (uL uR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(uL 0 * uL 1 + uR 0 * uR 1) / 2, ((uL 1) ^ 2 + (uR 1) ^ 2) / 4, 0]

theorem potentialFlowECFlux_def : potentialFlowECFlux = fun uL uR ↦
    ![(uL 0 * uL 1 + uR 0 * uR 1) / 2, ((uL 1) ^ 2 + (uR 1) ^ 2) / 4, 0] := by rfl

@[simp, grind =]
theorem potentialFlowECFlux_apply (uL uR : Fin 3 → ℝ) : potentialFlowECFlux uL uR =
    ![(uL 0 * uL 1 + uR 0 * uR 1) / 2, ((uL 1) ^ 2 + (uR 1) ^ 2) / 4, 0] := by rfl

/-- Two-point nonconservative matrix `HNum(uL, uR) = [0, 1, 0]ᵀ`. -/
def potentialFlowECMat (_ _ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

theorem potentialFlowECMat_def :
    potentialFlowECMat = fun _ _ ↦ Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem potentialFlowECMat_apply (uL uR : Fin 3 → ℝ) (i : Fin 3) (j : Fin 1) :
    potentialFlowECMat uL uR i j = if i = 1 then 1 else 0 := by rfl

/-- Nonlinear Bernoulli steady-state manifold `{ u | ρ v = m₀ ∧ v^2 / 2 + φ = E₀ }`. -/
def bernoulliEquilibrium (m₀ E₀ : ℝ) : Set (Fin 3 → ℝ) :=
  { u : Fin 3 → ℝ | u 0 * u 1 = m₀ ∧ (u 1) ^ 2 / 2 + u 2 = E₀ }

theorem bernoulliEquilibrium_def (m₀ E₀ : ℝ) :
    bernoulliEquilibrium m₀ E₀ =
      { u : Fin 3 → ℝ | u 0 * u 1 = m₀ ∧ (u 1) ^ 2 / 2 + u 2 = E₀ } := by rfl

@[simp, grind =]
theorem mem_bernoulliEquilibrium_iff (m₀ E₀ : ℝ) (u : Fin 3 → ℝ) :
    u ∈ bernoulliEquilibrium m₀ E₀ ↔ u 0 * u 1 = m₀ ∧ (u 1) ^ 2 / 2 + u 2 = E₀ := by rfl

/-- Closed-form Tadmor flux potential `ψ(![ρ, v, φ]) = ρ v^3 / 2` of the potential-flow system. -/
theorem fluxPotential_potentialFlow (u : Fin 3 → ℝ) :
    fluxPotential potentialFlowFlux potentialFlowEntropyFlux potentialFlowEntropyVar u =
      u 0 * (u 1) ^ 3 / 2 := by
  rw [fluxPotential_apply, dotProduct, Fin.sum_univ_three]
  simp only [potentialFlowEntropyVar_apply, potentialFlowFlux_apply,
    potentialFlowEntropyFlux_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change ((u 1) ^ 2 / 2 + u 2) * (u 0 * u 1) + u 0 * u 1 * ((u 1) ^ 2 / 2) + u 0 * 0 -
    u 0 * u 1 * ((u 1) ^ 2 / 2 + u 2) = u 0 * (u 1) ^ 3 / 2; ring

/-- Fréchet derivative verification that `potentialFlowEntropyVar = ∇potentialFlowEntropy`. -/
theorem hasFDerivAt_potentialFlowEntropy (u : Fin 3 → ℝ) :
    HasFDerivAt potentialFlowEntropy
      (((u 1) ^ 2 / 2 + u 2) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) +
        (u 0 * u 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) +
        (u 0) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) u := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
  have h0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 0) p0 u := p0.hasFDerivAt
  have h1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 1) p1 u := p1.hasFDerivAt
  have h2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 2) p2 u := p2.hasFDerivAt
  have htot := ((h0.mul (h1.mul h1)).const_smul (2⁻¹ : ℝ)).add (h0.mul h2)
  have hfun : ((2⁻¹ : ℝ) • ((fun x : Fin 3 → ℝ ↦ x 0) *
      ((fun x : Fin 3 → ℝ ↦ x 1) * fun x : Fin 3 → ℝ ↦ x 1)) +
      (fun x : Fin 3 → ℝ ↦ x 0) * fun x : Fin 3 → ℝ ↦ x 2) = potentialFlowEntropy := by
    ext x; rw [potentialFlowEntropy_apply]; simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul]; ring
  rw [hfun] at htot
  refine htot.congr_fderiv ?_
  ext v; simp only [p0, p1, p2, add_apply, smul_apply, Pi.mul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]; ring

/-- **Non-vacuity witness**: `(potentialFlowECFlux, potentialFlowECMat)` is nonconservative
entropy-conservative on `Set.univ`. -/
theorem isNonconsEntropyConservative_potentialFlow :
    IsNonconsEntropyConservative Set.univ potentialFlowFlux potentialFlowEntropyFlux
      potentialFlowEntropyVar potentialFlowMat potentialFlowState
      potentialFlowECFlux potentialFlowECMat := by
  rw [isNonconsEntropyConservative_iff]
  refine ⟨fun u _ ↦ ?_, fun uL _ uR _ ↦ ?_, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
    fun uL _ uR _ ↦ ?_⟩
  · ext i; fin_cases i <;> simp [potentialFlowECFlux_apply, potentialFlowFlux_apply]; ring
  · ext i; fin_cases i <;> simp [potentialFlowECFlux_apply] <;> ring
  · rw [nonconsTadmorLHS_apply, fluxPotential_potentialFlow, fluxPotential_potentialFlow]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_one, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, potentialFlowEntropyVar_apply,
      potentialFlowECFlux_apply, potentialFlowECMat_apply, potentialFlowState_apply]
    change (((uR 1) ^ 2 / 2 + uR 2 - ((uL 1) ^ 2 / 2 + uL 2)) *
        ((uL 0 * uL 1 + uR 0 * uR 1) / 2) +
      (uR 0 * uR 1 - uL 0 * uL 1) * (((uL 1) ^ 2 + (uR 1) ^ 2) / 4) + (uR 0 - uL 0) * 0) -
      (2⁻¹ * (((uL 1) ^ 2 / 2 + uL 2) + ((uR 1) ^ 2 / 2 + uR 2)) * ((0 : ℝ) * (uR 2 - uL 2)) +
        2⁻¹ * (uL 0 * uL 1 + uR 0 * uR 1) * ((1 : ℝ) * (uR 2 - uL 2)) +
        2⁻¹ * (uL 0 + uR 0) * ((0 : ℝ) * (uR 2 - uL 2))) =
      uR 0 * (uR 1) ^ 3 / 2 - uL 0 * (uL 1) ^ 3 / 2; ring

/-- **Sharpness counterexample**: omitting the nonconservative matrix (`HNum = 0`) destroys
`IsNonconsEntropyConservative` on `Set.univ`. -/
theorem not_isNonconsEntropyConservative_potentialFlow_zeroMat :
    ¬ IsNonconsEntropyConservative Set.univ potentialFlowFlux potentialFlowEntropyFlux
      potentialFlowEntropyVar (0 : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 1) ℝ) potentialFlowState
      potentialFlowECFlux 0 := by
  intro h
  have ht := h.tadmor_eq (Set.mem_univ (![1, 1, 0] : Fin 3 → ℝ))
    (Set.mem_univ (![1, 1, 1] : Fin 3 → ℝ))
  rw [nonconsTadmorLHS_apply, fluxPotential_potentialFlow, fluxPotential_potentialFlow] at ht
  simp only [Pi.zero_apply, Matrix.zero_mulVec, dotProduct, Fin.sum_univ_three, Pi.sub_apply,
    potentialFlowEntropyVar_apply, potentialFlowECFlux_apply] at ht
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at ht

/-- **Entropy-stable witness**: adding identity-matrix dissipation `Λ = 1` produces a
nonconservative entropy-stable pair on `Set.univ`. -/
theorem isNonconsEntropyStable_potentialFlow_diss :
    IsNonconsEntropyStable Set.univ potentialFlowFlux potentialFlowEntropyFlux
      potentialFlowEntropyVar potentialFlowMat potentialFlowState
      (entropyStableFlux potentialFlowEntropyVar potentialFlowECFlux (fun _ _ ↦ 1))
      potentialFlowECMat := by
  refine isNonconsEntropyStable_entropyStableFlux isNonconsEntropyConservative_potentialFlow
    fun uL _ uR _ ↦ ?_
  rw [Matrix.one_mulVec, dotProduct]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- **Sharpness counterexample for entropy stability**: negative dissipation `Λ = -1` violates
`IsNonconsEntropyStable` on `Set.univ`. -/
theorem not_isNonconsEntropyStable_potentialFlow_antiDiss :
    ¬ IsNonconsEntropyStable Set.univ potentialFlowFlux potentialFlowEntropyFlux
      potentialFlowEntropyVar potentialFlowMat potentialFlowState
      (entropyStableFlux potentialFlowEntropyVar potentialFlowECFlux (fun _ _ ↦ -1))
      potentialFlowECMat := by
  intro h
  have hi := h.entropy_ineq (Set.mem_univ (![1, 0, 0] : Fin 3 → ℝ))
    (Set.mem_univ (![2, 0, 0] : Fin 3 → ℝ))
  rw [nonconsTadmorLHS_entropyStableFlux,
    isNonconsEntropyConservative_potentialFlow.tadmor_eq (Set.mem_univ _) (Set.mem_univ _)] at hi
  simp only [Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_three, Pi.sub_apply,
    potentialFlowEntropyVar_apply] at hi
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at hi

/-- **Exact two-point nonlinear Bernoulli well-balancedness** on `bernoulliEquilibrium m₀ E₀`. -/
theorem potentialFlow_wellBalanced_bernoulli (m₀ E₀ : ℝ) {uL uR : Fin 3 → ℝ}
    (huL : uL ∈ bernoulliEquilibrium m₀ E₀) (huR : uR ∈ bernoulliEquilibrium m₀ E₀) :
    potentialFlowECFlux uL uR +
        (2⁻¹ : ℝ) • (potentialFlowECMat uL uR *ᵥ
          (potentialFlowState uR - potentialFlowState uL)) =
      potentialFlowFlux uL := by
  obtain ⟨hmL, hEL⟩ := (mem_bernoulliEquilibrium_iff m₀ E₀ uL).mp huL
  obtain ⟨hmR, hER⟩ := (mem_bernoulliEquilibrium_iff m₀ E₀ uR).mp huR
  ext i; fin_cases i
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, potentialFlowECFlux_apply, potentialFlowECMat_apply,
      potentialFlowState_apply, potentialFlowFlux_apply, Pi.sub_apply]
    change (uL 0 * uL 1 + uR 0 * uR 1) / 2 + 2⁻¹ * ((0 : ℝ) * (uR 2 - uL 2)) = uL 0 * uL 1
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, potentialFlowECFlux_apply, potentialFlowECMat_apply,
      potentialFlowState_apply, potentialFlowFlux_apply, Pi.sub_apply]
    change ((uL 1) ^ 2 + (uR 1) ^ 2) / 4 + 2⁻¹ * ((1 : ℝ) * (uR 2 - uL 2)) = (uL 1) ^ 2 / 2
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, potentialFlowECFlux_apply, potentialFlowECMat_apply,
      potentialFlowState_apply, potentialFlowFlux_apply, Pi.sub_apply]
    change (0 : ℝ) + 2⁻¹ * ((0 : ℝ) * (uR 2 - uL 2)) = 0; ring

/-- **Finite-volume well-balancedness witness** on `bernoulliEquilibrium m₀ E₀`, instantiated on
distinct moving-water states `![1, 2, 0]` and `![2, 1, 3 / 2]` in `bernoulliEquilibrium 2 2`. -/
theorem fvNonconsFluxDiff_potentialFlow_bernoulli_eq_zero (m₀ E₀ : ℝ)
    {uL uC uR : Fin 3 → ℝ} (huL : uL ∈ bernoulliEquilibrium m₀ E₀)
    (huC : uC ∈ bernoulliEquilibrium m₀ E₀) (huR : uR ∈ bernoulliEquilibrium m₀ E₀) :
    fvNonconsFluxDiff potentialFlowState potentialFlowECFlux potentialFlowECMat uL uC uR = 0 ∧
      (![1, 2, 0] : Fin 3 → ℝ) ∈ bernoulliEquilibrium 2 2 ∧
      (![2, 1, 3 / 2] : Fin 3 → ℝ) ∈ bernoulliEquilibrium 2 2 ∧
      (![1, 2, 0] : Fin 3 → ℝ) ≠ (![2, 1, 3 / 2] : Fin 3 → ℝ) := by
  have hEC := isNonconsEntropyConservative_potentialFlow.mono
    (Set.subset_univ (bernoulliEquilibrium m₀ E₀))
  have hfv := (fvNonconsFluxDiff_eq_zero_iff hEC.isConsistent_flux hEC.isSymmetric_flux
    hEC.isSymmetric_mat).mpr (fun _ ha _ hb ↦ potentialFlow_wellBalanced_bernoulli m₀ E₀ ha hb)
    uL huL uC huC uR huR
  refine ⟨hfv, ?_, ?_, ?_⟩
  · rw [mem_bernoulliEquilibrium_iff]; norm_num
  · rw [mem_bernoulliEquilibrium_iff]; norm_num
  · intro h; have h0 := congr_fun h 0; norm_num at h0

/-- **Curvilinear high-order 2D Kopriva well-balancedness witness**: for any degree `P`,
arbitrary nodal maps `X, Y`, and any state `q` in `bernoulliEquilibrium m₀ E₀`,
`curvilinearVolTerm` with `gllDiffMatrix P` and `koprivaMetric2D` vanishes identically. -/
theorem curvilinearVolTerm_potentialFlow_kopriva2D_eq_zero (P : ℕ) (m₀ E₀ : ℝ)
    (X Y : (Fin 2 → Fin (P + 1)) → ℝ) {q : (Fin 2 → Fin (P + 1)) → (Fin 3 → ℝ)}
    (hq : ∀ idx, q idx ∈ bernoulliEquilibrium m₀ E₀) :
    curvilinearVolTerm (gllDiffMatrix P) (koprivaMetric2D (gllDiffMatrix P) X Y)
      (fun _ ↦ potentialFlowState) (fun _ ↦ potentialFlowECFlux)
      (fun _ ↦ potentialFlowECMat) q = 0 :=
  curvilinearVolTerm_eq_zero_of_wellBalanced (f := fun _ ↦ potentialFlowFlux)
    (sum_gllDiffMatrix_row P) (satisfiesMetricIdentities_kopriva2D (gllDiffMatrix P) X Y) hq
    fun _ _ huL _ huR ↦ potentialFlow_wellBalanced_bernoulli m₀ E₀ huL huR

end Witnesses

end NumericalAnalysis.SummationByParts
