module

public import PaperLib.NumericalAnalysis.SummationByParts.Operator
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Flux-Differencing Summation-by-Parts Semi-Discretizations

General mathematical infrastructure for flux-differencing semi-discretizations of
one-dimensional hyperbolic conservation and balance laws built on diagonal-norm function-space
summation-by-parts (FSBP) operators and two-point numerical fluxes:

1. **Flux-differencing volume term, boundary penalty, semi-discretization RHS, discrete mass, and
   discrete entropy**:
   `fluxDiffVolume`, arithmetic-mean reduction `fluxDiffVolume_arithmeticMean_apply` and
   `fluxDiffVolume_arithmeticMean`, `surfaceDiffVec`, `boundaryPenalty`, `fluxDiffRHS`,
   `discreteMass`, `discreteEntropy`, `leftBoundaryState`, and `rightBoundaryState`.
2. **Telescoping subcell finite-volume form**:
   `subcellFlux`, interior telescoping identity `telescoping_interior`, upper-block stiffness sum
   `sum_stiffness_upperBlock_eq_half`, and constant-state subcell consistency `subcellFlux_const`.
3. **Single-element discrete conservation**:
   volume conservation `sum_weight_smul_fluxDiffVolume`, boundary penalty contraction
   `sum_weight_smul_boundaryPenalty`, RHS mass identity `sum_weight_smul_fluxDiffRHS`, and
   semi-discrete time-derivative conservation theorems `hasDerivAt_discreteMass_fluxDiff` and
   `hasDerivAt_discreteMass_fluxDiff_withSource`.
4. **Volume entropy identity and single-element semi-discrete entropy conservation**
:
   volume entropy telescoping `sum_weight_mul_dotProduct_fluxDiffVolume`, bilinear boundary penalty
   contraction `sum_weight_mul_dotProduct_boundaryPenalty`, RHS entropy identity
   `sum_weight_mul_dotProduct_fluxDiffRHS`, semi-discrete entropy balance
   `hasDerivAt_discreteEntropy_fluxDiff`, physical-boundary specialization
   `hasDerivAt_discreteEntropy_fluxDiff_physical`, and balance-law source version
   `hasDerivAt_discreteEntropy_fluxDiff_withSource`.
5. **Multi-element coupling, total discrete conservation, and entropy conservation/stability**
:
   `coupledSurfaceFluxLeft`, `coupledSurfaceFluxRight`, `coupledFluxDiffRHS`, `totalDiscreteMass`,
   `totalDiscreteEntropy`, multi-element conservation `hasDerivAt_totalDiscreteMass_coupled`,
   general entropy balance `hasDerivAt_totalDiscreteEntropy_coupled`, entropy-conservative coupling
   `hasDerivAt_totalDiscreteEntropy_coupled_ec`, entropy-stable coupling
   `deriv_totalDiscreteEntropy_coupled_es_le`, matrix-dissipation exact/inequality forms
   `hasDerivAt_totalDiscreteEntropy_coupled_matrixDiss` and
   `deriv_totalDiscreteEntropy_coupled_matrixDiss_le`, and periodic-boundary corollaries.

## Main declarations

- `NumericalAnalysis.SummationByParts`: `fluxDiffVolume`, `fluxDiffVolume_apply_coord`,
  `fluxDiffVolume_arithmeticMean_apply`, `fluxDiffVolume_arithmeticMean`, `surfaceDiffVec`,
  `boundaryPenalty`, `fluxDiffRHS`, `discreteMass`, `discreteEntropy`, `leftBoundaryState`,
  `rightBoundaryState`, `subcellFlux`, `telescoping_interior`, `sum_stiffness_upperBlock_eq_half`,
  `subcellFlux_const`, `sum_weight_smul_fluxDiffVolume`, `sum_weight_smul_boundaryPenalty`,
  `sum_weight_smul_fluxDiffRHS`, `hasDerivAt_discreteMass`, `hasDerivAt_discreteMass_fluxDiff`,
  `hasDerivAt_discreteMass_fluxDiff_withSource`, `sum_weight_mul_dotProduct_fluxDiffVolume`,
  `sum_weight_mul_dotProduct_boundaryPenalty`, `sum_weight_mul_dotProduct_fluxDiffRHS`,
  `hasDerivAt_discreteEntropy`, `hasDerivAt_discreteEntropy_fluxDiff`,
  `hasDerivAt_discreteEntropy_fluxDiff_physical`,
  `hasDerivAt_discreteEntropy_fluxDiff_withSource`, `coupledSurfaceFluxLeft`,
  `coupledSurfaceFluxRight`, `coupledFluxDiffRHS`, `totalDiscreteMass`, `totalDiscreteEntropy`,
  `hasDerivAt_totalDiscreteMass_coupled`, `hasDerivAt_totalDiscreteEntropy_coupled`,
  `hasDerivAt_totalDiscreteEntropy_coupled_ec`, `deriv_totalDiscreteEntropy_coupled_es_le`,
  `hasDerivAt_totalDiscreteEntropy_coupled_matrixDiss`,
  `deriv_totalDiscreteEntropy_coupled_matrixDiss_le`,
  `hasDerivAt_totalDiscreteMass_coupled_periodic`,
  `hasDerivAt_totalDiscreteEntropy_coupled_ec_periodic`,
  `deriv_totalDiscreteEntropy_coupled_es_periodic_nonpos`,
  `hasDerivAt_totalDiscreteEntropy_coupled_ec_wrapPeriodic`,
  `deriv_totalDiscreteEntropy_coupled_es_wrapPeriodic_nonpos`.
-/

@[expose] public section

namespace NumericalAnalysis.SummationByParts

open scoped Matrix

/-! ### Private Summation Helpers -/

private lemma sum_sbpBoundaryOp_diag_mul {N : ℕ} (hN : 2 ≤ N) (g : Fin N → ℝ) :
    ∑ i : Fin N, sbpBoundaryOp N i i * g i = g ⟨N - 1, by omega⟩ - g ⟨0, by omega⟩ := by
  have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by
    intro hEq
    have := congr_arg Fin.val hEq
    dsimp at this
    omega
  rw [Finset.sum_eq_add (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) hne]
  · rw [sbpBoundaryOp_apply_zero_zero hN, sbpBoundaryOp_apply_last_last hN]; ring
  · intro i _ hnot
    have hi0' : 0 < i.val := by have : i.val ≠ 0 := fun h ↦ hnot.1 (Fin.ext h); omega
    have hiN' : i.val < N - 1 := by have : i.val ≠ N - 1 := fun h ↦ hnot.2 (Fin.ext h); omega
    rw [sbpBoundaryOp_apply_interior hN hi0' hiN', zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma sum_coupled_sub_eq_endpoints {M : Type*} [AddCommGroup M] :
    ∀ {n : ℕ} (gL gR : Fin (n + 1) → M),
      (∀ j : Fin n, gR ⟨j.val, by omega⟩ = gL ⟨j.val + 1, by omega⟩) →
      ∑ k : Fin (n + 1), (gL k - gR k) = gL ⟨0, by omega⟩ - gR ⟨n, by omega⟩
  | 0, _, _, _ => by simp
  | n + 1, gL, gR, hmatch => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_coupled_sub_eq_endpoints
      (fun k : Fin (n + 1) ↦ gL k.castSucc) (fun k : Fin (n + 1) ↦ gR k.castSucc)
      (fun j ↦ hmatch ⟨j.val, by omega⟩)
    have hlast : gR ⟨n, by omega⟩ = gL ⟨n + 1, by omega⟩ := hmatch ⟨n, by omega⟩
    simp only [Fin.castSucc_mk, Fin.last] at ih ⊢
    rw [ih, hlast]; abel

private lemma sum_coupled_interface_split :
    ∀ {n : ℕ} (a b : Fin (n + 1) → ℝ),
      ∑ k : Fin (n + 1), (b k - a k) =
        (b ⟨n, by omega⟩ - a ⟨0, by omega⟩) +
          ∑ j : Fin n, (b ⟨j.val, by omega⟩ - a ⟨j.val + 1, by omega⟩)
  | 0, _, _ => by simp
  | n + 1, a, b => by
    rw [Fin.sum_univ_castSucc (f := fun k : Fin (n + 2) ↦ b k - a k),
      Fin.sum_univ_castSucc
        (f := fun j : Fin (n + 1) ↦ b ⟨j.val, by omega⟩ - a ⟨j.val + 1, by omega⟩)]
    have ih := sum_coupled_interface_split
      (fun k : Fin (n + 1) ↦ a k.castSucc) (fun k : Fin (n + 1) ↦ b k.castSucc)
    simp only [Fin.castSucc_mk, Fin.last] at ih ⊢
    rw [ih]
    have hsum :
        ∑ j : Fin n, (b ⟨(j.castSucc : Fin (n + 1)).val, by omega⟩ -
            a ⟨(j.castSucc : Fin (n + 1)).val + 1, by omega⟩) =
          ∑ j : Fin n, (b ⟨j.val, by omega⟩ - a ⟨j.val + 1, by omega⟩) := rfl
    rw [hsum]; ring

/-! ### Flux-Differencing Volume Term, Boundary Penalty, and Semi-Discretization RHS -/

section FluxDiffDefs

/-- Flux-differencing volume derivative operator
`vol_i = ∑ n, (2 * D i n) • fVol (u i) (u n)` associated with differentiation matrix `D` and
two-point volume flux `fVol`. -/
def fluxDiffVolume {N m : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin m → ℝ) (i : Fin N) : Fin m → ℝ :=
  ∑ n : Fin N, (2 * D i n) • fVol (u i) (u n)

theorem fluxDiffVolume_def {N m : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin m → ℝ) :
    fluxDiffVolume D fVol u = fun i ↦ ∑ n : Fin N, (2 * D i n) • fVol (u i) (u n) := rfl

@[simp, grind =]
theorem fluxDiffVolume_apply {N m : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin m → ℝ) (i : Fin N) :
    fluxDiffVolume D fVol u i = ∑ n : Fin N, (2 * D i n) • fVol (u i) (u n) := rfl

/-- Componentwise expansion of `fluxDiffVolume`. -/
theorem fluxDiffVolume_apply_coord {N m : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin m → ℝ) (i : Fin N) (c : Fin m) :
    fluxDiffVolume D fVol u i c = ∑ n : Fin N, 2 * D i n * fVol (u i) (u n) c := by
  simp [fluxDiffVolume_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Arithmetic-mean reduction (componentwise): for an FSBP operator with `1 ∈ F`, using the
arithmetic-mean two-point volume flux reduces `fluxDiffVolume` to `(D *ᵥ f(u))_i`. -/
theorem fluxDiffVolume_arithmeticMean_apply {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin m → ℝ) (i : Fin N) (c : Fin m) :
    fluxDiffVolume D (arithmeticMeanFlux f) u i c = (D *ᵥ (fun j ↦ f (u j) c)) i := by
  rw [fluxDiffVolume_apply_coord]
  have hterm : ∀ n : Fin N,
      2 * D i n * arithmeticMeanFlux f (u i) (u n) c =
        D i n * f (u i) c + D i n * f (u n) c := fun n ↦ by
    rw [arithmeticMeanFlux_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hFSBP.row_sum_eq_zero h1 i,
    zero_mul, zero_add]
  rfl

/-- Arithmetic-mean reduction (vector form): for an FSBP operator with `1 ∈ F`, using the
arithmetic-mean two-point volume flux yields `∑ n, D i n • f (u n)`. -/
theorem fluxDiffVolume_arithmeticMean {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin m → ℝ) (i : Fin N) :
    fluxDiffVolume D (arithmeticMeanFlux f) u i = ∑ n : Fin N, D i n • f (u n) := by
  ext c
  rw [fluxDiffVolume_arithmeticMean_apply hFSBP h1 f u i c]
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Two-component boundary flux difference vector `R f - fSurf` for field component `c`. -/
def surfaceDiffVec {N m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (fSurfL fSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) (c : Fin m) : Fin 2 → ℝ :=
  ![(boundaryRestriction N *ᵥ (fun j ↦ f (u j) c)) 0 - fSurfL c,
    (boundaryRestriction N *ᵥ (fun j ↦ f (u j) c)) 1 - fSurfR c]

theorem surfaceDiffVec_def {N m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (fSurfL fSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) (c : Fin m) :
    surfaceDiffVec f fSurfL fSurfR u c =
      ![(boundaryRestriction N *ᵥ (fun j ↦ f (u j) c)) 0 - fSurfL c,
        (boundaryRestriction N *ᵥ (fun j ↦ f (u j) c)) 1 - fSurfR c] := rfl

@[simp, grind =]
theorem surfaceDiffVec_zero {N m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (fSurfL fSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) (c : Fin m) :
    surfaceDiffVec f fSurfL fSurfR u c 0 =
      (boundaryRestriction N *ᵥ (fun j ↦ f (u j) c)) 0 - fSurfL c := rfl

@[simp, grind =]
theorem surfaceDiffVec_one {N m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (fSurfL fSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) (c : Fin m) :
    surfaceDiffVec f fSurfL fSurfR u c 1 =
      (boundaryRestriction N *ᵥ (fun j ↦ f (u j) c)) 1 - fSurfR c := rfl

/-- Left slot of `surfaceDiffVec` equals `f (u 0) c - fSurfL c` when `0 < N`. -/
theorem surfaceDiffVec_zero_of_pos {N m : ℕ} (hN : 0 < N) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (fSurfL fSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) (c : Fin m) :
    surfaceDiffVec f fSurfL fSurfR u c 0 = f (u ⟨0, hN⟩) c - fSurfL c := by
  rw [surfaceDiffVec_zero, boundaryRestriction_mulVec_zero hN]

/-- Right slot of `surfaceDiffVec` equals `f (u (N - 1)) c - fSurfR c` when `0 < N`. -/
theorem surfaceDiffVec_one_of_pos {N m : ℕ} (hN : 0 < N) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (fSurfL fSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) (c : Fin m) :
    surfaceDiffVec f fSurfL fSurfR u c 1 = f (u ⟨N - 1, by omega⟩) c - fSurfR c := by
  rw [surfaceDiffVec_one, boundaryRestriction_mulVec_one hN]

/-- Simultaneous approximation term (SAT) boundary penalty `P⁻¹ Rᵀ B (R f - fSurf)` at node `i`
and field component `c`. -/
noncomputable def boundaryPenalty {N m : ℕ} (p : Fin N → ℝ) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (fSurfL fSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) (i : Fin N) (c : Fin m) : ℝ :=
  (p i)⁻¹ * (((boundaryRestriction N)ᵀ * boundaryMatrix) *ᵥ
    surfaceDiffVec f fSurfL fSurfR u c) i

theorem boundaryPenalty_def {N m : ℕ} (p : Fin N → ℝ) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (fSurfL fSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) :
    boundaryPenalty p f fSurfL fSurfR u =
      fun i c ↦ (p i)⁻¹ * (((boundaryRestriction N)ᵀ * boundaryMatrix) *ᵥ
        surfaceDiffVec f fSurfL fSurfR u c) i := rfl

@[simp, grind =]
theorem boundaryPenalty_apply {N m : ℕ} (p : Fin N → ℝ) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (fSurfL fSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) (i : Fin N) (c : Fin m) :
    boundaryPenalty p f fSurfL fSurfR u i c =
      (p i)⁻¹ * (((boundaryRestriction N)ᵀ * boundaryMatrix) *ᵥ
        surfaceDiffVec f fSurfL fSurfR u c) i := rfl

/-- Explicit evaluation of `boundaryPenalty` at the left boundary node `0` when `2 ≤ N`. -/
theorem boundaryPenalty_zero {N m : ℕ} (hN : 2 ≤ N) (p : Fin N → ℝ)
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (fSurfL fSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) :
    boundaryPenalty p f fSurfL fSurfR u ⟨0, by omega⟩ =
      (p ⟨0, by omega⟩)⁻¹ • (fSurfL - f (u ⟨0, by omega⟩)) := by
  have h0N : (0 : ℕ) ≠ N - 1 := by omega
  ext c
  rw [boundaryPenalty_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    boundaryMatrix_zero_zero, boundaryMatrix_zero_one, boundaryMatrix_one_zero,
    boundaryMatrix_one_one, boundaryRestriction_apply, Fin.isValue,
    surfaceDiffVec_zero_of_pos (by omega : 0 < N),
    surfaceDiffVec_one_of_pos (by omega : 0 < N), h0N, ↓reduceIte, one_ne_zero]
  ring

/-- Explicit evaluation of `boundaryPenalty` at the right boundary node `N - 1` when `2 ≤ N`. -/
theorem boundaryPenalty_last {N m : ℕ} (hN : 2 ≤ N) (p : Fin N → ℝ)
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (fSurfL fSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) :
    boundaryPenalty p f fSurfL fSurfR u ⟨N - 1, by omega⟩ =
      (p ⟨N - 1, by omega⟩)⁻¹ • (f (u ⟨N - 1, by omega⟩) - fSurfR) := by
  have hN0 : N - 1 ≠ 0 := by omega
  ext c
  rw [boundaryPenalty_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    boundaryMatrix_zero_zero, boundaryMatrix_zero_one, boundaryMatrix_one_zero,
    boundaryMatrix_one_one, boundaryRestriction_apply, Fin.isValue,
    surfaceDiffVec_zero_of_pos (by omega : 0 < N),
    surfaceDiffVec_one_of_pos (by omega : 0 < N), hN0, ↓reduceIte, one_ne_zero]
  ring

/-- `boundaryPenalty` vanishes at every interior node `0 < i < N - 1`. -/
theorem boundaryPenalty_interior {N m : ℕ} (p : Fin N → ℝ) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (fSurfL fSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) {i : Fin N}
    (hi0 : 0 < i.val) (hiN : i.val < N - 1) :
    boundaryPenalty p f fSurfL fSurfR u i = 0 := by
  ext c
  rw [boundaryPenalty_apply, Pi.zero_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    boundaryMatrix_zero_zero, boundaryMatrix_zero_one, boundaryMatrix_one_zero,
    boundaryMatrix_one_one, boundaryRestriction_apply, Fin.isValue, hi0.ne', hiN.ne, ↓reduceIte,
    one_ne_zero]
  ring

/-- Right-hand side `-vol + P⁻¹ Rᵀ B (R f - fSurf)` of the single-element flux-differencing
semi-discretization. -/
noncomputable def fluxDiffRHS {N m : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (fSurfL fSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) (i : Fin N) : Fin m → ℝ :=
  -fluxDiffVolume D fVol u i + boundaryPenalty p f fSurfL fSurfR u i

theorem fluxDiffRHS_def {N m : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (fSurfL fSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) :
    fluxDiffRHS p D f fVol fSurfL fSurfR u =
      fun i ↦ -fluxDiffVolume D fVol u i + boundaryPenalty p f fSurfL fSurfR u i := rfl

@[simp, grind =]
theorem fluxDiffRHS_apply {N m : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (fSurfL fSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) (i : Fin N) :
    fluxDiffRHS p D f fVol fSurfL fSurfR u i =
      -fluxDiffVolume D fVol u i + boundaryPenalty p f fSurfL fSurfR u i := rfl

/-- Discrete mass `1ᵀ P u = ∑ i, p i • u i` on a single element. -/
def discreteMass {N m : ℕ} (p : Fin N → ℝ) (u : Fin N → Fin m → ℝ) : Fin m → ℝ :=
  ∑ i : Fin N, p i • u i

theorem discreteMass_def {N m : ℕ} (p : Fin N → ℝ) (u : Fin N → Fin m → ℝ) :
    discreteMass p u = ∑ i : Fin N, p i • u i := rfl

@[simp, grind =]
theorem discreteMass_apply {N m : ℕ} (p : Fin N → ℝ) (u : Fin N → Fin m → ℝ) (c : Fin m) :
    discreteMass p u c = ∑ i : Fin N, p i * u i c := by
  simp [discreteMass, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Discrete entropy `1ᵀ P S(u) = ∑ i, p i * S (u i)` on a single element. -/
def discreteEntropy {N m : ℕ} (p : Fin N → ℝ) (S : (Fin m → ℝ) → ℝ)
    (u : Fin N → Fin m → ℝ) : ℝ :=
  ∑ i : Fin N, p i * S (u i)

theorem discreteEntropy_def {N m : ℕ} (p : Fin N → ℝ) (S : (Fin m → ℝ) → ℝ)
    (u : Fin N → Fin m → ℝ) :
    discreteEntropy p S u = ∑ i : Fin N, p i * S (u i) := rfl

/-- Left endpoint nodal state `u 0` of an `N`-node element (totalized to `0` when `N = 0`). -/
def leftBoundaryState {N m : ℕ} (u : Fin N → Fin m → ℝ) : Fin m → ℝ :=
  if h : 0 < N then u ⟨0, h⟩ else 0

theorem leftBoundaryState_def {N m : ℕ} (u : Fin N → Fin m → ℝ) :
    leftBoundaryState u = if h : 0 < N then u ⟨0, h⟩ else 0 := rfl

@[simp, grind =]
theorem leftBoundaryState_of_pos {N m : ℕ} (hN : 0 < N) (u : Fin N → Fin m → ℝ) :
    leftBoundaryState u = u ⟨0, hN⟩ := by
  simp [leftBoundaryState, hN]

/-- Right endpoint nodal state `u (N - 1)` of an `N`-node element (totalized to `0` when
`N = 0`). -/
def rightBoundaryState {N m : ℕ} (u : Fin N → Fin m → ℝ) : Fin m → ℝ :=
  if h : 0 < N then u ⟨N - 1, by omega⟩ else 0

theorem rightBoundaryState_def {N m : ℕ} (u : Fin N → Fin m → ℝ) :
    rightBoundaryState u = if h : 0 < N then u ⟨N - 1, by omega⟩ else 0 := rfl

@[simp, grind =]
theorem rightBoundaryState_of_pos {N m : ℕ} (hN : 0 < N) (u : Fin N → Fin m → ℝ) :
    rightBoundaryState u = u ⟨N - 1, by omega⟩ := by
  simp [rightBoundaryState, hN]

end FluxDiffDefs

/-! ### Telescoping Subcell Finite-Volume Form -/

section TelescopingSubcell

/-- Subcell finite-volume flux
`f̄_{i + 1/2} = ∑_{k ≤ i} ∑_{l > i} (2 * Q_{k, l}) • fVol (u k) (u l)` induced by a
diagonal-norm SBP operator `(p, D)` and two-point volume flux `fVol`. -/
def subcellFlux {N m : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin m → ℝ) (i : Fin N) :
    Fin m → ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val ≤ i.val),
    ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ i.val < l.val),
      (2 * stiffnessMatrix p D k l) • fVol (u k) (u l)

theorem subcellFlux_def {N m : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin m → ℝ) (i : Fin N) :
    subcellFlux p D fVol u i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val ≤ i.val),
        ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ i.val < l.val),
          (2 * stiffnessMatrix p D k l) • fVol (u k) (u l) := rfl

/-- Telescoping subcell finite-volume identity at every interior node `0 < i < N - 1`:
`p i • fluxDiffVolume D fVol u i = subcellFlux p D fVol u i - subcellFlux p D fVol u (i - 1)`. -/
theorem telescoping_interior {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)}
    {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} {u : Fin N → Fin m → ℝ}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (hsym : IsSymmetricFlux Ω fVol)
    (hu : ∀ j, u j ∈ Ω) {i : Fin N} (hi0 : 0 < i.val) (hiN : i.val < N - 1) :
    p i • fluxDiffVolume D fVol u i =
      subcellFlux p D fVol u i - subcellFlux p D fVol u ⟨i.val - 1, by omega⟩ := by
  let T : Fin N → Fin N → Fin m → ℝ := fun k l ↦ (2 * stiffnessMatrix p D k l) • fVol (u k) (u l)
  let sLt : Finset (Fin N) := Finset.univ.filter (fun k : Fin N ↦ k.val < i.val)
  let sGt : Finset (Fin N) := Finset.univ.filter (fun l : Fin N ↦ i.val < l.val)
  have hLe_eq : Finset.univ.filter (fun k : Fin N ↦ k.val ≤ i.val) = insert i sLt := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, sLt,
      Fin.ext_iff]; omega
  have hLePrev_eq : Finset.univ.filter (fun k : Fin N ↦ k.val ≤ i.val - 1) = sLt := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sLt]; omega
  have hGtPrev_eq : Finset.univ.filter (fun l : Fin N ↦ i.val - 1 < l.val) = insert i sGt := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, sGt,
      Fin.ext_iff]; omega
  have hi_not_sLt : i ∉ sLt := by simp [sLt]
  have hi_not_sGt : i ∉ sGt := by simp [sGt]
  have hsub_i : subcellFlux p D fVol u i = (∑ l ∈ sGt, T i l) + ∑ k ∈ sLt, ∑ l ∈ sGt, T k l := by
    rw [subcellFlux_def, hLe_eq, Finset.sum_insert hi_not_sLt]
  have hsub_prev : subcellFlux p D fVol u ⟨i.val - 1, by omega⟩ =
      (∑ k ∈ sLt, T k i) + ∑ k ∈ sLt, ∑ l ∈ sGt, T k l := by
    rw [subcellFlux_def]
    change (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val ≤ i.val - 1),
        ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ i.val - 1 < l.val), T k l) = _
    rw [hLePrev_eq]
    simp_rw [hGtPrev_eq, Finset.sum_insert hi_not_sGt, Finset.sum_add_distrib]
  have hdiff : subcellFlux p D fVol u i - subcellFlux p D fVol u ⟨i.val - 1, by omega⟩ =
      (∑ l ∈ sGt, T i l) - ∑ k ∈ sLt, T k i := by rw [hsub_i, hsub_prev]; abel
  have hskew : -(∑ k ∈ sLt, T k i) = ∑ k ∈ sLt, T i k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := by
      have hklt : k.val < i.val := (Finset.mem_filter.mp hk).2
      intro hEq; subst hEq; exact lt_irrefl _ hklt
    have hQ := hFSBP.stiffness_skew_of_ne hN hki.symm
    have hf := hsym.apply (hu k) (hu i)
    simp only [T, hQ, hf, mul_neg, neg_smul, neg_neg]
  have hdiag : T i i = 0 := by
    simp only [T, hFSBP.stiffness_diag_interior hN hi0 hiN, mul_zero, zero_smul]
  have huniv : (Finset.univ : Finset (Fin N)) = insert i (sLt ∪ sGt) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      true_and, sLt, sGt, Fin.ext_iff, true_iff]; omega
  have hi_not_union : i ∉ sLt ∪ sGt := by simp [sLt, sGt]
  have hdisj : Disjoint sLt sGt := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    omega
  have hlhs : p i • fluxDiffVolume D fVol u i = ∑ j : Fin N, T i j := by
    rw [fluxDiffVolume_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
    change (p i * (2 * D i j)) • fVol (u i) (u j) =
      (2 * stiffnessMatrix p D i j) • fVol (u i) (u j)
    rw [stiffnessMatrix_apply]; congr 1; ring
  rw [hlhs, hdiff, sub_eq_add_neg, hskew, huniv, Finset.sum_insert hi_not_union,
    Finset.sum_union hdisj, hdiag, zero_add, add_comm]

/-- Upper-right stiffness block sum identity: for `2 ≤ N`, an FSBP operator with `1 ∈ F`, and
any node `i` with `i < N - 1`, `∑_{k ≤ i} ∑_{l > i} Q_{k, l} = 2⁻¹`. -/
theorem sum_stiffness_upperBlock_eq_half {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) {i : Fin N} (hiN : i.val < N - 1) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val ≤ i.val),
      ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ i.val < l.val),
        stiffnessMatrix p D k l = 2⁻¹ := by
  let S : Finset (Fin N) := Finset.univ.filter (fun k : Fin N ↦ k.val ≤ i.val)
  have hcompl : Finset.univ.filter (fun l : Fin N ↦ i.val < l.val) = Sᶜ := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, S]; omega
  rw [hcompl]
  have hrow : ∀ k : Fin N,
      ∑ l ∈ Sᶜ, stiffnessMatrix p D k l = -∑ l ∈ S, stiffnessMatrix p D k l := fun k ↦ by
    have hsum : ∑ l ∈ S, stiffnessMatrix p D k l + ∑ l ∈ Sᶜ, stiffnessMatrix p D k l = 0 := by
      rw [Finset.sum_add_sum_compl]; exact hFSBP.stiffness_row_sum_eq_zero h1 k
    linarith
  have hneg : ∑ k ∈ S, ∑ l ∈ Sᶜ, stiffnessMatrix p D k l =
      -∑ k ∈ S, ∑ l ∈ S, stiffnessMatrix p D k l := by simp_rw [hrow, Finset.sum_neg_distrib]
  have hswap : ∑ k ∈ S, ∑ l ∈ S, stiffnessMatrix p D k l =
      ∑ k ∈ S, ∑ l ∈ S, stiffnessMatrix p D l k := Finset.sum_comm
  have hsym_sum :
      2 * (∑ k ∈ S, ∑ l ∈ S, stiffnessMatrix p D k l) = ∑ k ∈ S, ∑ l ∈ S, sbpBoundaryOp N k l := by
    calc
      2 * (∑ k ∈ S, ∑ l ∈ S, stiffnessMatrix p D k l)
          = (∑ k ∈ S, ∑ l ∈ S, stiffnessMatrix p D k l) +
              (∑ k ∈ S, ∑ l ∈ S, stiffnessMatrix p D l k) := by rw [two_mul, ← hswap]
      _ = ∑ k ∈ S, ∑ l ∈ S, (stiffnessMatrix p D k l + stiffnessMatrix p D l k) := by
            simp_rw [← Finset.sum_add_distrib]
      _ = ∑ k ∈ S, ∑ l ∈ S, sbpBoundaryOp N k l := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            have hkl := congr_fun (congr_fun hFSBP.sbp_eq k) l
            simpa [Matrix.add_apply, Matrix.transpose_apply] using hkl
  have h0_mem : (⟨0, by omega⟩ : Fin N) ∈ S := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]; exact Nat.zero_le i.val
  have hbdy : ∑ k ∈ S, ∑ l ∈ S, sbpBoundaryOp N k l = -1 := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin N)]
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin N)]
      · exact sbpBoundaryOp_apply_zero_zero hN
      · intro l _ hl; exact sbpBoundaryOp_apply_of_ne hN hl.symm
      · intro hnot; exact absurd h0_mem hnot
    · intro k hkS hk0
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [sbpBoundaryOp_apply_of_two_le hN]
      have hk_le : k.val ≤ i.val := (Finset.mem_filter.mp hkS).2
      have hk_ne0 : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      have hk_neN : k.val ≠ N - 1 := by omega
      simp [hk_ne0, hk_neN]
    · intro hnot; exact absurd h0_mem hnot
  linarith

/-- Consistency of the subcell finite-volume flux on a constant state: when `u_k = u₀ ∈ Ω` for
all `k`, `subcellFlux p D fVol (fun _ ↦ u₀) i = f u₀` for every `i < N - 1`. -/
theorem subcellFlux_const {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (hcons : IsConsistentFlux Ω f fVol) {u₀ : Fin m → ℝ} (hu : u₀ ∈ Ω)
    {i : Fin N} (hiN : i.val < N - 1) :
    subcellFlux p D fVol (fun _ ↦ u₀) i = f u₀ := by
  rw [subcellFlux_def]
  simp_rw [hcons.apply hu, ← Finset.sum_smul, ← Finset.mul_sum]
  rw [sum_stiffness_upperBlock_eq_half hN hFSBP h1 hiN]
  norm_num

end TelescopingSubcell

/-! ### Single-Element Discrete Conservation -/

section SingleElementConservation

/-- Algebraic volume conservation identity: for `2 ≤ N`, a diagonal-norm FSBP operator, and a
consistent symmetric two-point volume flux,
`∑ i, p i • fluxDiffVolume D fVol u i = f (u (N - 1)) - f (u 0)`. -/
theorem sum_weight_smul_fluxDiffVolume {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u : Fin N → Fin m → ℝ}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (hcons : IsConsistentFlux Ω f fVol)
    (hsym : IsSymmetricFlux Ω fVol) (hu : ∀ i, u i ∈ Ω) :
    ∑ i : Fin N, p i • fluxDiffVolume D fVol u i =
      f (u ⟨N - 1, by omega⟩) - f (u ⟨0, by omega⟩) := by
  ext c
  rw [Finset.sum_apply, Pi.sub_apply]
  have h1 :
      ∑ i : Fin N, (p i • fluxDiffVolume D fVol u i) c =
        ∑ i : Fin N, ∑ j : Fin N, 2 * stiffnessMatrix p D i j * fVol (u i) (u j) c := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, fluxDiffVolume_apply_coord, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [stiffnessMatrix_apply]; ring
  rw [h1]
  have hswap :
      ∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D i j * fVol (u i) (u j) c =
        ∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D j i * fVol (u i) (u j) c := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym.apply (hu j) (hu i)]
  have hsym_step :
      ∑ i : Fin N, ∑ j : Fin N, 2 * stiffnessMatrix p D i j * fVol (u i) (u j) c =
        ∑ i : Fin N, ∑ j : Fin N, sbpBoundaryOp N i j * fVol (u i) (u j) c := by
    calc
      ∑ i : Fin N, ∑ j : Fin N, 2 * stiffnessMatrix p D i j * fVol (u i) (u j) c
          = (∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D i j * fVol (u i) (u j) c) +
              (∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D j i * fVol (u i) (u j) c) := by
            rw [← hswap, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin N, ∑ j : Fin N,
            (stiffnessMatrix p D i j + stiffnessMatrix p D j i) * fVol (u i) (u j) c := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin N, ∑ j : Fin N, sbpBoundaryOp N i j * fVol (u i) (u j) c := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hij := congr_fun (congr_fun hFSBP.sbp_eq i) j
            simp only [Matrix.add_apply, Matrix.transpose_apply] at hij
            rw [hij]
  rw [hsym_step]
  have hdiag : ∀ i : Fin N,
      ∑ j : Fin N, sbpBoundaryOp N i j * fVol (u i) (u j) c =
        sbpBoundaryOp N i i * f (u i) c := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · rw [hcons.apply (hu i)]
    · intro j _ hj; rw [sbpBoundaryOp_apply_of_ne hN hj.symm, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  simp_rw [hdiag]
  exact sum_sbpBoundaryOp_diag_mul hN (fun i ↦ f (u i) c)

/-- General weighted bilinear contraction of `boundaryPenalty`: for `0 < N` and nonzero weights
`p`, contracting `p i * (g i ⬝ᵥ boundaryPenalty p f fSurfL fSurfR u i)` over all nodes reduces to
the endpoint flux differences. -/
theorem sum_weight_mul_dotProduct_boundaryPenalty {N m : ℕ} {p : Fin N → ℝ}
    (hN : 0 < N) (hp : ∀ i, p i ≠ 0) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (fSurfL fSurfR : Fin m → ℝ) (u g : Fin N → Fin m → ℝ) :
    ∑ i : Fin N, p i * (g i ⬝ᵥ boundaryPenalty p f fSurfL fSurfR u i) =
      g ⟨N - 1, by omega⟩ ⬝ᵥ (f (u ⟨N - 1, by omega⟩) - fSurfR) -
        g ⟨0, hN⟩ ⬝ᵥ (f (u ⟨0, hN⟩) - fSurfL) := by
  have h1 :
      ∑ i : Fin N, p i * (g i ⬝ᵥ boundaryPenalty p f fSurfL fSurfR u i) =
        ∑ c : Fin m,
          (fun i ↦ g i c) ⬝ᵥ
            (((boundaryRestriction N)ᵀ * boundaryMatrix) *ᵥ
              surfaceDiffVec f fSurfL fSurfR u c) := by
    calc
      ∑ i : Fin N, p i * (g i ⬝ᵥ boundaryPenalty p f fSurfL fSurfR u i)
          = ∑ i : Fin N, ∑ c : Fin m,
              g i c * (((boundaryRestriction N)ᵀ * boundaryMatrix) *ᵥ
                surfaceDiffVec f fSurfL fSurfR u c) i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [boundaryPenalty_apply]
            have hpi : p i * (p i)⁻¹ = 1 := mul_inv_cancel₀ (hp i)
            calc
              p i * (g i c * ((p i)⁻¹ *
                  (((boundaryRestriction N)ᵀ * boundaryMatrix) *ᵥ
                    surfaceDiffVec f fSurfL fSurfR u c) i))
                  = (p i * (p i)⁻¹) * (g i c *
                      (((boundaryRestriction N)ᵀ * boundaryMatrix) *ᵥ
                        surfaceDiffVec f fSurfL fSurfR u c) i) := by ring
              _ = g i c * (((boundaryRestriction N)ᵀ * boundaryMatrix) *ᵥ
                    surfaceDiffVec f fSurfL fSurfR u c) i := by rw [hpi, one_mul]
      _ = ∑ c : Fin m, (fun i ↦ g i c) ⬝ᵥ
            (((boundaryRestriction N)ᵀ * boundaryMatrix) *ᵥ
              surfaceDiffVec f fSurfL fSurfR u c) := by rw [Finset.sum_comm]; rfl
  rw [h1]
  have hcomp : ∀ c : Fin m,
      (fun i ↦ g i c) ⬝ᵥ
        (((boundaryRestriction N)ᵀ * boundaryMatrix) *ᵥ surfaceDiffVec f fSurfL fSurfR u c) =
        g ⟨N - 1, by omega⟩ c * (f (u ⟨N - 1, by omega⟩) c - fSurfR c) -
          g ⟨0, hN⟩ c * (f (u ⟨0, hN⟩) c - fSurfL c) := fun c ↦ by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, boundaryMatrix_zero_zero,
      boundaryMatrix_zero_one, boundaryMatrix_one_zero, boundaryMatrix_one_one, Fin.isValue,
      surfaceDiffVec_zero_of_pos hN, surfaceDiffVec_one_of_pos hN]
    have hg0 : ∑ x : Fin N, boundaryRestriction N 0 x * g x c = g ⟨0, hN⟩ c :=
      boundaryRestriction_mulVec_zero hN (fun i ↦ g i c)
    have hg1 : ∑ x : Fin N, boundaryRestriction N 1 x * g x c = g ⟨N - 1, by omega⟩ c :=
      boundaryRestriction_mulVec_one hN (fun i ↦ g i c)
    rw [hg0, hg1]; ring
  simp_rw [hcomp, Finset.sum_sub_distrib]
  rfl

/-- Weighted mass contraction of `boundaryPenalty`: for `0 < N` and nonzero weights `p`,
`∑ i, p i • boundaryPenalty p f fSurfL fSurfR u i = (f (u (N - 1)) - fSurfR) - (f (u 0) - fSurfL)`.
-/
theorem sum_weight_smul_boundaryPenalty {N m : ℕ} {p : Fin N → ℝ}
    (hN : 0 < N) (hp : ∀ i, p i ≠ 0) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (fSurfL fSurfR : Fin m → ℝ) (u : Fin N → Fin m → ℝ) :
    ∑ i : Fin N, p i • boundaryPenalty p f fSurfL fSurfR u i =
      (f (u ⟨N - 1, by omega⟩) - fSurfR) - (f (u ⟨0, hN⟩) - fSurfL) := by
  ext c
  have h := sum_weight_mul_dotProduct_boundaryPenalty hN hp f fSurfL fSurfR u
    (fun _ d ↦ if d = c then 1 else 0)
  have hlhs :
      ∑ i : Fin N, p i * ((fun d ↦ if d = c then (1 : ℝ) else 0) ⬝ᵥ
        boundaryPenalty p f fSurfL fSurfR u i) =
        (∑ i : Fin N, p i • boundaryPenalty p f fSurfL fSurfR u i) c := by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [hlhs] at h
  simpa [dotProduct] using h

/-- Algebraic single-element RHS mass identity:
`∑ i, p i • fluxDiffRHS p D f fVol fSurfL fSurfR u i = fSurfL - fSurfR`. -/
theorem sum_weight_smul_fluxDiffRHS {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {fSurfL fSurfR : Fin m → ℝ} {u : Fin N → Fin m → ℝ}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (hcons : IsConsistentFlux Ω f fVol)
    (hsym : IsSymmetricFlux Ω fVol) (hu : ∀ i, u i ∈ Ω) :
    ∑ i : Fin N, p i • fluxDiffRHS p D f fVol fSurfL fSurfR u i = fSurfL - fSurfR := by
  simp_rw [fluxDiffRHS_apply, smul_add, smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [sum_weight_smul_fluxDiffVolume hN hFSBP hcons hsym hu,
    sum_weight_smul_boundaryPenalty (by omega) (fun i ↦ (hFSBP.weight_pos i).ne') f fSurfL fSurfR u]
  abel

/-- Time-derivative chain rule for `discreteMass`: if each nodal state `u · i` has derivative
`u' i` at `t`, then `discreteMass p (u ·)` has derivative `∑ i, p i • u' i` at `t`. -/
theorem hasDerivAt_discreteMass {N m : ℕ} {p : Fin N → ℝ}
    {u : ℝ → Fin N → Fin m → ℝ} {u' : Fin N → Fin m → ℝ} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun τ ↦ u τ i) (u' i) t) :
    HasDerivAt (fun τ ↦ discreteMass p (u τ)) (∑ i : Fin N, p i • u' i) t := by
  rw [hasDerivAt_pi]
  intro c
  have hc : ∀ i : Fin N, HasDerivAt (fun τ ↦ p i * u τ i c) (p i * u' i c) t :=
    fun i ↦ (hasDerivAt_pi.mp (hu i) c).const_mul (p i)
  simpa only [discreteMass_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hc i

/-- Single-element semi-discrete mass conservation: along any solution of the flux-differencing
semi-discretization with a consistent symmetric volume flux on a diagonal-norm FSBP operator,
`d/dt (1ᵀ P u) = fSurfL - fSurfR`. -/
theorem hasDerivAt_discreteMass_fluxDiff {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {fSurfL fSurfR : Fin m → ℝ} {u : ℝ → Fin N → Fin m → ℝ} {t : ℝ}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (hcons : IsConsistentFlux Ω f fVol)
    (hsym : IsSymmetricFlux Ω fVol) (hu : ∀ i, u t i ∈ Ω)
    (hode : ∀ i, HasDerivAt (fun τ ↦ u τ i)
      (fluxDiffRHS p D f fVol fSurfL fSurfR (u t) i) t) :
    HasDerivAt (fun τ ↦ discreteMass p (u τ)) (fSurfL - fSurfR) t := by
  rw [← sum_weight_smul_fluxDiffRHS hN hFSBP hcons hsym hu (fSurfL := fSurfL) (fSurfR := fSurfR)]
  exact hasDerivAt_discreteMass hode

/-- Single-element semi-discrete mass balance with nodal source term `s`:
`d/dt (1ᵀ P u) = (fSurfL - fSurfR) + 1ᵀ P s`. -/
theorem hasDerivAt_discreteMass_fluxDiff_withSource {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {fSurfL fSurfR : Fin m → ℝ} {s : Fin N → Fin m → ℝ}
    {u : ℝ → Fin N → Fin m → ℝ} {t : ℝ}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (hcons : IsConsistentFlux Ω f fVol)
    (hsym : IsSymmetricFlux Ω fVol) (hu : ∀ i, u t i ∈ Ω)
    (hode : ∀ i, HasDerivAt (fun τ ↦ u τ i)
      (fluxDiffRHS p D f fVol fSurfL fSurfR (u t) i + s i) t) :
    HasDerivAt (fun τ ↦ discreteMass p (u τ)) ((fSurfL - fSurfR) + discreteMass p s) t := by
  have hsum :
      ∑ i : Fin N, p i • (fluxDiffRHS p D f fVol fSurfL fSurfR (u t) i + s i) =
        (fSurfL - fSurfR) + discreteMass p s := by
    simp_rw [smul_add, Finset.sum_add_distrib]
    rw [sum_weight_smul_fluxDiffRHS hN hFSBP hcons hsym hu, discreteMass_def]
  rw [← hsum]
  exact hasDerivAt_discreteMass hode

end SingleElementConservation

/-! ### Volume Entropy Identity and Single-Element Semi-Discrete Entropy Conservation -/

section SingleElementEntropy

/-- Volume entropy identity (discrete chain rule): for `2 ≤ N`, a diagonal-norm FSBP operator with
`1 ∈ F`, and an entropy-conservative volume flux `fVol`,
`∑ i, p i * (w (u i) ⬝ᵥ fluxDiffVolume D fVol u i) = F_ent (u (N - 1)) - F_ent (u 0)`. -/
theorem sum_weight_mul_dotProduct_fluxDiffVolume {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F_ent : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} {u : Fin N → Fin m → ℝ}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol) (hu : ∀ i, u i ∈ Ω) :
    ∑ i : Fin N, p i * (w (u i) ⬝ᵥ fluxDiffVolume D fVol u i) =
      F_ent (u ⟨N - 1, by omega⟩) - F_ent (u ⟨0, by omega⟩) := by
  have hQ_double :
      ∑ i : Fin N, p i * (w (u i) ⬝ᵥ fluxDiffVolume D fVol u i) =
        ∑ i : Fin N, ∑ j : Fin N,
          2 * stiffnessMatrix p D i j * (w (u i) ⬝ᵥ fVol (u i) (u j)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fluxDiffVolume_apply, dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, stiffnessMatrix_apply]; ring
  rw [hQ_double]
  have hsplit : ∀ i j : Fin N,
      2 * stiffnessMatrix p D i j * (w (u i) ⬝ᵥ fVol (u i) (u j)) =
        sbpBoundaryOp N i j * (w (u i) ⬝ᵥ fVol (u i) (u j)) +
          stiffnessMatrix p D i j * (w (u i) ⬝ᵥ fVol (u i) (u j)) -
          stiffnessMatrix p D j i * (w (u i) ⬝ᵥ fVol (u i) (u j)) := fun i j ↦ by
    have hij := congr_fun (congr_fun hFSBP.sbp_eq i) j
    simp only [Matrix.add_apply, Matrix.transpose_apply] at hij
    have h2Q : 2 * stiffnessMatrix p D i j =
        sbpBoundaryOp N i j + stiffnessMatrix p D i j - stiffnessMatrix p D j i := by linarith
    rw [h2Q]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hpart1 :
      ∑ i : Fin N, ∑ j : Fin N, sbpBoundaryOp N i j * (w (u i) ⬝ᵥ fVol (u i) (u j)) =
        w (u ⟨N - 1, by omega⟩) ⬝ᵥ f (u ⟨N - 1, by omega⟩) -
          w (u ⟨0, by omega⟩) ⬝ᵥ f (u ⟨0, by omega⟩) := by
    have hdiag : ∀ i : Fin N,
        ∑ j : Fin N, sbpBoundaryOp N i j * (w (u i) ⬝ᵥ fVol (u i) (u j)) =
          sbpBoundaryOp N i i * (w (u i) ⬝ᵥ f (u i)) := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · rw [hEC.isConsistent.apply (hu i)]
      · intro j _ hj; rw [sbpBoundaryOp_apply_of_ne hN hj.symm, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    simp_rw [hdiag]
    exact sum_sbpBoundaryOp_diag_mul hN (fun i ↦ w (u i) ⬝ᵥ f (u i))
  have hpart3 :
      ∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D j i * (w (u i) ⬝ᵥ fVol (u i) (u j)) =
        ∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D i j * (w (u j) ⬝ᵥ fVol (u i) (u j)) := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hEC.isSymmetric.apply (hu j) (hu i)]
  have hpart23 :
      (∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D i j * (w (u i) ⬝ᵥ fVol (u i) (u j))) -
        (∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D j i * (w (u i) ⬝ᵥ fVol (u i) (u j))) =
        -(fluxPotential f F_ent w (u ⟨N - 1, by omega⟩) -
          fluxPotential f F_ent w (u ⟨0, by omega⟩)) := by
    rw [hpart3, ← Finset.sum_sub_distrib]
    have hcomb :
        ∑ i : Fin N, ((∑ j : Fin N, stiffnessMatrix p D i j * (w (u i) ⬝ᵥ fVol (u i) (u j))) -
          (∑ j : Fin N, stiffnessMatrix p D i j * (w (u j) ⬝ᵥ fVol (u i) (u j)))) =
          ∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D i j *
            (fluxPotential f F_ent w (u i) - fluxPotential f F_ent w (u j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_sub, ← sub_dotProduct, hEC.tadmor_eq (hu i) (hu j)]
    rw [hcomb]
    have hpsi_split :
        ∑ i : Fin N, ∑ j : Fin N,
          stiffnessMatrix p D i j *
            (fluxPotential f F_ent w (u i) - fluxPotential f F_ent w (u j)) =
          (∑ i : Fin N, (∑ j : Fin N, stiffnessMatrix p D i j) *
              fluxPotential f F_ent w (u i)) -
            ∑ j : Fin N, (∑ i : Fin N, stiffnessMatrix p D i j) *
              fluxPotential f F_ent w (u j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
    rw [hpsi_split]
    have hfirst_zero :
        ∑ i : Fin N, (∑ j : Fin N, stiffnessMatrix p D i j) *
          fluxPotential f F_ent w (u i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hFSBP.stiffness_row_sum_eq_zero h1 i, zero_mul]
    have hcol : ∀ j : Fin N, ∑ i : Fin N, stiffnessMatrix p D i j = sbpBoundaryOp N j j :=
      fun j ↦ by
        have hsub : ∀ i : Fin N,
            stiffnessMatrix p D i j = sbpBoundaryOp N i j - stiffnessMatrix p D j i := fun i ↦ by
          have hij := congr_fun (congr_fun hFSBP.sbp_eq i) j
          simp only [Matrix.add_apply, Matrix.transpose_apply] at hij
          linarith
        simp_rw [hsub, Finset.sum_sub_distrib, hFSBP.stiffness_row_sum_eq_zero h1 j, sub_zero]
        rw [Finset.sum_eq_single j]
        · intro i _ hij; exact sbpBoundaryOp_apply_of_ne hN hij
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
    rw [hfirst_zero, zero_sub]
    congr 1
    simp_rw [hcol]
    exact sum_sbpBoundaryOp_diag_mul hN (fun j ↦ fluxPotential f F_ent w (u j))
  have hcombine :
      (∑ i : Fin N, ∑ j : Fin N, sbpBoundaryOp N i j * (w (u i) ⬝ᵥ fVol (u i) (u j))) +
          (∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D i j * (w (u i) ⬝ᵥ fVol (u i) (u j))) -
          (∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D j i * (w (u i) ⬝ᵥ fVol (u i) (u j))) =
        (w (u ⟨N - 1, by omega⟩) ⬝ᵥ f (u ⟨N - 1, by omega⟩) -
          fluxPotential f F_ent w (u ⟨N - 1, by omega⟩)) -
        (w (u ⟨0, by omega⟩) ⬝ᵥ f (u ⟨0, by omega⟩) -
          fluxPotential f F_ent w (u ⟨0, by omega⟩)) := by linarith [hpart1, hpart23]
  rw [hcombine, dotProduct_sub_fluxPotential, dotProduct_sub_fluxPotential]

/-- Algebraic single-element RHS entropy identity:
`∑ i, p i * (w (u i) ⬝ᵥ fluxDiffRHS p D f fVol fSurfL fSurfR u i) =
  (ψ(u (N - 1)) - w(u (N - 1)) ⬝ᵥ fSurfR) - (ψ(u 0) - w(u 0) ⬝ᵥ fSurfL)`. -/
theorem sum_weight_mul_dotProduct_fluxDiffRHS {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F_ent : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {fSurfL fSurfR : Fin m → ℝ} {u : Fin N → Fin m → ℝ}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol) (hu : ∀ i, u i ∈ Ω) :
    ∑ i : Fin N, p i * (w (u i) ⬝ᵥ fluxDiffRHS p D f fVol fSurfL fSurfR u i) =
      (fluxPotential f F_ent w (u ⟨N - 1, by omega⟩) - w (u ⟨N - 1, by omega⟩) ⬝ᵥ fSurfR) -
        (fluxPotential f F_ent w (u ⟨0, by omega⟩) - w (u ⟨0, by omega⟩) ⬝ᵥ fSurfL) := by
  have hsplit :
      ∑ i : Fin N, p i * (w (u i) ⬝ᵥ fluxDiffRHS p D f fVol fSurfL fSurfR u i) =
        -(∑ i : Fin N, p i * (w (u i) ⬝ᵥ fluxDiffVolume D fVol u i)) +
          ∑ i : Fin N, p i * (w (u i) ⬝ᵥ boundaryPenalty p f fSurfL fSurfR u i) := by
    simp_rw [fluxDiffRHS_apply, dotProduct_add, dotProduct_neg, mul_add, mul_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hsplit, sum_weight_mul_dotProduct_fluxDiffVolume hN hFSBP h1 hEC hu,
    sum_weight_mul_dotProduct_boundaryPenalty (by omega) (fun i ↦ (hFSBP.weight_pos i).ne')
      f fSurfL fSurfR u (fun i ↦ w (u i))]
  simp only [dotProduct_sub, fluxPotential_apply]
  ring

/-- Time-derivative chain rule for `discreteEntropy`: if each nodal state `u · i` has derivative
`u' i` at `t` and `S` is differentiable at `u t i` with gradient `w (u t i)`, then
`d/dt (1ᵀ P S(u)) = ∑ i, p i * (w (u t i) ⬝ᵥ u' i)`. -/
theorem hasDerivAt_discreteEntropy {N m : ℕ} {p : Fin N → ℝ}
    {S : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {u : ℝ → Fin N → Fin m → ℝ} {u' : Fin N → Fin m → ℝ} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun τ ↦ u τ i) (u' i) t)
    (hS : ∀ i, DifferentiableAt ℝ S (u t i))
    (hw : ∀ i v, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ discreteEntropy p S (u τ))
      (∑ i : Fin N, p i * (w (u t i) ⬝ᵥ u' i)) t := by
  simpa only [discreteEntropy_def] using
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hasDerivAt_comp_of_gradient (hu i) (hS i) (hw i)).const_mul (p i)

/-- Single-element semi-discrete entropy conservation: for `2 ≤ N`, a diagonal-norm FSBP operator
with `1 ∈ F`, and an entropy-conservative volume flux `fVol`,
`d/dt (1ᵀ P S(u)) = (ψ(u (N - 1)) - w(u (N - 1)) ⬝ᵥ fSurfR) - (ψ(u 0) - w(u 0) ⬝ᵥ fSurfL)`. -/
theorem hasDerivAt_discreteEntropy_fluxDiff {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {S F_ent : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {fSurfL fSurfR : Fin m → ℝ} {u : ℝ → Fin N → Fin m → ℝ} {t : ℝ}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol) (hu : ∀ i, u t i ∈ Ω)
    (hode : ∀ i, HasDerivAt (fun τ ↦ u τ i)
      (fluxDiffRHS p D f fVol fSurfL fSurfR (u t) i) t)
    (hS : ∀ i, DifferentiableAt ℝ S (u t i))
    (hw : ∀ i v, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ discreteEntropy p S (u τ))
      ((fluxPotential f F_ent w (u t ⟨N - 1, by omega⟩) - w (u t ⟨N - 1, by omega⟩) ⬝ᵥ fSurfR) -
        (fluxPotential f F_ent w (u t ⟨0, by omega⟩) - w (u t ⟨0, by omega⟩) ⬝ᵥ fSurfL)) t := by
  rw [← sum_weight_mul_dotProduct_fluxDiffRHS hN hFSBP h1 hEC hu
    (fSurfL := fSurfL) (fSurfR := fSurfR)]
  exact hasDerivAt_discreteEntropy hode hS hw

/-- Physical boundary specialization of single-element semi-discrete entropy conservation: when
`fSurfL = f (u t 0)` and `fSurfR = f (u t (N - 1))`, the discrete entropy satisfies
`d/dt (1ᵀ P S(u)) = F_ent (u t 0) - F_ent (u t (N - 1))`. -/
theorem hasDerivAt_discreteEntropy_fluxDiff_physical {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {S F_ent : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u : ℝ → Fin N → Fin m → ℝ} {t : ℝ}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol) (hu : ∀ i, u t i ∈ Ω)
    (hode : ∀ i, HasDerivAt (fun τ ↦ u τ i)
      (fluxDiffRHS p D f fVol (f (u t ⟨0, by omega⟩)) (f (u t ⟨N - 1, by omega⟩)) (u t) i) t)
    (hS : ∀ i, DifferentiableAt ℝ S (u t i))
    (hw : ∀ i v, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ discreteEntropy p S (u τ))
      (F_ent (u t ⟨0, by omega⟩) - F_ent (u t ⟨N - 1, by omega⟩)) t := by
  have h := hasDerivAt_discreteEntropy_fluxDiff hN hFSBP h1 hEC hu hode hS hw
  rw [fluxPotential_sub_dotProduct, fluxPotential_sub_dotProduct] at h
  simpa only [sub_neg_eq_add, neg_add_eq_sub] using h

/-- Single-element semi-discrete entropy balance with nodal source term `s`:
`d/dt (1ᵀ P S(u)) = (ψ(u (N - 1)) - w(u (N - 1)) ⬝ᵥ fSurfR) - (ψ(u 0) - w(u 0) ⬝ᵥ fSurfL) +
  ∑ i, p i * (w (u t i) ⬝ᵥ s i)`. -/
theorem hasDerivAt_discreteEntropy_fluxDiff_withSource {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {S F_ent : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {fSurfL fSurfR : Fin m → ℝ} {s : Fin N → Fin m → ℝ}
    {u : ℝ → Fin N → Fin m → ℝ} {t : ℝ}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol) (hu : ∀ i, u t i ∈ Ω)
    (hode : ∀ i, HasDerivAt (fun τ ↦ u τ i)
      (fluxDiffRHS p D f fVol fSurfL fSurfR (u t) i + s i) t)
    (hS : ∀ i, DifferentiableAt ℝ S (u t i))
    (hw : ∀ i v, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ discreteEntropy p S (u τ))
      ((fluxPotential f F_ent w (u t ⟨N - 1, by omega⟩) - w (u t ⟨N - 1, by omega⟩) ⬝ᵥ fSurfR) -
        (fluxPotential f F_ent w (u t ⟨0, by omega⟩) - w (u t ⟨0, by omega⟩) ⬝ᵥ fSurfL) +
        ∑ i : Fin N, p i * (w (u t i) ⬝ᵥ s i)) t := by
  have hsum :
      ∑ i : Fin N, p i * (w (u t i) ⬝ᵥ (fluxDiffRHS p D f fVol fSurfL fSurfR (u t) i + s i)) =
        (fluxPotential f F_ent w (u t ⟨N - 1, by omega⟩) - w (u t ⟨N - 1, by omega⟩) ⬝ᵥ fSurfR) -
          (fluxPotential f F_ent w (u t ⟨0, by omega⟩) - w (u t ⟨0, by omega⟩) ⬝ᵥ fSurfL) +
          ∑ i : Fin N, p i * (w (u t i) ⬝ᵥ s i) := by
    simp_rw [dotProduct_add, mul_add, Finset.sum_add_distrib]
    rw [sum_weight_mul_dotProduct_fluxDiffRHS hN hFSBP h1 hEC hu]
  rw [← hsum]
  exact hasDerivAt_discreteEntropy hode hS hw

end SingleElementEntropy

/-! ### Multi-Element Coupling, Conservation, and Entropy Stability -/

section MultiElementCoupling

/-- Left surface flux of element `k` in a `K`-element coupled discretization: equals `fBdyL` at
`k = 0`, and `fSurf (rightBoundaryState (u (k - 1))) (leftBoundaryState (u k))` for `k > 0`. -/
def coupledSurfaceFluxLeft {K m : ℕ} {N : Fin K → ℕ}
    (fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (fBdyL : Fin m → ℝ)
    (u : ∀ k : Fin K, Fin (N k) → Fin m → ℝ) (k : Fin K) : Fin m → ℝ :=
  if k.val = 0 then fBdyL
  else fSurf (rightBoundaryState (u ⟨k.val - 1, by omega⟩)) (leftBoundaryState (u k))

theorem coupledSurfaceFluxLeft_def {K m : ℕ} {N : Fin K → ℕ}
    (fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (fBdyL : Fin m → ℝ)
    (u : ∀ k : Fin K, Fin (N k) → Fin m → ℝ) (k : Fin K) :
    coupledSurfaceFluxLeft fSurf fBdyL u k =
      if k.val = 0 then fBdyL
      else fSurf (rightBoundaryState (u ⟨k.val - 1, by omega⟩)) (leftBoundaryState (u k)) := rfl

@[simp, grind =]
theorem coupledSurfaceFluxLeft_zero {K m : ℕ} {N : Fin K → ℕ} (hK : 0 < K)
    (fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (fBdyL : Fin m → ℝ)
    (u : ∀ k : Fin K, Fin (N k) → Fin m → ℝ) :
    coupledSurfaceFluxLeft fSurf fBdyL u ⟨0, hK⟩ = fBdyL := by
  simp [coupledSurfaceFluxLeft]

/-- Right surface flux of element `k` in a `K`-element coupled discretization: equals
`fSurf (rightBoundaryState (u k)) (leftBoundaryState (u (k + 1)))` for `k + 1 < K`, and `fBdyR`
at `k = K - 1`. -/
def coupledSurfaceFluxRight {K m : ℕ} {N : Fin K → ℕ}
    (fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (fBdyR : Fin m → ℝ)
    (u : ∀ k : Fin K, Fin (N k) → Fin m → ℝ) (k : Fin K) : Fin m → ℝ :=
  if hk : k.val + 1 < K then
    fSurf (rightBoundaryState (u k)) (leftBoundaryState (u ⟨k.val + 1, hk⟩))
  else fBdyR

theorem coupledSurfaceFluxRight_def {K m : ℕ} {N : Fin K → ℕ}
    (fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (fBdyR : Fin m → ℝ)
    (u : ∀ k : Fin K, Fin (N k) → Fin m → ℝ) (k : Fin K) :
    coupledSurfaceFluxRight fSurf fBdyR u k =
      if hk : k.val + 1 < K then
        fSurf (rightBoundaryState (u k)) (leftBoundaryState (u ⟨k.val + 1, hk⟩))
      else fBdyR := rfl

@[simp, grind =]
theorem coupledSurfaceFluxRight_last {K m : ℕ} {N : Fin K → ℕ} (hK : 0 < K)
    (fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (fBdyR : Fin m → ℝ)
    (u : ∀ k : Fin K, Fin (N k) → Fin m → ℝ) :
    coupledSurfaceFluxRight fSurf fBdyR u ⟨K - 1, by omega⟩ = fBdyR := by
  have hnot : ¬ (K - 1 + 1 < K) := by omega
  simp [coupledSurfaceFluxRight, hnot]

/-- Across every interior interface `j : Fin (K - 1)`, the right surface flux of element `j` and
the left surface flux of element `j + 1` coincide. -/
theorem coupledSurfaceFluxRight_eq_coupledSurfaceFluxLeft {K m : ℕ} {N : Fin K → ℕ}
    (fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (fBdyL fBdyR : Fin m → ℝ)
    (u : ∀ k : Fin K, Fin (N k) → Fin m → ℝ) (j : Fin (K - 1)) :
    coupledSurfaceFluxRight fSurf fBdyR u ⟨j.val, by omega⟩ =
      coupledSurfaceFluxLeft fSurf fBdyL u ⟨j.val + 1, by omega⟩ := by
  have hlt : j.val + 1 < K := by omega
  have hne : j.val + 1 ≠ 0 := Nat.succ_ne_zero j.val
  simp only [coupledSurfaceFluxRight_def, coupledSurfaceFluxLeft_def, hlt, hne, ↓reduceDIte,
    ↓reduceIte]
  have hsub : (⟨j.val + 1 - 1, by omega⟩ : Fin K) = ⟨j.val, by omega⟩ :=
    Fin.ext (Nat.add_sub_cancel j.val 1)
  rw [hsub]

/-- Explicit value of the interior interface flux at interface `j : Fin (K - 1)` when every element
has positive node count. -/
theorem coupledSurfaceFluxRight_of_lt {K m : ℕ} {N : Fin K → ℕ} (hN : ∀ k, 0 < N k)
    (fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (fBdyR : Fin m → ℝ)
    (u : ∀ k : Fin K, Fin (N k) → Fin m → ℝ) (j : Fin (K - 1)) :
    coupledSurfaceFluxRight fSurf fBdyR u ⟨j.val, by omega⟩ =
      fSurf (u ⟨j.val, by omega⟩ ⟨N ⟨j.val, by omega⟩ - 1, by
          have := hN ⟨j.val, by omega⟩; omega⟩)
        (u ⟨j.val + 1, by omega⟩ ⟨0, hN ⟨j.val + 1, by omega⟩⟩) := by
  have hlt : j.val + 1 < K := by omega
  simp only [coupledSurfaceFluxRight_def, hlt, ↓reduceDIte,
    rightBoundaryState_of_pos (hN ⟨j.val, by omega⟩),
    leftBoundaryState_of_pos (hN ⟨j.val + 1, by omega⟩)]

/-- Right-hand side of the coupled multi-element flux-differencing semi-discretization on element
`k` and node `i`. -/
noncomputable def coupledFluxDiffRHS {K m : ℕ} {N : Fin K → ℕ}
    (p : ∀ k : Fin K, Fin (N k) → ℝ) (D : ∀ k : Fin K, Matrix (Fin (N k)) (Fin (N k)) ℝ)
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (fVol fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (fBdyL fBdyR : Fin m → ℝ) (u : ∀ k : Fin K, Fin (N k) → Fin m → ℝ)
    (k : Fin K) (i : Fin (N k)) : Fin m → ℝ :=
  fluxDiffRHS (p k) (D k) f fVol (coupledSurfaceFluxLeft fSurf fBdyL u k)
    (coupledSurfaceFluxRight fSurf fBdyR u k) (u k) i

theorem coupledFluxDiffRHS_def {K m : ℕ} {N : Fin K → ℕ}
    (p : ∀ k : Fin K, Fin (N k) → ℝ) (D : ∀ k : Fin K, Matrix (Fin (N k)) (Fin (N k)) ℝ)
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (fVol fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (fBdyL fBdyR : Fin m → ℝ) (u : ∀ k : Fin K, Fin (N k) → Fin m → ℝ)
    (k : Fin K) (i : Fin (N k)) :
    coupledFluxDiffRHS p D f fVol fSurf fBdyL fBdyR u k i =
      fluxDiffRHS (p k) (D k) f fVol (coupledSurfaceFluxLeft fSurf fBdyL u k)
        (coupledSurfaceFluxRight fSurf fBdyR u k) (u k) i := rfl

@[simp, grind =]
theorem coupledFluxDiffRHS_apply {K m : ℕ} {N : Fin K → ℕ}
    (p : ∀ k : Fin K, Fin (N k) → ℝ) (D : ∀ k : Fin K, Matrix (Fin (N k)) (Fin (N k)) ℝ)
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (fVol fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (fBdyL fBdyR : Fin m → ℝ) (u : ∀ k : Fin K, Fin (N k) → Fin m → ℝ)
    (k : Fin K) (i : Fin (N k)) :
    coupledFluxDiffRHS p D f fVol fSurf fBdyL fBdyR u k i =
      fluxDiffRHS (p k) (D k) f fVol (coupledSurfaceFluxLeft fSurf fBdyL u k)
        (coupledSurfaceFluxRight fSurf fBdyR u k) (u k) i := rfl

/-- Total discrete mass `∑ k, discreteMass (p k) (u k)` summed over all `K` elements. -/
def totalDiscreteMass {K m : ℕ} {N : Fin K → ℕ} (p : ∀ k : Fin K, Fin (N k) → ℝ)
    (u : ∀ k : Fin K, Fin (N k) → Fin m → ℝ) : Fin m → ℝ :=
  ∑ k : Fin K, discreteMass (p k) (u k)

theorem totalDiscreteMass_def {K m : ℕ} {N : Fin K → ℕ} (p : ∀ k : Fin K, Fin (N k) → ℝ)
    (u : ∀ k : Fin K, Fin (N k) → Fin m → ℝ) :
    totalDiscreteMass p u = ∑ k : Fin K, discreteMass (p k) (u k) := rfl

/-- Total discrete entropy `∑ k, discreteEntropy (p k) S (u k)` summed over all `K` elements. -/
def totalDiscreteEntropy {K m : ℕ} {N : Fin K → ℕ} (p : ∀ k : Fin K, Fin (N k) → ℝ)
    (S : (Fin m → ℝ) → ℝ) (u : ∀ k : Fin K, Fin (N k) → Fin m → ℝ) : ℝ :=
  ∑ k : Fin K, discreteEntropy (p k) S (u k)

theorem totalDiscreteEntropy_def {K m : ℕ} {N : Fin K → ℕ} (p : ∀ k : Fin K, Fin (N k) → ℝ)
    (S : (Fin m → ℝ) → ℝ) (u : ∀ k : Fin K, Fin (N k) → Fin m → ℝ) :
    totalDiscreteEntropy p S u = ∑ k : Fin K, discreteEntropy (p k) S (u k) := rfl

/-- Multi-element discrete mass conservation: all interior interface fluxes cancel pairwise,
so the total discrete mass evolves solely through the external physical boundary fluxes
`fBdyL - fBdyR`. -/
theorem hasDerivAt_totalDiscreteMass_coupled {K m : ℕ} {N : Fin K → ℕ}
    {F_sp : Fin K → Submodule ℝ (ℝ → ℝ)} {x p : ∀ k : Fin K, Fin (N k) → ℝ}
    {D : ∀ k : Fin K, Matrix (Fin (N k)) (Fin (N k)) ℝ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {fVol fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {fBdyL fBdyR : Fin m → ℝ} {u : ℝ → ∀ k : Fin K, Fin (N k) → Fin m → ℝ} {t : ℝ}
    (hK : 0 < K) (hN : ∀ k, 2 ≤ N k)
    (hFSBP : ∀ k, IsFSBPOperator (F_sp k) (x k) (p k) (D k))
    (hcons : IsConsistentFlux Ω f fVol) (hsym : IsSymmetricFlux Ω fVol)
    (hu : ∀ k i, u t k i ∈ Ω)
    (hode : ∀ k i, HasDerivAt (fun τ ↦ u τ k i)
      (coupledFluxDiffRHS p D f fVol fSurf fBdyL fBdyR (u t) k i) t) :
    HasDerivAt (fun τ ↦ totalDiscreteMass p (u τ)) (fBdyL - fBdyR) t := by
  have helem : ∀ k : Fin K,
      HasDerivAt (fun τ ↦ discreteMass (p k) (u τ k))
        (coupledSurfaceFluxLeft fSurf fBdyL (u t) k -
          coupledSurfaceFluxRight fSurf fBdyR (u t) k) t :=
    fun k ↦ hasDerivAt_discreteMass_fluxDiff (hN k) (hFSBP k) hcons hsym (hu k) (fun i ↦ hode k i)
  have htot :
      HasDerivAt (fun τ ↦ totalDiscreteMass p (u τ))
        (∑ k : Fin K,
          (coupledSurfaceFluxLeft fSurf fBdyL (u t) k -
            coupledSurfaceFluxRight fSurf fBdyR (u t) k)) t := by
    rw [hasDerivAt_pi]
    intro c
    simpa only [totalDiscreteMass_def, Finset.sum_apply] using
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hasDerivAt_pi.mp (helem k) c
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n + 1 := ⟨K - 1, by omega⟩
  have htele :
      ∑ k : Fin (n + 1),
          (coupledSurfaceFluxLeft fSurf fBdyL (u t) k -
            coupledSurfaceFluxRight fSurf fBdyR (u t) k) = fBdyL - fBdyR := by
    rw [sum_coupled_sub_eq_endpoints (coupledSurfaceFluxLeft fSurf fBdyL (u t))
      (coupledSurfaceFluxRight fSurf fBdyR (u t))
      (fun j ↦ coupledSurfaceFluxRight_eq_coupledSurfaceFluxLeft fSurf fBdyL fBdyR (u t) j),
      coupledSurfaceFluxLeft_zero hK,
      show (⟨n, by omega⟩ : Fin (n + 1)) = ⟨n + 1 - 1, by omega⟩ from rfl,
      coupledSurfaceFluxRight_last hK]
  rwa [htele] at htot

section CoupledEntropy

variable {K m : ℕ} {N : Fin K → ℕ} {F_sp : Fin K → Submodule ℝ (ℝ → ℝ)}
  {x p : ∀ k : Fin K, Fin (N k) → ℝ} {D : ∀ k : Fin K, Matrix (Fin (N k)) (Fin (N k)) ℝ}
  {Ω : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin m → ℝ)} {S F_ent : (Fin m → ℝ) → ℝ}
  {w : (Fin m → ℝ) → (Fin m → ℝ)} {fVol fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
  {fBdyL fBdyR : Fin m → ℝ} {u : ℝ → ∀ k : Fin K, Fin (N k) → Fin m → ℝ} {t : ℝ}

/-- General multi-element semi-discrete entropy balance: the time derivative of total discrete
entropy equals the physical boundary flux-potential difference plus the sum of
`interfaceEntropyProd` over all `K - 1` interior element interfaces. -/
theorem hasDerivAt_totalDiscreteEntropy_coupled (hK : 0 < K) (hN : ∀ k, 2 ≤ N k)
    (hFSBP : ∀ k, IsFSBPOperator (F_sp k) (x k) (p k) (D k))
    (h1 : ∀ k, (fun _ : ℝ ↦ (1 : ℝ)) ∈ F_sp k)
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol) (hu : ∀ k i, u t k i ∈ Ω)
    (hode : ∀ k i, HasDerivAt (fun τ ↦ u τ k i)
      (coupledFluxDiffRHS p D f fVol fSurf fBdyL fBdyR (u t) k i) t)
    (hS : ∀ k i, DifferentiableAt ℝ S (u t k i))
    (hw : ∀ k i v, fderiv ℝ S (u t k i) v = w (u t k i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ totalDiscreteEntropy p S (u τ))
      ((fluxPotential f F_ent w (rightBoundaryState (u t ⟨K - 1, by omega⟩)) -
        w (rightBoundaryState (u t ⟨K - 1, by omega⟩)) ⬝ᵥ fBdyR) -
       (fluxPotential f F_ent w (leftBoundaryState (u t ⟨0, hK⟩)) -
        w (leftBoundaryState (u t ⟨0, hK⟩)) ⬝ᵥ fBdyL) +
       ∑ j : Fin (K - 1), interfaceEntropyProd f F_ent w fSurf
         (rightBoundaryState (u t ⟨j.val, by omega⟩))
         (leftBoundaryState (u t ⟨j.val + 1, by omega⟩))) t := by
  have hNpos : ∀ k, 0 < N k := fun k ↦ by have := hN k; omega
  let a : Fin K → ℝ := fun k ↦
    fluxPotential f F_ent w (leftBoundaryState (u t k)) -
      w (leftBoundaryState (u t k)) ⬝ᵥ coupledSurfaceFluxLeft fSurf fBdyL (u t) k
  let b : Fin K → ℝ := fun k ↦
    fluxPotential f F_ent w (rightBoundaryState (u t k)) -
      w (rightBoundaryState (u t k)) ⬝ᵥ coupledSurfaceFluxRight fSurf fBdyR (u t) k
  have helem : ∀ k : Fin K, HasDerivAt (fun τ ↦ discreteEntropy (p k) S (u τ k)) (b k - a k) t :=
    fun k ↦ by
      simpa only [a, b, leftBoundaryState_of_pos (hNpos k),
        rightBoundaryState_of_pos (hNpos k)] using
        hasDerivAt_discreteEntropy_fluxDiff (hN k) (hFSBP k) (h1 k) hEC (hu k)
          (fun i ↦ hode k i) (hS k) (hw k)
  have htot :
      HasDerivAt (fun τ ↦ totalDiscreteEntropy p S (u τ)) (∑ k : Fin K, (b k - a k)) t := by
    simpa only [totalDiscreteEntropy_def] using
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ helem k
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n + 1 := ⟨K - 1, by omega⟩
  have hsum :
      ∑ k : Fin (n + 1), (b k - a k) =
        (fluxPotential f F_ent w (rightBoundaryState (u t ⟨n + 1 - 1, by omega⟩)) -
          w (rightBoundaryState (u t ⟨n + 1 - 1, by omega⟩)) ⬝ᵥ fBdyR) -
         (fluxPotential f F_ent w (leftBoundaryState (u t ⟨0, hK⟩)) -
          w (leftBoundaryState (u t ⟨0, hK⟩)) ⬝ᵥ fBdyL) +
         ∑ j : Fin (n + 1 - 1), interfaceEntropyProd f F_ent w fSurf
           (rightBoundaryState (u t ⟨j.val, by omega⟩))
           (leftBoundaryState (u t ⟨j.val + 1, by omega⟩)) := by
    rw [sum_coupled_interface_split a b]
    have ha0 : a ⟨0, by omega⟩ =
        fluxPotential f F_ent w (leftBoundaryState (u t ⟨0, hK⟩)) -
          w (leftBoundaryState (u t ⟨0, hK⟩)) ⬝ᵥ fBdyL := by
      simp only [a, coupledSurfaceFluxLeft_zero hK]
    have hbn : b ⟨n, by omega⟩ =
        fluxPotential f F_ent w (rightBoundaryState (u t ⟨n + 1 - 1, by omega⟩)) -
          w (rightBoundaryState (u t ⟨n + 1 - 1, by omega⟩)) ⬝ᵥ fBdyR := by
      have hidx : (⟨n, by omega⟩ : Fin (n + 1)) = ⟨n + 1 - 1, by omega⟩ := rfl
      simp only [b, hidx, coupledSurfaceFluxRight_last hK]
    rw [ha0, hbn]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_eq := coupledSurfaceFluxRight_eq_coupledSurfaceFluxLeft fSurf fBdyL fBdyR (u t) j
    have hj_val :
        coupledSurfaceFluxRight fSurf fBdyR (u t) ⟨j.val, by omega⟩ =
          fSurf (rightBoundaryState (u t ⟨j.val, by omega⟩))
            (leftBoundaryState (u t ⟨j.val + 1, by omega⟩)) := by
      rw [coupledSurfaceFluxRight_of_lt hNpos, rightBoundaryState_of_pos (hNpos _),
        leftBoundaryState_of_pos (hNpos _)]
    simp only [a, b, ← hj_eq, hj_val, interfaceEntropyProd_apply]
  rwa [hsum] at htot

/-- Multi-element entropy conservation (part (i) of coupled entropy theorem): if `fSurf` is
entropy-conservative, every interior interface has zero entropy production and total discrete
entropy changes solely through the physical boundaries. -/
theorem hasDerivAt_totalDiscreteEntropy_coupled_ec (hK : 0 < K) (hN : ∀ k, 2 ≤ N k)
    (hFSBP : ∀ k, IsFSBPOperator (F_sp k) (x k) (p k) (D k))
    (h1 : ∀ k, (fun _ : ℝ ↦ (1 : ℝ)) ∈ F_sp k)
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol)
    (hSurfEC : IsEntropyConservativeFlux Ω f F_ent w fSurf) (hu : ∀ k i, u t k i ∈ Ω)
    (hode : ∀ k i, HasDerivAt (fun τ ↦ u τ k i)
      (coupledFluxDiffRHS p D f fVol fSurf fBdyL fBdyR (u t) k i) t)
    (hS : ∀ k i, DifferentiableAt ℝ S (u t k i))
    (hw : ∀ k i v, fderiv ℝ S (u t k i) v = w (u t k i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ totalDiscreteEntropy p S (u τ))
      ((fluxPotential f F_ent w (rightBoundaryState (u t ⟨K - 1, by omega⟩)) -
        w (rightBoundaryState (u t ⟨K - 1, by omega⟩)) ⬝ᵥ fBdyR) -
       (fluxPotential f F_ent w (leftBoundaryState (u t ⟨0, hK⟩)) -
        w (leftBoundaryState (u t ⟨0, hK⟩)) ⬝ᵥ fBdyL)) t := by
  have h := hasDerivAt_totalDiscreteEntropy_coupled hK hN hFSBP h1 hEC hu hode hS hw
  have hzero :
      ∑ j : Fin (K - 1), interfaceEntropyProd f F_ent w fSurf
        (rightBoundaryState (u t ⟨j.val, by omega⟩))
        (leftBoundaryState (u t ⟨j.val + 1, by omega⟩)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦
      interfaceEntropyProd_eq_zero_of_isEntropyConservative hSurfEC
        (by
          rw [rightBoundaryState_of_pos (by have := hN ⟨j.val, by omega⟩; omega)]
          exact hu _ _)
        (by
          rw [leftBoundaryState_of_pos (by have := hN ⟨j.val + 1, by omega⟩; omega)]
          exact hu _ _)
  rwa [hzero, add_zero] at h

/-- Multi-element entropy stability (part (ii) of coupled entropy theorem, general ES flux): if
`fSurf` is entropy-stable on `Ω`, the time derivative of total discrete entropy is bounded above by
the physical boundary contribution. -/
theorem deriv_totalDiscreteEntropy_coupled_es_le (hK : 0 < K) (hN : ∀ k, 2 ≤ N k)
    (hFSBP : ∀ k, IsFSBPOperator (F_sp k) (x k) (p k) (D k))
    (h1 : ∀ k, (fun _ : ℝ ↦ (1 : ℝ)) ∈ F_sp k)
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol)
    (hSurfES : IsEntropyStableFlux Ω f F_ent w fSurf) (hu : ∀ k i, u t k i ∈ Ω)
    (hode : ∀ k i, HasDerivAt (fun τ ↦ u τ k i)
      (coupledFluxDiffRHS p D f fVol fSurf fBdyL fBdyR (u t) k i) t)
    (hS : ∀ k i, DifferentiableAt ℝ S (u t k i))
    (hw : ∀ k i v, fderiv ℝ S (u t k i) v = w (u t k i) ⬝ᵥ v) :
    deriv (fun τ ↦ totalDiscreteEntropy p S (u τ)) t ≤
      (fluxPotential f F_ent w (rightBoundaryState (u t ⟨K - 1, by omega⟩)) -
        w (rightBoundaryState (u t ⟨K - 1, by omega⟩)) ⬝ᵥ fBdyR) -
       (fluxPotential f F_ent w (leftBoundaryState (u t ⟨0, hK⟩)) -
        w (leftBoundaryState (u t ⟨0, hK⟩)) ⬝ᵥ fBdyL) := by
  rw [(hasDerivAt_totalDiscreteEntropy_coupled hK hN hFSBP h1 hEC hu hode hS hw).deriv]
  have hnonpos :
      ∑ j : Fin (K - 1), interfaceEntropyProd f F_ent w fSurf
        (rightBoundaryState (u t ⟨j.val, by omega⟩))
        (leftBoundaryState (u t ⟨j.val + 1, by omega⟩)) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦
      interfaceEntropyProd_nonpos_of_isEntropyStable hSurfES
        (by
          rw [rightBoundaryState_of_pos (by have := hN ⟨j.val, by omega⟩; omega)]
          exact hu _ _)
        (by
          rw [leftBoundaryState_of_pos (by have := hN ⟨j.val + 1, by omega⟩; omega)]
          exact hu _ _)
  linarith

/-- Exact multi-element entropy dissipation identity for a matrix-dissipation surface flux
`entropyStableFlux w fSurfEC Λ`: each interior interface contributes
`-(2⁻¹ * ((w⁺ - w⁻) ⬝ᵥ (Λ(u⁻, u⁺) *ᵥ (w⁺ - w⁻))))`. -/
theorem hasDerivAt_totalDiscreteEntropy_coupled_matrixDiss
    {fSurfEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {Λ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hK : 0 < K) (hN : ∀ k, 2 ≤ N k)
    (hFSBP : ∀ k, IsFSBPOperator (F_sp k) (x k) (p k) (D k))
    (h1 : ∀ k, (fun _ : ℝ ↦ (1 : ℝ)) ∈ F_sp k)
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol)
    (hSurfEC : IsEntropyConservativeFlux Ω f F_ent w fSurfEC) (hu : ∀ k i, u t k i ∈ Ω)
    (hode : ∀ k i, HasDerivAt (fun τ ↦ u τ k i)
      (coupledFluxDiffRHS p D f fVol (entropyStableFlux w fSurfEC Λ) fBdyL fBdyR (u t) k i) t)
    (hS : ∀ k i, DifferentiableAt ℝ S (u t k i))
    (hw : ∀ k i v, fderiv ℝ S (u t k i) v = w (u t k i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ totalDiscreteEntropy p S (u τ))
      ((fluxPotential f F_ent w (rightBoundaryState (u t ⟨K - 1, by omega⟩)) -
        w (rightBoundaryState (u t ⟨K - 1, by omega⟩)) ⬝ᵥ fBdyR) -
       (fluxPotential f F_ent w (leftBoundaryState (u t ⟨0, hK⟩)) -
        w (leftBoundaryState (u t ⟨0, hK⟩)) ⬝ᵥ fBdyL) +
       ∑ j : Fin (K - 1),
         -((2⁻¹ : ℝ) *
           ((w (leftBoundaryState (u t ⟨j.val + 1, by omega⟩)) -
             w (rightBoundaryState (u t ⟨j.val, by omega⟩))) ⬝ᵥ
            (Λ (rightBoundaryState (u t ⟨j.val, by omega⟩))
               (leftBoundaryState (u t ⟨j.val + 1, by omega⟩)) *ᵥ
             (w (leftBoundaryState (u t ⟨j.val + 1, by omega⟩)) -
              w (rightBoundaryState (u t ⟨j.val, by omega⟩))))))) t := by
  have h := hasDerivAt_totalDiscreteEntropy_coupled hK hN hFSBP h1 hEC hu hode hS hw
  have hterm :
      ∑ j : Fin (K - 1), interfaceEntropyProd f F_ent w (entropyStableFlux w fSurfEC Λ)
        (rightBoundaryState (u t ⟨j.val, by omega⟩))
        (leftBoundaryState (u t ⟨j.val + 1, by omega⟩)) =
      ∑ j : Fin (K - 1),
        -((2⁻¹ : ℝ) *
          ((w (leftBoundaryState (u t ⟨j.val + 1, by omega⟩)) -
            w (rightBoundaryState (u t ⟨j.val, by omega⟩))) ⬝ᵥ
           (Λ (rightBoundaryState (u t ⟨j.val, by omega⟩))
              (leftBoundaryState (u t ⟨j.val + 1, by omega⟩)) *ᵥ
            (w (leftBoundaryState (u t ⟨j.val + 1, by omega⟩)) -
             w (rightBoundaryState (u t ⟨j.val, by omega⟩)))))) :=
    Finset.sum_congr rfl fun j _ ↦
      interfaceEntropyProd_entropyStableFlux_eq Λ hSurfEC
        (by
          rw [rightBoundaryState_of_pos (by have := hN ⟨j.val, by omega⟩; omega)]
          exact hu _ _)
        (by
          rw [leftBoundaryState_of_pos (by have := hN ⟨j.val + 1, by omega⟩; omega)]
          exact hu _ _)
  rwa [hterm] at h

/-- Multi-element entropy stability for `entropyStableFlux w fSurfEC Λ` with positive semidefinite
dissipation matrix `Λ` on `Ω`. -/
theorem deriv_totalDiscreteEntropy_coupled_matrixDiss_le
    {fSurfEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {Λ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hK : 0 < K) (hN : ∀ k, 2 ≤ N k)
    (hFSBP : ∀ k, IsFSBPOperator (F_sp k) (x k) (p k) (D k))
    (h1 : ∀ k, (fun _ : ℝ ↦ (1 : ℝ)) ∈ F_sp k)
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol)
    (hSurfEC : IsEntropyConservativeFlux Ω f F_ent w fSurfEC)
    (hΛ : ∀ uL ∈ Ω, ∀ uR ∈ Ω, (Λ uL uR).PosSemidef) (hu : ∀ k i, u t k i ∈ Ω)
    (hode : ∀ k i, HasDerivAt (fun τ ↦ u τ k i)
      (coupledFluxDiffRHS p D f fVol (entropyStableFlux w fSurfEC Λ) fBdyL fBdyR (u t) k i) t)
    (hS : ∀ k i, DifferentiableAt ℝ S (u t k i))
    (hw : ∀ k i v, fderiv ℝ S (u t k i) v = w (u t k i) ⬝ᵥ v) :
    deriv (fun τ ↦ totalDiscreteEntropy p S (u τ)) t ≤
      (fluxPotential f F_ent w (rightBoundaryState (u t ⟨K - 1, by omega⟩)) -
        w (rightBoundaryState (u t ⟨K - 1, by omega⟩)) ⬝ᵥ fBdyR) -
       (fluxPotential f F_ent w (leftBoundaryState (u t ⟨0, hK⟩)) -
        w (leftBoundaryState (u t ⟨0, hK⟩)) ⬝ᵥ fBdyL) :=
  deriv_totalDiscreteEntropy_coupled_es_le hK hN hFSBP h1 hEC
    (isEntropyStableFlux_entropyStableFlux hSurfEC hΛ) hu hode hS hw

/-! ### Periodic Boundary Corollaries -/

/-- Periodic boundary mass conservation: when `fBdyL = fBdyR`, total discrete mass has zero time
derivative. -/
theorem hasDerivAt_totalDiscreteMass_coupled_periodic {fBdy : Fin m → ℝ}
    (hK : 0 < K) (hN : ∀ k, 2 ≤ N k)
    (hFSBP : ∀ k, IsFSBPOperator (F_sp k) (x k) (p k) (D k))
    (hcons : IsConsistentFlux Ω f fVol) (hsym : IsSymmetricFlux Ω fVol)
    (hu : ∀ k i, u t k i ∈ Ω)
    (hode : ∀ k i, HasDerivAt (fun τ ↦ u τ k i)
      (coupledFluxDiffRHS p D f fVol fSurf fBdy fBdy (u t) k i) t) :
    HasDerivAt (fun τ ↦ totalDiscreteMass p (u τ)) 0 t := by
  simpa only [sub_self] using
    hasDerivAt_totalDiscreteMass_coupled hK hN hFSBP hcons hsym hu hode

/-- Periodic boundary entropy conservation (matching boundary states): when `fBdyL = fBdyR`,
outer boundary states coincide, and `fSurf` is entropy-conservative, total discrete entropy has
zero time derivative. -/
theorem hasDerivAt_totalDiscreteEntropy_coupled_ec_periodic {fBdy : Fin m → ℝ}
    (hK : 0 < K) (hN : ∀ k, 2 ≤ N k)
    (hFSBP : ∀ k, IsFSBPOperator (F_sp k) (x k) (p k) (D k))
    (h1 : ∀ k, (fun _ : ℝ ↦ (1 : ℝ)) ∈ F_sp k)
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol)
    (hSurfEC : IsEntropyConservativeFlux Ω f F_ent w fSurf)
    (hper : leftBoundaryState (u t ⟨0, hK⟩) = rightBoundaryState (u t ⟨K - 1, by omega⟩))
    (hu : ∀ k i, u t k i ∈ Ω)
    (hode : ∀ k i, HasDerivAt (fun τ ↦ u τ k i)
      (coupledFluxDiffRHS p D f fVol fSurf fBdy fBdy (u t) k i) t)
    (hS : ∀ k i, DifferentiableAt ℝ S (u t k i))
    (hw : ∀ k i v, fderiv ℝ S (u t k i) v = w (u t k i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ totalDiscreteEntropy p S (u τ)) 0 t := by
  have h := hasDerivAt_totalDiscreteEntropy_coupled_ec hK hN hFSBP h1 hEC hSurfEC hu hode hS hw
  simpa only [hper, sub_self] using h

/-- Periodic boundary entropy stability (matching boundary states): when `fBdyL = fBdyR`, outer
boundary states coincide, and `fSurf` is entropy-stable, total discrete entropy is non-increasing
(`deriv ≤ 0`). -/
theorem deriv_totalDiscreteEntropy_coupled_es_periodic_nonpos {fBdy : Fin m → ℝ}
    (hK : 0 < K) (hN : ∀ k, 2 ≤ N k)
    (hFSBP : ∀ k, IsFSBPOperator (F_sp k) (x k) (p k) (D k))
    (h1 : ∀ k, (fun _ : ℝ ↦ (1 : ℝ)) ∈ F_sp k)
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol)
    (hSurfES : IsEntropyStableFlux Ω f F_ent w fSurf)
    (hper : leftBoundaryState (u t ⟨0, hK⟩) = rightBoundaryState (u t ⟨K - 1, by omega⟩))
    (hu : ∀ k i, u t k i ∈ Ω)
    (hode : ∀ k i, HasDerivAt (fun τ ↦ u τ k i)
      (coupledFluxDiffRHS p D f fVol fSurf fBdy fBdy (u t) k i) t)
    (hS : ∀ k i, DifferentiableAt ℝ S (u t k i))
    (hw : ∀ k i v, fderiv ℝ S (u t k i) v = w (u t k i) ⬝ᵥ v) :
    deriv (fun τ ↦ totalDiscreteEntropy p S (u τ)) t ≤ 0 := by
  have h := deriv_totalDiscreteEntropy_coupled_es_le hK hN hFSBP h1 hEC hSurfES hu hode hS hw
  simpa only [hper, sub_self] using h

/-- Weak periodic-interface entropy conservation: when the outer boundary is coupled weakly via
the shared entropy-conservative surface flux `fSurf uR uL` (even with discontinuous boundary
traces `uL ≠ uR`), total discrete entropy has zero time derivative. -/
theorem hasDerivAt_totalDiscreteEntropy_coupled_ec_wrapPeriodic
    (hK : 0 < K) (hN : ∀ k, 2 ≤ N k)
    (hFSBP : ∀ k, IsFSBPOperator (F_sp k) (x k) (p k) (D k))
    (h1 : ∀ k, (fun _ : ℝ ↦ (1 : ℝ)) ∈ F_sp k)
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol)
    (hSurfEC : IsEntropyConservativeFlux Ω f F_ent w fSurf) (hu : ∀ k i, u t k i ∈ Ω)
    (hode : ∀ k i, HasDerivAt (fun τ ↦ u τ k i)
      (coupledFluxDiffRHS p D f fVol fSurf
        (fSurf (rightBoundaryState (u t ⟨K - 1, by omega⟩)) (leftBoundaryState (u t ⟨0, hK⟩)))
        (fSurf (rightBoundaryState (u t ⟨K - 1, by omega⟩)) (leftBoundaryState (u t ⟨0, hK⟩)))
        (u t) k i) t)
    (hS : ∀ k i, DifferentiableAt ℝ S (u t k i))
    (hw : ∀ k i v, fderiv ℝ S (u t k i) v = w (u t k i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ totalDiscreteEntropy p S (u τ)) 0 t := by
  have h := hasDerivAt_totalDiscreteEntropy_coupled_ec hK hN hFSBP h1 hEC hSurfEC hu hode hS hw
  have hL : rightBoundaryState (u t ⟨K - 1, by omega⟩) ∈ Ω := by
    rw [rightBoundaryState_of_pos (by have := hN ⟨K - 1, by omega⟩; omega)]; exact hu _ _
  have hR : leftBoundaryState (u t ⟨0, hK⟩) ∈ Ω := by
    rw [leftBoundaryState_of_pos (by have := hN ⟨0, hK⟩; omega)]; exact hu _ _
  have hwrap := interfaceEntropyProd_eq_zero_of_isEntropyConservative hSurfEC hL hR
  rw [interfaceEntropyProd_apply] at hwrap
  rwa [hwrap] at h

/-- Weak periodic-interface entropy stability: when the outer boundary is coupled weakly via the
shared entropy-stable surface flux `fSurf uR uL` (even with discontinuous boundary traces
`uL ≠ uR`), total discrete entropy is non-increasing (`deriv ≤ 0`). -/
theorem deriv_totalDiscreteEntropy_coupled_es_wrapPeriodic_nonpos
    (hK : 0 < K) (hN : ∀ k, 2 ≤ N k)
    (hFSBP : ∀ k, IsFSBPOperator (F_sp k) (x k) (p k) (D k))
    (h1 : ∀ k, (fun _ : ℝ ↦ (1 : ℝ)) ∈ F_sp k)
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol)
    (hSurfES : IsEntropyStableFlux Ω f F_ent w fSurf) (hu : ∀ k i, u t k i ∈ Ω)
    (hode : ∀ k i, HasDerivAt (fun τ ↦ u τ k i)
      (coupledFluxDiffRHS p D f fVol fSurf
        (fSurf (rightBoundaryState (u t ⟨K - 1, by omega⟩)) (leftBoundaryState (u t ⟨0, hK⟩)))
        (fSurf (rightBoundaryState (u t ⟨K - 1, by omega⟩)) (leftBoundaryState (u t ⟨0, hK⟩)))
        (u t) k i) t)
    (hS : ∀ k i, DifferentiableAt ℝ S (u t k i))
    (hw : ∀ k i v, fderiv ℝ S (u t k i) v = w (u t k i) ⬝ᵥ v) :
    deriv (fun τ ↦ totalDiscreteEntropy p S (u τ)) t ≤ 0 := by
  have h := deriv_totalDiscreteEntropy_coupled_es_le hK hN hFSBP h1 hEC hSurfES hu hode hS hw
  have hL : rightBoundaryState (u t ⟨K - 1, by omega⟩) ∈ Ω := by
    rw [rightBoundaryState_of_pos (by have := hN ⟨K - 1, by omega⟩; omega)]; exact hu _ _
  have hR : leftBoundaryState (u t ⟨0, hK⟩) ∈ Ω := by
    rw [leftBoundaryState_of_pos (by have := hN ⟨0, hK⟩; omega)]; exact hu _ _
  have hwrap := interfaceEntropyProd_nonpos_of_isEntropyStable hSurfES hL hR
  rw [interfaceEntropyProd_apply] at hwrap
  exact h.trans hwrap

end CoupledEntropy

end MultiElementCoupling

end NumericalAnalysis.SummationByParts
