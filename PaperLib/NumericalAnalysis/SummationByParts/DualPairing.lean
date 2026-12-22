module

public import PaperLib.NumericalAnalysis.SummationByParts.Operator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Dual-Pairing Summation-by-Parts Operators

Reusable dual-pairing summation-by-parts (DP-SBP) operator theory on canonical Mathlib carriers
(`Matrix (Fin N) (Fin N) ℝ` and `Matrix ι ι ℝ`), proved under standard Lean axioms:

1. **Dual-pairing SBP operators on an interval** (
  ):
   symmetric average `dpAverage`, upwind dissipation `dpDissipation`, shifted stiffness
   `shiftedStiffness`, interval DP-SBP predicate `IsDPSBPOperator`, discrete integration by parts
   and its converse endpoint characterization `sbp_eq_iff_discrete_ibp_endpoints`, shifted
   stiffness skew-pairing, symmetry and negative semidefiniteness of the dissipation stiffness
   matrix, and equivalence with traditional FSBP operators (`IsFSBPOperator.isDPSBPOperator`,
   `IsDPSBPOperator.isFSBPOperator_dpAverage`).
2. **General periodic DP-SBP operators** (
 ):
   general weighted inner product `genWeightedInner` and squared norm `genWeightedNormSq`,
   periodic DP-SBP predicate `IsPeriodicDPSBPOperator`, boundary-free discrete integration by
   parts, skew-symmetry of the averaged operator, symmetry and non-positivity of dissipation, and
   diagonal-multiplier skew cancellation `IsPeriodicDPSBPOperator.weighted_skew_mul_diag`.
3. **Non-vacuity and sharpness witnesses**:
   central trapezoidal witness `isDPSBPOperator_trapezoidal`, strictly upwind ($D_+ \neq D_-$)
   $\mathcal{P}_1$-exact 3-node operator (`upwind3Grid`, `upwind3Weights`, `upwind3CentralDiff`,
   `upwind3DissStiffness`, `upwind3Dplus`, `upwind3Dminus`, `isDPSBPOperator_upwind3`), strict
   dissipation witness `weightedInner_upwind3_dissipation_neg`, and swapped negative witness
   `not_isDPSBPOperator_upwind3_swapped`.

## Main declarations

- `NumericalAnalysis.SummationByParts`: `dpAverage`, `dpDissipation`, `shiftedStiffness`,
  `sbpBoundaryOp_transpose`, `IsDPSBPOperator`, `sbp_eq_iff_discrete_ibp_endpoints`,
  `IsDPSBPOperator.discrete_ibp`, `IsDPSBPOperator.discrete_ibp_endpoints`,
  `IsDPSBPOperator.shiftedStiffness_add_transpose_eq_zero`,
  `IsDPSBPOperator.stiffness_dpDissipation_transpose`,
  `IsDPSBPOperator.weightedInner_dpDissipation_nonpos`, `IsFSBPOperator.isDPSBPOperator`,
  `IsDPSBPOperator.isFSBPOperator_dpAverage`, `genWeightedInner`, `genWeightedNormSq`,
  `IsPeriodicDPSBPOperator`, `IsPeriodicDPSBPOperator.discrete_ibp`,
  `IsPeriodicDPSBPOperator.average_skew`, `IsPeriodicDPSBPOperator.average_self_eq_zero`,
  `IsPeriodicDPSBPOperator.dissipation_symm`, `IsPeriodicDPSBPOperator.dissipation_nonpos`,
  `IsPeriodicDPSBPOperator.weighted_skew_mul_diag`, `isDPSBPOperator_trapezoidal`, `upwind3Grid`,
  `upwind3Weights`, `upwind3CentralDiff`, `upwind3DissStiffness`, `upwind3Dplus`, `upwind3Dminus`,
  `isDPSBPOperator_upwind3`, `upwind3Dplus_ne_upwind3Dminus`,
  `weightedInner_upwind3_dissipation_neg`, `not_isDPSBPOperator_upwind3_swapped`.

## References

* Dougal Stewart, Kenneth Duru, *Local linear stability of dual-pairing summation-by-parts
  methods for nonlinear conservation laws*, arXiv:2603.21457 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace NumericalAnalysis.SummationByParts

open scoped Matrix

/-! ### Dual-Pairing Decomposition and Interval DP-SBP Operators -/

section DualPairingInterval

/-- Symmetric average $D = \frac{1}{2}(D_+ + D_-)$ of a dual-pairing operator pair. -/
noncomputable def dpAverage {ι : Type*} (Dplus Dminus : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (Dplus + Dminus)

/-- Upwind dissipation $S_D = \frac{1}{2}(D_+ - D_-)$ of a dual-pairing operator pair. -/
noncomputable def dpDissipation {ι : Type*} (Dplus Dminus : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (Dplus - Dminus)

theorem dpAverage_def {ι : Type*} (Dplus Dminus : Matrix ι ι ℝ) :
    dpAverage Dplus Dminus = (1 / 2 : ℝ) • (Dplus + Dminus) := by rfl

theorem dpDissipation_def {ι : Type*} (Dplus Dminus : Matrix ι ι ℝ) :
    dpDissipation Dplus Dminus = (1 / 2 : ℝ) • (Dplus - Dminus) := by rfl

@[simp, grind =]
theorem dpAverage_apply {ι : Type*} (Dplus Dminus : Matrix ι ι ℝ) (i j : ι) :
    dpAverage Dplus Dminus i j = (1 / 2 : ℝ) * (Dplus i j + Dminus i j) := by rfl

@[simp, grind =]
theorem dpDissipation_apply {ι : Type*} (Dplus Dminus : Matrix ι ι ℝ) (i j : ι) :
    dpDissipation Dplus Dminus i j = (1 / 2 : ℝ) * (Dplus i j - Dminus i j) := by rfl

/-- Decomposition $D_+ = \frac{1}{2}(D_+ + D_-) + \frac{1}{2}(D_+ - D_-)$. -/
theorem dpAverage_add_dpDissipation {ι : Type*} (Dplus Dminus : Matrix ι ι ℝ) :
    dpAverage Dplus Dminus + dpDissipation Dplus Dminus = Dplus := by
  ext i j; simp only [Matrix.add_apply, dpAverage_apply, dpDissipation_apply]; ring

/-- Decomposition $D_- = \frac{1}{2}(D_+ + D_-) - \frac{1}{2}(D_+ - D_-)$. -/
theorem dpAverage_sub_dpDissipation {ι : Type*} (Dplus Dminus : Matrix ι ι ℝ) :
    dpAverage Dplus Dminus - dpDissipation Dplus Dminus = Dminus := by
  ext i j; simp only [Matrix.sub_apply, dpAverage_apply, dpDissipation_apply]; ring

@[simp, grind =]
theorem dpAverage_self {ι : Type*} (D : Matrix ι ι ℝ) : dpAverage D D = D := by
  ext i j; simp only [dpAverage_apply]; ring

@[simp, grind =]
theorem dpDissipation_self {ι : Type*} (D : Matrix ι ι ℝ) : dpDissipation D D = 0 := by
  ext i j; simp only [dpDissipation_apply, Matrix.zero_apply]; ring

/-- Symmetry of the lifted SBP boundary matrix: $(R_N^T B R_N)^T = R_N^T B R_N$. -/
theorem sbpBoundaryOp_transpose (N : ℕ) : (sbpBoundaryOp N)ᵀ = sbpBoundaryOp N := by
  rw [sbpBoundaryOp_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    boundaryMatrix_def, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Shifted stiffness matrix $\mathcal{Q} = P D - \frac{1}{2} E_N$. -/
noncomputable def shiftedStiffness {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  stiffnessMatrix p D - (1 / 2 : ℝ) • sbpBoundaryOp N

theorem shiftedStiffness_def {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    shiftedStiffness p D = stiffnessMatrix p D - (1 / 2 : ℝ) • sbpBoundaryOp N := by rfl

@[simp, grind =]
theorem shiftedStiffness_apply {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) :
    shiftedStiffness p D i j = p i * D i j - (1 / 2 : ℝ) * sbpBoundaryOp N i j := by
  simp [shiftedStiffness_def, stiffnessMatrix_apply]

/-- Predicate asserting that $(p, D_+, D_-)$ is a diagonal-norm $\mathcal{F}$-exact dual-pairing
summation-by-parts (DP-SBP) operator on grid $x : \mathrm{Fin}\;N \to \mathbb{R}$. -/
def IsDPSBPOperator {N : ℕ} (F : Submodule ℝ (ℝ → ℝ)) (x : Fin N → ℝ) (p : Fin N → ℝ)
    (Dplus Dminus : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ u ∈ F, Dplus *ᵥ nodalEval x u = nodalDeriv x u) ∧
    (∀ u ∈ F, Dminus *ᵥ nodalEval x u = nodalDeriv x u) ∧
    (∀ i, 0 < p i) ∧
    stiffnessMatrix p Dplus + (stiffnessMatrix p Dminus)ᵀ = sbpBoundaryOp N ∧
    (∀ f : Fin N → ℝ, weightedInner p f ((Dplus - Dminus) *ᵥ f) ≤ 0)

theorem isDPSBPOperator_def {N : ℕ} (F : Submodule ℝ (ℝ → ℝ)) (x : Fin N → ℝ) (p : Fin N → ℝ)
    (Dplus Dminus : Matrix (Fin N) (Fin N) ℝ) :
    IsDPSBPOperator F x p Dplus Dminus =
      ((∀ u ∈ F, Dplus *ᵥ nodalEval x u = nodalDeriv x u) ∧
        (∀ u ∈ F, Dminus *ᵥ nodalEval x u = nodalDeriv x u) ∧
        (∀ i, 0 < p i) ∧
        stiffnessMatrix p Dplus + (stiffnessMatrix p Dminus)ᵀ = sbpBoundaryOp N ∧
        (∀ f : Fin N → ℝ, weightedInner p f ((Dplus - Dminus) *ᵥ f) ≤ 0)) := by rfl

@[simp, grind =]
theorem isDPSBPOperator_iff {N : ℕ} (F : Submodule ℝ (ℝ → ℝ)) (x : Fin N → ℝ) (p : Fin N → ℝ)
    (Dplus Dminus : Matrix (Fin N) (Fin N) ℝ) :
    IsDPSBPOperator F x p Dplus Dminus ↔
      (∀ u ∈ F, Dplus *ᵥ nodalEval x u = nodalDeriv x u) ∧
        (∀ u ∈ F, Dminus *ᵥ nodalEval x u = nodalDeriv x u) ∧
        (∀ i, 0 < p i) ∧
        stiffnessMatrix p Dplus + (stiffnessMatrix p Dminus)ᵀ = sbpBoundaryOp N ∧
        (∀ f : Fin N → ℝ, weightedInner p f ((Dplus - Dminus) *ᵥ f) ≤ 0) := Iff.rfl

private theorem weightedInner_mulVec_add_mulVec {N : ℕ} (p : Fin N → ℝ)
    (Dplus Dminus : Matrix (Fin N) (Fin N) ℝ) (f g : Fin N → ℝ) :
    weightedInner p (Dplus *ᵥ f) g + weightedInner p f (Dminus *ᵥ g) =
      f ⬝ᵥ ((stiffnessMatrix p Dminus + (stiffnessMatrix p Dplus)ᵀ) *ᵥ g) := by
  have h1 : weightedInner p (Dplus *ᵥ f) g = f ⬝ᵥ ((stiffnessMatrix p Dplus)ᵀ *ᵥ g) := by
    rw [weightedInner_eq_dotProduct, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      ← Matrix.dotProduct_mulVec, stiffnessMatrix_def, Matrix.transpose_mul,
      Matrix.diagonal_transpose]
  have h2 : weightedInner p f (Dminus *ᵥ g) = f ⬝ᵥ (stiffnessMatrix p Dminus *ᵥ g) := by
    rw [weightedInner_eq_dotProduct, stiffnessMatrix_def, Matrix.mulVec_mulVec]
  rw [h1, h2, Matrix.add_mulVec, dotProduct_add, add_comm]

/-- Endpoint discrete integration-by-parts characterization of the dual-pairing SBP identity
for $N > 0$: $P D_+ + (P D_-)^T = R_N^T B R_N$ iff
$\langle D_+ f, g \rangle_p + \langle f, D_- g \rangle_p = f_{N-1} g_{N-1} - f_0 g_0$. -/
theorem sbp_eq_iff_discrete_ibp_endpoints {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ)
    (Dplus Dminus : Matrix (Fin N) (Fin N) ℝ) :
    stiffnessMatrix p Dplus + (stiffnessMatrix p Dminus)ᵀ = sbpBoundaryOp N ↔
      ∀ f g : Fin N → ℝ,
        weightedInner p (Dplus *ᵥ f) g + weightedInner p f (Dminus *ᵥ g) =
          f ⟨N - 1, by omega⟩ * g ⟨N - 1, by omega⟩ - f ⟨0, hN⟩ * g ⟨0, hN⟩ := by
  have hsymm :
      stiffnessMatrix p Dplus + (stiffnessMatrix p Dminus)ᵀ = sbpBoundaryOp N ↔
        stiffnessMatrix p Dminus + (stiffnessMatrix p Dplus)ᵀ = sbpBoundaryOp N := by
    constructor <;> intro h <;>
      simpa only [Matrix.transpose_add, Matrix.transpose_transpose, add_comm,
        sbpBoundaryOp_transpose] using congr_arg Matrix.transpose h
  rw [hsymm]
  constructor
  · intro h f g
    rw [weightedInner_mulVec_add_mulVec, h, sbpBoundaryOp_dotProduct_mulVec,
      boundary_bilinear_eq hN]
  · intro hibp
    ext i j
    have hij := hibp (Pi.single i 1) (Pi.single j 1)
    rw [weightedInner_mulVec_add_mulVec, ← boundary_bilinear_eq hN,
      ← sbpBoundaryOp_dotProduct_mulVec] at hij
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hij

namespace IsDPSBPOperator

variable {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
  {Dplus Dminus : Matrix (Fin N) (Fin N) ℝ}

/-- Exact differentiation of $\mathcal{F}$ by $D_+$. -/
theorem exact_plus (h : IsDPSBPOperator F x p Dplus Dminus) {u : ℝ → ℝ} (hu : u ∈ F) :
    Dplus *ᵥ nodalEval x u = nodalDeriv x u := h.1 u hu

/-- Exact differentiation of $\mathcal{F}$ by $D_-$. -/
theorem exact_minus (h : IsDPSBPOperator F x p Dplus Dminus) {u : ℝ → ℝ} (hu : u ∈ F) :
    Dminus *ᵥ nodalEval x u = nodalDeriv x u := h.2.1 u hu

/-- Strict positivity of every diagonal quadrature weight $p_i > 0$. -/
theorem weight_pos (h : IsDPSBPOperator F x p Dplus Dminus) (i : Fin N) : 0 < p i := h.2.2.1 i

/-- Dual-pairing SBP matrix identity $P D_+ + (P D_-)^T = R_N^T B R_N$. -/
theorem sbp_eq (h : IsDPSBPOperator F x p Dplus Dminus) :
    stiffnessMatrix p Dplus + (stiffnessMatrix p Dminus)ᵀ = sbpBoundaryOp N := h.2.2.2.1

/-- Transposed dual-pairing SBP matrix identity $P D_- + (P D_+)^T = R_N^T B R_N$. -/
theorem sbp_eq_symm (h : IsDPSBPOperator F x p Dplus Dminus) :
    stiffnessMatrix p Dminus + (stiffnessMatrix p Dplus)ᵀ = sbpBoundaryOp N := by
  simpa only [Matrix.transpose_add, Matrix.transpose_transpose, add_comm,
    sbpBoundaryOp_transpose] using congr_arg Matrix.transpose h.sbp_eq

/-- Upwind dissipation inequality $\langle f, (D_+ - D_-) f \rangle_p \le 0$. -/
theorem dissipative (h : IsDPSBPOperator F x p Dplus Dminus) (f : Fin N → ℝ) :
    weightedInner p f ((Dplus - Dminus) *ᵥ f) ≤ 0 := h.2.2.2.2 f

/-- Monotonicity of `IsDPSBPOperator` with respect to shrinking $\mathcal{F}' \le \mathcal{F}$. -/
theorem mono (h : IsDPSBPOperator F x p Dplus Dminus) {F' : Submodule ℝ (ℝ → ℝ)} (hF' : F' ≤ F) :
    IsDPSBPOperator F' x p Dplus Dminus :=
  ⟨fun _ hu ↦ h.exact_plus (hF' hu), fun _ hu ↦ h.exact_minus (hF' hu),
    h.weight_pos, h.sbp_eq, h.dissipative⟩

/-- Annihilation of constants by $D_+$ when $1 \in \mathcal{F}$. -/
theorem mulVec_one_eq_zero_plus (h : IsDPSBPOperator F x p Dplus Dminus)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) : Dplus *ᵥ (fun _ ↦ 1) = 0 := by
  simpa [nodalEval_const, nodalDeriv_const] using h.exact_plus h1

/-- Annihilation of constants by $D_-$ when $1 \in \mathcal{F}$. -/
theorem mulVec_one_eq_zero_minus (h : IsDPSBPOperator F x p Dplus Dminus)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) : Dminus *ᵥ (fun _ ↦ 1) = 0 := by
  simpa [nodalEval_const, nodalDeriv_const] using h.exact_minus h1

/-- Dual-pairing discrete integration by parts:
$\langle D_+ f, g \rangle_p + \langle f, D_- g \rangle_p = (R_N f)^T B (R_N g)$. -/
theorem discrete_ibp (h : IsDPSBPOperator F x p Dplus Dminus) (f g : Fin N → ℝ) :
    weightedInner p (Dplus *ᵥ f) g + weightedInner p f (Dminus *ᵥ g) =
      (boundaryRestriction N *ᵥ f) ⬝ᵥ (boundaryMatrix *ᵥ (boundaryRestriction N *ᵥ g)) := by
  rw [weightedInner_mulVec_add_mulVec, h.sbp_eq_symm, sbpBoundaryOp_dotProduct_mulVec]

/-- Endpoint form of dual-pairing discrete integration by parts for $N > 0$:
$\langle D_+ f, g \rangle_p + \langle f, D_- g \rangle_p = f_{N - 1} g_{N - 1} - f_0 g_0$. -/
theorem discrete_ibp_endpoints (h : IsDPSBPOperator F x p Dplus Dminus) (hN : 0 < N)
    (f g : Fin N → ℝ) :
    weightedInner p (Dplus *ᵥ f) g + weightedInner p f (Dminus *ᵥ g) =
      f ⟨N - 1, by omega⟩ * g ⟨N - 1, by omega⟩ - f ⟨0, hN⟩ * g ⟨0, hN⟩ :=
  (sbp_eq_iff_discrete_ibp_endpoints hN p Dplus Dminus).mp h.sbp_eq f g

/-- Shifted stiffness pairing identity $\mathcal{Q}_- + \mathcal{Q}_+^T = 0$. -/
theorem shiftedStiffness_add_transpose_eq_zero (h : IsDPSBPOperator F x p Dplus Dminus) :
    shiftedStiffness p Dminus + (shiftedStiffness p Dplus)ᵀ = 0 := by
  ext i j
  have hs := congr_fun (congr_fun h.sbp_eq_symm i) j
  have hb := congr_fun (congr_fun (sbpBoundaryOp_transpose N) i) j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply,
    shiftedStiffness_apply, stiffnessMatrix_apply] at hs hb ⊢
  linarith

/-- Swapped shifted stiffness pairing identity $\mathcal{Q}_+ + \mathcal{Q}_-^T = 0$. -/
theorem shiftedStiffness_plus_add_transpose_eq_zero (h : IsDPSBPOperator F x p Dplus Dminus) :
    shiftedStiffness p Dplus + (shiftedStiffness p Dminus)ᵀ = 0 := by
  simpa only [Matrix.transpose_add, Matrix.transpose_transpose, Matrix.transpose_zero, add_comm]
    using congr_arg Matrix.transpose h.shiftedStiffness_add_transpose_eq_zero

/-- Symmetry of the upwind dissipation stiffness matrix:
$(P \cdot \frac{1}{2}(D_+ - D_-))^T = P \cdot \frac{1}{2}(D_+ - D_-)$. -/
theorem stiffness_dpDissipation_transpose (h : IsDPSBPOperator F x p Dplus Dminus) :
    (stiffnessMatrix p (dpDissipation Dplus Dminus))ᵀ =
      stiffnessMatrix p (dpDissipation Dplus Dminus) := by
  ext i j
  have h1 := congr_fun (congr_fun h.sbp_eq i) j
  have h2 := congr_fun (congr_fun h.sbp_eq_symm i) j
  simp only [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply,
    dpDissipation_apply] at h1 h2 ⊢
  linarith

/-- Negative semidefiniteness of the upwind dissipation operator in the $P$-inner product. -/
theorem weightedInner_dpDissipation_nonpos (h : IsDPSBPOperator F x p Dplus Dminus)
    (f : Fin N → ℝ) : weightedInner p f (dpDissipation Dplus Dminus *ᵥ f) ≤ 0 := by
  have hscale :
      weightedInner p f (dpDissipation Dplus Dminus *ᵥ f) =
        (1 / 2 : ℝ) * weightedInner p f ((Dplus - Dminus) *ᵥ f) := by
    simp only [weightedInner_def, dpDissipation_def, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hscale]; linarith [h.dissipative f]

/-- Averaging a DP-SBP pair yields a traditional diagonal-norm $\mathcal{F}$-exact FSBP
operator $D = \frac{1}{2}(D_+ + D_-)$. -/
theorem isFSBPOperator_dpAverage (h : IsDPSBPOperator F x p Dplus Dminus) :
    IsFSBPOperator F x p (dpAverage Dplus Dminus) := by
  refine ⟨?_, h.weight_pos, ?_⟩
  · intro u hu; ext i
    have hp := congr_fun (h.exact_plus hu) i
    have hm := congr_fun (h.exact_minus hu) i
    simp only [dpAverage_def, Matrix.smul_mulVec, Matrix.add_mulVec, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, hp, hm]
    ring
  · ext i j
    have h1 := congr_fun (congr_fun h.sbp_eq i) j
    have h2 := congr_fun (congr_fun h.sbp_eq_symm i) j
    simp only [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply,
      dpAverage_apply] at h1 h2 ⊢
    linarith

end IsDPSBPOperator

/-- Every traditional diagonal-norm $\mathcal{F}$-exact FSBP operator $(p, D)$ forms a central
DP-SBP operator $(p, D, D)$ with identically vanishing dissipation. -/
theorem IsFSBPOperator.isDPSBPOperator {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} (h : IsFSBPOperator F x p D) :
    IsDPSBPOperator F x p D D :=
  ⟨h.1, h.1, h.weight_pos, h.sbp_eq, fun f ↦ by simp⟩

end DualPairingInterval

/-! ### General Periodic Dual-Pairing SBP Operators -/

section PeriodicDualPairing

/-- Weighted inner product $\langle u, v \rangle_p = \sum_{i \in \iota} p_i u_i v_i$ on an
arbitrary finite index type $\iota$. -/
def genWeightedInner {ι : Type*} [Fintype ι] (p u v : ι → ℝ) : ℝ :=
  ∑ i : ι, p i * (u i * v i)

theorem genWeightedInner_def {ι : Type*} [Fintype ι] (p u v : ι → ℝ) :
    genWeightedInner p u v = ∑ i : ι, p i * (u i * v i) := by rfl

/-- On `Fin N`, `genWeightedInner` coincides identically with `weightedInner`. -/
theorem genWeightedInner_fin_eq {N : ℕ} (p u v : Fin N → ℝ) :
    genWeightedInner p u v = weightedInner p u v := by
  rw [genWeightedInner_def, weightedInner_def]

/-- Symmetry of the general weighted inner product. -/
theorem genWeightedInner_symm {ι : Type*} [Fintype ι] (p u v : ι → ℝ) :
    genWeightedInner p u v = genWeightedInner p v u :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Matrix-vector form $\langle u, v \rangle_p = u^T (\mathrm{diag}(p)\,v)$. -/
theorem genWeightedInner_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (p u v : ι → ℝ) :
    genWeightedInner p u v = u ⬝ᵥ (Matrix.diagonal p *ᵥ v) := by
  simp only [genWeightedInner_def, dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem genWeightedInner_zero_left {ι : Type*} [Fintype ι] (p v : ι → ℝ) :
    genWeightedInner p 0 v = 0 := by simp [genWeightedInner]

@[simp, grind =]
theorem genWeightedInner_zero_right {ι : Type*} [Fintype ι] (p u : ι → ℝ) :
    genWeightedInner p u 0 = 0 := by simp [genWeightedInner]

/-- Squared weighted norm $\|u\|_p^2 = \langle u, u \rangle_p$ on a finite index type. -/
def genWeightedNormSq {ι : Type*} [Fintype ι] (p u : ι → ℝ) : ℝ :=
  genWeightedInner p u u

theorem genWeightedNormSq_def {ι : Type*} [Fintype ι] (p u : ι → ℝ) :
    genWeightedNormSq p u = genWeightedInner p u u := by rfl

/-- On `Fin N`, `genWeightedNormSq` coincides identically with `weightedNormSq`. -/
theorem genWeightedNormSq_fin_eq {N : ℕ} (p u : Fin N → ℝ) :
    genWeightedNormSq p u = weightedNormSq p u := by
  rw [genWeightedNormSq_def, weightedNormSq_def, genWeightedInner_fin_eq]

@[simp, grind =]
theorem genWeightedNormSq_zero {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    genWeightedNormSq p 0 = 0 := by simp [genWeightedNormSq_def]

/-- Non-negativity of `genWeightedNormSq` when all weights satisfy $p_i \ge 0$. -/
theorem genWeightedNormSq_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (u : ι → ℝ) : 0 ≤ genWeightedNormSq p u :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (mul_self_nonneg (u i))

/-- Positive-definiteness of `genWeightedNormSq` when all weights satisfy $p_i > 0$. -/
theorem genWeightedNormSq_eq_zero_iff {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (u : ι → ℝ) : genWeightedNormSq p u = 0 ↔ u = 0 := by
  rw [genWeightedNormSq_def, genWeightedInner_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hp i).le (mul_self_nonneg (u i)))]
  constructor
  · intro h; ext i
    rcases mul_eq_zero.mp (h i (Finset.mem_univ i)) with hpi | hui
    · exact absurd hpi (hp i).ne'
    · exact mul_self_eq_zero.mp hui
  · intro h i _; simp [h]

/-- Predicate asserting that $(p, D_+, D_-)$ is a periodic (boundary-free) diagonal-norm DP-SBP
operator on a finite index set $\iota$. -/
def IsPeriodicDPSBPOperator {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (Dplus Dminus : Matrix ι ι ℝ) : Prop :=
  (∀ i, 0 < p i) ∧
    Matrix.diagonal p * Dplus + (Matrix.diagonal p * Dminus)ᵀ = 0 ∧
    (∀ f : ι → ℝ, genWeightedInner p f ((Dplus - Dminus) *ᵥ f) ≤ 0)

theorem isPeriodicDPSBPOperator_def {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (Dplus Dminus : Matrix ι ι ℝ) :
    IsPeriodicDPSBPOperator p Dplus Dminus =
      ((∀ i, 0 < p i) ∧
        Matrix.diagonal p * Dplus + (Matrix.diagonal p * Dminus)ᵀ = 0 ∧
        (∀ f : ι → ℝ, genWeightedInner p f ((Dplus - Dminus) *ᵥ f) ≤ 0)) := by rfl

@[simp, grind =]
theorem isPeriodicDPSBPOperator_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (Dplus Dminus : Matrix ι ι ℝ) :
    IsPeriodicDPSBPOperator p Dplus Dminus ↔
      (∀ i, 0 < p i) ∧
        Matrix.diagonal p * Dplus + (Matrix.diagonal p * Dminus)ᵀ = 0 ∧
        (∀ f : ι → ℝ, genWeightedInner p f ((Dplus - Dminus) *ᵥ f) ≤ 0) := Iff.rfl

private theorem genWeightedInner_mulVec_add_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (A B : Matrix ι ι ℝ) (f g : ι → ℝ) :
    genWeightedInner p (A *ᵥ f) g + genWeightedInner p f (B *ᵥ g) =
      f ⬝ᵥ ((Matrix.diagonal p * B + (Matrix.diagonal p * A)ᵀ) *ᵥ g) := by
  have h1 : genWeightedInner p (A *ᵥ f) g = f ⬝ᵥ ((Matrix.diagonal p * A)ᵀ *ᵥ g) := by
    rw [genWeightedInner_eq_dotProduct, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      ← Matrix.dotProduct_mulVec, Matrix.transpose_mul, Matrix.diagonal_transpose]
  have h2 : genWeightedInner p f (B *ᵥ g) = f ⬝ᵥ ((Matrix.diagonal p * B) *ᵥ g) := by
    rw [genWeightedInner_eq_dotProduct, Matrix.mulVec_mulVec]
  rw [h1, h2, add_comm, ← dotProduct_add, ← Matrix.add_mulVec]

namespace IsPeriodicDPSBPOperator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {Dplus Dminus : Matrix ι ι ℝ}

/-- Strict positivity of every weight $p_i > 0$. -/
theorem weight_pos (h : IsPeriodicDPSBPOperator p Dplus Dminus) (i : ι) : 0 < p i := h.1 i

/-- Periodic DP-SBP matrix identity $\mathrm{diag}(p)\,D_+ + (\mathrm{diag}(p)\,D_-)^T = 0$. -/
theorem sbp_eq (h : IsPeriodicDPSBPOperator p Dplus Dminus) :
    Matrix.diagonal p * Dplus + (Matrix.diagonal p * Dminus)ᵀ = 0 := h.2.1

/-- Transposed periodic DP-SBP matrix identity
$\mathrm{diag}(p)\,D_- + (\mathrm{diag}(p)\,D_+)^T = 0$. -/
theorem sbp_eq_symm (h : IsPeriodicDPSBPOperator p Dplus Dminus) :
    Matrix.diagonal p * Dminus + (Matrix.diagonal p * Dplus)ᵀ = 0 := by
  simpa only [Matrix.transpose_add, Matrix.transpose_transpose, Matrix.transpose_zero, add_comm]
    using congr_arg Matrix.transpose h.sbp_eq

/-- Upwind dissipation inequality $\langle f, (D_+ - D_-) f \rangle_p \le 0$. -/
theorem dissipative (h : IsPeriodicDPSBPOperator p Dplus Dminus) (f : ι → ℝ) :
    genWeightedInner p f ((Dplus - Dminus) *ᵥ f) ≤ 0 := h.2.2 f

/-- Periodic discrete integration by parts:
$\langle D_+ f, g \rangle_p + \langle f, D_- g \rangle_p = 0$. -/
theorem discrete_ibp (h : IsPeriodicDPSBPOperator p Dplus Dminus) (f g : ι → ℝ) :
    genWeightedInner p (Dplus *ᵥ f) g + genWeightedInner p f (Dminus *ᵥ g) = 0 := by
  rw [genWeightedInner_mulVec_add_mulVec, h.sbp_eq_symm, Matrix.zero_mulVec, dotProduct_zero]

/-- Skew-symmetry of the averaged stiffness matrix for $D = \frac{1}{2}(D_+ + D_-)$. -/
theorem average_skew (h : IsPeriodicDPSBPOperator p Dplus Dminus) :
    Matrix.diagonal p * dpAverage Dplus Dminus +
      (Matrix.diagonal p * dpAverage Dplus Dminus)ᵀ = 0 := by
  ext i j
  have h1 := congr_fun (congr_fun h.sbp_eq i) j
  have h2 := congr_fun (congr_fun h.sbp_eq_symm i) j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.zero_apply,
    dpAverage_apply] at h1 h2 ⊢
  linarith

/-- Periodic discrete integration by parts for the averaged operator $D = \frac{1}{2}(D_+ +
D_-)$. -/
theorem average_discrete_ibp (h : IsPeriodicDPSBPOperator p Dplus Dminus) (f g : ι → ℝ) :
    genWeightedInner p (dpAverage Dplus Dminus *ᵥ f) g +
      genWeightedInner p f (dpAverage Dplus Dminus *ᵥ g) = 0 := by
  rw [genWeightedInner_mulVec_add_mulVec, h.average_skew, Matrix.zero_mulVec, dotProduct_zero]

/-- Quadratic energy cancellation for the averaged periodic operator:
$\langle f, D f \rangle_p = 0$. -/
theorem average_self_eq_zero (h : IsPeriodicDPSBPOperator p Dplus Dminus) (f : ι → ℝ) :
    genWeightedInner p f (dpAverage Dplus Dminus *ᵥ f) = 0 := by
  have hibp := h.average_discrete_ibp f f
  rw [genWeightedInner_symm p (dpAverage Dplus Dminus *ᵥ f) f] at hibp
  linarith

/-- Symmetry of the periodic dissipation stiffness matrix. -/
theorem dissipation_symm (h : IsPeriodicDPSBPOperator p Dplus Dminus) :
    (Matrix.diagonal p * dpDissipation Dplus Dminus)ᵀ =
      Matrix.diagonal p * dpDissipation Dplus Dminus := by
  ext i j
  have h1 := congr_fun (congr_fun h.sbp_eq i) j
  have h2 := congr_fun (congr_fun h.sbp_eq_symm i) j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.zero_apply,
    dpDissipation_apply] at h1 h2 ⊢
  linarith

/-- Negative semidefiniteness of the periodic dissipation operator. -/
theorem dissipation_nonpos (h : IsPeriodicDPSBPOperator p Dplus Dminus) (f : ι → ℝ) :
    genWeightedInner p f (dpDissipation Dplus Dminus *ᵥ f) ≤ 0 := by
  have hscale :
      genWeightedInner p f (dpDissipation Dplus Dminus *ᵥ f) =
        (1 / 2 : ℝ) * genWeightedInner p f ((Dplus - Dminus) *ᵥ f) := by
    simp only [genWeightedInner_def, dpDissipation_def, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hscale]; linarith [h.dissipative f]

/-- Diagonal-multiplier skew cancellation: for any nodal multiplier $a : \iota \to \mathbb{R}$,
$\langle f, D (a f) \rangle_{a p} = 0$. -/
theorem weighted_skew_mul_diag (h : IsPeriodicDPSBPOperator p Dplus Dminus) (a f : ι → ℝ) :
    genWeightedInner (fun i ↦ a i * p i) f
      (dpAverage Dplus Dminus *ᵥ (fun i ↦ a i * f i)) = 0 := by
  have hsum :
      genWeightedInner (fun i ↦ a i * p i) f
          (dpAverage Dplus Dminus *ᵥ (fun i ↦ a i * f i)) =
        genWeightedInner p (fun i ↦ a i * f i)
          (dpAverage Dplus Dminus *ᵥ (fun i ↦ a i * f i)) := by
    rw [genWeightedInner_def, genWeightedInner_def]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  exact h.average_self_eq_zero (fun i ↦ a i * f i)

end IsPeriodicDPSBPOperator

end PeriodicDualPairing

/-! ### Non-Vacuity and Sharpness Witnesses -/

section DPWitnesses

/-- Central non-vacuity witness: the two-node trapezoidal rule is a $\mathcal{P}_1$-exact
DP-SBP operator with $D_+ = D_- = D_{\mathrm{trap}}$. -/
theorem isDPSBPOperator_trapezoidal :
    IsDPSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
      trapezoidalGrid trapezoidalWeights trapezoidalDiff trapezoidalDiff :=
  isFSBPOperator_trapezoidal.isDPSBPOperator

/-- Three-node uniform grid $[0, 1/2, 1]^T$ on $[0, 1]$. -/
noncomputable def upwind3Grid : Fin 3 → ℝ := ![0, 2⁻¹, 1]

/-- Composite trapezoidal quadrature weights $[1/4, 1/2, 1/4]^T$ on $[0, 1]$. -/
noncomputable def upwind3Weights : Fin 3 → ℝ := ![4⁻¹, 2⁻¹, 4⁻¹]

/-- Central 3-node second-order SBP differentiation matrix on `upwind3Grid`. -/
def upwind3CentralDiff : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 0 => -2
    | 0, 1 => 2
    | 1, 0 => -1
    | 1, 2 => 1
    | 2, 1 => -2
    | 2, 2 => 2
    | _, _ => 0

/-- Undivided second-difference dissipation stiffness matrix $S = -\frac{1}{4} v v^T$ with
$v = [1, -2, 1]^T$. -/
noncomputable def upwind3DissStiffness : Matrix (Fin 3) (Fin 3) ℝ :=
  -(4⁻¹ : ℝ) • Matrix.vecMulVec ![1, -2, 1] ![1, -2, 1]

/-- Upwind forward DP-SBP matrix $D_+ = D_{\mathrm{central}} + P^{-1} S$ on `upwind3Grid`. -/
noncomputable def upwind3Dplus : Matrix (Fin 3) (Fin 3) ℝ :=
  upwind3CentralDiff + Matrix.diagonal (fun i ↦ (upwind3Weights i)⁻¹) * upwind3DissStiffness

/-- Upwind backward DP-SBP matrix $D_- = D_{\mathrm{central}} - P^{-1} S$ on `upwind3Grid`. -/
noncomputable def upwind3Dminus : Matrix (Fin 3) (Fin 3) ℝ :=
  upwind3CentralDiff - Matrix.diagonal (fun i ↦ (upwind3Weights i)⁻¹) * upwind3DissStiffness

theorem upwind3Grid_def : upwind3Grid = ![0, 2⁻¹, 1] := by rfl

theorem upwind3Weights_def : upwind3Weights = ![4⁻¹, 2⁻¹, 4⁻¹] := by rfl

theorem upwind3CentralDiff_def :
    upwind3CentralDiff = Matrix.of fun i j : Fin 3 ↦
      match i.val, j.val with
      | 0, 0 => -2 | 0, 1 => 2 | 1, 0 => -1 | 1, 2 => 1 | 2, 1 => -2 | 2, 2 => 2 | _, _ => 0 := by
  rfl

theorem upwind3DissStiffness_def :
    upwind3DissStiffness = -(4⁻¹ : ℝ) • Matrix.vecMulVec ![1, -2, 1] ![1, -2, 1] := by rfl

theorem upwind3Dplus_def :
    upwind3Dplus =
      upwind3CentralDiff +
        Matrix.diagonal (fun i ↦ (upwind3Weights i)⁻¹) * upwind3DissStiffness := by rfl

theorem upwind3Dminus_def :
    upwind3Dminus =
      upwind3CentralDiff -
        Matrix.diagonal (fun i ↦ (upwind3Weights i)⁻¹) * upwind3DissStiffness := by rfl

private theorem vecMulVec_mulVec_eq {ι : Type*} [Fintype ι] (a b u : ι → ℝ) :
    Matrix.vecMulVec a b *ᵥ u = (b ⬝ᵥ u) • a := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem diagonal_mul_inv_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) (M : Matrix ι ι ℝ) :
    Matrix.diagonal w * (Matrix.diagonal (fun i ↦ (w i)⁻¹) * M) = M := by
  rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have h1 : (fun i ↦ w i * (w i)⁻¹) = fun _ ↦ (1 : ℝ) := by
    ext i; exact mul_inv_cancel₀ (hw i)
  rw [h1, Matrix.diagonal_one, Matrix.one_mul]

private theorem exact_span_affine {N : ℕ} {x : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (h1 : D *ᵥ nodalEval x (fun _ : ℝ ↦ (1 : ℝ)) = nodalDeriv x (fun _ : ℝ ↦ (1 : ℝ)))
    (hid : D *ᵥ nodalEval x (fun t : ℝ ↦ t) = nodalDeriv x (fun t : ℝ ↦ t)) :
    ∀ u ∈ Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t},
      D *ᵥ nodalEval x u = nodalDeriv x u := by
  intro u hu
  have hboth : Differentiable ℝ u ∧ D *ᵥ nodalEval x u = nodalDeriv x u := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | hv'
      · exact ⟨differentiable_const (1 : ℝ), h1⟩
      · rcases Set.mem_singleton_iff.mp hv' with rfl; exact ⟨differentiable_id, hid⟩
    · refine ⟨differentiable_const (0 : ℝ), ?_⟩
      ext i; simp [Matrix.mulVec, dotProduct]
    · intro v w _ _ hv hw
      refine ⟨hv.1.add hw.1, ?_⟩
      rw [nodalEval_add, Matrix.mulVec_add, hv.2, hw.2]
      ext i; simp only [Pi.add_apply, nodalDeriv_apply]
      exact (deriv_add (hv.1 (x i)) (hw.1 (x i))).symm
    · intro c v _ hv
      refine ⟨hv.1.const_smul c, ?_⟩
      rw [nodalEval_smul, Matrix.mulVec_smul, hv.2]
      ext i; simp only [Pi.smul_apply, nodalDeriv_apply, smul_eq_mul]
      exact (deriv_const_mul c (hv.1 (x i))).symm
  exact hboth.2

private theorem upwind3_dissipation_eq (f : Fin 3 → ℝ) :
    weightedInner upwind3Weights f ((upwind3Dplus - upwind3Dminus) *ᵥ f) =
      -(2⁻¹ : ℝ) * (f 0 - 2 * f 1 + f 2) ^ 2 := by
  have hdiff :
      Matrix.diagonal upwind3Weights * (upwind3Dplus - upwind3Dminus) =
        (2 : ℝ) • upwind3DissStiffness := by
    have hpos : ∀ i : Fin 3, upwind3Weights i ≠ 0 := by
      intro i; fin_cases i <;> simp [upwind3Weights]
    have hsub : upwind3Dplus - upwind3Dminus =
        (2 : ℝ) • (Matrix.diagonal (fun i ↦ (upwind3Weights i)⁻¹) * upwind3DissStiffness) := by
      rw [upwind3Dplus, upwind3Dminus, add_sub_sub_cancel, two_smul]
    rw [hsub, Matrix.mul_smul, diagonal_mul_inv_diagonal hpos]
  rw [weightedInner_eq_dotProduct, Matrix.mulVec_mulVec, hdiff, Matrix.smul_mulVec,
    dotProduct_smul, upwind3DissStiffness, Matrix.smul_mulVec, dotProduct_smul,
    vecMulVec_mulVec_eq, dotProduct_smul]
  simp only [dotProduct, Fin.sum_univ_three, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Strictly upwind non-vacuity witness: `(upwind3Weights, upwind3Dplus, upwind3Dminus)` is a
$\mathcal{P}_1$-exact DP-SBP operator on `upwind3Grid`. -/
theorem isDPSBPOperator_upwind3 :
    IsDPSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
      upwind3Grid upwind3Weights upwind3Dplus upwind3Dminus := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine exact_span_affine ?_ ?_
    · ext i
      fin_cases i <;>
        simp [upwind3Dplus, upwind3CentralDiff, upwind3DissStiffness, upwind3Weights,
          upwind3Grid, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    · ext i
      fin_cases i <;>
        simp [upwind3Dplus, upwind3CentralDiff, upwind3DissStiffness, upwind3Weights,
          upwind3Grid, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · refine exact_span_affine ?_ ?_
    · ext i
      fin_cases i <;>
        simp [upwind3Dminus, upwind3CentralDiff, upwind3DissStiffness, upwind3Weights,
          upwind3Grid, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    · ext i
      fin_cases i <;>
        simp [upwind3Dminus, upwind3CentralDiff, upwind3DissStiffness, upwind3Weights,
          upwind3Grid, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · intro i; fin_cases i <;> simp [upwind3Weights]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stiffnessMatrix_apply, upwind3Dplus, upwind3Dminus, upwind3CentralDiff,
        upwind3DissStiffness, upwind3Weights,
        sbpBoundaryOp_apply_of_two_le (N := 3) (by omega)] <;> norm_num
  · intro f; rw [upwind3_dissipation_eq]; linarith [sq_nonneg (f 0 - 2 * f 1 + f 2)]

/-- The upwind witness is genuinely non-central: $D_+ \neq D_-$. -/
theorem upwind3Dplus_ne_upwind3Dminus : upwind3Dplus ≠ upwind3Dminus := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [upwind3Dplus, upwind3Dminus, upwind3CentralDiff, upwind3DissStiffness,
    upwind3Weights] at h00
  norm_num at h00

/-- Strict upwind dissipation witness on the sawtooth mode $[0, 1, 0]^T$:
$\langle f, (D_+ - D_-) f \rangle_H = -2 < 0$. -/
theorem weightedInner_upwind3_dissipation_neg :
    weightedInner upwind3Weights ![0, 1, 0] ((upwind3Dplus - upwind3Dminus) *ᵥ ![0, 1, 0]) < 0 := by
  rw [upwind3_dissipation_eq]; norm_num

/-- Non-tautology witness: swapping $D_+$ and $D_-$ violates the upwind dissipation inequality. -/
theorem not_isDPSBPOperator_upwind3_swapped :
    ¬ IsDPSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
      upwind3Grid upwind3Weights upwind3Dminus upwind3Dplus := by
  intro h
  have hd := h.dissipative ![0, 1, 0]
  have hneg :
      weightedInner upwind3Weights ![0, 1, 0] ((upwind3Dminus - upwind3Dplus) *ᵥ ![0, 1, 0]) =
        -weightedInner upwind3Weights ![0, 1, 0]
          ((upwind3Dplus - upwind3Dminus) *ᵥ ![0, 1, 0]) := by
    have hsub : upwind3Dminus - upwind3Dplus = -(upwind3Dplus - upwind3Dminus) := by abel
    rw [hsub, Matrix.neg_mulVec, weightedInner_def, weightedInner_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.neg_apply]; ring
  rw [hneg, upwind3_dissipation_eq] at hd
  norm_num at hd

end DPWitnesses

end NumericalAnalysis.SummationByParts

end
