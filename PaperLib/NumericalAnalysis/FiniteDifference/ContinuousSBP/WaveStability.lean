module

public import PaperLib.NumericalAnalysis.FiniteDifference.ContinuousSBP.MultiBlock
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# SBP Constraint Projection Operators and Semi-Discrete Acoustic Wave Stability

Theory of `H_Ω`-orthogonal boundary-constraint projections and semi-discrete energy stability for
the continuous summation-by-parts acoustic wave equation:

1. **Constraint projection operators**: `weightedGram`, `sbpProjection`, `rowSelectionMatrix`,
   `injective_transpose_mulVec_of_rowInjective`, `posDef_weightedGram`, `weightedGram_mul_inv`,
   `mul_sbpProjection_eq_zero`, `mulVec_sbpProjection_ker`, `sbpProjection_mulVec_of_ker`,
   `sbpProjection_mul_self`, `sbpProjection_transpose_mul`, `sbpProjection_adjoint_dotProduct`,
   `mul_sbpProjection_mul_inv`.
2. **Semi-discrete acoustic wave operators and stability**: `semiDiscreteWaveA`,
   `semiDiscreteWaveB`, `mulVec_semiDiscreteWave_rhs_ker`, `semiDiscreteWaveEnergy`,
   `semiDiscreteWave_hasDerivAt_energy`, `semiDiscreteWave_energy_antitone`,
   `semiDiscreteWave_eq_zero_of_zero_init`, `MultiBlockGrid.wave_hasDerivAt_energy`.
3. **Concrete examples and counterexamples**: `twoBlockCurved_dirichlet_weightedGram_posDef`,
   `repeatedRowConstraint`, `not_injective_transpose_mulVec_repeatedRow`,
   `det_weightedGram_repeatedRow_eq_zero`.

## Main declarations

- `PaperLib.NumericalAnalysis.SummationByParts`: `weightedGram`, `sbpProjection`,
  `rowSelectionMatrix`, `posDef_weightedGram`, `mul_sbpProjection_eq_zero`,
  `mulVec_sbpProjection_ker`, `sbpProjection_mulVec_of_ker`, `sbpProjection_mul_self`,
  `sbpProjection_transpose_mul`, `semiDiscreteWaveA`, `semiDiscreteWaveB`,
  `semiDiscreteWaveEnergy`, `semiDiscreteWave_hasDerivAt_energy`,
  `semiDiscreteWave_energy_antitone`, `semiDiscreteWave_eq_zero_of_zero_init`,
  `MultiBlockGrid.wave_hasDerivAt_energy`.

## References

- P. Olsson, *Summation by parts, projections, and stability. I*, Math. Comp. **64** (1995),
  no. 211, 1035–1065, DOI `10.1090/s0025-5718-1995-1297474-x`.
- P. Olsson, *Summation by parts, projections, and stability. II*, Math. Comp. **64** (1995),
  no. 212, 1473–1493, DOI `10.1090/s0025-5718-1995-1308459-9`.
- M. Svärd and J. Nordström, *Review of summation-by-parts schemes for initial–boundary-value
  problems*, J. Comput. Phys. **268** (2014), 17–38, DOI `10.1016/j.jcp.2014.02.031`.
* Gustav Eriksson, *Efficient discretization of the Laplacian on complex geometries*,
  arXiv:2404.09050 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumericalAnalysis.SummationByParts

open _root_.NumericalAnalysis _root_.NumericalAnalysis.SummationByParts
open scoped Matrix

private lemma isSymm_of_posDef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    M.IsSymm := by simpa [Matrix.IsSymm] using hM.isHermitian.eq

private lemma posDef_mul_inv {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne')

/-! ### 1. Constraint Projection Operator -/

section Projection

/-- Weighted Gram matrix `L * H⁻¹ * Lᵀ`. -/
@[expose] noncomputable def weightedGram {Nhat r : ℕ} (H : Matrix (Fin Nhat) (Fin Nhat) ℝ)
    (L : Matrix (Fin r) (Fin Nhat) ℝ) : Matrix (Fin r) (Fin r) ℝ := L * H⁻¹ * Lᵀ

theorem weightedGram_def {Nhat r : ℕ} (H : Matrix (Fin Nhat) (Fin Nhat) ℝ)
    (L : Matrix (Fin r) (Fin Nhat) ℝ) : weightedGram H L = L * H⁻¹ * Lᵀ := rfl

@[simp, grind =] theorem weightedGram_apply {Nhat r : ℕ} (H : Matrix (Fin Nhat) (Fin Nhat) ℝ)
    (L : Matrix (Fin r) (Fin Nhat) ℝ) (i j : Fin r) :
    weightedGram H L i j = (L * H⁻¹ * Lᵀ) i j := rfl

/-- `H`-orthogonal constraint projection `P = I - H⁻¹ * Lᵀ * (L * H⁻¹ * Lᵀ)⁻¹ * L`. -/
@[expose] noncomputable def sbpProjection {Nhat r : ℕ} (H : Matrix (Fin Nhat) (Fin Nhat) ℝ)
    (L : Matrix (Fin r) (Fin Nhat) ℝ) : Matrix (Fin Nhat) (Fin Nhat) ℝ :=
  1 - H⁻¹ * Lᵀ * (weightedGram H L)⁻¹ * L

theorem sbpProjection_def {Nhat r : ℕ} (H : Matrix (Fin Nhat) (Fin Nhat) ℝ)
    (L : Matrix (Fin r) (Fin Nhat) ℝ) :
    sbpProjection H L = 1 - H⁻¹ * Lᵀ * (weightedGram H L)⁻¹ * L := rfl

@[simp, grind =] theorem sbpProjection_apply {Nhat r : ℕ} (H : Matrix (Fin Nhat) (Fin Nhat) ℝ)
    (L : Matrix (Fin r) (Fin Nhat) ℝ) (j k : Fin Nhat) : sbpProjection H L j k =
      (1 : Matrix (Fin Nhat) (Fin Nhat) ℝ) j k - (H⁻¹ * Lᵀ * (weightedGram H L)⁻¹ * L) j k := rfl

/-- Canonical row-selection matrix picking distinct columns `c : Fin r → Fin Nhat`. -/
@[expose]
def rowSelectionMatrix {r Nhat : ℕ} (c : Fin r → Fin Nhat) : Matrix (Fin r) (Fin Nhat) ℝ :=
  Matrix.of fun i j ↦ if c i = j then 1 else 0

theorem rowSelectionMatrix_def {r Nhat : ℕ} (c : Fin r → Fin Nhat) :
    rowSelectionMatrix c = Matrix.of fun i j ↦ if c i = j then 1 else 0 := rfl

@[simp, grind =] theorem rowSelectionMatrix_apply {r Nhat : ℕ} (c : Fin r → Fin Nhat)
    (i : Fin r) (j : Fin Nhat) : rowSelectionMatrix c i j = if c i = j then 1 else 0 := rfl

/-- A matrix whose rows are unit selectors on distinct columns `c i` has injective `Lᵀ.mulVec`. -/
theorem injective_transpose_mulVec_of_rowInjective {r Nhat : ℕ} {c : Fin r → Fin Nhat}
    (hc : Function.Injective c) {L : Matrix (Fin r) (Fin Nhat) ℝ}
    (hL : ∀ i j, L i j = if c i = j then 1 else 0) : Function.Injective Lᵀ.mulVec := by
  intro z₁ z₂ hz; ext i; have hi := congr_fun hz (c i)
  have heval : ∀ z : Fin r → ℝ, (Lᵀ *ᵥ z) (c i) = z i := fun z ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [hL]
    · intro k _ hk; simp [hL, hc.ne hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rwa [heval, heval] at hi

/-- Positive definiteness of `weightedGram H L` for `H.PosDef` and injective `Lᵀ.mulVec`. -/
theorem posDef_weightedGram {Nhat r : ℕ} {H : Matrix (Fin Nhat) (Fin Nhat) ℝ}
    {L : Matrix (Fin r) (Fin Nhat) ℝ} (hH : H.PosDef) (hL : Function.Injective Lᵀ.mulVec) :
    (weightedGram H L).PosDef := by
  simpa [weightedGram_def] using hH.inv.conjTranspose_mul_mul_same hL

/-- Right inverse of the weighted Gram matrix. -/
theorem weightedGram_mul_inv {Nhat r : ℕ} {H : Matrix (Fin Nhat) (Fin Nhat) ℝ}
    {L : Matrix (Fin r) (Fin Nhat) ℝ} (hH : H.PosDef) (hL : Function.Injective Lᵀ.mulVec) :
    weightedGram H L * (weightedGram H L)⁻¹ = 1 := posDef_mul_inv (posDef_weightedGram hH hL)

/-- Annihilation identity `L * P = 0`. -/
theorem mul_sbpProjection_eq_zero {Nhat r : ℕ} {H : Matrix (Fin Nhat) (Fin Nhat) ℝ}
    {L : Matrix (Fin r) (Fin Nhat) ℝ} (hH : H.PosDef) (hL : Function.Injective Lᵀ.mulVec) :
    L * sbpProjection H L = 0 := by
  rw [sbpProjection_def, Matrix.mul_sub, Matrix.mul_one]
  have hassoc : L * (H⁻¹ * Lᵀ * (weightedGram H L)⁻¹ * L) =
      (weightedGram H L * (weightedGram H L)⁻¹) * L := by
    rw [weightedGram_def]; simp only [Matrix.mul_assoc]
  rw [hassoc, weightedGram_mul_inv hH hL, Matrix.one_mul, sub_self]

/-- Kernel characterization `L *ᵥ (P *ᵥ u) = 0`. -/
theorem mulVec_sbpProjection_ker {Nhat r : ℕ} {H : Matrix (Fin Nhat) (Fin Nhat) ℝ}
    {L : Matrix (Fin r) (Fin Nhat) ℝ} (hH : H.PosDef) (hL : Function.Injective Lᵀ.mulVec)
    (u : Fin Nhat → ℝ) : L *ᵥ (sbpProjection H L *ᵥ u) = 0 := by
  rw [Matrix.mulVec_mulVec, mul_sbpProjection_eq_zero hH hL, Matrix.zero_mulVec]

/-- Fixed-point characterization `w ∈ ker L → P *ᵥ w = w` (`im P = ker L`). -/
theorem sbpProjection_mulVec_of_ker {Nhat r : ℕ} (H : Matrix (Fin Nhat) (Fin Nhat) ℝ)
    (L : Matrix (Fin r) (Fin Nhat) ℝ) {w : Fin Nhat → ℝ} (hw : L *ᵥ w = 0) :
    sbpProjection H L *ᵥ w = w := by
  rw [sbpProjection_def, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hw,
    Matrix.mulVec_zero, sub_zero]

/-- Idempotence `P * P = P`. -/
theorem sbpProjection_mul_self {Nhat r : ℕ} {H : Matrix (Fin Nhat) (Fin Nhat) ℝ}
    {L : Matrix (Fin r) (Fin Nhat) ℝ} (hH : H.PosDef) (hL : Function.Injective Lᵀ.mulVec) :
    sbpProjection H L * sbpProjection H L = sbpProjection H L := by
  nth_rw 1 [sbpProjection_def]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, mul_sbpProjection_eq_zero hH hL, Matrix.mul_zero, Matrix.mul_zero, sub_zero]

/-- `H`-self-adjointness `Pᵀ * H = H * P`. -/
theorem sbpProjection_transpose_mul {Nhat r : ℕ} {H : Matrix (Fin Nhat) (Fin Nhat) ℝ}
    {L : Matrix (Fin r) (Fin Nhat) ℝ} (hH : H.PosDef) (hL : Function.Injective Lᵀ.mulVec) :
    (sbpProjection H L)ᵀ * H = H * sbpProjection H L := by
  have hH_symm : Hᵀ = H := isSymm_of_posDef hH
  have hG_symm : ((weightedGram H L)⁻¹)ᵀ = (weightedGram H L)⁻¹ :=
    isSymm_of_posDef (posDef_weightedGram hH hL).inv
  have hHP : H * sbpProjection H L = H - Lᵀ * (weightedGram H L)⁻¹ * L := by
    rw [sbpProjection_def, Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc H H⁻¹, posDef_mul_inv hH, Matrix.one_mul]
  have hHP_symm : (H * sbpProjection H L)ᵀ = H * sbpProjection H L := by
    rw [hHP, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hH_symm, hG_symm, Matrix.mul_assoc]
  rwa [Matrix.transpose_mul, hH_symm] at hHP_symm

/-- Adjoint inner-product identity `(P u, v)_H = (u, P v)_H`. -/
theorem sbpProjection_adjoint_dotProduct {Nhat r : ℕ} {H : Matrix (Fin Nhat) (Fin Nhat) ℝ}
    {L : Matrix (Fin r) (Fin Nhat) ℝ} (hH : H.PosDef) (hL : Function.Injective Lᵀ.mulVec)
    (u v : Fin Nhat → ℝ) :
    (sbpProjection H L *ᵥ u) ⬝ᵥ (H *ᵥ v) = u ⬝ᵥ (H *ᵥ (sbpProjection H L *ᵥ v)) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    sbpProjection_transpose_mul hH hL, ← Matrix.mulVec_mulVec]

/-- Conjugation identity `H * P * H⁻¹ = Pᵀ`. -/
theorem mul_sbpProjection_mul_inv {Nhat r : ℕ} {H : Matrix (Fin Nhat) (Fin Nhat) ℝ}
    {L : Matrix (Fin r) (Fin Nhat) ℝ} (hH : H.PosDef) (hL : Function.Injective Lᵀ.mulVec) :
    H * sbpProjection H L * H⁻¹ = (sbpProjection H L)ᵀ := by
  rw [← sbpProjection_transpose_mul hH hL, Matrix.mul_assoc, posDef_mul_inv hH, Matrix.mul_one]

end Projection

/-! ### 2. Semi-Discrete Acoustic Wave Energy Stability -/

section WaveStability

/-- First-order displacement matrix `A` in `v_tt = A v + B v_t`. -/
@[expose] noncomputable def semiDiscreteWaveA {Nhat M₃ : ℕ} (c : ℝ)
    (HΩ P DL : Matrix (Fin Nhat) (Fin Nhat) ℝ) (e₃ d₃ : Matrix (Fin M₃) (Fin Nhat) ℝ)
    (H₃ : Matrix (Fin M₃) (Fin M₃) ℝ) : Matrix (Fin Nhat) (Fin Nhat) ℝ :=
  (c ^ 2) • (P * DL * P) - (c ^ 2) • (P * HΩ⁻¹ * e₃ᵀ * H₃ * d₃ * P)

theorem semiDiscreteWaveA_def {Nhat M₃ : ℕ} (c : ℝ) (HΩ P DL : Matrix (Fin Nhat) (Fin Nhat) ℝ)
    (e₃ d₃ : Matrix (Fin M₃) (Fin Nhat) ℝ) (H₃ : Matrix (Fin M₃) (Fin M₃) ℝ) :
    semiDiscreteWaveA c HΩ P DL e₃ d₃ H₃ =
      (c ^ 2) • (P * DL * P) - (c ^ 2) • (P * HΩ⁻¹ * e₃ᵀ * H₃ * d₃ * P) := rfl

@[simp, grind =] theorem semiDiscreteWaveA_apply {Nhat M₃ : ℕ} (c : ℝ)
    (HΩ P DL : Matrix (Fin Nhat) (Fin Nhat) ℝ) (e₃ d₃ : Matrix (Fin M₃) (Fin Nhat) ℝ)
    (H₃ : Matrix (Fin M₃) (Fin M₃) ℝ) (i j : Fin Nhat) : semiDiscreteWaveA c HΩ P DL e₃ d₃ H₃ i j =
      c ^ 2 * (P * DL * P) i j - c ^ 2 * (P * HΩ⁻¹ * e₃ᵀ * H₃ * d₃ * P) i j := by
  rw [semiDiscreteWaveA_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul]

/-- Velocity damping matrix `B` in `v_tt = A v + B v_t`. -/
@[expose]
noncomputable def semiDiscreteWaveB {Nhat M₃ : ℕ} (c : ℝ) (HΩ P : Matrix (Fin Nhat) (Fin Nhat) ℝ)
    (e₃ : Matrix (Fin M₃) (Fin Nhat) ℝ) (H₃ : Matrix (Fin M₃) (Fin M₃) ℝ) :
    Matrix (Fin Nhat) (Fin Nhat) ℝ := -(c • (P * HΩ⁻¹ * e₃ᵀ * H₃ * e₃ * P))

theorem semiDiscreteWaveB_def {Nhat M₃ : ℕ} (c : ℝ) (HΩ P : Matrix (Fin Nhat) (Fin Nhat) ℝ)
    (e₃ : Matrix (Fin M₃) (Fin Nhat) ℝ) (H₃ : Matrix (Fin M₃) (Fin M₃) ℝ) :
    semiDiscreteWaveB c HΩ P e₃ H₃ = -(c • (P * HΩ⁻¹ * e₃ᵀ * H₃ * e₃ * P)) := rfl

@[simp, grind =] theorem semiDiscreteWaveB_apply {Nhat M₃ : ℕ} (c : ℝ)
    (HΩ P : Matrix (Fin Nhat) (Fin Nhat) ℝ) (e₃ : Matrix (Fin M₃) (Fin Nhat) ℝ)
    (H₃ : Matrix (Fin M₃) (Fin M₃) ℝ) (i j : Fin Nhat) : semiDiscreteWaveB c HΩ P e₃ H₃ i j =
      -(c * (P * HΩ⁻¹ * e₃ᵀ * H₃ * e₃ * P) i j) := by
  rw [semiDiscreteWaveB_def, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]

/-- Constraint invariance `L *ᵥ (A v + B v') = 0` of the semi-discrete wave RHS. -/
theorem mulVec_semiDiscreteWave_rhs_ker {Nhat r M₃ : ℕ} (c : ℝ)
    {HΩ DL : Matrix (Fin Nhat) (Fin Nhat) ℝ} {L : Matrix (Fin r) (Fin Nhat) ℝ}
    {e₃ d₃ : Matrix (Fin M₃) (Fin Nhat) ℝ} {H₃ : Matrix (Fin M₃) (Fin M₃) ℝ}
    (hHΩ : HΩ.PosDef) (hL : Function.Injective Lᵀ.mulVec) (v v' : Fin Nhat → ℝ) :
    L *ᵥ (semiDiscreteWaveA c HΩ (sbpProjection HΩ L) DL e₃ d₃ H₃ *ᵥ v +
      semiDiscreteWaveB c HΩ (sbpProjection HΩ L) e₃ H₃ *ᵥ v') = 0 := by
  rw [Matrix.mulVec_add, semiDiscreteWaveA_def, semiDiscreteWaveB_def, Matrix.sub_mulVec,
    Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec _ (sbpProjection HΩ L),
    mulVec_sbpProjection_ker hHΩ hL, smul_zero, sub_self, neg_zero, add_zero]

/-- Discrete acoustic wave energy `‖u'‖_{H_Ω}² + c² ‖D_x⁺ E P u‖_{H⁺}² +
c² ‖D_y⁺ E P u‖_{H⁺}²`. -/
@[expose] def semiDiscreteWaveEnergy {N Nhat : ℕ} (c : ℝ) (HΩ P : Matrix (Fin Nhat) (Fin Nhat) ℝ)
    (E : Matrix (Fin N) (Fin Nhat) ℝ) (Hplus Dx_plus Dy_plus : Matrix (Fin N) (Fin N) ℝ)
    (u u' : Fin Nhat → ℝ) : ℝ := u' ⬝ᵥ (HΩ *ᵥ u') +
  c ^ 2 * ((Dx_plus *ᵥ (E *ᵥ (P *ᵥ u))) ⬝ᵥ (Hplus *ᵥ (Dx_plus *ᵥ (E *ᵥ (P *ᵥ u))))) +
  c ^ 2 * ((Dy_plus *ᵥ (E *ᵥ (P *ᵥ u))) ⬝ᵥ (Hplus *ᵥ (Dy_plus *ᵥ (E *ᵥ (P *ᵥ u)))))

theorem semiDiscreteWaveEnergy_def {N Nhat : ℕ} (c : ℝ) (HΩ P : Matrix (Fin Nhat) (Fin Nhat) ℝ)
    (E : Matrix (Fin N) (Fin Nhat) ℝ) (Hplus Dx_plus Dy_plus : Matrix (Fin N) (Fin N) ℝ)
    (u u' : Fin Nhat → ℝ) : semiDiscreteWaveEnergy c HΩ P E Hplus Dx_plus Dy_plus u u' =
      u' ⬝ᵥ (HΩ *ᵥ u') +
        c ^ 2 * ((Dx_plus *ᵥ (E *ᵥ (P *ᵥ u))) ⬝ᵥ (Hplus *ᵥ (Dx_plus *ᵥ (E *ᵥ (P *ᵥ u))))) +
        c ^ 2 * ((Dy_plus *ᵥ (E *ᵥ (P *ᵥ u))) ⬝ᵥ (Hplus *ᵥ (Dy_plus *ᵥ (E *ᵥ (P *ᵥ u))))) := rfl

private lemma hasDerivAt_mulVec_const {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ)
    {f : ℝ → (Fin l → ℝ)} {f' : Fin l → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ M *ᵥ f s) (M *ᵥ f') t := by
  rw [hasDerivAt_pi] at hf ⊢; intro i; simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ ↦ (hf j).const_mul (M i j)

private lemma hasDerivAt_quadForm_symm {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsSymm)
    {u : ℝ → (Fin k → ℝ)} {u' : Fin k → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ (S *ᵥ u s)) (2 * (u' ⬝ᵥ (S *ᵥ u t))) t := by
  have hu' := hasDerivAt_mulVec_const S hu
  have hdot : HasDerivAt (fun s ↦ u s ⬝ᵥ (S *ᵥ u s))
      (∑ i : Fin k, (u' i * (S *ᵥ u t) i + u t i * (S *ᵥ u') i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ ((hasDerivAt_pi.mp hu) i).mul ((hasDerivAt_pi.mp hu') i)
  have hsym : u t ⬝ᵥ (S *ᵥ u') = u' ⬝ᵥ (S *ᵥ u t) := by
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← hS.eq, Matrix.vecMul_transpose, dotProduct_comm]
  have hsum : ∑ i : Fin k, (u' i * (S *ᵥ u t) i + u t i * (S *ᵥ u') i) =
      2 * (u' ⬝ᵥ (S *ᵥ u t)) := by
    rw [Finset.sum_add_distrib]; change u' ⬝ᵥ (S *ᵥ u t) + u t ⬝ᵥ (S *ᵥ u') = _; rw [hsym]; ring
  rwa [hsum] at hdot

/-- **Exact semi-discrete acoustic wave energy balance**: differentiating the discrete energy along
a solution `(v, v')` yields `-2 c ⟨e₃ P v', e₃ P v'⟩_{H₃}`. -/
theorem semiDiscreteWave_hasDerivAt_energy {N Nhat r M₁ M₂ M₃ : ℕ} {c : ℝ}
    {HΩ DL : Matrix (Fin Nhat) (Fin Nhat) ℝ} {L : Matrix (Fin r) (Fin Nhat) ℝ}
    {E : Matrix (Fin N) (Fin Nhat) ℝ} {Hplus Dx_plus Dy_plus : Matrix (Fin N) (Fin N) ℝ}
    {e₁ d₁ : Matrix (Fin M₁) (Fin Nhat) ℝ} {H₁ : Matrix (Fin M₁) (Fin M₁) ℝ}
    {e₂ d₂ : Matrix (Fin M₂) (Fin Nhat) ℝ} {H₂ : Matrix (Fin M₂) (Fin M₂) ℝ}
    {e₃ d₃ : Matrix (Fin M₃) (Fin Nhat) ℝ} {H₃ : Matrix (Fin M₃) (Fin M₃) ℝ}
    (hHΩ : HΩ.PosDef) (hHplus : Hplus.IsSymm) (hL : Function.Injective Lᵀ.mulVec)
    (hker₁ : ∀ w, L *ᵥ w = 0 → e₁ *ᵥ w = 0) (hker₂ : ∀ w, L *ᵥ w = 0 → d₂ *ᵥ w = 0)
    (hgreen : ∀ u w : Fin Nhat → ℝ, u ⬝ᵥ (HΩ *ᵥ (DL *ᵥ w)) =
      -((Dx_plus *ᵥ (E *ᵥ u)) ⬝ᵥ (Hplus *ᵥ (Dx_plus *ᵥ (E *ᵥ w)))) -
        ((Dy_plus *ᵥ (E *ᵥ u)) ⬝ᵥ (Hplus *ᵥ (Dy_plus *ᵥ (E *ᵥ w)))) +
        ((e₁ *ᵥ u) ⬝ᵥ (H₁ *ᵥ (d₁ *ᵥ w)) + (e₂ *ᵥ u) ⬝ᵥ (H₂ *ᵥ (d₂ *ᵥ w)) +
          (e₃ *ᵥ u) ⬝ᵥ (H₃ *ᵥ (d₃ *ᵥ w))))
    {v v' : ℝ → (Fin Nhat → ℝ)} {t : ℝ} (hv : HasDerivAt v (v' t) t)
    (hv' : HasDerivAt v' (semiDiscreteWaveA c HΩ (sbpProjection HΩ L) DL e₃ d₃ H₃ *ᵥ v t +
      semiDiscreteWaveB c HΩ (sbpProjection HΩ L) e₃ H₃ *ᵥ v' t) t) :
    HasDerivAt (fun s ↦ semiDiscreteWaveEnergy c HΩ (sbpProjection HΩ L) E Hplus
        Dx_plus Dy_plus (v s) (v' s)) (-2 * c * ((e₃ *ᵥ (sbpProjection HΩ L *ᵥ v' t)) ⬝ᵥ
        (H₃ *ᵥ (e₃ *ᵥ (sbpProjection HΩ L *ᵥ v' t))))) t := by
  set P := sbpProjection HΩ L; have hHΩ_symm : HΩ.IsSymm := isSymm_of_posDef hHΩ
  have htot := ((hasDerivAt_quadForm_symm hHΩ_symm hv').add
    ((hasDerivAt_quadForm_symm hHplus (hasDerivAt_mulVec_const (Dx_plus * E * P) hv)).const_mul
      (c ^ 2))).add ((hasDerivAt_quadForm_symm hHplus
        (hasDerivAt_mulVec_const (Dy_plus * E * P) hv)).const_mul (c ^ 2))
  have heq : (fun s ↦ semiDiscreteWaveEnergy c HΩ P E Hplus Dx_plus Dy_plus (v s) (v' s)) =
      fun s ↦ v' s ⬝ᵥ (HΩ *ᵥ v' s) +
        c ^ 2 * (((Dx_plus * E * P) *ᵥ v s) ⬝ᵥ (Hplus *ᵥ ((Dx_plus * E * P) *ᵥ v s))) +
        c ^ 2 * (((Dy_plus * E * P) *ᵥ v s) ⬝ᵥ (Hplus *ᵥ ((Dy_plus * E * P) *ᵥ v s))) := by
    ext s; simp [semiDiscreteWaveEnergy_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [heq]
  have hgreen_pw := hgreen (P *ᵥ v' t) (P *ᵥ v t)
  have he₁ : e₁ *ᵥ (P *ᵥ v' t) = 0 := hker₁ _ (mulVec_sbpProjection_ker hHΩ hL _)
  have hd₂ : d₂ *ᵥ (P *ᵥ v t) = 0 := hker₂ _ (mulVec_sbpProjection_ker hHΩ hL _)
  simp only [he₁, hd₂, zero_dotProduct, Matrix.mulVec_zero, dotProduct_zero, zero_add] at hgreen_pw
  have hadj : (P *ᵥ v' t) ⬝ᵥ (HΩ *ᵥ (DL *ᵥ (P *ᵥ v t))) =
      v' t ⬝ᵥ (HΩ *ᵥ ((P * DL * P) *ᵥ v t)) := by
    rw [sbpProjection_adjoint_dotProduct hHΩ hL (v' t) (DL *ᵥ (P *ᵥ v t)),
      Matrix.mulVec_mulVec (v t) DL P, Matrix.mulVec_mulVec (v t) P (DL * P),
      ← Matrix.mul_assoc P DL P]
  rw [hadj] at hgreen_pw
  have hsat : ∀ w : Fin M₃ → ℝ, v' t ⬝ᵥ (HΩ *ᵥ ((P * HΩ⁻¹ * e₃ᵀ * H₃) *ᵥ w)) =
      (e₃ *ᵥ (P *ᵥ v' t)) ⬝ᵥ (H₃ *ᵥ w) := fun w ↦ by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc HΩ, ← Matrix.mul_assoc HΩ, ← Matrix.mul_assoc HΩ,
      mul_sbpProjection_mul_inv hHΩ hL, Matrix.mul_assoc Pᵀ, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hA : v' t ⬝ᵥ (HΩ *ᵥ (semiDiscreteWaveA c HΩ P DL e₃ d₃ H₃ *ᵥ v t)) =
      c ^ 2 * (v' t ⬝ᵥ (HΩ *ᵥ ((P * DL * P) *ᵥ v t))) -
        c ^ 2 * ((e₃ *ᵥ (P *ᵥ v' t)) ⬝ᵥ (H₃ *ᵥ (d₃ *ᵥ (P *ᵥ v t)))) := by
    rw [semiDiscreteWaveA_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, show (P * HΩ⁻¹ * e₃ᵀ * H₃ * d₃ * P) *ᵥ v t =
        (P * HΩ⁻¹ * e₃ᵀ * H₃) *ᵥ (d₃ *ᵥ (P *ᵥ v t)) by simp only [Matrix.mulVec_mulVec,
          Matrix.mul_assoc], hsat]
  have hB : v' t ⬝ᵥ (HΩ *ᵥ (semiDiscreteWaveB c HΩ P e₃ H₃ *ᵥ v' t)) =
      -c * ((e₃ *ᵥ (P *ᵥ v' t)) ⬝ᵥ (H₃ *ᵥ (e₃ *ᵥ (P *ᵥ v' t)))) := by
    rw [semiDiscreteWaveB_def, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_smul, dotProduct_neg, dotProduct_smul, smul_eq_mul,
      show (P * HΩ⁻¹ * e₃ᵀ * H₃ * e₃ * P) *ᵥ v' t = (P * HΩ⁻¹ * e₃ᵀ * H₃) *ᵥ (e₃ *ᵥ (P *ᵥ v' t))
        by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc], hsat]; ring
  set rhs := semiDiscreteWaveA c HΩ P DL e₃ d₃ H₃ *ᵥ v t +
    semiDiscreteWaveB c HΩ P e₃ H₃ *ᵥ v' t
  have hkin : rhs ⬝ᵥ (HΩ *ᵥ v' t) = v' t ⬝ᵥ (HΩ *ᵥ rhs) := by
    conv_lhs =>
      rw [Matrix.dotProduct_mulVec, ← hHΩ_symm.eq, Matrix.vecMul_transpose, dotProduct_comm]
  have hcomb : 2 * (rhs ⬝ᵥ (HΩ *ᵥ v' t)) +
        c ^ 2 * (2 * (((Dx_plus * E * P) *ᵥ v' t) ⬝ᵥ (Hplus *ᵥ ((Dx_plus * E * P) *ᵥ v t)))) +
        c ^ 2 * (2 * (((Dy_plus * E * P) *ᵥ v' t) ⬝ᵥ (Hplus *ᵥ ((Dy_plus * E * P) *ᵥ v t)))) =
      -2 * c * ((e₃ *ᵥ (P *ᵥ v' t)) ⬝ᵥ (H₃ *ᵥ (e₃ *ᵥ (P *ᵥ v' t)))) := by
    rw [hkin]; dsimp only [rhs]; rw [Matrix.mulVec_add, dotProduct_add, hA, hB]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc] at hgreen_pw ⊢; rw [hgreen_pw]; ring
  rwa [hcomb] at htot

/-- Monotonicity (non-increasing energy) of semi-discrete wave solutions on any convex time set
when `0 ≤ c` and `H₃.PosSemidef`. -/
theorem semiDiscreteWave_energy_antitone {N Nhat r M₁ M₂ M₃ : ℕ} {c : ℝ}
    {HΩ DL : Matrix (Fin Nhat) (Fin Nhat) ℝ} {L : Matrix (Fin r) (Fin Nhat) ℝ}
    {E : Matrix (Fin N) (Fin Nhat) ℝ} {Hplus Dx_plus Dy_plus : Matrix (Fin N) (Fin N) ℝ}
    {e₁ d₁ : Matrix (Fin M₁) (Fin Nhat) ℝ} {H₁ : Matrix (Fin M₁) (Fin M₁) ℝ}
    {e₂ d₂ : Matrix (Fin M₂) (Fin Nhat) ℝ} {H₂ : Matrix (Fin M₂) (Fin M₂) ℝ}
    {e₃ d₃ : Matrix (Fin M₃) (Fin Nhat) ℝ} {H₃ : Matrix (Fin M₃) (Fin M₃) ℝ}
    (hHΩ : HΩ.PosDef) (hHplus : Hplus.IsSymm) (hH₃ : H₃.PosSemidef)
    (hL : Function.Injective Lᵀ.mulVec) (hc : 0 ≤ c)
    (hker₁ : ∀ w, L *ᵥ w = 0 → e₁ *ᵥ w = 0) (hker₂ : ∀ w, L *ᵥ w = 0 → d₂ *ᵥ w = 0)
    (hgreen : ∀ u w : Fin Nhat → ℝ, u ⬝ᵥ (HΩ *ᵥ (DL *ᵥ w)) =
      -((Dx_plus *ᵥ (E *ᵥ u)) ⬝ᵥ (Hplus *ᵥ (Dx_plus *ᵥ (E *ᵥ w)))) -
        ((Dy_plus *ᵥ (E *ᵥ u)) ⬝ᵥ (Hplus *ᵥ (Dy_plus *ᵥ (E *ᵥ w)))) +
        ((e₁ *ᵥ u) ⬝ᵥ (H₁ *ᵥ (d₁ *ᵥ w)) + (e₂ *ᵥ u) ⬝ᵥ (H₂ *ᵥ (d₂ *ᵥ w)) +
          (e₃ *ᵥ u) ⬝ᵥ (H₃ *ᵥ (d₃ *ᵥ w))))
    {v v' : ℝ → (Fin Nhat → ℝ)} {s : Set ℝ} (hs : Convex ℝ s)
    (hv : ∀ t ∈ s, HasDerivAt v (v' t) t)
    (hv' : ∀ t ∈ s, HasDerivAt v' (semiDiscreteWaveA c HΩ (sbpProjection HΩ L) DL e₃ d₃ H₃ *ᵥ v t +
      semiDiscreteWaveB c HΩ (sbpProjection HΩ L) e₃ H₃ *ᵥ v' t) t) :
    AntitoneOn (fun t ↦ semiDiscreteWaveEnergy c HΩ (sbpProjection HΩ L) E Hplus
      Dx_plus Dy_plus (v t) (v' t)) s := by
  have hderiv : ∀ t ∈ s, HasDerivAt (fun r ↦ semiDiscreteWaveEnergy c HΩ (sbpProjection HΩ L)
      E Hplus Dx_plus Dy_plus (v r) (v' r)) (-2 * c * ((e₃ *ᵥ (sbpProjection HΩ L *ᵥ v' t)) ⬝ᵥ
        (H₃ *ᵥ (e₃ *ᵥ (sbpProjection HΩ L *ᵥ v' t))))) t := fun t ht ↦
    semiDiscreteWave_hasDerivAt_energy hHΩ hHplus hL hker₁ hker₂ hgreen (hv t ht) (hv' t ht)
  refine antitoneOn_of_hasDerivWithinAt_nonpos hs (fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt) (fun t ht ↦
      (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t _ ↦ ?_
  have hnonneg : 0 ≤ (e₃ *ᵥ (sbpProjection HΩ L *ᵥ v' t)) ⬝ᵥ
      (H₃ *ᵥ (e₃ *ᵥ (sbpProjection HΩ L *ᵥ v' t))) := by
    simpa only [star_trivial] using
      hH₃.dotProduct_mulVec_nonneg (e₃ *ᵥ (sbpProjection HΩ L *ᵥ v' t))
  nlinarith

/-- Uniqueness from zero initial data: `v t₀ = 0` and `v' t₀ = 0` imply that `v' t`,
`sbpProjection HΩ L *ᵥ v t`, and `v t` vanish for any `t ≥ t₀`. -/
theorem semiDiscreteWave_eq_zero_of_zero_init {N Nhat r M₁ M₂ M₃ : ℕ} {c : ℝ}
    {HΩ DL : Matrix (Fin Nhat) (Fin Nhat) ℝ} {L : Matrix (Fin r) (Fin Nhat) ℝ}
    {E : Matrix (Fin N) (Fin Nhat) ℝ} {Hplus Dx_plus Dy_plus : Matrix (Fin N) (Fin N) ℝ}
    {e₁ d₁ : Matrix (Fin M₁) (Fin Nhat) ℝ} {H₁ : Matrix (Fin M₁) (Fin M₁) ℝ}
    {e₂ d₂ : Matrix (Fin M₂) (Fin Nhat) ℝ} {H₂ : Matrix (Fin M₂) (Fin M₂) ℝ}
    {e₃ d₃ : Matrix (Fin M₃) (Fin Nhat) ℝ} {H₃ : Matrix (Fin M₃) (Fin M₃) ℝ}
    (hHΩ : HΩ.PosDef) (hHplus : Hplus.PosDef) (hH₃ : H₃.PosSemidef)
    (hL : Function.Injective Lᵀ.mulVec) (hc : 0 ≤ c)
    (hker₁ : ∀ w, L *ᵥ w = 0 → e₁ *ᵥ w = 0) (hker₂ : ∀ w, L *ᵥ w = 0 → d₂ *ᵥ w = 0)
    (hgreen : ∀ u w : Fin Nhat → ℝ, u ⬝ᵥ (HΩ *ᵥ (DL *ᵥ w)) =
      -((Dx_plus *ᵥ (E *ᵥ u)) ⬝ᵥ (Hplus *ᵥ (Dx_plus *ᵥ (E *ᵥ w)))) -
        ((Dy_plus *ᵥ (E *ᵥ u)) ⬝ᵥ (Hplus *ᵥ (Dy_plus *ᵥ (E *ᵥ w)))) +
        ((e₁ *ᵥ u) ⬝ᵥ (H₁ *ᵥ (d₁ *ᵥ w)) + (e₂ *ᵥ u) ⬝ᵥ (H₂ *ᵥ (d₂ *ᵥ w)) +
          (e₃ *ᵥ u) ⬝ᵥ (H₃ *ᵥ (d₃ *ᵥ w))))
    {v v' : ℝ → (Fin Nhat → ℝ)} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hv : ∀ s ∈ Set.Icc t₀ t, HasDerivAt v (v' s) s)
    (hv' : ∀ s ∈ Set.Icc t₀ t, HasDerivAt v'
      (semiDiscreteWaveA c HΩ (sbpProjection HΩ L) DL e₃ d₃ H₃ *ᵥ v s +
        semiDiscreteWaveB c HΩ (sbpProjection HΩ L) e₃ H₃ *ᵥ v' s) s)
    (hv0 : v t₀ = 0) (hv'0 : v' t₀ = 0) :
    v' t = 0 ∧ sbpProjection HΩ L *ᵥ v t = 0 ∧ v t = 0 := by
  have hant := semiDiscreteWave_energy_antitone hHΩ (isSymm_of_posDef hHplus) hH₃ hL hc hker₁ hker₂
    hgreen (convex_Icc t₀ t) hv hv'
  have hv'_zero : ∀ s ∈ Set.Icc t₀ t, v' s = 0 := fun s hs ↦ by
    have hle := hant (Set.left_mem_Icc.mpr ht) hs hs.1
    have he0 : semiDiscreteWaveEnergy c HΩ (sbpProjection HΩ L) E Hplus Dx_plus Dy_plus
        (v t₀) (v' t₀) = 0 := by simp [semiDiscreteWaveEnergy_def, hv0, hv'0]
    dsimp only at hle; rw [he0, semiDiscreteWaveEnergy_def] at hle
    have h1 : 0 ≤ v' s ⬝ᵥ (HΩ *ᵥ v' s) := by
      simpa only [star_trivial] using hHΩ.posSemidef.dotProduct_mulVec_nonneg (v' s)
    have h2 : 0 ≤ c ^ 2 * ((Dx_plus *ᵥ (E *ᵥ (sbpProjection HΩ L *ᵥ v s))) ⬝ᵥ
        (Hplus *ᵥ (Dx_plus *ᵥ (E *ᵥ (sbpProjection HΩ L *ᵥ v s))))) := mul_nonneg (sq_nonneg c)
      (by simpa only [star_trivial] using hHplus.posSemidef.dotProduct_mulVec_nonneg _)
    have h3 : 0 ≤ c ^ 2 * ((Dy_plus *ᵥ (E *ᵥ (sbpProjection HΩ L *ᵥ v s))) ⬝ᵥ
        (Hplus *ᵥ (Dy_plus *ᵥ (E *ᵥ (sbpProjection HΩ L *ᵥ v s))))) := mul_nonneg (sq_nonneg c)
      (by simpa only [star_trivial] using hHplus.posSemidef.dotProduct_mulVec_nonneg _)
    have hzero : v' s ⬝ᵥ (HΩ *ᵥ v' s) = 0 := by linarith
    by_contra hne; exact (by simpa only [star_trivial] using
      hHΩ.dotProduct_mulVec_pos hne : 0 < v' s ⬝ᵥ (HΩ *ᵥ v' s)).ne' hzero
  have hvt : v t = 0 := (constant_of_has_deriv_right_zero
    (fun s hs ↦ (hv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hv'_zero s (Set.Ico_subset_Icc_self hs) ▸
      (hv s (Set.Ico_subset_Icc_self hs))).hasDerivWithinAt) t (Set.right_mem_Icc.mpr ht)).trans hv0
  exact ⟨hv'_zero t (Set.right_mem_Icc.mpr ht), by rw [hvt, Matrix.mulVec_zero], hvt⟩

/-- Concrete multi-block wave energy balance on a conforming `MultiBlockGrid` whose boundary faces
are partitioned into Dirichlet (`0`), Neumann (`1`), and absorbing (`2`) segments. -/
theorem MultiBlockGrid.wave_hasDerivAt_energy {K N Nhat R r : ℕ}
    {G : MultiBlockGrid K N Nhat R} (hG : IsConformingMultiBlock G)
    (bc : (Fin K × BlockFace) → Fin 3) {c : ℝ} {L : Matrix (Fin r) (Fin Nhat) ℝ}
    (hL : Function.Injective Lᵀ.mulVec)
    (hker₁ : ∀ w, L *ᵥ w = 0 → subsetBdryExtract G (G.boundaryFaces.filter (bc · = 0)) *ᵥ w = 0)
    (hker₂ : ∀ w, L *ᵥ w = 0 →
      subsetBdryNormalDeriv G (G.boundaryFaces.filter (bc · = 1)) *ᵥ w = 0)
    {v v' : ℝ → (Fin Nhat → ℝ)} {t : ℝ} (hv : HasDerivAt v (v' t) t)
    (hv' : HasDerivAt v'
      (semiDiscreteWaveA c G.reducedVolumeNorm (sbpProjection G.reducedVolumeNorm L)
          G.reducedLaplacian (subsetBdryExtract G (G.boundaryFaces.filter (bc · = 2)))
          (subsetBdryNormalDeriv G (G.boundaryFaces.filter (bc · = 2)))
          (subsetBdryNorm G (G.boundaryFaces.filter (bc · = 2))) *ᵥ v t +
        semiDiscreteWaveB c G.reducedVolumeNorm (sbpProjection G.reducedVolumeNorm L)
          (subsetBdryExtract G (G.boundaryFaces.filter (bc · = 2)))
          (subsetBdryNorm G (G.boundaryFaces.filter (bc · = 2))) *ᵥ v' t) t) :
    HasDerivAt (fun s ↦ semiDiscreteWaveEnergy c G.reducedVolumeNorm
        (sbpProjection G.reducedVolumeNorm L) G.E G.volumeNormPlus G.physDxPlus G.physDyPlus
        (v s) (v' s))
      (-2 * c * ((subsetBdryExtract G (G.boundaryFaces.filter (bc · = 2)) *ᵥ
            (sbpProjection G.reducedVolumeNorm L *ᵥ v' t)) ⬝ᵥ
          (subsetBdryNorm G (G.boundaryFaces.filter (bc · = 2)) *ᵥ
            (subsetBdryExtract G (G.boundaryFaces.filter (bc · = 2)) *ᵥ
              (sbpProjection G.reducedVolumeNorm L *ᵥ v' t))))) t := by
  refine semiDiscreteWave_hasDerivAt_energy
    (e₁ := subsetBdryExtract G (G.boundaryFaces.filter (bc · = 0)))
    (d₁ := subsetBdryNormalDeriv G (G.boundaryFaces.filter (bc · = 0)))
    (H₁ := subsetBdryNorm G (G.boundaryFaces.filter (bc · = 0)))
    (e₂ := subsetBdryExtract G (G.boundaryFaces.filter (bc · = 1)))
    (d₂ := subsetBdryNormalDeriv G (G.boundaryFaces.filter (bc · = 1)))
    (H₂ := subsetBdryNorm G (G.boundaryFaces.filter (bc · = 1)))
    (G.reducedVolumeNorm_posDef hG) (isSymm_of_posDef (G.volumeNormPlus_posDef hG))
    hL hker₁ hker₂ ?_ hv hv'
  intro u w; rw [multiBlock_discrete_greens_first hG u w]; congr 1
  rw [subsetBdry_pairing_eq_sum, subsetBdry_pairing_eq_sum, subsetBdry_pairing_eq_sum]
  set F₀ := G.boundaryFaces.filter (bc · = 0); set F₁ := G.boundaryFaces.filter (bc · = 1)
  set F₂ := G.boundaryFaces.filter (bc · = 2)
  have hpart : G.boundaryFaces = F₀ ∪ (F₁ ∪ F₂) := by
    ext p; simp only [F₀, F₁, F₂, Finset.mem_union, Finset.mem_filter]; constructor
    · intro hp; have hbc : bc p = 0 ∨ bc p = 1 ∨ bc p = 2 := by
        obtain ⟨k, hk⟩ := bc p; have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      rcases hbc with h | h | h <;> simp [hp, h]
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hd01 : Disjoint F₀ (F₁ ∪ F₂) := Finset.disjoint_left.mpr fun p hp0 hp12 ↦ by
    simp only [F₀, F₁, F₂, Finset.mem_filter, Finset.mem_union] at hp0 hp12
    rcases hp12 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hd12 : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [F₁, F₂, Finset.mem_filter] at hp1 hp2; omega
  rw [hpart, Finset.sum_union hd01, Finset.sum_union hd12, ← add_assoc]

end WaveStability

/-! ### 3. Concrete Examples and Counterexamples -/

section Examples

/-- `weightedGram` is positive definite for distinct Dirichlet boundary rows on
`twoBlockCurvedGrid`. -/
theorem twoBlockCurved_dirichlet_weightedGram_posDef :
    (weightedGram twoBlockCurvedGrid.reducedVolumeNorm
      (rowSelectionMatrix (fun j : Fin 3 ↦ (⟨j.val, by omega⟩ : Fin 15)))).PosDef :=
  posDef_weightedGram twoBlockCurved_reducedVolumeNorm_posDef
    (injective_transpose_mulVec_of_rowInjective (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun _ _ ↦ rfl))

/-- Repeated-row constraint matrix `L ∈ ℝ^{2 × 3}` selecting column `0` twice. -/
@[expose] def repeatedRowConstraint : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

theorem repeatedRowConstraint_def :
    repeatedRowConstraint = Matrix.of fun (_ : Fin 2) (j : Fin 3) ↦ if j = 0 then 1 else 0 := rfl

/-- `repeatedRowConstraint` fails full row rank (`¬ Function.Injective Lᵀ.mulVec`). -/
theorem not_injective_transpose_mulVec_repeatedRow :
    ¬ Function.Injective repeatedRowConstraintᵀ.mulVec := fun hinj ↦ by
  have hz : repeatedRowConstraintᵀ *ᵥ (fun i : Fin 2 ↦ if i = 0 then 1 else -1) =
      repeatedRowConstraintᵀ *ᵥ (0 : Fin 2 → ℝ) := by
    ext j; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, repeatedRowConstraint]
  exact (fun h ↦ by have h0 := congr_fun h 0; norm_num at h0) (hinj hz)

/-- `weightedGram H repeatedRowConstraint` is singular for every `H`. -/
theorem det_weightedGram_repeatedRow_eq_zero (H : Matrix (Fin 3) (Fin 3) ℝ) :
    (weightedGram H repeatedRowConstraint).det = 0 := by
  rw [Matrix.det_fin_two]; have h01 : ∀ k : Fin 2, weightedGram H repeatedRowConstraint 0 k =
      weightedGram H repeatedRowConstraint 1 k := fun k ↦ by
    simp only [weightedGram_apply, Matrix.mul_apply, repeatedRowConstraint, Matrix.of_apply]
  rw [h01 0, h01 1]; ring

end Examples

end PaperLib.NumericalAnalysis.SummationByParts
