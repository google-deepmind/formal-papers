module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.LocalLawSchur

/-!
# Uniform Weak Local Semicircle Law on the Spectral Net

This module constructs the two-dimensional `N⁻⁵`-net on `D = {|Re z| ≤ 2 N, η_min ≤ Im z ≤ η_max}`,
bounds the complement probability of the simultaneous self-normalized Schur event
`ProbabilityTheory.weakLocalLawEvent`, and applies `ProbabilityTheory.vertical_weak_local_law`
plus Lipschitz extension to obtain the uniform weak entrywise and averaged local semicircle law.
-/

open scoped Matrix BigOperators NNReal
open Matrix MeasureTheory ProbabilityTheory Set Complex TauCeti.Probability

namespace ProbabilityTheory

@[expose] public section

/-! ### 4. Two-dimensional `N⁻⁵`-net, union bound, and uniform weak local law -/

section WeakLocalLaw

/-- Real-axis grid coordinate `E_a = -2 N + a / N⁵` on `[-2 N, 2 N]`. -/
noncomputable def localLawGridRe (N : ℕ) (a : Fin (4 * N ^ 6 + 1)) : ℝ :=
  -2 * (N : ℝ) + (a.val : ℝ) / (N : ℝ) ^ 5

/-- Definitional expansion of `ProbabilityTheory.localLawGridRe`. -/
theorem localLawGridRe_def (N : ℕ) (a : Fin (4 * N ^ 6 + 1)) :
    localLawGridRe N a = -2 * (N : ℝ) + (a.val : ℝ) / (N : ℝ) ^ 5 := rfl

/-- Imaginary-axis grid height `η_b = max η_min (η_max - b / N⁵)` on `[η_min, η_max]`. -/
noncomputable def localLawGridIm (N : ℕ) (η_max η_min : ℝ)
    (b : Fin (⌈η_max * (N : ℝ) ^ 5⌉₊ + 1)) : ℝ :=
  max η_min (η_max - (b.val : ℝ) / (N : ℝ) ^ 5)

/-- Definitional expansion of `ProbabilityTheory.localLawGridIm`. -/
theorem localLawGridIm_def (N : ℕ) (η_max η_min : ℝ)
    (b : Fin (⌈η_max * (N : ℝ) ^ 5⌉₊ + 1)) :
    localLawGridIm N η_max η_min b = max η_min (η_max - (b.val : ℝ) / (N : ℝ) ^ 5) := rfl

/-- Spectral `N⁻⁵`-net point `z_{a,b} = E_a + i η_b`. -/
noncomputable def localLawGridPt (N : ℕ) (η_max η_min : ℝ)
    (a : Fin (4 * N ^ 6 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 5⌉₊ + 1)) : ℂ :=
  (localLawGridRe N a : ℂ) + (localLawGridIm N η_max η_min b : ℂ) * I

/-- Definitional expansion of `ProbabilityTheory.localLawGridPt`. -/
theorem localLawGridPt_def (N : ℕ) (η_max η_min : ℝ)
    (a : Fin (4 * N ^ 6 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 5⌉₊ + 1)) :
    localLawGridPt N η_max η_min a b =
      (localLawGridRe N a : ℂ) + (localLawGridIm N η_max η_min b : ℂ) * I := rfl

/-- Real part of `localLawGridPt`. -/
@[simp] theorem localLawGridPt_re (N : ℕ) (η_max η_min : ℝ)
    (a : Fin (4 * N ^ 6 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 5⌉₊ + 1)) :
    (localLawGridPt N η_max η_min a b).re = localLawGridRe N a := by
  simp [localLawGridPt_def]

/-- Imaginary part of `localLawGridPt`. -/
@[simp] theorem localLawGridPt_im (N : ℕ) (η_max η_min : ℝ)
    (a : Fin (4 * N ^ 6 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 5⌉₊ + 1)) :
    (localLawGridPt N η_max η_min a b).im = localLawGridIm N η_max η_min b := by
  simp [localLawGridPt_def]

/-- Every point `z` with `|z.re| ≤ 2 N` and `η_min ≤ z.im ≤ η_max` lies within distance `2 / N⁵`
of a grid point `z_{a,b}` with `z.im ≤ z_{a,b}.im`. -/
theorem exists_localLawGridPt_close {N : ℕ} (hN : 1 ≤ N) {η_max η_min : ℝ}
    (hη_pos : 0 < η_min) {z : ℂ}
    (hre : |z.re| ≤ 2 * (N : ℝ)) (him_lo : η_min ≤ z.im) (him_hi : z.im ≤ η_max) :
    ∃ (a : Fin (4 * N ^ 6 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 5⌉₊ + 1)),
      ‖z - localLawGridPt N η_max η_min a b‖ ≤ 2 / (N : ℝ) ^ 5 ∧
      z.im ≤ (localLawGridPt N η_max η_min a b).im := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN5_pos : (0 : ℝ) < (N : ℝ) ^ 5 := by positivity
  have hre_bounds := abs_le.mp hre
  let a_nat : ℕ := ⌊(z.re + 2 * (N : ℝ)) * (N : ℝ) ^ 5⌋₊
  have ha_le : a_nat ≤ 4 * N ^ 6 := by
    have h1 : (z.re + 2 * (N : ℝ)) * (N : ℝ) ^ 5 ≤ ((4 * N ^ 6 : ℕ) : ℝ) := by
      push_cast; nlinarith [hre_bounds.2]
    exact Nat.floor_le_of_le h1
  let a : Fin (4 * N ^ 6 + 1) := ⟨a_nat, Nat.lt_succ_of_le ha_le⟩
  have ha_diff : |z.re - localLawGridRe N a| ≤ 1 / (N : ℝ) ^ 5 := by
    have hnn : 0 ≤ (z.re + 2 * (N : ℝ)) * (N : ℝ) ^ 5 := by nlinarith [hre_bounds.1]
    have hlo : (a_nat : ℝ) ≤ (z.re + 2 * (N : ℝ)) * (N : ℝ) ^ 5 := Nat.floor_le hnn
    have hhi : (z.re + 2 * (N : ℝ)) * (N : ℝ) ^ 5 < (a_nat : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [localLawGridRe_def, abs_le]
    have hdiv1 : (a_nat : ℝ) / (N : ℝ) ^ 5 ≤ z.re + 2 * (N : ℝ) :=
      (div_le_iff₀ hN5_pos).mpr hlo
    have hdiv2 : z.re + 2 * (N : ℝ) < ((a_nat : ℝ) + 1) / (N : ℝ) ^ 5 :=
      (lt_div_iff₀ hN5_pos).mpr hhi
    have hsplit : ((a_nat : ℝ) + 1) / (N : ℝ) ^ 5 =
        (a_nat : ℝ) / (N : ℝ) ^ 5 + 1 / (N : ℝ) ^ 5 := by ring
    constructor <;> linarith
  let b_nat : ℕ := ⌊(η_max - z.im) * (N : ℝ) ^ 5⌋₊
  have hb_le : b_nat ≤ ⌈η_max * (N : ℝ) ^ 5⌉₊ := by
    have h1 : (η_max - z.im) * (N : ℝ) ^ 5 ≤ (⌈η_max * (N : ℝ) ^ 5⌉₊ : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith) hN5_pos.le).trans (Nat.le_ceil _)
    exact Nat.floor_le_of_le h1
  let b : Fin (⌈η_max * (N : ℝ) ^ 5⌉₊ + 1) := ⟨b_nat, Nat.lt_succ_of_le hb_le⟩
  have hb_lo : z.im ≤ localLawGridIm N η_max η_min b := by
    have hnn : 0 ≤ (η_max - z.im) * (N : ℝ) ^ 5 := by nlinarith
    have h1 : (b_nat : ℝ) / (N : ℝ) ^ 5 ≤ η_max - z.im :=
      (div_le_iff₀ hN5_pos).mpr (Nat.floor_le hnn)
    rw [localLawGridIm_def]
    exact (by linarith : z.im ≤ η_max - (b_nat : ℝ) / (N : ℝ) ^ 5).trans (le_max_right _ _)
  have hb_diff : |z.im - localLawGridIm N η_max η_min b| ≤ 1 / (N : ℝ) ^ 5 := by
    have hhi : (η_max - z.im) * (N : ℝ) ^ 5 < (b_nat : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiv2 : η_max - z.im < ((b_nat : ℝ) + 1) / (N : ℝ) ^ 5 :=
      (lt_div_iff₀ hN5_pos).mpr hhi
    have hsplit : ((b_nat : ℝ) + 1) / (N : ℝ) ^ 5 =
        (b_nat : ℝ) / (N : ℝ) ^ 5 + 1 / (N : ℝ) ^ 5 := by ring
    have hmax_eq : localLawGridIm N η_max η_min b = η_max - (b_nat : ℝ) / (N : ℝ) ^ 5 := by
      have hnn : 0 ≤ (η_max - z.im) * (N : ℝ) ^ 5 := by nlinarith
      have h1 : (b_nat : ℝ) / (N : ℝ) ^ 5 ≤ η_max - z.im :=
        (div_le_iff₀ hN5_pos).mpr (Nat.floor_le hnn)
      rw [localLawGridIm_def, max_eq_right (by linarith)]
    rw [abs_le, hmax_eq]
    constructor <;> linarith [hmax_eq ▸ hb_lo]
  refine ⟨a, b, ?_, by simpa [localLawGridPt_def] using hb_lo⟩
  have hnorm : ‖z - localLawGridPt N η_max η_min a b‖ ≤
      |(z - localLawGridPt N η_max η_min a b).re| +
        |(z - localLawGridPt N η_max η_min a b).im| := Complex.norm_le_abs_re_add_abs_im _
  have hre_eq : (z - localLawGridPt N η_max η_min a b).re = z.re - localLawGridRe N a := by
    simp [localLawGridPt_def]
  have him_eq : (z - localLawGridPt N η_max η_min a b).im =
      z.im - localLawGridIm N η_max η_min b := by
    simp [localLawGridPt_def]
  rw [hre_eq, him_eq] at hnorm
  have h2 : 1 / (N : ℝ) ^ 5 + 1 / (N : ℝ) ^ 5 = 2 / (N : ℝ) ^ 5 := by ring
  linarith

/-- Measurable high-probability event asserting the three self-normalized Schur bounds across all
`N⁻⁵`-net grid points `z_{a,b}`. -/
def weakLocalLawEvent (N : ℕ) (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (K : ℝ≥0) (η_max η_min L : ℝ) : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :=
  {x | (∀ i : Fin N, |x (upperIdx i i)| < Real.sqrt L * Real.sqrt (K : ℝ)) ∧
    ∀ (a : Fin (4 * N ^ 6 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 5⌉₊ + 1)),
      let z := localLawGridPt N η_max η_min a b
      (∀ (i : Fin N) (j : {u : Fin N // u ≠ i}),
        ‖∑ u : {u // u ≠ i},
          (((symMatrixOfUpper x).submatrix (↑) (↑) :
            Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹ j u *
            symMatrixOfUpper x u.val i‖ <
          Real.sqrt L * Real.sqrt ((K : ℝ) * minorImDiag x z i j)) ∧
      (∀ i : Fin N,
        ‖star (fun u : {u // u ≠ i} ↦ symMatrixOfUpper x u.val i) ⬝ᵥ
            ((((symMatrixOfUpper x).submatrix (↑) (↑) :
              Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
              fun u : {u // u ≠ i} ↦ symMatrixOfUpper x u.val i) -
          ∑ j : {u // u ≠ i}, ((∫ r, r ^ 2 ∂(ν (upperIdx i j.val)) : ℝ) : ℂ) *
            (((symMatrixOfUpper x).submatrix (↑) (↑) :
              Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹ j j‖ <
          L * (K : ℝ) * Real.sqrt (minorImTrace x z i))}

/-- Definitional expansion of `ProbabilityTheory.weakLocalLawEvent`. -/
theorem weakLocalLawEvent_def (N : ℕ) (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (K : ℝ≥0) (η_max η_min L : ℝ) :
    weakLocalLawEvent N ν K η_max η_min L =
      {x | (∀ i : Fin N, |x (upperIdx i i)| < Real.sqrt L * Real.sqrt (K : ℝ)) ∧
        ∀ (a : Fin (4 * N ^ 6 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 5⌉₊ + 1)),
          let z := localLawGridPt N η_max η_min a b
          (∀ (i : Fin N) (j : {u : Fin N // u ≠ i}),
            ‖∑ u : {u // u ≠ i},
              (((symMatrixOfUpper x).submatrix (↑) (↑) :
                Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹ j u *
                symMatrixOfUpper x u.val i‖ <
              Real.sqrt L * Real.sqrt ((K : ℝ) * minorImDiag x z i j)) ∧
          (∀ i : Fin N,
            ‖star (fun u : {u // u ≠ i} ↦ symMatrixOfUpper x u.val i) ⬝ᵥ
                ((((symMatrixOfUpper x).submatrix (↑) (↑) :
                  Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
                  fun u : {u // u ≠ i} ↦ symMatrixOfUpper x u.val i) -
              ∑ j : {u // u ≠ i}, ((∫ r, r ^ 2 ∂(ν (upperIdx i j.val)) : ℝ) : ℂ) *
                (((symMatrixOfUpper x).submatrix (↑) (↑) :
                  Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹ j j‖ <
              L * (K : ℝ) * Real.sqrt (minorImTrace x z i))} := rfl

/-- `weakLocalLawEvent` is measurable whenever `0 < η_min`. -/
theorem measurableSet_weakLocalLawEvent {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (K : ℝ≥0) {η_max η_min L : ℝ} (hη_pos : 0 < η_min) :
    MeasurableSet (weakLocalLawEvent N ν K η_max η_min L) := by
  have hz_pos (a : Fin (4 * N ^ 6 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 5⌉₊ + 1)) :
      0 < (localLawGridPt N η_max η_min a b).im := by
    simp only [localLawGridPt_def, localLawGridIm_def, add_im, ofReal_im, mul_im, ofReal_re,
      I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
    exact lt_of_lt_of_le hη_pos (le_max_left _ _)
  rw [weakLocalLawEvent_def]
  have h1 : MeasurableSet
      {x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ |
        ∀ i : Fin N, |x (upperIdx i i)| < Real.sqrt L * Real.sqrt (K : ℝ)} := by
    rw [show {x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ |
        ∀ i : Fin N, |x (upperIdx i i)| < Real.sqrt L * Real.sqrt (K : ℝ)} =
        ⋂ i : Fin N, {x | |x (upperIdx i i)| < Real.sqrt L * Real.sqrt (K : ℝ)} by ext x; simp]
    refine MeasurableSet.iInter fun i ↦ (isOpen_lt ?_ continuous_const).measurableSet
    exact (continuous_apply (upperIdx i i)).abs
  have h2 : MeasurableSet
      {x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ |
        ∀ (a : Fin (4 * N ^ 6 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 5⌉₊ + 1)),
          let z := localLawGridPt N η_max η_min a b
          (∀ (i : Fin N) (j : {u : Fin N // u ≠ i}),
            ‖∑ u : {u // u ≠ i},
              (((symMatrixOfUpper x).submatrix (↑) (↑) :
                Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹ j u *
                symMatrixOfUpper x u.val i‖ <
              Real.sqrt L * Real.sqrt ((K : ℝ) * minorImDiag x z i j)) ∧
          (∀ i : Fin N,
            ‖star (fun u : {u // u ≠ i} ↦ symMatrixOfUpper x u.val i) ⬝ᵥ
                ((((symMatrixOfUpper x).submatrix (↑) (↑) :
                  Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
                  fun u : {u // u ≠ i} ↦ symMatrixOfUpper x u.val i) -
              ∑ j : {u // u ≠ i}, ((∫ r, r ^ 2 ∂(ν (upperIdx i j.val)) : ℝ) : ℂ) *
                (((symMatrixOfUpper x).submatrix (↑) (↑) :
                  Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹ j j‖ <
              L * (K : ℝ) * Real.sqrt (minorImTrace x z i))} := by
    have heq : {x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ |
        ∀ (a : Fin (4 * N ^ 6 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 5⌉₊ + 1)),
          let z := localLawGridPt N η_max η_min a b
          (∀ (i : Fin N) (j : {u : Fin N // u ≠ i}),
            ‖∑ u : {u // u ≠ i},
              (((symMatrixOfUpper x).submatrix (↑) (↑) :
                Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹ j u *
                symMatrixOfUpper x u.val i‖ <
              Real.sqrt L * Real.sqrt ((K : ℝ) * minorImDiag x z i j)) ∧
          (∀ i : Fin N,
            ‖star (fun u : {u // u ≠ i} ↦ symMatrixOfUpper x u.val i) ⬝ᵥ
                ((((symMatrixOfUpper x).submatrix (↑) (↑) :
                  Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
                  fun u : {u // u ≠ i} ↦ symMatrixOfUpper x u.val i) -
              ∑ j : {u // u ≠ i}, ((∫ r, r ^ 2 ∂(ν (upperIdx i j.val)) : ℝ) : ℂ) *
                (((symMatrixOfUpper x).submatrix (↑) (↑) :
                  Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹ j j‖ <
              L * (K : ℝ) * Real.sqrt (minorImTrace x z i))} =
        ⋂ (a : Fin (4 * N ^ 6 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 5⌉₊ + 1)),
          (⋂ (i : Fin N) (j : {u : Fin N // u ≠ i}),
            {x | ‖∑ u : {u // u ≠ i},
              (((symMatrixOfUpper x).submatrix (↑) (↑) :
                Matrix {u // u ≠ i} {u // u ≠ i} ℂ) -
                localLawGridPt N η_max η_min a b • 1)⁻¹ j u *
                symMatrixOfUpper x u.val i‖ <
              Real.sqrt L * Real.sqrt
                ((K : ℝ) * minorImDiag x (localLawGridPt N η_max η_min a b) i j)}) ∩
          (⋂ i : Fin N,
            {x | ‖star (fun u : {u // u ≠ i} ↦ symMatrixOfUpper x u.val i) ⬝ᵥ
                ((((symMatrixOfUpper x).submatrix (↑) (↑) :
                  Matrix {u // u ≠ i} {u // u ≠ i} ℂ) -
                  localLawGridPt N η_max η_min a b • 1)⁻¹ *ᵥ
                  fun u : {u // u ≠ i} ↦ symMatrixOfUpper x u.val i) -
              ∑ j : {u // u ≠ i}, ((∫ r, r ^ 2 ∂(ν (upperIdx i j.val)) : ℝ) : ℂ) *
                (((symMatrixOfUpper x).submatrix (↑) (↑) :
                  Matrix {u // u ≠ i} {u // u ≠ i} ℂ) -
                  localLawGridPt N η_max η_min a b • 1)⁻¹ j j‖ <
              L * (K : ℝ) * Real.sqrt
                (minorImTrace x (localLawGridPt N η_max η_min a b) i)}) := by
      ext x; simp
    rw [heq]
    refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ MeasurableSet.inter ?_ ?_
    · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        (isOpen_lt ?_ ?_).measurableSet
      · have hcont : Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
            ∑ u : {u // u ≠ i},
              (((symMatrixOfUpper x).submatrix (↑) (↑) :
                Matrix {u // u ≠ i} {u // u ≠ i} ℂ) -
                localLawGridPt N η_max η_min a b • 1)⁻¹ j u *
                symMatrixOfUpper x u.val i := by
          have := continuous_minorResolvent_symMatrixOfUpper (N := N) (hz_pos a b) i
          fun_prop
        exact hcont.norm
      · exact continuous_const.mul
          ((continuous_const.mul (continuous_minorImDiag (hz_pos a b) i j)).sqrt)
    · refine MeasurableSet.iInter fun i ↦ (isOpen_lt ?_ ?_).measurableSet
      · have := continuous_minorResolvent_symMatrixOfUpper (N := N) (hz_pos a b) i
        have hc1 : Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
            ∑ u : {u // u ≠ i}, star (symMatrixOfUpper x u.val i) *
              ∑ v : {u // u ≠ i},
                (((symMatrixOfUpper x).submatrix (↑) (↑) :
                  Matrix {u // u ≠ i} {u // u ≠ i} ℂ) -
                  localLawGridPt N η_max η_min a b • 1)⁻¹ u v *
                  symMatrixOfUpper x v.val i := by fun_prop
        have hc2 : Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
            ∑ j : {u // u ≠ i}, ((∫ r, r ^ 2 ∂(ν (upperIdx i j.val)) : ℝ) : ℂ) *
              (((symMatrixOfUpper x).submatrix (↑) (↑) :
                Matrix {u // u ≠ i} {u // u ≠ i} ℂ) -
                localLawGridPt N η_max η_min a b • 1)⁻¹ j j := by fun_prop
        exact (hc1.sub hc2).norm
      · exact continuous_const.mul (continuous_minorImTrace (hz_pos a b) i).sqrt
  exact h1.inter h2

/-- **Union bound for `weakLocalLawEvent`**: for `2 ≤ N`, `0 < K`, `0 < η_min`, `1 ≤ η_max`,
and `64 ≤ L`, the complement has probability at most
`48 (η_max + 2) N¹³ exp(-L / 64)`. -/
theorem measureReal_weakLocalLawEvent_compl_le {N : ℕ} (hN : 2 ≤ N)
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hK : 0 < (K : ℝ)) (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    {η_max η_min L : ℝ} (hη_pos : 0 < η_min) (hη_max : 1 ≤ η_max) (hL : 64 ≤ L) :
    (Measure.pi ν).real (weakLocalLawEvent N ν K η_max η_min L)ᶜ ≤
      48 * (η_max + 2) * (N : ℝ) ^ 13 * Real.exp (-(L / 64)) := by
  have hN_ge1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL_nn : 0 ≤ L := by linarith
  have hz_pos (a : Fin (4 * N ^ 6 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 5⌉₊ + 1)) :
      0 < (localLawGridPt N η_max η_min a b).im := by
    simp only [localLawGridPt_def, localLawGridIm_def, add_im, ofReal_im, mul_im, ofReal_re,
      I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
    exact lt_of_lt_of_le hη_pos (le_max_left _ _)
  set M_E : ℕ := 4 * N ^ 6 + 1
  set M_η : ℕ := ⌈η_max * (N : ℝ) ^ 5⌉₊ + 1
  let E_diag : Fin N → Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) := fun i ↦
    {x | Real.sqrt L * Real.sqrt (K : ℝ) ≤ |x (upperIdx i i)|}
  let E_off : Fin M_E × Fin M_η × (i : Fin N) × {u : Fin N // u ≠ i} →
      Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) := fun ⟨a, b, i, j⟩ ↦
    {x | Real.sqrt L * Real.sqrt ((K : ℝ) * minorImDiag x (localLawGridPt N η_max η_min a b) i j) ≤
      ‖∑ u : {u // u ≠ i},
        (((symMatrixOfUpper x).submatrix (↑) (↑) :
          Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - localLawGridPt N η_max η_min a b • 1)⁻¹ j u *
          symMatrixOfUpper x u.val i‖}
  let E_quad : Fin M_E × Fin M_η × Fin N →
      Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) := fun ⟨a, b, i⟩ ↦
    {x | L * (K : ℝ) * Real.sqrt (minorImTrace x (localLawGridPt N η_max η_min a b) i) ≤
      ‖star (fun u : {u // u ≠ i} ↦ symMatrixOfUpper x u.val i) ⬝ᵥ
          ((((symMatrixOfUpper x).submatrix (↑) (↑) :
            Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - localLawGridPt N η_max η_min a b • 1)⁻¹ *ᵥ
            fun u : {u // u ≠ i} ↦ symMatrixOfUpper x u.val i) -
        ∑ j : {u // u ≠ i}, ((∫ r, r ^ 2 ∂(ν (upperIdx i j.val)) : ℝ) : ℂ) *
          (((symMatrixOfUpper x).submatrix (↑) (↑) :
            Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - localLawGridPt N η_max η_min a b • 1)⁻¹ j j‖}
  have hsub : (weakLocalLawEvent N ν K η_max η_min L)ᶜ ⊆
      (⋃ i, E_diag i) ∪ (⋃ p, E_off p) ∪ (⋃ q, E_quad q) := by
    intro x hx
    rw [Set.mem_compl_iff, weakLocalLawEvent_def, Set.mem_ofPred_eq] at hx
    push Not at hx
    by_cases h1 : ∀ i : Fin N, |x (upperIdx i i)| < Real.sqrt L * Real.sqrt (K : ℝ)
    · obtain ⟨a, b, hab⟩ := hx h1
      dsimp only at hab
      push Not at hab
      by_cases h2 : ∀ (i : Fin N) (j : {u : Fin N // u ≠ i}),
          ‖∑ u : {u // u ≠ i},
            (((symMatrixOfUpper x).submatrix (↑) (↑) :
              Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - localLawGridPt N η_max η_min a b • 1)⁻¹ j u *
              symMatrixOfUpper x u.val i‖ <
            Real.sqrt L * Real.sqrt
              ((K : ℝ) * minorImDiag x (localLawGridPt N η_max η_min a b) i j)
      · obtain ⟨i, hi⟩ := hab h2
        exact Or.inr (Set.mem_iUnion.mpr ⟨(a, b, i), hi⟩)
      · push Not at h2
        obtain ⟨i, j, hij⟩ := h2
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨a, b, i, j⟩, hij⟩))
    · push Not at h1
      obtain ⟨i, hi⟩ := h1
      exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩))
  have h_union : (Measure.pi ν).real (weakLocalLawEvent N ν K η_max η_min L)ᶜ ≤
      (∑ i : Fin N, (Measure.pi ν).real (E_diag i)) +
      (∑ p, (Measure.pi ν).real (E_off p)) +
      (∑ q, (Measure.pi ν).real (E_quad q)) := by
    have h1 := measureReal_mono (μ := Measure.pi ν) hsub (measure_ne_top _ _)
    have h2 := measureReal_union_le (μ := Measure.pi ν)
      ((⋃ i, E_diag i) ∪ (⋃ p, E_off p)) (⋃ q, E_quad q)
    have h3 := measureReal_union_le (μ := Measure.pi ν) (⋃ i, E_diag i) (⋃ p, E_off p)
    have hd := measureReal_iUnion_fintype_le (μ := Measure.pi ν) E_diag
    have ho := measureReal_iUnion_fintype_le (μ := Measure.pi ν) E_off
    have hq := measureReal_iUnion_fintype_le (μ := Measure.pi ν) E_quad
    linarith
  have hdiag_le (i : Fin N) : (Measure.pi ν).real (E_diag i) ≤ 4 * Real.exp (-(L / 64)) := by
    have h := measureReal_abs_eval_pi_ge_le ν (upperIdx i i) (hν (upperIdx i i))
      (t := Real.sqrt L * Real.sqrt (K : ℝ)) (by positivity)
    have hexp : -((Real.sqrt L * Real.sqrt (K : ℝ)) ^ 2 / (2 * (K : ℝ))) = -(L / 2) := by
      rw [mul_pow, Real.sq_sqrt hL_nn, Real.sq_sqrt hK.le]
      field_simp [hK.ne']
    have hmono : Real.exp (-(L / 2)) ≤ Real.exp (-(L / 64)) := Real.exp_le_exp.mpr (by linarith)
    calc (Measure.pi ν).real (E_diag i)
        ≤ 2 * Real.exp (-((Real.sqrt L * Real.sqrt (K : ℝ)) ^ 2 / (2 * (K : ℝ)))) := h
      _ = 2 * Real.exp (-(L / 2)) := by rw [hexp]
      _ ≤ 4 * Real.exp (-(L / 64)) := by linarith [Real.exp_pos (-(L / 64))]
  have hoff_le (p) : (Measure.pi ν).real (E_off p) ≤ 4 * Real.exp (-(L / 64)) := by
    rcases p with ⟨a, b, i, j⟩
    have h := measureReal_wignerOffDiagSum_selfNorm_ge_le ν hK hν (hz_pos a b) i j
      (Real.sqrt_nonneg L)
    rw [Real.sq_sqrt hL_nn] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
  have hquad_le (q) : (Measure.pi ν).real (E_quad q) ≤ 4 * Real.exp (-(L / 64)) := by
    rcases q with ⟨a, b, i⟩
    exact measureReal_wignerQuadForm_selfNorm_ge_le hN ν hK hν (hz_pos a b) i hL
  have hsum_diag : ∑ i : Fin N, (Measure.pi ν).real (E_diag i) ≤
      (N : ℝ) * (4 * Real.exp (-(L / 64))) := by
    calc ∑ i : Fin N, (Measure.pi ν).real (E_diag i)
        ≤ ∑ _i : Fin N, (4 * Real.exp (-(L / 64))) := Finset.sum_le_sum fun i _ ↦ hdiag_le i
      _ = (N : ℝ) * (4 * Real.exp (-(L / 64))) := by simp
  have hcard_off : (Fintype.card (Fin M_E × Fin M_η × (i : Fin N) × {u : Fin N // u ≠ i}) : ℝ) ≤
      (M_E : ℝ) * (M_η : ℝ) * (N : ℝ) ^ 2 := by
    have hsub_card (i : Fin N) : Fintype.card {u : Fin N // u ≠ i} ≤ N :=
      (Fintype.card_subtype_le (fun u : Fin N ↦ u ≠ i)).trans (by simp)
    have hsig : Fintype.card ((i : Fin N) × {u : Fin N // u ≠ i}) ≤ N * N := by
      rw [Fintype.card_sigma]
      calc ∑ i : Fin N, Fintype.card {u : Fin N // u ≠ i}
          ≤ ∑ _i : Fin N, N := Finset.sum_le_sum fun i _ ↦ hsub_card i
        _ = N * N := by simp
    have htot : Fintype.card (Fin M_E × Fin M_η × (i : Fin N) × {u : Fin N // u ≠ i}) ≤
        M_E * (M_η * (N * N)) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_left M_E (Nat.mul_le_mul_left M_η hsig)
    have hcast : (Fintype.card (Fin M_E × Fin M_η × (i : Fin N) × {u : Fin N // u ≠ i}) : ℝ) ≤
        ((M_E * (M_η * (N * N)) : ℕ) : ℝ) := by exact_mod_cast htot
    push_cast at hcast
    linarith [show (M_E : ℝ) * ((M_η : ℝ) * ((N : ℝ) * (N : ℝ))) =
      (M_E : ℝ) * (M_η : ℝ) * (N : ℝ) ^ 2 by ring]
  have hsum_off : ∑ p, (Measure.pi ν).real (E_off p) ≤
      (M_E : ℝ) * (M_η : ℝ) * (N : ℝ) ^ 2 * (4 * Real.exp (-(L / 64))) := by
    calc ∑ p, (Measure.pi ν).real (E_off p)
        ≤ ∑ _p : Fin M_E × Fin M_η × (i : Fin N) × {u : Fin N // u ≠ i},
            (4 * Real.exp (-(L / 64))) := Finset.sum_le_sum fun p _ ↦ hoff_le p
      _ = (Fintype.card (Fin M_E × Fin M_η × (i : Fin N) × {u : Fin N // u ≠ i}) : ℝ) *
            (4 * Real.exp (-(L / 64))) := by simp
      _ ≤ (M_E : ℝ) * (M_η : ℝ) * (N : ℝ) ^ 2 * (4 * Real.exp (-(L / 64))) :=
          mul_le_mul_of_nonneg_right hcard_off (by positivity)
  have hsum_quad : ∑ q, (Measure.pi ν).real (E_quad q) ≤
      (M_E : ℝ) * (M_η : ℝ) * (N : ℝ) * (4 * Real.exp (-(L / 64))) := by
    calc ∑ q, (Measure.pi ν).real (E_quad q)
        ≤ ∑ _q : Fin M_E × Fin M_η × Fin N, (4 * Real.exp (-(L / 64))) :=
          Finset.sum_le_sum fun q _ ↦ hquad_le q
      _ = (M_E : ℝ) * (M_η : ℝ) * (N : ℝ) * (4 * Real.exp (-(L / 64))) := by
          simp [Fintype.card_prod, mul_assoc]
  have hME_le : (M_E : ℝ) ≤ 5 * (N : ℝ) ^ 6 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    simp only [M_E]; push_cast; linarith
  have hMη_le : (M_η : ℝ) ≤ (η_max + 2) * (N : ℝ) ^ 5 := by
    have hceil : (⌈η_max * (N : ℝ) ^ 5⌉₊ : ℝ) < η_max * (N : ℝ) ^ 5 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hN5_ge : (1 : ℝ) ≤ (N : ℝ) ^ 5 := one_le_pow₀ (by linarith)
    simp only [M_η]; push_cast; nlinarith
  have hcount : ((N : ℝ) + (M_E : ℝ) * (M_η : ℝ) * (N : ℝ) ^ 2 +
      (M_E : ℝ) * (M_η : ℝ) * (N : ℝ)) * 4 ≤ 48 * (η_max + 2) * (N : ℝ) ^ 13 := by
    have hprod : (M_E : ℝ) * (M_η : ℝ) ≤ 5 * (η_max + 2) * (N : ℝ) ^ 11 := by
      calc (M_E : ℝ) * (M_η : ℝ)
          ≤ (5 * (N : ℝ) ^ 6) * ((η_max + 2) * (N : ℝ) ^ 5) :=
            mul_le_mul hME_le hMη_le (by positivity) (by positivity)
        _ = 5 * (η_max + 2) * (N : ℝ) ^ 11 := by ring
    have hN_le13 : (N : ℝ) ≤ (η_max + 2) * (N : ℝ) ^ 13 := by
      have h1 : (N : ℝ) ≤ (N : ℝ) ^ 13 := by
        calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (N : ℝ) ^ 13 := pow_le_pow_right₀ (by linarith) (by omega)
      nlinarith
    have hN_le2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hterm1 : (M_E : ℝ) * (M_η : ℝ) * (N : ℝ) ^ 2 ≤ 5 * (η_max + 2) * (N : ℝ) ^ 13 := by
      calc (M_E : ℝ) * (M_η : ℝ) * (N : ℝ) ^ 2
          ≤ (5 * (η_max + 2) * (N : ℝ) ^ 11) * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
        _ = 5 * (η_max + 2) * (N : ℝ) ^ 13 := by ring
    have hterm2 : (M_E : ℝ) * (M_η : ℝ) * (N : ℝ) ≤ 5 * (η_max + 2) * (N : ℝ) ^ 13 := by
      calc (M_E : ℝ) * (M_η : ℝ) * (N : ℝ)
          ≤ (M_E : ℝ) * (M_η : ℝ) * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hN_le2 (by positivity)
        _ ≤ 5 * (η_max + 2) * (N : ℝ) ^ 13 := hterm1
    linarith
  have hsum_eq : (N : ℝ) * (4 * Real.exp (-(L / 64))) +
      (M_E : ℝ) * (M_η : ℝ) * (N : ℝ) ^ 2 * (4 * Real.exp (-(L / 64))) +
      (M_E : ℝ) * (M_η : ℝ) * (N : ℝ) * (4 * Real.exp (-(L / 64))) =
      ((N : ℝ) + (M_E : ℝ) * (M_η : ℝ) * (N : ℝ) ^ 2 +
        (M_E : ℝ) * (M_η : ℝ) * (N : ℝ)) * 4 * Real.exp (-(L / 64)) := by ring
  calc (Measure.pi ν).real (weakLocalLawEvent N ν K η_max η_min L)ᶜ
      ≤ ((N : ℝ) + (M_E : ℝ) * (M_η : ℝ) * (N : ℝ) ^ 2 +
          (M_E : ℝ) * (M_η : ℝ) * (N : ℝ)) * 4 * Real.exp (-(L / 64)) := by linarith
    _ ≤ 48 * (η_max + 2) * (N : ℝ) ^ 13 * Real.exp (-(L / 64)) :=
        mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le

/-- **Uniform Weak Local Semicircle Law on `weakLocalLawEvent`**:
for every `x ∈ weakLocalLawEvent N ν K η_max η_min L` and every `z : ℂ` with `|z.re| ≤ 2 N`
and `η_min ≤ z.im ≤ η_max`, we obtain uniform entrywise and averaged bounds against `m_sc(z)`. -/
theorem weak_local_semicircle_law_on_event {N : ℕ} (hN : 2 ≤ N)
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    {K : ℝ≥0} {c₁ c₂ c₃ η_min L : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hN_ge : 2 * c₃ / c₁ + 4 ≤ (N : ℝ)) (hc₃_le : c₃ ≤ (N : ℝ))
    (hS_lo : ∀ i j : Fin N, i ≠ j →
      c₁ / (N : ℝ) ≤ ∫ r, r ^ 2 ∂(ν (upperIdx i j)))
    (hS_le : ∀ i j : Fin N, ∫ r, r ^ 2 ∂(ν (upperIdx i j)) ≤ c₂ / (N : ℝ))
    (hrow : ∀ i : Fin N,
      |∑ j : Fin N, (∫ r, r ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ))
    (hη_pos : 0 < η_min) (hη_le : η_min ≤ localLawEtaMax c₁ c₂)
    (hL_nn : 0 ≤ L) (hNB : 1 ≤ (N : ℝ) * (L * (K : ℝ)))
    (hBη : 4 * (L * (K : ℝ)) ≤ η_min)
    (hU_small : localLawDiagConst c₁ c₂ c₃ * ((N : ℝ) * (L * (K : ℝ))) /
        Real.sqrt ((N : ℝ) * η_min) ≤ localLawLambdaCap c₁ c₂ / 4)
    (hR_small : 5 * weakLocalLawRadius c₁ c₂ c₃ N (L * (K : ℝ)) η_min ≤
        localLawLambdaCap c₁ c₂ / 4)
    (hΔ_cap : 4 / ((N : ℝ) ^ 5 * η_min ^ 2) ≤ localLawLambdaCap c₁ c₂ / 2)
    (hΔ_rad : 4 / ((N : ℝ) ^ 5 * η_min ^ 2) ≤
        weakLocalLawRadius c₁ c₂ c₃ N (L * (K : ℝ)) (localLawEtaMax c₁ c₂))
    {x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ}
    (hx : x ∈ weakLocalLawEvent N ν K (localLawEtaMax c₁ c₂) η_min L)
    {z : ℂ} (hre : |z.re| ≤ 2 * (N : ℝ))
    (him_lo : η_min ≤ z.im) (him_hi : z.im ≤ localLawEtaMax c₁ c₂) :
    let A := symMatrixOfUpper x
    let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i
    let R := weakLocalLawRadius c₁ c₂ c₃ N (L * (K : ℝ)) z.im
    (∀ i : Fin N, ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
      localLawDiagConst c₁ c₂ c₃ * ((N : ℝ) * (L * (K : ℝ))) /
        Real.sqrt ((N : ℝ) * z.im) + 6 * R) ∧
    ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤ 6 * R ∧
    (∀ i j : Fin N, i ≠ j →
      ‖(A - z • 1)⁻¹ j i‖ ≤
        6 * Real.sqrt ((N : ℝ) * (L * (K : ℝ))) / Real.sqrt ((N : ℝ) * z.im) +
          2 / ((N : ℝ) ^ 5 * η_min ^ 2)) := by
  intro A mN R
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  set η_max := localLawEtaMax c₁ c₂
  set B : ℝ := L * (K : ℝ)
  set Δ : ℝ := ((N : ℝ) ^ 5)⁻¹
  have hB_nn : 0 ≤ B := mul_nonneg hL_nn K.coe_nonneg
  have hΔ_nn : 0 ≤ Δ := by positivity
  have hA : A.IsHermitian := isHermitian_symMatrixOfUpper x
  have hR_real : ∀ a b, (A a b).im = 0 := fun a b ↦ by
    simp [A, symMatrixOfUpper_apply_eq_upperIdx]
  let S : Fin N → Fin N → ℝ := fun i j ↦ ∫ r, r ^ 2 ∂(ν (upperIdx i j))
  have hS_sym : ∀ i j, S i j = S j i := fun i j ↦ by simp [S, upperIdx_comm i j]
  have hS_nn : ∀ i j, 0 ≤ S i j := fun i j ↦ integral_nonneg fun r ↦ sq_nonneg r
  obtain ⟨a, b, hdist, hzb_im_ge⟩ := exists_localLawGridPt_close hN1 hη_pos hre him_lo him_hi
  rw [weakLocalLawEvent_def] at hx
  obtain ⟨hx_diag, hx_grid⟩ := hx
  have hdiag_le (i : Fin N) : ‖A i i‖ ≤ Real.sqrt B := by
    have h1 := (hx_diag i).le
    rw [← Real.sqrt_mul hL_nn] at h1
    rw [show A i i = (x (upperIdx i i) : ℂ) from symMatrixOfUpper_apply_eq_upperIdx x i i,
      Complex.norm_real, Real.norm_eq_abs]
    simpa [B] using h1
  have hΔ_div_eq : 2 * Δ / η_min ^ 2 = 2 / ((N : ℝ) ^ 5 * η_min ^ 2) := by
    simp only [Δ]; field_simp [hN_pos.ne', hη_pos.ne']
  have h4_eq : 4 / ((N : ℝ) ^ 5 * η_min ^ 2) = 2 * (2 / ((N : ℝ) ^ 5 * η_min ^ 2)) := by ring
  have hΔ_cap' : 2 * Δ / η_min ^ 2 ≤ localLawLambdaCap c₁ c₂ / 2 := by
    rw [hΔ_div_eq]; linarith [show 0 ≤ 2 / ((N : ℝ) ^ 5 * η_min ^ 2) by positivity]
  have hΔ_rad' : 2 * Δ / η_min ^ 2 ≤ weakLocalLawRadius c₁ c₂ c₃ N B η_max := by
    rw [hΔ_div_eq]; linarith [show 0 ≤ 2 / ((N : ℝ) ^ 5 * η_min ^ 2) by positivity]
  have hgrid_eq (k : ℕ) (hk : k ≤ ⌈η_max * (N : ℝ) ^ 5⌉₊) :
      ((localLawGridRe N a : ℂ) +
        ((max η_min (η_max - (k : ℝ) * Δ) : ℝ) : ℂ) * I) =
        localLawGridPt N η_max η_min a ⟨k, Nat.lt_succ_of_le hk⟩ := by
    simp [localLawGridPt_def, localLawGridIm_def, Δ, div_eq_mul_inv]
  have hoff_k (k : ℕ) (hk : k ≤ ⌈η_max * (N : ℝ) ^ 5⌉₊) :
      let zk := (localLawGridRe N a : ℂ) +
        ((max η_min (η_max - (k : ℝ) * Δ) : ℝ) : ℂ) * I
      ∀ i : Fin N, ∀ j : {u : Fin N // u ≠ i},
        ‖∑ u : {u // u ≠ i},
            (((A.submatrix (↑) (↑) : Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - zk • 1)⁻¹) j u *
              A u.val i‖ ≤
          Real.sqrt B * Real.sqrt
            (((((A.submatrix (↑) (↑) : Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - zk • 1)⁻¹) j j).im /
              zk.im) := by
    intro zk i j
    have h1 := ((hx_grid a ⟨k, Nat.lt_succ_of_le hk⟩).1 i j).le
    rw [← hgrid_eq k hk] at h1
    have h2 : Real.sqrt L * Real.sqrt ((K : ℝ) * minorImDiag x zk i j) =
        Real.sqrt B * Real.sqrt (minorImDiag x zk i j) := by
      rw [← Real.sqrt_mul hL_nn, ← mul_assoc, Real.sqrt_mul hB_nn]
    rw [h2, minorImDiag_def] at h1
    exact h1
  have hquad_k (k : ℕ) (hk : k ≤ ⌈η_max * (N : ℝ) ^ 5⌉₊) :
      let zk := (localLawGridRe N a : ℂ) +
        ((max η_min (η_max - (k : ℝ) * Δ) : ℝ) : ℂ) * I
      ∀ i : Fin N,
        ‖star (fun u : {u // u ≠ i} ↦ A u.val i) ⬝ᵥ
              ((((A.submatrix (↑) (↑) : Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - zk • 1)⁻¹) *ᵥ
                fun u : {u // u ≠ i} ↦ A u.val i) -
            ∑ j : {u // u ≠ i}, (S i j.val : ℂ) *
              (((A.submatrix (↑) (↑) : Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - zk • 1)⁻¹) j j‖ ≤
          B * Real.sqrt
            (((((A.submatrix (↑) (↑) : Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - zk • 1)⁻¹).trace).im /
              zk.im) := by
    intro zk i
    have h1 := ((hx_grid a ⟨k, Nat.lt_succ_of_le hk⟩).2 i).le
    rw [← hgrid_eq k hk, minorImTrace_def] at h1
    exact h1
  have hvert := vertical_weak_local_law hN1 hA hR_real S hc₁ hc₂ hc₃ hN_ge hc₃_le hS_sym hS_nn
    hS_lo hS_le hrow (localLawGridRe N a) η_min Δ B hη_pos hη_le hΔ_nn hNB hBη
    hU_small hR_small hΔ_cap' hΔ_rad' ⌈η_max * (N : ℝ) ^ 5⌉₊ hdiag_le hoff_k hquad_k
    b.val (Nat.le_of_lt_succ b.isLt)
  set zb := localLawGridPt N η_max η_min a b
  have hzb_eq : (localLawGridRe N a : ℂ) +
      ((max η_min (η_max - (b.val : ℝ) * Δ) : ℝ) : ℂ) * I = zb :=
    hgrid_eq b.val (Nat.le_of_lt_succ b.isLt)
  have hzb_im : zb.im = max η_min (η_max - (b.val : ℝ) * Δ) := by
    rw [← hzb_eq]; simp
  have hz_pos : 0 < z.im := lt_of_lt_of_le hη_pos him_lo
  have hzb_pos : 0 < zb.im := lt_of_lt_of_le hz_pos hzb_im_ge
  have hzb_le_max : zb.im ≤ η_max := by
    rw [hzb_im]; exact max_le hη_le (by nlinarith)
  have hR_mono : weakLocalLawRadius c₁ c₂ c₃ N B zb.im ≤ R :=
    weakLocalLawRadius_antitone hc₁ hc₂ hc₃ hN1 hB_nn hz_pos hzb_im_ge
  have hR_ge_max : weakLocalLawRadius c₁ c₂ c₃ N B η_max ≤ R :=
    weakLocalLawRadius_antitone hc₁ hc₂ hc₃ hN1 hB_nn hz_pos him_hi
  have hCU_nn : 0 ≤ localLawDiagConst c₁ c₂ c₃ := by
    rw [localLawDiagConst_def, localLawErrorConst_def, localLawEtaMax_def]
    have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
    positivity
  have hU_mono : localLawDiagConst c₁ c₂ c₃ * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * zb.im) ≤
      localLawDiagConst c₁ c₂ c₃ * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hzb_im_ge hN_pos.le))
  have hlip_pt : ‖z - zb‖ / (z.im * zb.im) ≤ 2 / ((N : ℝ) ^ 5 * η_min ^ 2) := by
    have hprod : η_min ^ 2 ≤ z.im * zb.im := by
      rw [sq]; exact mul_le_mul him_lo (him_lo.trans hzb_im_ge) hη_pos.le hz_pos.le
    calc ‖z - zb‖ / (z.im * zb.im)
        ≤ (2 / (N : ℝ) ^ 5) / η_min ^ 2 :=
          div_le_div₀ (by positivity) hdist (sq_pos_of_pos hη_pos) hprod
      _ = 2 / ((N : ℝ) ^ 5 * η_min ^ 2) := by ring
  have hlip_rad : 4 / ((N : ℝ) ^ 5 * η_min ^ 2) ≤ R := hΔ_rad.trans hR_ge_max
  have htwo_lip : 2 * (2 / ((N : ℝ) ^ 5 * η_min ^ 2)) = 4 / ((N : ℝ) ^ 5 * η_min ^ 2) := by ring
  obtain ⟨hvert_diag, hvert_avg, _⟩ := hvert
  rw [hzb_eq, ← hzb_im] at hvert_diag hvert_avg
  have hdiag_final (i : Fin N) :
      ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        localLawDiagConst c₁ c₂ c₃ * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) + 6 * R := by
    have h1 := (bgg_norm_res_apply_sub_le hA hz_pos hzb_pos i i).trans hlip_pt
    have h2 := (bgg_norm_resTrans_semi_sub_le hz_pos hzb_pos).trans hlip_pt
    have hrew : (A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z =
        ((A - z • 1)⁻¹ i i - (A - zb • 1)⁻¹ i i) +
          ((A - zb • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) zb) -
          (resolventTransform (semicircleReal 0 1) z -
            resolventTransform (semicircleReal 0 1) zb) := by ring
    rw [hrew]
    exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (by linarith [hvert_diag i])
  have havg_final : ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤ 6 * R := by
    set mNb : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (A - zb • 1)⁻¹ i i
    have h1 : ‖mN - mNb‖ ≤ 2 / ((N : ℝ) ^ 5 * η_min ^ 2) :=
      (norm_resolvent_avg_sub_avg_le hN1 hA hz_pos hzb_pos).trans hlip_pt
    have h2 := (bgg_norm_resTrans_semi_sub_le hz_pos hzb_pos).trans hlip_pt
    have hrew : mN - resolventTransform (semicircleReal 0 1) z =
        (mN - mNb) + (mNb - resolventTransform (semicircleReal 0 1) zb) -
          (resolventTransform (semicircleReal 0 1) z -
            resolventTransform (semicircleReal 0 1) zb) := by ring
    rw [hrew]
    exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
  refine ⟨hdiag_final, havg_final, fun i j hij ↦ ?_⟩
  have hzb_diag_cap (u : Fin N) :
      ‖(A - zb • 1)⁻¹ u u - resolventTransform (semicircleReal 0 1) zb‖ ≤ 1 / 1000 := by
    have hU_b : localLawDiagConst c₁ c₂ c₃ * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * zb.im) ≤
        localLawLambdaCap c₁ c₂ / 4 :=
      (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (him_lo.trans hzb_im_ge) hN_pos.le))).trans
        hU_small
    have hR_b : 5 * weakLocalLawRadius c₁ c₂ c₃ N B zb.im ≤ localLawLambdaCap c₁ c₂ / 4 := by
      have := weakLocalLawRadius_antitone hc₁ hc₂ hc₃ hN1 hB_nn hη_pos (him_lo.trans hzb_im_ge)
      linarith
    have hcap_le : localLawLambdaCap c₁ c₂ ≤ 1 / 1000 := min_le_left _ _
    linarith [hvert_diag u]
  have hm_le : ‖resolventTransform (semicircleReal 0 1) zb‖ ≤ 1 :=
    norm_resolventTransform_semicircleReal_zero_one_le_one hzb_pos
  have hGii_b : ‖(A - zb • 1)⁻¹ i i‖ ≤ 2 := by
    have h1 := norm_sub_norm_le ((A - zb • 1)⁻¹ i i) (resolventTransform (semicircleReal 0 1) zb)
    linarith [hzb_diag_cap i]
  have hGjj_im_b : ((A - zb • 1)⁻¹ j j).im ≤ 2 := by
    have hGjj : ‖(A - zb • 1)⁻¹ j j‖ ≤ 2 := by
      have h1 := norm_sub_norm_le ((A - zb • 1)⁻¹ j j) (resolventTransform (semicircleReal 0 1) zb)
      linarith [hzb_diag_cap j]
    exact (le_abs_self _).trans ((abs_im_le_norm _).trans hGjj)
  have hoff_zb := norm_resolvent_offDiag_le_of_schur hN1 hA hR_real hzb_pos hB_nn
    (hBη.trans (him_lo.trans hzb_im_ge)) hij.symm hGii_b
    (by
      have h := hoff_k b.val (Nat.le_of_lt_succ b.isLt) i ⟨j, hij.symm⟩
      simpa only [hzb_eq] using h)
  have hoff_zb_num : ‖(A - zb • 1)⁻¹ j i‖ ≤
      6 * Real.sqrt ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) := by
    have hsqrt2 : Real.sqrt (((A - zb • 1)⁻¹ j j).im / ((N : ℝ) * zb.im)) ≤
        2 / Real.sqrt ((N : ℝ) * z.im) := by
      have him_nn : 0 ≤ ((A - zb • 1)⁻¹ j j).im :=
        (hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hzb_pos) j).le
      calc Real.sqrt (((A - zb • 1)⁻¹ j j).im / ((N : ℝ) * zb.im))
          ≤ Real.sqrt (4 / ((N : ℝ) * z.im)) := by
            refine Real.sqrt_le_sqrt ?_
            exact div_le_div₀ (by norm_num) (by linarith) (by positivity)
              (mul_le_mul_of_nonneg_left hzb_im_ge hN_pos.le)
        _ = 2 / Real.sqrt ((N : ℝ) * z.im) := by
            rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    calc ‖(A - zb • 1)⁻¹ j i‖
        ≤ 3 * Real.sqrt ((N : ℝ) * B) *
            Real.sqrt (((A - zb • 1)⁻¹ j j).im / ((N : ℝ) * zb.im)) := hoff_zb
      _ ≤ 3 * Real.sqrt ((N : ℝ) * B) * (2 / Real.sqrt ((N : ℝ) * z.im)) :=
          mul_le_mul_of_nonneg_left hsqrt2 (by positivity)
      _ = 6 * Real.sqrt ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) := by ring
  have hlip_ji := (bgg_norm_res_apply_sub_le hA hz_pos hzb_pos j i).trans hlip_pt
  have hrew : (A - z • 1)⁻¹ j i = ((A - z • 1)⁻¹ j i - (A - zb • 1)⁻¹ j i) +
      (A - zb • 1)⁻¹ j i := by ring
  rw [hrew]
  exact (norm_add_le _ _).trans (by linarith)

end WeakLocalLaw

end

end ProbabilityTheory
