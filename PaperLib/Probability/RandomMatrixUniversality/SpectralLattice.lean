module

public import PaperLib.Probability.RandomMatrixUniversality.FluctuationAveraging
public import PaperLib.Probability.RandomMatrixUniversality.SemicircleStability

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.Matrix.Resolvent.Stability

/-!
# Spectral Lattice and Deterministic Schur Helpers

Product-space Wigner hypotheses (`WignerProdHyp`), spectral-parameter resolvent Lipschitz bounds,
the finite spectral lattice `gridPt` covering `[-E₀, E₀] × [N^(-1+ε), max η₀ 4]` at resolution
`N^(-5)`, and deterministic Schur perturbation inequalities shared by the weak and strong local
semicircle laws.
-/

@[expose] public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Moment bounds, product-space Wigner hypotheses, and resolvent Lipschitz estimates -/

section SetupAndGrid

/-- Explicit `2k`-th moment constant `B * Γ(2k / ϑ + 1)` from subexponential entry tails. -/
def momentBound (ϑ B : ℝ) (k : ℕ) : ℝ :=
  B * Real.Gamma (((2 * k : ℕ) : ℝ) / ϑ + 1)

/-- Definitional expansion of `ProbabilityTheory.momentBound`. -/
@[simp] theorem momentBound_def (ϑ B : ℝ) (k : ℕ) :
    momentBound ϑ B k = B * Real.Gamma (((2 * k : ℕ) : ℝ) / ϑ + 1) := rfl

theorem momentBound_nonneg {ϑ B : ℝ} (hϑ : 0 < ϑ) (hB : 0 < B) (k : ℕ) :
    0 ≤ momentBound ϑ B k := by
  rw [momentBound_def]
  exact mul_nonneg hB.le (Real.Gamma_pos_of_pos (by positivity)).le

/-- Product-space Wigner ensemble hypotheses on `Measure.pi μ` for dimension `N`. -/
structure WignerProdHyp (N : ℕ) (c₁ c₂ c₃ ϑ B : ℝ) (μ : UpperIdx N → Measure ℂ) : Prop where
  /-- Lower flatness constant is strictly positive. -/
  hc₁ : 0 < c₁
  /-- Lower flatness constant does not exceed the upper flatness constant. -/
  hc₁₂ : c₁ ≤ c₂
  /-- Row-sum variance defect constant is nonnegative. -/
  hc₃ : 0 ≤ c₃
  /-- Subexponential tail exponent is strictly positive. -/
  hϑ : 0 < ϑ
  /-- Subexponential tail prefactor is strictly positive. -/
  hB : 0 < B
  /-- Every upper-triangular marginal is centered. -/
  hmean : ∀ q, ∫ w : ℂ, w ∂μ q = 0
  /-- Every upper-triangular marginal has finite `L^k` moments of all orders `k`. -/
  hlp : ∀ q (k : ℕ), MemLp (id : ℂ → ℂ) (k : ℝ≥0∞) (μ q)
  /-- Uniform `2k`-th moment decay `M_k * N^(-k)` for all `k`. -/
  hmom : ∀ q (k : ℕ), ∫ w : ℂ, ‖w‖ ^ (2 * k) ∂μ q ≤ momentBound ϑ B k * (N : ℝ)⁻¹ ^ k
  /-- Off-diagonal variance lower bound `c₁ / N ≤ S i j`. -/
  hSlo : ∀ i j : Fin N, i ≠ j → c₁ / N ≤ ∫ w : ℂ, ‖w‖ ^ 2 ∂μ (upperPair i j)
  /-- Entrywise variance upper bound `S i j ≤ c₂ / N`. -/
  hShi : ∀ i j : Fin N, ∫ w : ℂ, ‖w‖ ^ 2 ∂μ (upperPair i j) ≤ c₂ / N
  /-- Row-sum variance defect bound `|∑ j, S i j - 1| ≤ c₃ / N`. -/
  hSrow : ∀ i : Fin N, |∑ j : Fin N, (∫ w : ℂ, ‖w‖ ^ 2 ∂μ (upperPair i j)) - 1| ≤ c₃ / N

open scoped Matrix.Norms.L2Operator in
/-- Entrywise spectral-parameter Lipschitz bound for Hermitian resolvents. -/
theorem norm_inv_sub_smul_one_apply_sub_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (i j : Fin N) :
    ‖(A - z • 1)⁻¹ i j - (A - w • 1)⁻¹ i j‖ ≤ ‖z - w‖ / (z.im * w.im) := by
  have hop := hA.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_parameter
    (z := z) (w := w) (by simpa using hz.ne') (by simpa using hw.ne')
  have hop' : ‖(A - z • 1)⁻¹ - (A - w • 1)⁻¹‖ ≤ z.im⁻¹ * ‖z - w‖ * w.im⁻¹ := by
    simpa [abs_of_pos hz, abs_of_pos hw] using hop
  have hent : ‖((A - z • 1)⁻¹ - (A - w • 1)⁻¹) i j‖ ≤ ‖(A - z • 1)⁻¹ - (A - w • 1)⁻¹‖ :=
    Matrix.norm_apply_le_l2_opNorm _ i j
  rw [Matrix.sub_apply] at hent
  exact hent.trans (hop'.trans_eq (by field_simp [hz.ne', hw.ne']))

/-- Normalized-trace spectral-parameter Lipschitz bound for Hermitian resolvents. -/
theorem norm_avg_inv_sub_smul_one_sub_le {N : ℕ} [NeZero N] {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i -
        (N : ℂ)⁻¹ * ∑ i : Fin N, (A - w • 1)⁻¹ i i‖ ≤ ‖z - w‖ / (z.im * w.im) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, ((A - z • 1)⁻¹ i i - (A - w • 1)⁻¹ i i)‖
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(A - z • 1)⁻¹ i i - (A - w • 1)⁻¹ i i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (‖z - w‖ / (z.im * w.im)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ norm_inv_sub_smul_one_apply_sub_le hA hz hw i i)
          (inv_nonneg.mpr hNpos.le)
    _ = ‖z - w‖ / (z.im * w.im) := by simp [hNpos.ne']

/-- Number of horizontal intervals in the `N^(-5)` spectral lattice on `[-E₀, E₀]`. -/
def gridKE (N : ℕ) (E₀ : ℝ) : ℕ :=
  Nat.ceil (2 * E₀ * (N : ℝ) ^ 5) + 1

/-- Definitional expansion of `ProbabilityTheory.gridKE`. -/
theorem gridKE_def (N : ℕ) (E₀ : ℝ) : gridKE N E₀ = Nat.ceil (2 * E₀ * (N : ℝ) ^ 5) + 1 := rfl

/-- Number of vertical intervals in the `N^(-5)` spectral lattice on `[N^(-1+ε), max η₀ 4]`. -/
def gridKEta (N : ℕ) (η₀ : ℝ) : ℕ :=
  Nat.ceil (max η₀ 4 * (N : ℝ) ^ 5) + 1

/-- Definitional expansion of `ProbabilityTheory.gridKEta`. -/
theorem gridKEta_def (N : ℕ) (η₀ : ℝ) :
    gridKEta N η₀ = Nat.ceil (max η₀ 4 * (N : ℝ) ^ 5) + 1 := rfl

/-- Real-part coordinate of the `a`-th horizontal grid line in `[-E₀, E₀]`. -/
def gridE (N : ℕ) (E₀ : ℝ) (a : Fin (gridKE N E₀ + 1)) : ℝ :=
  -E₀ + (a.val : ℝ) * (2 * E₀ / (gridKE N E₀ : ℝ))

/-- Definitional expansion of `ProbabilityTheory.gridE`. -/
theorem gridE_def (N : ℕ) (E₀ : ℝ) (a : Fin (gridKE N E₀ + 1)) :
    gridE N E₀ a = -E₀ + (a.val : ℝ) * (2 * E₀ / (gridKE N E₀ : ℝ)) := rfl

/-- Descending imaginary-part coordinate of the `b`-th vertical grid level. -/
def gridEta (N : ℕ) (ε η₀ : ℝ) (b : Fin (gridKEta N η₀ + 1)) : ℝ :=
  max η₀ 4 - (b.val : ℝ) * ((max η₀ 4 - (N : ℝ) ^ (-(1 : ℝ) + ε)) / (gridKEta N η₀ : ℝ))

/-- Definitional expansion of `ProbabilityTheory.gridEta`. -/
theorem gridEta_def (N : ℕ) (ε η₀ : ℝ) (b : Fin (gridKEta N η₀ + 1)) :
    gridEta N ε η₀ b =
      max η₀ 4 - (b.val : ℝ) * ((max η₀ 4 - (N : ℝ) ^ (-(1 : ℝ) + ε)) / (gridKEta N η₀ : ℝ)) := rfl

/-- Spectral lattice point `gridE N E₀ a + i * gridEta N ε η₀ b`. -/
def gridPt (N : ℕ) (ε E₀ η₀ : ℝ) (a : Fin (gridKE N E₀ + 1))
    (b : Fin (gridKEta N η₀ + 1)) : ℂ :=
  (gridE N E₀ a : ℂ) + (gridEta N ε η₀ b : ℂ) * Complex.I

/-- Definitional expansion of `ProbabilityTheory.gridPt`. -/
theorem gridPt_def (N : ℕ) (ε E₀ η₀ : ℝ) (a : Fin (gridKE N E₀ + 1))
    (b : Fin (gridKEta N η₀ + 1)) :
    gridPt N ε E₀ η₀ a b = (gridE N E₀ a : ℂ) + (gridEta N ε η₀ b : ℂ) * Complex.I := rfl

@[simp] theorem gridPt_re (N : ℕ) (ε E₀ η₀ : ℝ) (a : Fin (gridKE N E₀ + 1))
    (b : Fin (gridKEta N η₀ + 1)) : (gridPt N ε E₀ η₀ a b).re = gridE N E₀ a := by
  simp [gridPt_def]

@[simp] theorem gridPt_im (N : ℕ) (ε E₀ η₀ : ℝ) (a : Fin (gridKE N E₀ + 1))
    (b : Fin (gridKEta N η₀ + 1)) : (gridPt N ε E₀ η₀ a b).im = gridEta N ε η₀ b := by
  simp [gridPt_def]

@[simp] theorem gridEta_zero (N : ℕ) (ε η₀ : ℝ) : gridEta N ε η₀ 0 = max η₀ 4 := by
  simp [gridEta_def]

theorem abs_gridE_le {N : ℕ} {E₀ : ℝ} (hE₀ : 0 < E₀) (a : Fin (gridKE N E₀ + 1)) :
    |gridE N E₀ a| ≤ E₀ := by
  rw [gridE_def]
  have hKpos : (0 : ℝ) < (gridKE N E₀ : ℝ) := by rw [gridKE_def]; positivity
  have ha_le : (a.val : ℝ) ≤ (gridKE N E₀ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp a.isLt
  have h0 : 0 ≤ (a.val : ℝ) * (2 * E₀ / (gridKE N E₀ : ℝ)) := by positivity
  have h1 : (a.val : ℝ) * (2 * E₀ / (gridKE N E₀ : ℝ)) ≤ 2 * E₀ := by
    calc (a.val : ℝ) * (2 * E₀ / (gridKE N E₀ : ℝ))
        ≤ (gridKE N E₀ : ℝ) * (2 * E₀ / (gridKE N E₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right ha_le (by positivity)
      _ = 2 * E₀ := mul_div_cancel₀ _ hKpos.ne'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem gridEta_bounds {N : ℕ} (hN : 1 ≤ N) {ε η₀ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (b : Fin (gridKEta N η₀ + 1)) :
    (N : ℝ) ^ (-(1 : ℝ) + ε) ≤ gridEta N ε η₀ b ∧ gridEta N ε η₀ b ≤ max η₀ 4 := by
  rw [gridEta_def]
  have hKpos : (0 : ℝ) < (gridKEta N η₀ : ℝ) := by rw [gridKEta_def]; positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hlo_le1 : (N : ℝ) ^ (-(1 : ℝ) + ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith [hε.2])
  have hdiff_nn : 0 ≤ max η₀ 4 - (N : ℝ) ^ (-(1 : ℝ) + ε) := by
    linarith [le_max_right η₀ 4]
  have hb_le : (b.val : ℝ) ≤ (gridKEta N η₀ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp b.isLt
  have hsub_le : (b.val : ℝ) * ((max η₀ 4 - (N : ℝ) ^ (-(1 : ℝ) + ε)) / (gridKEta N η₀ : ℝ)) ≤
      max η₀ 4 - (N : ℝ) ^ (-(1 : ℝ) + ε) := by
    calc (b.val : ℝ) * ((max η₀ 4 - (N : ℝ) ^ (-(1 : ℝ) + ε)) / (gridKEta N η₀ : ℝ))
        ≤ (gridKEta N η₀ : ℝ) * ((max η₀ 4 - (N : ℝ) ^ (-(1 : ℝ) + ε)) / (gridKEta N η₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hb_le (by positivity)
      _ = max η₀ 4 - (N : ℝ) ^ (-(1 : ℝ) + ε) := mul_div_cancel₀ _ hKpos.ne'
  exact ⟨by linarith, by linarith [show 0 ≤ (b.val : ℝ) *
    ((max η₀ 4 - (N : ℝ) ^ (-(1 : ℝ) + ε)) / (gridKEta N η₀ : ℝ)) by positivity]⟩

theorem gridEta_pos {N : ℕ} (hN : 1 ≤ N) {ε η₀ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (b : Fin (gridKEta N η₀ + 1)) : 0 < gridEta N ε η₀ b :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
    (gridEta_bounds hN hε b).1

theorem gridEta_antitone {N : ℕ} (hN : 1 ≤ N) {ε η₀ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (b : Fin (gridKEta N η₀)) :
    gridEta N ε η₀ b.succ ≤ gridEta N ε η₀ b.castSucc := by
  rw [gridEta_def, gridEta_def]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hlo_le1 : (N : ℝ) ^ (-(1 : ℝ) + ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith [hε.2])
  have hdiff_nn : 0 ≤ max η₀ 4 - (N : ℝ) ^ (-(1 : ℝ) + ε) := by linarith [le_max_right η₀ 4]
  have hstep_nn : 0 ≤ (max η₀ 4 - (N : ℝ) ^ (-(1 : ℝ) + ε)) / (gridKEta N η₀ : ℝ) := by
    have : (0 : ℝ) < (gridKEta N η₀ : ℝ) := by rw [gridKEta_def]; positivity
    positivity
  have hlt : (b.castSucc.val : ℝ) ≤ (b.succ.val : ℝ) := by simp
  nlinarith

theorem gridEta_step_le {N : ℕ} (hN : 1 ≤ N) {ε η₀ : ℝ}
    (b : Fin (gridKEta N η₀)) :
    gridEta N ε η₀ b.castSucc - gridEta N ε η₀ b.succ ≤ ((N : ℝ) ^ 5)⁻¹ := by
  rw [gridEta_def, gridEta_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hKpos : (0 : ℝ) < (gridKEta N η₀ : ℝ) := by rw [gridKEta_def]; positivity
  have hKge : max η₀ 4 * (N : ℝ) ^ 5 ≤ (gridKEta N η₀ : ℝ) := by
    rw [gridKEta_def, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (max η₀ 4 * (N : ℝ) ^ 5)]
  have hlo_pos : 0 < (N : ℝ) ^ (-(1 : ℝ) + ε) := Real.rpow_pos_of_pos hNpos _
  have hsucc : (b.succ.val : ℝ) - (b.castSucc.val : ℝ) = 1 := by simp
  have heq : (max η₀ 4 - (b.castSucc.val : ℝ) *
      ((max η₀ 4 - (N : ℝ) ^ (-(1 : ℝ) + ε)) / (gridKEta N η₀ : ℝ))) -
      (max η₀ 4 - (b.succ.val : ℝ) *
        ((max η₀ 4 - (N : ℝ) ^ (-(1 : ℝ) + ε)) / (gridKEta N η₀ : ℝ))) =
      (max η₀ 4 - (N : ℝ) ^ (-(1 : ℝ) + ε)) / (gridKEta N η₀ : ℝ) := by
    linear_combination hsucc * ((max η₀ 4 - (N : ℝ) ^ (-(1 : ℝ) + ε)) / (gridKEta N η₀ : ℝ))
  rw [heq]
  have hnum : max η₀ 4 - (N : ℝ) ^ (-(1 : ℝ) + ε) ≤ max η₀ 4 := by linarith
  calc (max η₀ 4 - (N : ℝ) ^ (-(1 : ℝ) + ε)) / (gridKEta N η₀ : ℝ)
      ≤ max η₀ 4 / (gridKEta N η₀ : ℝ) := div_le_div_of_nonneg_right hnum hKpos.le
    _ ≤ max η₀ 4 / (max η₀ 4 * (N : ℝ) ^ 5) :=
        div_le_div_of_nonneg_left (by linarith [le_max_right η₀ 4])
          (mul_pos (by linarith [le_max_right η₀ 4]) (pow_pos hNpos 5)) hKge
    _ = ((N : ℝ) ^ 5)⁻¹ := by
        have hηpos : (0 : ℝ) < max η₀ 4 := by linarith [le_max_right η₀ 4]
        field_simp [hηpos.ne', hNpos.ne']

/-- Vertical step Lipschitz ratio `‖z_{b+1} - z_b‖ / (Im z_{b+1} * Im z_b) ≤ N^(-3)`. -/
theorem gridPt_step_div_im_le {N : ℕ} (hN : 1 ≤ N) {E₀ η₀ ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀)) :
    ‖gridPt N ε E₀ η₀ a b.succ - gridPt N ε E₀ η₀ a b.castSucc‖ /
      ((gridPt N ε E₀ η₀ a b.succ).im * (gridPt N ε E₀ η₀ a b.castSucc).im) ≤
      ((N : ℝ) ^ 3)⁻¹ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hnum : ‖gridPt N ε E₀ η₀ a b.succ - gridPt N ε E₀ η₀ a b.castSucc‖ ≤ ((N : ℝ) ^ 5)⁻¹ := by
    rw [gridPt_def, gridPt_def]
    have hsub : ((gridE N E₀ a : ℂ) + (gridEta N ε η₀ b.succ : ℂ) * I) -
        ((gridE N E₀ a : ℂ) + (gridEta N ε η₀ b.castSucc : ℂ) * I) =
        (((gridEta N ε η₀ b.succ - gridEta N ε η₀ b.castSucc : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (gridEta_antitone hN hε b)), neg_sub]
    exact gridEta_step_le hN b
  have him_lo (c : Fin (gridKEta N η₀ + 1)) : (N : ℝ)⁻¹ ≤ (gridPt N ε E₀ η₀ a c).im := by
    rw [gridPt_im]
    calc (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) := (Real.rpow_neg_one _).symm
      _ ≤ (N : ℝ) ^ (-(1 : ℝ) + ε) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hε.1])
      _ ≤ gridEta N ε η₀ c := (gridEta_bounds hN hε c).1
  have hden : ((N : ℝ) ^ 2)⁻¹ ≤
      (gridPt N ε E₀ η₀ a b.succ).im * (gridPt N ε E₀ η₀ a b.castSucc).im := by
    rw [← inv_pow, sq]
    exact mul_le_mul (him_lo b.succ) (him_lo b.castSucc) (by positivity)
      (by rw [gridPt_im]; exact (gridEta_pos hN hε b.succ).le)
  calc ‖gridPt N ε E₀ η₀ a b.succ - gridPt N ε E₀ η₀ a b.castSucc‖ /
        ((gridPt N ε E₀ η₀ a b.succ).im * (gridPt N ε E₀ η₀ a b.castSucc).im)
      ≤ ((N : ℝ) ^ 5)⁻¹ / ((N : ℝ) ^ 2)⁻¹ :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = ((N : ℝ) ^ 3)⁻¹ := by field_simp [hNpos.ne']

/-- Elementary scale inequalities for `N * gridEta N ε η₀ b` across the spectral lattice. -/
theorem gridEta_scale_facts {N : ℕ} (hN1 : 1 ≤ N) {ε η₀ δ₁ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (b : Fin (gridKEta N η₀ + 1)) :
    let η := gridEta N ε η₀ b
    (N : ℝ) ^ ε ≤ (N : ℝ) * η ∧
    1 ≤ (N : ℝ) * η ∧
    ((N : ℝ) * η)⁻¹ ≤ Real.sqrt (((N : ℝ) * η)⁻¹) ∧
    Real.sqrt (((N : ℝ) * η)⁻¹) ≤ ((N : ℝ) * η)⁻¹ ^ ((1 : ℝ) / 4) ∧
    (N : ℝ) ^ δ₁ * ((N : ℝ) * η)⁻¹ ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (-(ε / 4 - δ₁)) := by
  intro η
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_cast1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hηp : 0 < η := gridEta_pos hN1 hε b
  have hNη_ge : (N : ℝ) ^ ε ≤ (N : ℝ) * η := by
    calc (N : ℝ) ^ ε = (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + ε) := by
          rw [Real.rpow_add hNpos, Real.rpow_neg_one, mul_inv_cancel_left₀ hNpos.ne']
      _ ≤ (N : ℝ) * η := mul_le_mul_of_nonneg_left (gridEta_bounds hN1 hε b).1 hNpos.le
  have hNη_ge1 : 1 ≤ (N : ℝ) * η :=
    (Real.one_le_rpow hN_cast1 hε.1.le).trans hNη_ge
  have hle1 : ((N : ℝ) * η)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hNη_ge1
  have hinv_pos : 0 < ((N : ℝ) * η)⁻¹ := inv_pos.mpr (mul_pos hNpos hηp)
  have hinv_sqrt : ((N : ℝ) * η)⁻¹ ≤ Real.sqrt (((N : ℝ) * η)⁻¹) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hsqrt_qtr : Real.sqrt (((N : ℝ) * η)⁻¹) ≤ ((N : ℝ) * η)⁻¹ ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hinv_pos hle1 (by norm_num)
  have hdec : (N : ℝ) ^ δ₁ * ((N : ℝ) * η)⁻¹ ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (-(ε / 4 - δ₁)) := by
    have hpow : ((N : ℝ) * η)⁻¹ ^ ((1 : ℝ) / 4) ≤ ((N : ℝ) ^ ε)⁻¹ ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow hinv_pos.le (inv_anti₀ (Real.rpow_pos_of_pos hNpos _) hNη_ge) (by norm_num)
    have hsimp : ((N : ℝ) ^ ε)⁻¹ ^ ((1 : ℝ) / 4) = (N : ℝ) ^ (-(ε / 4)) := by
      rw [← Real.rpow_neg hNpos.le, ← Real.rpow_mul hNpos.le]; congr 1; ring
    calc (N : ℝ) ^ δ₁ * ((N : ℝ) * η)⁻¹ ^ ((1 : ℝ) / 4)
        ≤ (N : ℝ) ^ δ₁ * (N : ℝ) ^ (-(ε / 4)) :=
          mul_le_mul_of_nonneg_left (hpow.trans_eq hsimp) (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ (-(ε / 4 - δ₁)) := by rw [← Real.rpow_add hNpos]; congr 1; ring
  exact ⟨hNη_ge, hNη_ge1, hinv_sqrt, hsqrt_qtr, hdec⟩

theorem card_grid_le {N : ℕ} (hN : 1 ≤ N) {E₀ η₀ : ℝ} (hE₀ : 0 < E₀) :
    ((gridKE N E₀ + 1 : ℕ) : ℝ) * ((gridKEta N η₀ + 1 : ℕ) : ℝ) ≤
      (2 * E₀ + 3) * (max η₀ 4 + 3) * (N : ℝ) ^ 10 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hN5 : (1 : ℝ) ≤ (N : ℝ) ^ 5 := one_le_pow₀ hN1
  have h1 : ((gridKE N E₀ + 1 : ℕ) : ℝ) ≤ (2 * E₀ + 3) * (N : ℝ) ^ 5 := by
    rw [gridKE_def]; push_cast
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * E₀ * (N : ℝ) ^ 5 by positivity)
    nlinarith
  have h2 : ((gridKEta N η₀ + 1 : ℕ) : ℝ) ≤ (max η₀ 4 + 3) * (N : ℝ) ^ 5 := by
    rw [gridKEta_def]; push_cast
    have hη : 0 ≤ max η₀ 4 := by linarith [le_max_right η₀ 4]
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ max η₀ 4 * (N : ℝ) ^ 5 by positivity)
    nlinarith
  calc ((gridKE N E₀ + 1 : ℕ) : ℝ) * ((gridKEta N η₀ + 1 : ℕ) : ℝ)
      ≤ ((2 * E₀ + 3) * (N : ℝ) ^ 5) * ((max η₀ 4 + 3) * (N : ℝ) ^ 5) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (2 * E₀ + 3) * (max η₀ 4 + 3) * (N : ℝ) ^ 10 := by ring

/-- Every point of `{z | |z.re| ≤ E₀ ∧ N^(-1+ε) ≤ z.im ≤ η₀}` lies within `2 * N^(-5)` of a
spectral lattice point `gridPt N ε E₀ η₀ a b`. -/
theorem exists_gridPt_dist_le {N : ℕ} (hN : 1 ≤ N) {E₀ η₀ ε : ℝ} (hE₀ : 0 < E₀)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hre : |z.re| ≤ E₀)
    (him_lo : (N : ℝ) ^ (-(1 : ℝ) + ε) ≤ z.im) (him_hi : z.im ≤ η₀) :
    ∃ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
      ‖z - gridPt N ε E₀ η₀ a b‖ ≤ 2 * ((N : ℝ) ^ 5)⁻¹ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hKE_pos : (0 : ℝ) < (gridKE N E₀ : ℝ) := by rw [gridKE_def]; positivity
  have hstepE_pos : 0 < 2 * E₀ / (gridKE N E₀ : ℝ) := by positivity
  have hstepE_le : 2 * E₀ / (gridKE N E₀ : ℝ) ≤ ((N : ℝ) ^ 5)⁻¹ := by
    have hge : 2 * E₀ * (N : ℝ) ^ 5 ≤ (gridKE N E₀ : ℝ) := by
      rw [gridKE_def, Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil (2 * E₀ * (N : ℝ) ^ 5)]
    calc 2 * E₀ / (gridKE N E₀ : ℝ)
        ≤ 2 * E₀ / (2 * E₀ * (N : ℝ) ^ 5) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hge
      _ = ((N : ℝ) ^ 5)⁻¹ := by field_simp [hE₀.ne', hNpos.ne']
  have hexE : ∃ a : Fin (gridKE N E₀ + 1), |z.re - gridE N E₀ a| ≤ ((N : ℝ) ^ 5)⁻¹ := by
    set t : ℝ := (z.re + E₀) / (2 * E₀ / (gridKE N E₀ : ℝ))
    have ht0 : 0 ≤ t := div_nonneg (by linarith [(abs_le.mp hre).1]) hstepE_pos.le
    have ht_hi : t ≤ (gridKE N E₀ : ℝ) := by
      rw [div_le_iff₀ hstepE_pos]
      have : (gridKE N E₀ : ℝ) * (2 * E₀ / (gridKE N E₀ : ℝ)) = 2 * E₀ :=
        mul_div_cancel₀ _ hKE_pos.ne'
      linarith [(abs_le.mp hre).2]
    set k : ℕ := min (Nat.floor t) (gridKE N E₀)
    have hk_le : k ≤ gridKE N E₀ := min_le_right _ _
    have hk_eq : k = Nat.floor t := min_eq_left (Nat.floor_le_of_le ht_hi)
    refine ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, ?_⟩
    rw [gridE_def]
    dsimp only
    rw [hk_eq]
    have hfl1 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
    have hfl2 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
    have hmul : t * (2 * E₀ / (gridKE N E₀ : ℝ)) = z.re + E₀ := div_mul_cancel₀ _ hstepE_pos.ne'
    have h1 : (Nat.floor t : ℝ) * (2 * E₀ / (gridKE N E₀ : ℝ)) ≤ z.re + E₀ := by
      calc _ ≤ t * (2 * E₀ / (gridKE N E₀ : ℝ)) :=
            mul_le_mul_of_nonneg_right hfl1 hstepE_pos.le
        _ = z.re + E₀ := hmul
    have h2 : z.re + E₀ ≤ ((Nat.floor t : ℝ) + 1) * (2 * E₀ / (gridKE N E₀ : ℝ)) := by
      calc z.re + E₀ = t * (2 * E₀ / (gridKE N E₀ : ℝ)) := hmul.symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hfl2.le hstepE_pos.le
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hstepE_le
  have hexEta : ∃ b : Fin (gridKEta N η₀ + 1), |z.im - gridEta N ε η₀ b| ≤ ((N : ℝ) ^ 5)⁻¹ := by
    set η₁ := max η₀ 4
    set η_lo := (N : ℝ) ^ (-(1 : ℝ) + ε)
    have hlo_le1 : η_lo ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith [hε.2])
    have hdiff_pos : 0 < η₁ - η_lo := by linarith [le_max_right η₀ 4]
    have hKη_pos : (0 : ℝ) < (gridKEta N η₀ : ℝ) := by rw [gridKEta_def]; positivity
    set s : ℝ := (η₁ - η_lo) / (gridKEta N η₀ : ℝ)
    have hs_pos : 0 < s := by positivity
    have hs_le : s ≤ ((N : ℝ) ^ 5)⁻¹ := by
      have h0 := gridEta_step_le hN (ε := ε) (η₀ := η₀) ⟨0, by rw [gridKEta_def]; omega⟩
      rw [gridEta_def, gridEta_def] at h0
      simpa [s, η₁, η_lo] using h0
    set t : ℝ := (η₁ - z.im) / s
    have him_le_η₁ : z.im ≤ η₁ := him_hi.trans (le_max_left η₀ 4)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hs_pos.le
    have ht_hi : t ≤ (gridKEta N η₀ : ℝ) := by
      rw [div_le_iff₀ hs_pos]
      have : (gridKEta N η₀ : ℝ) * s = η₁ - η_lo := mul_div_cancel₀ _ hKη_pos.ne'
      linarith
    set k : ℕ := min (Nat.floor t) (gridKEta N η₀)
    have hk_le : k ≤ gridKEta N η₀ := min_le_right _ _
    have hk_eq : k = Nat.floor t := min_eq_left (Nat.floor_le_of_le ht_hi)
    refine ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, ?_⟩
    rw [gridEta_def]
    dsimp only
    rw [hk_eq]
    have hfl1 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
    have hfl2 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
    have hmul : t * s = η₁ - z.im := div_mul_cancel₀ _ hs_pos.ne'
    have h1 : (Nat.floor t : ℝ) * s ≤ η₁ - z.im :=
      (mul_le_mul_of_nonneg_right hfl1 hs_pos.le).trans_eq hmul
    have h2 : η₁ - z.im ≤ ((Nat.floor t : ℝ) + 1) * s :=
      hmul.symm.trans_le (mul_le_mul_of_nonneg_right hfl2.le hs_pos.le)
    have habs : |z.im - (η₁ - (Nat.floor t : ℝ) * s)| ≤ s :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact habs.trans hs_le
  rcases hexE with ⟨a, ha⟩
  rcases hexEta with ⟨b, hb⟩
  refine ⟨a, b, ?_⟩
  have htri := Complex.norm_le_abs_re_add_abs_im (z - gridPt N ε E₀ η₀ a b)
  simp only [Complex.sub_re, Complex.sub_im, gridPt_re, gridPt_im] at htri
  linarith

/-- Finite union bound for `Measure.real` over any `Fintype` index set. -/
theorem measureReal_iUnion_le_sum {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {ν : Measure α} [IsFiniteMeasure ν] (E : ι → Set α) :
    ν.real (⋃ i : ι, E i) ≤ ∑ i : ι, ν.real (E i) := by
  have h1 : ν (⋃ i : ι, E i) ≤ ∑ i : ι, ν (E i) := by
    calc ν (⋃ i : ι, E i) = ν (⋃ i ∈ (Finset.univ : Finset ι), E i) := by simp
      _ ≤ ∑ i ∈ (Finset.univ : Finset ι), ν (E i) := measure_biUnion_finset_le _ _
  have hfin : ∑ i : ι, ν (E i) ≠ ∞ :=
    ne_of_lt (ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top ν (E i))
  calc ν.real (⋃ i : ι, E i) = (ν (⋃ i : ι, E i)).toReal := rfl
    _ ≤ (∑ i : ι, ν (E i)).toReal := ENNReal.toReal_mono hfin h1
    _ = ∑ i : ι, ν.real (E i) := ENNReal.toReal_sum fun i _ ↦ measure_ne_top ν (E i)

/-- Every positive real power `(N : ℝ) ^ γ` eventually dominates any constant `A`. -/
theorem exists_nat_rpow_ge {γ : ℝ} (hγ : 0 < γ) (A : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → A ≤ (N : ℝ) ^ γ := by
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.mp (ht.eventually_ge_atTop A)

end SetupAndGrid

/-! ### Deterministic Schur algebra helpers for the weak and strong local laws -/

section DeterministicSchur

variable {N : ℕ}

/-- From `Λ_d ≤ δ₀ ≤ c_m / 4` and `c_m ≤ ‖m‖ < 1`, deduce diagonal and averaged modulus bounds. -/
theorem diag_bounds_of_le_delta0 [NeZero N] {z : ℂ} (hz : 0 < z.im) {c_m δ₀ : ℝ}
    (hcm : 0 < c_m) (hm_ge : c_m ≤ ‖resolventTransform (semicircleReal 0 1) z‖)
    (hδ₀_le : δ₀ ≤ c_m / 4) {G : Fin N → ℂ}
    (hΛ : ∀ i : Fin N, ‖G i - resolventTransform (semicircleReal 0 1) z‖ ≤ δ₀) :
    let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, G i
    (∀ i, c_m / 2 ≤ ‖G i‖) ∧ (∀ i, ‖G i‖ ≤ 2) ∧ (∀ i, G i ≠ 0) ∧
    (c_m / 2 ≤ ‖mN‖) ∧ (‖mN‖ ≤ 2) ∧ (mN ≠ 0) := by
  intro mN
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_lt1 : ‖m‖ < 1 := norm_semicircle_lt_one hz
  have hcm_lt1 : c_m < 1 := lt_of_le_of_lt hm_ge hm_lt1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmN_sub : ‖mN - m‖ ≤ δ₀ := by
    have heq : mN - m = (N : ℂ)⁻¹ * ∑ i : Fin N, (G i - m) := by
      simp only [mN, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub]
      rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
    rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (G i - m)‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖G i - m‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, δ₀ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hΛ i) (inv_nonneg.mpr hNpos.le)
      _ = δ₀ := by simp [hNpos.ne']
  have hG_lo (i : Fin N) : c_m / 2 ≤ ‖G i‖ := by
    have hrev := norm_sub_norm_le m (G i); rw [norm_sub_rev] at hrev; linarith [hΛ i]
  have hG_hi (i : Fin N) : ‖G i‖ ≤ 2 := by
    have htri := norm_add_le (G i - m) m; simp only [sub_add_cancel] at htri; linarith [hΛ i]
  have hmN_lo : c_m / 2 ≤ ‖mN‖ := by
    have hrev := norm_sub_norm_le m mN; rw [norm_sub_rev] at hrev; linarith
  have hmN_hi : ‖mN‖ ≤ 2 := by
    have htri := norm_add_le (mN - m) m; simp only [sub_add_cancel] at htri; linarith
  exact ⟨hG_lo, hG_hi, fun i ↦ norm_pos_iff.mp (by linarith [hG_lo i]),
    hmN_lo, hmN_hi, norm_pos_iff.mp (by linarith)⟩

/-- Single-index minor imaginary trace upper bound via trace interlacing. -/
theorem sum_im_minor_single_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (i : Fin N) :
    ∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
      (minorResEntry A z (insert i ∅) k k).im ≤
      (∑ k : Fin N, ((A - z • 1)⁻¹ k k).im) + z.im⁻¹ := by
  have htr := norm_sum_minorResEntry_sub_le hA hz (insert i (∅ : Finset (Fin N)))
  rw [Finset.card_insert_of_notMem (Finset.notMem_empty i), Finset.card_empty, zero_add,
    Nat.cast_one, one_div] at htr
  have hfilt : ∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
      (minorResEntry A z (insert i ∅) k k).im =
      ∑ k : Fin N, (minorResEntry A z (insert i ∅) k k).im := by
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hk' : k ∈ insert i (∅ : Finset (Fin N)) := not_not.mp (by simpa using hk)
    rw [minorResEntry_of_mem_left A z hk' k, Complex.zero_im]
  rw [hfilt]
  have him : |((∑ k : Fin N, (A - z • 1)⁻¹ k k) -
      ∑ k : Fin N, minorResEntry A z (insert i ∅) k k).im| ≤ z.im⁻¹ :=
    (Complex.abs_im_le_norm _).trans htr
  rw [Complex.sub_im, Complex.im_sum, Complex.im_sum] at him
  linarith [(abs_le.mp him).1]

/-- Deterministic weak-regime bound on the non-fluctuation Schur remainder
`S i i * G_{ii} + ∑_{k ≠ i} S i k * G_{ki} G_{ik} / G_{ii}`. -/
theorem norm_schur_rem_weak_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (hN : 1 ≤ N) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    {S : Fin N → Fin N → ℝ} (hSnn : ∀ a b, 0 ≤ S a b) (hShi : ∀ a b, S a b ≤ c₂ / N)
    (i : Fin N) :
    let G := (A - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹
    ‖(S i i : ℂ) * G i i +
        ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * (G k i * G i k / G i i)‖ ≤
      2 * c₂ / ((N : ℝ) * z.im) := by
  intro G
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hdiag : ‖(S i i : ℂ) * G i i‖ ≤ c₂ / ((N : ℝ) * z.im) := by
    have hGii : ‖G i i‖ ≤ z.im⁻¹ := by
      have h := norm_minorResEntry_le hA hz (T := ∅) i i
      rwa [minorResEntry_empty] at h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hSnn i i)]
    calc S i i * ‖G i i‖ ≤ (c₂ / N) * z.im⁻¹ :=
          mul_le_mul (hShi i i) hGii (norm_nonneg _) (by positivity)
      _ = c₂ / ((N : ℝ) * z.im) := by field_simp [hNpos.ne', hz.ne']
  have hoff : ‖∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * (G k i * G i k / G i i)‖ ≤
      c₂ / ((N : ℝ) * z.im) := by
    calc ‖∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * (G k i * G i k / G i i)‖
        ≤ ∑ k ∈ Finset.univ.erase i, ‖(S i k : ℂ) * (G k i * G i k / G i i)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.univ.erase i, (c₂ / N) * ‖G k i * G i k / G i i‖ :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hSnn i k)]
            exact mul_le_mul_of_nonneg_right (hShi i k) (norm_nonneg _)
      _ = (c₂ / N) * ∑ k ∈ Finset.univ.erase i, ‖G k i * G i k / G i i‖ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (c₂ / N) * z.im⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_norm_div_diag_le hA hz i) (by positivity)
      _ = c₂ / ((N : ℝ) * z.im) := by field_simp [hNpos.ne', hz.ne']
  have hsum : c₂ / ((N : ℝ) * z.im) + c₂ / ((N : ℝ) * z.im) = 2 * c₂ / ((N : ℝ) * z.im) := by ring
  exact (norm_add_le _ _).trans (by linarith)

/-- Quantitative bound on `‖semicircleResidual 0 1 z m_N‖` from `semicircleResidual_avg_eq`. -/
theorem norm_semicircleResidual_le_of_schur [NeZero N] {z : ℂ} {c₃ c_m : ℝ}
    (hc₃ : 0 ≤ c₃) (hcm : 0 < c_m) {S : Fin N → Fin N → ℝ}
    (hSsym : ∀ i j, S i j = S j i) (hSrow : ∀ i, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    {G Υ : Fin N → ℂ} (hG_lo : ∀ i, c_m / 2 ≤ ‖G i‖) (hG_hi : ∀ i, ‖G i‖ ≤ 2)
    (hmN_lo : c_m / 2 ≤ ‖(N : ℂ)⁻¹ * ∑ i : Fin N, G i‖)
    (hmN_hi : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, G i‖ ≤ 2)
    {U A_avg : ℝ} (hU : ∀ i, ‖G i - (N : ℂ)⁻¹ * ∑ j : Fin N, G j‖ ≤ U)
    (hAvg : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, Υ i‖ ≤ A_avg)
    (hschur : ∀ i : Fin N, (G i)⁻¹ = -z - ∑ k : Fin N, (S i k : ℂ) * G k + Υ i) :
    ‖semicircleResidual 0 1 z ((N : ℂ)⁻¹ * ∑ i : Fin N, G i)‖ ≤
      2 * A_avg + (4 / c_m ^ 2) * U ^ 2 + 4 * c₃ / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, G i
  have hG_ne (i : Fin N) : G i ≠ 0 := norm_pos_iff.mp (by linarith [hG_lo i])
  have hmN_ne : mN ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [semicircleResidual_avg_eq hSsym hG_ne hmN_ne hschur]
  have ht1 : ‖mN * ((N : ℂ)⁻¹ * ∑ i : Fin N, Υ i)‖ ≤ 2 * A_avg := by
    rw [norm_mul]
    exact mul_le_mul hmN_hi hAvg (norm_nonneg _) zero_le_two
  have ht2 : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (G i - mN) ^ 2 / (mN * G i)‖ ≤ (4 / c_m ^ 2) * U ^ 2 := by
    have hU_nn : 0 ≤ U := (norm_nonneg _).trans (hU ⟨0, NeZero.pos N⟩)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (G i - mN) ^ 2 / (mN * G i)‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(G i - mN) ^ 2 / (mN * G i)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, ((4 / c_m ^ 2) * U ^ 2) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hNpos.le)
          rw [norm_div, norm_pow, norm_mul]
          have hden : c_m ^ 2 / 4 ≤ ‖mN‖ * ‖G i‖ := by
            have := mul_le_mul hmN_lo (hG_lo i) (by linarith) (by linarith)
            linarith
          calc ‖G i - mN‖ ^ 2 / (‖mN‖ * ‖G i‖)
              ≤ U ^ 2 / (c_m ^ 2 / 4) :=
                div_le_div₀ (sq_nonneg U) (pow_le_pow_left₀ (norm_nonneg _) (hU i) 2)
                  (by positivity) hden
            _ = (4 / c_m ^ 2) * U ^ 2 := by ring
      _ = (4 / c_m ^ 2) * U ^ 2 := by simp [hNpos.ne']
  have ht3 : ‖mN * ((N : ℂ)⁻¹ * ∑ k : Fin N, (((∑ j : Fin N, S k j) - 1 : ℝ) : ℂ) * G k)‖ ≤
      4 * c₃ / N := by
    rw [norm_mul]
    have havg : ‖(N : ℂ)⁻¹ * ∑ k : Fin N, (((∑ j : Fin N, S k j) - 1 : ℝ) : ℂ) * G k‖ ≤
        2 * c₃ / N := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, (((∑ j : Fin N, S k j) - 1 : ℝ) : ℂ) * G k‖
          ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖(((∑ j : Fin N, S k j) - 1 : ℝ) : ℂ) * G k‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, ((c₃ / N) * 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
              (inv_nonneg.mpr hNpos.le)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hSrow k) (hG_hi k) (norm_nonneg _) (div_nonneg hc₃ hNpos.le)
        _ = 2 * c₃ / N := by simp [hNpos.ne']; ring
    calc ‖mN‖ * ‖(N : ℂ)⁻¹ * ∑ k : Fin N, (((∑ j : Fin N, S k j) - 1 : ℝ) : ℂ) * G k‖
        ≤ 2 * (2 * c₃ / N) := mul_le_mul hmN_hi havg (norm_nonneg _) zero_le_two
      _ = 4 * c₃ / N := by ring
  have htri1 := norm_sub_le
    (mN * ((N : ℂ)⁻¹ * ∑ i : Fin N, Υ i) - (N : ℂ)⁻¹ * ∑ i : Fin N, (G i - mN) ^ 2 / (mN * G i))
    (mN * ((N : ℂ)⁻¹ * ∑ k : Fin N, (((∑ j : Fin N, S k j) - 1 : ℝ) : ℂ) * G k))
  have htri2 := norm_sub_le
    (mN * ((N : ℂ)⁻¹ * ∑ i : Fin N, Υ i))
    ((N : ℂ)⁻¹ * ∑ i : Fin N, (G i - mN) ^ 2 / (mN * G i))
  linarith

end DeterministicSchur

end ProbabilityTheory
end
