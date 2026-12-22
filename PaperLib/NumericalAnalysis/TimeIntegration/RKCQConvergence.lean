module

public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherOrderExtra
public import PaperLib.NumericalAnalysis.TimeIntegration.RKCQWeights

import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.NumericalAnalysis.TimeIntegration.RKCQTransferBounds
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Runge–Kutta Convolution Quadrature Convergence and Fractional Specializations

Defines discrete and continuous Runge–Kutta convolution quadrature (RKCQ) operational convolutions
and proves the Banjai–Lubich–Melenk (2011) Theorem 5 convergence theorem together with
fractional-calculus corollaries and base-case convergence theorems under standard Lean axioms:

* `NumericalAnalysis.rkcqDiscreteConv`: discrete RKCQ stage convolution `(𝒦_h f)_k^i`.
* `NumericalAnalysis.rkcqStepEndpoint`: Banjai–Lubich–Melenk step-endpoint RKCQ approximation
  at `t_{k+1} = (k + 1) h`, collapsing to `rkcqDiscreteConv ... k i` under stiff accuracy
  (`rkcqStepEndpoint_eq_rkcqDiscreteConv_of_stifflyAccurate`).
* `NumericalAnalysis.continuousOpConv`: operational continuous convolution `K(∂_t) f(t)` via
  Bromwich half-plane inversion of `K(s) / s^m` and `m`-fold differentiation, with identifications
  `continuousOpConv_riemannLiouvilleIntegral` and `continuousOpConv_riemannLiouvilleDerivOrder`.
* `NumericalAnalysis.banjaiLubichMelenk_rkcq_convergence`: unconditional theorem formalizing
  Banjai, Lubich, and Melenk (2011), *Numer. Math.* 119, Theorem 5 at step endpoints
  `t_{k+1} = (k + 1) h`.
* `NumericalAnalysis.rkcq_riemannLiouvilleIntegral_convergence` and
  `NumericalAnalysis.rkcq_riemannLiouvilleDeriv_convergence`: specializations to left
  Riemann–Liouville fractional integrals `J_-^α` and derivatives `D_-^α`.
* `ButcherTableau.lobattoIIIC2Tableau` and `NumericalAnalysis.rkcq_inv_convergence_lobattoIIIC2`:
  direct `O(h^2)` convergence for `K(s) = s⁻¹` with 2-stage Lobatto IIIC without requiring
  initial derivative vanishing.
* `NumericalAnalysis.bromwichHalfPlaneReal_cpow_neg`: Bromwich half-plane inversion of
  `s ↦ s ^ (-β : ℂ)` (`β ≥ 2`).

## References

* Khaled Hariz, Sina Ober-Blöbaum, Fernando Jimenez, *On Runge-Kutta convolution quadrature
  based fractional variational integrators*, arXiv:2510.11082 (2025) (source licensed under CC
  BY 4.0).
-/

open Complex MeasureTheory Metric Set Filter Topology
open scoped Real Matrix.Norms.Operator

public section

namespace ButcherTableau

/-! ### 1. Two-Stage Lobatto IIIC Butcher Tableau and Properties -/

/-- The 2-stage Lobatto IIIC Butcher tableau with nodes `(0, 1)`, weights `(1/2, 1/2)`, and
coefficient matrix `[[1/2, -1/2], [1/2, 1/2]]`. -/
noncomputable def lobattoIIIC2Tableau : ButcherTableau 2 where
  nodes := ![0, 1]
  matrix := !![1 / 2, -1 / 2; 1 / 2, 1 / 2]
  weights := ![1 / 2, 1 / 2]

/-- Unfolding lemma for `ButcherTableau.lobattoIIIC2Tableau`. -/
lemma lobattoIIIC2Tableau_def :
    lobattoIIIC2Tableau =
      { nodes := ![0, 1]
        matrix := !![1 / 2, -1 / 2; 1 / 2, 1 / 2]
        weights := ![1 / 2, 1 / 2] } := by
  rw [lobattoIIIC2Tableau]

@[simp] lemma lobattoIIIC2Tableau_nodes_zero : lobattoIIIC2Tableau.nodes 0 = 0 := by
  rw [lobattoIIIC2Tableau_def]; rfl

@[simp] lemma lobattoIIIC2Tableau_nodes_one : lobattoIIIC2Tableau.nodes 1 = 1 := by
  rw [lobattoIIIC2Tableau_def]; rfl

@[simp] lemma lobattoIIIC2Tableau_weights_apply (i : Fin 2) :
    lobattoIIIC2Tableau.weights i = 1 / 2 := by
  rw [lobattoIIIC2Tableau_def]
  fin_cases i <;> rfl

/-- Node bounds `c_j ∈ [0, 1]` for 2-stage Lobatto IIIC. -/
theorem lobattoIIIC2Tableau_nodes_mem_Icc (j : Fin 2) :
    lobattoIIIC2Tableau.nodes j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases j <;> simp [lobattoIIIC2Tableau]

/-- Nonsingularity of the 2-stage Lobatto IIIC coefficient matrix (`det A = 1 / 2`). -/
theorem lobattoIIIC2Tableau_isUnit_det : IsUnit lobattoIIIC2Tableau.matrix.det := by
  rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
  simp [lobattoIIIC2Tableau]
  norm_num

/-- Explicit inverse `A⁻¹ = [[1, 1], [-1, 1]]` of the 2-stage Lobatto IIIC matrix. -/
theorem lobattoIIIC2Tableau_matrix_inv :
    lobattoIIIC2Tableau.matrix⁻¹ = !![(1 : ℝ), 1; -1, 1] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lobattoIIIC2Tableau, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Stiff accuracy (`R(∞) = 0`) for 2-stage Lobatto IIIC. -/
theorem lobattoIIIC2Tableau_stabilityAtInfinity :
    lobattoIIIC2Tableau.stabilityAtInfinity = 0 := by
  rw [ButcherTableau.stabilityAtInfinity_def, lobattoIIIC2Tableau_matrix_inv]
  simp [lobattoIIIC2Tableau, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  norm_num

/-- Explicit stability function `R(z) = (1 - z + z² / 2)⁻¹` for 2-stage Lobatto IIIC. -/
theorem lobattoIIIC2Tableau_stabilityFunction {z : ℂ} (hz : 1 - z + z ^ 2 / 2 ≠ 0) :
    lobattoIIIC2Tableau.stabilityFunction z = (1 - z + z ^ 2 / 2)⁻¹ := by
  have hdet : (lobattoIIIC2Tableau.stabilityPencil z).det = 1 - z + z ^ 2 / 2 := by
    rw [Matrix.det_fin_two]
    simp [lobattoIIIC2Tableau, ButcherTableau.stabilityPencil_apply]
    ring
  have hadj : (lobattoIIIC2Tableau.stabilityPencil z) *
      !![1 - z / 2, -z / 2; z / 2, 1 - z / 2] =
      (1 - z + z ^ 2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lobattoIIIC2Tableau, ButcherTableau.stabilityPencil_apply, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring
  have hinv : (lobattoIIIC2Tableau.stabilityPencil z)⁻¹ =
      (1 - z + z ^ 2 / 2)⁻¹ • !![1 - z / 2, -z / 2; z / 2, 1 - z / 2] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, hadj, smul_smul, inv_mul_cancel₀ hz, one_smul]
  rw [ButcherTableau.stabilityFunction_of_det_ne_zero _ (hdet ▸ hz), hinv]
  simp only [lobattoIIIC2Tableau, ButcherTableau.complexWeights_apply, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Fin.isValue, Matrix.of_apply,
    Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  conv_lhs => arg 1; rw [← inv_mul_cancel₀ hz]
  ring

private lemma lobattoIIIC2Tableau_det_ne_zero_of_re_nonpos {z : ℂ} (hz : z.re ≤ 0) :
    (lobattoIIIC2Tableau.stabilityPencil z).det ≠ 0 := by
  intro h0
  have hdet : (lobattoIIIC2Tableau.stabilityPencil z).det = 1 - z + z ^ 2 / 2 := by
    rw [Matrix.det_fin_two]
    simp [lobattoIIIC2Tableau, ButcherTableau.stabilityPencil_apply]
    ring
  rw [hdet] at h0
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.div_ofNat_im,
    sq, Complex.mul_im, Complex.zero_im, Complex.sub_re, Complex.add_re, Complex.one_re,
    Complex.div_ofNat_re, Complex.mul_re, Complex.zero_re] at him hre
  have hy0 : z.im = 0 := by
    have hfac : z.im * (z.re - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hy | hx
    · exact hy
    · linarith
  rw [hy0] at hre
  nlinarith [sq_nonneg (z.re - 1)]

/-- `A`-stability of 2-stage Lobatto IIIC (`‖R(z)‖ ≤ 1` and pole-free on `Re z ≤ 0`). -/
theorem lobattoIIIC2Tableau_isAStable : lobattoIIIC2Tableau.IsAStable := by
  rw [ButcherTableau.isAStable_iff]
  intro z hz
  have hdet_ne : (lobattoIIIC2Tableau.stabilityPencil z).det ≠ 0 :=
    lobattoIIIC2Tableau_det_ne_zero_of_re_nonpos hz
  have hne : 1 - z + z ^ 2 / 2 ≠ 0 := by
    have hdet : (lobattoIIIC2Tableau.stabilityPencil z).det = 1 - z + z ^ 2 / 2 := by
      rw [Matrix.det_fin_two]
      simp [lobattoIIIC2Tableau, ButcherTableau.stabilityPencil_apply]
      ring
    exact hdet ▸ hdet_ne
  refine ⟨hdet_ne, ?_⟩
  rw [lobattoIIIC2Tableau_stabilityFunction hne, norm_inv]
  refine inv_le_one_of_one_le₀ ?_
  rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), one_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.div_ofNat_re,
    Complex.sub_im, Complex.add_im, Complex.one_im, Complex.div_ofNat_im, sq,
    Complex.mul_re, Complex.mul_im]
  nlinarith [sq_nonneg (z.re ^ 2 + z.im ^ 2), sq_nonneg (z.re - 1),
    mul_nonneg (sq_nonneg z.im) (by linarith : 0 ≤ -z.re)]

/-- Strict imaginary-axis stability `‖R(iy)‖ < 1` for `y ≠ 0` on 2-stage Lobatto IIIC. -/
theorem lobattoIIIC2Tableau_norm_stabilityFunction_imag_lt {y : ℝ} (hy : y ≠ 0) :
    ‖lobattoIIIC2Tableau.stabilityFunction (Complex.I * y)‖ < 1 := by
  have hdet_ne := lobattoIIIC2Tableau_det_ne_zero_of_re_nonpos (z := Complex.I * y) (by simp)
  have hne : 1 - Complex.I * y + (Complex.I * y) ^ 2 / 2 ≠ 0 := by
    have hdet : (lobattoIIIC2Tableau.stabilityPencil (Complex.I * y)).det =
        1 - Complex.I * y + (Complex.I * y) ^ 2 / 2 := by
      rw [Matrix.det_fin_two]
      simp [lobattoIIIC2Tableau, ButcherTableau.stabilityPencil_apply]
      ring
    exact hdet ▸ hdet_ne
  rw [lobattoIIIC2Tableau_stabilityFunction hne, norm_inv]
  refine inv_lt_one_of_one_lt₀ ?_
  rw [← sq_lt_sq₀ zero_le_one (norm_nonneg _), one_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re,
    Complex.sub_im, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.div_ofNat_im, sq]
  have hy4 : 0 < y ^ 4 := (pow_pos (sq_pos_iff.mpr hy) 2).trans_eq (by ring)
  nlinarith [sq_nonneg y]

/-- Stage order `C(1)` for 2-stage Lobatto IIIC. -/
theorem lobattoIIIC2Tableau_hasStageOrder_one : lobattoIIIC2Tableau.HasStageOrder 1 := by
  rw [ButcherTableau.hasStageOrder_iff]
  intro i k hk1 hk2
  have hk : k = 1 := by omega
  subst hk
  fin_cases i <;> simp [lobattoIIIC2Tableau, Fin.sum_univ_two] <;> norm_num

/-- Classical order `2` for 2-stage Lobatto IIIC. -/
theorem lobattoIIIC2Tableau_isOrder_two : lobattoIIIC2Tableau.IsOrder 2 := by
  have hnc : lobattoIIIC2Tableau.IsNodeConsistent := by
    rw [ButcherTableau.isNodeConsistent_iff]
    intro i; fin_cases i <;> simp [lobattoIIIC2Tableau, Fin.sum_univ_two] <;> norm_num
  rw [ButcherTableau.isOrder_two_iff_isOrderTwo hnc, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  refine ⟨?_, ?_⟩
  · simp
  · simp [lobattoIIIC2Tableau, Fin.sum_univ_two]

end ButcherTableau

/-! ### 2. RKCQ Discrete and Continuous Operational Convolutions -/

namespace NumericalAnalysis

section Convolutions

/-- Discrete Runge–Kutta convolution quadrature
`(𝒦_h f)_k^i = ∑_{n=0}^k ∑_j [W_n]_{ij} f(t_{k-n}^j)`
where `t_m^j = m h + c_j h` and `W_n = rkcqWeightReal T K U hU R h n`. -/
noncomputable def rkcqDiscreteConv {s : ℕ} (T : ButcherTableau s) (K : ℂ → ℂ)
    (U : TopologicalSpace.Opens ℂ) (hU : DifferentiableOn ℂ K (U : Set ℂ))
    (R h : ℝ) (f : ℝ → ℝ) (k : ℕ) (i : Fin s) : ℝ :=
  ∑ n ∈ Finset.range (k + 1), ∑ j : Fin s,
    rkcqWeightReal T K U hU R h n i j * f (((k - n : ℕ) : ℝ) * h + T.nodes j * h)

/-- Unfolding lemma for `NumericalAnalysis.rkcqDiscreteConv`. -/
lemma rkcqDiscreteConv_def {s : ℕ} (T : ButcherTableau s) (K : ℂ → ℂ)
    (U : TopologicalSpace.Opens ℂ) (hU : DifferentiableOn ℂ K (U : Set ℂ))
    (R h : ℝ) (f : ℝ → ℝ) (k : ℕ) (i : Fin s) :
    rkcqDiscreteConv T K U hU R h f k i =
      ∑ n ∈ Finset.range (k + 1), ∑ j : Fin s,
        rkcqWeightReal T K U hU R h n i j * f (((k - n : ℕ) : ℝ) * h + T.nodes j * h) := by
  rw [rkcqDiscreteConv]

/-- Step-endpoint Runge–Kutta convolution quadrature approximation at `t_{k+1} = (k + 1) h`
(Banjai, Lubich, and Melenk, *Numer. Math.* 119 (2011), eq. (2.6)):
`u_{k+1} = ∑_{m=0}^k R(∞)^{k - m} (bᵀ A⁻¹ U_m)`, where `U_m` is the stage vector
`rkcqDiscreteConv T K U hU R h f m`. For any stiffly accurate stage `i` (`T.matrix i = T.weights`),
`R(∞) = 0` and `bᵀ A⁻¹ = e_iᵀ`, so this collapses identically to `rkcqDiscreteConv ... k i`. -/
noncomputable def rkcqStepEndpoint {s : ℕ} (T : ButcherTableau s) (K : ℂ → ℂ)
    (U : TopologicalSpace.Opens ℂ) (hU : DifferentiableOn ℂ K (U : Set ℂ))
    (R h : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1),
    T.stabilityAtInfinity ^ (k - m) *
      ∑ j : Fin s,
        (T.matrix⁻¹.transpose.mulVec T.weights) j * rkcqDiscreteConv T K U hU R h f m j

/-- Unfolding lemma for `NumericalAnalysis.rkcqStepEndpoint`. -/
lemma rkcqStepEndpoint_def {s : ℕ} (T : ButcherTableau s) (K : ℂ → ℂ)
    (U : TopologicalSpace.Opens ℂ) (hU : DifferentiableOn ℂ K (U : Set ℂ))
    (R h : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    rkcqStepEndpoint T K U hU R h f k =
      ∑ m ∈ Finset.range (k + 1),
        T.stabilityAtInfinity ^ (k - m) *
          ∑ j : Fin s,
            (T.matrix⁻¹.transpose.mulVec T.weights) j * rkcqDiscreteConv T K U hU R h f m j := by
  rw [rkcqStepEndpoint]

/-- For a stiffly accurate Runge–Kutta tableau (`T.matrix i = T.weights`, invertible `A`),
the step-endpoint RKCQ approximation `rkcqStepEndpoint` equals the `i`-th stage convolution
`rkcqDiscreteConv ... k i` identically. -/
theorem rkcqStepEndpoint_eq_rkcqDiscreteConv_of_stifflyAccurate {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) {i : Fin s} (hsa : T.matrix i = T.weights)
    (K : ℂ → ℂ) (U : TopologicalSpace.Opens ℂ) (hU : DifferentiableOn ℂ K (U : Set ℂ))
    (R h : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    rkcqStepEndpoint T K U hU R h f k = rkcqDiscreteConv T K U hU R h f k i := by
  have hmul : T.matrix * T.matrix⁻¹ = 1 := Matrix.mul_nonsing_inv T.matrix hA
  have hvec : ∀ j : Fin s, (T.matrix⁻¹.transpose.mulVec T.weights) j = if i = j then 1 else 0 := by
    intro j
    have hij := congr_fun (congr_fun hmul i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at hij
    rw [Matrix.mulVec, dotProduct]
    calc ∑ r : Fin s, T.matrix⁻¹.transpose j r * T.weights r
        = ∑ r : Fin s, T.matrix i r * T.matrix⁻¹ r j := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Matrix.transpose_apply, ← congr_fun hsa r, mul_comm]
      _ = if i = j then 1 else 0 := hij
  have hinf : T.stabilityAtInfinity = 0 := by
    rw [ButcherTableau.stabilityAtInfinity_def, dotProduct]
    have hsum : ∑ r : Fin s, T.weights r * (T.matrix⁻¹.mulVec (1 : Fin s → ℝ)) r = 1 := by
      simp_rw [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin s, ∑ r : Fin s, T.weights r * T.matrix⁻¹ r j =
          if i = j then 1 else 0 := fun j ↦ by
        have hij := congr_fun (congr_fun hmul i) j
        rw [Matrix.mul_apply, Matrix.one_apply] at hij
        simpa only [← congr_fun hsa] using hij
      simp [hinner]
    rw [hsum, sub_self]
  rw [rkcqStepEndpoint_def, hinf]
  rw [Finset.sum_eq_single k]
  · simp [hvec]
  · intro m hm hmk
    have hm_lt : m < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hmk
    rw [zero_pow (Nat.sub_ne_zero_of_lt hm_lt), zero_mul]
  · intro hk
    exact absurd (Finset.self_mem_range_succ k) hk

/-- Operational continuous convolution `(K(∂_t) f)(t)` at abscissa `σ` and regularization order
`m : ℕ`, defined as `(d/dt)^m ∫_0^t 𝔏⁻¹[K(s)/s^m](t - τ) f(τ) dτ`. -/
noncomputable def continuousOpConv (K : ℂ → ℂ) (σ : ℝ) (m : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv m
    (fun y : ℝ ↦ ∫ τ in (0 : ℝ)..y,
      bromwichHalfPlaneReal σ (fun s : ℂ ↦ K s / s ^ m) (y - τ) * f τ) t

/-- Unfolding lemma for `NumericalAnalysis.continuousOpConv`. -/
lemma continuousOpConv_def (K : ℂ → ℂ) (σ : ℝ) (m : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    continuousOpConv K σ m f t =
      iteratedDeriv m
        (fun y : ℝ ↦ ∫ τ in (0 : ℝ)..y,
          bromwichHalfPlaneReal σ (fun s : ℂ ↦ K s / s ^ m) (y - τ) * f τ) t := by
  rw [continuousOpConv]

private lemma hasHalfPlaneDecay_cpow_neg {σ₀ β : ℝ} (hσ₀ : 0 < σ₀) (hβ : 2 ≤ β) :
    HasHalfPlaneDecay σ₀ 0 (fun s : ℂ ↦ s ^ (-β : ℂ)) := by
  rw [hasHalfPlaneDecay_iff]
  refine ⟨?_, ?_⟩
  · intro s hs
    have hs_re : 0 < s.re := hσ₀.trans hs
    have hslit : s ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hs_re)
    exact (differentiableAt_id.cpow (differentiableAt_const _) hslit).differentiableWithinAt
  · intro σ₁ hσ₁
    have hσ₁_pos : 0 < σ₁ := hσ₀.trans hσ₁
    let C : ℝ := σ₁ ^ (2 - β) * (1 / σ₁ + 1) ^ 2
    have hC_nn : 0 ≤ C := by positivity
    refine ⟨C, hC_nn, fun z hz ↦ ?_⟩
    have hz_re : 0 < z.re := hσ₁_pos.trans_le hz
    have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_re
    have hnorm_ge : σ₁ ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
    have hnorm_pos : 0 < ‖z‖ := hσ₁_pos.trans_le hnorm_ge
    have hnorm_cpow : ‖z ^ (-β : ℂ)‖ = ‖z‖ ^ (-β) := by
      have h := Complex.norm_cpow_of_ne_zero hz_ne (-β : ℂ)
      simpa using h
    have h1z : 1 + ‖z‖ ≤ (1 / σ₁ + 1) * ‖z‖ := by
      calc 1 + ‖z‖ = (1 / ‖z‖ + 1) * ‖z‖ := by field_simp [hnorm_pos.ne']
        _ ≤ (1 / σ₁ + 1) * ‖z‖ := by gcongr
    have h1z_sq : (1 + ‖z‖) ^ 2 ≤ (1 / σ₁ + 1) ^ 2 * ‖z‖ ^ 2 := by
      calc (1 + ‖z‖) ^ 2 ≤ ((1 / σ₁ + 1) * ‖z‖) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg z]) h1z
        _ = (1 / σ₁ + 1) ^ 2 * ‖z‖ ^ 2 := by ring
    have hpow_2β : ‖z‖ ^ (2 - β) ≤ σ₁ ^ (2 - β) :=
      Real.rpow_le_rpow_of_nonpos hσ₁_pos hnorm_ge (by linarith)
    rw [hnorm_cpow, zero_add, le_div_iff₀ (by positivity)]
    calc ‖z‖ ^ (-β) * (1 + ‖z‖) ^ 2
        ≤ ‖z‖ ^ (-β) * ((1 / σ₁ + 1) ^ 2 * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1z_sq (Real.rpow_nonneg hnorm_pos.le _)
      _ = (1 / σ₁ + 1) ^ 2 * (‖z‖ ^ (-β) * ‖z‖ ^ (2 : ℝ)) := by norm_cast; ring
      _ = (1 / σ₁ + 1) ^ 2 * ‖z‖ ^ (2 - β) := by
          rw [← Real.rpow_add hnorm_pos, show -β + 2 = 2 - β by ring]
      _ ≤ (1 / σ₁ + 1) ^ 2 * σ₁ ^ (2 - β) := mul_le_mul_of_nonneg_left hpow_2β (by positivity)
      _ = C := by dsimp only [C]; ring

/-- Bromwich half-plane inversion of `s ↦ s ^ (-β : ℂ)` for `β ≥ 2` and `t > 0` equals
`t ^ (β - 1) / Γ(β)`. -/
theorem bromwichHalfPlaneReal_cpow_neg {σ₀ σ β t : ℝ} (hσ₀ : 0 < σ₀) (hσ : σ₀ < σ)
    (hβ : 2 ≤ β) (ht : 0 < t) :
    bromwichHalfPlaneReal σ (fun s : ℂ ↦ s ^ (-β : ℂ)) t = t ^ (β - 1) / Real.Gamma β := by
  have hdec : HasHalfPlaneDecay σ₀ 0 (fun s : ℂ ↦ s ^ (-β : ℂ)) :=
    hasHalfPlaneDecay_cpow_neg hσ₀ hβ
  have hβ_pos : 0 < β := by linarith
  have hΓ_pos : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ_pos
  let f : ℝ → ℝ := bromwichHalfPlaneReal σ (fun s : ℂ ↦ s ^ (-β : ℂ))
  let g : ℝ → ℝ := fun u ↦ u ^ (β - 1) / Real.Gamma β
  have hf_cont : ContinuousOn f (Ioi 0) :=
    (continuous_bromwichHalfPlaneReal hdec hσ).continuousOn
  have hg_cont : ContinuousOn g (Ioi 0) :=
    ((continuousOn_id.rpow_const fun _ hu ↦ Or.inl (ne_of_gt hu)).div_const _)
  have hf_int : IntegrableOn (fun u ↦ Real.exp (-((σ₀ + 1) * u)) * f u) (Ioi 0) := by
    simpa [neg_mul] using integrableOn_exp_neg_mul_bromwichHalfPlaneReal hdec hσ (by linarith)
  have hg_int_r : ∀ r : ℝ, 0 < r →
      IntegrableOn (fun u ↦ Real.exp (-(r * u)) * g u) (Ioi 0) ∧
        (∫ u in Ioi (0 : ℝ), Real.exp (-(r * u)) * g u) = r ^ (-β) := by
    intro r hr
    have hgamma_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (β - 1)) (Ioi 0) :=
      Real.GammaIntegral_convergent hβ_pos
    have hcomp : IntegrableOn (fun u : ℝ ↦ Real.exp (-(r * u)) * (r * u) ^ (β - 1)) (Ioi 0) := by
      have hc := (integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ ↦ Real.exp (-x) * x ^ (β - 1)) 0 hr).mpr
          (by simpa only [mul_zero] using hgamma_int)
      exact hc
    have heq_fn : EqOn (fun u : ℝ ↦ Real.exp (-(r * u)) * g u)
        (fun u : ℝ ↦ (r ^ (1 - β) / Real.Gamma β) *
          (Real.exp (-(r * u)) * (r * u) ^ (β - 1))) (Ioi 0) := by
      intro u hu
      have hu0 : 0 < u := hu
      dsimp only [g]
      rw [Real.mul_rpow hr.le hu0.le]
      have hrp : r ^ (1 - β) * r ^ (β - 1) = 1 := by
        rw [← Real.rpow_add hr, show 1 - β + (β - 1) = 0 by ring, Real.rpow_zero]
      calc Real.exp (-(r * u)) * (u ^ (β - 1) / Real.Gamma β)
          = (1 / Real.Gamma β) * (Real.exp (-(r * u)) * u ^ (β - 1)) := by ring
        _ = (r ^ (1 - β) * r ^ (β - 1) / Real.Gamma β) *
              (Real.exp (-(r * u)) * u ^ (β - 1)) := by rw [hrp]
        _ = (r ^ (1 - β) / Real.Gamma β) *
              (Real.exp (-(r * u)) * (r ^ (β - 1) * u ^ (β - 1))) := by ring
    have hcm : IntegrableOn (fun u : ℝ ↦ (r ^ (1 - β) / Real.Gamma β) *
        (Real.exp (-(r * u)) * (r * u) ^ (β - 1))) (Ioi 0) :=
      hcomp.const_mul (r ^ (1 - β) / Real.Gamma β)
    have hint_g : IntegrableOn (fun u ↦ Real.exp (-(r * u)) * g u) (Ioi 0) :=
      hcm.congr_fun heq_fn.symm measurableSet_Ioi
    refine ⟨hint_g, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi heq_fn, integral_const_mul]
    have hsub := integral_comp_mul_left_Ioi
      (fun x : ℝ ↦ Real.exp (-x) * x ^ (β - 1)) (0 : ℝ) hr
    rw [mul_zero, smul_eq_mul, ← Real.Gamma_eq_integral hβ_pos] at hsub
    rw [hsub]
    have hr1 : r ^ (1 - β) * r⁻¹ = r ^ (-β) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr, show 1 - β + -1 = -β by ring]
    calc (r ^ (1 - β) / Real.Gamma β) * (r⁻¹ * Real.Gamma β)
        = (r ^ (1 - β) * r⁻¹) * (Real.Gamma β / Real.Gamma β) := by ring
      _ = r ^ (-β) * 1 := by rw [hr1, div_self hΓ_pos.ne']
      _ = r ^ (-β) := mul_one _
  have hg_int : IntegrableOn (fun u ↦ Real.exp (-((σ₀ + 1) * u)) * g u) (Ioi 0) :=
    (hg_int_r (σ₀ + 1) (by linarith)).1
  have hlap : ∀ r ≥ σ₀ + 1,
      (∫ u in Ioi (0 : ℝ), Real.exp (-(r * u)) * f u) =
        ∫ u in Ioi (0 : ℝ), Real.exp (-(r * u)) * g u := by
    intro r hr
    have hr_pos : 0 < r := by linarith
    have hr_gt : σ₀ < r := by linarith
    rw [(hg_int_r r hr_pos).2]
    have hl := integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hdec hσ hr_gt
    have hre_cpow : ((r : ℂ) ^ (-β : ℂ)).re = r ^ (-β) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hr_pos.le, Complex.ofReal_re]
    have hneg : ∀ u : ℝ, Real.exp (-(r * u)) * f u = Real.exp (-r * u) * f u := fun u ↦ by
      ring_nf
    simp_rw [hneg]
    rw [hl, hre_cpow]
  exact eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_int hg_int hlap ht

/-- On `(0, T_end)`, `continuousOpConv (fun s ↦ s ^ (-α)) σ 2 f t` equals the left
Riemann–Liouville fractional integral `riemannLiouvilleIntegral α 0 f t` for every `α > 0`,
`σ > σ₀ > 0`, and `f` continuous on `[0, T_end]`. -/
theorem continuousOpConv_riemannLiouvilleIntegral {α σ₀ σ T_end : ℝ} (hα : 0 < α)
    (hσ₀ : 0 < σ₀) (hσ : σ₀ < σ) (hT_end : 0 < T_end) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T_end)) {t : ℝ} (ht : t ∈ Ioo 0 T_end) :
    continuousOpConv (fun s : ℂ ↦ s ^ (-α : ℂ)) σ 2 f t =
      riemannLiouvilleIntegral α 0 f t := by
  have hker_eq : ∀ u : ℝ, 0 < u →
      bromwichHalfPlaneReal σ (fun s : ℂ ↦ s ^ (-α : ℂ) / s ^ 2) u =
        u ^ (α + 1) / Real.Gamma (α + 2) := by
    intro u hu
    have hcongr : bromwichHalfPlaneReal σ (fun s : ℂ ↦ s ^ (-α : ℂ) / s ^ 2) u =
        bromwichHalfPlaneReal σ (fun s : ℂ ↦ s ^ (-(α + 2 : ℝ) : ℂ)) u := by
      simp only [bromwichHalfPlaneReal_def]
      congr 1
      refine bromwichHalfPlane_congr u fun y ↦ ?_
      set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have hz_re : 0 < z.re := by simpa [z] using hσ₀.trans hσ
      have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_re
      rw [div_eq_mul_inv, ← Complex.cpow_natCast z 2, ← Complex.cpow_neg z (2 : ℕ),
        ← Complex.cpow_add _ _ hz_ne]
      congr 1; push_cast; ring
    rw [hcongr, bromwichHalfPlaneReal_cpow_neg hσ₀ hσ (β := α + 2) (by linarith) hu,
      show α + 2 - 1 = α + 1 by ring]
  have hev : (fun y : ℝ ↦ ∫ τ in (0 : ℝ)..y,
        bromwichHalfPlaneReal σ (fun s : ℂ ↦ s ^ (-α : ℂ) / s ^ 2) (y - τ) * f τ) =ᶠ[𝓝 t]
      riemannLiouvilleIntegral 2 0 (riemannLiouvilleIntegral α 0 f) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
    have hcongr_in : EqOn
        (fun τ ↦ bromwichHalfPlaneReal σ (fun s : ℂ ↦ s ^ (-α : ℂ) / s ^ 2) (y - τ) * f τ)
        (fun τ ↦ ((y - τ) ^ ((α + 2) - 1) / Real.Gamma (α + 2)) • f τ) (Ioo 0 y) := by
      intro τ hτ
      dsimp only
      have hyτ : 0 < y - τ := sub_pos.mpr hτ.2
      rw [hker_eq (y - τ) hyτ, smul_eq_mul, show α + 2 - 1 = α + 1 by ring]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr_in, ← riemannLiouvilleIntegral_def,
      show α + 2 = 2 + α by ring,
      ← riemannLiouvilleIntegral_riemannLiouvilleIntegral (by norm_num : (0 : ℝ) < 2) hα hf
        (Ioo_subset_Icc_self hy)]
  rw [continuousOpConv_def, hev.iteratedDeriv_eq 2]
  exact iteratedDeriv_riemannLiouvilleIntegral_nat (n := 2) (by omega)
    (continuousOn_riemannLiouvilleIntegral hα hT_end.le hf) ht

/-- On `(0, T_end)`, `continuousOpConv (fun s ↦ s ^ (α : ℂ)) σ (n + 2) f t` equals the left
Riemann–Liouville fractional derivative `riemannLiouvilleDerivOrder n α 0 f t` for every `α < n`,
`σ > σ₀ > 0`, and `f` continuous on `[0, T_end]`. -/
theorem continuousOpConv_riemannLiouvilleDerivOrder {n : ℕ}
    {α σ₀ σ T_end : ℝ} (hα_hi : α < (n : ℝ))
    (hσ₀ : 0 < σ₀) (hσ : σ₀ < σ) (hT_end : 0 < T_end) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T_end)) {t : ℝ} (ht : t ∈ Ioo 0 T_end) :
    continuousOpConv (fun s : ℂ ↦ s ^ (α : ℂ)) σ (n + 2) f t =
      riemannLiouvilleDerivOrder n α 0 f t := by
  have hnα : 0 < (n : ℝ) - α := sub_pos.mpr hα_hi
  have hker_eq : ∀ u : ℝ, 0 < u →
      bromwichHalfPlaneReal σ (fun s : ℂ ↦ s ^ (α : ℂ) / s ^ (n + 2)) u =
        u ^ (((n : ℝ) + 2 - α) - 1) / Real.Gamma ((n : ℝ) + 2 - α) := by
    intro u hu
    have hcongr : bromwichHalfPlaneReal σ (fun s : ℂ ↦ s ^ (α : ℂ) / s ^ (n + 2)) u =
        bromwichHalfPlaneReal σ (fun s : ℂ ↦ s ^ (-(((n : ℝ) + 2 - α : ℝ) : ℂ))) u := by
      simp only [bromwichHalfPlaneReal_def]
      congr 1
      refine bromwichHalfPlane_congr u fun y ↦ ?_
      set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have hz_re : 0 < z.re := by simpa [z] using hσ₀.trans hσ
      have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_re
      rw [div_eq_mul_inv, ← Complex.cpow_natCast z (n + 2),
        ← Complex.cpow_neg z ((n + 2 : ℕ) : ℂ), ← Complex.cpow_add _ _ hz_ne]
      congr 1; push_cast; ring
    rw [hcongr, bromwichHalfPlaneReal_cpow_neg hσ₀ hσ (β := (n : ℝ) + 2 - α) (by linarith) hu]
  set g : ℝ → ℝ := riemannLiouvilleIntegral ((n : ℝ) - α) 0 f
  have hg_cont : ContinuousOn g (Icc 0 T_end) :=
    continuousOn_riemannLiouvilleIntegral hnα hT_end.le hf
  have hev : (fun y : ℝ ↦ ∫ τ in (0 : ℝ)..y,
        bromwichHalfPlaneReal σ (fun s : ℂ ↦ s ^ (α : ℂ) / s ^ (n + 2)) (y - τ) * f τ) =ᶠ[𝓝 t]
      riemannLiouvilleIntegral 2 0 g := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
    have hcongr_in : EqOn
        (fun τ ↦ bromwichHalfPlaneReal σ (fun s : ℂ ↦ s ^ (α : ℂ) / s ^ (n + 2)) (y - τ) * f τ)
        (fun τ ↦ ((y - τ) ^ (((n : ℝ) + 2 - α) - 1) / Real.Gamma ((n : ℝ) + 2 - α)) • f τ)
        (Ioo 0 y) := by
      intro τ hτ
      dsimp only
      rw [hker_eq (y - τ) (sub_pos.mpr hτ.2), smul_eq_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr_in, ← riemannLiouvilleIntegral_def,
      show (n : ℝ) + 2 - α = 2 + ((n : ℝ) - α) by ring,
      ← riemannLiouvilleIntegral_riemannLiouvilleIntegral (by norm_num : (0 : ℝ) < 2) hnα hf
        (Ioo_subset_Icc_self hy)]
  have hev2 : iteratedDeriv 2
      (fun y : ℝ ↦ ∫ τ in (0 : ℝ)..y,
        bromwichHalfPlaneReal σ (fun s : ℂ ↦ s ^ (α : ℂ) / s ^ (n + 2)) (y - τ) * f τ) =ᶠ[𝓝 t]
      g := by
    have hev_d2 : iteratedDeriv 2
        (fun y : ℝ ↦ ∫ τ in (0 : ℝ)..y,
          bromwichHalfPlaneReal σ (fun s : ℂ ↦ s ^ (α : ℂ) / s ^ (n + 2)) (y - τ) * f τ) =ᶠ[𝓝 t]
        iteratedDeriv 2 (riemannLiouvilleIntegral 2 0 g) := by
      filter_upwards [eventually_eventually_nhds.mpr hev] with y hy
      change (fun y : ℝ ↦ ∫ τ in (0 : ℝ)..y,
          bromwichHalfPlaneReal σ (fun s : ℂ ↦ s ^ (α : ℂ) / s ^ (n + 2)) (y - τ) * f τ) =ᶠ[𝓝 y]
        riemannLiouvilleIntegral 2 0 g at hy
      exact hy.iteratedDeriv_eq 2
    refine hev_d2.trans ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact iteratedDeriv_riemannLiouvilleIntegral_nat (n := 2) (by omega) hg_cont hy
  rw [continuousOpConv_def, riemannLiouvilleDerivOrder_def, iteratedDeriv_eq_iterate,
    Function.iterate_add_apply, ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
  exact hev2.iteratedDeriv_eq n

end Convolutions

/-! ### 3. Banjai–Lubich–Melenk Convergence Theorem and Fractional Corollaries -/

/-- **Banjai–Lubich–Melenk RKCQ Convergence Theorem** (Banjai, Lubich, and Melenk,
*Numer. Math.* 119 (2011), 1–20, Theorem 5):
Let `T` be an `s`-stage Runge–Kutta tableau with classical order `p ≥ 1`, stage order `1 ≤ q ≤ p`,
invertible matrix `A`, `A`-stability, strict stability at infinity `‖R(∞)‖ < 1`, strict stability
`‖R(iy)‖ < 1` on `ℝ \ {0}`, and nodes `c_j ∈ [0, 1]`. Let `K` be holomorphic and Schwarz
conjugate-symmetric on `Re w > σ₀ > 0` with `‖K w‖ ≤ C_K ‖w‖^μ`. For `r > max(p + μ + 1, p, q + 1)`
and `μ + 2 ≤ m ≤ r`, there exist `hbar > 0` and `C > 0` (independent of `f`, `h`, `k`) such that
for all `C^{r+1}([0, T_end])` functions `f` satisfying `f^{(j)}(0) = 0` (`j < r`), all
`h ∈ (0, hbar]`, and all step endpoints `t_{k+1} = (k + 1) h < T_end`,
`|K(∂_t) f(t_{k+1}) - u_{k+1}|` (where `u_{k+1} = rkcqStepEndpoint ... k`) is bounded by
`C h^{\min(p, q + 1 - μ)} (|f^{(r)}(0)| + ∫_0^{t_{k+1}} |f^{(r+1)}|)`. -/
theorem banjaiLubichMelenk_rkcq_convergence {s p q r m : ℕ}
    (T : ButcherTableau s) (hp : 1 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hord : T.IsOrder p) (hstage : T.HasStageOrder q)
    (hA : IsUnit T.matrix.det) (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    (himag : ∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (Complex.I * y)‖ < 1)
    (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1)
    {K : ℂ → ℂ} {σ₀ σ R C_K μ T_end : ℝ}
    (hσ₀ : 0 < σ₀) (hσ : σ₀ < σ) (hR0 : 0 < R) (hR1 : R < 1) (hT_end : 0 < T_end)
    (hK_diff : DifferentiableOn ℂ K {w : ℂ | σ₀ < w.re})
    (hK_conj : ∀ w : ℂ, σ₀ < w.re → K (star w) = star (K w))
    (hC_K : 0 ≤ C_K) (hK_bound : ∀ w : ℂ, σ₀ < w.re → ‖K w‖ ≤ C_K * ‖w‖ ^ μ)
    (hr : max ((p : ℝ) + μ + 1) (max (p : ℝ) ((q : ℝ) + 1)) < (r : ℝ))
    (hm : μ + 2 ≤ (m : ℝ)) (hmr : m ≤ r) :
    ∃ hbar : ℝ, 0 < hbar ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (r + 1) f (Set.Icc 0 T_end) →
        (∀ j < r, iteratedDerivWithin j f (Set.Icc 0 T_end) 0 = 0) →
        ∀ h ∈ Set.Ioc 0 hbar, ∀ k : ℕ, ((k : ℝ) + 1) * h < T_end →
          |continuousOpConv K σ m f (((k : ℝ) + 1) * h) -
              rkcqStepEndpoint T K
                ⟨{w : ℂ | σ₀ < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
                hK_diff R h f k| ≤
            C * h ^ min (p : ℝ) ((q : ℝ) + 1 - μ) *
              (|iteratedDerivWithin r f (Set.Icc 0 T_end) 0| +
                ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
                  |iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ|) := by
  let σ₂ : ℝ := σ₀ + 1
  let σ₁ : ℝ := σ₀ + 2
  have hσ₂ : σ₀ < σ₂ := by dsimp only [σ₂]; linarith
  have hσ₁₂ : σ₂ < σ₁ := by dsimp only [σ₁, σ₂]; linarith
  have hσ₁ : σ₀ < σ₁ := hσ₂.trans hσ₁₂
  have hσ₂_pos : 0 < σ₂ := hσ₀.trans hσ₂
  obtain ⟨h_sp, hh_sp, hsp⟩ :=
    PaperLib.ButcherTableau.exists_step_spectrum_rkcqSymbol_expCircle
      hp hord hA hast hinf himag hσ₀ hσ₂
  obtain ⟨h_tr, hh_tr, C_tr, hC_tr, htr⟩ :=
    PaperLib.NumericalAnalysis.exists_integral_rkcqTransferError_le
      hp hq hqp hord hstage hA hast hinf himag hnodes hσ₀ hσ₁ hK_diff hC_K hK_bound hr
  have hlogR_neg : Real.log R < 0 := Real.log_neg hR0 hR1
  let h_R : ℝ := -Real.log R / (2 * σ₂)
  have hh_R : 0 < h_R := div_pos (neg_pos.mpr hlogR_neg) (by positivity)
  let hbar : ℝ := min h_sp (min h_tr h_R)
  have hbar_pos : 0 < hbar := lt_min hh_sp (lt_min hh_tr hh_R)
  let C : ℝ := (Real.exp (σ₁ * T_end) / (2 * Real.pi)) * C_tr
  have hC_pos : 0 < C := mul_pos (div_pos (Real.exp_pos _) (by positivity)) hC_tr
  have hr1 : 1 ≤ r := by
    have hpr : (p : ℝ) < (r : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hr
    have h1r : (1 : ℝ) < (r : ℝ) := lt_of_le_of_lt (by exact_mod_cast hp) hpr
    exact Nat.le_of_lt (by exact_mod_cast h1r)
  refine ⟨hbar, hbar_pos, C, hC_pos, fun {f} hf hf0 h hh k hlt ↦ ?_⟩
  have hh_sp_mem : h ∈ Set.Ioc 0 h_sp := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
  have hh_tr_mem : h ∈ Set.Ioc 0 h_tr :=
    ⟨hh.1, hh.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hh_R_le : h ≤ h_R := hh.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hR_lt : R < Real.exp (-σ₂ * h) := by
    have hmul : σ₂ * h ≤ -Real.log R / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * σ₂)).mp hh_R_le
      linarith
    have hlog_lt : Real.log R < -σ₂ * h := by linarith
    simpa [Real.exp_log hR0] using Real.exp_lt_exp.mpr hlog_lt
  obtain ⟨hint, hint_le⟩ := htr h hh_tr_mem
  have hspec_cl : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (Real.exp (-σ₂ * h)),
      spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol ζ) ⊆ {w : ℂ | σ₀ < w.re} := fun ζ hζ ↦
    hsp h hh_sp_mem ζ (by simpa [Metric.mem_closedBall, dist_zero_right] using hζ)
  have hstep := PaperLib.NumericalAnalysis.abs_opConv_sub_stepEndpoint_le_integral_transferError
    hr1 hmr hA hinf hnodes hσ₀ hσ hσ₂ hσ₁₂ hR0 hT_end hh.1 hR_lt hK_diff hK_conj hC_K hK_bound hm
    hspec_cl hint hf hf0 hlt
  have hrhs_nn : 0 ≤ |iteratedDerivWithin r f (Set.Icc 0 T_end) 0| +
      ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h), |iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ| :=
    add_nonneg (abs_nonneg _)
      (intervalIntegral.integral_nonneg (by positivity [hh.1]) fun _ _ ↦ abs_nonneg _)
  have hfac_nn : 0 ≤ Real.exp (σ₁ * T_end) / (2 * Real.pi) := by positivity
  simp only [continuousOpConv_def, rkcqStepEndpoint_def, rkcqDiscreteConv_def]
  calc _ ≤ (Real.exp (σ₁ * T_end) / (2 * Real.pi)) *
        (∫ y : ℝ, ‖PaperLib.NumericalAnalysis.rkcqTransferError T K
          ⟨{w : ℂ | σ₀ < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
          hK_diff h ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ /
          ‖(σ₁ : ℂ) + (y : ℂ) * Complex.I‖ ^ (r + 1)) *
        (|iteratedDerivWithin r f (Set.Icc 0 T_end) 0| +
          ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
            |iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ|) := hstep
    _ ≤ (Real.exp (σ₁ * T_end) / (2 * Real.pi)) * (C_tr * h ^ min (p : ℝ) ((q : ℝ) + 1 - μ)) *
        (|iteratedDerivWithin r f (Set.Icc 0 T_end) 0| +
          ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
            |iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ|) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hint_le hfac_nn) hrhs_nn
    _ = C * h ^ min (p : ℝ) ((q : ℝ) + 1 - μ) *
        (|iteratedDerivWithin r f (Set.Icc 0 T_end) 0| +
          ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
            |iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ|) := by
      dsimp only [C]; ring

private lemma rkcqWeightReal_restrict {s : ℕ} {T : ButcherTableau s} {K : ℂ → ℂ}
    {U V : TopologicalSpace.Opens ℂ} (hVU : V ≤ U)
    (hU : DifferentiableOn ℂ K (U : Set ℂ)) (hV : DifferentiableOn ℂ K (V : Set ℂ))
    {R h : ℝ} (hR0 : 0 < R)
    (hspec : ∀ z ∈ Metric.sphere (0 : ℂ) R, spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (V : Set ℂ))
    (n : ℕ) :
    rkcqWeightReal T K V hV R h n = rkcqWeightReal T K U hU R h n := by
  have hk_eq : Set.EqOn
      (fun z ↦ (1 / (z - 0) ^ (n + 1)) • rkcqKernelSymbol T K V hV h z)
      (fun z ↦ (1 / (z - 0) ^ (n + 1)) • rkcqKernelSymbol T K U hU h z)
      (Metric.sphere (0 : ℂ) R) := by
    intro z hz
    dsimp only
    have hV_sub : spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (V : Set ℂ) := hspec z hz
    have hU_sub : spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ) := hV_sub.trans hVU
    rw [rkcqKernelSymbol_eq_of_subset hV_sub, rkcqKernelSymbol_eq_of_subset hU_sub,
      ← TauCeti.HolomorphicFunctions.restrict_of hVU K hU,
      TauCeti.holomorphicCalculusOn_restrict _ hV_sub hVU]
  have hc_eq :
      ∮ z in C(0, R), (1 / (z - 0) ^ (n + 1)) • rkcqKernelSymbol T K V hV h z =
        ∮ z in C(0, R), (1 / (z - 0) ^ (n + 1)) • rkcqKernelSymbol T K U hU h z :=
    circleIntegral.integral_congr hR0.le hk_eq
  rw [rkcqWeightReal_def, rkcqWeightReal_def, rkcqWeight_def, rkcqWeight_def, hc_eq]

private lemma cpow_conj_eq_of_re_pos (c : ℝ) {w : ℂ} (hw : 0 < w.re) :
    (star w) ^ (c : ℂ) = star (w ^ (c : ℂ)) := by
  have hw_arg : Complex.arg w ≠ Real.pi := by
    intro hpi
    have hre : w.re = -‖w‖ := by
      have := Complex.norm_mul_cos_arg w
      rw [hpi, Real.cos_pi, mul_neg_one] at this
      linarith
    have hnn : 0 ≤ ‖w‖ := norm_nonneg w
    linarith
  have hc := congrArg star (Complex.cpow_conj w (c : ℂ) hw_arg).symm
  simpa [Complex.star_def] using hc

private lemma cpow_norm_bound_on_halfPlane (c : ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    DifferentiableOn ℂ (fun w : ℂ ↦ w ^ (c : ℂ)) {w : ℂ | σ₀ < w.re} ∧
      (∀ w : ℂ, σ₀ < w.re → (star w) ^ (c : ℂ) = star (w ^ (c : ℂ))) ∧
      ∀ w : ℂ, σ₀ < w.re → ‖w ^ (c : ℂ)‖ ≤ 1 * ‖w‖ ^ c := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (hσ₀.trans hw))
    exact (differentiableAt_id.cpow (differentiableAt_const _) hslit).differentiableWithinAt
  · intro w hw
    exact cpow_conj_eq_of_re_pos c (hσ₀.trans hw)
  · intro w hw
    have hw_re : 0 < w.re := hσ₀.trans hw
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_re
    rw [one_mul, Complex.norm_cpow_of_ne_zero hw_ne]
    simp

/-- Step-endpoint RKCQ convergence for left Riemann–Liouville fractional integrals `J^α_- f(t)`
(`α > 0`), giving convergence order `min(p, q + 1 + α)` at `t_{k+1} = (k + 1) h` under vanishing
initial derivatives `f^{(j)}(0) = 0` for `j < r` (`r > max(p - α + 1, p, q + 1)`). -/
theorem rkcq_riemannLiouvilleIntegral_convergence {s p q r : ℕ}
    (T : ButcherTableau s) (hp : 1 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hord : T.IsOrder p) (hstage : T.HasStageOrder q)
    (hA : IsUnit T.matrix.det) (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    (himag : ∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (Complex.I * y)‖ < 1)
    (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1)
    {α R T_end : ℝ} (hα : 0 < α) (hR0 : 0 < R) (hR1 : R < 1) (hT_end : 0 < T_end)
    {U : TopologicalSpace.Opens ℂ}
    (hU : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ (-α : ℂ)) (U : Set ℂ))
    (hU_sub : {w : ℂ | (0 : ℝ) < w.re} ⊆ (U : Set ℂ))
    (hr : max ((p : ℝ) - α + 1) (max (p : ℝ) ((q : ℝ) + 1)) < (r : ℝ)) :
    ∃ hbar : ℝ, 0 < hbar ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (r + 1) f (Set.Icc 0 T_end) →
        (∀ j < r, iteratedDerivWithin j f (Set.Icc 0 T_end) 0 = 0) →
        ∀ h ∈ Set.Ioc 0 hbar, ∀ k : ℕ, ((k : ℝ) + 1) * h < T_end →
          |riemannLiouvilleIntegral α 0 f (((k : ℝ) + 1) * h) -
              rkcqStepEndpoint T (fun w : ℂ ↦ w ^ (-α : ℂ)) U hU R h f k| ≤
            C * h ^ min (p : ℝ) ((q : ℝ) + 1 + α) *
              (|iteratedDerivWithin r f (Set.Icc 0 T_end) 0| +
                ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
                  |iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ|) := by
  have ⟨hK_diff, hK_conj, hK_bound⟩ := cpow_norm_bound_on_halfPlane (-α) one_pos
  simp_rw [Complex.ofReal_neg] at hK_diff hK_conj hK_bound
  have hr' : max ((p : ℝ) + (-α) + 1) (max (p : ℝ) ((q : ℝ) + 1)) < (r : ℝ) := by
    simpa [sub_eq_add_neg] using hr
  have hm : -α + 2 ≤ ((2 : ℕ) : ℝ) := by norm_num; linarith
  have hmr : 2 ≤ r := by
    have hqr : ((q : ℝ) + 1) < (r : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hr
    have h1r : (1 : ℝ) < (r : ℝ) := lt_of_le_of_lt (by linarith : (1 : ℝ) ≤ (q : ℝ) + 1) hqr
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast h1r : 1 < r)
  let V : TopologicalSpace.Opens ℂ :=
    ⟨{w : ℂ | (1 : ℝ) < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
  have hV_diff : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ (-α : ℂ)) (V : Set ℂ) := hK_diff
  obtain ⟨hbar₁, hbar₁_pos, C, hC_pos, hconv⟩ := banjaiLubichMelenk_rkcq_convergence T hp hq hqp
    hord hstage hA hast hinf himag hnodes (K := fun w : ℂ ↦ w ^ (-α : ℂ)) (σ₀ := 1) (σ := 2)
    (R := R) (C_K := 1) (μ := -α) (T_end := T_end) (m := 2)
    one_pos one_lt_two hR0 hR1 hT_end hK_diff hK_conj zero_le_one hK_bound hr' hm hmr
  obtain ⟨hbar₂, hbar₂_pos, hspec₂⟩ :=
    ButcherTableau.exists_step_spectrum_rkcqSymbol_subset hA hast hinf hR1 1
  let hbar : ℝ := min hbar₁ hbar₂
  have hbar_pos : 0 < hbar := lt_min hbar₁_pos hbar₂_pos
  refine ⟨hbar, hbar_pos, C, hC_pos, fun {f} hf hf0 h hh k hlt ↦ ?_⟩
  have hh₁ : h ∈ Set.Ioc 0 hbar₁ := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
  have hh₂ : h ∈ Set.Ioc 0 hbar₂ := ⟨hh.1, hh.2.trans (min_le_right _ _)⟩
  have hmain := hconv hf hf0 h hh₁ k hlt
  have ht_mem : ((k : ℝ) + 1) * h ∈ Ioo 0 T_end := ⟨by positivity [hh.1], hlt⟩
  have hcont_op := continuousOpConv_riemannLiouvilleIntegral hα one_pos one_lt_two hT_end
    hf.continuousOn ht_mem
  have hVU : V ≤ U := fun w hw ↦ hU_sub (show (0 : ℝ) < w.re by
    change (1 : ℝ) < w.re at hw; linarith)
  have hw_eq : rkcqStepEndpoint T (fun w : ℂ ↦ w ^ (-α : ℂ)) V hV_diff R h f k =
      rkcqStepEndpoint T (fun w : ℂ ↦ w ^ (-α : ℂ)) U hU R h f k := by
    simp only [rkcqStepEndpoint_def, rkcqDiscreteConv_def]
    refine Finset.sum_congr rfl fun m' _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦
      congrArg _ (Finset.sum_congr rfl fun n' _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_))
    have hsp : ∀ z ∈ Metric.sphere (0 : ℂ) R,
        spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (V : Set ℂ) := fun z hz ↦
      hspec₂ h hh₂ z (Metric.sphere_subset_closedBall hz)
    rw [rkcqWeightReal_restrict hVU hU hV_diff hR0 hsp n']
  rw [hcont_op, show rkcqStepEndpoint T (fun w : ℂ ↦ w ^ (-α : ℂ))
      ⟨{w : ℂ | (1 : ℝ) < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
      hK_diff R h f k = rkcqStepEndpoint T (fun w : ℂ ↦ w ^ (-α : ℂ)) V hV_diff R h f k
    from rfl, hw_eq] at hmain
  simpa only [sub_neg_eq_add] using hmain

/-- Step-endpoint RKCQ convergence for left Riemann–Liouville fractional derivatives `D^α_- f(t)`
(`n - 1 ≤ α < n`, `n ≥ 1`), giving convergence order `min(p, q + 1 - α)` at `t_{k+1} = (k + 1) h`
under vanishing initial derivatives `f^{(j)}(0) = 0` for `j < r`
(`r > max(p + α + 1, p, q + 1)`). -/
theorem rkcq_riemannLiouvilleDeriv_convergence {s p q r n : ℕ}
    (T : ButcherTableau s) (hp : 1 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hord : T.IsOrder p) (hstage : T.HasStageOrder q)
    (hA : IsUnit T.matrix.det) (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    (himag : ∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (Complex.I * y)‖ < 1)
    (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1)
    {α R T_end : ℝ} (hα_lo : (n : ℝ) - 1 ≤ α) (hα_hi : α < (n : ℝ))
    (hR0 : 0 < R) (hR1 : R < 1) (hT_end : 0 < T_end)
    {U : TopologicalSpace.Opens ℂ}
    (hU : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ (α : ℂ)) (U : Set ℂ))
    (hU_sub : {w : ℂ | (0 : ℝ) < w.re} ⊆ (U : Set ℂ))
    (hr : max ((p : ℝ) + α + 1) (max (p : ℝ) ((q : ℝ) + 1)) < (r : ℝ)) :
    ∃ hbar : ℝ, 0 < hbar ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (r + 1) f (Set.Icc 0 T_end) →
        (∀ j < r, iteratedDerivWithin j f (Set.Icc 0 T_end) 0 = 0) →
        ∀ h ∈ Set.Ioc 0 hbar, ∀ k : ℕ, ((k : ℝ) + 1) * h < T_end →
          |riemannLiouvilleDerivOrder n α 0 f (((k : ℝ) + 1) * h) -
              rkcqStepEndpoint T (fun w : ℂ ↦ w ^ (α : ℂ)) U hU R h f k| ≤
            C * h ^ min (p : ℝ) ((q : ℝ) + 1 - α) *
              (|iteratedDerivWithin r f (Set.Icc 0 T_end) 0| +
                ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
                  |iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ|) := by
  have ⟨hK_diff, hK_conj, hK_bound⟩ := cpow_norm_bound_on_halfPlane α one_pos
  have hm : α + 2 ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hmr : n + 2 ≤ r := by
    have hp1 : (n : ℝ) + 1 ≤ (p : ℝ) + α + 1 := by
      have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have hnr : ((n + 1 : ℕ) : ℝ) < (r : ℝ) := by
      push_cast
      exact lt_of_le_of_lt (hp1.trans (le_max_left _ _)) hr
    have hlt : n + 1 < r := by exact_mod_cast hnr
    omega
  let V : TopologicalSpace.Opens ℂ :=
    ⟨{w : ℂ | (1 : ℝ) < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
  have hV_diff : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ (α : ℂ)) (V : Set ℂ) := hK_diff
  obtain ⟨hbar₁, hbar₁_pos, C, hC_pos, hconv⟩ := banjaiLubichMelenk_rkcq_convergence T hp hq hqp
    hord hstage hA hast hinf himag hnodes (K := fun w : ℂ ↦ w ^ (α : ℂ)) (σ₀ := 1) (σ := 2)
    (R := R) (C_K := 1) (μ := α) (T_end := T_end) (m := n + 2)
    one_pos one_lt_two hR0 hR1 hT_end hK_diff hK_conj zero_le_one hK_bound hr hm hmr
  obtain ⟨hbar₂, hbar₂_pos, hspec₂⟩ :=
    ButcherTableau.exists_step_spectrum_rkcqSymbol_subset hA hast hinf hR1 1
  let hbar : ℝ := min hbar₁ hbar₂
  have hbar_pos : 0 < hbar := lt_min hbar₁_pos hbar₂_pos
  refine ⟨hbar, hbar_pos, C, hC_pos, fun {f} hf hf0 h hh k hlt ↦ ?_⟩
  have hh₁ : h ∈ Set.Ioc 0 hbar₁ := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
  have hh₂ : h ∈ Set.Ioc 0 hbar₂ := ⟨hh.1, hh.2.trans (min_le_right _ _)⟩
  have hmain := hconv hf hf0 h hh₁ k hlt
  have ht_mem : ((k : ℝ) + 1) * h ∈ Ioo 0 T_end := ⟨by positivity [hh.1], hlt⟩
  have hcont_op := continuousOpConv_riemannLiouvilleDerivOrder hα_hi one_pos one_lt_two
    hT_end hf.continuousOn ht_mem
  have hVU : V ≤ U := fun w hw ↦ hU_sub (show (0 : ℝ) < w.re by
    change (1 : ℝ) < w.re at hw; linarith)
  have hw_eq : rkcqStepEndpoint T (fun w : ℂ ↦ w ^ (α : ℂ)) V hV_diff R h f k =
      rkcqStepEndpoint T (fun w : ℂ ↦ w ^ (α : ℂ)) U hU R h f k := by
    simp only [rkcqStepEndpoint_def, rkcqDiscreteConv_def]
    refine Finset.sum_congr rfl fun m' _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦
      congrArg _ (Finset.sum_congr rfl fun n' _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_))
    have hsp : ∀ z ∈ Metric.sphere (0 : ℂ) R,
        spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (V : Set ℂ) := fun z hz ↦
      hspec₂ h hh₂ z (Metric.sphere_subset_closedBall hz)
    rw [rkcqWeightReal_restrict hVU hU hV_diff hR0 hsp n']
  rw [hcont_op, show rkcqStepEndpoint T (fun w : ℂ ↦ w ^ (α : ℂ))
      ⟨{w : ℂ | (1 : ℝ) < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
      hK_diff R h f k = rkcqStepEndpoint T (fun w : ℂ ↦ w ^ (α : ℂ)) V hV_diff R h f k
    from rfl, hw_eq] at hmain
  exact hmain

/-! ### 4. Unmarked Base Case and Sharpness Counterexamples (Standard Lean Axioms) -/

private lemma zero_notMem_of_differentiableOn_inv {U : TopologicalSpace.Opens ℂ}
    (hU : DifferentiableOn ℂ (fun w : ℂ ↦ w⁻¹) (U : Set ℂ)) : (0 : ℂ) ∉ (U : Set ℂ) := by
  intro h0
  have hcont : ContinuousAt (fun w : ℂ ↦ w⁻¹) 0 :=
    (hU 0 h0).continuousWithinAt.continuousAt (U.isOpen.mem_nhds h0)
  have hmul : Tendsto (fun w : ℂ ↦ w * w⁻¹) (𝓝 (0 : ℂ)) (𝓝 ((0 : ℂ) * (0 : ℂ)⁻¹)) :=
    tendsto_id.mul hcont.tendsto
  rw [zero_mul] at hmul
  have hne : Tendsto (fun w : ℂ ↦ w * w⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    hmul.mono_left nhdsWithin_le_nhds
  have heq : (fun w : ℂ ↦ w * w⁻¹) =ᶠ[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact mul_inv_cancel₀ hw
  have h10 : Tendsto (fun _ : ℂ ↦ (1 : ℂ)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := hne.congr' heq
  have hne_one : (1 : ℂ) = 0 := tendsto_const_nhds_iff.mp h10
  exact one_ne_zero hne_one

private lemma holomorphicCalculusOn_inv_eq {s : ℕ} {a : Matrix (Fin s) (Fin s) ℂ}
    {U : TopologicalSpace.Opens ℂ} (hU : DifferentiableOn ℂ (fun w : ℂ ↦ w⁻¹) (U : Set ℂ))
    (ha : spectrum ℂ a ⊆ (U : Set ℂ)) :
    TauCeti.holomorphicCalculusOn a U ha (TauCeti.HolomorphicFunctions.of U (·⁻¹) hU) = a⁻¹ := by
  have h0U : (0 : ℂ) ∉ (U : Set ℂ) := zero_notMem_of_differentiableOn_inv hU
  have hid_eq : TauCeti.HolomorphicFunctions.of U id differentiableOn_id *
      TauCeti.HolomorphicFunctions.of U (·⁻¹) hU = 1 := by
    ext w
    have hw0 : w.val ≠ 0 := fun h0 ↦ h0U (h0 ▸ w.property)
    simp [mul_inv_cancel₀ hw0]
  have hmul : a *
      TauCeti.holomorphicCalculusOn a U ha (TauCeti.HolomorphicFunctions.of U (·⁻¹) hU) = 1 := by
    calc a * TauCeti.holomorphicCalculusOn a U ha (TauCeti.HolomorphicFunctions.of U (·⁻¹) hU)
        = TauCeti.holomorphicCalculusOn a U ha
            (TauCeti.HolomorphicFunctions.of U id differentiableOn_id) *
            TauCeti.holomorphicCalculusOn a U ha
              (TauCeti.HolomorphicFunctions.of U (·⁻¹) hU) := by
          rw [TauCeti.holomorphicCalculusOn_id]
      _ = TauCeti.holomorphicCalculusOn a U ha
            (TauCeti.HolomorphicFunctions.of U id differentiableOn_id *
              TauCeti.HolomorphicFunctions.of U (·⁻¹) hU) := (map_mul _ _ _).symm
      _ = 1 := by rw [hid_eq, map_one]
  exact (Matrix.inv_eq_right_inv hmul).symm

private lemma iteratedDeriv_one_sub_inv :
    ∀ k : ℕ, iteratedDeriv k (fun z : ℂ ↦ (1 - z)⁻¹) 0 = (k.factorial : ℂ)
  | 0 => by simp
  | m + 1 => by
    have h1z : ContinuousAt (fun z : ℂ ↦ 1 - z) (0 : ℂ) := by fun_prop
    have hne0 : (fun z : ℂ ↦ 1 - z) (0 : ℂ) ≠ 0 := by norm_num
    have h_id : (fun z : ℂ ↦ (1 - z) * (1 - z)⁻¹) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
      filter_upwards [h1z.eventually_ne hne0] with z hz
      exact mul_inv_cancel₀ hz
    have hcd1 : ContDiffAt ℂ (m + 1) (fun z : ℂ ↦ 1 - z) 0 := by fun_prop
    have hcd2 : ContDiffAt ℂ (m + 1) (fun z : ℂ ↦ (1 - z)⁻¹) 0 :=
      (contDiffAt_const.sub contDiffAt_id).inv (by norm_num)
    have hmul := iteratedDeriv_mul (n := m + 1) hcd1 hcd2
    have h1 : iteratedDeriv (m + 1) (fun z : ℂ ↦ (1 - z) * (1 - z)⁻¹) 0 = 0 := by
      rw [h_id.iteratedDeriv_eq (m + 1), iteratedDeriv_const]; simp
    rw [show ((fun z : ℂ ↦ 1 - z) * fun z ↦ (1 - z)⁻¹) =
        fun z ↦ (1 - z) * (1 - z)⁻¹ from rfl, h1] at hmul
    have h0_v : iteratedDeriv 0 (fun z : ℂ ↦ 1 - z) 0 = 1 := by simp
    have h1_v : iteratedDeriv 1 (fun z : ℂ ↦ 1 - z) 0 = -1 := by
      have hd : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) 0 := (hasDerivAt_id (0 : ℂ)).const_sub 1
      simp [iteratedDeriv_one, hd.deriv]
    have hge2 : ∀ j ≥ 2, iteratedDeriv j (fun z : ℂ ↦ 1 - z) 0 = 0 := by
      intro j hj
      rcases j with _ | _ | j
      · omega
      · omega
      · have hder : deriv (fun z : ℂ ↦ 1 - z) = fun _ ↦ (-1 : ℂ) := funext fun z ↦
          ((hasDerivAt_id z).const_sub (1 : ℂ)).deriv
        rw [iteratedDeriv_succ', hder, iteratedDeriv_const]; simp
    rw [Finset.sum_range_succ', h0_v, Nat.choose_zero_right, Nat.cast_one,
      one_mul, one_mul, Nat.sub_zero, Finset.sum_range_succ',
      show m + 1 - (0 + 1) = m by omega, h1_v] at hmul
    have hrest : (∑ x ∈ Finset.range m,
        ((m + 1).choose (x + 1 + 1) : ℂ) * iteratedDeriv (x + 1 + 1) (fun z : ℂ ↦ 1 - z) 0 *
          iteratedDeriv (m + 1 - (x + 1 + 1)) (fun z ↦ (1 - z)⁻¹) 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [hge2 (x + 1 + 1) (by omega), mul_zero, zero_mul]
    rw [hrest, zero_add, Nat.choose_one_right] at hmul
    have heq : iteratedDeriv (m + 1) (fun z : ℂ ↦ (1 - z)⁻¹) 0 =
        ((m + 1 : ℕ) : ℂ) * iteratedDeriv m (fun z : ℂ ↦ (1 - z)⁻¹) 0 := by
      linear_combination -hmul
    rw [heq, iteratedDeriv_one_sub_inv m, Nat.factorial_succ]; push_cast; ring

private lemma iteratedDeriv_z_div_one_sub {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (fun z : ℂ ↦ z / (1 - z)) 0 = (n.factorial : ℂ) := by
  have h1z : ContinuousAt (fun z : ℂ ↦ 1 - z) (0 : ℂ) := by fun_prop
  have hne0 : (fun z : ℂ ↦ 1 - z) (0 : ℂ) ≠ 0 := by norm_num
  have hev : (fun z : ℂ ↦ z / (1 - z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (1 - z)⁻¹ - 1 := by
    filter_upwards [h1z.eventually_ne hne0] with z hz
    field_simp [hz]; ring
  have hcd_inv : ContDiffAt ℂ n (fun z : ℂ ↦ (1 - z)⁻¹) 0 :=
    (contDiffAt_const.sub contDiffAt_id).inv (by norm_num)
  have hev_sub : iteratedDeriv n (fun z : ℂ ↦ (1 - z)⁻¹ - 1) 0 =
      iteratedDeriv n (fun z : ℂ ↦ (1 - z)⁻¹) 0 := by
    rw [show (fun z : ℂ ↦ (1 - z)⁻¹ - 1) = (fun z ↦ (1 - z)⁻¹) - fun _ ↦ 1 from rfl,
      iteratedDeriv_sub hcd_inv contDiffAt_const, iteratedDeriv_const]
    have h0 : n ≠ 0 := by omega
    simp [h0]
  rw [hev.iteratedDeriv_eq n, hev_sub, iteratedDeriv_one_sub_inv n]

/-- Explicit RKCQ real weights for `K(s) = s⁻¹`: `W_0 = h A` and `W_n = h 1 bᵀ` (`n ≥ 1`) for
any invertible `A`-stable Runge–Kutta tableau with `‖R(∞)‖ < 1`. -/
theorem rkcqWeightReal_inv_eq {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {U : TopologicalSpace.Opens ℂ} (hU : DifferentiableOn ℂ (fun w : ℂ ↦ w⁻¹) (U : Set ℂ))
    (hU_sub : {w : ℂ | (0 : ℝ) < w.re} ⊆ (U : Set ℂ))
    {R h : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hh : 0 < h) (n : ℕ) :
    rkcqWeightReal T (fun w : ℂ ↦ w⁻¹) U hU R h n =
      if n = 0 then h • T.matrix else h • Matrix.vecMulVec (fun _ ↦ 1) T.weights := by
  let r₀ : ℝ := (R + 1) / 2
  have hRr : R < r₀ := by dsimp only [r₀]; linarith
  have hr1 : r₀ < 1 := by dsimp only [r₀]; linarith
  have hspec : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ) := fun z hz ↦
    (ButcherTableau.spectrum_rkcqSymbol_subset_of_nonpos hA hast hinf hr1 le_rfl hh
      (Metric.ball_subset_closedBall hz)).trans hU_sub
  have hev : rkcqKernelSymbol T (fun w : ℂ ↦ w⁻¹) U hU h =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (h : ℂ) • T.rkcqPencil z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (hR0.trans hRr)] with z hz
    have hz1 : ‖z‖ < 1 := lt_of_lt_of_le (by simpa [Metric.mem_ball] using hz) hr1.le
    rw [rkcqKernelSymbol_eq_of_subset (hspec z hz), holomorphicCalculusOn_inv_eq hU]
    have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hh_ne, one_smul,
      ButcherTableau.rkcqSymbol_mul_rkcqPencil hA hinf hz1]
  have hw_c : rkcqWeight T (fun w : ℂ ↦ w⁻¹) U hU R h n =
      ((n.factorial : ℂ)⁻¹) • iteratedDeriv n (fun z ↦ (h : ℂ) • T.rkcqPencil z) 0 := by
    rw [rkcqWeight_eq_iteratedDeriv hA hinf hU hR0 hRr hr1.le hspec n, hev.iteratedDeriv_eq n]
  rw [rkcqWeightReal_def, hw_c]
  have hcoeff_cd : ContDiffAt ℂ n (fun z : ℂ ↦ (h : ℂ) * (z / (1 - z))) 0 :=
    contDiffAt_const.mul (contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) (by norm_num))
  let M_w : Matrix (Fin s) (Fin s) ℂ :=
    Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℂ)) T.complexWeights
  have hfun : (fun z : ℂ ↦ (h : ℂ) • T.rkcqPencil z) =
      (fun _ ↦ (h : ℂ) • T.complexMatrix) +
        fun z : ℂ ↦ ((h : ℂ) * (z / (1 - z))) • M_w := by
    ext z i j
    simp [M_w, ButcherTableau.rkcqPencil_def]
    ring
  have hcd2 : ContDiffAt ℂ n (fun z : ℂ ↦ ((h : ℂ) * (z / (1 - z))) • M_w) 0 :=
    hcoeff_cd.smul (contDiffAt_const : ContDiffAt ℂ n (fun _ : ℂ ↦ M_w) 0)
  rw [hfun, iteratedDeriv_add contDiffAt_const hcd2, iteratedDeriv_smul_const hcoeff_cd M_w]
  cases n with
  | zero =>
    ext i j
    simp [ButcherTableau.complexMatrix_apply]
  | succ m =>
    have hconst0 : iteratedDeriv (m + 1) (fun _ : ℂ ↦ (h : ℂ) • T.complexMatrix) 0 = 0 := by
      simp [iteratedDeriv_const]
    have hderiv_z := iteratedDeriv_z_div_one_sub (n := m + 1) (by omega)
    rw [hconst0, zero_add, iteratedDeriv_const_mul_field, hderiv_z, smul_smul]
    have hfact_ne : (((m + 1).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsc : (((m + 1).factorial : ℂ)⁻¹) * ((h : ℂ) * ((m + 1).factorial : ℂ)) = (h : ℂ) := by
      field_simp [hfact_ne]
    rw [hsc]
    ext i j
    simp [M_w, Matrix.vecMulVec_apply, ButcherTableau.complexWeights_apply]

private lemma abs_integral_sub_trapezoid_le {a b M₂ : ℝ} {S : Set ℝ} (hab : a ≤ b)
    (hab_sub : Icc a b ⊆ S) (hS : UniqueDiffOn ℝ S) (hM₂_nn : 0 ≤ M₂)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f S)
    (hM₂ : ∀ x ∈ Icc a b, |iteratedDerivWithin 2 f S x| ≤ M₂) :
    |(∫ x in a..b, f x) - ((b - a) / 2) * (f a + f b)| ≤ ((b - a) ^ 3 / 8) * M₂ := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  let f₁ : ℝ → ℝ := derivWithin f S
  let f₂ : ℝ → ℝ := derivWithin f₁ S
  have hf₁_cd : ContDiffOn ℝ 1 f₁ S := hf.derivWithin hS (by norm_num)
  have hf₁_cont : ContinuousOn f₁ (Icc a b) :=
    (hf.continuousOn_derivWithin hS (by norm_num)).mono hab_sub
  have hf₂_cont : ContinuousOn f₂ (Icc a b) :=
    (hf₁_cd.continuousOn_derivWithin hS (by norm_num)).mono hab_sub
  let F : ℝ → ℝ := fun x ↦ (x - a) * (x - b) * f₁ x - (2 * x - a - b) * f x
  have hF_cont : ContinuousOn F (Icc a b) :=
    ((((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_id.sub continuousOn_const)).mul hf₁_cont).sub
      (((continuousOn_const.mul continuousOn_id).sub continuousOn_const |>.sub
        continuousOn_const).mul (hf.continuousOn.mono hab_sub)))
  have hF_deriv : ∀ x ∈ Ioo a b,
      HasDerivAt F ((x - a) * (x - b) * f₂ x - 2 * f x) x := fun x hx ↦ by
    have hmem : x ∈ S := hab_sub (Ioo_subset_Icc_self hx)
    have hnhds : S ∈ 𝓝 x := mem_of_superset (Icc_mem_nhds hx.1 hx.2) hab_sub
    have hdf : HasDerivAt f (f₁ x) x :=
      ((hf.differentiableOn (by norm_num) x hmem).hasDerivWithinAt).hasDerivAt hnhds
    have hdf₁ : HasDerivAt f₁ (f₂ x) x :=
      ((hf₁_cd.differentiableOn (by norm_num) x hmem).hasDerivWithinAt).hasDerivAt hnhds
    have hpoly1 : HasDerivAt (fun t : ℝ ↦ (t - a) * (t - b)) (2 * x - a - b) x := by
      have hd := ((hasDerivAt_id x).sub_const a).mul ((hasDerivAt_id x).sub_const b)
      refine hd.congr_deriv ?_
      dsimp only [id]; ring
    have hpoly2 : HasDerivAt (fun t : ℝ ↦ 2 * t - a - b) 2 x := by
      have hd := (((hasDerivAt_id x).const_mul 2).sub_const a).sub_const b
      simpa using hd
    have htot := (hpoly1.mul hdf₁).sub (hpoly2.mul hdf)
    refine htot.congr_deriv ?_
    ring
  have hint_a : IntervalIntegrable (fun x ↦ (x - a) * (x - b) * f₂ x) volume a b :=
    (((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_id.sub continuousOn_const)).mul hf₂_cont).intervalIntegrable_of_Icc hab
  have hint_b : IntervalIntegrable (fun x ↦ 2 * f x) volume a b :=
    (continuousOn_const.mul (hf.continuousOn.mono hab_sub)).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont hF_deriv
    (hint_a.sub hint_b)
  have hFb : F b = -(b - a) * f b := by simp only [F, sub_self, mul_zero, zero_mul, zero_sub]; ring
  have hFa : F a = (b - a) * f a := by simp only [F, sub_self, zero_mul, zero_sub]; ring
  rw [hFb, hFa, intervalIntegral.integral_sub hint_a hint_b,
    intervalIntegral.integral_const_mul] at hftc
  have hident : (∫ x in a..b, f x) - ((b - a) / 2) * (f a + f b) =
      (1 / 2) * ∫ x in a..b, (x - a) * (x - b) * f₂ x := by
    linarith
  rw [hident, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hbound_quad : ∀ x ∈ Ioo a b, |(x - a) * (x - b) * f₂ x| ≤ ((b - a) ^ 2 / 4) * M₂ := by
    intro x hx
    have hx_mem : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hprod_le : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((x - a) - (b - x))]
    have hf2_le : |f₂ x| ≤ M₂ := by
      have heq_f2 : f₂ x = iteratedDerivWithin 2 f S x := by
        dsimp only [f₂, f₁]
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      rw [heq_f2]
      exact hM₂ x hx_mem
    have habs_poly : |(x - a) * (x - b)| = (x - a) * (b - x) := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hx.1.le),
        show x - b = -(b - x) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr hx.2.le)]
    rw [abs_mul, habs_poly]
    exact mul_le_mul hprod_le hf2_le (abs_nonneg _) (by positivity)
  have hint_bound : |∫ x in a..b, (x - a) * (x - b) * f₂ x| ≤ ((b - a) ^ 2 / 4) * M₂ * (b - a) := by
    have h1 : ‖∫ x in a..b, (x - a) * (x - b) * f₂ x‖ ≤ ((b - a) ^ 2 / 4) * M₂ * |b - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [uIoc_of_le hab] at hx
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · simp only [sub_self, mul_zero, zero_mul, norm_zero]; positivity
      · exact hbound_quad x ⟨hx.1, hlt⟩
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h1
  calc (1 / 2) * |∫ x in a..b, (x - a) * (x - b) * f₂ x|
      ≤ (1 / 2) * (((b - a) ^ 2 / 4) * M₂ * (b - a)) :=
        mul_le_mul_of_nonneg_left hint_bound (by norm_num)
    _ = ((b - a) ^ 3 / 8) * M₂ := by ring

/-- **Unmarked Base Case (Standard Lean Axioms)**:
For `K(s) = s⁻¹` (`riemannLiouvilleIntegral 1 0 f t = ∫_0^t f`), RKCQ based on the 2-stage
Lobatto IIIC tableau converges unconditionally at order `O(h^2)` on `C^2([0, T_end])` without
invoking `banjaiLubichMelenk_rkcq_convergence` or requiring initial derivative vanishing. -/
theorem rkcq_inv_convergence_lobattoIIIC2 {R T_end : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hT_end : 0 < T_end) {U : TopologicalSpace.Opens ℂ}
    (hU : DifferentiableOn ℂ (fun w : ℂ ↦ w⁻¹) (U : Set ℂ))
    (hU_sub : {w : ℂ | (0 : ℝ) < w.re} ⊆ (U : Set ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → ℝ} {M₁ M₂ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ →
      ContDiffOn ℝ 2 f (Set.Icc 0 T_end) →
      (∀ τ ∈ Set.Icc 0 T_end, |derivWithin f (Set.Icc 0 T_end) τ| ≤ M₁) →
      (∀ τ ∈ Set.Icc 0 T_end, |iteratedDerivWithin 2 f (Set.Icc 0 T_end) τ| ≤ M₂) →
      ∀ {h : ℝ}, 0 < h → ∀ (k : ℕ) (i : Fin 2),
        ((k : ℝ) + 1) * h ≤ T_end →
        |riemannLiouvilleIntegral 1 0 f
              ((k : ℝ) * h + ButcherTableau.lobattoIIIC2Tableau.nodes i * h) -
            rkcqDiscreteConv ButcherTableau.lobattoIIIC2Tableau
              (fun w : ℂ ↦ w⁻¹) U hU R h f k i| ≤
          C * h ^ 2 * (M₁ + M₂) := by
  let T := ButcherTableau.lobattoIIIC2Tableau
  have hA := ButcherTableau.lobattoIIIC2Tableau_isUnit_det
  have hast := ButcherTableau.lobattoIIIC2Tableau_isAStable
  have hinf : ‖T.stabilityAtInfinity‖ < 1 := by
    rw [ButcherTableau.lobattoIIIC2Tableau_stabilityAtInfinity]
    norm_num
  let C : ℝ := max 1 (T_end + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu_T : UniqueDiffOn ℝ (Icc 0 T_end) := uniqueDiffOn_Icc hT_end
  refine ⟨C, hC_pos, fun {f M₁ M₂} hM₁_nn hM₂_nn hf hM₁ hM₂ {h} hh k i hkh ↦ ?_⟩
  have hw0 : rkcqWeightReal T (fun w : ℂ ↦ w⁻¹) U hU R h 0 = h • T.matrix := by
    simpa using rkcqWeightReal_inv_eq hA hast hinf hU hU_sub hR0 hR1 hh 0
  have hw_succ : ∀ m : ℕ, rkcqWeightReal T (fun w : ℂ ↦ w⁻¹) U hU R h (m + 1) =
      h • Matrix.vecMulVec (fun _ ↦ 1) T.weights := fun m ↦ by
    simpa using rkcqWeightReal_inv_eq hA hast hinf hU hU_sub hR0 hR1 hh (m + 1)
  have hconv_split :
      (∑ n ∈ Finset.range (k + 1), ∑ j : Fin 2,
        rkcqWeightReal T (fun w : ℂ ↦ w⁻¹) U hU R h n i j *
          f (((k - n : ℕ) : ℝ) * h + T.nodes j * h)) =
      (∑ j : Fin 2, (h * T.matrix i j) * f ((k : ℝ) * h + T.nodes j * h)) +
        ∑ m ∈ Finset.range k,
          (h / 2) * (f ((m : ℝ) * h) + f (((m + 1 : ℕ) : ℝ) * h)) := by
    rw [Finset.sum_range_succ']
    have htail : (∑ m ∈ Finset.range k, ∑ j : Fin 2,
          rkcqWeightReal T (fun w : ℂ ↦ w⁻¹) U hU R h (m + 1) i j *
            f (((k - (m + 1) : ℕ) : ℝ) * h + T.nodes j * h)) =
        ∑ m ∈ Finset.range k, (h / 2) * (f ((m : ℝ) * h) + f (((m + 1 : ℕ) : ℝ) * h)) := by
      have hreflect : (∑ m ∈ Finset.range k, ∑ j : Fin 2,
            rkcqWeightReal T (fun w : ℂ ↦ w⁻¹) U hU R h (m + 1) i j *
              f (((k - (m + 1) : ℕ) : ℝ) * h + T.nodes j * h)) =
          ∑ m ∈ Finset.range k, ∑ j : Fin 2,
            rkcqWeightReal T (fun w : ℂ ↦ w⁻¹) U hU R h (k - m) i j *
              f ((m : ℝ) * h + T.nodes j * h) := by
        rw [← Finset.sum_range_reflect (fun m ↦ ∑ j : Fin 2,
          rkcqWeightReal T (fun w : ℂ ↦ w⁻¹) U hU R h (m + 1) i j *
            f (((k - (m + 1) : ℕ) : ℝ) * h + T.nodes j * h)) k]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmk : m < k := Finset.mem_range.mp hm
        have h1 : k - 1 - m + 1 = k - m := by omega
        have h2 : k - (k - m) = m := by omega
        rw [h1, h2]
      rw [hreflect]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m < k := Finset.mem_range.mp hm
      have hkm : k - m = (k - m - 1) + 1 := by omega
      rw [hkm, hw_succ, Fin.sum_univ_two]
      simp only [T, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        ButcherTableau.lobattoIIIC2Tableau_weights_apply,
        ButcherTableau.lobattoIIIC2Tableau_nodes_zero,
        ButcherTableau.lobattoIIIC2Tableau_nodes_one, zero_mul, add_zero, one_mul]
      have harg : (m : ℝ) * h + h = ((m + 1 : ℕ) : ℝ) * h := by push_cast; ring
      rw [harg]
      ring
    rw [htail, hw0]
    simp only [Nat.sub_zero, Matrix.smul_apply, smul_eq_mul]
    rw [add_comm]
  have htrap_sum : ∀ N : ℕ, ((N : ℝ) * h ≤ T_end) →
      |(∫ x in (0 : ℝ)..((N : ℝ) * h), f x) -
          ∑ m ∈ Finset.range N, (h / 2) * (f ((m : ℝ) * h) + f (((m + 1 : ℕ) : ℝ) * h))| ≤
        (N : ℝ) * (h ^ 3 / 8) * M₂ := by
    intro N hNT
    induction N with
    | zero => simp
    | succ N ih =>
      have hNT' : (N : ℝ) * h ≤ T_end := by push_cast at hNT; nlinarith [hh]
      have hsub_icc : Icc ((N : ℝ) * h) (((N + 1 : ℕ) : ℝ) * h) ⊆ Icc 0 T_end := fun x hx ↦
        ⟨le_trans (by positivity) hx.1, le_trans hx.2 hNT⟩
      have hsub_icc0 : Icc (0 : ℝ) ((N : ℝ) * h) ⊆ Icc 0 T_end := fun x hx ↦
        ⟨hx.1, le_trans hx.2 hNT'⟩
      have hint1 : IntervalIntegrable f volume 0 ((N : ℝ) * h) :=
        (hf.continuousOn.mono hsub_icc0).intervalIntegrable_of_Icc (by positivity)
      have hint2 : IntervalIntegrable f volume ((N : ℝ) * h) (((N + 1 : ℕ) : ℝ) * h) :=
        (hf.continuousOn.mono hsub_icc).intervalIntegrable_of_Icc (by
          push_cast; nlinarith [hh])
      have hsplit_int : (∫ x in (0 : ℝ)..(((N + 1 : ℕ) : ℝ) * h), f x) =
          (∫ x in (0 : ℝ)..((N : ℝ) * h), f x) +
            ∫ x in ((N : ℝ) * h)..(((N + 1 : ℕ) : ℝ) * h), f x :=
        (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have hstep_le : |(∫ x in ((N : ℝ) * h)..(((N + 1 : ℕ) : ℝ) * h), f x) -
            (h / 2) * (f ((N : ℝ) * h) + f (((N + 1 : ℕ) : ℝ) * h))| ≤
          (h ^ 3 / 8) * M₂ := by
        have hlen : (((N + 1 : ℕ) : ℝ) * h - (N : ℝ) * h) = h := by push_cast; ring
        have hb := abs_integral_sub_trapezoid_le (by push_cast; nlinarith [hh])
          hsub_icc hu_T hM₂_nn hf (fun x hx ↦ hM₂ x (hsub_icc hx))
        rwa [hlen] at hb
      rw [hsplit_int, Finset.sum_range_succ]
      have hrearr : ((∫ x in (0 : ℝ)..((N : ℝ) * h), f x) +
            ∫ x in ((N : ℝ) * h)..(((N + 1 : ℕ) : ℝ) * h), f x) -
            ((∑ m ∈ Finset.range N, (h / 2) * (f ((m : ℝ) * h) + f (((m + 1 : ℕ) : ℝ) * h))) +
              (h / 2) * (f ((N : ℝ) * h) + f (((N + 1 : ℕ) : ℝ) * h))) =
          ((∫ x in (0 : ℝ)..((N : ℝ) * h), f x) -
            ∑ m ∈ Finset.range N, (h / 2) * (f ((m : ℝ) * h) + f (((m + 1 : ℕ) : ℝ) * h))) +
          ((∫ x in ((N : ℝ) * h)..(((N + 1 : ℕ) : ℝ) * h), f x) -
            (h / 2) * (f ((N : ℝ) * h) + f (((N + 1 : ℕ) : ℝ) * h))) := by ring
      rw [hrearr]
      calc |_ + _| ≤ |(∫ x in (0 : ℝ)..((N : ℝ) * h), f x) -
              ∑ m ∈ Finset.range N, (h / 2) * (f ((m : ℝ) * h) + f (((m + 1 : ℕ) : ℝ) * h))| +
            |(∫ x in ((N : ℝ) * h)..(((N + 1 : ℕ) : ℝ) * h), f x) -
              (h / 2) * (f ((N : ℝ) * h) + f (((N + 1 : ℕ) : ℝ) * h))| := abs_add_le _ _
        _ ≤ (N : ℝ) * (h ^ 3 / 8) * M₂ + (h ^ 3 / 8) * M₂ := add_le_add (ih hNT') hstep_le
        _ = ((N + 1 : ℕ) : ℝ) * (h ^ 3 / 8) * M₂ := by push_cast; ring
  have hrl_eq : ∀ t : ℝ, 0 ≤ t → riemannLiouvilleIntegral 1 0 f t = ∫ x in (0 : ℝ)..t, f x := by
    intro t ht
    rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht]
  have hk_le_T : (k : ℝ) * h ≤ T_end := by nlinarith [hh]
  have hC_bound : T_end * h ^ 2 * M₂ ≤ C * h ^ 2 * (M₁ + M₂) := by
    have hTC : T_end ≤ C := le_trans (by linarith) (le_max_right 1 (T_end + 1))
    calc T_end * h ^ 2 * M₂ ≤ C * h ^ 2 * M₂ := by gcongr
      _ ≤ C * h ^ 2 * (M₁ + M₂) := by
        have hch : 0 ≤ C * h ^ 2 := by positivity
        nlinarith
  have hkh_mem_sub : Icc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) ⊆ Icc 0 T_end := fun x hx ↦
    ⟨le_trans (by positivity) hx.1, le_trans hx.2 (by push_cast; exact hkh)⟩
  have hi_cases : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi_cases with rfl | rfl
  · have ht0 : 0 ≤ (k : ℝ) * h + T.nodes 0 * h := by
      simp only [T, ButcherTableau.lobattoIIIC2Tableau_nodes_zero, zero_mul, add_zero]; positivity
    rw [hrl_eq _ ht0, rkcqDiscreteConv_def, hconv_split]
    simp only [T, ButcherTableau.lobattoIIIC2Tableau, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, Matrix.of_apply,
      add_zero, zero_mul]
    have hdiff_bound : |(h / 2) * (f ((k : ℝ) * h) - f (((k + 1 : ℕ) : ℝ) * h))| ≤
        (1 / 2) * h ^ 2 * M₁ := by
      have hftc : f (((k + 1 : ℕ) : ℝ) * h) - f ((k : ℝ) * h) =
          ∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), derivWithin f (Icc 0 T_end) x := by
        refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by push_cast; nlinarith [hh])
          (hf.continuousOn.mono hkh_mem_sub) (fun x hx ↦ ?_)
          (((hf.continuousOn_derivWithin hu_T (by norm_num)).mono
            hkh_mem_sub).intervalIntegrable_of_Icc (by push_cast; nlinarith [hh]))).symm
        have hxS : x ∈ Icc 0 T_end := hkh_mem_sub (Ioo_subset_Icc_self hx)
        have hnhds : Icc 0 T_end ∈ 𝓝 x :=
          mem_of_superset (Icc_mem_nhds hx.1 hx.2) hkh_mem_sub
        exact ((hf.differentiableOn (by norm_num) x hxS).hasDerivWithinAt).hasDerivAt hnhds
      have hstep : |f ((k : ℝ) * h) - f (((k + 1 : ℕ) : ℝ) * h)| ≤ M₁ * h := by
        rw [abs_sub_comm, hftc]
        have hnorm : ‖∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h),
            derivWithin f (Icc 0 T_end) x‖ ≤
            M₁ * |(((k + 1 : ℕ) : ℝ) * h) - (k : ℝ) * h| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
          rw [uIoc_of_le (by push_cast; nlinarith [hh])] at hx
          exact hM₁ x (hkh_mem_sub (Ioc_subset_Icc_self hx))
        have hlen : |(((k + 1 : ℕ) : ℝ) * h) - (k : ℝ) * h| = h := by
          push_cast; rw [show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring, abs_of_pos hh]
        rwa [Real.norm_eq_abs, hlen] at hnorm
      rw [abs_mul, abs_of_pos (by linarith : 0 < h / 2)]
      calc (h / 2) * |f ((k : ℝ) * h) - f (((k + 1 : ℕ) : ℝ) * h)|
          ≤ (h / 2) * (M₁ * h) := mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (1 / 2) * h ^ 2 * M₁ := by ring
    have hsplit : (∫ x in (0 : ℝ)..((k : ℝ) * h), f x) -
          (((h * (1 / 2)) * f ((k : ℝ) * h) + (h * (-1 / 2)) * f ((k : ℝ) * h + 1 * h)) +
            ∑ m ∈ Finset.range k, (h / 2) * (f ((m : ℝ) * h) + f (((m + 1 : ℕ) : ℝ) * h))) =
        ((∫ x in (0 : ℝ)..((k : ℝ) * h), f x) -
          ∑ m ∈ Finset.range k, (h / 2) * (f ((m : ℝ) * h) + f (((m + 1 : ℕ) : ℝ) * h))) -
          (h / 2) * (f ((k : ℝ) * h) - f (((k + 1 : ℕ) : ℝ) * h)) := by
      have harg : (k : ℝ) * h + 1 * h = ((k + 1 : ℕ) : ℝ) * h := by push_cast; ring
      rw [harg]; ring
    rw [hsplit]
    have hk_bound : (k : ℝ) * (h ^ 3 / 8) * M₂ ≤ T_end * h ^ 2 * M₂ := by
      calc (k : ℝ) * (h ^ 3 / 8) * M₂ = ((k : ℝ) * h / 8) * h ^ 2 * M₂ := by ring
        _ ≤ T_end * h ^ 2 * M₂ := by
          have : (k : ℝ) * h / 8 ≤ T_end := by linarith
          gcongr
    calc |_ - _| ≤ |(∫ x in (0 : ℝ)..((k : ℝ) * h), f x) -
            ∑ m ∈ Finset.range k, (h / 2) * (f ((m : ℝ) * h) + f (((m + 1 : ℕ) : ℝ) * h))| +
          |(h / 2) * (f ((k : ℝ) * h) - f (((k + 1 : ℕ) : ℝ) * h))| := abs_sub _ _
      _ ≤ (k : ℝ) * (h ^ 3 / 8) * M₂ + (1 / 2) * h ^ 2 * M₁ :=
          add_le_add (htrap_sum k hk_le_T) hdiff_bound
      _ ≤ T_end * h ^ 2 * M₂ + 1 * h ^ 2 * M₁ := by
          gcongr; norm_num
      _ ≤ C * h ^ 2 * M₂ + C * h ^ 2 * M₁ := by
          have hTC : T_end ≤ C := le_trans (by linarith) (le_max_right 1 (T_end + 1))
          have h1C : 1 ≤ C := le_max_left _ _
          gcongr
      _ = C * h ^ 2 * (M₁ + M₂) := by ring
  · have ht1 : 0 ≤ (k : ℝ) * h + T.nodes 1 * h := by
      simp only [T, ButcherTableau.lobattoIIIC2Tableau_nodes_one, one_mul]; positivity
    rw [hrl_eq _ ht1, rkcqDiscreteConv_def, hconv_split]
    simp only [T, ButcherTableau.lobattoIIIC2Tableau, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, Matrix.of_apply]
    have hsum_eq : ((h * (1 / 2)) * f ((k : ℝ) * h + 0 * h) +
          (h * (1 / 2)) * f ((k : ℝ) * h + 1 * h)) +
          ∑ m ∈ Finset.range k, (h / 2) * (f ((m : ℝ) * h) + f (((m + 1 : ℕ) : ℝ) * h)) =
        ∑ m ∈ Finset.range (k + 1), (h / 2) * (f ((m : ℝ) * h) + f (((m + 1 : ℕ) : ℝ) * h)) := by
      rw [Finset.sum_range_succ, add_comm]
      have harg : (k : ℝ) * h + 1 * h = ((k + 1 : ℕ) : ℝ) * h := by push_cast; ring
      simp only [zero_mul, add_zero]
      rw [harg]
      ring
    have ht1_eq : (k : ℝ) * h + 1 * h = ((k + 1 : ℕ) : ℝ) * h := by push_cast; ring
    rw [hsum_eq, ht1_eq]
    have htr := htrap_sum (k + 1) (by push_cast; exact hkh)
    have hkh_bound : ((k + 1 : ℕ) : ℝ) * (h ^ 3 / 8) * M₂ ≤ C * h ^ 2 * (M₁ + M₂) := by
      calc ((k + 1 : ℕ) : ℝ) * (h ^ 3 / 8) * M₂
          = ((((k : ℝ) + 1) * h) / 8) * h ^ 2 * M₂ := by push_cast; ring
        _ ≤ T_end * h ^ 2 * M₂ := by
          have : ((k : ℝ) + 1) * h / 8 ≤ T_end := by linarith
          gcongr
        _ ≤ C * h ^ 2 * (M₁ + M₂) := hC_bound
    exact htr.trans hkh_bound

end NumericalAnalysis

end
