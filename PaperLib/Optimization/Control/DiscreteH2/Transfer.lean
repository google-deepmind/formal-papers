module

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Discrete-Time MIMO Transfer Function, $\mathcal{H}_2$ Norm, and Stein Gramians

This module develops the frequency-domain transfer function and $\mathcal{H}_2$ norm of a
discrete-time linear time-invariant system $(A, B, C)$ on canonical real `Matrix` carriers,
together with Neumann-series expansion on the unit circle, Parseval's identity, Stein Gramian
representations, and an explicit two-dimensional witness:

1. **Discrete-time MIMO transfer function and $\mathcal{H}_2$ norm**:
   `PaperLib.Matrix.discreteTransferFun` $G(z) = C (zI - A)^{-1} B$ and
   `PaperLib.Matrix.discreteH2NormSq`
   $\|G\|_{\mathcal{H}_2}^2 = (2\pi)^{-1} \int_0^{2\pi}
   \mathrm{Re}\,\mathrm{tr}(G(e^{i\theta})^H G(e^{i\theta}))\,d\theta$, with zero-input,
   zero-output, and nonnegativity properties.
2. **Neumann expansion on the unit circle and Parseval's identity**: for Schur-stable `A`, the
   resolvent $(e^{i\theta} I - A)^{-1}$ and transfer function $G(e^{i\theta})$ are unit-circle
   invertible, continuous in $\theta$, and expand as unconditionally norm-convergent Neumann series
   $\sum_{k=0}^\infty e^{-i(k+1)\theta} C A^k B$, yielding Parseval's identity
   $\|G\|_{\mathcal{H}_2}^2 = \sum_{k=0}^\infty \mathrm{tr}((C A^k B)^\top (C A^k B))$.
3. **Stein Gramian identities and `Fin 2` witness**: equivalence of
   `PaperLib.Matrix.discreteH2NormSq A B C` with the controllability and observability Stein
   Gramian traces $\mathrm{tr}((C^\top C)\,\mathrm{steinSeries}(A^\top, B B^\top))$ and
   $\mathrm{tr}(B^\top\,\mathrm{steinSeries}(A, C^\top C)\,B)$, plus an explicit `Fin 2` witness
   with `A = (1 / 2 : ℝ) • 1`, `B = 1`, `C = 1`.

## Main definitions

- `PaperLib.Matrix.discreteTransferFun`: discrete-time MIMO transfer function
  $G(z) = C (zI - A)^{-1} B$.
- `PaperLib.Matrix.discreteH2NormSq`: squared discrete-time $\mathcal{H}_2$ norm
  $(2\pi)^{-1} \int_0^{2\pi} \mathrm{Re}\,\mathrm{tr}(G(e^{i\theta})^H G(e^{i\theta}))\,d\theta$.

## Main results

- `PaperLib.Matrix.discreteTransferFun_def`, `PaperLib.Matrix.discreteTransferFun_zero_input`,
  `PaperLib.Matrix.discreteTransferFun_zero_output`.
- `PaperLib.Matrix.discreteH2NormSq_def`, `PaperLib.Matrix.discreteH2NormSq_nonneg`,
  `PaperLib.Matrix.discreteH2NormSq_zero_input`, `PaperLib.Matrix.discreteH2NormSq_zero_output`.
- `PaperLib.Matrix.IsSchurStable.isUnit_exp_mul_I_sub`,
  `PaperLib.Matrix.IsSchurStable.hasSum_inv_exp_mul_I_sub`,
  `PaperLib.Matrix.IsSchurStable.hasSum_discreteTransferFun`,
  `PaperLib.Matrix.IsSchurStable.continuous_discreteTransferFun_circle`,
  `PaperLib.Matrix.IsSchurStable.summable_markov_trace`,
  `PaperLib.Matrix.IsSchurStable.discreteH2NormSq_eq_tsum`,
  `PaperLib.Matrix.IsSchurStable.discreteH2NormSq_eq_trace_mul_steinSeries_transpose`,
  `PaperLib.Matrix.IsSchurStable.discreteH2NormSq_eq_trace_transpose_mul_steinSeries`.
- `PaperLib.Matrix.discreteH2NormSq_half_smul_one_fin_two`.

## References

- S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM, 1994, `doi:10.1137/1.9781611970777`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`.
- J. C. Willems, *Dissipative dynamical systems part I: General theory*, Arch. Rational Mech.
  Anal. 45 (1972), 321–351, `doi:10.1007/bf00276493`.
- J. C. Willems, *Dissipative dynamical systems part II: Linear systems with quadratic supply
  rates*, Arch. Rational Mech. Anal. 45 (1972), 352–393, `doi:10.1007/bf00276494`.
* Florian Dörfler, Pietro Tesi, Claudio De Persis, *On the Certainty-Equivalence Approach to
  Direct Data-Driven LQR Design*, arXiv:2109.06643 (2021) (source licensed under CC BY 4.0).

## Tags

discrete-time control, transfer function, H2 norm, Parseval identity, Stein Gramian, Schur stability
-/

public section

open Filter MeasureTheory _root_.Matrix
open scoped Topology Matrix

namespace PaperLib.Matrix

/-! ### Discrete-time MIMO transfer function and H2 norm -/

section Definitions

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- Discrete-time MIMO transfer function $G(z) = C (zI - A)^{-1} B$ of a strictly proper
linear time-invariant system $(A, B, C)$ evaluated at $z \in \mathbb{C}$. -/
noncomputable def discreteTransferFun (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (z : ℂ) : Matrix p m ℂ :=
  C.map Complex.ofRealHom * (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ *
    B.map Complex.ofRealHom

/-- Definitional unfolding of `PaperLib.Matrix.discreteTransferFun`. -/
theorem discreteTransferFun_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (z : ℂ) :
    discreteTransferFun A B C z =
      C.map Complex.ofRealHom * (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ *
        B.map Complex.ofRealHom := by
  rfl

@[simp, grind =]
theorem discreteTransferFun_zero_input (A : Matrix n n ℝ) (C : Matrix p n ℝ) (z : ℂ) :
    discreteTransferFun A (0 : Matrix n m ℝ) C z = 0 := by
  simp [discreteTransferFun_def]

@[simp, grind =]
theorem discreteTransferFun_zero_output (A : Matrix n n ℝ) (B : Matrix n m ℝ) (z : ℂ) :
    discreteTransferFun A B (0 : Matrix p n ℝ) z = 0 := by
  simp [discreteTransferFun_def]

/-- Squared discrete-time $\mathcal{H}_2$ norm
$(2\pi)^{-1} \int_0^{2\pi} \mathrm{Re}\,\mathrm{tr}(G(e^{i\theta})^H G(e^{i\theta}))\,d\theta$
of the transfer function `PaperLib.Matrix.discreteTransferFun A B C`. -/
noncomputable def discreteH2NormSq [Fintype p] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ((discreteTransferFun A B C (Complex.exp (Complex.I * θ)))ᴴ *
      discreteTransferFun A B C (Complex.exp (Complex.I * θ))).trace.re

/-- Definitional unfolding of `PaperLib.Matrix.discreteH2NormSq`. -/
theorem discreteH2NormSq_def [Fintype p] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    discreteH2NormSq A B C = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((discreteTransferFun A B C (Complex.exp (Complex.I * θ)))ᴴ *
        discreteTransferFun A B C (Complex.exp (Complex.I * θ))).trace.re := by
  rfl

private lemma trace_conjTranspose_mul_self_re_eq [Fintype p] [Fintype m]
    (T : Matrix p m ℂ) :
    (Tᴴ * T).trace.re = ∑ j : m, ∑ i : p, Complex.normSq (T i j) := by
  simp only [trace, diag_apply, _root_.Matrix.mul_apply, conjTranspose_apply, RCLike.star_def,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]

/-- Nonnegativity of `PaperLib.Matrix.discreteH2NormSq A B C` for arbitrary `(A, B, C)`. -/
theorem discreteH2NormSq_nonneg [Fintype p] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    0 ≤ discreteH2NormSq A B C := by
  rw [discreteH2NormSq_def]
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
  refine intervalIntegral.integral_nonneg_of_forall (by positivity) fun θ ↦ ?_
  rw [trace_conjTranspose_mul_self_re_eq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

@[simp, grind =]
theorem discreteH2NormSq_zero_input [Fintype p] [Fintype m] (A : Matrix n n ℝ)
    (C : Matrix p n ℝ) :
    discreteH2NormSq A (0 : Matrix n m ℝ) C = 0 := by
  simp [discreteH2NormSq_def]

@[simp, grind =]
theorem discreteH2NormSq_zero_output [Fintype p] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) :
    discreteH2NormSq A B (0 : Matrix p n ℝ) = 0 := by
  simp [discreteH2NormSq_def]

end Definitions

/-! ### Neumann expansion, Parseval's identity, and Stein Gramians -/

section CircleInvertibility

variable {n m p : Type*} [Fintype n] [DecidableEq n]

private lemma norm_exp_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (Complex.I * θ)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- For any Schur-stable matrix `A` and real angle `θ`, the shifted complex matrix
`exp (I * θ) • 1 - A.map Complex.ofRealHom` is invertible. -/
theorem IsSchurStable.isUnit_exp_mul_I_sub {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (θ : ℝ) :
    IsUnit (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom) := by
  have hspec := isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA
  have hnot : Complex.exp (Complex.I * θ) ∉ spectrum ℂ (A.map Complex.ofRealHom) := by
    intro hmem
    have hlt := hspec _ hmem
    rw [norm_exp_I_mul_ofReal] at hlt
    exact lt_irrefl (1 : ℝ) hlt
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hnot
  exact hnot

/-- When `A` is Schur stable, the frequency response `θ ↦ discreteTransferFun A B C (exp (I * θ))`
is continuous on `ℝ`. -/
theorem IsSchurStable.continuous_discreteTransferFun_circle {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    Continuous (fun θ : ℝ ↦ discreteTransferFun A B C (Complex.exp (Complex.I * θ))) := by
  simp only [discreteTransferFun_def]
  have hM : Continuous (fun θ : ℝ ↦
      Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom) := by
    fun_prop
  have hinv : Continuous (fun θ : ℝ ↦
      (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hdet : IsUnit
        (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom).det :=
      (isUnit_iff_isUnit_det _).mp (IsSchurStable.isUnit_exp_mul_I_sub hA θ)
    have hinv_det : ContinuousAt Ring.inverse
        (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet.ne_zero
    have hci : ContinuousAt (fun M : Matrix n n ℂ ↦ M⁻¹)
        (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom) :=
      continuousAt_matrix_inv _ hinv_det
    exact ContinuousAt.comp
      (g := fun M : Matrix n n ℂ ↦ M⁻¹)
      (f := fun t : ℝ ↦ Complex.exp (Complex.I * t) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)
      hci (hM.continuousAt (x := θ))
  exact (continuous_const.matrix_mul hinv).matrix_mul continuous_const

end CircleInvertibility

section ParsevalAndStein

open scoped _root_.Matrix.Norms.Frobenius

variable {n m p : Type*} [Fintype n] [DecidableEq n]

private lemma norm_exp_neg_I_mul_nat_ofReal (k : ℕ) (θ : ℝ) :
    ‖Complex.exp (-(Complex.I * ((k + 1 : ℕ) : ℂ) * θ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private lemma IsSchurStable.exists_complex_frobenius_pow_bound {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) :
    ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ k : ℕ, ‖(A.map Complex.ofRealHom) ^ k‖ ≤ C * γ ^ k := by
  by_cases hne : Nonempty n
  · let Aℂ : Matrix n n ℂ := A.map Complex.ofRealHom
    have hlt : spectralRadius ℂ Aℂ < (1 : NNReal) := by
      simpa using isSchurStable_iff_spectralRadius_lt_one.mp hA
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hlt
    have hgr : gelfandRadius Aℂ < 1 := ENNReal.ofReal_lt_one.mp (by simpa using hlt)
    have hgr0 : 0 ≤ gelfandRadius Aℂ := gelfandRadius_nonneg Aℂ
    let γ : ℝ := (gelfandRadius Aℂ + 1) / 2
    have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩ <;> (dsimp [γ]; linarith)
    have hγ_gt : gelfandRadius Aℂ < γ := by dsimp [γ]; linarith
    obtain ⟨C, hC, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt Aℂ hγ_gt
    exact ⟨C, hC, γ, hγ_mem, hpow⟩
  · have : IsEmpty n := not_nonempty_iff.mp hne
    refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun k ↦ ?_⟩
    have hzero : A.map Complex.ofRealHom ^ k = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity

/-- **Neumann series for the unit-circle resolvent**: when `A` is Schur stable,
`(exp (I * θ) • 1 - A.map Complex.ofRealHom)⁻¹` is the sum of
`exp (-(I * (k + 1) * θ)) • (A.map Complex.ofRealHom) ^ k` over `k : ℕ`. -/
theorem IsSchurStable.hasSum_inv_exp_mul_I_sub {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (θ : ℝ) :
    HasSum
      (fun k : ℕ ↦
        Complex.exp (-(Complex.I * ((k + 1 : ℕ) : ℂ) * θ)) •
          (A.map Complex.ofRealHom) ^ k)
      (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ := by
  let Aℂ : Matrix n n ℂ := A.map Complex.ofRealHom
  let z : ℂ := Complex.exp (Complex.I * θ)
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_norm : ‖z‖ = 1 := norm_exp_I_mul_ofReal θ
  let f : ℕ → Matrix n n ℂ := fun k ↦
    Complex.exp (-(Complex.I * ((k + 1 : ℕ) : ℂ) * θ)) • Aℂ ^ k
  obtain ⟨C, _, γ, hγ, hpow⟩ := IsSchurStable.exists_complex_frobenius_pow_bound hA
  have hgeom : Summable (fun k : ℕ ↦ C * γ ^ k) :=
    (summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left C
  have hsum : Summable f := by
    refine Summable.of_norm_bounded hgeom fun k ↦ ?_
    dsimp only [f]
    rw [norm_smul, norm_exp_neg_I_mul_nat_ofReal, one_mul]
    exact hpow k
  have hS_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k) atTop (𝓝 (∑' k : ℕ, f k)) :=
    hsum.hasSum.tendsto_sum_nat
  have hmul_lim :
      Tendsto (fun N : ℕ ↦ (z • (1 : Matrix n n ℂ) - Aℂ) * ∑ k ∈ Finset.range N, f k)
        atTop (𝓝 ((z • (1 : Matrix n n ℂ) - Aℂ) * ∑' k : ℕ, f k)) :=
    ((continuous_const.matrix_mul continuous_id).tendsto _).comp hS_lim
  have hf_pow : ∀ k : ℕ,
      Complex.exp (-(Complex.I * ((k + 1 : ℕ) : ℂ) * θ)) = z⁻¹ ^ (k + 1) := by
    intro k
    dsimp only [z]
    rw [← Complex.exp_neg, ← Complex.exp_natCast_mul]
    congr 1
    ring
  have htele : ∀ N : ℕ,
      (z • (1 : Matrix n n ℂ) - Aℂ) * ∑ k ∈ Finset.range N, f k =
        1 - (z⁻¹ ^ N) • Aℂ ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, _root_.Matrix.mul_add, ih]
      dsimp only [f]
      rw [hf_pow N, _root_.Matrix.sub_mul, _root_.Matrix.smul_mul, _root_.Matrix.one_mul,
        _root_.Matrix.mul_smul, ← pow_succ' Aℂ N, smul_smul, pow_succ z⁻¹ N,
        show z * (z⁻¹ ^ N * z⁻¹) = z⁻¹ ^ N by
          calc z * (z⁻¹ ^ N * z⁻¹) = (z * z⁻¹) * z⁻¹ ^ N := by ring
            _ = z⁻¹ ^ N := by rw [mul_inv_cancel₀ hz_ne, one_mul]]
      abel
  have hrem_zero : Tendsto (fun N : ℕ ↦ (z⁻¹ ^ N) • Aℂ ^ N) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul C)
    rw [norm_smul, norm_pow, norm_inv, hz_norm, inv_one, one_pow, one_mul]
    exact hpow N
  have hrhs_lim : Tendsto (fun N : ℕ ↦ 1 - (z⁻¹ ^ N) • Aℂ ^ N) atTop (𝓝 (1 : Matrix n n ℂ)) := by
    simpa using tendsto_const_nhds.sub hrem_zero
  have hprod_one : (z • (1 : Matrix n n ℂ) - Aℂ) * (∑' k : ℕ, f k) = 1 :=
    tendsto_nhds_unique (hmul_lim.congr htele) hrhs_lim
  have hdet : IsUnit (z • (1 : Matrix n n ℂ) - Aℂ).det :=
    (isUnit_iff_isUnit_det _).mp (IsSchurStable.isUnit_exp_mul_I_sub hA θ)
  have heq : (∑' k : ℕ, f k) = (z • (1 : Matrix n n ℂ) - Aℂ)⁻¹ := by
    calc (∑' k : ℕ, f k)
        = (z • (1 : Matrix n n ℂ) - Aℂ)⁻¹ * ((z • (1 : Matrix n n ℂ) - Aℂ) * (∑' k : ℕ, f k)) :=
          (nonsing_inv_mul_cancel_left _ _ hdet).symm
      _ = (z • (1 : Matrix n n ℂ) - Aℂ)⁻¹ := by rw [hprod_one, _root_.Matrix.mul_one]
  exact heq ▸ hsum.hasSum

/-- **Neumann series for the unit-circle transfer function**: when `A` is Schur stable,
`discreteTransferFun A B C (exp (I * θ))` is the sum of
`exp (-(I * (k + 1) * θ)) • (C * A ^ k * B).map Complex.ofRealHom`. -/
theorem IsSchurStable.hasSum_discreteTransferFun {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (θ : ℝ) :
    HasSum
      (fun k : ℕ ↦
        Complex.exp (-(Complex.I * ((k + 1 : ℕ) : ℂ) * θ)) •
          (C * A ^ k * B).map Complex.ofRealHom)
      (discreteTransferFun A B C (Complex.exp (Complex.I * θ))) := by
  let φ : Matrix n n ℂ →+ Matrix p m ℂ :=
    { toFun := fun M ↦ C.map Complex.ofRealHom * M * B.map Complex.ofRealHom
      map_zero' := by simp
      map_add' := fun M N ↦ by simp [_root_.Matrix.mul_add, _root_.Matrix.add_mul] }
  have hcont : Continuous (φ : Matrix n n ℂ → Matrix p m ℂ) := by
    change Continuous (fun M : Matrix n n ℂ ↦
      C.map Complex.ofRealHom * M * B.map Complex.ofRealHom)
    fun_prop
  have hmapped := (IsSchurStable.hasSum_inv_exp_mul_I_sub hA θ).map φ hcont
  refine hmapped.congr_fun fun k ↦ ?_
  change Complex.exp (-(Complex.I * ((k + 1 : ℕ) : ℂ) * θ)) •
      (C * A ^ k * B).map Complex.ofRealHom =
    C.map Complex.ofRealHom *
      (Complex.exp (-(Complex.I * ((k + 1 : ℕ) : ℂ) * θ)) • (A.map Complex.ofRealHom) ^ k) *
      B.map Complex.ofRealHom
  have hpow : (A.map Complex.ofRealHom) ^ k = (A ^ k).map Complex.ofRealHom :=
    (map_pow Complex.ofRealHom.mapMatrix A k).symm
  have hmul : C.map Complex.ofRealHom * (A.map Complex.ofRealHom) ^ k * B.map Complex.ofRealHom =
      (C * A ^ k * B).map Complex.ofRealHom := by
    rw [hpow]
    ext i j
    simp [_root_.Matrix.mul_apply]
  rw [_root_.Matrix.mul_smul, _root_.Matrix.smul_mul, hmul]

private lemma norm_trace_conjTranspose_mul_le [Fintype p] [Fintype m]
    (X Y : Matrix p m ℂ) :
    ‖(Xᴴ * Y).trace‖ ≤ ‖X‖ * ‖Y‖ := by
  rw [← frobenius_inner_eq_trace_conjTranspose_mul (𝕜 := ℂ)]
  exact norm_inner_le_norm (𝕜 := ℂ) X Y

private lemma markov_trace_eq_frobenius_norm_sq [Fintype p] [Fintype m]
    (H : Matrix p m ℝ) :
    (Hᵀ * H).trace = ‖H.map Complex.ofRealHom‖ ^ 2 := by
  have hre : ((H.map Complex.ofRealHom)ᴴ * H.map Complex.ofRealHom).trace.re =
      (Hᵀ * H).trace := by
    rw [trace_conjTranspose_mul_self_re_eq]
    simp only [trace, diag_apply, _root_.Matrix.mul_apply, map_apply, Complex.ofRealHom_eq_coe,
      Complex.normSq_ofReal, transpose_apply]
  have hnorm : ((H.map Complex.ofRealHom)ᴴ * H.map Complex.ofRealHom).trace.re =
      ‖H.map Complex.ofRealHom‖ ^ 2 := by
    rw [trace_conjTranspose_mul_self_re_eq]
    rw [Finset.sum_comm, ← frobenius_norm_sq_eq_sum_normSq]
  exact hre.symm.trans hnorm

private lemma IsSchurStable.exists_markov_frobenius_bound [Fintype p] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    ∃ K ≥ 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ k : ℕ, ‖(C * A ^ k * B).map Complex.ofRealHom‖ ≤ K * γ ^ k := by
  obtain ⟨C₀, hC₀, γ, hγ, hpow⟩ := IsSchurStable.exists_complex_frobenius_pow_bound hA
  let Cℂ : Matrix p n ℂ := C.map Complex.ofRealHom
  let Bℂ : Matrix n m ℂ := B.map Complex.ofRealHom
  refine ⟨‖Cℂ‖ * C₀ * ‖Bℂ‖, by positivity, γ, hγ, fun k ↦ ?_⟩
  have hmul : (C * A ^ k * B).map Complex.ofRealHom =
      Cℂ * (A.map Complex.ofRealHom) ^ k * Bℂ := by
    have hpow' : (A.map Complex.ofRealHom) ^ k = (A ^ k).map Complex.ofRealHom :=
      (map_pow Complex.ofRealHom.mapMatrix A k).symm
    rw [hpow']
    ext i j
    simp [Cℂ, Bℂ, _root_.Matrix.mul_apply]
  rw [hmul]
  calc ‖Cℂ * (A.map Complex.ofRealHom) ^ k * Bℂ‖
      ≤ ‖Cℂ * (A.map Complex.ofRealHom) ^ k‖ * ‖Bℂ‖ := frobenius_norm_mul _ _
    _ ≤ ‖Cℂ‖ * ‖(A.map Complex.ofRealHom) ^ k‖ * ‖Bℂ‖ := by
        gcongr; exact frobenius_norm_mul _ _
    _ ≤ ‖Cℂ‖ * (C₀ * γ ^ k) * ‖Bℂ‖ := by gcongr; exact hpow k
    _ = (‖Cℂ‖ * C₀ * ‖Bℂ‖) * γ ^ k := by ring

/-- When `A` is Schur stable, the Markov energy series
`((C * A ^ k * B)ᵀ * (C * A ^ k * B)).trace` is summable over `k : ℕ`. -/
theorem IsSchurStable.summable_markov_trace [Fintype p] [Fintype m] {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    Summable (fun k : ℕ ↦ ((C * A ^ k * B)ᵀ * (C * A ^ k * B)).trace) := by
  obtain ⟨K, _, γ, hγ, hbound⟩ := IsSchurStable.exists_markov_frobenius_bound hA B C
  have hgeom : Summable (fun k : ℕ ↦ K ^ 2 * (γ ^ 2) ^ k) :=
    (summable_geometric_of_lt_one (sq_nonneg γ) (by nlinarith [hγ.1, hγ.2])).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hgeom
  · rw [markov_trace_eq_frobenius_norm_sq]
    positivity
  · rw [markov_trace_eq_frobenius_norm_sq]
    calc ‖(C * A ^ k * B).map Complex.ofRealHom‖ ^ 2
        ≤ (K * γ ^ k) ^ 2 := by gcongr; exact hbound k
      _ = K ^ 2 * (γ ^ 2) ^ k := by ring

private lemma intervalIntegral_exp_I_sub_mul (j k : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((j : ℂ) + 1) * θ) *
        Complex.exp (-(Complex.I * ((k + 1 : ℕ) : ℂ) * θ)) =
      if j = k then (2 * Real.pi : ℂ) else 0 := by
  have hexp : (fun θ : ℝ ↦ Complex.exp (Complex.I * ((j : ℂ) + 1) * θ) *
      Complex.exp (-(Complex.I * ((k + 1 : ℕ) : ℂ) * θ))) =
      fun θ : ℝ ↦ Complex.exp ((Complex.I * ((j : ℂ) - k)) * θ) := by
    ext θ
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  split_ifs with hjk
  · subst hjk
    simp
  · have hc : Complex.I * ((j : ℂ) - k) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr ?_)
      exact mod_cast hjk
    rw [integral_exp_mul_complex hc]
    have htwo : Complex.exp ((Complex.I * ((j : ℂ) - k)) * (2 * (Real.pi : ℂ))) = 1 := by
      have harg : (Complex.I * ((j : ℂ) - k)) * (2 * (Real.pi : ℂ)) =
          (((j : ℤ) - k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((j : ℤ) - k)
    simp [htwo]

/-- **Parseval's identity for discrete-time $\mathcal{H}_2$ norm**: when `A` is Schur stable,
`discreteH2NormSq A B C` equals the infinite sum of squared Frobenius norms of the Markov
parameters, $\sum_{k=0}^\infty \mathrm{tr}((C A^k B)^\top (C A^k B))$. -/
theorem IsSchurStable.discreteH2NormSq_eq_tsum [Fintype p] [Fintype m] {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    discreteH2NormSq A B C = ∑' k : ℕ, ((C * A ^ k * B)ᵀ * (C * A ^ k * B)).trace := by
  let M : ℕ → Matrix p m ℂ := fun k ↦ (C * A ^ k * B).map Complex.ofRealHom
  let c : ℝ → ℕ → ℂ := fun θ k ↦ Complex.exp (-(Complex.I * ((k + 1 : ℕ) : ℂ) * θ))
  let T : ℝ → Matrix p m ℂ := fun θ ↦ discreteTransferFun A B C (Complex.exp (Complex.I * θ))
  obtain ⟨K, _, γ, hγ, hbound⟩ := IsSchurStable.exists_markov_frobenius_bound hA B C
  have hM_norm_sum : Summable (fun k : ℕ ↦ ‖M k‖) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left K) fun k ↦ by
      simpa [M] using hbound k
  have hprod_bound_sum : Summable (fun q : ℕ × ℕ ↦ ‖M q.1‖ * ‖M q.2‖) :=
    hM_norm_sum.mul_of_nonneg hM_norm_sum (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hinner_hasSum : ∀ θ : ℝ,
      HasSum (fun q : ℕ × ℕ ↦ ((c θ q.1 • M q.1)ᴴ * (c θ q.2 • M q.2)).trace)
        ((T θ)ᴴ * T θ).trace := by
    intro θ
    have hT : HasSum (fun k : ℕ ↦ c θ k • M k) (T θ) :=
      IsSchurStable.hasSum_discreteTransferFun hA B C θ
    have hq_sum : Summable (fun q : ℕ × ℕ ↦ ((c θ q.1 • M q.1)ᴴ * (c θ q.2 • M q.2)).trace) := by
      refine Summable.of_norm_bounded hprod_bound_sum fun q ↦ ?_
      calc ‖((c θ q.1 • M q.1)ᴴ * (c θ q.2 • M q.2)).trace‖
          ≤ ‖c θ q.1 • M q.1‖ * ‖c θ q.2 • M q.2‖ := norm_trace_conjTranspose_mul_le _ _
        _ = ‖M q.1‖ * ‖M q.2‖ := by
            simp only [c, norm_smul, norm_exp_neg_I_mul_nat_ofReal, one_mul]
    rw [hq_sum.hasSum_iff, hq_sum.tsum_prod]
    have hrow : ∀ j : ℕ,
        (∑' k : ℕ, ((c θ j • M j)ᴴ * (c θ k • M k)).trace) =
          ((c θ j • M j)ᴴ * T θ).trace := fun j ↦ by
      let ψ : Matrix p m ℂ →+ ℂ :=
        { toFun := fun Y ↦ ((c θ j • M j)ᴴ * Y).trace
          map_zero' := by simp
          map_add' := fun Y₁ Y₂ ↦ by simp [_root_.Matrix.mul_add, trace_add] }
      have hψ : Continuous (ψ : Matrix p m ℂ → ℂ) := by
        change Continuous (fun Y : Matrix p m ℂ ↦ ((c θ j • M j)ᴴ * Y).trace)
        fun_prop
      exact (hT.map ψ hψ).tsum_eq
    simp_rw [hrow]
    let χ : Matrix p m ℂ →+ ℂ :=
      { toFun := fun X ↦ (Xᴴ * T θ).trace
        map_zero' := by simp
        map_add' := fun X₁ X₂ ↦ by simp [conjTranspose_add, _root_.Matrix.add_mul, trace_add] }
    have hχ : Continuous (χ : Matrix p m ℂ → ℂ) := by
      change Continuous (fun X : Matrix p m ℂ ↦ (Xᴴ * T θ).trace)
      fun_prop
    exact (hT.map χ hχ).tsum_eq
  let F : ℕ × ℕ → ℝ → ℂ := fun q θ ↦ ((c θ q.1 • M q.1)ᴴ * (c θ q.2 • M q.2)).trace
  have hF_eq : ∀ q θ, F q θ =
      (Complex.exp (Complex.I * ((q.1 : ℂ) + 1) * θ) *
        Complex.exp (-(Complex.I * ((q.2 + 1 : ℕ) : ℂ) * θ))) * ((M q.1)ᴴ * M q.2).trace := by
    intro q θ
    dsimp only [F, c]
    rw [conjTranspose_smul, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul, trace_smul, trace_smul,
      smul_eq_mul, smul_eq_mul, RCLike.star_def, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (-(Complex.I * ((q.1 + 1 : ℕ) : ℂ) * θ)) =
        Complex.I * ((q.1 : ℂ) + 1) * θ := by
      simp [Complex.conj_ofReal]
    rw [hconj]
    ring
  have hF_meas : ∀ q : ℕ × ℕ,
      AEStronglyMeasurable (F q) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    intro q
    have hcont : Continuous (F q) := by
      have hfun : F q = fun θ : ℝ ↦
          (Complex.exp (Complex.I * ((q.1 : ℂ) + 1) * θ) *
            Complex.exp (-(Complex.I * ((q.2 + 1 : ℕ) : ℂ) * θ))) *
            ((M q.1)ᴴ * M q.2).trace :=
        funext (hF_eq q)
      rw [hfun]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hint_hasSum :
      HasSum (fun q : ℕ × ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F q θ)
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ((T θ)ᴴ * T θ).trace) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun q _ ↦ ‖M q.1‖ * ‖M q.2‖) hF_meas
      (fun q ↦ Eventually.of_forall fun θ _ ↦ ?_)
      (Eventually.of_forall fun _ _ ↦ hprod_bound_sum)
      intervalIntegrable_const
      (Eventually.of_forall fun θ _ ↦ hinner_hasSum θ)
    calc ‖F q θ‖
        ≤ ‖c θ q.1 • M q.1‖ * ‖c θ q.2 • M q.2‖ := norm_trace_conjTranspose_mul_le _ _
      _ = ‖M q.1‖ * ‖M q.2‖ := by
          simp only [c, norm_smul, norm_exp_neg_I_mul_nat_ofReal, one_mul]
  have hint_eval : ∀ q : ℕ × ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F q θ =
        if q.1 = q.2 then (2 * Real.pi : ℂ) * ((M q.1)ᴴ * M q.1).trace else 0 := by
    intro q
    simp_rw [hF_eq q, intervalIntegral.integral_mul_const, intervalIntegral_exp_I_sub_mul]
    split_ifs with hq
    · rw [hq]
    · simp
  have hT_cont : Continuous (fun θ : ℝ ↦ ((T θ)ᴴ * T θ).trace) :=
    ((IsSchurStable.continuous_discreteTransferFun_circle hA B C).matrix_conjTranspose.matrix_mul
      (IsSchurStable.continuous_discreteTransferFun_circle hA B C)).matrix_trace
  have hM2_sum : Summable (fun k : ℕ ↦ ((M k)ᴴ * M k).trace) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (sq_nonneg γ) (by nlinarith [hγ.1, hγ.2])).mul_left (K ^ 2))
      fun k ↦ ?_
    calc ‖((M k)ᴴ * M k).trace‖
        ≤ ‖M k‖ * ‖M k‖ := norm_trace_conjTranspose_mul_le _ _
      _ = ‖M k‖ ^ 2 := (sq _).symm
      _ ≤ (K * γ ^ k) ^ 2 := by gcongr; simpa [M] using hbound k
      _ = K ^ 2 * (γ ^ 2) ^ k := by ring
  have hint_tsum :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ((T θ)ᴴ * T θ).trace =
        (2 * Real.pi : ℂ) * ∑' k : ℕ, ((M k)ᴴ * M k).trace := by
    rw [← hint_hasSum.tsum_eq]
    simp_rw [hint_eval]
    have hdiag_sum : Summable (fun q : ℕ × ℕ ↦
        if q.1 = q.2 then (2 * Real.pi : ℂ) * ((M q.1)ᴴ * M q.1).trace else 0) := by
      simpa only [hint_eval] using hint_hasSum.summable
    rw [hdiag_sum.tsum_prod]
    have hcol : ∀ j : ℕ,
        (∑' k : ℕ, if j = k then (2 * Real.pi : ℂ) * ((M j)ᴴ * M j).trace else 0) =
          (2 * Real.pi : ℂ) * ((M j)ᴴ * M j).trace := fun j ↦ by
      rw [tsum_eq_single j]
      · simp
      · intro k hkj
        simp [Ne.symm hkj]
    simp_rw [hcol]
    exact hM2_sum.tsum_mul_left (2 * Real.pi : ℂ)
  have hre_int :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((T θ)ᴴ * T θ).trace).re =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ((T θ)ᴴ * T θ).trace.re := by
    have hcomp := Complex.reCLM.intervalIntegral_comp_comm
      (hT_cont.intervalIntegrable (0 : ℝ) (2 * Real.pi) (μ := volume))
    exact hcomp.symm
  have hre_tsum :
      ((2 * Real.pi : ℂ) * ∑' k : ℕ, ((M k)ᴴ * M k).trace).re =
        (2 * Real.pi) * ∑' k : ℕ, ((C * A ^ k * B)ᵀ * (C * A ^ k * B)).trace := by
    have hre_sum : (∑' k : ℕ, ((M k)ᴴ * M k).trace).re =
        ∑' k : ℕ, (((M k)ᴴ * M k).trace).re := by
      simpa [Complex.reCLM_apply] using Complex.reCLM.map_tsum hM2_sum
    have htwo_re : ((2 * Real.pi : ℂ) * ∑' k : ℕ, ((M k)ᴴ * M k).trace).re =
        (2 * Real.pi) * (∑' k : ℕ, ((M k)ᴴ * M k).trace).re := by
      have hc : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.re_ofReal_mul]
    rw [htwo_re, hre_sum]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [trace_conjTranspose_mul_self_re_eq]
    simp only [M, trace, diag_apply, _root_.Matrix.mul_apply, map_apply, Complex.ofRealHom_eq_coe,
      Complex.normSq_ofReal, transpose_apply]
  rw [discreteH2NormSq_def]
  change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ((T θ)ᴴ * T θ).trace.re =
    ∑' k : ℕ, ((C * A ^ k * B)ᵀ * (C * A ^ k * B)).trace
  rw [← hre_int, hint_tsum, hre_tsum, inv_mul_cancel_left₀ (by positivity)]

/-- **Controllability Stein Gramian formula for $\mathcal{H}_2$ norm**: when `A` is Schur stable,
`discreteH2NormSq A B C = ((Cᵀ * C) * steinSeries Aᵀ (B * Bᵀ)).trace`. -/
theorem IsSchurStable.discreteH2NormSq_eq_trace_mul_steinSeries_transpose [Fintype p] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    discreteH2NormSq A B C = ((Cᵀ * C) * steinSeries Aᵀ (B * Bᵀ)).trace := by
  rw [IsSchurStable.discreteH2NormSq_eq_tsum hA B C]
  let φ : Matrix n n ℝ →+ ℝ :=
    { toFun := fun M ↦ ((Cᵀ * C) * M).trace
      map_zero' := by simp
      map_add' := fun M N ↦ by simp [_root_.Matrix.mul_add, trace_add] }
  have hcont : Continuous (φ : Matrix n n ℝ → ℝ) := by
    change Continuous (fun M : Matrix n n ℝ ↦ ((Cᵀ * C) * M).trace)
    fun_prop
  have hsum := (hA.transpose.hasSum_steinSeries (B * Bᵀ)).map φ hcont
  have htsum : (∑' k : ℕ, ((Cᵀ * C) * (Aᵀᵀ ^ k * (B * Bᵀ) * Aᵀ ^ k)).trace) =
      ((Cᵀ * C) * steinSeries Aᵀ (B * Bᵀ)).trace := hsum.tsum_eq
  rw [← htsum]
  refine tsum_congr fun k ↦ ?_
  rw [transpose_transpose, ← transpose_pow]
  calc ((C * A ^ k * B)ᵀ * (C * A ^ k * B)).trace
      = ((C * A ^ k * B) * (C * A ^ k * B)ᵀ).trace := trace_mul_comm _ _
    _ = (C * ((A ^ k * (B * Bᵀ) * (A ^ k)ᵀ) * Cᵀ)).trace := by
        congr 1
        rw [transpose_mul, transpose_mul]
        simp only [_root_.Matrix.mul_assoc]
    _ = ((A ^ k * (B * Bᵀ) * (A ^ k)ᵀ) * Cᵀ * C).trace := trace_mul_comm _ _
    _ = ((Cᵀ * C) * (A ^ k * (B * Bᵀ) * (A ^ k)ᵀ)).trace := by
        rw [_root_.Matrix.mul_assoc _ Cᵀ C]
        exact trace_mul_comm _ _

/-- **Observability Stein Gramian formula for $\mathcal{H}_2$ norm**: when `A` is Schur stable,
`discreteH2NormSq A B C = (Bᵀ * steinSeries A (Cᵀ * C) * B).trace`. -/
theorem IsSchurStable.discreteH2NormSq_eq_trace_transpose_mul_steinSeries [Fintype p] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    discreteH2NormSq A B C = (Bᵀ * steinSeries A (Cᵀ * C) * B).trace := by
  rw [IsSchurStable.discreteH2NormSq_eq_tsum hA B C]
  let φ : Matrix n n ℝ →+ ℝ :=
    { toFun := fun M ↦ (Bᵀ * M * B).trace
      map_zero' := by simp
      map_add' := fun M N ↦ by simp [_root_.Matrix.mul_add, _root_.Matrix.add_mul, trace_add] }
  have hcont : Continuous (φ : Matrix n n ℝ → ℝ) := by
    change Continuous (fun M : Matrix n n ℝ ↦ (Bᵀ * M * B).trace)
    fun_prop
  have hsum := (hA.hasSum_steinSeries (Cᵀ * C)).map φ hcont
  have htsum : (∑' k : ℕ, (Bᵀ * (Aᵀ ^ k * (Cᵀ * C) * A ^ k) * B).trace) =
      (Bᵀ * steinSeries A (Cᵀ * C) * B).trace := hsum.tsum_eq
  rw [← htsum]
  refine tsum_congr fun k ↦ ?_
  congr 1
  rw [transpose_mul, transpose_mul, ← transpose_pow]
  simp only [_root_.Matrix.mul_assoc]

end ParsevalAndStein

/-! ### Two-dimensional witness -/

section Witness

/-- On `Fin 2`, for `A = (1 / 2 : ℝ) • 1` and `B = C = 1`, `A` is Schur stable,
`steinSeries Aᵀ (1 * 1ᵀ) = (4 / 3 : ℝ) • 1`, and `discreteH2NormSq A 1 1 = 8 / 3`. -/
theorem discreteH2NormSq_half_smul_one_fin_two :
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSchurStable ∧
      steinSeries ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1ᵀ) = (4 / 3 : ℝ) • 1 ∧
      discreteH2NormSq ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) = 8 / 3 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  have hA : A.IsSchurStable := isSchurStable_smul_one (by norm_num)
  have hstein : steinSeries Aᵀ ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1ᵀ) = (4 / 3 : ℝ) • 1 := by
    refine (hA.transpose.eq_steinSeries_of_steinLinearMap_eq ?_).symm
    ext i j
    simp only [A, steinLinearMap_apply, transpose_smul, transpose_one, _root_.Matrix.sub_apply,
      _root_.Matrix.mul_smul, _root_.Matrix.mul_one, smul_smul, _root_.Matrix.smul_apply,
      smul_eq_mul]
    ring
  refine ⟨hA, hstein, ?_⟩
  rw [IsSchurStable.discreteH2NormSq_eq_trace_mul_steinSeries_transpose hA 1 1, hstein]
  simp only [transpose_one, trace, diag_apply, mul_one, Fin.sum_univ_two]
  norm_num

end Witness

end PaperLib.Matrix
