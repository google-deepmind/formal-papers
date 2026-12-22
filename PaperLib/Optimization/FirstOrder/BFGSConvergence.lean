module

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import PaperLib.Optimization.FirstOrder.HessianTaylor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt

/-!
# BFGS Potential Function, Global Convergence, and Dennis–Moré Superlinear Convergence

Byrd–Nocedal potential-function analysis for the primal BFGS quasi-Newton method over arbitrary
finite index types `ι` (`[Fintype ι]`):

1. **BFGS potential function**: `Optimization.bfgsPotential` (`B ↦ tr B - log (det B)`),
   identity value `Optimization.bfgsPotential_one`, and global lower bound
   `Optimization.card_le_bfgsPotential` via the eigenvalue AM–GM inequality.
2. **Exact potential recurrence and update bound**: `Optimization.bfgsPotential_bfgsUpdate_eq` and
   `Optimization.bfgsPotential_bfgsUpdate_le` decomposing the step change in terms of the Rayleigh
   quotient `q` and squared step-gradient cosine `r`.
3. **Global BFGS subsequence angle convergence**: `Optimization.bfgs_subseq_cos_pos` and its
   classical line-search corollary `Optimization.bfgs_lineSearch_subseq_cos_pos` (showing
   `liminf` cannot vanish, i.e. a strictly monotone subsequence has uniformly positive cosine).
4. **Weighted congruence & Dennis–Moré theorem**: `Optimization.bfgsUpdate_congr` and
   `Optimization.bfgs_dennis_more_tendsto` via the Byrd–Nocedal weighted potential
   `W * B_k * W` with `S = CFC.sqrt Hstar`, `W = S⁻¹`.
5. **Superlinear convergence**: `Optimization.bfgs_superlinear_of_summable_sub` combining
   `Optimization.bfgs_dennis_more_tendsto` with the Hessian integral Taylor estimates from
   `PaperLib.Optimization.FirstOrder.HessianTaylor`.
6. **Non-vacuity and sharpness witnesses**: concrete `EuclideanSpace ℝ (Fin 2)` quadratic
   superlinear witness, linear-rate counterexample when `β_k ↛ 1`, and failure of positive
   definiteness without the curvature condition `y ⬝ᵥ s > 0`.

## Main declarations

* `Optimization.bfgsPotential`, `Optimization.bfgsPotential_def`,
  `Optimization.bfgsPotential_one`, `Optimization.card_le_bfgsPotential`.
* `Optimization.bfgsPotential_bfgsUpdate_eq`, `Optimization.bfgsPotential_bfgsUpdate_le`.
* `Optimization.bfgs_subseq_cos_pos`, `Optimization.bfgs_lineSearch_subseq_cos_pos`.
* `Optimization.bfgsUpdate_congr`, `Optimization.bfgs_dennis_more_tendsto`,
  `Optimization.bfgs_superlinear_of_summable_sub`.
* `Optimization.bfgs_witness_quadratic_fin2`, `Optimization.not_superlinear_of_scaled_bfgs_step`,
  `Optimization.not_posDef_bfgsUpdate_of_nonpos_curv`.

## References

* Yaguang Yang, *An arc-search BFGS algorithm for unconstrained nonlinear optimization
  problems*, arXiv:2606.01506 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Matrix
open scoped BigOperators Gradient InnerProductSpace MatrixOrder Topology

namespace Optimization

/-! ### Shared Algebraic Helpers -/

section Helpers

private lemma dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hsq : 0 < v i * v i := mul_self_pos.mpr hi
  exact lt_of_lt_of_le hsq (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j))
    (Finset.mem_univ i))

private lemma quad_pos_of_posDef {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {v : ι → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (B *ᵥ v) := by
  simpa only [star_trivial] using hB.dotProduct_mulVec_pos hv

private lemma mulVec_ne_zero_of_posDef {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {v : ι → ℝ} (hv : v ≠ 0) : B *ᵥ v ≠ 0 := fun h0 ↦ by
  have hpos := quad_pos_of_posDef hB hv
  rw [h0, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma toLp_norm_sq_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, sq]

private lemma norm_toLp_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < ‖WithLp.toLp 2 v‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ hv ?_
  ext i
  exact congr_fun (congrArg WithLp.ofLp h0) i

private lemma norm_toLp_mulVec_le {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤
      Real.sqrt (∑ i : ι, ∑ j : ι, (M i j) ^ 2) * ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 ≤
      (∑ i : ι, ∑ j : ι, (M i j) ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
    calc
      ∑ i : ι, (∑ j : ι, M i j * v j) ^ 2
          ≤ ∑ i : ι, (∑ j : ι, (M i j) ^ 2) * (∑ j : ι, (v j) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) v
      _ = (∑ i : ι, ∑ j : ι, (M i j) ^ 2) * ∑ j : ι, (v j) ^ 2 :=
            (Finset.sum_mul _ _ _).symm
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, (M i j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (M *ᵥ v)))]
  calc
    Real.sqrt (‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2)
        ≤ Real.sqrt ((∑ i : ι, ∑ j : ι, (M i j) ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2) :=
          Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ i : ι, ∑ j : ι, (M i j) ^ 2) * ‖WithLp.toLp 2 v‖ := by
          rw [Real.sqrt_mul hnn, Real.sqrt_sq (norm_nonneg _)]

end Helpers

/-! ### 1. Byrd–Nocedal Potential Function and Lower Bound -/

section Potential

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Byrd–Nocedal potential function `ψ(B) := tr B - log (det B)` for positive-definite BFGS
matrices. -/
def bfgsPotential (B : Matrix ι ι ℝ) : ℝ :=
  B.trace - Real.log B.det

/-- Definitional unfolding of `Optimization.bfgsPotential`. -/
theorem bfgsPotential_def (B : Matrix ι ι ℝ) :
    bfgsPotential B = B.trace - Real.log B.det := by
  rw [bfgsPotential]

/-- Value of `Optimization.bfgsPotential` at the identity matrix. -/
@[simp, grind =]
theorem bfgsPotential_one :
    bfgsPotential (1 : Matrix ι ι ℝ) = Fintype.card ι := by
  simp [bfgsPotential_def]

/-- Global lower bound `(Fintype.card ι : ℝ) ≤ bfgsPotential B` for every positive-definite
real matrix `B`. -/
theorem card_le_bfgsPotential {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    (Fintype.card ι : ℝ) ≤ bfgsPotential B := by
  rw [bfgsPotential_def]
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · simp
  · have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
    have hdiag : ∀ i : ι, 0 < B i i := fun i ↦ by
      have hne : (Pi.single i (1 : ℝ) : ι → ℝ) ≠ 0 := fun h0 ↦ by
        have hi := congr_fun h0 i
        simp at hi
      have hpos := hB.dotProduct_mulVec_pos hne
      simpa only [star_trivial, dotProduct, mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hpos
    have htr : 0 < B.trace := by
      simpa only [Matrix.trace, Matrix.diag_apply] using
        Finset.sum_pos (fun i _ ↦ hdiag i) Finset.univ_nonempty
    have hmean : 0 < B.trace / Fintype.card ι := div_pos htr hcard
    have hdet : B.det ≤ (B.trace / Fintype.card ι) ^ Fintype.card ι :=
      hB.posSemidef.det_le_trace_div_card_pow
    have hlog_det :
        Real.log B.det ≤ Fintype.card ι * Real.log (B.trace / Fintype.card ι) := by
      calc
        Real.log B.det ≤ Real.log ((B.trace / Fintype.card ι) ^ Fintype.card ι) :=
          Real.log_le_log hB.det_pos hdet
        _ = Fintype.card ι * Real.log (B.trace / Fintype.card ι) := Real.log_pow _ _
    have hlog_le : Real.log (B.trace / Fintype.card ι) ≤ B.trace / Fintype.card ι - 1 :=
      Real.log_le_sub_one_of_pos hmean
    have hmul :
        (Fintype.card ι : ℝ) * Real.log (B.trace / Fintype.card ι) ≤
          B.trace - Fintype.card ι := by
      have h1 := mul_le_mul_of_nonneg_left hlog_le hcard.le
      have hne : (Fintype.card ι : ℝ) ≠ 0 := hcard.ne'
      calc
        (Fintype.card ι : ℝ) * Real.log (B.trace / Fintype.card ι)
            ≤ (Fintype.card ι : ℝ) * (B.trace / Fintype.card ι - 1) := h1
        _ = B.trace - Fintype.card ι := by field_simp [hne]
    linarith

end Potential

/-! ### 2. Exact Potential Identity and Step Bound for `bfgsUpdate` -/

section PotentialStep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact Byrd–Nocedal identity for the change in `Optimization.bfgsPotential` across a primal
BFGS update. -/
theorem bfgsPotential_bfgsUpdate_eq {B : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hB : B.PosDef) (hs : s ≠ 0) (hys : 0 < y ⬝ᵥ s) :
    let q : ℝ := (s ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ s)
    let r : ℝ := (s ⬝ᵥ (B *ᵥ s)) ^ 2 / ((s ⬝ᵥ s) * ((B *ᵥ s) ⬝ᵥ (B *ᵥ s)))
    bfgsPotential (bfgsUpdate B s y) - bfgsPotential B =
      ((y ⬝ᵥ y) / (y ⬝ᵥ s) - 1) - Real.log ((y ⬝ᵥ s) / (s ⬝ᵥ s)) + Real.log r +
        (1 - q / r + Real.log (q / r)) := by
  intro q r
  have hss : 0 < s ⬝ᵥ s := dotProduct_self_pos_of_ne_zero hs
  have hsBs : 0 < s ⬝ᵥ (B *ᵥ s) := quad_pos_of_posDef hB hs
  have hBsBs : 0 < (B *ᵥ s) ⬝ᵥ (B *ᵥ s) :=
    dotProduct_self_pos_of_ne_zero (mulVec_ne_zero_of_posDef hB hs)
  have hq : 0 < q := div_pos hsBs hss
  have hr : 0 < r := div_pos (sq_pos_of_pos hsBs) (mul_pos hss hBsBs)
  have hqr : q / r = ((B *ᵥ s) ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ (B *ᵥ s)) := by
    dsimp only [q, r]
    field_simp [hss.ne', hsBs.ne', hBsBs.ne']
  have htr :
      (bfgsUpdate B s y).trace - B.trace = (y ⬝ᵥ y) / (y ⬝ᵥ s) - q / r := by
    rw [trace_bfgsUpdate, hqr]
    ring
  have hdet :
      (bfgsUpdate B s y).det = ((y ⬝ᵥ s) / (s ⬝ᵥ (B *ᵥ s))) * B.det :=
    det_bfgsUpdate hB hs hys.ne'
  have hratio : 0 < (y ⬝ᵥ s) / (s ⬝ᵥ (B *ᵥ s)) := div_pos hys hsBs
  have hys_ss : 0 < (y ⬝ᵥ s) / (s ⬝ᵥ s) := div_pos hys hss
  have hdet_log :
      Real.log (bfgsUpdate B s y).det - Real.log B.det =
        Real.log ((y ⬝ᵥ s) / (s ⬝ᵥ (B *ᵥ s))) := by
    rw [hdet, Real.log_mul hratio.ne' hB.det_pos.ne']
    ring
  have hratio_eq : (y ⬝ᵥ s) / (s ⬝ᵥ (B *ᵥ s)) = ((y ⬝ᵥ s) / (s ⬝ᵥ s)) / q := by
    dsimp only [q]
    field_simp [hss.ne', hsBs.ne']
  have hlog_q : Real.log q = Real.log r + Real.log (q / r) := by
    rw [← Real.log_mul hr.ne' (div_pos hq hr).ne', mul_div_cancel₀ q hr.ne']
  have hlog_split :
      Real.log ((y ⬝ᵥ s) / (s ⬝ᵥ (B *ᵥ s))) =
        Real.log ((y ⬝ᵥ s) / (s ⬝ᵥ s)) - Real.log r - Real.log (q / r) := by
    rw [hratio_eq, Real.log_div hys_ss.ne' hq.ne', hlog_q]
    ring
  rw [bfgsPotential_def, bfgsPotential_def]
  linarith

/-- Upper bound on the potential change `Optimization.bfgsPotential (bfgsUpdate B s y) -`
`Optimization.bfgsPotential B` under lower and upper curvature bounds `m ‖s‖² ≤ y ⬝ᵥ s` and
`‖y‖² ≤ M (y ⬝ᵥ s)`. -/
theorem bfgsPotential_bfgsUpdate_le {B : Matrix ι ι ℝ} {s y : ι → ℝ} {m M : ℝ}
    (hB : B.PosDef) (hs : s ≠ 0) (hm : 0 < m)
    (hlow : m * (s ⬝ᵥ s) ≤ y ⬝ᵥ s) (hup : y ⬝ᵥ y ≤ M * (y ⬝ᵥ s)) :
    let r : ℝ := (s ⬝ᵥ (B *ᵥ s)) ^ 2 / ((s ⬝ᵥ s) * ((B *ᵥ s) ⬝ᵥ (B *ᵥ s)))
    bfgsPotential (bfgsUpdate B s y) - bfgsPotential B ≤
      (M - 1 - Real.log m) + Real.log r := by
  intro r
  have hss : 0 < s ⬝ᵥ s := dotProduct_self_pos_of_ne_zero hs
  have hsBs : 0 < s ⬝ᵥ (B *ᵥ s) := quad_pos_of_posDef hB hs
  have hBsBs : 0 < (B *ᵥ s) ⬝ᵥ (B *ᵥ s) :=
    dotProduct_self_pos_of_ne_zero (mulVec_ne_zero_of_posDef hB hs)
  have hys : 0 < y ⬝ᵥ s := lt_of_lt_of_le (mul_pos hm hss) hlow
  have hr : 0 < r := div_pos (sq_pos_of_pos hsBs) (mul_pos hss hBsBs)
  have hq : 0 < (s ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ s) := div_pos hsBs hss
  have hqr_pos : 0 < ((s ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ s)) / r := div_pos hq hr
  have h_eq := bfgsPotential_bfgsUpdate_eq hB hs hys
  dsimp only at h_eq
  change bfgsPotential (bfgsUpdate B s y) - bfgsPotential B =
      ((y ⬝ᵥ y) / (y ⬝ᵥ s) - 1) - Real.log ((y ⬝ᵥ s) / (s ⬝ᵥ s)) + Real.log r +
        (1 - ((s ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ s)) / r +
          Real.log (((s ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ s)) / r)) at h_eq
  have h1 : (y ⬝ᵥ y) / (y ⬝ᵥ s) ≤ M := (div_le_iff₀ hys).2 hup
  have h2 : m ≤ (y ⬝ᵥ s) / (s ⬝ᵥ s) := (le_div_iff₀ hss).2 hlow
  have h3 : Real.log m ≤ Real.log ((y ⬝ᵥ s) / (s ⬝ᵥ s)) := Real.log_le_log hm h2
  have h4 :
      1 - ((s ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ s)) / r +
          Real.log (((s ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ s)) / r) ≤ 0 := by
    linarith [Real.log_le_sub_one_of_pos hqr_pos]
  linarith

end PotentialStep

/-! ### 3. Global Subsequence Cosine Convergence -/

section SubseqCos

/-- **Global BFGS subsequence cosine theorem**: under uniform lower curvature
`m ‖s_k‖² ≤ y_k ⬝ᵥ s_k` and upper secant bound `‖y_k‖² ≤ M (y_k ⬝ᵥ s_k)`, there exist `δ > 0`
and a strictly monotone subsequence `φ` along which the angle cosine
`(s_{φ(k)} ⬝ᵥ B_{φ(k)} s_{φ(k)}) / (‖s_{φ(k)}‖ ‖B_{φ(k)} s_{φ(k)}‖)` is bounded below by
`δ`. -/
theorem bfgs_subseq_cos_pos {ι : Type*} [Fintype ι] {B : ℕ → Matrix ι ι ℝ}
    {s y : ℕ → ι → ℝ} {m M : ℝ} (hm : 0 < m) (hB0 : (B 0).PosDef)
    (hBsucc : ∀ k, B (k + 1) = bfgsUpdate (B k) (s k) (y k)) (hs : ∀ k, s k ≠ 0)
    (hlow : ∀ k, m * (s k ⬝ᵥ s k) ≤ y k ⬝ᵥ s k)
    (hup : ∀ k, y k ⬝ᵥ y k ≤ M * (y k ⬝ᵥ s k)) :
    ∃ δ > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, δ ≤ (s (φ k) ⬝ᵥ (B (φ k) *ᵥ s (φ k))) /
        (Real.sqrt (s (φ k) ⬝ᵥ s (φ k)) *
          Real.sqrt ((B (φ k) *ᵥ s (φ k)) ⬝ᵥ (B (φ k) *ᵥ s (φ k)))) := by
  classical
  have hB_pd : ∀ k, (B k).PosDef := by
    intro k
    induction k with
    | zero => exact hB0
    | succ k ih =>
        have hss := dotProduct_self_pos_of_ne_zero (hs k)
        have hys : 0 < y k ⬝ᵥ s k := lt_of_lt_of_le (mul_pos hm hss) (hlow k)
        rw [hBsucc k]
        exact posDef_bfgsUpdate ih (hs k) hys
  let cosVal : ℕ → ℝ := fun k ↦
    (s k ⬝ᵥ (B k *ᵥ s k)) /
      (Real.sqrt (s k ⬝ᵥ s k) * Real.sqrt ((B k *ᵥ s k) ⬝ᵥ (B k *ᵥ s k)))
  let C : ℝ := M - 1 - Real.log m
  let δ : ℝ := Real.exp (-(|C| + 1) / 2)
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hfreq : ∀ N : ℕ, ∃ k ≥ N, δ ≤ cosVal k := by
    intro N
    by_contra hno
    push Not at hno
    have hstep : ∀ k ≥ N, bfgsPotential (B (k + 1)) - bfgsPotential (B k) ≤ -1 := by
      intro k hk
      have hss : 0 < s k ⬝ᵥ s k := dotProduct_self_pos_of_ne_zero (hs k)
      have hsBs : 0 < s k ⬝ᵥ (B k *ᵥ s k) := quad_pos_of_posDef (hB_pd k) (hs k)
      have hBsBs : 0 < (B k *ᵥ s k) ⬝ᵥ (B k *ᵥ s k) :=
        dotProduct_self_pos_of_ne_zero (mulVec_ne_zero_of_posDef (hB_pd k) (hs k))
      have hcos_pos : 0 < cosVal k :=
        div_pos hsBs (mul_pos (Real.sqrt_pos.2 hss) (Real.sqrt_pos.2 hBsBs))
      have hcos_lt : cosVal k < δ := hno k hk
      have hr_eq :
          (s k ⬝ᵥ (B k *ᵥ s k)) ^ 2 / ((s k ⬝ᵥ s k) * ((B k *ᵥ s k) ⬝ᵥ (B k *ᵥ s k))) =
            (cosVal k) ^ 2 := by
        dsimp only [cosVal]
        rw [div_pow, mul_pow, Real.sq_sqrt hss.le, Real.sq_sqrt hBsBs.le]
      have hr_pos :
          0 < (s k ⬝ᵥ (B k *ᵥ s k)) ^ 2 /
            ((s k ⬝ᵥ s k) * ((B k *ᵥ s k) ⬝ᵥ (B k *ᵥ s k))) := by
        rw [hr_eq]
        exact sq_pos_of_pos hcos_pos
      have hr_lt :
          (s k ⬝ᵥ (B k *ᵥ s k)) ^ 2 / ((s k ⬝ᵥ s k) * ((B k *ᵥ s k) ⬝ᵥ (B k *ᵥ s k))) <
            δ ^ 2 := by
        rw [hr_eq]
        exact pow_lt_pow_left₀ hcos_lt hcos_pos.le (by norm_num)
      have hlog_r :
          Real.log ((s k ⬝ᵥ (B k *ᵥ s k)) ^ 2 /
              ((s k ⬝ᵥ s k) * ((B k *ᵥ s k) ⬝ᵥ (B k *ᵥ s k)))) ≤ Real.log (δ ^ 2) :=
        Real.log_le_log hr_pos hr_lt.le
      have hlog_δ : Real.log (δ ^ 2) = -(|C| + 1) := by
        dsimp only [δ]
        rw [← Real.exp_natCast_mul, Nat.cast_ofNat, Real.log_exp]
        ring
      have hbd := bfgsPotential_bfgsUpdate_le (hB_pd k) (hs k) hm (hlow k) (hup k)
      dsimp only at hbd
      rw [← hBsucc k] at hbd
      have hC : C + Real.log (δ ^ 2) ≤ -1 := by
        rw [hlog_δ]
        linarith [le_abs_self C]
      linarith
    have hdrift : ∀ j : ℕ, bfgsPotential (B (N + j)) ≤ bfgsPotential (B N) - j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
          have hkj := hstep (N + j) (Nat.le_add_right N j)
          rw [← add_assoc, Nat.cast_succ]
          linarith
    obtain ⟨j, hj⟩ := exists_nat_gt (bfgsPotential (B N) - Fintype.card ι)
    have hlow_pot := card_le_bfgsPotential (hB_pd (N + j))
    have hup_pot := hdrift j
    linarith
  let step : ∀ n : ℕ, { k : ℕ // n ≤ k ∧ δ ≤ cosVal k } := fun n ↦
    ⟨Classical.choose (hfreq n), Classical.choose_spec (hfreq n)⟩
  let φ : ℕ → ℕ := Nat.rec (step 0).val (fun _ prev ↦ (step (prev + 1)).val)
  have hstrict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (step (φ k + 1)).property.1
  have hcos : ∀ k, δ ≤ cosVal (φ k) := fun k ↦ by
    cases k with
    | zero => exact (step 0).property.2
    | succ k => exact (step (φ k + 1)).property.2
  exact ⟨δ, hδ_pos, φ, hstrict, hcos⟩

/-- Classical line-search corollary of `Optimization.bfgs_subseq_cos_pos`: when `s_k = α_k d_k`
(`α_k > 0`) and `B_k d_k = -g_k` (`g_k ≠ 0`), a strictly monotone subsequence has gradient–step
cosines `-(g_{φ(k)} ⬝ᵥ d_{φ(k)}) / (‖g_{φ(k)}‖ ‖d_{φ(k)}‖) ≥ δ > 0`. -/
theorem bfgs_lineSearch_subseq_cos_pos {ι : Type*} [Fintype ι]
    {B : ℕ → Matrix ι ι ℝ} {s y g d : ℕ → ι → ℝ} {α : ℕ → ℝ} {m M : ℝ}
    (hm : 0 < m) (hB0 : (B 0).PosDef)
    (hBsucc : ∀ k, B (k + 1) = bfgsUpdate (B k) (s k) (y k))
    (hα : ∀ k, 0 < α k) (hs_eq : ∀ k, s k = α k • d k)
    (hBd : ∀ k, B k *ᵥ d k = -g k) (hg : ∀ k, g k ≠ 0)
    (hlow : ∀ k, m * (s k ⬝ᵥ s k) ≤ y k ⬝ᵥ s k)
    (hup : ∀ k, y k ⬝ᵥ y k ≤ M * (y k ⬝ᵥ s k)) :
    ∃ δ > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, δ ≤ -(g (φ k) ⬝ᵥ d (φ k)) /
        (Real.sqrt (g (φ k) ⬝ᵥ g (φ k)) * Real.sqrt (d (φ k) ⬝ᵥ d (φ k))) := by
  have hd : ∀ k, d k ≠ 0 := fun k h0 ↦ hg k (by
    have h := hBd k
    rw [h0, mulVec_zero] at h
    exact neg_eq_zero.mp h.symm)
  have hs : ∀ k, s k ≠ 0 := fun k ↦ by
    rw [hs_eq k]
    exact smul_ne_zero (hα k).ne' (hd k)
  obtain ⟨δ, hδ, φ, hφ, hcos⟩ := bfgs_subseq_cos_pos hm hB0 hBsucc hs hlow hup
  refine ⟨δ, hδ, φ, hφ, fun k ↦ ?_⟩
  have hk := hcos k
  set n := φ k
  set a := α n
  have ha : 0 < a := hα n
  have hsn : s n = a • d n := hs_eq n
  have hBsn : B n *ᵥ s n = -(a • g n) := by
    rw [hsn, mulVec_smul, hBd n, smul_neg]
  have hnum : s n ⬝ᵥ (B n *ᵥ s n) = a ^ 2 * (-(g n ⬝ᵥ d n)) := by
    nth_rw 1 [hsn]
    rw [hBsn, dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (d n) (g n)]
    ring
  have hss : s n ⬝ᵥ s n = a ^ 2 * (d n ⬝ᵥ d n) := by
    rw [hsn, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hBB : (B n *ᵥ s n) ⬝ᵥ (B n *ᵥ s n) = a ^ 2 * (g n ⬝ᵥ g n) := by
    rw [hBsn, neg_dotProduct, dotProduct_neg, neg_neg, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  have hsqrt1 : Real.sqrt (s n ⬝ᵥ s n) = a * Real.sqrt (d n ⬝ᵥ d n) := by
    rw [hss, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hsqrt2 :
      Real.sqrt ((B n *ᵥ s n) ⬝ᵥ (B n *ᵥ s n)) = a * Real.sqrt (g n ⬝ᵥ g n) := by
    rw [hBB, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hdd : 0 < d n ⬝ᵥ d n := dotProduct_self_pos_of_ne_zero (hd n)
  have hgg : 0 < g n ⬝ᵥ g n := dotProduct_self_pos_of_ne_zero (hg n)
  have hcos_eq :
      (s n ⬝ᵥ (B n *ᵥ s n)) /
          (Real.sqrt (s n ⬝ᵥ s n) * Real.sqrt ((B n *ᵥ s n) ⬝ᵥ (B n *ᵥ s n))) =
        -(g n ⬝ᵥ d n) /
          (Real.sqrt (g n ⬝ᵥ g n) * Real.sqrt (d n ⬝ᵥ d n)) := by
    rw [hnum, hsqrt1, hsqrt2]
    have hsg : Real.sqrt (g n ⬝ᵥ g n) ≠ 0 := (Real.sqrt_pos.2 hgg).ne'
    have hsd : Real.sqrt (d n ⬝ᵥ d n) ≠ 0 := (Real.sqrt_pos.2 hdd).ne'
    field_simp [ha.ne', hsg, hsd]
  rwa [← hcos_eq]

end SubseqCos

/-! ### 4. Weighted Congruence and Dennis–Moré Theorem -/

section DennisMore

/-- Congruence invariance of the primal BFGS update under symmetric inverse matrices `W * S = 1`:
`W * bfgsUpdate B s y * W = bfgsUpdate (W * B * W) (S *ᵥ s) (W *ᵥ y)`. -/
theorem bfgsUpdate_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B W S : Matrix ι ι ℝ} (hW : W.IsSymm) (hS : S.IsSymm) (hWS : W * S = 1)
    (s y : ι → ℝ) :
    W * bfgsUpdate B s y * W = bfgsUpdate (W * B * W) (S *ᵥ s) (W *ᵥ y) := by
  have hSW : S * W = 1 := mul_eq_one_comm.mp hWS
  have hW_vecMul : ∀ u : ι → ℝ, u ᵥ* W = W *ᵥ u := fun u ↦ by
    rw [← Matrix.mulVec_transpose, hW.eq]
  have hW_rank1 : ∀ u : ι → ℝ,
      W * Matrix.vecMulVec u u * W = Matrix.vecMulVec (W *ᵥ u) (W *ᵥ u) := fun u ↦ by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hW_vecMul]
  have hAs : (W * B * W) *ᵥ (S *ᵥ s) = W *ᵥ (B *ᵥ s) := by
    rw [← Matrix.mulVec_mulVec (S *ᵥ s) (W * B) W, Matrix.mulVec_mulVec s W S, hWS,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec s W B]
  have hsAs : (S *ᵥ s) ⬝ᵥ (W *ᵥ (B *ᵥ s)) = s ⬝ᵥ (B *ᵥ s) := by
    rw [← Matrix.vecMul_transpose S s, hS.eq, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec (B *ᵥ s) S W, hSW, Matrix.one_mulVec]
  have hys : (W *ᵥ y) ⬝ᵥ (S *ᵥ s) = y ⬝ᵥ s := by
    rw [← Matrix.vecMul_transpose W y, hW.eq, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec s W S, hWS, Matrix.one_mulVec]
  rw [bfgsUpdate_def, bfgsUpdate_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    hW_rank1 (B *ᵥ s), hW_rank1 y, hAs, hsAs, hys]

private lemma tendsto_one_of_sub_one_sub_log_tendsto_zero {u : ℕ → ℝ}
    (hu_pos : ∀ k, 0 < u k)
    (hlim : Filter.Tendsto (fun k ↦ u k - 1 - Real.log (u k)) Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_lt_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let φ : ℝ → ℝ := fun x ↦ x - 1 - Real.log x
  have h1m_pos : 0 < φ (1 - δ) := by
    have h := Real.log_lt_sub_one_of_pos (x := 1 - δ) (by linarith) (by linarith)
    dsimp only [φ]
    linarith
  have h1p_pos : 0 < φ (1 + δ) := by
    have h := Real.log_lt_sub_one_of_pos (x := 1 + δ) (by linarith) (by linarith)
    dsimp only [φ]
    linarith
  let η : ℝ := min (φ (1 - δ)) (φ (1 + δ))
  have hη_pos : 0 < η := lt_min h1m_pos h1p_pos
  obtain ⟨N, hN⟩ := hlim η hη_pos
  refine ⟨N, fun k hk ↦ ?_⟩
  have hφk : φ (u k) < η := by
    have hd := hN k hk
    rw [dist_zero_right, Real.norm_eq_abs] at hd
    exact (le_abs_self _).trans_lt hd
  have hxk_pos : 0 < u k := hu_pos k
  have hnot_le : ¬ u k ≤ 1 - δ := by
    intro hle
    have hrat : 0 < (1 - δ) / u k := div_pos (by linarith) hxk_pos
    have hlog_inv : Real.log (u k / (1 - δ)) ≤ u k / (1 - δ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hxk_pos (by linarith))
    have hlog_sub : (1 - δ - u k) ≤ Real.log ((1 - δ) / u k) := by
      have h1 : Real.log ((1 - δ) / u k) = -Real.log (u k / (1 - δ)) := by
        rw [Real.log_div (by linarith) hxk_pos.ne', Real.log_div hxk_pos.ne' (by linarith)]
        ring
      have h2 : 1 - u k / (1 - δ) ≤ Real.log ((1 - δ) / u k) := by linarith
      have h3 : (1 - δ - u k) ≤ (1 - δ - u k) / (1 - δ) := by
        exact le_div_self (by linarith) (by linarith) (by linarith)
      have h4 : (1 - δ - u k) / (1 - δ) = 1 - u k / (1 - δ) := by
        field_simp [(by linarith : (1 - δ : ℝ) ≠ 0)]
      linarith
    have hφ_mono : φ (1 - δ) ≤ φ (u k) := by
      dsimp only [φ]
      rw [Real.log_div (by linarith) hxk_pos.ne'] at hlog_sub
      linarith
    have hη_le : η ≤ φ (1 - δ) := min_le_left _ _
    linarith
  have hnot_ge : ¬ 1 + δ ≤ u k := by
    intro hge
    have hlog_le : Real.log (u k / (1 + δ)) ≤ u k / (1 + δ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hxk_pos (by linarith))
    have h3 : u k / (1 + δ) - 1 ≤ u k - (1 + δ) := by
      have hdiv : (u k - (1 + δ)) / (1 + δ) ≤ u k - (1 + δ) :=
        div_le_self (by linarith) (by linarith)
      have hEq : (u k - (1 + δ)) / (1 + δ) = u k / (1 + δ) - 1 := by
        field_simp [(by linarith : (1 + δ : ℝ) ≠ 0)]
      linarith
    have hφ_mono : φ (1 + δ) ≤ φ (u k) := by
      dsimp only [φ]
      rw [Real.log_div hxk_pos.ne' (by linarith)] at hlog_le
      linarith
    have hη_le : η ≤ φ (1 + δ) := min_le_right _ _
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Dennis–Moré theorem**: if `Hstar` is positive definite, `(B 0).PosDef`,
`B (k + 1) = bfgsUpdate (B k) (s k) (y k)` with `0 < y k ⬝ᵥ s k`, and
`∑ k, ‖y k - Hstar *ᵥ s k‖₂ / ‖s k‖₂ < ∞`, then `‖(B k - Hstar) *ᵥ s k‖₂ / ‖s k‖₂ → 0`. -/
theorem bfgs_dennis_more_tendsto {ι : Type*} [Fintype ι]
    {B : ℕ → Matrix ι ι ℝ} {s y : ℕ → ι → ℝ} {Hstar : Matrix ι ι ℝ}
    (hHstar : Hstar.PosDef) (hB0 : (B 0).PosDef)
    (hBsucc : ∀ k, B (k + 1) = bfgsUpdate (B k) (s k) (y k))
    (hs : ∀ k, s k ≠ 0) (hys : ∀ k, 0 < y k ⬝ᵥ s k)
    (hsumm : Summable (fun k ↦ ‖WithLp.toLp 2 (y k - Hstar *ᵥ s k)‖ / ‖WithLp.toLp 2 (s k)‖)) :
    Filter.Tendsto
      (fun k ↦ ‖WithLp.toLp 2 ((B k - Hstar) *ᵥ s k)‖ / ‖WithLp.toLp 2 (s k)‖)
      Filter.atTop (nhds 0) := by
  classical
  let S : Matrix ι ι ℝ := CFC.sqrt Hstar
  let W : Matrix ι ι ℝ := S⁻¹
  have hS_nn : 0 ≤ S := CFC.sqrt_nonneg Hstar
  have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hS_nn).isHermitian
  have hS_symm : S.IsSymm := hS_herm.isSymm
  have hS_sq : S * S = Hstar := CFC.sqrt_mul_sqrt_self Hstar hHstar.posSemidef.nonneg
  have hS_unit : IsUnit S := hHstar.isStrictlyPositive.isUnit_cfcSqrt Hstar
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hWS : W * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hSW : S * W = 1 := Matrix.mul_nonsing_inv S hS_det
  have hW_symm : W.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS_symm.eq]
  have hW_mulVec_ne : ∀ v : ι → ℝ, v ≠ 0 → W *ᵥ v ≠ 0 := fun v hv h0 ↦ hv (by
    have := congrArg (fun u ↦ S *ᵥ u) h0
    simpa only [Matrix.mulVec_mulVec, hSW, Matrix.one_mulVec, Matrix.mulVec_zero] using this)
  have hB_pd : ∀ k, (B k).PosDef := by
    intro k
    induction k with
    | zero => exact hB0
    | succ k ih =>
        rw [hBsucc k]
        exact posDef_bfgsUpdate ih (hs k) (hys k)
  let A : ℕ → Matrix ι ι ℝ := fun k ↦ W * B k * W
  let sTilde : ℕ → ι → ℝ := fun k ↦ S *ᵥ s k
  let yTilde : ℕ → ι → ℝ := fun k ↦ W *ᵥ y k
  have hA_pd : ∀ k, (A k).PosDef := fun k ↦ by
    have hAsym : (A k).IsSymm := by
      dsimp only [A]
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hW_symm.eq,
        (hB_pd k).isHermitian.isSymm.eq, Matrix.mul_assoc]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hAsym) fun v hv ↦ ?_
    have hquad : v ⬝ᵥ (A k *ᵥ v) = (W *ᵥ v) ⬝ᵥ (B k *ᵥ (W *ᵥ v)) := by
      calc
        v ⬝ᵥ (A k *ᵥ v) = v ⬝ᵥ (W *ᵥ (B k *ᵥ (W *ᵥ v))) := by
          dsimp only [A]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec v W (B k * W),
            ← Matrix.mulVec_mulVec v (B k) W]
        _ = (v ᵥ* W) ⬝ᵥ (B k *ᵥ (W *ᵥ v)) := Matrix.dotProduct_mulVec v W (B k *ᵥ (W *ᵥ v))
        _ = (W *ᵥ v) ⬝ᵥ (B k *ᵥ (W *ᵥ v)) := by rw [← Matrix.mulVec_transpose, hW_symm.eq]
    simpa only [star_trivial, hquad] using quad_pos_of_posDef (hB_pd k) (hW_mulVec_ne v hv)
  have hA_succ : ∀ k, A (k + 1) = bfgsUpdate (A k) (sTilde k) (yTilde k) := fun k ↦ by
    dsimp only [A, sTilde, yTilde]
    rw [hBsucc k, bfgsUpdate_congr hW_symm hS_symm hWS]
  have hsT_ne : ∀ k, sTilde k ≠ 0 := fun k h0 ↦ hs k (by
    have := congrArg (fun u ↦ W *ᵥ u) h0
    simpa only [sTilde, Matrix.mulVec_mulVec, hWS, Matrix.one_mulVec, Matrix.mulVec_zero]
      using this)
  have hysT : ∀ k, 0 < yTilde k ⬝ᵥ sTilde k := fun k ↦ by
    have heq : yTilde k ⬝ᵥ sTilde k = y k ⬝ᵥ s k := by
      dsimp only [yTilde, sTilde]
      rw [← Matrix.vecMul_transpose W (y k), hW_symm.eq, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec (s k) W S, hWS, Matrix.one_mulVec]
    rw [heq]
    exact hys k
  let C_W : ℝ := Real.sqrt (∑ i : ι, ∑ j : ι, (W i j) ^ 2)
  let C_S : ℝ := Real.sqrt (∑ i : ι, ∑ j : ι, (S i j) ^ 2)
  let eps : ℕ → ℝ := fun k ↦
    ‖WithLp.toLp 2 (yTilde k - sTilde k)‖ / ‖WithLp.toLp 2 (sTilde k)‖
  have hWH : W * Hstar = S := by
    rw [← hS_sq, ← Matrix.mul_assoc, hWS, Matrix.one_mul]
  have hyTsT_diff : ∀ k, yTilde k - sTilde k = W *ᵥ (y k - Hstar *ᵥ s k) := fun k ↦ by
    dsimp only [yTilde, sTilde]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hWH]
  have hs_back : ∀ k, s k = W *ᵥ sTilde k := fun k ↦ by
    dsimp only [sTilde]
    rw [Matrix.mulVec_mulVec, hWS, Matrix.one_mulVec]
  have heps_le : ∀ k, eps k ≤
      C_W ^ 2 * (‖WithLp.toLp 2 (y k - Hstar *ᵥ s k)‖ / ‖WithLp.toLp 2 (s k)‖) := fun k ↦ by
    have hnum : ‖WithLp.toLp 2 (yTilde k - sTilde k)‖ ≤
        C_W * ‖WithLp.toLp 2 (y k - Hstar *ᵥ s k)‖ := by
      rw [hyTsT_diff k]
      exact norm_toLp_mulVec_le W (y k - Hstar *ᵥ s k)
    have hden : ‖WithLp.toLp 2 (s k)‖ ≤ C_W * ‖WithLp.toLp 2 (sTilde k)‖ := by
      nth_rw 1 [hs_back k]
      exact norm_toLp_mulVec_le W (sTilde k)
    have hsn_pos : 0 < ‖WithLp.toLp 2 (s k)‖ := norm_toLp_pos_of_ne_zero (hs k)
    have hsTn_pos : 0 < ‖WithLp.toLp 2 (sTilde k)‖ := norm_toLp_pos_of_ne_zero (hsT_ne k)
    have hCW_nn : 0 ≤ C_W := Real.sqrt_nonneg _
    dsimp only [eps]
    rw [div_le_iff₀ hsTn_pos]
    have hmul : ‖WithLp.toLp 2 (yTilde k - sTilde k)‖ * ‖WithLp.toLp 2 (s k)‖ ≤
        (C_W * ‖WithLp.toLp 2 (y k - Hstar *ᵥ s k)‖) * (C_W * ‖WithLp.toLp 2 (sTilde k)‖) :=
      mul_le_mul hnum hden (norm_nonneg _) (mul_nonneg hCW_nn (norm_nonneg _))
    have hdiv := (le_div_iff₀ hsn_pos).2 hmul
    calc
      ‖WithLp.toLp 2 (yTilde k - sTilde k)‖
          ≤ (C_W * ‖WithLp.toLp 2 (y k - Hstar *ᵥ s k)‖ *
              (C_W * ‖WithLp.toLp 2 (sTilde k)‖)) / ‖WithLp.toLp 2 (s k)‖ := hdiv
      _ = C_W ^ 2 * (‖WithLp.toLp 2 (y k - Hstar *ᵥ s k)‖ / ‖WithLp.toLp 2 (s k)‖) *
            ‖WithLp.toLp 2 (sTilde k)‖ := by ring
  have heps_summ : Summable eps :=
    Summable.of_nonneg_of_le (fun k ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) heps_le
      (hsumm.mul_left (C_W ^ 2))
  have heps_tendsto : Filter.Tendsto eps Filter.atTop (nhds 0) := heps_summ.tendsto_atTop_zero
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (heps_tendsto.eventually (Iio_mem_nhds (by norm_num :
      (0 : ℝ) < 1 / 2)))
  let qTilde : ℕ → ℝ := fun k ↦ (sTilde k ⬝ᵥ (A k *ᵥ sTilde k)) / (sTilde k ⬝ᵥ sTilde k)
  let rTilde : ℕ → ℝ := fun k ↦
    (sTilde k ⬝ᵥ (A k *ᵥ sTilde k)) ^ 2 /
      ((sTilde k ⬝ᵥ sTilde k) * ((A k *ᵥ sTilde k) ⬝ᵥ (A k *ᵥ sTilde k)))
  have hq_pos : ∀ k, 0 < qTilde k := fun k ↦
    div_pos (quad_pos_of_posDef (hA_pd k) (hsT_ne k)) (dotProduct_self_pos_of_ne_zero (hsT_ne k))
  have hr_pos : ∀ k, 0 < rTilde k := fun k ↦
    div_pos (sq_pos_of_pos (quad_pos_of_posDef (hA_pd k) (hsT_ne k)))
      (mul_pos (dotProduct_self_pos_of_ne_zero (hsT_ne k))
        (dotProduct_self_pos_of_ne_zero (mulVec_ne_zero_of_posDef (hA_pd k) (hsT_ne k))))
  have hr_le_one : ∀ k, rTilde k ≤ 1 := fun k ↦ by
    have hss := dotProduct_self_pos_of_ne_zero (hsT_ne k)
    have hAA := dotProduct_self_pos_of_ne_zero (mulVec_ne_zero_of_posDef (hA_pd k) (hsT_ne k))
    have hcs :
        (sTilde k ⬝ᵥ (A k *ᵥ sTilde k)) ^ 2 ≤
          (sTilde k ⬝ᵥ sTilde k) * ((A k *ᵥ sTilde k) ⬝ᵥ (A k *ᵥ sTilde k)) := by
      have hinner : sTilde k ⬝ᵥ (A k *ᵥ sTilde k) =
          ⟪WithLp.toLp 2 (sTilde k), WithLp.toLp 2 (A k *ᵥ sTilde k)⟫_ℝ := by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      have h2 : |⟪WithLp.toLp 2 (sTilde k), WithLp.toLp 2 (A k *ᵥ sTilde k)⟫_ℝ| ≤
          ‖WithLp.toLp 2 (sTilde k)‖ * ‖WithLp.toLp 2 (A k *ᵥ sTilde k)‖ :=
        abs_real_inner_le_norm _ _
      have hsq : |⟪WithLp.toLp 2 (sTilde k), WithLp.toLp 2 (A k *ᵥ sTilde k)⟫_ℝ| ^ 2 ≤
          (‖WithLp.toLp 2 (sTilde k)‖ * ‖WithLp.toLp 2 (A k *ᵥ sTilde k)‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [sq_abs, ← hinner, mul_pow, toLp_norm_sq_eq_dotProduct, toLp_norm_sq_eq_dotProduct] at hsq
      exact hsq
    exact (div_le_one (mul_pos hss hAA)).2 hcs
  have hlogr_nonneg : ∀ k, 0 ≤ -Real.log (rTilde k) := fun k ↦ by
    have hlog := Real.log_nonpos (hr_pos k).le (hr_le_one k)
    linarith
  have hqr_nonneg : ∀ k, 0 ≤ qTilde k / rTilde k - 1 - Real.log (qTilde k / rTilde k) := fun k ↦ by
    linarith [Real.log_le_sub_one_of_pos (div_pos (hq_pos k) (hr_pos k))]
  have hstep_eps : ∀ k ≥ K,
      ((yTilde k ⬝ᵥ yTilde k) / (yTilde k ⬝ᵥ sTilde k) - 1) -
          Real.log ((yTilde k ⬝ᵥ sTilde k) / (sTilde k ⬝ᵥ sTilde k)) ≤
        5 * eps k := fun k hk ↦ by
    have heps_lt : eps k < 1 / 2 := hK k hk
    have heps_nn : 0 ≤ eps k := div_nonneg (norm_nonneg _) (norm_nonneg _)
    let d := yTilde k - sTilde k
    have hss_pos : 0 < sTilde k ⬝ᵥ sTilde k := dotProduct_self_pos_of_ne_zero (hsT_ne k)
    have hsn_pos : 0 < ‖WithLp.toLp 2 (sTilde k)‖ := norm_toLp_pos_of_ne_zero (hsT_ne k)
    have hdn_eq : ‖WithLp.toLp 2 d‖ = eps k * ‖WithLp.toLp 2 (sTilde k)‖ := by
      dsimp only [eps, d]
      rw [div_mul_cancel₀ _ hsn_pos.ne']
    have hdd_eq : d ⬝ᵥ d = (eps k) ^ 2 * (sTilde k ⬝ᵥ sTilde k) := by
      rw [← toLp_norm_sq_eq_dotProduct, ← toLp_norm_sq_eq_dotProduct, hdn_eq, mul_pow]
    have hds_abs : |d ⬝ᵥ sTilde k| ≤ eps k * (sTilde k ⬝ᵥ sTilde k) := by
      have hinner : d ⬝ᵥ sTilde k = ⟪WithLp.toLp 2 d, WithLp.toLp 2 (sTilde k)⟫_ℝ := by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      rw [hinner]
      calc
        |⟪WithLp.toLp 2 d, WithLp.toLp 2 (sTilde k)⟫_ℝ|
            ≤ ‖WithLp.toLp 2 d‖ * ‖WithLp.toLp 2 (sTilde k)‖ := abs_real_inner_le_norm _ _
        _ = eps k * (‖WithLp.toLp 2 (sTilde k)‖ ^ 2) := by rw [hdn_eq]; ring
        _ = eps k * (sTilde k ⬝ᵥ sTilde k) := by rw [toLp_norm_sq_eq_dotProduct]
    have hys_low : (1 - eps k) * (sTilde k ⬝ᵥ sTilde k) ≤ yTilde k ⬝ᵥ sTilde k := by
      have hy_split : yTilde k = sTilde k + d := (add_sub_cancel _ _).symm
      rw [hy_split, add_dotProduct]
      have hds_low : -(eps k * (sTilde k ⬝ᵥ sTilde k)) ≤ d ⬝ᵥ sTilde k := by
        linarith [(abs_le.1 hds_abs).1]
      linarith
    have hyy_sub_ys : yTilde k ⬝ᵥ yTilde k - yTilde k ⬝ᵥ sTilde k ≤
        eps k * (1 + eps k) * (sTilde k ⬝ᵥ sTilde k) := by
      have hy_split : yTilde k = sTilde k + d := (add_sub_cancel _ _).symm
      have hcalc : yTilde k ⬝ᵥ yTilde k - yTilde k ⬝ᵥ sTilde k = d ⬝ᵥ sTilde k + d ⬝ᵥ d := by
        rw [hy_split, add_dotProduct, dotProduct_add, dotProduct_add, add_dotProduct,
          dotProduct_comm (sTilde k) d]
        ring
      have hds_up : d ⬝ᵥ sTilde k ≤ eps k * (sTilde k ⬝ᵥ sTilde k) := (abs_le.1 hds_abs).2
      rw [hcalc, hdd_eq]
      linarith
    have h1_sub_pos : 0 < 1 - eps k := by linarith
    have hM_term : (yTilde k ⬝ᵥ yTilde k) / (yTilde k ⬝ᵥ sTilde k) - 1 ≤ 3 * eps k := by
      have hEq : (yTilde k ⬝ᵥ yTilde k) / (yTilde k ⬝ᵥ sTilde k) - 1 =
          (yTilde k ⬝ᵥ yTilde k - yTilde k ⬝ᵥ sTilde k) / (yTilde k ⬝ᵥ sTilde k) := by
        field_simp [(hysT k).ne']
      rw [hEq, div_le_iff₀ (hysT k)]
      have h2 : eps k * (1 + eps k) ≤ 3 * eps k * (1 - eps k) := by
        nlinarith [heps_nn, heps_lt]
      have h3 : eps k * (1 + eps k) * (sTilde k ⬝ᵥ sTilde k) ≤
          3 * eps k * ((1 - eps k) * (sTilde k ⬝ᵥ sTilde k)) := by
        have := mul_le_mul_of_nonneg_right h2 hss_pos.le
        linarith
      have h4 : 3 * eps k * ((1 - eps k) * (sTilde k ⬝ᵥ sTilde k)) ≤
          3 * eps k * (yTilde k ⬝ᵥ sTilde k) :=
        mul_le_mul_of_nonneg_left hys_low (by positivity)
      linarith
    have hm_term : -Real.log ((yTilde k ⬝ᵥ sTilde k) / (sTilde k ⬝ᵥ sTilde k)) ≤ 2 * eps k := by
      have hratio_ge : 1 - eps k ≤ (yTilde k ⬝ᵥ sTilde k) / (sTilde k ⬝ᵥ sTilde k) :=
        (le_div_iff₀ hss_pos).2 hys_low
      have hlog1 : Real.log (1 - eps k) ≤
          Real.log ((yTilde k ⬝ᵥ sTilde k) / (sTilde k ⬝ᵥ sTilde k)) :=
        Real.log_le_log h1_sub_pos hratio_ge
      have hlog2 : -Real.log (1 - eps k) = Real.log (1 / (1 - eps k)) := by
        rw [Real.log_div one_ne_zero h1_sub_pos.ne', Real.log_one, zero_sub]
      have hlog3 : Real.log (1 / (1 - eps k)) ≤ 1 / (1 - eps k) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos one_pos h1_sub_pos)
      have hfrac : 1 / (1 - eps k) - 1 ≤ 2 * eps k := by
        have hEq : 1 / (1 - eps k) - 1 = eps k / (1 - eps k) := by
          field_simp [h1_sub_pos.ne']; ring
        rw [hEq, div_le_iff₀ h1_sub_pos]
        nlinarith [heps_nn, heps_lt]
      linarith
    linarith
  let term : ℕ → ℝ := fun k ↦
    (-Real.log (rTilde k)) + (qTilde k / rTilde k - 1 - Real.log (qTilde k / rTilde k))
  have hterm_nn : ∀ k, 0 ≤ term k := fun k ↦ add_nonneg (hlogr_nonneg k) (hqr_nonneg k)
  have hterm_eq : ∀ k, term k =
      bfgsPotential (A k) - bfgsPotential (A (k + 1)) +
        (((yTilde k ⬝ᵥ yTilde k) / (yTilde k ⬝ᵥ sTilde k) - 1) -
          Real.log ((yTilde k ⬝ᵥ sTilde k) / (sTilde k ⬝ᵥ sTilde k))) := fun k ↦ by
    have hpot := bfgsPotential_bfgsUpdate_eq (hA_pd k) (hsT_ne k) (hysT k)
    dsimp only at hpot
    rw [← hA_succ k] at hpot
    dsimp only [term, qTilde, rTilde]
    linarith
  have hterm_le : ∀ k ≥ K,
      term k ≤ bfgsPotential (A k) - bfgsPotential (A (k + 1)) + 5 * eps k := fun k hk ↦ by
    rw [hterm_eq k]
    linarith [hstep_eps k hk]
  have heps_shift : Summable (fun j : ℕ ↦ eps (j + K)) :=
    (summable_nat_add_iff K).2 heps_summ
  have hsum_range_le : ∀ n : ℕ,
      ∑ j ∈ Finset.range n, term (j + K) ≤
        (bfgsPotential (A K) - Fintype.card ι) + 5 * ∑' j : ℕ, eps (j + K) := fun n ↦ by
    have h1 : ∑ j ∈ Finset.range n, term (j + K) ≤
        ∑ j ∈ Finset.range n,
          (bfgsPotential (A (j + K)) - bfgsPotential (A (j + K + 1)) + 5 * eps (j + K)) :=
      Finset.sum_le_sum fun j _ ↦ hterm_le (j + K) (Nat.le_add_left K j)
    have htele : ∀ m : ℕ, ∑ j ∈ Finset.range m,
        (bfgsPotential (A (j + K)) - bfgsPotential (A (j + K + 1))) =
        bfgsPotential (A K) - bfgsPotential (A (m + K)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, ih, show m + 1 + K = m + K + 1 by ring]
          ring
    have hsplit : ∑ j ∈ Finset.range n,
        (bfgsPotential (A (j + K)) - bfgsPotential (A (j + K + 1)) + 5 * eps (j + K)) =
        (bfgsPotential (A K) - bfgsPotential (A (n + K))) +
          5 * ∑ j ∈ Finset.range n, eps (j + K) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele n]
    have hlow_pot : (Fintype.card ι : ℝ) ≤ bfgsPotential (A (n + K)) :=
      card_le_bfgsPotential (hA_pd (n + K))
    have heps_sum_le : ∑ j ∈ Finset.range n, eps (j + K) ≤ ∑' j : ℕ, eps (j + K) :=
      heps_shift.sum_le_tsum (Finset.range n) (fun j _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))
    linarith
  have hterm_summ : Summable (fun j : ℕ ↦ term (j + K)) :=
    summable_of_sum_range_le (fun j ↦ hterm_nn (j + K)) hsum_range_le
  have hterm_tendsto : Filter.Tendsto term Filter.atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat K).1 hterm_summ.tendsto_atTop_zero
  have hlogr_tendsto : Filter.Tendsto (fun k ↦ -Real.log (rTilde k)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hterm_tendsto
      hlogr_nonneg (fun k ↦ le_add_of_nonneg_right (hqr_nonneg k))
  have hqr_diff_tendsto : Filter.Tendsto
      (fun k ↦ qTilde k / rTilde k - 1 - Real.log (qTilde k / rTilde k)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hterm_tendsto
      hqr_nonneg (fun k ↦ le_add_of_nonneg_left (hlogr_nonneg k))
  have hr_tendsto : Filter.Tendsto rTilde Filter.atTop (nhds 1) := by
    have hlog_neg : Filter.Tendsto (fun k ↦ Real.log (rTilde k)) Filter.atTop (nhds 0) := by
      simpa only [neg_zero, neg_neg] using hlogr_tendsto.neg
    have hexp : Filter.Tendsto (fun k ↦ Real.exp (Real.log (rTilde k))) Filter.atTop
        (nhds (Real.exp 0)) := (Real.continuous_exp.tendsto 0).comp hlog_neg
    rw [Real.exp_zero] at hexp
    exact hexp.congr fun k ↦ Real.exp_log (hr_pos k)
  have hqr_tendsto : Filter.Tendsto (fun k ↦ qTilde k / rTilde k) Filter.atTop (nhds 1) :=
    tendsto_one_of_sub_one_sub_log_tendsto_zero (fun k ↦ div_pos (hq_pos k) (hr_pos k))
      hqr_diff_tendsto
  have hq_tendsto : Filter.Tendsto qTilde Filter.atTop (nhds 1) := by
    have hmul := hqr_tendsto.mul hr_tendsto
    rw [one_mul] at hmul
    exact hmul.congr fun k ↦ div_mul_cancel₀ (qTilde k) (hr_pos k).ne'
  have htilde_sq_tendsto : Filter.Tendsto
      (fun k ↦ (‖WithLp.toLp 2 ((A k - 1) *ᵥ sTilde k)‖ / ‖WithLp.toLp 2 (sTilde k)‖) ^ 2)
      Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun k ↦ qTilde k ^ 2 / rTilde k - 2 * qTilde k + 1)
        Filter.atTop (nhds (1 ^ 2 / 1 - 2 * 1 + 1)) :=
      (((hq_tendsto.pow 2).div hr_tendsto one_ne_zero).sub
        (tendsto_const_nhds.mul hq_tendsto)).add tendsto_const_nhds
    norm_num at hlim
    refine hlim.congr fun k ↦ ?_
    have hss : 0 < sTilde k ⬝ᵥ sTilde k := dotProduct_self_pos_of_ne_zero (hsT_ne k)
    have hsAs : 0 < sTilde k ⬝ᵥ (A k *ᵥ sTilde k) := quad_pos_of_posDef (hA_pd k) (hsT_ne k)
    have hAA : 0 < (A k *ᵥ sTilde k) ⬝ᵥ (A k *ᵥ sTilde k) :=
      dotProduct_self_pos_of_ne_zero (mulVec_ne_zero_of_posDef (hA_pd k) (hsT_ne k))
    have hnum_eq :
        ((A k - 1) *ᵥ sTilde k) ⬝ᵥ ((A k - 1) *ᵥ sTilde k) =
          (A k *ᵥ sTilde k) ⬝ᵥ (A k *ᵥ sTilde k) - 2 * (sTilde k ⬝ᵥ (A k *ᵥ sTilde k)) +
            sTilde k ⬝ᵥ sTilde k := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        dotProduct_comm (A k *ᵥ sTilde k) (sTilde k)]
      ring
    have hdiv_eq :
        (‖WithLp.toLp 2 ((A k - 1) *ᵥ sTilde k)‖ / ‖WithLp.toLp 2 (sTilde k)‖) ^ 2 =
          ((A k - 1) *ᵥ sTilde k) ⬝ᵥ ((A k - 1) *ᵥ sTilde k) / (sTilde k ⬝ᵥ sTilde k) := by
      rw [div_pow, toLp_norm_sq_eq_dotProduct, toLp_norm_sq_eq_dotProduct]
    rw [hdiv_eq, hnum_eq]
    dsimp only [qTilde, rTilde]
    field_simp [hss.ne', hsAs.ne', hAA.ne']
  have htilde_tendsto : Filter.Tendsto
      (fun k ↦ ‖WithLp.toLp 2 ((A k - 1) *ᵥ sTilde k)‖ / ‖WithLp.toLp 2 (sTilde k)‖)
      Filter.atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htilde_sq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦
      Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))
  have hback : ∀ k, (B k - Hstar) *ᵥ s k = S *ᵥ ((A k - 1) *ᵥ sTilde k) := fun k ↦ by
    have hmat : B k - Hstar = S * (A k - 1) * S := by
      calc
        B k - Hstar = 1 * B k * 1 - S * S := by rw [Matrix.one_mul, Matrix.mul_one, hS_sq]
        _ = (S * W) * B k * (W * S) - S * S := by rw [hSW, hWS]
        _ = S * (W * B k * W) * S - S * S := by simp only [Matrix.mul_assoc]
        _ = S * (A k - 1) * S := by
          dsimp only [A]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    rw [hmat, ← Matrix.mulVec_mulVec (s k) (S * (A k - 1)) S,
      ← Matrix.mulVec_mulVec (S *ᵥ s k) S (A k - 1)]
  have hmain_le : ∀ k,
      ‖WithLp.toLp 2 ((B k - Hstar) *ᵥ s k)‖ / ‖WithLp.toLp 2 (s k)‖ ≤
        C_S ^ 2 *
          (‖WithLp.toLp 2 ((A k - 1) *ᵥ sTilde k)‖ / ‖WithLp.toLp 2 (sTilde k)‖) := fun k ↦ by
    have h1 : ‖WithLp.toLp 2 ((B k - Hstar) *ᵥ s k)‖ ≤
        C_S * ‖WithLp.toLp 2 ((A k - 1) *ᵥ sTilde k)‖ := by
      rw [hback k]
      exact norm_toLp_mulVec_le S _
    have h2 : ‖WithLp.toLp 2 (sTilde k)‖ ≤ C_S * ‖WithLp.toLp 2 (s k)‖ :=
      norm_toLp_mulVec_le S (s k)
    have hsn_pos : 0 < ‖WithLp.toLp 2 (s k)‖ := norm_toLp_pos_of_ne_zero (hs k)
    have hsTn_pos : 0 < ‖WithLp.toLp 2 (sTilde k)‖ := norm_toLp_pos_of_ne_zero (hsT_ne k)
    have hCS_nn : 0 ≤ C_S := Real.sqrt_nonneg _
    rw [div_le_iff₀ hsn_pos]
    have hmul : ‖WithLp.toLp 2 ((B k - Hstar) *ᵥ s k)‖ * ‖WithLp.toLp 2 (sTilde k)‖ ≤
        (C_S * ‖WithLp.toLp 2 ((A k - 1) *ᵥ sTilde k)‖) * (C_S * ‖WithLp.toLp 2 (s k)‖) :=
      mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hCS_nn (norm_nonneg _))
    have hdiv := (le_div_iff₀ hsTn_pos).2 hmul
    calc
      ‖WithLp.toLp 2 ((B k - Hstar) *ᵥ s k)‖
          ≤ (C_S * ‖WithLp.toLp 2 ((A k - 1) *ᵥ sTilde k)‖ * (C_S * ‖WithLp.toLp 2 (s k)‖)) /
              ‖WithLp.toLp 2 (sTilde k)‖ := hdiv
      _ = C_S ^ 2 *
            (‖WithLp.toLp 2 ((A k - 1) *ᵥ sTilde k)‖ / ‖WithLp.toLp 2 (sTilde k)‖) *
            ‖WithLp.toLp 2 (s k)‖ := by ring
  have hrhs_tendsto : Filter.Tendsto
      (fun k ↦ C_S ^ 2 *
        (‖WithLp.toLp 2 ((A k - 1) *ᵥ sTilde k)‖ / ‖WithLp.toLp 2 (sTilde k)‖))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using htilde_tendsto.const_mul (C_S ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tendsto
    (fun k ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) hmain_le

end DennisMore

/-! ### 5. Superlinear Convergence of BFGS -/

section Superlinear

private lemma mul_norm_le_norm_mulVec {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} {m : ℝ}
    (hcurv : ∀ v : ι → ℝ, m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v))
    (u : EuclideanSpace ℝ ι) :
    m * ‖u‖ ≤ ‖WithLp.toLp 2 (H *ᵥ u.ofLp)‖ := by
  by_cases hu : u = 0
  · simp [hu]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hnorm_sq : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
      have h := toLp_norm_sq_eq_dotProduct u.ofLp
      have heq : WithLp.toLp 2 u.ofLp = u := rfl
      rw [heq] at h
      exact h.symm
    have hquad := hcurv u.ofLp
    have hinner : u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) =
        ⟪u, WithLp.toLp 2 (H *ᵥ u.ofLp)⟫_ℝ := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    have hcs := real_inner_le_norm u (WithLp.toLp 2 (H *ᵥ u.ofLp))
    rw [hnorm_sq, hinner] at hquad
    have hsq : m * ‖u‖ ^ 2 ≤ ‖u‖ * ‖WithLp.toLp 2 (H *ᵥ u.ofLp)‖ := hquad.trans hcs
    have hmul : ‖u‖ * (m * ‖u‖) ≤ ‖u‖ * ‖WithLp.toLp 2 (H *ᵥ u.ofLp)‖ := by
      calc
        ‖u‖ * (m * ‖u‖) = m * ‖u‖ ^ 2 := by ring
        _ ≤ ‖u‖ * ‖WithLp.toLp 2 (H *ᵥ u.ofLp)‖ := hsq
    exact le_of_mul_le_mul_left hmul hu_pos

private lemma superlinear_step_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {Ω : Set (EuclideanSpace ℝ ι)}
    {xStar : EuclideanSpace ℝ ι} {r m L C_H : ℝ} (hΩ : IsOpen Ω)
    (hball : Metric.ball xStar r ⊆ Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hgradStar : ∇ f xStar = 0)
    (hcurv_star : ∀ v : ι → ℝ, m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrix f xStar *ᵥ v))
    (hL : 0 ≤ L)
    (hLip : ∀ z ∈ Metric.ball xStar r, ∀ v : ι → ℝ,
      ‖WithLp.toLp 2 ((hessianMatrix f z - hessianMatrix f xStar) *ᵥ v)‖ ≤
        L * ‖z - xStar‖ * ‖WithLp.toLp 2 v‖)
    (hCH : C_H = Real.sqrt (∑ i : ι, ∑ j : ι, (hessianMatrix f xStar i j) ^ 2))
    {xk xk1 : EuclideanSpace ℝ ι} {Bk : Matrix ι ι ℝ} {βk ηk δk : ℝ}
    (hxStar_mem : xStar ∈ Metric.ball xStar r) (hxk_mem : xk ∈ Metric.ball xStar r)
    (hne : xk1 ≠ xk)
    (hstep : Bk *ᵥ (xk1 - xk).ofLp = -(βk • (∇ f xk).ofLp))
    (hηk : ηk = ‖WithLp.toLp 2 ((Bk - hessianMatrix f xStar) *ᵥ (xk1 - xk).ofLp)‖ / ‖xk1 - xk‖)
    (hδk : δk = |1 - βk| * (C_H + L * r) + L * ‖xk - xStar‖) :
    m * ‖xk1 - xStar‖ ≤ ηk * (‖xk1 - xStar‖ + ‖xk - xStar‖) + δk * ‖xk - xStar‖ := by
  have hseg_ball : segment ℝ xStar xk ⊆ Metric.ball xStar r :=
    (convex_ball xStar r).segment_subset hxStar_mem hxk_mem
  have hrem_star :
      ‖∇ f xk - WithLp.toLp 2 (hessianMatrix f xStar *ᵥ (xk - xStar).ofLp)‖ ≤
        L * ‖xk - xStar‖ * ‖xk - xStar‖ := by
    have h := norm_gradient_sub_gradient_sub_hessianMatrix_le hΩ hf xStar
      (hseg_ball.trans hball) hL (fun z hz v ↦ hLip z (hseg_ball hz) v)
    simpa only [hgradStar, sub_zero, sub_self, norm_zero,
      max_eq_left (norm_nonneg (xk - xStar))] using h
  have hr_lt : ‖xk - xStar‖ < r := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hxk_mem
  have hgrad_bound : ‖∇ f xk‖ ≤ (C_H + L * r) * ‖xk - xStar‖ := by
    have hH_bd : ‖WithLp.toLp 2 (hessianMatrix f xStar *ᵥ (xk - xStar).ofLp)‖ ≤
        C_H * ‖xk - xStar‖ := by
      have h := norm_toLp_mulVec_le (hessianMatrix f xStar) (xk - xStar).ofLp
      have heq : WithLp.toLp 2 (xk - xStar).ofLp = xk - xStar := rfl
      rw [heq, ← hCH] at h
      exact h
    have htri := norm_le_norm_sub_add (∇ f xk)
      (WithLp.toLp 2 (hessianMatrix f xStar *ᵥ (xk - xStar).ofLp))
    have hrem_r : L * ‖xk - xStar‖ * ‖xk - xStar‖ ≤ L * r * ‖xk - xStar‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_lt.le hL) (norm_nonneg _)
    linarith only [htri, hrem_star, hH_bd, hrem_r]
  have hid :
      WithLp.toLp 2 (hessianMatrix f xStar *ᵥ (xk1 - xStar).ofLp) =
        -WithLp.toLp 2 ((Bk - hessianMatrix f xStar) *ᵥ (xk1 - xk).ofLp) + (1 - βk) • ∇ f xk +
          (WithLp.toLp 2 (hessianMatrix f xStar *ᵥ (xk - xStar).ofLp) - ∇ f xk) := by
    ext i
    have hstep_i := congr_fun hstep i
    have hs_diff : (xk1 - xStar).ofLp = (xk1 - xk).ofLp + (xk - xStar).ofLp := by
      ext j; simp [sub_eq_add_neg, add_assoc]
    rw [hs_diff, Matrix.mulVec_add]
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Pi.add_apply, Matrix.sub_mulVec, Pi.sub_apply]
    have hBs_i : (Bk *ᵥ (xk1 - xk).ofLp) i = -(βk * (∇ f xk).ofLp i) := by
      simpa only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] using hstep_i
    linarith only [hBs_i]
  have hnorm_lhs : m * ‖xk1 - xStar‖ ≤
      ‖WithLp.toLp 2 (hessianMatrix f xStar *ᵥ (xk1 - xStar).ofLp)‖ :=
    mul_norm_le_norm_mulVec hcurv_star (xk1 - xStar)
  have hs_pos : 0 < ‖xk1 - xk‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hnorm_p1 : ‖-WithLp.toLp 2 ((Bk - hessianMatrix f xStar) *ᵥ (xk1 - xk).ofLp)‖ ≤
      ηk * (‖xk1 - xStar‖ + ‖xk - xStar‖) := by
    rw [norm_neg]
    have heq : ‖WithLp.toLp 2 ((Bk - hessianMatrix f xStar) *ᵥ (xk1 - xk).ofLp)‖ =
        ηk * ‖xk1 - xk‖ := by
      rw [hηk, div_mul_cancel₀ _ hs_pos.ne']
    have hs_le : ‖xk1 - xk‖ ≤ ‖xk1 - xStar‖ + ‖xk - xStar‖ := by
      simpa only [sub_sub_sub_cancel_right] using norm_sub_le (xk1 - xStar) (xk - xStar)
    have hη_nn : 0 ≤ ηk := by rw [hηk]; exact div_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [heq]
    exact mul_le_mul_of_nonneg_left hs_le hη_nn
  have hnorm_p2 : ‖(1 - βk) • ∇ f xk‖ ≤ |1 - βk| * (C_H + L * r) * ‖xk - xStar‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul_of_nonneg_left hgrad_bound (abs_nonneg (1 - βk))
    linarith only [hmul]
  have hnorm_p3 : ‖WithLp.toLp 2 (hessianMatrix f xStar *ᵥ (xk - xStar).ofLp) - ∇ f xk‖ ≤
      L * ‖xk - xStar‖ * ‖xk - xStar‖ := by
    rw [norm_sub_rev]; exact hrem_star
  have htri :
      ‖WithLp.toLp 2 (hessianMatrix f xStar *ᵥ (xk1 - xStar).ofLp)‖ ≤
        ‖-WithLp.toLp 2 ((Bk - hessianMatrix f xStar) *ᵥ (xk1 - xk).ofLp)‖ +
          ‖(1 - βk) • ∇ f xk‖ +
          ‖WithLp.toLp 2 (hessianMatrix f xStar *ᵥ (xk - xStar).ofLp) - ∇ f xk‖ := by
    rw [hid]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [hδk]
  linarith only [hnorm_lhs, htri, hnorm_p1, hnorm_p2, hnorm_p3]

/-- **Superlinear convergence of BFGS**: under $C^2$ regularity near a stationary point `xStar`
with strong convexity and local Hessian Lipschitz continuity on `Metric.ball xStar r ⊆ Ω`, if
`B (k + 1) = bfgsUpdate (B k) s_k y_k` with `s_k ≠ 0`, `y_k ⬝ᵥ s_k > 0`, `∑ k, ‖x_k - xStar‖ < ∞`,
and `B_k s_k = -β_k ∇ f(x_k)` with `β_k → 1`, then `x_k → xStar` q-superlinearly. -/
theorem bfgs_superlinear_of_summable_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {Ω : Set (EuclideanSpace ℝ ι)}
    {xStar : EuclideanSpace ℝ ι} {r m L : ℝ} (hr : 0 < r) (hΩ : IsOpen Ω)
    (hball : Metric.ball xStar r ⊆ Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hgradStar : ∇ f xStar = 0) (hm : 0 < m)
    (hcurv : ∀ z ∈ Metric.ball xStar r, ∀ v : ι → ℝ,
      m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrix f z *ᵥ v))
    (hL : 0 ≤ L)
    (hLip : ∀ z ∈ Metric.ball xStar r, ∀ v : ι → ℝ,
      ‖WithLp.toLp 2 ((hessianMatrix f z - hessianMatrix f xStar) *ᵥ v)‖ ≤
        L * ‖z - xStar‖ * ‖WithLp.toLp 2 v‖)
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {β : ℕ → ℝ}
    (hB0 : (B 0).PosDef)
    (hBsucc : ∀ k, B (k + 1) = bfgsUpdate (B k) ((x (k + 1) - x k).ofLp)
      ((∇ f (x (k + 1)) - ∇ f (x k)).ofLp))
    (hs : ∀ k, x (k + 1) ≠ x k)
    (hys : ∀ k, 0 < (∇ f (x (k + 1)) - ∇ f (x k)).ofLp ⬝ᵥ (x (k + 1) - x k).ofLp)
    (hsumm : Summable (fun k ↦ ‖x k - xStar‖))
    (hstep : ∀ k, B k *ᵥ (x (k + 1) - x k).ofLp = -(β k • (∇ f (x k)).ofLp))
    (hβ : Filter.Tendsto β Filter.atTop (nhds 1)) :
    (∀ ε > 0, ∀ᶠ k in Filter.atTop, ‖x (k + 1) - xStar‖ ≤ ε * ‖x k - xStar‖) ∧
      Filter.Tendsto (fun k ↦ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖) Filter.atTop (nhds 0) := by
  let s : ℕ → ι → ℝ := fun k ↦ (x (k + 1) - x k).ofLp
  let y : ℕ → ι → ℝ := fun k ↦ (∇ f (x (k + 1)) - ∇ f (x k)).ofLp
  have hxStar_mem : xStar ∈ Metric.ball xStar r := Metric.mem_ball_self hr
  have hxStar_cd : ContDiffAt ℝ 2 f xStar := hf.contDiffAt (hΩ.mem_nhds (hball hxStar_mem))
  have hHstar_symm : (hessianMatrix f xStar).IsSymm := hessianMatrix_isSymm hxStar_cd
  have hHstar_pd : (hessianMatrix f xStar).PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hHstar_symm) fun v hv ↦ by
      simpa only [star_trivial] using
        lt_of_lt_of_le (mul_pos hm (dotProduct_self_pos_of_ne_zero hv)) (hcurv xStar hxStar_mem v)
  have hs_ne : ∀ k, s k ≠ 0 := fun k h0 ↦ hs k (sub_eq_zero.mp (by ext i; exact congr_fun h0 i))
  have hx_tendsto : Filter.Tendsto (fun k ↦ ‖x k - xStar‖) Filter.atTop (nhds 0) :=
    hsumm.tendsto_atTop_zero
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (hx_tendsto.eventually (Iio_mem_nhds hr))
  have hball_mem : ∀ k ≥ K, x k ∈ Metric.ball xStar r := fun k hk ↦ by
    rw [Metric.mem_ball, dist_eq_norm]; exact hK k hk
  have hLip_step : ∀ k ≥ K,
      ‖WithLp.toLp 2 (y k - hessianMatrix f xStar *ᵥ s k)‖ / ‖WithLp.toLp 2 (s k)‖ ≤
        L * (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) := fun k hk ↦ by
    have hseg_ball : segment ℝ (x k) (x (k + 1)) ⊆ Metric.ball xStar r :=
      (convex_ball xStar r).segment_subset (hball_mem k hk)
        (hball_mem (k + 1) (Nat.le_succ_of_le hk))
    have hrem := norm_gradient_sub_gradient_sub_hessianMatrix_le hΩ hf xStar
      (hseg_ball.trans hball) hL (fun z hz v ↦ hLip z (hseg_ball hz) v)
    have hdiff_eq : WithLp.toLp 2 (y k - hessianMatrix f xStar *ᵥ s k) =
        ∇ f (x (k + 1)) - ∇ f (x k) -
          WithLp.toLp 2 (hessianMatrix f xStar *ᵥ (x (k + 1) - x k).ofLp) := rfl
    have hs_eq : WithLp.toLp 2 (s k) = x (k + 1) - x k := rfl
    have hs_pos : 0 < ‖WithLp.toLp 2 (s k)‖ := norm_toLp_pos_of_ne_zero (hs_ne k)
    rw [hdiff_eq, hs_eq, div_le_iff₀ hs_pos]
    have hmax : max ‖x (k + 1) - xStar‖ ‖x k - xStar‖ ≤
        ‖x (k + 1) - xStar‖ + ‖x k - xStar‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    exact hrem.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmax hL) (norm_nonneg _))
  have hsumm_shift :
      Summable (fun j : ℕ ↦ L * (‖x (j + K + 1) - xStar‖ + ‖x (j + K) - xStar‖)) :=
    (((summable_nat_add_iff (K + 1)).2 hsumm).add ((summable_nat_add_iff K).2 hsumm)).mul_left L
  have hsumm_ys : Summable
      (fun k ↦ ‖WithLp.toLp 2 (y k - hessianMatrix f xStar *ᵥ s k)‖ / ‖WithLp.toLp 2 (s k)‖) := by
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le (fun j ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun j ↦ hLip_step (j + K) (Nat.le_add_left K j)) ?_
    simpa only [add_assoc, add_comm 1 K] using hsumm_shift
  have hDM : Filter.Tendsto
      (fun k ↦ ‖WithLp.toLp 2 ((B k - hessianMatrix f xStar) *ᵥ s k)‖ / ‖WithLp.toLp 2 (s k)‖)
      Filter.atTop (nhds 0) :=
    bfgs_dennis_more_tendsto hHstar_pd hB0 hBsucc hs_ne hys hsumm_ys
  let η : ℕ → ℝ := fun k ↦
    ‖WithLp.toLp 2 ((B k - hessianMatrix f xStar) *ᵥ (x (k + 1) - x k).ofLp)‖ / ‖x (k + 1) - x k‖
  have hη_tendsto : Filter.Tendsto η Filter.atTop (nhds 0) := hDM.congr fun _ ↦ rfl
  let C_H : ℝ := Real.sqrt (∑ i : ι, ∑ j : ι, (hessianMatrix f xStar i j) ^ 2)
  let δ : ℕ → ℝ := fun k ↦ |1 - β k| * (C_H + L * r) + L * ‖x k - xStar‖
  have hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhds 0) := by
    have h1β : Filter.Tendsto (fun k ↦ |1 - β k|) Filter.atTop (nhds 0) := by
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hβ
      rw [sub_self] at hsub
      simpa only [abs_zero] using hsub.abs
    simpa only [zero_mul, mul_zero, add_zero] using
      (h1β.mul_const (C_H + L * r)).add (hx_tendsto.const_mul L)
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.1 (hη_tendsto.eventually (Iio_mem_nhds (half_pos hm)))
  let qseq : ℕ → ℝ := fun k ↦ (η k + δ k) / (m / 2)
  have hq_tendsto : Filter.Tendsto qseq Filter.atTop (nhds 0) := by
    simpa only [add_zero, zero_div] using (hη_tendsto.add hδ_tendsto).div_const (m / 2)
  have hq_bound : ∀ᶠ k in Filter.atTop, ‖x (k + 1) - xStar‖ ≤ qseq k * ‖x k - xStar‖ := by
    refine Filter.eventually_atTop.2 ⟨max K K₂, fun k hk ↦ ?_⟩
    have hη_lt : η k < m / 2 := hK₂ k (le_trans (le_max_right _ _) hk)
    have hbd := superlinear_step_bound hΩ hball hf hgradStar (hcurv xStar hxStar_mem) hL hLip
      rfl hxStar_mem (hball_mem k (le_trans (le_max_left _ _) hk)) (hs k) (hstep k) rfl rfl
    have hhalf_pos : 0 < m / 2 := half_pos hm
    have hmul : (m / 2) * ‖x (k + 1) - xStar‖ ≤ (m - η k) * ‖x (k + 1) - xStar‖ :=
      mul_le_mul_of_nonneg_right (by linarith only [hη_lt]) (norm_nonneg _)
    have h1 : (m / 2) * ‖x (k + 1) - xStar‖ ≤ (η k + δ k) * ‖x k - xStar‖ := by
      linarith only [hbd, hmul]
    calc
      ‖x (k + 1) - xStar‖ = ((m / 2) * ‖x (k + 1) - xStar‖) / (m / 2) := by
        field_simp [hhalf_pos.ne']
      _ ≤ ((η k + δ k) * ‖x k - xStar‖) / (m / 2) :=
        div_le_div_of_nonneg_right h1 hhalf_pos.le
      _ = qseq k * ‖x k - xStar‖ := by dsimp only [qseq]; ring
  constructor
  · intro ε hε
    filter_upwards [hq_bound, hq_tendsto.eventually (Iic_mem_nhds hε)] with k hbk hqk
    exact hbk.trans (mul_le_mul_of_nonneg_right hqk (norm_nonneg _))
  · have hdiv_le : ∀ᶠ k in Filter.atTop, ‖x (k + 1) - xStar‖ / ‖x k - xStar‖ ≤ qseq k := by
      filter_upwards [hq_bound] with k hbk
      by_cases h0 : ‖x k - xStar‖ = 0
      · have hη0 : 0 ≤ η k := div_nonneg (norm_nonneg _) (norm_nonneg _)
        have hδ0 : 0 ≤ δ k := by dsimp only [δ]; positivity
        simpa [h0] using div_nonneg (add_nonneg hη0 hδ0) (half_pos hm).le
      · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).2 hbk
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq_tendsto ?_ hdiv_le
    exact Filter.Eventually.of_forall fun k ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)

end Superlinear

/-! ### 6. Positive Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma hasFDerivAt_coord_sq2 (i : Fin 2) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ (y i) ^ 2) ((2 * x i) • proj2 i) x := by
  simpa [pow_one, mul_comm] using (proj2 i).hasFDerivAt.pow 2

private lemma grad_apply_eq_fderiv_single {f : R2 → ℝ} (z : R2) (j : Fin 2) :
    (∇ f z).ofLp j = fderiv ℝ f z (EuclideanSpace.single j (1 : ℝ)) := by
  have hinner : (∇ f z).ofLp j = ⟪∇ f z, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
    simp only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
  rw [hinner, gradient, InnerProductSpace.toDual_symm_apply]

private lemma bfgsUpdate_exact_secant {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
    (hH : H.IsSymm) (s : ι → ℝ) :
    bfgsUpdate H s (H *ᵥ s) = H := by
  have hsym : (H *ᵥ s) ⬝ᵥ s = s ⬝ᵥ (H *ᵥ s) := by
    rw [dotProduct_comm, ← hH.dotProduct_mulVec_comm, dotProduct_comm]
  rw [bfgsUpdate_def, hsym, sub_add_cancel]

/-- **Positive quadratic witness on `EuclideanSpace ℝ (Fin 2)`**:
for `f z = (1 / 2) * (z 0 ^ 2 + 2 * z 1 ^ 2)`, `x 0 = (1, 1)`, `β k = 1 - (1 / 2) ^ (k + 1)`, and
`B k = Matrix.of ![![1, 0], ![0, 2]]`, every hypothesis and the superlinear convergence
conclusion of `Optimization.bfgs_superlinear_of_summable_sub` hold, and
`2 ≤ bfgsPotential (B k)`. -/
theorem bfgs_witness_quadratic_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2))
      (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (β : ℕ → ℝ),
      (∀ z, f z = (1 / 2 : ℝ) * (z 0 ^ 2 + 2 * z 1 ^ 2)) ∧
      x 0 = WithLp.toLp 2 ![1, 1] ∧
      (∀ k, β k = 1 - (1 / 2 : ℝ) ^ (k + 1)) ∧
      (∀ k, B k = Matrix.of ![![1, 0], ![0, 2]]) ∧
      ContDiffOn ℝ 2 f Set.univ ∧
      ∇ f 0 = 0 ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), ∀ v : Fin 2 → ℝ,
        1 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrix f z *ᵥ v)) ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), ∀ v : Fin 2 → ℝ,
        ‖WithLp.toLp 2 ((hessianMatrix f z - hessianMatrix f 0) *ᵥ v)‖ ≤
          0 * ‖z - 0‖ * ‖WithLp.toLp 2 v‖) ∧
      (B 0).PosDef ∧
      (∀ k, B (k + 1) = bfgsUpdate (B k) ((x (k + 1) - x k).ofLp)
        ((∇ f (x (k + 1)) - ∇ f (x k)).ofLp)) ∧
      (∀ k, x (k + 1) ≠ x k) ∧
      (∀ k, 0 < (∇ f (x (k + 1)) - ∇ f (x k)).ofLp ⬝ᵥ (x (k + 1) - x k).ofLp) ∧
      Summable (fun k ↦ ‖x k - 0‖) ∧
      (∀ k, B k *ᵥ (x (k + 1) - x k).ofLp = -(β k • (∇ f (x k)).ofLp)) ∧
      Filter.Tendsto β Filter.atTop (nhds 1) ∧
      (∀ ε > 0, ∀ᶠ k in Filter.atTop, ‖x (k + 1) - 0‖ ≤ ε * ‖x k - 0‖) ∧
      Filter.Tendsto (fun k ↦ ‖x (k + 1) - 0‖ / ‖x k - 0‖) Filter.atTop (nhds 0) ∧
      (∀ k, (2 : ℝ) ≤ bfgsPotential (B k)) := by
  let f : R2 → ℝ := fun z ↦ (1 / 2 : ℝ) * ((z 0) ^ 2 + 2 * (z 1) ^ 2)
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
  let β : ℕ → ℝ := fun k ↦ 1 - (1 / 2 : ℝ) ^ (k + 1)
  let x : ℕ → R2 := Nat.rec (WithLp.toLp 2 ![1, 1]) (fun k prev ↦ ((1 / 2 : ℝ) ^ (k + 1)) • prev)
  let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ H
  have hcd : ContDiff ℝ 2 f :=
    contDiff_const.mul
      (((proj2 0).contDiff.pow 2).add (contDiff_const.mul ((proj2 1).contDiff.pow 2)))
  have hfd : ∀ z : R2, fderiv ℝ f z = (z 0) • proj2 0 + (2 * z 1) • proj2 1 := fun z ↦ by
    have h1 := ((hasFDerivAt_coord_sq2 0 z).add
      ((hasFDerivAt_coord_sq2 1 z).const_mul (2 : ℝ))).const_mul (1 / 2 : ℝ)
    convert h1.fderiv using 1; ext v; simp [proj2]; ring
  have hgrad : ∀ z : R2, (∇ f z).ofLp = H *ᵥ z.ofLp := fun z ↦ by
    ext j; rw [grad_apply_eq_fderiv_single z j, hfd z]
    fin_cases j <;> simp [H, proj2, mulVec, dotProduct, Fin.sum_univ_two]
  have hgrad0 : ∇ f 0 = 0 := by
    ext j; have := congr_fun (hgrad 0) j; simpa [mulVec_zero] using this
  have hfderiv2 : ∀ z : R2,
      fderiv ℝ (fderiv ℝ f) z = (proj2 0).smulRight (proj2 0) +
        ((2 : ℝ) • proj2 1).smulRight (proj2 1) := fun z ↦ by
    have hEq : fderiv ℝ f = fun y : R2 ↦ (y 0) • proj2 0 + (2 * y 1) • proj2 1 := funext hfd
    rw [hEq]
    have d0 := (proj2 0).hasFDerivAt (x := z) |>.smul_const (proj2 0)
    have d1 := ((proj2 1).hasFDerivAt (x := z) |>.const_mul (2 : ℝ)).smul_const (proj2 1)
    exact (d0.add d1).fderiv
  have hHess : ∀ z : R2, hessianMatrix f z = H := fun z ↦ by
    ext j k; rw [hessianMatrix_apply, hfderiv2 z]
    fin_cases j <;> fin_cases k <;> norm_num [H, proj2]
  have hH_symm : H.IsSymm := by ext j k; fin_cases j <;> fin_cases k <;> norm_num [H]
  have hcurv : ∀ v : Fin 2 → ℝ, 1 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v) := fun v ↦ by
    have hv : v ⬝ᵥ (H *ᵥ v) = (v 0) ^ 2 + 2 * (v 1) ^ 2 := by
      simp [H, dotProduct, mulVec, Fin.sum_univ_two]; ring
    have hvv : v ⬝ᵥ v = (v 0) ^ 2 + (v 1) ^ 2 := by simp [dotProduct, Fin.sum_univ_two]; ring
    rw [hv, hvv]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hH_pd : H.PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hH_symm) fun v hv ↦ by
      simpa only [star_trivial] using
        lt_of_lt_of_le (dotProduct_self_pos_of_ne_zero hv) (by simpa using hcurv v)
  have hLip : ∀ z : R2, ∀ v : Fin 2 → ℝ,
      ‖WithLp.toLp 2 ((hessianMatrix f z - hessianMatrix f 0) *ᵥ v)‖ ≤
        0 * ‖z - 0‖ * ‖WithLp.toLp 2 v‖ := fun z v ↦ by simp [hHess]
  have hx_succ : ∀ k, x (k + 1) = ((1 / 2 : ℝ) ^ (k + 1)) • x k := fun _ ↦ rfl
  have hx_ne0 : ∀ k, x k ≠ 0 := fun k ↦ by
    induction k with
    | zero => intro h0; have := congr_fun (congrArg WithLp.ofLp h0) 0; norm_num [x] at this
    | succ k ih => rw [hx_succ k]; exact smul_ne_zero (pow_ne_zero _ (by norm_num)) ih
  have hs_ne : ∀ k, x (k + 1) ≠ x k := fun k h0 ↦ by
    rw [hx_succ k] at h0
    have hsub : ((1 / 2 : ℝ) ^ (k + 1) - 1) • x k = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]; exact h0
    rcases smul_eq_zero.mp hsub with hc | hx0
    · have hlt : (1 / 2 : ℝ) ^ (k + 1) < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
      linarith
    · exact hx_ne0 k hx0
  have hgrad_diff :
      ∀ k, (∇ f (x (k + 1)) - ∇ f (x k)).ofLp = H *ᵥ (x (k + 1) - x k).ofLp := fun k ↦ by
    change (∇ f (x (k + 1))).ofLp - (∇ f (x k)).ofLp = _
    rw [hgrad, hgrad, ← Matrix.mulVec_sub]; rfl
  have hBsucc : ∀ k, B (k + 1) = bfgsUpdate (B k) ((x (k + 1) - x k).ofLp)
      ((∇ f (x (k + 1)) - ∇ f (x k)).ofLp) := fun k ↦ by
    dsimp only [B]; rw [hgrad_diff k, bfgsUpdate_exact_secant hH_symm]
  have hys : ∀ k, 0 < (∇ f (x (k + 1)) - ∇ f (x k)).ofLp ⬝ᵥ (x (k + 1) - x k).ofLp := fun k ↦ by
    rw [hgrad_diff k, dotProduct_comm]
    exact quad_pos_of_posDef hH_pd fun h0 ↦
      hs_ne k (sub_eq_zero.mp (by ext i; exact congr_fun h0 i))
  have hnorm_le : ∀ k, ‖x k - 0‖ ≤ (1 / 2 : ℝ) ^ k * ‖x 0‖ := fun k ↦ by
    rw [sub_zero]
    induction k with
    | zero => simp
    | succ k ih =>
        rw [hx_succ k, norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) _)]
        have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 :=
          pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
        calc (1 / 2 : ℝ) ^ (k + 1) * ‖x k‖ ≤ (1 / 2 : ℝ) * ‖x k‖ :=
              mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖x 0‖) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (k + 1) * ‖x 0‖ := by ring
  have hsumm : Summable (fun k ↦ ‖x k - 0‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le
      (summable_geometric_two.mul_right ‖x 0‖)
  have hstep : ∀ k, B k *ᵥ (x (k + 1) - x k).ofLp = -(β k • (∇ f (x k)).ofLp) := fun k ↦ by
    dsimp only [B]
    have hx_sub : (x (k + 1) - x k).ofLp = (-β k) • (x k).ofLp := by
      rw [hx_succ k]; ext i; simp [β]; ring
    rw [hx_sub, Matrix.mulVec_smul, hgrad (x k), neg_smul]
  have hβ_lim : Filter.Tendsto β Filter.atTop (nhds 1) := by
    have hpow : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa only [sub_zero] using tendsto_const_nhds.sub hpow
  have hsuper := bfgs_superlinear_of_summable_sub (r := 1) (m := 1) (L := 0)
    zero_lt_one isOpen_univ (Set.subset_univ _) hcd.contDiffOn hgrad0 zero_lt_one
    (fun z _ v ↦ by rw [hHess z]; exact hcurv v) le_rfl (fun z _ v ↦ hLip z v)
    hH_pd hBsucc hs_ne hys hsumm hstep hβ_lim
  have hpot : ∀ k, (2 : ℝ) ≤ bfgsPotential (B k) := fun k ↦ by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using card_le_bfgsPotential hH_pd
  refine ⟨f, x, B, β, fun _ ↦ rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, hcd.contDiffOn, hgrad0,
    fun z v ↦ by rw [hHess z]; exact hcurv v, hLip, hH_pd, hBsucc, hs_ne, hys, hsumm, hstep,
    hβ_lim, hsuper.1, hsuper.2, hpot⟩

/-- **Sharpness witness for `β_k → 1`**: on `f z = (1 / 2) * ‖z‖²` in `EuclideanSpace ℝ (Fin 2)`
with `B k = 1` and `β k = 1 / 2`, every hypothesis of
`Optimization.bfgs_superlinear_of_summable_sub` holds except `β k → 1`, and the iterates converge
only linearly with constant ratio `‖x (k + 1) - 0‖ / ‖x k - 0‖ = 1 / 2 ↛ 0`. -/
theorem not_superlinear_of_scaled_bfgs_step :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2))
      (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (β : ℕ → ℝ),
      (∀ z, f z = (1 / 2 : ℝ) * ‖z‖ ^ 2) ∧
      x 0 = WithLp.toLp 2 ![1, 0] ∧
      (∀ k, β k = 1 / 2) ∧
      (∀ k, B k = 1) ∧
      ContDiffOn ℝ 2 f Set.univ ∧
      ∇ f 0 = 0 ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), ∀ v : Fin 2 → ℝ,
        1 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrix f z *ᵥ v)) ∧
      (∀ k, B (k + 1) = bfgsUpdate (B k) ((x (k + 1) - x k).ofLp)
        ((∇ f (x (k + 1)) - ∇ f (x k)).ofLp)) ∧
      (∀ k, x (k + 1) ≠ x k) ∧
      (∀ k, 0 < (∇ f (x (k + 1)) - ∇ f (x k)).ofLp ⬝ᵥ (x (k + 1) - x k).ofLp) ∧
      Summable (fun k ↦ ‖x k - 0‖) ∧
      (∀ k, B k *ᵥ (x (k + 1) - x k).ofLp = -(β k • (∇ f (x k)).ofLp)) ∧
      ¬ Filter.Tendsto β Filter.atTop (nhds 1) ∧
      (∀ k, ‖x (k + 1) - 0‖ / ‖x k - 0‖ = 1 / 2) ∧
      ¬ Filter.Tendsto (fun k ↦ ‖x (k + 1) - 0‖ / ‖x k - 0‖) Filter.atTop (nhds 0) := by
  let f : R2 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let x : ℕ → R2 := fun k ↦ ((1 / 2 : ℝ) ^ k) • WithLp.toLp 2 ![1, 0]
  let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let β : ℕ → ℝ := fun _ ↦ 1 / 2
  have hf_eq : f = fun z : R2 ↦ (1 / 2 : ℝ) * ((z 0) ^ 2 + (z 1) ^ 2) := by
    ext z; dsimp only [f]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hcd : ContDiff ℝ 2 f := by
    rw [hf_eq]; exact contDiff_const.mul (((proj2 0).contDiff.pow 2).add ((proj2 1).contDiff.pow 2))
  have hfd : ∀ z : R2, fderiv ℝ f z = (z 0) • proj2 0 + (z 1) • proj2 1 := fun z ↦ by
    rw [hf_eq]
    have h1 := ((hasFDerivAt_coord_sq2 0 z).add (hasFDerivAt_coord_sq2 1 z)).const_mul (1 / 2 : ℝ)
    convert h1.fderiv using 1; ext v; simp [proj2]; ring
  have hgrad : ∀ z : R2, ∇ f z = z := fun z ↦ by
    ext j; rw [grad_apply_eq_fderiv_single z j, hfd z]; fin_cases j <;> simp [proj2]
  have hfderiv2 : ∀ z : R2,
      fderiv ℝ (fderiv ℝ f) z = (proj2 0).smulRight (proj2 0) +
        (proj2 1).smulRight (proj2 1) := fun z ↦ by
    have hEq : fderiv ℝ f = fun y : R2 ↦ (y 0) • proj2 0 + (y 1) • proj2 1 := funext hfd
    rw [hEq]
    exact (((proj2 0).hasFDerivAt (x := z) |>.smul_const (proj2 0)).add
      ((proj2 1).hasFDerivAt (x := z) |>.smul_const (proj2 1))).fderiv
  have hHess : ∀ z : R2, hessianMatrix f z = 1 := fun z ↦ by
    ext j k; rw [hessianMatrix_apply, hfderiv2 z]; fin_cases j <;> fin_cases k <;> norm_num [proj2]
  have hx0_norm : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))]
  have hx_norm : ∀ k, ‖x k - 0‖ = (1 / 2 : ℝ) ^ k := fun k ↦ by
    dsimp only [x]
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) _), hx0_norm, mul_one]
  have hx_ne : ∀ k, x (k + 1) ≠ x k := fun k h0 ↦ by
    have := congrArg (fun u : R2 ↦ ‖u - 0‖) h0
    rw [hx_norm (k + 1), hx_norm k, pow_succ] at this
    have hp : 0 < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
    linarith
  have hgrad_diff : ∀ k, (∇ f (x (k + 1)) - ∇ f (x k)).ofLp = (x (k + 1) - x k).ofLp := fun k ↦ by
    change (∇ f (x (k + 1))).ofLp - (∇ f (x k)).ofLp = _; rw [hgrad, hgrad]; rfl
  have hBsucc : ∀ k, B (k + 1) = bfgsUpdate (B k) ((x (k + 1) - x k).ofLp)
      ((∇ f (x (k + 1)) - ∇ f (x k)).ofLp) := fun k ↦ by
    dsimp only [B]; rw [hgrad_diff k]
    simpa only [Matrix.one_mulVec] using
      (bfgsUpdate_exact_secant (Matrix.isSymm_one (n := Fin 2) (α := ℝ))
        ((x (k + 1) - x k).ofLp)).symm
  have hys : ∀ k, 0 < (∇ f (x (k + 1)) - ∇ f (x k)).ofLp ⬝ᵥ (x (k + 1) - x k).ofLp := fun k ↦ by
    rw [hgrad_diff k]
    exact dotProduct_self_pos_of_ne_zero fun h0 ↦ hx_ne k (sub_eq_zero.mp (by
      ext i; exact congr_fun h0 i))
  have hsumm : Summable (fun k ↦ ‖x k - 0‖) := by
    simpa only [hx_norm] using summable_geometric_two
  have hstep : ∀ k, B k *ᵥ (x (k + 1) - x k).ofLp = -(β k • (∇ f (x k)).ofLp) := fun k ↦ by
    dsimp only [B, β]; rw [Matrix.one_mulVec, hgrad (x k)]
    ext i
    simp only [PiLp.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, x, pow_succ]
    fin_cases i
    · norm_num; ring
    · norm_num
  have hratio : ∀ k, ‖x (k + 1) - 0‖ / ‖x k - 0‖ = 1 / 2 := fun k ↦ by
    rw [hx_norm (k + 1), hx_norm k, pow_succ]
    have hp : (1 / 2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp [hp]
  refine ⟨f, x, B, β, fun _ ↦ rfl, by simp [x], fun _ ↦ rfl, fun _ ↦ rfl, hcd.contDiffOn,
    hgrad 0, fun z v ↦ by rw [hHess z, Matrix.one_mulVec, one_mul], hBsucc, hx_ne, hys, hsumm,
    hstep, ?_, hratio, ?_⟩
  · intro hlim
    have huniq := tendsto_nhds_unique (tendsto_const_nhds (x := (1 / 2 : ℝ))) hlim
    norm_num at huniq
  · intro hlim
    have hlim' : Filter.Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) Filter.atTop (nhds 0) :=
      hlim.congr hratio
    have huniq := tendsto_nhds_unique (tendsto_const_nhds (x := (1 / 2 : ℝ))) hlim'
    norm_num at huniq

/-- **Curvature sharpness witness on `Fin 2`**: when `y ⬝ᵥ s ≤ 0`, `bfgsUpdate B s y` need not
preserve positive definiteness. -/
theorem not_posDef_bfgsUpdate_of_nonpos_curv :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (s y : Fin 2 → ℝ),
      B.PosDef ∧ s ≠ 0 ∧ y ⬝ᵥ s ≤ 0 ∧ ¬ (bfgsUpdate B s y).PosDef := by
  refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), ![1, 0], ![-1, 0],
    Matrix.PosDef.one, ?_, ?_, ?_⟩
  · intro h0; have h := congr_fun h0 0; simp at h
  · norm_num [dotProduct, Fin.sum_univ_two]
  · intro hpd
    have hs : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; simp at h
    have hpos := quad_pos_of_posDef hpd hs
    have hval : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (bfgsUpdate 1 ![1, 0] ![-1, 0] *ᵥ ![1, 0]) = -1 := by
      rw [dotProduct_bfgsUpdate_mulVec_self, Matrix.one_mulVec]
      norm_num [dotProduct, Fin.sum_univ_two]
    linarith

end Witnesses

end Optimization
