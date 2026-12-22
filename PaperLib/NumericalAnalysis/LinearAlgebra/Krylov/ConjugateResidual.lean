module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Unreduced Conjugate Residual Method, MINRES Equivalence, and LPC Certificates

This module develops the real symmetric Conjugate Residual (CR) iteration for solving or
approximately solving $H d = -g$ with $H \in \mathbb{R}^{I \times I}$ symmetric (`H.IsHermitian`):

1. **CR recurrence (`Matrix.CRState`, `Matrix.crStep`, `Matrix.crState`)**: initialization
   $d^{(0)} = 0$, $r^{(0)} = y^{(0)} = -g$, step scalars $\zeta_t$ and $\beta_t$, unconditional
   residual identity $r^{(t)} = -(H d^{(t)} + g)$, and Krylov subspace containment.
2. **Orthogonality and MINRES equivalence**: whenever $\langle r^{(i)}, H r^{(i)} \rangle \neq 0$
   for all $i < t$, the search directions $\{H y^{(i)}\}_{i < t}$ are orthogonal and linearly
   independent, the Krylov subspaces coincide with the spans of $\{y^{(i)}\}_{i < t}$ and
   $\{r^{(i)}\}_{i < t}$, $d^{(t)}$ uniquely minimizes $\|H d + g\|_2$ over
   $\mathcal{K}_t(H, g)$ (MINRES equivalence), and $\langle r^{(t)}, g \rangle = -\|r^{(t)}\|_2^2$.
3. **Positive-curvature monotonicity, descent, and PSD bounds**: when
   $\langle r^{(i)}, H r^{(i)} \rangle > 0$ for all $i < t$, all step sizes are positive,
   $\|d^{(s)}\|_2 \le \|d^{(t)}\|_2$ for $s \le t$, and $\langle g, d^{(s)} \rangle +
   \langle d^{(s)}, H d^{(s)} \rangle \le 0$. For positive semidefinite $H$ and
   $g \in \mathrm{range}(H)$, CR terminates in at most $|I|$ steps at $-H^+ g$, yielding the
   universal norm bound $\|d^{(t)}\|_2 \le \|H^+ g\|_2$.
4. **Limited Positive Curvature (LPC) certificate**: if
   $\langle r^{(i)}, H r^{(i)} \rangle > M \sigma \|r^{(i)}\|_2^2$ for $i \le t$ with
   $t + 1 \le M$ and $\sigma > 0$, then $H$ is $\sigma$-strongly positive definite on
   $\mathcal{K}_{t+1}(H, g)$.
5. **Concrete `Fin 2` and `Fin 3` witnesses**: positive-definite exact termination witness,
   indefinite LPC-triggered negative-curvature witness, and lucky-breakdown witness.

## Main declarations

- `Matrix.CRState`, `Matrix.crStep`, `Matrix.crState`, `Matrix.crZeta`, `Matrix.crBeta`.
- `Matrix.crState_r_eq`, `Matrix.crState_d_mem_krylovSubspace`,
  `Matrix.crState_r_mem_krylovSubspace`, `Matrix.crState_y_mem_krylovSubspace`.
- `Matrix.crState_Hy_ne_zero`, `Matrix.crState_zeta_ne_zero`, `Matrix.inner_crState_r_Hy_eq_zero`,
  `Matrix.inner_crState_r_Hr_eq_zero`, `Matrix.inner_crState_Hy_Hy_eq_zero`,
  `Matrix.inner_crState_r_Hy_eq_self`.
- `Matrix.krylovSubspace_eq_span_crState_r`, `Matrix.krylovSubspace_eq_span_crState_y`,
  `Matrix.linearIndependent_crState_Hy`, `Matrix.isLeast_norm_linearResidual_crState`,
  `Matrix.inner_crState_r_g_eq_neg_norm_sq`.
- `Matrix.crState_norm_d_mono`, `Matrix.crState_inner_g_d_add_quad_nonpos`,
  `Matrix.PosSemidef.crState_eq_pinv_of_inner_eq_zero`,
  `Matrix.PosSemidef.norm_crState_d_le_pinv`, `Matrix.crState_strongPosDef_on_krylovSubspace`.
- `Matrix.exists_crState_posDef_fin2_witness`, `Matrix.exists_crState_indef_lpc_fin2_witness`,
  `Matrix.exists_crState_psd_breakdown_fin3_witness`.

## References

* Oscar Smee, Fred Roosta, *Primal-Dual Inexact Newton-MR for Nonconvex Optimization with
  Equality Constraints*, arXiv:2609.09683 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

section ConjugateResidual

/-- State of the unreduced Conjugate Residual (CR) iteration for solving $H d = -g$: iterate $d$,
residual $r$, and search direction $y$. -/
@[ext]
structure CRState (I : Type*) [Fintype I] where
  /-- Current iterate $d^{(t)}$. -/
  d : EuclideanSpace ℝ I
  /-- Current residual $r^{(t)} = -H d^{(t)} - g$. -/
  r : EuclideanSpace ℝ I
  /-- Current conjugate-residual search direction $y^{(t)}$. -/
  y : EuclideanSpace ℝ I

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Single step of the Conjugate Residual (CR) recurrence for $H d = -g$. -/
noncomputable def crStep (H : Matrix I I ℝ) (s : CRState I) : CRState I :=
  let Hr := H.toEuclideanLin s.r
  let Hy := H.toEuclideanLin s.y
  let ζ := ⟪s.r, Hr⟫_ℝ / ‖Hy‖ ^ 2
  let d' := s.d + ζ • s.y
  let r' := s.r - ζ • Hy
  let Hr' := H.toEuclideanLin r'
  let β := ⟪r', Hr'⟫_ℝ / ⟪s.r, Hr⟫_ℝ
  let y' := r' + β • s.y
  ⟨d', r', y'⟩

/-- Definitional expansion of `Matrix.crStep`. -/
theorem crStep_def (H : Matrix I I ℝ) (s : CRState I) :
    crStep H s =
      let Hr := H.toEuclideanLin s.r
      let Hy := H.toEuclideanLin s.y
      let ζ := ⟪s.r, Hr⟫_ℝ / ‖Hy‖ ^ 2
      let d' := s.d + ζ • s.y
      let r' := s.r - ζ • Hy
      let Hr' := H.toEuclideanLin r'
      let β := ⟪r', Hr'⟫_ℝ / ⟪s.r, Hr⟫_ℝ
      ⟨d', r', r' + β • s.y⟩ := rfl

/-- The `t`-th state of the Conjugate Residual iteration starting from $d^{(0)} = 0$,
$r^{(0)} = y^{(0)} = -g$. -/
noncomputable def crState (H : Matrix I I ℝ) (g : EuclideanSpace ℝ I) : ℕ → CRState I
  | 0 => ⟨0, -g, -g⟩
  | t + 1 => crStep H (crState H g t)

/-- The `0`-th CR state has $d^{(0)} = 0$, $r^{(0)} = -g$, and $y^{(0)} = -g$. -/
@[simp, grind =]
theorem crState_zero (H : Matrix I I ℝ) (g : EuclideanSpace ℝ I) :
    crState H g 0 = ⟨0, -g, -g⟩ := rfl

/-- Inductive step of `Matrix.crState`. -/
@[simp, grind =]
theorem crState_succ (H : Matrix I I ℝ) (g : EuclideanSpace ℝ I) (t : ℕ) :
    crState H g (t + 1) = crStep H (crState H g t) := rfl

/-- Step size $\zeta_t = \langle r^{(t)}, H r^{(t)} \rangle / \|H y^{(t)}\|_2^2$ at CR step $t$. -/
noncomputable def crZeta (H : Matrix I I ℝ) (g : EuclideanSpace ℝ I) (t : ℕ) : ℝ :=
  let s := crState H g t
  ⟪s.r, H.toEuclideanLin s.r⟫_ℝ / ‖H.toEuclideanLin s.y‖ ^ 2

/-- Definitional expansion of `Matrix.crZeta`. -/
theorem crZeta_def (H : Matrix I I ℝ) (g : EuclideanSpace ℝ I) (t : ℕ) :
    crZeta H g t =
      ⟪(crState H g t).r, H.toEuclideanLin (crState H g t).r⟫_ℝ /
        ‖H.toEuclideanLin (crState H g t).y‖ ^ 2 := rfl

/-- Conjugate coefficient $\beta_t = \langle r^{(t+1)}, H r^{(t+1)} \rangle /
\langle r^{(t)}, H r^{(t)} \rangle$ at CR step $t$. -/
noncomputable def crBeta (H : Matrix I I ℝ) (g : EuclideanSpace ℝ I) (t : ℕ) : ℝ :=
  let s := crState H g t
  let s' := crState H g (t + 1)
  ⟪s'.r, H.toEuclideanLin s'.r⟫_ℝ / ⟪s.r, H.toEuclideanLin s.r⟫_ℝ

/-- Definitional expansion of `Matrix.crBeta`. -/
theorem crBeta_def (H : Matrix I I ℝ) (g : EuclideanSpace ℝ I) (t : ℕ) :
    crBeta H g t =
      ⟪(crState H g (t + 1)).r, H.toEuclideanLin (crState H g (t + 1)).r⟫_ℝ /
        ⟪(crState H g t).r, H.toEuclideanLin (crState H g t).r⟫_ℝ := rfl

/-- Next-iterate update formula $d^{(t+1)} = d^{(t)} + \zeta_t y^{(t)}$ for `Matrix.crState`. -/
@[grind =]
theorem crState_succ_d (H : Matrix I I ℝ) (g : EuclideanSpace ℝ I) (t : ℕ) :
    (crState H g (t + 1)).d =
      (crState H g t).d + crZeta H g t • (crState H g t).y := rfl

/-- Next-residual update formula $r^{(t+1)} = r^{(t)} - \zeta_t H y^{(t)}$ for `Matrix.crState`. -/
@[grind =]
theorem crState_succ_r (H : Matrix I I ℝ) (g : EuclideanSpace ℝ I) (t : ℕ) :
    (crState H g (t + 1)).r =
      (crState H g t).r - crZeta H g t • H.toEuclideanLin (crState H g t).y := rfl

/-- Next-direction update formula $y^{(t+1)} = r^{(t+1)} + \beta_t y^{(t)}$ for `Matrix.crState`. -/
@[grind =]
theorem crState_succ_y (H : Matrix I I ℝ) (g : EuclideanSpace ℝ I) (t : ℕ) :
    (crState H g (t + 1)).y =
      (crState H g (t + 1)).r + crBeta H g t • (crState H g t).y := rfl

/-- Unconditional residual identity $r^{(t)} = -(H d^{(t)} + g)$ at every CR step $t$. -/
theorem crState_r_eq (H : Matrix I I ℝ) (g : EuclideanSpace ℝ I) (t : ℕ) :
    (crState H g t).r = -(H.toEuclideanLin (crState H g t).d + g) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [crState_succ_r, crState_succ_d, ih, map_add, map_smul]
    abel

/-- Equivalent linear-residual form $H d^{(t)} + g = -r^{(t)}$. -/
theorem toEuclideanLin_crState_d_add (H : Matrix I I ℝ) (g : EuclideanSpace ℝ I) (t : ℕ) :
    H.toEuclideanLin (crState H g t).d + g = -(crState H g t).r := by
  rw [crState_r_eq, neg_neg]

private lemma map_krylovSubspace_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Module.End ℝ V) (v : V) (k : ℕ) :
    (f.krylovSubspace v k).map f ≤ f.krylovSubspace v (k + 1) := by
  rw [Module.End.krylovSubspace_def, Submodule.map_span, Module.End.krylovSubspace_def,
    Submodule.span_le]
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  change f ((f ^ j) v) ∈ _
  rw [← mul_apply_eq_comp, ← pow_succ']
  exact Submodule.subset_span ⟨j + 1, Nat.succ_lt_succ hj, rfl⟩

/-- Unconditional Krylov containment for CR iterates, residuals, and search directions:
$d^{(t)} \in \mathcal{K}_t(H, g)$ and $r^{(t)}, y^{(t)} \in \mathcal{K}_{t+1}(H, g)$. -/
theorem crState_mem_krylovSubspace (H : Matrix I I ℝ) (g : EuclideanSpace ℝ I) (t : ℕ) :
    (crState H g t).d ∈ Module.End.krylovSubspace H.toEuclideanLin g t ∧
    (crState H g t).r ∈ Module.End.krylovSubspace H.toEuclideanLin g (t + 1) ∧
    (crState H g t).y ∈ Module.End.krylovSubspace H.toEuclideanLin g (t + 1) := by
  let A : Module.End ℝ (EuclideanSpace ℝ I) := H.toEuclideanLin
  induction t with
  | zero =>
    refine ⟨by simp, ?_, ?_⟩
    · rw [crState_zero]
      exact Submodule.neg_mem _ (Module.End.mem_krylovSubspace_self (by decide))
    · rw [crState_zero]
      exact Submodule.neg_mem _ (Module.End.mem_krylovSubspace_self (by decide))
  | succ t ih =>
    rcases ih with ⟨hd, hr, hy⟩
    have hd_succ : (crState H g (t + 1)).d ∈ Module.End.krylovSubspace A g (t + 1) := by
      rw [crState_succ_d]
      exact Submodule.add_mem _ (Module.End.krylovSubspace_mono A g (Nat.le_succ t) hd)
        (Submodule.smul_mem _ _ hy)
    have hHy : A (crState H g t).y ∈ Module.End.krylovSubspace A g (t + 2) :=
      map_krylovSubspace_le A g (t + 1) (Submodule.mem_map_of_mem hy)
    have hr_succ : (crState H g (t + 1)).r ∈ Module.End.krylovSubspace A g (t + 2) := by
      rw [crState_succ_r]
      exact Submodule.sub_mem _
        (Module.End.krylovSubspace_mono A g (Nat.le_succ (t + 1)) hr)
        (Submodule.smul_mem _ _ hHy)
    have hy_succ : (crState H g (t + 1)).y ∈ Module.End.krylovSubspace A g (t + 2) := by
      rw [crState_succ_y]
      exact Submodule.add_mem _ hr_succ
        (Submodule.smul_mem _ _ (Module.End.krylovSubspace_mono A g (Nat.le_succ (t + 1)) hy))
    exact ⟨hd_succ, hr_succ, hy_succ⟩

/-- The `t`-th CR iterate lies in $\mathcal{K}_t(H, g)$. -/
theorem crState_d_mem_krylovSubspace (H : Matrix I I ℝ) (g : EuclideanSpace ℝ I) (t : ℕ) :
    (crState H g t).d ∈ Module.End.krylovSubspace H.toEuclideanLin g t :=
  (crState_mem_krylovSubspace H g t).1

/-- The `t`-th CR residual lies in $\mathcal{K}_{t+1}(H, g)$. -/
theorem crState_r_mem_krylovSubspace (H : Matrix I I ℝ) (g : EuclideanSpace ℝ I) (t : ℕ) :
    (crState H g t).r ∈ Module.End.krylovSubspace H.toEuclideanLin g (t + 1) :=
  (crState_mem_krylovSubspace H g t).2.1

/-- The `t`-th CR search direction lies in $\mathcal{K}_{t+1}(H, g)$. -/
theorem crState_y_mem_krylovSubspace (H : Matrix I I ℝ) (g : EuclideanSpace ℝ I) (t : ℕ) :
    (crState H g t).y ∈ Module.End.krylovSubspace H.toEuclideanLin g (t + 1) :=
  (crState_mem_krylovSubspace H g t).2.2

private lemma inner_toEuclideanLin_symm {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (u v : EuclideanSpace ℝ I) :
    ⟪H.toEuclideanLin u, v⟫_ℝ = ⟪u, H.toEuclideanLin v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]

private lemma crState_orthog_aux {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) :
    ∀ t : ℕ, (∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0) →
      (∀ i < t, H.toEuclideanLin (crState H g i).y ≠ 0) ∧
      (∀ j ≤ t, ∀ i < j, ⟪(crState H g j).r, H.toEuclideanLin (crState H g i).y⟫_ℝ = 0) ∧
      (∀ j ≤ t, ∀ i < j, ⟪(crState H g j).r, H.toEuclideanLin (crState H g i).r⟫_ℝ = 0) ∧
      (∀ j ≤ t, ∀ i < j,
        ⟪H.toEuclideanLin (crState H g j).y, H.toEuclideanLin (crState H g i).y⟫_ℝ = 0) ∧
      (∀ j ≤ t, ⟪(crState H g j).r, H.toEuclideanLin (crState H g j).y⟫_ℝ =
        ⟪(crState H g j).r, H.toEuclideanLin (crState H g j).r⟫_ℝ) := by
  let A := H.toEuclideanLin
  let r := fun k ↦ (crState H g k).r
  let y := fun k ↦ (crState H g k).y
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun i hi ↦ by omega, fun j hj i hij ↦ by omega, fun j hj i hij ↦ by omega,
      fun j hj i hij ↦ by omega, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    rfl
  | succ t ih =>
    intro hcurv
    have hcurv_t : ∀ i < t, ⟪r i, A (r i)⟫_ℝ ≠ 0 := fun i hi ↦ hcurv i (Nat.lt_succ_of_lt hi)
    rcases ih hcurv_t with ⟨hHy_t, hrHy_t, hrHr_t, hHyHy_t, hdiag_t⟩
    have hcurv_self : ⟪r t, A (r t)⟫_ℝ ≠ 0 := hcurv t (Nat.lt_succ_self t)
    have hHy_at_t : A (y t) ≠ 0 := by
      intro h0
      have hself := hdiag_t t le_rfl
      change ⟪r t, A (y t)⟫_ℝ = ⟪r t, A (r t)⟫_ℝ at hself
      rw [h0, inner_zero_right] at hself
      exact hcurv_self hself.symm
    have hHy_succ : ∀ i < t + 1, A (y i) ≠ 0 := fun i hi ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hit
      · exact hHy_t i hi'
      · rw [hit]; exact hHy_at_t
    have hzeta_ne : ∀ i < t + 1, crZeta H g i ≠ 0 := fun i hi ↦ by
      rw [crZeta_def]
      exact div_ne_zero (hcurv i hi) (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hHy_succ i hi)))
    have hAy_eq : ∀ i < t + 1, A (y i) = (crZeta H g i)⁻¹ • (r i - r (i + 1)) := fun i hi ↦ by
      have hr1 : r (i + 1) = r i - crZeta H g i • A (y i) := crState_succ_r H g i
      have hsub : r i - r (i + 1) = crZeta H g i • A (y i) := by rw [hr1]; abel
      rw [hsub, smul_smul, inv_mul_cancel₀ (hzeta_ne i hi), one_smul]
    have hrHy_at_succ : ∀ i < t + 1, ⟪r (t + 1), A (y i)⟫_ℝ = 0 := fun i hi ↦ by
      rw [show r (t + 1) = r t - crZeta H g t • A (y t) from crState_succ_r H g t,
        inner_sub_left, inner_smul_left]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hit
      · rw [hrHy_t t le_rfl i hi', hHyHy_t t le_rfl i hi', mul_zero, sub_zero]
      · rw [hit]
        have hdiag : ⟪r t, A (y t)⟫_ℝ = ⟪r t, A (r t)⟫_ℝ := hdiag_t t le_rfl
        rw [hdiag, real_inner_self_eq_norm_sq, crZeta_def, starRingEnd_apply, star_trivial,
          div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hHy_at_t)), sub_self]
    have hrHy_succ : ∀ j ≤ t + 1, ∀ i < j, ⟪r j, A (y i)⟫_ℝ = 0 := fun j hj i hij ↦ by
      rcases Nat.le_succ_iff.mp hj with hj' | rfl
      · exact hrHy_t j hj' i hij
      · exact hrHy_at_succ i hij
    have hrHr_at_succ : ∀ i < t + 1, ⟪r (t + 1), A (r i)⟫_ℝ = 0 := fun i hi ↦ by
      cases i with
      | zero =>
        rw [show r 0 = y 0 from rfl]
        exact hrHy_at_succ 0 hi
      | succ i =>
        have hr_eq : r (i + 1) = y (i + 1) - crBeta H g i • y i := by
          have hy1 : y (i + 1) = r (i + 1) + crBeta H g i • y i := crState_succ_y H g i
          rw [hy1]; abel
        rw [hr_eq, map_sub, map_smul, inner_sub_right, inner_smul_right,
          hrHy_at_succ (i + 1) hi, hrHy_at_succ i (Nat.lt_of_succ_lt hi), mul_zero, sub_zero]
    have hrHr_succ : ∀ j ≤ t + 1, ∀ i < j, ⟪r j, A (r i)⟫_ℝ = 0 := fun j hj i hij ↦ by
      rcases Nat.le_succ_iff.mp hj with hj' | rfl
      · exact hrHr_t j hj' i hij
      · exact hrHr_at_succ i hij
    have hdiag_at_succ : ⟪r (t + 1), A (y (t + 1))⟫_ℝ = ⟪r (t + 1), A (r (t + 1))⟫_ℝ := by
      rw [show y (t + 1) = r (t + 1) + crBeta H g t • y t from crState_succ_y H g t,
        map_add, map_smul, inner_add_right, inner_smul_right,
        hrHy_at_succ t (Nat.lt_succ_self t), mul_zero, add_zero]
    have hdiag_succ : ∀ j ≤ t + 1, ⟪r j, A (y j)⟫_ℝ = ⟪r j, A (r j)⟫_ℝ := fun j hj ↦ by
      rcases Nat.le_succ_iff.mp hj with hj' | rfl
      · exact hdiag_t j hj'
      · exact hdiag_at_succ
    have hHyHy_at_succ : ∀ i < t + 1, ⟪A (y (t + 1)), A (y i)⟫_ℝ = 0 := fun i hi ↦ by
      rw [show y (t + 1) = r (t + 1) + crBeta H g t • y t from crState_succ_y H g t,
        map_add, map_smul, inner_add_left, inner_smul_left]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hit
      · have h1 : ⟪A (r (t + 1)), A (y i)⟫_ℝ = 0 := by
          rw [hAy_eq i hi, inner_smul_right, inner_sub_right,
            inner_toEuclideanLin_symm hH (r (t + 1)) (r i),
            inner_toEuclideanLin_symm hH (r (t + 1)) (r (i + 1))]
          change (crZeta H g i)⁻¹ *
            (⟪r (t + 1), A (r i)⟫_ℝ - ⟪r (t + 1), A (r (i + 1))⟫_ℝ) = 0
          rw [hrHr_at_succ i hi, hrHr_at_succ (i + 1) (Nat.succ_lt_succ hi'), sub_zero, mul_zero]
        rw [h1, hHyHy_t t le_rfl i hi', mul_zero, add_zero]
      · rw [hit]
        have h1 : ⟪A (r (t + 1)), A (y t)⟫_ℝ =
            -(crZeta H g t)⁻¹ * ⟪r (t + 1), A (r (t + 1))⟫_ℝ := by
          rw [hAy_eq t (Nat.lt_succ_self t), inner_smul_right, inner_sub_right,
            inner_toEuclideanLin_symm hH (r (t + 1)) (r t),
            inner_toEuclideanLin_symm hH (r (t + 1)) (r (t + 1))]
          change (crZeta H g t)⁻¹ *
            (⟪r (t + 1), A (r t)⟫_ℝ - ⟪r (t + 1), A (r (t + 1))⟫_ℝ) = _
          rw [hrHr_at_succ t (Nat.lt_succ_self t), zero_sub, mul_neg, neg_mul]
        rw [h1, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial, crBeta_def, crZeta_def]
        have hHy_sq : ‖A (y t)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hHy_at_t)
        have hc_ne : ⟪r t, A (r t)⟫_ℝ ≠ 0 := hcurv_self
        change -(⟪r t, A (r t)⟫_ℝ / ‖A (y t)‖ ^ 2)⁻¹ * ⟪r (t + 1), A (r (t + 1))⟫_ℝ +
          (⟪r (t + 1), A (r (t + 1))⟫_ℝ / ⟪r t, A (r t)⟫_ℝ) * ‖A (y t)‖ ^ 2 = 0
        field_simp [hHy_sq, hc_ne]
        ring
    have hHyHy_succ : ∀ j ≤ t + 1, ∀ i < j, ⟪A (y j), A (y i)⟫_ℝ = 0 := fun j hj i hij ↦ by
      rcases Nat.le_succ_iff.mp hj with hj' | rfl
      · exact hHyHy_t j hj' i hij
      · exact hHyHy_at_succ i hij
    exact ⟨hHy_succ, hrHy_succ, hrHr_succ, hHyHy_succ, hdiag_succ⟩

/-- Nonvanishing of $H y^{(i)}$ for all $i < t$ prior to zero-curvature breakdown. -/
theorem crState_Hy_ne_zero {H : Matrix I I ℝ} (hH : H.IsHermitian) (g : EuclideanSpace ℝ I)
    {t : ℕ} (hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0)
    {i : ℕ} (hi : i < t) :
    H.toEuclideanLin (crState H g i).y ≠ 0 :=
  (crState_orthog_aux hH g t hcurv).1 i hi

/-- Nonvanishing of step sizes $\zeta_i$ for all $i < t$ prior to zero-curvature breakdown. -/
theorem crState_zeta_ne_zero {H : Matrix I I ℝ} (hH : H.IsHermitian) (g : EuclideanSpace ℝ I)
    {t : ℕ} (hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0)
    {i : ℕ} (hi : i < t) :
    crZeta H g i ≠ 0 := by
  rw [crZeta_def]
  exact div_ne_zero (hcurv i hi)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (crState_Hy_ne_zero hH g hcurv hi)))

/-- Orthogonality $\langle r^{(j)}, H y^{(i)} \rangle = 0$ for $i < j \le t$. -/
theorem inner_crState_r_Hy_eq_zero {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0)
    {j i : ℕ} (hj : j ≤ t) (hij : i < j) :
    ⟪(crState H g j).r, H.toEuclideanLin (crState H g i).y⟫_ℝ = 0 :=
  (crState_orthog_aux hH g t hcurv).2.1 j hj i hij

/-- $H$-conjugacy of residuals $\langle r^{(j)}, H r^{(i)} \rangle = 0$ for $i < j \le t$. -/
theorem inner_crState_r_Hr_eq_zero {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0)
    {j i : ℕ} (hj : j ≤ t) (hij : i < j) :
    ⟪(crState H g j).r, H.toEuclideanLin (crState H g i).r⟫_ℝ = 0 :=
  (crState_orthog_aux hH g t hcurv).2.2.1 j hj i hij

/-- Mutual orthogonality $\langle H y^{(j)}, H y^{(i)} \rangle = 0$ for $i < j \le t$. -/
theorem inner_crState_Hy_Hy_eq_zero {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0)
    {j i : ℕ} (hj : j ≤ t) (hij : i < j) :
    ⟪H.toEuclideanLin (crState H g j).y, H.toEuclideanLin (crState H g i).y⟫_ℝ = 0 :=
  (crState_orthog_aux hH g t hcurv).2.2.2.1 j hj i hij

/-- Diagonal inner product identity $\langle r^{(j)}, H y^{(j)} \rangle =
\langle r^{(j)}, H r^{(j)} \rangle$ for $j \le t$. -/
theorem inner_crState_r_Hy_eq_self {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0)
    {j : ℕ} (hj : j ≤ t) :
    ⟪(crState H g j).r, H.toEuclideanLin (crState H g j).y⟫_ℝ =
      ⟪(crState H g j).r, H.toEuclideanLin (crState H g j).r⟫_ℝ :=
  (crState_orthog_aux hH g t hcurv).2.2.2.2 j hj

/-- Prior to zero-curvature breakdown, $\{H y^{(i)}\}_{i < t}$ is linearly independent. -/
theorem linearIndependent_crState_Hy {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0) :
    LinearIndependent ℝ (fun i : Fin t ↦ H.toEuclideanLin (crState H g i).y) := by
  refine linearIndependent_of_ne_zero_of_inner_eq_zero
    (fun i ↦ crState_Hy_ne_zero hH g hcurv i.isLt) fun i j hij ↦ ?_
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · rw [real_inner_comm]
    exact inner_crState_Hy_Hy_eq_zero hH g hcurv j.isLt.le hlt
  · exact inner_crState_Hy_Hy_eq_zero hH g hcurv i.isLt.le hgt

/-- Whenever $\langle r^{(i)}, H r^{(i)} \rangle \neq 0$ for all $i < t$, we have
$t \le |I|$. -/
theorem card_le_of_crState_inner_ne_zero {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0) :
    t ≤ Fintype.card I := by
  have hle := (linearIndependent_crState_Hy hH g hcurv).fintype_card_le_finrank
  simpa [finrank_euclideanSpace] using hle

/-- First zero-curvature breakdown step $m \le |I|$ for any symmetric matrix $H$ and vector $g$. -/
theorem exists_crState_inner_eq_zero_le_card {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) :
    ∃ m ≤ Fintype.card I,
      ⟪(crState H g m).r, H.toEuclideanLin (crState H g m).r⟫_ℝ = 0 ∧
      ∀ i < m, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0 := by
  classical
  have hex : ∃ k : ℕ, ⟪(crState H g k).r, H.toEuclideanLin (crState H g k).r⟫_ℝ = 0 := by
    by_contra hno
    push Not at hno
    have hle := card_le_of_crState_inner_ne_zero hH g (t := Fintype.card I + 1)
      fun i _ ↦ hno i
    omega
  let m := Nat.find hex
  have hm_eq : ⟪(crState H g m).r, H.toEuclideanLin (crState H g m).r⟫_ℝ = 0 := Nat.find_spec hex
  have hm_lt : ∀ i < m, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0 :=
    fun i hi ↦ Nat.find_min hex hi
  exact ⟨m, card_le_of_crState_inner_ne_zero hH g hm_lt, hm_eq, hm_lt⟩

private lemma pow_apply_mem_span_crState_r {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0) :
    ∀ j ≤ t, (H.toEuclideanLin ^ j) g ∈
      Submodule.span ℝ (Set.range fun i : Fin (j + 1) ↦ (crState H g i).r) := by
  let A := H.toEuclideanLin
  let r := fun k ↦ (crState H g k).r
  let y := fun k ↦ (crState H g k).y
  have hAr : ∀ m < t, A (r m) ∈
      Submodule.span ℝ (Set.range fun i : Fin (m + 2) ↦ r i) := fun m hm ↦ by
    have hAy_mem : ∀ k < t, A (y k) ∈
        Submodule.span ℝ (Set.range fun i : Fin (k + 2) ↦ r i) := fun k hk ↦ by
      have hzeta : crZeta H g k ≠ 0 := crState_zeta_ne_zero hH g hcurv hk
      have hr1 : r (k + 1) = r k - crZeta H g k • A (y k) := crState_succ_r H g k
      have heq : A (y k) = (crZeta H g k)⁻¹ • (r k - r (k + 1)) := by
        rw [show r k - r (k + 1) = crZeta H g k • A (y k) by rw [hr1]; abel,
          smul_smul, inv_mul_cancel₀ hzeta, one_smul]
      rw [heq]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩)
        (Submodule.subset_span ⟨⟨k + 1, by omega⟩, rfl⟩))
    cases m with
    | zero =>
      rw [show r 0 = y 0 from rfl]
      exact hAy_mem 0 hm
    | succ m =>
      have hr_eq : r (m + 1) = y (m + 1) - crBeta H g m • y m := by
        have hy1 : y (m + 1) = r (m + 1) + crBeta H g m • y m := crState_succ_y H g m
        rw [hy1]; abel
      rw [hr_eq, map_sub, map_smul]
      refine Submodule.sub_mem _ (hAy_mem (m + 1) hm) (Submodule.smul_mem _ _ ?_)
      refine Submodule.span_mono ?_ (hAy_mem m (Nat.lt_of_succ_lt hm))
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨i.val, by omega⟩, rfl⟩
  intro j hj
  induction j with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    have hneg : -(r 0) ∈ Submodule.span ℝ (Set.range fun i : Fin (0 + 1) ↦ r i) :=
      Submodule.neg_mem _ (Submodule.subset_span ⟨0, rfl⟩)
    rwa [show r 0 = -g from rfl, neg_neg] at hneg
  | succ j ih =>
    have hj' : j ≤ t := Nat.le_of_succ_le hj
    have ihj := ih hj'
    rw [pow_succ', mul_apply_eq_comp]
    have hmap : (Submodule.span ℝ (Set.range fun i : Fin (j + 1) ↦ r i)).map A ≤
        Submodule.span ℝ (Set.range fun i : Fin (j + 2) ↦ r i) := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine Submodule.span_mono ?_ (hAr i.val (lt_of_lt_of_le i.isLt hj))
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨k.val, by omega⟩, rfl⟩
    exact hmap (Submodule.mem_map_of_mem ihj)

/-- Span equality $\mathcal{K}_{t+1}(H, g) = \mathrm{span}\{r^{(0)}, \dots, r^{(t)}\}$ whenever
$\langle r^{(i)}, H r^{(i)} \rangle \neq 0$ for all $i < t$. -/
theorem krylovSubspace_succ_eq_span_crState_r {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0) :
    Module.End.krylovSubspace H.toEuclideanLin g (t + 1) =
      Submodule.span ℝ (Set.range fun i : Fin (t + 1) ↦ (crState H g i).r) := by
  refine le_antisymm ?_ ?_
  · rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hj' : j ≤ t := Nat.lt_succ_iff.mp hj
    refine Submodule.span_mono ?_ (pow_apply_mem_span_crState_r hH g hcurv j hj')
    rintro _ ⟨i, rfl⟩
    have hi := i.isLt
    exact ⟨⟨i.val, by omega⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Module.End.krylovSubspace_mono _ _ (Nat.succ_le_of_lt i.isLt)
      (crState_r_mem_krylovSubspace H g i.val)

/-- Span equality $\mathcal{K}_n(H, g) = \mathrm{span}\{r^{(0)}, \dots, r^{(n-1)}\}$ for
$n \le t$ prior to zero-curvature breakdown. -/
theorem krylovSubspace_eq_span_crState_r {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t n : ℕ}
    (hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0)
    (hn : n ≤ t) :
    Module.End.krylovSubspace H.toEuclideanLin g n =
      Submodule.span ℝ (Set.range fun i : Fin n ↦ (crState H g i).r) := by
  cases n with
  | zero => simp
  | succ n =>
    exact krylovSubspace_succ_eq_span_crState_r hH g
      fun i hi ↦ hcurv i (lt_of_lt_of_le hi (Nat.le_of_succ_le hn))

/-- Span equality $\mathcal{K}_n(H, g) = \mathrm{span}\{y^{(0)}, \dots, y^{(n-1)}\}$ for
$n \le t$ prior to zero-curvature breakdown. -/
theorem krylovSubspace_eq_span_crState_y {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t n : ℕ}
    (hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0)
    (hn : n ≤ t) :
    Module.End.krylovSubspace H.toEuclideanLin g n =
      Submodule.span ℝ (Set.range fun i : Fin n ↦ (crState H g i).y) := by
  refine le_antisymm ?_ ?_
  · rw [krylovSubspace_eq_span_crState_r hH g hcurv hn, Submodule.span_le]
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    refine SetLike.mem_coe.mpr ?_
    cases k with
    | zero =>
      change (crState H g 0).r ∈ Submodule.span ℝ (Set.range fun j : Fin n ↦ (crState H g j).y)
      rw [show (crState H g 0).r = (crState H g 0).y from rfl]
      exact Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩
    | succ m =>
      have hr_eq : (crState H g (m + 1)).r =
          (crState H g (m + 1)).y - crBeta H g m • (crState H g m).y := by
        have hy1 := crState_succ_y H g m
        rw [hy1]; abel
      change (crState H g (m + 1)).r ∈
        Submodule.span ℝ (Set.range fun j : Fin n ↦ (crState H g j).y)
      rw [hr_eq]
      exact Submodule.sub_mem _
        (Submodule.subset_span ⟨⟨m + 1, hk⟩, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, by omega⟩, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Module.End.krylovSubspace_mono _ _ i.isLt (crState_y_mem_krylovSubspace H g i.val)

/-- Orthogonality of the CR residual to $H(\mathcal{K}_t(H, g))$ prior to breakdown. -/
theorem inner_crState_r_toEuclideanLin_eq_zero {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0)
    {w : EuclideanSpace ℝ I} (hw : w ∈ Module.End.krylovSubspace H.toEuclideanLin g t) :
    ⟪(crState H g t).r, H.toEuclideanLin w⟫_ℝ = 0 := by
  rw [krylovSubspace_eq_span_crState_y hH g hcurv le_rfl] at hw
  refine Submodule.span_induction (p := fun z _ ↦ ⟪(crState H g t).r, H.toEuclideanLin z⟫_ℝ = 0)
    ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add, inner_add_right, hx, hy, add_zero])
    (fun a _ _ hx ↦ by rw [map_smul, inner_smul_right, hx, mul_zero]) hw
  rintro _ ⟨i, rfl⟩
  exact inner_crState_r_Hy_eq_zero hH g hcurv le_rfl i.isLt

/-- Pythagorean residual splitting for CR iterates over $\mathcal{K}_t(H, g)$
(MINRES optimality). -/
theorem norm_sq_linearResidual_eq_add_crState {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0)
    {w : EuclideanSpace ℝ I} (hw : w ∈ Module.End.krylovSubspace H.toEuclideanLin g t) :
    ‖H.toEuclideanLin w + g‖ ^ 2 =
      ‖H.toEuclideanLin (crState H g t).d + g‖ ^ 2 +
        ‖H.toEuclideanLin (w - (crState H g t).d)‖ ^ 2 := by
  have hdiff : w - (crState H g t).d ∈ Module.End.krylovSubspace H.toEuclideanLin g t :=
    Submodule.sub_mem _ hw (crState_d_mem_krylovSubspace H g t)
  have horth : ⟪H.toEuclideanLin (crState H g t).d + g,
      H.toEuclideanLin (w - (crState H g t).d)⟫_ℝ = 0 := by
    rw [toEuclideanLin_crState_d_add, inner_neg_left,
      inner_crState_r_toEuclideanLin_eq_zero hH g hcurv hdiff, neg_zero]
  have hsum : H.toEuclideanLin w + g =
      (H.toEuclideanLin (crState H g t).d + g) + H.toEuclideanLin (w - (crState H g t).d) := by
    rw [map_sub]; abel
  rw [hsum, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]

/-- **CR = MINRES residual minimization**: prior to breakdown, $d^{(t)}$ uniquely minimizes
$\|H d + g\|_2$ over $d \in \mathcal{K}_t(H, g)$. -/
theorem isLeast_norm_linearResidual_crState {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0) :
    IsLeast ((fun w : EuclideanSpace ℝ I ↦ ‖H.toEuclideanLin w + g‖) ''
        ↑(Module.End.krylovSubspace H.toEuclideanLin g t))
      ‖H.toEuclideanLin (crState H g t).d + g‖ := by
  refine ⟨⟨(crState H g t).d, crState_d_mem_krylovSubspace H g t, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  dsimp only
  have hpyth := norm_sq_linearResidual_eq_add_crState hH g hcurv hw
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (H.toEuclideanLin w + g))]
  exact Real.sqrt_le_sqrt (by rw [hpyth]; exact le_add_of_nonneg_right (sq_nonneg _))

/-- Uniqueness of the MINRES minimizer on $\mathcal{K}_t(H, g)$ prior to breakdown. -/
theorem eq_crState_d_of_norm_linearResidual_le {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0)
    {w : EuclideanSpace ℝ I} (hw : w ∈ Module.End.krylovSubspace H.toEuclideanLin g t)
    (hle : ‖H.toEuclideanLin w + g‖ ≤ ‖H.toEuclideanLin (crState H g t).d + g‖) :
    w = (crState H g t).d := by
  have hsq : ‖H.toEuclideanLin w + g‖ ^ 2 ≤ ‖H.toEuclideanLin (crState H g t).d + g‖ ^ 2 :=
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hle
  rw [norm_sq_linearResidual_eq_add_crState hH g hcurv hw] at hsq
  have hHdiff : H.toEuclideanLin (w - (crState H g t).d) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  have hdiff : w - (crState H g t).d ∈ Module.End.krylovSubspace H.toEuclideanLin g t :=
    Submodule.sub_mem _ hw (crState_d_mem_krylovSubspace H g t)
  rw [krylovSubspace_eq_span_crState_y hH g hcurv le_rfl] at hdiff
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hdiff
  have hlin : ∑ i : Fin t, c i • H.toEuclideanLin (crState H g i).y = 0 := by
    rw [← hc] at hHdiff
    simpa only [map_sum, map_smul] using hHdiff
  have hc0 : ∀ i : Fin t, c i = 0 := fun i ↦ by
    have hfi := linearIndependent_iff.mp (linearIndependent_crState_Hy hH g hcurv)
      (Finsupp.equivFunOnFinite.symm c)
    have hsum : (Finsupp.equivFunOnFinite.symm c).sum
        (fun i a ↦ a • H.toEuclideanLin (crState H g i).y) = 0 := by
      simpa [Finsupp.sum_fintype] using hlin
    exact DFunLike.congr_fun (hfi hsum) i
  have hzero : w - (crState H g t).d = 0 := by
    rw [← hc]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hc0 i, zero_smul]
  exact sub_eq_zero.mp hzero

/-- **Liu--Roosta residual identity**: $\langle r^{(t)}, g \rangle = -\|r^{(t)}\|_2^2$
prior to breakdown. -/
theorem inner_crState_r_g_eq_neg_norm_sq {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0) :
    ⟪(crState H g t).r, g⟫_ℝ = -‖(crState H g t).r‖ ^ 2 := by
  have hg : g = -(crState H g t).r - H.toEuclideanLin (crState H g t).d := by
    rw [crState_r_eq]; abel
  conv_lhs => rhs; rw [hg]
  rw [inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq,
    inner_crState_r_toEuclideanLin_eq_zero hH g hcurv (crState_d_mem_krylovSubspace H g t),
    sub_zero]

/-- Residual inner-product invariance $\langle r^{(t)}, r^{(i)} \rangle = \|r^{(t)}\|_2^2$
for all $i \le t$ prior to breakdown. -/
theorem inner_crState_r_r_eq_norm_sq {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0)
    {i : ℕ} (hit : i ≤ t) :
    ⟪(crState H g t).r, (crState H g i).r⟫_ℝ = ‖(crState H g t).r‖ ^ 2 := by
  rw [crState_r_eq H g i, inner_neg_right, inner_add_right,
    inner_crState_r_toEuclideanLin_eq_zero hH g hcurv
      (Module.End.krylovSubspace_mono _ _ hit (crState_d_mem_krylovSubspace H g i)),
    zero_add, inner_crState_r_g_eq_neg_norm_sq hH g hcurv, neg_neg]

section PositiveCurvature

/-- Step-size positivity $\zeta_i > 0$ under positive curvature. -/
theorem crZeta_pos {H : Matrix I I ℝ} (hH : H.IsHermitian) (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, 0 < ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ)
    {i : ℕ} (hi : i < t) :
    0 < crZeta H g i := by
  have hne : ∀ j < t, ⟪(crState H g j).r, H.toEuclideanLin (crState H g j).r⟫_ℝ ≠ 0 :=
    fun j hj ↦ (hcurv j hj).ne'
  rw [crZeta_def]
  exact div_pos (hcurv i hi)
    (sq_pos_of_pos (norm_pos_iff.mpr (crState_Hy_ne_zero hH g hne hi)))

/-- Nonnegativity of $\beta_i$ when $\langle r^{(i+1)}, H r^{(i+1)} \rangle \ge 0$ and
$\langle r^{(i)}, H r^{(i)} \rangle > 0$. -/
theorem crBeta_nonneg (H : Matrix I I ℝ) (g : EuclideanSpace ℝ I) {i : ℕ}
    (hi : 0 < ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ)
    (hi1 : 0 ≤ ⟪(crState H g (i + 1)).r, H.toEuclideanLin (crState H g (i + 1)).r⟫_ℝ) :
    0 ≤ crBeta H g i :=
  div_nonneg hi1 hi.le

private lemma inner_crState_r_y_nonneg {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, 0 < ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ)
    {j i : ℕ} (hj : j ≤ t) (hij : i < j) :
    0 ≤ ⟪(crState H g j).r, (crState H g i).y⟫_ℝ := by
  have hne : ∀ m < t, ⟪(crState H g m).r, H.toEuclideanLin (crState H g m).r⟫_ℝ ≠ 0 :=
    fun m hm ↦ (hcurv m hm).ne'
  induction i with
  | zero =>
    change 0 ≤ ⟪(crState H g j).r, (crState H g 0).y⟫_ℝ
    rw [show (crState H g 0).y = (crState H g 0).r from rfl,
      inner_crState_r_r_eq_norm_sq hH g (fun m hm ↦ hne m (lt_of_lt_of_le hm hj)) (Nat.zero_le j)]
    exact sq_nonneg _
  | succ i ih =>
    rw [crState_succ_y, inner_add_right, inner_smul_right]
    have hr_nn : 0 ≤ ⟪(crState H g j).r, (crState H g (i + 1)).r⟫_ℝ := by
      rw [inner_crState_r_r_eq_norm_sq hH g (fun m hm ↦ hne m (lt_of_lt_of_le hm hj)) hij.le]
      exact sq_nonneg _
    have hbeta : 0 ≤ crBeta H g i := crBeta_nonneg H g
      (hcurv i (lt_of_lt_of_le (Nat.lt_of_succ_lt hij) hj))
      (hcurv (i + 1) (lt_of_lt_of_le hij hj)).le
    exact add_nonneg hr_nn (mul_nonneg hbeta (ih (Nat.lt_of_succ_lt hij)))

private lemma inner_crState_y_y_nonneg {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, 0 < ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ)
    {j i : ℕ} (hj : j < t) (hij : i ≤ j) :
    0 ≤ ⟪(crState H g j).y, (crState H g i).y⟫_ℝ := by
  induction j generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  | succ j ih =>
    rcases Nat.le_succ_iff.mp hij with hij' | rfl
    · rw [crState_succ_y, inner_add_left, inner_smul_left]
      have hry : 0 ≤ ⟪(crState H g (j + 1)).r, (crState H g i).y⟫_ℝ :=
        inner_crState_r_y_nonneg hH g hcurv hj.le (Nat.lt_succ_of_le hij')
      have hbeta : 0 ≤ crBeta H g j :=
        crBeta_nonneg H g (hcurv j (Nat.lt_of_succ_lt hj)) (hcurv (j + 1) hj).le
      exact add_nonneg hry (mul_nonneg hbeta (ih (Nat.lt_of_succ_lt hj) hij'))
    · rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _

private lemma inner_crState_d_y_nonneg {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, 0 < ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ)
    {j : ℕ} (hj : j < t) :
    0 ≤ ⟪(crState H g j).d, (crState H g j).y⟫_ℝ := by
  suffices h : ∀ k ≤ j, 0 ≤ ⟪(crState H g k).d, (crState H g j).y⟫_ℝ from h j le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [crState_succ_d, inner_add_left, inner_smul_left]
    have hk_lt : k < t := lt_trans hk hj
    exact add_nonneg (ih (Nat.le_of_succ_le hk))
      (mul_nonneg (crZeta_pos hH g hcurv hk_lt).le
        (by rw [real_inner_comm]; exact inner_crState_y_y_nonneg hH g hcurv hj (Nat.le_of_lt hk)))

/-- **Liu--Roosta norm monotonicity**: under positive curvature up to step $t$,
$\|d^{(s)}\|_2 \le \|d^{(t)}\|_2$ for all $s \le t$. -/
theorem crState_norm_d_mono {H : Matrix I I ℝ} (hH : H.IsHermitian) (g : EuclideanSpace ℝ I)
    {t : ℕ} (hcurv : ∀ i < t, 0 < ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ)
    {s : ℕ} (hst : s ≤ t) :
    ‖(crState H g s).d‖ ≤ ‖(crState H g t).d‖ := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := by omega
    exact le_rfl
  | succ t ih =>
    rcases Nat.le_succ_iff.mp hst with hst' | rfl
    · refine (ih (fun i hi ↦ hcurv i (Nat.lt_succ_of_lt hi)) hst').trans ?_
      have hsq : ‖(crState H g t).d‖ ^ 2 ≤ ‖(crState H g (t + 1)).d‖ ^ 2 := by
        rw [crState_succ_d, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
          real_inner_comm (crState H g t).d (crState H g t).y]
        have hdy : 0 ≤ ⟪(crState H g t).d, (crState H g t).y⟫_ℝ :=
          inner_crState_d_y_nonneg hH g hcurv (Nat.lt_succ_self t)
        have hzeta : 0 ≤ crZeta H g t := (crZeta_pos hH g hcurv (Nat.lt_succ_self t)).le
        have hyy : 0 ≤ ⟪(crState H g t).y, (crState H g t).y⟫_ℝ := by
          rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _
        have h1 : 0 ≤ crZeta H g t * ⟪(crState H g t).d, (crState H g t).y⟫_ℝ :=
          mul_nonneg hzeta hdy
        have h2 : 0 ≤ crZeta H g t * (crZeta H g t * ⟪(crState H g t).y, (crState H g t).y⟫_ℝ) :=
          mul_nonneg hzeta (mul_nonneg hzeta hyy)
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    · exact le_rfl

/-- **Liu--Roosta residual-iterate nonnegativity**: $\langle r^{(s)}, d^{(s)} \rangle \ge 0$
for all $s \le t$ under positive curvature prior to step $t$. -/
theorem inner_crState_r_d_nonneg {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, 0 < ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ)
    {s : ℕ} (hst : s ≤ t) :
    0 ≤ ⟪(crState H g s).r, (crState H g s).d⟫_ℝ := by
  suffices h : ∀ k ≤ s, 0 ≤ ⟪(crState H g s).r, (crState H g k).d⟫_ℝ from h s le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [crState_succ_d, inner_add_right, inner_smul_right]
    have hks : k < s := hk
    have hkt : k < t := lt_of_lt_of_le hks hst
    exact add_nonneg (ih (Nat.le_of_succ_le hk))
      (mul_nonneg (crZeta_pos hH g hcurv hkt).le
        (inner_crState_r_y_nonneg hH g hcurv hst hks))

/-- **Liu--Roosta descent inequality**: $\langle g, d^{(s)} \rangle +
\langle d^{(s)}, H d^{(s)} \rangle \le 0$ for all $s \le t$ under positive curvature prior to
step $t$. -/
theorem crState_inner_g_d_add_quad_nonpos {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t : ℕ}
    (hcurv : ∀ i < t, 0 < ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ)
    {s : ℕ} (hst : s ≤ t) :
    ⟪g, (crState H g s).d⟫_ℝ + ⟪(crState H g s).d, H.toEuclideanLin (crState H g s).d⟫_ℝ ≤ 0 := by
  have hge := inner_crState_r_d_nonneg hH g hcurv hst
  rw [crState_r_eq, inner_neg_left, inner_add_left, real_inner_comm (crState H g s).d] at hge
  linarith

end PositiveCurvature

section PosSemidefBounds

private lemma inner_eq_zero_imp_toEuclideanLin_eq_zero_of_posSemidef {H : Matrix I I ℝ}
    (hH : H.PosSemidef) {v : EuclideanSpace ℝ I} (hv : ⟪v, H.toEuclideanLin v⟫_ℝ = 0) :
    H.toEuclideanLin v = 0 := by
  let b := hH.isHermitian.eigenvectorBasis
  let lam := hH.isHermitian.eigenvalues
  have hrep : v = ∑ i : I, b.repr v i • b i := (b.sum_repr v).symm
  have hHv : H.toEuclideanLin v = ∑ i : I, (b.repr v i * lam i) • b i := by
    conv_lhs => rw [hrep]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heig : H.toEuclideanLin (b i) = lam i • b i := by
      apply WithLp.ofLp_injective 2
      simpa [b, lam, toLpLin_apply] using hH.isHermitian.mulVec_eigenvectorBasis i
    rw [heig, smul_smul]
  have hsum_zero : ∑ i : I, (b.repr v i) ^ 2 * lam i = 0 := by
    have hinner : ⟪∑ i : I, b.repr v i • b i, ∑ i : I, (b.repr v i * lam i) • b i⟫_ℝ =
        ∑ i : I, (b.repr v i) ^ 2 * lam i := by
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [b.orthonormal.inner_eq_zero hji, mul_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      have h1 : ⟪b i, b i⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i, one_pow]
      rw [h1, mul_one]
      ring
    rw [← hrep, ← hHv] at hinner
    linarith
  have hterm_zero : ∀ i ∈ Finset.univ, (b.repr v i) ^ 2 * lam i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (sq_nonneg _) (hH.eigenvalues_nonneg i)).mp hsum_zero
  rw [hHv]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hmul : (b.repr v i) ^ 2 * lam i = 0 := hterm_zero i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hmul with h0 | h0
  · rw [sq_eq_zero_iff.mp h0, zero_mul, zero_smul]
  · rw [h0, mul_zero, zero_smul]

private lemma crState_d_mem_range_of_mem_range (H : Matrix I I ℝ) {g : EuclideanSpace ℝ I}
    (hg : g ∈ LinearMap.range H.toEuclideanLin) (t : ℕ) :
    (crState H g t).d ∈ LinearMap.range H.toEuclideanLin := by
  have hd := crState_d_mem_krylovSubspace H g t
  rw [Module.End.krylovSubspace_def] at hd
  refine Submodule.span_induction (p := fun z _ ↦ z ∈ LinearMap.range H.toEuclideanLin)
    ?_ (Submodule.zero_mem _) (fun _ _ _ _ hx hy ↦ Submodule.add_mem _ hx hy)
    (fun a _ _ hx ↦ Submodule.smul_mem _ a hx) hd
  rintro _ ⟨j, -, rfl⟩
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    dsimp only
    rw [pow_succ', mul_apply_eq_comp]
    exact LinearMap.mem_range.mpr ⟨_, rfl⟩

/-- If $H \succeq 0$, $g \in \mathrm{range}(H)$, and $\langle r^{(m)}, H r^{(m)} \rangle = 0$,
then $r^{(m)} = 0$ and $d^{(m)} = -H^+ g$. -/
theorem PosSemidef.crState_eq_pinv_of_inner_eq_zero {H : Matrix I I ℝ} (hH : H.PosSemidef)
    {g : EuclideanSpace ℝ I} (hg : g ∈ LinearMap.range H.toEuclideanLin) {m : ℕ}
    (hm : ⟪(crState H g m).r, H.toEuclideanLin (crState H g m).r⟫_ℝ = 0) :
    (crState H g m).r = 0 ∧ (crState H g m).d = -H.pinv.toEuclideanLin g := by
  have hHr0 : H.toEuclideanLin (crState H g m).r = 0 :=
    inner_eq_zero_imp_toEuclideanLin_eq_zero_of_posSemidef hH hm
  have hr_range : (crState H g m).r ∈ LinearMap.range H.toEuclideanLin := by
    rw [crState_r_eq]
    exact Submodule.neg_mem _ (Submodule.add_mem _ (LinearMap.mem_range.mpr ⟨_, rfl⟩) hg)
  rcases hr_range with ⟨u, hu⟩
  have hr0 : (crState H g m).r = 0 := by
    have hnorm : ‖(crState H g m).r‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← hu, inner_toEuclideanLin_symm hH.isHermitian, hu, hHr0,
        inner_zero_right]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  have hHd : H.toEuclideanLin (crState H g m).d = -g := by
    have := crState_r_eq H g m
    rw [hr0] at this
    exact eq_neg_of_add_eq_zero_left (neg_eq_zero.mp this.symm)
  have hd_mem_range_adj : (crState H g m).d ∈ LinearMap.range Hᴴ.toEuclideanLin := by
    rw [hH.isHermitian.eq]
    exact crState_d_mem_range_of_mem_range H hg m
  obtain ⟨w, hw⟩ := hd_mem_range_adj
  have hker : H.toEuclideanLin ((crState H g m).d - H.pinv.toEuclideanLin (-g)) = 0 := by
    rw [map_sub, hHd]
    rcases hg with ⟨z, rfl⟩
    have hsol : H.toEuclideanLin (H.pinv.toEuclideanLin (-(H.toEuclideanLin z))) =
        -(H.toEuclideanLin z) := by
      simp only [← map_neg, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        ← Matrix.mul_assoc, mul_pinv_mul_self]
    rw [hsol, sub_self]
  have hmul : H.pinv = Hᴴ * (H.pinvᴴ * H.pinv) := by
    calc H.pinv = H.pinv * H * H.pinv := (pinv_mul_self_mul_pinv H).symm
      _ = (H.pinv * H)ᴴ * H.pinv := by rw [(isHermitian_pinv_mul H).eq]
      _ = Hᴴ * H.pinvᴴ * H.pinv := by rw [conjTranspose_mul]
      _ = Hᴴ * (H.pinvᴴ * H.pinv) := Matrix.mul_assoc _ _ _
  have hsub_range : (crState H g m).d - H.pinv.toEuclideanLin (-g) ∈
      LinearMap.range Hᴴ.toEuclideanLin := by
    refine Submodule.sub_mem _ ⟨w, hw⟩ ?_
    rw [hmul]
    exact ⟨(H.pinvᴴ * H.pinv).toEuclideanLin (-g), by simp [toEuclideanLin, toLpLin_mul_same]⟩
  obtain ⟨q, hq⟩ := hsub_range
  have hnorm0 : ‖(crState H g m).d - H.pinv.toEuclideanLin (-g)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [← hq, toEuclideanLin_conjTranspose_eq_adjoint]
    rw [LinearMap.adjoint_inner_left, hker, inner_zero_right]
  have hdiff0 : (crState H g m).d - H.pinv.toEuclideanLin (-g) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hd_eq : (crState H g m).d = -H.pinv.toEuclideanLin g := by
    simpa [map_neg] using sub_eq_zero.mp hdiff0
  exact ⟨hr0, hd_eq⟩

private lemma crState_fixed_of_r_eq_zero {H : Matrix I I ℝ} (g : EuclideanSpace ℝ I) {m : ℕ}
    (hr : (crState H g m).r = 0) (hy : (crState H g m).y = 0) :
    ∀ k ≥ m, crState H g k = crState H g m := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [crState_succ, ih]
    simp only [crStep_def, hr, hy, inner_zero_left, zero_div, zero_smul, add_zero, sub_zero]
    ext1
    · rfl
    · exact hr.symm
    · exact hy.symm

/-- Universal iterate norm bound for positive semidefinite CR: if $H \succeq 0$ and
$g \in \mathrm{range}(H)$, then $\|d^{(t)}\|_2 \le \|H^+ g\|_2$ for every $t \in \mathbb{N}$. -/
theorem PosSemidef.norm_crState_d_le_pinv {H : Matrix I I ℝ} (hH : H.PosSemidef)
    {g : EuclideanSpace ℝ I} (hg : g ∈ LinearMap.range H.toEuclideanLin) (t : ℕ) :
    ‖(crState H g t).d‖ ≤ ‖H.pinv.toEuclideanLin g‖ := by
  obtain ⟨m, -, hm_eq, hm_lt⟩ := exists_crState_inner_eq_zero_le_card hH.isHermitian g
  have hpos : ∀ i < m, 0 < ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ := by
    intro i hi
    have hnn : 0 ≤ ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ := by
      simpa only [toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm] using hH.dotProduct_mulVec_nonneg (crState H g i).r.ofLp
    exact lt_of_le_of_ne hnn (hm_lt i hi).symm
  obtain ⟨hr0, hd_eq⟩ := hH.crState_eq_pinv_of_inner_eq_zero hg hm_eq
  have hy0 : (crState H g m).y = 0 := by
    cases m with
    | zero => simpa [crState_zero] using hr0
    | succ k =>
      rw [crState_succ_y, hr0, crBeta_def, hr0, inner_zero_left, zero_div, zero_smul, add_zero]
  by_cases htm : t ≤ m
  · calc ‖(crState H g t).d‖ ≤ ‖(crState H g m).d‖ := crState_norm_d_mono hH.isHermitian g hpos htm
      _ = ‖H.pinv.toEuclideanLin g‖ := by rw [hd_eq, norm_neg]
  · have hfix := crState_fixed_of_r_eq_zero g hr0 hy0 t (Nat.le_of_not_ge htm)
    rw [hfix, hd_eq, norm_neg]

end PosSemidefBounds

section LPCCertificate

/-- **Limited Positive Curvature (LPC) strong positive-definiteness certificate** (Liu--Roosta):
if $\langle r^{(i)}, H r^{(i)} \rangle > M \sigma \|r^{(i)}\|_2^2$ for all
$i \le t$ with $\sigma > 0$ and $t + 1 \le M$, then $\langle u, H u \rangle \ge \sigma \|u\|_2^2$
for all $u \in \mathcal{K}_{t+1}(H, g)$. -/
theorem crState_strongPosDef_on_krylovSubspace {H : Matrix I I ℝ} (hH : H.IsHermitian)
    (g : EuclideanSpace ℝ I) {t M : ℕ} {σ : ℝ} (hσ : 0 < σ) (htM : t + 1 ≤ M)
    (hlpc : ∀ i ≤ t, (M : ℝ) * σ * ‖(crState H g i).r‖ ^ 2 <
      ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ) :
    ∀ u ∈ Module.End.krylovSubspace H.toEuclideanLin g (t + 1),
      σ * ‖u‖ ^ 2 ≤ ⟪u, H.toEuclideanLin u⟫_ℝ := by
  have hcurv : ∀ i < t, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0 := by
    intro i hi
    have hlt := hlpc i hi.le
    have hnn : 0 ≤ (M : ℝ) * σ * ‖(crState H g i).r‖ ^ 2 := by positivity
    exact (lt_of_le_of_lt hnn hlt).ne'
  intro u hu
  rw [krylovSubspace_succ_eq_span_crState_r hH g hcurv] at hu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  rw [← hc]
  have hquad : ⟪∑ i : Fin (t + 1), c i • (crState H g i).r,
      H.toEuclideanLin (∑ i : Fin (t + 1), c i • (crState H g i).r)⟫_ℝ =
      ∑ i : Fin (t + 1), c i ^ 2 * ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ := by
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
      · rw [← inner_toEuclideanLin_symm hH (crState H g j).r (crState H g i).r, real_inner_comm,
          inner_crState_r_Hr_eq_zero hH g hcurv (Nat.lt_succ_iff.mp i.isLt) hlt]
        simp
      · rw [inner_crState_r_Hr_eq_zero hH g hcurv (Nat.lt_succ_iff.mp j.isLt) hgt]
        simp)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    ring
  have hnorm_sq : ‖∑ i : Fin (t + 1), c i • (crState H g i).r‖ ^ 2 ≤
      (t + 1 : ℝ) * ∑ i : Fin (t + 1), c i ^ 2 * ‖(crState H g i).r‖ ^ 2 := by
    have htri : ‖∑ i : Fin (t + 1), c i • (crState H g i).r‖ ≤
        ∑ i : Fin (t + 1), |c i| * ‖(crState H g i).r‖ := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (t + 1))))
      (f := fun i ↦ |c i| * ‖(crState H g i).r‖)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hcs
    have hsq : ‖∑ i : Fin (t + 1), c i • (crState H g i).r‖ ^ 2 ≤
        (∑ i : Fin (t + 1), |c i| * ‖(crState H g i).r‖) ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _)
        (norm_nonneg _)) |>.mpr htri
    refine hsq.trans (hcs.trans_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, sq_abs]
  calc σ * ‖∑ i : Fin (t + 1), c i • (crState H g i).r‖ ^ 2
      ≤ σ * ((t + 1 : ℝ) * ∑ i : Fin (t + 1), c i ^ 2 * ‖(crState H g i).r‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_sq hσ.le
    _ ≤ (M : ℝ) * σ * ∑ i : Fin (t + 1), c i ^ 2 * ‖(crState H g i).r‖ ^ 2 := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (sq_nonneg _) (sq_nonneg _))
        have htm : (t + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast htM
        nlinarith
    _ = ∑ i : Fin (t + 1), c i ^ 2 * ((M : ℝ) * σ * ‖(crState H g i).r‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : Fin (t + 1), c i ^ 2 * ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hlpc i (Nat.lt_succ_iff.mp i.isLt)).le (sq_nonneg _)
    _ = ⟪∑ i : Fin (t + 1), c i • (crState H g i).r,
          H.toEuclideanLin (∑ i : Fin (t + 1), c i • (crState H g i).r)⟫_ℝ := hquad.symm

end LPCCertificate

section Witnesses

/-- **Positive-definite CR witness on `Fin 2`**: for $H = \mathrm{diag}(2, 1)$ and $g = (-2, -1)$,
curvature is strictly positive at steps $0$ and $1$, iterates increase in norm, and step $2$
reaches the exact solution $d^{(2)} = (1, 1) = -H^{-1} g$. -/
theorem exists_crState_posDef_fin2_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (g : EuclideanSpace ℝ (Fin 2)),
      H.PosDef ∧
      0 < ⟪(crState H g 0).r, H.toEuclideanLin (crState H g 0).r⟫_ℝ ∧
      0 < ⟪(crState H g 1).r, H.toEuclideanLin (crState H g 1).r⟫_ℝ ∧
      ‖(crState H g 0).d‖ ≤ ‖(crState H g 1).d‖ ∧
      ‖(crState H g 1).d‖ ≤ ‖(crState H g 2).d‖ ∧
      (crState H g 2).r = 0 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, -1]
  have hH_pos : H.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hr0_curv : ⟪(crState H g 0).r, H.toEuclideanLin (crState H g 0).r⟫_ℝ = 9 := by
    simp [H, g, EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, mulVec_diagonal,
      dotProduct, Fin.sum_univ_two]
    norm_num
  have hHy0 : ‖H.toEuclideanLin (crState H g 0).y‖ ^ 2 = 17 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [H, g, toLpLin_apply, mulVec_diagonal]
    norm_num
  have hzeta0 : crZeta H g 0 = 9 / 17 := by rw [crZeta_def, hr0_curv, hHy0]
  have hr1_eq : (crState H g 1).r = WithLp.toLp 2 ![-2 / 17, 8 / 17] := by
    apply WithLp.ofLp_injective 2
    ext i
    rw [crState_succ_r, hzeta0]
    fin_cases i <;> simp [H, g, toLpLin_apply, mulVec_diagonal] <;> norm_num
  have hr1_curv : ⟪(crState H g 1).r, H.toEuclideanLin (crState H g 1).r⟫_ℝ = 72 / 289 := by
    rw [hr1_eq]
    simp [H, EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, mulVec_diagonal,
      dotProduct, Fin.sum_univ_two]
    norm_num
  have hcurv : ∀ i < 2, 0 < ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ := by
    intro i hi
    interval_cases i <;> linarith [hr0_curv, hr1_curv]
  obtain ⟨m, hm_le, hm_eq, -⟩ := exists_crState_inner_eq_zero_le_card hH_pos.isHermitian g
  have hm2 : m = 2 := by
    have hge : 2 ≤ m := by
      by_contra hlt
      exact (hcurv m (by omega)).ne' hm_eq
    have hle : m ≤ 2 := hm_le.trans_eq (Fintype.card_fin 2)
    omega
  have hm_eq2 : ⟪(crState H g 2).r, H.toEuclideanLin (crState H g 2).r⟫_ℝ = 0 := hm2 ▸ hm_eq
  obtain ⟨hr2, -⟩ := hH_pos.posSemidef.crState_eq_pinv_of_inner_eq_zero
    (g := g) (by
      refine ⟨WithLp.toLp 2 ![-1, -1], ?_⟩
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
        simp [H, g, toLpLin_apply, mulVec_diagonal])
    hm_eq2
  exact ⟨H, g, hH_pos, by linarith, by linarith,
    crState_norm_d_mono hH_pos.isHermitian g (t := 1) (fun i hi ↦ hcurv i (by omega)) (by decide),
    crState_norm_d_mono hH_pos.isHermitian g (t := 2) hcurv (by decide), hr2⟩

/-- **Indefinite LPC-triggered witness on `Fin 2`**: for the indefinite diagonal matrix
$H = \mathrm{diag}(-1, 2)$ and $g = (1, 0)$, the curvature at step $0$ is negative so the LPC
condition triggers immediately at $t = 0$. -/
theorem exists_crState_indef_lpc_fin2_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (g : EuclideanSpace ℝ (Fin 2)),
      H.IsHermitian ∧ ¬ H.PosSemidef ∧
      ⟪(crState H g 0).r, H.toEuclideanLin (crState H g 0).r⟫_ℝ = -1 ∧
      ⟪g, (crState H g 0).r⟫_ℝ = -‖(crState H g 0).r‖ ^ 2 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 2]
  let g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hH_herm : H.IsHermitian := by
    rw [IsHermitian, Matrix.diagonal_conjTranspose]
    simp [H]
  have hnot_psd : ¬ H.PosSemidef := fun h ↦ by
    have hv := h.dotProduct_mulVec_nonneg ![1, 0]
    simp [H, dotProduct, mulVec_diagonal, Fin.sum_univ_two] at hv
    linarith
  have hcurv0 : ⟪(crState H g 0).r, H.toEuclideanLin (crState H g 0).r⟫_ℝ = -1 := by
    simp [H, g, EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, mulVec_diagonal,
      dotProduct, Fin.sum_univ_two]
  have hdesc : ⟪g, (crState H g 0).r⟫_ℝ = -‖(crState H g 0).r‖ ^ 2 := by
    rw [real_inner_comm]
    exact inner_crState_r_g_eq_neg_norm_sq hH_herm g (fun _ hi ↦ by omega)
  exact ⟨H, g, hH_herm, hnot_psd, hcurv0, hdesc⟩

/-- **Singular PSD lucky-breakdown witness on `Fin 3`**: for the rank-2 singular PSD matrix
$H = \mathrm{diag}(2, 1, 0)$ and $g = (-2, -1, 0) \in \mathrm{range}(H)$, CR terminates at
step $2 < 3$ with $r^{(2)} = 0$ and $d^{(2)} = -H^+ g$. -/
theorem exists_crState_psd_breakdown_fin3_witness :
    ∃ (H : Matrix (Fin 3) (Fin 3) ℝ) (g : EuclideanSpace ℝ (Fin 3)),
      H.PosSemidef ∧ H.det = 0 ∧ g ∈ LinearMap.range H.toEuclideanLin ∧
      (crState H g 2).r = 0 ∧ (crState H g 2).d = -H.pinv.toEuclideanLin g := by
  let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 0]
  let g : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-2, -1, 0]
  have hH_herm : H.IsHermitian := by
    rw [IsHermitian, Matrix.diagonal_conjTranspose]
    simp [H]
  have hH_psd : H.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hdet : H.det = 0 := by
    simp [H, Matrix.det_diagonal, Fin.prod_univ_three]
  have hg_range : g ∈ LinearMap.range H.toEuclideanLin := by
    refine ⟨WithLp.toLp 2 ![-1, -1, 0], ?_⟩
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [H, g, toLpLin_apply, mulVec_diagonal]
  have hr0_curv : ⟪(crState H g 0).r, H.toEuclideanLin (crState H g 0).r⟫_ℝ = 9 := by
    simp [H, g, EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, mulVec_diagonal,
      dotProduct, Fin.sum_univ_three]
    norm_num
  have hHy0 : ‖H.toEuclideanLin (crState H g 0).y‖ ^ 2 = 17 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [H, g, toLpLin_apply, mulVec_diagonal]
    norm_num
  have hzeta0 : crZeta H g 0 = 9 / 17 := by rw [crZeta_def, hr0_curv, hHy0]
  have hr1_eq : (crState H g 1).r = WithLp.toLp 2 ![-2 / 17, 8 / 17, 0] := by
    apply WithLp.ofLp_injective 2; ext i; rw [crState_succ_r, hzeta0]
    fin_cases i <;> simp [H, g, toLpLin_apply, mulVec_diagonal] <;> norm_num
  have hr1_curv : ⟪(crState H g 1).r, H.toEuclideanLin (crState H g 1).r⟫_ℝ = 72 / 289 := by
    rw [hr1_eq]
    simp [H, EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, mulVec_diagonal,
      dotProduct, Fin.sum_univ_three]
    norm_num
  have hcurv : ∀ i < 2, ⟪(crState H g i).r, H.toEuclideanLin (crState H g i).r⟫_ℝ ≠ 0 := by
    intro i hi; interval_cases i <;> linarith [hr0_curv, hr1_curv]
  have hr2_orth : ∀ i : Fin 3, i.val < 2 →
      ⟪(crState H g 2).r, H.toEuclideanLin (crState H g i.val).r⟫_ℝ = 0 := fun i hi ↦
    inner_crState_r_Hr_eq_zero hH_herm g hcurv le_rfl hi
  have hr2_mem : (crState H g 2).r ∈ LinearMap.range H.toEuclideanLin := by
    rw [crState_r_eq]
    exact Submodule.neg_mem _ (Submodule.add_mem _ (LinearMap.mem_range.mpr ⟨_, rfl⟩) hg_range)
  have hr2_01 : (crState H g 2).r 2 = 0 := by
    rcases hr2_mem with ⟨u, hu⟩
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hu.symm
    simpa [H, toLpLin_apply, mulVec_diagonal] using this
  have hr0_2 : (crState H g 0).r = WithLp.toLp 2 ![2, 1, 0] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [g]
  have hr1_span : H.toEuclideanLin (crState H g 0).r = WithLp.toLp 2 ![4, 1, 0] ∧
      H.toEuclideanLin (crState H g 1).r = WithLp.toLp 2 ![-4 / 17, 8 / 17, 0] := by
    constructor
    · rw [hr0_2]; apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [H, toLpLin_apply, mulVec_diagonal]
      norm_num
    · rw [hr1_eq]; apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [H, toLpLin_apply, mulVec_diagonal]
      norm_num
  have h0 := hr2_orth ⟨0, by decide⟩ (by decide)
  have h1 := hr2_orth ⟨1, by decide⟩ (by decide)
  rw [hr1_span.1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_three] at h0
  rw [hr1_span.2, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_three] at h1
  rw [show (crState H g 2).r.ofLp 2 = 0 from hr2_01] at h0 h1
  simp only [mul_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h0 h1
  have hr2_c0 : (crState H g 2).r 0 = 0 := by linarith
  have hr2_c1 : (crState H g 2).r 1 = 0 := by linarith
  have hr2_zero : (crState H g 2).r = 0 := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> [exact hr2_c0; exact hr2_c1; exact hr2_01]
  have hm2 : ⟪(crState H g 2).r, H.toEuclideanLin (crState H g 2).r⟫_ℝ = 0 := by
    rw [hr2_zero, inner_zero_left]
  exact ⟨H, g, hH_psd, hdet, hg_range, hH_psd.crState_eq_pinv_of_inner_eq_zero hg_range hm2⟩

end Witnesses

end ConjugateResidual

end Matrix
