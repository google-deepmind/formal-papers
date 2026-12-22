/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.LoopTransferRecovery.TransferFunction
public import PaperLib.Optimization.FeedbackLinearization.Brunovsky
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Sqrt

/-!
# LQG Closed-Loop Separation, Integral Augmentation, and Loop Transfer Recovery Witnesses

State-space closed-loop separation for continuous-time linear–quadratic–Gaussian (LQG) feedback
systems, integral-augmented linear system controllability, observability, and continuous-time
algebraic Riccati equation (CARE) stabilization, and concrete two-dimensional positive and
transmission-zero sharpness witnesses in Lean with standard axioms (extending
`PaperLib.Optimization.Control.LoopTransferRecovery.TransferFunction`):

1. **Continuous-time LQG closed-loop separation principle**:
   - `Matrix.lqgClosedLoopMatrix`, `Matrix.lqgSeparationSimilarity` with involution
     (`Matrix.lqgSeparationSimilarity_sq`) and upper-triangular block conjugation
     (`Matrix.lqgSeparationSimilarity_conj`), characteristic polynomial factorization
     `Matrix.charpoly_lqgClosedLoopMatrix`, Hurwitz separation equivalence
     `Matrix.isHurwitzStable_lqgClosedLoopMatrix_iff`, and uniform exponential decay of coupled
     state-and-observer trajectories `Matrix.exists_exp_decay_lqgClosedLoop`.
2. **Integral-augmented linear systems & CARE stabilization**:
   - `Matrix.integralAugmentA` and `Matrix.integralAugmentB`, PBH controllability of
     integral-augmented Brunovsky chains `Matrix.isControllable_integralAugment_brunovsky`, full
     output-augmented observability `Matrix.isObservable_integralAugment_full`, and unique
     stabilizing positive definite CARE solution
     `Matrix.existsUnique_posDef_isContinuousARE_integralAugment_brunovsky`.
3. **Concrete `Fin 2` witnesses**:
   - Positive LQG/LTR witness `Matrix.loopTransferRecovery_fin_two_witness` (including finite-gain
     Doyle–Stein non-matching impossibility), explicit `B ≠ 0` asymptotic filter CARE limit
     witness `Matrix.ltrFilterCARE_asymptotic_fin_two_witness`, and transmission-zero
     integral-augmentation sharpness witness
     `Matrix.integralAugment_transmissionZero_sharpness_fin_two`.

## Main declarations

- `Matrix.lqgClosedLoopMatrix`, `Matrix.lqgClosedLoopMatrix_def`,
  `Matrix.lqgClosedLoopMatrix_apply`, `Matrix.lqgSeparationSimilarity`,
  `Matrix.lqgSeparationSimilarity_def`, `Matrix.lqgSeparationSimilarity_apply`,
  `Matrix.lqgSeparationSimilarity_sq`, `Matrix.lqgSeparationSimilarity_conj`,
  `Matrix.charpoly_lqgClosedLoopMatrix`, `Matrix.isHurwitzStable_lqgClosedLoopMatrix_iff`,
  `Matrix.exists_exp_decay_lqgClosedLoop`.
- `Matrix.integralAugmentA`, `Matrix.integralAugmentA_def`, `Matrix.integralAugmentA_apply`,
  `Matrix.integralAugmentB`, `Matrix.integralAugmentB_def`, `Matrix.integralAugmentB_apply`,
  `Matrix.isControllable_integralAugment_brunovsky`, `Matrix.isObservable_integralAugment_full`,
  `Matrix.existsUnique_posDef_isContinuousARE_integralAugment_brunovsky`.
- `Matrix.loopTransferRecovery_fin_two_witness`, `Matrix.ltrFilterCARE_asymptotic_fin_two_witness`,
  `Matrix.integralAugment_transmissionZero_sharpness_fin_two`.

## References

* Pratik Vernekar, *Nonlinear Feedback Linearization and LQG/LTR Control: A Comparative Study
  for a Single-Machine Infinite-Bus System*, arXiv:2502.10889 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Polynomial
open scoped Matrix Topology

namespace Matrix

/-! ### Private Block and Spectral Helpers -/

section PrivateHelpers

private lemma isUnit_det_map_ofReal {m : Type*} [Fintype m] [DecidableEq m]
    {N : Matrix m m ℝ} (hN : IsUnit N.det) :
    IsUnit (N.map (algebraMap ℝ ℂ)).det := by
  rw [← RingHom.mapMatrix_apply (algebraMap ℝ ℂ) N, ← RingHom.map_det]
  exact hN.map (algebraMap ℝ ℂ)

private lemma isControllable_of_isUnit_det {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hB : IsUnit B.det) : IsControllable A B := by
  rw [isControllable_real_iff_pbh]
  intro lam v hv _ hBv
  have hunit : IsUnit (Bᵀ.map (algebraMap ℝ ℂ)).det := by
    rw [← RingHom.mapMatrix_apply (algebraMap ℝ ℂ) Bᵀ, ← RingHom.map_det, Matrix.det_transpose]
    exact hB.map (algebraMap ℝ ℂ)
  exact hv (Matrix.eq_zero_of_mulVec_eq_zero hunit.ne_zero hBv)

private lemma isObservable_of_isUnit_det {n : Type*} [Fintype n] [DecidableEq n]
    (A C : Matrix n n ℝ) (hC : IsUnit C.det) : IsObservable A C := by
  rw [isObservable_real_iff_pbh]
  intro lam v hv _ hCv
  exact hv (Matrix.eq_zero_of_mulVec_eq_zero (isUnit_det_map_ofReal hC).ne_zero hCv)

private lemma fromBlocks_mulVec_sumElim {ι₁ ι₂ κ₁ κ₂ R : Type*}
    [Fintype κ₁] [Fintype κ₂] [Semiring R]
    (A₁₁ : Matrix ι₁ κ₁ R) (A₁₂ : Matrix ι₁ κ₂ R)
    (A₂₁ : Matrix ι₂ κ₁ R) (A₂₂ : Matrix ι₂ κ₂ R)
    (v₁ : κ₁ → R) (v₂ : κ₂ → R) :
    fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *ᵥ Sum.elim v₁ v₂ =
      Sum.elim (A₁₁ *ᵥ v₁ + A₁₂ *ᵥ v₂) (A₂₁ *ᵥ v₁ + A₂₂ *ᵥ v₂) := by
  rw [← fromRows_fromCols_eq_fromBlocks, fromRows_mulVec, fromCols_mulVec_sumElim,
    fromCols_mulVec_sumElim]

end PrivateHelpers

/-! ### Section 3: Continuous-Time LQG Closed-Loop Separation Principle -/

section LQGSeparation

/-- The coupled `(n ⊕ n) × (n ⊕ n)` LQG closed-loop system matrix in `(x, x̂)` coordinates:
`fromBlocks A (-B * K_fb) (H * C) (A - B * K_fb - H * C)`. -/
def lqgClosedLoopMatrix {n m p R : Type*} [Fintype m] [Fintype p] [Ring R]
    (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (K_fb : Matrix m n R) (H : Matrix n p R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks A (-B * K_fb) (H * C) (A - B * K_fb - H * C)

/-- Definitional formula for `Matrix.lqgClosedLoopMatrix`. -/
theorem lqgClosedLoopMatrix_def {n m p R : Type*} [Fintype m] [Fintype p] [Ring R]
    (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (K_fb : Matrix m n R) (H : Matrix n p R) :
    lqgClosedLoopMatrix A B C K_fb H =
      fromBlocks A (-B * K_fb) (H * C) (A - B * K_fb - H * C) := rfl

/-- Entrywise evaluation of `Matrix.lqgClosedLoopMatrix`. -/
@[simp, grind =]
lemma lqgClosedLoopMatrix_apply {n m p R : Type*} [Fintype m] [Fintype p] [Ring R]
    (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (K_fb : Matrix m n R) (H : Matrix n p R) (i j : n ⊕ n) :
    lqgClosedLoopMatrix A B C K_fb H i j =
      fromBlocks A (-B * K_fb) (H * C) (A - B * K_fb - H * C) i j := rfl

/-- The involutive similarity transformation `fromBlocks 1 0 1 (-1)` mapping `(x, x̂)` to
`(x, x - x̂)`. -/
def lqgSeparationSimilarity (n R : Type*) [DecidableEq n] [Ring R] :
    Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks 1 0 1 (-1)

/-- Definitional formula for `Matrix.lqgSeparationSimilarity`. -/
theorem lqgSeparationSimilarity_def (n R : Type*) [DecidableEq n] [Ring R] :
    lqgSeparationSimilarity n R = fromBlocks 1 0 1 (-1) := rfl

/-- Entrywise evaluation of `Matrix.lqgSeparationSimilarity`. -/
@[simp, grind =]
lemma lqgSeparationSimilarity_apply (n R : Type*) [DecidableEq n] [Ring R] (i j : n ⊕ n) :
    lqgSeparationSimilarity n R i j = (fromBlocks 1 0 1 (-1) : Matrix (n ⊕ n) (n ⊕ n) R) i j :=
  rfl

/-- `Matrix.lqgSeparationSimilarity n R` is an involution: `T * T = 1`. -/
theorem lqgSeparationSimilarity_sq (n R : Type*) [Fintype n] [DecidableEq n] [Ring R] :
    lqgSeparationSimilarity n R * lqgSeparationSimilarity n R = 1 := by
  rw [lqgSeparationSimilarity_def, fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;> simp

/-- Similarity conjugation by `Matrix.lqgSeparationSimilarity` block-triangularizes
`Matrix.lqgClosedLoopMatrix`:
`T * lqgClosedLoopMatrix A B C K_fb H * T = fromBlocks (A - B * K_fb) (B * K_fb) 0 (A - H * C)`. -/
theorem lqgSeparationSimilarity_conj {n m p R : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [Ring R]
    (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (K_fb : Matrix m n R) (H : Matrix n p R) :
    lqgSeparationSimilarity n R * lqgClosedLoopMatrix A B C K_fb H *
        lqgSeparationSimilarity n R =
      fromBlocks (A - B * K_fb) (B * K_fb) 0 (A - H * C) := by
  rw [lqgSeparationSimilarity_def, lqgClosedLoopMatrix_def, fromBlocks_multiply,
    fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [sub_eq_add_neg] <;> abel

/-- **LQG characteristic polynomial separation**:
`(lqgClosedLoopMatrix A B C K_fb H).charpoly = (A - B * K_fb).charpoly * (A - H * C).charpoly`. -/
theorem charpoly_lqgClosedLoopMatrix {n m p R : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [CommRing R]
    (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (K_fb : Matrix m n R) (H : Matrix n p R) :
    (lqgClosedLoopMatrix A B C K_fb H).charpoly =
      (A - B * K_fb).charpoly * (A - H * C).charpoly := by
  set T := lqgSeparationSimilarity n R
  set M := lqgClosedLoopMatrix A B C K_fb H
  calc
    M.charpoly = (M * 1).charpoly := by rw [Matrix.mul_one]
    _ = (M * (T * T)).charpoly := by rw [lqgSeparationSimilarity_sq]
    _ = ((M * T) * T).charpoly := by rw [Matrix.mul_assoc]
    _ = (T * (M * T)).charpoly := Matrix.charpoly_mul_comm (M * T) T
    _ = (T * M * T).charpoly := by rw [Matrix.mul_assoc]
    _ = (fromBlocks (A - B * K_fb) (B * K_fb) 0 (A - H * C)).charpoly := by
      rw [lqgSeparationSimilarity_conj]
    _ = (A - B * K_fb).charpoly * (A - H * C).charpoly :=
      Matrix.charpoly_fromBlocks_zero₂₁ _ _ _

/-- **LQG Hurwitz separation principle**: the coupled closed-loop matrix
`lqgClosedLoopMatrix A B C K_fb H` is Hurwitz stable if and only if both `A - B * K_fb` and
`A - H * C` are Hurwitz stable. -/
theorem isHurwitzStable_lqgClosedLoopMatrix_iff {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (K_fb : Matrix m n ℝ) (H : Matrix n p ℝ) :
    (lqgClosedLoopMatrix A B C K_fb H).IsHurwitzStable ↔
      (A - B * K_fb).IsHurwitzStable ∧ (A - H * C).IsHurwitzStable := by
  simp only [isHurwitzStable_iff, charpoly_lqgClosedLoopMatrix, map_mul, mul_eq_zero,
    or_imp, forall_and]

/-- **Uniform exponential decay for continuous-time LQG closed-loop trajectories**: if
`A - B * K_fb` and `A - H * C` are Hurwitz stable, there exist `M > 0` and `α > 0` such that
every coupled trajectory `(x, xHat)` solving
`x'(t) = A *ᵥ x t - (B * K_fb) *ᵥ xHat t` and
`xHat'(t) = (A - B * K_fb) *ᵥ xHat t + (H * C) *ᵥ (x t - xHat t)` satisfies
`‖Sum.elim (x t) (xHat t)‖ ≤ M * Real.exp (-α * t) * ‖Sum.elim (x 0) (xHat 0)‖` for all
`t ≥ 0`. -/
theorem exists_exp_decay_lqgClosedLoop {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {K_fb : Matrix m n ℝ} {H : Matrix n p ℝ}
    (hK : (A - B * K_fb).IsHurwitzStable) (hH : (A - H * C).IsHurwitzStable) :
    ∃ M α : ℝ, 0 < M ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ (x xHat : ℝ → n → ℝ),
        (∀ s, HasDerivAt x (A *ᵥ x s - (B * K_fb) *ᵥ xHat s) s) →
        (∀ s, HasDerivAt xHat ((A - B * K_fb) *ᵥ xHat s + (H * C) *ᵥ (x s - xHat s)) s) →
        ‖Sum.elim (x t) (xHat t)‖ ≤ M * Real.exp (-α * t) * ‖Sum.elim (x 0) (xHat 0)‖ := by
  have hcl : (lqgClosedLoopMatrix A B C K_fb H).IsHurwitzStable :=
    (isHurwitzStable_lqgClosedLoopMatrix_iff A B C K_fb H).mpr ⟨hK, hH⟩
  obtain ⟨M, α, hM, hα, hdecay⟩ := hcl.exists_exp_decay
  refine ⟨M, α, hM, hα, fun t ht x xHat hx hxHat ↦
    hdecay t ht (fun τ ↦ Sum.elim (x τ) (xHat τ)) fun s ↦ ?_⟩
  rw [lqgClosedLoopMatrix_def, fromBlocks_mulVec_sumElim]
  refine hasDerivAt_pi.2 fun q ↦ ?_
  cases q with
  | inl i =>
    refine ((hasDerivAt_pi.1 (hx s)) i).congr_deriv ?_
    have hcalc : A *ᵥ x s - (B * K_fb) *ᵥ xHat s = A *ᵥ x s + (-B * K_fb) *ᵥ xHat s := by
      rw [Matrix.neg_mul, Matrix.neg_mulVec, sub_eq_add_neg]
    exact congrFun hcalc i
  | inr i =>
    refine ((hasDerivAt_pi.1 (hxHat s)) i).congr_deriv ?_
    have hcalc :
        (A - B * K_fb) *ᵥ xHat s + (H * C) *ᵥ (x s - xHat s) =
          (H * C) *ᵥ x s + (A - B * K_fb - H * C) *ᵥ xHat s := by
      simp only [Matrix.mulVec_sub, Matrix.sub_mulVec]
      abel
    exact congrFun hcalc i

end LQGSeparation

/-! ### Section 4: Integral-Augmented Linear Systems & CARE Stabilization -/

section IntegralAugmentation

/-- Integral-augmented state matrix `fromBlocks A 0 C 0 : Matrix (n ⊕ p) (n ⊕ p) R`. -/
def integralAugmentA {n p R : Type*} [Zero R]
    (A : Matrix n n R) (C : Matrix p n R) : Matrix (n ⊕ p) (n ⊕ p) R :=
  fromBlocks A 0 C 0

/-- Definitional formula for `Matrix.integralAugmentA`. -/
theorem integralAugmentA_def {n p R : Type*} [Zero R]
    (A : Matrix n n R) (C : Matrix p n R) :
    integralAugmentA A C = fromBlocks A 0 C 0 := rfl

/-- Entrywise evaluation of `Matrix.integralAugmentA`. -/
@[simp, grind =]
lemma integralAugmentA_apply {n p R : Type*} [Zero R]
    (A : Matrix n n R) (C : Matrix p n R) (i j : n ⊕ p) :
    integralAugmentA A C i j = fromBlocks A 0 C 0 i j := rfl

/-- Integral-augmented input matrix `fromRows B 0 : Matrix (n ⊕ p) m R`. -/
def integralAugmentB {n m R : Type*} [Zero R]
    (B : Matrix n m R) (p : Type*) : Matrix (n ⊕ p) m R :=
  fromRows B 0

/-- Definitional formula for `Matrix.integralAugmentB`. -/
theorem integralAugmentB_def {n m R : Type*} [Zero R]
    (B : Matrix n m R) (p : Type*) :
    integralAugmentB B p = fromRows B 0 := rfl

/-- Entrywise evaluation of `Matrix.integralAugmentB`. -/
@[simp, grind =]
lemma integralAugmentB_apply {n m R : Type*} [Zero R]
    (B : Matrix n m R) (p : Type*) (i : n ⊕ p) (j : m) :
    integralAugmentB B p i j = fromRows B 0 i j := rfl

/-- **Controllability of integral-augmented Brunovsky chains**: for every `r > 0`, the
integral-augmented `r`-th order Brunovsky integrator chain `(integralAugmentA (brunovskyA r)
(brunovskyCRow r), integralAugmentB (brunovskyBCol r) (Fin 1))` is controllable. -/
theorem isControllable_integralAugment_brunovsky (r : ℕ) (hr : 0 < r) :
    IsControllable
      (integralAugmentA (brunovskyA r) (brunovskyCRow r))
      (integralAugmentB (brunovskyBCol r) (Fin 1)) := by
  rw [isControllable_real_iff_pbh]
  intro lam v hv hAv hBv
  let x : Fin r → ℂ := fun i ↦ v (Sum.inl i)
  let η : ℂ := v (Sum.inr 0)
  have hBv0 :
      ((integralAugmentB (brunovskyBCol r) (Fin 1))ᵀ.map (algebraMap ℝ ℂ) *ᵥ v) 0 = 0 :=
    congrFun hBv 0
  have hxr_sub : x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = 0 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one] at hBv0
    have hsum :
        ∑ i : Fin r,
            ((integralAugmentB (brunovskyBCol r) (Fin 1))ᵀ.map (algebraMap ℝ ℂ) 0 (Sum.inl i)) *
              v (Sum.inl i) =
          x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
      rw [Finset.sum_eq_single ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩]
      · have hidx : r - 1 + 1 = r := Nat.sub_add_cancel hr
        simp [x, integralAugmentB_apply, brunovskyBCol_apply, hidx]
      · intro j _ hj
        have hj1 : j.val ≠ r - 1 := fun h1 ↦ hj (Fin.ext h1)
        have hne : j.val + 1 ≠ r := by omega
        simp [integralAugmentB_apply, brunovskyBCol_apply, hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hzero_inr :
        ((integralAugmentB (brunovskyBCol r) (Fin 1))ᵀ.map (algebraMap ℝ ℂ) 0 (Sum.inr 0)) *
            v (Sum.inr 0) = 0 := by
      simp [integralAugmentB_apply]
    rw [hsum, hzero_inr, add_zero] at hBv0
    exact hBv0
  have hx_step : ∀ k : ℕ, (hk : k + 1 < r) →
      x ⟨k, Nat.lt_of_succ_lt hk⟩ = lam * x ⟨k + 1, hk⟩ := by
    intro k hk
    have hrow := congrFun hAv (Sum.inl ⟨k + 1, hk⟩)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one] at hrow
    have hsum :
        ∑ j : Fin r,
            ((integralAugmentA (brunovskyA r) (brunovskyCRow r))ᵀ.map (algebraMap ℝ ℂ)
              (Sum.inl ⟨k + 1, hk⟩) (Sum.inl j)) * v (Sum.inl j) =
          x ⟨k, Nat.lt_of_succ_lt hk⟩ := by
      rw [Finset.sum_eq_single ⟨k, Nat.lt_of_succ_lt hk⟩]
      · simp [x, integralAugmentA_apply, brunovskyA_apply]
      · intro j _ hj
        have hj1 : j.val ≠ k := fun h1 ↦ hj (Fin.ext h1)
        simp [integralAugmentA_apply, brunovskyA_apply, hj1]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hC0 :
        ((integralAugmentA (brunovskyA r) (brunovskyCRow r))ᵀ.map (algebraMap ℝ ℂ)
            (Sum.inl ⟨k + 1, hk⟩) (Sum.inr 0)) * v (Sum.inr 0) = 0 := by
      simp [integralAugmentA_apply, brunovskyCRow_apply]
    rw [hsum, hC0, add_zero] at hrow
    simpa [x, Pi.smul_apply, smul_eq_mul] using hrow
  have hx_zero_of_sub : ∀ d : ℕ, (hd : d < r) → x ⟨r - 1 - d, by omega⟩ = 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hxr_sub
    | succ d ih =>
      intro hd
      have hk : (r - 1 - (d + 1)) + 1 < r := by omega
      have heq := hx_step (r - 1 - (d + 1)) hk
      have hidx : (⟨(r - 1 - (d + 1)) + 1, hk⟩ : Fin r) = ⟨r - 1 - d, by omega⟩ := by
        ext
        dsimp
        omega
      rw [hidx, ih (by omega), mul_zero] at heq
      exact heq
  have hx_all : ∀ i : Fin r, x i = 0 := by
    intro i
    have h := hx_zero_of_sub (r - 1 - i.val) (by omega)
    have hidx : (⟨r - 1 - (r - 1 - i.val), by omega⟩ : Fin r) = i := by
      ext
      dsimp
      omega
    rwa [hidx] at h
  have hη : η = 0 := by
    have hrow0 := congrFun hAv (Sum.inl ⟨0, hr⟩)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one] at hrow0
    have hsum0 :
        ∑ j : Fin r,
            ((integralAugmentA (brunovskyA r) (brunovskyCRow r))ᵀ.map (algebraMap ℝ ℂ)
              (Sum.inl ⟨0, hr⟩) (Sum.inl j)) * v (Sum.inl j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [integralAugmentA_apply, brunovskyA_apply]
    have hC0 :
        ((integralAugmentA (brunovskyA r) (brunovskyCRow r))ᵀ.map (algebraMap ℝ ℂ)
            (Sum.inl ⟨0, hr⟩) (Sum.inr 0)) * v (Sum.inr 0) = η := by
      simp [η, integralAugmentA_apply, brunovskyCRow_apply]
    rw [hsum0, zero_add, hC0] at hrow0
    have hx0 : x ⟨0, hr⟩ = 0 := hx_all ⟨0, hr⟩
    simpa [x, hx0, Pi.smul_apply, smul_eq_mul] using hrow0
  apply hv
  ext q
  rcases q with i | j
  · exact hx_all i
  · rw [Fin.fin_one_eq_zero j]
    exact hη

/-- **Observability of integral-augmented systems with integrator state readout**: if `(A, C)` is
observable, then `(integralAugmentA A C, fromBlocks C 0 0 1)` is observable. -/
theorem isObservable_integralAugment_full
    {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} (hobs : IsObservable A C) :
    IsObservable (integralAugmentA A C) (fromBlocks C 0 0 (1 : Matrix p p ℝ)) := by
  rw [isObservable_real_iff_pbh]
  intro lam v hv hAv hCv
  let x : n → ℂ := fun i ↦ v (Sum.inl i)
  let y : p → ℂ := fun j ↦ v (Sum.inr j)
  have hv_eq : v = Sum.elim x y := by
    ext q
    rcases q with i | j <;> rfl
  rw [hv_eq, integralAugmentA_def, Matrix.fromBlocks_map] at hAv
  rw [fromBlocks_mulVec_sumElim] at hAv
  rw [hv_eq, Matrix.fromBlocks_map] at hCv
  rw [fromBlocks_mulVec_sumElim] at hCv
  have hCx : (C.map (algebraMap ℝ ℂ)) *ᵥ x = 0 := by
    ext i
    simpa using congrFun hCv (Sum.inl i)
  have hy : y = 0 := by
    ext j
    simpa using congrFun hCv (Sum.inr j)
  have hAx : (A.map (algebraMap ℝ ℂ)) *ᵥ x = lam • x := by
    ext i
    simpa using congrFun hAv (Sum.inl i)
  have hx : x = 0 := by
    by_contra hx0
    exact (isObservable_real_iff_pbh.mp hobs lam x hx0 hAx) hCx
  apply hv
  rw [hv_eq, hx, hy]
  ext q
  rcases q with i | j <;> simp

/-- **Unique stabilizing positive definite CARE solution for integral-augmented Brunovsky chains**:
for `0 < r`, `Q.PosDef`, and `R.PosDef`, there exists a unique `P.PosDef` solving
`IsContinuousARE (integralAugmentA (brunovskyA r) (brunovskyCRow r))
(integralAugmentB (brunovskyBCol r) (Fin 1)) R Q P`, and every such solution is stabilizing
(`IsStabilizingCARE`). -/
theorem existsUnique_posDef_isContinuousARE_integralAugment_brunovsky
    (r : ℕ) (hr : 0 < r)
    {Q : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) :
    (∃! P : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℝ, P.PosDef ∧
      IsContinuousARE
        (integralAugmentA (brunovskyA r) (brunovskyCRow r))
        (integralAugmentB (brunovskyBCol r) (Fin 1)) R Q P) ∧
    ∀ P : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℝ, P.PosDef →
      IsContinuousARE
        (integralAugmentA (brunovskyA r) (brunovskyCRow r))
        (integralAugmentB (brunovskyBCol r) (Fin 1)) R Q P →
      IsStabilizingCARE
        (integralAugmentA (brunovskyA r) (brunovskyCRow r))
        (integralAugmentB (brunovskyBCol r) (Fin 1)) R Q P := by
  obtain ⟨G, hG⟩ := hQ.exists_generalLinearGroup_mul_transpose_eq
  set CQ : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℝ :=
    (G : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℝ)ᵀ
  have hCQ_mul : CQᵀ * CQ = Q := by
    dsimp only [CQ]
    rw [Matrix.transpose_transpose]
    exact hG
  have hCQ_unit : IsUnit CQ.det := by
    dsimp only [CQ]
    rw [Matrix.det_transpose]
    exact (Matrix.GeneralLinearGroup.det G).isUnit
  have hstab :
      IsContinuousStabilizable
        (integralAugmentA (brunovskyA r) (brunovskyCRow r))
        (integralAugmentB (brunovskyBCol r) (Fin 1)) :=
    (isControllable_integralAugment_brunovsky r hr).isContinuousStabilizable
  have hobs :
      IsObservable (integralAugmentA (brunovskyA r) (brunovskyCRow r)) CQ :=
    isObservable_of_isUnit_det _ CQ hCQ_unit
  simpa only [hCQ_mul] using existsUnique_posDef_isContinuousARE_of_isObservable hR hstab hobs

end IntegralAugmentation

/-! ### Section 5: Concrete `Fin 2` Positive and Sharpness Witnesses -/

section FinTwoWitnesses

private lemma isHurwitzStable_neg_one_fin_two :
    (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable := by
  rw [isHurwitzStable_iff]
  intro z hz
  have hupper : (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).BlockTriangular id := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hchar : (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly = (X + C 1) ^ 2 := by
    rw [Matrix.charpoly_of_isUpperTriangular _ hupper, Fin.prod_univ_two]
    simp [sub_eq_add_neg]; ring
  rw [hchar, map_pow, map_add, aeval_X, map_one, pow_eq_zero_iff (by norm_num)] at hz
  have hre := congrArg Complex.re (eq_neg_of_add_eq_zero_left hz)
  norm_num at hre; linarith

private lemma isHurwitzStable_upperNegOne_fin_two :
    (!![(-1 : ℝ), 1; 0, -1]).IsHurwitzStable := by
  rw [isHurwitzStable_iff]
  intro z hz
  have hupper : (!![(-1 : ℝ), 1; 0, -1]).BlockTriangular id := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hchar : (!![(-1 : ℝ), 1; 0, -1]).charpoly = (X + C 1) ^ 2 := by
    rw [Matrix.charpoly_of_isUpperTriangular _ hupper, Fin.prod_univ_two]
    simp [sub_eq_add_neg]; ring
  rw [hchar, map_pow, map_add, aeval_X, map_one, pow_eq_zero_iff (by norm_num)] at hz
  have hre := congrArg Complex.re (eq_neg_of_add_eq_zero_left hz)
  norm_num at hre; linarith

/-- **Positive `Fin 2` LQG/LTR witness**: on the double integrator
`A = brunovskyA 2 = !![0, 1; 0, 0]` with `B = 1`, `C = 1`, `K_fb = !![1, 1; 0, 1]`, and
`H₀ = !![1, 1; 0, 1]`:
(1) `(A, B)` is controllable and `(A, C)` is observable;
(2) `A - B * K_fb = -1` and `A - H₀ * C = -1` are Hurwitz stable, and
    `lqgClosedLoopMatrix A B C K_fb H₀` is Hurwitz stable;
(3) the exact Doyle–Stein identity holds at `s = 1` with `H₀`, while no finite gain `H`
    satisfies `doyleSteinFilterGain A C H 1 = B * (mimoTransferFun A B C 1)⁻¹`;
(4) along `H q = q • B`, the loop transfer matrix `observerCompensatorTF Aℂ Bℂ Cℂ Kℂ (Hℂ q) I *
    mimoTransferFun Aℂ Bℂ Cℂ I` converges to `Kℂ * (I • 1 - Aℂ)⁻¹ * Bℂ` at `s = Complex.I`;
(5) the LTR filter CARE has a unique stabilizing `PosDef` solution for every `q : ℝ`;
(6) the integral-augmented `r = 2` Brunovsky system is controllable and admits a unique stabilizing
    `PosDef` CARE solution. -/
theorem loopTransferRecovery_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := brunovskyA 2
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K_fb : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let Aℂ := A.map (algebraMap ℝ ℂ)
    let Bℂ := B.map (algebraMap ℝ ℂ)
    let Cℂ := C.map (algebraMap ℝ ℂ)
    let Kℂ := K_fb.map (algebraMap ℝ ℂ)
    IsControllable A B ∧
    IsObservable A C ∧
    (lqgClosedLoopMatrix A B C K_fb H₀).IsHurwitzStable ∧
    (let Φ := ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A)⁻¹
     let MH := doyleSteinFilterGain A C H₀ 1
     let Δ := 1 + K_fb * Φ * B - K_fb * Φ * MH * C * Φ * B
     IsUnit ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A + B * K_fb + H₀ * C).det ∧
       observerCompensatorTF A B C K_fb H₀ 1 = Δ⁻¹ * K_fb * Φ * MH ∧
       ∀ H : Matrix (Fin 2) (Fin 2) ℝ,
         doyleSteinFilterGain A C H 1 ≠ B * (mimoTransferFun A B C 1)⁻¹) ∧
    Filter.Tendsto
      (fun q : ℝ ↦
        observerCompensatorTF Aℂ Bℂ Cℂ Kℂ ((q • B).map (algebraMap ℝ ℂ)) Complex.I *
          mimoTransferFun Aℂ Bℂ Cℂ Complex.I)
      Filter.atTop
      (𝓝 (Kℂ * (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aℂ)⁻¹ * Bℂ)) ∧
    (∀ q : ℝ, ∃! Ψ : Matrix (Fin 2) (Fin 2) ℝ, Ψ.PosDef ∧
      A * Ψ + Ψ * Aᵀ + (1 + q ^ 2 • (B * 1 * Bᵀ)) - Ψ * Cᵀ * 1⁻¹ * C * Ψ = 0) ∧
    (IsControllable (integralAugmentA (brunovskyA 2) (brunovskyCRow 2))
      (integralAugmentB (brunovskyBCol 2) (Fin 1)) ∧
     ∃! P : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ, P.PosDef ∧
      IsContinuousARE
        (integralAugmentA (brunovskyA 2) (brunovskyCRow 2))
        (integralAugmentB (brunovskyBCol 2) (Fin 1)) 1 1 P) := by
  intro A B C K_fb H₀ Aℂ Bℂ Cℂ Kℂ
  have hctrl : IsControllable A B := isControllable_of_isUnit_det A B (by simp [B])
  have hobs : IsObservable A C := isObservable_of_isUnit_det A C (by simp [C])
  have hAK : A - B * K_fb = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, K_fb, brunovskyA_apply]
  have hAH : A - H₀ * C = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, C, H₀, brunovskyA_apply]
  have hLQG : (lqgClosedLoopMatrix A B C K_fb H₀).IsHurwitzStable :=
    (isHurwitzStable_lqgClosedLoopMatrix_iff A B C K_fb H₀).mpr
      ⟨hAK ▸ isHurwitzStable_neg_one_fin_two, hAH ▸ isHurwitzStable_neg_one_fin_two⟩
  have hDS :
      let Φ := ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A)⁻¹
      let MH := doyleSteinFilterGain A C H₀ 1
      let Δ := 1 + K_fb * Φ * B - K_fb * Φ * MH * C * Φ * B
      IsUnit ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A + B * K_fb + H₀ * C).det ∧
        observerCompensatorTF A B C K_fb H₀ 1 = Δ⁻¹ * K_fb * Φ * MH ∧
        ∀ H : Matrix (Fin 2) (Fin 2) ℝ,
          doyleSteinFilterGain A C H 1 ≠ B * (mimoTransferFun A B C 1)⁻¹ := by
    have hS1_eq : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A = !![1, -1; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, brunovskyA_apply]
    have hS1_det : ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).det = 1 := by
      rw [hS1_eq, Matrix.det_fin_two]; norm_num
    have hΦ_eq : ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A)⁻¹ = !![1, 1; 0, 1] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hS1_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    have hG1_unit : IsUnit (mimoTransferFun A B C 1).det := by
      have hG1_eq : mimoTransferFun A B C 1 = !![1, 1; 0, 1] := by
        rw [mimoTransferFun_def, hΦ_eq]
        ext i j; fin_cases i <;> fin_cases j <;> simp [B, C]
      rw [hG1_eq, Matrix.det_fin_two]
      norm_num
    have hQ_eq :
        1 + C * ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A)⁻¹ * H₀ = !![2, 2; 0, 2] := by
      rw [hΦ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [C, H₀] <;> norm_num
    have hQ_det :
        (1 + C * ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A)⁻¹ * H₀).det = 4 := by
      rw [hQ_eq, Matrix.det_fin_two]; norm_num
    have hQ_inv :
        (1 + C * ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A)⁻¹ * H₀)⁻¹ =
          !![(1 / 2 : ℝ), -(1 / 2); 0, 1 / 2] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hQ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    have hMH_eq :
        doyleSteinFilterGain A C H₀ 1 =
          H₀ * (1 + C * ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A)⁻¹ * H₀)⁻¹ := rfl
    have hΔ_eq :
        1 + K_fb * ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A)⁻¹ * B -
          K_fb * ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A)⁻¹ *
            doyleSteinFilterGain A C H₀ 1 * C *
            ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A)⁻¹ * B =
          !![(3 / 2 : ℝ), 1 / 2; 0, 3 / 2] := by
      rw [hMH_eq, hQ_inv, hΦ_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, C, K_fb, H₀] <;> norm_num
    have hΔ_det :
        (1 + K_fb * ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A)⁻¹ * B -
          K_fb * ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A)⁻¹ *
            doyleSteinFilterGain A C H₀ 1 * C *
            ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A)⁻¹ * B).det = 9 / 4 := by
      rw [hΔ_eq, Matrix.det_fin_two]; norm_num
    have hfact := observerCompensatorTF_eq_doyleStein A B C K_fb H₀ 1
      (isUnit_iff_ne_zero.mpr (by rw [hS1_det]; norm_num))
      (isUnit_iff_ne_zero.mpr (by rw [hQ_det]; norm_num))
      (isUnit_iff_ne_zero.mpr (by rw [hΔ_det]; norm_num))
    exact ⟨hfact.1, hfact.2,
      fun H ↦ doyleSteinFilterGain_ne_mul_mimoTransferFun_inv A B C H 1 hG1_unit⟩
  have hLTR :
      Filter.Tendsto
        (fun q : ℝ ↦
          observerCompensatorTF Aℂ Bℂ Cℂ Kℂ ((q • B).map (algebraMap ℝ ℂ)) Complex.I *
            mimoTransferFun Aℂ Bℂ Cℂ Complex.I)
        Filter.atTop
        (𝓝 (Kℂ * (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aℂ)⁻¹ * Bℂ)) := by
    have hqB : Filter.Tendsto (fun q : ℝ ↦ q⁻¹ • (q • B)) Filter.atTop (𝓝 (B * 1)) := by
      have hev : ∀ᶠ q : ℝ in Filter.atTop, q⁻¹ • (q • B) = B := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
        rw [smul_smul, inv_mul_cancel₀ hq.ne', one_smul]
      simpa using (tendsto_const_nhds (x := B)).congr' (hev.mono fun _ h ↦ h.symm)
    have hIA_eq :
        Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aℂ = !![Complex.I, -1; 0, Complex.I] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Aℂ, A, brunovskyA_apply]
    have hIA_det : (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aℂ).det = -1 := by
      rw [hIA_eq, Matrix.det_fin_two]; simp
    have hsA : IsUnit (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aℂ).det :=
      isUnit_iff_ne_zero.mpr (by rw [hIA_det]; norm_num)
    have hG_eq :
        mimoTransferFun Aℂ Bℂ Cℂ Complex.I =
          (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aℂ)⁻¹ := by
      have hBC : Bℂ = 1 := by simp [Bℂ, B]
      have hCC : Cℂ = 1 := by simp [Cℂ, C]
      rw [mimoTransferFun_def, hBC, hCC, Matrix.one_mul, Matrix.mul_one]
    have hsG : IsUnit (mimoTransferFun Aℂ Bℂ Cℂ Complex.I).det := by
      rw [hG_eq]
      exact IsUnit.of_mul_eq_one (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Aℂ).det
        (Matrix.det_nonsing_inv_mul_det _ hsA)
    exact (tendsto_observerCompensatorTF_mul_mimoTransferFun_atTop A B C K_fb (fun q ↦ q • B)
      (by simp) hqB hsA hsG).2.2
  have hCARE :
      ∀ q : ℝ, ∃! Ψ : Matrix (Fin 2) (Fin 2) ℝ, Ψ.PosDef ∧
        A * Ψ + Ψ * Aᵀ + (1 + q ^ 2 • (B * 1 * Bᵀ)) - Ψ * Cᵀ * 1⁻¹ * C * Ψ = 0 :=
    fun q ↦ (existsUnique_posDef_ltrFilterCARE B PosDef.one PosSemidef.one PosDef.one
      hobs.isContinuousDetectable q).1
  have hAug :
      IsControllable (integralAugmentA (brunovskyA 2) (brunovskyCRow 2))
        (integralAugmentB (brunovskyBCol 2) (Fin 1)) ∧
      ∃! P : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ, P.PosDef ∧
        IsContinuousARE
          (integralAugmentA (brunovskyA 2) (brunovskyCRow 2))
          (integralAugmentB (brunovskyBCol 2) (Fin 1)) 1 1 P :=
    ⟨isControllable_integralAugment_brunovsky 2 (by norm_num),
      (existsUnique_posDef_isContinuousARE_integralAugment_brunovsky 2 (by norm_num)
        PosDef.one PosDef.one).1⟩
  exact ⟨hctrl, hobs, hLQG, hDS, hLTR, hCARE, hAug⟩

/-- **Non-trivial `B ≠ 0` asymptotic filter CARE covariance witness**: for `A = -I₂`, `B = I₂`,
`C = I₂`, and `V₁₀ = V = V₂ = I₂`, the explicit matrix `Ψ q = (-1 + √(2 + q²)) • I₂` is the
unique positive definite filter CARE solution for every `q : ℝ`, satisfies `(q ^ 2)⁻¹ • Ψ q → 0`,
and its filter gain `H q = Ψ q * Cᵀ * V₂⁻¹` achieves
`(q ^ 2)⁻¹ • (H q * V₂ * (H q)ᵀ) → B * V * Bᵀ`. -/
theorem ltrFilterCARE_asymptotic_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ψ : ℝ → ℝ := fun q ↦ -1 + Real.sqrt (2 + q ^ 2)
    let Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦ ψ q • 1
    let H : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦ Ψ q * Cᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
    B ≠ 0 ∧
    (∀ q : ℝ, (Ψ q).PosDef ∧
      A * Ψ q + Ψ q * Aᵀ + (1 + q ^ 2 • (B * 1 * Bᵀ)) - Ψ q * Cᵀ * 1⁻¹ * C * Ψ q = 0 ∧
      ∀ Ψ' : Matrix (Fin 2) (Fin 2) ℝ, Ψ'.PosDef →
        A * Ψ' + Ψ' * Aᵀ + (1 + q ^ 2 • (B * 1 * Bᵀ)) - Ψ' * Cᵀ * 1⁻¹ * C * Ψ' = 0 →
        Ψ' = Ψ q) ∧
    Filter.Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹ • Ψ q) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹ • (H q * 1 * (H q)ᵀ)) Filter.atTop
      (𝓝 (B * 1 * Bᵀ)) := by
  intro A B C ψ Ψ H
  have hBne : B ≠ 0 := fun h ↦ one_ne_zero (congrFun (congrFun h 0) 0)
  have hobs : IsObservable A C := isObservable_of_isUnit_det A C (by simp [C])
  have hψ_pos : ∀ q : ℝ, 0 < ψ q := fun q ↦ by
    have hsq : Real.sqrt (2 + q ^ 2) ^ 2 = 2 + q ^ 2 := Real.sq_sqrt (by positivity)
    have hgt : 1 < Real.sqrt (2 + q ^ 2) :=
      by nlinarith [sq_nonneg q, Real.sqrt_nonneg (2 + q ^ 2)]
    dsimp only [ψ]; linarith
  have hone_inv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_left_inv (Matrix.one_mul 1)
  have hCARE_sol : ∀ q : ℝ, (Ψ q).PosDef ∧
      A * Ψ q + Ψ q * Aᵀ + (1 + q ^ 2 • (B * 1 * Bᵀ)) - Ψ q * Cᵀ * 1⁻¹ * C * Ψ q = 0 := by
    intro q
    refine ⟨PosDef.one.smul (hψ_pos q), ?_⟩
    have hsq : Real.sqrt (2 + q ^ 2) ^ 2 = 2 + q ^ 2 := Real.sq_sqrt (by positivity)
    have hscal : -ψ q + -ψ q + (1 + q ^ 2) - ψ q * ψ q = 0 := by
      dsimp only [ψ]; linarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, C, Ψ, hone_inv] <;>
      simpa using hscal
  have huniq : ∀ q : ℝ, (Ψ q).PosDef ∧
      A * Ψ q + Ψ q * Aᵀ + (1 + q ^ 2 • (B * 1 * Bᵀ)) - Ψ q * Cᵀ * 1⁻¹ * C * Ψ q = 0 ∧
      ∀ Ψ' : Matrix (Fin 2) (Fin 2) ℝ, Ψ'.PosDef →
        A * Ψ' + Ψ' * Aᵀ + (1 + q ^ 2 • (B * 1 * Bᵀ)) - Ψ' * Cᵀ * 1⁻¹ * C * Ψ' = 0 →
        Ψ' = Ψ q := fun q ↦ by
    have hu := (existsUnique_posDef_ltrFilterCARE (A := A) B (V10 := 1) (V := 1) (V2 := 1)
      PosDef.one PosSemidef.one PosDef.one hobs.isContinuousDetectable q).1
    exact ⟨(hCARE_sol q).1, (hCARE_sol q).2, fun Ψ' h1 h2 ↦
      hu.unique ⟨h1, h2⟩ (hCARE_sol q)⟩
  have hlim_scalar : Filter.Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹ * ψ q) Filter.atTop (𝓝 0) := by
    have hbd : ∀ᶠ q : ℝ in Filter.atTop, (q ^ 2)⁻¹ * ψ q ∈ Set.Icc (0 : ℝ) (2 * q⁻¹) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
      have hq_pos : 0 < q := by linarith
      have hsq : Real.sqrt (2 + q ^ 2) ≤ 2 * q := by
        refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
        nlinarith
      have hle : ψ q ≤ 2 * q := by dsimp only [ψ]; linarith
      refine ⟨mul_nonneg (inv_nonneg.mpr (sq_nonneg q)) (hψ_pos q).le, ?_⟩
      calc
        (q ^ 2)⁻¹ * ψ q ≤ (q ^ 2)⁻¹ * (2 * q) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (sq_nonneg q))
        _ = 2 * q⁻¹ := by field_simp [hq_pos.ne']
    have hupper : Filter.Tendsto (fun q : ℝ ↦ 2 * q⁻¹) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)
  have hlim : Filter.Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹ • Ψ q) Filter.atTop (𝓝 0) := by
    have heq : (fun q : ℝ ↦ (q ^ 2)⁻¹ • Ψ q) =
        fun q : ℝ ↦ ((q ^ 2)⁻¹ * ψ q) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      funext q; dsimp only [Ψ]; rw [smul_smul]
    rw [heq]
    simpa only [zero_smul] using
      hlim_scalar.smul (tendsto_const_nhds (x := (1 : Matrix (Fin 2) (Fin 2) ℝ)))
  have hcov :
      Filter.Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹ • (H q * 1 * (H q)ᵀ)) Filter.atTop (𝓝 (B * 1 * Bᵀ)) :=
    tendsto_filterGain_mul_noise_mul_transpose_atTop A B C 1 1 PosDef.one.isHermitian.isSymm Ψ H
      (Filter.Eventually.of_forall fun q ↦ (hCARE_sol q).1.isHermitian.isSymm)
      (Filter.Eventually.of_forall fun q ↦ by simpa only [add_assoc] using (hCARE_sol q).2)
      (Filter.Eventually.of_forall fun _ ↦ rfl) hlim
  exact ⟨hBne, huniq, hlim, hcov⟩

/-- **Sharpness witness for integral augmentation**: on the Hurwitz-stable, controllable, and
observable `Fin 2` system `A = !![-1, 1; 0, -1]`, `B = 1`, `C = !![1, 0; 0, 0]`, the DC transfer
matrix `mimoTransferFun A B C 0` is singular (transmission zero at `s = 0`) and integral
augmentation loses controllability (`¬ IsControllable (integralAugmentA A C)
(integralAugmentB B (Fin 2))`). -/
theorem integralAugment_transmissionZero_sharpness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    A.IsHurwitzStable ∧
    IsControllable A B ∧
    IsObservable A C ∧
    (mimoTransferFun A B C 0).det = 0 ∧
    ¬ IsControllable (integralAugmentA A C) (integralAugmentB B (Fin 2)) := by
  intro A B C
  have hHurw : A.IsHurwitzStable := isHurwitzStable_upperNegOne_fin_two
  have hctrl : IsControllable A B := isControllable_of_isUnit_det A B (by simp [B])
  have hobs : IsObservable A C := by
    rw [isObservable_real_iff_pbh]
    intro lam v hv hAv hCv
    have hv0 : v 0 = 0 := by simpa [C, Matrix.mulVec, dotProduct] using congrFun hCv 0
    have hv1 : v 1 = 0 := by
      have h := congrFun hAv 0
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hv0, mul_zero, zero_add,
        Pi.smul_apply, smul_eq_mul] at h
      simpa using h
    apply hv; ext i; fin_cases i <;> simp [hv0, hv1]
  have hzero : (mimoTransferFun A B C 0).det = 0 := by
    have hrow : ∀ j : Fin 2, mimoTransferFun A B C 0 1 j = 0 := fun j ↦ by
      rw [mimoTransferFun_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
      intro l _
      have hCl : C 1 l = 0 := by fin_cases l <;> rfl
      rw [hCl, zero_mul]
    rw [Matrix.det_fin_two, hrow 0, hrow 1, mul_zero, mul_zero, sub_zero]
  have hnot_ctrl : ¬ IsControllable (integralAugmentA A C) (integralAugmentB B (Fin 2)) := by
    rw [isControllable_real_iff_pbh]
    push Not
    refine ⟨0, Sum.elim 0 ![0, 1], ?_, ?_, ?_⟩
    · intro h; have h1 := congrFun h (Sum.inr 1); simp at h1
    · rw [zero_smul]; ext q; rcases q with i | j
      · fin_cases i <;>
          simp [integralAugmentA_apply, C, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · fin_cases j <;>
          simp [integralAugmentA_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · ext j; fin_cases j <;>
        simp [integralAugmentB_apply, B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  exact ⟨hHurw, hctrl, hobs, hzero, hnot_ctrl⟩

end FinTwoWitnesses

end Matrix
