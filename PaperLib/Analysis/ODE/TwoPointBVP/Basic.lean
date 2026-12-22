/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Order.ProjIcc
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.ODE.Gronwall

/-!
# Higher-Order Scalar Linear Two-Point Boundary Value Problems

Theory of $n$-th order scalar linear differential operators on compact intervals $[a, b]$
($a < b$, $0 < n$), two-point linear boundary functionals, companion-system reduction with global
Dyson-propagator initial-value solutions, two-sided Grönwall uniqueness on compact subintervals,
the Fredholm determinant criterion for unique solvability of inhomogeneous two-point boundary
value problems, basis independence of the characteristic determinant, and the necessary full-rank
condition on the augmented boundary coefficient matrix.

## Main declarations

* Differential operators: `ODE.LinearDiffOp`, `ODE.LinearDiffOp.applyWithin`,
  `ODE.LinearDiffOp.apply`, and linearity lemmas `ODE.LinearDiffOp.applyWithin_zero`,
  `ODE.LinearDiffOp.applyWithin_add`, `ODE.LinearDiffOp.applyWithin_smul`,
  `ODE.LinearDiffOp.applyWithin_sub`, `ODE.LinearDiffOp.applyWithin_sum`,
  `ODE.LinearDiffOp.apply_zero`, `ODE.LinearDiffOp.apply_add`, `ODE.LinearDiffOp.apply_smul`,
  `ODE.LinearDiffOp.apply_sub`, `ODE.LinearDiffOp.apply_sum`.
* Two-point boundary conditions: `ODE.TwoPointBC`, `ODE.TwoPointBC.evalWithin`,
  `ODE.TwoPointBC.eval`, `ODE.TwoPointBC.evalLinear`, `ODE.TwoPointBC.coeffMatrix`, and
  linearity lemmas `ODE.TwoPointBC.eval_zero`, `ODE.TwoPointBC.eval_add`,
  `ODE.TwoPointBC.eval_smul`, `ODE.TwoPointBC.eval_sub`, `ODE.TwoPointBC.eval_sum`.
* Solution predicates: `ODE.IsLinearBVPSol`, `ODE.HomBVPUnique`, `ODE.IsHomDiffSol`.
* Companion reduction and IVP calculus: `ODE.companionOp`, `ODE.continuous_companionOp`,
  `ODE.ivpSol`, `ODE.contDiff_ivpSol`, `ODE.iteratedDeriv_ivpSol_lt`,
  `ODE.iteratedDeriv_ivpSol_top`, `ODE.iteratedDeriv_ivpSol_initial`,
  `ODE.applyWithin_ivpSol_Icc`, `ODE.eqOn_zero_of_contDiffOn_applyWithin_eq_zero`,
  `ODE.eqOn_ivpSol_of_contDiffOn`.
* Determinant criterion, basis independence, and rank necessity: `ODE.ivpBasis`,
  `ODE.isHomDiffSol_ivpBasis`, `ODE.linearIndependent_ivpBasis`,
  `ODE.exists_coeffs_of_isHomDiffSol`, `ODE.homBVPUnique_iff_det_ne_zero`,
  `ODE.det_ne_zero_iff_of_basis`, `ODE.existsUnique_inhomBVP_iff_det_ne_zero`,
  `ODE.rank_coeffMatrix_eq_of_homBVPUnique`.
* Examples: `ODE.dirichletOp`, `ODE.dirichletBC`, `ODE.homBVPUnique_dirichlet`,
  `ODE.antiperiodicMixedBC`, `ODE.rank_coeffMatrix_antiperiodicMixedBC`,
  `ODE.not_homBVPUnique_antiperiodicMixedBC`.

## References

* Alberto Cabada, Lucía López-Somoza, Mouhcine Yousfi, *Green's function related to a n order
  linear differential equation coupled to arbitrary linear non local boundary conditions*,
  arXiv:2107.05006 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Matrix Topology

namespace ODE

/-! ### 1. Higher-Order Scalar Linear Differential Operators -/

/-- A monic $n$-th order scalar linear differential operator
$L u(t) = u^{(n)}(t) + \sum_{j=0}^{n-1} p_j(t) u^{(j)}(t)$ on a compact interval $[a, b]$ with
$a < b$, $0 < n$, and continuous coefficients $p_j \in C([a, b], \mathbb{R})$. -/
@[ext]
structure LinearDiffOp (a b : ℝ) (n : ℕ) where
  hab : a < b
  hn : 0 < n
  /-- Lower-order continuous coefficients $p_j \in C([a, b], \mathbb{R})$ for $0 \le j < n$. -/
  coeff : Fin n → C(Set.Icc a b, ℝ)

namespace LinearDiffOp

variable {a b : ℝ} {n : ℕ}

/-- Evaluation of `L` on `u : ℝ → ℝ` within a set `s : Set ℝ` at `t : ℝ`, extending the
coefficients constantly outside `[a, b]` via `Set.projIcc`. -/
noncomputable def applyWithin (L : LinearDiffOp a b n) (u : ℝ → ℝ) (s : Set ℝ) (t : ℝ) : ℝ :=
  iteratedDerivWithin n u s t +
    ∑ j : Fin n, L.coeff j (Set.projIcc a b L.hab.le t) * iteratedDerivWithin j u s t

/-- Evaluation of `L` on `u : ℝ → ℝ` at `t : ℝ` using global iterated derivatives. -/
noncomputable def apply (L : LinearDiffOp a b n) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv n u t +
    ∑ j : Fin n, L.coeff j (Set.projIcc a b L.hab.le t) * iteratedDeriv j u t

/-- Definitional formula for `LinearDiffOp.applyWithin`. -/
theorem applyWithin_def (L : LinearDiffOp a b n) (u : ℝ → ℝ) (s : Set ℝ) (t : ℝ) :
    L.applyWithin u s t = iteratedDerivWithin n u s t +
      ∑ j : Fin n, L.coeff j (Set.projIcc a b L.hab.le t) * iteratedDerivWithin j u s t :=
  rfl

/-- Definitional formula for `LinearDiffOp.apply`. -/
theorem apply_def (L : LinearDiffOp a b n) (u : ℝ → ℝ) (t : ℝ) :
    L.apply u t = iteratedDeriv n u t +
      ∑ j : Fin n, L.coeff j (Set.projIcc a b L.hab.le t) * iteratedDeriv j u t :=
  rfl

/-- Pointwise evaluation of `LinearDiffOp.applyWithin` on `t ∈ [a, b]`. -/
theorem applyWithin_apply (L : LinearDiffOp a b n) (u : ℝ → ℝ) (s : Set ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    L.applyWithin u s t = iteratedDerivWithin n u s t +
      ∑ j : Fin n, L.coeff j ⟨t, ht⟩ * iteratedDerivWithin j u s t := by
  simp [applyWithin_def, Set.projIcc_of_mem L.hab.le ht]

/-- Pointwise evaluation of `LinearDiffOp.apply` on `t ∈ [a, b]`. -/
theorem apply_apply (L : LinearDiffOp a b n) (u : ℝ → ℝ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    L.apply u t = iteratedDeriv n u t +
      ∑ j : Fin n, L.coeff j ⟨t, ht⟩ * iteratedDeriv j u t := by
  simp [apply_def, Set.projIcc_of_mem L.hab.le ht]

@[simp]
theorem applyWithin_univ (L : LinearDiffOp a b n) (u : ℝ → ℝ) (t : ℝ) :
    L.applyWithin u Set.univ t = L.apply u t := by
  simp [applyWithin_def, apply_def]

theorem applyWithin_eq_apply (L : LinearDiffOp a b n) {u : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffOn ℝ s) (ht : t ∈ s) (hu : ContDiffAt ℝ n u t) :
    L.applyWithin u s t = L.apply u t := by
  rw [applyWithin_def, apply_def, iteratedDerivWithin_eq_iteratedDeriv hs hu ht]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv hs (hu.of_le (by exact_mod_cast j.isLt.le)) ht]

theorem applyWithin_congr (L : LinearDiffOp a b n) {u v : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (huv : Set.EqOn u v s) (ht : t ∈ s) :
    L.applyWithin u s t = L.applyWithin v s t := by
  rw [applyWithin_def, applyWithin_def, iteratedDerivWithin_congr huv ht]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDerivWithin_congr huv ht]

@[simp]
theorem applyWithin_zero (L : LinearDiffOp a b n) (s : Set ℝ) (t : ℝ) :
    L.applyWithin 0 s t = 0 := by
  simp [applyWithin_def]

theorem applyWithin_add (L : LinearDiffOp a b n) {u v : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (ht : t ∈ s) (hs : UniqueDiffOn ℝ s) (hu : ContDiffWithinAt ℝ n u s t)
    (hv : ContDiffWithinAt ℝ n v s t) :
    L.applyWithin (u + v) s t = L.applyWithin u s t + L.applyWithin v s t := by
  simp only [applyWithin_def]
  rw [iteratedDerivWithin_add ht hs hu hv]
  have hsum :
      (∑ j : Fin n, L.coeff j (Set.projIcc a b L.hab.le t) * iteratedDerivWithin j (u + v) s t) =
      (∑ j : Fin n, L.coeff j (Set.projIcc a b L.hab.le t) * iteratedDerivWithin j u s t) +
      (∑ j : Fin n, L.coeff j (Set.projIcc a b L.hab.le t) * iteratedDerivWithin j v s t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (j : ℕ) ≤ n := j.isLt.le
    rw [iteratedDerivWithin_add ht hs (hu.of_le (by exact_mod_cast hj))
      (hv.of_le (by exact_mod_cast hj)), mul_add]
  rw [hsum]
  ring

theorem applyWithin_smul (L : LinearDiffOp a b n) (c : ℝ) (u : ℝ → ℝ) (s : Set ℝ) (t : ℝ) :
    L.applyWithin (c • u) s t = c * L.applyWithin u s t := by
  simp only [applyWithin_def, iteratedDerivWithin_const_smul_field, smul_eq_mul, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem applyWithin_neg (L : LinearDiffOp a b n) (u : ℝ → ℝ) (s : Set ℝ) (t : ℝ) :
    L.applyWithin (-u) s t = -L.applyWithin u s t := by
  simp only [applyWithin_def, iteratedDerivWithin_neg, mul_neg, Finset.sum_neg_distrib]
  ring

theorem applyWithin_sub (L : LinearDiffOp a b n) {u v : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (ht : t ∈ s) (hs : UniqueDiffOn ℝ s) (hu : ContDiffWithinAt ℝ n u s t)
    (hv : ContDiffWithinAt ℝ n v s t) :
    L.applyWithin (u - v) s t = L.applyWithin u s t - L.applyWithin v s t := by
  have hv' : ContDiffWithinAt ℝ n (-v) s t := hv.neg
  rw [sub_eq_add_neg, applyWithin_add L ht hs hu hv', applyWithin_neg, ← sub_eq_add_neg]

theorem applyWithin_sum (L : LinearDiffOp a b n) {ι : Type*} (I : Finset ι)
    (u : ι → ℝ → ℝ) {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (hs : UniqueDiffOn ℝ s)
    (hu : ∀ i ∈ I, ContDiffWithinAt ℝ n (u i) s t) :
    L.applyWithin (∑ i ∈ I, u i) s t = ∑ i ∈ I, L.applyWithin (u i) s t := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i sI hi ih =>
    rw [Finset.forall_mem_insert] at hu
    have hsum : (∑ x ∈ sI, u x) = fun y ↦ ∑ x ∈ sI, u x y := by
      ext y
      simp
    rw [Finset.sum_insert hi, hsum, applyWithin_add L ht hs hu.1 (ContDiffWithinAt.sum hu.2),
      ← hsum, ih hu.2, Finset.sum_insert hi]

@[simp]
theorem apply_zero (L : LinearDiffOp a b n) (t : ℝ) : L.apply 0 t = 0 := by
  rw [← applyWithin_univ, applyWithin_zero]

theorem apply_add (L : LinearDiffOp a b n) {u v : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ n u t) (hv : ContDiffAt ℝ n v t) :
    L.apply (u + v) t = L.apply u t + L.apply v t := by
  simpa only [← applyWithin_univ] using
    applyWithin_add L (Set.mem_univ t) uniqueDiffOn_univ hu.contDiffWithinAt hv.contDiffWithinAt

theorem apply_smul (L : LinearDiffOp a b n) (c : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    L.apply (c • u) t = c * L.apply u t := by
  simpa only [← applyWithin_univ] using applyWithin_smul L c u Set.univ t

theorem apply_neg (L : LinearDiffOp a b n) (u : ℝ → ℝ) (t : ℝ) :
    L.apply (-u) t = -L.apply u t := by
  simpa only [← applyWithin_univ] using applyWithin_neg L u Set.univ t

theorem apply_sub (L : LinearDiffOp a b n) {u v : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ n u t) (hv : ContDiffAt ℝ n v t) :
    L.apply (u - v) t = L.apply u t - L.apply v t := by
  simpa only [← applyWithin_univ] using
    applyWithin_sub L (Set.mem_univ t) uniqueDiffOn_univ hu.contDiffWithinAt hv.contDiffWithinAt

theorem apply_sum (L : LinearDiffOp a b n) {ι : Type*} (I : Finset ι)
    (u : ι → ℝ → ℝ) {t : ℝ} (hu : ∀ i ∈ I, ContDiffAt ℝ n (u i) t) :
    L.apply (∑ i ∈ I, u i) t = ∑ i ∈ I, L.apply (u i) t := by
  simpa only [← applyWithin_univ] using
    applyWithin_sum L I u (Set.mem_univ t) uniqueDiffOn_univ fun i hi ↦ (hu i hi).contDiffWithinAt

end LinearDiffOp

/-! ### 2. Two-Point Linear Boundary Conditions -/

/-- Two-point linear boundary functionals
$B_i(u) = \sum_{j=0}^{n-1} (\alpha_{ij} u^{(j)}(a) + \beta_{ij} u^{(j)}(b))$ ($0 \le i < n$) on a
compact interval $[a, b]$. -/
@[ext]
structure TwoPointBC (a b : ℝ) (n : ℕ) where
  /-- Left endpoint boundary coefficient matrix $(\alpha_{ij})$. -/
  alpha : Fin n → Fin n → ℝ
  /-- Right endpoint boundary coefficient matrix $(\beta_{ij})$. -/
  beta : Fin n → Fin n → ℝ

namespace TwoPointBC

variable {a b : ℝ} {n : ℕ}

/-- Evaluation of `B` on `u : ℝ → ℝ` using derivatives within `[a, b]` at `a` and `b`. -/
noncomputable def evalWithin (B : TwoPointBC a b n) (u : ℝ → ℝ) : Fin n → ℝ :=
  fun i ↦ ∑ j : Fin n,
    (B.alpha i j * iteratedDerivWithin j u (Set.Icc a b) a +
     B.beta i j * iteratedDerivWithin j u (Set.Icc a b) b)

/-- Evaluation of `B` on `u : ℝ → ℝ` using global iterated derivatives at `a` and `b`. -/
noncomputable def eval (B : TwoPointBC a b n) (u : ℝ → ℝ) : Fin n → ℝ :=
  fun i ↦ ∑ j : Fin n, (B.alpha i j * iteratedDeriv j u a + B.beta i j * iteratedDeriv j u b)

/-- Underlying linear boundary operator acting on pairs of boundary jets
`(u(a), ..., u^{(n-1)}(a))` and `(u(b), ..., u^{(n-1)}(b))`. -/
def evalLinear (B : TwoPointBC a b n) : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (Fin n → ℝ) where
  toFun p i := ∑ j : Fin n, (B.alpha i j * p.1 j + B.beta i j * p.2 j)
  map_add' p q := by
    ext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  map_smul' c p := by
    ext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- The $n \times 2n$ augmented boundary coefficient matrix $[\alpha \mid \beta]$. -/
def coeffMatrix (B : TwoPointBC a b n) : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromCols (Matrix.of B.alpha) (Matrix.of B.beta)

/-- Definitional formula for `TwoPointBC.evalWithin`. -/
theorem evalWithin_def (B : TwoPointBC a b n) (u : ℝ → ℝ) :
    B.evalWithin u = fun i ↦ ∑ j : Fin n,
      (B.alpha i j * iteratedDerivWithin j u (Set.Icc a b) a +
       B.beta i j * iteratedDerivWithin j u (Set.Icc a b) b) :=
  rfl

/-- Coordinate evaluation of `TwoPointBC.evalWithin`. -/
theorem evalWithin_apply (B : TwoPointBC a b n) (u : ℝ → ℝ) (i : Fin n) :
    B.evalWithin u i = ∑ j : Fin n,
      (B.alpha i j * iteratedDerivWithin j u (Set.Icc a b) a +
       B.beta i j * iteratedDerivWithin j u (Set.Icc a b) b) :=
  rfl

/-- Definitional formula for `TwoPointBC.eval`. -/
theorem eval_def (B : TwoPointBC a b n) (u : ℝ → ℝ) :
    B.eval u = fun i ↦ ∑ j : Fin n,
      (B.alpha i j * iteratedDeriv j u a + B.beta i j * iteratedDeriv j u b) :=
  rfl

/-- Coordinate evaluation of `TwoPointBC.eval`. -/
theorem eval_apply (B : TwoPointBC a b n) (u : ℝ → ℝ) (i : Fin n) :
    B.eval u i = ∑ j : Fin n,
      (B.alpha i j * iteratedDeriv j u a + B.beta i j * iteratedDeriv j u b) :=
  rfl

@[simp]
theorem evalLinear_apply (B : TwoPointBC a b n) (p : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    B.evalLinear p i = ∑ j : Fin n, (B.alpha i j * p.1 j + B.beta i j * p.2 j) :=
  rfl

/-- Definitional formula for `TwoPointBC.coeffMatrix`. -/
theorem coeffMatrix_def (B : TwoPointBC a b n) :
    B.coeffMatrix = Matrix.fromCols (Matrix.of B.alpha) (Matrix.of B.beta) :=
  rfl

@[simp]
theorem coeffMatrix_apply_inl (B : TwoPointBC a b n) (i j : Fin n) :
    B.coeffMatrix i (Sum.inl j) = B.alpha i j :=
  rfl

@[simp]
theorem coeffMatrix_apply_inr (B : TwoPointBC a b n) (i j : Fin n) :
    B.coeffMatrix i (Sum.inr j) = B.beta i j :=
  rfl

theorem evalWithin_eq_evalLinear (B : TwoPointBC a b n) (u : ℝ → ℝ) :
    B.evalWithin u = B.evalLinear
      (fun j ↦ iteratedDerivWithin j u (Set.Icc a b) a,
       fun j ↦ iteratedDerivWithin j u (Set.Icc a b) b) :=
  rfl

theorem eval_eq_evalLinear (B : TwoPointBC a b n) (u : ℝ → ℝ) :
    B.eval u = B.evalLinear (fun j ↦ iteratedDeriv j u a, fun j ↦ iteratedDeriv j u b) :=
  rfl

theorem coeffMatrix_mulVec (B : TwoPointBC a b n) (ya yb : Fin n → ℝ) :
    B.coeffMatrix *ᵥ Sum.elim ya yb = B.evalLinear (ya, yb) := by
  ext i
  rw [coeffMatrix_def, Matrix.fromCols_mulVec_sumElim]
  simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

theorem evalWithin_eq_eval (B : TwoPointBC a b n) (hab : a < b) {u : ℝ → ℝ}
    (ha : ContDiffAt ℝ n u a) (hb : ContDiffAt ℝ n u b) :
    B.evalWithin u = B.eval u := by
  ext i
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (j : ℕ∞ω) ≤ n := Nat.cast_le.mpr j.isLt.le
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) (ha.of_le hj)
      (left_mem_Icc.mpr hab.le),
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) (hb.of_le hj)
      (right_mem_Icc.mpr hab.le)]

theorem evalWithin_congr (B : TwoPointBC a b n) (hab : a < b) {u v : ℝ → ℝ}
    (huv : Set.EqOn u v (Set.Icc a b)) :
    B.evalWithin u = B.evalWithin v := by
  ext i
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDerivWithin_congr huv (left_mem_Icc.mpr hab.le),
    iteratedDerivWithin_congr huv (right_mem_Icc.mpr hab.le)]

@[simp]
theorem evalWithin_zero (B : TwoPointBC a b n) : B.evalWithin 0 = 0 := by
  ext i
  simp [evalWithin_apply]

theorem evalWithin_add (B : TwoPointBC a b n) (hab : a < b) {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ n u (Set.Icc a b)) (hv : ContDiffOn ℝ n v (Set.Icc a b)) :
    B.evalWithin (u + v) = B.evalWithin u + B.evalWithin v := by
  ext i
  simp only [evalWithin_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (j : ℕ∞ω) ≤ n := Nat.cast_le.mpr j.isLt.le
  have hua := (hu a (left_mem_Icc.mpr hab.le)).of_le hj
  have hva := (hv a (left_mem_Icc.mpr hab.le)).of_le hj
  have hub := (hu b (right_mem_Icc.mpr hab.le)).of_le hj
  have hvb := (hv b (right_mem_Icc.mpr hab.le)).of_le hj
  rw [iteratedDerivWithin_add (left_mem_Icc.mpr hab.le) (uniqueDiffOn_Icc hab) hua hva,
    iteratedDerivWithin_add (right_mem_Icc.mpr hab.le) (uniqueDiffOn_Icc hab) hub hvb]
  ring

theorem evalWithin_smul (B : TwoPointBC a b n) (c : ℝ) (u : ℝ → ℝ) :
    B.evalWithin (c • u) = c • B.evalWithin u := by
  ext i
  simp only [evalWithin_apply, Pi.smul_apply, smul_eq_mul, iteratedDerivWithin_const_smul_field,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem evalWithin_neg (B : TwoPointBC a b n) (u : ℝ → ℝ) :
    B.evalWithin (-u) = -B.evalWithin u := by
  ext i
  simp only [evalWithin_apply, Pi.neg_apply, iteratedDerivWithin_neg, mul_neg]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem evalWithin_sub (B : TwoPointBC a b n) (hab : a < b) {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ n u (Set.Icc a b)) (hv : ContDiffOn ℝ n v (Set.Icc a b)) :
    B.evalWithin (u - v) = B.evalWithin u - B.evalWithin v := by
  have hv' : ContDiffOn ℝ n (-v) (Set.Icc a b) := hv.neg
  rw [sub_eq_add_neg, evalWithin_add B hab hu hv', evalWithin_neg, ← sub_eq_add_neg]

theorem evalWithin_sum (B : TwoPointBC a b n) (hab : a < b) {ι : Type*} (I : Finset ι)
    (u : ι → ℝ → ℝ) (hu : ∀ k ∈ I, ContDiffOn ℝ n (u k) (Set.Icc a b)) :
    B.evalWithin (∑ k ∈ I, u k) = ∑ k ∈ I, B.evalWithin (u k) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert k sI hk ih =>
    rw [Finset.forall_mem_insert] at hu
    have hsum : (∑ x ∈ sI, u x) = fun y ↦ ∑ x ∈ sI, u x y := by
      ext y
      simp
    rw [Finset.sum_insert hk, hsum, evalWithin_add B hab hu.1 (ContDiffOn.sum hu.2), ← hsum,
      ih hu.2, Finset.sum_insert hk]

@[simp]
theorem eval_zero (B : TwoPointBC a b n) : B.eval 0 = 0 := by
  ext i
  simp [eval_apply]

theorem eval_add (B : TwoPointBC a b n) {u v : ℝ → ℝ}
    (hua : ContDiffAt ℝ n u a) (hva : ContDiffAt ℝ n v a)
    (hub : ContDiffAt ℝ n u b) (hvb : ContDiffAt ℝ n v b) :
    B.eval (u + v) = B.eval u + B.eval v := by
  ext i
  simp only [eval_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (j : ℕ∞ω) ≤ n := Nat.cast_le.mpr j.isLt.le
  rw [iteratedDeriv_add (hua.of_le hj) (hva.of_le hj),
    iteratedDeriv_add (hub.of_le hj) (hvb.of_le hj)]
  ring

theorem eval_smul (B : TwoPointBC a b n) (c : ℝ) (u : ℝ → ℝ) :
    B.eval (c • u) = c • B.eval u := by
  ext i
  simp only [eval_apply, Pi.smul_apply, smul_eq_mul, iteratedDeriv_const_smul_field, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem eval_neg (B : TwoPointBC a b n) (u : ℝ → ℝ) :
    B.eval (-u) = -B.eval u := by
  ext i
  simp only [eval_apply, Pi.neg_apply, iteratedDeriv_neg, mul_neg]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem eval_sub (B : TwoPointBC a b n) {u v : ℝ → ℝ}
    (hua : ContDiffAt ℝ n u a) (hva : ContDiffAt ℝ n v a)
    (hub : ContDiffAt ℝ n u b) (hvb : ContDiffAt ℝ n v b) :
    B.eval (u - v) = B.eval u - B.eval v := by
  have hva' : ContDiffAt ℝ n (-v) a := hva.neg
  have hvb' : ContDiffAt ℝ n (-v) b := hvb.neg
  rw [sub_eq_add_neg, eval_add B hua hva' hub hvb', eval_neg, ← sub_eq_add_neg]

theorem eval_sum (B : TwoPointBC a b n) {ι : Type*} (I : Finset ι) (u : ι → ℝ → ℝ)
    (hua : ∀ k ∈ I, ContDiffAt ℝ n (u k) a) (hub : ∀ k ∈ I, ContDiffAt ℝ n (u k) b) :
    B.eval (∑ k ∈ I, u k) = ∑ k ∈ I, B.eval (u k) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert k sI hk ih =>
    rw [Finset.forall_mem_insert] at hua hub
    have hsum : (∑ x ∈ sI, u x) = fun y ↦ ∑ x ∈ sI, u x y := by
      ext y
      simp
    rw [Finset.sum_insert hk, hsum,
      eval_add B hua.1 (ContDiffAt.sum hua.2) hub.1 (ContDiffAt.sum hub.2),
      ← hsum, ih hua.2 hub.2, Finset.sum_insert hk]

end TwoPointBC

/-! ### 3. Boundary Value Problem and Homogeneous Solution Predicates -/

section BVPPredicates

variable {a b : ℝ} {n : ℕ}

/-- A function `u : ℝ → ℝ` is a classical solution of the inhomogeneous two-point boundary value
problem `(L + M) u = σ` on `[a, b]` with boundary condition `B u = h` if `u ∈ C^n([a, b])`,
`(L.applyWithin u (Icc a b) t) + M * u t = σ t` for all `t ∈ [a, b]`, and `B.evalWithin u = h`. -/
def IsLinearBVPSol (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n)
    (σ : C(Set.Icc a b, ℝ)) (h : Fin n → ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ n u (Set.Icc a b) ∧
    (∀ t, (ht : t ∈ Set.Icc a b) → L.applyWithin u (Set.Icc a b) t + M * u t = σ ⟨t, ht⟩) ∧
    B.evalWithin u = h

/-- Definitional expansion of `ODE.IsLinearBVPSol`. -/
theorem isLinearBVPSol_def (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n)
    (σ : C(Set.Icc a b, ℝ)) (h : Fin n → ℝ) (u : ℝ → ℝ) :
    IsLinearBVPSol L M B σ h u ↔
      ContDiffOn ℝ n u (Set.Icc a b) ∧
      (∀ t, (ht : t ∈ Set.Icc a b) → L.applyWithin u (Set.Icc a b) t + M * u t = σ ⟨t, ht⟩) ∧
      B.evalWithin u = h :=
  Iff.rfl

/-- Characterization of `ODE.IsLinearBVPSol` via `Set.projIcc`. -/
theorem isLinearBVPSol_iff (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n)
    (σ : C(Set.Icc a b, ℝ)) (h : Fin n → ℝ) (u : ℝ → ℝ) :
    IsLinearBVPSol L M B σ h u ↔
      ContDiffOn ℝ n u (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b,
        L.applyWithin u (Set.Icc a b) t + M * u t = σ (Set.projIcc a b L.hab.le t)) ∧
      B.evalWithin u = h := by
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine ⟨fun hode t ht ↦ ?_, fun hode t ht ↦ ?_⟩
  · rw [Set.projIcc_of_mem L.hab.le ht]
    exact hode t ht
  · have h1 := hode t ht
    rwa [Set.projIcc_of_mem L.hab.le ht] at h1

/-- Globally `C^n` functions satisfy `ODE.IsLinearBVPSol` when `L.apply` and `B.eval` hold. -/
theorem isLinearBVPSol_of_contDiff {L : LinearDiffOp a b n} {M : ℝ} {B : TwoPointBC a b n}
    {σ : C(Set.Icc a b, ℝ)} {h : Fin n → ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ n u)
    (hode : ∀ t, (ht : t ∈ Set.Icc a b) → L.apply u t + M * u t = σ ⟨t, ht⟩)
    (hbc : B.eval u = h) :
    IsLinearBVPSol L M B σ h u := by
  refine ⟨hu.contDiffOn, fun t ht ↦ ?_, ?_⟩
  · rw [L.applyWithin_eq_apply (uniqueDiffOn_Icc L.hab) ht hu.contDiffAt]
    exact hode t ht
  · rw [B.evalWithin_eq_eval L.hab hu.contDiffAt hu.contDiffAt]
    exact hbc

/-- A function `u : ℝ → ℝ` is a homogeneous solution of `(L + M) u = 0` on `[a, b]` if
`u ∈ C^n([a, b])` and `(L.applyWithin u (Icc a b) t) + M * u t = 0` for all `t ∈ [a, b]`. -/
def IsHomDiffSol (L : LinearDiffOp a b n) (M : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ n u (Set.Icc a b) ∧
    ∀ t ∈ Set.Icc a b, L.applyWithin u (Set.Icc a b) t + M * u t = 0

/-- Definitional expansion of `ODE.IsHomDiffSol`. -/
theorem isHomDiffSol_def (L : LinearDiffOp a b n) (M : ℝ) (u : ℝ → ℝ) :
    IsHomDiffSol L M u ↔
      ContDiffOn ℝ n u (Set.Icc a b) ∧
      ∀ t ∈ Set.Icc a b, L.applyWithin u (Set.Icc a b) t + M * u t = 0 :=
  Iff.rfl

/-- Globally `C^n` functions satisfying `L.apply u t + M * u t = 0` on `[a, b]` belong to
`ODE.IsHomDiffSol`. -/
theorem isHomDiffSol_of_contDiff {L : LinearDiffOp a b n} {M : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ n u) (hode : ∀ t ∈ Set.Icc a b, L.apply u t + M * u t = 0) :
    IsHomDiffSol L M u := by
  refine ⟨hu.contDiffOn, fun t ht ↦ ?_⟩
  rw [L.applyWithin_eq_apply (uniqueDiffOn_Icc L.hab) ht hu.contDiffAt]
  exact hode t ht

theorem isHomDiffSol_zero (L : LinearDiffOp a b n) (M : ℝ) : IsHomDiffSol L M 0 :=
  ⟨contDiffOn_const, fun t _ ↦ by simp⟩

theorem isHomDiffSol_add {L : LinearDiffOp a b n} {M : ℝ} {u v : ℝ → ℝ}
    (hu : IsHomDiffSol L M u) (hv : IsHomDiffSol L M v) :
    IsHomDiffSol L M (u + v) := by
  refine ⟨hu.1.add hv.1, fun t ht ↦ ?_⟩
  rw [L.applyWithin_add ht (uniqueDiffOn_Icc L.hab) (hu.1 t ht) (hv.1 t ht), Pi.add_apply,
    mul_add]
  linarith [hu.2 t ht, hv.2 t ht]

theorem isHomDiffSol_smul {L : LinearDiffOp a b n} {M : ℝ} (c : ℝ) {u : ℝ → ℝ}
    (hu : IsHomDiffSol L M u) :
    IsHomDiffSol L M (c • u) := by
  refine ⟨hu.1.const_smul c, fun t ht ↦ ?_⟩
  rw [L.applyWithin_smul, Pi.smul_apply, smul_eq_mul]
  calc c * L.applyWithin u (Set.Icc a b) t + M * (c * u t)
      = c * (L.applyWithin u (Set.Icc a b) t + M * u t) := by ring
    _ = 0 := mul_eq_zero_of_right c (hu.2 t ht)

theorem isHomDiffSol_neg {L : LinearDiffOp a b n} {M : ℝ} {u : ℝ → ℝ}
    (hu : IsHomDiffSol L M u) :
    IsHomDiffSol L M (-u) := by
  refine ⟨hu.1.neg, fun t ht ↦ ?_⟩
  rw [L.applyWithin_neg, Pi.neg_apply, mul_neg]
  linarith [hu.2 t ht]

theorem isHomDiffSol_sub {L : LinearDiffOp a b n} {M : ℝ} {u v : ℝ → ℝ}
    (hu : IsHomDiffSol L M u) (hv : IsHomDiffSol L M v) :
    IsHomDiffSol L M (u - v) := by
  have hsub : u - v = u + -v := rfl
  rw [hsub]
  exact isHomDiffSol_add hu (isHomDiffSol_neg hv)

theorem isHomDiffSol_sum {L : LinearDiffOp a b n} {M : ℝ} {ι : Type*} (I : Finset ι)
    (u : ι → ℝ → ℝ) (hu : ∀ k ∈ I, IsHomDiffSol L M (u k)) :
    IsHomDiffSol L M (∑ k ∈ I, u k) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using isHomDiffSol_zero L M
  | insert k sI hk ih =>
    rw [Finset.forall_mem_insert] at hu
    rw [Finset.sum_insert hk]
    exact isHomDiffSol_add hu.1 (ih hu.2)

theorem isLinearBVPSol_zero_iff (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n)
    (u : ℝ → ℝ) :
    IsLinearBVPSol L M B 0 0 u ↔ IsHomDiffSol L M u ∧ B.evalWithin u = 0 := by
  simp [isLinearBVPSol_def, isHomDiffSol_def, and_assoc]

theorem isLinearBVPSol_sub {L : LinearDiffOp a b n} {M : ℝ} {B : TwoPointBC a b n}
    {σ : C(Set.Icc a b, ℝ)} {h : Fin n → ℝ} {u v : ℝ → ℝ}
    (hu : IsLinearBVPSol L M B σ h u) (hv : IsLinearBVPSol L M B σ h v) :
    IsLinearBVPSol L M B 0 0 (u - v) := by
  rw [isLinearBVPSol_zero_iff]
  refine ⟨⟨hu.1.sub hv.1, fun t ht ↦ ?_⟩, ?_⟩
  · rw [L.applyWithin_sub ht (uniqueDiffOn_Icc L.hab) (hu.1 t ht) (hv.1 t ht), Pi.sub_apply,
      mul_sub]
    linarith [hu.2.1 t ht, hv.2.1 t ht]
  · rw [B.evalWithin_sub L.hab hu.1 hv.1, hu.2.2, hv.2.2, sub_self]

/-- Uniqueness of the homogeneous two-point boundary value problem: every `C^n([a, b])` solution of
`(L + M) u = 0`, `B u = 0` vanishes identically on `[a, b]`. -/
def HomBVPUnique (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n) : Prop :=
  ∀ u : ℝ → ℝ, IsLinearBVPSol L M B 0 0 u → Set.EqOn u 0 (Set.Icc a b)

/-- Definitional expansion of `ODE.HomBVPUnique`. -/
theorem homBVPUnique_def (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n) :
    HomBVPUnique L M B ↔
      ∀ u : ℝ → ℝ, IsLinearBVPSol L M B 0 0 u → Set.EqOn u 0 (Set.Icc a b) :=
  Iff.rfl

/-- Characterization of `ODE.HomBVPUnique` in terms of `ODE.IsHomDiffSol`. -/
theorem homBVPUnique_iff (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n) :
    HomBVPUnique L M B ↔
      ∀ u : ℝ → ℝ, IsHomDiffSol L M u → B.evalWithin u = 0 → Set.EqOn u 0 (Set.Icc a b) := by
  simp only [homBVPUnique_def, isLinearBVPSol_zero_iff, and_imp]

end BVPPredicates

/-! ### 4. Companion Reduction, Dyson Propagator IVP, and Grönwall Uniqueness -/

section CompanionAndIVP

variable {a b : ℝ} {n : ℕ}

/-- Clamped first-order companion operator $A(t) \in \mathcal{L}(\mathbb{R}^n)$ associated with
`L` and spectral shift `M` on $\mathbb{R}$. -/
noncomputable def companionOp (L : LinearDiffOp a b n) (M : ℝ) :
    ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  let shiftCLM : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun y i ↦ if h : i.val + 1 < n then y ⟨i.val + 1, h⟩ else -M * y ⟨0, L.hn⟩
      map_add' := fun y z ↦ by
        ext i
        by_cases h : i.val + 1 < n <;> simp [h, mul_add]
      map_smul' := fun c y ↦ by
        ext i
        by_cases h : i.val + 1 < n <;> simp [h, mul_left_comm] }
  let rankOneCLM : Fin n → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun j ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun y i ↦ if i.val = n - 1 then y j else 0
        map_add' := fun y z ↦ by
          ext i
          by_cases h : i.val = n - 1 <;> simp [h]
        map_smul' := fun c y ↦ by
          ext i
          by_cases h : i.val = n - 1 <;> simp [h] }
  fun t ↦ shiftCLM - ∑ j : Fin n, L.coeff j (Set.projIcc a b L.hab.le t) • rankOneCLM j

/-- Coordinate action of `ODE.companionOp`. -/
theorem companionOp_apply (L : LinearDiffOp a b n) (M : ℝ) (t : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    companionOp L M t y i =
      if h : i.val + 1 < n then y ⟨i.val + 1, h⟩
      else -∑ j : Fin n, L.coeff j (Set.projIcc a b L.hab.le t) * y j - M * y ⟨0, L.hn⟩ := by
  simp only [companionOp, FunLike.coe_sub, FunLike.coe_sum, FunLike.coe_smul,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : i.val + 1 < n
  · have hne : i.val ≠ n - 1 := by omega
    simp [h, hne]
  · have heq : i.val = n - 1 := by omega
    have hnot : ¬ (n - 1 + 1 < n) := by omega
    simp only [heq, ↓reduceIte]
    rw [dite_eq_right hnot, dite_eq_right hnot]
    ring

/-- Subdiagonal shift action of `ODE.companionOp` for `i + 1 < n`. -/
theorem companionOp_apply_lt (L : LinearDiffOp a b n) (M : ℝ) (t : ℝ) (y : Fin n → ℝ)
    {i : Fin n} (hi : i.val + 1 < n) :
    companionOp L M t y i = y ⟨i.val + 1, hi⟩ := by
  rw [companionOp_apply]
  simp [hi]

/-- Top-row differential equation action of `ODE.companionOp` at `i = n - 1`. -/
theorem companionOp_apply_top (L : LinearDiffOp a b n) (M : ℝ) (t : ℝ) (y : Fin n → ℝ) :
    companionOp L M t y ⟨n - 1, Nat.sub_lt L.hn Nat.one_pos⟩ =
      -∑ j : Fin n, L.coeff j (Set.projIcc a b L.hab.le t) * y j - M * y ⟨0, L.hn⟩ := by
  have hnot : ¬ ((n - 1) + 1 < n) := by omega
  rw [companionOp_apply]
  simp [hnot]

private lemma continuous_fintype_sum {α E ι : Type*} [TopologicalSpace α]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] [Fintype ι] (f : ι → α → E)
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i : ι, f i t) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j).add ih

/-- The clamped companion operator path `t ↦ companionOp L M t` is continuous on `ℝ`. -/
theorem continuous_companionOp (L : LinearDiffOp a b n) (M : ℝ) :
    Continuous (companionOp L M) := by
  unfold companionOp
  refine continuous_const.sub (continuous_fintype_sum _ fun j ↦ ?_)
  exact ((L.coeff j).continuous.comp continuous_projIcc).smul continuous_const

private noncomputable def ivpVec (L : LinearDiffOp a b n) (M : ℝ) (σ : ℝ → ℝ)
    (t₀ : ℝ) (y₀ : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  TauCeti.dysonSeriesLeft (companionOp L M) t
    (TauCeti.dysonSeries (-companionOp L M) t₀ y₀ +
      ∫ s in t₀..t, TauCeti.dysonSeries (-companionOp L M) s
        (σ s • Pi.single ⟨n - 1, Nat.sub_lt L.hn Nat.one_pos⟩ 1))

private lemma hasDerivAt_ivpVec (L : LinearDiffOp a b n) (M : ℝ) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (t₀ : ℝ) (y₀ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (ivpVec L M σ t₀ y₀)
      (companionOp L M t (ivpVec L M σ t₀ y₀ t) +
        σ t • Pi.single ⟨n - 1, Nat.sub_lt L.hn Nat.one_pos⟩ 1) t := by
  let eLast : Fin n → ℝ := Pi.single ⟨n - 1, Nat.sub_lt L.hn Nat.one_pos⟩ 1
  let f : ℝ → Fin n → ℝ := fun s ↦ σ s • eLast
  let g : ℝ → Fin n → ℝ := fun s ↦ TauCeti.dysonSeries (-companionOp L M) s (f s)
  have hA : Continuous (companionOp L M) := continuous_companionOp L M
  have hf : Continuous f := hσ.smul continuous_const
  have hg : Continuous g := (TauCeti.continuous_dysonSeries hA.neg).clm_apply hf
  let x₀ : Fin n → ℝ :=
    TauCeti.dysonSeries (-companionOp L M) t₀ y₀ - ∫ s in (0 : ℝ)..t₀, g s
  have heq : ivpVec L M σ t₀ y₀ =
      fun s ↦ TauCeti.dysonSeriesLeft (companionOp L M) s (x₀ + ∫ r in (0 : ℝ)..s, g r) := by
    ext s i
    have h1 : IntervalIntegrable g volume 0 t₀ := hg.intervalIntegrable 0 t₀
    have h2 : IntervalIntegrable g volume t₀ s := hg.intervalIntegrable t₀ s
    have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hsum : x₀ + ∫ r in (0 : ℝ)..s, g r =
        TauCeti.dysonSeries (-companionOp L M) t₀ y₀ + ∫ r in t₀..s, g r := by
      rw [← hadj]
      simp only [x₀]
      abel
    simp only [ivpVec, g, f, eLast]
    rw [hsum]
  rw [heq]
  exact TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hA hf x₀ t

private lemma ivpVec_initial (L : LinearDiffOp a b n) (M : ℝ) (σ : ℝ → ℝ)
    (t₀ : ℝ) (y₀ : Fin n → ℝ) :
    ivpVec L M σ t₀ y₀ t₀ = y₀ := by
  simp only [ivpVec, intervalIntegral.integral_same, add_zero]
  have hcomp : (TauCeti.dysonSeriesLeft (companionOp L M) t₀)
      (TauCeti.dysonSeries (-companionOp L M) t₀ y₀) =
      (TauCeti.dysonSeriesLeft (companionOp L M) t₀ *
        TauCeti.dysonSeries (-companionOp L M) t₀) y₀ := rfl
  rw [hcomp, TauCeti.dysonSeriesLeft_mul_dysonSeries_neg (continuous_companionOp L M) t₀]
  rfl

/-- Global initial-value solution $u \in C^n(\mathbb{R}, \mathbb{R})$ of the clamped equation
$(L + M) u = \sigma$ with $u^{(j)}(t_0) = y_{0, j}$ ($0 \le j < n$), constructed via the Dyson
propagator of `ODE.companionOp`. -/
noncomputable def ivpSol (L : LinearDiffOp a b n) (M : ℝ) (σ : ℝ → ℝ)
    (t₀ : ℝ) (y₀ : Fin n → ℝ) : ℝ → ℝ :=
  fun t ↦ (TauCeti.dysonSeriesLeft (companionOp L M) t
    (TauCeti.dysonSeries (-companionOp L M) t₀ y₀ +
      ∫ s in t₀..t, TauCeti.dysonSeries (-companionOp L M) s
        (σ s • Pi.single ⟨n - 1, Nat.sub_lt L.hn Nat.one_pos⟩ 1))) ⟨0, L.hn⟩

/-- Variation-of-constants formula for the lower-order derivatives `iteratedDeriv k (ivpSol ...)`
when `k < n`. -/
theorem iteratedDeriv_ivpSol_lt (L : LinearDiffOp a b n) (M : ℝ) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (t₀ : ℝ) (y₀ : Fin n → ℝ) {k : ℕ} (hk : k < n) (t : ℝ) :
    iteratedDeriv k (ivpSol L M σ t₀ y₀) t =
      (TauCeti.dysonSeriesLeft (companionOp L M) t
        (TauCeti.dysonSeries (-companionOp L M) t₀ y₀ +
          ∫ s in t₀..t, TauCeti.dysonSeries (-companionOp L M) s
            (σ s • Pi.single ⟨n - 1, Nat.sub_lt L.hn Nat.one_pos⟩ 1))) ⟨k, hk⟩ := by
  change iteratedDeriv k (ivpSol L M σ t₀ y₀) t = ivpVec L M σ t₀ y₀ t ⟨k, hk⟩
  induction k generalizing t with
  | zero =>
    rw [iteratedDeriv_zero]
    rfl
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have hfun : iteratedDeriv k (ivpSol L M σ t₀ y₀) = fun s ↦ ivpVec L M σ t₀ y₀ s ⟨k, hk'⟩ :=
      funext fun s ↦ ih hk' s
    rw [iteratedDeriv_succ, hfun]
    have hcoord := ((hasDerivAt_pi.mp (hasDerivAt_ivpVec L M hσ t₀ y₀ t)) ⟨k, hk'⟩).deriv
    rw [hcoord, Pi.add_apply, companionOp_apply_lt L M t _ hk]
    have hne : (⟨k, hk'⟩ : Fin n) ≠ ⟨n - 1, Nat.sub_lt L.hn Nat.one_pos⟩ := by
      intro h
      have hval := congrArg Fin.val h
      dsimp at hval
      omega
    simp [Pi.smul_apply, hne]

/-- Initial Cauchy conditions $u^{(j)}(t_0) = y_{0, j}$ ($0 \le j < n$) for `ODE.ivpSol`. -/
theorem iteratedDeriv_ivpSol_initial (L : LinearDiffOp a b n) (M : ℝ) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (t₀ : ℝ) (y₀ : Fin n → ℝ) (j : Fin n) :
    iteratedDeriv j (ivpSol L M σ t₀ y₀) t₀ = y₀ j := by
  have hlt := iteratedDeriv_ivpSol_lt L M hσ t₀ y₀ j.isLt t₀
  change iteratedDeriv j (ivpSol L M σ t₀ y₀) t₀ = ivpVec L M σ t₀ y₀ t₀ ⟨j.val, j.isLt⟩ at hlt
  rw [hlt, ivpVec_initial]

/-- Top-order derivative identity for `ODE.ivpSol`: for all `t : ℝ`,
`iteratedDeriv n (ivpSol L M σ t₀ y₀) t` equals
`-∑ j, L.coeff j (projIcc t) * iteratedDeriv j u t - M * u t + σ t`. -/
theorem iteratedDeriv_ivpSol_top (L : LinearDiffOp a b n) (M : ℝ) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (t₀ : ℝ) (y₀ : Fin n → ℝ) (t : ℝ) :
    iteratedDeriv n (ivpSol L M σ t₀ y₀) t =
      -∑ j : Fin n, L.coeff j (Set.projIcc a b L.hab.le t) *
        iteratedDeriv j (ivpSol L M σ t₀ y₀) t -
      M * ivpSol L M σ t₀ y₀ t + σ t := by
  have hn1 : n - 1 < n := Nat.sub_lt L.hn Nat.one_pos
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel L.hn
  have hfun : iteratedDeriv (n - 1) (ivpSol L M σ t₀ y₀) =
      fun s ↦ ivpVec L M σ t₀ y₀ s ⟨n - 1, hn1⟩ :=
    funext fun s ↦ iteratedDeriv_ivpSol_lt L M hσ t₀ y₀ hn1 s
  have hsucc : iteratedDeriv n (ivpSol L M σ t₀ y₀) t =
      deriv (iteratedDeriv (n - 1) (ivpSol L M σ t₀ y₀)) t := by
    conv_lhs => arg 1; rw [← hn_eq]
    rw [iteratedDeriv_succ]
  rw [hsucc, hfun]
  have hcoord := ((hasDerivAt_pi.mp (hasDerivAt_ivpVec L M hσ t₀ y₀ t)) ⟨n - 1, hn1⟩).deriv
  rw [hcoord, Pi.add_apply, companionOp_apply_top]
  have hsingle : (σ t • Pi.single (⟨n - 1, hn1⟩ : Fin n) (1 : ℝ)) ⟨n - 1, hn1⟩ = σ t := by
    simp
  rw [hsingle]
  have hj_eq : ∀ j : Fin n, ivpVec L M σ t₀ y₀ t j = iteratedDeriv j (ivpSol L M σ t₀ y₀) t :=
    fun j ↦ (iteratedDeriv_ivpSol_lt L M hσ t₀ y₀ j.isLt t).symm
  simp_rw [hj_eq]
  rfl

/-- Global $C^n(\mathbb{R}, \mathbb{R})$ regularity of `ODE.ivpSol`. -/
theorem contDiff_ivpSol (L : LinearDiffOp a b n) (M : ℝ) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (t₀ : ℝ) (y₀ : Fin n → ℝ) :
    ContDiff ℝ n (ivpSol L M σ t₀ y₀) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  have hdiff : ∀ m : ℕ, m < n → Differentiable ℝ (iteratedDeriv m (ivpSol L M σ t₀ y₀)) := by
    intro m hm
    have hfun : iteratedDeriv m (ivpSol L M σ t₀ y₀) =
        fun s ↦ ivpVec L M σ t₀ y₀ s ⟨m, hm⟩ :=
      funext fun s ↦ iteratedDeriv_ivpSol_lt L M hσ t₀ y₀ hm s
    rw [hfun]
    exact fun t ↦ ((hasDerivAt_pi.mp (hasDerivAt_ivpVec L M hσ t₀ y₀ t)) ⟨m, hm⟩).differentiableAt
  refine ⟨fun m hm ↦ ?_, hdiff⟩
  rcases lt_or_eq_of_le hm with hlt | hmn
  · exact (hdiff m hlt).continuous
  · rw [hmn]
    have htop : iteratedDeriv n (ivpSol L M σ t₀ y₀) = fun t ↦
        -∑ j : Fin n, L.coeff j (Set.projIcc a b L.hab.le t) *
          iteratedDeriv j (ivpSol L M σ t₀ y₀) t -
        M * ivpSol L M σ t₀ y₀ t + σ t :=
      funext fun t ↦ iteratedDeriv_ivpSol_top L M hσ t₀ y₀ t
    rw [htop]
    have hsum : Continuous (fun t ↦ ∑ j : Fin n,
        L.coeff j (Set.projIcc a b L.hab.le t) * iteratedDeriv j (ivpSol L M σ t₀ y₀) t) :=
      continuous_fintype_sum _ fun j ↦
        ((L.coeff j).continuous.comp continuous_projIcc).mul (hdiff j.val j.isLt).continuous
    exact (hsum.neg.sub (continuous_const.mul (hdiff 0 L.hn).continuous)).add hσ

/-- `ODE.ivpSol` satisfies `(L.apply u t) + M * u t = σ t` globally on `ℝ`. -/
theorem apply_ivpSol (L : LinearDiffOp a b n) (M : ℝ) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (t₀ : ℝ) (y₀ : Fin n → ℝ) (t : ℝ) :
    L.apply (ivpSol L M σ t₀ y₀) t + M * ivpSol L M σ t₀ y₀ t = σ t := by
  rw [L.apply_def, iteratedDeriv_ivpSol_top L M hσ t₀ y₀ t]
  ring

/-- `ODE.ivpSol` satisfies `(L.applyWithin u (Icc a b) t) + M * u t = σ t` on `[a, b]`. -/
theorem applyWithin_ivpSol_Icc (L : LinearDiffOp a b n) (M : ℝ) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (t₀ : ℝ) (y₀ : Fin n → ℝ) :
    ∀ t ∈ Set.Icc a b,
      L.applyWithin (ivpSol L M σ t₀ y₀) (Set.Icc a b) t + M * ivpSol L M σ t₀ y₀ t = σ t := by
  intro t ht
  rw [L.applyWithin_eq_apply (uniqueDiffOn_Icc L.hab) ht (contDiff_ivpSol L M hσ t₀ y₀).contDiffAt]
  exact apply_ivpSol L M hσ t₀ y₀ t

/-- **Two-sided Grönwall uniqueness on compact intervals.** Any `C^n([c, d])` solution of
`(L.applyWithin u (Icc c d) t) + M * u t = 0` on `[c, d]` (`c < d`) whose derivatives within
`[c, d]` of orders `0 ≤ j < n` vanish at some point `t₀ ∈ [c, d]` vanishes identically on
`[c, d]`. -/
theorem eqOn_zero_of_contDiffOn_applyWithin_eq_zero (L : LinearDiffOp a b n) (M : ℝ)
    {c d : ℝ} (hcd : c < d) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ n u (Set.Icc c d))
    (hL : ∀ t ∈ Set.Icc c d, L.applyWithin u (Set.Icc c d) t + M * u t = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc c d)
    (hinit : ∀ j : Fin n, iteratedDerivWithin j u (Set.Icc c d) t₀ = 0) :
    Set.EqOn u 0 (Set.Icc c d) := by
  let Z : ℝ → Fin n → ℝ := fun t j ↦ iteratedDerivWithin j u (Set.Icc c d) t
  have hs : UniqueDiffOn ℝ (Set.Icc c d) := uniqueDiffOn_Icc hcd
  have hZ_deriv : ∀ t ∈ Set.Icc c d,
      HasDerivWithinAt Z (companionOp L M t (Z t)) (Set.Icc c d) t := by
    intro t ht
    rw [hasDerivWithinAt_pi]
    intro j
    have hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin j u (Set.Icc c d)) (Set.Icc c d) t :=
      (hu.differentiableOn_iteratedDerivWithin (by exact_mod_cast j.isLt) hs) t ht
    have hdv := hdiff.hasDerivWithinAt
    rw [← iteratedDerivWithin_succ] at hdv
    refine hdv.congr_deriv ?_
    rw [companionOp_apply]
    split_ifs with hj
    · rfl
    · have hjn : (j : ℕ) + 1 = n := by omega
      have hode := hL t ht
      rw [L.applyWithin_def] at hode
      have hu0 : u t = Z t ⟨0, L.hn⟩ := by simp [Z]
      have hsum_eq :
          (∑ k : Fin n, L.coeff k (Set.projIcc a b L.hab.le t) *
            iteratedDerivWithin k u (Set.Icc c d) t) =
          ∑ k : Fin n, L.coeff k (Set.projIcc a b L.hab.le t) * Z t k := rfl
      rw [hsum_eq, hu0] at hode
      rw [hjn]
      linarith
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀⟩
    (continuous_companionOp L M).norm.continuousOn
  set K : ℝ := ‖companionOp L M t_max‖
  have hZ_bound : ∀ t ∈ Set.Icc c d, ‖companionOp L M t (Z t)‖ ≤ K * ‖Z t‖ := by
    intro t ht
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ht_max ht) (norm_nonneg _))
  have hZ₀ : Z t₀ = 0 := by
    ext j
    exact hinit j
  have hZ_zero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    hZ_deriv hZ_bound ht₀ hZ₀
  intro t ht
  have h0 := congrFun (hZ_zero t ht) ⟨0, L.hn⟩
  simpa [Z] using h0

/-- **Compact-interval IVP uniqueness.** Any `C^n([c, d])` solution of
`(L.applyWithin u (Icc c d) t) + M * u t = σ t` on `[c, d]` (`c < d`) matching Cauchy data `y₀`
at `t₀ ∈ [c, d]` agrees identically with `ODE.ivpSol L M σ t₀ y₀` on `[c, d]`. -/
theorem eqOn_ivpSol_of_contDiffOn (L : LinearDiffOp a b n) (M : ℝ) {σ : ℝ → ℝ}
    (hσ : Continuous σ) {c d : ℝ} (hcd : c < d)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ n u (Set.Icc c d))
    (hL : ∀ t ∈ Set.Icc c d, L.applyWithin u (Set.Icc c d) t + M * u t = σ t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc c d) {y₀ : Fin n → ℝ}
    (hinit : ∀ j : Fin n, iteratedDerivWithin j u (Set.Icc c d) t₀ = y₀ j) :
    Set.EqOn u (ivpSol L M σ t₀ y₀) (Set.Icc c d) := by
  let v := ivpSol L M σ t₀ y₀
  have hv_cd : ContDiff ℝ n v := contDiff_ivpSol L M hσ t₀ y₀
  have hs : UniqueDiffOn ℝ (Set.Icc c d) := uniqueDiffOn_Icc hcd
  have hdiff_zero : Set.EqOn (u - v) 0 (Set.Icc c d) := by
    refine eqOn_zero_of_contDiffOn_applyWithin_eq_zero L M hcd (hu.sub hv_cd.contDiffOn)
      (fun t ht ↦ ?_) ht₀ (fun j ↦ ?_)
    · rw [L.applyWithin_sub ht hs (hu t ht) (hv_cd.contDiffOn t ht), Pi.sub_apply, mul_sub,
        L.applyWithin_eq_apply hs ht hv_cd.contDiffAt]
      linarith [hL t ht, apply_ivpSol L M hσ t₀ y₀ t]
    · have hj : (j : ℕ∞ω) ≤ n := Nat.cast_le.mpr j.isLt.le
      rw [iteratedDerivWithin_sub ht₀ hs ((hu t₀ ht₀).of_le hj)
          ((hv_cd.contDiffOn t₀ ht₀).of_le hj),
        iteratedDerivWithin_eq_iteratedDeriv hs (hv_cd.contDiffAt.of_le hj) ht₀,
        hinit j, iteratedDeriv_ivpSol_initial L M hσ t₀ y₀ j, sub_self]
  intro t ht
  exact sub_eq_zero.mp (hdiff_zero ht)

end CompanionAndIVP

/-! ### 5. Canonical Cauchy Basis, Determinant Criterion, and Full-Rank Necessity -/

section DetCriterion

variable {a b : ℝ} {n : ℕ}

/-- The $k$-th canonical Cauchy basis solution ($0 \le k < n$) of the homogeneous equation
$(L + M) u = 0$, uniquely determined by $u_k^{(j)}(a) = \delta_{j, k}$ ($0 \le j < n$). -/
noncomputable def ivpBasis (L : LinearDiffOp a b n) (M : ℝ) (k : Fin n) : ℝ → ℝ :=
  ivpSol L M 0 a (Pi.single k 1)

theorem contDiff_ivpBasis (L : LinearDiffOp a b n) (M : ℝ) (k : Fin n) :
    ContDiff ℝ n (ivpBasis L M k) :=
  contDiff_ivpSol L M continuous_zero a (Pi.single k 1)

@[simp]
theorem iteratedDeriv_ivpBasis_a (L : LinearDiffOp a b n) (M : ℝ) (j k : Fin n) :
    iteratedDeriv j (ivpBasis L M k) a = if j = k then 1 else 0 := by
  rw [ivpBasis, iteratedDeriv_ivpSol_initial L M continuous_zero a (Pi.single k 1) j,
    Pi.single_apply]

@[simp]
theorem iteratedDerivWithin_ivpBasis_a (L : LinearDiffOp a b n) (M : ℝ) (j k : Fin n) :
    iteratedDerivWithin j (ivpBasis L M k) (Set.Icc a b) a = if j = k then 1 else 0 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc L.hab)
    ((contDiff_ivpBasis L M k).contDiffAt.of_le (Nat.cast_le.mpr j.isLt.le))
    (left_mem_Icc.mpr L.hab.le), iteratedDeriv_ivpBasis_a]

theorem apply_ivpBasis (L : LinearDiffOp a b n) (M : ℝ) (k : Fin n) (t : ℝ) :
    L.apply (ivpBasis L M k) t + M * ivpBasis L M k t = 0 :=
  apply_ivpSol L M continuous_zero a (Pi.single k 1) t

/-- Each canonical Cauchy basis function `ODE.ivpBasis L M k` is a homogeneous solution on
`[a, b]`. -/
theorem isHomDiffSol_ivpBasis (L : LinearDiffOp a b n) (M : ℝ) (k : Fin n) :
    IsHomDiffSol L M (ivpBasis L M k) :=
  isHomDiffSol_of_contDiff (contDiff_ivpBasis L M k) fun t _ ↦ apply_ivpBasis L M k t

private lemma eq_zero_of_sum_smul_ivpBasis_eqOn (L : LinearDiffOp a b n) (M : ℝ)
    {c : Fin n → ℝ} (hc : Set.EqOn (∑ k : Fin n, c k • ivpBasis L M k) 0 (Set.Icc a b)) :
    c = 0 := by
  ext j
  have ha : a ∈ Set.Icc a b := left_mem_Icc.mpr L.hab.le
  have hderiv := iteratedDerivWithin_congr (n := j) hc ha
  have hsum : (∑ k : Fin n, c k • ivpBasis L M k) =
      fun y ↦ ∑ k : Fin n, c k • ivpBasis L M k y := by
    ext y
    simp
  rw [hsum, iteratedDerivWithin_const_zero, iteratedDerivWithin_fun_sum ha (uniqueDiffOn_Icc L.hab)
    fun k _ ↦ ((contDiff_ivpBasis L M k).contDiffOn.const_smul (c k) a ha).of_le
      (Nat.cast_le.mpr j.isLt.le)] at hderiv
  have hterm : ∀ k : Fin n,
      iteratedDerivWithin j (fun y ↦ c k • ivpBasis L M k y) (Set.Icc a b) a =
        if j = k then c k else 0 := fun k ↦ by
    rw [iteratedDerivWithin_fun_const_smul_field, iteratedDerivWithin_ivpBasis_a]
    split_ifs <;> simp
  simp_rw [hterm] at hderiv
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hderiv
  exact hderiv

/-- Linear independence of the canonical Cauchy basis `(ivpBasis L M k)_{k : Fin n}` on `ℝ`. -/
theorem linearIndependent_ivpBasis (L : LinearDiffOp a b n) (M : ℝ) :
    LinearIndependent ℝ (ivpBasis L M) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := eq_zero_of_sum_smul_ivpBasis_eqOn L M fun t _ ↦ by simpa using congrFun hc t
  exact fun k ↦ congrFun h0 k

/-- Linear independence of the restrictions `(Set.Icc a b).domRestrict (ivpBasis L M k)` on
`[a, b]`. -/
theorem linearIndependent_restrict_ivpBasis (L : LinearDiffOp a b n) (M : ℝ) :
    LinearIndependent ℝ (fun k : Fin n ↦ (Set.Icc a b).domRestrict (ivpBasis L M k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := eq_zero_of_sum_smul_ivpBasis_eqOn L M fun t ht ↦ by
    simpa [Set.domRestrict_apply] using congrFun hc ⟨t, ht⟩
  exact fun k ↦ congrFun h0 k

/-- Every homogeneous solution `u` on `[a, b]` agrees on `[a, b]` with a unique linear combination
of the canonical Cauchy basis `ODE.ivpBasis L M`. -/
theorem exists_coeffs_of_isHomDiffSol {L : LinearDiffOp a b n} {M : ℝ} {u : ℝ → ℝ}
    (hu : IsHomDiffSol L M u) :
    ∃ c : Fin n → ℝ, Set.EqOn u (∑ k : Fin n, c k • ivpBasis L M k) (Set.Icc a b) := by
  refine ⟨fun k ↦ iteratedDerivWithin k u (Set.Icc a b) a, ?_⟩
  let c : Fin n → ℝ := fun k ↦ iteratedDerivWithin k u (Set.Icc a b) a
  let v : ℝ → ℝ := ∑ k : Fin n, c k • ivpBasis L M k
  have hv_sol : IsHomDiffSol L M v :=
    isHomDiffSol_sum Finset.univ _ fun k _ ↦ isHomDiffSol_smul (c k) (isHomDiffSol_ivpBasis L M k)
  have hdiff_sol := isHomDiffSol_sub hu hv_sol
  have ha : a ∈ Set.Icc a b := left_mem_Icc.mpr L.hab.le
  have hinit : ∀ j : Fin n, iteratedDerivWithin j (u - v) (Set.Icc a b) a = 0 := by
    intro j
    have hj : (j : ℕ∞ω) ≤ n := Nat.cast_le.mpr j.isLt.le
    have hv_eq : v = fun y ↦ ∑ k : Fin n, c k • ivpBasis L M k y := by
      ext y
      simp [v]
    rw [iteratedDerivWithin_sub ha (uniqueDiffOn_Icc L.hab)
        ((hu.1 a ha).of_le hj) ((hv_sol.1 a ha).of_le hj),
      hv_eq, iteratedDerivWithin_fun_sum ha (uniqueDiffOn_Icc L.hab)
        fun k _ ↦ ((contDiff_ivpBasis L M k).contDiffOn.const_smul (c k) a ha).of_le hj]
    have hterm : ∀ k : Fin n,
        iteratedDerivWithin j (fun y ↦ c k • ivpBasis L M k y) (Set.Icc a b) a =
          if j = k then c k else 0 := fun k ↦ by
      rw [iteratedDerivWithin_fun_const_smul_field, iteratedDerivWithin_ivpBasis_a]
      split_ifs <;> simp
    simp_rw [hterm]
    simp [c]
  have hzero := eqOn_zero_of_contDiffOn_applyWithin_eq_zero L M L.hab
    hdiff_sol.1 hdiff_sol.2 ha hinit
  intro t ht
  exact sub_eq_zero.mp (hzero ht)

private lemma evalWithin_sum_ivpBasis (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n)
    (c : Fin n → ℝ) :
    B.evalWithin (∑ k : Fin n, c k • ivpBasis L M k) =
      (Matrix.of fun i k : Fin n ↦ B.eval (ivpBasis L M k) i) *ᵥ c := by
  have hsum : (∑ k : Fin n, c k • ivpBasis L M k) =
      fun y ↦ ∑ k : Fin n, c k • ivpBasis L M k y := by
    ext y
    simp
  have hcd : ContDiff ℝ n (∑ k : Fin n, c k • ivpBasis L M k) := by
    rw [hsum]
    exact ContDiff.sum fun k _ ↦ (contDiff_ivpBasis L M k).const_smul (c k)
  rw [B.evalWithin_eq_eval L.hab hcd.contDiffAt hcd.contDiffAt,
    B.eval_sum Finset.univ (fun k ↦ c k • ivpBasis L M k)
      (fun k _ ↦ ((contDiff_ivpBasis L M k).const_smul (c k)).contDiffAt)
      (fun k _ ↦ ((contDiff_ivpBasis L M k).const_smul (c k)).contDiffAt)]
  ext i
  simp [B.eval_smul, Matrix.mulVec, dotProduct, mul_comm]

private lemma det_ne_zero_of_mulVec_injective {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hinj : ∀ c : Fin m → ℝ, M *ᵥ c = 0 → c = 0) : M.det ≠ 0 := by
  have hker : LinearMap.ker M.mulVecLin = ⊥ := Matrix.ker_mulVecLin_eq_bot_iff.mpr hinj
  have hrange : LinearMap.range M.mulVecLin = ⊤ :=
    LinearMap.ker_eq_bot_iff_range_eq_top.mp hker
  have hcol : ∀ j : Fin m, ∃ x : Fin m → ℝ, M *ᵥ x = Pi.single j 1 := by
    intro j
    have hmem : Pi.single j (1 : ℝ) ∈ LinearMap.range M.mulVecLin := hrange ▸ Submodule.mem_top
    exact hmem
  choose X hX using hcol
  let Xmat : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ X j i
  have hmul : M * Xmat = 1 := by
    ext i j
    change (M *ᵥ X j) i = (1 : Matrix (Fin m) (Fin m) ℝ) i j
    rw [hX j, Matrix.one_apply, Pi.single_apply, eq_comm]
  exact Matrix.det_ne_zero_of_right_inverse hmul

/-- **Fredholm determinant criterion for homogeneous BVP uniqueness.** The homogeneous problem
`(L + M) u = 0`, `B u = 0` on `[a, b]` admits only the trivial solution iff the characteristic
boundary matrix `(B_i(u_k))_{i, k}` of the canonical Cauchy basis has nonzero determinant. -/
theorem homBVPUnique_iff_det_ne_zero (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n) :
    HomBVPUnique L M B ↔
      (Matrix.of fun i k : Fin n ↦ B.eval (ivpBasis L M k) i).det ≠ 0 := by
  let ΦB : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ B.eval (ivpBasis L M k) i
  rw [homBVPUnique_iff]
  constructor
  · intro huniq
    refine det_ne_zero_of_mulVec_injective ΦB fun c hc ↦ ?_
    let v : ℝ → ℝ := ∑ k : Fin n, c k • ivpBasis L M k
    have hv_sol : IsHomDiffSol L M v :=
      isHomDiffSol_sum Finset.univ _ fun k _ ↦
        isHomDiffSol_smul (c k) (isHomDiffSol_ivpBasis L M k)
    have hv_bc : B.evalWithin v = 0 := by
      rw [evalWithin_sum_ivpBasis, hc]
    exact eq_zero_of_sum_smul_ivpBasis_eqOn L M (huniq v hv_sol hv_bc)
  · intro hdet u hu hbc
    obtain ⟨c, hc⟩ := exists_coeffs_of_isHomDiffSol hu
    have hbc' : ΦB *ᵥ c = 0 := by
      rw [← evalWithin_sum_ivpBasis, ← B.evalWithin_congr L.hab hc, hbc]
    have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hbc'
    intro t ht
    have hct := hc ht
    simp only [hc0, Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hct
    exact hct

/-- **Basis independence of the determinant criterion.** For any basis `(u k)_{k : Fin n}` of
homogeneous solutions on `[a, b]`, `det (B_i(u_k)) ≠ 0` is equivalent to the canonical Cauchy
basis determinant condition `det (B_i(ivpBasis L M k)) ≠ 0`. -/
theorem det_ne_zero_iff_of_basis (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n)
    {u : Fin n → ℝ → ℝ} (hu_sol : ∀ k : Fin n, IsHomDiffSol L M (u k))
    (hu_li : LinearIndependent ℝ (fun k : Fin n ↦ (Set.Icc a b).domRestrict (u k))) :
    (Matrix.of fun i k : Fin n ↦ B.evalWithin (u k) i).det ≠ 0 ↔
      (Matrix.of fun i k : Fin n ↦ B.eval (ivpBasis L M k) i).det ≠ 0 := by
  let M_u : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ B.evalWithin (u k) i
  let M_0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i r ↦ B.eval (ivpBasis L M r) i
  have hex : ∀ k : Fin n, ∃ p : Fin n → ℝ,
      Set.EqOn (u k) (∑ r : Fin n, p r • ivpBasis L M r) (Set.Icc a b) :=
    fun k ↦ exists_coeffs_of_isHomDiffSol (hu_sol k)
  choose P hP using hex
  let Pmat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r k ↦ P k r
  have hM_eq : M_u = M_0 * Pmat := by
    ext i k
    have hbc : B.evalWithin (u k) = B.evalWithin (∑ r : Fin n, P k r • ivpBasis L M r) :=
      B.evalWithin_congr L.hab (hP k)
    change B.evalWithin (u k) i = (M_0 * Pmat) i k
    rw [congrFun hbc i, evalWithin_sum_ivpBasis]
    simp [M_0, Pmat, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hP_det : Pmat.det ≠ 0 := by
    refine det_ne_zero_of_mulVec_injective Pmat fun c hc ↦ ?_
    rw [Fintype.linearIndependent_iff] at hu_li
    refine funext (hu_li c ?_)
    ext ⟨t, ht⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul, Pi.zero_apply]
    have hsum : (∑ k : Fin n, c k * u k t) =
        ∑ r : Fin n, (Pmat *ᵥ c) r * ivpBasis L M r t := by
      calc ∑ k : Fin n, c k * u k t
          = ∑ k : Fin n, c k * (∑ r : Fin n, P k r * ivpBasis L M r t) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk := hP k ht
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
            rw [hk]
        _ = ∑ k : Fin n, ∑ r : Fin n, (Pmat r k * c k) * ivpBasis L M r t := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [Pmat, Matrix.of_apply]
            ring
        _ = ∑ r : Fin n, ∑ k : Fin n, (Pmat r k * c k) * ivpBasis L M r t := Finset.sum_comm
        _ = ∑ r : Fin n, (Pmat *ᵥ c) r * ivpBasis L M r t := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.sum_mul]
            rfl
    rw [hsum]
    simp [hc]
  change M_u.det ≠ 0 ↔ M_0.det ≠ 0
  rw [hM_eq, Matrix.det_mul]
  exact mul_ne_zero_iff_right hP_det

/-- **Unique solvability of inhomogeneous two-point BVPs.** For every continuous forcing
`σ ∈ C([a, b], ℝ)` and boundary vector `h ∈ ℝ^n`, the inhomogeneous BVP `(L + M) u = σ`, `B u = h`
admits a unique solution on `[a, b]` iff `det (B_i(ivpBasis L M k)) ≠ 0`. -/
theorem existsUnique_inhomBVP_iff_det_ne_zero (L : LinearDiffOp a b n) (M : ℝ)
    (B : TwoPointBC a b n) :
    (∀ (σ : C(Set.Icc a b, ℝ)) (h : Fin n → ℝ),
      (∃ u : ℝ → ℝ, IsLinearBVPSol L M B σ h u) ∧
        (∀ u₁ u₂ : ℝ → ℝ, IsLinearBVPSol L M B σ h u₁ → IsLinearBVPSol L M B σ h u₂ →
          Set.EqOn u₁ u₂ (Set.Icc a b))) ↔
      (Matrix.of fun i k : Fin n ↦ B.eval (ivpBasis L M k) i).det ≠ 0 := by
  let ΦB : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ B.eval (ivpBasis L M k) i
  constructor
  · intro hexuniq
    rw [← homBVPUnique_iff_det_ne_zero]
    intro u hu
    have h0 : IsLinearBVPSol L M B 0 0 0 :=
      ⟨contDiffOn_const, fun t _ ↦ by simp, B.evalWithin_zero⟩
    exact (hexuniq 0 0).2 u 0 hu h0
  · intro hdet σ h
    have huniq : HomBVPUnique L M B := (homBVPUnique_iff_det_ne_zero L M B).mpr hdet
    refine ⟨?_, fun u₁ u₂ hu₁ hu₂ ↦ ?_⟩
    · let σ_ext : ℝ → ℝ := fun t ↦ σ (Set.projIcc a b L.hab.le t)
      have hσ_ext : Continuous σ_ext := σ.continuous.comp continuous_projIcc
      let w : ℝ → ℝ := ivpSol L M σ_ext a 0
      have hw_cd : ContDiff ℝ n w := contDiff_ivpSol L M hσ_ext a 0
      have hunit : IsUnit ΦB.det := isUnit_iff_ne_zero.mpr hdet
      let c : Fin n → ℝ := ΦB⁻¹ *ᵥ (h - B.eval w)
      have hc_eq : ΦB *ᵥ c = h - B.eval w := by
        simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv ΦB hunit, Matrix.one_mulVec]
      let S : ℝ → ℝ := fun y ↦ ∑ k : Fin n, c k • ivpBasis L M k y
      have hS_eq : S = ∑ k : Fin n, c k • ivpBasis L M k := by
        ext y
        simp [S]
      have hS_cd : ContDiff ℝ n S :=
        ContDiff.sum fun k _ ↦ (contDiff_ivpBasis L M k).const_smul (c k)
      let u : ℝ → ℝ := w + S
      have hu_cd : ContDiff ℝ n u := hw_cd.add hS_cd
      refine ⟨u, isLinearBVPSol_of_contDiff hu_cd (fun t ht ↦ ?_) ?_⟩
      · have hsum_cd : ∀ k ∈ Finset.univ, ContDiffAt ℝ n (c k • ivpBasis L M k) t :=
          fun k _ ↦ ((contDiff_ivpBasis L M k).const_smul (c k)).contDiffAt
        have hLu : L.apply u t = L.apply w t + L.apply S t :=
          L.apply_add hw_cd.contDiffAt hS_cd.contDiffAt
        have hLS : L.apply S t = ∑ k : Fin n, c k * L.apply (ivpBasis L M k) t := by
          rw [hS_eq, L.apply_sum Finset.univ _ hsum_cd]
          simp [L.apply_smul]
        have hw_ode : L.apply w t + M * w t = σ ⟨t, ht⟩ := by
          have h1 := apply_ivpSol L M hσ_ext a 0 t
          simpa [w, σ_ext, Set.projIcc_of_mem L.hab.le ht] using h1
        have hS_ode : L.apply S t + M * S t = 0 := by
          rw [hLS]
          have hmul_sum : M * S t = ∑ k : Fin n, c k * (M * ivpBasis L M k t) := by
            simp only [S, Finset.mul_sum, smul_eq_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hmul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [← mul_add, apply_ivpBasis L M k t, mul_zero]
        have hu_val : u t = w t + S t := rfl
        rw [hLu, hu_val, mul_add]
        linarith [hw_ode, hS_ode]
      · rw [B.eval_add hw_cd.contDiffAt hS_cd.contDiffAt hw_cd.contDiffAt hS_cd.contDiffAt,
          ← B.evalWithin_eq_eval L.hab hS_cd.contDiffAt hS_cd.contDiffAt,
          hS_eq, evalWithin_sum_ivpBasis, hc_eq, add_sub_cancel]
    · intro t ht
      exact sub_eq_zero.mp (huniq (u₁ - u₂) (isLinearBVPSol_sub hu₁ hu₂) ht)

/-- **Necessary full-rank condition.** Whenever the homogeneous two-point BVP `(L + M) u = 0`,
`B u = 0` on `[a, b]` admits only the trivial solution, the $n \times 2n$ augmented boundary
coefficient matrix `B.coeffMatrix = [α | β]` has full row rank `n`. -/
theorem rank_coeffMatrix_eq_of_homBVPUnique {L : LinearDiffOp a b n} {M : ℝ} {B : TwoPointBC a b n}
    (huniq : HomBVPUnique L M B) :
    B.coeffMatrix.rank = n := by
  have hdet := (homBVPUnique_iff_det_ne_zero L M B).mp huniq
  let ΦB : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ B.eval (ivpBasis L M k) i
  let Y : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ := Matrix.fromRows
    (Matrix.of fun j k : Fin n ↦ iteratedDeriv j (ivpBasis L M k) a)
    (Matrix.of fun j k : Fin n ↦ iteratedDeriv j (ivpBasis L M k) b)
  have hmul : B.coeffMatrix * Y = ΦB := by
    ext i k
    rw [B.coeffMatrix_def, Matrix.fromCols_mul_fromRows, Matrix.add_apply, Matrix.mul_apply,
      Matrix.mul_apply, ← Finset.sum_add_distrib]
    simp [ΦB, B.eval_apply]
  have hΦ_rank : ΦB.rank = n := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  have hle_left : n ≤ B.coeffMatrix.rank := by
    calc n = ΦB.rank := hΦ_rank.symm
      _ = (B.coeffMatrix * Y).rank := by rw [hmul]
      _ ≤ B.coeffMatrix.rank := Matrix.rank_mul_le_left B.coeffMatrix Y
  have hle_height : B.coeffMatrix.rank ≤ n := by
    simpa [Fintype.card_fin] using Matrix.rank_le_card_height B.coeffMatrix
  exact le_antisymm hle_height hle_left

end DetCriterion

/-! ### 6. Concrete Benchmark Witnesses -/

section Witnesses

/-- Second-order zero-coefficient operator $L u = u''$ on `[a, b]`. -/
noncomputable def dirichletOp (a b : ℝ) (hab : a < b) : LinearDiffOp a b 2 where
  hab := hab
  hn := by decide
  coeff := fun _ ↦ 0

/-- Coefficient formula for `ODE.dirichletOp`. -/
@[simp, grind =]
theorem dirichletOp_coeff (a b : ℝ) (hab : a < b) (j : Fin 2) :
    (dirichletOp a b hab).coeff j = 0 :=
  rfl

/-- Second-order Dirichlet boundary functionals $B_0(u) = u(a)$, $B_1(u) = u(b)$ on `[a, b]`. -/
def dirichletBC (a b : ℝ) : TwoPointBC a b 2 where
  alpha i j := if i = 0 ∧ j = 0 then 1 else 0
  beta i j := if i = 1 ∧ j = 0 then 1 else 0

/-- Left endpoint matrix entry for `ODE.dirichletBC`. -/
@[simp, grind =]
theorem dirichletBC_alpha (a b : ℝ) (i j : Fin 2) :
    (dirichletBC a b).alpha i j = if i = 0 ∧ j = 0 then 1 else 0 :=
  rfl

/-- Right endpoint matrix entry for `ODE.dirichletBC`. -/
@[simp, grind =]
theorem dirichletBC_beta (a b : ℝ) (i j : Fin 2) :
    (dirichletBC a b).beta i j = if i = 1 ∧ j = 0 then 1 else 0 :=
  rfl

/-- The second-order Dirichlet problem $u'' = 0$, $u(a) = u(b) = 0$ on `[a, b]` ($a < b$) has
unique trivial solution. -/
theorem homBVPUnique_dirichlet {a b : ℝ} (hab : a < b) :
    HomBVPUnique (dirichletOp a b hab) 0 (dirichletBC a b) := by
  rw [homBVPUnique_iff_det_ne_zero]
  let u₀ : ℝ → ℝ := fun _ ↦ 1
  let u₁ : ℝ → ℝ := fun t ↦ t - a
  have hu₀_sol : IsHomDiffSol (dirichletOp a b hab) 0 u₀ := by
    refine isHomDiffSol_of_contDiff contDiff_const fun t _ ↦ ?_
    simp [dirichletOp, LinearDiffOp.apply_def, u₀, iteratedDeriv_const]
  have hu₁_sol : IsHomDiffSol (dirichletOp a b hab) 0 u₁ := by
    refine isHomDiffSol_of_contDiff (contDiff_id.sub contDiff_const) fun t _ ↦ ?_
    have h2 : iteratedDeriv 2 u₁ t = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        (show deriv u₁ = fun _ : ℝ ↦ (1 : ℝ) from funext fun _ ↦ by simp [u₁])]
      simp
    simp [dirichletOp, LinearDiffOp.apply_def, h2]
  let u : Fin 2 → ℝ → ℝ := ![u₀, u₁]
  have hu_sol : ∀ k : Fin 2, IsHomDiffSol (dirichletOp a b hab) 0 (u k) := by
    intro k
    fin_cases k
    · exact hu₀_sol
    · exact hu₁_sol
  have hu_li : LinearIndependent ℝ (fun k : Fin 2 ↦ (Set.Icc a b).domRestrict (u k)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have ha := congrFun hc ⟨a, left_mem_Icc.mpr hab.le⟩
    have hb := congrFun hc ⟨b, right_mem_Icc.mpr hab.le⟩
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.domRestrict_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, u₀, u₁, sub_self,
      mul_one, mul_zero, add_zero, Pi.zero_apply] at ha hb
    have hc1 : c 1 = 0 := by
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      rw [ha, zero_add, mul_eq_zero] at hb
      exact hb.resolve_right hba
    intro k
    fin_cases k
    · exact ha
    · exact hc1
  rw [← det_ne_zero_iff_of_basis (dirichletOp a b hab) 0 (dirichletBC a b) hu_sol hu_li]
  have hdet_eq :
      (Matrix.of fun i k : Fin 2 ↦ (dirichletBC a b).evalWithin (u k) i).det = b - a := by
    have hcd0 : ContDiff ℝ 2 u₀ := contDiff_const
    have hcd1 : ContDiff ℝ 2 u₁ := contDiff_id.sub contDiff_const
    have hev0 : (dirichletBC a b).evalWithin u₀ = ![1, 1] := by
      rw [(dirichletBC a b).evalWithin_eq_eval hab hcd0.contDiffAt hcd0.contDiffAt]
      ext i
      fin_cases i <;> simp [dirichletBC, TwoPointBC.eval_apply, u₀]
    have hev1 : (dirichletBC a b).evalWithin u₁ = ![0, b - a] := by
      rw [(dirichletBC a b).evalWithin_eq_eval hab hcd1.contDiffAt hcd1.contDiffAt]
      ext i
      fin_cases i <;> simp [dirichletBC, TwoPointBC.eval_apply, u₁]
    have hmat : (Matrix.of fun i k : Fin 2 ↦ (dirichletBC a b).evalWithin (u k) i) =
        !![1, 0; 1, b - a] := by
      ext i k
      fin_cases k
      · change (dirichletBC a b).evalWithin u₀ i = !![1, 0; 1, b - a] i 0
        rw [hev0]
        fin_cases i <;> rfl
      · change (dirichletBC a b).evalWithin u₁ i = !![1, 0; 1, b - a] i 1
        rw [hev1]
        fin_cases i <;> rfl
    rw [hmat, Matrix.det_fin_two]
    simp
  rw [hdet_eq]
  exact sub_ne_zero.mpr hab.ne'

/-- Anti-periodic / mixed boundary functionals $B_0(u) = u(0) + u(1)$ and
$B_1(u) = u'(0) - u'(1)$ on `[0, 1]`. -/
def antiperiodicMixedBC : TwoPointBC 0 1 2 where
  alpha i j := if i = j then 1 else 0
  beta i j := if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

/-- The augmented boundary matrix of `ODE.antiperiodicMixedBC` has full row rank `2`. -/
theorem rank_coeffMatrix_antiperiodicMixedBC : antiperiodicMixedBC.coeffMatrix.rank = 2 := by
  let Y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ := Matrix.fromRows 1 0
  have hmul : antiperiodicMixedBC.coeffMatrix * Y = 1 := by
    rw [antiperiodicMixedBC.coeffMatrix_def, Matrix.fromCols_mul_fromRows, Matrix.mul_one,
      Matrix.mul_zero, add_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hle_left : 2 ≤ antiperiodicMixedBC.coeffMatrix.rank := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by simp
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := h1.symm
      _ = (antiperiodicMixedBC.coeffMatrix * Y).rank := by rw [hmul]
      _ ≤ antiperiodicMixedBC.coeffMatrix.rank :=
        Matrix.rank_mul_le_left antiperiodicMixedBC.coeffMatrix Y
  have hle_height : antiperiodicMixedBC.coeffMatrix.rank ≤ 2 := by
    simpa [Fintype.card_fin] using Matrix.rank_le_card_height antiperiodicMixedBC.coeffMatrix
  exact le_antisymm hle_height hle_left

/-- Full row rank of `B.coeffMatrix` is not sufficient for unique solvability: for every
`M : ℝ`, the problem $u'' + M u = 0$ on `[0, 1]` with `ODE.antiperiodicMixedBC` admits a
nontrivial solution by reflection symmetry about $t = 1/2$. -/
theorem not_homBVPUnique_antiperiodicMixedBC (M : ℝ) :
    ¬ HomBVPUnique (dirichletOp 0 1 zero_lt_one) M antiperiodicMixedBC := by
  intro huniq
  let L := dirichletOp 0 1 zero_lt_one
  let u := ivpSol L M 0 (1 / 2) ![0, 1]
  have hu_cd : ContDiff ℝ 2 u := contDiff_ivpSol L M continuous_zero (1 / 2) ![0, 1]
  have hu_ode : ∀ t : ℝ, iteratedDeriv 2 u t + M * u t = 0 := by
    intro t
    have h := apply_ivpSol L M continuous_zero (1 / 2) ![0, 1] t
    change L.apply u t + M * u t = 0 at h
    simpa [L, dirichletOp, LinearDiffOp.apply_def] using h
  let v : ℝ → ℝ := fun t ↦ -u (1 - t)
  have hv_cd : ContDiff ℝ 2 v := (hu_cd.comp (contDiff_const.sub contDiff_id)).neg
  have hv_deriv1 : ∀ t : ℝ, deriv v t = deriv u (1 - t) := by
    intro t
    have hcomp : HasDerivAt (fun s : ℝ ↦ u (1 - s)) (deriv u (1 - t) * (-1)) t :=
      (hu_cd.differentiable (by decide) (1 - t)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_sub (1 : ℝ))
    have hneg : HasDerivAt (fun s : ℝ ↦ -u (1 - s)) (-(deriv u (1 - t) * (-1))) t := hcomp.neg
    change deriv (fun s : ℝ ↦ -u (1 - s)) t = _
    rw [hneg.deriv]
    ring
  have hv_deriv2 : ∀ t : ℝ, iteratedDeriv 2 v t = -iteratedDeriv 2 u (1 - t) := by
    intro t
    have hdu : Differentiable ℝ (deriv u) := by
      simpa [iteratedDeriv_one] using hu_cd.differentiable_iteratedDeriv 1 (by decide)
    have hcomp : HasDerivAt (fun s : ℝ ↦ deriv u (1 - s))
        (deriv (deriv u) (1 - t) * (-1)) t :=
      (hdu (1 - t)).hasDerivAt.comp t ((hasDerivAt_id t).const_sub (1 : ℝ))
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hv_deriv1, hcomp.deriv,
      iteratedDeriv_succ, iteratedDeriv_one]
    ring
  have hv_eq_u : Set.EqOn v u (Set.Icc 0 1) := by
    refine eqOn_ivpSol_of_contDiffOn L M continuous_zero zero_lt_one
      hv_cd.contDiffOn (fun t ht ↦ ?_) (by constructor <;> norm_num) (fun j ↦ ?_)
    · rw [L.applyWithin_eq_apply (uniqueDiffOn_Icc zero_lt_one) ht hv_cd.contDiffAt, L.apply_def]
      simp only [L, dirichletOp_coeff, zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero]
      change iteratedDeriv 2 v t + M * (-u (1 - t)) = 0
      linarith [hu_ode (1 - t), hv_deriv2 t]
    · have hm : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hv_cd.contDiffAt.of_le (Nat.cast_le.mpr j.isLt.le)) hm]
      fin_cases j
      · have h0 : u (1 / 2) = 0 := by
          simpa [u] using iteratedDeriv_ivpSol_initial L M continuous_zero (1 / 2) ![0, 1] 0
        change -u (1 - 1 / 2) = 0
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, h0, neg_zero]
      · rw [iteratedDeriv_one, hv_deriv1, ← iteratedDeriv_one,
          show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        simpa [u] using iteratedDeriv_ivpSol_initial L M continuous_zero (1 / 2) ![0, 1] 1
  have hu_sol : IsLinearBVPSol L M antiperiodicMixedBC 0 0 u := by
    refine isLinearBVPSol_of_contDiff hu_cd (fun t _ ↦ ?_) ?_
    · simpa [L, dirichletOp, LinearDiffOp.apply_def] using hu_ode t
    · have h01 := hv_eq_u (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
      simp only [v, sub_zero] at h01
      have hderiv_rel : iteratedDeriv 1 u 1 = iteratedDeriv 1 u 0 := by
        have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
        have ha : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
        have hd01 : iteratedDeriv 1 v 0 = iteratedDeriv 1 u 0 := by
          rw [← iteratedDerivWithin_eq_iteratedDeriv hs (hv_cd.contDiffAt.of_le (by decide)) ha,
            ← iteratedDerivWithin_eq_iteratedDeriv hs (hu_cd.contDiffAt.of_le (by decide)) ha]
          exact iteratedDerivWithin_congr hv_eq_u ha
        have h1 := hv_deriv1 0
        rw [sub_zero, ← iteratedDeriv_one, ← iteratedDeriv_one] at h1
        linarith
      ext i
      fin_cases i
      · simp [antiperiodicMixedBC, TwoPointBC.eval_apply]; linarith
      · simp [antiperiodicMixedBC, TwoPointBC.eval_apply, hderiv_rel]
  have hu_zero := huniq u hu_sol
  have hm : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hd_zero : iteratedDeriv 1 u (1 / 2) = 0 := by
    rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hu_cd.contDiffAt.of_le (by decide)) hm,
      iteratedDerivWithin_congr hu_zero hm, iteratedDerivWithin_const_zero]
  have hd_one : iteratedDeriv 1 u (1 / 2) = 1 := by
    simpa [u] using iteratedDeriv_ivpSol_initial L M continuous_zero (1 / 2) ![0, 1] 1
  linarith

end Witnesses

end ODE
