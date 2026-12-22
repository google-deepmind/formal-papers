module

public import PaperLib.Dynamics.DifferenceEquation.MonotoneDelay
public import PaperLib.Dynamics.DifferenceEquation.Stability

import PaperLib.LinearAlgebra.Matrix.CompanionRegular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Clark's Local Stability Criterion and Nonautonomous Monotone Lag Comparison

This module develops local linearization stability and nonautonomous monotone comparison theory for
lag-ordered higher-order difference equations $x_{n+1} = f(x_n, x_{n-1}, \dots, x_{n-k})$:

1. **Lag-ordered `(k + 1)`-step recurrences and companion shift map (`Dynamics`)**:
   `Dynamics.IsLagSolution`, its index-reversal equivalence with `Dynamics.IsDelaySolution`, the
   first-order state-space shift operator `Dynamics.lagShiftMap`, and the canonical trajectory
   `Dynamics.lagOrbit` relating state-space iterates `(lagShiftMap f)^[n]` to scalar lag solutions.
2. **Clark companion matrices, characteristic polynomials, and Schur stability (`Matrix`)**:
   `Matrix.clarkCompanion`, its matrix-vector action, its characteristic polynomial
   `X ^ (k + 1) - ∑ i, C (q i) * X ^ (k - i.val)` over arbitrary commutative rings, complex root
   modulus bounds under `∑ i, |q i| < 1`, and block-contraction Schur stability
   `Matrix.isSchurStable_clarkCompanion`.
3. **Clark's local asymptotic stability theorem (`Dynamics`)**: Fréchet differentiation of
   `Dynamics.lagShiftMap` into `Matrix.clarkCompanion`, quantitative local geometric contraction,
   state-space local asymptotic stability (unconditional and relative to arbitrary subsets), and
   scalar sequence-level local asymptotic stability whenever `∑ i, |q i| < 1`.
4. **Nonautonomous monotone lag comparison (`Dynamics`)**: sub- and super-solution comparison on
   `ℕ` (`Dynamics.le_of_monotone_lag_comparison`), `ℤ`
   (`Dynamics.le_of_monotone_int_lag_comparison`), and two-step `ℤ` recurrences
   (`Dynamics.le_of_monotone_twoStep_comparison`) over arbitrary preorders.
5. **Nonlinear positive witness and boundary sharpness counterexample**: smooth nonlinear two-step
   local stability witness `Dynamics.clarkSinStep` (`|1/3| + |1/3| < 1`) and period-4 boundary
   counterexamples at `∑ i, |q i| = 1` (`q = ![0, -1]`) refuting both Schur stability of
   `Matrix.clarkCompanion` and local asymptotic stability of `Dynamics.lagShiftMap`.

## Main declarations

- `Dynamics.IsLagSolution`, `Dynamics.isLagSolution_iff_isDelaySolution`, `Dynamics.lagShiftMap`,
  `Dynamics.lagOrbit`, `Dynamics.iterate_lagShiftMap_apply_of_isLagSolution`,
  `Dynamics.iterate_lagShiftMap_apply_lagOrbit`, `Dynamics.isLagSolution_lagOrbit`.
- `Matrix.clarkCompanion`, `Matrix.clarkCompanion_mulVec`, `Matrix.charpoly_clarkCompanion`,
  `Matrix.norm_lt_one_of_clark_poly_eq_zero`,
  `Matrix.norm_lt_one_of_aeval_charpoly_clarkCompanion_eq_zero`,
  `Matrix.norm_pow_clarkCompanion_mulVec_le`, `Matrix.isSchurStable_clarkCompanion`.
- `Dynamics.hasFDerivAt_sum_smul_proj_of_eq`, `Dynamics.hasFDerivAt_lagShiftMap`,
  `Dynamics.exists_norm_iterate_lagShiftMap_sub_le_of_sum_abs_lt_one`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_lagShiftMap_of_sum_abs_lt_one`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStableIn_lagShiftMap_of_sum_abs_lt_one`,
  `Dynamics.isLocallyAsymptoticallyStable_isLagSolution_of_sum_abs_lt_one`.
- `Dynamics.le_of_monotone_lag_comparison`, `Dynamics.le_of_monotone_int_lag_comparison`,
  `Dynamics.le_of_monotone_twoStep_comparison`.
- `Dynamics.clarkSinStep`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_lagShiftMap_clarkSinStep`,
  `Dynamics.isLocallyAsymptoticallyStable_isLagSolution_clarkSinStep`,
  `Dynamics.not_isSchurStable_clarkCompanion_zero_neg_one`,
  `Dynamics.not_isDiscreteLocallyAsymptoticallyStable_lagShiftMap_neg_snd`.

## References

* Erkan Taşdemir, Melih Göcen, Yüksel Soykan, *Global Dynamical Behaviours and Periodicity of a
  Certain Quadratic-Rational Difference Equation with Delay*, arXiv:2112.09983 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology Matrix Polynomial

/-! ### 1. Lag-ordered `(k + 1)`-step recurrences and companion shift map -/

namespace Dynamics

section LagRecurrence

variable {α : Type*} {k : ℕ}

/-- A sequence `x : ℕ → α` is a solution of the autonomous lag-ordered `(k + 1)`-step recurrence
$x_{n+k+1} = f(x_{n+k}, x_{n+k-1}, \dots, x_n)$ if
`x (n + k + 1) = f (fun i : Fin (k + 1) ↦ x (n + k - i.val))` holds for every `n : ℕ`. -/
def IsLagSolution (f : (Fin (k + 1) → α) → α) (x : ℕ → α) : Prop :=
  ∀ n : ℕ, x (n + k + 1) = f (fun i : Fin (k + 1) ↦ x (n + k - i.val))

/-- Definitional unfolding of `Dynamics.IsLagSolution`. -/
theorem isLagSolution_def (f : (Fin (k + 1) → α) → α) (x : ℕ → α) :
    IsLagSolution f x =
      ∀ n : ℕ, x (n + k + 1) = f (fun i : Fin (k + 1) ↦ x (n + k - i.val)) := rfl

@[simp, grind =]
theorem isLagSolution_iff {f : (Fin (k + 1) → α) → α} {x : ℕ → α} :
    IsLagSolution f x ↔
      ∀ n : ℕ, x (n + k + 1) = f (fun i : Fin (k + 1) ↦ x (n + k - i.val)) := Iff.rfl

/-- Applying `IsLagSolution` at step `n` yields the lag-ordered `(k + 1)`-step recurrence. -/
theorem IsLagSolution.apply {f : (Fin (k + 1) → α) → α} {x : ℕ → α}
    (hx : IsLagSolution f x) (n : ℕ) :
    x (n + k + 1) = f (fun i : Fin (k + 1) ↦ x (n + k - i.val)) := hx n

/-- Autonomous lag solutions are invariant under forward time shifts `n ↦ x (m + n)`. -/
theorem IsLagSolution.shift {f : (Fin (k + 1) → α) → α} {x : ℕ → α}
    (hx : IsLagSolution f x) (m : ℕ) :
    IsLagSolution f (fun n ↦ x (m + n)) := by
  intro n; dsimp only
  have hstep : m + (n + k + 1) = (m + n) + k + 1 := by omega
  rw [hstep, hx (m + n)]; congr 1; ext i; congr 1; omega

/-- A constant sequence `fun _ ↦ c` is a lag solution for `f` if and only if `c` is a fixed point
of the diagonal map `u ↦ f (fun _ ↦ u)`. -/
theorem isLagSolution_const_iff {f : (Fin (k + 1) → α) → α} {c : α} :
    IsLagSolution f (fun _ ↦ c) ↔ f (fun _ ↦ c) = c :=
  ⟨fun h ↦ (h 0).symm, fun h _ ↦ h.symm⟩

/-- Equivalence between lag-ordered solutions `IsLagSolution f x` and chronological delay solutions
`IsDelaySolution (fun u ↦ f (u ∘ Fin.rev)) x` via `Fin.rev` index reversal. -/
theorem isLagSolution_iff_isDelaySolution {f : (Fin (k + 1) → α) → α} {x : ℕ → α} :
    IsLagSolution f x ↔
      IsDelaySolution (fun u : Fin (k + 1) → α ↦ f (u ∘ Fin.rev)) x := by
  rw [isLagSolution_iff, isDelaySolution_iff]
  refine forall_congr' fun n ↦ ?_
  have hidx : n + (k + 1) = n + k + 1 := by omega
  have hfun : (fun i : Fin (k + 1) ↦ x (n + k - i.val)) =
      ((fun j : Fin (k + 1) ↦ x (n + j.val)) ∘ Fin.rev) := by
    ext i; simp only [Function.comp_apply, Fin.val_rev]; congr 1; omega
  rw [hidx, hfun]

/-- First-order companion shift map on `(Fin (k + 1) → α)` associated to a lag-ordered step
function `f`, sending `(u_0, u_1, …, u_k)` to `(f u, u_0, …, u_{k-1})`. -/
def lagShiftMap (f : (Fin (k + 1) → α) → α) (u : Fin (k + 1) → α) : Fin (k + 1) → α :=
  Fin.cons (f u) (Fin.init u)

/-- Definitional unfolding of `Dynamics.lagShiftMap`. -/
theorem lagShiftMap_def (f : (Fin (k + 1) → α) → α) (u : Fin (k + 1) → α) :
    lagShiftMap f u = Fin.cons (f u) (Fin.init u) := rfl

@[simp, grind =]
theorem lagShiftMap_zero (f : (Fin (k + 1) → α) → α) (u : Fin (k + 1) → α) :
    lagShiftMap f u 0 = f u := by simp [lagShiftMap_def]

@[simp, grind =]
theorem lagShiftMap_succ (f : (Fin (k + 1) → α) → α) (u : Fin (k + 1) → α) (i : Fin k) :
    lagShiftMap f u i.succ = u i.castSucc := by simp [lagShiftMap_def, Fin.init]

/-- A constant vector `fun _ ↦ c` is a fixed point of `lagShiftMap f` if and only if `c` is a
diagonal equilibrium `f (fun _ ↦ c) = c`. -/
theorem lagShiftMap_const_iff {f : (Fin (k + 1) → α) → α} {c : α} :
    lagShiftMap f (fun _ ↦ c) = (fun _ ↦ c) ↔ f (fun _ ↦ c) = c := by
  refine ⟨fun h ↦ by simpa using congr_fun h 0, fun h ↦ ?_⟩
  ext j; cases j using Fin.cases with
  | zero => simpa using h
  | succ i => simp

/-- Along any lag solution `x`, iterating `lagShiftMap f` on the initial lag state
`fun i ↦ x (k - i.val)` tracks the sliding lag window `fun i ↦ x (n + k - i.val)`. -/
theorem iterate_lagShiftMap_apply_of_isLagSolution {f : (Fin (k + 1) → α) → α} {x : ℕ → α}
    (hx : IsLagSolution f x) (n : ℕ) (i : Fin (k + 1)) :
    ((lagShiftMap f)^[n] (fun j : Fin (k + 1) ↦ x (k - j.val))) i = x (n + k - i.val) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases i using Fin.cases with
    | zero =>
      rw [lagShiftMap_zero, Fin.val_zero, Nat.sub_zero]
      have hvec : (lagShiftMap f)^[n] (fun j : Fin (k + 1) ↦ x (k - j.val)) =
          fun j : Fin (k + 1) ↦ x (n + k - j.val) := funext ih
      rw [hvec, ← hx n]; congr 1; omega
    | succ i' =>
      rw [lagShiftMap_succ, ih i'.castSucc]
      congr 1; simp only [Fin.val_castSucc, Fin.val_succ]; omega

/-- Canonical scalar trajectory `ℕ → α` generated from a lag-ordered initial state
`u₀ : Fin (k + 1) → α` (`u₀ i = x (k - i.val)`) via iterates of `lagShiftMap f`. -/
def lagOrbit (f : (Fin (k + 1) → α) → α) (u₀ : Fin (k + 1) → α) (m : ℕ) : α :=
  if h : m ≤ k then u₀ ⟨k - m, by omega⟩ else ((lagShiftMap f)^[m - k] u₀) 0

/-- Definitional unfolding of `Dynamics.lagOrbit`. -/
theorem lagOrbit_def (f : (Fin (k + 1) → α) → α) (u₀ : Fin (k + 1) → α) (m : ℕ) :
    lagOrbit f u₀ m =
      if h : m ≤ k then u₀ ⟨k - m, by omega⟩ else ((lagShiftMap f)^[m - k] u₀) 0 := rfl

@[simp, grind =]
theorem lagOrbit_of_le (f : (Fin (k + 1) → α) → α) (u₀ : Fin (k + 1) → α) {m : ℕ} (hm : m ≤ k) :
    lagOrbit f u₀ m = u₀ ⟨k - m, by omega⟩ := by simp [lagOrbit_def, hm]

/-- Evaluation of `lagOrbit` strictly past the initial window (`k < m`). -/
theorem lagOrbit_of_lt (f : (Fin (k + 1) → α) → α) (u₀ : Fin (k + 1) → α) {m : ℕ} (hm : k < m) :
    lagOrbit f u₀ m = ((lagShiftMap f)^[m - k] u₀) 0 := by
  have hnot : ¬ m ≤ k := by omega
  simp [lagOrbit_def, hnot]

/-- Iterates of `lagShiftMap f` on any initial state `u₀` recover the sliding lag window of
`lagOrbit f u₀`. -/
theorem iterate_lagShiftMap_apply_lagOrbit (f : (Fin (k + 1) → α) → α)
    (u₀ : Fin (k + 1) → α) (n : ℕ) (i : Fin (k + 1)) :
    ((lagShiftMap f)^[n] u₀) i = lagOrbit f u₀ (n + k - i.val) := by
  induction n generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.zero_add]
    rw [lagOrbit_of_le f u₀ (by omega)]; congr 1; ext; dsimp only; omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases i using Fin.cases with
    | zero =>
      rw [lagShiftMap_zero, Fin.val_zero, Nat.sub_zero, lagOrbit_of_lt f u₀ (by omega)]
      have hsub : n + 1 + k - k = n + 1 := by omega
      rw [hsub, Function.iterate_succ_apply', lagShiftMap_zero]
    | succ i' =>
      rw [lagShiftMap_succ, ih i'.castSucc]
      congr 1; simp only [Fin.val_castSucc, Fin.val_succ]; omega

/-- Every canonically constructed `lagOrbit f u₀` is a lag solution for `f`. -/
theorem isLagSolution_lagOrbit (f : (Fin (k + 1) → α) → α) (u₀ : Fin (k + 1) → α) :
    IsLagSolution f (lagOrbit f u₀) := by
  intro n
  have hlhs : lagOrbit f u₀ (n + k + 1) = ((lagShiftMap f)^[n + 1] u₀) 0 := by
    have h0 := iterate_lagShiftMap_apply_lagOrbit f u₀ (n + 1) 0
    simpa [show n + 1 + k = n + k + 1 by omega] using h0.symm
  rw [hlhs, Function.iterate_succ_apply', lagShiftMap_zero]
  exact congrArg f (funext (iterate_lagShiftMap_apply_lagOrbit f u₀ n))

/-- Every lag solution `x` coincides with `lagOrbit f (fun i ↦ x (k - i.val))`. -/
theorem eq_lagOrbit_of_isLagSolution {f : (Fin (k + 1) → α) → α} {x : ℕ → α}
    (hx : IsLagSolution f x) :
    x = lagOrbit f (fun i : Fin (k + 1) ↦ x (k - i.val)) := by
  ext m
  by_cases hm : m ≤ k
  · rw [lagOrbit_of_le _ _ hm]; dsimp only; congr 1; omega
  · rw [lagOrbit_of_lt _ _ (by omega)]
    have h := iterate_lagShiftMap_apply_of_isLagSolution hx (m - k) 0
    simpa [show m - k + k = m by omega] using h.symm

end LagRecurrence

end Dynamics

/-! ### 2. Clark companion matrix, characteristic polynomial, root bound, and Schur stability -/

namespace Matrix

section ClarkCompanionBasic

/-- The **Clark companion matrix** associated to `q : Fin (k + 1) → R`, having `q` along row `0`,
`1` along the first subdiagonal (`i = j + 1`), and `0` elsewhere. -/
def clarkCompanion {R : Type*} [Zero R] [One R] {k : ℕ} (q : Fin (k + 1) → R) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  Matrix.of fun i j ↦ Fin.cases (q j) (fun i' ↦ if j = i'.castSucc then 1 else 0) i

/-- Definitional unfolding of `Matrix.clarkCompanion`. -/
theorem clarkCompanion_def {R : Type*} [Zero R] [One R] {k : ℕ} (q : Fin (k + 1) → R) :
    clarkCompanion q =
      Matrix.of fun i j ↦ Fin.cases (q j) (fun i' ↦ if j = i'.castSucc then 1 else 0) i := rfl

/-- Entry formula for `Matrix.clarkCompanion`. -/
theorem clarkCompanion_apply {R : Type*} [Zero R] [One R] {k : ℕ}
    (q : Fin (k + 1) → R) (i j : Fin (k + 1)) :
    clarkCompanion q i j =
      Fin.cases (q j) (fun i' ↦ if j = i'.castSucc then 1 else 0) i := rfl

@[simp, grind =]
theorem clarkCompanion_zero {R : Type*} [Zero R] [One R] {k : ℕ}
    (q : Fin (k + 1) → R) (j : Fin (k + 1)) :
    clarkCompanion q 0 j = q j := rfl

@[simp, grind =]
theorem clarkCompanion_succ_castSucc {R : Type*} [Zero R] [One R] {k : ℕ}
    (q : Fin (k + 1) → R) (i : Fin k) :
    clarkCompanion q i.succ i.castSucc = 1 := by simp [clarkCompanion_apply]

/-- Off-subdiagonal entries in rows `i.succ` of `Matrix.clarkCompanion` vanish. -/
theorem clarkCompanion_succ_of_ne {R : Type*} [Zero R] [One R] {k : ℕ}
    (q : Fin (k + 1) → R) (i : Fin k) {j : Fin (k + 1)} (hj : j ≠ i.castSucc) :
    clarkCompanion q i.succ j = 0 := by simp [clarkCompanion_apply, hj]

/-- Matrix-vector product for `Matrix.clarkCompanion`: `(clarkCompanion q *ᵥ v)` prepends
`∑ j, q j * v j` to `Fin.init v`. -/
theorem clarkCompanion_mulVec {R : Type*} [NonAssocSemiring R] {k : ℕ}
    (q v : Fin (k + 1) → R) :
    clarkCompanion q *ᵥ v = Fin.cons (∑ j, q j * v j) (Fin.init v) := by
  ext i; cases i using Fin.cases with
  | zero => simp [Matrix.mulVec, dotProduct]
  | succ i' =>
    simp only [Matrix.mulVec, dotProduct, Fin.cons_succ, Fin.init]
    rw [Fintype.sum_eq_single i'.castSucc]
    · simp
    · intro j hj; rw [clarkCompanion_succ_of_ne q i' hj, zero_mul]

end ClarkCompanionBasic

section Charpoly

private lemma reindex_revPerm_clarkCompanion {R : Type*} [AddGroup R] [One R] {k : ℕ}
    (q : Fin (k + 1) → R) :
    Matrix.reindex Fin.revPerm Fin.revPerm (clarkCompanion q) = kostantCompanion (-q) := by
  ext i j
  rw [reindex_apply, submatrix_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.revPerm_apply]
  rcases Fin.eq_zero_or_eq_succ i.rev with hrev | ⟨i', hrev⟩
  · have hi : i.val + 1 = k + 1 := by
      have hv := congrArg Fin.val hrev
      simp only [Fin.val_rev, Fin.val_zero] at hv; omega
    have hkj : k + 1 ≠ j.val := Nat.ne_of_gt j.isLt
    rw [hrev]
    simp [clarkCompanion_zero, kostantCompanion_apply, hi, hkj]
  · have hv := congrArg Fin.val hrev
    simp only [Fin.val_rev, Fin.val_succ] at hv
    have hi_ne : i.val + 1 ≠ k + 1 := by omega
    have hcond : (j.rev = i'.castSucc) ↔ (i.val + 1 = j.val) := by
      rw [Fin.ext_iff]; simp only [Fin.val_rev, Fin.val_castSucc]; omega
    rw [hrev]
    simp only [clarkCompanion_apply, Fin.cases_succ, kostantCompanion_apply, hi_ne, ↓reduceIte,
      hcond]

/-- Over any commutative ring `R`, the characteristic polynomial of `Matrix.clarkCompanion q` is
`X ^ (k + 1) - ∑ i : Fin (k + 1), C (q i) * X ^ (k - i.val)`. -/
theorem charpoly_clarkCompanion {R : Type*} [CommRing R] {k : ℕ} (q : Fin (k + 1) → R) :
    (clarkCompanion q).charpoly =
      Polynomial.X ^ (k + 1) -
        ∑ i : Fin (k + 1), Polynomial.C (q i) * Polynomial.X ^ (k - i.val) := by
  rw [← Matrix.charpoly_reindex Fin.revPerm (clarkCompanion q), reindex_revPerm_clarkCompanion,
    charpoly_kostantCompanion]
  have hsum : (∑ j : Fin (k + 1), Polynomial.C ((-q) (Fin.rev j)) * Polynomial.X ^ j.val) =
      -∑ i : Fin (k + 1), Polynomial.C (q i) * Polynomial.X ^ (k - i.val) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, Pi.neg_apply, map_neg, neg_mul,
      Finset.sum_neg_distrib]
    refine neg_inj.mpr (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hsub : k + 1 - (i.val + 1) = k - i.val := by omega
    rw [hsub]
  rw [hsum, sub_eq_add_neg]

end Charpoly

section RootBoundAndSchur

/-- **Clark characteristic polynomial root bound**: if `∑ i : Fin (k + 1), |q i| < 1`, then every
complex root `z : ℂ` of `z ^ (k + 1) - ∑ i : Fin (k + 1), (q i : ℂ) * z ^ (k - i.val) = 0` lies
strictly inside the open unit disk (`‖z‖ < 1`). -/
theorem norm_lt_one_of_clark_poly_eq_zero {k : ℕ} {q : Fin (k + 1) → ℝ}
    (hq : ∑ i : Fin (k + 1), |q i| < 1) {z : ℂ}
    (hz : z ^ (k + 1) - ∑ i : Fin (k + 1), (q i : ℂ) * z ^ (k - i.val) = 0) :
    ‖z‖ < 1 := by
  by_contra hnot
  have hge : 1 ≤ ‖z‖ := le_of_not_gt hnot
  have hz_pos : 0 < ‖z‖ ^ (k + 1) := pow_pos (zero_lt_one.trans_le hge) (k + 1)
  have heq : z ^ (k + 1) = ∑ i : Fin (k + 1), (q i : ℂ) * z ^ (k - i.val) := sub_eq_zero.mp hz
  have hlt : ‖z‖ ^ (k + 1) < ‖z‖ ^ (k + 1) := by
    calc ‖z‖ ^ (k + 1)
        = ‖z ^ (k + 1)‖ := (norm_pow z (k + 1)).symm
      _ = ‖∑ i : Fin (k + 1), (q i : ℂ) * z ^ (k - i.val)‖ := by rw [heq]
      _ ≤ ∑ i : Fin (k + 1), ‖(q i : ℂ) * z ^ (k - i.val)‖ := norm_sum_le _ _
      _ = ∑ i : Fin (k + 1), |q i| * ‖z‖ ^ (k - i.val) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            norm_pow]
      _ ≤ ∑ i : Fin (k + 1), |q i| * ‖z‖ ^ (k + 1) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge (by omega)) (abs_nonneg _)
      _ = (∑ i : Fin (k + 1), |q i|) * ‖z‖ ^ (k + 1) := (Finset.sum_mul _ _ _).symm
      _ < 1 * ‖z‖ ^ (k + 1) := mul_lt_mul_of_pos_right hq hz_pos
      _ = ‖z‖ ^ (k + 1) := one_mul _
  exact lt_irrefl _ hlt

/-- Every complex eigenvalue (root of `(clarkCompanion q).charpoly`) satisfies `‖z‖ < 1` whenever
`∑ i : Fin (k + 1), |q i| < 1`. -/
theorem norm_lt_one_of_aeval_charpoly_clarkCompanion_eq_zero {k : ℕ} {q : Fin (k + 1) → ℝ}
    (hq : ∑ i : Fin (k + 1), |q i| < 1) {z : ℂ}
    (hz : Polynomial.aeval z (clarkCompanion q).charpoly = 0) :
    ‖z‖ < 1 := by
  rw [charpoly_clarkCompanion, map_sub, map_pow, Polynomial.aeval_X, map_sum] at hz
  refine norm_lt_one_of_clark_poly_eq_zero hq ?_
  simpa [Polynomial.aeval_C, Complex.coe_algebraMap] using hz

private lemma abs_clarkCompanion_mulVec_zero_le {k : ℕ} (q v : Fin (k + 1) → ℝ) :
    |(clarkCompanion q *ᵥ v) 0| ≤ (∑ i : Fin (k + 1), |q i|) * ‖v‖ := by
  rw [clarkCompanion_mulVec, Fin.cons_zero]
  calc |∑ j : Fin (k + 1), q j * v j|
      ≤ ∑ j : Fin (k + 1), |q j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (k + 1), |q j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul (q j) (v j)
    _ ≤ ∑ j : Fin (k + 1), |q j| * ‖v‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ i : Fin (k + 1), |q i|) * ‖v‖ := (Finset.sum_mul _ _ _).symm

private lemma abs_pow_clarkCompanion_mulVec_split_le {k : ℕ} {q : Fin (k + 1) → ℝ}
    (hq : ∑ i : Fin (k + 1), |q i| ≤ 1) (v : Fin (k + 1) → ℝ) (r : ℕ) (j : Fin (k + 1)) :
    (j.val < r → |((clarkCompanion q ^ r) *ᵥ v) j| ≤ (∑ i : Fin (k + 1), |q i|) * ‖v‖) ∧
      (r ≤ j.val → |((clarkCompanion q ^ r) *ᵥ v) j| ≤ ‖v‖) := by
  let ρ : ℝ := ∑ i : Fin (k + 1), |q i|
  have hρ_nn : 0 ≤ ρ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  induction r generalizing j with
  | zero =>
    refine ⟨fun hj ↦ absurd hj (Nat.not_lt_zero _), fun _ ↦ ?_⟩
    simpa only [pow_zero, one_mulVec, Real.norm_eq_abs] using norm_le_pi_norm v j
  | succ r ih =>
    have hw_norm : ‖(clarkCompanion q ^ r) *ᵥ v‖ ≤ ‖v‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun l ↦ ?_
      rw [Real.norm_eq_abs]
      rcases lt_or_ge l.val r with hlt | hge
      · exact ((ih l).1 hlt).trans (mul_le_of_le_one_left (norm_nonneg v) hq)
      · exact (ih l).2 hge
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    cases j using Fin.cases with
    | zero =>
      refine ⟨fun _ ↦ ?_, fun hge ↦ absurd hge (by simp)⟩
      exact (abs_clarkCompanion_mulVec_zero_le q _).trans
        (mul_le_mul_of_nonneg_left hw_norm hρ_nn)
    | succ j' =>
      rw [clarkCompanion_mulVec, Fin.cons_succ, Fin.init]
      refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
      · exact (ih j'.castSucc).1 (by simp only [Fin.val_succ, Fin.val_castSucc] at hlt ⊢; omega)
      · exact (ih j'.castSucc).2 (by simp only [Fin.val_succ, Fin.val_castSucc] at hge ⊢; omega)

/-- Block contraction estimate for powers of `Matrix.clarkCompanion q`: when
`∑ i : Fin (k + 1), |q i| ≤ 1`, every power `n : ℕ` satisfies
`‖(clarkCompanion q ^ n) *ᵥ v‖ ≤ (∑ i, |q i|) ^ (n / (k + 1)) * ‖v‖`. -/
theorem norm_pow_clarkCompanion_mulVec_le {k : ℕ} {q : Fin (k + 1) → ℝ}
    (hq : ∑ i : Fin (k + 1), |q i| ≤ 1) (v : Fin (k + 1) → ℝ) (n : ℕ) :
    ‖(clarkCompanion q ^ n) *ᵥ v‖ ≤
      (∑ i : Fin (k + 1), |q i|) ^ (n / (k + 1)) * ‖v‖ := by
  let ρ : ℝ := ∑ i : Fin (k + 1), |q i|
  have hρ_nn : 0 ≤ ρ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hblock1 : ∀ w : Fin (k + 1) → ℝ,
      ‖(clarkCompanion q ^ (k + 1)) *ᵥ w‖ ≤ ρ * ‖w‖ := fun w ↦ by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hρ_nn (norm_nonneg w))).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs]
    exact (abs_pow_clarkCompanion_mulVec_split_le hq w (k + 1) j).1 j.isLt
  have hrem : ∀ (s : ℕ) (w : Fin (k + 1) → ℝ), ‖(clarkCompanion q ^ s) *ᵥ w‖ ≤ ‖w‖ :=
    fun s w ↦ by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun j ↦ ?_
      rw [Real.norm_eq_abs]
      rcases lt_or_ge j.val s with hlt | hge
      · exact ((abs_pow_clarkCompanion_mulVec_split_le hq w s j).1 hlt).trans
          (mul_le_of_le_one_left (norm_nonneg w) hq)
      · exact (abs_pow_clarkCompanion_mulVec_split_le hq w s j).2 hge
  have hmul : ∀ (m : ℕ) (w : Fin (k + 1) → ℝ),
      ‖(clarkCompanion q ^ ((k + 1) * m)) *ᵥ w‖ ≤ ρ ^ m * ‖w‖ := by
    intro m
    induction m with
    | zero => intro w; simp
    | succ m ih =>
      intro w
      have hidx : (k + 1) * (m + 1) = (k + 1) + (k + 1) * m := by ring
      conv_lhs => rw [hidx, pow_add, ← Matrix.mulVec_mulVec]
      calc ‖(clarkCompanion q ^ (k + 1)) *ᵥ ((clarkCompanion q ^ ((k + 1) * m)) *ᵥ w)‖
          ≤ ρ * ‖(clarkCompanion q ^ ((k + 1) * m)) *ᵥ w‖ := hblock1 _
        _ ≤ ρ * (ρ ^ m * ‖w‖) := mul_le_mul_of_nonneg_left (ih w) hρ_nn
        _ = ρ ^ (m + 1) * ‖w‖ := by ring
  have hdiv : n = (k + 1) * (n / (k + 1)) + n % (k + 1) := (Nat.div_add_mod n (k + 1)).symm
  conv_lhs => rw [hdiv, pow_add, ← Matrix.mulVec_mulVec]
  exact (hmul (n / (k + 1)) _).trans
    (mul_le_mul_of_nonneg_left (hrem (n % (k + 1)) v) (pow_nonneg hρ_nn _))

/-- **Schur stability of the Clark companion matrix**: if `∑ i : Fin (k + 1), |q i| < 1`, then
`Matrix.clarkCompanion q` is Schur stable (`(clarkCompanion q) ^ n → 0` as `n → ∞`). -/
theorem isSchurStable_clarkCompanion {k : ℕ} {q : Fin (k + 1) → ℝ}
    (hq : ∑ i : Fin (k + 1), |q i| < 1) :
    (clarkCompanion q).IsSchurStable := by
  let ρ : ℝ := ∑ i : Fin (k + 1), |q i|
  have hρ_nn : 0 ≤ ρ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hdiv_atTop : Tendsto (fun n : ℕ ↦ n / (k + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun R ↦
      ⟨R * (k + 1), fun n hn ↦ (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr hn⟩
  have hpow_lim : Tendsto (fun n : ℕ ↦ ρ ^ (n / (k + 1))) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hq).comp hdiv_atTop
  rw [isSchurStable_iff]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  let e : Fin (k + 1) → ℝ := Pi.single j 1
  have he_norm : ‖e‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l ↦ ?_
    by_cases hlj : l = j <;> simp [e, hlj]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_) hpow_lim)
  have hentry : ((clarkCompanion q ^ n) *ᵥ e) i = (clarkCompanion q ^ n) i j := by simp [e]
  calc ‖(clarkCompanion q ^ n) i j‖
      = ‖((clarkCompanion q ^ n) *ᵥ e) i‖ := by rw [hentry]
    _ ≤ ‖(clarkCompanion q ^ n) *ᵥ e‖ := norm_le_pi_norm _ i
    _ ≤ ρ ^ (n / (k + 1)) * ‖e‖ := norm_pow_clarkCompanion_mulVec_le hq.le e n
    _ ≤ ρ ^ (n / (k + 1)) * 1 := mul_le_mul_of_nonneg_left he_norm (pow_nonneg hρ_nn _)
    _ = ρ ^ (n / (k + 1)) := mul_one _

end RootBoundAndSchur

end Matrix

/-! ### 3. Clark's local asymptotic stability theorem -/

namespace Dynamics

section ClarkStability

/-- Rewriting a Fréchet derivative `L : (ι → ℝ) →L[ℝ] ℝ` whose action equals `∑ i, q i * v i`
into the coordinate-projection sum `∑ i, q i • ContinuousLinearMap.proj i`. -/
theorem hasFDerivAt_sum_smul_proj_of_eq {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} {L : (ι → ℝ) →L[ℝ] ℝ} {q : ι → ℝ} {u : ι → ℝ}
    (hf : HasFDerivAt f L u) (hLq : ∀ v : ι → ℝ, L v = ∑ i : ι, q i * v i) :
    HasFDerivAt f (∑ i : ι, (q i • ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) u := by
  have hL : L = ∑ i : ι, (q i • ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) := by
    ext v; simp [hLq v]
  exact hL ▸ hf

/-- If `f : (Fin (k + 1) → ℝ) → ℝ` has Fréchet derivative `∑ i, q i • ContinuousLinearMap.proj i`
at `u`, then `lagShiftMap f` has Fréchet derivative represented by `Matrix.clarkCompanion q` at
`u`. -/
theorem hasFDerivAt_lagShiftMap {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ} {q : Fin (k + 1) → ℝ}
    {u : Fin (k + 1) → ℝ}
    (hf : HasFDerivAt f
      (∑ i : Fin (k + 1), (q i • ContinuousLinearMap.proj i : (Fin (k + 1) → ℝ) →L[ℝ] ℝ)) u) :
    HasFDerivAt (lagShiftMap f)
      (Matrix.mulVecLin (Matrix.clarkCompanion q)).toContinuousLinearMap u := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  cases i using Fin.cases with
  | zero =>
    have hcomp :
        (ContinuousLinearMap.proj (0 : Fin (k + 1))).comp
          (Matrix.mulVecLin (Matrix.clarkCompanion q)).toContinuousLinearMap =
        ∑ j : Fin (k + 1), (q j • ContinuousLinearMap.proj j : (Fin (k + 1) → ℝ) →L[ℝ] ℝ) := by
      ext v; change (Matrix.clarkCompanion q *ᵥ v) 0 = _; simp [Matrix.clarkCompanion_mulVec]
    rw [hcomp]; simpa [lagShiftMap_zero] using hf
  | succ i' =>
    have hcomp :
        (ContinuousLinearMap.proj i'.succ).comp
          (Matrix.mulVecLin (Matrix.clarkCompanion q)).toContinuousLinearMap =
        ContinuousLinearMap.proj i'.castSucc := by
      ext v; change (Matrix.clarkCompanion q *ᵥ v) i'.succ = _
      simp [Matrix.clarkCompanion_mulVec, Fin.init]
    rw [hcomp]; simpa [lagShiftMap_succ] using hasFDerivAt_apply i'.castSucc u

/-- **Quantitative Clark contraction theorem**: if `xstar` is a diagonal equilibrium of
`f : (Fin (k + 1) → ℝ) → ℝ` with partial derivatives `q` at `fun _ ↦ xstar` satisfying
`∑ i, |q i| < 1`, then iterates of `lagShiftMap f` contract exponentially toward `fun _ ↦ xstar`
on a neighborhood of `fun _ ↦ xstar`. -/
theorem exists_norm_iterate_lagShiftMap_sub_le_of_sum_abs_lt_one
    {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ} {q : Fin (k + 1) → ℝ} {xstar : ℝ}
    (hfix : f (fun _ ↦ xstar) = xstar)
    (hf : HasFDerivAt f
      (∑ i : Fin (k + 1), (q i • ContinuousLinearMap.proj i : (Fin (k + 1) → ℝ) →L[ℝ] ℝ))
      (fun _ ↦ xstar))
    (hq : ∑ i : Fin (k + 1), |q i| < 1) :
    ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ u : Fin (k + 1) → ℝ, ‖u - (fun _ ↦ xstar)‖ < δ → ∀ n : ℕ,
        ‖(lagShiftMap f)^[n] u - (fun _ ↦ xstar)‖ ≤ C * γ ^ n * ‖u - (fun _ ↦ xstar)‖ :=
  exists_norm_iterate_sub_le_of_isSchurStable
    (lagShiftMap_const_iff.mpr hfix) (hasFDerivAt_lagShiftMap hf)
    (Matrix.isSchurStable_clarkCompanion hq)

/-- **Clark's local asymptotic stability theorem** (state-space form): if `f (fun _ ↦ xstar) =
xstar`, `HasFDerivAt f (∑ i, q i • ContinuousLinearMap.proj i) (fun _ ↦ xstar)`, and
`∑ i, |q i| < 1`, then `fun _ ↦ xstar` is discrete-time locally asymptotically stable under
`lagShiftMap f`. -/
theorem isDiscreteLocallyAsymptoticallyStable_lagShiftMap_of_sum_abs_lt_one
    {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ} {q : Fin (k + 1) → ℝ} {xstar : ℝ}
    (hfix : f (fun _ ↦ xstar) = xstar)
    (hf : HasFDerivAt f
      (∑ i : Fin (k + 1), (q i • ContinuousLinearMap.proj i : (Fin (k + 1) → ℝ) →L[ℝ] ℝ))
      (fun _ ↦ xstar))
    (hq : ∑ i : Fin (k + 1), |q i| < 1) :
    IsDiscreteLocallyAsymptoticallyStable (lagShiftMap f) (fun _ ↦ xstar) :=
  isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
    (lagShiftMap_const_iff.mpr hfix) (hasFDerivAt_lagShiftMap hf)
    (Matrix.isSchurStable_clarkCompanion hq)

/-- **Clark's local asymptotic stability theorem relative to a domain `s`**: under
`f (fun _ ↦ xstar) = xstar`, `HasFDerivAt f (∑ i, q i • ContinuousLinearMap.proj i)
(fun _ ↦ xstar)`, and `∑ i, |q i| < 1`, `fun _ ↦ xstar` is discrete-time locally asymptotically
stable relative to any subset `s : Set (Fin (k + 1) → ℝ)`. -/
theorem isDiscreteLocallyAsymptoticallyStableIn_lagShiftMap_of_sum_abs_lt_one
    {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ} {q : Fin (k + 1) → ℝ} {xstar : ℝ}
    (hfix : f (fun _ ↦ xstar) = xstar)
    (hf : HasFDerivAt f
      (∑ i : Fin (k + 1), (q i • ContinuousLinearMap.proj i : (Fin (k + 1) → ℝ) →L[ℝ] ℝ))
      (fun _ ↦ xstar))
    (hq : ∑ i : Fin (k + 1), |q i| < 1) (s : Set (Fin (k + 1) → ℝ)) :
    IsDiscreteLocallyAsymptoticallyStableIn (lagShiftMap f) s (fun _ ↦ xstar) :=
  (isDiscreteLocallyAsymptoticallyStable_lagShiftMap_of_sum_abs_lt_one hfix hf hq).mono
    (Set.subset_univ s)

/-- **Clark's local asymptotic stability theorem** (scalar sequence form): if
`f (fun _ ↦ xstar) = xstar`, `HasFDerivAt f (∑ i, q i • ContinuousLinearMap.proj i)
(fun _ ↦ xstar)`, and `∑ i, |q i| < 1`, then `xstar` is Lyapunov stable and locally attracting
among all scalar lag solutions `IsLagSolution f x`. -/
theorem isLocallyAsymptoticallyStable_isLagSolution_of_sum_abs_lt_one
    {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ} {q : Fin (k + 1) → ℝ} {xstar : ℝ}
    (hfix : f (fun _ ↦ xstar) = xstar)
    (hf : HasFDerivAt f
      (∑ i : Fin (k + 1), (q i • ContinuousLinearMap.proj i : (Fin (k + 1) → ℝ) →L[ℝ] ℝ))
      (fun _ ↦ xstar))
    (hq : ∑ i : Fin (k + 1), |q i| < 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, IsLagSolution f x →
      (∀ j ≤ k, |x j - xstar| < δ) → ∀ n : ℕ, |x n - xstar| < ε) ∧
    (∃ δ > 0, ∀ x : ℕ → ℝ, IsLagSolution f x →
      (∀ j ≤ k, |x j - xstar| < δ) → Tendsto x atTop (𝓝 xstar)) := by
  let xvec : Fin (k + 1) → ℝ := fun _ ↦ xstar
  have hstab := isDiscreteLocallyAsymptoticallyStable_lagShiftMap_of_sum_abs_lt_one hfix hf hq
  obtain ⟨hlyap, hattr_nhds⟩ := isDiscreteLocallyAsymptoticallyStable_iff_lyapunov_and_attr.mp hstab
  rw [isDiscreteLyapunovStable_iff_norm] at hlyap
  have hu₀_norm : ∀ {δ : ℝ} (hδ : 0 < δ) {x : ℕ → ℝ},
      (∀ j ≤ k, |x j - xstar| < δ) → ‖(fun i : Fin (k + 1) ↦ x (k - i.val)) - xvec‖ < δ := by
    intro δ hδ x hinit; rw [pi_norm_lt_iff hδ]; intro i
    simpa only [Pi.sub_apply, Real.norm_eq_abs, xvec] using hinit (k - i.val) (Nat.sub_le k i.val)
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, hbound⟩ := hlyap ε hε
    refine ⟨min δ ε, lt_min hδ hε, fun x hx hinit n ↦ ?_⟩
    by_cases hn : n ≤ k
    · exact (hinit n hn).trans_le (min_le_right δ ε)
    · have hinit_δ : ∀ j ≤ k, |x j - xstar| < δ :=
        fun j hj ↦ (hinit j hj).trans_le (min_le_left δ ε)
      have hiter := hbound (fun i : Fin (k + 1) ↦ x (k - i.val)) (hu₀_norm hδ hinit_δ) (n - k)
      have hval := iterate_lagShiftMap_apply_of_isLagSolution hx (n - k) 0
      simp only [Fin.val_zero, Nat.sub_zero, show n - k + k = n by omega] at hval
      have hcoord : |x n - xstar| ≤
          ‖(lagShiftMap f)^[n - k] (fun i : Fin (k + 1) ↦ x (k - i.val)) - xvec‖ := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs, hval, xvec] using
          norm_le_pi_norm
            ((lagShiftMap f)^[n - k] (fun i : Fin (k + 1) ↦ x (k - i.val)) - xvec) (0 : Fin (k + 1))
      exact hcoord.trans_lt hiter
  · obtain ⟨W, hW, hattr⟩ := hattr_nhds
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hW
    refine ⟨δ, hδ, fun x hx hinit ↦ ?_⟩
    let u₀ : Fin (k + 1) → ℝ := fun i ↦ x (k - i.val)
    have hu₀W : u₀ ∈ W :=
      hball (Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hu₀_norm hδ hinit))
    have hlim0 : Tendsto (fun m : ℕ ↦ ((lagShiftMap f)^[m] u₀) 0) atTop (𝓝 xstar) :=
      tendsto_pi_nhds.mp (hattr u₀ hu₀W) 0
    have hshift : Tendsto (fun m : ℕ ↦ x (m + k)) atTop (𝓝 xstar) :=
      hlim0.congr fun m ↦ by simpa [u₀] using iterate_lagShiftMap_apply_of_isLagSolution hx m 0
    exact (tendsto_add_atTop_iff_nat k).mp hshift

end ClarkStability

/-! ### 4. Nonautonomous monotone lag comparison -/

section MonotoneLagComparison

variable {α : Type*} [Preorder α]

/-- **Nonautonomous monotone `(k + 1)`-step lag comparison on `ℕ`** (Bilgin–Kulenović): if
`g n : (Fin (k + 1) → α) → α` is monotone for every `n ≥ n₀`, `y` is a subsolution and `u` is a
supersolution for `n ≥ n₀`, and `y (n₀ + j) ≤ u (n₀ + j)` for all `0 ≤ j ≤ k`, then `y m ≤ u m`
for all `m ≥ n₀`. -/
theorem le_of_monotone_lag_comparison {k n₀ : ℕ}
    {g : ℕ → (Fin (k + 1) → α) → α} {y u : ℕ → α}
    (hmono : ∀ n ≥ n₀, Monotone (g n))
    (hy : ∀ n ≥ n₀, y (n + k + 1) ≤ g n (fun i : Fin (k + 1) ↦ y (n + k - i.val)))
    (hu : ∀ n ≥ n₀, g n (fun i : Fin (k + 1) ↦ u (n + k - i.val)) ≤ u (n + k + 1))
    (hinit : ∀ j ≤ k, y (n₀ + j) ≤ u (n₀ + j)) :
    ∀ m ≥ n₀, y m ≤ u m := by
  suffices hshift : ∀ d : ℕ, y (n₀ + d) ≤ u (n₀ + d) by
    intro m hm
    have hmd : n₀ + (m - n₀) = m := by omega
    rw [← hmd]; exact hshift (m - n₀)
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd : d ≤ k
    · exact hinit d hd
    · let n : ℕ := n₀ + (d - (k + 1))
      have hn : n ≥ n₀ := Nat.le_add_right n₀ _
      have hidx : n + k + 1 = n₀ + d := by omega
      rw [← hidx]
      refine (hy n hn).trans ((hmono n hn fun i ↦ ?_).trans (hu n hn))
      have hlag : n + k - i.val = n₀ + (d - 1 - i.val) := by omega
      rw [hlag]; exact ih (d - 1 - i.val) (by omega)

/-- **Nonautonomous monotone `(k + 1)`-step lag comparison on `ℤ`**: if `g n` is monotone for all
`n ≥ n₀`, `y (n + 1) ≤ g n (fun i ↦ y (n - i.val))` and
`g n (fun i ↦ u (n - i.val)) ≤ u (n + 1)` for all `n ≥ n₀`, and `y m ≤ u m` on the initial integer
window `n₀ - k ≤ m ≤ n₀`, then `y n ≤ u n` for all `n ≥ n₀ - k`. -/
theorem le_of_monotone_int_lag_comparison {k : ℕ} {n₀ : ℤ}
    {g : ℤ → (Fin (k + 1) → α) → α} {y u : ℤ → α}
    (hmono : ∀ n ≥ n₀, Monotone (g n))
    (hy : ∀ n ≥ n₀, y (n + 1) ≤ g n (fun i : Fin (k + 1) ↦ y (n - i.val)))
    (hu : ∀ n ≥ n₀, g n (fun i : Fin (k + 1) ↦ u (n - i.val)) ≤ u (n + 1))
    (hinit : ∀ m : ℤ, n₀ - k ≤ m → m ≤ n₀ → y m ≤ u m) :
    ∀ n ≥ n₀ - k, y n ≤ u n := by
  let y' : ℕ → α := fun d ↦ y (n₀ - k + d)
  let u' : ℕ → α := fun d ↦ u (n₀ - k + d)
  let g' : ℕ → (Fin (k + 1) → α) → α := fun d ↦ g (n₀ + d)
  have hnat := le_of_monotone_lag_comparison (k := k) (n₀ := 0) (g := g') (y := y') (u := u')
    (fun d _ ↦ hmono (n₀ + d) (by omega))
    (fun d _ ↦ by
      have h1 : n₀ - (k : ℤ) + ((d + k + 1 : ℕ) : ℤ) = (n₀ + d) + 1 := by omega
      have h2 : (fun i : Fin (k + 1) ↦ y' (d + k - i.val)) =
          (fun i : Fin (k + 1) ↦ y ((n₀ + d) - i.val)) := by
        ext i; dsimp only [y']; congr 1; omega
      simpa only [y', g', h1, h2] using hy (n₀ + d) (by omega))
    (fun d _ ↦ by
      have h1 : n₀ - (k : ℤ) + ((d + k + 1 : ℕ) : ℤ) = (n₀ + d) + 1 := by omega
      have h2 : (fun i : Fin (k + 1) ↦ u' (d + k - i.val)) =
          (fun i : Fin (k + 1) ↦ u ((n₀ + d) - i.val)) := by
        ext i; dsimp only [u']; congr 1; omega
      simpa only [u', g', h1, h2] using hu (n₀ + d) (by omega))
    (fun j hj ↦ by
      simpa only [Nat.zero_add, y', u'] using hinit (n₀ - k + j) (by omega) (by omega))
  intro n hn
  let d : ℕ := (n - (n₀ - k)).toNat
  have hnd : n₀ - k + (d : ℤ) = n := by omega
  simpa only [y', u', hnd] using hnat d (Nat.zero_le d)

/-- **Nonautonomous monotone two-step comparison on `ℤ`** (Bilgin–Kulenović): if `g n` is
order-preserving in both arguments for every `n ≥ n₀`, `y (n + 1) ≤ g n (y n) (y (n - 1))` and
`g n (u n) (u (n - 1)) ≤ u (n + 1)` for all `n ≥ n₀`, and `y (n₀ - 1) ≤ u (n₀ - 1)` and
`y n₀ ≤ u n₀`, then `y n ≤ u n` for all `n ≥ n₀`. -/
theorem le_of_monotone_twoStep_comparison {n₀ : ℤ}
    {g : ℤ → α → α → α} {y u : ℤ → α}
    (hmono : ∀ n ≥ n₀, ∀ a₁ a₂ b₁ b₂ : α, a₁ ≤ a₂ → b₁ ≤ b₂ → g n a₁ b₁ ≤ g n a₂ b₂)
    (hy : ∀ n ≥ n₀, y (n + 1) ≤ g n (y n) (y (n - 1)))
    (hu : ∀ n ≥ n₀, g n (u n) (u (n - 1)) ≤ u (n + 1))
    (hinit₁ : y (n₀ - 1) ≤ u (n₀ - 1)) (hinit₀ : y n₀ ≤ u n₀) :
    ∀ n ≥ n₀, y n ≤ u n := by
  have hall := le_of_monotone_int_lag_comparison (k := 1) (n₀ := n₀)
    (g := fun n (v : Fin 2 → α) ↦ g n (v 0) (v 1)) (y := y) (u := u)
    (fun n hn v₁ v₂ hv ↦ hmono n hn (v₁ 0) (v₂ 0) (v₁ 1) (v₂ 1) (hv 0) (hv 1))
    (fun n hn ↦ by simpa using hy n hn)
    (fun n hn ↦ by simpa using hu n hn)
    (fun m hm₁ hm₀ ↦ by
      rcases (show m = n₀ - 1 ∨ m = n₀ by omega) with rfl | rfl
      · exact hinit₁
      · exact hinit₀)
  exact fun n hn ↦ hall n (by omega)

end MonotoneLagComparison

/-! ### 5. Nontrivial nonlinear stability witness and boundary sharpness counterexamples -/

section Witnesses

/-- Smooth nonlinear two-step lag operator `f(u₀, u₁) = (1/3) sin(u₀) + (1/3) u₁` with equilibrium
`0` and partial derivatives `q₀ = 1/3`, `q₁ = 1/3` satisfying `|1/3| + |1/3| = 2/3 < 1`. -/
noncomputable def clarkSinStep (u : Fin 2 → ℝ) : ℝ :=
  (1 / 3 : ℝ) * Real.sin (u 0) + (1 / 3 : ℝ) * u 1

/-- Definitional unfolding of `Dynamics.clarkSinStep`. -/
theorem clarkSinStep_def (u : Fin 2 → ℝ) :
    clarkSinStep u = (1 / 3 : ℝ) * Real.sin (u 0) + (1 / 3 : ℝ) * u 1 := rfl

@[simp, grind =]
theorem clarkSinStep_apply (u : Fin 2 → ℝ) :
    clarkSinStep u = (1 / 3 : ℝ) * Real.sin (u 0) + (1 / 3 : ℝ) * u 1 := rfl

private lemma hasFDerivAt_clarkSinStep_zero :
    HasFDerivAt clarkSinStep
      (∑ i : Fin 2, ((1 / 3 : ℝ) • ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ))
      (fun _ ↦ 0) := by
  have hd : HasDerivAt Real.sin 1 ((fun _ : Fin 2 ↦ (0 : ℝ)) 0) := by
    simpa using Real.hasDerivAt_sin 0
  have hterm0 := (hd.comp_hasFDerivAt (fun _ : Fin 2 ↦ (0 : ℝ))
    (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (fun _ : Fin 2 ↦ (0 : ℝ)))).const_mul (1 / 3 : ℝ)
  have hterm1 := (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (fun _ : Fin 2 ↦ (0 : ℝ))).const_mul
    (1 / 3 : ℝ)
  refine hasFDerivAt_sum_smul_proj_of_eq (hterm0.add hterm1) fun v ↦ ?_
  simp [Fin.sum_univ_two]

/-- Positive nonlinear witness for Clark's theorem: `0` is discrete-time locally asymptotically
stable under `lagShiftMap clarkSinStep` on `Fin 2 → ℝ`. -/
theorem isDiscreteLocallyAsymptoticallyStable_lagShiftMap_clarkSinStep :
    IsDiscreteLocallyAsymptoticallyStable (lagShiftMap clarkSinStep) 0 :=
  isDiscreteLocallyAsymptoticallyStable_lagShiftMap_of_sum_abs_lt_one
    (xstar := 0) (q := fun _ ↦ (1 / 3 : ℝ)) (by simp)
    hasFDerivAt_clarkSinStep_zero (by norm_num [Fin.sum_univ_two])

/-- Positive nonlinear scalar-sequence witness for Clark's theorem: `0` is locally asymptotically
stable among scalar lag solutions of `x (n + 2) = (1/3) sin(x (n + 1)) + (1/3) x n`. -/
theorem isLocallyAsymptoticallyStable_isLagSolution_clarkSinStep :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, IsLagSolution clarkSinStep x →
      (∀ j ≤ 1, |x j| < δ) → ∀ n : ℕ, |x n| < ε) ∧
    (∃ δ > 0, ∀ x : ℕ → ℝ, IsLagSolution clarkSinStep x →
      (∀ j ≤ 1, |x j| < δ) → Tendsto x atTop (𝓝 0)) := by
  simpa using isLocallyAsymptoticallyStable_isLagSolution_of_sum_abs_lt_one
    (xstar := 0) (q := fun _ ↦ (1 / 3 : ℝ)) (by simp)
    hasFDerivAt_clarkSinStep_zero (by norm_num [Fin.sum_univ_two])

/-- **Boundary sharpness for `Matrix.isSchurStable_clarkCompanion`**: at `q = ![0, -1]` where
`∑ i : Fin 2, |q i| = 1`, `Matrix.clarkCompanion ![0, -1]` has period `4` on `![1, 0]` and is
not Schur stable. -/
theorem not_isSchurStable_clarkCompanion_zero_neg_one :
    ¬ (Matrix.clarkCompanion ![0, (-1 : ℝ)]).IsSchurStable := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.clarkCompanion ![0, (-1 : ℝ)]
  have hstep : ∀ a b : ℝ, A *ᵥ ![a, b] = ![-b, a] := fun a b ↦ by
    ext i; cases i using Fin.cases with
    | zero => simp [A, Matrix.clarkCompanion_mulVec, Fin.sum_univ_two]
    | succ i' =>
      simp only [A, Matrix.clarkCompanion_mulVec, Fin.cons_succ, Fin.init]
      rw [Subsingleton.elim i' 0]; rfl
  have hA4 : (A ^ 4) *ᵥ ![1, 0] = ![1, 0] := by
    simp only [pow_succ', pow_zero, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hstep,
      neg_zero, neg_neg]
  have hA4m : ∀ m : ℕ, (A ^ (4 * m)) *ᵥ ![1, 0] = ![1, 0] := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hidx : 4 * (m + 1) = 4 + 4 * m := by ring
      rw [hidx, pow_add, ← Matrix.mulVec_mulVec, ih, hA4]
  have heval : ∀ m : ℕ, (A ^ (4 * m)) 0 0 = 1 := fun m ↦ by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun (hA4m m) 0
  intro hschur
  have h00 : Tendsto (fun n : ℕ ↦ (A ^ n) 0 0) atTop (𝓝 0) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (Matrix.isSchurStable_iff.mp hschur) 0) 0
  have hmul4 : Tendsto (fun m : ℕ ↦ 4 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun R ↦ ⟨R, fun m hm ↦ by omega⟩
  have hone : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := (h00.comp hmul4).congr heval
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hone)

/-- **Boundary sharpness for Clark's local asymptotic stability theorem**: for the two-step linear
recurrence `u ↦ -u 1` (`x (n + 2) = -x n`), the partial-derivative vector `q = ![0, -1]` satisfies
`∑ i : Fin 2, |q i| = 1`, and `0` is not discrete-time locally asymptotically stable under
`lagShiftMap (fun u : Fin 2 → ℝ ↦ -u 1)`. -/
theorem not_isDiscreteLocallyAsymptoticallyStable_lagShiftMap_neg_snd :
    ¬ IsDiscreteLocallyAsymptoticallyStable (lagShiftMap (fun u : Fin 2 → ℝ ↦ -u 1)) 0 := by
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := lagShiftMap (fun u : Fin 2 → ℝ ↦ -u 1)
  have hstep : ∀ a b : ℝ, g ![a, b] = ![-b, a] := fun a b ↦ by
    ext i; cases i using Fin.cases with
    | zero => simp [g]
    | succ i' =>
      simp only [g, lagShiftMap_succ]
      rw [Subsingleton.elim i' 0]; rfl
  have hg4 : ∀ c : ℝ, g^[4] ![c, 0] = ![c, 0] := fun c ↦ by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hstep, neg_zero, neg_neg]
  have hg4m : ∀ (c : ℝ) (m : ℕ), g^[4 * m] ![c, 0] = ![c, 0] := fun c m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hg4 c]
  intro hstab
  obtain ⟨r, hr, hattr⟩ := (isDiscreteLocallyAsymptoticallyStable_iff_norm.mp hstab).2
  have hc_pos : 0 < r / 2 := half_pos hr
  have hnorm : ‖(![r / 2, 0] : Fin 2 → ℝ) - 0‖ < r := by
    rw [sub_zero, pi_norm_lt_iff hr]
    intro i; cases i using Fin.cases with
    | zero =>
      rw [Matrix.cons_val_zero, Real.norm_eq_abs, abs_of_pos hc_pos]; linarith
    | succ i' =>
      rw [Subsingleton.elim i' 0]; simpa using hr
  have hlim : Tendsto (fun n : ℕ ↦ ‖g^[n] ![r / 2, 0] - 0‖) atTop (𝓝 0) :=
    hattr ![r / 2, 0] hnorm
  have hmul4 : Tendsto (fun m : ℕ ↦ 4 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun R ↦ ⟨R, fun m hm ↦ by omega⟩
  have hsub : Tendsto (fun m : ℕ ↦ ‖g^[4 * m] ![r / 2, 0] - 0‖) atTop (𝓝 0) := hlim.comp hmul4
  have hc_le : ∀ m : ℕ, r / 2 ≤ ‖g^[4 * m] ![r / 2, 0] - 0‖ := fun m ↦ by
    rw [hg4m (r / 2) m, sub_zero]
    simpa only [Matrix.cons_val_zero, Real.norm_eq_abs, abs_of_pos hc_pos] using
      norm_le_pi_norm (![r / 2, 0] : Fin 2 → ℝ) (0 : Fin 2)
  linarith [ge_of_tendsto hsub (Eventually.of_forall hc_le)]

end Witnesses

end Dynamics
