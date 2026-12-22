module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Rota's Finite Operator Calculus on Univariate Polynomials

This module develops Gian-Carlo Rota's finite operator calculus over commutative rings and
characteristic-zero fields: shift operators `T_h`, shift-invariant linear operators, delta
operators, the Pincherle derivative `U' = [U, X]`, step-`h` falling and rising factorial
polynomials, canonical discrete delta operators (`D`, forward/backward differences, symmetric
difference), Rota's expansion formula in powers of the forward difference, commutativity of the
shift-invariant algebra, and kernel characterization of delta operators.

## Main declarations

* `Polynomial.Rota.shiftOp`, `Polynomial.Rota.IsShiftInvariant`,
  `Polynomial.Rota.shiftInvariantSubalgebra`: shift operators and shift-invariant endomorphisms.
* `Polynomial.Rota.IsDeltaOperator`, `Polynomial.Rota.apply_C_eq_zero_of_isShiftInvariant`:
  delta operators and vanishing on constants.
* `Polynomial.Rota.fallingStepPoly`, `Polynomial.Rota.risingStepPoly`: step-`h` falling and
  rising factorial polynomial bases.
* `Polynomial.Rota.mulX`, `Polynomial.Rota.pincherleDeriv`: multiplication by `X` and the
  Pincherle derivative `U' = [U, X]`.
* `Polynomial.Rota.fwdDiffOp`, `Polynomial.Rota.bwdDiffOp`, `Polynomial.Rota.symDiffOp`:
  canonical discrete delta operators.
* `Polynomial.Rota.IsShiftInvariant.apply_fallingStepPoly`,
  `Polynomial.Rota.IsShiftInvariant.apply_eq_sum_fwdDiffOp`,
  `Polynomial.Rota.IsShiftInvariant.comm`: Rota expansion formula and commutativity of `𝒜_h`.
* `Polynomial.Rota.IsDeltaOperator.apply_ne_zero_of_natDegree_pos`,
  `Polynomial.Rota.IsDeltaOperator.eq_C_of_apply_eq_zero`: kernel of delta operators.

## References

* Miguel A. Rodríguez, Piergiulio Tempesta, *A new discretization of the Euler equation via the
  finite operator theory*, arXiv:2507.05040 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Polynomial.Rota

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private lemma eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X])
    (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

section ShiftAndStep

variable {R : Type*} [CommRing R]

/-- The polynomial shift operator `T_h p(X) = p(X + h)` as an `R`-algebra endomorphism. -/
def shiftOp (h : R) : R[X] →ₐ[R] R[X] :=
  (Polynomial.algEquivAevalXAddC h).toAlgHom

theorem shiftOp_def (h : R) :
    shiftOp h = (Polynomial.algEquivAevalXAddC h).toAlgHom := by
  rfl

@[simp]
theorem shiftOp_apply (h : R) (p : R[X]) : shiftOp h p = p.comp (X + C h) := by
  rw [shiftOp_def]
  change Polynomial.algEquivAevalXAddC h p = p.comp (X + C h)
  rw [Polynomial.algEquivAevalXAddC_apply, ← Polynomial.comp_eq_aeval]

theorem shiftOp_C (h c : R) : shiftOp h (C c) = C c := by
  simp

theorem shiftOp_X (h : R) : shiftOp h X = X + C h := by
  simp

theorem shiftOp_eval (h : R) (p : R[X]) (x : R) :
    (shiftOp h p).eval x = p.eval (x + h) := by
  simp

@[simp]
theorem shiftOp_zero : shiftOp (0 : R) = AlgHom.id R R[X] := by
  ext
  simp

@[simp]
theorem shiftOp_comp (h₁ h₂ : R) :
    (shiftOp h₁).comp (shiftOp h₂) = shiftOp (h₁ + h₂) := by
  ext
  simp [add_assoc]

@[simp]
theorem shiftOp_toLinearMap_comp (h₁ h₂ : R) :
    (shiftOp h₁).toLinearMap ∘ₗ (shiftOp h₂).toLinearMap =
      (shiftOp (h₁ + h₂)).toLinearMap := by
  exact LinearMap.ext fun p ↦ AlgHom.congr_fun (shiftOp_comp h₁ h₂) p

theorem shiftOp_comp_neg (h : R) :
    (shiftOp h).toLinearMap ∘ₗ (shiftOp (-h)).toLinearMap = LinearMap.id := by
  rw [shiftOp_toLinearMap_comp, add_neg_cancel, shiftOp_zero]
  rfl

theorem shiftOp_neg_comp (h : R) :
    (shiftOp (-h)).toLinearMap ∘ₗ (shiftOp h).toLinearMap = LinearMap.id := by
  rw [shiftOp_toLinearMap_comp, neg_add_cancel, shiftOp_zero]
  rfl

theorem natDegree_shiftOp (h : R) (p : R[X]) : (shiftOp h p).natDegree = p.natDegree := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have : p = 0 := Subsingleton.elim p 0
    subst this
    simp
  · have hle : ∀ (a : R) (q : R[X]), (shiftOp a q).natDegree ≤ q.natDegree := by
      intro a q
      rw [shiftOp_apply]
      exact Polynomial.natDegree_comp_le.trans (by rw [Polynomial.natDegree_X_add_C a, mul_one])
    refine le_antisymm (hle h p) ?_
    have hback := hle (-h) (shiftOp h p)
    have hinv : shiftOp (-h) (shiftOp h p) = p := by
      have hcomp := LinearMap.congr_fun (shiftOp_neg_comp h) p
      simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply] using hcomp
    rwa [hinv] at hback

/-- Step-`h` falling factorial polynomial `\prod_{j=0}^{n-1} (X - j h)`. -/
def fallingStepPoly (h : R) (n : ℕ) : R[X] :=
  ∏ j ∈ Finset.range n, (X - C ((j : R) * h))

theorem fallingStepPoly_def (h : R) (n : ℕ) :
    fallingStepPoly h n = ∏ j ∈ Finset.range n, (X - C ((j : R) * h)) := by
  rfl

@[simp]
theorem fallingStepPoly_zero (h : R) : fallingStepPoly h 0 = 1 := by
  rw [fallingStepPoly_def]
  simp

@[simp]
theorem fallingStepPoly_succ (h : R) (n : ℕ) :
    fallingStepPoly h (n + 1) = fallingStepPoly h n * (X - C ((n : R) * h)) := by
  rw [fallingStepPoly_def, fallingStepPoly_def, Finset.prod_range_succ]

theorem fallingStepPoly_one (h : R) : fallingStepPoly h 1 = X := by
  simp

theorem fallingStepPoly_one_eq_descPochhammer (n : ℕ) :
    fallingStepPoly (1 : R) n = descPochhammer R n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fallingStepPoly_succ, ih, descPochhammer_succ_right, mul_one, C_eq_natCast]

theorem monic_fallingStepPoly (h : R) (n : ℕ) : (fallingStepPoly h n).Monic := by
  induction n with
  | zero =>
    rw [fallingStepPoly_zero]
    exact Polynomial.monic_one
  | succ n ih =>
    rw [fallingStepPoly_succ]
    exact Polynomial.Monic.mul ih (Polynomial.monic_X_sub_C _)

@[simp]
theorem natDegree_fallingStepPoly (h : R) (n : ℕ) [Nontrivial R] :
    (fallingStepPoly h n).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fallingStepPoly_succ, Polynomial.Monic.natDegree_mul (monic_fallingStepPoly h n)
      (Polynomial.monic_X_sub_C _), ih, Polynomial.natDegree_X_sub_C]

@[simp]
theorem eval_zero_fallingStepPoly (h : R) {n : ℕ} (hn : 0 < n) :
    (fallingStepPoly h n).eval 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [fallingStepPoly_def, Finset.prod_range_succ']
  simp

theorem shiftOp_neg_fallingStepPoly_mul_X (h : R) (n : ℕ) :
    X * shiftOp (-h) (fallingStepPoly h n) = fallingStepPoly h (n + 1) := by
  have hprod : ∏ j ∈ Finset.range (n + 1), (X - C ((j : R) * h)) =
      (X - C (((0 : ℕ) : R) * h)) * ∏ j ∈ Finset.range n, (X - C (((j + 1 : ℕ) : R) * h)) :=
    (Finset.prod_range_succ' _ n).trans (mul_comm _ _)
  rw [fallingStepPoly_def h n, fallingStepPoly_def h (n + 1), hprod,
    Nat.cast_zero, zero_mul, map_zero, sub_zero, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [map_sub, shiftOp_X, shiftOp_C, map_neg]
  push_cast
  rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← neg_add, ← C_add]
  have hscalar : h + (j : R) * h = ((j : R) + 1) * h := by ring
  rw [hscalar]

theorem shiftOp_fallingStepPoly_sub (h : R) (n : ℕ) :
    shiftOp h (fallingStepPoly h (n + 1)) - fallingStepPoly h (n + 1) =
      ((n + 1 : ℕ) : R) • (C h * fallingStepPoly h n) := by
  have h1 : shiftOp h (fallingStepPoly h (n + 1)) =
      (X + C h) * fallingStepPoly h n := by
    rw [← shiftOp_neg_fallingStepPoly_mul_X h n, map_mul, shiftOp_X]
    have hinv : shiftOp h (shiftOp (-h) (fallingStepPoly h n)) = fallingStepPoly h n := by
      have hcomp := LinearMap.congr_fun (shiftOp_comp_neg h) (fallingStepPoly h n)
      simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply] using hcomp
    rw [hinv]
  rw [h1, fallingStepPoly_succ]
  have hcoeff : (X + C h) - (X - C ((n : R) * h)) = C (((n + 1 : ℕ) : R) * h) := by
    have hsub : (X + C h) - (X - C ((n : R) * h)) = C ((n : R) * h) + C h := by ring
    rw [hsub, ← C_add]
    congr 1
    push_cast
    ring
  calc
    (X + C h) * fallingStepPoly h n - fallingStepPoly h n * (X - C ((n : R) * h))
        = ((X + C h) - (X - C ((n : R) * h))) * fallingStepPoly h n := by ring
    _ = C (((n + 1 : ℕ) : R) * h) * fallingStepPoly h n := by rw [hcoeff]
    _ = ((n + 1 : ℕ) : R) • (C h * fallingStepPoly h n) := by
          rw [C_mul, mul_assoc, ← Polynomial.smul_eq_C_mul]

/-- Step-`h` rising factorial polynomial `\prod_{j=0}^{n-1} (X + j h)`. -/
def risingStepPoly (h : R) (n : ℕ) : R[X] :=
  ∏ j ∈ Finset.range n, (X + C ((j : R) * h))

theorem risingStepPoly_def (h : R) (n : ℕ) :
    risingStepPoly h n = ∏ j ∈ Finset.range n, (X + C ((j : R) * h)) := by
  rfl

@[simp]
theorem risingStepPoly_zero (h : R) : risingStepPoly h 0 = 1 := by
  rw [risingStepPoly_def]
  simp

@[simp]
theorem risingStepPoly_succ (h : R) (n : ℕ) :
    risingStepPoly h (n + 1) = risingStepPoly h n * (X + C ((n : R) * h)) := by
  rw [risingStepPoly_def, risingStepPoly_def, Finset.prod_range_succ]

theorem risingStepPoly_one_eq_ascPochhammer (n : ℕ) :
    risingStepPoly (1 : R) n = ascPochhammer R n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [risingStepPoly_succ, ih, ascPochhammer_succ_right, mul_one, C_eq_natCast]

theorem monic_risingStepPoly (h : R) (n : ℕ) : (risingStepPoly h n).Monic := by
  induction n with
  | zero =>
    rw [risingStepPoly_zero]
    exact Polynomial.monic_one
  | succ n ih =>
    rw [risingStepPoly_succ]
    exact Polynomial.Monic.mul ih (Polynomial.monic_X_add_C _)

@[simp]
theorem natDegree_risingStepPoly (h : R) (n : ℕ) [Nontrivial R] :
    (risingStepPoly h n).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [risingStepPoly_succ, Polynomial.Monic.natDegree_mul (monic_risingStepPoly h n)
      (Polynomial.monic_X_add_C _), ih, Polynomial.natDegree_X_add_C]

@[simp]
theorem eval_zero_risingStepPoly (h : R) {n : ℕ} (hn : 0 < n) :
    (risingStepPoly h n).eval 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [risingStepPoly_def, Finset.prod_range_succ']
  simp

theorem shiftOp_pos_risingStepPoly_mul_X (h : R) (n : ℕ) :
    X * shiftOp h (risingStepPoly h n) = risingStepPoly h (n + 1) := by
  have hprod : ∏ j ∈ Finset.range (n + 1), (X + C ((j : R) * h)) =
      (X + C (((0 : ℕ) : R) * h)) * ∏ j ∈ Finset.range n, (X + C (((j + 1 : ℕ) : R) * h)) :=
    (Finset.prod_range_succ' _ n).trans (mul_comm _ _)
  rw [risingStepPoly_def h n, risingStepPoly_def h (n + 1), hprod,
    Nat.cast_zero, zero_mul, map_zero, add_zero, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [map_add, shiftOp_X, shiftOp_C]
  push_cast
  rw [add_assoc, ← C_add]
  congr 2
  ring

theorem risingStepPoly_sub_shiftOp_neg (h : R) (n : ℕ) :
    risingStepPoly h (n + 1) - shiftOp (-h) (risingStepPoly h (n + 1)) =
      ((n + 1 : ℕ) : R) • (C h * risingStepPoly h n) := by
  have h1 : shiftOp (-h) (risingStepPoly h (n + 1)) =
      (X - C h) * risingStepPoly h n := by
    rw [← shiftOp_pos_risingStepPoly_mul_X h n, map_mul, shiftOp_X, C_neg, ← sub_eq_add_neg]
    have hinv : shiftOp (-h) (shiftOp h (risingStepPoly h n)) = risingStepPoly h n := by
      have hcomp := LinearMap.congr_fun (shiftOp_neg_comp h) (risingStepPoly h n)
      simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply] using hcomp
    rw [hinv]
  rw [h1, risingStepPoly_succ]
  have hcoeff : (X + C ((n : R) * h)) - (X - C h) = C (((n + 1 : ℕ) : R) * h) := by
    have hsub : (X + C ((n : R) * h)) - (X - C h) = C ((n : R) * h) + C h := by ring
    rw [hsub, ← C_add]
    congr 1
    push_cast
    ring
  calc
    risingStepPoly h n * (X + C ((n : R) * h)) - (X - C h) * risingStepPoly h n
        = ((X + C ((n : R) * h)) - (X - C h)) * risingStepPoly h n := by ring
    _ = C (((n + 1 : ℕ) : R) * h) * risingStepPoly h n := by rw [hcoeff]
    _ = ((n + 1 : ℕ) : R) • (C h * risingStepPoly h n) := by
          rw [C_mul, mul_assoc, ← Polynomial.smul_eq_C_mul]

end ShiftAndStep

section MulX

/-- Multiplication by the indeterminate `X` as an `R`-linear endomorphism of `R[X]`. -/
def mulX (R : Type*) [CommSemiring R] : Module.End R R[X] :=
  LinearMap.mulLeft R X

theorem mulX_def (R : Type*) [CommSemiring R] :
    mulX R = LinearMap.mulLeft R X := by
  rfl

@[simp]
theorem mulX_apply {R : Type*} [CommSemiring R] (p : R[X]) : mulX R p = X * p := by
  rfl

end MulX

section ShiftInvariantAndPincherle

variable {R : Type*} [CommRing R]

/-- Pincherle derivative `U' = [U, X] = U ∘ X - X ∘ U` on `R`-linear polynomial operators. -/
def pincherleDeriv (U : Module.End R R[X]) : Module.End R R[X] :=
  U ∘ₗ mulX R - mulX R ∘ₗ U

theorem pincherleDeriv_def (U : Module.End R R[X]) :
    pincherleDeriv U = U ∘ₗ mulX R - mulX R ∘ₗ U := by
  rfl

@[simp]
theorem pincherleDeriv_apply (U : Module.End R R[X]) (p : R[X]) :
    pincherleDeriv U p = U (X * p) - X * U p := by
  rfl

theorem pincherleDeriv_add (U V : Module.End R R[X]) :
    pincherleDeriv (U + V) = pincherleDeriv U + pincherleDeriv V := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [pincherleDeriv_apply, LinearMap.add_apply]
  ring

theorem pincherleDeriv_smul (c : R) (U : Module.End R R[X]) :
    pincherleDeriv (c • U) = c • pincherleDeriv U := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [pincherleDeriv_apply, LinearMap.smul_apply, Polynomial.smul_eq_C_mul]
  ring

theorem pincherleDeriv_comp (U V : Module.End R R[X]) :
    pincherleDeriv (U ∘ₗ V) = pincherleDeriv U ∘ₗ V + U ∘ₗ pincherleDeriv V := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [pincherleDeriv_apply, LinearMap.comp_apply, LinearMap.add_apply, map_sub]
  ring

/-- An `R`-linear endomorphism `S` is shift-invariant (with step `h`) if it commutes with
`shiftOp h`. -/
def IsShiftInvariant (h : R) (S : Module.End R R[X]) : Prop :=
  S ∘ₗ (shiftOp h).toLinearMap = (shiftOp h).toLinearMap ∘ₗ S

theorem isShiftInvariant_def (h : R) (S : Module.End R R[X]) :
    IsShiftInvariant h S ↔ S ∘ₗ (shiftOp h).toLinearMap = (shiftOp h).toLinearMap ∘ₗ S :=
  Iff.rfl

theorem isShiftInvariant_iff (h : R) (S : Module.End R R[X]) :
    IsShiftInvariant h S ↔ ∀ p : R[X], S (shiftOp h p) = shiftOp h (S p) := by
  rw [isShiftInvariant_def, LinearMap.ext_iff]
  simp

/-- The `R`-subalgebra of `Module.End R R[X]` consisting of `h`-shift-invariant operators. -/
def shiftInvariantSubalgebra (h : R) : Subalgebra R (Module.End R R[X]) :=
  Subalgebra.centralizer R {(shiftOp h).toLinearMap}

@[simp]
theorem mem_shiftInvariantSubalgebra_iff (h : R) (S : Module.End R R[X]) :
    S ∈ shiftInvariantSubalgebra h ↔ IsShiftInvariant h S := by
  simp [shiftInvariantSubalgebra, Subalgebra.mem_centralizer_iff, isShiftInvariant_def,
    Module.End.mul_eq_comp, eq_comm]

theorem IsShiftInvariant.zero (h : R) : IsShiftInvariant h (0 : Module.End R R[X]) := by
  rw [isShiftInvariant_def]
  simp

theorem IsShiftInvariant.id (h : R) : IsShiftInvariant h (LinearMap.id : Module.End R R[X]) := by
  rw [isShiftInvariant_def]
  simp

theorem IsShiftInvariant.add {h : R} {S₁ S₂ : Module.End R R[X]}
    (h₁ : IsShiftInvariant h S₁) (h₂ : IsShiftInvariant h S₂) :
    IsShiftInvariant h (S₁ + S₂) := by
  rw [← mem_shiftInvariantSubalgebra_iff] at h₁ h₂ ⊢
  exact add_mem h₁ h₂

theorem IsShiftInvariant.sub {h : R} {S₁ S₂ : Module.End R R[X]}
    (h₁ : IsShiftInvariant h S₁) (h₂ : IsShiftInvariant h S₂) :
    IsShiftInvariant h (S₁ - S₂) := by
  rw [← mem_shiftInvariantSubalgebra_iff] at h₁ h₂ ⊢
  exact sub_mem h₁ h₂

theorem IsShiftInvariant.smul {h : R} (c : R) {S : Module.End R R[X]}
    (hS : IsShiftInvariant h S) : IsShiftInvariant h (c • S) := by
  rw [← mem_shiftInvariantSubalgebra_iff] at hS ⊢
  exact Subalgebra.smul_mem _ hS c

theorem IsShiftInvariant.comp {h : R} {S₁ S₂ : Module.End R R[X]}
    (h₁ : IsShiftInvariant h S₁) (h₂ : IsShiftInvariant h S₂) :
    IsShiftInvariant h (S₁ ∘ₗ S₂) := by
  rw [← mem_shiftInvariantSubalgebra_iff] at h₁ h₂ ⊢
  exact mul_mem h₁ h₂

theorem IsShiftInvariant.pow {h : R} {S : Module.End R R[X]}
    (hS : IsShiftInvariant h S) (k : ℕ) : IsShiftInvariant h (S ^ k) := by
  rw [← mem_shiftInvariantSubalgebra_iff] at hS ⊢
  exact pow_mem hS k

theorem isShiftInvariant_shiftOp (h a : R) :
    IsShiftInvariant h (shiftOp a).toLinearMap := by
  rw [isShiftInvariant_def, shiftOp_toLinearMap_comp, shiftOp_toLinearMap_comp, add_comm]

theorem isShiftInvariant_derivative (h : R) :
    IsShiftInvariant h (Polynomial.derivative : R[X] →ₗ[R] R[X]) := by
  rw [isShiftInvariant_iff]
  intro p
  simp [Polynomial.derivative_comp]

theorem IsShiftInvariant.comm_shiftOp_neg {h : R} {S : Module.End R R[X]}
    (hS : IsShiftInvariant h S) :
    S ∘ₗ (shiftOp (-h)).toLinearMap = (shiftOp (-h)).toLinearMap ∘ₗ S := by
  refine LinearMap.ext fun p ↦ ?_
  have h1 : shiftOp h (S (shiftOp (-h) p)) = S p := by
    rw [← (isShiftInvariant_iff h S).mp hS (shiftOp (-h) p)]
    have hcomp := LinearMap.congr_fun (shiftOp_comp_neg h) p
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply] at hcomp
    rw [hcomp]
  have h2 := congrArg (shiftOp (-h)) h1
  have hcomp2 := LinearMap.congr_fun (shiftOp_neg_comp h) (S (shiftOp (-h) p))
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply] at hcomp2
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [← hcomp2, h2]

theorem IsShiftInvariant.pincherleDeriv {h : R} {S : Module.End R R[X]}
    (hS : IsShiftInvariant h S) : IsShiftInvariant h (pincherleDeriv S) := by
  rw [isShiftInvariant_iff] at hS ⊢
  intro p
  have h1 : shiftOp h (X * p) = X * shiftOp h p + C h * shiftOp h p := by
    rw [map_mul, shiftOp_X, add_mul]
  have h2 : S (C h * shiftOp h p) = h • S (shiftOp h p) := by
    rw [← Polynomial.smul_eq_C_mul, map_smul]
  have h3 : shiftOp h (X * S p) = X * shiftOp h (S p) + C h * shiftOp h (S p) := by
    rw [map_mul, shiftOp_X, add_mul]
  have h4 : C h * shiftOp h (S p) = h • shiftOp h (S p) := by
    rw [← Polynomial.smul_eq_C_mul]
  have hS1 : S (X * shiftOp h p) = shiftOp h (S (X * p)) - h • S (shiftOp h p) := by
    have hadd : S (shiftOp h (X * p)) = S (X * shiftOp h p) + S (C h * shiftOp h p) := by
      rw [h1, map_add]
    rw [hS (X * p), h2] at hadd
    exact eq_sub_iff_add_eq.mpr hadd.symm
  have hS2 : X * S (shiftOp h p) = shiftOp h (X * S p) - h • S (shiftOp h p) := by
    have hsub : shiftOp h (X * S p) = X * shiftOp h (S p) + h • shiftOp h (S p) := by
      rw [h3, h4]
    rw [hS p]
    exact eq_sub_iff_add_eq.mpr hsub.symm
  rw [pincherleDeriv_apply, hS1, hS2, pincherleDeriv_apply, map_sub]
  ring

/-- A shift-invariant operator `Q` is a delta operator if `Q X` is a nonzero constant. -/
def IsDeltaOperator (h : R) (Q : Module.End R R[X]) : Prop :=
  IsShiftInvariant h Q ∧ ∃ c : R, c ≠ 0 ∧ Q X = C c

theorem isDeltaOperator_def (h : R) (Q : Module.End R R[X]) :
    IsDeltaOperator h Q ↔ IsShiftInvariant h Q ∧ ∃ c : R, c ≠ 0 ∧ Q X = C c :=
  Iff.rfl

theorem isDeltaOperator_iff (h : R) (Q : Module.End R R[X]) :
    IsDeltaOperator h Q ↔ IsShiftInvariant h Q ∧ ∃ c : R, c ≠ 0 ∧ Q X = C c :=
  Iff.rfl

theorem IsDeltaOperator.isShiftInvariant {h : R} {Q : Module.End R R[X]}
    (hQ : IsDeltaOperator h Q) : IsShiftInvariant h Q :=
  hQ.1

/-- If `Q` commutes with `shiftOp h` for a regular element `h` and maps `X` to a constant `C c`,
then `Q` annihilates all constant polynomials. -/
theorem apply_C_eq_zero_of_isShiftInvariant {h : R} (hh : IsRegular h)
    {Q : Module.End R R[X]} (hQ : IsShiftInvariant h Q) {c : R} (hQX : Q X = C c) (a : R) :
    Q (C a) = 0 := by
  have hcomm := (isShiftInvariant_iff h Q).mp hQ X
  have hCh : C h = h • (1 : R[X]) := by simp [Algebra.smul_def]
  rw [shiftOp_X, hCh, map_add, map_smul, hQX, shiftOp_C] at hcomm
  have hQ1 : Q 1 = 0 := by
    have hmul : h • Q 1 = 0 := by
      have := congrArg (· - C c) hcomm
      simpa using this
    ext k
    have hk := congrArg (fun p : R[X] ↦ p.coeff k) hmul
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_zero] at hk
    exact hh.left (hk.trans (mul_zero h).symm)
  have hCa : C a = a • (1 : R[X]) := by simp [Algebra.smul_def]
  rw [hCa, map_smul, hQ1, smul_zero]

theorem IsDeltaOperator.apply_C {h : R} (hh : IsRegular h) {Q : Module.End R R[X]}
    (hQ : IsDeltaOperator h Q) (a : R) : Q (C a) = 0 := by
  obtain ⟨c, _, hc⟩ := hQ.2
  exact apply_C_eq_zero_of_isShiftInvariant hh hQ.1 hc a

end ShiftInvariantAndPincherle

section FieldOps

variable {K : Type*} [Field K]

/-- Normalized forward difference operator `Δ_h^+ = h⁻¹ (T_h - 1)`. -/
def fwdDiffOp (h : K) : Module.End K K[X] :=
  h⁻¹ • ((shiftOp h).toLinearMap - LinearMap.id)

theorem fwdDiffOp_def (h : K) :
    fwdDiffOp h = h⁻¹ • ((shiftOp h).toLinearMap - LinearMap.id) := by
  rfl

@[simp]
theorem fwdDiffOp_apply (h : K) (p : K[X]) :
    fwdDiffOp h p = h⁻¹ • (shiftOp h p - p) := by
  rfl

/-- Normalized backward difference operator `∇_h^- = h⁻¹ (1 - T_{-h})`. -/
def bwdDiffOp (h : K) : Module.End K K[X] :=
  h⁻¹ • (LinearMap.id - (shiftOp (-h)).toLinearMap)

theorem bwdDiffOp_def (h : K) :
    bwdDiffOp h = h⁻¹ • (LinearMap.id - (shiftOp (-h)).toLinearMap) := by
  rfl

@[simp]
theorem bwdDiffOp_apply (h : K) (p : K[X]) :
    bwdDiffOp h p = h⁻¹ • (p - shiftOp (-h) p) := by
  rfl

/-- Normalized symmetric difference operator `Δ_h^s = (2h)⁻¹ (T_h - T_{-h})`. -/
def symDiffOp (h : K) : Module.End K K[X] :=
  (2 * h)⁻¹ • ((shiftOp h).toLinearMap - (shiftOp (-h)).toLinearMap)

theorem symDiffOp_def (h : K) :
    symDiffOp h = (2 * h)⁻¹ • ((shiftOp h).toLinearMap - (shiftOp (-h)).toLinearMap) := by
  rfl

@[simp]
theorem symDiffOp_apply (h : K) (p : K[X]) :
    symDiffOp h p = (2 * h)⁻¹ • (shiftOp h p - shiftOp (-h) p) := by
  rfl

/-- The standard polynomial derivative is a delta operator for every shift step `h`. -/
theorem isDeltaOperator_derivative (h : K) :
    IsDeltaOperator h (Polynomial.derivative : K[X] →ₗ[K] K[X]) :=
  ⟨isShiftInvariant_derivative h, 1, one_ne_zero, by simp⟩

/-- The normalized forward difference operator `fwdDiffOp h` is a delta operator for `h ≠ 0`. -/
theorem isDeltaOperator_fwdDiffOp {h : K} (hh : h ≠ 0) :
    IsDeltaOperator h (fwdDiffOp h) := by
  refine ⟨?_, 1, one_ne_zero, ?_⟩
  · exact ((isShiftInvariant_shiftOp h h).sub (IsShiftInvariant.id h)).smul h⁻¹
  · rw [fwdDiffOp_apply, shiftOp_X, add_sub_cancel_left, Polynomial.smul_eq_C_mul,
      ← C_mul, inv_mul_cancel₀ hh, C_1]

/-- The normalized backward difference operator `bwdDiffOp h` is a delta operator for `h ≠ 0`. -/
theorem isDeltaOperator_bwdDiffOp {h : K} (hh : h ≠ 0) :
    IsDeltaOperator h (bwdDiffOp h) := by
  refine ⟨?_, 1, one_ne_zero, ?_⟩
  · exact ((IsShiftInvariant.id h).sub (isShiftInvariant_shiftOp h (-h))).smul h⁻¹
  · rw [bwdDiffOp_apply, shiftOp_X, C_neg, ← sub_eq_add_neg, sub_sub_cancel,
      Polynomial.smul_eq_C_mul, ← C_mul, inv_mul_cancel₀ hh, C_1]

/-- Action of `fwdDiffOp h` on step-`h` falling factorial polynomials. -/
theorem fwdDiffOp_fallingStepPoly {h : K} (hh : h ≠ 0) (n : ℕ) :
    fwdDiffOp h (fallingStepPoly h (n + 1)) = ((n + 1 : ℕ) : K) • fallingStepPoly h n := by
  rw [fwdDiffOp_apply, shiftOp_fallingStepPoly_sub]
  simp only [Polynomial.smul_eq_C_mul]
  calc
    C h⁻¹ * (C ((n + 1 : ℕ) : K) * (C h * fallingStepPoly h n))
        = (C h⁻¹ * C h) * (C ((n + 1 : ℕ) : K) * fallingStepPoly h n) := by ring
    _ = C (h⁻¹ * h) * (C ((n + 1 : ℕ) : K) * fallingStepPoly h n) := by rw [← C_mul]
    _ = C ((n + 1 : ℕ) : K) * fallingStepPoly h n := by rw [inv_mul_cancel₀ hh, C_1, one_mul]

theorem fwdDiffOp_fallingStepPoly_zero (h : K) :
    fwdDiffOp h (fallingStepPoly h 0) = 0 := by
  simp [fwdDiffOp_apply]

theorem fwdDiffOp_fallingStepPoly_nat {h : K} (hh : h ≠ 0) (n : ℕ) :
    fwdDiffOp h (fallingStepPoly h n) = (n : K) • fallingStepPoly h (n - 1) := by
  cases n with
  | zero => simp
  | succ n => simpa using fwdDiffOp_fallingStepPoly hh n

/-- Action of `bwdDiffOp h` on step-`h` rising factorial polynomials. -/
theorem bwdDiffOp_risingStepPoly {h : K} (hh : h ≠ 0) (n : ℕ) :
    bwdDiffOp h (risingStepPoly h (n + 1)) = ((n + 1 : ℕ) : K) • risingStepPoly h n := by
  rw [bwdDiffOp_apply, risingStepPoly_sub_shiftOp_neg]
  simp only [Polynomial.smul_eq_C_mul]
  calc
    C h⁻¹ * (C ((n + 1 : ℕ) : K) * (C h * risingStepPoly h n))
        = (C h⁻¹ * C h) * (C ((n + 1 : ℕ) : K) * risingStepPoly h n) := by ring
    _ = C (h⁻¹ * h) * (C ((n + 1 : ℕ) : K) * risingStepPoly h n) := by rw [← C_mul]
    _ = C ((n + 1 : ℕ) : K) * risingStepPoly h n := by rw [inv_mul_cancel₀ hh, C_1, one_mul]

theorem IsShiftInvariant.fwdDiffOp_comm {h : K} {S : Module.End K K[X]}
    (hS : IsShiftInvariant h S) :
    S ∘ₗ fwdDiffOp h = fwdDiffOp h ∘ₗ S := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [LinearMap.comp_apply, fwdDiffOp_apply, map_smul, map_sub]
  congr 2
  exact (isShiftInvariant_iff h S).mp hS p

/-- Every polynomial of degree at most `n` expands as a `K`-linear combination of
`fallingStepPoly h k` for `k ≤ n`. -/
private lemma exists_fallingStepPoly_expansion (h : K) :
    ∀ (n : ℕ) (p : K[X]), p.natDegree ≤ n →
      ∃ c : ℕ → K, p = ∑ k ∈ Finset.range (n + 1), c k • fallingStepPoly h k
  | 0, p, hp => by
    refine ⟨fun _ ↦ p.coeff 0, ?_⟩
    simpa [Algebra.smul_def] using Polynomial.eq_C_of_natDegree_le_zero hp
  | n + 1, p, hp => by
    let a : K := p.coeff (n + 1)
    let q : K[X] := p - a • fallingStepPoly h (n + 1)
    have hmon : (fallingStepPoly h (n + 1)).coeff (n + 1) = 1 := by
      have hm := (monic_fallingStepPoly h (n + 1)).coeff_natDegree
      rwa [natDegree_fallingStepPoly] at hm
    have hq_deg : q.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      have hN' : n + 1 ≤ N := hN
      rcases eq_or_lt_of_le hN' with rfl | hgt
      · simp only [q, a, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        rw [hmon]
        ring
      · have hp0 : p.coeff N = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hgt)
        have hf0 : (fallingStepPoly h (n + 1)).coeff N = 0 := by
          refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
          rw [natDegree_fallingStepPoly]
          exact hgt
        simp only [q, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hp0,
          hf0]
        ring
    obtain ⟨c, hc⟩ := exists_fallingStepPoly_expansion h n q hq_deg
    refine ⟨fun k ↦ if k = n + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [ite_true]
    have hsum : ∑ k ∈ Finset.range (n + 1),
        (if k = n + 1 then a else c k) • fallingStepPoly h k = q := by
      rw [hc]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ n + 1 := Nat.ne_of_lt (Finset.mem_range.mp hk)
      simp [hne]
    rw [hsum]
    simp only [q, sub_add_cancel]

/-- Uniqueness of falling-step coefficients. -/
private lemma fallingStepPoly_coeff_eq_zero_of_sum_eq_zero (h : K) :
    ∀ (n : ℕ) (c : ℕ → K),
      ∑ k ∈ Finset.range (n + 1), c k • fallingStepPoly h k = 0 → ∀ k ≤ n, c k = 0
  | 0, c, hsum, k, hk => by
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simpa [Algebra.smul_def, Polynomial.C_eq_zero] using hsum
  | n + 1, c, hsum, k, hk => by
    have htop : c (n + 1) = 0 := by
      have hcoeff := congrArg (fun p : K[X] ↦ p.coeff (n + 1)) hsum
      rw [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.coeff_zero] at hcoeff
      have hlow : (∑ j ∈ Finset.range (n + 1), c j • fallingStepPoly h j).coeff (n + 1) = 0 := by
        rw [coeff_finset_sum]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjlt : (fallingStepPoly h j).natDegree < n + 1 := by
          rw [natDegree_fallingStepPoly]
          exact Finset.mem_range.mp hj
        rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_eq_zero_of_natDegree_lt hjlt,
          smul_zero]
      have hmon : (fallingStepPoly h (n + 1)).coeff (n + 1) = 1 := by
        have hm := (monic_fallingStepPoly h (n + 1)).coeff_natDegree
        rwa [natDegree_fallingStepPoly] at hm
      rw [hlow, zero_add, AddMonoidAlgebra.coeff_smul_apply, hmon, smul_eq_mul, mul_one] at hcoeff
      exact hcoeff
    rw [Finset.sum_range_succ, htop, zero_smul, add_zero] at hsum
    rcases lt_or_eq_of_le hk with hlt | rfl
    · exact fallingStepPoly_coeff_eq_zero_of_sum_eq_zero h n c hsum k (Nat.lt_succ_iff.mp hlt)
    · exact htop

theorem natDegree_fwdDiffOp_le (h : K) (p : K[X]) :
    (fwdDiffOp h p).natDegree ≤ p.natDegree - 1 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [fwdDiffOp_apply]
  obtain ⟨c, hc⟩ := exists_fallingStepPoly_expansion h p.natDegree p le_rfl
  conv_lhs => rw [hc, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  dsimp only [Function.comp_def]
  rw [map_smul, fwdDiffOp_fallingStepPoly_nat hh]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  rw [natDegree_fallingStepPoly]
  have hk_le : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  omega

private lemma fwdDiffOp_iter_fallingStepPoly {h : K} (hh : h ≠ 0) :
    ∀ (k n : ℕ), (fwdDiffOp h)^[k] (fallingStepPoly h n) =
      if k ≤ n then ((Nat.descFactorial n k : ℕ) : K) • fallingStepPoly h (n - k) else 0
  | 0, n => by simp
  | k + 1, n => by
    rw [Function.iterate_succ_apply', fwdDiffOp_iter_fallingStepPoly hh k n]
    split_ifs with hkn hkn1
    · rw [map_smul, fwdDiffOp_fallingStepPoly_nat hh, smul_smul]
      have hdesc : n.descFactorial (k + 1) = (n - k) * n.descFactorial k :=
        Nat.descFactorial_succ n k
      have hsub : n - k - 1 = n - (k + 1) := by omega
      rw [hsub, hdesc, Nat.cast_mul, mul_comm]
    · have hnk : n - k = 0 := by omega
      have h0 : fwdDiffOp h (1 : K[X]) = 0 := by simp [fwdDiffOp_apply]
      rw [hnk, fallingStepPoly_zero, map_smul, h0, smul_zero]
    · omega
    · simp

theorem natDegree_iterate_fwdDiffOp_le (h : K) (k : ℕ) (p : K[X]) :
    ((fwdDiffOp h)^[k] p).natDegree ≤ p.natDegree - k := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (natDegree_fwdDiffOp_le h _).trans (Nat.sub_le_sub_right (ih p) 1)

theorem iterate_fwdDiffOp_eq_zero_of_natDegree_lt {h : K} (hh : h ≠ 0) {k : ℕ} {p : K[X]}
    (hk : p.natDegree < k) : (fwdDiffOp h)^[k] p = 0 := by
  obtain ⟨c, hc⟩ := exists_fallingStepPoly_expansion h p.natDegree p le_rfl
  rw [hc]
  have hiter : ∀ m, (fwdDiffOp h)^[m] (∑ j ∈ Finset.range (p.natDegree + 1),
      c j • fallingStepPoly h j) =
      ∑ j ∈ Finset.range (p.natDegree + 1), c j • (fwdDiffOp h)^[m] (fallingStepPoly h j) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Function.iterate_succ_apply', ih, map_sum, map_smul]
  rw [hiter k]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_lt : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_lt_succ (by omega))
  rw [fwdDiffOp_iter_fallingStepPoly hh]
  simp [hj_lt.not_ge]

theorem coeff_top_fallingStepPoly_expansion {h : K} {n : ℕ} {p : K[X]} {c : ℕ → K}
    (hc : p = ∑ k ∈ Finset.range (n + 1), c k • fallingStepPoly h k) :
    p.coeff n = c n := by
  have h1 := congrArg (fun q : K[X] ↦ q.coeff n) hc
  rw [coeff_finset_sum, Finset.sum_range_succ] at h1
  have hlow : ∑ k ∈ Finset.range n, (c k • fallingStepPoly h k).coeff n = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt : (fallingStepPoly h k).natDegree < n := by
      rw [natDegree_fallingStepPoly]
      exact Finset.mem_range.mp hk
    rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_eq_zero_of_natDegree_lt hklt,
      smul_zero]
  have hmon : (fallingStepPoly h n).coeff n = 1 := by
    have hm := (monic_fallingStepPoly h n).coeff_natDegree
    rwa [natDegree_fallingStepPoly] at hm
  rw [hlow, zero_add, AddMonoidAlgebra.coeff_smul_apply, hmon, smul_eq_mul, mul_one] at h1
  exact h1

end FieldOps

section FieldTheory

variable {K : Type*} [Field K] [CharZero K]

/-- The normalized symmetric difference operator `symDiffOp h` is a delta operator for `h ≠ 0`
in characteristic zero. -/
theorem isDeltaOperator_symDiffOp {h : K} (hh : h ≠ 0) :
    IsDeltaOperator h (symDiffOp h) := by
  refine ⟨?_, 1, one_ne_zero, ?_⟩
  · exact ((isShiftInvariant_shiftOp h h).sub (isShiftInvariant_shiftOp h (-h))).smul (2 * h)⁻¹
  · have hdiff : (X + C h) - (X + C (-h)) = C (2 * h) := by
      rw [C_neg, add_sub_add_left_eq_sub, sub_neg_eq_add, ← C_add, ← two_mul]
    rw [symDiffOp_apply, shiftOp_X, shiftOp_X, hdiff, Polynomial.smul_eq_C_mul, ← C_mul,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero hh), C_1]

/-- A polynomial annihilated by `fwdDiffOp h` (for `h ≠ 0` in characteristic zero) is constant. -/
theorem eq_C_of_fwdDiffOp_eq_zero {h : K} (hh : h ≠ 0) {p : K[X]} (hp : fwdDiffOp h p = 0) :
    p = C (p.eval 0) := by
  obtain ⟨c, hc⟩ := exists_fallingStepPoly_expansion h p.natDegree p le_rfl
  have hdiff : ∑ k ∈ Finset.range (p.natDegree + 1),
      (c k * (k : K)) • fallingStepPoly h (k - 1) = 0 := by
    have h0 := hp
    rw [hc, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, fwdDiffOp_fallingStepPoly_nat hh, smul_smul, mul_comm]
  cases hn : p.natDegree with
  | zero =>
    have hdeg : p.natDegree ≤ 0 := hn.le
    rw [Polynomial.eq_C_of_natDegree_le_zero hdeg]
    simp
  | succ m =>
    have hsum' : ∑ j ∈ Finset.range (m + 1),
        (c (j + 1) * ((j + 1 : ℕ) : K)) • fallingStepPoly h j = 0 := by
      rw [hn, Finset.sum_range_succ'] at hdiff
      simpa using hdiff
    have hck : ∀ k ≤ m + 1, k ≠ 0 → c k = 0 := by
      intro k hk hkne
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkne
      have hzj := fallingStepPoly_coeff_eq_zero_of_sum_eq_zero h m
        (fun j ↦ c (j + 1) * ((j + 1 : ℕ) : K)) hsum' j (Nat.succ_le_succ_iff.mp hk)
      exact (mul_eq_zero.mp hzj).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
    have hpC : p = c 0 • 1 := by
      rw [hc, hn, Finset.sum_range_succ']
      simp only [fallingStepPoly_zero]
      have hzero : ∑ x ∈ Finset.range (m + 1),
          c (x + 1) • fallingStepPoly h (x + 1) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [hck (x + 1) (by have := Finset.mem_range.mp hx; omega) (Nat.succ_ne_zero x),
          zero_smul]
      rw [hzero, zero_add]
    rw [hpC]
    simp [Algebra.smul_def]

/-- Rota expansion of a shift-invariant operator on `fallingStepPoly h n`. -/
theorem IsShiftInvariant.apply_fallingStepPoly {h : K} (hh : h ≠ 0)
    {S : Module.End K K[X]} (hS : IsShiftInvariant h S) (n : ℕ) :
    S (fallingStepPoly h n) = ∑ k ∈ Finset.range (n + 1),
      ((Nat.choose n k : K) * (S (fallingStepPoly h k)).eval 0) •
        fallingStepPoly h (n - k) := by
  induction n with
  | zero =>
    have h0 : fwdDiffOp h (S 1) = 0 := by
      have hcomm := LinearMap.congr_fun hS.fwdDiffOp_comm 1
      have hfz : fwdDiffOp h (1 : K[X]) = 0 := by simp
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hfz, map_zero] at hcomm
      exact hcomm.symm
    have hC := eq_C_of_fwdDiffOp_eq_zero hh h0
    simpa [Algebra.smul_def] using hC
  | succ n ih =>
    let rhs : K[X] := ∑ k ∈ Finset.range (n + 2),
      ((Nat.choose (n + 1) k : K) * (S (fallingStepPoly h k)).eval 0) •
        fallingStepPoly h (n + 1 - k)
    have hdiff : fwdDiffOp h (S (fallingStepPoly h (n + 1)) - rhs) = 0 := by
      rw [map_sub]
      have hlhs : fwdDiffOp h (S (fallingStepPoly h (n + 1))) =
          ((n + 1 : ℕ) : K) • S (fallingStepPoly h n) := by
        have hcomm := LinearMap.congr_fun hS.fwdDiffOp_comm (fallingStepPoly h (n + 1))
        rw [LinearMap.comp_apply, LinearMap.comp_apply, fwdDiffOp_fallingStepPoly hh, map_smul]
          at hcomm
        exact hcomm.symm
      rw [hlhs, ih, Finset.smul_sum]
      have hrhs : fwdDiffOp h rhs =
          ∑ k ∈ Finset.range (n + 1),
            (((n + 1 : ℕ) : K) * ((Nat.choose n k : K) * (S (fallingStepPoly h k)).eval 0)) •
              fallingStepPoly h (n - k) := by
        dsimp [rhs]
        rw [map_sum, Finset.sum_range_succ]
        have hlast : fwdDiffOp h
            (((Nat.choose (n + 1) (n + 1) : K) * (S (fallingStepPoly h (n + 1))).eval 0) •
              fallingStepPoly h (n + 1 - (n + 1))) = 0 := by
          have hsub0 : n + 1 - (n + 1) = 0 := Nat.sub_self (n + 1)
          rw [hsub0, map_smul, fwdDiffOp_fallingStepPoly_zero, smul_zero]
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : n + 1 - k - 1 = n - k := by omega
        rw [map_smul, fwdDiffOp_fallingStepPoly_nat hh, hsub, smul_smul]
        congr 1
        have hch : (Nat.choose (n + 1) k : K) * ((n + 1 - k : ℕ) : K) =
            ((n + 1 : ℕ) : K) * (Nat.choose n k : K) := by
          rw [← Nat.cast_mul, ← Nat.choose_mul_succ_eq n k]
          push_cast
          ring
        calc
          ((Nat.choose (n + 1) k : K) * (S (fallingStepPoly h k)).eval 0) * ((n + 1 - k : ℕ) : K)
              = ((Nat.choose (n + 1) k : K) * ((n + 1 - k : ℕ) : K)) *
                  (S (fallingStepPoly h k)).eval 0 := by ring
          _ = (((n + 1 : ℕ) : K) * (Nat.choose n k : K)) *
                (S (fallingStepPoly h k)).eval 0 := by rw [hch]
          _ = ((n + 1 : ℕ) : K) *
                ((Nat.choose n k : K) * (S (fallingStepPoly h k)).eval 0) := by ring
      rw [hrhs]
      have heq : ∑ i ∈ Finset.range (n + 1),
          ((n + 1 : ℕ) : K) • (((Nat.choose n i : K) * (S (fallingStepPoly h i)).eval 0) •
            fallingStepPoly h (n - i)) =
          ∑ k ∈ Finset.range (n + 1),
            (((n + 1 : ℕ) : K) * ((Nat.choose n k : K) * (S (fallingStepPoly h k)).eval 0)) •
              fallingStepPoly h (n - k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul]
      rw [heq, sub_self]
    have hC := eq_C_of_fwdDiffOp_eq_zero hh hdiff
    have hev : (S (fallingStepPoly h (n + 1)) - rhs).eval 0 = 0 := by
      rw [Polynomial.eval_sub, sub_eq_zero]
      dsimp [rhs]
      rw [eval_finset_sum, Finset.sum_range_succ]
      have hzero : ∑ x ∈ Finset.range (n + 1),
          (((Nat.choose (n + 1) x : K) * (S (fallingStepPoly h x)).eval 0) •
            fallingStepPoly h (n + 1 - x)).eval 0 = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hpos : 0 < n + 1 - x := by have := Finset.mem_range.mp hx; omega
        rw [Polynomial.eval_smul, eval_zero_fallingStepPoly h hpos, smul_zero]
      rw [hzero, zero_add, Nat.sub_self, fallingStepPoly_zero, Nat.choose_self, Nat.cast_one,
        one_mul, Polynomial.eval_smul, Polynomial.eval_one, smul_eq_mul, mul_one]
    rw [hev, map_zero, sub_eq_zero] at hC
    exact hC

/-- Every `h`-shift-invariant operator agrees on polynomials of degree at most `d` with a
polynomial in `fwdDiffOp h`. -/
theorem IsShiftInvariant.apply_eq_sum_fwdDiffOp {h : K} (hh : h ≠ 0)
    {S : Module.End K K[X]} (hS : IsShiftInvariant h S) {d : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ d) :
    S p = ∑ k ∈ Finset.range (d + 1),
      ((k.factorial : K)⁻¹ * (S (fallingStepPoly h k)).eval 0) •
        (fwdDiffOp h)^[k] p := by
  obtain ⟨c, rfl⟩ := exists_fallingStepPoly_expansion h d p hp
  rw [map_sum]
  have hsum2 :
      ∑ k ∈ Finset.range (d + 1),
          ((k.factorial : K)⁻¹ * (S (fallingStepPoly h k)).eval 0) •
            (fwdDiffOp h)^[k] (∑ j ∈ Finset.range (d + 1), c j • fallingStepPoly h j) =
        ∑ j ∈ Finset.range (d + 1), c j •
          ∑ k ∈ Finset.range (d + 1),
            ((k.factorial : K)⁻¹ * (S (fallingStepPoly h k)).eval 0) •
              (fwdDiffOp h)^[k] (fallingStepPoly h j) := by
    have hiter : ∀ k, (fwdDiffOp h)^[k] (∑ j ∈ Finset.range (d + 1), c j • fallingStepPoly h j) =
        ∑ j ∈ Finset.range (d + 1), c j • (fwdDiffOp h)^[k] (fallingStepPoly h j) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [Function.iterate_succ_apply', ih, map_sum, map_smul]
    simp_rw [hiter, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, smul_smul, mul_comm]
  rw [hsum2]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [map_smul]
  congr 1
  rw [hS.apply_fallingStepPoly hh j]
  have hsplit :
      ∑ k ∈ Finset.range (d + 1),
          ((k.factorial : K)⁻¹ * (S (fallingStepPoly h k)).eval 0) •
            (fwdDiffOp h)^[k] (fallingStepPoly h j) =
        ∑ k ∈ Finset.range (j + 1),
          ((k.factorial : K)⁻¹ * (S (fallingStepPoly h k)).eval 0) •
            (fwdDiffOp h)^[k] (fallingStepPoly h j) := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj_le))]
    intro k hk hnot
    rw [fwdDiffOp_iter_fallingStepPoly hh]
    have hk_gt : ¬ k ≤ j := fun hle ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    simp [hk_gt]
  rw [hsplit]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [fwdDiffOp_iter_fallingStepPoly hh]
  simp only [hk_le, ite_true, smul_smul]
  congr 1
  have hdesc : (Nat.descFactorial j k : K) = (k.factorial : K) * (Nat.choose j k : K) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose j k
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  calc
    (Nat.choose j k : K) * (S (fallingStepPoly h k)).eval 0
        = (k.factorial : K)⁻¹ * (k.factorial : K) *
            ((Nat.choose j k : K) * (S (fallingStepPoly h k)).eval 0) := by
          rw [inv_mul_cancel₀ hk0, one_mul]
    _ = ((k.factorial : K)⁻¹ * (S (fallingStepPoly h k)).eval 0) *
          ((Nat.descFactorial j k : ℕ) : K) := by
          rw [hdesc]
          ring

theorem IsShiftInvariant.natDegree_le {h : K} (hh : h ≠ 0)
    {S : Module.End K K[X]} (hS : IsShiftInvariant h S) (p : K[X]) :
    (S p).natDegree ≤ p.natDegree := by
  rw [hS.apply_eq_sum_fwdDiffOp hh le_rfl]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ ↦ ?_)
  dsimp only [Function.comp_def]
  exact (Polynomial.natDegree_smul_le _ _).trans
    ((natDegree_iterate_fwdDiffOp_le h k p).trans (Nat.sub_le _ _))

/-- Any two `h`-shift-invariant operators (`h ≠ 0` over a char-0 field) commute. -/
theorem IsShiftInvariant.comm {h : K} (hh : h ≠ 0)
    {S₁ S₂ : Module.End K K[X]} (h₁ : IsShiftInvariant h S₁) (h₂ : IsShiftInvariant h S₂) :
    S₁ ∘ₗ S₂ = S₂ ∘ₗ S₁ := by
  refine LinearMap.ext fun p ↦ ?_
  let d := p.natDegree
  have hd1 : (S₁ p).natDegree ≤ d := h₁.natDegree_le hh p
  have hd2 : (S₂ p).natDegree ≤ d := h₂.natDegree_le hh p
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    h₁.apply_eq_sum_fwdDiffOp hh hd2, h₂.apply_eq_sum_fwdDiffOp hh hd1]
  have hcomm1 : ∀ k, (fwdDiffOp h)^[k] (S₂ p) = S₂ ((fwdDiffOp h)^[k] p) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact (LinearMap.congr_fun h₂.fwdDiffOp_comm _).symm
  have hcomm2 : ∀ k, (fwdDiffOp h)^[k] (S₁ p) = S₁ ((fwdDiffOp h)^[k] p) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact (LinearMap.congr_fun h₁.fwdDiffOp_comm _).symm
  simp_rw [hcomm1, hcomm2]
  have hdeg_iter : ∀ k (q : K[X]), ((fwdDiffOp h)^[k] q).natDegree ≤ q.natDegree := by
    intro k
    induction k with
    | zero => intro q; simp
    | succ k ih =>
      intro q
      rw [Function.iterate_succ_apply']
      exact (natDegree_fwdDiffOp_le h _).trans ((Nat.sub_le _ _).trans (ih q))
  have hexp2 : ∀ k, S₂ ((fwdDiffOp h)^[k] p) =
      ∑ j ∈ Finset.range (d + 1),
        ((j.factorial : K)⁻¹ * (S₂ (fallingStepPoly h j)).eval 0) •
          (fwdDiffOp h)^[j] ((fwdDiffOp h)^[k] p) :=
    fun k ↦ h₂.apply_eq_sum_fwdDiffOp hh ((hdeg_iter k p).trans le_rfl)
  have hexp1 : ∀ j, S₁ ((fwdDiffOp h)^[j] p) =
      ∑ k ∈ Finset.range (d + 1),
        ((k.factorial : K)⁻¹ * (S₁ (fallingStepPoly h k)).eval 0) •
          (fwdDiffOp h)^[k] ((fwdDiffOp h)^[j] p) :=
    fun j ↦ h₁.apply_eq_sum_fwdDiffOp hh ((hdeg_iter j p).trans le_rfl)
  simp_rw [hexp2, hexp1, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, smul_smul, mul_comm, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
    add_comm]

theorem IsShiftInvariant.natDegree_lt_of_apply_one_zero {h : K} (hh : h ≠ 0)
    {N : Module.End K K[X]} (hN : IsShiftInvariant h N) (hN1 : (N 1).eval 0 = 0)
    (p : K[X]) :
    (N p).natDegree < p.natDegree ∨ N p = 0 := by
  rcases eq_or_ne p.natDegree 0 with h0 | hpos
  · have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hC, show C (p.coeff 0) = p.coeff 0 • (1 : K[X]) by simp [Algebra.smul_def], map_smul]
    have h1 : N 1 = 0 := by
      have := hN.apply_fallingStepPoly hh 0
      simpa [hN1] using this
    right
    rw [h1, smul_zero]
  · left
    rw [hN.apply_eq_sum_fwdDiffOp hh le_rfl, Finset.sum_range_succ']
    simp only [fallingStepPoly_zero, hN1, mul_zero, zero_smul, add_zero]
    by_cases hzero : ∑ x ∈ Finset.range p.natDegree,
        (((x + 1).factorial : K)⁻¹ * (N (fallingStepPoly h (x + 1))).eval 0) •
          (fwdDiffOp h)^[x + 1] p = 0
    · rw [hzero, Polynomial.natDegree_zero]
      exact Nat.pos_of_ne_zero hpos
    · refine lt_of_le_of_lt (b := p.natDegree - 1)
        ((Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun x _ ↦ ?_)) (by omega)
      dsimp only [Function.comp_def]
      refine (Polynomial.natDegree_smul_le _ _).trans ?_
      exact (natDegree_iterate_fwdDiffOp_le h (x + 1) p).trans (by omega)

theorem IsShiftInvariant.pow_apply_eq_zero_of_apply_one_zero {h : K} (hh : h ≠ 0)
    {N : Module.End K K[X]} (hN : IsShiftInvariant h N) (hN1 : (N 1).eval 0 = 0) :
    ∀ (m : ℕ) (p : K[X]), p.natDegree < m → (N ^ m) p = 0
  | 0, _, hp => absurd hp (Nat.not_lt_zero _)
  | m + 1, p, hp => by
    rw [pow_succ, mul_apply_eq_comp]
    rcases hN.natDegree_lt_of_apply_one_zero hh hN1 p with hlt | heq0
    · exact hN.pow_apply_eq_zero_of_apply_one_zero hh hN1 m (N p)
        (lt_of_lt_of_le hlt (by omega))
    · rw [heq0, map_zero]

theorem fwdDiffOp_ne_zero_of_natDegree_pos {h : K} (hh : h ≠ 0) {p : K[X]}
    (hp : 0 < p.natDegree) : fwdDiffOp h p ≠ 0 := by
  intro h0
  have hC := eq_C_of_fwdDiffOp_eq_zero hh h0
  have hdeg : p.natDegree = 0 := by
    rw [hC, Polynomial.natDegree_C]
  omega

theorem natDegree_fwdDiffOp {h : K} (hh : h ≠ 0) {p : K[X]} (hp : 0 < p.natDegree) :
    (fwdDiffOp h p).natDegree = p.natDegree - 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [Nat.succ_eq_add_one] at hm
  have hle : (fwdDiffOp h p).natDegree ≤ m := by
    have := natDegree_fwdDiffOp_le h p
    rw [hm] at this
    exact this
  obtain ⟨c, hc⟩ := exists_fallingStepPoly_expansion h (m + 1) p hm.le
  have htop : c (m + 1) = p.coeff (m + 1) :=
    (coeff_top_fallingStepPoly_expansion hc).symm
  have hp_ne : p.coeff (m + 1) ≠ 0 := by
    rw [← hm]
    exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hp)
  have hdiff : fwdDiffOp h p = ∑ k ∈ Finset.range (m + 1),
      (((k + 1 : ℕ) : K) * c (k + 1)) • fallingStepPoly h k := by
    rw [hc, map_sum, Finset.sum_range_succ']
    simp only [map_smul, fwdDiffOp_fallingStepPoly_zero, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fwdDiffOp_fallingStepPoly hh, smul_smul, mul_comm]
  have hcoeff_m : (fwdDiffOp h p).coeff m = ((m + 1 : ℕ) : K) * c (m + 1) := by
    have h1 := congrArg (fun q : K[X] ↦ q.coeff m) hdiff
    rw [coeff_finset_sum, Finset.sum_range_succ] at h1
    have hlow : ∑ k ∈ Finset.range m,
        ((((k + 1 : ℕ) : K) * c (k + 1)) • fallingStepPoly h k).coeff m = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hklt : (fallingStepPoly h k).natDegree < m := by
        rw [natDegree_fallingStepPoly]
        exact Finset.mem_range.mp hk
      rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_eq_zero_of_natDegree_lt hklt,
        smul_zero]
    have hmon : (fallingStepPoly h m).coeff m = 1 := by
      have hmon0 := (monic_fallingStepPoly h m).coeff_natDegree
      rwa [natDegree_fallingStepPoly] at hmon0
    rw [hlow, zero_add, AddMonoidAlgebra.coeff_smul_apply, hmon, smul_eq_mul, mul_one] at h1
    exact h1
  have hcoeff_ne : (fwdDiffOp h p).coeff m ≠ 0 := by
    rw [hcoeff_m, htop]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hp_ne
  have hm_le : m ≤ (fwdDiffOp h p).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hcoeff_ne
  rw [hm]
  omega

/-- Every delta operator lowers positive polynomial degree by `1` (hence annihilates `p` iff `p` is
constant). -/
theorem IsDeltaOperator.apply_ne_zero_of_natDegree_pos {h : K} (hh : h ≠ 0)
    {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q) {p : K[X]} (hp : 0 < p.natDegree) :
    Q p ≠ 0 := by
  obtain ⟨c, hc0, hQX⟩ := hQ.2
  have hreg : IsRegular h := IsRegular.of_ne_zero hh
  have hQ1 : Q 1 = 0 := by simpa using hQ.apply_C hreg 1
  have h1 : (Q (fallingStepPoly h 0)).eval 0 = 0 := by simp [hQ1]
  have h2 : (Q (fallingStepPoly h 1)).eval 0 = c := by simp [hQX]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [Nat.succ_eq_add_one] at hm
  have hexp := hQ.1.apply_eq_sum_fwdDiffOp hh hm.le
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hexp
  have ht0 : ((0 : ℕ).factorial : K)⁻¹ * (Q (fallingStepPoly h 0)).eval 0 = 0 := by
    rw [h1, mul_zero]
  have ht1 : ((1 : ℕ).factorial : K)⁻¹ * (Q (fallingStepPoly h 1)).eval 0 = c := by
    rw [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, h2]
  have hsplit : Q p =
      (∑ k ∈ Finset.range m,
        (((k + 2).factorial : K)⁻¹ * (Q (fallingStepPoly h (k + 2))).eval 0) •
          (fwdDiffOp h)^[k + 2] p) +
        c • fwdDiffOp h p := by
    rw [hexp, ht0, zero_smul, add_zero]
    simp only [Nat.reduceAdd, Function.iterate_one, ht1]
  have hcoeff : (Q p).coeff m = c * (fwdDiffOp h p).coeff m := by
    rw [hsplit, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    have hrem : (∑ k ∈ Finset.range m,
        (((k + 2).factorial : K)⁻¹ * (Q (fallingStepPoly h (k + 2))).eval 0) •
          (fwdDiffOp h)^[k + 2] p).coeff m = 0 := by
      rw [coeff_finset_sum]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [AddMonoidAlgebra.coeff_smul_apply]
      rcases eq_or_ne m 0 with rfl | hmpos
      · have h0 : (fwdDiffOp h)^[x + 2] p = 0 :=
          iterate_fwdDiffOp_eq_zero_of_natDegree_lt hh (by omega)
        rw [h0, Polynomial.coeff_zero, smul_zero]
      · have hdeg : ((fwdDiffOp h)^[x + 2] p).natDegree < m := by
          have := natDegree_iterate_fwdDiffOp_le h (x + 2) p
          rw [hm] at this
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, smul_zero]
    rw [hrem, zero_add]
  have hfd_deg : (fwdDiffOp h p).natDegree = m := by
    rw [natDegree_fwdDiffOp hh hp, hm]
    omega
  have hfd_ne : (fwdDiffOp h p).coeff m ≠ 0 := by
    rw [← hfd_deg]
    exact Polynomial.leadingCoeff_ne_zero.mpr (fwdDiffOp_ne_zero_of_natDegree_pos hh hp)
  intro hQp0
  rw [hQp0, Polynomial.coeff_zero] at hcoeff
  exact (mul_ne_zero hc0 hfd_ne) hcoeff.symm

/-- Every delta operator annihilates a polynomial if and only if that polynomial is constant. -/
theorem IsDeltaOperator.eq_C_of_apply_eq_zero {h : K} (hh : h ≠ 0)
    {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q) {p : K[X]} (hp : Q p = 0) :
    p = C (p.eval 0) := by
  have hdeg : p.natDegree = 0 := by
    by_contra hpos
    exact hQ.apply_ne_zero_of_natDegree_pos hh (Nat.pos_of_ne_zero hpos) hp
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
  simp

end FieldTheory

end Polynomial.Rota

end
