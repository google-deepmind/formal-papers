module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Two-Sided Linear Difference Equations

This module develops the foundational theory of two-sided linear difference equations of order `d`
over commutative semirings, commutative rings, and fields, indexed over `ℤ`:
$$\sum_{k = 0}^{d} c_k(n)\, f(n - k) = r(n) \qquad (n \in \mathbb{Z}).$$

Unlike one-sided linear recurrences indexed over `ℕ`, two-sided linear difference equations
require both the leading coefficient $c_0(n)$ and the trailing coefficient $c_d(n)$ to be
nonvanishing across `ℤ` in order to propagate uniquely in both forward and backward directions from
any `d`-term initial window $[m, m + d - 1]$.

## Main declarations

* `LinearDifference.evalOp`, `LinearDifference.linearOp`: evaluation of the linear difference
  operator on sequences `ℤ → K` and its bundling as a `K`-linear endomorphism.
* `LinearDifference.IsHomSol`, `LinearDifference.IsInhomSol`, `LinearDifference.homSolSpace`:
  homogeneous and inhomogeneous solution predicates and the kernel submodule of homogeneous
  solutions.
* `LinearDifference.solveFrom`, `LinearDifference.solveFrom_eq_init`,
  `LinearDifference.isInhomSol_solveFrom`, `LinearDifference.eq_solveFrom_of_isInhomSol`,
  `LinearDifference.eq_of_isInhomSol_eqOn`: two-sided existence and uniqueness from an initial
  window of `d` consecutive values.
* `LinearDifference.toWindowEquiv`, `LinearDifference.homSolSpace_finite`,
  `LinearDifference.homSolSpace_finrank`: canonical `K`-linear equivalence with `Fin d → K`, finite
  dimensionality, and `finrank = d`.
* `LinearDifference.linearIndependent_window_iff`,
  `LinearDifference.existsUnique_linearCombination_of_linearIndependent`,
  `LinearDifference.canonBasis`, `LinearDifference.complementarySol`,
  `LinearDifference.eq_complementarySol_add_particular`: window criterion for linear independence,
  canonical basis, complementary solution, and general inhomogeneous decomposition.
* `LinearDifference.constCoeffs`, `LinearDifference.IsHomSol.shift_constCoeffs`,
  `LinearDifference.canonBasis_constCoeffs_natCast`: constant-coefficient embedding, translation
  invariance, and agreement with `LinearRecurrence.mkSol` on `ℕ`.
* `LinearDifference.constCoeffs_fibonacci_witness`, `LinearDifference.quadVarCoeffs`,
  `LinearDifference.homSolSpace_finrank_quadVarCoeffs`,
  `LinearDifference.linearIndependent_canonBasis_quadVarCoeffs`,
  `LinearDifference.not_isHomSol_quadVarCoeffs_const_one`,
  `LinearDifference.not_isHomSol_quadVarCoeffs_shift_canonBasis`: constant- and
  variable-coefficient witnesses over `ℚ` under standard Lean axioms.

## References

* S. R. Mane, *Solutions of inhomogeneous linear difference equations using Green's functions*,
  arXiv:2503.19231 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace LinearDifference

section CommSemiring

variable {K : Type*} [CommSemiring K]

/-- Pointwise evaluation at `n : ℤ` of an order-`d` two-sided linear difference operator with
coefficients `c : Fin (d + 1) → ℤ → K` on a sequence `f : ℤ → K`, given by
$\sum_{k=0}^{d} c_k(n) f(n - k)$. -/
@[expose]
def evalOp (d : ℕ) (c : Fin (d + 1) → ℤ → K) (f : ℤ → K) (n : ℤ) : K :=
  ∑ k : Fin (d + 1), c k n * f (n - k)

/-- Function-level unfolding of `LinearDifference.evalOp`. -/
theorem evalOp_def (d : ℕ) (c : Fin (d + 1) → ℤ → K) (f : ℤ → K) :
    evalOp d c f = fun n ↦ ∑ k : Fin (d + 1), c k n * f (n - k) := rfl

/-- Pointwise evaluation formula for `LinearDifference.evalOp`. -/
@[simp, grind =]
theorem evalOp_apply (d : ℕ) (c : Fin (d + 1) → ℤ → K) (f : ℤ → K) (n : ℤ) :
    evalOp d c f n = ∑ k : Fin (d + 1), c k n * f (n - k) := rfl

/-- Applying `evalOp` to the zero sequence yields `0`. -/
theorem evalOp_zero (d : ℕ) (c : Fin (d + 1) → ℤ → K) (n : ℤ) : evalOp d c 0 n = 0 := by simp

/-- Pointwise additivity of `evalOp` in the sequence argument. -/
theorem evalOp_add (d : ℕ) (c : Fin (d + 1) → ℤ → K) (f g : ℤ → K) (n : ℤ) :
    evalOp d c (f + g) n = evalOp d c f n + evalOp d c g n := by
  simp only [evalOp_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `evalOp` in the sequence argument. -/
theorem evalOp_smul (d : ℕ) (c : Fin (d + 1) → ℤ → K) (a : K) (f : ℤ → K) (n : ℤ) :
    evalOp d c (a • f) n = a * evalOp d c f n := by
  simp only [evalOp_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_left_comm]

/-- Finite-sum linearity of `evalOp` in the sequence argument. -/
theorem evalOp_sum (d : ℕ) (c : Fin (d + 1) → ℤ → K) {ι : Type*} (s : Finset ι)
    (F : ι → ℤ → K) (n : ℤ) :
    evalOp d c (∑ i ∈ s, F i) n = ∑ i ∈ s, evalOp d c (F i) n := by
  simp only [evalOp_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- The `K`-linear difference operator `(ℤ → K) →ₗ[K] (ℤ → K)` associated to order `d` and
coefficient family `c`. -/
@[expose]
def linearOp (d : ℕ) (c : Fin (d + 1) → ℤ → K) : (ℤ → K) →ₗ[K] (ℤ → K) where
  toFun := evalOp d c
  map_add' f g := funext fun n ↦ evalOp_add d c f g n
  map_smul' a f := funext fun n ↦ evalOp_smul d c a f n

/-- Underlying function unfolding of `LinearDifference.linearOp`. -/
theorem linearOp_def (d : ℕ) (c : Fin (d + 1) → ℤ → K) : ⇑(linearOp d c) = evalOp d c := rfl

/-- Pointwise evaluation of `LinearDifference.linearOp` agrees with `LinearDifference.evalOp`. -/
@[simp, grind =]
theorem linearOp_apply (d : ℕ) (c : Fin (d + 1) → ℤ → K) (f : ℤ → K) (n : ℤ) :
    linearOp d c f n = evalOp d c f n := rfl

/-- A sequence `f : ℤ → K` is a homogeneous solution of the order-`d` difference equation with
coefficients `c` if `evalOp d c f n = 0` for all `n : ℤ`. -/
@[expose]
def IsHomSol (d : ℕ) (c : Fin (d + 1) → ℤ → K) (f : ℤ → K) : Prop :=
  ∀ n : ℤ, evalOp d c f n = 0

/-- Definitional unfolding of `LinearDifference.IsHomSol`. -/
theorem isHomSol_def (d : ℕ) (c : Fin (d + 1) → ℤ → K) (f : ℤ → K) :
    IsHomSol d c f ↔ ∀ n : ℤ, evalOp d c f n = 0 := Iff.rfl

/-- Characterization of `LinearDifference.IsHomSol` as pointwise vanishing of `evalOp`. -/
@[simp, grind =]
theorem isHomSol_iff (d : ℕ) (c : Fin (d + 1) → ℤ → K) (f : ℤ → K) :
    IsHomSol d c f ↔ ∀ n : ℤ, evalOp d c f n = 0 := Iff.rfl

/-- The zero sequence is a homogeneous solution. -/
theorem IsHomSol.zero (d : ℕ) (c : Fin (d + 1) → ℤ → K) : IsHomSol d c 0 :=
  fun n ↦ evalOp_zero d c n

/-- The sum of two homogeneous solutions is a homogeneous solution. -/
theorem IsHomSol.add {d : ℕ} {c : Fin (d + 1) → ℤ → K} {f g : ℤ → K}
    (hf : IsHomSol d c f) (hg : IsHomSol d c g) : IsHomSol d c (f + g) :=
  fun n ↦ by rw [evalOp_add, hf n, hg n, add_zero]

/-- Any scalar multiple of a homogeneous solution is a homogeneous solution. -/
theorem IsHomSol.smul {d : ℕ} {c : Fin (d + 1) → ℤ → K} {f : ℤ → K}
    (hf : IsHomSol d c f) (a : K) : IsHomSol d c (a • f) :=
  fun n ↦ by rw [evalOp_smul, hf n, mul_zero]

/-- Any finite sum of homogeneous solutions is a homogeneous solution. -/
theorem IsHomSol.sum {d : ℕ} {c : Fin (d + 1) → ℤ → K} {ι : Type*} {s : Finset ι}
    {F : ι → ℤ → K} (hF : ∀ i ∈ s, IsHomSol d c (F i)) : IsHomSol d c (∑ i ∈ s, F i) :=
  fun n ↦ by rw [evalOp_sum]; exact Finset.sum_eq_zero fun i hi ↦ hF i hi n

/-- A sequence `f : ℤ → K` is an inhomogeneous solution with forcing term `r : ℤ → K` if
`evalOp d c f n = r n` for all `n : ℤ`. -/
@[expose]
def IsInhomSol (d : ℕ) (c : Fin (d + 1) → ℤ → K) (r f : ℤ → K) : Prop :=
  ∀ n : ℤ, evalOp d c f n = r n

/-- Definitional unfolding of `LinearDifference.IsInhomSol`. -/
theorem isInhomSol_def (d : ℕ) (c : Fin (d + 1) → ℤ → K) (r f : ℤ → K) :
    IsInhomSol d c r f ↔ ∀ n : ℤ, evalOp d c f n = r n := Iff.rfl

/-- Characterization of `LinearDifference.IsInhomSol` as pointwise agreement with `r`. -/
@[simp, grind =]
theorem isInhomSol_iff (d : ℕ) (c : Fin (d + 1) → ℤ → K) (r f : ℤ → K) :
    IsInhomSol d c r f ↔ ∀ n : ℤ, evalOp d c f n = r n := Iff.rfl

/-- An inhomogeneous solution with forcing term `0` is precisely a homogeneous solution. -/
theorem isInhomSol_zero_iff (d : ℕ) (c : Fin (d + 1) → ℤ → K) (f : ℤ → K) :
    IsInhomSol d c 0 f ↔ IsHomSol d c f := Iff.rfl

/-- Adding a homogeneous solution to an inhomogeneous solution with forcing term `r` yields another
inhomogeneous solution with forcing term `r`. -/
theorem IsInhomSol.add_hom {d : ℕ} {c : Fin (d + 1) → ℤ → K} {r f g : ℤ → K}
    (hf : IsInhomSol d c r f) (hg : IsHomSol d c g) : IsInhomSol d c r (f + g) :=
  fun n ↦ by rw [evalOp_add, hf n, hg n, add_zero]

/-- The `K`-submodule of homogeneous solutions, defined as `LinearMap.ker (linearOp d c)`. -/
@[expose]
def homSolSpace (d : ℕ) (c : Fin (d + 1) → ℤ → K) : Submodule K (ℤ → K) :=
  LinearMap.ker (linearOp d c)

/-- Definitional unfolding of `LinearDifference.homSolSpace`. -/
theorem homSolSpace_def (d : ℕ) (c : Fin (d + 1) → ℤ → K) :
    homSolSpace d c = LinearMap.ker (linearOp d c) := rfl

/-- Membership in `LinearDifference.homSolSpace` coincides with `LinearDifference.IsHomSol`. -/
@[simp, grind =]
theorem mem_homSolSpace_iff (d : ℕ) (c : Fin (d + 1) → ℤ → K) (f : ℤ → K) :
    f ∈ homSolSpace d c ↔ IsHomSol d c f := by
  rw [homSolSpace_def, LinearMap.mem_ker, funext_iff]
  rfl

end CommSemiring

section CommRing

variable {K : Type*} [CommRing K]

/-- Pointwise subtractivity of `evalOp` in the sequence argument. -/
theorem evalOp_sub (d : ℕ) (c : Fin (d + 1) → ℤ → K) (f g : ℤ → K) (n : ℤ) :
    evalOp d c (f - g) n = evalOp d c f n - evalOp d c g n := by
  simp only [evalOp_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The negation of a homogeneous solution is a homogeneous solution. -/
theorem IsHomSol.neg {d : ℕ} {c : Fin (d + 1) → ℤ → K} {f : ℤ → K}
    (hf : IsHomSol d c f) : IsHomSol d c (-f) := fun n ↦ by
  have h : -f = (-1 : K) • f := funext fun _ ↦ neg_eq_neg_one_mul _
  rw [h, evalOp_smul, hf n, mul_zero]

/-- The difference of two homogeneous solutions is a homogeneous solution. -/
theorem IsHomSol.sub {d : ℕ} {c : Fin (d + 1) → ℤ → K} {f g : ℤ → K}
    (hf : IsHomSol d c f) (hg : IsHomSol d c g) : IsHomSol d c (f - g) :=
  fun n ↦ by rw [evalOp_sub, hf n, hg n, sub_self]

/-- The difference of two inhomogeneous solutions with the same forcing term `r` is a homogeneous
solution. -/
theorem IsInhomSol.sub_isInhomSol {d : ℕ} {c : Fin (d + 1) → ℤ → K} {r f g : ℤ → K}
    (hf : IsInhomSol d c r f) (hg : IsInhomSol d c r g) : IsHomSol d c (f - g) :=
  fun n ↦ by rw [evalOp_sub, hf n, hg n, sub_self]

end CommRing

section Field

variable {K : Type*} [Field K]

private def solveForward (d : ℕ) (c : Fin (d + 1) → ℤ → K) (r : ℤ → K)
    (m : ℤ) (init : Fin d → K) : ℕ → K
  | k =>
    if hk : k < d then init ⟨k, hk⟩
    else
      (c 0 (m + k))⁻¹ * (r (m + k) - ∑ j : Fin d,
        c j.succ (m + k) * solveForward d c r m init (k - (j.val + 1)))
termination_by k => k
decreasing_by
  have := j.isLt
  omega

private def solveBackward (d : ℕ) (c : Fin (d + 1) → ℤ → K) (r : ℤ → K)
    (m : ℤ) (init : Fin d → K) : ℕ → K
  | k =>
    let N : ℤ := m - 1 - k + d
    (c (Fin.last d) N)⁻¹ * (r N - ∑ j : Fin d,
      c j.castSucc N *
        if h : d - j.val ≤ k then
          solveBackward d c r m init (k - (d - j.val))
        else
          init ⟨d - j.val - 1 - k, by have := j.isLt; omega⟩)
termination_by k => k
decreasing_by have := j.isLt; omega

/-- Canonical two-sided solution of `evalOp d c f = r` over `ℤ` constructed from an initial window
`init : Fin d → K` at `m, m + 1, ..., m + (d - 1)`. When `∀ n, c 0 n ≠ 0` and
`∀ n, c (Fin.last d) n ≠ 0`, `solveFrom d c r m init` satisfies `IsInhomSol d c r`. -/
def solveFrom (d : ℕ) (c : Fin (d + 1) → ℤ → K) (r : ℤ → K)
    (m : ℤ) (init : Fin d → K) (n : ℤ) : K :=
  if m ≤ n then
    solveForward d c r m init (n - m).toNat
  else
    solveBackward d c r m init (m - 1 - n).toNat

/-- Evaluating `solveFrom d c r m init` on the initial window `m + i` (`i : Fin d`) recovers
`init i`. -/
theorem solveFrom_eq_init (d : ℕ) (c : Fin (d + 1) → ℤ → K) (r : ℤ → K)
    (m : ℤ) (init : Fin d → K) (i : Fin d) :
    solveFrom d c r m init (m + i) = init i := by
  have hle : m ≤ m + (i : ℤ) := le_add_of_nonneg_right (Int.natCast_nonneg i)
  have htoNat : (m + (i : ℤ) - m).toNat = i.val := by simp
  rw [solveFrom, ite_eq_left_iff.mpr fun h ↦ absurd hle h, htoNat, solveForward]
  simp [i.isLt]

private lemma solveFrom_add_nat (d : ℕ) (c : Fin (d + 1) → ℤ → K) (r : ℤ → K)
    (m : ℤ) (init : Fin d → K) (k : ℕ) :
    solveFrom d c r m init (m + k) = solveForward d c r m init k := by
  have hle : m ≤ m + (k : ℤ) := le_add_of_nonneg_right (Int.natCast_nonneg k)
  rw [solveFrom, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
  simp

private lemma solveFrom_sub_one_sub_nat (d : ℕ) (c : Fin (d + 1) → ℤ → K) (r : ℤ → K)
    (m : ℤ) (init : Fin d → K) (k : ℕ) :
    solveFrom d c r m init (m - 1 - k) = solveBackward d c r m init k := by
  have hlt : ¬ (m ≤ m - 1 - (k : ℤ)) := by omega
  have htoNat : (m - 1 - (m - 1 - (k : ℤ))).toNat = k := by omega
  rw [solveFrom, ite_eq_right_iff.mpr fun h ↦ absurd h hlt, htoNat]

/-- If both the leading coefficient `c 0` and trailing coefficient `c (Fin.last d)` are
everywhere nonzero on `ℤ`, then `solveFrom d c r m init` solves `evalOp d c f = r` on all `ℤ`. -/
theorem isInhomSol_solveFrom {d : ℕ} {c : Fin (d + 1) → ℤ → K} {r : ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    (m : ℤ) (init : Fin d → K) :
    IsInhomSol d c r (solveFrom d c r m init) := by
  intro n
  rw [evalOp_apply]
  by_cases hmd : m + d ≤ n
  · set k : ℕ := (n - m).toNat
    have hn : n = m + k := by omega
    have hkd : ¬ (k < d) := by omega
    rw [Fin.sum_univ_succ]
    have hf0 : solveFrom d c r m init n =
        (c 0 n)⁻¹ * (r n - ∑ j : Fin d,
          c j.succ n * solveForward d c r m init (k - (j.val + 1))) := by
      rw [hn, solveFrom_add_nat, solveForward, dite_eq_right_iff.mpr fun h ↦ absurd h hkd]
    have hsum : (∑ j : Fin d, c j.succ n * solveFrom d c r m init (n - j.succ)) =
        ∑ j : Fin d, c j.succ n * solveForward d c r m init (k - (j.val + 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.val + 1 ≤ k := by have := j.isLt; omega
      have hidx : n - (j.succ : ℤ) = m + ((k - (j.val + 1) : ℕ) : ℤ) := by
        simp only [Fin.val_succ]; omega
      rw [hidx, solveFrom_add_nat]
    rw [Fin.val_zero, Int.ofNat_zero, sub_zero, hsum, hf0, mul_inv_cancel_left₀ (hc0 n),
      sub_add_cancel]
  · set k : ℕ := (m + d - 1 - n).toNat
    have hn : n = m - 1 - k + d := by omega
    rw [Fin.sum_univ_castSucc]
    have hflast : solveFrom d c r m init (n - Fin.last d) = solveBackward d c r m init k := by
      have hidx : n - (Fin.last d : ℤ) = m - 1 - k := by simp only [Fin.val_last]; omega
      rw [hidx, solveFrom_sub_one_sub_nat]
    have hsum : (∑ j : Fin d, c j.castSucc n * solveFrom d c r m init (n - j.castSucc)) =
        ∑ j : Fin d, c j.castSucc n *
          if h : d - j.val ≤ k then solveBackward d c r m init (k - (d - j.val))
          else init ⟨d - j.val - 1 - k, by have := j.isLt; omega⟩ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      split_ifs with hle
      · have hidx : n - (j.castSucc : ℤ) = m - 1 - ((k - (d - j.val) : ℕ) : ℤ) := by
          simp only [Fin.val_castSucc]; omega
        rw [hidx, solveFrom_sub_one_sub_nat]
      · have hidx : n - (j.castSucc : ℤ) = m + ((d - j.val - 1 - k : ℕ) : ℤ) := by
          simp only [Fin.val_castSucc]; have := j.isLt; omega
        rw [hidx]
        exact solveFrom_eq_init d c r m init ⟨d - j.val - 1 - k, by have := j.isLt; omega⟩
    have hback : solveBackward d c r m init k =
        (c (Fin.last d) n)⁻¹ * (r n - ∑ j : Fin d, c j.castSucc n *
          if h : d - j.val ≤ k then solveBackward d c r m init (k - (d - j.val))
          else init ⟨d - j.val - 1 - k, by have := j.isLt; omega⟩) := by
      conv_lhs => rw [solveBackward]
      have hN : (m - 1 - (k : ℤ) + (d : ℤ)) = n := hn.symm
      simp only [hN]
    rw [hflast, hback, hsum, mul_inv_cancel_left₀ (hcd n), add_sub_cancel]

private lemma eq_solveForward_of_isInhomSol {d : ℕ} {c : Fin (d + 1) → ℤ → K} {r f : ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hf : IsInhomSol d c r f) (m : ℤ) (k : ℕ) :
    f (m + k) = solveForward d c r m (fun i ↦ f (m + i)) k := by
  induction k using Nat.strong_induction_on with | ind k ih =>
  rw [solveForward]
  dsimp only
  split_ifs with hkd
  · rfl
  · have heq := hf (m + k)
    rw [evalOp_apply, Fin.sum_univ_succ, Fin.val_zero, Int.ofNat_zero, sub_zero] at heq
    have hsum : (∑ j : Fin d, c j.succ (m + k) * f (m + k - j.succ)) =
        ∑ j : Fin d, c j.succ (m + k) *
          solveForward d c r m (fun i ↦ f (m + i)) (k - (j.val + 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjlt : j.val < d := j.isLt
      have hsub : m + (k : ℤ) - (j.succ : ℤ) = m + ((k - (j.val + 1) : ℕ) : ℤ) := by
        simp only [Fin.val_succ]
        omega
      rw [hsub, ih (k - (j.val + 1)) (by omega)]
    rw [hsum] at heq
    apply mul_left_cancel₀ (hc0 (m + k))
    rw [mul_inv_cancel_left₀ (hc0 (m + k))]
    exact eq_sub_of_add_eq heq

private lemma eq_solveBackward_of_isInhomSol {d : ℕ} {c : Fin (d + 1) → ℤ → K} {r f : ℤ → K}
    (hcd : ∀ n, c (Fin.last d) n ≠ 0) (hf : IsInhomSol d c r f) (m : ℤ) (k : ℕ) :
    f (m - 1 - k) = solveBackward d c r m (fun i ↦ f (m + i)) k := by
  induction k using Nat.strong_induction_on with | ind k ih =>
  conv_rhs => rw [solveBackward]
  set N : ℤ := m - 1 - k + d
  have heq := hf N
  rw [evalOp_apply, Fin.sum_univ_castSucc] at heq
  have hflast : N - (Fin.last d : ℤ) = m - 1 - k := by
    simp only [Fin.val_last]
    omega
  have hsum : (∑ j : Fin d, c j.castSucc N * f (N - j.castSucc)) =
      ∑ j : Fin d, c j.castSucc N *
        if h : d - j.val ≤ k then
          solveBackward d c r m (fun i ↦ f (m + i)) (k - (d - j.val))
        else
          f (m + (⟨d - j.val - 1 - k, by have := j.isLt; omega⟩ : Fin d)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hjlt : j.val < d := j.isLt
    split_ifs with hle
    · have hsub : N - (j.castSucc : ℤ) = m - 1 - ((k - (d - j.val) : ℕ) : ℤ) := by
        simp only [Fin.val_castSucc]; omega
      rw [hsub]
      exact ih (k - (d - j.val)) (by omega)
    · have hsub : N - (j.castSucc : ℤ) = m + ((d - j.val - 1 - k : ℕ) : ℤ) := by
        simp only [Fin.val_castSucc]; omega
      rw [hsub]
  rw [hflast, hsum] at heq
  apply mul_left_cancel₀ (hcd N)
  rw [mul_inv_cancel_left₀ (hcd N)]
  exact eq_sub_of_add_eq' heq

/-- Any inhomogeneous solution `f` of `evalOp d c f = r` (with `c 0` and `c (Fin.last d)`
everywhere nonzero) equals `solveFrom d c r m` evaluated on its initial window at `m`. -/
theorem eq_solveFrom_of_isInhomSol {d : ℕ} {c : Fin (d + 1) → ℤ → K} {r f : ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    (hf : IsInhomSol d c r f) (m : ℤ) :
    f = solveFrom d c r m (fun i ↦ f (m + i)) := by
  ext n
  by_cases hmn : m ≤ n
  · set k : ℕ := (n - m).toNat
    have hn : n = m + k := by omega
    rw [hn, solveFrom_add_nat]
    exact eq_solveForward_of_isInhomSol hc0 hf m k
  · set k : ℕ := (m - 1 - n).toNat
    have hn : n = m - 1 - k := by omega
    rw [hn, solveFrom_sub_one_sub_nat]
    exact eq_solveBackward_of_isInhomSol hcd hf m k

/-- **Two-sided uniqueness**: two inhomogeneous solutions of `evalOp d c f = r` (with `c 0` and
`c (Fin.last d)` everywhere nonzero) that agree on a `d`-element window `m + i` (`i : Fin d`)
coincide everywhere on `ℤ`. -/
theorem eq_of_isInhomSol_eqOn {d : ℕ} {c : Fin (d + 1) → ℤ → K} {r f g : ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    (hf : IsInhomSol d c r f) (hg : IsInhomSol d c r g) (m : ℤ)
    (heq : ∀ i : Fin d, f (m + i) = g (m + i)) :
    f = g := by
  rw [eq_solveFrom_of_isInhomSol hc0 hcd hf m, eq_solveFrom_of_isInhomSol hc0 hcd hg m]
  congr 1
  exact funext heq

/-- Canonical `K`-linear equivalence between the homogeneous solution space `homSolSpace d c` and
the `d`-dimensional window space `Fin d → K`, sending `u` to `(i ↦ u.1 (m + i))`. -/
@[expose]
def toWindowEquiv (d : ℕ) (c : Fin (d + 1) → ℤ → K)
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) (m : ℤ) :
    homSolSpace d c ≃ₗ[K] (Fin d → K) where
  toFun u i := u.val (m + i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun init :=
    ⟨solveFrom d c 0 m init, (mem_homSolSpace_iff d c _).mpr (isInhomSol_solveFrom hc0 hcd m init)⟩
  left_inv u := Subtype.ext (eq_solveFrom_of_isInhomSol hc0 hcd
    ((mem_homSolSpace_iff d c u.val).mp u.property) m).symm
  right_inv init := funext fun i ↦ solveFrom_eq_init d c 0 m init i

/-- Evaluating `toWindowEquiv` at `u` and `i` returns `u.1 (m + i)`. -/
@[simp, grind =]
theorem toWindowEquiv_apply (d : ℕ) (c : Fin (d + 1) → ℤ → K)
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) (m : ℤ)
    (u : homSolSpace d c) (i : Fin d) :
    toWindowEquiv d c hc0 hcd m u i = u.val (m + i) := rfl

/-- The sequence underlying `(toWindowEquiv d c hc0 hcd m).symm init` is
`solveFrom d c 0 m init`. -/
@[simp, grind =]
theorem toWindowEquiv_symm_apply_coe (d : ℕ) (c : Fin (d + 1) → ℤ → K)
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) (m : ℤ)
    (init : Fin d → K) :
    ((toWindowEquiv d c hc0 hcd m).symm init : ℤ → K) = solveFrom d c 0 m init := rfl

/-- When `c 0` and `c (Fin.last d)` are everywhere nonzero, the homogeneous solution space
`homSolSpace d c` is finite-dimensional over `K`. -/
theorem homSolSpace_finite (d : ℕ) (c : Fin (d + 1) → ℤ → K)
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) :
    Module.Finite K (homSolSpace d c) :=
  Module.Finite.equiv (toWindowEquiv d c hc0 hcd 0).symm

/-- When `c 0` and `c (Fin.last d)` are everywhere nonzero, the dimension of `homSolSpace d c`
over `K` equals `d`. -/
theorem homSolSpace_finrank (d : ℕ) (c : Fin (d + 1) → ℤ → K)
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) :
    Module.finrank K (homSolSpace d c) = d := by
  rw [(toWindowEquiv d c hc0 hcd 0).finrank_eq, Module.finrank_fin_fun]

/-- A `d`-tuple of homogeneous solutions `F : Fin d → (ℤ → K)` is linearly independent over `K`
if and only if its window vectors `fun j (i : Fin d) ↦ F j (m + i)` are linearly independent in
`Fin d → K`. -/
theorem linearIndependent_window_iff {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) (m : ℤ)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) :
    LinearIndependent K (fun j (i : Fin d) ↦ F j (m + i)) ↔ LinearIndependent K F := by
  let u : Fin d → homSolSpace d c := fun j ↦ ⟨F j, (mem_homSolSpace_iff d c (F j)).mpr (hF j)⟩
  have h1 : LinearIndependent K (⇑(toWindowEquiv d c hc0 hcd m).toLinearMap ∘ u) ↔
      LinearIndependent K u :=
    (toWindowEquiv d c hc0 hcd m).toLinearMap.linearIndependent_iff_of_injOn
      ((toWindowEquiv d c hc0 hcd m).injective.injOn)
  have h2 : LinearIndependent K (⇑(homSolSpace d c).subtype ∘ u) ↔ LinearIndependent K u :=
    (homSolSpace d c).subtype.linearIndependent_iff_of_injOn
      ((homSolSpace d c).injective_subtype.injOn)
  exact h1.trans h2.symm

/-- Every `d` linearly independent homogeneous solutions `F : Fin d → (ℤ → K)` uniquely span every
homogeneous solution `g`. -/
theorem existsUnique_linearCombination_of_linearIndependent {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    {g : ℤ → K} (hg : IsHomSol d c g) :
    ∃! β : Fin d → K, ∀ n, g n = ∑ j, β j * F j n := by
  have hfin : Module.Finite K (homSolSpace d c) := homSolSpace_finite d c hc0 hcd
  let u : Fin d → homSolSpace d c := fun j ↦ ⟨F j, (mem_homSolSpace_iff d c (F j)).mpr (hF j)⟩
  have hu_li : LinearIndependent K u :=
    ((homSolSpace d c).subtype.linearIndependent_iff_of_injOn
      (homSolSpace d c).injective_subtype.injOn (v := u)).mp hli
  have hcard : Fintype.card (Fin d) = Module.finrank K (homSolSpace d c) :=
    (Fintype.card_fin d).trans (homSolSpace_finrank d c hc0 hcd).symm
  let B : Module.Basis (Fin d) K (homSolSpace d c) :=
    basisOfLinearIndependentOfCardEqFinrank' u hu_li hcard
  let ug : homSolSpace d c := ⟨g, (mem_homSolSpace_iff d c g).mpr hg⟩
  have hrepr : ∀ n, g n = ∑ j : Fin d, B.repr ug j * F j n := fun n ↦ by
    have hsum := congrArg (fun v : homSolSpace d c ↦ ((homSolSpace d c).subtype v) n)
      (B.sum_repr ug)
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Submodule.coe_subtype, B, coe_basisOfLinearIndependentOfCardEqFinrank'] at hsum
    exact hsum.symm
  refine ⟨B.repr ug, hrepr, fun β hβ ↦ ?_⟩
  have hlin : ∑ j : Fin d, (β j - B.repr ug j) • F j = 0 := by
    ext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      Pi.zero_apply]
    rw [← hβ n, ← hrepr n, sub_self]
  ext j
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (fun j ↦ β j - B.repr ug j) hlin j)

/-- The `i`-th canonical basis solution (`i : Fin d`) of the homogeneous difference equation,
determined by the initial window `Pi.single i 1` at `0, 1, ..., d - 1`. -/
@[expose]
def canonBasis (d : ℕ) (c : Fin (d + 1) → ℤ → K) (i : Fin d) : ℤ → K :=
  solveFrom d c 0 0 (Pi.single i 1)

/-- Definitional unfolding of `LinearDifference.canonBasis`. -/
theorem canonBasis_def (d : ℕ) (c : Fin (d + 1) → ℤ → K) (i : Fin d) :
    canonBasis d c i = solveFrom d c 0 0 (Pi.single i 1) := rfl

/-- Each canonical basis sequence `canonBasis d c i` is a homogeneous solution when `c 0` and
`c (Fin.last d)` are everywhere nonzero. -/
theorem isHomSol_canonBasis {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) (i : Fin d) :
    IsHomSol d c (canonBasis d c i) :=
  isInhomSol_solveFrom hc0 hcd 0 (Pi.single i 1)

/-- On the initial window `0, ..., d - 1`, `canonBasis d c i (j : ℤ)` equals `1` if `j = i` and `0`
otherwise. -/
theorem canonBasis_apply_fin (d : ℕ) (c : Fin (d + 1) → ℤ → K) (i j : Fin d) :
    canonBasis d c i (j : ℤ) = if j = i then 1 else 0 := by
  have h := solveFrom_eq_init d c 0 0 (Pi.single i (1 : K)) j
  rw [zero_add] at h
  rw [canonBasis_def, h, Pi.single_apply]

/-- The canonical basis family `canonBasis d c : Fin d → (ℤ → K)` is linearly independent over `K`
when `c 0` and `c (Fin.last d)` are everywhere nonzero. -/
theorem linearIndependent_canonBasis {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) :
    LinearIndependent K (canonBasis d c) := by
  rw [← linearIndependent_window_iff hc0 hcd 0 (isHomSol_canonBasis hc0 hcd)]
  refine Fintype.linearIndependent_iff.mpr fun α hα i ↦ ?_
  have hi := congrFun hα i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zero_add, canonBasis_apply_fin,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Pi.zero_apply] at hi
  exact hi

/-- The complementary homogeneous solution with initial values `α : Fin d → K` on `0, ..., d - 1`,
formed as the linear combination `∑ i, α i * canonBasis d c i n`. -/
@[expose]
def complementarySol (d : ℕ) (c : Fin (d + 1) → ℤ → K) (α : Fin d → K) (n : ℤ) : K :=
  ∑ i : Fin d, α i * canonBasis d c i n

/-- Function-level unfolding of `LinearDifference.complementarySol`. -/
theorem complementarySol_def (d : ℕ) (c : Fin (d + 1) → ℤ → K) (α : Fin d → K) :
    complementarySol d c α = fun n ↦ ∑ i : Fin d, α i * canonBasis d c i n := rfl

/-- Pointwise evaluation formula for `LinearDifference.complementarySol`. -/
@[simp, grind =]
theorem complementarySol_apply (d : ℕ) (c : Fin (d + 1) → ℤ → K) (α : Fin d → K) (n : ℤ) :
    complementarySol d c α n = ∑ i : Fin d, α i * canonBasis d c i n := rfl

/-- Every complementary solution `complementarySol d c α` is a homogeneous solution when `c 0` and
`c (Fin.last d)` are everywhere nonzero. -/
theorem isHomSol_complementarySol {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) (α : Fin d → K) :
    IsHomSol d c (complementarySol d c α) := by
  have heq : complementarySol d c α = ∑ i : Fin d, α i • canonBasis d c i := by
    ext n; simp [complementarySol_apply]
  rw [heq]
  exact IsHomSol.sum fun i _ ↦ (isHomSol_canonBasis hc0 hcd i).smul (α i)

/-- On the initial window `0, ..., d - 1`, `complementarySol d c α (i : ℤ)` equals `α i`. -/
theorem complementarySol_apply_fin (d : ℕ) (c : Fin (d + 1) → ℤ → K) (α : Fin d → K) (i : Fin d) :
    complementarySol d c α (i : ℤ) = α i := by
  simp [complementarySol_apply, canonBasis_apply_fin]

/-- **General inhomogeneous decomposition**: every solution `f` of `evalOp d c f = r` matching
`α : Fin d → K` on `0, ..., d - 1` decomposes as `complementarySol d c α + solveFrom d c r 0 0`. -/
theorem eq_complementarySol_add_particular {d : ℕ} {c : Fin (d + 1) → ℤ → K} {r f : ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    (hf : IsInhomSol d c r f) {α : Fin d → K} (hinit : ∀ i : Fin d, f (i : ℤ) = α i) :
    f = fun n ↦ complementarySol d c α n + solveFrom d c r 0 0 n := by
  have hg : IsInhomSol d c r (complementarySol d c α + solveFrom d c r 0 0) := by
    rw [add_comm]
    exact (isInhomSol_solveFrom hc0 hcd 0 0).add_hom (isHomSol_complementarySol hc0 hcd α)
  have hmatch : ∀ i : Fin d,
      f (0 + i) = (complementarySol d c α + solveFrom d c r 0 0) (0 + i) := by
    intro i
    rw [zero_add, hinit i, Pi.add_apply, complementarySol_apply_fin]
    have h0 := solveFrom_eq_init d c r 0 0 i
    rw [zero_add] at h0
    rw [h0, Pi.zero_apply, add_zero]
  exact eq_of_isInhomSol_eqOn hc0 hcd hf hg 0 hmatch

end Field

section ConstCoeffs

section CommRing

variable {K : Type*} [CommRing K]

/-- Embedding of constant-coefficient recurrence coefficients `a : Fin d → K` (in the convention of
`LinearRecurrence`, where $u(n + d) = \sum_{i < d} a_i u(n + i)$) into two-sided difference
coefficients `Fin (d + 1) → ℤ → K`, mapping `0 ↦ 1` and `k.succ ↦ -a (Fin.rev k)`. -/
@[expose]
def constCoeffs (d : ℕ) (a : Fin d → K) : Fin (d + 1) → ℤ → K :=
  Fin.cases (fun _ ↦ 1) (fun k _ ↦ -a (Fin.rev k))

/-- Definitional unfolding of `LinearDifference.constCoeffs`. -/
theorem constCoeffs_def (d : ℕ) (a : Fin d → K) :
    constCoeffs d a = Fin.cases (fun _ ↦ 1) (fun k _ ↦ -a (Fin.rev k)) := rfl

/-- The leading coefficient `constCoeffs d a 0 n` is identically `1`. -/
@[simp, grind =]
theorem constCoeffs_zero (d : ℕ) (a : Fin d → K) (n : ℤ) : constCoeffs d a 0 n = 1 := rfl

/-- For `k : Fin d`, the shifted coefficient `constCoeffs d a k.succ n` is `-a (Fin.rev k)`. -/
@[simp, grind =]
theorem constCoeffs_succ (d : ℕ) (a : Fin d → K) (k : Fin d) (n : ℤ) :
    constCoeffs d a k.succ n = -a (Fin.rev k) := rfl

/-- When `0 < d`, the trailing coefficient `constCoeffs d a (Fin.last d) n` is `-a ⟨0, hd⟩`. -/
theorem constCoeffs_last {d : ℕ} (hd : 0 < d) (a : Fin d → K) (n : ℤ) :
    constCoeffs d a (Fin.last d) n = -a ⟨0, hd⟩ := by
  have hlast : Fin.last d = Fin.succ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ := by
    ext; simp [Nat.sub_add_cancel hd]
  rw [hlast, constCoeffs_succ]
  congr 2; ext; simp [Fin.rev]; omega

/-- Over a nontrivial commutative ring, the leading coefficient `constCoeffs d a 0 n` is
nonzero for every `n : ℤ`. -/
theorem constCoeffs_zero_ne_zero [Nontrivial K] (d : ℕ) (a : Fin d → K) (n : ℤ) :
    constCoeffs d a 0 n ≠ 0 := by simp

/-- When `0 < d` and `a ⟨0, hd⟩ ≠ 0`, the trailing coefficient `constCoeffs d a (Fin.last d) n`
is nonzero for every `n : ℤ`. -/
theorem constCoeffs_last_ne_zero {d : ℕ} (hd : 0 < d) {a : Fin d → K}
    (ha0 : a ⟨0, hd⟩ ≠ 0) (n : ℤ) : constCoeffs d a (Fin.last d) n ≠ 0 := by
  rw [constCoeffs_last hd]; exact neg_ne_zero.mpr ha0

/-- Translation invariance of constant-coefficient homogeneous difference equations: shifting any
solution of `constCoeffs d a` by `j : ℤ` gives another solution. -/
theorem IsHomSol.shift_constCoeffs {d : ℕ} {a : Fin d → K} {f : ℤ → K}
    (hf : IsHomSol d (constCoeffs d a) f) (j : ℤ) :
    IsHomSol d (constCoeffs d a) (fun n ↦ f (n + j)) := by
  intro n
  have h := hf (n + j)
  rw [evalOp_apply] at h ⊢
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h
  have hc : constCoeffs d a k n = constCoeffs d a k (n + j) := by
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩ <;> rfl
  rw [hc, add_sub_right_comm]

end CommRing

section Field

variable {K : Type*} [Field K]

private lemma solveForward_constCoeffs_eq_mkSol (E : LinearRecurrence K) (init : Fin E.order → K)
    (n : ℕ) :
    solveForward E.order (constCoeffs E.order E.coeffs) 0 0 init n = E.mkSol init n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  rw [solveForward, LinearRecurrence.mkSol]
  dsimp only
  split_ifs with hn
  · rfl
  · simp only [zero_add, constCoeffs_zero, inv_one, one_mul, Pi.zero_apply, zero_sub,
      constCoeffs_succ, neg_mul, Finset.sum_neg_distrib, neg_neg]
    refine (Equiv.sum_comp Fin.revPerm (fun k : Fin E.order ↦
      E.coeffs (Fin.rev k) *
        solveForward E.order (constCoeffs E.order E.coeffs) 0 0 init (n - (k.val + 1)))).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hrev : Fin.rev (Fin.rev k) = k := Fin.rev_rev k
    have hlt : k.val < E.order := k.isLt
    have hle : E.order ≤ n := Nat.le_of_not_lt hn
    have hval : n - ((Fin.rev k).val + 1) = n - E.order + k.val := by
      simp only [Fin.val_rev]
      omega
    rw [Fin.revPerm_apply, hrev, hval, ih (n - E.order + k.val) (by omega)]

/-- On nonnegative integer indices `(n : ℤ)`, the canonical two-sided basis solution
`canonBasis E.order (constCoeffs E.order E.coeffs) i` agrees with `E.mkSol (Pi.single i 1) n`. -/
theorem canonBasis_constCoeffs_natCast (E : LinearRecurrence K) (i : Fin E.order) (n : ℕ) :
    canonBasis E.order (constCoeffs E.order E.coeffs) i (n : ℤ) = E.mkSol (Pi.single i 1) n := by
  have h := solveFrom_add_nat E.order (constCoeffs E.order E.coeffs) 0 0 (Pi.single i 1) n
  rw [zero_add] at h
  rw [canonBasis_def, h]
  exact solveForward_constCoeffs_eq_mkSol E (Pi.single i 1) n

end Field

end ConstCoeffs

section Witnesses

/-- Intended-domain witness for constant-coefficient two-sided equations: the Fibonacci recurrence
satisfies both nonvanishing boundary conditions and its `0`-th canonical basis sequence agrees
with `LinearRecurrence.mkSol` on `ℕ`. -/
theorem constCoeffs_fibonacci_witness :
    let E : LinearRecurrence ℚ := ⟨2, ![1, 1]⟩
    (∀ n, constCoeffs E.order E.coeffs 0 n ≠ 0) ∧
      (∀ n, constCoeffs E.order E.coeffs (Fin.last E.order) n ≠ 0) ∧
      ∀ n : ℕ, canonBasis E.order (constCoeffs E.order E.coeffs) 0 (n : ℤ) =
        E.mkSol (Pi.single 0 1) n := by
  let E : LinearRecurrence ℚ := ⟨2, ![1, 1]⟩
  refine ⟨constCoeffs_zero_ne_zero 2 E.coeffs,
    constCoeffs_last_ne_zero Nat.zero_lt_two (by simp),
    canonBasis_constCoeffs_natCast E 0⟩

/-- Variable-coefficient second-order difference coefficients over `ℚ` given by
`c₀(n) = 1`, `c₁(n) = 0`, and `c₂(n) = -(n^2 + 1)`, corresponding to
$f(n) - (n^2 + 1) f(n - 2) = 0$. -/
@[expose]
def quadVarCoeffs : Fin 3 → ℤ → ℚ :=
  ![fun _ ↦ 1, fun _ ↦ 0, fun n ↦ -((n : ℚ) ^ 2 + 1)]

/-- Definitional unfolding of `LinearDifference.quadVarCoeffs`. -/
theorem quadVarCoeffs_def :
    quadVarCoeffs = ![fun _ : ℤ ↦ (1 : ℚ), fun _ : ℤ ↦ 0, fun n : ℤ ↦ -((n : ℚ) ^ 2 + 1)] := rfl

@[simp, grind =]
theorem quadVarCoeffs_zero (n : ℤ) : quadVarCoeffs 0 n = 1 := rfl

@[simp, grind =]
theorem quadVarCoeffs_one (n : ℤ) : quadVarCoeffs 1 n = 0 := rfl

@[simp, grind =]
theorem quadVarCoeffs_two (n : ℤ) : quadVarCoeffs 2 n = -((n : ℚ) ^ 2 + 1) := rfl

/-- The leading coefficient `quadVarCoeffs 0 n = 1` never vanishes on `ℤ`. -/
theorem quadVarCoeffs_zero_ne_zero (n : ℤ) : quadVarCoeffs 0 n ≠ 0 := by simp

/-- The trailing coefficient `quadVarCoeffs (Fin.last 2) n = -(n^2 + 1)` never vanishes on `ℤ`. -/
theorem quadVarCoeffs_last_ne_zero (n : ℤ) : quadVarCoeffs (Fin.last 2) n ≠ 0 := by
  change quadVarCoeffs 2 n ≠ 0
  rw [quadVarCoeffs_two]
  exact neg_ne_zero.mpr (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg (n : ℚ)) zero_lt_one))

/-- The homogeneous solution space of `quadVarCoeffs` over `ℚ` has dimension `2`. -/
theorem homSolSpace_finrank_quadVarCoeffs :
    Module.finrank ℚ (homSolSpace 2 quadVarCoeffs) = 2 :=
  homSolSpace_finrank 2 quadVarCoeffs quadVarCoeffs_zero_ne_zero quadVarCoeffs_last_ne_zero

/-- The canonical basis of `quadVarCoeffs` is linearly independent over `ℚ`. -/
theorem linearIndependent_canonBasis_quadVarCoeffs :
    LinearIndependent ℚ (canonBasis 2 quadVarCoeffs) :=
  linearIndependent_canonBasis quadVarCoeffs_zero_ne_zero quadVarCoeffs_last_ne_zero

/-- Negative witness: the constant sequence `1` does not solve `quadVarCoeffs` (failing at
`n = 1`). -/
theorem not_isHomSol_quadVarCoeffs_const_one :
    ¬ IsHomSol 2 quadVarCoeffs (fun _ ↦ 1) := by
  intro h
  have h1 := h 1
  rw [evalOp_apply, Fin.sum_univ_three] at h1
  simp only [Fin.isValue, quadVarCoeffs_zero, mul_one, quadVarCoeffs_one, quadVarCoeffs_two,
    Int.cast_one, one_pow, add_zero] at h1
  have hcast : (1 : ℚ) + -((1 : ℚ) + 1) = -1 := by
    exact_mod_cast (rfl : (1 : ℤ) + -(1 + 1) = -1)
  rw [hcast] at h1
  exact neg_ne_zero.mpr one_ne_zero h1

/-- Sharpness witness for translation invariance: shifting the canonical basis solution
`canonBasis 2 quadVarCoeffs 0` by `1` fails `IsHomSol 2 quadVarCoeffs`. -/
theorem not_isHomSol_quadVarCoeffs_shift_canonBasis :
    ¬ IsHomSol 2 quadVarCoeffs (fun n ↦ canonBasis 2 quadVarCoeffs 0 (n + 1)) := by
  set B₀ : ℤ → ℚ := canonBasis 2 quadVarCoeffs 0
  have hsol : IsHomSol 2 quadVarCoeffs B₀ :=
    isHomSol_canonBasis quadVarCoeffs_zero_ne_zero quadVarCoeffs_last_ne_zero 0
  have hb0 : B₀ 0 = 1 := by simpa [B₀] using canonBasis_apply_fin 2 quadVarCoeffs 0 0
  have hb2 := hsol 2
  rw [evalOp_apply, Fin.sum_univ_three] at hb2
  simp only [Fin.isValue, Fin.val_zero, CharP.cast_eq_zero, sub_zero, quadVarCoeffs_zero, one_mul,
    Fin.val_one, Nat.cast_one, quadVarCoeffs_one, zero_mul, add_zero, Fin.val_two, Nat.cast_ofNat,
    sub_self, quadVarCoeffs_two, Int.cast_ofNat, hb0, mul_one] at hb2
  intro hshift
  have hs1 := hshift 1
  rw [evalOp_apply, Fin.sum_univ_three] at hs1
  have hidx0 : (1 : ℤ) - ((0 : Fin 3) : ℤ) + 1 = 2 := rfl
  have hidx1 : (1 : ℤ) - ((1 : Fin 3) : ℤ) + 1 = 1 := rfl
  have hidx2 : (1 : ℤ) - ((2 : Fin 3) : ℤ) + 1 = 0 := rfl
  rw [hidx0, hidx1, hidx2] at hs1
  simp only [Fin.isValue, quadVarCoeffs_zero, one_mul, quadVarCoeffs_one, zero_mul, add_zero,
    quadVarCoeffs_two, Int.cast_one, one_pow, hb0, mul_one] at hs1
  have heq : ((2 : ℚ) ^ 2 + 1) = (1 : ℚ) + 1 :=
    (add_neg_eq_zero.mp hb2).symm.trans (add_neg_eq_zero.mp hs1)
  have heqZ : ((2 : ℤ) ^ 2 + 1) = 1 + 1 := by exact_mod_cast heq
  omega

end Witnesses

end LinearDifference
