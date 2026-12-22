module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.Ergodicity
public import PaperLib.Probability.CentralLimitTheorem.PsiMixingBlocking

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Exponential $\psi$-Mixing of Generalised Continued-Fraction Digits

This module establishes full multiplicative $\psi$-mixing (`ProbabilityTheory.IsPsiMixing`) of the
generalised continued-fraction partial-quotient digit process
`j x ↦ (genGaussDigit N ((genGaussMap N)^[j] x)).toNat` under the invariant Borel probability
measure `genGaussMeasure N` for every integer scale `1 ≤ N`, with explicit geometric rate
`(16 / genKuzminRate N) * genKuzminRate N ^ r`, without any `Irrational` or `ℚ` machinery:

1. **Generalised continuants (`genDen`, `genDenPrev`, `genNum`, `genNumPrev`)**: `ℕ`-valued
   continuants satisfying `u_{n+1} = a (n+1) * u_n + N * u_{n-1}`, shift laws under
   `j ↦ a (j + 1)`, Cassini's identity `p_{n-1} * q_n - p_n * q_{n-1} = (-N)^n`, and bounds for
   `N ≤ a j`.
2. **Möbius cylinder maps and open cylinders (`genCylinderMap`, `genCylinder`)**: parametrization of
   the `n`-th open cylinder as `genCylinderMap N a n '' Ioo 0 1`, step law along
   `genGaussBranch N (a 1)`, exact open-interval formula and Lebesgue measure
   `N^n / (q_n * (q_n + q_{n-1}))`, derivative `(-N)^n / (q_n + t * q_{n-1})^2`, and direct
   dynamical inversion on `(0, 1)`.
3. **Uniform `8`-Lipschitz cylinder Jacobian (`genCylinderJacobian`)**: factorization `f₁ * f₂`
   showing `LipschitzOnWith 8 (genCylinderJacobian N a n) (Icc 0 1)` for `1 ≤ N`, `1 ≤ n`, and
   `N ≤ a j`, yielding cylinder $\psi$-mixing with constant `16 * genKuzminRate N ^ k` via the
   uniform density lower bound `1 / 2 ≤ genGaussDensity N y` on `[0, 1]`.
4. **Finite-horizon $\sigma$-algebra mixing and `IsPsiMixing`**: matching digit atoms
   `genDigitAtom N n w` to `genCylinder` outside the `genGaussMeasure N`-null set
   `(Ioo 0 1)ᶜ ∪ ⋃ j ∈ Finset.range (n + 1), (genGaussMap N)^[j] ⁻¹' {0}`, extending the mixing
   bound to `genDigitSigmaAlgebra N n`, deducing `GenContFract.isPsiMixing_genGaussDigit` for all
   `1 ≤ N`, and exhibiting a concrete witness at `N = 2` (`genKuzminRate 2 < 1 / 2`).

## Main declarations

- `GenContFract.genDen`, `GenContFract.genDenPrev`, `GenContFract.genNum`,
  `GenContFract.genNumPrev`, `GenContFract.genNumPrev_mul_genDen_sub_int`: `ℕ`-valued generalised
  continuants and Cassini's identity.
- `GenContFract.genCylinderMap`, `GenContFract.genCylinder`,
  `GenContFract.genCylinderMap_succ`, `GenContFract.volume_real_genCylinder`,
  `GenContFract.iterate_genGaussMap_genCylinderMap`,
  `GenContFract.toNat_genGaussDigit_iterate_genGaussMap_genCylinderMap`: Möbius cylinder
  parametrization, measure, and dynamical digit inversion on `(0, 1)`.
- `GenContFract.genCylinderJacobian`, `GenContFract.lipschitzOnWith_genCylinderJacobian`,
  `GenContFract.one_half_le_genGaussDensity`,
  `GenContFract.abs_genGaussMeasure_real_genCylinder_inter_preimage_sub_le`: uniform
  `8`-Lipschitz cylinder Jacobian and exponential $\psi$-mixing for generalised cylinders.
- `GenContFract.genDigitSigmaAlgebra`, `GenContFract.genDigitAtom`,
  `GenContFract.abs_genGaussMeasure_real_genDigitSigmaAlgebra_inter_preimage_sub_le`,
  `GenContFract.isPsiMixing_genGaussDigit`, `GenContFract.isPsiMixing_gaussDigit`,
  `GenContFract.genGaussDigit_psiMixing_two_witness`: finite-horizon mixing, full
  `ProbabilityTheory.IsPsiMixing` theorem for `1 ≤ N`, classical `N = 1` specialization, and
  concrete `N = 2` witness.

## References

* Andreas Rusu, Gabriela Ileana Sebe, Dan Lascu, *Limit Theorems for $θ$-expansions and the
  Failure of the Strong Law*, arXiv:2601.13296 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GenContFract

/-! ### 1. Generalised Continuants and Cassini Identity -/

section Continuants

/-- Generalised denominator continuant `q_n(N; a)` defined by `q_0 = 1`, `q_1 = a 1`, and
`q_{k+2} = a (k + 2) * q_{k+1} + N * q_k`. -/
def genDen (N : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a 1
  | k + 2 => a (k + 2) * genDen N a (k + 1) + N * genDen N a k

/-- Definitional unfolding of `GenContFract.genDen`. -/
theorem genDen_def (N : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    genDen N a n = match n with
      | 0 => 1 | 1 => a 1 | k + 2 => a (k + 2) * genDen N a (k + 1) + N * genDen N a k := by
  rcases n with _ | _ | k <;> rfl

@[simp, grind =] theorem genDen_zero (N : ℕ) (a : ℕ → ℕ) : genDen N a 0 = 1 := rfl

@[simp, grind =] theorem genDen_one (N : ℕ) (a : ℕ → ℕ) : genDen N a 1 = a 1 := rfl

@[simp, grind =] theorem genDen_add_two (N : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    genDen N a (k + 2) = a (k + 2) * genDen N a (k + 1) + N * genDen N a k := rfl

/-- `0`-safe predecessor denominator continuant `q_{n-1}(N; a)` with `q_{-1} = 0`. -/
def genDenPrev (N : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => genDen N a k

/-- Definitional unfolding of `GenContFract.genDenPrev`. -/
theorem genDenPrev_def (N : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    genDenPrev N a n = match n with | 0 => 0 | k + 1 => genDen N a k := by cases n <;> rfl

@[simp, grind =] theorem genDenPrev_zero (N : ℕ) (a : ℕ → ℕ) : genDenPrev N a 0 = 0 := rfl

@[grind =] theorem genDenPrev_one (N : ℕ) (a : ℕ → ℕ) : genDenPrev N a 1 = 1 := rfl

@[simp, grind =] theorem genDenPrev_succ (N : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    genDenPrev N a (k + 1) = genDen N a k := rfl

/-- Generalised numerator continuant `p_n(N; a)` defined by `p_0 = 0`, `p_1 = N`, and
`p_{k+2} = a (k + 2) * p_{k+1} + N * p_k`. -/
def genNum (N : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => N
  | k + 2 => a (k + 2) * genNum N a (k + 1) + N * genNum N a k

/-- Definitional unfolding of `GenContFract.genNum`. -/
theorem genNum_def (N : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    genNum N a n = match n with
      | 0 => 0 | 1 => N | k + 2 => a (k + 2) * genNum N a (k + 1) + N * genNum N a k := by
  rcases n with _ | _ | k <;> rfl

@[simp, grind =] theorem genNum_zero (N : ℕ) (a : ℕ → ℕ) : genNum N a 0 = 0 := rfl

@[simp, grind =] theorem genNum_one (N : ℕ) (a : ℕ → ℕ) : genNum N a 1 = N := rfl

@[simp, grind =] theorem genNum_add_two (N : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    genNum N a (k + 2) = a (k + 2) * genNum N a (k + 1) + N * genNum N a k := rfl

/-- `0`-safe predecessor numerator continuant `p_{n-1}(N; a)` with `p_{-1} = 1`. -/
def genNumPrev (N : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => genNum N a k

/-- Definitional unfolding of `GenContFract.genNumPrev`. -/
theorem genNumPrev_def (N : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    genNumPrev N a n = match n with | 0 => 1 | k + 1 => genNum N a k := by cases n <;> rfl

@[simp, grind =] theorem genNumPrev_zero (N : ℕ) (a : ℕ → ℕ) : genNumPrev N a 0 = 1 := rfl

@[grind =] theorem genNumPrev_one (N : ℕ) (a : ℕ → ℕ) : genNumPrev N a 1 = 0 := rfl

@[simp, grind =] theorem genNumPrev_succ (N : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    genNumPrev N a (k + 1) = genNum N a k := rfl

/-- Uniform one-step recurrence for `genDen`: `q_{n+1} = a (n+1) * q_n + N * q_{n-1}`. -/
theorem genDen_succ_eq_mul_add_prev (N : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    genDen N a (n + 1) = a (n + 1) * genDen N a n + N * genDenPrev N a n := by
  cases n with | zero => simp | succ k => rfl

/-- Uniform one-step recurrence for `genNum`: `p_{n+1} = a (n+1) * p_n + N * p_{n-1}`. -/
theorem genNum_succ_eq_mul_add_prev (N : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    genNum N a (n + 1) = a (n + 1) * genNum N a n + N * genNumPrev N a n := by
  cases n with | zero => simp | succ k => rfl

/-- Shift identity `genNum N a (n + 1) = N * genDen N (fun j ↦ a (j + 1)) n`. -/
theorem genNum_succ_eq_mul_genDen_shift (N : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    genNum N a (n + 1) = N * genDen N (fun j ↦ a (j + 1)) n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp; ring
    · have h1 := ih (k + 1) (by omega); have h0 := ih k (by omega)
      conv_lhs => rw [genNum_add_two]
      rw [h1, h0]; conv_rhs => rw [genDen_add_two]
      ring

/-- Shift identity
`genDen N a (n + 1) = genNum N (fun j ↦ a (j + 1)) n + a 1 * genDen N (fun j ↦ a (j + 1)) n`. -/
theorem genDen_succ_eq_genNum_add_mul_genDen_shift (N : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    genDen N a (n + 1) =
      genNum N (fun j ↦ a (j + 1)) n + a 1 * genDen N (fun j ↦ a (j + 1)) n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp; ring
    · have h1 := ih (k + 1) (by omega); have h0 := ih k (by omega)
      conv_lhs => rw [genDen_add_two]
      rw [h1, h0]; conv_rhs => rw [genNum_add_two, genDen_add_two]
      ring

/-- Shift identity `genNumPrev N a (n + 1) = N * genDenPrev N (fun j ↦ a (j + 1)) n`. -/
theorem genNumPrev_succ_eq_mul_genDenPrev_shift (N : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    genNumPrev N a (n + 1) = N * genDenPrev N (fun j ↦ a (j + 1)) n := by
  cases n with | zero => simp | succ k => exact genNum_succ_eq_mul_genDen_shift N a k

/-- Shift identity for predecessor denominators. -/
theorem genDenPrev_succ_eq_genNumPrev_add_mul_genDenPrev_shift (N : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    genDenPrev N a (n + 1) =
      genNumPrev N (fun j ↦ a (j + 1)) n + a 1 * genDenPrev N (fun j ↦ a (j + 1)) n := by
  cases n with | zero => simp | succ k => exact genDen_succ_eq_genNum_add_mul_genDen_shift N a k

/-- **Generalised Cassini identity**: `p_{n-1} * q_n - p_n * q_{n-1} = (-N)^n`. -/
theorem genNumPrev_mul_genDen_sub_int (N : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    (genNumPrev N a n : ℤ) * (genDen N a n : ℤ) -
        (genNum N a n : ℤ) * (genDenPrev N a n : ℤ) = (-(N : ℤ)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genNumPrev_succ, genDenPrev_succ, genDen_succ_eq_mul_add_prev,
      genNum_succ_eq_mul_add_prev, pow_succ']
    push_cast; linear_combination -(N : ℤ) * ih

private lemma cassini_real (N : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    (genNumPrev N a n : ℝ) * (genDen N a n : ℝ) -
      (genNum N a n : ℝ) * (genDenPrev N a n : ℝ) = (-(N : ℝ)) ^ n := by
  exact_mod_cast genNumPrev_mul_genDen_sub_int N a n

/-- Strict positivity `0 < genDen N a n` whenever `1 ≤ N` and `N ≤ a j` for `1 ≤ j ≤ n`. -/
theorem genDen_pos {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) : 0 < genDen N a n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · have ha1 : N ≤ a 1 := ha 1 le_rfl le_rfl; rw [Nat.zero_add, genDen_one]; omega
    · have hk1 := ih (k + 1) (by omega) fun j h1 h2 ↦ ha j h1 (by omega)
      have ha2 : 1 ≤ a (k + 2) := hN.trans (ha (k + 2) (by omega) le_rfl)
      rw [genDen_add_two]; exact Nat.add_pos_left (Nat.mul_pos ha2 hk1) _

/-- Strict positivity `0 < genNum N a n` for `1 ≤ N` and `1 ≤ n`. -/
theorem genNum_pos {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) : 0 < genNum N a n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [genNum_succ_eq_mul_genDen_shift]
  exact Nat.mul_pos hN (genDen_pos hN fun j h1 h2 ↦ ha (j + 1) (by omega) (by omega))

/-- Numerator-denominator domination `genNum N a n ≤ genDen N a n` for `N ≤ a j` (`1 ≤ j ≤ n`). -/
theorem genNum_le_genDen {N : ℕ} {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) : genNum N a n ≤ genDen N a n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp [ha 1 le_rfl le_rfl]
    · have hk1 := ih (k + 1) (by omega) fun j h1 h2 ↦ ha j h1 (by omega)
      have hk := ih k (by omega) fun j h1 h2 ↦ ha j h1 (by omega)
      rw [genNum_add_two, genDen_add_two]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hk1) (Nat.mul_le_mul_left _ hk)

/-- Scaled predecessor denominator bound `N * genDenPrev N a n ≤ genDen N a n` for `N ≤ a j`. -/
theorem mul_genDenPrev_le_genDen {N : ℕ} {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) : N * genDenPrev N a n ≤ genDen N a n := by
  rcases n with _ | _ | k
  · simp
  · simp [ha 1 le_rfl le_rfl]
  · rw [genDenPrev_succ, genDen_add_two]
    exact le_trans (Nat.mul_le_mul_right _ (ha (k + 2) (by omega) le_rfl)) (Nat.le_add_right _ _)

/-- Predecessor denominator bound `genDenPrev N a n ≤ genDen N a n` for `1 ≤ N` and `N ≤ a j`. -/
theorem genDenPrev_le_genDen {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) : genDenPrev N a n ≤ genDen N a n :=
  (Nat.le_mul_of_pos_left _ hN).trans (mul_genDenPrev_le_genDen ha)

/-- For `1 ≤ n`, `genNumPrev N a n ≤ genDenPrev N a n`. -/
theorem genNumPrev_le_genDenPrev {N : ℕ} {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) : genNumPrev N a n ≤ genDenPrev N a n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [genNumPrev_succ, genDenPrev_succ] using
    genNum_le_genDen fun j h1 h2 ↦ ha j h1 (by omega)

/-- For `1 ≤ n`, `N * genNumPrev N a n ≤ genNum N a n`. -/
theorem mul_genNumPrev_le_genNum {N : ℕ} {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) : N * genNumPrev N a n ≤ genNum N a n := by
  rcases n with _ | _ | k
  · omega
  · simp
  · rw [genNumPrev_succ, genNum_add_two]
    exact le_trans (Nat.mul_le_mul_right _ (ha (k + 2) (by omega) le_rfl)) (Nat.le_add_right _ _)

end Continuants

/-! ### 2. Möbius Cylinder Maps, Open Cylinders, and Dynamical Inversion -/

section Cylinders

/-- Möbius cylinder parametrization `(p_n + t * p_{n-1}) / (q_n + t * q_{n-1})` at scale `N`. -/
noncomputable def genCylinderMap (N : ℕ) (a : ℕ → ℕ) (n : ℕ) (t : ℝ) : ℝ :=
  ((genNum N a n : ℝ) + t * (genNumPrev N a n : ℝ)) /
    ((genDen N a n : ℝ) + t * (genDenPrev N a n : ℝ))

/-- Definitional unfolding of `GenContFract.genCylinderMap`. -/
theorem genCylinderMap_def (N : ℕ) (a : ℕ → ℕ) (n : ℕ) (t : ℝ) :
    genCylinderMap N a n t =
      ((genNum N a n : ℝ) + t * (genNumPrev N a n : ℝ)) /
        ((genDen N a n : ℝ) + t * (genDenPrev N a n : ℝ)) := rfl

@[simp, grind =] theorem genCylinderMap_zero (N : ℕ) (a : ℕ → ℕ) (t : ℝ) :
    genCylinderMap N a 0 t = t := by simp [genCylinderMap_def]

/-- At depth `1`, `genCylinderMap N a 1 t = genGaussBranch N (a 1) t`. -/
theorem genCylinderMap_one (N : ℕ) (a : ℕ → ℕ) (t : ℝ) :
    genCylinderMap N a 1 t = genGaussBranch (N : ℝ) (a 1 : ℝ) t := by
  rw [genCylinderMap_def, genGaussBranch_def]; simp

/-- Value of `genCylinderMap N a n` at `t = 0`. -/
theorem genCylinderMap_at_zero (N : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    genCylinderMap N a n 0 = (genNum N a n : ℝ) / (genDen N a n : ℝ) := by
  simp [genCylinderMap_def]

/-- Value of `genCylinderMap N a n` at `t = 1`. -/
theorem genCylinderMap_at_one (N : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    genCylinderMap N a n 1 =
      ((genNum N a n : ℝ) + (genNumPrev N a n : ℝ)) /
        ((genDen N a n : ℝ) + (genDenPrev N a n : ℝ)) := by
  simp [genCylinderMap_def]

/-- Strict positivity of `(genDen N a n : ℝ) + t * (genDenPrev N a n : ℝ)` for `0 ≤ t`. -/
theorem genCylinderMap_den_pos {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) {t : ℝ} (ht : 0 ≤ t) :
    0 < (genDen N a n : ℝ) + t * (genDenPrev N a n : ℝ) :=
  add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (genDen_pos hN ha)) (mul_nonneg ht (Nat.cast_nonneg _))

/-- Head step law:
`genCylinderMap N a (n + 1) t = genGaussBranch N (a 1) (genCylinderMap N (fun j ↦ a (j + 1)) n t)`
for `t ≥ 0` and admissible shifted digits. -/
theorem genCylinderMap_succ {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a (j + 1)) {t : ℝ} (ht : 0 ≤ t) :
    genCylinderMap N a (n + 1) t =
      genGaussBranch (N : ℝ) (a 1 : ℝ) (genCylinderMap N (fun j ↦ a (j + 1)) n t) := by
  let a' : ℕ → ℕ := fun j ↦ a (j + 1)
  let D : ℝ := (genDen N a' n : ℝ) + t * (genDenPrev N a' n : ℝ)
  have hden : D ≠ 0 := (genCylinderMap_den_pos hN ha ht).ne'
  have hsum : (a 1 : ℝ) + genCylinderMap N a' n t =
      ((genDen N a (n + 1) : ℝ) + t * (genDenPrev N a (n + 1) : ℝ)) / D := by
    rw [genCylinderMap_def, ← mul_div_cancel_left₀ (a 1 : ℝ) hden, ← add_div,
      genDen_succ_eq_genNum_add_mul_genDen_shift,
      genDenPrev_succ_eq_genNumPrev_add_mul_genDenPrev_shift]
    push_cast; dsimp only [D, a']; congr 1; ring
  rw [genGaussBranch_def, hsum, div_div_eq_mul_div, genCylinderMap_def,
    genNum_succ_eq_mul_genDen_shift, genNumPrev_succ_eq_mul_genDenPrev_shift]
  push_cast; dsimp only [D, a']; congr 1; ring

/-- Exact difference formula for `genCylinderMap N a n` via Cassini's identity. -/
theorem genCylinderMap_sub {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    genCylinderMap N a n t - genCylinderMap N a n s =
      (-(N : ℝ)) ^ n * (t - s) /
        (((genDen N a n : ℝ) + t * (genDenPrev N a n : ℝ)) *
          ((genDen N a n : ℝ) + s * (genDenPrev N a n : ℝ))) := by
  rw [genCylinderMap_def, genCylinderMap_def,
    div_sub_div _ _ (genCylinderMap_den_pos hN ha ht).ne' (genCylinderMap_den_pos hN ha hs).ne']
  congr 1; linear_combination (t - s) * cassini_real N a n

/-- For even `n`, `genCylinderMap N a n` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_genCylinderMap_of_even {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) (he : Even n) :
    StrictMonoOn (genCylinderMap N a n) (Ici (0 : ℝ)) := fun s hs t ht hst ↦ by
  have hsub := genCylinderMap_sub hN ha hs ht; rw [he.neg_pow] at hsub
  have hpos := div_pos (mul_pos (pow_pos (Nat.cast_pos.mpr hN) n) (sub_pos.mpr hst))
    (mul_pos (genCylinderMap_den_pos hN ha ht) (genCylinderMap_den_pos hN ha hs))
  linarith

/-- For odd `n`, `genCylinderMap N a n` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_genCylinderMap_of_odd {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) (ho : Odd n) :
    StrictAntiOn (genCylinderMap N a n) (Ici (0 : ℝ)) := fun s hs t ht hst ↦ by
  have hsub := genCylinderMap_sub hN ha hs ht; rw [ho.neg_pow, neg_mul, neg_div] at hsub
  have hpos := div_pos (mul_pos (pow_pos (Nat.cast_pos.mpr hN) n) (sub_pos.mpr hst))
    (mul_pos (genCylinderMap_den_pos hN ha ht) (genCylinderMap_den_pos hN ha hs))
  linarith

/-- Injectivity of `genCylinderMap N a n` on `(0, 1)`. -/
theorem injOn_genCylinderMap_Ioo {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) : InjOn (genCylinderMap N a n) (Ioo (0 : ℝ) 1) := by
  rcases Nat.even_or_odd n with he | ho
  · exact (strictMonoOn_genCylinderMap_of_even hN ha he).injOn.mono fun _ hx ↦ hx.1.le
  · exact (strictAntiOn_genCylinderMap_of_odd hN ha ho).injOn.mono fun _ hx ↦ hx.1.le

/-- `genCylinderMap N a n` maps `(0, 1)` into `(0, 1)` when `1 ≤ N` and `N ≤ a j`. -/
theorem genCylinderMap_mem_Ioo {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    genCylinderMap N a n t ∈ Ioo (0 : ℝ) 1 := by
  rcases n with _ | m
  · simpa using ht
  · have hn1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hden_pos := genCylinderMap_den_pos hN ha ht.1.le
    have hnum_pos : 0 < (genNum N a (m + 1) : ℝ) + t * (genNumPrev N a (m + 1) : ℝ) :=
      add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (genNum_pos hN hn1 ha))
        (mul_nonneg ht.1.le (Nat.cast_nonneg _))
    have hpq : (genNum N a (m + 1) : ℝ) ≤ genDen N a (m + 1) :=
      Nat.cast_le.mpr (genNum_le_genDen ha)
    have hpq' : (genNumPrev N a (m + 1) : ℝ) ≤ genDenPrev N a (m + 1) :=
      Nat.cast_le.mpr (genNumPrev_le_genDenPrev hn1 ha)
    have hne : (genNum N a (m + 1) : ℝ) < genDen N a (m + 1) ∨
        (genNumPrev N a (m + 1) : ℝ) < genDenPrev N a (m + 1) := by
      by_contra hnot; push Not at hnot
      have hcas := cassini_real N a (m + 1)
      rw [le_antisymm hpq hnot.1, le_antisymm hpq' hnot.2,
        mul_comm (genDenPrev N a (m + 1) : ℝ), sub_self] at hcas
      exact (pow_ne_zero _ (neg_ne_zero.mpr (Nat.cast_pos.mpr hN).ne')) hcas.symm
    have hnum_lt : (genNum N a (m + 1) : ℝ) + t * (genNumPrev N a (m + 1) : ℝ) <
        (genDen N a (m + 1) : ℝ) + t * (genDenPrev N a (m + 1) : ℝ) := by
      rcases hne with hlt | hlt'
      · exact add_lt_add_of_lt_of_le hlt (mul_le_mul_of_nonneg_left hpq' ht.1.le)
      · exact add_lt_add_of_le_of_lt hpq (mul_lt_mul_of_pos_left hlt' ht.1)
    rw [genCylinderMap_def]
    exact ⟨div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr hnum_lt⟩

/-- Derivative of `genCylinderMap N a n` on `(0, 1)`. -/
theorem hasDerivWithinAt_genCylinderMap_Ioo {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (genCylinderMap N a n)
      ((-(N : ℝ)) ^ n / ((genDen N a n : ℝ) + x * (genDenPrev N a n : ℝ)) ^ 2) (Ioo 0 1) x := by
  have hden : (genDen N a n : ℝ) + x * (genDenPrev N a n : ℝ) ≠ 0 :=
    (genCylinderMap_den_pos hN ha hx.1.le).ne'
  have hnum_d : HasDerivAt (fun t : ℝ ↦ (genNum N a n : ℝ) + t * (genNumPrev N a n : ℝ))
      (genNumPrev N a n : ℝ) x := by
    simpa only [one_mul] using
      ((hasDerivAt_id' x).mul_const (genNumPrev N a n : ℝ)).const_add (genNum N a n : ℝ)
  have hden_d : HasDerivAt (fun t : ℝ ↦ (genDen N a n : ℝ) + t * (genDenPrev N a n : ℝ))
      (genDenPrev N a n : ℝ) x := by
    simpa only [one_mul] using
      ((hasDerivAt_id' x).mul_const (genDenPrev N a n : ℝ)).const_add (genDen N a n : ℝ)
  have hcas : (genNumPrev N a n : ℝ) * ((genDen N a n : ℝ) + x * (genDenPrev N a n : ℝ)) -
      ((genNum N a n : ℝ) + x * (genNumPrev N a n : ℝ)) * (genDenPrev N a n : ℝ) =
        (-(N : ℝ)) ^ n := by linear_combination cassini_real N a n
  rw [funext (genCylinderMap_def N a n)]
  convert (hnum_d.div hden_d hden).hasDerivWithinAt using 1
  rw [hcas]

/-- Open `n`-th generalised continued-fraction cylinder `genCylinderMap N a n '' Ioo 0 1`. -/
noncomputable def genCylinder (N : ℕ) (a : ℕ → ℕ) (n : ℕ) : Set ℝ :=
  genCylinderMap N a n '' Ioo 0 1

/-- Definitional unfolding of `GenContFract.genCylinder`. -/
theorem genCylinder_def (N : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    genCylinder N a n = genCylinderMap N a n '' Ioo 0 1 := rfl

@[simp, grind =] theorem mem_genCylinder_iff {N : ℕ} {a : ℕ → ℕ} {n : ℕ} {y : ℝ} :
    y ∈ genCylinder N a n ↔ ∃ t ∈ Ioo (0 : ℝ) 1, genCylinderMap N a n t = y := Iff.rfl

@[simp, grind =] theorem genCylinder_zero (N : ℕ) (a : ℕ → ℕ) :
    genCylinder N a 0 = Ioo 0 1 := by ext y; simp [genCylinder_def]

/-- Every admissible open cylinder `genCylinder N a n` is contained in `(0, 1)`. -/
theorem genCylinder_subset_Ioo {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) : genCylinder N a n ⊆ Ioo (0 : ℝ) 1 := by
  rintro y ⟨t, ht, rfl⟩; exact genCylinderMap_mem_Ioo hN ha ht

private lemma exists_param_Ioo_of_between {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) {y : ℝ}
    (hy : (Even n ∧ genCylinderMap N a n 0 < y ∧ y < genCylinderMap N a n 1) ∨
      (Odd n ∧ genCylinderMap N a n 1 < y ∧ y < genCylinderMap N a n 0)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, genCylinderMap N a n t = y := by
  let p : ℝ := genNum N a n; let p' : ℝ := genNumPrev N a n
  let q : ℝ := genDen N a n; let q' : ℝ := genDenPrev N a n
  have hq : 0 < q := Nat.cast_pos.mpr (genDen_pos hN ha)
  have hqsum : 0 < q + q' := add_pos_of_pos_of_nonneg hq (Nat.cast_nonneg _)
  have hcas_ne : q * p' - p * q' ≠ 0 := by
    rw [mul_comm q p', cassini_real N a n]
    exact pow_ne_zero _ (neg_ne_zero.mpr (Nat.cast_pos.mpr hN).ne')
  let t : ℝ := (y * q - p) / (p' - y * q')
  have ht_mem : t ∈ Ioo (0 : ℝ) 1 := by
    rcases hy with ⟨_, hlo, hhi⟩ | ⟨_, hlo, hhi⟩
    · rw [genCylinderMap_at_zero] at hlo; rw [genCylinderMap_at_one] at hhi
      have hnum : 0 < y * q - p := by linarith [(div_lt_iff₀ hq).mp hlo]
      have hsum : y * (q + q') < p + p' := (lt_div_iff₀ hqsum).mp hhi
      have hdp : y * q - p < p' - y * q' := by linarith
      exact ⟨div_pos hnum (hnum.trans hdp), (div_lt_one (hnum.trans hdp)).mpr hdp⟩
    · rw [genCylinderMap_at_one] at hlo; rw [genCylinderMap_at_zero] at hhi
      have hnum : y * q - p < 0 := by linarith [(lt_div_iff₀ hq).mp hhi]
      have hsum : p + p' < y * (q + q') := (div_lt_iff₀ hqsum).mp hlo
      have hdp : p' - y * q' < y * q - p := by linarith
      exact ⟨div_pos_of_neg_of_neg hnum (hdp.trans hnum),
        (div_lt_one_of_neg (hdp.trans hnum)).mpr hdp⟩
  refine ⟨t, ht_mem, ?_⟩
  have hdp_ne : p' - y * q' ≠ 0 := by
    rcases ht_mem with ⟨hpos, _⟩; intro h0; simp [t, h0] at hpos
  have hden : q + t * q' = (q * p' - p * q') / (p' - y * q') := by
    dsimp only [t]; field_simp [hdp_ne]; ring
  have hnum : p + t * p' = y * (q * p' - p * q') / (p' - y * q') := by
    dsimp only [t]; field_simp [hdp_ne]; ring
  rw [genCylinderMap_def]; change (p + t * p') / (q + t * q') = y
  rw [hnum, hden]; field_simp [hdp_ne, hcas_ne]

/-- Exact open-interval representation of `genCylinder N a n`. -/
theorem genCylinder_eq_Ioo {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) :
    genCylinder N a n =
      if Even n then Ioo (genCylinderMap N a n 0) (genCylinderMap N a n 1)
      else Ioo (genCylinderMap N a n 1) (genCylinderMap N a n 0) := by
  ext y; rw [mem_genCylinder_iff]
  split_ifs with he
  · exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨strictMonoOn_genCylinderMap_of_even hN ha he
      (mem_Ici.mpr le_rfl) ht.1.le ht.1,
      strictMonoOn_genCylinderMap_of_even hN ha he ht.1.le zero_le_one ht.2⟩,
      fun hy ↦ exists_param_Ioo_of_between hN ha (Or.inl ⟨he, hy.1, hy.2⟩)⟩
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨strictAntiOn_genCylinderMap_of_odd hN ha ho
      ht.1.le zero_le_one ht.2,
      strictAntiOn_genCylinderMap_of_odd hN ha ho (mem_Ici.mpr le_rfl) ht.1.le ht.1⟩,
      fun hy ↦ exists_param_Ioo_of_between hN ha (Or.inr ⟨ho, hy.1, hy.2⟩)⟩

/-- Borel measurability of `genCylinder N a n` for `1 ≤ N` and `N ≤ a j`. -/
theorem measurableSet_genCylinder {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) : MeasurableSet (genCylinder N a n) := by
  rw [genCylinder_eq_Ioo hN ha]; split_ifs <;> exact measurableSet_Ioo

/-- Exact Lebesgue measure `volume.real (genCylinder N a n) = N^n / (q_n * (q_n + q_{n-1}))`. -/
theorem volume_real_genCylinder {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) :
    volume.real (genCylinder N a n) =
      (N : ℝ) ^ n / ((genDen N a n : ℝ) * ((genDen N a n : ℝ) + (genDenPrev N a n : ℝ))) := by
  rw [genCylinder_eq_Ioo hN ha]; split_ifs with he
  · have hle : genCylinderMap N a n 0 ≤ genCylinderMap N a n 1 :=
      (strictMonoOn_genCylinderMap_of_even hN ha he).monotoneOn
        (mem_Ici.mpr le_rfl) zero_le_one zero_le_one
    rw [Real.volume_real_Ioo_of_le hle, genCylinderMap_sub hN ha le_rfl zero_le_one, he.neg_pow]
    simp [mul_comm]
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    have hle : genCylinderMap N a n 1 ≤ genCylinderMap N a n 0 :=
      (strictAntiOn_genCylinderMap_of_odd hN ha ho).antitoneOn
        (mem_Ici.mpr le_rfl) zero_le_one zero_le_one
    rw [Real.volume_real_Ioo_of_le hle, ← neg_sub (genCylinderMap N a n 1),
      genCylinderMap_sub hN ha le_rfl zero_le_one, ho.neg_pow]
    simp; ring

/-- Exact `n`-step shift inversion on `(0, 1)`:
`(genGaussMap N)^[n] (genCylinderMap N a n x) = x`. -/
theorem iterate_genGaussMap_genCylinderMap {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (genGaussMap (N : ℝ))^[n] (genCylinderMap N a n x) = x := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    let a' : ℕ → ℕ := fun j ↦ a (j + 1)
    have ha' : ∀ j, 1 ≤ j → j ≤ n → N ≤ a' j := fun j h1 h2 ↦ ha (j + 1) (by omega) (by omega)
    have hz := Ioo_subset_Ico_self (genCylinderMap_mem_Ioo hN ha' hx)
    rw [genCylinderMap_succ hN ha' hx.1.le, Function.iterate_succ_apply,
      show (a 1 : ℝ) = (((a 1 : ℕ) : ℤ) : ℝ) from (Int.cast_natCast (a 1)).symm,
      genGaussMap_genGaussBranch_of_pos (Nat.cast_pos.mpr hN) (a 1 : ℤ) hz]
    exact ih ha'

/-- Exact integer digit extraction on `(0, 1)` along `genCylinderMap N a n`. -/
theorem genGaussDigit_iterate_genGaussMap_genCylinderMap {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ}
    {n j : ℕ} (ha : ∀ m, 1 ≤ m → m ≤ n → N ≤ a m) (hj : j < n) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[j] (genCylinderMap N a n x)) =
      (a (j + 1) : ℤ) := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let a' : ℕ → ℕ := fun m ↦ a (m + 1)
    have ha' : ∀ m, 1 ≤ m → m ≤ n → N ≤ a' m := fun m h1 h2 ↦ ha (m + 1) (by omega) (by omega)
    have hz := Ioo_subset_Ico_self (genCylinderMap_mem_Ioo hN ha' hx)
    rcases j with _ | k
    · rw [Function.iterate_zero_apply, genCylinderMap_succ hN ha' hx.1.le,
        show (a 1 : ℝ) = (((a 1 : ℕ) : ℤ) : ℝ) from (Int.cast_natCast (a 1)).symm,
        genGaussDigit_genGaussBranch_of_pos hNpos (a 1 : ℤ) hz]
    · rw [Function.iterate_succ_apply, genCylinderMap_succ hN ha' hx.1.le,
        show (a 1 : ℝ) = (((a 1 : ℕ) : ℤ) : ℝ) from (Int.cast_natCast (a 1)).symm,
        genGaussMap_genGaussBranch_of_pos hNpos (a 1 : ℤ) hz]
      exact ih ha' (by omega)

/-- Exact natural-number digit extraction on `(0, 1)` along `genCylinderMap N a n`. -/
theorem toNat_genGaussDigit_iterate_genGaussMap_genCylinderMap {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ}
    {n j : ℕ} (ha : ∀ m, 1 ≤ m → m ≤ n → N ≤ a m) (hj : j < n) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    (genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[j] (genCylinderMap N a n x))).toNat =
      a (j + 1) := by
  rw [genGaussDigit_iterate_genGaussMap_genCylinderMap hN ha hj hx, Int.toNat_natCast]

end Cylinders

/-! ### 3. Uniform `8`-Lipschitz Cylinder Jacobian and Cylinder $\psi$-Mixing -/

section CylinderJacobianAndMixing

/-- Normalized cylinder Jacobian
`((N + x) / (N + genCylinderMap N a n x)) * (q_n * (q_n + q_{n-1}) / (q_n + x * q_{n-1})^2)`
on `[0, 1]`. -/
noncomputable def genCylinderJacobian (N : ℕ) (a : ℕ → ℕ) (n : ℕ) (x : ℝ) : ℝ :=
  (((N : ℝ) + x) / ((N : ℝ) + genCylinderMap N a n x)) *
    (((genDen N a n : ℝ) * ((genDen N a n : ℝ) + (genDenPrev N a n : ℝ))) /
      ((genDen N a n : ℝ) + x * (genDenPrev N a n : ℝ)) ^ 2)

/-- Definitional unfolding of `GenContFract.genCylinderJacobian`. -/
theorem genCylinderJacobian_def (N : ℕ) (a : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    genCylinderJacobian N a n x =
      (((N : ℝ) + x) / ((N : ℝ) + genCylinderMap N a n x)) *
        (((genDen N a n : ℝ) * ((genDen N a n : ℝ) + (genDenPrev N a n : ℝ))) /
          ((genDen N a n : ℝ) + x * (genDenPrev N a n : ℝ)) ^ 2) := rfl

private lemma genCylinderJacobian_eq_mul {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) {x : ℝ} (hx : 0 ≤ x) :
    genCylinderJacobian N a n x =
      ((genDen N a n : ℝ) / ((genDen N a n : ℝ) + x * (genDenPrev N a n : ℝ))) *
        ((((N : ℝ) + x) * ((genDen N a n : ℝ) + (genDenPrev N a n : ℝ))) /
          (((N : ℝ) * (genDen N a n : ℝ) + (genNum N a n : ℝ)) +
            x * ((N : ℝ) * (genDenPrev N a n : ℝ) + (genNumPrev N a n : ℝ)))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq : (0 : ℝ) < genDen N a n := Nat.cast_pos.mpr (genDen_pos hN ha)
  have hd1 : (genDen N a n : ℝ) + x * (genDenPrev N a n : ℝ) ≠ 0 :=
    (genCylinderMap_den_pos hN ha hx).ne'
  have hd2 : ((N : ℝ) * (genDen N a n : ℝ) + (genNum N a n : ℝ)) +
      x * ((N : ℝ) * (genDenPrev N a n : ℝ) + (genNumPrev N a n : ℝ)) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos hNpos hq) (Nat.cast_nonneg _))
      (mul_nonneg hx (add_nonneg (mul_nonneg hNpos.le (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)))).ne'
  have hNp : (N : ℝ) + genCylinderMap N a n x =
      (((N : ℝ) * (genDen N a n : ℝ) + (genNum N a n : ℝ)) +
        x * ((N : ℝ) * (genDenPrev N a n : ℝ) + (genNumPrev N a n : ℝ))) /
        ((genDen N a n : ℝ) + x * (genDenPrev N a n : ℝ)) := by
    rw [genCylinderMap_def]; field_simp [hd1]; ring
  rw [genCylinderJacobian_def, hNp]; field_simp [hd1, hd2]

/-- **Uniform `8`-Lipschitz bound** for the normalized cylinder Jacobian `genCylinderJacobian N a n`
on `[0, 1]` whenever `1 ≤ N`, `1 ≤ n`, and `N ≤ a j` for `1 ≤ j ≤ n`. -/
theorem lipschitzOnWith_genCylinderJacobian {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (hn : 1 ≤ n) (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) :
    LipschitzOnWith 8 (genCylinderJacobian N a n) (Icc 0 1) := by
  let p : ℝ := genNum N a n; let p' : ℝ := genNumPrev N a n
  let q : ℝ := genDen N a n; let q' : ℝ := genDenPrev N a n
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hq : 0 < q := Nat.cast_pos.mpr (genDen_pos hN ha)
  have hq' : 0 ≤ q' := Nat.cast_nonneg _
  have hNq' : (N : ℝ) * q' ≤ q := by dsimp only [q, q']; exact_mod_cast mul_genDenPrev_le_genDen ha
  have hq_le : q' ≤ q := by dsimp only [q, q']; exact_mod_cast genDenPrev_le_genDen hN ha
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hpq : p ≤ q := by dsimp only [p, q]; exact_mod_cast genNum_le_genDen ha
  have hNp' : (N : ℝ) * p' ≤ p := by
    dsimp only [p, p']; exact_mod_cast mul_genNumPrev_le_genNum hn ha
  let A : ℝ := (N : ℝ) * q + p; let B : ℝ := (N : ℝ) * q' + p'
  have hA_lo : (N : ℝ) * q ≤ A := le_add_of_nonneg_right hp
  have hA_pos : 0 < A := lt_of_lt_of_le (mul_pos hNpos hq) hA_lo
  have hB_nn : 0 ≤ B := add_nonneg (mul_nonneg hNpos.le hq') (Nat.cast_nonneg _)
  have hANB_nn : 0 ≤ A - (N : ℝ) * B := by dsimp only [A, B]; nlinarith
  have hANB_le : A - (N : ℝ) * B ≤ 2 * (N : ℝ) * q := by
    have h1 : A ≤ 2 * (N : ℝ) * q := by dsimp only [A]; nlinarith
    nlinarith [mul_nonneg hNpos.le hB_nn]
  let f₁ : ℝ → ℝ := fun x ↦ q / (q + x * q')
  let f₂ : ℝ → ℝ := fun x ↦ (((N : ℝ) + x) * (q + q')) / (A + x * B)
  have hf₁_lip : LipschitzOnWith 1 f₁ (Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
    have hdx : 0 < q + x * q' := add_pos_of_pos_of_nonneg hq (mul_nonneg hx.1 hq')
    have hdy : 0 < q + y * q' := add_pos_of_pos_of_nonneg hq (mul_nonneg hy.1 hq')
    have hsub : f₁ x - f₁ y = (q * q' * (y - x)) / ((q + x * q') * (q + y * q')) := by
      dsimp only [f₁]; rw [div_sub_div _ _ hdx.ne' hdy.ne']; congr 1; ring
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, hsub, abs_div, abs_mul, abs_mul,
      abs_of_pos hq, abs_of_nonneg hq', abs_of_pos (mul_pos hdx hdy), abs_sub_comm,
      div_le_iff₀ (mul_pos hdx hdy)]
    have hden_ge : q * q ≤ (q + x * q') * (q + y * q') := by
      nlinarith [mul_nonneg hx.1 hq', mul_nonneg hy.1 hq']
    calc q * q' * |x - y| ≤ q * q * |x - y| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le hq.le) (abs_nonneg _)
      _ ≤ |x - y| * ((q + x * q') * (q + y * q')) := by
          rw [mul_comm |x - y|]; exact mul_le_mul_of_nonneg_right hden_ge (abs_nonneg _)
  have hf₁_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |f₁ x| ≤ 1 := fun x hx ↦ by
    have hdx : 0 < q + x * q' := add_pos_of_pos_of_nonneg hq (mul_nonneg hx.1 hq')
    rw [abs_of_pos (div_pos hq hdx), div_le_one hdx]; linarith [mul_nonneg hx.1 hq']
  have hf₂_lip : LipschitzOnWith 4 f₂ (Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
    have hdx : 0 < A + x * B := add_pos_of_pos_of_nonneg hA_pos (mul_nonneg hx.1 hB_nn)
    have hdy : 0 < A + y * B := add_pos_of_pos_of_nonneg hA_pos (mul_nonneg hy.1 hB_nn)
    have hsub : f₂ x - f₂ y =
        ((q + q') * (A - (N : ℝ) * B) * (x - y)) / ((A + x * B) * (A + y * B)) := by
      dsimp only [f₂]; rw [div_sub_div _ _ hdx.ne' hdy.ne']; congr 1; ring
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat, hsub, abs_div, abs_mul, abs_mul,
      abs_of_nonneg (add_nonneg hq.le hq'), abs_of_nonneg hANB_nn, abs_of_pos (mul_pos hdx hdy),
      div_le_iff₀ (mul_pos hdx hdy)]
    have h1 : (q + q') * (A - (N : ℝ) * B) ≤ 4 * (A * A) := by
      have hm1 : (q + q') * (A - (N : ℝ) * B) ≤ (2 * q) * (2 * (N : ℝ) * q) :=
        mul_le_mul (by linarith) hANB_le hANB_nn (by positivity)
      have hm2 : (N : ℝ) * q * ((N : ℝ) * q) ≤ A * A :=
        mul_le_mul hA_lo hA_lo (by positivity) hA_pos.le
      nlinarith [mul_nonneg hq.le hq.le]
    have hden_ge : A * A ≤ (A + x * B) * (A + y * B) := by
      nlinarith [mul_nonneg hx.1 hB_nn, mul_nonneg hy.1 hB_nn]
    calc (q + q') * (A - (N : ℝ) * B) * |x - y| ≤ 4 * (A * A) * |x - y| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = 4 * |x - y| * (A * A) := by ring
      _ ≤ 4 * |x - y| * ((A + x * B) * (A + y * B)) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
  have hf₂_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |f₂ x| ≤ 4 := fun x hx ↦ by
    have hdx : 0 < A + x * B := add_pos_of_pos_of_nonneg hA_pos (mul_nonneg hx.1 hB_nn)
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (by linarith [hx.1]) (add_nonneg hq.le hq'))
      hdx.le), div_le_iff₀ hdx]
    have hnum : ((N : ℝ) + x) * (q + q') ≤ 4 * ((N : ℝ) * q) := by
      calc ((N : ℝ) + x) * (q + q') ≤ (2 * (N : ℝ)) * (2 * q) :=
            mul_le_mul (by linarith [hx.2]) (by linarith) (add_nonneg hq.le hq') (by positivity)
        _ = 4 * ((N : ℝ) * q) := by ring
    nlinarith [mul_nonneg hx.1 hB_nn]
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  rw [genCylinderJacobian_eq_mul hN ha hx.1, genCylinderJacobian_eq_mul hN ha hy.1,
    Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
  have hf₁_d := hf₁_lip.dist_le_mul x hx y hy; have hf₂_d := hf₂_lip.dist_le_mul x hx y hy
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hf₁_d
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat] at hf₂_d
  have hsplit : f₁ x * f₂ x - f₁ y * f₂ y = f₁ x * (f₂ x - f₂ y) + (f₁ x - f₁ y) * f₂ y := by ring
  calc |f₁ x * f₂ x - f₁ y * f₂ y|
      ≤ |f₁ x| * |f₂ x - f₂ y| + |f₁ x - f₁ y| * |f₂ y| := by
        rw [hsplit, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 * (4 * |x - y|) + |x - y| * 4 :=
        add_le_add (mul_le_mul (hf₁_bdd x hx) hf₂_d (abs_nonneg _) zero_le_one)
          (mul_le_mul hf₁_d (hf₂_bdd y hy) (abs_nonneg _) (abs_nonneg _))
    _ = 8 * |x - y| := by ring

private lemma genGaussMeasure_real_genCylinder_inter_preimage_eq {N : ℕ} (hN : 1 ≤ N)
    {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) (k : ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (genGaussMeasure (N : ℝ)).real (genCylinder N a n ∩ (genGaussMap (N : ℝ))^[n + k] ⁻¹' B) =
      volume.real (genCylinder N a n) *
        ∫ x in (genGaussMap (N : ℝ))^[k] ⁻¹' B,
          genCylinderJacobian N a n x ∂genGaussMeasure (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmeas_cyl := measurableSet_genCylinder hN ha
  have hmeas_pre : MeasurableSet ((genGaussMap (N : ℝ))^[n + k] ⁻¹' B) :=
    hB.preimage ((measurable_genGaussMap (N : ℝ)).iterate (n + k))
  have hmeas_k : MeasurableSet ((genGaussMap (N : ℝ))^[k] ⁻¹' B) :=
    hB.preimage ((measurable_genGaussMap (N : ℝ)).iterate k)
  have hsub_Icc : genCylinder N a n ∩ (genGaussMap (N : ℝ))^[n + k] ⁻¹' B ⊆ Icc (0 : ℝ) 1 :=
    inter_subset_left.trans ((genCylinder_subset_Ioo hN ha).trans Ioo_subset_Icc_self)
  let F : ℝ → ℝ :=
    fun y ↦ ((genGaussMap (N : ℝ))^[n + k] ⁻¹' B).indicator (genGaussDensity (N : ℝ)) y
  have hvol_eq := volume_real_genCylinder hN ha
  have hq : (0 : ℝ) < genDen N a n := Nat.cast_pos.mpr (genDen_pos hN ha)
  have hvol_pos : 0 < volume.real (genCylinder N a n) := by rw [hvol_eq]; positivity
  have hL : (genGaussMeasure (N : ℝ)).real
        (genCylinder N a n ∩ (genGaussMap (N : ℝ))^[n + k] ⁻¹' B) =
      ∫ y in genCylinder N a n, F y := by
    rw [genGaussMeasure_real_apply hNpos (hmeas_cyl.inter hmeas_pre),
      inter_eq_left.mpr hsub_Icc, ← setIntegral_indicator hmeas_pre]
  have himg : genCylinder N a n = genCylinderMap N a n '' Ioo 0 1 := genCylinder_def N a n
  have hinj : InjOn (genCylinderMap N a n) (Ioo (0 : ℝ) 1) := injOn_genCylinderMap_Ioo hN ha
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (genCylinderMap N a n)
      ((-(N : ℝ)) ^ n / ((genDen N a n : ℝ) + x * (genDenPrev N a n : ℝ)) ^ 2)
      (Ioo 0 1) x := fun _ hx ↦ hasDerivWithinAt_genCylinderMap_Ioo hN ha hx
  have hR_int :
      (∫ x in (genGaussMap (N : ℝ))^[k] ⁻¹' B,
          genCylinderJacobian N a n x ∂genGaussMeasure (N : ℝ)) =
        (volume.real (genCylinder N a n))⁻¹ *
          ∫ x in Ioo (0 : ℝ) 1,
            |(-(N : ℝ)) ^ n / ((genDen N a n : ℝ) + x * (genDenPrev N a n : ℝ)) ^ 2| •
              F (genCylinderMap N a n x) := by
    rw [setIntegral_genGaussMeasure_real hNpos hmeas_k,
      inter_comm ((genGaussMap (N : ℝ))^[k] ⁻¹' B) (Icc 0 1), ← setIntegral_indicator hmeas_k,
      ← setIntegral_congr_set Ioo_ae_eq_Icc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hmap : (genGaussMap (N : ℝ))^[n + k] (genCylinderMap N a n x) =
        (genGaussMap (N : ℝ))^[k] x := by
      rw [Nat.add_comm n k, Function.iterate_add_apply, iterate_genGaussMap_genCylinderMap hN ha hx]
    have hden_pos : 0 < (genDen N a n : ℝ) + x * (genDenPrev N a n : ℝ) :=
      genCylinderMap_den_pos hN ha hx.1.le
    have habs : |(-(N : ℝ)) ^ n / ((genDen N a n : ℝ) + x * (genDenPrev N a n : ℝ)) ^ 2| =
        (N : ℝ) ^ n / ((genDen N a n : ℝ) + x * (genDenPrev N a n : ℝ)) ^ 2 := by
      rw [abs_div, abs_pow, abs_neg, abs_of_pos hNpos, abs_of_pos (sq_pos_of_pos hden_pos)]
    have hNp : 0 < (N : ℝ) + genCylinderMap N a n x := by
      linarith [(genCylinderMap_mem_Ioo hN ha hx).1]
    have hNx : 0 < (N : ℝ) + x := by linarith [hx.1]
    by_cases hkx : (genGaussMap (N : ℝ))^[k] x ∈ B
    · have hkx2 : genCylinderMap N a n x ∈ (genGaussMap (N : ℝ))^[n + k] ⁻¹' B := by
        rw [mem_preimage, hmap]; exact hkx
      simp only [F, Set.indicator, show x ∈ (genGaussMap (N : ℝ))^[k] ⁻¹' B from hkx,
        hkx2, ↓reduceIte, smul_eq_mul, habs]
      rw [genGaussDensity_def, genGaussDensity_def, genCylinderJacobian_def, hvol_eq]
      have hqqp : (genDen N a n : ℝ) + (genDenPrev N a n : ℝ) ≠ 0 :=
        (add_pos_of_pos_of_nonneg hq (Nat.cast_nonneg _)).ne'
      field_simp [hden_pos.ne', hNp.ne', hNx.ne', hq.ne', hqqp]
    · have hkx2 : genCylinderMap N a n x ∉ (genGaussMap (N : ℝ))^[n + k] ⁻¹' B := by
        rw [mem_preimage, hmap]; exact hkx
      simp only [F, Set.indicator, show x ∉ (genGaussMap (N : ℝ))^[k] ⁻¹' B from hkx,
        hkx2, ↓reduceIte, smul_eq_mul, mul_zero]
  rw [hR_int, ← mul_assoc, mul_inv_cancel₀ hvol_pos.ne', one_mul, hL, himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]

/-- Uniform lower density bound `(1 / 2 : ℝ) ≤ genGaussDensity N y` on `[0, 1]` for every `1 ≤ N`
(proved via `Real.log (1 + 1 / N) ≤ 1 / N`). -/
theorem one_half_le_genGaussDensity {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ genGaussDensity (N : ℝ) y := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog_pos : 0 < Real.log (1 + 1 / (N : ℝ)) :=
    Real.log_pos (by linarith [one_div_pos.mpr hNpos])
  have hlog_le : Real.log (1 + 1 / (N : ℝ)) ≤ 1 / (N : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (N : ℝ))]
  have hNy_pos : 0 < (N : ℝ) + y := by linarith [hy.1]
  have hprod_le : Real.log (1 + 1 / (N : ℝ)) * ((N : ℝ) + y) ≤ 2 := by
    calc Real.log (1 + 1 / (N : ℝ)) * ((N : ℝ) + y)
        ≤ (1 / (N : ℝ)) * (2 * (N : ℝ)) :=
          mul_le_mul hlog_le (by linarith [hy.2]) hNy_pos.le (by positivity)
      _ = 2 := by field_simp [hNpos.ne']
  rw [genGaussDensity_eq]
  simpa only [one_div] using one_div_le_one_div_of_le (mul_pos hlog_pos hNy_pos) hprod_le

private lemma volume_real_genCylinder_le_two_mul {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) :
    volume.real (genCylinder N a n) ≤ 2 * (genGaussMeasure (N : ℝ)).real (genCylinder N a n) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsub : genCylinder N a n ⊆ Icc (0 : ℝ) 1 :=
    (genCylinder_subset_Ioo hN ha).trans Ioo_subset_Icc_self
  rw [genGaussMeasure_real_apply hNpos (measurableSet_genCylinder hN ha), inter_eq_left.mpr hsub]
  have hmono : ∫ _ in genCylinder N a n, (1 / 2 : ℝ) ≤
      ∫ y in genCylinder N a n, genGaussDensity (N : ℝ) y :=
    setIntegral_mono_on
      (integrableOn_const (measure_mono hsub |>.trans_lt measure_Icc_lt_top).ne)
      ((integrableOn_genGaussDensity_unit hNpos).mono_set hsub)
      (measurableSet_genCylinder hN ha) fun y hy ↦ one_half_le_genGaussDensity hN (hsub hy)
  rw [setIntegral_const, smul_eq_mul, mul_one_div] at hmono
  linarith

/-- **Exponential $\psi$-mixing of generalised continued-fraction cylinders**: for `1 ≤ N`, `1 ≤ n`,
any admissible word `(a 1, ..., a n)` with `N ≤ a j`, every `k : ℕ`, and every Borel set `B`,
`|(genGaussMeasure N).real (C ∩ (genGaussMap N)^[n + k] ⁻¹' B) - (genGaussMeasure N).real C *
  (genGaussMeasure N).real B| ≤ 16 * genKuzminRate N ^ k * (genGaussMeasure N).real C *
  (genGaussMeasure N).real B`. -/
theorem abs_genGaussMeasure_real_genCylinder_inter_preimage_sub_le {N : ℕ} (hN : 1 ≤ N)
    {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) (ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ a j) (k : ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    |(genGaussMeasure (N : ℝ)).real
          (genCylinder N a n ∩ (genGaussMap (N : ℝ))^[n + k] ⁻¹' B) -
        (genGaussMeasure (N : ℝ)).real (genCylinder N a n) *
          (genGaussMeasure (N : ℝ)).real B| ≤
      16 * genKuzminRate N ^ k * (genGaussMeasure (N : ℝ)).real (genCylinder N a n) *
        (genGaussMeasure (N : ℝ)).real B := by
  have h_inter := genGaussMeasure_real_genCylinder_inter_preimage_eq hN ha k hB
  have h_cyl : (genGaussMeasure (N : ℝ)).real (genCylinder N a n) =
      volume.real (genCylinder N a n) *
        ∫ x, genCylinderJacobian N a n x ∂genGaussMeasure (N : ℝ) := by
    simpa only [preimage_univ, inter_univ, setIntegral_univ] using
      genGaussMeasure_real_genCylinder_inter_preimage_eq hN ha 0 MeasurableSet.univ
  have hcor := abs_setIntegral_preimage_iterate_genGaussMap_measure_sub_le hN k hB
    (lipschitzOnWith_genCylinderJacobian hN hn ha)
  have hvol_le := volume_real_genCylinder_le_two_mul hN ha
  have halg :
      (genGaussMeasure (N : ℝ)).real
          (genCylinder N a n ∩ (genGaussMap (N : ℝ))^[n + k] ⁻¹' B) -
        (genGaussMeasure (N : ℝ)).real (genCylinder N a n) * (genGaussMeasure (N : ℝ)).real B =
        volume.real (genCylinder N a n) *
          ((∫ x in (genGaussMap (N : ℝ))^[k] ⁻¹' B,
              genCylinderJacobian N a n x ∂genGaussMeasure (N : ℝ)) -
            (genGaussMeasure (N : ℝ)).real B *
              ∫ x, genCylinderJacobian N a n x ∂genGaussMeasure (N : ℝ)) := by
    rw [h_inter, h_cyl]; ring
  calc |(genGaussMeasure (N : ℝ)).real
            (genCylinder N a n ∩ (genGaussMap (N : ℝ))^[n + k] ⁻¹' B) -
          (genGaussMeasure (N : ℝ)).real (genCylinder N a n) * (genGaussMeasure (N : ℝ)).real B|
      = volume.real (genCylinder N a n) *
          |(∫ x in (genGaussMap (N : ℝ))^[k] ⁻¹' B,
              genCylinderJacobian N a n x ∂genGaussMeasure (N : ℝ)) -
            (genGaussMeasure (N : ℝ)).real B *
              ∫ x, genCylinderJacobian N a n x ∂genGaussMeasure (N : ℝ)| := by
        rw [halg, abs_mul, abs_of_nonneg measureReal_nonneg]
    _ ≤ volume.real (genCylinder N a n) *
          (genKuzminRate N ^ k * (8 : ℝ) * (genGaussMeasure (N : ℝ)).real B) :=
        mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_ofNat] using hcor) measureReal_nonneg
    _ ≤ (2 * (genGaussMeasure (N : ℝ)).real (genCylinder N a n)) *
          (genKuzminRate N ^ k * 8 * (genGaussMeasure (N : ℝ)).real B) :=
        mul_le_mul_of_nonneg_right hvol_le
          (mul_nonneg (mul_nonneg (pow_nonneg (genKuzminRate_nonneg N) k) (by norm_num))
            measureReal_nonneg)
    _ = 16 * genKuzminRate N ^ k * (genGaussMeasure (N : ℝ)).real (genCylinder N a n) *
          (genGaussMeasure (N : ℝ)).real B := by ring

end CylinderJacobianAndMixing

/-! ### 4. Digit $\sigma$-Algebras, Finite-Horizon Mixing, and `IsPsiMixing` -/

section DigitPsiMixing

/-- The finite-horizon $\sigma$-algebra generated by the first `n` `ℕ`-valued generalised
continued-fraction digits `(genGaussDigit N ((genGaussMap N)^[i] x)).toNat` (`i : Fin n`). -/
@[instance_reducible]
noncomputable def genDigitSigmaAlgebra (N n : ℕ) : MeasurableSpace ℝ :=
  ⨆ i : Fin n, MeasurableSpace.comap
    (fun x : ℝ ↦ (genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[i.val] x)).toNat) inferInstance

/-- Definitional unfolding of `GenContFract.genDigitSigmaAlgebra`. -/
theorem genDigitSigmaAlgebra_def (N n : ℕ) :
    genDigitSigmaAlgebra N n =
      ⨆ i : Fin n, MeasurableSpace.comap
        (fun x : ℝ ↦ (genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[i.val] x)).toNat)
        inferInstance := rfl

@[simp, grind =] theorem genDigitSigmaAlgebra_zero (N : ℕ) : genDigitSigmaAlgebra N 0 = ⊥ := by
  simp [genDigitSigmaAlgebra]

/-- Monotonicity of `genDigitSigmaAlgebra N` in the horizon `n`. -/
theorem genDigitSigmaAlgebra_mono (N : ℕ) : Monotone (genDigitSigmaAlgebra N) := by
  intro m n hmn; rw [genDigitSigmaAlgebra_def, genDigitSigmaAlgebra_def, iSup_le_iff]
  intro i; exact le_iSup_of_le ⟨i.val, i.isLt.trans_le hmn⟩ le_rfl

private lemma measurable_toNat_genGaussDigit_iterate (N j : ℕ) :
    Measurable (fun x : ℝ ↦ (genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[j] x)).toNat) :=
  (measurable_of_countable Int.toNat).comp
    ((measurable_genGaussDigit (N : ℝ)).comp ((measurable_genGaussMap (N : ℝ)).iterate j))

/-- Every `genDigitSigmaAlgebra N n` is a sub-$\sigma$-algebra of the Borel $\sigma$-algebra on
`ℝ`. -/
theorem genDigitSigmaAlgebra_le (N n : ℕ) :
    genDigitSigmaAlgebra N n ≤ (inferInstance : MeasurableSpace ℝ) := by
  rw [genDigitSigmaAlgebra_def, iSup_le_iff]
  intro i; exact (measurable_toNat_genGaussDigit_iterate N i.val).comap_le

/-- Atomic digit-word event
`{x : ℝ | ∀ i : Fin n, (genGaussDigit N ((genGaussMap N)^[i.1] x)).toNat = w i}`. -/
noncomputable def genDigitAtom (N n : ℕ) (w : Fin n → ℕ) : Set ℝ :=
  {x : ℝ | ∀ i : Fin n, (genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[i.val] x)).toNat = w i}

/-- Definitional unfolding of `GenContFract.genDigitAtom`. -/
theorem genDigitAtom_def (N n : ℕ) (w : Fin n → ℕ) :
    genDigitAtom N n w =
      {x : ℝ | ∀ i : Fin n,
        (genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[i.val] x)).toNat = w i} := rfl

@[simp, grind =] theorem mem_genDigitAtom_iff {N n : ℕ} {w : Fin n → ℕ} {x : ℝ} :
    x ∈ genDigitAtom N n w ↔
      ∀ i : Fin n, (genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[i.val] x)).toNat = w i := Iff.rfl

/-- Every `genDigitAtom N n w` is Borel measurable. -/
theorem measurableSet_genDigitAtom (N n : ℕ) (w : Fin n → ℕ) :
    MeasurableSet (genDigitAtom N n w) := by
  have heq : genDigitAtom N n w = ⋂ i : Fin n,
      (fun x : ℝ ↦ (genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[i.val] x)).toNat) ⁻¹' {w i} := by
    ext x; simp [genDigitAtom]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurableSet_singleton _).preimage
    (measurable_toNat_genGaussDigit_iterate N i.val)

/-- Distinct words `w₁ ≠ w₂` produce disjoint atoms `genDigitAtom N n w₁` and
`genDigitAtom N n w₂`. -/
theorem pairwise_disjoint_genDigitAtom (N n : ℕ) :
    Pairwise (Disjoint on genDigitAtom N n) := by
  intro w₁ w₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
  apply hne; ext i; exact (hx₁ i).symm.trans (hx₂ i)

private lemma genDigitSigmaAlgebra_eq_comap (N n : ℕ) :
    genDigitSigmaAlgebra N n =
      MeasurableSpace.comap
        (fun x (i : Fin n) ↦
          (genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[i.val] x)).toNat) ⊤ := by
  have hpi : (⊤ : MeasurableSpace (Fin n → ℕ)) =
      ⨆ i : Fin n, MeasurableSpace.comap (Function.eval i) inferInstance := by
    refine le_antisymm ?_ le_top; intro s _
    change MeasurableSet[MeasurableSpace.pi] s; exact MeasurableSet.of_discrete
  rw [hpi, MeasurableSpace.comap_iSup, genDigitSigmaAlgebra_def]
  congr 1; ext i; rw [MeasurableSpace.comap_comp]

private lemma measurableSet_genDigitSigmaAlgebra_iff (N n : ℕ) (A : Set ℝ) :
    MeasurableSet[genDigitSigmaAlgebra N n] A ↔
      ∃ T : Set (Fin n → ℕ), A = ⋃ w ∈ T, genDigitAtom N n w := by
  rw [genDigitSigmaAlgebra_eq_comap, MeasurableSpace.measurableSet_comap]
  constructor
  · rintro ⟨T, _, rfl⟩; refine ⟨T, ?_⟩; ext x
    simp only [mem_preimage, mem_iUnion, mem_genDigitAtom_iff, exists_prop]
    exact ⟨fun hx ↦ ⟨_, hx, fun _ ↦ rfl⟩, fun ⟨w, hwT, hw⟩ ↦ (funext hw) ▸ hwT⟩
  · rintro ⟨T, rfl⟩; refine ⟨T, trivial, ?_⟩; ext x
    simp only [mem_preimage, mem_iUnion, mem_genDigitAtom_iff, exists_prop]
    exact ⟨fun hx ↦ ⟨_, hx, fun _ ↦ rfl⟩, fun ⟨w, hwT, hw⟩ ↦ (funext hw) ▸ hwT⟩

private lemma genGaussMeasure_badSet_eq_zero {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    genGaussMeasure (N : ℝ)
        ((Ioo (0 : ℝ) 1)ᶜ ∪ ⋃ j ∈ Finset.range (n + 1), (genGaussMap (N : ℝ))^[j] ⁻¹' {0}) =
      0 := by
  have hIoo_null : genGaussMeasure (N : ℝ) (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    have hsub : (Ioo (0 : ℝ) 1)ᶜ ⊆ (Icc (0 : ℝ) 1)ᶜ ∪ ({0} ∪ {1}) := by
      intro x hx; by_cases hIcc : x ∈ Icc (0 : ℝ) 1
      · right; rcases eq_or_lt_of_le hIcc.1 with rfl | hx0
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le hIcc.2 with rfl | hx1
          · exact Or.inr rfl
          · exact absurd ⟨hx0, hx1⟩ hx
      · exact Or.inl hIcc
    exact measure_mono_null hsub <| measure_union_null (genGaussMeasure_compl_Icc (N : ℝ))
      (measure_union_null (genGaussMeasure_singleton _ _) (genGaussMeasure_singleton _ _))
  have hzero_null :
      genGaussMeasure (N : ℝ)
          (⋃ j ∈ Finset.range (n + 1), (genGaussMap (N : ℝ))^[j] ⁻¹' {0}) = 0 := by
    have hU : (⋃ j ∈ Finset.range (n + 1), (genGaussMap (N : ℝ))^[j] ⁻¹' {0}) =
        ⋃ j ∈ (Finset.range (n + 1) : Set ℕ), (genGaussMap (N : ℝ))^[j] ⁻¹' {0} := by simp
    rw [hU, measure_biUnion_null_iff (Finset.countable_toSet _)]
    intro j _
    rw [genGaussMeasure_preimage_iterate_genGaussMap hN j (measurableSet_singleton 0),
      genGaussMeasure_singleton]
  exact measure_union_null hIoo_null hzero_null

private lemma iterate_genGaussMap_mem_Ioc_of_mem_Ioo {N : ℕ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    {j : ℕ} (hj : (genGaussMap (N : ℝ))^[j] x ≠ 0) :
    (genGaussMap (N : ℝ))^[j] x ∈ Ioc (0 : ℝ) 1 := by
  cases j with
  | zero => exact ⟨hx.1, hx.2.le⟩
  | succ m =>
    rw [Function.iterate_succ_apply'] at hj ⊢
    have hm := genGaussMap_mem_Ico (N : ℝ) ((genGaussMap (N : ℝ))^[m] x)
    exact ⟨lt_of_le_of_ne hm.1 hj.symm, hm.2.le⟩

private lemma eq_genCylinderMap_iterate_genGaussMap {N : ℕ} (hN : 1 ≤ N) :
    ∀ (n : ℕ) (a : ℕ → ℕ) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
      (∀ j ≤ n, (genGaussMap (N : ℝ))^[j] x ≠ 0) →
      (∀ j < n, (genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[j] x)).toNat = a (j + 1)) →
      (∀ j, 1 ≤ j → j ≤ n → N ≤ a j) ∧ (genGaussMap (N : ℝ))^[n] x ∈ Ioo (0 : ℝ) 1 ∧
        x = genCylinderMap N a n ((genGaussMap (N : ℝ))^[n] x) := by
  intro n; induction n with
  | zero => intro a x hx _ _; exact ⟨fun j h1 h2 ↦ by omega, hx, by simp⟩
  | succ n ih =>
    intro a x hx hnz hdig
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hdig0 := natCast_le_genGaussDigit N (⟨hx.1, hx.2.le⟩ : x ∈ Ioc 0 1)
    have htoNat0 : (genGaussDigit (N : ℝ) x).toNat = a 1 := by
      simpa only [Function.iterate_zero_apply] using hdig 0 (Nat.zero_lt_succ n)
    have ha1_eq : (a 1 : ℤ) = genGaussDigit (N : ℝ) x := by
      rw [← htoNat0, Int.toNat_of_nonneg ((Int.natCast_nonneg N).trans hdig0)]
    have ha1 : N ≤ a 1 := by omega
    let y : ℝ := genGaussMap (N : ℝ) x
    have hy_Ico := genGaussMap_mem_Ico (N : ℝ) x
    have hy_ne : y ≠ 0 := by simpa only [Function.iterate_one] using hnz 1 (by omega)
    let a' : ℕ → ℕ := fun j ↦ a (j + 1)
    have hnz' : ∀ j ≤ n, (genGaussMap (N : ℝ))^[j] y ≠ 0 := fun j hj ↦ by
      dsimp only [y]; rw [← Function.iterate_succ_apply (genGaussMap (N : ℝ))]
      exact hnz (j + 1) (by omega)
    have hdig' : ∀ j < n,
        (genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[j] y)).toNat = a' (j + 1) := fun j hj ↦ by
      dsimp only [y]; rw [← Function.iterate_succ_apply (genGaussMap (N : ℝ))]
      exact hdig (j + 1) (by omega)
    obtain ⟨ha', hTn_Ioo, hy_eq⟩ :=
      ih a' y ⟨lt_of_le_of_ne hy_Ico.1 hy_ne.symm, hy_Ico.2⟩ hnz' hdig'
    have hTn_eq : (genGaussMap (N : ℝ))^[n] y = (genGaussMap (N : ℝ))^[n + 1] x := by
      dsimp only [y]; rw [← Function.iterate_succ_apply (genGaussMap (N : ℝ))]
    rw [hTn_eq] at hTn_Ioo hy_eq
    refine ⟨fun j hj1 hjn ↦ ?_, hTn_Ioo, ?_⟩
    · rcases eq_or_lt_of_le hj1 with rfl | hj2
      · exact ha1
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj2; exact ha' (m + 1) (by omega) (by omega)
    · calc x = genGaussBranch (N : ℝ) (genGaussDigit (N : ℝ) x : ℝ) y :=
            (genGaussBranch_genGaussDigit_genGaussMap hNpos.ne' x).symm
        _ = genGaussBranch (N : ℝ) (a 1 : ℝ)
              (genCylinderMap N a' n ((genGaussMap (N : ℝ))^[n + 1] x)) := by
            rw [← ha1_eq, Int.cast_natCast, hy_eq]
        _ = genCylinderMap N a (n + 1) ((genGaussMap (N : ℝ))^[n + 1] x) :=
            (genCylinderMap_succ hN ha' hTn_Ioo.1.le).symm

private lemma genGaussMeasure_genDigitAtom_eq_zero_of_lt {N n : ℕ} (hN : 1 ≤ N)
    {w : Fin n → ℕ} (hlt : ∃ i : Fin n, w i < N) :
    genGaussMeasure (N : ℝ) (genDigitAtom N n w) = 0 := by
  obtain ⟨i, hi⟩ := hlt
  have hsub : genDigitAtom N n w ⊆
      (Ioo (0 : ℝ) 1)ᶜ ∪ ⋃ j ∈ Finset.range (n + 1), (genGaussMap (N : ℝ))^[j] ⁻¹' {0} := by
    intro x hx; by_cases hx01 : x ∈ Ioo (0 : ℝ) 1
    · right; by_contra hnot
      simp only [mem_iUnion, mem_preimage, mem_singleton_iff, Finset.mem_range, not_exists] at hnot
      have hnz : (genGaussMap (N : ℝ))^[i.val] x ≠ 0 :=
        fun h0 ↦ hnot i.val (Nat.lt_succ_of_lt i.isLt) h0
      have hdig := natCast_le_genGaussDigit N (iterate_genGaussMap_mem_Ioc_of_mem_Ioo hx01 hnz)
      have hw : (genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[i.val] x)).toNat = w i := hx i
      omega
    · exact Or.inl hx01
  exact measure_mono_null hsub (genGaussMeasure_badSet_eq_zero hN n)

private noncomputable def wordToSeq (N : ℕ) {n : ℕ} (w : Fin n → ℕ) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ n then w ⟨j - 1, by omega⟩ else N

private lemma wordToSeq_ge {N n : ℕ} {w : Fin n → ℕ} (hw : ∀ i : Fin n, N ≤ w i) (j : ℕ) :
    N ≤ wordToSeq N w j := by
  dsimp only [wordToSeq]; split_ifs with h <;> [exact hw ⟨j - 1, by omega⟩; exact le_rfl]

private lemma genGaussMeasure_genDigitAtom_eq_genCylinder {N n : ℕ} (hN : 1 ≤ N)
    {w : Fin n → ℕ} (hw : ∀ i : Fin n, N ≤ w i) (E : Set ℝ) :
    genGaussMeasure (N : ℝ) (genDigitAtom N n w ∩ E) =
      genGaussMeasure (N : ℝ) (genCylinder N (wordToSeq N w) n ∩ E) := by
  have ha : ∀ j, 1 ≤ j → j ≤ n → N ≤ wordToSeq N w j := fun j _ _ ↦ wordToSeq_ge hw j
  have hdiff : symmDiff (genDigitAtom N n w) (genCylinder N (wordToSeq N w) n) ⊆
      (Ioo (0 : ℝ) 1)ᶜ ∪ ⋃ j ∈ Finset.range (n + 1), (genGaussMap (N : ℝ))^[j] ⁻¹' {0} := by
    intro x hx
    by_cases hx_bad : x ∈
        (Ioo (0 : ℝ) 1)ᶜ ∪ ⋃ j ∈ Finset.range (n + 1), (genGaussMap (N : ℝ))^[j] ⁻¹' {0}
    · exact hx_bad
    · exfalso
      have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 := by by_contra hnot; exact hx_bad (Or.inl hnot)
      have hnz : ∀ j ≤ n, (genGaussMap (N : ℝ))^[j] x ≠ 0 := fun j hj h0 ↦
        hx_bad (Or.inr (mem_biUnion (Finset.mem_range.mpr (by omega)) h0))
      have heq : x ∈ genDigitAtom N n w ↔ x ∈ genCylinder N (wordToSeq N w) n := by
        constructor
        · intro hmem
          have hdig : ∀ j < n,
              (genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[j] x)).toNat =
                wordToSeq N w (j + 1) := fun j hj ↦ by
            have hmem' := hmem ⟨j, hj⟩; dsimp only [wordToSeq]; split_ifs with hif
            · simpa using hmem'
            · exact absurd ⟨by omega, by omega⟩ hif
          obtain ⟨_, hTn_Ioo, hxeq⟩ :=
            eq_genCylinderMap_iterate_genGaussMap hN n (wordToSeq N w) x hx_Ioo hnz hdig
          exact ⟨(genGaussMap (N : ℝ))^[n] x, hTn_Ioo, hxeq.symm⟩
        · rintro ⟨t, ht, rfl⟩ i
          have hdig := toNat_genGaussDigit_iterate_genGaussMap_genCylinderMap hN ha i.isLt ht
          dsimp only [wordToSeq] at hdig; split_ifs at hdig with hif
          · simpa using hdig
          · exact absurd ⟨by omega, i.isLt⟩ hif
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact h2 (heq.mp h1); exact h2 (heq.mpr h1)]
  have hnull := measure_mono_null hdiff (genGaussMeasure_badSet_eq_zero hN n)
  have hae : (genDigitAtom N n w : Set ℝ) =ᵐ[genGaussMeasure (N : ℝ)]
      genCylinder N (wordToSeq N w) n := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun _ hx ↦ Or.inl hx) hnull,
      measure_mono_null (fun _ hx ↦ Or.inr hx) hnull⟩
  exact measure_congr (hae.inter EventuallyEqSet.rfl)

private lemma hasSum_measureReal_iUnion {ι : Type*} [Countable ι] {μ : Measure ℝ}
    [IsFiniteMeasure μ] {s : ι → Set ℝ} (hdisj : Pairwise (Disjoint on s))
    (hmeas : ∀ i, MeasurableSet (s i)) : HasSum (fun i ↦ μ.real (s i)) (μ.real (⋃ i, s i)) := by
  have hU : μ (⋃ i, s i) = ∑' i, μ (s i) := measure_iUnion hdisj hmeas
  have hsum : Summable (fun i ↦ (μ (s i)).toNNReal) := ENNReal.tsum_coe_ne_top_iff_summable.mp <|
    by simpa only [ENNReal.coe_toNNReal (measure_ne_top μ (s _)), ← hU] using measure_ne_top μ _
  have hreal_sum : Summable (fun i ↦ μ.real (s i)) := by
    simpa only [measureReal_def, ENNReal.toReal] using NNReal.summable_coe.mpr hsum
  rw [measureReal_def, hU, ENNReal.tsum_toReal_eq fun i ↦ measure_ne_top μ (s i)]
  exact hreal_sum.hasSum

/-- **Exponential $\psi$-mixing on the finite-horizon digit $\sigma$-algebra**: for `1 ≤ N`,
`n k : ℕ`, every event `A` measurable with respect to `genDigitSigmaAlgebra N n`, and every Borel
set `B`,
`|(genGaussMeasure N).real (A ∩ (genGaussMap N)^[n + k] ⁻¹' B) -
    (genGaussMeasure N).real A * (genGaussMeasure N).real B| ≤
  16 * genKuzminRate N ^ k * (genGaussMeasure N).real A * (genGaussMeasure N).real B`. -/
theorem abs_genGaussMeasure_real_genDigitSigmaAlgebra_inter_preimage_sub_le {N : ℕ} (hN : 1 ≤ N)
    (n k : ℕ) {A B : Set ℝ} (hA : MeasurableSet[genDigitSigmaAlgebra N n] A)
    (hB : MeasurableSet B) :
    |(genGaussMeasure (N : ℝ)).real (A ∩ (genGaussMap (N : ℝ))^[n + k] ⁻¹' B) -
        (genGaussMeasure (N : ℝ)).real A * (genGaussMeasure (N : ℝ)).real B| ≤
      16 * genKuzminRate N ^ k * (genGaussMeasure (N : ℝ)).real A *
        (genGaussMeasure (N : ℝ)).real B := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have : IsProbabilityMeasure (genGaussMeasure (N : ℝ)) :=
    isProbabilityMeasure_genGaussMeasure hNpos
  rcases n with _ | n'
  · rw [genDigitSigmaAlgebra_zero] at hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
    · simp only [empty_inter, measureReal_empty, zero_mul, sub_self, abs_zero, mul_zero, le_refl]
    · have hpre :=
        (measurePreserving_iterate_genGaussMap hN k).measureReal_preimage hB.nullMeasurableSet
      simp only [zero_add, univ_inter, hpre, probReal_univ, one_mul, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (pow_nonneg (genKuzminRate_nonneg N) k)) zero_le_one) measureReal_nonneg
  · set m : ℕ := n' + 1; have hm : 1 ≤ m := Nat.succ_pos n'
    obtain ⟨T, rfl⟩ := (measurableSet_genDigitSigmaAlgebra_iff N m A).mp hA
    let E : Set ℝ := (genGaussMap (N : ℝ))^[m + k] ⁻¹' B
    have hE : MeasurableSet E := hB.preimage ((measurable_genGaussMap (N : ℝ)).iterate (m + k))
    let term : T → ℝ := fun w ↦ (genGaussMeasure (N : ℝ)).real (genDigitAtom N m w.val ∩ E) -
      (genGaussMeasure (N : ℝ)).real (genDigitAtom N m w.val) * (genGaussMeasure (N : ℝ)).real B
    have h_union_eq : (⋃ w ∈ T, genDigitAtom N m w) = ⋃ w : T, genDigitAtom N m w.val := by
      ext x; simp
    have h_inter_eq :
        (⋃ w ∈ T, genDigitAtom N m w) ∩ E = ⋃ w : T, (genDigitAtom N m w.val ∩ E) := by
      ext x; simp [and_comm]
    have hsum_A : HasSum (fun w : T ↦ (genGaussMeasure (N : ℝ)).real (genDigitAtom N m w.val))
        ((genGaussMeasure (N : ℝ)).real (⋃ w ∈ T, genDigitAtom N m w)) := by
      rw [h_union_eq]
      exact hasSum_measureReal_iUnion
        (fun _ _ hne ↦ pairwise_disjoint_genDigitAtom N m (Subtype.coe_ne_coe.mpr hne))
        (fun w ↦ measurableSet_genDigitAtom N m w.val)
    have hsum_AE :
        HasSum (fun w : T ↦ (genGaussMeasure (N : ℝ)).real (genDigitAtom N m w.val ∩ E))
          ((genGaussMeasure (N : ℝ)).real ((⋃ w ∈ T, genDigitAtom N m w) ∩ E)) := by
      rw [h_inter_eq]
      exact hasSum_measureReal_iUnion
        (fun _ _ hne ↦ (pairwise_disjoint_genDigitAtom N m (Subtype.coe_ne_coe.mpr hne)).mono
          inter_subset_left inter_subset_left)
        (fun w ↦ (measurableSet_genDigitAtom N m w.val).inter hE)
    have hsum_diff := hsum_AE.sub (hsum_A.mul_right ((genGaussMeasure (N : ℝ)).real B))
    have hterm_le : ∀ w : T, |term w| ≤
        (16 * genKuzminRate N ^ k * (genGaussMeasure (N : ℝ)).real B) *
          (genGaussMeasure (N : ℝ)).real (genDigitAtom N m w.val) := fun w ↦ by
      by_cases hw : ∀ i : Fin m, N ≤ w.val i
      · have h1 : (genGaussMeasure (N : ℝ)).real (genDigitAtom N m w.val ∩ E) =
            (genGaussMeasure (N : ℝ)).real (genCylinder N (wordToSeq N w.val) m ∩ E) := by
          simp only [measureReal_def, genGaussMeasure_genDigitAtom_eq_genCylinder hN hw E]
        have h2 : (genGaussMeasure (N : ℝ)).real (genDigitAtom N m w.val) =
            (genGaussMeasure (N : ℝ)).real (genCylinder N (wordToSeq N w.val) m) := by
          simpa only [inter_univ, measureReal_def] using
            congrArg ENNReal.toReal (genGaussMeasure_genDigitAtom_eq_genCylinder hN hw univ)
        rw [show term w = (genGaussMeasure (N : ℝ)).real (genCylinder N (wordToSeq N w.val) m ∩ E) -
            (genGaussMeasure (N : ℝ)).real (genCylinder N (wordToSeq N w.val) m) *
              (genGaussMeasure (N : ℝ)).real B by dsimp only [term]; rw [h1, h2], h2]
        exact (abs_genGaussMeasure_real_genCylinder_inter_preimage_sub_le hN hm
          (fun j _ _ ↦ wordToSeq_ge hw j) k hB).trans_eq (by ring)
      · push Not at hw
        have hzero := genGaussMeasure_genDigitAtom_eq_zero_of_lt hN hw
        have hzero_inter : genGaussMeasure (N : ℝ) (genDigitAtom N m w.val ∩ E) = 0 :=
          measure_mono_null inter_subset_left hzero
        simp [term, measureReal_def, hzero, hzero_inter]
    have hsum_maj := hsum_A.mul_left (16 * genKuzminRate N ^ k * (genGaussMeasure (N : ℝ)).real B)
    have hsum_abs : Summable (fun w : T ↦ |term w|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hsum_maj.summable
    calc |(genGaussMeasure (N : ℝ)).real ((⋃ w ∈ T, genDigitAtom N m w) ∩ E) -
            (genGaussMeasure (N : ℝ)).real (⋃ w ∈ T, genDigitAtom N m w) *
              (genGaussMeasure (N : ℝ)).real B|
        = ‖∑' w : T, term w‖ := by rw [hsum_diff.tsum_eq, Real.norm_eq_abs]
      _ ≤ ∑' w : T, ‖term w‖ :=
          norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hsum_abs)
      _ ≤ ∑' w : T, (16 * genKuzminRate N ^ k * (genGaussMeasure (N : ℝ)).real B) *
            (genGaussMeasure (N : ℝ)).real (genDigitAtom N m w.val) := by
          simpa only [Real.norm_eq_abs] using hsum_abs.tsum_le_tsum hterm_le hsum_maj.summable
      _ = 16 * genKuzminRate N ^ k *
            (genGaussMeasure (N : ℝ)).real (⋃ w ∈ T, genDigitAtom N m w) *
            (genGaussMeasure (N : ℝ)).real B := by rw [hsum_maj.tsum_eq]; ring

/-- **Exponential $\psi$-mixing of generalised continued-fraction digits**: for every integer scale
`1 ≤ N`, the partial-quotient digit process
`j x ↦ (genGaussDigit N ((genGaussMap N)^[j] x)).toNat` is multiplicatively $\psi$-mixing on
`(ℝ, genGaussMeasure N)` with explicit geometric rate
`r ↦ (16 / genKuzminRate N) * genKuzminRate N ^ r`. -/
theorem isPsiMixing_genGaussDigit {N : ℕ} (hN : 1 ≤ N) :
    ProbabilityTheory.IsPsiMixing
      (fun j x ↦ (genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[j] x)).toNat)
      (genGaussMeasure (N : ℝ))
      (fun r ↦ (16 / genKuzminRate N) * genKuzminRate N ^ r) := by
  rw [ProbabilityTheory.isPsiMixing_iff]
  intro a b c d hab hbc hcd A B hA hB
  let X : ℕ → ℝ → ℕ :=
    fun j x ↦ (genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[j] x)).toNat
  have hX_meas := measurable_toNat_genGaussDigit_iterate N
  have hblk_A : TauCeti.Probability.blockSigma X (Icc a b) ≤ genDigitSigmaAlgebra N (b + 1) := by
    rw [TauCeti.Probability.blockSigma_le_iff]; intro j hj
    exact Measurable.of_comap_le (le_iSup
      (fun i : Fin (b + 1) ↦ MeasurableSpace.comap (X i.val) inferInstance)
      ⟨j, Nat.lt_succ_of_le hj.2⟩)
  have hblk_B : TauCeti.Probability.blockSigma X (Icc c d) ≤
      MeasurableSpace.comap ((genGaussMap (N : ℝ))^[c]) inferInstance := by
    rw [TauCeti.Probability.blockSigma_le_iff]; intro j hj
    have hcomp : X j = X (j - c) ∘ (genGaussMap (N : ℝ))^[c] := by
      ext x; dsimp only [Function.comp_def, X]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj.1]
    rw [hcomp]; exact (hX_meas (j - c)).comp (Measurable.of_comap_le le_rfl)
  obtain ⟨B₀, hB₀_meas, rfl⟩ := MeasurableSpace.measurableSet_comap.mp (hblk_B _ hB)
  have hB₀_eq : (genGaussMeasure (N : ℝ)).real ((genGaussMap (N : ℝ))^[c] ⁻¹' B₀) =
      (genGaussMeasure (N : ℝ)).real B₀ :=
    (measurePreserving_iterate_genGaussMap hN c).measureReal_preimage hB₀_meas.nullMeasurableSet
  let k : ℕ := c - (b + 1)
  have hmix := abs_genGaussMeasure_real_genDigitSigmaAlgebra_inter_preimage_sub_le hN (b + 1) k
    (hblk_A _ hA) hB₀_meas
  rw [show b + 1 + k = c by omega, ← hB₀_eq] at hmix
  have hrate : (16 : ℝ) * genKuzminRate N ^ k =
      (16 / genKuzminRate N) * genKuzminRate N ^ (c - b) := by
    rw [show c - b = k + 1 by omega, pow_succ']
    have hpos : genKuzminRate N ≠ 0 := (genKuzminRate_pos N).ne'
    field_simp
  rwa [hrate] at hmix

/-- **Classical `N = 1` specialization**: the classical Gauss continued-fraction digits
`j x ↦ (gaussDigit (gaussMap^[j] x)).toNat` are multiplicatively $\psi$-mixing under
`gaussMeasure` with geometric rate `r ↦ (384 / 23) * (23 / 24) ^ r`. -/
theorem isPsiMixing_gaussDigit :
    ProbabilityTheory.IsPsiMixing
      (fun j x ↦ (gaussDigit ((gaussMap : ℝ → ℝ)^[j] x)).toNat)
      gaussMeasure
      (fun r ↦ (384 / 23 : ℝ) * (23 / 24 : ℝ) ^ r) := by
  have hm : (gaussMap : ℝ → ℝ) = genGaussMap ((1 : ℕ) : ℝ) := by
    ext x; rw [gaussMap_def, Nat.cast_one]
  have hd : (gaussDigit : ℝ → ℤ) = genGaussDigit ((1 : ℕ) : ℝ) := by
    ext x; rw [gaussDigit_def, Nat.cast_one]
  have hμ : gaussMeasure = genGaussMeasure ((1 : ℕ) : ℝ) := by
    rw [gaussMeasure_def, Nat.cast_one]
  have h := isPsiMixing_genGaussDigit (N := 1) le_rfl
  rw [genKuzminRate_one] at h
  have hrate : (fun r : ℕ ↦ (16 / (23 / 24 : ℝ)) * (23 / 24 : ℝ) ^ r) =
      fun r : ℕ ↦ (384 / 23 : ℝ) * (23 / 24 : ℝ) ^ r := by ext r; norm_num
  simpa only [hm, hd, hμ, hrate] using h

/-- Exact Kuzmin Lipschitz contraction rate at `N = 2`: `genKuzminRate 2 = 49 / 108`. -/
@[simp, grind =] theorem genKuzminRate_two : genKuzminRate 2 = 49 / 108 := by
  rw [genKuzminRate_def]; norm_num

/-- **Non-vacuity and concrete `N = 2` witness**: at scale `N = 2`, the contraction rate
`genKuzminRate 2 = 49 / 108` lies strictly in `(0, 1 / 2)`, the depth-`1` cylinder `(2 / 3, 1)` has
strictly positive `genGaussMeasure 2`-probability, and the digit process is $\psi$-mixing. -/
theorem genGaussDigit_psiMixing_two_witness :
    0 < genKuzminRate 2 ∧ genKuzminRate 2 < 1 / 2 ∧
      0 < (genGaussMeasure (2 : ℝ)).real (genCylinder 2 (fun _ ↦ 2) 1) ∧
      ProbabilityTheory.IsPsiMixing
        (fun j x ↦ (genGaussDigit (2 : ℝ) ((genGaussMap (2 : ℝ))^[j] x)).toNat)
        (genGaussMeasure (2 : ℝ))
        (fun r ↦ (16 / genKuzminRate 2) * genKuzminRate 2 ^ r) := by
  refine ⟨genKuzminRate_pos 2, ?_, ?_, isPsiMixing_genGaussDigit (N := 2) (by decide)⟩
  · rw [genKuzminRate_two]; norm_num
  · have ha : ∀ j, 1 ≤ j → j ≤ 1 → 2 ≤ (fun _ : ℕ ↦ 2) j := fun _ _ _ ↦ le_rfl
    have hvol : volume.real (genCylinder 2 (fun _ ↦ 2) 1) = 1 / 3 := by
      rw [volume_real_genCylinder (by decide) ha]; simp; norm_num
    have hle := volume_real_genCylinder_le_two_mul (N := 2) (by decide) ha
    rw [hvol] at hle; norm_num at hle; linarith

end DigitPsiMixing

end GenContFract
