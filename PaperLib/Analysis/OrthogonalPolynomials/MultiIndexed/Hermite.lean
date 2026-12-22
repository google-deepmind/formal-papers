module

public import PaperLib.Analysis.ODE.CrumDarboux
public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import PaperLib.Analysis.OrthogonalPolynomials.SturmLiouvilleDarboux
public import PaperLib.Analysis.OrthogonalPolynomials.Hermite
public import TauCeti.RingTheory.Polynomial.HasseWronskian

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Multi-Indexed (Exceptional) Hermite Polynomials

Gómez-Ullate–Kamran–Milson exceptional (multi-indexed) Hermite polynomials constructed via
Wronskian Darboux–Crum transformations on the harmonic-oscillator eigenfunctions of the
physicists' Hermite polynomials.

## Main declarations

* Partitions & seed indices: `Polynomial.IsDecreasingPartition`, `Polynomial.IsEvenPartition`,
  `Polynomial.isEvenPartition_pair`, `Polynomial.not_isEvenPartition_one_one_one`,
  `Polynomial.partitionSeedDeg`, `Polynomial.strictMono_partitionSeedDeg`,
  `Polynomial.injective_partitionSeedDeg`, `Polynomial.length_le_sum_of_isDecreasingPartition`,
  `Polynomial.partitionSeedDeg_one_one`, `Polynomial.partitionSeedDeg_pair`.
* Wronskian polynomials & analytic bridge: `Polynomial.physicistsHermiteTuple`,
  `Polynomial.exceptionalHermiteDenomPoly`, `Polynomial.exceptionalHermiteDenomPolyR`,
  `Polynomial.exceptionalHermitePolyBySeed`, `Polynomial.exceptionalHermitePolyBySeedR`,
  `Polynomial.exceptionalHermitePoly`, `Polynomial.exceptionalHermitePolyR`,
  `Polynomial.eval_exceptionalHermiteDenomPolyR_eq_analyticWronskian`,
  `Polynomial.eval_exceptionalHermitePolyBySeedR_eq_analyticWronskian`,
  `Polynomial.exceptionalHermiteDenomPolyR_ne_zero`,
  `Polynomial.exceptionalHermitePolyBySeedR_ne_zero`,
  `Polynomial.exceptionalHermitePolyBySeedR_eq_zero_of_mem_range`.
* Differential equation: `Polynomial.hermiteOscillatorEigen`,
  `Polynomial.schrodingerOp_hermiteOscillatorEigen`, `Polynomial.exceptionalHermite_cleared_ode`,
  `Polynomial.exceptionalHermitePolyR_cleared_ode`, `Polynomial.exceptionalHermite_ode_at`,
  `Polynomial.sturmLiouvilleAnalyticOp_exceptionalHermite`.
* Weight, Lagrange–Green & orthogonality: `Polynomial.exceptionalHermiteWeight`,
  `Polynomial.hasDerivAt_exceptionalHermiteWeight`,
  `Polynomial.hasDerivAt_exceptionalHermite_lagrange_green`,
  `Polynomial.integrable_exceptionalHermite_mul_weight`,
  `Polynomial.integral_exceptionalHermite_mul_weight_eq_zero`.
* Two-part even partitions, `λ = [1, 1]`, and non-even root witnesses:
  `Polynomial.exceptionalHermiteDenomPoly_pair_succ`,
  `Polynomial.exceptionalHermiteDenomPolyR_pair_pos`,
  `Polynomial.exceptionalHermiteDenomPolyR_pair_ne_zero`,
  `Polynomial.integral_exceptionalHermite_pair_mul_weight_eq_zero`,
  `Polynomial.exceptionalHermiteDenomPoly_one_one`,
  `Polynomial.exceptionalHermiteDenomPolyR_one_one_pos`,
  `Polynomial.exceptionalHermitePoly_one_one_zero`,
  `Polynomial.exceptionalHermitePoly_one_one_one`,
  `Polynomial.exceptionalHermitePoly_one_one_two`,
  `Polynomial.exceptionalHermitePoly_one_one_succ_succ`,
  `Polynomial.exceptionalHermitePoly_one_one_three`,
  `Polynomial.exceptionalHermitePoly_one_one_four`,
  `Polynomial.integral_exceptionalHermite_one_one_three_four_eq_zero`,
  `Polynomial.exceptionalHermiteDenomPoly_two_one`,
  `Polynomial.eval_zero_exceptionalHermiteDenomPolyR_two_one`,
  `Polynomial.exceptionalHermiteDenomPoly_one_one_one`,
  `Polynomial.eval_zero_exceptionalHermiteDenomPolyR_one_one_one`.

## Scope

This module develops the cleared and pointwise exceptional Hermite ODEs, the Sturm–Liouville
eigenvalue equation, the Pearson equation, Lagrange–Green antiderivative, integrability, and
weighted `L²`-orthogonality (`integral_exceptionalHermite_mul_weight_eq_zero`) for arbitrary
decreasing partitions `lam` assuming real-line nonvanishing
`(hH : ∀ r, (exceptionalHermiteDenomPolyR lam).eval r ≠ 0)`, together with unconditional
real-line positivity and orthogonality for `[]` and every two-part even partition `[a, a]`
(`0 < a`) and explicit root-at-zero witnesses for `[2, 1]` and odd-length `[1, 1, 1]`.

Unconditional real-line positivity (`exceptionalHermiteDenomPolyR_pos_of_isEvenPartition`) and
unconditional `IsEvenPartition`-indexed orthogonality for even partitions of arbitrary rank
(including `|λ| ≥ 4`) are proved in
`PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.HermitePositivity`.

## References

* Özlem Yeşiltaş, Aynur Özcan, *Spin and Pseudo-Spin Symmetries in Radial Dirac Equation and
  Exceptional Hermite Polynomials*, arXiv:2107.13644 (2021) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset Filter MeasureTheory Set
open scoped ContDiff Matrix Nat Topology

namespace Polynomial

/-! ### 1. Partitions and Seed Degree Sequences -/

section Partitions

/-- A partition represented as a decreasing list of positive natural numbers. -/
def IsDecreasingPartition (lam : List ℕ) : Prop :=
  (∀ a ∈ lam, 0 < a) ∧ lam.IsChain (· ≥ ·)

/-- Definitional expansion of `Polynomial.IsDecreasingPartition`. -/
theorem isDecreasingPartition_def (lam : List ℕ) :
    IsDecreasingPartition lam = ((∀ a ∈ lam, 0 < a) ∧ lam.IsChain (· ≥ ·)) := (rfl)

@[simp, grind =]
theorem isDecreasingPartition_iff (lam : List ℕ) :
    IsDecreasingPartition lam ↔ (∀ a ∈ lam, 0 < a) ∧ lam.IsChain (· ≥ ·) := (Iff.rfl)

/-- The empty partition `[]` is a decreasing partition. -/
theorem isDecreasingPartition_nil : IsDecreasingPartition [] := by
  simp [isDecreasingPartition_iff]

/-- The two-part partition `[1, 1]` is a decreasing partition. -/
theorem isDecreasingPartition_one_one : IsDecreasingPartition [1, 1] := by
  simp [isDecreasingPartition_iff]

/-- The two-part partition `[2, 1]` is a decreasing partition. -/
theorem isDecreasingPartition_two_one : IsDecreasingPartition [2, 1] := by
  simp [isDecreasingPartition_iff]

/-- An even (Krein–Adler) partition: a decreasing partition of even length whose parts come in
adjacent equal pairs `lam[2k] = lam[2k + 1]`. -/
def IsEvenPartition (lam : List ℕ) : Prop :=
  IsDecreasingPartition lam ∧ Even lam.length ∧
    ∀ k, 2 * k + 1 < lam.length → lam[2 * k]? = lam[2 * k + 1]?

/-- Definitional expansion of `Polynomial.IsEvenPartition`. -/
theorem isEvenPartition_def (lam : List ℕ) :
    IsEvenPartition lam = (IsDecreasingPartition lam ∧ Even lam.length ∧
      ∀ k, 2 * k + 1 < lam.length → lam[2 * k]? = lam[2 * k + 1]?) := (rfl)

@[simp, grind =]
theorem isEvenPartition_iff (lam : List ℕ) :
    IsEvenPartition lam ↔ IsDecreasingPartition lam ∧ Even lam.length ∧
      ∀ k, 2 * k + 1 < lam.length → lam[2 * k]? = lam[2 * k + 1]? := (Iff.rfl)

/-- The empty partition `[]` is an even partition. -/
theorem isEvenPartition_nil : IsEvenPartition [] := by
  simp [isEvenPartition_iff]

/-- Every two-part partition `[a, a]` with `0 < a` is an even partition. -/
theorem isEvenPartition_pair {a : ℕ} (ha : 0 < a) : IsEvenPartition [a, a] := by
  refine ⟨⟨fun b hb ↦ ?_, by simp⟩, by simp, fun k hk ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact ha
  · have hk0 : k = 0 := by simp at hk; omega
    subst hk0; rfl

/-- The partition `[1, 1]` is an even partition. -/
theorem isEvenPartition_one_one : IsEvenPartition [1, 1] :=
  isEvenPartition_pair Nat.zero_lt_one

/-- The decreasing partition `[2, 1]` is not an even partition. -/
theorem not_isEvenPartition_two_one : ¬ IsEvenPartition [2, 1] := by
  intro h
  have h01 := h.2.2 0 (by simp)
  simp at h01

/-- The odd-length partition `[1, 1, 1]` is not an even partition (despite matching its first two
parts). -/
theorem not_isEvenPartition_one_one_one : ¬ IsEvenPartition [1, 1, 1] := by
  intro h
  have hev : Even ([1, 1, 1] : List ℕ).length := h.2.1
  exact absurd hev (by decide)

/-- The `j`-th Wronskian seed degree `k_j = lam.reverse[j] + j` associated to `lam`. -/
def partitionSeedDeg (lam : List ℕ) (j : Fin lam.length) : ℕ :=
  lam.reverse[j.val]'(by simp) + j.val

/-- Definitional expansion of `Polynomial.partitionSeedDeg`. -/
theorem partitionSeedDeg_def (lam : List ℕ) (j : Fin lam.length) :
    partitionSeedDeg lam j = lam.reverse[j.val]'(by simp) + j.val := (rfl)

/-- For any decreasing partition `lam`, the seed degree map `j ↦ partitionSeedDeg lam j` is
strictly increasing. -/
theorem strictMono_partitionSeedDeg {lam : List ℕ} (hlam : IsDecreasingPartition lam) :
    StrictMono (partitionSeedDeg lam) := by
  intro i j hij
  have hpair : lam.Pairwise (· ≥ ·) := List.isChain_iff_pairwise.mp hlam.2
  have hrev : lam.reverse.Pairwise (· ≤ ·) := List.pairwise_reverse.mpr hpair
  have hle : lam.reverse[i.val]'(by simp) ≤ lam.reverse[j.val]'(by simp) :=
    List.pairwise_iff_getElem.mp hrev i.val j.val (by simp) (by simp) hij
  rw [partitionSeedDeg_def, partitionSeedDeg_def]
  omega

/-- Injectivity of `partitionSeedDeg lam` for any decreasing partition `lam`. -/
theorem injective_partitionSeedDeg {lam : List ℕ} (hlam : IsDecreasingPartition lam) :
    Function.Injective (partitionSeedDeg lam) :=
  (strictMono_partitionSeedDeg hlam).injective

/-- Every seed degree of a decreasing partition `lam` is strictly positive. -/
theorem partitionSeedDeg_pos {lam : List ℕ} (hlam : IsDecreasingPartition lam)
    (j : Fin lam.length) : 0 < partitionSeedDeg lam j := by
  rw [partitionSeedDeg_def]
  have hmem : lam.reverse[j.val]'(by simp) ∈ lam :=
    List.mem_reverse.mp (List.getElem_mem _)
  have hpos := hlam.1 _ hmem
  omega

/-- For any decreasing partition `lam` (every part `≥ 1`), `lam.length ≤ lam.sum`. -/
theorem length_le_sum_of_isDecreasingPartition {lam : List ℕ}
    (hlam : IsDecreasingPartition lam) : lam.length ≤ lam.sum := by
  suffices h : ∀ l : List ℕ, (∀ a ∈ l, 0 < a) → l.length ≤ l.sum from h lam hlam.1
  intro l hl
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : 0 < a := hl a (by simp)
    have ih' := ih fun b hb ↦ hl b (by simp [hb])
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Explicit seed degree sequence `![a, a + 1]` for any two-part partition `[a, a]`. -/
theorem partitionSeedDeg_pair (a : ℕ) : partitionSeedDeg [a, a] = ![a, a + 1] := by
  ext j; fin_cases j <;> rfl

/-- Explicit seed degree sequence `![1, 2]` for `lam = [1, 1]`. -/
theorem partitionSeedDeg_one_one : partitionSeedDeg [1, 1] = ![1, 2] :=
  partitionSeedDeg_pair 1

end Partitions

/-! ### 2. Exceptional Hermite Wronskian Polynomials and Analytic Bridge -/

section WronskianPolys

/-- Tuple of physicists' Hermite polynomials `H_{k_j}` indexed by `partitionSeedDeg lam`. -/
def physicistsHermiteTuple (lam : List ℕ) : Fin lam.length → ℤ[X] :=
  fun j ↦ physicistsHermite (partitionSeedDeg lam j)

/-- Definitional expansion of `Polynomial.physicistsHermiteTuple`. -/
theorem physicistsHermiteTuple_def (lam : List ℕ) :
    physicistsHermiteTuple lam = fun j ↦ physicistsHermite (partitionSeedDeg lam j) := (rfl)

/-- Entrywise evaluation of `Polynomial.physicistsHermiteTuple`. -/
@[simp, grind =]
theorem physicistsHermiteTuple_apply (lam : List ℕ) (j : Fin lam.length) :
    physicistsHermiteTuple lam j = physicistsHermite (partitionSeedDeg lam j) := (rfl)

/-- Integer Wronskian denominator polynomial `W(H_{k_0}, ..., H_{k_{r-1}}) ∈ ℤ[X]`. -/
def exceptionalHermiteDenomPoly (lam : List ℕ) : ℤ[X] :=
  (derivative' : Derivation ℤ ℤ[X] ℤ[X]).wronskian (physicistsHermiteTuple lam)

/-- Definitional expansion of `Polynomial.exceptionalHermiteDenomPoly`. -/
theorem exceptionalHermiteDenomPoly_def (lam : List ℕ) :
    exceptionalHermiteDenomPoly lam =
      (derivative' : Derivation ℤ ℤ[X] ℤ[X]).wronskian (physicistsHermiteTuple lam) := (rfl)

/-- Denominator polynomial of the empty partition `[]` is `1`. -/
@[simp, grind =]
theorem exceptionalHermiteDenomPoly_nil : exceptionalHermiteDenomPoly [] = 1 := by
  rw [exceptionalHermiteDenomPoly_def, Derivation.wronskian_empty]

/-- Real Wronskian denominator polynomial
`(exceptionalHermiteDenomPoly lam).map (Int.castRingHom ℝ)`. -/
def exceptionalHermiteDenomPolyR (lam : List ℕ) : ℝ[X] :=
  (exceptionalHermiteDenomPoly lam).map (Int.castRingHom ℝ)

/-- Definitional expansion of `Polynomial.exceptionalHermiteDenomPolyR`. -/
theorem exceptionalHermiteDenomPolyR_def (lam : List ℕ) :
    exceptionalHermiteDenomPolyR lam =
      (exceptionalHermiteDenomPoly lam).map (Int.castRingHom ℝ) := (rfl)

/-- Real denominator polynomial of the empty partition `[]` is `1`. -/
@[simp, grind =]
theorem exceptionalHermiteDenomPolyR_nil : exceptionalHermiteDenomPolyR [] = 1 := by
  simp [exceptionalHermiteDenomPolyR_def]

/-- Integer exceptional Hermite Wronskian polynomial `W(H_{k_0}, ..., H_{k_{r-1}}, H_m) ∈ ℤ[X]`
parametrized by seed degree `m`. -/
def exceptionalHermitePolyBySeed (lam : List ℕ) (m : ℕ) : ℤ[X] :=
  (derivative' : Derivation ℤ ℤ[X] ℤ[X]).wronskian
    (Fin.snoc (physicistsHermiteTuple lam) (physicistsHermite m))

/-- Definitional expansion of `Polynomial.exceptionalHermitePolyBySeed`. -/
theorem exceptionalHermitePolyBySeed_def (lam : List ℕ) (m : ℕ) :
    exceptionalHermitePolyBySeed lam m =
      (derivative' : Derivation ℤ ℤ[X] ℤ[X]).wronskian
        (Fin.snoc (physicistsHermiteTuple lam) (physicistsHermite m)) := (rfl)

/-- Real exceptional Hermite polynomial parametrized by seed degree `m`. -/
def exceptionalHermitePolyBySeedR (lam : List ℕ) (m : ℕ) : ℝ[X] :=
  (exceptionalHermitePolyBySeed lam m).map (Int.castRingHom ℝ)

/-- Definitional expansion of `Polynomial.exceptionalHermitePolyBySeedR`. -/
theorem exceptionalHermitePolyBySeedR_def (lam : List ℕ) (m : ℕ) :
    exceptionalHermitePolyBySeedR lam m =
      (exceptionalHermitePolyBySeed lam m).map (Int.castRingHom ℝ) := (rfl)

/-- Integer degree-indexed exceptional Hermite polynomial `H_{λ, n} ∈ ℤ[X]` with seed degree
`m = n + lam.length - lam.sum` (exact whenever `lam.sum ≤ n + lam.length`). -/
def exceptionalHermitePoly (lam : List ℕ) (n : ℕ) : ℤ[X] :=
  exceptionalHermitePolyBySeed lam (n + lam.length - lam.sum)

/-- Definitional expansion of `Polynomial.exceptionalHermitePoly`. -/
theorem exceptionalHermitePoly_def (lam : List ℕ) (n : ℕ) :
    exceptionalHermitePoly lam n =
      exceptionalHermitePolyBySeed lam (n + lam.length - lam.sum) := (rfl)

/-- Real degree-indexed exceptional Hermite polynomial `H_{λ, n} ∈ ℝ[X]`. -/
def exceptionalHermitePolyR (lam : List ℕ) (n : ℕ) : ℝ[X] :=
  (exceptionalHermitePoly lam n).map (Int.castRingHom ℝ)

/-- Definitional expansion of `Polynomial.exceptionalHermitePolyR`. -/
theorem exceptionalHermitePolyR_def (lam : List ℕ) (n : ℕ) :
    exceptionalHermitePolyR lam n = (exceptionalHermitePoly lam n).map (Int.castRingHom ℝ) := (rfl)

/-- Bridge expressing `exceptionalHermitePolyR lam n` via `exceptionalHermitePolyBySeedR`. -/
theorem exceptionalHermitePolyR_eq_bySeedR (lam : List ℕ) (n : ℕ) :
    exceptionalHermitePolyR lam n =
      exceptionalHermitePolyBySeedR lam (n + lam.length - lam.sum) := (rfl)

private lemma wronskian_int_map_real {m : ℕ} (g : Fin m → ℤ[X]) :
    ((derivative' : Derivation ℤ ℤ[X] ℤ[X]).wronskian g).map (Int.castRingHom ℝ) =
      (derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
        (fun j ↦ (g j).map (Int.castRingHom ℝ)) := by
  rw [Derivation.wronskian_def, Derivation.wronskian_def, ← coe_mapRingHom, RingHom.map_det]
  congr 1; ext i j
  simp [Matrix.map, coe_mapRingHom, coe_derivative', iterate_derivative_map]

private lemma deriv_iterate_eval_poly (k : ℕ) (p : ℝ[X]) (x : ℝ) :
    deriv^[k] (fun t ↦ p.eval t) x = (derivative^[k] p).eval x := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply,
      show deriv (fun t ↦ p.eval t) = fun t ↦ p.derivative.eval t from
        _root_.funext fun t ↦ (p.hasDerivAt t).deriv,
      ih, Function.iterate_succ_apply]

private lemma eval_wronskian_real_eq_analyticWronskian {m : ℕ} (g : Fin m → ℝ[X]) (x : ℝ) :
    ((derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian g).eval x =
      ODE.analyticWronskian (fun j t ↦ (g j).eval t) x := by
  rw [Derivation.wronskian_def, ODE.analyticWronskian_def, ODE.analyticWronskianMatrix_def,
    ← coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j
  simp [Matrix.map, coe_evalRingHom, coe_derivative', deriv_iterate_eval_poly]

/-- Factorial–Hasse Wronskian bridge for the exceptional Hermite denominator polynomial `H_λ`. -/
theorem prod_factorial_mul_hasseWronskian_physicistsHermiteTuple (lam : List ℕ) :
    (∏ k : Fin lam.length, ((k : ℕ).factorial : ℤ[X])) *
        hasseWronskian (physicistsHermiteTuple lam) =
      exceptionalHermiteDenomPoly lam :=
  prod_factorial_mul_hasseWronskian (physicistsHermiteTuple lam)

/-- Factorial–Hasse Wronskian bridge for `exceptionalHermitePolyBySeed lam m`. -/
theorem prod_factorial_mul_hasseWronskian_snoc (lam : List ℕ) (m : ℕ) :
    (∏ k : Fin (lam.length + 1), ((k : ℕ).factorial : ℤ[X])) *
        hasseWronskian (Fin.snoc (physicistsHermiteTuple lam) (physicistsHermite m)) =
      exceptionalHermitePolyBySeed lam m :=
  prod_factorial_mul_hasseWronskian _

/-- Analytic Wronskian evaluation identity for `exceptionalHermiteDenomPolyR lam`. -/
theorem eval_exceptionalHermiteDenomPolyR_eq_analyticWronskian (lam : List ℕ) (x : ℝ) :
    (exceptionalHermiteDenomPolyR lam).eval x =
      ODE.analyticWronskian (fun j t ↦ (physicistsHermiteR (partitionSeedDeg lam j)).eval t) x := by
  rw [exceptionalHermiteDenomPolyR_def, exceptionalHermiteDenomPoly_def, wronskian_int_map_real,
    eval_wronskian_real_eq_analyticWronskian]
  rfl

/-- Analytic Wronskian evaluation identity for `exceptionalHermitePolyBySeedR lam m`. -/
theorem eval_exceptionalHermitePolyBySeedR_eq_analyticWronskian (lam : List ℕ) (m : ℕ) (x : ℝ) :
    (exceptionalHermitePolyBySeedR lam m).eval x =
      ODE.analyticWronskian
        (Fin.snoc (fun j t ↦ (physicistsHermiteR (partitionSeedDeg lam j)).eval t)
          (fun t ↦ (physicistsHermiteR m).eval t)) x := by
  rw [exceptionalHermitePolyBySeedR_def, exceptionalHermitePolyBySeed_def, wronskian_int_map_real,
    eval_wronskian_real_eq_analyticWronskian]
  congr 1; ext j t
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [physicistsHermiteR_def]
  · simp [physicistsHermiteTuple_apply, physicistsHermiteR_def]

/-- Nonvanishing in `ℝ[X]` of the denominator polynomial `H_λ` for any decreasing partition. -/
theorem exceptionalHermiteDenomPolyR_ne_zero {lam : List ℕ} (hlam : IsDecreasingPartition lam) :
    exceptionalHermiteDenomPolyR lam ≠ 0 := by
  let g : Fin lam.length → ℝ[X] := fun j ↦ physicistsHermiteR (partitionSeedDeg lam j)
  have hprod : (∏ k : Fin lam.length, ((k : ℕ).factorial : ℝ[X])) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr k.val.factorial_ne_zero
  have hhw : hasseWronskian g ≠ 0 := hasseWronskian_ne_zero_of_injective_natDegree
    (fun l ↦ physicistsHermiteR_ne_zero _) (by
      intro i j hij
      simp only [g, natDegree_physicistsHermiteR] at hij
      exact injective_partitionSeedDeg hlam hij)
  have hwr : (derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian g ≠ 0 := by
    rw [← prod_factorial_mul_hasseWronskian g]
    exact mul_ne_zero hprod hhw
  rwa [exceptionalHermiteDenomPolyR_def, exceptionalHermiteDenomPoly_def, wronskian_int_map_real]

/-- Nonvanishing in `ℝ[X]` of `exceptionalHermitePolyBySeedR lam m` whenever `m` is not a seed
degree of `lam`. -/
theorem exceptionalHermitePolyBySeedR_ne_zero {lam : List ℕ} (hlam : IsDecreasingPartition lam)
    {m : ℕ} (hm : m ∉ Set.range (partitionSeedDeg lam)) :
    exceptionalHermitePolyBySeedR lam m ≠ 0 := by
  let g : Fin (lam.length + 1) → ℝ[X] :=
    Fin.snoc (fun j ↦ physicistsHermiteR (partitionSeedDeg lam j)) (physicistsHermiteR m)
  have hinj_deg : Function.Injective (fun l ↦ (g l).natDegree) := by
    intro a b hab
    refine Fin.lastCases (fun b hab ↦ ?_) (fun i b hab ↦ ?_) a b hab
    · refine Fin.lastCases (fun _ ↦ rfl) (fun j hab ↦ ?_) b hab
      simp only [g, Fin.snoc_last, Fin.snoc_castSucc, natDegree_physicistsHermiteR] at hab
      exact absurd ⟨j, hab.symm⟩ hm
    · refine Fin.lastCases (fun hab ↦ ?_) (fun j hab ↦ ?_) b hab
      · simp only [g, Fin.snoc_castSucc, Fin.snoc_last, natDegree_physicistsHermiteR] at hab
        exact absurd ⟨i, hab⟩ hm
      · simp only [g, Fin.snoc_castSucc, natDegree_physicistsHermiteR] at hab
        exact congrArg Fin.castSucc (injective_partitionSeedDeg hlam hab)
  have hne : ∀ l, g l ≠ 0 :=
    Fin.lastCases (by simpa [g] using physicistsHermiteR_ne_zero m)
      fun j ↦ by simpa [g] using physicistsHermiteR_ne_zero _
  have hprod : (∏ k : Fin (lam.length + 1), ((k : ℕ).factorial : ℝ[X])) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr k.val.factorial_ne_zero
  have hwr : (derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian g ≠ 0 := by
    rw [← prod_factorial_mul_hasseWronskian g]
    exact mul_ne_zero hprod (hasseWronskian_ne_zero_of_injective_natDegree hne hinj_deg)
  rw [exceptionalHermitePolyBySeedR_def, exceptionalHermitePolyBySeed_def, wronskian_int_map_real]
  convert hwr using 2
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [g, physicistsHermiteR_def]

/-- Vanishing of `exceptionalHermitePolyBySeed lam m` in `ℤ[X]` when `m` belongs to the seed
degree range of `lam`. -/
theorem exceptionalHermitePolyBySeed_eq_zero_of_mem_range (lam : List ℕ) {m : ℕ}
    (hm : m ∈ Set.range (partitionSeedDeg lam)) :
    exceptionalHermitePolyBySeed lam m = 0 := by
  obtain ⟨j₀, rfl⟩ := hm
  rw [exceptionalHermitePolyBySeed_def, Derivation.wronskian_def]
  exact Matrix.det_zero_of_column_eq (Fin.castSucc_ne_last j₀) fun i ↦ by
    simp [Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last]

/-- Vanishing of `exceptionalHermitePolyBySeedR lam m` in `ℝ[X]` when `m` belongs to the seed
degree range of `lam`. -/
theorem exceptionalHermitePolyBySeedR_eq_zero_of_mem_range (lam : List ℕ) {m : ℕ}
    (hm : m ∈ Set.range (partitionSeedDeg lam)) :
    exceptionalHermitePolyBySeedR lam m = 0 := by
  rw [exceptionalHermitePolyBySeedR_def, exceptionalHermitePolyBySeed_eq_zero_of_mem_range lam hm,
    Polynomial.map_zero]

end WronskianPolys

/-! ### 3. Harmonic Oscillator Eigenfunctions and Exceptional Hermite ODE -/

section DifferentialEquation

/-- The `k`-th harmonic-oscillator eigenfunction `exp(-x^2 / 2) * H_k(x)`. -/
def hermiteOscillatorEigen (k : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / 2) * (physicistsHermiteR k).eval x

/-- Definitional expansion of `Polynomial.hermiteOscillatorEigen`. -/
theorem hermiteOscillatorEigen_def (k : ℕ) (x : ℝ) :
    hermiteOscillatorEigen k x = Real.exp (-x ^ 2 / 2) * (physicistsHermiteR k).eval x := (rfl)

/-- Ground-state evaluation `hermiteOscillatorEigen 0 x = Real.exp (-x ^ 2 / 2)`. -/
@[simp, grind =]
theorem hermiteOscillatorEigen_zero (x : ℝ) :
    hermiteOscillatorEigen 0 x = Real.exp (-x ^ 2 / 2) := by
  simp [hermiteOscillatorEigen_def]

private lemma contDiff_exp_neg_half_sq : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) :=
  Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const 2)

private lemma contDiff_poly_eval (p : ℝ[X]) : ContDiff ℝ ⊤ (fun t : ℝ ↦ p.eval t) := by
  rw [show (fun t : ℝ ↦ p.eval t) = fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * t ^ i from _root_.funext fun t ↦ p.eval_eq_sum_range t]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

private lemma hasDerivAt_exp_neg_half_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
    simpa using (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by ring)
  simpa [mul_comm] using h1.exp

private lemma eval_physicistsHermiteR_ode (k : ℕ) (x : ℝ) :
    (physicistsHermiteR k).derivative.derivative.eval x -
      2 * x * (physicistsHermiteR k).derivative.eval x +
      2 * (k : ℝ) * (physicistsHermiteR k).eval x = 0 := by
  have h := congrArg (eval x) (physicistsHermiteR_ode k)
  simp only [eval_add, eval_mul, eval_neg, eval_ofNat, eval_X, eval_C, eval_zero] at h
  linear_combination h

/-- The harmonic-oscillator Schrödinger eigenvalue equation for `hermiteOscillatorEigen`:
`(-d^2/dx^2 + x^2) ψ_k(x) = (2k + 1) ψ_k(x)`. -/
theorem schrodingerOp_hermiteOscillatorEigen (k : ℕ) (x : ℝ) :
    ODE.schrodingerOp (fun t ↦ t ^ 2) (hermiteOscillatorEigen k) x =
      (2 * (k : ℝ) + 1) * hermiteOscillatorEigen k x := by
  let u : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / 2)
  let p := physicistsHermiteR k
  have hd1 : deriv (fun t ↦ u t * p.eval t) =
      fun t ↦ u t * (p.derivative.eval t - t * p.eval t) := _root_.funext fun t ↦ by
    rw [((hasDerivAt_exp_neg_half_sq t).fun_mul (p.hasDerivAt t)).deriv]; dsimp [u]; ring
  have hd2 : deriv (deriv (fun t ↦ u t * p.eval t)) x =
      u x * (p.derivative.derivative.eval x - 2 * x * p.derivative.eval x +
        (x ^ 2 - 1) * p.eval x) := by
    rw [hd1]
    have hp1 : HasDerivAt (fun t : ℝ ↦ p.derivative.eval t - t * p.eval t)
        (p.derivative.derivative.eval x - (p.eval x + x * p.derivative.eval x)) x := by
      simpa using (p.derivative.hasDerivAt x).fun_sub ((hasDerivAt_id x).fun_mul (p.hasDerivAt x))
    rw [((hasDerivAt_exp_neg_half_sq x).fun_mul hp1).deriv]; dsimp [u]; ring
  rw [ODE.schrodingerOp_def, show hermiteOscillatorEigen k = fun t ↦ u t * p.eval t from rfl, hd2]
  dsimp [u, p]
  linear_combination -Real.exp (-x ^ 2 / 2) * eval_physicistsHermiteR_ode k x

private lemma analyticWronskian_hermiteOscillatorTuple (lam : List ℕ) (x : ℝ) :
    ODE.analyticWronskian (fun j ↦ hermiteOscillatorEigen (partitionSeedDeg lam j)) x =
      Real.exp (-x ^ 2 / 2) ^ lam.length * (exceptionalHermiteDenomPolyR lam).eval x := by
  rw [eval_exceptionalHermiteDenomPolyR_eq_analyticWronskian]
  exact ODE.analyticWronskian_mul_left (contDiff_exp_neg_half_sq.contDiffAt.of_le le_top)
    fun j ↦ (contDiff_poly_eval _).contDiffAt.of_le le_top

private lemma analyticWronskian_hermiteOscillatorTuple_snoc (lam : List ℕ) (m : ℕ) (x : ℝ) :
    ODE.analyticWronskian
        (Fin.snoc (fun j ↦ hermiteOscillatorEigen (partitionSeedDeg lam j))
          (hermiteOscillatorEigen m)) x =
      Real.exp (-x ^ 2 / 2) ^ (lam.length + 1) *
        (exceptionalHermitePolyBySeedR lam m).eval x := by
  rw [eval_exceptionalHermitePolyBySeedR_eq_analyticWronskian]
  have hfn : Fin.snoc (fun j ↦ hermiteOscillatorEigen (partitionSeedDeg lam j))
      (hermiteOscillatorEigen m) =
      fun j t ↦ Real.exp (-t ^ 2 / 2) *
        Fin.snoc (α := fun _ ↦ ℝ → ℝ)
          (fun i s ↦ (physicistsHermiteR (partitionSeedDeg lam i)).eval s)
          (fun s ↦ (physicistsHermiteR m).eval s) j t := by
    ext j t
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [hermiteOscillatorEigen_def]
  rw [hfn]
  refine ODE.analyticWronskian_mul_left (contDiff_exp_neg_half_sq.contDiffAt.of_le le_top)
    (Fin.lastCases ?_ fun i ↦ ?_)
  · simpa only [Fin.snoc_last] using
      (contDiff_poly_eval (physicistsHermiteR m)).contDiffAt.of_le le_top
  · simpa only [Fin.snoc_castSucc] using
      (contDiff_poly_eval (physicistsHermiteR (partitionSeedDeg lam i))).contDiffAt.of_le le_top

private lemma exists_Ioo_prefix_wronskians_ne_zero {lam : List ℕ}
    (hlam : IsDecreasingPartition lam) :
    ∀ (k : ℕ) (hk : k ≤ lam.length),
      ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
        ∀ x ∈ Set.Ioo a b, ∀ (r : ℕ) (hr : r ≤ k),
          ODE.analyticWronskian
            (fun i : Fin r ↦ hermiteOscillatorEigen
              (partitionSeedDeg lam (Fin.castLE (hr.trans hk) i))) x ≠ 0 := by
  let ψ : Fin lam.length → ℝ → ℝ := fun j ↦ hermiteOscillatorEigen (partitionSeedDeg lam j)
  let Eψ : Fin lam.length → ℝ := fun j ↦ 2 * (partitionSeedDeg lam j : ℝ) + 1
  have hEinj : Function.Injective Eψ := fun i j hij ↦ by
    have hcast : (partitionSeedDeg lam i : ℝ) = (partitionSeedDeg lam j : ℝ) := by
      dsimp [Eψ] at hij; linarith
    exact injective_partitionSeedDeg hlam (Nat.cast_injective hcast)
  have hnz : ∀ (j : Fin lam.length) (c d : ℝ), 0 ≤ c → c < d → d ≤ 1 →
      ¬ EqOn (ψ j) 0 (Ioo c d) := by
    intro j c d _ hcd _ heq
    have h0 : physicistsHermiteR (partitionSeedDeg lam j) = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite hcd).mono fun x hx ↦ by
        have h := heq hx
        simp only [ψ, hermiteOscillatorEigen_def, Pi.zero_apply, mul_eq_zero, Real.exp_ne_zero,
          false_or] at h
        exact h)
    exact physicistsHermiteR_ne_zero _ h0
  intro k; induction k with
  | zero =>
    intro _
    exact ⟨0, 1, le_rfl, zero_lt_one, le_rfl,
      fun _ _ r hr ↦ by obtain rfl := Nat.eq_zero_of_le_zero hr; simp⟩
  | succ k ih =>
    intro hk1
    obtain ⟨a, b, ha, hab, hb, hprev⟩ := ih (Nat.le_of_succ_le hk1)
    have hnot := ODE.not_eqOn_zero_analyticWronskian_of_distinct_energies (a := 0) (b := 1)
      (U := fun t ↦ t ^ 2) (ψ := ψ) (Eψ := Eψ)
      (fun j _ _ ↦ ((contDiff_exp_neg_half_sq.mul (contDiff_poly_eval _)).contDiffAt.of_le
        le_top).contDiffWithinAt)
      (fun j x _ ↦ schrodingerOp_hermiteOscillatorEigen (partitionSeedDeg lam j) x)
      hEinj hnz (k + 1) hk1 a b ha hab hb
    obtain ⟨x₀, hx₀, hW₀⟩ : ∃ x₀ ∈ Ioo a b, ODE.analyticWronskian
        (fun i : Fin (k + 1) ↦ ψ (Fin.castLE hk1 i)) x₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hnot fun x hx ↦ hall x hx
    obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp
      (((ODE.contDiffAt_analyticWronskian (n := 0) fun _ ↦
        (contDiff_exp_neg_half_sq.mul (contDiff_poly_eval _)).contDiffAt.of_le
          le_top).continuousAt).eventually_ne hW₀)
    let δ' := min δ (min (x₀ - a) (b - x₀))
    have hδ'pos : 0 < δ' := lt_min hδpos (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))
    have ha' : a ≤ x₀ - δ' := by
      linarith [le_trans (min_le_right δ _) (min_le_left (x₀ - a) (b - x₀))]
    have hb' : x₀ + δ' ≤ b := by
      linarith [le_trans (min_le_right δ _) (min_le_right (x₀ - a) (b - x₀))]
    refine ⟨x₀ - δ', x₀ + δ', le_trans ha ha', by linarith, le_trans hb' hb, fun x hx r hr ↦ ?_⟩
    rcases eq_or_lt_of_le hr with rfl | hlt
    · exact hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hδ'le : δ' ≤ δ := min_le_left _ _
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    · exact hprev x (Set.Ioo_subset_Ioo ha' hb' hx) r (Nat.lt_succ_iff.mp hlt)

/-- **Cleared differential equation** in `ℝ[X]` for exceptional Hermite polynomials:
`H * P'' - 2 * (X * H + H') * P' + (H'' + 2 * X * H' + (2m - 2 * lam.length) * H) * P = 0`. -/
theorem exceptionalHermite_cleared_ode {lam : List ℕ} (hlam : IsDecreasingPartition lam) (m : ℕ) :
    let H := exceptionalHermiteDenomPolyR lam
    let P := exceptionalHermitePolyBySeedR lam m
    H * P.derivative.derivative - 2 * (X * H + H.derivative) * P.derivative +
      (H.derivative.derivative + 2 * X * H.derivative +
        C (2 * (m : ℝ) - 2 * (lam.length : ℝ)) * H) * P = 0 := by
  dsimp only
  let H := exceptionalHermiteDenomPolyR lam
  let P := exceptionalHermitePolyBySeedR lam m
  let r := lam.length
  let ψ : Fin r → ℝ → ℝ := fun j ↦ hermiteOscillatorEigen (partitionSeedDeg lam j)
  let phi : ℝ → ℝ := hermiteOscillatorEigen m
  let phi0 : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / 2)
  obtain ⟨a, b, _, hab, _, hW⟩ := exists_Ioo_prefix_wronskians_ne_zero hlam r le_rfl
  refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite hab).mono fun x hx ↦ ?_)
  have hWx : ODE.analyticWronskian ψ x ≠ 0 := by simpa [ψ] using hW x hx r le_rfl
  have hHx : H.eval x ≠ 0 := fun h0 ↦
    hWx (by simpa [ψ, r, H, h0] using analyticWronskian_hermiteOscillatorTuple lam x)
  have hphi0x : phi0 x ≠ 0 := Real.exp_ne_zero _
  have heig := ODE.schrodingerOp_crumTransform (U := fun t ↦ t ^ 2)
    (Eψ := fun j ↦ 2 * (partitionSeedDeg lam j : ℝ) + 1) (E := 2 * (m : ℝ) + 1)
    (fun j ↦ (contDiff_exp_neg_half_sq.mul (contDiff_poly_eval _)).contDiffAt.of_le le_top)
    ((contDiff_exp_neg_half_sq.mul (contDiff_poly_eval _)).contDiffAt.of_le le_top)
    (fun j ↦ Eventually.of_forall fun t ↦ schrodingerOp_hermiteOscillatorEigen _ t)
    (Eventually.of_forall fun t ↦ schrodingerOp_hermiteOscillatorEigen m t) (hW x hx)
  have hpot : ODE.crumPotential (fun t ↦ t ^ 2) ψ x =
      ODE.darbouxPotential (fun t ↦ t ^ 2 + 2 * (r : ℝ)) (fun t ↦ H.eval t) x := by
    let g₀ : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / 2) ^ r
    have hg₀_eq : g₀ = fun t ↦ Real.exp (-(r : ℝ) * t ^ 2 / 2) := _root_.funext fun t ↦ by
      dsimp [g₀]; rw [← Real.exp_natCast_mul]; congr 1; ring
    have hg₀_cd : ContDiffAt ℝ 2 g₀ x := by
      rw [hg₀_eq]
      exact (Real.contDiff_exp.comp
        (((contDiff_const.mul (contDiff_id.pow 2)).div_const 2))).contDiffAt.of_le le_top
    have hg₀_log : deriv (deriv (fun t ↦ Real.log |g₀ t|)) x = -(r : ℝ) := by
      have h1 : (fun t ↦ Real.log |g₀ t|) = fun t ↦ -(r : ℝ) * t ^ 2 / 2 := _root_.funext fun t ↦ by
        rw [hg₀_eq, abs_of_pos (Real.exp_pos _), Real.log_exp]
      have h2 : deriv (fun t ↦ -(r : ℝ) * t ^ 2 / 2) = fun t ↦ -(r : ℝ) * t :=
        _root_.funext fun t ↦
          ((((hasDerivAt_pow 2 t).const_mul (-(r : ℝ))).div_const 2).congr_deriv (by ring)).deriv
      rw [h1, h2]
      exact ((hasDerivAt_id x).const_mul (-(r : ℝ))).congr_deriv (by ring) |>.deriv
    have hW_eq : ODE.analyticWronskian ψ = fun t ↦ g₀ t * H.eval t :=
      _root_.funext fun t ↦ analyticWronskian_hermiteOscillatorTuple lam t
    rw [ODE.crumPotential_def, ODE.darbouxPotential_def, hW_eq,
      ODE.deriv_deriv_log_abs_mul hg₀_cd ((contDiff_poly_eval H).contDiffAt.of_le le_top)
        (pow_ne_zero _ (Real.exp_ne_zero _)) hHx, hg₀_log]
    ring
  have htr_ev : ODE.crumTransform ψ phi =ᶠ[𝓝 x] fun t ↦ (phi0 t / H.eval t) * P.eval t :=
    (H.continuous.continuousAt.eventually_ne hHx).mono fun t ht ↦ by
      simp only [ODE.crumTransform_def, ψ, phi, analyticWronskian_hermiteOscillatorTuple_snoc,
        analyticWronskian_hermiteOscillatorTuple, phi0, H, P, r]
      rw [pow_succ']
      field_simp [ht, Real.exp_ne_zero (-t ^ 2 / 2)]
  change ODE.schrodingerOp (ODE.crumPotential (fun t ↦ t ^ 2) ψ) (ODE.crumTransform ψ phi) x =
      (2 * (m : ℝ) + 1) * ODE.crumTransform ψ phi x at heig
  rw [ODE.schrodingerOp_congr hpot htr_ev, htr_ev.eq_of_nhds] at heig
  have hgauge := ODE.schrodingerOp_gauge_div_comp_eq (U := fun t ↦ t ^ 2 + 2 * (r : ℝ))
    (φ₀ := phi0) (η := id) (Ξ := fun t ↦ H.eval t) (P := fun t ↦ P.eval t)
    (contDiff_exp_neg_half_sq.contDiffAt.of_le le_top)
    (contDiff_id.contDiffAt.of_le le_top)
    ((contDiff_poly_eval H).contDiffAt.of_le le_top)
    ((contDiff_poly_eval P).contDiffAt.of_le le_top) hphi0x hHx
  have hUphi0 : ODE.schrodingerOp (fun t ↦ t ^ 2 + 2 * (r : ℝ)) phi0 x =
      (2 * (r : ℝ) + 1) * phi0 x := by
    have h0 := schrodingerOp_hermiteOscillatorEigen 0 x
    rw [show hermiteOscillatorEigen 0 = phi0 from _root_.funext hermiteOscillatorEigen_zero] at h0
    simp only [ODE.schrodingerOp_def, Nat.cast_zero, mul_zero, zero_add, one_mul] at h0 ⊢
    linear_combination h0
  have hd_phi0 : deriv phi0 x = -x * phi0 x := (hasDerivAt_exp_neg_half_sq x).deriv
  have hd_id : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := deriv_id''
  have hd_P : deriv (fun t ↦ P.eval t) x = P.derivative.eval x := (P.hasDerivAt x).deriv
  have hdd_P : deriv (deriv (fun t ↦ P.eval t)) x = P.derivative.derivative.eval x := by
    simpa using deriv_iterate_eval_poly 2 P x
  have hd_H : deriv (fun t ↦ H.eval t) x = H.derivative.eval x := (H.hasDerivAt x).deriv
  have hdd_H : deriv (deriv (fun t ↦ H.eval t)) x = H.derivative.derivative.eval x := by
    simpa using deriv_iterate_eval_poly 2 H x
  simp only [id_eq] at hgauge
  rw [heig, hUphi0, hd_phi0, hd_P, hdd_P, hd_H, hdd_H,
    show deriv (id : ℝ → ℝ) x = 1 from congrFun hd_id x,
    show deriv (deriv (id : ℝ → ℝ)) x = 0 from by rw [hd_id, deriv_const']] at hgauge
  have hpt : (2 * (m : ℝ) + 1) * P.eval x =
      (phi0 x / H.eval x)⁻¹ * ((2 * (m : ℝ) + 1) * ((phi0 x / H.eval x) * P.eval x)) := by
    field_simp [hphi0x, hHx]
  rw [← hpt] at hgauge
  field_simp [hphi0x, hHx] at hgauge
  simp only [Set.mem_ofPred_eq, IsRoot, eval_add, eval_sub, eval_mul, eval_ofNat, eval_X, eval_C]
  dsimp only [H, P, r] at hgauge ⊢
  linear_combination hgauge

/-- **Cleared differential equation** in `ℝ[X]` for degree-indexed exceptional Hermite
polynomials `exceptionalHermitePolyR lam n` whenever `lam.sum ≤ n + lam.length`. -/
theorem exceptionalHermitePolyR_cleared_ode {lam : List ℕ} (hlam : IsDecreasingPartition lam)
    {n : ℕ} (hn : lam.sum ≤ n + lam.length) :
    let H := exceptionalHermiteDenomPolyR lam
    let P := exceptionalHermitePolyR lam n
    H * P.derivative.derivative - 2 * (X * H + H.derivative) * P.derivative +
      (H.derivative.derivative + 2 * X * H.derivative +
        C (2 * (n : ℝ) - 2 * (lam.sum : ℝ)) * H) * P = 0 := by
  have h := exceptionalHermite_cleared_ode hlam (n + lam.length - lam.sum)
  have hcast : ((n + lam.length - lam.sum : ℕ) : ℝ) =
      (n : ℝ) + (lam.length : ℝ) - (lam.sum : ℝ) := by
    rw [Nat.cast_sub hn]; push_cast; ring
  dsimp only at h ⊢
  rw [hcast] at h
  rw [show 2 * ((n : ℝ) + (lam.length : ℝ) - (lam.sum : ℝ)) - 2 * (lam.length : ℝ) =
      2 * (n : ℝ) - 2 * (lam.sum : ℝ) by ring] at h
  simpa only [exceptionalHermitePolyR_eq_bySeedR] using h

/-- Pointwise exceptional Hermite differential equation at any point `r` with `H(r) ≠ 0`. -/
theorem exceptionalHermite_ode_at {lam : List ℕ} (hlam : IsDecreasingPartition lam) (m : ℕ)
    {r : ℝ} (hr : (exceptionalHermiteDenomPolyR lam).eval r ≠ 0) :
    let H := exceptionalHermiteDenomPolyR lam
    let P := exceptionalHermitePolyBySeedR lam m
    P.derivative.derivative.eval r -
      2 * (r + H.derivative.eval r / H.eval r) * P.derivative.eval r +
      ((H.derivative.derivative.eval r + 2 * r * H.derivative.eval r) / H.eval r +
        2 * ((m : ℝ) - (lam.length : ℝ))) * P.eval r = 0 := by
  dsimp only
  have h := congrArg (eval r) (exceptionalHermite_cleared_ode hlam m)
  simp only [eval_add, eval_sub, eval_mul, eval_ofNat, eval_X, eval_C, eval_zero] at h
  field_simp [hr]
  linear_combination h

/-- Sturm–Liouville eigenvalue form of the exceptional Hermite differential equation for
`exceptionalHermitePolyBySeedR lam m`. -/
theorem sturmLiouvilleAnalyticOp_exceptionalHermiteBySeed {lam : List ℕ}
    (hlam : IsDecreasingPartition lam) (m : ℕ) {x : ℝ}
    (hx : (exceptionalHermiteDenomPolyR lam).eval x ≠ 0) :
    let H := exceptionalHermiteDenomPolyR lam
    let q := fun t : ℝ ↦ -2 * (t + H.derivative.eval t / H.eval t)
    let r₀ := fun t : ℝ ↦
      (H.derivative.derivative.eval t + 2 * t * H.derivative.eval t) / H.eval t -
        2 * (lam.sum : ℝ)
    sturmLiouvilleAnalyticOp 1 q r₀ (fun t ↦ (exceptionalHermitePolyBySeedR lam m).eval t) x =
      -(2 * ((m : ℝ) - (lam.length : ℝ) + (lam.sum : ℝ))) *
        (exceptionalHermitePolyBySeedR lam m).eval x := by
  dsimp only
  let P := exceptionalHermitePolyBySeedR lam m
  have hd1 : deriv (fun t ↦ P.eval t) x = P.derivative.eval x := (P.hasDerivAt x).deriv
  have hd2 : deriv (deriv (fun t ↦ P.eval t)) x = P.derivative.derivative.eval x := by
    simpa using deriv_iterate_eval_poly 2 P x
  rw [sturmLiouvilleAnalyticOp_def, Pi.one_apply, one_mul, hd1, hd2]
  linear_combination exceptionalHermite_ode_at hlam m hx

/-- Sturm–Liouville eigenvalue form of the exceptional Hermite differential equation:
`L(P_n)(x) = -(2n) P_n(x)` wherever `H(x) ≠ 0`. -/
theorem sturmLiouvilleAnalyticOp_exceptionalHermite {lam : List ℕ}
    (hlam : IsDecreasingPartition lam) {n : ℕ} (hn : lam.sum ≤ n + lam.length) {x : ℝ}
    (hx : (exceptionalHermiteDenomPolyR lam).eval x ≠ 0) :
    let H := exceptionalHermiteDenomPolyR lam
    let q := fun t : ℝ ↦ -2 * (t + H.derivative.eval t / H.eval t)
    let r₀ := fun t : ℝ ↦
      (H.derivative.derivative.eval t + 2 * t * H.derivative.eval t) / H.eval t -
        2 * (lam.sum : ℝ)
    sturmLiouvilleAnalyticOp 1 q r₀ (fun t ↦ (exceptionalHermitePolyR lam n).eval t) x =
      -(2 * (n : ℝ)) * (exceptionalHermitePolyR lam n).eval x := by
  dsimp only
  have h := sturmLiouvilleAnalyticOp_exceptionalHermiteBySeed hlam (n + lam.length - lam.sum) hx
  dsimp only at h
  have hcast : ((n + lam.length - lam.sum : ℕ) : ℝ) - (lam.length : ℝ) + (lam.sum : ℝ) =
      (n : ℝ) := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [hcast] at h
  simpa only [exceptionalHermitePolyR_eq_bySeedR] using h

end DifferentialEquation

/-! ### 4. Exceptional Hermite Weight, Lagrange–Green Identity, and Orthogonality -/

section WeightAndOrthogonality

/-- The exceptional Hermite orthogonality weight `W_λ(r) = exp(-r^2) / H_λ(r)^2`. -/
def exceptionalHermiteWeight (lam : List ℕ) (r : ℝ) : ℝ :=
  Real.exp (-r ^ 2) / ((exceptionalHermiteDenomPolyR lam).eval r) ^ 2

/-- Definitional expansion of `Polynomial.exceptionalHermiteWeight`. -/
theorem exceptionalHermiteWeight_def (lam : List ℕ) (r : ℝ) :
    exceptionalHermiteWeight lam r =
      Real.exp (-r ^ 2) / ((exceptionalHermiteDenomPolyR lam).eval r) ^ 2 := (rfl)

/-- Nonnegativity of `exceptionalHermiteWeight lam r` everywhere on `ℝ`. -/
theorem exceptionalHermiteWeight_nonneg (lam : List ℕ) (r : ℝ) :
    0 ≤ exceptionalHermiteWeight lam r := by
  rw [exceptionalHermiteWeight_def]; positivity

/-- Strict positivity of `exceptionalHermiteWeight lam r` wherever `H_λ(r) ≠ 0`. -/
theorem exceptionalHermiteWeight_pos {lam : List ℕ} {r : ℝ}
    (hr : (exceptionalHermiteDenomPolyR lam).eval r ≠ 0) :
    0 < exceptionalHermiteWeight lam r := by
  rw [exceptionalHermiteWeight_def]
  exact div_pos (Real.exp_pos _) (sq_pos_of_ne_zero hr)

/-- Pearson differential equation for the exceptional Hermite weight:
`W_λ'(r) = -2 (r + H_λ'(r) / H_λ(r)) W_λ(r)` wherever `H_λ(r) ≠ 0`. -/
theorem hasDerivAt_exceptionalHermiteWeight {lam : List ℕ} {r : ℝ}
    (hr : (exceptionalHermiteDenomPolyR lam).eval r ≠ 0) :
    HasDerivAt (exceptionalHermiteWeight lam)
      (-2 * (r + (exceptionalHermiteDenomPolyR lam).derivative.eval r /
        (exceptionalHermiteDenomPolyR lam).eval r) * exceptionalHermiteWeight lam r) r := by
  let H := exceptionalHermiteDenomPolyR lam
  have hnum : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (-2 * r * Real.exp (-r ^ 2)) r := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-(2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).fun_neg
    simpa [mul_comm, mul_assoc, mul_left_comm] using h1.exp
  have hden : HasDerivAt (fun t : ℝ ↦ (H.eval t) ^ 2)
      (2 * H.eval r * H.derivative.eval r) r := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using (H.hasDerivAt r).fun_pow 2
  have hdiv := hnum.fun_div hden (pow_ne_zero 2 hr)
  refine hdiv.congr_deriv ?_
  rw [exceptionalHermiteWeight_def]
  dsimp only [H]
  field_simp [hr]
  ring

/-- Pointwise Lagrange–Green antiderivative identity for exceptional Hermite polynomials:
wherever `H_λ(r) ≠ 0` and `m₁ ≠ m₂`, the derivative of
`W_λ * (P₁ * P₂' - P₁' * P₂) / (2 * (m₁ - m₂))` at `r` equals `P₁(r) * P₂(r) * W_λ(r)`. -/
theorem hasDerivAt_exceptionalHermite_lagrange_green {lam : List ℕ}
    (hlam : IsDecreasingPartition lam) {m₁ m₂ : ℕ} (hm : m₁ ≠ m₂) {r : ℝ}
    (hr : (exceptionalHermiteDenomPolyR lam).eval r ≠ 0) :
    let W := exceptionalHermiteWeight lam
    let P₁ := exceptionalHermitePolyBySeedR lam m₁
    let P₂ := exceptionalHermitePolyBySeedR lam m₂
    HasDerivAt
      (fun t ↦ W t * (P₁.eval t * P₂.derivative.eval t - P₁.derivative.eval t * P₂.eval t) /
        (2 * ((m₁ : ℝ) - m₂)))
      (P₁.eval r * P₂.eval r * W r) r := by
  dsimp only
  let H := exceptionalHermiteDenomPolyR lam
  let W := exceptionalHermiteWeight lam
  let P₁ := exceptionalHermitePolyBySeedR lam m₁
  let P₂ := exceptionalHermitePolyBySeedR lam m₂
  let q := fun t : ℝ ↦ -2 * (t + H.derivative.eval t / H.eval t)
  let r₀ := fun t : ℝ ↦
    (H.derivative.derivative.eval t + 2 * t * H.derivative.eval t) / H.eval t -
      2 * (lam.sum : ℝ)
  have hpW : HasDerivAt (fun t ↦ (1 : ℝ → ℝ) t * W t) (q r * W r) r := by
    simpa [one_mul, q, H, W] using hasDerivAt_exceptionalHermiteWeight hr
  have hd₁ : (deriv fun t ↦ P₁.eval t) = fun t ↦ P₁.derivative.eval t :=
    _root_.funext fun t ↦ (P₁.hasDerivAt t).deriv
  have hd₂ : (deriv fun t ↦ P₂.eval t) = fun t ↦ P₂.derivative.eval t :=
    _root_.funext fun t ↦ (P₂.hasDerivAt t).deriv
  have hgreen := hasDerivAt_pearson_wronskian (r := r₀) hpW
    (P₁.hasDerivAt r).differentiableAt
    (by rw [hd₁]; exact (P₁.derivative.hasDerivAt r).differentiableAt)
    (P₂.hasDerivAt r).differentiableAt
    (by rw [hd₂]; exact (P₂.derivative.hasDerivAt r).differentiableAt)
  have heig₁ := sturmLiouvilleAnalyticOp_exceptionalHermiteBySeed hlam m₁ hr
  have heig₂ := sturmLiouvilleAnalyticOp_exceptionalHermiteBySeed hlam m₂ hr
  dsimp only at heig₁ heig₂
  have hm_ne : (m₁ : ℝ) - m₂ ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hm)
  refine ((hgreen.neg.div_const (2 * ((m₁ : ℝ) - m₂))).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [Pi.neg_apply, Pi.one_apply, one_mul, hd₁, hd₂, W, P₁, P₂]
    ring
  · rw [heig₁, heig₂]
    dsimp only [P₁, P₂, W]
    field_simp [hm_ne]
    ring

private lemma exists_pos_le_eval_sq_of_forall_ne_zero {H : ℝ[X]} (hH : ∀ r : ℝ, H.eval r ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, c ≤ (H.eval r) ^ 2 := by
  obtain ⟨r₀, hr₀⟩ := H.exists_forall_norm_le
  refine ⟨(H.eval r₀) ^ 2, sq_pos_of_ne_zero (hH r₀), fun r ↦ ?_⟩
  have hle : |H.eval r₀| ≤ |H.eval r| := by simpa [Real.norm_eq_abs] using hr₀ r
  rw [← sq_abs (H.eval r₀), ← sq_abs (H.eval r)]
  exact sq_le_sq' (by linarith [abs_nonneg (H.eval r₀)]) hle

/-- Every polynomial multiplied by `exceptionalHermiteWeight lam` is Lebesgue integrable on `ℝ`
whenever `exceptionalHermiteDenomPolyR lam` has no real roots. -/
theorem integrable_poly_mul_exceptionalHermiteWeight {lam : List ℕ}
    (hH : ∀ r : ℝ, (exceptionalHermiteDenomPolyR lam).eval r ≠ 0) (Q : ℝ[X]) :
    Integrable (fun r : ℝ ↦ Q.eval r * exceptionalHermiteWeight lam r) volume := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_le_eval_sq_of_forall_ne_zero hH
  have hgauss : Integrable (fun r : ℝ ↦ c⁻¹ * |Q.eval r * Real.exp (-r ^ 2)|) volume :=
    (TauCeti.integrable_eval_mul_exp_neg_sq Q).abs.const_mul c⁻¹
  have hcont : Continuous (fun r : ℝ ↦ Q.eval r * exceptionalHermiteWeight lam r) :=
    Q.continuous.mul ((Real.continuous_exp.comp (continuous_pow 2).neg).div
      ((exceptionalHermiteDenomPolyR lam).continuous.pow 2) fun r ↦ pow_ne_zero 2 (hH r))
  refine hgauss.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
  have hsq_pos : 0 < ((exceptionalHermiteDenomPolyR lam).eval r) ^ 2 := sq_pos_of_ne_zero (hH r)
  rw [exceptionalHermiteWeight_def, Real.norm_eq_abs, abs_mul,
    abs_of_pos (div_pos (Real.exp_pos _) hsq_pos),
    show |Q.eval r| * (Real.exp (-r ^ 2) / ((exceptionalHermiteDenomPolyR lam).eval r) ^ 2) =
      |Q.eval r * Real.exp (-r ^ 2)| / ((exceptionalHermiteDenomPolyR lam).eval r) ^ 2 by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]; ring]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) hc_pos (hc_le r)).trans_eq (by ring)

/-- Integrability of any product of two exceptional Hermite polynomials against
`exceptionalHermiteWeight lam` on `ℝ` whenever `H_λ` has no real roots. -/
theorem integrable_exceptionalHermite_mul_weight {lam : List ℕ}
    (hH : ∀ r : ℝ, (exceptionalHermiteDenomPolyR lam).eval r ≠ 0) (n₁ n₂ : ℕ) :
    Integrable
      (fun r : ℝ ↦ (exceptionalHermitePolyR lam n₁).eval r *
        (exceptionalHermitePolyR lam n₂).eval r * exceptionalHermiteWeight lam r) volume := by
  simpa only [eval_mul, mul_assoc] using
    integrable_poly_mul_exceptionalHermiteWeight hH
      (exceptionalHermitePolyR lam n₁ * exceptionalHermitePolyR lam n₂)

private lemma tendsto_eval_mul_exp_neg_sq_atTop (Q : ℝ[X]) :
    Tendsto (fun t : ℝ ↦ Q.eval t * Real.exp (-t ^ 2)) atTop (𝓝 0) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simpa [add_mul] using hp.add hq
  | monomial n c =>
    have hpow : Tendsto (fun t : ℝ ↦ t ^ n * Real.exp (-t ^ 2)) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := fun t : ℝ ↦ t ^ n * Real.exp (-t)) (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) n),
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
          (pow_nonneg (by linarith) n)) (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
    simpa [mul_assoc] using hpow.const_mul c

private lemma tendsto_eval_mul_exp_neg_sq_atBot (Q : ℝ[X]) :
    Tendsto (fun t : ℝ ↦ Q.eval t * Real.exp (-t ^ 2)) atBot (𝓝 0) := by
  have h := (tendsto_eval_mul_exp_neg_sq_atTop (Q.comp (-X))).comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def] using h

/-- **Weighted orthogonality** of exceptional Hermite polynomials by seed degree whenever
`H_λ` has no real roots. -/
theorem integral_exceptionalHermiteBySeed_mul_weight_eq_zero {lam : List ℕ}
    (hlam : IsDecreasingPartition lam)
    (hH : ∀ r : ℝ, (exceptionalHermiteDenomPolyR lam).eval r ≠ 0)
    {m₁ m₂ : ℕ} (hm : m₁ ≠ m₂) :
    ∫ r : ℝ, (exceptionalHermitePolyBySeedR lam m₁).eval r *
      (exceptionalHermitePolyBySeedR lam m₂).eval r * exceptionalHermiteWeight lam r = 0 := by
  let H := exceptionalHermiteDenomPolyR lam
  let W := exceptionalHermiteWeight lam
  let P₁ := exceptionalHermitePolyBySeedR lam m₁
  let P₂ := exceptionalHermitePolyBySeedR lam m₂
  let f : ℝ → ℝ := fun r ↦ P₁.eval r * P₂.eval r * W r
  let Q : ℝ[X] := P₁ * P₂.derivative - P₁.derivative * P₂
  let d : ℝ := 2 * ((m₁ : ℝ) - m₂)
  let G : ℝ → ℝ := fun t ↦
    W t * (P₁.eval t * P₂.derivative.eval t - P₁.derivative.eval t * P₂.eval t) / d
  have hint : Integrable f volume := by
    simpa only [f, eval_mul, mul_assoc] using
      integrable_poly_mul_exceptionalHermiteWeight hH (P₁ * P₂)
  have hcont : Continuous f :=
    (P₁.continuous.mul P₂.continuous).mul ((Real.continuous_exp.comp (continuous_pow 2).neg).div
      (H.continuous.pow 2) fun r ↦ pow_ne_zero 2 (hH r))
  have hderiv : ∀ r : ℝ, HasDerivAt G (f r) r :=
    fun r ↦ hasDerivAt_exceptionalHermite_lagrange_green hlam hm (hH r)
  have hftc : ∀ R : ℝ, ∫ r in (-R)..R, f r = G R - G (-R) := fun R ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      (hcont.intervalIntegrable (-R) R)
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_le_eval_sq_of_forall_ne_zero hH
  have hG_bound : ∀ t : ℝ, ‖G t‖ ≤ (|d| * c)⁻¹ * ‖Q.eval t * Real.exp (-t ^ 2)‖ := fun t ↦ by
    have hd_ne : d ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Nat.cast_injective.ne hm))
    have hsq_pos : 0 < (H.eval t) ^ 2 := sq_pos_of_ne_zero (hH t)
    have hG_eq : G t = (Q.eval t * Real.exp (-t ^ 2)) / (d * (H.eval t) ^ 2) := by
      simp only [G, Q, W, H, exceptionalHermiteWeight_def, eval_sub, eval_mul]
      field_simp
    rw [hG_eq, Real.norm_eq_abs, abs_div, ← Real.norm_eq_abs (Q.eval t * Real.exp (-t ^ 2)),
      abs_mul, abs_of_pos hsq_pos, div_eq_mul_inv, mul_comm (|d| * c)⁻¹ _]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (mul_pos (abs_pos.mpr hd_ne) hc_pos)
        (mul_le_mul_of_nonneg_left (hc_le t) (abs_nonneg d))) (norm_nonneg _)
  have hG_top : Tendsto G atTop (𝓝 0) :=
    squeeze_zero_norm hG_bound (by
      simpa using (tendsto_eval_mul_exp_neg_sq_atTop Q).norm.const_mul (|d| * c)⁻¹)
  have hG_bot : Tendsto G atBot (𝓝 0) :=
    squeeze_zero_norm hG_bound (by
      simpa using (tendsto_eval_mul_exp_neg_sq_atBot Q).norm.const_mul (|d| * c)⁻¹)
  have hlim₁ : Tendsto (fun R : ℝ ↦ ∫ r in (-R)..R, f r) atTop (𝓝 (∫ r : ℝ, f r)) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hlim₂ : Tendsto (fun R : ℝ ↦ ∫ r in (-R)..R, f r) atTop (𝓝 0) := by
    simp_rw [hftc]
    simpa using hG_top.sub (hG_bot.comp tendsto_neg_atTop_atBot)
  exact tendsto_nhds_unique hlim₁ hlim₂

/-- **Weighted orthogonality** of degree-indexed exceptional Hermite polynomials whenever
`H_λ` has no real roots and `n₁ ≠ n₂` (`lam.sum ≤ n₁ + lam.length`, `lam.sum ≤ n₂ + lam.length`).
-/
theorem integral_exceptionalHermite_mul_weight_eq_zero {lam : List ℕ}
    (hlam : IsDecreasingPartition lam)
    (hH : ∀ r : ℝ, (exceptionalHermiteDenomPolyR lam).eval r ≠ 0)
    {n₁ n₂ : ℕ} (hn₁ : lam.sum ≤ n₁ + lam.length) (hn₂ : lam.sum ≤ n₂ + lam.length)
    (hne : n₁ ≠ n₂) :
    ∫ r : ℝ, (exceptionalHermitePolyR lam n₁).eval r *
      (exceptionalHermitePolyR lam n₂).eval r * exceptionalHermiteWeight lam r = 0 := by
  have hm : n₁ + lam.length - lam.sum ≠ n₂ + lam.length - lam.sum := by omega
  simpa only [exceptionalHermitePolyR_eq_bySeedR] using
    integral_exceptionalHermiteBySeed_mul_weight_eq_zero hlam hH hm

end WeightAndOrthogonality

/-! ### 5. Explicit Formulas for `λ = [1, 1]` and Non-Vanishing / Odd-Partition Witnesses -/

section ConcreteWitnesses

private lemma wronskian_two_int (f₀ f₁ : ℤ[X]) :
    (derivative' : Derivation ℤ ℤ[X] ℤ[X]).wronskian ![f₀, f₁] =
      f₀ * f₁.derivative - f₀.derivative * f₁ := by
  rw [Derivation.wronskian_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Function.iterate_zero, id_eq,
    Function.iterate_one, coe_derivative', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma wronskian_three_int (f₀ f₁ f₂ : ℤ[X]) :
    (derivative' : Derivation ℤ ℤ[X] ℤ[X]).wronskian ![f₀, f₁, f₂] =
      f₀ * (f₁.derivative * f₂.derivative.derivative - f₁.derivative.derivative * f₂.derivative) -
        f₁ * (f₀.derivative * f₂.derivative.derivative -
          f₀.derivative.derivative * f₂.derivative) +
        f₂ * (f₀.derivative * f₁.derivative.derivative -
          f₀.derivative.derivative * f₁.derivative) := by
  rw [Derivation.wronskian_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Function.iterate_zero,
    id_eq, Function.iterate_succ_apply', coe_derivative',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma wronskian_physicistsHermite_pair_succ (m : ℕ) :
    (derivative' : Derivation ℤ ℤ[X] ℤ[X]).wronskian
        ![physicistsHermite (m + 1), physicistsHermite (m + 2)] =
      2 * physicistsHermite (m + 1) ^ 2 +
        C (2 * ((m : ℤ) + 1)) *
          (derivative' : Derivation ℤ ℤ[X] ℤ[X]).wronskian
            ![physicistsHermite m, physicistsHermite (m + 1)] := by
  have hd1 := derivative_physicistsHermite_succ m
  have hd2 := derivative_physicistsHermite_succ (m + 1)
  have hrec := physicistsHermite_add_two m
  have hgen := physicistsHermite_succ_eq_two_mul_X_sub_derivative m
  have hCm : C (m : ℤ) = (m : ℤ[X]) := by simp
  rw [wronskian_two_int, wronskian_two_int, hd2, hd1, hrec]
  simp only [zsmul_eq_mul, map_mul, map_add, map_one, map_ofNat, hCm, Int.cast_mul, Int.cast_add,
    Int.cast_one, Int.cast_ofNat, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
  linear_combination (2 * ((m : ℤ[X]) + 1)) * physicistsHermite (m + 1) * hgen

/-- Consecutive-degree Wronskian recurrence for two-part even partitions `[m + 1, m + 1]`:
`H_{[m+1, m+1]} = 2 * H_{m+1}^2 + 2(m + 1) * W(H_m, H_{m+1})`. -/
theorem exceptionalHermiteDenomPoly_pair_succ (m : ℕ) :
    exceptionalHermiteDenomPoly [m + 1, m + 1] =
      2 * physicistsHermite (m + 1) ^ 2 +
        C (2 * ((m : ℤ) + 1)) *
          (derivative' : Derivation ℤ ℤ[X] ℤ[X]).wronskian
            ![physicistsHermite m, physicistsHermite (m + 1)] := by
  rw [exceptionalHermiteDenomPoly_def]
  have htup : physicistsHermiteTuple [m + 1, m + 1] =
      ![physicistsHermite (m + 1), physicistsHermite (m + 2)] := by
    ext j; fin_cases j <;> rfl
  rw [htup, wronskian_physicistsHermite_pair_succ m]

private lemma eval_wronskian_physicistsHermiteR_pair_pos (m : ℕ) (r : ℝ) :
    (2 : ℝ) ^ (m + 1) * (m.factorial : ℝ) ≤
      (((derivative' : Derivation ℤ ℤ[X] ℤ[X]).wronskian
        ![physicistsHermite m, physicistsHermite (m + 1)]).map (Int.castRingHom ℝ)).eval r := by
  induction m with
  | zero =>
    have h01 : (derivative' : Derivation ℤ ℤ[X] ℤ[X]).wronskian
        ![physicistsHermite 0, physicistsHermite 1] = 2 := by
      rw [wronskian_two_int, physicistsHermite_zero, physicistsHermite_one]
      simp only [derivative_mul, derivative_ofNat, zero_mul, derivative_X, mul_one, zero_add,
        derivative_one, one_mul, sub_zero]
    rw [h01]
    simp
  | succ m ih =>
    rw [wronskian_physicistsHermite_pair_succ m]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
      Polynomial.map_C, Int.coe_castRingHom, eval_add, eval_mul, eval_pow, eval_ofNat, eval_C]
    push_cast
    have hsq : 0 ≤ ((physicistsHermiteR (m + 1)).eval r) ^ 2 := sq_nonneg _
    have hstep :
        (2 : ℝ) * ((m : ℝ) + 1) * ((2 : ℝ) ^ (m + 1) * (m.factorial : ℝ)) ≤
          2 * ((m : ℝ) + 1) *
            (((derivative' : Derivation ℤ ℤ[X] ℤ[X]).wronskian
              ![physicistsHermite m, physicistsHermite (m + 1)]).map (Int.castRingHom ℝ)).eval r :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have hpow : (2 : ℝ) ^ (m + 1 + 1) * ((Nat.factorial (m + 1) : ℕ) : ℝ) =
        2 * ((m : ℝ) + 1) * ((2 : ℝ) ^ (m + 1) * (m.factorial : ℝ)) := by
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      ring
    rw [hpow]
    change _ ≤ 2 * ((physicistsHermiteR (m + 1)).eval r) ^ 2 + _
    linarith

/-- Unconditional global lower bound `2^(a + 1) * a! ≤ H_{[a, a]}^ℝ(r)` for every two-part even
partition `[a, a]` (`0 < a`). -/
theorem exceptionalHermiteDenomPolyR_pair_pos {a : ℕ} (ha : 0 < a) (r : ℝ) :
    (2 : ℝ) ^ (a + 1) * (a.factorial : ℝ) ≤ (exceptionalHermiteDenomPolyR [a, a]).eval r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [exceptionalHermiteDenomPolyR_def, exceptionalHermiteDenomPoly_def]
  have htup : physicistsHermiteTuple [m + 1, m + 1] =
      ![physicistsHermite (m + 1), physicistsHermite (m + 2)] := by
    ext j; fin_cases j <;> rfl
  rw [htup]
  exact eval_wronskian_physicistsHermiteR_pair_pos (m + 1) r

/-- Unconditional real-line nonvanishing of `H_{[a, a]}^ℝ` for every two-part even partition
`[a, a]` (`0 < a`). -/
theorem exceptionalHermiteDenomPolyR_pair_ne_zero {a : ℕ} (ha : 0 < a) (r : ℝ) :
    (exceptionalHermiteDenomPolyR [a, a]).eval r ≠ 0 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (a + 1) * (a.factorial : ℝ) := by positivity
  exact ne_of_gt (lt_of_lt_of_le hpos (exceptionalHermiteDenomPolyR_pair_pos ha r))

/-- Unconditional weighted `L²`-orthogonality for every two-part even partition `[a, a]` (`0 < a`)
whenever `2 * a ≤ n₁ + 2`, `2 * a ≤ n₂ + 2`, and `n₁ ≠ n₂`. -/
theorem integral_exceptionalHermite_pair_mul_weight_eq_zero {a n₁ n₂ : ℕ} (ha : 0 < a)
    (hn₁ : 2 * a ≤ n₁ + 2) (hn₂ : 2 * a ≤ n₂ + 2) (hne : n₁ ≠ n₂) :
    ∫ r : ℝ, (exceptionalHermitePolyR [a, a] n₁).eval r *
      (exceptionalHermitePolyR [a, a] n₂).eval r * exceptionalHermiteWeight [a, a] r = 0 :=
  integral_exceptionalHermite_mul_weight_eq_zero (isEvenPartition_pair ha).1
    (exceptionalHermiteDenomPolyR_pair_ne_zero ha)
    (by simp; omega) (by simp; omega) hne

/-- Explicit denominator polynomial `H_{[1, 1]} = 4 * (1 + 2 * X ^ 2)`. -/
theorem exceptionalHermiteDenomPoly_one_one :
    exceptionalHermiteDenomPoly [1, 1] = 4 * (1 + 2 * X ^ 2) := by
  rw [exceptionalHermiteDenomPoly_def]
  have htup : physicistsHermiteTuple [1, 1] = ![physicistsHermite 1, physicistsHermite 2] := by
    ext j; fin_cases j <;> rfl
  rw [htup, wronskian_two_int, physicistsHermite_one, physicistsHermite_two]
  simp only [derivative_mul, derivative_ofNat, zero_mul, derivative_X, mul_one, zero_add,
    derivative_sub, derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_ofNat]
  ring

/-- Global lower bound `4 ≤ H_{[1, 1]}^ℝ(r)` on `ℝ`. -/
theorem exceptionalHermiteDenomPolyR_one_one_pos (r : ℝ) :
    4 ≤ (exceptionalHermiteDenomPolyR [1, 1]).eval r := by
  rw [exceptionalHermiteDenomPolyR_def, exceptionalHermiteDenomPoly_one_one]
  simp only [Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X, eval_mul, eval_ofNat, eval_add, eval_one, eval_pow,
    eval_X]
  nlinarith [sq_nonneg r]

/-- Real-line nonvanishing of `H_{[1, 1]}^ℝ(r)`. -/
theorem exceptionalHermiteDenomPolyR_one_one_ne_zero (r : ℝ) :
    (exceptionalHermiteDenomPolyR [1, 1]).eval r ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (by norm_num) (exceptionalHermiteDenomPolyR_one_one_pos r))

/-- Explicit degree-0 exceptional Hermite polynomial `H_{[1, 1], 0} = 16`. -/
theorem exceptionalHermitePoly_one_one_zero : exceptionalHermitePoly [1, 1] 0 = 16 := by
  rw [exceptionalHermitePoly_def, exceptionalHermitePolyBySeed_def,
    show 0 + [1, 1].length - [1, 1].sum = 0 by simp]
  have hsnoc : Fin.snoc (physicistsHermiteTuple [1, 1]) (physicistsHermite 0) =
      ![physicistsHermite 1, physicistsHermite 2, physicistsHermite 0] := by
    ext j; fin_cases j <;> rfl
  rw [hsnoc, wronskian_three_int, physicistsHermite_one, physicistsHermite_two,
    physicistsHermite_zero]
  simp only [derivative_one, derivative_mul, derivative_ofNat, zero_mul, derivative_X, mul_one,
    zero_add, derivative_sub, derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
    derivative_zero, map_ofNat]
  ring

/-- Vanishing of the degree-1 exceptional Hermite polynomial `H_{[1, 1], 1} = 0`. -/
theorem exceptionalHermitePoly_one_one_one : exceptionalHermitePoly [1, 1] 1 = 0 := by
  rw [exceptionalHermitePoly_def]
  exact exceptionalHermitePolyBySeed_eq_zero_of_mem_range [1, 1]
    ⟨⟨0, by simp⟩, by rfl⟩

/-- Vanishing of the degree-2 exceptional Hermite polynomial `H_{[1, 1], 2} = 0`. -/
theorem exceptionalHermitePoly_one_one_two : exceptionalHermitePoly [1, 1] 2 = 0 := by
  rw [exceptionalHermitePoly_def]
  exact exceptionalHermitePolyBySeed_eq_zero_of_mem_range [1, 1]
    ⟨⟨1, by simp⟩, by rfl⟩

/-- Closed-form three-term Hermite expansion of `H_{[1, 1], n}` for `2 ≤ n`. -/
theorem exceptionalHermitePoly_one_one_succ_succ (n : ℕ) (hn : 2 ≤ n) :
    exceptionalHermitePoly [1, 1] n =
      16 * (C ((n * (n - 1) : ℕ) : ℤ) * (2 * X ^ 2 + 1) * physicistsHermite (n - 2) -
        C ((2 * n : ℕ) : ℤ) * X * physicistsHermite (n - 1) + physicistsHermite n) := by
  rw [exceptionalHermitePoly_def, exceptionalHermitePolyBySeed_def,
    show n + [1, 1].length - [1, 1].sum = n by simp]
  have hsnoc : Fin.snoc (physicistsHermiteTuple [1, 1]) (physicistsHermite n) =
      ![physicistsHermite 1, physicistsHermite 2, physicistsHermite n] := by
    ext j; fin_cases j <;> rfl
  have hd1 : (physicistsHermite n).derivative =
      C ((2 * n : ℕ) : ℤ) * physicistsHermite (n - 1) := by
    rw [derivative_physicistsHermite, zsmul_eq_mul, ← C_eq_intCast]; norm_cast
  have hd2 : (physicistsHermite n).derivative.derivative =
      C ((4 * (n * (n - 1)) : ℕ) : ℤ) * physicistsHermite (n - 2) := by
    have h2 := iterate_derivative_physicistsHermite n 2
    rw [Function.iterate_succ_apply', Function.iterate_one] at h2
    rw [h2, zsmul_eq_mul, ← C_eq_intCast]
    have hdesc : n.descFactorial 2 = n * (n - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Nat.descFactorial_succ, Nat.descFactorial_one]; simp; ring
    rw [hdesc]; push_cast; ring
  rw [hsnoc, wronskian_three_int, physicistsHermite_one, physicistsHermite_two, hd2, hd1]
  simp only [derivative_mul, derivative_ofNat, zero_mul, derivative_X, mul_one, zero_add,
    derivative_sub, derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, derivative_zero,
    Nat.cast_mul, map_mul, map_ofNat]
  ring

/-- Explicit degree-3 exceptional Hermite polynomial `H_{[1, 1], 3} = 128 X^3 + 192 X`. -/
theorem exceptionalHermitePoly_one_one_three :
    exceptionalHermitePoly [1, 1] 3 = 128 * X ^ 3 + 192 * X := by
  rw [exceptionalHermitePoly_one_one_succ_succ 3 (by decide)]
  norm_num [physicistsHermite_one, physicistsHermite_two, physicistsHermite_three]
  ring

/-- Explicit degree-4 exceptional Hermite polynomial `H_{[1, 1], 4} = 768 X^4 + 768 X^2 - 192`. -/
theorem exceptionalHermitePoly_one_one_four :
    exceptionalHermitePoly [1, 1] 4 = 768 * X ^ 4 + 768 * X ^ 2 - 192 := by
  rw [exceptionalHermitePoly_one_one_succ_succ 4 (by decide)]
  norm_num [physicistsHermite_two, physicistsHermite_three, physicistsHermite_four]
  ring

/-- Orthogonality witness for `H_{[1, 1], 3}` and `H_{[1, 1], 4}` against `W_{[1, 1]}`. -/
theorem integral_exceptionalHermite_one_one_three_four_eq_zero :
    ∫ r : ℝ, (exceptionalHermitePolyR [1, 1] 3).eval r *
      (exceptionalHermitePolyR [1, 1] 4).eval r * exceptionalHermiteWeight [1, 1] r = 0 :=
  integral_exceptionalHermite_mul_weight_eq_zero isDecreasingPartition_one_one
    exceptionalHermiteDenomPolyR_one_one_ne_zero (by simp) (by simp) (by decide)

/-- Non-even unequal-part partition denominator witness: `H_{[2, 1]} = 32 X^3`. -/
theorem exceptionalHermiteDenomPoly_two_one :
    exceptionalHermiteDenomPoly [2, 1] = 32 * X ^ 3 := by
  rw [exceptionalHermiteDenomPoly_def]
  have htup : physicistsHermiteTuple [2, 1] = ![physicistsHermite 1, physicistsHermite 3] := by
    ext j; fin_cases j <;> rfl
  rw [htup, wronskian_two_int, physicistsHermite_one, physicistsHermite_three]
  simp only [derivative_mul, derivative_ofNat, zero_mul, derivative_X, mul_one, zero_add,
    derivative_sub, derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one, map_ofNat]
  ring

/-- Non-even unequal-part partition `[2, 1]` denominator polynomial vanishes at `0`. -/
theorem eval_zero_exceptionalHermiteDenomPolyR_two_one :
    (exceptionalHermiteDenomPolyR [2, 1]).eval 0 = 0 := by
  rw [exceptionalHermiteDenomPolyR_def, exceptionalHermiteDenomPoly_two_one]
  simp

/-- Odd-length partition denominator witness: `H_{[1, 1, 1]} = 128 X^3 + 192 X`. -/
theorem exceptionalHermiteDenomPoly_one_one_one :
    exceptionalHermiteDenomPoly [1, 1, 1] = 128 * X ^ 3 + 192 * X := by
  rw [exceptionalHermiteDenomPoly_def]
  have htup : physicistsHermiteTuple [1, 1, 1] =
      Fin.snoc (physicistsHermiteTuple [1, 1]) (physicistsHermite 3) := by
    ext j; fin_cases j <;> rfl
  rw [htup, ← exceptionalHermitePolyBySeed_def]
  simpa [exceptionalHermitePoly_def] using exceptionalHermitePoly_one_one_three

/-- Odd-length partition `[1, 1, 1]` denominator polynomial vanishes at `0`. -/
theorem eval_zero_exceptionalHermiteDenomPolyR_one_one_one :
    (exceptionalHermiteDenomPolyR [1, 1, 1]).eval 0 = 0 := by
  rw [exceptionalHermiteDenomPolyR_def, exceptionalHermiteDenomPoly_one_one_one]
  simp

end ConcreteWitnesses

end Polynomial

end
