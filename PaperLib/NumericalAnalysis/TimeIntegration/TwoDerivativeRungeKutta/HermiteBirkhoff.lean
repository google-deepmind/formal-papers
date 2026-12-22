module

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import PaperLib.NumericalAnalysis.TimeIntegration.TwoDerivativeRungeKutta.Basic

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Hermite–Birkhoff Collocation Tableaus and Taylor Remainder Bounds

Hermite–Birkhoff cardinal basis polynomials $h_j^{(1)}, h_j^{(2)}$ on `s` pairwise distinct real
nodes `c : Fin s → ℝ`, degree bounds, Kronecker delta cardinality, remainder factorization and
polynomial reconstruction/uniqueness, the associated `s`-stage Hermite–Birkhoff two-derivative
collocation Butcher tableau `TwoDerivativeButcherTableau.hermiteBirkhoff` achieving maximal stage
and quadrature order `2 * s`, uniqueness among maximal-order tableaus, equidistant Lobatto
specializations (identifying `M = 1` with `tdrkLobattoHermite4Tableau`), and Banach-space Taylor
remainder error bounds for two-derivative quadrature and stage rules.

## Main declarations (in `namespace NumericalAnalysis`)

- `HermiteBirkhoff.basisDeriv`, `HermiteBirkhoff.basisValue`: Hermite–Birkhoff cardinal basis
  polynomials $h_j^{(2)}$ and $h_j^{(1)}$.
- `HermiteBirkhoff.natDegree_basisDeriv_le`, `HermiteBirkhoff.natDegree_basisDeriv_lt`,
  `HermiteBirkhoff.natDegree_basisDeriv`, `HermiteBirkhoff.natDegree_basisValue_le`,
  `HermiteBirkhoff.natDegree_basisValue_lt`: degree bounds `< 2 * s`.
- `HermiteBirkhoff.eval_basisValue_self`, `HermiteBirkhoff.eval_basisValue_of_ne`,
  `HermiteBirkhoff.eval_basisValue_eq_ite`, `HermiteBirkhoff.eval_derivative_basisValue`,
  `HermiteBirkhoff.eval_basisDeriv`, `HermiteBirkhoff.eval_derivative_basisDeriv_self`,
  `HermiteBirkhoff.eval_derivative_basisDeriv_of_ne`,
  `HermiteBirkhoff.eval_derivative_basisDeriv_eq_ite`: cardinal Kronecker delta identities.
- `HermiteBirkhoff.X_sub_C_sq_dvd_of_eval_zero`,
  `HermiteBirkhoff.prod_X_sub_C_sq_dvd_of_eval_zero`, `HermiteBirkhoff.polyReconstruct`,
  `HermiteBirkhoff.natDegree_polyReconstruct_le`, `HermiteBirkhoff.natDegree_polyReconstruct_lt`,
  `HermiteBirkhoff.eval_polyReconstruct`, `HermiteBirkhoff.eval_derivative_polyReconstruct`,
  `HermiteBirkhoff.prod_X_sub_C_sq_dvd_sub_polyReconstruct`,
  `HermiteBirkhoff.eq_polyReconstruct_of_natDegree_lt`,
  `HermiteBirkhoff.eq_of_eq_eval_and_derivative_eval`,
  `HermiteBirkhoff.existsUnique_natDegree_lt_eval_eq`: remainder factorization, polynomial
  reconstruction, and uniqueness of Hermite interpolants of degree `< 2 * s`.
- `TwoDerivativeButcherTableau.hermiteBirkhoff`: `s`-stage Hermite–Birkhoff collocation tableau.
- `TwoDerivativeButcherTableau.hermiteBirkhoff_sum_matrix_mul_eval_poly`,
  `TwoDerivativeButcherTableau.hermiteBirkhoff_sum_weights_mul_eval_poly`,
  `TwoDerivativeButcherTableau.hermiteBirkhoff_hasStageOrder`,
  `TwoDerivativeButcherTableau.hermiteBirkhoff_hasQuadratureOrder`,
  `TwoDerivativeButcherTableau.hermiteBirkhoff_isNodeConsistent`,
  `TwoDerivativeButcherTableau.hermiteBirkhoff_matrix_of_node_zero`,
  `TwoDerivativeButcherTableau.hermiteBirkhoff_matrix_eq_weights_of_node_one`,
  `TwoDerivativeButcherTableau.eq_hermiteBirkhoff_matrix_of_hasStageOrder`,
  `TwoDerivativeButcherTableau.eq_hermiteBirkhoff_weights_of_hasQuadratureOrder`,
  `TwoDerivativeButcherTableau.eq_hermiteBirkhoff_of_hasStageOrder_and_hasQuadratureOrder`,
  `TwoDerivativeButcherTableau.eq_hermiteBirkhoff_of_hasStageOrder_of_isGloballyStifflyAccurate`:
  maximal stage/quadrature order `2 * s` and characterization/uniqueness theorems.
- `TwoDerivativeButcherTableau.hermiteBirkhoff_equidistant_isInUnitInterval`,
  `TwoDerivativeButcherTableau.hermiteBirkhoff_equidistant_isExplicitStageZero`,
  `TwoDerivativeButcherTableau.hermiteBirkhoff_equidistant_isGloballyStifflyAccurate`,
  `TwoDerivativeButcherTableau.hermiteBirkhoff_equidistant_hasStageOrder`,
  `TwoDerivativeButcherTableau.hermiteBirkhoff_equidistant_hasQuadratureOrder`,
  `TwoDerivativeButcherTableau.hermiteBirkhoff_equidistant_one_eq`,
  `TwoDerivativeButcherTableau.not_hermiteBirkhoff_equidistant_one_hasQuadratureOrder_five`:
  equidistant Lobatto collocation specializations and sharpness witness.
- `TwoDerivativeButcherTableau.norm_integral_sub_quadOut_le`,
  `TwoDerivativeButcherTableau.norm_integral_sub_quadRule_le`,
  `TwoDerivativeButcherTableau.norm_integral_sub_quadOut_le_of_contDiff`,
  `TwoDerivativeButcherTableau.norm_integral_sub_quadRule_le_of_contDiff`,
  `TwoDerivativeButcherTableau.norm_integral_sub_quadRule_hermiteBirkhoff_le`,
  `TwoDerivativeButcherTableau.norm_integral_sub_quadOut_hermiteBirkhoff_le`:
  Banach-space Taylor remainder error bounds for two-derivative quadrature and stage rules.

## References

* Jochen Schütz, David C. Seal, Jonas Zeifang, *Parallel-in-time high-order multiderivative IMEX
  solvers*, arXiv:2101.07846 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace NumericalAnalysis

namespace HermiteBirkhoff

/-! ### Hermite–Birkhoff Cardinal Basis Polynomials -/

section Basis

/-- The derivative-type Hermite–Birkhoff cardinal basis polynomial
`h_j^{(2)}(x) = (x - c_j) * ℓ_j(x)^2`. -/
noncomputable def basisDeriv {s : ℕ} (c : Fin s → ℝ) (j : Fin s) : ℝ[X] :=
  (Polynomial.X - Polynomial.C (c j)) * (Lagrange.basis Finset.univ c j) ^ 2

/-- Definitional unfolding of `HermiteBirkhoff.basisDeriv`. -/
lemma basisDeriv_def {s : ℕ} (c : Fin s → ℝ) (j : Fin s) :
    basisDeriv c j =
      (Polynomial.X - Polynomial.C (c j)) * (Lagrange.basis Finset.univ c j) ^ 2 := rfl

/-- The value-type Hermite–Birkhoff cardinal basis polynomial
`h_j^{(1)}(x) = (1 - 2 ℓ_j'(c_j) (x - c_j)) * ℓ_j(x)^2`. -/
noncomputable def basisValue {s : ℕ} (c : Fin s → ℝ) (j : Fin s) : ℝ[X] :=
  (1 - Polynomial.C (2 * (Lagrange.basis Finset.univ c j).derivative.eval (c j)) *
      (Polynomial.X - Polynomial.C (c j))) *
    (Lagrange.basis Finset.univ c j) ^ 2

/-- Definitional unfolding of `HermiteBirkhoff.basisValue`. -/
lemma basisValue_def {s : ℕ} (c : Fin s → ℝ) (j : Fin s) :
    basisValue c j =
      (1 - Polynomial.C (2 * (Lagrange.basis Finset.univ c j).derivative.eval (c j)) *
          (Polynomial.X - Polynomial.C (c j))) *
        (Lagrange.basis Finset.univ c j) ^ 2 := rfl

private lemma natDegree_lagrange_basis_le {s : ℕ} (c : Fin s → ℝ) (j : Fin s) :
    (Lagrange.basis Finset.univ c j).natDegree ≤ s - 1 := by
  have hprod : (Lagrange.basis Finset.univ c j).natDegree ≤
      ∑ k ∈ Finset.univ.erase j, (Lagrange.basisDivisor (c j) (c k)).natDegree := by
    rw [Lagrange.basis]
    exact Polynomial.natDegree_prod_le _ _
  refine hprod.trans ?_
  have hle : ∑ k ∈ Finset.univ.erase j, (Lagrange.basisDivisor (c j) (c k)).natDegree ≤
      ∑ _k ∈ Finset.univ.erase j, 1 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hck : c j = c k
    · rw [hck, Lagrange.basisDivisor_self, Polynomial.natDegree_zero]
      exact zero_le_one
    · exact (Lagrange.natDegree_basisDivisor_of_ne hck).le
  simpa [Finset.card_erase_of_mem (Finset.mem_univ j)] using hle

/-- Degree bound `(basisDeriv c j).natDegree ≤ 2 * s - 1`. -/
theorem natDegree_basisDeriv_le {s : ℕ} (c : Fin s → ℝ) (j : Fin s) :
    (basisDeriv c j).natDegree ≤ 2 * s - 1 := by
  have hs : 1 ≤ s := j.pos
  have hℓ : (Lagrange.basis Finset.univ c j).natDegree ≤ s - 1 := natDegree_lagrange_basis_le c j
  have hsq : ((Lagrange.basis Finset.univ c j) ^ 2).natDegree ≤ 2 * (s - 1) :=
    (Polynomial.natDegree_pow_le).trans (by omega)
  have hlin : (Polynomial.X - Polynomial.C (c j)).natDegree ≤ 1 := by
    rw [Polynomial.natDegree_X_sub_C]
  rw [basisDeriv_def]
  exact (Polynomial.natDegree_mul_le).trans (by omega)

/-- Strict degree bound `(basisDeriv c j).natDegree < 2 * s`. -/
theorem natDegree_basisDeriv_lt {s : ℕ} (c : Fin s → ℝ) (j : Fin s) :
    (basisDeriv c j).natDegree < 2 * s :=
  (natDegree_basisDeriv_le c j).trans_lt (Nat.sub_lt (by have := j.pos; omega) Nat.zero_lt_one)

/-- Exact degree `(basisDeriv c j).natDegree = 2 * s - 1` when `c` is injective. -/
theorem natDegree_basisDeriv {s : ℕ} {c : Fin s → ℝ} (hc : Function.Injective c) (j : Fin s) :
    (basisDeriv c j).natDegree = 2 * s - 1 := by
  have hs : 1 ≤ s := j.pos
  have hℓ_ne : Lagrange.basis Finset.univ c j ≠ 0 :=
    Lagrange.basis_ne_zero hc.injOn (Finset.mem_univ j)
  have hlin_ne : Polynomial.X - Polynomial.C (c j) ≠ 0 := Polynomial.X_sub_C_ne_zero (c j)
  have hsq_ne : (Lagrange.basis Finset.univ c j) ^ 2 ≠ 0 := pow_ne_zero 2 hℓ_ne
  have hℓ_deg : (Lagrange.basis Finset.univ c j).natDegree = s - 1 := by
    simpa using Lagrange.natDegree_basis hc.injOn (Finset.mem_univ j)
  rw [basisDeriv_def, Polynomial.natDegree_mul hlin_ne hsq_ne, Polynomial.natDegree_X_sub_C,
    Polynomial.natDegree_pow, hℓ_deg]
  omega

/-- Degree bound `(basisValue c j).natDegree ≤ 2 * s - 1`. -/
theorem natDegree_basisValue_le {s : ℕ} (c : Fin s → ℝ) (j : Fin s) :
    (basisValue c j).natDegree ≤ 2 * s - 1 := by
  have hs : 1 ≤ s := j.pos
  have hℓ : (Lagrange.basis Finset.univ c j).natDegree ≤ s - 1 := natDegree_lagrange_basis_le c j
  have hsq : ((Lagrange.basis Finset.univ c j) ^ 2).natDegree ≤ 2 * (s - 1) :=
    (Polynomial.natDegree_pow_le).trans (by omega)
  have hlin : (1 - Polynomial.C (2 * (Lagrange.basis Finset.univ c j).derivative.eval (c j)) *
      (Polynomial.X - Polynomial.C (c j))).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp only [Polynomial.natDegree_one, zero_le, max_eq_right]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_sub_C])
  rw [basisValue_def]
  exact (Polynomial.natDegree_mul_le).trans (by omega)

/-- Strict degree bound `(basisValue c j).natDegree < 2 * s`. -/
theorem natDegree_basisValue_lt {s : ℕ} (c : Fin s → ℝ) (j : Fin s) :
    (basisValue c j).natDegree < 2 * s :=
  (natDegree_basisValue_le c j).trans_lt (Nat.sub_lt (by have := j.pos; omega) Nat.zero_lt_one)

/-- Value of `basisValue c j` at its own node `c j`: `(basisValue c j).eval (c j) = 1`. -/
@[simp, grind =]
theorem eval_basisValue_self {s : ℕ} {c : Fin s → ℝ} (hc : Function.Injective c) (j : Fin s) :
    (basisValue c j).eval (c j) = 1 := by
  simp [basisValue_def, Lagrange.eval_basis_self hc.injOn (Finset.mem_univ j)]

/-- Value of `basisValue c j` at any distinct index `c i` (`i ≠ j`):
`(basisValue c j).eval (c i) = 0`. -/
@[simp]
theorem eval_basisValue_of_ne {s : ℕ} {c : Fin s → ℝ} {i j : Fin s} (hij : i ≠ j) :
    (basisValue c j).eval (c i) = 0 := by
  simp [basisValue_def, Lagrange.eval_basis_of_ne hij.symm (Finset.mem_univ i)]

/-- Kronecker delta evaluation of `basisValue c j` at `c i` for injective nodes `c`. -/
theorem eval_basisValue_eq_ite {s : ℕ} {c : Fin s → ℝ} (hc : Function.Injective c)
    (i j : Fin s) :
    (basisValue c j).eval (c i) = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij; exact eval_basisValue_self hc i
  · exact eval_basisValue_of_ne hij

private lemma eval_lagrange_basis_self_sq {s : ℕ} (c : Fin s → ℝ) (j : Fin s) :
    (Lagrange.basis Finset.univ c j).eval (c j) ^ 2 =
      (Lagrange.basis Finset.univ c j).eval (c j) := by
  by_cases h : ∀ k ∈ Finset.univ.erase j, c j ≠ c k
  · have h1 : (Lagrange.basis Finset.univ c j).eval (c j) = 1 := by
      rw [Lagrange.basis, Polynomial.eval_prod]
      exact Finset.prod_eq_one fun k hk ↦ Lagrange.eval_basisDivisor_left_of_ne (h k hk)
    rw [h1, one_pow]
  · push Not at h
    obtain ⟨k, hk, hck⟩ := h
    have h0 : (Lagrange.basis Finset.univ c j).eval (c j) = 0 := by
      rw [Lagrange.basis, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hk (by simp [hck])
    rw [h0, zero_pow (by norm_num)]

/-- Derivative of `basisValue c j` vanishes at every node `c i`. -/
@[simp]
theorem eval_derivative_basisValue {s : ℕ} (c : Fin s → ℝ) (i j : Fin s) :
    (basisValue c j).derivative.eval (c i) = 0 := by
  let ℓ : ℝ[X] := Lagrange.basis Finset.univ c j
  have hder : (basisValue c j).derivative =
      -(Polynomial.C (2 * ℓ.derivative.eval (c j)) * ℓ ^ 2) +
        (1 - Polynomial.C (2 * ℓ.derivative.eval (c j)) * (Polynomial.X - Polynomial.C (c j))) *
          (2 * ℓ * ℓ.derivative) := by
    rw [basisValue_def]
    change ((1 - Polynomial.C (2 * ℓ.derivative.eval (c j)) * (Polynomial.X - Polynomial.C (c j))) *
        ℓ ^ 2).derivative = _
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub,
      Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one, Polynomial.derivative_pow]
    simp only [Nat.cast_ofNat, map_ofNat]
    ring
  rw [hder]
  by_cases hij : i = j
  · subst hij
    simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_ofNat, sub_self, mul_zero, sub_zero, one_mul]
    dsimp only [ℓ]
    rw [eval_lagrange_basis_self_sq]
    ring
  · have hℓ0 : ℓ.eval (c i) = 0 :=
      Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)
    simp [hℓ0]

/-- Value of `basisDeriv c j` vanishes at every node `c i`. -/
@[simp]
theorem eval_basisDeriv {s : ℕ} (c : Fin s → ℝ) (i j : Fin s) :
    (basisDeriv c j).eval (c i) = 0 := by
  by_cases hij : i = j
  · subst hij; simp [basisDeriv_def]
  · simp [basisDeriv_def, Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)]

private lemma derivative_basisDeriv {s : ℕ} (c : Fin s → ℝ) (j : Fin s) :
    (basisDeriv c j).derivative =
      (Lagrange.basis Finset.univ c j) ^ 2 +
        (Polynomial.X - Polynomial.C (c j)) *
          (2 * Lagrange.basis Finset.univ c j *
            (Lagrange.basis Finset.univ c j).derivative) := by
  rw [basisDeriv_def, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
    Polynomial.derivative_pow]
  simp only [Nat.cast_ofNat, map_ofNat]
  ring

/-- Derivative of `basisDeriv c j` at its own node `c j`:
`(basisDeriv c j).derivative.eval (c j) = 1`. -/
@[simp, grind =]
theorem eval_derivative_basisDeriv_self {s : ℕ} {c : Fin s → ℝ} (hc : Function.Injective c)
    (j : Fin s) :
    (basisDeriv c j).derivative.eval (c j) = 1 := by
  rw [derivative_basisDeriv]
  simp [Lagrange.eval_basis_self hc.injOn (Finset.mem_univ j)]

/-- Derivative of `basisDeriv c j` at any distinct index `c i` (`i ≠ j`):
`(basisDeriv c j).derivative.eval (c i) = 0`. -/
@[simp]
theorem eval_derivative_basisDeriv_of_ne {s : ℕ} {c : Fin s → ℝ} {i j : Fin s} (hij : i ≠ j) :
    (basisDeriv c j).derivative.eval (c i) = 0 := by
  rw [derivative_basisDeriv]
  simp [Lagrange.eval_basis_of_ne hij.symm (Finset.mem_univ i)]

/-- Kronecker delta evaluation of `(basisDeriv c j).derivative` at `c i` for injective nodes `c`. -/
theorem eval_derivative_basisDeriv_eq_ite {s : ℕ} {c : Fin s → ℝ} (hc : Function.Injective c)
    (i j : Fin s) :
    (basisDeriv c j).derivative.eval (c i) = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij; exact eval_derivative_basisDeriv_self hc i
  · exact eval_derivative_basisDeriv_of_ne hij

end Basis

/-! ### Remainder Factorization and Hermite–Birkhoff Polynomial Reconstruction -/

section Reconstruction

/-- A polynomial `R : ℝ[X]` vanishing together with its derivative at `c` is divisible by
`(X - C c) ^ 2`. -/
theorem X_sub_C_sq_dvd_of_eval_zero {c : ℝ} {R : ℝ[X]} (hr0 : R.eval c = 0)
    (hr1 : R.derivative.eval c = 0) :
    (Polynomial.X - Polynomial.C c) ^ 2 ∣ R := by
  obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hr0
  have hQ0 : Q.eval c = 0 := by
    have hder : ((Polynomial.X - Polynomial.C c) * Q).derivative =
        Q + (Polynomial.X - Polynomial.C c) * Q.derivative := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
    rw [hder, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, add_zero] at hr1
    exact hr1
  obtain ⟨S, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hQ0
  exact ⟨S, by ring⟩

/-- A polynomial `R : ℝ[X]` vanishing together with its derivative at all injective nodes
`c : Fin s → ℝ` is divisible by `∏ i, (X - C (c i)) ^ 2`. -/
theorem prod_X_sub_C_sq_dvd_of_eval_zero {s : ℕ} {c : Fin s → ℝ} (hc : Function.Injective c)
    {R : ℝ[X]} (hr0 : ∀ i : Fin s, R.eval (c i) = 0)
    (hr1 : ∀ i : Fin s, R.derivative.eval (c i) = 0) :
    (∏ i : Fin s, (Polynomial.X - Polynomial.C (c i)) ^ 2) ∣ R :=
  Fintype.prod_dvd_of_coprime (fun _ _ hij ↦ (Polynomial.pairwise_coprime_X_sub_C hc hij).pow)
    fun i ↦ X_sub_C_sq_dvd_of_eval_zero (hr0 i) (hr1 i)

/-- The Hermite–Birkhoff interpolant reconstructing `p : ℝ[X]` from its nodal values `p.eval (c j)`
and derivatives `p.derivative.eval (c j)`:
`∑ j, (C (p.eval (c j)) * basisValue c j + C (p.derivative.eval (c j)) * basisDeriv c j)`. -/
noncomputable def polyReconstruct {s : ℕ} (c : Fin s → ℝ) (p : ℝ[X]) : ℝ[X] :=
  ∑ j : Fin s,
    (Polynomial.C (p.eval (c j)) * basisValue c j +
      Polynomial.C (p.derivative.eval (c j)) * basisDeriv c j)

/-- Definitional unfolding of `HermiteBirkhoff.polyReconstruct`. -/
lemma polyReconstruct_def {s : ℕ} (c : Fin s → ℝ) (p : ℝ[X]) :
    polyReconstruct c p =
      ∑ j : Fin s,
        (Polynomial.C (p.eval (c j)) * basisValue c j +
          Polynomial.C (p.derivative.eval (c j)) * basisDeriv c j) := rfl

private lemma natDegree_sum_basis_comb_le {s : ℕ} (c y d : Fin s → ℝ) :
    (∑ j : Fin s,
        (Polynomial.C (y j) * basisValue c j + Polynomial.C (d j) * basisDeriv c j)).natDegree ≤
      2 * s - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_basisValue_le c j)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_basisDeriv_le c j)

/-- Degree bound `(polyReconstruct c p).natDegree ≤ 2 * s - 1`. -/
theorem natDegree_polyReconstruct_le {s : ℕ} (c : Fin s → ℝ) (p : ℝ[X]) :
    (polyReconstruct c p).natDegree ≤ 2 * s - 1 :=
  natDegree_sum_basis_comb_le c (fun j ↦ p.eval (c j)) (fun j ↦ p.derivative.eval (c j))

/-- Strict degree bound `(polyReconstruct c p).natDegree < 2 * s` for `0 < s`. -/
theorem natDegree_polyReconstruct_lt {s : ℕ} (hs : 0 < s) (c : Fin s → ℝ) (p : ℝ[X]) :
    (polyReconstruct c p).natDegree < 2 * s :=
  (natDegree_polyReconstruct_le c p).trans_lt (Nat.sub_lt (by omega) Nat.zero_lt_one)

private lemma eval_sum_basis_comb {s : ℕ} {c : Fin s → ℝ} (hc : Function.Injective c)
    (y d : Fin s → ℝ) (i : Fin s) :
    (∑ j : Fin s,
        (Polynomial.C (y j) * basisValue c j + Polynomial.C (d j) * basisDeriv c j)).eval (c i) =
      y i := by
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    eval_basisDeriv, mul_zero, add_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), eval_basisValue_self hc i, mul_one]
  have hzero : ∑ j ∈ Finset.univ.erase i, y j * (basisValue c j).eval (c i) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [eval_basisValue_of_ne (Finset.mem_erase.mp hj).1.symm, mul_zero]
  rw [hzero, add_zero]

private lemma eval_derivative_sum_basis_comb {s : ℕ} {c : Fin s → ℝ} (hc : Function.Injective c)
    (y d : Fin s → ℝ) (i : Fin s) :
    (∑ j : Fin s,
        (Polynomial.C (y j) * basisValue c j +
          Polynomial.C (d j) * basisDeriv c j)).derivative.eval (c i) =
      d i := by
  simp only [Polynomial.derivative_sum, Polynomial.derivative_add, Polynomial.derivative_C_mul,
    Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    eval_derivative_basisValue, mul_zero, zero_add]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), eval_derivative_basisDeriv_self hc i, mul_one]
  have hzero : ∑ j ∈ Finset.univ.erase i, d j * (basisDeriv c j).derivative.eval (c i) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [eval_derivative_basisDeriv_of_ne (Finset.mem_erase.mp hj).1.symm, mul_zero]
  rw [hzero, add_zero]

/-- For injective nodes `c`, `polyReconstruct c p` interpolates `p.eval (c i)` at every
node `c i`. -/
@[simp]
theorem eval_polyReconstruct {s : ℕ} {c : Fin s → ℝ} (hc : Function.Injective c) (p : ℝ[X])
    (i : Fin s) :
    (polyReconstruct c p).eval (c i) = p.eval (c i) :=
  eval_sum_basis_comb hc (fun j ↦ p.eval (c j)) (fun j ↦ p.derivative.eval (c j)) i

/-- For injective nodes `c`, `(polyReconstruct c p).derivative` interpolates
`p.derivative.eval (c i)` at every node `c i`. -/
@[simp]
theorem eval_derivative_polyReconstruct {s : ℕ} {c : Fin s → ℝ} (hc : Function.Injective c)
    (p : ℝ[X]) (i : Fin s) :
    (polyReconstruct c p).derivative.eval (c i) = p.derivative.eval (c i) :=
  eval_derivative_sum_basis_comb hc (fun j ↦ p.eval (c j)) (fun j ↦ p.derivative.eval (c j)) i

/-- Remainder factorization: for injective nodes `c`, `∏ i, (X - C (c i)) ^ 2` divides
`p - polyReconstruct c p`. -/
theorem prod_X_sub_C_sq_dvd_sub_polyReconstruct {s : ℕ} {c : Fin s → ℝ}
    (hc : Function.Injective c) (p : ℝ[X]) :
    (∏ i : Fin s, (Polynomial.X - Polynomial.C (c i)) ^ 2) ∣ (p - polyReconstruct c p) := by
  refine prod_X_sub_C_sq_dvd_of_eval_zero hc (fun i ↦ ?_) (fun i ↦ ?_)
  · simp [eval_polyReconstruct hc p i]
  · simp [Polynomial.derivative_sub, eval_derivative_polyReconstruct hc p i]

/-- Exact Hermite–Birkhoff polynomial reproduction: for injective nodes `c`, every polynomial `p`
with `p.natDegree < 2 * s` equals `polyReconstruct c p`. -/
theorem eq_polyReconstruct_of_natDegree_lt {s : ℕ} {c : Fin s → ℝ}
    (hc : Function.Injective c) {p : ℝ[X]} (hp : p.natDegree < 2 * s) :
    polyReconstruct c p = p := by
  have hs : 0 < s := by omega
  set R : ℝ[X] := p - polyReconstruct c p
  by_cases hR : R = 0
  · exact (sub_eq_zero.mp hR).symm
  · exfalso
    have hdvd : (∏ i : Fin s, (Polynomial.X - Polynomial.C (c i)) ^ 2) ∣ R :=
      prod_X_sub_C_sq_dvd_sub_polyReconstruct hc p
    have hdeg_le : (∏ i : Fin s, (Polynomial.X - Polynomial.C (c i)) ^ 2).natDegree ≤ R.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hR
    have hprod_deg : (∏ i : Fin s, (Polynomial.X - Polynomial.C (c i)) ^ 2).natDegree = 2 * s := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (c i)).pow 2]
      simp [Polynomial.natDegree_pow]
      omega
    have hR_lt : R.natDegree < 2 * s :=
      (Polynomial.natDegree_sub_le _ _).trans_lt
        (max_lt hp (natDegree_polyReconstruct_lt hs c p))
    omega

/-- Uniqueness of Hermite–Birkhoff interpolants: polynomials `p, q` with `natDegree < 2 * s`
agreeing in value and first derivative at injective nodes `c` are equal. -/
theorem eq_of_eq_eval_and_derivative_eval {s : ℕ} {c : Fin s → ℝ} (hc : Function.Injective c)
    {p q : ℝ[X]} (hp : p.natDegree < 2 * s) (hq : q.natDegree < 2 * s)
    (h0 : ∀ i : Fin s, p.eval (c i) = q.eval (c i))
    (h1 : ∀ i : Fin s, p.derivative.eval (c i) = q.derivative.eval (c i)) :
    p = q := by
  rw [← eq_polyReconstruct_of_natDegree_lt hc hp, ← eq_polyReconstruct_of_natDegree_lt hc hq]
  simp only [polyReconstruct_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h0 j, h1 j]

/-- Existence and uniqueness of Hermite–Birkhoff interpolants of degree `< 2 * s` for `0 < s`. -/
theorem existsUnique_natDegree_lt_eval_eq {s : ℕ} (hs : 0 < s) {c : Fin s → ℝ}
    (hc : Function.Injective c) (y d : Fin s → ℝ) :
    ∃! p : ℝ[X], p.natDegree < 2 * s ∧ (∀ i : Fin s, p.eval (c i) = y i) ∧
      ∀ i : Fin s, p.derivative.eval (c i) = d i := by
  refine ⟨∑ j : Fin s, (Polynomial.C (y j) * basisValue c j + Polynomial.C (d j) * basisDeriv c j),
    ⟨(natDegree_sum_basis_comb_le c y d).trans_lt (Nat.sub_lt (by omega) Nat.zero_lt_one),
      eval_sum_basis_comb hc y d, eval_derivative_sum_basis_comb hc y d⟩,
    fun q ⟨hq_deg, hq0, hq1⟩ ↦ eq_of_eq_eval_and_derivative_eval hc hq_deg
      ((natDegree_sum_basis_comb_le c y d).trans_lt (Nat.sub_lt (by omega) Nat.zero_lt_one))
      (fun i ↦ (hq0 i).trans (eval_sum_basis_comb hc y d i).symm)
      (fun i ↦ (hq1 i).trans (eval_derivative_sum_basis_comb hc y d i).symm)⟩

end Reconstruction

end HermiteBirkhoff

namespace TwoDerivativeButcherTableau

/-! ### Hermite–Birkhoff Two-Derivative Collocation Tableau -/

section HermiteBirkhoffTableau

/-- The `s`-stage Hermite–Birkhoff two-derivative collocation Butcher tableau associated with real
abscissae `c : Fin s → ℝ`, integrating the value-type and derivative-type Hermite–Birkhoff cardinal
basis polynomials over `[0, c_i]` and `[0, 1]`. -/
noncomputable def hermiteBirkhoff {s : ℕ} (c : Fin s → ℝ) : TwoDerivativeButcherTableau s where
  matrix1 i j := ∫ τ in (0 : ℝ)..c i, (HermiteBirkhoff.basisValue c j).eval τ
  matrix2 i j := ∫ τ in (0 : ℝ)..c i, (HermiteBirkhoff.basisDeriv c j).eval τ
  weights1 j := ∫ τ in (0 : ℝ)..1, (HermiteBirkhoff.basisValue c j).eval τ
  weights2 j := ∫ τ in (0 : ℝ)..1, (HermiteBirkhoff.basisDeriv c j).eval τ
  nodes := c

/-- Definitional unfolding of `TwoDerivativeButcherTableau.hermiteBirkhoff`. -/
lemma hermiteBirkhoff_def {s : ℕ} (c : Fin s → ℝ) :
    hermiteBirkhoff c =
      ⟨Matrix.of fun i j ↦ ∫ τ in (0 : ℝ)..c i, (HermiteBirkhoff.basisValue c j).eval τ,
        Matrix.of fun i j ↦ ∫ τ in (0 : ℝ)..c i, (HermiteBirkhoff.basisDeriv c j).eval τ,
        fun j ↦ ∫ τ in (0 : ℝ)..1, (HermiteBirkhoff.basisValue c j).eval τ,
        fun j ↦ ∫ τ in (0 : ℝ)..1, (HermiteBirkhoff.basisDeriv c j).eval τ, c⟩ := rfl

@[simp, grind =]
lemma hermiteBirkhoff_matrix1_apply {s : ℕ} (c : Fin s → ℝ) (i j : Fin s) :
    (hermiteBirkhoff c).matrix1 i j =
      ∫ τ in (0 : ℝ)..c i, (HermiteBirkhoff.basisValue c j).eval τ := rfl

@[simp, grind =]
lemma hermiteBirkhoff_matrix2_apply {s : ℕ} (c : Fin s → ℝ) (i j : Fin s) :
    (hermiteBirkhoff c).matrix2 i j =
      ∫ τ in (0 : ℝ)..c i, (HermiteBirkhoff.basisDeriv c j).eval τ := rfl

@[simp, grind =]
lemma hermiteBirkhoff_weights1_apply {s : ℕ} (c : Fin s → ℝ) (j : Fin s) :
    (hermiteBirkhoff c).weights1 j =
      ∫ τ in (0 : ℝ)..1, (HermiteBirkhoff.basisValue c j).eval τ := rfl

@[simp, grind =]
lemma hermiteBirkhoff_weights2_apply {s : ℕ} (c : Fin s → ℝ) (j : Fin s) :
    (hermiteBirkhoff c).weights2 j =
      ∫ τ in (0 : ℝ)..1, (HermiteBirkhoff.basisDeriv c j).eval τ := rfl

@[simp, grind =]
lemma hermiteBirkhoff_nodes_apply {s : ℕ} (c : Fin s → ℝ) (i : Fin s) :
    (hermiteBirkhoff c).nodes i = c i := rfl

private lemma poly_continuous (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
    (p.contDiff_aeval (𝕜 := ℝ) 0).continuous

private lemma hermiteBirkhoff_integral_exact {s : ℕ} {c : Fin s → ℝ} (hc : Function.Injective c)
    {q : ℝ[X]} (hq : q.natDegree < 2 * s) (b : ℝ) :
    (∑ j : Fin s, (∫ τ in (0 : ℝ)..b, (HermiteBirkhoff.basisValue c j).eval τ) * q.eval (c j)) +
        (∑ j : Fin s, (∫ τ in (0 : ℝ)..b, (HermiteBirkhoff.basisDeriv c j).eval τ) *
          q.derivative.eval (c j)) =
      ∫ τ in (0 : ℝ)..b, q.eval τ := by
  have hrecon : ∀ τ : ℝ, q.eval τ =
      ∑ j : Fin s,
        ((HermiteBirkhoff.basisValue c j).eval τ * q.eval (c j) +
          (HermiteBirkhoff.basisDeriv c j).eval τ * q.derivative.eval (c j)) := fun τ ↦ by
    have heq := congrArg (Polynomial.eval τ)
      (HermiteBirkhoff.eq_polyReconstruct_of_natDegree_lt hc hq)
    rw [HermiteBirkhoff.polyReconstruct_def, Polynomial.eval_finsetSum] at heq
    simpa [mul_comm] using heq.symm
  have hc1 : ∀ j : Fin s,
      Continuous fun τ : ℝ ↦ (HermiteBirkhoff.basisValue c j).eval τ * q.eval (c j) :=
    fun j ↦ (poly_continuous _).mul continuous_const
  have hc2 : ∀ j : Fin s,
      Continuous fun τ : ℝ ↦ (HermiteBirkhoff.basisDeriv c j).eval τ * q.derivative.eval (c j) :=
    fun j ↦ (poly_continuous _).mul continuous_const
  calc
    (∑ j : Fin s, (∫ τ in (0 : ℝ)..b, (HermiteBirkhoff.basisValue c j).eval τ) * q.eval (c j)) +
        (∑ j : Fin s, (∫ τ in (0 : ℝ)..b, (HermiteBirkhoff.basisDeriv c j).eval τ) *
          q.derivative.eval (c j))
        = (∑ j : Fin s, ∫ τ in (0 : ℝ)..b,
            (HermiteBirkhoff.basisValue c j).eval τ * q.eval (c j)) +
          (∑ j : Fin s, ∫ τ in (0 : ℝ)..b,
            (HermiteBirkhoff.basisDeriv c j).eval τ * q.derivative.eval (c j)) := by
          congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦
            (intervalIntegral.integral_mul_const _ _).symm
    _ = (∫ τ in (0 : ℝ)..b, ∑ j : Fin s, (HermiteBirkhoff.basisValue c j).eval τ * q.eval (c j)) +
          (∫ τ in (0 : ℝ)..b, ∑ j : Fin s,
            (HermiteBirkhoff.basisDeriv c j).eval τ * q.derivative.eval (c j)) := by
          rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hc1 j).intervalIntegrable 0 b,
            intervalIntegral.integral_finsetSum fun j _ ↦ (hc2 j).intervalIntegrable 0 b]
    _ = ∫ τ in (0 : ℝ)..b,
          ((∑ j : Fin s, (HermiteBirkhoff.basisValue c j).eval τ * q.eval (c j)) +
            (∑ j : Fin s, (HermiteBirkhoff.basisDeriv c j).eval τ * q.derivative.eval (c j))) :=
          (intervalIntegral.integral_add
            ((continuous_finsetSum _ fun j _ ↦ hc1 j).intervalIntegrable 0 b)
            ((continuous_finsetSum _ fun j _ ↦ hc2 j).intervalIntegrable 0 b)).symm
    _ = ∫ τ in (0 : ℝ)..b, q.eval τ :=
          intervalIntegral.integral_congr fun τ _ ↦ by
            rw [← Finset.sum_add_distrib, ← hrecon τ]

/-- Exact stage integration of polynomials of degree `< 2 * s` for `hermiteBirkhoff c`. -/
theorem hermiteBirkhoff_sum_matrix_mul_eval_poly {s : ℕ} {c : Fin s → ℝ}
    (hc : Function.Injective c) {q : ℝ[X]} (hq : q.natDegree < 2 * s) (i : Fin s) :
    (∑ j : Fin s, (hermiteBirkhoff c).matrix1 i j * q.eval (c j)) +
        (∑ j : Fin s, (hermiteBirkhoff c).matrix2 i j * q.derivative.eval (c j)) =
      ∫ τ in (0 : ℝ)..c i, q.eval τ := by
  simpa [hermiteBirkhoff_matrix1_apply, hermiteBirkhoff_matrix2_apply] using
    hermiteBirkhoff_integral_exact hc hq (c i)

/-- Exact quadrature integration of polynomials of degree `< 2 * s` for `hermiteBirkhoff c`. -/
theorem hermiteBirkhoff_sum_weights_mul_eval_poly {s : ℕ} {c : Fin s → ℝ}
    (hc : Function.Injective c) {q : ℝ[X]} (hq : q.natDegree < 2 * s) :
    (∑ j : Fin s, (hermiteBirkhoff c).weights1 j * q.eval (c j)) +
        (∑ j : Fin s, (hermiteBirkhoff c).weights2 j * q.derivative.eval (c j)) =
      ∫ τ in (0 : ℝ)..1, q.eval τ := by
  simpa [hermiteBirkhoff_weights1_apply, hermiteBirkhoff_weights2_apply] using
    hermiteBirkhoff_integral_exact hc hq 1

/-- For `s` pairwise distinct nodes `c`, `hermiteBirkhoff c` achieves maximal stage order
`2 * s`. -/
theorem hermiteBirkhoff_hasStageOrder {s : ℕ} {c : Fin s → ℝ} (hc : Function.Injective c) :
    (hermiteBirkhoff c).HasStageOrder (2 * s) :=
  hasStageOrder_iff_poly.mpr fun i q hq ↦ by
    simpa [hermiteBirkhoff_nodes_apply] using hermiteBirkhoff_sum_matrix_mul_eval_poly hc hq i

/-- For `s` pairwise distinct nodes `c`, `hermiteBirkhoff c` achieves maximal quadrature order
`2 * s`. -/
theorem hermiteBirkhoff_hasQuadratureOrder {s : ℕ} {c : Fin s → ℝ} (hc : Function.Injective c) :
    (hermiteBirkhoff c).HasQuadratureOrder (2 * s) :=
  hasQuadratureOrder_iff_poly.mpr fun q hq ↦ by
    simpa [hermiteBirkhoff_nodes_apply] using hermiteBirkhoff_sum_weights_mul_eval_poly hc hq

/-- For pairwise distinct nodes `c`, `hermiteBirkhoff c` is node-consistent. -/
theorem hermiteBirkhoff_isNodeConsistent {s : ℕ} {c : Fin s → ℝ} (hc : Function.Injective c) :
    (hermiteBirkhoff c).IsNodeConsistent := fun i ↦ by
  have hs : 1 ≤ 2 * s := by have := i.pos; omega
  exact (hermiteBirkhoff_hasStageOrder hc).isNodeConsistent hs i

/-- If `c i = 0`, row `i` vanishes in both `matrix1` and `matrix2` of `hermiteBirkhoff c`. -/
theorem hermiteBirkhoff_matrix_of_node_zero {s : ℕ} {c : Fin s → ℝ} {i : Fin s} (hi : c i = 0)
    (j : Fin s) :
    (hermiteBirkhoff c).matrix1 i j = 0 ∧ (hermiteBirkhoff c).matrix2 i j = 0 := by
  simp [hermiteBirkhoff_matrix1_apply, hermiteBirkhoff_matrix2_apply, hi]

/-- Stiff accuracy at node `1`: if `c i = 1`, row `i` of `hermiteBirkhoff c` equals its weight
vectors `weights1` and `weights2`. -/
theorem hermiteBirkhoff_matrix_eq_weights_of_node_one {s : ℕ} {c : Fin s → ℝ} {i : Fin s}
    (hi : c i = 1) (j : Fin s) :
    (hermiteBirkhoff c).matrix1 i j = (hermiteBirkhoff c).weights1 j ∧
      (hermiteBirkhoff c).matrix2 i j = (hermiteBirkhoff c).weights2 j := by
  simp [hermiteBirkhoff_matrix1_apply, hermiteBirkhoff_matrix2_apply,
    hermiteBirkhoff_weights1_apply, hermiteBirkhoff_weights2_apply, hi]

private lemma sum_mul_eval_basisValue {s : ℕ} {c : Fin s → ℝ} (hc : Function.Injective c)
    (a : Fin s → ℝ) (j : Fin s) :
    (∑ k : Fin s, a k * (HermiteBirkhoff.basisValue c j).eval (c k)) = a j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    HermiteBirkhoff.eval_basisValue_self hc j, mul_one]
  have hzero : ∑ k ∈ Finset.univ.erase j, a k * (HermiteBirkhoff.basisValue c j).eval (c k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [HermiteBirkhoff.eval_basisValue_of_ne (Finset.mem_erase.mp hk).1, mul_zero]
  rw [hzero, add_zero]

private lemma sum_mul_eval_derivative_basisDeriv {s : ℕ} {c : Fin s → ℝ}
    (hc : Function.Injective c) (a : Fin s → ℝ) (j : Fin s) :
    (∑ k : Fin s, a k * (HermiteBirkhoff.basisDeriv c j).derivative.eval (c k)) = a j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    HermiteBirkhoff.eval_derivative_basisDeriv_self hc j, mul_one]
  have hzero : ∑ k ∈ Finset.univ.erase j,
      a k * (HermiteBirkhoff.basisDeriv c j).derivative.eval (c k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [HermiteBirkhoff.eval_derivative_basisDeriv_of_ne (Finset.mem_erase.mp hk).1, mul_zero]
  rw [hzero, add_zero]

/-- Uniqueness of stage matrices at maximal stage order `2 * s`: any tableau on injective nodes
`c` having stage order `2 * s` has the same `matrix1` and `matrix2` as `hermiteBirkhoff c`. -/
theorem eq_hermiteBirkhoff_matrix_of_hasStageOrder {s : ℕ}
    {T : TwoDerivativeButcherTableau s} {c : Fin s → ℝ} (hnodes : T.nodes = c)
    (hc : Function.Injective c) (hS : T.HasStageOrder (2 * s)) :
    T.matrix1 = (hermiteBirkhoff c).matrix1 ∧ T.matrix2 = (hermiteBirkhoff c).matrix2 := by
  have hpoly := hasStageOrder_iff_poly.mp hS
  constructor <;> ext i j
  · have hspec :=
      hpoly i (HermiteBirkhoff.basisValue c j) (HermiteBirkhoff.natDegree_basisValue_lt c j)
    rw [hnodes, sum_mul_eval_basisValue hc] at hspec
    simpa [hermiteBirkhoff_matrix1_apply] using hspec
  · have hspec :=
      hpoly i (HermiteBirkhoff.basisDeriv c j) (HermiteBirkhoff.natDegree_basisDeriv_lt c j)
    rw [hnodes, sum_mul_eval_derivative_basisDeriv hc] at hspec
    simpa [hermiteBirkhoff_matrix2_apply] using hspec

/-- Uniqueness of quadrature weights at maximal quadrature order `2 * s`: any tableau on injective
nodes `c` having quadrature order `2 * s` has the same `weights1` and `weights2` as
`hermiteBirkhoff c`. -/
theorem eq_hermiteBirkhoff_weights_of_hasQuadratureOrder {s : ℕ}
    {T : TwoDerivativeButcherTableau s} {c : Fin s → ℝ} (hnodes : T.nodes = c)
    (hc : Function.Injective c) (hQ : T.HasQuadratureOrder (2 * s)) :
    T.weights1 = (hermiteBirkhoff c).weights1 ∧ T.weights2 = (hermiteBirkhoff c).weights2 := by
  have hpoly := hasQuadratureOrder_iff_poly.mp hQ
  constructor <;> ext j
  · have hspec :=
      hpoly (HermiteBirkhoff.basisValue c j) (HermiteBirkhoff.natDegree_basisValue_lt c j)
    rw [hnodes, sum_mul_eval_basisValue hc] at hspec
    simpa [hermiteBirkhoff_weights1_apply] using hspec
  · have hspec :=
      hpoly (HermiteBirkhoff.basisDeriv c j) (HermiteBirkhoff.natDegree_basisDeriv_lt c j)
    rw [hnodes, sum_mul_eval_derivative_basisDeriv hc] at hspec
    simpa [hermiteBirkhoff_weights2_apply] using hspec

/-- Full uniqueness of `hermiteBirkhoff c`: any tableau on injective nodes `c` having both stage
order `2 * s` and quadrature order `2 * s` equals `hermiteBirkhoff c`. -/
theorem eq_hermiteBirkhoff_of_hasStageOrder_and_hasQuadratureOrder {s : ℕ}
    {T : TwoDerivativeButcherTableau s} {c : Fin s → ℝ} (hnodes : T.nodes = c)
    (hc : Function.Injective c) (hS : T.HasStageOrder (2 * s))
    (hQ : T.HasQuadratureOrder (2 * s)) :
    T = hermiteBirkhoff c := by
  have hm := eq_hermiteBirkhoff_matrix_of_hasStageOrder hnodes hc hS
  have hw := eq_hermiteBirkhoff_weights_of_hasQuadratureOrder hnodes hc hQ
  ext <;> simp [hm.1, hm.2, hw.1, hw.2, hnodes]

/-- Uniqueness of `hermiteBirkhoff c` under global stiff accuracy: any globally stiffly accurate
`(M + 1)`-stage tableau on injective nodes `c` with `c (Fin.last M) = 1` and stage order
`2 * (M + 1)` equals `hermiteBirkhoff c`. -/
theorem eq_hermiteBirkhoff_of_hasStageOrder_of_isGloballyStifflyAccurate {M : ℕ}
    {T : TwoDerivativeButcherTableau (M + 1)} {c : Fin (M + 1) → ℝ} (hnodes : T.nodes = c)
    (hc : Function.Injective c) (hcM : c (Fin.last M) = 1)
    (hGSA : T.IsGloballyStifflyAccurate) (hS : T.HasStageOrder (2 * (M + 1))) :
    T = hermiteBirkhoff c :=
  eq_hermiteBirkhoff_of_hasStageOrder_and_hasQuadratureOrder hnodes hc hS
    (hS.hasQuadratureOrder_of_isGloballyStifflyAccurate hGSA (hnodes ▸ hcM))

end HermiteBirkhoffTableau

/-! ### Equidistant Hermite–Birkhoff Collocation Specializations -/

section Equidistant

/-- The equidistant Hermite–Birkhoff tableau has all nodes in `[0, 1]`. -/
theorem hermiteBirkhoff_equidistant_isInUnitInterval (M : ℕ) :
    (hermiteBirkhoff (Quadrature.equidistantUnitNodes M)).IsInUnitInterval :=
  fun j ↦ Quadrature.equidistantUnitNodes_mem_Icc M j

/-- The equidistant Hermite–Birkhoff tableau has an explicit zero stage. -/
theorem hermiteBirkhoff_equidistant_isExplicitStageZero (M : ℕ) :
    (hermiteBirkhoff (Quadrature.equidistantUnitNodes M)).IsExplicitStageZero :=
  ⟨Quadrature.equidistantUnitNodes_zero M,
    fun j ↦ hermiteBirkhoff_matrix_of_node_zero (Quadrature.equidistantUnitNodes_zero M) j⟩

/-- For `1 ≤ M`, the equidistant Hermite–Birkhoff tableau is globally stiffly accurate. -/
theorem hermiteBirkhoff_equidistant_isGloballyStifflyAccurate {M : ℕ} (hM : 1 ≤ M) :
    (hermiteBirkhoff (Quadrature.equidistantUnitNodes M)).IsGloballyStifflyAccurate :=
  fun j ↦ by
    have h := hermiteBirkhoff_matrix_eq_weights_of_node_one
      (Quadrature.equidistantUnitNodes_last hM) j
    exact ⟨h.1.symm, h.2.symm⟩

/-- The `(M + 1)`-stage equidistant Hermite–Birkhoff tableau satisfies stage order `2 * (M + 1)`. -/
theorem hermiteBirkhoff_equidistant_hasStageOrder (M : ℕ) :
    (hermiteBirkhoff (Quadrature.equidistantUnitNodes M)).HasStageOrder (2 * (M + 1)) :=
  hermiteBirkhoff_hasStageOrder (Quadrature.injective_equidistantUnitNodes M)

/-- The `(M + 1)`-stage equidistant Hermite–Birkhoff tableau satisfies quadrature order
`2 * (M + 1)`. -/
theorem hermiteBirkhoff_equidistant_hasQuadratureOrder (M : ℕ) :
    (hermiteBirkhoff (Quadrature.equidistantUnitNodes M)).HasQuadratureOrder (2 * (M + 1)) :=
  hermiteBirkhoff_hasQuadratureOrder (Quadrature.injective_equidistantUnitNodes M)

/-- Identification of the 2-node equidistant Hermite–Birkhoff tableau with
`tdrkLobattoHermite4Tableau`. -/
theorem hermiteBirkhoff_equidistant_one_eq :
    hermiteBirkhoff (Quadrature.equidistantUnitNodes 1) = tdrkLobattoHermite4Tableau := by
  have hnodes : tdrkLobattoHermite4Tableau.nodes = Quadrature.equidistantUnitNodes 1 := by
    ext j
    fin_cases j <;> simp [Quadrature.equidistantUnitNodes_apply]
  exact (eq_hermiteBirkhoff_of_hasStageOrder_and_hasQuadratureOrder hnodes
    (Quadrature.injective_equidistantUnitNodes 1)
    tdrkLobattoHermite4Tableau_hasStageOrder_four
    tdrkLobattoHermite4Tableau_hasQuadratureOrder_four).symm

/-- Sharpness witness: the 2-stage equidistant Hermite–Birkhoff tableau fails quadrature order
`5`. -/
theorem not_hermiteBirkhoff_equidistant_one_hasQuadratureOrder_five :
    ¬ (hermiteBirkhoff (Quadrature.equidistantUnitNodes 1)).HasQuadratureOrder 5 := by
  rw [hermiteBirkhoff_equidistant_one_eq]
  exact not_tdrkLobattoHermite4Tableau_hasQuadratureOrder_five

end Equidistant

/-! ### Banach-Space Taylor Remainder Error Bounds -/

section TaylorRemainder

private theorem iteratedDerivWithin_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) (φ : StrongDual ℝ E) {k : ℕ} {f : ℝ → E}
    (hf : ContDiffOn ℝ k f (Set.Icc a b)) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    iteratedDerivWithin k (fun t ↦ φ (f t)) (Set.Icc a b) s =
      φ (iteratedDerivWithin k f (Set.Icc a b) s) := by
  have h := φ.iteratedFDerivWithin_comp_left (hf s hs) (uniqueDiffOn_Icc hab) hs le_rfl
  change (iteratedFDerivWithin ℝ k (φ ∘ f) (Set.Icc a b) s) (fun _ ↦ 1) =
    φ ((iteratedFDerivWithin ℝ k f (Set.Icc a b) s) (fun _ ↦ 1))
  rw [h]
  rfl

private theorem norm_sub_taylorWithinEval_le {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b B : ℝ} (hab : a < b) {f : ℝ → E}
    (hf : ContDiffOn ℝ (d + 1) f (Set.Icc a b))
    (hB : ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin (d + 1) f (Set.Icc a b) s‖ ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖f x - taylorWithinEval f d (Set.Icc a b) a x‖ ≤
      B / ((d + 1).factorial : ℝ) * (x - a) ^ (d + 1) := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB a (Set.left_mem_Icc.mpr hab.le))
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp [taylorWithinEval_self]
  · obtain ⟨φ, hφ_norm, hφ_eq⟩ :=
      exists_dual_vector'' ℝ (f x - taylorWithinEval f d (Set.Icc a b) a x)
    have hφ_cd : ContDiffOn ℝ (d + 1) (fun t ↦ φ (f t)) (Set.Icc a b) :=
      φ.contDiff.comp_contDiffOn hf
    have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
    have hu_ax : Set.uIcc a x = Set.Icc a x := Set.uIcc_of_le hax.le
    have hderiv_sub : ∀ k ≤ d + 1, ∀ s ∈ Set.Icc a x,
        iteratedDerivWithin k (fun t ↦ φ (f t)) (Set.Icc a x) s =
          iteratedDerivWithin k (fun t ↦ φ (f t)) (Set.Icc a b) s := fun k hk s hs ↦
      congrArg (fun m ↦ m (fun _ ↦ 1))
        (iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hax) (uniqueDiffOn_Icc hab)
          (hφ_cd.of_le (by exact_mod_cast hk)) hs)
    have hφ_taylor : φ (taylorWithinEval f d (Set.Icc a b) a x) =
        taylorWithinEval (fun t ↦ φ (f t)) d (Set.uIcc a x) a x := by
      rw [taylor_within_apply, taylor_within_apply, map_sum, hu_ax]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k ≤ d + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ d)
      rw [map_smul, smul_eq_mul, smul_eq_mul,
        hderiv_sub k hkd a (Set.left_mem_Icc.mpr hax.le),
        iteratedDerivWithin_clm_comp hab φ (hf.of_le (by exact_mod_cast hkd))
          (Set.left_mem_Icc.mpr hab.le)]
    have hφ_cd_u : ContDiffOn ℝ (d + 1) (fun t ↦ φ (f t)) (Set.uIcc a x) := by
      rw [hu_ax]
      exact hφ_cd.mono hsub
    obtain ⟨c, hc_mem, hc_eq⟩ := taylor_mean_remainder_lagrange hax.ne hφ_cd_u.of_succ
      ((hφ_cd_u.differentiableOn_iteratedDerivWithin (mod_cast Nat.lt_succ_self d)
        (uniqueDiffOn_uIcc hax.ne)).mono Set.Ioo_subset_Icc_self)
    have hc_ax : c ∈ Set.Icc a x := by
      rw [Set.uIoo_of_le hax.le] at hc_mem
      exact Set.Ioo_subset_Icc_self hc_mem
    have hc_bound : |iteratedDerivWithin (d + 1) (fun t ↦ φ (f t)) (Set.uIcc a x) c| ≤ B := by
      rw [hu_ax, hderiv_sub (d + 1) le_rfl c hc_ax,
        iteratedDerivWithin_clm_comp hab φ hf (hsub hc_ax), ← Real.norm_eq_abs]
      exact (φ.le_opNorm _).trans
        ((mul_le_mul hφ_norm (hB c (hsub hc_ax)) (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul]))
    have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc
      ‖f x - taylorWithinEval f d (Set.Icc a b) a x‖
          = |φ (f x - taylorWithinEval f d (Set.Icc a b) a x)| := by
              rw [hφ_eq, RCLike.ofReal_real_eq_id, id_eq, abs_of_nonneg (norm_nonneg _)]
      _ = |φ (f x) - taylorWithinEval (fun t ↦ φ (f t)) d (Set.uIcc a x) a x| := by
            rw [map_sub, hφ_taylor]
      _ = |iteratedDerivWithin (d + 1) (fun t ↦ φ (f t)) (Set.uIcc a x) c| /
            ((d + 1).factorial : ℝ) * (x - a) ^ (d + 1) := by
            rw [hc_eq, abs_div, abs_mul, abs_of_pos hfac_pos,
              abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hax.le) _), mul_div_right_comm]
      _ ≤ B / ((d + 1).factorial : ℝ) * (x - a) ^ (d + 1) := by gcongr

private lemma quadOut_finsetSum {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ι : Type*} (T : TwoDerivativeButcherTableau s) (S : Finset ι)
    (f g : ι → ℝ → E) (t₀ dt : ℝ) :
    T.quadOut (fun t ↦ ∑ k ∈ S, f k t) (fun t ↦ ∑ k ∈ S, g k t) t₀ dt =
      ∑ k ∈ S, T.quadOut (f k) (g k) t₀ dt := by
  simp only [quadOut_apply, Finset.smul_sum, Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.sum_comm]

private lemma quadRule_finsetSum {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ι : Type*} (T : TwoDerivativeButcherTableau s) (S : Finset ι)
    (f g : ι → ℝ → E) (t₀ dt : ℝ) (i : Fin s) :
    T.quadRule (fun t ↦ ∑ k ∈ S, f k t) (fun t ↦ ∑ k ∈ S, g k t) t₀ dt i =
      ∑ k ∈ S, T.quadRule (f k) (g k) t₀ dt i := by
  simp only [quadRule_apply, Finset.smul_sum, Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.sum_comm]

private noncomputable def taylorTermPoly (t₀ : ℝ) (k : ℕ) : ℝ[X] :=
  Polynomial.C ((k.factorial : ℝ)⁻¹) * (Polynomial.X - Polynomial.C t₀) ^ k

private lemma natDegree_taylorTermPoly_le (t₀ : ℝ) (k : ℕ) :
    (taylorTermPoly t₀ k).natDegree ≤ k :=
  (Polynomial.natDegree_C_mul_le _ _).trans
    (by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one])

private lemma eval_taylorTermPoly (t₀ : ℝ) (k : ℕ) (t : ℝ) :
    (taylorTermPoly t₀ k).eval t = (k.factorial : ℝ)⁻¹ * (t - t₀) ^ k := by
  simp [taylorTermPoly]

private lemma eval_derivative_taylorTermPoly_zero (t₀ t : ℝ) :
    (taylorTermPoly t₀ 0).derivative.eval t = 0 := by
  simp [taylorTermPoly]

private lemma eval_derivative_taylorTermPoly_succ (t₀ : ℝ) (m : ℕ) (t : ℝ) :
    (taylorTermPoly t₀ (m + 1)).derivative.eval t = (m.factorial : ℝ)⁻¹ * (t - t₀) ^ m := by
  have hfac : ((m + 1).factorial : ℝ)⁻¹ * ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp
  simp only [taylorTermPoly, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
    Polynomial.derivative_X_sub_C, mul_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Nat.add_sub_cancel]
  rw [← mul_assoc, hfac]

private noncomputable def taylorPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (p : ℕ) (I : Set ℝ) (t₀ t : ℝ) : E :=
  ∑ k ∈ Finset.range p, (taylorTermPoly t₀ k).eval t • iteratedDerivWithin k f I t₀

private noncomputable def taylorPolyDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (p : ℕ) (I : Set ℝ) (t₀ t : ℝ) : E :=
  ∑ k ∈ Finset.range p, (taylorTermPoly t₀ k).derivative.eval t • iteratedDerivWithin k f I t₀

private lemma continuous_taylorPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (p : ℕ) (I : Set ℝ) (t₀ : ℝ) :
    Continuous (taylorPoly f p I t₀) := by
  change Continuous fun t ↦
    ∑ k ∈ Finset.range p, (taylorTermPoly t₀ k).eval t • iteratedDerivWithin k f I t₀
  exact continuous_finsetSum _ fun k _ ↦ (poly_continuous _).smul continuous_const

private lemma taylorPoly_eq_taylorWithinEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {p : ℕ} (hp : 1 ≤ p) (I : Set ℝ) (t₀ t : ℝ) :
    taylorPoly f p I t₀ t = taylorWithinEval f (p - 1) I t₀ t := by
  rw [taylorPoly, taylor_within_apply, Nat.sub_add_cancel hp]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_taylorTermPoly]

private lemma quadOut_taylorPoly {s p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : TwoDerivativeButcherTableau s} (hT : T.HasQuadratureOrder p)
    (f : ℝ → E) (I : Set ℝ) (t₀ dt : ℝ) :
    T.quadOut (taylorPoly f p I t₀) (taylorPolyDeriv f p I t₀) t₀ dt =
      ∫ t in t₀..(t₀ + dt), taylorPoly f p I t₀ t := by
  change T.quadOut
      (fun t ↦ ∑ k ∈ Finset.range p, (taylorTermPoly t₀ k).eval t • iteratedDerivWithin k f I t₀)
      (fun t ↦ ∑ k ∈ Finset.range p,
        (taylorTermPoly t₀ k).derivative.eval t • iteratedDerivWithin k f I t₀) t₀ dt =
    ∫ t in t₀..(t₀ + dt),
      ∑ k ∈ Finset.range p, (taylorTermPoly t₀ k).eval t • iteratedDerivWithin k f I t₀
  rw [quadOut_finsetSum, intervalIntegral.integral_finsetSum
    (f := fun k t ↦ (taylorTermPoly t₀ k).eval t • iteratedDerivWithin k f I t₀)
    fun k _ ↦ ((poly_continuous _).smul continuous_const).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hdeg : (taylorTermPoly t₀ k).natDegree < p :=
    (natDegree_taylorTermPoly_le t₀ k).trans_lt (Finset.mem_range.mp hk)
  exact T.quadOut_smul_poly hT hdeg (iteratedDerivWithin k f I t₀) t₀ dt

private lemma quadRule_taylorPoly {s p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : TwoDerivativeButcherTableau s} (hT : T.HasStageOrder p)
    (f : ℝ → E) (I : Set ℝ) (t₀ dt : ℝ) (i : Fin s) :
    T.quadRule (taylorPoly f p I t₀) (taylorPolyDeriv f p I t₀) t₀ dt i =
      ∫ t in t₀..(t₀ + dt * T.nodes i), taylorPoly f p I t₀ t := by
  change T.quadRule
      (fun t ↦ ∑ k ∈ Finset.range p, (taylorTermPoly t₀ k).eval t • iteratedDerivWithin k f I t₀)
      (fun t ↦ ∑ k ∈ Finset.range p,
        (taylorTermPoly t₀ k).derivative.eval t • iteratedDerivWithin k f I t₀) t₀ dt i =
    ∫ t in t₀..(t₀ + dt * T.nodes i),
      ∑ k ∈ Finset.range p, (taylorTermPoly t₀ k).eval t • iteratedDerivWithin k f I t₀
  rw [quadRule_finsetSum, intervalIntegral.integral_finsetSum
    (f := fun k t ↦ (taylorTermPoly t₀ k).eval t • iteratedDerivWithin k f I t₀)
    fun k _ ↦ ((poly_continuous _).smul continuous_const).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hdeg : (taylorTermPoly t₀ k).natDegree < p :=
    (natDegree_taylorTermPoly_le t₀ k).trans_lt (Finset.mem_range.mp hk)
  exact T.quadRule_smul_poly hT hdeg (iteratedDerivWithin k f I t₀) t₀ dt i

private lemma norm_sub_taylorPoly_le {p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hp : 1 ≤ p) {t₀ dt B : ℝ} (hdt : 0 < dt) {f : ℝ → E}
    (hf : ContDiffOn ℝ p f (Set.Icc t₀ (t₀ + dt)))
    (hB : ∀ t ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin p f (Set.Icc t₀ (t₀ + dt)) t‖ ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ (t₀ + dt)) :
    ‖f t - taylorPoly f p (Set.Icc t₀ (t₀ + dt)) t₀ t‖ ≤
      B / (p.factorial : ℝ) * dt ^ p := by
  have hab : t₀ < t₀ + dt := by linarith
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB t₀ (Set.left_mem_Icc.mpr hab.le))
  obtain ⟨d, hd⟩ : ∃ d : ℕ, p = d + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
  subst hd
  rw [taylorPoly_eq_taylorWithinEval f hp, Nat.add_sub_cancel]
  refine (norm_sub_taylorWithinEval_le hab hf hB ht).trans ?_
  gcongr <;> linarith [ht.1, ht.2]

private lemma norm_sub_taylorPolyDeriv_le {p : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hp : 1 ≤ p) {t₀ dt B : ℝ} (hdt : 0 < dt) {f : ℝ → E}
    (hf : ContDiffOn ℝ p f (Set.Icc t₀ (t₀ + dt)))
    (hB : ∀ t ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin p f (Set.Icc t₀ (t₀ + dt)) t‖ ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc t₀ (t₀ + dt)) {v : E}
    (hv : HasDerivWithinAt f v (Set.Icc t₀ (t₀ + dt)) x) :
    ‖v - taylorPolyDeriv f p (Set.Icc t₀ (t₀ + dt)) t₀ x‖ ≤
      (p : ℝ) / (p.factorial : ℝ) * B * dt ^ (p - 1) := by
  have hab : t₀ < t₀ + dt := by linarith
  let I : Set ℝ := Set.Icc t₀ (t₀ + dt)
  rw [← hv.derivWithin (uniqueDiffOn_Icc hab x hx)]
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have hP0 : taylorPolyDeriv f 1 I t₀ x = 0 := by
      simp [taylorPolyDeriv, eval_derivative_taylorTermPoly_zero]
    rw [hP0, sub_zero, ← iteratedDerivWithin_one]
    simpa using hB x hx
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, p = d + 2 := ⟨p - 2, by omega⟩
    subst hd
    let g : ℝ → E := derivWithin f I
    have hg_cd : ContDiffOn ℝ (d + 1) g I :=
      hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_cast)
    have hg_B : ∀ s ∈ I, ‖iteratedDerivWithin (d + 1) g I s‖ ≤ B := fun s hs ↦ by
      have heq : iteratedDerivWithin (d + 2) f I s = iteratedDerivWithin (d + 1) g I s := by
        rw [iteratedDerivWithin_succ']
      rw [← heq]
      exact hB s hs
    have hP_eq : taylorPolyDeriv f (d + 2) I t₀ x = taylorWithinEval g d I t₀ x := by
      rw [taylorPolyDeriv, Finset.sum_range_succ', eval_derivative_taylorTermPoly_zero, zero_smul,
        add_zero, taylor_within_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [eval_derivative_taylorTermPoly_succ, iteratedDerivWithin_succ']
    have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB t₀ (Set.left_mem_Icc.mpr hab.le))
    have hfac_eq : B / ((d + 1).factorial : ℝ) * dt ^ (d + 1) =
        ((d + 2 : ℕ) : ℝ) / ((d + 2).factorial : ℝ) * B * dt ^ (d + 2 - 1) := by
      have hd2 : ((d + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show d + 2 - 1 = d + 1 by omega, Nat.factorial_succ (d + 1), Nat.cast_mul]
      field_simp
    rw [hP_eq, ← hfac_eq]
    refine (norm_sub_taylorWithinEval_le hab hg_cd hg_B hx).trans ?_
    gcongr <;> linarith [hx.1, hx.2]

private lemma taylor_quad_bound_algebra {p : ℕ} (hp : 1 ≤ p) {dt B w₁ w₂ : ℝ} (hdt : 0 < dt) :
    (B / (p.factorial : ℝ) * dt ^ p) * dt +
        (|dt| * w₁ * (B / (p.factorial : ℝ) * dt ^ p) +
          |dt| ^ 2 * w₂ * ((p : ℝ) / (p.factorial : ℝ) * B * dt ^ (p - 1))) =
      (1 + w₁ + (p : ℝ) * w₂) / (p.factorial : ℝ) * B * dt ^ (p + 1) := by
  have hpow : dt ^ 2 * dt ^ (p - 1) = dt ^ (p + 1) := by
    rw [← pow_add, show 2 + (p - 1) = p + 1 by omega]
  rw [abs_of_pos hdt]
  calc
    B / (p.factorial : ℝ) * dt ^ p * dt +
        (dt * w₁ * (B / (p.factorial : ℝ) * dt ^ p) +
          dt ^ 2 * w₂ * ((p : ℝ) / (p.factorial : ℝ) * B * dt ^ (p - 1)))
        = (1 + w₁) / (p.factorial : ℝ) * B * (dt ^ p * dt) +
            (p : ℝ) * w₂ / (p.factorial : ℝ) * B * (dt ^ 2 * dt ^ (p - 1)) := by ring
    _ = (1 + w₁ + (p : ℝ) * w₂) / (p.factorial : ℝ) * B * dt ^ (p + 1) := by
        rw [← pow_succ, hpow]; ring

/-- **Banach-space Taylor remainder error bound for `quadOut`**: if `T` has all nodes in `[0, 1]`
and quadrature order `p ≥ 1`, then for `dt > 0` and `f : ℝ → E` of class `C^p` on `[t₀, t₀ + dt]`
with `‖f^{(p)}‖ ≤ B` and `HasDerivWithinAt f (df (t₀ + dt * c_j)) [t₀, t₀ + dt] (t₀ + dt * c_j)`,
the readout quadrature error is at most
`(1 + ‖b^{(1)}‖₁ + p ‖b^{(2)}‖₁) / p! * B * dt ^ (p + 1)`. -/
theorem norm_integral_sub_quadOut_le {s p : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : TwoDerivativeButcherTableau s}
    (hT_mem : T.IsInUnitInterval) (hT_ord : T.HasQuadratureOrder p) (hp : 1 ≤ p)
    {t₀ dt B : ℝ} (hdt : 0 < dt) {f df : ℝ → E}
    (hf : ContDiffOn ℝ p f (Set.Icc t₀ (t₀ + dt)))
    (hdf : ∀ j : Fin s,
      HasDerivWithinAt f (df (t₀ + dt * T.nodes j)) (Set.Icc t₀ (t₀ + dt))
        (t₀ + dt * T.nodes j))
    (hB : ∀ t ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin p f (Set.Icc t₀ (t₀ + dt)) t‖ ≤ B) :
    ‖(∫ t in t₀..(t₀ + dt), f t) - T.quadOut f df t₀ dt‖ ≤
      (1 + T.weightNorm1 + (p : ℝ) * T.weightNorm2) / (p.factorial : ℝ) * B * dt ^ (p + 1) := by
  have hab : t₀ < t₀ + dt := by linarith
  let I : Set ℝ := Set.Icc t₀ (t₀ + dt)
  let P : ℝ → E := taylorPoly f p I t₀
  let P' : ℝ → E := taylorPolyDeriv f p I t₀
  have hP_exact : T.quadOut P P' t₀ dt = ∫ t in t₀..(t₀ + dt), P t :=
    quadOut_taylorPoly hT_ord f I t₀ dt
  have hsplit : (∫ t in t₀..(t₀ + dt), f t) - T.quadOut f df t₀ dt =
      (∫ t in t₀..(t₀ + dt), (f t - P t)) -
        T.quadOut (fun t ↦ f t - P t) (fun t ↦ df t - P' t) t₀ dt := by
    rw [intervalIntegral.integral_sub (hf.continuousOn.intervalIntegrable_of_Icc hab.le)
      ((continuous_taylorPoly f p I t₀).intervalIntegrable _ _), ← quadOut_sub, hP_exact]
    abel
  set M₁ : ℝ := B / (p.factorial : ℝ) * dt ^ p
  set M₂ : ℝ := (p : ℝ) / (p.factorial : ℝ) * B * dt ^ (p - 1)
  have hrem1 : ∀ t ∈ I, ‖f t - P t‖ ≤ M₁ := fun t ht ↦ norm_sub_taylorPoly_le hp hdt hf hB ht
  have hint_bound : ‖∫ t in t₀..(t₀ + dt), (f t - P t)‖ ≤ M₁ * dt := by
    simpa [abs_of_pos hdt] using intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀)
      (b := t₀ + dt) (C := M₁) (f := fun t ↦ f t - P t) fun t ht ↦ by
        rw [Set.uIoc_of_le hab.le] at ht
        exact hrem1 t (Set.Ioc_subset_Icc_self ht)
  have hnode_mem : ∀ j : Fin s, t₀ + dt * T.nodes j ∈ I := fun j ↦
    ⟨by nlinarith [(hT_mem j).1], by nlinarith [(hT_mem j).2]⟩
  have hquad_bound :
      ‖T.quadOut (fun t ↦ f t - P t) (fun t ↦ df t - P' t) t₀ dt‖ ≤
        |dt| * T.weightNorm1 * M₁ + |dt| ^ 2 * T.weightNorm2 * M₂ :=
    T.norm_quadOut_le (fun j ↦ hrem1 _ (hnode_mem j))
      fun j ↦ norm_sub_taylorPolyDeriv_le hp hdt hf hB (hnode_mem j) (hdf j)
  calc
    ‖(∫ t in t₀..(t₀ + dt), f t) - T.quadOut f df t₀ dt‖
        = ‖(∫ t in t₀..(t₀ + dt), (f t - P t)) -
            T.quadOut (fun t ↦ f t - P t) (fun t ↦ df t - P' t) t₀ dt‖ := by rw [hsplit]
    _ ≤ ‖∫ t in t₀..(t₀ + dt), (f t - P t)‖ +
          ‖T.quadOut (fun t ↦ f t - P t) (fun t ↦ df t - P' t) t₀ dt‖ := norm_sub_le _ _
    _ ≤ M₁ * dt + (|dt| * T.weightNorm1 * M₁ + |dt| ^ 2 * T.weightNorm2 * M₂) :=
          add_le_add hint_bound hquad_bound
    _ = (1 + T.weightNorm1 + (p : ℝ) * T.weightNorm2) / (p.factorial : ℝ) * B * dt ^ (p + 1) :=
          taylor_quad_bound_algebra hp hdt

/-- **Banach-space Taylor remainder error bound for `quadRule`**: if `T` has all nodes in `[0, 1]`
and stage order `p ≥ 1`, then for `dt > 0`, every stage `i : Fin s`, and `f : ℝ → E` of class `C^p`
on `[t₀, t₀ + dt]` with `‖f^{(p)}‖ ≤ B` and
`HasDerivWithinAt f (df (t₀ + dt * c_j)) [t₀, t₀ + dt] (t₀ + dt * c_j)`, the internal quadrature
error is at most `(1 + ‖A^{(1)}‖_∞ + p ‖A^{(2)}‖_∞) / p! * B * dt ^ (p + 1)`. -/
theorem norm_integral_sub_quadRule_le {s p : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : TwoDerivativeButcherTableau s}
    (hT_mem : T.IsInUnitInterval) (hT_ord : T.HasStageOrder p) (hp : 1 ≤ p)
    {t₀ dt B : ℝ} (hdt : 0 < dt) {f df : ℝ → E}
    (hf : ContDiffOn ℝ p f (Set.Icc t₀ (t₀ + dt)))
    (hdf : ∀ j : Fin s,
      HasDerivWithinAt f (df (t₀ + dt * T.nodes j)) (Set.Icc t₀ (t₀ + dt))
        (t₀ + dt * T.nodes j))
    (hB : ∀ t ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin p f (Set.Icc t₀ (t₀ + dt)) t‖ ≤ B)
    (i : Fin s) :
    ‖(∫ t in t₀..(t₀ + dt * T.nodes i), f t) - T.quadRule f df t₀ dt i‖ ≤
      (1 + T.rowSumNorm1 + (p : ℝ) * T.rowSumNorm2) / (p.factorial : ℝ) * B * dt ^ (p + 1) := by
  have hab : t₀ < t₀ + dt := by linarith
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB t₀ (Set.left_mem_Icc.mpr hab.le))
  let I : Set ℝ := Set.Icc t₀ (t₀ + dt)
  let tᵢ : ℝ := t₀ + dt * T.nodes i
  let P : ℝ → E := taylorPoly f p I t₀
  let P' : ℝ → E := taylorPolyDeriv f p I t₀
  have hnode_mem : ∀ j : Fin s, t₀ + dt * T.nodes j ∈ I := fun j ↦
    ⟨by nlinarith [(hT_mem j).1], by nlinarith [(hT_mem j).2]⟩
  have htᵢ_le : t₀ ≤ tᵢ := (hnode_mem i).1
  have hsub_i : Set.Icc t₀ tᵢ ⊆ I := Set.Icc_subset_Icc_right (hnode_mem i).2
  have hP_exact : T.quadRule P P' t₀ dt i = ∫ t in t₀..tᵢ, P t :=
    quadRule_taylorPoly hT_ord f I t₀ dt i
  have hsplit : (∫ t in t₀..tᵢ, f t) - T.quadRule f df t₀ dt i =
      (∫ t in t₀..tᵢ, (f t - P t)) -
        T.quadRule (fun t ↦ f t - P t) (fun t ↦ df t - P' t) t₀ dt i := by
    have hf_int : IntervalIntegrable f MeasureTheory.volume t₀ tᵢ :=
      (hf.continuousOn.mono hsub_i).intervalIntegrable_of_Icc htᵢ_le
    rw [intervalIntegral.integral_sub hf_int
        ((continuous_taylorPoly f p I t₀).intervalIntegrable _ _),
      ← quadRule_sub, hP_exact]
    abel
  set M₁ : ℝ := B / (p.factorial : ℝ) * dt ^ p
  set M₂ : ℝ := (p : ℝ) / (p.factorial : ℝ) * B * dt ^ (p - 1)
  have hM₁ : 0 ≤ M₁ := by positivity
  have hrem1 : ∀ t ∈ I, ‖f t - P t‖ ≤ M₁ := fun t ht ↦ norm_sub_taylorPoly_le hp hdt hf hB ht
  have hint_bound : ‖∫ t in t₀..tᵢ, (f t - P t)‖ ≤ M₁ * dt := by
    have h1 : ‖∫ t in t₀..tᵢ, (f t - P t)‖ ≤ M₁ * |tᵢ - t₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        rw [Set.uIoc_of_le htᵢ_le] at ht
        exact hrem1 t (hsub_i (Set.Ioc_subset_Icc_self ht))
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hM₁)
    rw [abs_of_nonneg (sub_nonneg.mpr htᵢ_le)]
    linarith [(hnode_mem i).2]
  have hquad_bound :
      ‖T.quadRule (fun t ↦ f t - P t) (fun t ↦ df t - P' t) t₀ dt i‖ ≤
        |dt| * T.rowSumNorm1 * M₁ + |dt| ^ 2 * T.rowSumNorm2 * M₂ :=
    T.norm_quadRule_le (fun j ↦ hrem1 _ (hnode_mem j))
      (fun j ↦ norm_sub_taylorPolyDeriv_le hp hdt hf hB (hnode_mem j) (hdf j)) i
  calc
    ‖(∫ t in t₀..tᵢ, f t) - T.quadRule f df t₀ dt i‖
        = ‖(∫ t in t₀..tᵢ, (f t - P t)) -
            T.quadRule (fun t ↦ f t - P t) (fun t ↦ df t - P' t) t₀ dt i‖ := by rw [hsplit]
    _ ≤ ‖∫ t in t₀..tᵢ, (f t - P t)‖ +
          ‖T.quadRule (fun t ↦ f t - P t) (fun t ↦ df t - P' t) t₀ dt i‖ := norm_sub_le _ _
    _ ≤ M₁ * dt + (|dt| * T.rowSumNorm1 * M₁ + |dt| ^ 2 * T.rowSumNorm2 * M₂) :=
          add_le_add hint_bound hquad_bound
    _ = (1 + T.rowSumNorm1 + (p : ℝ) * T.rowSumNorm2) / (p.factorial : ℝ) * B * dt ^ (p + 1) :=
          taylor_quad_bound_algebra hp hdt

/-- Globally smooth (`ContDiff ℝ p f`) specialization of `norm_integral_sub_quadOut_le` using
`deriv f`. -/
theorem norm_integral_sub_quadOut_le_of_contDiff {s p : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : TwoDerivativeButcherTableau s}
    (hT_mem : T.IsInUnitInterval) (hT_ord : T.HasQuadratureOrder p) (hp : 1 ≤ p)
    {t₀ dt B : ℝ} (hdt : 0 < dt) {f : ℝ → E} (hf : ContDiff ℝ p f)
    (hB : ∀ t ∈ Set.Icc t₀ (t₀ + dt), ‖iteratedDeriv p f t‖ ≤ B) :
    ‖(∫ t in t₀..(t₀ + dt), f t) - T.quadOut f (deriv f) t₀ dt‖ ≤
      (1 + T.weightNorm1 + (p : ℝ) * T.weightNorm2) / (p.factorial : ℝ) * B * dt ^ (p + 1) := by
  have hab : t₀ < t₀ + dt := by linarith
  have hdiff : Differentiable ℝ f := hf.differentiable (by exact_mod_cast (by omega : p ≠ 0))
  refine T.norm_integral_sub_quadOut_le hT_mem hT_ord hp hdt hf.contDiffOn
    (fun j ↦ (hdiff _).hasDerivAt.hasDerivWithinAt) fun t ht ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hf.contDiffAt ht]
  exact hB t ht

/-- Globally smooth (`ContDiff ℝ p f`) specialization of `norm_integral_sub_quadRule_le` using
`deriv f`. -/
theorem norm_integral_sub_quadRule_le_of_contDiff {s p : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : TwoDerivativeButcherTableau s}
    (hT_mem : T.IsInUnitInterval) (hT_ord : T.HasStageOrder p) (hp : 1 ≤ p)
    {t₀ dt B : ℝ} (hdt : 0 < dt) {f : ℝ → E} (hf : ContDiff ℝ p f)
    (hB : ∀ t ∈ Set.Icc t₀ (t₀ + dt), ‖iteratedDeriv p f t‖ ≤ B) (i : Fin s) :
    ‖(∫ t in t₀..(t₀ + dt * T.nodes i), f t) - T.quadRule f (deriv f) t₀ dt i‖ ≤
      (1 + T.rowSumNorm1 + (p : ℝ) * T.rowSumNorm2) / (p.factorial : ℝ) * B * dt ^ (p + 1) := by
  have hab : t₀ < t₀ + dt := by linarith
  have hdiff : Differentiable ℝ f := hf.differentiable (by exact_mod_cast (by omega : p ≠ 0))
  refine T.norm_integral_sub_quadRule_le hT_mem hT_ord hp hdt hf.contDiffOn
    (fun j ↦ (hdiff _).hasDerivAt.hasDerivWithinAt) (fun t ht ↦ ?_) i
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hf.contDiffAt ht]
  exact hB t ht

/-- Order-`2 * s + 1` stage quadrature error bound for `hermiteBirkhoff c` on injective
unit-interval nodes `c` (`0 < s`). -/
theorem norm_integral_sub_quadRule_hermiteBirkhoff_le {s : ℕ} (hs : 0 < s) {c : Fin s → ℝ}
    (hc : Function.Injective c) (hc_mem : ∀ j : Fin s, c j ∈ Set.Icc (0 : ℝ) 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {t₀ dt B : ℝ} (hdt : 0 < dt) {f df : ℝ → E}
    (hf : ContDiffOn ℝ (2 * s) f (Set.Icc t₀ (t₀ + dt)))
    (hdf : ∀ j : Fin s,
      HasDerivWithinAt f (df (t₀ + dt * c j)) (Set.Icc t₀ (t₀ + dt)) (t₀ + dt * c j))
    (hB : ∀ t ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin (2 * s) f (Set.Icc t₀ (t₀ + dt)) t‖ ≤ B)
    (i : Fin s) :
    ‖(∫ t in t₀..(t₀ + dt * c i), f t) - (hermiteBirkhoff c).quadRule f df t₀ dt i‖ ≤
      (1 + (hermiteBirkhoff c).rowSumNorm1 + 2 * (s : ℝ) * (hermiteBirkhoff c).rowSumNorm2) /
        ((2 * s).factorial : ℝ) * B * dt ^ (2 * s + 1) := by
  simpa using norm_integral_sub_quadRule_le (T := hermiteBirkhoff c)
    (fun j ↦ by simpa [hermiteBirkhoff_nodes_apply] using hc_mem j)
    (hermiteBirkhoff_hasStageOrder hc) (by omega) hdt hf hdf hB i

/-- Order-`2 * s + 1` step quadrature error bound for `hermiteBirkhoff c` on injective
unit-interval nodes `c` (`0 < s`). -/
theorem norm_integral_sub_quadOut_hermiteBirkhoff_le {s : ℕ} (hs : 0 < s) {c : Fin s → ℝ}
    (hc : Function.Injective c) (hc_mem : ∀ j : Fin s, c j ∈ Set.Icc (0 : ℝ) 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {t₀ dt B : ℝ} (hdt : 0 < dt) {f df : ℝ → E}
    (hf : ContDiffOn ℝ (2 * s) f (Set.Icc t₀ (t₀ + dt)))
    (hdf : ∀ j : Fin s,
      HasDerivWithinAt f (df (t₀ + dt * c j)) (Set.Icc t₀ (t₀ + dt)) (t₀ + dt * c j))
    (hB : ∀ t ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin (2 * s) f (Set.Icc t₀ (t₀ + dt)) t‖ ≤ B) :
    ‖(∫ t in t₀..(t₀ + dt), f t) - (hermiteBirkhoff c).quadOut f df t₀ dt‖ ≤
      (1 + (hermiteBirkhoff c).weightNorm1 + 2 * (s : ℝ) * (hermiteBirkhoff c).weightNorm2) /
        ((2 * s).factorial : ℝ) * B * dt ^ (2 * s + 1) := by
  simpa using norm_integral_sub_quadOut_le (T := hermiteBirkhoff c)
    (fun j ↦ by simpa [hermiteBirkhoff_nodes_apply] using hc_mem j)
    (hermiteBirkhoff_hasQuadratureOrder hc) (by omega) hdt hf hdf hB

end TaylorRemainder

end TwoDerivativeButcherTableau

end NumericalAnalysis
