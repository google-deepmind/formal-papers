module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.Analysis.MvPolynomial.MarkovBernstein.Univariate
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Gauss–Lobatto–Legendre Nodes, Weights, and Sonin–Pólya Bounds on `[-1, 1]`

Gauss–Lobatto–Legendre (GLL) nodes, weights, and Lagrange interpolation operator on `[-1, 1]`,
exact closed-form expressions for the GLL Lagrange basis polynomials and quadrature weights, the
discrete orthonormality Parseval identity, Sonin–Pólya energy bounds for Legendre polynomials, and
Sturm–Picone angular separation and weight bounds.

## Main declarations

* **GLL nodes, weights, and interpolation on `[-1, 1]`**:
  `Quadrature.gaussLobattoNodes`, `Quadrature.gaussLobattoWeights`,
  `Quadrature.gaussLobattoInterp`, with endpoint values (`±1`), strict monotonicity, interior
  characterization as roots of `(Polynomial.legendre p).derivative`, exact reproduction on `Π_p`,
  linearity, and Lebesgue-sum stability `Quadrature.abs_eval_gaussLobattoInterp_le`.
* **Exact GLL formulas and discrete Parseval**:
  `Quadrature.nodal_poly_eq_neg_mul_basis`, `Quadrature.legendre_ne_zero_gaussLobattoNodes`,
  `Quadrature.eval_basis_gaussLobattoNodes`, `Quadrature.gaussLobattoWeights_eq`, and
  `Quadrature.sum_basis_sq_div_gaussLobattoWeights`.
* **Sonin–Pólya energy bounds and Sturm–Picone node/weight estimates**:
  `Quadrature.sonin_polya_bounds`, `Quadrature.sqrt_sin_mul_abs_legendre_le`,
  `Quadrature.sin_mul_sqrt_sin_mul_abs_deriv_legendre_le`,
  `Quadrature.arccos_neg_gaussLobattoNodes_gap`,
  `Quadrature.gaussLobattoWeights_interior_le`, and `Quadrature.gaussLobattoWeights_le`.

## References

* Fabian Rohner, Christoph Schwab, *Higher-Order QMC $hp$-FEM UQ for Singular Perturbation:
  Reaction-Diffusion with Gevrey-Parametric Reaction Coefficient*, arXiv:2610.39738 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial Real

namespace Quadrature

private lemma continuous_poly_eval (q : ℝ[X]) : Continuous fun x : ℝ ↦ q.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (q.hasDerivAt x).continuousAt

private lemma intervalIntegrable_poly (q : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ q.eval x) MeasureTheory.volume a b :=
  (continuous_poly_eval q).intervalIntegrable a b

private lemma coeff_mul_top {P Q : ℝ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).coeff (P.natDegree + Q.natDegree) = P.coeff P.natDegree * Q.coeff Q.natDegree := by
  rw [← Polynomial.natDegree_mul hP hQ, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff, Polynomial.leadingCoeff]

private lemma integral_sum_legendre_mul (n : ℕ) (c : ℕ → ℝ) (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, (∑ j ∈ Finset.range n, Polynomial.C (c j) * Polynomial.legendre j).eval x *
        (Polynomial.legendre k).eval x =
      if k < n then c k * (2 / (2 * (k : ℝ) + 1)) else 0 := by
  have hfun : ∀ x, (∑ j ∈ Finset.range n, Polynomial.C (c j) * Polynomial.legendre j).eval x *
      (Polynomial.legendre k).eval x = ∑ j ∈ Finset.range n,
        (Polynomial.C (c j) * Polynomial.legendre j * Polynomial.legendre k).eval x := fun x ↦ by
    rw [Polynomial.eval_finsetSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]
  simp_rw [hfun]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ intervalIntegrable_poly _ (-1) 1]
  have hterm : ∀ j, ∫ x in (-1 : ℝ)..1,
      (Polynomial.C (c j) * Polynomial.legendre j * Polynomial.legendre k).eval x =
      c j * (if j = k then 2 / (2 * (j : ℝ) + 1) else 0) := fun j ↦ by
    simp_rw [Polynomial.eval_mul, Polynomial.eval_C, mul_assoc, intervalIntegral.integral_const_mul,
      Polynomial.integral_legendre_mul_legendre]
  simp_rw [hterm]
  split_ifs with hkn
  · rw [Finset.sum_eq_single k (fun _ _ hjk ↦ by simp [hjk])
      (fun hk ↦ absurd (Finset.mem_range.mpr hkn) hk)]; simp
  · exact Finset.sum_eq_zero fun j hj ↦ by
      have := Finset.mem_range.mp hj; simp [show j ≠ k by omega]

/-! ### Gauss–Lobatto–Legendre nodes, weights, and interpolation on `[-1, 1]` -/

/-- The `(p + 1)`-point Gauss–Lobatto–Legendre nodes on `[-1, 1]`, obtained by mapping
`gaussLobattoUnitNodes p` affinely via `t ↦ 2 * t - 1`. -/
noncomputable def gaussLobattoNodes (p : ℕ) : Fin (p + 1) → ℝ :=
  fun j ↦ 2 * gaussLobattoUnitNodes p j - 1

theorem gaussLobattoNodes_def (p : ℕ) :
    gaussLobattoNodes p = fun j ↦ 2 * gaussLobattoUnitNodes p j - 1 := rfl

@[grind =]
theorem gaussLobattoNodes_apply (p : ℕ) (j : Fin (p + 1)) :
    gaussLobattoNodes p j = 2 * gaussLobattoUnitNodes p j - 1 := rfl

/-- The initial Gauss–Lobatto–Legendre node on `[-1, 1]` is `-1`. -/
@[simp, grind =]
theorem gaussLobattoNodes_zero (p : ℕ) : gaussLobattoNodes p 0 = -1 := by
  simp [gaussLobattoNodes_apply, gaussLobattoUnitNodes_zero]

/-- For `1 ≤ p`, the final Gauss–Lobatto–Legendre node on `[-1, 1]` is `1`. -/
theorem gaussLobattoNodes_last {p : ℕ} (hp : 1 ≤ p) : gaussLobattoNodes p (Fin.last p) = 1 := by
  rw [gaussLobattoNodes_apply, gaussLobattoUnitNodes_last hp]; norm_num

/-- For `1 ≤ p`, the Gauss–Lobatto–Legendre nodes on `[-1, 1]` are strictly increasing. -/
theorem strictMono_gaussLobattoNodes {p : ℕ} (hp : 1 ≤ p) :
    StrictMono (gaussLobattoNodes p) := fun _ _ hij ↦ by
  simp only [gaussLobattoNodes_apply]; linarith [strictMono_gaussLobattoUnitNodes hp hij]

/-- For every `p : ℕ`, the Gauss–Lobatto–Legendre nodes on `[-1, 1]` are pairwise distinct. -/
theorem injective_gaussLobattoNodes (p : ℕ) : Function.Injective (gaussLobattoNodes p) := by
  intro i j hij; apply injective_gaussLobattoUnitNodes p
  simp only [gaussLobattoNodes_apply] at hij; linarith

/-- Every Gauss–Lobatto–Legendre node on `[-1, 1]` lies in `[-1, 1]`. -/
theorem gaussLobattoNodes_mem_Icc (p : ℕ) (j : Fin (p + 1)) :
    gaussLobattoNodes p j ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := gaussLobattoUnitNodes_mem_Icc p j
  exact ⟨by simp [gaussLobattoNodes_apply]; linarith [h.1],
    by simp [gaussLobattoNodes_apply]; linarith [h.2]⟩

/-- Every interior Gauss–Lobatto–Legendre node lies in `(-1, 1)`. -/
theorem gaussLobattoNodes_interior_mem_Ioo {p : ℕ} (hp : 1 ≤ p) {j : Fin (p + 1)}
    (hj0 : j.val ≠ 0) (hjp : j.val ≠ p) : gaussLobattoNodes p j ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨by rw [← gaussLobattoNodes_zero p]
      exact strictMono_gaussLobattoNodes hp (Fin.pos_of_ne_zero fun h ↦ hj0 (by simp [h])),
   by rw [← gaussLobattoNodes_last hp]
      exact strictMono_gaussLobattoNodes hp
        (lt_of_le_of_ne (Fin.le_last j) fun h ↦ hjp (by simp [h]))⟩

private lemma eval_derivative_legendre_two_mul_sub_one (p : ℕ) (t : ℝ) :
    2 * (Polynomial.legendre p).derivative.eval (2 * t - 1) =
      (-1 : ℝ) ^ p * (shiftedLegendreReal p).derivative.eval t := by
  have heq : (fun s : ℝ ↦ (Polynomial.legendre p).eval (2 * s - 1)) =
      fun s : ℝ ↦ (-1 : ℝ) ^ p * (shiftedLegendreReal p).eval s := funext fun s ↦ by
    rw [Polynomial.legendre_eval_eq_neg_one_pow_mul_aeval_add_one_div_two,
      show (2 * s - 1 + 1) / 2 = s by ring, shiftedLegendreReal_def, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map]; rfl
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  have h1 := ((Polynomial.legendre p).hasDerivAt (2 * t - 1)).comp t hlin
  change HasDerivAt (fun s : ℝ ↦ (Polynomial.legendre p).eval (2 * s - 1)) _ t at h1
  rw [heq] at h1
  linarith [h1.unique (((shiftedLegendreReal p).hasDerivAt t).const_mul ((-1 : ℝ) ^ p))]

/-- Every Gauss–Lobatto–Legendre node for `1 ≤ p` is a root of `(1 - X ^ 2) * P_p'`. -/
theorem eval_nodal_legendre_gaussLobattoNodes {p : ℕ} (hp : 1 ≤ p) (j : Fin (p + 1)) :
    ((1 - Polynomial.X ^ 2) * (Polynomial.legendre p).derivative).eval
      (gaussLobattoNodes p j) = 0 := by
  have hunit := eval_lobattoPoly_gaussLobattoUnitNodes hp j
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X] at hunit
  have hd := eval_derivative_legendre_two_mul_sub_one p (gaussLobattoUnitNodes p j)
  have hpow : ((-1 : ℝ) ^ p) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hprod : ((-1 : ℝ) ^ p * 2) * (((1 - Polynomial.X ^ 2) *
      (Polynomial.legendre p).derivative).eval (gaussLobattoNodes p j)) = 0 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, gaussLobattoNodes_apply]
    linear_combination 4 * (gaussLobattoUnitNodes p j * (1 - gaussLobattoUnitNodes p j)) *
      ((-1 : ℝ) ^ p * hd + (shiftedLegendreReal p).derivative.eval (gaussLobattoUnitNodes p j) *
        hpow) + 4 * hunit
  exact (mul_eq_zero.mp hprod).resolve_left (by positivity)

/-- Every interior Gauss–Lobatto–Legendre node for `1 ≤ p` is a root of
`(Polynomial.legendre p).derivative`. -/
theorem eval_derivative_legendre_gaussLobattoNodes {p : ℕ} (hp : 1 ≤ p) {j : Fin (p + 1)}
    (hj0 : j.val ≠ 0) (hjp : j.val ≠ p) :
    (Polynomial.legendre p).derivative.eval (gaussLobattoNodes p j) = 0 := by
  have h := eval_nodal_legendre_gaussLobattoNodes hp j
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X] at h
  have hmem := gaussLobattoNodes_interior_mem_Ioo hp hj0 hjp
  exact (mul_eq_zero.mp h).resolve_left (by nlinarith [hmem.1, hmem.2] : (0 : ℝ) < _).ne'

/-- The `(p + 1)`-point Gauss–Lobatto–Legendre quadrature weights on `[-1, 1]`. -/
noncomputable def gaussLobattoWeights (p : ℕ) (j : Fin (p + 1)) : ℝ :=
  2 * (gaussLobattoUnitRule p).weights j

theorem gaussLobattoWeights_def (p : ℕ) :
    gaussLobattoWeights p = fun j ↦ 2 * (gaussLobattoUnitRule p).weights j := rfl

@[simp, grind =]
theorem gaussLobattoWeights_apply (p : ℕ) (j : Fin (p + 1)) :
    gaussLobattoWeights p j = 2 * (gaussLobattoUnitRule p).weights j := rfl

/-- For `1 ≤ p`, every Gauss–Lobatto–Legendre weight on `[-1, 1]` is strictly positive. -/
theorem gaussLobattoWeights_pos {p : ℕ} (hp : 1 ≤ p) (j : Fin (p + 1)) :
    0 < gaussLobattoWeights p j := mul_pos two_pos (isPositive_gaussLobattoUnitRule hp j)

/-- Exactness of Gauss–Lobatto–Legendre quadrature on `[-1, 1]` for polynomials of degree
`≤ 2 * p - 1` (`1 ≤ p`). -/
theorem sum_gaussLobattoWeights_mul_eval {p : ℕ} (hp : 1 ≤ p) {q : ℝ[X]}
    (hq : q.natDegree ≤ 2 * p - 1) :
    ∑ j : Fin (p + 1), gaussLobattoWeights p j * q.eval (gaussLobattoNodes p j) =
      ∫ x in (-1 : ℝ)..1, q.eval x := by
  have h := (isExactOfDegree_gaussLobattoUnitRule hp).evalInterval_poly (-1) 2 hq
  rw [UnitRule.evalInterval_apply, show (-1 : ℝ) + 2 = 1 by norm_num, smul_eq_mul,
    Finset.mul_sum] at h
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
  simp only [gaussLobattoWeights_apply, gaussLobattoNodes_apply, gaussLobattoUnitRule_nodes,
    smul_eq_mul]; ring_nf

/-- The Gauss–Lobatto–Legendre Lagrange interpolation operator on `[-1, 1]`. -/
noncomputable def gaussLobattoInterp (p : ℕ) (u : ℝ → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (gaussLobattoNodes p) (fun j ↦ u (gaussLobattoNodes p j))

theorem gaussLobattoInterp_def (p : ℕ) (u : ℝ → ℝ) :
    gaussLobattoInterp p u =
      Lagrange.interpolate Finset.univ (gaussLobattoNodes p)
        (fun j ↦ u (gaussLobattoNodes p j)) := rfl

theorem gaussLobattoInterp_apply (p : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    (gaussLobattoInterp p u).eval x =
      ∑ j : Fin (p + 1), u (gaussLobattoNodes p j) *
        (Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval x := by
  simp [gaussLobattoInterp_def, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]

/-- The Gauss–Lobatto–Legendre interpolant has degree at most `p`. -/
theorem natDegree_gaussLobattoInterp_le (p : ℕ) (u : ℝ → ℝ) :
    (gaussLobattoInterp p u).natDegree ≤ p := by
  have hdeg := Lagrange.degree_interpolate_lt (s := Finset.univ)
    (r := fun j ↦ u (gaussLobattoNodes p j)) (injective_gaussLobattoNodes p).injOn
  rw [Finset.card_univ, Fintype.card_fin] at hdeg
  rcases eq_or_ne (gaussLobattoInterp p u) 0 with h0 | hne
  · simp [h0]
  · rw [gaussLobattoInterp_def] at hne ⊢
    rw [Polynomial.degree_eq_natDegree hne] at hdeg
    exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hdeg)

/-- Nodal interpolation property of `gaussLobattoInterp`. -/
@[simp, grind =]
theorem eval_gaussLobattoInterp_node (p : ℕ) (u : ℝ → ℝ) (j : Fin (p + 1)) :
    (gaussLobattoInterp p u).eval (gaussLobattoNodes p j) = u (gaussLobattoNodes p j) :=
  Lagrange.eval_interpolate_at_node _ (injective_gaussLobattoNodes p).injOn (Finset.mem_univ j)

/-- Left endpoint reproduction: `(gaussLobattoInterp p u).eval (-1) = u (-1)`. -/
@[simp, grind =]
theorem eval_gaussLobattoInterp_neg_one (p : ℕ) (u : ℝ → ℝ) :
    (gaussLobattoInterp p u).eval (-1) = u (-1) := by
  rw [← gaussLobattoNodes_zero p]; exact eval_gaussLobattoInterp_node p u 0

/-- Right endpoint reproduction for `1 ≤ p`: `(gaussLobattoInterp p u).eval 1 = u 1`. -/
theorem eval_gaussLobattoInterp_one {p : ℕ} (hp : 1 ≤ p) (u : ℝ → ℝ) :
    (gaussLobattoInterp p u).eval 1 = u 1 := by
  rw [← gaussLobattoNodes_last hp]; exact eval_gaussLobattoInterp_node p u (Fin.last p)

/-- Exact polynomial reproduction on `Π_p`. -/
theorem gaussLobattoInterp_poly {p : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ p) :
    gaussLobattoInterp p (fun t ↦ q.eval t) = q := by
  have hdeg : q.degree < (Finset.univ : Finset (Fin (p + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hq))
  exact (Lagrange.eq_interpolate (injective_gaussLobattoNodes p).injOn hdeg).symm

@[simp, grind =]
theorem gaussLobattoInterp_zero (p : ℕ) : gaussLobattoInterp p (fun _ ↦ 0) = 0 := by
  simpa using gaussLobattoInterp_poly (p := p) (q := 0) (by simp)

theorem gaussLobattoInterp_add (p : ℕ) (u v : ℝ → ℝ) :
    gaussLobattoInterp p (fun t ↦ u t + v t) = gaussLobattoInterp p u + gaussLobattoInterp p v := by
  apply Polynomial.funext; intro x
  simp only [gaussLobattoInterp_apply, Polynomial.eval_add, add_mul, Finset.sum_add_distrib]

theorem gaussLobattoInterp_sub (p : ℕ) (u v : ℝ → ℝ) :
    gaussLobattoInterp p (fun t ↦ u t - v t) = gaussLobattoInterp p u - gaussLobattoInterp p v := by
  apply Polynomial.funext; intro x
  simp only [gaussLobattoInterp_apply, Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib]

theorem gaussLobattoInterp_smul (p : ℕ) (c : ℝ) (u : ℝ → ℝ) :
    gaussLobattoInterp p (fun t ↦ c * u t) = Polynomial.C c * gaussLobattoInterp p u := by
  apply Polynomial.funext; intro x
  simp only [gaussLobattoInterp_apply, Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum,
    mul_assoc]

theorem gaussLobattoInterp_congr (p : ℕ) {u v : ℝ → ℝ}
    (h : ∀ j : Fin (p + 1), u (gaussLobattoNodes p j) = v (gaussLobattoNodes p j)) :
    gaussLobattoInterp p u = gaussLobattoInterp p v := by
  apply Polynomial.funext; intro x
  simp only [gaussLobattoInterp_apply]; exact Finset.sum_congr rfl fun j _ ↦ by rw [h j]

/-- Pointwise Lebesgue stability bound for `gaussLobattoInterp` on `[-1, 1]`. -/
theorem abs_eval_gaussLobattoInterp_le (p : ℕ) {u : ℝ → ℝ} {M : ℝ}
    (hu : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |u t| ≤ M) (x : ℝ) :
    |(gaussLobattoInterp p u).eval x| ≤ Lagrange.lebesgueSum (gaussLobattoNodes p) x * M := by
  rw [gaussLobattoInterp_apply, Lagrange.lebesgueSum_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hu _ (gaussLobattoNodes_mem_Icc p j)) (abs_nonneg _)

/-! ### Legendre polynomial identities, exact GLL basis/weights, and discrete Parseval -/

private lemma one_sub_X_sq_mul_derivative_legendre {p : ℕ} (hp : 1 ≤ p) :
    (1 - Polynomial.X ^ 2) * (Polynomial.legendre p).derivative =
      Polynomial.C ((p : ℝ) * (p + 1) / (2 * p + 1)) *
        (Polynomial.legendre (p - 1) - Polynomial.legendre (p + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [Nat.add_sub_cancel]
  set L : ℝ[X] := (1 - Polynomial.X ^ 2) * (Polynomial.legendre (m + 1)).derivative
  set R : ℝ[X] := Polynomial.C (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) /
      (2 * ((m + 1 : ℕ) : ℝ) + 1)) * (Polynomial.legendre m - Polynomial.legendre (m + 2))
  have hdL : L.derivative = -Polynomial.C (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) *
      Polynomial.legendre (m + 1) := by
    have hd : L.derivative = (1 - Polynomial.X ^ 2) *
        Polynomial.derivative^[2] (Polynomial.legendre (m + 1)) -
        Polynomial.C (2 : ℝ) * Polynomial.X * (Polynomial.legendre (m + 1)).derivative := by
      simp only [L, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X_sq, zero_sub, Function.iterate_succ_apply', Function.iterate_zero,
        id_eq]; ring
    linear_combination hd + Polynomial.legendre_ode (m + 1)
  have hdR : R.derivative = -Polynomial.C (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) *
      Polynomial.legendre (m + 1) := by
    have htel := Polynomial.derivative_legendre_succ_two_sub m
    have hne : (2 * ((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    rw [show 2 * (m : ℝ) + 3 = 2 * ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring] at htel
    have hneg : (Polynomial.legendre m - Polynomial.legendre (m + 2)).derivative =
        -Polynomial.C (2 * ((m + 1 : ℕ) : ℝ) + 1) * Polynomial.legendre (m + 1) := by
      rw [Polynomial.derivative_sub]; linear_combination -htel
    rw [show R.derivative = Polynomial.C (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) /
          (2 * ((m + 1 : ℕ) : ℝ) + 1)) *
          (Polynomial.legendre m - Polynomial.legendre (m + 2)).derivative by
        simp only [R, Polynomial.derivative_C_mul],
      hneg, ← mul_assoc, ← Polynomial.C_neg, ← Polynomial.C_mul, ← Polynomial.C_neg]
    congr 2; field_simp [hne]
  have hd0 : (L - R).derivative = 0 := by rw [Polynomial.derivative_sub, hdL, hdR, sub_self]
  have hconst := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hd0)
  have h1 : (L - R).eval 1 = 0 := by
    simp only [L, R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.legendre_eval_one]
    ring
  rw [hconst, Polynomial.eval_C] at h1; rw [h1, map_zero] at hconst
  exact sub_eq_zero.mp hconst

private lemma coeff_legendre_succ (n : ℕ) :
    ((n : ℝ) + 1) * (Polynomial.legendre (n + 1)).coeff (n + 1) =
      (2 * (n : ℝ) + 1) * (Polynomial.legendre n).coeff n := by
  cases n with
  | zero => simp
  | succ m =>
    have h := congrArg (fun q : ℝ[X] ↦ q.coeff (m + 1))
      (Polynomial.derivative_legendre_succ_two_sub m)
    have h0 : (Polynomial.legendre m).derivative.coeff (m + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_derivative_le _).trans_lt
        (by simp))
    simp only [Polynomial.coeff_sub, Polynomial.coeff_derivative, h0, sub_zero,
      Polynomial.coeff_C_mul] at h
    push_cast at h ⊢; linear_combination h

/-- Exact GLL nodal polynomial identity: for `1 ≤ p` and every `j : Fin (p + 1)`,
`(1 - X ^ 2) * P_p' = -p(p + 1) P_p(x_j) (X - x_j) ℓ_j(X)`. -/
theorem nodal_poly_eq_neg_mul_basis {p : ℕ} (hp : 1 ≤ p) (j : Fin (p + 1)) :
    (1 - Polynomial.X ^ 2) * (Polynomial.legendre p).derivative =
      Polynomial.C (-((p : ℝ) * (p + 1) * (Polynomial.legendre p).eval (gaussLobattoNodes p j))) *
        ((Polynomial.X - Polynomial.C (gaussLobattoNodes p j)) *
          Lagrange.basis Finset.univ (gaussLobattoNodes p) j) := by
  set ω : ℝ[X] := (1 - Polynomial.X ^ 2) * (Polynomial.legendre p).derivative
  set xj : ℝ := gaussLobattoNodes p j
  have hroot : ω.eval xj = 0 := eval_nodal_legendre_gaussLobattoNodes hp j
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hω_deriv : ω.derivative = -Polynomial.C ((p : ℝ) * (p + 1)) * Polynomial.legendre p := by
    have hd : ω.derivative = (1 - Polynomial.X ^ 2) *
        Polynomial.derivative^[2] (Polynomial.legendre p) -
        Polynomial.C (2 : ℝ) * Polynomial.X * (Polynomial.legendre p).derivative := by
      simp only [ω, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X_sq, zero_sub, Function.iterate_succ_apply', Function.iterate_zero,
        id_eq]; ring
    linear_combination hd + Polynomial.legendre_ode p
  have hqxj : q.eval xj = -((p : ℝ) * (p + 1) * (Polynomial.legendre p).eval xj) := by
    have hd := congrArg (fun r : ℝ[X] ↦ r.derivative.eval xj) hq
    simp only [hω_deriv, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_mul,
      Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, zero_mul, add_zero] at hd; linarith
  have hq_deg : q.natDegree ≤ p := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · have hω_deg : ω.natDegree ≤ p + 1 := Polynomial.natDegree_mul_le.trans <| by
        have h1 : (1 - Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        have h2 : (Polynomial.legendre p).derivative.natDegree ≤ p - 1 :=
          (Polynomial.natDegree_derivative_le _).trans (by simp)
        omega
      rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero xj) hq0,
        Polynomial.natDegree_X_sub_C] at hω_deg; omega
  have hq_eq : q = Polynomial.C (q.eval xj) *
      Lagrange.basis Finset.univ (gaussLobattoNodes p) j := by
    conv_lhs => rw [← gaussLobattoInterp_poly hq_deg, gaussLobattoInterp_def,
      Lagrange.interpolate_apply]
    rw [Finset.sum_eq_single j]
    · intro i _ hij
      have hri : ω.eval (gaussLobattoNodes p i) = 0 := eval_nodal_legendre_gaussLobattoNodes hp i
      rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hri
      have hne : gaussLobattoNodes p i - xj ≠ 0 :=
        sub_ne_zero.mpr fun heq ↦ hij (injective_gaussLobattoNodes p heq)
      rw [(mul_eq_zero.mp hri).resolve_left hne, map_zero, zero_mul]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hq, hq_eq, hqxj]; ring

/-- For `1 ≤ p`, `Polynomial.legendre p` never vanishes at any Gauss–Lobatto–Legendre node. -/
theorem legendre_ne_zero_gaussLobattoNodes {p : ℕ} (hp : 1 ≤ p) (j : Fin (p + 1)) :
    (Polynomial.legendre p).eval (gaussLobattoNodes p j) ≠ 0 := by
  intro h0
  have h := nodal_poly_eq_neg_mul_basis hp j
  rw [h0, mul_zero, neg_zero, map_zero, zero_mul] at h
  have h1X : (1 - Polynomial.X ^ 2 : ℝ[X]) ≠ 0 := fun h1 ↦ by
    have := congrArg (Polynomial.eval (0 : ℝ)) h1; norm_num at this
  have hderiv : (Polynomial.legendre p).derivative ≠ 0 := fun hd ↦ by
    have hc := congrArg (fun r : ℝ[X] ↦ r.coeff (p - 1)) hd
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero,
      show p - 1 + 1 = p by omega] at hc
    have hlead : (Polynomial.legendre p).coeff p ≠ 0 := by
      have := Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero p)
      rwa [Polynomial.leadingCoeff, Polynomial.natDegree_legendre] at this
    exact hlead ((mul_eq_zero.mp hc).resolve_right (by positivity))
  exact mul_ne_zero h1X hderiv h

/-- Exact GLL Lagrange basis evaluation formula for `x ≠ gaussLobattoNodes p j`. -/
theorem eval_basis_gaussLobattoNodes {p : ℕ} (hp : 1 ≤ p) (j : Fin (p + 1)) {x : ℝ}
    (hx : x ≠ gaussLobattoNodes p j) :
    (Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval x =
      -((1 - x ^ 2) * (Polynomial.legendre p).derivative.eval x) /
        ((p : ℝ) * (p + 1) * (Polynomial.legendre p).eval (gaussLobattoNodes p j) *
          (x - gaussLobattoNodes p j)) := by
  have h := congrArg (Polynomial.eval x) (nodal_poly_eq_neg_mul_basis hp j)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at h
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have hPne : (Polynomial.legendre p).eval (gaussLobattoNodes p j) ≠ 0 :=
    legendre_ne_zero_gaussLobattoNodes hp j
  have hxne : x - gaussLobattoNodes p j ≠ 0 := sub_ne_zero.mpr hx
  field_simp [hp0, hp1, hPne, hxne]; linarith

private lemma sum_gaussLobattoWeights_mul_legendre_sq {p : ℕ} (hp : 1 ≤ p) :
    ∑ j : Fin (p + 1), gaussLobattoWeights p j *
        ((Polynomial.legendre p).eval (gaussLobattoNodes p j)) ^ 2 = 2 / (p : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have h2p1 : (2 * (p : ℝ) + 1) ≠ 0 := by positivity
  have h2pm1 : 2 * ((p - 1 : ℕ) : ℝ) + 1 = 2 * (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp, Nat.cast_one]; ring
  have h2pm1_ne : 2 * (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  set c : ℝ := (2 * (p : ℝ) - 1) / (p : ℝ) ^ 2
  set R : ℝ[X] := Polynomial.legendre p ^ 2 +
    Polynomial.C c * ((1 - Polynomial.X ^ 2) * (Polynomial.legendre p).derivative) *
      Polynomial.legendre (p - 1)
  have hω := one_sub_X_sq_mul_derivative_legendre hp
  have hR_deg : R.natDegree ≤ 2 * p - 1 := by
    have hω_deg : ((1 - Polynomial.X ^ 2) *
        (Polynomial.legendre p).derivative).natDegree ≤ p + 1 := by
      rw [hω]
      exact (Polynomial.natDegree_C_mul_le _ _).trans <|
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp; omega) (by simp))
    have hle : R.natDegree ≤ 2 * p := (Polynomial.natDegree_add_le _ _).trans <| max_le
      (by rw [Polynomial.natDegree_pow, Polynomial.natDegree_legendre])
      (Polynomial.natDegree_mul_le.trans <| by
        rw [Polynomial.natDegree_legendre]
        have := (Polynomial.natDegree_C_mul_le c _).trans hω_deg
        omega)
    have htop : R.coeff (2 * p) = 0 := by
      have h1 := coeff_legendre_succ p
      have h2 := coeff_legendre_succ (p - 1)
      rw [Nat.sub_add_cancel hp, h2pm1] at h2
      have hcast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by rw [Nat.cast_sub hp, Nat.cast_one]; ring
      rw [hcast] at h2
      have hc1 : (Polynomial.legendre p ^ 2).coeff (2 * p) =
          ((Polynomial.legendre p).coeff p) ^ 2 := by
        rw [sq, show 2 * p = (Polynomial.legendre p).natDegree + (Polynomial.legendre p).natDegree
            by simp [two_mul],
          coeff_mul_top (Polynomial.legendre_ne_zero p) (Polynomial.legendre_ne_zero p),
          Polynomial.natDegree_legendre, sq]
      have hzero : (Polynomial.legendre (p - 1) *
          Polynomial.legendre (p - 1)).coeff (2 * p) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (Polynomial.natDegree_mul_le.trans_lt (by simp; omega))
      have hcross : (Polynomial.legendre (p + 1) *
          Polynomial.legendre (p - 1)).coeff (2 * p) =
          (Polynomial.legendre (p + 1)).coeff (p + 1) *
            (Polynomial.legendre (p - 1)).coeff (p - 1) := by
        rw [show 2 * p = (Polynomial.legendre (p + 1)).natDegree +
            (Polynomial.legendre (p - 1)).natDegree by simp; omega,
          coeff_mul_top (Polynomial.legendre_ne_zero _) (Polynomial.legendre_ne_zero _),
          Polynomial.natDegree_legendre, Polynomial.natDegree_legendre]
      simp only [R, hω, mul_assoc, Polynomial.coeff_add, hc1, Polynomial.coeff_C_mul, sub_mul,
        Polynomial.coeff_sub, hzero, hcross, zero_sub, c]
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      have hA : (Polynomial.legendre (p + 1)).coeff (p + 1) =
          (2 * (p : ℝ) + 1) / ((p : ℝ) + 1) * (Polynomial.legendre p).coeff p := by
        rw [div_mul_eq_mul_div, eq_div_iff hp1]; linarith
      have hB : (Polynomial.legendre (p - 1)).coeff (p - 1) =
          (p : ℝ) / (2 * (p : ℝ) - 1) * (Polynomial.legendre p).coeff p := by
        rw [div_mul_eq_mul_div, eq_div_iff h2pm1_ne]; linarith
      rw [hA, hB]; field_simp [hp0, hp1, h2p1, h2pm1_ne]; ring
    rcases eq_or_ne R 0 with h0 | hne
    · simp [h0]
    · have : R.natDegree ≠ 2 * p := fun heq ↦
        Polynomial.leadingCoeff_ne_zero.mpr hne (by rw [Polynomial.leadingCoeff, heq]; exact htop)
      omega
  have hsum : ∑ j : Fin (p + 1), gaussLobattoWeights p j *
      ((Polynomial.legendre p).eval (gaussLobattoNodes p j)) ^ 2 =
      ∫ x in (-1 : ℝ)..1, R.eval x := by
    rw [← sum_gaussLobattoWeights_mul_eval hp hR_deg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [R, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      eval_nodal_legendre_gaussLobattoNodes hp j, mul_zero, zero_mul, add_zero]
  rw [hsum]
  have hfun : (fun x : ℝ ↦ R.eval x) = fun x ↦
      (Polynomial.legendre p * Polynomial.legendre p).eval x +
      (Polynomial.C (c * ((p : ℝ) * (p + 1) / (2 * p + 1))) *
        (Polynomial.legendre (p - 1) * Polynomial.legendre (p - 1) -
          Polynomial.legendre (p + 1) * Polynomial.legendre (p - 1))).eval x := by
    ext x; simp only [R, hω, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub]; ring
  rw [hfun, intervalIntegral.integral_add (intervalIntegrable_poly _ _ _)
      (intervalIntegrable_poly _ _ _)]
  simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub
      (intervalIntegrable_poly (Polynomial.legendre (p - 1) * Polynomial.legendre (p - 1)) _ _)
      (intervalIntegrable_poly (Polynomial.legendre (p + 1) * Polynomial.legendre (p - 1)) _ _)]
  simp_rw [Polynomial.eval_mul]
  rw [Polynomial.integral_legendre_mul_legendre, Polynomial.integral_legendre_mul_legendre,
    Polynomial.integral_legendre_mul_legendre, ite_eq_left rfl, ite_eq_left rfl,
    ite_eq_right (by omega : p + 1 ≠ p - 1), h2pm1]
  simp only [c]; field_simp [hp0, h2p1, h2pm1_ne]; ring

private lemma basis_gaussLobattoNodes_eq_sum_legendre {p : ℕ} (hp : 1 ≤ p) (j : Fin (p + 1)) :
    Lagrange.basis Finset.univ (gaussLobattoNodes p) j =
      ∑ k ∈ Finset.range p,
        Polynomial.C ((2 * (k : ℝ) + 1) / 2 * gaussLobattoWeights p j *
          (Polynomial.legendre k).eval (gaussLobattoNodes p j)) * Polynomial.legendre k +
      Polynomial.C (1 / (((p : ℝ) + 1) * (Polynomial.legendre p).eval (gaussLobattoNodes p j))) *
        Polynomial.legendre p := by
  set ℓ : ℝ[X] := Lagrange.basis Finset.univ (gaussLobattoNodes p) j
  have hℓ_deg : ℓ.natDegree ≤ p := by
    have hd := Lagrange.natDegree_basis (injective_gaussLobattoNodes p).injOn (Finset.mem_univ j)
    simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd; exact hd.le
  obtain ⟨c, hc⟩ := Polynomial.exists_eq_sum_legendre
    (lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hℓ_deg)))
  have hck : ∀ k < p, c k = (2 * (k : ℝ) + 1) / 2 * gaussLobattoWeights p j *
      (Polynomial.legendre k).eval (gaussLobattoNodes p j) := fun k hk ↦ by
    have hq := sum_gaussLobattoWeights_mul_eval hp
      (Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_legendre]; omega) :
        (ℓ * Polynomial.legendre k).natDegree ≤ 2 * p - 1)
    rw [Finset.sum_eq_single j] at hq
    · rw [Polynomial.eval_mul,
        Lagrange.eval_basis_self (injective_gaussLobattoNodes p).injOn (Finset.mem_univ j),
        one_mul] at hq
      simp_rw [Polynomial.eval_mul] at hq
      rw [hc, integral_sum_legendre_mul, ite_eq_left (by omega)] at hq
      have h2k1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h2k1] at hq ⊢; linarith
    · intro i _ hij
      rw [Polynomial.eval_mul, Lagrange.eval_basis_of_ne hij.symm (Finset.mem_univ i),
        zero_mul, mul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hcp : c p = 1 / (((p : ℝ) + 1) * (Polynomial.legendre p).eval (gaussLobattoNodes p j)) := by
    have hnod := nodal_poly_eq_neg_mul_basis hp j
    rw [one_sub_X_sq_mul_derivative_legendre hp] at hnod
    have htop := congrArg (fun r : ℝ[X] ↦ r.coeff (p + 1)) hnod
    have hX_sub : ((Polynomial.X - Polynomial.C (gaussLobattoNodes p j)) * ℓ).coeff (p + 1) =
        ℓ.coeff p := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : ℓ.natDegree < p + 1), mul_zero,
        sub_zero]
    have hℓp : ℓ.coeff p = c p * (Polynomial.legendre p).coeff p := by
      have hsum_c : ℓ.coeff p = ∑ k ∈ Finset.range (p + 1),
          (Polynomial.C (c k) * Polynomial.legendre k).coeff p := by
        rw [hc]; exact map_sum (Polynomial.lcoeff ℝ p) _ _
      rw [hsum_c, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [Polynomial.natDegree_legendre]; exact Finset.mem_range.mp hk), mul_zero],
        zero_add, Polynomial.coeff_C_mul]
    have hpm1_zero : (Polynomial.legendre (p - 1)).coeff (p + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by simp)
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, hpm1_zero, zero_sub, mul_neg] at htop
    change -(↑p * (↑p + 1) / (2 * ↑p + 1) * (Polynomial.legendre (p + 1)).coeff (p + 1)) =
      -(↑p * (↑p + 1) * (Polynomial.legendre p).eval (gaussLobattoNodes p j)) *
        ((Polynomial.X - Polynomial.C (gaussLobattoNodes p j)) * ℓ).coeff (p + 1) at htop
    rw [hX_sub, hℓp] at htop
    have hlead := coeff_legendre_succ p
    have hlead_ne : (Polynomial.legendre p).coeff p ≠ 0 := by
      have := Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero p)
      rwa [Polynomial.leadingCoeff, Polynomial.natDegree_legendre] at this
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    have h2p1 : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
    have hPne := legendre_ne_zero_gaussLobattoNodes hp j
    have hA : (Polynomial.legendre (p + 1)).coeff (p + 1) =
        (2 * (p : ℝ) + 1) / ((p : ℝ) + 1) * (Polynomial.legendre p).coeff p := by
      rw [div_mul_eq_mul_div, eq_div_iff hp1]; linarith
    rw [hA] at htop
    field_simp [hp0, hp1, h2p1, hlead_ne] at htop
    field_simp [hp1, hPne]; linarith
  rw [hc, Finset.sum_range_succ, hcp]
  exact congrArg (· + _) (Finset.sum_congr rfl fun k hk ↦ by rw [hck k (Finset.mem_range.mp hk)])

/-- **Exact Gauss–Lobatto–Legendre quadrature weight formula**: for `1 ≤ p`,
`gaussLobattoWeights p j = 2 / (p * (p + 1) * P_p(x_j) ^ 2)`. -/
theorem gaussLobattoWeights_eq {p : ℕ} (hp : 1 ≤ p) (j : Fin (p + 1)) :
    gaussLobattoWeights p j =
      2 / ((p : ℝ) * (p + 1) * ((Polynomial.legendre p).eval (gaussLobattoNodes p j)) ^ 2) := by
  have hℓ := basis_gaussLobattoNodes_eq_sum_legendre hp j
  have hPne := legendre_ne_zero_gaussLobattoNodes hp j
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have hsum : ∑ i : Fin (p + 1), gaussLobattoWeights p i *
      (Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval (gaussLobattoNodes p i) *
      (Polynomial.legendre p).eval (gaussLobattoNodes p i) =
      gaussLobattoWeights p j * (Polynomial.legendre p).eval (gaussLobattoNodes p j) := by
    rw [Finset.sum_eq_single j]
    · rw [Lagrange.eval_basis_self (injective_gaussLobattoNodes p).injOn (Finset.mem_univ j),
        mul_one]
    · intro i _ hij
      rw [Lagrange.eval_basis_of_ne hij.symm (Finset.mem_univ i), mul_zero, zero_mul]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  set α : ℝ := 1 / (((p : ℝ) + 1) * (Polynomial.legendre p).eval (gaussLobattoNodes p j))
  have hrhs : ∑ i : Fin (p + 1), gaussLobattoWeights p i *
      (Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval (gaussLobattoNodes p i) *
      (Polynomial.legendre p).eval (gaussLobattoNodes p i) = α * (2 / (p : ℝ)) := by
    have hsplit : ∀ i : Fin (p + 1), gaussLobattoWeights p i *
        (Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval (gaussLobattoNodes p i) *
        (Polynomial.legendre p).eval (gaussLobattoNodes p i) =
        (∑ k ∈ Finset.range p,
          ((2 * (k : ℝ) + 1) / 2 * gaussLobattoWeights p j *
            (Polynomial.legendre k).eval (gaussLobattoNodes p j)) *
          (gaussLobattoWeights p i *
            (Polynomial.legendre k * Polynomial.legendre p).eval (gaussLobattoNodes p i))) +
        α * (gaussLobattoWeights p i *
          ((Polynomial.legendre p).eval (gaussLobattoNodes p i)) ^ 2) := fun i ↦ by
      rw [hℓ, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ ↦ by
          simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring
      · simp only [α]; ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum,
      sum_gaussLobattoWeights_mul_legendre_sq hp]
    have hzero : ∑ k ∈ Finset.range p, ∑ i : Fin (p + 1),
        ((2 * (k : ℝ) + 1) / 2 * gaussLobattoWeights p j *
          (Polynomial.legendre k).eval (gaussLobattoNodes p j)) *
        (gaussLobattoWeights p i *
          (Polynomial.legendre k * Polynomial.legendre p).eval (gaussLobattoNodes p i)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [← Finset.mul_sum, sum_gaussLobattoWeights_mul_eval hp
          (Polynomial.natDegree_mul_le.trans (by simp; have := Finset.mem_range.mp hk; omega))]
        simp_rw [Polynomial.eval_mul]
        rw [Polynomial.integral_legendre_mul_legendre,
          ite_eq_right (by have := Finset.mem_range.mp hk; omega), mul_zero]
    rw [hzero, zero_add]
  rw [hsum] at hrhs; simp only [α] at hrhs
  field_simp [hp0, hp1, hPne] at hrhs ⊢; nlinarith

/-- **Discrete orthonormality Parseval identity** for Gauss–Lobatto–Legendre basis polynomials. -/
theorem sum_basis_sq_div_gaussLobattoWeights {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    ∑ j : Fin (p + 1),
        ((Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval x) ^ 2 /
          gaussLobattoWeights p j =
      (∑ k ∈ Finset.range p, (2 * (k : ℝ) + 1) / 2 * ((Polynomial.legendre k).eval x) ^ 2) +
        (p : ℝ) / 2 * ((Polynomial.legendre p).eval x) ^ 2 := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  let a : ℕ → ℝ := fun k ↦ if k = p then (p : ℝ) / 2 else (2 * (k : ℝ) + 1) / 2
  have hℓ_eval : ∀ j : Fin (p + 1),
      (Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval x =
        gaussLobattoWeights p j * ∑ k ∈ Finset.range (p + 1),
          a k * (Polynomial.legendre k).eval x *
            (Polynomial.legendre k).eval (gaussLobattoNodes p j) := fun j ↦ by
    have hPne := legendre_ne_zero_gaussLobattoNodes hp j
    have hcp : 1 / (((p : ℝ) + 1) * (Polynomial.legendre p).eval (gaussLobattoNodes p j)) =
        gaussLobattoWeights p j * ((p : ℝ) / 2 *
          (Polynomial.legendre p).eval (gaussLobattoNodes p j)) := by
      rw [gaussLobattoWeights_eq hp j]; field_simp [hp0, hp1, hPne]
    rw [basis_gaussLobattoNodes_eq_sum_legendre hp j, Polynomial.eval_add,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hcp,
      Finset.sum_range_succ, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [a, show k ≠ p by have := Finset.mem_range.mp hk; omega, ↓reduceIte,
        Polynomial.eval_mul, Polynomial.eval_C]; ring
    · simp only [a, ↓reduceIte]; ring
  have hGram : ∀ k ∈ Finset.range (p + 1), ∀ m ∈ Finset.range (p + 1),
      ∑ j : Fin (p + 1), gaussLobattoWeights p j *
          ((Polynomial.legendre k).eval (gaussLobattoNodes p j) *
           (Polynomial.legendre m).eval (gaussLobattoNodes p j)) =
        if k = m then (a k)⁻¹ else 0 := fun k hk m hm ↦ by
    have hkp := Finset.mem_range.mp hk; have hmp := Finset.mem_range.mp hm
    by_cases hkm : k = m
    · subst hkm; rw [ite_eq_left rfl]
      by_cases hk_eq : k = p
      · subst hk_eq; simp only [a, ↓reduceIte]
        simpa [sq, inv_div] using sum_gaussLobattoWeights_mul_legendre_sq hp
      · have hq := sum_gaussLobattoWeights_mul_eval hp
          (Polynomial.natDegree_mul_le.trans (by simp; omega) :
            (Polynomial.legendre k * Polynomial.legendre k).natDegree ≤ 2 * p - 1)
        simp only [Polynomial.eval_mul] at hq
        rw [hq, Polynomial.integral_legendre_mul_legendre, ite_eq_left rfl]
        simp only [a, hk_eq, ↓reduceIte, inv_div]
    · rw [ite_eq_right hkm]
      have hq := sum_gaussLobattoWeights_mul_eval hp
        (Polynomial.natDegree_mul_le.trans (by simp; omega) :
          (Polynomial.legendre k * Polynomial.legendre m).natDegree ≤ 2 * p - 1)
      simp only [Polynomial.eval_mul] at hq
      rw [hq, Polynomial.integral_legendre_mul_legendre, ite_eq_right hkm]
  calc ∑ j : Fin (p + 1),
          ((Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval x) ^ 2 /
            gaussLobattoWeights p j
      = ∑ j : Fin (p + 1), gaussLobattoWeights p j *
          (∑ k ∈ Finset.range (p + 1), a k * (Polynomial.legendre k).eval x *
            (Polynomial.legendre k).eval (gaussLobattoNodes p j)) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [hℓ_eval j]; field_simp [(gaussLobattoWeights_pos hp j).ne']
    _ = ∑ k ∈ Finset.range (p + 1), ∑ m ∈ Finset.range (p + 1),
          (a k * (Polynomial.legendre k).eval x) * (a m * (Polynomial.legendre m).eval x) *
            ∑ j : Fin (p + 1), gaussLobattoWeights p j *
              ((Polynomial.legendre k).eval (gaussLobattoNodes p j) *
               (Polynomial.legendre m).eval (gaussLobattoNodes p j)) := by
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ k ∈ Finset.range (p + 1), a k * ((Polynomial.legendre k).eval x) ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.sum_eq_single k]
          · rw [hGram k hk k hk, ite_eq_left rfl]
            have hak : a k ≠ 0 := by simp only [a]; split_ifs <;> positivity
            field_simp [hak]
          · intro m hm hmk; rw [hGram k hk m hm, ite_eq_right hmk.symm, mul_zero]
          · intro hkn; exact (hkn hk).elim
    _ = (∑ k ∈ Finset.range p, (2 * (k : ℝ) + 1) / 2 * ((Polynomial.legendre k).eval x) ^ 2) +
          (p : ℝ) / 2 * ((Polynomial.legendre p).eval x) ^ 2 := by
        rw [Finset.sum_range_succ]
        congr 1
        · exact Finset.sum_congr rfl fun k hk ↦ by
            simp [a, show k ≠ p by have := Finset.mem_range.mp hk; omega]
        · simp [a]

/-! ### Sonin–Pólya energy bounds, Sturm node separation, and GLL weight bound -/

private lemma hasDerivAt_poly_eval_cos (q : ℝ[X]) (t : ℝ) :
    HasDerivAt (fun r ↦ q.eval (Real.cos r))
      (-(q.derivative.eval (Real.cos t) * Real.sin t)) t := by
  have h := (q.hasDerivAt (Real.cos t)).comp t (Real.hasDerivAt_cos t)
  change HasDerivAt (fun r ↦ q.eval (Real.cos r)) _ t at h
  convert h using 1; ring

private lemma hasDerivAt_sqrt_sin {t : ℝ} (h : 0 < Real.sin t) :
    HasDerivAt (fun r ↦ Real.sqrt (Real.sin r))
      (Real.cos t / (2 * Real.sqrt (Real.sin t))) t := by
  exact (Real.hasDerivAt_sin t).sqrt h.ne'

private lemma eval_legendre_zero_odd (m : ℕ) : (Polynomial.legendre (2 * m + 1)).eval 0 = 0 := by
  have h := Polynomial.legendre_eval_neg (2 * m + 1) 0
  have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [neg_zero, hpow] at h; linarith

private lemma eval_deriv_legendre_zero_even (m : ℕ) :
    (Polynomial.legendre (2 * m)).derivative.eval 0 = 0 := by
  have h := congrArg (Polynomial.eval (0 : ℝ))
    (Polynomial.iterate_derivative_legendre_comp_neg (2 * m) 1)
  have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  simp only [Function.iterate_one, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
    neg_zero, Polynomial.eval_mul, Polynomial.eval_C, hpow] at h; linarith

private lemma eval_legendre_zero_even_and_deriv_odd (m : ℕ) :
    (Polynomial.legendre (2 * m + 1)).derivative.eval 0 =
        (2 * (m : ℝ) + 1) * (Polynomial.legendre (2 * m)).eval 0 ∧
      (Polynomial.legendre (2 * m + 2)).eval 0 =
        -((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * (Polynomial.legendre (2 * m)).eval 0 := by
  have step : ∀ k : ℕ,
      (Polynomial.legendre (2 * k + 1)).derivative.eval 0 =
        (2 * (k : ℝ) + 1) * (Polynomial.legendre (2 * k)).eval 0 →
      (Polynomial.legendre (2 * k + 2)).eval 0 =
        -((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * (Polynomial.legendre (2 * k)).eval 0 := by
    intro k hd
    have h := congrArg (Polynomial.eval (0 : ℝ))
      (one_sub_X_sq_mul_derivative_legendre (p := 2 * k + 1) (by omega))
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, show 2 * k + 1 - 1 = 2 * k by omega,
      show 2 * k + 1 + 1 = 2 * k + 2 by omega, zero_pow two_ne_zero, sub_zero, one_mul, hd] at h
    push_cast at h
    have h1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
    have h3 : 2 * (2 * (k : ℝ) + 1) + 1 ≠ 0 := by positivity
    field_simp [h2, h3] at h ⊢; nlinarith
  induction m with
  | zero =>
    have hd0 : (Polynomial.legendre (2 * 0 + 1)).derivative.eval 0 =
        (2 * ((0 : ℕ) : ℝ) + 1) * (Polynomial.legendre (2 * 0)).eval 0 := by simp
    exact ⟨hd0, step 0 hd0⟩
  | succ m ih =>
    have htel := congrArg (Polynomial.eval (0 : ℝ))
      (Polynomial.derivative_legendre_succ_two_sub (2 * m + 1))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega,
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at htel
    have h2m2 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
    have hd : (Polynomial.legendre (2 * (m + 1) + 1)).derivative.eval 0 =
        (2 * ((m + 1 : ℕ) : ℝ) + 1) * (Polynomial.legendre (2 * (m + 1))).eval 0 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega] at htel ⊢
      rw [ih.2] at htel ⊢; rw [ih.1] at htel
      push_cast at htel ⊢; field_simp [h2m2] at htel ⊢; linarith
    exact ⟨hd, step (m + 1) hd⟩

private lemma eval_legendre_zero_even_sq_bounds (m : ℕ) :
    1 / (4 * (m : ℝ) + 1) ≤ ((Polynomial.legendre (2 * m)).eval 0) ^ 2 ∧
      ((Polynomial.legendre (2 * m)).eval 0) ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega,
      (eval_legendre_zero_even_and_deriv_odd m).2, mul_pow, neg_sq]
    constructor
    · calc 1 / (4 * ((m + 1 : ℕ) : ℝ) + 1)
          ≤ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (1 / (4 * (m : ℝ) + 1)) := by
            rw [div_pow, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast; nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left ih.1 (sq_nonneg _)
    · calc _ ≤ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (1 / (2 * (m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _)
        _ ≤ 1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
            rw [div_pow, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast; nlinarith

/-- Sonin–Pólya energy bounds for Legendre polynomials on `(0, π / 2]`. -/
theorem sonin_polya_bounds {p : ℕ} (hp : 1 ≤ p) {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) :
    let P := Polynomial.legendre p
    let f2 := Real.sin θ * (P.eval (Real.cos θ)) ^ 2
    let f'2 := (Real.cos θ / (2 * Real.sqrt (Real.sin θ)) * P.eval (Real.cos θ) -
        Real.sqrt (Real.sin θ) * Real.sin θ * P.derivative.eval (Real.cos θ)) ^ 2
    let q := ((p : ℝ) + 1 / 2) ^ 2 + 1 / (4 * Real.sin θ ^ 2)
    f2 + f'2 / q ≤ 1 / (p : ℝ) ∧ (p : ℝ) / 2 ≤ q * f2 + f'2 := by
  intro P f2 f'2 qθ
  let s : ℝ → ℝ := fun t ↦ Real.sqrt (Real.sin t)
  let f : ℝ → ℝ := fun t ↦ s t * P.eval (Real.cos t)
  let f' : ℝ → ℝ := fun t ↦
    Real.cos t / (2 * s t) * P.eval (Real.cos t) - s t * Real.sin t * P.derivative.eval (Real.cos t)
  let q : ℝ → ℝ := fun t ↦ ((p : ℝ) + 1 / 2) ^ 2 + 1 / (4 * Real.sin t ^ 2)
  let Φ : ℝ → ℝ := fun t ↦ f t ^ 2 + f' t ^ 2 / q t
  let Ψ : ℝ → ℝ := fun t ↦ q t * f t ^ 2 + f' t ^ 2
  have hderivs : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi / 2),
      HasDerivAt Φ (Real.cos t / (2 * Real.sin t ^ 3 * q t ^ 2) * f' t ^ 2) t ∧
      HasDerivAt Ψ (-(Real.cos t / (2 * Real.sin t ^ 3)) * f t ^ 2) t := fun t ht ↦ by
    have hsin : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    have hs_pos : 0 < s t := Real.sqrt_pos.mpr hsin
    have hq_pos : 0 < q t := by positivity
    have hs_sq : s t ^ 2 = Real.sin t := Real.sq_sqrt hsin.le
    have hds : HasDerivAt s (Real.cos t / (2 * s t)) t := hasDerivAt_sqrt_sin hsin
    have hdu := hasDerivAt_poly_eval_cos P t
    have hdu1 := hasDerivAt_poly_eval_cos P.derivative t
    have hdf : HasDerivAt f (f' t) t := by convert hds.mul hdu using 1; simp only [f']; ring
    have hd_c_s : HasDerivAt (fun r ↦ Real.cos r / (2 * s r))
        (-(1 + Real.sin t ^ 2) / (4 * Real.sin t * s t)) t := by
      convert (Real.hasDerivAt_cos t).div (hds.const_mul 2) (by positivity) using 1
      field_simp [hsin.ne', hs_pos.ne']; rw [hs_sq]
      linear_combination 4 * Real.sin t * Real.sin_sq_add_cos_sq t
    have hd_s_sin : HasDerivAt (fun r ↦ s r * Real.sin r) (3 / 2 * s t * Real.cos t) t := by
      convert hds.mul (Real.hasDerivAt_sin t) using 1
      field_simp [hs_pos.ne']; linear_combination Real.cos t * hs_sq
    have hdf' : HasDerivAt f' (-(q t * f t)) t := by
      have h := (hd_c_s.mul hdu).sub (hd_s_sin.mul hdu1)
      have hode := congrArg (Polynomial.eval (Real.cos t)) (Polynomial.legendre_ode p)
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero,
        Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hode
      rw [show 1 - Real.cos t ^ 2 = Real.sin t ^ 2 by linarith [Real.sin_sq_add_cos_sq t]] at hode
      convert h using 1
      apply mul_right_cancel₀ hs_pos.ne'
      simp only [q, f, P]; field_simp [hsin.ne', hs_pos.ne']
      rw [hs_sq]; linear_combination -16 * Real.sin t ^ 3 * hode
    have hdq : HasDerivAt q (-(Real.cos t / (2 * Real.sin t ^ 3))) t := by
      have hden : HasDerivAt (fun r ↦ 4 * Real.sin r ^ 2) (8 * Real.sin t * Real.cos t) t := by
        convert ((Real.hasDerivAt_sin t).pow 2).const_mul 4 using 1; ring
      convert (hasDerivAt_const t (((p : ℝ) + 1 / 2) ^ 2)).add
        ((hasDerivAt_const t (1 : ℝ)).div hden (by positivity)) using 1
      field_simp [hsin.ne']; ring
    refine ⟨?_, ?_⟩
    · convert (hdf.pow 2).add ((hdf'.pow 2).div hdq hq_pos.ne') using 1
      simp only [Pi.pow_apply]; field_simp [hsin.ne', hq_pos.ne']; ring
    · convert (hdq.mul (hdf.pow 2)).add (hdf'.pow 2) using 1
      simp only [Pi.pow_apply]; ring
  have hΦ_mono : MonotoneOn Φ (Set.Ioc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.pi / 2))
      (fun t ht ↦ (hderivs t ht).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        exact (hderivs t (Set.Ioo_subset_Ioc_self ht)).1.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        rw [(hderivs t (Set.Ioo_subset_Ioc_self ht)).1.deriv]
        have hsin := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
        have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩
        positivity)
  have hΨ_anti : AntitoneOn Ψ (Set.Ioc 0 (Real.pi / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Ioc 0 (Real.pi / 2))
      (fun t ht ↦ (hderivs t ht).2.continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        exact (hderivs t (Set.Ioo_subset_Ioc_self ht)).2.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        rw [(hderivs t (Set.Ioo_subset_Ioc_self ht)).2.deriv]
        have hsin := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
        have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩
        have : 0 ≤ Real.cos t / (2 * Real.sin t ^ 3) * f t ^ 2 := by positivity
        linarith)
  have hpi2 : Φ (Real.pi / 2) ≤ 1 / (p : ℝ) ∧ (p : ℝ) / 2 ≤ Ψ (Real.pi / 2) := by
    simp only [Φ, Ψ, f, f', s, q, P, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sqrt_one,
      one_mul, zero_div, zero_mul, zero_sub, neg_sq, one_pow, mul_one]
    rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul] at hp ⊢
      obtain ⟨hlo, hhi⟩ := eval_legendre_zero_even_sq_bounds m
      rw [eval_deriv_legendre_zero_even, zero_pow two_ne_zero, zero_div, add_zero, add_zero]
      refine ⟨hhi.trans (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)), ?_⟩
      have hm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      calc ((2 * m : ℕ) : ℝ) / 2 ≤ (((2 * m : ℕ) : ℝ) + 1 / 2) ^ 2 * (1 / (4 * (m : ℝ) + 1)) := by
            rw [mul_one_div, le_div_iff₀ (by positivity)]; push_cast; nlinarith
        _ ≤ ((((2 * m : ℕ) : ℝ) + 1 / 2) ^ 2 + 1 / 4) *
              ((Polynomial.legendre (2 * m)).eval 0) ^ 2 :=
            mul_le_mul (by linarith) hlo (by positivity) (by positivity)
    · obtain ⟨hlo, hhi⟩ := eval_legendre_zero_even_sq_bounds m
      rw [eval_legendre_zero_odd, zero_pow two_ne_zero, mul_zero, zero_add, zero_add,
        (eval_legendre_zero_even_and_deriv_odd m).1, mul_pow]
      have h2m1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      have hden : (0 : ℝ) < ((2 * (m : ℝ) + 1) + 1 / 2) ^ 2 + 1 / 4 := by positivity
      refine ⟨?_, ?_⟩
      · calc (2 * (m : ℝ) + 1) ^ 2 * ((Polynomial.legendre (2 * m)).eval 0) ^ 2 /
                ((((2 * m + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 + 1 / 4)
            ≤ (2 * (m : ℝ) + 1) ^ 2 * (1 / (2 * (m : ℝ) + 1)) /
                (((2 * (m : ℝ) + 1) + 1 / 2) ^ 2 + 1 / 4) := by push_cast; gcongr
          _ ≤ 1 / ((2 * m + 1 : ℕ) : ℝ) := by
              push_cast; rw [div_le_div_iff₀ hden h2m1]
              have : (2 * (m : ℝ) + 1) ^ 2 * (1 / (2 * (m : ℝ) + 1)) = 2 * (m : ℝ) + 1 := by
                field_simp [h2m1.ne']
              rw [this]; nlinarith
      · calc ((2 * m + 1 : ℕ) : ℝ) / 2 ≤ (2 * (m : ℝ) + 1) ^ 2 * (1 / (4 * (m : ℝ) + 1)) := by
              rw [mul_one_div, le_div_iff₀ (by positivity)]; push_cast; nlinarith
          _ ≤ _ := mul_le_mul_of_nonneg_left hlo (sq_nonneg _)
  have hsin : 0 ≤ Real.sin θ :=
    (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθpi, Real.pi_pos])).le
  have hΦeq : Φ θ = f2 + f'2 / qθ := by
    simp only [Φ, f, f', s, q, f2, f'2, qθ, mul_pow, Real.sq_sqrt hsin]
  have hΨeq : Ψ θ = qθ * f2 + f'2 := by
    simp only [Ψ, f, f', s, q, f2, f'2, qθ, mul_pow, Real.sq_sqrt hsin]
  exact ⟨by linarith [hΦ_mono ⟨hθ0, hθpi⟩ ⟨by positivity, le_rfl⟩ hθpi, hpi2.1],
    by linarith [hΨ_anti ⟨hθ0, hθpi⟩ ⟨by positivity, le_rfl⟩ hθpi, hpi2.2]⟩

/-- Weighted Sonin–Pólya bound `√(sin θ) |P_p(cos θ)| ≤ 1 / √p` on `(0, π)`. -/
theorem sqrt_sin_mul_abs_legendre_le {p : ℕ} (hp : 1 ≤ p) {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ < Real.pi) :
    Real.sqrt (Real.sin θ) * |(Polynomial.legendre p).eval (Real.cos θ)| ≤ 1 / Real.sqrt p := by
  suffices hhalf : ∀ φ, 0 < φ → φ ≤ Real.pi / 2 →
      Real.sqrt (Real.sin φ) * |(Polynomial.legendre p).eval (Real.cos φ)| ≤ 1 / Real.sqrt p by
    rcases le_total θ (Real.pi / 2) with hle | hge
    · exact hhalf θ hθ0 hle
    · have h := hhalf (Real.pi - θ) (by linarith) (by linarith)
      rwa [Real.sin_pi_sub, Real.cos_pi_sub, Polynomial.legendre_eval_neg, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul] at h
  intro φ hφ0 hφpi
  have hE := (sonin_polya_bounds hp hφ0 hφpi).1
  have hsin := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [hφpi, Real.pi_pos])
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hsin.le, sq_abs, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  have : 0 ≤ (Real.cos φ / (2 * Real.sqrt (Real.sin φ)) *
      (Polynomial.legendre p).eval (Real.cos φ) - Real.sqrt (Real.sin φ) * Real.sin φ *
        (Polynomial.legendre p).derivative.eval (Real.cos φ)) ^ 2 /
      (((p : ℝ) + 1 / 2) ^ 2 + 1 / (4 * Real.sin φ ^ 2)) := by positivity
  linarith

/-- Weighted derivative bound `(sin θ) ^ (3 / 2) |P_p'(cos θ)| ≤ 3 √p` on `(0, π)`. -/
theorem sin_mul_sqrt_sin_mul_abs_deriv_legendre_le {p : ℕ} (hp : 1 ≤ p) {θ : ℝ}
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    Real.sin θ * Real.sqrt (Real.sin θ) *
      |(Polynomial.legendre p).derivative.eval (Real.cos θ)| ≤ 3 * Real.sqrt p := by
  suffices hhalf : ∀ φ, 0 < φ → φ ≤ Real.pi / 2 →
      Real.sin φ * Real.sqrt (Real.sin φ) *
        |(Polynomial.legendre p).derivative.eval (Real.cos φ)| ≤ 3 * Real.sqrt p by
    rcases le_total θ (Real.pi / 2) with hle | hge
    · exact hhalf θ hθ0 hle
    · have h := hhalf (Real.pi - θ) (by linarith) (by linarith)
      have hneg := congrArg (Polynomial.eval (Real.cos θ))
        (Polynomial.iterate_derivative_legendre_comp_neg p 1)
      simp only [Function.iterate_one, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C] at hneg
      rwa [Real.sin_pi_sub, Real.cos_pi_sub, hneg, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul] at h
  intro φ hφ0 hφpi
  have hsin := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [hφpi, Real.pi_pos])
  have hp_pos : (0 : ℝ) < p := by positivity
  by_cases hsmall : Real.sin φ ≤ 1 / (2 * (p : ℝ))
  · have hbern := Polynomial.sqrt_one_sub_sq_mul_abs_deriv_le (d := p) (M := 1) (by simp)
      (fun t ht ↦ Polynomial.abs_legendre_eval_le_one p ht)
      ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩
    rw [show 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ],
      Real.sqrt_sq hsin.le, mul_one] at hbern
    have hsq : Real.sqrt (Real.sin φ) ≤ 1 / Real.sqrt p :=
      (Real.sqrt_le_sqrt (hsmall.trans (one_div_le_one_div_of_le hp_pos (by linarith)))).trans_eq
        (by rw [one_div, Real.sqrt_inv, ← one_div])
    calc Real.sin φ * Real.sqrt (Real.sin φ) *
            |(Polynomial.legendre p).derivative.eval (Real.cos φ)|
        = Real.sqrt (Real.sin φ) *
            (Real.sin φ * |(Polynomial.legendre p).derivative.eval (Real.cos φ)|) := by ring
      _ ≤ (1 / Real.sqrt p) * p := mul_le_mul hsq hbern (by positivity) (by positivity)
      _ = Real.sqrt p := by
          rw [one_div_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hp_pos).ne',
            Real.mul_self_sqrt hp_pos.le]
      _ ≤ 3 * Real.sqrt p := by linarith [Real.sqrt_nonneg p]
  · push Not at hsmall
    set a := Real.cos φ / (2 * Real.sqrt (Real.sin φ)) * (Polynomial.legendre p).eval (Real.cos φ)
    set b := Real.sqrt (Real.sin φ) * Real.sin φ *
      (Polynomial.legendre p).derivative.eval (Real.cos φ)
    set q := ((p : ℝ) + 1 / 2) ^ 2 + 1 / (4 * Real.sin φ ^ 2)
    have hE := (sonin_polya_bounds hp hφ0 hφpi).1
    have hq_le : q ≤ 4 * (p : ℝ) ^ 2 := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have h1 : 1 / (4 * Real.sin φ ^ 2) ≤ (p : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hsin2 : 1 / (4 * (p : ℝ) ^ 2) ≤ Real.sin φ ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hsmall.le 2
          simpa [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using this
        have := mul_le_mul_of_nonneg_left hsin2 (show (0 : ℝ) ≤ 4 * (p : ℝ) ^ 2 by positivity)
        have hcancel : 4 * (p : ℝ) ^ 2 * (1 / (4 * (p : ℝ) ^ 2)) = 1 := by field_simp [hp_pos.ne']
        linarith
      have hqdef : q = ((p : ℝ) + 1 / 2) ^ 2 + 1 / (4 * Real.sin φ ^ 2) := rfl
      nlinarith
    have hab_le : |a - b| ≤ 2 * Real.sqrt p := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [sq_abs, mul_pow, Real.sq_sqrt hp_pos.le]
      have hdiv : (a - b) ^ 2 / q ≤ 1 / (p : ℝ) := by
        have : 0 ≤ Real.sin φ * ((Polynomial.legendre p).eval (Real.cos φ)) ^ 2 := by positivity
        linarith
      calc (a - b) ^ 2 ≤ q * (1 / (p : ℝ)) := by rwa [div_le_iff₀ (by positivity), mul_comm] at hdiv
        _ ≤ 4 * (p : ℝ) ^ 2 * (1 / (p : ℝ)) := by gcongr
        _ = 2 ^ 2 * (p : ℝ) := by field_simp [hp_pos.ne']; ring
    have ha_le : |a| ≤ Real.sqrt p := by
      have hP := sqrt_sin_mul_abs_legendre_le hp hφ0 (by linarith [hφpi, Real.pi_pos])
      have hcos := Real.abs_cos_le_one φ
      have heq : |a| = |Real.cos φ| / (2 * Real.sin φ) *
          (Real.sqrt (Real.sin φ) * |(Polynomial.legendre p).eval (Real.cos φ)|) := by
        simp only [a, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (Real.sin φ))]
        field_simp [hsin.ne', (Real.sqrt_pos.mpr hsin).ne']; rw [Real.sq_sqrt hsin.le]; ring
      rw [heq]
      calc _ ≤ (1 / (2 * (1 / (2 * (p : ℝ))))) * (1 / Real.sqrt p) := by gcongr
        _ = Real.sqrt p := by
            rw [show 1 / (2 * (1 / (2 * (p : ℝ)))) = (p : ℝ) by field_simp [hp_pos.ne'],
              mul_one_div, div_eq_iff (Real.sqrt_pos.mpr hp_pos).ne', Real.mul_self_sqrt hp_pos.le]
    have hb_eq : |b| = Real.sin φ * Real.sqrt (Real.sin φ) *
        |(Polynomial.legendre p).derivative.eval (Real.cos φ)| := by
      simp only [b, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hsin), abs_of_pos hsin]; ring
    linarith [abs_sub_abs_le_abs_sub b a, abs_sub_comm b a]

private lemma sturm_gap_deriv_legendre {p : ℕ} (hp : 1 ≤ p) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbpi : b ≤ Real.pi)
    (hga : Real.sin a * Real.sqrt (Real.sin a) *
      (Polynomial.legendre p).derivative.eval (Real.cos a) = 0)
    (hgb : Real.sin b * Real.sqrt (Real.sin b) *
      (Polynomial.legendre p).derivative.eval (Real.cos b) = 0)
    (hnozero : ∀ θ ∈ Set.Ioo a b,
      Real.sin θ * Real.sqrt (Real.sin θ) *
        (Polynomial.legendre p).derivative.eval (Real.cos θ) ≠ 0) :
    Real.pi / ((p : ℝ) + 1 / 2) < b - a := by
  let P := Polynomial.legendre p
  let s : ℝ → ℝ := fun θ ↦ Real.sqrt (Real.sin θ)
  let g : ℝ → ℝ := fun θ ↦ Real.sin θ * s θ * P.derivative.eval (Real.cos θ)
  let g' : ℝ → ℝ := fun θ ↦
    3 / 2 * s θ * Real.cos θ * P.derivative.eval (Real.cos θ) -
    Real.sin θ ^ 2 * s θ * (Polynomial.derivative^[2] P).eval (Real.cos θ)
  have hg_cont : Continuous g :=
    (Real.continuous_sin.mul (Real.continuous_sqrt.comp Real.continuous_sin)).mul
      ((continuous_poly_eval _).comp Real.continuous_cos)
  have hg'_cont : Continuous g' :=
    (((continuous_const.mul (Real.continuous_sqrt.comp Real.continuous_sin)).mul
      Real.continuous_cos).mul ((continuous_poly_eval _).comp Real.continuous_cos)).sub
      (((Real.continuous_sin.pow 2).mul (Real.continuous_sqrt.comp Real.continuous_sin)).mul
        ((continuous_poly_eval _).comp Real.continuous_cos))
  have hdg : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt g (g' θ) θ := fun θ hθ ↦ by
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hds := hasDerivAt_sqrt_sin hsin
    have hdp := hasDerivAt_poly_eval_cos P.derivative θ
    convert ((Real.hasDerivAt_sin θ).mul hds).mul hdp using 1
    simp only [g', s, Pi.mul_apply, Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    field_simp [(Real.sqrt_pos.mpr hsin).ne']; rw [Real.sq_sqrt hsin.le]; ring
  have hdg' : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivAt g' (-(((p : ℝ) + 1 / 2) ^ 2 - 3 / (4 * Real.sin θ ^ 2)) * g θ) θ := fun θ hθ ↦ by
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hs_pos : 0 < s θ := Real.sqrt_pos.mpr hsin
    have hs_sq : s θ ^ 2 = Real.sin θ := Real.sq_sqrt hsin.le
    have hds : HasDerivAt s (Real.cos θ / (2 * s θ)) θ := hasDerivAt_sqrt_sin hsin
    have hc1 : HasDerivAt (fun r ↦ 3 / 2 * s r * Real.cos r)
        ((3 - 9 * Real.sin θ ^ 2) / (4 * s θ)) θ := by
      convert (hds.const_mul (3 / 2 : ℝ)).mul (Real.hasDerivAt_cos θ) using 1
      field_simp [hs_pos.ne']; rw [hs_sq]
      linear_combination -12 * Real.sin_sq_add_cos_sq θ
    have hc2 : HasDerivAt (fun r ↦ Real.sin r ^ 2 * s r)
        (5 / 2 * Real.sin θ * Real.cos θ * s θ) θ := by
      convert ((Real.hasDerivAt_sin θ).pow 2).mul hds using 1
      simp only [Pi.pow_apply]; field_simp [hs_pos.ne']
      linear_combination Real.sin θ * Real.cos θ * hs_sq
    have h1 := hc1.mul (hasDerivAt_poly_eval_cos P.derivative θ)
    have h2 := hc2.mul (hasDerivAt_poly_eval_cos (Polynomial.derivative^[2] P) θ)
    have hode := congrArg (Polynomial.eval (Real.cos θ))
      (Polynomial.iterate_derivative_legendre_ode p 1)
    simp only [Nat.cast_one, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_zero, Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hode
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]] at hode
    convert h1.sub h2 using 1
    apply mul_right_cancel₀ hs_pos.ne'
    simp only [g, Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    field_simp [hsin.ne', hs_pos.ne']; rw [hs_sq]
    linear_combination -16 * Real.sin θ ^ 3 * hode
  by_contra hle; push Not at hle
  set ω : ℝ := (p : ℝ) + 1 / 2
  have hω : 0 < ω := by positivity
  obtain ⟨s0, hs_pos⟩ : ∃ s0 : ℝ, ∀ θ ∈ Set.Ioo a b, 0 < s0 * g θ := by
    have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    have hcs : ∀ {u v : ℝ}, u ∈ Set.Ioo a b → v ∈ Set.Ioo a b → g u < 0 → g v > 0 → False := by
      intro u v hu hv hgu hgv
      rcases le_total u v with h1 | h2
      · obtain ⟨c, hc, hcg⟩ := intermediate_value_Icc h1 hg_cont.continuousOn ⟨hgu.le, hgv.le⟩
        exact hnozero c ⟨lt_of_lt_of_le hu.1 hc.1, lt_of_le_of_lt hc.2 hv.2⟩ hcg
      · obtain ⟨c, hc, hcg⟩ := intermediate_value_Icc' h2 hg_cont.continuousOn ⟨hgu.le, hgv.le⟩
        exact hnozero c ⟨lt_of_lt_of_le hv.1 hc.1, lt_of_le_of_lt hc.2 hu.2⟩ hcg
    rcases lt_or_gt_of_ne (hnozero _ hmid) with hneg | hpos
    · refine ⟨-1, fun θ hθ ↦ ?_⟩
      rcases lt_or_gt_of_ne (hnozero θ hθ) with hlt | hgt
      · linarith
      · exact (hcs hmid hθ hneg hgt).elim
    · refine ⟨1, fun θ hθ ↦ ?_⟩
      rcases lt_or_gt_of_ne (hnozero θ hθ) with hlt | hgt
      · exact (hcs hθ hmid hlt hpos).elim
      · linarith
  let h : ℝ → ℝ := fun θ ↦ Real.sin (ω * (θ - a))
  let h' : ℝ → ℝ := fun θ ↦ ω * Real.cos (ω * (θ - a))
  let W : ℝ → ℝ := fun θ ↦ s0 * g' θ * h θ - s0 * g θ * h' θ
  have hW_cont : ContinuousOn W (Set.Icc a b) :=
    (((continuous_const.mul hg'_cont).mul (Real.continuous_sin.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).sub
      ((continuous_const.mul hg_cont).mul (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))))).continuousOn
  have hW_strict : StrictMonoOn W (Set.Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hW_cont fun θ hθ ↦ by
      rw [interior_Icc] at hθ
      have hθ_ioo : θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
        ⟨lt_of_le_of_lt ha0 hθ.1, lt_of_lt_of_le hθ.2 hbpi⟩
      have hlin : HasDerivAt (fun r ↦ ω * (r - a)) ω θ := by
        have h1 := ((hasDerivAt_id θ).sub_const a).const_mul ω
        change HasDerivAt (fun r ↦ ω * (r - a)) _ θ at h1; convert h1 using 1; ring
      have hdh : HasDerivAt h (h' θ) θ := by
        have h1 := (Real.hasDerivAt_sin (ω * (θ - a))).comp θ hlin
        change HasDerivAt h _ θ at h1; convert h1 using 1; simp only [h']; ring
      have hdh' : HasDerivAt h' (-(ω ^ 2 * h θ)) θ := by
        have h1 := ((Real.hasDerivAt_cos (ω * (θ - a))).comp θ hlin).const_mul ω
        change HasDerivAt h' _ θ at h1; convert h1 using 1; simp only [h]; ring
      have hdW : HasDerivAt W (3 / (4 * Real.sin θ ^ 2) * (s0 * g θ) * h θ) θ := by
        convert (((hdg' θ hθ_ioo).const_mul s0).mul hdh).sub
          (((hdg θ hθ_ioo).const_mul s0).mul hdh') using 1; simp only [ω]; ring
      rw [hdW.deriv]
      have hsin := Real.sin_pos_of_pos_of_lt_pi hθ_ioo.1 hθ_ioo.2
      have hωlt : ω * (θ - a) < Real.pi :=
        (mul_lt_mul_of_pos_left (by linarith [hθ.2]) hω).trans_le
          ((mul_le_mul_of_nonneg_left hle hω.le).trans_eq (mul_div_cancel₀ _ hω.ne'))
      exact mul_pos (mul_pos (by positivity) (hs_pos θ hθ))
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos hω (sub_pos.mpr hθ.1)) hωlt)
  have hga' : g a = 0 := hga
  have hgb' : g b = 0 := hgb
  have hWa : W a = 0 := by simp [W, h, hga']
  have hWb : W b ≤ 0 := by
    have hhb : 0 ≤ h b := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg hω.le (sub_nonneg.mpr hab.le))
      ((mul_le_mul_of_nonneg_left hle hω.le).trans_eq (mul_div_cancel₀ _ hω.ne'))
    rw [show W b = s0 * g' b * h b by simp [W, hgb']]
    rcases eq_or_lt_of_le hbpi with rfl | hb_lt
    · simp [g', s, Real.sin_pi]
    · have htend := ((hdg b ⟨lt_of_le_of_lt ha0 hab, hb_lt⟩).const_mul s0).tendsto_slope_zero_left
      have hsg'_le : s0 * g' b ≤ 0 := le_of_tendsto htend <| by
        filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hab)] with t ht
        rw [smul_eq_mul, hgb', mul_zero, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.2.le)
          (hs_pos (b + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le
      exact mul_nonpos_of_nonpos_of_nonneg hsg'_le hhb
  linarith [hW_strict (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab]

/-- Sturm–Picone angular separation between Gauss–Lobatto–Legendre nodes on `[-1, 1]`. -/
theorem arccos_neg_gaussLobattoNodes_gap {p : ℕ} (hp : 1 ≤ p) (j k : Fin (p + 1)) :
    |((j : ℝ) - (k : ℝ))| * (Real.pi / ((p : ℝ) + 1 / 2)) ≤
      |Real.arccos (-gaussLobattoNodes p j) - Real.arccos (-gaussLobattoNodes p k)| := by
  let φ : Fin (p + 1) → ℝ := fun i ↦ Real.arccos (-gaussLobattoNodes p i)
  have hφ_mono : StrictMono φ := fun i₁ i₂ hlt ↦
    Real.arccos_lt_arccos (by linarith [(gaussLobattoNodes_mem_Icc p i₂).2])
      (by linarith [strictMono_gaussLobattoNodes hp hlt])
      (by linarith [(gaussLobattoNodes_mem_Icc p i₁).1])
  have hstep : ∀ i : Fin p, Real.pi / ((p : ℝ) + 1 / 2) < φ i.succ - φ i.castSucc := fun i ↦ by
    have ha0 := Real.arccos_nonneg (-gaussLobattoNodes p i.castSucc)
    have hab : φ i.castSucc < φ i.succ := hφ_mono Fin.castSucc_lt_succ
    have hbpi := Real.arccos_le_pi (-gaussLobattoNodes p i.succ)
    have hcos_φ : ∀ m, Real.cos (φ m) = -gaussLobattoNodes p m := fun m ↦
      Real.cos_arccos (by linarith [(gaussLobattoNodes_mem_Icc p m).2])
        (by linarith [(gaussLobattoNodes_mem_Icc p m).1])
    have hroot_φ : ∀ m, Real.sin (φ m) * Real.sqrt (Real.sin (φ m)) *
        (Polynomial.legendre p).derivative.eval (Real.cos (φ m)) = 0 := fun m ↦ by
      have hnod := eval_nodal_legendre_gaussLobattoNodes hp m
      have hneg := congrArg (Polynomial.eval (gaussLobattoNodes p m))
        (Polynomial.iterate_derivative_legendre_comp_neg p 1)
      simp only [Function.iterate_one, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C] at hneg
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
        Polynomial.eval_X] at hnod
      rw [hcos_φ m, hneg]
      rcases mul_eq_zero.mp hnod with h1 | h2
      · have : Real.sin (φ m) ^ 2 = 0 := by
          have := Real.sin_sq_add_cos_sq (φ m); rw [hcos_φ m, neg_sq] at this; linarith
        rw [sq_eq_zero_iff.mp this]; simp
      · rw [h2, mul_zero, mul_zero]
    refine sturm_gap_deriv_legendre hp ha0 hab hbpi (hroot_φ i.castSucc) (hroot_φ i.succ) ?_
    intro θ hθ hzero
    have hsin := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_lt ha0 hθ.1) (lt_of_lt_of_le hθ.2 hbpi)
    have hP'_cos : (Polynomial.legendre p).derivative.eval (Real.cos θ) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (mul_pos hsin (Real.sqrt_pos.mpr hsin)).ne'
    have hP'_neg : (Polynomial.legendre p).derivative.eval (-Real.cos θ) = 0 := by
      have hneg := congrArg (Polynomial.eval (Real.cos θ))
        (Polynomial.iterate_derivative_legendre_comp_neg p 1)
      simp only [Function.iterate_one, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, hP'_cos, mul_zero] at hneg; exact hneg
    have hderiv_ne : (Polynomial.legendre p).derivative ≠ 0 := fun hd ↦ by
      have hc := congrArg (fun r : ℝ[X] ↦ r.coeff (p - 1)) hd
      simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero,
        show p - 1 + 1 = p by omega] at hc
      have hlead : (Polynomial.legendre p).coeff p ≠ 0 := by
        have := Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero p)
        rwa [Polynomial.leadingCoeff, Polynomial.natDegree_legendre] at this
      exact hlead ((mul_eq_zero.mp hc).resolve_right (by positivity))
    let S : Finset ℝ := (Polynomial.legendre p).derivative.roots.toFinset
    let interior : Finset (Fin (p + 1)) := (Finset.univ.erase 0).erase (Fin.last p)
    have hEq : interior.image (gaussLobattoNodes p) = S :=
      Finset.eq_of_subset_of_card_le (fun x hx ↦ by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        have hm1 := Finset.mem_erase.mp hm; have hm2 := Finset.mem_erase.mp hm1.2
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hderiv_ne).mpr
          (eval_derivative_legendre_gaussLobattoNodes hp (fun h ↦ hm2.1 (Fin.ext h))
            (fun h ↦ hm1.1 (Fin.ext h))))) <| by
        have h0ne : (0 : Fin (p + 1)) ≠ Fin.last p := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hcard_int : (interior.image (gaussLobattoNodes p)).card = p - 1 := by
          rw [Finset.card_image_of_injective _ (injective_gaussLobattoNodes p),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0ne.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        have hcard_S : S.card ≤ p - 1 :=
          (Multiset.toFinset_card_le _).trans <| (Polynomial.card_roots' _).trans <|
            (Polynomial.natDegree_derivative_le _).trans (by rw [Polynomial.natDegree_legendre])
        omega
    have hmem : -Real.cos θ ∈ interior.image (gaussLobattoNodes p) := by
      rw [hEq]; exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hderiv_ne).mpr hP'_neg)
    obtain ⟨m, -, hm_eq⟩ := Finset.mem_image.mp hmem
    have hφm : φ m = θ := by
      change Real.arccos (-gaussLobattoNodes p m) = θ
      rw [hm_eq, neg_neg]
      exact Real.arccos_cos (lt_of_le_of_lt ha0 hθ.1).le (lt_of_lt_of_le hθ.2 hbpi).le
    have h1 := Fin.lt_def.mp (hφ_mono.lt_iff_lt.mp (hφm ▸ hθ.1))
    have h2 := Fin.lt_def.mp (hφ_mono.lt_iff_lt.mp (hφm ▸ hθ.2))
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
  have hmono_diff : ∀ a b : Fin (p + 1), a ≤ b →
      ((b : ℝ) - (a : ℝ)) * (Real.pi / ((p : ℝ) + 1 / 2)) ≤ φ b - φ a := fun a b hab ↦ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
    induction d generalizing b with
    | zero => rw [show b = a from Fin.ext (by omega)]; simp
    | succ d ih =>
      let b' : Fin (p + 1) := ⟨a.val + d, by omega⟩
      have hih := ih b' (by simp [b', Fin.le_def]) rfl
      have hst := hstep ⟨a.val + d, by omega⟩
      have h1 : (⟨a.val + d, by omega⟩ : Fin p).castSucc = b' := Fin.ext rfl
      have h2 : (⟨a.val + d, by omega⟩ : Fin p).succ = b := Fin.ext (by simp [hd]; omega)
      rw [h1, h2] at hst
      have hbsub : ((b : ℝ) - (a : ℝ)) = ((b' : ℝ) - (a : ℝ)) + 1 := by
        simp only [b', hd]; push_cast; ring
      rw [hbsub, add_mul, one_mul]; linarith
  rcases le_total j k with hjk | hkj
  · rw [abs_sub_comm (j : ℝ), abs_sub_comm (φ j),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hjk)),
      abs_of_nonneg (sub_nonneg.mpr (hφ_mono.monotone hjk))]
    exact hmono_diff j k hjk
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkj)),
      abs_of_nonneg (sub_nonneg.mpr (hφ_mono.monotone hkj))]
    exact hmono_diff k j hkj

/-- Interior Gauss–Lobatto–Legendre angular sine lower bound and quadrature weight upper bound. -/
theorem gaussLobattoWeights_interior_le {p : ℕ} (hp : 1 ≤ p) {j : Fin (p + 1)}
    (hj0 : j.val ≠ 0) (hjp : j.val ≠ p) :
    1 / (p : ℝ) ≤ Real.sin (Real.arccos (-gaussLobattoNodes p j)) ∧
      gaussLobattoWeights p j ≤
        12 * (Real.sin (Real.arccos (-gaussLobattoNodes p j)) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set φ := Real.arccos (-gaussLobattoNodes p j)
  have hgap0 := arccos_neg_gaussLobattoNodes_gap hp j 0
  have hgapP := arccos_neg_gaussLobattoNodes_gap hp (Fin.last p) j
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, gaussLobattoNodes_zero, neg_neg,
    Real.arccos_one, Fin.val_last, gaussLobattoNodes_last hp, Real.arccos_neg_one] at hgap0 hgapP
  have hφ_lo : Real.pi / ((p : ℝ) + 1 / 2) ≤ φ := by
    have h1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j.val by omega)
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Real.arccos_nonneg _)] at hgap0
    calc Real.pi / ((p : ℝ) + 1 / 2) = 1 * (Real.pi / ((p : ℝ) + 1 / 2)) := (one_mul _).symm
      _ ≤ (j : ℝ) * (Real.pi / ((p : ℝ) + 1 / 2)) := by gcongr
      _ ≤ φ := hgap0
  have hφ_hi : Real.pi / ((p : ℝ) + 1 / 2) ≤ Real.pi - φ := by
    have h1 : (1 : ℝ) ≤ (p : ℝ) - (j : ℝ) := by
      have : ((j.val + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show j.val + 1 ≤ p by omega)
      push_cast at this; linarith
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.mpr (Real.arccos_le_pi _))] at hgapP
    calc Real.pi / ((p : ℝ) + 1 / 2) = 1 * (Real.pi / ((p : ℝ) + 1 / 2)) := (one_mul _).symm
      _ ≤ ((p : ℝ) - (j : ℝ)) * (Real.pi / ((p : ℝ) + 1 / 2)) := by gcongr
      _ ≤ Real.pi - φ := hgapP
  set θ := min φ (Real.pi - φ)
  have hθ_lo : Real.pi / ((p : ℝ) + 1 / 2) ≤ θ := le_min hφ_lo hφ_hi
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ_lo
  have hθpi2 : θ ≤ Real.pi / 2 := by
    rcases le_total φ (Real.pi / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hsin_eq : Real.sin θ = Real.sin φ := by
    rcases le_total φ (Real.pi - φ) with h | h
    · simp [θ, min_eq_left h]
    · simp [θ, min_eq_right h, Real.sin_pi_sub]
  have hsin_ge : 1 / (p : ℝ) ≤ Real.sin θ := by
    calc 1 / (p : ℝ) ≤ 2 / ((p : ℝ) + 1 / 2) := by
          rw [div_le_div_iff₀ hp_pos (by positivity)]; linarith
      _ = 2 / Real.pi * (Real.pi / ((p : ℝ) + 1 / 2)) := by field_simp [Real.pi_pos.ne']
      _ ≤ 2 / Real.pi * θ := by gcongr
      _ ≤ Real.sin θ := Real.mul_le_sin hθ0.le hθpi2
  have hcos_φ : Real.cos φ = -gaussLobattoNodes p j :=
    Real.cos_arccos (by linarith [(gaussLobattoNodes_mem_Icc p j).2])
      (by linarith [(gaussLobattoNodes_mem_Icc p j).1])
  have hP_sq_eq : ((Polynomial.legendre p).eval (Real.cos θ)) ^ 2 =
      ((Polynomial.legendre p).eval (gaussLobattoNodes p j)) ^ 2 := by
    rcases le_total φ (Real.pi - φ) with h | h
    · rw [show θ = φ from min_eq_left h, hcos_φ, Polynomial.legendre_eval_neg, mul_pow,
        show ((-1 : ℝ) ^ p) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, one_mul]
    · rw [show θ = Real.pi - φ from min_eq_right h, Real.cos_pi_sub, hcos_φ, neg_neg]
  have hP'_zero : (Polynomial.legendre p).derivative.eval (Real.cos θ) = 0 := by
    have h0 := eval_derivative_legendre_gaussLobattoNodes hp hj0 hjp
    rcases le_total φ (Real.pi - φ) with h | h
    · rw [show θ = φ from min_eq_left h, hcos_φ]
      have hneg := congrArg (Polynomial.eval (gaussLobattoNodes p j))
        (Polynomial.iterate_derivative_legendre_comp_neg p 1)
      simp only [Function.iterate_one, Polynomial.eval_comp, Polynomial.eval_neg,
        Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, h0, mul_zero] at hneg
      exact hneg
    · rw [show θ = Real.pi - φ from min_eq_right h, Real.cos_pi_sub, hcos_φ, neg_neg]; exact h0
  have hΨ := (sonin_polya_bounds hp hθ0 hθpi2).2
  have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) hsin_ge
  rw [hP'_zero, mul_zero, sub_zero, mul_pow, div_pow,
    show (2 * Real.sqrt (Real.sin θ)) ^ 2 = 4 * Real.sin θ by
      rw [mul_pow, Real.sq_sqrt hsin_pos.le]; norm_num,
    hP_sq_eq] at hΨ
  have hinv_sin2 : 1 / Real.sin θ ^ 2 ≤ (p : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : 1 / (p : ℝ) ^ 2 ≤ Real.sin θ ^ 2 := by
      simpa [div_pow] using pow_le_pow_left₀ (by positivity) hsin_ge 2
    have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ (p : ℝ) ^ 2 by positivity)
    have hc : (p : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) = 1 := by field_simp [hp_pos.ne']
    linarith
  have hΨ_ub : (((p : ℝ) + 1 / 2) ^ 2 + 1 / (4 * Real.sin θ ^ 2)) *
        (Real.sin θ * ((Polynomial.legendre p).eval (gaussLobattoNodes p j)) ^ 2) +
        Real.cos θ ^ 2 / (4 * Real.sin θ) *
          ((Polynomial.legendre p).eval (gaussLobattoNodes p j)) ^ 2 ≤
      3 * (p : ℝ) ^ 2 * Real.sin θ *
        ((Polynomial.legendre p).eval (gaussLobattoNodes p j)) ^ 2 := by
    have hcos2 : Real.cos θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have hcoeff : (((p : ℝ) + 1 / 2) ^ 2 + 1 / (4 * Real.sin θ ^ 2)) * Real.sin θ +
        Real.cos θ ^ 2 / (4 * Real.sin θ) ≤ 3 * (p : ℝ) ^ 2 * Real.sin θ := by
      have h1 : 1 / (4 * Real.sin θ ^ 2) * Real.sin θ + Real.cos θ ^ 2 / (4 * Real.sin θ) ≤
          1 / (2 * Real.sin θ ^ 2) * Real.sin θ := by
        field_simp [hsin_pos.ne']; nlinarith
      have h2 : 1 / (2 * Real.sin θ ^ 2) * Real.sin θ ≤ (p : ℝ) ^ 2 / 2 * Real.sin θ := by
        have : 1 / (2 * Real.sin θ ^ 2) = (1 / Real.sin θ ^ 2) / 2 := by ring
        exact mul_le_mul_of_nonneg_right (by linarith) hsin_pos.le
      have h3 : ((p : ℝ) + 1 / 2) ^ 2 ≤ 5 / 2 * (p : ℝ) ^ 2 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_right h3 hsin_pos.le
      linarith
    have := mul_le_mul_of_nonneg_right hcoeff
      (sq_nonneg ((Polynomial.legendre p).eval (gaussLobattoNodes p j)))
    linarith
  have hP_lo : (p : ℝ) / 2 ≤ 3 * (p : ℝ) ^ 2 * Real.sin φ *
      ((Polynomial.legendre p).eval (gaussLobattoNodes p j)) ^ 2 := by
    rw [← hsin_eq]; linarith
  rw [gaussLobattoWeights_eq hp j]
  have hP2_pos : 0 < ((Polynomial.legendre p).eval (gaussLobattoNodes p j)) ^ 2 :=
    sq_pos_of_ne_zero (legendre_ne_zero_gaussLobattoNodes hp j)
  exact ⟨hsin_eq ▸ hsin_ge, by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hp_pos]; nlinarith [hP_lo]⟩

/-- Uniform upper bound on Gauss–Lobatto–Legendre quadrature weights on `[-1, 1]`. -/
theorem gaussLobattoWeights_le {p : ℕ} (hp : 1 ≤ p) (j : Fin (p + 1)) :
    gaussLobattoWeights p j ≤
      12 * (Real.sin (Real.arccos (-gaussLobattoNodes p j)) / (p : ℝ) + 1 / (p : ℝ) ^ 2) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set φ := Real.arccos (-gaussLobattoNodes p j)
  have hsin_nn : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hend : 2 / ((p : ℝ) * ((p : ℝ) + 1)) ≤ 12 * (Real.sin φ / (p : ℝ) + 1 / (p : ℝ) ^ 2) := by
    have hle : 2 / ((p : ℝ) * ((p : ℝ) + 1)) ≤ 12 / (p : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have : 0 ≤ 12 * (Real.sin φ / (p : ℝ)) := by positivity
    linarith [show 12 * (Real.sin φ / (p : ℝ) + 1 / (p : ℝ) ^ 2) =
      12 * (Real.sin φ / (p : ℝ)) + 12 / (p : ℝ) ^ 2 by ring]
  by_cases hj0 : j.val = 0
  · rw [gaussLobattoWeights_eq hp j, show j = 0 from Fin.ext hj0, gaussLobattoNodes_zero,
      Polynomial.legendre_eval_neg_one,
      show ((-1 : ℝ) ^ p) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, mul_one]
    exact hend
  · by_cases hjp : j.val = p
    · rw [gaussLobattoWeights_eq hp j, show j = Fin.last p from Fin.ext hjp,
        gaussLobattoNodes_last hp, Polynomial.legendre_eval_one, one_pow, mul_one]
      exact hend
    · have hw := (gaussLobattoWeights_interior_le hp hj0 hjp).2
      have : 0 ≤ 12 * (1 / (p : ℝ) ^ 2) := by positivity
      linarith

end Quadrature
