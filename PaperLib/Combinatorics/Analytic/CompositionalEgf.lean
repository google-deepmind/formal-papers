module

public import PaperLib.Combinatorics.Analytic.ImplicitTreeSeries
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Log

import TauCeti.RingTheory.PowerSeries.Subst.Inv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Bivariate EGF PDEs, Compositional Inverse Derivatives, and Binomial-Partition Expansion

This module develops formal power series calculus for bivariate exponential generating series
`A[X]⟦X⟧` (power-series indeterminate $X$, polynomial parameter $y = \mathrm{X}$), compositional
inverse partial derivatives, uniqueness and recurrence bridges for first-order linear bivariate
EGF PDEs, formal binomial powers $(1 + F)^a$, and the formal compositional and
exponential-binomial set-partition formulas.

## Main declarations

- `PowerSeries.polyDeriv`, `PowerSeries.polyDeriv_mul`, `PowerSeries.polyDeriv_pow`,
  `PowerSeries.polyDeriv_derivative`, `PowerSeries.polyDeriv_subst`, `PowerSeries.polyDeriv_egf`:
  coefficient-wise polynomial derivation $\partial_y$ on $R[y]\llbracket X \rrbracket$,
  commutation with $\partial_X$, and the bivariate substitution chain rule.
- `PowerSeries.evalY`, `PowerSeries.evalY_derivative`, `PowerSeries.evalY_subst`,
  `PowerSeries.evalY_substInvOfIsUnit`, `PowerSeries.evalY_egf`: specialization $y \mapsto a$.
- `PowerSeries.derivative_subst_substInvOfIsUnit_mul_derivative`,
  `PowerSeries.isUnit_derivative_substInvOfIsUnit`,
  `PowerSeries.polyDeriv_subst_substInvOfIsUnit_add`,
  `PowerSeries.polyDeriv_substInvOfIsUnit`: $\partial_X$ and $\partial_y$ of `substInvOfIsUnit`.
- `PowerSeries.egf_injective`, `PowerSeries.X_mul_derivative_egf`,
  `PowerSeries.eq_of_mul_derivative_eq_linear`,
  `PowerSeries.eq_of_mul_derivative_eq_linear_polyDeriv`,
  `PowerSeries.one_add_X_mul_C_mul_derivative_egf_iff`,
  `PowerSeries.one_add_X_mul_C_mul_derivative_egf_eq_iff`,
  `PowerSeries.one_add_X_mul_C_mul_derivative_egf_add_C_iff`: ODE/PDE uniqueness and EGF
  recurrence bridges.
- `PowerSeries.oneAddPow`, `PowerSeries.coeff_oneAddPow_X`,
  `PowerSeries.oneAddPow_X_eq_binomialSeries`, `PowerSeries.oneAddPow_nat`,
  `PowerSeries.oneAddPow_add`, `PowerSeries.map_oneAddPow`,
  `PowerSeries.derivative_oneAddPow`, `PowerSeries.polyDeriv_oneAddPow`,
  `PowerSeries.evalY_oneAddPow`, `PowerSeries.oneAddPow_eq_exp_subst_log`: formal binomial powers
  $(1 + F)^a$ over commutative $\mathbb{Q}$-algebras.
- `PowerSeries.factorial_mul_coeff_subst_egf`, `PowerSeries.factorial_mul_coeff_egf_subst_egf`,
  `PowerSeries.factorial_smul_coeff_oneAddPow_egf`, `PowerSeries.coeff_oneAddPow_egf`: formal
  compositional formula and descending-Pochhammer set-partition expansion.
- `PowerSeries.oneAddPow_exp_sub_one_eq_rescale_exp`,
  `PowerSeries.pow_eq_sum_finpartition_descPochhammer`,
  `PowerSeries.polyDeriv_substInvOfIsUnit_quadratic_witness`: non-vacuity witnesses.

## References

* O. Nabawanda, F. Rakotondrajao, A. S. Bamunoba, *Run Distribution Over Flattened Partitions*,
  arXiv:2007.03821 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Polynomial PowerSeries

namespace PowerSeries

/-! ### Coefficient-wise polynomial derivation and parameter specialization -/

section PolyDerivSemiring

variable {R : Type*} [CommSemiring R]

/-- The coefficient-wise polynomial derivative $\partial_y$ on bivariate formal power series
$R[y]\llbracket X \rrbracket$, packaged as an $R$-derivation. -/
noncomputable def polyDeriv : Derivation R (R[X]⟦X⟧) (R[X]⟦X⟧) where
  toFun F := PowerSeries.mk fun n ↦ Polynomial.derivative (coeff n F)
  map_add' F G := PowerSeries.ext fun n ↦ by simp only [coeff_mk, map_add]
  map_smul' r F := PowerSeries.ext fun n ↦ by
    simp only [RingHom.id_apply, coeff_mk, coeff_smul, LinearMap.map_smul]
  map_one_eq_zero' := PowerSeries.ext fun n ↦ by rcases n with _ | k <;> simp
  leibniz' F G := PowerSeries.ext fun n ↦ by
    change coeff n (mk fun k ↦ Polynomial.derivative (coeff k (F * G))) =
      coeff n (F • mk (fun k ↦ Polynomial.derivative (coeff k G)) +
        G • mk (fun k ↦ Polynomial.derivative (coeff k F)))
    rw [coeff_mk, map_add, smul_eq_mul, smul_eq_mul, coeff_mul, coeff_mul, coeff_mul, map_sum]
    simp_rw [Polynomial.derivative_mul]
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun ij _ ↦ by rw [coeff_mk]
    · rw [← Finset.Nat.sum_antidiagonal_swap]
      exact Finset.sum_congr rfl fun ij _ ↦ by
        rw [coeff_mk, Prod.fst_swap, Prod.snd_swap, mul_comm]

/-- Definitional unfolding of `PowerSeries.polyDeriv`. -/
theorem polyDeriv_def (F : R[X]⟦X⟧) :
    polyDeriv F = PowerSeries.mk fun n ↦ Polynomial.derivative (coeff n F) := by rfl

/-- The `n`-th coefficient of `polyDeriv F` is `Polynomial.derivative (coeff n F)`. -/
@[simp, grind =] theorem coeff_polyDeriv (n : ℕ) (F : R[X]⟦X⟧) :
    coeff n (polyDeriv F) = Polynomial.derivative (coeff n F) := by rw [polyDeriv_def, coeff_mk]

/-- The constant coefficient of `polyDeriv F` is `Polynomial.derivative (constantCoeff F)`. -/
@[simp, grind =] theorem constantCoeff_polyDeriv (F : R[X]⟦X⟧) :
    constantCoeff (polyDeriv F) = Polynomial.derivative (constantCoeff F) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_polyDeriv, coeff_zero_eq_constantCoeff_apply]

@[simp] theorem polyDeriv_C (p : R[X]) : polyDeriv (C p) = C (Polynomial.derivative p) :=
  PowerSeries.ext fun n ↦ by rcases n with _ | k <;> simp

@[simp] theorem polyDeriv_X : polyDeriv (X : R[X]⟦X⟧) = 0 :=
  PowerSeries.ext fun n ↦ by rw [coeff_polyDeriv, coeff_X, map_zero]; split_ifs <;> simp

theorem polyDeriv_C_X : polyDeriv (C Polynomial.X : R[X]⟦X⟧) = 1 := by
  rw [polyDeriv_C, Polynomial.derivative_X, map_one]

/-- Leibniz product rule for `PowerSeries.polyDeriv`. -/
theorem polyDeriv_mul (F G : R[X]⟦X⟧) :
    polyDeriv (F * G) = polyDeriv F * G + F * polyDeriv G := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm G]

/-- Scalar-polynomial Leibniz rule for `PowerSeries.polyDeriv`. -/
theorem polyDeriv_C_mul (p : R[X]) (F : R[X]⟦X⟧) :
    polyDeriv (C p * F) = C (Polynomial.derivative p) * F + C p * polyDeriv F := by
  rw [polyDeriv_mul, polyDeriv_C]

/-- Power rule for `PowerSeries.polyDeriv`. -/
theorem polyDeriv_pow (F : R[X]⟦X⟧) (n : ℕ) :
    polyDeriv (F ^ n) = (n : R[X]⟦X⟧) * F ^ (n - 1) * polyDeriv F := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | m
    · simp
    · rw [pow_succ, polyDeriv_mul, ih]; simp only [Nat.add_sub_cancel, Nat.cast_succ]; ring

/-- Mixed partial derivatives commute on $R[y]\llbracket X \rrbracket$:
$\partial_y \partial_X F = \partial_X \partial_y F$. -/
theorem polyDeriv_derivative (F : R[X]⟦X⟧) :
    polyDeriv (d⁄dX F) = d⁄dX (polyDeriv F) :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_polyDeriv, coeff_derivative, coeff_derivative, coeff_polyDeriv,
      Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_natCast,
      Polynomial.derivative_one, add_zero, mul_zero, add_zero]

/-- Coefficient-wise specialization $y \mapsto a$ on bivariate formal power series
$R[y]\llbracket X \rrbracket \to R\llbracket X \rrbracket$. -/
noncomputable def evalY (a : R) : R[X]⟦X⟧ →+* R⟦X⟧ :=
  PowerSeries.map (Polynomial.evalRingHom a)

/-- Definitional unfolding of `PowerSeries.evalY`. -/
theorem evalY_def (a : R) (F : R[X]⟦X⟧) :
    evalY a F = PowerSeries.map (Polynomial.evalRingHom a) F := by rfl

/-- The `n`-th coefficient of `evalY a F` is `(coeff n F).eval a`. -/
@[simp, grind =] theorem coeff_evalY (a : R) (n : ℕ) (F : R[X]⟦X⟧) :
    coeff n (evalY a F) = (coeff n F).eval a := by
  rw [evalY_def, coeff_map, Polynomial.coe_evalRingHom]

/-- The constant coefficient of `evalY a F` is `(constantCoeff F).eval a`. -/
@[simp, grind =] theorem constantCoeff_evalY (a : R) (F : R[X]⟦X⟧) :
    constantCoeff (evalY a F) = (constantCoeff F).eval a := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_evalY, coeff_zero_eq_constantCoeff_apply]

@[simp] theorem evalY_C (a : R) (p : R[X]) : evalY a (C p) = C (p.eval a) := by
  rw [evalY_def, map_C, Polynomial.coe_evalRingHom]

@[simp] theorem evalY_X (a : R) : evalY a (X : R[X]⟦X⟧) = X := by rw [evalY_def, map_X]

theorem evalY_C_X (a : R) : evalY a (C Polynomial.X : R[X]⟦X⟧) = C a := by
  rw [evalY_C, Polynomial.eval_X]

/-- Specialization in `y` commutes with formal differentiation $\partial_X$. -/
theorem evalY_derivative (a : R) (F : R[X]⟦X⟧) :
    evalY a (d⁄dX F) = d⁄dX (evalY a F) :=
  PowerSeries.ext fun n ↦ by simp [coeff_derivative]

end PolyDerivSemiring

section PolyDerivRing

variable {R : Type*} [CommRing R]

private lemma coeff_mul_polyDeriv_eq_zero_of_le {G : R[X]⟦X⟧} (hG : constantCoeff G = 0)
    {n j : ℕ} (hnj : n ≤ j) : coeff n (G ^ j * polyDeriv G) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  have hij_eq : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  rcases Nat.eq_zero_or_pos ij.2 with h2 | h2
  · rw [h2, coeff_zero_eq_constantCoeff_apply, constantCoeff_polyDeriv, hG, map_zero, mul_zero]
  · have hlt : (ij.1 : ℕ∞) < (G ^ j).order :=
      (Nat.cast_lt.mpr (by omega : ij.1 < j)).trans_le (le_order_pow_of_constantCoeff_eq_zero j hG)
    rw [coeff_of_lt_order _ hlt, zero_mul]

/-- **Bivariate chain rule for $\partial_y$ under formal substitution.** If $G \in
R[y]\llbracket X \rrbracket$ satisfies $G(0, y) = 0$, then for every $F \in
R[y]\llbracket X \rrbracket$,
$\partial_y \bigl(F(G)\bigr) = (\partial_y F)(G) + (\partial_X F)(G) \cdot \partial_y G$. -/
theorem polyDeriv_subst (F : R[X]⟦X⟧) {G : R[X]⟦X⟧} (hG : constantCoeff G = 0) :
    polyDeriv (F.subst G) = (polyDeriv F).subst G + (d⁄dX F).subst G * polyDeriv G :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_polyDeriv, coeff_subst_eq_sum_range F hG n, map_sum, map_add,
      coeff_subst_eq_sum_range (polyDeriv F) hG n]
    have hsplit :
        (∑ k ∈ Finset.range (n + 1), Polynomial.derivative (coeff k F • coeff n (G ^ k))) =
          (∑ k ∈ Finset.range (n + 1), coeff k (polyDeriv F) • coeff n (G ^ k)) +
            ∑ k ∈ Finset.range (n + 1), coeff k F * coeff n (polyDeriv (G ^ k)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [smul_eq_mul, Polynomial.derivative_mul, coeff_polyDeriv]
    rw [hsplit]; congr 1
    have h1 : (∑ k ∈ Finset.range (n + 1), coeff k F * coeff n (polyDeriv (G ^ k))) =
        ∑ j ∈ Finset.range (n + 1), coeff j (d⁄dX F) * coeff n (G ^ j * polyDeriv G) := by
      rw [Finset.sum_range_succ (n := n)
          (f := fun j ↦ coeff j (d⁄dX F) * coeff n (G ^ j * polyDeriv G)),
        coeff_mul_polyDeriv_eq_zero_of_le hG le_rfl, mul_zero, add_zero, Finset.sum_range_succ']
      simp only [pow_zero, Derivation.map_one_eq_zero, map_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [polyDeriv_pow, Nat.add_sub_cancel, coeff_derivative, mul_assoc, ← map_natCast C (j + 1),
        coeff_C_mul]
      push_cast; ring
    rw [h1, coeff_mul]
    calc
      (∑ j ∈ Finset.range (n + 1), coeff j (d⁄dX F) * coeff n (G ^ j * polyDeriv G))
        = ∑ ij ∈ Finset.antidiagonal n,
            (∑ j ∈ Finset.range (n + 1), coeff j (d⁄dX F) * coeff ij.1 (G ^ j)) *
              coeff ij.2 (polyDeriv G) := by
          trans ∑ j ∈ Finset.range (n + 1), ∑ ij ∈ Finset.antidiagonal n,
            (coeff j (d⁄dX F) * coeff ij.1 (G ^ j)) * coeff ij.2 (polyDeriv G)
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [coeff_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun ij _ ↦ by ring
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ij _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ ij ∈ Finset.antidiagonal n,
            coeff ij.1 ((d⁄dX F).subst G) * coeff ij.2 (polyDeriv G) := by
          refine Finset.sum_congr rfl fun ij hij ↦ congrArg (· * _) ?_
          have hle : ij.1 ≤ n := by have := Finset.mem_antidiagonal.mp hij; omega
          rw [coeff_subst_eq_sum_range (d⁄dX F) hG ij.1]
          symm
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle)) fun j _ hj ↦ ?_
          simp only [Finset.mem_range, not_lt] at hj
          have hlt : (ij.1 : ℕ∞) < (G ^ j).order :=
            (Nat.cast_lt.mpr (by omega : ij.1 < j)).trans_le
              (le_order_pow_of_constantCoeff_eq_zero j hG)
          rw [coeff_of_lt_order _ hlt, smul_zero]

/-- Parameter specialization $y \mapsto a$ commutes with formal substitution. -/
theorem evalY_subst (a : R) (F : R[X]⟦X⟧) {G : R[X]⟦X⟧} (hG : HasSubst G) :
    evalY a (F.subst G) = (evalY a F).subst (evalY a G) :=
  map_subst hG F

/-- Parameter specialization $y \mapsto a$ commutes with the formal compositional inverse
`PowerSeries.substInvOfIsUnit`. -/
theorem evalY_substInvOfIsUnit (a : R) {H : R[X]⟦X⟧} (hH1 : IsUnit (coeff 1 H)) :
    evalY a (H.substInvOfIsUnit hH1) =
      (evalY a H).substInvOfIsUnit
        (by rw [coeff_evalY]; exact hH1.map (Polynomial.evalRingHom a)) :=
  map_substInvOfIsUnit (Polynomial.evalRingHom a) hH1

end PolyDerivRing

section PolyDerivEgf

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Applying `polyDeriv` to a bivariate EGF differentiates its polynomial sequence termwise. -/
theorem polyDeriv_egf (f : ℕ → A[X]) :
    polyDeriv (egf f) = egf (fun n ↦ Polynomial.derivative (f n)) :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_polyDeriv, coeff_egf, coeff_egf]
    exact Polynomial.derivative_C_mul _ _

/-- Parameter specialization $y \mapsto a$ acts termwise on a bivariate EGF. -/
theorem evalY_egf (a : A) (f : ℕ → A[X]) :
    evalY a (egf f) = egf (fun n ↦ (f n).eval a) :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_evalY, coeff_egf, coeff_egf, Polynomial.eval_mul]
    exact congrArg (· * _) Polynomial.eval_C

end PolyDerivEgf

/-! ### Partial derivatives of formal compositional inverses -/

section SubstInvDeriv

variable {R : Type*} [CommRing R]

/-- **Chain-rule derivative identity for a compositional inverse.** If
$H \in R\llbracket X \rrbracket$ has $H(0) = 0$ and $[X^1] H \in R^\times$, then its
compositional inverse $G := H^{\langle -1 \rangle}$ satisfies $H'(G) \cdot G' = 1$. -/
theorem derivative_subst_substInvOfIsUnit_mul_derivative {H : R⟦X⟧}
    (hH0 : constantCoeff H = 0) (hH1 : IsUnit (coeff 1 H)) :
    (d⁄dX H).subst (H.substInvOfIsUnit hH1) * d⁄dX (H.substInvOfIsUnit hH1) = 1 := by
  rw [← derivative_subst (HasSubst.substInvOfIsUnit H hH1),
    subst_substInvOfIsUnit_right H hH0 hH1, derivative_X]

/-- The formal derivative of the compositional inverse `H.substInvOfIsUnit hH1` is a unit of
$R\llbracket X \rrbracket$. -/
theorem isUnit_derivative_substInvOfIsUnit {H : R⟦X⟧}
    (hH0 : constantCoeff H = 0) (hH1 : IsUnit (coeff 1 H)) :
    IsUnit (d⁄dX (H.substInvOfIsUnit hH1)) :=
  .of_mul_eq_one_right _ (derivative_subst_substInvOfIsUnit_mul_derivative hH0 hH1)

/-- Implicit differentiation in the parameter $y$ of the identity $H(G(X, y), y) = X$ for the
compositional inverse $G = H^{\langle -1 \rangle}$ in $R[y]\llbracket X \rrbracket$. -/
theorem polyDeriv_subst_substInvOfIsUnit_add {H : R[X]⟦X⟧}
    (hH0 : constantCoeff H = 0) (hH1 : IsUnit (coeff 1 H)) :
    (polyDeriv H).subst (H.substInvOfIsUnit hH1) +
      (d⁄dX H).subst (H.substInvOfIsUnit hH1) * polyDeriv (H.substInvOfIsUnit hH1) = 0 := by
  have h := congrArg polyDeriv (subst_substInvOfIsUnit_right H hH0 hH1)
  rwa [polyDeriv_subst H (constantCoeff_substInvOfIsUnit H hH1), polyDeriv_X] at h

/-- **Parameter derivative of a bivariate compositional inverse.** For $H \in
R[y]\llbracket X \rrbracket$ with $H(0, y) = 0$ and $[X^1] H \in R[y]^\times$, its compositional
inverse $G := H^{\langle -1 \rangle}$ satisfies
$\partial_y G = -(\partial_y H)(G) \cdot \partial_X G$. -/
theorem polyDeriv_substInvOfIsUnit {H : R[X]⟦X⟧}
    (hH0 : constantCoeff H = 0) (hH1 : IsUnit (coeff 1 H)) :
    polyDeriv (H.substInvOfIsUnit hH1) =
      -((polyDeriv H).subst (H.substInvOfIsUnit hH1)) * d⁄dX (H.substInvOfIsUnit hH1) := by
  have h1 := derivative_subst_substInvOfIsUnit_mul_derivative hH0 hH1
  have h2 := polyDeriv_subst_substInvOfIsUnit_add hH0 hH1
  linear_combination d⁄dX (H.substInvOfIsUnit hH1) * h2 - polyDeriv (H.substInvOfIsUnit hH1) * h1

end SubstInvDeriv

/-! ### Uniqueness of first-order linear EGF PDEs and recurrence bridge -/

section LinearEgfPde

variable {A : Type*} [CommRing A] [Algebra ℚ A]

private lemma isUnit_natCast_succ {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    IsUnit (((n : ℕ) + 1 : R)) := by
  have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
  refine .of_mul_eq_one (algebraMap ℚ R (1 / ((n : ℚ) + 1))) ?_
  rw [show ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) by simp, ← map_mul,
    mul_one_div_cancel hne, map_one]

private lemma coeff_mul_derivative_of_forall_coeff_eq_zero {R : Type*} [CommRing R]
    (U D : R⟦X⟧) {k : ℕ} (hD : ∀ m ≤ k, coeff m D = 0) :
    coeff k (U * d⁄dX D) = constantCoeff U * (coeff (k + 1) D * ((k : R) + 1)) := by
  rw [coeff_mul, Finset.sum_eq_single (0, k)]
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_derivative]
  · intro ij hij hne
    have hij' : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
    have hlt : ij.2 < k := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
    rw [coeff_derivative, hD (ij.2 + 1) (by omega), zero_mul, mul_zero]
  · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hmem

private lemma coeff_mul_eq_zero_of_forall_coeff_eq_zero {R : Type*} [CommRing R]
    (P D : R⟦X⟧) {k : ℕ} (hD : ∀ m ≤ k, coeff m D = 0) : coeff k (P * D) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  have hij' : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
  rw [hD ij.2 (by omega), mul_zero]

/-- Over a commutative $\mathbb{Q}$-algebra, `PowerSeries.egf` is injective. -/
theorem egf_injective : Function.Injective (egf (R := A)) := fun _ _ h ↦ funext fun n ↦ by
  simpa only [laplaceTransform_egf, coeff_mk] using
    congrArg (fun F ↦ coeff n (laplaceTransform F)) h

/-- Two exponential generating series over a commutative $\mathbb{Q}$-algebra coincide if and only
if their underlying sequences are equal. -/
theorem egf_eq_iff {a b : ℕ → A} : egf a = egf b ↔ a = b := egf_injective.eq_iff

/-- Multiplying an exponential generating series by `C c` scales the sequence termwise by `c`. -/
theorem C_mul_egf (c : A) (a : ℕ → A) : C c * egf a = egf (fun n ↦ c * a n) := by
  rw [← smul_eq_C_mul, ← egf_smul]; rfl

/-- Applying the Euler operator $X \frac{d}{dX}$ to an exponential generating series multiplies
the $n$-th term by $n$. -/
theorem X_mul_derivative_egf (a : ℕ → A) :
    X * d⁄dX (egf a) = egf (fun n ↦ (n : A) * a n) :=
  PowerSeries.ext fun n ↦ by
    cases n with
    | zero => simp
    | succ k =>
      rw [coeff_succ_X_mul, derivative_egf, coeff_egf, coeff_egf]
      have hfac : algebraMap ℚ A (1 / ((k + 1).factorial : ℚ)) * ((k + 1 : ℕ) : A) =
          algebraMap ℚ A (1 / (k.factorial : ℚ)) := by
        rw [show ((k + 1 : ℕ) : A) = algebraMap ℚ A ((k : ℚ) + 1) by simp, ← map_mul,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
        congr 1
        have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
        have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp
      linear_combination a (k + 1) * hfac.symm

/-- **Uniqueness for first-order linear formal ODEs.** Over any commutative $\mathbb{Q}$-algebra
$A$, if $U(0) \in A^\times$ and $F_1, F_2 \in A\llbracket X \rrbracket$ share the same constant
term and satisfy $U \cdot F_i' = P \cdot F_i + R$, then $F_1 = F_2$. -/
theorem eq_of_mul_derivative_eq_linear {U P R F₁ F₂ : A⟦X⟧}
    (hU : IsUnit (constantCoeff U)) (h0 : constantCoeff F₁ = constantCoeff F₂)
    (h₁ : U * d⁄dX F₁ = P * F₁ + R) (h₂ : U * d⁄dX F₂ = P * F₂ + R) :
    F₁ = F₂ := by
  suffices hD : F₁ - F₂ = 0 from sub_eq_zero.mp hD
  set D : A⟦X⟧ := F₁ - F₂
  have hDeq : U * d⁄dX D = P * D := by
    rw [map_sub d⁄dX F₁ F₂]; linear_combination h₁ - h₂
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [coeff_zero_eq_constantCoeff_apply, D, h0]
    | succ k =>
      have hih : ∀ j ≤ k, coeff j D = 0 := fun j hj ↦ ih j (by omega)
      have hcoef := congrArg (coeff k) hDeq
      rw [coeff_mul_derivative_of_forall_coeff_eq_zero U D hih,
        coeff_mul_eq_zero_of_forall_coeff_eq_zero P D hih] at hcoef
      exact (isUnit_natCast_succ (R := A) k).mul_left_eq_zero.mp (hU.mul_right_eq_zero.mp hcoef)

/-- **Uniqueness for first-order linear bivariate PDEs.** Over any commutative $\mathbb{Q}$-algebra
$A$, if $U \in A[y]\llbracket X \rrbracket$ has unit constant term $U(0, y) \in A[y]^\times$ and
$F_1, F_2 \in A[y]\llbracket X \rrbracket$ share the same initial value $F_1(0, y) = F_2(0, y)$ and
both satisfy $U \cdot \partial_X F_i = P \cdot F_i + Q \cdot \partial_y F_i + R$, then
$F_1 = F_2$. -/
theorem eq_of_mul_derivative_eq_linear_polyDeriv {U P Q R F₁ F₂ : A[X]⟦X⟧}
    (hU : IsUnit (constantCoeff U)) (h0 : constantCoeff F₁ = constantCoeff F₂)
    (h₁ : U * d⁄dX F₁ = P * F₁ + Q * polyDeriv F₁ + R)
    (h₂ : U * d⁄dX F₂ = P * F₂ + Q * polyDeriv F₂ + R) :
    F₁ = F₂ := by
  suffices hD : F₁ - F₂ = 0 from sub_eq_zero.mp hD
  set D : A[X]⟦X⟧ := F₁ - F₂
  have hDeq : U * d⁄dX D = P * D + Q * polyDeriv D := by
    rw [map_sub d⁄dX F₁ F₂, map_sub polyDeriv F₁ F₂]; linear_combination h₁ - h₂
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [coeff_zero_eq_constantCoeff_apply, D, h0]
    | succ k =>
      have hih : ∀ j ≤ k, coeff j D = 0 := fun j hj ↦ ih j (by omega)
      have hih' : ∀ j ≤ k, coeff j (polyDeriv D) = 0 := fun j hj ↦ by
        rw [coeff_polyDeriv, hih j hj, map_zero]
      have hcoef := congrArg (coeff k) hDeq
      rw [coeff_mul_derivative_of_forall_coeff_eq_zero U D hih, map_add,
        coeff_mul_eq_zero_of_forall_coeff_eq_zero P D hih,
        coeff_mul_eq_zero_of_forall_coeff_eq_zero Q (polyDeriv D) hih', add_zero] at hcoef
      exact (isUnit_natCast_succ (R := A[X]) k).mul_left_eq_zero.mp (hU.mul_right_eq_zero.mp hcoef)

/-- **EGF coefficient-recurrence bridge (inhomogeneous form).** A polynomial sequence
$P : \mathbb{N} \to A[y]$ satisfies
$(1 + X u_1) \partial_X \widehat{\mathcal{E}}(P) = p_0 \widehat{\mathcal{E}}(P) +
q_0 \partial_y \widehat{\mathcal{E}}(P) + \widehat{\mathcal{E}}(r)$
if and only if $P_{n+1} = (p_0 - n u_1) P_n + q_0 P_n' + r_n$ for all $n \in \mathbb{N}$. -/
theorem one_add_X_mul_C_mul_derivative_egf_iff (u₁ p₀ q₀ : A[X]) (P r : ℕ → A[X]) :
    (1 + X * C u₁) * d⁄dX (egf P) = C p₀ * egf P + C q₀ * polyDeriv (egf P) + egf r ↔
      ∀ n, P (n + 1) = (p₀ - (n : A[X]) * u₁) * P n + q₀ * Polynomial.derivative (P n) + r n := by
  have hLHS : (1 + X * C u₁) * d⁄dX (egf P) =
      egf (fun n ↦ P (n + 1) + (n : A[X]) * u₁ * P n) := by
    rw [add_mul, one_mul, mul_comm X (C u₁), mul_assoc, X_mul_derivative_egf, C_mul_egf,
      derivative_egf, ← egf_add]
    congr 1; funext n
    change P (n + 1) + u₁ * ((n : A[X]) * P n) = P (n + 1) + (n : A[X]) * u₁ * P n; ring
  have hRHS : C p₀ * egf P + C q₀ * polyDeriv (egf P) + egf r =
      egf (fun n ↦ p₀ * P n + q₀ * Polynomial.derivative (P n) + r n) := by
    rw [polyDeriv_egf, C_mul_egf, C_mul_egf, ← egf_add, ← egf_add]; rfl
  rw [hLHS, hRHS, egf_eq_iff, funext_iff]
  exact forall_congr' fun n ↦ ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- **EGF coefficient-recurrence bridge (homogeneous form).** -/
theorem one_add_X_mul_C_mul_derivative_egf_eq_iff (u₁ p₀ q₀ : A[X]) (P : ℕ → A[X]) :
    (1 + X * C u₁) * d⁄dX (egf P) = C p₀ * egf P + C q₀ * polyDeriv (egf P) ↔
      ∀ n, P (n + 1) = (p₀ - (n : A[X]) * u₁) * P n + q₀ * Polynomial.derivative (P n) := by
  simpa only [egf_zero, add_zero, Pi.zero_apply] using
    one_add_X_mul_C_mul_derivative_egf_iff u₁ p₀ q₀ P 0

/-- **EGF coefficient-recurrence bridge (constant forcing term $C(r_0)$).** -/
theorem one_add_X_mul_C_mul_derivative_egf_add_C_iff (u₁ p₀ q₀ r₀ : A[X]) (P : ℕ → A[X]) :
    (1 + X * C u₁) * d⁄dX (egf P) = C p₀ * egf P + C q₀ * polyDeriv (egf P) + C r₀ ↔
      P 1 = p₀ * P 0 + q₀ * Polynomial.derivative (P 0) + r₀ ∧
        ∀ n, P (n + 2) =
          (p₀ - ((n + 1 : ℕ) : A[X]) * u₁) * P (n + 1) +
            q₀ * Polynomial.derivative (P (n + 1)) := by
  have hCr₀ : C r₀ = egf (fun n ↦ if n = 0 then r₀ else 0) :=
    PowerSeries.ext fun n ↦ by
      cases n with
      | zero =>
        rw [coeff_zero_C, coeff_egf, ite_eq_left rfl, Nat.factorial_zero, Nat.cast_one, div_one,
          map_one, one_mul]
      | succ k => rw [coeff_succ_C, coeff_egf, ite_eq_right (Nat.succ_ne_zero k), mul_zero]
  rw [hCr₀, one_add_X_mul_C_mul_derivative_egf_iff]
  exact ⟨fun h ↦ ⟨by simpa using h 0, fun n ↦ by simpa using h (n + 1)⟩,
    fun ⟨h0, hs⟩ n ↦ by cases n with | zero => simpa using h0 | succ k => simpa using hs k⟩

end LinearEgfPde

/-! ### Formal binomial powers and the compositional-binomial partition formula -/

section OneAddPow

variable {A : Type*} [CommRing A] [Algebra ℚ A]

private lemma inv_factorial_mul_factorial_rat (k : ℕ) :
    algebraMap ℚ A (1 / (k.factorial : ℚ)) * (k.factorial : A) = 1 := by
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← map_natCast (algebraMap ℚ A) k.factorial, ← map_mul, one_div_mul_cancel hkf, map_one]

omit [Algebra ℚ A] in
private lemma map_eval_descPochhammer {B : Type*} [CommRing B] (f : A →+* B) (a : A) (k : ℕ) :
    f ((descPochhammer A k).eval a) = (descPochhammer B k).eval (f a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_mul, map_mul, ih]
    simp

/-- The formal binomial power $(1 + F)^a := \sum_{k=0}^\infty \frac{(a)_k}{k!} F^k$ for an
exponent $a$ in a commutative $\mathbb{Q}$-algebra $A$ and $F \in A\llbracket X \rrbracket$. -/
noncomputable def oneAddPow (a : A) (F : A⟦X⟧) : A⟦X⟧ :=
  (PowerSeries.mk fun k ↦
    algebraMap ℚ A (1 / (k.factorial : ℚ)) * (descPochhammer A k).eval a).subst F

/-- Definitional unfolding of `PowerSeries.oneAddPow`. -/
theorem oneAddPow_def (a : A) (F : A⟦X⟧) :
    oneAddPow a F =
      (PowerSeries.mk fun k ↦
        algebraMap ℚ A (1 / (k.factorial : ℚ)) * (descPochhammer A k).eval a).subst F := by rfl

/-- The `k`-th coefficient of `oneAddPow a X` is $\frac{1}{k!}(a)_k$. -/
@[simp, grind =] theorem coeff_oneAddPow_X (a : A) (k : ℕ) :
    coeff k (oneAddPow a (X : A⟦X⟧)) =
      algebraMap ℚ A (1 / (k.factorial : ℚ)) * (descPochhammer A k).eval a := by
  rw [oneAddPow_def, X_subst, coeff_mk]

/-- When $A$ is also a `BinomialRing`, `oneAddPow a X` coincides with `binomialSeries A a`. -/
theorem oneAddPow_X_eq_binomialSeries [BinomialRing A] (a : A) :
    oneAddPow a (X : A⟦X⟧) = binomialSeries A a :=
  PowerSeries.ext fun k ↦ by
    rw [coeff_oneAddPow_X, binomialSeries_coeff, smul_eq_mul, mul_one]
    have hdesc : (descPochhammer A k).eval a = (k.factorial : A) * Ring.choose a k := by
      rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
          Polynomial.eval_mul, ih]
        exact congrArg _ (by simp [Polynomial.smeval_sub, Polynomial.smeval_X,
          Polynomial.smeval_natCast])
    rw [hdesc, ← mul_assoc, inv_factorial_mul_factorial_rat, one_mul]

/-- When $F(0) = 0$, the constant term of $(1 + F)^a$ is $1$. -/
@[simp] theorem constantCoeff_oneAddPow (a : A) {F : A⟦X⟧} (hF : constantCoeff F = 0) :
    constantCoeff (oneAddPow a F) = 1 := by
  rw [oneAddPow_def, constantCoeff_eq,
    constantCoeff_subst_of_constantCoeff_zero (by simpa [constantCoeff_eq] using hF),
    Algebra.algebraMap_self, RingHom.id_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  simp

/-- **Differential equation of $(1 + X)^a$.** Over any commutative $\mathbb{Q}$-algebra $A$,
$(1 + X) \cdot \frac{d}{dX}(1 + X)^a = a (1 + X)^a$. -/
theorem derivative_oneAddPow_X (a : A) :
    (1 + X) * d⁄dX (oneAddPow a (X : A⟦X⟧)) = C a * oneAddPow a (X : A⟦X⟧) :=
  PowerSeries.ext fun n ↦ by
    rw [add_mul, one_mul, map_add, coeff_derivative, coeff_oneAddPow_X, coeff_C_mul,
      coeff_oneAddPow_X]
    cases n with
    | zero => simp
    | succ k =>
      rw [coeff_succ_X_mul, coeff_derivative, coeff_oneAddPow_X]
      have hfac1 : algebraMap ℚ A (1 / ((k + 2).factorial : ℚ)) * ((k + 1 : ℕ) + 1 : A) =
          algebraMap ℚ A (1 / ((k + 1).factorial : ℚ)) := by
        rw [show ((k + 1 : ℕ) + 1 : A) = algebraMap ℚ A (((k + 1 : ℕ) + 1 : ℚ)) by simp,
          ← map_mul, Nat.factorial_succ (k + 1), Nat.cast_mul, Nat.cast_add_one]
        congr 1
        have hk2 : ((k + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
        have hkf : ((k + 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
        field_simp
      have hstep : (descPochhammer A (k + 2)).eval a =
          (descPochhammer A (k + 1)).eval a * (a - ((k : A) + 1)) := by
        rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_natCast, Nat.cast_succ]
      rw [hstep, mul_assoc (algebraMap ℚ A (1 / ((k + 2).factorial : ℚ))),
        mul_comm ((descPochhammer A (k + 1)).eval a * (a - ((k : A) + 1))), ← mul_assoc, hfac1]
      ring

/-- Over any commutative $\mathbb{Q}$-algebra $A$, $(1 + X)^a = \exp\bigl(a \log(1 + X)\bigr)$. -/
theorem oneAddPow_X_eq_exp_subst_log (a : A) :
    oneAddPow a (X : A⟦X⟧) = (exp A).subst (C a * log A) := by
  have hlog_const : constantCoeff (C a * log A) = 0 := by simp
  have hlog_s : HasSubst (C a * log A) := .of_constantCoeff_zero' hlog_const
  refine eq_of_mul_derivative_eq_linear (U := 1 + X) (P := C a) (R := 0) (by simp) ?_ ?_ ?_
  · rw [constantCoeff_oneAddPow a constantCoeff_X, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero (by simpa [constantCoeff_eq] using hlog_const)]
    simp
  · rw [add_zero]; exact derivative_oneAddPow_X a
  · rw [add_zero, derivative_subst hlog_s, derivative_exp, Derivation.leibniz, derivative_C,
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    calc
      (1 + X) * ((exp A).subst (C a * log A) * (C a * d⁄dX (log A)))
        = C a * (exp A).subst (C a * log A) * (d⁄dX (log A) * (1 + X)) := by ring
      _ = C a * (exp A).subst (C a * log A) := by rw [derivative_log_mul_one_add_X, mul_one]

/-- Over any commutative $\mathbb{Q}$-algebra $A$, for every $a \in A$ and $F \in
A\llbracket X \rrbracket$ with $F(0) = 0$, $(1 + F)^a = \exp\bigl(a \log(1 + F)\bigr)$. -/
theorem oneAddPow_eq_exp_subst_log (a : A) {F : A⟦X⟧} (hF : constantCoeff F = 0) :
    oneAddPow a F = (exp A).subst (C a * (log A).subst F) := by
  have hFs : HasSubst F := .of_constantCoeff_zero' hF
  have hlog_s : HasSubst (C a * log A) := .of_constantCoeff_zero' (by simp)
  have hX := congrArg (subst F) (oneAddPow_X_eq_exp_subst_log a)
  rw [oneAddPow_def, X_subst, subst_comp_subst_apply hlog_s hFs, subst_mul hFs, subst_C] at hX
  exact hX

private lemma oneAddPow_X_nat (m : ℕ) : oneAddPow (m : A) (X : A⟦X⟧) = (1 + X) ^ m := by
  refine eq_of_mul_derivative_eq_linear (U := 1 + X) (P := C (m : A)) (R := 0) (by simp) ?_ ?_ ?_
  · rw [constantCoeff_oneAddPow _ constantCoeff_X]; simp
  · rw [add_zero]; exact derivative_oneAddPow_X (m : A)
  · rw [add_zero, derivative_pow, map_add, derivative_one, derivative_X, zero_add, mul_one]
    cases m with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, map_natCast C (k + 1), pow_succ]; ring

private lemma oneAddPow_X_add (a b : A) :
    oneAddPow (a + b) (X : A⟦X⟧) = oneAddPow a (X : A⟦X⟧) * oneAddPow b (X : A⟦X⟧) := by
  refine eq_of_mul_derivative_eq_linear (U := 1 + X) (P := C (a + b)) (R := 0) (by simp) ?_ ?_ ?_
  · rw [constantCoeff_oneAddPow _ constantCoeff_X, map_mul,
      constantCoeff_oneAddPow _ constantCoeff_X, constantCoeff_oneAddPow _ constantCoeff_X,
      mul_one]
  · rw [add_zero]; exact derivative_oneAddPow_X (a + b)
  · rw [add_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, map_add]
    linear_combination oneAddPow b (X : A⟦X⟧) * derivative_oneAddPow_X a +
      oneAddPow a (X : A⟦X⟧) * derivative_oneAddPow_X b

/-- For a natural number exponent $m \in \mathbb{N}$, `oneAddPow (m : A) F` equals `(1 + F) ^ m`. -/
theorem oneAddPow_nat (m : ℕ) {F : A⟦X⟧} (hF : HasSubst F) :
    oneAddPow (m : A) F = (1 + F) ^ m := by
  have h := congrArg (subst F) (oneAddPow_X_nat (A := A) m)
  rw [oneAddPow_def, X_subst, ← coe_substAlgHom hF, map_pow, map_add, map_one,
    coe_substAlgHom, subst_X hF] at h
  exact h

@[simp] theorem oneAddPow_zero {F : A⟦X⟧} (hF : HasSubst F) : oneAddPow (0 : A) F = 1 := by
  simpa only [Nat.cast_zero, pow_zero] using oneAddPow_nat (A := A) 0 hF

@[simp] theorem oneAddPow_one {F : A⟦X⟧} (hF : HasSubst F) : oneAddPow (1 : A) F = 1 + F := by
  simpa only [Nat.cast_one, pow_one] using oneAddPow_nat (A := A) 1 hF

/-- **Exponent additivity for `oneAddPow`**: $(1 + F)^{a + b} = (1 + F)^a (1 + F)^b$. -/
theorem oneAddPow_add (a b : A) {F : A⟦X⟧} (hF : HasSubst F) :
    oneAddPow (a + b) F = oneAddPow a F * oneAddPow b F := by
  have h := congrArg (subst F) (oneAddPow_X_add a b)
  rw [oneAddPow_def, oneAddPow_def, oneAddPow_def, X_subst, X_subst, X_subst, subst_mul hF] at h
  exact h

/-- Reciprocal identity for `oneAddPow`: $(1 + F)^a (1 + F)^{-a} = 1$. -/
theorem oneAddPow_mul_oneAddPow_neg (a : A) {F : A⟦X⟧} (hF : HasSubst F) :
    oneAddPow a F * oneAddPow (-a) F = 1 := by
  rw [← oneAddPow_add a (-a) hF, add_neg_cancel, oneAddPow_zero hF]

/-- Formal substitution commutes with `PowerSeries.oneAddPow`:
$\bigl((1 + F)^a\bigr)(G) = (1 + F(G))^a$. -/
theorem oneAddPow_subst (a : A) {F G : A⟦X⟧} (hF : HasSubst F) (hG : HasSubst G) :
    (oneAddPow a F).subst G = oneAddPow a (F.subst G) := by
  rw [oneAddPow_def, oneAddPow_def, subst_comp_subst_apply hF hG]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras commute with `oneAddPow`. -/
theorem map_oneAddPow {B : Type*} [CommRing B] [Algebra ℚ B] (f : A →+* B) (a : A)
    {F : A⟦X⟧} (hF : HasSubst F) :
    (oneAddPow a F).map f = oneAddPow (f a) (F.map f) := by
  rw [oneAddPow_def, oneAddPow_def, PowerSeries.map, map_subst hF, ← PowerSeries.map]
  congr 1
  exact PowerSeries.ext fun k ↦ by
    rw [coeff_map, coeff_mk, coeff_mk, map_mul, RingHom.map_rat_algebraMap, map_eval_descPochhammer]

/-- **Formal derivative of $(1 + F)^a$.** For any $a \in A$ and substitutable
$F \in A\llbracket X \rrbracket$,
$(1 + F) \cdot \partial_X\bigl((1 + F)^a\bigr) = a (1 + F)^a \cdot \partial_X F$. -/
theorem derivative_oneAddPow (a : A) {F : A⟦X⟧} (hF : HasSubst F) :
    (1 + F) * d⁄dX (oneAddPow a F) = C a * oneAddPow a F * d⁄dX F := by
  have hsub := congrArg (subst F) (derivative_oneAddPow_X a)
  rw [oneAddPow_def, X_subst, ← coe_substAlgHom hF, map_mul, map_mul, map_add, map_one,
    coe_substAlgHom, subst_X hF, subst_C] at hsub
  rw [oneAddPow_def, derivative_subst hF, ← mul_assoc, hsub]
  rfl

/-- The series `(1 + X) ^ (Polynomial.C a)` in $A[y]\llbracket X \rrbracket$ has constant-in-$y$
coefficients and is annihilated by `polyDeriv`. -/
theorem polyDeriv_oneAddPow_X_C (a : A) :
    polyDeriv (oneAddPow (Polynomial.C a) (X : A[X]⟦X⟧)) = 0 :=
  PowerSeries.ext fun k ↦ by
    rw [coeff_polyDeriv, coeff_oneAddPow_X, map_zero, ← map_eval_descPochhammer Polynomial.C a k]
    have halg : algebraMap ℚ A[X] (1 / (k.factorial : ℚ)) =
        Polynomial.C (algebraMap ℚ A (1 / (k.factorial : ℚ))) := rfl
    rw [halg, ← map_mul Polynomial.C, Polynomial.derivative_C]

/-- **Parameter derivative of $(1 + F)^a$.** For $a \in A$ and $F \in A[y]\llbracket X \rrbracket$
with $F(0, y) = 0$,
$(1 + F) \cdot \partial_y\bigl((1 + F)^a\bigr) = a (1 + F)^a \cdot \partial_y F$. -/
theorem polyDeriv_oneAddPow (a : A) {F : A[X]⟦X⟧} (hF : constantCoeff F = 0) :
    (1 + F) * polyDeriv (oneAddPow (Polynomial.C a) F) =
      C (Polynomial.C a) * oneAddPow (Polynomial.C a) F * polyDeriv F := by
  have hFs : HasSubst F := .of_constantCoeff_zero' hF
  have hsub := congrArg (subst F) (derivative_oneAddPow_X (Polynomial.C a))
  rw [oneAddPow_def, X_subst, ← coe_substAlgHom hFs, map_mul, map_mul, map_add, map_one,
    coe_substAlgHom, subst_X hFs, subst_C] at hsub
  have hpd0 : polyDeriv (PowerSeries.mk fun k ↦
      algebraMap ℚ A[X] (1 / (k.factorial : ℚ)) * (descPochhammer A[X] k).eval (Polynomial.C a)) =
      0 := by simpa only [oneAddPow_def, X_subst] using polyDeriv_oneAddPow_X_C a
  rw [oneAddPow_def, polyDeriv_subst _ hF, hpd0, ← coe_substAlgHom hFs, map_zero, zero_add,
    ← mul_assoc, coe_substAlgHom, hsub]
  rfl

/-- Parameter specialization $y \mapsto y_0$ commutes with `PowerSeries.oneAddPow`. -/
theorem evalY_oneAddPow (y0 : A) (p : A[X]) {F : A[X]⟦X⟧} (hF : HasSubst F) :
    evalY y0 (oneAddPow p F) = oneAddPow (p.eval y0) (evalY y0 F) :=
  map_oneAddPow (Polynomial.evalRingHom y0) p hF

omit [Algebra ℚ A] in
private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → A[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff A m) f s

omit [Algebra ℚ A] in
private lemma poly_coeff_X_pow_mul_C (c : A) (k m : ℕ) :
    (Polynomial.X ^ k * Polynomial.C c).coeff m = if k = m then c else 0 := by
  by_cases h : k = m
  · subst h; simp
  · rw [ite_eq_right h, Polynomial.coeff_X_pow_mul']
    split_ifs with hle
    · rw [Polynomial.coeff_C, ite_eq_right (by omega)]
    · rfl

private lemma inv_factorial_mul_factorial_coeff_egf_pow_eq_sum_finpartition
    {f : ℕ → A} (hf0 : f 0 = 0) (m n : ℕ) :
    algebraMap ℚ A (1 / (m.factorial : ℚ)) * ((n.factorial : A) * coeff n ((egf f) ^ m)) =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
        P.parts.card = m), ∏ B ∈ P.parts, f B.card := by
  classical
  let ft : ℕ → A[X] := fun k ↦ Polynomial.X * Polynomial.C (f k)
  have hft0 : ft 0 = 0 := by simp [ft, hf0]
  have hegf_ft : egf ft = C Polynomial.X * (egf f).map Polynomial.C :=
    PowerSeries.ext fun k ↦ by
      rw [coeff_egf, coeff_C_mul, coeff_map, coeff_egf]
      have halg : algebraMap ℚ A[X] (1 / (k.factorial : ℚ)) =
          Polynomial.C (algebraMap ℚ A (1 / (k.factorial : ℚ))) := rfl
      rw [halg, map_mul]; dsimp only [ft]; ring
  have hExp := congrArg (fun p : A[X] ↦ p.coeff m)
    (factorial_smul_coeff_exp_subst_egf (R := A[X]) hft0 n)
  have hRHS :
      (∑ P : Finpartition (Finset.univ : Finset (Fin n)), ∏ B ∈ P.parts, ft B.card).coeff m =
        ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
          P.parts.card = m), ∏ B ∈ P.parts, f B.card := by
    rw [poly_coeff_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun P _ ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod Polynomial.C,
        poly_coeff_X_pow_mul_C]
  have hLHS :
      (n.factorial • coeff n ((exp A[X]).subst (egf ft))).coeff m =
        algebraMap ℚ A (1 / (m.factorial : ℚ)) * ((n.factorial : A) * coeff n ((egf f) ^ m)) := by
    rw [nsmul_eq_mul, coeff_subst_eq_sum_range (exp A[X]) (by simp [hft0]) n, Finset.mul_sum,
      poly_coeff_sum]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ((n.factorial : A[X]) * (coeff k (exp A[X]) • coeff n (egf ft ^ k))).coeff m =
          if k = m then
            algebraMap ℚ A (1 / (m.factorial : ℚ)) * ((n.factorial : A) * coeff n ((egf f) ^ m))
          else 0 := fun k _ ↦ by
      rw [hegf_ft, mul_pow, ← map_pow C, ← map_pow (PowerSeries.map Polynomial.C),
        coeff_C_mul, coeff_map, coeff_exp, smul_eq_mul,
        show (n.factorial : A[X]) = Polynomial.C (n.factorial : A) by simp,
        show algebraMap ℚ A[X] (1 / (k.factorial : ℚ)) =
          Polynomial.C (algebraMap ℚ A (1 / (k.factorial : ℚ))) from rfl,
        show Polynomial.C (n.factorial : A) *
            (Polynomial.C (algebraMap ℚ A (1 / (k.factorial : ℚ))) *
              (Polynomial.X ^ k * Polynomial.C (coeff n ((egf f) ^ k)))) =
          Polynomial.X ^ k * Polynomial.C (algebraMap ℚ A (1 / (k.factorial : ℚ)) *
            ((n.factorial : A) * coeff n ((egf f) ^ k))) by simp only [map_mul]; ring,
        poly_coeff_X_pow_mul_C]
      by_cases hkm : k = m
      · subst hkm; simp
      · simp [hkm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (n + 1)) m]
    by_cases hm : m ∈ Finset.range (n + 1)
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm]
      simp only [Finset.mem_range, not_lt] at hm
      have hlt : (n : ℕ∞) < ((egf f) ^ m).order :=
        (Nat.cast_lt.mpr (by omega : n < m)).trans_le
          (le_order_pow_of_constantCoeff_eq_zero m (by simp [hf0]))
      rw [coeff_of_lt_order _ hlt, mul_zero, mul_zero]
  rw [hLHS, hRHS] at hExp
  exact hExp

/-- **Formal Compositional Formula.** Over any commutative $\mathbb{Q}$-algebra $A$, for every
$\Phi \in A\llbracket X \rrbracket$, sequence $f : \mathbb{N} \to A$ with $f(0) = 0$, and
$n \in \mathbb{N}$,
$n! \cdot [X^n] \Phi\bigl(\widehat{\mathcal{E}}(f)\bigr) = \sum_{P \in \Pi(\mathrm{Fin}\, n)}
\lvert P \rvert! \, ([X^{\lvert P \rvert}] \Phi) \prod_{B \in P} f(\lvert B \rvert)$. -/
theorem factorial_mul_coeff_subst_egf (Φ : A⟦X⟧) {f : ℕ → A} (hf0 : f 0 = 0) (n : ℕ) :
    (n.factorial : A) * coeff n (Φ.subst (egf f)) =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (P.parts.card.factorial : A) * coeff P.parts.card Φ * ∏ B ∈ P.parts, f B.card := by
  classical
  calc
    (n.factorial : A) * coeff n (Φ.subst (egf f))
      = ∑ m ∈ Finset.range (n + 1),
          ((m.factorial : A) * coeff m Φ) *
            (algebraMap ℚ A (1 / (m.factorial : ℚ)) *
              ((n.factorial : A) * coeff n ((egf f) ^ m))) := by
        rw [coeff_subst_eq_sum_range Φ (by simp [hf0]) n, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [smul_eq_mul]
        linear_combination
          -((n.factorial : A) * coeff m Φ * coeff n (egf f ^ m)) *
            inv_factorial_mul_factorial_rat (A := A) m
    _ = ∑ m ∈ Finset.range (n + 1),
          ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
            P.parts.card = m),
            (P.parts.card.factorial : A) * coeff P.parts.card Φ * ∏ B ∈ P.parts, f B.card := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [inv_factorial_mul_factorial_coeff_egf_pow_eq_sum_finpartition hf0 m n, Finset.mul_sum]
        exact Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
    _ = ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
          (P.parts.card.factorial : A) * coeff P.parts.card Φ * ∏ B ∈ P.parts, f B.card :=
        Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
          (g := fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ P.parts.card)
          (fun P _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using P.card_parts_le_card)))
          (fun P ↦ (P.parts.card.factorial : A) * coeff P.parts.card Φ * ∏ B ∈ P.parts, f B.card)

/-- **Formal Compositional Formula for EGFs.** For sequences $g, f : \mathbb{N} \to A$ with
$f(0) = 0$ over a commutative $\mathbb{Q}$-algebra $A$,
$n! \cdot [X^n]\bigl(\widehat{\mathcal{E}}(g) \circ \widehat{\mathcal{E}}(f)\bigr) =
\sum_{P \in \Pi(\mathrm{Fin}\, n)} g(\lvert P \rvert) \prod_{B \in P} f(\lvert B \rvert)$. -/
theorem factorial_mul_coeff_egf_subst_egf (g : ℕ → A) {f : ℕ → A} (hf0 : f 0 = 0) (n : ℕ) :
    (n.factorial : A) * coeff n ((egf g).subst (egf f)) =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        g P.parts.card * ∏ B ∈ P.parts, f B.card := by
  rw [factorial_mul_coeff_subst_egf (egf g) hf0 n]
  exact Finset.sum_congr rfl fun P _ ↦ by
    rw [coeff_egf, ← mul_assoc, mul_comm (P.parts.card.factorial : A),
      inv_factorial_mul_factorial_rat, one_mul]

/-- **Exponential-binomial set-partition expansion (factorial form).** Over any commutative
$\mathbb{Q}$-algebra $A$, for any exponent $a \in A$ and sequence $f : \mathbb{N} \to A$ with
$f(0) = 0$,
$n! \cdot [X^n]\bigl(1 + \widehat{\mathcal{E}}(f)\bigr)^a =
\sum_{P \in \Pi(\mathrm{Fin}\, n)} (a)_{\lvert P \rvert} \prod_{B \in P} f(\lvert B \rvert)$. -/
theorem factorial_smul_coeff_oneAddPow_egf (a : A) {f : ℕ → A} (hf0 : f 0 = 0) (n : ℕ) :
    (n.factorial : A) * coeff n (oneAddPow a (egf f)) =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (descPochhammer A P.parts.card).eval a * ∏ B ∈ P.parts, f B.card := by
  rw [oneAddPow_def, factorial_mul_coeff_subst_egf _ hf0 n]
  exact Finset.sum_congr rfl fun P _ ↦ by
    rw [coeff_mk, ← mul_assoc, mul_comm (P.parts.card.factorial : A),
      inv_factorial_mul_factorial_rat, one_mul]

/-- **Exponential-binomial set-partition expansion (divided form).** -/
theorem coeff_oneAddPow_egf (a : A) {f : ℕ → A} (hf0 : f 0 = 0) (n : ℕ) :
    coeff n (oneAddPow a (egf f)) =
      algebraMap ℚ A (1 / (n.factorial : ℚ)) *
        ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
          (descPochhammer A P.parts.card).eval a * ∏ B ∈ P.parts, f B.card := by
  rw [← factorial_smul_coeff_oneAddPow_egf a hf0 n, ← mul_assoc, inv_factorial_mul_factorial_rat,
    one_mul]

end OneAddPow

/-! ### Non-vacuity witnesses -/

section Witnesses

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Over any commutative $\mathbb{Q}$-algebra $A$, $(1 + (\exp(X) - 1))^a = \exp(a X)$. -/
theorem oneAddPow_exp_sub_one_eq_rescale_exp (a : A) :
    oneAddPow a (exp A - 1) = rescale a (exp A) := by
  rw [oneAddPow_eq_exp_subst_log a (by simp), subst_log_exp_sub_one]
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_subst_eq_sum_range (exp A) (by simp) n, coeff_rescale, coeff_exp,
    Finset.sum_eq_single n]
  · rw [mul_pow, ← map_pow C, coeff_C_mul, coeff_X_pow_self, mul_one, coeff_exp, smul_eq_mul,
      mul_comm]
  · intro k _ hkn
    rw [mul_pow, ← map_pow C, coeff_C_mul, coeff_X_pow, ite_eq_right hkn.symm, mul_zero, smul_zero]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem

/-- **Stirling falling-factorial expansion (non-vacuity witness for
`factorial_smul_coeff_oneAddPow_egf`).** For any element $a$ of a commutative $\mathbb{Q}$-algebra
$A$ and any $n \in \mathbb{N}$,
$a^n = \sum_{P \in \Pi(\mathrm{Fin}\, n)} (a)_{\lvert P \rvert}$. -/
theorem pow_eq_sum_finpartition_descPochhammer (a : A) (n : ℕ) :
    a ^ n = ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
      (descPochhammer A P.parts.card).eval a := by
  let f : ℕ → A := fun k ↦ if k = 0 then 0 else 1
  have hegf : egf f = exp A - 1 := PowerSeries.ext fun k ↦ by cases k <;> simp [f]
  have h := factorial_smul_coeff_oneAddPow_egf a (f := f) rfl n
  rw [hegf, oneAddPow_exp_sub_one_eq_rescale_exp, coeff_rescale, coeff_exp, mul_left_comm,
    mul_comm (n.factorial : A), inv_factorial_mul_factorial_rat, mul_one] at h
  rw [h]
  exact Finset.sum_congr rfl fun P _ ↦ by
    rw [Finset.prod_eq_one fun B hB ↦ by
      simp [f, Finset.card_ne_zero.mpr (P.nonempty_of_mem_parts hB)], mul_one]

/-- **Nontrivial bivariate compositional-inverse witness over
$\mathbb{Q}[y]\llbracket X \rrbracket$.** For $H(X, y) = X - y X^2$, its compositional inverse
$G = H^{\langle -1 \rangle}$ satisfies $\partial_y G = G^2 \cdot \partial_X G$ and
$G(X, 0) = X$. -/
theorem polyDeriv_substInvOfIsUnit_quadratic_witness :
    let H : (ℚ[X])⟦X⟧ := X - C Polynomial.X * X ^ 2
    have hH1 : IsUnit (coeff 1 H) := by simp [H]
    let G := H.substInvOfIsUnit hH1
    polyDeriv G = G ^ 2 * d⁄dX G ∧ evalY 0 G = X := by
  let H : (ℚ[X])⟦X⟧ := X - C Polynomial.X * X ^ 2
  have hH0 : constantCoeff H = 0 := by simp [H]
  have hH1 : IsUnit (coeff 1 H) := by simp [H]
  let G := H.substInvOfIsUnit hH1
  have hGs : HasSubst G := HasSubst.substInvOfIsUnit H hH1
  refine ⟨?_, ?_⟩
  · have hpd : polyDeriv H = -(X ^ 2 : (ℚ[X])⟦X⟧) := by simp [H]
    have hsub : (polyDeriv H).subst G = -(G ^ 2) := by
      rw [hpd, ← coe_substAlgHom hGs, map_neg, map_pow, coe_substAlgHom, subst_X hGs]
    rw [polyDeriv_substInvOfIsUnit hH0 hH1, hsub, neg_neg]
  · rw [evalY_substInvOfIsUnit (0 : ℚ) hH1]
    have hHeval : evalY (0 : ℚ) H = X := by simp [H]
    symm
    exact (evalY (0 : ℚ) H).eq_substInvOfIsUnit_of_subst_eq_X (by simp [hHeval]) _ HasSubst.X'
      (by rw [hHeval, subst_X HasSubst.X'])

end Witnesses

end PowerSeries
