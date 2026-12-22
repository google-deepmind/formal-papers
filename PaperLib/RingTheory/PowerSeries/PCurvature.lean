/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PowerSeries.DFinite
public import PaperLib.RingTheory.PowerSeries.DieudonneDwork
public import TauCeti.RingTheory.PowerSeries.Primitive

import Mathlib.NumberTheory.Wilson
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# First-Order Linear Differential Equations and Jacobson's $p$-Curvature Formula

This module develops the standard Lean axioms algebraic and $p$-adic congruence theory of
first-order
homogeneous linear differential equations $y' = f y$ over formal power series and formal Laurent
series, together with Jacobson's mod-$p$ $p$-curvature formula over $\mathbb{Z}_{(p)}$ and
$\mathbb{F}_p$:

1. **Normalized fundamental solution and primitive bridges**:
   building on `PowerSeries.primitive` ($\int_0^X f = \sum_{n \ge 1} \frac{c_{n - 1}}{n} X^n$),
   `PowerSeries.odeFundSol f` ($y_f = \exp(\int_0^X f) \in 1 + X \mathbb{Q}\llbracket X \rrbracket$)
   with rescaling equivariance, exponential addition/inversion laws, and sequence bridges to
   `PowerSeries.expDivisorLog`.
2. **One-dimensional solution spaces and differential-extension pole bounds**:
   kernel of `d⁄dX` in torsion-free characteristic zero (`PowerSeries.eq_C_of_derivative_eq_zero`,
   `LaurentSeries.eq_coe_C_of_derivative_eq_zero`), solution spaces of $y' = f y$ in
   $\mathbb{Q}\llbracket X \rrbracket$ and $\mathbb{Q}(\!(X)\!)$, four-way algebraicity
   equivalence (`PowerSeries.ode_solutions_isAlgebraic_tfae`), simple-pole and rational-residue
   bounds for algebraic solutions in differential domain extensions of $K(\!(X)\!)$
   (`LaurentSeries.ode_simple_pole_of_isAlgebraic`), and negative-index vanishing under cofinite
   Frobenius congruences (`LaurentSeries.coeff_neg_eq_zero_of_eventually_frobeniusCongruence`).
3. **Mod-$p$ reduction from $\mathbb{Z}_{(p)}$ and Jacobson's $p$-curvature formula**:
   residue ring homomorphism `Rat.locSubringToZMod p : Rat.locSubring p →+* ZMod p` with kernel
   $p \mathbb{Z}_{(p)}$, zero $p$-curvature (`PowerSeries.HasZeroPCurvature`), Jacobson's mod-$p$
   identities (`PowerSeries.derivative_iterate_sub_one_zmod`,
   `PowerSeries.jacobson_pCurvature_zmod`) via Wilson's theorem, and equivalences with
   `Rat.FrobeniusCongruence`.

## Main declarations

* `PowerSeries.rescale_primitive`, `PowerSeries.primitive_mk_succ`.
* `PowerSeries.odeFundSol`, `PowerSeries.derivative_odeFundSol`, `PowerSeries.odeFundSol_add`,
  `PowerSeries.odeFundSol_neg`, `PowerSeries.rescale_odeFundSol`, `PowerSeries.odeFundSol_mk_succ`.
* `PowerSeries.eq_C_of_derivative_eq_zero`, `LaurentSeries.eq_coe_C_of_derivative_eq_zero`,
  `PowerSeries.derivative_eq_mul_iff`, `LaurentSeries.derivative_eq_coe_mul_iff`,
  `PowerSeries.ode_solutions_isAlgebraic_tfae`,
  `PowerSeries.forall_ode_powerSeries_isAlgebraic_iff`,
  `PowerSeries.forall_ode_laurentSeries_isAlgebraic_iff`.
* `LaurentSeries.exists_derivative_eq_mul_of_isAlgebraic_ode`,
  `LaurentSeries.ode_simple_pole_of_isAlgebraic`,
  `LaurentSeries.ode_simple_pole_of_isAlgebraic_ratFunc`,
  `Rat.dvd_natAbs_num_of_memLocMultiple_self`,
  `LaurentSeries.coeff_neg_eq_zero_of_eventually_frobeniusCongruence`.
* `Rat.locSubringToZMod`, `Rat.locSubringToZMod_eq_zero_iff`, `PowerSeries.HasZeroPCurvature`,
  `PowerSeries.hasZeroPCurvature_iff_map_locSubringToZMod`,
  `PowerSeries.derivative_iterate_sub_one_zmod`, `PowerSeries.jacobson_pCurvature_zmod`,
  `PowerSeries.derivative_iterate_sub_one_add_pow_eq_zero_iff_zmod`,
  `PowerSeries.hasZeroPCurvature_iff_frobeniusCongruence`,
  `PowerSeries.hasZeroPCurvature_mk_succ_iff`,
  `PowerSeries.hasZeroPCurvature_mk_intCast_succ_iff`,
  `PowerSeries.hasZeroPCurvature_geom`, `PowerSeries.not_hasZeroPCurvature_one`.

## References

* Alin Bostan, *An arithmetic characterization of some algebraic functions and a new proof of an
  algebraicity prediction by Golyshev*, arXiv:2408.13951 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Polynomial PowerSeries LaurentSeries
open HahnSeries

/-! ### 1. Formal primitive bridges and normalized fundamental solution -/

namespace PowerSeries

private lemma constantCoeff_rescale_eq {R : Type*} [CommSemiring R] (c : R) (f : R⟦X⟧) :
    constantCoeff (rescale c f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

/-- Rescaling the variable in `primitive f` produces `primitive (C c * rescale c f)`. -/
theorem rescale_primitive {R : Type*} [CommSemiring R] [Algebra ℚ R] (c : R) (f : R⟦X⟧) :
    rescale c (primitive f) = primitive (C c * rescale c f) :=
  eq_primitive_iff.mpr
    ⟨by rw [derivative_rescale, derivative_primitive],
      by rw [constantCoeff_rescale_eq, constantCoeff_primitive]⟩

/-- On `ℚ⟦X⟧`, the formal primitive of $\sum_{n \ge 0} a_{n + 1} X^n$ equals
`expDivisorLog a` ($\sum_{n \ge 1} a_n X^n / n$). -/
theorem primitive_mk_succ (a : ℕ → ℚ) :
    primitive (mk fun n ↦ a (n + 1)) = expDivisorLog a := by
  ext (_ | n) <;> simp [coeff_succ_primitive, div_eq_mul_inv, mul_comm]

/-- The normalized fundamental solution $y_f = \exp(\int_0^X f) \in 1 + X \mathbb{Q}\llbracket X
\rrbracket$ of the first-order homogeneous linear differential equation $y' = f y$. -/
noncomputable def odeFundSol (f : ℚ⟦X⟧) : ℚ⟦X⟧ := (exp ℚ).subst (primitive f)

/-- Unfolding lemma for `PowerSeries.odeFundSol`. -/
theorem odeFundSol_def (f : ℚ⟦X⟧) : odeFundSol f = (exp ℚ).subst (primitive f) := rfl

@[simp]
theorem constantCoeff_odeFundSol (f : ℚ⟦X⟧) : constantCoeff (odeFundSol f) = 1 := by
  rw [odeFundSol_def, constantCoeff_subst_exp (constantCoeff_primitive f)]

/-- The normalized fundamental solution `odeFundSol f` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_odeFundSol (f : ℚ⟦X⟧) : IsUnit (odeFundSol f) :=
  isUnit_iff_constantCoeff.mpr (by simp)

@[simp]
theorem logOf_odeFundSol (f : ℚ⟦X⟧) : logOf (odeFundSol f) = primitive f := by
  rw [odeFundSol_def, logOf_subst_exp (constantCoeff_primitive f)]

@[simp]
theorem logDeriv_odeFundSol (f : ℚ⟦X⟧) : logDeriv (odeFundSol f) = f := by
  rw [logDeriv_def, logOf_odeFundSol, derivative_primitive]

/-- The normalized fundamental solution satisfies $y_f' = f y_f$. -/
@[simp]
theorem derivative_odeFundSol (f : ℚ⟦X⟧) : d⁄dX (odeFundSol f) = f * odeFundSol f := by
  rw [← logDeriv_mul (odeFundSol f) (constantCoeff_odeFundSol f), logDeriv_odeFundSol]

@[simp]
theorem odeFundSol_zero : odeFundSol 0 = 1 := by
  rw [← logOf_inj (constantCoeff_odeFundSol 0) constantCoeff_one, logOf_odeFundSol,
    map_zero, logOf_one]

/-- Exponential addition law for normalized fundamental solutions: $y_{f + g} = y_f y_g$. -/
theorem odeFundSol_add (f g : ℚ⟦X⟧) : odeFundSol (f + g) = odeFundSol f * odeFundSol g := by
  rw [odeFundSol_def, odeFundSol_def, odeFundSol_def, map_add,
    subst_exp_add (HasSubst.of_constantCoeff_zero' (constantCoeff_primitive f))
      (HasSubst.of_constantCoeff_zero' (constantCoeff_primitive g))]

/-- Product of `odeFundSol f` and `odeFundSol (-f)` is `1`. -/
theorem odeFundSol_mul_neg (f : ℚ⟦X⟧) : odeFundSol f * odeFundSol (-f) = 1 := by
  rw [← odeFundSol_add, add_neg_cancel, odeFundSol_zero]

/-- Negating the coefficient $f$ inverts the normalized fundamental solution:
$y_{-f} = y_f^{-1}$. -/
theorem odeFundSol_neg (f : ℚ⟦X⟧) : odeFundSol (-f) = (odeFundSol f)⁻¹ := by
  apply (isUnit_odeFundSol f).mul_left_cancel
  rw [odeFundSol_mul_neg, PowerSeries.mul_inv_cancel (odeFundSol f) (by simp)]

/-- Rescaling the variable in `odeFundSol f` gives `odeFundSol (C c * rescale c f)`. -/
theorem rescale_odeFundSol (c : ℚ) (f : ℚ⟦X⟧) :
    rescale c (odeFundSol f) = odeFundSol (C c * rescale c f) := by
  set g : ℚ⟦X⟧ := C c * rescale c f
  have hmul : rescale c (odeFundSol f) * odeFundSol (-g) = 1 := by
    have : HasUniqueDiv ℚ := .of_module_rat ℚ
    refine derivative.ext ?_ (by
      rw [map_mul, constantCoeff_rescale_eq, constantCoeff_odeFundSol, constantCoeff_odeFundSol,
        mul_one, map_one])
    have hd1 : d⁄dX (rescale c (odeFundSol f)) = g * rescale c (odeFundSol f) := by
      rw [derivative_rescale, derivative_odeFundSol, map_mul]
      ext n; simp [g, coeff_C_mul, mul_assoc]
    rw [Derivation.leibniz, hd1, derivative_odeFundSol, derivative_one, smul_eq_mul, smul_eq_mul]
    ring
  calc
    rescale c (odeFundSol f)
        = rescale c (odeFundSol f) * (odeFundSol (-g) * odeFundSol g) := by
            rw [mul_comm (odeFundSol (-g)), odeFundSol_mul_neg, mul_one]
    _ = (rescale c (odeFundSol f) * odeFundSol (-g)) * odeFundSol g := (mul_assoc _ _ _).symm
    _ = odeFundSol g := by rw [hmul, one_mul]

/-- Sequence presentation of `odeFundSol`: for $f(X) = \sum_{n \ge 0} a_{n + 1} X^n$,
$y_f = \exp(\sum_{n \ge 1} a_n X^n / n)$. -/
theorem odeFundSol_mk_succ (a : ℕ → ℚ) :
    odeFundSol (mk fun n ↦ a (n + 1)) = (exp ℚ).subst (expDivisorLog a) := by
  rw [odeFundSol_def, primitive_mk_succ]

/-! ### 2. Solution space of $y' = f y$ and differential-domain Laurent pole bounds -/

/-- Over an additively torsion-free commutative ring, a formal power series with zero derivative
is constant. -/
theorem eq_C_of_derivative_eq_zero {R : Type*} [CommRing R] [IsAddTorsionFree R] {f : R⟦X⟧}
    (hf : d⁄dX f = 0) : f = C (constantCoeff f) := by
  have : HasUniqueDiv R := IsAddTorsionFree.hasUniqueDiv
  exact derivative.ext (by rw [hf, derivative_C]) (by simp)

/-- In `ℚ⟦X⟧`, the solutions of $y' = f y$ are precisely the $\mathbb{Q}$-scalar multiples of
`odeFundSol f`. -/
theorem derivative_eq_mul_iff (f y : ℚ⟦X⟧) :
    d⁄dX y = f * y ↔ ∃ c : ℚ, y = C c * odeFundSol f := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hd0 : d⁄dX (y * odeFundSol (-f)) = 0 := by
      rw [Derivation.leibniz, hy, derivative_odeFundSol, smul_eq_mul, smul_eq_mul]; ring
    have hw := eq_C_of_derivative_eq_zero hd0
    refine ⟨constantCoeff (y * odeFundSol (-f)), ?_⟩
    calc
      y = y * (odeFundSol (-f) * odeFundSol f) := by
            rw [mul_comm (odeFundSol (-f)), odeFundSol_mul_neg, mul_one]
      _ = C (constantCoeff (y * odeFundSol (-f))) * odeFundSol f := by rw [← mul_assoc, ← hw]
  · rintro ⟨c, rfl⟩
    rw [Derivation.leibniz, derivative_C, derivative_odeFundSol, smul_zero, add_zero, smul_eq_mul]
    ring

end PowerSeries

namespace LaurentSeries

/-- Over an additively torsion-free commutative ring, a formal Laurent series with zero derivative
is the image of a constant power series. -/
theorem eq_coe_C_of_derivative_eq_zero {R : Type*} [CommRing R] [IsAddTorsionFree R] {f : R⸨X⸩}
    (hf : derivative R f = 0) : f = ((PowerSeries.C (f.coeff 0) : R⟦X⟧) : R⸨X⸩) := by
  rw [PowerSeries.coe_C, C_apply]; exact derivative_eq_zero_iff_eq_single.mp hf

/-- In `ℚ⸨X⸩`, the Laurent-series solutions of $y' = f y$ (for $f \in \mathbb{Q}\llbracket X
\rrbracket$) are precisely the $\mathbb{Q}$-scalar multiples of `(odeFundSol f : ℚ⸨X⸩)`. -/
theorem derivative_eq_coe_mul_iff (f : ℚ⟦X⟧) (y : ℚ⸨X⸩) :
    derivative ℚ y = (f : ℚ⸨X⸩) * y ↔
      ∃ c : ℚ, y = algebraMap ℚ ℚ⸨X⸩ c * (PowerSeries.odeFundSol f : ℚ⸨X⸩) := by
  have halg : ∀ c : ℚ, algebraMap ℚ ℚ⸨X⸩ c = ((PowerSeries.C c : ℚ⟦X⟧) : ℚ⸨X⸩) := fun c ↦ by
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · set w : ℚ⸨X⸩ := y * (PowerSeries.odeFundSol (-f) : ℚ⸨X⸩)
    have hdw : derivative ℚ w = 0 := by
      dsimp only [w]
      rw [derivative_mul, hy, ← PowerSeries.coe_derivative, PowerSeries.derivative_odeFundSol,
        PowerSeries.coe_mul, PowerSeries.coe_neg]; ring
    have hw := eq_coe_C_of_derivative_eq_zero hdw
    have hinv : (PowerSeries.odeFundSol (-f) : ℚ⸨X⸩) * (PowerSeries.odeFundSol f : ℚ⸨X⸩) = 1 := by
      rw [← PowerSeries.coe_mul, mul_comm, PowerSeries.odeFundSol_mul_neg, PowerSeries.coe_one]
    refine ⟨w.coeff 0, ?_⟩
    rw [halg]
    calc
      y = y * ((PowerSeries.odeFundSol (-f) : ℚ⸨X⸩) * (PowerSeries.odeFundSol f : ℚ⸨X⸩)) := by
            rw [hinv, mul_one]
      _ = ((PowerSeries.C (w.coeff 0) : ℚ⟦X⟧) : ℚ⸨X⸩) * (PowerSeries.odeFundSol f : ℚ⸨X⸩) := by
            rw [← mul_assoc, ← hw]
  · rintro ⟨c, rfl⟩
    rw [halg, ← PowerSeries.coe_mul, ← PowerSeries.coe_derivative,
      (PowerSeries.derivative_eq_mul_iff f _).mpr ⟨c, rfl⟩, PowerSeries.coe_mul]

end LaurentSeries

namespace PowerSeries

/-- Four-way equivalence for algebraicity of solutions of $y' = f y$ ($f \in \mathbb{Q}\llbracket
X \rrbracket$):
1. `odeFundSol f` is algebraic over `ℚ[X]`;
2. every solution $y \in \mathbb{Q}\llbracket X \rrbracket$ of $y' = f y$ is algebraic over `ℚ[X]`;
3. every solution $y \in \mathbb{Q}\llbracket X \rrbracket$ of $y' = f y$ is algebraic over
   `RatFunc ℚ` inside `ℚ⸨X⸩`;
4. every Laurent solution $y \in \mathbb{Q}(\!(X)\!)$ of $y' = f y$ is algebraic over
   `RatFunc ℚ`. -/
theorem ode_solutions_isAlgebraic_tfae (f : ℚ⟦X⟧) :
    List.TFAE
      [ IsAlgebraic ℚ[X] (odeFundSol f),
        ∀ y : ℚ⟦X⟧, d⁄dX y = f * y → IsAlgebraic ℚ[X] y,
        ∀ y : ℚ⟦X⟧, d⁄dX y = f * y → IsAlgebraic (RatFunc ℚ) (y : ℚ⸨X⸩),
        ∀ y : ℚ⸨X⸩, LaurentSeries.derivative ℚ y = (f : ℚ⸨X⸩) * y →
          IsAlgebraic (RatFunc ℚ) y ] := by
  tfae_have 1 → 4 := by
    intro hf y hy
    obtain ⟨c, rfl⟩ := (LaurentSeries.derivative_eq_coe_mul_iff f y).mp hy
    have hc_ps : IsAlgebraic ℚ[X] (C c : ℚ⟦X⟧) := by
      rw [show (C c : ℚ⟦X⟧) = algebraMap ℚ[X] ℚ⟦X⟧ (Polynomial.C c) by
        rw [algebraMap_apply', Polynomial.coe_C, map_C, Algebra.algebraMap_self, RingHom.id_apply]]
      exact isAlgebraic_algebraMap (Polynomial.C c)
    have hc_ls : IsAlgebraic (RatFunc ℚ) (algebraMap ℚ ℚ⸨X⸩ c) := by
      rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq]
      exact isAlgebraic_coe_iff.mpr hc_ps
    exact hc_ls.mul (isAlgebraic_coe_iff.mpr hf)
  tfae_have 4 → 3 := fun h y hy ↦ h (y : ℚ⸨X⸩) (by rw [← coe_derivative, hy, coe_mul])
  tfae_have 3 → 2 := fun h y hy ↦ isAlgebraic_coe_iff.mp (h y hy)
  tfae_have 2 → 1 := fun h ↦ h (odeFundSol f) (derivative_odeFundSol f)
  tfae_finish

/-- All solutions $y \in \mathbb{Q}\llbracket X \rrbracket$ of $y' = f y$ are algebraic over
`ℚ[X]` if and only if `odeFundSol f` is algebraic over `ℚ[X]`. -/
theorem forall_ode_powerSeries_isAlgebraic_iff (f : ℚ⟦X⟧) :
    (∀ y : ℚ⟦X⟧, d⁄dX y = f * y → IsAlgebraic ℚ[X] y) ↔ IsAlgebraic ℚ[X] (odeFundSol f) :=
  (ode_solutions_isAlgebraic_tfae f).out 2 1

/-- All Laurent solutions $y \in \mathbb{Q}(\!(X)\!)$ of $y' = f y$ are algebraic over
`RatFunc ℚ` if and only if `odeFundSol f` is algebraic over `ℚ[X]`. -/
theorem forall_ode_laurentSeries_isAlgebraic_iff (f : ℚ⟦X⟧) :
    (∀ y : ℚ⸨X⸩, LaurentSeries.derivative ℚ y = (f : ℚ⸨X⸩) * y → IsAlgebraic (RatFunc ℚ) y) ↔
      IsAlgebraic ℚ[X] (odeFundSol f) :=
  (ode_solutions_isAlgebraic_tfae f).out 4 1

end PowerSeries

namespace LaurentSeries

section DifferentialExtension

variable {K L : Type*} [Field K] [CommRing L] [IsDomain L] [Algebra K⸨X⸩ L]

/-- Minimal-polynomial logarithmic-derivative extraction in a differential integral domain
extending $K(\!(X)\!)$: if a nonzero element $y \in L$ algebraic over $K(\!(X)\!)$ satisfies
$D y = f y$, then the constant term $c_0 \ne 0$ of its minimal polynomial of degree $d \ge 1$
satisfies $c_0' = d f c_0$ in $K(\!(X)\!)$. -/
theorem exists_derivative_eq_mul_of_isAlgebraic_ode {f : K⸨X⸩} {D : L →+ L}
    (hD_mul : ∀ u v : L, D (u * v) = D u * v + u * D v)
    (hD_ext : ∀ g : K⸨X⸩, D (algebraMap K⸨X⸩ L g) = algebraMap K⸨X⸩ L (derivative K g))
    {y : L} (hy0 : y ≠ 0) (hyD : D y = algebraMap K⸨X⸩ L f * y)
    (hy_alg : IsAlgebraic K⸨X⸩ y) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ c₀ : K⸨X⸩, c₀ ≠ 0 ∧ derivative K c₀ = (d : K⸨X⸩) * f * c₀ := by
  have hint : IsIntegral K⸨X⸩ y := isAlgebraic_iff_isIntegral.mp hy_alg
  set P : (K⸨X⸩)[X] := minpoly K⸨X⸩ y
  set d : ℕ := P.natDegree
  have hd1 : 1 ≤ d := minpoly.natDegree_pos hint
  have hmonic : P.Monic := minpoly.monic hint
  have hc0 : P.coeff 0 ≠ 0 := by
    intro hc0_eq
    obtain ⟨Q, hPQ⟩ := Polynomial.X_dvd_iff.mpr hc0_eq
    have hQ0 : Q ≠ 0 := fun h0 ↦ hmonic.ne_zero (by rw [hPQ, h0, mul_zero])
    have heval : Polynomial.aeval y Q = 0 := by
      have h0 : Polynomial.aeval y P = 0 := minpoly.aeval K⸨X⸩ y
      rw [hPQ, map_mul, Polynomial.aeval_X] at h0
      exact (mul_eq_zero.mp h0).resolve_left hy0
    have hle : d ≤ Q.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd K⸨X⸩ y heval) hQ0
    have hdeg : d = Q.natDegree + 1 := by
      dsimp only [d]
      rw [hPQ, Polynomial.natDegree_mul Polynomial.X_ne_zero hQ0, Polynomial.natDegree_X, add_comm]
    omega
  have hd1_zero : derivative K (1 : K⸨X⸩) = 0 := by
    rw [← PowerSeries.coe_one, ← PowerSeries.coe_derivative, PowerSeries.derivative_one,
      PowerSeries.coe_zero]
  have hD_one : D 1 = 0 := by
    have h1 := hD_ext 1
    rwa [map_one, hd1_zero, map_zero] at h1
  have hD_pow : ∀ k : ℕ, D (y ^ k) = (k : L) * algebraMap K⸨X⸩ L f * y ^ k := fun k ↦ by
    induction k with
    | zero => simp [hD_one]
    | succ k ih => rw [pow_succ, hD_mul, ih, hyD, Nat.cast_add, Nat.cast_one]; ring
  have hD_term : ∀ (c : K⸨X⸩) (k : ℕ),
      D (algebraMap K⸨X⸩ L c * y ^ k) =
        algebraMap K⸨X⸩ L (derivative K c + (k : K⸨X⸩) * f * c) * y ^ k := fun c k ↦ by
    rw [hD_mul, hD_ext, hD_pow, map_add, map_mul, map_mul, map_natCast]
    ring
  have hP_eval : ∑ k ∈ Finset.range (d + 1), algebraMap K⸨X⸩ L (P.coeff k) * y ^ k = 0 := by
    have h0 : Polynomial.aeval y P = 0 := minpoly.aeval K⸨X⸩ y
    conv_lhs at h0 => rw [Polynomial.as_sum_range' P (d + 1) (Nat.lt_succ_self d)]
    simpa only [map_sum, Polynomial.aeval_monomial] using h0
  have hDP_eval :
      ∑ k ∈ Finset.range (d + 1),
        algebraMap K⸨X⸩ L (derivative K (P.coeff k) + (k : K⸨X⸩) * f * P.coeff k) * y ^ k = 0 := by
    have h := congrArg D hP_eval
    rwa [map_sum, map_zero, Finset.sum_congr rfl fun k _ ↦ hD_term (P.coeff k) k] at h
  have hsub_eval :
      ∑ k ∈ Finset.range d,
        algebraMap K⸨X⸩ L (derivative K (P.coeff k) + ((k : K⸨X⸩) - (d : K⸨X⸩)) * f * P.coeff k) *
          y ^ k = 0 := by
    have hmul :
        ∑ k ∈ Finset.range (d + 1),
          algebraMap K⸨X⸩ L ((d : K⸨X⸩) * f * P.coeff k) * y ^ k = 0 := by
      have h := congrArg (fun z : L ↦ algebraMap K⸨X⸩ L ((d : K⸨X⸩) * f) * z) hP_eval
      rw [mul_zero, Finset.mul_sum] at h
      exact (Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, mul_assoc]).trans h
    have hdiff :
        ∑ k ∈ Finset.range (d + 1),
          algebraMap K⸨X⸩ L
            (derivative K (P.coeff k) + ((k : K⸨X⸩) - (d : K⸨X⸩)) * f * P.coeff k) * y ^ k = 0 := by
      have h := sub_eq_zero.mpr (hDP_eval.trans hmul.symm)
      rw [← Finset.sum_sub_distrib] at h
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h
      rw [← sub_mul, ← map_sub]
      congr 2
      ring
    rw [Finset.sum_range_succ, hmonic.coeff_natDegree, hd1_zero] at hdiff
    simpa using hdiff
  let R_poly : (K⸨X⸩)[X] :=
    ∑ k ∈ Finset.range d,
      Polynomial.monomial k (derivative K (P.coeff k) + ((k : K⸨X⸩) - (d : K⸨X⸩)) * f * P.coeff k)
  have hR_eval : Polynomial.aeval y R_poly = 0 := by
    simpa only [R_poly, map_sum, Polynomial.aeval_monomial] using hsub_eval
  have hR_zero : R_poly = 0 := by
    by_contra hR_ne
    have hdeg_le : R_poly.natDegree ≤ d - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      rw [Polynomial.finsetSum_coeff]
      exact Finset.sum_eq_zero fun k hk ↦ by
        rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff]
        intro hkm
        have := Finset.mem_range.mp hk
        omega
    have hdvd_le : d ≤ R_poly.natDegree :=
      Polynomial.natDegree_le_of_dvd (minpoly.dvd K⸨X⸩ y hR_eval) hR_ne
    omega
  have hc0_rel : derivative K (P.coeff 0) + ((0 : K⸨X⸩) - (d : K⸨X⸩)) * f * P.coeff 0 = 0 := by
    have hcoeff0 := congrArg (fun q : (K⸨X⸩)[X] ↦ q.coeff 0) hR_zero
    rw [Polynomial.finsetSum_coeff] at hcoeff0
    simpa only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range,
      Nat.pos_of_ne_zero (by omega : d ≠ 0), ↓reduceIte, Polynomial.coeff_zero,
      Nat.cast_zero] using hcoeff0
  exact ⟨d, hd1, P.coeff 0, hc0, by linear_combination hc0_rel⟩

private lemma simple_pole_of_derivative_eq_mul [CharZero K] {f c₀ : K⸨X⸩} {d : ℕ}
    (hd : 1 ≤ d) (hc₀ : c₀ ≠ 0) (heq : derivative K c₀ = (d : K⸨X⸩) * f * c₀) :
    (∀ n : ℤ, n < -1 → f.coeff n = 0) ∧
      (∃ g : K⟦X⟧, single 1 (1 : K) * f = (g : K⸨X⸩)) ∧
      f.coeff (-1) = (c₀.order : K) / (d : K) := by
  have hd_ne_K : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_cast : (d : K⸨X⸩) = HahnSeries.C (d : K) := map_natCast (HahnSeries.C : K →+* K⸨X⸩) d
  have hd_ne : (d : K⸨X⸩) ≠ 0 := by
    rw [hd_cast]
    exact (map_ne_zero_iff _ HahnSeries.C_injective).mpr hd_ne_K
  have hlog_eq : (d : K⸨X⸩) * f = derivative K c₀ * c₀⁻¹ := by
    calc
      (d : K⸨X⸩) * f = ((d : K⸨X⸩) * f * c₀) * c₀⁻¹ := (mul_inv_cancel_right₀ hc₀ _).symm
      _ = derivative K c₀ * c₀⁻¹ := by rw [heq]
  set φ : K⟦X⟧ := c₀.powerSeriesPart
  have hφ_unit : IsUnit φ := TauCeti.LaurentSeries.isUnit_powerSeriesPart hc₀
  have hφ0 : PowerSeries.constantCoeff φ ≠ 0 :=
    isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp hφ_unit)
  have hφ_ne : (φ : K⸨X⸩) ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr
      ((powerSeriesPart_eq_zero c₀).not.mpr hc₀)
  have hφ_inv : ((φ⁻¹ : K⟦X⟧) : K⸨X⸩) = (φ : K⸨X⸩)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← PowerSeries.coe_mul, φ.inv_mul_cancel hφ0, PowerSeries.coe_one]
  have hdecomp :
      derivative K c₀ * c₀⁻¹ =
        single (-1) (c₀.order : K) + ((d⁄dX φ * φ⁻¹ : K⟦X⟧) : K⸨X⸩) := by
    conv_lhs => rw [← single_order_mul_powerSeriesPart c₀]
    rw [derivative_single_mul, mul_inv, inv_single, add_mul]
    congr 1
    · rw [mul_mul_mul_comm, single_mul_single, mul_inv_cancel₀ hφ_ne,
        show c₀.order - 1 + -c₀.order = -1 by ring]
      simp
    · rw [mul_mul_mul_comm, single_mul_single, ← PowerSeries.coe_derivative,
        PowerSeries.coe_mul, hφ_inv]
      simp [φ]
  let g : K⟦X⟧ :=
    PowerSeries.C ((d : K)⁻¹) * (PowerSeries.C (c₀.order : K) + PowerSeries.X * (d⁄dX φ * φ⁻¹))
  have hXf : single 1 (1 : K) * f = (g : K⸨X⸩) := by
    apply mul_left_cancel₀ hd_ne
    have h1 : (d : K⸨X⸩) * (single 1 (1 : K) * f) =
        single 1 (1 : K) * (derivative K c₀ * c₀⁻¹) := by
      calc
        (d : K⸨X⸩) * (single 1 (1 : K) * f) = single 1 (1 : K) * ((d : K⸨X⸩) * f) := by ring
        _ = single 1 (1 : K) * (derivative K c₀ * c₀⁻¹) := by rw [hlog_eq]
    rw [h1, hdecomp, mul_add, single_mul_single]
    simp only [show (1 : ℤ) + -1 = 0 by ring, one_mul]
    have hX_coe : single 1 (1 : K) = ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) := PowerSeries.coe_X.symm
    have hC_ord : single 0 (c₀.order : K) = ((PowerSeries.C (c₀.order : K) : K⟦X⟧) : K⸨X⸩) := by
      rw [PowerSeries.coe_C, C_apply]
    have hC_d : (d : K⸨X⸩) = ((PowerSeries.C (d : K) : K⟦X⟧) : K⸨X⸩) := by
      rw [hd_cast, PowerSeries.coe_C]
    rw [hC_ord, hX_coe, ← PowerSeries.coe_mul, ← PowerSeries.coe_add, hC_d, ← PowerSeries.coe_mul]
    congr 1
    dsimp only [g]
    rw [← mul_assoc (PowerSeries.C (d : K)), ← map_mul, mul_inv_cancel₀ hd_ne_K, map_one, one_mul]
  refine ⟨fun n hn ↦ ?_, ⟨g, hXf⟩, ?_⟩
  · have hcoeff := congrArg (fun s : K⸨X⸩ ↦ s.coeff (n + 1)) hXf
    have hlt : n + 1 < 0 := by omega
    simpa [coeff_single_mul, PowerSeries.coeff_coe, hlt] using hcoeff
  · have hres := congrArg (fun s : K⸨X⸩ ↦ s.coeff (-1)) hlog_eq
    have hcoeff : (derivative K c₀ * c₀⁻¹).coeff (-1) = (c₀.order : K) := by
      rw [hdecomp, coeff_add, coeff_single_same, PowerSeries.coeff_coe]
      simp
    rw [hcoeff, hd_cast, C_mul_eq_smul, coeff_smul, smul_eq_mul] at hres
    exact eq_div_of_mul_eq hd_ne_K (by linear_combination hres)

/-- **Differential-extension pole bound.** Let $K$ be a field of characteristic zero,
$f \in K(\!(X)\!)$, and $(L, D)$ an integral domain extending $(K(\!(X)\!), \frac{d}{d X})$. If a
nonzero element $y \in L$ algebraic over $K(\!(X)\!)$ satisfies $D y = f y$, then:
1. there exist $d \ge 1$ and $c_0 \in K(\!(X)\!) \setminus \{0\}$ with $c_0' = d f c_0$;
2. $f$ has at most a simple pole at $X = 0$ ($\mathrm{coeff}_n(f) = 0$ for all $n < -1$);
3. $X f \in K\llbracket X \rrbracket$, and the residue $\mathrm{coeff}_{-1}(f) = m / d$ lies in the
   prime rational subfield of $K$. -/
theorem ode_simple_pole_of_isAlgebraic [CharZero K] {f : K⸨X⸩} {D : L →+ L}
    (hD_mul : ∀ u v : L, D (u * v) = D u * v + u * D v)
    (hD_ext : ∀ g : K⸨X⸩, D (algebraMap K⸨X⸩ L g) = algebraMap K⸨X⸩ L (derivative K g))
    {y : L} (hy0 : y ≠ 0) (hyD : D y = algebraMap K⸨X⸩ L f * y)
    (hy_alg : IsAlgebraic K⸨X⸩ y) :
    (∃ d : ℕ, 1 ≤ d ∧ ∃ c₀ : K⸨X⸩, c₀ ≠ 0 ∧ derivative K c₀ = (d : K⸨X⸩) * f * c₀) ∧
      (∀ n : ℤ, n < -1 → f.coeff n = 0) ∧
      (∃ g : K⟦X⟧, single 1 (1 : K) * f = (g : K⸨X⸩)) ∧
      (∃ m : ℤ, ∃ d : ℕ, 1 ≤ d ∧ f.coeff (-1) = (m : K) / (d : K)) := by
  obtain ⟨d, hd, c₀, hc₀, heq⟩ :=
    exists_derivative_eq_mul_of_isAlgebraic_ode hD_mul hD_ext hy0 hyD hy_alg
  obtain ⟨hvan, hps, hres⟩ := simple_pole_of_derivative_eq_mul hd hc₀ heq
  exact ⟨⟨d, hd, c₀, hc₀, heq⟩, hvan, hps, ⟨c₀.order, d, hd, hres⟩⟩

/-- Corollary of `ode_simple_pole_of_isAlgebraic` when $y \in L$ is algebraic over the rational
function field `RatFunc k` along a scalar tower `RatFunc k → K⸨X⸩ → L`. -/
theorem ode_simple_pole_of_isAlgebraic_ratFunc {k : Type*} [Field k] [CharZero K]
    [Algebra k K] [Algebra (RatFunc k) L] [IsScalarTower (RatFunc k) K⸨X⸩ L]
    {f : K⸨X⸩} {D : L →+ L}
    (hD_mul : ∀ u v : L, D (u * v) = D u * v + u * D v)
    (hD_ext : ∀ g : K⸨X⸩, D (algebraMap K⸨X⸩ L g) = algebraMap K⸨X⸩ L (derivative K g))
    {y : L} (hy0 : y ≠ 0) (hyD : D y = algebraMap K⸨X⸩ L f * y)
    (hy_alg : IsAlgebraic (RatFunc k) y) :
    (∃ d : ℕ, 1 ≤ d ∧ ∃ c₀ : K⸨X⸩, c₀ ≠ 0 ∧ derivative K c₀ = (d : K⸨X⸩) * f * c₀) ∧
      (∀ n : ℤ, n < -1 → f.coeff n = 0) ∧
      (∃ g : K⟦X⟧, single 1 (1 : K) * f = (g : K⸨X⸩)) ∧
      (∃ m : ℤ, ∃ d : ℕ, 1 ≤ d ∧ f.coeff (-1) = (m : K) / (d : K)) :=
  ode_simple_pole_of_isAlgebraic hD_mul hD_ext hy0 hyD (hy_alg.tower_top K⸨X⸩)

end DifferentialExtension
end LaurentSeries

namespace Rat

/-- If `x ∈ p ℤ_{(p)}`, then `p` divides `x.num.natAbs`. -/
theorem dvd_natAbs_num_of_memLocMultiple_self {p : ℕ} {x : ℚ} (hx : MemLocMultiple p p x) :
    p ∣ x.num.natAbs := by
  obtain ⟨z, hz, hxz⟩ := (memLocMultiple_def p p x).mp hx
  have hmul_q : (x.num : ℚ) * (z.den : ℚ) = (p : ℚ) * (z.num : ℚ) * (x.den : ℚ) := by
    calc (x.num : ℚ) * (z.den : ℚ)
        = ((p : ℚ) * z) * (x.den : ℚ) * (z.den : ℚ) := by rw [← hxz, Rat.mul_den_eq_num]
      _ = (p : ℚ) * (z * (z.den : ℚ)) * (x.den : ℚ) := by ring
      _ = (p : ℚ) * (z.num : ℚ) * (x.den : ℚ) := by rw [Rat.mul_den_eq_num]
  have hmul_z : x.num * (z.den : ℤ) = (p : ℤ) * (z.num * (x.den : ℤ)) := by
    have h1 : x.num * (z.den : ℤ) = (p : ℤ) * z.num * (x.den : ℤ) := by exact_mod_cast hmul_q
    linear_combination h1
  exact (mem_locSubring_iff.mp hz).symm.dvd_of_dvd_mul_right
    (by simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr ⟨z.num * (x.den : ℤ), hmul_z⟩)

end Rat

namespace LaurentSeries

/-- **Negative-index vanishing for Laurent Frobenius congruences.** If a $\mathbb{Z}$-indexed
rational sequence $a : \mathbb{Z} \to \mathbb{Q}$ has support bounded below and satisfies
$a_{n p} - a_n \in p \mathbb{Z}_{(p)}$ for every $n \ne 0$ and all sufficiently large primes $p$,
then $a_n = 0$ for all $n < 0$. -/
theorem coeff_neg_eq_zero_of_eventually_frobeniusCongruence {a : ℤ → ℚ}
    (hbdd : ∃ b : ℤ, ∀ n < b, a n = 0)
    (hcong : ∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p →
      ∀ n : ℤ, n ≠ 0 → Rat.MemLocMultiple p p (a (n * (p : ℤ)) - a n)) :
    ∀ n : ℤ, n < 0 → a n = 0 := by
  obtain ⟨b, hb⟩ := hbdd; obtain ⟨B, hB⟩ := hcong
  intro n hn; by_contra han
  obtain ⟨p, hMp, hp⟩ :=
    Nat.exists_infinite_primes (max B (max (b.natAbs + 2) ((a n).num.natAbs + 1)))
  have hBp : B ≤ p := (le_max_left _ _).trans hMp
  have hbp : b.natAbs + 2 ≤ p := ((le_max_left _ _).trans (le_max_right B _)).trans hMp
  have hnump : (a n).num.natAbs + 1 ≤ p := ((le_max_right _ _).trans (le_max_right B _)).trans hMp
  have hnp_lt : n * (p : ℤ) < b := by
    have h1 : n * (p : ℤ) ≤ -(p : ℤ) := by nlinarith
    have h2 : -(b.natAbs : ℤ) ≤ b := by rw [Int.natCast_natAbs]; exact neg_abs_le b
    omega
  have hmem := hB p hp hBp n hn.ne
  rw [hb (n * (p : ℤ)) hnp_lt, zero_sub] at hmem
  have hdvd := Rat.dvd_natAbs_num_of_memLocMultiple_self (by simpa using hmem.neg)
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr han)) hdvd
  omega

end LaurentSeries

/-! ### 3. Mod-$p$ reduction from $\mathbb{Z}_{(p)}$ and Jacobson's $p$-curvature formula -/

namespace Rat

private lemma num_add_mul_den (x y : ℚ) :
    (x + y).num * (x.den : ℤ) * (y.den : ℤ) =
      (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)) * ((x + y).den : ℤ) := by
  exact_mod_cast (calc
    ((x + y).num : ℚ) * (x.den : ℚ) * (y.den : ℚ)
        = ((x + y) * ((x + y).den : ℚ)) * (x.den : ℚ) * (y.den : ℚ) := by rw [Rat.mul_den_eq_num]
    _ = ((x * (x.den : ℚ)) * (y.den : ℚ) + (y * (y.den : ℚ)) * (x.den : ℚ)) *
          ((x + y).den : ℚ) := by ring
    _ = ((x.num : ℚ) * (y.den : ℚ) + (y.num : ℚ) * (x.den : ℚ)) * ((x + y).den : ℚ) := by
          rw [Rat.mul_den_eq_num, Rat.mul_den_eq_num])

private lemma num_mul_mul_den (x y : ℚ) :
    (x * y).num * (x.den : ℤ) * (y.den : ℤ) = x.num * y.num * ((x * y).den : ℤ) := by
  exact_mod_cast (calc
    ((x * y).num : ℚ) * (x.den : ℚ) * (y.den : ℚ)
        = ((x * y) * ((x * y).den : ℚ)) * (x.den : ℚ) * (y.den : ℚ) := by rw [Rat.mul_den_eq_num]
    _ = (x * (x.den : ℚ)) * (y * (y.den : ℚ)) * ((x * y).den : ℚ) := by ring
    _ = (x.num : ℚ) * (y.num : ℚ) * ((x * y).den : ℚ) := by
          rw [Rat.mul_den_eq_num, Rat.mul_den_eq_num])

/-- Canonical residue ring homomorphism $\mathbb{Z}_{(p)} \to \mathbb{Z} / p \mathbb{Z}$ sending
$x = \mathrm{num}(x) / \mathrm{den}(x) \in \mathbb{Z}_{(p)}$ (with $\gcd(\mathrm{den}(x), p) = 1$)
to $\overline{\mathrm{num}(x)} \cdot \overline{\mathrm{den}(x)}^{-1} \in
\mathbb{Z} / p \mathbb{Z}$. -/
def locSubringToZMod (p : ℕ) : locSubring p →+* ZMod p where
  toFun x := (x.val.num : ZMod p) * ↑(ZMod.unitOfCoprime x.val.den
      (mem_locSubring_iff.mp x.property))⁻¹
  map_one' := by
    have hnum1 : ((1 : locSubring p).val.num : ZMod p) = 1 := by
      rw [Subring.coe_one, Rat.num_one, Int.cast_one]
    have hden1 : ((1 : locSubring p).val.den : ZMod p) = 1 := by
      rw [Subring.coe_one, Rat.den_one, Nat.cast_one]
    have hu1 : (↑(ZMod.unitOfCoprime (1 : locSubring p).val.den
        (mem_locSubring_iff.mp (1 : locSubring p).property))⁻¹ : ZMod p) = 1 := by
      have h := (ZMod.unitOfCoprime (1 : locSubring p).val.den
        (mem_locSubring_iff.mp (1 : locSubring p).property)).inv_mul
      rwa [ZMod.coe_unitOfCoprime, hden1, mul_one] at h
    rw [hnum1, hu1, mul_one]
  map_zero' := by
    have hnum0 : ((0 : locSubring p).val.num : ZMod p) = 0 := by
      rw [Subring.coe_zero, Rat.num_zero, Int.cast_zero]
    rw [hnum0, zero_mul]
  map_add' x y := by
    set ux := ZMod.unitOfCoprime x.val.den (mem_locSubring_iff.mp x.property)
    set uy := ZMod.unitOfCoprime y.val.den (mem_locSubring_iff.mp y.property)
    set uxy := ZMod.unitOfCoprime (x + y).val.den (mem_locSubring_iff.mp (x + y).property)
    have hsum_m := congrArg (Int.castRingHom (ZMod p)) (num_add_mul_den x.val y.val)
    simp only [map_mul, map_add, eq_intCast, Int.cast_natCast] at hsum_m
    apply (uxy * ux * uy).isUnit.mul_right_cancel
    simp only [Units.val_mul]
    calc
      ((x + y).val.num : ZMod p) * ↑uxy⁻¹ * (↑uxy * ↑ux * ↑uy)
          = ((x + y).val.num : ZMod p) * (↑uxy⁻¹ * ↑uxy) * ↑ux * ↑uy := by ring
      _ = ((x + y).val.num : ZMod p) * (x.val.den : ZMod p) * (y.val.den : ZMod p) := by
            rw [uxy.inv_mul, mul_one]; rfl
      _ = ((x.val.num : ZMod p) * (y.val.den : ZMod p) +
            (y.val.num : ZMod p) * (x.val.den : ZMod p)) * ((x + y).val.den : ZMod p) := hsum_m
      _ = ((x.val.num : ZMod p) * (↑ux⁻¹ * ↑ux) * ↑uy +
            (y.val.num : ZMod p) * (↑uy⁻¹ * ↑uy) * ↑ux) * ↑uxy := by
            rw [ux.inv_mul, uy.inv_mul, mul_one, mul_one]; rfl
      _ = ((x.val.num : ZMod p) * ↑ux⁻¹ + (y.val.num : ZMod p) * ↑uy⁻¹) *
            (↑uxy * ↑ux * ↑uy) := by ring
  map_mul' x y := by
    set ux := ZMod.unitOfCoprime x.val.den (mem_locSubring_iff.mp x.property)
    set uy := ZMod.unitOfCoprime y.val.den (mem_locSubring_iff.mp y.property)
    set uxy := ZMod.unitOfCoprime (x * y).val.den (mem_locSubring_iff.mp (x * y).property)
    have hmul_m := congrArg (Int.castRingHom (ZMod p)) (num_mul_mul_den x.val y.val)
    simp only [map_mul, eq_intCast, Int.cast_natCast] at hmul_m
    apply (uxy * ux * uy).isUnit.mul_right_cancel
    simp only [Units.val_mul]
    calc
      ((x * y).val.num : ZMod p) * ↑uxy⁻¹ * (↑uxy * ↑ux * ↑uy)
          = ((x * y).val.num : ZMod p) * (↑uxy⁻¹ * ↑uxy) * ↑ux * ↑uy := by ring
      _ = ((x * y).val.num : ZMod p) * (x.val.den : ZMod p) * (y.val.den : ZMod p) := by
            rw [uxy.inv_mul, mul_one]; rfl
      _ = (x.val.num : ZMod p) * (y.val.num : ZMod p) * ((x * y).val.den : ZMod p) := hmul_m
      _ = (x.val.num : ZMod p) * (↑ux⁻¹ * ↑ux) *
            ((y.val.num : ZMod p) * (↑uy⁻¹ * ↑uy)) * ↑uxy := by
            rw [ux.inv_mul, uy.inv_mul, mul_one, mul_one]; rfl
      _ = ((x.val.num : ZMod p) * ↑ux⁻¹) * ((y.val.num : ZMod p) * ↑uy⁻¹) *
            (↑uxy * ↑ux * ↑uy) := by ring

/-- Unfolding lemma for `Rat.locSubringToZMod`. -/
theorem locSubringToZMod_def (p : ℕ) (x : locSubring p) :
    locSubringToZMod p x =
      (x.val.num : ZMod p) * ↑(ZMod.unitOfCoprime x.val.den
          (mem_locSubring_iff.mp x.property))⁻¹ := rfl

@[simp]
theorem locSubringToZMod_intCast {p : ℕ} (z : ℤ)
    (hz : (z : ℚ) ∈ locSubring p := intCast_mem (locSubring p) z) :
    locSubringToZMod p ⟨(z : ℚ), hz⟩ = z := by
  change locSubringToZMod p (z : locSubring p) = z; exact map_intCast _ z

@[simp]
theorem locSubringToZMod_natCast {p : ℕ} (n : ℕ)
    (hn : (n : ℚ) ∈ locSubring p := natCast_mem (locSubring p) n) :
    locSubringToZMod p ⟨(n : ℚ), hn⟩ = n := by
  change locSubringToZMod p (n : locSubring p) = n; exact map_natCast _ n

/-- The kernel of `Rat.locSubringToZMod p` is precisely $p \mathbb{Z}_{(p)}$. -/
@[simp]
theorem locSubringToZMod_eq_zero_iff {p : ℕ} (x : locSubring p) :
    locSubringToZMod p x = 0 ↔ MemLocMultiple p p x.val := by
  rw [locSubringToZMod_def,
    (ZMod.unitOfCoprime x.val.den (mem_locSubring_iff.mp x.property))⁻¹.isUnit.mul_left_eq_zero,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨(q : ℚ) / (x.val.den : ℚ),
      div_natCast_mem_locSubring (intCast_mem (locSubring p) q)
          (mem_locSubring_iff.mp x.property), ?_⟩,
    fun hx ↦ Int.ofNat_dvd_left.mpr (dvd_natAbs_num_of_memLocMultiple_self hx)⟩
  conv_lhs => rw [← x.val.num_div_den]
  rw [hq, Int.cast_mul, Int.cast_natCast, mul_div_assoc]

end Rat

namespace PowerSeries

private lemma iterate_derivative_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (g : R⟦X⟧) (m : ℕ) :
    (d⁄dX)^[m] (map φ g) = map φ ((d⁄dX)^[m] g) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, derivative_map, Function.iterate_succ_apply']

/-- For $p \in \mathbb{N}$ and $f \in \mathbb{Q}\llbracket X \rrbracket$, the differential equation
$y' = f y$ has *zero $p$-curvature* if $f \in \mathbb{Z}_{(p)}\llbracket X \rrbracket$ and
$f^{(p - 1)} + f^p \in p \mathbb{Z}_{(p)}\llbracket X \rrbracket$. -/
def HasZeroPCurvature (p : ℕ) (f : ℚ⟦X⟧) : Prop :=
  (∀ n : ℕ, coeff n f ∈ Rat.locSubring p) ∧
    ∀ n : ℕ, Rat.MemLocMultiple p p (coeff n ((d⁄dX)^[p - 1] f + f ^ p))

theorem hasZeroPCurvature_def (p : ℕ) (f : ℚ⟦X⟧) :
    HasZeroPCurvature p f =
      ((∀ n : ℕ, coeff n f ∈ Rat.locSubring p) ∧
        ∀ n : ℕ, Rat.MemLocMultiple p p (coeff n ((d⁄dX)^[p - 1] f + f ^ p))) := rfl

@[simp, grind =]
theorem hasZeroPCurvature_iff {p : ℕ} {f : ℚ⟦X⟧} :
    HasZeroPCurvature p f ↔
      (∀ n : ℕ, coeff n f ∈ Rat.locSubring p) ∧
        ∀ n : ℕ, Rat.MemLocMultiple p p (coeff n ((d⁄dX)^[p - 1] f + f ^ p)) := Iff.rfl

/-- For $f \in \mathbb{Z}_{(p)}\llbracket X \rrbracket$ with reduction
$\bar{f} \in (\mathbb{Z} / p \mathbb{Z})\llbracket X \rrbracket$ under `Rat.locSubringToZMod p`,
`HasZeroPCurvature p f` holds if and only if $\bar{f}^{(p - 1)} + \bar{f}^p = 0$. -/
theorem hasZeroPCurvature_iff_map_locSubringToZMod {p : ℕ} {f : ℚ⟦X⟧}
    (hf : ∀ n : ℕ, coeff n f ∈ Rat.locSubring p) :
    HasZeroPCurvature p f ↔
      (d⁄dX)^[p - 1] (map (Rat.locSubringToZMod p) (mk fun n ↦ ⟨coeff n f, hf n⟩)) +
        (map (Rat.locSubringToZMod p) (mk fun n ↦ ⟨coeff n f, hf n⟩)) ^ p = 0 := by
  set f_loc : (Rat.locSubring p)⟦X⟧ := mk fun n ↦ ⟨coeff n f, hf n⟩
  have hsub : map (Rat.locSubring p).subtype f_loc = f := by ext n; simp [f_loc]
  have hval : ∀ n : ℕ,
      (coeff n ((d⁄dX)^[p - 1] f_loc + f_loc ^ p)).val = coeff n ((d⁄dX)^[p - 1] f + f ^ p) :=
    fun n ↦ by rw [← hsub, iterate_derivative_map, ← map_pow, ← map_add, coeff_map]; rfl
  rw [hasZeroPCurvature_iff, and_iff_right hf, iterate_derivative_map, ← map_pow, ← map_add,
    PowerSeries.ext_iff]
  exact forall_congr' fun n ↦ by rw [map_zero, coeff_map, Rat.locSubringToZMod_eq_zero_iff, hval]

/-- Over $(\mathbb{Z} / p \mathbb{Z})\llbracket X \rrbracket$ for prime $p$, differentiating $p - 1$
times extracts the $(n + 1) p - 1$ coefficients negated and expanded by $X \mapsto X^p$:
$g^{(p - 1)}(X) = - \sum_{n = 0}^\infty [X^{(n + 1) p - 1}] g \cdot X^{n p}$. -/
theorem derivative_iterate_sub_one_zmod (p : ℕ) [hp : Fact p.Prime] (g : (ZMod p)⟦X⟧) :
    (d⁄dX)^[p - 1] g = - expand p hp.out.ne_zero (mk fun n ↦ coeff ((n + 1) * p - 1) g) := by
  have hp_pos : 0 < p := hp.out.pos
  ext k; rw [coeff_iterate_derivative, map_neg, coeff_expand]
  split_ifs with hdvd
  · rcases hdvd with ⟨n, rfl⟩
    have hasc : (((p * n + 1).ascFactorial (p - 1) : ℕ) : ZMod p) = -1 := by
      rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
      have hcongr : ∏ i ∈ Finset.range (p - 1), ((p * n + 1 + i : ℕ) : ZMod p) =
          ∏ i ∈ Finset.range (p - 1), ((1 + i : ℕ) : ZMod p) :=
        Finset.prod_congr rfl fun i _ ↦ by push_cast; simp
      rw [hcongr, ← Nat.cast_prod, ← Nat.ascFactorial_eq_prod_range, Nat.one_ascFactorial,
        ZMod.wilsons_lemma]
    have hidx : p * n + (p - 1) = (n + 1) * p - 1 := by
      have : (n + 1) * p = p * n + p := by ring
      omega
    rw [hasc, Nat.mul_div_cancel_left n hp_pos, coeff_mk, hidx, neg_one_mul]
  · have hasc0 : (((k + 1).ascFactorial (p - 1) : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, hp.out.dvd_ascFactorial_iff]
      have hr_pos : 1 ≤ k % p := Nat.pos_of_ne_zero fun hr0 ↦ hdvd (Nat.dvd_of_mod_eq_zero hr0)
      have hr_lt : k % p < p := Nat.mod_lt k hp_pos
      refine ⟨p - 1 - k % p, by omega, k / p + 1, ?_⟩
      have hdiv := Nat.div_add_mod k p
      have : p * (k / p + 1) = p * (k / p) + p := by ring
      omega
    rw [hasc0, zero_mul, neg_zero]

/-- **Jacobson's mod-$p$ $p$-curvature formula** on $(\mathbb{Z} / p \mathbb{Z})\llbracket X
\rrbracket$: for prime $p$ and $g \in (\mathbb{Z} / p \mathbb{Z})\llbracket X \rrbracket$,
$g^{(p - 1)}(X) + g(X)^p = \sum_{n = 0}^\infty ([X^n] g - [X^{(n + 1) p - 1}] g) X^{n p}$. -/
theorem jacobson_pCurvature_zmod (p : ℕ) [hp : Fact p.Prime] (g : (ZMod p)⟦X⟧) :
    (d⁄dX)^[p - 1] g + g ^ p =
      expand p hp.out.ne_zero (mk fun n ↦ coeff n g - coeff ((n + 1) * p - 1) g) := by
  have hexp : g ^ p = expand p hp.out.ne_zero (mk fun n ↦ coeff n g) := by
    have hfc := FiniteField.PowerSeries.expand_card (K := ZMod p) g
    have hg_mk : g = mk fun n ↦ coeff n g := by ext n; simp
    conv_rhs => rw [← hg_mk]
    simpa [ZMod.card p] using hfc.symm
  rw [derivative_iterate_sub_one_zmod, hexp, neg_add_eq_sub, ← map_sub]
  rfl

/-- Over $(\mathbb{Z} / p \mathbb{Z})\llbracket X \rrbracket$ for prime $p$,
$g^{(p - 1)} + g^p = 0$ holds if and only if $[X^{(n + 1) p - 1}] g = [X^n] g$ for all $n \in
\mathbb{N}$. -/
theorem derivative_iterate_sub_one_add_pow_eq_zero_iff_zmod (p : ℕ) [hp : Fact p.Prime]
    (g : (ZMod p)⟦X⟧) :
    (d⁄dX)^[p - 1] g + g ^ p = 0 ↔ ∀ n : ℕ, coeff ((n + 1) * p - 1) g = coeff n g := by
  rw [jacobson_pCurvature_zmod]
  constructor
  · intro h0 n
    have hn := congrArg (coeff (p * n)) h0
    rw [coeff_expand_mul, coeff_mk, map_zero, sub_eq_zero, eq_comm] at hn
    exact hn
  · intro h
    have hmk : (mk fun n ↦ coeff n g - coeff ((n + 1) * p - 1) g) = 0 := by
      ext n
      rw [coeff_mk, map_zero, sub_eq_zero, h n]
    rw [hmk, map_zero]

/-- **Jacobson characterization of zero $p$-curvature over $\mathbb{Z}_{(p)}$.** For a prime $p$ and
$f \in \mathbb{Q}\llbracket X \rrbracket$, $y' = f y$ has zero $p$-curvature if and only if
$f \in \mathbb{Z}_{(p)}\llbracket X \rrbracket$ and the shifted coefficient sequence
$a_n = [X^{n - 1}] f$ ($n \ge 1$) satisfies `Rat.FrobeniusCongruence p`. -/
theorem hasZeroPCurvature_iff_frobeniusCongruence {p : ℕ} (hp : p.Prime) (f : ℚ⟦X⟧) :
    HasZeroPCurvature p f ↔
      (∀ n : ℕ, coeff n f ∈ Rat.locSubring p) ∧
        Rat.FrobeniusCongruence p (fun n ↦ if n = 0 then 0 else coeff (n - 1) f) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hf : ∀ n : ℕ, coeff n f ∈ Rat.locSubring p
  · rw [hasZeroPCurvature_iff_map_locSubringToZMod hf,
      derivative_iterate_sub_one_add_pow_eq_zero_iff_zmod, and_iff_right hf,
      Rat.frobeniusCongruence_def]
    set f_loc : (Rat.locSubring p)⟦X⟧ := mk fun n ↦ ⟨coeff n f, hf n⟩
    have hstep : ∀ m : ℕ,
        (coeff ((m + 1) * p - 1) (map (Rat.locSubringToZMod p) f_loc) =
          coeff m (map (Rat.locSubringToZMod p) f_loc)) ↔
          Rat.MemLocMultiple p p (coeff ((m + 1) * p - 1) f - coeff m f) := fun m ↦ by
      rw [coeff_map, coeff_map, ← sub_eq_zero, ← map_sub, Rat.locSubringToZMod_eq_zero_iff]
      simp [f_loc]
    simp_rw [hstep]
    refine ⟨fun h n hn ↦ ?_, fun h m ↦ ?_⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
      have hmp : (m + 1) * p ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero m) hp.ne_zero
      simpa [hmp] using h m
    · have hmp : (m + 1) * p ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero m) hp.ne_zero
      simpa [hmp] using h (Nat.succ_pos m)
  · exact iff_of_false (fun h ↦ hf h.1) (fun h ↦ hf h.1)

/-- Sequence-form specialization of `hasZeroPCurvature_iff_frobeniusCongruence` for
$f(X) = \sum_{n \ge 1} a_n X^{n - 1}$. -/
theorem hasZeroPCurvature_mk_succ_iff {p : ℕ} (hp : p.Prime) (a : ℕ → ℚ) :
    HasZeroPCurvature p (mk fun n ↦ a (n + 1)) ↔
      (∀ ⦃n : ℕ⦄, 1 ≤ n → a n ∈ Rat.locSubring p) ∧ Rat.FrobeniusCongruence p a := by
  rw [hasZeroPCurvature_iff_frobeniusCongruence hp, Rat.frobeniusCongruence_def,
    Rat.frobeniusCongruence_def]
  refine and_congr ?_ (forall_congr' fun n ↦ imp_congr_right fun hn ↦ ?_)
  · refine ⟨fun h n hn ↦ ?_, fun h m ↦ by simpa using h (Nat.succ_pos m)⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    simpa using h m
  · have hn0 : n ≠ 0 := by omega
    have hnp0 : n * p ≠ 0 := Nat.mul_ne_zero hn0 hp.ne_zero
    simp [hn0, hnp0, show n * p - 1 + 1 = n * p by omega, show n - 1 + 1 = n by omega]

/-- Integer-sequence specialization of `hasZeroPCurvature_mk_succ_iff`: for
$z : \mathbb{N} \to \mathbb{Z}$ and prime $p$, $f(X) = \sum_{n \ge 1} z_n X^{n - 1}$ has zero
$p$-curvature if and only if $p \mid (z_{n p} - z_n)$ in $\mathbb{Z}$ for all $n \ge 1$. -/
theorem hasZeroPCurvature_mk_intCast_succ_iff {p : ℕ} (hp : p.Prime) (z : ℕ → ℤ) :
    HasZeroPCurvature p (mk fun n ↦ (z (n + 1) : ℚ)) ↔
      ∀ ⦃n : ℕ⦄, 1 ≤ n → (p : ℤ) ∣ z (n * p) - z n := by
  rw [hasZeroPCurvature_mk_succ_iff hp (fun n ↦ (z n : ℚ)),
    and_iff_right (fun _ _ ↦ intCast_mem (Rat.locSubring p) _),
    Rat.frobeniusCongruence_intCast_iff]

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive witness: for every prime $p$, the geometric series $\sum_{n \ge 0} X^n = (1 - X)^{-1}
\in \mathbb{Q}\llbracket X \rrbracket$ has zero $p$-curvature (corresponding to the algebraic
solution $y_f = (1 - X)^{-1}$). -/
theorem hasZeroPCurvature_geom {p : ℕ} (hp : p.Prime) :
    HasZeroPCurvature p (mk fun _ ↦ (1 : ℚ)) :=
  (hasZeroPCurvature_mk_succ_iff hp (fun _ ↦ (1 : ℚ))).mpr
    ⟨fun _ _ ↦ (Rat.locSubring p).one_mem, (Rat.gaussCongruence_const p 1).frobeniusCongruence⟩

/-- Negative witness: for every prime $p$, the constant series $1 \in \mathbb{Q}\llbracket X
\rrbracket$ does *not* have zero $p$-curvature (corresponding to the transcendental solution
$y_1 = \exp(X)$ of $y' = y$). -/
theorem not_hasZeroPCurvature_one {p : ℕ} (hp : p.Prime) :
    ¬ HasZeroPCurvature p (1 : ℚ⟦X⟧) := by
  have hone : (1 : ℚ⟦X⟧) = mk fun n ↦ (((if n + 1 = 1 then (1 : ℤ) else 0) : ℤ) : ℚ) := by
    ext (_ | n) <;> simp
  rw [hone, hasZeroPCurvature_mk_intCast_succ_iff hp (fun m ↦ if m = 1 then 1 else 0)]
  intro h
  have h1 := h (le_refl 1)
  have hp2 := hp.two_le
  have hp_ne : 1 * p ≠ 1 := by omega
  simp only [hp_ne, ↓reduceIte, zero_sub, dvd_neg] at h1
  have hp_le : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one h1
  omega

end PowerSeries
