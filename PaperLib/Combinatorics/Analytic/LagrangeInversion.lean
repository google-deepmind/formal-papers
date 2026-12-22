module

public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Exp

import TauCeti.RingTheory.LaurentSeries.Substitution.Basic
import TauCeti.RingTheory.PowerSeries.Subst.Inv

/-!
# Division-Free Lagrange–Bürmann Inversion, Fuss–Catalan Series, and Cayley Tree Enumeration

This module establishes the division-free Lagrange–Bürmann inversion formula
$(n + 1) [X^{n+1}] g(T_\phi(X)) = [X^n]\bigl(g'(X) \phi(X)^{n+1}\bigr)$ over arbitrary
commutative rings via order-$1$ Laurent residue invariance over fields and universal polynomial
specialization through `FractionRing`, together with Raney's $m$-Fuss–Catalan functional equation
and Cayley's rooted labeled tree and $k$-forest enumeration formulas.

## Main declarations

- `PowerSeries.lagrangeParam`, `PowerSeries.lagrangeSeries`, `PowerSeries.eq_lagrangeSeries_iff`,
  `PowerSeries.existsUnique_eq_X_mul_subst`: Lagrange parameter, solution series, and implicit
  functional equation uniqueness.
- `PowerSeries.nsmul_coeff_succ_subst_lagrangeSeries`,
  `PowerSeries.nsmul_coeff_succ_lagrangeSeries`, `PowerSeries.nsmul_coeff_succ_lagrangeSeries_pow`,
  `PowerSeries.nsmul_coeff_succ_subst_substInvOfIsUnit`,
  `PowerSeries.coeff_succ_subst_lagrangeSeries`, `PowerSeries.coeff_succ_lagrangeSeries`,
  `PowerSeries.coeff_succ_lagrangeSeries_pow`: division-free and $\mathbb{Q}$-algebra
  Lagrange–Bürmann inversion.
- `Nat.raneyCatalan`, `PowerSeries.raneyCatalanSeries`,
  `PowerSeries.raneyCatalanSeries_eq_one_add_X_mul_pow`,
  `PowerSeries.eq_map_raneyCatalanSeries_iff`:
  Raney Fuss–Catalan numbers and Raney's $m$-ary tree equation.
- `PowerSeries.rootedTreeSeries`, `PowerSeries.coeff_succ_rootedTreeSeries`,
  `PowerSeries.coeff_rootedTreeSeries_of_pos`, `PowerSeries.coeff_add_rootedTreeSeries_pow`:
  Cayley's rooted labeled tree series and exact tree/forest coefficients.

## References

* Christian Krattenthaler, Thomas W. Müller, *A method for determining the mod-$p^k$ behaviour
  of recursive sequences*, arXiv:1508.02580 (2015) (source licensed under CC BY 4.0).
-/

public section

open scoped LaurentSeries PowerSeries

namespace PowerSeries

/-! ### Formal Lagrange parameter and implicit tree equation -/

section LagrangeParam

variable {R : Type*} [CommRing R]

/-- The formal Lagrange parameter $P_\phi(X) := X \cdot \phi(X)^{-1} \in R\llbracket X
\rrbracket$ associated to a formal power series $\phi \in R\llbracket X \rrbracket$ with unit
constant coefficient $\phi(0) \in R^\times$. -/
noncomputable def lagrangeParam (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) : R⟦X⟧ :=
  (X : R⟦X⟧) * ↑((isUnit_iff_constantCoeff.2 hφ).unit⁻¹)

/-- Explicit unfolding formula for `PowerSeries.lagrangeParam`. -/
theorem lagrangeParam_def (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    lagrangeParam φ hφ = (X : R⟦X⟧) * ↑((isUnit_iff_constantCoeff.2 hφ).unit⁻¹) := by rfl

/-- The constant coefficient of `PowerSeries.lagrangeParam φ hφ` is `0`. -/
@[simp, grind =]
theorem constantCoeff_lagrangeParam (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    constantCoeff (lagrangeParam φ hφ) = 0 := by simp [lagrangeParam]

/-- Multiplying the Lagrange parameter $P_\phi(X) = X \phi(X)^{-1}$ on the right by $\phi(X)$
recovers $X$. -/
theorem lagrangeParam_mul_self (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    lagrangeParam φ hφ * φ = X := by
  let U : R⟦X⟧ˣ := (isUnit_iff_constantCoeff.2 hφ).unit
  have hU : (U : R⟦X⟧) = φ := IsUnit.unit_spec (isUnit_iff_constantCoeff.2 hφ)
  calc
    lagrangeParam φ hφ * φ = (X : R⟦X⟧) * (↑(U⁻¹) * (U : R⟦X⟧)) := by
      rw [lagrangeParam_def, mul_assoc, hU]
    _ = X := by rw [U.inv_mul, mul_one]

/-- The linear coefficient $[X^1] P_\phi(X)$ of `PowerSeries.lagrangeParam φ hφ` equals
$\phi(0)^{-1}$. -/
@[simp]
theorem coeff_one_lagrangeParam (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    coeff 1 (lagrangeParam φ hφ) = ↑(hφ.unit⁻¹) := by
  have hmul : coeff 1 (lagrangeParam φ hφ * φ) = coeff 1 (X : R⟦X⟧) :=
    congrArg (coeff 1) (lagrangeParam_mul_self φ hφ)
  have h1 : (hφ.unit : R) * coeff 1 (lagrangeParam φ hφ) = 1 := by
    rw [lagrangeParam_def, mul_assoc, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply,
      map_mul, coeff_one_X] at hmul
    rw [IsUnit.unit_spec, mul_comm, lagrangeParam_def, coeff_succ_X_mul 0,
      coeff_zero_eq_constantCoeff_apply]
    exact hmul
  exact Units.eq_inv_of_mul_eq_one_left h1

/-- The linear coefficient $[X^1] P_\phi(X) = \phi(0)^{-1}$ of the Lagrange parameter is a unit
of $R$. -/
theorem isUnit_coeff_one_lagrangeParam (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    IsUnit (coeff 1 (lagrangeParam φ hφ)) := by
  rw [coeff_one_lagrangeParam]; exact Units.isUnit _

/-- Applying a ring homomorphism to coefficients commutes with `PowerSeries.lagrangeParam`. -/
@[simp]
theorem map_lagrangeParam {S : Type*} [CommRing S] (f : R →+* S) (φ : R⟦X⟧)
    (hφ : IsUnit (constantCoeff φ)) :
    (lagrangeParam φ hφ).map f =
      lagrangeParam (φ.map f)
        (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
              coeff_zero_eq_constantCoeff_apply]; exact hφ.map f) := by
  have hφS : IsUnit (constantCoeff (φ.map f)) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
    exact hφ.map f
  refine (isUnit_iff_constantCoeff.2 hφS).mul_right_cancel ?_
  rw [← map_mul, lagrangeParam_mul_self, map_X, lagrangeParam_mul_self]

/-- The formal Lagrange solution series $T_\phi(X) := P_\phi^{\langle -1 \rangle}(X) \in
R\llbracket X \rrbracket$ associated to $\phi \in R\llbracket X \rrbracket$ with unit constant
coefficient $\phi(0) \in R^\times$, defined as the compositional inverse of `lagrangeParam φ hφ`. -/
noncomputable def lagrangeSeries (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) : R⟦X⟧ :=
  (lagrangeParam φ hφ).substInvOfIsUnit (isUnit_coeff_one_lagrangeParam φ hφ)

/-- Explicit unfolding formula for `PowerSeries.lagrangeSeries`. -/
theorem lagrangeSeries_def (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    lagrangeSeries φ hφ =
      (lagrangeParam φ hφ).substInvOfIsUnit (isUnit_coeff_one_lagrangeParam φ hφ) := by rfl

private theorem lagrangeSeries_congr {φ₁ φ₂ : R⟦X⟧} (h : φ₁ = φ₂)
    (h₁ : IsUnit (constantCoeff φ₁)) (h₂ : IsUnit (constantCoeff φ₂)) :
    lagrangeSeries φ₁ h₁ = lagrangeSeries φ₂ h₂ := by subst h; rfl

/-- The constant coefficient of `PowerSeries.lagrangeSeries φ hφ` is `0`. -/
@[simp, grind =]
theorem constantCoeff_lagrangeSeries (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    constantCoeff (lagrangeSeries φ hφ) = 0 := by simp [lagrangeSeries]

/-- Because `lagrangeSeries φ hφ` has zero constant term, it may be substituted into arbitrary
formal power series over $R$. -/
theorem hasSubst_lagrangeSeries (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    HasSubst (lagrangeSeries φ hφ) :=
  .of_constantCoeff_zero' (constantCoeff_lagrangeSeries φ hφ)

/-- Right compositional inverse identity $P_\phi(T_\phi(X)) = X$. -/
theorem subst_lagrangeSeries_right (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    (lagrangeParam φ hφ).subst (lagrangeSeries φ hφ) = X :=
  (lagrangeParam φ hφ).subst_substInvOfIsUnit_right (constantCoeff_lagrangeParam φ hφ)
    (isUnit_coeff_one_lagrangeParam φ hφ)

/-- Left compositional inverse identity $T_\phi(P_\phi(X)) = X$. -/
theorem subst_lagrangeSeries_left (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    (lagrangeSeries φ hφ).subst (lagrangeParam φ hφ) = X :=
  (lagrangeParam φ hφ).subst_substInvOfIsUnit_left (constantCoeff_lagrangeParam φ hφ)
    (isUnit_coeff_one_lagrangeParam φ hφ)

/-- Applying a ring homomorphism to coefficients commutes with `PowerSeries.lagrangeSeries`. -/
@[simp]
theorem map_lagrangeSeries {S : Type*} [CommRing S] (f : R →+* S) (φ : R⟦X⟧)
    (hφ : IsUnit (constantCoeff φ)) :
    (lagrangeSeries φ hφ).map f =
      lagrangeSeries (φ.map f)
        (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
              coeff_zero_eq_constantCoeff_apply]; exact hφ.map f) := by
  rw [lagrangeSeries_def, map_substInvOfIsUnit]; congr 1; exact map_lagrangeParam f φ hφ

/-- The Lagrange solution series $T_\phi$ satisfies the implicit functional equation $T_\phi(X) =
X \cdot \phi(T_\phi(X))$. -/
theorem lagrangeSeries_eq_X_mul_subst (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    lagrangeSeries φ hφ = X * φ.subst (lagrangeSeries φ hφ) := by
  have hT : HasSubst (lagrangeSeries φ hφ) := hasSubst_lagrangeSeries φ hφ
  calc
    lagrangeSeries φ hφ = (X : R⟦X⟧).subst (lagrangeSeries φ hφ) := (subst_X hT).symm
    _ = (lagrangeParam φ hφ * φ).subst (lagrangeSeries φ hφ) := by rw [lagrangeParam_mul_self]
    _ = (lagrangeParam φ hφ).subst (lagrangeSeries φ hφ) * φ.subst (lagrangeSeries φ hφ) := by
      rw [← coe_substAlgHom hT, map_mul]
    _ = X * φ.subst (lagrangeSeries φ hφ) := by rw [subst_lagrangeSeries_right]

/-- **Implicit tree equation characterization.** Over a commutative ring $R$, for $\phi \in
R\llbracket X \rrbracket$ with unit constant term, a series $T \in R\llbracket X \rrbracket$
equals $T_\phi$ if and only if $T(0) = 0$ and $T(X) = X \cdot \phi(T(X))$. -/
theorem eq_lagrangeSeries_iff (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) {T : R⟦X⟧} :
    T = lagrangeSeries φ hφ ↔ constantCoeff T = 0 ∧ T = X * φ.subst T := by
  constructor
  · rintro rfl
    exact ⟨constantCoeff_lagrangeSeries φ hφ, lagrangeSeries_eq_X_mul_subst φ hφ⟩
  · rintro ⟨hT0, hT⟩
    have hTs : HasSubst T := .of_constantCoeff_zero' hT0
    let U : R⟦X⟧ˣ := (isUnit_iff_constantCoeff.2 hφ).unit
    have hU : (U : R⟦X⟧) = φ := IsUnit.unit_spec (isUnit_iff_constantCoeff.2 hφ)
    have hmul : φ.subst T * (↑(U⁻¹) : R⟦X⟧).subst T = 1 := by
      rw [← coe_substAlgHom hTs, ← map_mul, ← hU, U.mul_inv, map_one]
    have hPT : (lagrangeParam φ hφ).subst T = X := by
      calc
        (lagrangeParam φ hφ).subst T = T * (↑(U⁻¹) : R⟦X⟧).subst T := by
          rw [lagrangeParam_def, ← coe_substAlgHom hTs, map_mul, coe_substAlgHom, subst_X hTs]
        _ = (X * φ.subst T) * (↑(U⁻¹) : R⟦X⟧).subst T := by nth_rw 1 [hT]
        _ = X * (φ.subst T * (↑(U⁻¹) : R⟦X⟧).subst T) := by rw [mul_assoc]
        _ = X := by rw [hmul, mul_one]
    exact (lagrangeParam φ hφ).eq_substInvOfIsUnit_of_subst_eq_X
      (constantCoeff_lagrangeParam φ hφ) (isUnit_coeff_one_lagrangeParam φ hφ) hTs hPT

/-- **Existence and uniqueness for the implicit tree equation.** Over any commutative ring $R$,
if $\phi \in R\llbracket X \rrbracket$ has unit constant term, there exists a unique formal power
series $T \in R\llbracket X \rrbracket$ satisfying $T(0) = 0$ and $T(X) = X \cdot \phi(T(X))$. -/
theorem existsUnique_eq_X_mul_subst (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    ∃! T : R⟦X⟧, constantCoeff T = 0 ∧ T = X * φ.subst T :=
  ⟨lagrangeSeries φ hφ, (eq_lagrangeSeries_iff φ hφ).mp rfl,
    fun _ h ↦ (eq_lagrangeSeries_iff φ hφ).mpr h⟩

/-- The Lagrange solution series of the constant series `1` is the indeterminate `X`. -/
@[simp]
theorem lagrangeSeries_one (h1 : IsUnit (constantCoeff (1 : R⟦X⟧))) :
    lagrangeSeries (1 : R⟦X⟧) h1 = X := by
  refine ((eq_lagrangeSeries_iff (1 : R⟦X⟧) h1).mpr ⟨constantCoeff_X, ?_⟩).symm
  rw [← coe_substAlgHom (.of_constantCoeff_zero' constantCoeff_X), map_one, mul_one]

end LagrangeParam

/-! ### Division-free and rational-algebra Lagrange–Bürmann inversion -/

section LagrangeBurmann

private theorem single_neg_one_pow {K : Type*} [Field K] (m : ℕ) :
    (HahnSeries.single (-1 : ℤ) (1 : K)) ^ m = HahnSeries.single (-(m : ℤ)) (1 : K) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hexp : -(m : ℤ) + (-1 : ℤ) = -(((m + 1 : ℕ) : ℤ)) := by omega
    rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one, hexp]

/-- Field case of division-free Lagrange–Bürmann inversion, proved via formal Laurent residue
invariance along the order-$1$ parameter $P_\phi(X) = X \phi(X)^{-1}$. -/
private theorem nsmul_coeff_succ_subst_lagrangeSeries_field {K : Type*} [Field K]
    (φ g : K⟦X⟧) (hφ : IsUnit (constantCoeff φ)) (n : ℕ) :
    (n + 1) • coeff (n + 1) (g.subst (lagrangeSeries φ hφ)) =
      coeff n (d⁄dX g * φ ^ (n + 1)) := by
  let P : K⟦X⟧ := lagrangeParam φ hφ
  let T : K⟦X⟧ := lagrangeSeries φ hφ
  let H : K⟦X⟧ := g.subst T
  have hP0 : constantCoeff P = 0 := constantCoeff_lagrangeParam φ hφ
  have hP1 : coeff 1 P ≠ 0 := (isUnit_coeff_one_lagrangeParam φ hφ).ne_zero
  have hP_ne : P ≠ 0 := fun h ↦ hP1 (by simp [h])
  have hP_ord : P.order = 1 := by
    rw [← Nat.cast_one, order_eq_nat]
    refine ⟨hP1, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simpa [coeff_zero_eq_constantCoeff] using hP0
  have hHP : H.subst P = g := by
    rw [subst_comp_subst_apply (hasSubst_lagrangeSeries φ hφ) (.of_constantCoeff_zero' hP0),
      subst_lagrangeSeries_left, X_subst]
  have hchain : (d⁄dX H).subst P * d⁄dX P = d⁄dX g := by
    rw [← derivative_subst (.of_constantCoeff_zero' hP0), hHP]
  let F : K⸨X⸩ := HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : K) * ((d⁄dX H : K⟦X⟧) : K⸨X⸩)
  have hres := TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative hP0 hP_ne hP_ord F
  have hidx : (-1 : ℤ) - -((n + 1 : ℕ) : ℤ) = (n : ℤ) := by omega
  have hnonneg : ¬(n : ℤ) < 0 := by omega
  have hF_rhs : F.coeff (-1) = (n + 1) • coeff (n + 1) H := by
    rw [HahnSeries.coeff_single_mul, one_mul, hidx, PowerSeries.coeff_coe, ite_eq_right hnonneg,
      Int.natAbs_natCast, coeff_derivative, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
  have hP_inv : ((P : K⸨X⸩))⁻¹ = HahnSeries.single (-1 : ℤ) (1 : K) * (φ : K⸨X⸩) := by
    refine inv_eq_of_mul_eq_one_right ?_
    calc
      (P : K⸨X⸩) * (HahnSeries.single (-1 : ℤ) (1 : K) * (φ : K⸨X⸩))
        = HahnSeries.single (-1 : ℤ) (1 : K) * ((P : K⸨X⸩) * (φ : K⸨X⸩)) := by rw [mul_left_comm]
      _ = HahnSeries.single (-1 : ℤ) (1 : K) * HahnSeries.single 1 1 := by
        rw [← PowerSeries.coe_mul, lagrangeParam_mul_self, PowerSeries.coe_X]
      _ = 1 := by
        rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl
  have hP_zpow : (P : K⸨X⸩) ^ (-((n + 1 : ℕ) : ℤ)) =
      HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : K) * ((φ ^ (n + 1) : K⟦X⟧) : K⸨X⸩) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, hP_inv, mul_pow, single_neg_one_pow,
      PowerSeries.coe_pow]
  have hF_lhs :
      (TauCeti.LaurentSeries.substAlgHom hP0 hP_ne F *
          _root_.LaurentSeries.derivative K (P : K⸨X⸩)).coeff (-1) =
        coeff n (d⁄dX g * φ ^ (n + 1)) := by
    have hprod :
        TauCeti.LaurentSeries.substAlgHom hP0 hP_ne F *
            _root_.LaurentSeries.derivative K (P : K⸨X⸩) =
          HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : K) *
            (((d⁄dX g * φ ^ (n + 1)) : K⟦X⟧) : K⸨X⸩) := by
      rw [TauCeti.LaurentSeries.substAlgHom_single_mul_coe, ← PowerSeries.coe_derivative,
        mul_assoc, ← PowerSeries.coe_mul, hchain, hP_zpow, mul_assoc, ← PowerSeries.coe_mul,
        mul_comm (φ ^ (n + 1))]
    rw [hprod, HahnSeries.coeff_single_mul, one_mul, hidx, PowerSeries.coeff_coe,
      ite_eq_right hnonneg, Int.natAbs_natCast]
  rw [← hF_rhs, ← hres, hF_lhs]

variable {R : Type*} [CommRing R]

private theorem map_derivative_eq {S : Type*} [CommRing S] (f : R →+* S) (g : R⟦X⟧) :
    PowerSeries.map f (d⁄dX g) = d⁄dX (PowerSeries.map f g) := by ext n; simp [coeff_derivative]

/-- Normalized division-free Lagrange–Bürmann inversion when $\phi(0) = 1$, proved by lifting
from the universal polynomial domain $\mathbb{Z}[A_1, A_2, \dots, C_0, C_1, \dots]$ via its
fraction field. -/
private theorem nsmul_coeff_succ_subst_lagrangeSeries_of_constantCoeff_eq_one
    (φ g : R⟦X⟧) (hφ1 : constantCoeff φ = 1) (n : ℕ) :
    (n + 1) • coeff (n + 1) (g.subst (lagrangeSeries φ (hφ1 ▸ isUnit_one))) =
      coeff n (d⁄dX g * φ ^ (n + 1)) := by
  let Φ : (MvPolynomial (ℕ ⊕ ℕ) ℤ)⟦X⟧ :=
    PowerSeries.mk fun r ↦ if r = 0 then 1 else MvPolynomial.X (Sum.inl r)
  let G : (MvPolynomial (ℕ ⊕ ℕ) ℤ)⟦X⟧ := PowerSeries.mk fun r ↦ MvPolynomial.X (Sum.inr r)
  have hΦ0 : constantCoeff Φ = 1 := by simp [Φ]
  have hΦ : IsUnit (constantCoeff Φ) := hΦ0 ▸ isUnit_one
  let ι : MvPolynomial (ℕ ⊕ ℕ) ℤ →+* FractionRing (MvPolynomial (ℕ ⊕ ℕ) ℤ) :=
    algebraMap (MvPolynomial (ℕ ⊕ ℕ) ℤ) (FractionRing (MvPolynomial (ℕ ⊕ ℕ) ℤ))
  have hΦK : IsUnit (constantCoeff (Φ.map ι)) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
    exact hΦ.map ι
  have hD : (n + 1) • coeff (n + 1) (G.subst (lagrangeSeries Φ hΦ)) =
      coeff n (d⁄dX G * Φ ^ (n + 1)) := by
    apply IsFractionRing.injective (MvPolynomial (ℕ ⊕ ℕ) ℤ)
      (FractionRing (MvPolynomial (ℕ ⊕ ℕ) ℤ))
    have hK := nsmul_coeff_succ_subst_lagrangeSeries_field (Φ.map ι) (G.map ι) hΦK n
    change ι ((n + 1) • coeff (n + 1) (G.subst (lagrangeSeries Φ hΦ))) =
      ι (coeff n (d⁄dX G * Φ ^ (n + 1)))
    rw [map_nsmul, ← coeff_map, PowerSeries.map, map_subst (hasSubst_lagrangeSeries Φ hΦ),
      ← PowerSeries.map, map_lagrangeSeries, ← coeff_map, map_mul, map_pow, map_derivative_eq]
    exact hK
  let evalHom : MvPolynomial (ℕ ⊕ ℕ) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim (fun r ↦ coeff r φ) (fun r ↦ coeff r g))
  have hΦ_map : Φ.map evalHom = φ := by
    ext r
    rcases eq_or_ne r 0 with rfl | hr
    · simp [Φ, coeff_zero_eq_constantCoeff, hφ1]
    · simp [Φ, hr, evalHom]
  have hG_map : G.map evalHom = g := by
    ext r; simp [G, evalHom]
  have hR := congrArg evalHom hD
  rw [map_nsmul, ← coeff_map, PowerSeries.map, map_subst (hasSubst_lagrangeSeries Φ hΦ),
    ← PowerSeries.map, map_lagrangeSeries, ← coeff_map, map_mul, map_pow, map_derivative_eq,
    lagrangeSeries_congr hΦ_map _ (hφ1 ▸ isUnit_one), hG_map, hΦ_map] at hR
  exact hR

/-- **Division-Free Lagrange–Bürmann Inversion Theorem.** Over *any* commutative ring $R$, for
every $\phi, g \in R\llbracket X \rrbracket$ with $\phi(0) \in R^\times$ and every $n \in
\mathbb{N}$, $(n + 1) \cdot [X^{n+1}] g(T_\phi(X)) = [X^n]\bigl(g'(X) \phi(X)^{n+1}\bigr)$. -/
theorem nsmul_coeff_succ_subst_lagrangeSeries (φ g : R⟦X⟧) (hφ : IsUnit (constantCoeff φ))
    (n : ℕ) :
    (n + 1) • coeff (n + 1) (g.subst (lagrangeSeries φ hφ)) =
      coeff n (d⁄dX g * φ ^ (n + 1)) := by
  let u : Rˣ := hφ.unit
  have hu : (u : R) = constantCoeff φ := IsUnit.unit_spec hφ
  let φ₁ : R⟦X⟧ := C (↑(u⁻¹) : R) * φ
  have hφ₁0 : constantCoeff φ₁ = 1 := by simp [φ₁, ← hu]
  have hφ₁ : IsUnit (constantCoeff φ₁) := hφ₁0 ▸ isUnit_one
  have hφ_eq : φ = (u : R) • φ₁ := by simp [φ₁, smul_eq_C_mul, ← mul_assoc, ← map_mul]
  let T₁ : R⟦X⟧ := lagrangeSeries φ₁ hφ₁
  have hT₁0 : constantCoeff T₁ = 0 := constantCoeff_lagrangeSeries φ₁ hφ₁
  have hresc_subst : ∀ f : R⟦X⟧, rescale (u : R) (f.subst T₁) = f.subst (rescale (u : R) T₁) := by
    intro f
    rw [rescale_eq_subst,
      subst_comp_subst_apply (.of_constantCoeff_zero' hT₁0) (HasSubst.smul_X' (u : R)),
      ← rescale_eq_subst]
  have hT₁_res0 : constantCoeff (rescale (u : R) T₁) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, hT₁0]
  have hT_eq : lagrangeSeries φ hφ = rescale (u : R) T₁ := by
    refine ((eq_lagrangeSeries_iff φ hφ).mpr ⟨hT₁_res0, ?_⟩).symm
    have h1 := congrArg (rescale (u : R)) (lagrangeSeries_eq_X_mul_subst φ₁ hφ₁)
    have hT₁_res : HasSubst (rescale (u : R) T₁) := .of_constantCoeff_zero' hT₁_res0
    calc
      rescale (u : R) T₁ = rescale (u : R) X * rescale (u : R) (φ₁.subst T₁) := by
        simpa only [map_mul] using h1
      _ = (C (u : R) * X) * φ₁.subst (rescale (u : R) T₁) := by rw [hresc_subst]; simp [rescale_X]
      _ = X * ((u : R) • φ₁.subst (rescale (u : R) T₁)) := by
        rw [smul_eq_C_mul]; ring
      _ = X * φ.subst (rescale (u : R) T₁) := by rw [← subst_smul hT₁_res, ← hφ_eq]
  have hnorm := nsmul_coeff_succ_subst_lagrangeSeries_of_constantCoeff_eq_one φ₁ g hφ₁0 n
  calc
    (n + 1) • coeff (n + 1) (g.subst (lagrangeSeries φ hφ))
      = (u : R) ^ (n + 1) * ((n + 1) • coeff (n + 1) (g.subst T₁)) := by
        rw [hT_eq, ← hresc_subst, coeff_rescale, nsmul_eq_mul, ← mul_left_comm, ← nsmul_eq_mul]
    _ = (u : R) ^ (n + 1) * coeff n (d⁄dX g * φ₁ ^ (n + 1)) := by rw [hnorm]
    _ = coeff n (d⁄dX g * ((u : R) • φ₁) ^ (n + 1)) := by
        rw [smul_pow, mul_smul_comm, map_smul, smul_eq_mul]
    _ = coeff n (d⁄dX g * φ ^ (n + 1)) := by rw [← hφ_eq]

/-- **First power specialization of Lagrange–Bürmann inversion.** Over any commutative ring $R$,
for every $\phi \in R\llbracket X \rrbracket$ with $\phi(0) \in R^\times$ and every $n \in
\mathbb{N}$, $(n + 1) \cdot [X^{n+1}] T_\phi(X) = [X^n] \phi(X)^{n+1}$. -/
theorem nsmul_coeff_succ_lagrangeSeries (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) (n : ℕ) :
    (n + 1) • coeff (n + 1) (lagrangeSeries φ hφ) = coeff n (φ ^ (n + 1)) := by
  simpa only [subst_X (hasSubst_lagrangeSeries φ hφ), derivative_X, one_mul] using
    nsmul_coeff_succ_subst_lagrangeSeries φ X hφ n

/-- The linear coefficient $[X^1] T_\phi(X)$ of `PowerSeries.lagrangeSeries φ hφ` equals
$\phi(0)$. -/
@[simp]
theorem coeff_one_lagrangeSeries (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    coeff 1 (lagrangeSeries φ hφ) = constantCoeff φ := by
  simpa [coeff_zero_eq_constantCoeff] using nsmul_coeff_succ_lagrangeSeries φ hφ 0

/-- **Higher power specialization of Lagrange–Bürmann inversion.** Over any commutative ring $R$,
for every $\phi \in R\llbracket X \rrbracket$ with $\phi(0) \in R^\times$ and integers $k, n \in
\mathbb{N}$ with $1 \le k \le n + 1$, $(n + 1) \cdot [X^{n+1}] T_\phi(X)^k = k \cdot [X^{n + 1 -
k}] \phi(X)^{n+1}$. -/
theorem nsmul_coeff_succ_lagrangeSeries_pow (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ))
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    (n + 1) • coeff (n + 1) (lagrangeSeries φ hφ ^ k) =
      k • coeff (n + 1 - k) (φ ^ (n + 1)) := by
  have hT : HasSubst (lagrangeSeries φ hφ) := hasSubst_lagrangeSeries φ hφ
  have hsubst : ((X : R⟦X⟧) ^ k).subst (lagrangeSeries φ hφ) = lagrangeSeries φ hφ ^ k := by
    rw [← coe_substAlgHom hT, map_pow, coe_substAlgHom, subst_X hT]
  have hk_le : k - 1 ≤ n := by omega
  have hsub : n - (k - 1) = n + 1 - k := by omega
  have h := nsmul_coeff_succ_subst_lagrangeSeries φ (X ^ k) hφ n
  rw [hsubst, derivative_pow, derivative_X, mul_one, mul_assoc, ← nsmul_eq_mul, map_nsmul,
    coeff_X_pow_mul', ite_eq_left hk_le, hsub] at h
  exact h

/-- **Compositional inverse form of Lagrange–Bürmann inversion.** Over any commutative ring $R$,
if $P = X \cdot u \in R\llbracket X \rrbracket$ with $u \in R\llbracket X \rrbracket^\times$,
then for every $g \in R\llbracket X \rrbracket$ and $n \in \mathbb{N}$, $(n + 1) \cdot [X^{n+1}]
g\bigl(P^{\langle -1 \rangle}(X)\bigr) = [X^n]\bigl(g'(X) u(X)^{-(n+1)}\bigr)$. -/
theorem nsmul_coeff_succ_subst_substInvOfIsUnit {P : R⟦X⟧} (g : R⟦X⟧) {u : R⟦X⟧ˣ}
    (hP : P = X * (u : R⟦X⟧)) (hP1 : IsUnit (coeff 1 P)) (n : ℕ) :
    (n + 1) • coeff (n + 1) (g.subst (P.substInvOfIsUnit hP1)) =
      coeff n (d⁄dX g * (↑(u⁻¹) : R⟦X⟧) ^ (n + 1)) := by
  let φ : R⟦X⟧ := ↑(u⁻¹)
  have hφ : IsUnit (constantCoeff φ) := isUnit_iff_constantCoeff.mp (Units.isUnit u⁻¹)
  have hLP : lagrangeParam φ hφ = P := by
    refine u⁻¹.isUnit.mul_right_cancel ?_
    rw [lagrangeParam_mul_self, hP, mul_assoc (X : R⟦X⟧), u.mul_inv, mul_one]
  subst hLP
  exact nsmul_coeff_succ_subst_lagrangeSeries φ g hφ n

/-- **Rational-algebra Lagrange–Bürmann inversion.** Over any commutative $\mathbb{Q}$-algebra
$R$, for every $\phi, g \in R\llbracket X \rrbracket$ with $\phi(0) \in R^\times$ and $n \in
\mathbb{N}$, $[X^{n+1}] g(T_\phi(X)) = \frac{1}{n + 1} [X^n]\bigl(g'(X) \phi(X)^{n+1}\bigr)$. -/
theorem coeff_succ_subst_lagrangeSeries [Algebra ℚ R] (φ g : R⟦X⟧) (hφ : IsUnit (constantCoeff φ))
    (n : ℕ) :
    coeff (n + 1) (g.subst (lagrangeSeries φ hφ)) =
      algebraMap ℚ R (1 / (n + 1 : ℚ)) * coeff n (d⁄dX g * φ ^ (n + 1)) := by
  have hcast : ((n + 1 : ℕ) : R) = algebraMap ℚ R (n + 1 : ℚ) := by simp
  rw [← nsmul_coeff_succ_subst_lagrangeSeries φ g hφ n, nsmul_eq_mul, hcast,
    ← mul_assoc, ← map_mul, one_div_mul_cancel (by positivity), map_one, one_mul]

/-- **Rational-algebra Lagrange inversion for $T_\phi$.** Over any commutative
$\mathbb{Q}$-algebra $R$, for every $\phi \in R\llbracket X \rrbracket$ with $\phi(0) \in
R^\times$ and $n \in \mathbb{N}$, $[X^{n+1}] T_\phi(X) = \frac{1}{n + 1} [X^n] \phi(X)^{n+1}$. -/
theorem coeff_succ_lagrangeSeries [Algebra ℚ R] (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ))
    (n : ℕ) :
    coeff (n + 1) (lagrangeSeries φ hφ) =
      algebraMap ℚ R (1 / (n + 1 : ℚ)) * coeff n (φ ^ (n + 1)) := by
  have hcast : ((n + 1 : ℕ) : R) = algebraMap ℚ R (n + 1 : ℚ) := by simp
  rw [← nsmul_coeff_succ_lagrangeSeries φ hφ n, nsmul_eq_mul, hcast,
    ← mul_assoc, ← map_mul, one_div_mul_cancel (by positivity), map_one, one_mul]

/-- **Rational-algebra Lagrange inversion for powers $T_\phi^k$.** Over any commutative
$\mathbb{Q}$-algebra $R$, for $1 \le k \le n + 1$, $[X^{n+1}] T_\phi(X)^k = \frac{k}{n + 1} [X^{n
+ 1 - k}] \phi(X)^{n+1}$. -/
theorem coeff_succ_lagrangeSeries_pow [Algebra ℚ R] (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ))
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    coeff (n + 1) (lagrangeSeries φ hφ ^ k) =
      algebraMap ℚ R ((k : ℚ) / (n + 1 : ℚ)) * coeff (n + 1 - k) (φ ^ (n + 1)) := by
  have h :
      algebraMap ℚ R (1 / (n + 1 : ℚ)) * ((n + 1) • coeff (n + 1) (lagrangeSeries φ hφ ^ k)) =
        algebraMap ℚ R (1 / (n + 1 : ℚ)) * (k • coeff (n + 1 - k) (φ ^ (n + 1))) :=
    congrArg (algebraMap ℚ R (1 / (n + 1 : ℚ)) * ·)
      (nsmul_coeff_succ_lagrangeSeries_pow φ hφ hk hkn)
  have hn_cast : ((n + 1 : ℕ) : R) = algebraMap ℚ R (n + 1 : ℚ) := by simp
  have hk_cast : (k : R) = algebraMap ℚ R (k : ℚ) := by simp
  rw [nsmul_eq_mul, nsmul_eq_mul, hn_cast, hk_cast, ← mul_assoc, ← mul_assoc, ← map_mul,
    ← map_mul, one_div_mul_cancel (by positivity), map_one, one_mul, one_div_mul_eq_div] at h
  exact h

end LagrangeBurmann

end PowerSeries

/-! ### Raney's Fuss–Catalan numbers and $m$-ary tree generating series -/

namespace Nat

/-- The Raney $m$-Fuss–Catalan number $C_n^{(m)} := \frac{1}{m n + 1} \binom{m n + 1}{n} \in
\mathbb{N}$ for $m, n \in \mathbb{N}$ (enumerating $m$-ary trees with $n$ internal nodes). -/
def raneyCatalan (m n : ℕ) : ℕ := (m * n + 1).choose n / (m * n + 1)

/-- Explicit unfolding formula for `Nat.raneyCatalan`. -/
theorem raneyCatalan_def (m n : ℕ) : raneyCatalan m n = (m * n + 1).choose n / (m * n + 1) := by rfl

/-- At $n = 0$, every Raney Fuss–Catalan number $C_0^{(m)}$ equals $1$. -/
@[simp, grind =]
theorem raneyCatalan_zero_right (m : ℕ) : raneyCatalan m 0 = 1 := by simp [raneyCatalan]

/-- At branching arity $m = 1$, every Raney Fuss–Catalan number $C_n^{(1)}$ equals $1$. -/
@[simp, grind =]
theorem raneyCatalan_one_left (n : ℕ) : raneyCatalan 1 n = 1 := by
  have hpos : 0 < n + 1 := Nat.succ_pos n
  rw [raneyCatalan_def, one_mul, choose_succ_self_right, Nat.div_self hpos]

/-- For all $m, n \in \mathbb{N}$, $m n + 1$ divides the binomial coefficient $\binom{m n +
1}{n}$. -/
theorem dvd_choose_mul_add_one (m n : ℕ) : m * n + 1 ∣ (m * n + 1).choose n := by
  cases n with
  | zero => simp
  | succ k =>
    have hcop : Nat.Coprime (m * (k + 1) + 1) (k + 1) := by
      rw [add_comm, Nat.coprime_add_mul_right_left]
      exact Nat.coprime_one_left (k + 1)
    refine hcop.dvd_of_dvd_mul_right ?_
    rw [← add_one_mul_choose_eq (m * (k + 1)) k]
    exact dvd_mul_right _ _

/-- Exact division identity $(m n + 1) C_n^{(m)} = \binom{m n + 1}{n}$ for all $m, n \in
\mathbb{N}$. -/
theorem mul_raneyCatalan_eq_choose (m n : ℕ) :
    (m * n + 1) * raneyCatalan m n = (m * n + 1).choose n :=
  Nat.mul_div_cancel' (dvd_choose_mul_add_one m n)

/-- At $m = 2$, the Raney Fuss–Catalan number $C_n^{(2)}$ agrees with the $n$-th Catalan number
$C_n$. -/
@[simp]
theorem raneyCatalan_two (n : ℕ) : raneyCatalan 2 n = catalan n := by
  have hpos : 0 < (n + 1) * (2 * n + 1) := by positivity
  have hsymm : 2 * n + 1 = n + (n + 1) := by omega
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    (n + 1) * (2 * n + 1) * raneyCatalan 2 n
      = (n + 1) * ((2 * n + 1) * raneyCatalan 2 n) := by ring
    _ = (2 * n + 1).choose (n + 1) * (n + 1) := by
      rw [mul_raneyCatalan_eq_choose, mul_comm, ← choose_symm_of_eq_add hsymm]
    _ = (2 * n + 1) * (2 * n).choose n := (add_one_mul_choose_eq (2 * n) n).symm
    _ = (2 * n + 1) * ((n + 1) * catalan n) := by
      rw [← centralBinom_eq_two_mul_choose, succ_mul_catalan_eq_centralBinom]
    _ = (n + 1) * (2 * n + 1) * catalan n := by ring

end Nat

namespace PowerSeries

/-- The ordinary generating series $G_m(X) := \sum_{n=0}^\infty C_n^{(m)} X^n \in
\mathbb{N}\llbracket X \rrbracket$ of the Raney $m$-Fuss–Catalan numbers. -/
def raneyCatalanSeries (m : ℕ) : PowerSeries ℕ := PowerSeries.mk (Nat.raneyCatalan m)

/-- Explicit unfolding formula for `PowerSeries.raneyCatalanSeries`. -/
theorem raneyCatalanSeries_def (m : ℕ) : raneyCatalanSeries m = .mk (Nat.raneyCatalan m) := by rfl

/-- The `n`-th coefficient of `PowerSeries.raneyCatalanSeries m` is `Nat.raneyCatalan m n`. -/
@[simp, grind =]
theorem coeff_raneyCatalanSeries (m n : ℕ) : coeff n (raneyCatalanSeries m) = m.raneyCatalan n :=
  coeff_mk n (Nat.raneyCatalan m)

/-- The constant coefficient of `PowerSeries.raneyCatalanSeries m` is `1`. -/
@[simp, grind =]
theorem constantCoeff_raneyCatalanSeries (m : ℕ) :
    constantCoeff (raneyCatalanSeries m) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_raneyCatalanSeries, Nat.raneyCatalan_zero_right]

/-- At $m = 2$, the Raney Fuss–Catalan generating series equals `PowerSeries.catalanSeries`. -/
@[simp]
theorem raneyCatalanSeries_two : raneyCatalanSeries 2 = catalanSeries := by ext n; simp

private theorem coeff_one_add_X_pow {R : Type*} [CommRing R] (N k : ℕ) :
    coeff k ((1 + X : R⟦X⟧) ^ N) = (N.choose k : R) := by
  have hpoly : (((1 + Polynomial.X : Polynomial R) ^ N : Polynomial R) : R⟦X⟧) =
      (1 + X : R⟦X⟧) ^ N := by simp
  rw [← hpoly, Polynomial.coeff_coe, add_comm (1 : Polynomial R), Polynomial.coeff_X_add_one_pow]

private theorem map_raneyCatalanSeries_int (m : ℕ) :
    (raneyCatalanSeries m).map (Nat.castRingHom ℤ) =
      1 + lagrangeSeries ((1 + X : ℤ⟦X⟧) ^ m) (by simp) := by
  let φ : ℤ⟦X⟧ := (1 + X) ^ m
  have hφ : IsUnit (constantCoeff φ) := by simp [φ]
  ext n
  cases n with
  | zero => simp
  | succ k =>
    have hk_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    rw [coeff_map, coeff_raneyCatalanSeries, map_add, coeff_one, ite_eq_right hk_ne,
      zero_add, Nat.coe_castRingHom]
    have hlag := nsmul_coeff_succ_lagrangeSeries φ hφ k
    rw [nsmul_eq_mul, ← pow_mul, coeff_one_add_X_pow] at hlag
    have hnat : (m * (k + 1) + 1) * (m * (k + 1)).choose k =
        (k + 1) * ((m * (k + 1) + 1) * Nat.raneyCatalan m (k + 1)) :=
      (Nat.add_one_mul_choose_eq (m * (k + 1)) k).trans
        (by rw [mul_comm, ← Nat.mul_raneyCatalan_eq_choose])
    have habs := congrArg (Nat.cast (R := ℤ)) hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ← hlag] at habs
    have hmul :
        ((k + 1 : ℕ) : ℤ) * (((m * (k + 1) + 1 : ℕ) : ℤ) * (Nat.raneyCatalan m (k + 1) : ℤ)) =
          ((k + 1 : ℕ) : ℤ) *
            (((m * (k + 1) + 1 : ℕ) : ℤ) * coeff (k + 1) (lagrangeSeries φ hφ)) := by
      linear_combination -habs
    exact mul_left_cancel₀ (by positivity) (mul_left_cancel₀ (by positivity) hmul)

/-- **Raney's Fuss–Catalan functional equation.** In $\mathbb{N}\llbracket X \rrbracket$, the
Raney $m$-Fuss–Catalan generating series satisfies $G_m(X) = 1 + X \cdot G_m(X)^m$ for every $m \in
\mathbb{N}$. -/
theorem raneyCatalanSeries_eq_one_add_X_mul_pow (m : ℕ) :
    raneyCatalanSeries m = 1 + X * raneyCatalanSeries m ^ m := by
  let φ : ℤ⟦X⟧ := (1 + X) ^ m
  have hφ : IsUnit (constantCoeff φ) := by simp [φ]
  let T : ℤ⟦X⟧ := lagrangeSeries φ hφ
  have hTs : HasSubst T := hasSubst_lagrangeSeries φ hφ
  have hsubst : φ.subst T = (1 + T) ^ m := by
    rw [← coe_substAlgHom hTs, map_pow, map_add, map_one, coe_substAlgHom, subst_X hTs]
  have hG : 1 + T = 1 + X * (1 + T) ^ m := by
    rw [← hsubst, ← lagrangeSeries_eq_X_mul_subst φ hφ]
  have hmap := map_raneyCatalanSeries_int m
  have hZ : (raneyCatalanSeries m).map (Nat.castRingHom ℤ) =
      (1 + X * raneyCatalanSeries m ^ m).map (Nat.castRingHom ℤ) := by
    rw [map_add, map_one, map_mul, map_X, map_pow, hmap]
    exact hG
  ext n
  apply Nat.cast_injective (R := ℤ)
  simpa only [coeff_map, Nat.coe_castRingHom] using congrArg (coeff n) hZ

/-- **Uniqueness of the $m$-ary tree generating series over commutative rings.** Over any
commutative ring $R$, a formal power series $G \in R\llbracket X \rrbracket$ satisfies $G = 1 + X
\cdot G^m$ if and only if $G$ is the scalar cast of `raneyCatalanSeries m`. -/
theorem eq_map_raneyCatalanSeries_iff {R : Type*} [CommRing R] {G : R⟦X⟧} (m : ℕ) :
    G = (raneyCatalanSeries m).map (Nat.castRingHom R) ↔ G = 1 + X * G ^ m := by
  let φ : R⟦X⟧ := (1 + X) ^ m
  have hφ : IsUnit (constantCoeff φ) := by simp [φ]
  have hcast : (raneyCatalanSeries m).map (Nat.castRingHom R) = 1 + lagrangeSeries φ hφ := by
    have hcomp : ((raneyCatalanSeries m).map (Nat.castRingHom ℤ)).map (Int.castRingHom R) =
        (raneyCatalanSeries m).map (Nat.castRingHom R) := by
      ext k; simp
    have h1 := congrArg (PowerSeries.map (Int.castRingHom R)) (map_raneyCatalanSeries_int m)
    rw [hcomp, map_add, map_one, map_lagrangeSeries] at h1
    have hφ_map : (((1 + X : ℤ⟦X⟧) ^ m).map (Int.castRingHom R)) = φ := by simp [φ]
    exact h1.trans (congrArg (1 + ·) (lagrangeSeries_congr hφ_map _ hφ))
  constructor
  · rintro rfl
    have h := congrArg (PowerSeries.map (Nat.castRingHom R))
      (raneyCatalanSeries_eq_one_add_X_mul_pow m)
    simpa only [map_add, map_one, map_mul, map_X, map_pow] using h
  · intro hG
    let T : R⟦X⟧ := G - 1
    have hG0 : constantCoeff G = 1 := by simpa using congrArg constantCoeff hG
    have hT0 : constantCoeff T = 0 := by simp [T, hG0]
    have hTs : HasSubst T := .of_constantCoeff_zero' hT0
    have hGT : 1 + T = G := add_sub_cancel 1 G
    have hsubst : φ.subst T = G ^ m := by
      rw [← coe_substAlgHom hTs, map_pow, map_add, map_one, coe_substAlgHom, subst_X hTs, hGT]
    have hTeq : T = X * φ.subst T := by
      rw [hsubst]
      calc G - 1 = (1 + X * G ^ m) - 1 := by nth_rw 1 [hG]
        _ = X * G ^ m := add_sub_cancel_left 1 (X * G ^ m)
    rw [hcast, ← (eq_lagrangeSeries_iff φ hφ).mpr ⟨hT0, hTeq⟩, hGT]

/-- Over any commutative ring $R$ and for any $m \in \mathbb{N}$, there exists a unique formal
power series $G \in R\llbracket X \rrbracket$ satisfying $G = 1 + X \cdot G^m$. -/
theorem existsUnique_eq_one_add_X_mul_pow {R : Type*} [CommRing R] (m : ℕ) :
    ∃! G : R⟦X⟧, G = 1 + X * G ^ m :=
  ⟨(raneyCatalanSeries m).map (Nat.castRingHom R), (eq_map_raneyCatalanSeries_iff m).mp rfl,
    fun _ h ↦ (eq_map_raneyCatalanSeries_iff m).mpr h⟩

/-! ### Cayley's rooted labeled tree and forest generating series -/

/-- Over any commutative $\mathbb{Q}$-algebra $R$, `PowerSeries.rootedTreeSeries R` is the
exponential generating series $T_{\mathrm{tree}, R}(X) := T_{\exp_R}(X) \in R\llbracket X
\rrbracket$ of rooted labeled trees. -/
noncomputable def rootedTreeSeries (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  lagrangeSeries (exp R) (by simp)

/-- Explicit unfolding formula for `PowerSeries.rootedTreeSeries`. -/
theorem rootedTreeSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    rootedTreeSeries R = lagrangeSeries (exp R) (by simp) := by rfl

/-- The constant coefficient of `PowerSeries.rootedTreeSeries R` is `0`. -/
@[simp, grind =]
theorem constantCoeff_rootedTreeSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    constantCoeff (rootedTreeSeries R) = 0 :=
  constantCoeff_lagrangeSeries (exp R) (by simp)

/-- The linear coefficient $[X^1] T_{\mathrm{tree}, R}(X)$ of `PowerSeries.rootedTreeSeries R` is
`1`. -/
@[simp]
theorem coeff_one_rootedTreeSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    coeff 1 (rootedTreeSeries R) = 1 := by
  rw [rootedTreeSeries_def, coeff_one_lagrangeSeries, constantCoeff_exp]

/-- The rooted labeled tree generating series satisfies $T_{\mathrm{tree}, R}(X) = X \cdot
\exp(T_{\mathrm{tree}, R}(X))$. -/
theorem rootedTreeSeries_eq_X_mul_exp_subst (R : Type*) [CommRing R] [Algebra ℚ R] :
    rootedTreeSeries R = X * (exp R).subst (rootedTreeSeries R) :=
  lagrangeSeries_eq_X_mul_subst (exp R) (by simp)

/-- Over a commutative $\mathbb{Q}$-algebra $R$, a series $T \in R\llbracket X \rrbracket$ equals
`rootedTreeSeries R` if and only if $T(0) = 0$ and $T(X) = X \cdot \exp(T(X))$. -/
theorem eq_rootedTreeSeries_iff {R : Type*} [CommRing R] [Algebra ℚ R] {T : R⟦X⟧} :
    T = rootedTreeSeries R ↔ constantCoeff T = 0 ∧ T = X * (exp R).subst T :=
  eq_lagrangeSeries_iff (exp R) (by simp)

/-- Over any commutative $\mathbb{Q}$-algebra $R$, there exists a unique formal power series $T
\in R\llbracket X \rrbracket$ satisfying $T(0) = 0$ and $T(X) = X \cdot \exp(T(X))$. -/
theorem existsUnique_rootedTreeSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    ∃! T : R⟦X⟧, constantCoeff T = 0 ∧ T = X * (exp R).subst T :=
  existsUnique_eq_X_mul_subst (exp R) (by simp)

/-- Applying any ring homomorphism between commutative $\mathbb{Q}$-algebras to coefficients
sends `rootedTreeSeries R` to `rootedTreeSeries S`. -/
@[simp]
theorem map_rootedTreeSeries {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) : (rootedTreeSeries R).map f = rootedTreeSeries S := by
  rw [rootedTreeSeries_def, map_lagrangeSeries, rootedTreeSeries_def]
  exact lagrangeSeries_congr (map_exp f) _ _

/-- **Cayley's $k$-forest enumeration formula.** Over any commutative $\mathbb{Q}$-algebra $R$,
for every integer $k \ge 1$ and $m \in \mathbb{N}$, $[X^{m + k}] T_{\mathrm{tree}, R}(X)^k =
\frac{k \cdot (m + k)^m}{(m + k) \cdot m!}$. -/
theorem coeff_add_rootedTreeSeries_pow (R : Type*) [CommRing R] [Algebra ℚ R]
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    coeff (m + k) (rootedTreeSeries R ^ k) =
      algebraMap ℚ R ((k : ℚ) * (m + k : ℚ) ^ m / ((m + k : ℚ) * m.factorial)) := by
  have hQ : coeff (m + k) (rootedTreeSeries ℚ ^ k) =
      (k : ℚ) * (m + k : ℚ) ^ m / ((m + k : ℚ) * m.factorial) := by
    have hn : m + k = (m + k - 1) + 1 := by omega
    have hsub : m + k - k = m := by omega
    have hle : k ≤ (m + k - 1) + 1 := by omega
    have hlag := nsmul_coeff_succ_lagrangeSeries_pow (exp ℚ) (by simp) hk hle
    rw [← hn, hsub, ← rootedTreeSeries_def ℚ] at hlag
    rw [nsmul_eq_mul, nsmul_eq_mul, exp_pow_eq_rescale_exp, coeff_rescale, coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply] at hlag
    have hmk : ((m + k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hlag' : (m + k : ℚ) * coeff (m + k) (rootedTreeSeries ℚ ^ k) =
        (k : ℚ) * ((m + k : ℚ) ^ m * (1 / (m.factorial : ℚ))) := by
      simpa only [Nat.cast_add] using hlag
    rw [eq_div_iff (mul_ne_zero (by simpa only [Nat.cast_add] using hmk) hfac)]
    calc
      coeff (m + k) (rootedTreeSeries ℚ ^ k) * ((m + k : ℚ) * m.factorial)
        = ((m + k : ℚ) * coeff (m + k) (rootedTreeSeries ℚ ^ k)) * m.factorial := by ring
      _ = (k : ℚ) * ((m + k : ℚ) ^ m * ((1 / (m.factorial : ℚ)) * m.factorial)) := by
        rw [hlag']; ring
      _ = (k : ℚ) * (m + k : ℚ) ^ m := by rw [one_div_mul_cancel hfac, mul_one]
  rw [← map_rootedTreeSeries (algebraMap ℚ R), ← map_pow, coeff_map, hQ]

/-- **Cayley's rooted labeled tree formula (shifted index).** Over any commutative
$\mathbb{Q}$-algebra $R$ and for every $n \in \mathbb{N}$, $[X^{n+1}] T_{\mathrm{tree}, R}(X) =
\frac{(n + 1)^n}{(n + 1)!}$. -/
theorem coeff_succ_rootedTreeSeries (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    coeff (n + 1) (rootedTreeSeries R) =
      algebraMap ℚ R (((n + 1 : ℚ) ^ n) / (n + 1).factorial) := by
  simpa only [pow_one, Nat.cast_one, one_mul, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add] using coeff_add_rootedTreeSeries_pow R (le_refl 1) n

/-- **Cayley's rooted labeled tree formula (positive index).** Over any commutative
$\mathbb{Q}$-algebra $R$ and for every integer $n \ge 1$, $[X^n] T_{\mathrm{tree}, R}(X) =
\frac{n^{n-1}}{n!}$. -/
theorem coeff_rootedTreeSeries_of_pos (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ}
    (hn : 1 ≤ n) : coeff n (rootedTreeSeries R) =
      algebraMap ℚ R (((n : ℚ) ^ (n - 1)) / n.factorial) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using coeff_succ_rootedTreeSeries R m

/-- **Exponential coefficient form of Cayley's tree formula.** Over any commutative
$\mathbb{Q}$-algebra $R$ and for every integer $n \ge 1$, $n! \cdot [X^n] T_{\mathrm{tree}, R}(X)
= n^{n-1}$. -/
theorem factorial_mul_coeff_rootedTreeSeries_of_pos (R : Type*) [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : R) * coeff n (rootedTreeSeries R) = (n : R) ^ (n - 1) := by
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcast : (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) := by simp
  rw [coeff_rootedTreeSeries_of_pos R hn, hcast, ← map_mul, mul_div_cancel₀ _ hfac,
    map_pow, map_natCast]

end PowerSeries
