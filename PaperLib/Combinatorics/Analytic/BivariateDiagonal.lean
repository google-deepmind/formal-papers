module

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.RingTheory.MvPowerSeries.Equiv

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.RingTheory.PowerSeries.Log
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Bivariate Power Series Diagonals and the Lagrange–Hautus–Klarner Formula

This module develops the algebraic and complex-analytic theory of bivariate formal power series
diagonals along the main bidegree ray $(n, n)$, following M. L. J. Hautus and D. A. Klarner,
*Duke Math. J.* 38 (1971), 229–235, and R. P. Stanley, *Enumerative Combinatorics*, Vol. 2,
Section 6.3, strictly under standard Lean axioms:

1. **Bivariate diagonal operator and geometric kernels (`MvPowerSeries`)**: the $R$-linear
   diagonal extraction map $\Delta_R : R\llbracket X_0, X_1 \rrbracket \to R\llbracket X
   \rrbracket$, the coefficientwise geometric bivariate series $G_\phi \in R\llbracket X_0, X_1
   \rrbracket$ associated to $\phi \in R\llbracket X \rrbracket$, and its exact two-sided inverse
   identity $(1 - X_1 \phi(X_0)) G_\phi = 1 = G_\phi (1 - X_1 \phi(X_0))$ over any commutative
   ring $R$.
2. **Algebraic Lagrange–Hautus–Klarner diagonal formula (`PowerSeries`)**: for the univariate
   Lagrange diagonal series $D_\phi(X) = \sum_{n=0}^\infty ([X^n]\phi(X)^n) X^n$ over any
   commutative ring $R$ with $\phi(0) \in R^\times$, one has $D_\phi(X) \phi(T_\phi(X)) =
   T_\phi'(X)$ and $D_\phi(X) \phi(T_\phi(X)) P_\phi'(T_\phi(X)) = 1$, proved via logarithmic
   Lagrange–Bürmann inversion over $\mathbb{Q}$-algebras and universal polynomial lifting.
3. **Complex-analytic Hautus–Klarner contour formula (`Complex`)**: for any radius $R > 0$,
   function $\psi : \mathbb{C} \to \mathbb{C}$, and parameter $z \in \mathbb{C}$ such that
   $t \mapsto \psi(z t)$ is complex differentiable on $\overline{B}(0, R)$ and satisfies
   $|\psi(z t)| < R$ on the circle $|t| = R$, the diagonal Taylor series converges unconditionally
   to $\frac{1}{2\pi i} \oint_{|t|=R} (t - \psi(z t))^{-1} \, dt$.

## Main declarations

- `MvPowerSeries.diagonalIndex`, `MvPowerSeries.diagonal`, `MvPowerSeries.geometricBivariate`,
  `MvPowerSeries.one_sub_X_mul_toMvPowerSeries_mul_geometricBivariate`,
  `MvPowerSeries.geometricBivariate_mul_one_sub_X_mul_toMvPowerSeries`,
  `MvPowerSeries.diagonal_geometricBivariate`: bivariate diagonal operator and geometric kernel.
- `PowerSeries.lagrangeDiagonal`,
  `PowerSeries.diagonal_geometricBivariate_eq_lagrangeDiagonal`,
  `PowerSeries.lagrangeDiagonal_mul_subst_eq_derivative_lagrangeSeries`,
  `PowerSeries.lagrangeDiagonal_mul_subst_mul_derivative_lagrangeParam_eq_one`,
  `PowerSeries.lagrangeDiagonal_one_add_X_mul_one_sub_X`: univariate Lagrange diagonal series and
  division-free algebraic Lagrange–Hautus–Klarner formulas.
- `Complex.hasSum_circleIntegral_geometric_diagonal`,
  `Complex.circleIntegral_geometric_diagonal`: complex-analytic Hautus–Klarner contour integral
  diagonal formula.

## References

* Helmut Prodinger, *The generating function of A348410 in OEIS using the diagonal method and
  another sequence (A001008) from OEIS*, arXiv:2605.21255 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Filter Topology
open scoped PowerSeries Real

namespace MvPowerSeries

/-! ### Bivariate formal power series diagonal operator and geometric series -/

/-- The $n$-th diagonal bidegree $(n, n) \in \mathrm{Fin}\, 2 \to_0 \mathbb{N}$ of a bivariate
formal power series. -/
noncomputable def diagonalIndex (n : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 n + Finsupp.single 1 n

/-- Explicit unfolding formula for `MvPowerSeries.diagonalIndex`. -/
theorem diagonalIndex_def (n : ℕ) :
    diagonalIndex n = Finsupp.single 0 n + Finsupp.single 1 n := by rfl

@[simp, grind =]
theorem diagonalIndex_apply_zero (n : ℕ) : diagonalIndex n 0 = n := by simp [diagonalIndex]

@[simp, grind =]
theorem diagonalIndex_apply_one (n : ℕ) : diagonalIndex n 1 = n := by simp [diagonalIndex]

@[simp, grind =]
theorem diagonalIndex_zero : diagonalIndex 0 = 0 := by simp [diagonalIndex]

/-- Successor recurrence $\delta(n + 1) = \delta(n) + \delta(1)$ for diagonal bidegrees. -/
theorem diagonalIndex_succ (n : ℕ) :
    diagonalIndex (n + 1) = diagonalIndex n + diagonalIndex 1 := by
  ext i; fin_cases i <;> simp

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

variable (R) in
/-- The $R$-linear diagonal extraction operator $\Delta_R : R\llbracket X_0, X_1 \rrbracket \to
R\llbracket X \rrbracket$ sending $F$ to $\sum_{n=0}^\infty ([X_0^n X_1^n] F) X^n$. -/
noncomputable def diagonal : MvPowerSeries (Fin 2) R →ₗ[R] R⟦X⟧ where
  toFun F := PowerSeries.mk fun n ↦ coeff (diagonalIndex n) F
  map_add' F G := by ext n; simp
  map_smul' r F := by ext n; simp

variable (R) in
/-- Explicit unfolding formula for `MvPowerSeries.diagonal`. -/
theorem diagonal_def (F : MvPowerSeries (Fin 2) R) :
    diagonal R F = PowerSeries.mk fun n ↦ coeff (diagonalIndex n) F := by rfl

@[simp, grind =]
theorem coeff_diagonal (n : ℕ) (F : MvPowerSeries (Fin 2) R) :
    PowerSeries.coeff n (diagonal R F) = coeff (diagonalIndex n) F := by
  rw [diagonal_def, PowerSeries.coeff_mk]

@[simp, grind =]
theorem constantCoeff_diagonal (F : MvPowerSeries (Fin 2) R) :
    PowerSeries.constantCoeff (diagonal R F) = constantCoeff F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_diagonal, diagonalIndex_zero,
    coeff_zero_eq_constantCoeff_apply]

@[simp]
theorem map_diagonal (f : R →+* S) (F : MvPowerSeries (Fin 2) R) :
    PowerSeries.map f (diagonal R F) = diagonal S (map f F) := by
  ext n; simp [PowerSeries.coeff_map, coeff_map]

/-- The geometric bivariate formal power series $G_\phi \in R\llbracket X_0, X_1 \rrbracket$
associated to $\phi \in R\llbracket X \rrbracket$, with coefficient $[X^{d_0}](\phi^{d_1})$ at
bidegree $d = (d_0, d_1)$. -/
noncomputable def geometricBivariate (φ : R⟦X⟧) : MvPowerSeries (Fin 2) R :=
  fun d ↦ PowerSeries.coeff (d 0) (φ ^ d 1)

/-- Explicit unfolding formula for `MvPowerSeries.geometricBivariate`. -/
theorem geometricBivariate_def (φ : R⟦X⟧) :
    geometricBivariate φ = fun d ↦ PowerSeries.coeff (d 0) (φ ^ d 1) := by rfl

@[simp, grind =]
theorem coeff_geometricBivariate (φ : R⟦X⟧) (d : Fin 2 →₀ ℕ) :
    coeff d (geometricBivariate φ) = PowerSeries.coeff (d 0) (φ ^ d 1) := by rfl

@[simp, grind =]
theorem constantCoeff_geometricBivariate (φ : R⟦X⟧) :
    constantCoeff (geometricBivariate φ) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

@[simp]
theorem map_geometricBivariate (f : R →+* S) (φ : R⟦X⟧) :
    map f (geometricBivariate φ) = geometricBivariate (PowerSeries.map f φ) := by
  ext d; simp [coeff_map, ← map_pow]

/-- Applying `MvPowerSeries.diagonal` to `geometricBivariate φ` extracts the diagonal power
coefficients $[X^n](\phi^n)$. -/
theorem diagonal_geometricBivariate (φ : R⟦X⟧) :
    diagonal R (geometricBivariate φ) = PowerSeries.mk fun n ↦ PowerSeries.coeff n (φ ^ n) := by
  ext n; simp

end Semiring

section CommRing

private theorem finsupp_fin_two_eq (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
  ext i; fin_cases i <;> simp

private theorem coeff_toMvPowerSeries_zero {R : Type*} [CommSemiring R] (φ : R⟦X⟧)
    (e : Fin 2 →₀ ℕ) :
    coeff e (φ.toMvPowerSeries (0 : Fin 2)) =
      if e 1 = 0 then PowerSeries.coeff (e 0) φ else 0 := by
  rw [PowerSeries.toMvPowerSeries_apply]
  split_ifs with he1
  · let emb : Unit ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ rfl⟩
    have hemb0 : emb () = 0 := rfl
    have he_eq : e = Finsupp.embDomain emb (Finsupp.single () (e 0)) := by
      rw [Finsupp.embDomain_single, hemb0]; ext i; fin_cases i <;> simp [he1]
    have hren : rename (fun _ : Unit ↦ (0 : Fin 2)) φ = rename emb φ := rfl
    nth_rw 1 [he_eq]
    rw [hren, coeff_embDomain_rename]; rfl
  · refine coeff_rename_eq_zero _ φ fun ⟨u, hu⟩ ↦ he1 ?_
    rw [← hu, Finsupp.mapDomain_apply]; simp

private theorem coeff_toMvPowerSeries_zero_mul_geometricBivariate {R : Type*} [CommSemiring R]
    (φ : R⟦X⟧) (e : Fin 2 →₀ ℕ) :
    coeff e (φ.toMvPowerSeries (0 : Fin 2) * geometricBivariate φ) =
      PowerSeries.coeff (e 0) (φ ^ (e 1 + 1)) := by
  classical
  rw [coeff_mul, pow_succ', PowerSeries.coeff_mul]
  let g : ℕ × ℕ → (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) := fun p ↦
    (Finsupp.single 0 p.1, Finsupp.single 0 p.2 + Finsupp.single 1 (e 1))
  have hsub : Finset.image g (Finset.antidiagonal (e 0)) ⊆ Finset.antidiagonal e := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_antidiagonal] at hab ⊢
    ext i; fin_cases i <;> simp [g, hab]
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ by simp [g, coeff_toMvPowerSeries_zero]
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h_eq
      simp only [Finset.mem_coe, Finset.mem_antidiagonal] at h₁ h₂
      have ha : a₁ = a₂ := by
        simpa [g] using congrArg (fun q : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ q.1 0) h_eq
      exact Prod.ext ha (by omega)
  · rintro ⟨u, v⟩ huv hnot
    rw [Finset.mem_antidiagonal] at huv
    rw [coeff_toMvPowerSeries_zero]
    split_ifs with hu1
    · exfalso
      refine hnot (Finset.mem_image.mpr ⟨(u 0, v 0), ?_, ?_⟩)
      · rw [Finset.mem_antidiagonal]
        simpa using congrArg (fun x : Fin 2 →₀ ℕ ↦ x 0) huv
      · have hv1 : v 1 = e 1 := by simpa [hu1] using congrArg (fun x : Fin 2 →₀ ℕ ↦ x 1) huv
        exact Prod.ext (by simpa [hu1] using (finsupp_fin_two_eq u).symm)
          (by simpa [hv1] using (finsupp_fin_two_eq v).symm)
    · exact zero_mul _

/-- **Left reciprocal identity for the geometric bivariate series.** Over any commutative ring
$R$, $(1 - X_1 \phi(X_0)) G_\phi(X_0, X_1) = 1$ in $R\llbracket X_0, X_1 \rrbracket$. -/
theorem one_sub_X_mul_toMvPowerSeries_mul_geometricBivariate {R : Type*} [CommRing R]
    (φ : R⟦X⟧) :
    (1 - X (1 : Fin 2) * PowerSeries.toMvPowerSeries (0 : Fin 2) φ) *
        geometricBivariate φ = 1 := by
  classical
  ext d
  rw [sub_mul, one_mul, map_sub, mul_assoc, X, coeff_monomial_mul, coeff_one]
  by_cases hd1 : Finsupp.single (1 : Fin 2) 1 ≤ d
  · have hd1_pos : 1 ≤ d 1 := by simpa using hd1 (1 : Fin 2)
    have hd_ne : d ≠ 0 := fun h ↦ by simp [h] at hd1_pos
    rw [ite_eq_left_iff.mpr fun h ↦ (h hd1).elim, one_mul,
      coeff_toMvPowerSeries_zero_mul_geometricBivariate, coeff_geometricBivariate,
      ite_eq_right_iff.mpr fun h ↦ (hd_ne h).elim]
    let d' : Fin 2 →₀ ℕ := d - Finsupp.single (1 : Fin 2) 1
    have h0 : d' 0 = d 0 := by simp [d']
    have h1 : d' 1 + 1 = d 1 := by
      simp only [d', Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    change PowerSeries.coeff (d 0) (φ ^ d 1) - PowerSeries.coeff (d' 0) (φ ^ (d' 1 + 1)) = 0
    rw [h0, h1, sub_self]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hd1 h).elim, sub_zero, coeff_geometricBivariate]
    have hd1_zero : d 1 = 0 := by
      by_contra hne
      refine hd1 fun i ↦ ?_
      fin_cases i
      · simp
      · simpa using Nat.one_le_iff_ne_zero.mpr hne
    rw [hd1_zero, pow_zero, PowerSeries.coeff_one]
    by_cases hd0 : d 0 = 0
    · have hd_eq : d = 0 := by
        rw [finsupp_fin_two_eq d, hd0, hd1_zero, Finsupp.single_zero, Finsupp.single_zero,
          add_zero]
      simp [hd_eq]
    · have hd_ne : d ≠ 0 := fun h ↦ hd0 (by simp [h])
      simp [hd0, hd_ne]

/-- **Right reciprocal identity for the geometric bivariate series.** Over any commutative ring
$R$, $G_\phi(X_0, X_1) (1 - X_1 \phi(X_0)) = 1$ in $R\llbracket X_0, X_1 \rrbracket$. -/
theorem geometricBivariate_mul_one_sub_X_mul_toMvPowerSeries {R : Type*} [CommRing R]
    (φ : R⟦X⟧) :
    geometricBivariate φ *
        (1 - X (1 : Fin 2) * PowerSeries.toMvPowerSeries (0 : Fin 2) φ) = 1 := by
  rw [mul_comm, one_sub_X_mul_toMvPowerSeries_mul_geometricBivariate]

end CommRing

end MvPowerSeries

namespace PowerSeries

/-! ### Univariate Lagrange diagonal series and algebraic Hautus–Klarner formulas -/

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The univariate Lagrange diagonal series $D_\phi(X) := \sum_{n=0}^\infty ([X^n]\phi(X)^n) X^n
\in R\llbracket X \rrbracket$ associated to $\phi \in R\llbracket X \rrbracket$. -/
noncomputable def lagrangeDiagonal (φ : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ coeff n (φ ^ n)

/-- Explicit unfolding formula for `PowerSeries.lagrangeDiagonal`. -/
theorem lagrangeDiagonal_def (φ : R⟦X⟧) :
    lagrangeDiagonal φ = PowerSeries.mk fun n ↦ coeff n (φ ^ n) := by rfl

@[simp, grind =]
theorem coeff_lagrangeDiagonal (n : ℕ) (φ : R⟦X⟧) :
    coeff n (lagrangeDiagonal φ) = coeff n (φ ^ n) := by
  rw [lagrangeDiagonal_def, coeff_mk]

@[simp, grind =]
theorem constantCoeff_lagrangeDiagonal (φ : R⟦X⟧) :
    constantCoeff (lagrangeDiagonal φ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lagrangeDiagonal, pow_zero,
    coeff_zero_eq_constantCoeff_apply, map_one]

@[simp]
theorem map_lagrangeDiagonal (f : R →+* S) (φ : R⟦X⟧) :
    (lagrangeDiagonal φ).map f = lagrangeDiagonal (φ.map f) := by
  ext n; simp [coeff_map, ← map_pow]

@[simp, grind =]
theorem diagonal_geometricBivariate_eq_lagrangeDiagonal (φ : R⟦X⟧) :
    MvPowerSeries.diagonal R (MvPowerSeries.geometricBivariate φ) = lagrangeDiagonal φ := by
  rw [MvPowerSeries.diagonal_geometricBivariate, lagrangeDiagonal_def]

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

private theorem map_derivative_eq {S : Type*} [CommRing S] (f : R →+* S) (g : R⟦X⟧) :
    PowerSeries.map f (d⁄dX g) = d⁄dX (PowerSeries.map f g) := by
  ext n; simp [coeff_derivative]

private theorem map_subst_eq {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {a : A⟦X⟧} (ha : HasSubst a) (p : A⟦X⟧) :
    PowerSeries.map f (p.subst a) = (PowerSeries.map f p).subst (PowerSeries.map f a) := by
  ext n; exact congrArg (coeff n) (map_subst ha (h := f) p)

private theorem lagrangeSeries_congr_eq {φ₁ φ₂ : R⟦X⟧} (h : φ₁ = φ₂)
    (h₁ : IsUnit (constantCoeff φ₁)) (h₂ : IsUnit (constantCoeff φ₂)) :
    lagrangeSeries φ₁ h₁ = lagrangeSeries φ₂ h₂ := by subst h; rfl

private theorem derivative_logOf_mul_self [Algebra ℚ R] {ψ : R⟦X⟧} (hψ : constantCoeff ψ = 1) :
    d⁄dX (logOf ψ) * ψ = d⁄dX ψ := by
  have hψ1 : HasSubst (ψ - 1) := .of_constantCoeff_zero' (by rw [map_sub, hψ, map_one, sub_self])
  have h1X : (1 + X : R⟦X⟧).subst (ψ - 1) = ψ := by
    rw [← coe_substAlgHom hψ1, map_add, map_one, coe_substAlgHom, subst_X hψ1, add_sub_cancel]
  have hunit : (d⁄dX (log R)).subst (ψ - 1) * ψ = 1 := by
    calc
      (d⁄dX (log R)).subst (ψ - 1) * ψ
        = (d⁄dX (log R)).subst (ψ - 1) * (1 + X : R⟦X⟧).subst (ψ - 1) := by nth_rw 2 [← h1X]
      _ = (d⁄dX (log R) * (1 + X)).subst (ψ - 1) := by rw [← coe_substAlgHom hψ1, map_mul]
      _ = (1 : R⟦X⟧).subst (ψ - 1) := by rw [derivative_log_mul_one_add_X]
      _ = 1 := by rw [← coe_substAlgHom hψ1, map_one]
  calc
    d⁄dX (logOf ψ) * ψ
      = ((d⁄dX (log R)).subst (ψ - 1) * d⁄dX (ψ - 1)) * ψ := by
          rw [logOf_eq, derivative_subst hψ1]
    _ = ((d⁄dX (log R)).subst (ψ - 1) * ψ) * d⁄dX ψ := by
          rw [map_sub, derivative_one, sub_zero]; ring
    _ = d⁄dX ψ := by rw [hunit, one_mul]

private theorem lagrangeDiagonal_mul_subst_eq_derivative_of_ratAlgebra [Algebra ℚ R]
    (ψ : R⟦X⟧) (hψ : constantCoeff ψ = 1) :
    lagrangeDiagonal ψ * ψ.subst (lagrangeSeries ψ (hψ ▸ isUnit_one)) =
      d⁄dX (lagrangeSeries ψ (hψ ▸ isUnit_one)) := by
  have hψu : IsUnit (constantCoeff ψ) := hψ ▸ isUnit_one
  let T : R⟦X⟧ := lagrangeSeries ψ hψu
  have hTs : HasSubst T := hasSubst_lagrangeSeries ψ hψu
  let g : R⟦X⟧ := logOf ψ
  have hgψ : d⁄dX g * ψ = d⁄dX ψ := derivative_logOf_mul_self hψ
  have hcoeff : ∀ n : ℕ, coeff n (d⁄dX (g.subst T)) = coeff (n + 1) (ψ ^ (n + 1)) := by
    intro n
    have hlb := nsmul_coeff_succ_subst_lagrangeSeries ψ g hψu n
    have hd1 : coeff n (d⁄dX (g.subst T)) = coeff n (d⁄dX g * ψ ^ (n + 1)) := by
      rw [coeff_derivative, mul_comm, ← Nat.cast_one, ← Nat.cast_add, ← nsmul_eq_mul, hlb]
    have hpow : d⁄dX (ψ ^ (n + 1)) = ((n + 1 : ℕ) : R⟦X⟧) * (d⁄dX g * ψ ^ (n + 1)) := by
      rw [derivative_pow, Nat.add_sub_cancel, ← hgψ]; ring
    have hmul : ((n + 1 : ℕ) : R) * coeff n (d⁄dX (g.subst T)) =
        ((n + 1 : ℕ) : R) * coeff (n + 1) (ψ ^ (n + 1)) := by
      calc
        ((n + 1 : ℕ) : R) * coeff n (d⁄dX (g.subst T))
          = coeff n (((n + 1 : ℕ) : R⟦X⟧) * (d⁄dX g * ψ ^ (n + 1))) := by
              rw [hd1, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]
        _ = coeff n (d⁄dX (ψ ^ (n + 1))) := by rw [← hpow]
        _ = ((n + 1 : ℕ) : R) * coeff (n + 1) (ψ ^ (n + 1)) := by
              rw [coeff_derivative, mul_comm, Nat.cast_add, Nat.cast_one]
    have hinv : algebraMap ℚ R (1 / (n + 1 : ℚ)) * ((n + 1 : ℕ) : R) = 1 := by
      rw [show ((n + 1 : ℕ) : R) = algebraMap ℚ R (n + 1 : ℚ) by simp, ← map_mul,
        one_div_mul_cancel (by positivity), map_one]
    calc
      coeff n (d⁄dX (g.subst T))
        = (algebraMap ℚ R (1 / (n + 1 : ℚ)) * ((n + 1 : ℕ) : R)) *
            coeff n (d⁄dX (g.subst T)) := by rw [hinv, one_mul]
      _ = algebraMap ℚ R (1 / (n + 1 : ℚ)) *
            (((n + 1 : ℕ) : R) * coeff (n + 1) (ψ ^ (n + 1))) := by rw [mul_assoc, hmul]
      _ = coeff (n + 1) (ψ ^ (n + 1)) := by rw [← mul_assoc, hinv, one_mul]
  have hdiag : lagrangeDiagonal ψ = 1 + X * d⁄dX (g.subst T) := by
    ext m
    cases m with
    | zero => simp
    | succ n =>
      have hn : n + 1 ≠ 0 := Nat.succ_ne_zero n
      rw [coeff_lagrangeDiagonal, map_add, coeff_one,
        ite_eq_right_iff.mpr fun h ↦ (hn h).elim, zero_add, coeff_succ_X_mul, hcoeff]
  have hchain : d⁄dX (g.subst T) * ψ.subst T = d⁄dX (ψ.subst T) := by
    calc
      d⁄dX (g.subst T) * ψ.subst T
        = ((d⁄dX g).subst T * ψ.subst T) * d⁄dX T := by rw [derivative_subst hTs]; ring
      _ = (d⁄dX g * ψ).subst T * d⁄dX T := by rw [← coe_substAlgHom hTs, map_mul]
      _ = d⁄dX (ψ.subst T) := by rw [hgψ, derivative_subst hTs]
  have hT_eq : d⁄dX T = ψ.subst T + X * d⁄dX (ψ.subst T) := by
    have h1 := congrArg (d⁄dX ·) (lagrangeSeries_eq_X_mul_subst ψ hψu)
    rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one, add_comm] at h1
    exact h1
  calc
    lagrangeDiagonal ψ * ψ.subst T
      = (1 + X * d⁄dX (g.subst T)) * ψ.subst T := by rw [hdiag]
    _ = ψ.subst T + X * (d⁄dX (g.subst T) * ψ.subst T) := by ring
    _ = ψ.subst T + X * d⁄dX (ψ.subst T) := by rw [hchain]
    _ = d⁄dX T := hT_eq.symm

private theorem lagrangeDiagonal_mul_subst_eq_derivative_of_constantCoeff_eq_one
    (φ : R⟦X⟧) (hφ1 : constantCoeff φ = 1) :
    lagrangeDiagonal φ * φ.subst (lagrangeSeries φ (hφ1 ▸ isUnit_one)) =
      d⁄dX (lagrangeSeries φ (hφ1 ▸ isUnit_one)) := by
  let Φ : (MvPolynomial ℕ ℤ)⟦X⟧ :=
    PowerSeries.mk fun r ↦ if r = 0 then 1 else MvPolynomial.X r
  have hΦ0 : constantCoeff Φ = 1 := by simp [Φ]
  have hΦ : IsUnit (constantCoeff Φ) := hΦ0 ▸ isUnit_one
  let ι : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hι_inj : Function.Injective ι :=
    MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hΦQ0 : constantCoeff (Φ.map ι) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hΦ0,
      map_one]
  have hQ := lagrangeDiagonal_mul_subst_eq_derivative_of_ratAlgebra (Φ.map ι) hΦQ0
  have hUniv : lagrangeDiagonal Φ * Φ.subst (lagrangeSeries Φ hΦ) =
      d⁄dX (lagrangeSeries Φ hΦ) := by
    refine PowerSeries.ext fun n ↦ hι_inj ?_
    have hn := congrArg (coeff n) hQ
    have hmap_lhs :
        (lagrangeDiagonal Φ * Φ.subst (lagrangeSeries Φ hΦ)).map ι =
          lagrangeDiagonal (Φ.map ι) *
            (Φ.map ι).subst (lagrangeSeries (Φ.map ι) (hΦQ0 ▸ isUnit_one)) := by
      rw [map_mul, map_lagrangeDiagonal, map_subst_eq ι (hasSubst_lagrangeSeries Φ hΦ) Φ,
        map_lagrangeSeries]
    have hmap_rhs : (d⁄dX (lagrangeSeries Φ hΦ)).map ι =
        d⁄dX (lagrangeSeries (Φ.map ι) (hΦQ0 ▸ isUnit_one)) := by
      rw [map_derivative_eq, map_lagrangeSeries]
    simpa only [← coeff_map, hmap_lhs, hmap_rhs] using hn
  let evalHom : MvPolynomial ℕ ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun r ↦ coeff r φ)
  have hΦ_eval : Φ.map evalHom = φ := by
    ext r
    rcases eq_or_ne r 0 with rfl | hr
    · simp [Φ, coeff_zero_eq_constantCoeff, hφ1]
    · simp [Φ, hr, evalHom]
  have hR := congrArg (PowerSeries.map evalHom) hUniv
  rw [map_mul, map_lagrangeDiagonal, map_subst_eq evalHom (hasSubst_lagrangeSeries Φ hΦ) Φ,
    map_lagrangeSeries, map_derivative_eq, map_lagrangeSeries] at hR
  have hL : lagrangeSeries (Φ.map evalHom)
      (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
          exact hΦ.map evalHom) = lagrangeSeries φ (hφ1 ▸ isUnit_one) :=
    lagrangeSeries_congr_eq hΦ_eval _ (hφ1 ▸ isUnit_one)
  rw [hL, hΦ_eval] at hR
  exact hR

private theorem derivative_rescale (a : R) (f : R⟦X⟧) :
    d⁄dX (rescale a f) = a • rescale a (d⁄dX f) := by
  ext n
  rw [coeff_derivative, coeff_rescale, coeff_smul, coeff_rescale, coeff_derivative, smul_eq_mul,
    pow_succ']
  ring

/-- **Algebraic Lagrange–Hautus–Klarner diagonal formula (derivative form).** Over any commutative
ring $R$, for every $\phi \in R\llbracket X \rrbracket$ with $\phi(0) \in R^\times$,
$D_\phi(X) \cdot \phi(T_\phi(X)) = T_\phi'(X)$. -/
theorem lagrangeDiagonal_mul_subst_eq_derivative_lagrangeSeries
    (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    lagrangeDiagonal φ * φ.subst (lagrangeSeries φ hφ) = d⁄dX (lagrangeSeries φ hφ) := by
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
  have hT₁_res : HasSubst (rescale (u : R) T₁) := .of_constantCoeff_zero' hT₁_res0
  have hT_eq : lagrangeSeries φ hφ = rescale (u : R) T₁ := by
    refine ((eq_lagrangeSeries_iff φ hφ).mpr ⟨hT₁_res0, ?_⟩).symm
    have h1 := congrArg (rescale (u : R)) (lagrangeSeries_eq_X_mul_subst φ₁ hφ₁)
    calc
      rescale (u : R) T₁ = rescale (u : R) X * rescale (u : R) (φ₁.subst T₁) := by
        simpa only [map_mul] using h1
      _ = (C (u : R) * X) * φ₁.subst (rescale (u : R) T₁) := by
        rw [hresc_subst]; simp [rescale_X]
      _ = X * ((u : R) • φ₁.subst (rescale (u : R) T₁)) := by rw [smul_eq_C_mul]; ring
      _ = X * φ.subst (rescale (u : R) T₁) := by rw [← subst_smul hT₁_res, ← hφ_eq]
  have hdiag_resc : lagrangeDiagonal φ = rescale (u : R) (lagrangeDiagonal φ₁) := by
    ext n
    rw [coeff_lagrangeDiagonal, coeff_rescale, coeff_lagrangeDiagonal, hφ_eq, smul_pow,
      coeff_smul, smul_eq_mul]
  have hsubst_resc : φ.subst (lagrangeSeries φ hφ) = (u : R) • rescale (u : R) (φ₁.subst T₁) := by
    rw [hT_eq, hresc_subst, ← subst_smul hT₁_res, ← hφ_eq]
  have hnorm := lagrangeDiagonal_mul_subst_eq_derivative_of_constantCoeff_eq_one φ₁ hφ₁0
  calc
    lagrangeDiagonal φ * φ.subst (lagrangeSeries φ hφ)
      = (u : R) • (rescale (u : R) (lagrangeDiagonal φ₁ * φ₁.subst T₁)) := by
          rw [hdiag_resc, hsubst_resc, map_mul, mul_smul_comm]
    _ = (u : R) • rescale (u : R) (d⁄dX T₁) := by rw [hnorm]
    _ = d⁄dX (lagrangeSeries φ hφ) := by rw [hT_eq, derivative_rescale]

/-- **Algebraic Lagrange–Hautus–Klarner diagonal formula (reciprocal parameter-derivative form).**
Over any commutative ring $R$, for every $\phi \in R\llbracket X \rrbracket$ with $\phi(0) \in
R^\times$, $D_\phi(X) \cdot \phi(T_\phi(X)) \cdot P_\phi'(T_\phi(X)) = 1$. -/
theorem lagrangeDiagonal_mul_subst_mul_derivative_lagrangeParam_eq_one
    (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    lagrangeDiagonal φ *
        (φ.subst (lagrangeSeries φ hφ) *
          (d⁄dX (lagrangeParam φ hφ)).subst (lagrangeSeries φ hφ)) = 1 := by
  have hTs : HasSubst (lagrangeSeries φ hφ) := hasSubst_lagrangeSeries φ hφ
  have hinv : d⁄dX (lagrangeSeries φ hφ) *
      (d⁄dX (lagrangeParam φ hφ)).subst (lagrangeSeries φ hφ) = 1 := by
    have h1 := congrArg (d⁄dX ·) (subst_lagrangeSeries_right φ hφ)
    rw [derivative_subst hTs, derivative_X, mul_comm] at h1
    exact h1
  rw [← mul_assoc, lagrangeDiagonal_mul_subst_eq_derivative_lagrangeSeries, hinv]

/-- Concrete specialization of `PowerSeries.lagrangeDiagonal` at $\phi(X) = 1 + X$: since
$[X^n](1 + X)^n = 1$ for all $n \in \mathbb{N}$, $D_{1 + X}(X) \cdot (1 - X) = 1$ over every
commutative ring $R$ (in particular over $\mathbb{Z}$). -/
theorem lagrangeDiagonal_one_add_X_mul_one_sub_X :
    lagrangeDiagonal (1 + X : R⟦X⟧) * (1 - X) = 1 := by
  have h1 : ∀ n : ℕ, coeff n ((1 + X : R⟦X⟧) ^ n) = 1 := fun n ↦ by
    have hpoly : (((1 + Polynomial.X : Polynomial R) ^ n : Polynomial R) : R⟦X⟧) =
        (1 + X : R⟦X⟧) ^ n := by simp
    rw [← hpoly, Polynomial.coeff_coe, add_comm (1 : Polynomial R),
      Polynomial.coeff_X_add_one_pow, Nat.choose_self, Nat.cast_one]
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_lagrangeDiagonal, h1]
  cases n with
  | zero => simp
  | succ m =>
    have hm : m + 1 ≠ 0 := Nat.succ_ne_zero m
    rw [mul_comm (lagrangeDiagonal _), coeff_succ_X_mul, coeff_lagrangeDiagonal, h1, sub_self,
      coeff_one, ite_eq_right_iff.mpr fun h ↦ (hm h).elim]

end CommRing

end PowerSeries

namespace Complex

/-! ### Complex-analytic Hautus–Klarner contour diagonal formula -/

private theorem continuousOn_finset_range_sum {S : Set ℂ} {f : ℕ → ℂ → ℂ}
    (hf : ∀ n : ℕ, ContinuousOn (f n) S) (N : ℕ) :
    ContinuousOn (fun t ↦ ∑ n ∈ Finset.range N, f n t) S := by
  induction N with
  | zero => simpa only [Finset.sum_range_zero] using continuousOn_const
  | succ N ih => exact (ih.add (hf N)).congr fun t _ ↦ Finset.sum_range_succ (fun n ↦ f n t) N

private theorem circleIntegral_finset_range_sum {R : ℝ} (hR : 0 ≤ R) {f : ℕ → ℂ → ℂ}
    (hf : ∀ n : ℕ, ContinuousOn (f n) (Metric.sphere (0 : ℂ) R)) (N : ℕ) :
    (∮ t in C(0, R), ∑ n ∈ Finset.range N, f n t) =
      ∑ n ∈ Finset.range N, ∮ t in C(0, R), f n t := by
  induction N with
  | zero => simp [circleIntegral]
  | succ N ih =>
    have hsum_cont := continuousOn_finset_range_sum hf N
    have heq : Set.EqOn (fun t ↦ ∑ n ∈ Finset.range (N + 1), f n t)
        (fun t ↦ (∑ n ∈ Finset.range N, f n t) + f N t) (Metric.sphere (0 : ℂ) R) :=
      fun t _ ↦ Finset.sum_range_succ (fun n ↦ f n t) N
    rw [circleIntegral.integral_congr hR heq,
      circleIntegral.integral_add (hsum_cont.circleIntegrable hR) ((hf N).circleIntegrable hR),
      ih, Finset.sum_range_succ]

/-- **Complex-analytic Hautus–Klarner contour diagonal formula (`HasSum` form).** If $R > 0$,
$t \mapsto \psi(z t)$ is complex differentiable on $\overline{B}(0, R)$, and $|\psi(z t)| < R$ for
all $|t| = R$, then the diagonal Taylor series $\sum_{n=0}^\infty \frac{1}{n!}
\frac{d^n}{dw^n}(\psi(w)^n)\big|_{w=0} z^n$ converges unconditionally to
$\frac{1}{2\pi i} \oint_{|t|=R} (t - \psi(z t))^{-1} \, dt$. -/
theorem hasSum_circleIntegral_geometric_diagonal {R : ℝ} (hR : 0 < R) {ψ : ℂ → ℂ} {z : ℂ}
    (hψ : DifferentiableOn ℂ (fun t ↦ ψ (z * t)) (Metric.closedBall 0 R))
    (hbound : ∀ t ∈ Metric.sphere (0 : ℂ) R, ‖ψ (z * t)‖ < R) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n (fun w ↦ ψ w ^ n) 0 / (n.factorial : ℂ)) * z ^ n)
      ((2 * Real.pi * I : ℂ)⁻¹ * ∮ t in C(0, R), (t - ψ (z * t))⁻¹) := by
  let S : Set ℂ := Metric.sphere (0 : ℂ) R
  have hS_ne : S.Nonempty := ⟨(R : ℂ), by simp [S, abs_of_pos hR]⟩
  have hψ_cont : ContinuousOn (fun t ↦ ψ (z * t)) S :=
    hψ.continuousOn.mono Metric.sphere_subset_closedBall
  obtain ⟨t₀, ht₀S, ht₀_max⟩ := (isCompact_sphere (0 : ℂ) R).exists_isMaxOn hS_ne
    ((continuous_norm.comp_continuousOn hψ_cont).div_const R)
  let r : ℝ := ‖ψ (z * t₀)‖ / R
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg _) hR.le
  have hr1 : r < 1 := (div_lt_one hR).mpr (hbound t₀ ht₀S)
  let f : ℕ → ℂ → ℂ := fun n t ↦ ψ (z * t) ^ n / t ^ (n + 1)
  have ht_ne : ∀ t ∈ S, t ≠ 0 := fun t ht h0 ↦ by
    have hnorm : ‖t‖ = R := by simpa [S] using ht
    rw [h0, norm_zero] at hnorm; linarith
  have hf_cont : ∀ n : ℕ, ContinuousOn (f n) S := fun n ↦
    (hψ_cont.pow n).div (continuousOn_id.pow (n + 1)) fun t ht ↦ pow_ne_zero (n + 1) (ht_ne t ht)
  have hf_bound : ∀ (n : ℕ) (t : ℂ), t ∈ S → ‖f n t‖ ≤ R⁻¹ * r ^ n := fun n t ht ↦ by
    have htnorm : ‖t‖ = R := by simpa [S] using ht
    calc
      ‖f n t‖ = ‖ψ (z * t)‖ ^ n / R ^ (n + 1) := by simp [f, norm_pow, htnorm]
      _ = R⁻¹ * (‖ψ (z * t)‖ / R) ^ n := by rw [div_pow, pow_succ']; field_simp [hR.ne']
      _ ≤ R⁻¹ * r ^ n :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hR.le) (ht₀_max ht) n)
          (inv_nonneg.mpr hR.le)
  have hptwise : Set.EqOn (fun t ↦ ∑' n : ℕ, f n t) (fun t ↦ (t - ψ (z * t))⁻¹) S := by
    intro t ht
    dsimp only
    have ht0 : t ≠ 0 := ht_ne t ht
    have htnorm : ‖t‖ = R := by simpa [S] using ht
    have hlt : ‖ψ (z * t) / t‖ < 1 := by
      rw [norm_div, htnorm]; exact (div_lt_one hR).mpr (hbound t ht)
    have hgeom := (hasSum_geometric_of_norm_lt_one hlt).mul_left t⁻¹
    have hfun : (fun n : ℕ ↦ t⁻¹ * (ψ (z * t) / t) ^ n) = fun n : ℕ ↦ f n t := by
      ext n; simp only [f, div_pow, pow_succ']; field_simp [ht0]
    have hsub : t * (1 - ψ (z * t) / t) = t - ψ (z * t) := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ ht0]
    rw [← hfun, hgeom.tsum_eq, ← mul_inv_rev, mul_comm (1 - ψ (z * t) / t), hsub]
  have hunif : TendstoUniformlyOn (fun N t ↦ ∑ n ∈ Finset.range N, f n t)
      (fun t ↦ (t - ψ (z * t))⁻¹) atTop S :=
    (tendstoUniformlyOn_tsum_nat ((summable_geometric_of_lt_one hr0 hr1).mul_left R⁻¹)
      hf_bound).congr_right hptwise
  have hcirc_lim := hunif.tendsto_circleIntegral_of_continuousOn hR.le
    (Filter.Eventually.of_forall (continuousOn_finset_range_sum hf_cont))
  have h2pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  let a : ℕ → ℂ := fun n ↦ (iteratedDeriv n (fun w ↦ ψ w ^ n) 0 / (n.factorial : ℂ)) * z ^ n
  have hterm : ∀ n : ℕ, (2 * Real.pi * I : ℂ)⁻¹ * (∮ t in C(0, R), f n t) = a n := fun n ↦ by
    have hψn : DifferentiableOn ℂ (fun t ↦ ψ (z * t) ^ n) (Metric.closedBall 0 R) :=
      fun t ht ↦ (hψ t ht).pow n
    have hcauchy := hψn.circleIntegral_one_div_sub_center_pow_smul hR n
    have hint_eq : (∮ t in C(0, R), f n t) =
        ∮ t in C(0, R), (1 / (t - 0) ^ (n + 1)) • (ψ (z * t) ^ n) :=
      circleIntegral.integral_congr hR.le fun t _ ↦ by simp [f, div_eq_inv_mul]
    have hiter : iteratedDeriv n (fun t ↦ ψ (z * t) ^ n) 0 =
        z ^ n * iteratedDeriv n (fun w ↦ ψ w ^ n) 0 := by
      simpa [smul_eq_mul] using
        congrFun (TauCeti.iteratedDeriv_comp_mul_left n z (fun w ↦ ψ w ^ n)) 0
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hint_eq, hcauchy, hiter, smul_eq_mul]
    simp only [a]; field_simp [h2pi_ne, hfac_ne]
  have ha_sum : Summable a := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hr0 hr1) fun n ↦ ?_
    rw [← hterm n, norm_mul, norm_inv, show ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi by
      simp [abs_of_pos Real.pi_pos]]
    have hint_le := circleIntegral.norm_integral_le_of_norm_le_const hR.le (hf_bound n)
    calc
      (2 * Real.pi)⁻¹ * ‖∮ t in C(0, R), f n t‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (R⁻¹ * r ^ n)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = r ^ n := by field_simp [Real.pi_ne_zero, hR.ne']
  refine ha_sum.hasSum_iff_tendsto_nat.mpr ((hcirc_lim.const_mul (2 * Real.pi * I : ℂ)⁻¹).congr
    fun N ↦ ?_)
  rw [circleIntegral_finset_range_sum hR.le hf_cont N, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ hterm n

/-- **Complex-analytic Hautus–Klarner contour diagonal formula (`tsum` form).** Under the
hypotheses of `Complex.hasSum_circleIntegral_geometric_diagonal`, the normalized circle integral
$\frac{1}{2\pi i} \oint_{|t|=R} (t - \psi(z t))^{-1} \, dt$ equals the diagonal Taylor series. -/
theorem circleIntegral_geometric_diagonal {R : ℝ} (hR : 0 < R) {ψ : ℂ → ℂ} {z : ℂ}
    (hψ : DifferentiableOn ℂ (fun t ↦ ψ (z * t)) (Metric.closedBall 0 R))
    (hbound : ∀ t ∈ Metric.sphere (0 : ℂ) R, ‖ψ (z * t)‖ < R) :
    (2 * Real.pi * I : ℂ)⁻¹ * (∮ t in C(0, R), (t - ψ (z * t))⁻¹) =
      ∑' n : ℕ, (iteratedDeriv n (fun w ↦ ψ w ^ n) 0 / (n.factorial : ℂ)) * z ^ n :=
  (hasSum_circleIntegral_geometric_diagonal hR hψ hbound).tsum_eq.symm

end Complex
