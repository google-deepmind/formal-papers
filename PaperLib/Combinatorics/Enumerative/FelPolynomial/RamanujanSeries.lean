module

public import PaperLib.Combinatorics.Enumerative.FelPolynomial.Basic
public import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Exp.Basic
import TauCeti.RingTheory.PowerSeries.Exp.CongruencePart
import TauCeti.RingTheory.PowerSeries.Exp.Derivative
import TauCeti.RingTheory.PowerSeries.Exp.Eval
import TauCeti.RingTheory.PowerSeries.Exp.HasseDeriv
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Basic
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Eval
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Frobenius
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Integrality
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Interpolation
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Polynomial
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Subst
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.PowerSeries.Exp.Transcendental
import TauCeti.RingTheory.PowerSeries.Exp.Trunc
import TauCeti.RingTheory.PowerSeries.Exp.Ultra.Coefficient
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Ramanujan's Formal $q$-Series $U_{2n}(q)$, $Y_n(q)$, and Eisenstein Logarithm

Formalizes Ramanujan's formal $q$-series, infinite-product factorizations, and Eisenstein
logarithmic expansion used in the universal Fel polynomial theory:

1. **Ramanujan's Formal Series**: $J_{2n+1}(q) := \sum_{k \ge 0} (-1)^k (2k+1)^{2n+1}
   q^{k(k+1)/2}$, $U_{2n}(q) := J(q)^{-1} J_{2n+1}(q)$, $\Omega(X) := \sum_{n \ge 0} U_{2n}(q)
   X^{2n}/(2n+1)!$, and $\sum_{n \ge 0} Y_n(q) X^n/n! := \exp(\theta(q)^2 X / 2)\Omega(X/2)$
   (reusing `PowerSeries.jacobiCubeSeries` and `PowerSeries.ramanujanPhi`), with explicit binomial
   expansion in terms of $\theta(q)$ and $U_{2k}(q)$.
2. **Infinite Products and Eisenstein Logarithm**: the divided hyperbolic sine
   `PaperLib.PowerSeries.dividedSinh`, infinite-product formulas for
   `PowerSeries.jacobiCubeSeries R` and `PaperLib.PowerSeries.ramanujanOmegaSeries R` in
   `PowerSeries.WithPiTopology` (both the exponential-factor form and the $\sinh^2 X$ form), and
   via the finite Jacobi triple product modulo $q^{M+1}$,
   $\log \Omega(X/2) = \sum_{m \ge 1} \frac{B_{2m}}{2m(2m)!} E_{2m}(q) X^{2m}$
   (reusing `TauCeti.divisorSumSeries`).

## Main definitions

* `PaperLib.PowerSeries.dividedSinh`: the divided hyperbolic sine series
  `sinh(X) / X = ∑_{n ≥ 0} X^{2n} / (2n + 1)!`.
* `PaperLib.PowerSeries.jacobiOddMomentSeries`: the odd-moment Jacobi triangular series
  `J_{2n+1}(q) = ∑_{k ≥ 0} (-1)^k (2k + 1)^{2n + 1} q^{k(k+1)/2}`.
* `PaperLib.PowerSeries.ramanujanUSeries`: Ramanujan's formal series
  `U_{2n}(q) = J(q)⁻¹ J_{2n+1}(q)`.
* `PaperLib.PowerSeries.ramanujanOmegaSeries`: the bivariate generating series
  `Ω(X) = ∑_{n ≥ 0} U_{2n}(q) X^{2n} / (2n + 1)!`.
* `PaperLib.PowerSeries.ramanujanYGenSeries`, `PaperLib.PowerSeries.ramanujanYSeries`:
  the exponential generating series `exp(θ(q)² X / 2) Ω(X / 2)` and its coefficients `Y_n(q)`.
* `PaperLib.PowerSeries.eisensteinSeriesQ`: the normalized Eisenstein formal `q`-series
  `E_{2m}(q) = 1 - (4m / B_{2m}) ∑_{N ≥ 1} σ_{2m-1}(N) q^N`.

## Main results

* `PaperLib.PowerSeries.map_logOf`, `PaperLib.PowerSeries.logOf_rescale_exp`: functoriality of
  formal logarithm and logarithm of rescaled exponential series.
* `PaperLib.PowerSeries.X_mul_dividedSinh_eq_sinh`,
  `PaperLib.PowerSeries.rescale_two_dividedExp_mul_rescale_neg_one_exp`: algebraic identities
  relating `dividedSinh`, `sinh`, and `dividedExp`.
* `PaperLib.PowerSeries.ramanujanYSeries_eq_sum`: explicit binomial expansion of `Y_n(q)` in terms
  of `θ(q)` and `U_{2k}(q)`.
* `PaperLib.PowerSeries.jacobiCubeSeries_eq_tprod`: infinite-product formula
  `J(q) = ∏_{j ≥ 1} (1 - q^j)^3`.
* `PaperLib.PowerSeries.ramanujanOmegaSeries_eq_dividedSinh_mul_tprod`,
  `PaperLib.PowerSeries.ramanujanOmegaSeries_eq_dividedSinh_mul_tprod_sinh`: infinite-product
  formulas for `Ω(X)` in exponential-factor and `sinh^2 X` forms.
* `PaperLib.PowerSeries.logOf_rescale_half_ramanujanOmegaSeries`: Eisenstein logarithmic expansion
  of `Ω(X / 2)`.
* `PaperLib.PowerSeries.coeff_one_ramanujanUSeries_one`: non-vanishing linear coefficient witness
  for `U_2(q)`.

## References

* D. Zagier, *Elliptic Modular Forms and Their Applications*, in *The 1-2-3 of Modular Forms*,
  Springer-Verlag, Berlin, 2008, `doi:10.1007/978-3-540-74119-0_1`.
* B. C. Berndt, *Analytic Eisenstein series, theta-functions, and series relations in the spirit of
  Ramanujan*, Journal für die reine und angewandte Mathematik **303/304** (1978), 332–365,
  `doi:10.1515/crll.1978.303-304.332`.
* B. Y. Rubinstein and L. G. Fel, *Restricted partition functions as Bernoulli and Eulerian
  polynomials of higher order*, The Ramanujan Journal **11** (2006), 331–347,
  `doi:10.1007/s11139-006-8479-5`.
* T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, Springer-Verlag,
  New York, 1990, `doi:10.1007/978-1-4612-0999-7`.
* G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9780511608650`.
* Evan Chen, Chris Cummins, GSM, Dejan Grubisic, Leopold Haller, et al., *Fel's Conjecture on
  Syzygies of Numerical Semigroups*, arXiv:2602.03716 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat PowerSeries

namespace PaperLib.PowerSeries

open _root_.PowerSeries

/-! ### Part 1: Ramanujan's Formal Series `U_{2n}(q)`, `Ω(X)`, and `Y_n(q)` -/

section Helpers

/-- Ring homomorphisms between commutative `ℚ`-algebras commute with `PowerSeries.logOf`. -/
theorem map_logOf {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (g : A →+* B) {f : A⟦X⟧} (hf : constantCoeff f = 1) : map g (logOf f) = logOf (map g f) :=
  _root_.PowerSeries.map_logOf g hf

private lemma sqrt_eight_mul_tri_add_one (k : ℕ) :
    Nat.sqrt (8 * (k * (k + 1) / 2) + 1) = 2 * k + 1 := by
  have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  rw [show 8 * (k * (k + 1) / 2) + 1 = (2 * k + 1) * (2 * k + 1) by nlinarith, Nat.sqrt_eq]

private lemma tri_injective : Function.Injective fun k : ℕ ↦ k * (k + 1) / 2 := fun a b h ↦ by
  have h1 := congrArg (fun m ↦ Nat.sqrt (8 * m + 1)) h
  rw [sqrt_eight_mul_tri_add_one, sqrt_eight_mul_tri_add_one] at h1; omega

private lemma sum_range_eq_sum_even {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M)
    (hf : ∀ j, f (2 * j + 1) = 0) :
    (∑ i ∈ Finset.range (m + 1), f i) = ∑ k ∈ Finset.range (m / 2 + 1), f (2 * k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [show (r + r + 1) / 2 = r by omega, show (r + r) / 2 = r by omega,
        show r + r + 1 = 2 * r + 1 by omega, hf r, add_zero]
    · rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega, show (2 * r + 1) / 2 = r by omega]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega]

private lemma binomial_half_rat {n k : ℕ} (hk : 2 * k ≤ n) :
    (n ! : ℚ) * ((1 / 2 : ℚ) ^ (n - 2 * k) * (1 / ((n - 2 * k)! : ℚ))) *
        ((1 / 2 : ℚ) ^ (2 * k) * (1 / ((2 * k + 1)! : ℚ))) =
      (1 / ((2 : ℚ) ^ n * (n + 1 : ℚ))) * ((n + 1).choose (2 * k + 1) : ℚ) := by
  have hpow : (1 / 2 : ℚ) ^ (n - 2 * k) * (1 / 2 : ℚ) ^ (2 * k) = 1 / (2 : ℚ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hk, one_div_pow]
  have hch : ((n + 1)! : ℚ) =
      ((n + 1).choose (2 * k + 1) : ℚ) * ((2 * k + 1)! : ℚ) * ((n - 2 * k)! : ℚ) := by
    rw [show n - 2 * k = n + 1 - (2 * k + 1) by omega]
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (by omega : 2 * k + 1 ≤ n + 1)).symm
  have hfac : ((n + 1)! : ℚ) = (n + 1 : ℚ) * (n ! : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  calc _ = ((1 / 2 : ℚ) ^ (n - 2 * k) * (1 / 2 : ℚ) ^ (2 * k)) *
          ((n ! : ℚ) / (((2 * k + 1)! : ℚ) * ((n - 2 * k)! : ℚ))) := by ring
    _ = _ := by rw [hpow]; field_simp; linear_combination hch - hfac

/-- Formal logarithm of `rescale c (exp A)` is `C c * X`. -/
theorem logOf_rescale_exp {A : Type*} [CommRing A] [Algebra ℚ A] (c : A) :
    logOf (rescale c (exp A)) = C c * X := by
  let s : ℕ → A := fun n ↦ if n = 1 then c else 0
  rw [← (show (mk fun n ↦ (n : ℚ)⁻¹ • s n) = C c * X by ext (_ | _ | n) <;> simp [s]),
    logOf_eq_mk_iff (by simp),
    show (mk fun n ↦ s (n + 1)) = C c by ext (_ | n) <;> simp [s], derivative_rescale,
    derivative_exp]

end Helpers

section DividedSinh

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The **divided hyperbolic sine power series**
`sinh(X) / X = ∑_{n ≥ 0} X^{2n} / (2n + 1)!` over a commutative `ℚ`-algebra `R`. -/
noncomputable def dividedSinh : R⟦X⟧ :=
  mk fun n ↦ if Even n then algebraMap ℚ R (1 / ((n + 1)! : ℚ)) else 0

variable {R}

/-- Definitional expansion of `PaperLib.PowerSeries.dividedSinh`. -/
theorem dividedSinh_def :
    dividedSinh R = mk fun n ↦ if Even n then algebraMap ℚ R (1 / ((n + 1)! : ℚ)) else 0 := by
  rw [dividedSinh]

@[simp, grind =]
theorem coeff_dividedSinh (n : ℕ) :
    coeff n (dividedSinh R) = if Even n then algebraMap ℚ R (1 / ((n + 1)! : ℚ)) else 0 := by
  rw [dividedSinh_def, coeff_mk]

@[simp, grind =]
theorem constantCoeff_dividedSinh : constantCoeff (dividedSinh R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_dividedSinh]; simp

/-- The divided hyperbolic sine series has constant coefficient `1`, hence is a unit in `R⟦X⟧`. -/
theorem isUnit_dividedSinh : IsUnit (dividedSinh R) :=
  isUnit_iff_constantCoeff.mpr (by simp)

@[simp]
theorem map_dividedSinh {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    map f (dividedSinh R) = dividedSinh S := by
  ext n; rw [coeff_map, coeff_dividedSinh, coeff_dividedSinh]
  split_ifs <;> simp [RingHom.map_rat_algebraMap]

variable (R) in
/-- Multiplying the divided hyperbolic sine series by `X` recovers `PowerSeries.sinh R`. -/
theorem X_mul_dividedSinh_eq_sinh : X * dividedSinh R = sinh R := by
  ext (_ | n)
  · simp
  · rw [coeff_succ_X_mul, coeff_dividedSinh, coeff_sinh]; simp only [Nat.even_iff, Nat.odd_iff]
    split_ifs with h1 h2 h2 <;> first | rfl | omega

variable (R) in
/-- Identity `dividedExp(2X) * exp(-X) = sinh(X) / X`. -/
theorem rescale_two_dividedExp_mul_rescale_neg_one_exp :
    rescale (2 : R) (dividedExp R) * rescale (-1 : R) (exp R) = dividedSinh R := by
  refine X_mul_cancel ?_
  have h2half : C (algebraMap ℚ R (1 / 2)) * C (2 : R) = 1 := by
    rw [← map_mul, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul,
      show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one, map_one]
  have hLHS : X * (rescale (2 : R) (dividedExp R) * rescale (-1 : R) (exp R)) =
      C (algebraMap ℚ R (1 / 2)) * ((rescale (2 : R) (X * dividedExp R)) *
        rescale (-1 : R) (exp R)) := by
    rw [map_mul, rescale_X]
    calc X * (rescale (2 : R) (dividedExp R) * rescale (-1 : R) (exp R))
        = (C (algebraMap ℚ R (1 / 2)) * C (2 : R)) * X *
            (rescale (2 : R) (dividedExp R) * rescale (-1 : R) (exp R)) := by rw [h2half, one_mul]
      _ = C (algebraMap ℚ R (1 / 2)) *
            (C (2 : R) * X * rescale (2 : R) (dividedExp R) * rescale (-1 : R) (exp R)) := by ring
  rw [hLHS, X_mul_dividedExp_eq_exp_sub_one, map_sub, map_one, sub_mul, one_mul,
    exp_mul_exp_eq_exp_add, show (2 : R) + (-1 : R) = 1 by ring, rescale_one,
    RingHom.id_apply, X_mul_dividedSinh_eq_sinh, sinh_def]; rfl

end DividedSinh

section RamanujanSeriesDefs

variable (R : Type*) [CommRing R]

/-- The odd-moment Jacobi triangular series
`∑_{k ≥ 0} (-1)^k (2k + 1)^{2n + 1} X^{k(k+1)/2}` in `R⟦X⟧`. -/
noncomputable def jacobiOddMomentSeries (n : ℕ) : R⟦X⟧ :=
  mk fun m ↦
    let k := (Nat.sqrt (8 * m + 1) - 1) / 2
    if k * (k + 1) / 2 = m then (-1 : R) ^ k * (2 * k + 1 : R) ^ (2 * n + 1) else 0

/-- Definitional expansion of `PaperLib.PowerSeries.jacobiOddMomentSeries`. -/
theorem jacobiOddMomentSeries_def (n : ℕ) :
    jacobiOddMomentSeries R n =
      mk fun m ↦
        let k := (Nat.sqrt (8 * m + 1) - 1) / 2
        if k * (k + 1) / 2 = m then (-1 : R) ^ k * (2 * k + 1 : R) ^ (2 * n + 1) else 0 := by
  rw [jacobiOddMomentSeries]

/-- Coefficient extraction for `PaperLib.PowerSeries.jacobiOddMomentSeries`. -/
theorem coeff_jacobiOddMomentSeries (n m : ℕ) :
    coeff m (jacobiOddMomentSeries R n) =
      let k := (Nat.sqrt (8 * m + 1) - 1) / 2
      if k * (k + 1) / 2 = m then (-1 : R) ^ k * (2 * k + 1 : R) ^ (2 * n + 1) else 0 := by
  rw [jacobiOddMomentSeries_def, coeff_mk]

/-- Coefficient of `jacobiOddMomentSeries R n` at the `k`-th triangular number `k(k + 1)/2`. -/
@[simp, grind =]
theorem coeff_jacobiOddMomentSeries_tri (n k : ℕ) :
    coeff (k * (k + 1) / 2) (jacobiOddMomentSeries R n) =
      (-1 : R) ^ k * (2 * k + 1 : R) ^ (2 * n + 1) := by
  rw [coeff_jacobiOddMomentSeries]; dsimp only
  rw [sqrt_eight_mul_tri_add_one, show (2 * k + 1 - 1) / 2 = k by omega, ite_eq_left rfl]

/-- Vanishing of non-triangular coefficients of `jacobiOddMomentSeries R n`. -/
theorem coeff_jacobiOddMomentSeries_eq_zero (n : ℕ) {m : ℕ}
    (hm : ∀ k : ℕ, k * (k + 1) / 2 ≠ m) : coeff m (jacobiOddMomentSeries R n) = 0 := by
  rw [coeff_jacobiOddMomentSeries]; dsimp only; exact ite_eq_right (hm _)

@[simp, grind =]
theorem constantCoeff_jacobiOddMomentSeries (n : ℕ) :
    constantCoeff (jacobiOddMomentSeries R n) = 1 := by
  simpa using coeff_jacobiOddMomentSeries_tri R n 0

@[simp, grind =]
theorem jacobiOddMomentSeries_zero : jacobiOddMomentSeries R 0 = jacobiCubeSeries R := by
  ext m; rw [coeff_jacobiOddMomentSeries, coeff_jacobiCubeSeries]
  simp only [mul_zero, zero_add, pow_one]

/-- **Ramanujan's formal series**
`U_{2n}(q) := J(q)⁻¹ * ∑_{k ≥ 0} (-1)^k (2k + 1)^{2n + 1} q^{k(k+1)/2}` in `R⟦X⟧`. -/
noncomputable def ramanujanUSeries (n : ℕ) : R⟦X⟧ :=
  Ring.inverse (jacobiCubeSeries R) * jacobiOddMomentSeries R n

/-- Definitional expansion of `PaperLib.PowerSeries.ramanujanUSeries`. -/
theorem ramanujanUSeries_def (n : ℕ) :
    ramanujanUSeries R n = Ring.inverse (jacobiCubeSeries R) * jacobiOddMomentSeries R n := by
  rw [ramanujanUSeries]

@[simp]
theorem jacobiCubeSeries_mul_ramanujanUSeries (n : ℕ) :
    jacobiCubeSeries R * ramanujanUSeries R n = jacobiOddMomentSeries R n := by
  rw [ramanujanUSeries_def, ← mul_assoc, Ring.mul_inverse_cancel _ (isUnit_jacobiCubeSeries R),
    one_mul]

@[simp, grind =]
theorem ramanujanUSeries_zero : ramanujanUSeries R 0 = 1 := by
  rw [ramanujanUSeries_def, jacobiOddMomentSeries_zero,
    Ring.inverse_mul_cancel _ (isUnit_jacobiCubeSeries R)]

@[simp, grind =]
theorem constantCoeff_ramanujanUSeries (n : ℕ) : constantCoeff (ramanujanUSeries R n) = 1 := by
  simpa only [map_mul, constantCoeff_jacobiCubeSeries, one_mul,
    constantCoeff_jacobiOddMomentSeries] using
    congrArg constantCoeff (jacobiCubeSeries_mul_ramanujanUSeries R n)

open scoped _root_.PowerSeries.WithPiTopology in
/-- **Infinite product formula for Jacobi's cube series**:
`J(q) = ∏_{j ≥ 1} (1 - q^j)^3` in `R⟦X⟧` with `PowerSeries.WithPiTopology`. -/
theorem jacobiCubeSeries_eq_tprod [TopologicalSpace R] [T2Space R] :
    jacobiCubeSeries R = ∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + 1)) ^ 3 := by
  have hhas : HasProd (fun j : ℕ ↦ (1 - (X : R⟦X⟧) ^ (j + 1)) ^ 3) (jacobiCubeSeries R) := by
    rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]; intro n
    have hfilt : ∀ᶠ s in Filter.atTop, ∀ m ≤ n,
        coeff m (∏ j ∈ s, (1 - (X : R⟦X⟧) ^ (j + 1))) = coeff m (pentagonalSeries R) :=
      ((Finset.range (n + 1)).eventually_all.mpr
        fun m _ ↦ coeff_prod_one_sub_X_pow_eventually_eq R m).mono
        fun _ hs m hm ↦ hs m (Finset.mem_range.mpr (by omega))
    refine tendsto_nhds_of_eventually_eq (hfilt.mono fun s hs ↦ ?_)
    rw [← pentagonalSeries_cube_eq_jacobiCubeSeries, Finset.prod_pow, pow_three, pow_three,
      coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp1 : p.1 ≤ n := Finset.HasAntidiagonal.antidiagonal.fst_le hp
    have hp2 : p.2 ≤ n := Finset.HasAntidiagonal.antidiagonal.snd_le hp
    rw [hs p.1 hp1, coeff_mul, coeff_mul]; congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq1 : q.1 ≤ p.2 := Finset.HasAntidiagonal.antidiagonal.fst_le hq
    have hq2 : q.2 ≤ p.2 := Finset.HasAntidiagonal.antidiagonal.snd_le hq
    rw [hs q.1 (hq1.trans hp2), hs q.2 (hq2.trans hp2)]
  exact hhas.tprod_eq.symm

end RamanujanSeriesDefs

section RamanujanSeriesMap

@[simp]
theorem map_jacobiOddMomentSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    map f (jacobiOddMomentSeries R n) = jacobiOddMomentSeries S n := by
  ext m; rw [coeff_map, coeff_jacobiOddMomentSeries, coeff_jacobiOddMomentSeries]; dsimp only
  split_ifs
  · simp only [map_mul, map_pow, map_neg, map_one, map_add, map_ofNat, map_natCast]
  · exact map_zero f

@[simp]
theorem map_ramanujanUSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    map f (ramanujanUSeries R n) = ramanujanUSeries S n := by
  refine (isUnit_jacobiCubeSeries S).mul_left_cancel ?_
  have hJ : map f (jacobiCubeSeries R) = jacobiCubeSeries S := by
    rw [← jacobiOddMomentSeries_zero, ← jacobiOddMomentSeries_zero, map_jacobiOddMomentSeries]
  conv_lhs => rw [← hJ]
  rw [← map_mul, jacobiCubeSeries_mul_ramanujanUSeries, map_jacobiOddMomentSeries,
    jacobiCubeSeries_mul_ramanujanUSeries]

end RamanujanSeriesMap

section RamanujanOmegaAndY

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The bivariate generating series
`Ω(X) := ∑_{n ≥ 0} U_{2n}(q) X^{2n} / (2n + 1)!` in `(R⟦X⟧)⟦X⟧`. -/
noncomputable def ramanujanOmegaSeries : (R⟦X⟧)⟦X⟧ :=
  mk fun k ↦
    if Even k then C (algebraMap ℚ R (1 / ((k + 1)! : ℚ))) * ramanujanUSeries R (k / 2) else 0

/-- Definitional expansion of `PaperLib.PowerSeries.ramanujanOmegaSeries`. -/
theorem ramanujanOmegaSeries_def :
    ramanujanOmegaSeries R =
      mk fun k ↦
        if Even k then C (algebraMap ℚ R (1 / ((k + 1)! : ℚ))) * ramanujanUSeries R (k / 2)
        else 0 := by rw [ramanujanOmegaSeries]

@[simp, grind =]
theorem coeff_ramanujanOmegaSeries (k : ℕ) :
    coeff k (ramanujanOmegaSeries R) =
      if Even k then C (algebraMap ℚ R (1 / ((k + 1)! : ℚ))) * ramanujanUSeries R (k / 2)
      else 0 := by rw [ramanujanOmegaSeries_def, coeff_mk]

@[grind =]
theorem coeff_ramanujanOmegaSeries_two_mul (n : ℕ) :
    coeff (2 * n) (ramanujanOmegaSeries R) =
      C (algebraMap ℚ R (1 / ((2 * n + 1)! : ℚ))) * ramanujanUSeries R n := by
  rw [coeff_ramanujanOmegaSeries, ite_eq_left (even_two_mul n), show 2 * n / 2 = n by omega]

@[grind =]
theorem coeff_ramanujanOmegaSeries_two_mul_add_one (n : ℕ) :
    coeff (2 * n + 1) (ramanujanOmegaSeries R) = 0 := by
  rw [coeff_ramanujanOmegaSeries, ite_eq_right (Nat.not_even_two_mul_add_one n)]

@[simp, grind =]
theorem constantCoeff_ramanujanOmegaSeries : constantCoeff (ramanujanOmegaSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, show (0 : ℕ) = 2 * 0 by rfl,
    coeff_ramanujanOmegaSeries_two_mul]; simp

/-- Exponential generating series of Ramanujan's sequence `Y_n(q)`:
`exp((θ(q)² / 2) X) * Ω(X / 2)` in `(R⟦X⟧)⟦X⟧`. -/
noncomputable def ramanujanYGenSeries : (R⟦X⟧)⟦X⟧ :=
  rescale (C (algebraMap ℚ R (1 / 2)) * ramanujanPhi R ^ 2) (exp (R⟦X⟧)) *
    rescale (C (algebraMap ℚ R (1 / 2))) (ramanujanOmegaSeries R)

/-- Definitional expansion of `PaperLib.PowerSeries.ramanujanYGenSeries`. -/
theorem ramanujanYGenSeries_def :
    ramanujanYGenSeries R =
      rescale (C (algebraMap ℚ R (1 / 2)) * ramanujanPhi R ^ 2) (exp (R⟦X⟧)) *
        rescale (C (algebraMap ℚ R (1 / 2))) (ramanujanOmegaSeries R) := by
  rw [ramanujanYGenSeries]

@[simp, grind =]
theorem constantCoeff_ramanujanYGenSeries : constantCoeff (ramanujanYGenSeries R) = 1 := by
  rw [ramanujanYGenSeries_def, map_mul, constantCoeff_rescale, constantCoeff_exp,
    constantCoeff_rescale, constantCoeff_ramanujanOmegaSeries, one_mul]

/-- **Ramanujan's formal series `Y_n(q)`**: `n! · [Xⁿ] (exp(θ(q)² X / 2) Ω(X / 2))` in `R⟦X⟧`. -/
noncomputable def ramanujanYSeries (n : ℕ) : R⟦X⟧ :=
  C (algebraMap ℚ R (n ! : ℚ)) * coeff n (ramanujanYGenSeries R)

/-- Definitional expansion of `PaperLib.PowerSeries.ramanujanYSeries`. -/
theorem ramanujanYSeries_def (n : ℕ) :
    ramanujanYSeries R n = C (algebraMap ℚ R (n ! : ℚ)) * coeff n (ramanujanYGenSeries R) := by
  rw [ramanujanYSeries]

@[simp, grind =]
theorem ramanujanYSeries_zero : ramanujanYSeries R 0 = 1 := by
  rw [ramanujanYSeries_def, coeff_zero_eq_constantCoeff, constantCoeff_ramanujanYGenSeries]; simp

/-- **Explicit binomial expansion of `Y_n(q)`**: for every `n : ℕ`,
`Y_n(q) = (1 / (2^n (n + 1))) * ∑_{k = 0}^{⌊n/2⌋} (n + 1).choose (2k + 1) θ(q)^{2n - 4k} U_{2k}(q)`.
-/
theorem ramanujanYSeries_eq_sum (n : ℕ) :
    ramanujanYSeries R n =
      C (algebraMap ℚ R (1 / ((2 : ℚ) ^ n * (n + 1 : ℚ)))) *
        ∑ k ∈ Finset.range (n / 2 + 1),
          C (algebraMap ℚ R (((n + 1).choose (2 * k + 1) : ℚ))) *
            ramanujanPhi R ^ (2 * n - 4 * k) * ramanujanUSeries R k := by
  rw [ramanujanYSeries_def, ramanujanYGenSeries_def,
    mul_comm (rescale (C (algebraMap ℚ R (1 / 2)) * ramanujanPhi R ^ 2) (exp (R⟦X⟧))),
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_eq_sum_even n _ (fun j ↦ by
      dsimp only; rw [coeff_rescale, coeff_ramanujanOmegaSeries_two_mul_add_one, mul_zero,
        zero_mul]),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
  dsimp only
  rw [coeff_rescale, coeff_ramanujanOmegaSeries_two_mul, coeff_rescale, coeff_exp,
    show algebraMap ℚ (R⟦X⟧) (1 / ((n - 2 * k)! : ℚ)) =
      C (algebraMap ℚ R (1 / ((n - 2 * k)! : ℚ))) from by
        rw [IsScalarTower.algebraMap_apply ℚ R (R⟦X⟧)]; rfl,
    mul_pow, ← pow_mul, show 2 * (n - 2 * k) = 2 * n - 4 * k by omega,
    ← map_pow, ← map_pow, ← map_pow, ← map_pow]
  calc _ = C (algebraMap ℚ R ((n ! : ℚ) * ((1 / 2 : ℚ) ^ (n - 2 * k) * (1 / ((n - 2 * k)! : ℚ))) *
          ((1 / 2 : ℚ) ^ (2 * k) * (1 / ((2 * k + 1)! : ℚ))))) *
          ramanujanPhi R ^ (2 * n - 4 * k) * ramanujanUSeries R k := by simp only [map_mul]; ring
    _ = _ := by rw [binomial_half_rat hk_le]; simp only [map_mul]; ring

end RamanujanOmegaAndY

section RamanujanOmegaMap

@[simp]
theorem map_ramanujanOmegaSeries {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S]
    [Algebra ℚ S] (f : R →+* S) :
    map (map f) (ramanujanOmegaSeries R) = ramanujanOmegaSeries S := by
  ext k; rw [coeff_map, coeff_ramanujanOmegaSeries, coeff_ramanujanOmegaSeries]
  split_ifs <;> simp [RingHom.map_rat_algebraMap]

end RamanujanOmegaMap

/-! ### Part 2: Normalized Eisenstein Series, Product Formulas, and the Logarithm of `Ω(X / 2)` -/

section EisensteinLogarithm

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The **normalized Eisenstein formal `q`-series** of weight `2m` (`m ≥ 1`):
`E_{2m}(q) = 1 - (4m / B_{2m}) ∑_{N ≥ 1} σ_{2m-1}(N) q^N` in `R⟦X⟧`, with `E_0(q) = 1`. -/
noncomputable def eisensteinSeriesQ (m : ℕ) : R⟦X⟧ :=
  if m = 0 then 1
  else 1 - C (algebraMap ℚ R (4 * (m : ℚ) / bernoulli (2 * m))) *
    (TauCeti.divisorSumSeries (2 * m - 1) : R⟦X⟧)

/-- Definitional expansion of `PaperLib.PowerSeries.eisensteinSeriesQ`. -/
theorem eisensteinSeriesQ_def (m : ℕ) :
    eisensteinSeriesQ R m =
      if m = 0 then 1
      else 1 - C (algebraMap ℚ R (4 * (m : ℚ) / bernoulli (2 * m))) *
        (TauCeti.divisorSumSeries (2 * m - 1) : R⟦X⟧) := by rw [eisensteinSeriesQ]

@[simp, grind =]
theorem eisensteinSeriesQ_zero : eisensteinSeriesQ R 0 = 1 := by
  rw [eisensteinSeriesQ_def, ite_eq_left rfl]

/-- Expansion of `eisensteinSeriesQ R m` for `0 < m` in terms of `TauCeti.divisorSumSeries`. -/
theorem eisensteinSeriesQ_of_pos {m : ℕ} (hm : 0 < m) :
    eisensteinSeriesQ R m =
      1 - C (algebraMap ℚ R (4 * (m : ℚ) / bernoulli (2 * m))) *
        (TauCeti.divisorSumSeries (2 * m - 1) : R⟦X⟧) := by
  rw [eisensteinSeriesQ_def, ite_eq_right (Nat.ne_of_gt hm)]

@[simp, grind =]
theorem constantCoeff_eisensteinSeriesQ (m : ℕ) : constantCoeff (eisensteinSeriesQ R m) = 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [eisensteinSeriesQ_of_pos R (Nat.pos_of_ne_zero hm), map_sub, map_one, map_mul,
      TauCeti.constantCoeff_divisorSumSeries, mul_zero, sub_zero]

/-- Positive-degree coefficients of `eisensteinSeriesQ R m` for `0 < m`. -/
theorem coeff_eisensteinSeriesQ_of_pos {m N : ℕ} (hm : 0 < m) (hN : 0 < N) :
    coeff N (eisensteinSeriesQ R m) =
      -algebraMap ℚ R (4 * (m : ℚ) / bernoulli (2 * m)) *
        (ArithmeticFunction.sigma (2 * m - 1) N : R) := by
  rw [eisensteinSeriesQ_of_pos R hm, map_sub, coeff_one, ite_eq_right (Nat.ne_of_gt hN),
    zero_sub, coeff_C_mul, TauCeti.coeff_divisorSumSeries]; ring

end EisensteinLogarithm

section EisensteinSeriesMap

@[simp]
theorem map_eisensteinSeriesQ {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (m : ℕ) : map f (eisensteinSeriesQ R m) = eisensteinSeriesQ S m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [eisensteinSeriesQ_of_pos R (Nat.pos_of_ne_zero hm),
      eisensteinSeriesQ_of_pos S (Nat.pos_of_ne_zero hm), map_sub, map_one, map_mul, map_C,
      RingHom.map_rat_algebraMap]
    congr 2; ext N
    rw [coeff_map, TauCeti.coeff_divisorSumSeries, TauCeti.coeff_divisorSumSeries, map_natCast]

end EisensteinSeriesMap

section EisensteinLogProofs

private lemma bernoulli_two_mul_ne_zero {m : ℕ} (hm : m ≠ 0) : bernoulli (2 * m) ≠ 0 := by
  intro h0; have hz := riemannZeta_two_mul_nat hm; rw [h0, Rat.cast_zero, mul_zero, zero_div] at hz
  have hre : (1 : ℝ) < (2 * (m : ℂ)).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat,
      Complex.natCast_im, mul_zero, sub_zero]
    have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    linarith
  exact riemannZeta_ne_zero_of_one_lt_re hre hz

private lemma rescale_exp_pow {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) (m : ℕ) :
    rescale a (exp A) ^ m = rescale ((m : A) * a) (exp A) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, exp_mul_exp_eq_exp_add]
    exact congrArg (fun x ↦ rescale x (exp A)) (by push_cast; ring)

private lemma coeff_eq_of_mk_span_X_pow_eq {M : ℕ} {a b : ℚ⟦X⟧}
    (h : Ideal.Quotient.mk (Ideal.span {(X : ℚ⟦X⟧) ^ (M + 1)}) a =
      Ideal.Quotient.mk (Ideal.span {(X : ℚ⟦X⟧) ^ (M + 1)}) b) : coeff M a = coeff M b := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have h0 : coeff M (a - b) = 0 := by rw [hc, coeff_X_pow_mul', ite_eq_right (by omega)]
  exact sub_eq_zero.mp (by rwa [map_sub] at h0)

private lemma quot_mk_eq_sum_range {M : ℕ} (f : ℚ⟦X⟧) :
    let I : Ideal ℚ⟦X⟧ := Ideal.span {(X : ℚ⟦X⟧) ^ (M + 1)}
    let π : ℚ⟦X⟧ →+* ℚ⟦X⟧ ⧸ I := Ideal.Quotient.mk I
    π f = ∑ n ∈ Finset.range (M + 1), algebraMap ℚ (ℚ⟦X⟧ ⧸ I) (coeff n f) * (π X) ^ n := by
  intro I π
  have hdiff : f - ∑ n ∈ Finset.range (M + 1), C (coeff n f) * (X : ℚ⟦X⟧) ^ n ∈ I := by
    rw [Ideal.mem_span_singleton]; refine ⟨mk fun r ↦ coeff (r + (M + 1)) f, ?_⟩
    ext r; rw [coeff_X_pow_mul', map_sub, map_sum]; split_ifs with hr
    · rw [coeff_mk, Nat.sub_add_cancel hr, Finset.sum_eq_zero fun n hn ↦ by
        rw [coeff_C_mul_X_pow, ite_eq_right (by have := Finset.mem_range.mp hn; omega)], sub_zero]
    · push Not at hr
      rw [Finset.sum_eq_single r (fun _ _ hnr ↦ by rw [coeff_C_mul_X_pow, ite_eq_right hnr.symm])
        (fun hnot ↦ absurd (Finset.mem_range.mpr hr) hnot), coeff_C_mul_X_pow, ite_eq_left rfl,
          sub_self]
  rw [Ideal.Quotient.eq.mpr hdiff, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, map_pow]; rfl

private lemma prod_range_shift {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∏ i ∈ Finset.range n, f (i + 1)) = ∏ j ∈ Finset.Icc 1 n, f j :=
  Finset.prod_nbij' (· + 1) (· - 1)
    (fun _ hi ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun _ hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
    (fun _ _ ↦ by omega) (fun _ hj ↦ by have := Finset.mem_Icc.mp hj; omega) (fun _ _ ↦ rfl)

private lemma logOf_one_sub_nilp_exp {A : Type*} [CommRing A] [Algebra ℚ A] {M : ℕ} {w c : A}
    (hw : w ^ (M + 1) = 0) :
    let inv1w : A := ∑ r ∈ Finset.range (M + 1), w ^ r
    let g : A⟦X⟧ := C inv1w * (1 - C w * rescale c (exp A))
    constantCoeff g = 1 ∧
      logOf g = -∑ r ∈ Finset.Icc 1 M,
        C (algebraMap ℚ A (1 / (r : ℚ)) * w ^ r) * (rescale ((r : A) * c) (exp A) - 1) := by
  intro inv1w g
  have hinv : inv1w * (1 - w) = 1 := by linear_combination -geom_sum_mul w (M + 1) - hw
  have hcc : constantCoeff g = 1 := by
    simp only [g, map_mul, constantCoeff_C, map_sub, map_one, constantCoeff_rescale,
      constantCoeff_exp, mul_one, hinv]
  refine ⟨hcc, ?_⟩
  have : HasUniqueDiv A := .of_module_rat A
  have hunit : IsUnit g := isUnit_iff_constantCoeff.mpr (by rw [hcc]; exact isUnit_one)
  let L : A⟦X⟧ := -∑ r ∈ Finset.Icc 1 M,
    C (algebraMap ℚ A (1 / (r : ℚ)) * w ^ r) * (rescale ((r : A) * c) (exp A) - 1)
  have hL0 : constantCoeff L = 0 := by
    dsimp only [L]; rw [map_neg, map_sum, Finset.sum_eq_zero fun _ _ ↦ by simp, neg_zero]
  refine derivative.ext (hunit.mul_right_cancel ?_) (by rw [constantCoeff_logOf hcc, hL0])
  rw [← logDeriv_def, logDeriv_mul g hcc]
  let u : ℕ → A⟦X⟧ := fun r ↦ C (c * w ^ r) * rescale ((r : A) * c) (exp A)
  have hd_C : ∀ a : A, ∀ f : A⟦X⟧, d⁄dX (C a * f) = C a * d⁄dX f := fun a f ↦ by
    rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]
  have hdL : d⁄dX L = -∑ r ∈ Finset.Icc 1 M, u r := by
    simp only [L, u, map_neg, map_sum]; congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr0 : (r : ℚ) ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; positivity
    rw [hd_C, map_sub, derivative_one, sub_zero, derivative_rescale, derivative_exp,
      ← mul_assoc, ← map_mul]; congr 2
    have hcancel : algebraMap ℚ A (1 / (r : ℚ)) * (r : A) = 1 := by
      rw [show (r : A) = algebraMap ℚ A (r : ℚ) by simp, ← map_mul, one_div_mul_cancel hr0, map_one]
    linear_combination c * w ^ r * hcancel
  have hdg : d⁄dX g = -C (inv1w * c * w) * rescale c (exp A) := by
    dsimp only [g]; rw [hd_C, map_sub, derivative_one, hd_C, derivative_rescale, derivative_exp,
      zero_sub, mul_neg]
    simp only [map_mul]; ring
  have htele : (1 - C w * rescale c (exp A)) * (∑ r ∈ Finset.Icc 1 M, u r) = C (c * w) *
    rescale c (exp A) := by
    have hstep : ∀ r : ℕ, (C w * rescale c (exp A)) * u r = u (r + 1) := fun r ↦ by
      simp only [u]
      have heq : rescale c (exp A) * rescale ((r : A) * c) (exp A) = rescale (((r +
        1 : ℕ) : A) * c) (exp A) := by
        rw [exp_mul_exp_eq_exp_add]; exact congrArg (fun x ↦ rescale x (exp A)) (by push_cast; ring)
      have hC : C w * C (c * w ^ r) = C (c * w ^ (r + 1)) := by
        rw [← map_mul]; exact congrArg C (by rw [pow_succ]; ring)
      linear_combination (C w * C (c * w ^ r)) * heq + rescale (((r + 1 : ℕ) : A) * c) (exp A) * hC
    rw [sub_mul, one_mul, Finset.mul_sum]; simp_rw [hstep]
    have hzero : u (M + 1) = 0 := by dsimp only [u]; rw [hw, mul_zero, map_zero, zero_mul]
    rcases eq_or_ne M 0 with rfl | hM
    · simp [u, show w = 0 by simpa using hw]
    · have h2 : (∑ r ∈ Finset.Icc 1 M, u (r + 1)) = ∑ r ∈ Finset.Icc 2 (M + 1), u r :=
        Finset.sum_nbij' (· + 1) (· - 1)
          (fun _ hx ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hx; omega))
          (fun _ hx ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hx; omega))
          (fun _ _ ↦ by omega) (fun _ hx ↦ by have := Finset.mem_Icc.mp hx; omega) (fun _ _ ↦ rfl)
      rw [h2, show Finset.Icc 2 (M + 1) = insert (M + 1) (Finset.Icc 2 M) by ext x; simp; omega,
        Finset.sum_insert (by simp : M + 1 ∉ Finset.Icc 2 M),
        show Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) by ext x; simp; omega,
        Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 M), hzero]
      simp only [u, Nat.cast_one, pow_one, one_mul]; ring
  rw [hdL, hdg]; dsimp only [g]; symm
  calc _ = -C inv1w * ((1 - C w * rescale c (exp A)) * ∑ r ∈ Finset.Icc 1 M, u r) := by ring
    _ = -C (inv1w * c * w) * rescale c (exp A) := by rw [htele]; simp only [map_mul]; ring

private lemma jtp_nilp_prod_eq {A : Type*} [CommRing A] [Algebra ℚ A] {M : ℕ} {q : A}
    (hq : q ^ (M + 1) = 0) :
    let e : A⟦X⟧ := exp A
    let em : A⟦X⟧ := rescale (-1 : A) (exp A)
    (1 - e) * ∏ j ∈ Finset.Icc 1 M,
        (1 - (C q : A⟦X⟧) ^ j) * (1 - (C q : A⟦X⟧) ^ j * e) * (1 - (C q : A⟦X⟧) ^ j * em) =
      ∑ m ∈ Finset.range (M + 1),
        (-1 : A⟦X⟧) ^ m * (em ^ m - e ^ (m + 1)) * (C q) ^ (m * (m + 1) / 2) := by
  intro e em
  have hqC_ge : ∀ m : ℕ, M + 1 ≤ m → (C q : A⟦X⟧) ^ m = 0 := fun m hm ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [← map_pow, pow_add, hq, zero_mul, map_zero]
  have he_em : e * em = 1 := by
    simpa only [e, em, rescale_one, RingHom.id_apply] using rescale_exp_mul_rescale_neg_exp (1 : A)
  let N : ℕ := 2 * M + 3
  have hjtp := QAnalogue.prod_one_add_mul_one_add_eq_sum_Icc (-e) (-(em * C q)) N
  rw [show (-e) * (-(em * C q)) = C q by linear_combination (C q) * he_em] at hjtp
  have hqPoch_eq : ∀ m : ℕ, M ≤ m →
      QAnalogue.qPochhammer (C q : A⟦X⟧) (C q) m =
        QAnalogue.qPochhammer (C q : A⟦X⟧) (C q) M := fun m hm ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 : QAnalogue.qPochhammer (C q * (C q) ^ M) (C q : A⟦X⟧) d = 1 := by
      rw [QAnalogue.qPochhammer_def]
      exact Finset.prod_eq_one fun i _ ↦ by rw [← pow_succ', ← pow_add, hqC_ge (M + 1 +
        i) (by omega), sub_zero]
    rw [QAnalogue.qPochhammer_add, h1, mul_one]
  have hqPoch_Icc : QAnalogue.qPochhammer (C q : A⟦X⟧) (C q) M = ∏ j ∈ Finset.Icc 1 M,
    (1 - (C q : A⟦X⟧) ^ j) := by
    rw [QAnalogue.qPochhammer_def, ← prod_range_shift]; exact Finset.prod_congr rfl fun _ _ ↦
      by rw [pow_succ']
  have hunit_qPoch : IsUnit (QAnalogue.qPochhammer (C q : A⟦X⟧) (C q) M) := by
    rw [hqPoch_Icc, IsUnit.prod_iff]; intro j hj
    refine isUnit_iff_exists_inv.mpr ⟨∑ r ∈ Finset.range (M + 1), ((C q : A⟦X⟧) ^ j) ^ r, ?_⟩
    have hpow : ((C q : A⟦X⟧) ^ j) ^ (M + 1) = 0 := by
      rw [← pow_mul]; exact hqC_ge _ (by nlinarith [(Finset.mem_Icc.mp hj).1])
    linear_combination -geom_sum_mul ((C q : A⟦X⟧) ^ j) (M + 1) - hpow
  have hJTP_mul := congrArg (QAnalogue.qPochhammer (C q : A⟦X⟧) (C q) N * ·) hjtp
  have hLHS : QAnalogue.qPochhammer (C q : A⟦X⟧) (C q) N *
      (∏ i ∈ Finset.range N, (1 + (-e) * (C q) ^ i) * (1 + (-(em * C q)) * (C q) ^ i)) =
      (1 - e) * ∏ j ∈ Finset.Icc 1 M,
        (1 - (C q : A⟦X⟧) ^ j) * (1 - (C q : A⟦X⟧) ^ j * e) * (1 - (C q : A⟦X⟧) ^ j * em) := by
    rw [hqPoch_eq N (by omega), hqPoch_Icc, Finset.prod_mul_distrib]
    have h1 : (∏ i ∈ Finset.range N, (1 + (-e) * (C q) ^ i)) =
        (1 - e) * ∏ j ∈ Finset.Icc 1 M, (1 - (C q : A⟦X⟧) ^ j * e) := by
      rw [← Finset.mul_prod_erase (Finset.range N) _ (Finset.mem_range.mpr (by omega : 0 < N)),
        pow_zero, mul_one, show (1 : A⟦X⟧) + -e = 1 - e by ring]; congr 1
      rw [← Finset.prod_subset (fun j hj ↦ by
        simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range] at hj ⊢; omega :
        Finset.Icc 1 M ⊆ (Finset.range N).erase 0)]
      · exact Finset.prod_congr rfl fun _ _ ↦ by ring
      · intro j hj hnot; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc] at hj hnot
        rw [hqC_ge j (by omega), mul_zero, add_zero]
    have h2 : (∏ i ∈ Finset.range N, (1 + (-(em * C q)) * (C q) ^ i)) =
        ∏ j ∈ Finset.Icc 1 M, (1 - (C q : A⟦X⟧) ^ j * em) := by
      rw [← Finset.prod_subset (Finset.range_mono (by omega : M ≤ N))]
      · rw [← prod_range_shift]; exact Finset.prod_congr rfl fun _ _ ↦ by rw [pow_succ']; ring
      · intro i hi hnot; simp only [Finset.mem_range] at hi hnot
        rw [show (-(em * C q)) * (C q) ^ i = -em * (C q) ^ (i + 1) by rw [pow_succ']; ring,
          hqC_ge (i + 1) (by omega), mul_zero, add_zero]
    rw [h1, h2]; simp_rw [Finset.prod_mul_distrib]; ring
  have htri_succ : ∀ m : ℕ, (m + 1) * (m + 2) / 2 = (m + 1) + m * (m + 1) / 2 := fun m ↦ by
    have h1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
    rw [show (m + 1) * (m + 1 + 1) = (m + 1) * (m + 2) by ring] at h2; nlinarith
  have hJT_pos : ∀ m : ℕ, QAnalogue.jacobiTerm (-e) (-(em * C q)) (m : ℤ) =
      (-1 : A⟦X⟧) ^ m * e ^ m * (C q) ^ (m * (m - 1) / 2) := fun m ↦ by
    rw [QAnalogue.jacobiTerm_neg_neg, Int.natAbs_natCast, QAnalogue.jacobiTerm_natCast, mul_pow,
      show e ^ (m * (m + 1) / 2) = e ^ m * e ^ (m * (m - 1) / 2) by
        rw [← pow_add]; congr 1; rcases m with _ | m
        · rfl
        · simpa [Nat.add_sub_cancel, mul_comm (m + 1) m] using htri_succ m]
    calc _ = (-1 : A⟦X⟧) ^ m * e ^ m * ((e * em) ^ (m * (m - 1) / 2) * (C q) ^ (m *
      (m - 1) / 2)) := by rw [mul_pow]; ring
      _ = _ := by rw [he_em, one_pow, one_mul]
  have hJT_neg : ∀ m : ℕ, QAnalogue.jacobiTerm (-e) (-(em * C q)) (-(m : ℤ)) =
      (-1 : A⟦X⟧) ^ m * em ^ m * (C q) ^ (m * (m + 1) / 2) := fun m ↦ by
    rcases m with _ | m
    · simp [QAnalogue.jacobiTerm_zero]
    · rw [QAnalogue.jacobiTerm_neg_neg, Int.natAbs_neg, Int.natAbs_natCast,
        show -((m + 1 : ℕ) : ℤ) = Int.negSucc m by rfl, QAnalogue.jacobiTerm_negSucc, mul_pow,
        show em ^ ((m + 1) * (m + 2) / 2) = em ^ (m + 1) * em ^ (m * (m +
          1) / 2) by rw [htri_succ m, pow_add]]
      calc _ = (-1 : A⟦X⟧) ^ (m + 1) * em ^ (m + 1) * ((e * em) ^ (m * (m + 1) / 2) *
                (C q) ^ ((m + 1) * (m + 2) / 2)) := by rw [mul_pow]; ring
        _ = _ := by rw [he_em, one_pow, one_mul]
  rw [hLHS, Finset.mul_sum] at hJTP_mul
  rw [hJTP_mul, ← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
    Finset.Icc (-(M : ℤ)) (M + 1 : ℤ) ⊆ Finset.Icc (-(N : ℤ)) N)]
  · have hterm : ∀ i ∈ Finset.Icc (-(M : ℤ)) (M + 1 : ℤ),
        QAnalogue.qPochhammer (C q : A⟦X⟧) (C q) N *
          (QAnalogue.qBinom (C q) (2 * N) (N + i).toNat * QAnalogue.jacobiTerm (-e) (-(em *
            C q)) i) =
        QAnalogue.jacobiTerm (-e) (-(em * C q)) i := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; set j := (N + i).toNat
      have hrel := QAnalogue.qBinom_mul_qPochhammer_mul_qPochhammer (C q : A⟦X⟧)
        (by omega : j ≤ 2 * N)
      rw [hqPoch_eq j (by omega), hqPoch_eq (2 * N - j) (by omega), hqPoch_eq (2 *
        N) (by omega)] at hrel
      have h1 : QAnalogue.qPochhammer (C q : A⟦X⟧) (C q) M * QAnalogue.qBinom (C q) (2 * N) j = 1 :=
        hunit_qPoch.mul_right_cancel (by rw [one_mul]; linear_combination hrel)
      rw [← mul_assoc, hqPoch_eq N (by omega), h1, one_mul]
    rw [Finset.sum_congr rfl hterm,
      show Finset.Icc (-(M : ℤ)) (M + 1 : ℤ) =
        Finset.Icc (-(M : ℤ)) 0 ∪ Finset.Icc (1 : ℤ) (M + 1 : ℤ) by
        ext x; simp; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        by rw [Finset.mem_Icc] at h1 h2; omega)]
    rw [Finset.sum_nbij' (t := Finset.range (M + 1))
        (g := fun m ↦ (-1 : A⟦X⟧) ^ m * em ^ m * (C q) ^ (m * (m + 1) / 2))
        (fun i : ℤ ↦ (-i).toNat) (fun m ↦ -(m : ℤ))
        (fun _ hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
        (fun _ hm ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega))
        (fun _ hi ↦ by have := Finset.mem_Icc.mp hi; omega) (fun _ _ ↦ by omega)
        (fun i hi ↦ by
          have := Finset.mem_Icc.mp hi
          conv_lhs => rw [show i = -(((-i).toNat : ℕ) : ℤ) by omega]
          exact hJT_neg (-i).toNat),
      Finset.sum_nbij' (t := Finset.range (M + 1))
        (g := fun m ↦ (-1 : A⟦X⟧) ^ (m + 1) * e ^ (m + 1) * (C q) ^ (m * (m + 1) / 2))
        (fun i : ℤ ↦ (i - 1).toNat) (fun m ↦ (m + 1 : ℕ))
        (fun _ hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
        (fun _ hm ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega))
        (fun _ hi ↦ by have := Finset.mem_Icc.mp hi; omega) (fun _ _ ↦ by omega)
        (fun i hi ↦ by
          have := Finset.mem_Icc.mp hi
          conv_lhs => rw [show i = (((i - 1).toNat + 1 : ℕ) : ℤ) by omega]
          rw [hJT_pos ((i - 1).toNat + 1), Nat.add_sub_cancel, mul_comm ((i - 1).toNat + 1)]),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ]; ring
  · intro i hi hnot; rw [Finset.mem_Icc] at hi hnot
    suffices QAnalogue.jacobiTerm (-e) (-(em * C q)) i = 0 by rw [this, mul_zero, mul_zero]
    by_cases hpos : 0 ≤ i
    · lift i to ℕ using hpos
      rw [hJT_pos i, hqC_ge (i * (i - 1) / 2) (by
        have : 2 * (M + 1) ≤ i * (i - 1) := by
          have := Nat.mul_le_mul (by omega : M + 2 ≤ i) (by omega : M + 1 ≤ i - 1); nlinarith
        omega), mul_zero]
    · set m := (-i).toNat
      rw [show i = -(m : ℤ) by omega, hJT_neg m, hqC_ge (m * (m + 1) / 2) (by
        have : 2 * (M + 1) ≤ m * (m + 1) := by
          have := Nat.mul_le_mul (by omega : M + 1 ≤ m) (by omega : M + 2 ≤ m + 1); nlinarith
        omega), mul_zero]

private lemma sum_Icc_mul_pow_eq_divisorSum (M t : ℕ) :
    let I : Ideal ℚ⟦X⟧ := Ideal.span {(X : ℚ⟦X⟧) ^ (M + 1)}
    let π : ℚ⟦X⟧ →+* ℚ⟦X⟧ ⧸ I := Ideal.Quotient.mk I
    (∑ j ∈ Finset.Icc 1 M, ∑ r ∈ Finset.Icc 1 M, (r : ℚ⟦X⟧ ⧸ I) ^ t * (π X) ^ (j * r)) =
      π (TauCeti.divisorSumSeries t : ℚ⟦X⟧) := by
  intro I π; set q : ℚ⟦X⟧ ⧸ I := π X
  have hq : q ^ (M + 1) = 0 := by rw [← map_pow,
    Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  have hq_ge : ∀ m : ℕ, M + 1 ≤ m → q ^ m = 0 := fun m hm ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [pow_add, hq, zero_mul]
  rw [quot_mk_eq_sum_range]
  have hπ_sig : (∑ n ∈ Finset.range (M + 1),
        algebraMap ℚ (ℚ⟦X⟧ ⧸ I) (coeff n (TauCeti.divisorSumSeries t : ℚ⟦X⟧)) * q ^ n) =
      ∑ n ∈ Finset.Icc 1 M, (ArithmeticFunction.sigma t n : ℚ⟦X⟧ ⧸ I) * q ^ n := by
    rw [← Finset.sum_subset (fun n hn ↦ by
        simp only [Finset.mem_Icc,
          Finset.mem_range] at hn ⊢; omega : Finset.Icc 1 M ⊆ Finset.range (M + 1))]
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [TauCeti.coeff_divisorSumSeries, map_natCast]
    · intro n hn hnot; simp only [Finset.mem_range, Finset.mem_Icc] at hn hnot
      rw [show n = 0 by omega]; simp [TauCeti.coeff_divisorSumSeries]
  rw [hπ_sig]
  have hfiber : (∑ j ∈ Finset.Icc 1 M, ∑ r ∈ Finset.Icc 1 M, (r : ℚ⟦X⟧ ⧸ I) ^ t * q ^ (j * r)) =
      ∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p ↦ p.1 * p.2 ≤ M),
        (p.2 : ℚ⟦X⟧ ⧸ I) ^ t * q ^ (p.1 * p.2) := by
    rw [← Finset.sum_product']; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
    rw [hq_ge (p.1 * p.2) (by
      have : ¬ p.1 * p.2 ≤ M := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
      omega), mul_zero]
  rw [hfiber, ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ p.1 * p.2)
    (t := Finset.Icc 1 M) fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn; rw [ArithmeticFunction.sigma_apply, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_nbij' (fun p ↦ p.2) (fun r ↦ (n / r, r)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    (fun p hp ↦ by rw [Finset.mem_filter] at hp; rw [hp.2, Nat.cast_pow])
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    exact Nat.mem_divisors.mpr ⟨⟨p.1, by linarith [hp.2]⟩, by omega⟩
  · intro r hr; obtain ⟨⟨d, hd⟩, _⟩ := Nat.mem_divisors.mp hr
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hd; omega
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hd; omega
    have hnr : n / r = d := by rw [hd, mul_comm, Nat.mul_div_cancel _ hr_pos]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨⟨by omega, by nlinarith⟩, ⟨hr_pos, by nlinarith⟩⟩, by rw [hnr]; nlinarith⟩,
      by rw [hnr]; linarith⟩
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    exact Prod.ext (by rw [← hp.2, Nat.mul_div_cancel _ hp.1.1.2.1]) rfl

/-- Core finite-truncation identity modulo `q^{M+1}` for `Ω(X / 2)` as a product of exponential
factors `gFac 1 j * gFac (-1) j`. -/
private lemma quotient_omega_half_prod_eq (M : ℕ) :
    let I : Ideal ℚ⟦X⟧ := Ideal.span {(X : ℚ⟦X⟧) ^ (M + 1)}
    let π : ℚ⟦X⟧ →+* ℚ⟦X⟧ ⧸ I := Ideal.Quotient.mk I
    let Q := ℚ⟦X⟧ ⧸ I
    let q : Q := π X
    let emh : Q⟦X⟧ := rescale (algebraMap ℚ Q (-1 / 2)) (exp Q)
    let inv1q : ℕ → Q := fun j ↦ ∑ r ∈ Finset.range (M + 1), (q ^ j) ^ r
    let gFac : Q → ℕ → Q⟦X⟧ := fun c j ↦ C (inv1q j) * (1 - C (q ^ j) * rescale c (exp Q))
    map π (rescale (C (1 / 2 : ℚ)) (ramanujanOmegaSeries ℚ)) =
      (emh * dividedExp Q) * ∏ j ∈ Finset.Icc 1 M, gFac 1 j * gFac (-1) j := by
  intro I π Q q emh inv1q gFac
  have hCrat : ∀ c : ℚ, π (C c) = algebraMap ℚ Q c := fun _ ↦ rfl
  have hq : q ^ (M + 1) = 0 := by rw [← map_pow,
    Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  have hq_ge : ∀ m : ℕ, M + 1 ≤ m → q ^ m = 0 := fun m hm ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [pow_add, hq, zero_mul]
  let e : Q⟦X⟧ := exp Q
  let em : Q⟦X⟧ := rescale (-1 : Q) (exp Q)
  have hπ_odd : ∀ n : ℕ, π (jacobiOddMomentSeries ℚ n) =
      ∑ m ∈ Finset.range (M + 1),
        (-1 : Q) ^ m * (2 * (m : Q) + 1) ^ (2 * n + 1) * q ^ (m * (m + 1) / 2) := fun n ↦ by
    rw [quot_mk_eq_sum_range]
    have htri_sub : Finset.image (fun m : ℕ ↦ m * (m + 1) / 2)
        ((Finset.range (M + 1)).filter fun m ↦ m * (m + 1) / 2 ≤ M) ⊆ Finset.range (M + 1) := by
      intro x hx; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hm).2; omega)
    rw [← Finset.sum_subset htri_sub]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ tri_injective h)]; symm
      rw [← Finset.sum_subset
        (Finset.filter_subset (fun m ↦ m * (m + 1) / 2 ≤ M) (Finset.range (M + 1)))]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [coeff_jacobiOddMomentSeries_tri]
        simp only [map_mul, map_pow, map_neg, map_one, map_add, map_ofNat, map_natCast]; rfl
      · intro m hm hnot; rw [hq_ge _ (by
          have : ¬ m * (m + 1) / 2 ≤ M := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hm, h⟩); omega),
            mul_zero]
    · intro r hr hnot
      have hnone : ∀ m : ℕ, m * (m + 1) / 2 ≠ r := fun m hm ↦ hnot <|
        Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          have hrM := Finset.mem_range.mp hr; by_contra hlt; push Not at hlt
          have : 2 * (M + 1) ≤ m * (m + 1) := by
            have := Nat.mul_le_mul hlt (by omega : M + 2 ≤ m + 1); nlinarith
          omega), by have := Finset.mem_range.mp hr; omega⟩, hm⟩
      rw [coeff_jacobiOddMomentSeries_eq_zero ℚ n hnone, map_zero, zero_mul]
  have hmul_emh := congrArg (-emh * ·) (jtp_nilp_prod_eq hq)
  have hLHS_emh : -emh * ((1 - e) * ∏ j ∈ Finset.Icc 1 M,
        (1 - (C q : Q⟦X⟧) ^ j) * (1 - (C q : Q⟦X⟧) ^ j * e) * (1 - (C q : Q⟦X⟧) ^ j * em)) =
      X * (emh * dividedExp Q * ∏ j ∈ Finset.Icc 1 M,
        (1 - (C q : Q⟦X⟧) ^ j) * (1 - (C q : Q⟦X⟧) ^ j * e) * (1 - (C q : Q⟦X⟧) ^ j * em)) := by
    linear_combination -emh * (∏ j ∈ Finset.Icc 1 M, (1 - (C q : Q⟦X⟧) ^ j) *
      (1 - (C q : Q⟦X⟧) ^ j * e) * (1 - (C q : Q⟦X⟧) ^ j * em)) *
        (X_mul_dividedExp_eq_exp_sub_one Q)
  have hRHS_emh : -emh * (∑ m ∈ Finset.range (M + 1),
        (-1 : Q⟦X⟧) ^ m * (em ^ m - e ^ (m + 1)) * (C q) ^ (m * (m + 1) / 2)) =
      X * (C (π (jacobiCubeSeries ℚ)) *
        map π (rescale (C (1 / 2 : ℚ)) (ramanujanOmegaSeries ℚ))) := by
    ext r; rcases r with _ | r
    · simp only [Finset.mul_sum, map_sum, coeff_zero_eq_constantCoeff, map_mul, map_neg,
        map_sub, map_pow, zero_mul, constantCoeff_X]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [e, em, emh]
    · rw [coeff_succ_X_mul, Finset.mul_sum, map_sum, coeff_C_mul, coeff_map, coeff_rescale,
      coeff_ramanujanOmegaSeries]
      have hterm : ∀ m ∈ Finset.range (M + 1),
          coeff (r + 1) (-emh * ((-1 : Q⟦X⟧) ^ m * (em ^ m - e ^ (m + 1)) * (C q) ^ (m * (m +
            1) / 2))) =
          (-1 : Q) ^ m * q ^ (m * (m + 1) / 2) *
            (((algebraMap ℚ Q ((2 * (m : ℚ) + 1) / 2)) ^ (r + 1) -
              (algebraMap ℚ Q (-((2 * (m : ℚ) + 1) / 2))) ^ (r + 1)) *
              algebraMap ℚ Q (1 / ((r + 1)! : ℚ))) := fun m _ ↦ by
        have h1 : emh * em ^ m = rescale (algebraMap ℚ Q (-((2 * (m : ℚ) + 1) / 2))) (exp Q) := by
          dsimp only [emh, em]; rw [rescale_exp_pow, exp_mul_exp_eq_exp_add]
          exact congrArg (fun x ↦ rescale x (exp Q)) (by
            rw [show (m : Q) = algebraMap ℚ Q (m : ℚ) by simp,
              show (-1 : Q) = algebraMap ℚ Q (-1 : ℚ) by simp, ← map_mul, ← map_add]
            exact congrArg (algebraMap ℚ Q) (by ring))
        have h2 : emh * e ^ (m + 1) = rescale (algebraMap ℚ Q ((2 * (m : ℚ) + 1) / 2)) (exp Q) := by
          dsimp only [emh, e]
          rw [show exp Q ^ (m + 1) = rescale (1 : Q) (exp Q) ^ (m + 1) by simp,
            rescale_exp_pow, exp_mul_exp_eq_exp_add]
          exact congrArg (fun x ↦ rescale x (exp Q)) (by
            rw [mul_one, show ((m + 1 : ℕ) : Q) = algebraMap ℚ Q ((m : ℚ) + 1) by simp, ← map_add]
            exact congrArg (algebraMap ℚ Q) (by ring))
        rw [show -emh * ((-1 : Q⟦X⟧) ^ m * (em ^ m - e ^ (m + 1)) * (C q) ^ (m * (m + 1) / 2)) =
            C ((-1 : Q) ^ m * q ^ (m * (m + 1) / 2)) * (emh * e ^ (m + 1) - emh * em ^ m) by
              rw [map_mul, map_pow, map_pow, map_neg, map_one]; ring,
          h1, h2, coeff_C_mul, map_sub, coeff_rescale, coeff_rescale, coeff_exp]; ring
      rw [Finset.sum_congr rfl hterm]
      rcases Nat.even_or_odd r with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · rw [show n + n = 2 * n by omega, ite_eq_left (even_two_mul n), show 2 * n / 2 = n by omega]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        have hRHS_eq : π (jacobiCubeSeries ℚ) *
            π (C (1 / 2 : ℚ) ^ (2 * n) * (C (1 / ((2 * n + 1)! : ℚ)) * ramanujanUSeries ℚ n)) =
            π (jacobiOddMomentSeries ℚ n) *
              (algebraMap ℚ Q (1 / 2) ^ (2 * n) * algebraMap ℚ Q (1 / ((2 * n + 1)! : ℚ))) := by
          rw [map_mul, map_pow, map_mul, hCrat, hCrat]
          have hJ := congrArg π (jacobiCubeSeries_mul_ramanujanUSeries ℚ n)
          rw [map_mul] at hJ; linear_combination
            (algebraMap ℚ Q (1 / 2) ^ (2 * n) * algebraMap ℚ Q (1 / ((2 * n + 1)! : ℚ))) * hJ
        rw [hRHS_eq, hπ_odd n, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hodd_pow : (algebraMap ℚ Q (-((2 * (m : ℚ) + 1) / 2))) ^ (2 * n + 1) =
            -(algebraMap ℚ Q ((2 * (m : ℚ) + 1) / 2)) ^ (2 * n + 1) := by
          rw [← map_pow, (odd_two_mul_add_one n).neg_pow, map_neg, map_pow]
        rw [hodd_pow, sub_neg_eq_add, ← two_mul,
          show algebraMap ℚ Q ((2 * (m : ℚ) + 1) / 2) = (2 * (m : Q) + 1) *
            algebraMap ℚ Q (1 / 2) by
            rw [div_eq_mul_inv, map_mul, map_add, map_mul, map_ofNat, map_natCast, map_one,
              one_div], mul_pow]
        have h2pow : (2 : Q) * algebraMap ℚ Q (1 / 2) ^ (2 * n + 1) =
          algebraMap ℚ Q (1 / 2) ^ (2 * n) := by
          rw [pow_succ, ← mul_assoc, mul_comm (2 : Q), mul_assoc, show (2 : Q) *
            algebraMap ℚ Q (1 / 2) = 1 by
            simpa only [map_mul, map_ofNat] using (show algebraMap ℚ Q (2 * (1 / 2 : ℚ)) =
              1 by norm_num), mul_one]
        linear_combination (-1 : Q) ^ m * q ^ (m * (m + 1) / 2) *
          (2 * (m : Q) + 1) ^ (2 * n + 1) * algebraMap ℚ Q (1 / ((2 * n + 1)! : ℚ)) * h2pow
      · rw [ite_eq_right (Nat.not_even_two_mul_add_one n), mul_zero, map_zero, mul_zero]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hev_pow : (algebraMap ℚ Q (-((2 * (m : ℚ) + 1) / 2))) ^ (2 * n + 2) =
            (algebraMap ℚ Q ((2 * (m : ℚ) + 1) / 2)) ^ (2 * n + 2) := by
          rw [← map_pow, show 2 * n + 2 = 2 * (n + 1) by omega, (even_two_mul (n + 1)).neg_pow,
            map_pow]
        rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega, hev_pow, sub_self, zero_mul, mul_zero]
  rw [hLHS_emh, hRHS_emh] at hmul_emh
  have hmain : emh * dividedExp Q * ∏ j ∈ Finset.Icc 1 M,
        (1 - (C q : Q⟦X⟧) ^ j) * (1 - (C q : Q⟦X⟧) ^ j * e) * (1 - (C q : Q⟦X⟧) ^ j * em) =
      C (π (jacobiCubeSeries ℚ)) * map π (rescale (C (1 / 2 : ℚ)) (ramanujanOmegaSeries ℚ)) :=
    X_mul_cancel hmul_emh
  have hJ_prod : π (jacobiCubeSeries ℚ) = ∏ j ∈ Finset.Icc 1 M, (1 - q ^ j) ^ 3 := by
    have hcc := congrArg constantCoeff hmain
    have hcc_m : constantCoeff (map π (rescale (C (1 / 2 : ℚ)) (ramanujanOmegaSeries ℚ))) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff,
        constantCoeff_rescale, constantCoeff_ramanujanOmegaSeries, map_one]
    simp only [map_mul, constantCoeff_C, hcc_m, mul_one, constantCoeff_rescale, constantCoeff_exp,
      constantCoeff_dividedExp, one_mul, map_prod, map_sub, map_one, map_pow, e, em, emh] at hcc
    rw [← hcc]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
  have hinv1q : ∀ j ∈ Finset.Icc 1 M, inv1q j * (1 - q ^ j) = 1 := fun j hj ↦ by
    have hpow : (q ^ j) ^ (M + 1) = 0 :=
      by rw [← pow_mul]; exact hq_ge _ (by nlinarith [(Finset.mem_Icc.mp hj).1])
    linear_combination -geom_sum_mul (q ^ j) (M + 1) - hpow
  have hJunit : IsUnit (C (π (jacobiCubeSeries ℚ)) : Q⟦X⟧) := by
    rw [hJ_prod, map_prod, IsUnit.prod_iff]; intro j hj; rw [map_pow]
    exact (isUnit_iff_exists_inv.mpr ⟨C (inv1q j), by rw [← map_mul, mul_comm, hinv1q j hj,
      map_one]⟩).pow 3
  refine hJunit.mul_left_cancel ?_; rw [← hmain, hJ_prod, map_prod]
  calc _ = emh * dividedExp Q * ∏ j ∈ Finset.Icc 1 M, C ((1 - q ^ j) ^ 3) * (gFac 1 j *
    gFac (-1) j) := by
        congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_; dsimp only [gFac, e, em]
        have hc : C (inv1q j) * (1 - (C q : Q⟦X⟧) ^ j) = 1 := by
          rw [← map_pow, ← map_one C, ← map_sub, ← map_mul, hinv1q j hj, map_one]
        simp only [map_pow, map_sub, map_one, rescale_one, RingHom.id_apply]
        calc _ = (1 - C q ^ j) * (C (inv1q j) * (1 - C q ^ j)) ^ 2 *
                (1 - C q ^ j * exp Q) * (1 - C q ^ j * rescale (-1 : Q) (exp Q)) := by rw [hc,
                  one_pow, mul_one]
          _ = _ := by ring
    _ = _ := by rw [Finset.prod_mul_distrib]; ring

private lemma logOf_rescale_half_ramanujanOmegaSeries_rat :
    logOf (rescale (C (1 / 2 : ℚ)) (ramanujanOmegaSeries ℚ)) =
      mk fun k ↦
        if k = 0 then 0
        else if Even k then C (bernoulli k / ((k : ℚ) * (k ! : ℚ))) * eisensteinSeriesQ ℚ (k / 2)
        else 0 := by
  ext k M
  let I : Ideal ℚ⟦X⟧ := Ideal.span {(X : ℚ⟦X⟧) ^ (M + 1)}
  let Q := ℚ⟦X⟧ ⧸ I; let π : ℚ⟦X⟧ →+* Q := Ideal.Quotient.mk I; let q : Q := π X
  have hCrat : ∀ c : ℚ, π (C c) = algebraMap ℚ Q c := fun _ ↦ rfl
  have hq : q ^ (M + 1) = 0 := by rw [← map_pow,
    Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  have hq_ge : ∀ m : ℕ, M + 1 ≤ m → q ^ m = 0 := fun m hm ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [pow_add, hq, zero_mul]
  let emh : Q⟦X⟧ := rescale (algebraMap ℚ Q (-1 / 2)) (exp Q)
  let inv1q : ℕ → Q := fun j ↦ ∑ r ∈ Finset.range (M + 1), (q ^ j) ^ r
  let gFac : Q → ℕ → Q⟦X⟧ := fun c j ↦ C (inv1q j) * (1 - C (q ^ j) * rescale c (exp Q))
  have hlog_gFac : ∀ (c : Q), ∀ j ∈ Finset.Icc 1 M,
      constantCoeff (gFac c j) = 1 ∧ logOf (gFac c j) = -∑ r ∈ Finset.Icc 1 M,
          C (algebraMap ℚ Q (1 / (r : ℚ)) * (q ^ j) ^ r) * (rescale ((r : Q) * c) (exp Q) - 1) :=
    fun c j hj ↦
      logOf_one_sub_nilp_exp (by
        rw [← pow_mul]; exact hq_ge _ (by nlinarith [(Finset.mem_Icc.mp hj).1]))
  have hprod_log : ∀ s : Finset ℕ, s ⊆ Finset.Icc 1 M →
      constantCoeff (∏ j ∈ s, gFac 1 j * gFac (-1) j) = 1 ∧
        logOf (∏ j ∈ s, gFac 1 j * gFac (-1) j) = ∑ j ∈ s, (logOf (gFac 1 j) +
          logOf (gFac (-1) j)) := by
    intro s hs; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have haM := hs (Finset.mem_insert_self a s)
      obtain ⟨hcc_s, hlog_s⟩ := ih (fun _ hx ↦ hs (Finset.mem_insert_of_mem hx))
      have hcc_a : constantCoeff (gFac 1 a * gFac (-1) a) = 1 := by
        rw [map_mul, (hlog_gFac 1 a haM).1, (hlog_gFac (-1) a haM).1, one_mul]
      exact ⟨by rw [Finset.prod_insert ha, map_mul, hcc_a, hcc_s, one_mul], by
        rw [Finset.prod_insert ha, Finset.sum_insert ha, logOf_mul hcc_a hcc_s,
          logOf_mul (hlog_gFac 1 a haM).1 (hlog_gFac (-1) a haM).1, hlog_s]⟩
  obtain ⟨hcc_prod, hlog_prod⟩ := hprod_log (Finset.Icc 1 M) Finset.Subset.rfl
  have hlog_total : logOf (map π (rescale (C (1 / 2 : ℚ)) (ramanujanOmegaSeries ℚ))) =
      C (algebraMap ℚ Q (-1 / 2)) * X + logOf (dividedExp Q) +
        ∑ j ∈ Finset.Icc 1 M, (logOf (gFac 1 j) + logOf (gFac (-1) j)) := by
    have hcc_emh : constantCoeff emh = 1 := by simp [emh]
    rw [quotient_omega_half_prod_eq M, logOf_mul (by rw [map_mul, hcc_emh,
      constantCoeff_dividedExp, mul_one]) hcc_prod,
      logOf_mul hcc_emh constantCoeff_dividedExp, logOf_rescale_exp, hlog_prod]
  refine coeff_eq_of_mk_span_X_pow_eq ?_
  change π (coeff k (logOf (rescale (C (1 / 2 : ℚ)) (ramanujanOmegaSeries ℚ)))) = π (coeff k _)
  rw [← coeff_map, _root_.PowerSeries.map_logOf π (by simp), hlog_total, coeff_mk, map_add, map_add]
  have hsum_coeff : coeff k (∑ j ∈ Finset.Icc 1 M, (logOf (gFac 1 j) + logOf (gFac (-1) j))) =
      if k = 0 then 0 else if Even k then
        -algebraMap ℚ Q (2 / (k ! : ℚ)) * ∑ j ∈ Finset.Icc 1 M, ∑ r ∈ Finset.Icc 1 M,
          (r : Q) ^ (k - 1) * q ^ (j * r)
      else 0 := by
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.Icc 1 M, coeff k (logOf (gFac 1 j) + logOf (gFac (-1) j)) =
        if k = 0 then 0 else if Even k then
          -algebraMap ℚ Q (2 / (k ! : ℚ)) * ∑ r ∈ Finset.Icc 1 M, (r : Q) ^ (k - 1) * q ^ (j *
            r) else 0 := fun j hj ↦ by
      rw [map_add, (hlog_gFac 1 j hj).2, (hlog_gFac (-1) j hj).2, map_neg, map_neg, map_sum,
        map_sum]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · rw [ite_eq_right hk0, ← neg_add, ← Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl (fun r hr ↦ by
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1; have hr0 : (r : ℚ) ≠ 0 := by positivity
          rw [coeff_C_mul, coeff_C_mul, map_sub, map_sub, coeff_one, ite_eq_right hk0, sub_zero,
            sub_zero,
            coeff_rescale, coeff_rescale, coeff_exp, mul_one,
            show ((r : Q) * (-1 : Q)) ^ k = (-1 : Q) ^ k * (r : Q) ^ k by rw [← mul_pow,
              mul_comm], ← pow_mul]
          rcases Nat.even_or_odd k with hev | hodd
          · rw [ite_eq_left hev, show (-1 : Q) ^ k = 1 from Even.neg_one_pow (α := Q) hev, one_mul]
            have hrpow : algebraMap ℚ Q (1 / (r : ℚ)) * (r : Q) ^ k = (r : Q) ^ (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
              have hrc : algebraMap ℚ Q (1 / (r : ℚ)) * (r : Q) = 1 := by
                rw [show (r : Q) = algebraMap ℚ Q (r : ℚ) by simp, ← map_mul,
                  one_div_mul_cancel hr0, map_one]
              linear_combination (r : Q) ^ (k - 1) * hrc
            rw [show algebraMap ℚ Q (2 / (k ! : ℚ)) = (2 : Q) * algebraMap ℚ Q (1 / (k ! : ℚ)) by
              rw [show (2 : ℚ) / (k ! : ℚ) = 2 * (1 / (k ! : ℚ)) by ring, map_mul, map_ofNat]]
            linear_combination 2 * q ^ (j * r) * algebraMap ℚ Q (1 / (k ! : ℚ)) * hrpow
          · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), show (-1 : Q) ^ k =
            -1 from Odd.neg_one_pow (α := Q) hodd]; ring
          : ∀ r ∈ Finset.Icc 1 M, _ = if Even k then algebraMap ℚ Q (2 / (k ! : ℚ)) *
            ((r : Q) ^ (k - 1) * q ^ (j * r)) else 0)]
        by_cases hev : Even k
        · simp only [hev, ↓reduceIte, ← Finset.mul_sum]; ring
        · simp [hev]
    rw [Finset.sum_congr rfl hterm]
    by_cases hk0 : k = 0 <;> by_cases hev : Even k <;> simp [hk0, hev, ← Finset.mul_sum]
  rw [hsum_coeff]; rcases k with _ | _ | k
  · simp [coeff_logOf_dividedExp]
  · simp only [zero_add, coeff_C_mul, coeff_X, mul_one, coeff_one_logOf_dividedExp,
      one_ne_zero, ↓reduceIte, Nat.not_even_one, add_zero, map_zero]
    simp only [← map_add, show (-1 / 2 : ℚ) + 1 / 2 = 0 by norm_num, map_zero]
  · rw [show k + 1 + 1 = k + 2 by rfl]
    simp only [coeff_C_mul, coeff_X, show ¬ (k + 2 = 1) by omega, ↓reduceIte, mul_zero,
      zero_add, show ¬ (k + 2 = 0) by omega]
    rcases Nat.even_or_odd (k + 2) with hev | hodd
    · simp only [hev, ↓reduceIte, show k + 2 - 1 = k +
      1 by omega]; rw [sum_Icc_mul_pow_eq_divisorSum M (k + 1)]
      obtain ⟨m, hm⟩ := hev; have hm_pos : 0 < m := by omega
      rw [show (k + 2) / 2 = m by omega, coeff_logOf_dividedExp_of_two_le (by omega),
        eisensteinSeriesQ_of_pos ℚ hm_pos, map_mul, map_sub, map_one, map_mul,
          Algebra.algebraMap_self,
        RingHom.id_apply, hCrat, hCrat, show 2 * m - 1 = k + 1 by omega, show k + 2 = 2 *
          m by omega,
        show ((2 * m : ℕ) : ℚ) = 2 * (m : ℚ) by push_cast; rfl]
      have hB : bernoulli (2 * m) ≠ 0 := bernoulli_two_mul_ne_zero (Nat.ne_of_gt hm_pos)
      have hmQ : (m : ℚ) ≠ 0 := by positivity
      have hfac : ((2 * m)! : ℚ) ≠ 0 := by positivity
      have hmap_eq : algebraMap ℚ Q (bernoulli (2 * m) / (2 * (m : ℚ) * ((2 * m)! : ℚ))) *
          algebraMap ℚ Q (4 * (m : ℚ) / bernoulli (2 * m)) = algebraMap ℚ Q (2 / ((2 *
            m)! : ℚ)) := by
        rw [← map_mul]; congr 1; field_simp [hB, hmQ, hfac]; ring
      linear_combination π (TauCeti.divisorSumSeries (k + 1) : ℚ⟦X⟧) * hmap_eq
    · simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte,
      coeff_logOf_dividedExp_of_odd hodd (by omega), add_zero, map_zero]

/-- **Eisenstein logarithm of `Ω(X / 2)`**: over any commutative `ℚ`-algebra `R`,
`logOf (rescale (C (1/2)) (ramanujanOmegaSeries R))` has `2m`-th coefficient
`(B_{2m} / (2m (2m)!)) E_{2m}(q)` for `m ≥ 1` and vanishes in degree `0` and odd degrees. -/
theorem logOf_rescale_half_ramanujanOmegaSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    logOf (rescale (C (algebraMap ℚ R (1 / 2))) (ramanujanOmegaSeries R)) =
      mk fun k ↦
        if k = 0 then 0
        else if Even k then
          C (algebraMap ℚ R (bernoulli k / ((k : ℚ) * (k ! : ℚ)))) * eisensteinSeriesQ R (k / 2)
        else 0 := by
  have hQ := congrArg (map (map (algebraMap ℚ R))) logOf_rescale_half_ramanujanOmegaSeries_rat
  rw [_root_.PowerSeries.map_logOf (map (algebraMap ℚ R)) (by simp), ← rescale_map, map_C,
    map_ramanujanOmegaSeries] at hQ
  rw [hQ]; ext k; rw [coeff_map, coeff_mk, coeff_mk]; split_ifs <;> simp [map_eisensteinSeriesQ]

section OmegaInfiniteProduct

private lemma map_ringInverse_one_sub_X_pow_sq {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (j : ℕ) :
    map f (Ring.inverse ((1 - (X : R⟦X⟧) ^ (j + 1)) ^ 2)) =
      Ring.inverse ((1 - (X : S⟦X⟧) ^ (j + 1)) ^ 2) := by
  have hu : IsUnit ((1 - (X : R⟦X⟧) ^ (j + 1)) ^ 2) :=
    (isUnit_iff_constantCoeff.mpr (by simp)).pow 2
  have hmap := hu.map_ringInverse (map f)
  simpa only [map_pow, map_sub, map_one, map_X] using hmap

private lemma mk_span_X_pow_ringInverse_one_sub {M j : ℕ} :
    let I : Ideal ℚ⟦X⟧ := Ideal.span {(X : ℚ⟦X⟧) ^ (M + 1)}
    let π : ℚ⟦X⟧ →+* ℚ⟦X⟧ ⧸ I := Ideal.Quotient.mk I
    π (Ring.inverse ((1 - (X : ℚ⟦X⟧) ^ (j + 1)) ^ 2)) = (∑ r ∈ Finset.range (M + 1),
      (π X ^ (j + 1)) ^ r) ^ 2 := by
  intro I π; set q : ℚ⟦X⟧ ⧸ I := π X
  let u : ℚ⟦X⟧ := 1 - (X : ℚ⟦X⟧) ^ (j + 1)
  let inv1q : ℚ⟦X⟧ ⧸ I := ∑ r ∈ Finset.range (M + 1), (q ^ (j + 1)) ^ r
  have hq : q ^ (M + 1) = 0 := by rw [← map_pow,
    Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  have hpow : (q ^ (j + 1)) ^ (M + 1) = 0 := by
    rw [← pow_mul]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by nlinarith : M + 1 ≤ (j + 1) * (M + 1))
    rw [hd, pow_add, hq, zero_mul]
  have hinv1 : inv1q * (1 - q ^ (j + 1)) = 1 := by
    linear_combination -geom_sum_mul (q ^ (j + 1)) (M + 1) - hpow
  have hmul : π (Ring.inverse (u ^ 2)) * (1 - q ^ (j + 1)) ^ 2 = 1 := by
    have hu : IsUnit u := isUnit_iff_constantCoeff.mpr (by simp [u])
    have h := congrArg π (Ring.inverse_mul_cancel _ (hu.pow 2))
    simpa only [u, q, map_mul, map_pow, map_sub, map_one] using h
  calc π (Ring.inverse (u ^ 2)) =
        π (Ring.inverse (u ^ 2)) * (inv1q * (1 - q ^ (j + 1))) ^ 2 := by
        rw [hinv1, one_pow, mul_one]
    _ = (π (Ring.inverse (u ^ 2)) * (1 - q ^ (j + 1)) ^ 2) * inv1q ^ 2 := by ring
    _ = inv1q ^ 2 := by rw [hmul, one_mul]

private lemma coeff_prod_omegaFac_eventually_const {R : Type*} [CommRing R] [Algebra ℚ R]
    (n m : ℕ) (s : Finset ℕ) (hs : Finset.range m ⊆ s) :
    let g : ℕ → (R⟦X⟧)⟦X⟧ := fun j ↦
      (1 - C ((X : R⟦X⟧) ^ (j + 1)) * rescale (2 : R⟦X⟧) (exp R⟦X⟧)) *
        (1 - C ((X : R⟦X⟧) ^ (j + 1)) * rescale (-2 : R⟦X⟧) (exp R⟦X⟧)) *
        C (Ring.inverse ((1 - (X : R⟦X⟧) ^ (j + 1)) ^ 2))
    coeff m (coeff n (∏ j ∈ s, g j)) = coeff m (coeff n (∏ j ∈ Finset.range m, g j)) := by
  intro g
  have hdiff_dvd : ∀ j ∈ s \ Finset.range m, ∃ a : (R⟦X⟧)⟦X⟧,
      g j = 1 + C ((X : R⟦X⟧) ^ (j + 1)) * a := fun j _ ↦ by
    set q : R⟦X⟧ := (X : R⟦X⟧) ^ (j + 1); set e2 := rescale (2 : R⟦X⟧) (exp R⟦X⟧)
    set em2 := rescale (-2 : R⟦X⟧) (exp R⟦X⟧); set u : R⟦X⟧ := Ring.inverse ((1 - q) ^ 2)
    have hsub1 : (1 - C q) ^ 2 * C u = 1 := by
      have hu_eq : C ((1 - q) ^ 2) * C u = 1 := by
        rw [← map_mul,
          Ring.mul_inverse_cancel _ ((isUnit_iff_constantCoeff.mpr (by simp [q])).pow 2), map_one]
      simpa [map_sub, map_pow, map_one] using hu_eq
    refine ⟨-(e2 + em2) * C u + C q * e2 * em2 * C u - C q * C u + 2 * C u, ?_⟩; dsimp only [g]
    rw [show (1 - C q * e2) * (1 - C q * em2) * C u = (1 - C q) ^ 2 * C u +
      C q * (-(e2 + em2) * C u + C q * e2 * em2 * C u - C q * C u + 2 * C u) by ring, hsub1]
  have hdvd_elem : ∀ j ∈ s \ Finset.range m, ∀ k : ℕ,
      (X : R⟦X⟧) ^ (m + 1) ∣ coeff k (g j - 1) := fun j hj k ↦ by
    obtain ⟨c, hc⟩ := hdiff_dvd j hj
    have hm_le : m + 1 ≤ j + 1 := by
      have := (Finset.mem_sdiff.mp hj).2
      rw [Finset.mem_range] at this
      omega
    rw [hc, add_sub_cancel_left, coeff_C_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) hm_le) _
  have hdvd_sdiff : ∀ t ⊆ s \ Finset.range m, ∀ k : ℕ, (X : R⟦X⟧) ^ (m + 1) ∣ coeff k ((∏ j ∈ t,
    g j) - 1) := by
    intro t ht; induction t using Finset.induction_on with
    | empty => intro k; simp
    | @insert a t ha ih =>
      intro k; rw [Finset.prod_insert ha, show g a * (∏ j ∈ t, g j) - 1 = (g a - 1) * (∏ j ∈ t,
        g j) + ((∏ j ∈ t, g j) - 1) by ring,
        map_add, coeff_mul]
      exact dvd_add (Finset.dvd_sum fun p _ ↦
        dvd_mul_of_dvd_left (hdvd_elem a (ht (Finset.mem_insert_self a t)) p.1) _)
        (ih (fun _ hx ↦ ht (Finset.mem_insert_of_mem hx)) k)
  rw [show (∏ j ∈ s, g j) = ((∏ j ∈ s \ Finset.range m, g j) - 1) * (∏ j ∈ Finset.range m, g j) +
      ∏ j ∈ Finset.range m, g j by rw [← Finset.prod_sdiff hs]; ring,
    map_add, coeff_mul, map_add, map_sum, Finset.sum_eq_zero fun p _ ↦ by
      obtain ⟨q, hq⟩ := hdvd_sdiff (s \ Finset.range m) Finset.Subset.rfl p.1
      rw [hq, mul_assoc, coeff_X_pow_mul', ite_eq_right (by omega)], zero_add]

private lemma coeff_ramanujanOmegaSeries_eq_prod_rat (n m : ℕ) :
    let g : ℕ → (ℚ⟦X⟧)⟦X⟧ := fun j ↦
      (1 - C ((X : ℚ⟦X⟧) ^ (j + 1)) * rescale (2 : ℚ⟦X⟧) (exp ℚ⟦X⟧)) *
        (1 - C ((X : ℚ⟦X⟧) ^ (j + 1)) * rescale (-2 : ℚ⟦X⟧) (exp ℚ⟦X⟧)) *
        C (Ring.inverse ((1 - (X : ℚ⟦X⟧) ^ (j + 1)) ^ 2))
    coeff m (coeff n (ramanujanOmegaSeries ℚ)) = coeff m (coeff n (dividedSinh ℚ⟦X⟧ *
      ∏ j ∈ Finset.range m, g j)) := by
  intro g
  let I : Ideal ℚ⟦X⟧ := Ideal.span {(X : ℚ⟦X⟧) ^ (m + 1)}
  let π : ℚ⟦X⟧ →+* ℚ⟦X⟧ ⧸ I := Ideal.Quotient.mk I; let Q := ℚ⟦X⟧ ⧸ I
  have hres := congrArg (rescale (2 : Q)) (quotient_omega_half_prod_eq m)
  have hresL : rescale (2 : Q) (map π (rescale (C (1 / 2 : ℚ)) (ramanujanOmegaSeries ℚ))) =
    map π (ramanujanOmegaSeries ℚ) := by
    rw [show (2 : Q) = π (C (2 : ℚ)) by rw [show (C (2 : ℚ) : ℚ⟦X⟧) =
      (2 : ℚ⟦X⟧) from map_ofNat C 2, map_ofNat π 2],
      ← rescale_map, rescale_rescale, ← map_mul, show C (1 / 2 : ℚ) * C (2 : ℚ) =
        1 by rw [← map_mul]; norm_num,
      map_one, rescale_one, RingHom.id_apply]
  rw [hresL, map_mul, map_mul, map_prod] at hres
  have h2eq : rescale (2 : Q) (rescale (algebraMap ℚ Q (-1 / 2)) (exp Q)) =
    rescale (-1 : Q) (exp Q) := by
    rw [rescale_rescale]; congr 1
    rw [← map_ofNat (algebraMap ℚ Q) 2, ← map_mul, show (-1 / 2 : ℚ) * 2 = -1 by norm_num,
      map_neg, map_one]
  have hprod_map : map π (dividedSinh ℚ⟦X⟧ * ∏ j ∈ Finset.range m, g j) =
      dividedSinh Q * ∏ j ∈ Finset.Icc 1 m,
        (C (∑ r ∈ Finset.range (m + 1), (π X ^ j) ^ r) * (1 - C (π X ^ j) *
          rescale (2 : Q) (exp Q))) *
        (C (∑ r ∈ Finset.range (m + 1), (π X ^ j) ^ r) * (1 - C (π X ^ j) *
          rescale (-2 : Q) (exp Q))) := by
    rw [map_mul, map_dividedSinh, map_prod,
      ← prod_range_shift]; congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_; dsimp only [g]
    have hinv : map π (C (Ring.inverse ((1 - (X : ℚ⟦X⟧) ^ (j + 1)) ^ 2))) =
        C (∑ r ∈ Finset.range (m + 1), (π X ^ (j + 1)) ^ r) ^ 2 := by rw [map_C,
          mk_span_X_pow_ringInverse_one_sub, map_pow]
    have h2m : map π (rescale (2 : ℚ⟦X⟧) (exp ℚ⟦X⟧)) = rescale (2 : Q) (exp Q) :=
      by rw [← rescale_map, map_exp, map_ofNat π 2]
    have hm2m : map π (rescale (-2 : ℚ⟦X⟧) (exp ℚ⟦X⟧)) = rescale (-2 : Q) (exp Q) :=
      by rw [← rescale_map, map_exp, map_neg, map_ofNat π 2]
    have hqpow : map π (C ((X : ℚ⟦X⟧) ^ (j + 1))) = C (π X ^ (j + 1)) := by rw [map_C, map_pow]
    rw [map_mul, map_mul, map_sub, map_sub, map_one, map_mul, map_mul, hinv, h2m, hm2m, hqpow]; ring
  have hres' : map π (ramanujanOmegaSeries ℚ) = map π (dividedSinh ℚ⟦X⟧ * ∏ j ∈ Finset.range m,
    g j) := by
    rw [hprod_map, hres]
    calc (rescale (2 : Q) (rescale (algebraMap ℚ Q (-1 / 2)) (exp Q)) *
      rescale (2 : Q) (dividedExp Q)) * ∏ x ∈ Finset.Icc 1 m, _
        = (rescale (2 : Q) (dividedExp Q) *
          rescale (2 : Q) (rescale (algebraMap ℚ Q (-1 / 2)) (exp Q))) * ∏ x ∈ Finset.Icc 1 m,
          _ := by ring
      _ = dividedSinh Q * ∏ x ∈ Finset.Icc 1 m, _ := by rw [h2eq,
        rescale_two_dividedExp_mul_rescale_neg_one_exp]
      _ = _ := by
          congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp only [map_mul, map_sub, map_one, rescale_C, rescale_rescale,
            one_mul]; rw [show (-1 : Q) * 2 = -2 by norm_num]
  have hc := congrArg (coeff n) hres'; rw [coeff_map,
    coeff_map] at hc; exact coeff_eq_of_mk_span_X_pow_eq hc

open scoped _root_.PowerSeries.WithPiTopology in
/-- **Infinite product formula for `Ω(X)` (exponential-factor form)**: over any commutative
topological `T2` `ℚ`-algebra `R`,
`Ω(X) = (sinh X / X) * ∏_{j ≥ 1} (1 - q^j e^{2X})(1 - q^j e^{-2X}) / (1 - q^j)^2`
in `(R⟦X⟧)⟦X⟧`. -/
theorem ramanujanOmegaSeries_eq_dividedSinh_mul_tprod
    (R : Type*) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [T2Space R] :
    ramanujanOmegaSeries R =
      dividedSinh R⟦X⟧ *
        ∏' j : ℕ,
          (1 - C ((X : R⟦X⟧) ^ (j + 1)) * rescale (2 : R⟦X⟧) (exp R⟦X⟧)) *
            (1 - C ((X : R⟦X⟧) ^ (j + 1)) * rescale (-2 : R⟦X⟧) (exp R⟦X⟧)) *
            C (Ring.inverse ((1 - (X : R⟦X⟧) ^ (j + 1)) ^ 2)) := by
  let g : ℕ → (R⟦X⟧)⟦X⟧ := fun j ↦
    (1 - C ((X : R⟦X⟧) ^ (j + 1)) * rescale (2 : R⟦X⟧) (exp R⟦X⟧)) *
      (1 - C ((X : R⟦X⟧) ^ (j + 1)) * rescale (-2 : R⟦X⟧) (exp R⟦X⟧)) *
      C (Ring.inverse ((1 - (X : R⟦X⟧) ^ (j + 1)) ^ 2))
  let P : (R⟦X⟧)⟦X⟧ := mk fun n ↦ mk fun m ↦ coeff m (coeff n (dividedSinh R⟦X⟧ *
    ∏ j ∈ Finset.range m, g j))
  have hhas : HasProd g (mk fun n ↦ mk fun m ↦ coeff m (coeff n (∏ j ∈ Finset.range m, g j))) := by
    rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]; intro n
    rw [WithPiTopology.tendsto_iff_coeff_tendsto]; intro m
    refine tendsto_atTop_of_eventually_const (i₀ := Finset.range m) fun s hs ↦ ?_
    rw [coeff_mk, coeff_mk]; exact coeff_prod_omegaFac_eventually_const n m s hs
  have hP_eq : dividedSinh R⟦X⟧ * ∏' j : ℕ, g j = P := by
    ext n m; rw [coeff_mul, map_sum, coeff_mk, coeff_mk, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_le : q.2 ≤ m := Finset.HasAntidiagonal.antidiagonal.snd_le hq
    congr 1; rw [hhas.tprod_eq, coeff_mk, coeff_mk]
    exact (coeff_prod_omegaFac_eventually_const p.2 q.2
      (Finset.range m) (Finset.range_mono hq_le)).symm
  rw [hP_eq]; ext n m; rw [coeff_mk, coeff_mk]
  have hmap := congrArg (algebraMap ℚ R) (coeff_ramanujanOmegaSeries_eq_prod_rat n m)
  have hLHS : algebraMap ℚ R (coeff m (coeff n (ramanujanOmegaSeries ℚ))) =
    coeff m (coeff n (ramanujanOmegaSeries R)) := by
    rw [← coeff_map (algebraMap ℚ R), ← coeff_map (map (algebraMap ℚ R)), map_ramanujanOmegaSeries]
  have hRHS : algebraMap ℚ R (coeff m (coeff n (dividedSinh ℚ⟦X⟧ * ∏ j ∈ Finset.range m,
        (1 - C ((X : ℚ⟦X⟧) ^ (j + 1)) * rescale (2 : ℚ⟦X⟧) (exp ℚ⟦X⟧)) *
          (1 - C ((X : ℚ⟦X⟧) ^ (j + 1)) * rescale (-2 : ℚ⟦X⟧) (exp ℚ⟦X⟧)) *
          C (Ring.inverse ((1 - (X : ℚ⟦X⟧) ^ (j + 1)) ^ 2))))) =
      coeff m (coeff n (dividedSinh R⟦X⟧ * ∏ j ∈ Finset.range m, g j)) := by
    rw [← coeff_map (algebraMap ℚ R), ← coeff_map (map (algebraMap ℚ R)), map_mul,
      map_dividedSinh, map_prod]
    congr 3; refine Finset.prod_congr rfl fun j _ ↦ ?_; dsimp only [g]
    simp only [map_mul, map_sub, map_one, map_C, map_pow, map_X, ← rescale_map, map_exp,
      map_ringInverse_one_sub_X_pow_sq, map_ofNat (map (algebraMap ℚ R)) 2, map_neg]
  rw [← hLHS, ← hRHS, hmap]

open scoped _root_.PowerSeries.WithPiTopology in
/-- **Infinite product formula for `Ω(X)` (`sinh^2 X` form)**: over any commutative topological
`T2` `ℚ`-algebra `R`,
`Ω(X) = (sinh X / X) * ∏_{j ≥ 1} (1 - 4 q^j (1 - q^j)^{-2} sinh^2 X)` in `(R⟦X⟧)⟦X⟧`. -/
theorem ramanujanOmegaSeries_eq_dividedSinh_mul_tprod_sinh
    (R : Type*) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [T2Space R] :
    ramanujanOmegaSeries R =
      dividedSinh R⟦X⟧ *
        ∏' j : ℕ,
          (1 - C (4 * (X : R⟦X⟧) ^ (j + 1) * Ring.inverse ((1 - (X : R⟦X⟧) ^ (j + 1)) ^ 2)) *
            sinh R⟦X⟧ ^ 2) := by
  rw [ramanujanOmegaSeries_eq_dividedSinh_mul_tprod]; congr 1; refine tprod_congr fun j ↦ ?_
  set q : R⟦X⟧ := (X : R⟦X⟧) ^ (j + 1)
  have hu : IsUnit ((1 - q) ^ 2) := (isUnit_iff_constantCoeff.mpr (by simp [q])).pow 2
  set u : R⟦X⟧ := Ring.inverse ((1 - q) ^ 2)
  have hCu : (1 - C q) ^ 2 * C u = 1 := by
    have h : C ((1 - q) ^ 2) * C u = 1 := by rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
    simpa [map_sub, map_pow, map_one] using h
  have he_em : rescale (2 : R⟦X⟧) (exp R⟦X⟧) * rescale (-2 : R⟦X⟧) (exp R⟦X⟧) = 1 := by
    simpa using rescale_exp_mul_rescale_neg_exp (2 : R⟦X⟧)
  have hsinh_sq : (4 : (R⟦X⟧)⟦X⟧) * sinh R⟦X⟧ ^ 2 =
      rescale (2 : R⟦X⟧) (exp R⟦X⟧) + rescale (-2 : R⟦X⟧) (exp R⟦X⟧) - 2 := by
    rw [sinh_def]
    have h4 : (4 : (R⟦X⟧)⟦X⟧) * C (algebraMap ℚ R⟦X⟧ (1 / 2 : ℚ)) ^ 2 = 1 := by
      rw [← map_pow, ← map_ofNat C 4, ← map_mul,
        show (4 : R⟦X⟧) * algebraMap ℚ R⟦X⟧ (1 / 2 : ℚ) ^ 2 = 1 by
          rw [← map_ofNat (algebraMap ℚ R⟦X⟧) 4, ← map_pow, ← map_mul, show (4 : ℚ) *
            (1 / 2 : ℚ) ^ 2 = 1 by norm_num,
            map_one], map_one]
    have he1 : exp R⟦X⟧ * exp R⟦X⟧ = rescale (2 : R⟦X⟧) (exp R⟦X⟧) :=
      by simpa using rescale_exp_mul_self (1 : R⟦X⟧)
    have he2 : evalNegHom (exp R⟦X⟧) * evalNegHom (exp R⟦X⟧) = rescale (-2 : R⟦X⟧) (exp R⟦X⟧) := by
      change rescale (-1 : R⟦X⟧) (exp R⟦X⟧) * rescale (-1 : R⟦X⟧) (exp R⟦X⟧) = _
      rw [rescale_exp_mul_self, show (2 : R⟦X⟧) * -1 = -2 by ring]
    have he3 : exp R⟦X⟧ * evalNegHom (exp R⟦X⟧) = 1 := exp_mul_exp_neg_eq_one
    calc (4 : (R⟦X⟧)⟦X⟧) * (C (algebraMap ℚ R⟦X⟧ (1 / 2 : ℚ)) *
      (exp R⟦X⟧ - evalNegHom (exp R⟦X⟧))) ^ 2
        = ((4 : (R⟦X⟧)⟦X⟧) * C (algebraMap ℚ R⟦X⟧ (1 / 2 : ℚ)) ^ 2) *
            (exp R⟦X⟧ * exp R⟦X⟧ + evalNegHom (exp R⟦X⟧) * evalNegHom (exp R⟦X⟧) -
              2 * (exp R⟦X⟧ * evalNegHom (exp R⟦X⟧))) := by ring
      _ = _ := by rw [h4, one_mul, he1, he2, he3, mul_one]
  calc (1 - C q * rescale (2 : R⟦X⟧) (exp R⟦X⟧)) * (1 - C q * rescale (-2 : R⟦X⟧) (exp R⟦X⟧)) * C u
      = ((1 - C q) ^ 2 - C q * (rescale (2 : R⟦X⟧) (exp R⟦X⟧) +
        rescale (-2 : R⟦X⟧) (exp R⟦X⟧) - 2)) * C u +
          C q ^ 2 * (rescale (2 : R⟦X⟧) (exp R⟦X⟧) * rescale (-2 : R⟦X⟧) (exp R⟦X⟧) - 1) *
            C u := by ring
    _ = ((1 - C q) ^ 2 * C u) - C q * C u * (4 * sinh R⟦X⟧ ^ 2) := by
          rw [he_em, sub_self, mul_zero, zero_mul, add_zero, hsinh_sq]; ring
    _ = 1 - C (4 * q * u) * sinh R⟦X⟧ ^ 2 := by rw [hCu]; simp only [map_mul, map_ofNat]; ring

end OmegaInfiniteProduct

end EisensteinLogProofs

section NonVacuity

/-- Non-vacuity witness: over any commutative ring `R` with `24 ≠ 0`, `J_3(q) - J(q)` has
linear coefficient `-24 ≠ 0` (so `ramanujanUSeries R 1 ≠ 1` and
`jacobiOddMomentSeries R 1 ≠ jacobiCubeSeries R`). -/
theorem coeff_one_ramanujanUSeries_one (R : Type*) [CommRing R]
    (h24 : (24 : R) ≠ 0) : coeff 1 (ramanujanUSeries R 1) ≠ 0 := by
  have h := congrArg (coeff 1) (jacobiCubeSeries_mul_ramanujanUSeries R 1)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  simp only [Nat.sub_zero, Nat.sub_self] at h
  have hJ0 : coeff 0 (jacobiCubeSeries R) = 1 := by
    rw [coeff_zero_eq_constantCoeff, constantCoeff_jacobiCubeSeries]
  have hU0 : coeff 0 (ramanujanUSeries R 1) = 1 := by
    rw [coeff_zero_eq_constantCoeff, constantCoeff_ramanujanUSeries]
  have hJ1 : coeff 1 (jacobiCubeSeries R) = -3 := by
    have := coeff_jacobiCubeSeries_tri R 1
    norm_num at this
    exact this
  have hJ3 : coeff 1 (jacobiOddMomentSeries R 1) = -27 := by
    have := coeff_jacobiOddMomentSeries_tri R 1 1
    norm_num at this
    exact this
  rw [hJ0, hU0, hJ1, hJ3, one_mul, mul_one] at h
  intro h0
  rw [h0, zero_add] at h
  exact h24 (by linear_combination h)

end NonVacuity

end PaperLib.PowerSeries
