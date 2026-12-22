module

public import PaperLib.NumberTheory.Supercongruence.CyclotomicPochhammer

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Local Gaussian and Fifth-Cyclotomic Extensions

Field structures, characteristic-zero instances, norm-based unit lifting modulo $p$, and
nonvanishing criteria for the Gaussian and $5$th-cyclotomic extensions over $\mathbb{Q}$ and
$\mathbb{Z}_{(p)}$, building on `PaperLib.NumberTheory.Supercongruence.CyclotomicPochhammer`:

1. **Gaussian rational field and $p$-local Gaussian ring (`NumberTheory.gaussPoly`)**:
   monicity, degree, irreducibility of $X^2 + 1$ over $\mathbb{Q}$, field and characteristic-zero
   instances on $\mathbb{Q}(i)$, unit lifting modulo $p$ in $\mathbb{Z}_{(p)}[i]$ via complex
   conjugation norm descent (`NumberTheory.gaussLocal_isUnit_of_dvd_sub`), and linear nonvanishing
   (`NumberTheory.gaussRat_of_add_mul_root_ne_zero`).
2. **Fifth-cyclotomic rational field and $p$-local cyclotomic ring (`NumberTheory.cyclo5Poly`)**:
   monicity, degree, irreducibility of $\Phi_5(X) = X^4 + X^3 + X^2 + X + 1$ over $\mathbb{Q}$,
   field and characteristic-zero instances on $\mathbb{Q}(\zeta_5)$, unit lifting modulo $p$ in
   $\mathbb{Z}_{(p)}[\zeta_5]$ via order-$4$ Galois norm descent
   (`NumberTheory.cyclo5Local_isUnit_of_dvd_sub`), cubic nonvanishing
   (`NumberTheory.cyclo5Rat_linear_ne_zero`), and the triple product witness
   (`NumberTheory.fifth_root_triple_prod_cyclo5Rat`).

## Main declarations

- `NumberTheory.gaussPoly`, `NumberTheory.gaussPoly_def`, `NumberTheory.gaussPoly_monic`,
  `NumberTheory.gaussPoly_natDegree`, `NumberTheory.gaussPoly_root_sq`,
  `NumberTheory.irreducible_gaussPoly_rat`, `NumberTheory.instFieldAdjoinRootGaussRat`,
  `NumberTheory.instCharZeroAdjoinRootGaussRat`, `NumberTheory.gaussLocal_isUnit_of_dvd_sub`,
  `NumberTheory.gaussRat_of_add_mul_root_ne_zero`.
- `NumberTheory.cyclo5Poly`, `NumberTheory.cyclo5Poly_def`, `NumberTheory.cyclo5Poly_monic`,
  `NumberTheory.cyclo5Poly_natDegree`, `NumberTheory.cyclo5Poly_root_sum`,
  `NumberTheory.cyclo5Poly_root_pow_five`, `NumberTheory.irreducible_cyclo5Poly_rat`,
  `NumberTheory.instFieldAdjoinRootCyclo5Rat`, `NumberTheory.instCharZeroAdjoinRootCyclo5Rat`,
  `NumberTheory.cyclo5Local_isUnit_of_dvd_sub`, `NumberTheory.cyclo5Rat_linear_ne_zero`,
  `NumberTheory.fifth_root_triple_prod_cyclo5Rat`.

## References

* Victor J. W. Guo, Ji-Cai Liu, Michael J. Schlosser, *An extension of a supercongruence of Long
  and Ramakrishna*, arXiv:2012.13672 (2020) (source licensed under CC0 1.0).
-/

@[expose] public section

open Polynomial

namespace NumberTheory

private lemma dvd_sub_mul_of_dvd_sub' {R : Type*} [CommRing R] {d a a₀ b b₀ : R}
    (ha : d ∣ a - a₀) (hb : d ∣ b - b₀) : d ∣ a * b - a₀ * b₀ := by
  have hsplit : a * b - a₀ * b₀ = (a - a₀) * b + a₀ * (b - b₀) := by ring
  rw [hsplit]
  exact dvd_add (dvd_mul_of_dvd_left ha b) (dvd_mul_of_dvd_right hb a₀)

/-! ### Gaussian Rational Field and Local Ring -/

/-- The defining polynomial $X^2 + 1 \in \mathbb{Z}[X]$ of the Gaussian extension. -/
noncomputable def gaussPoly : ℤ[X] :=
  X ^ 2 + 1

/-- Definitional formula for `NumberTheory.gaussPoly`. -/
theorem gaussPoly_def : gaussPoly = X ^ 2 + 1 :=
  rfl

/-- `NumberTheory.gaussPoly` is monic. -/
theorem gaussPoly_monic : gaussPoly.Monic := by
  rw [gaussPoly_def]
  exact Polynomial.monic_X_pow_add_C 1 (by decide)

/-- The degree of `NumberTheory.gaussPoly` is $2$. -/
@[simp, grind =]
theorem gaussPoly_natDegree : gaussPoly.natDegree = 2 := by
  rw [gaussPoly_def]
  exact Polynomial.natDegree_X_pow_add_C

/-- In `AdjoinRoot (gaussPoly.map (Int.castRingHom R))`, the adjoined root satisfies $i^2 = -1$. -/
theorem gaussPoly_root_sq (R : Type*) [CommRing R] :
    (AdjoinRoot.root (gaussPoly.map (Int.castRingHom R))) ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root (gaussPoly.map (Int.castRingHom R))
  have hmap : gaussPoly.map (Int.castRingHom R) = (X ^ 2 + 1 : R[X]) := by
    rw [gaussPoly_def]
    simp
  have h' : ((X ^ 2 + 1 : R[X]).eval₂ (AdjoinRoot.of (gaussPoly.map (Int.castRingHom R)))
      (AdjoinRoot.root (gaussPoly.map (Int.castRingHom R)))) = 0 := by
    rw [← hmap]
    exact h
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h'
  linear_combination h'

/-- The polynomial $X^2 + 1$ is irreducible over $\mathbb{Q}$. -/
theorem irreducible_gaussPoly_rat : Irreducible (gaussPoly.map (Int.castRingHom ℚ)) := by
  have hEq : gaussPoly.map (Int.castRingHom ℚ) = Polynomial.cyclotomic 4 ℚ := by
    have h4 : Polynomial.cyclotomic (2 ^ (1 + 1)) ℚ =
        ∑ i ∈ Finset.range 2, (X ^ 2 ^ 1) ^ i :=
      Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two
    rw [show (4 : ℕ) = 2 ^ (1 + 1) by norm_num, h4, gaussPoly_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      zero_add, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    ring
  rw [hEq]
  exact Polynomial.cyclotomic.irreducible_rat (by norm_num)

/-- Field structure on $\mathbb{Q}(i) = \mathbb{Q}[X]/(X^2 + 1)$. -/
noncomputable instance instFieldAdjoinRootGaussRat :
    Field (AdjoinRoot (gaussPoly.map (Int.castRingHom ℚ))) :=
  have : Fact (Irreducible (gaussPoly.map (Int.castRingHom ℚ))) := ⟨irreducible_gaussPoly_rat⟩
  AdjoinRoot.instField

/-- Characteristic-zero instance on $\mathbb{Q}(i) = \mathbb{Q}[X]/(X^2 + 1)$. -/
instance instCharZeroAdjoinRootGaussRat :
    CharZero (AdjoinRoot (gaussPoly.map (Int.castRingHom ℚ))) :=
  charZero_of_injective_ringHom (AdjoinRoot.of _).injective

/-- Unit lifting modulo $p$ in the $p$-local Gaussian ring $\mathbb{Z}_{(p)}[i]$: for a prime $p$,
if $u \in \mathbb{Z}_{(p)}$ is a unit and $p \mid x - \mathrm{of}(u)$ in $\mathbb{Z}_{(p)}[i]$,
then $x$ is a unit in $\mathbb{Z}_{(p)}[i]$. -/
theorem gaussLocal_isUnit_of_dvd_sub {p : ℕ} [Fact p.Prime]
    {u : Rat.pLocalSubring p}
    {x : AdjoinRoot (gaussPoly.map (Int.castRingHom (Rat.pLocalSubring p)))}
    (hu : IsUnit u)
    (hx : (p : AdjoinRoot (gaussPoly.map (Int.castRingHom (Rat.pLocalSubring p)))) ∣
      x - AdjoinRoot.of _ u) :
    IsUnit x := by
  let fR : (Rat.pLocalSubring p)[X] := gaussPoly.map (Int.castRingHom (Rat.pLocalSubring p))
  let i : AdjoinRoot fR := AdjoinRoot.root fR
  have hfR : fR.Monic := gaussPoly_monic.map _
  have hi2 : i ^ 2 = -1 := gaussPoly_root_sq (Rat.pLocalSubring p)
  have hfREq : fR = X ^ 2 + 1 := by
    change gaussPoly.map (Int.castRingHom (Rat.pLocalSubring p)) = X ^ 2 + 1
    rw [gaussPoly_def]
    simp
  let σ : AdjoinRoot fR →+* AdjoinRoot fR :=
    AdjoinRoot.lift (AdjoinRoot.of fR) (-i) (by
      have hEv : (X ^ 2 + 1 : (Rat.pLocalSubring p)[X]).eval₂ (AdjoinRoot.of fR) (-i) = 0 := by
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
        linear_combination hi2
      rw [← hfREq] at hEv
      exact hEv)
  set r : (Rat.pLocalSubring p)[X] := AdjoinRoot.modByMonicHom hfR x
  have hrDeg : r.degree < fR.degree := by
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    dsimp only [r]
    rw [AdjoinRoot.modByMonicHom_mk]
    exact Polynomial.degree_modByMonic_lt g hfR
  have hfDeg : fR.degree = 2 := by
    rw [Polynomial.degree_eq_natDegree hfR.ne_zero]
    have hnd : fR.natDegree = 2 := by
      dsimp only [fR]
      rw [gaussPoly_monic.natDegree_map, gaussPoly_natDegree]
    exact_mod_cast hnd
  have hrSum : r = C (r.coeff 0) + C (r.coeff 1) * X := by
    have hsum := Polynomial.sum_modByMonic_coeff hfR (p := r) (n := 2) (by rw [hfDeg]; rfl)
    rw [(Polynomial.modByMonic_eq_self_iff hfR).mpr hrDeg] at hsum
    conv_lhs => rw [← hsum]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Polynomial.monomial_zero_left]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
  set a : Rat.pLocalSubring p := r.coeff 0
  set b : Rat.pLocalSubring p := r.coeff 1
  have hxEq : x = AdjoinRoot.of fR a + AdjoinRoot.of fR b * i := by
    have hmk : AdjoinRoot.mk fR r = x := AdjoinRoot.mk_leftInverse hfR x
    rw [← hmk, hrSum]
    simp [i]
  have hσx : σ x = AdjoinRoot.of fR a - AdjoinRoot.of fR b * i := by
    rw [hxEq, map_add, map_mul]
    have h1 : σ (AdjoinRoot.of fR a) = AdjoinRoot.of fR a := AdjoinRoot.lift_of _
    have h2 : σ (AdjoinRoot.of fR b) = AdjoinRoot.of fR b := AdjoinRoot.lift_of _
    have h3 : σ i = -i := AdjoinRoot.lift_root _
    rw [h1, h2, h3]
    ring
  have hNorm : x * σ x = AdjoinRoot.of fR (a ^ 2 + b ^ 2) := by
    rw [hσx, hxEq, map_add, map_pow, map_pow]
    linear_combination -AdjoinRoot.of fR b ^ 2 * hi2
  have hσDvd : (p : AdjoinRoot fR) ∣ σ x - AdjoinRoot.of fR u := by
    obtain ⟨w, hw⟩ := hx
    refine ⟨σ w, ?_⟩
    have hσu : σ (AdjoinRoot.of fR u) = AdjoinRoot.of fR u := AdjoinRoot.lift_of _
    have hw' : x - AdjoinRoot.of fR u = (p : AdjoinRoot fR) * w := hw
    have := congrArg σ hw'
    simpa only [map_sub, map_mul, map_natCast, hσu] using this
  have hNormDvd : (p : AdjoinRoot fR) ∣ AdjoinRoot.of fR (a ^ 2 + b ^ 2 - u ^ 2) := by
    have hEq : AdjoinRoot.of fR (a ^ 2 + b ^ 2 - u ^ 2) =
        x * σ x - AdjoinRoot.of fR u * AdjoinRoot.of fR u := by
      rw [map_sub, ← hNorm, map_pow, sq]
    rw [hEq]
    exact dvd_sub_mul_of_dvd_sub' hx hσDvd
  have hBaseDvd : (p : Rat.pLocalSubring p) ∣ a ^ 2 + b ^ 2 - u ^ 2 := by
    have h1 := monicAdjoin_pow_dvd_of_dvd gaussPoly_monic (by rw [gaussPoly_natDegree]; omega)
      (a ^ 2 + b ^ 2 - u ^ 2) 1 (by simpa only [pow_one] using hNormDvd)
    simpa only [pow_one] using h1
  have hUnitNorm : IsUnit (a ^ 2 + b ^ 2) :=
    Rat.pLocalSubring_isUnit_of_dvd_sub (hu.pow 2) hBaseDvd
  have hUnitProd : IsUnit (x * σ x) := hNorm ▸ hUnitNorm.map (AdjoinRoot.of fR)
  exact isUnit_of_mul_isUnit_left hUnitProd

/-- Nonvanishing criterion in $\mathbb{Q}(i)$: if $b \ne 0$, then $a + b i \ne 0$. -/
theorem gaussRat_of_add_mul_root_ne_zero {a b : ℚ} (hb : b ≠ 0) :
    AdjoinRoot.of (gaussPoly.map (Int.castRingHom ℚ)) a +
      AdjoinRoot.of (gaussPoly.map (Int.castRingHom ℚ)) b *
        AdjoinRoot.root (gaussPoly.map (Int.castRingHom ℚ)) ≠ 0 := by
  let fQ : ℚ[X] := gaussPoly.map (Int.castRingHom ℚ)
  have hfQ : fQ.Monic := gaussPoly_monic.map _
  have hEq : AdjoinRoot.of fQ a + AdjoinRoot.of fQ b * AdjoinRoot.root fQ =
      AdjoinRoot.mk fQ (C a + C b * X) := by
    simp
  change AdjoinRoot.of fQ a + AdjoinRoot.of fQ b * AdjoinRoot.root fQ ≠ 0
  rw [hEq]
  have hne : (C a + C b * X : ℚ[X]) ≠ 0 := by
    intro h0
    have hc := congrArg (fun P : ℚ[X] ↦ P.coeff 1) h0
    simp [hb] at hc
  have hdeg : (C a + C b * X : ℚ[X]).degree < fQ.degree := by
    have hfDeg : fQ.degree = 2 := by
      rw [Polynomial.degree_eq_natDegree hfQ.ne_zero]
      have hnd : fQ.natDegree = 2 := by
        dsimp only [fQ]
        rw [gaussPoly_monic.natDegree_map, gaussPoly_natDegree]
      exact_mod_cast hnd
    rw [hfDeg]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      exact lt_of_le_of_lt (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le) (by decide)
  exact AdjoinRoot.mk_ne_zero_of_degree_lt hfQ hne hdeg

/-! ### Fifth-Cyclotomic Rational Field and Local Ring -/

/-- The $5$th cyclotomic polynomial $X^4 + X^3 + X^2 + X + 1 \in \mathbb{Z}[X]$. -/
noncomputable def cyclo5Poly : ℤ[X] :=
  X ^ 4 + X ^ 3 + X ^ 2 + X + 1

/-- Definitional formula for `NumberTheory.cyclo5Poly`. -/
theorem cyclo5Poly_def : cyclo5Poly = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 :=
  rfl

private lemma degree_cubic_lt_four {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ : R) :
    (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3).degree < (4 : WithBot ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        exact lt_of_le_of_lt (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le) (by decide)
    · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      exact lt_of_le_of_lt (add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le 2))
        (by decide)
  · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    exact lt_of_le_of_lt (add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le 3))
      (by decide)

private lemma degree_cyclo5_tail_lt :
    (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).degree < (X ^ 4 : ℤ[X]).degree := by
  have hTail : (X ^ 3 + X ^ 2 + X + 1 : ℤ[X]) =
      C 1 + C 1 * X + C 1 * X ^ 2 + C 1 * X ^ 3 := by
    simp only [map_one, one_mul]
    ring
  rw [hTail, Polynomial.degree_X_pow]
  exact degree_cubic_lt_four (1 : ℤ) 1 1 1

/-- `NumberTheory.cyclo5Poly` is monic. -/
theorem cyclo5Poly_monic : cyclo5Poly.Monic := by
  have hEq : cyclo5Poly = X ^ 4 + (X ^ 3 + X ^ 2 + X + 1) := by
    rw [cyclo5Poly_def]; ring
  rw [hEq]
  exact Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 4) degree_cyclo5_tail_lt

/-- The degree of `NumberTheory.cyclo5Poly` is $4$. -/
@[simp, grind =]
theorem cyclo5Poly_natDegree : cyclo5Poly.natDegree = 4 := by
  have hEq : cyclo5Poly = X ^ 4 + (X ^ 3 + X ^ 2 + X + 1) := by
    rw [cyclo5Poly_def]; ring
  rw [hEq, Polynomial.natDegree_add_eq_left_of_degree_lt degree_cyclo5_tail_lt,
    Polynomial.natDegree_X_pow]

/-- In `AdjoinRoot (cyclo5Poly.map (Int.castRingHom R))`, the adjoined root satisfies
$1 + \zeta + \zeta^2 + \zeta^3 + \zeta^4 = 0$. -/
theorem cyclo5Poly_root_sum (R : Type*) [CommRing R] :
    1 + AdjoinRoot.root (cyclo5Poly.map (Int.castRingHom R)) +
      AdjoinRoot.root (cyclo5Poly.map (Int.castRingHom R)) ^ 2 +
      AdjoinRoot.root (cyclo5Poly.map (Int.castRingHom R)) ^ 3 +
      AdjoinRoot.root (cyclo5Poly.map (Int.castRingHom R)) ^ 4 = 0 := by
  have h := AdjoinRoot.eval₂_root (cyclo5Poly.map (Int.castRingHom R))
  have hmap : cyclo5Poly.map (Int.castRingHom R) = (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : R[X]) := by
    rw [cyclo5Poly_def]
    simp
  have h' : ((X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : R[X]).eval₂
      (AdjoinRoot.of (cyclo5Poly.map (Int.castRingHom R)))
      (AdjoinRoot.root (cyclo5Poly.map (Int.castRingHom R)))) = 0 := by
    rw [← hmap]
    exact h
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one] at h'
  linear_combination h'

/-- In `AdjoinRoot (cyclo5Poly.map (Int.castRingHom R))`, the adjoined root satisfies
$\zeta^5 = 1$. -/
theorem cyclo5Poly_root_pow_five (R : Type*) [CommRing R] :
    AdjoinRoot.root (cyclo5Poly.map (Int.castRingHom R)) ^ 5 = 1 := by
  have h := cyclo5Poly_root_sum R
  linear_combination (AdjoinRoot.root (cyclo5Poly.map (Int.castRingHom R)) - 1) * h

/-- The $5$th cyclotomic polynomial $X^4 + X^3 + X^2 + X + 1$ is irreducible over $\mathbb{Q}$. -/
theorem irreducible_cyclo5Poly_rat : Irreducible (cyclo5Poly.map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hEq : cyclo5Poly.map (Int.castRingHom ℚ) = Polynomial.cyclotomic 5 ℚ := by
    rw [Polynomial.cyclotomic_prime ℚ 5, cyclo5Poly_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    ring
  rw [hEq]
  exact Polynomial.cyclotomic.irreducible_rat (by norm_num)

/-- Field structure on $\mathbb{Q}(\zeta_5) = \mathbb{Q}[X]/(\Phi_5)$. -/
noncomputable instance instFieldAdjoinRootCyclo5Rat :
    Field (AdjoinRoot (cyclo5Poly.map (Int.castRingHom ℚ))) :=
  have : Fact (Irreducible (cyclo5Poly.map (Int.castRingHom ℚ))) := ⟨irreducible_cyclo5Poly_rat⟩
  AdjoinRoot.instField

/-- Characteristic-zero instance on $\mathbb{Q}(\zeta_5) = \mathbb{Q}[X]/(\Phi_5)$. -/
instance instCharZeroAdjoinRootCyclo5Rat :
    CharZero (AdjoinRoot (cyclo5Poly.map (Int.castRingHom ℚ))) :=
  charZero_of_injective_ringHom (AdjoinRoot.of _).injective

private lemma cyclo5_fixed_eq_of {R : Type*} [CommRing R] [Nontrivial R]
    (σ : AdjoinRoot (cyclo5Poly.map (Int.castRingHom R)) →ₐ[R]
      AdjoinRoot (cyclo5Poly.map (Int.castRingHom R)))
    (hσ_root : σ (AdjoinRoot.root _) = AdjoinRoot.root _ ^ 2)
    {y : AdjoinRoot (cyclo5Poly.map (Int.castRingHom R))} (hy : σ y = y) :
    ∃ d₀ : R, y = AdjoinRoot.of _ d₀ := by
  let fR : R[X] := cyclo5Poly.map (Int.castRingHom R)
  let ζ : AdjoinRoot fR := AdjoinRoot.root fR
  have hfR : fR.Monic := cyclo5Poly_monic.map _
  have hζ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := cyclo5Poly_root_sum R
  have hζ5 : ζ ^ 5 = 1 := cyclo5Poly_root_pow_five R
  have hσ_of : ∀ c : R, σ (AdjoinRoot.of fR c) = AdjoinRoot.of fR c := fun c ↦ by
    change σ (algebraMap R (AdjoinRoot fR) c) = algebraMap R (AdjoinRoot fR) c
    exact σ.commutes c
  set r : R[X] := AdjoinRoot.modByMonicHom hfR y
  have hrDeg : r.degree < fR.degree := by
    obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective y
    dsimp only [r]
    rw [← hg, AdjoinRoot.modByMonicHom_mk]
    exact Polynomial.degree_modByMonic_lt g hfR
  have hfDeg : fR.degree = 4 := by
    rw [Polynomial.degree_eq_natDegree hfR.ne_zero]
    have hnd : fR.natDegree = 4 := by
      dsimp only [fR]
      rw [cyclo5Poly_monic.natDegree_map, cyclo5Poly_natDegree]
    exact_mod_cast hnd
  have hrSum : r = C (r.coeff 0) + C (r.coeff 1) * X + C (r.coeff 2) * X ^ 2 +
      C (r.coeff 3) * X ^ 3 := by
    have hsum := Polynomial.sum_modByMonic_coeff hfR (p := r) (n := 4) (by rw [hfDeg]; rfl)
    rw [(Polynomial.modByMonic_eq_self_iff hfR).mpr hrDeg] at hsum
    conv_lhs => rw [← hsum]
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
      ← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, mul_one, pow_one]
    rfl
  set d₀ : R := r.coeff 0
  set d₁ : R := r.coeff 1
  set d₂ : R := r.coeff 2
  set d₃ : R := r.coeff 3
  have hyEq : y = AdjoinRoot.of fR d₀ + AdjoinRoot.of fR d₁ * ζ +
      AdjoinRoot.of fR d₂ * ζ ^ 2 + AdjoinRoot.of fR d₃ * ζ ^ 3 := by
    have hmk : AdjoinRoot.mk fR r = y := AdjoinRoot.mk_leftInverse hfR y
    rw [← hmk, hrSum]
    simp [ζ]
  have hDiffZero : AdjoinRoot.mk fR
      (C (-d₂) + C (d₃ - d₂ - d₁) * X + C (d₁ - 2 * d₂) * X ^ 2 + C (-d₂ - d₃) * X ^ 3) = 0 := by
    have hσζ : σ ζ = ζ ^ 2 := hσ_root
    have hσy' : σ y = AdjoinRoot.of fR d₀ + AdjoinRoot.of fR d₁ * ζ ^ 2 +
        AdjoinRoot.of fR d₂ * ζ ^ 4 + AdjoinRoot.of fR d₃ * ζ ^ 6 := by
      rw [hyEq]
      simp only [map_add, map_mul, map_pow, hσ_of, hσζ]
      ring
    have hSub0 : σ y - y = 0 := sub_eq_zero.mpr hy
    rw [← hSub0, hσy', hyEq]
    simp only [map_add, map_sub, map_neg, map_mul, map_ofNat, map_pow, AdjoinRoot.mk_C,
      AdjoinRoot.mk_X]
    dsimp only [ζ] at hζ hζ5 ⊢
    linear_combination -AdjoinRoot.of fR d₂ * hζ - AdjoinRoot.of fR d₃ * AdjoinRoot.root fR * hζ5
  have hPolyZero : C (-d₂) + C (d₃ - d₂ - d₁) * X + C (d₁ - 2 * d₂) * X ^ 2 +
      C (-d₂ - d₃) * X ^ 3 = 0 := by
    by_contra hne
    exact AdjoinRoot.mk_ne_zero_of_degree_lt hfR hne
      (hfDeg.symm ▸ degree_cubic_lt_four _ _ _ _) hDiffZero
  have hd₂ : d₂ = 0 := by
    have hc := congrArg (fun P : R[X] ↦ P.coeff 0) hPolyZero
    simpa using hc
  have hd₃ : d₃ = 0 := by
    have hc := congrArg (fun P : R[X] ↦ P.coeff 3) hPolyZero
    simpa [hd₂] using hc
  have hd₁ : d₁ = 0 := by
    have hc := congrArg (fun P : R[X] ↦ P.coeff 2) hPolyZero
    simpa [hd₂] using hc
  exact ⟨d₀, by rw [hyEq, hd₁, hd₂, hd₃]; simp [fR]⟩

/-- Unit lifting modulo $p$ in the $p$-local $5$th-cyclotomic ring $\mathbb{Z}_{(p)}[\zeta_5]$:
for a prime $p$, if $u \in \mathbb{Z}_{(p)}$ is a unit and $p \mid x - \mathrm{of}(u)$ in
$\mathbb{Z}_{(p)}[\zeta_5]$, then $x$ is a unit in $\mathbb{Z}_{(p)}[\zeta_5]$. -/
theorem cyclo5Local_isUnit_of_dvd_sub {p : ℕ} [Fact p.Prime]
    {u : Rat.pLocalSubring p}
    {x : AdjoinRoot (cyclo5Poly.map (Int.castRingHom (Rat.pLocalSubring p)))}
    (hu : IsUnit u)
    (hx : (p : AdjoinRoot (cyclo5Poly.map (Int.castRingHom (Rat.pLocalSubring p)))) ∣
      x - AdjoinRoot.of _ u) :
    IsUnit x := by
  let fR : (Rat.pLocalSubring p)[X] := cyclo5Poly.map (Int.castRingHom (Rat.pLocalSubring p))
  let ζ : AdjoinRoot fR := AdjoinRoot.root fR
  have hζ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := cyclo5Poly_root_sum (Rat.pLocalSubring p)
  have hζ5 : ζ ^ 5 = 1 := cyclo5Poly_root_pow_five (Rat.pLocalSubring p)
  have hfREq : fR = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
    change cyclo5Poly.map (Int.castRingHom (Rat.pLocalSubring p)) = X ^ 4 + X ^ 3 + X ^ 2 + X + 1
    rw [cyclo5Poly_def]
    simp
  have hσEv : fR.eval₂ (Algebra.ofId (Rat.pLocalSubring p) (AdjoinRoot fR)) (ζ ^ 2) = 0 := by
    have hEv : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (Rat.pLocalSubring p)[X]).eval₂
        (Algebra.ofId (Rat.pLocalSubring p) (AdjoinRoot fR)) (ζ ^ 2) = 0 := by
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one]
      linear_combination hζ + (ζ ^ 3 + ζ) * hζ5
    rw [← hfREq] at hEv
    exact hEv
  let σ : AdjoinRoot fR →ₐ[Rat.pLocalSubring p] AdjoinRoot fR :=
    AdjoinRoot.liftAlgHom fR (Algebra.ofId (Rat.pLocalSubring p) (AdjoinRoot fR)) (ζ ^ 2) hσEv
  have hσ_root : σ ζ = ζ ^ 2 := by
    dsimp only [σ, ζ]
    exact AdjoinRoot.lift_root hσEv
  have hσ_of : ∀ c : Rat.pLocalSubring p, σ (AdjoinRoot.of fR c) = AdjoinRoot.of fR c := fun c ↦ by
    change σ (algebraMap (Rat.pLocalSubring p) (AdjoinRoot fR) c) =
      algebraMap (Rat.pLocalSubring p) (AdjoinRoot fR) c
    exact σ.commutes c
  have hσ4 : σ.comp (σ.comp (σ.comp σ)) = AlgHom.id (Rat.pLocalSubring p) (AdjoinRoot fR) := by
    apply AdjoinRoot.algHom_ext
    change σ (σ (σ (σ ζ))) = ζ
    simp only [hσ_root, map_pow]
    linear_combination (ζ ^ 11 + ζ ^ 6 + ζ) * hζ5
  have hσ4_apply : ∀ y : AdjoinRoot fR, σ (σ (σ (σ y))) = y := fun y ↦
    AlgHom.congr_fun hσ4 y
  set N : AdjoinRoot fR := x * σ x * σ (σ x) * σ (σ (σ x))
  have hσN : σ N = N := by
    dsimp only [N]
    simp only [map_mul, hσ4_apply]
    ring
  obtain ⟨d₀, hNOf⟩ := cyclo5_fixed_eq_of σ hσ_root hσN
  have hDvdStep : ∀ {y : AdjoinRoot fR}, (p : AdjoinRoot fR) ∣ y - AdjoinRoot.of fR u →
      (p : AdjoinRoot fR) ∣ σ y - AdjoinRoot.of fR u := by
    intro y hy
    obtain ⟨w, hw⟩ := hy
    refine ⟨σ w, ?_⟩
    have := congrArg σ hw
    simpa only [map_sub, map_mul, map_natCast, hσ_of] using this
  have h1 : (p : AdjoinRoot fR) ∣ σ x - AdjoinRoot.of fR u := hDvdStep hx
  have h2 : (p : AdjoinRoot fR) ∣ σ (σ x) - AdjoinRoot.of fR u := hDvdStep h1
  have h3 : (p : AdjoinRoot fR) ∣ σ (σ (σ x)) - AdjoinRoot.of fR u := hDvdStep h2
  have h12 : (p : AdjoinRoot fR) ∣ x * σ x - AdjoinRoot.of fR u * AdjoinRoot.of fR u :=
    dvd_sub_mul_of_dvd_sub' hx h1
  have h123 : (p : AdjoinRoot fR) ∣
      x * σ x * σ (σ x) - AdjoinRoot.of fR u * AdjoinRoot.of fR u * AdjoinRoot.of fR u :=
    dvd_sub_mul_of_dvd_sub' h12 h2
  have h1234 : (p : AdjoinRoot fR) ∣
      N - AdjoinRoot.of fR u * AdjoinRoot.of fR u * AdjoinRoot.of fR u * AdjoinRoot.of fR u :=
    dvd_sub_mul_of_dvd_sub' h123 h3
  have hNormDvd : (p : AdjoinRoot fR) ∣ AdjoinRoot.of fR (d₀ - u ^ 4) := by
    have hEq : AdjoinRoot.of fR (d₀ - u ^ 4) =
        N - AdjoinRoot.of fR u * AdjoinRoot.of fR u * AdjoinRoot.of fR u * AdjoinRoot.of fR u := by
      rw [map_sub, ← hNOf, map_pow]
      ring
    rw [hEq]
    exact h1234
  have hBaseDvd : (p : Rat.pLocalSubring p) ∣ d₀ - u ^ 4 := by
    have hDes := monicAdjoin_pow_dvd_of_dvd cyclo5Poly_monic (by rw [cyclo5Poly_natDegree]; omega)
      (d₀ - u ^ 4) 1 (by simpa only [pow_one] using hNormDvd)
    simpa only [pow_one] using hDes
  have hUnitNorm : IsUnit d₀ := Rat.pLocalSubring_isUnit_of_dvd_sub (hu.pow 4) hBaseDvd
  have hUnitN : IsUnit (x * (σ x * σ (σ x) * σ (σ (σ x)))) := by
    have hEq : x * (σ x * σ (σ x) * σ (σ (σ x))) = N := by dsimp only [N]; ring
    rw [hEq, hNOf]
    exact hUnitNorm.map (AdjoinRoot.of fR)
  exact isUnit_of_mul_isUnit_left hUnitN

/-- Nonvanishing criterion in $\mathbb{Q}(\zeta_5)$: if $(a_1, a_2, a_3) \ne (0, 0, 0)$ in
$\mathbb{Q}^3$, then $a_0 + a_1 \zeta + a_2 \zeta^2 + a_3 \zeta^3 \ne 0$ for every
$a_0 \in \mathbb{Q}$. -/
theorem cyclo5Rat_linear_ne_zero {a₀ a₁ a₂ a₃ : ℚ} (h : (a₁, a₂, a₃) ≠ (0, 0, 0)) :
    AdjoinRoot.of (cyclo5Poly.map (Int.castRingHom ℚ)) a₀ +
      AdjoinRoot.of (cyclo5Poly.map (Int.castRingHom ℚ)) a₁ *
        AdjoinRoot.root (cyclo5Poly.map (Int.castRingHom ℚ)) +
      AdjoinRoot.of (cyclo5Poly.map (Int.castRingHom ℚ)) a₂ *
        AdjoinRoot.root (cyclo5Poly.map (Int.castRingHom ℚ)) ^ 2 +
      AdjoinRoot.of (cyclo5Poly.map (Int.castRingHom ℚ)) a₃ *
        AdjoinRoot.root (cyclo5Poly.map (Int.castRingHom ℚ)) ^ 3 ≠ 0 := by
  let fQ : ℚ[X] := cyclo5Poly.map (Int.castRingHom ℚ)
  have hfQ : fQ.Monic := cyclo5Poly_monic.map _
  have hEq :
      AdjoinRoot.of fQ a₀ + AdjoinRoot.of fQ a₁ * AdjoinRoot.root fQ +
          AdjoinRoot.of fQ a₂ * AdjoinRoot.root fQ ^ 2 +
          AdjoinRoot.of fQ a₃ * AdjoinRoot.root fQ ^ 3 =
        AdjoinRoot.mk fQ (C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3) := by
    simp
  change AdjoinRoot.of fQ a₀ + AdjoinRoot.of fQ a₁ * AdjoinRoot.root fQ +
      AdjoinRoot.of fQ a₂ * AdjoinRoot.root fQ ^ 2 +
      AdjoinRoot.of fQ a₃ * AdjoinRoot.root fQ ^ 3 ≠ 0
  rw [hEq]
  have hne : (C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 : ℚ[X]) ≠ 0 := by
    intro h0
    have hc1 : a₁ = 0 := by
      have hc := congrArg (fun P : ℚ[X] ↦ P.coeff 1) h0
      simpa using hc
    have hc2 : a₂ = 0 := by
      have hc := congrArg (fun P : ℚ[X] ↦ P.coeff 2) h0
      simpa using hc
    have hc3 : a₃ = 0 := by
      have hc := congrArg (fun P : ℚ[X] ↦ P.coeff 3) h0
      simpa using hc
    exact h (by simp [hc1, hc2, hc3])
  have hfDeg : fQ.degree = 4 := by
    rw [Polynomial.degree_eq_natDegree hfQ.ne_zero]
    have hnd : fQ.natDegree = 4 := by
      dsimp only [fQ]
      rw [cyclo5Poly_monic.natDegree_map, cyclo5Poly_natDegree]
    exact_mod_cast hnd
  exact AdjoinRoot.mk_ne_zero_of_degree_lt hfQ hne
    (hfDeg.symm ▸ degree_cubic_lt_four a₀ a₁ a₂ a₃)

/-- Concrete non-vacuity witness: `NumberTheory.fifth_root_triple_prod` holds for the canonical
primitive $5$th root of unity $\zeta = \mathrm{root}(\Phi_5) \in \mathbb{Q}(\zeta_5)$. -/
theorem fifth_root_triple_prod_cyclo5Rat :
    (1 + 2 * AdjoinRoot.root (cyclo5Poly.map (Int.castRingHom ℚ)) +
        2 * AdjoinRoot.root (cyclo5Poly.map (Int.castRingHom ℚ)) ^ 2) *
      (1 + 2 * AdjoinRoot.root (cyclo5Poly.map (Int.castRingHom ℚ)) +
        2 * AdjoinRoot.root (cyclo5Poly.map (Int.castRingHom ℚ)) ^ 3) *
      (1 + 2 * AdjoinRoot.root (cyclo5Poly.map (Int.castRingHom ℚ)) ^ 2 +
        2 * AdjoinRoot.root (cyclo5Poly.map (Int.castRingHom ℚ)) ^ 3) = 5 :=
  fifth_root_triple_prod (cyclo5Poly_root_sum ℚ)

end NumberTheory
