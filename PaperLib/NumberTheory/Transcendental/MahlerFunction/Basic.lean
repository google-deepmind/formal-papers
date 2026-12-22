module

public import Mathlib.RingTheory.PowerSeries.Expand

import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# q-Mahler Power Series, Mahler Degree, and Mahler Eigenvalues

Over a commutative ring `R` and a nonzero base `q : ℕ`, the `i`-th *`q`-Mahler shift*
`PowerSeries.mahlerShift q i : R⟦X⟧ →ₐ[R] R⟦X⟧` substitutes `X ^ (q ^ i)` for `X` via
`PowerSeries.expand (q ^ i)`. A formal power series `M : R⟦X⟧` satisfies a *`q`-Mahler functional
equation* of order `d` with polynomial tuple `p : Fin (d + 1) → R[X]` (`PowerSeries.IsMahlerEq`)
when the outer coefficients `p 0` and `p (Fin.last d)` are both nonzero and
`∑ i : Fin (d + 1), (p i : R⟦X⟧) * mahlerShift q i M = 0`. A series `M` is *`q`-Mahler of degree
`d`* (`PowerSeries.IsMahlerOfDeg`) when `1 ≤ d` and such a tuple `p` exists, and *`q`-Mahler*
(`PowerSeries.IsMahler`) when it is `q`-Mahler of some positive degree `d`. Its *Mahler degree*
`PowerSeries.mahlerDegree q M : ℕ` is the minimal such `d ≥ 1` when `M` is `q`-Mahler, and `0`
otherwise. (While the definitions accept any `[NeZero q]`, the classical theory concerns `q ≥ 2`;
in the degenerate base `q = 1`, `mahlerShift 1 i` is the identity, so every series over a
nontrivial ring satisfies `1 · M - 1 · M = 0` and has `mahlerDegree 1 M = 1`.)

Associated to any polynomial tuple `p : Fin (d + 1) → R[X]` is its *Mahler characteristic
polynomial* `PowerSeries.mahlerCharPoly p = ∑ i, C ((p i).eval 1) * X ^ (d - i)`. Over an integral
domain `R`, any two degree-one `q`-Mahler equations `p` and `p'` for a nonzero series `M` satisfy
the cross-multiplication identity `p 0 * p' 1 = p' 0 * p 1` in `R[X]`. For a nonzero degree-one
`q`-Mahler series `M : ℤ⟦X⟧`, dividing a witnessing pair `(p 0, p 1)` by its greatest common
divisor in the Euclidean domain `ℚ[X]` produces coprime polynomials `(Q₀, Q₁)` whose evaluation
ratio `-Q₁.eval 1 / Q₀.eval 1` defines the canonical *degree-one Mahler eigenvalue*
`PowerSeries.mahlerEigenvalue q M : ℚ`. We prove that `mahlerEigenvalue q M` is independent of the
chosen equation: for every degree-one equation `p` of `M`, reducing `(p 0, p 1)` by its `ℚ[X]`-gcd
yields `mahlerEigenvalue q M`, and whenever `(p 0).eval 1 ≠ 0` we directly have
`mahlerEigenvalue q M = -((p 1).eval 1 : ℚ) / ((p 0).eval 1 : ℚ)` and vanishing of
`mahlerCharPoly p` at `mahlerEigenvalue q M` (even if another equation carries a shared `X - 1`
factor). In particular, any nonzero series satisfying `M = (P : ℤ⟦X⟧) * mahlerShift q 1 M` with
`P ≠ 0` has Mahler degree `1` and Mahler eigenvalue `P.eval 1`.

Finally, we construct three concrete witnesses:
* the unit power series `1 : ℤ⟦X⟧`, which has `mahlerDegree q 1 = 1` and
  `mahlerEigenvalue q 1 = 1`;
* the geometric series `mk (fun _ : ℕ ↦ (1 : ℤ))`, which satisfies
  `(1 - X)⁻¹ = (∑ j ∈ range q, X ^ j) * (1 - X ^ q)⁻¹` and has `mahlerDegree q _ = 1` and
  `mahlerEigenvalue q _ = q`;
* Mahler's lacunary series `PowerSeries.mahlerLacunary = ∑_{k ≥ 0} X ^ (2 ^ k) : ℤ⟦X⟧`, which
  satisfies `M(X) - M(X ^ 2) = X` and `X M(X) - (1 + X) M(X ^ 2) + M(X ^ 4) = 0`, is not rational
  over `ℤ[X]` (proved algebraically via dyadic coefficient gaps), satisfies no degree-one
  `2`-Mahler equation, and therefore has exact Mahler degree `mahlerDegree 2 mahlerLacunary = 2`.

## Main declarations

* `PowerSeries.mahlerShift`, `PowerSeries.mahlerShift_def`, `PowerSeries.mahlerShift_zero`,
  `PowerSeries.mahlerShift_one`, `PowerSeries.mahlerShift_add`,
  `PowerSeries.coeff_mahlerShift_mul`, `PowerSeries.constantCoeff_mahlerShift`,
  `PowerSeries.map_mahlerShift`: the `q`-Mahler shift endomorphism `M(X) ↦ M(X ^ (q ^ i))`.
* `PowerSeries.IsMahlerEq`, `PowerSeries.IsMahlerOfDeg`, `PowerSeries.IsMahler`,
  `PowerSeries.mahlerDegree`: `q`-Mahler functional equations, bounded-order predicates, and
  minimal Mahler degree.
* `PowerSeries.mahlerCharPoly`, `PowerSeries.eval_mahlerCharPoly`,
  `PowerSeries.mahlerCharPoly_one`: Mahler characteristic polynomial at `X = 1`.
* `PowerSeries.isMahlerEq_one_mul_eq`, `PowerSeries.isMahlerEq_one_reduced_unit_mul`,
  `PowerSeries.mahlerEigenvalue`, `PowerSeries.mahlerEigenvalue_eq_reduced_of_isMahlerEq`,
  `PowerSeries.mahlerEigenvalue_eq_of_isMahlerEq`,
  `PowerSeries.eval₂_mahlerCharPoly_mahlerEigenvalue`,
  `PowerSeries.isMahlerOfDeg_one_of_eq_mul_mahlerShift`,
  `PowerSeries.mahlerEigenvalue_of_eq_mul_mahlerShift`: degree-one uniqueness and canonical
  equation-independent Mahler eigenvalue.
* `PowerSeries.mahlerDegree_one`, `PowerSeries.mahlerEigenvalue_one`,
  `PowerSeries.mahlerDegree_mk_one`, `PowerSeries.mahlerEigenvalue_mk_one`,
  `PowerSeries.mahlerLacunary`, `PowerSeries.isMahlerOfDeg_two_mahlerLacunary`,
  `PowerSeries.not_isMahlerOfDeg_one_mahlerLacunary`,
  `PowerSeries.mahlerDegree_mahlerLacunary`: positive and negative witnesses.

## References

* Michael Coons, James Evans, *A sequential view of self--similar measures, or, What the ghosts
  of Mahler and Cantor can teach us about dimension*, arXiv:2011.10722 (2020) (source licensed
  under CC BY 4.0).
-/

public section

namespace PowerSeries

open scoped Polynomial

/-! ### `q`-Mahler shift endomorphisms -/

section MahlerShift

variable {R : Type*} [CommRing R]

/-- The `i`-th `q`-Mahler shift endomorphism `M(X) ↦ M(X ^ (q ^ i))` on `R⟦X⟧`, defined via
`PowerSeries.expand (q ^ i)`. -/
noncomputable def mahlerShift (q : ℕ) [NeZero q] (i : ℕ) : R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  expand (q ^ i) (pow_ne_zero i (NeZero.ne q))

/-- Definitional unfolding of `PowerSeries.mahlerShift`. -/
theorem mahlerShift_def (q : ℕ) [NeZero q] (i : ℕ) :
    mahlerShift (R := R) q i = expand (q ^ i) (pow_ne_zero i (NeZero.ne q)) := by
  rfl

/-- Pointwise unfolding of `PowerSeries.mahlerShift` in terms of `PowerSeries.expand`. -/
theorem mahlerShift_apply (q : ℕ) [NeZero q] (i : ℕ) (M : R⟦X⟧) :
    mahlerShift q i M = expand (q ^ i) (pow_ne_zero i (NeZero.ne q)) M := by
  rfl

/-- The `0`-th `q`-Mahler shift fixes every formal power series. -/
@[simp, grind =]
theorem mahlerShift_zero (q : ℕ) [NeZero q] (M : R⟦X⟧) :
    mahlerShift q 0 M = M := by
  simp [mahlerShift]

/-- As an `R`-algebra endomorphism, `mahlerShift q 0` is the identity. -/
theorem mahlerShift_zero_eq_id (q : ℕ) [NeZero q] :
    mahlerShift (R := R) q 0 = AlgHom.id R R⟦X⟧ := by
  ext1 M
  exact mahlerShift_zero q M

/-- The first `q`-Mahler shift coincides with single-step `q`-expansion `expand q`. -/
theorem mahlerShift_one (q : ℕ) [NeZero q] (M : R⟦X⟧) :
    mahlerShift q 1 M = expand q (NeZero.ne q) M := by
  ext n
  simp [mahlerShift, coeff_expand]

/-- Addition of shift exponents corresponds to composition of `q`-Mahler shifts. -/
theorem mahlerShift_add (q : ℕ) [NeZero q] (i j : ℕ) (M : R⟦X⟧) :
    mahlerShift q (i + j) M = mahlerShift q i (mahlerShift q j M) := by
  ext n
  rw [mahlerShift_apply, mahlerShift_apply, mahlerShift_apply]
  have hpow : q ^ (i + j) = q ^ i * q ^ j := pow_add q i j
  have hmul := expand_mul (q ^ i) (pow_ne_zero i (NeZero.ne q)) (q ^ j)
    (pow_ne_zero j (NeZero.ne q)) M
  rw [← hmul]
  simp [coeff_expand, hpow]

/-- Algebra-homomorphism form of `PowerSeries.mahlerShift_add`. -/
theorem mahlerShift_add_eq_comp (q : ℕ) [NeZero q] (i j : ℕ) :
    mahlerShift (R := R) q (i + j) = (mahlerShift q i).comp (mahlerShift q j) := by
  ext1 M
  exact mahlerShift_add q i j M

@[simp, grind =]
theorem mahlerShift_X (q : ℕ) [NeZero q] (i : ℕ) :
    mahlerShift q i (X : R⟦X⟧) = X ^ (q ^ i) := by
  simp [mahlerShift]

@[simp, grind =]
theorem mahlerShift_C (q : ℕ) [NeZero q] (i : ℕ) (r : R) :
    mahlerShift q i (C r) = C r :=
  expand_C (q ^ i) (pow_ne_zero i (NeZero.ne q)) r

@[simp, grind =]
theorem mahlerShift_monomial (q : ℕ) [NeZero q] (i d : ℕ) (r : R) :
    mahlerShift q i (monomial d r) = monomial (q ^ i * d) r := by
  simp [mahlerShift]

/-- The `(q ^ i * m)`-th coefficient of `mahlerShift q i M` equals the `m`-th coefficient of `M`. -/
@[simp, grind =]
theorem coeff_mahlerShift_mul (q : ℕ) [NeZero q] (i m : ℕ) (M : R⟦X⟧) :
    coeff (q ^ i * m) (mahlerShift q i M) = coeff m M :=
  coeff_expand_mul (q ^ i) (pow_ne_zero i (NeZero.ne q)) M m

/-- Coefficients of `mahlerShift q i M` at indices not divisible by `q ^ i` vanish. -/
theorem coeff_mahlerShift_of_not_dvd (q : ℕ) [NeZero q] (i : ℕ) {n : ℕ} (h : ¬ q ^ i ∣ n)
    (M : R⟦X⟧) : coeff n (mahlerShift q i M) = 0 :=
  coeff_expand_of_not_dvd (q ^ i) (pow_ne_zero i (NeZero.ne q)) M h

/-- Full coefficient formula for `mahlerShift q i M`. -/
theorem coeff_mahlerShift (q : ℕ) [NeZero q] (i n : ℕ) (M : R⟦X⟧) :
    coeff n (mahlerShift q i M) = if q ^ i ∣ n then coeff (n / q ^ i) M else 0 :=
  coeff_expand (q ^ i) (pow_ne_zero i (NeZero.ne q)) M

/-- Every `q`-Mahler shift preserves the constant coefficient. -/
@[simp, grind =]
theorem constantCoeff_mahlerShift (q : ℕ) [NeZero q] (i : ℕ) (M : R⟦X⟧) :
    constantCoeff (mahlerShift q i M) = constantCoeff M :=
  constantCoeff_expand (q ^ i) (pow_ne_zero i (NeZero.ne q)) M

/-- Every `q`-Mahler shift is injective on `R⟦X⟧`. -/
theorem mahlerShift_injective (q : ℕ) [NeZero q] (i : ℕ) :
    Function.Injective (mahlerShift (R := R) q i) := by
  intro M N h
  ext m
  rw [← coeff_mahlerShift_mul q i m M, h, coeff_mahlerShift_mul]

/-- Coefficientwise ring homomorphisms commute with `mahlerShift`. -/
@[simp, grind =]
theorem map_mahlerShift {S : Type*} [CommRing S] (f : R →+* S) (q : ℕ) [NeZero q] (i : ℕ)
    (M : R⟦X⟧) : map f (mahlerShift q i M) = mahlerShift q i (map f M) :=
  map_expand (q ^ i) (pow_ne_zero i (NeZero.ne q)) f M

end MahlerShift

/-! ### `q`-Mahler equations, bounded-order predicates, and Mahler degree -/

section MahlerDegree

variable {R : Type*} [CommRing R]

/-- `IsMahlerEq q d p M` asserts that `M : R⟦X⟧` satisfies the order-`d` `q`-Mahler functional
equation `∑ i : Fin (d + 1), p_i(X) M(X ^ (q ^ i)) = 0` with nonzero outer coefficients
`p 0 ≠ 0` and `p (Fin.last d) ≠ 0`. In the degenerate base `q = 1`, every shift is the identity,
so the classical theory assumes `q ≥ 2`. -/
@[expose] def IsMahlerEq (q d : ℕ) [NeZero q] (p : Fin (d + 1) → R[X]) (M : R⟦X⟧) : Prop :=
  p 0 ≠ 0 ∧ p (Fin.last d) ≠ 0 ∧
    ∑ i : Fin (d + 1), (p i : R⟦X⟧) * mahlerShift q (i : ℕ) M = 0

/-- Definitional unfolding of `PowerSeries.IsMahlerEq`. -/
theorem isMahlerEq_def (q d : ℕ) [NeZero q] (p : Fin (d + 1) → R[X]) (M : R⟦X⟧) :
    IsMahlerEq q d p M =
      (p 0 ≠ 0 ∧ p (Fin.last d) ≠ 0 ∧
        ∑ i : Fin (d + 1), (p i : R⟦X⟧) * mahlerShift q (i : ℕ) M = 0) := by
  rfl

/-- Logical characterization of `PowerSeries.IsMahlerEq`. -/
theorem isMahlerEq_iff {q d : ℕ} [NeZero q] {p : Fin (d + 1) → R[X]} {M : R⟦X⟧} :
    IsMahlerEq q d p M ↔
      p 0 ≠ 0 ∧ p (Fin.last d) ≠ 0 ∧
        ∑ i : Fin (d + 1), (p i : R⟦X⟧) * mahlerShift q (i : ℕ) M = 0 := by
  rfl

/-- Explicit two-term characterization of a degree-one `q`-Mahler functional equation
`p₀(X) M(X) + p₁(X) M(X ^ q) = 0` with `p₀ ≠ 0` and `p₁ ≠ 0`. -/
theorem isMahlerEq_one_iff {q : ℕ} [NeZero q] {p : Fin 2 → R[X]} {M : R⟦X⟧} :
    IsMahlerEq q 1 p M ↔
      p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ (p 0 : R⟦X⟧) * M + (p 1 : R⟦X⟧) * mahlerShift q 1 M = 0 := by
  rw [isMahlerEq_iff, Fin.sum_univ_two]
  simp

/-- Explicit three-term characterization of a degree-two `q`-Mahler functional equation
`p₀(X) M(X) + p₁(X) M(X ^ q) + p₂(X) M(X ^ (q ^ 2)) = 0` with `p₀ ≠ 0` and `p₂ ≠ 0`. -/
theorem isMahlerEq_two_iff {q : ℕ} [NeZero q] {p : Fin 3 → R[X]} {M : R⟦X⟧} :
    IsMahlerEq q 2 p M ↔
      p 0 ≠ 0 ∧ p 2 ≠ 0 ∧
        (p 0 : R⟦X⟧) * M + (p 1 : R⟦X⟧) * mahlerShift q 1 M +
          (p 2 : R⟦X⟧) * mahlerShift q 2 M = 0 := by
  rw [isMahlerEq_iff, Fin.sum_univ_three]
  simp [Fin.last]

/-- `IsMahlerOfDeg q d M` asserts that `1 ≤ d` and `M` satisfies some order-`d` `q`-Mahler
functional equation over `R[X]`. -/
@[expose] def IsMahlerOfDeg (q d : ℕ) [NeZero q] (M : R⟦X⟧) : Prop :=
  1 ≤ d ∧ ∃ p : Fin (d + 1) → R[X], IsMahlerEq q d p M

/-- Definitional unfolding of `PowerSeries.IsMahlerOfDeg`. -/
theorem isMahlerOfDeg_def (q d : ℕ) [NeZero q] (M : R⟦X⟧) :
    IsMahlerOfDeg q d M = (1 ≤ d ∧ ∃ p : Fin (d + 1) → R[X], IsMahlerEq q d p M) := by
  rfl

/-- Logical characterization of `PowerSeries.IsMahlerOfDeg`. -/
theorem isMahlerOfDeg_iff {q d : ℕ} [NeZero q] {M : R⟦X⟧} :
    IsMahlerOfDeg q d M ↔ 1 ≤ d ∧ ∃ p : Fin (d + 1) → R[X], IsMahlerEq q d p M := by
  rfl

/-- Characterization of `IsMahlerOfDeg q 1 M`. -/
theorem isMahlerOfDeg_one_iff {q : ℕ} [NeZero q] {M : R⟦X⟧} :
    IsMahlerOfDeg q 1 M ↔ ∃ p : Fin 2 → R[X], IsMahlerEq q 1 p M := by
  simp [isMahlerOfDeg_iff]

/-- Any `IsMahlerEq q d p M` with `1 ≤ d` witnesses `IsMahlerOfDeg q d M`. -/
theorem IsMahlerEq.isMahlerOfDeg {q d : ℕ} [NeZero q] {p : Fin (d + 1) → R[X]} {M : R⟦X⟧}
    (hd : 1 ≤ d) (hp : IsMahlerEq q d p M) : IsMahlerOfDeg q d M :=
  ⟨hd, p, hp⟩

/-- Every `d` with `IsMahlerOfDeg q d M` satisfies `1 ≤ d`. -/
theorem IsMahlerOfDeg.one_le {q d : ℕ} [NeZero q] {M : R⟦X⟧} (h : IsMahlerOfDeg q d M) :
    1 ≤ d :=
  h.1

/-- `IsMahler q M` asserts that `M : R⟦X⟧` satisfies a `q`-Mahler functional equation of some
positive order `d ≥ 1`. -/
@[expose] def IsMahler (q : ℕ) [NeZero q] (M : R⟦X⟧) : Prop :=
  ∃ d : ℕ, IsMahlerOfDeg q d M

/-- Definitional unfolding of `PowerSeries.IsMahler`. -/
theorem isMahler_def (q : ℕ) [NeZero q] (M : R⟦X⟧) :
    IsMahler q M = ∃ d : ℕ, IsMahlerOfDeg q d M := by
  rfl

/-- Logical characterization of `PowerSeries.IsMahler`. -/
theorem isMahler_iff {q : ℕ} [NeZero q] {M : R⟦X⟧} :
    IsMahler q M ↔ ∃ d : ℕ, IsMahlerOfDeg q d M := by
  rfl

/-- Any `IsMahlerOfDeg q d M` witnesses `IsMahler q M`. -/
theorem IsMahlerOfDeg.isMahler {q d : ℕ} [NeZero q] {M : R⟦X⟧} (h : IsMahlerOfDeg q d M) :
    IsMahler q M :=
  ⟨d, h⟩

/-- The *Mahler degree* of `M : R⟦X⟧` in base `q`: the minimal `d ≥ 1` such that
`IsMahlerOfDeg q d M` holds when `IsMahler q M`, and `0` otherwise. -/
noncomputable def mahlerDegree (q : ℕ) [NeZero q] (M : R⟦X⟧) : ℕ :=
  @dite ℕ (IsMahler q M) (Classical.propDecidable _)
    (fun h ↦ @Nat.find (fun d ↦ IsMahlerOfDeg q d M) (Classical.decPred _) h)
    (fun _ ↦ 0)

/-- Definitional unfolding of `PowerSeries.mahlerDegree` via `Nat.find`. -/
theorem mahlerDegree_def (q : ℕ) [NeZero q] (M : R⟦X⟧) :
    mahlerDegree q M =
      @dite ℕ (IsMahler q M) (Classical.propDecidable _)
        (fun h ↦ @Nat.find (fun d ↦ IsMahlerOfDeg q d M) (Classical.decPred _) h)
        (fun _ ↦ 0) := by
  rfl

/-- A `q`-Mahler series `M` satisfies `IsMahlerOfDeg q (mahlerDegree q M) M`. -/
theorem IsMahler.isMahlerOfDeg_mahlerDegree {q : ℕ} [NeZero q] {M : R⟦X⟧} (h : IsMahler q M) :
    IsMahlerOfDeg q (mahlerDegree q M) M := by
  rw [mahlerDegree_def, dite_eq_left h]
  exact @Nat.find_spec (fun d ↦ IsMahlerOfDeg q d M) (Classical.decPred _) h

/-- Every `q`-Mahler series has Mahler degree at least `1`. -/
theorem IsMahler.one_le_mahlerDegree {q : ℕ} [NeZero q] {M : R⟦X⟧} (h : IsMahler q M) :
    1 ≤ mahlerDegree q M :=
  h.isMahlerOfDeg_mahlerDegree.1

/-- `mahlerDegree q M = 0` if and only if `M` is not `q`-Mahler. -/
@[simp, grind =]
theorem mahlerDegree_eq_zero_iff {q : ℕ} [NeZero q] {M : R⟦X⟧} :
    mahlerDegree q M = 0 ↔ ¬ IsMahler q M := by
  constructor
  · intro h0 hm
    have hpos := hm.one_le_mahlerDegree
    omega
  · intro hnot
    rw [mahlerDegree_def, dite_eq_right hnot]

/-- Minimality of `mahlerDegree`: if `IsMahlerOfDeg q d M`, then `mahlerDegree q M ≤ d`. -/
theorem mahlerDegree_le_of_isMahlerOfDeg {q d : ℕ} [NeZero q] {M : R⟦X⟧}
    (h : IsMahlerOfDeg q d M) : mahlerDegree q M ≤ d := by
  have hm : IsMahler q M := ⟨d, h⟩
  rw [mahlerDegree_def, dite_eq_left hm]
  exact @Nat.find_min' (fun k ↦ IsMahlerOfDeg q k M) (Classical.decPred _) hm d h

/-- Exact characterization of `mahlerDegree q M = d` for `1 ≤ d`. -/
theorem mahlerDegree_eq_iff {q d : ℕ} [NeZero q] {M : R⟦X⟧} (hd : 1 ≤ d) :
    mahlerDegree q M = d ↔ IsMahlerOfDeg q d M ∧ ∀ d' < d, ¬ IsMahlerOfDeg q d' M := by
  constructor
  · rintro rfl
    have hm : IsMahler q M := by
      by_contra hnot
      rw [mahlerDegree_eq_zero_iff.mpr hnot] at hd
      omega
    refine ⟨hm.isMahlerOfDeg_mahlerDegree, fun d' hd' hdeg ↦ ?_⟩
    exact Nat.not_le.mpr hd' (mahlerDegree_le_of_isMahlerOfDeg hdeg)
  · rintro ⟨hdeg, hmin⟩
    apply le_antisymm (mahlerDegree_le_of_isMahlerOfDeg hdeg)
    by_contra hlt
    exact hmin (mahlerDegree q M) (Nat.lt_of_not_ge hlt) hdeg.isMahler.isMahlerOfDeg_mahlerDegree

/-- Any series satisfying a degree-one `q`-Mahler equation has Mahler degree `1`. -/
theorem mahlerDegree_eq_one_of_isMahlerOfDeg_one {q : ℕ} [NeZero q] {M : R⟦X⟧}
    (h : IsMahlerOfDeg q 1 M) : mahlerDegree q M = 1 :=
  le_antisymm (mahlerDegree_le_of_isMahlerOfDeg h) h.isMahler.one_le_mahlerDegree

end MahlerDegree

/-! ### Mahler characteristic polynomials -/

section MahlerCharPoly

variable {R : Type*} [CommRing R]

/-- The *Mahler characteristic polynomial* `χ_p(T) = ∑ i : Fin (d + 1), p_i(1) T ^ (d - i)`
associated to a coefficient tuple `p : Fin (d + 1) → R[X]`. -/
noncomputable def mahlerCharPoly {d : ℕ} (p : Fin (d + 1) → R[X]) : R[X] :=
  ∑ i : Fin (d + 1), Polynomial.C ((p i).eval 1) * Polynomial.X ^ (d - (i : ℕ))

/-- Definitional unfolding of `PowerSeries.mahlerCharPoly`. -/
theorem mahlerCharPoly_def {d : ℕ} (p : Fin (d + 1) → R[X]) :
    mahlerCharPoly p =
      ∑ i : Fin (d + 1), Polynomial.C ((p i).eval 1) * Polynomial.X ^ (d - (i : ℕ)) := by
  rfl

/-- Evaluation of `mahlerCharPoly p` at `x : R`. -/
@[simp, grind =]
theorem eval_mahlerCharPoly {d : ℕ} (p : Fin (d + 1) → R[X]) (x : R) :
    (mahlerCharPoly p).eval x = ∑ i : Fin (d + 1), (p i).eval 1 * x ^ (d - (i : ℕ)) := by
  rw [mahlerCharPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Evaluation of `mahlerCharPoly p` along a ring homomorphism `f : R →+* S` at `x : S`. -/
@[simp, grind =]
theorem eval₂_mahlerCharPoly {S : Type*} [CommRing S] (f : R →+* S) {d : ℕ}
    (p : Fin (d + 1) → R[X]) (x : S) :
    (mahlerCharPoly p).eval₂ f x = ∑ i : Fin (d + 1), f ((p i).eval 1) * x ^ (d - (i : ℕ)) := by
  rw [mahlerCharPoly_def, ← Polynomial.coe_eval₂RingHom, map_sum]
  simp

/-- Mapping `mahlerCharPoly p` along a ring homomorphism `f : R →+* S`. -/
@[simp, grind =]
theorem map_mahlerCharPoly {S : Type*} [CommRing S] (f : R →+* S) {d : ℕ}
    (p : Fin (d + 1) → R[X]) :
    (mahlerCharPoly p).map f = mahlerCharPoly (fun i ↦ (p i).map f) := by
  simp [mahlerCharPoly, Polynomial.map_sum]

/-- For `d = 1`, `mahlerCharPoly p` is the linear polynomial `p₀(1) X + p₁(1)`. -/
theorem mahlerCharPoly_one (p : Fin 2 → R[X]) :
    mahlerCharPoly p =
      Polynomial.C ((p 0).eval 1) * Polynomial.X + Polynomial.C ((p 1).eval 1) := by
  rw [mahlerCharPoly_def, Fin.sum_univ_two]
  simp

end MahlerCharPoly

/-! ### Degree-one uniqueness and the canonical Mahler eigenvalue -/

section DegreeOneUniqueness

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Cross-multiplication uniqueness of degree-one `q`-Mahler equations**: over an integral
domain `R`, if a nonzero series `M : R⟦X⟧` satisfies two degree-one `q`-Mahler equations `p` and
`p'`, then `p 0 * p' 1 = p' 0 * p 1` in `R[X]`. -/
theorem isMahlerEq_one_mul_eq {q : ℕ} [NeZero q] {p p' : Fin 2 → R[X]} {M : R⟦X⟧}
    (hM : M ≠ 0) (hp : IsMahlerEq q 1 p M) (hp' : IsMahlerEq q 1 p' M) :
    p 0 * p' 1 = p' 0 * p 1 := by
  obtain ⟨_, _, heq⟩ := isMahlerEq_one_iff.mp hp
  obtain ⟨_, _, heq'⟩ := isMahlerEq_one_iff.mp hp'
  have h1 : (p 0 : R⟦X⟧) * M = -((p 1 : R⟦X⟧) * mahlerShift q 1 M) :=
    eq_neg_of_add_eq_zero_left heq
  have h2 : (p' 0 : R⟦X⟧) * M = -((p' 1 : R⟦X⟧) * mahlerShift q 1 M) :=
    eq_neg_of_add_eq_zero_left heq'
  have hmul : (((p 0 * p' 1 : R[X]) : R⟦X⟧)) * M = (((p' 0 * p 1 : R[X]) : R⟦X⟧)) * M := by
    push_cast
    calc
      (p 0 : R⟦X⟧) * (p' 1 : R⟦X⟧) * M
        = (p' 1 : R⟦X⟧) * ((p 0 : R⟦X⟧) * M) := by ring
      _ = (p' 1 : R⟦X⟧) * (-((p 1 : R⟦X⟧) * mahlerShift q 1 M)) := by rw [h1]
      _ = (p 1 : R⟦X⟧) * (-((p' 1 : R⟦X⟧) * mahlerShift q 1 M)) := by ring
      _ = (p 1 : R⟦X⟧) * ((p' 0 : R⟦X⟧) * M) := by rw [← h2]
      _ = (p' 0 : R⟦X⟧) * (p 1 : R⟦X⟧) * M := by ring
  exact Polynomial.coe_injective R (mul_right_cancel₀ hM hmul)

end DegreeOneUniqueness

section MahlerEigenvalue

/-- Helper: dividing a pair `(P₀, P₁)` in `ℚ[X]` with `P₀ ≠ 0` by `g = EuclideanDomain.gcd P₀ P₁`
yields a nonzero `g`, factorizations `P₀ = g * Q₀` and `P₁ = g * Q₁`, `Q₀ ≠ 0`, and
`IsCoprime Q₀ Q₁`. -/
private theorem ratPoly_gcd_div_spec [DecidableEq (ℚ[X])] {P₀ P₁ : ℚ[X]} (hP₀ : P₀ ≠ 0) :
    let g := EuclideanDomain.gcd P₀ P₁
    let Q₀ := P₀ / g
    let Q₁ := P₁ / g
    g ≠ 0 ∧ g * Q₀ = P₀ ∧ g * Q₁ = P₁ ∧ Q₀ ≠ 0 ∧ IsCoprime Q₀ Q₁ := by
  dsimp only
  set g := EuclideanDomain.gcd P₀ P₁
  set Q₀ := P₀ / g
  set Q₁ := P₁ / g
  have hg : g ≠ 0 := by
    intro hg0
    exact hP₀ ((EuclideanDomain.gcd_eq_zero_iff.mp hg0).1)
  have hQ₀_eq : g * Q₀ = P₀ :=
    EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_left P₀ P₁)
  have hQ₁_eq : g * Q₁ = P₁ :=
    EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_right P₀ P₁)
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 ↦ hP₀ (by rw [← hQ₀_eq, h0, mul_zero])
  have hbez : g = P₀ * EuclideanDomain.gcdA P₀ P₁ + P₁ * EuclideanDomain.gcdB P₀ P₁ :=
    EuclideanDomain.gcd_eq_gcd_ab P₀ P₁
  have hcop : IsCoprime Q₀ Q₁ := by
    refine ⟨EuclideanDomain.gcdA P₀ P₁, EuclideanDomain.gcdB P₀ P₁, ?_⟩
    apply mul_left_cancel₀ hg
    calc
      g * (EuclideanDomain.gcdA P₀ P₁ * Q₀ + EuclideanDomain.gcdB P₀ P₁ * Q₁)
        = (g * Q₀) * EuclideanDomain.gcdA P₀ P₁ + (g * Q₁) * EuclideanDomain.gcdB P₀ P₁ := by ring
      _ = P₀ * EuclideanDomain.gcdA P₀ P₁ + P₁ * EuclideanDomain.gcdB P₀ P₁ := by
          rw [hQ₀_eq, hQ₁_eq]
      _ = g * 1 := by rw [← hbez, mul_one]
  exact ⟨hg, hQ₀_eq, hQ₁_eq, hQ₀_ne, hcop⟩

/-- Helper: if `(Q₀, Q₁)` is coprime with `Q₀ ≠ 0` in `ℚ[X]` and `Q₀ * P₁' = P₀' * Q₁`, then
there exists `H : ℚ[X]` such that `P₀' = Q₀ * H` and `P₁' = Q₁ * H`. -/
private theorem ratPoly_eq_mul_of_coprime_cross {Q₀ Q₁ P₀' P₁' : ℚ[X]}
    (hQ₀ : Q₀ ≠ 0) (hcop : IsCoprime Q₀ Q₁) (hcross : Q₀ * P₁' = P₀' * Q₁) :
    ∃ H : ℚ[X], P₀' = Q₀ * H ∧ P₁' = Q₁ * H := by
  obtain ⟨A, B, hAB⟩ := hcop
  refine ⟨A * P₀' + B * P₁', ?_, ?_⟩
  · calc
      P₀' = (A * Q₀ + B * Q₁) * P₀' := by rw [hAB, one_mul]
      _ = A * Q₀ * P₀' + B * (P₀' * Q₁) := by ring
      _ = A * Q₀ * P₀' + B * (Q₀ * P₁') := by rw [← hcross]
      _ = Q₀ * (A * P₀' + B * P₁') := by ring
  · apply mul_left_cancel₀ hQ₀
    calc
      Q₀ * P₁' = P₀' * Q₁ := hcross
      _ = ((A * Q₀ + B * Q₁) * P₀') * Q₁ := by rw [hAB, one_mul]
      _ = (A * Q₀ * P₀' + B * (P₀' * Q₁)) * Q₁ := by ring
      _ = (A * Q₀ * P₀' + B * (Q₀ * P₁')) * Q₁ := by rw [← hcross]
      _ = Q₀ * (Q₁ * (A * P₀' + B * P₁')) := by ring

/-- The canonical *degree-one Mahler eigenvalue* `λ_q(M) : ℚ` of a formal power series
`M : ℤ⟦X⟧`. When `IsMahlerOfDeg q 1 M` and `M ≠ 0`, we pick a witnessing equation `p`, map
`p 0, p 1` into `ℚ[X]`, divide both by `EuclideanDomain.gcd` in `ℚ[X]` to obtain coprime
`Q₀, Q₁ : ℚ[X]`, and return `-Q₁.eval 1 / Q₀.eval 1` (guarded to `0` when `Q₀.eval 1 = 0` or when
`M` is zero or not degree-one `q`-Mahler). -/
noncomputable def mahlerEigenvalue (q : ℕ) [NeZero q] (M : ℤ⟦X⟧) : ℚ :=
  @dite ℚ (IsMahlerOfDeg q 1 M ∧ M ≠ 0) (Classical.propDecidable _)
    (fun h ↦
      let p := h.1.2.choose;
      let P₀ : ℚ[X] := (p 0).map (Int.castRingHom ℚ);
      let P₁ : ℚ[X] := (p 1).map (Int.castRingHom ℚ);
      let g : ℚ[X] := @EuclideanDomain.gcd (ℚ[X]) _ (Classical.decEq _) P₀ P₁;
      -(P₁ / g).eval 1 / (P₀ / g).eval 1)
    (fun _ ↦ 0)

/-- Definitional characterization of `PowerSeries.mahlerEigenvalue`. -/
theorem mahlerEigenvalue_def (q : ℕ) [NeZero q] (M : ℤ⟦X⟧) :
    mahlerEigenvalue q M =
      @dite ℚ (IsMahlerOfDeg q 1 M ∧ M ≠ 0) (Classical.propDecidable _)
        (fun h ↦
          let p := h.1.2.choose;
          let P₀ : ℚ[X] := (p 0).map (Int.castRingHom ℚ);
          let P₁ : ℚ[X] := (p 1).map (Int.castRingHom ℚ);
          let g : ℚ[X] := @EuclideanDomain.gcd (ℚ[X]) _ (Classical.decEq _) P₀ P₁;
          -(P₁ / g).eval 1 / (P₀ / g).eval 1)
        (fun _ ↦ 0) := by
  rfl

@[simp, grind =]
theorem mahlerEigenvalue_zero (q : ℕ) [NeZero q] : mahlerEigenvalue q 0 = 0 := by
  rw [mahlerEigenvalue_def, dite_eq_right]
  simp

/-- If `M` does not satisfy any degree-one `q`-Mahler equation, `mahlerEigenvalue q M = 0`. -/
theorem mahlerEigenvalue_of_not_isMahlerOfDeg_one {q : ℕ} [NeZero q] {M : ℤ⟦X⟧}
    (h : ¬ IsMahlerOfDeg q 1 M) : mahlerEigenvalue q M = 0 := by
  rw [mahlerEigenvalue_def, dite_eq_right]
  exact fun hc ↦ h hc.1

/-- **Unit-proportionality of reduced degree-one `q`-Mahler equations**: for any two degree-one
`q`-Mahler equations `p, p' : Fin 2 → ℤ[X]` satisfied by a nonzero series `M : ℤ⟦X⟧`, dividing out
the `ℚ[X]` greatest common divisors produces pairs `(P₀ / g, P₁ / g)` and `(P₀' / g', P₁' / g')`
differing by a nonzero rational constant unit `c : ℚˣ`. -/
theorem isMahlerEq_one_reduced_unit_mul {q : ℕ} [NeZero q] {p p' : Fin 2 → ℤ[X]} {M : ℤ⟦X⟧}
    (hM : M ≠ 0) (hp : IsMahlerEq q 1 p M) (hp' : IsMahlerEq q 1 p' M) :
    let P₀ : ℚ[X] := (p 0).map (Int.castRingHom ℚ)
    let P₁ : ℚ[X] := (p 1).map (Int.castRingHom ℚ)
    let g : ℚ[X] := @EuclideanDomain.gcd (ℚ[X]) _ (Classical.decEq _) P₀ P₁
    let P₀' : ℚ[X] := (p' 0).map (Int.castRingHom ℚ)
    let P₁' : ℚ[X] := (p' 1).map (Int.castRingHom ℚ)
    let g' : ℚ[X] := @EuclideanDomain.gcd (ℚ[X]) _ (Classical.decEq _) P₀' P₁'
    ∃ c : ℚˣ, P₀' / g' = Polynomial.C (c : ℚ) * (P₀ / g) ∧
      P₁' / g' = Polynomial.C (c : ℚ) * (P₁ / g) := by
  dsimp only
  set P₀ : ℚ[X] := (p 0).map (Int.castRingHom ℚ)
  set P₁ : ℚ[X] := (p 1).map (Int.castRingHom ℚ)
  set g : ℚ[X] := @EuclideanDomain.gcd (ℚ[X]) _ (Classical.decEq _) P₀ P₁
  set Q₀ : ℚ[X] := P₀ / g
  set Q₁ : ℚ[X] := P₁ / g
  set P₀' : ℚ[X] := (p' 0).map (Int.castRingHom ℚ)
  set P₁' : ℚ[X] := (p' 1).map (Int.castRingHom ℚ)
  set g' : ℚ[X] := @EuclideanDomain.gcd (ℚ[X]) _ (Classical.decEq _) P₀' P₁'
  set Q₀' : ℚ[X] := P₀' / g'
  set Q₁' : ℚ[X] := P₁' / g'
  have hP₀_ne : P₀ ≠ 0 := fun h0 ↦ (isMahlerEq_one_iff.mp hp).1
    (Polynomial.map_injective _ Int.cast_injective (by simpa [P₀] using h0))
  have hP₀'_ne : P₀' ≠ 0 := fun h0 ↦ (isMahlerEq_one_iff.mp hp').1
    (Polynomial.map_injective _ Int.cast_injective (by simpa [P₀'] using h0))
  obtain ⟨hg, hQ₀_eq, hQ₁_eq, hQ₀_ne, hcop⟩ :=
    @ratPoly_gcd_div_spec (Classical.decEq _) P₀ P₁ hP₀_ne
  obtain ⟨hg', hQ₀'_eq, hQ₁'_eq, hQ₀'_ne, hcop'⟩ :=
    @ratPoly_gcd_div_spec (Classical.decEq _) P₀' P₁' hP₀'_ne
  have hcross_Q : P₀ * P₁' = P₀' * P₁ := by
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) (isMahlerEq_one_mul_eq hM hp hp')
    simpa [P₀, P₁, P₀', P₁', Polynomial.map_mul] using hmap
  have hcross_red : Q₀ * Q₁' = Q₀' * Q₁ := by
    apply mul_left_cancel₀ (mul_ne_zero hg hg')
    calc
      g * g' * (Q₀ * Q₁') = (g * Q₀) * (g' * Q₁') := by ring
      _ = (g' * Q₀') * (g * Q₁) := by rw [hQ₀_eq, hQ₁'_eq, hcross_Q, hQ₀'_eq, hQ₁_eq]
      _ = g * g' * (Q₀' * Q₁) := by ring
  obtain ⟨H₁, hH₁_0, hH₁_1⟩ := ratPoly_eq_mul_of_coprime_cross hQ₀_ne hcop hcross_red
  obtain ⟨H₂, hH₂_0, _⟩ := ratPoly_eq_mul_of_coprime_cross hQ₀'_ne hcop' hcross_red.symm
  have hunit_mul : H₁ * H₂ = 1 := mul_left_cancel₀ hQ₀_ne (by
    calc
      Q₀ * (H₁ * H₂) = (Q₀ * H₁) * H₂ := by ring
      _ = Q₀ * 1 := by rw [← hH₁_0, ← hH₂_0, mul_one])
  have hunit : IsUnit H₁ := isUnit_iff_exists_inv.mpr ⟨H₂, hunit_mul⟩
  obtain ⟨r, hr_unit, hr_eq⟩ := Polynomial.isUnit_iff.mp hunit
  obtain ⟨c, rfl⟩ := hr_unit
  refine ⟨c, ?_, ?_⟩
  · rw [hH₁_0, ← hr_eq, mul_comm]
  · rw [hH₁_1, ← hr_eq, mul_comm]

/-- **Reduced-ratio equation-independence of `mahlerEigenvalue`**: for *every* degree-one
`q`-Mahler equation `p : Fin 2 → ℤ[X]` satisfied by a nonzero `M : ℤ⟦X⟧` (even if
`(p 0).eval 1 = 0`), reducing `(p 0, p 1)` in `ℚ[X]` by its `ℚ[X]` greatest common divisor
recovers `mahlerEigenvalue q M`. -/
theorem mahlerEigenvalue_eq_reduced_of_isMahlerEq {q : ℕ} [NeZero q]
    {p : Fin 2 → ℤ[X]} {M : ℤ⟦X⟧} (hM : M ≠ 0) (hp : IsMahlerEq q 1 p M) :
    let P₀ : ℚ[X] := (p 0).map (Int.castRingHom ℚ)
    let P₁ : ℚ[X] := (p 1).map (Int.castRingHom ℚ)
    let g : ℚ[X] := @EuclideanDomain.gcd (ℚ[X]) _ (Classical.decEq _) P₀ P₁
    mahlerEigenvalue q M = -(P₁ / g).eval 1 / (P₀ / g).eval 1 := by
  have hdeg : IsMahlerOfDeg q 1 M := ⟨le_rfl, p, hp⟩
  have hcond : IsMahlerOfDeg q 1 M ∧ M ≠ 0 := ⟨hdeg, hM⟩
  let pch := hcond.1.2.choose
  have hpch : IsMahlerEq q 1 pch M := hcond.1.2.choose_spec
  let P₀c : ℚ[X] := (pch 0).map (Int.castRingHom ℚ)
  let P₁c : ℚ[X] := (pch 1).map (Int.castRingHom ℚ)
  let gc : ℚ[X] := @EuclideanDomain.gcd (ℚ[X]) _ (Classical.decEq _) P₀c P₁c
  rw [mahlerEigenvalue_def, dite_eq_left hcond]
  dsimp only
  set P₀ : ℚ[X] := (p 0).map (Int.castRingHom ℚ)
  set P₁ : ℚ[X] := (p 1).map (Int.castRingHom ℚ)
  set g : ℚ[X] := @EuclideanDomain.gcd (ℚ[X]) _ (Classical.decEq _) P₀ P₁
  obtain ⟨c, hc0, hc1⟩ := isMahlerEq_one_reduced_unit_mul hM hpch hp
  have hc_ne : (c : ℚ) ≠ 0 := c.ne_zero
  rw [hc0, hc1, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    mul_comm (c : ℚ) ((P₀c / gc).eval 1), mul_comm (c : ℚ) ((P₁c / gc).eval 1),
    neg_mul_eq_neg_mul]
  exact (mul_div_mul_right (-(P₁c / gc).eval 1) ((P₀c / gc).eval 1) hc_ne).symm

/-- **Equation-independence of `mahlerEigenvalue`**: for *any* degree-one `q`-Mahler equation
`p : Fin 2 → ℤ[X]` satisfied by a nonzero series `M : ℤ⟦X⟧` with `(p 0).eval 1 ≠ 0`, we have
`mahlerEigenvalue q M = -(((p 1).eval 1 : ℤ) : ℚ) / (((p 0).eval 1 : ℤ) : ℚ)`. -/
theorem mahlerEigenvalue_eq_of_isMahlerEq {q : ℕ} [NeZero q] {p : Fin 2 → ℤ[X]} {M : ℤ⟦X⟧}
    (hM : M ≠ 0) (hp : IsMahlerEq q 1 p M) (hp0 : (p 0).eval 1 ≠ 0) :
    mahlerEigenvalue q M = -(((p 1).eval 1 : ℤ) : ℚ) / (((p 0).eval 1 : ℤ) : ℚ) := by
  rw [mahlerEigenvalue_eq_reduced_of_isMahlerEq hM hp]
  set P₀ : ℚ[X] := (p 0).map (Int.castRingHom ℚ)
  set P₁ : ℚ[X] := (p 1).map (Int.castRingHom ℚ)
  set g : ℚ[X] := @EuclideanDomain.gcd (ℚ[X]) _ (Classical.decEq _) P₀ P₁
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    exact (isMahlerEq_one_iff.mp hp).1
      (Polynomial.map_injective _ Int.cast_injective (by simpa [P₀] using h0))
  obtain ⟨_, hQ₀_eq, hQ₁_eq, _, _⟩ :=
    @ratPoly_gcd_div_spec (Classical.decEq _) P₀ P₁ hP₀_ne
  have hev0 : (((p 0).eval 1 : ℤ) : ℚ) = g.eval 1 * (P₀ / g).eval 1 := by
    have h := congrArg (Polynomial.eval 1) hQ₀_eq
    simpa [P₀, Polynomial.eval_mul, Polynomial.eval_map_apply] using h.symm
  have hev1 : (((p 1).eval 1 : ℤ) : ℚ) = g.eval 1 * (P₁ / g).eval 1 := by
    have h := congrArg (Polynomial.eval 1) hQ₁_eq
    simpa [P₁, Polynomial.eval_mul, Polynomial.eval_map_apply] using h.symm
  have hp0_Q : (((p 0).eval 1 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp0
  have hg_ev_ne : g.eval 1 ≠ 0 := fun h0 ↦ hp0_Q (by rw [hev0, h0, zero_mul])
  rw [hev0, hev1, ← mul_neg]
  exact (mul_div_mul_left (-(P₁ / g).eval 1) ((P₀ / g).eval 1) hg_ev_ne).symm

/-- **Characteristic-polynomial vanishing of `mahlerEigenvalue`**: for every degree-one `q`-Mahler
equation `p : Fin 2 → ℤ[X]` of a nonzero series `M : ℤ⟦X⟧` with `(p 0).eval 1 ≠ 0`,
`mahlerEigenvalue q M` is a root of `mahlerCharPoly p` in `ℚ`. -/
theorem eval₂_mahlerCharPoly_mahlerEigenvalue {q : ℕ} [NeZero q] {p : Fin 2 → ℤ[X]} {M : ℤ⟦X⟧}
    (hM : M ≠ 0) (hp : IsMahlerEq q 1 p M) (hp0 : (p 0).eval 1 ≠ 0) :
    (mahlerCharPoly p).eval₂ (Int.castRingHom ℚ) (mahlerEigenvalue q M) = 0 := by
  rw [mahlerCharPoly_one, mahlerEigenvalue_eq_of_isMahlerEq hM hp hp0]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Int.coe_castRingHom]
  have hp0_Q : (((p 0).eval 1 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp0
  rw [mul_div_cancel₀ _ hp0_Q, neg_add_cancel]

/-- Even when `p : Fin 2 → ℤ[X]` satisfies `(p 0).eval 1 = 0` (e.g. from a shared `X - 1` factor),
if `M ≠ 0` admits *some* degree-one `q`-Mahler equation `p'` with `(p' 0).eval 1 ≠ 0`, then
`mahlerEigenvalue q M` equals `-(((p' 1).eval 1 : ℤ) : ℚ) / (((p' 0).eval 1 : ℤ) : ℚ)` and still
annihilates `mahlerCharPoly p`. -/
theorem eval₂_mahlerCharPoly_mahlerEigenvalue_of_exists {q : ℕ} [NeZero q]
    {p p' : Fin 2 → ℤ[X]} {M : ℤ⟦X⟧} (hM : M ≠ 0) (hp : IsMahlerEq q 1 p M)
    (hp' : IsMahlerEq q 1 p' M) (hp'0 : (p' 0).eval 1 ≠ 0) :
    mahlerEigenvalue q M = -(((p' 1).eval 1 : ℤ) : ℚ) / (((p' 0).eval 1 : ℤ) : ℚ) ∧
      (mahlerCharPoly p).eval₂ (Int.castRingHom ℚ) (mahlerEigenvalue q M) = 0 := by
  refine ⟨mahlerEigenvalue_eq_of_isMahlerEq hM hp' hp'0, ?_⟩
  by_cases hp0 : (p 0).eval 1 = 0
  · have hcross := congrArg (Polynomial.eval 1) (isMahlerEq_one_mul_eq hM hp hp')
    rw [Polynomial.eval_mul, Polynomial.eval_mul, hp0, zero_mul] at hcross
    have hp1 : (p 1).eval 1 = 0 :=
      (mul_eq_zero.mp hcross.symm).resolve_left hp'0
    rw [mahlerCharPoly_one]
    simp [hp0, hp1]
  · exact eval₂_mahlerCharPoly_mahlerEigenvalue hM hp hp0

/-- Over any nontrivial commutative ring `R`, if `P ≠ 0` and `M = (P : R⟦X⟧) * mahlerShift q 1 M`,
then `M` is `q`-Mahler of degree `1` (witnessed by `![1, -P]`). -/
theorem isMahlerOfDeg_one_of_eq_mul_mahlerShift {R : Type*} [CommRing R] [Nontrivial R]
    (q : ℕ) [NeZero q] {P : R[X]} {M : R⟦X⟧} (hP : P ≠ 0)
    (hM : M = (P : R⟦X⟧) * mahlerShift q 1 M) :
    IsMahlerOfDeg q 1 M := by
  refine ⟨le_rfl, ![1, -P], ?_⟩
  rw [isMahlerEq_one_iff]
  refine ⟨one_ne_zero, neg_ne_zero.mpr hP, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.coe_one, Polynomial.coe_neg,
    one_mul, neg_mul, ← sub_eq_add_neg]
  exact sub_eq_zero.mpr hM

/-- Over any nontrivial commutative ring `R`, if `P ≠ 0` and `M = (P : R⟦X⟧) * mahlerShift q 1 M`,
then `mahlerDegree q M = 1`. -/
theorem mahlerDegree_of_eq_mul_mahlerShift {R : Type*} [CommRing R] [Nontrivial R]
    (q : ℕ) [NeZero q] {P : R[X]} {M : R⟦X⟧} (hP : P ≠ 0)
    (hM : M = (P : R⟦X⟧) * mahlerShift q 1 M) :
    mahlerDegree q M = 1 :=
  mahlerDegree_eq_one_of_isMahlerOfDeg_one (isMahlerOfDeg_one_of_eq_mul_mahlerShift q hP hM)

/-- If `P : ℤ[X]` is nonzero and `M : ℤ⟦X⟧` is nonzero with `M = (P : ℤ⟦X⟧) * mahlerShift q 1 M`,
then `mahlerEigenvalue q M = ((P.eval 1 : ℤ) : ℚ)`. -/
theorem mahlerEigenvalue_of_eq_mul_mahlerShift (q : ℕ) [NeZero q] {P : ℤ[X]} {M : ℤ⟦X⟧}
    (hP : P ≠ 0) (hM0 : M ≠ 0) (hM : M = (P : ℤ⟦X⟧) * mahlerShift q 1 M) :
    mahlerEigenvalue q M = ((P.eval 1 : ℤ) : ℚ) := by
  have hp : IsMahlerEq q 1 ![1, -P] M := by
    rw [isMahlerEq_one_iff]
    refine ⟨one_ne_zero, neg_ne_zero.mpr hP, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.coe_one, Polynomial.coe_neg,
      one_mul, neg_mul, ← sub_eq_add_neg]
    exact sub_eq_zero.mpr hM
  have hp0 : ((![1, -P] : Fin 2 → ℤ[X]) 0).eval 1 ≠ 0 := by simp
  rw [mahlerEigenvalue_eq_of_isMahlerEq hM0 hp hp0]
  simp

end MahlerEigenvalue

/-! ### Concrete positive and negative witnesses -/

section PositiveWitnesses

variable {R : Type*} [CommRing R]

/-- The constant unit series `1 : R⟦X⟧` is `q`-Mahler of degree `1` over any nontrivial
commutative ring. -/
theorem isMahlerOfDeg_one_one [Nontrivial R] (q : ℕ) [NeZero q] :
    IsMahlerOfDeg q 1 (1 : R⟦X⟧) :=
  isMahlerOfDeg_one_of_eq_mul_mahlerShift q (P := 1) one_ne_zero (by simp)

/-- The constant unit series `1 : R⟦X⟧` has Mahler degree `1` over any nontrivial commutative
ring. -/
@[simp, grind =]
theorem mahlerDegree_one [Nontrivial R] (q : ℕ) [NeZero q] :
    mahlerDegree q (1 : R⟦X⟧) = 1 :=
  mahlerDegree_eq_one_of_isMahlerOfDeg_one (isMahlerOfDeg_one_one q)

/-- The constant unit series `1 : ℤ⟦X⟧` has degree-one Mahler eigenvalue `1`. -/
@[simp, grind =]
theorem mahlerEigenvalue_one (q : ℕ) [NeZero q] :
    mahlerEigenvalue q 1 = 1 := by
  have h := mahlerEigenvalue_of_eq_mul_mahlerShift q (P := 1) one_ne_zero
    (one_ne_zero : (1 : ℤ⟦X⟧) ≠ 0) (by simp)
  simpa using h

/-- Multiplicative `q`-Mahler identity for the geometric series `mk (fun _ ↦ 1)`:
`∑ X ^ n = (∑ j ∈ range q, X ^ j) * ∑ X ^ (q * n)`. -/
theorem mk_one_eq_geom_mul_mahlerShift (q : ℕ) [NeZero q] :
    mk (fun _ : ℕ ↦ (1 : R)) =
      (((∑ j ∈ Finset.range q, (Polynomial.X : R[X]) ^ j : R[X]) : R⟦X⟧)) *
        mahlerShift q 1 (mk fun _ : ℕ ↦ (1 : R)) := by
  let G : R⟦X⟧ := mk 1
  have hG : mk (fun _ : ℕ ↦ (1 : R)) = G := rfl
  rw [hG]
  have hinv : G * (1 - X) = 1 := mk_one_mul_one_sub_eq_one R
  have hshift_inv : mahlerShift q 1 G * (1 - X ^ q) = 1 := by
    have h := congrArg (mahlerShift q 1) hinv
    simpa [map_mul, map_sub, map_one, mahlerShift_X] using h
  have hpoly : (((∑ j ∈ Finset.range q, (Polynomial.X : R[X]) ^ j : R[X]) : R⟦X⟧)) * (1 - X) =
      1 - X ^ q := by
    have h := congrArg (fun P : R[X] ↦ (P : R⟦X⟧)) (geom_sum_mul_neg (Polynomial.X : R[X]) q)
    simpa only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X,
      Polynomial.coe_pow] using h
  have hprod : ((((∑ j ∈ Finset.range q, (Polynomial.X : R[X]) ^ j : R[X]) : R⟦X⟧)) *
      mahlerShift q 1 G) * (1 - X) = 1 := by
    calc
      ((((∑ j ∈ Finset.range q, (Polynomial.X : R[X]) ^ j : R[X]) : R⟦X⟧)) *
          mahlerShift q 1 G) * (1 - X)
        = mahlerShift q 1 G *
            ((((∑ j ∈ Finset.range q, (Polynomial.X : R[X]) ^ j : R[X]) : R⟦X⟧)) * (1 - X)) := by
            ring
      _ = mahlerShift q 1 G * (1 - X ^ q) := by rw [hpoly]
      _ = 1 := hshift_inv
  calc
    G = ((((∑ j ∈ Finset.range q, (Polynomial.X : R[X]) ^ j : R[X]) : R⟦X⟧) *
          mahlerShift q 1 G) * (1 - X)) * G := by rw [hprod, one_mul]
    _ = (((∑ j ∈ Finset.range q, (Polynomial.X : R[X]) ^ j : R[X]) : R⟦X⟧) *
          mahlerShift q 1 G) * (G * (1 - X)) := by ring
    _ = (((∑ j ∈ Finset.range q, (Polynomial.X : R[X]) ^ j : R[X]) : R⟦X⟧)) *
          mahlerShift q 1 G := by rw [hinv, mul_one]

private theorem geom_poly_ne_zero [Nontrivial R] (q : ℕ) [NeZero q] :
    (∑ j ∈ Finset.range q, (Polynomial.X : R[X]) ^ j) ≠ 0 := by
  intro h0
  have hmul := geom_sum_mul_neg (Polynomial.X : R[X]) q
  rw [h0, zero_mul] at hmul
  have hc := congrArg (fun P : R[X] ↦ P.coeff 0) hmul
  simp [(NeZero.ne q).symm] at hc

/-- The geometric power series `mk (fun _ ↦ 1)` is `q`-Mahler of degree `1` over any nontrivial
commutative ring. -/
theorem isMahlerOfDeg_one_mk_one [Nontrivial R] (q : ℕ) [NeZero q] :
    IsMahlerOfDeg q 1 (mk fun _ : ℕ ↦ (1 : R)) :=
  isMahlerOfDeg_one_of_eq_mul_mahlerShift q (geom_poly_ne_zero q)
    (mk_one_eq_geom_mul_mahlerShift q)

/-- The geometric power series `mk (fun _ ↦ 1)` has Mahler degree `1` over any nontrivial
commutative ring. -/
@[simp, grind =]
theorem mahlerDegree_mk_one [Nontrivial R] (q : ℕ) [NeZero q] :
    mahlerDegree q (mk fun _ : ℕ ↦ (1 : R)) = 1 :=
  mahlerDegree_eq_one_of_isMahlerOfDeg_one (isMahlerOfDeg_one_mk_one q)

/-- Over `ℤ⟦X⟧`, the geometric power series `mk (fun _ ↦ 1)` has degree-one Mahler eigenvalue
`(q : ℚ)`. -/
@[simp, grind =]
theorem mahlerEigenvalue_mk_one (q : ℕ) [NeZero q] :
    mahlerEigenvalue q (mk fun _ : ℕ ↦ (1 : ℤ)) = (q : ℚ) := by
  have hne : (mk fun _ : ℕ ↦ (1 : ℤ)) ≠ 0 := by
    intro h0
    have hc := congrArg (coeff 0) h0
    simp at hc
  rw [mahlerEigenvalue_of_eq_mul_mahlerShift q (geom_poly_ne_zero q) hne
    (mk_one_eq_geom_mul_mahlerShift q)]
  simp [Polynomial.eval_geom_sum]

end PositiveWitnesses

section MahlerLacunary

/-- *Mahler's lacunary power series* `∑_{k ≥ 0} X ^ (2 ^ k) : ℤ⟦X⟧`, whose `n`-th coefficient is
`1` when `n = 2 ^ k` for some `k : ℕ` and `0` otherwise. -/
noncomputable def mahlerLacunary : ℤ⟦X⟧ :=
  mk fun n ↦ @ite ℤ (∃ k : ℕ, n = 2 ^ k) (Classical.propDecidable _) 1 0

/-- Definitional characterization of `PowerSeries.mahlerLacunary`. -/
theorem mahlerLacunary_def :
    mahlerLacunary =
      mk fun n ↦ @ite ℤ (∃ k : ℕ, n = 2 ^ k) (Classical.propDecidable _) 1 0 := by
  rfl

/-- Coefficient formula for `PowerSeries.mahlerLacunary`. -/
theorem coeff_mahlerLacunary (n : ℕ) :
    coeff n mahlerLacunary =
      @ite ℤ (∃ k : ℕ, n = 2 ^ k) (Classical.propDecidable _) 1 0 := by
  rw [mahlerLacunary_def, coeff_mk]

/-- At every power of `2`, the coefficient of `mahlerLacunary` is `1`. -/
@[simp, grind =]
theorem coeff_mahlerLacunary_two_pow (k : ℕ) :
    coeff (2 ^ k) mahlerLacunary = 1 := by
  rw [coeff_mahlerLacunary, ite_eq_left ⟨k, rfl⟩]

/-- At every index that is not a power of `2`, the coefficient of `mahlerLacunary` is `0`. -/
theorem coeff_mahlerLacunary_of_ne_two_pow {n : ℕ} (h : ∀ k : ℕ, n ≠ 2 ^ k) :
    coeff n mahlerLacunary = 0 := by
  rw [coeff_mahlerLacunary, ite_eq_right]
  rintro ⟨k, hk⟩
  exact h k hk

@[simp, grind =]
theorem constantCoeff_mahlerLacunary : constantCoeff mahlerLacunary = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact coeff_mahlerLacunary_of_ne_two_pow fun k ↦ (pow_ne_zero k (by decide : 2 ≠ 0)).symm

theorem mahlerLacunary_ne_zero : mahlerLacunary ≠ 0 := by
  intro h0
  have hc := congrArg (coeff 1) h0
  simpa using (coeff_mahlerLacunary_two_pow 0).symm.trans hc

/-- Inhomogeneous functional equation `M(X) - M(X ^ 2) = X` for Mahler's lacunary series. -/
theorem mahlerLacunary_sub_mahlerShift_one :
    mahlerLacunary - mahlerShift 2 1 mahlerLacunary = X := by
  ext n
  rw [map_sub, coeff_X]
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : coeff 1 mahlerLacunary = 1 := coeff_mahlerLacunary_two_pow 0
    have h2 : coeff 1 (mahlerShift 2 1 mahlerLacunary) = 0 :=
      coeff_mahlerShift_of_not_dvd 2 1 (by decide) mahlerLacunary
    simp [h1, h2]
  · rw [ite_eq_right hn1]
    by_cases hpow : ∃ k : ℕ, n = 2 ^ k
    · obtain ⟨k, rfl⟩ := hpow
      rcases k with _ | m
      · exact absurd rfl hn1
      · have h1 : coeff (2 ^ (m + 1)) mahlerLacunary = 1 := coeff_mahlerLacunary_two_pow (m + 1)
        have h2 : coeff (2 ^ (m + 1)) (mahlerShift 2 1 mahlerLacunary) = 1 := by
          rw [show 2 ^ (m + 1) = 2 ^ 1 * 2 ^ m by ring, coeff_mahlerShift_mul,
            coeff_mahlerLacunary_two_pow]
        omega
    · push Not at hpow
      rw [coeff_mahlerLacunary_of_ne_two_pow hpow, zero_sub, neg_eq_zero]
      by_cases hdvd : 2 ^ 1 ∣ n
      · obtain ⟨m, rfl⟩ := hdvd
        rw [coeff_mahlerShift_mul]
        refine coeff_mahlerLacunary_of_ne_two_pow fun k hk ↦ hpow (k + 1) ?_
        rw [hk]
        ring
      · exact coeff_mahlerShift_of_not_dvd 2 1 hdvd mahlerLacunary

/-- Equivalent additive form `M(X) = X + M(X ^ 2)` for Mahler's lacunary series. -/
theorem mahlerLacunary_eq_X_add_mahlerShift_one :
    mahlerLacunary = X + mahlerShift 2 1 mahlerLacunary :=
  eq_add_of_sub_eq mahlerLacunary_sub_mahlerShift_one

/-- Mahler's lacunary series satisfies the homogeneous degree-two `2`-Mahler equation
`X M(X) - (1 + X) M(X ^ 2) + M(X ^ 4) = 0`. -/
theorem isMahlerEq_two_mahlerLacunary :
    IsMahlerEq 2 2 ![Polynomial.X, -(1 + Polynomial.X), 1] mahlerLacunary := by
  rw [isMahlerEq_two_iff]
  have hp2 : (![Polynomial.X, -(1 + Polynomial.X), (1 : ℤ[X])] : Fin 3 → ℤ[X]) 2 = 1 := rfl
  refine ⟨Polynomial.X_ne_zero, by rw [hp2]; exact one_ne_zero, ?_⟩
  rw [hp2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.coe_X, Polynomial.coe_neg,
    Polynomial.coe_add, Polynomial.coe_one, one_mul]
  have h1 := mahlerLacunary_sub_mahlerShift_one
  have h2 : mahlerShift 2 1 mahlerLacunary - mahlerShift 2 2 mahlerLacunary = X ^ 2 := by
    have h := congrArg (mahlerShift 2 1) h1
    rw [map_sub, ← mahlerShift_add 2 1 1, mahlerShift_X] at h
    exact h
  have hmul : (X : ℤ⟦X⟧) * (mahlerLacunary - mahlerShift 2 1 mahlerLacunary) = X ^ 2 := by
    rw [h1, sq]
  linear_combination hmul - h2

/-- Mahler's lacunary series is `2`-Mahler of degree `2`. -/
theorem isMahlerOfDeg_two_mahlerLacunary : IsMahlerOfDeg 2 2 mahlerLacunary :=
  isMahlerEq_two_mahlerLacunary.isMahlerOfDeg (by decide)

/-- Algebraic irrationality of `mahlerLacunary` via dyadic coefficient gaps: no nonzero polynomial
`Q : ℤ[X]` can multiply `mahlerLacunary` into a polynomial `P : ℤ[X]`. -/
theorem poly_mul_mahlerLacunary_ne_poly {Q P : ℤ[X]} (hQ : Q ≠ 0) :
    (Q : ℤ⟦X⟧) * mahlerLacunary ≠ (P : ℤ⟦X⟧) := by
  intro heq
  let d : ℕ := Q.natDegree
  let k : ℕ := d + P.natDegree + 1
  have hk_gt : k < 2 ^ k := Nat.lt_two_pow_self
  have hd_lt_pow : d < 2 ^ k := lt_trans (by omega : d < k) hk_gt
  have hP_deg_lt : P.natDegree < 2 ^ k + d := by omega
  have hRHS : coeff (2 ^ k + d) (P : ℤ⟦X⟧) = 0 := by
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hP_deg_lt
  have hLHS : coeff (2 ^ k + d) ((Q : ℤ⟦X⟧) * mahlerLacunary) = Q.leadingCoeff := by
    rw [coeff_mul, Finset.sum_eq_single (d, 2 ^ k)]
    · rw [Polynomial.coeff_coe, Polynomial.coeff_natDegree, coeff_mahlerLacunary_two_pow, mul_one]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      by_cases hi_gt : d < i
      · rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hi_gt, zero_mul]
      · have hi_lt : i < d := by
          rcases lt_or_eq_of_le (Nat.not_lt.mp hi_gt) with hlt | rfl
          · exact hlt
          · exfalso
            apply hne
            ext <;> omega
        have hj_gt : 2 ^ k < j := by omega
        have hj_lt : j < 2 ^ (k + 1) := by
          rw [pow_succ']
          omega
        have hj_not_pow : ∀ m : ℕ, j ≠ 2 ^ m := by
          intro m hm
          by_cases hmk : m ≤ k
          · have hle : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hmk
            omega
          · have hle : 2 ^ (k + 1) ≤ 2 ^ m :=
              Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k + 1 ≤ m)
            omega
        rw [coeff_mahlerLacunary_of_ne_two_pow hj_not_pow, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_comm d (2 ^ k))) hnot
  have hlead : Q.leadingCoeff = 0 := by
    rw [← hLHS, heq, hRHS]
  exact Polynomial.leadingCoeff_ne_zero.mpr hQ hlead

/-- Mahler's lacunary series satisfies no degree-one `2`-Mahler equation over `ℤ[X]`. -/
theorem not_exists_isMahlerEq_one_mahlerLacunary :
    ¬ ∃ p : Fin 2 → ℤ[X], IsMahlerEq 2 1 p mahlerLacunary := by
  rintro ⟨p, hp⟩
  obtain ⟨_, hp1, heq⟩ := isMahlerEq_one_iff.mp hp
  have hrel : (((p 0 + p 1 : ℤ[X]) : ℤ⟦X⟧)) * mahlerLacunary =
      (((Polynomial.X * p 1 : ℤ[X]) : ℤ⟦X⟧)) := by
    have hshift : mahlerShift 2 1 mahlerLacunary = mahlerLacunary - X := by
      linear_combination -mahlerLacunary_sub_mahlerShift_one
    rw [hshift] at heq
    push_cast
    linear_combination heq
  have hsum_ne : p 0 + p 1 ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coe_zero, zero_mul] at hrel
    have hXp1 : Polynomial.X * p 1 = 0 := Polynomial.coe_injective ℤ hrel.symm
    exact hp1 ((mul_eq_zero.mp hXp1).resolve_left Polynomial.X_ne_zero)
  exact poly_mul_mahlerLacunary_ne_poly hsum_ne hrel

/-- Mahler's lacunary series is not `2`-Mahler of degree `1`. -/
theorem not_isMahlerOfDeg_one_mahlerLacunary : ¬ IsMahlerOfDeg 2 1 mahlerLacunary :=
  isMahlerOfDeg_one_iff.not.mpr not_exists_isMahlerEq_one_mahlerLacunary

/-- The exact Mahler degree of Mahler's lacunary series in base `2` is `2`. -/
@[simp, grind =]
theorem mahlerDegree_mahlerLacunary : mahlerDegree 2 mahlerLacunary = 2 := by
  rw [mahlerDegree_eq_iff (by decide : 1 ≤ 2)]
  refine ⟨isMahlerOfDeg_two_mahlerLacunary, fun d' hd' hdeg ↦ ?_⟩
  obtain rfl : d' = 1 := by have := hdeg.one_le; omega
  exact not_isMahlerOfDeg_one_mahlerLacunary hdeg

end MahlerLacunary

end PowerSeries
