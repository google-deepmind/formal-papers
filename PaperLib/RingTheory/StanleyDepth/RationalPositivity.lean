module

public import PaperLib.Algebra.Polynomial.BivariateShift
public import PaperLib.Combinatorics.Analytic.Pringsheim
public import Mathlib.RingTheory.LaurentSeries

import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Coefficient Nonnegativity and Uliczka's Rational Decomposition

Ordered-ring bridges for `Polynomial.HasNonnegCoeffs` and `PowerSeries.HasNonnegCoeffs`,
`LaurentSeries.HasNonnegCoeffs`, geometric-series and partial-sum identities for
$(1 - X)^{-1} = \sum_{n=0}^\infty X^n$ (`PowerSeries.mk 1`), degree upper bounds and eventual strict
positivity of coefficients for $G(X) / (1 - X)^r$ when $G(1) > 0$, Uliczka's nonnegative polynomial
decomposition $G(X) / (1 - X)^k = \sum_{\ell=0}^k P_\ell(X) / (1 - X)^\ell$, and concrete
benchmark witnesses.

## Main declarations

- `Polynomial.eval_one_nonneg_of_hasNonnegCoeffs`,
  `Polynomial.eq_zero_of_hasNonnegCoeffs_of_eval_one_le_zero`: evaluation at `1` and vanishing
  criterion for `Polynomial.HasNonnegCoeffs` over ordered semirings / rings.
- `PowerSeries.hasNonnegCoeffs_coe_polynomial_iff`,
  `PowerSeries.hasNonnegCoeffs_zero`, `PowerSeries.hasNonnegCoeffs_one`,
  `PowerSeries.hasNonnegCoeffs_mk_one`, `PowerSeries.hasNonnegCoeffs_mk_one_pow`,
  `PowerSeries.HasNonnegCoeffs.add`, `PowerSeries.HasNonnegCoeffs.mul`,
  `PowerSeries.HasNonnegCoeffs.pow`, `PowerSeries.HasNonnegCoeffs.sum`: compatibility and
  dot-notation helpers for `PowerSeries.HasNonnegCoeffs`.
- `PowerSeries.one_sub_X_mul_mk_one`, `PowerSeries.mk_one_mul_one_sub_X`,
  `PowerSeries.one_sub_X_pow_mul_mk_one_pow`, `PowerSeries.mk_one_pow_mul_one_sub_X_pow`,
  `PowerSeries.coeff_mul_mk_one`, `PowerSeries.coeff_mk_one_pow`: inverse, partial-sum, and
  binomial-coefficient identities for `PowerSeries.mk (1 : ℕ → ℤ)`.
- `LaurentSeries.HasNonnegCoeffs`, `LaurentSeries.hasNonnegCoeffs_def`,
  `LaurentSeries.hasNonnegCoeffs_iff`, `LaurentSeries.hasNonnegCoeffs_coe_powerSeries_iff`,
  `LaurentSeries.hasNonnegCoeffs_coe_powerSeries`,
  `LaurentSeries.hasNonnegCoeffs_single_one_mul_iff`, `LaurentSeries.hasNonnegCoeffs_zero`,
  `LaurentSeries.hasNonnegCoeffs_one`, `LaurentSeries.HasNonnegCoeffs.add`,
  `LaurentSeries.HasNonnegCoeffs.mul`, `LaurentSeries.HasNonnegCoeffs.pow`,
  `LaurentSeries.HasNonnegCoeffs.sum`, `LaurentSeries.one_sub_single_pow_mul_coe_powerSeries`:
  coefficient nonnegativity on `LaurentSeries R`, monomial shift invariance, and power-series
  coercion compatibility.
- `PowerSeries.le_of_one_sub_X_pow_mul_hasNonnegCoeffs`,
  `PowerSeries.coeff_coe_mul_mk_one_of_ge_natDegree`,
  `PowerSeries.exists_forall_ge_coeff_pos_of_eval_one_pos`,
  `PowerSeries.exists_forall_ge_sum_coeff_pos_of_eval_one_pos`,
  `PowerSeries.exists_nonneg_poly_sum_of_hasNonnegCoeffs`: pole-order upper bound, eventual strict
  positivity, and Uliczka's rational decomposition over $\mathbb{N}[X]$.
- `Polynomial.hasNonnegCoeffs_one_add_X_sq_and_not_one_sub_X`,
  `PowerSeries.hasNonnegCoeffs_trinomial_mul_mk_one_and_not_coe`,
  `PowerSeries.not_hasNonnegCoeffs_one_sub_two_X_add_two_X_sq_mul_mk_one`: concrete positive and
  negative benchmark witnesses on `Polynomial ℤ` and `PowerSeries ℤ`.

## References

* Adrian Popescu, *An algorithm to compute the Hilbert depth*, arXiv:1307.6084 (2013) (source
  licensed under CC-PDDC).
-/

@[expose] public section

/-! ### 1. Evaluation and vanishing lemmas for `Polynomial.HasNonnegCoeffs` -/

namespace Polynomial

/-- Evaluating a polynomial with nonnegative coefficients at `1` yields a nonnegative element. -/
theorem eval_one_nonneg_of_hasNonnegCoeffs {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedAddMonoid R] {p : Polynomial R} (hp : p.HasNonnegCoeffs) :
    0 ≤ p.eval 1 := by
  rw [eval_eq_sum_range]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hp i

/-- A polynomial with nonnegative coefficients satisfying `p.eval 1 ≤ 0` over an ordered semiring
with `IsOrderedCancelAddMonoid` is zero. -/
theorem eq_zero_of_hasNonnegCoeffs_of_eval_one_le_zero {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] {p : Polynomial R} (hp : p.HasNonnegCoeffs)
    (heval : p.eval 1 ≤ 0) : p = 0 := by
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i = 0 := by
    have h0 : p.eval 1 = 0 := le_antisymm heval (eval_one_nonneg_of_hasNonnegCoeffs hp)
    simpa [eval_eq_sum_range] using h0
  have hzero : ∀ i ∈ Finset.range (p.natDegree + 1), p.coeff i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hp i).mp hsum
  ext n
  rw [coeff_zero]
  by_cases hn : n < p.natDegree + 1
  · exact hzero n (Finset.mem_range.mpr hn)
  · exact p.coeff_eq_zero_of_natDegree_lt (by omega)

end Polynomial

/-! ### 2. Helpers for `PowerSeries.HasNonnegCoeffs` and geometric series in `PowerSeries` -/

namespace PowerSeries

/-- Coercion from `R[X]` to `R⟦X⟧` preserves and reflects `HasNonnegCoeffs`. -/
@[grind =]
theorem hasNonnegCoeffs_coe_polynomial_iff {R : Type*} [Semiring R] [PartialOrder R]
    (p : Polynomial R) : HasNonnegCoeffs (p : PowerSeries R) ↔ p.HasNonnegCoeffs :=
  hasNonnegCoeffs_iff.trans (forall_congr' fun _ ↦ by rw [Polynomial.coeff_coe])

/-- The zero power series in `R⟦X⟧` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_zero {R : Type*} [Zero R] [Preorder R] :
    HasNonnegCoeffs (0 : R⟦X⟧) := inferInstance

/-- The unit power series `1 : R⟦X⟧` has nonnegative coefficients over an ordered semiring. -/
theorem hasNonnegCoeffs_one {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] :
    HasNonnegCoeffs (1 : R⟦X⟧) := inferInstance

/-- The geometric series `PowerSeries.mk (1 : ℕ → R) = ∑ X^n` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_mk_one {R : Type*} [Semiring R] [PartialOrder R] [ZeroLEOneClass R] :
    HasNonnegCoeffs (PowerSeries.mk (1 : ℕ → R)) :=
  hasNonnegCoeffs_mk_iff.mpr fun _ ↦ zero_le_one

/-- Every power `(PowerSeries.mk (1 : ℕ → R)) ^ k` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_mk_one_pow {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (k : ℕ) : HasNonnegCoeffs ((PowerSeries.mk (1 : ℕ → R)) ^ k) := by
  let _ : HasNonnegCoeffs (PowerSeries.mk (1 : ℕ → R)) := hasNonnegCoeffs_mk_one
  exact instHasNonnegCoeffsPow _ k

/-- Dot-notation closure of `PowerSeries.HasNonnegCoeffs` under addition. -/
theorem HasNonnegCoeffs.add {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {f g : R⟦X⟧} (hf : f.HasNonnegCoeffs) (hg : g.HasNonnegCoeffs) :
    (f + g).HasNonnegCoeffs :=
  let _ := hf
  let _ := hg
  instHasNonnegCoeffsAdd f g

/-- Dot-notation closure of `PowerSeries.HasNonnegCoeffs` under multiplication. -/
theorem HasNonnegCoeffs.mul {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {f g : R⟦X⟧} (hf : f.HasNonnegCoeffs) (hg : g.HasNonnegCoeffs) :
    (f * g).HasNonnegCoeffs :=
  let _ := hf
  let _ := hg
  instHasNonnegCoeffsMul f g

/-- Dot-notation closure of `PowerSeries.HasNonnegCoeffs` under natural powers. -/
theorem HasNonnegCoeffs.pow {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {f : R⟦X⟧} (hf : f.HasNonnegCoeffs) (k : ℕ) :
    (f ^ k).HasNonnegCoeffs :=
  let _ := hf
  instHasNonnegCoeffsPow f k

/-- Dot-notation closure of `PowerSeries.HasNonnegCoeffs` under finite sums. -/
theorem HasNonnegCoeffs.sum {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {ι : Type*} (s : Finset ι) {f : ι → R⟦X⟧}
    (hf : ∀ i ∈ s, (f i).HasNonnegCoeffs) :
    (∑ i ∈ s, f i).HasNonnegCoeffs :=
  hasNonnegCoeffs_sum s hf

/-- Left-inverse identity `(1 - X) * mk 1 = 1` in `PowerSeries R`. -/
theorem one_sub_X_mul_mk_one {R : Type*} [Ring R] :
    (1 - PowerSeries.X : PowerSeries R) * PowerSeries.mk 1 = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_X_mul]

/-- Right-inverse identity `mk 1 * (1 - X) = 1` in `PowerSeries R`. -/
theorem mk_one_mul_one_sub_X {R : Type*} [CommRing R] :
    (PowerSeries.mk 1 : PowerSeries R) * (1 - PowerSeries.X) = 1 := by
  rw [mul_comm, one_sub_X_mul_mk_one]

/-- Left-inverse identity `((1 - X) ^ k) * (mk 1) ^ k = 1` in `PowerSeries R`. -/
theorem one_sub_X_pow_mul_mk_one_pow {R : Type*} [CommRing R] (k : ℕ) :
    ((1 - PowerSeries.X : PowerSeries R) ^ k) * (PowerSeries.mk 1) ^ k = 1 := by
  rw [← mul_pow, one_sub_X_mul_mk_one, one_pow]

/-- Right-inverse identity `((mk 1) ^ k) * (1 - X) ^ k = 1` in `PowerSeries R`. -/
theorem mk_one_pow_mul_one_sub_X_pow {R : Type*} [CommRing R] (k : ℕ) :
    ((PowerSeries.mk 1 : PowerSeries R) ^ k) * (1 - PowerSeries.X) ^ k = 1 := by
  rw [← mul_pow, mk_one_mul_one_sub_X, one_pow]

/-- Multiplying `f : PowerSeries R` by `PowerSeries.mk 1` takes partial sums of coefficients. -/
theorem coeff_mul_mk_one {R : Type*} [Semiring R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f * PowerSeries.mk 1) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j (PowerSeries.mk 1)) n]
  simp

private lemma sum_range_choose_add (k n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), Nat.choose (i + k) k = Nat.choose (n + (k + 1)) (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : n + (k + 1) = (n + k) + 1 := by omega
    have h2 : n + 1 + k = n + k + 1 := by omega
    have h3 : n + 1 + (k + 1) = (n + k + 1) + 1 := by omega
    rw [h1, h2, h3, add_comm ((n + k + 1).choose (k + 1)), ← Nat.choose_succ_succ]

/-- Binomial-coefficient formula `[X^n] (1 - X)^{-(k+1)} = Nat.choose (n + k) k`. -/
theorem coeff_mk_one_pow {R : Type*} [Semiring R] (k n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.mk (1 : ℕ → R)) ^ (k + 1)) =
      (Nat.choose (n + k) k : R) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, coeff_mul_mk_one]
    simp_rw [ih]
    rw [← Nat.cast_sum, sum_range_choose_add]

end PowerSeries

/-! ### 3. Coefficient nonnegativity in `LaurentSeries` -/

namespace LaurentSeries

/-- Predicate that every Laurent coefficient of `f : LaurentSeries R` is nonnegative. -/
def HasNonnegCoeffs {R : Type*} [Zero R] [LE R] (f : LaurentSeries R) : Prop :=
  ∀ n : ℤ, 0 ≤ f.coeff n

/-- Definitional unfolding of `LaurentSeries.HasNonnegCoeffs`. -/
lemma hasNonnegCoeffs_def {R : Type*} [Zero R] [LE R] (f : LaurentSeries R) :
    f.HasNonnegCoeffs = (∀ n : ℤ, 0 ≤ f.coeff n) := rfl

/-- Equivalence form of `LaurentSeries.HasNonnegCoeffs`. -/
@[simp, grind =]
theorem hasNonnegCoeffs_iff {R : Type*} [Zero R] [LE R] {f : LaurentSeries R} :
    f.HasNonnegCoeffs ↔ ∀ n : ℤ, 0 ≤ f.coeff n := Iff.rfl

/-- Coercion from `PowerSeries R` to `LaurentSeries R` preserves and reflects `HasNonnegCoeffs`. -/
@[grind =]
theorem hasNonnegCoeffs_coe_powerSeries_iff {R : Type*} [CommRing R] [PartialOrder R]
    (f : PowerSeries R) :
    HasNonnegCoeffs (f : LaurentSeries R) ↔ f.HasNonnegCoeffs := by
  refine ⟨fun hf ↦ PowerSeries.hasNonnegCoeffs_iff.mpr fun n ↦ ?_,
    fun hf i ↦ ?_⟩
  · simpa [coeff_coe_powerSeries] using hf n
  · rw [PowerSeries.coeff_coe]
    split_ifs
    · exact le_rfl
    · exact hf.coeff_nonneg i.natAbs

/-- Coercion compatibility from `PowerSeries R` to `LaurentSeries R` for `HasNonnegCoeffs`. -/
theorem hasNonnegCoeffs_coe_powerSeries {R : Type*} [CommRing R] [PartialOrder R]
    (f : PowerSeries R) :
    HasNonnegCoeffs (f : LaurentSeries R) ↔ f.HasNonnegCoeffs :=
  hasNonnegCoeffs_coe_powerSeries_iff f

/-- Multiplying by a degree-`s` monomial `HahnSeries.single s 1` preserves and reflects
`LaurentSeries.HasNonnegCoeffs`. -/
@[grind =]
theorem hasNonnegCoeffs_single_one_mul_iff {R : Type*} [Semiring R] [PartialOrder R]
    (s : ℤ) (f : LaurentSeries R) :
    HasNonnegCoeffs (HahnSeries.single s (1 : R) * f) ↔ HasNonnegCoeffs f := by
  refine ⟨fun hf n ↦ ?_, fun hf n ↦ ?_⟩
  · have h := hf (n + s)
    rwa [HahnSeries.coeff_single_mul, one_mul, add_sub_cancel_right] at h
  · rw [HahnSeries.coeff_single_mul, one_mul]
    exact hf (n - s)

/-- The zero Laurent series in `LaurentSeries R` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_zero {R : Type*} [Zero R] [Preorder R] :
    HasNonnegCoeffs (0 : LaurentSeries R) := fun _ ↦ by simp

/-- The unit Laurent series `1 : LaurentSeries R` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_one {R : Type*} [Semiring R] [PartialOrder R] [ZeroLEOneClass R] :
    HasNonnegCoeffs (1 : LaurentSeries R) := fun n ↦ by
  rw [HahnSeries.coeff_one]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- `LaurentSeries.HasNonnegCoeffs` is closed under addition. -/
theorem HasNonnegCoeffs.add {R : Type*} [AddMonoid R] [Preorder R] [AddLeftMono R]
    {f g : LaurentSeries R} (hf : HasNonnegCoeffs f) (hg : HasNonnegCoeffs g) :
    HasNonnegCoeffs (f + g) := fun n ↦ by
  rw [HahnSeries.coeff_add']
  exact add_nonneg (hf n) (hg n)

/-- `LaurentSeries.HasNonnegCoeffs` is closed under multiplication. -/
theorem HasNonnegCoeffs.mul {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {f g : LaurentSeries R}
    (hf : HasNonnegCoeffs f) (hg : HasNonnegCoeffs g) :
    HasNonnegCoeffs (f * g) := fun n ↦ by
  rw [HahnSeries.coeff_mul]
  exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hf u.1) (hg u.2)

/-- `LaurentSeries.HasNonnegCoeffs` is closed under natural powers. -/
theorem HasNonnegCoeffs.pow {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {f : LaurentSeries R} (hf : HasNonnegCoeffs f) (k : ℕ) :
    HasNonnegCoeffs (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact hasNonnegCoeffs_one
  | succ k ih => rw [pow_succ]; exact ih.mul hf

/-- `LaurentSeries.HasNonnegCoeffs` is closed under finite sums. -/
theorem HasNonnegCoeffs.sum {R : Type*} [AddCommMonoid R] [PartialOrder R]
    [IsOrderedAddMonoid R] {ι : Type*} (s : Finset ι) {f : ι → LaurentSeries R}
    (hf : ∀ i ∈ s, HasNonnegCoeffs (f i)) :
    HasNonnegCoeffs (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact HasNonnegCoeffs.add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Compatibility of `(1 - X)^e * f` under the coercion `PowerSeries R → LaurentSeries R`. -/
theorem one_sub_single_pow_mul_coe_powerSeries {R : Type*} [CommRing R] (e : ℕ)
    (f : PowerSeries R) :
    ((1 - HahnSeries.single 1 (1 : R) : LaurentSeries R) ^ e) * (f : LaurentSeries R) =
      ((((1 - PowerSeries.X : PowerSeries R) ^ e) * f : PowerSeries R) : LaurentSeries R) := by
  rw [PowerSeries.coe_mul, PowerSeries.coe_pow]
  change ((1 - HahnSeries.single 1 (1 : R) : LaurentSeries R) ^ e) * (f : LaurentSeries R) =
    (((1 - PowerSeries.X : PowerSeries R) : LaurentSeries R) ^ e) * (f : LaurentSeries R)
  rw [PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_X]

end LaurentSeries

/-! ### 4. Pole-order bound, eventual positivity, and Uliczka's rational decomposition -/

namespace PowerSeries

/-- If `(1 - X)^d * F = G` for `G : Polynomial ℤ` with `0 < G.eval 1` and `(1 - X)^e * F` has
nonnegative coefficients, then `e ≤ d`. -/
theorem le_of_one_sub_X_pow_mul_hasNonnegCoeffs {G : Polynomial ℤ} {d e : ℕ} {F : PowerSeries ℤ}
    (hG : 0 < G.eval 1)
    (hF : ((1 - PowerSeries.X : PowerSeries ℤ) ^ d) * F = (G : PowerSeries ℤ))
    (he : (((1 - PowerSeries.X : PowerSeries ℤ) ^ e) * F).HasNonnegCoeffs) :
    e ≤ d := by
  by_contra hlt
  have hsub_ne : e - d ≠ 0 := by omega
  let P : Polynomial ℤ := (1 - Polynomial.X) ^ (e - d) * G
  have hP_coe : (P : PowerSeries ℤ) = ((1 - PowerSeries.X : PowerSeries ℤ) ^ e) * F := by
    have hed : e - d + d = e := by omega
    calc
      (P : PowerSeries ℤ)
          = ((1 - PowerSeries.X : PowerSeries ℤ) ^ (e - d)) * (G : PowerSeries ℤ) := by
            simp [P]
      _ = ((1 - PowerSeries.X : PowerSeries ℤ) ^ (e - d)) *
            (((1 - PowerSeries.X : PowerSeries ℤ) ^ d) * F) := by rw [← hF]
      _ = ((1 - PowerSeries.X : PowerSeries ℤ) ^ (e - d + d)) * F := by
            rw [← mul_assoc, ← pow_add]
      _ = ((1 - PowerSeries.X : PowerSeries ℤ) ^ e) * F := by rw [hed]
  have hP_nn : P.HasNonnegCoeffs :=
    (hasNonnegCoeffs_coe_polynomial_iff P).mp (hP_coe.symm ▸ he)
  have hP_eval : P.eval 1 ≤ 0 := by
    simp [P, zero_pow hsub_ne]
  have hP0 : P = 0 := Polynomial.eq_zero_of_hasNonnegCoeffs_of_eval_one_le_zero hP_nn hP_eval
  have h1X_ne : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Polynomial ℤ ↦ q.coeff 0) h0
    simp at hc
  have hG0 : G = 0 := (mul_eq_zero.mp hP0).resolve_left (pow_ne_zero (e - d) h1X_ne)
  simp [hG0] at hG

/-- For `m ≥ G.natDegree`, the `m`-th coefficient of `(G : PowerSeries R) * mk 1` equals
`G.eval 1`. -/
theorem coeff_coe_mul_mk_one_of_ge_natDegree {R : Type*} [Semiring R] {G : Polynomial R} {m : ℕ}
    (hm : G.natDegree ≤ m) :
    PowerSeries.coeff m ((G : PowerSeries R) * PowerSeries.mk 1) = G.eval 1 := by
  rw [coeff_mul_mk_one, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hm)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Polynomial.coeff_coe]

private lemma exists_forall_ge_sum_pos_of_forall_ge_pos {u : ℕ → ℤ} {N : ℕ}
    (hu : ∀ m ≥ N, 1 ≤ u m) :
    ∃ M : ℕ, ∀ m ≥ M, 1 ≤ ∑ i ∈ Finset.range (m + 1), u i := by
  let C : ℤ := ∑ i ∈ Finset.range N, u i
  refine ⟨N + (-C).toNat, fun m hm ↦ ?_⟩
  have hNm : N ≤ m := by omega
  have hsplit : m + 1 = N + (m + 1 - N) := by omega
  rw [hsplit, Finset.sum_range_add]
  have htail : ((m + 1 - N : ℕ) : ℤ) ≤ ∑ j ∈ Finset.range (m + 1 - N), u (N + j) := by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.range (m + 1 - N)) ↦
      hu (N + j) (Nat.le_add_right N j)
  change 1 ≤ C + ∑ j ∈ Finset.range (m + 1 - N), u (N + j)
  omega

/-- Eventual strict positivity of coefficients: if `0 < G.eval 1` and `1 ≤ r`, then the
coefficients of `(G : PowerSeries ℤ) * (mk 1) ^ r` are at least `1` for all sufficiently large
indices. -/
theorem exists_forall_ge_coeff_pos_of_eval_one_pos {G : Polynomial ℤ} (hG : 0 < G.eval 1)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ N : ℕ, ∀ m ≥ N, 1 ≤ PowerSeries.coeff m ((G : PowerSeries ℤ) * (PowerSeries.mk 1) ^ r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero =>
    refine ⟨G.natDegree, fun m hm ↦ ?_⟩
    rw [pow_one, coeff_coe_mul_mk_one_of_ge_natDegree hm]
    omega
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih (Nat.le_add_left 1 k)
    obtain ⟨M, hM⟩ := exists_forall_ge_sum_pos_of_forall_ge_pos hN
    refine ⟨M, fun m hm ↦ ?_⟩
    have hmul :
        (G : PowerSeries ℤ) * (PowerSeries.mk 1) ^ (k + 1 + 1) =
          ((G : PowerSeries ℤ) * (PowerSeries.mk 1) ^ (k + 1)) * PowerSeries.mk 1 := by
      rw [pow_succ, mul_assoc]
    rw [hmul, coeff_mul_mk_one]
    exact hM m hm

/-- Eventual strict positivity of partial sums of coefficients of
`(G : PowerSeries ℤ) * (mk 1) ^ r` when `0 < G.eval 1` and `1 ≤ r`. -/
theorem exists_forall_ge_sum_coeff_pos_of_eval_one_pos {G : Polynomial ℤ} (hG : 0 < G.eval 1)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ B : ℕ, ∀ β ≥ B,
      1 ≤ ∑ i ∈ Finset.range (β + 1),
        PowerSeries.coeff i ((G : PowerSeries ℤ) * (PowerSeries.mk 1) ^ r) := by
  obtain ⟨N, hN⟩ := exists_forall_ge_coeff_pos_of_eval_one_pos hG hr
  exact exists_forall_ge_sum_pos_of_forall_ge_pos hN

private lemma X_pow_mul_cancel_int {N : ℕ} {f g : PowerSeries ℤ}
    (h : PowerSeries.X ^ N * f = PowerSeries.X ^ N * g) : f = g := by
  ext j
  have hj := congrArg (PowerSeries.coeff (j + N)) h
  simpa [coeff_X_pow_mul] using hj

/-- Uliczka's nonnegative rational decomposition: if `G : Polynomial ℤ` satisfies `0 < G.eval 1`
and `F = (G : PowerSeries ℤ) * (mk 1) ^ k` has nonnegative coefficients, then
`F = ∑ ℓ : Fin (k + 1), (P ℓ : PowerSeries ℤ) * (mk 1) ^ (ℓ : ℕ)` for polynomials
`P ℓ : Polynomial ℤ` with nonnegative coefficients. -/
theorem exists_nonneg_poly_sum_of_hasNonnegCoeffs {k : ℕ} {G : Polynomial ℤ}
    (hG : 0 < G.eval 1)
    (hF : ((G : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k).HasNonnegCoeffs) :
    ∃ P : Fin (k + 1) → Polynomial ℤ,
      (∀ ℓ : Fin (k + 1), (P ℓ).HasNonnegCoeffs) ∧
      (G : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k =
        ∑ ℓ : Fin (k + 1), (P ℓ : PowerSeries ℤ) * (PowerSeries.mk 1) ^ (ℓ : ℕ) := by
  induction k generalizing G with
  | zero =>
    have hG_nn : G.HasNonnegCoeffs := (hasNonnegCoeffs_coe_polynomial_iff G).mp (by simpa using hF)
    exact ⟨fun _ ↦ G, fun _ ↦ hG_nn, by simp⟩
  | succ k ih =>
    have ⟨N, hN⟩ : ∃ N : ℕ, ∀ m ≥ N + 1,
        0 ≤ PowerSeries.coeff m ((G : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k) := by
      by_cases hk : k = 0
      · subst hk
        refine ⟨G.natDegree, fun m hm ↦ ?_⟩
        rw [pow_zero, mul_one, Polynomial.coeff_coe, G.coeff_eq_zero_of_natDegree_lt (by omega)]
      · obtain ⟨N, hN⟩ :=
          exists_forall_ge_coeff_pos_of_eval_one_pos hG (Nat.one_le_iff_ne_zero.mpr hk)
        exact ⟨N, fun m hm ↦ le_trans zero_le_one (hN m (by omega))⟩
    let F : PowerSeries ℤ := (G : PowerSeries ℤ) * (PowerSeries.mk 1) ^ (k + 1)
    let A : Polynomial ℤ := PowerSeries.trunc N F
    let B : PowerSeries ℤ := PowerSeries.mk fun j ↦ PowerSeries.coeff (j + N) F
    have hA_nn : A.HasNonnegCoeffs := fun m ↦ by
      rw [coeff_trunc]
      split_ifs
      · exact hF.coeff_nonneg m
      · exact le_rfl
    have hF_split : F = PowerSeries.X ^ N * B + (A : PowerSeries ℤ) :=
      eq_X_pow_mul_shift_add_trunc N F
    have h1XF :
        (1 - PowerSeries.X : PowerSeries ℤ) * F =
          (G : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k := by
      calc
        (1 - PowerSeries.X : PowerSeries ℤ) * F
            = ((G : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k) *
                ((1 - PowerSeries.X : PowerSeries ℤ) * PowerSeries.mk 1) := by
              simp [F, pow_succ]
              ring
        _ = (G : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k := by
              rw [one_sub_X_mul_mk_one, mul_one]
    have hpowF :
        ((1 - PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * F = (G : PowerSeries ℤ) := by
      calc
        ((1 - PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * F
            = (G : PowerSeries ℤ) *
                (((1 - PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) *
                  (PowerSeries.mk 1) ^ (k + 1)) := by
              simp [F]
              ring
        _ = (G : PowerSeries ℤ) := by rw [one_sub_X_pow_mul_mk_one_pow, mul_one]
    let H : Polynomial ℤ := G - (1 - Polynomial.X) ^ (k + 1) * A
    have hH_coe :
        (H : PowerSeries ℤ) =
          PowerSeries.X ^ N * (((1 - PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * B) := by
      calc
        (H : PowerSeries ℤ)
            = (G : PowerSeries ℤ) -
                ((1 - PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * (A : PowerSeries ℤ) := by
              simp [H]
        _ = ((1 - PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * F -
              ((1 - PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * (A : PowerSeries ℤ) := by
              rw [hpowF]
        _ = ((1 - PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * (PowerSeries.X ^ N * B) := by
              rw [← mul_sub, hF_split, add_sub_cancel_right]
        _ = PowerSeries.X ^ N * (((1 - PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * B) := by
              ring
    have hH_dvd : Polynomial.X ^ N ∣ H := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [← Polynomial.coeff_coe, hH_coe, coeff_X_pow_mul']
      split_ifs with hNd
      · omega
      · rfl
    obtain ⟨G', hG'_eq⟩ := hH_dvd
    have hG'_eval : 0 < G'.eval 1 := by
      have hevalH : H.eval 1 = G.eval 1 := by
        simp [H]
      have hevalG' : H.eval 1 = G'.eval 1 := by
        simp [hG'_eq]
      omega
    have hG'_coe :
        (G' : PowerSeries ℤ) = ((1 - PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * B := by
      apply X_pow_mul_cancel_int (N := N)
      calc
        PowerSeries.X ^ N * (G' : PowerSeries ℤ) = (H : PowerSeries ℤ) := by
          simp [hG'_eq]
        _ = PowerSeries.X ^ N * (((1 - PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * B) := hH_coe
    have hG'_mk :
        (G' : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k =
          (1 - PowerSeries.X : PowerSeries ℤ) * B := by
      calc
        (G' : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k
            = (((1 - PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * B) *
                (PowerSeries.mk 1) ^ k := by rw [hG'_coe]
        _ = ((1 - PowerSeries.X : PowerSeries ℤ) * B) *
              (((1 - PowerSeries.X : PowerSeries ℤ) ^ k) * (PowerSeries.mk 1) ^ k) := by
              rw [pow_succ]
              ring
        _ = (1 - PowerSeries.X : PowerSeries ℤ) * B := by
              rw [one_sub_X_pow_mul_mk_one_pow, mul_one]
    have h1XB_nn : ((1 - PowerSeries.X : PowerSeries ℤ) * B).HasNonnegCoeffs := by
      rw [hasNonnegCoeffs_iff]
      intro j
      rw [sub_mul, one_mul, map_sub]
      cases j with
      | zero =>
        simpa [B] using hF.coeff_nonneg N
      | succ j =>
        rw [coeff_succ_X_mul]
        simp only [B, coeff_mk]
        have hstep :
            PowerSeries.coeff (j + 1 + N) F - PowerSeries.coeff (j + N) F =
              PowerSeries.coeff (j + N + 1) ((1 - PowerSeries.X : PowerSeries ℤ) * F) := by
          rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]
          have hidx : j + 1 + N = j + N + 1 := by omega
          rw [hidx]
        rw [hstep, h1XF]
        exact hN (j + N + 1) (by omega)
    obtain ⟨Q, hQ_nn, hQ_sum⟩ := ih hG'_eval (hG'_mk.symm ▸ h1XB_nn)
    have hB_sum :
        B = ∑ j : Fin (k + 1),
          (Q j : PowerSeries ℤ) * (PowerSeries.mk 1) ^ ((j : ℕ) + 1) := by
      calc
        B = B * ((1 - PowerSeries.X : PowerSeries ℤ) * PowerSeries.mk 1) := by
              rw [one_sub_X_mul_mk_one, mul_one]
        _ = ((1 - PowerSeries.X : PowerSeries ℤ) * B) * PowerSeries.mk 1 := by ring
        _ = ((G' : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k) * PowerSeries.mk 1 := by
              rw [← hG'_mk]
        _ = (∑ j : Fin (k + 1), (Q j : PowerSeries ℤ) * (PowerSeries.mk 1) ^ (j : ℕ)) *
              PowerSeries.mk 1 := by rw [hQ_sum]
        _ = ∑ j : Fin (k + 1),
              (Q j : PowerSeries ℤ) * (PowerSeries.mk 1) ^ ((j : ℕ) + 1) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [pow_succ, mul_assoc]
    let P : Fin (k + 2) → Polynomial ℤ := Fin.cases A fun j ↦ Polynomial.X ^ N * Q j
    refine ⟨P, fun ℓ ↦ ?_, ?_⟩
    · refine Fin.cases hA_nn (fun j ↦ ?_) ℓ
      exact (Polynomial.hasNonnegCoeffs_X.pow N).mul (hQ_nn j)
    · rw [Fin.sum_univ_succ]
      simp only [P, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, pow_zero, mul_one,
        Fin.val_succ, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
      calc
        F = (A : PowerSeries ℤ) + PowerSeries.X ^ N * B := by
              rw [hF_split, add_comm]
        _ = (A : PowerSeries ℤ) +
              PowerSeries.X ^ N *
                ∑ j : Fin (k + 1),
                  (Q j : PowerSeries ℤ) * (PowerSeries.mk 1) ^ ((j : ℕ) + 1) := by
              rw [hB_sum]
        _ = (A : PowerSeries ℤ) +
              ∑ j : Fin (k + 1),
                PowerSeries.X ^ N * (Q j : PowerSeries ℤ) *
                  (PowerSeries.mk 1) ^ ((j : ℕ) + 1) := by
              rw [Finset.mul_sum]
              refine congrArg ((A : PowerSeries ℤ) + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
              rw [mul_assoc]

end PowerSeries

/-! ### 5. Concrete benchmark witnesses -/

namespace Polynomial

/-- Positive and negative benchmark witnesses for `Polynomial.HasNonnegCoeffs`:
`1 + X ^ 2` has nonnegative coefficients, whereas `1 - X` has negative linear coefficient `-1`. -/
theorem hasNonnegCoeffs_one_add_X_sq_and_not_one_sub_X :
    ((1 + Polynomial.X ^ 2 : Polynomial ℤ)).HasNonnegCoeffs ∧
      ¬ ((1 - Polynomial.X : Polynomial ℤ)).HasNonnegCoeffs := by
  refine ⟨hasNonnegCoeffs_one.add (hasNonnegCoeffs_X.pow 2), fun h ↦ ?_⟩
  have h1 := h 1
  simp [coeff_one] at h1

end Polynomial

namespace PowerSeries

/-- Positive and negative benchmark witnesses for Uliczka's rational positivity phenomenon:
for `G = 1 - X + X ^ 2 : Polynomial ℤ`, the numerator coercion `(G : PowerSeries ℤ)` fails
`HasNonnegCoeffs`, whereas `(G : PowerSeries ℤ) * mk 1 = 1 + X ^ 2 * mk 1` satisfies
`HasNonnegCoeffs`. -/
theorem hasNonnegCoeffs_trinomial_mul_mk_one_and_not_coe :
    (((1 - Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) *
        PowerSeries.mk 1).HasNonnegCoeffs ∧
      ¬ (((1 - Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) :
          PowerSeries ℤ)).HasNonnegCoeffs := by
  refine ⟨hasNonnegCoeffs_iff.mpr fun m ↦ ?_, fun h ↦ ?_⟩
  · by_cases hm : m < 2
    · interval_cases m <;> simp [coeff_mul_mk_one, Finset.sum_range_succ]
    · have hdeg : (1 - Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ).natDegree ≤ 2 := by
        compute_degree!
      rw [coeff_coe_mul_mk_one_of_ge_natDegree (by omega)]
      simp
  · have hpoly : ((1 - Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ)).HasNonnegCoeffs :=
      (hasNonnegCoeffs_coe_polynomial_iff _).mp h
    have h1 := hpoly 1
    simp [Polynomial.coeff_one] at h1

/-- Negative benchmark witness on `PowerSeries ℤ`: although `1 - 2 * X + 2 * X ^ 2` evaluates
to `1 > 0` at `1`, multiplying once by `mk 1` leaves degree-`1` coefficient `-1`, while
multiplying by `(mk 1) ^ 2` restores `HasNonnegCoeffs`. -/
theorem not_hasNonnegCoeffs_one_sub_two_X_add_two_X_sq_mul_mk_one :
    ¬ (((1 - 2 * Polynomial.X + 2 * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) *
        PowerSeries.mk 1).HasNonnegCoeffs ∧
      (((1 - 2 * Polynomial.X + 2 * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) *
        (PowerSeries.mk 1) ^ 2).HasNonnegCoeffs := by
  let H : Polynomial ℤ := 1 - 2 * Polynomial.X + 2 * Polynomial.X ^ 2
  have hH_poly : H = (1 - Polynomial.X) ^ 2 + Polynomial.X ^ 2 := by
    dsimp [H]
    ring
  have hH_coe :
      (H : PowerSeries ℤ) = (1 - PowerSeries.X : PowerSeries ℤ) ^ 2 + PowerSeries.X ^ 2 := by
    simp [hH_poly]
  refine ⟨fun hbad ↦ ?_, ?_⟩
  · have hmul1 :
        (H : PowerSeries ℤ) * PowerSeries.mk 1 =
          (1 - PowerSeries.X : PowerSeries ℤ) + PowerSeries.X ^ 2 * PowerSeries.mk 1 := by
      calc
        (H : PowerSeries ℤ) * PowerSeries.mk 1
            = ((1 - PowerSeries.X : PowerSeries ℤ) ^ 2 + PowerSeries.X ^ 2) *
                PowerSeries.mk 1 := by rw [hH_coe]
        _ = (1 - PowerSeries.X : PowerSeries ℤ) *
              ((1 - PowerSeries.X : PowerSeries ℤ) * PowerSeries.mk 1) +
              PowerSeries.X ^ 2 * PowerSeries.mk 1 := by ring
        _ = (1 - PowerSeries.X : PowerSeries ℤ) + PowerSeries.X ^ 2 * PowerSeries.mk 1 := by
              rw [one_sub_X_mul_mk_one, mul_one]
    have h1 : 0 ≤ PowerSeries.coeff 1 ((H : PowerSeries ℤ) * PowerSeries.mk 1) :=
      hbad.coeff_nonneg 1
    rw [hmul1, map_add, map_sub, coeff_one, coeff_X_pow_mul'] at h1
    simp at h1
  · have hdecomp :
        (H : PowerSeries ℤ) * (PowerSeries.mk 1) ^ 2 =
          (1 : PowerSeries ℤ) + PowerSeries.X ^ 2 * (PowerSeries.mk 1) ^ 2 := by
      calc
        (H : PowerSeries ℤ) * (PowerSeries.mk 1) ^ 2
            = ((1 - PowerSeries.X : PowerSeries ℤ) ^ 2 + PowerSeries.X ^ 2) *
                (PowerSeries.mk 1) ^ 2 := by rw [hH_coe]
        _ = ((1 - PowerSeries.X : PowerSeries ℤ) ^ 2) * (PowerSeries.mk 1) ^ 2 +
              PowerSeries.X ^ 2 * (PowerSeries.mk 1) ^ 2 := by rw [add_mul]
        _ = (1 : PowerSeries ℤ) + PowerSeries.X ^ 2 * (PowerSeries.mk 1) ^ 2 := by
              rw [one_sub_X_pow_mul_mk_one_pow]
    rw [hdecomp]
    have hX2 : (PowerSeries.X ^ 2 : PowerSeries ℤ).HasNonnegCoeffs := by
      have hpoly : ((Polynomial.X ^ 2 : Polynomial ℤ)).HasNonnegCoeffs :=
        Polynomial.hasNonnegCoeffs_X.pow 2
      simpa using (hasNonnegCoeffs_coe_polynomial_iff (Polynomial.X ^ 2)).mpr hpoly
    exact hasNonnegCoeffs_one.add (hX2.mul (hasNonnegCoeffs_mk_one.pow 2))

end PowerSeries
