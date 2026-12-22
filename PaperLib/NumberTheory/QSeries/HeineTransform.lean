module

public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import PaperLib.NumberTheory.QSeries.Lebesgue
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Formal $q$-Binomial Theorem, Heine's First Transformation, and Ramanujan's False Theta Series

Formal $q$-hypergeometric series and classical series-product identities over arbitrary
commutative rings `R⟦X⟧` under standard Lean axioms, paired with `HasSum`, `tsum`, and `tprod`
bridges under `PowerSeries.WithPiTopology` and inverse specializations over fields `K⟦X⟧`.

## Main declarations

* `PowerSeries.qPochInf`: the infinite $q$-Pochhammer product $(a; q)_\infty \in R⟦X⟧$, together
  with shift, splitting, Euler reciprocity (`PowerSeries.qPochInf_neg_mul_odd`,
  `PowerSeries.euler_qPochInf_neg_eq_inv_odd`), Gauss's triangular product
  (`PowerSeries.qPochInf_odd_mul_ramanujanPsi`), and Euler's second $q$-exponential series
  (`PowerSeries.eulerQExpSeries`, `PowerSeries.qPochInf_eq_eulerQExpSeries`,
  `PowerSeries.hasSum_qPochInf_euler`).
* `PowerSeries.qBinomSeries`, `PowerSeries.qPochInf_mul_qBinomSeries`,
  `PowerSeries.qBinomSeries_eq_mul_invOfUnit`, `PowerSeries.qBinomSeries_eq_div`,
  `PowerSeries.tsum_qBinomSeries_eq_div`: the formal $q$-binomial theorem.
* `PowerSeries.formalPhi21`, `PowerSeries.heine_first_formalPhi21_of_mul`,
  `PowerSeries.heine_first_formalPhi21_zero_c`, `PowerSeries.heine_first_formalPhi21_div`:
  the formal basic hypergeometric series ${}_2\phi_1(a, b; c; q, z)$ and Heine's first
  transformation.
* `PowerSeries.falseThetaSeries`, `PowerSeries.pentagonalFalseTheta`,
  `PowerSeries.falseThetaSeries_eq_pentagonalFalseTheta`,
  `PowerSeries.coeff_two_falseThetaSeries_int`, `PowerSeries.coeff_five_falseThetaSeries_int`:
  Ramanujan's false theta evaluation $\sum_{n \ge 0} (-X)^n / (-X^2; X^2)_n =
  \sum_{n \ge 0} X^{n(3n+1)/2} (1 - X^{2n+1})$ over arbitrary commutative rings.

## Source correspondence

* G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Cambridge University Press,
  2004, Sections 1.3 and 1.4.
* G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1998, Chapter 2.
* G. E. Andrews and B. C. Berndt, *Ramanujan's Lost Notebook, Part I*, Springer, 2005, Chapter 9.

## References

* George E. Andrews, Mohamed El Bachraoui, *On a two-color partition series and its companions*,
  arXiv:2606.30208 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Private Algebraic and Finite-Cutoff Helpers -/

section Helpers

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_tri_pred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact two_mul_tri m

private lemma two_mul_pent_pos (n : ℕ) : 2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := by
  refine Nat.mul_div_cancel' ?_
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact ⟨k * (3 * (2 * k) + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩

private lemma two_mul_pent_neg (n : ℕ) : 2 * (n * (3 * n - 1) / 2) = n * (3 * n - 1) := by
  rcases n with _ | m
  · rfl
  · refine Nat.mul_div_cancel' ?_
    have hm : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
    rw [hm]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact ⟨(2 * k + 1) * (3 * k + 1), by ring⟩
    · exact ⟨(k + 1) * (6 * k + 5), by ring⟩

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {d : ℕ}
    (h : (X : R⟦X⟧) ^ (d + 1) ∣ f - g) : coeff d f = coeff d g := by
  have h0 := X_pow_dvd_iff.mp h d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

private lemma cc_prod_one_sub {R : Type*} [CommRing R] {f : ℕ → R⟦X⟧}
    (hf : ∀ i, constantCoeff (f i) = 0) (n : ℕ) :
    constantCoeff (∏ i ∈ Finset.range n, (1 - f i)) = 1 := by
  rw [map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp [hf i]

private lemma cc_qPochhammer {R : Type*} [CommRing R] {a : R⟦X⟧} (q : R⟦X⟧)
    (ha : constantCoeff a = 0) (n : ℕ) : constantCoeff (qPochhammer a q n) = 1 := by
  rw [qPochhammer_def]
  exact cc_prod_one_sub (fun i ↦ by rw [map_mul, ha, zero_mul]) n

private lemma invOfUnit_one_eq_of_mul_eq {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (ha : constantCoeff a = 1) (h : a * b = 1) : invOfUnit a 1 = b := by
  refine (isUnit_iff_constantCoeff.mpr (ha ▸ isUnit_one)).mul_left_cancel ?_
  rw [mul_invOfUnit _ 1 ha, h]

private lemma invOfUnit_one_one {R : Type*} [CommRing R] :
    invOfUnit (1 : R⟦X⟧) 1 = 1 :=
  invOfUnit_one_eq_of_mul_eq (by simp) (one_mul 1)

private lemma mul_invOfUnit_right {R : Type*} [CommRing R] {P B : R⟦X⟧}
    (hP : constantCoeff P = 1) : P * (B * invOfUnit P 1) = B := by
  rw [mul_left_comm, mul_invOfUnit _ 1 hP, mul_one]

private lemma map_invOfUnit_one {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a : R⟦X⟧} (ha : constantCoeff a = 1) :
    map φ (invOfUnit a 1) = invOfUnit (map φ a) 1 := by
  have hma : constantCoeff (map φ a) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      ha, map_one]
  refine (invOfUnit_one_eq_of_mul_eq hma ?_).symm
  rw [← map_mul, mul_invOfUnit _ 1 ha, map_one]

private lemma dvd_X_pow_of_cc_zero {R : Type*} [CommRing R] {z : R⟦X⟧}
    (hz : constantCoeff z = 0) {d k : ℕ} (hk : d + 1 ≤ k) :
    (X : R⟦X⟧) ^ (d + 1) ∣ z ^ k :=
  (pow_dvd_pow (X : R⟦X⟧) hk).trans (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hz) k)

private noncomputable def cutoffSeries {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1), f n)

private lemma coeff_cutoffSeries {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧) (d : ℕ) :
    coeff d (cutoffSeries f) = coeff d (∑ n ∈ Finset.range (d + 1), f n) := coeff_mk d _

private lemma hasSum_of_cutoff {R : Type*} [CommRing R] [TopologicalSpace R]
    (f : ℕ → R⟦X⟧) (B : ℕ → ℕ) (hB : ∀ d n, B d ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) :
    HasSum f (PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (B d), f n)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [coeff_mk, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun n hn ↦ X_pow_dvd_iff.mp
    (hB d n (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))) d (Nat.lt_succ_self d)

private lemma hasSum_cutoffSeries {R : Type*} [CommRing R] [TopologicalSpace R]
    (f : ℕ → R⟦X⟧) (hf : ∀ d n, d + 1 ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) :
    HasSum f (cutoffSeries f) := hasSum_of_cutoff f (· + 1) hf

private lemma coeff_cutoff_eq_of_dvd {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧) (B : ℕ → ℕ)
    (hB : ∀ d n, B d ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) {d N : ℕ} (hd : B d ≤ N) :
    coeff d (PowerSeries.mk fun k ↦ coeff k (∑ n ∈ Finset.range (B k), f n)) =
      coeff d (∑ n ∈ Finset.range N, f n) := by
  have hzero : coeff d (∑ n ∈ Finset.range N \ Finset.range (B d), f n) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hn
    exact X_pow_dvd_iff.mp (hB d n (by omega)) d (Nat.lt_succ_self d)
  rw [coeff_mk, ← Finset.sum_sdiff (Finset.range_mono hd), map_add, hzero, zero_add]

private lemma X_pow_dvd_cutoffSeries_sub {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧)
    (hf : ∀ d n, d + 1 ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) (d : ℕ) :
    (X : R⟦X⟧) ^ (d + 1) ∣ cutoffSeries f - ∑ n ∈ Finset.range (d + 1), f n := by
  rw [X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero]
  exact coeff_cutoff_eq_of_dvd f (· + 1) hf (by omega)

private lemma coeff_mul_cutoffSeries {R : Type*} [CommRing R] (A : R⟦X⟧) (f : ℕ → R⟦X⟧)
    (hf : ∀ d n, d + 1 ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) (d : ℕ) :
    coeff d (A * cutoffSeries f) = coeff d (A * ∑ n ∈ Finset.range (d + 1), f n) :=
  coeff_eq_of_X_pow_dvd_sub (by
    rw [← mul_sub]; exact dvd_mul_of_dvd_right (X_pow_dvd_cutoffSeries_sub f hf d) A)

private lemma X_pow_dvd_cutoffSeries_sub_one_of {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧)
    (hf : ∀ d n, d + 1 ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) (M : ℕ)
    (h0 : (X : R⟦X⟧) ^ M ∣ f 0 - 1) (hpos : ∀ r, 1 ≤ r → (X : R⟦X⟧) ^ M ∣ f r) :
    (X : R⟦X⟧) ^ M ∣ cutoffSeries f - 1 := by
  rw [X_pow_dvd_iff]; intro d hd
  have h1d := coeff_eq_of_X_pow_dvd_sub (X_pow_dvd_cutoffSeries_sub f hf d)
  rw [map_sub, h1d, Finset.sum_range_succ', map_add, map_sum,
    Finset.sum_eq_zero (fun r _ ↦ X_pow_dvd_iff.mp (hpos (r + 1) (by omega)) d hd),
    zero_add, ← map_sub]
  exact X_pow_dvd_iff.mp h0 d hd

private lemma cutoffSeries_double_sum_eq {R : Type*} [CommRing R] (A₁ A₂ B : R⟦X⟧)
    (f₁ f₂ : ℕ → R⟦X⟧)
    (hf₁ : ∀ d n, d + 1 ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f₁ n)
    (hf₂ : ∀ d m, d + 1 ≤ m → (X : R⟦X⟧) ^ (d + 1) ∣ f₂ m) (T : ℕ → ℕ → R⟦X⟧)
    (hT₁ : ∀ d n, (X : R⟦X⟧) ^ (d + 1) ∣ A₁ * f₁ n - B * ∑ m ∈ Finset.range (d + 1), T n m)
    (hT₂ : ∀ d m, (X : R⟦X⟧) ^ (d + 1) ∣ A₂ * f₂ m - B * ∑ n ∈ Finset.range (d + 1), T n m) :
    A₁ * cutoffSeries f₁ = A₂ * cutoffSeries f₂ := by
  ext d
  have hL : coeff d (A₁ * cutoffSeries f₁) =
      coeff d (B * ∑ n ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1), T n m) := by
    rw [coeff_mul_cutoffSeries A₁ f₁ hf₁ d, Finset.mul_sum, Finset.mul_sum]
    refine coeff_eq_of_X_pow_dvd_sub ?_; rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun n _ ↦ hT₁ d n
  have hR : coeff d (A₂ * cutoffSeries f₂) =
      coeff d (B * ∑ m ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1), T n m) := by
    rw [coeff_mul_cutoffSeries A₂ f₂ hf₂ d, Finset.mul_sum, Finset.mul_sum]
    refine coeff_eq_of_X_pow_dvd_sub ?_; rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun m _ ↦ hT₂ d m
  rw [hL, hR, Finset.sum_comm]

end Helpers

/-! ### Infinite $q$-Pochhammer Product and Classical Product Identities -/

section QPochInf

/-- The infinite $q$-Pochhammer product $(a; q)_\infty = \prod_{i = 0}^{\infty} (1 - a q^i)$ in
`R⟦X⟧`, defined via finite cutoffs over `Finset.range (n + 1)`. -/
noncomputable def qPochInf {R : Type*} [CommRing R] (a q : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ coeff n (∏ i ∈ Finset.range (n + 1), (1 - a * q ^ i))

/-- Explicit unfolding of `PowerSeries.qPochInf`. -/
lemma qPochInf_def {R : Type*} [CommRing R] (a q : R⟦X⟧) :
    qPochInf a q =
      PowerSeries.mk fun n ↦ coeff n (∏ i ∈ Finset.range (n + 1), (1 - a * q ^ i)) := by
  rfl

/-- Coefficient extraction for `PowerSeries.qPochInf`. -/
@[simp, grind =] lemma coeff_qPochInf {R : Type*} [CommRing R] (a q : R⟦X⟧) (n : ℕ) :
    coeff n (qPochInf a q) = coeff n (∏ i ∈ Finset.range (n + 1), (1 - a * q ^ i)) := by
  exact coeff_mk n _

/-- Constant coefficient of `PowerSeries.qPochInf`: `constantCoeff (qPochInf a q) = 1 - a(0)`. -/
@[simp, grind =] lemma constantCoeff_qPochInf {R : Type*} [CommRing R] (a q : R⟦X⟧) :
    constantCoeff (qPochInf a q) = 1 - constantCoeff a := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_qPochInf, Finset.range_one,
    Finset.prod_singleton, pow_zero, mul_one, map_sub, coeff_zero_one,
    coeff_zero_eq_constantCoeff_apply]

/-- Ring homomorphisms commute with `PowerSeries.qPochInf`. -/
lemma map_qPochInf {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a q : R⟦X⟧) :
    map φ (qPochInf a q) = qPochInf (map φ a) (map φ q) := by
  ext n; rw [coeff_map, coeff_qPochInf, ← coeff_map, coeff_qPochInf]
  congr 1; simp only [map_prod, map_sub, map_one, map_mul, map_pow]

/-- Under `PowerSeries.WithPiTopology`, $\prod_{n \ge 0} (1 - a q^n)$ converges to `qPochInf a q`
whenever `constantCoeff q = 0`. -/
theorem hasProd_qPochInf {R : Type*} [CommRing R] [TopologicalSpace R]
    (a : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    HasProd (fun n : ℕ ↦ 1 - a * q ^ n) (qPochInf a q) := by
  exact hasProd_one_sub_mul_pow a hq

/-- Over a Hausdorff coefficient ring, `qPochInf a q = ∏' n : ℕ, (1 - a * q ^ n)` whenever
`constantCoeff q = 0`. -/
theorem qPochInf_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    qPochInf a q = ∏' n : ℕ, (1 - a * q ^ n) :=
  (hasProd_qPochInf a hq).tprod_eq.symm

/-- Evaluation $(0; q)_\infty = 1$ in `R⟦X⟧`. -/
@[simp, grind =] lemma qPochInf_zero_left {R : Type*} [CommRing R] (q : R⟦X⟧) :
    qPochInf 0 q = 1 := by
  ext n; simp [coeff_qPochInf, coeff_one]

private lemma X_pow_dvd_qPochhammer_sub_qPochInf {R : Type*} [CommRing R] (a : R⟦X⟧)
    {q : R⟦X⟧} (hq : constantCoeff q = 0) {d m : ℕ} (hm : d + 1 ≤ m) :
    (X : R⟦X⟧) ^ (d + 1) ∣ qPochhammer a q m - qPochInf a q := by
  rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, sub_eq_zero, coeff_qPochInf, qPochhammer_def]
  exact coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (by omega))
    fun i hi ↦ by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi; rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_X_pow_of_cc_zero hq (by omega)) a)

/-- One-step shift recurrence $(a; q)_\infty = (1 - a) (a q; q)_\infty$ when
`constantCoeff q = 0`. -/
theorem qPochInf_eq_one_sub_mul {R : Type*} [CommRing R] (a : R⟦X⟧)
    {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    qPochInf a q = (1 - a) * qPochInf (a * q) q := by
  ext d
  have h1 := coeff_eq_of_X_pow_dvd_sub (X_pow_dvd_qPochhammer_sub_qPochInf a hq
    (show d + 1 ≤ d + 2 by omega))
  have h2 : coeff d ((1 - a) * qPochhammer (a * q) q (d + 1)) =
      coeff d ((1 - a) * qPochInf (a * q) q) :=
    coeff_eq_of_X_pow_dvd_sub (by
      have hdvd := X_pow_dvd_qPochhammer_sub_qPochInf (a * q) hq (le_refl (d + 1))
      simpa [mul_sub] using dvd_mul_of_dvd_right hdvd (1 - a))
  rw [← h1, ← h2, qPochhammer_succ_left]

/-- Finite-prefix factorization $(a; q)_\infty = (a; q)_m (a q^m; q)_\infty$ when
`constantCoeff q = 0`. -/
theorem qPochInf_eq_qPochhammer_mul {R : Type*} [CommRing R] (a : R⟦X⟧)
    {q : R⟦X⟧} (hq : constantCoeff q = 0) (m : ℕ) :
    qPochInf a q = qPochhammer a q m * qPochInf (a * q ^ m) q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, qPochhammer_succ_right, mul_assoc, qPochInf_eq_one_sub_mul (a * q ^ m) hq,
      mul_assoc a (q ^ m) q, ← pow_succ]

/-- Whenever `constantCoeff a = 0`, `qPochInf a q` is a unit in `R⟦X⟧`. -/
theorem isUnit_qPochInf {R : Type*} [CommRing R] {a q : R⟦X⟧} (ha : constantCoeff a = 0) :
    IsUnit (qPochInf a q) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_qPochInf, ha, sub_zero]; exact isUnit_one

/-- Difference-of-squares product identity $(-a; q)_\infty (a; q)_\infty = (a^2; q^2)_\infty$
when `constantCoeff q = 0`. -/
theorem qPochInf_neg_sq_eq {R : Type*} [CommRing R] (a : R⟦X⟧)
    {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    qPochInf (-a) q * qPochInf a q = qPochInf (a ^ 2) (q ^ 2) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hq2 : constantCoeff (q ^ 2) = 0 := by rw [map_pow, hq, zero_pow two_ne_zero]
  rw [qPochInf_eq_tprod (-a) hq, qPochInf_eq_tprod a hq, qPochInf_eq_tprod (a ^ 2) hq2,
    tprod_mul_tprod]
  · congr 1; funext i; rw [← pow_mul, mul_comm 2 i, pow_mul]; ring
  · exact fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_X_pow_of_cc_zero hq hi) (-a))⟩
  · exact fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_X_pow_of_cc_zero hq hi) a)⟩

/-- Parity splitting $(a; q)_\infty = (a; q^2)_\infty (a q; q^2)_\infty$ when
`constantCoeff q = 0`. -/
theorem qPochInf_split_two {R : Type*} [CommRing R] (a : R⟦X⟧)
    {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    qPochInf a q = qPochInf a (q ^ 2) * qPochInf (a * q) (q ^ 2) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hq2 : constantCoeff (q ^ 2) = 0 := by rw [map_pow, hq, zero_pow two_ne_zero]
  rw [qPochInf_eq_tprod a hq, qPochInf_eq_tprod a hq2, qPochInf_eq_tprod (a * q) hq2]
  have h := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 2)
    (g := fun i : ℕ ↦ 1 - a * q ^ i) fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_X_pow_of_cc_zero hq hi) a)⟩
  rw [Finset.prod_range_succ, Finset.prod_range_one] at h; rw [h]; congr 1
  · congr 1; funext n; rw [add_zero, pow_mul]
  · congr 1; funext n; rw [pow_add, pow_one, pow_mul]; ring

/-- Euler's pentagonal number theorem in `qPochInf` form:
`(X; X)_∞ = pentagonalSeries R`. -/
theorem qPochInf_X_X (R : Type*) [CommRing R] :
    qPochInf (X : R⟦X⟧) X = pentagonalSeries R := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  rw [qPochInf_eq_tprod (X : R⟦X⟧) constantCoeff_X, ← WithPiTopology.tprod_one_sub_X_pow R]
  congr 1; funext n; rw [← pow_succ']

/-- Dilated pentagonal product `(X^m; X^m)_∞ = expand m hm (pentagonalSeries R)` for `m ≠ 0`. -/
theorem qPochInf_X_pow_self {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    qPochInf ((X : R⟦X⟧) ^ m) (X ^ m) = expand m hm (pentagonalSeries R) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  rw [qPochInf_eq_tprod ((X : R⟦X⟧) ^ m) (by simp [hm]), expand_pentagonalSeries_eq_tprod hm]
  congr 1; funext n; rw [← pow_mul, ← pow_add, mul_add, mul_one, add_comm]

/-- Euler's distinct-odd partition identity $(-q; q)_\infty (q; q^2)_\infty = 1$ when
`constantCoeff q = 0`. -/
theorem qPochInf_neg_mul_odd {R : Type*} [CommRing R] {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    qPochInf (-q) q * qPochInf q (q ^ 2) = 1 := by
  have hu : IsUnit (qPochInf (q ^ 2) (q ^ 2)) :=
    isUnit_qPochInf (by rw [map_pow, hq, zero_pow two_ne_zero])
  refine hu.mul_right_cancel ?_
  rw [one_mul, mul_assoc]; nth_rw 2 [sq q]
  rw [← qPochInf_split_two q hq, qPochInf_neg_sq_eq q hq]

/-- Euler's identity $(-X; X)_\infty (X; X^2)_\infty = 1$ in `R⟦X⟧`. -/
theorem euler_qPochInf_neg_mul_odd (R : Type*) [CommRing R] :
    qPochInf (-X : R⟦X⟧) X * qPochInf X (X ^ 2) = 1 :=
  qPochInf_neg_mul_odd constantCoeff_X

/-- Euler's identity $(-X; X)_\infty = ((X; X^2)_\infty)^{-1}$ over a field `K`. -/
theorem euler_qPochInf_neg_eq_inv_odd (K : Type*) [Field K] :
    qPochInf (-X : K⟦X⟧) X = (qPochInf X (X ^ 2))⁻¹ :=
  (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr (euler_qPochInf_neg_mul_odd K)

/-- Gauss's triangular product identity:
`(X; X^2)_∞ * ramanujanPsi R = (X^2; X^2)_∞` in `R⟦X⟧`. -/
theorem qPochInf_odd_mul_ramanujanPsi (R : Type*) [CommRing R] :
    qPochInf (X : R⟦X⟧) (X ^ 2) * ramanujanPsi R = qPochInf (X ^ 2) (X ^ 2) := by
  refine (isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul_right_cancel ?_
  have hsplit : pentagonalSeries R =
      qPochInf (X : R⟦X⟧) (X ^ 2) * expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
    conv_lhs => rw [← qPochInf_X_X R]
    rw [qPochInf_split_two (X : R⟦X⟧) constantCoeff_X, ← sq,
      qPochInf_X_pow_self (NeZero.ne 2)]
  calc
    qPochInf (X : R⟦X⟧) (X ^ 2) * ramanujanPsi R *
        expand 2 (NeZero.ne 2) (pentagonalSeries R)
      = (qPochInf (X : R⟦X⟧) (X ^ 2) * expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
          ramanujanPsi R := by ring
    _ = pentagonalSeries R * ramanujanPsi R := by rw [← hsplit]
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := pentagonalSeries_mul_ramanujanPsi
    _ = qPochInf (X ^ 2) (X ^ 2) * expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
          rw [sq, qPochInf_X_pow_self (NeZero.ne 2)]

/-- Euler's second $q$-exponential series
$\sum_{n = 0}^{\infty} (-1)^n q^{\binom{n}{2}} z^n / (q; q)_n$ in `R⟦X⟧`, defined via finite
cutoffs over `Finset.range (d + 2)` so that it converges formally for arbitrary $z \in R⟦X⟧$
whenever `constantCoeff q = 0`. -/
noncomputable def eulerQExpSeries {R : Type*} [CommRing R] (z q : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 2),
    (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) * z ^ n * invOfUnit (qPochhammer q q n) 1)

/-- Explicit unfolding of `PowerSeries.eulerQExpSeries`. -/
lemma eulerQExpSeries_def {R : Type*} [CommRing R] (z q : R⟦X⟧) :
    eulerQExpSeries z q = PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 2),
      (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) * z ^ n * invOfUnit (qPochhammer q q n) 1) := by
  rfl

/-- Coefficient extraction for `PowerSeries.eulerQExpSeries`. -/
@[simp, grind =] lemma coeff_eulerQExpSeries {R : Type*} [CommRing R] (z q : R⟦X⟧) (d : ℕ) :
    coeff d (eulerQExpSeries z q) = coeff d (∑ n ∈ Finset.range (d + 2),
      (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) * z ^ n * invOfUnit (qPochhammer q q n) 1) := by
  exact coeff_mk d _

/-- Constant coefficient of `PowerSeries.eulerQExpSeries`: `1 - constantCoeff z`. -/
@[simp, grind =] lemma constantCoeff_eulerQExpSeries {R : Type*} [CommRing R] (z q : R⟦X⟧) :
    constantCoeff (eulerQExpSeries z q) = 1 - constantCoeff z := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_eulerQExpSeries,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp [coeff_zero_eq_constantCoeff_apply, invOfUnit_one_one]; ring

/-- Ring homomorphisms commute with `PowerSeries.eulerQExpSeries` when `constantCoeff q = 0`. -/
lemma map_eulerQExpSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (z : R⟦X⟧)
    {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    map φ (eulerQExpSeries z q) = eulerQExpSeries (map φ z) (map φ q) := by
  ext d; rw [coeff_map, coeff_eulerQExpSeries, ← coeff_map, coeff_eulerQExpSeries]
  congr 1; rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, map_pow,
    map_invOfUnit_one φ (cc_qPochhammer q hq n), map_qPochhammer]

private lemma hasSum_eulerQExpSeries_aux {R : Type*} [CommRing R] [TopologicalSpace R]
    (z : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    HasSum (fun n : ℕ ↦ (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) * z ^ n *
        invOfUnit (qPochhammer q q n) 1)
      (eulerQExpSeries z q) := by
  have hXq : (X : R⟦X⟧) ∣ q := X_dvd_iff.mpr hq
  refine hasSum_of_cutoff _ (· + 2) fun d n hn ↦ ?_
  have hge : d + 1 ≤ n * (n - 1) / 2 := by
    have := two_mul_tri_pred n
    have : (d + 2) * (d + 1) ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
    nlinarith
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    ((pow_dvd_pow (X : R⟦X⟧) hge).trans (pow_dvd_pow_of_dvd hXq _)) _) _) _

/-- Euler's second $q$-exponential identity in `R⟦X⟧`:
`(z; q)_∞ = eulerQExpSeries z q` for every `z : R⟦X⟧` whenever `constantCoeff q = 0`. -/
theorem qPochInf_eq_eulerQExpSeries {R : Type*} [CommRing R] (z : R⟦X⟧)
    {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    qPochInf z q = eulerQExpSeries z q := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have h1 := hasSum_euler_qExp_base (-z) hq
  rw [show (∏' n : ℕ, (1 + (-z) * q ^ n)) = qPochInf z q by
    rw [qPochInf_eq_tprod z hq]; congr 1; funext n; ring] at h1
  have h1' : HasSum (fun n : ℕ ↦ (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) * z ^ n *
      invOfUnit (qPochhammer q q n) 1) (qPochInf z q) :=
    h1.congr_fun fun n ↦ by
      rw [← qPochhammer_self_eq_prod_range, neg_eq_neg_one_mul z, mul_pow]; ring
  exact h1'.unique (hasSum_eulerQExpSeries_aux z hq)

/-- Under `PowerSeries.WithPiTopology`, Euler's $q$-exponential series converges to `qPochInf z q`
whenever `constantCoeff q = 0`. -/
theorem hasSum_qPochInf_euler {R : Type*} [CommRing R] [TopologicalSpace R]
    (z : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    HasSum (fun n : ℕ ↦ (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) * z ^ n *
        invOfUnit (qPochhammer q q n) 1)
      (qPochInf z q) := by
  rw [qPochInf_eq_eulerQExpSeries z hq]
  exact hasSum_eulerQExpSeries_aux z hq

end QPochInf

/-! ### Formal $q$-Binomial Theorem -/

section QBinomSeries

/-- The formal $q$-binomial series $\sum_{n = 0}^{\infty} \frac{(a; q)_n}{(q; q)_n} z^n \in R⟦X⟧$,
defined via finite cutoffs over `Finset.range (d + 1)`. -/
noncomputable def qBinomSeries {R : Type*} [CommRing R] (a q z : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1),
    qPochhammer a q n * invOfUnit (qPochhammer q q n) 1 * z ^ n)

/-- Explicit unfolding of `PowerSeries.qBinomSeries`. -/
lemma qBinomSeries_def {R : Type*} [CommRing R] (a q z : R⟦X⟧) :
    qBinomSeries a q z = PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1),
      qPochhammer a q n * invOfUnit (qPochhammer q q n) 1 * z ^ n) := by
  rfl

/-- Coefficient extraction for `PowerSeries.qBinomSeries`. -/
@[simp, grind =] lemma coeff_qBinomSeries {R : Type*} [CommRing R] (a q z : R⟦X⟧) (d : ℕ) :
    coeff d (qBinomSeries a q z) = coeff d (∑ n ∈ Finset.range (d + 1),
      qPochhammer a q n * invOfUnit (qPochhammer q q n) 1 * z ^ n) := by
  exact coeff_mk d _

/-- Constant coefficient of `PowerSeries.qBinomSeries`: always equal to `1`. -/
@[simp, grind =] lemma constantCoeff_qBinomSeries {R : Type*} [CommRing R] (a q z : R⟦X⟧) :
    constantCoeff (qBinomSeries a q z) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_qBinomSeries, Finset.range_one,
    Finset.sum_singleton]
  simp [invOfUnit_one_one]

/-- Ring homomorphisms commute with `PowerSeries.qBinomSeries` when `constantCoeff q = 0`. -/
lemma map_qBinomSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R⟦X⟧)
    {q : R⟦X⟧} (hq : constantCoeff q = 0) (z : R⟦X⟧) :
    map φ (qBinomSeries a q z) = qBinomSeries (map φ a) (map φ q) (map φ z) := by
  ext d; rw [coeff_map, coeff_qBinomSeries, ← coeff_map, coeff_qBinomSeries]
  congr 1; rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_mul, map_mul, map_qPochhammer, map_invOfUnit_one φ (cc_qPochhammer q hq n),
    map_qPochhammer, map_pow]

private lemma dvd_qBinomSeries_term {R : Type*} [CommRing R] (a q : R⟦X⟧) {z : R⟦X⟧}
    (hz : constantCoeff z = 0) (d n : ℕ) (hn : d + 1 ≤ n) :
    (X : R⟦X⟧) ^ (d + 1) ∣ qPochhammer a q n * invOfUnit (qPochhammer q q n) 1 * z ^ n :=
  dvd_mul_of_dvd_right (dvd_X_pow_of_cc_zero hz hn) _

/-- Under `PowerSeries.WithPiTopology`, the $q$-binomial series converges to `qBinomSeries a q z`
whenever `constantCoeff z = 0`. -/
theorem hasSum_qBinomSeries {R : Type*} [CommRing R] [TopologicalSpace R]
    (a q : R⟦X⟧) {z : R⟦X⟧} (hz : constantCoeff z = 0) :
    HasSum (fun n : ℕ ↦ qPochhammer a q n * invOfUnit (qPochhammer q q n) 1 * z ^ n)
      (qBinomSeries a q z) := by
  exact hasSum_cutoffSeries _ (dvd_qBinomSeries_term a q hz)

private lemma one_sub_mul_qBinomSeries {R : Type*} [CommRing R] (a : R⟦X⟧)
    {q z : R⟦X⟧} (hq : constantCoeff q = 0) (hz : constantCoeff z = 0) :
    (1 - z) * qBinomSeries a q z = (1 - a * z) * qBinomSeries a q (z * q) := by
  ext d
  have hzq : constantCoeff (z * q) = 0 := by rw [map_mul, hz, zero_mul]
  let c : ℕ → R⟦X⟧ := fun n ↦ qPochhammer a q n * invOfUnit (qPochhammer q q n) 1
  have hc0 : c 0 = 1 := by simp [c, invOfUnit_one_one]
  have hstep : ∀ k : ℕ, c (k + 1) - c k = c (k + 1) * q ^ (k + 1) - a * c k * q ^ k := by
    intro k
    have hinv : (1 - q ^ (k + 1)) * invOfUnit (qPochhammer q q (k + 1)) 1 =
        invOfUnit (qPochhammer q q k) 1 := by
      refine (isUnit_iff_constantCoeff.mpr (cc_qPochhammer q hq k ▸ isUnit_one)).mul_left_cancel
        ?_
      rw [mul_invOfUnit _ 1 (cc_qPochhammer q hq k), ← mul_assoc, pow_succ',
        ← qPochhammer_succ_right, mul_invOfUnit _ 1 (cc_qPochhammer q hq (k + 1))]
    have hrel : c (k + 1) * (1 - q ^ (k + 1)) = c k * (1 - a * q ^ k) := by
      calc
        c (k + 1) * (1 - q ^ (k + 1))
          = qPochhammer a q (k + 1) *
              ((1 - q ^ (k + 1)) * invOfUnit (qPochhammer q q (k + 1)) 1) := by
                dsimp only [c]; ring
        _ = (qPochhammer a q k * (1 - a * q ^ k)) * invOfUnit (qPochhammer q q k) 1 := by
              rw [hinv, qPochhammer_succ_right]
        _ = c k * (1 - a * q ^ k) := by dsimp only [c]; ring
    linear_combination hrel
  change coeff d ((1 - z) * cutoffSeries (fun n ↦ c n * z ^ n)) =
    coeff d ((1 - a * z) * cutoffSeries (fun n ↦ c n * (z * q) ^ n))
  rw [coeff_mul_cutoffSeries _ _ (dvd_qBinomSeries_term a q hz) d,
    coeff_mul_cutoffSeries _ _ (dvd_qBinomSeries_term a q hzq) d]
  refine coeff_eq_of_X_pow_dvd_sub ?_
  have hL : (1 - z) * (∑ n ∈ Finset.range (d + 1), c n * z ^ n) =
      1 + (∑ k ∈ Finset.range d, (c (k + 1) - c k) * z ^ (k + 1)) - c d * z ^ (d + 1) := by
    rw [sub_mul, one_mul]
    conv_lhs =>
      arg 1
      rw [Finset.sum_range_succ', hc0, pow_zero, mul_one]
    conv_lhs =>
      arg 2
      rw [Finset.mul_sum, Finset.sum_range_succ]
    have hsum : (∑ k ∈ Finset.range d, c (k + 1) * z ^ (k + 1)) -
        (∑ k ∈ Finset.range d, z * (c k * z ^ k)) =
        ∑ k ∈ Finset.range d, (c (k + 1) - c k) * z ^ (k + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ]; ring
    linear_combination hsum
  have hR : (1 - a * z) * (∑ n ∈ Finset.range (d + 1), c n * (z * q) ^ n) =
      1 + (∑ k ∈ Finset.range d, (c (k + 1) * q ^ (k + 1) - a * c k * q ^ k) * z ^ (k + 1)) -
        a * c d * q ^ d * z ^ (d + 1) := by
    rw [sub_mul, one_mul]
    conv_lhs =>
      arg 1
      rw [Finset.sum_range_succ', hc0, pow_zero, mul_one]
    conv_lhs =>
      arg 2
      rw [Finset.mul_sum, Finset.sum_range_succ]
    have hsum : (∑ k ∈ Finset.range d, c (k + 1) * (z * q) ^ (k + 1)) -
        (∑ k ∈ Finset.range d, a * z * (c k * (z * q) ^ k)) =
        ∑ k ∈ Finset.range d, (c (k + 1) * q ^ (k + 1) - a * c k * q ^ k) * z ^ (k + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, mul_pow, pow_succ z]; ring
    rw [mul_pow z q d]
    linear_combination hsum
  rw [hL, hR]
  simp_rw [hstep]
  rw [show 1 + (∑ k ∈ Finset.range d, (c (k + 1) * q ^ (k + 1) - a * c k * q ^ k) * z ^ (k + 1)) -
        c d * z ^ (d + 1) -
      (1 + (∑ k ∈ Finset.range d, (c (k + 1) * q ^ (k + 1) - a * c k * q ^ k) * z ^ (k + 1)) -
        a * c d * q ^ d * z ^ (d + 1)) =
      (a * c d * q ^ d - c d) * z ^ (d + 1) by ring]
  exact dvd_mul_of_dvd_right (dvd_X_pow_of_cc_zero hz (le_refl (d + 1))) _

private lemma qPochhammer_mul_qBinomSeries {R : Type*} [CommRing R] (a : R⟦X⟧)
    {q : R⟦X⟧} (hq : constantCoeff q = 0) (m : ℕ) {z : R⟦X⟧} (hz : constantCoeff z = 0) :
    qPochhammer z q m * qBinomSeries a q z =
      qPochhammer (a * z) q m * qBinomSeries a q (z * q ^ m) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    have hzq : constantCoeff (z * q) = 0 := by rw [map_mul, hz, zero_mul]
    calc
      qPochhammer z q (m + 1) * qBinomSeries a q z
        = qPochhammer (z * q) q m * ((1 - z) * qBinomSeries a q z) := by
            rw [qPochhammer_succ_left]; ring
      _ = (1 - a * z) * (qPochhammer (z * q) q m * qBinomSeries a q (z * q)) := by
            rw [one_sub_mul_qBinomSeries a hq hz]; ring
      _ = (1 - a * z) *
            (qPochhammer (a * (z * q)) q m * qBinomSeries a q (z * q * q ^ m)) := by
            rw [ih hzq]
      _ = qPochhammer (a * z) q (m + 1) * qBinomSeries a q (z * q ^ (m + 1)) := by
            rw [qPochhammer_succ_left (a * z) q m, mul_assoc a z q, mul_assoc z q (q ^ m),
              ← pow_succ', mul_assoc]

/-- **Formal $q$-binomial theorem** in denominator-free `R⟦X⟧` form:
`(z; q)_∞ * qBinomSeries a q z = (a * z; q)_∞` whenever `constantCoeff q = 0` and
`constantCoeff z = 0`. -/
theorem qPochInf_mul_qBinomSeries {R : Type*} [CommRing R] (a : R⟦X⟧)
    {q z : R⟦X⟧} (hq : constantCoeff q = 0) (hz : constantCoeff z = 0) :
    qPochInf z q * qBinomSeries a q z = qPochInf (a * z) q := by
  ext d
  have h1 : coeff d (qPochInf z q * qBinomSeries a q z) =
      coeff d (qPochhammer z q (d + 1) * qBinomSeries a q z) :=
    (coeff_eq_of_X_pow_dvd_sub (by
      rw [← sub_mul]
      exact dvd_mul_of_dvd_left
        (X_pow_dvd_qPochhammer_sub_qPochInf z hq (le_refl (d + 1))) _)).symm
  have h2 := qPochhammer_mul_qBinomSeries a hq (d + 1) hz
  have hzqd : constantCoeff (z * q ^ (d + 1)) = 0 := by rw [map_mul, hz, zero_mul]
  have htail : (X : R⟦X⟧) ^ (d + 1) ∣ qBinomSeries a q (z * q ^ (d + 1)) - 1 := by
    change (X : R⟦X⟧) ^ (d + 1) ∣
      cutoffSeries (fun n ↦
        qPochhammer a q n * invOfUnit (qPochhammer q q n) 1 * (z * q ^ (d + 1)) ^ n) - 1
    refine X_pow_dvd_cutoffSeries_sub_one_of _ (dvd_qBinomSeries_term a q hzqd) (d + 1) ?_ ?_
    · rw [qPochhammer_zero, qPochhammer_zero, invOfUnit_one_one, pow_zero, one_mul, mul_one,
        sub_self]
      exact dvd_zero _
    · intro r hr
      have hdvd1 : (X : R⟦X⟧) ^ (d + 1) ∣ z * q ^ (d + 1) :=
        dvd_mul_of_dvd_right (dvd_X_pow_of_cc_zero hq (le_refl (d + 1))) z
      exact dvd_mul_of_dvd_right (dvd_pow hdvd1 (by omega)) _
  have h3 : coeff d (qPochhammer (a * z) q (d + 1) * qBinomSeries a q (z * q ^ (d + 1))) =
      coeff d (qPochhammer (a * z) q (d + 1)) :=
    coeff_eq_of_X_pow_dvd_sub (by
      rw [← mul_sub_one]; exact dvd_mul_of_dvd_right htail (qPochhammer (a * z) q (d + 1)))
  have h4 : coeff d (qPochhammer (a * z) q (d + 1)) = coeff d (qPochInf (a * z) q) :=
    coeff_eq_of_X_pow_dvd_sub (X_pow_dvd_qPochhammer_sub_qPochInf (a * z) hq (le_refl (d + 1)))
  rw [h1, h2, h3, h4]

/-- **Formal $q$-binomial theorem** solved for `qBinomSeries a q z` using `invOfUnit` in
`R⟦X⟧`. -/
theorem qBinomSeries_eq_mul_invOfUnit {R : Type*} [CommRing R] (a : R⟦X⟧)
    {q z : R⟦X⟧} (hq : constantCoeff q = 0) (hz : constantCoeff z = 0) :
    qBinomSeries a q z = qPochInf (a * z) q * invOfUnit (qPochInf z q) 1 := by
  have hcc : constantCoeff (qPochInf z q) = 1 := by rw [constantCoeff_qPochInf, hz, sub_zero]
  refine (isUnit_qPochInf (q := q) hz).mul_left_cancel ?_
  rw [qPochInf_mul_qBinomSeries a hq hz, mul_invOfUnit_right hcc]

/-- **Formal $q$-binomial theorem** over a field `K` using `PowerSeries` inversion `⁻¹`. -/
theorem qBinomSeries_eq_div {K : Type*} [Field K] (a : K⟦X⟧)
    {q z : K⟦X⟧} (hq : constantCoeff q = 0) (hz : constantCoeff z = 0) :
    qBinomSeries a q z = qPochInf (a * z) q * (qPochInf z q)⁻¹ := by
  have hcc : constantCoeff (qPochInf z q) = 1 := by rw [constantCoeff_qPochInf, hz, sub_zero]
  rw [qBinomSeries_eq_mul_invOfUnit a hq hz, invOfUnit_eq' _ 1 hcc]

/-- Over a Hausdorff field `K`, the `tsum` form of the $q$-binomial series equals
`(a * z; q)_∞ * ((z; q)_∞)⁻¹`. -/
theorem tsum_qBinomSeries_eq_div {K : Type*} [Field K] [TopologicalSpace K] [T2Space K]
    (a : K⟦X⟧) {q z : K⟦X⟧} (hq : constantCoeff q = 0) (hz : constantCoeff z = 0) :
    (∑' n : ℕ, qPochhammer a q n * (qPochhammer q q n)⁻¹ * z ^ n) =
      qPochInf (a * z) q * (qPochInf z q)⁻¹ := by
  have hs : HasSum (fun n : ℕ ↦ qPochhammer a q n * (qPochhammer q q n)⁻¹ * z ^ n)
      (qBinomSeries a q z) :=
    (hasSum_qBinomSeries a q hz).congr_fun fun n ↦ by
      rw [invOfUnit_eq' _ 1 (cc_qPochhammer q hq n)]
  rw [hs.tsum_eq, qBinomSeries_eq_div a hq hz]

end QBinomSeries

/-! ### Formal ${}_2\phi_1$ Series and Heine's First Transformation -/

section HeineTransform

/-- The formal basic hypergeometric series
${}_2\phi_1(a, b; c; q, z) = \sum_{n \ge 0} \frac{(a; q)_n (b; q)_n}{(q; q)_n (c; q)_n} z^n$
in `R⟦X⟧`, defined via finite cutoffs over `Finset.range (d + 1)`. -/
noncomputable def formalPhi21 {R : Type*} [CommRing R] (a b c q z : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1),
    qPochhammer a q n * qPochhammer b q n *
      invOfUnit (qPochhammer q q n) 1 * invOfUnit (qPochhammer c q n) 1 * z ^ n)

/-- Explicit unfolding of `PowerSeries.formalPhi21`. -/
lemma formalPhi21_def {R : Type*} [CommRing R] (a b c q z : R⟦X⟧) :
    formalPhi21 a b c q z = PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1),
      qPochhammer a q n * qPochhammer b q n *
        invOfUnit (qPochhammer q q n) 1 * invOfUnit (qPochhammer c q n) 1 * z ^ n) := by
  rfl

/-- Coefficient extraction for `PowerSeries.formalPhi21`. -/
@[simp, grind =] lemma coeff_formalPhi21 {R : Type*} [CommRing R]
    (a b c q z : R⟦X⟧) (d : ℕ) :
    coeff d (formalPhi21 a b c q z) = coeff d (∑ n ∈ Finset.range (d + 1),
      qPochhammer a q n * qPochhammer b q n *
        invOfUnit (qPochhammer q q n) 1 * invOfUnit (qPochhammer c q n) 1 * z ^ n) := by
  exact coeff_mk d _

/-- Constant coefficient of `PowerSeries.formalPhi21`: always equal to `1`. -/
@[simp, grind =] lemma constantCoeff_formalPhi21 {R : Type*} [CommRing R] (a b c q z : R⟦X⟧) :
    constantCoeff (formalPhi21 a b c q z) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalPhi21, Finset.range_one,
    Finset.sum_singleton]
  simp [invOfUnit_one_one]

/-- Ring homomorphisms commute with `PowerSeries.formalPhi21` when `constantCoeff q = 0` and
`constantCoeff c = 0`. -/
lemma map_formalPhi21 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : R⟦X⟧)
    {c q : R⟦X⟧} (hc : constantCoeff c = 0) (hq : constantCoeff q = 0) (z : R⟦X⟧) :
    map φ (formalPhi21 a b c q z) =
      formalPhi21 (map φ a) (map φ b) (map φ c) (map φ q) (map φ z) := by
  ext d; rw [coeff_map, coeff_formalPhi21, ← coeff_map, coeff_formalPhi21]
  congr 1; rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_mul, map_mul, map_mul, map_mul, map_qPochhammer, map_qPochhammer,
    map_invOfUnit_one φ (cc_qPochhammer q hq n), map_invOfUnit_one φ (cc_qPochhammer q hc n),
    map_qPochhammer, map_qPochhammer, map_pow]

private lemma dvd_formalPhi21_term {R : Type*} [CommRing R] (a b c q : R⟦X⟧) {z : R⟦X⟧}
    (hz : constantCoeff z = 0) (d n : ℕ) (hn : d + 1 ≤ n) :
    (X : R⟦X⟧) ^ (d + 1) ∣
      qPochhammer a q n * qPochhammer b q n *
        invOfUnit (qPochhammer q q n) 1 * invOfUnit (qPochhammer c q n) 1 * z ^ n :=
  dvd_mul_of_dvd_right (dvd_X_pow_of_cc_zero hz hn) _

/-- Under `PowerSeries.WithPiTopology`, the ${}_2\phi_1$ series converges to
`formalPhi21 a b c q z` whenever `constantCoeff z = 0`. -/
theorem hasSum_formalPhi21 {R : Type*} [CommRing R] [TopologicalSpace R]
    (a b c q : R⟦X⟧) {z : R⟦X⟧} (hz : constantCoeff z = 0) :
    HasSum (fun n : ℕ ↦ qPochhammer a q n * qPochhammer b q n *
        invOfUnit (qPochhammer q q n) 1 * invOfUnit (qPochhammer c q n) 1 * z ^ n)
      (formalPhi21 a b c q z) := by
  exact hasSum_cutoffSeries _ (dvd_formalPhi21_term a b c q hz)

private lemma qPochInf_mul_qPochhammer_mul_invOfUnit {R : Type*} [CommRing R]
    (w : R⟦X⟧) {y q : R⟦X⟧} (hq : constantCoeff q = 0) (hy : constantCoeff y = 0) (n : ℕ) :
    qPochInf (w * y) q * qPochhammer y q n * invOfUnit (qPochhammer (w * y) q n) 1 =
      qPochInf y q * qBinomSeries w q (y * q ^ n) := by
  have hwy : constantCoeff (w * y) = 0 := by rw [map_mul, hy, mul_zero]
  have hyqn : constantCoeff (y * q ^ n) = 0 := by rw [map_mul, hy, zero_mul]
  have hcancel : qPochInf (w * y) q * invOfUnit (qPochhammer (w * y) q n) 1 =
      qPochInf (w * (y * q ^ n)) q := by
    rw [qPochInf_eq_qPochhammer_mul (w * y) hq n, mul_assoc,
      mul_invOfUnit_right (cc_qPochhammer q hwy n), mul_assoc w y (q ^ n)]
  calc
    qPochInf (w * y) q * qPochhammer y q n * invOfUnit (qPochhammer (w * y) q n) 1
      = qPochhammer y q n * (qPochInf (w * y) q * invOfUnit (qPochhammer (w * y) q n) 1) := by
          ring
    _ = qPochhammer y q n * (qPochInf (y * q ^ n) q * qBinomSeries w q (y * q ^ n)) := by
          rw [hcancel, ← qPochInf_mul_qBinomSeries w hq hyqn]
    _ = qPochInf y q * qBinomSeries w q (y * q ^ n) := by
          rw [← mul_assoc, ← qPochInf_eq_qPochhammer_mul y hq n]

/-- **Heine's first transformation** in denominator-free `R⟦X⟧` form: whenever $c = u b$,
`constantCoeff q = 0`, `constantCoeff b = 0`, and `constantCoeff z = 0`,
$(c; q)_\infty (z; q)_\infty \, {}_2\phi_1(a, b; c; q, z) =
(b; q)_\infty (a z; q)_\infty \, {}_2\phi_1(u, z; a z; q, b)$. -/
theorem heine_first_formalPhi21_of_mul {R : Type*} [CommRing R] (a u : R⟦X⟧)
    {b c q z : R⟦X⟧} (hc_eq : c = u * b) (hq : constantCoeff q = 0)
    (hb : constantCoeff b = 0) (hz : constantCoeff z = 0) :
    qPochInf c q * qPochInf z q * formalPhi21 a b c q z =
      qPochInf b q * qPochInf (a * z) q * formalPhi21 u z (a * z) q b := by
  subst hc_eq
  let T : ℕ → ℕ → R⟦X⟧ := fun n m ↦
    qPochhammer a q n * invOfUnit (qPochhammer q q n) 1 *
      (qPochhammer u q m * invOfUnit (qPochhammer q q m) 1) * z ^ n * b ^ m * q ^ (n * m)
  refine cutoffSeries_double_sum_eq
    (qPochInf (u * b) q * qPochInf z q) (qPochInf b q * qPochInf (a * z) q)
    (qPochInf b q * qPochInf z q) _ _
    (dvd_formalPhi21_term a b (u * b) q hz)
    (dvd_formalPhi21_term u z (a * z) q hb) T
    (fun d n ↦ ?_) (fun d m ↦ ?_)
  · have hbqn : constantCoeff (b * q ^ n) = 0 := by rw [map_mul, hb, zero_mul]
    have hid : qPochInf (u * b) q * qPochInf z q *
          (qPochhammer a q n * qPochhammer b q n *
            invOfUnit (qPochhammer q q n) 1 * invOfUnit (qPochhammer (u * b) q n) 1 * z ^ n) =
        qPochInf b q * qPochInf z q *
          (qPochhammer a q n * invOfUnit (qPochhammer q q n) 1 * z ^ n) *
          qBinomSeries u q (b * q ^ n) := by
      calc
        qPochInf (u * b) q * qPochInf z q *
            (qPochhammer a q n * qPochhammer b q n *
              invOfUnit (qPochhammer q q n) 1 * invOfUnit (qPochhammer (u * b) q n) 1 * z ^ n)
          = (qPochInf (u * b) q * qPochhammer b q n * invOfUnit (qPochhammer (u * b) q n) 1) *
              (qPochInf z q * (qPochhammer a q n * invOfUnit (qPochhammer q q n) 1 * z ^ n)) := by
                ring
        _ = (qPochInf b q * qBinomSeries u q (b * q ^ n)) *
              (qPochInf z q * (qPochhammer a q n * invOfUnit (qPochhammer q q n) 1 * z ^ n)) := by
                rw [qPochInf_mul_qPochhammer_mul_invOfUnit u hq hb n]
        _ = _ := by ring
    have hsum : qPochInf b q * qPochInf z q * (∑ m ∈ Finset.range (d + 1), T n m) =
        qPochInf b q * qPochInf z q *
          (qPochhammer a q n * invOfUnit (qPochhammer q q n) 1 * z ^ n) *
          ∑ m ∈ Finset.range (d + 1),
            qPochhammer u q m * invOfUnit (qPochhammer q q m) 1 * (b * q ^ n) ^ m := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [T]; rw [mul_pow, ← pow_mul]; ring
    rw [hid, hsum, ← mul_sub]
    exact dvd_mul_of_dvd_right
      (X_pow_dvd_cutoffSeries_sub _ (dvd_qBinomSeries_term u q hbqn) d) _
  · have hzqm : constantCoeff (z * q ^ m) = 0 := by rw [map_mul, hz, zero_mul]
    have hid : qPochInf b q * qPochInf (a * z) q *
          (qPochhammer u q m * qPochhammer z q m *
            invOfUnit (qPochhammer q q m) 1 * invOfUnit (qPochhammer (a * z) q m) 1 * b ^ m) =
        qPochInf b q * qPochInf z q *
          (qPochhammer u q m * invOfUnit (qPochhammer q q m) 1 * b ^ m) *
          qBinomSeries a q (z * q ^ m) := by
      calc
        qPochInf b q * qPochInf (a * z) q *
            (qPochhammer u q m * qPochhammer z q m *
              invOfUnit (qPochhammer q q m) 1 * invOfUnit (qPochhammer (a * z) q m) 1 * b ^ m)
          = (qPochInf (a * z) q * qPochhammer z q m * invOfUnit (qPochhammer (a * z) q m) 1) *
              (qPochInf b q * (qPochhammer u q m * invOfUnit (qPochhammer q q m) 1 * b ^ m)) := by
                ring
        _ = (qPochInf z q * qBinomSeries a q (z * q ^ m)) *
              (qPochInf b q * (qPochhammer u q m * invOfUnit (qPochhammer q q m) 1 * b ^ m)) := by
                rw [qPochInf_mul_qPochhammer_mul_invOfUnit a hq hz m]
        _ = _ := by ring
    have hsum : qPochInf b q * qPochInf z q * (∑ n ∈ Finset.range (d + 1), T n m) =
        qPochInf b q * qPochInf z q *
          (qPochhammer u q m * invOfUnit (qPochhammer q q m) 1 * b ^ m) *
          ∑ n ∈ Finset.range (d + 1),
            qPochhammer a q n * invOfUnit (qPochhammer q q n) 1 * (z * q ^ m) ^ n := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [T]; rw [mul_pow, ← pow_mul, Nat.mul_comm m n]; ring
    rw [hid, hsum, ← mul_sub]
    exact dvd_mul_of_dvd_right
      (X_pow_dvd_cutoffSeries_sub _ (dvd_qBinomSeries_term a q hzqm) d) _

/-- Specialization of Heine's first transformation at $c = 0$ ($u = 0$):
`(z; q)_∞ * formalPhi21 a b 0 q z = (b; q)_∞ * (a * z; q)_∞ * formalPhi21 0 z (a * z) q b`. -/
theorem heine_first_formalPhi21_zero_c {R : Type*} [CommRing R] (a : R⟦X⟧)
    {b q z : R⟦X⟧} (hq : constantCoeff q = 0) (hb : constantCoeff b = 0)
    (hz : constantCoeff z = 0) :
    qPochInf z q * formalPhi21 a b 0 q z =
      qPochInf b q * qPochInf (a * z) q * formalPhi21 0 z (a * z) q b := by
  simpa using heine_first_formalPhi21_of_mul a 0 (zero_mul b).symm hq hb hz

/-- **Heine's first transformation** over a field `K` using `PowerSeries` inversion `⁻¹`. -/
theorem heine_first_formalPhi21_div {K : Type*} [Field K] (a u : K⟦X⟧)
    {b c q z : K⟦X⟧} (hc_eq : c = u * b) (hq : constantCoeff q = 0)
    (hb : constantCoeff b = 0) (hz : constantCoeff z = 0) :
    formalPhi21 a b c q z =
      qPochInf b q * qPochInf (a * z) q * formalPhi21 u z (a * z) q b *
        (qPochInf c q * qPochInf z q)⁻¹ := by
  have hc : constantCoeff c = 0 := by rw [hc_eq, map_mul, hb, mul_zero]
  have hcc : constantCoeff (qPochInf c q * qPochInf z q) ≠ 0 := by
    rw [map_mul, constantCoeff_qPochInf, constantCoeff_qPochInf, hc, hz, sub_zero, mul_one]
    exact one_ne_zero
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hcc, mul_comm]
  exact heine_first_formalPhi21_of_mul a u hc_eq hq hb hz

end HeineTransform

/-! ### Ramanujan's False Theta Series and Pentagonal Evaluation -/

section FalseTheta

/-- Ramanujan's false theta hypergeometric series
$\sum_{n = 0}^{\infty} \frac{(-X)^n}{(-X^2; X^2)_n} \in R⟦X⟧$, defined via finite cutoffs over
`Finset.range (d + 1)`. -/
noncomputable def falseThetaSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1),
    (-X : R⟦X⟧) ^ n * invOfUnit (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n) 1)

/-- Explicit unfolding of `PowerSeries.falseThetaSeries`. -/
lemma falseThetaSeries_def (R : Type*) [CommRing R] :
    falseThetaSeries R = PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1),
      (-X : R⟦X⟧) ^ n * invOfUnit (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n) 1) := by
  rfl

/-- Coefficient extraction for `PowerSeries.falseThetaSeries`. -/
@[simp, grind =] lemma coeff_falseThetaSeries (R : Type*) [CommRing R] (d : ℕ) :
    coeff d (falseThetaSeries R) = coeff d (∑ n ∈ Finset.range (d + 1),
      (-X : R⟦X⟧) ^ n * invOfUnit (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n) 1) := by
  exact coeff_mk d _

/-- Constant coefficient of `PowerSeries.falseThetaSeries`: equal to `1`. -/
@[simp, grind =] lemma constantCoeff_falseThetaSeries (R : Type*) [CommRing R] :
    constantCoeff (falseThetaSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_falseThetaSeries, Finset.range_one,
    Finset.sum_singleton]
  simp [invOfUnit_one_one]

/-- Ring homomorphisms commute with `PowerSeries.falseThetaSeries`. -/
lemma map_falseThetaSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (falseThetaSeries R) = falseThetaSeries S := by
  ext d; rw [coeff_map, coeff_falseThetaSeries, ← coeff_map, coeff_falseThetaSeries]
  congr 1; rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hcc : constantCoeff (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n) = 1 :=
    cc_qPochhammer (X ^ 2) (by simp) n
  rw [map_mul, map_pow, map_neg, map_X, map_invOfUnit_one φ hcc,
    map_qPochhammer, map_neg, map_pow, map_X]

/-- Under `PowerSeries.WithPiTopology`, $\sum_{n \ge 0} (-X)^n / (-X^2; X^2)_n$ converges to
`falseThetaSeries R`. -/
theorem hasSum_falseThetaSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (-X : R⟦X⟧) ^ n * invOfUnit (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n) 1)
      (falseThetaSeries R) := by
  exact hasSum_cutoffSeries _ fun d n hn ↦
    dvd_mul_of_dvd_left (dvd_X_pow_of_cc_zero (by simp) hn) _

/-- The pentagonal false theta series
$\sum_{n = 0}^{\infty} X^{n(3n+1)/2} (1 - X^{2n+1}) \in R⟦X⟧$, defined via finite cutoffs over
`Finset.range (d + 1)`. -/
noncomputable def pentagonalFalseTheta (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1),
    (X : R⟦X⟧) ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1)))

/-- Explicit unfolding of `PowerSeries.pentagonalFalseTheta`. -/
lemma pentagonalFalseTheta_def (R : Type*) [CommRing R] :
    pentagonalFalseTheta R = PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1),
      (X : R⟦X⟧) ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1))) := by
  rfl

/-- Coefficient extraction for `PowerSeries.pentagonalFalseTheta`. -/
@[simp, grind =] lemma coeff_pentagonalFalseTheta (R : Type*) [CommRing R] (d : ℕ) :
    coeff d (pentagonalFalseTheta R) = coeff d (∑ n ∈ Finset.range (d + 1),
      (X : R⟦X⟧) ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1))) := by
  exact coeff_mk d _

/-- Constant coefficient of `PowerSeries.pentagonalFalseTheta`: equal to `1`. -/
@[simp, grind =] lemma constantCoeff_pentagonalFalseTheta (R : Type*) [CommRing R] :
    constantCoeff (pentagonalFalseTheta R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pentagonalFalseTheta, Finset.range_one,
    Finset.sum_singleton]
  simp

/-- Ring homomorphisms commute with `PowerSeries.pentagonalFalseTheta`. -/
lemma map_pentagonalFalseTheta {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalFalseTheta R) = pentagonalFalseTheta S := by
  ext d; rw [coeff_map, coeff_pentagonalFalseTheta, ← coeff_map, coeff_pentagonalFalseTheta]
  congr 1; simp only [map_sum, map_mul, map_pow, map_X, map_sub, map_one]

private lemma le_pent_pos (n : ℕ) : n ≤ n * (3 * n + 1) / 2 := by
  have := two_mul_pent_pos n
  rcases n with _ | m
  · simp
  · nlinarith

/-- Under `PowerSeries.WithPiTopology`, $\sum_{n \ge 0} X^{n(3n+1)/2} (1 - X^{2n+1})$ converges
to `pentagonalFalseTheta R`. -/
theorem hasSum_pentagonalFalseTheta (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1)))
      (pentagonalFalseTheta R) := by
  exact hasSum_cutoffSeries _ fun _ n hn ↦
    dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (hn.trans (le_pent_pos n))) _

private lemma sum_qBinom_sq_mul_pow {R : Type*} [CommRing R] (q : R) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), qBinom (q ^ 2) M j * q ^ j = qPochhammer (-q) q M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [qPochhammer_succ_right, neg_mul, sub_neg_eq_add, ← pow_succ', ← ih]
    rw [Finset.sum_range_succ']
    simp_rw [qBinom_succ_succ', qBinom_zero_right, pow_zero, mul_one, add_mul]
    rw [Finset.sum_add_distrib]
    have hfirst : (1 : R) + (∑ x ∈ Finset.range (M + 1), qBinom (q ^ 2) M (x + 1) * q ^ (x + 1)) =
        ∑ j ∈ Finset.range (M + 1), qBinom (q ^ 2) M j * q ^ j := by
      rw [Finset.sum_range_succ (fun x ↦ qBinom (q ^ 2) M (x + 1) * q ^ (x + 1)) M,
        qBinom_eq_zero_of_lt _ (Nat.lt_succ_self M), zero_mul, add_zero]
      symm
      rw [Finset.sum_range_succ' (fun j ↦ qBinom (q ^ 2) M j * q ^ j) M,
        qBinom_zero_right, pow_zero, mul_one, add_comm]
    have hsecond : (∑ x ∈ Finset.range (M + 1),
          (q ^ 2) ^ (M - x) * qBinom (q ^ 2) M x * q ^ (x + 1)) =
        (∑ j ∈ Finset.range (M + 1), qBinom (q ^ 2) M j * q ^ j) * q ^ (M + 1) := by
      let g : ℕ → R := fun i ↦ (q ^ 2) ^ i * qBinom (q ^ 2) M (M - i) * q ^ (M - i + 1)
      have heq1 : (∑ x ∈ Finset.range (M + 1),
            (q ^ 2) ^ (M - x) * qBinom (q ^ 2) M x * q ^ (x + 1)) =
          ∑ x ∈ Finset.range (M + 1), g (M - x) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxle : x ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        dsimp only [g]; rw [Nat.sub_sub_self hxle]
      have hrefl : ∑ x ∈ Finset.range (M + 1), g (M - x) = ∑ i ∈ Finset.range (M + 1), g i := by
        simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect g (M + 1)
      rw [heq1, hrefl, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hile : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      dsimp only [g]
      rw [qBinom_sub_self (q ^ 2) hile, ← pow_mul, mul_right_comm, ← pow_add,
        show 2 * i + (M - i + 1) = i + (M + 1) by omega, pow_add]
      ring
    linear_combination hfirst + hsecond

private noncomputable def falseThetaAux (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  cutoffSeries fun m ↦
    (-1 : R⟦X⟧) ^ (k + m) * X ^ (k * (k + m) + k * (k - 1) / 2) * qPochhammer (-X ^ k) X m

private lemma dvd_falseThetaAux_term {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (d m : ℕ) (hm : d ≤ m) :
    (X : R⟦X⟧) ^ (d + 1) ∣
      (-1 : R⟦X⟧) ^ (k + m) * X ^ (k * (k + m) + k * (k - 1) / 2) * qPochhammer (-X ^ k) X m := by
  have hexp : d + 1 ≤ k * (k + m) + k * (k - 1) / 2 := by
    have : 1 * (k + m) ≤ k * (k + m) := Nat.mul_le_mul_right (k + m) hk
    omega
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) hexp) _) _

private lemma X_pow_dvd_falseThetaAux {R : Type*} [CommRing R] (d : ℕ) :
    (X : R⟦X⟧) ^ (d + 1) ∣ falseThetaAux R (d + 1) := by
  rw [X_pow_dvd_iff]; intro e he
  rw [falseThetaAux, coeff_cutoffSeries, map_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hexp : d + 1 ≤ (d + 1) * (d + 1 + m) + (d + 1) * d / 2 :=
    Nat.le_add_right_of_le (Nat.le_mul_of_pos_right (d + 1) (by omega))
  exact X_pow_dvd_iff.mp
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) hexp) _) _) e he

private lemma falseThetaSeries_eq_one_add_aux (R : Type*) [CommRing R] :
    falseThetaSeries R = 1 + falseThetaAux R 1 := by
  ext d
  set q2 : R⟦X⟧ := X ^ 2
  have hq2 : constantCoeff q2 = 0 := by simp [q2]
  have hnq2 : constantCoeff (-q2) = 0 := by simp [q2]
  have hinv : ∀ i : ℕ, invOfUnit (qPochhammer (-q2) q2 (i + 1)) 1 =
      qBinomSeries (q2 ^ (i + 1)) q2 (-q2) := by
    intro i
    refine (isUnit_qPochInf (q := q2) hnq2).mul_left_cancel ?_
    rw [qPochInf_mul_qBinomSeries _ hq2 hnq2, mul_comm (q2 ^ (i + 1)) (-q2)]
    nth_rw 1 [qPochInf_eq_qPochhammer_mul (-q2) hq2 (i + 1)]
    rw [mul_assoc, mul_invOfUnit_right (cc_qPochhammer q2 hnq2 (i + 1))]
  have hterm : ∀ i j : ℕ,
      qPochhammer (q2 ^ (i + 1)) q2 j * invOfUnit (qPochhammer q2 q2 j) 1 =
        qBinom q2 (i + j) j := by
    intro i j
    have hadd := qPochhammer_add q2 q2 i j
    rw [← pow_succ'] at hadd
    have hbin := qBinom_mul_qPochhammer_mul_qPochhammer q2 (Nat.le_add_left j i)
    rw [Nat.add_sub_cancel] at hbin
    have h1 : qPochhammer (q2 ^ (i + 1)) q2 j = qBinom q2 (i + j) j * qPochhammer q2 q2 j := by
      have hu : IsUnit (qPochhammer q2 q2 i) :=
        isUnit_iff_constantCoeff.mpr (cc_qPochhammer q2 hq2 i ▸ isUnit_one)
      refine hu.mul_right_cancel ?_
      rw [mul_comm (qPochhammer _ _ j) (qPochhammer q2 q2 i), ← hadd, hbin]
    rw [h1, mul_assoc, mul_invOfUnit _ 1 (cc_qPochhammer q2 hq2 j), mul_one]
  rw [coeff_falseThetaSeries, Finset.sum_range_succ']
  simp only [pow_zero, qPochhammer_zero, invOfUnit_one_one, mul_one]
  rw [add_comm _ (1 : R⟦X⟧), map_add, map_add]
  congr 1
  have htrunc : coeff d (∑ i ∈ Finset.range d,
        (-X : R⟦X⟧) ^ (i + 1) * invOfUnit (qPochhammer (-q2) q2 (i + 1)) 1) =
      coeff d (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range (d + 1),
        (-1 : R⟦X⟧) ^ (i + j + 1) * X ^ (i + j + 1) * (qBinom q2 (i + j) j * X ^ j)) := by
    refine coeff_eq_of_X_pow_dvd_sub ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [hinv i]
    have hrew : (∑ j ∈ Finset.range (d + 1),
          (-1 : R⟦X⟧) ^ (i + j + 1) * X ^ (i + j + 1) * (qBinom q2 (i + j) j * X ^ j)) =
        (-X : R⟦X⟧) ^ (i + 1) * ∑ j ∈ Finset.range (d + 1),
          qPochhammer (q2 ^ (i + 1)) q2 j * invOfUnit (qPochhammer q2 q2 j) 1 * (-q2) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hterm i j, show (-X : R⟦X⟧) = -1 * X by ring,
        show (-q2 : R⟦X⟧) = -1 * X ^ 2 by simp [q2], mul_pow, mul_pow, ← pow_mul]
      have hp1 : (-1 : R⟦X⟧) ^ (i + j + 1) = (-1 : R⟦X⟧) ^ (i + 1) * (-1 : R⟦X⟧) ^ j := by
        rw [← pow_add, show i + 1 + j = i + j + 1 by omega]
      have hp2 : (X : R⟦X⟧) ^ (i + j + 1) * X ^ j = X ^ (i + 1) * X ^ (2 * j) := by
        rw [← pow_add, ← pow_add, show i + j + 1 + j = i + 1 + 2 * j by omega]
      linear_combination (qBinom q2 (i + j) j * X ^ (i + j + 1) * X ^ j) * hp1 +
        ((-1 : R⟦X⟧) ^ (i + 1) * (-1 : R⟦X⟧) ^ j * qBinom q2 (i + j) j) * hp2
    rw [hrew, ← mul_sub]
    exact dvd_mul_of_dvd_right
      (X_pow_dvd_cutoffSeries_sub _ (dvd_qBinomSeries_term _ q2 hnq2) d) _
  rw [htrunc]
  let F : ℕ × ℕ → R⟦X⟧ := fun p ↦
    (-1 : R⟦X⟧) ^ (p.1 + p.2 + 1) * X ^ (p.1 + p.2 + 1) * (qBinom q2 (p.1 + p.2) p.2 * X ^ p.2)
  have hprod : (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range (d + 1), F (i, j)) =
      ∑ p ∈ Finset.range d ×ˢ Finset.range (d + 1), F p := (Finset.sum_product ..).symm
  change coeff d (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range (d + 1), F (i, j)) = _
  rw [hprod]
  have hfilt : coeff d (∑ p ∈ Finset.range d ×ˢ Finset.range (d + 1), F p) =
      coeff d (∑ p ∈ (Finset.range d ×ˢ Finset.range (d + 1)).filter (fun p ↦ p.1 + p.2 < d),
        F p) := by
    refine coeff_eq_of_X_pow_dvd_sub ?_
    rw [← Finset.sum_sdiff (Finset.filter_subset (fun p : ℕ × ℕ ↦ p.1 + p.2 < d)
      (Finset.range d ×ˢ Finset.range (d + 1))), add_sub_cancel_right]
    refine Finset.dvd_sum fun p hp ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by omega : d + 1 ≤ p.1 + p.2 + 1)) _) _
  have hbij : (∑ p ∈ (Finset.range d ×ˢ Finset.range (d + 1)).filter (fun p ↦ p.1 + p.2 < d),
        F p) =
      ∑ m ∈ Finset.range d, ∑ j ∈ Finset.range (m + 1), F (m - j, j) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ ⟨p.1 + p.2, p.2⟩) (fun s ↦ (s.1 - s.2, s.2))
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_sigma, Finset.mem_range]; omega)
      (fun s hs ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hs
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        exact Prod.ext (by dsimp only; omega) rfl)
      (fun s hs ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hs
        exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl))
      (fun p _ ↦ by dsimp only; congr 1; exact Prod.ext (Nat.add_sub_cancel p.1 p.2).symm rfl)
  rw [hfilt, hbij]
  have heval : (∑ m ∈ Finset.range d, ∑ j ∈ Finset.range (m + 1), F (m - j, j)) =
      ∑ m ∈ Finset.range d, (-1 : R⟦X⟧) ^ (m + 1) * X ^ (m + 1) * qPochhammer (-X) X m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← sum_qBinom_sq_mul_pow (X : R⟦X⟧) m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    dsimp only [F, q2]; rw [Nat.sub_add_cancel hjle]
  rw [heval, falseThetaAux, coeff_cutoffSeries, Finset.sum_range_succ]
  refine (coeff_eq_of_X_pow_dvd_sub ?_).symm
  have heq_sum : (∑ m ∈ Finset.range d,
        (-1 : R⟦X⟧) ^ (1 + m) * X ^ (1 * (1 + m) + 1 * (1 - 1) / 2) * qPochhammer (-X ^ 1) X m) =
      ∑ m ∈ Finset.range d, (-1 : R⟦X⟧) ^ (m + 1) * X ^ (m + 1) * qPochhammer (-X) X m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [Nat.add_comm 1 m]
  rw [heq_sum, add_sub_cancel_left]
  exact dvd_falseThetaAux_term (le_refl 1) d d (le_refl d)

private lemma falseThetaAux_add_succ {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    falseThetaAux R k + falseThetaAux R (k + 1) =
      (-1 : R⟦X⟧) ^ k * X ^ (k * (3 * k - 1) / 2) -
        (-1 : R⟦X⟧) ^ k * X ^ (k * (3 * k + 1) / 2) := by
  ext d
  let term : ℕ → ℕ → R⟦X⟧ := fun j m ↦
    (-1 : R⟦X⟧) ^ (j + m) * X ^ (j * (j + m) + j * (j - 1) / 2) * qPochhammer (-X ^ j) X m
  have hk1 : coeff d (falseThetaAux R k) = coeff d (∑ m ∈ Finset.range (d + 3), term k m) :=
    coeff_cutoff_eq_of_dvd (term k) (· + 1)
      (fun d' m' hm' ↦ dvd_falseThetaAux_term hk d' m' (by omega)) (by omega)
  have hk2 : coeff d (falseThetaAux R (k + 1)) =
      coeff d (∑ s ∈ Finset.range (d + 1), term (k + 1) s) :=
    coeff_cutoffSeries (term (k + 1)) d
  rw [map_add, hk1, hk2, ← map_add]
  let A : ℕ → R⟦X⟧ := fun r ↦
    (-1 : R⟦X⟧) ^ (k + 1 + r) * X ^ (k * (k + 1 + r) + k * (k - 1) / 2) *
      qPochhammer (-X ^ (k + 1)) X r
  let B : ℕ → R⟦X⟧ := fun r ↦
    (-1 : R⟦X⟧) ^ (k + 1 + r) * X ^ (k * (k + 1 + r) + k * (k - 1) / 2 + k) *
      qPochhammer (-X ^ (k + 1)) X r
  have hterm_succ : ∀ r : ℕ, term k (r + 1) = A r + B r := by
    intro r
    dsimp only [term, A, B]
    rw [qPochhammer_succ_left (-X ^ k) X r, sub_neg_eq_add, neg_mul, ← pow_succ,
      show k + (r + 1) = k + 1 + r by omega, pow_add (X : R⟦X⟧) _ k]
    ring
  have hAB : ∀ s : ℕ, A (s + 1) + B s = -term (k + 1) s := by
    intro s
    dsimp only [A, B, term]
    rw [qPochhammer_succ_right (-X ^ (k + 1)) X s, neg_mul, sub_neg_eq_add, ← pow_add]
    have hexp : k * (k + 1 + s) + k * (k - 1) / 2 + k + (k + 1 + s) =
        (k + 1) * (k + 1 + s) + (k + 1) * k / 2 := by
      have h1 := two_mul_tri_pred k
      have h2 := two_mul_tri k
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      simp only [Nat.add_sub_cancel_left] at h1 ⊢
      rw [Nat.mul_comm (1 + m) (1 + m + 1)] at h2
      nlinarith
    have hexpA : k * (k + 1 + (s + 1)) + k * (k - 1) / 2 =
        k * (k + 1 + s) + k * (k - 1) / 2 + k := by ring
    rw [Nat.add_sub_cancel, hexpA, show k + 1 + (s + 1) = (k + 1 + s) + 1 by omega,
      pow_succ (-1 : R⟦X⟧), ← hexp, pow_add (X : R⟦X⟧) _ (k + 1 + s)]
    ring
  have h0 : term k 0 = (-1 : R⟦X⟧) ^ k * X ^ (k * (3 * k - 1) / 2) := by
    dsimp only [term]
    rw [add_zero, qPochhammer_zero, mul_one]
    congr 2
    have h1 := two_mul_tri_pred k
    have h2 := two_mul_pent_neg k
    have h3 : 2 * k * k + k * (k - 1) = k * (3 * k - 1) := by
      rcases k with _ | m
      · omega
      · have : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
        rw [Nat.add_sub_cancel, this]; ring
    linarith
  have hA0 : A 0 = -((-1 : R⟦X⟧) ^ k * X ^ (k * (3 * k + 1) / 2)) := by
    dsimp only [A]
    rw [add_zero, qPochhammer_zero, mul_one, pow_succ (-1 : R⟦X⟧)]
    have hexp : k * (k + 1) + k * (k - 1) / 2 = k * (3 * k + 1) / 2 := by
      have h1 := two_mul_tri_pred k
      have h2 := two_mul_pent_pos k
      have h3 : 2 * (k * (k + 1)) + k * (k - 1) = k * (3 * k + 1) := by
        rcases k with _ | m
        · omega
        · rw [Nat.add_sub_cancel]; ring
      linarith
    rw [hexp]; ring
  have hfin : (∑ m ∈ Finset.range (d + 3), term k m) +
        (∑ s ∈ Finset.range (d + 1), term (k + 1) s) =
      (-1 : R⟦X⟧) ^ k * X ^ (k * (3 * k - 1) / 2) -
        (-1 : R⟦X⟧) ^ k * X ^ (k * (3 * k + 1) / 2) + B (d + 1) := by
    rw [show d + 3 = (d + 2) + 1 by omega, Finset.sum_range_succ' (term k) (d + 2)]
    simp_rw [hterm_succ]
    rw [Finset.sum_add_distrib, show d + 2 = (d + 1) + 1 by omega,
      Finset.sum_range_succ' A (d + 1), Finset.sum_range_succ B (d + 1)]
    have hcancel : (∑ s ∈ Finset.range (d + 1), A (s + 1)) +
        (∑ s ∈ Finset.range (d + 1), B s) +
        (∑ s ∈ Finset.range (d + 1), term (k + 1) s) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [hAB s, neg_add_cancel]
    rw [h0, hA0]
    linear_combination hcancel
  refine coeff_eq_of_X_pow_dvd_sub ?_
  rw [hfin, add_sub_cancel_left]
  dsimp only [B]
  have hexpB : d + 1 ≤ k * (k + 1 + (d + 1)) + k * (k - 1) / 2 + k := by
    have : 1 * (k + 1 + (d + 1)) ≤ k * (k + 1 + (d + 1)) := Nat.mul_le_mul_right _ hk
    omega
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) hexpB) _) _

/-- **Ramanujan's false theta evaluation** over any commutative ring `R`:
$\sum_{n = 0}^{\infty} \frac{(-X)^n}{(-X^2; X^2)_n} =
\sum_{n = 0}^{\infty} X^{n(3n+1)/2} (1 - X^{2n+1})$ in `R⟦X⟧`. -/
theorem falseThetaSeries_eq_pentagonalFalseTheta (R : Type*) [CommRing R] :
    falseThetaSeries R = pentagonalFalseTheta R := by
  rw [falseThetaSeries_eq_one_add_aux]
  let V : ℕ → R⟦X⟧ := fun k ↦ (-1 : R⟦X⟧) ^ (k - 1) * falseThetaAux R k
  have hV1 : V 1 = falseThetaAux R 1 := by simp [V]
  have hstep : ∀ k : ℕ, 1 ≤ k →
      V k - V (k + 1) =
        -(X : R⟦X⟧) ^ (k * (3 * k - 1) / 2) + X ^ (k * (3 * k + 1) / 2) := by
    intro k hk
    dsimp only [V]
    have hksub : k + 1 - 1 = k := rfl
    have hpow : (-1 : R⟦X⟧) ^ k = -((-1 : R⟦X⟧) ^ (k - 1)) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [show 1 + m - 1 = m by omega, show 1 + m = m + 1 by omega, pow_succ]; ring
    have hsum : (-1 : R⟦X⟧) ^ (k - 1) * falseThetaAux R k -
          (-1 : R⟦X⟧) ^ (k + 1 - 1) * falseThetaAux R (k + 1) =
        (-1 : R⟦X⟧) ^ (k - 1) * (falseThetaAux R k + falseThetaAux R (k + 1)) := by
      rw [hksub, hpow]; ring
    have hsq : (-1 : R⟦X⟧) ^ (k - 1) * (-1 : R⟦X⟧) ^ (k - 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [hsum, falseThetaAux_add_succ hk, hpow]
    linear_combination (-(X : R⟦X⟧) ^ (k * (3 * k - 1) / 2) + X ^ (k * (3 * k + 1) / 2)) * hsq
  have htel : ∀ d : ℕ, 1 + V 1 - V (d + 1) =
      (∑ n ∈ Finset.range d, (X : R⟦X⟧) ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1))) +
        X ^ (d * (3 * d + 1) / 2) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hsplit : 1 + V 1 - V (d + 2) = (1 + V 1 - V (d + 1)) + (V (d + 1) - V (d + 2)) := by
        ring
      have hexp : d * (3 * d + 1) / 2 + (2 * d + 1) = (d + 1) * (3 * (d + 1) - 1) / 2 := by
        have h1 := two_mul_pent_pos d
        have h2 := two_mul_pent_neg (d + 1)
        have h3 : 3 * (d + 1) - 1 = 3 * d + 2 := by omega
        rw [h3] at h2 ⊢
        linarith
      rw [hsplit, ih, hstep (d + 1) (by omega), Finset.sum_range_succ, mul_sub, mul_one,
        ← pow_add, hexp]
      ring
  ext e
  rw [← hV1, coeff_pentagonalFalseTheta]
  have heq := htel (e + 1)
  have hdvd1 : (X : R⟦X⟧) ^ (e + 1) ∣ V (e + 2) := by
    dsimp only [V]
    exact dvd_mul_of_dvd_right
      ((pow_dvd_pow (X : R⟦X⟧) (Nat.le_succ (e + 1))).trans (X_pow_dvd_falseThetaAux (e + 1))) _
  have hdvd2 : (X : R⟦X⟧) ^ (e + 1) ∣ (X : R⟦X⟧) ^ ((e + 1) * (3 * (e + 1) + 1) / 2) :=
    pow_dvd_pow (X : R⟦X⟧) (le_pent_pos (e + 1))
  refine coeff_eq_of_X_pow_dvd_sub ?_
  rw [show (1 + V 1) -
        (∑ n ∈ Finset.range (e + 1), (X : R⟦X⟧) ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1))) =
      V (e + 2) + (X : R⟦X⟧) ^ ((e + 1) * (3 * (e + 1) + 1) / 2) by linear_combination heq]
  exact dvd_add hdvd1 hdvd2

/-- Concrete degree-$2$ coefficient witness on `ℤ⟦X⟧`:
`coeff 2 (falseThetaSeries ℤ) = 1`. -/
theorem coeff_two_falseThetaSeries_int : coeff 2 (falseThetaSeries ℤ) = 1 := by
  rw [falseThetaSeries_eq_pentagonalFalseTheta, coeff_pentagonalFalseTheta]
  simp [Finset.sum_range_succ, mul_sub, ← pow_add, coeff_X]

/-- Concrete degree-$5$ coefficient witness on `ℤ⟦X⟧`:
`coeff 5 (falseThetaSeries ℤ) = -1`. -/
theorem coeff_five_falseThetaSeries_int : coeff 5 (falseThetaSeries ℤ) = -1 := by
  rw [falseThetaSeries_eq_pentagonalFalseTheta, coeff_pentagonalFalseTheta]
  simp [Finset.sum_range_succ, mul_sub, ← pow_add, coeff_X]

end FalseTheta

end PowerSeries
