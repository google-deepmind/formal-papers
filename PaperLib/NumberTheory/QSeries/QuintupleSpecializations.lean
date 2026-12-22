module

public import PaperLib.NumberTheory.QSeries.QuintupleProductExt
public import PaperLib.NumberTheory.QSeries.ThetaDissection

import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Alternating Quintuple Product Specialization and $f_1^2 f_2^4$ Identity

Formalizes the alternating differential specialization
$Q_A(X) = \sum_{k \in \mathbb{Z}} (1 - 3k) X^{3k^2 - 2k}$ of Watson's quintuple product identity
over an arbitrary commutative ring `R`, together with the product identities
$Q_A(X) (X^2; X^2)_\infty = (X; X)_\infty^2 (X^4; X^4)_\infty^2$,
$Q_A(X) Q_1(X^2) = (X; X)_\infty^2 (X^2; X^2)_\infty^4$, and
$(X; X)_\infty^2 (X^2; X^2)_\infty^4 = Q_1(X^2) Q_1(X^8) - 2 X Q_1(X^2) Q_A(X^4)$.

## Main declarations

* `PowerSeries.quintupleAltSeries`, `PowerSeries.quintupleAltSeries_def`,
  `PowerSeries.coeff_quintupleAltSeries`, `PowerSeries.coeff_quintupleAltSeries_quad`,
  `PowerSeries.constantCoeff_quintupleAltSeries`, `PowerSeries.coeff_quintupleAltSeries_eq_zero`,
  `PowerSeries.map_quintupleAltSeries`, `PowerSeries.hasSum_quintupleAltSeries`,
  `PowerSeries.quintupleAltSeries_eq_tsum`, `PowerSeries.isUnit_quintupleAltSeries`:
  API for $Q_A(X) = \sum_{k \in \mathbb{Z}} (1 - 3k) X^{3k^2 - 2k}$.
* `PowerSeries.quintupleAltSeries_mul_expand_two`: alternating differential specialization
  $Q_A(X) (X^2; X^2)_\infty = (X; X)_\infty^2 (X^4; X^4)_\infty^2$ over any commutative ring `R`.
* `PowerSeries.quintupleAltSeries_mul_expand_two_quintupleOneSeries`: product factorization
  $Q_A(X) Q_1(X^2) = (X; X)_\infty^2 (X^2; X^2)_\infty^4$.
* `PowerSeries.pentagonalSeries_sq_mul_expand_two_pow_four_eq`: expansion of
  $(X; X)_\infty^2 (X^2; X^2)_\infty^4$ in terms of `quintupleOneSeries` and `quintupleAltSeries`.

## References

* James A. Sellers, *Elementary Proofs and Generalizations of Recent Congruences of Thejitha and
  Fathima*, arXiv:2510.01572 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PowerSeries

open QAnalogue PaperLib.PowerSeries
open scoped PowerSeries.WithPiTopology

private lemma quadY_nonneg (k : ℤ) : 0 ≤ 3 * k ^ 2 - 2 * k := by
  rcases le_or_gt k 0 with hk | hk <;> nlinarith

private lemma quadY_injective : Function.Injective fun k : ℤ ↦ (3 * k ^ 2 - 2 * k).toNat := by
  intro x y h
  have hx := Int.toNat_of_nonneg (quadY_nonneg x); have hy := Int.toNat_of_nonneg (quadY_nonneg y)
  have hxy : ((3 * x ^ 2 - 2 * x).toNat : ℤ) = (3 * y ^ 2 - 2 * y).toNat := congrArg Int.ofNat h
  rcases mul_eq_zero.mp (show (3 * (x + y) - 2) * (x - y) = 0 by linarith) with h1 | h2 <;> omega

private lemma quadY_recover (k : ℤ) :
    (let n := (3 * k ^ 2 - 2 * k).toNat; let s := Nat.sqrt (3 * n + 1)
     if s % 3 = 2 then (((s + 1) / 3 : ℕ) : ℤ) else -(((s - 1) / 3 : ℕ) : ℤ)) = k := by
  dsimp only
  cases k with
  | ofNat m =>
    rcases m with _ | m'
    · simp
    · have hn := Int.toNat_of_nonneg (quadY_nonneg ((m' : ℤ) + 1))
      have hsq : 3 * (3 * ((m' : ℤ) + 1) ^ 2 - 2 * ((m' : ℤ) + 1)).toNat + 1 =
          (3 * m' + 2) * (3 * m' + 2) := by zify; rw [hn]; ring
      rw [Int.ofNat_eq_natCast, Nat.cast_succ, hsq, Nat.sqrt_eq]
      have hmod : (3 * m' + 2) % 3 = 2 := by omega
      simp only [hmod, ↓reduceIte]; omega
  | negSucc m =>
    have hn := Int.toNat_of_nonneg (quadY_nonneg (Int.negSucc m))
    have hsq : 3 * (3 * (Int.negSucc m) ^ 2 - 2 * Int.negSucc m).toNat + 1 =
        (3 * m + 4) * (3 * m + 4) := by zify; rw [hn, Int.negSucc_eq]; ring
    rw [hsq, Nat.sqrt_eq]
    have hmod : (3 * m + 4) % 3 ≠ 2 := by omega
    simp only [hmod, ↓reduceIte, Int.negSucc_eq]; omega

private lemma quadY_spec {R : Type*} [Zero R] (f : ℤ → R) (k : ℤ) :
    (let n := (3 * k ^ 2 - 2 * k).toNat; let s := Nat.sqrt (3 * n + 1)
     let k' : ℤ := if s % 3 = 2 then (((s + 1) / 3 : ℕ) : ℤ) else -(((s - 1) / 3 : ℕ) : ℤ)
     if (3 * k' ^ 2 - 2 * k').toNat = n then f k' else 0) = f k := by
  dsimp only; rw [quadY_recover]; simp

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : X ^ (n + 1) ∣ f - g) : coeff n f = coeff n g := by
  have h0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n); rwa [map_sub, sub_eq_zero] at h0

private lemma hasSum_of_injective_coeff {R ι : Type*} [Semiring R] [TopologicalSpace R]
    {f : R⟦X⟧} {e : ι → ℕ} (he : Function.Injective e)
    (h0 : ∀ n, n ∉ Set.range e → coeff n f = 0) :
    HasSum (fun k ↦ C (coeff (e k) f) * (X : R⟦X⟧) ^ e k) f := by
  change HasSum ((fun n ↦ C (coeff n f) * (X : R⟦X⟧) ^ n) ∘ e) f
  rw [he.hasSum_iff fun n hn ↦ by simp [h0 n hn]]
  simpa [monomial_eq_C_mul_X_pow] using f.hasSum_of_monomials_self

private lemma expand_expand_eq {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (f : R⟦X⟧) : expand p hp (expand q hq f) = expand (p * q) (mul_ne_zero hp hq) f :=
  (expand_mul p hp q hq f).symm

private lemma rescale_expand_eq {R : Type*} [CommRing R] (a : R) {k : ℕ} (hk : k ≠ 0)
    (f : R⟦X⟧) : rescale a (expand k hk f) = expand k hk (rescale (a ^ k) f) := by
  ext n; by_cases h : k ∣ n
  · obtain ⟨q, rfl⟩ := h; simp [coeff_rescale, coeff_expand_mul, pow_mul]
  · simp [coeff_rescale, coeff_expand_of_not_dvd k hk _ h]

/-! ### Alternating Differential Quintuple Series and Specialization Identities -/

section QuintupleAltDefs
variable (R : Type*) [CommRing R]

/-- Ramanujan's alternating quintuple series
$Q_A(X) = \sum_{k \in \mathbb{Z}} (1 - 3k) X^{3k^2 - 2k}$ in `R⟦X⟧`. -/
@[expose] noncomputable def quintupleAltSeries : R⟦X⟧ := mk fun n ↦ let s := Nat.sqrt (3 * n + 1)
    let k : ℤ := if s % 3 = 2 then (((s + 1) / 3 : ℕ) : ℤ) else -(((s - 1) / 3 : ℕ) : ℤ)
    if (3 * k ^ 2 - 2 * k).toNat = n then 1 - 3 * (k : R) else 0

/-- Defining coefficient formula for `PowerSeries.quintupleAltSeries`. -/
lemma quintupleAltSeries_def :
    quintupleAltSeries R = mk fun n ↦ let s := Nat.sqrt (3 * n + 1)
      let k : ℤ := if s % 3 = 2 then (((s + 1) / 3 : ℕ) : ℤ) else -(((s - 1) / 3 : ℕ) : ℤ)
      if (3 * k ^ 2 - 2 * k).toNat = n then 1 - 3 * (k : R) else 0 := rfl

/-- Coefficient extraction for `PowerSeries.quintupleAltSeries`. -/
lemma coeff_quintupleAltSeries (n : ℕ) :
    coeff n (quintupleAltSeries R) = let s := Nat.sqrt (3 * n + 1)
      let k : ℤ := if s % 3 = 2 then (((s + 1) / 3 : ℕ) : ℤ) else -(((s - 1) / 3 : ℕ) : ℤ)
      if (3 * k ^ 2 - 2 * k).toNat = n then 1 - 3 * (k : R) else 0 := coeff_mk n _

/-- Coefficient of `quintupleAltSeries R` at `(3 * k ^ 2 - 2 * k).toNat` for `k : ℤ`. -/
@[simp, grind =] lemma coeff_quintupleAltSeries_quad (k : ℤ) :
    coeff (3 * k ^ 2 - 2 * k).toNat (quintupleAltSeries R) = 1 - 3 * (k : R) := by
  rw [coeff_quintupleAltSeries]; exact quadY_spec (fun k ↦ 1 - 3 * (k : R)) k

/-- Constant coefficient of `quintupleAltSeries R`. -/
@[simp, grind =] lemma constantCoeff_quintupleAltSeries :
    constantCoeff (quintupleAltSeries R) = 1 := by
  simpa using coeff_quintupleAltSeries_quad R 0

/-- Vanishing of coefficients of `quintupleAltSeries R` outside the image of
`k ↦ (3 * k ^ 2 - 2 * k).toNat`. -/
lemma coeff_quintupleAltSeries_eq_zero {n : ℕ} (hn : ∀ k : ℤ, (3 * k ^ 2 - 2 * k).toNat ≠ n) :
    coeff n (quintupleAltSeries R) = 0 := by
  rw [coeff_quintupleAltSeries]; dsimp only; simp only [hn, ↓reduceIte]

/-- Bilateral series expansion of `quintupleAltSeries R` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_quintupleAltSeries [TopologicalSpace R] :
    HasSum (fun k : ℤ ↦ (1 - 3 * (k : R)) • (X : R⟦X⟧) ^ (3 * k ^ 2 - 2 * k).toNat)
      (quintupleAltSeries R) := by
  simpa [smul_eq_C_mul, coeff_quintupleAltSeries_quad] using
    hasSum_of_injective_coeff (f := quintupleAltSeries R) quadY_injective
      fun n hn ↦ coeff_quintupleAltSeries_eq_zero R fun k hk ↦ hn ⟨k, hk⟩

/-- Bilateral `tsum` representation of `quintupleAltSeries R` in `PowerSeries.WithPiTopology`. -/
theorem quintupleAltSeries_eq_tsum [TopologicalSpace R] [T2Space R] :
    quintupleAltSeries R = ∑' k : ℤ, (1 - 3 * (k : R)) • (X : R⟦X⟧) ^ (3 * k ^ 2 - 2 * k).toNat :=
  (hasSum_quintupleAltSeries R).tsum_eq.symm

/-- `quintupleAltSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_quintupleAltSeries : IsUnit (quintupleAltSeries R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_quintupleAltSeries]; exact isUnit_one

end QuintupleAltDefs

/-- Ring homomorphisms preserve `PowerSeries.quintupleAltSeries`. -/
lemma map_quintupleAltSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (quintupleAltSeries R) = quintupleAltSeries S := by
  ext n; rw [coeff_map, coeff_quintupleAltSeries, coeff_quintupleAltSeries]; dsimp only
  split_ifs <;> simp [map_ofNat]

private noncomputable def liftDual : DualNumber ℤ →+* DualNumber (LaurentPolynomial ℤ) where
  toFun x := TrivSqZeroExt.inl (LaurentPolynomial.C x.fst) +
    TrivSqZeroExt.inl (LaurentPolynomial.C x.snd) * DualNumber.eps
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

private noncomputable def TK (r : ℤ) : DualNumber (LaurentPolynomial ℤ) :=
  TrivSqZeroExt.inl (LaurentPolynomial.T r)

private lemma TK_add (r s : ℤ) : TK (r + s) = TK r * TK s := by
  rw [TK, TK, TK, ← TrivSqZeroExt.inl_mul, LaurentPolynomial.T_add]

private lemma TK_pow (r : ℤ) (m : ℕ) : TK r ^ m = TK (m * r) := by
  induction m with
  | zero => simp [TK]
  | succ m ih => rw [pow_succ, ih, ← TK_add]; congr 1; push_cast; ring

private lemma fst_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → DualNumber R) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, TrivSqZeroExt.fst_add, ih]

private lemma snd_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → DualNumber R) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, TrivSqZeroExt.snd_add, ih]

private lemma coeff_laurent_finset_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial ℤ)
    (r : ℤ) : (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      add_apply, ih]

private lemma coeff_laurent_mul_eq_zero {p q : LaurentPolynomial ℤ} {m₁ m₂ r : ℤ}
    (hp : ∀ a, a < m₁ → p.coeff a = 0) (hq : ∀ b, b < m₂ → q.coeff b = 0)
    (hr : r < m₁ + m₂) : (p * q).coeff r = 0 := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_; rw [Finsupp.sum]; refine Finset.sum_eq_zero fun b _ ↦ ?_
  split_ifs with hab <;> [by_cases ha : a < m₁ <;> [simp [hp a ha]; simp [hq b (by omega)]]; rfl]

private lemma coeff_laurent_mul_T (p : LaurentPolynomial ℤ) (s d : ℤ) :
    (p * LaurentPolynomial.T s).coeff d = p.coeff (d - s) := by
  rw [AddMonoidAlgebra.coeff_mul,
    show (LaurentPolynomial.T s : LaurentPolynomial ℤ).coeff = Finsupp.single s (1 : ℤ) from rfl,
    show (p.coeff.sum fun m₁ r₁ ↦ (Finsupp.single s (1 : ℤ)).sum fun m₂ r₂ ↦
        if m₁ + m₂ = d then r₁ * r₂ else 0) =
      p.coeff.sum fun m₁ r₁ ↦ if m₁ = d - s then r₁ else 0 from Finsupp.sum_congr fun m₁ _ ↦ by
        rw [Finsupp.sum_single_index (by simp), mul_one]; simp only [← eq_sub_iff_add_eq],
    Finsupp.sum_ite_eq']
  split_ifs with h <;> [rfl; exact (Finsupp.notMem_support_iff.mp h).symm]

private def GoodPoly (P : Polynomial (DualNumber (LaurentPolynomial ℤ))) : Prop :=
  ∀ (m : ℕ) (r : ℤ), r < -(m : ℤ) → (P.coeff m).fst.coeff r = 0 ∧ (P.coeff m).snd.coeff r = 0

private lemma goodPoly_one : GoodPoly 1 := fun m r hr ↦ by
  rcases m with _ | m
  · simp only [(AddMonoidAlgebra.coeff_one_zero (M :=
    ℕ)), TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one]
    rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
    split_ifs with h <;> [omega; exact ⟨rfl, rfl⟩]
  · rw [Polynomial.coeff_one, ite_eq_right (by omega), TrivSqZeroExt.fst_zero,
      TrivSqZeroExt.snd_zero]; exact ⟨rfl, rfl⟩

private lemma goodPoly_add {P Q : Polynomial (DualNumber (LaurentPolynomial ℤ))}
    (hP : GoodPoly P) (hQ : GoodPoly Q) : GoodPoly (P + Q) := fun m r hr ↦ by
  simp [(hP m r hr).1, (hP m r hr).2, (hQ m r hr).1, (hQ m r hr).2]

private lemma goodPoly_sub {P Q : Polynomial (DualNumber (LaurentPolynomial ℤ))}
    (hP : GoodPoly P) (hQ : GoodPoly Q) : GoodPoly (P - Q) := fun m r hr ↦ by
  simp [(hP m r hr).1, (hP m r hr).2, (hQ m r hr).1, (hQ m r hr).2]

private lemma goodPoly_sum {ι : Type*} (s : Finset ι)
    (g : ι → Polynomial (DualNumber (LaurentPolynomial ℤ))) (hg : ∀ i ∈ s, GoodPoly (g i)) :
    GoodPoly (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => intro m r _; simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact goodPoly_add
      (hg a (Finset.mem_insert_self a t)) (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma goodPoly_C_TK_mul (x : DualNumber ℤ) {r : ℤ} {m : ℕ} (hm : -(m : ℤ) ≤ r) :
    GoodPoly (Polynomial.C (TK r * liftDual x) * Polynomial.X ^ m) := fun n k hk ↦ by
  rw [Polynomial.coeff_C_mul_X_pow]; split_ifs with hn
  · subst hn
    rw [show (TK r * liftDual x).fst = LaurentPolynomial.C x.fst * LaurentPolynomial.T r by
        simp [TK, liftDual],
      show (TK r * liftDual x).snd = LaurentPolynomial.C x.snd * LaurentPolynomial.T r by
        simp [TK, liftDual],
      coeff_laurent_mul_T, coeff_laurent_mul_T,
      LaurentPolynomial.C_apply, LaurentPolynomial.C_apply]
    split_ifs with hrk <;> [omega; exact ⟨rfl, rfl⟩]
  · simp

private lemma goodPoly_mul {P Q : Polynomial (DualNumber (LaurentPolynomial ℤ))}
    (hP : GoodPoly P) (hQ : GoodPoly Q) : GoodPoly (P * Q) := fun m r hr ↦ by
  rw [Polynomial.coeff_mul, fst_finset_sum, snd_finset_sum,
    coeff_laurent_finset_sum, coeff_laurent_finset_sum]
  constructor <;> refine Finset.sum_eq_zero fun ij hij ↦ ?_ <;> rw [Finset.mem_antidiagonal] at hij
  · rw [TrivSqZeroExt.fst_mul]
    exact coeff_laurent_mul_eq_zero (fun a ha ↦ (hP ij.1 a ha).1)
      (fun b hb ↦ (hQ ij.2 b hb).1) (by omega)
  · rw [DualNumber.snd_mul, AddMonoidAlgebra.coeff_add, add_apply,
      coeff_laurent_mul_eq_zero (fun a ha ↦ (hP ij.1 a ha).1)
        (fun b hb ↦ (hQ ij.2 b hb).2) (by omega),
      coeff_laurent_mul_eq_zero (fun a ha ↦ (hP ij.1 a ha).2)
        (fun b hb ↦ (hQ ij.2 b hb).1) (by omega), add_zero]

private lemma goodPoly_prod {ι : Type*} (s : Finset ι)
    (g : ι → Polynomial (DualNumber (LaurentPolynomial ℤ))) (hg : ∀ i ∈ s, GoodPoly (g i)) :
    GoodPoly (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using goodPoly_one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact goodPoly_mul
      (hg a (Finset.mem_insert_self a t)) (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma snd_coeff_eval_eq_zero_of_goodPoly
    {P : Polynomial (DualNumber (LaurentPolynomial ℤ))} (hP : GoodPoly P) {N : ℕ}
    (hlow : ∀ m < N, P.coeff m = 0) {d : ℤ} (hd : d < (N : ℤ)) :
    (P.eval (TK 2)).snd.coeff d = 0 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, snd_finset_sum, coeff_laurent_finset_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmN : N ≤ m := not_lt.mp fun hlt ↦ Finsupp.mem_support_iff.mp hm (hlow m hlt)
  rw [TK_pow, DualNumber.snd_mul,
    show (TK ((m : ℤ) * 2)).fst = LaurentPolynomial.T (m * 2) by simp [TK],
    show (TK ((m : ℤ) * 2)).snd = 0 by simp [TK], mul_zero, zero_add, coeff_laurent_mul_T]
  exact (hP m (d - m * 2) (by omega)).2

private lemma snd_coeff_eval_map_liftDual (Q : Polynomial (DualNumber ℤ)) (d : ℕ) :
    ((Q.map liftDual).eval (TK 1)).snd.coeff (d : ℤ) = (Q.coeff d).snd := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    snd_finset_sum, coeff_laurent_finset_sum]
  have hterm : ∀ m : ℕ, ((liftDual (Q.coeff m) * TK 1 ^ m).snd).coeff (d : ℤ) =
      if m = d then (Q.coeff m).snd else 0 := fun m ↦ by
    rw [TK_pow, mul_one, show (liftDual (Q.coeff m) * TK (m : ℤ)).snd =
        LaurentPolynomial.C (Q.coeff m).snd * LaurentPolynomial.T (m : ℤ) by simp [liftDual, TK],
      coeff_laurent_mul_T, LaurentPolynomial.C_apply]
    split_ifs with h1 h2 <;> [rfl; omega; omega; rfl]
  simp_rw [hterm]; by_cases hd : d ∈ Q.support
  · rw [Finset.sum_eq_single d] <;> [simp; (intro m _ hm; simp [hm]); exact fun h ↦ absurd hd h]
  · rw [Polynomial.notMem_support_iff.mp hd, TrivSqZeroExt.snd_zero]
    exact Finset.sum_eq_zero fun m hm ↦ by simp [show m ≠ d from fun h ↦ hd (h ▸ hm)]

private lemma X_pow_dvd_tprod_sub_prod_range_lin {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (c : R) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (N : ℕ) :
    (X : R⟦X⟧) ^ N ∣ (∏' i : ℕ, (1 - C c * (X : R⟦X⟧) ^ (a * i + b))) -
      ∏ i ∈ Finset.range N, (1 - C c * (X : R⟦X⟧) ^ (a * i + b)) := by
  have hdvd : ∀ k i : ℕ, k ≤ i → (X : R⟦X⟧) ^ k ∣ (1 - C c * (X : R⟦X⟧) ^ (a * i + b)) - 1 := by
    intro k i hk
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _)
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun i : ℕ ↦ 1 - C c * (X : R⟦X⟧) ^ (a * i + b))
    (fun k ↦ Finset.range (max N (k + 1))) fun k i hi ↦
      hdvd (k + 1) i (by rw [Finset.mem_range, not_lt, max_le_iff] at hi; exact hi.2)
  rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, hp.tprod_eq, coeff_mk, sub_eq_zero]
  exact coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (le_max_left N (k + 1))) fun i hi ↦ hdvd (k + 1) i (by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hi
      exact Nat.le_trans hk hi.2)

private lemma X_pow_dvd_expand_pentagonalSeries (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] {c : ℕ} (hc : 1 ≤ c) (N : ℕ) :
    (X : R⟦X⟧) ^ N ∣ expand c (by omega) (pentagonalSeries R) -
      ∏ i ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (c * i + c)) := by
  rw [expand_pentagonalSeries_eq_tprod]; simpa only [map_one, one_mul, mul_add, mul_one] using
    X_pow_dvd_tprod_sub_prod_range_lin (1 : R) hc hc N

private lemma tprod_one_sub_odd_split {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (u : R) :
    (∏' i : ℕ, (1 - C u * (X : R⟦X⟧) ^ (2 * i + 1))) =
      (1 - C u * X) * ∏' i : ℕ, (1 - C u * (X : R⟦X⟧) ^ (2 * i + 3)) := by
  ext d
  have h1 := coeff_eq_of_X_pow_dvd_sub
    (X_pow_dvd_tprod_sub_prod_range_lin u (by decide : 1 ≤ 2) le_rfl (d + 1))
  have h2' : (X : R⟦X⟧) ^ (d + 1) ∣
      (1 - C u * X) * (∏' i : ℕ, (1 - C u * (X : R⟦X⟧) ^ (2 * i + 3))) -
      (1 - C u * X) * (∏ i ∈ Finset.range (d + 1), (1 - C u * (X : R⟦X⟧) ^ (2 * i + 3))) := by
    rw [← mul_sub]; exact dvd_mul_of_dvd_right
      (X_pow_dvd_tprod_sub_prod_range_lin u (by decide : 1 ≤ 2) (by decide : 1 ≤ 3) (d + 1)) _
  have h2''' : (X : R⟦X⟧) ^ (d + 1) ∣
      (1 - C u * X) * (∏ i ∈ Finset.range (d + 1), (1 - C u * (X : R⟦X⟧) ^ (2 * i + 3))) -
      (1 - C u * X) * (∏ i ∈ Finset.range d, (1 - C u * (X : R⟦X⟧) ^ (2 * i + 3))) := by
    rw [Finset.prod_range_succ, mul_sub_left_distrib, mul_one, mul_sub_left_distrib,
      sub_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (pow_dvd_pow (X : R⟦X⟧) (by omega)) _) _) _)
  have h2 := coeff_eq_of_X_pow_dvd_sub (by
    simpa only [sub_add_sub_cancel] using dvd_add h2' h2''')
  rw [h1, h2, Finset.prod_range_succ', mul_comm,
    show (1 - C u * (X : R⟦X⟧) ^ (2 * 0 + 1)) = 1 - C u * X by simp]
  congr 1

private lemma X_pow_dvd_mul_sub_mul {R : Type*} [CommRing R] {M : ℕ} {A B C D : R⟦X⟧}
    (h1 : X ^ M ∣ A - B) (h2 : X ^ M ∣ C - D) : X ^ M ∣ A * C - B * D := by
  rw [show A * C - B * D = (A - B) * C + B * (C - D) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

private lemma X_pow_dvd_sq_sub_sq {R : Type*} [CommRing R] {M : ℕ} {A B : R⟦X⟧}
    (h : X ^ M ∣ A - B) : X ^ M ∣ A ^ 2 - B ^ 2 := by
  rw [sq_sub_sq]; exact dvd_mul_of_dvd_right h _

private lemma eps_mul_prod_one_sub {R ι : Type*} [CommRing R] (eps : R) (heps : eps * eps = 0)
    (s : Finset ι) (a : ι → R) (u : ι → R) :
    eps * ∏ i ∈ s, (1 - (1 + a i * eps) * u i) = eps * ∏ i ∈ s, (1 - u i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ← mul_assoc,
      show eps * (1 - (1 + a i * eps) * u i) = eps * (1 - u i) from by
        calc eps * (1 - (1 + a i * eps) * u i) = eps * (1 - u i) - a i * (eps * eps) * u i := by
              ring
          _ = eps * (1 - u i) := by rw [heps, mul_zero, zero_mul, sub_zero],
      mul_assoc, mul_comm (1 - u i), ← mul_assoc, ih, mul_assoc, mul_comm _ (1 - u i)]

private lemma eps_prod_four_eq {R : Type*} [CommRing R] (two E X P1 P2 P3 P4 Q1 Q2 Q3 Q4 : R)
    (hceps : E * E = 0) (hp1 : E * Q1 = E * P2) (hp2 : E * Q2 = E * P3)
    (hp3 : E * Q3 = E * P4) (hp4 : E * Q4 = E * P4) :
    ((1 + E) * X - 1) * P1 ^ 2 * Q1 * Q2 * Q3 * (two * E * X ^ 2) * Q4 =
      -two * E * X ^ 2 * ((1 - X) * P2) * P3 * P1 ^ 2 * P4 ^ 2 := by
  have h0 : E * ((1 + E) * X - 1) = -E * (1 - X) := by
    calc E * ((1 + E) * X - 1) = E * (X - 1) + (E * E) * X := by ring
      _ = -E * (1 - X) := by rw [hceps, zero_mul, add_zero]; ring
  calc ((1 + E) * X - 1) * P1 ^ 2 * Q1 * Q2 * Q3 * (two * E * X ^ 2) * Q4
      = two * X ^ 2 * P1 ^ 2 * (E * ((1 + E) * X - 1)) * Q1 * Q2 * Q3 * Q4 := by ring
    _ = -two * X ^ 2 * P1 ^ 2 * (1 - X) * (E * Q1) * Q2 * Q3 * Q4 := by rw [h0]; ring
    _ = -two * X ^ 2 * P1 ^ 2 * (1 - X) * P2 * (E * Q2) * Q3 * Q4 := by rw [hp1]; ring
    _ = -two * X ^ 2 * P1 ^ 2 * (1 - X) * P2 * P3 * (E * Q3) * Q4 := by rw [hp2]; ring
    _ = -two * X ^ 2 * P1 ^ 2 * (1 - X) * P2 * P3 * P4 * (E * Q4) := by rw [hp3]; ring
    _ = -two * E * X ^ 2 * ((1 - X) * P2) * P3 * P1 ^ 2 * P4 ^ 2 := by rw [hp4]; ring

private lemma coe_poly_prod {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → Polynomial R) :
    ((∏ i ∈ s, f i : Polynomial R) : R⟦X⟧) = ∏ i ∈ s, (f i : R⟦X⟧) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coe_mul, ih]

private lemma coe_poly_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → Polynomial R) :
    ((∑ i ∈ s, f i : Polynomial R) : R⟦X⟧) = ∑ i ∈ s, (f i : R⟦X⟧) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coe_add, ih]

private lemma eval_poly_sum {R ι : Type*} [CommRing R] (x : R) (s : Finset ι)
    (f : ι → Polynomial R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma sum_Icc_sub_eq {M : Type*} [AddCommMonoid M] (N : ℕ) (hN : 1 ≤ N) (s : ℤ)
    (hs0 : s = 0 ∨ s = 1) (f : ℤ → M)
    (hf : ∀ j : ℤ, j ∉ Finset.Icc (-((N - 1 : ℕ) : ℤ)) (N - 1 : ℕ) → f j = 0) :
    (∑ k ∈ Finset.Icc (-(N : ℤ)) N, f (s - k)) = ∑ j ∈ Finset.Icc (-(N : ℤ)) N, f j := by
  have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
  have hsub1 : Finset.Icc (-((N - 1 : ℕ) : ℤ)) (N - 1 : ℕ) ⊆ Finset.Icc (-(N : ℤ)) N :=
    fun j hj ↦ by rw [Finset.mem_Icc, hN1] at hj; rw [Finset.mem_Icc]; omega
  have hsub2 : Finset.Icc (-((N - 1 : ℕ) : ℤ)) (N - 1 : ℕ) ⊆
      (Finset.Icc (-(N : ℤ)) N).image (fun k : ℤ ↦ s - k) := fun j hj ↦ by
    rw [Finset.mem_Icc, hN1] at hj
    refine Finset.mem_image.mpr ⟨s - j, Finset.mem_Icc.mpr ?_, by ring⟩
    rcases hs0 with rfl | rfl <;> omega
  rw [← Finset.sum_image (sub_right_injective (b := s)).injOn]
  exact (Finset.sum_subset hsub2 fun j _ hj ↦ hf j hj).symm.trans
    (Finset.sum_subset hsub1 fun j _ hj ↦ hf j hj)

private lemma snd_coeff_add_two_of_dvd {Q : Polynomial (DualNumber ℤ)} {F : ℤ⟦X⟧} {n N : ℕ}
    (hN : n + 2 < N)
    (hdvd : (X : (DualNumber ℤ)⟦X⟧) ^ N ∣ (Q : (DualNumber ℤ)⟦X⟧) -
        (-2 * C DualNumber.eps * X ^ 2 * map (TrivSqZeroExt.inlHom ℤ ℤ) F)) :
    (Q.coeff (n + 2)).snd = -2 * coeff n F := by
  have h0 := X_pow_dvd_iff.mp hdvd (n + 2) hN
  rw [map_sub, sub_eq_zero, Polynomial.coeff_coe] at h0
  rw [h0, mul_assoc (-2 * C DualNumber.eps), mul_comm (X ^ 2), ← mul_assoc, coeff_mul_X_pow']
  simp only [le_add_self, ↓reduceIte, Nat.add_sub_cancel]
  rw [← map_ofNat C 2, ← map_neg, ← map_mul, coeff_C_mul, coeff_map]
  change ((-2 * (DualNumber.eps : DualNumber ℤ)) * TrivSqZeroExt.inl (coeff n F)).snd =
    -2 * coeff n F
  rw [DualNumber.snd_mul, TrivSqZeroExt.snd_inl, mul_zero, zero_add]
  change (-2 : ℤ) * coeff n F = -2 * coeff n F; rfl

private lemma dualNumber_int_calc (j : ℤ) :
    (1 + TrivSqZeroExt.inl (3 * j - 2) * (DualNumber.eps : DualNumber ℤ)) -
      (1 + TrivSqZeroExt.inl (-(3 * j)) * DualNumber.eps) +
      2 * DualNumber.eps * (1 - 3 * (j : DualNumber ℤ)) = 0 := by
  rw [show (2 : DualNumber ℤ) = TrivSqZeroExt.inl 2 from rfl,
    show (3 : DualNumber ℤ) = TrivSqZeroExt.inl 3 from rfl,
    show (j : DualNumber ℤ) = TrivSqZeroExt.inl j from rfl]
  ext <;> [simp; (simp; ring)]

private noncomputable def zUnitK : (DualNumber (LaurentPolynomial ℤ))ˣ :=
  let u := TK 1 * liftDual (1 + DualNumber.eps)
  let u_inv := TK (-1) * liftDual (1 - DualNumber.eps)
  have huv : u * u_inv = 1 := by
    dsimp only [u, u_inv]
    rw [mul_mul_mul_comm, ← TK_add, add_neg_cancel, ← map_mul,
      show (1 + (DualNumber.eps : DualNumber ℤ)) * (1 - DualNumber.eps) = 1 from by
        ext <;> simp, map_one]; simp [TK]
  ⟨u, u_inv, huv, mul_comm u u_inv ▸ huv⟩

private lemma zUnitK_val :
    (zUnitK : DualNumber (LaurentPolynomial ℤ)) = TK 1 * liftDual (1 + DualNumber.eps) := rfl

private lemma zUnitK_inv :
    ((zUnitK⁻¹ : (DualNumber (LaurentPolynomial ℤ))ˣ) : DualNumber (LaurentPolynomial ℤ)) =
      TK (-1) * liftDual (1 - DualNumber.eps) := rfl

private lemma zUnitK_zpow (m : ℤ) : (((zUnitK : (DualNumber (LaurentPolynomial ℤ))ˣ) ^ m :
      (DualNumber (LaurentPolynomial ℤ))ˣ) : DualNumber (LaurentPolynomial ℤ)) =
      TK m * liftDual (1 + TrivSqZeroExt.inl m * DualNumber.eps) := by
  have heps : ∀ x y : ℤ, (1 + TrivSqZeroExt.inl x * (DualNumber.eps : DualNumber ℤ)) *
        (1 + TrivSqZeroExt.inl y * DualNumber.eps) =
        1 + TrivSqZeroExt.inl (x + y) * DualNumber.eps := fun x y ↦ by ext <;> [simp; (simp; ring)]
  have hnat : ∀ (s a : ℤ) (k : ℕ),
      (TK s * liftDual (1 + TrivSqZeroExt.inl a * DualNumber.eps)) ^ k =
      TK (k * s) * liftDual (1 + TrivSqZeroExt.inl (k * a) * DualNumber.eps) := by
    intro s a k; induction k with
    | zero => simp [TK]
    | succ k ih => rw [pow_succ, ih, mul_mul_mul_comm, ← TK_add, ← map_mul, heps,
        show (k : ℤ) * s + s = ((k + 1 : ℕ) : ℤ) * s by push_cast; ring,
        show (k : ℤ) * a + a = ((k + 1 : ℕ) : ℤ) * a by push_cast; ring]
  cases m with
  | ofNat k => simpa [zUnitK_val] using hnat 1 1 k
  | negSucc k =>
    rw [Int.negSucc_eq, ← Nat.cast_succ, zpow_neg, ← inv_zpow, zpow_natCast,
      Units.val_pow_eq_pow_val, zUnitK_inv, sub_eq_add_neg,
      show -(DualNumber.eps : DualNumber ℤ) = TrivSqZeroExt.inl (-1) * DualNumber.eps by
        ext <;> simp]
    simpa [Int.negSucc_eq] using hnat (-1) (-1) (k + 1)

private lemma zUnitK_sq : (zUnitK : DualNumber (LaurentPolynomial ℤ)) ^ 2 =
      TK 2 * liftDual (1 + 2 * DualNumber.eps) := by
  simpa [show (2 : DualNumber ℤ) = TrivSqZeroExt.inl 2 from rfl] using zUnitK_zpow 2

private lemma zUnitK_inv_sq :
    ((zUnitK⁻¹ : (DualNumber (LaurentPolynomial ℤ))ˣ) : DualNumber (LaurentPolynomial ℤ)) ^ 2 =
      TK (-2) * liftDual (1 - 2 * DualNumber.eps) := by
  have h := zUnitK_zpow (-(2 : ℕ))
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, inv_zpow', h]; congr 2

private noncomputable def finProdLin {R : Type*} [CommRing R] (N : ℕ) (u : R) (a b : ℕ) :
    Polynomial R := ∏ i ∈ Finset.range N, (1 - Polynomial.C u * Polynomial.X ^ (a * i + b))

private lemma coe_finProdLin {R : Type*} [CommRing R] (N : ℕ) (u : R) (a b : ℕ) :
    ((finProdLin N u a b : Polynomial R) : R⟦X⟧) =
      ∏ i ∈ Finset.range N, (1 - C u * (X : R⟦X⟧) ^ (a * i + b)) := by
  dsimp only [finProdLin]
  simp only [coe_poly_prod, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]

private lemma goodPoly_finProdLin (N : ℕ) (x : DualNumber ℤ) (r : ℤ) (a b : ℕ)
    (hr : -(b : ℤ) ≤ r) : GoodPoly (finProdLin N (TK r * liftDual x) a b) :=
  goodPoly_prod _ _ fun i _ ↦ goodPoly_sub goodPoly_one (goodPoly_C_TK_mul x (by omega))

private noncomputable def quintupleAltLPoly (N : ℕ) :
    Polynomial (DualNumber (LaurentPolynomial ℤ)) := let eps0 : DualNumber ℤ := DualNumber.eps
  (Polynomial.C (TK 1 * liftDual (1 + eps0)) - Polynomial.C (TK 0 * liftDual 1)) *
  finProdLin N (TK 0 * liftDual 1) 1 1 ^ 2 * finProdLin N (TK 1 * liftDual (1 + eps0)) 1 1 *
  finProdLin N (TK (-1) * liftDual (1 - eps0)) 1 1 *
  finProdLin N (TK 2 * liftDual (1 + 2 * eps0)) 2 1 * (Polynomial.C (TK 2 * liftDual 1) -
    Polynomial.C (TK 0 * liftDual (1 - 2 * eps0)) * Polynomial.X) *
  finProdLin N (TK (-2) * liftDual (1 - 2 * eps0)) 2 3

private noncomputable def quintupleAltRPoly (N : ℕ) :
    Polynomial (DualNumber (LaurentPolynomial ℤ)) := let eps0 : DualNumber ℤ := DualNumber.eps
  (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    (Polynomial.C (TK (3 - 3 * k) * liftDual (1 + TrivSqZeroExt.inl (1 - 3 * k) * eps0)) -
     Polynomial.C (TK (2 + 3 * k) * liftDual (1 + TrivSqZeroExt.inl (3 * k) * eps0))) *
    Polynomial.X ^ pentagonal k) * finProdLin N (TK 0 * liftDual 1) 1 1

private noncomputable def quintupleAltLD0 (N : ℕ) : Polynomial (DualNumber ℤ) :=
  let eps0 : DualNumber ℤ := DualNumber.eps
  ((1 + Polynomial.C eps0) * Polynomial.X - 1) * finProdLin N 1 2 2 ^ 2 *
  finProdLin N (1 + eps0) 2 3 * finProdLin N (1 - eps0) 2 1 *
  finProdLin N (1 + 2 * eps0) 4 4 * (2 * Polynomial.C eps0 * Polynomial.X ^ 2) *
  finProdLin N (1 - 2 * eps0) 4 4

private noncomputable def quintupleAltRD0 (N : ℕ) : Polynomial (DualNumber ℤ) :=
  let eps0 : DualNumber ℤ := DualNumber.eps
  (∑ k ∈ Finset.Icc (-(N : ℤ)) N, (Polynomial.C (1 + TrivSqZeroExt.inl (1 - 3 * k) * eps0) *
      Polynomial.X ^ (3 * (1 - k) ^ 2 - 2 * (1 - k)).toNat -
     Polynomial.C (1 + TrivSqZeroExt.inl (3 * k) * eps0) *
      Polynomial.X ^ (3 * (-k) ^ 2 - 2 * (-k)).toNat)) * Polynomial.X ^ 2 * finProdLin N 1 2 2

private lemma eps_mul_finSerLin (N : ℕ) (a : ℤ) (c k : ℕ) :
    (C (DualNumber.eps : DualNumber ℤ) : (DualNumber ℤ)⟦X⟧) *
      ∏ i ∈ Finset.range N, (1 - (1 + (a : (DualNumber ℤ)⟦X⟧) * C DualNumber.eps) *
        X ^ (c * i + k)) =
    C DualNumber.eps * ∏ i ∈ Finset.range N, (1 - X ^ (c * i + k)) := by
  simpa using eps_mul_prod_one_sub (C (DualNumber.eps : DualNumber ℤ) : (DualNumber ℤ)⟦X⟧)
    (by rw [← map_mul, DualNumber.eps_mul_eps, map_zero]) (Finset.range N)
    (fun _ ↦ (a : (DualNumber ℤ)⟦X⟧)) (fun i ↦ X ^ (c * i + k))

private lemma quintupleAltPoly_good_and_dvd (N : ℕ) :
    GoodPoly (quintupleAltLPoly N) ∧ GoodPoly (quintupleAltRPoly N) ∧
      ∀ m < N, (quintupleAltLPoly N - quintupleAltRPoly N).coeff m = 0 := by
  let K := DualNumber (LaurentPolynomial ℤ)
  let : TopologicalSpace K := ⊥; have : DiscreteTopology K := ⟨rfl⟩
  let eps0 : DualNumber ℤ := DualNumber.eps
  have hL_good : GoodPoly (quintupleAltLPoly N) := by
    dsimp only [quintupleAltLPoly]
    refine goodPoly_mul (goodPoly_mul (goodPoly_mul (goodPoly_mul (goodPoly_mul (goodPoly_mul ?_ ?_)
      ?_) ?_) ?_) ?_) ?_
    · simpa using goodPoly_sub (goodPoly_C_TK_mul (1 + eps0) (m := 0) (by omega))
        (goodPoly_C_TK_mul 1 (m := 0) (by omega))
    · rw [sq]; exact goodPoly_mul (goodPoly_finProdLin N 1 0 1 1 (by omega))
        (goodPoly_finProdLin N 1 0 1 1 (by omega))
    · exact goodPoly_finProdLin N (1 + eps0) 1 1 1 (by omega)
    · exact goodPoly_finProdLin N (1 - eps0) (-1) 1 1 (by omega)
    · exact goodPoly_finProdLin N (1 + 2 * eps0) 2 2 1 (by omega)
    · simpa using goodPoly_sub (goodPoly_C_TK_mul 1 (m := 0) (by omega))
        (goodPoly_C_TK_mul (1 - 2 * eps0) (m := 1) (by omega))
    · exact goodPoly_finProdLin N (1 - 2 * eps0) (-2) 2 3 (by omega)
  have hR_good : GoodPoly (quintupleAltRPoly N) := by
    dsimp only [quintupleAltRPoly]
    refine goodPoly_mul (goodPoly_sum _ _ fun k _ ↦ ?_)
      (goodPoly_finProdLin N 1 0 1 1 (by omega))
    have hp := two_mul_natCast_pentagonal k; rw [sub_mul]
    exact goodPoly_sub (goodPoly_C_TK_mul _ (by nlinarith)) (goodPoly_C_TK_mul _ (by nlinarith))
  have hTK0 : TK 0 * liftDual 1 = 1 := by simp [TK]
  have hself : ∀ a : K⟦X⟧, (X : K⟦X⟧) ^ N ∣ a - a := fun a ↦ by rw [sub_self]; exact dvd_zero _
  have hdvd_LR : (X : K⟦X⟧) ^ N ∣ (quintupleAltLPoly N : K⟦X⟧) - (quintupleAltRPoly N : K⟦X⟧) := by
    let sInf (u : K) (a b : ℕ) : K⟦X⟧ := ∏' i : ℕ, (1 - C u * (X : K⟦X⟧) ^ (a * i + b))
    let sFin (u : K) (a b : ℕ) : K⟦X⟧ :=
      ∏ i ∈ Finset.range N, (1 - C u * (X : K⟦X⟧) ^ (a * i + b))
    have hd : ∀ (u : K) (a b : ℕ), 1 ≤ a → 1 ≤ b → (X : K⟦X⟧) ^ N ∣ sInf u a b - sFin u a b :=
      fun u _ _ ha hb ↦ X_pow_dvd_tprod_sub_prod_range_lin u ha hb N
    have hqtp := congrArg (· * (C (TK 2) * pentagonalSeries K)) (quintuple_product zUnitK)
    have hP_dvd : (X : K⟦X⟧) ^ N ∣ pentagonalSeries K - sFin 1 1 1 := by
      have h := X_pow_dvd_expand_pentagonalSeries K le_rfl N
      rw [expand_one, AlgHom.id_apply] at h; simpa only [sFin, map_one, one_mul] using h
    have hL_dvd : (X : K⟦X⟧) ^ N ∣
        ((C (zUnitK : K) - 1) * pentagonalSeries K * sInf (zUnitK : K) 1 1 *
          sInf ((zUnitK⁻¹ : Kˣ) : K) 1 1 * sInf ((zUnitK : K) ^ 2) 2 1 *
          sInf (((zUnitK⁻¹ : Kˣ) : K) ^ 2) 2 1) * (C (TK 2) * pentagonalSeries K) -
          (quintupleAltLPoly N : K⟦X⟧) := by
      have hF4 : C (TK 2) * (1 - C (((zUnitK⁻¹ : Kˣ) : K) ^ 2) * (X : K⟦X⟧)) =
          C (TK 2 * liftDual 1) - C (TK 0 * liftDual (1 - 2 * eps0)) * X := by
        rw [zUnitK_inv_sq, mul_sub, mul_one, ← mul_assoc, ← map_mul, ← mul_assoc, ← TK_add]
        simp [TK]; rfl
      have hL_rw : ((C (zUnitK : K) - 1) * pentagonalSeries K * sInf (zUnitK : K) 1 1 *
            sInf ((zUnitK⁻¹ : Kˣ) : K) 1 1 * sInf ((zUnitK : K) ^ 2) 2 1 *
            sInf (((zUnitK⁻¹ : Kˣ) : K) ^ 2) 2 1) * (C (TK 2) * pentagonalSeries K) =
          (C (zUnitK : K) - 1) * pentagonalSeries K ^ 2 * sInf (zUnitK : K) 1 1 *
            sInf ((zUnitK⁻¹ : Kˣ) : K) 1 1 * sInf ((zUnitK : K) ^ 2) 2 1 *
            (C (TK 2 * liftDual 1) - C (TK 0 * liftDual (1 - 2 * eps0)) * X) *
            sInf (((zUnitK⁻¹ : Kˣ) : K) ^ 2) 2 3 := by
        dsimp only [sInf]; simp_rw [one_mul]
        rw [tprod_one_sub_odd_split (((zUnitK⁻¹ : Kˣ) : K) ^ 2), ← hF4]; ring
      have hLp_rw : (quintupleAltLPoly N : K⟦X⟧) = (C (zUnitK : K) - 1) * sFin 1 1 1 ^ 2 *
          sFin (zUnitK : K) 1 1 * sFin ((zUnitK⁻¹ : Kˣ) : K) 1 1 * sFin ((zUnitK : K) ^ 2) 2 1 *
          (C (TK 2 * liftDual 1) - C (TK 0 * liftDual (1 - 2 * eps0)) * X) *
          sFin (((zUnitK⁻¹ : Kˣ) : K) ^ 2) 2 3 := by
        dsimp only [quintupleAltLPoly, sFin, eps0]
        rw [zUnitK_val.symm, zUnitK_inv.symm, zUnitK_sq.symm, zUnitK_inv_sq.symm, hTK0]
        simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_pow, coe_finProdLin,
          Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X, map_one, one_mul]
      rw [hL_rw, hLp_rw]
      have h1 := X_pow_dvd_mul_sub_mul (hself (C (zUnitK : K) - 1)) (X_pow_dvd_sq_sub_sq hP_dvd)
      have h2 := X_pow_dvd_mul_sub_mul h1 (hd (zUnitK : K) 1 1 le_rfl le_rfl)
      have h3 := X_pow_dvd_mul_sub_mul h2 (hd ((zUnitK⁻¹ : Kˣ) : K) 1 1 le_rfl le_rfl)
      have h4 := X_pow_dvd_mul_sub_mul h3 (hd ((zUnitK : K) ^ 2) 2 1 (by decide) le_rfl)
      have h5 := X_pow_dvd_mul_sub_mul h4
        (hself (C (TK 2 * liftDual 1) - C (TK 0 * liftDual (1 - 2 * eps0)) * X))
      exact X_pow_dvd_mul_sub_mul h5
        (hd (((zUnitK⁻¹ : Kˣ) : K) ^ 2) 2 3 (by decide) (by decide))
    have hR_dvd : (X : K⟦X⟧) ^ N ∣ (∑' k : ℤ, ((((zUnitK⁻¹ : Kˣ) ^ (3 * k - 1) : Kˣ) : K) -
          (((zUnitK : Kˣ) ^ (3 * k) : Kˣ) : K)) • (X : K⟦X⟧) ^ pentagonal k) *
          (C (TK 2) * pentagonalSeries K) - (quintupleAltRPoly N : K⟦X⟧) := by
      have hsum_dvd : (X : K⟦X⟧) ^ N ∣ (∑' k : ℤ, ((((zUnitK⁻¹ : Kˣ) ^ (3 * k - 1) : Kˣ) : K) -
            (((zUnitK : Kˣ) ^ (3 * k) : Kˣ) : K)) • (X : K⟦X⟧) ^ pentagonal k) * C (TK 2) -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            (C (TK (3 - 3 * k) * liftDual (1 + TrivSqZeroExt.inl (1 - 3 * k) * eps0)) -
             C (TK (2 + 3 * k) * liftDual (1 + TrivSqZeroExt.inl (3 * k) * eps0))) *
            (X : K⟦X⟧) ^ pentagonal k := by
        set cR : ℤ → K := fun k ↦ (((zUnitK⁻¹ : Kˣ) ^ (3 * k - 1) : Kˣ) : K) -
          (((zUnitK : Kˣ) ^ (3 * k) : Kˣ) : K)
        have hzero_base : ∀ b : ℕ, ∀ k ∉ Finset.Icc (-(b + 1 : ℤ)) (b + 1),
            coeff b (cR k • (X : K⟦X⟧) ^ pentagonal k) = 0 := fun b k hk ↦ by
          rw [Finset.mem_Icc] at hk; have hp := two_mul_natCast_pentagonal k
          have hlt2 : 2 * (b : ℤ) < 2 * (pentagonal k : ℤ) := by
            rw [hp]; rcases not_and_or.mp hk with h | h <;> nlinarith
          simp [smul_eq_C_mul, show b ≠ pentagonal k by omega]
        have hzero : ∀ b : ℕ, ∀ k ∉ Finset.Icc (-(b + 1 : ℤ)) (b + 1),
            coeff b ((cR k • (X : K⟦X⟧) ^ pentagonal k) * C (TK 2)) = 0 := fun b k hk ↦ by
          rw [mul_comm _ (C (TK 2)), coeff_C_mul, hzero_base b k hk, mul_zero]
        have hsum_K : HasSum (fun k : ℤ ↦ cR k • (X : K⟦X⟧) ^ pentagonal k)
            (∑' k : ℤ, cR k • (X : K⟦X⟧) ^ pentagonal k) := by
          refine Summable.hasSum ?_; rw [WithPiTopology.summable_iff_summable_coeff]; intro e
          exact summable_of_ne_finset_zero (s := Finset.Icc (-(e + 1 : ℤ)) (e + 1))
            fun k hk ↦ hzero_base e k hk
        rw [X_pow_dvd_iff]; intro m hm
        have hcoeff_tsum : coeff m ((∑' k : ℤ, cR k • (X : K⟦X⟧) ^ pentagonal k) * C (TK 2)) =
            ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
              coeff m ((cR k • (X : K⟦X⟧) ^ pentagonal k) * C (TK 2)) :=
          ((WithPiTopology.hasSum_iff_hasSum_coeff K).mp (hsum_K.mul_right (C (TK 2))) m).unique
            (hasSum_sum_of_ne_finset_zero fun k hk ↦ hzero m k fun hm' ↦ hk (by
              rw [Finset.mem_Icc] at hm' ⊢; omega))
        rw [map_sub, hcoeff_tsum, map_sum, sub_eq_zero]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hz1 : (((zUnitK⁻¹ : Kˣ) ^ (3 * k - 1) : Kˣ) : K) * TK 2 =
            TK (3 - 3 * k) * liftDual (1 + TrivSqZeroExt.inl (1 - 3 * k) * eps0) := by
          rw [inv_zpow, ← zpow_neg, show -(3 * k - 1) = 1 - 3 * k by ring,
            zUnitK_zpow (1 - 3 * k), mul_right_comm, ← TK_add]; congr 2; ring
        have hz2 : (((zUnitK : Kˣ) ^ (3 * k) : Kˣ) : K) * TK 2 =
            TK (2 + 3 * k) * liftDual (1 + TrivSqZeroExt.inl (3 * k) * eps0) := by
          rw [zUnitK_zpow (3 * k), mul_right_comm, ← TK_add]; congr 2; ring
        congr 1; rw [smul_eq_C_mul, mul_right_comm _ ((X : K⟦X⟧) ^ pentagonal k), ← map_mul,
          sub_mul, hz1, hz2, map_sub]
      rw [show (quintupleAltRPoly N : K⟦X⟧) = (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            (C (TK (3 - 3 * k) * liftDual (1 + TrivSqZeroExt.inl (1 - 3 * k) * eps0)) -
             C (TK (2 + 3 * k) * liftDual (1 + TrivSqZeroExt.inl (3 * k) * eps0))) *
            (X : K⟦X⟧) ^ pentagonal k) * sFin 1 1 1 from by
          dsimp only [quintupleAltRPoly, sFin, eps0]; rw [hTK0]
          simp only [Polynomial.coe_mul, coe_poly_sum, Polynomial.coe_sub, coe_finProdLin,
            Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, map_one, one_mul],
        ← mul_assoc _ (C (TK 2)) (pentagonalSeries K)]
      exact X_pow_dvd_mul_sub_mul hsum_dvd hP_dvd
    dsimp only [sInf] at hL_dvd; simp_rw [one_mul] at hL_dvd; rw [hqtp] at hL_dvd
    simpa only [sub_sub_sub_cancel_left] using dvd_sub hR_dvd hL_dvd
  exact ⟨hL_good, hR_good, fun m hm ↦ by
    have h0 := X_pow_dvd_iff.mp hdvd_LR m hm; simpa [map_sub, sub_eq_zero] using h0⟩

private lemma eval_finProdLin_liftDual (N : ℕ) (x : DualNumber ℤ) (r : ℤ) (g a b : ℕ)
    (hr : ∀ i, 0 ≤ r + 2 * ((a * i + b : ℕ) : ℤ))
    (hf : ∀ i, (r + 2 * ((a * i + b : ℕ) : ℤ)).toNat = 2 * g * i + (r + 2 * (b : ℤ)).toNat)
    (ha : g = a) :
    (finProdLin N (TK r * liftDual x) a b).eval (TK 2) =
      ((finProdLin N x (2 * g) (r + 2 * (b : ℤ)).toNat).map liftDual).eval (TK 1) := by
  dsimp only [finProdLin]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1; rw [TK_pow, TK_pow, mul_one, mul_comm (TK r), mul_assoc, ← TK_add, ← hf i,
    Int.toNat_of_nonneg (hr i)]
  congr 2; subst ha; push_cast; ring

private lemma quintupleAltPoly_eval_eq (N : ℕ) :
    (quintupleAltLPoly N).eval (TK 2) = ((quintupleAltLD0 N).map liftDual).eval (TK 1) ∧
      (quintupleAltRPoly N).eval (TK 2) = ((quintupleAltRD0 N).map liftDual).eval (TK 1) := by
  let D0 := DualNumber ℤ
  have hA : (finProdLin N (TK 0 * liftDual 1) 1 1).eval (TK 2) =
      ((finProdLin N (1 : D0) 2 2).map liftDual).eval (TK 1) :=
    eval_finProdLin_liftDual N 1 0 1 1 1 (fun _ ↦ by omega) (fun _ ↦ by omega) rfl
  constructor
  · have hF0 : (Polynomial.C (TK 1 * liftDual (1 + DualNumber.eps)) -
        Polynomial.C (TK 0 * liftDual 1)).eval (TK 2) =
        (((1 + Polynomial.C (DualNumber.eps : D0)) * Polynomial.X - 1).map liftDual).eval
          (TK 1) := by simp [TK]; ring
    have hF4 : (Polynomial.C (TK 2 * liftDual 1) -
        Polynomial.C (TK 0 * liftDual (1 - 2 * DualNumber.eps)) * Polynomial.X).eval (TK 2) =
        ((2 * Polynomial.C (DualNumber.eps : D0) * Polynomial.X ^ 2).map liftDual).eval (TK 1) := by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.eval_pow, Polynomial.eval_ofNat, TK_pow, mul_one,
        Nat.cast_ofNat, show TK 0 = 1 from rfl, one_mul, map_one]
      have hsub : liftDual 1 - liftDual (1 - 2 * DualNumber.eps) = 2 * liftDual DualNumber.eps := by
        rw [← map_sub, sub_sub_cancel, map_mul, map_ofNat]
      rw [show TK 2 - liftDual (1 - 2 * DualNumber.eps) * TK 2 =
          TK 2 * (liftDual 1 - liftDual (1 - 2 * DualNumber.eps)) by rw [map_one]; ring, hsub]
      ring
    have hB : (finProdLin N (TK 1 * liftDual (1 + DualNumber.eps)) 1 1).eval (TK 2) =
        ((finProdLin N (1 + DualNumber.eps : D0) 2 3).map liftDual).eval (TK 1) :=
      eval_finProdLin_liftDual N (1 + DualNumber.eps) 1 1 1 1
        (fun _ ↦ by omega) (fun _ ↦ by omega) rfl
    have hC : (finProdLin N (TK (-1) * liftDual (1 - DualNumber.eps)) 1 1).eval (TK 2) =
        ((finProdLin N (1 - DualNumber.eps : D0) 2 1).map liftDual).eval (TK 1) :=
      eval_finProdLin_liftDual N (1 - DualNumber.eps) (-1) 1 1 1
        (fun _ ↦ by omega) (fun _ ↦ by omega) rfl
    have hD : (finProdLin N (TK 2 * liftDual (1 + 2 * DualNumber.eps)) 2 1).eval (TK 2) =
        ((finProdLin N (1 + 2 * DualNumber.eps : D0) 4 4).map liftDual).eval (TK 1) :=
      eval_finProdLin_liftDual N (1 + 2 * DualNumber.eps) 2 2 2 1
        (fun _ ↦ by omega) (fun _ ↦ by omega) rfl
    have hE : (finProdLin N (TK (-2) * liftDual (1 - 2 * DualNumber.eps)) 2 3).eval (TK 2) =
        ((finProdLin N (1 - 2 * DualNumber.eps : D0) 4 4).map liftDual).eval (TK 1) :=
      eval_finProdLin_liftDual N (1 - 2 * DualNumber.eps) (-2) 2 2 3
        (fun _ ↦ by omega) (fun _ ↦ by omega) rfl
    dsimp only [quintupleAltLPoly, quintupleAltLD0]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.map_mul, Polynomial.map_pow,
      hF0, hF4, hA, hB, hC, hD, hE]
  · dsimp only [quintupleAltRPoly, quintupleAltRD0]
    simp only [Polynomial.eval_mul, Polynomial.map_mul]; rw [hA]; congr 1
    rw [eval_poly_sum, Polynomial.map_sum, eval_poly_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, TK_pow, mul_one]
    have hp := two_mul_natCast_pentagonal k
    have hn1 := Int.toNat_of_nonneg (quadY_nonneg (1 - k))
    have hn2 := Int.toNat_of_nonneg (quadY_nonneg (-k))
    have he1 : 3 - 3 * k + (pentagonal k : ℤ) * 2 =
        (((3 * (1 - k) ^ 2 - 2 * (1 - k)).toNat + 2 : ℕ) : ℤ) := by zify; rw [hn1]; linarith
    have he2 : 2 + 3 * k + (pentagonal k : ℤ) * 2 =
        (((3 * (-k) ^ 2 - 2 * (-k)).toNat + 2 : ℕ) : ℤ) := by zify; rw [hn2]; linarith
    rw [sub_mul, sub_mul, mul_assoc (TK (3 - 3 * k)), mul_comm (liftDual _),
      ← mul_assoc (TK (3 - 3 * k)), ← TK_add, he1, mul_assoc (TK (2 + 3 * k)),
      mul_comm (liftDual _), ← mul_assoc (TK (2 + 3 * k)), ← TK_add, he2,
      mul_assoc (liftDual _), ← TK_add, mul_comm (liftDual _),
      mul_assoc (liftDual _), ← TK_add, mul_comm (liftDual _)]
    push_cast; rfl

private lemma quadY_gt_of_abs_ge {N m : ℕ} (hmN : m + 2 < N) {j : ℤ}
    (hj : ¬(-((N - 1 : ℕ) : ℤ) ≤ j ∧ j ≤ (N - 1 : ℕ))) : (3 * j ^ 2 - 2 * j).toNat ≠ m := by
  have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
  rw [hN1] at hj; have hnn := Int.toNat_of_nonneg (quadY_nonneg j)
  intro heq; have hjm : 3 * j ^ 2 - 2 * j = (m : ℤ) := by rw [← heq, hnn]
  rcases not_and_or.mp hj with hlt | hgt
  · have hpos1 : (0 : ℤ) ≤ (-j - N) * (3 * (-j) + 3 * N + 2) := mul_nonneg (by omega) (by omega)
    have hpos2 : (0 : ℤ) ≤ 3 * ((N : ℤ) - 1) * N := mul_nonneg (by omega) (by omega); linarith
  · have hpos1 : (0 : ℤ) ≤ (j - N) * (3 * j + 3 * N - 2) := mul_nonneg (by omega) (by omega)
    have hpos2 : (0 : ℤ) ≤ 3 * ((N : ℤ) - 1) * N := mul_nonneg (by omega) (by omega); linarith

private lemma quintupleAltD0_dvd (N : ℕ) (hN : 1 ≤ N) : ((X : (DualNumber ℤ)⟦X⟧) ^ N ∣
      (quintupleAltLD0 N : (DualNumber ℤ)⟦X⟧) -
        (-2 * C DualNumber.eps * X ^ 2 * map (TrivSqZeroExt.inlHom ℤ ℤ)
          (pentagonalSeries ℤ ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2))) ∧
    ((X : (DualNumber ℤ)⟦X⟧) ^ N ∣ (quintupleAltRD0 N : (DualNumber ℤ)⟦X⟧) -
        (-2 * C DualNumber.eps * X ^ 2 * map (TrivSqZeroExt.inlHom ℤ ℤ)
          (quintupleAltSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)))) := by
  let D0 := DualNumber ℤ; let : TopologicalSpace D0 := ⊥; have : DiscreteTopology D0 := ⟨rfl⟩
  let eps0 : D0 := DualNumber.eps; have heps0_sq : eps0 * eps0 = 0 := DualNumber.eps_mul_eps
  let pFin (u : D0⟦X⟧) (a b : ℕ) : D0⟦X⟧ :=
    ∏ i ∈ Finset.range N, (1 - u * (X : D0⟦X⟧) ^ (a * i + b))
  have hd_e2 : (X : D0⟦X⟧) ^ N ∣ pFin 1 2 2 - expand 2 (NeZero.ne 2) (pentagonalSeries D0) :=
    dvd_neg.mp (by simpa only [pFin, one_mul, neg_sub] using
      X_pow_dvd_expand_pentagonalSeries D0 (by decide : 1 ≤ 2) N)
  constructor
  · have hceps_sq : (C eps0 : D0⟦X⟧) * C eps0 = 0 := by rw [← map_mul, heps0_sq, map_zero]
    have hcoe_fin : ∀ (u : D0) (a b : ℕ),
        ((finProdLin N u a b : Polynomial D0) : D0⟦X⟧) = pFin (C u) a b :=
      fun u a b ↦ coe_finProdLin N u a b
    have hcoe2 : ((2 : Polynomial D0) : D0⟦X⟧) = 2 := by
      rw [← one_add_one_eq_two, Polynomial.coe_add, Polynomial.coe_one, one_add_one_eq_two]
    have hL_ps : (quintupleAltLD0 N : D0⟦X⟧) = -2 * C eps0 * X ^ 2 *
          ((1 - X) * pFin 1 2 3) * pFin 1 2 1 * pFin 1 2 2 ^ 2 * pFin 1 4 4 ^ 2 := by
      dsimp only [quintupleAltLD0, eps0]
      simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_pow,
        hcoe_fin, Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X, hcoe2, map_add, map_sub,
        map_mul, map_one, map_ofNat]
      exact eps_prod_four_eq (2 : D0⟦X⟧) (C (DualNumber.eps : D0) : D0⟦X⟧) X
        (pFin 1 2 2) (pFin 1 2 3) (pFin 1 2 1) (pFin 1 4 4)
        (pFin (1 + C DualNumber.eps) 2 3) (pFin (1 - C DualNumber.eps) 2 1)
        (pFin (1 + 2 * C DualNumber.eps) 4 4) (pFin (1 - 2 * C DualNumber.eps) 4 4) hceps_sq
        (by simpa only [pFin, Int.cast_one, one_mul] using eps_mul_finSerLin N 1 2 3)
        (by simpa only [pFin, Int.cast_neg, Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg]
          using eps_mul_finSerLin N (-1) 2 1)
        (by simpa only [pFin, Int.cast_ofNat, one_mul] using eps_mul_finSerLin N 2 4 4)
        (by simpa only [pFin, Int.cast_neg, Int.cast_ofNat, neg_mul, ← sub_eq_add_neg, one_mul]
          using eps_mul_finSerLin N (-2) 4 4)
    have hd_odd1 : (X : D0⟦X⟧) ^ N ∣
        (1 - X) * pFin 1 2 3 - ∏' i : ℕ, (1 - (X : D0⟦X⟧) ^ (2 * i + 1)) := by
      have hsp := tprod_one_sub_odd_split (1 : D0)
      simp only [map_one, one_mul] at hsp; rw [hsp, ← mul_sub]
      have hsub : (X : D0⟦X⟧) ^ N ∣
          pFin 1 2 3 - ∏' i : ℕ, (1 - (X : D0⟦X⟧) ^ (2 * i + 3)) :=
        dvd_neg.mp (by
          simpa only [pFin, neg_sub, map_one, one_mul] using
            X_pow_dvd_tprod_sub_prod_range_lin (1 : D0) (by decide : 1 ≤ 2) (by decide : 1 ≤ 3) N)
      exact dvd_mul_of_dvd_right hsub _
    have hd_odd2 : (X : D0⟦X⟧) ^ N ∣
        pFin 1 2 1 - ∏' i : ℕ, (1 - (X : D0⟦X⟧) ^ (2 * i + 1)) :=
      dvd_neg.mp (by simpa only [pFin, neg_sub, map_one, one_mul] using
        X_pow_dvd_tprod_sub_prod_range_lin (1 : D0) (by decide : 1 ≤ 2) le_rfl N)
    have hd_e4 : (X : D0⟦X⟧) ^ N ∣ pFin 1 4 4 - expand 4 (NeZero.ne 4) (pentagonalSeries D0) :=
      dvd_neg.mp (by simpa only [pFin, one_mul, neg_sub] using
        X_pow_dvd_expand_pentagonalSeries D0 (by decide : 1 ≤ 4) N)
    have hprod_id :
        -2 * C eps0 * X ^ 2 * (∏' i : ℕ, (1 - (X : D0⟦X⟧) ^ (2 * i + 1))) *
          (∏' i : ℕ, (1 - (X : D0⟦X⟧) ^ (2 * i + 1))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries D0) ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries D0) ^ 2 = -2 * C eps0 * X ^ 2 *
          map (TrivSqZeroExt.inlHom ℤ ℤ)
            (pentagonalSeries ℤ ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2) := by
      simp only [map_mul, map_pow, map_expand, map_pentagonalSeries]
      rw [show -2 * C eps0 * X ^ 2 * (∏' i : ℕ, (1 - (X : D0⟦X⟧) ^ (2 * i + 1))) *
            (∏' i : ℕ, (1 - (X : D0⟦X⟧) ^ (2 * i + 1))) *
            expand 2 (NeZero.ne 2) (pentagonalSeries D0) ^ 2 *
            expand 4 (NeZero.ne 4) (pentagonalSeries D0) ^ 2 =
          -2 * C eps0 * X ^ 2 *
            (((∏' i : ℕ, (1 - (X : D0⟦X⟧) ^ (2 * i + 1))) *
              expand 2 (NeZero.ne 2) (pentagonalSeries D0)) ^ 2 *
              expand 4 (NeZero.ne 4) (pentagonalSeries D0) ^ 2) by ring,
        tprod_one_sub_odd_mul_expand_two (R := D0)]
    have hself0 : (X : D0⟦X⟧) ^ N ∣ (-2 * C eps0 * X ^ 2) - (-2 * C eps0 * X ^ 2) := by
      rw [sub_self]; exact dvd_zero _
    have h1 := X_pow_dvd_mul_sub_mul hself0 hd_odd1; have h2 := X_pow_dvd_mul_sub_mul h1 hd_odd2
    have h3 := X_pow_dvd_mul_sub_mul h2 (X_pow_dvd_sq_sub_sq hd_e2)
    have h4 := X_pow_dvd_mul_sub_mul h3 (X_pow_dvd_sq_sub_sq hd_e4)
    rw [hL_ps, ← hprod_id]; exact h4
  · have hsum_dvd : (X : D0⟦X⟧) ^ N ∣
        (∑ k ∈ Finset.Icc (-(N : ℤ)) N, (C (1 + TrivSqZeroExt.inl (1 - 3 * k) * eps0) *
            (X : D0⟦X⟧) ^ (3 * (1 - k) ^ 2 - 2 * (1 - k)).toNat -
           C (1 + TrivSqZeroExt.inl (3 * k) * eps0) *
            (X : D0⟦X⟧) ^ (3 * (-k) ^ 2 - 2 * (-k)).toNat)) * X ^ 2 -
        (-2 * C eps0 * X ^ 2 * quintupleAltSeries D0) := by
      rw [neg_mul, neg_mul, neg_mul, sub_neg_eq_add, X_pow_dvd_iff]; intro d hd; rw [map_add]
      rcases lt_or_ge d 2 with hd2 | hd2
      · rw [coeff_mul_X_pow', ite_eq_right (by omega), zero_add, mul_assoc (2 * C eps0),
          mul_comm (X ^ 2), ← mul_assoc, coeff_mul_X_pow', ite_eq_right (by omega)]
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 2 := ⟨d - 2, by omega⟩
        rw [coeff_mul_X_pow']; simp only [le_add_self, ↓reduceIte, Nat.add_sub_cancel]
        rw [mul_assoc (2 * C eps0), mul_comm (X ^ 2), ← mul_assoc, coeff_mul_X_pow']
        simp only [le_add_self, ↓reduceIte, Nat.add_sub_cancel]
        rw [← map_ofNat C 2, ← map_mul, coeff_C_mul, map_sum]; simp_rw [map_sub]
        rw [Finset.sum_sub_distrib]
        have hm_bnd : ∀ j : ℤ, j ∉ Finset.Icc (-((N - 1 : ℕ) : ℤ)) (N - 1 : ℕ) →
            (3 * j ^ 2 - 2 * j).toNat ≠ m :=
          fun j hj ↦ quadY_gt_of_abs_ge hd (Finset.mem_Icc.not.mp hj)
        have hs1 := sum_Icc_sub_eq N hN 1 (Or.inr rfl)
          (fun j ↦ coeff m (C (1 + TrivSqZeroExt.inl (3 * j - 2) * eps0) *
            (X : D0⟦X⟧) ^ (3 * j ^ 2 - 2 * j).toNat))
          fun j hj ↦ by rw [coeff_C_mul_X_pow, ite_eq_right (hm_bnd j hj).symm]
        simp only [show ∀ k : ℤ, 3 * (1 - k) - 2 = 1 - 3 * k from fun k ↦ by ring] at hs1
        have hs2 := sum_Icc_sub_eq N hN 0 (Or.inl rfl)
          (fun j ↦ coeff m (C (1 + TrivSqZeroExt.inl (-3 * j) * eps0) *
            (X : D0⟦X⟧) ^ (3 * j ^ 2 - 2 * j).toNat))
          fun j hj ↦ by rw [coeff_C_mul_X_pow, ite_eq_right (hm_bnd j hj).symm]
        simp only [zero_sub, mul_neg, neg_mul, neg_neg] at hs2
        simp_rw [show ∀ x : ℤ, -(2 * x) = 2 * -x from fun x ↦ by ring] at hs2
        rw [hs1, hs2, ← Finset.sum_sub_distrib]
        by_cases hex : ∃ j : ℤ, (3 * j ^ 2 - 2 * j).toNat = m
        · obtain ⟨j, hj⟩ := hex
          have hj_mem : j ∈ Finset.Icc (-(N : ℤ)) N := by
            by_contra hnot
            exact hm_bnd j (fun h ↦ hnot (Finset.mem_Icc.mpr (by
              rw [Finset.mem_Icc] at h; omega))) hj
          rw [Finset.sum_eq_single j]
          · rw [← hj, coeff_quintupleAltSeries_quad]
            simp only [coeff_C_mul_X_pow, ↓reduceIte]; exact dualNumber_int_calc j
          · intro j' _ hj'
            simp only [coeff_C_mul_X_pow]
            split_ifs with h1
            · exact absurd (quadY_injective (h1.symm.trans hj.symm)) hj'
            · simp
          · exact fun hnot ↦ absurd hj_mem hnot
        · push Not at hex; rw [coeff_quintupleAltSeries_eq_zero D0 hex, mul_zero, add_zero]
          exact Finset.sum_eq_zero fun j _ ↦ by
            simp only [coeff_C_mul_X_pow, (hex j).symm, ↓reduceIte, sub_self]
    rw [show (quintupleAltRD0 N : D0⟦X⟧) = (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (C (1 + TrivSqZeroExt.inl (1 - 3 * k) * eps0) *
            (X : D0⟦X⟧) ^ (3 * (1 - k) ^ 2 - 2 * (1 - k)).toNat -
           C (1 + TrivSqZeroExt.inl (3 * k) * eps0) *
            (X : D0⟦X⟧) ^ (3 * (-k) ^ 2 - 2 * (-k)).toNat)) * X ^ 2 * pFin 1 2 2 from by
        dsimp only [quintupleAltRD0, pFin]
        simp only [Polynomial.coe_mul, coe_poly_sum, Polynomial.coe_sub, coe_finProdLin,
          Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, map_one,
          one_mul]; rfl, show -2 * C eps0 * X ^ 2 * map (TrivSqZeroExt.inlHom ℤ ℤ)
          (quintupleAltSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) =
        (-2 * C eps0 * X ^ 2 * quintupleAltSeries D0) *
          expand 2 (NeZero.ne 2) (pentagonalSeries D0) from by
        simp only [map_mul, map_expand, map_quintupleAltSeries, map_pentagonalSeries]; ring]
    exact X_pow_dvd_mul_sub_mul hsum_dvd hd_e2

private lemma quintupleAltSeries_mul_expand_two_int :
    quintupleAltSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) =
      pentagonalSeries ℤ ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2 := by
  ext n; obtain ⟨hL_good, hR_good, hlow⟩ := quintupleAltPoly_good_and_dvd (n + 3)
  have heval_eq : ((quintupleAltLPoly (n + 3)).eval (TK 2)).snd.coeff ((n + 2 : ℕ) : ℤ) =
      ((quintupleAltRPoly (n + 3)).eval (TK 2)).snd.coeff ((n + 2 : ℕ) : ℤ) := by
    have h0 := snd_coeff_eval_eq_zero_of_goodPoly (goodPoly_sub hL_good hR_good) hlow
      (d := ((n + 2 : ℕ) : ℤ)) (by omega)
    rw [Polynomial.eval_sub, TrivSqZeroExt.snd_sub] at h0; exact sub_eq_zero.mp h0
  obtain ⟨hL_eval, hR_eval⟩ := quintupleAltPoly_eval_eq (n + 3)
  rw [hL_eval, hR_eval, snd_coeff_eval_map_liftDual, snd_coeff_eval_map_liftDual] at heval_eq
  obtain ⟨hL_dvd, hR_dvd⟩ := quintupleAltD0_dvd (n + 3) (by omega)
  rw [snd_coeff_add_two_of_dvd (by omega) hL_dvd,
    snd_coeff_add_two_of_dvd (by omega) hR_dvd] at heval_eq
  exact (mul_left_cancel₀ (by norm_num : (-2 : ℤ) ≠ 0) heval_eq).symm

/-- Alternating differential specialization of Watson's quintuple product identity:
$Q_A(X) (X^2; X^2)_\infty = (X; X)_\infty^2 (X^4; X^4)_\infty^2$ over any commutative ring `R`.
-/
theorem quintupleAltSeries_mul_expand_two (R : Type*) [CommRing R] :
    quintupleAltSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 := by
  have h := congrArg (map (Int.castRingHom R)) quintupleAltSeries_mul_expand_two_int
  simpa only [map_mul, map_pow, map_expand, map_quintupleAltSeries,
    map_pentagonalSeries] using h

/-- Product factorization of $(X; X)_\infty^2 (X^2; X^2)_\infty^4$ via Watson's quintuple
specializations: $Q_A(X) Q_1(X^2) = (X; X)_\infty^2 (X^2; X^2)_\infty^4$. -/
theorem quintupleAltSeries_mul_expand_two_quintupleOneSeries (R : Type*) [CommRing R] :
    quintupleAltSeries R * expand 2 (NeZero.ne 2) (quintupleOneSeries R) =
      pentagonalSeries R ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 := by
  set P := pentagonalSeries R
  set P2 := expand 2 (NeZero.ne 2) P
  set P4 := expand 4 (NeZero.ne 4) P
  refine ((isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul
    ((isUnit_expand_pentagonalSeries R (NeZero.ne 4)).pow 2)).mul_right_cancel ?_
  have hQA : quintupleAltSeries R * P2 = P ^ 2 * P4 ^ 2 :=
    quintupleAltSeries_mul_expand_two R
  have hQ1 : expand 2 (NeZero.ne 2) (quintupleOneSeries R) * P4 ^ 2 = P2 ^ 5 := by
    simpa only [map_mul, map_pow, expand_expand_eq] using
      congrArg (expand 2 (NeZero.ne 2)) (quintupleOneSeries_mul_expand_two_sq R)
  calc (quintupleAltSeries R * expand 2 (NeZero.ne 2) (quintupleOneSeries R)) * (P2 * P4 ^ 2)
      = (quintupleAltSeries R * P2) *
          (expand 2 (NeZero.ne 2) (quintupleOneSeries R) * P4 ^ 2) := by ring
    _ = (P ^ 2 * P4 ^ 2) * P2 ^ 5 := by rw [hQA, hQ1]
    _ = (P ^ 2 * P2 ^ 4) * (P2 * P4 ^ 2) := by ring

private lemma f1_sq_f2_pow_four_ring_step {R : Type*} [CommRing R]
    (P P2 P4 P8 P16 D phi4 psi8 Q2 Q8 QA4 X : R)
    (hP2 : P ^ 2 = D * P2) (hD : D = phi4 - (2 : ℕ) • (X * psi8))
    (hphi4 : phi4 * P4 ^ 2 * P16 ^ 2 = P8 ^ 5) (hpsi8 : P8 * psi8 = P16 ^ 2)
    (hQ2 : Q2 * P4 ^ 2 = P2 ^ 5) (hQ8 : Q8 * P16 ^ 2 = P8 ^ 5)
    (hQA4 : QA4 * P8 = P4 ^ 2 * P16 ^ 2) :
    (P ^ 2 * P2 ^ 4) * (P2 ^ 4 * (P4 ^ 2 * (P8 * P16 ^ 2))) =
      (Q2 * Q8 - (2 : ℕ) • (X * Q2 * QA4)) * (P2 ^ 4 * (P4 ^ 2 * (P8 * P16 ^ 2))) := by
  have h1 : P2 ^ 9 * (D * P4 ^ 2 * P8 * P16 ^ 2) =
      P2 ^ 9 * (P8 ^ 6 - (2 : ℕ) • (X * P4 ^ 2 * P16 ^ 4)) := by
    rw [hD, sub_mul, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      show phi4 * P4 ^ 2 * P8 * P16 ^ 2 = (phi4 * P4 ^ 2 * P16 ^ 2) * P8 by ring, hphi4,
      show X * psi8 * P4 ^ 2 * P8 * P16 ^ 2 = X * P4 ^ 2 * P16 ^ 2 * (P8 * psi8) by ring, hpsi8]
    congr 1; ring_nf
  have h2 : (Q2 * Q8 - (2 : ℕ) • (X * Q2 * QA4)) * (P2 ^ 4 * (P4 ^ 2 * (P8 * P16 ^ 2))) =
      P2 ^ 9 * (P8 ^ 6 - (2 : ℕ) • (X * P4 ^ 2 * P16 ^ 4)) := by
    rw [sub_mul, smul_mul_assoc, mul_sub, mul_smul_comm,
      show Q2 * Q8 * (P2 ^ 4 * (P4 ^ 2 * (P8 * P16 ^ 2))) =
        P2 ^ 4 * (Q2 * P4 ^ 2) * P8 * (Q8 * P16 ^ 2) by ring, hQ2, hQ8,
      show X * Q2 * QA4 * (P2 ^ 4 * (P4 ^ 2 * (P8 * P16 ^ 2))) =
        X * P2 ^ 4 * (Q2 * P4 ^ 2) * (QA4 * P8) * P16 ^ 2 by ring, hQ2, hQA4]
    congr 1 <;> [ring; (congr 1; ring)]
  rw [show (P ^ 2 * P2 ^ 4) * (P2 ^ 4 * (P4 ^ 2 * (P8 * P16 ^ 2))) =
      P2 ^ 9 * (D * P4 ^ 2 * P8 * P16 ^ 2) by rw [hP2]; ring, h1, ← h2]

/-- Expansion of $P(X)^2 P(X^2)^4$ in terms of `quintupleOneSeries` and `quintupleAltSeries`
over any commutative ring `R`:
$P(X)^2 P(X^2)^4 = Q_1(X^2) Q_1(X^8) - 2 X Q_1(X^2) Q_A(X^4)$. -/
theorem pentagonalSeries_sq_mul_expand_two_pow_four_eq (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 =
      expand 2 (NeZero.ne 2) (quintupleOneSeries R) *
          expand 8 (NeZero.ne 8) (quintupleOneSeries R) -
        (2 : ℕ) • (X * expand 2 (NeZero.ne 2) (quintupleOneSeries R) *
          expand 4 (NeZero.ne 4) (quintupleAltSeries R)) := by
  set P := pentagonalSeries R; set P2 := expand 2 (NeZero.ne 2) P
  set P4 := expand 4 (NeZero.ne 4) P; set P8 := expand 8 (NeZero.ne 8) P
  set P16 := expand 16 (NeZero.ne 16) P
  refine (((isUnit_expand_pentagonalSeries R (NeZero.ne 2)).pow 4).mul
    (((isUnit_expand_pentagonalSeries R (NeZero.ne 4)).pow 2).mul
      ((isUnit_expand_pentagonalSeries R (NeZero.ne 8)).mul
        ((isUnit_expand_pentagonalSeries R (NeZero.ne 16)).pow 2)))).mul_right_cancel ?_
  have hQ2 : expand 2 (NeZero.ne 2) (quintupleOneSeries R) * P4 ^ 2 = P2 ^ 5 := by
    simpa only [map_mul, map_pow, expand_expand_eq] using
      congrArg (expand 2 (NeZero.ne 2)) (quintupleOneSeries_mul_expand_two_sq R)
  have hQ8 : expand 8 (NeZero.ne 8) (quintupleOneSeries R) * P16 ^ 2 = P8 ^ 5 := by
    simpa only [map_mul, map_pow, expand_expand_eq] using
      congrArg (expand 8 (NeZero.ne 8)) (quintupleOneSeries_mul_expand_two_sq R)
  have hQA4 : expand 4 (NeZero.ne 4) (quintupleAltSeries R) * P8 = P4 ^ 2 * P16 ^ 2 := by
    simpa only [map_mul, map_pow, expand_expand_eq] using
      congrArg (expand 4 (NeZero.ne 4)) (quintupleAltSeries_mul_expand_two R)
  have hD : rescale (-1) (ramanujanPhi R) = expand 4 (NeZero.ne 4) (ramanujanPhi R) -
        (2 : ℕ) • (X * expand 8 (NeZero.ne 8) (ramanujanPsi R)) := by
    have h := congrArg (rescale (-1)) (ramanujanPhi_eq_expand_four_add (R := R))
    simpa only [map_add, map_nsmul, map_mul, rescale_X, map_neg, map_one, rescale_expand_eq,
      show (-1 : R) ^ 4 = 1 by norm_num, show (-1 : R) ^ 8 = 1 by norm_num, rescale_one,
      RingHom.id_apply, one_mul, neg_mul, smul_neg, ← sub_eq_add_neg] using h
  have hphi4 : expand 4 (NeZero.ne 4) (ramanujanPhi R) * P4 ^ 2 * P16 ^ 2 = P8 ^ 5 := by
    simpa only [map_mul, map_pow, expand_expand_eq] using
      congrArg (expand 4 (NeZero.ne 4))
        (ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R))
  have hpsi8 : P8 * expand 8 (NeZero.ne 8) (ramanujanPsi R) = P16 ^ 2 := by
    simpa only [map_mul, map_pow, expand_expand_eq] using
      congrArg (expand 8 (NeZero.ne 8)) (pentagonalSeries_mul_ramanujanPsi (R := R))
  exact f1_sq_f2_pow_four_ring_step P P2 P4 P8 P16 (rescale (-1) (ramanujanPhi R))
    (expand 4 (NeZero.ne 4) (ramanujanPhi R)) (expand 8 (NeZero.ne 8) (ramanujanPsi R))
    (expand 2 (NeZero.ne 2) (quintupleOneSeries R)) (expand 8 (NeZero.ne 8) (quintupleOneSeries R))
    (expand 4 (NeZero.ne 4) (quintupleAltSeries R)) X
    (rescale_neg_one_ramanujanPhi_mul (R := R)).symm hD hphi4 hpsi8 hQ2 hQ8 hQA4

end PowerSeries
