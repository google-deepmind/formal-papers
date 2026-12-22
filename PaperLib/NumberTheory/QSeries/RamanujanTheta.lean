module

public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Ramanujan Theta Functions, $q$-Pochhammer Splittings, and Jacobi Specializations

Formal $q$-series identities built on `PowerSeries.jacobi_triple_product` and
`PowerSeries.pentagonalSeries` over arbitrary commutative rings: `Int.ceilHalf`, infinite
$q$-Pochhammer product splittings, Ramanujan's theta series (`ramanujanPhi`, `ramanujanPsi`,
`signedTriangularSeries`, `signedPentagonalSeries`), Gauss's identity, and the $2$-dissection of
`ramanujanPhi`.

## Main declarations

* `Int.ceilHalf`, `Int.ceilHalf_eq_ceil_rat`, `Int.negOnePow_ceilHalf_neg_sub_one`,
  `Int.negOnePow_ceilHalf_eq_negOnePow_mul_pentagonal_neg`,
  `Int.negOnePow_ceilHalf_neg_eq_negOnePow_mul_pentagonal`,
  `Int.negOnePow_ceilHalf_eq_negOnePow_tri`.
* `PowerSeries.isUnit_pentagonalSeries`, `PowerSeries.isUnit_expand_pentagonalSeries`,
  `PowerSeries.isUnit_rescale_pentagonalSeries`, `PowerSeries.isUnit_tprod_one_add_mul_pow`,
  `PowerSeries.isUnit_tprod_one_sub_mul_pow`, `PowerSeries.tprod_eq_prod_range_tprod_mul_add`,
  `PowerSeries.tprod_mul_tprod`, `PowerSeries.tprod_one_sub_odd_mul_expand_two`,
  `PowerSeries.tprod_one_add_succ_mul_pentagonalSeries`,
  `PowerSeries.tprod_one_add_odd_mul_tprod_one_sub_odd`,
  `PowerSeries.tprod_one_sub_four_add_two_mul_expand_four`,
  `PowerSeries.tprod_one_add_odd_mul_expand_two`,
  `PowerSeries.tprod_one_sub_four_add_one_mul_three`,
  `PowerSeries.tprod_one_add_four_add_one_mul_three`,
  `PowerSeries.tprod_one_sub_mod_three_mul_expand_three`,
  `PowerSeries.tprod_rescale_neg_one_mod_three`.
* `PowerSeries.ramanujanPhi`, `PowerSeries.ramanujanPsi`, `PowerSeries.signedTriangularSeries`,
  `PowerSeries.signedPentagonalSeries`, `PowerSeries.ramanujanPhi_eq_tprod`,
  `PowerSeries.ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq`,
  `PowerSeries.rescale_neg_one_ramanujanPhi_eq_tprod`,
  `PowerSeries.expand_two_rescale_neg_one_ramanujanPhi_eq_tprod`,
  `PowerSeries.ramanujanPsi_eq_tprod`,
  `PowerSeries.pentagonalSeries_mul_ramanujanPsi`, `PowerSeries.ramanujanPhi_eq_expand_four_add`,
  `PowerSeries.dissect_two_zero_ramanujanPhi`, `PowerSeries.dissect_two_one_ramanujanPhi`,
  `PowerSeries.signedTriangularSeries_eq_tprod`,
  `PowerSeries.signedTriangularSeries_eq_tprod_odd_mul_expand_four`,
  `PowerSeries.hasSum_signedPentagonalSeries`, `PowerSeries.signedPentagonalSeries_eq_tprod`.

## References

* M. J. Kronenburg, *Computation of $P(n,m)$, the Number of Integer Partitions of $n$ into
  Exactly $m$ Parts*, arXiv:2205.04988 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Int

/-- Ceiling half $\lceil k / 2 \rceil = -\lfloor (-k) / 2 \rfloor$ of an integer $k$. -/
def ceilHalf (k : ℤ) : ℤ := -((-k) / 2)

lemma ceilHalf_def (k : ℤ) : ceilHalf k = -((-k) / 2) := rfl

@[simp, grind =] lemma ceilHalf_zero : ceilHalf 0 = 0 := rfl

@[simp, grind =] lemma ceilHalf_one : ceilHalf 1 = 1 := rfl

@[simp, grind =] lemma ceilHalf_neg_one : ceilHalf (-1) = 0 := rfl

@[simp, grind =] lemma ceilHalf_two : ceilHalf 2 = 1 := rfl

@[simp, grind =] lemma ceilHalf_neg_two : ceilHalf (-2) = -1 := rfl

@[simp, grind =] lemma ceilHalf_natCast (n : ℕ) : ceilHalf (n : ℤ) = ((n + 1) / 2 : ℕ) := by
  rw [ceilHalf_def]; omega

@[simp, grind =] lemma ceilHalf_neg_sub_one (k : ℤ) : ceilHalf (-k - 1) = -ceilHalf k := by
  rw [ceilHalf_def, ceilHalf_def]; omega

lemma ceilHalf_two_mul (k : ℤ) : ceilHalf (2 * k) = k := by rw [ceilHalf_def]; omega

lemma ceilHalf_two_mul_add_one (k : ℤ) : ceilHalf (2 * k + 1) = k + 1 := by rw [ceilHalf_def]; omega

/-- Involution sign invariance $(-1)^{\lceil (-k - 1) / 2 \rceil} = (-1)^{\lceil k / 2 \rceil}$. -/
theorem negOnePow_ceilHalf_neg_sub_one (k : ℤ) :
    (ceilHalf (-k - 1)).negOnePow = (ceilHalf k).negOnePow := by
  rw [ceilHalf_neg_sub_one, negOnePow_neg]

/-- Sign identity $(-1)^{\lceil k / 2 \rceil} = (-1)^k (-1)^{k(3k+1)/2}$. -/
theorem negOnePow_ceilHalf_eq_negOnePow_mul_pentagonal_neg (k : ℤ) :
    (ceilHalf k).negOnePow = k.negOnePow * (pentagonal (-k) : ℤ).negOnePow := by
  rw [← negOnePow_add, negOnePow_eq_iff]; have hp := two_mul_natCast_pentagonal_neg k
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · rw [ceilHalf_two_mul]; exact ⟨-(3 * m ^ 2 + m), by linarith⟩
  · rw [ceilHalf_two_mul_add_one]; exact ⟨-(3 * m ^ 2 + 4 * m + 1), by linarith⟩

/-- Sign identity $(-1)^{\lceil -k / 2 \rceil} = (-1)^k (-1)^{k(3k-1)/2}$. -/
theorem negOnePow_ceilHalf_neg_eq_negOnePow_mul_pentagonal (k : ℤ) :
    (ceilHalf (-k)).negOnePow = k.negOnePow * (pentagonal k : ℤ).negOnePow := by
  simpa only [neg_neg, negOnePow_neg] using negOnePow_ceilHalf_eq_negOnePow_mul_pentagonal_neg (-k)

/-- Parity bridge $(-1)^{\lceil k / 2 \rceil} = (-1)^{k(k+1)/2}$ for $k \in \mathbb{N}$. -/
theorem negOnePow_ceilHalf_eq_negOnePow_tri (k : ℕ) :
    (ceilHalf (k : ℤ)).negOnePow = ((k * (k + 1) / 2 : ℕ) : ℤ).negOnePow := by
  rw [ceilHalf_natCast, negOnePow_eq_iff]
  have ht : (2 : ℤ) * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · exact ⟨-(m : ℤ) ^ 2, by rw [show (2 * m + 1) / 2 = m by omega]; push_cast at ht ⊢; linarith⟩
  · exact ⟨-(m : ℤ) * (m + 1), by
      rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]; push_cast at ht ⊢; linarith⟩

/-- Rational-ceiling bridge $\mathrm{ceilHalf}(k) = \lceil k / 2 \rceil$ in $\mathbb{Q}$. -/
theorem ceilHalf_eq_ceil_rat (k : ℤ) : ceilHalf k = ⌈(k : ℚ) / 2⌉ := by
  symm; set c : ℤ := ceilHalf k
  have h1 : ((2 * c - 2 : ℤ) : ℚ) < (k : ℚ) := by
    exact_mod_cast (show 2 * c - 2 < k by rw [show c = -((-k) / 2) from rfl]; omega)
  have h2 : (k : ℚ) ≤ ((2 * c : ℤ) : ℚ) := by
    exact_mod_cast (show k ≤ 2 * c by rw [show c = -((-k) / 2) from rfl]; omega)
  push_cast at h1 h2; rw [Int.ceil_eq_iff]; constructor <;> linarith

end Int

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Units, `tprod` Splitting, and $q$-Pochhammer Product Identities -/

section PentagonalUnits
variable (R : Type*) [CommRing R]

@[simp, grind =] lemma constantCoeff_pentagonalSeries :
    constantCoeff (pentagonalSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal R 0

/-- Euler's pentagonal series `pentagonalSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_pentagonalSeries : IsUnit (pentagonalSeries R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_pentagonalSeries]; exact isUnit_one

/-- For every `m ≠ 0`, `expand m (pentagonalSeries R)` is a unit in `R⟦X⟧`. -/
theorem isUnit_expand_pentagonalSeries {m : ℕ} (hm : m ≠ 0) :
    IsUnit (expand m hm (pentagonalSeries R)) :=
  (expand m hm).isUnit_map (isUnit_pentagonalSeries R)

/-- For every `a : R`, `rescale a (pentagonalSeries R)` is a unit in `R⟦X⟧`. -/
theorem isUnit_rescale_pentagonalSeries (a : R) : IsUnit (rescale a (pentagonalSeries R)) :=
  (rescale a).isUnit_map (isUnit_pentagonalSeries R)

end PentagonalUnits

section ProductAlgebra
variable {R : Type*} [CommRing R]

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_tri_pred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact two_mul_tri m

private lemma le_tri (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  have := two_mul_tri k; rcases k with _ | _ <;> [simp; nlinarith]

private lemma coeff_eq_of_X_pow_dvd_sub {f g : R⟦X⟧} {n : ℕ} (h : X ^ (n + 1) ∣ f - g) :
    coeff n f = coeff n g := by
  have h0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n); rwa [map_sub, sub_eq_zero] at h0

private lemma cc_prod_sub {q : R⟦X⟧} (hq : constantCoeff q = 0) (m : ℕ) :
    constantCoeff (∏ i ∈ Finset.range m, (1 - q ^ (i + 1))) = 1 := by
  rw [map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp [hq]

private lemma cc_prod_add {q : R⟦X⟧} (hq : constantCoeff q = 0) (m : ℕ) :
    constantCoeff (∏ i ∈ Finset.range m, (1 + q ^ (i + 1))) = 1 := by
  rw [map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp [hq]

private lemma expand_expand_eq {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (f : R⟦X⟧) :
    expand p hp (expand q hq f) = expand (p * q) (mul_ne_zero hp hq) f := by
  ext n; by_cases h : p * q ∣ n
  · obtain ⟨k, rfl⟩ := h; rw [coeff_expand_mul, mul_assoc, coeff_expand_mul, coeff_expand_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ h]; by_cases hp' : p ∣ n
    · obtain ⟨r, rfl⟩ := hp'; rw [coeff_expand_mul]
      exact coeff_expand_of_not_dvd q hq f fun ⟨k, hk⟩ ↦ h ⟨k, by rw [hk, mul_assoc]⟩
    · exact coeff_expand_of_not_dvd p hp _ hp'

private lemma dvd_one_add_X_pow {c : ℕ} (hc : c ≠ 0) (b : ℕ) :
    ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 + (X : R⟦X⟧) ^ (c * i + b)) - 1 := fun d ↦
  ⟨d + 1, fun i hi ↦ by
    have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
    rw [add_sub_cancel_left]; exact pow_dvd_pow (X : R⟦X⟧) (by omega)⟩

private lemma dvd_one_sub_X_pow {c : ℕ} (hc : c ≠ 0) (b : ℕ) :
    ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ (c * i + b)) - 1 := fun d ↦
  ⟨d + 1, fun i hi ↦ by
    have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
    rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))⟩

private lemma dvd_one_sub_neg_X_pow :
    ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 - (-X : R⟦X⟧) ^ (i + 1)) - 1 := fun d ↦
  ⟨d + 1, fun i hi ↦ by
    rw [sub_sub_cancel_left, neg_pow]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by omega)) _)⟩

private lemma dvd_prod_sub_prod {ι : Type*} {s : Finset ι} {f g : ι → R⟦X⟧} {d : ℕ}
    (h : ∀ r ∈ s, X ^ (d + 1) ∣ f r - g r) : X ^ (d + 1) ∣ (∏ r ∈ s, f r) - ∏ r ∈ s, g r := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons,
      show f a * (∏ r ∈ t, f r) - g a * (∏ r ∈ t, g r) =
        (f a - g a) * (∏ r ∈ t, f r) + g a * ((∏ r ∈ t, f r) - ∏ r ∈ t, g r) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (h a (Finset.mem_cons_self a t)) _)
      (dvd_mul_of_dvd_right (ih fun r hr ↦ h r (Finset.mem_cons_of_mem hr)) _)

end ProductAlgebra

section InfiniteProducts
variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- Constant coefficient of the convergent infinite product `∏' n : ℕ, (1 + c * q ^ n)` when
`constantCoeff q = 0`. -/
@[simp] theorem constantCoeff_tprod_one_add_mul_pow [T2Space R] (c : R⟦X⟧) {q : R⟦X⟧}
    (hq : constantCoeff q = 0) :
    constantCoeff (∏' n : ℕ, (1 + c * q ^ n)) = 1 + constantCoeff c := by
  rw [← coeff_zero_eq_constantCoeff_apply, (hasProd_one_add_mul_pow c hq).tprod_eq, coeff_mk]; simp

/-- Constant coefficient of the convergent infinite product `∏' n : ℕ, (1 - c * q ^ n)` when
`constantCoeff q = 0`. -/
@[simp] theorem constantCoeff_tprod_one_sub_mul_pow [T2Space R] (c : R⟦X⟧) {q : R⟦X⟧}
    (hq : constantCoeff q = 0) :
    constantCoeff (∏' n : ℕ, (1 - c * q ^ n)) = 1 - constantCoeff c := by
  rw [← coeff_zero_eq_constantCoeff_apply, (hasProd_one_sub_mul_pow c hq).tprod_eq, coeff_mk]; simp

/-- When `constantCoeff c = 0` and `constantCoeff q = 0`, `∏' n : ℕ, (1 + c * q ^ n)` is a unit in
`R⟦X⟧`. -/
theorem isUnit_tprod_one_add_mul_pow [T2Space R] {c q : R⟦X⟧}
    (hc : constantCoeff c = 0) (hq : constantCoeff q = 0) : IsUnit (∏' n : ℕ, (1 + c * q ^ n)) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_tprod_one_add_mul_pow c hq, hc, add_zero]
  exact isUnit_one

/-- When `constantCoeff c = 0` and `constantCoeff q = 0`, `∏' n : ℕ, (1 - c * q ^ n)` is a unit in
`R⟦X⟧`. -/
theorem isUnit_tprod_one_sub_mul_pow [T2Space R] {c q : R⟦X⟧}
    (hc : constantCoeff c = 0) (hq : constantCoeff q = 0) : IsUnit (∏' n : ℕ, (1 - c * q ^ n)) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_tprod_one_sub_mul_pow c hq, hc, sub_zero]
  exact isUnit_one

private lemma multipliable_one_sub_X_pow_odd :
    Multipliable fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (2 * n + 1)) :=
  (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
    rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) ?_)
    have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable

private lemma X_pow_dvd_tprod_sub_prod_range [T2Space R] {g : ℕ → R⟦X⟧}
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1) (d N : ℕ)
    (hN : ∀ i, N ≤ i → X ^ (d + 1) ∣ g i - 1) :
    X ^ (d + 1) ∣ (∏' i : ℕ, g i) - ∏ i ∈ Finset.range N, g i := by
  choose B hB using hg
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (B n)) fun n i hi ↦
    hB n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, hp.tprod_eq, coeff_mk, sub_eq_zero]
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_left (B k) N))
    fun i hi ↦ hB k i (Nat.le_of_not_lt
      (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))).symm.trans
    (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_right (B k) N))
      fun i hi ↦ (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ (Nat.le_of_lt_succ hk))).trans
        (hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))))

/-- Residue-class splitting of an infinite product modulo $m \ne 0$. -/
theorem tprod_eq_prod_range_tprod_mul_add [T2Space R] {m : ℕ} (hm : m ≠ 0) {g : ℕ → R⟦X⟧}
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1) :
    ∏' i : ℕ, g i = ∏ r ∈ Finset.range m, ∏' n : ℕ, g (m * n + r) := by
  have hmpos := Nat.pos_of_ne_zero hm; choose B hB using hg; ext d
  have hprod := dvd_prod_sub_prod (s := Finset.range m) fun r _ ↦ X_pow_dvd_tprod_sub_prod_range
    (fun e ↦ ⟨B e, fun n hn ↦ hB e (m * n + r) (by nlinarith)⟩) d (B d)
    fun n hn ↦ hB d (m * n + r) (by nlinarith)
  have hreidx : (∏ r ∈ Finset.range m, ∏ n ∈ Finset.range (B d), g (m * n + r)) =
      ∏ i ∈ Finset.range (m * B d), g i := by
    rw [← Finset.prod_product']
    refine Finset.prod_nbij' (fun p ↦ m * p.2 + p.1) (fun i ↦ (i % m, i / m))
      (fun p hp ↦ by simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; nlinarith)
      (fun i hi ↦ by simp only [Finset.mem_product, Finset.mem_range] at hi ⊢
                     exact ⟨Nat.mod_lt i hmpos, Nat.div_lt_of_lt_mul hi⟩)
      (fun p hp ↦ by simp only [Finset.mem_product, Finset.mem_range] at hp
                     exact Prod.ext (by simp [Nat.mod_eq_of_lt hp.1])
                       (by rw [Nat.mul_add_div hmpos, Nat.div_eq_of_lt hp.1, add_zero]))
      (fun i _ ↦ Nat.div_add_mod i m) (fun _ _ ↦ rfl)
  rw [coeff_eq_of_X_pow_dvd_sub (X_pow_dvd_tprod_sub_prod_range (fun e ↦ ⟨B e, hB e⟩) d (m * B d)
    fun i hi ↦ hB d i (by nlinarith)), coeff_eq_of_X_pow_dvd_sub hprod, hreidx]

/-- Pairwise multiplication of convergent infinite products in `PowerSeries.WithPiTopology`. -/
theorem tprod_mul_tprod [T2Space R] {f g : ℕ → R⟦X⟧}
    (hf : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ f i - 1)
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1) :
    (∏' i : ℕ, f i) * (∏' i : ℕ, g i) = ∏' i : ℕ, (f i * g i) := by
  choose Bf hBf using hf; choose Bg hBg using hg
  have hstep : ∀ d i, max (Bf d) (Bg d) ≤ i → X ^ (d + 1) ∣ f i * g i - 1 := fun d i hi ↦ by
    rw [show f i * g i - 1 = (f i - 1) * g i + (g i - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hBf d i (le_of_max_le_left hi)) _)
      (hBg d i (le_of_max_le_right hi))
  ext d; set N := max (Bf d) (Bg d)
  have h1 := X_pow_dvd_tprod_sub_prod_range (fun e ↦ ⟨Bf e, hBf e⟩) d N
    fun i hi ↦ hBf d i (le_of_max_le_left hi)
  have h2 := X_pow_dvd_tprod_sub_prod_range (fun e ↦ ⟨Bg e, hBg e⟩) d N
    fun i hi ↦ hBg d i (le_of_max_le_right hi)
  have h3 := X_pow_dvd_tprod_sub_prod_range (fun e ↦ ⟨max (Bf e) (Bg e), hstep e⟩) d N (hstep d)
  have hd : X ^ (d + 1) ∣ (∏' i, f i) * (∏' i, g i) -
      (∏ i ∈ Finset.range N, f i) * (∏ i ∈ Finset.range N, g i) := by
    rw [show (∏' i, f i) * (∏' i, g i) - (∏ i ∈ Finset.range N, f i) * (∏ i ∈ Finset.range N, g i) =
      ((∏' i, f i) - ∏ i ∈ Finset.range N, f i) * (∏' i, g i) +
      (∏ i ∈ Finset.range N, f i) * ((∏' i, g i) - ∏ i ∈ Finset.range N, g i) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
  rw [coeff_eq_of_X_pow_dvd_sub hd, coeff_eq_of_X_pow_dvd_sub h3, Finset.prod_mul_distrib]

/-- Infinite product representation `expand m (pentagonalSeries R) = ∏' n, (1 - X ^ (m * (n + 1)))`
for `m ≠ 0`. -/
theorem expand_pentagonalSeries_eq_tprod [T2Space R] {m : ℕ} (hm : m ≠ 0) :
    expand m hm (pentagonalSeries R) = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (m * (n + 1))) := by
  rw [← WithPiTopology.tprod_one_sub_X_pow R,
    expand_tprod (WithPiTopology.hasProd_one_sub_X_pow R).multipliable m hm]
  congr 1; funext n; rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]

private lemma tprod_one_sub_X_pow_pow_succ [T2Space R] {m : ℕ} (hm : m ≠ 0) :
    (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ m) ^ (n + 1))) = expand m hm (pentagonalSeries R) := by
  rw [expand_pentagonalSeries_eq_tprod]; congr 1; funext n; rw [← pow_mul]

/-- Infinite product convergence `HasProd (fun n ↦ 1 - (-X) ^ (n + 1)) (rescale (-1)
(pentagonalSeries R))`. -/
theorem hasProd_one_sub_neg_X_pow :
    HasProd (fun n : ℕ ↦ (1 - (-X : R⟦X⟧) ^ (n + 1))) (rescale (-1) (pentagonalSeries R)) := by
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]; intro d
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [coeff_prod_one_sub_X_pow_eventually_eq R d] with s hs
  have hmap : ∏ n ∈ s, (1 - (-X : R⟦X⟧) ^ (n + 1)) =
      rescale (-1) (∏ n ∈ s, (1 - (X : R⟦X⟧) ^ (n + 1))) := by
    rw [map_prod]; refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [map_sub, map_one, map_pow, rescale_X, map_neg, map_one, neg_one_mul]
  rw [hmap, coeff_rescale, coeff_rescale, hs]

/-- Infinite product evaluation `∏' n : ℕ, (1 - (-X) ^ (n + 1)) = rescale (-1) (pentagonalSeries
R)`. -/
theorem tprod_one_sub_neg_X_pow [T2Space R] :
    ∏' n : ℕ, (1 - (-X : R⟦X⟧) ^ (n + 1)) = rescale (-1) (pentagonalSeries R) :=
  (hasProd_one_sub_neg_X_pow (R := R)).tprod_eq

private lemma tprod_split_two [T2Space R] {g : ℕ → R⟦X⟧}
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1) :
    ∏' i : ℕ, g i = (∏' n : ℕ, g (2 * n)) * (∏' n : ℕ, g (2 * n + 1)) := by
  simpa [Finset.prod_range_succ] using tprod_eq_prod_range_tprod_mul_add (NeZero.ne 2) hg

/-- Parity factorization `(X; X^2)_∞ * (X^2; X^2)_∞ = (X; X)_∞` in `R⟦X⟧`. -/
theorem tprod_one_sub_odd_mul_expand_two [T2Space R] :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      pentagonalSeries R := by
  have h := tprod_split_two (R := R) (g := fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (i + 1))
    (by simpa only [one_mul] using dvd_one_sub_X_pow (R := R) one_ne_zero 1)
  rw [WithPiTopology.tprod_one_sub_X_pow] at h; rw [expand_pentagonalSeries_eq_tprod, h]; congr 1

/-- Difference-of-squares product identity `(-X; X)_∞ * (X; X)_∞ = (X^2; X^2)_∞` in `R⟦X⟧`. -/
theorem tprod_one_add_succ_mul_pentagonalSeries [T2Space R] :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) * pentagonalSeries R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
  rw [expand_pentagonalSeries_eq_tprod, ← WithPiTopology.tprod_one_sub_X_pow R, tprod_mul_tprod]
  · congr 1; funext n; rw [show 2 * (n + 1) = (n + 1) + (n + 1) by omega, pow_add]; ring
  · simpa only [one_mul] using dvd_one_add_X_pow (R := R) one_ne_zero 1
  · simpa only [one_mul] using dvd_one_sub_X_pow (R := R) one_ne_zero 1

/-- Euler's reciprocity `(-X; X)_∞ * (X; X^2)_∞ = 1` in `R⟦X⟧`. -/
theorem tprod_one_add_succ_mul_tprod_one_sub_odd [T2Space R] :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) = 1 := by
  refine (isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul_right_cancel ?_
  rw [one_mul, mul_assoc, tprod_one_sub_odd_mul_expand_two, tprod_one_add_succ_mul_pentagonalSeries]

/-- Odd difference-of-squares product `(-X; X^2)_∞ * (X; X^2)_∞ = (X^2; X^4)_∞` in `R⟦X⟧`. -/
theorem tprod_one_add_odd_mul_tprod_one_sub_odd [T2Space R] :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2)) := by
  rw [tprod_mul_tprod (dvd_one_add_X_pow (NeZero.ne 2) 1) (dvd_one_sub_X_pow (NeZero.ne 2) 1)]
  congr 1; funext n; rw [show 4 * n + 2 = (2 * n + 1) + (2 * n + 1) by omega, pow_add]; ring

/-- Residue-class factorization `(X^2; X^4)_∞ * (X^4; X^4)_∞ = (X^2; X^2)_∞` in `R⟦X⟧`. -/
theorem tprod_one_sub_four_add_two_mul_expand_four [T2Space R] :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))) * expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
  have h := congrArg (expand 2 (NeZero.ne 2)) (tprod_one_sub_odd_mul_expand_two (R := R))
  rw [map_mul, expand_expand_eq, expand_tprod multipliable_one_sub_X_pow_odd] at h
  rw [← h]; congr 2; funext n; rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega

/-- Signed parity factorization `(-X; X^2)_∞ * (X^2; X^2)_∞ = (-X; -X)_∞` in `R⟦X⟧`. -/
theorem tprod_one_add_odd_mul_expand_two [T2Space R] :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      rescale (-1) (pentagonalSeries R) := by
  have h := tprod_split_two (R := R) (g := fun i : ℕ ↦ 1 - (-X : R⟦X⟧) ^ (i + 1))
    dvd_one_sub_neg_X_pow
  rw [tprod_one_sub_neg_X_pow] at h; rw [expand_pentagonalSeries_eq_tprod, h]; congr 1
  · congr 1; funext n; rw [Odd.neg_pow ⟨n, rfl⟩, sub_neg_eq_add]
  · congr 1; funext n
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, Even.neg_pow ⟨n + 1, by omega⟩]

/-- Mod-`4` odd product splitting `(X; X^4)_∞ * (X^3; X^4)_∞ = (X; X^2)_∞` in `R⟦X⟧`. -/
theorem tprod_one_sub_four_add_one_mul_three [T2Space R] :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 1))) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 3))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1)) := by
  rw [tprod_split_two (R := R) (g := fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (2 * i + 1))
    (dvd_one_sub_X_pow (NeZero.ne 2) 1)]
  congr 1 <;> (congr 1; funext n; congr 2; omega)

/-- Mod-`4` odd product splitting `(-X; X^4)_∞ * (-X^3; X^4)_∞ = (-X; X^2)_∞` in `R⟦X⟧`. -/
theorem tprod_one_add_four_add_one_mul_three [T2Space R] :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (4 * n + 1))) * (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (4 * n + 3))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1)) := by
  rw [tprod_split_two (R := R) (g := fun i : ℕ ↦ 1 + (X : R⟦X⟧) ^ (2 * i + 1))
    (dvd_one_add_X_pow (NeZero.ne 2) 1)]
  congr 1 <;> (congr 1; funext n; congr 2; omega)

/-- Mod-`3` product splitting `(X; X^3)_∞ * (X^2; X^3)_∞ * (X^3; X^3)_∞ = (X; X)_∞` in `R⟦X⟧`. -/
theorem tprod_one_sub_mod_three_mul_expand_three [T2Space R] :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (3 * n + 1))) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (3 * n + 2))) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      pentagonalSeries R := by
  have h := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3)
    (g := fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (i + 1))
    (by simpa only [one_mul] using dvd_one_sub_X_pow (R := R) one_ne_zero 1)
  rw [WithPiTopology.tprod_one_sub_X_pow, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one] at h; rw [expand_pentagonalSeries_eq_tprod, h]; congr 1

/-- Mod-`3` signed product splitting `(-X; -X^3)_∞ * (X^2; -X^3)_∞ * (-X^3; -X^3)_∞ = (-X; -X)_∞`
in `R⟦X⟧`. -/
theorem tprod_rescale_neg_one_mod_three [T2Space R] :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) * (-X ^ 3) ^ n)) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ 2 * (-X ^ 3) ^ n)) *
        (∏' n : ℕ, (1 - (-X ^ 3 : R⟦X⟧) ^ (n + 1))) =
      rescale (-1) (pentagonalSeries R) := by
  have h := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3)
    (g := fun i : ℕ ↦ 1 - (-X : R⟦X⟧) ^ (i + 1)) dvd_one_sub_neg_X_pow
  rw [tprod_one_sub_neg_X_pow, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one] at h
  have h3 : (-X : R⟦X⟧) ^ 3 = -X ^ 3 := Odd.neg_pow ⟨1, rfl⟩ X
  rw [h]; congr 1
  · congr 1
    · congr 1; funext n
      conv_rhs => rw [show 3 * n + 0 + 1 = 3 * n + 1 by omega, pow_succ, pow_mul, h3]
      ring
    · congr 1; funext n
      conv_rhs => rw [show 3 * n + 1 + 1 = 3 * n + 2 by omega, pow_add, pow_mul, h3]
      ring
  · congr 1; funext n; rw [show 3 * n + 2 + 1 = 3 * (n + 1) by omega, pow_mul, h3]

end InfiniteProducts

/-! ### Canonical Ramanujan Theta and Signed $q$-Series -/

section RamanujanThetaDefs
variable (R : Type*) [Semiring R]

private lemma isSquare_nat_iff_sqrt_sq (n : ℕ) : IsSquare n ↔ Nat.sqrt n ^ 2 = n :=
  ⟨fun ⟨m, hm⟩ ↦ by rw [hm, Nat.sqrt_eq, sq], fun h ↦ ⟨Nat.sqrt n, by rw [← sq]; exact h.symm⟩⟩

private lemma tri_injective : Function.Injective fun k : ℕ ↦ k * (k + 1) / 2 :=
  (strictMono_nat_of_lt_succ fun k ↦ by
    have h1 := two_mul_tri k; have h2 := two_mul_tri (k + 1); nlinarith).injective

private lemma sqrt_eight_mul_tri_add_one (k : ℕ) :
    (Nat.sqrt (8 * (k * (k + 1) / 2) + 1) - 1) / 2 = k := by
  have he : 8 * (k * (k + 1) / 2) + 1 = (2 * k + 1) * (2 * k + 1) := by
    have := two_mul_tri k; linarith
  rw [he, Nat.sqrt_eq]; omega

/-- Ramanujan's theta function $\varphi(X) = \sum_{k \in \mathbb{Z}} X^{k^2}$. -/
noncomputable def ramanujanPhi : R⟦X⟧ :=
  mk fun n ↦ if n = 0 then 1 else if Nat.sqrt n ^ 2 = n then 2 else 0

lemma ramanujanPhi_def :
    ramanujanPhi R = mk fun n ↦ if n = 0 then 1 else if Nat.sqrt n ^ 2 = n then 2 else 0 := rfl

lemma coeff_ramanujanPhi (n : ℕ) :
    coeff n (ramanujanPhi R) = if n = 0 then 1 else if Nat.sqrt n ^ 2 = n then 2 else 0 :=
  coeff_mk n _

@[simp, grind =] lemma coeff_ramanujanPhi_zero : coeff 0 (ramanujanPhi R) = 1 := by
  rw [coeff_ramanujanPhi]; simp

@[simp, grind =] lemma constantCoeff_ramanujanPhi : constantCoeff (ramanujanPhi R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_ramanujanPhi_zero]

lemma coeff_ramanujanPhi_sq {m : ℕ} (hm : m ≠ 0) : coeff (m ^ 2) (ramanujanPhi R) = 2 := by
  rw [coeff_ramanujanPhi, show Nat.sqrt (m ^ 2) ^ 2 = m ^ 2 by
    rw [show m ^ 2 = m * m from sq m, Nat.sqrt_eq, sq]]
  simp only [pow_ne_zero 2 hm, ↓reduceIte]

lemma coeff_ramanujanPhi_eq_zero {n : ℕ} (hn : ¬ IsSquare n) : coeff n (ramanujanPhi R) = 0 := by
  rw [coeff_ramanujanPhi]; simp only [show n ≠ 0 from fun h ↦ hn (h ▸ ⟨0, rfl⟩),
    show Nat.sqrt n ^ 2 ≠ n from fun h ↦ hn ((isSquare_nat_iff_sqrt_sq n).mpr h), ↓reduceIte]

lemma coeff_ramanujanPhi_eq_ite_isSquare [DecidablePred (IsSquare : ℕ → Prop)] (n : ℕ) :
    coeff n (ramanujanPhi R) = if n = 0 then 1 else if IsSquare n then 2 else 0 := by
  rw [coeff_ramanujanPhi]; simp only [isSquare_nat_iff_sqrt_sq]

lemma coeff_ramanujanPhi_eq_ite_exists [DecidablePred fun n : ℕ ↦ ∃ m > 0, m ^ 2 = n] (n : ℕ) :
    coeff n (ramanujanPhi R) = if n = 0 then 1 else if ∃ m > 0, m ^ 2 = n then 2 else 0 := by
  rw [coeff_ramanujanPhi]; split_ifs with h0 h1 h2 h3
  · rfl
  · rfl
  · exact absurd ⟨Nat.sqrt n, Nat.pos_of_ne_zero fun h ↦ h0 (by rw [← h1, h]; norm_num), h1⟩ h2
  · obtain ⟨m, _, rfl⟩ := h3
    exact absurd (by rw [show m ^ 2 = m * m from sq m, Nat.sqrt_eq, sq]) h1
  · rfl

/-- Ramanujan's theta function $\psi(X) = \sum_{k = 0}^{\infty} X^{k(k+1)/2}$. -/
noncomputable def ramanujanPsi : R⟦X⟧ :=
  mk fun n ↦ let k := (Nat.sqrt (8 * n + 1) - 1) / 2; if k * (k + 1) / 2 = n then 1 else 0

lemma ramanujanPsi_def : ramanujanPsi R = mk fun n ↦
    let k := (Nat.sqrt (8 * n + 1) - 1) / 2; if k * (k + 1) / 2 = n then 1 else 0 := rfl

lemma coeff_ramanujanPsi (n : ℕ) : coeff n (ramanujanPsi R) =
    let k := (Nat.sqrt (8 * n + 1) - 1) / 2; if k * (k + 1) / 2 = n then 1 else 0 := coeff_mk n _

@[simp, grind =] lemma coeff_ramanujanPsi_tri (k : ℕ) :
    coeff (k * (k + 1) / 2) (ramanujanPsi R) = 1 := by
  rw [coeff_ramanujanPsi]; dsimp only; rw [sqrt_eight_mul_tri_add_one]; simp

@[simp, grind =] lemma constantCoeff_ramanujanPsi : constantCoeff (ramanujanPsi R) = 1 := by
  simpa using coeff_ramanujanPsi_tri R 0

lemma coeff_ramanujanPsi_eq_zero {n : ℕ} (hn : ∀ k : ℕ, k * (k + 1) / 2 ≠ n) :
    coeff n (ramanujanPsi R) = 0 := by
  rw [coeff_ramanujanPsi]; dsimp only; simp only [hn, ↓reduceIte]

end RamanujanThetaDefs

section SignedSeriesDefs
variable (R : Type*) [CommRing R]

/-- Signed triangular-number series $\sum_{k = 0}^{\infty} (-1)^{\lceil k / 2 \rceil} X^{k(k+1)/2}$.
-/
noncomputable def signedTriangularSeries : R⟦X⟧ :=
  mk fun n ↦ let k := (Nat.sqrt (8 * n + 1) - 1) / 2
    if k * (k + 1) / 2 = n then ((Int.ceilHalf (k : ℤ)).negOnePow : R) else 0

lemma signedTriangularSeries_def :
    signedTriangularSeries R = mk fun n ↦ let k := (Nat.sqrt (8 * n + 1) - 1) / 2
      if k * (k + 1) / 2 = n then ((Int.ceilHalf (k : ℤ)).negOnePow : R) else 0 := rfl

lemma coeff_signedTriangularSeries (n : ℕ) :
    coeff n (signedTriangularSeries R) = let k := (Nat.sqrt (8 * n + 1) - 1) / 2
      if k * (k + 1) / 2 = n then ((Int.ceilHalf (k : ℤ)).negOnePow : R) else 0 := coeff_mk n _

@[simp, grind =] lemma coeff_signedTriangularSeries_tri (k : ℕ) :
    coeff (k * (k + 1) / 2) (signedTriangularSeries R) = (Int.ceilHalf (k : ℤ)).negOnePow := by
  rw [coeff_signedTriangularSeries]; dsimp only; rw [sqrt_eight_mul_tri_add_one]; simp

@[simp, grind =] lemma constantCoeff_signedTriangularSeries :
    constantCoeff (signedTriangularSeries R) = 1 := by
  simpa using coeff_signedTriangularSeries_tri R 0

lemma coeff_signedTriangularSeries_eq_zero {n : ℕ} (hn : ∀ k : ℕ, k * (k + 1) / 2 ≠ n) :
    coeff n (signedTriangularSeries R) = 0 := by
  rw [coeff_signedTriangularSeries]; dsimp only; simp only [hn, ↓reduceIte]

/-- Signed pentagonal series $\sum_{k \in \mathbb{Z}} (-1)^{\lceil k / 2 \rceil} X^{k(3k+1)/2}$. -/
noncomputable def signedPentagonalSeries : R⟦X⟧ := rescale (-1) (pentagonalSeries R)

lemma signedPentagonalSeries_def :
    signedPentagonalSeries R = rescale (-1) (pentagonalSeries R) := rfl

lemma coeff_signedPentagonalSeries (n : ℕ) :
    coeff n (signedPentagonalSeries R) = (-1 : R) ^ n * coeff n (pentagonalSeries R) :=
  coeff_rescale _ (-1) n

@[simp, grind =] lemma coeff_signedPentagonalSeries_pentagonal (k : ℤ) :
    coeff (pentagonal k) (signedPentagonalSeries R) = (Int.ceilHalf (-k)).negOnePow := by
  rw [coeff_signedPentagonalSeries, coeff_pentagonalSeries_pentagonal,
    Int.negOnePow_ceilHalf_neg_eq_negOnePow_mul_pentagonal, Units.val_mul, Int.cast_mul,
    Int.coe_negOnePow, Int.coe_negOnePow, Int.natAbs_natCast, mul_comm]

lemma coeff_signedPentagonalSeries_pentagonal_neg (k : ℤ) :
    coeff (pentagonal (-k)) (signedPentagonalSeries R) = (Int.ceilHalf k).negOnePow := by
  rw [coeff_signedPentagonalSeries_pentagonal, neg_neg]

@[simp, grind =] lemma constantCoeff_signedPentagonalSeries :
    constantCoeff (signedPentagonalSeries R) = 1 := by
  rw [signedPentagonalSeries_def, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero,
    one_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_pentagonalSeries]

lemma coeff_signedPentagonalSeries_eq_zero {n : ℕ} (h : n ∉ Set.range pentagonal) :
    coeff n (signedPentagonalSeries R) = 0 := by
  rw [coeff_signedPentagonalSeries, coeff_pentagonalSeries_eq_zero R h, mul_zero]

/-- Ramanujan's theta series `ramanujanPhi R` is a unit in `R⟦X⟧`. -/
theorem isUnit_ramanujanPhi : IsUnit (ramanujanPhi R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_ramanujanPhi]; exact isUnit_one

/-- Ramanujan's theta series `ramanujanPsi R` is a unit in `R⟦X⟧`. -/
theorem isUnit_ramanujanPsi : IsUnit (ramanujanPsi R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_ramanujanPsi]; exact isUnit_one

/-- The signed triangular series `signedTriangularSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_signedTriangularSeries : IsUnit (signedTriangularSeries R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_signedTriangularSeries]; exact isUnit_one

/-- The signed pentagonal series `signedPentagonalSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_signedPentagonalSeries : IsUnit (signedPentagonalSeries R) :=
  isUnit_rescale_pentagonalSeries R (-1)

end SignedSeriesDefs

section RamanujanThetaIdentities

private lemma hasSum_of_injective_coeff {R ι : Type*} [Semiring R] [TopologicalSpace R]
    {f : R⟦X⟧} {e : ι → ℕ} (he : Function.Injective e)
    (h0 : ∀ n, n ∉ Set.range e → coeff n f = 0) :
    HasSum (fun k ↦ C (coeff (e k) f) * (X : R⟦X⟧) ^ e k) f := by
  change HasSum ((fun n ↦ C (coeff n f) * (X : R⟦X⟧) ^ n) ∘ e) f
  rw [he.hasSum_iff fun n hn ↦ by simp [h0 n hn]]
  simpa [monomial_eq_C_mul_X_pow] using f.hasSum_of_monomials_self

private def intToTriIndex : ℤ → ℕ | Int.ofNat n => 2 * n | Int.negSucc n => 2 * n + 1

private def intEquivNatTri : ℤ ≃ ℕ where
  toFun := intToTriIndex
  invFun n := if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)
  left_inv k := by cases k with
    | ofNat n => simp [intToTriIndex]
    | negSucc n => simp [intToTriIndex, show (2 * n + 1) % 2 = 1 by omega,
        show (2 * n + 1) / 2 = n by omega]
  right_inv n := by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · simp [intToTriIndex]
    · simp [intToTriIndex, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]

private lemma tri_intToTriIndex (k : ℤ) :
    intToTriIndex k * (intToTriIndex k + 1) / 2 = (2 * k ^ 2 + k).toNat := by
  have ht := two_mul_tri (intToTriIndex k); cases k with
  | ofNat n =>
    simp only [intToTriIndex, Int.ofNat_eq_natCast] at ht ⊢
    rw [show (2 * (n : ℤ) ^ 2 + n) = ((2 * n ^ 2 + n : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]; linarith
  | negSucc n =>
    simp only [intToTriIndex] at ht ⊢
    rw [show 2 * (Int.negSucc n) ^ 2 + Int.negSucc n = (((2 * n + 1) * (n + 1) : ℕ) : ℤ) by
      rw [Int.negSucc_eq]; push_cast; ring, Int.toNat_natCast]; linarith

private lemma negOnePow_ceilHalf_intToTriIndex (k : ℤ) :
    (Int.ceilHalf (intToTriIndex k : ℤ)).negOnePow = k.negOnePow := by
  cases k with
  | ofNat n => simp [intToTriIndex, Int.ceilHalf_two_mul]
  | negSucc n => simp only [intToTriIndex, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, Int.ceilHalf_two_mul_add_one, Int.negSucc_eq, Int.negOnePow_neg]

private lemma hasSum_rescale_ramanujanPhi_aux {R : Type*} [CommSemiring R] [TopologicalSpace R]
    (a : R) : HasSum (fun k : ℤ ↦ (a ^ k.natAbs ^ 2) • (X : R⟦X⟧) ^ k.natAbs ^ 2)
      (rescale a (ramanujanPhi R)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  suffices ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      coeff n ((a ^ k.natAbs ^ 2) • (X : R⟦X⟧) ^ k.natAbs ^ 2) =
      coeff n (rescale a (ramanujanPhi R)) by
    rw [← this]; exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      rw [map_smul, coeff_X_pow]; simp only [show n ≠ k.natAbs ^ 2 from fun h ↦
        hk (Finset.mem_Icc.mpr (by
          have hle : k.natAbs ≤ n := by nlinarith
          have habs : (k.natAbs : ℤ) ≤ n := Int.ofNat_le.mpr hle
          rcases Int.natAbs_eq k with h1 | h1 <;> constructor <;> omega)),
        ↓reduceIte, smul_zero]
  rw [coeff_rescale, coeff_ramanujanPhi]; by_cases hn0 : n = 0
  · subst hn0; simp [Finset.Icc_self]
  · simp only [hn0, ↓reduceIte]; by_cases hsq : Nat.sqrt n ^ 2 = n
    · simp only [hsq, ↓reduceIte]; set m := Nat.sqrt n
      have hm0 : m ≠ 0 := fun h ↦ hn0 (by rw [← hsq, h]; norm_num)
      have hmle : m ≤ n := Nat.sqrt_le_self n
      rw [← Finset.sum_subset (s₁ := {(m : ℤ), -(m : ℤ)})
        (fun k hk ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                       rw [Finset.mem_Icc]; rcases hk with rfl | rfl <;> omega)
        (fun k _ hk ↦ by
          rw [map_smul, coeff_X_pow]; simp only [show n ≠ k.natAbs ^ 2 from fun h ↦ hk (by
            have habs := Nat.pow_left_injective two_ne_zero (h.symm.trans hsq.symm)
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases Int.natAbs_eq k with h1 | h1 <;> [left; right] <;> omega),
            ↓reduceIte, smul_zero]),
        Finset.sum_pair (by omega : (m : ℤ) ≠ -(m : ℤ))]
      simp [coeff_X_pow, hsq, mul_two]
    · simp only [hsq, ↓reduceIte, mul_zero]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [map_smul, coeff_X_pow]; simp only [show n ≠ k.natAbs ^ 2 from fun h ↦
        hsq ((isSquare_nat_iff_sqrt_sq n).mp ⟨k.natAbs, by rw [← sq]; exact h⟩),
        ↓reduceIte, smul_zero]

/-- Bilateral series expansion `HasSum (fun k : ℤ ↦ X ^ k.natAbs ^ 2) (ramanujanPhi R)`. -/
theorem hasSum_ramanujanPhi {R : Type*} [CommSemiring R] [TopologicalSpace R] :
    HasSum (fun k : ℤ ↦ (X : R⟦X⟧) ^ k.natAbs ^ 2) (ramanujanPhi R) := by
  simpa using hasSum_rescale_ramanujanPhi_aux (R := R) 1

/-- Bilateral `tsum` expansion `ramanujanPhi R = ∑' k : ℤ, X ^ k.natAbs ^ 2`. -/
theorem ramanujanPhi_eq_tsum {R : Type*} [CommSemiring R] [TopologicalSpace R] [T2Space R] :
    ramanujanPhi R = ∑' k : ℤ, (X : R⟦X⟧) ^ k.natAbs ^ 2 :=
  (hasSum_ramanujanPhi (R := R)).tsum_eq.symm

/-- Series expansion `HasSum (fun k : ℕ ↦ X ^ (k * (k + 1) / 2)) (ramanujanPsi R)`. -/
theorem hasSum_ramanujanPsi {R : Type*} [Semiring R] [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ (X : R⟦X⟧) ^ (k * (k + 1) / 2)) (ramanujanPsi R) := by
  simpa using hasSum_of_injective_coeff (f := ramanujanPsi R) tri_injective
    fun n hn ↦ coeff_ramanujanPsi_eq_zero R fun k hk ↦ hn ⟨k, hk⟩

/-- `tsum` expansion `ramanujanPsi R = ∑' k : ℕ, X ^ (k * (k + 1) / 2)`. -/
theorem ramanujanPsi_eq_tsum {R : Type*} [Semiring R] [TopologicalSpace R] [T2Space R] :
    ramanujanPsi R = ∑' k : ℕ, (X : R⟦X⟧) ^ (k * (k + 1) / 2) :=
  (hasSum_ramanujanPsi (R := R)).tsum_eq.symm

section CommRingTheta
variable {R : Type*} [CommRing R]

private lemma jacobiTerm_X_X (k : ℤ) :
    jacobiTerm (X : R⟦X⟧) X k = (X : R⟦X⟧) ^ k.natAbs ^ 2 := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, Int.natAbs_natCast, ← pow_add]
    congr 1; rcases n with _ | m
    · rfl
    · have h1 := two_mul_tri (m + 1); have h2 := two_mul_tri_pred (m + 1)
      simp only [Nat.add_sub_cancel] at h2 ⊢; nlinarith
  | negSucc n =>
    simp only [jacobiTerm_negSucc, Int.natAbs_negSucc, Nat.succ_eq_add_one, ← pow_add]
    congr 1; have h1 := two_mul_tri n
    have h2 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := two_mul_tri (n + 1); linarith

private lemma jacobiTerm_X_cube_X (k : ℤ) :
    jacobiTerm ((X : R⟦X⟧) ^ 3) X k =
      (X : R⟦X⟧) ^ (intToTriIndex k * (intToTriIndex k + 1) / 2) := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, intToTriIndex, ← pow_mul, ← pow_add]
    congr 1; rcases n with _ | m
    · rfl
    · have h1 := two_mul_tri (m + 1); have h2 := two_mul_tri_pred (m + 1)
      have h3 := two_mul_tri (2 * (m + 1)); simp only [Nat.add_sub_cancel] at h2 ⊢; linarith
  | negSucc n =>
    simp only [jacobiTerm_negSucc, intToTriIndex, ← pow_mul, ← pow_add]
    congr 1; have h1 := two_mul_tri n
    have h2 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := two_mul_tri (n + 1)
    have h3 := two_mul_tri (2 * n + 1); linarith

private lemma tprod_odd_pm_mul_expand_four [TopologicalSpace R] [T2Space R] :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
  rw [tprod_one_add_odd_mul_tprod_one_sub_odd, tprod_one_sub_four_add_two_mul_expand_four]

/-- Jacobi triple product representation `ramanujanPhi R = (-X; X^2)_∞^2 * (X^2; X^2)_∞`. -/
theorem ramanujanPhi_eq_tprod [TopologicalSpace R] [T2Space R] :
    ramanujanPhi R = (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
      expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
  have h := jacobi_triple_product (a := (X : R⟦X⟧)) (b := X)
    (constantCoeff_X (R := R)) (constantCoeff_X (R := R))
  rw [show (∑' k : ℤ, jacobiTerm (X : R⟦X⟧) X k) = ramanujanPhi R by
    rw [ramanujanPhi_eq_tsum]; congr 1; funext k; exact jacobiTerm_X_X k, ← sq,
    tprod_one_sub_X_pow_pow_succ (NeZero.ne 2),
    show (∏' n : ℕ, (1 + (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ n)) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1)) by
        congr 1; funext n; rw [← pow_mul, ← pow_succ']] at h; rw [← h]; ring

/-- Denominator-free theta-pentagonal identity
`ramanujanPhi R * (X; X)_∞^2 * (X^4; X^4)_∞^2 = (X^2; X^2)_∞^5`. -/
theorem ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq :
    ramanujanPhi R * pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  set E2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set E4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  have hP : pentagonalSeries R = (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * E2 :=
    (tprod_one_sub_odd_mul_expand_two (R := R)).symm
  have hphi : ramanujanPhi R = (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 * E2 :=
    ramanujanPhi_eq_tprod
  calc ramanujanPhi R * pentagonalSeries R ^ 2 * E4 ^ 2
      = (((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * E4) ^ 2) * E2 ^ 3 := by
        rw [hphi]; nth_rw 1 [hP]; ring
    _ = E2 ^ 5 := by rw [tprod_odd_pm_mul_expand_four]; ring

/-- Alternating bilateral series expansion
`HasSum (fun k : ℤ ↦ (-1)^k • X ^ k.natAbs ^ 2) (rescale (-1) (ramanujanPhi R))`. -/
theorem hasSum_rescale_neg_one_ramanujanPhi [TopologicalSpace R] :
    HasSum (fun k : ℤ ↦ k.negOnePow • (X : R⟦X⟧) ^ k.natAbs ^ 2)
      (rescale (-1) (ramanujanPhi R)) := by
  refine (hasSum_rescale_ramanujanPhi_aux (R := R) (-1)).congr_fun fun k ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow, Algebra.smul_def, algebraMap_eq]
  have hpar : (-1 : R) ^ k.natAbs ^ 2 = (-1 : R) ^ k.natAbs := by
    rcases Nat.even_or_odd k.natAbs with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, (show Even ((m + m) ^ 2) from ⟨2 * m ^ 2, by ring⟩).neg_one_pow,
        (show Even (m + m) from ⟨m, rfl⟩).neg_one_pow]
    · rw [hm, (show Odd ((2 * m + 1) ^ 2) from ⟨2 * m ^ 2 + 2 * m, by ring⟩).neg_one_pow,
        (show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_one_pow]
  rw [hpar, map_pow, map_neg, map_one]

/-- Gauss's product representation for $\varphi(-X)$:
`rescale (-1) (ramanujanPhi R) = (X; X^2)_∞^2 * (X^2; X^2)_∞`. -/
theorem rescale_neg_one_ramanujanPhi_eq_tprod [TopologicalSpace R] [T2Space R] :
    rescale (-1) (ramanujanPhi R) = (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
      expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
  have h := jacobi_triple_product (a := (-X : R⟦X⟧)) (b := -X) (by simp) (by simp)
  rw [show (∑' k : ℤ, jacobiTerm (-X : R⟦X⟧) (-X) k) = rescale (-1) (ramanujanPhi R) by
    rw [(hasSum_rescale_neg_one_ramanujanPhi (R := R)).tsum_eq.symm]; congr 1; funext k
    rw [jacobiTerm_neg_neg, jacobiTerm_X_X, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow],
    neg_mul_neg, ← sq, tprod_one_sub_X_pow_pow_succ (NeZero.ne 2),
    show (∏' n : ℕ, (1 + (-X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ n)) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1)) by
        congr 1; funext n; rw [← pow_mul, neg_mul, ← pow_succ', ← sub_eq_add_neg]] at h
  rw [← h]; ring

/-- Dilated product representation for $\varphi(-X^2)$:
`expand 2 (rescale (-1) (ramanujanPhi R)) = (X^2; X^4)_∞^2 * (X^4; X^4)_∞`. -/
theorem expand_two_rescale_neg_one_ramanujanPhi_eq_tprod [TopologicalSpace R] [T2Space R] :
    expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))) ^ 2 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
  have h := congrArg (expand 2 (NeZero.ne 2)) (rescale_neg_one_ramanujanPhi_eq_tprod (R := R))
  rw [map_mul, map_pow, expand_expand_eq, expand_tprod multipliable_one_sub_X_pow_odd] at h
  rw [h]; congr 3; funext n; rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega

/-- Jacobi triple product representation
`ramanujanPsi R = (-X; X^4)_∞ * (-X^3; X^4)_∞ * (X^4; X^4)_∞`. -/
theorem ramanujanPsi_eq_tprod [TopologicalSpace R] [T2Space R] :
    ramanujanPsi R = (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (4 * n + 1))) *
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (4 * n + 3))) *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
  have h := jacobi_triple_product (a := (X : R⟦X⟧) ^ 3) (b := X)
    (by rw [map_pow, constantCoeff_X]; simp) (constantCoeff_X (R := R))
  rw [show (∑' k : ℤ, jacobiTerm ((X : R⟦X⟧) ^ 3) X k) = ramanujanPsi R by
    rw [ramanujanPsi_eq_tsum, ← intEquivNatTri.tsum_eq]; congr 1; funext k
    exact jacobiTerm_X_cube_X k, show (X : R⟦X⟧) ^ 3 * X = X ^ 4 by ring,
    tprod_one_sub_X_pow_pow_succ (NeZero.ne 4),
    show (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ 3 * ((X : R⟦X⟧) ^ 4) ^ n)) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (4 * n + 3)) by
        congr 1; funext n; rw [← pow_mul, ← pow_add, add_comm 3],
    show (∏' n : ℕ, (1 + (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 4) ^ n)) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (4 * n + 1)) by
        congr 1; funext n; rw [← pow_mul, ← pow_succ']] at h; rw [← h]; ring

/-- Gauss's identity: $(X; X)_\infty \psi(X) = (X^2; X^2)_\infty^2$. -/
theorem pentagonalSeries_mul_ramanujanPsi :
    pentagonalSeries R * ramanujanPsi R = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  set E2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set E4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  have hP := (tprod_one_sub_odd_mul_expand_two (R := R)).symm
  have hpsi : ramanujanPsi R = (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) * E4 := by
    rw [ramanujanPsi_eq_tprod, tprod_one_add_four_add_one_mul_three]
  calc pentagonalSeries R * ramanujanPsi R
      = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * E4) * E2 := by rw [hP, hpsi]; ring
    _ = E2 ^ 2 := by rw [tprod_odd_pm_mul_expand_four, sq]

/-- $2$-dissection of $\varphi(X)$: $\varphi(X) = \varphi(X^4) + 2 X \psi(X^8)$. -/
theorem ramanujanPhi_eq_expand_four_add :
    ramanujanPhi R = expand 4 (NeZero.ne 4) (ramanujanPhi R) +
      (2 : ℕ) • (X * expand 8 (NeZero.ne 8) (ramanujanPsi R)) := by
  ext n; rw [map_add, map_nsmul]; by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hsq : IsSquare n
    · obtain ⟨m, rfl⟩ := hsq; have hm0 : m ≠ 0 := fun h ↦ hn0 (by simp [h])
      rw [← sq, coeff_ramanujanPhi_sq R hm0]; rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · have hk0 : k ≠ 0 := fun h ↦ hm0 (by simp [h])
        rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring, coeff_expand_mul, coeff_ramanujanPhi_sq R hk0,
          ← pow_one (X : R⟦X⟧), coeff_X_pow_mul']
        split_ifs <;> [rw [coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ (by omega)]; skip] <;> simp
      · have h8 : (2 * k + 1) ^ 2 = 8 * (k * (k + 1) / 2) + 1 := by have := two_mul_tri k; linarith
        rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), zero_add, ← pow_one (X : R⟦X⟧),
          coeff_X_pow_mul']
        simp only [show 1 ≤ (2 * k + 1) ^ 2 by omega, ↓reduceIte,
          show (2 * k + 1) ^ 2 - 1 = 8 * (k * (k + 1) / 2) by omega,
          coeff_expand_mul, coeff_ramanujanPsi_tri, two_smul, one_add_one_eq_two]
    · rw [coeff_ramanujanPhi_eq_zero R hsq, ← pow_one (X : R⟦X⟧), coeff_X_pow_mul']
      have h1 : coeff n (expand 4 (NeZero.ne 4) (ramanujanPhi R)) = 0 := by
        by_cases hd : 4 ∣ n
        · obtain ⟨q, rfl⟩ := hd; rw [coeff_expand_mul]
          exact coeff_ramanujanPhi_eq_zero R fun ⟨a, ha⟩ ↦ hsq ⟨2 * a, by linarith⟩
        · exact coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ hd
      have h2 : (if 1 ≤ n then coeff (n - 1) (expand 8 (NeZero.ne 8) (ramanujanPsi R)) else 0) =
          0 := by
        split_ifs with hle
        · by_cases hd : 8 ∣ n - 1
          · obtain ⟨q, hq⟩ := hd; rw [hq, coeff_expand_mul]
            refine coeff_ramanujanPsi_eq_zero R fun k hk ↦ hsq ⟨2 * k + 1, ?_⟩
            have := two_mul_tri k; linarith [show n = 8 * q + 1 by omega]
          · exact coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ hd
        · rfl
      rw [h1, h2, smul_zero, add_zero]

/-- Even `2`-dissection component `dissect 2 0 (ramanujanPhi R) = expand 2 (ramanujanPhi R)`. -/
theorem dissect_two_zero_ramanujanPhi :
    dissect 2 0 (ramanujanPhi R) = expand 2 (NeZero.ne 2) (ramanujanPhi R) := by
  refine dissect_two_zero_of_eq (h := (2 : ℕ) • expand 4 (NeZero.ne 4) (ramanujanPsi R)) ?_
  conv_lhs => rw [ramanujanPhi_eq_expand_four_add]
  rw [expand_expand_eq, map_nsmul, expand_expand_eq, mul_smul_comm]

/-- Odd `2`-dissection component
`dissect 2 1 (ramanujanPhi R) = 2 • expand 4 (ramanujanPsi R)`. -/
theorem dissect_two_one_ramanujanPhi :
    dissect 2 1 (ramanujanPhi R) = (2 : ℕ) • expand 4 (NeZero.ne 4) (ramanujanPsi R) := by
  refine dissect_two_one_of_eq (g := expand 2 (NeZero.ne 2) (ramanujanPhi R)) ?_
  conv_lhs => rw [ramanujanPhi_eq_expand_four_add]
  rw [expand_expand_eq, map_nsmul, expand_expand_eq, mul_smul_comm]

/-- One-sided series expansion of `signedTriangularSeries R` over `k : ℕ`. -/
theorem hasSum_signedTriangularSeries [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ (Int.ceilHalf (k : ℤ)).negOnePow • (X : R⟦X⟧) ^ (k * (k + 1) / 2))
      (signedTriangularSeries R) := by
  simpa [Units.smul_def, zsmul_eq_mul] using hasSum_of_injective_coeff
    (f := signedTriangularSeries R) tri_injective
    fun n hn ↦ coeff_signedTriangularSeries_eq_zero R fun k hk ↦ hn ⟨k, hk⟩

/-- `tsum` representation of `signedTriangularSeries R` over `k : ℕ`. -/
theorem signedTriangularSeries_eq_tsum [TopologicalSpace R] [T2Space R] :
    signedTriangularSeries R =
      ∑' k : ℕ, (Int.ceilHalf (k : ℤ)).negOnePow • (X : R⟦X⟧) ^ (k * (k + 1) / 2) :=
  (hasSum_signedTriangularSeries (R := R)).tsum_eq.symm

/-- Bilateral series expansion of `signedTriangularSeries R` over `k : ℤ` with hexagonal exponents
`2k^2 + k`. -/
theorem hasSum_signedTriangularSeries_int [TopologicalSpace R] :
    HasSum (fun k : ℤ ↦ k.negOnePow • (X : R⟦X⟧) ^ (2 * k ^ 2 + k).toNat)
      (signedTriangularSeries R) := by
  refine (intEquivNatTri.hasSum_iff.mpr
    (hasSum_signedTriangularSeries (R := R))).congr_fun fun k ↦ ?_
  change _ = (Int.ceilHalf (intToTriIndex k : ℤ)).negOnePow •
    (X : R⟦X⟧) ^ (intToTriIndex k * (intToTriIndex k + 1) / 2)
  rw [negOnePow_ceilHalf_intToTriIndex, tri_intToTriIndex]

/-- Jacobi triple product representation
`signedTriangularSeries R = (X; X^4)_∞ * (X^3; X^4)_∞ * (X^4; X^4)_∞`. -/
theorem signedTriangularSeries_eq_tprod [TopologicalSpace R] [T2Space R] :
    signedTriangularSeries R = (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 1))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 3))) *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
  have h := jacobi_triple_product (a := -(X : R⟦X⟧) ^ 3) (b := -X) (by simp) (by simp)
  rw [show (∑' k : ℤ, jacobiTerm (-(X : R⟦X⟧) ^ 3) (-X) k) = signedTriangularSeries R by
    rw [(hasSum_signedTriangularSeries_int (R := R)).tsum_eq.symm]; congr 1; funext k
    rw [jacobiTerm_neg_neg, jacobiTerm_X_cube_X, tri_intToTriIndex,
      Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow],
    neg_mul_neg, show (X : R⟦X⟧) ^ 3 * X = X ^ 4 by ring,
    tprod_one_sub_X_pow_pow_succ (NeZero.ne 4),
    show (∏' n : ℕ, (1 + (-(X : R⟦X⟧) ^ 3) * ((X : R⟦X⟧) ^ 4) ^ n)) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 3)) by
        congr 1; funext n; rw [← pow_mul, neg_mul, ← pow_add, add_comm 3, ← sub_eq_add_neg],
    show (∏' n : ℕ, (1 + (-X : R⟦X⟧) * ((X : R⟦X⟧) ^ 4) ^ n)) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 1)) by
        congr 1; funext n; rw [← pow_mul, neg_mul, ← pow_succ', ← sub_eq_add_neg]] at h
  rw [← h]; ring

/-- Odd-product factorization `signedTriangularSeries R = (X; X^2)_∞ * (X^4; X^4)_∞`. -/
theorem signedTriangularSeries_eq_tprod_odd_mul_expand_four [TopologicalSpace R] [T2Space R] :
    signedTriangularSeries R = (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
  rw [signedTriangularSeries_eq_tprod, tprod_one_sub_four_add_one_mul_three]

/-- Bilateral series expansion of `signedPentagonalSeries R` indexed by `pentagonal k = k(3k-1)/2`.
-/
theorem hasSum_signedPentagonalSeries_pentagonal [TopologicalSpace R] :
    HasSum (fun k : ℤ ↦ (Int.ceilHalf (-k)).negOnePow • (X : R⟦X⟧) ^ pentagonal k)
      (signedPentagonalSeries R) := by
  simpa [Units.smul_def, zsmul_eq_mul] using hasSum_of_injective_coeff
    (f := signedPentagonalSeries R) pentagonal_injective
    fun n hn ↦ coeff_signedPentagonalSeries_eq_zero R hn

/-- Bilateral series expansion of `signedPentagonalSeries R` indexed by
`pentagonal (-k) = k(3k+1)/2`. -/
theorem hasSum_signedPentagonalSeries [TopologicalSpace R] :
    HasSum (fun k : ℤ ↦ (Int.ceilHalf k).negOnePow • (X : R⟦X⟧) ^ pentagonal (-k))
      (signedPentagonalSeries R) :=
  ((Equiv.neg ℤ).hasSum_iff.mpr (hasSum_signedPentagonalSeries_pentagonal (R := R))).congr_fun
    fun k ↦ by simp

/-- Mod-`3` infinite product representation of `signedPentagonalSeries R`. -/
theorem signedPentagonalSeries_eq_tprod [TopologicalSpace R] [T2Space R] :
    signedPentagonalSeries R = (∏' n : ℕ, (1 - (-X ^ 3 : R⟦X⟧) ^ (n + 1))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ 2 * (-X ^ 3) ^ n)) *
      (∏' n : ℕ, (1 + (X : R⟦X⟧) * (-X ^ 3) ^ n)) := by
  rw [signedPentagonalSeries_def, ← tprod_rescale_neg_one_mod_three]; ring

end CommRingTheta
end RamanujanThetaIdentities
end PowerSeries
