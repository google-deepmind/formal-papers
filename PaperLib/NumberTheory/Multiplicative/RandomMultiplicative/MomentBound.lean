module

public import PaperLib.NumberTheory.Multiplicative.RandomMultiplicative.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Divisor Tuple Bounds, Complex Bonami Hypercontractivity, and Harper's Moment Inequality

Ordered `k`-divisor tuple counts, submultiplicativity, monotonicity, squarefree evaluations, and
summatory bounds for `(ArithmeticFunction.zeta ^ k)`; complex two-point Bonami hypercontractivity
and multilinear Rademacher tensorization via Minkowski's inequality in `L^m`; and Harper's
fractional even moment inequality for Steinhaus and Rademacher random multiplicative functions.

## References

- A. Bonami, *Étude des coefficients de Fourier des fonctions de $L^p(G)$*, Ann. Inst. Fourier
  20 (1970), 335–402, `doi:10.5802/aif.357`.
- A. J. Harper, *Moments of random multiplicative functions, I: Low moments, better than
  squareroot cancellation, and critical multiplicative chaos*, Forum Math. Pi 8 (2020), e1,
  `doi:10.1017/fmp.2019.7`.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Univ. Press, 2006, `doi:10.1017/cbo9780511618314`.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., AMS, 2015,
  `doi:10.1090/gsm/163`.
* Seth Hardy, *Bounds for Exponential Sums With Random Multiplicative Coefficients*,
  arXiv:2401.16256 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace PaperLib

namespace ArithmeticFunction

open _root_.ArithmeticFunction

private lemma isMultiplicative_zeta_pow (k : ℕ) :
    IsMultiplicative ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact isMultiplicative_one
  | succ k ih => rw [pow_succ]; exact ih.mul isMultiplicative_zeta

private lemma zeta_pow_apply_one (k : ℕ) : (ArithmeticFunction.zeta ^ k) 1 = 1 :=
  (isMultiplicative_zeta_pow k).map_one

private lemma zeta_pow_succ_apply (k n : ℕ) :
    (ArithmeticFunction.zeta ^ (k + 1)) n = ∑ d ∈ n.divisors, (ArithmeticFunction.zeta ^ k) d := by
  rw [pow_succ, ArithmeticFunction.mul_zeta_apply]

/-- Tuple-cardinality characterization of `(ArithmeticFunction.zeta ^ k) n` over `n.divisors`. -/
theorem zeta_pow_apply_eq_card_divisors (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.zeta ^ k) n =
      ((Fintype.piFinset fun _ : Fin k ↦ n.divisors).filter (fun b ↦ ∏ i, b i = n)).card := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, ArithmeticFunction.one_apply, show (Fintype.piFinset fun _ : Fin 0 ↦ n.divisors) =
      Finset.univ by ext; simp]; by_cases hn1 : n = 1 <;> simp [hn1, eq_comm]
  | succ k ih =>
    have hn0 : n ≠ 0 := by omega
    rw [zeta_pow_succ_apply, ← Nat.sum_div_divisors n (ArithmeticFunction.zeta ^ k),
      Finset.sum_congr rfl (fun d hd ↦ ih (Nat.div_pos (Nat.le_of_dvd hn
        (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd))), ← Finset.card_sigma]
    symm; refine Finset.card_bij (fun (b : Fin (k + 1) → ℕ) _ ↦ ⟨b 0, fun i ↦ b i.succ⟩) ?_ ?_ ?_
    · intro b hb; rcases Finset.mem_filter.mp hb with ⟨hb_mem, hprod⟩
      rw [Fin.prod_univ_succ] at hprod; have hb0 := Fintype.mem_piFinset.mp hb_mem 0
      have htail := hprod ▸ (Nat.mul_div_right _ (Nat.pos_of_mem_divisors hb0)).symm
      have hq0 : n / b 0 ≠ 0 := fun h0 ↦ hn0 (by rw [← hprod, htail, h0, mul_zero])
      exact Finset.mem_sigma.mpr ⟨hb0, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
        Nat.mem_divisors.mpr ⟨htail ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i), hq0⟩, htail⟩⟩
    · intro b₁ _ b₂ _ heq; ext j; exact Fin.cases (Sigma.mk.inj_iff.mp heq).1
        (congrFun (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)) j
    · rintro ⟨d, a⟩ hda; rcases Finset.mem_sigma.mp hda with ⟨hd_div, haF⟩
      rcases Finset.mem_filter.mp haF with ⟨ha_div, ha_prod⟩
      have hd_dvd := Nat.dvd_of_mem_divisors hd_div
      refine ⟨Fin.cons d a, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
        Fin.cases hd_div (fun i ↦ Nat.divisors_subset_of_dvd hn0 (Nat.div_dvd_of_dvd hd_dvd)
          (Fintype.mem_piFinset.mp ha_div i)) j, ?_⟩, by ext <;> simp⟩
      rw [Fin.prod_univ_succ, Fin.cons_zero]; simp [Fin.cons_succ, ha_prod,
        Nat.mul_div_cancel' hd_dvd]

/-- Tuple-cardinality formula for `(ArithmeticFunction.zeta ^ k) n` over `Finset.Icc 1 n`. -/
theorem zeta_pow_apply_eq_card_Icc (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter (fun b ↦ ∏ i, b i = n)).card =
      (ArithmeticFunction.zeta ^ k) n := by
  rw [zeta_pow_apply_eq_card_divisors k hn]; congr 1; ext b
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  exact ⟨fun ⟨_, hp⟩ ↦ ⟨fun i ↦ Nat.mem_divisors.mpr ⟨hp ▸
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i), by omega⟩, hp⟩, fun ⟨hm, hp⟩ ↦ ⟨fun i ↦
      ⟨Nat.pos_of_mem_divisors (hm i), Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors (hm i))⟩, hp⟩⟩

/-- Submultiplicativity of the `k`-divisor function `(ArithmeticFunction.zeta ^ k)`. -/
theorem zeta_pow_mul_le (k m n : ℕ) : (ArithmeticFunction.zeta ^ k) (m * n) ≤
    (ArithmeticFunction.zeta ^ k) m * (ArithmeticFunction.zeta ^ k) n := by
  induction k generalizing m n with
  | zero =>
    simp only [pow_zero, ArithmeticFunction.one_apply]
    by_cases hmn : m * n = 1; · obtain ⟨rfl, rfl⟩ := mul_eq_one.mp hmn; simp
    · simp [hmn]
  | succ k ih =>
    rcases eq_or_ne m 0 with rfl | hm0; · simp
    rcases eq_or_ne n 0 with rfl | hn0; · simp
    rw [zeta_pow_succ_apply, zeta_pow_succ_apply, zeta_pow_succ_apply]
    have hsub : (m * n).divisors ⊆ (m.divisors ×ˢ n.divisors).image (fun p : ℕ × ℕ ↦ p.1 * p.2) :=
      fun c hc ↦ by
        rcases Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hc) with ⟨a, b, ha, hb, rfl⟩
        exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨ha, hm0⟩, Nat.mem_divisors.mpr ⟨hb, hn0⟩⟩, rfl⟩
    refine (((Finset.sum_le_sum_of_subset hsub).trans (Finset.sum_image_le_of_nonneg fun _ _ ↦
      Nat.zero_le _)).trans (Finset.sum_le_sum fun p _ ↦ ih p.1 p.2)).trans_eq ?_
    rw [Finset.sum_product, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only; exact (Finset.mul_sum _ _ _).symm

/-- Finite-product submultiplicativity of `(ArithmeticFunction.zeta ^ k)`. -/
theorem zeta_pow_prod_le {ι : Type*} (s : Finset ι) (k : ℕ) (g : ι → ℕ) :
    (ArithmeticFunction.zeta ^ k) (∏ i ∈ s, g i) ≤
      ∏ i ∈ s, (ArithmeticFunction.zeta ^ k) (g i) := by
  classical induction s using Finset.induction_on with
  | empty => simp [zeta_pow_apply_one]
  | @insert i t hit ih => rw [Finset.prod_insert hit, Finset.prod_insert hit]; exact
      (zeta_pow_mul_le k (g i) _).trans (Nat.mul_le_mul_left _ ih)

/-- Monotonicity of `(ArithmeticFunction.zeta ^ k) n` with respect to the exponent `k`. -/
theorem zeta_pow_mono {k l : ℕ} (hkl : k ≤ l) (n : ℕ) :
    (ArithmeticFunction.zeta ^ k) n ≤ (ArithmeticFunction.zeta ^ l) n := by
  refine Nat.le_induction le_rfl (fun _ _ ihm ↦ ihm.trans ?_) l hkl
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  rw [zeta_pow_succ_apply]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self n hn0)

/-- Evaluation of `(ArithmeticFunction.zeta ^ k)` at a squarefree integer `n`. -/
theorem zeta_pow_of_squarefree (k : ℕ) {n : ℕ} (hn : Squarefree n) :
    (ArithmeticFunction.zeta ^ k) n = k ^ n.primeFactors.card := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
  rw [(isMultiplicative_zeta_pow k).map_prod (fun p ↦ p) n.primeFactors fun p hp q hq hpq ↦
    (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq]
  have hprime (p : ℕ) (hp : p ∈ n.primeFactors) : (ArithmeticFunction.zeta ^ k) p = k := by
    have hp' := Nat.prime_of_mem_primeFactors hp; induction k with
    | zero => simp [hp'.ne_one]
    | succ m ih => rw [zeta_pow_succ_apply, hp'.divisors, Finset.sum_pair hp'.one_lt.ne,
        zeta_pow_apply_one, ih, add_comm]
  rw [Finset.prod_congr rfl hprime, Finset.prod_const]

private lemma harmonic_Icc_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  refine Nat.le_induction (by simp) (fun m hm ihm ↦ ?_) N hN
  rw [Finset.sum_Icc_succ_top (by omega)]; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
  rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
  have : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
    push_cast; field_simp; ring
  linarith

/-- Summatory reciprocal upper bound `∑ n ∈ Icc 1 N, ((ζ ^ k) n : ℝ) / n ≤ (1 + log N) ^ k`. -/
theorem sum_Icc_zeta_pow_div_le (k : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.zeta ^ k) n : ℝ) / (n : ℝ) ≤
      (1 + Real.log (N : ℝ)) ^ k := by
  let K : Finset (Fin k → ℕ) := Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 N
  have hterm : ∀ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.zeta ^ k) n : ℝ) / (n : ℝ) =
      ∑ b ∈ K.filter (fun b ↦ ∏ i, b i = n), ∏ i : Fin k, (1 : ℝ) / (b i : ℝ) := fun n hn ↦ by
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    have hfilt : K.filter (fun b ↦ ∏ i, b i = n) =
        (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter (fun b ↦ ∏ i, b i = n) := by
      ext b; simp only [K, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      exact ⟨fun ⟨hb, hp⟩ ↦ ⟨fun i ↦ ⟨(hb i).1, Nat.le_of_dvd hn1
        (hp ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i))⟩, hp⟩,
        fun ⟨hb, hp⟩ ↦ ⟨fun i ↦ ⟨(hb i).1, (hb i).2.trans hnN⟩, hp⟩⟩
    have hval : ∀ b ∈ K.filter (fun b ↦ ∏ i, b i = n),
        (∏ i : Fin k, (1 : ℝ) / (b i : ℝ)) = 1 / (n : ℝ) := fun b hb ↦ by
      rw [← (Finset.mem_filter.mp hb).2, Nat.cast_prod]; simp [one_div, Finset.prod_inv_distrib]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, hfilt,
      zeta_pow_apply_eq_card_Icc k hn1, div_eq_mul_one_div]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_biUnion
    (fun m _ n _ hmn ↦ Finset.disjoint_filter.mpr fun _ _ hm hn ↦ hmn (hm.symm.trans hn))]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr fun _ _ ↦
    Finset.filter_subset _ _) fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity).trans ?_
  rw [← Finset.sum_pow' (Finset.Icc 1 N) (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)) k]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (harmonic_Icc_le_one_add_log hN) k

/-- Elementary summatory upper bound `∑ n ∈ Icc 1 N, (ζ ^ k) n ≤ N * (1 + log N) ^ (k - 1)`. -/
theorem sum_Icc_zeta_pow_le {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.zeta ^ k) n : ℝ) ≤
      (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k - 1) := by
  have hdiv : ∀ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.zeta ^ k) n : ℝ) = ∑ d ∈ Finset.Icc 1 N,
      if d ∣ n then ((ArithmeticFunction.zeta ^ (k - 1)) d : ℝ) else 0 := fun n hn ↦ by
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    rw [← Nat.sub_add_cancel hk, zeta_pow_succ_apply, Nat.cast_sum, ← Finset.sum_filter]
    congr 1; ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨hd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd hn1, (Nat.le_of_dvd hn1 hd).trans hnN⟩, hd⟩,
      fun ⟨_, hd⟩ ↦ ⟨hd, by omega⟩⟩
  rw [Finset.sum_congr rfl hdiv, Finset.sum_comm]
  have hd_le : ∀ d ∈ Finset.Icc 1 N, (∑ n ∈ Finset.Icc 1 N,
        if d ∣ n then ((ArithmeticFunction.zeta ^ (k - 1)) d : ℝ) else 0) ≤
      (N : ℝ) * (((ArithmeticFunction.zeta ^ (k - 1)) d : ℝ) / (d : ℝ)) := fun d hd ↦ by
    have hd1 := (Finset.mem_Icc.mp hd).1
    have hsub : (Finset.Icc 1 N).filter (fun n ↦ d ∣ n) ⊆
        (Finset.Icc 1 (N / d)).image (fun q ↦ d * q) := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnI, q, rfl⟩; rcases Finset.mem_Icc.mp hnI with ⟨h1, h2⟩
      exact Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ by
        simp [h0] at h1, (Nat.le_div_iff_mul_le hd1).mpr (by linarith)⟩, rfl⟩
    have hcard : (((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) :=
      (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by simp)))).trans Nat.cast_div_le
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)).trans_eq (by ring)
  refine (Finset.sum_le_sum hd_le).trans ?_; rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_Icc_zeta_pow_div_le (k - 1) hN) (Nat.cast_nonneg N)

end ArithmeticFunction

namespace Complex

private lemma add_pow_add_sub_pow_le {A B C : ℝ} (hA : 0 ≤ A) (hBC : |B| ≤ C) (m : ℕ) :
    (A + B) ^ m + (A - B) ^ m ≤ (A + C) ^ m + (A - C) ^ m := by
  have hexp (t : ℝ) : (A + t) ^ m + (A - t) ^ m =
      ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * A ^ (m - r) * (t ^ r + (-t) ^ r) := by
    rw [sub_eq_add_neg, add_comm A t, add_pow t A m, add_comm A (-t), add_pow (-t) A m,
      ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp B, hexp C]; refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hA _))
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | hodd
  · rw [← two_mul, Even.neg_pow (even_two_mul k), Even.neg_pow (even_two_mul k)]
    linarith [show B ^ (2 * k) ≤ C ^ (2 * k) by
      rw [pow_mul, ← sq_abs B, ← pow_mul]; exact pow_le_pow_left₀ (abs_nonneg B) hBC (2 * k)]
  · rw [hodd.neg_pow, hodd.neg_pow]; linarith

private lemma half_add_pow_two_mul_add_sub_pow_two_mul (x y : ℝ) (m : ℕ) :
    (1 / 2 : ℝ) * ((x + y) ^ (2 * m) + (x - y) ^ (2 * m)) = ∑ j ∈ Finset.range (m + 1),
      ((2 * m).choose (2 * j) : ℝ) * (x ^ 2) ^ (m - j) * (y ^ 2) ^ j := by
  rw [sub_eq_add_neg, add_comm x y, add_pow y x (2 * m), add_comm x (-y), add_pow (-y) x (2 * m),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  have hsub : (Finset.range (m + 1)).image (2 * ·) ⊆ Finset.range (2 * m + 1) := fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  rw [← Finset.sum_subset hsub, Finset.sum_image fun _ _ _ _ h ↦ by omega]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(even_two_mul j).neg_pow, show 2 * m - 2 * j = 2 * (m - j) by omega, pow_mul, pow_mul]; ring
  · intro r hr hnot; rcases Nat.even_or_odd r with ⟨j, rfl⟩ | ho
    · exact False.elim (hnot (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr
        (by have := Finset.mem_range.mp hr; omega), by omega⟩))
    · rw [ho.neg_pow]; ring

private lemma choose_two_mul_le {m j : ℕ} (hm : 1 ≤ m) (hj : j ≤ m) :
    (2 * m).choose (2 * j) ≤ m.choose j * (2 * m - 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hlhs : (2 * m).choose (2 * (j + 1)) * ((2 * j + 2) * (2 * j + 1)) =
        (2 * m).choose (2 * j) * (2 * (m - j)) * (2 * m - (2 * j + 1)) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, show (2 * m).choose (2 * j + 2) *
        ((2 * j + 2) * (2 * j + 1)) = ((2 * m).choose (2 * j + 2) * (2 * j + 2)) * (2 * j + 1)
          by ring, Nat.choose_succ_right_eq (2 * m) (2 * j + 1), mul_right_comm _ _ (2 * j + 1),
        Nat.choose_succ_right_eq (2 * m) (2 * j), show 2 * m - 2 * j = 2 * (m - j) by omega]
    have hrhs : (m.choose (j + 1) * (2 * m - 1) ^ (j + 1)) * ((2 * j + 2) * (2 * j + 1)) =
        (m.choose j * (2 * m - 1) ^ j) * (2 * (m - j)) * ((2 * j + 1) * (2 * m - 1)) := by
      rw [pow_succ, show (m.choose (j + 1) * ((2 * m - 1) ^ j * (2 * m - 1))) *
        ((2 * j + 2) * (2 * j + 1)) = (m.choose (j + 1) * (j + 1)) * 2 * (2 * m - 1) ^ j *
          ((2 * j + 1) * (2 * m - 1)) by ring, Nat.choose_succ_right_eq m j]; ring
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < (2 * j + 2) * (2 * j + 1) by positivity)
    rw [hlhs, hrhs]; exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (ih (Nat.le_of_succ_le hj)))
      ((show 2 * m - (2 * j + 1) ≤ 1 * (2 * m - 1) by omega).trans
        (Nat.mul_le_mul_right _ (by omega)))

/-- Complex two-point Bonami hypercontractive inequality (`1 ≤ m`, `u, v : ℂ`). -/
theorem bonami_two_point_pow_two_mul_le {m : ℕ} (hm : 1 ≤ m) (u v : ℂ) :
    (1 / 2 : ℝ) * (‖u + v‖ ^ (2 * m) + ‖u - v‖ ^ (2 * m)) ≤
      (‖u‖ ^ 2 + (2 * (m : ℝ) - 1) * ‖v‖ ^ 2) ^ m := by
  have hBC : |2 * inner ℝ u v| ≤ 2 * ‖u‖ * ‖v‖ := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (by norm_num)
  have hstep1 : ‖u + v‖ ^ (2 * m) + ‖u - v‖ ^ (2 * m) ≤
      (‖u‖ + ‖v‖) ^ (2 * m) + (‖u‖ - ‖v‖) ^ (2 * m) := by
    convert add_pow_add_sub_pow_le (A := ‖u‖ ^ 2 + ‖v‖ ^ 2) (by positivity) hBC m using 2 <;>
      rw [pow_mul] <;> [rw [norm_add_sq_real]; rw [norm_sub_sq_real]; skip; skip] <;> ring
  refine ((mul_le_mul_of_nonneg_left hstep1 (by positivity)).trans_eq
    (half_add_pow_two_mul_add_sub_pow_two_mul ‖u‖ ‖v‖ m)).trans ?_
  rw [add_comm (‖u‖ ^ 2), add_pow]; refine Finset.sum_le_sum fun j hj ↦ ?_
  have hc := choose_two_mul_le hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hchoose : ((2 * m).choose (2 * j) : ℝ) ≤ (m.choose j : ℝ) * (2 * (m : ℝ) - 1) ^ j := by
    rw [← show (((2 * m - 1 : ℕ) : ℝ)) = 2 * (m : ℝ) - 1 by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl]; exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hchoose (by positivity))
    (by positivity)).trans_eq (by rw [mul_pow]; ring)

/-- Rooted `L^(2m)` form of complex two-point Bonami hypercontractivity. -/
theorem rpow_bonami_two_point_pow_two_mul_le {m : ℕ} (hm : 1 ≤ m) (u v : ℂ) :
    ((1 / 2 : ℝ) * (‖u + v‖ ^ (2 * m) + ‖u - v‖ ^ (2 * m))) ^ (1 / (m : ℝ)) ≤
      ‖u‖ ^ 2 + (2 * (m : ℝ) - 1) * ‖v‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrhs_nn : 0 ≤ ‖u‖ ^ 2 + (2 * (m : ℝ) - 1) * ‖v‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm])
      (sq_nonneg _))
  refine (Real.rpow_le_rpow (by positivity) (bonami_two_point_pow_two_mul_le hm u v)
    (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hrhs_nn, mul_one_div_cancel hm_pos.ne', Real.rpow_one]

end Complex

namespace RandomMultiplicative

private lemma toReal_eLpNorm_eq_rpow_integral_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 1 ≤ m) {Z : Ω → ℝ} (hZ_nn : ∀ᵐ ω ∂P, 0 ≤ Z ω) (hZ : MemLp Z (m : ℝ≥0∞) P) :
    (eLpNorm Z (m : ℝ≥0∞) P).toReal = (∫ ω, Z ω ^ m ∂P) ^ (1 / (m : ℝ)) := by
  rw [hZ.eLpNorm_eq_integral_rpow_norm (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top m),
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ by positivity) _), ← one_div]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [hZ_nn] with ω hω; rw [Real.norm_of_nonneg hω, Real.rpow_natCast]

/-- Minkowski's triangle inequality in `L^m(P)` (`1 ≤ m`) for nonnegative `L^m` random variables. -/
theorem rpow_integral_add_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (hm : 1 ≤ m) {X Y : Ω → ℝ} (hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω) (hY_nn : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hX : MemLp X (m : ℝ≥0∞) P) (hY : MemLp Y (m : ℝ≥0∞) P) :
    (∫ ω, (X ω + Y ω) ^ m ∂P) ^ (1 / (m : ℝ)) ≤
      (∫ ω, X ω ^ m ∂P) ^ (1 / (m : ℝ)) + (∫ ω, Y ω ^ m ∂P) ^ (1 / (m : ℝ)) := by
  have hXY_nn : ∀ᵐ ω ∂P, 0 ≤ (X + Y) ω := by
    filter_upwards [hX_nn, hY_nn] with _ hx hy; exact add_nonneg hx hy
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hX.eLpNorm_ne_top,
    hY.eLpNorm_ne_top⟩) (eLpNorm_add_le (μ := P) (f := X) (g := Y) (p := (m : ℝ≥0∞))
      (by exact_mod_cast hm))
  rw [ENNReal.toReal_add hX.eLpNorm_ne_top hY.eLpNorm_ne_top,
    toReal_eLpNorm_eq_rpow_integral_pow hm hXY_nn (hX.add hY),
    toReal_eLpNorm_eq_rpow_integral_pow hm hX_nn hX,
    toReal_eLpNorm_eq_rpow_integral_pow hm hY_nn hY] at htoReal; exact htoReal

private noncomputable def boolUnif : Measure Bool :=
  (1 / 2 : ℝ≥0) • Measure.dirac false + (1 / 2 : ℝ≥0) • Measure.dirac true

private instance instIsProbabilityMeasureBoolUnifRMF : IsProbabilityMeasure boolUnif := by
  constructor; simp [boolUnif, ENNReal.inv_two_add_inv_two]

private def boolSign (b : Bool) : ℂ := if b then 1 else -1

private lemma map_boolSign_boolUnif : boolUnif.map boolSign =
    TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ) := by
  have hmB : Measurable boolSign := measurable_of_countable _
  have hmC : Measurable (Complex.ofReal : ℝ → ℂ) := Complex.continuous_ofReal.measurable
  rw [boolUnif, TauCeti.Probability.rademacherMeasure_eq, Measure.map_add _ _ hmB,
    Measure.map_add _ _ hmC, Measure.map_smul _ hmB.aemeasurable,
    Measure.map_smul _ hmB.aemeasurable, Measure.map_smul _ hmC.aemeasurable,
    Measure.map_smul _ hmC.aemeasurable]; simp [Measure.map_dirac, boolSign]

private def finsetFinSuccEquiv (n : ℕ) : Finset (Fin (n + 1)) ≃ Bool × Finset (Fin n) where
  toFun A := (decide ((0 : Fin (n + 1)) ∈ A), Finset.univ.filter fun i ↦ i.succ ∈ A)
  invFun p := if p.1 then insert 0 (p.2.map ⟨Fin.succ, Fin.succ_injective n⟩)
    else p.2.map ⟨Fin.succ, Fin.succ_injective n⟩
  left_inv A := by
    by_cases h0 : (0 : Fin (n + 1)) ∈ A <;> simp only [h0, decide_true, decide_false, ↓reduceIte]
      <;> (ext j; exact Fin.cases (by simp [h0]) (fun i ↦ by simp) j)
  right_inv := by rintro ⟨_ | _, B⟩ <;> refine Prod.ext (by simp) ?_ <;> ext i <;> simp

private lemma sum_univ_finset_fin_succ {M : Type*} [AddCommMonoid M] (n : ℕ)
    (g : Finset (Fin (n + 1)) → M) : ∑ A : Finset (Fin (n + 1)), g A =
      (∑ B : Finset (Fin n), g (B.map ⟨Fin.succ, Fin.succ_injective n⟩)) +
        ∑ B : Finset (Fin n), g (insert 0 (B.map ⟨Fin.succ, Fin.succ_injective n⟩)) := by
  rw [← (finsetFinSuccEquiv n).symm.sum_comp g, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

private lemma rpow_integral_fin_boolSign_le (n : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (c : Finset (Fin n) → ℂ) :
    (∫ σ : Fin n → Bool, ‖∑ A : Finset (Fin n), c A * ∏ i ∈ A, boolSign (σ i)‖ ^ (2 * m)
      ∂(Measure.pi fun _ : Fin n ↦ boolUnif)) ^ (1 / (m : ℝ)) ≤
      ∑ A : Finset (Fin n), (2 * (m : ℝ) - 1) ^ A.card * ‖c A‖ ^ 2 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have h2m_nn : (0 : ℝ) ≤ 2 * (m : ℝ) - 1 := by linarith
  induction n with
  | zero =>
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := Finset.univ_unique
    simp only [huniv, Finset.sum_singleton, Finset.prod_empty, mul_one, Finset.card_empty,
      pow_zero, one_mul, integral_const, probReal_univ, one_smul]
    rw [pow_mul, ← Real.rpow_natCast _ m, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  | succ n ih =>
    let sEmb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
    let U : (Fin n → Bool) → ℂ := fun τ ↦ ∑ B, c (B.map sEmb) * ∏ i ∈ B, boolSign (τ i)
    let V : (Fin n → Bool) → ℂ := fun τ ↦ ∑ B, c (insert 0 (B.map sEmb)) * ∏ i ∈ B, boolSign (τ i)
    have hsplit (b : Bool) (τ : Fin n → Bool) : (∑ A : Finset (Fin (n + 1)), c A *
        ∏ i ∈ A, boolSign (Fin.cons (α := fun _ ↦ Bool) b τ i)) = U τ + boolSign b * V τ := by
      rw [sum_univ_finset_fin_succ]; congr 1
      · exact Finset.sum_congr rfl fun B _ ↦ by simp [sEmb]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ ↦ ?_
        rw [Finset.prod_insert (by simp), Fin.cons_zero, Finset.prod_map]
        simp only [sEmb, Function.Embedding.coeFn_mk, Fin.cons_succ]; ring
    have hint_eq : ∫ σ : Fin (n + 1) → Bool,
          ‖∑ A : Finset (Fin (n + 1)), c A * ∏ i ∈ A, boolSign (σ i)‖ ^ (2 * m)
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ boolUnif) =
        ∫ τ : Fin n → Bool, (1 / 2 : ℝ) * (‖U τ + V τ‖ ^ (2 * m) + ‖U τ - V τ‖ ^ (2 * m))
          ∂(Measure.pi fun _ : Fin n ↦ boolUnif) := by
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ boolUnif) 0).symm
      rw [← hmp.integral_comp' (g := fun σ ↦
        ‖∑ A : Finset (Fin (n + 1)), c A * ∏ i ∈ A, boolSign (σ i)‖ ^ (2 * m)),
        integral_prod _ Integrable.of_finite]
      have hcons (b : Bool) (τ : Fin n → Bool) :
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm (b, τ) =
            Fin.cons (α := fun _ ↦ Bool) b τ := by
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply]; exact Fin.insertNth_zero' b τ
      simp_rw [hcons, hsplit]; rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
      have hb (b : Bool) : boolUnif.real {b} = 1 / 2 := by cases b <;> simp [Measure.real, boolUnif]
      simp only [hb, smul_eq_mul, boolSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul,
        ← sub_eq_add_neg]
      rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite]; ring
    rw [hint_eq]
    have hbon := integral_mono (μ := Measure.pi fun _ : Fin n ↦ boolUnif) Integrable.of_finite
      Integrable.of_finite fun τ ↦ Complex.bonami_two_point_pow_two_mul_le hm (U τ) (V τ)
    have hscaleV : (∫ τ, ((2 * (m : ℝ) - 1) * ‖V τ‖ ^ 2) ^ m
          ∂(Measure.pi fun _ : Fin n ↦ boolUnif)) ^ (1 / (m : ℝ)) = (2 * (m : ℝ) - 1) *
        (∫ τ, ‖V τ‖ ^ (2 * m) ∂(Measure.pi fun _ : Fin n ↦ boolUnif)) ^ (1 / (m : ℝ)) := by
      simp_rw [mul_pow, ← pow_mul]; rw [integral_const_mul, Real.mul_rpow (pow_nonneg h2m_nn m)
        (integral_nonneg fun _ ↦ by positivity), ← Real.rpow_natCast _ m, ← Real.rpow_mul h2m_nn,
        mul_one_div_cancel hm_pos.ne', Real.rpow_one]
    refine (((Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hbon (by positivity)).trans
      (rpow_integral_add_pow_le hm (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall fun _ ↦ by positivity) MemLp.of_discrete
        MemLp.of_discrete)).trans_eq (by simp_rw [← pow_mul ‖_‖ 2 m]; rw [hscaleV])).trans ?_
    refine (add_le_add (ih fun B ↦ c (B.map sEmb))
      (mul_le_mul_of_nonneg_left (ih fun B ↦ c (insert 0 (B.map sEmb))) h2m_nn)).trans_eq ?_
    rw [sum_univ_finset_fin_succ, Finset.mul_sum]; congr 1
    · exact Finset.sum_congr rfl fun B _ ↦ by dsimp [sEmb]; rw [Finset.card_map]
    · refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, pow_succ]; dsimp [sEmb]; ring

/-- Multilinear Bonami hypercontractivity over any finite index set `S` for mutually independent
complexified Rademacher random variables. -/
theorem rpow_integral_norm_sum_powerset_rademacherComplex_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ι → Ω → ℂ} {S : Finset ι}
    (hindep : iIndepFun (fun p : S ↦ ε p.val) P)
    (hlaw : ∀ p ∈ S,
      HasLaw (ε p) (TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ)) P)
    {m : ℕ} (hm : 1 ≤ m) (c : Finset ι → ℂ) :
    (∫ ω, ‖∑ A ∈ S.powerset, c A * ∏ p ∈ A, ε p ω‖ ^ (2 * m) ∂P) ^ (1 / (m : ℝ)) ≤
      ∑ A ∈ S.powerset, (2 * (m : ℝ) - 1) ^ A.card * ‖c A‖ ^ 2 := by
  classical
  let e : Fin S.card ≃ S := S.equivFin.symm
  let emb : Fin S.card ↪ ι := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hmeas : ∀ i : Fin S.card, AEMeasurable (ε (emb i)) P := fun i ↦
    (hlaw (e i).val (e i).property).aemeasurable
  have hmap : P.map (fun ω (i : Fin S.card) ↦ ε (emb i) ω) =
      (Measure.pi fun _ : Fin S.card ↦ boolUnif).map (fun σ i ↦ boolSign (σ i)) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).mp (hindep.precomp e.injective),
      Measure.pi_map_pi fun _ ↦ (measurable_of_countable _).aemeasurable]
    congr 1; funext i; dsimp [emb]; rw [map_boolSign_boolUnif, (hlaw (e i).val
        (e i).property).map_eq]
  have hpow : S.powerset = (Finset.univ : Finset (Finset (Fin S.card))).map
      ⟨fun B ↦ B.map emb, Finset.map_injective emb⟩ := by
    ext A; simp only [Finset.mem_powerset, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    refine ⟨fun hA ↦ ⟨Finset.univ.filter fun i ↦ emb i ∈ A, ?_⟩, ?_⟩
    · ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hi, hxeq⟩ ↦ hxeq ▸ hi, fun hx ↦ ⟨e.symm ⟨x, hA hx⟩, by simp [emb, hx],
        by simp [emb]⟩⟩
    · rintro ⟨B, rfl⟩ x hx; rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩; exact (e i).property
  let Ψ : (Fin S.card → ℂ) → ℝ := fun g ↦
    ‖∑ B : Finset (Fin S.card), c (B.map emb) * ∏ i ∈ B, g i‖ ^ (2 * m)
  have hΨ : Continuous Ψ := by fun_prop
  have hl : (fun ω ↦ ‖∑ A ∈ S.powerset, c A * ∏ p ∈ A, ε p ω‖ ^ (2 * m)) =
      fun ω ↦ Ψ (fun i ↦ ε (emb i) ω) := by ext ω; simp [Ψ, hpow]
  rw [hl, ← integral_map (AEMeasurable.of_eval hmeas) hΨ.aestronglyMeasurable, hmap,
    integral_map (measurable_of_countable _).aemeasurable hΨ.aestronglyMeasurable]
  exact (rpow_integral_fin_boolSign_le S.card hm (fun B ↦ c (B.map emb))).trans_eq (by simp [hpow])

section RMFMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ}

private lemma le_pow_of_rpow_one_div_le {x y : ℝ} {m : ℕ} (hm : 1 ≤ m) (hx : 0 ≤ x)
    (h : x ^ (1 / (m : ℝ)) ≤ y) : x ≤ y ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hx _) h m
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hm_pos.ne',
    Real.rpow_one] at hpow

/-- Multilinear Bonami tensorization for a Rademacher RMF over any finite set of primes `S`. -/
theorem IsRademacherRMF.rpow_integral_norm_sum_powerset_le (hf : IsRademacherRMF f P)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {m : ℕ} (hm : 1 ≤ m) (c : Finset ℕ → ℂ) :
    (∫ ω, ‖∑ A ∈ S.powerset, c A * ∏ p ∈ A, f p ω‖ ^ (2 * m) ∂P) ^ (1 / (m : ℝ)) ≤
      ∑ A ∈ S.powerset, (2 * (m : ℝ) - 1) ^ A.card * ‖c A‖ ^ 2 :=
  rpow_integral_norm_sum_powerset_rademacherComplex_le
    (hf.iIndepFun_of_injective Subtype.val_injective fun p ↦ hS p.val p.property)
    (fun p hp ↦ hf.hasLaw_prime ⟨p, hS p hp⟩) hm c

private lemma sum_powerset_singleton_eq {M : Type*} [AddCommMonoid M] (S : Finset ℕ)
    (g : Finset ℕ → M) (hg : ∀ A ∈ S.powerset, A.card ≠ 1 → g A = 0) :
    ∑ A ∈ S.powerset, g A = ∑ p ∈ S, g {p} := by
  have hsub : S.image (fun p ↦ ({p} : Finset ℕ)) ⊆ S.powerset := fun A hA ↦ by
    rcases Finset.mem_image.mp hA with ⟨p, hp, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hp)
  rw [← Finset.sum_subset hsub, Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
  intro A hA hnot; refine hg A hA fun h1 ↦ hnot ?_; obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
  exact Finset.mem_image_of_mem _ (Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hA))

/-- Even moment bound for Rademacher prime linear combinations (`1 ≤ m`). -/
theorem IsRademacherRMF.integral_norm_sum_primes_pow_two_mul_le (hf : IsRademacherRMF f P)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (a : ℕ → ℂ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, ‖∑ p ∈ S, a p * f p ω‖ ^ (2 * m) ∂P ≤
      (2 * (m : ℝ) - 1) ^ m * (∑ p ∈ S, ‖a p‖ ^ 2) ^ m := by
  let c : Finset ℕ → ℂ := fun A ↦ if A.card = 1 then ∑ p ∈ A, a p else 0
  have hsum_eq (ω : Ω) : ∑ p ∈ S, a p * f p ω = ∑ A ∈ S.powerset, c A * ∏ p ∈ A, f p ω := by
    rw [sum_powerset_singleton_eq S _ fun A _ h1 ↦ by simp [c, h1]]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [c]
  have hrhs_eq : ∑ A ∈ S.powerset, (2 * (m : ℝ) - 1) ^ A.card * ‖c A‖ ^ 2 =
      (2 * (m : ℝ) - 1) * ∑ p ∈ S, ‖a p‖ ^ 2 := by
    rw [sum_powerset_singleton_eq S _ fun A _ h1 ↦ by simp [c, h1], Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [c]
  have hroot := hf.rpow_integral_norm_sum_powerset_le S hS hm c
  simp_rw [← hsum_eq, hrhs_eq] at hroot
  exact (le_pow_of_rpow_one_div_le hm (integral_nonneg fun _ ↦ by positivity) hroot).trans_eq
    (mul_pow _ _ m)

/-- Sharper integer-order Harper moment inequality for Steinhaus RMFs (weight `ζ ^ m`). -/
theorem IsSteinhausRMF.integral_norm_sum_pow_two_mul_le (hf : IsSteinhausRMF f P) (m N : ℕ)
    (a : ℕ → ℂ) : ∫ ω, ‖∑ n ∈ Finset.Icc 1 N, a n * f n ω‖ ^ (2 * m) ∂P ≤
      (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.zeta ^ m) n : ℝ) * ‖a n‖ ^ 2) ^ m := by
  let K : Finset (Fin m → ℕ) := Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 N
  let R : Finset ℕ := K.image fun b ↦ ∏ i, b i
  let T : ℕ → Finset (Fin m → ℕ) := fun r ↦ K.filter fun b ↦ ∏ i, b i = r
  let c : ℕ → ℂ := fun r ↦ ∑ b ∈ T r, ∏ i : Fin m, a (b i)
  have hmaps : ∀ b ∈ K, (∏ i, b i) ∈ R := fun _ hb ↦ Finset.mem_image_of_mem _ hb
  have hR1 : ∀ r ∈ R, 1 ≤ r := fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨b, hbK, rfl⟩
    exact Finset.one_le_prod fun i _ ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hbK i)).1
  have hfmul (b : Fin m → ℕ) (hb : ∀ i, 1 ≤ b i) (ω : Ω) :
      ∏ i : Fin m, f (b i) ω = f (∏ i : Fin m, b i) ω := by
    suffices ∀ s : Finset (Fin m), ∏ i ∈ s, f (b i) ω = f (∏ i ∈ s, b i) ω from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp [hf.map_one ω]
    | @insert i s his ih => rw [Finset.prod_insert his, Finset.prod_insert his, ih,
        hf.map_mul ω (hb i) (Finset.one_le_prod fun j _ ↦ hb j)]
  have hnorm_eq (ω : Ω) : ‖∑ n ∈ Finset.Icc 1 N, a n * f n ω‖ ^ (2 * m) =
      ‖∑ r ∈ R, c r * f r ω‖ ^ 2 := by
    rw [mul_comm 2 m, pow_mul, ← norm_pow]; congr 2
    rw [Finset.sum_pow', show (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 N) = K from rfl,
      ← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [c, T]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b hb ↦ ?_
    rcases Finset.mem_filter.mp hb with ⟨hbK, rfl⟩; rw [Finset.prod_mul_distrib,
      hfmul b (fun i ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hbK i)).1) ω]
  simp_rw [hnorm_eq]; rw [hf.integral_norm_sq_sum R hR1 c]
  have hcs : ∀ r ∈ R, ‖c r‖ ^ 2 ≤ ∑ b ∈ T r,
      ((ArithmeticFunction.zeta ^ m) (∏ i, b i) : ℝ) * ∏ i : Fin m, ‖a (b i)‖ ^ 2 := fun r hr ↦ by
    have hr1 := hR1 r hr
    have hT_sub : T r ⊆ (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 r).filter
        (fun b ↦ ∏ i, b i = r) := fun b hb ↦ by
      rcases Finset.mem_filter.mp hb with ⟨hbK, hprod⟩
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hbK i)).1,
          Nat.le_of_dvd hr1 (hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i))⟩, hprod⟩
    have hcard : ((T r).card : ℝ) ≤ ((ArithmeticFunction.zeta ^ m) r : ℝ) := by
      rw [← ArithmeticFunction.zeta_pow_apply_eq_card_Icc m hr1]
      exact_mod_cast Finset.card_le_card hT_sub
    calc ‖c r‖ ^ 2 ≤ (∑ _ ∈ T r, (1 : ℝ) ^ 2) * ∑ b ∈ T r, ‖∏ i : Fin m, a (b i)‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _)
            (by simpa using norm_sum_le (T r) (fun b ↦ ∏ i : Fin m, a (b i))) 2).trans
            (Finset.sum_mul_sq_le_sq_mul_sq (T r) _ _)
      _ ≤ ((ArithmeticFunction.zeta ^ m) r : ℝ) * ∑ b ∈ T r, ∏ i : Fin m, ‖a (b i)‖ ^ 2 := by
          simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]; exact mul_le_mul hcard
            (le_of_eq (Finset.sum_congr rfl fun b _ ↦ by rw [norm_prod, Finset.prod_pow]))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
      _ = ∑ b ∈ T r,
            ((ArithmeticFunction.zeta ^ m) (∏ i, b i) : ℝ) * ∏ i : Fin m, ‖a (b i)‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b hb ↦ by
            rw [(Finset.mem_filter.mp hb).2]
  refine ((Finset.sum_le_sum hcs).trans_eq (Finset.sum_fiberwise_of_maps_to hmaps _)).trans ?_
  rw [Finset.sum_pow']; refine Finset.sum_le_sum fun b _ ↦ ?_; rw [Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  rw [← Nat.cast_prod]; exact_mod_cast ArithmeticFunction.zeta_pow_prod_le Finset.univ m b

private lemma squarefree_prod_of_prime {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    Squarefree (∏ p ∈ A, p) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p B hpB ih =>
    have hp := hA p (Finset.mem_insert_self p B)
    have hB : ∀ q ∈ B, q.Prime := fun q hq ↦ hA q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpB, Nat.squarefree_mul (Nat.coprime_prod_right_iff.mpr fun q hq ↦
      (Nat.coprime_primes hp (hB q hq)).mpr fun heq ↦ hpB (heq ▸ hq))]
    exact ⟨hp.squarefree, ih hB⟩

private lemma sum_powerset_primes_ite_eq {M : Type*} [AddCommMonoid M] (N : ℕ)
    (G : Finset ℕ → ℕ → M) : ∑ A ∈ ((Finset.Icc 1 N).filter Nat.Prime).powerset,
      (if (∏ p ∈ A, p) ≤ N then G A (∏ p ∈ A, p) else 0) =
    ∑ n ∈ (Finset.Icc 1 N).filter Squarefree, G n.primeFactors n := by
  rw [← Finset.sum_filter]; symm; refine Finset.sum_bij (fun n _ ↦ n.primeFactors)
    (fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnI, hsq⟩; have hnN := (Finset.mem_Icc.mp hnI).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun p hp ↦ ?_,
        (Nat.prod_primeFactors_of_squarefree hsq).le.trans hnN⟩
      have hp' := Nat.prime_of_mem_primeFactors hp; exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp'.one_le, (Nat.le_of_mem_primeFactors hp).trans hnN⟩, hp'⟩)
    (fun _ h₁ _ h₂ heq ↦ by
      rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp h₁).2,
        ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp h₂).2, heq])
    (fun A hA ↦ by
      rcases Finset.mem_filter.mp hA with ⟨hAS, hle⟩
      have hAp : ∀ p ∈ A, p.Prime := fun p hp ↦
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hAS hp)).2
      exact ⟨∏ p ∈ A, p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.one_le_prod fun p hp ↦
        (hAp p hp).one_le, hle⟩, squarefree_prod_of_prime hAp⟩, Nat.primeFactors_prod hAp⟩)
    fun _ hn ↦ by rw [Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hn).2]

/-- Integer-order Harper moment inequality for Rademacher RMFs (`1 ≤ m`, weight `ζ ^ (2m - 1)`). -/
theorem IsRademacherRMF.integral_norm_sum_pow_two_mul_le (hf : IsRademacherRMF f P) {m : ℕ}
    (hm : 1 ≤ m) (N : ℕ) (a : ℕ → ℂ) :
    ∫ ω, ‖∑ n ∈ Finset.Icc 1 N, a n * f n ω‖ ^ (2 * m) ∂P ≤
      (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.zeta ^ (2 * m - 1)) n : ℝ) * ‖a n‖ ^ 2) ^ m := by
  rcases Nat.eq_zero_or_pos N with rfl | _; · simp [show m ≠ 0 by omega]
  let S : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime
  let c : Finset ℕ → ℂ := fun A ↦ if (∏ p ∈ A, p) ≤ N then a (∏ p ∈ A, p) else 0
  have hsum_eq (ω : Ω) :
      ∑ n ∈ Finset.Icc 1 N, a n * f n ω = ∑ A ∈ S.powerset, c A * ∏ p ∈ A, f p ω := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, a n * f n ω =
        ∑ n ∈ (Finset.Icc 1 N).filter Squarefree, a n * f n ω :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnsq ↦ by
        simp [hf.apply_of_not_squarefree ω fun h ↦ hnsq (Finset.mem_filter.mpr ⟨hn, h⟩)]).symm
    simp_rw [h1, c, ite_mul, zero_mul]
    rw [sum_powerset_primes_ite_eq N (fun A n ↦ a n * ∏ p ∈ A, f p ω)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_; rcases Finset.mem_filter.mp hn with ⟨hnI, hsq⟩
    rw [hf.eq_ite_prod_primeFactors ω (by linarith [(Finset.mem_Icc.mp hnI).1]), ite_eq_left hsq]
  have hrhs_le : ∑ A ∈ S.powerset, (2 * (m : ℝ) - 1) ^ A.card * ‖c A‖ ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.zeta ^ (2 * m - 1)) n : ℝ) * ‖a n‖ ^ 2 := by
    have hc_ite : ∑ A ∈ S.powerset, (2 * (m : ℝ) - 1) ^ A.card * ‖c A‖ ^ 2 = ∑ A ∈ S.powerset,
        (if (∏ p ∈ A, p) ≤ N then (2 * (m : ℝ) - 1) ^ A.card * ‖a (∏ p ∈ A, p)‖ ^ 2 else 0) :=
      Finset.sum_congr rfl fun A _ ↦ by dsimp [c]; split_ifs <;> simp
    rw [hc_ite, sum_powerset_primes_ite_eq N (fun A n ↦ (2 * (m : ℝ) - 1) ^ A.card * ‖a n‖ ^ 2)]
    have hsq_eq : ∀ n ∈ (Finset.Icc 1 N).filter Squarefree,
        (2 * (m : ℝ) - 1) ^ n.primeFactors.card * ‖a n‖ ^ 2 =
          ((ArithmeticFunction.zeta ^ (2 * m - 1)) n : ℝ) * ‖a n‖ ^ 2 := fun n hn ↦ by
      rw [ArithmeticFunction.zeta_pow_of_squarefree (2 * m - 1) (Finset.mem_filter.mp hn).2,
        Nat.cast_pow, Nat.cast_sub (by omega)]; push_cast; rfl
    rw [Finset.sum_congr rfl hsq_eq]; exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
  have hroot := (hf.rpow_integral_norm_sum_powerset_le S
    (fun _ hp ↦ (Finset.mem_filter.mp hp).2) hm c).trans hrhs_le
  simp_rw [← hsum_eq] at hroot
  exact le_pow_of_rpow_one_div_le hm (integral_nonneg fun _ ↦ by positivity) hroot

private lemma integral_rpow_two_mul_le_of_pow_ceil_le {Z : Ω → ℂ} {B R : ℝ}
    (hZ_meas : AEStronglyMeasurable Z P) (hZ_bd : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ B) (hR : 0 ≤ R) {k : ℝ}
    (hk : 1 ≤ k) (hint_ceil : ∫ ω, ‖Z ω‖ ^ (2 * ⌈k⌉₊) ∂P ≤ R ^ ⌈k⌉₊) :
    ∫ ω, ‖Z ω‖ ^ (2 * k) ∂P ≤ R ^ k := by
  let m : ℕ := ⌈k⌉₊
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm; have hk_pos : 0 < 2 * k := by linarith
  let p : ℝ≥0∞ := ENNReal.ofReal (2 * k); let q : ℝ≥0∞ := ((2 * m : ℕ) : ℝ≥0∞)
  have hpq : p ≤ q := (ENNReal.ofReal_le_ofReal
    (by push_cast; linarith [Nat.le_ceil k])).trans_eq (ENNReal.ofReal_natCast (2 * m))
  have hLp (r : ℝ≥0∞) : MemLp Z r P := MemLp.of_bound hZ_meas B hZ_bd
  have hmono := ENNReal.toReal_mono (hLp q).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := Z) hpq)
  rw [(hLp p).eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hk_pos).ne'
      ENNReal.ofReal_ne_top, (hLp q).eLpNorm_eq_integral_rpow_norm (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top _), ENNReal.toReal_ofReal hk_pos.le, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Real.rpow_natCast _ _)] at hmono
  have hint_p_nn : 0 ≤ ∫ ω, ‖Z ω‖ ^ (2 * k) ∂P := integral_nonneg fun _ ↦ by positivity
  have hint_q_nn : 0 ≤ ∫ ω, ‖Z ω‖ ^ (2 * m) ∂P := integral_nonneg fun _ ↦ by positivity
  calc ∫ ω, ‖Z ω‖ ^ (2 * k) ∂P = ((∫ ω, ‖Z ω‖ ^ (2 * k) ∂P) ^ (2 * k)⁻¹) ^ (2 * k) := by
        rw [← Real.rpow_mul hint_p_nn, inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
    _ ≤ (∫ ω, ‖Z ω‖ ^ (2 * m) ∂P) ^ (k / (m : ℝ)) := by
        refine (Real.rpow_le_rpow (Real.rpow_nonneg hint_p_nn _) hmono hk_pos.le).trans_eq ?_
        rw [← Real.rpow_mul hint_q_nn]; congr 1; push_cast; field_simp
    _ ≤ R ^ k := (Real.rpow_le_rpow hint_q_nn hint_ceil (div_nonneg (by linarith)
        hm_pos.le)).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hR,
          mul_div_cancel₀ k hm_pos.ne'])

omit [IsProbabilityMeasure P] in
private lemma sum_rmf_meas_bound (hmeas : ∀ n, AEMeasurable (f n) P)
    (hbd : ∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ 1) (s : Finset ℕ) (a : ℕ → ℂ) :
    AEStronglyMeasurable (fun ω ↦ ∑ n ∈ s, a n * f n ω) P ∧
      ∀ᵐ ω ∂P, ‖∑ n ∈ s, a n * f n ω‖ ≤ ∑ n ∈ s, ‖a n‖ := by
  refine ⟨Finset.aestronglyMeasurable_fun_sum s fun n _ ↦
    aestronglyMeasurable_const.mul (hmeas n).aestronglyMeasurable, ?_⟩
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr fun n _ ↦ hbd n] with ω hω
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hω n hn))

/-- Harper's fractional even moment inequality for Steinhaus random multiplicative functions. -/
theorem IsSteinhausRMF.integral_norm_sum_rpow_two_mul_le (hf : IsSteinhausRMF f P) {k : ℝ}
    (hk : 1 ≤ k) (N : ℕ) (a : ℕ → ℂ) :
    ∫ ω, ‖∑ n ∈ Finset.Icc 1 N, a n * f n ω‖ ^ (2 * k) ∂P ≤
      (∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.zeta ^ (2 * ⌈k⌉₊ - 1)) n : ℝ) * ‖a n‖ ^ 2) ^ k := by
  have hm : 1 ≤ ⌈k⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  obtain ⟨hmeas, hbd⟩ := sum_rmf_meas_bound hf.aemeasurable hf.ae_norm_le_one (Finset.Icc 1 N) a
  refine integral_rpow_two_mul_le_of_pow_ceil_le hmeas hbd
    (Finset.sum_nonneg fun _ _ ↦ by positivity) hk
    ((hf.integral_norm_sum_pow_two_mul_le ⌈k⌉₊ N a).trans (pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_le_sum fun n _ ↦
        mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) _))
  exact_mod_cast ArithmeticFunction.zeta_pow_mono (by omega) n

/-- Harper's fractional even moment inequality for Rademacher random multiplicative functions. -/
theorem IsRademacherRMF.integral_norm_sum_rpow_two_mul_le (hf : IsRademacherRMF f P) {k : ℝ}
    (hk : 1 ≤ k) (N : ℕ) (a : ℕ → ℂ) :
    ∫ ω, ‖∑ n ∈ Finset.Icc 1 N, a n * f n ω‖ ^ (2 * k) ∂P ≤
      (∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.zeta ^ (2 * ⌈k⌉₊ - 1)) n : ℝ) * ‖a n‖ ^ 2) ^ k := by
  have hm : 1 ≤ ⌈k⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  obtain ⟨hmeas, hbd⟩ := sum_rmf_meas_bound hf.aemeasurable hf.ae_norm_le_one (Finset.Icc 1 N) a
  exact integral_rpow_two_mul_le_of_pow_ceil_le hmeas hbd
    (Finset.sum_nonneg fun _ _ ↦ by positivity) hk (hf.integral_norm_sum_pow_two_mul_le hm N a)

private lemma rpow_sum_zeta_pow_mul_norm_sq_le {k M : ℝ} (hk : 1 ≤ k) (hM0 : 0 ≤ M) {N : ℕ}
    (hN : 1 ≤ N) {a : ℕ → ℂ} (ha : ∀ n ∈ Finset.Icc 1 N, ‖a n‖ ≤ M) :
    (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.zeta ^ (2 * ⌈k⌉₊ - 1)) n : ℝ) * ‖a n‖ ^ 2) ^ k ≤
      M ^ (2 * k) * (N : ℝ) ^ k * (1 + Real.log (N : ℝ)) ^ (2 * k * ((⌈k⌉₊ : ℝ) - 1)) := by
  have hm : 1 ≤ ⌈k⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hN))
  have h1 : ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.zeta ^ (2 * ⌈k⌉₊ - 1)) n : ℝ) * ‖a n‖ ^ 2 ≤
      M ^ 2 * ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.zeta ^ (2 * ⌈k⌉₊ - 1)) n : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n hn ↦ by
      rw [mul_comm (M ^ 2)]; exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (ha n hn) 2) (Nat.cast_nonneg _)
  have hsum := h1.trans (mul_le_mul_of_nonneg_left
    (ArithmeticFunction.sum_Icc_zeta_pow_le (by omega) hN) (sq_nonneg M))
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum
    (by linarith)).trans_eq ?_
  rw [Real.mul_rpow (sq_nonneg M) (by positivity),
    Real.mul_rpow (Nat.cast_nonneg N) (pow_nonneg hlog_nn _), ← mul_assoc, ← Real.rpow_natCast M 2,
    ← Real.rpow_mul hM0, ← Real.rpow_natCast (1 + Real.log (N : ℝ)), ← Real.rpow_mul hlog_nn]
  congr 2; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

/-- Uniform-coefficient Harper moment estimate for Steinhaus RMFs (`1 ≤ k`, `1 ≤ N`). -/
theorem IsSteinhausRMF.integral_norm_sum_rpow_two_mul_le_of_norm_le (hf : IsSteinhausRMF f P)
    {k M : ℝ} (hk : 1 ≤ k) (hM0 : 0 ≤ M) {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℂ}
    (ha : ∀ n ∈ Finset.Icc 1 N, ‖a n‖ ≤ M) :
    ∫ ω, ‖∑ n ∈ Finset.Icc 1 N, a n * f n ω‖ ^ (2 * k) ∂P ≤
      M ^ (2 * k) * (N : ℝ) ^ k * (1 + Real.log (N : ℝ)) ^ (2 * k * ((⌈k⌉₊ : ℝ) - 1)) :=
  (hf.integral_norm_sum_rpow_two_mul_le hk N a).trans
    (rpow_sum_zeta_pow_mul_norm_sq_le hk hM0 hN ha)

/-- Uniform-coefficient Harper moment estimate for Rademacher RMFs (`1 ≤ k`, `1 ≤ N`). -/
theorem IsRademacherRMF.integral_norm_sum_rpow_two_mul_le_of_norm_le (hf : IsRademacherRMF f P)
    {k M : ℝ} (hk : 1 ≤ k) (hM0 : 0 ≤ M) {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℂ}
    (ha : ∀ n ∈ Finset.Icc 1 N, ‖a n‖ ≤ M) :
    ∫ ω, ‖∑ n ∈ Finset.Icc 1 N, a n * f n ω‖ ^ (2 * k) ∂P ≤
      M ^ (2 * k) * (N : ℝ) ^ k * (1 + Real.log (N : ℝ)) ^ (2 * k * ((⌈k⌉₊ : ℝ) - 1)) :=
  (hf.integral_norm_sum_rpow_two_mul_le hk N a).trans
    (rpow_sum_zeta_pow_mul_norm_sq_le hk hM0 hN ha)

end RMFMoments

private abbrev witnessCoeff (n : ℕ) : ℂ := if n = 1 then 1 else Complex.I

private lemma mem_Icc_harper_witness_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hmeas : ∀ n, AEMeasurable (f n) P)
    (hbd : ∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ 1)
    (hsq : ∫ ω, ‖∑ n ∈ Finset.Icc 1 2, witnessCoeff n * f n ω‖ ^ 2 ∂P = 2)
    (hub : ∫ ω, ‖∑ n ∈ Finset.Icc 1 2, witnessCoeff n * f n ω‖ ^ (2 * (2 : ℝ)) ∂P ≤
      (∑ n ∈ Finset.Icc 1 2, ((ArithmeticFunction.zeta ^ (2 * ⌈(2 : ℝ)⌉₊ - 1)) n : ℝ) *
        ‖witnessCoeff n‖ ^ 2) ^ (2 : ℝ)) :
    (∫ ω, ‖∑ n ∈ Finset.Icc 1 2, witnessCoeff n * f n ω‖ ^ (2 * (2 : ℝ)) ∂P) ∈
      Set.Icc (3 : ℝ) 16 := by
  obtain ⟨hZ_meas, hZ_bd0⟩ := sum_rmf_meas_bound hmeas hbd (Finset.Icc 1 2) witnessCoeff
  have hLp (r : ℝ≥0∞) : MemLp (fun ω ↦ ∑ n ∈ Finset.Icc 1 2, witnessCoeff n * f n ω) r P :=
    MemLp.of_bound hZ_meas _ hZ_bd0
  refine ⟨?_, hub.trans_eq ?_⟩
  · have h4 := (hLp 4).integrable_norm_pow (by decide)
    have h14 : Integrable (fun ω ↦ (1 : ℝ) +
        ‖∑ n ∈ Finset.Icc 1 2, witnessCoeff n * f n ω‖ ^ 4) P := (integrable_const 1).add h4
    have hle := integral_mono (((hLp 2).integrable_norm_pow (by decide)).const_mul 2) h14 fun ω ↦ by
      dsimp only; nlinarith [sq_nonneg (‖∑ n ∈ Finset.Icc 1 2, witnessCoeff n * f n ω‖ ^ 2 - 1)]
    rw [integral_const_mul, hsq, integral_add (integrable_const 1) h4, integral_const,
      probReal_univ, one_smul] at hle
    rw [show (2 : ℝ) * (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num]; simpa [Real.rpow_natCast] using
      show (3 : ℝ) ≤ ∫ ω, ‖∑ n ∈ Finset.Icc 1 2, witnessCoeff n * f n ω‖ ^ 4 ∂P by linarith
  · have hz2 : (ArithmeticFunction.zeta ^ 3) 2 = 3 := by
      rw [ArithmeticFunction.zeta_pow_of_squarefree 3 Nat.prime_two.squarefree,
        Nat.prime_two.primeFactors, Finset.card_singleton, pow_one]
    rw [show ⌈(2 : ℝ)⌉₊ = 2 by norm_num, show 2 * 2 - 1 = 3 from rfl,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
      ArithmeticFunction.zeta_pow_apply_one 3, hz2]; simp [witnessCoeff]; norm_num

/-- Non-vacuity witness for Steinhaus RMFs at `N = 2`, complex weights `(1, I)`, and `k = 2`. -/
theorem exists_isSteinhausRMF_moment_witness_two :
    ∃ (f : ℕ → (Nat.Primes → ℂ) → ℂ) (P : Measure (Nat.Primes → ℂ)),
      IsProbabilityMeasure P ∧ IsSteinhausRMF f P ∧
        (∫ ω, ‖∑ n ∈ Finset.Icc 1 2, (if n = 1 then (1 : ℂ) else Complex.I) * f n ω‖ ^
          (2 * (2 : ℝ)) ∂P) ∈ Set.Icc (3 : ℝ) 16 := by
  obtain ⟨f, P, hP, hf⟩ := exists_isSteinhausRMF
  refine ⟨f, P, hP, hf, mem_Icc_harper_witness_two hf.aemeasurable hf.ae_norm_le_one ?_
    (hf.integral_norm_sum_rpow_two_mul_le (by norm_num) 2 witnessCoeff)⟩
  rw [hf.integral_norm_sq_sum (Finset.Icc 1 2) (fun _ h ↦ (Finset.mem_Icc.mp h).1),
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp [witnessCoeff]; norm_num

/-- Non-vacuity witness for Rademacher RMFs at `N = 2`, complex weights `(1, I)`, and `k = 2`. -/
theorem exists_isRademacherRMF_moment_witness_two :
    ∃ (f : ℕ → (Nat.Primes → ℂ) → ℂ) (P : Measure (Nat.Primes → ℂ)),
      IsProbabilityMeasure P ∧ IsRademacherRMF f P ∧
        (∫ ω, ‖∑ n ∈ Finset.Icc 1 2, (if n = 1 then (1 : ℂ) else Complex.I) * f n ω‖ ^
          (2 * (2 : ℝ)) ∂P) ∈ Set.Icc (3 : ℝ) 16 := by
  obtain ⟨f, P, hP, hf⟩ := exists_isRademacherRMF
  refine ⟨f, P, hP, hf, mem_Icc_harper_witness_two hf.aemeasurable hf.ae_norm_le_one ?_
    (hf.integral_norm_sum_rpow_two_mul_le (by norm_num) 2 witnessCoeff)⟩
  rw [hf.integral_norm_sq_sum (Finset.Icc 1 2) (fun _ h ↦ (Finset.mem_Icc.mp h).1),
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp [witnessCoeff, Nat.prime_two.squarefree]; norm_num

end RandomMultiplicative

end PaperLib
