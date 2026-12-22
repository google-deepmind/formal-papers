module

public import PaperLib.NumberTheory.Sieve.BetaSieve

/-!
# The Fundamental Lemma of the Rosser--Iwaniec Beta-Sieve

This module defines `Nat.IsOneSidedSieveDimension` ($\kappa > 0$, $K \ge 1$) and proves the
Fundamental Lemma of the Rosser--Iwaniec beta-sieve at $\beta = 9 \kappa + 1$ with explicit error
factor $e^{9 \kappa - s} K^{10}$ ($s \ge 9 \kappa + 1$) at the dual-density, local-density,
`Finset.siftedSum`, and `BoundingSieve` levels.

## Main declarations

- `Nat.IsOneSidedSieveDimension`, `Nat.sum_primeFactors_ge_le_of_isOneSidedSieveDimension`,
  `Nat.sum_mul_prod_lt_ge_le_of_isOneSidedSieveDimension`
- `Nat.one_le_sum_divisors_betaSieveWeight_true_sieveDualDensity`,
  `Nat.sum_divisors_betaSieveWeight_false_sieveDualDensity_le_one`,
  `Nat.prod_one_sub_le_sum_divisors_betaSieveWeight_true_mul`,
  `Nat.sum_divisors_betaSieveWeight_false_mul_le_prod_one_sub`
- `Nat.abs_sum_divisors_betaSieveWeight_mul_sub_prod_le`,
  `Nat.abs_sum_divisors_betaSieveWeight_sieveDualDensity_sub_one_le`,
  `Nat.sum_divisors_betaSieveWeight_true_mul_le`, `Nat.le_sum_divisors_betaSieveWeight_false_mul`
- `Finset.siftedSum_Icc_le_betaSieve_upper`, `Finset.betaSieve_lower_le_siftedSum_Icc`,
  `BoundingSieve.siftedSum_le_betaSieve_upper`, `BoundingSieve.betaSieve_lower_le_siftedSum`

## References

* John B. Friedlander, *A weaker but simpler sieve inequality*, arXiv:2607.05707 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-- One-sided sieve dimension $\kappa > 0$ with constant $K \ge 1$ on prime divisors of $P$. -/
def IsOneSidedSieveDimension (P : ℕ) (g : ℕ → ℝ) (κ K : ℝ) : Prop :=
  0 < κ ∧ 1 ≤ K ∧ IsMultiplicativeOnDivisors P g ∧
    (∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1) ∧
    ∀ ⦃w z : ℝ⦄, 2 ≤ w → w ≤ z →
      (∏ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p)⁻¹) ≤
        K * (Real.log z / Real.log w) ^ κ

/-- Definitional characterization of `Nat.IsOneSidedSieveDimension`. -/
@[simp, grind =]
lemma isOneSidedSieveDimension_iff {P : ℕ} {g : ℕ → ℝ} {κ K : ℝ} :
    IsOneSidedSieveDimension P g κ K ↔ 0 < κ ∧ 1 ≤ K ∧ IsMultiplicativeOnDivisors P g ∧
      (∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1) ∧ ∀ ⦃w z : ℝ⦄, 2 ≤ w → w ≤ z →
        (∏ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p)⁻¹) ≤
          K * (Real.log z / Real.log w) ^ κ := Iff.rfl

/-- Unit-indicator density satisfies `Nat.IsOneSidedSieveDimension` for $\kappa > 0, K \ge 1$. -/
lemma isOneSidedSieveDimension_ite_eq_one (P : ℕ) {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    IsOneSidedSieveDimension P (fun d ↦ if d = 1 then 1 else 0) κ K := by
  refine ⟨hκ, hK, isMultiplicativeOnDivisors_ite_one P, fun p hp ↦ ?_, fun w z hw hwz ↦ ?_⟩
  · simp [(Nat.prime_of_mem_primeFactors hp).ne_one]
  · rw [Finset.prod_eq_one fun p hp ↦ by
      simp [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_one]]
    exact one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow
      ((one_le_div (Real.log_pos (by linarith))).mpr (Real.log_le_log (by linarith) hwz)) hκ.le)

/-- Satisfiability witness for `Nat.IsOneSidedSieveDimension`. -/
lemma exists_isOneSidedSieveDimension (P : ℕ) :
    ∃ (g : ℕ → ℝ) (κ K : ℝ), IsOneSidedSieveDimension P g κ K :=
  ⟨fun d ↦ if d = 1 then 1 else 0, 1, 1, isOneSidedSieveDimension_ite_eq_one P zero_lt_one le_rfl⟩

/-- Active-locus witness with $g(2) = 1/2 > 0$ on $P = 2$. -/
lemma isOneSidedSieveDimension_two_half :
    IsOneSidedSieveDimension 2
      (fun d ↦ if d = 1 then 1 else if d = 2 then (1 / 2 : ℝ) else 0) 1 2 := by
  set g : ℕ → ℝ := fun d ↦ if d = 1 then 1 else if d = 2 then (1 / 2 : ℝ) else 0
  have hmult : IsMultiplicativeOnDivisors 2 g := by
    refine ⟨by simp [g], fun a b ha hb hcop ↦ ?_⟩
    have ha_mem : a ∈ ({1, 2} : Finset ℕ) := by
      simpa [show (2 : ℕ).divisors = {1, 2} by decide] using Nat.mem_divisors.mpr ⟨ha, by decide⟩
    have hb_mem : b ∈ ({1, 2} : Finset ℕ) := by
      simpa [show (2 : ℕ).divisors = {1, 2} by decide] using Nat.mem_divisors.mpr ⟨hb, by decide⟩
    rcases Finset.mem_insert.mp ha_mem with rfl | ha2; · simp [g]
    rcases Finset.mem_insert.mp hb_mem with rfl | hb2; · simp [g]
    rw [Finset.mem_singleton.mp ha2, Finset.mem_singleton.mp hb2] at hcop
    exact absurd hcop (by decide)
  refine ⟨by norm_num, by norm_num, hmult, fun p hp ↦ ?_, fun w z hw hwz ↦ ?_⟩
  · rw [Nat.prime_two.primeFactors, Finset.mem_singleton] at hp; subst hp; simp only [g]; norm_num
  · rw [Nat.prime_two.primeFactors, Finset.filter_singleton]
    have hdiv1 : 1 ≤ Real.log z / Real.log w :=
      (one_le_div (Real.log_pos (by linarith))).mpr (Real.log_le_log (by linarith) hwz)
    split_ifs
    · rw [Finset.prod_singleton, Real.rpow_one]; simp only [g]; norm_num; linarith
    · rw [Finset.prod_empty, Real.rpow_one]; linarith

/-- Zero function fails `Nat.IsOneSidedSieveDimension`. -/
lemma not_isOneSidedSieveDimension_zero (P : ℕ) (κ K : ℝ) :
    ¬ IsOneSidedSieveDimension P (fun _ ↦ 0) κ K :=
  fun h ↦ not_isMultiplicativeOnDivisors_zero P h.2.2.1

/-- Non-tautology witness for `Nat.IsOneSidedSieveDimension`. -/
lemma exists_not_isOneSidedSieveDimension (P : ℕ) (κ K : ℝ) :
    ∃ g : ℕ → ℝ, ¬ IsOneSidedSieveDimension P g κ K :=
  ⟨fun _ ↦ 0, not_isOneSidedSieveDimension_zero P κ K⟩

/-- Prime-sum bound $\sum_{p \mid P,\, p \ge w} g(p) \le \log K + \kappa \log(\log z / \log w)$. -/
lemma sum_primeFactors_ge_le_of_isOneSidedSieveDimension {P : ℕ} {g : ℕ → ℝ} {κ K w z : ℝ}
    (hdim : IsOneSidedSieveDimension P g κ K) (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z)
    (hw : 2 ≤ w) (hwz : w ≤ z) :
    (∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)), g p) ≤
      Real.log K + κ * Real.log (Real.log z / Real.log w) := by
  rcases hdim with ⟨_, hK, _, hgp, hprod_le⟩
  have hflt : P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
      P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)) := by
    ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp, hw', _⟩ ↦ ⟨hp, hw'⟩, fun ⟨hp, hw'⟩ ↦ ⟨hp, hw', hpz p hp⟩⟩
  have hexp_le : Real.exp (∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)), g p) ≤
      K * (Real.log z / Real.log w) ^ κ := by
    rw [Real.exp_sum, ← hflt]; refine le_trans ?_ (hprod_le hw hwz)
    gcongr with p hp
    have h1 : 0 < 1 - g p := sub_pos.mpr (hgp p (Finset.mem_filter.mp hp).1).2
    exact (le_inv_comm₀ (Real.exp_pos (g p)) h1).mpr
      (Real.exp_neg (g p) ▸ by linarith [Real.add_one_le_exp (-g p)])
  have hdiv_pos : 0 < Real.log z / Real.log w :=
    _root_.div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
  have hK_pos : 0 < K := by linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rwa [Real.log_exp, Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hdiv_pos _).ne',
    Real.log_rpow hdiv_pos] at hlog

/-- Weighted Euler-product telescoping bound under `Nat.IsOneSidedSieveDimension`. -/
lemma sum_mul_prod_lt_ge_le_of_isOneSidedSieveDimension {P : ℕ} {g : ℕ → ℝ} {κ K w z : ℝ}
    (hdim : IsOneSidedSieveDimension P g κ K) (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z)
    (hw : 2 ≤ w) (hwz : w ≤ z) :
    (∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
      g p * ∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) ≤
      (∏ q ∈ P.primeFactors, (1 - g q)) * (K * (Real.log z / Real.log w) ^ κ - 1) := by
  rcases hdim with ⟨_, _, _, hgp, hprod_le⟩
  let Sw := P.primeFactors.filter fun p : ℕ ↦ w ≤ (p : ℝ)
  let Slt := P.primeFactors.filter fun p : ℕ ↦ (p : ℝ) < w
  have hpart : P.primeFactors = Slt ∪ Sw := by
    ext q; simp only [Finset.mem_union, Finset.mem_filter, Slt, Sw]
    exact ⟨fun hq ↦ (lt_or_ge (q : ℝ) w).imp (fun h ↦ ⟨hq, h⟩) (fun h ↦ ⟨hq, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint Slt Sw := Finset.disjoint_left.mpr fun q h1 h2 ↦
    not_lt_of_ge (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hsplit_p : ∀ p ∈ Sw, P.primeFactors.filter (· < p) = Slt ∪ Sw.filter (· < p) :=
    fun p hp ↦ by
      have hwp : w ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2
      ext q; simp only [Finset.mem_filter, Finset.mem_union, Slt, Sw]
      refine ⟨fun ⟨hq, hqp⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases lt_or_ge (q : ℝ) w with hqw | hqw
        · exact Or.inl ⟨hq, hqw⟩
        · exact Or.inr ⟨⟨hq, hqw⟩, hqp⟩
      · rcases h with ⟨hq, hqw⟩ | ⟨⟨hq, _⟩, hqp⟩
        · exact ⟨hq, by exact_mod_cast hqw.trans_le hwp⟩
        · exact ⟨hq, hqp⟩
  have hrew : (∑ p ∈ Sw, g p * ∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) =
      (∏ q ∈ Slt, (1 - g q)) * ∑ p ∈ Sw, g p * ∏ q ∈ Sw.filter (· < p), (1 - g q) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hsplit_p p hp, Finset.prod_union (hdisj.mono_right (Finset.filter_subset _ _))]; ring
  rw [hrew, Sw.sum_mul_prod_lt_eq_one_sub_prod g]
  have hprod_P : (∏ q ∈ P.primeFactors, (1 - g q)) =
      (∏ q ∈ Slt, (1 - g q)) * ∏ q ∈ Sw, (1 - g q) := by
    conv_lhs => rw [hpart]; exact Finset.prod_union hdisj
  have hinv_Sw : (∏ q ∈ Sw, (1 - g q)) * (∏ q ∈ Sw, (1 - g q)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun q hq ↦
      mul_inv_cancel₀ (sub_pos.mpr (hgp q (Finset.mem_filter.mp hq).1).2).ne'
  have hident : (∏ q ∈ Slt, (1 - g q)) * (1 - ∏ q ∈ Sw, (1 - g q)) =
      (∏ q ∈ P.primeFactors, (1 - g q)) * ((∏ q ∈ Sw, (1 - g q)⁻¹) - 1) := by
    rw [hprod_P]; linear_combination -(∏ q ∈ Slt, (1 - g q)) * hinv_Sw
  rw [hident]
  have hflt : P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z) = Sw := by
    ext p; simp only [Finset.mem_filter, Sw]
    exact ⟨fun ⟨hp, hw', _⟩ ↦ ⟨hp, hw'⟩, fun ⟨hp, hw'⟩ ↦ ⟨hp, hw', hpz p hp⟩⟩
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hflt ▸ hprod_le hw hwz) 1)
    (Finset.prod_nonneg fun q hq ↦ (sub_pos.mpr (hgp q hq).2).le)

private lemma exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith

private lemma div_le_exp_neg_one : (1000 / 2729 : ℝ) ≤ Real.exp (-1) := by
  have hp := pow_le_pow_left₀ (by norm_num)
    (show (127 / 128 : ℝ) ≤ Real.exp (-1 / 128) by linarith [Real.add_one_le_exp (-1 / 128)]) 128
  rw [← Real.exp_natCast_mul, show (128 : ℕ) * (-1 / 128 : ℝ) = -1 by norm_num] at hp
  exact le_trans (by norm_num) hp

private lemma sq_div_le_exp_neg_two : (1000 / 2729 : ℝ) ^ 2 ≤ Real.exp (-2) := by
  have hp := pow_le_pow_left₀ (by norm_num) div_le_exp_neg_one 2
  rwa [← Real.exp_natCast_mul, show (2 : ℕ) * (-1 : ℝ) = -2 by norm_num] at hp

private lemma exp_twenty_ninths_div_le : Real.exp (20 / 9) / 36 ≤ 265 / 1000 := by
  have hp := pow_le_pow_left₀ (by norm_num)
    (show (35 / 36 : ℝ) ≤ Real.exp (-1 / 36) by linarith [Real.add_one_le_exp (-1 / 36)]) 80
  rw [← Real.exp_natCast_mul, show (80 : ℕ) * (-1 / 36 : ℝ) = -20 / 9 by norm_num] at hp
  have hm := mul_le_mul_of_nonneg_right hp (Real.exp_pos (20 / 9)).le
  rw [← Real.exp_add, show (-20 / 9 : ℝ) + 20 / 9 = 0 by norm_num, Real.exp_zero] at hm
  have hnum : (1000 / (265 * 36) : ℝ) ≤ (35 / 36 : ℝ) ^ 80 := by norm_num
  nlinarith [Real.exp_pos (20 / 9)]

private lemma exp_ten_mul_div_nine_le {θ : ℝ} (hθ2 : θ ≤ 2) :
    Real.exp (10 * θ / 9) ≤ (9 / 7 : ℝ) * Real.exp θ := by
  have h9pos : 0 < 9 - θ := by linarith
  have hm := mul_le_mul_of_nonneg_right
    (show (9 - θ) / 9 ≤ Real.exp (-θ / 9) by linarith [Real.add_one_le_exp (-θ / 9)])
    (Real.exp_pos (θ / 9)).le
  rw [← Real.exp_add, show -θ / 9 + θ / 9 = 0 by ring, Real.exp_zero] at hm
  have hexp_th9 : Real.exp (θ / 9) ≤ 9 / (9 - θ) := (le_div_iff₀ h9pos).mpr (by linarith)
  have hexp_th9' : Real.exp (θ / 9) ≤ 9 / 7 :=
    hexp_th9.trans ((div_le_div_iff₀ h9pos (by norm_num)).mpr (by linarith))
  calc Real.exp (10 * θ / 9) = Real.exp (θ / 9) * Real.exp θ := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ (9 / 7 : ℝ) * Real.exp θ := mul_le_mul_of_nonneg_right hexp_th9' (Real.exp_pos θ).le

private lemma exp_sub_one_mul_pow_div_factorial_le {X : ℝ} {m : ℕ} (hX : 0 ≤ X) (hm1 : 1 ≤ m) :
    (Real.exp X - 1) * X ^ m / (m.factorial : ℝ) ≤
      (4 / 27 : ℝ) * (1 / 6 : ℝ) ^ m * Real.exp (10 * X) := by
  have hm_geom : ((m : ℝ) + 1) ≤ (4 / 3 : ℝ) * (3 / 2 : ℝ) ^ m := by
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · norm_num
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have ih' := ih (by omega)
        have hpow1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k' := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2)
        push_cast at ih' ⊢
        rw [_root_.pow_succ] at ih'; rw [_root_.pow_succ, _root_.pow_succ]; linarith
  have hpow_fac := Real.pow_div_factorial_le_exp (9 * X) (by positivity) (m + 1)
  have hstep1 : (Real.exp X - 1) * X ^ m / (m.factorial : ℝ) ≤
      X ^ (m + 1) * Real.exp X / (m.factorial : ℝ) :=
    div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (exp_sub_one_le_mul_exp X)
      (pow_nonneg hX m)).trans_eq (by rw [_root_.pow_succ]; ring)) (by positivity)
  have hstep2 : X ^ (m + 1) / (m.factorial : ℝ) = ((m : ℝ) + 1) * (1 / 9 : ℝ) ^ (m + 1) *
      ((9 * X) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow 9 X (m + 1),
      one_div, inv_pow]
    have : (9 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    have : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hstep3 : ((m : ℝ) + 1) * (1 / 9 : ℝ) ^ (m + 1) ≤ (4 / 27 : ℝ) * (1 / 6 : ℝ) ^ m := by
    calc ((m : ℝ) + 1) * (1 / 9 : ℝ) ^ (m + 1)
        ≤ ((4 / 3 : ℝ) * (3 / 2 : ℝ) ^ m) * ((1 / 9 : ℝ) * (1 / 9 : ℝ) ^ m) := by
          rw [_root_.pow_succ']; exact mul_le_mul_of_nonneg_right hm_geom (by positivity)
      _ = (4 / 27 : ℝ) * ((3 / 2 * (1 / 9) : ℝ) ^ m) := by rw [mul_pow]; ring
      _ = (4 / 27 : ℝ) * (1 / 6 : ℝ) ^ m := by norm_num
  calc (Real.exp X - 1) * X ^ m / (m.factorial : ℝ)
      ≤ (X ^ (m + 1) / (m.factorial : ℝ)) * Real.exp X := by simpa [mul_div_right_comm] using hstep1
    _ = ((m : ℝ) + 1) * (1 / 9 : ℝ) ^ (m + 1) *
          ((9 * X) ^ (m + 1) / ((m + 1).factorial : ℝ)) * Real.exp X := by rw [hstep2]
    _ ≤ ((4 / 27 : ℝ) * (1 / 6 : ℝ) ^ m) * Real.exp (9 * X) * Real.exp X := by gcongr
    _ = (4 / 27 : ℝ) * (1 / 6 : ℝ) ^ m * Real.exp (10 * X) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma geom_sum_le_one_div_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
  simpa [one_div, tsum_geometric_of_lt_one hr0 hr1] using
    (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range N) fun _ _ ↦ pow_nonneg hr0 _

private lemma beta_sieve_slice_term_le {K θ : ℝ} (hK : 1 ≤ K) (hθ0 : 0 ≤ θ) {ms j : ℕ}
    (hms : 1 ≤ ms + 2 * j) :
    (Real.exp (Real.log K + (θ + 2 * (j : ℝ)) / 9) - 1) *
      (Real.log K + (θ + 2 * (j : ℝ)) / 9) ^ (ms + 2 * j) / ((ms + 2 * j).factorial : ℝ) ≤
      (4 / 27 : ℝ) * (1 / 6 : ℝ) ^ ms * K ^ 10 * Real.exp (10 * θ / 9) *
        (Real.exp (20 / 9) / 36) ^ j := by
  have hK_pos : 0 < K := by linarith
  refine (exp_sub_one_mul_pow_div_factorial_le
    (add_nonneg (Real.log_nonneg hK) (by positivity)) hms).trans (le_of_eq ?_)
  rw [show 10 * (Real.log K + (θ + 2 * (j : ℝ)) / 9) =
      (10 : ℕ) * Real.log K + 10 * θ / 9 + (j : ℝ) * (20 / 9) by push_cast; ring,
    Real.exp_add, Real.exp_add, Real.exp_natCast_mul, Real.exp_log hK_pos, Real.exp_natCast_mul,
    _root_.pow_add, _root_.pow_mul, div_pow]; norm_num; ring

/-- Elementary factorial-geometric series bound for the beta-sieve at $\beta = 9 \kappa + 1$. -/
lemma beta_sieve_elementary_series_le {K θ : ℝ} (hK : 1 ≤ K) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    (ms M : ℕ) :
    (∑ j ∈ Finset.range M,
      (Real.exp (Real.log K + (θ + 2 * (j : ℝ)) / 9) - 1) *
        (Real.log K + (θ + 2 * (j : ℝ)) / 9) ^ (ms + 2 * j) / ((ms + 2 * j).factorial : ℝ)) ≤
      Real.exp (θ - (ms : ℝ) - 2) * K ^ 10 := by
  have hK_pos : 0 < K := by linarith
  set r6 := Real.exp (20 / 9) / 36
  have hr6_le : r6 ≤ 265 / 1000 := exp_twenty_ninths_div_le
  have hr6_nn : 0 ≤ r6 := div_nonneg (Real.exp_pos _).le (by norm_num)
  have hr6_lt1 : r6 < 1 := by linarith
  by_cases hms0 : ms = 0
  · subst hms0
    cases M with
    | zero => rw [Finset.range_zero, Finset.sum_empty]; positivity
    | succ M' =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, add_zero, _root_.pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, mul_one, sub_zero]
      have hK_poly : (K - 1) * K ≤ (1 / 23 : ℝ) * K ^ 10 := by
        set y := K - 1; have hy : 0 ≤ y := by linarith
        rw [show K = 1 + y by simp [y]]
        have hsos : (1 + y) ^ 9 - (387420489 / 16777216 : ℝ) * y =
            (8 * y - 1) ^ 2 * (1 + (32009911 / 16777216 : ℝ) * y +
              (2649783 / 1048576 : ℝ) * y ^ 2 + (609317 / 262144 : ℝ) * y ^ 3 +
              (11959 / 8192 : ℝ) * y ^ 4 + (2451 / 4096 : ℝ) * y ^ 5 +
              (37 / 256 : ℝ) * y ^ 6 + (1 / 64 : ℝ) * y ^ 7) := by ring
        have hnn : 0 ≤ (1 + y) ^ 9 - (387420489 / 16777216 : ℝ) * y := by rw [hsos]; positivity
        have hmul := mul_le_mul_of_nonneg_right (by nlinarith : 23 * y ≤ (1 + y) ^ 9)
          (by linarith : 0 ≤ 1 + y)
        rw [← _root_.pow_succ] at hmul; norm_num at hmul; linarith
      have ht0 : Real.exp (Real.log K + θ / 9) - 1 ≤
          (1 / 23 + θ / 9) * Real.exp (θ / 9) * K ^ 10 := by
        have hlogK_le : Real.log K ≤ K - 1 := Real.log_le_sub_one_of_pos hK_pos
        have hK_le10 : K ≤ K ^ 10 := le_self_pow₀ hK (by norm_num)
        have hsum_K : (K - 1) * K + (θ / 9) * K ≤ (1 / 23) * K ^ 10 + (θ / 9) * K ^ 10 := by
          linarith [mul_le_mul_of_nonneg_left hK_le10 (show 0 ≤ θ / 9 by positivity)]
        have hexpX0 : Real.exp (Real.log K + θ / 9) = K * Real.exp (θ / 9) := by
          rw [Real.exp_add, Real.exp_log hK_pos]
        calc Real.exp (Real.log K + θ / 9) - 1
            ≤ ((K - 1) + θ / 9) * (K * Real.exp (θ / 9)) := by
              rw [← hexpX0]
              exact (exp_sub_one_le_mul_exp _).trans
                (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
          _ = ((K - 1) * K + (θ / 9) * K) * Real.exp (θ / 9) := by ring
          _ ≤ ((1 / 23) * K ^ 10 + (θ / 9) * K ^ 10) * Real.exp (θ / 9) :=
              mul_le_mul_of_nonneg_right hsum_K (Real.exp_pos _).le
          _ = (1 / 23 + θ / 9) * Real.exp (θ / 9) * K ^ 10 := by ring
      have htail : (∑ k ∈ Finset.range M',
          (Real.exp (Real.log K + (θ + 2 * ((k + 1 : ℕ) : ℝ)) / 9) - 1) *
            (Real.log K + (θ + 2 * ((k + 1 : ℕ) : ℝ)) / 9) ^ (0 + 2 * (k + 1)) /
              ((0 + 2 * (k + 1)).factorial : ℝ)) ≤
          (4 / 27 : ℝ) * (r6 / (1 - r6)) * Real.exp (10 * θ / 9) * K ^ 10 := by
        refine (Finset.sum_le_sum (g := fun k ↦
          (4 / 27 : ℝ) * K ^ 10 * Real.exp (10 * θ / 9) * r6 * r6 ^ k) fun k _ ↦ ?_).trans ?_
        · have hb := beta_sieve_slice_term_le hK hθ0 (ms := 0) (j := k + 1) (by omega)
          change _ ≤ (4 / 27 : ℝ) * (1 / 6) ^ 0 * K ^ 10 * Real.exp (10 * θ / 9) *
            r6 ^ (k + 1) at hb
          simp only [_root_.pow_zero, one_mul, _root_.pow_succ] at hb
          exact hb.trans_eq (by ring)
        · rw [← Finset.mul_sum]
          have hg := mul_le_mul_of_nonneg_left (geom_sum_le_one_div_one_sub hr6_nn hr6_lt1 M')
            (a := (4 / 27 : ℝ) * K ^ 10 * Real.exp (10 * θ / 9) * r6) (by positivity)
          linarith [show (4 / 27 : ℝ) * K ^ 10 * Real.exp (10 * θ / 9) * r6 * (1 / (1 - r6)) =
            (4 / 27 : ℝ) * (r6 / (1 - r6)) * Real.exp (10 * θ / 9) * K ^ 10 by ring]
      have hp1 : (1 / 23 + θ / 9) * Real.exp (θ / 9) ≤ (131 / 2000 : ℝ) * Real.exp θ := by
        have hs := Real.sum_le_exp_of_nonneg (x := 8 * θ / 9) (by positivity) 4
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one] at hs
        norm_num [Nat.factorial] at hs
        have hsos : (131 / 2000 : ℝ) *
            (1 + 8 * θ / 9 + (8 * θ / 9) ^ 2 / 2 + (8 * θ / 9) ^ 3 / 6) - (1 / 23 + θ / 9) =
            (2096 / 273375 : ℝ) * θ * (θ - 3 / 4) ^ 2 +
              (3406 / 91125 : ℝ) * (θ - 10425 / 13624) ^ 2 +
              (1733143 / 12690756000 : ℝ) := by ring
        have hpoly : (1 / 23 + θ / 9) ≤ (131 / 2000 : ℝ) * Real.exp (8 * θ / 9) := by
          have : 0 ≤ (131 / 2000 : ℝ) *
              (1 + 8 * θ / 9 + (8 * θ / 9) ^ 2 / 2 + (8 * θ / 9) ^ 3 / 6) -
                (1 / 23 + θ / 9) := by rw [hsos]; positivity
          linarith
        exact (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans_eq
          (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
      have hr_frac : r6 / (1 - r6) ≤ 265 / 735 := by
        rw [div_le_iff₀ (by linarith : 0 < 1 - r6)]; linarith
      have hp2 : (4 / 27 : ℝ) * (r6 / (1 - r6)) * Real.exp (10 * θ / 9) ≤
          (4 / 27 : ℝ) * (265 / 735) * (9 / 7) * Real.exp θ :=
        (mul_le_mul (show (4 / 27 : ℝ) * (r6 / (1 - r6)) ≤ (4 / 27) * (265 / 735) by linarith)
          (exp_ten_mul_div_nine_le hθ2) (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
      have hcomb_th : (1 / 23 + θ / 9) * Real.exp (θ / 9) +
          (4 / 27 : ℝ) * (r6 / (1 - r6)) * Real.exp (10 * θ / 9) ≤ Real.exp (θ - 2) := by
        have hconst : (131 / 2000 : ℝ) + (4 / 27 : ℝ) * (265 / 735) * (9 / 7) ≤
            (1000 / 2729 : ℝ) ^ 2 := by norm_num
        exact (show _ ≤ (1000 / 2729 : ℝ) ^ 2 * Real.exp θ by nlinarith [Real.exp_pos θ]).trans
          ((mul_le_mul_of_nonneg_right sq_div_le_exp_neg_two (Real.exp_pos θ).le).trans_eq
            (by rw [← Real.exp_add]; congr 1; ring))
      nlinarith [htail, ht0, hcomb_th, pow_pos hK_pos 10]
  · refine (Finset.sum_le_sum fun j _ ↦
      beta_sieve_slice_term_le hK hθ0 (ms := ms) (j := j) (by omega)).trans ?_
    change ∑ j ∈ Finset.range M,
      (4 / 27 : ℝ) * (1 / 6 : ℝ) ^ ms * K ^ 10 * Real.exp (10 * θ / 9) * r6 ^ j ≤ _
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (geom_sum_le_one_div_one_sub hr6_nn hr6_lt1 M)
      (by positivity)).trans ?_
    have hexp_ms : (1 / 6 : ℝ) ^ ms ≤ (2729 / 6000 : ℝ) * Real.exp (-(ms : ℝ)) := by
      have hp : (1000 / 2729 : ℝ) ^ ms ≤ Real.exp (-(ms : ℝ)) := by
        have := pow_le_pow_left₀ (by norm_num) div_le_exp_neg_one ms
        rwa [← Real.exp_natCast_mul, show (ms : ℝ) * (-1) = -(ms : ℝ) by ring] at this
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hms0
      have hrat : (1 / 6 : ℝ) ^ (k + 1) ≤ (2729 / 6000 : ℝ) * (1000 / 2729 : ℝ) ^ (k + 1) := by
        rw [_root_.pow_succ', _root_.pow_succ']
        linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 6)
          (by norm_num : (1 / 6 : ℝ) ≤ 1000 / 2729) k]
      exact hrat.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
    have h1_r6 : 1 / (1 - r6) ≤ 1000 / 735 := by
      rw [div_le_div_iff₀ (by linarith : 0 < 1 - r6) (by norm_num)]; linarith
    have hexp10 := exp_ten_mul_div_nine_le hθ2
    have hconst : (4 / 27 : ℝ) * (2729 / 6000) * (9 / 7) * (1000 / 735) ≤
        (1000 / 2729 : ℝ) ^ 2 := by norm_num
    have hexp_neg2 := sq_div_le_exp_neg_two
    calc (4 / 27 : ℝ) * (1 / 6 : ℝ) ^ ms * K ^ 10 * Real.exp (10 * θ / 9) * (1 / (1 - r6))
        ≤ ((4 / 27 : ℝ) * ((2729 / 6000 : ℝ) * Real.exp (-(ms : ℝ))) *
            ((9 / 7 : ℝ) * Real.exp θ) * (1000 / 735)) * K ^ 10 := by
          rw [show (4 / 27 : ℝ) * (1 / 6 : ℝ) ^ ms * K ^ 10 * Real.exp (10 * θ / 9) *
            (1 / (1 - r6)) = ((4 / 27 : ℝ) * (1 / 6 : ℝ) ^ ms * Real.exp (10 * θ / 9) *
              (1 / (1 - r6))) * K ^ 10 by ring]; gcongr
      _ = ((4 / 27 : ℝ) * (2729 / 6000) * (9 / 7) * (1000 / 735)) *
            (Real.exp (-(ms : ℝ)) * Real.exp θ) * K ^ 10 := by ring
      _ ≤ Real.exp (-2) * (Real.exp (-(ms : ℝ)) * Real.exp θ) * K ^ 10 := by
          gcongr; exact hconst.trans hexp_neg2
      _ = Real.exp (θ - (ms : ℝ) - 2) * K ^ 10 := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

private lemma mul_log_le_mul_log_of_isBetaSieveStoppedPair {upper : Bool} {D β z s : ℝ} {a p : ℕ}
    (hD_pos : 0 < D) (hz1 : 1 < z) (hβ1 : 1 < β) (hD : z ^ s ≤ D)
    (hstop : IsBetaSieveStoppedPair upper D β a p) (j : ℕ) (h2j : 2 * j ≤ a.primeFactors.card)
    (hqz : ∀ q ∈ a.primeFactors, (q : ℝ) < z) :
    ((β - 1) / (β + 1)) ^ j * (s - ((a.primeFactors.card - 2 * j : ℕ) : ℝ)) * Real.log z ≤
      (β + 1) * Real.log (p : ℝ) := by
  have hz_pos : 0 < z := by linarith
  have hrec := log_le_of_isBetaSieveDivisor_active_parity hD_pos hz_pos hβ1 j
    hstop.1 hstop.2.2.1 h2j hqz
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hstop.1.1.ne_zero
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hstop.2.1.pos
  have hlog_stop : Real.log D ≤ Real.log (a : ℝ) + (β + 1) * Real.log (p : ℝ) := by
    have := Real.log_le_log hD_pos hstop.2.2.2
    rwa [Real.log_mul ha_pos.ne' (Real.rpow_pos_of_pos hp_pos _).ne', Real.log_rpow hp_pos] at this
  have hlogD_ge : s * Real.log z ≤ Real.log D := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hz_pos s) hD
    rwa [Real.log_rpow hz_pos] at this
  set γ := (β - 1) / (β + 1)
  have hγ_pos : 0 < γ := _root_.div_pos (by linarith) (by linarith)
  change Real.log (a : ℝ) ≤
    (1 - γ ^ j) * Real.log D + γ ^ j * ((a.primeFactors.card - 2 * j : ℕ) : ℝ) * Real.log z at hrec
  linarith [mul_le_mul_of_nonneg_left hlogD_ge (show 0 ≤ γ ^ j by positivity)]

private lemma log_div_le_sub_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (a / b) ≤ (a - b) / b :=
  (Real.log_le_sub_one_of_pos (_root_.div_pos ha hb)).trans_eq (div_sub_one hb.ne')

private lemma prod_primeFactors_gt_dvd {P : ℕ} (hP : Squarefree P) (p : ℕ) :
    (∏ q ∈ P.primeFactors with p < q, q) ∣ P := by
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hP]
  exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)

private lemma nonneg_of_isOneSidedSieveDimension_of_dvd {P : ℕ} (hP : Squarefree P) {g : ℕ → ℝ}
    {κ K : ℝ} (hdim : IsOneSidedSieveDimension P g κ K) {a : ℕ} (haP : a ∣ P) : 0 ≤ g a := by
  rw [hdim.2.2.1.eq_prod_primeFactors hP haP]
  exact Finset.prod_nonneg fun q hq ↦ (hdim.2.2.2.1 q (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).trans haP,
      hP.ne_zero⟩)).1

/-- Single-$j$ Buchstab stopped-pair slice bound for the beta-sieve at $\beta = 9 \kappa + 1$. -/
lemma betaSieve_stoppedPair_slice_le (upper : Bool) {P : ℕ} (hP : Squarefree P) {g : ℕ → ℝ}
    {κ K z s D : ℝ} (hdim : IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hD : z ^ s ≤ D) (ms j : ℕ)
    (hθ_pos : 0 < (ms : ℝ) + 2 + 9 * κ - s) (hθ_le2 : (ms : ℝ) + 2 + 9 * κ - s ≤ 2) :
    (∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
      ∑ a ∈ (∏ q ∈ P.primeFactors with p < q, q).divisors with
        IsBetaSieveStoppedPair upper D (9 * κ + 1) a p ∧
          a.primeFactors.card = ms + 2 * j, g a) ≤
    (∏ q ∈ P.primeFactors, (1 - g q)) *
      ((Real.exp (Real.log K + ((ms : ℝ) + 2 + 9 * κ - s + 2 * (j : ℝ)) / 9) - 1) *
        (Real.log K + ((ms : ℝ) + 2 + 9 * κ - s + 2 * (j : ℝ)) / 9) ^ (ms + 2 * j) /
          ((ms + 2 * j).factorial : ℝ)) := by
  rcases hdim with ⟨hκ, hK, hg_m, hgp, hprod_le⟩
  have hdim : IsOneSidedSieveDimension P g κ K := ⟨hκ, hK, hg_m, hgp, hprod_le⟩
  set β := 9 * κ + 1
  set θ := (ms : ℝ) + 2 + 9 * κ - s
  set VP := ∏ q ∈ P.primeFactors, (1 - g q)
  have hVP_nn : 0 ≤ VP := Finset.prod_nonneg fun q hq ↦ (sub_pos.mpr (hgp q hq).2).le
  have hz1 : 1 < z := by linarith
  have hD_pos : 0 < D := (Real.rpow_pos_of_pos (by linarith) s).trans_le hD
  have hβ1 : 1 < β := by simp only [β]; linarith
  let Qgt : ℕ → ℕ := fun p ↦ ∏ q ∈ P.primeFactors with p < q, q
  set γ := (β - 1) / (β + 1)
  have hγ_pos : 0 < γ := _root_.div_pos (by linarith) (by linarith)
  have hs_sub_ms : 9 * κ ≤ s - (ms : ℝ) := by simp only [θ] at hθ_le2; linarith
  have hs_ms_pos : 0 < s - (ms : ℝ) := by linarith
  set uj := γ ^ j * (s - (ms : ℝ)) / (β + 1)
  have huj_pos : 0 < uj := by positivity
  have hinner_zero : ∀ p ∈ P.primeFactors, ¬ (uj * Real.log z ≤ Real.log (p : ℝ)) →
      (∑ a ∈ (Qgt p).divisors with
        IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a) = 0 :=
    fun p _ hnot_le ↦ Finset.sum_eq_zero fun a ha ↦ False.elim <| hnot_le <| by
      rcases Finset.mem_filter.mp ha with ⟨haQ, hstop, hcj⟩
      have haP : a ∣ P := (Nat.dvd_of_mem_divisors haQ).trans (prod_primeFactors_gt_dvd hP p)
      have hlog := mul_log_le_mul_log_of_isBetaSieveStoppedPair hD_pos hz1 hβ1 hD hstop j
        (by omega) fun q hq ↦ hpz q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
          (Nat.dvd_of_mem_primeFactors hq).trans haP, hP.ne_zero⟩)
      rw [show a.primeFactors.card - 2 * j = ms by omega] at hlog
      rw [show uj * Real.log z = γ ^ j * (s - (ms : ℝ)) * Real.log z / (β + 1) by
        simp only [uj]; ring]
      exact (div_le_iff₀ (by linarith)).mpr (by change γ ^ j * _ * _ ≤ _ at hlog; linarith)
  set Xj := Real.log K + (θ + 2 * (j : ℝ)) / 9
  have hXj_nn : 0 ≤ Xj := add_nonneg (Real.log_nonneg hK) (by positivity)
  by_cases huj1 : 1 ≤ uj
  · rw [Finset.sum_eq_zero fun p hpP ↦ by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hpP).pos
      rw [hinner_zero p hpP (by
        linarith [Real.log_lt_log hp_pos (hpz p hpP),
          le_mul_of_one_le_left (Real.log_pos hz1).le huj1]),
        mul_zero]]
    exact mul_nonneg hVP_nn (div_nonneg (mul_nonneg (by linarith [Real.add_one_le_exp Xj])
      (pow_nonneg hXj_nn _)) (by positivity))
  · have huj1' : uj < 1 := lt_of_not_ge huj1
    let w := max 2 (z ^ uj)
    have hw2 : 2 ≤ w := le_max_left 2 _
    have hwz : w ≤ z := max_le hz (by
      conv_rhs => rw [← Real.rpow_one z]
      exact Real.rpow_le_rpow_of_exponent_le hz1.le huj1'.le)
    have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
    have hratio_le : Real.log z / Real.log w ≤ 1 / uj := by
      rw [div_le_div_iff₀ hlogw_pos huj_pos, one_mul, mul_comm]
      have h2 := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) uj) (le_max_right 2 (z ^ uj))
      rwa [Real.log_rpow (by linarith)] at h2
    have hlog_inv_uj : κ * Real.log (1 / uj) ≤ (θ + 2 * (j : ℝ)) / 9 := by
      have hd2_pos : 0 < (9 * κ + 2) / (9 * κ) := by positivity
      have hinv_eq : 1 / uj = ((9 * κ + 2) / (s - (ms : ℝ))) * ((9 * κ + 2) / (9 * κ)) ^ j := by
        have hsms_ne : s - (ms : ℝ) ≠ 0 := hs_ms_pos.ne'
        simp only [uj, γ, β, show 9 * κ + 1 - 1 = 9 * κ by ring,
          show 9 * κ + 1 + 1 = 9 * κ + 2 by ring, div_pow]; field_simp
      rw [hinv_eq, Real.log_mul (by positivity) (pow_pos hd2_pos j).ne', Real.log_pow]
      have hb1 : κ * Real.log ((9 * κ + 2) / (s - (ms : ℝ))) ≤ θ / 9 := by
        have hl := (log_div_le_sub_div (by positivity) hs_ms_pos).trans
          (show (9 * κ + 2 - (s - (ms : ℝ))) / (s - (ms : ℝ)) ≤ θ / (9 * κ) by
            rw [show 9 * κ + 2 - (s - (ms : ℝ)) = θ by simp only [θ]; ring]
            exact div_le_div_of_nonneg_left hθ_pos.le (by positivity) hs_sub_ms)
        exact (mul_le_mul_of_nonneg_left hl hκ.le).trans_eq (by field_simp)
      have hb2 : κ * ((j : ℝ) * Real.log ((9 * κ + 2) / (9 * κ))) ≤ 2 * (j : ℝ) / 9 := by
        have hl := mul_le_mul_of_nonneg_left
          (log_div_le_sub_div (a := 9 * κ + 2) (b := 9 * κ) (by positivity) (by positivity))
          (mul_nonneg hκ.le (Nat.cast_nonneg j))
        calc κ * ((j : ℝ) * Real.log ((9 * κ + 2) / (9 * κ)))
            = κ * (j : ℝ) * Real.log ((9 * κ + 2) / (9 * κ)) := by ring
          _ ≤ κ * (j : ℝ) * ((9 * κ + 2 - 9 * κ) / (9 * κ)) := hl
          _ = 2 * (j : ℝ) / 9 := by field_simp; ring
      linarith
    have hlog_ratio_Xj : Real.log K + κ * Real.log (Real.log z / Real.log w) ≤ Xj := by
      have hl := Real.log_le_log (_root_.div_pos (Real.log_pos hz1) hlogw_pos) hratio_le
      simp only [Xj]; linarith [mul_le_mul_of_nonneg_left hl hκ.le]
    have hprod_Xj : K * (Real.log z / Real.log w) ^ κ ≤ Real.exp Xj := by
      have hdiv_pos : 0 < Real.log z / Real.log w := _root_.div_pos (Real.log_pos hz1) hlogw_pos
      rw [show K * (Real.log z / Real.log w) ^ κ =
        Real.exp (Real.log K + κ * Real.log (Real.log z / Real.log w)) by
        rw [Real.exp_add, Real.exp_log (by linarith), mul_comm κ, Real.exp_mul,
          Real.exp_log hdiv_pos]]
      exact Real.exp_le_exp.mpr hlog_ratio_Xj
    have hvanish : (∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) *
        ∑ a ∈ (Qgt p).divisors with
          IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a) =
        ∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)), g p *
          (∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) *
          ∑ a ∈ (Qgt p).divisors with
            IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hpP hnot ↦ ?_
      have hpw : (p : ℝ) < w := lt_of_not_ge fun hge ↦ hnot (Finset.mem_filter.mpr ⟨hpP, hge⟩)
      have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr (Nat.prime_of_mem_primeFactors hpP).two_le
      rw [hinner_zero p hpP fun hlow ↦ not_le_of_gt hpw (max_le hp2 (by
        rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_log (by linarith : (0 : ℝ) < p)]
        exact Real.exp_le_exp.mpr (by linarith))), mul_zero]
    have hp_restrict : (∑ p ∈ P.primeFactors, g p *
        (∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) *
        ∑ a ∈ (Qgt p).divisors with
          IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a) ≤
        (∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
          g p * ∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) *
          (Xj ^ (ms + 2 * j) / ((ms + 2 * j).factorial : ℝ)) := by
      rw [hvanish, Finset.sum_mul]; refine Finset.sum_le_sum fun p hp_flt ↦ ?_
      rcases Finset.mem_filter.mp hp_flt with ⟨hpP, hwp⟩
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hgp p hpP).1 (Finset.prod_nonneg fun q hq ↦
        (sub_pos.mpr (hgp q (Finset.mem_filter.mp hq).1).2).le))
      have hQgt_pf : (Qgt p).primeFactors = P.primeFactors.filter (p < ·) :=
        Nat.primeFactors_prod fun _ hq ↦
          Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have ha_mult := sum_divisors_card_primeFactors_le_pow_div_factorial
        (hP.squarefree_of_dvd (prod_primeFactors_gt_dvd hP p))
        (hdim.2.2.1.mono_dvd (prod_primeFactors_gt_dvd hP p))
        (fun q hq ↦ (hgp q (Finset.mem_filter.mp (hQgt_pf ▸ hq)).1).1) (ms + 2 * j)
      have hsum_q_le : (∑ q ∈ (Qgt p).primeFactors, g q) ≤ Xj := by
        rw [hQgt_pf]
        exact (Finset.sum_le_sum_of_subset_of_nonneg
          (fun q hq ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
            hwp.trans (Nat.cast_le.mpr (Finset.mem_filter.mp hq).2.le)⟩)
          fun q hq _ ↦ (hgp q (Finset.mem_filter.mp hq).1).1).trans
          ((sum_primeFactors_ge_le_of_isOneSidedSieveDimension hdim hpz hw2 hwz).trans
            hlog_ratio_Xj)
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (fun a ha ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,
          (Finset.mem_filter.mp ha).2.2⟩)
        fun a ha _ ↦ nonneg_of_isOneSidedSieveDimension_of_dvd hP hdim
          ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1).trans
            (prod_primeFactors_gt_dvd hP p))).trans (ha_mult.trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Finset.sum_nonneg fun q hq ↦
          (hgp q (Finset.mem_filter.mp (hQgt_pf ▸ hq)).1).1) hsum_q_le _) (by positivity)))
    have htele' := (sum_mul_prod_lt_ge_le_of_isOneSidedSieveDimension hdim hpz hw2 hwz).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hprod_Xj 1) hVP_nn)
    exact hp_restrict.trans ((mul_le_mul_of_nonneg_right htele'
      (div_nonneg (pow_nonneg hXj_nn _) (by positivity))).trans_eq (by ring))

/-- Unconditional upper beta-sieve dual-density lower bound. -/
theorem one_le_sum_divisors_betaSieveWeight_true_sieveDualDensity {P : ℕ} (hP : Squarefree P)
    (D β : ℝ) {g : ℕ → ℝ} (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1) :
    1 ≤ ∑ b ∈ P.divisors,
      (∑ d ∈ b.divisors, betaSieveWeight true P D β d) * sieveDualDensity g b := by
  rw [← Finset.sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨one_dvd P, hP.ne_zero⟩)]
  simp only [Nat.divisors_one, Finset.sum_singleton, betaSieveWeight_one, sieveDualDensity_one,
    mul_one]
  refine le_add_of_nonneg_left (Finset.sum_nonneg fun b hb ↦ ?_)
  rcases Finset.mem_erase.mp hb with ⟨hb1', hb_div⟩
  have hbP := Nat.dvd_of_mem_divisors hb_div
  have hb0 := (hP.squarefree_of_dvd hbP).ne_zero
  exact mul_nonneg (sum_divisors_betaSieveWeight_true_nonneg hP hbP (by omega))
    (sieveDualDensity_nonneg fun p hp ↦ hgp p (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hbP, hP.ne_zero⟩))

/-- Unconditional lower beta-sieve dual-density upper bound. -/
theorem sum_divisors_betaSieveWeight_false_sieveDualDensity_le_one {P : ℕ} (hP : Squarefree P)
    (D β : ℝ) {g : ℕ → ℝ} (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1) :
    ∑ b ∈ P.divisors,
      (∑ d ∈ b.divisors, betaSieveWeight false P D β d) * sieveDualDensity g b ≤ 1 := by
  rw [← Finset.sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨one_dvd P, hP.ne_zero⟩)]
  simp only [Nat.divisors_one, Finset.sum_singleton, betaSieveWeight_one, sieveDualDensity_one,
    mul_one]
  refine add_le_of_nonpos_left (Finset.sum_nonpos fun b hb ↦ ?_)
  rcases Finset.mem_erase.mp hb with ⟨hb1', hb_div⟩
  have hbP := Nat.dvd_of_mem_divisors hb_div
  have hb0 := (hP.squarefree_of_dvd hbP).ne_zero
  exact mul_nonpos_of_nonpos_of_nonneg (sum_divisors_betaSieveWeight_false_nonpos hP hbP (by omega))
    (sieveDualDensity_nonneg fun p hp ↦ hgp p (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hbP, hP.ne_zero⟩))

/-- Unconditional upper beta-sieve local-density lower bound. -/
theorem prod_one_sub_le_sum_divisors_betaSieveWeight_true_mul {P : ℕ} (hP : Squarefree P)
    (D β : ℝ) {g : ℕ → ℝ} (hg : IsMultiplicativeOnDivisors P g)
    (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1) :
    (∏ p ∈ P.primeFactors, (1 - g p)) ≤ ∑ d ∈ P.divisors, betaSieveWeight true P D β d * g d := by
  rw [sum_divisors_mul_eq_prod_mul_sum_sieveDualDensity hP _ hg fun p hp ↦ (hgp p hp).2.ne]
  exact le_mul_of_one_le_right (Finset.prod_nonneg fun p hp ↦ (sub_pos.mpr (hgp p hp).2).le)
    (one_le_sum_divisors_betaSieveWeight_true_sieveDualDensity hP D β hgp)

/-- Unconditional lower beta-sieve local-density upper bound. -/
theorem sum_divisors_betaSieveWeight_false_mul_le_prod_one_sub {P : ℕ} (hP : Squarefree P)
    (D β : ℝ) {g : ℕ → ℝ} (hg : IsMultiplicativeOnDivisors P g)
    (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1) :
    ∑ d ∈ P.divisors, betaSieveWeight false P D β d * g d ≤ ∏ p ∈ P.primeFactors, (1 - g p) := by
  rw [sum_divisors_mul_eq_prod_mul_sum_sieveDualDensity hP _ hg fun p hp ↦ (hgp p hp).2.ne]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun p hp ↦ (sub_pos.mpr (hgp p hp).2).le)
    (sum_divisors_betaSieveWeight_false_sieveDualDensity_le_one hP D β hgp)

/-- Master Buchstab-error bound for the Rosser--Iwaniec beta-sieve at $\beta = 9 \kappa + 1$. -/
theorem abs_sum_divisors_betaSieveWeight_mul_sub_prod_le (upper : Bool) {P : ℕ}
    (hP : Squarefree P) {g : ℕ → ℝ} {κ K z s D : ℝ}
    (hdim : IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hs : 9 * κ + 1 ≤ s) (hD : z ^ s ≤ D) :
    |(∑ d ∈ P.divisors, betaSieveWeight upper P D (9 * κ + 1) d * g d) -
      (∏ p ∈ P.primeFactors, (1 - g p))| ≤
      Real.exp (9 * κ - s) * K ^ 10 * ∏ p ∈ P.primeFactors, (1 - g p) := by
  rcases hdim with ⟨hκ, hK, hg, hgp, hprod_le⟩
  have hdim : IsOneSidedSieveDimension P g κ K := ⟨hκ, hK, hg, hgp, hprod_le⟩
  set β := 9 * κ + 1
  have hβ1 : 1 < β := by simp only [β]; linarith
  have hz1 : 1 < z := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos hz1
  have hD_pos : 0 < D := (Real.rpow_pos_of_pos (by linarith) s).trans_le hD
  rw [sum_divisors_betaSieveWeight_mul_sub_prod hP D β hg, abs_mul,
    show |(if upper then (1 : ℝ) else -1)| = 1 by cases upper <;> norm_num, one_mul]
  let Qgt : ℕ → ℕ := fun p ↦ ∏ q ∈ P.primeFactors with p < q, q
  rw [abs_of_nonneg (Finset.sum_nonneg fun p hpP ↦ mul_nonneg (mul_nonneg (hgp p hpP).1
    (Finset.prod_nonneg fun q hq ↦ (sub_pos.mpr (hgp q (Finset.mem_filter.mp hq).1).2).le))
    (Finset.sum_nonneg fun a ha ↦ nonneg_of_isOneSidedSieveDimension_of_dvd hP hdim
      ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1).trans
        (prod_primeFactors_gt_dvd hP p))))]
  let par : ℕ := if upper then 0 else 1
  have hpar_le1 : par ≤ 1 := by simp only [par]; split_ifs <;> omega
  let k₀ : ℕ := if s < (par : ℝ) + (β + 1) then 0 else ⌊(s - (β + 1) - (par : ℝ)) / 2⌋₊ + 1
  let ms : ℕ := 2 * k₀ + par
  have hms_gt : s < (ms : ℝ) + (β + 1) := by
    simp only [ms, k₀]; split_ifs with hlt <;> push_cast
    · linarith
    · linarith [Nat.lt_floor_add_one ((s - (β + 1) - (par : ℝ)) / 2)]
  have hk₀_min : ∀ k < k₀, (2 * (k : ℝ) + (par : ℝ)) + (β + 1) ≤ s := fun k hk ↦ by
    simp only [k₀] at hk; split_ifs at hk with hlt
    · omega
    · linarith [(Nat.cast_le.mpr (show k ≤ ⌊(s - (β + 1) - (par : ℝ)) / 2⌋₊ by omega)).trans
        (Nat.floor_le (div_nonneg (by linarith) (by norm_num)))]
  set θ := (ms : ℝ) + 2 + 9 * κ - s
  have hθ_pos : 0 < θ := by simp only [θ, β] at hms_gt ⊢; linarith
  have hθ_le2 : θ ≤ 2 := by
    by_cases hk0 : k₀ = 0
    · have hpar_r : (par : ℝ) ≤ 1 := by exact_mod_cast hpar_le1
      simp only [θ, ms, hk0, mul_zero, zero_add]; linarith
    · have hprev := hk₀_min (k₀ - 1) (by omega)
      have hms_eq : (ms : ℝ) = 2 * ((k₀ - 1 : ℕ) : ℝ) + (par : ℝ) + 2 := by
        simp only [ms]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]; ring
      simp only [θ, β] at hprev ⊢; linarith
  have hno_small : ∀ p ∈ P.primeFactors, ∀ a ∈ (Qgt p).divisors,
      IsBetaSieveStoppedPair upper D β a p → ms ≤ a.primeFactors.card :=
    fun p hpP a haQ hstop ↦ by
      by_contra hlt_ms
      have hpar_a := hstop.2.2.1
      obtain ⟨k, hk_eq⟩ : ∃ k, a.primeFactors.card = 2 * k + par := by
        cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte, par] at hpar_a ⊢ <;>
          rcases hpar_a with ⟨k, hk⟩ <;> exact ⟨k, by omega⟩
      have hle_s := hk₀_min k (by simp only [ms] at hlt_ms; omega)
      have haP : a ∣ P := (Nat.dvd_of_mem_divisors haQ).trans (prod_primeFactors_gt_dvd hP p)
      have hlog0 := mul_log_le_mul_log_of_isBetaSieveStoppedPair hD_pos hz1 hβ1 hD hstop 0
        (Nat.zero_le _) fun q hq ↦ hpz q (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).trans haP,
            hP.ne_zero⟩)
      simp only [_root_.pow_zero, one_mul, mul_zero, tsub_zero] at hlog0
      have hlt_log : (β + 1) * Real.log (p : ℝ) < (β + 1) * Real.log z :=
        mul_lt_mul_of_pos_left (Real.log_lt_log (by exact_mod_cast hstop.2.1.pos) (hpz p hpP))
          (by linarith)
      have hcard_r : (a.primeFactors.card : ℝ) + (β + 1) ≤ s := by
        rw [hk_eq]; push_cast; exact hle_s
      nlinarith
  let M := P.primeFactors.card + 1
  have hcard_decomp : ∀ p ∈ P.primeFactors,
      (∑ a ∈ (Qgt p).divisors with IsBetaSieveStoppedPair upper D β a p, g a) ≤
        ∑ j ∈ Finset.range M, ∑ a ∈ (Qgt p).divisors with
          IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a :=
    fun p hpP ↦ by
      have hsub : ((Qgt p).divisors.filter fun a ↦ IsBetaSieveStoppedPair upper D β a p) ⊆
          (Finset.range M).biUnion fun j ↦ (Qgt p).divisors.filter fun a ↦
            IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j := by
        intro a ha; rcases Finset.mem_filter.mp ha with ⟨haQ, hstop⟩
        have hge := hno_small p hpP a haQ hstop; have hpar_a := hstop.2.2.1
        obtain ⟨j, hj_eq⟩ : ∃ j, a.primeFactors.card = ms + 2 * j := by
          cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte, ms, par] at hpar_a hge ⊢ <;>
            rcases hpar_a with ⟨k, hk⟩ <;> exact ⟨k - k₀, by omega⟩
        have haP : a ∣ P := (Nat.dvd_of_mem_divisors haQ).trans (prod_primeFactors_gt_dvd hP p)
        have hcard_le : a.primeFactors.card ≤ P.primeFactors.card :=
          Finset.card_le_card fun q hq ↦ Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).trans haP,
              hP.ne_zero⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by simp only [M]; omega),
          Finset.mem_filter.mpr ⟨haQ, hstop, hj_eq⟩⟩
      rw [← Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun a h1 h2 ↦ hne
        (by have e1 := (Finset.mem_filter.mp h1).2.2; have e2 := (Finset.mem_filter.mp h2).2.2
            omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ ↦ by
        rcases Finset.mem_biUnion.mp ha with ⟨_, _, ha'⟩
        exact nonneg_of_isOneSidedSieveDimension_of_dvd hP hdim
          ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha').1).trans
            (prod_primeFactors_gt_dvd hP p))
  have hswap : (∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
      ∑ a ∈ (Qgt p).divisors with IsBetaSieveStoppedPair upper D β a p, g a) ≤
      ∑ j ∈ Finset.range M, ∑ p ∈ P.primeFactors,
        g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
          ∑ a ∈ (Qgt p).divisors with
            IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a := by
    rw [← Finset.sum_comm]; refine Finset.sum_le_sum fun p hpP ↦ ?_
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hcard_decomp p hpP)
      (mul_nonneg (hgp p hpP).1 (Finset.prod_nonneg fun q hq ↦
        (sub_pos.mpr (hgp q (Finset.mem_filter.mp hq).1).2).le))
  set VP := ∏ q ∈ P.primeFactors, (1 - g q)
  have hVP_nn : 0 ≤ VP := Finset.prod_nonneg fun q hq ↦ (sub_pos.mpr (hgp q hq).2).le
  refine hswap.trans ((Finset.sum_le_sum fun j _ ↦
    betaSieve_stoppedPair_slice_le upper hP hdim hz hpz hD ms j hθ_pos hθ_le2).trans ?_)
  rw [← Finset.mul_sum]
  have hser := beta_sieve_elementary_series_le hK hθ_pos.le hθ_le2 ms M
  rw [show θ - (ms : ℝ) - 2 = 9 * κ - s by simp only [θ]; ring] at hser
  exact (mul_le_mul_of_nonneg_left hser hVP_nn).trans_eq (by ring)

/-- Dual-density error bound of the Fundamental Lemma at $\beta = 9 \kappa + 1$. -/
theorem abs_sum_divisors_betaSieveWeight_sieveDualDensity_sub_one_le (upper : Bool) {P : ℕ}
    (hP : Squarefree P) {g : ℕ → ℝ} {κ K z s D : ℝ}
    (hdim : IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hs : 9 * κ + 1 ≤ s) (hD : z ^ s ≤ D) :
    |(∑ b ∈ P.divisors,
        (∑ d ∈ b.divisors, betaSieveWeight upper P D (9 * κ + 1) d) * sieveDualDensity g b) - 1| ≤
      Real.exp (9 * κ - s) * K ^ 10 := by
  have hgp := hdim.2.2.2.1
  have hVP_pos : 0 < ∏ p ∈ P.primeFactors, (1 - g p) :=
    Finset.prod_pos fun p hp ↦ sub_pos.mpr (hgp p hp).2
  have hmain := abs_sum_divisors_betaSieveWeight_mul_sub_prod_le upper hP hdim hz hpz hs hD
  rw [sum_divisors_mul_eq_prod_mul_sum_sieveDualDensity hP _ hdim.2.2.1
      fun p hp ↦ (hgp p hp).2.ne, ← _root_.mul_sub_one, abs_mul, abs_of_pos hVP_pos,
    mul_comm (∏ p ∈ P.primeFactors, (1 - g p))] at hmain
  exact le_of_mul_le_mul_right hmain hVP_pos

/-- Fundamental Lemma of the Beta-Sieve (upper local-density upper bound). -/
theorem sum_divisors_betaSieveWeight_true_mul_le {P : ℕ} (hP : Squarefree P) {g : ℕ → ℝ}
    {κ K z s D : ℝ} (hdim : IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hs : 9 * κ + 1 ≤ s) (hD : z ^ s ≤ D) :
    ∑ d ∈ P.divisors, betaSieveWeight true P D (9 * κ + 1) d * g d ≤
      (1 + Real.exp (9 * κ - s) * K ^ 10) * ∏ p ∈ P.primeFactors, (1 - g p) := by
  linarith [(abs_le.mp
    (abs_sum_divisors_betaSieveWeight_mul_sub_prod_le true hP hdim hz hpz hs hD)).2]

/-- Fundamental Lemma of the Beta-Sieve (lower local-density lower bound). -/
theorem le_sum_divisors_betaSieveWeight_false_mul {P : ℕ} (hP : Squarefree P) {g : ℕ → ℝ}
    {κ K z s D : ℝ} (hdim : IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hs : 9 * κ + 1 ≤ s) (hD : z ^ s ≤ D) :
    (1 - Real.exp (9 * κ - s) * K ^ 10) * (∏ p ∈ P.primeFactors, (1 - g p)) ≤
      ∑ d ∈ P.divisors, betaSieveWeight false P D (9 * κ + 1) d * g d := by
  linarith [(abs_le.mp
    (abs_sum_divisors_betaSieveWeight_mul_sub_prod_le false hP hdim hz hpz hs hD)).1]

end Nat

namespace Finset

private lemma sum_mul_sum_divisors_gcd_eq_add {I : Finset ℕ} {P : ℕ} (hP : P ≠ 0)
    (a g w : ℕ → ℝ) (X : ℝ) :
    ∑ n ∈ I, a n * (∑ d ∈ (Nat.gcd n P).divisors, w d) =
      X * (∑ d ∈ P.divisors, w d * g d) +
        ∑ d ∈ P.divisors, w d * ((∑ n ∈ I with d ∣ n, a n) - g d * X) := by
  have heq : ∑ n ∈ I, a n * (∑ d ∈ (Nat.gcd n P).divisors, w d) =
      ∑ d ∈ P.divisors, w d * ∑ n ∈ I with d ∣ n, a n := by
    have hflt : ∀ n ∈ I, a n * (∑ d ∈ (Nat.gcd n P).divisors, w d) =
        ∑ d ∈ P.divisors, if d ∣ n then a n * w d else 0 := fun n _ ↦ by
      rw [Finset.mul_sum, ← Finset.sum_filter,
        ← Nat.divisors_filter_dvd_of_dvd hP (Nat.gcd_dvd_right n P)]
      exact Finset.sum_congr (by ext d; simp +contextual [Nat.dvd_gcd_iff]) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hflt, Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
  rw [heq, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- Sequence-level Fundamental Lemma of the Beta-Sieve (upper sifted-sum bound) at $D = z^s$. -/
theorem siftedSum_Icc_le_betaSieve_upper {P : ℕ} (hP : Squarefree P) {a g : ℕ → ℝ} {N : ℕ}
    (ha : ∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) {X κ K z s D : ℝ} (hX : 0 ≤ X)
    (hdim : Nat.IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hs : 9 * κ + 1 ≤ s) (hD : z ^ s = D) :
    (Finset.Icc 1 N).siftedSum a (Nat.gcd · P) ≤
      X * (1 + Real.exp (9 * κ - s) * K ^ 10) * (∏ p ∈ P.primeFactors, (1 - g p)) +
        ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
          |(∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X| := by
  have hκ : 0 < κ := hdim.1
  have hD_gt1 : 1 < D := hD ▸ Real.one_lt_rpow (by linarith) (by linarith)
  let w := Nat.betaSieveWeight true P D (9 * κ + 1)
  have hsifted : (Finset.Icc 1 N).siftedSum a (Nat.gcd · P) ≤
      ∑ n ∈ Finset.Icc 1 N, a n * ∑ d ∈ (Nat.gcd n P).divisors, w d := by
    rw [Finset.siftedSum_eq_sum_mul_ite]
    refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ (ha n hn)
    simpa [Nat.Coprime] using Nat.le_sum_divisors_gcd_betaSieveWeight_true hP D (9 * κ + 1) n
  rw [sum_mul_sum_divisors_gcd_eq_add hP.ne_zero a g w X,
    Nat.sum_divisors_betaSieveWeight_true_eq_filter_lt hD_gt1 (by linarith)
      fun d ↦ (∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X] at hsifted
  have hmain := mul_le_mul_of_nonneg_left
    (Nat.sum_divisors_betaSieveWeight_true_mul_le hP hdim hz hpz hs hD.le) hX
  have hrem : ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
      w d * ((∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X) ≤
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
        |(∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X| := by
    refine (Finset.sum_le_sum fun d _ ↦ (le_abs_self _).trans ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun d hd ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1,
          (Finset.mem_filter.mp hd).2.le⟩) fun _ _ _ ↦ abs_nonneg _)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Nat.abs_betaSieveWeight_le_one _ _ _ _ _)
  linarith

/-- Sequence-level Fundamental Lemma of the Beta-Sieve (lower sifted-sum bound) at $D = z^s$. -/
theorem betaSieve_lower_le_siftedSum_Icc {P : ℕ} (hP : Squarefree P) {a g : ℕ → ℝ} {N : ℕ}
    (ha : ∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) {X κ K z s D : ℝ} (hX : 0 ≤ X)
    (hdim : Nat.IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hs : 9 * κ + 1 ≤ s) (hD : z ^ s = D) :
    X * (1 - Real.exp (9 * κ - s) * K ^ 10) * (∏ p ∈ P.primeFactors, (1 - g p)) -
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
        |(∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X| ≤
      (Finset.Icc 1 N).siftedSum a (Nat.gcd · P) := by
  have hκ : 0 < κ := hdim.1
  have hD_gt1 : 1 < D := hD ▸ Real.one_lt_rpow (by linarith) (by linarith)
  have hpD : ∀ p ∈ P.primeFactors, (p : ℝ) < D := fun p hp ↦ (hpz p hp).trans_le (by
    rw [← hD]; conv_lhs => rw [← Real.rpow_one z]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  let w := Nat.betaSieveWeight false P D (9 * κ + 1)
  have hsifted : ∑ n ∈ Finset.Icc 1 N, a n * ∑ d ∈ (Nat.gcd n P).divisors, w d ≤
      (Finset.Icc 1 N).siftedSum a (Nat.gcd · P) := by
    rw [Finset.siftedSum_eq_sum_mul_ite]
    refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ (ha n hn)
    simpa [Nat.Coprime] using Nat.sum_divisors_gcd_betaSieveWeight_false_le hP D (9 * κ + 1) n
  rw [sum_mul_sum_divisors_gcd_eq_add hP.ne_zero a g w X,
    Nat.sum_divisors_betaSieveWeight_false_eq_filter_lt hP.ne_zero hD_gt1 (by linarith) hpD
      fun d ↦ (∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X] at hsifted
  have hmain := mul_le_mul_of_nonneg_left
    (Nat.le_sum_divisors_betaSieveWeight_false_mul hP hdim hz hpz hs hD.le) hX
  have hsub_le : ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
      |(∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X| ≤
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
        |(∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X| :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun d hd ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1,
        (Finset.mem_filter.mp hd).2.le⟩) fun _ _ _ ↦ abs_nonneg _
  have hneg_lt : -(∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
      |(∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X|) ≤
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
        w d * ((∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun d _ ↦ ?_
    have habs := (abs_mul (w d) ((∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X)).le.trans
      (mul_le_of_le_one_left (abs_nonneg _) (Nat.abs_betaSieveWeight_le_one _ _ _ _ _))
    linarith [(abs_le.mp habs).1]
  linarith

end Finset

namespace BoundingSieve

/-- `BoundingSieve` upper Fundamental Lemma of the Rosser--Iwaniec beta-sieve at $D = z^s$. -/
theorem siftedSum_le_betaSieve_upper (bs : BoundingSieve) (hX : 0 ≤ bs.totalMass)
    {κ K z s D : ℝ} (hdim : Nat.IsOneSidedSieveDimension bs.prodPrimes bs.nu κ K)
    (hz : 2 ≤ z) (hpz : ∀ p ∈ bs.prodPrimes.primeFactors, (p : ℝ) < z)
    (hs : 9 * κ + 1 ≤ s) (hD : z ^ s = D) :
    bs.siftedSum ≤
      bs.totalMass * (1 + Real.exp (9 * κ - s) * K ^ 10) *
        (∏ p ∈ bs.prodPrimes.primeFactors, (1 - bs.nu p)) +
      ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |bs.rem d| := by
  have hκ : 0 < κ := hdim.1
  have hD_gt1 : 1 < D := hD ▸ Real.one_lt_rpow (by linarith) (by linarith)
  let w := Nat.betaSieveWeight true bs.prodPrimes D (9 * κ + 1)
  have h1 := bs.siftedSum_le_mainSum_errSum_of_upperMoebius w
    (Nat.isUpperMoebius_betaSieveWeight_true bs.prodPrimes_squarefree D (9 * κ + 1))
  have hmain := mul_le_mul_of_nonneg_left (show bs.mainSum w ≤ _ from
    Nat.sum_divisors_betaSieveWeight_true_mul_le bs.prodPrimes_squarefree hdim hz hpz hs hD.le) hX
  have herr : bs.errSum w ≤
      ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |bs.rem d| := by
    rw [BoundingSieve.errSum, show ∑ d ∈ bs.prodPrimes.divisors, |w d| * |bs.rem d| =
      ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |w d| * |bs.rem d| from
      (Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ by
        have hle : D ≤ (d : ℝ) := le_of_not_gt fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨hd, hlt⟩)
        dsimp only [w]; rw [Nat.betaSieveWeight_true_eq_zero_of_le hD_gt1 (by linarith) hle,
          abs_zero, zero_mul]).symm]
    exact Finset.sum_le_sum fun d _ ↦
      mul_le_of_le_one_left (abs_nonneg _) (Nat.abs_betaSieveWeight_le_one _ _ _ _ _)
  linarith

/-- `BoundingSieve` lower Fundamental Lemma of the Rosser--Iwaniec beta-sieve at $D = z^s$. -/
theorem betaSieve_lower_le_siftedSum (bs : BoundingSieve) (hX : 0 ≤ bs.totalMass)
    {κ K z s D : ℝ} (hdim : Nat.IsOneSidedSieveDimension bs.prodPrimes bs.nu κ K)
    (hz : 2 ≤ z) (hpz : ∀ p ∈ bs.prodPrimes.primeFactors, (p : ℝ) < z)
    (hs : 9 * κ + 1 ≤ s) (hD : z ^ s = D) :
    bs.totalMass * (1 - Real.exp (9 * κ - s) * K ^ 10) *
      (∏ p ∈ bs.prodPrimes.primeFactors, (1 - bs.nu p)) -
      ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |bs.rem d| ≤
      bs.siftedSum := by
  have hκ : 0 < κ := hdim.1
  have hD_gt1 : 1 < D := hD ▸ Real.one_lt_rpow (by linarith) (by linarith)
  have hpD : ∀ p ∈ bs.prodPrimes.primeFactors, (p : ℝ) < D := fun p hp ↦ (hpz p hp).trans_le (by
    rw [← hD]; conv_lhs => rw [← Real.rpow_one z]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  let w := Nat.betaSieveWeight false bs.prodPrimes D (9 * κ + 1)
  have hsifted : ∑ d ∈ bs.prodPrimes.divisors, w d * bs.multSum d ≤ bs.siftedSum := by
    have heq : ∑ d ∈ bs.prodPrimes.divisors, w d * bs.multSum d =
        ∑ n ∈ bs.support, bs.weights n * ∑ d ∈ (Nat.gcd n bs.prodPrimes).divisors, w d := by
      trans ∑ n ∈ bs.support, ∑ d ∈ bs.prodPrimes.divisors,
        if d ∣ n then bs.weights n * w d else 0
      · rw [Finset.sum_comm]
        simp_rw [BoundingSieve.multSum, ← Finset.sum_filter, Finset.mul_sum, mul_comm]
      · simp_rw [Finset.mul_sum, ← Finset.sum_filter]
        exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr (by
          rw [← Nat.divisors_filter_dvd_of_dvd bs.prodPrimes_ne_zero (Nat.gcd_dvd_right _ _)]
          ext x; simp +contextual [Nat.dvd_gcd_iff]) fun _ _ ↦ rfl
    rw [heq, bs.siftedSum_eq_sum_support_mul_ite]
    refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ (bs.weights_nonneg n)
    simpa [Nat.Coprime, Nat.gcd_comm] using
      Nat.sum_divisors_gcd_betaSieveWeight_false_le bs.prodPrimes_squarefree D (9 * κ + 1) n
  have hsplit : ∑ d ∈ bs.prodPrimes.divisors, w d * bs.multSum d =
      bs.totalMass * (∑ d ∈ bs.prodPrimes.divisors, w d * bs.nu d) +
        ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), w d * bs.rem d := by
    rw [← Nat.sum_divisors_betaSieveWeight_false_eq_filter_lt bs.prodPrimes_ne_zero hD_gt1
      (by linarith) hpD bs.rem, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [BoundingSieve.rem]; ring
  have hmain := mul_le_mul_of_nonneg_left
    (Nat.le_sum_divisors_betaSieveWeight_false_mul bs.prodPrimes_squarefree hdim hz hpz hs hD.le)
    hX
  have hrem : -(∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |bs.rem d|) ≤
      ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), w d * bs.rem d := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun d _ ↦ ?_
    linarith [(abs_le.mp ((abs_mul (w d) (bs.rem d)).le.trans
      (mul_le_of_le_one_left (abs_nonneg _) (Nat.abs_betaSieveWeight_le_one _ _ _ _ _)))).1]
  linarith

end BoundingSieve
