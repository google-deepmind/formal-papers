module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.NumberTheory.Sieve.LinearFormSieve
import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Rieger's Fourth-Moment Prime-Square Bound

An elementary proof, following Rieger (1968), of the upper bound
$$
  \#\{(p_1, p_2, p_3, p_4) \in \mathcal{P}(Y)^4 :
      p_1^2 + p_2^2 = p_3^2 + p_4^2\}
  \le C \, \frac{Y^2}{(\log Y)^2}
$$
for all integers $Y \ge 4$, where $\mathcal{P}(Y)$ denotes the set of primes in $[1, Y]$.

## Main results

- `PaperLib.NumberTheory.RomanoffSumset.exists_card_prime_sq_sum_eq_le`:
  existence of an absolute constant $C > 0$ such that the number of quadruples of primes
  $(p_1, p_2, p_3, p_4) \in [1, Y]^4$ satisfying $p_1^2 + p_2^2 = p_3^2 + p_4^2$ is at most
  $C Y^2 / (\log Y)^2$ for every $Y \ge 4$.

## References

- G. J. Rieger, *Über die Summe aus einem Quadrat und einem Primzahlquadrat*,
  J. Reine Angew. Math. **231** (1968), 89--100.
-/

public section

namespace PaperLib.NumberTheory.RomanoffSumset

open Finset

/-! ### 1. Elementary Reciprocal, Euler-Product, and Quadratic-Congruence Bounds -/

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) hf

private lemma sum_Icc_inv_sq_le_two (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ 2)⁻¹) ≤ 2 := by
  suffices h : ∀ M : ℕ, 1 ≤ M → (∑ n ∈ Finset.Icc 1 M, ((n : ℝ) ^ 2)⁻¹) ≤ 2 - (M : ℝ)⁻¹ by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · linarith [h N hN, show (0 : ℝ) ≤ (N : ℝ)⁻¹ by positivity]
  intro M hM; induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hstep : (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast; rw [inv_sub_inv hk_pos.ne' (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith

private lemma prod_one_add_eq_sum_squarefree (f : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, (1 + f p)) =
      ∑ d ∈ n.divisors.filter Squarefree, ∏ p ∈ d.primeFactors, f p := by
  classical
  have hpr : ∀ {T : Finset ℕ}, T ∈ n.primeFactors.powerset → ∀ p ∈ T, p.Prime :=
    fun hT _ hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun T _ ↦ ∏ p ∈ T, p) (fun T hT ↦ ?_)
    (fun _ h₁ _ h₂ heq ↦ by
      rw [← Nat.primeFactors_prod (hpr h₁), ← Nat.primeFactors_prod (hpr h₂), heq])
    (fun d hd ↦ by
      rcases Finset.mem_filter.mp hd with ⟨hd_div, hd_sq⟩
      exact ⟨d.primeFactors, Finset.mem_powerset.mpr fun p hp ↦ Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp,
          (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hd_div), hn⟩,
        Nat.prod_primeFactors_of_squarefree hd_sq⟩)
    fun _ hT ↦ by rw [Nat.primeFactors_prod (hpr hT)]
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨(Finset.prod_dvd_prod_of_subset _ _ id (Finset.mem_powerset.mp hT)).trans
      (Nat.prod_primeFactors_dvd n), hn⟩,
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hne ↦ Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hpr hT p hp) (hpr hT q hq)).mpr hne))
      fun p hp ↦ (hpr hT p hp).squarefree⟩

private lemma prod_one_add_div_eq_sum_squarefree (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, (1 + c / (p : ℝ))) =
      ∑ d ∈ n.divisors.filter Squarefree, c ^ d.primeFactors.card / (d : ℝ) := by
  classical
  rw [prod_one_add_eq_sum_squarefree (fun p ↦ c / (p : ℝ)) hn]
  exact Finset.sum_congr rfl fun d hd ↦ by
    rw [Finset.prod_div_distrib, Finset.prod_const, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd).2]

private lemma sum_squarefree_pow_div_sq_le_exp {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    (∑ d ∈ (Finset.Icc 1 N).filter Squarefree, c ^ d.primeFactors.card / (d : ℝ) ^ 2) ≤
      Real.exp (2 * c) := by
  classical
  let S := (Finset.Icc 1 N).filter Nat.Prime
  have hle1 : (∑ d ∈ (Finset.Icc 1 N).filter Squarefree, c ^ d.primeFactors.card / (d : ℝ) ^ 2) ≤
      ∑ T ∈ S.powerset, ∏ p ∈ T, (c / (p : ℝ) ^ 2) := by
    have hrew : (∑ d ∈ (Finset.Icc 1 N).filter Squarefree, c ^ d.primeFactors.card / (d : ℝ) ^ 2) =
        ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, ∏ p ∈ d.primeFactors, (c / (p : ℝ) ^ 2) :=
      Finset.sum_congr rfl fun d hd ↦ by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_pow, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd).2]
    rw [hrew, ← Finset.sum_image (f := fun T : Finset ℕ ↦ ∏ p ∈ T, (c / (p : ℝ) ^ 2))
      fun d₁ hd₁ d₂ hd₂ heq ↦ by
        rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd₁).2,
          ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd₂).2, heq]]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun d hd ↦ ?_)
      fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1 with ⟨hd1, hdN⟩
    exact Finset.mem_powerset.mpr fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
        (Nat.le_of_dvd hd1 (Nat.dvd_of_mem_primeFactors hp)).trans hdN⟩,
      Nat.prime_of_mem_primeFactors hp⟩
  refine hle1.trans ?_
  rw [← Finset.prod_one_add]
  refine (Real.prod_one_add_le_exp_sum S fun _ ↦ by positivity).trans (Real.exp_le_exp.mpr ?_)
  calc ∑ p ∈ S, c / (p : ℝ) ^ 2
      = c * ∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_inv _ _
    _ ≤ c * ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
          positivity) hc
    _ ≤ 2 * c := by linarith [mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two N) hc]

private lemma sum_Icc_prod_one_add_div_weighted (c : ℝ) (w : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors, (1 + c / (p : ℝ))) * w n) =
      ∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
        (c ^ d.primeFactors.card / (d : ℝ)) * ∑ n ∈ (Finset.Icc 1 N).filter (d ∣ ·), w n := by
  classical
  calc _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
          if d ∣ n then (c ^ d.primeFactors.card / (d : ℝ)) * w n else 0 :=
        Finset.sum_congr rfl fun n hn ↦ by
          rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
          rw [prod_one_add_div_eq_sum_squarefree c (by omega), Finset.sum_mul, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
          exact ⟨fun ⟨⟨hdn, _⟩, hsq⟩ ↦ ⟨⟨⟨Nat.pos_of_ne_zero hsq.ne_zero,
              (Nat.le_of_dvd hn1 hdn).trans hnN⟩, hsq⟩, hdn⟩,
            fun ⟨⟨_, hsq⟩, hdn⟩ ↦ ⟨⟨hdn, by omega⟩, hsq⟩⟩
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter, ← Finset.mul_sum]

private lemma sum_Icc_prod_one_add_div_le {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ∏ p ∈ n.primeFactors, (1 + c / (p : ℝ))) ≤
      Real.exp (2 * c) * (N : ℝ) := by
  classical
  have h1 := sum_Icc_prod_one_add_div_weighted c (fun _ ↦ 1) N
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h1; rw [h1]
  have hcard : ∀ d ∈ (Finset.Icc 1 N).filter Squarefree,
      (((Finset.Icc 1 N).filter (d ∣ ·)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) := fun d hd ↦ by
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hnat : ((Finset.Icc 1 N).filter (d ∣ ·)).card ≤ N / d :=
      (Finset.card_le_card_of_injOn (fun n ↦ n / d) (fun n hn ↦ by
        rcases Finset.mem_filter.mp hn with ⟨hI, hdn⟩; rcases Finset.mem_Icc.mp hI with ⟨h1, hN⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hdn) hd_pos,
          Nat.div_le_div_right hN⟩)
        fun n₁ hn₁ n₂ hn₂ heq ↦ by
          dsimp only at heq
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2, heq]).trans (by simp)
    exact (Nat.cast_le.mpr hnat).trans ((le_div_iff₀ (by exact_mod_cast hd_pos)).mpr
      (by exact_mod_cast Nat.div_mul_le_self N d))
  calc _ ≤ (∑ d ∈ (Finset.Icc 1 N).filter Squarefree, c ^ d.primeFactors.card / (d : ℝ) ^ 2) *
          (N : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun d hd ↦ ?_
        calc _ ≤ (c ^ d.primeFactors.card / (d : ℝ)) * ((N : ℝ) / (d : ℝ)) :=
              mul_le_mul_of_nonneg_left (hcard d hd) (by positivity)
          _ = _ := by ring
    _ ≤ Real.exp (2 * c) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (sum_squarefree_pow_div_sq_le_exp hc N) (Nat.cast_nonneg N)

private lemma sum_Icc_prod_one_add_div_div_le {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors, (1 + c / (p : ℝ))) / (n : ℝ)) ≤
      Real.exp (2 * c) * (1 + Real.log (N : ℝ)) := by
  classical
  have h1 := sum_Icc_prod_one_add_div_weighted c (fun n ↦ (n : ℝ)⁻¹) N
  simp only [← div_eq_mul_inv] at h1; rw [h1]
  have hharm : (∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
    simpa [harmonic_eq_sum_Icc] using (harmonic_le_one_add_log N : ((harmonic N : ℚ) : ℝ) ≤ _)
  have hinner : ∀ d ∈ (Finset.Icc 1 N).filter Squarefree,
      (∑ n ∈ (Finset.Icc 1 N).filter (d ∣ ·), (n : ℝ)⁻¹) ≤
        (d : ℝ)⁻¹ * (1 + Real.log (N : ℝ)) := fun d hd ↦ by
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hbij : (∑ n ∈ (Finset.Icc 1 N).filter (d ∣ ·), (n : ℝ)⁻¹) =
        (d : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (N / d), (k : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ ↦ n / d) (fun n hn ↦ by
        rcases Finset.mem_filter.mp hn with ⟨hI, hdn⟩; rcases Finset.mem_Icc.mp hI with ⟨h1, hN⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hdn) hd_pos,
          Nat.div_le_div_right hN⟩)
        (fun n₁ hn₁ n₂ hn₂ heq ↦ by
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2, heq])
        (fun k hk ↦ by
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
          exact ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨by nlinarith, (Nat.mul_le_mul_left d hkN).trans (Nat.mul_div_le N d)⟩,
            dvd_mul_right d k⟩, Nat.mul_div_cancel_left k hd_pos⟩)
        fun n hn ↦ by
          conv_lhs => rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]
          push_cast; rw [mul_inv]
    rw [hbij]
    exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.div_le_self N d)) fun _ _ _ ↦ by positivity).trans hharm)
      (by positivity)
  have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) :=
    (Finset.sum_nonneg fun (_ : ℕ) _ ↦ by positivity).trans hharm
  calc _ ≤ (∑ d ∈ (Finset.Icc 1 N).filter Squarefree, c ^ d.primeFactors.card / (d : ℝ) ^ 2) *
          (1 + Real.log (N : ℝ)) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun d hd ↦ ?_
        calc _ ≤ (c ^ d.primeFactors.card / (d : ℝ)) * ((d : ℝ)⁻¹ * (1 + Real.log (N : ℝ))) :=
              mul_le_mul_of_nonneg_left (hinner d hd) (by positivity)
          _ = _ := by ring
    _ ≤ Real.exp (2 * c) * (1 + Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (sum_squarefree_pow_div_sq_le_exp hc N) hlog_nn

private lemma pow_card_primeFactors_le (M : ℕ) (hM : 1 ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    ((M : ℝ) ^ n.primeFactors.card) ≤ (M : ℝ) ^ M * (n : ℝ) := by
  let S₁ := n.primeFactors.filter (· < M); let S₂ := n.primeFactors.filter (M ≤ ·)
  have hunion : n.primeFactors = S₁ ∪ S₂ := by
    ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; constructor
    · intro hp; by_cases h : p < M <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, by omega⟩]
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hS₁ : S₁.card ≤ M := (Finset.card_le_card fun _ hp ↦
    Finset.mem_range.mpr (Finset.mem_filter.mp hp).2).trans (by simp)
  have h2 : (M : ℝ) ^ S₂.card ≤ (n : ℝ) := by
    have hnat : M ^ S₂.card ≤ n := calc
      M ^ S₂.card = ∏ _p ∈ S₂, M := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ S₂, p := Finset.prod_le_prod fun p hp ↦ (Finset.mem_filter.mp hp).2
      _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod_of_subset_of_one_le
          (Finset.filter_subset _ _) fun p hp _ ↦ (Nat.prime_of_mem_primeFactors hp).one_le
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    exact_mod_cast hnat
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega),
    pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast hM) hS₁) h2 (by positivity) (by positivity)

private def sqAddSqSolCount (B m : ℕ) : ℕ :=
  ((Finset.range m).filter fun r ↦ m ∣ B ^ 2 + r ^ 2).card

private lemma sqAddSqSolCount_eq_zmod (B m : ℕ) [NeZero m] :
    sqAddSqSolCount B m =
      (Finset.univ.filter fun x : ZMod m ↦ (B : ZMod m) ^ 2 + x ^ 2 = 0).card := by
  rw [sqAddSqSolCount]
  refine Finset.card_bij (fun r _ ↦ (r : ZMod m)) (fun r hr ↦ ?_)
    (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) fun x hx ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hr ⊢
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]; exact hr.2
  · simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hr₁.1, ZMod.val_natCast_of_lt hr₂.1] at hval
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), ?_⟩,
      ZMod.natCast_zmod_val x⟩
    rw [← ZMod.natCast_eq_zero_iff]; simpa [ZMod.natCast_zmod_val] using hx

private lemma sqAddSqSolCount_mul_of_coprime (B : ℕ) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hcop : m.Coprime k) :
    sqAddSqSolCount B (m * k) = sqAddSqSolCount B m * sqAddSqSolCount B k := by
  have : NeZero m := ⟨by omega⟩; have : NeZero k := ⟨by omega⟩
  have : NeZero (m * k) := ⟨by positivity⟩
  rw [sqAddSqSolCount_eq_zmod, sqAddSqSolCount_eq_zmod, sqAddSqSolCount_eq_zmod,
    ← Finset.card_product]
  let e := ZMod.chineseRemainder hcop
  have hiff : ∀ x : ZMod (m * k),
      ((B : ZMod (m * k)) ^ 2 + x ^ 2 = 0) ↔
        ((B : ZMod m) ^ 2 + (e x).1 ^ 2 = 0) ∧ ((B : ZMod k) ^ 2 + (e x).2 ^ 2 = 0) := fun x ↦ by
    let v : ZMod (m * k) := (B : ZMod (m * k)) ^ 2 + x ^ 2
    have h0 : v = 0 ↔ ((RingHom.fst _ _).comp e.toRingHom) v = 0 ∧
        ((RingHom.snd _ _).comp e.toRingHom) v = 0 :=
      ⟨fun h ↦ by simp [h], fun ⟨h1, h2⟩ ↦ e.injective (by rw [map_zero]; exact Prod.ext h1 h2)⟩
    simpa [v, e] using h0
  refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ by simpa [hiff x] using hx)
    (fun _ _ _ _ h ↦ e.injective h) fun ⟨y, z⟩ hyz ↦ ⟨e.symm (y, z), ?_, e.apply_symm_apply _⟩
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hyz ⊢
  rwa [hiff, e.apply_symm_apply]

private lemma sqAddSqSolCount_prime_le (B : ℕ) {p : ℕ} (hp : p.Prime) :
    sqAddSqSolCount B p ≤ 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  rw [sqAddSqSolCount_eq_zmod]
  by_cases hempty :
      (Finset.univ.filter fun x : ZMod p ↦ (B : ZMod p) ^ 2 + x ^ 2 = 0).Nonempty
  · rcases hempty with ⟨x₀, hx₀⟩
    have hx₀' : (B : ZMod p) ^ 2 + x₀ ^ 2 = 0 := (Finset.mem_filter.mp hx₀).2
    refine (Finset.card_le_card (t := ({x₀, -x₀} : Finset (ZMod p))) fun x hx ↦ ?_).trans
      Finset.card_le_two
    have hmul : (x - x₀) * (x + x₀) = 0 := by linear_combination (Finset.mem_filter.mp hx).2 - hx₀'
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
    · exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left h2)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.card_empty]; exact Nat.zero_le 2

private lemma sqAddSqSolCount_le_two_pow (B : ℕ) {d : ℕ} (hd : Squarefree d) :
    sqAddSqSolCount B d ≤ 2 ^ d.primeFactors.card := by
  suffices h : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      sqAddSqSolCount B (∏ p ∈ S, p) ≤ 2 ^ S.card by
    have := h d.primeFactors fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
    rwa [Nat.prod_primeFactors_of_squarefree hd] at this
  intro S
  induction S using Finset.cons_induction with
  | empty => intro _; simp [sqAddSqSolCount]
  | cons p T hpT ih =>
    intro hprime
    have hp := hprime p (Finset.mem_cons_self p T)
    have hTp : ∀ q ∈ T, q.Prime := fun q hq ↦ hprime q (Finset.mem_cons_of_mem hq)
    have hTpos : 1 ≤ ∏ q ∈ T, q := Finset.one_le_prod fun q hq ↦ (hTp q hq).one_le
    have hcop : p.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hTp q hq)).mpr fun h ↦ hpT (h ▸ hq)
    rw [Finset.prod_cons, Finset.card_cons, pow_succ',
      sqAddSqSolCount_mul_of_coprime B hp.one_le hTpos hcop]
    exact Nat.mul_le_mul (sqAddSqSolCount_prime_le B hp) (ih hTp)

private lemma sum_coprime_prod_sq_add_sq_le (K : ℕ) {B : ℕ} (hB : 1 ≤ B) :
    (∑ A ∈ (Finset.Icc 1 (B - 1)).filter (Nat.Coprime · B),
        ∏ p ∈ (B ^ 2 + A ^ 2).primeFactors, (1 + (K : ℝ) / (p : ℝ))) ≤
      (2 * Real.exp (4 * (K : ℝ)) +
        2 * ((((K + 1) ^ 2 : ℕ) : ℝ) ^ ((K + 1) ^ 2))) * (B : ℝ) := by
  classical
  let F := (Finset.Icc 1 (B - 1)).filter (Nat.Coprime · B)
  let M : ℕ := (K + 1) ^ 2
  have hM1 : 1 ≤ M := one_le_pow₀ (Nat.succ_le_succ (Nat.zero_le K))
  have hsplit : ∀ A ∈ F,
      (∏ p ∈ (B ^ 2 + A ^ 2).primeFactors, (1 + (K : ℝ) / (p : ℝ))) =
        (∑ d ∈ ((B ^ 2 + A ^ 2).divisors.filter Squarefree).filter (· ≤ B),
            (K : ℝ) ^ d.primeFactors.card / (d : ℝ)) +
        (∑ d ∈ ((B ^ 2 + A ^ 2).divisors.filter Squarefree).filter (fun d ↦ ¬ d ≤ B),
            (K : ℝ) ^ d.primeFactors.card / (d : ℝ)) := fun A _ ↦ by
    rw [prod_one_add_div_eq_sum_squarefree (K : ℝ) (by positivity),
      Finset.sum_filter_add_sum_filter_not]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have htail : (∑ A ∈ F,
      ∑ d ∈ ((B ^ 2 + A ^ 2).divisors.filter Squarefree).filter (fun d ↦ ¬ d ≤ B),
        (K : ℝ) ^ d.primeFactors.card / (d : ℝ)) ≤ (2 * (M : ℝ) ^ M) * (B : ℝ) := by
    have hpt : ∀ A ∈ F,
        (∑ d ∈ ((B ^ 2 + A ^ 2).divisors.filter Squarefree).filter (fun d ↦ ¬ d ≤ B),
          (K : ℝ) ^ d.primeFactors.card / (d : ℝ)) ≤ 2 * (M : ℝ) ^ M := by
      intro A hA
      have hA_le : A ≤ B := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hA).1).2; omega
      have hn_pos : 1 ≤ B ^ 2 + A ^ 2 := by nlinarith
      have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
      have hsum_all : (∑ d ∈ (B ^ 2 + A ^ 2).divisors.filter Squarefree,
            (K : ℝ) ^ d.primeFactors.card) = ((K : ℝ) + 1) ^ (B ^ 2 + A ^ 2).primeFactors.card := by
        have h := prod_one_add_eq_sum_squarefree (fun _ ↦ (K : ℝ)) (by omega : B ^ 2 + A ^ 2 ≠ 0)
        simp only [Finset.prod_const] at h; rw [← h, add_comm]
      have hpow_le : ((K : ℝ) + 1) ^ (B ^ 2 + A ^ 2).primeFactors.card ≤
          2 * (M : ℝ) ^ M * (B : ℝ) := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
        have hM_cast : (M : ℝ) = ((K : ℝ) + 1) ^ 2 := by dsimp [M]; push_cast; ring
        have hMM : (1 : ℝ) ≤ (M : ℝ) ^ M := one_le_pow₀ (by exact_mod_cast hM1)
        calc (((K : ℝ) + 1) ^ (B ^ 2 + A ^ 2).primeFactors.card) ^ 2
            = (M : ℝ) ^ (B ^ 2 + A ^ 2).primeFactors.card := by
              rw [hM_cast, ← pow_mul, mul_comm, pow_mul]
          _ ≤ (M : ℝ) ^ M * ((B ^ 2 + A ^ 2 : ℕ) : ℝ) := pow_card_primeFactors_le M hM1 hn_pos
          _ ≤ (M : ℝ) ^ M * (2 * (B : ℝ) ^ 2) := mul_le_mul_of_nonneg_left
              (by exact_mod_cast (by nlinarith : B ^ 2 + A ^ 2 ≤ 2 * B ^ 2)) (by positivity)
          _ ≤ (2 * (M : ℝ) ^ M * (B : ℝ)) ^ 2 := by nlinarith
      calc _ ≤ ∑ d ∈ ((B ^ 2 + A ^ 2).divisors.filter Squarefree).filter (fun d ↦ ¬ d ≤ B),
              (B : ℝ)⁻¹ * (K : ℝ) ^ d.primeFactors.card := Finset.sum_le_sum fun d hd ↦ by
                rw [div_eq_mul_inv, mul_comm]
                exact mul_le_mul_of_nonneg_right (inv_anti₀ hB_pos
                  (by exact_mod_cast (Nat.lt_of_not_le (Finset.mem_filter.mp hd).2).le))
                  (by positivity)
        _ ≤ ∑ d ∈ (B ^ 2 + A ^ 2).divisors.filter Squarefree,
              (B : ℝ)⁻¹ * (K : ℝ) ^ d.primeFactors.card :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
              positivity
        _ = (B : ℝ)⁻¹ * ((K : ℝ) + 1) ^ (B ^ 2 + A ^ 2).primeFactors.card := by
            rw [← Finset.mul_sum, hsum_all]
        _ ≤ (B : ℝ)⁻¹ * (2 * (M : ℝ) ^ M * (B : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = 2 * (M : ℝ) ^ M := by field_simp [hB_pos.ne']
    have hFcard : (F.card : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans
        (by simp : (Finset.Icc 1 (B - 1)).card ≤ B)
    calc _ ≤ (F.card : ℝ) * (2 * (M : ℝ) ^ M) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hpt
      _ ≤ (2 * (M : ℝ) ^ M) * (B : ℝ) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hFcard (by positivity)
  have hmain : (∑ A ∈ F,
      ∑ d ∈ ((B ^ 2 + A ^ 2).divisors.filter Squarefree).filter (· ≤ B),
        (K : ℝ) ^ d.primeFactors.card / (d : ℝ)) ≤ (2 * Real.exp (4 * (K : ℝ))) * (B : ℝ) := by
    have hswap : (∑ A ∈ F,
        ∑ d ∈ ((B ^ 2 + A ^ 2).divisors.filter Squarefree).filter (· ≤ B),
          (K : ℝ) ^ d.primeFactors.card / (d : ℝ)) =
        ∑ d ∈ (Finset.Icc 1 B).filter Squarefree, (K : ℝ) ^ d.primeFactors.card / (d : ℝ) *
          ((F.filter fun A ↦ d ∣ B ^ 2 + A ^ 2).card : ℝ) := by
      calc _ = ∑ A ∈ F, ∑ d ∈ (Finset.Icc 1 B).filter Squarefree,
              if d ∣ B ^ 2 + A ^ 2 then (K : ℝ) ^ d.primeFactors.card / (d : ℝ) else 0 :=
            Finset.sum_congr rfl fun A _ ↦ by
              rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
              have hne : B ^ 2 + A ^ 2 ≠ 0 := by positivity
              exact ⟨fun ⟨⟨⟨hdvd, _⟩, hsq⟩, hdB⟩ ↦ ⟨⟨⟨Nat.pos_of_ne_zero hsq.ne_zero, hdB⟩, hsq⟩,
                  hdvd⟩, fun ⟨⟨⟨_, hdB⟩, hsq⟩, hdvd⟩ ↦ ⟨⟨⟨hdvd, hne⟩, hsq⟩, hdB⟩⟩
        _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hswap]
    have hcount : ∀ d ∈ (Finset.Icc 1 B).filter Squarefree,
        ((F.filter fun A ↦ d ∣ B ^ 2 + A ^ 2).card : ℝ) ≤
          (2 * (B : ℝ) / (d : ℝ)) * (2 : ℝ) ^ d.primeFactors.card := fun d hd ↦ by
      rcases Finset.mem_filter.mp hd with ⟨hdIcc, hd_sq⟩
      rcases Finset.mem_Icc.mp hdIcc with ⟨hd1, hdB⟩
      have hcard_nat : (F.filter fun A ↦ d ∣ B ^ 2 + A ^ 2).card ≤
          (B / d + 1) * sqAddSqSolCount B d := by
        rw [sqAddSqSolCount, ← Finset.card_range (B / d + 1), ← Finset.card_product]
        refine Finset.card_le_card_of_injOn (fun A ↦ (A / d, A % d)) (fun A hA ↦ ?_)
          fun A₁ _ A₂ _ heq ↦ by
            rw [Prod.mk.injEq] at heq
            rw [← Nat.div_add_mod A₁ d, heq.1, heq.2, Nat.div_add_mod A₂ d]
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, F,
          Finset.mem_Icc] at hA ⊢
        refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)), Nat.mod_lt A hd1, ?_⟩
        have hmod : (B ^ 2 + (A % d) ^ 2) % d = (B ^ 2 + A ^ 2) % d :=
          Nat.ModEq.add_left _ ((Nat.mod_modEq A d).pow 2)
        exact Nat.dvd_iff_mod_eq_zero.mpr (hmod.trans (Nat.dvd_iff_mod_eq_zero.mp hA.2))
      have hdiv_le : ((B / d : ℕ) : ℝ) + 1 ≤ 2 * (B : ℝ) / (d : ℝ) := by
        have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have h1 : ((B / d : ℕ) : ℝ) ≤ (B : ℝ) / (d : ℝ) :=
          (le_div_iff₀ hd_rpos).mpr (by exact_mod_cast Nat.div_mul_le_self B d)
        have h2 : (1 : ℝ) ≤ (B : ℝ) / (d : ℝ) := (one_le_div hd_rpos).mpr (by exact_mod_cast hdB)
        rw [mul_div_assoc]; linarith
      exact (Nat.cast_le.mpr hcard_nat).trans (by
        push_cast
        exact mul_le_mul hdiv_le (by exact_mod_cast sqAddSqSolCount_le_two_pow B hd_sq)
          (Nat.cast_nonneg _) (by positivity))
    calc _ ≤ ∑ d ∈ (Finset.Icc 1 B).filter Squarefree, (K : ℝ) ^ d.primeFactors.card / (d : ℝ) *
              ((2 * (B : ℝ) / (d : ℝ)) * (2 : ℝ) ^ d.primeFactors.card) :=
          Finset.sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left (hcount d hd) (by positivity)
      _ = 2 * (∑ d ∈ (Finset.Icc 1 B).filter Squarefree,
            (2 * (K : ℝ)) ^ d.primeFactors.card / (d : ℝ) ^ 2) * (B : ℝ) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring
      _ ≤ (2 * Real.exp (4 * (K : ℝ))) * (B : ℝ) := by
          have := sum_squarefree_pow_div_sq_le_exp (c := 2 * (K : ℝ)) (by positivity) B
          rw [show 2 * (2 * (K : ℝ)) = 4 * (K : ℝ) by ring] at this
          nlinarith [Nat.cast_nonneg (α := ℝ) B]
  linarith

/-! ### 2. Three-Dimensional Selberg Sieve Bound for the Rieger Linear Forms -/

private def riegerA (A B : ℕ) : Fin 3 → ℤ := ![↑B, ↑B, ↑A]

private def riegerB (A B G : ℕ) : Fin 3 → ℤ := ![↑G * ↑A, -(↑G * ↑A), ↑G * ↑B]

private def riegerDisc (A B G : ℕ) : ℕ :=
  6 * A * B * G * (B - A) * (B + A) * (B ^ 2 + A ^ 2)

private lemma riegerDisc_pos {A B G : ℕ} (hA : 1 ≤ A) (hAB : A < B) (hG : 1 ≤ G) :
    0 < riegerDisc A B G := by
  have : 0 < B - A := Nat.sub_pos_of_lt hAB; have : 0 < B + A := (by omega)
  have : 0 < B ^ 2 + A ^ 2 := (by nlinarith); have : 0 < B := (by omega)
  dsimp [riegerDisc]; positivity

private lemma prime_ge_five_of_not_dvd_riegerDisc {A B G p : ℕ} (hp : p.Prime)
    (hndvd : ¬ p ∣ riegerDisc A B G) : 5 ≤ p := by
  have h2 : p ≠ 2 := fun h ↦ hndvd (h ▸ ⟨3 * A * B * G * (B - A) * (B + A) * (B ^ 2 + A ^ 2),
    by dsimp [riegerDisc]; ring⟩)
  have h3 : p ≠ 3 := fun h ↦ hndvd (h ▸ ⟨2 * A * B * G * (B - A) * (B + A) * (B ^ 2 + A ^ 2),
    by dsimp [riegerDisc]; ring⟩)
  have h4 : p ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide)
  have := hp.two_le; omega

private lemma rieger_solutionCount_prime {A B G p : ℕ} (hAB : A < B)
    (hp : p.Prime) (hndvd : ¬ p ∣ riegerDisc A B G) :
    Int.linearFormSolutionCount 3 (riegerA A B) (riegerB A B G) p = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hD : (riegerDisc A B G : ZMod p) ≠ 0 :=
    fun h0 ↦ hndvd ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have hfac : (riegerDisc A B G : ZMod p) = (2 : ZMod p) * 3 * (A : ZMod p) * (B : ZMod p) *
      (G : ZMod p) * ((B : ZMod p) - (A : ZMod p)) * ((B : ZMod p) + (A : ZMod p)) *
      ((B : ZMod p) ^ 2 + (A : ZMod p) ^ 2) := by
    dsimp [riegerDisc]; rw [← Nat.cast_sub hAB.le]; push_cast; ring
  have h2 : (2 : ZMod p) ≠ 0 := fun h ↦ hD (by rw [hfac, h]; ring)
  have hA0 : (A : ZMod p) ≠ 0 := fun h ↦ hD (by rw [hfac, h]; ring)
  have hB0 : (B : ZMod p) ≠ 0 := fun h ↦ hD (by rw [hfac, h]; ring)
  have hG0 : (G : ZMod p) ≠ 0 := fun h ↦ hD (by rw [hfac, h]; ring)
  have hBsubA : (B : ZMod p) - (A : ZMod p) ≠ 0 := fun h ↦ hD (by rw [hfac, h]; ring)
  have hBaddA : (B : ZMod p) + (A : ZMod p) ≠ 0 := fun h ↦ hD (by rw [hfac, h]; ring)
  have hBsqA : (B : ZMod p) ^ 2 + (A : ZMod p) ^ 2 ≠ 0 := fun h ↦ hD (by rw [hfac, h]; ring)
  let r₀ : ZMod p := -((G : ZMod p) * (A : ZMod p)) / (B : ZMod p)
  let r₁ : ZMod p := ((G : ZMod p) * (A : ZMod p)) / (B : ZMod p)
  let r₂ : ZMod p := -((G : ZMod p) * (B : ZMod p)) / (A : ZMod p)
  have h01 : r₀ ≠ r₁ := fun h ↦ mul_ne_zero (mul_ne_zero h2 hG0) hA0 (by
    dsimp [r₀, r₁] at h; rw [div_eq_div_iff hB0 hB0] at h
    have h' := mul_right_cancel₀ hB0 h; linear_combination -h')
  have h02 : r₀ ≠ r₂ := fun h ↦ mul_ne_zero (mul_ne_zero hG0 hBsubA) hBaddA (by
    dsimp [r₀, r₂] at h; rw [div_eq_div_iff hB0 hA0] at h; linear_combination h)
  have h12 : r₁ ≠ r₂ := fun h ↦ mul_ne_zero hG0 hBsqA (by
    dsimp [r₁, r₂] at h; rw [div_eq_div_iff hB0 hA0] at h; linear_combination h)
  rw [Int.linearFormSolutionCount_eq_card_zmod]
  have hset : (Finset.univ.filter fun x : ZMod p ↦
      ∏ i : Fin 3, ((riegerA A B i : ZMod p) * x + (riegerB A B G i : ZMod p)) = 0) =
      ({r₀, r₁, r₂} : Finset (ZMod p)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.prod_univ_three, riegerA, riegerB,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Int.cast_natCast, Int.cast_neg, Int.cast_mul, Finset.mem_insert,
      Finset.mem_singleton, mul_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · left; dsimp [r₀]; rw [eq_div_iff hB0]; linear_combination h
      · right; left; dsimp [r₁]; rw [eq_div_iff hB0]; linear_combination h
      · right; right; dsimp [r₂]; rw [eq_div_iff hA0]; linear_combination h
    · rintro (rfl | rfl | rfl)
      · left; left; dsimp [r₀]; rw [mul_div_cancel₀ _ hB0]; ring
      · left; right; dsimp [r₁]; rw [mul_div_cancel₀ _ hB0]; ring
      · right; dsimp [r₂]; rw [mul_div_cancel₀ _ hA0]; ring
  rw [hset, Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

private lemma rieger_solutionCount_eq_pow {A B G d : ℕ} (hAB : A < B)
    (hd : Squarefree d) (hcop : d.Coprime (riegerDisc A B G)) :
    Int.linearFormSolutionCount 3 (riegerA A B) (riegerB A B G) d = 3 ^ d.primeFactors.card := by
  suffices h : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ ¬ p ∣ riegerDisc A B G) →
      Int.linearFormSolutionCount 3 (riegerA A B) (riegerB A B G) (∏ p ∈ S, p) = 3 ^ S.card by
    have := h d.primeFactors fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp, fun hdvd ↦
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hdvd)⟩
    rwa [Nat.prod_primeFactors_of_squarefree hd] at this
  intro S; induction S using Finset.cons_induction with
  | empty => intro _; simp
  | cons p T hpT ih =>
    intro hS; have ⟨hp, hp_ndvd⟩ := hS p (Finset.mem_cons_self p T)
    have hT : ∀ q ∈ T, q.Prime ∧ ¬ q ∣ riegerDisc A B G :=
      fun q hq ↦ hS q (Finset.mem_cons_of_mem hq)
    have hcop_pT : p.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hT q hq).1).mpr fun h ↦ hpT (h ▸ hq)
    rw [Finset.prod_cons, Finset.card_cons, pow_succ',
      Int.linearFormSolutionCount_mul_of_coprime _ _ _ hcop_pT,
      rieger_solutionCount_prime hAB hp hp_ndvd, ih hT]

private lemma rieger_selbergSum_lower {A B G m₀ P : ℕ} {X : ℝ}
    (hA : 1 ≤ A) (hAB : A < B) (hG : 1 ≤ G) (_hm₀ : 1 ≤ m₀)
    (hP_sq : Squarefree P) (hcop_P : P.Coprime (riegerDisc A B G))
    (hPz : ∀ p : ℕ, p.Prime → p ≤ m₀ ^ 3 → ¬ p ∣ riegerDisc A B G → p ∣ P)
    (hpos : ∀ p, p.Prime → p ∣ P →
      0 < Int.linearFormSolutionCount 3 (riegerA A B) (riegerB A B G) p)
    (hlt : ∀ p, p.Prime → p ∣ P →
      Int.linearFormSolutionCount 3 (riegerA A B) (riegerB A B G) p < p) :
    (Real.log ((m₀ : ℝ) + 1)) ^ 3 ≤
      (∏ p ∈ (riegerDisc A B G).primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) ^ 3 *
        (Int.linearFormsBoundingSieve 3 (riegerA A B) (riegerB A B G) X P hP_sq hpos hlt).selbergSum
          (m₀ ^ 3) := by
  classical
  let Δ := riegerDisc A B G; have hΔ_pos : 0 < Δ := riegerDisc_pos hA hAB hG
  let s := Int.linearFormsBoundingSieve 3 (riegerA A B) (riegerB A B G) X P hP_sq hpos hlt
  let z := m₀ ^ 3
  refine (pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m₀]))
    (Nat.log_one_add_le_sum_Icc_inv m₀) 3).trans ?_
  let T3 := (Finset.Icc 1 m₀ ×ˢ Finset.Icc 1 m₀) ×ˢ Finset.Icc 1 m₀
  have hcube : (∑ n ∈ Finset.Icc 1 m₀, (n : ℝ)⁻¹) ^ 3 =
      ∑ t ∈ T3, (t.1.1 : ℝ)⁻¹ * (t.1.2 : ℝ)⁻¹ * (t.2 : ℝ)⁻¹ := by
    rw [pow_succ, sq, Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul_sum,
      ← Finset.sum_product']
  rw [hcube]
  let L : (ℕ × ℕ) × ℕ → ℕ :=
    fun t ↦ ∏ p ∈ (t.1.1 * t.1.2 * t.2).primeFactors \ Δ.primeFactors, p
  have hL_mem : ∀ t ∈ T3, L t ∈ P.divisors.filter (· ≤ z) ∧ L t ∣ t.1.1 * t.1.2 * t.2 ∧
      (t.1.1 * t.1.2 * t.2).primeFactors ⊆ Δ.primeFactors ∪ (L t).primeFactors := by
    intro t ht
    rcases Finset.mem_product.mp ht with ⟨ht12, ht3⟩
    rcases Finset.mem_product.mp ht12 with ⟨ht1, ht2⟩
    rcases Finset.mem_Icc.mp ht1 with ⟨h1a, h1b⟩; rcases Finset.mem_Icc.mp ht2 with ⟨h2a, h2b⟩
    rcases Finset.mem_Icc.mp ht3 with ⟨h3a, h3b⟩
    have hprod_pos : 1 ≤ t.1.1 * t.1.2 * t.2 := Nat.mul_pos (Nat.mul_pos h1a h2a) h3a
    have hprod_le : t.1.1 * t.1.2 * t.2 ≤ z := by
      dsimp [z]; rw [pow_succ, sq]; exact Nat.mul_le_mul (Nat.mul_le_mul h1b h2b) h3b
    have hLt_dvd : L t ∣ t.1.1 * t.1.2 * t.2 :=
      (Finset.prod_dvd_prod_of_subset _ _ id Finset.sdiff_subset).trans
        (Nat.prod_primeFactors_dvd _)
    have hLt_pf : (L t).primeFactors = (t.1.1 * t.1.2 * t.2).primeFactors \ Δ.primeFactors :=
      Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
    refine ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦ ?_).trans (Nat.prod_primeFactors_dvd P),
        hP_sq.ne_zero⟩, (Nat.le_of_dvd hprod_pos hLt_dvd).trans hprod_le⟩, hLt_dvd, fun p hp ↦ ?_⟩
    · rcases Finset.mem_sdiff.mp hp with ⟨hp_prod, hp_Δ⟩
      have hp' := Nat.prime_of_mem_primeFactors hp_prod
      exact Nat.mem_primeFactors.mpr ⟨hp', hPz p hp'
        ((Nat.le_of_dvd hprod_pos (Nat.dvd_of_mem_primeFactors hp_prod)).trans hprod_le)
        fun hd ↦ hp_Δ (Nat.mem_primeFactors.mpr ⟨hp', hd, hΔ_pos.ne'⟩), hP_sq.ne_zero⟩
    · by_cases hΔp : p ∈ Δ.primeFactors
      · exact Finset.mem_union_left _ hΔp
      · exact Finset.mem_union_right _ (hLt_pf ▸ Finset.mem_sdiff.mpr ⟨hp, hΔp⟩)
  rw [← Finset.sum_fiberwise_of_maps_to fun t ht ↦ (hL_mem t ht).1, s.selbergSum_def,
    Int.linearFormsBoundingSieve_prodPrimes, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hl_dvd_P : l ∣ P := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1
  have hl_sq : Squarefree l := hP_sq.squarefree_of_dvd hl_dvd_P
  have hcop_lΔ : l.Coprime Δ := hcop_P.coprime_dvd_left hl_dvd_P
  let U := (Finset.Icc 1 z).filter fun u : ℕ ↦ u.primeFactors ⊆ Δ.primeFactors ∪ l.primeFactors
  let J := l.primeFactors → Fin 3
  let part (j : J) (k : Fin 3) : ℕ := ∏ p ∈ l.primeFactors.attach with j p = k, p.val
  have hpart_mul : ∀ j : J, part j 0 * part j 1 * part j 2 = l := fun j ↦ by
    have h := Finset.prod_fiberwise_of_maps_to (s := l.primeFactors.attach)
      (t := (Finset.univ : Finset (Fin 3))) (g := j) (fun _ _ ↦ Finset.mem_univ _) (fun p ↦ p.val)
    rw [Fin.prod_univ_three, Finset.prod_attach l.primeFactors (fun p ↦ p),
      Nat.prod_primeFactors_of_squarefree hl_sq] at h
    exact h
  let jOf (t : (ℕ × ℕ) × ℕ) : J :=
      fun p ↦ if p.val ∣ t.1.1 then 0 else if p.val ∣ t.1.2 then 1 else 2
  let enc (t : (ℕ × ℕ) × ℕ) : J × ((ℕ × ℕ) × ℕ) :=
    (jOf t, ((t.1.1 / part (jOf t) 0, t.1.2 / part (jOf t) 1), t.2 / part (jOf t) 2))
  have henc_dvd : ∀ t ∈ T3.filter (fun t ↦ L t = l),
      part (jOf t) 0 ∣ t.1.1 ∧ part (jOf t) 1 ∣ t.1.2 ∧ part (jOf t) 2 ∣ t.2 := by
    intro t ht; rcases Finset.mem_filter.mp ht with ⟨htT3, hLt⟩
    have hl_dvd_prod : l ∣ t.1.1 * t.1.2 * t.2 := hLt ▸ (hL_mem t htT3).2.1
    have hdvd_set : ∀ (k : Fin 3) (m : ℕ),
        (∀ p : {p // p ∈ l.primeFactors}, jOf t p = k → p.val ∣ m) → part (jOf t) k ∣ m := by
      intro k m hm; dsimp [part]
      have hdvd_l : (∏ p ∈ l.primeFactors.attach with jOf t p = k, p.val) ∣ l := by
        conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hl_sq,
          ← Finset.prod_attach l.primeFactors (fun p ↦ p)]
        exact Finset.prod_dvd_prod_of_subset _ _ Subtype.val (Finset.filter_subset _ _)
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact dvd_zero _
      · rw [← Nat.prod_primeFactors_of_squarefree (hl_sq.squarefree_of_dvd hdvd_l),
          Nat.prod_primeFactors_dvd_iff hm_pos.ne']
        intro q hq; have hq_prime := Nat.prime_of_mem_primeFactors hq
        rcases (hq_prime.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hq) with
          ⟨p, hp_mem, hqp⟩
        have hp_prime := Nat.prime_of_mem_primeFactors p.property
        have hq_eq_p : q = p.val := ((hp_prime.dvd_iff_eq hq_prime.ne_one).mp hqp).symm
        exact hq_eq_p ▸ Nat.mem_primeFactors.mpr
          ⟨hp_prime, hm p (Finset.mem_filter.mp hp_mem).2, hm_pos.ne'⟩
    refine ⟨hdvd_set 0 t.1.1 fun p hp ↦ by
        dsimp [jOf] at hp; split_ifs at hp with h1 h2 <;> [exact h1; simp at hp; simp at hp],
      hdvd_set 1 t.1.2 fun p hp ↦ by
        dsimp [jOf] at hp; split_ifs at hp with h1 h2 <;> [simp at hp; exact h2; simp at hp],
      hdvd_set 2 t.2 fun p hp ↦ by
        dsimp [jOf] at hp; split_ifs at hp with h1 h2
        · simp at hp
        · simp at hp
        · have hp_prime := Nat.prime_of_mem_primeFactors p.property
          rcases hp_prime.dvd_mul.mp
              ((Nat.dvd_of_mem_primeFactors p.property).trans hl_dvd_prod) with
            h12 | h3
          · rcases hp_prime.dvd_mul.mp h12 with h1' | h2'
            · exact False.elim (h1 h1')
            · exact False.elim (h2 h2')
          · exact h3⟩
  have hfiber_le : (∑ t ∈ T3.filter (fun t ↦ L t = l),
        (t.1.1 : ℝ)⁻¹ * (t.1.2 : ℝ)⁻¹ * (t.2 : ℝ)⁻¹) ≤
      ∑ x ∈ (Finset.univ : Finset J) ×ˢ ((U ×ˢ U) ×ˢ U),
        (l : ℝ)⁻¹ * (x.2.1.1 : ℝ)⁻¹ * (x.2.1.2 : ℝ)⁻¹ * (x.2.2 : ℝ)⁻¹ := by
    have hinj : Set.InjOn enc (T3.filter (fun t ↦ L t = l)) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
      have h1 := henc_dvd t₁ ht₁; have h2 := henc_dvd t₂ ht₂
      simp only [enc, Prod.mk.injEq] at heq; rcases heq with ⟨hj, ⟨hu1, hu2⟩, hu3⟩
      exact Prod.ext (Prod.ext
        (by rw [← Nat.mul_div_cancel' h1.1, ← Nat.mul_div_cancel' h2.1, hu1, hj])
        (by rw [← Nat.mul_div_cancel' h1.2.1, ← Nat.mul_div_cancel' h2.2.1, hu2, hj]))
        (by rw [← Nat.mul_div_cancel' h1.2.2, ← Nat.mul_div_cancel' h2.2.2, hu3, hj])
    have hsub : (T3.filter (fun t ↦ L t = l)).image enc ⊆
        (Finset.univ : Finset J) ×ˢ ((U ×ˢ U) ×ˢ U) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      rcases Finset.mem_filter.mp ht with ⟨htT3, hLt⟩; have h_div := henc_dvd t ht
      have hpf_all : (t.1.1 * t.1.2 * t.2).primeFactors ⊆ Δ.primeFactors ∪ l.primeFactors :=
        hLt ▸ (hL_mem t htT3).2.2
      rcases Finset.mem_product.mp htT3 with ⟨ht12, ht3⟩
      rcases Finset.mem_product.mp ht12 with ⟨ht1, ht2⟩
      have hm₀_le_z : m₀ ≤ z := by dsimp [z]; exact Nat.le_self_pow (by norm_num) m₀
      have hpart_pos : ∀ k, 1 ≤ part (jOf t) k := fun k ↦
        Finset.one_le_prod fun p _ ↦ (Nat.prime_of_mem_primeFactors p.property).one_le
      have hmemU : ∀ {m d : ℕ}, m ∈ Finset.Icc 1 m₀ → d ∣ m → 1 ≤ d →
          m ∣ t.1.1 * t.1.2 * t.2 → m / d ∈ U := fun {m d} hm hdm hd1 hm_prod ↦ by
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hmm₀⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm1 hdm) hd1,
          (Nat.div_le_self m d).trans (hmm₀.trans hm₀_le_z)⟩, fun p hp ↦
            hpf_all (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
              ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hdm)).trans hm_prod, by
                have := (Finset.mem_Icc.mp ht1).1; have := (Finset.mem_Icc.mp ht2).1
                have := (Finset.mem_Icc.mp ht3).1; positivity⟩)⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr
          ⟨hmemU ht1 h_div.1 (hpart_pos 0) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
           hmemU ht2 h_div.2.1 (hpart_pos 1) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)⟩,
          hmemU ht3 h_div.2.2 (hpart_pos 2) (dvd_mul_left _ _)⟩⟩
    calc _ = ∑ t ∈ T3.filter (fun t ↦ L t = l),
            (l : ℝ)⁻¹ * ((enc t).2.1.1 : ℝ)⁻¹ * ((enc t).2.1.2 : ℝ)⁻¹ * ((enc t).2.2 : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun t ht ↦ by
            have h_div := henc_dvd t ht
            conv_lhs => rw [← Nat.mul_div_cancel' h_div.1, ← Nat.mul_div_cancel' h_div.2.1,
              ← Nat.mul_div_cancel' h_div.2.2]
            rw [← hpart_mul (jOf t)]; dsimp [enc]; push_cast; ring
      _ = ∑ x ∈ (T3.filter (fun t ↦ L t = l)).image enc,
            (l : ℝ)⁻¹ * (x.2.1.1 : ℝ)⁻¹ * (x.2.1.2 : ℝ)⁻¹ * (x.2.2 : ℝ)⁻¹ :=
          (Finset.sum_image (f := fun x : J × ((ℕ × ℕ) × ℕ) ↦
            (l : ℝ)⁻¹ * (x.2.1.1 : ℝ)⁻¹ * (x.2.1.2 : ℝ)⁻¹ * (x.2.2 : ℝ)⁻¹) hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  refine hfiber_le.trans ?_
  have heval_rhs : (∑ x ∈ (Finset.univ : Finset J) ×ˢ ((U ×ˢ U) ×ˢ U),
        (l : ℝ)⁻¹ * (x.2.1.1 : ℝ)⁻¹ * (x.2.1.2 : ℝ)⁻¹ * (x.2.2 : ℝ)⁻¹) =
      ((3 : ℝ) ^ l.primeFactors.card / (l : ℝ)) * (∑ u ∈ U, (u : ℝ)⁻¹) ^ 3 := by
    rw [Finset.sum_product]; simp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hU3 : (∑ y ∈ (U ×ˢ U) ×ˢ U, (l : ℝ)⁻¹ * (y.1.1 : ℝ)⁻¹ * (y.1.2 : ℝ)⁻¹ * (y.2 : ℝ)⁻¹) =
        (l : ℝ)⁻¹ * (∑ u ∈ U, (u : ℝ)⁻¹) ^ 3 := by
      rw [pow_succ, sq, Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul_sum,
        ← Finset.sum_product', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hU3, div_eq_mul_inv]; ring
  rw [heval_rhs]
  have hU_le : (∑ u ∈ U, (u : ℝ)⁻¹) ≤
      (∏ p ∈ Δ.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) * (∏ p ∈ l.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) :=
    (Finset.sum_inv_primeFactors_subset_le (fun _ hp ↦ by
      rcases Finset.mem_union.mp hp with h1 | h2 <;>
        exact Nat.prime_of_mem_primeFactors ‹_›) z).trans
      (le_of_eq (Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop_lΔ.symm)))
  have hU3_le : (∑ u ∈ U, (u : ℝ)⁻¹) ^ 3 ≤
      (∏ p ∈ Δ.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) ^ 3 *
        (∏ p ∈ l.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hU_le 3
  refine (mul_le_mul_of_nonneg_left hU3_le (by positivity)).trans ?_
  rw [show ((3 : ℝ) ^ l.primeFactors.card / (l : ℝ)) *
        ((∏ p ∈ Δ.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) ^ 3 *
          (∏ p ∈ l.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) ^ 3) =
      (∏ p ∈ Δ.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) ^ 3 *
        (((3 : ℝ) ^ l.primeFactors.card / (l : ℝ)) *
          (∏ p ∈ l.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) ^ 3) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Finset.prod_nonneg fun p hp ↦
    inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))) 3)
  rw [BoundingSieve.selbergTerms_apply, Int.linearFormsBoundingSieve_nu, Int.linearFormNu_apply,
    ite_eq_right_iff.mpr (hl_sq.ne_zero · |>.elim),
    rieger_solutionCount_eq_pow hAB hl_sq hcop_lΔ, Nat.cast_pow, Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun p hp ↦ pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))) 3)
    fun p hp ↦ ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_ndvd : ¬ p ∣ Δ := fun hd ↦ hp_prime.not_dvd_one
    (hcop_lΔ.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd)
  have hp_r : (5 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast prime_ge_five_of_not_dvd_riegerDisc hp_prime hp_ndvd
  rw [Int.linearFormNu_apply, ite_eq_right_iff.mpr (hp_prime.ne_zero · |>.elim),
    rieger_solutionCount_prime hAB hp_prime hp_ndvd, Nat.cast_ofNat, inv_pow]
  have hpos3 : (0 : ℝ) < 1 - 3 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  refine inv_anti₀ hpos3 ?_
  have hdiff : (1 - (p : ℝ)⁻¹) ^ 3 - (1 - 3 / (p : ℝ)) = (3 * (p : ℝ) - 1) / (p : ℝ) ^ 3 := by
    field_simp; ring
  have : 0 ≤ (3 * (p : ℝ) - 1) / (p : ℝ) ^ 3 := div_nonneg (by linarith) (by positivity)
  linarith

private lemma rieger_linearFormsPrimeCount_le {A B G : ℕ} {X : ℝ}
    (hA : 1 ≤ A) (hAB : A < B) (hG : 1 ≤ G) (hX : 1 < X) :
    (Int.linearFormsPrimeCount 3 (riegerA A B) (riegerB A B G) X : ℝ) ≤
      70000 * (∏ p ∈ (riegerDisc A B G).primeFactors, (1 + 5 / (p : ℝ))) *
        (X / (Real.log X) ^ 3) := by
  classical
  let Δ := riegerDisc A B G
  have hlog_pos : 0 < Real.log X := Real.log_pos hX
  let R := Real.exp (Real.log X / 18)
  have hR1 : 1 < R := Real.one_lt_exp_iff.mpr (by positivity)
  let m₀ := ⌊R⌋₊
  have hm₀ : 1 ≤ m₀ := Nat.le_floor (by exact_mod_cast hR1.le)
  let z := m₀ ^ 3
  have hz : 1 ≤ z := one_le_pow₀ hm₀
  let S := (Finset.Icc 1 z).filter fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ Δ
  let P := ∏ p ∈ S, p
  have hP_sq : Squarefree P := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp r hr hne ↦ Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hr).2.1).mpr hne))
    fun p hp ↦ (Finset.mem_filter.mp hp).2.1.squarefree
  have hcop_P : P.Coprime Δ := Nat.Coprime.prod_left fun p hp ↦
    ((Finset.mem_filter.mp hp).2.1.coprime_iff_not_dvd).mpr (Finset.mem_filter.mp hp).2.2
  have hP_le : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ z := fun p hp hpP ↦ by
    rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨r, hrS, hpr⟩
    have hr := Finset.mem_filter.mp hrS
    have heq : p = r := ((hr.2.1.dvd_iff_eq hp.ne_one).mp hpr).symm
    exact heq ▸ (Finset.mem_Icc.mp hr.1).2
  have hP_ge5 : ∀ p : ℕ, p.Prime → p ∣ P → 5 ≤ p := fun p hp hpP ↦
    prime_ge_five_of_not_dvd_riegerDisc hp fun hd ↦
      hp.not_dvd_one (hcop_P.gcd_eq_one ▸ Nat.dvd_gcd hpP hd)
  have hsol_p : ∀ p : ℕ, p.Prime → p ∣ P →
      Int.linearFormSolutionCount 3 (riegerA A B) (riegerB A B G) p = 3 := fun p hp hpP ↦
    rieger_solutionCount_prime hAB hp fun hd ↦
      hp.not_dvd_one (hcop_P.gcd_eq_one ▸ Nat.dvd_gcd hpP hd)
  have hpos : ∀ p, p.Prime → p ∣ P →
      0 < Int.linearFormSolutionCount 3 (riegerA A B) (riegerB A B G) p := fun p hp hpP ↦ by
    rw [hsol_p p hp hpP]; omega
  have hlt : ∀ p, p.Prime → p ∣ P →
      Int.linearFormSolutionCount 3 (riegerA A B) (riegerB A B G) p < p := fun p hp hpP ↦ by
    rw [hsol_p p hp hpP]; have := hP_ge5 p hp hpP; omega
  let s := Int.linearFormsBoundingSieve 3 (riegerA A B) (riegerB A B G) X P hP_sq hpos hlt
  have hha : ∀ i : Fin 3, riegerA A B i ≠ 0 := fun i ↦ by fin_cases i <;> simp [riegerA] <;> omega
  have hstep1 : (Int.linearFormsPrimeCount 3 (riegerA A B) (riegerB A B G) X : ℝ) ≤
      3 * (z : ℝ) + (Int.linearFormsSiftedCount 3 (riegerA A B) (riegerB A B G) X P : ℝ) := by
    exact_mod_cast Int.linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le 3 hha X hP_le
  have hsifted : (Int.linearFormsSiftedCount 3 (riegerA A B) (riegerB A B G) X P : ℝ) ≤
      X / s.selbergSum z + (z : ℝ) ^ 4 := by
    have hmain := Int.linearFormsSiftedCount_le_div_selbergSum_add 3 (riegerA A B) (riegerB A B G)
      X P hP_sq hpos hlt hz
    rw [max_eq_left (by linarith)] at hmain
    refine hmain.trans (add_le_add_right ?_ _)
    have hpow_le_z : ∀ d ∈ P.divisors.filter (· ≤ z), (3 : ℝ) ^ d.primeFactors.card ≤ (z : ℝ) :=
      fun d hd ↦ by
        have hd_dvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
        have h3_le_d : 3 ^ d.primeFactors.card ≤ d := calc
          3 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 3 := (Finset.prod_const _).symm
          _ ≤ ∏ p ∈ d.primeFactors, p := Finset.prod_le_prod fun p hp ↦ by
              have := hP_ge5 p (Nat.prime_of_mem_primeFactors hp)
                ((Nat.dvd_of_mem_primeFactors hp).trans hd_dvd); omega
          _ ≤ d := Nat.le_of_dvd (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1)
              (Nat.prod_primeFactors_dvd d)
        exact_mod_cast h3_le_d.trans (Finset.mem_filter.mp hd).2
    have hcard : ((P.divisors.filter (· ≤ z)).card : ℝ) ≤ (z : ℝ) := by
      exact_mod_cast (Finset.card_le_card (t := Finset.Icc 1 z) fun d hd ↦ Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2⟩).trans
        (by simp)
    calc _ ≤ ∑ d₁ ∈ P.divisors.filter (· ≤ z), ∑ d₂ ∈ P.divisors.filter (· ≤ z),
            (z : ℝ) * (z : ℝ) := Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦ by
          have hlcm_dvd : d₁.lcm d₂ ∣ P := Nat.lcm_dvd
            (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1)
            (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1)
          rw [rieger_solutionCount_eq_pow hAB (hP_sq.squarefree_of_dvd hlcm_dvd)
            (hcop_P.coprime_dvd_left hlcm_dvd), Nat.cast_pow, Nat.cast_ofNat]
          have hsub_pf : (d₁.lcm d₂).primeFactors ⊆ d₁.primeFactors ∪ d₂.primeFactors := by
            intro p hp
            have hp_prime := Nat.prime_of_mem_primeFactors hp
            rcases hp_prime.dvd_mul.mp
              ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.lcm_dvd_mul d₁ d₂)) with h1 | h2
            · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp_prime, h1,
                (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd₁).1).ne'⟩)
            · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp_prime, h2,
                (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd₂).1).ne'⟩)
          calc (3 : ℝ) ^ (d₁.lcm d₂).primeFactors.card
              ≤ (3 : ℝ) ^ (d₁.primeFactors.card + d₂.primeFactors.card) :=
                pow_le_pow_right₀ (by norm_num)
                  ((Finset.card_le_card hsub_pf).trans (Finset.card_union_le _ _))
            _ = (3 : ℝ) ^ d₁.primeFactors.card * (3 : ℝ) ^ d₂.primeFactors.card := pow_add _ _ _
            _ ≤ (z : ℝ) * (z : ℝ) :=
                mul_le_mul (hpow_le_z d₁ hd₁) (hpow_le_z d₂ hd₂) (by positivity) (by positivity)
      _ = ((P.divisors.filter (· ≤ z)).card : ℝ) ^ 2 * ((z : ℝ) * (z : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, sq]; ring
      _ ≤ (z : ℝ) ^ 2 * ((z : ℝ) * (z : ℝ)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (by positivity)
      _ = (z : ℝ) ^ 4 := by ring
  let EΔ := (∏ p ∈ Δ.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) ^ 3
  have hEΔ_ge1 : 1 ≤ EΔ := one_le_pow₀ (one_le_prod_real _ _ fun p hp ↦
    (one_le_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)))).mpr
      (sub_le_self 1 (by positivity)))
  have hlog3 : (Real.log X) ^ 3 / 5832 ≤ EΔ * s.selbergSum z := calc
    (Real.log X) ^ 3 / 5832 = (Real.log X / 18) ^ 3 := by ring
    _ ≤ (Real.log ((m₀ : ℝ) + 1)) ^ 3 := pow_le_pow_left₀ (by positivity) (by
        have := (Real.log_lt_log (by positivity) (Nat.lt_floor_add_one R)).le
        simpa [R, Real.log_exp] using this) 3
    _ ≤ EΔ * s.selbergSum z := rieger_selbergSum_lower (X := X) hA hAB hG hm₀ hP_sq hcop_P
        (fun p hp hpz hndvd ↦ Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpz⟩, hp, hndvd⟩)) hpos hlt
  have hmain_term : X / s.selbergSum z ≤ 5832 * EΔ * (X / (Real.log X) ^ 3) := by
    rw [div_le_iff₀ (zero_lt_one.trans_le (s.one_le_selbergSum hz))]
    calc X = (5832 * X / (Real.log X) ^ 3) * ((Real.log X) ^ 3 / 5832) := by
          field_simp [hlog_pos.ne']
      _ ≤ (5832 * X / (Real.log X) ^ 3) * (EΔ * s.selbergSum z) :=
          mul_le_mul_of_nonneg_left hlog3 (by positivity)
      _ = 5832 * EΔ * (X / (Real.log X) ^ 3) * s.selbergSum z := by ring
  have hrem_term : 3 * (z : ℝ) + (z : ℝ) ^ 4 ≤ 2916 * (X / (Real.log X) ^ 3) := by
    have hz1 : 3 * (z : ℝ) + (z : ℝ) ^ 4 ≤ 4 * (z : ℝ) ^ 4 := by
      linarith [le_self_pow₀ (show (1 : ℝ) ≤ (z : ℝ) by exact_mod_cast hz) (by norm_num : 4 ≠ 0)]
    have hz4 : (z : ℝ) ^ 4 ≤ Real.exp (2 * Real.log X / 3) := calc
      (z : ℝ) ^ 4 ≤ (R ^ 3) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by dsimp [z]; push_cast
              exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 3) 4
      _ = Real.exp (12 * (Real.log X / 18)) := by
          rw [show (R ^ 3) ^ 4 =
              R ^ 12 by ring]; dsimp [R]; rw [← Real.exp_natCast_mul]; push_cast; rfl
      _ = Real.exp (2 * Real.log X / 3) := by ring_nf
    have hexp_bound : (Real.log X) ^ 3 ≤ 729 * Real.exp (Real.log X / 3) := by
      have h3 := pow_le_pow_left₀ (by positivity) (show Real.log X / 9 ≤ Real.exp (Real.log X / 9)
        by linarith [Real.add_one_le_exp (Real.log X / 9)]) 3
      rw [← Real.exp_natCast_mul] at h3
      have h3' : (Real.log X) ^ 3 / 729 ≤ Real.exp (Real.log X / 3) := by
        convert h3 using 1 <;> ring_nf
      linarith
    have hprod_le : (z : ℝ) ^ 4 * (Real.log X) ^ 3 ≤ 729 * X := calc
      _ ≤ Real.exp (2 * Real.log X / 3) * (729 * Real.exp (Real.log X / 3)) :=
            mul_le_mul hz4 hexp_bound (by positivity) (by positivity)
      _ = 729 * Real.exp (2 * Real.log X / 3 + Real.log X / 3) := by rw [Real.exp_add]; ring
      _ = 729 * X := by
          rw [show 2 * Real.log X / 3 + Real.log X / 3 = Real.log X by ring,
            Real.exp_log (by linarith)]
    have hz4_div : (z : ℝ) ^ 4 ≤ 729 * (X / (Real.log X) ^ 3) := by
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hlog_pos 3)]; exact hprod_le
    linarith
  have hEΔ_le : EΔ ≤ 8 * ∏ p ∈ Δ.primeFactors, (1 + 5 / (p : ℝ)) := by
    have hrew : EΔ = ∏ p ∈ Δ.primeFactors, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-3 : ℤ) := by
      dsimp [EΔ]; rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun _ _ ↦ by
        rw [one_div, zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, inv_pow]
    rw [hrew]
    refine (Finset.prod_one_sub_inv_zpow_neg_le
      (fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le) 3).trans ?_
    rw [show (2 : ℝ) ^ 3 = 8 by norm_num]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_)
      (by norm_num)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hdiff : (1 + 5 / (p : ℝ)) - (1 + 1 / (p : ℝ)) ^ 3 =
        (2 * (p : ℝ) ^ 2 - 3 * (p : ℝ) - 1) / (p : ℝ) ^ 3 := by field_simp; ring
    have : 0 ≤ (2 * (p : ℝ) ^ 2 - 3 * (p : ℝ) - 1) / (p : ℝ) ^ 3 :=
      div_nonneg (by nlinarith) (by positivity)
    linarith
  have hXlog_nn : 0 ≤ X / (Real.log X) ^ 3 := by positivity
  have hprod_nn : 0 ≤ ∏ p ∈ Δ.primeFactors, (1 + 5 / (p : ℝ)) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  nlinarith [hstep1, hsifted, hmain_term, hrem_term, hEΔ_ge1, hEΔ_le, hXlog_nn, hprod_nn]

/-! ### 3. Averaging the Singular Series over $(B, A, G)$ -/

private noncomputable def eulerFive (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (1 + 5 / (p : ℝ))

private lemma eulerFive_nonneg (n : ℕ) : 0 ≤ eulerFive n :=
  Finset.prod_nonneg fun _ _ ↦ by positivity

private lemma eulerFive_mul_le {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    eulerFive (m * n) ≤ eulerFive m * eulerFive n := by
  classical
  dsimp [eulerFive]; rw [Nat.primeFactors_mul hm hn]
  have h1 : (∏ p ∈ m.primeFactors ∪ n.primeFactors, (1 + 5 / (p : ℝ))) *
      (∏ p ∈ m.primeFactors ∩ n.primeFactors, (1 + 5 / (p : ℝ))) =
      (∏ p ∈ m.primeFactors, (1 + 5 / (p : ℝ))) * (∏ p ∈ n.primeFactors, (1 + 5 / (p : ℝ))) :=
    Finset.prod_union_inter
  have hinter : 1 ≤ ∏ p ∈ m.primeFactors ∩ n.primeFactors, (1 + 5 / (p : ℝ)) :=
    one_le_prod_real _ _ fun p _ ↦ by linarith [show (0 : ℝ) ≤ 5 / (p : ℝ) by positivity]
  have hprod_nn : 0 ≤ ∏ p ∈ m.primeFactors ∪ n.primeFactors, (1 + 5 / (p : ℝ)) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  nlinarith

private lemma eulerFive_six_le : eulerFive 6 ≤ 10 := by
  have h6 : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]; rfl
  rw [eulerFive, h6, Finset.prod_pair (by norm_num)]; norm_num

private lemma eulerFive_riegerDisc_le {A B G : ℕ} (hA : 1 ≤ A) (hAB : A < B) (hG : 1 ≤ G) :
    eulerFive (riegerDisc A B G) ≤
      10 * eulerFive G * eulerFive B *
        (eulerFive A * eulerFive (B - A) * eulerFive (B + A) * eulerFive (B ^ 2 + A ^ 2)) := by
  have hB : 0 < B := (by omega); have hsub : 0 < B - A := Nat.sub_pos_of_lt hAB
  have hadd : 0 < B + A := (by omega); have hsq : 0 < B ^ 2 + A ^ 2 := (by nlinarith)
  have hm : ∀ {x y : ℕ}, x ≠ 0 → y ≠ 0 → eulerFive (x * y) ≤ eulerFive x * eulerFive y :=
    fun hx hy ↦ eulerFive_mul_le hx hy
  have hnn := eulerFive_nonneg
  dsimp [riegerDisc]
  have h1 := hm (x := 6 * A * B * G * (B - A) * (B + A)) (y := B ^ 2 + A ^ 2)
    (by positivity) hsq.ne'
  have h2 := hm (x := 6 * A * B * G * (B - A)) (y := B + A) (by positivity) hadd.ne'
  have h3 := hm (x := 6 * A * B * G) (y := B - A) (by positivity) hsub.ne'
  have h4 := hm (x := 6 * A * B) (y := G) (by positivity) (by omega)
  have h5 := hm (x := 6 * A) (y := B) (by positivity) hB.ne'
  have h6 := hm (x := 6) (y := A) (by norm_num) (by omega)
  have := mul_le_mul_of_nonneg_right eulerFive_six_le (hnn A)
  have := mul_le_mul_of_nonneg_right (h6.trans this) (hnn B)
  have := mul_le_mul_of_nonneg_right (h5.trans this) (hnn G)
  have := mul_le_mul_of_nonneg_right (h4.trans this) (hnn (B - A))
  have := mul_le_mul_of_nonneg_right (h3.trans this) (hnn (B + A))
  have := mul_le_mul_of_nonneg_right (h2.trans this) (hnn (B ^ 2 + A ^ 2))
  linarith [h1.trans this]

private lemma eulerFive_pow_four_le (n : ℕ) :
    (eulerFive n) ^ 4 ≤ ∏ p ∈ n.primeFactors, (1 + (300 : ℝ) / (p : ℝ)) := by
  rw [eulerFive, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hdiff : (1 + (300 : ℝ) / (p : ℝ)) - (1 + 5 / (p : ℝ)) ^ 4 =
      (((280 * (p : ℝ) - 150) * (p : ℝ) - 500) * (p : ℝ) - 625) / (p : ℝ) ^ 4 := by
    field_simp; ring
  have hnum : (0 : ℝ) ≤ ((280 * (p : ℝ) - 150) * (p : ℝ) - 500) * (p : ℝ) - 625 := by
    have : (410 : ℝ) ≤ 280 * (p : ℝ) - 150 := by linarith
    have : (320 : ℝ) ≤ (280 * (p : ℝ) - 150) * (p : ℝ) - 500 := by nlinarith
    nlinarith
  linarith [div_nonneg hnum (show (0 : ℝ) ≤ (p : ℝ) ^ 4 by positivity)]

private lemma four_mul_le_sum_pow_four {x₁ x₂ x₃ x₄ : ℝ} :
    x₁ * x₂ * x₃ * x₄ ≤ (x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4 + x₄ ^ 4) / 4 := by
  nlinarith [sq_nonneg (x₁ ^ 2 - x₂ ^ 2), sq_nonneg (x₃ ^ 2 - x₄ ^ 2),
    sq_nonneg (x₁ * x₂ - x₃ * x₄)]

private noncomputable def cSq300 : ℝ :=
  2 * Real.exp (4 * (300 : ℝ)) + 2 * ((((300 + 1) ^ 2 : ℕ) : ℝ) ^ ((300 + 1) ^ 2))

private noncomputable def cAB : ℝ := Real.exp 600 + cSq300 / 4

private lemma sum_A_four_prod_le {B : ℕ} (hB : 2 ≤ B) :
    (∑ A ∈ (Finset.Icc 1 (B - 1)).filter (Nat.Coprime · B),
        eulerFive A * eulerFive (B - A) * eulerFive (B + A) * eulerFive (B ^ 2 + A ^ 2)) ≤
      cAB * (B : ℝ) := by
  let F := (Finset.Icc 1 (B - 1)).filter (Nat.Coprime · B)
  let g300 : ℕ → ℝ := fun n ↦ ∏ p ∈ n.primeFactors, (1 + (300 : ℝ) / (p : ℝ))
  have hg_nn : ∀ n, 0 ≤ g300 n := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  have hpt : ∀ A ∈ F,
      eulerFive A * eulerFive (B - A) * eulerFive (B + A) * eulerFive (B ^ 2 + A ^ 2) ≤
        (g300 A + g300 (B - A) + g300 (B + A) + g300 (B ^ 2 + A ^ 2)) / 4 := fun A _ ↦ by
    have h4 := four_mul_le_sum_pow_four (x₁ := eulerFive A) (x₂ := eulerFive (B - A))
      (x₃ := eulerFive (B + A)) (x₄ := eulerFive (B ^ 2 + A ^ 2))
    linarith [eulerFive_pow_four_le A, eulerFive_pow_four_le (B - A),
      eulerFive_pow_four_le (B + A), eulerFive_pow_four_le (B ^ 2 + A ^ 2)]
  have h1 : (∑ A ∈ F, g300 A) ≤ Real.exp 600 * (B : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc 1 B) (fun A hA ↦ by
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hA).1 with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨h1, by omega⟩) fun _ _ _ ↦ hg_nn _).trans (by
        simpa [g300, show 2 * (300 : ℝ) = 600 by norm_num] using
          sum_Icc_prod_one_add_div_le (c := 300) (by norm_num) B)
  have h2 : (∑ A ∈ F, g300 (B - A)) ≤ Real.exp 600 * (B : ℝ) := by
    have hinj : Set.InjOn (fun A ↦ B - A) F := fun A₁ h₁ A₂ h₂ heq ↦ by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h₁).1).2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h₂).1).2; dsimp only at heq; omega
    rw [← Finset.sum_image (f := g300) hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc 1 B) (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨A, hA, rfl⟩
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hA).1 with ⟨_, _⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩) fun _ _ _ ↦ hg_nn _).trans (by
        simpa [g300, show 2 * (300 : ℝ) = 600 by norm_num] using
          sum_Icc_prod_one_add_div_le (c := 300) (by norm_num) B)
  have h3 : (∑ A ∈ F, g300 (B + A)) ≤ 2 * Real.exp 600 * (B : ℝ) := by
    rw [← Finset.sum_image (f := g300) fun _ _ _ _ heq ↦ Nat.add_left_cancel heq]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc 1 (2 * B)) (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨A, hA, rfl⟩
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hA).1 with ⟨_, _⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩) fun _ _ _ ↦ hg_nn _).trans ?_
    have := sum_Icc_prod_one_add_div_le (c := 300) (by norm_num) (2 * B)
    push_cast at this; linarith [show 2 * (300 : ℝ) = 600 by norm_num]
  have h4 : (∑ A ∈ F, g300 (B ^ 2 + A ^ 2)) ≤ cSq300 * (B : ℝ) := by
    simpa [g300, cSq300] using sum_coprime_prod_sq_add_sq_le 300 (by omega : 1 ≤ B)
  calc _ ≤ ∑ A ∈ F, (g300 A + g300 (B - A) + g300 (B + A) + g300 (B ^ 2 + A ^ 2)) / 4 :=
        Finset.sum_le_sum hpt
    _ = ((∑ A ∈ F, g300 A) + (∑ A ∈ F, g300 (B - A)) +
         (∑ A ∈ F, g300 (B + A)) + (∑ A ∈ F, g300 (B ^ 2 + A ^ 2))) / 4 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
    _ ≤ cAB * (B : ℝ) := by dsimp [cAB]; linarith

private noncomputable def cTriple : ℝ :=
  70000 * 64 * 10 * Real.exp 10 * cAB * (2 * Real.exp 10)

private lemma triple_sum_rieger_le {Y : ℕ} (hY : 16 ≤ Y) :
    (∑ B ∈ Finset.Icc 2 (Nat.sqrt Y),
      ∑ A ∈ (Finset.Icc 1 (B - 1)).filter (Nat.Coprime · B),
        ∑ G ∈ Finset.Icc 1 (Y / B),
          (Int.linearFormsPrimeCount 3 (riegerA A B) (riegerB A B G) ((Y / B : ℕ) : ℝ) : ℝ)) ≤
      cTriple * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2 := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hlogY_ge : 2 * Real.log 4 ≤ Real.log (Y : ℝ) := by
    rw [show 2 * Real.log 4 = Real.log (4 ^ 2) by rw [Real.log_pow]; ring]
    exact Real.log_le_log (by positivity) (by norm_num; exact_mod_cast hY)
  have hlog4_gt1 : 1 < Real.log 4 := by
    have := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 4)
    rwa [Real.log_exp] at this
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  have hsqrt_ge4 : 4 ≤ Nat.sqrt Y := by rw [Nat.le_sqrt]; omega
  have hY_le_4sqrt : (Y : ℝ) ≤ 4 * (Nat.sqrt Y : ℝ) ^ 2 := by
    have := Nat.lt_succ_sqrt' Y; have : Nat.sqrt Y + 1 ≤ 2 * Nat.sqrt Y := by omega
    exact_mod_cast (by nlinarith : Y ≤ 4 * (Nat.sqrt Y) ^ 2)
  have hcAB_nn : 0 ≤ cAB := by dsimp [cAB, cSq300]; positivity
  have hinner_B : ∀ B ∈ Finset.Icc 2 (Nat.sqrt Y),
      (∑ A ∈ (Finset.Icc 1 (B - 1)).filter (Nat.Coprime · B),
        ∑ G ∈ Finset.Icc 1 (Y / B),
          (Int.linearFormsPrimeCount 3 (riegerA A B) (riegerB A B G) ((Y / B : ℕ) : ℝ) : ℝ)) ≤
        (70000 * 64 * 10 * Real.exp 10 * cAB) *
          ((Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 3) * (eulerFive B / (B : ℝ)) := by
    intro B hB; rcases Finset.mem_Icc.mp hB with ⟨hB2, hBsqrt⟩
    have hB_pos : 1 ≤ B := (by omega); have hB_rpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
    have hYB_ge_sqrt : Nat.sqrt Y ≤ Y / B := (Nat.le_div_iff_mul_le hB_pos).mpr
      ((Nat.mul_le_mul_left _ hBsqrt).trans (Nat.sqrt_le Y))
    have hYB_gt1 : (1 : ℝ) < ((Y / B : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < Y / B)
    have hYB_le : ((Y / B : ℕ) : ℝ) ≤ (Y : ℝ) / (B : ℝ) :=
      (le_div_iff₀ hB_rpos).mpr (by exact_mod_cast Nat.div_mul_le_self Y B)
    have hlogYB_ge : Real.log (Y : ℝ) / 4 ≤ Real.log ((Y / B : ℕ) : ℝ) := by
      have hsq_ge : (Y : ℝ) / 4 ≤ (((Y / B : ℕ) : ℝ)) ^ 2 := by
        have h1 : (Nat.sqrt Y : ℝ) ≤ ((Y / B : ℕ) : ℝ) := by exact_mod_cast hYB_ge_sqrt
        linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2]
      have hlog_sq := Real.log_le_log (by positivity) hsq_ge
      rw [Real.log_div hY_pos.ne' (by norm_num), Real.log_pow] at hlog_sq
      push_cast at hlog_sq; linarith
    have hX_div_log3 : ((Y / B : ℕ) : ℝ) / (Real.log ((Y / B : ℕ) : ℝ)) ^ 3 ≤
        64 * ((Y : ℝ) / (B : ℝ)) / (Real.log (Y : ℝ)) ^ 3 := by
      have hden : (Real.log (Y : ℝ)) ^ 3 / 64 ≤ (Real.log ((Y / B : ℕ) : ℝ)) ^ 3 := calc
        (Real.log (Y : ℝ)) ^ 3 / 64 = (Real.log (Y : ℝ) / 4) ^ 3 := by ring
        _ ≤ (Real.log ((Y / B : ℕ) : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hlogYB_ge 3
      calc _ ≤ ((Y : ℝ) / (B : ℝ)) / ((Real.log (Y : ℝ)) ^ 3 / 64) :=
            div_le_div₀ (by positivity) hYB_le (by positivity) hden
        _ = 64 * ((Y : ℝ) / (B : ℝ)) / (Real.log (Y : ℝ)) ^ 3 := by ring
    have hsumG : (∑ G ∈ Finset.Icc 1 (Y / B), eulerFive G) ≤
        Real.exp 10 * ((Y : ℝ) / (B : ℝ)) := by
      have := sum_Icc_prod_one_add_div_le (c := 5) (by norm_num) (Y / B)
      rw [show 2 * (5 : ℝ) = 10 by norm_num] at this
      exact this.trans (mul_le_mul_of_nonneg_left hYB_le (by positivity))
    calc _ ≤ ∑ A ∈ (Finset.Icc 1 (B - 1)).filter (Nat.Coprime · B), ∑ G ∈ Finset.Icc 1 (Y / B),
            70000 * (10 * eulerFive G * eulerFive B *
              (eulerFive A * eulerFive (B - A) * eulerFive (B + A) *
                eulerFive (B ^ 2 + A ^ 2))) *
              (64 * ((Y : ℝ) / (B : ℝ)) / (Real.log (Y : ℝ)) ^ 3) := by
          refine Finset.sum_le_sum fun A hA ↦ Finset.sum_le_sum fun G hG ↦ ?_
          rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hA).1 with ⟨hA1, hAB'⟩
          have hAB : A < B := (by omega); have hG1 : 1 ≤ G := (Finset.mem_Icc.mp hG).1
          refine (rieger_linearFormsPrimeCount_le hA1 hAB hG1 hYB_gt1).trans ?_
          have hdisc := eulerFive_riegerDisc_le hA1 hAB hG1
          have hnn_d : 0 ≤ 10 * eulerFive G * eulerFive B *
              (eulerFive A * eulerFive (B - A) * eulerFive (B + A) * eulerFive (B ^ 2 + A ^ 2)) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (eulerFive_nonneg _))
              (eulerFive_nonneg _)) (mul_nonneg (mul_nonneg (mul_nonneg (eulerFive_nonneg _)
              (eulerFive_nonneg _)) (eulerFive_nonneg _)) (eulerFive_nonneg _))
          have hlogYB_pos : 0 < Real.log ((Y / B : ℕ) : ℝ) := Real.log_pos hYB_gt1
          exact mul_le_mul (mul_le_mul_of_nonneg_left hdisc (by norm_num)) hX_div_log3
            (by positivity) (mul_nonneg (by norm_num) hnn_d)
      _ = (70000 * 64 * 10 * ((Y : ℝ) / (B : ℝ)) / (Real.log (Y : ℝ)) ^ 3) * eulerFive B *
            (∑ G ∈ Finset.Icc 1 (Y / B), eulerFive G) *
            (∑ A ∈ (Finset.Icc 1 (B - 1)).filter (Nat.Coprime · B),
              eulerFive A * eulerFive (B - A) * eulerFive (B + A) *
                eulerFive (B ^ 2 + A ^ 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (70000 * 64 * 10 * ((Y : ℝ) / (B : ℝ)) / (Real.log (Y : ℝ)) ^ 3) * eulerFive B *
            (Real.exp 10 * ((Y : ℝ) / (B : ℝ))) * (cAB * (B : ℝ)) := by
          have h1 : 0 ≤ (70000 * 64 * 10 * ((Y : ℝ) / (B : ℝ)) / (Real.log (Y : ℝ)) ^ 3) *
              eulerFive B := mul_nonneg (by positivity) (eulerFive_nonneg B)
          have h3 : 0 ≤ ∑ A ∈ (Finset.Icc 1 (B - 1)).filter (Nat.Coprime · B),
              eulerFive A * eulerFive (B - A) * eulerFive (B + A) * eulerFive (B ^ 2 + A ^ 2) :=
            Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (eulerFive_nonneg _)
              (eulerFive_nonneg _)) (eulerFive_nonneg _)) (eulerFive_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsumG h1) (sum_A_four_prod_le hB2) h3
            (by positivity)
      _ = (70000 * 64 * 10 * Real.exp 10 * cAB) *
            ((Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 3) * (eulerFive B / (B : ℝ)) := by
          field_simp [hB_rpos.ne']
  have hsumB : (∑ B ∈ Finset.Icc 2 (Nat.sqrt Y), eulerFive B / (B : ℝ)) ≤
      2 * Real.exp 10 * Real.log (Y : ℝ) := by
    have hle1 : (∑ B ∈ Finset.Icc 2 (Nat.sqrt Y), eulerFive B / (B : ℝ)) ≤
        Real.exp 10 * (1 + Real.log (Nat.sqrt Y : ℝ)) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_left (a₁ := 1) (a₂ := 2) (by norm_num))
        fun _ _ _ ↦ div_nonneg (eulerFive_nonneg _) (Nat.cast_nonneg _)).trans ?_
      simpa [eulerFive, show 2 * (5 : ℝ) = 10 by norm_num] using
        sum_Icc_prod_one_add_div_div_le (c := 5) (by norm_num) (Nat.sqrt Y)
    have hlog_sqrt : Real.log (Nat.sqrt Y : ℝ) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sqrt_le_self Y)
    calc _ ≤ Real.exp 10 * (1 + Real.log (Nat.sqrt Y : ℝ)) := hle1
      _ ≤ Real.exp 10 * (2 * Real.log (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * Real.exp 10 * Real.log (Y : ℝ) := by ring
  calc _ ≤ (70000 * 64 * 10 * Real.exp 10 * cAB) * ((Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 3) *
          (∑ B ∈ Finset.Icc 2 (Nat.sqrt Y), eulerFive B / (B : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hinner_B
    _ ≤ (70000 * 64 * 10 * Real.exp 10 * cAB) * ((Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 3) *
          (2 * Real.exp 10 * Real.log (Y : ℝ)) :=
        mul_le_mul_of_nonneg_left hsumB (by positivity)
    _ = cTriple * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2 := by
        dsimp [cTriple]; field_simp [hlogY_pos.ne']

/-! ### 4. Reduction of $p_1^2 + p_2^2 = p_3^2 + p_4^2$ and Main Theorem -/

private lemma off_diag_primes_ne_two {p₁ p₂ p₃ p₄ : ℕ}
    (h1 : p₁.Prime) (h2 : p₂.Prime) (h3 : p₃.Prime) (h4 : p₄.Prime)
    (heq : p₁ ^ 2 + p₂ ^ 2 = p₃ ^ 2 + p₄ ^ 2)
    (hne13 : p₁ ≠ p₃) (hne14 : p₁ ≠ p₄) :
    p₁ ≠ 2 ∧ p₂ ≠ 2 ∧ p₃ ≠ 2 ∧ p₄ ≠ 2 := by
  have hsq_mod4 : ∀ n : ℕ, n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := fun n ↦ by
    have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases this with h | h | h | h <;> (rw [Nat.pow_mod, h]; decide)
  have hodd_sq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 % 4 = 1 := fun p hp hne ↦ by
    have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hne
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h | h <;> rw [Nat.pow_mod, h]
  have hne23 : p₂ ≠ p₃ := fun h ↦ by subst h; exact hne14 (by nlinarith)
  have hne24 : p₂ ≠ p₄ := fun h ↦ by subst h; exact hne13 (by nlinarith)
  have haux : ∀ {a b c d : ℕ}, b.Prime → c.Prime → d.Prime →
      a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → a ≠ c → a ≠ d → a ≠ 2 := by
    intro a b c d _ hc hd hsum hac had ha2; subst ha2
    have hc1 := hodd_sq c hc (Ne.symm hac)
    have hd1 := hodd_sq d hd (Ne.symm had)
    have hmod := congrArg (· % 4) hsum
    rcases hsq_mod4 b with hb | hb <;> omega
  exact ⟨haux h2 h3 h4 heq hne13 hne14, haux h1 h3 h4 (by linarith) hne23 hne24,
    haux h4 h1 h2 heq.symm (Ne.symm hne13) (Ne.symm hne23),
    haux h3 h1 h2 (by linarith) (Ne.symm hne14) (Ne.symm hne24)⟩

private def riegerParam (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ × ℕ × ℕ :=
  let u := (t.1.1 - t.2.1) / 2; let v := (t.1.1 + t.2.1) / 2
  let r := (t.2.2 - t.1.2) / 2; let g := Nat.gcd u r
  (u / g, r / g, g, v / (r / g))

private lemma riegerParam_spec {p₁ p₂ p₃ p₄ Y : ℕ}
    (hp1 : p₁.Prime) (hp2 : p₂.Prime) (hp3 : p₃.Prime) (hp4 : p₄.Prime)
    (hp1Y : p₁ ≤ Y) (_hp2Y : p₂ ≤ Y) (_hp3Y : p₃ ≤ Y) (hp4Y : p₄ ≤ Y)
    (heq : p₁ ^ 2 + p₂ ^ 2 = p₃ ^ 2 + p₄ ^ 2)
    (hne13 : p₁ ≠ p₃) (hne14 : p₁ ≠ p₄) (hlt31 : p₃ < p₁) :
    let q := riegerParam ((p₁, p₂), (p₃, p₄))
    let a := q.1; let b := q.2.1; let g := q.2.2.1; let c := q.2.2.2
    1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ g ∧ 1 ≤ c ∧ a ≠ b ∧ a.Coprime b ∧ g < c ∧ g.Coprime c ∧
      max a b * c ≤ Y ∧
      p₁ = b * c + g * a ∧ p₃ = b * c - g * a ∧ g * a < b * c ∧
      p₄ = a * c + g * b ∧ p₂ = a * c - g * b ∧ g * b < a * c := by
  have hlt24 : p₂ < p₄ := by nlinarith
  have ⟨h1ne2, h2ne2, h3ne2, h4ne2⟩ := off_diag_primes_ne_two hp1 hp2 hp3 hp4 heq hne13 hne14
  have ho1 := hp1.eq_two_or_odd.resolve_left h1ne2; have ho2 := hp2.eq_two_or_odd.resolve_left h2ne2
  have ho3 := hp3.eq_two_or_odd.resolve_left h3ne2; have ho4 := hp4.eq_two_or_odd.resolve_left h4ne2
  set u := (p₁ - p₃) / 2; set v := (p₁ + p₃) / 2; set r := (p₄ - p₂) / 2; set s := (p₄ + p₂) / 2
  have h2u : 2 * u = p₁ - p₃ := (by omega); have h2v : 2 * v = p₁ + p₃ := (by omega)
  have h2r : 2 * r = p₄ - p₂ := (by omega); have h2s : 2 * s = p₄ + p₂ := (by omega)
  have hu1 : 1 ≤ u := (by omega); have hr1 : 1 ≤ r := (by omega)
  have hv_le : v ≤ Y := (by omega); have hs_le : s ≤ Y := (by omega)
  have huv_rs : u * v = r * s := by
    have h1 : (2 * u) * (2 * v) + p₃ ^ 2 = p₁ ^ 2 := by rw [h2u, h2v]; zify [hlt31.le]; ring
    have h2 : (2 * r) * (2 * s) + p₂ ^ 2 = p₄ ^ 2 := by rw [h2r, h2s]; zify [hlt24.le]; ring
    nlinarith
  set g := Nat.gcd u r; set a := u / g; set b := r / g
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left r hu1
  have hu_eq : u = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u r)).symm
  have hr_eq : r = g * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right u r)).symm
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hu_eq; omega
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hr_eq; omega
  have hcop_ab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg1
  have hav_bs : a * v = b * s := Nat.eq_of_mul_eq_mul_left hg1
    (by calc g * (a * v) = u * v := by rw [← mul_assoc, ← hu_eq]
          _ = r * s := huv_rs
          _ = g * (b * s) := by rw [hr_eq, mul_assoc])
  set c := v / b
  have hv_eq : v = b * c :=
    (Nat.mul_div_cancel' (hcop_ab.symm.dvd_of_dvd_mul_left ⟨s, hav_bs⟩)).symm
  have hs_eq : s = a * c := Nat.eq_of_mul_eq_mul_left hb1 (by rw [← hav_bs, hv_eq]; ring)
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hv_eq; omega
  have hp1_eq : p₁ = b * c + g * a := (by omega); have hp3_eq : p₃ = b * c - g * a := (by omega)
  have hga_lt : g * a < b * c := (by omega); have hp4_eq : p₄ = a * c + g * b := (by omega)
  have hp2_eq : p₂ = a * c - g * b := (by omega); have hgb_lt : g * b < a * c := (by omega)
  have hab_ne : a ≠ b := fun h ↦ by
    rw [h] at hcop_ab
    have hb_one : b = 1 := by rw [← Nat.gcd_self b]; exact hcop_ab.gcd_eq_one
    rw [h, hb_one] at hp1_eq hp4_eq; exact hne14 (by omega)
  have hgc_lt : g < c := by
    have hmul : g ^ 2 * (a * b) < c ^ 2 * (a * b) := by
      calc g ^ 2 * (a * b) = (g * a) * (g * b) := by ring
        _ < (b * c) * (a * c) := Nat.mul_lt_mul'' hga_lt hgb_lt
        _ = c ^ 2 * (a * b) := by ring
    by_contra h
    exact (Nat.pow_le_pow_left (Nat.le_of_not_lt h) 2).not_gt (Nat.lt_of_mul_lt_mul_right hmul)
  have hcop_gc : g.Coprime c := Nat.coprime_of_dvd fun d hd hdg hdc ↦ by
    have hd1 : d ∣ p₁ := hp1_eq ▸ dvd_add (dvd_mul_of_dvd_right hdc b) (dvd_mul_of_dvd_left hdg a)
    have hd3 : d ∣ p₃ :=
      hp3_eq ▸ Nat.dvd_sub (dvd_mul_of_dvd_right hdc b) (dvd_mul_of_dvd_left hdg a)
    exact hd.not_dvd_one (((Nat.coprime_primes hp1 hp3).mpr hne13).gcd_eq_one ▸ Nat.dvd_gcd hd1 hd3)
  have hmax_c : max a b * c ≤ Y := by
    rcases le_total a b with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> omega
  exact ⟨ha1, hb1, hg1, hc1, hab_ne, hcop_ab, hgc_lt, hcop_gc, hmax_c,
    hp1_eq, hp3_eq, hga_lt, hp4_eq, hp2_eq, hgb_lt⟩

private lemma card_pos_off_diag_le_four_mul_triple_sum (Y : ℕ) :
    let P := (Finset.Icc 1 Y).filter Nat.Prime
    let Qpos := ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun t ↦
      t.1.1 ^ 2 + t.1.2 ^ 2 = t.2.1 ^ 2 + t.2.2 ^ 2 ∧
        t.1.1 ≠ t.2.1 ∧ t.1.1 ≠ t.2.2 ∧ t.2.1 < t.1.1
    Qpos.card ≤ 4 * ∑ B ∈ Finset.Icc 2 (Nat.sqrt Y),
      ∑ A ∈ (Finset.Icc 1 (B - 1)).filter (Nat.Coprime · B),
        ∑ G ∈ Finset.Icc 1 (Y / B),
          Int.linearFormsPrimeCount 3 (riegerA A B) (riegerB A B G) ((Y / B : ℕ) : ℝ) := by
  classical
  intro P Qpos
  let T : Finset (Σ B : ℕ, Σ A : ℕ, Σ G : ℕ, ℕ) :=
    (Finset.Icc 2 (Nat.sqrt Y)).sigma fun B ↦
      ((Finset.Icc 1 (B - 1)).filter (Nat.Coprime · B)).sigma fun A ↦
        (Finset.Icc 1 (Y / B)).sigma fun G ↦
          Int.linearFormsPrimeFinset 3 (riegerA A B) (riegerB A B G) ((Y / B : ℕ) : ℝ)
  have hTcard : T.card = ∑ B ∈ Finset.Icc 2 (Nat.sqrt Y),
      ∑ A ∈ (Finset.Icc 1 (B - 1)).filter (Nat.Coprime · B),
        ∑ G ∈ Finset.Icc 1 (Y / B),
          Int.linearFormsPrimeCount 3 (riegerA A B) (riegerB A B G) ((Y / B : ℕ) : ℝ) := by
    simp [T, Finset.card_sigma, Int.linearFormsPrimeCount_def]
  rw [← hTcard, show 4 * T.card = ((Finset.univ : Finset (Fin 4)) ×ˢ T).card by simp]
  let phi : ((ℕ × ℕ) × (ℕ × ℕ)) → Fin 4 × (Σ B : ℕ, Σ A : ℕ, Σ G : ℕ, ℕ) := fun t ↦
    let q := riegerParam t
    if max q.1 q.2.1 ≤ Nat.sqrt Y then
      if q.1 < q.2.1 then (0, ⟨q.2.1, q.1, q.2.2.1, q.2.2.2⟩)
      else (1, ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩)
    else
      if q.1 < q.2.1 then (2, ⟨q.2.2.2, q.2.2.1, q.1, q.2.1⟩)
      else (3, ⟨q.2.2.2, q.2.2.1, q.2.1, q.1⟩)
  have hmem_forms : ∀ {A B G n : ℕ}, 1 ≤ n → n ≤ Y / B →
      (B * n + G * A).Prime → (B * n - G * A).Prime → G * A < B * n → (A * n + G * B).Prime →
      n ∈ Int.linearFormsPrimeFinset 3 (riegerA A B) (riegerB A B G) ((Y / B : ℕ) : ℝ) := by
    intro A B G n hn1 hnY hq0 hq1 hlt hq2
    rw [Int.mem_linearFormsPrimeFinset_iff, Nat.floor_natCast]
    refine ⟨⟨hn1, hnY⟩, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨B * n + G * A, hq0, by simp [riegerA, riegerB]⟩
    · exact ⟨B * n - G * A, hq1, by
        simp only [riegerA, riegerB]; rw [Nat.cast_sub hlt.le]; push_cast; ring⟩
    · exact ⟨A * n + G * B, hq2, by simp [riegerA, riegerB]⟩
  have hget : ∀ t ∈ Qpos,
      t.1.1.Prime ∧ t.1.2.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      t.1.1 ≤ Y ∧ t.1.2 ≤ Y ∧ t.2.1 ≤ Y ∧ t.2.2 ≤ Y ∧
      t.1.1 ^ 2 + t.1.2 ^ 2 = t.2.1 ^ 2 + t.2.2 ^ 2 ∧
      t.1.1 ≠ t.2.1 ∧ t.1.1 ≠ t.2.2 ∧ t.2.1 < t.1.1 := fun t ht ↦ by
    simp only [Qpos, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
    exact ⟨ht.1.1.1.2, ht.1.1.2.2, ht.1.2.1.2, ht.1.2.2.2, ht.1.1.1.1.2, ht.1.1.2.1.2,
      ht.1.2.1.1.2, ht.1.2.2.1.2, ht.2⟩
  have hsqrt_le : ∀ {x y : ℕ}, ¬ x ≤ Nat.sqrt Y → x * y ≤ Y → y ≤ Nat.sqrt Y := fun hgt hxy ↦ by
    by_contra hy; have := Nat.lt_succ_sqrt' Y; nlinarith
  refine Finset.card_le_card_of_injOn phi (fun t ht ↦ ?_) fun t₁ ht₁ t₂ ht₂ heq ↦ ?_
  · rcases hget t (Finset.mem_coe.mp ht) with
      ⟨hp1, hp2, hp3, hp4, hp1Y, hp2Y, hp3Y, hp4Y, heq, hne13, hne14, hlt31⟩
    have hsp := riegerParam_spec hp1 hp2 hp3 hp4 hp1Y hp2Y hp3Y hp4Y heq hne13 hne14 hlt31
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, T, Finset.mem_sigma,
      Finset.mem_Icc, Finset.mem_filter, phi]
    generalize riegerParam t = q at hsp ⊢
    rcases q with ⟨a, b, g, c⟩; dsimp only at hsp ⊢
    rcases hsp with ⟨ha1, hb1, hg1, hc1, hab_ne, hcop_ab, hgc_lt, hcop_gc, hmax_c,
      hp1_eq, hp3_eq, hga_lt, hp4_eq, hp2_eq, hgb_lt⟩
    by_cases hmax : max a b ≤ Nat.sqrt Y <;> by_cases hab : a < b <;>
      simp only [hmax, hab, ↓reduceIte]
    · have hc_le : c ≤ Y / b := (Nat.le_div_iff_mul_le hb1).mpr
        (by rw [mul_comm]; exact (Nat.mul_le_mul_right c (le_max_right a b)).trans hmax_c)
      exact ⟨⟨by omega, (le_max_right a b).trans hmax⟩, ⟨⟨ha1, by omega⟩, hcop_ab⟩,
        ⟨hg1, hgc_lt.le.trans hc_le⟩,
        hmem_forms hc1 hc_le (hp1_eq ▸ hp1) (hp3_eq ▸ hp3) hga_lt (hp4_eq ▸ hp4)⟩
    · have hc_le : c ≤ Y / a := (Nat.le_div_iff_mul_le ha1).mpr
        (by rw [mul_comm]; exact (Nat.mul_le_mul_right c (le_max_left a b)).trans hmax_c)
      exact ⟨⟨by omega, (le_max_left a b).trans hmax⟩, ⟨⟨hb1, by omega⟩, hcop_ab.symm⟩,
        ⟨hg1, hgc_lt.le.trans hc_le⟩,
        hmem_forms hc1 hc_le (hp4_eq ▸ hp4) (hp2_eq ▸ hp2) hgb_lt (hp1_eq ▸ hp1)⟩
    · have hb_le : b ≤ Y / c := (Nat.le_div_iff_mul_le hc1).mpr
        ((Nat.mul_le_mul_right c (le_max_right a b)).trans hmax_c)
      exact ⟨⟨by omega, hsqrt_le hmax hmax_c⟩, ⟨⟨hg1, by omega⟩, hcop_gc⟩,
        ⟨ha1, hab.le.trans hb_le⟩,
        hmem_forms hb1 hb_le (by rwa [mul_comm c b, mul_comm a g, ← hp1_eq])
          (by rwa [mul_comm c b, mul_comm a g, ← hp3_eq]) (by rwa [mul_comm a g, mul_comm c b])
          (by rwa [add_comm, ← hp4_eq])⟩
    · have ha_le : a ≤ Y / c := (Nat.le_div_iff_mul_le hc1).mpr
        ((Nat.mul_le_mul_right c (le_max_left a b)).trans hmax_c)
      exact ⟨⟨by omega, hsqrt_le hmax hmax_c⟩, ⟨⟨hg1, by omega⟩, hcop_gc⟩,
        ⟨hb1, (by omega : b ≤ a).trans ha_le⟩,
        hmem_forms ha1 ha_le (by rwa [mul_comm c a, mul_comm b g, ← hp4_eq])
          (by rwa [mul_comm c a, mul_comm b g, ← hp2_eq]) (by rwa [mul_comm b g, mul_comm c a])
          (by rwa [add_comm, ← hp1_eq])⟩
  · rcases hget t₁ (Finset.mem_coe.mp ht₁) with
      ⟨hp1, hp2, hp3, hp4, hp1Y, hp2Y, hp3Y, hp4Y, h1eq, h1ne13, h1ne14, h1lt31⟩
    rcases hget t₂ (Finset.mem_coe.mp ht₂) with
      ⟨hq1, hq2, hq3, hq4, hq1Y, hq2Y, hq3Y, hq4Y, h2eq, h2ne13, h2ne14, h2lt31⟩
    have h1 := riegerParam_spec hp1 hp2 hp3 hp4 hp1Y hp2Y hp3Y hp4Y h1eq h1ne13 h1ne14 h1lt31
    have h2 := riegerParam_spec hq1 hq2 hq3 hq4 hq1Y hq2Y hq3Y hq4Y h2eq h2ne13 h2ne14 h2lt31
    dsimp only [phi] at heq
    generalize riegerParam t₁ = q₁ at h1 heq; generalize riegerParam t₂ = q₂ at h2 heq
    rcases q₁ with ⟨a₁, b₁, g₁, c₁⟩; rcases q₂ with ⟨a₂, b₂, g₂, c₂⟩; dsimp only at h1 h2 heq
    split_ifs at heq <;> simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq] at heq
    all_goals
      rcases heq with ⟨hidx, h_a, h_b, h_g, h_c⟩
      first
      | exact absurd hidx (by decide)
      | (subst h_a h_b h_g h_c
         rcases h1 with ⟨_, _, _, _, _, _, _, _, _, h1p1, h1p3, _, h1p4, h1p2, _⟩
         rcases h2 with ⟨_, _, _, _, _, _, _, _, _, h2p1, h2p3, _, h2p4, h2p2, _⟩
         exact Prod.ext (Prod.ext (h1p1.trans h2p1.symm) (h1p2.trans h2p2.symm))
           (Prod.ext (h1p3.trans h2p3.symm) (h1p4.trans h2p4.symm)))

/-- **Rieger's fourth-moment prime-square bound (1968)**:
there exists an absolute constant $C > 0$ such that for every integer $Y \ge 4$, the number of
quadruples $(p_1, p_2, p_3, p_4)$ of primes in $[1, Y]$ satisfying $p_1^2 + p_2^2 = p_3^2 + p_4^2$
is at most $C Y^2 / (\log Y)^2$. -/
theorem exists_card_prime_sq_sum_eq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 4 ≤ Y →
      let P := (Finset.Icc 1 Y).filter Nat.Prime
      ((((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
        fun t ↦ t.1.1 ^ 2 + t.1.2 ^ 2 = t.2.1 ^ 2 + t.2.2 ^ 2).card : ℝ) ≤
        C * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2 := by
  refine ⟨max (16 ^ 4 : ℝ) (128 + 8 * cTriple), lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun Y hY ↦ ?_⟩
  intro P
  let Q := ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun t ↦ t.1.1 ^ 2 + t.1.2 ^ 2 = t.2.1 ^ 2 + t.2.2 ^ 2
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  by_cases hY16 : Y < 16
  · have hPcard : P.card ≤ Y := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have hQcard : Q.card ≤ 16 ^ 4 :=
      (Finset.card_filter_le _ _).trans (by
        rw [Finset.card_product, Finset.card_product,
          show P.card * P.card * (P.card * P.card) = P.card ^ 4 by ring]
        exact Nat.pow_le_pow_left (hPcard.trans hY16.le) 4)
    have hone_le : (1 : ℝ) ≤ (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2 :=
      (one_le_div (pow_pos hlogY_pos 2)).mpr (pow_le_pow_left₀ hlogY_pos.le
        (by linarith [Real.log_le_sub_one_of_pos hY_pos]) 2)
    have hmax16 : (16 ^ 4 : ℝ) ≤ max (16 ^ 4 : ℝ) (128 + 8 * cTriple) := le_max_left _ _
    calc (Q.card : ℝ) ≤ (16 ^ 4 : ℝ) := by exact_mod_cast hQcard
      _ = (16 ^ 4 : ℝ) * 1 := (mul_one _).symm
      _ ≤ max (16 ^ 4 : ℝ) (128 + 8 * cTriple) * ((Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2) :=
          mul_le_mul hmax16 hone_le zero_le_one (le_trans (by positivity) hmax16)
      _ = max (16 ^ 4 : ℝ) (128 + 8 * cTriple) * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2 := by ring
  · push Not at hY16
    let Qdiag1 := Q.filter fun t ↦ t.1.1 = t.2.1; let Qdiag2 := Q.filter fun t ↦ t.1.1 = t.2.2
    let Qoff := Q.filter fun t ↦ t.1.1 ≠ t.2.1 ∧ t.1.1 ≠ t.2.2
    let Qpos := Qoff.filter fun t ↦ t.2.1 < t.1.1
    have hQsub : Q ⊆ (Qdiag1 ∪ Qdiag2) ∪ Qoff := fun t ht ↦ by
      simp only [Qdiag1, Qdiag2, Qoff, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : t.1.1 = t.2.1
      · exact Or.inl (Or.inl ⟨ht, h1⟩)
      · by_cases h2 : t.1.1 = t.2.2
        · exact Or.inl (Or.inr ⟨ht, h2⟩)
        · exact Or.inr ⟨ht, h1, h2⟩
    have hdiag : ∀ (S : Finset ((ℕ × ℕ) × (ℕ × ℕ))), S ⊆ Q →
        (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁.1 = t₂.1 → t₁.2 = t₂.2) → S.card ≤ P.card ^ 2 := by
      intro S hSQ hinj; rw [sq, ← Finset.card_product]
      exact Finset.card_le_card_of_injOn (fun t ↦ t.1)
        (fun t ht ↦ (Finset.mem_product.mp (Finset.mem_filter.mp (hSQ ht)).1).1)
        fun t₁ ht₁ t₂ ht₂ heq ↦ Prod.ext heq (hinj t₁ ht₁ t₂ ht₂ heq)
    have hdiag1 : Qdiag1.card ≤ P.card ^ 2 :=
      hdiag Qdiag1 (Finset.filter_subset _ _) fun t₁ ht₁ t₂ ht₂ heq ↦ by
        rcases Finset.mem_filter.mp ht₁ with ⟨h1Q, h1eq⟩
        rcases Finset.mem_filter.mp ht₂ with ⟨h2Q, h2eq⟩
        have := (Finset.mem_filter.mp h1Q).2; have := (Finset.mem_filter.mp h2Q).2
        have h12 : t₁.1.2 = t₁.2.2 := by nlinarith
        have h22 : t₂.1.2 = t₂.2.2 := by nlinarith
        exact Prod.ext (by rw [← h1eq, ← h2eq, congrArg Prod.fst heq])
          (by rw [← h12, ← h22, congrArg Prod.snd heq])
    have hdiag2 : Qdiag2.card ≤ P.card ^ 2 :=
      hdiag Qdiag2 (Finset.filter_subset _ _) fun t₁ ht₁ t₂ ht₂ heq ↦ by
        rcases Finset.mem_filter.mp ht₁ with ⟨h1Q, h1eq⟩
        rcases Finset.mem_filter.mp ht₂ with ⟨h2Q, h2eq⟩
        have := (Finset.mem_filter.mp h1Q).2; have := (Finset.mem_filter.mp h2Q).2
        have h12 : t₁.1.2 = t₁.2.1 := by nlinarith
        have h22 : t₂.1.2 = t₂.2.1 := by nlinarith
        exact Prod.ext (by rw [← h12, ← h22, congrArg Prod.snd heq])
          (by rw [← h1eq, ← h2eq, congrArg Prod.fst heq])
    have hoff_le : Qoff.card ≤ 2 * Qpos.card := by
      let Qneg := Qoff.filter fun t ↦ t.1.1 < t.2.1
      have hsub_off : Qoff ⊆ Qpos ∪ Qneg := fun t ht ↦ by
        rcases lt_or_gt_of_ne (Finset.mem_filter.mp ht).2.1 with hlt | hgt
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hlt⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hgt⟩)
      have hneg_le : Qneg.card ≤ Qpos.card :=
        Finset.card_le_card_of_injOn (fun t ↦ (t.2, t.1)) (fun t ht ↦ by
          rcases Finset.mem_filter.mp ht with ⟨ht_off, hlt⟩
          rcases Finset.mem_filter.mp ht_off with ⟨ht_Q, hne13, hne14⟩
          rcases Finset.mem_filter.mp ht_Q with ⟨ht_P, hsum⟩
          rcases Finset.mem_product.mp ht_P with ⟨h12, h34⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨h34, h12⟩, hsum.symm⟩, Ne.symm hne13,
            fun h ↦ hne14 (by nlinarith)⟩, hlt⟩)
          fun _ _ _ _ heq ↦ Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      have := (Finset.card_le_card hsub_off).trans (Finset.card_union_le _ _); omega
    have hQ_nat : Q.card ≤ 2 * P.card ^ 2 + 2 * Qpos.card := by
      have h1 := (Finset.card_le_card hQsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le Qdiag1 Qdiag2; omega
    have hP_le_pi : P.card ≤ Nat.primeCounting ⌊(Y : ℝ)⌋₊ := by
      rw [Nat.floor_natCast, ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_zero]
      exact Finset.card_le_card fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
        rcases Finset.mem_Icc.mp hpI with ⟨hp1, hpY⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpY⟩, hpr⟩
    have hpi_le : (P.card : ℝ) ≤ 8 * (Y : ℝ) / Real.log (Y : ℝ) :=
      (Nat.cast_le.mpr hP_le_pi).trans
        (Nat.primeCounting_floor_le_mul_div_log (by exact_mod_cast hY))
    have hdiag_real : 2 * (P.card : ℝ) ^ 2 ≤ 128 * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2 := calc
      2 * (P.card : ℝ) ^ 2 ≤ 2 * (8 * (Y : ℝ) / Real.log (Y : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hpi_le 2) (by norm_num)
      _ = 128 * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2 := by ring
    have hQpos_eq : Qpos = ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun t ↦
        t.1.1 ^ 2 + t.1.2 ^ 2 = t.2.1 ^ 2 + t.2.2 ^ 2 ∧
          t.1.1 ≠ t.2.1 ∧ t.1.1 ≠ t.2.2 ∧ t.2.1 < t.1.1 := by
      ext t; simp [Qpos, Qoff, Q, and_assoc]
    have hpos_real : (Qpos.card : ℝ) ≤ 4 * cTriple * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2 := calc
      (Qpos.card : ℝ) ≤ 4 * ∑ B ∈ Finset.Icc 2 (Nat.sqrt Y),
          ∑ A ∈ (Finset.Icc 1 (B - 1)).filter (Nat.Coprime · B),
            ∑ G ∈ Finset.Icc 1 (Y / B),
              (Int.linearFormsPrimeCount 3 (riegerA A B) (riegerB A B G)
                ((Y / B : ℕ) : ℝ) : ℝ) := by
          rw [hQpos_eq]; exact_mod_cast card_pos_off_diag_le_four_mul_triple_sum Y
      _ ≤ 4 * (cTriple * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (triple_sum_rieger_le hY16) (by norm_num)
      _ = 4 * cTriple * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2 := by ring
    calc (Q.card : ℝ) ≤ 2 * (P.card : ℝ) ^ 2 + 2 * (Qpos.card : ℝ) := by exact_mod_cast hQ_nat
      _ ≤ 128 * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2 +
            2 * (4 * cTriple * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2) := by linarith
      _ = (128 + 8 * cTriple) * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2 := by ring
      _ ≤ max (16 ^ 4 : ℝ) (128 + 8 * cTriple) * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2 := by
          gcongr; exact le_max_right _ _

end PaperLib.NumberTheory.RomanoffSumset
