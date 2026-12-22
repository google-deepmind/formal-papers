module

public import PaperLib.NumberTheory.Jacobsthal.Basic
public import PaperLib.NumberTheory.Sieve.CombinatorialSieve

/-!
# Brun's Sieve Polynomial Upper Bound on the Jacobsthal Function

This module proves unconditionally under standard Lean axioms that the Jacobsthal function
$j(n)$ satisfies a polynomial upper bound in $\omega(n)$, the number of distinct prime divisors of
$n$, via the lower-bound square-root Brun combinatorial sieve.

## Main declarations

- `Nat.jacobsthalBrunPolyCoeff`, `Nat.jacobsthalBrunPolyCoeff_def`,
  `Nat.jacobsthalBrunPolyCoeff_pos`: explicit positive constant $K = 16 \cdot 8^{S_0}$ with
  $S_0 = 4 b_0(1, 2, 21) + 9$.
- `Nat.jacobsthalBrunPolyExp`, `Nat.jacobsthalBrunPolyExp_def`,
  `Nat.jacobsthalBrunPolyExp_pos`: explicit positive polynomial exponent $C = 2 S_0 + 1$.
- `Nat.jacobsthal_le_mul_cardDistinctFactors_pow`: for every $n \ge 1$ with $\omega(n) \ge 1$,
  $j(n) \le K\,\omega(n)^C$.
- `Nat.jacobsthal_le_mul_cardDistinctFactors_add_one_pow`: unconditional polynomial bound
  $j(n) \le K(\omega(n) + 1)^C$ for all $n \ge 1$.
- `Nat.jacobsthal_primorialProd_le_mul_pow`: $j(P_r) \le K r^C$ for all $r \ge 1$.
- `Nat.jacobsthal_primorial_le_mul_primeCounting_pow`: $j(M\#) \le K \pi(M)^C$ for all
  $M \ge 2$.

## References

* Vlad-Titus Spătaru, *Runs of Consecutive Integers Having the Same Number of Divisors*,
  arXiv:2301.04464 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

open scoped ArithmeticFunction.omega

namespace Nat

/-! ### Polynomial Constants from the Fundamental Lemma -/

/-- Explicit polynomial constant $K = 16 \cdot 8^{4 b_0(1, 2, 21) + 9}$ in Brun's upper bound
on `Nat.jacobsthal`. -/
noncomputable def jacobsthalBrunPolyCoeff : ℕ :=
  16 * 8 ^ (4 * brunBaseOrder 1 2 21 + 9)

/-- Definitional formula for `Nat.jacobsthalBrunPolyCoeff`. -/
theorem jacobsthalBrunPolyCoeff_def :
    jacobsthalBrunPolyCoeff = 16 * 8 ^ (4 * brunBaseOrder 1 2 21 + 9) :=
  rfl

/-- Positivity of `Nat.jacobsthalBrunPolyCoeff`. -/
theorem jacobsthalBrunPolyCoeff_pos : 0 < jacobsthalBrunPolyCoeff := by
  rw [jacobsthalBrunPolyCoeff_def]
  positivity

/-- Explicit polynomial exponent $C = 2(4 b_0(1, 2, 21) + 9) + 1$ in Brun's upper bound on
`Nat.jacobsthal`. -/
noncomputable def jacobsthalBrunPolyExp : ℕ :=
  2 * (4 * brunBaseOrder 1 2 21 + 9) + 1

/-- Definitional formula for `Nat.jacobsthalBrunPolyExp`. -/
theorem jacobsthalBrunPolyExp_def :
    jacobsthalBrunPolyExp = 2 * (4 * brunBaseOrder 1 2 21 + 9) + 1 :=
  rfl

/-- Positivity of `Nat.jacobsthalBrunPolyExp`. -/
theorem jacobsthalBrunPolyExp_pos : 0 < jacobsthalBrunPolyExp := by
  rw [jacobsthalBrunPolyExp_def]
  omega

/-! ### Uniform Lower-Bound Brun Ladder Estimate for Arbitrary Excluded Sets -/

private lemma brunLadderStep_subset_empty (B : Finset ℕ) (z : ℝ) (k : ℕ) :
    brunLadderStep B z k ⊆ brunLadderStep ∅ z k := by
  intro p hp
  rw [mem_brunLadderStep_iff, mem_siftingPrimes_iff] at hp
  exact mem_brunLadderStep_iff.mpr
    ⟨mem_siftingPrimes_iff.mpr ⟨hp.1.1, hp.1.2.1, Finset.notMem_empty p⟩, hp.2⟩

private lemma two_le_rpow_brunLadderLength {z : ℝ} (hz : 4 ≤ z) :
    2 ≤ z ^ ((2 : ℝ)⁻¹ ^ brunLadderLength z) := by
  have hz_pos : 0 < z := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  rw [brunLadderLength_apply, ite_eq_left hz]
  set u : ℝ := Real.log z / Real.log 2
  set K : ℕ := Nat.log 2 ⌊u⌋₊
  have hu2 : 2 ≤ u := (le_div_iff₀ hlog2).mpr (hlog4 ▸ Real.log_le_log (by norm_num) hz)
  have hfu2 : 2 ≤ ⌊u⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hu2)
  have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ K := by positivity
  have hlo : (2 : ℝ) ^ K ≤ u := by
    have hnat : 2 ^ K ≤ ⌊u⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have hcast : (2 : ℝ) ^ K ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hnat
    exact hcast.trans (Nat.floor_le (by linarith))
  refine (Real.log_le_log_iff two_pos (Real.rpow_pos_of_pos hz_pos _)).mp ?_
  rw [Real.log_rpow hz_pos]
  simpa [← mul_assoc, ← mul_pow] using
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hlog2).mp hlo) hpow_pos.le

private lemma sum_brunLadderStep_empty_inv_le {z : ℝ} {k : ℕ} (hz : 4 ≤ z)
    (hk : k < brunLadderLength z) :
    ∑ p ∈ brunLadderStep ∅ z k, (1 / (p : ℝ)) ≤ 1 + 42 / Real.log 2 := by
  have hz_pos : 0 < z := by linarith
  set w₁ : ℝ := z ^ ((2 : ℝ)⁻¹ ^ (k + 1))
  set w₂ : ℝ := z ^ ((2 : ℝ)⁻¹ ^ k)
  have hw1_ge2 : 2 ≤ w₁ := (two_le_rpow_brunLadderLength hz).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
  have hw1_le_w2 : w₁ ≤ w₂ := Real.rpow_le_rpow_of_exponent_le (by linarith)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k))
  have hw2_le_z : w₂ ≤ z := (Real.rpow_le_rpow_of_exponent_le (by linarith)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans_eq (Real.rpow_one z)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogw1 : Real.log 2 ≤ Real.log w₁ := Real.log_le_log two_pos hw1_ge2
  have hlogw1_pos : 0 < Real.log w₁ := hlog2.trans_le hlogw1
  have hlogw2 : Real.log w₂ = 2 * Real.log w₁ := by
    simp only [w₁, w₂, Real.log_rpow hz_pos, pow_succ]
    ring
  have hA2 : ∀ w : ℝ, 2 ≤ w → w ≤ z →
      |sievePrimeLogSum ∅ (fun d ↦ 1 / (d : ℝ)) w z - Real.log (z / w)| ≤ 21 := by
    intro w hw2 hwz
    simpa using abs_sievePrimeLogSum_inv_sub_log_le ∅ hw2 hwz
  have hlog_sum :
      ∑ p ∈ brunLadderStep ∅ z k, (1 / (p : ℝ)) * Real.log (p : ℝ) ≤ Real.log w₁ + 42 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · have hle : ∑ p ∈ brunLadderStep ∅ z 0, (1 / (p : ℝ)) * Real.log (p : ℝ) ≤
          sievePrimeLogSum ∅ (fun d ↦ 1 / (d : ℝ)) w₁ z := by
        rw [sievePrimeLogSum_eq_sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Finset.mem_filter.mpr
          ⟨(mem_brunLadderStep_iff.mp hp).1, (mem_brunLadderStep_iff.mp hp).2.1⟩) ?_
        intro p _ _
        exact mul_nonneg (by positivity) (Real.log_natCast_nonneg p)
      have hzw1 : Real.log (z / w₁) = Real.log w₁ := by
        have hw2z : w₂ = z := by simp [w₂]
        rw [Real.log_div hz_pos.ne' (by linarith), ← hw2z, hlogw2]
        ring
      have h1 := (abs_le.mp (hA2 w₁ hw1_ge2 (hw1_le_w2.trans hw2_le_z))).2
      rw [hzw1] at h1
      linarith
    · have hunion : (siftingPrimes ∅ z).filter (fun p : ℕ ↦ w₁ ≤ (p : ℝ)) =
          brunLadderStep ∅ z k ∪ (siftingPrimes ∅ z).filter (fun p : ℕ ↦ w₂ ≤ (p : ℝ)) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, mem_brunLadderStep_iff]
        exact ⟨fun ⟨hp, h1⟩ ↦ if h2 : (p : ℝ) < w₂ then Or.inl ⟨hp, h1, Or.inr h2⟩
          else Or.inr ⟨hp, not_lt.mp h2⟩,
          fun h ↦ h.elim (fun ⟨hp, h1, _⟩ ↦ ⟨hp, h1⟩) (fun ⟨hp, h2⟩ ↦ ⟨hp, hw1_le_w2.trans h2⟩)⟩
      have hdiff : ∑ p ∈ brunLadderStep ∅ z k, (1 / (p : ℝ)) * Real.log (p : ℝ) =
          sievePrimeLogSum ∅ (fun d ↦ 1 / (d : ℝ)) w₁ z -
            sievePrimeLogSum ∅ (fun d ↦ 1 / (d : ℝ)) w₂ z := by
        simp only [sievePrimeLogSum_eq_sum_filter]
        rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun p h1 h2 ↦ not_le.mpr
          (((mem_brunLadderStep_iff.mp h1).2.2).resolve_left hk0) (Finset.mem_filter.mp h2).2)]
        ring
      have h1 := (abs_le.mp (hA2 w₁ hw1_ge2 (hw1_le_w2.trans hw2_le_z))).2
      have h2 := (abs_le.mp (hA2 w₂ (hw1_ge2.trans hw1_le_w2) hw2_le_z)).1
      have hlog_eq : Real.log (z / w₁) - Real.log (z / w₂) = Real.log w₁ := by
        rw [Real.log_div hz_pos.ne' (by linarith), Real.log_div hz_pos.ne' (by linarith), hlogw2]
        ring
      linarith
  have hsum_mul : (∑ p ∈ brunLadderStep ∅ z k, (1 / (p : ℝ))) * Real.log w₁ ≤
      ∑ p ∈ brunLadderStep ∅ z k, (1 / (p : ℝ)) * Real.log (p : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith) (mem_brunLadderStep_iff.mp hp).2.1) (by positivity)
  refine (((le_div_iff₀ hlogw1_pos).mpr (hsum_mul.trans hlog_sum)).trans_eq ?_).trans
    (add_le_add_right (div_le_div_of_nonneg_left (by norm_num) hlog2 hlogw1) 1)
  rw [add_div, div_self hlogw1_pos.ne']

private lemma sum_brunLadderStep_inv_le (B : Finset ℕ) {z : ℝ} {k : ℕ} (hz : 4 ≤ z)
    (hk : k < brunLadderLength z) :
    ∑ p ∈ brunLadderStep B z k, (1 / (p : ℝ)) ≤ 1 + 42 / Real.log 2 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (brunLadderStep_subset_empty B z k)
    fun _ _ _ ↦ by positivity).trans (sum_brunLadderStep_empty_inv_le hz hk)

private lemma sum_brunTheta_brunLadderStep_inv_le (B : Finset ℕ) (z : ℝ) :
    ∑ k ∈ Finset.range (brunLadderLength z),
      Finset.brunTheta (fun (d : ℕ) ↦ 1 / (d : ℝ)) 2 (brunLadderStep B z k)
        (brunBaseOrder 1 2 21 + k) ≤ 1 / 8 := by
  by_cases hz : 4 ≤ z
  · set M : ℝ := 1 + 42 / Real.log 2
    set b₀ : ℕ := brunBaseOrder 1 2 21
    set N : ℕ := 2 * ⌈4 * M⌉₊
    have hexp_N : Real.exp (4 * M) ≤ (2 : ℝ) ^ N :=
      (Real.exp_le_exp.mpr (by
        simp only [N, Nat.cast_mul, Nat.cast_ofNat]
        linarith [Nat.le_ceil (4 * M)] : 4 * M ≤ (N : ℝ) * (1 / 2))).trans
        ((Real.exp_natCast_mul N (1 / 2)).trans_le
          (pow_le_pow_left₀ (Real.exp_nonneg _) exp_half_le_two N))
    have hterm : ∀ k ∈ Finset.range (brunLadderLength z),
        Finset.brunTheta (fun (d : ℕ) ↦ 1 / (d : ℝ)) 2 (brunLadderStep B z k) (b₀ + k) ≤
          (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k := by
      intro k hk
      set S := brunLadderStep B z k
      set n : ℕ := 2 * (b₀ + k) + 1
      have hBS_nn : 0 ≤ ∑ p ∈ S, (1 / (p : ℝ)) := Finset.sum_nonneg fun _ _ ↦ by positivity
      have hBS_le : ∑ p ∈ S, (1 / (p : ℝ)) ≤ M :=
        sum_brunLadderStep_inv_le B hz (Finset.mem_range.mp hk)
      have hpow_fac : (∑ p ∈ S, (1 / (p : ℝ))) ^ n / (n.factorial : ℝ) ≤
          (1 / 2 : ℝ) ^ n * Real.exp (2 * ∑ p ∈ S, (1 / (p : ℝ))) := by
        rw [show (∑ p ∈ S, (1 / (p : ℝ))) ^ n / (n.factorial : ℝ) =
            (1 / 2 : ℝ) ^ n * ((2 * ∑ p ∈ S, (1 / (p : ℝ))) ^ n / (n.factorial : ℝ)) by
              rw [mul_div_assoc', ← mul_pow]
              congr 2
              ring]
        exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) n)
          (by positivity)
      rw [Finset.brunTheta_apply]
      have hexp_le : Real.exp (4 * ∑ p ∈ S, (1 / (p : ℝ))) ≤ (2 : ℝ) ^ N :=
        (Real.exp_le_exp.mpr (by linarith)).trans hexp_N
      have hb0_eq : b₀ = ⌈4 * M⌉₊ + 2 := by
        rw [show b₀ = brunBaseOrder 1 2 21 from rfl, brunBaseOrder_apply]
        congr 1
        norm_num [M]
      have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (N + 4 + k) := pow_le_pow_of_le_one
        (by norm_num) (by norm_num) (by simp only [n, hb0_eq, N]; omega)
      have hmul_exp :
          Real.exp (2 * ∑ p ∈ S, 1 / (p : ℝ)) *
              ((1 / 2 : ℝ) ^ n * Real.exp (2 * ∑ p ∈ S, 1 / (p : ℝ))) =
            Real.exp (4 * ∑ p ∈ S, 1 / (p : ℝ)) * (1 / 2 : ℝ) ^ n := by
        calc
          Real.exp (2 * ∑ p ∈ S, 1 / (p : ℝ)) *
              ((1 / 2 : ℝ) ^ n * Real.exp (2 * ∑ p ∈ S, 1 / (p : ℝ)))
              = (Real.exp (2 * ∑ p ∈ S, 1 / (p : ℝ)) *
                  Real.exp (2 * ∑ p ∈ S, 1 / (p : ℝ))) * (1 / 2 : ℝ) ^ n := by ring
          _ = Real.exp (4 * ∑ p ∈ S, 1 / (p : ℝ)) * (1 / 2 : ℝ) ^ n := by
                rw [← Real.exp_add]
                congr 2
                ring
      refine (((mul_le_mul_of_nonneg_left hpow_fac (Real.exp_nonneg _)).trans_eq hmul_exp).trans
        (mul_le_mul hexp_le hpow_le (by positivity) (by positivity))).trans_eq ?_
      rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow]
      norm_num
    refine (Finset.sum_le_sum hterm).trans ?_
    have ht := Finset.sum_range_sub' (fun k ↦ 2 * (1 / 2 : ℝ) ^ k) (brunLadderLength z)
    simp_rw [show ∀ k, 2 * (1 / 2 : ℝ) ^ k - 2 * (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k from
      fun k ↦ by rw [pow_succ]; ring] at ht
    rw [← Finset.mul_sum, ht]
    linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ brunLadderLength z by positivity]
  · rw [brunLadderLength_apply, ite_eq_right hz]
    simp

private lemma half_mul_sieveEulerProd_le_sum_divisors_brunLadderWeight
    (B : Finset ℕ) (z : ℝ) :
    (1 / 2 : ℝ) * sieveEulerProd B (fun d ↦ 1 / (d : ℝ)) z ≤
      ∑ d ∈ (siftingPrimeProd B z).divisors,
        brunLadderWeight false B 1 2 21 z d * (1 / (d : ℝ)) := by
  set β : ℕ → ℝ := fun d ↦ 1 / (d : ℝ)
  set S : ℕ → Finset ℕ := brunLadderStep B z
  set b₀ : ℕ := brunBaseOrder 1 2 21
  set m : ℕ → ℕ := fun k ↦ b₀ + k
  set K : ℕ := brunLadderLength z
  set U : Finset ℕ := (Finset.range K).biUnion S
  set R : Finset ℕ := siftingPrimes B z \ U
  have hU_sub : U ⊆ siftingPrimes B z := fun _ hp ↦ by
    rcases Finset.mem_biUnion.mp hp with ⟨_, _, hpk⟩
    exact (mem_brunLadderStep_iff.mp hpk).1
  have hRU_disj : Disjoint R U := Finset.sdiff_disjoint
  have hRU_union : R ∪ U = siftingPrimes B z := Finset.sdiff_union_of_subset hU_sub
  have hA0 := satisfiesSieveAxiomA0_inv_cast B
  have hVU_nn : 0 ≤ ∏ p ∈ U, (1 - β p) := hA0.prod_one_sub_nonneg_of_subset hU_sub
  have hVR_nn : 0 ≤ ∏ p ∈ R, (1 - β p) := hA0.prod_one_sub_nonneg_of_subset Finset.sdiff_subset
  have hθ : ∑ k ∈ Finset.range K, Finset.brunTheta β 2 (S k) (m k) ≤ 1 / 8 :=
    sum_brunTheta_brunLadderStep_inv_le B z
  have hS_bounds : ∀ k < K,
      (∀ p ∈ S k, 0 ≤ β p ∧ β p ≤ 1 - 1 / (2 : ℝ)) ∧
        2 * ∑ p ∈ S k, β p ≤ ((2 * m k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hz4 : 4 ≤ z := by
      by_contra hz4
      rw [show K = brunLadderLength z from rfl, brunLadderLength_apply, ite_eq_right hz4] at hk
      omega
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · have hp_sift := (mem_brunLadderStep_iff.mp hp).1
      exact ⟨hA0.nonneg_of_mem_siftingPrimes hp_sift,
        hA0.le_one_sub_one_div_of_mem_siftingPrimes hp_sift⟩
    · have hsum_le : ∑ p ∈ S k, β p ≤ 1 + 42 / Real.log 2 :=
        sum_brunLadderStep_inv_le B hz4 hk
      have hM_le : 4 * (1 + 42 / Real.log 2) ≤ (b₀ : ℝ) := by
        rw [show b₀ = brunBaseOrder 1 2 21 from rfl, brunBaseOrder_apply]
        push_cast
        have hceil : 4 * (1 + 42 / Real.log 2) ≤ (⌈4 * (1 + 42 / Real.log 2)⌉₊ : ℝ) :=
          Nat.le_ceil _
        have heq : (2 + 2 : ℝ) * (1 + 2 * 21 / Real.log 2) = 4 * (1 + 42 / Real.log 2) := by ring
        linarith
      have hM_pos : 0 < 1 + 42 / Real.log 2 := by
        have : 0 < Real.log 2 := Real.log_pos one_lt_two
        positivity
      push_cast [m]
      linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlo : (1 / 2 : ℝ) * ∏ p ∈ U, (1 - β p) ≤
      Finset.brunPowersetSum β (brunInd S m false K) U :=
    (mul_le_mul_of_nonneg_right (by linarith) hVU_nn).trans
      (le_brunPowersetSum_brunInd_false one_lt_two (pairwiseDisjoint_brunLadderStep B z _)
        hS_bounds hθ)
  have hdiv_eq :
      ∑ d ∈ (siftingPrimeProd B z).divisors, brunLadderWeight false B 1 2 21 z d * β d =
        Finset.brunPowersetSum β (brunInd S m false K) (siftingPrimes B z) := by
    have hsum := sum_divisors_moebiusSieveWeight_mul_primeFactors
      (siftingPrimeProd_pos B z) (brunInd S m false K) β
    have hpf : (siftingPrimeProd B z).primeFactors = siftingPrimes B z := by
      rw [siftingPrimeProd_def]
      exact Nat.primeFactors_prod fun _ hp ↦ prime_of_mem_siftingPrimes hp
    rw [hpf] at hsum
    have hcast : ∀ A ∈ (siftingPrimes B z).powerset,
        β (∏ p ∈ A, p) = ∏ p ∈ A, β p := by
      intro A _
      simp only [β, Nat.cast_prod, one_div, Finset.prod_inv_distrib]
    calc
      ∑ d ∈ (siftingPrimeProd B z).divisors, brunLadderWeight false B 1 2 21 z d * β d
          = ∑ d ∈ (siftingPrimeProd B z).divisors,
              moebiusSieveWeight d * brunInd S m false K d.primeFactors * β d := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [brunLadderWeight_apply, brunWeight_apply]
      _ = ∑ A ∈ (siftingPrimes B z).powerset,
            (-1 : ℝ) ^ A.card * brunInd S m false K A * β (∏ p ∈ A, p) := hsum
      _ = Finset.brunPowersetSum β (brunInd S m false K) (siftingPrimes B z) := by
            rw [Finset.brunPowersetSum_def]
            refine Finset.sum_congr rfl fun A hA ↦ ?_
            rw [hcast A hA]
  have hsplit : Finset.brunPowersetSum β (brunInd S m false K) (siftingPrimes B z) =
      (∏ p ∈ R, (1 - β p)) * Finset.brunPowersetSum β (brunInd S m false K) U := by
    rw [← hRU_union, Finset.brunPowersetSum_split hRU_disj (g₁ := fun _ ↦ 1)
      (g₂ := brunInd S m false K) (fun A₁ h1 A₂ h2 ↦ by
        rw [one_mul, ← brunInd_inter_of_subset S m false K subset_rfl (A₁ ∪ A₂),
          Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (hRU_disj.mono_left h1), Finset.empty_union,
          Finset.inter_eq_left.mpr h2])]
    congr 1
    simp only [Finset.brunPowersetSum_def, mul_one]
    exact sum_powerset_neg_one_pow_mul_prod R β
  have hprod_eq : (∏ p ∈ R, (1 - β p)) * (∏ p ∈ U, (1 - β p)) = sieveEulerProd B β z := by
    rw [← Finset.prod_union hRU_disj, hRU_union, sieveEulerProd_eq_prod]
  rw [hdiv_eq, hsplit, ← hprod_eq]
  exact (by ring : (1 / 2 : ℝ) * ((∏ p ∈ R, (1 - β p)) * (∏ p ∈ U, (1 - β p))) =
      (∏ p ∈ R, (1 - β p)) * ((1 / 2 : ℝ) * (∏ p ∈ U, (1 - β p)))).trans_le
    (mul_le_mul_of_nonneg_left hlo hVR_nn)

/-! ### Interval Multiples and Euler Product Lower Bound -/

private lemma le_mul_iff_add_sub_div_le (m q d : ℕ) (hd : 1 ≤ d) :
    m ≤ q * d ↔ (m + d - 1) / d ≤ q := by
  constructor
  · intro hm
    have hlt : m + d - 1 < (q + 1) * d := by
      have : (q + 1) * d = q * d + d := by ring
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr hlt)
  · intro hdiv
    by_contra! hlt
    have hle : (q + 1) * d ≤ m + d - 1 := by
      have : (q + 1) * d = q * d + d := by ring
      omega
    have hq1 : q + 1 ≤ (m + d - 1) / d := (Nat.le_div_iff_mul_le hd).mpr hle
    omega

private lemma card_filter_dvd_add_eq (a L d : ℕ) (hd : 1 ≤ d) :
    ((Finset.range L).filter fun i ↦ d ∣ a + i).card =
      (a + L + d - 1) / d - (a + d - 1) / d := by
  set q₀ : ℕ := (a + d - 1) / d
  set q₁ : ℕ := (a + L + d - 1) / d
  have hq01 : q₀ ≤ q₁ := Nat.div_le_div_right (by omega)
  rw [← Nat.card_Ico q₀ q₁]
  refine Finset.card_bij (fun i _ ↦ (a + i) / d) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rcases hi with ⟨hiL, q, hq⟩
    rw [mul_comm] at hq
    have hdiv_eq : (a + i) / d = q := hq ▸ Nat.mul_div_cancel q hd
    rw [hdiv_eq, Finset.mem_Ico]
    have hlo : q₀ ≤ q := (le_mul_iff_add_sub_div_le a q d hd).mp (by omega)
    have hhi : q < q₁ := by
      by_contra! hge
      have hle : a + L ≤ q * d := (le_mul_iff_add_sub_div_le (a + L) q d hd).mpr hge
      omega
    exact ⟨hlo, hhi⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter] at hi₁ hi₂
    rcases hi₁.2 with ⟨q₁', hq₁'⟩
    rcases hi₂.2 with ⟨q₂', hq₂'⟩
    rw [mul_comm] at hq₁' hq₂'
    have hd1 : (a + i₁) / d = q₁' := hq₁' ▸ Nat.mul_div_cancel q₁' hd
    have hd2 : (a + i₂) / d = q₂' := hq₂' ▸ Nat.mul_div_cancel q₂' hd
    rw [hd1, hd2] at heq
    have : q₁' = q₂' := heq
    subst this
    omega
  · intro q hq
    rw [Finset.mem_Ico] at hq
    have hlo : a ≤ q * d := (le_mul_iff_add_sub_div_le a q d hd).mpr hq.1
    have hhi : q * d < a + L := by
      by_contra! hge
      have := (le_mul_iff_add_sub_div_le (a + L) q d hd).mp hge
      omega
    refine ⟨q * d - a,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        ⟨q, by rw [Nat.add_sub_of_le hlo, mul_comm]⟩⟩, ?_⟩
    rw [show a + (q * d - a) = q * d by omega, Nat.mul_div_cancel q hd]

private lemma abs_card_filter_dvd_add_sub_div_le_one (a L d : ℕ) (hd : 1 ≤ d) :
    |(((Finset.range L).filter fun i ↦ d ∣ a + i).card : ℝ) - (L : ℝ) / (d : ℝ)| ≤ 1 := by
  rw [card_filter_dvd_add_eq a L d hd]
  set q₀ : ℕ := (a + d - 1) / d
  set q₁ : ℕ := (a + L + d - 1) / d
  have hq01 : q₀ ≤ q₁ := Nat.div_le_div_right (by omega)
  have hq0_lo : a ≤ q₀ * d := (le_mul_iff_add_sub_div_le a q₀ d hd).mpr le_rfl
  have hq0_hi : q₀ * d < a + d := by
    have hmul : q₀ * d ≤ a + d - 1 := Nat.div_mul_le_self (a + d - 1) d
    omega
  have hq1_lo : a + L ≤ q₁ * d := (le_mul_iff_add_sub_div_le (a + L) q₁ d hd).mpr le_rfl
  have hq1_hi : q₁ * d < a + L + d := by
    have hmul : q₁ * d ≤ a + L + d - 1 := Nat.div_mul_le_self (a + L + d - 1) d
    omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hmul_lo : (L : ℝ) - (d : ℝ) < ((q₁ - q₀ : ℕ) : ℝ) * (d : ℝ) := by
    have hnat : L < (q₁ - q₀) * d + d := by
      rw [Nat.sub_mul]
      omega
    have hcast : (L : ℝ) < ((q₁ - q₀ : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast hnat
    linarith
  have hmul_hi : ((q₁ - q₀ : ℕ) : ℝ) * (d : ℝ) < (L : ℝ) + (d : ℝ) := by
    have hnat : (q₁ - q₀) * d < L + d := by
      rw [Nat.sub_mul]
      omega
    exact_mod_cast hnat
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hdiv : (L : ℝ) / (d : ℝ) - 1 < ((q₁ - q₀ : ℕ) : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]
      linarith
    linarith
  · have hdiv : ((q₁ - q₀ : ℕ) : ℝ) - 1 < (L : ℝ) / (d : ℝ) := by
      rw [lt_div_iff₀ hd_pos]
      linarith
    linarith

private lemma inv_succ_le_prod_one_sub_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (1 : ℝ) / ((S.card : ℝ) + 1) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  set t : ℕ := S.card
  let f := S.orderEmbOfFin rfl
  have hf_ge : ∀ j : Fin t, j.val + 2 ≤ f j := by
    rintro ⟨j, hj⟩
    induction j with
    | zero => exact (hS (f ⟨0, hj⟩) (S.orderEmbOfFin_mem rfl ⟨0, hj⟩)).two_le
    | succ j ih =>
      have hlt : f ⟨j, Nat.lt_of_succ_lt hj⟩ < f ⟨j + 1, hj⟩ :=
        f.strictMono (Nat.lt_succ_self j)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hj)) hlt)
  have htele : ∀ m : ℕ, ∏ j ∈ Finset.range m, ((j : ℝ) + 1) / ((j : ℝ) + 2) =
      (1 : ℝ) / ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring, div_mul_div_cancel₀ hm1]
  have hprod_eq : ∏ p ∈ S, (1 - 1 / (p : ℝ)) = ∏ j : Fin t, (1 - 1 / (f j : ℝ)) := by
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ S rfl, Finset.prod_map]
    rfl
  rw [← htele t, ← Fin.prod_univ_eq_prod_range, hprod_eq]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
  have hj2 : (j.val : ℝ) + 2 ≤ (f j : ℝ) := by exact_mod_cast hf_ge j
  have hj2_pos : (0 : ℝ) < (j.val : ℝ) + 2 := by positivity
  have hinv : 1 / (f j : ℝ) ≤ 1 / ((j.val : ℝ) + 2) := one_div_le_one_div_of_le hj2_pos hj2
  rw [show ((j.val : ℝ) + 1) / ((j.val : ℝ) + 2) = 1 - 1 / ((j.val : ℝ) + 2) by
    rw [show (j.val : ℝ) + 1 = ((j.val : ℝ) + 2) - 1 by ring, sub_div, div_self hj2_pos.ne']]
  linarith

/-! ### Squarefree Polynomial Bound and General Lift -/

private lemma coprime_of_sdiff_badQ {a i P Q : ℕ} (hiP : Nat.Coprime (a + i) P)
    (hiQ : ¬ (∃ p ∈ Q.primeFactors, p ∣ a + i)) (hQ : 1 ≤ Q) :
    Nat.Coprime (a + i) (P * Q) := by
  have hcopQ : Nat.Coprime (a + i) Q := by
    by_contra hnc
    set g := Nat.gcd (a + i) Q
    have hg0 : g ≠ 0 := fun h0 ↦ by have := Nat.eq_zero_of_gcd_eq_zero_right h0; omega
    have hp : g.minFac.Prime := Nat.minFac_prime (by change g ≠ 1 at hnc; omega)
    have hpg : g.minFac ∣ g := Nat.minFac_dvd g
    exact hiQ ⟨g.minFac,
      Nat.mem_primeFactors.mpr ⟨hp, hpg.trans (Nat.gcd_dvd_right (a + i) Q), by omega⟩,
      hpg.trans (Nat.gcd_dvd_left (a + i) Q)⟩
  exact hiP.mul_right hcopQ

private lemma card_coprime_siftingPrimeProd_ge {a L r : ℕ} (hr : 1 ≤ r)
    {B : Finset ℕ} {z : ℝ} (hz : z = 8 * (r : ℝ) ^ 2)
    (hcard_le : (siftingPrimes B z).card ≤ r) :
    (L : ℝ) / (2 * ((r : ℝ) + 1)) - ((8 * r ^ 2) ^ (4 * brunBaseOrder 1 2 21 + 9) : ℝ) ≤
      (((Finset.range L).filter fun i ↦ Nat.Coprime (a + i) (siftingPrimeProd B z)).card : ℝ) := by
  set S₀ : ℕ := 4 * brunBaseOrder 1 2 21 + 9
  set P : ℕ := siftingPrimeProd B z
  set w : ℕ → ℝ := brunLadderWeight false B 1 2 21 z
  have hP_pos : 0 < P := siftingPrimeProd_pos B z
  have hz4 : 4 ≤ z := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    rw [hz]
    nlinarith
  have hw_lower := isLowerMoebius_brunWeight_false (S := brunLadderStep B z)
    (fun k ↦ brunBaseOrder 1 2 21 + k) (K := brunLadderLength z)
    (pairwiseDisjoint_brunLadderStep B z _)
  have hsum_le_card :
      ∑ i ∈ Finset.range L, ∑ d ∈ (Nat.gcd (a + i) P).divisors, w d ≤
        (((Finset.range L).filter fun i ↦ Nat.Coprime (a + i) P).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [w, brunLadderWeight_apply, Nat.Coprime] using hw_lower (Nat.gcd (a + i) P)
  have hdiv_swap :
      ∑ i ∈ Finset.range L, ∑ d ∈ (Nat.gcd (a + i) P).divisors, w d =
        ∑ d ∈ P.divisors, w d * (((Finset.range L).filter fun i ↦ d ∣ a + i).card : ℝ) := by
    have hg : ∀ i, (Nat.gcd (a + i) P).divisors = P.divisors.filter (· ∣ a + i) := fun i ↦ by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨hda, hdP⟩, _⟩ ↦ ⟨⟨hdP, hP_pos.ne'⟩, hda⟩,
        fun ⟨⟨hdP, _⟩, hda⟩ ↦ ⟨⟨hda, hdP⟩, Nat.gcd_ne_zero_right hP_pos.ne'⟩⟩
    trans ∑ i ∈ Finset.range L, ∑ d ∈ P.divisors, if d ∣ a + i then w d else 0
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hg i, Finset.sum_filter]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  set rem : ℕ → ℝ := fun d ↦
    (((Finset.range L).filter fun i ↦ d ∣ a + i).card : ℝ) - (L : ℝ) / (d : ℝ)
  have hdecomp :
      ∑ d ∈ P.divisors, w d * (((Finset.range L).filter fun i ↦ d ∣ a + i).card : ℝ) =
        (L : ℝ) * (∑ d ∈ P.divisors, w d * (1 / (d : ℝ))) + ∑ d ∈ P.divisors, w d * rem d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp only [rem]
    ring
  have hmain_ge : (L : ℝ) / (2 * ((r : ℝ) + 1)) ≤
      (L : ℝ) * (∑ d ∈ P.divisors, w d * (1 / (d : ℝ))) := by
    have hV_ge : 1 / ((r : ℝ) + 1) ≤ sieveEulerProd B (fun d ↦ 1 / (d : ℝ)) z := by
      have hcard_r : ((siftingPrimes B z).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hcard_le
      have hinv_le : 1 / ((r : ℝ) + 1) ≤ 1 / (((siftingPrimes B z).card : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      rw [sieveEulerProd_eq_prod]
      exact hinv_le.trans (inv_succ_le_prod_one_sub_primes fun _ hp ↦ prime_of_mem_siftingPrimes hp)
    have hbrun := half_mul_sieveEulerProd_le_sum_divisors_brunLadderWeight B z
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have hchain : 1 / (2 * ((r : ℝ) + 1)) ≤ ∑ d ∈ P.divisors, w d * (1 / (d : ℝ)) := by
      calc
        1 / (2 * ((r : ℝ) + 1)) = (1 / 2 : ℝ) * (1 / ((r : ℝ) + 1)) := by
          have : (r : ℝ) + 1 ≠ 0 := by positivity
          field_simp
        _ ≤ (1 / 2 : ℝ) * sieveEulerProd B (fun d ↦ 1 / (d : ℝ)) z := by linarith
        _ ≤ ∑ d ∈ P.divisors, w d * (1 / (d : ℝ)) := hbrun
    exact (by ring : (L : ℝ) / (2 * ((r : ℝ) + 1)) = (L : ℝ) * (1 / (2 * ((r : ℝ) + 1)))).trans_le
      (mul_le_mul_of_nonneg_left hchain hL_nn)
  set D : ℕ := (8 * r ^ 2) ^ S₀
  have hD_eq : z ^ (S₀ : ℝ) = (D : ℝ) := by
    rw [Real.rpow_natCast, hz]
    push_cast [D]
    rfl
  have hsupp : IsSupportedOnSieveDivisors P (D : ℝ) w := by
    rw [← hD_eq]
    refine isSupportedOnSieveDivisors_brunLadderWeight false B (by linarith) ?_ le_rfl
    rw [fundamentalLemmaExponent_apply]
    push_cast [S₀]
    rfl
  have hrem_abs : |∑ d ∈ P.divisors, w d * rem d| ≤ (D : ℝ) := by
    rw [hsupp.sum_divisors_mul_eq rem]
    have hterm : ∀ d ∈ sieveDivisors P (D : ℝ), |w d * rem d| ≤ 1 := fun d hd ↦ by
      have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors (mem_sieveDivisors_iff.mp hd).1
      calc
        |w d * rem d| = |w d| * |rem d| := abs_mul _ _
        _ ≤ 1 * |rem d| :=
          mul_le_mul_of_nonneg_right (abs_brunLadderWeight_le_one false B 1 2 21 z d) (abs_nonneg _)
        _ ≤ 1 * 1 :=
          mul_le_mul_of_nonneg_left (abs_card_filter_dvd_add_sub_div_le_one a L d hd_pos)
            zero_le_one
        _ = 1 := one_mul 1
    have hsub_icc : sieveDivisors P (D : ℝ) ⊆ Finset.Icc 1 D := fun d hd ↦ by
      rw [mem_sieveDivisors_iff] at hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd.1, by exact_mod_cast hd.2⟩
    have hcard_D : (sieveDivisors P (D : ℝ)).card ≤ D :=
      (Finset.card_le_card hsub_icc).trans_eq (by simp)
    calc
      |∑ d ∈ sieveDivisors P (D : ℝ), w d * rem d|
          ≤ ∑ d ∈ sieveDivisors P (D : ℝ), |w d * rem d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ sieveDivisors P (D : ℝ), (1 : ℝ) := Finset.sum_le_sum hterm
      _ = ((sieveDivisors P (D : ℝ)).card : ℝ) := by simp
      _ ≤ (D : ℝ) := by exact_mod_cast hcard_D
  have hrem_ge : -(D : ℝ) ≤ ∑ d ∈ P.divisors, w d * rem d := (abs_le.mp hrem_abs).1
  dsimp only [D, S₀] at hrem_ge
  push_cast at hrem_ge
  linarith

private lemma jacobsthal_le_of_squarefree {n : ℕ} (hn_sf : Squarefree n) (hω : 1 ≤ ω n) :
    jacobsthal n ≤ jacobsthalBrunPolyCoeff * ω n ^ jacobsthalBrunPolyExp := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn_sf.ne_zero
  set r : ℕ := ω n
  set S₀ : ℕ := 4 * brunBaseOrder 1 2 21 + 9
  set z : ℝ := 8 * (r : ℝ) ^ 2
  set B : Finset ℕ := Nat.primesLE ⌊z⌋₊ \ n.primeFactors
  set P : ℕ := siftingPrimeProd B z
  set Q_set : Finset ℕ := n.primeFactors \ Nat.primesLE ⌊z⌋₊
  set Q : ℕ := ∏ p ∈ Q_set, p
  have hsift_eq : siftingPrimes B z = n.primeFactors ∩ Nat.primesLE ⌊z⌋₊ := by
    rw [siftingPrimes_eq_primesLE_sdiff]
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_inter, B]
    tauto
  have hPQ : P * Q = n := by
    have hdisj : Disjoint (siftingPrimes B z) Q_set := by
      rw [hsift_eq]
      exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        (Finset.mem_sdiff.mp hp2).2 (Finset.mem_inter.mp hp1).2
    have hunion : siftingPrimes B z ∪ Q_set = n.primeFactors := by
      rw [hsift_eq]
      ext p
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Q_set]
      tauto
    dsimp only [P, Q]
    rw [siftingPrimeProd_def, ← Finset.prod_union hdisj, hunion,
      Nat.prod_primeFactors_of_squarefree hn_sf]
  have hQ_pos : 1 ≤ Q := Finset.prod_pos fun p hp ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos
  have hQ_pf : Q.primeFactors = Q_set := Nat.primeFactors_prod fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  have hcard_sift : (siftingPrimes B z).card ≤ r := by
    rw [hsift_eq]
    dsimp only [r]
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
    exact Finset.card_le_card Finset.inter_subset_left
  have hcard_Q : Q.primeFactors.card ≤ r := by
    rw [hQ_pf]
    dsimp only [r]
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
    exact Finset.card_le_card Finset.sdiff_subset
  set L : ℕ := 8 * r * ((8 * r ^ 2) ^ S₀ + r + 1)
  have hjac_le_L : jacobsthal n ≤ L := by
    rw [jacobsthal_le_iff_forall_nat hn]
    intro a
    set goodP := (Finset.range L).filter fun i ↦ Nat.Coprime (a + i) P
    set badQ := Q.primeFactors.biUnion fun p ↦ (Finset.range L).filter fun i ↦ p ∣ a + i
    have hgood_ge : (L : ℝ) / (2 * ((r : ℝ) + 1)) - ((8 * r ^ 2) ^ S₀ : ℝ) ≤
        (goodP.card : ℝ) := by
      simpa [S₀] using card_coprime_siftingPrimeProd_ge (a := a) (L := L) hω
        (B := B) (z := z) rfl hcard_sift
    have hbad_le : (badQ.card : ℝ) ≤ (L : ℝ) / (8 * (r : ℝ)) + (r : ℝ) := by
      have hbad_nat : badQ.card ≤
          ∑ p ∈ Q.primeFactors, ((Finset.range L).filter fun i ↦ p ∣ a + i).card :=
        Finset.card_biUnion_le
      have hterm_le : ∀ p ∈ Q.primeFactors,
          (((Finset.range L).filter fun i ↦ p ∣ a + i).card : ℝ) ≤
            (L : ℝ) / (8 * (r : ℝ) ^ 2) + 1 := by
        intro p hp
        rw [hQ_pf] at hp
        rcases Finset.mem_sdiff.mp hp with ⟨hp_fac, hp_nle⟩
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_fac
        have hp_gt : ⌊z⌋₊ < p := lt_of_not_ge fun hle ↦
          hp_nle (Nat.mem_primesLE.mpr ⟨hle, hp_prime⟩)
        have hfl_eq : ⌊z⌋₊ = 8 * r ^ 2 := by
          rw [show z = ((8 * r ^ 2 : ℕ) : ℝ) by push_cast [z]; rfl, Nat.floor_natCast]
        have hp_ge : 8 * (r : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast (by omega : 8 * r ^ 2 ≤ p)
        have h1 := (abs_le.mp (abs_card_filter_dvd_add_sub_div_le_one a L p hp_prime.pos)).2
        have hr_pos : (0 : ℝ) < 8 * (r : ℝ) ^ 2 := by
          have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hω
          positivity
        have hdiv : (L : ℝ) / (p : ℝ) ≤ (L : ℝ) / (8 * (r : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg L) hr_pos hp_ge
        linarith
      have hsum_cast : (badQ.card : ℝ) ≤
          ∑ p ∈ Q.primeFactors, (((Finset.range L).filter fun i ↦ p ∣ a + i).card : ℝ) := by
        exact_mod_cast hbad_nat
      have hsum_le := hsum_cast.trans (Finset.sum_le_sum hterm_le)
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
      have hcard_real : (Q.primeFactors.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hcard_Q
      have hterm_nn : 0 ≤ (L : ℝ) / (8 * (r : ℝ) ^ 2) + 1 := by positivity
      have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      calc
        (badQ.card : ℝ) ≤ (Q.primeFactors.card : ℝ) * ((L : ℝ) / (8 * (r : ℝ) ^ 2) + 1) := hsum_le
        _ ≤ (r : ℝ) * ((L : ℝ) / (8 * (r : ℝ) ^ 2) + 1) :=
            mul_le_mul_of_nonneg_right hcard_real hterm_nn
        _ = (L : ℝ) / (8 * (r : ℝ)) + (r : ℝ) := by field_simp [hr_ne]
    have hdiff_real : 1 ≤ (goodP.card : ℝ) - (badQ.card : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hω
      have hden_pos : 0 < 2 * ((r : ℝ) + 1) := by positivity
      have hden_le : 2 * ((r : ℝ) + 1) ≤ 4 * (r : ℝ) := by linarith
      have hL_4r : (L : ℝ) / (4 * (r : ℝ)) ≤ (L : ℝ) / (2 * ((r : ℝ) + 1)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg L) hden_pos hden_le
      have hr_ne : (r : ℝ) ≠ 0 := by linarith
      have hL_diff : (L : ℝ) / (4 * (r : ℝ)) - (L : ℝ) / (8 * (r : ℝ)) =
          ((8 * r ^ 2) ^ S₀ : ℝ) + (r : ℝ) + 1 := by
        push_cast [L]
        field_simp [hr_ne]
        ring
      linarith
    have hlt_nat : badQ.card < goodP.card := by
      have : (badQ.card : ℝ) < (goodP.card : ℝ) := by linarith
      exact_mod_cast this
    have hpos_sdiff : 0 < (goodP \ badQ).card := by
      have hle := Finset.card_sdiff_add_card_inter goodP badQ
      have hinter : (goodP ∩ badQ).card ≤ badQ.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos_sdiff
    rw [Finset.mem_sdiff] at hi
    rcases hi with ⟨hi_good, hi_bad⟩
    simp only [Finset.mem_filter, Finset.mem_range, goodP] at hi_good
    refine ⟨i, hi_good.1, hPQ ▸ coprime_of_sdiff_badQ hi_good.2 (fun ⟨p, hp, hdvd⟩ ↦ ?_) hQ_pos⟩
    exact hi_bad (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hi_good.1, hdvd⟩⟩)
  refine hjac_le_L.trans ?_
  have hS0_pos : 1 ≤ S₀ := by dsimp only [S₀]; omega
  have hr_pow : r ≤ r ^ (2 * S₀) := Nat.le_self_pow (by omega) r
  have h8_pow : 2 ≤ 8 ^ S₀ := by
    calc
      2 ≤ 8 ^ 1 := by decide
      _ ≤ 8 ^ S₀ := Nat.pow_le_pow_right (by decide) hS0_pos
  have hr1_le : r + 1 ≤ 8 ^ S₀ * r ^ (2 * S₀) := by
    have h2r : r + 1 ≤ 2 * r := by omega
    calc
      r + 1 ≤ 2 * r := h2r
      _ ≤ 8 ^ S₀ * r ^ (2 * S₀) := Nat.mul_le_mul h8_pow hr_pow
  have hmain_pow : (8 * r ^ 2) ^ S₀ = 8 ^ S₀ * r ^ (2 * S₀) := by
    rw [mul_pow, ← pow_mul]
  rw [jacobsthalBrunPolyCoeff_def, jacobsthalBrunPolyExp_def]
  change 8 * r * ((8 * r ^ 2) ^ S₀ + r + 1) ≤ 16 * 8 ^ S₀ * r ^ (2 * S₀ + 1)
  calc
    8 * r * ((8 * r ^ 2) ^ S₀ + r + 1)
        = 8 * r * ((8 ^ S₀ * r ^ (2 * S₀)) + (r + 1)) := by rw [hmain_pow, add_assoc]
    _ ≤ 8 * r * (8 ^ S₀ * r ^ (2 * S₀) + 8 ^ S₀ * r ^ (2 * S₀)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hr1_le _)
    _ = 16 * 8 ^ S₀ * r ^ (2 * S₀ + 1) := by rw [pow_succ]; ring

/-- Brun's sieve polynomial upper bound on `Nat.jacobsthal`: for every $n \ge 1$ with
$\omega(n) \ge 1$, $j(n) \le K\,\omega(n)^C$ where $K = \mathrm{jacobsthalBrunPolyCoeff}$ and
$C = \mathrm{jacobsthalBrunPolyExp}$. -/
theorem jacobsthal_le_mul_cardDistinctFactors_pow {n : ℕ} (hn : 1 ≤ n) (hω : 1 ≤ ω n) :
    jacobsthal n ≤ jacobsthalBrunPolyCoeff * ω n ^ jacobsthalBrunPolyExp := by
  set m : ℕ := UniqueFactorizationMonoid.radical n
  have hm_sq : Squarefree m := UniqueFactorizationMonoid.squarefree_radical
  have hω_eq : ω m = ω n := by
    simp only [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, m,
      Nat.primeFactors_radical]
  rw [← jacobsthal_radical hn, ← hω_eq]
  exact jacobsthal_le_of_squarefree hm_sq (hω_eq.symm ▸ hω)

/-- Unconditional polynomial upper bound on `Nat.jacobsthal` valid for all $n \ge 1$:
$j(n) \le K(\omega(n) + 1)^C$ where $K = \mathrm{jacobsthalBrunPolyCoeff}$ and
$C = \mathrm{jacobsthalBrunPolyExp}$. -/
theorem jacobsthal_le_mul_cardDistinctFactors_add_one_pow {n : ℕ} (hn : 1 ≤ n) :
    jacobsthal n ≤ jacobsthalBrunPolyCoeff * (ω n + 1) ^ jacobsthalBrunPolyExp := by
  rcases Nat.eq_zero_or_pos (ω n) with h0 | hpos
  · have hn1 : n ≤ 1 := ArithmeticFunction.cardDistinctFactors_eq_zero.mp h0
    have : n = 1 := by omega
    subst this
    simpa [h0] using Nat.succ_le_of_lt jacobsthalBrunPolyCoeff_pos
  · refine (jacobsthal_le_mul_cardDistinctFactors_pow hn hpos).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)

/-- Polynomial upper bound along the zero-indexed primorials `Nat.primorialProd`:
$j(P_r) \le K r^C$ for all $r \ge 1$, with $K = \mathrm{jacobsthalBrunPolyCoeff}$ and
$C = \mathrm{jacobsthalBrunPolyExp}$. -/
theorem jacobsthal_primorialProd_le_mul_pow {r : ℕ} (hr : 1 ≤ r) :
    jacobsthal (primorialProd r) ≤ jacobsthalBrunPolyCoeff * r ^ jacobsthalBrunPolyExp := by
  have h := jacobsthal_le_mul_cardDistinctFactors_pow (primorialProd_pos r)
    (by simpa [cardDistinctFactors_primorialProd] using hr)
  simpa [cardDistinctFactors_primorialProd] using h

/-- Polynomial upper bound along `primorial`:
$j(M\#) \le K \pi(M)^C$ for all $M \ge 2$, with $K = \mathrm{jacobsthalBrunPolyCoeff}$ and
$C = \mathrm{jacobsthalBrunPolyExp}$. -/
theorem jacobsthal_primorial_le_mul_primeCounting_pow {M : ℕ} (hM : 2 ≤ M) :
    jacobsthal (_root_.primorial M) ≤
      jacobsthalBrunPolyCoeff * (Nat.primeCounting M) ^ jacobsthalBrunPolyExp := by
  have hω_eq : ω (_root_.primorial M) = Nat.primeCounting M := by
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, _root_.primeFactors_primorial,
      Nat.primesLE_card_eq_primeCounting]
  have hπ_pos : 1 ≤ Nat.primeCounting M := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_pos.mpr ⟨2, Nat.mem_primesLE.mpr ⟨hM, Nat.prime_two⟩⟩
  have h := jacobsthal_le_mul_cardDistinctFactors_pow (_root_.primorial_pos M)
    (hω_eq.symm ▸ hπ_pos)
  simpa [hω_eq] using h

end Nat
