module

public import PaperLib.Combinatorics.Polytope.NeighborlyBox.Basic

import Mathlib.Tactic.Positivity

/-!
# Limit and Pascal Conjectures and Benchmark Witnesses for Neighborly Boxes

Canonical open conjectures on $k$-neighborly box numbers $n_{\mathrm{box}}(k, d)$, unconditional
boundary evaluations and conditional asymptotic consequences of the Pascal conjecture, and concrete
positive and negative benchmark witnesses in dimensions $1$, $2$, and $3$:

1. **Canonical open conjectures**: `PaperLib.NeighborlyBox.NeighborlyLimitConjectureAt`,
   `PaperLib.NeighborlyBox.NeighborlyLimitConjecture`, and
   `PaperLib.NeighborlyBox.NeighborlyPascalConjecture` (`def`, `_def`, `@[grind =] _iff`, and
   `_iff_code` reformulations in terms of `PaperLib.NeighborlyBox.neighborlyCodeNumber`).
2. **Unconditional and conditional Pascal implications**: equality for $k \ge d \ge 1$
   (`neighborlyPascal_of_le`, `neighborlyPascal_self`), the conditional binomial-sum bound
   `neighborlyBoxNumber_le_sum_choose_of_pascal`, and the conditional asymptotic upper bound
   `limsup_neighborlyBoxNumber_div_pow_le_of_pascal` ($\limsup_{d \to \infty} n(k, d)/d^k \le
   1/k!$).
3. **Concrete benchmark witnesses**: the non-star $4$-box configuration
   `{*0*, 011, 010, 11*}` in $S^3$ / $\mathbb{R}^3$, disjoint unit cubes in $\mathbb{R}^1$ and
   $\mathbb{R}^3$, zero-distance pair `{0*1, *1*}` in $S^3$ / $\mathbb{R}^3$, and distance-$2$
   pairs in $S^2$ / $S^3$.

## Main definitions

- `PaperLib.NeighborlyBox.NeighborlyLimitConjectureAt`,
  `PaperLib.NeighborlyBox.NeighborlyLimitConjecture`,
  `PaperLib.NeighborlyBox.NeighborlyPascalConjecture`: canonical open conjectures on
  $n_{\mathrm{box}}(k, d)$.
- `PaperLib.NeighborlyBox.witnessWordFour`, `PaperLib.NeighborlyBox.witnessCodeFour`,
  `PaperLib.NeighborlyBox.disjointLeftBox1`, `PaperLib.NeighborlyBox.disjointRightBox1`,
  `PaperLib.NeighborlyBox.disjointLeftCube3`, `PaperLib.NeighborlyBox.disjointRightCube3`,
  `PaperLib.NeighborlyBox.zeroDistLeft3`, `PaperLib.NeighborlyBox.zeroDistRight3`,
  `PaperLib.NeighborlyBox.distTwoLeft3`, `PaperLib.NeighborlyBox.distTwoRight3`: concrete
  low-dimensional benchmark configurations.

## Main results

- `PaperLib.NeighborlyBox.neighborlyPascal_of_le`, `PaperLib.NeighborlyBox.neighborlyPascal_self`,
  `PaperLib.NeighborlyBox.neighborlyBoxNumber_le_sum_choose_of_pascal`,
  `PaperLib.NeighborlyBox.eventually_neighborlyBoxNumber_div_pow_le_of_pascal`,
  `PaperLib.NeighborlyBox.limsup_neighborlyBoxNumber_div_pow_le_of_pascal`: unconditional Pascal
  equalities and conditional binomial-sum and $1/k!$ asymptotic upper bounds.
- `PaperLib.NeighborlyBox.isKNeighborlyCode_witnessCodeFour`,
  `PaperLib.NeighborlyBox.isKNeighborlyBox_witnessBoxesFour`,
  `PaperLib.NeighborlyBox.four_le_neighborlyBoxNumber_one_three`: positive $4$-box witness in
  $\mathbb{R}^3$.
- `PaperLib.NeighborlyBox.not_isKNeighborlyBox_disjoint_pair`,
  `PaperLib.NeighborlyBox.not_isKNeighborlyBox_disjoint_cube3`,
  `PaperLib.NeighborlyBox.not_isKNeighborlyCode_zeroDistPair3`,
  `PaperLib.NeighborlyBox.not_isKNeighborlyBox_zeroDistPair3`,
  `PaperLib.NeighborlyBox.isKNeighborlyCode_distTwoPair3`,
  `PaperLib.NeighborlyBox.not_isKNeighborlyCode_one_distTwoPair3`,
  `PaperLib.NeighborlyBox.not_isKNeighborlyBox_zero_pair`,
  `PaperLib.NeighborlyBox.not_isKNeighborlyCode_one_opposite_pair`: separation witnesses.

## References

- N. Alon, *Neighborly families of boxes and bipartite coverings*, in *The Mathematics of Paul
  Erdős II*, Algorithms and Combinatorics, vol. 14, Springer, 1997, pp. 27–31.
- N. Alon, J. Grytczuk, A. P. Kisielewicz, and K. Przesławski, *New bounds on the maximum number
  of $k$-neighborly boxes in $\mathbb{R}^d$*, European J. Combin. 114 (2023), 103797.
- J. Matoušek, *Lectures on Discrete Geometry*, Springer, New York, 2002.
  DOI: 10.1007/978-1-4613-0039-7.
- R. P. Stanley, *Enumerative Combinatorics, Vol. 1*, 2nd ed., Cambridge University Press, 2011.
  DOI: 10.1017/cbo9781139058520.
* Jarosław Grytczuk, Andrzej P. Kisielewicz, Krzysztof Przesławski, *Neighborly boxes and
  bipartite coverings; constructions and conjectures*, arXiv:2402.02199 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Finset

namespace PaperLib.NeighborlyBox

/-! ### 1. Canonical Open Conjectures and Pascal Implications -/

section ConjecturesAndPascal

/-- Alon–Grytczuk–Kisielewicz–Przesławski limit conjecture at fixed `k`: `n(k, d) / d ^ k`
converges as `d → ∞`. -/
def NeighborlyLimitConjectureAt (k : ℕ) : Prop :=
  ∃ γ : ℝ,
    Filter.Tendsto (fun d : ℕ ↦ (neighborlyBoxNumber k d : ℝ) / (d : ℝ) ^ k)
      Filter.atTop (nhds γ)

/-- Definitional unfolding of `NeighborlyLimitConjectureAt`. -/
theorem neighborlyLimitConjectureAt_def (k : ℕ) :
    NeighborlyLimitConjectureAt k =
      (∃ γ : ℝ,
        Filter.Tendsto (fun d : ℕ ↦ (neighborlyBoxNumber k d : ℝ) / (d : ℝ) ^ k)
          Filter.atTop (nhds γ)) := by rfl

/-- Code-level reformulation of `NeighborlyLimitConjectureAt`. -/
theorem neighborlyLimitConjectureAt_iff_code (k : ℕ) :
    NeighborlyLimitConjectureAt k ↔
      ∃ γ : ℝ,
        Filter.Tendsto (fun d : ℕ ↦ (neighborlyCodeNumber k d : ℝ) / (d : ℝ) ^ k)
          Filter.atTop (nhds γ) := by
  simp only [neighborlyLimitConjectureAt_def, neighborlyBoxNumber_eq_neighborlyCodeNumber]

/-- Global Alon–Grytczuk–Kisielewicz–Przesławski limit conjecture (`k ≥ 1`). -/
def NeighborlyLimitConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → NeighborlyLimitConjectureAt k

/-- Definitional unfolding of `NeighborlyLimitConjecture`. -/
theorem neighborlyLimitConjecture_def :
    NeighborlyLimitConjecture = (∀ k : ℕ, 1 ≤ k → NeighborlyLimitConjectureAt k) := by rfl

/-- Logical characterization of `NeighborlyLimitConjecture`. -/
@[grind =]
theorem neighborlyLimitConjecture_iff :
    NeighborlyLimitConjecture ↔ ∀ k : ℕ, 1 ≤ k → NeighborlyLimitConjectureAt k := by rfl

/-- Code-level reformulation of `NeighborlyLimitConjecture`. -/
theorem neighborlyLimitConjecture_iff_code :
    NeighborlyLimitConjecture ↔
      ∀ k : ℕ, 1 ≤ k → ∃ γ : ℝ,
        Filter.Tendsto (fun d : ℕ ↦ (neighborlyCodeNumber k d : ℝ) / (d : ℝ) ^ k)
          Filter.atTop (nhds γ) := by
  simp only [neighborlyLimitConjecture_iff, neighborlyLimitConjectureAt_iff_code]

/-- Alon–Grytczuk–Kisielewicz–Przesławski Pascal-type recurrence conjecture:
`n(k, d) ≤ n(k - 1, d - 1) + n(k, d - 1)` for all `1 ≤ k ≤ d`. -/
def NeighborlyPascalConjecture : Prop :=
  ∀ k d : ℕ, 1 ≤ k → k ≤ d →
    neighborlyBoxNumber k d ≤
      neighborlyBoxNumber (k - 1) (d - 1) + neighborlyBoxNumber k (d - 1)

/-- Definitional unfolding of `NeighborlyPascalConjecture`. -/
theorem neighborlyPascalConjecture_def :
    NeighborlyPascalConjecture =
      (∀ k d : ℕ, 1 ≤ k → k ≤ d →
        neighborlyBoxNumber k d ≤
          neighborlyBoxNumber (k - 1) (d - 1) + neighborlyBoxNumber k (d - 1)) := by rfl

/-- Logical characterization of `NeighborlyPascalConjecture`. -/
@[grind =]
theorem neighborlyPascalConjecture_iff :
    NeighborlyPascalConjecture ↔
      ∀ k d : ℕ, 1 ≤ k → k ≤ d →
        neighborlyBoxNumber k d ≤
          neighborlyBoxNumber (k - 1) (d - 1) + neighborlyBoxNumber k (d - 1) := by rfl

/-- Code-level reformulation of `NeighborlyPascalConjecture`. -/
theorem neighborlyPascalConjecture_iff_code :
    NeighborlyPascalConjecture ↔
      ∀ k d : ℕ, 1 ≤ k → k ≤ d →
        neighborlyCodeNumber k d ≤
          neighborlyCodeNumber (k - 1) (d - 1) + neighborlyCodeNumber k (d - 1) := by
  simp only [neighborlyPascalConjecture_iff, neighborlyBoxNumber_eq_neighborlyCodeNumber]

/-- Unconditional saturation case `k ≥ d ≥ 1` of the Pascal recurrence, holding with equality
`2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1)`. -/
theorem neighborlyPascal_of_le {k d : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) :
    neighborlyBoxNumber k d =
      neighborlyBoxNumber (k - 1) (d - 1) + neighborlyBoxNumber k (d - 1) := by
  rw [neighborlyBoxNumber_eq_two_pow_of_le hdk,
    neighborlyBoxNumber_eq_two_pow_of_le (by omega : d - 1 ≤ k - 1),
    neighborlyBoxNumber_eq_two_pow_of_le (by omega : d - 1 ≤ k)]
  calc 2 ^ d = 2 ^ ((d - 1) + 1) := by rw [Nat.sub_add_cancel hd]
    _ = 2 ^ (d - 1) * 2 := by rw [pow_succ]
    _ = 2 ^ (d - 1) + 2 ^ (d - 1) := by ring

/-- Unconditional diagonal case `k = d` of the Pascal recurrence (`1 ≤ d`), holding with
equality. -/
theorem neighborlyPascal_self {d : ℕ} (hd : 1 ≤ d) :
    neighborlyBoxNumber d d =
      neighborlyBoxNumber (d - 1) (d - 1) + neighborlyBoxNumber d (d - 1) :=
  neighborlyPascal_of_le hd le_rfl

/-- Conditional binomial-sum bound under `NeighborlyPascalConjecture`. -/
theorem neighborlyBoxNumber_le_sum_choose_of_pascal (hP : NeighborlyPascalConjecture) (k d : ℕ) :
    neighborlyBoxNumber k d ≤ ∑ j ∈ Finset.range (k + 1), d.choose j := by
  induction d generalizing k with
  | zero =>
    rw [neighborlyBoxNumber_zero_right, Finset.sum_range_succ']
    simp
  | succ d ih =>
    by_cases hk : k = 0
    · subst hk; rw [neighborlyBoxNumber_zero]; simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      by_cases hkd : k ≤ d + 1
      · have hpas := hP k (d + 1) hk1 hkd
        simp only [Nat.add_sub_cancel] at hpas
        have hih₁ := ih (k - 1)
        have hih₂ := ih k
        rw [Nat.sub_add_cancel hk1] at hih₁
        have hsum :
            (∑ j ∈ Finset.range k, d.choose j) + ∑ j ∈ Finset.range (k + 1), d.choose j =
              ∑ j ∈ Finset.range (k + 1), (d + 1).choose j := by
          rw [Finset.sum_range_succ' (fun j ↦ d.choose j) k,
            Finset.sum_range_succ' (fun j ↦ (d + 1).choose j) k]
          simp only [Nat.choose_zero_right]
          rw [← add_assoc, ← Finset.sum_add_distrib]
          congr 1
        omega
      · have hd1k : d + 1 ≤ k := by omega
        rw [neighborlyBoxNumber_eq_two_pow_of_le hd1k, ← Nat.sum_range_choose (d + 1)]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hd1k 1))

/-- Conditional asymptotic `1 / k!` tail bound under `NeighborlyPascalConjecture`. -/
theorem eventually_neighborlyBoxNumber_div_pow_le_of_pascal (hP : NeighborlyPascalConjecture)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in Filter.atTop,
      (neighborlyBoxNumber k d : ℝ) / (d : ℝ) ^ k ≤ (Nat.factorial k : ℝ)⁻¹ + ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) / ε)
  refine Filter.eventually_atTop.mpr ⟨max 1 N, fun d hd ↦ ?_⟩
  have hd1 : 1 ≤ d := le_trans (le_max_left 1 N) hd
  have hdN : N ≤ d := le_trans (le_max_right 1 N) hd
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hdkpos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hdpos k
  have hbox : (neighborlyBoxNumber k d : ℝ) ≤
      (∑ j ∈ Finset.range k, (d.choose j : ℝ)) + (d.choose k : ℝ) := by
    have hnat := neighborlyBoxNumber_le_sum_choose_of_pascal hP k d
    rw [Finset.sum_range_succ] at hnat
    exact_mod_cast hnat
  have hlow_sum : ∑ j ∈ Finset.range k, (d.choose j : ℝ) ≤ (k : ℝ) * (d : ℝ) ^ (k - 1) := by
    calc ∑ j ∈ Finset.range k, (d.choose j : ℝ)
        ≤ ∑ _j ∈ Finset.range k, (d : ℝ) ^ (k - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjk : j ≤ k - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
          exact_mod_cast (Nat.choose_le_pow d j).trans (Nat.pow_le_pow_right hd1 hjk)
      _ = (k : ℝ) * (d : ℝ) ^ (k - 1) := by simp [Finset.sum_const, nsmul_eq_mul]
  have htop_term : (d.choose k : ℝ) / (d : ℝ) ^ k ≤ (Nat.factorial k : ℝ)⁻¹ := by
    have hfactpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [div_le_iff₀ hdkpos]
    have hnat : Nat.factorial k * d.choose k ≤ d ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow d k
    have hreal : (Nat.factorial k : ℝ) * (d.choose k : ℝ) ≤ (d : ℝ) ^ k := by exact_mod_cast hnat
    calc (d.choose k : ℝ)
        = (Nat.factorial k : ℝ)⁻¹ * ((Nat.factorial k : ℝ) * (d.choose k : ℝ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hfactpos.ne', one_mul]
      _ ≤ (Nat.factorial k : ℝ)⁻¹ * (d : ℝ) ^ k := by gcongr
  have hlow_div : (k : ℝ) * (d : ℝ) ^ (k - 1) / (d : ℝ) ^ k = (k : ℝ) / (d : ℝ) := by
    have hpow : (d : ℝ) ^ k = (d : ℝ) * (d : ℝ) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    rw [hpow, mul_div_mul_right _ _ (pow_pos hdpos _).ne']
  have hkeps : (k : ℝ) / (d : ℝ) ≤ ε := by
    rw [div_le_iff₀ hdpos]
    have h3 : (k : ℝ) / ε < (d : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hdN)
    exact le_of_lt ((div_lt_iff₀ hε).mp h3 |>.trans_eq (mul_comm _ _))
  calc (neighborlyBoxNumber k d : ℝ) / (d : ℝ) ^ k
      ≤ ((∑ j ∈ Finset.range k, (d.choose j : ℝ)) + (d.choose k : ℝ)) / (d : ℝ) ^ k := by gcongr
    _ = (∑ j ∈ Finset.range k, (d.choose j : ℝ)) / (d : ℝ) ^ k + (d.choose k : ℝ) / (d : ℝ) ^ k :=
        add_div _ _ _
    _ ≤ (k : ℝ) * (d : ℝ) ^ (k - 1) / (d : ℝ) ^ k + (Nat.factorial k : ℝ)⁻¹ := by gcongr
    _ = (k : ℝ) / (d : ℝ) + (Nat.factorial k : ℝ)⁻¹ := by rw [hlow_div]
    _ ≤ ε + (Nat.factorial k : ℝ)⁻¹ := by linarith
    _ = (Nat.factorial k : ℝ)⁻¹ + ε := add_comm _ _

/-- Conditional asymptotic `1 / k!` limit-superior bound under `NeighborlyPascalConjecture`. -/
theorem limsup_neighborlyBoxNumber_div_pow_le_of_pascal (hP : NeighborlyPascalConjecture)
    {k : ℕ} (hk : 1 ≤ k) :
    Filter.limsup (fun d : ℕ ↦ (neighborlyBoxNumber k d : ℝ) / (d : ℝ) ^ k) Filter.atTop ≤
      (Nat.factorial k : ℝ)⁻¹ := by
  let f : ℕ → ℝ := fun d ↦ (neighborlyBoxNumber k d : ℝ) / (d : ℝ) ^ k
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop f :=
    ⟨0, fun c hc ↦ by
      obtain ⟨d, hd⟩ := (Filter.eventually_map.mp hc).exists
      have h0 : 0 ≤ f d := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
      exact h0.trans hd⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact Filter.limsup_le_of_le hcob (eventually_neighborlyBoxNumber_div_pow_le_of_pascal hP hk hε)

end ConjecturesAndPascal

/-! ### 2. Concrete Nontrivial Positive and Negative Benchmark Witnesses -/

section BenchmarkWitnesses

private lemma ternaryDist_fin3 (u v : TernaryWord 3) :
    ternaryDist u v =
      (if u 0 ≠ v 0 ∧ u 0 ≠ .joker ∧ v 0 ≠ .joker then 1 else 0) +
      (if u 1 ≠ v 1 ∧ u 1 ≠ .joker ∧ v 1 ≠ .joker then 1 else 0) +
      (if u 2 ≠ v 2 ∧ u 2 ≠ .joker ∧ v 2 ≠ .joker then 1 else 0) := by
  rw [ternaryDist_eq_card_filter, Finset.card_filter, Fin.sum_univ_three, add_assoc]

private lemma ternaryDist_fin2 (u v : TernaryWord 2) :
    ternaryDist u v =
      (if u 0 ≠ v 0 ∧ u 0 ≠ .joker ∧ v 0 ≠ .joker then 1 else 0) +
      (if u 1 ≠ v 1 ∧ u 1 ≠ .joker ∧ v 1 ≠ .joker then 1 else 0) := by
  rw [ternaryDist_eq_card_filter, Finset.card_filter, Fin.sum_univ_two]

/-- Four-word `1`-neighborly family `{*0*, 011, 010, 11*}` indexed by `Fin 4`. -/
@[expose] def witnessWordFour : Fin 4 → TernaryWord 3
  | 0 => ![.joker, .zero, .joker]
  | 1 => ![.zero, .one, .one]
  | 2 => ![.zero, .one, .zero]
  | 3 => ![.one, .one, .joker]

/-- `witnessWordFour` is injective on `Fin 4`. -/
theorem witnessWordFour_injective : Function.Injective witnessWordFour := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> solve
    | rfl
    | (have h0 := congrFun hij 0; simp [witnessWordFour] at h0)
    | (have h1 := congrFun hij 1; simp [witnessWordFour] at h1)
    | (have h2 := congrFun hij 2; simp [witnessWordFour] at h2)

/-- Canonical `1`-neighborly code `{*0*, 011, 010, 11*}` of size `4` in `TernaryWord 3`. -/
def witnessCodeFour : Finset (TernaryWord 3) :=
  Finset.univ.map ⟨witnessWordFour, witnessWordFour_injective⟩

/-- The codewords `{*0*, 011, 010, 11*}` form a `1`-neighborly code in `TernaryWord 3`. -/
theorem isKNeighborlyCode_witnessCodeFour : IsKNeighborlyCode 1 witnessCodeFour := by
  rw [isKNeighborlyCode_iff]
  intro u hu v hv huv
  simp only [witnessCodeFour, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and] at hu hv
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨j, rfl⟩ := hv
  rw [ternaryDist_fin3]
  fin_cases i <;> fin_cases j <;> simp [witnessWordFour] at huv ⊢

/-- The canonical `1`-neighborly code `witnessCodeFour` has cardinality `4`. -/
theorem card_witnessCodeFour : #witnessCodeFour = 4 := by
  simp [witnessCodeFour]

/-- Realization of `witnessCodeFour` via `normalizedBoxEmb` yields four `1`-neighborly cuboids in
`ℝ³`. -/
theorem isKNeighborlyBox_witnessBoxesFour :
    IsKNeighborlyBox 1 (witnessCodeFour.map (normalizedBoxEmb 3)) :=
  isKNeighborlyBox_map_normalizedBox_iff.mpr isKNeighborlyCode_witnessCodeFour

/-- Lower bound witness `4 ≤ neighborlyBoxNumber 1 3` in `ℝ³`. -/
theorem four_le_neighborlyBoxNumber_one_three : 4 ≤ neighborlyBoxNumber 1 3 := by
  calc 4 = #witnessCodeFour := card_witnessCodeFour.symm
    _ = #(witnessCodeFour.map (normalizedBoxEmb 3)) := (Finset.card_map _).symm
    _ ≤ neighborlyBoxNumber 1 3 := isKNeighborlyBox_witnessBoxesFour.card_le_neighborlyBoxNumber

/-- Closed interval `[0, 1]` as a `ClosedCuboid 1` witness. -/
def disjointLeftBox1 : ClosedCuboid 1 where
  lower _ := 0
  upper _ := 1
  lower_lt_upper _ := by norm_num

/-- Closed interval `[2, 3]` as a `ClosedCuboid 1` witness disjoint from `disjointLeftBox1`. -/
def disjointRightBox1 : ClosedCuboid 1 where
  lower _ := 2
  upper _ := 3
  lower_lt_upper _ := by norm_num

/-- `disjointLeftBox1` and `disjointRightBox1` are distinct cuboids in `ℝ¹`. -/
theorem disjointLeftBox1_ne_disjointRightBox1 : disjointLeftBox1 ≠ disjointRightBox1 := by
  intro heq
  have h0 := congrFun (congrArg ClosedCuboid.lower heq) 0
  simp [disjointLeftBox1, disjointRightBox1] at h0

/-- Negative witness: `{[0, 1], [2, 3]}` in `ℝ¹` fails `IsKNeighborlyBox k` for every `k`. -/
theorem not_isKNeighborlyBox_disjoint_pair (k : ℕ) :
    ¬ IsKNeighborlyBox k (Finset.cons disjointLeftBox1 {disjointRightBox1}
      (Finset.notMem_singleton.mpr disjointLeftBox1_ne_disjointRightBox1)) := by
  intro h
  obtain ⟨⟨x, hxL, hxR⟩, _⟩ := (isKNeighborlyBox_cons disjointLeftBox1_ne_disjointRightBox1).mp h
  have hL := (ClosedCuboid.mem_toSet_iff.mp hxL) 0
  have hR := (ClosedCuboid.mem_toSet_iff.mp hxR) 0
  simp [disjointLeftBox1, disjointRightBox1] at hL hR
  linarith

/-- Unit cube `[0, 1]³` in `ℝ³`. -/
def disjointLeftCube3 : ClosedCuboid 3 where
  lower _ := 0
  upper _ := 1
  lower_lt_upper _ := by norm_num

/-- Unit cube `[2, 3]³` in `ℝ³`, disjoint from `disjointLeftCube3`. -/
def disjointRightCube3 : ClosedCuboid 3 where
  lower _ := 2
  upper _ := 3
  lower_lt_upper _ := by norm_num

/-- `disjointLeftCube3` and `disjointRightCube3` are distinct cuboids in `ℝ³`. -/
theorem disjointLeftCube3_ne_disjointRightCube3 : disjointLeftCube3 ≠ disjointRightCube3 := by
  intro heq
  have h0 := congrFun (congrArg ClosedCuboid.lower heq) 0
  simp [disjointLeftCube3, disjointRightCube3] at h0

/-- Negative witness in `ℝ³`: `{[0, 1]³, [2, 3]³}` fails `IsKNeighborlyBox k` for every `k`
(including `k = 3`). -/
theorem not_isKNeighborlyBox_disjoint_cube3 (k : ℕ) :
    ¬ IsKNeighborlyBox k (Finset.cons disjointLeftCube3 {disjointRightCube3}
      (Finset.notMem_singleton.mpr disjointLeftCube3_ne_disjointRightCube3)) := by
  intro h
  obtain ⟨⟨x, hxL, hxR⟩, _⟩ := (isKNeighborlyBox_cons disjointLeftCube3_ne_disjointRightCube3).mp h
  have hL := (ClosedCuboid.mem_toSet_iff.mp hxL) 0
  have hR := (ClosedCuboid.mem_toSet_iff.mp hxR) 0
  simp [disjointLeftCube3, disjointRightCube3] at hL hR
  linarith

/-- First word `0*1` of the zero-distance pair in `TernaryWord 3`. -/
def zeroDistLeft3 : TernaryWord 3 := ![.zero, .joker, .one]

/-- Second word `*1*` of the zero-distance pair in `TernaryWord 3`. -/
def zeroDistRight3 : TernaryWord 3 := ![.joker, .one, .joker]

/-- `0*1` and `*1*` are distinct ternary words in `TernaryWord 3`. -/
theorem zeroDistLeft3_ne_zeroDistRight3 : zeroDistLeft3 ≠ zeroDistRight3 := by
  intro heq
  have h0 := congrFun heq 0
  simp [zeroDistLeft3, zeroDistRight3] at h0

/-- The distinct words `0*1` and `*1*` have ternary distance `0`. -/
theorem ternaryDist_zeroDistPair3 : ternaryDist zeroDistLeft3 zeroDistRight3 = 0 := by
  rw [ternaryDist_fin3]
  simp [zeroDistLeft3, zeroDistRight3]

/-- Normalized boxes of `0*1` and `*1*` intersect in a `3`-dimensional cuboid. -/
theorem normalizedBox_zeroDistPair3_interDim :
    (normalizedBox zeroDistLeft3).interDim (normalizedBox zeroDistRight3) = 3 := by
  rw [normalizedBox_interDim, ternaryDist_zeroDistPair3]

/-- Negative witness in `S³`: `{0*1, *1*}` fails `IsKNeighborlyCode k` for every `k`. -/
theorem not_isKNeighborlyCode_zeroDistPair3 (k : ℕ) :
    ¬ IsKNeighborlyCode k ({zeroDistLeft3, zeroDistRight3} : Finset (TernaryWord 3)) := by
  intro h
  have h1 := (isKNeighborlyCode_pair zeroDistLeft3_ne_zeroDistRight3).mp h |>.1
  rw [ternaryDist_zeroDistPair3] at h1
  omega

/-- Negative witness in `ℝ³`: normalized boxes of `{0*1, *1*}` fail `IsKNeighborlyBox k` for every
`k`. -/
theorem not_isKNeighborlyBox_zeroDistPair3 (k : ℕ) :
    ¬ IsKNeighborlyBox k
      (({zeroDistLeft3, zeroDistRight3} : Finset (TernaryWord 3)).map (normalizedBoxEmb 3)) := by
  rw [isKNeighborlyBox_map_normalizedBox_iff]
  exact not_isKNeighborlyCode_zeroDistPair3 k

/-- First word `00*` of the distance-`2` pair in `TernaryWord 3`. -/
def distTwoLeft3 : TernaryWord 3 := ![.zero, .zero, .joker]

/-- Second word `11*` of the distance-`2` pair in `TernaryWord 3`. -/
def distTwoRight3 : TernaryWord 3 := ![.one, .one, .joker]

/-- `00*` and `11*` are distinct ternary words in `TernaryWord 3`. -/
theorem distTwoLeft3_ne_distTwoRight3 : distTwoLeft3 ≠ distTwoRight3 := by
  intro heq
  have h0 := congrFun heq 0
  simp [distTwoLeft3, distTwoRight3] at h0

/-- Words `00*` and `11*` have ternary distance `2`. -/
theorem ternaryDist_distTwoPair3 : ternaryDist distTwoLeft3 distTwoRight3 = 2 := by
  rw [ternaryDist_fin3]
  simp [distTwoLeft3, distTwoRight3]

/-- Normalized boxes of `00*` and `11*` intersect in a `1`-dimensional segment. -/
theorem normalizedBox_distTwoPair3_interDim :
    (normalizedBox distTwoLeft3).interDim (normalizedBox distTwoRight3) = 1 := by
  rw [normalizedBox_interDim, ternaryDist_distTwoPair3]

/-- Positive `2`-neighborly witness in `S³`: `{00*, 11*}` is `2`-neighborly. -/
theorem isKNeighborlyCode_distTwoPair3 :
    IsKNeighborlyCode 2 ({distTwoLeft3, distTwoRight3} : Finset (TernaryWord 3)) := by
  rw [isKNeighborlyCode_pair distTwoLeft3_ne_distTwoRight3, ternaryDist_distTwoPair3]
  omega

/-- Positive `2`-neighborly witness in `ℝ³`: normalized boxes of `{00*, 11*}` are
`2`-neighborly. -/
theorem isKNeighborlyBox_distTwoPair3 :
    IsKNeighborlyBox 2
      (({distTwoLeft3, distTwoRight3} : Finset (TernaryWord 3)).map (normalizedBoxEmb 3)) :=
  isKNeighborlyBox_map_normalizedBox_iff.mpr isKNeighborlyCode_distTwoPair3

/-- Negative witness in `S³`: `{00*, 11*}` fails `IsKNeighborlyCode 1`. -/
theorem not_isKNeighborlyCode_one_distTwoPair3 :
    ¬ IsKNeighborlyCode 1 ({distTwoLeft3, distTwoRight3} : Finset (TernaryWord 3)) := by
  rw [isKNeighborlyCode_pair distTwoLeft3_ne_distTwoRight3, ternaryDist_distTwoPair3]
  omega

/-- Negative witness in `ℝ³`: normalized boxes of `{00*, 11*}` fail `IsKNeighborlyBox 1`. -/
theorem not_isKNeighborlyBox_one_distTwoPair3 :
    ¬ IsKNeighborlyBox 1
      (({distTwoLeft3, distTwoRight3} : Finset (TernaryWord 3)).map (normalizedBoxEmb 3)) := by
  rw [isKNeighborlyBox_map_normalizedBox_iff]
  exact not_isKNeighborlyCode_one_distTwoPair3

/-- Negative witness: any pair of distinct closed cuboids fails `0`-neighborliness. -/
theorem not_isKNeighborlyBox_zero_pair {d : ℕ} {A B : ClosedCuboid d} (hAB : A ≠ B) :
    ¬ IsKNeighborlyBox 0 (Finset.cons A {B} (Finset.notMem_singleton.mpr hAB)) := by
  intro h
  obtain ⟨_, hlo, hhi⟩ := (isKNeighborlyBox_cons hAB).mp h
  omega

/-- Negative witness: `00` and `11` in `TernaryWord 2` fail `1`-neighborliness. -/
theorem not_isKNeighborlyCode_one_opposite_pair :
    ¬ IsKNeighborlyCode 1 ({(fun _ ↦ .zero), (fun _ ↦ .one)} : Finset (TernaryWord 2)) := by
  intro h
  have hne : (fun _ : Fin 2 ↦ TernarySymbol.zero) ≠ (fun _ : Fin 2 ↦ TernarySymbol.one) := by
    intro heq
    have h0 := congrFun heq 0
    cases h0
  have hdist := (isKNeighborlyCode_pair hne).mp h |>.2
  have h2 : ternaryDist (fun _ : Fin 2 ↦ TernarySymbol.zero)
      (fun _ : Fin 2 ↦ TernarySymbol.one) = 2 := by
    rw [ternaryDist_fin2]
    simp
  omega

/-- Negative witness: `{normalizedBox 00, normalizedBox 11}` in `ℝ²` fails `IsKNeighborlyBox 1`. -/
theorem not_isKNeighborlyBox_one_opposite_pair :
    ¬ IsKNeighborlyBox 1
      (({(fun _ ↦ .zero), (fun _ ↦ .one)} : Finset (TernaryWord 2)).map (normalizedBoxEmb 2)) := by
  rw [isKNeighborlyBox_map_normalizedBox_iff]
  exact not_isKNeighborlyCode_one_opposite_pair

/-- Global binary bound at `(k, d) = (1, 2)`: `neighborlyBoxNumber 1 2 ≤ 4`. -/
theorem neighborlyBoxNumber_one_two_le_four : neighborlyBoxNumber 1 2 ≤ 4 := by
  rw [neighborlyBoxNumber_eq_neighborlyCodeNumber]
  exact (neighborlyCodeNumber_le_two_pow 1 2).trans (by norm_num)

/-- Alon's lower bound at `(k, d) = (1, 2)`: `3 ≤ neighborlyBoxNumber 1 2`. -/
theorem three_le_neighborlyBoxNumber_one_two : 3 ≤ neighborlyBoxNumber 1 2 := by
  simpa using pow_le_neighborlyBoxNumber (k := 1) (d := 2) le_rfl

end BenchmarkWitnesses

end PaperLib.NeighborlyBox
