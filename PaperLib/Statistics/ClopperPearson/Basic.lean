module

public import TauCeti.Probability.Distributions.Binomial.Tail
import TauCeti.Probability.Distributions.Binomial.Cdf
import TauCeti.Probability.Distributions.Binomial.Complement
import TauCeti.Probability.Distributions.Binomial.StochasticOrder

/-!
# Clopper–Pearson Exact Binomial Confidence Bounds

Exact one-sided and two-sided Clopper–Pearson confidence bounds for the success probability
`p ∈ [0, 1]` of a binomial law `Bin(n, p)`, built directly on
`TauCeti.inverseRegularizedIncompleteBeta` and the exact binomial tail identities in
`TauCeti.Probability.Distributions.Binomial`.

For an observed count `k : ℕ` in `n : ℕ` trials and error level `α ∈ (0, 1)`:
- `Statistics.clopperPearsonUpper k n α` equals `I⁻¹_{1 - α}(k + 1, n - k)` for `k < n` and `1`
  for `n ≤ k`;
- `Statistics.clopperPearsonLower k n α` equals `I⁻¹_α(k, n - k + 1)` for `0 < k ≤ n`, `0` for
  `k = 0`, and `1` for `n < k`.

## Main declarations

- `Statistics.clopperPearsonUpper`, `Statistics.clopperPearsonLower`,
  `Statistics.clopperPearsonUpper_def`, `Statistics.clopperPearsonLower_def`,
  `Statistics.clopperPearsonUpper_of_ge`, `Statistics.clopperPearsonUpper_self`,
  `Statistics.clopperPearsonLower_zero`, `Statistics.clopperPearsonLower_of_gt`.
- `Statistics.clopperPearsonUpper_mem_Ioo`, `Statistics.clopperPearsonUpper_mem_Icc`,
  `Statistics.clopperPearsonLower_mem_Ioo`, `Statistics.clopperPearsonLower_mem_Icc`,
  `Statistics.clopperPearsonLower_eq_one_sub_upper`,
  `Statistics.clopperPearsonUpper_eq_one_sub_lower`.
- `Statistics.binomial_real_Iic_clopperPearsonUpper`,
  `Statistics.binomial_real_Ici_clopperPearsonLower`,
  `Statistics.clopperPearsonUpper_le_iff`, `Statistics.clopperPearsonUpper_lt_iff`,
  `Statistics.clopperPearsonLower_le_iff`, `Statistics.lt_clopperPearsonLower_iff`.
- `Statistics.clopperPearsonUpper_zero`, `Statistics.clopperPearsonLower_self`,
  `Statistics.clopperPearsonUpper_sub_one`, `Statistics.clopperPearsonLower_one`.
- `Statistics.clopperPearsonUpper_antitone_alpha`, `Statistics.clopperPearsonLower_monotone_alpha`,
  `Statistics.clopperPearsonUpper_monotone_k`, `Statistics.clopperPearsonLower_monotone_k`,
  `Statistics.clopperPearsonUpper_antitone_n`, `Statistics.clopperPearsonLower_antitone_n`,
  `Statistics.clopperPearsonLower_le_upper`.
- `Statistics.continuousOn_clopperPearsonUpper`, `Statistics.continuousOn_clopperPearsonLower`,
  `Statistics.tendsto_clopperPearsonUpper_zero`, `Statistics.tendsto_clopperPearsonUpper_one`,
  `Statistics.tendsto_clopperPearsonLower_zero`, `Statistics.tendsto_clopperPearsonLower_one`.
- `Statistics.clopperPearsonUpper_noncoverage_lt`, `Statistics.clopperPearsonUpper_coverage`,
  `Statistics.clopperPearsonLower_noncoverage_lt`, `Statistics.clopperPearsonLower_coverage`,
  `Statistics.clopperPearsonInterval_coverage_of_add`, `Statistics.clopperPearsonInterval_coverage`.
- `Statistics.clopperPearsonUpper_zero_two_quarter`,
  `Statistics.clopperPearsonLower_two_two_quarter`,
  `Statistics.clopperPearsonUpper_coverage_two_half_quarter`,
  `Statistics.clopperPearsonUpper_noncoverage_two_three_quarters_quarter`.

## References

* Morteza Kimiaei, Roya Khalili-Amirabadi, Mohsen Jalaeian-Farimani, *A particle swarm
  optimization with a reduced-subspace trust-region safeguard for contact-rich controller
  tuning*, arXiv:2610.20032 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ProbabilityTheory unitInterval

namespace Statistics

/-! ### Private incomplete-beta reflection helper -/

private lemma inverseRegularizedIncompleteBeta_symm {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu0 : 0 < u) (hu1 : u < 1) :
    TauCeti.inverseRegularizedIncompleteBeta a b u =
      1 - TauCeti.inverseRegularizedIncompleteBeta b a (1 - u) := by
  have hu'0 : 0 < 1 - u := sub_pos.mpr hu1
  have hu'1 : 1 - u < 1 := sub_lt_self 1 hu0
  have hy := TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo hb ha hu'0 hu'1
  have hval : TauCeti.regularizedIncompleteBeta a b
      (1 - TauCeti.inverseRegularizedIncompleteBeta b a (1 - u)) = u := by
    rw [TauCeti.regularizedIncompleteBeta_symm ha hb, sub_sub_cancel,
      TauCeti.regularizedIncompleteBeta_inverse hb ha hu'0 hu'1, sub_sub_cancel]
  have hinv := TauCeti.inverseRegularizedIncompleteBeta_regularizedIncompleteBeta ha hb
    (sub_pos.mpr hy.2) (sub_lt_self 1 hy.1)
  rw [hval] at hinv
  exact hinv

/-! ### Definitions and boundary evaluations -/

/-- The Clopper–Pearson upper confidence bound at error level `α` for `k` observed successes in
`n` binomial trials. It equals `I⁻¹_{1 - α}(k + 1, n - k)` for `k < n` and `1` for `n ≤ k`. -/
noncomputable def clopperPearsonUpper (k n : ℕ) (α : ℝ) : ℝ :=
  if k < n then
    TauCeti.inverseRegularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k) (1 - α)
  else 1

/-- The Clopper–Pearson lower confidence bound at error level `α` for `k` observed successes in
`n` binomial trials. It equals `I⁻¹_α(k, n - k + 1)` for `0 < k ≤ n`, `0` for `k = 0`, and `1`
for `n < k`. -/
noncomputable def clopperPearsonLower (k n : ℕ) (α : ℝ) : ℝ :=
  if 0 < k then
    if k ≤ n then TauCeti.inverseRegularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) α else 1
  else 0

/-- Definitional unfolding of `clopperPearsonUpper`. -/
theorem clopperPearsonUpper_def (k n : ℕ) (α : ℝ) :
    clopperPearsonUpper k n α =
      if k < n then
        TauCeti.inverseRegularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k) (1 - α)
      else 1 := rfl

/-- Definitional unfolding of `clopperPearsonLower`. -/
theorem clopperPearsonLower_def (k n : ℕ) (α : ℝ) :
    clopperPearsonLower k n α =
      if 0 < k then
        if k ≤ n then TauCeti.inverseRegularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) α else 1
      else 0 := rfl

/-- For `k < n`, the Clopper–Pearson upper bound is an inverse regularized incomplete beta
value. -/
theorem clopperPearsonUpper_of_lt {k n : ℕ} (h : k < n) (α : ℝ) :
    clopperPearsonUpper k n α =
      TauCeti.inverseRegularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k) (1 - α) :=
  ite_eq_left h

/-- For `n ≤ k`, the Clopper–Pearson upper bound equals `1`. -/
@[simp]
theorem clopperPearsonUpper_of_ge {k n : ℕ} (h : n ≤ k) (α : ℝ) :
    clopperPearsonUpper k n α = 1 := ite_eq_right (not_lt.mpr h)

/-- At `k = n` successes, the Clopper–Pearson upper bound equals `1`. -/
theorem clopperPearsonUpper_self (n : ℕ) (α : ℝ) : clopperPearsonUpper n n α = 1 :=
  clopperPearsonUpper_of_ge le_rfl α

/-- For `0 < k ≤ n`, the Clopper–Pearson lower bound is an inverse regularized incomplete beta
value. -/
theorem clopperPearsonLower_of_pos_of_le {k n : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) (α : ℝ) :
    clopperPearsonLower k n α =
      TauCeti.inverseRegularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) α := by
  rw [clopperPearsonLower, ite_eq_left hk0, ite_eq_left hkn]

/-- At `k = 0` successes, the Clopper–Pearson lower bound equals `0`. -/
@[simp]
theorem clopperPearsonLower_zero (n : ℕ) (α : ℝ) : clopperPearsonLower 0 n α = 0 := by
  rw [clopperPearsonLower, ite_eq_right (lt_irrefl 0)]

/-- For `n < k`, the Clopper–Pearson lower bound takes the boundary value `1`. -/
@[simp]
theorem clopperPearsonLower_of_gt {k n : ℕ} (h : n < k) (α : ℝ) :
    clopperPearsonLower k n α = 1 := by
  rw [clopperPearsonLower, ite_eq_left (Nat.lt_of_le_of_lt (Nat.zero_le n) h),
    ite_eq_right (not_le.mpr h)]

/-! ### Range, reflection symmetry, and binomial tail characterizations -/

/-- For `k < n` and `α ∈ (0, 1)`, the Clopper–Pearson upper bound lies in `(0, 1)`. -/
theorem clopperPearsonUpper_mem_Ioo {k n : ℕ} (hkn : k < n) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    clopperPearsonUpper k n α ∈ Ioo (0 : ℝ) 1 := by
  rw [clopperPearsonUpper_of_lt hkn]
  exact TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo (by positivity)
    (sub_pos.mpr (by exact_mod_cast hkn)) (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1)

/-- For all `k, n : ℕ` and `α ∈ (0, 1)`, the Clopper–Pearson upper bound lies in `[0, 1]`. -/
theorem clopperPearsonUpper_mem_Icc (k n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    clopperPearsonUpper k n α ∈ Icc (0 : ℝ) 1 := by
  by_cases hkn : k < n
  · exact Ioo_subset_Icc_self (clopperPearsonUpper_mem_Ioo hkn hα)
  · rw [clopperPearsonUpper_of_ge (not_lt.mp hkn)]
    exact ⟨zero_le_one, le_rfl⟩

/-- For `0 < k ≤ n` and `α ∈ (0, 1)`, the Clopper–Pearson lower bound lies in `(0, 1)`. -/
theorem clopperPearsonLower_mem_Ioo {k n : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    clopperPearsonLower k n α ∈ Ioo (0 : ℝ) 1 := by
  rw [clopperPearsonLower_of_pos_of_le hk0 hkn]
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  exact TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo (by exact_mod_cast hk0)
    (by linarith) hα.1 hα.2

/-- For all `k, n : ℕ` and `α ∈ (0, 1)`, the Clopper–Pearson lower bound lies in `[0, 1]`. -/
theorem clopperPearsonLower_mem_Icc (k n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    clopperPearsonLower k n α ∈ Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [clopperPearsonLower_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · rcases le_or_gt k n with hkn | hnk
    · exact Ioo_subset_Icc_self (clopperPearsonLower_mem_Ioo hk0 hkn hα)
    · rw [clopperPearsonLower_of_gt hnk]
      exact ⟨zero_le_one, le_rfl⟩

/-- **Reflection symmetry**: for `k ≤ n` and `α ∈ (0, 1)`, the lower Clopper–Pearson bound at
`k` successes is the complement of the upper Clopper–Pearson bound at `n - k` failures. -/
theorem clopperPearsonLower_eq_one_sub_upper {k n : ℕ} (hkn : k ≤ n) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    clopperPearsonLower k n α = 1 - clopperPearsonUpper (n - k) n α := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [clopperPearsonLower_zero, Nat.sub_zero, clopperPearsonUpper_self, sub_self]
  · have hlt : n - k < n := Nat.sub_lt (Nat.lt_of_lt_of_le hk0 hkn) hk0
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hkn
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    rw [clopperPearsonLower_of_pos_of_le hk0 hkn, clopperPearsonUpper_of_lt hlt, hcast,
      sub_sub_cancel]
    exact inverseRegularizedIncompleteBeta_symm (by exact_mod_cast hk0) (by linarith) hα.1 hα.2

/-- Dual reflection symmetry expressing the upper Clopper–Pearson bound via the lower bound at
complementary count `n - k`. -/
theorem clopperPearsonUpper_eq_one_sub_lower {k n : ℕ} (hkn : k ≤ n) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    clopperPearsonUpper k n α = 1 - clopperPearsonLower (n - k) n α := by
  have h := clopperPearsonLower_eq_one_sub_upper (Nat.sub_le n k) hα
  rw [Nat.sub_sub_self hkn] at h
  linarith

/-- For `k < n`, the binomial lower tail `P(X ≤ k)` under `Bin(n, p)` equals
`1 - I_p(k + 1, n - k)`. -/
private lemma binomial_real_Iic_eq_one_sub_regularizedIncompleteBeta {k n : ℕ} (hkn : k < n)
    (p : unitInterval) :
    Bin(n, p).real (Iic k) =
      1 - TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k) (p : ℝ) := by
  rw [TauCeti.Probability.binomial_real_Iic, ite_eq_right (not_le.mpr hkn),
    TauCeti.regularizedIncompleteBeta_symm (by positivity)
      (sub_pos.mpr (by exact_mod_cast hkn)) (p : ℝ),
    sub_sub_cancel]

/-- **Defining tail equation for the upper bound**: for `k < n` and `α ∈ (0, 1)`, evaluating the
binomial lower-tail probability `P(X ≤ k)` at `p = clopperPearsonUpper k n α` gives `α`. -/
theorem binomial_real_Iic_clopperPearsonUpper {k n : ℕ} (hkn : k < n) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    Bin(n, ⟨clopperPearsonUpper k n α, clopperPearsonUpper_mem_Icc k n hα⟩).real (Iic k) = α := by
  rw [binomial_real_Iic_eq_one_sub_regularizedIncompleteBeta hkn]
  dsimp only
  rw [clopperPearsonUpper_of_lt hkn,
    TauCeti.regularizedIncompleteBeta_inverse (by positivity)
      (sub_pos.mpr (by exact_mod_cast hkn)) (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1),
    sub_sub_cancel]

/-- **Defining tail equation for the lower bound**: for `0 < k ≤ n` and `α ∈ (0, 1)`, evaluating
the binomial upper-tail probability `P(X ≥ k)` at `p = clopperPearsonLower k n α` gives `α`. -/
theorem binomial_real_Ici_clopperPearsonLower {k n : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    Bin(n, ⟨clopperPearsonLower k n α, clopperPearsonLower_mem_Icc k n hα⟩).real (Ici k) = α := by
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  change Bin(n, _).real {j | k ≤ j} = α
  rw [TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta]
  dsimp only
  rw [clopperPearsonLower_of_pos_of_le hk0 hkn,
    TauCeti.regularizedIncompleteBeta_inverse (by exact_mod_cast hk0) (by linarith) hα.1 hα.2]

/-- Comparison `clopperPearsonUpper k n α ≤ p` is equivalent to `Bin(n, p).real (Iic k) ≤ α` for
`k < n`, `p : unitInterval`, and `α ∈ (0, 1)`. -/
theorem clopperPearsonUpper_le_iff {k n : ℕ} (hkn : k < n) (p : unitInterval) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    clopperPearsonUpper k n α ≤ (p : ℝ) ↔ Bin(n, p).real (Iic k) ≤ α := by
  rw [clopperPearsonUpper_of_lt hkn,
    TauCeti.inverseRegularizedIncompleteBeta_le_iff (by positivity)
      (sub_pos.mpr (by exact_mod_cast hkn)) (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1),
    binomial_real_Iic_eq_one_sub_regularizedIncompleteBeta hkn]
  constructor <;> intro h <;> linarith

/-- **Exact characterization of the upper non-coverage event**: for `k < n`, `p : unitInterval`,
and `α ∈ (0, 1)`, `clopperPearsonUpper k n α < p` holds if and only if the binomial lower-tail
mass `Bin(n, p).real (Iic k)` is strictly less than `α`. -/
theorem clopperPearsonUpper_lt_iff {k n : ℕ} (hkn : k < n) (p : unitInterval) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    clopperPearsonUpper k n α < (p : ℝ) ↔ Bin(n, p).real (Iic k) < α := by
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkn)
  have hmem : clopperPearsonUpper k n α ∈ Icc (0 : ℝ) 1 := clopperPearsonUpper_mem_Icc k n hα
  have hmono := TauCeti.strictMonoOn_regularizedIncompleteBeta ha hb
  rw [← hmono.lt_iff_lt hmem p.property, clopperPearsonUpper_of_lt hkn,
    TauCeti.regularizedIncompleteBeta_inverse ha hb (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1),
    binomial_real_Iic_eq_one_sub_regularizedIncompleteBeta hkn]
  constructor <;> intro h <;> linarith

/-- Comparison `clopperPearsonLower k n α ≤ p` is equivalent to `α ≤ Bin(n, p).real (Ici k)` for
`0 < k ≤ n`, `p : unitInterval`, and `α ∈ (0, 1)`. -/
theorem clopperPearsonLower_le_iff {k n : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) (p : unitInterval)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    clopperPearsonLower k n α ≤ (p : ℝ) ↔ α ≤ Bin(n, p).real (Ici k) := by
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  change clopperPearsonLower k n α ≤ (p : ℝ) ↔ α ≤ Bin(n, p).real {j | k ≤ j}
  rw [clopperPearsonLower_of_pos_of_le hk0 hkn,
    TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta,
    TauCeti.inverseRegularizedIncompleteBeta_le_iff (by exact_mod_cast hk0) (by linarith)
      hα.1 hα.2]

/-- **Exact characterization of the lower non-coverage event**: for `0 < k ≤ n`,
`p : unitInterval`, and `α ∈ (0, 1)`, `p < clopperPearsonLower k n α` holds if and only if the
binomial upper-tail mass `Bin(n, p).real (Ici k)` is strictly less than `α`. -/
theorem lt_clopperPearsonLower_iff {k n : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) (p : unitInterval)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    (p : ℝ) < clopperPearsonLower k n α ↔ Bin(n, p).real (Ici k) < α := by
  have ha : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hb : (0 : ℝ) < (n : ℝ) - k + 1 := by
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  have hmem : clopperPearsonLower k n α ∈ Icc (0 : ℝ) 1 := clopperPearsonLower_mem_Icc k n hα
  have hmono := TauCeti.strictMonoOn_regularizedIncompleteBeta ha hb
  change (p : ℝ) < clopperPearsonLower k n α ↔ Bin(n, p).real {j | k ≤ j} < α
  rw [← hmono.lt_iff_lt p.property hmem, clopperPearsonLower_of_pos_of_le hk0 hkn,
    TauCeti.regularizedIncompleteBeta_inverse ha hb hα.1 hα.2,
    TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta]

/-! ### Boundary closed forms -/

/-- **Zero-success closed form**: for `0 < n` and `α ∈ (0, 1)`, the Clopper–Pearson upper bound
at `k = 0` successes equals `1 - α ^ (n : ℝ)⁻¹`. -/
theorem clopperPearsonUpper_zero {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    clopperPearsonUpper 0 n α = 1 - α ^ ((n : ℝ)⁻¹) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow0 : 0 < α ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos hα.1 _
  have hpow1 : α ^ ((n : ℝ)⁻¹) < 1 := Real.rpow_lt_one hα.1.le hα.2 (inv_pos.mpr hnR)
  have hx0 : 0 < 1 - α ^ ((n : ℝ)⁻¹) := sub_pos.mpr hpow1
  have hx1 : 1 - α ^ ((n : ℝ)⁻¹) < 1 := sub_lt_self 1 hpow0
  have hval :
      TauCeti.regularizedIncompleteBeta 1 (n : ℝ) (1 - α ^ ((n : ℝ)⁻¹)) = 1 - α := by
    rw [TauCeti.regularizedIncompleteBeta_one_left hnR hx0.le hx1.le, sub_sub_cancel,
      ← Real.rpow_mul hα.1.le, inv_mul_cancel₀ hnR.ne', Real.rpow_one]
  rw [clopperPearsonUpper_of_lt hn, Nat.cast_zero, zero_add, sub_zero, ← hval,
    TauCeti.inverseRegularizedIncompleteBeta_regularizedIncompleteBeta one_pos hnR hx0 hx1]

/-- **All-success closed form**: for `0 < n` and `α ∈ (0, 1)`, the Clopper–Pearson lower bound
at `k = n` successes equals `α ^ (n : ℝ)⁻¹`. -/
theorem clopperPearsonLower_self {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    clopperPearsonLower n n α = α ^ ((n : ℝ)⁻¹) := by
  rw [clopperPearsonLower_eq_one_sub_upper le_rfl hα, Nat.sub_self,
    clopperPearsonUpper_zero hn hα, sub_sub_cancel]

/-- **Single-failure closed form**: for `0 < n` and `α ∈ (0, 1)`, the Clopper–Pearson upper bound
at `k = n - 1` successes equals `(1 - α) ^ (n : ℝ)⁻¹`. -/
theorem clopperPearsonUpper_sub_one {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    clopperPearsonUpper (n - 1) n α = (1 - α) ^ ((n : ℝ)⁻¹) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1α0 : 0 < 1 - α := sub_pos.mpr hα.2
  have hx0 : 0 < (1 - α) ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos h1α0 _
  have hx1 : (1 - α) ^ ((n : ℝ)⁻¹) < 1 :=
    Real.rpow_lt_one h1α0.le (sub_lt_self 1 hα.1) (inv_pos.mpr hnR)
  have hval : TauCeti.regularizedIncompleteBeta (n : ℝ) 1 ((1 - α) ^ ((n : ℝ)⁻¹)) = 1 - α := by
    rw [TauCeti.regularizedIncompleteBeta_one_right hnR hx0.le hx1.le, ← Real.rpow_mul h1α0.le,
      inv_mul_cancel₀ hnR.ne', Real.rpow_one]
  have hinv :=
    TauCeti.inverseRegularizedIncompleteBeta_regularizedIncompleteBeta hnR one_pos hx0 hx1
  rw [hval] at hinv
  rw [clopperPearsonUpper_of_lt (Nat.sub_lt hn Nat.one_pos), Nat.cast_sub hn, Nat.cast_one,
    sub_add_cancel, sub_sub_cancel]
  exact hinv

/-- **Single-success closed form**: for `0 < n` and `α ∈ (0, 1)`, the Clopper–Pearson lower bound
at `k = 1` success equals `1 - (1 - α) ^ (n : ℝ)⁻¹`. -/
theorem clopperPearsonLower_one {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    clopperPearsonLower 1 n α = 1 - (1 - α) ^ ((n : ℝ)⁻¹) := by
  rw [clopperPearsonLower_eq_one_sub_upper hn hα, clopperPearsonUpper_sub_one hn hα]

/-! ### Monotonicity and interval ordering -/

/-- Increasing the trial count decreases the lower tail `Bin(n, p).real (Iic k)`. -/
private lemma binomial_real_Iic_le_of_le_trials {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) (p : unitInterval)
    (k : ℕ) : Bin(n₂, p).real (Iic k) ≤ Bin(n₁, p).real (Iic k) := by
  have hcdf := TauCeti.Probability.cdf_map_cast_binomial_le_of_le_trials hle p (k : ℝ)
  rw [TauCeti.Probability.cdf_map_cast_binomial, TauCeti.Probability.cdf_map_cast_binomial,
    ite_eq_right (not_lt.mpr (Nat.cast_nonneg k)),
    ite_eq_right (not_lt.mpr (Nat.cast_nonneg k)), Nat.floor_natCast] at hcdf
  rw [TauCeti.Probability.binomial_real_Iic, TauCeti.Probability.binomial_real_Iic]
  simpa only [Nat.cast_le] using hcdf

/-- The Clopper–Pearson upper bound is antitone in the error level `α ∈ (0, 1)`. -/
theorem clopperPearsonUpper_antitone_alpha (k n : ℕ) :
    AntitoneOn (clopperPearsonUpper k n) (Ioo (0 : ℝ) 1) := by
  intro α₁ hα₁ α₂ hα₂ hle
  by_cases hkn : k < n
  · rw [clopperPearsonUpper_of_lt hkn, clopperPearsonUpper_of_lt hkn]
    exact (TauCeti.strictMonoOn_inverseRegularizedIncompleteBeta (by positivity)
      (sub_pos.mpr (by exact_mod_cast hkn))).monotoneOn
      ⟨sub_pos.mpr hα₂.2, sub_lt_self 1 hα₂.1⟩ ⟨sub_pos.mpr hα₁.2, sub_lt_self 1 hα₁.1⟩
      (sub_le_sub_left hle 1)
  · rw [clopperPearsonUpper_of_ge (not_lt.mp hkn), clopperPearsonUpper_of_ge (not_lt.mp hkn)]

/-- The Clopper–Pearson lower bound is monotone in the error level `α ∈ (0, 1)`. -/
theorem clopperPearsonLower_monotone_alpha (k n : ℕ) :
    MonotoneOn (clopperPearsonLower k n) (Ioo (0 : ℝ) 1) := by
  intro α₁ hα₁ α₂ hα₂ hle
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rcases le_or_gt k n with hkn | hnk
    · have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
      rw [clopperPearsonLower_of_pos_of_le hk0 hkn, clopperPearsonLower_of_pos_of_le hk0 hkn]
      exact (TauCeti.strictMonoOn_inverseRegularizedIncompleteBeta
        (by exact_mod_cast hk0) (by linarith)).monotoneOn hα₁ hα₂ hle
    · simp [clopperPearsonLower_of_gt hnk]

/-- For fixed sample size `n` and error level `α ∈ (0, 1)`, the Clopper–Pearson upper bound is
monotone in the observed count `k : ℕ`. -/
theorem clopperPearsonUpper_monotone_k (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Monotone (fun k ↦ clopperPearsonUpper k n α) := by
  intro k₁ k₂ hle
  dsimp only
  by_cases h₂ : k₂ < n
  · have h₁ : k₁ < n := lt_of_le_of_lt hle h₂
    let p₂ : unitInterval := ⟨clopperPearsonUpper k₂ n α, clopperPearsonUpper_mem_Icc k₂ n hα⟩
    have hsub : Bin(n, p₂).real (Iic k₁) ≤ α :=
      (measureReal_mono (Iic_subset_Iic.mpr hle)).trans_eq
        (binomial_real_Iic_clopperPearsonUpper h₂ hα)
    exact (clopperPearsonUpper_le_iff h₁ p₂ hα).mpr hsub
  · rw [clopperPearsonUpper_of_ge (not_lt.mp h₂)]
    exact (clopperPearsonUpper_mem_Icc k₁ n hα).2

/-- For fixed sample size `n` and error level `α ∈ (0, 1)`, the Clopper–Pearson lower bound is
monotone in the observed count `k : ℕ`. -/
theorem clopperPearsonLower_monotone_k (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Monotone (fun k ↦ clopperPearsonLower k n α) := by
  intro k₁ k₂ hle
  dsimp only
  rcases le_or_gt k₂ n with h₂ | h₂
  · have h₁ : k₁ ≤ n := hle.trans h₂
    rw [clopperPearsonLower_eq_one_sub_upper h₁ hα, clopperPearsonLower_eq_one_sub_upper h₂ hα]
    exact sub_le_sub_left (clopperPearsonUpper_monotone_k n hα (Nat.sub_le_sub_left hle n)) 1
  · rw [clopperPearsonLower_of_gt h₂]
    exact (clopperPearsonLower_mem_Icc k₁ n hα).2

/-- For fixed observed count `k` and error level `α ∈ (0, 1)`, the Clopper–Pearson upper bound is
antitone in the sample size `n : ℕ`. -/
theorem clopperPearsonUpper_antitone_n (k : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Antitone (fun n ↦ clopperPearsonUpper k n α) := by
  intro n₁ n₂ hle
  dsimp only
  by_cases h₁ : k < n₁
  · have h₂ : k < n₂ := lt_of_lt_of_le h₁ hle
    let p₁ : unitInterval := ⟨clopperPearsonUpper k n₁ α, clopperPearsonUpper_mem_Icc k n₁ hα⟩
    have htail : Bin(n₂, p₁).real (Iic k) ≤ α :=
      (binomial_real_Iic_le_of_le_trials hle p₁ k).trans_eq
        (binomial_real_Iic_clopperPearsonUpper h₁ hα)
    exact (clopperPearsonUpper_le_iff h₂ p₁ hα).mpr htail
  · rw [clopperPearsonUpper_of_ge (not_lt.mp h₁)]
    exact (clopperPearsonUpper_mem_Icc k n₂ hα).2

/-- For fixed observed count `k` and error level `α ∈ (0, 1)`, the Clopper–Pearson lower bound is
antitone in the sample size `n : ℕ`. -/
theorem clopperPearsonLower_antitone_n (k : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Antitone (fun n ↦ clopperPearsonLower k n α) := by
  intro n₁ n₂ hle
  dsimp only
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rcases le_or_gt k n₁ with h₁ | h₁
    · have h₂ : k ≤ n₂ := h₁.trans hle
      let p₁ : unitInterval := ⟨clopperPearsonLower k n₁ α, clopperPearsonLower_mem_Icc k n₁ hα⟩
      have hcompl (m : ℕ) :
          Bin(m, p₁).real (Ici k) = 1 - Bin(m, p₁).real (Iic (k - 1)) := by
        have hset : (Ici k : Set ℕ) = (Iic (k - 1))ᶜ := by
          ext j
          simp only [mem_Ici, mem_compl_iff, mem_Iic]
          omega
        rw [hset, measureReal_compl .of_discrete, probReal_univ]
      have htail : α ≤ Bin(n₂, p₁).real (Ici k) := by
        rw [← binomial_real_Ici_clopperPearsonLower hk0 h₁ hα, hcompl n₁, hcompl n₂]
        exact sub_le_sub_left (binomial_real_Iic_le_of_le_trials hle p₁ (k - 1)) 1
      exact (clopperPearsonLower_le_iff hk0 h₂ p₁ hα).mpr htail
    · rw [clopperPearsonLower_of_gt h₁]
      exact (clopperPearsonLower_mem_Icc k n₂ hα).2

/-- **Interval ordering**: whenever `α₁, α₂ ∈ (0, 1)` satisfy `α₁ + α₂ ≤ 1`, the Clopper–Pearson
lower bound at level `α₁` is at most the upper bound at level `α₂`, for every `k, n : ℕ`. -/
theorem clopperPearsonLower_le_upper (k n : ℕ) {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Ioo (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Ioo (0 : ℝ) 1) (hsum : α₁ + α₂ ≤ 1) :
    clopperPearsonLower k n α₁ ≤ clopperPearsonUpper k n α₂ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [clopperPearsonLower_zero]
    exact (clopperPearsonUpper_mem_Icc 0 n hα₂).1
  · rcases le_or_gt n k with hnk | hkn
    · rw [clopperPearsonUpper_of_ge hnk]
      exact (clopperPearsonLower_mem_Icc k n hα₁).2
    · let pU : unitInterval := ⟨clopperPearsonUpper k n α₂, clopperPearsonUpper_mem_Icc k n hα₂⟩
      have hunion : (Iic k : Set ℕ) ∪ Ici k = univ := by
        ext j
        simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]
        exact le_total j k
      have hcov : (1 : ℝ) ≤ Bin(n, pU).real (Iic k) + Bin(n, pU).real (Ici k) := by
        rw [← probReal_univ (μ := Bin(n, pU)), ← hunion]
        exact measureReal_union_le (Iic k) (Ici k)
      have hIic : Bin(n, pU).real (Iic k) = α₂ := binomial_real_Iic_clopperPearsonUpper hkn hα₂
      exact (clopperPearsonLower_le_iff hk0 hkn.le pU hα₁).mpr (by linarith)

/-! ### Continuity and boundary limits in the error level -/

/-- The Clopper–Pearson upper bound is continuous in `α` on `(0, 1)`. -/
theorem continuousOn_clopperPearsonUpper (k n : ℕ) :
    ContinuousOn (clopperPearsonUpper k n) (Ioo (0 : ℝ) 1) := by
  by_cases hkn : k < n
  · have hmaps : MapsTo (fun α : ℝ ↦ 1 - α) (Ioo 0 1) (Ioo 0 1) :=
      fun _ hα ↦ ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
    exact ((TauCeti.continuousOn_inverseRegularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k)).comp
      (continuous_const.sub continuous_id).continuousOn hmaps).congr
      fun α _ ↦ clopperPearsonUpper_of_lt hkn α
  · exact continuousOn_const.congr fun α _ ↦ clopperPearsonUpper_of_ge (not_lt.mp hkn) α

/-- The Clopper–Pearson lower bound is continuous in `α` on `(0, 1)`. -/
theorem continuousOn_clopperPearsonLower (k n : ℕ) :
    ContinuousOn (clopperPearsonLower k n) (Ioo (0 : ℝ) 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact continuousOn_const.congr fun α _ ↦ clopperPearsonLower_zero n α
  · rcases le_or_gt k n with hkn | hnk
    · exact (TauCeti.continuousOn_inverseRegularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1)).congr
        fun α _ ↦ clopperPearsonLower_of_pos_of_le hk0 hkn α
    · exact continuousOn_const.congr fun α _ ↦ clopperPearsonLower_of_gt hnk α

/-- For `k < n`, the Clopper–Pearson upper bound tends to `1` as `α → 0⁺`. -/
theorem tendsto_clopperPearsonUpper_zero {k n : ℕ} (hkn : k < n) :
    Tendsto (clopperPearsonUpper k n) (𝓝[>] 0) (𝓝 1) := by
  have hsub : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[>] 0) (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa only [sub_zero] using h0
    · filter_upwards [self_mem_nhdsWithin] with α hα; exact sub_lt_self 1 hα
  exact ((TauCeti.tendsto_inverseRegularizedIncompleteBeta_one (a := (k : ℝ) + 1)
    (b := (n : ℝ) - k) (by positivity) (sub_pos.mpr (by exact_mod_cast hkn))).comp hsub).congr
    fun α ↦ (clopperPearsonUpper_of_lt hkn α).symm

/-- For `k < n`, the Clopper–Pearson upper bound tends to `0` as `α → 1⁻`. -/
theorem tendsto_clopperPearsonUpper_one {k n : ℕ} (hkn : k < n) :
    Tendsto (clopperPearsonUpper k n) (𝓝[<] 1) (𝓝 0) := by
  have hsub : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[<] 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa only [sub_self] using h1
    · filter_upwards [self_mem_nhdsWithin] with α hα; exact sub_pos.mpr hα
  exact ((TauCeti.tendsto_inverseRegularizedIncompleteBeta_zero
    ((k : ℝ) + 1) ((n : ℝ) - k)).comp hsub).congr
    fun α ↦ (clopperPearsonUpper_of_lt hkn α).symm

/-- For `0 < k ≤ n`, the Clopper–Pearson lower bound tends to `0` as `α → 0⁺`. -/
theorem tendsto_clopperPearsonLower_zero {k n : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) :
    Tendsto (clopperPearsonLower k n) (𝓝[>] 0) (𝓝 0) :=
  (TauCeti.tendsto_inverseRegularizedIncompleteBeta_zero (k : ℝ) ((n : ℝ) - k + 1)).congr
    fun α ↦ (clopperPearsonLower_of_pos_of_le hk0 hkn α).symm

/-- For `0 < k ≤ n`, the Clopper–Pearson lower bound tends to `1` as `α → 1⁻`. -/
theorem tendsto_clopperPearsonLower_one {k n : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) :
    Tendsto (clopperPearsonLower k n) (𝓝[<] 1) (𝓝 1) := by
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  exact (TauCeti.tendsto_inverseRegularizedIncompleteBeta_one (a := (k : ℝ))
    (b := (n : ℝ) - k + 1) (by exact_mod_cast hk0) (by linarith)).congr
    fun α ↦ (clopperPearsonLower_of_pos_of_le hk0 hkn α).symm

/-! ### Exact finite-sample binomial coverage theorems -/

/-- **Strict upper non-coverage bound**: for all `n : ℕ`, `p : unitInterval`, and `α ∈ (0, 1)`,
the binomial probability that `clopperPearsonUpper k n α < p` is strictly less than `α`. -/
theorem clopperPearsonUpper_noncoverage_lt (n : ℕ) (p : unitInterval) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    Bin(n, p).real {k : ℕ | clopperPearsonUpper k n α < (p : ℝ)} < α := by
  classical
  let E : Set ℕ := {k : ℕ | clopperPearsonUpper k n α < (p : ℝ)}
  have hsub_lt : ∀ k ∈ E, k < n := fun k hk ↦ by
    by_contra hge
    exact not_lt.mpr p.property.2 (clopperPearsonUpper_of_ge (not_lt.mp hge) α ▸ hk)
  let S : Finset ℕ := (Finset.range n).filter (fun k ↦ clopperPearsonUpper k n α < (p : ℝ))
  have hES : E = (S : Set ℕ) := by
    ext k
    simp only [E, S, mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hk ↦ ⟨hsub_lt k hk, hk⟩, fun hk ↦ hk.2⟩
  rcases S.eq_empty_or_nonempty with hS | hS
  · have hE : E = ∅ := by rw [hES, hS, Finset.coe_empty]
    change Bin(n, p).real E < α
    rw [hE, measureReal_empty]
    exact hα.1
  · let k₀ : ℕ := S.max' hS
    have hk₀_mem : k₀ ∈ S := Finset.max'_mem S hS
    have hk₀_lt : k₀ < n := Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1
    have hk₀_E : clopperPearsonUpper k₀ n α < (p : ℝ) := (Finset.mem_filter.mp hk₀_mem).2
    have hE_sub : E ⊆ Iic k₀ := fun k hk ↦ Finset.le_max' S k (Finset.mem_coe.mp (hES ▸ hk))
    calc
      Bin(n, p).real E ≤ Bin(n, p).real (Iic k₀) := measureReal_mono hE_sub
      _ < α := (clopperPearsonUpper_lt_iff hk₀_lt p hα).mp hk₀_E

/-- **One-sided Clopper–Pearson upper coverage**: for all `n : ℕ`, `p : unitInterval`, and
`α ∈ (0, 1)`, the exact binomial probability that `p ≤ clopperPearsonUpper k n α` is at least
`1 - α`. -/
theorem clopperPearsonUpper_coverage (n : ℕ) (p : unitInterval) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    1 - α ≤ Bin(n, p).real {k : ℕ | (p : ℝ) ≤ clopperPearsonUpper k n α} := by
  have hcompl : {k : ℕ | (p : ℝ) ≤ clopperPearsonUpper k n α} =
      {k : ℕ | clopperPearsonUpper k n α < (p : ℝ)}ᶜ := by
    ext k; simp only [mem_ofPred_eq, mem_compl_iff, not_lt]
  rw [hcompl, measureReal_compl .of_discrete, probReal_univ]
  linarith [clopperPearsonUpper_noncoverage_lt n p hα]

/-- **Strict lower non-coverage bound**: for all `n : ℕ`, `p : unitInterval`, and `α ∈ (0, 1)`,
the binomial probability that `p < clopperPearsonLower k n α` is strictly less than `α`. -/
theorem clopperPearsonLower_noncoverage_lt (n : ℕ) (p : unitInterval) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    Bin(n, p).real {k : ℕ | (p : ℝ) < clopperPearsonLower k n α} < α := by
  let q : unitInterval := unitInterval.symm p
  have hae : {k : ℕ | (p : ℝ) < clopperPearsonLower k n α} =ᵐ[Bin(n, p)]
      (fun k ↦ n - k) ⁻¹' {j : ℕ | clopperPearsonUpper j n α < (q : ℝ)} := by
    filter_upwards [ae_le_of_hasLaw_binomial (P := Bin(n, p)) HasLaw.id] with k hk
    have hk' : k ≤ n := hk
    simp only [mem_ofPred_eq, mem_preimage, q, unitInterval.coe_symm_eq]
    rw [clopperPearsonLower_eq_one_sub_upper hk' hα]
    constructor <;> intro h <;> linarith
  rw [measureReal_congr hae, ← map_measureReal_apply .of_discrete .of_discrete,
    TauCeti.Probability.map_sub_binomial]
  exact clopperPearsonUpper_noncoverage_lt n q hα

/-- **One-sided Clopper–Pearson lower coverage**: for all `n : ℕ`, `p : unitInterval`, and
`α ∈ (0, 1)`, the exact binomial probability that `clopperPearsonLower k n α ≤ p` is at least
`1 - α`. -/
theorem clopperPearsonLower_coverage (n : ℕ) (p : unitInterval) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    1 - α ≤ Bin(n, p).real {k : ℕ | clopperPearsonLower k n α ≤ (p : ℝ)} := by
  have hcompl : {k : ℕ | clopperPearsonLower k n α ≤ (p : ℝ)} =
      {k : ℕ | (p : ℝ) < clopperPearsonLower k n α}ᶜ := by
    ext k; simp only [mem_ofPred_eq, mem_compl_iff, not_lt]
  rw [hcompl, measureReal_compl .of_discrete, probReal_univ]
  linarith [clopperPearsonLower_noncoverage_lt n p hα]

/-- **Asymmetric two-sided Clopper–Pearson interval coverage**: for all `n : ℕ`,
`p : unitInterval`, and `α₁, α₂ ∈ (0, 1)`, the interval
`[clopperPearsonLower k n α₁, clopperPearsonUpper k n α₂]` covers `p` with exact binomial
probability at least `1 - (α₁ + α₂)`. -/
theorem clopperPearsonInterval_coverage_of_add (n : ℕ) (p : unitInterval) {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Ioo (0 : ℝ) 1) :
    1 - (α₁ + α₂) ≤
      Bin(n, p).real
        {k : ℕ | (p : ℝ) ∈ Icc (clopperPearsonLower k n α₁) (clopperPearsonUpper k n α₂)} := by
  have hcompl :
      {k : ℕ | (p : ℝ) ∈ Icc (clopperPearsonLower k n α₁) (clopperPearsonUpper k n α₂)} =
        ({k : ℕ | (p : ℝ) < clopperPearsonLower k n α₁} ∪
          {k : ℕ | clopperPearsonUpper k n α₂ < (p : ℝ)})ᶜ := by
    ext k; simp only [mem_ofPred_eq, mem_Icc, mem_compl_iff, mem_union, not_or, not_lt]
  rw [hcompl, measureReal_compl .of_discrete, probReal_univ]
  have hunion := measureReal_union_le (μ := Bin(n, p))
    {k : ℕ | (p : ℝ) < clopperPearsonLower k n α₁}
    {k : ℕ | clopperPearsonUpper k n α₂ < (p : ℝ)}
  linarith [clopperPearsonLower_noncoverage_lt n p hα₁,
    clopperPearsonUpper_noncoverage_lt n p hα₂]

/-- **Equal-tailed two-sided Clopper–Pearson interval coverage**: for all `n : ℕ`,
`p : unitInterval`, and `α ∈ (0, 1)`, the interval
`[clopperPearsonLower k n (α / 2), clopperPearsonUpper k n (α / 2)]` covers `p` with exact
binomial probability at least `1 - α`. -/
theorem clopperPearsonInterval_coverage (n : ℕ) (p : unitInterval) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    1 - α ≤
      Bin(n, p).real
        {k : ℕ |
          (p : ℝ) ∈ Icc (clopperPearsonLower k n (α / 2)) (clopperPearsonUpper k n (α / 2))} := by
  have hhalf : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  simpa [add_halves] using clopperPearsonInterval_coverage_of_add n p hhalf hhalf

/-! ### Concrete nontrivial witnesses -/

/-- Exact evaluation witness: `clopperPearsonUpper 0 2 (1 / 4) = 1 / 2`. -/
theorem clopperPearsonUpper_zero_two_quarter : clopperPearsonUpper 0 2 (1 / 4) = 1 / 2 := by
  rw [clopperPearsonUpper_zero (by norm_num) (by norm_num : (1 / 4 : ℝ) ∈ Ioo 0 1)]
  norm_num [← Real.sqrt_eq_rpow]

/-- Exact evaluation witness: `clopperPearsonLower 2 2 (1 / 4) = 1 / 2`. -/
theorem clopperPearsonLower_two_two_quarter : clopperPearsonLower 2 2 (1 / 4) = 1 / 2 := by
  rw [clopperPearsonLower_self (by norm_num) (by norm_num : (1 / 4 : ℝ) ∈ Ioo 0 1)]
  norm_num [← Real.sqrt_eq_rpow]

/-- Concrete coverage and strict-conservativeness witness at `n = 2`, `p = 1 / 2`, `α = 1 / 4`:
every count satisfies `1 / 2 ≤ clopperPearsonUpper k 2 (1 / 4)`, so the exact coverage equals `1`,
strictly exceeding `1 - 1 / 4 = 3 / 4`. -/
theorem clopperPearsonUpper_coverage_two_half_quarter :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    Bin(2, p).real {k : ℕ | (p : ℝ) ≤ clopperPearsonUpper k 2 (1 / 4)} = 1 ∧
      1 - (1 / 4 : ℝ) < Bin(2, p).real {k : ℕ | (p : ℝ) ≤ clopperPearsonUpper k 2 (1 / 4)} := by
  intro p
  have huniv : {k : ℕ | (p : ℝ) ≤ clopperPearsonUpper k 2 (1 / 4)} = univ := by
    ext k
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    have h0 : (p : ℝ) = clopperPearsonUpper 0 2 (1 / 4) := clopperPearsonUpper_zero_two_quarter.symm
    rw [h0]
    exact clopperPearsonUpper_monotone_k 2 (by norm_num : (1 / 4 : ℝ) ∈ Ioo 0 1) (Nat.zero_le k)
  rw [huniv, probReal_univ]
  norm_num

/-- Non-vacuity witness for the non-coverage event at `n = 2`, `p = 3 / 4`, `α = 1 / 4`:
the non-coverage set is `{0}`, which has positive probability `1 / 16 < 1 / 4`, yielding exact
coverage `15 / 16 ∈ (3 / 4, 1)`. -/
theorem clopperPearsonUpper_noncoverage_two_three_quarters_quarter :
    let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    Bin(2, p).real {k : ℕ | clopperPearsonUpper k 2 (1 / 4) < (p : ℝ)} = 1 / 16 ∧
      Bin(2, p).real {k : ℕ | (p : ℝ) ≤ clopperPearsonUpper k 2 (1 / 4)} = 15 / 16 := by
  intro p
  have h1gt : (3 / 4 : ℝ) ≤ clopperPearsonUpper 1 2 (1 / 4) := by
    have hsub := clopperPearsonUpper_sub_one (n := 2) (by norm_num)
      (by norm_num : (1 / 4 : ℝ) ∈ Ioo 0 1)
    have h1 : clopperPearsonUpper 1 2 (1 / 4) = Real.sqrt (3 / 4) := by
      norm_num [← Real.sqrt_eq_rpow] at hsub ⊢; exact hsub
    rw [h1]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hset : {k : ℕ | clopperPearsonUpper k 2 (1 / 4) < (p : ℝ)} = {0} := by
    ext k
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun hk ↦ ?_, fun hk ↦ by rw [hk, clopperPearsonUpper_zero_two_quarter]; norm_num [p]⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rfl
    · exact absurd hk (not_lt.mpr (h1gt.trans
        (clopperPearsonUpper_monotone_k 2 (by norm_num : (1 / 4 : ℝ) ∈ Ioo 0 1) hk0)))
  have hnoncov : Bin(2, p).real {k : ℕ | clopperPearsonUpper k 2 (1 / 4) < (p : ℝ)} = 1 / 16 := by
    rw [hset, binomial_real_zero]; norm_num [p]
  have hcompl : {k : ℕ | (p : ℝ) ≤ clopperPearsonUpper k 2 (1 / 4)} =
      {k : ℕ | clopperPearsonUpper k 2 (1 / 4) < (p : ℝ)}ᶜ := by
    ext k; simp only [mem_ofPred_eq, mem_compl_iff, not_lt]
  refine ⟨hnoncov, ?_⟩
  rw [hcompl, measureReal_compl .of_discrete, probReal_univ, hnoncov]
  norm_num

end Statistics
