module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
import PaperLib.Probability.Combinatorics.Birthday.Approx
import PaperLib.Probability.Combinatorics.Birthday.Basic
import PaperLib.Probability.Combinatorics.Birthday.Occupancy

/-!
# Double-Hit Occupancy Count, Moments, and Lower-Tail Concentration

This module develops the multi-hit (double-hit) occupancy statistic `doubleHitCount` — the number
of bins in `κ` hit at least twice by a random map `w : ι → κ` — under `uniformOn Set.univ` and
under general pushforward and i.i.d. uniform coordinate laws.

For `m = Fintype.card ι` independent uniform draws from a nonempty finite set `κ` of size
`n = Fintype.card κ`, the single-bin indicators `doubleHitIndicator j` have Bernoulli parameter
`doubleHitProb n m = 1 - ((1 - 1 / n) ^ m + (m / n) * (1 - 1 / n) ^ (m - 1))`. Telescoping in `m`
gives monotonicity, quadratic upper bounds, and cubic-corrected Bernoulli lower bounds on
`n * doubleHitProb n m`. Conditioning-free fiber partitioning shows distinct bin indicators have
nonpositive covariance (`covariance_doubleHitIndicator_nonpos`), yielding `Var(T) ≤ 𝔼[T]`, linear
regime `O(1 / n)` lower tails, and square-root regime `≤ 48 / C ^ 2` lower tails for `n ≥ 12 * C^2`.

## Main declarations

- `PaperLib.ProbabilityTheory.doubleHitCount`, `PaperLib.ProbabilityTheory.doubleHitIndicator`,
  `PaperLib.ProbabilityTheory.doubleHitProb`: double-hit occupancy count, bin indicators, and exact
  single-bin probability with `_def`, `@[simp, grind =]`, monotonicity, and polynomial bounds.
- `PaperLib.ProbabilityTheory.integral_doubleHitCount_uniformOn`,
  `PaperLib.ProbabilityTheory.covariance_doubleHitIndicator_nonpos`,
  `PaperLib.ProbabilityTheory.variance_doubleHitCount_uniformOn_le`,
  `PaperLib.ProbabilityTheory.variance_doubleHitCount_uniformOn_le_integral`,
  `PaperLib.ProbabilityTheory.uniformOn_doubleHitCount_sub_mean_ge_le`: exact first moment,
  negative pairwise covariance, self-bounding variance, and Chebyshev tail bounds.
- `PaperLib.ProbabilityTheory.exists_uniformOn_doubleHitCount_lt_linear_le`,
  `PaperLib.ProbabilityTheory.exists_doubleHitCount_lt_linear_le`,
  `PaperLib.ProbabilityTheory.uniformOn_doubleHitCount_lt_sq_div_four_le`,
  `PaperLib.ProbabilityTheory.uniformOn_doubleHitCount_lt_sq_div_four_le_576`, plus `Measure.map`
  and `iIndepFun` transfers (`integral_doubleHitCount_of_map_eq_uniformOn`,
  `variance_doubleHitCount_of_map_eq_uniformOn_le_integral`,
  `measureReal_doubleHitCount_lt_of_map_eq_uniformOn`,
  `exists_measureReal_doubleHitCount_lt_linear_le_of_map_eq_uniformOn`,
  `measureReal_doubleHitCount_lt_sq_div_four_le_of_map_eq_uniformOn`,
  `measureReal_doubleHitCount_lt_sq_div_four_le_of_iIndepFun`).
- `PaperLib.ProbabilityTheory.counterexample_doubleHitCount_sqrt_without_large_codomain`.

## References

* Quentin Berthet, *Optimal Testing for Planted Satisfiability Problems*, arXiv:1401.2205 (2014)
  (source licensed under CC BY 3.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Double-Hit Occupancy Count and Bin Indicators -/

section DoubleHitCount

/-- The number of bins in `κ` hit at least twice by a map `w : ι → κ`.
Defined via `Set.ncard` and intended for finite `ι` and `κ` (infinite sets have `ncard = 0`). -/
@[expose]
noncomputable def doubleHitCount {ι κ : Type*} (w : ι → κ) : ℕ :=
  {j : κ | 2 ≤ {i : ι | w i = j}.ncard}.ncard

/-- Definitional unfolding of `doubleHitCount`. -/
theorem doubleHitCount_def {ι κ : Type*} (w : ι → κ) :
    doubleHitCount w = {j : κ | 2 ≤ {i : ι | w i = j}.ncard}.ncard := rfl

/-- Real-valued Bernoulli indicator for whether bin `j : κ` is hit at least twice by `w : ι → κ`. -/
@[expose]
noncomputable def doubleHitIndicator {ι κ : Type*} (j : κ) (w : ι → κ) : ℝ :=
  Set.indicator {w' : ι → κ | 2 ≤ {i : ι | w' i = j}.ncard} (fun _ ↦ (1 : ℝ)) w

/-- Definitional unfolding of `doubleHitIndicator`. -/
theorem doubleHitIndicator_def {ι κ : Type*} (j : κ) (w : ι → κ) :
    doubleHitIndicator j w =
      Set.indicator {w' : ι → κ | 2 ≤ {i : ι | w' i = j}.ncard} (fun _ ↦ (1 : ℝ)) w := rfl

@[simp, grind =]
theorem doubleHitIndicator_eq_one_iff {ι κ : Type*} (j : κ) (w : ι → κ) :
    doubleHitIndicator j w = 1 ↔ 2 ≤ {i : ι | w i = j}.ncard := by
  classical
  rw [doubleHitIndicator_def, Set.indicator_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 zero_ne_one, fun h2 ↦ (h h2).elim⟩

@[simp, grind =]
theorem doubleHitIndicator_eq_zero_iff {ι κ : Type*} (j : κ) (w : ι → κ) :
    doubleHitIndicator j w = 0 ↔ {i : ι | w i = j}.ncard < 2 := by
  classical
  rw [doubleHitIndicator_def, Set.indicator_apply]
  split_ifs with h
  · exact ⟨fun h1 ↦ absurd h1 one_ne_zero, fun hlt ↦ (not_le.mpr hlt h).elim⟩
  · exact ⟨fun _ ↦ not_le.mp h, fun _ ↦ rfl⟩

@[simp]
theorem doubleHitIndicator_sq {ι κ : Type*} (j : κ) (w : ι → κ) :
    doubleHitIndicator j w ^ 2 = doubleHitIndicator j w := by
  classical
  rw [doubleHitIndicator_def, Set.indicator_apply]; split_ifs <;> norm_num

/-- Nonnegativity of `doubleHitIndicator`. -/
theorem doubleHitIndicator_nonneg {ι κ : Type*} (j : κ) (w : ι → κ) :
    0 ≤ doubleHitIndicator j w := by
  classical
  rw [doubleHitIndicator_def, Set.indicator_apply]; split_ifs <;> norm_num

/-- Upper bound `doubleHitIndicator j w ≤ 1`. -/
theorem doubleHitIndicator_le_one {ι κ : Type*} (j : κ) (w : ι → κ) :
    doubleHitIndicator j w ≤ 1 := by
  classical
  rw [doubleHitIndicator_def, Set.indicator_apply]; split_ifs <;> norm_num

@[simp, grind =]
theorem doubleHitIndicator_of_card_lt_two {ι κ : Type*} [Fintype ι]
    (hι : Fintype.card ι < 2) (j : κ) (w : ι → κ) :
    doubleHitIndicator j w = 0 := by
  rw [doubleHitIndicator_eq_zero_iff]
  refine (Set.ncard_le_ncard (Set.subset_univ _)).trans_lt ?_
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card]

@[simp, grind =]
theorem doubleHitCount_of_card_lt_two {ι κ : Type*} [Fintype ι]
    (hι : Fintype.card ι < 2) (w : ι → κ) :
    doubleHitCount w = 0 := by
  have hempty : {j : κ | 2 ≤ {i : ι | w i = j}.ncard} = ∅ := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    refine (Set.ncard_le_ncard (Set.subset_univ _)).trans_lt ?_
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [doubleHitCount_def, hempty, Set.ncard_empty]

/-- On an empty domain `ι`, no bin is hit at least twice. -/
@[simp, grind =]
theorem doubleHitCount_of_isEmpty_left {ι κ : Type*} [IsEmpty ι] (w : ι → κ) :
    doubleHitCount w = 0 := by
  have hempty : {j : κ | 2 ≤ {i : ι | w i = j}.ncard} = ∅ := by
    ext j; simp [Set.eq_empty_of_isEmpty {i : ι | w i = j}]
  rw [doubleHitCount_def, hempty, Set.ncard_empty]

@[simp, grind =]
theorem doubleHitCount_of_isEmpty_right {ι κ : Type*} [IsEmpty κ] (w : ι → κ) :
    doubleHitCount w = 0 := by
  rw [doubleHitCount_def, Set.eq_empty_of_isEmpty {j : κ | 2 ≤ {i : ι | w i = j}.ncard},
    Set.ncard_empty]

@[simp]
theorem doubleHitCount_const_of_two_le_card {ι κ : Type*} [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) (b : κ) :
    doubleHitCount (fun _ : ι ↦ b) = 1 := by
  rw [doubleHitCount_def]
  have hset : {j : κ | 2 ≤ {i : ι | b = j}.ncard} = {b} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    by_cases hjb : j = b
    · subst hjb
      rw [show {i : ι | j = j} = Set.univ by ext; simp, Set.ncard_univ, Nat.card_eq_fintype_card]
      exact ⟨fun _ ↦ rfl, fun _ ↦ hι⟩
    · rw [show {i : ι | b = j} = ∅ by ext; simp [Ne.symm hjb], Set.ncard_empty]
      exact ⟨fun h ↦ by omega, fun h ↦ (hjb h).elim⟩
  rw [hset, Set.ncard_singleton]

/-- Indicator-sum decomposition of `(doubleHitCount w : ℝ)` in `ℝ`. -/
theorem doubleHitCount_cast_eq_sum_indicator {ι κ : Type*} [Fintype κ] (w : ι → κ) :
    (doubleHitCount w : ℝ) = ∑ j : κ, doubleHitIndicator j w := by
  classical
  have hset :
      ({j : κ | 2 ≤ {i : ι | w i = j}.ncard}.ncard : ℝ) =
        ((Finset.univ.filter fun j : κ ↦ 2 ≤ {i : ι | w i = j}.ncard).card : ℝ) := by
    congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext j
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  rw [doubleHitCount_def, hset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : 2 ≤ {i : ι | w i = j}.ncard
  · simp [hj, (doubleHitIndicator_eq_one_iff j w).mpr hj]
  · simp [hj, (doubleHitIndicator_eq_zero_iff j w).mpr (not_le.mp hj)]

/-- The number of double-hit bins is at most the cardinality of the codomain `κ`. -/
theorem doubleHitCount_le_card_codomain {ι κ : Type*} [Fintype κ] (w : ι → κ) :
    doubleHitCount w ≤ Fintype.card κ := by
  rw [doubleHitCount_def]
  exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])

/-- Counting domain elements by fibers shows `2 * doubleHitCount w ≤ Fintype.card ι`. -/
theorem two_mul_doubleHitCount_le_card_domain {ι κ : Type*} [Fintype ι] [Finite κ] (w : ι → κ) :
    2 * doubleHitCount w ≤ Fintype.card ι := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let B : Finset κ := Finset.univ.filter fun j : κ ↦ 2 ≤ {i : ι | w i = j}.ncard
  have hB_card : B.card = doubleHitCount w := by
    rw [doubleHitCount_def, ← Set.ncard_coe_finset]; congr 1; ext j
    simp only [B, Finset.coe_filter, Finset.mem_univ, true_and]
  have hfiber : ∀ j : κ, (Finset.univ.filter fun i : ι ↦ w i = j).card =
      {i : ι | w i = j}.ncard := fun j ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext i
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  calc
    2 * doubleHitCount w = ∑ _j ∈ B, 2 := by rw [← hB_card, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ B, (Finset.univ.filter fun i : ι ↦ w i = j).card :=
      Finset.sum_le_sum fun j hj ↦ (hfiber j).symm ▸ (Finset.mem_filter.mp hj).2
    _ ≤ ∑ j ∈ (Finset.univ : Finset κ), (Finset.univ.filter fun i : ι ↦ w i = j).card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun _ _ _ ↦ Nat.zero_le _)
    _ = Fintype.card ι := by
      rw [← Finset.card_biUnion]
      · convert Finset.card_univ (α := ι); ext i; simp
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
          hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)

/-- A map `w : ι → κ` has zero double-hit bins if and only if `w` is injective. -/
@[simp, grind =]
theorem doubleHitCount_eq_zero_iff_injective {ι κ : Type*} [Finite ι] [Finite κ] (w : ι → κ) :
    doubleHitCount w = 0 ↔ Function.Injective w := by
  rw [doubleHitCount_def, Set.ncard_eq_zero]
  simp only [Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq, not_le]
  constructor
  · intro h i₁ i₂ hw
    by_contra hne
    have hsub : ({i₁, i₂} : Set ι) ⊆ {i : ι | w i = w i₁} := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · rfl
      · exact (Set.mem_singleton_iff.mp hx').symm ▸ hw.symm
    exact (h (w i₁)).not_ge ((Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hsub))
  · intro hinj j
    by_cases hex : ∃ i : ι, w i = j
    · rcases hex with ⟨i₀, rfl⟩
      have hsing : {i : ι | w i = w i₀} = {i₀} := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ hinj h, fun h ↦ h ▸ rfl⟩
      rw [hsing, Set.ncard_singleton]; omega
    · push Not at hex
      rw [show {i : ι | w i = j} = ∅ by ext i; simp [hex i], Set.ncard_empty]; omega

@[simp, grind =]
theorem doubleHitCount_pos_iff_not_injective {ι κ : Type*} [Finite ι] [Finite κ] (w : ι → κ) :
    0 < doubleHitCount w ↔ ¬ Function.Injective w := by
  rw [Nat.pos_iff_ne_zero, ne_eq, doubleHitCount_eq_zero_iff_injective]

/-- Precomposing `w` with an injective map `f : ι' → ι` does not increase `doubleHitCount`. -/
theorem doubleHitCount_comp_injective_le {ι ι' κ : Type*} [Finite ι] [Finite κ]
    (w : ι → κ) {f : ι' → ι} (hf : Function.Injective f) :
    doubleHitCount (w ∘ f) ≤ doubleHitCount w := by
  rw [doubleHitCount_def, doubleHitCount_def]
  refine Set.ncard_le_ncard fun j hj ↦ ?_
  simp only [Set.mem_ofPred_eq, Function.comp_apply] at hj ⊢
  refine hj.trans ((Set.ncard_image_of_injective _ hf).symm.trans_le (Set.ncard_le_ncard ?_))
  rintro _ ⟨i', hi', rfl⟩; exact hi'

/-- Reindexing the domain of `w` by an equivalence preserves `doubleHitCount`. -/
@[simp]
theorem doubleHitCount_comp_equiv {ι ι' κ : Type*}
    (w : ι → κ) (e : ι' ≃ ι) :
    doubleHitCount (w ∘ e) = doubleHitCount w := by
  rw [doubleHitCount_def, doubleHitCount_def]
  congr 1; ext j
  simp only [Set.mem_ofPred_eq]
  have himg : {i : ι | w i = j} = e '' {i' : ι' | (w ∘ e) i' = j} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_image, Function.comp_apply]
    exact ⟨fun h ↦ ⟨e.symm i, by simpa using h, e.apply_symm_apply i⟩,
      by rintro ⟨i', hi', rfl⟩; exact hi'⟩
  rw [himg, Set.ncard_image_of_injective _ e.injective]

/-- Postcomposing `w` with an equivalence preserves `doubleHitCount`. -/
@[simp]
theorem doubleHitCount_equiv_comp {ι κ κ' : Type*} (e : κ ≃ κ') (w : ι → κ) :
    doubleHitCount (e ∘ w) = doubleHitCount w := by
  rw [doubleHitCount_def, doubleHitCount_def]
  have himg : {j' : κ' | 2 ≤ {i : ι | (e ∘ w) i = j'}.ncard} =
      e '' {j : κ | 2 ≤ {i : ι | w i = j}.ncard} := by
    ext j'
    simp only [Set.mem_ofPred_eq, Set.mem_image, Function.comp_apply]
    refine ⟨fun h ↦ ⟨e.symm j', ?_, e.apply_symm_apply j'⟩, ?_⟩
    · rwa [show {i : ι | w i = e.symm j'} = {i : ι | e (w i) = j'} by
        ext i; simp only [Set.mem_ofPred_eq]
        exact ⟨fun hi ↦ by rw [hi, e.apply_symm_apply], fun hi ↦ by rw [← hi, e.symm_apply_apply]⟩]
    · rintro ⟨j, hj, rfl⟩
      rwa [show {i : ι | e (w i) = e j} = {i : ι | w i = j} by
        ext i; simp only [Set.mem_ofPred_eq, e.injective.eq_iff]]
  rw [himg, Set.ncard_image_of_injective _ e.injective]

end DoubleHitCount

noncomputable section

/-! ### Exact Single-Bin Probability, Expectation, and Telescoping Bounds -/

/-- Exact probability `1 - ((1 - 1 / n) ^ m + (m / n) * (1 - 1 / n) ^ (m - 1))` that a fixed bin
in a codomain of size `n` is hit at least twice in `m` independent uniform draws. -/
@[expose]
def doubleHitProb (n m : ℕ) : ℝ :=
  1 - ((1 - 1 / (n : ℝ)) ^ m + (m : ℝ) / (n : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 1))

/-- Definitional unfolding of `doubleHitProb`. -/
theorem doubleHitProb_def (n m : ℕ) :
    doubleHitProb n m =
      1 - ((1 - 1 / (n : ℝ)) ^ m + (m : ℝ) / (n : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 1)) :=
  rfl

@[simp, grind =]
theorem doubleHitProb_zero_right (n : ℕ) : doubleHitProb n 0 = 0 := by
  rw [doubleHitProb_def]; simp

@[simp, grind =]
theorem doubleHitProb_one_right (n : ℕ) : doubleHitProb n 1 = 0 := by
  rw [doubleHitProb_def]; simp

@[simp, grind =]
theorem doubleHitProb_one_left {m : ℕ} (hm : 2 ≤ m) : doubleHitProb 1 m = 1 := by
  rw [doubleHitProb_def]
  simp [zero_pow (by omega : m ≠ 0), zero_pow (by omega : m - 1 ≠ 0)]

/-- Exact forward-difference identity for `doubleHitProb`: for `1 ≤ n` and `1 ≤ m`,
`doubleHitProb n (m + 1) - doubleHitProb n m = (m / n ^ 2) * (1 - 1 / n) ^ (m - 1)`. -/
theorem doubleHitProb_succ_sub {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    doubleHitProb n (m + 1) - doubleHitProb n m =
      (m : ℝ) / (n : ℝ) ^ 2 * (1 - 1 / (n : ℝ)) ^ (m - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases Nat.exists_eq_add_one.mpr hm with ⟨k, rfl⟩
  rw [doubleHitProb_def, doubleHitProb_def]
  simp only [Nat.add_sub_cancel]; push_cast
  rw [pow_succ, pow_succ]; field_simp [hn0]; ring

/-- Exact telescoping-sum representation of `doubleHitProb`: for `1 ≤ n` and any `m : ℕ`,
`doubleHitProb n m = ∑ j ∈ Finset.Ico 1 m, (j / n ^ 2) * (1 - 1 / n) ^ (j - 1)`. -/
theorem doubleHitProb_eq_sum_Ico {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    doubleHitProb n m =
      ∑ j ∈ Finset.Ico 1 m, (j : ℝ) / (n : ℝ) ^ 2 * (1 - 1 / (n : ℝ)) ^ (j - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp
    · rw [Finset.sum_Ico_succ_top hk, ← ih]; linarith [doubleHitProb_succ_sub hn hk]

/-- For `1 ≤ n`, `doubleHitProb n` is monotone in the sample size `m`. -/
theorem doubleHitProb_mono {n : ℕ} (hn : 1 ≤ n) : Monotone (doubleHitProb n) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · simp
  · have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hbase : 0 ≤ 1 - 1 / (n : ℝ) := by rw [sub_nonneg, div_le_one hnpos]; exact hnR
    have hnonneg : 0 ≤ (m : ℝ) / (n : ℝ) ^ 2 * (1 - 1 / (n : ℝ)) ^ (m - 1) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg m) (sq_nonneg _)) (pow_nonneg hbase _)
    linarith [doubleHitProb_succ_sub hn hm]

/-- For `1 ≤ n` and all `m : ℕ`, `0 ≤ doubleHitProb n m`. -/
theorem doubleHitProb_nonneg {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : 0 ≤ doubleHitProb n m := by
  simpa using doubleHitProb_mono hn (Nat.zero_le m)

/-- For `1 ≤ n` and all `m : ℕ`, `doubleHitProb n m ≤ 1`. -/
theorem doubleHitProb_le_one {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : doubleHitProb n m ≤ 1 := by
  rw [doubleHitProb_def]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hbase : 0 ≤ 1 - 1 / (n : ℝ) := by rw [sub_nonneg, div_le_one hnpos]; exact hnR
  have hterm :
      0 ≤ (1 - 1 / (n : ℝ)) ^ m + (m : ℝ) / (n : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 1) :=
    add_nonneg (pow_nonneg hbase _)
      (mul_nonneg (div_nonneg (Nat.cast_nonneg m) hnpos.le) (pow_nonneg hbase _))
  linarith

private lemma sum_Ico_one_cast_real (m : ℕ) :
    ∑ j ∈ Finset.Ico 1 m, (j : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp
    · rw [Finset.sum_Ico_succ_top hk, ih]; push_cast; ring

private lemma sum_Ico_one_mul_pred_cast_real (m : ℕ) :
    ∑ j ∈ Finset.Ico 1 m, (j : ℝ) * ((j : ℝ) - 1) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 3 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp
    · rw [Finset.sum_Ico_succ_top hk, ih]; push_cast; ring

/-- Universal quadratic upper bound on the expected number of double-hit bins:
for `1 ≤ n` and any `m : ℕ`, `n * doubleHitProb n m ≤ m * (m - 1) / (2 * n)`. -/
theorem mul_doubleHitProb_le_mul_pred_div {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (n : ℝ) * doubleHitProb n m ≤ (m : ℝ) * ((m : ℝ) - 1) / (2 * (n : ℝ)) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hbase0 : 0 ≤ 1 - 1 / (n : ℝ) := by rw [sub_nonneg, div_le_one hnpos]; exact hnR
  have hbase1 : 1 - 1 / (n : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
  have hsum : doubleHitProb n m ≤ ∑ j ∈ Finset.Ico 1 m, (j : ℝ) / (n : ℝ) ^ 2 := by
    rw [doubleHitProb_eq_sum_Ico hn m]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hbase0 hbase1 (n := j - 1))
      (div_nonneg (Nat.cast_nonneg j) (sq_nonneg (n : ℝ)))
  calc
    (n : ℝ) * doubleHitProb n m
        ≤ (n : ℝ) * ∑ j ∈ Finset.Ico 1 m, (j : ℝ) / (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum hnpos.le
    _ = (m : ℝ) * ((m : ℝ) - 1) / (2 * (n : ℝ)) := by
          rw [← Finset.sum_div, sum_Ico_one_cast_real]; field_simp [hnpos.ne']

/-- Universal quadratic upper bound `n * doubleHitProb n m ≤ m ^ 2 / (2 * n)` for `1 ≤ n`. -/
theorem mul_doubleHitProb_le_sq_div_two {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (n : ℝ) * doubleHitProb n m ≤ (m : ℝ) ^ 2 / (2 * (n : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact (mul_doubleHitProb_le_mul_pred_div hn m).trans
    (div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity))

/-- Polynomial lower bound on `n * doubleHitProb n m` via Bernoulli's inequality:
for `1 ≤ n` and all `m : ℕ`,
`m * (m - 1) / (2 * n) - m * (m - 1) * (m - 2) / (3 * n ^ 2) ≤ n * doubleHitProb n m`. -/
theorem mul_pred_div_sub_cubic_le_mul_doubleHitProb {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (m : ℝ) * ((m : ℝ) - 1) / (2 * (n : ℝ)) -
        (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / (3 * (n : ℝ) ^ 2) ≤
      (n : ℝ) * doubleHitProb n m := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hge : -2 ≤ -(1 / (n : ℝ)) := by linarith [(div_le_one hnpos).mpr hnR]
  have hsum :
      ∑ j ∈ Finset.Ico 1 m, (j : ℝ) / (n : ℝ) ^ 2 * (1 - ((j : ℝ) - 1) / (n : ℝ)) ≤
        doubleHitProb n m := by
    rw [doubleHitProb_eq_sum_Ico hn m]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hbern := one_add_mul_le_pow hge (j - 1)
    have hbern' : 1 - ((j : ℝ) - 1) / (n : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ (j - 1) := by
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
      linarith [show 1 + ((j - 1 : ℕ) : ℝ) * (-(1 / (n : ℝ))) =
          1 - ((j : ℝ) - 1) / (n : ℝ) by rw [hcast]; ring,
        show (1 + (-(1 / (n : ℝ)))) ^ (j - 1) = (1 - 1 / (n : ℝ)) ^ (j - 1) by ring]
    exact mul_le_mul_of_nonneg_left hbern' (div_nonneg (Nat.cast_nonneg j) (sq_nonneg _))
  calc
    (m : ℝ) * ((m : ℝ) - 1) / (2 * (n : ℝ)) -
        (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / (3 * (n : ℝ) ^ 2)
      = (n : ℝ) * ∑ j ∈ Finset.Ico 1 m,
          (j : ℝ) / (n : ℝ) ^ 2 * (1 - ((j : ℝ) - 1) / (n : ℝ)) := by
        have hsplit :
            ∑ j ∈ Finset.Ico 1 m, (j : ℝ) / (n : ℝ) ^ 2 * (1 - ((j : ℝ) - 1) / (n : ℝ)) =
              (∑ j ∈ Finset.Ico 1 m, (j : ℝ)) / (n : ℝ) ^ 2 -
                (∑ j ∈ Finset.Ico 1 m, (j : ℝ) * ((j : ℝ) - 1)) / (n : ℝ) ^ 3 := by
          rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hnpos.ne']
        rw [hsplit, sum_Ico_one_cast_real, sum_Ico_one_mul_pred_cast_real]
        field_simp [hnpos.ne']
    _ ≤ (n : ℝ) * doubleHitProb n m := mul_le_mul_of_nonneg_left hsum hnpos.le

/-- Parameterized quadratic lower bound on `n * doubleHitProb n m`: if `1 ≤ n` and `m / n ≤ θ`,
then `(1 / 2 - θ / 3) * (m * (m - 1) / n) ≤ n * doubleHitProb n m`. -/
theorem mul_pred_div_le_mul_doubleHitProb_of_div_le {n m : ℕ} {θ : ℝ}
    (hn : 1 ≤ n) (hθ : (m : ℝ) / (n : ℝ) ≤ θ) :
    (1 / 2 - θ / 3) * ((m : ℝ) * ((m : ℝ) - 1) / (n : ℝ)) ≤
      (n : ℝ) * doubleHitProb n m := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm_le : (m : ℝ) ≤ θ * (n : ℝ) := (div_le_iff₀ hnpos).mp hθ
  have hm_prod : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    cases m with
    | zero => simp
    | succ k => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  refine le_trans ?_ (mul_pred_div_sub_cubic_le_mul_doubleHitProb hn m)
  have hdiff :
      ((m : ℝ) * ((m : ℝ) - 1) / (2 * (n : ℝ)) -
          (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / (3 * (n : ℝ) ^ 2)) -
        (1 / 2 - θ / 3) * ((m : ℝ) * ((m : ℝ) - 1) / (n : ℝ)) =
        (m : ℝ) * ((m : ℝ) - 1) * (θ * (n : ℝ) - ((m : ℝ) - 2)) /
          (3 * (n : ℝ) ^ 2) := by field_simp [hnpos.ne']; ring
  have hquot :
      0 ≤ (m : ℝ) * ((m : ℝ) - 1) * (θ * (n : ℝ) - ((m : ℝ) - 2)) /
        (3 * (n : ℝ) ^ 2) :=
    div_nonneg (mul_nonneg hm_prod (by linarith)) (by positivity)
  linarith

/-- Quadratic lower bound in the sublinear/moderately linear regime: if `6 ≤ m` and
`10 * m ≤ 3 * n`, then `m ^ 2 / (3 * n) ≤ n * doubleHitProb n m`. -/
theorem sq_div_three_le_mul_doubleHitProb {n m : ℕ} (hm : 6 ≤ m) (hmn : 10 * m ≤ 3 * n) :
    (m : ℝ) ^ 2 / (3 * (n : ℝ)) ≤ (n : ℝ) * doubleHitProb n m := by
  have hn1 : 1 ≤ n := by omega
  have hmR : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmnR : 10 * (m : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hmn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  refine le_trans ?_ (mul_pred_div_sub_cubic_le_mul_doubleHitProb hn1 m)
  have hdiff :
      ((m : ℝ) * ((m : ℝ) - 1) / (2 * (n : ℝ)) -
          (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / (3 * (n : ℝ) ^ 2)) -
        (m : ℝ) ^ 2 / (3 * (n : ℝ)) =
        (m : ℝ) * ((n : ℝ) * ((m : ℝ) - 3) - 2 * ((m : ℝ) - 1) * ((m : ℝ) - 2)) /
          (6 * (n : ℝ) ^ 2) := by field_simp [hnpos.ne']; ring
  have hnum : 0 ≤ (n : ℝ) * ((m : ℝ) - 3) - 2 * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
    have h1 : 10 * (m : ℝ) * ((m : ℝ) - 3) ≤ 3 * (n : ℝ) * ((m : ℝ) - 3) :=
      mul_le_mul_of_nonneg_right hmnR (by linarith)
    have h2 : 6 * ((m : ℝ) - 1) * ((m : ℝ) - 2) ≤ 10 * (m : ℝ) * ((m : ℝ) - 3) := by
      nlinarith [show 10 * (m : ℝ) * ((m : ℝ) - 3) - 6 * ((m : ℝ) - 1) * ((m : ℝ) - 2) =
        4 * ((m : ℝ) - 6) * ((m : ℝ) + 3) + 60 by ring]
    linarith
  have hquot :
      0 ≤ (m : ℝ) * ((n : ℝ) * ((m : ℝ) - 3) - 2 * ((m : ℝ) - 1) * ((m : ℝ) - 2)) /
        (6 * (n : ℝ) ^ 2) := div_nonneg (mul_nonneg (by linarith) hnum) (by positivity)
  linarith

/-! ### Exact Fiber Counting and Single-Bin Moment Identities -/

private noncomputable def fiberMapEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (j₀ : κ) (s : Finset ι) :
    {w : ι → κ // (Finset.univ.filter fun i : ι ↦ w i = j₀) = s} ≃
      ({i : ι // i ∉ s} → {x : κ // x ≠ j₀}) where
  toFun w i := ⟨w.val i.val, fun h ↦ by
    have hmem : i.val ∈ Finset.univ.filter fun a : ι ↦ w.val a = j₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [w.property] at hmem; exact i.property hmem⟩
  invFun g := ⟨fun i ↦ if hi : i ∈ s then j₀ else (g ⟨i, hi⟩).val, by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ s <;> simp [hi, (g ⟨i, _⟩).property]⟩
  left_inv w := by
    ext i; dsimp only
    by_cases hi : i ∈ s
    · rw [dite_eq_left hi]
      have hi' : i ∈ Finset.univ.filter fun a : ι ↦ w.val a = j₀ := by rwa [w.property]
      exact (Finset.mem_filter.mp hi').2.symm
    · rw [dite_eq_right hi]
  right_inv g := by ext i; dsimp only; rw [dite_eq_right i.property]

private lemma ncard_fiber_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (j₀ : κ) (r : ℕ) :
    {w : ι → κ | {i : ι | w i = j₀}.ncard = r}.ncard =
      (Fintype.card ι).choose r * (Fintype.card κ - 1) ^ (Fintype.card ι - r) := by
  classical
  have hfilter : ∀ w : ι → κ,
      {i : ι | w i = j₀}.ncard = (Finset.univ.filter fun i : ι ↦ w i = j₀).card := fun w ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext i
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  let P : Finset (Finset ι) := Finset.univ.powersetCard r
  let T : Finset ι → Finset (ι → κ) := fun s ↦
    Finset.univ.filter fun w : ι → κ ↦ (Finset.univ.filter fun i : ι ↦ w i = j₀) = s
  have hT_card : ∀ s ∈ P, (T s).card = (Fintype.card κ - 1) ^ (Fintype.card ι - r) := by
    intro s hs
    have h1 : (T s).card = Fintype.card {w : ι → κ //
        (Finset.univ.filter fun i : ι ↦ w i = j₀) = s} :=
      (Fintype.card_of_subtype (T s) fun w ↦ by simp [T]).symm
    have hsub : Fintype.card {x : ι // x ∈ s} = r := by
      rw [Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]
    rw [h1, Fintype.card_congr (fiberMapEquiv j₀ s), Fintype.card_fun, Fintype.card_subtype_compl,
      Fintype.card_subtype_compl, Fintype.card_unique (α := {x : κ // x = j₀}), hsub]
  have hunion :
      (Finset.univ.filter fun w : ι → κ ↦ {i : ι | w i = j₀}.ncard = r) = P.biUnion T := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, P, T,
      Finset.mem_powersetCard, Finset.subset_univ, hfilter]
    exact ⟨fun hw ↦ ⟨_, hw, rfl⟩, fun ⟨s, hs, hws⟩ ↦ hws ▸ hs⟩
  have hdisj : (P : Set (Finset ι)).PairwiseDisjoint T := fun s₁ _ s₂ _ hne ↦
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
      hne ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2)
  rw [show {w : ι → κ | {i : ι | w i = j₀}.ncard = r} =
      ↑(Finset.univ.filter fun w : ι → κ ↦ {i : ι | w i = j₀}.ncard = r) by
      ext w; simp only [Finset.coe_filter, Finset.mem_univ, true_and],
    Set.ncard_coe_finset, hunion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hT_card,
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]

private lemma uniformOn_ncard_fiber_eq_real {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (j₀ : κ) {r : ℕ} (hr : r ≤ Fintype.card ι) :
    (uniformOn (Set.univ : Set (ι → κ))).real {w | {i : ι | w i = j₀}.ncard = r} =
      ((Fintype.card ι).choose r : ℝ) * (1 / (Fintype.card κ : ℝ)) ^ r *
        (1 - 1 / (Fintype.card κ : ℝ)) ^ (Fintype.card ι - r) := by
  classical
  set n := Fintype.card κ; set m := Fintype.card ι
  have hn_pos : 0 < n := Fintype.card_pos
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  rw [Measure.real_def, TauCeti.Probability.uniformOn_toReal, Set.univ_inter]
  have hden : (Nat.card {w : ι → κ // w ∈ (Set.univ : Set (ι → κ))} : ℝ) = (n : ℝ) ^ m := by
    have : (Set.univ : Set (ι → κ)).ncard = n ^ m := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun]
    exact_mod_cast this
  rw [show (Nat.card {w : ι → κ // w ∈ {w | {i : ι | w i = j₀}.ncard = r}} : ℝ) =
      ({w : ι → κ | {i : ι | w i = j₀}.ncard = r}.ncard : ℝ) from rfl,
    hden, ncard_fiber_eq j₀ r]
  push_cast
  have h1sub : ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
    rw [Nat.cast_sub hn_pos, Nat.cast_one]; field_simp [hn0]
  rw [show (n : ℝ) ^ m = (n : ℝ) ^ r * (n : ℝ) ^ (m - r) by rw [← pow_add, Nat.add_sub_of_le hr],
    ← h1sub, div_pow, div_pow, one_pow]
  change (m.choose r : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (m - r) / ((n : ℝ) ^ r * (n : ℝ) ^ (m - r)) =
    (m.choose r : ℝ) * (1 / (n : ℝ) ^ r) * (((n - 1 : ℕ) : ℝ) ^ (m - r) / (n : ℝ) ^ (m - r))
  field_simp [pow_ne_zero r hn0, pow_ne_zero (m - r) hn0]

private theorem measurable_of_finite_pi_local {ι κ α : Type*} [Finite ι] [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [MeasurableSpace α] (f : (ι → κ) → α) :
    Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private theorem memLp_two_uniformOn_local {ι κ : Type*} [Finite ι] [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (f : (ι → κ) → ℝ) :
    MemLp f 2 (uniformOn (Set.univ : Set (ι → κ))) := by
  classical
  let _ : Fintype (ι → κ) := Fintype.ofFinite (ι → κ)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ w : ι → κ, ‖f w‖ ≤ C := by
    by_cases hne : (Finset.univ : Finset (ι → κ)).Nonempty
    · refine ⟨(Finset.univ.image (fun w : ι → κ ↦ ‖f w‖)).max' (hne.image _), fun w ↦ ?_⟩
      exact Finset.le_max' (Finset.univ.image (fun w : ι → κ ↦ ‖f w‖)) ‖f w‖
        (Finset.mem_image_of_mem _ (Finset.mem_univ w))
    · exact ⟨0, fun w ↦ (hne ⟨w, Finset.mem_univ w⟩).elim⟩
  exact MemLp.of_bound (measurable_of_finite_pi_local f).aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

private theorem integrable_uniformOn_local {ι κ : Type*} [Finite ι] [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (f : (ι → κ) → ℝ) :
    Integrable f (uniformOn (Set.univ : Set (ι → κ))) :=
  (memLp_two_uniformOn_local f).integrable one_le_two

section SingleBinMoments

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- Under `uniformOn Set.univ` on `ι → κ`, the probability that a fixed bin `j : κ` is hit at
least twice equals `doubleHitProb (Fintype.card κ) (Fintype.card ι)`. -/
theorem uniformOn_doubleHit_real (j : κ) :
    (uniformOn (Set.univ : Set (ι → κ))).real {w | 2 ≤ {i : ι | w i = j}.ncard} =
      doubleHitProb (Fintype.card κ) (Fintype.card ι) := by
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (ι → κ))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  set m := Fintype.card ι
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hemp : {w : ι → κ | 2 ≤ {i : ι | w i = j}.ncard} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_lt
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; omega)
    rw [hemp, measureReal_empty, hm0, doubleHitProb_zero_right]
  · set S0 : Set (ι → κ) := {w | {i : ι | w i = j}.ncard = 0}
    set S1 : Set (ι → κ) := {w | {i : ι | w i = j}.ncard = 1}
    have hcompl : {w : ι → κ | 2 ≤ {i : ι | w i = j}.ncard} = (S0 ∪ S1)ᶜ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, S0, S1]; omega
    have hdisj : Disjoint S0 S1 := Set.disjoint_left.mpr fun w h0 h1 ↦ by
      simp only [Set.mem_ofPred_eq, S0, S1] at h0 h1; omega
    rw [hcompl, probReal_compl_eq_one_sub ((Set.toFinite S0).measurableSet.union
        (Set.toFinite S1).measurableSet),
      measureReal_union hdisj (Set.toFinite S1).measurableSet,
      uniformOn_ncard_fiber_eq_real j (Nat.zero_le m),
      uniformOn_ncard_fiber_eq_real j hm_pos, doubleHitProb_def]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul,
      Nat.choose_one_right, pow_one]
    ring

/-- Expectation of `doubleHitIndicator j` under `uniformOn Set.univ`. -/
theorem integral_doubleHitIndicator_uniformOn (j : κ) :
    ∫ w : ι → κ, doubleHitIndicator j w ∂(uniformOn (Set.univ : Set (ι → κ))) =
      doubleHitProb (Fintype.card κ) (Fintype.card ι) := by
  have hfun : doubleHitIndicator j =
      Set.indicator {w : ι → κ | 2 ≤ {i : ι | w i = j}.ncard} (fun _ : ι → κ ↦ (1 : ℝ)) := rfl
  rw [hfun, integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_one,
    uniformOn_doubleHit_real j]

/-- Exact expectation of `doubleHitCount` under uniform sampling with replacement:
`∫ w, (doubleHitCount w : ℝ) ∂(uniformOn Set.univ) = |κ| * doubleHitProb |κ| |ι|`. -/
theorem integral_doubleHitCount_uniformOn :
    ∫ w : ι → κ, (doubleHitCount w : ℝ) ∂(uniformOn (Set.univ : Set (ι → κ))) =
      (Fintype.card κ : ℝ) * doubleHitProb (Fintype.card κ) (Fintype.card ι) := by
  let μ := uniformOn (Set.univ : Set (ι → κ))
  have hsum : ∫ w : ι → κ, ∑ j : κ, doubleHitIndicator j w ∂μ =
      ∑ j : κ, ∫ w : ι → κ, doubleHitIndicator j w ∂μ := by
    classical
    have haux : ∀ s : Finset κ,
        ∫ w : ι → κ, ∑ j ∈ s, doubleHitIndicator j w ∂μ =
          ∑ j ∈ s, ∫ w : ι → κ, doubleHitIndicator j w ∂μ := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [integral_add (integrable_uniformOn_local _) (integrable_uniformOn_local _), ih]
    exact haux Finset.univ
  rw [show (fun w : ι → κ ↦ (doubleHitCount w : ℝ)) = fun w ↦ ∑ j : κ, doubleHitIndicator j w by
      ext w; exact doubleHitCount_cast_eq_sum_indicator w,
    hsum, Finset.sum_congr rfl fun j _ ↦ integral_doubleHitIndicator_uniformOn j,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Exact Bernoulli variance of a single `doubleHitIndicator j` under `uniformOn Set.univ`. -/
theorem variance_doubleHitIndicator_uniformOn (j : κ) :
    variance (doubleHitIndicator j : (ι → κ) → ℝ) (uniformOn (Set.univ : Set (ι → κ))) =
      doubleHitProb (Fintype.card κ) (Fintype.card ι) *
        (1 - doubleHitProb (Fintype.card κ) (Fintype.card ι)) := by
  rw [variance_eq_sub (memLp_two_uniformOn_local (doubleHitIndicator j)),
    show (doubleHitIndicator j : (ι → κ) → ℝ) ^ 2 = doubleHitIndicator j by
      ext w; exact doubleHitIndicator_sq j w,
    integral_doubleHitIndicator_uniformOn j]
  ring

end SingleBinMoments

/-! ### Pairwise Negative Covariance and Variance Bounds -/

private lemma ncard_doubleHit_eq_real {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (b : β) :
    ({g : α → β | 2 ≤ {a : α | g a = b}.ncard}.ncard : ℝ) =
      ((Fintype.card β : ℝ) ^ Fintype.card α) *
        doubleHitProb (Fintype.card β) (Fintype.card α) := by
  classical
  let mβ : MeasurableSpace β := ⊤
  have hmβ : @MeasurableSingletonClass β mβ := ⟨fun _ ↦ trivial⟩
  have hprob := @uniformOn_doubleHit_real α β _ _ _ mβ hmβ b
  rw [Measure.real_def, @TauCeti.Probability.uniformOn_toReal (α → β) _ _ _,
    Set.univ_inter] at hprob
  have hden : (Nat.card {g : α → β // g ∈ (Set.univ : Set (α → β))} : ℝ) =
      (Fintype.card β : ℝ) ^ Fintype.card α := by
    have : (Set.univ : Set (α → β)).ncard = Fintype.card β ^ Fintype.card α := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun]
    exact_mod_cast this
  rw [show (Nat.card {g : α → β // g ∈ {g : α → β | 2 ≤ {a : α | g a = b}.ncard}} : ℝ) =
      ({g : α → β | 2 ≤ {a : α | g a = b}.ncard}.ncard : ℝ) from rfl, hden] at hprob
  have hpos : (0 : ℝ) < (Fintype.card β : ℝ) ^ Fintype.card α :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  rw [mul_comm]; exact (div_eq_iff hpos.ne').mp hprob

private lemma fiberMapEquiv_doubleHit_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] {j₁ j₂ : κ} (hjj : j₁ ≠ j₂) (s : Finset ι)
    (w : {w : ι → κ // (Finset.univ.filter fun i : ι ↦ w i = j₁) = s}) :
    2 ≤ {a : {i : ι // i ∉ s} | fiberMapEquiv j₁ s w a = ⟨j₂, hjj.symm⟩}.ncard ↔
      2 ≤ {i : ι | w.val i = j₂}.ncard := by
  have hset : Subtype.val ''
      {a : {i : ι // i ∉ s} | fiberMapEquiv j₁ s w a = ⟨j₂, hjj.symm⟩} =
      {i : ι | w.val i = j₂} := by
    ext i
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    refine ⟨fun ⟨_, _, hval, heq⟩ ↦ heq ▸ Subtype.ext_iff.mp hval, fun hwi ↦ ?_⟩
    refine ⟨i, fun his_in ↦ ?_, Subtype.ext hwi, rfl⟩
    have : i ∈ Finset.univ.filter fun a : ι ↦ w.val a = j₁ := w.property.symm ▸ his_in
    exact hjj ((Finset.mem_filter.mp this).2.symm.trans hwi)
  rw [← hset, Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma ncard_fiber_inter_doubleHit_real {ι κ : Type*} [Fintype ι] [Fintype κ]
    {j₁ j₂ : κ} (hjj : j₁ ≠ j₂) (r : ℕ) :
    ({w : ι → κ | {i : ι | w i = j₁}.ncard = r ∧ 2 ≤ {i : ι | w i = j₂}.ncard}.ncard : ℝ) =
      ({w : ι → κ | {i : ι | w i = j₁}.ncard = r}.ncard : ℝ) *
        doubleHitProb (Fintype.card κ - 1) (Fintype.card ι - r) := by
  classical
  have hfilter : ∀ w : ι → κ,
      {i : ι | w i = j₁}.ncard = (Finset.univ.filter fun i : ι ↦ w i = j₁).card := fun w ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext i
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  let P : Finset (Finset ι) := Finset.univ.powersetCard r
  let T₂ : Finset ι → Finset (ι → κ) := fun s ↦
    Finset.univ.filter fun w : ι → κ ↦
      (Finset.univ.filter fun i : ι ↦ w i = j₁) = s ∧ 2 ≤ {i : ι | w i = j₂}.ncard
  have : Nonempty {x : κ // x ≠ j₁} := ⟨⟨j₂, hjj.symm⟩⟩
  have hT₂_card : ∀ s ∈ P, ((T₂ s).card : ℝ) =
      ((Fintype.card κ - 1 : ℕ) ^ (Fintype.card ι - r) : ℝ) *
        doubleHitProb (Fintype.card κ - 1) (Fintype.card ι - r) := by
    intro s hs
    let e := fiberMapEquiv (κ := κ) j₁ s
    let U : Set ({i : ι // i ∉ s} → {x : κ // x ≠ j₁}) :=
      {g | 2 ≤ {a : {i : ι // i ∉ s} | g a = ⟨j₂, hjj.symm⟩}.ncard}
    have himg : (↑(T₂ s) : Set (ι → κ)) = Subtype.val '' (e ⁻¹' U) := by
      ext w
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, T₂,
        Set.mem_image, Set.mem_preimage, Subtype.exists]
      refine ⟨fun ⟨hw1, hw2⟩ ↦ ⟨w, hw1, (fiberMapEquiv_doubleHit_iff hjj s ⟨w, hw1⟩).mpr hw2, rfl⟩,
        fun ⟨w', hw1, hw2, hw_eq⟩ ↦ hw_eq ▸ ⟨hw1,
          (fiberMapEquiv_doubleHit_iff hjj s ⟨w', hw1⟩).mp hw2⟩⟩
    have hbij : ((T₂ s).card : ℝ) = (U.ncard : ℝ) := by
      congr 1
      rw [← Set.ncard_coe_finset, himg, Set.ncard_image_of_injective _ Subtype.val_injective,
        ← Equiv.image_symm_eq_preimage, Set.ncard_image_of_injective _ e.symm.injective]
    have hU := ncard_doubleHit_eq_real (α := {i : ι // i ∉ s}) (β := {x : κ // x ≠ j₁})
      ⟨j₂, hjj.symm⟩
    have hcard_dom : Fintype.card {i : ι // i ∉ s} = Fintype.card ι - r := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]
    have hcard_cod : Fintype.card {x : κ // x ≠ j₁} = Fintype.card κ - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_unique (α := {x : κ // x = j₁})]
    rw [hcard_dom, hcard_cod] at hU
    rw [hbij]; simpa [Nat.cast_pow] using hU
  have hunion :
      (Finset.univ.filter fun w : ι → κ ↦
        {i : ι | w i = j₁}.ncard = r ∧ 2 ≤ {i : ι | w i = j₂}.ncard) = P.biUnion T₂ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, P, T₂,
      Finset.mem_powersetCard, Finset.subset_univ, hfilter]
    exact ⟨fun ⟨hw1, hw2⟩ ↦ ⟨_, hw1, rfl, hw2⟩, fun ⟨s, hs, hws, hw2⟩ ↦ ⟨hws ▸ hs, hw2⟩⟩
  have hdisj : (P : Set (Finset ι)).PairwiseDisjoint T₂ := fun s₁ _ s₂ _ hne ↦
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
      hne ((Finset.mem_filter.mp hw₁).2.1.symm.trans (Finset.mem_filter.mp hw₂).2.1)
  rw [show {w : ι → κ | {i : ι | w i = j₁}.ncard = r ∧ 2 ≤ {i : ι | w i = j₂}.ncard} =
      ↑(Finset.univ.filter fun w : ι → κ ↦
        {i : ι | w i = j₁}.ncard = r ∧ 2 ≤ {i : ι | w i = j₂}.ncard) by
      ext w; simp only [Finset.coe_filter, Finset.mem_univ, true_and],
    Set.ncard_coe_finset, hunion, Finset.card_biUnion hdisj, Nat.cast_sum,
    Finset.sum_congr rfl hT₂_card, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    nsmul_eq_mul, ncard_fiber_eq j₁ r]
  push_cast; ring

private lemma uniformOn_fiber_inter_doubleHit_real {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {j₁ j₂ : κ} (hjj : j₁ ≠ j₂) (r : ℕ) :
    (uniformOn (Set.univ : Set (ι → κ))).real
        ({w | {i : ι | w i = j₁}.ncard = r} ∩ {w | 2 ≤ {i : ι | w i = j₂}.ncard}) =
      (uniformOn (Set.univ : Set (ι → κ))).real {w | {i : ι | w i = j₁}.ncard = r} *
        doubleHitProb (Fintype.card κ - 1) (Fintype.card ι - r) := by
  classical
  have hinter :
      ({w : ι → κ | {i : ι | w i = j₁}.ncard = r} ∩ {w | 2 ≤ {i : ι | w i = j₂}.ncard}) =
        {w : ι → κ | {i : ι | w i = j₁}.ncard = r ∧ 2 ≤ {i : ι | w i = j₂}.ncard} := rfl
  rw [hinter, Measure.real_def, Measure.real_def, TauCeti.Probability.uniformOn_toReal,
    TauCeti.Probability.uniformOn_toReal, Set.univ_inter, Set.univ_inter]
  change ({w : ι → κ | {i : ι | w i = j₁}.ncard = r ∧ 2 ≤ {i : ι | w i = j₂}.ncard}.ncard : ℝ) /
      (Nat.card {w : ι → κ // w ∈ (Set.univ : Set (ι → κ))} : ℝ) =
    (({w : ι → κ | {i : ι | w i = j₁}.ncard = r}.ncard : ℝ) /
      (Nat.card {w : ι → κ // w ∈ (Set.univ : Set (ι → κ))} : ℝ)) *
      doubleHitProb (Fintype.card κ - 1) (Fintype.card ι - r)
  rw [ncard_fiber_inter_doubleHit_real hjj r]; ring

private lemma measureReal_biUnion_finset_disjoint {Ω α : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset α) (F : α → Set Ω)
    (hmeas : ∀ a ∈ s, MeasurableSet (F a)) (hdisj : (s : Set α).PairwiseDisjoint F) :
    μ.real (⋃ a ∈ s, F a) = ∑ a ∈ s, μ.real (F a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hmeas_t : ∀ b ∈ t, MeasurableSet (F b) := fun b hb ↦ hmeas b (Finset.mem_insert_of_mem hb)
    have hmeas_ut : MeasurableSet (⋃ b ∈ t, F b) := by
      simpa using Finset.measurableSet_biUnion t hmeas_t
    have hdisj_at : Disjoint (F a) (⋃ b ∈ t, F b) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb ↦
        hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb) (fun hab ↦ hat (hab ▸ hb))
    rw [Finset.set_biUnion_insert,
      measureReal_union hdisj_at hmeas_ut (measure_ne_top μ _) (measure_ne_top μ _),
      Finset.sum_insert hat, ih hmeas_t (hdisj.subset (Finset.subset_insert a t))]

/-- Distinct double-hit bin indicators are nonpositively correlated under `uniformOn Set.univ`:
for `j₁ ≠ j₂` in `κ`, `Cov(doubleHitIndicator j₁, doubleHitIndicator j₂) ≤ 0`. -/
theorem covariance_doubleHitIndicator_nonpos {ι κ : Type*} [Finite ι] [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] {j₁ j₂ : κ} (hjj : j₁ ≠ j₂) :
    covariance (doubleHitIndicator j₁ : (ι → κ) → ℝ) (doubleHitIndicator j₂)
      (uniformOn (Set.univ : Set (ι → κ))) ≤ 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype κ := Fintype.ofFinite κ
  have : Nonempty κ := ⟨j₁⟩
  set μ := uniformOn (Set.univ : Set (ι → κ))
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  set m := Fintype.card ι; set n := Fintype.card κ
  by_cases hm2 : m < 2
  · rw [show (doubleHitIndicator j₁ : (ι → κ) → ℝ) = 0 by
      ext w; exact doubleHitIndicator_of_card_lt_two hm2 j₁ w, covariance_zero_left]
  · push Not at hm2
    have hn2 : 2 ≤ n := by
      classical
      simpa [Finset.card_pair hjj] using Finset.card_le_univ ({j₁, j₂} : Finset κ)
    have hmono_prob := doubleHitProb_mono (by omega : 1 ≤ n - 1)
    set A : Set (ι → κ) := {w | 2 ≤ {i : ι | w i = j₁}.ncard}
    set B : Set (ι → κ) := {w | 2 ≤ {i : ι | w i = j₂}.ncard}
    set S : ℕ → Set (ι → κ) := fun r ↦ {w | {i : ι | w i = j₁}.ncard = r}
    have hdisj_all : ∀ I : Finset ℕ, (I : Set ℕ).PairwiseDisjoint S := fun _ _ _ _ _ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hdisj_inter : ∀ I : Finset ℕ, (I : Set ℕ).PairwiseDisjoint (fun r ↦ S r ∩ B) :=
      fun _ _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    have hA_eq : A = ⋃ r ∈ Finset.Ico 2 (m + 1), S r := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Ico, A, S]
      refine ⟨fun hw ↦ ⟨_, ⟨hw, Nat.lt_succ_of_le ?_⟩, rfl⟩, fun ⟨r, ⟨hr2, _⟩, hwr⟩ ↦ hwr ▸ hr2⟩
      exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
    have hAc_eq : Aᶜ = ⋃ r ∈ Finset.Ico 0 2, S r := by
      ext w; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_iUnion,
        Finset.mem_Ico, zero_le, true_and, A, S]
      exact ⟨fun hw ↦ ⟨_, hw, rfl⟩, fun ⟨r, hr, hwr⟩ ↦ hwr ▸ hr⟩
    set p₀ := doubleHitProb (n - 1) (m - 2)
    have hupper_AB : μ.real (A ∩ B) ≤ p₀ * μ.real A := by
      rw [hA_eq, Set.iUnion₂_inter, measureReal_biUnion_finset_disjoint μ _ _
          (fun _ _ ↦ (Set.toFinite _).measurableSet) (hdisj_inter _),
        measureReal_biUnion_finset_disjoint μ _ _
          (fun _ _ ↦ (Set.toFinite _).measurableSet) (hdisj_all _), Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [uniformOn_fiber_inter_doubleHit_real hjj r, mul_comm p₀]
      exact mul_le_mul_of_nonneg_left
        (hmono_prob (by have := (Finset.mem_Ico.mp hr).1; omega)) measureReal_nonneg
    have hlower_AcB : p₀ * μ.real Aᶜ ≤ μ.real (Aᶜ ∩ B) := by
      rw [hAc_eq, Set.iUnion₂_inter, measureReal_biUnion_finset_disjoint μ _ _
          (fun _ _ ↦ (Set.toFinite _).measurableSet) (hdisj_inter _),
        measureReal_biUnion_finset_disjoint μ _ _
          (fun _ _ ↦ (Set.toFinite _).measurableSet) (hdisj_all _), Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [uniformOn_fiber_inter_doubleHit_real hjj r, mul_comm p₀]
      exact mul_le_mul_of_nonneg_left
        (hmono_prob (by have := (Finset.mem_Ico.mp hr).2; omega)) measureReal_nonneg
    have hA_meas : MeasurableSet A := (Set.toFinite A).measurableSet
    have hB_meas : MeasurableSet B := (Set.toFinite B).measurableSet
    have hA_compl : μ.real A + μ.real Aᶜ = 1 := by rw [probReal_compl_eq_one_sub hA_meas]; ring
    have hB_part : μ.real (A ∩ B) + μ.real (Aᶜ ∩ B) = μ.real B := by
      have hunion : (A ∩ B) ∪ (Aᶜ ∩ B) = B := by
        ext w; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
      have hdisj : Disjoint (A ∩ B) (Aᶜ ∩ B) :=
        Set.disjoint_left.mpr fun _ hw1 hw2 ↦ hw2.1 hw1.1
      rw [← measureReal_union hdisj (hA_meas.compl.inter hB_meas), hunion]
    have hprod_ineq : μ.real (A ∩ B) ≤ μ.real A * μ.real B := by
      have h1 := mul_le_mul_of_nonneg_right hupper_AB (measureReal_nonneg (μ := μ) (s := Aᶜ))
      have h2 := mul_le_mul_of_nonneg_right hlower_AcB (measureReal_nonneg (μ := μ) (s := A))
      have hchain : μ.real (A ∩ B) * μ.real Aᶜ ≤ μ.real (Aᶜ ∩ B) * μ.real A :=
        h1.trans ((by ring : (p₀ * μ.real A) * μ.real Aᶜ = (p₀ * μ.real Aᶜ) * μ.real A).trans_le h2)
      have hcalc : μ.real (A ∩ B) - μ.real A * μ.real B =
          μ.real (A ∩ B) * μ.real Aᶜ - μ.real (Aᶜ ∩ B) * μ.real A := by
        have hLHS : μ.real (A ∩ B) - μ.real A * μ.real B =
            μ.real (A ∩ B) * (μ.real A + μ.real Aᶜ) -
              μ.real A * (μ.real (A ∩ B) + μ.real (Aᶜ ∩ B)) := by rw [hA_compl, hB_part, mul_one]
        linarith
      linarith
    set X := (doubleHitIndicator j₁ : (ι → κ) → ℝ)
    set Y := (doubleHitIndicator j₂ : (ι → κ) → ℝ)
    have hmul : X * Y = Set.indicator (A ∩ B) (fun _ : ι → κ ↦ (1 : ℝ)) := by
      classical
      ext w
      change doubleHitIndicator j₁ w * doubleHitIndicator j₂ w =
        Set.indicator (A ∩ B) (fun _ : ι → κ ↦ (1 : ℝ)) w
      by_cases hwA : w ∈ A <;> by_cases hwB : w ∈ B
      · have hAB : w ∈ A ∩ B := ⟨hwA, hwB⟩
        rw [(doubleHitIndicator_eq_one_iff j₁ w).mpr hwA,
          (doubleHitIndicator_eq_one_iff j₂ w).mpr hwB, Set.indicator_of_mem hAB, mul_one]
      · have hAB : w ∉ A ∩ B := fun h ↦ hwB h.2
        rw [(doubleHitIndicator_eq_one_iff j₁ w).mpr hwA,
          (doubleHitIndicator_eq_zero_iff j₂ w).mpr (not_le.mp hwB),
          Set.indicator_of_notMem hAB, mul_zero]
      · have hAB : w ∉ A ∩ B := fun h ↦ hwA h.1
        rw [(doubleHitIndicator_eq_zero_iff j₁ w).mpr (not_le.mp hwA),
          Set.indicator_of_notMem hAB, zero_mul]
      · have hAB : w ∉ A ∩ B := fun h ↦ hwA h.1
        rw [(doubleHitIndicator_eq_zero_iff j₁ w).mpr (not_le.mp hwA),
          Set.indicator_of_notMem hAB, zero_mul]
    rw [covariance_eq_sub (memLp_two_uniformOn_local X) (memLp_two_uniformOn_local Y),
      hmul, integral_indicator_const _ (hA_meas.inter hB_meas), smul_eq_mul, mul_one,
      integral_doubleHitIndicator_uniformOn j₁, integral_doubleHitIndicator_uniformOn j₂]
    have hprod_val : μ.real A * μ.real B = doubleHitProb n m * doubleHitProb n m := by
      rw [uniformOn_doubleHit_real j₁, uniformOn_doubleHit_real j₂]
    change μ.real (A ∩ B) - doubleHitProb n m * doubleHitProb n m ≤ 0
    linarith

section VarianceBase

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- Negative-covariance variance upper bound for `doubleHitCount`:
`Var(doubleHitCount) ≤ |κ| * doubleHitProb |κ| |ι| * (1 - doubleHitProb |κ| |ι|)`. -/
theorem variance_doubleHitCount_uniformOn_le :
    variance (fun w : ι → κ ↦ (doubleHitCount w : ℝ)) (uniformOn (Set.univ : Set (ι → κ))) ≤
      (Fintype.card κ : ℝ) * doubleHitProb (Fintype.card κ) (Fintype.card ι) *
        (1 - doubleHitProb (Fintype.card κ) (Fintype.card ι)) := by
  classical
  set μ := uniformOn (Set.univ : Set (ι → κ))
  set X : κ → (ι → κ) → ℝ := fun j ↦ doubleHitIndicator j
  rw [show (fun w : ι → κ ↦ (doubleHitCount w : ℝ)) = fun w ↦ ∑ j : κ, X j w by
      ext w; exact doubleHitCount_cast_eq_sum_indicator w,
    variance_fun_sum (fun j ↦ memLp_two_uniformOn_local (X j))]
  have hsplit : ∑ j : κ, ∑ j' : κ, covariance (X j) (X j') μ =
      (∑ j : κ, covariance (X j) (X j) μ) +
        ∑ j : κ, ∑ j' ∈ Finset.univ.erase j, covariance (X j) (X j') μ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦
      (Finset.add_sum_erase Finset.univ (fun j' ↦ covariance (X j) (X j') μ)
        (Finset.mem_univ j)).symm
  have hdiag : ∑ j : κ, covariance (X j) (X j) μ =
      (Fintype.card κ : ℝ) * doubleHitProb (Fintype.card κ) (Fintype.card ι) *
        (1 - doubleHitProb (Fintype.card κ) (Fintype.card ι)) := by
    have hterm : ∀ j : κ, covariance (X j) (X j) μ =
        doubleHitProb (Fintype.card κ) (Fintype.card ι) *
          (1 - doubleHitProb (Fintype.card κ) (Fintype.card ι)) := fun j ↦ by
      rw [covariance_self (memLp_two_uniformOn_local (X j)).aemeasurable,
        variance_doubleHitIndicator_uniformOn j]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_assoc]
  have hoff : ∑ j : κ, ∑ j' ∈ Finset.univ.erase j, covariance (X j) (X j') μ ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ Finset.sum_nonpos fun j' hj' ↦
      covariance_doubleHitIndicator_nonpos (Finset.ne_of_mem_erase hj').symm
  linarith

end VarianceBase

/-- Self-bounding variance inequality for `doubleHitCount`:
`Var(doubleHitCount) ≤ ∫ w, (doubleHitCount w : ℝ) ∂(uniformOn Set.univ)`. -/
theorem variance_doubleHitCount_uniformOn_le_integral {ι κ : Type*} [Finite ι] [Finite κ]
    [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] :
    variance (fun w : ι → κ ↦ (doubleHitCount w : ℝ)) (uniformOn (Set.univ : Set (ι → κ))) ≤
      ∫ w : ι → κ, (doubleHitCount w : ℝ) ∂(uniformOn (Set.univ : Set (ι → κ))) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype κ := Fintype.ofFinite κ
  set p := doubleHitProb (Fintype.card κ) (Fintype.card ι)
  have hp0 : 0 ≤ p := doubleHitProb_nonneg Fintype.card_pos _
  refine variance_doubleHitCount_uniformOn_le.trans ?_
  rw [integral_doubleHitCount_uniformOn]
  simpa using mul_le_mul_of_nonneg_left (by linarith : 1 - p ≤ 1)
    (mul_nonneg (Nat.cast_nonneg (Fintype.card κ)) hp0)

/-- Unconditional codomain-size variance bound: `Var(doubleHitCount) ≤ |κ|`. -/
theorem variance_doubleHitCount_uniformOn_le_card_codomain {ι κ : Type*} [Finite ι] [Fintype κ]
    [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] :
    variance (fun w : ι → κ ↦ (doubleHitCount w : ℝ)) (uniformOn (Set.univ : Set (ι → κ))) ≤
      (Fintype.card κ : ℝ) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine variance_doubleHitCount_uniformOn_le_integral.trans ?_
  rw [integral_doubleHitCount_uniformOn]
  simpa using mul_le_mul_of_nonneg_left
    (doubleHitProb_le_one Fintype.card_pos (Fintype.card ι)) (Nat.cast_nonneg (Fintype.card κ))

section VarianceAndChebyshev

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- Quadratic sample-size variance bound: `Var(doubleHitCount) ≤ |ι| ^ 2 / (2 * |κ|)`. -/
theorem variance_doubleHitCount_uniformOn_le_sq_div_two :
    variance (fun w : ι → κ ↦ (doubleHitCount w : ℝ)) (uniformOn (Set.univ : Set (ι → κ))) ≤
      (Fintype.card ι : ℝ) ^ 2 / (2 * (Fintype.card κ : ℝ)) := by
  refine variance_doubleHitCount_uniformOn_le_integral.trans ?_
  rw [integral_doubleHitCount_uniformOn]
  exact mul_doubleHitProb_le_sq_div_two Fintype.card_pos _

/-- Chebyshev deviation bound for `doubleHitCount` around its exact mean under `uniformOn Set.univ`:
for any `t > 0`, `ℙ(|T - 𝔼[T]| ≥ t) ≤ 𝔼[T] / t ^ 2`. -/
theorem uniformOn_doubleHitCount_sub_mean_ge_le {t : ℝ} (ht : 0 < t) :
    (uniformOn (Set.univ : Set (ι → κ))).real
        {w | t ≤ |(doubleHitCount w : ℝ) -
          (Fintype.card κ : ℝ) * doubleHitProb (Fintype.card κ) (Fintype.card ι)|} ≤
      ((Fintype.card κ : ℝ) * doubleHitProb (Fintype.card κ) (Fintype.card ι)) / t ^ 2 := by
  set μ := uniformOn (Set.univ : Set (ι → κ))
  set X : (ι → κ) → ℝ := fun w ↦ (doubleHitCount w : ℝ)
  have hcheb := meas_ge_le_variance_div_sq (μ := μ) (memLp_two_uniformOn_local X) ht
  rw [integral_doubleHitCount_uniformOn] at hcheb
  have hreal : μ.real {w | t ≤ |X w -
      (Fintype.card κ : ℝ) * doubleHitProb (Fintype.card κ) (Fintype.card ι)|} ≤
      variance X μ / t ^ 2 := by
    rw [Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg t)))
  exact hreal.trans (div_le_div_of_nonneg_right
    (variance_doubleHitCount_uniformOn_le_integral.trans_eq integral_doubleHitCount_uniformOn)
    (sq_nonneg t))

end VarianceAndChebyshev

/-! ### Prefix/Injection Monotonicity, Linear and Square-Root Lower Tails, and Transfers -/

/-- Precomposing with an injection `f : ι' → ι` pushes `uniformOn Set.univ` on `ι → κ` forward to
`uniformOn Set.univ` on `ι' → κ`. -/
theorem map_comp_injective_uniformOn_univ {ι ι' κ : Type*} [Finite ι] [Finite ι'] [Finite κ]
    [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {f : ι' → ι} (hf : Function.Injective f) :
    (uniformOn (Set.univ : Set (ι → κ))).map (fun w : ι → κ ↦ w ∘ f) =
      uniformOn (Set.univ : Set (ι' → κ)) :=
  map_eq_uniformOn_univ_of_iIndepFun
    (fun i' ↦ (measurable_pi_apply (f i')).aemeasurable)
    (iIndepFun_eval_uniformOn_univ.precomp hf)
    (fun i' ↦ map_eval_uniformOn_univ (f i'))

/-- Sample-size monotonicity for lower-tail probabilities of `doubleHitCount`: if `|ι'| ≤ |ι|`,
then `ℙ(doubleHitCount < t)` on `ι → κ` is at most `ℙ(doubleHitCount < t)` on `ι' → κ`. -/
theorem uniformOn_doubleHitCount_lt_le_of_card_le {ι ι' κ : Type*}
    [Fintype ι] [Fintype ι'] [Finite κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (hcard : Fintype.card ι' ≤ Fintype.card ι) (t : ℝ) :
    (uniformOn (Set.univ : Set (ι → κ))).real {w | (doubleHitCount w : ℝ) < t} ≤
      (uniformOn (Set.univ : Set (ι' → κ))).real {w' | (doubleHitCount w' : ℝ) < t} := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  set S' : Set (ι' → κ) := {w' | (doubleHitCount w' : ℝ) < t}
  have hsub : {w : ι → κ | (doubleHitCount w : ℝ) < t} ⊆ (fun w : ι → κ ↦ w ∘ f) ⁻¹' S' :=
    fun w hw ↦ (Nat.cast_le (α := ℝ).mpr
      (doubleHitCount_comp_injective_le w f.injective)).trans_lt hw
  refine (measureReal_mono hsub).trans_eq ?_
  rw [Measure.real_def, Measure.real_def,
    ← Measure.map_apply (measurable_of_finite_pi_local _) (Set.toFinite S').measurableSet,
    map_comp_injective_uniformOn_univ f.injective]

/-- One-sided lower-tail Chebyshev bound for `doubleHitCount` under `uniformOn Set.univ`:
whenever `u < |κ| * doubleHitProb |κ| |ι|`,
`ℙ(doubleHitCount < u) ≤ (|κ| * doubleHitProb |κ| |ι|) / (|κ| * doubleHitProb |κ| |ι| - u) ^ 2`. -/
theorem uniformOn_doubleHitCount_lt_le_div_sq {ι κ : Type*}
    [Fintype ι] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {u : ℝ} (hu : u < (Fintype.card κ : ℝ) * doubleHitProb (Fintype.card κ) (Fintype.card ι)) :
    (uniformOn (Set.univ : Set (ι → κ))).real {w | (doubleHitCount w : ℝ) < u} ≤
      ((Fintype.card κ : ℝ) * doubleHitProb (Fintype.card κ) (Fintype.card ι)) /
        ((Fintype.card κ : ℝ) * doubleHitProb (Fintype.card κ) (Fintype.card ι) - u) ^ 2 := by
  set μ_val := (Fintype.card κ : ℝ) * doubleHitProb (Fintype.card κ) (Fintype.card ι)
  have hsub : {w : ι → κ | (doubleHitCount w : ℝ) < u} ⊆
      {w : ι → κ | μ_val - u ≤ |(doubleHitCount w : ℝ) - μ_val|} := fun w hw ↦ by
    change μ_val - u ≤ |(doubleHitCount w : ℝ) - μ_val|
    have hw' : (doubleHitCount w : ℝ) < u := hw
    rw [abs_of_neg (by linarith)]; linarith
  exact (measureReal_mono hsub).trans (uniformOn_doubleHitCount_sub_mean_ge_le (sub_pos.mpr hu))

/-- Positivity of the asymptotic Poisson double-hit probability `1 - (1 + Δ) * exp (-Δ)` for every
`Δ > 0`. -/
theorem one_sub_one_add_mul_exp_neg_pos {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < 1 - (1 + Δ) * Real.exp (-Δ) := by
  have h1 : 1 + Δ + Δ ^ 2 / 2 ≤ Real.exp Δ := Real.quadratic_le_exp_of_nonneg hΔ.le
  have hmul : (1 + Δ) * Real.exp (-Δ) < Real.exp Δ * Real.exp (-Δ) :=
    mul_lt_mul_of_pos_right (by nlinarith) (Real.exp_pos (-Δ))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

/-- Asymptotic Poisson limit of `doubleHitProb n k` when `k / n → Δ` as `n → ∞`. -/
theorem tendsto_doubleHitProb_of_div_tendsto {k : ℕ → ℕ} {Δ : ℝ}
    (hk : Filter.Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) Filter.atTop (nhds Δ)) :
    Filter.Tendsto (fun n : ℕ ↦ doubleHitProb n (k n))
      Filter.atTop (nhds (1 - (1 + Δ) * Real.exp (-Δ))) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hpow_lim : ∀ s : ℕ → ℕ,
      Filter.Tendsto (fun n : ℕ ↦ (s n : ℝ) / (n : ℝ)) Filter.atTop (nhds Δ) →
      Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) ^ (s n))
        Filter.atTop (nhds (Real.exp (-Δ))) := fun s hs ↦ by
    have hupper := Real.continuous_exp.continuousAt.tendsto.comp hs.neg
    have hlower : Filter.Tendsto
        (fun n : ℕ ↦ Real.exp (-((s n : ℝ) / (n : ℝ)) - ((s n : ℝ) / (n : ℝ)) * (1 / (n : ℝ))))
        Filter.atTop (nhds (Real.exp (-Δ))) := by
      have harg := hs.neg.sub (hs.mul hinv)
      rw [mul_zero, sub_zero] at harg
      exact Real.continuous_exp.continuousAt.tendsto.comp harg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
      have hx1 : 1 / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hnpos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hexp_step : Real.exp (-(1 / (n : ℝ)) - (1 / (n : ℝ)) ^ 2) ≤ 1 - 1 / (n : ℝ) :=
        (Real.exp_le_exp.mpr (neg_sub_sq_le_log_one_sub (by positivity) hx1)).trans_eq
          (Real.exp_log (by linarith))
      calc
        Real.exp (-((s n : ℝ) / (n : ℝ)) - ((s n : ℝ) / (n : ℝ)) * (1 / (n : ℝ)))
            = (Real.exp (-(1 / (n : ℝ)) - (1 / (n : ℝ)) ^ 2)) ^ (s n) := by
              rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ (1 - 1 / (n : ℝ)) ^ (s n) := pow_le_pow_left₀ (Real.exp_pos _).le hexp_step (s n)
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
      have hbase0 : 0 ≤ 1 - 1 / (n : ℝ) := by rw [sub_nonneg, div_le_one hnpos]; exact hnR
      have hexp_step : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by
        linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]
      exact (pow_le_pow_left₀ hbase0 hexp_step (s n)).trans_eq
        (by rw [← Real.exp_natCast_mul]; congr 1; ring)
  have hk_sub_low : Filter.Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) - (1 : ℝ) / (n : ℝ))
      Filter.atTop (nhds Δ) := by
    simpa [sub_zero] using hk.sub hinv
  have hk_sub : Filter.Tendsto (fun n : ℕ ↦ ((k n - 1 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds Δ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hk_sub_low hk ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ hnpos.le
      rcases k n with _ | m <;> simp
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le (k n) 1) hnpos.le
  have hlim :
      Filter.Tendsto
        (fun n : ℕ ↦ (1 : ℝ) - ((1 - 1 / (n : ℝ)) ^ (k n) +
          ((k n : ℝ) / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ (k n - 1)))
        Filter.atTop (nhds (1 - (Real.exp (-Δ) + Δ * Real.exp (-Δ)))) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((hpow_lim k hk).add (hk.mul (hpow_lim (fun n ↦ k n - 1) hk_sub)))
  rwa [show (1 : ℝ) - (Real.exp (-Δ) + Δ * Real.exp (-Δ)) = 1 - (1 + Δ) * Real.exp (-Δ) by ring]
    at hlim

/-- Explicit linear-regime lower-tail concentration for `doubleHitCount`: for every `Δ > 0`, taking
`ε = (1 - (1 + Δ) * exp (-Δ)) / 2 > 0`, there exists `r > 0` such that for all finite types `ι, κ`
with `[Nonempty κ]` and `Δ * |κ| ≤ |ι|`,
`ℙ(doubleHitCount < ε * |κ|) ≤ r / |κ|`. -/
theorem exists_uniformOn_doubleHitCount_lt_linear_le {Δ : ℝ} (hΔ : 0 < Δ) :
    let ε := (1 - (1 + Δ) * Real.exp (-Δ)) / 2
    0 < ε ∧ ∃ r > 0, ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
      [MeasurableSpace κ] [MeasurableSingletonClass κ],
      Δ * (Fintype.card κ : ℝ) ≤ (Fintype.card ι : ℝ) →
        (uniformOn (Set.univ : Set (ι → κ))).real
          {w | (doubleHitCount w : ℝ) < ε * (Fintype.card κ : ℝ)} ≤
            r / (Fintype.card κ : ℝ) := by
  dsimp only
  set ε : ℝ := (1 - (1 + Δ) * Real.exp (-Δ)) / 2 with hε_def
  have hpos2 : 0 < 1 - (1 + Δ) * Real.exp (-Δ) := one_sub_one_add_mul_exp_neg_pos hΔ
  have h2ε : 1 - (1 + Δ) * Real.exp (-Δ) = 2 * ε := by rw [hε_def]; ring
  have hε : 0 < ε := by linarith
  refine ⟨hε, ?_⟩
  have hfloor_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (Nat.floor (Δ * (n : ℝ)) : ℝ) / (n : ℝ))
        Filter.atTop (nhds Δ) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hlow : Filter.Tendsto (fun n : ℕ ↦ Δ - (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds Δ) := by
      simpa [sub_zero] using (tendsto_const_nhds (x := Δ)).sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hgt : Δ * (n : ℝ) - 1 < (Nat.floor (Δ * (n : ℝ)) : ℝ) := by
        linarith [Nat.lt_floor_add_one (Δ * (n : ℝ))]
      rw [show Δ - (1 : ℝ) / (n : ℝ) = (Δ * (n : ℝ) - 1) / (n : ℝ) by field_simp [hnpos.ne']]
      exact div_le_div_of_nonneg_right hgt.le hnpos.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      exact (div_le_iff₀ hnpos).mpr (Nat.floor_le (by positivity))
  have hprob_lim := tendsto_doubleHitProb_of_div_tendsto hfloor_tendsto
  rw [h2ε] at hprob_lim
  have hlt_lim : (3 / 2 : ℝ) * ε < 2 * ε := by linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hprob_lim.eventually (Ici_mem_nhds hlt_lim))
  set r : ℝ := max (4 / ε ^ 2) (max (N₀ : ℝ) 1)
  refine ⟨r, lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 / ε ^ 2) (le_max_left _ _), ?_⟩
  intro ι κ _ _ _ _ _ hmn
  set n := Fintype.card κ; set m := Fintype.card ι
  have hn_pos : 0 < n := Fintype.card_pos
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (ι → κ))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  by_cases hnN : N₀ ≤ n
  · set m₀ := Nat.floor (Δ * (n : ℝ))
    have hm₀_le : m₀ ≤ m := Nat.floor_le_of_le hmn
    have hp_ge : (3 / 2 : ℝ) * ε ≤ doubleHitProb n m₀ := hN₀ n hnN
    have hu : ε * (n : ℝ) < (n : ℝ) * doubleHitProb n m₀ := by nlinarith
    have hmono := uniformOn_doubleHitCount_lt_le_of_card_le
      (ι := ι) (ι' := Fin m₀) (κ := κ) (by simpa using hm₀_le) (ε * (n : ℝ))
    have hcheb := uniformOn_doubleHitCount_lt_le_div_sq
      (ι := Fin m₀) (κ := κ) (u := ε * (n : ℝ)) (by simpa using hu)
    simp only [Fintype.card_fin] at hcheb
    have hnum_le : (n : ℝ) * doubleHitProb n m₀ ≤ (n : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left (doubleHitProb_le_one hn_pos m₀) hnpos.le
    have hgap : (ε * (n : ℝ) / 2) ^ 2 ≤ ((n : ℝ) * doubleHitProb n m₀ - ε * (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    calc
      (uniformOn (Set.univ : Set (ι → κ))).real {w | (doubleHitCount w : ℝ) < ε * (n : ℝ)}
          ≤ ((n : ℝ) * doubleHitProb n m₀) /
              ((n : ℝ) * doubleHitProb n m₀ - ε * (n : ℝ)) ^ 2 := hmono.trans hcheb
      _ ≤ (n : ℝ) / (ε * (n : ℝ) / 2) ^ 2 :=
        (div_le_div_of_nonneg_right hnum_le (sq_nonneg _)).trans
          (div_le_div_of_nonneg_left hnpos.le (by positivity) hgap)
      _ = (4 / ε ^ 2) / (n : ℝ) := by field_simp [hε.ne', hnpos.ne']; ring
      _ ≤ r / (n : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) hnpos.le
  · have hn_lt : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hnN).le
    have hr_ge : (n : ℝ) ≤ r :=
      hn_lt.trans ((le_max_left (N₀ : ℝ) 1).trans (le_max_right _ _))
    exact measureReal_le_one.trans ((one_le_div hnpos).mpr hr_ge)

/-- Canonical `Fin m → Fin n` specialization of the linear-regime lower-tail bound: for every
`Δ > 0`, there exist `ε > 0` and `r > 0` such that for all `m n : ℕ` with `1 ≤ n` and
`Δ * n ≤ m`, `ℙ(doubleHitCount < ε * n) ≤ r / n`. -/
theorem exists_doubleHitCount_lt_linear_le {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ ε > 0, ∃ r > 0, ∀ {m n : ℕ}, 1 ≤ n → Δ * (n : ℝ) ≤ (m : ℝ) →
      (uniformOn (Set.univ : Set (Fin m → Fin n))).real
        {w | (doubleHitCount w : ℝ) < ε * (n : ℝ)} ≤ r / (n : ℝ) := by
  obtain ⟨hε, r, hr, hbound⟩ := exists_uniformOn_doubleHitCount_lt_linear_le hΔ
  refine ⟨_, hε, r, hr, fun {m n} hn hmn ↦ ?_⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa [Fintype.card_fin] using hbound (ι := Fin m) (κ := Fin n) (by simpa using hmn)

/-- Square-root regime lower-tail concentration for `doubleHitCount`: for every `C > 0` and any
finite types `ι, κ` with `[Nonempty κ]`, `12 * C ^ 2 ≤ |κ|`, and `C * √|κ| ≤ |ι|`,
`ℙ(doubleHitCount < C ^ 2 / 4) ≤ 48 / C ^ 2`. -/
theorem uniformOn_doubleHitCount_lt_sq_div_four_le {ι κ : Type*}
    [Fintype ι] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {C : ℝ} (hC : 0 < C)
    (hn : 12 * C ^ 2 ≤ (Fintype.card κ : ℝ))
    (hm : C * Real.sqrt (Fintype.card κ : ℝ) ≤ (Fintype.card ι : ℝ)) :
    (uniformOn (Set.univ : Set (ι → κ))).real {w | (doubleHitCount w : ℝ) < C ^ 2 / 4} ≤
      48 / C ^ 2 := by
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (ι → κ))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  by_cases hC48 : C ^ 2 ≤ 48
  · exact measureReal_le_one.trans ((one_le_div (sq_pos_of_pos hC)).mpr hC48)
  · push Not at hC48
    set n := Fintype.card κ; set m := Fintype.card ι
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
    set m₀ := Nat.ceil (C * Real.sqrt (n : ℝ))
    have hm₀_le_m : m₀ ≤ m := Nat.ceil_le.mpr hm
    have hm₀_ge : C * Real.sqrt (n : ℝ) ≤ (m₀ : ℝ) := Nat.le_ceil _
    have hm₀_lt : (m₀ : ℝ) < C * Real.sqrt (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hn_gt_576 : (576 : ℝ) < (n : ℝ) := by nlinarith
    have hsqrt_gt_24 : (24 : ℝ) < Real.sqrt (n : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; linarith
    have hm₀_ge_6 : 6 ≤ m₀ := by
      have : (6 : ℝ) < (m₀ : ℝ) := by nlinarith
      exact_mod_cast this.le
    have h10m₀ : 10 * m₀ ≤ 3 * n := by
      have h1 : C * Real.sqrt (n : ℝ) ≤ (n : ℝ) / (2 * Real.sqrt 3) := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [mul_pow, Real.sq_sqrt hnpos.le, div_pow, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        nlinarith
      have hsqrt3 : (1.73 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have h2 : (n : ℝ) / (2 * Real.sqrt 3) < (29 : ℝ) / 100 * (n : ℝ) := by
        rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.sqrt 3)]; nlinarith
      exact (Nat.cast_lt (α := ℝ).mp (by push_cast; linarith : ((10 * m₀ : ℕ) : ℝ) <
        ((3 * n : ℕ) : ℝ))).le
    have hmean_ge : C ^ 2 / 3 ≤ (n : ℝ) * doubleHitProb n m₀ := by
      have hsq_ge : C ^ 2 * (n : ℝ) ≤ (m₀ : ℝ) ^ 2 := by
        rw [← Real.sq_sqrt hnpos.le, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hm₀_ge 2
      calc
        C ^ 2 / 3 = (C ^ 2 * (n : ℝ)) / (3 * (n : ℝ)) := by field_simp [hnpos.ne']
        _ ≤ (m₀ : ℝ) ^ 2 / (3 * (n : ℝ)) := div_le_div_of_nonneg_right hsq_ge (by positivity)
        _ ≤ (n : ℝ) * doubleHitProb n m₀ := sq_div_three_le_mul_doubleHitProb hm₀_ge_6 h10m₀
    set μ₀ := (n : ℝ) * doubleHitProb n m₀
    have hu : C ^ 2 / 4 < μ₀ := by nlinarith
    have hmono := uniformOn_doubleHitCount_lt_le_of_card_le
      (ι := ι) (ι' := Fin m₀) (κ := κ) (by simpa using hm₀_le_m) (C ^ 2 / 4)
    have hcheb := uniformOn_doubleHitCount_lt_le_div_sq
      (ι := Fin m₀) (κ := κ) (u := C ^ 2 / 4) (by simpa using hu)
    simp only [Fintype.card_fin] at hcheb
    have hfrac : μ₀ / (μ₀ - C ^ 2 / 4) ^ 2 ≤ 48 / C ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hu)) (sq_pos_of_pos hC)]
      nlinarith [show 48 * (μ₀ - C ^ 2 / 4) ^ 2 - μ₀ * C ^ 2 =
        (μ₀ - C ^ 2 / 3) * (48 * μ₀ - 9 * C ^ 2) by ring]
    exact hmono.trans (hcheb.trans hfrac)

/-- Corollary of `uniformOn_doubleHitCount_lt_sq_div_four_le` with constant `576 / C ^ 2`. -/
theorem uniformOn_doubleHitCount_lt_sq_div_four_le_576 {ι κ : Type*}
    [Fintype ι] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {C : ℝ} (hC : 0 < C)
    (hn : 12 * C ^ 2 ≤ (Fintype.card κ : ℝ))
    (hm : C * Real.sqrt (Fintype.card κ : ℝ) ≤ (Fintype.card ι : ℝ)) :
    (uniformOn (Set.univ : Set (ι → κ))).real {w | (doubleHitCount w : ℝ) < C ^ 2 / 4} ≤
      576 / C ^ 2 :=
  (uniformOn_doubleHitCount_lt_sq_div_four_le hC hn hm).trans
    (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg C))

/-! ### Pushforward and i.i.d. Uniform-Coordinate Transfer -/

/-- Transfer of the self-bounding variance inequality `Var(doubleHitCount) ≤ 𝔼[doubleHitCount]`
to any random sample `X : Ω → (ι → κ)` with law `uniformOn Set.univ`. -/
theorem variance_doubleHitCount_of_map_eq_uniformOn_le_integral {Ω ι κ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [Finite ι] [Finite κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] {X : Ω → ι → κ}
    (hmeas : AEMeasurable X P) (hmap : P.map X = uniformOn (Set.univ : Set (ι → κ))) :
    variance (fun ω ↦ (doubleHitCount (X ω) : ℝ)) P ≤ ∫ ω, (doubleHitCount (X ω) : ℝ) ∂P := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype κ := Fintype.ofFinite κ
  set g : (ι → κ) → ℝ := fun w ↦ (doubleHitCount w : ℝ)
  have hg := (measurable_of_finite_pi_local g).aestronglyMeasurable (μ := P.map X)
  have hg_comp : AEMeasurable (fun ω ↦ g (X ω)) P :=
    (measurable_of_finite_pi_local g).comp_aemeasurable hmeas
  have hvar : variance (fun ω ↦ g (X ω)) P = variance g (P.map X) := by
    rw [← covariance_self hg_comp, ← covariance_self hg.aemeasurable,
      covariance_map_fun hg hg hmeas]
  rw [hvar, ← integral_map hmeas hg, hmap]; exact variance_doubleHitCount_uniformOn_le_integral

/-- Transfer of any `doubleHitCount < t` event probability from `uniformOn Set.univ` to a random
sample `X : Ω → (ι → κ)` with `P.map X = uniformOn Set.univ`. -/
theorem measureReal_doubleHitCount_lt_of_map_eq_uniformOn {Ω ι κ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [Finite ι] [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] {X : Ω → ι → κ}
    (hmeas : AEMeasurable X P) (hmap : P.map X = uniformOn (Set.univ : Set (ι → κ))) (t : ℝ) :
    P.real {ω | (doubleHitCount (X ω) : ℝ) < t} =
      (uniformOn (Set.univ : Set (ι → κ))).real {w | (doubleHitCount w : ℝ) < t} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype κ := Fintype.ofFinite κ
  set S : Set (ι → κ) := {w | (doubleHitCount w : ℝ) < t}
  rw [show {ω : Ω | (doubleHitCount (X ω) : ℝ) < t} = X ⁻¹' S from rfl, Measure.real_def,
    ← Measure.map_apply_of_aemeasurable hmeas (Set.toFinite S).measurableSet, hmap,
    ← Measure.real_def]

section Pushforward

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [Fintype ι] [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- Transfer of the exact expectation of `doubleHitCount` to any random sample `X : Ω → (ι → κ)`
whose pushforward law is `uniformOn Set.univ`. -/
theorem integral_doubleHitCount_of_map_eq_uniformOn [Nonempty κ] {X : Ω → ι → κ}
    (hmeas : AEMeasurable X P) (hmap : P.map X = uniformOn (Set.univ : Set (ι → κ))) :
    ∫ ω, (doubleHitCount (X ω) : ℝ) ∂P =
      (Fintype.card κ : ℝ) * doubleHitProb (Fintype.card κ) (Fintype.card ι) := by
  have hg : AEStronglyMeasurable (fun w : ι → κ ↦ (doubleHitCount w : ℝ)) (P.map X) :=
    (measurable_of_finite_pi_local (fun w : ι → κ ↦ (doubleHitCount w : ℝ))).aestronglyMeasurable
  rw [← integral_map hmeas hg, hmap]; exact integral_doubleHitCount_uniformOn

/-- Linear-regime lower-tail bound transferred to general probability spaces via
`P.map X = uniformOn Set.univ`. -/
theorem exists_measureReal_doubleHitCount_lt_linear_le_of_map_eq_uniformOn {Δ : ℝ} (hΔ : 0 < Δ) :
    let ε := (1 - (1 + Δ) * Real.exp (-Δ)) / 2
    0 < ε ∧ ∃ r > 0, ∀ {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [Fintype ι] [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
      {X : Ω → ι → κ}, AEMeasurable X P → P.map X = uniformOn (Set.univ : Set (ι → κ)) →
      Δ * (Fintype.card κ : ℝ) ≤ (Fintype.card ι : ℝ) →
      P.real {ω | (doubleHitCount (X ω) : ℝ) < ε * (Fintype.card κ : ℝ)} ≤
        r / (Fintype.card κ : ℝ) := by
  obtain ⟨hε, r, hr, hbound⟩ := exists_uniformOn_doubleHitCount_lt_linear_le hΔ
  refine ⟨hε, r, hr, fun hmeas hmap hmn ↦ ?_⟩
  rw [measureReal_doubleHitCount_lt_of_map_eq_uniformOn hmeas hmap]; exact hbound hmn

/-- Square-root regime lower-tail bound `≤ 48 / C ^ 2` transferred to general probability spaces
via `P.map X = uniformOn Set.univ`. -/
theorem measureReal_doubleHitCount_lt_sq_div_four_le_of_map_eq_uniformOn [Nonempty κ]
    {X : Ω → ι → κ} (hmeas : AEMeasurable X P)
    (hmap : P.map X = uniformOn (Set.univ : Set (ι → κ))) {C : ℝ} (hC : 0 < C)
    (hn : 12 * C ^ 2 ≤ (Fintype.card κ : ℝ))
    (hm : C * Real.sqrt (Fintype.card κ : ℝ) ≤ (Fintype.card ι : ℝ)) :
    P.real {ω | (doubleHitCount (X ω) : ℝ) < C ^ 2 / 4} ≤ 48 / C ^ 2 := by
  rw [measureReal_doubleHitCount_lt_of_map_eq_uniformOn hmeas hmap]
  exact uniformOn_doubleHitCount_lt_sq_div_four_le hC hn hm

/-- Square-root regime lower-tail bound `≤ 48 / C ^ 2` for mutually independent uniformly
distributed coordinates `J : ι → Ω → κ`. -/
theorem measureReal_doubleHitCount_lt_sq_div_four_le_of_iIndepFun [Nonempty κ]
    {J : ι → Ω → κ} (hmeas : ∀ i : ι, AEMeasurable (J i) P) (hind : iIndepFun J P)
    (hlaw : ∀ i : ι, P.map (J i) = uniformOn (Set.univ : Set κ)) {C : ℝ} (hC : 0 < C)
    (hn : 12 * C ^ 2 ≤ (Fintype.card κ : ℝ))
    (hm : C * Real.sqrt (Fintype.card κ : ℝ) ≤ (Fintype.card ι : ℝ)) :
    P.real {ω | (doubleHitCount (fun i ↦ J i ω) : ℝ) < C ^ 2 / 4} ≤ 48 / C ^ 2 :=
  measureReal_doubleHitCount_lt_sq_div_four_le_of_map_eq_uniformOn
    (AEMeasurable.of_eval hmeas) (map_eq_uniformOn_univ_of_iIndepFun hmeas hind hlaw) hC hn hm

end Pushforward

/-! ### Sharpness Counterexample and Concrete Non-Vacuity Witnesses -/

section Witnesses

private lemma variance_const_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : ℝ) : variance (fun _ : Ω ↦ c) μ = 0 := by
  rw [← covariance_self aemeasurable_const, covariance_const_left]

/-- Hypothesis-sharpness counterexample for the square-root regime lower-tail bound when the
codomain size condition `12 * C ^ 2 ≤ n` is omitted: at `C = 25`, `n = 4`, and `m = 50`, one has
`m = C * √n`, yet `doubleHitCount w ≤ 4 < 25 ^ 2 / 4` deterministically, so
`ℙ(doubleHitCount < C ^ 2 / 4) = 1 > 576 / C ^ 2`. -/
theorem counterexample_doubleHitCount_sqrt_without_large_codomain :
    ((50 : ℕ) : ℝ) = (25 : ℝ) * Real.sqrt (4 : ℝ) ∧
      (uniformOn (Set.univ : Set (Fin 50 → Fin 4))).real
        {w | (doubleHitCount w : ℝ) < (25 : ℝ) ^ 2 / 4} = 1 ∧
      (576 : ℝ) / (25 : ℝ) ^ 2 < 1 := by
  have hsqrt : ((50 : ℕ) : ℝ) = (25 : ℝ) * Real.sqrt (4 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have huniv :
      {w : Fin 50 → Fin 4 | (doubleHitCount w : ℝ) < (25 : ℝ) ^ 2 / 4} = Set.univ := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hle : (doubleHitCount w : ℝ) ≤ 4 := by
      simpa [Fintype.card_fin] using (Nat.cast_le (α := ℝ).mpr (doubleHitCount_le_card_codomain w))
    linarith
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 50 → Fin 4))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  refine ⟨hsqrt, ?_, by norm_num⟩; rw [huniv, probReal_univ]

/-- Concrete exact evaluation witness on the nontrivial space `Fin 3 → Fin 2` (`m = 3` draws into
`n = 2` bins): every map hits exactly one bin at least twice (`doubleHitCount w = 1`),
`doubleHitProb 2 3 = 1 / 2`, the expected double-hit count is `1`, the variance is `0`, and the
two bin indicators have strictly negative covariance `-1 / 4`. -/
private theorem witness_doubleHitCount_fin3_fin2 :
    doubleHitProb 2 3 = 1 / 2 ∧ (∀ w : Fin 3 → Fin 2, doubleHitCount w = 1) ∧
      ∫ w : Fin 3 → Fin 2, (doubleHitCount w : ℝ)
        ∂(uniformOn (Set.univ : Set (Fin 3 → Fin 2))) = 1 ∧
      variance (fun w : Fin 3 → Fin 2 ↦ (doubleHitCount w : ℝ))
        (uniformOn (Set.univ : Set (Fin 3 → Fin 2))) = 0 ∧
      covariance (doubleHitIndicator (0 : Fin 2) : (Fin 3 → Fin 2) → ℝ)
        (doubleHitIndicator (1 : Fin 2))
        (uniformOn (Set.univ : Set (Fin 3 → Fin 2))) = -(1 / 4) := by
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 3 → Fin 2))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hp : doubleHitProb 2 3 = 1 / 2 := by rw [doubleHitProb_def]; norm_num
  have hall : ∀ w : Fin 3 → Fin 2, doubleHitCount w = 1 := fun w ↦ by
    have hle1 : 2 * doubleHitCount w ≤ 3 := by
      simpa [Fintype.card_fin] using two_mul_doubleHitCount_le_card_domain w
    have hpos : 0 < doubleHitCount w :=
      (doubleHitCount_pos_iff_not_injective w).mpr fun hinj ↦ by
        have hcard := Fintype.card_le_of_injective w hinj; simp [Fintype.card_fin] at hcard
    omega
  have hint : ∫ w : Fin 3 → Fin 2, (doubleHitCount w : ℝ)
      ∂(uniformOn (Set.univ : Set (Fin 3 → Fin 2))) = 1 := by
    rw [integral_doubleHitCount_uniformOn]; simp [Fintype.card_fin, hp]
  have hvar : variance (fun w : Fin 3 → Fin 2 ↦ (doubleHitCount w : ℝ))
      (uniformOn (Set.univ : Set (Fin 3 → Fin 2))) = 0 := by
    rw [show (fun w : Fin 3 → Fin 2 ↦ (doubleHitCount w : ℝ)) = fun _ ↦ (1 : ℝ) by
      ext w; simp [hall w], variance_const_prob]
  have hcov : covariance (doubleHitIndicator (0 : Fin 2) : (Fin 3 → Fin 2) → ℝ)
      (doubleHitIndicator (1 : Fin 2)) (uniformOn (Set.univ : Set (Fin 3 → Fin 2))) = -(1 / 4) := by
    set μ := uniformOn (Set.univ : Set (Fin 3 → Fin 2))
    set X0 := (doubleHitIndicator (0 : Fin 2) : (Fin 3 → Fin 2) → ℝ)
    set X1 := (doubleHitIndicator (1 : Fin 2) : (Fin 3 → Fin 2) → ℝ)
    have hsum1 : X0 + X1 = fun _ ↦ (1 : ℝ) := by
      ext w; have h := doubleHitCount_cast_eq_sum_indicator w
      rw [hall w, Nat.cast_one, Fin.sum_univ_two] at h; exact h.symm
    have hv0 : variance X0 μ = 1 / 4 := by
      rw [variance_doubleHitIndicator_uniformOn (0 : Fin 2)]; simp [Fintype.card_fin, hp]; norm_num
    have hv1 : variance X1 μ = 1 / 4 := by
      rw [variance_doubleHitIndicator_uniformOn (1 : Fin 2)]; simp [Fintype.card_fin, hp]; norm_num
    have hv_sum : variance (X0 + X1) μ = 0 := by rw [hsum1, variance_const_prob]
    rw [variance_add (memLp_two_uniformOn_local X0) (memLp_two_uniformOn_local X1), hv0, hv1]
      at hv_sum
    linarith
  exact ⟨hp, hall, hint, hvar, hcov⟩

end Witnesses

end

end PaperLib.ProbabilityTheory
