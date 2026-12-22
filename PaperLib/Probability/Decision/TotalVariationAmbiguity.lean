module

public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding

/-!
# Total-Variation Ambiguity Sets, Discrete CVaR Duality, and Worst-Case Distributions

This module formalizes finite-state total-variation ambiguity balls
(`ProbabilityTheory.tvAmbiguitySet`), assessment-restricted ambiguity sets
(`ProbabilityTheory.restrictedAmbiguitySet`) and their exact feasibility characterization, discrete
cumulative distribution functions (`ProbabilityTheory.finCdf`), finite-state Value-at-Risk
(`ProbabilityTheory.finVaR`) and Conditional Value-at-Risk (`ProbabilityTheory.finCVaR`) bridged to
`ProbabilityTheory.rvValueAtRisk` and `ProbabilityTheory.rvExpectedShortfall`, the coherent
total-variation risk functional (`ProbabilityTheory.tvRisk`), strong minimax representation
(Jiang–Guan 2018; Shapiro 2017; Rahimian–Bayraksan–Homem-de-Mello 2019, Proposition 3), primal
categories $\mathcal{A}_1, \mathcal{A}_2, \mathcal{A}_3, \mathcal{A}_4$
(`ProbabilityTheory.tvCat1`, `ProbabilityTheory.tvCat2`, `ProbabilityTheory.tvCat3`,
`ProbabilityTheory.tvCat4`), and the worst-case distribution characterization
(`ProbabilityTheory.tvWorstCaseSet`, Rahimian et al. 2019, Proposition 4).

## Main declarations

- `ProbabilityTheory.tvAmbiguitySet`, `ProbabilityTheory.finTvDist_eq_sum_max_sub`,
  `ProbabilityTheory.finTvDist_eq_sum_max_sub_symm`,
  `ProbabilityTheory.finTvDist_le_one_of_isProbDist`,
  `ProbabilityTheory.convex_tvAmbiguitySet`, `ProbabilityTheory.isCompact_tvAmbiguitySet`:
  finite-state total-variation ball, half-excess/deficit identities, convexity, and compactness.
- `ProbabilityTheory.restrictedAmbiguitySet`,
  `ProbabilityTheory.restrictedAmbiguitySet_tvAmbiguitySet_nonempty_iff`: assessment restriction
  removing a scenario set $S$ and exact feasibility characterization.
- `ProbabilityTheory.finCdf`, `ProbabilityTheory.finVaR`, `ProbabilityTheory.finCVaR`,
  `ProbabilityTheory.tvRisk`: discrete CDF, Value-at-Risk, CVaR with $0$/$1$ endpoint conventions,
  and total-variation risk functional.
- `ProbabilityTheory.isGreatest_sum_mul_tvAmbiguitySet`,
  `ProbabilityTheory.sSup_sum_mul_tvAmbiguitySet_eq_tvRisk`,
  `ProbabilityTheory.isCoherentRiskMeasure_tvRisk`: strong duality across $\gamma \in [0, 1]$ and
  coherence of `ProbabilityTheory.tvRisk`.
- `ProbabilityTheory.tvCat1`, `ProbabilityTheory.tvCat2`, `ProbabilityTheory.tvCat3`,
  `ProbabilityTheory.tvCat4`, `ProbabilityTheory.tvWorstCaseSet`,
  `ProbabilityTheory.mem_tvWorstCaseSet_iff_of_finVaR_lt`,
  `ProbabilityTheory.mem_tvWorstCaseSet_iff_of_finVaR_eq`: primal categories and worst-case
  distribution characterization.

## References

* Hamed Rahimian, Guzin Bayraksan, Tito Homem-de-Mello, *Effective Scenarios in Multistage
  Distributionally Robust Optimization with a Focus on Total Variation Distance*,
  arXiv:2109.06791 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace ProbabilityTheory

/-! ### Assessment restriction on general ambiguity sets -/

section RestrictedAmbiguity
variable {Ω : Type*}

/-- **Assessment restriction** of an ambiguity set `P : Set (Ω → ℝ)` removing scenarios in
`S : Set Ω` by forcing `p ω = 0` for all `ω ∈ S`. -/
def restrictedAmbiguitySet (P : Set (Ω → ℝ)) (S : Set Ω) : Set (Ω → ℝ) :=
  {p ∈ P | ∀ ω ∈ S, p ω = 0}

/-- Unfolding formula for `ProbabilityTheory.restrictedAmbiguitySet`. -/
lemma restrictedAmbiguitySet_def (P : Set (Ω → ℝ)) (S : Set Ω) :
    restrictedAmbiguitySet P S = {p ∈ P | ∀ ω ∈ S, p ω = 0} := rfl

/-- Membership characterization for `ProbabilityTheory.restrictedAmbiguitySet`. -/
@[simp, grind =] lemma mem_restrictedAmbiguitySet_iff {P : Set (Ω → ℝ)} {S : Set Ω} {p : Ω → ℝ} :
    p ∈ restrictedAmbiguitySet P S ↔ p ∈ P ∧ ∀ ω ∈ S, p ω = 0 := Iff.rfl

/-- Restricting by the empty scenario set leaves the ambiguity set unchanged. -/
@[simp] lemma restrictedAmbiguitySet_empty (P : Set (Ω → ℝ)) :
    restrictedAmbiguitySet P ∅ = P := by ext p; simp

/-- Any assessment-restricted ambiguity set is a subset of the original ambiguity set. -/
lemma restrictedAmbiguitySet_subset (P : Set (Ω → ℝ)) (S : Set Ω) :
    restrictedAmbiguitySet P S ⊆ P := fun _ hp ↦ hp.1

/-- `restrictedAmbiguitySet P` is antitone in the removed scenario set `S`. -/
lemma restrictedAmbiguitySet_antitone (P : Set (Ω → ℝ)) :
    Antitone (restrictedAmbiguitySet P) :=
  fun _ _ hS _ hp ↦ ⟨hp.1, fun ω hω ↦ hp.2 ω (hS hω)⟩

/-- Assessment restriction preserves convexity. -/
lemma convex_restrictedAmbiguitySet {P : Set (Ω → ℝ)} (hP : Convex ℝ P) (S : Set Ω) :
    Convex ℝ (restrictedAmbiguitySet P S) := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦
  ⟨hP hp₁.1 hp₂.1 ha hb hab, fun ω hω ↦ by simp [hp₁.2 ω hω, hp₂.2 ω hω]⟩

/-- Assessment restriction preserves closedness in `Ω → ℝ`. -/
lemma isClosed_restrictedAmbiguitySet {P : Set (Ω → ℝ)} (hP : IsClosed P) (S : Set Ω) :
    IsClosed (restrictedAmbiguitySet P S) := by
  have heq : restrictedAmbiguitySet P S = P ∩ ⋂ ω ∈ S, {p : Ω → ℝ | p ω = 0} := by ext p; simp
  rw [heq]
  exact hP.inter (isClosed_biInter fun ω _ ↦ isClosed_eq (continuous_apply ω) continuous_const)

/-- Assessment restriction preserves compactness in `Ω → ℝ`. -/
lemma isCompact_restrictedAmbiguitySet {P : Set (Ω → ℝ)} (hP : IsCompact P) (S : Set Ω) :
    IsCompact (restrictedAmbiguitySet P S) :=
  hP.of_isClosed_subset (isClosed_restrictedAmbiguitySet hP.isClosed S)
    (restrictedAmbiguitySet_subset P S)

end RestrictedAmbiguity

/-! ### Finite-state total-variation ambiguity balls -/

section TvAmbiguityBall
variable {Ω : Type*} [Fintype Ω]

/-- The finite-state **total-variation ambiguity ball** around `q : Ω → ℝ` of radius `γ : ℝ`,
consisting of all probability distributions `p : Ω → ℝ` satisfying `finTvDist p q ≤ γ`. -/
noncomputable def tvAmbiguitySet (q : Ω → ℝ) (γ : ℝ) : Set (Ω → ℝ) :=
  {p | IsProbDist p ∧ finTvDist p q ≤ γ}

/-- Unfolding formula for `ProbabilityTheory.tvAmbiguitySet`. -/
lemma tvAmbiguitySet_def (q : Ω → ℝ) (γ : ℝ) :
    tvAmbiguitySet q γ = {p | IsProbDist p ∧ finTvDist p q ≤ γ} := rfl

/-- Membership characterization for `ProbabilityTheory.tvAmbiguitySet`. -/
@[simp, grind =] lemma mem_tvAmbiguitySet_iff {q : Ω → ℝ} {γ : ℝ} {p : Ω → ℝ} :
    p ∈ tvAmbiguitySet q γ ↔ IsProbDist p ∧ finTvDist p q ≤ γ := Iff.rfl

/-- Monotonicity of `ProbabilityTheory.tvAmbiguitySet` in the radius `γ`. -/
lemma tvAmbiguitySet_mono {q : Ω → ℝ} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    tvAmbiguitySet q γ₁ ⊆ tvAmbiguitySet q γ₂ := fun _ hp ↦ ⟨hp.1, hp.2.trans hγ⟩

/-- Every probability distribution `q` belongs to its own total-variation ball of radius `γ ≥ 0`. -/
lemma self_mem_tvAmbiguitySet {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ} (hγ : 0 ≤ γ) :
    q ∈ tvAmbiguitySet q γ := ⟨hq, by simpa using hγ⟩

/-- For any probability distribution `q` and radius `γ ≥ 0`, `tvAmbiguitySet q γ` is nonempty. -/
lemma tvAmbiguitySet_nonempty {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ} (hγ : 0 ≤ γ) :
    (tvAmbiguitySet q γ).Nonempty := ⟨q, self_mem_tvAmbiguitySet hq hγ⟩

/-- For negative radius `γ < 0`, `tvAmbiguitySet q γ` is empty. -/
lemma tvAmbiguitySet_eq_empty_of_neg (q : Ω → ℝ) {γ : ℝ} (hγ : γ < 0) :
    tvAmbiguitySet q γ = ∅ := by
  ext p; simp only [mem_tvAmbiguitySet_iff, mem_empty_iff_false, iff_false, not_and, not_le]
  exact fun _ ↦ hγ.trans_le (finTvDist_nonneg p q)

/-- At radius `γ = 0`, the total-variation ball around a probability distribution `q` is `{q}`. -/
lemma tvAmbiguitySet_zero {q : Ω → ℝ} (hq : IsProbDist q) : tvAmbiguitySet q 0 = {q} := by
  ext p; simp only [mem_tvAmbiguitySet_iff, mem_singleton_iff]
  exact ⟨fun ⟨_, hle⟩ ↦ eq_of_finTvDist_le_zero hle, by rintro rfl; exact ⟨hq, by simp⟩⟩

/-- Half-excess identity: for probability distributions `p, q : Ω → ℝ`, `finTvDist p q` equals
`∑ ω, max (p ω - q ω) 0`. -/
theorem finTvDist_eq_sum_max_sub {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    finTvDist p q = ∑ ω : Ω, max (p ω - q ω) 0 := by
  have hdiff : ∑ ω : Ω, (max (p ω - q ω) 0 - max (q ω - p ω) 0) = 0 := by
    have hpt : ∀ ω : Ω, max (p ω - q ω) 0 - max (q ω - p ω) 0 = p ω - q ω := fun ω ↦ by
      rcases le_total (p ω) (q ω) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self]
  have heq : ∑ ω : Ω, max (q ω - p ω) 0 = ∑ ω : Ω, max (p ω - q ω) 0 := by
    rw [Finset.sum_sub_distrib] at hdiff; linarith
  have habs : ∑ ω : Ω, |p ω - q ω| = 2 * ∑ ω : Ω, max (p ω - q ω) 0 := by
    have hpt : ∀ ω : Ω, |p ω - q ω| = max (p ω - q ω) 0 + max (q ω - p ω) 0 := fun ω ↦ by
      rcases le_total (p ω) (q ω) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h),
          max_eq_left (sub_nonneg.mpr h), zero_add, neg_sub]
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h),
          max_eq_right (sub_nonpos.mpr h), add_zero]
    simp_rw [hpt, Finset.sum_add_distrib, heq, two_mul]
  rw [finTvDist_apply, habs]; ring

/-- Half-deficit identity: for probability distributions `p, q : Ω → ℝ`, `finTvDist p q` equals
`∑ ω, max (q ω - p ω) 0`. -/
theorem finTvDist_eq_sum_max_sub_symm {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    finTvDist p q = ∑ ω : Ω, max (q ω - p ω) 0 :=
  (finTvDist_comm p q).trans (finTvDist_eq_sum_max_sub hq hp)

/-- Normalized discrete TV distance between probability distributions is at most `1`. -/
theorem finTvDist_le_one_of_isProbDist {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) : finTvDist p q ≤ 1 := by
  rw [finTvDist_eq_sum_max_sub hp hq]
  exact (Finset.sum_le_sum fun ω _ ↦
    max_le (sub_le_self (p ω) (hq.nonneg ω)) (hp.nonneg ω)).trans_eq hp.sum_eq_one

/-- For radius `γ ≥ 1`, `tvAmbiguitySet q γ` contains all probability distributions on `Ω` whenever
`q` is a probability distribution. -/
theorem tvAmbiguitySet_of_one_le {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ} (hγ : 1 ≤ γ) :
    tvAmbiguitySet q γ = {p | IsProbDist p} := by
  ext p; simp only [mem_tvAmbiguitySet_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  exact fun hp ↦ (finTvDist_le_one_of_isProbDist hp hq).trans hγ

/-- `tvAmbiguitySet q γ` is convex in `Ω → ℝ`. -/
theorem convex_tvAmbiguitySet (q : Ω → ℝ) (γ : ℝ) : Convex ℝ (tvAmbiguitySet q γ) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  refine ⟨⟨fun ω ↦ add_nonneg (mul_nonneg ha (hp₁.1.nonneg ω)) (mul_nonneg hb (hp₂.1.nonneg ω)),
      ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp₁.1.sum_eq_one, hp₂.1.sum_eq_one, mul_one]; exact hab
  · rw [finTvDist_apply]
    have hpt : ∀ ω : Ω, |(a • p₁ + b • p₂) ω - q ω| ≤ a * |p₁ ω - q ω| + b * |p₂ ω - q ω| :=
      fun ω ↦ by
        have hlin : (a • p₁ + b • p₂) ω - q ω = a * (p₁ ω - q ω) + b * (p₂ ω - q ω) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc a * p₁ ω + b * p₂ ω - q ω = a * p₁ ω + b * p₂ ω - (a + b) * q ω := by
                rw [hab, one_mul]
            _ = a * (p₁ ω - q ω) + b * (p₂ ω - q ω) := by ring
        rw [hlin]
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    calc (1 / 2 : ℝ) * ∑ ω : Ω, |(a • p₁ + b • p₂) ω - q ω|
        ≤ (1 / 2 : ℝ) * ∑ ω : Ω, (a * |p₁ ω - q ω| + b * |p₂ ω - q ω|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hpt ω) (by norm_num)
      _ = a * finTvDist p₁ q + b * finTvDist p₂ q := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, finTvDist_apply,
            finTvDist_apply]; ring
      _ ≤ a * γ + b * γ :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁.2 ha) (mul_le_mul_of_nonneg_left hp₂.2 hb)
      _ = γ := by rw [← add_mul, hab, one_mul]

/-- `tvAmbiguitySet q γ` is closed in the product topology on `Ω → ℝ`. -/
theorem isClosed_tvAmbiguitySet (q : Ω → ℝ) (γ : ℝ) : IsClosed (tvAmbiguitySet q γ) := by
  have heq : tvAmbiguitySet q γ =
      (⋂ ω : Ω, {p : Ω → ℝ | 0 ≤ p ω}) ∩ {p : Ω → ℝ | ∑ ω : Ω, p ω = 1} ∩
        {p : Ω → ℝ | (1 / 2 : ℝ) * ∑ ω : Ω, |p ω - q ω| ≤ γ} := by
    ext p; simp [tvAmbiguitySet_def, isProbDist_iff, finTvDist_apply, and_assoc]
  rw [heq]
  exact ((isClosed_iInter fun ω ↦ isClosed_le continuous_const (continuous_apply ω)).inter
    (isClosed_eq (by fun_prop) continuous_const)).inter (isClosed_le (by fun_prop) continuous_const)

/-- `tvAmbiguitySet q γ` is compact in the product topology on `Ω → ℝ`. -/
theorem isCompact_tvAmbiguitySet (q : Ω → ℝ) (γ : ℝ) : IsCompact (tvAmbiguitySet q γ) :=
  (isCompact_univ_pi fun _ : Ω ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_tvAmbiguitySet q γ) fun _ hp ω _ ↦ hp.1.mem_Icc ω

/-- Exact feasibility characterization of `restrictedAmbiguitySet (tvAmbiguitySet q γ) S`: when
`q` is a probability distribution, removing `S` leaves a nonempty ambiguity set if and only if
`S` omits at least one scenario and carries nominal mass at most `γ`. -/
theorem restrictedAmbiguitySet_tvAmbiguitySet_nonempty_iff {q : Ω → ℝ} (hq : IsProbDist q)
    (γ : ℝ) (S : Set Ω) :
    (restrictedAmbiguitySet (tvAmbiguitySet q γ) S).Nonempty ↔
      (∃ ω, ω ∉ S) ∧ (∑ ω : Ω, S.indicator q ω) ≤ γ := by
  classical
  refine ⟨fun ⟨p, ⟨hp, htv⟩, hzero⟩ ↦ ?_, fun ⟨⟨ω₁, hω₁⟩, hmass⟩ ↦ ?_⟩
  · obtain ⟨ω₁, hpos⟩ := hp.exists_pos
    refine ⟨⟨ω₁, fun hmem ↦ hpos.ne' (hzero ω₁ hmem)⟩, ?_⟩
    rw [finTvDist_eq_sum_max_sub_symm hp hq] at htv
    refine (Finset.sum_le_sum fun ω _ ↦ ?_).trans htv
    by_cases hmem : ω ∈ S
    · simp [hmem, hzero ω hmem, max_eq_left (hq.nonneg ω)]
    · simp [hmem]
  · let m : ℝ := ∑ ω : Ω, S.indicator q ω
    have hm_nn : 0 ≤ m :=
      Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hq.nonneg _) _
    let p : Ω → ℝ := fun ω ↦ if ω ∈ S then 0 else if ω = ω₁ then q ω₁ + m else q ω
    have hp_nn : ∀ ω, 0 ≤ p ω := fun ω ↦ by
      dsimp only [p]; split_ifs
      · exact le_rfl
      · exact add_nonneg (hq.nonneg ω₁) hm_nn
      · exact hq.nonneg ω
    have hp_sum : ∑ ω : Ω, p ω = 1 := by
      have hdiff : ∀ ω : Ω, p ω - q ω = (if ω = ω₁ then m else 0) - S.indicator q ω := fun ω ↦ by
        dsimp only [p]; by_cases hmem : ω ∈ S
        · have hne : ω ≠ ω₁ := fun heq ↦ hω₁ (heq ▸ hmem); simp [hmem, hne]
        · by_cases heq : ω = ω₁
          · subst heq; simp [hω₁]
          · simp [hmem, heq]
      have hz : ∑ ω : Ω, (p ω - q ω) = 0 := by simp_rw [hdiff, Finset.sum_sub_distrib]; simp [m]
      rw [Finset.sum_sub_distrib, hq.sum_eq_one, sub_eq_zero] at hz; exact hz
    have hp : IsProbDist p := ⟨hp_nn, hp_sum⟩
    have htv : finTvDist p q ≤ γ := by
      rw [finTvDist_eq_sum_max_sub hp hq]
      have hle : ∀ ω : Ω, max (p ω - q ω) 0 ≤ if ω = ω₁ then m else 0 := fun ω ↦ by
        dsimp only [p]; by_cases hmem : ω ∈ S
        · have hne : ω ≠ ω₁ := fun heq ↦ hω₁ (heq ▸ hmem); simp [hmem, hne, hq.nonneg ω]
        · by_cases heq : ω = ω₁
          · subst heq; simp [hω₁, hm_nn]
          · simp [hmem, heq]
      exact (Finset.sum_le_sum fun ω _ ↦ hle ω).trans_eq (by simp [m]) |>.trans hmass
    exact ⟨p, ⟨hp, htv⟩, fun ω hmem ↦ by simp [p, hmem]⟩

/-- Singleton specialization of `restrictedAmbiguitySet_tvAmbiguitySet_nonempty_iff`. -/
theorem restrictedAmbiguitySet_tvAmbiguitySet_singleton_nonempty_iff {q : Ω → ℝ} (hq : IsProbDist q)
    (γ : ℝ) (ω₀ : Ω) :
    (restrictedAmbiguitySet (tvAmbiguitySet q γ) {ω₀}).Nonempty ↔
      (∃ ω, ω ≠ ω₀) ∧ q ω₀ ≤ γ := by
  classical
  have hsum : ∑ ω : Ω, ({ω₀} : Set Ω).indicator q ω = q ω₀ := by simp
  rw [restrictedAmbiguitySet_tvAmbiguitySet_nonempty_iff hq γ {ω₀}, hsum]; simp

end TvAmbiguityBall

/-! ### Discrete CDF, Value-at-Risk, CVaR, and strong TV risk duality -/

section DiscreteRiskRepresentation
variable {Ω : Type*} [Fintype Ω]

/-- Discrete cumulative distribution function of `Z : Ω → ℝ` under `q : Ω → ℝ` evaluated at
`η : ℝ`: `∑ ω with Z ω ≤ η, q ω`. -/
noncomputable def finCdf (q : Ω → ℝ) (Z : Ω → ℝ) (η : ℝ) : ℝ :=
  ∑ ω : Ω, {ω | Z ω ≤ η}.indicator q ω

/-- Unfolding formula for `ProbabilityTheory.finCdf`. -/
lemma finCdf_def (q Z : Ω → ℝ) (η : ℝ) :
    finCdf q Z η = ∑ ω : Ω, {ω | Z ω ≤ η}.indicator q ω := rfl

/-- Evaluation formula for `ProbabilityTheory.finCdf`. -/
@[simp, grind =] lemma finCdf_apply (q Z : Ω → ℝ) (η : ℝ) :
    finCdf q Z η = ∑ ω : Ω, {ω | Z ω ≤ η}.indicator q ω := rfl

/-- Monotonicity of `finCdf q Z` when `q` is nonnegative. -/
lemma finCdf_mono {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (Z : Ω → ℝ) : Monotone (finCdf q Z) := by
  intro η₁ η₂ hη; refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases h1 : Z ω ≤ η₁
  · have h2 : Z ω ≤ η₂ := h1.trans hη
    rw [Set.indicator_of_mem (show ω ∈ {ω | Z ω ≤ η₁} from h1),
      Set.indicator_of_mem (show ω ∈ {ω | Z ω ≤ η₂} from h2)]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | Z ω ≤ η₁} from h1)]
    exact Set.indicator_nonneg (fun _ _ ↦ hq _) _

/-- Bridge between `ProbabilityTheory.finCdf` and `ProbabilityTheory.cdf` of the pushforward law
`hq.toPMF.toMeasure.map Z`. -/
theorem finCdf_eq_cdf_map [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {q : Ω → ℝ} (hq : IsProbDist q) (Z : Ω → ℝ) (η : ℝ) :
    finCdf q Z η = cdf (hq.toPMF.toMeasure.map Z) η := by
  classical
  let _ : IsProbabilityMeasure hq.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hq.toPMF
  rw [Measure.cdf_map _ Z (measurable_of_finite Z).aemeasurable, measureReal_def,
    PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun ω _ ↦ by by_cases h : Z ω ≤ η <;> simp [h])]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : Z ω ≤ η
  · simp [hω, ENNReal.toReal_ofReal (hq.nonneg ω)]
  · simp [hω]

/-- Discrete lower Value-at-Risk of `Z : Ω → ℝ` under `q : Ω → ℝ` at level `β : ℝ`:
`sInf {η : ℝ | β ≤ finCdf q Z η}`. -/
noncomputable def finVaR (q : Ω → ℝ) (β : ℝ) (Z : Ω → ℝ) : ℝ :=
  sInf {η : ℝ | β ≤ finCdf q Z η}

/-- Unfolding formula for `ProbabilityTheory.finVaR`. -/
lemma finVaR_def (q : Ω → ℝ) (β : ℝ) (Z : Ω → ℝ) :
    finVaR q β Z = sInf {η : ℝ | β ≤ finCdf q Z η} := rfl

private lemma finCdf_le_one {q : Ω → ℝ} (hq : IsProbDist q) (Z : Ω → ℝ) (η : ℝ) :
    finCdf q Z η ≤ 1 := by
  rw [finCdf_apply, ← hq.sum_eq_one]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases h : Z ω ≤ η <;> simp [h, hq.nonneg ω]

private lemma finVaR_set_eq_Ici {q : Ω → ℝ} (hq : IsProbDist q) {β : ℝ}
    (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (Z : Ω → ℝ) :
    ∃ ω₀ : Ω, 0 < q ω₀ ∧ {η : ℝ | β ≤ finCdf q Z η} = Set.Ici (Z ω₀) := by
  classical
  let posSet := Finset.univ.filter (fun ω : Ω ↦ 0 < q ω)
  have hpos_ne : posSet.Nonempty := by
    obtain ⟨ωp, hωp⟩ := hq.exists_pos; exact ⟨ωp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωp⟩⟩
  let s := Finset.univ.filter (fun ω : Ω ↦ 0 < q ω ∧ β ≤ finCdf q Z (Z ω))
  have hs_ne : s.Nonempty := by
    obtain ⟨ωmax, hωmax, hmax⟩ := posSet.exists_max_image Z hpos_ne
    have hcdf_max : finCdf q Z (Z ωmax) = 1 := by
      rw [finCdf_apply, ← hq.sum_eq_one]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hq0 : q ω = 0
      · simp [hq0]
      · exact Set.indicator_of_mem (hmax ω (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_ne (hq.nonneg ω) (Ne.symm hq0)⟩)) q
    exact ⟨ωmax, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hωmax).2, hβ.2.trans_eq hcdf_max.symm⟩⟩
  obtain ⟨ω₀, hω₀, hmin⟩ := s.exists_min_image Z hs_ne
  have hω₀_props := (Finset.mem_filter.mp hω₀).2
  refine ⟨ω₀, hω₀_props.1, ?_⟩
  ext η; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  refine ⟨fun hη ↦ ?_, fun hη ↦ hω₀_props.2.trans (finCdf_mono hq.nonneg Z hη)⟩
  by_contra! hlt
  let t := Finset.univ.filter (fun ω : Ω ↦ 0 < q ω ∧ Z ω ≤ η)
  have ht_ne : t.Nonempty := by
    by_contra ht_empty; rw [Finset.not_nonempty_iff_eq_empty] at ht_empty
    have hzero : finCdf q Z η = 0 := by
      rw [finCdf_apply]; refine Finset.sum_eq_zero fun ω _ ↦ ?_
      by_cases hZ : Z ω ≤ η
      · have hq0 : q ω = 0 := by
          by_contra hne
          exact Finset.notMem_empty ω (ht_empty ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_of_le_of_ne (hq.nonneg ω) (Ne.symm hne), hZ⟩)
        simp [hZ, hq0]
      · simp [hZ]
    linarith [hβ.1]
  obtain ⟨ω₁, hω₁, hmax₁⟩ := t.exists_max_image Z ht_ne
  have hω₁_props := (Finset.mem_filter.mp hω₁).2
  have hcdf_eq : finCdf q Z (Z ω₁) = finCdf q Z η := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hq0 : q ω = 0
    · simp [Set.indicator_apply, hq0]
    · have hqpos : 0 < q ω := lt_of_le_of_ne (hq.nonneg ω) (Ne.symm hq0)
      by_cases hZ : Z ω ≤ η
      · simp [hZ, hmax₁ ω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqpos, hZ⟩)]
      · have hZ' : ¬ Z ω ≤ Z ω₁ := fun hle ↦ hZ (hle.trans hω₁_props.2)
        simp [hZ, hZ']
  linarith [hmin ω₁ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hω₁_props.1, hη.trans_eq hcdf_eq.symm⟩)]

/-- For `β ∈ (0, 1]` and a probability distribution `q` on a finite space `Ω`,
`finVaR q β Z` is attained at some scenario `ω₀` of positive nominal probability `0 < q ω₀`. -/
theorem exists_pos_eq_finVaR {q : Ω → ℝ} (hq : IsProbDist q) {β : ℝ}
    (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (Z : Ω → ℝ) :
    ∃ ω₀ : Ω, 0 < q ω₀ ∧ Z ω₀ = finVaR q β Z := by
  obtain ⟨ω₀, hq₀, heq⟩ := finVaR_set_eq_Ici hq hβ Z
  exact ⟨ω₀, hq₀, by rw [finVaR_def, heq, csInf_Ici]⟩

/-- Lower-tail crossing bound at `finVaR q β Z`: `β ≤ finCdf q Z (finVaR q β Z)` for
`β ∈ (0, 1]`. -/
theorem le_finCdf_finVaR {q : Ω → ℝ} (hq : IsProbDist q) {β : ℝ}
    (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (Z : Ω → ℝ) :
    β ≤ finCdf q Z (finVaR q β Z) := by
  obtain ⟨ω₀, _, heq⟩ := finVaR_set_eq_Ici hq hβ Z
  have hv : finVaR q β Z = Z ω₀ := by rw [finVaR_def, heq, csInf_Ici]
  exact hv ▸ (heq ▸ Set.self_mem_Ici : Z ω₀ ∈ {η : ℝ | β ≤ finCdf q Z η})

/-- Strict lower-tail bound below `finVaR q β Z`: the nominal mass on `{ω | Z ω < finVaR q β Z}`
is strictly less than `β` for `β ∈ (0, 1]`. -/
theorem sum_lt_finVaR_lt {q : Ω → ℝ} (hq : IsProbDist q) {β : ℝ}
    (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (Z : Ω → ℝ) :
    (∑ ω : Ω, {ω | Z ω < finVaR q β Z}.indicator q ω) < β := by
  classical
  obtain ⟨ω₀, _, heq⟩ := finVaR_set_eq_Ici hq hβ Z
  have hv : finVaR q β Z = Z ω₀ := by rw [finVaR_def, heq, csInf_Ici]
  rw [hv]
  let below := Finset.univ.filter (fun ω : Ω ↦ Z ω < Z ω₀)
  by_cases hne : below.Nonempty
  · obtain ⟨ω₁, hω₁, hmax₁⟩ := below.exists_max_image Z hne
    have hlt₁ : Z ω₁ < Z ω₀ := (Finset.mem_filter.mp hω₁).2
    have hcdf_lt : finCdf q Z (Z ω₁) < β := not_le.mp fun hle ↦
      hlt₁.not_ge (heq ▸ hle : Z ω₁ ∈ Set.Ici (Z ω₀))
    have hsum_eq : (∑ ω : Ω, {ω | Z ω < Z ω₀}.indicator q ω) = finCdf q Z (Z ω₁) := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hlt : Z ω < Z ω₀
      · simp [hlt, hmax₁ ω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)]
      · have hle : ¬ Z ω ≤ Z ω₁ := fun h ↦ hlt (h.trans_lt hlt₁)
        simp [hlt, hle]
    exact hsum_eq.trans_lt hcdf_lt
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hz : (∑ ω : Ω, {ω | Z ω < Z ω₀}.indicator q ω) = 0 := Finset.sum_eq_zero fun ω _ ↦ by
      have hnot : ¬ Z ω < Z ω₀ := fun h ↦
        Finset.notMem_empty ω (hne ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hnot]
    exact hz ▸ hβ.1

/-- `finVaR q β Z` never exceeds the maximum scenario loss for `β ∈ (0, 1]`. -/
theorem finVaR_le_sup' [Nonempty Ω] {q : Ω → ℝ} (hq : IsProbDist q) {β : ℝ}
    (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (Z : Ω → ℝ) :
    finVaR q β Z ≤ Finset.univ.sup' Finset.univ_nonempty Z := by
  obtain ⟨ω₀, _, hZ₀⟩ := exists_pos_eq_finVaR hq hβ Z
  exact hZ₀ ▸ Finset.le_sup' Z (Finset.mem_univ ω₀)

/-- Constant-shift equivariance of `finVaR` for `β ∈ (0, 1]`. -/
theorem finVaR_const_add {q : Ω → ℝ} (hq : IsProbDist q) {β : ℝ}
    (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (c : ℝ) (Z : Ω → ℝ) :
    finVaR q β (fun ω ↦ c + Z ω) = c + finVaR q β Z := by
  have heq : {η : ℝ | β ≤ finCdf q (fun ω ↦ c + Z ω) η} =
      (fun η ↦ c + η) '' {η : ℝ | β ≤ finCdf q Z η} := by
    ext η; simp only [Set.mem_ofPred_eq, Set.mem_image, finCdf_apply]
    refine ⟨fun h ↦ ⟨η - c, ?_, add_sub_cancel c η⟩, fun ⟨η', hη', h⟩ ↦ ?_⟩
    · have hsum : (∑ ω : Ω, {ω | Z ω ≤ η - c}.indicator q ω) =
          ∑ ω : Ω, {ω | c + Z ω ≤ η}.indicator q ω := Finset.sum_congr rfl fun ω _ ↦ by
        by_cases hω : Z ω ≤ η - c
        · simp [hω, le_sub_iff_add_le'.mp hω]
        · simp [hω, show ¬ c + Z ω ≤ η from fun ha ↦ hω (le_sub_iff_add_le'.mpr ha)]
      exact hsum ▸ h
    · rw [← h]
      have hsum : (∑ ω : Ω, {ω | c + Z ω ≤ c + η'}.indicator q ω) =
          ∑ ω : Ω, {ω | Z ω ≤ η'}.indicator q ω := Finset.sum_congr rfl fun ω _ ↦ by
        by_cases hω : Z ω ≤ η' <;> simp [hω]
      exact hsum ▸ hη'
  obtain ⟨ω₀, _, hset⟩ := finVaR_set_eq_Ici hq hβ Z
  have himg : (fun η ↦ c + η) '' Set.Ici (Z ω₀) = Set.Ici (c + Z ω₀) := by
    ext η; simp only [Set.mem_image, Set.mem_Ici]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ add_le_add_right ht c,
      fun h ↦ ⟨η - c, le_sub_iff_add_le'.mpr h, add_sub_cancel c η⟩⟩
  rw [finVaR_def, heq, hset, himg, csInf_Ici, finVaR_def, hset, csInf_Ici]

/-- Bridge between `ProbabilityTheory.finVaR` and `ProbabilityTheory.rvValueAtRisk` for
`β ∈ (0, 1)`. -/
theorem finVaR_eq_rvValueAtRisk [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {q : Ω → ℝ} (hq : IsProbDist q) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) :
    finVaR q β Z = rvValueAtRisk hq.toPMF.toMeasure β Z := by
  classical
  let _ : IsProbabilityMeasure hq.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hq.toPMF
  symm
  rw [rvValueAtRisk_apply, valueAtRisk_apply,
    Measure.quantile_map_finite_eq_iff hq.toPMF.toMeasure Z ⟨hβ.1, hβ.2.le⟩]
  have hlt_eq : hq.toPMF.toMeasure.real (Z ⁻¹' Set.Iio (finVaR q β Z)) =
      ∑ ω : Ω, {ω | Z ω < finVaR q β Z}.indicator q ω := by
    rw [measureReal_def, PMF.toMeasure_apply_fintype,
      ENNReal.toReal_sum (fun ω _ ↦ by by_cases h : Z ω < finVaR q β Z <;> simp [h])]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : Z ω < finVaR q β Z
    · simp [hω, ENNReal.toReal_ofReal (hq.nonneg ω)]
    · simp [hω]
  have hle_eq : hq.toPMF.toMeasure.real (Z ⁻¹' Set.Iic (finVaR q β Z)) =
      finCdf q Z (finVaR q β Z) := by
    rw [← Measure.cdf_map _ Z (measurable_of_finite Z).aemeasurable, finCdf_eq_cdf_map hq Z]
  rw [hlt_eq, hle_eq]
  exact ⟨sum_lt_finVaR_lt hq ⟨hβ.1, hβ.2.le⟩ Z, le_finCdf_finVaR hq ⟨hβ.1, hβ.2.le⟩ Z⟩

/-- Discrete Conditional Value-at-Risk `finCVaR q γ Z` at level `γ : ℝ` on a nonempty finite
state space `Ω`, incorporating the endpoint conventions `∑ ω, q ω * Z ω` for `γ ≤ 0` and
`Finset.univ.sup' Finset.univ_nonempty Z` for `1 ≤ γ`. -/
noncomputable def finCVaR [Nonempty Ω] (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) : ℝ :=
  if γ ≤ 0 then ∑ ω : Ω, q ω * Z ω
  else if 1 ≤ γ then Finset.univ.sup' Finset.univ_nonempty Z
  else finVaR q γ Z + (1 - γ)⁻¹ * ∑ ω : Ω, q ω * max (Z ω - finVaR q γ Z) 0

/-- Unfolding formula for `ProbabilityTheory.finCVaR`. -/
lemma finCVaR_def [Nonempty Ω] (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) :
    finCVaR q γ Z =
      if γ ≤ 0 then ∑ ω : Ω, q ω * Z ω
      else if 1 ≤ γ then Finset.univ.sup' Finset.univ_nonempty Z
      else finVaR q γ Z + (1 - γ)⁻¹ * ∑ ω : Ω, q ω * max (Z ω - finVaR q γ Z) 0 := rfl

/-- Endpoint formula `finCVaR q γ Z = ∑ ω, q ω * Z ω` for `γ ≤ 0`. -/
@[simp, grind =] lemma finCVaR_of_nonpos [Nonempty Ω] (q : Ω → ℝ) {γ : ℝ} (hγ : γ ≤ 0)
    (Z : Ω → ℝ) : finCVaR q γ Z = ∑ ω : Ω, q ω * Z ω := by
  rw [finCVaR_def]; split_ifs; rfl

/-- Endpoint formula `finCVaR q γ Z = Finset.univ.sup' Finset.univ_nonempty Z` for `1 ≤ γ`. -/
@[simp, grind =] lemma finCVaR_of_one_le [Nonempty Ω] (q : Ω → ℝ) {γ : ℝ} (hγ : 1 ≤ γ)
    (Z : Ω → ℝ) : finCVaR q γ Z = Finset.univ.sup' Finset.univ_nonempty Z := by
  rw [finCVaR_def]; split_ifs
  · linarith
  · rfl

/-- Interior formula for `finCVaR q γ Z` when `γ ∈ (0, 1)`. -/
lemma finCVaR_of_mem_Ioo [Nonempty Ω] (q : Ω → ℝ) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Z : Ω → ℝ) :
    finCVaR q γ Z = finVaR q γ Z + (1 - γ)⁻¹ * ∑ ω : Ω, q ω * max (Z ω - finVaR q γ Z) 0 := by
  rw [finCVaR_def]; split_ifs
  · linarith [hγ.1]
  · linarith [hγ.2]
  · rfl

private lemma integral_pmf_toMeasure_eq_sum [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {q : Ω → ℝ} (hq : IsProbDist q) (f : Ω → ℝ) :
    ∫ ω, f ω ∂hq.toPMF.toMeasure = ∑ ω : Ω, q ω * f ω := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [MeasureTheory.measureReal_def, PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω),
    hq.toReal_toPMF_apply, smul_eq_mul]

/-- Bridge between `ProbabilityTheory.finCVaR` and `ProbabilityTheory.rvExpectedShortfall` for
`γ ∈ (0, 1)`. -/
theorem finCVaR_eq_rvExpectedShortfall [Nonempty Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) :
    finCVaR q γ Z = rvExpectedShortfall hq.toPMF.toMeasure γ Z := by
  let _ : IsProbabilityMeasure hq.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hq.toPMF
  let _ : IsProbabilityMeasure (hq.toPMF.toMeasure.map Z) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite Z).aemeasurable).mpr inferInstance
  have hint_id : Integrable id (hq.toPMF.toMeasure.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id (measurable_of_finite Z).aemeasurable).mpr
      Integrable.of_finite
  have hru := rockafellarUryasevObj_valueAtRisk hint_id hγ
  rw [rockafellarUryasevObj_apply, ← rvValueAtRisk_apply, ← finVaR_eq_rvValueAtRisk hq hγ Z,
    integral_map (measurable_of_finite Z).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_pmf_toMeasure_eq_sum hq, ← finCVaR_of_mem_Ioo q hγ Z,
    ← rvExpectedShortfall_apply] at hru
  exact hru

/-- Rockafellar–Uryasev variational formula for `ProbabilityTheory.finCVaR` when `γ ∈ (0, 1)`. -/
theorem finCVaR_eq_sInf_rockafellarUryasev [Nonempty Ω] {q : Ω → ℝ} (hq : IsProbDist q)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) :
    finCVaR q γ Z =
      sInf (Set.range fun η : ℝ ↦ η + (1 - γ)⁻¹ * ∑ ω : Ω, q ω * max (Z ω - η) 0) := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  let _ : IsProbabilityMeasure hq.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hq.toPMF
  let _ : IsProbabilityMeasure (hq.toPMF.toMeasure.map Z) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite Z).aemeasurable).mpr inferInstance
  have hint_id : Integrable id (hq.toPMF.toMeasure.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id (measurable_of_finite Z).aemeasurable).mpr
      Integrable.of_finite
  have hleast := isLeast_range_rockafellarUryasevObj hint_id hγ
  have hrange : Set.range (rockafellarUryasevObj (hq.toPMF.toMeasure.map Z) γ) =
      Set.range fun η : ℝ ↦ η + (1 - γ)⁻¹ * ∑ ω : Ω, q ω * max (Z ω - η) 0 := by
    ext y; simp only [Set.mem_range, rockafellarUryasevObj_apply]
    have hrew : ∀ η : ℝ, ∫ x, max (x - η) 0 ∂hq.toPMF.toMeasure.map Z =
        ∑ ω : Ω, q ω * max (Z ω - η) 0 := fun η ↦ by
      rw [integral_map (measurable_of_finite Z).aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop)), integral_pmf_toMeasure_eq_sum hq]
    simp_rw [hrew]
  rw [← hrange, hleast.csInf_eq, ← rvExpectedShortfall_apply,
    ← finCVaR_eq_rvExpectedShortfall hq hγ Z]

/-- The **total-variation coherent risk functional**
`tvRisk q γ Z = γ * sup Z + (1 - γ) * finCVaR q γ Z`. -/
noncomputable def tvRisk [Nonempty Ω] (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) : ℝ :=
  γ * Finset.univ.sup' Finset.univ_nonempty Z + (1 - γ) * finCVaR q γ Z

/-- Unfolding formula for `ProbabilityTheory.tvRisk`. -/
lemma tvRisk_def [Nonempty Ω] (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) :
    tvRisk q γ Z = γ * Finset.univ.sup' Finset.univ_nonempty Z + (1 - γ) * finCVaR q γ Z := rfl

/-- At `γ = 0`, `tvRisk q 0 Z` reduces to the nominal expectation `∑ ω, q ω * Z ω`. -/
@[simp, grind =] theorem tvRisk_zero [Nonempty Ω] (q : Ω → ℝ) (Z : Ω → ℝ) :
    tvRisk q 0 Z = ∑ ω : Ω, q ω * Z ω := by simp [tvRisk_def]

/-- At `γ = 1`, `tvRisk q 1 Z` reduces to the worst-case scenario value
`Finset.univ.sup' Finset.univ_nonempty Z`. -/
@[simp, grind =] theorem tvRisk_one [Nonempty Ω] (q : Ω → ℝ) (Z : Ω → ℝ) :
    tvRisk q 1 Z = Finset.univ.sup' Finset.univ_nonempty Z := by simp [tvRisk_def]

/-- Explicit expanded formula for `tvRisk q γ Z` when `γ ∈ (0, 1)`. -/
theorem tvRisk_of_mem_Ioo [Nonempty Ω] (q : Ω → ℝ) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Z : Ω → ℝ) :
    tvRisk q γ Z =
      γ * Finset.univ.sup' Finset.univ_nonempty Z + (1 - γ) * finVaR q γ Z +
        ∑ ω : Ω, q ω * max (Z ω - finVaR q γ Z) 0 := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ.2).ne'
  rw [tvRisk_def, finCVaR_of_mem_Ioo q hγ Z, mul_add, mul_inv_cancel_left₀ h1γ]; ring

private lemma tvRisk_sub_sum_identity [Nonempty Ω] {q p : Ω → ℝ} (hq : IsProbDist q)
    (hp : IsProbDist p) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) :
    tvRisk q γ Z - ∑ ω : Ω, p ω * Z ω =
      (γ - finTvDist p q) * (Finset.univ.sup' Finset.univ_nonempty Z - finVaR q γ Z) +
        ∑ ω : Ω, (max (p ω - q ω) 0 * (Finset.univ.sup' Finset.univ_nonempty Z - finVaR q γ Z) +
          q ω * max (Z ω - finVaR q γ Z) 0 - p ω * (Z ω - finVaR q γ Z)) := by
  rw [tvRisk_of_mem_Ioo q hγ Z, finTvDist_eq_sum_max_sub hp hq]
  have hp_v : ∑ ω : Ω, p ω * (Z ω - finVaR q γ Z) = (∑ ω : Ω, p ω * Z ω) - finVaR q γ Z := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hp_v]; ring

private lemma tvRisk_term_nonneg [Nonempty Ω] {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) (ω : Ω) :
    0 ≤ max (p ω - q ω) 0 * (Finset.univ.sup' Finset.univ_nonempty Z - finVaR q γ Z) +
      q ω * max (Z ω - finVaR q γ Z) 0 - p ω * (Z ω - finVaR q γ Z) := by
  set v := finVaR q γ Z
  set M := Finset.univ.sup' Finset.univ_nonempty Z
  have hvM : 0 ≤ M - v := sub_nonneg.mpr (finVaR_le_sup' hq ⟨hγ.1, hγ.2.le⟩ Z)
  by_cases hZv : Z ω ≤ v
  · have h1 : 0 ≤ max (p ω - q ω) 0 * (M - v) := mul_nonneg (le_max_right _ _) hvM
    have h2 : max (Z ω - v) 0 = 0 := max_eq_right (sub_nonpos.mpr hZv)
    have h3 : p ω * (Z ω - v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hp.nonneg ω) (sub_nonpos.mpr hZv)
    rw [h2, mul_zero, add_zero]; linarith
  · have hZv_lt : v < Z ω := not_le.mp hZv
    have h1 : max (Z ω - v) 0 = Z ω - v := max_eq_left (sub_nonneg.mpr hZv_lt.le)
    have h2 : (p ω - q ω) * (Z ω - v) ≤ max (p ω - q ω) 0 * (M - v) :=
      mul_le_mul (le_max_left _ _) (sub_le_sub_right (Finset.le_sup' Z (Finset.mem_univ ω)) v)
        (sub_nonneg.mpr hZv_lt.le) (le_max_right _ _)
    rw [h1]; linarith

private lemma sum_mul_le_tvRisk_of_mem_Icc [Nonempty Ω] {q p : Ω → ℝ} (hq : IsProbDist q)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ tvAmbiguitySet q γ) (Z : Ω → ℝ) :
    ∑ ω : Ω, p ω * Z ω ≤ tvRisk q γ Z := by
  rcases hγ.1.eq_or_lt with rfl | hγ0
  · rw [tvAmbiguitySet_zero hq, mem_singleton_iff] at hp; subst hp; simp
  rcases hγ.2.eq_or_lt with rfl | hγ1
  · rw [tvRisk_one]
    calc (∑ ω : Ω, p ω * Z ω) ≤ ∑ ω : Ω, p ω * Finset.univ.sup' Finset.univ_nonempty Z :=
          Finset.sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' Z (Finset.mem_univ ω)) (hp.1.nonneg ω)
      _ = Finset.univ.sup' Finset.univ_nonempty Z := by
          rw [← Finset.sum_mul, hp.1.sum_eq_one, one_mul]
  · have hdiff := tvRisk_sub_sum_identity hq hp.1 ⟨hγ0, hγ1⟩ Z
    have h1 : 0 ≤ (γ - finTvDist p q) *
        (Finset.univ.sup' Finset.univ_nonempty Z - finVaR q γ Z) :=
      mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr (finVaR_le_sup' hq ⟨hγ0, hγ1.le⟩ Z))
    have h2 : (0 : ℝ) ≤ ∑ ω : Ω, (max (p ω - q ω) 0 *
        (Finset.univ.sup' Finset.univ_nonempty Z - finVaR q γ Z) +
        q ω * max (Z ω - finVaR q γ Z) 0 - p ω * (Z ω - finVaR q γ Z)) :=
      Finset.sum_nonneg fun ω _ ↦ tvRisk_term_nonneg hq hp.1 ⟨hγ0, hγ1⟩ Z ω
    linarith

/-! ### Primal categories and Rahimian et al. (2019, Proposition 4) -/

section PrimalCategories

/-- Primal category $\mathcal{A}_1$: scenarios with loss strictly below `finVaR q γ Z`. -/
def tvCat1 (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) : Set Ω := {ω | Z ω < finVaR q γ Z}

/-- Primal category $\mathcal{A}_2$: scenarios with loss equal to `finVaR q γ Z`. -/
def tvCat2 (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) : Set Ω := {ω | Z ω = finVaR q γ Z}

/-- Primal category $\mathcal{A}_3$: scenarios with loss strictly between `finVaR q γ Z` and the
maximum loss `Finset.univ.sup' Finset.univ_nonempty Z`. -/
def tvCat3 [Nonempty Ω] (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) : Set Ω :=
  {ω | finVaR q γ Z < Z ω ∧ Z ω < Finset.univ.sup' Finset.univ_nonempty Z}

/-- Primal category $\mathcal{A}_4$: scenarios attaining the maximum loss
`Finset.univ.sup' Finset.univ_nonempty Z`. -/
def tvCat4 [Nonempty Ω] (Z : Ω → ℝ) : Set Ω :=
  {ω | Z ω = Finset.univ.sup' Finset.univ_nonempty Z}

lemma tvCat1_def (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) : tvCat1 q γ Z = {ω | Z ω < finVaR q γ Z} := rfl

lemma tvCat2_def (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) : tvCat2 q γ Z = {ω | Z ω = finVaR q γ Z} := rfl

lemma tvCat3_def [Nonempty Ω] (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) :
    tvCat3 q γ Z = {ω | finVaR q γ Z < Z ω ∧ Z ω < Finset.univ.sup' Finset.univ_nonempty Z} := rfl

lemma tvCat4_def [Nonempty Ω] (Z : Ω → ℝ) :
    tvCat4 Z = {ω | Z ω = Finset.univ.sup' Finset.univ_nonempty Z} := rfl

@[simp, grind =] lemma mem_tvCat1_iff {q : Ω → ℝ} {γ : ℝ} {Z : Ω → ℝ} {ω : Ω} :
    ω ∈ tvCat1 q γ Z ↔ Z ω < finVaR q γ Z := Iff.rfl

@[simp, grind =] lemma mem_tvCat2_iff {q : Ω → ℝ} {γ : ℝ} {Z : Ω → ℝ} {ω : Ω} :
    ω ∈ tvCat2 q γ Z ↔ Z ω = finVaR q γ Z := Iff.rfl

@[simp, grind =] lemma mem_tvCat3_iff [Nonempty Ω] {q : Ω → ℝ} {γ : ℝ} {Z : Ω → ℝ} {ω : Ω} :
    ω ∈ tvCat3 q γ Z ↔ finVaR q γ Z < Z ω ∧ Z ω < Finset.univ.sup' Finset.univ_nonempty Z :=
  Iff.rfl

@[simp, grind =] lemma mem_tvCat4_iff [Nonempty Ω] {Z : Ω → ℝ} {ω : Ω} :
    ω ∈ tvCat4 Z ↔ Z ω = Finset.univ.sup' Finset.univ_nonempty Z := Iff.rfl

lemma disjoint_tvCat1_tvCat2 (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) :
    Disjoint (tvCat1 q γ Z) (tvCat2 q γ Z) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.trans_eq h2.symm).false

private lemma sum_indicator_tvCat1_add_tvCat2 (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) :
    (∑ ω : Ω, (tvCat1 q γ Z).indicator q ω) + (∑ ω : Ω, (tvCat2 q γ Z).indicator q ω) =
      finCdf q Z (finVaR q γ Z) := by
  rw [← Finset.sum_add_distrib, finCdf_apply]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rcases lt_trichotomy (Z ω) (finVaR q γ Z) with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [h.not_ge, h.not_gt, h.ne']

variable [Nonempty Ω]

private lemma tvCat_cases (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) (ω : Ω) :
    ω ∈ tvCat1 q γ Z ∨ ω ∈ tvCat2 q γ Z ∨ ω ∈ tvCat3 q γ Z ∨ ω ∈ tvCat4 Z := by
  rcases lt_trichotomy (Z ω) (finVaR q γ Z) with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · rcases (Finset.le_sup' Z (Finset.mem_univ ω)).eq_or_lt with h4 | h4
    · exact Or.inr (Or.inr (Or.inr h4))
    · exact Or.inr (Or.inr (Or.inl ⟨h3, h4⟩))

/-- The four primal categories cover `Ω`. -/
theorem tvCat1_union_tvCat2_union_tvCat3_union_tvCat4 (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) :
    tvCat1 q γ Z ∪ tvCat2 q γ Z ∪ tvCat3 q γ Z ∪ tvCat4 Z = Set.univ := by
  ext ω; simp only [mem_union, mem_univ, iff_true]
  rcases tvCat_cases q γ Z ω with h | h | h | h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

lemma disjoint_tvCat1_tvCat3 (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) :
    Disjoint (tvCat1 q γ Z) (tvCat3 q γ Z) :=
  Set.disjoint_left.mpr fun _ h1 h3 ↦ (h1.trans h3.1).false

lemma disjoint_tvCat1_tvCat4 {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (Z : Ω → ℝ) : Disjoint (tvCat1 q γ Z) (tvCat4 Z) :=
  Set.disjoint_left.mpr fun _ h1 h4 ↦
    ((h1.trans_le (finVaR_le_sup' hq hγ Z)).trans_eq h4.symm).false

lemma disjoint_tvCat2_tvCat3 (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) :
    Disjoint (tvCat2 q γ Z) (tvCat3 q γ Z) :=
  Set.disjoint_left.mpr fun _ h2 h3 ↦ (h2.symm ▸ h3.1).false

lemma disjoint_tvCat2_tvCat4_of_lt {q : Ω → ℝ} {γ : ℝ} {Z : Ω → ℝ}
    (hlt : finVaR q γ Z < Finset.univ.sup' Finset.univ_nonempty Z) :
    Disjoint (tvCat2 q γ Z) (tvCat4 Z) :=
  Set.disjoint_left.mpr fun _ h2 h4 ↦ hlt.ne (h2.symm.trans h4)

lemma disjoint_tvCat3_tvCat4 (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) :
    Disjoint (tvCat3 q γ Z) (tvCat4 Z) :=
  Set.disjoint_left.mpr fun _ h3 h4 ↦ (h3.2.trans_eq h4.symm).false

/-- In the flat-tail regime `finVaR q γ Z = sup' Z`, `tvCat2` coincides with `tvCat4`. -/
lemma tvCat2_eq_tvCat4_of_finVaR_eq {q : Ω → ℝ} {γ : ℝ} {Z : Ω → ℝ}
    (heq : finVaR q γ Z = Finset.univ.sup' Finset.univ_nonempty Z) :
    tvCat2 q γ Z = tvCat4 Z := by ext ω; simp [heq]

/-- In the flat-tail regime `finVaR q γ Z = sup' Z`, `tvCat3` is empty. -/
lemma tvCat3_eq_empty_of_finVaR_eq {q : Ω → ℝ} {γ : ℝ} {Z : Ω → ℝ}
    (heq : finVaR q γ Z = Finset.univ.sup' Finset.univ_nonempty Z) :
    tvCat3 q γ Z = ∅ := by
  ext ω; simp only [mem_tvCat3_iff, mem_empty_iff_false, iff_false, not_and, not_lt, heq]
  exact le_of_lt

private lemma sup'_const_add (c : ℝ) (Z : Ω → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun ω ↦ c + Z ω) =
      c + Finset.univ.sup' Finset.univ_nonempty Z := by
  refine le_antisymm
    (Finset.sup'_le Finset.univ_nonempty _ fun ω hω ↦ add_le_add_right (Finset.le_sup' Z hω) c) ?_
  obtain ⟨ω, hω, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Z
  exact heq ▸ Finset.le_sup' (fun ω ↦ c + Z ω) hω

omit [Nonempty Ω] in
/-- Shift invariance of `tvCat1` under `Z ↦ fun ω ↦ c + Z ω`. -/
theorem tvCat1_const_add {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (c : ℝ) (Z : Ω → ℝ) : tvCat1 q γ (fun ω ↦ c + Z ω) = tvCat1 q γ Z := by
  ext ω; simp [finVaR_const_add hq hγ c Z]

omit [Nonempty Ω] in
/-- Shift invariance of `tvCat2` under `Z ↦ fun ω ↦ c + Z ω`. -/
theorem tvCat2_const_add {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (c : ℝ) (Z : Ω → ℝ) : tvCat2 q γ (fun ω ↦ c + Z ω) = tvCat2 q γ Z := by
  ext ω; simp [finVaR_const_add hq hγ c Z]

/-- Shift invariance of `tvCat3` under `Z ↦ fun ω ↦ c + Z ω`. -/
theorem tvCat3_const_add {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (c : ℝ) (Z : Ω → ℝ) : tvCat3 q γ (fun ω ↦ c + Z ω) = tvCat3 q γ Z := by
  ext ω; simp [finVaR_const_add hq hγ c Z, sup'_const_add c Z]

/-- Shift invariance of `tvCat4` under `Z ↦ fun ω ↦ c + Z ω`. -/
theorem tvCat4_const_add (c : ℝ) (Z : Ω → ℝ) :
    tvCat4 (fun ω ↦ c + Z ω) = tvCat4 Z := by
  ext ω; simp [sup'_const_add c Z]

/-- The set of worst-case distributions attaining `tvRisk q γ Z` over `tvAmbiguitySet q γ`. -/
noncomputable def tvWorstCaseSet (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) : Set (Ω → ℝ) :=
  {p ∈ tvAmbiguitySet q γ | ∑ ω : Ω, p ω * Z ω = tvRisk q γ Z}

/-- Unfolding formula for `ProbabilityTheory.tvWorstCaseSet`. -/
lemma tvWorstCaseSet_def (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) :
    tvWorstCaseSet q γ Z = {p ∈ tvAmbiguitySet q γ | ∑ ω : Ω, p ω * Z ω = tvRisk q γ Z} := rfl

/-- Membership characterization for `ProbabilityTheory.tvWorstCaseSet`. -/
@[simp, grind =] lemma mem_tvWorstCaseSet_iff {q : Ω → ℝ} {γ : ℝ} {Z : Ω → ℝ} {p : Ω → ℝ} :
    p ∈ tvWorstCaseSet q γ Z ↔ p ∈ tvAmbiguitySet q γ ∧ ∑ ω : Ω, p ω * Z ω = tvRisk q γ Z :=
  Iff.rfl

omit [Nonempty Ω] in
private lemma q_eq_zero_of_finVaR_one_lt {q : Ω → ℝ} (hq : IsProbDist q) {Z : Ω → ℝ} {ω : Ω}
    (hgt : finVaR q 1 Z < Z ω) : q ω = 0 := by
  classical
  by_contra hqne
  have hqpos : 0 < q ω := lt_of_le_of_ne (hq.nonneg ω) (Ne.symm hqne)
  have hle1 : finCdf q Z (finVaR q 1 Z) + q ω ≤ 1 := by
    rw [finCdf_apply]
    calc (∑ ω' : Ω, {ω' | Z ω' ≤ finVaR q 1 Z}.indicator q ω') + q ω
        = ∑ ω' : Ω, ({ω' | Z ω' ≤ finVaR q 1 Z}.indicator q ω' +
            if ω' = ω then q ω else 0) := by simp [Finset.sum_add_distrib]
      _ ≤ ∑ ω' : Ω, q ω' := Finset.sum_le_sum fun ω' _ ↦ by
          by_cases heq : ω' = ω
          · subst heq; simp [not_le.mpr hgt]
          · simp only [heq, ite_false, add_zero]
            exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ hq.nonneg _) ω'
      _ = 1 := hq.sum_eq_one
  linarith [le_finCdf_finVaR hq ⟨zero_lt_one, le_rfl⟩ Z]

private lemma finTvDist_eq_tvCat4_of_cats {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) {Z : Ω → ℝ}
    (hlt : finVaR q γ Z < Finset.univ.sup' Finset.univ_nonempty Z)
    (h1 : ∀ ω ∈ tvCat1 q γ Z, p ω = 0) (h3 : ∀ ω ∈ tvCat3 q γ Z, p ω = q ω)
    (h2 : ∀ ω ∈ tvCat2 q γ Z, p ω ≤ q ω) (h4 : ∀ ω ∈ tvCat4 Z, q ω ≤ p ω) :
    finTvDist p q = ∑ ω : Ω, (tvCat4 Z).indicator (fun ω ↦ p ω - q ω) ω := by
  rw [finTvDist_eq_sum_max_sub hp hq]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rcases tvCat_cases q γ Z ω with ha | hb | hc | hd
  · have hn4 : ω ∉ tvCat4 Z :=
      fun h4' ↦ (Set.disjoint_left.mp (disjoint_tvCat1_tvCat4 hq hγ Z)) ha h4'
    simp [h1 ω ha, hn4, hq.nonneg ω]
  · have hn4 : ω ∉ tvCat4 Z :=
      fun h4' ↦ (Set.disjoint_left.mp (disjoint_tvCat2_tvCat4_of_lt hlt)) hb h4'
    simp [hn4, sub_nonpos.mpr (h2 ω hb)]
  · have hn4 : ω ∉ tvCat4 Z :=
      fun h4' ↦ (Set.disjoint_left.mp (disjoint_tvCat3_tvCat4 q γ Z)) hc h4'
    simp [h3 ω hc, hn4]
  · simp [Set.indicator_of_mem hd, sub_nonneg.mpr (h4 ω hd)]

private lemma isProbDist_and_finTvDist_nonFlat_witness {q p : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) {Z : Ω → ℝ}
    (hlt : finVaR q γ Z < Finset.univ.sup' Finset.univ_nonempty Z)
    {ωₘ : Ω} (hωₘ : ωₘ ∈ tvCat4 Z) {θ : ℝ} (hθ_nn : 0 ≤ θ) (hθ_le : θ ≤ 1)
    (hθ_sum : ∑ ω : Ω, (tvCat2 q γ Z).indicator (fun ω ↦ θ * q ω) ω =
      (∑ ω : Ω, (tvCat1 q γ Z).indicator q ω) + (∑ ω : Ω, (tvCat2 q γ Z).indicator q ω) - γ)
    (hp_c1 : ∀ ω ∈ tvCat1 q γ Z, p ω = 0)
    (hp_c2 : ∀ ω ∈ tvCat2 q γ Z, p ω = θ * q ω)
    (hp_c3 : ∀ ω ∈ tvCat3 q γ Z, p ω = q ω)
    (hp_c4 : ∀ ω ∈ tvCat4 Z, p ω = q ω + ({ωₘ} : Set Ω).indicator (fun _ ↦ γ) ω) :
    IsProbDist p ∧ finTvDist p q = γ := by
  classical
  have hp_nn : ∀ ω : Ω, 0 ≤ p ω := fun ω ↦ by
    rcases tvCat_cases q γ Z ω with h1 | h2 | h3 | h4
    · rw [hp_c1 ω h1]
    · rw [hp_c2 ω h2]; exact mul_nonneg hθ_nn (hq.nonneg ω)
    · rw [hp_c3 ω h3]; exact hq.nonneg ω
    · rw [hp_c4 ω h4]
      exact add_nonneg (hq.nonneg ω) (Set.indicator_nonneg (fun _ _ ↦ hγ.1.le) ω)
  have hp_sum : ∑ ω : Ω, p ω = 1 := by
    have hpart : ∀ ω : Ω, p ω - q ω =
        -(tvCat1 q γ Z).indicator q ω +
        ((tvCat2 q γ Z).indicator (fun ω ↦ θ * q ω) ω - (tvCat2 q γ Z).indicator q ω) +
        ({ωₘ} : Set Ω).indicator (fun _ ↦ γ) ω := fun ω ↦ by
      rcases tvCat_cases q γ Z ω with h1 | h2 | h3 | h4
      · have hne : ω ∉ ({ωₘ} : Set Ω) := fun heq ↦
          (Set.disjoint_left.mp (disjoint_tvCat1_tvCat4 hq hγ Z)) h1 (heq ▸ hωₘ)
        have hn2 : ω ∉ tvCat2 q γ Z := fun h2 ↦
          (Set.disjoint_left.mp (disjoint_tvCat1_tvCat2 q γ Z)) h1 h2
        rw [hp_c1 ω h1, Set.indicator_of_mem h1, Set.indicator_of_notMem hn2,
          Set.indicator_of_notMem hn2, Set.indicator_of_notMem hne]; ring
      · have hne : ω ∉ ({ωₘ} : Set Ω) := fun heq ↦
          (Set.disjoint_left.mp (disjoint_tvCat2_tvCat4_of_lt hlt)) h2 (heq ▸ hωₘ)
        have hn1 : ω ∉ tvCat1 q γ Z := fun h1 ↦
          (Set.disjoint_left.mp (disjoint_tvCat1_tvCat2 q γ Z)) h1 h2
        rw [hp_c2 ω h2, Set.indicator_of_notMem hn1, Set.indicator_of_mem h2,
          Set.indicator_of_mem h2, Set.indicator_of_notMem hne]; ring
      · have hne : ω ∉ ({ωₘ} : Set Ω) := fun heq ↦
          (Set.disjoint_left.mp (disjoint_tvCat3_tvCat4 q γ Z)) h3 (heq ▸ hωₘ)
        have hn1 : ω ∉ tvCat1 q γ Z := fun h1 ↦
          (Set.disjoint_left.mp (disjoint_tvCat1_tvCat3 q γ Z)) h1 h3
        have hn2 : ω ∉ tvCat2 q γ Z := fun h2 ↦
          (Set.disjoint_left.mp (disjoint_tvCat2_tvCat3 q γ Z)) h2 h3
        rw [hp_c3 ω h3, Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2,
          Set.indicator_of_notMem hn2, Set.indicator_of_notMem hne]; ring
      · have hn1 : ω ∉ tvCat1 q γ Z := fun h1 ↦
          (Set.disjoint_left.mp (disjoint_tvCat1_tvCat4 hq hγ Z)) h1 h4
        have hn2 : ω ∉ tvCat2 q γ Z := fun h2 ↦
          (Set.disjoint_left.mp (disjoint_tvCat2_tvCat4_of_lt hlt)) h2 h4
        rw [hp_c4 ω h4, Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2,
          Set.indicator_of_notMem hn2]; ring
    have hsum_ind : ∑ ω : Ω, ({ωₘ} : Set Ω).indicator (fun _ ↦ γ) ω = γ := by simp
    have hz : ∑ ω : Ω, (p ω - q ω) = 0 := by
      simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        hsum_ind, hθ_sum]; ring
    rw [Finset.sum_sub_distrib, hq.sum_eq_one, sub_eq_zero] at hz; exact hz
  have hp : IsProbDist p := ⟨hp_nn, hp_sum⟩
  have htv_eq : finTvDist p q = γ := by
    have h4_ge : ∀ ω ∈ tvCat4 Z, q ω ≤ p ω := fun ω h4 ↦ by
      rw [hp_c4 ω h4]
      exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ hγ.1.le) ω)
    rw [finTvDist_eq_tvCat4_of_cats hq hp hγ hlt hp_c1 hp_c3
      (fun ω h2 ↦ by rw [hp_c2 ω h2]; exact mul_le_of_le_one_left (hq.nonneg ω) hθ_le) h4_ge]
    have hind : ∀ ω : Ω, (tvCat4 Z).indicator (fun ω ↦ p ω - q ω) ω =
        ({ωₘ} : Set Ω).indicator (fun _ ↦ γ) ω := fun ω ↦ by
      by_cases h4 : ω ∈ tvCat4 Z
      · rw [Set.indicator_of_mem h4, hp_c4 ω h4, add_sub_cancel_left]
      · rw [Set.indicator_of_notMem h4, Set.indicator_of_notMem
          (fun (heq : ω ∈ ({ωₘ} : Set Ω)) ↦ h4 (Set.mem_singleton_iff.mp heq ▸ hωₘ))]
    simp_rw [hind]; simp
  exact ⟨hp, htv_eq⟩

private lemma sum_mul_nonFlat_witness_eq_tvRisk {q p : Ω → ℝ} (hq : IsProbDist q)
    (hp : IsProbDist p) {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) {Z : Ω → ℝ}
    (hlt : finVaR q γ Z < Finset.univ.sup' Finset.univ_nonempty Z)
    {ωₘ : Ω} (hωₘ : ωₘ ∈ tvCat4 Z) {θ : ℝ} (hθ_le : θ ≤ 1) (hθ0 : γ = 1 → θ = 0)
    (htv_eq : finTvDist p q = γ)
    (hp_c1 : ∀ ω ∈ tvCat1 q γ Z, p ω = 0)
    (hp_c2 : ∀ ω ∈ tvCat2 q γ Z, p ω = θ * q ω)
    (hp_c3 : ∀ ω ∈ tvCat3 q γ Z, p ω = q ω)
    (hp_c4 : ∀ ω ∈ tvCat4 Z, p ω = q ω + ({ωₘ} : Set Ω).indicator (fun _ ↦ γ) ω) :
    ∑ ω : Ω, p ω * Z ω = tvRisk q γ Z := by
  classical
  set v : ℝ := finVaR q γ Z
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty Z
  rcases hγ.2.eq_or_lt with rfl | hγ1
  · rw [tvRisk_one]
    have hθz : θ = 0 := hθ0 rfl
    have hpeq : ∀ ω : Ω, p ω = if ω = ωₘ then 1 else 0 := fun ω ↦ by
      rcases tvCat_cases q 1 Z ω with h1 | h2 | h3 | h4
      · have hne : ω ≠ ωₘ := fun heq ↦
          (Set.disjoint_left.mp (disjoint_tvCat1_tvCat4 hq hγ Z)) h1 (heq ▸ hωₘ)
        rw [hp_c1 ω h1]; simp [hne]
      · have hne : ω ≠ ωₘ := fun heq ↦
          (Set.disjoint_left.mp (disjoint_tvCat2_tvCat4_of_lt hlt)) h2 (heq ▸ hωₘ)
        rw [hp_c2 ω h2, hθz, zero_mul]; simp [hne]
      · have hne : ω ≠ ωₘ := fun heq ↦
          (Set.disjoint_left.mp (disjoint_tvCat3_tvCat4 q 1 Z)) h3 (heq ▸ hωₘ)
        rw [hp_c3 ω h3, q_eq_zero_of_finVaR_one_lt hq (mem_tvCat3_iff.mp h3).1]; simp [hne]
      · rw [hp_c4 ω h4, q_eq_zero_of_finVaR_one_lt hq (hlt.trans_eq (mem_tvCat4_iff.mp h4).symm),
          zero_add, Set.indicator_apply]; simp
    simp_rw [hpeq]; simp [mem_tvCat4_iff.mp hωₘ]
  · have hgap := tvRisk_sub_sum_identity hq hp ⟨hγ.1, hγ1⟩ Z
    have hterms : ∀ ω : Ω,
        max (p ω - q ω) 0 * (M - v) + q ω * max (Z ω - v) 0 - p ω * (Z ω - v) = 0 := fun ω ↦ by
      rcases tvCat_cases q γ Z ω with ha | hb | hc | hd
      · rw [hp_c1 ω ha, zero_sub, max_eq_right (neg_nonpos.mpr (hq.nonneg ω)),
          max_eq_right (sub_nonpos.mpr (mem_tvCat1_iff.mp ha).le)]; ring
      · rw [hp_c2 ω hb, mem_tvCat2_iff.mp hb, sub_self, max_self,
          max_eq_right (sub_nonpos.mpr (mul_le_of_le_one_left (hq.nonneg ω) hθ_le))]; ring
      · rw [hp_c3 ω hc, sub_self, max_self,
          max_eq_left (sub_nonneg.mpr (mem_tvCat3_iff.mp hc).1.le)]; ring
      · rw [hp_c4 ω hd, add_sub_cancel_left, mem_tvCat4_iff.mp hd,
          max_eq_left (sub_nonneg.mpr hlt.le), Set.indicator_apply]
        split_ifs
        · rw [max_eq_left hγ.1.le]; ring
        · simp; ring
    rw [htv_eq, sub_self, zero_mul, zero_add, Finset.sum_eq_zero (fun ω _ ↦ hterms ω)] at hgap
    linarith

/-- Constructive non-flat-tail worst-case witness putting all excess mass `γ` on `ωₘ ∈ tvCat4`. -/
theorem exists_tvWorstCase_nonFlat_at {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (Z : Ω → ℝ)
    (hlt : finVaR q γ Z < Finset.univ.sup' Finset.univ_nonempty Z)
    {ωₘ : Ω} (hωₘ : ωₘ ∈ tvCat4 Z) :
    ∃ p ∈ tvWorstCaseSet q γ Z,
      (∀ ω ∈ tvCat4 Z, p ω = q ω + ({ωₘ} : Set Ω).indicator (fun _ ↦ γ) ω) ∧
      (∀ ω ∈ tvCat2 q γ Z, q ω = 0 ∨ p ω = ((finCdf q Z (finVaR q γ Z) - γ) /
        ∑ ω' : Ω, (tvCat2 q γ Z).indicator q ω') * q ω) := by
  classical
  set v : ℝ := finVaR q γ Z
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty Z
  set m1 : ℝ := ∑ ω : Ω, (tvCat1 q γ Z).indicator q ω
  set m2 : ℝ := ∑ ω : Ω, (tvCat2 q γ Z).indicator q ω
  have hcdf : γ ≤ m1 + m2 := by
    rw [sum_indicator_tvCat1_add_tvCat2]; exact le_finCdf_finVaR hq hγ Z
  have hm1_lt : m1 < γ := sum_lt_finVaR_lt hq hγ Z
  have hm2_ge : 0 ≤ m1 + m2 - γ := by linarith
  have hm2_nn : 0 ≤ m2 := Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hq.nonneg _) _
  let θ : ℝ := if m2 = 0 then 0 else (m1 + m2 - γ) / m2
  have hθ_nn : 0 ≤ θ := by
    dsimp only [θ]; split_ifs
    · exact le_rfl
    · exact div_nonneg hm2_ge hm2_nn
  have hθ_le : θ ≤ 1 := by
    dsimp only [θ]; split_ifs with hm2z
    · exact zero_le_one
    · rw [div_le_one (lt_of_le_of_ne hm2_nn (Ne.symm hm2z))]; linarith
  have hθ_sum : ∑ ω : Ω, (tvCat2 q γ Z).indicator (fun ω ↦ θ * q ω) ω = m1 + m2 - γ := by
    have hind : ∀ ω : Ω, (tvCat2 q γ Z).indicator (fun ω ↦ θ * q ω) ω =
        θ * (tvCat2 q γ Z).indicator q ω := fun ω ↦ by
      by_cases hmem : ω ∈ tvCat2 q γ Z <;> simp [hmem]
    simp_rw [hind, ← Finset.mul_sum]; change θ * m2 = m1 + m2 - γ
    dsimp only [θ]; split_ifs with hm2z
    · rw [hm2z] at hm2_ge; have h0 : m1 + 0 - γ = 0 := by linarith
      simpa [hm2z] using h0.symm
    · exact div_mul_cancel₀ _ hm2z
  let p : Ω → ℝ := fun ω ↦
    if Z ω < v then 0 else if Z ω = v then θ * q ω else if Z ω < M then q ω
    else q ω + ({ωₘ} : Set Ω).indicator (fun _ ↦ γ) ω
  have hp_c1 : ∀ ω ∈ tvCat1 q γ Z, p ω = 0 := fun ω h1 ↦ by
    have hlt1 : Z ω < v := mem_tvCat1_iff.mp h1
    dsimp only [p]; simp only [hlt1, ↓reduceIte]
  have hp_c2 : ∀ ω ∈ tvCat2 q γ Z, p ω = θ * q ω := fun ω h2 ↦ by
    have heq : Z ω = v := mem_tvCat2_iff.mp h2
    dsimp only [p]; simp only [heq, lt_self_iff_false, ↓reduceIte]
  have hp_c3 : ∀ ω ∈ tvCat3 q γ Z, p ω = q ω := fun ω h3 ↦ by
    have hgt : v < Z ω := (mem_tvCat3_iff.mp h3).1
    have hltM : Z ω < M := (mem_tvCat3_iff.mp h3).2
    dsimp only [p]; simp only [not_lt.mpr hgt.le, ne_of_gt hgt, hltM, ↓reduceIte]
  have hp_c4 : ∀ ω ∈ tvCat4 Z, p ω = q ω + ({ωₘ} : Set Ω).indicator (fun _ ↦ γ) ω := fun ω h4 ↦ by
    have hM : Z ω = M := mem_tvCat4_iff.mp h4
    dsimp only [p]; simp only [hM, not_lt.mpr hlt.le, ne_of_gt hlt, lt_self_iff_false, ↓reduceIte]
  obtain ⟨hp, htv_eq⟩ := isProbDist_and_finTvDist_nonFlat_witness hq hγ hlt hωₘ hθ_nn hθ_le hθ_sum
    hp_c1 hp_c2 hp_c3 hp_c4
  have hθ0 : γ = 1 → θ = 0 := fun hγ1 ↦ by
    have hc0 : m1 + m2 = 1 := by
      rw [sum_indicator_tvCat1_add_tvCat2]
      exact le_antisymm (finCdf_le_one hq Z _) (hγ1 ▸ le_finCdf_finVaR hq hγ Z)
    dsimp only [θ]; split_ifs with hm2z
    · rfl
    · rw [hc0, hγ1, sub_self, zero_div]
  have hsum_val : ∑ ω : Ω, p ω * Z ω = tvRisk q γ Z :=
    sum_mul_nonFlat_witness_eq_tvRisk hq hp hγ hlt hωₘ hθ_le hθ0 htv_eq hp_c1 hp_c2 hp_c3 hp_c4
  refine ⟨p, ⟨⟨hp, htv_eq.le⟩, hsum_val⟩, hp_c4, fun ω h2 ↦ ?_⟩
  by_cases hq0 : q ω = 0
  · exact Or.inl hq0
  · refine Or.inr ?_
    have hm2_ne : m2 ≠ 0 := fun hm2z ↦ by
      have hnn : ∀ ω' : Ω, 0 ≤ (tvCat2 q γ Z).indicator q ω' := fun ω' ↦
        Set.indicator_nonneg (fun _ _ ↦ hq.nonneg _) ω'
      have hle : q ω ≤ m2 := by
        rw [← Set.indicator_of_mem h2 q]
        exact Finset.single_le_sum (fun ω' _ ↦ hnn ω') (Finset.mem_univ ω)
      exact hq0 (le_antisymm (hle.trans_eq hm2z) (hq.nonneg ω))
    have hcdf_sum : finCdf q Z v = m1 + m2 := (sum_indicator_tvCat1_add_tvCat2 q γ Z).symm
    rw [hp_c2 ω h2]; simp only [θ, hm2_ne, ite_false, hcdf_sum]

/-- **Strong duality for finite-state total-variation DRO**: for every probability distribution `q`
on a nonempty finite space `Ω` and every radius `γ ∈ [0, 1]`, `tvRisk q γ Z` is the greatest
expected loss over `tvAmbiguitySet q γ`. -/
theorem isGreatest_sum_mul_tvAmbiguitySet {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (Z : Ω → ℝ) :
    IsGreatest ((fun p : Ω → ℝ ↦ ∑ ω : Ω, p ω * Z ω) '' tvAmbiguitySet q γ) (tvRisk q γ Z) := by
  refine ⟨?_, fun _ ⟨p, hp, hsum⟩ ↦ hsum ▸ sum_mul_le_tvRisk_of_mem_Icc hq hγ hp Z⟩
  rcases hγ.1.eq_or_lt with rfl | hγ0
  · exact ⟨q, self_mem_tvAmbiguitySet hq le_rfl, by simp⟩
  · obtain ⟨ωₘ, _, hωₘ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Z
    rcases (finVaR_le_sup' hq ⟨hγ0, hγ.2⟩ Z).eq_or_lt with heq | hlt
    · have hmass : (∑ ω : Ω, (tvCat1 q γ Z).indicator q ω) ≤ γ :=
        (sum_lt_finVaR_lt hq ⟨hγ0, hγ.2⟩ Z).le
      have hnot1 : ωₘ ∉ tvCat1 q γ Z := by rw [mem_tvCat1_iff, heq, ← hωₘ]; exact lt_irrefl _
      obtain ⟨p, hp_mem, hzero⟩ :=
        (restrictedAmbiguitySet_tvAmbiguitySet_nonempty_iff hq γ (tvCat1 q γ Z)).mpr
          ⟨⟨ωₘ, hnot1⟩, hmass⟩
      refine ⟨p, hp_mem, ?_⟩
      have hM : ∀ ω : Ω, p ω * Z ω = p ω * Finset.univ.sup' Finset.univ_nonempty Z := fun ω ↦ by
        by_cases h1 : ω ∈ tvCat1 q γ Z
        · simp [hzero ω h1]
        · rw [le_antisymm (Finset.le_sup' Z (Finset.mem_univ ω)) (heq ▸ not_lt.mp h1)]
      simp_rw [hM, ← Finset.sum_mul, hp_mem.1.sum_eq_one, one_mul]
      rcases hγ.2.eq_or_lt with rfl | hγ1
      · exact (tvRisk_one q Z).symm
      · rw [tvRisk_of_mem_Ioo q ⟨hγ0, hγ1⟩ Z, heq]
        have hmax0 : ∀ ω : Ω, q ω * max (Z ω - Finset.univ.sup' Finset.univ_nonempty Z) 0 = 0 :=
          fun ω ↦ by
            rw [max_eq_right (sub_nonpos.mpr (Finset.le_sup' Z (Finset.mem_univ ω))), mul_zero]
        simp_rw [hmax0, Finset.sum_const_zero, add_zero]; ring
    · obtain ⟨p, hp_wc, _⟩ := exists_tvWorstCase_nonFlat_at hq ⟨hγ0, hγ.2⟩ Z hlt
        (mem_tvCat4_iff.mpr hωₘ.symm)
      exact ⟨p, hp_wc.1, hp_wc.2⟩

/-- Supremum form of strong duality for `ProbabilityTheory.tvRisk` on `γ ∈ [0, 1]`. -/
theorem sSup_sum_mul_tvAmbiguitySet_eq_tvRisk {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (Z : Ω → ℝ) :
    sSup ((fun p : Ω → ℝ ↦ ∑ ω : Ω, p ω * Z ω) '' tvAmbiguitySet q γ) = tvRisk q γ Z :=
  (isGreatest_sum_mul_tvAmbiguitySet hq hγ Z).csSup_eq

/-- Monotonicity of `tvRisk q γ Z` in the ambiguity radius `γ ∈ [0, 1]`. -/
theorem monotoneOn_tvRisk_radius {q : Ω → ℝ} (hq : IsProbDist q) (Z : Ω → ℝ) :
    MonotoneOn (fun γ ↦ tvRisk q γ Z) (Set.Icc (0 : ℝ) 1) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hle
  obtain ⟨p₁, hp₁, hsum₁⟩ := (isGreatest_sum_mul_tvAmbiguitySet hq hγ₁ Z).1
  dsimp only at hsum₁; dsimp only; rw [← hsum₁]
  exact (isGreatest_sum_mul_tvAmbiguitySet hq hγ₂ Z).2 ⟨p₁, tvAmbiguitySet_mono hle hp₁, rfl⟩

/-- `tvRisk q γ` is a coherent risk measure on `Ω → ℝ` (relative to `1`) for any probability
distribution `q` and radius `γ ∈ [0, 1]`. -/
theorem isCoherentRiskMeasure_tvRisk {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) : IsCoherentRiskMeasure (1 : Ω → ℝ) (tvRisk q γ) := by
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun Z₁ Z₂ hZ ↦ ?_, fun Z c ↦ ?_⟩, fun c hc Z ↦ ?_, fun Z₁ Z₂ ↦ ?_⟩
  · obtain ⟨p₁, hp₁, hsum₁⟩ := (isGreatest_sum_mul_tvAmbiguitySet hq hγ Z₁).1
    dsimp only at hsum₁; rw [← hsum₁]
    exact (Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hZ ω) (hp₁.1.nonneg ω)).trans
      ((isGreatest_sum_mul_tvAmbiguitySet hq hγ Z₂).2 ⟨p₁, hp₁, rfl⟩)
  · have hshift : ∀ p ∈ tvAmbiguitySet q γ,
        ∑ ω : Ω, p ω * (Z + c • (1 : Ω → ℝ)) ω = (∑ ω : Ω, p ω * Z ω) + c := fun p hp ↦ by
      simp_rw [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, mul_add,
        Finset.sum_add_distrib, ← Finset.sum_mul, hp.1.sum_eq_one, one_mul]
    refine le_antisymm ?_ ?_
    · obtain ⟨p, hp, hsum⟩ := (isGreatest_sum_mul_tvAmbiguitySet hq hγ (Z + c • 1)).1
      dsimp only at hsum; rw [← hsum, hshift p hp]
      exact add_le_add_left ((isGreatest_sum_mul_tvAmbiguitySet hq hγ Z).2 ⟨p, hp, rfl⟩) c
    · obtain ⟨p, hp, hsum⟩ := (isGreatest_sum_mul_tvAmbiguitySet hq hγ Z).1
      dsimp only at hsum; rw [← hsum, ← hshift p hp]
      exact (isGreatest_sum_mul_tvAmbiguitySet hq hγ (Z + c • 1)).2 ⟨p, hp, rfl⟩
  · have hmul : ∀ p ∈ tvAmbiguitySet q γ,
        ∑ ω : Ω, p ω * (c • Z) ω = c * ∑ ω : Ω, p ω * Z ω := fun p _ ↦ by
      simp_rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ ↦ by ring
    refine le_antisymm ?_ ?_
    · obtain ⟨p, hp, hsum⟩ := (isGreatest_sum_mul_tvAmbiguitySet hq hγ (c • Z)).1
      dsimp only at hsum; rw [← hsum, hmul p hp]
      exact mul_le_mul_of_nonneg_left
        ((isGreatest_sum_mul_tvAmbiguitySet hq hγ Z).2 ⟨p, hp, rfl⟩) hc
    · obtain ⟨p, hp, hsum⟩ := (isGreatest_sum_mul_tvAmbiguitySet hq hγ Z).1
      dsimp only at hsum; rw [← hsum, ← hmul p hp]
      exact (isGreatest_sum_mul_tvAmbiguitySet hq hγ (c • Z)).2 ⟨p, hp, rfl⟩
  · obtain ⟨p, hp, hsum⟩ := (isGreatest_sum_mul_tvAmbiguitySet hq hγ (Z₁ + Z₂)).1
    dsimp only at hsum; rw [← hsum]
    have hsplit : ∑ ω : Ω, p ω * (Z₁ + Z₂) ω = (∑ ω : Ω, p ω * Z₁ ω) + ∑ ω : Ω, p ω * Z₂ ω := by
      simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hsplit]
    exact add_le_add ((isGreatest_sum_mul_tvAmbiguitySet hq hγ Z₁).2 ⟨p, hp, rfl⟩)
      ((isGreatest_sum_mul_tvAmbiguitySet hq hγ Z₂).2 ⟨p, hp, rfl⟩)

/-- `tvRisk q γ` is a convex risk measure on `Ω → ℝ` for `hq : IsProbDist q` and `γ ∈ [0, 1]`. -/
theorem isConvexRiskMeasure_tvRisk {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) : IsConvexRiskMeasure (1 : Ω → ℝ) (tvRisk q γ) :=
  (isCoherentRiskMeasure_tvRisk hq hγ).isConvexRiskMeasure

/-- For `q` a probability distribution and `γ ∈ [0, 1]`, the worst-case set `tvWorstCaseSet q γ Z`
is nonempty. -/
theorem tvWorstCaseSet_nonempty {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (Z : Ω → ℝ) : (tvWorstCaseSet q γ Z).Nonempty := by
  obtain ⟨p, hp, hsum⟩ := (isGreatest_sum_mul_tvAmbiguitySet hq hγ Z).1
  exact ⟨p, hp, hsum⟩

/-- `tvWorstCaseSet q γ Z` equals the set of maximizers of `r ↦ ∑ ω, r ω * Z ω` over
`tvAmbiguitySet q γ`. -/
theorem tvWorstCaseSet_eq_isMaxOn {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (Z : Ω → ℝ) :
    tvWorstCaseSet q γ Z =
      {p ∈ tvAmbiguitySet q γ |
        IsMaxOn (fun r : Ω → ℝ ↦ ∑ ω : Ω, r ω * Z ω) (tvAmbiguitySet q γ) p} := by
  ext p; simp only [mem_tvWorstCaseSet_iff, Set.mem_ofPred_eq]
  obtain ⟨⟨p₀, hp₀, hsum₀⟩, hmax_ub⟩ := isGreatest_sum_mul_tvAmbiguitySet hq hγ Z
  refine ⟨fun ⟨hp, hsum⟩ ↦ ⟨hp, fun r hr ↦ (hmax_ub ⟨r, hr, rfl⟩).trans_eq hsum.symm⟩,
    fun ⟨hp, hmax⟩ ↦ ⟨hp, le_antisymm (hmax_ub ⟨p, hp, rfl⟩) (hsum₀ ▸ hmax hp₀)⟩⟩

/-- Shift invariance of `tvWorstCaseSet` under `Z ↦ fun ω ↦ c + Z ω`. -/
theorem tvWorstCaseSet_const_add {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) (Z : Ω → ℝ) :
    tvWorstCaseSet q γ (fun ω ↦ c + Z ω) = tvWorstCaseSet q γ Z := by
  have hshift := (isCoherentRiskMeasure_tvRisk hq hγ).map_add_smul Z c
  have hrew : (fun ω ↦ c + Z ω) = Z + c • (1 : Ω → ℝ) := by ext ω; simp [add_comm]
  ext p; simp only [mem_tvWorstCaseSet_iff, and_congr_right_iff]; intro hp
  have hsum : ∑ ω : Ω, p ω * (c + Z ω) = c + ∑ ω : Ω, p ω * Z ω := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.1.sum_eq_one, one_mul]
  rw [hsum, hrew, hshift]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma cats_of_mem_tvWorstCaseSet_of_finVaR_lt {q p : Ω → ℝ} (hq : IsProbDist q)
    (hp : IsProbDist p) {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) {Z : Ω → ℝ}
    (hlt : finVaR q γ Z < Finset.univ.sup' Finset.univ_nonempty Z)
    (htv : finTvDist p q ≤ γ) (hsum : ∑ ω : Ω, p ω * Z ω = tvRisk q γ Z) :
    (∀ ω ∈ tvCat1 q γ Z, p ω = 0) ∧ (∀ ω ∈ tvCat3 q γ Z, p ω = q ω) ∧
      (∀ ω ∈ tvCat2 q γ Z, p ω ≤ q ω) ∧ (∀ ω ∈ tvCat4 Z, q ω ≤ p ω) ∧ finTvDist p q = γ := by
  classical
  rcases hγ.2.eq_or_lt with rfl | hγ1
  · rw [tvRisk_one] at hsum
    have hM_sub : ∑ ω : Ω, p ω * (Finset.univ.sup' Finset.univ_nonempty Z - Z ω) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul, hsum,
        sub_self]
    have hp_z : ∀ ω ∉ tvCat4 Z, p ω = 0 := fun ω hω ↦ by
      have hpt0 : p ω * (Finset.univ.sup' Finset.univ_nonempty Z - Z ω) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun ω' _ ↦
          mul_nonneg (hp.nonneg ω') (sub_nonneg.mpr (Finset.le_sup' Z (Finset.mem_univ ω')))).mp
          hM_sub ω (Finset.mem_univ ω)
      have hltM := lt_of_le_of_ne (Finset.le_sup' Z (Finset.mem_univ ω)) (by simpa using hω)
      exact (mul_eq_zero.mp hpt0).resolve_right (sub_pos.mpr hltM).ne'
    have hp1 : ∀ ω ∈ tvCat1 q 1 Z, p ω = 0 := fun ω h1 ↦
      hp_z ω fun h4 ↦ (Set.disjoint_left.mp (disjoint_tvCat1_tvCat4 hq hγ Z)) h1 h4
    have hp2 : ∀ ω ∈ tvCat2 q 1 Z, p ω = 0 := fun ω h2 ↦
      hp_z ω fun h4 ↦ (Set.disjoint_left.mp (disjoint_tvCat2_tvCat4_of_lt hlt)) h2 h4
    have hp3 : ∀ ω ∈ tvCat3 q 1 Z, p ω = q ω := fun ω h3 ↦ by
      rw [hp_z ω fun h4 ↦ (Set.disjoint_left.mp (disjoint_tvCat3_tvCat4 q 1 Z)) h3 h4,
        q_eq_zero_of_finVaR_one_lt hq (mem_tvCat3_iff.mp h3).1]
    have hp4 : ∀ ω ∈ tvCat4 Z, q ω ≤ p ω := fun ω h4 ↦ by
      rw [q_eq_zero_of_finVaR_one_lt hq (hlt.trans_eq (mem_tvCat4_iff.mp h4).symm)]
      exact hp.nonneg ω
    have htv1 : finTvDist p q = 1 := by
      rw [finTvDist_eq_tvCat4_of_cats hq hp hγ hlt hp1 hp3
        (fun ω h2 ↦ (hp2 ω h2).le.trans (hq.nonneg ω)) hp4]
      have hsub : ∀ ω : Ω, (tvCat4 Z).indicator (fun ω ↦ p ω - q ω) ω = p ω := fun ω ↦ by
        by_cases h4 : ω ∈ tvCat4 Z
        · rw [Set.indicator_of_mem h4,
            q_eq_zero_of_finVaR_one_lt hq (hlt.trans_eq (mem_tvCat4_iff.mp h4).symm), sub_zero]
        · rw [Set.indicator_of_notMem h4, hp_z ω h4]
      simp_rw [hsub, hp.sum_eq_one]
    exact ⟨hp1, hp3, fun ω h2 ↦ (hp2 ω h2).le.trans (hq.nonneg ω), hp4, htv1⟩
  · have hgap := tvRisk_sub_sum_identity hq hp ⟨hγ.1, hγ1⟩ Z; rw [hsum, sub_self] at hgap
    have hMv_pos : 0 < Finset.univ.sup' Finset.univ_nonempty Z - finVaR q γ Z := sub_pos.mpr hlt
    have hterm_nn := fun ω ↦ tvRisk_term_nonneg hq hp ⟨hγ.1, hγ1⟩ Z ω
    have hrem_nn : 0 ≤ (γ - finTvDist p q) *
        (Finset.univ.sup' Finset.univ_nonempty Z - finVaR q γ Z) :=
      mul_nonneg (sub_nonneg.mpr htv) hMv_pos.le
    have hsum_nn : (0 : ℝ) ≤ ∑ ω : Ω,
        (max (p ω - q ω) 0 * (Finset.univ.sup' Finset.univ_nonempty Z - finVaR q γ Z) +
          q ω * max (Z ω - finVaR q γ Z) 0 - p ω * (Z ω - finVaR q γ Z)) :=
      Finset.sum_nonneg fun ω _ ↦ hterm_nn ω
    have hrem0 : (γ - finTvDist p q) *
        (Finset.univ.sup' Finset.univ_nonempty Z - finVaR q γ Z) = 0 := by linarith
    have htv_eq : finTvDist p q = γ := by
      linarith [(mul_eq_zero.mp hrem0).resolve_right hMv_pos.ne']
    have hsum0 : ∑ ω : Ω, (max (p ω - q ω) 0 *
        (Finset.univ.sup' Finset.univ_nonempty Z - finVaR q γ Z) +
        q ω * max (Z ω - finVaR q γ Z) 0 - p ω * (Z ω - finVaR q γ Z)) = 0 := by linarith
    have hpt0 : ∀ ω : Ω, max (p ω - q ω) 0 *
        (Finset.univ.sup' Finset.univ_nonempty Z - finVaR q γ Z) +
        q ω * max (Z ω - finVaR q γ Z) 0 - p ω * (Z ω - finVaR q γ Z) = 0 :=
      fun ω ↦ (Finset.sum_eq_zero_iff_of_nonneg fun ω' _ ↦ hterm_nn ω').mp hsum0 ω
        (Finset.mem_univ ω)
    refine ⟨fun ω h1 ↦ ?_, fun ω h3 ↦ ?_, fun ω h2 ↦ ?_, fun ω h4 ↦ ?_, htv_eq⟩
    · have hltv : Z ω < finVaR q γ Z := mem_tvCat1_iff.mp h1
      have h0 := hpt0 ω; rw [max_eq_right (sub_nonpos.mpr hltv.le), mul_zero, add_zero] at h0
      have ha : 0 ≤ max (p ω - q ω) 0 *
          (Finset.univ.sup' Finset.univ_nonempty Z - finVaR q γ Z) :=
        mul_nonneg (le_max_right _ _) hMv_pos.le
      have hb : 0 ≤ p ω * (finVaR q γ Z - Z ω) :=
        mul_nonneg (hp.nonneg ω) (sub_nonneg.mpr hltv.le)
      exact (mul_eq_zero.mp (by linarith : p ω * (finVaR q γ Z - Z ω) = 0)).resolve_right
        (sub_pos.mpr hltv).ne'
    · have h3p := mem_tvCat3_iff.mp h3
      have h0 := hpt0 ω; rw [max_eq_left (sub_nonneg.mpr h3p.1.le)] at h0
      have hid : max (p ω - q ω) 0 *
          (Finset.univ.sup' Finset.univ_nonempty Z - finVaR q γ Z) +
          q ω * (Z ω - finVaR q γ Z) - p ω * (Z ω - finVaR q γ Z) =
          (max (p ω - q ω) 0 - (p ω - q ω)) * (Z ω - finVaR q γ Z) +
          max (p ω - q ω) 0 * (Finset.univ.sup' Finset.univ_nonempty Z - Z ω) := by ring
      rw [hid] at h0
      have ha : 0 ≤ (max (p ω - q ω) 0 - (p ω - q ω)) * (Z ω - finVaR q γ Z) :=
        mul_nonneg (sub_nonneg.mpr (le_max_left _ _)) (sub_nonneg.mpr h3p.1.le)
      have hb : 0 ≤ max (p ω - q ω) 0 * (Finset.univ.sup' Finset.univ_nonempty Z - Z ω) :=
        mul_nonneg (le_max_right _ _) (sub_nonneg.mpr h3p.2.le)
      have hm0 : max (p ω - q ω) 0 = 0 :=
        (mul_eq_zero.mp (by linarith)).resolve_right (sub_pos.mpr h3p.2).ne'
      have hsub0 : max (p ω - q ω) 0 - (p ω - q ω) = 0 :=
        (mul_eq_zero.mp (by linarith)).resolve_right (sub_pos.mpr h3p.1).ne'
      linarith
    · have h0 := hpt0 ω
      rw [mem_tvCat2_iff.mp h2, sub_self, max_self, mul_zero, mul_zero, add_zero,
        sub_zero] at h0
      linarith [le_max_left (p ω - q ω) 0, (mul_eq_zero.mp h0).resolve_right hMv_pos.ne']
    · have h0 := hpt0 ω; rw [mem_tvCat4_iff.mp h4, max_eq_left hMv_pos.le] at h0
      have hid : (max (p ω - q ω) 0 - (p ω - q ω)) *
          (Finset.univ.sup' Finset.univ_nonempty Z - finVaR q γ Z) = 0 := by linarith
      linarith [le_max_right (p ω - q ω) 0, (mul_eq_zero.mp hid).resolve_right hMv_pos.ne']

/-- **Worst-case distribution characterization (non-flat-tail case)**: when
`finVaR q γ Z < sup' Z` and `γ ∈ (0, 1]`, a vector `p : Ω → ℝ` belongs to `tvWorstCaseSet q γ Z`
iff `IsProbDist p`, `p` vanishes on `tvCat1 q γ Z`, `p` agrees with `q` on `tvCat3 q γ Z`,
`p ≤ q` on `tvCat2 q γ Z` with `tvCat2` mass `finCdf q Z (finVaR q γ Z) - γ`, and `q ≤ p` on
`tvCat4 Z` with `tvCat4` excess mass `γ`. -/
theorem mem_tvWorstCaseSet_iff_of_finVaR_lt {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) {Z : Ω → ℝ}
    (hlt : finVaR q γ Z < Finset.univ.sup' Finset.univ_nonempty Z) (p : Ω → ℝ) :
    p ∈ tvWorstCaseSet q γ Z ↔
      IsProbDist p ∧
        (∀ ω ∈ tvCat1 q γ Z, p ω = 0) ∧
        (∀ ω ∈ tvCat3 q γ Z, p ω = q ω) ∧
        ((∀ ω ∈ tvCat2 q γ Z, p ω ≤ q ω) ∧
          (∑ ω : Ω, (tvCat2 q γ Z).indicator p ω) = finCdf q Z (finVaR q γ Z) - γ) ∧
        ((∀ ω ∈ tvCat4 Z, q ω ≤ p ω) ∧
          (∑ ω : Ω, (tvCat4 Z).indicator (fun ω ↦ p ω - q ω) ω) = γ) := by
  classical
  refine ⟨fun ⟨⟨hp, htv⟩, hsum⟩ ↦ ?_, fun ⟨hp, h1, h3, ⟨h2_le, h2_sum⟩, ⟨h4_ge, h4_sum⟩⟩ ↦ ?_⟩
  · obtain ⟨hp1, hp3, hp2, hp4, htv_eq⟩ :=
      cats_of_mem_tvWorstCaseSet_of_finVaR_lt hq hp hγ hlt htv hsum
    refine ⟨hp, hp1, hp3, ⟨hp2, ?_⟩, ⟨hp4, ?_⟩⟩
    · have hdef : finTvDist p q =
          ∑ ω : Ω, (tvCat1 q γ Z ∪ tvCat2 q γ Z).indicator (fun ω ↦ q ω - p ω) ω := by
        rw [finTvDist_eq_sum_max_sub_symm hp hq]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rcases tvCat_cases q γ Z ω with ha | hb | hc | hd
        · simp [ha, hp1 ω ha, hq.nonneg ω]
        · simp [hb, sub_nonneg.mpr (hp2 ω hb)]
        · have hn1 : ω ∉ tvCat1 q γ Z :=
            fun h1 ↦ (Set.disjoint_left.mp (disjoint_tvCat1_tvCat3 q γ Z)) h1 hc
          have hn2 : ω ∉ tvCat2 q γ Z :=
            fun h2 ↦ (Set.disjoint_left.mp (disjoint_tvCat2_tvCat3 q γ Z)) h2 hc
          simp [hn1, hn2, hp3 ω hc]
        · have hn1 : ω ∉ tvCat1 q γ Z :=
            fun h1 ↦ (Set.disjoint_left.mp (disjoint_tvCat1_tvCat4 hq hγ Z)) h1 hd
          have hn2 : ω ∉ tvCat2 q γ Z :=
            fun h2 ↦ (Set.disjoint_left.mp (disjoint_tvCat2_tvCat4_of_lt hlt)) h2 hd
          simp [hn1, hn2, sub_nonpos.mpr (hp4 ω hd)]
      have hsplit : (∑ ω : Ω, (tvCat1 q γ Z ∪ tvCat2 q γ Z).indicator (fun ω ↦ q ω - p ω) ω) =
          finCdf q Z (finVaR q γ Z) - ∑ ω : Ω, (tvCat2 q γ Z).indicator p ω := by
        have hind : ∀ ω : Ω, (tvCat1 q γ Z ∪ tvCat2 q γ Z).indicator (fun ω ↦ q ω - p ω) ω =
            {ω | Z ω ≤ finVaR q γ Z}.indicator q ω - (tvCat2 q γ Z).indicator p ω := fun ω ↦ by
          by_cases h1 : ω ∈ tvCat1 q γ Z
          · have hn2 : ω ∉ tvCat2 q γ Z :=
              fun h2 ↦ (Set.disjoint_left.mp (disjoint_tvCat1_tvCat2 q γ Z)) h1 h2
            simp [h1, hn2, (mem_tvCat1_iff.mp h1).le, hp1 ω h1]
          · by_cases h2 : ω ∈ tvCat2 q γ Z
            · simp [h1, h2, (mem_tvCat2_iff.mp h2).le]
            · have hnle : ¬ Z ω ≤ finVaR q γ Z :=
                fun hle ↦ hle.lt_or_eq.elim (fun h ↦ h1 h) (fun h ↦ h2 h)
              simp [h1, h2, hnle]
        simp_rw [hind, Finset.sum_sub_distrib, finCdf_apply]
      linarith [htv_eq, hdef, hsplit]
    · rw [← finTvDist_eq_tvCat4_of_cats hq hp hγ hlt hp1 hp3 hp2 hp4, htv_eq]
  · have htv : finTvDist p q = γ :=
      (finTvDist_eq_tvCat4_of_cats hq hp hγ hlt h1 h3 h2_le h4_ge).trans h4_sum
    refine ⟨⟨hp, htv.le⟩, ?_⟩
    rcases hγ.2.eq_or_lt with rfl | hγ1
    · rw [tvRisk_one]
      have hp2_sum : ∑ ω : Ω, (tvCat2 q 1 Z).indicator p ω = 0 := by
        linarith [le_finCdf_finVaR hq hγ Z, finCdf_le_one hq Z (finVaR q 1 Z)]
      have hp2_zero : ∀ ω ∈ tvCat2 q 1 Z, p ω = 0 := fun ω h2 ↦ by
        have hnn : ∀ ω' : Ω, 0 ≤ (tvCat2 q 1 Z).indicator p ω' := fun ω' ↦
          Set.indicator_nonneg (fun _ _ ↦ hp.nonneg _) ω'
        have hle : p ω ≤ ∑ ω' : Ω, (tvCat2 q 1 Z).indicator p ω' := by
          rw [← Set.indicator_of_mem h2 p]
          exact Finset.single_le_sum (fun ω' _ ↦ hnn ω') (Finset.mem_univ ω)
        exact le_antisymm (hle.trans_eq hp2_sum) (hp.nonneg ω)
      have hterm : ∀ ω : Ω, p ω * Z ω = p ω * Finset.univ.sup' Finset.univ_nonempty Z := fun ω ↦ by
        rcases tvCat_cases q 1 Z ω with ha | hb | hc | hd
        · simp [h1 ω ha]
        · simp [hp2_zero ω hb]
        · simp [h3 ω hc, q_eq_zero_of_finVaR_one_lt hq (mem_tvCat3_iff.mp hc).1]
        · rw [mem_tvCat4_iff.mp hd]
      simp_rw [hterm, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
    · have hgap := tvRisk_sub_sum_identity hq hp ⟨hγ.1, hγ1⟩ Z
      have hterms : ∀ ω : Ω,
          max (p ω - q ω) 0 * (Finset.univ.sup' Finset.univ_nonempty Z - finVaR q γ Z) +
            q ω * max (Z ω - finVaR q γ Z) 0 - p ω * (Z ω - finVaR q γ Z) = 0 := fun ω ↦ by
        rcases tvCat_cases q γ Z ω with ha | hb | hc | hd
        · simp [h1 ω ha, hq.nonneg ω, max_eq_right (sub_nonpos.mpr (mem_tvCat1_iff.mp ha).le)]
        · simp [mem_tvCat2_iff.mp hb, sub_nonpos.mpr (h2_le ω hb)]
        · simp [h3 ω hc, max_eq_left (sub_nonneg.mpr (mem_tvCat3_iff.mp hc).1.le)]
        · rw [mem_tvCat4_iff.mp hd, max_eq_left (sub_nonneg.mpr hlt.le),
            max_eq_left (sub_nonneg.mpr (h4_ge ω hd))]; ring
      rw [htv, sub_self, zero_mul, zero_add, Finset.sum_eq_zero (fun ω _ ↦ hterms ω)] at hgap
      linarith

/-- **Worst-case distribution characterization (flat-tail case)**: when `finVaR q γ Z = sup' Z` and
`γ ∈ (0, 1]`, a vector `p : Ω → ℝ` belongs to `tvWorstCaseSet q γ Z` iff `p ∈ tvAmbiguitySet q γ`
and `p` vanishes on `tvCat1 q γ Z`. -/
theorem mem_tvWorstCaseSet_iff_of_finVaR_eq (q : Ω → ℝ) {γ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) {Z : Ω → ℝ}
    (heq : finVaR q γ Z = Finset.univ.sup' Finset.univ_nonempty Z) (p : Ω → ℝ) :
    p ∈ tvWorstCaseSet q γ Z ↔ p ∈ tvAmbiguitySet q γ ∧ ∀ ω ∈ tvCat1 q γ Z, p ω = 0 := by
  have hrisk : tvRisk q γ Z = Finset.univ.sup' Finset.univ_nonempty Z := by
    rcases hγ.2.eq_or_lt with rfl | hγ1
    · exact tvRisk_one q Z
    · rw [tvRisk_of_mem_Ioo q ⟨hγ.1, hγ1⟩ Z, heq]
      have hmax0 : ∀ ω : Ω, q ω * max (Z ω - Finset.univ.sup' Finset.univ_nonempty Z) 0 = 0 :=
        fun ω ↦ by
          rw [max_eq_right (sub_nonpos.mpr (Finset.le_sup' Z (Finset.mem_univ ω))), mul_zero]
      simp_rw [hmax0, Finset.sum_const_zero, add_zero]; ring
  refine ⟨fun ⟨hp, hsum⟩ ↦ ⟨hp, fun ω h1 ↦ ?_⟩, fun ⟨hp, hzero⟩ ↦ ⟨hp, ?_⟩⟩
  · have hM_sub : ∑ ω' : Ω, p ω' * (Finset.univ.sup' Finset.univ_nonempty Z - Z ω') = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.1.sum_eq_one, one_mul, hsum,
        hrisk, sub_self]
    have hpt0 : p ω * (Finset.univ.sup' Finset.univ_nonempty Z - Z ω) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun ω' _ ↦
        mul_nonneg (hp.1.nonneg ω') (sub_nonneg.mpr (Finset.le_sup' Z (Finset.mem_univ ω')))).mp
        hM_sub ω (Finset.mem_univ ω)
    exact (mul_eq_zero.mp hpt0).resolve_right (sub_pos.mpr (heq ▸ mem_tvCat1_iff.mp h1)).ne'
  · have hM : ∀ ω : Ω, p ω * Z ω = p ω * Finset.univ.sup' Finset.univ_nonempty Z := fun ω ↦ by
      by_cases h1 : ω ∈ tvCat1 q γ Z
      · simp [hzero ω h1]
      · rw [le_antisymm (Finset.le_sup' Z (Finset.mem_univ ω)) (heq ▸ not_lt.mp h1)]
    simp_rw [hM, ← Finset.sum_mul, hp.1.sum_eq_one, one_mul, hrisk]

end PrimalCategories

end DiscreteRiskRepresentation

/-! ### Non-vacuity witnesses on `Fin 2` -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: uniform nominal `q = (1/2, 1/2)` with `γ = 1/2` gives
`tvRisk q (1/2) Z = 2` on `Z = (0, 2)` and attains the supremum at a worst-case distribution. -/
theorem exists_tvRisk_witness_fin2 :
    ∃ (q : Fin 2 → ℝ) (Z : Fin 2 → ℝ), IsProbDist q ∧
      tvRisk q (1 / 2) Z = 2 ∧ (tvWorstCaseSet q (1 / 2) Z).Nonempty := by
  let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let Z : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
  have hq : IsProbDist q := ⟨fun _ ↦ by norm_num, by simp [q]⟩
  have hsup : Finset.univ.sup' Finset.univ_nonempty Z = 2 := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
      (Finset.le_sup' Z (Finset.mem_univ (1 : Fin 2)))
    fin_cases i <;> simp [Z]
  have hvar : finVaR q (1 / 2) Z = 0 := by
    rw [finVaR_def]
    have hset : {η : ℝ | 1 / 2 ≤ finCdf q Z η} = Set.Ici 0 := by
      ext η
      simp only [Set.mem_ofPred_eq, Set.mem_Ici, finCdf_apply, Fin.sum_univ_two, q, Z]
      by_cases h0 : 0 ≤ η <;> by_cases h2 : 2 ≤ η <;> simp [h0, h2]
      linarith
    rw [hset, csInf_Ici]
  have hrisk : tvRisk q (1 / 2) Z = 2 := by
    rw [tvRisk_of_mem_Ioo q ⟨by norm_num, by norm_num⟩ Z, hsup, hvar, Fin.sum_univ_two]
    simp [q, Z]; norm_num
  exact ⟨q, Z, hq, hrisk, tvWorstCaseSet_nonempty hq ⟨by norm_num, by norm_num⟩ Z⟩

end Witnesses

end ProbabilityTheory
