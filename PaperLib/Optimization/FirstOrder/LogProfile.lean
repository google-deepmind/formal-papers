module

public import PaperLib.Optimization.MonotoneEquation.DiscreteRate
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Log-Scaled Performance Profiles and Moré–Wild Data Profiles

Base-2 logarithmic Dolan–Moré performance profiles with finite failure capping (`β * r_max`) and
Moré–Wild simplex-gradient-normalized data profiles (linear and base-2 logarithmic), built on
`MonotoneEquation.minSolverCost`, `MonotoneEquation.perfRatio`, and `MonotoneEquation.perfProfile`.

## Main declarations

- Maximum ratio: `maxSolvedPerfRatio`, `one_le_maxSolvedPerfRatio`, `maxSolvedPerfRatio_pos`,
  `div_minSolverCost_le_maxSolvedPerfRatio`, `exists_eq_maxSolvedPerfRatio`,
  `le_maxSolvedPerfRatio_of_exists`, `maxSolvedPerfRatio_le`.
- Capped ratio: `cappedPerfRatio`, `cappedPerfRatio_of_solves`, `cappedPerfRatio_of_not_solves`,
  `one_le_cappedPerfRatio`, `cappedPerfRatio_pos`, `cappedPerfRatio_le_cap`,
  `cappedPerfRatio_le_maxSolvedPerfRatio_of_solves`,
  `maxSolvedPerfRatio_lt_cappedPerfRatio_of_not_solves`.
- Log profile: `logPerfProfile`, `logPerfProfile_nonneg`, `logPerfProfile_le_one`,
  `logPerfProfile_mono`, `logPerfProfile_eq_perfProfile_two_rpow`, `logPerfProfile_zero_eq`,
  `logPerfProfile_at_log_max_eq_successRate`, `logPerfProfile_eq_one_of_ge_cap`.
- Moré–Wild data profiles: `dataRatio`, `dataProfile`, `dataProfile_mono`,
  `dataProfile_le_successRate`, `dataProfile_eq_successRate_of_forall_le`,
  `dataProfile_eq_successRate_of_sup'_le`, `logDataProfile`,
  `logDataProfile_eq_card_filter_logb`, `logDataProfile_mono`,
  `logDataProfile_eq_successRate_of_forall_logb_le`.
- `Fin 2` witnesses & sharpness: `maxSolvedPerfRatio_fin2_witness`, `logPerfProfile_fin2_witness`,
  `logPerfProfile_beta_one_sharpness`, `dataProfile_fin2_witness`.

## References

* Anugrah Jo Joshy, John T. Hwang, *OpenSQP: A Reconfigurable Open-Source SQP Algorithm in
  Python for Nonlinear Optimization*, arXiv:2512.05392 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

open MonotoneEquation (minSolverCost perfRatio perfProfile)

private lemma card_filter_div_le_one {ι : Type*} (P : Finset ι) (p : ι → Prop) [DecidablePred p] :
    ((P.filter p).card : ℝ) / (P.card : ℝ) ≤ 1 := by
  by_cases hP : P.card = 0
  · simp [hP]
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hP)]
    exact_mod_cast Finset.card_filter_le P p

private lemma card_filter_div_le {ι : Type*} (P : Finset ι) {p q : ι → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ x ∈ P, p x → q x) :
    ((P.filter p).card : ℝ) / (P.card : ℝ) ≤ ((P.filter q).card : ℝ) / (P.card : ℝ) :=
  div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card fun x hx ↦
    let ⟨hxP, hxp⟩ := Finset.mem_filter.1 hx; Finset.mem_filter.2 ⟨hxP, h x hxP hxp⟩)
    (Nat.cast_nonneg _)

private lemma card_filter_div_eq {ι : Type*} (P : Finset ι) {p q : ι → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ x ∈ P, p x ↔ q x) :
    ((P.filter p).card : ℝ) / (P.card : ℝ) = ((P.filter q).card : ℝ) / (P.card : ℝ) := by
  congr 3; ext x; simp only [Finset.mem_filter, and_congr_right_iff]; exact h x

section PerformanceProfile
variable {σ ι : Type*} (S : Finset σ) (P : Finset ι) (solves : σ → ι → Prop) (cost : σ → ι → ℝ)

/-! ### Section 1: Maximum Solved Performance Ratio -/

/-- Maximum finite ratio `cost s p / minSolverCost S solves cost p` over solved `(s, p) ∈ S ×ˢ P`,
or `0` if empty. -/
noncomputable def maxSolvedPerfRatio : ℝ := by
  classical
  exact if h : ((S ×ˢ P).filter (fun sp ↦ solves sp.1 sp.2)).Nonempty then
    ((S ×ˢ P).filter (fun sp ↦ solves sp.1 sp.2)).sup' h
      (fun sp ↦ cost sp.1 sp.2 / minSolverCost S solves cost sp.2)
  else 0

theorem maxSolvedPerfRatio_def [DecidablePred (fun sp : σ × ι ↦ solves sp.1 sp.2)]
    (h : ((S ×ˢ P).filter (fun sp ↦ solves sp.1 sp.2)).Nonempty) :
    maxSolvedPerfRatio S P solves cost = ((S ×ˢ P).filter (fun sp ↦ solves sp.1 sp.2)).sup' h
      (fun sp ↦ cost sp.1 sp.2 / minSolverCost S solves cost sp.2) := by
  unfold maxSolvedPerfRatio; split_ifs with h'
  · congr 1; ext sp; simp
  · exact absurd (by convert h using 1; ext sp; simp) h'

/-- If no solver in `S` solves any problem in `P`, `maxSolvedPerfRatio` defaults to `0`. -/
theorem maxSolvedPerfRatio_eq_zero_of_not_exists (hnone : ¬ ∃ s ∈ S, ∃ p ∈ P, solves s p) :
    maxSolvedPerfRatio S P solves cost = 0 := by
  classical
  unfold maxSolvedPerfRatio; split_ifs with h
  · obtain ⟨⟨s, p⟩, hm⟩ := h; rw [Finset.mem_filter, Finset.mem_product] at hm
    exact absurd ⟨s, hm.1.1, p, hm.1.2, hm.2⟩ hnone
  · rfl

@[simp] theorem maxSolvedPerfRatio_empty_left :
    maxSolvedPerfRatio (∅ : Finset σ) P solves cost = 0 :=
  maxSolvedPerfRatio_eq_zero_of_not_exists _ _ _ _ (by simp)

@[simp] theorem maxSolvedPerfRatio_empty_right :
    maxSolvedPerfRatio S (∅ : Finset ι) solves cost = 0 :=
  maxSolvedPerfRatio_eq_zero_of_not_exists _ _ _ _ (by simp)

private lemma solved_nonempty [DecidablePred (fun sp : σ × ι ↦ solves sp.1 sp.2)]
    (hex : ∃ s ∈ S, ∃ p ∈ P, solves s p) :
    ((S ×ˢ P).filter (fun sp ↦ solves sp.1 sp.2)).Nonempty :=
  let ⟨s, hs, p, hp, hsol⟩ := hex
  ⟨(s, p), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs, hp⟩, hsol⟩⟩

/-- Every solved pair `(s, p) ∈ S × P` has ratio at most `maxSolvedPerfRatio`. -/
theorem div_minSolverCost_le_maxSolvedPerfRatio {s : σ} {p : ι}
    (hs : s ∈ S) (hp : p ∈ P) (hsol : solves s p) :
    cost s p / minSolverCost S solves cost p ≤ maxSolvedPerfRatio S P solves cost := by
  classical
  have hm : (s, p) ∈ (S ×ˢ P).filter (fun sp ↦ solves sp.1 sp.2) :=
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs, hp⟩, hsol⟩
  rw [maxSolvedPerfRatio_def _ _ _ _ ⟨(s, p), hm⟩]
  exact Finset.le_sup' (fun sp : σ × ι ↦ cost sp.1 sp.2 / minSolverCost S solves cost sp.2) hm

/-- Any `c` bounded by some solved pair's ratio satisfies `c ≤ maxSolvedPerfRatio`. -/
theorem le_maxSolvedPerfRatio_of_exists {c : ℝ}
    (hex : ∃ s ∈ S, ∃ p ∈ P, solves s p ∧ c ≤ cost s p / minSolverCost S solves cost p) :
    c ≤ maxSolvedPerfRatio S P solves cost :=
  let ⟨_, hs, _, hp, hsol, hle⟩ := hex
  le_trans hle (div_minSolverCost_le_maxSolvedPerfRatio _ _ _ _ hs hp hsol)

/-- Any uniform upper bound `c` on solved pair ratios bounds `maxSolvedPerfRatio`. -/
theorem maxSolvedPerfRatio_le {c : ℝ} (hex : ∃ s ∈ S, ∃ p ∈ P, solves s p)
    (hc : ∀ s ∈ S, ∀ p ∈ P, solves s p → cost s p / minSolverCost S solves cost p ≤ c) :
    maxSolvedPerfRatio S P solves cost ≤ c := by
  classical
  have hne := solved_nonempty S P solves hex; rw [maxSolvedPerfRatio_def _ _ _ _ hne]
  exact Finset.sup'_le hne _ fun sp hsp ↦
    let ⟨hprod, hsol'⟩ := Finset.mem_filter.1 hsp
    let ⟨hs', hp'⟩ := Finset.mem_product.1 hprod; hc sp.1 hs' sp.2 hp' hsol'

/-- `maxSolvedPerfRatio` is attained by some solved pair `(s, p) ∈ S × P`. -/
theorem exists_eq_maxSolvedPerfRatio (hex : ∃ s ∈ S, ∃ p ∈ P, solves s p) :
    ∃ s ∈ S, ∃ p ∈ P, solves s p ∧
      cost s p / minSolverCost S solves cost p = maxSolvedPerfRatio S P solves cost := by
  classical
  have hne := solved_nonempty S P solves hex; rw [maxSolvedPerfRatio_def _ _ _ _ hne]
  obtain ⟨⟨s, p⟩, hm, hEq⟩ := Finset.exists_mem_eq_sup' hne
    (fun sp : σ × ι ↦ cost sp.1 sp.2 / minSolverCost S solves cost sp.2)
  rcases Finset.mem_filter.1 hm with ⟨hprod, hsol⟩
  rcases Finset.mem_product.1 hprod with ⟨hs, hp⟩; exact ⟨s, hs, p, hp, hsol, hEq.symm⟩

/-- Under positive successful costs and a solved pair, `1 ≤ maxSolvedPerfRatio`. -/
theorem one_le_maxSolvedPerfRatio (hex : ∃ s ∈ S, ∃ p ∈ P, solves s p)
    (hpos : ∀ s ∈ S, ∀ p ∈ P, solves s p → 0 < cost s p) :
    1 ≤ maxSolvedPerfRatio S P solves cost := by
  obtain ⟨s, hs, p, hp, hsol⟩ := hex
  have hm := MonotoneEquation.minSolverCost_pos S solves cost ⟨s, hs, hsol⟩
    (fun s' hs' hsol' ↦ hpos s' hs' p hp hsol')
  exact le_trans ((one_le_div hm).2 (MonotoneEquation.minSolverCost_le S solves cost hs hsol))
    (div_minSolverCost_le_maxSolvedPerfRatio _ _ _ _ hs hp hsol)

/-- Under positive successful costs and a solved pair, `0 < maxSolvedPerfRatio`. -/
theorem maxSolvedPerfRatio_pos (hex : ∃ s ∈ S, ∃ p ∈ P, solves s p)
    (hpos : ∀ s ∈ S, ∀ p ∈ P, solves s p → 0 < cost s p) :
    0 < maxSolvedPerfRatio S P solves cost :=
  lt_of_lt_of_le zero_lt_one (one_le_maxSolvedPerfRatio _ _ _ _ hex hpos)

/-! ### Section 2: Capped Performance Ratio -/

/-- Capped Dolan–Moré ratio with failure multiplier `β`: `cost s p / minSolverCost` if solved,
else `β * maxSolvedPerfRatio`. -/
noncomputable def cappedPerfRatio (β : ℝ) (s : σ) (p : ι) : ℝ := by
  classical exact if solves s p then cost s p / minSolverCost S solves cost p
    else β * maxSolvedPerfRatio S P solves cost

theorem cappedPerfRatio_def (β : ℝ) (s : σ) (p : ι) [Decidable (solves s p)] :
    cappedPerfRatio S P solves cost β s p = if solves s p then
      cost s p / minSolverCost S solves cost p else β * maxSolvedPerfRatio S P solves cost := by
  unfold cappedPerfRatio; split_ifs <;> rfl

@[simp] theorem cappedPerfRatio_of_solves {β : ℝ} {s : σ} {p : ι} (hsol : solves s p) :
    cappedPerfRatio S P solves cost β s p = cost s p / minSolverCost S solves cost p := by
  classical simp [cappedPerfRatio, hsol]

@[simp] theorem cappedPerfRatio_of_not_solves {β : ℝ} {s : σ} {p : ι} (hnot : ¬ solves s p) :
    cappedPerfRatio S P solves cost β s p = β * maxSolvedPerfRatio S P solves cost := by
  classical simp [cappedPerfRatio, hnot]

/-- On any solved pair `(s, p) ∈ S × P`, `cappedPerfRatio ≤ maxSolvedPerfRatio`. -/
theorem cappedPerfRatio_le_maxSolvedPerfRatio_of_solves {β : ℝ} {s : σ} {p : ι}
    (hs : s ∈ S) (hp : p ∈ P) (hsol : solves s p) :
    cappedPerfRatio S P solves cost β s p ≤ maxSolvedPerfRatio S P solves cost := by
  rw [cappedPerfRatio_of_solves _ _ _ _ hsol]
  exact div_minSolverCost_le_maxSolvedPerfRatio _ _ _ _ hs hp hsol

section PositiveCost
variable (hex : ∃ s' ∈ S, ∃ p' ∈ P, solves s' p')
  (hpos : ∀ s' ∈ S, ∀ p' ∈ P, solves s' p' → 0 < cost s' p')
include hex hpos

/-- For `1 ≤ β`, positive successful costs, and a solved pair, `1 ≤ cappedPerfRatio`. -/
theorem one_le_cappedPerfRatio {β : ℝ} {s : σ} {p : ι} (hs : s ∈ S) (hp : p ∈ P) (hβ : 1 ≤ β) :
    1 ≤ cappedPerfRatio S P solves cost β s p := by
  by_cases hsol : solves s p
  · rw [cappedPerfRatio_of_solves _ _ _ _ hsol]
    exact (one_le_div (MonotoneEquation.minSolverCost_pos S solves cost ⟨s, hs, hsol⟩
      (fun s' hs' hsol' ↦ hpos s' hs' p hp hsol'))).2
      (MonotoneEquation.minSolverCost_le S solves cost hs hsol)
  · rw [cappedPerfRatio_of_not_solves _ _ _ _ hsol]
    nlinarith [one_le_maxSolvedPerfRatio _ _ _ _ hex hpos]

/-- For `0 < β`, positive successful costs, and a solved pair, `0 < cappedPerfRatio`. -/
theorem cappedPerfRatio_pos {β : ℝ} {s : σ} {p : ι} (hs : s ∈ S) (hp : p ∈ P) (hβ : 0 < β) :
    0 < cappedPerfRatio S P solves cost β s p := by
  by_cases hsol : solves s p
  · rw [cappedPerfRatio_of_solves _ _ _ _ hsol]
    exact div_pos (hpos s hs p hp hsol) (MonotoneEquation.minSolverCost_pos S solves cost
      ⟨s, hs, hsol⟩ (fun s' hs' hsol' ↦ hpos s' hs' p hp hsol'))
  · rw [cappedPerfRatio_of_not_solves _ _ _ _ hsol]
    exact mul_pos hβ (maxSolvedPerfRatio_pos _ _ _ _ hex hpos)

/-- For `1 < β`, every unsolved pair satisfies `maxSolvedPerfRatio < cappedPerfRatio`. -/
theorem maxSolvedPerfRatio_lt_cappedPerfRatio_of_not_solves {β : ℝ} {s : σ} {p : ι}
    (hβ : 1 < β) (hnot : ¬ solves s p) :
    maxSolvedPerfRatio S P solves cost < cappedPerfRatio S P solves cost β s p := by
  rw [cappedPerfRatio_of_not_solves _ _ _ _ hnot]
  exact lt_mul_of_one_lt_left (maxSolvedPerfRatio_pos _ _ _ _ hex hpos) hβ

/-- For `1 ≤ β`, `cappedPerfRatio` never exceeds `β * maxSolvedPerfRatio` on `S × P`. -/
theorem cappedPerfRatio_le_cap {β : ℝ} {s : σ} {p : ι} (hs : s ∈ S) (hp : p ∈ P) (hβ : 1 ≤ β) :
    cappedPerfRatio S P solves cost β s p ≤ β * maxSolvedPerfRatio S P solves cost := by
  by_cases hsol : solves s p
  · exact le_trans (cappedPerfRatio_le_maxSolvedPerfRatio_of_solves _ _ _ _ hs hp hsol)
      (le_mul_of_one_le_left (maxSolvedPerfRatio_pos _ _ _ _ hex hpos).le hβ)
  · rw [cappedPerfRatio_of_not_solves _ _ _ _ hsol]

/-- Pointwise equivalence: `logb 2 (cappedPerfRatio) ≤ τ ↔ perfRatio ≤ 2 ^ τ` for `1 < β` and
`τ ≤ logb 2 (maxSolvedPerfRatio)`. -/
theorem logb_cappedPerfRatio_le_iff_perfRatio_le {β : ℝ} {s : σ} {p : ι} {τ : ℝ}
    (hs : s ∈ S) (hp : p ∈ P) (hβ : 1 < β)
    (hτ : τ ≤ Real.logb 2 (maxSolvedPerfRatio S P solves cost)) :
    Real.logb 2 (cappedPerfRatio S P solves cost β s p) ≤ τ ↔
      perfRatio S solves cost s p ≤ (((2 : ℝ) ^ τ : ℝ) : WithTop ℝ) := by
  by_cases hsol : solves s p
  · have hr := div_pos (hpos s hs p hp hsol) (MonotoneEquation.minSolverCost_pos S solves cost
      ⟨s, hs, hsol⟩ (fun s' hs' hsol' ↦ hpos s' hs' p hp hsol'))
    rw [cappedPerfRatio_of_solves _ _ _ _ hsol, MonotoneEquation.perfRatio_of_solves _ _ _ hsol,
      WithTop.coe_le_coe, Real.logb_le_iff_le_rpow one_lt_two hr]
  · rw [MonotoneEquation.perfRatio_eq_top_of_not_solves _ _ _ hsol]
    have hlt := Real.logb_lt_logb one_lt_two (maxSolvedPerfRatio_pos _ _ _ _ hex hpos)
      (maxSolvedPerfRatio_lt_cappedPerfRatio_of_not_solves _ _ _ _ hex hpos hβ hsol)
    exact ⟨fun hle ↦ absurd (le_trans hle hτ) (not_le_of_gt hlt), by simp⟩
end PositiveCost

/-! ### Section 3: Base-2 Log-Scaled Performance Profile -/

/-- Base-2 logarithmic Dolan–Moré performance profile of `s` over `P` with cap factor `β`. -/
noncomputable def logPerfProfile (β : ℝ) (s : σ) (τ : ℝ) : ℝ := by
  classical exact ((P.filter
    (fun p ↦ Real.logb 2 (cappedPerfRatio S P solves cost β s p) ≤ τ)).card : ℝ) / (P.card : ℝ)

theorem logPerfProfile_def (β : ℝ) (s : σ) (τ : ℝ)
    [DecidablePred (fun p ↦ Real.logb 2 (cappedPerfRatio S P solves cost β s p) ≤ τ)] :
    logPerfProfile S P solves cost β s τ = ((P.filter
      (fun p ↦ Real.logb 2 (cappedPerfRatio S P solves cost β s p) ≤ τ)).card : ℝ) / (P.card : ℝ) :=
  by unfold logPerfProfile; congr 3; ext p; simp

@[simp] theorem logPerfProfile_empty (β : ℝ) (s : σ) (τ : ℝ) :
    logPerfProfile S (∅ : Finset ι) solves cost β s τ = 0 := by classical simp [logPerfProfile_def]

/-- Nonnegativity of `logPerfProfile`. -/
theorem logPerfProfile_nonneg (β : ℝ) (s : σ) (τ : ℝ) :
    0 ≤ logPerfProfile S P solves cost β s τ := by classical rw [logPerfProfile_def]; positivity

/-- Upper bound `logPerfProfile ≤ 1`. -/
theorem logPerfProfile_le_one (β : ℝ) (s : σ) (τ : ℝ) :
    logPerfProfile S P solves cost β s τ ≤ 1 := by
  classical rw [logPerfProfile_def]; exact card_filter_div_le_one P _

/-- Monotonicity of `logPerfProfile` in `τ`. -/
theorem logPerfProfile_mono (β : ℝ) (s : σ) : Monotone (logPerfProfile S P solves cost β s) := by
  classical intro τ₁ τ₂ hτ; rw [logPerfProfile_def, logPerfProfile_def]
  exact card_filter_div_le P fun _ _ hle ↦ le_trans hle hτ

section PositiveCostProfile
variable (hex : ∃ s' ∈ S, ∃ p' ∈ P, solves s' p')
  (hpos : ∀ s' ∈ S, ∀ p' ∈ P, solves s' p' → 0 < cost s' p')
include hex hpos

/-- Equivalence with `MonotoneEquation.perfProfile` at `2 ^ τ` for `1 < β` and
`τ ≤ logb 2 (maxSolvedPerfRatio)`. -/
theorem logPerfProfile_eq_perfProfile_two_rpow {β : ℝ} {s : σ} {τ : ℝ} (hs : s ∈ S) (hβ : 1 < β)
    (hτ : τ ≤ Real.logb 2 (maxSolvedPerfRatio S P solves cost)) :
    logPerfProfile S P solves cost β s τ = perfProfile S P solves cost s ((2 : ℝ) ^ τ) := by
  classical rw [logPerfProfile_def, MonotoneEquation.perfProfile_def]
  exact card_filter_div_eq P fun p hp ↦
    logb_cappedPerfRatio_le_iff_perfRatio_le _ _ _ _ hex hpos hs hp hβ hτ

/-- At `τ = 0`, `logPerfProfile` equals the fraction of problems solved with minimum cost. -/
theorem logPerfProfile_zero_eq {β : ℝ} {s : σ} (hs : s ∈ S) (hβ : 1 < β)
    [DecidablePred (fun p ↦ solves s p ∧ cost s p = minSolverCost S solves cost p)] :
    logPerfProfile S P solves cost β s 0 = ((P.filter (fun p ↦
      solves s p ∧ cost s p = minSolverCost S solves cost p)).card : ℝ) / (P.card : ℝ) := by
  rw [logPerfProfile_eq_perfProfile_two_rpow _ _ _ _ hex hpos hs hβ
    (Real.logb_nonneg one_lt_two (one_le_maxSolvedPerfRatio _ _ _ _ hex hpos)), Real.rpow_zero]
  exact MonotoneEquation.perfProfile_one_eq S P solves cost hs hpos

/-- At `τ = logb 2 (maxSolvedPerfRatio)` with `1 < β`, `logPerfProfile` equals the exact fraction
of problems in `P` solved by `s`. -/
theorem logPerfProfile_at_log_max_eq_successRate {β : ℝ} {s : σ} (hs : s ∈ S) (hβ : 1 < β)
    [DecidablePred (solves s)] :
    logPerfProfile S P solves cost β s (Real.logb 2 (maxSolvedPerfRatio S P solves cost)) =
      ((P.filter (solves s)).card : ℝ) / (P.card : ℝ) := by
  classical rw [logPerfProfile_def]
  exact card_filter_div_eq P fun p hp ↦ ⟨fun hle ↦ by
      by_contra hnot
      exact not_le_of_gt (Real.logb_lt_logb one_lt_two (maxSolvedPerfRatio_pos _ _ _ _ hex hpos)
        (maxSolvedPerfRatio_lt_cappedPerfRatio_of_not_solves _ _ _ _ hex hpos hβ hnot)) hle,
    fun hsol ↦ Real.logb_le_logb_of_le one_lt_two
      (cappedPerfRatio_pos _ _ _ _ hex hpos hs hp (lt_trans zero_lt_one hβ))
      (cappedPerfRatio_le_maxSolvedPerfRatio_of_solves _ _ _ _ hs hp hsol)⟩

/-- On nonempty `P`, at or above `logb 2 (β * maxSolvedPerfRatio)`, `logPerfProfile = 1`. -/
theorem logPerfProfile_eq_one_of_ge_cap {β : ℝ} {s : σ} {τ : ℝ} (hP : P.Nonempty) (hs : s ∈ S)
    (hβ : 1 ≤ β) (hτ : Real.logb 2 (β * maxSolvedPerfRatio S P solves cost) ≤ τ) :
    logPerfProfile S P solves cost β s τ = 1 := by
  classical
  rw [logPerfProfile_def, Finset.filter_true_of_mem fun p hp ↦ le_trans
    (Real.logb_le_logb_of_le one_lt_two
      (cappedPerfRatio_pos _ _ _ _ hex hpos hs hp (lt_of_lt_of_le zero_lt_one hβ))
      (cappedPerfRatio_le_cap _ _ _ _ hex hpos hs hp hβ)) hτ]
  exact div_self (Nat.cast_ne_zero.2 hP.card_pos.ne')
end PositiveCostProfile
end PerformanceProfile

/-! ### Section 4: Moré–Wild Data Profiles (Linear and Log-Scaled) -/

section DataRatio
variable {σ ι : Type*} (solves : σ → ι → Prop) (evals : σ → ι → ℝ) (dim : ι → ℕ)

/-- Moré–Wild normalized evaluation count in `WithTop ℝ`: `evals s p / (dim p + 1)` or `⊤`. -/
noncomputable def dataRatio (s : σ) (p : ι) : WithTop ℝ := by
  classical exact if solves s p then ((evals s p / ((dim p : ℝ) + 1) : ℝ) : WithTop ℝ) else ⊤

theorem dataRatio_def (s : σ) (p : ι) [Decidable (solves s p)] : dataRatio solves evals dim s p =
    if solves s p then ((evals s p / ((dim p : ℝ) + 1) : ℝ) : WithTop ℝ) else ⊤ := by
  unfold dataRatio; split_ifs <;> rfl

@[simp] theorem dataRatio_of_solves {s : σ} {p : ι} (hsol : solves s p) :
    dataRatio solves evals dim s p = ((evals s p / ((dim p : ℝ) + 1) : ℝ) : WithTop ℝ) := by
  classical simp [dataRatio, hsol]

@[simp] theorem dataRatio_eq_top_of_not_solves {s : σ} {p : ι} (hnot : ¬ solves s p) :
    dataRatio solves evals dim s p = ⊤ := by classical simp [dataRatio, hnot]

/-- Nonnegativity of `dataRatio` in `WithTop ℝ` under nonnegative successful evaluations. -/
theorem dataRatio_nonneg {s : σ} {p : ι} (heval : solves s p → 0 ≤ evals s p) :
    (0 : WithTop ℝ) ≤ dataRatio solves evals dim s p := by
  by_cases hsol : solves s p
  · rw [dataRatio_of_solves _ _ _ hsol]
    exact_mod_cast div_nonneg (heval hsol) (by positivity : (0 : ℝ) ≤ (dim p : ℝ) + 1)
  · rw [dataRatio_eq_top_of_not_solves _ _ _ hsol]; exact le_top

/-- Characterization of `dataRatio ≤ (κ : WithTop ℝ)` via normalized evaluations. -/
theorem dataRatio_le_coe_iff (s : σ) (p : ι) (κ : ℝ) :
    dataRatio solves evals dim s p ≤ (κ : WithTop ℝ) ↔
      solves s p ∧ evals s p / ((dim p : ℝ) + 1) ≤ κ := by
  by_cases hsol : solves s p
  · rw [dataRatio_of_solves _ _ _ hsol, WithTop.coe_le_coe]; simp [hsol]
  · rw [dataRatio_eq_top_of_not_solves _ _ _ hsol]; simp [hsol]
end DataRatio

section DataProfile
variable {σ ι : Type*} (P : Finset ι) (solves : σ → ι → Prop) (evals : σ → ι → ℝ) (dim : ι → ℕ)

/-- Moré–Wild data profile over `P` at budget `κ`: fraction solved in `≤ κ * (dim p + 1)` evals. -/
noncomputable def dataProfile (s : σ) (κ : ℝ) : ℝ := by
  classical exact ((P.filter
    (fun p ↦ dataRatio solves evals dim s p ≤ (κ : WithTop ℝ))).card : ℝ) / (P.card : ℝ)

theorem dataProfile_def (s : σ) (κ : ℝ)
    [DecidablePred (fun p ↦ dataRatio solves evals dim s p ≤ (κ : WithTop ℝ))] :
    dataProfile P solves evals dim s κ = ((P.filter
      (fun p ↦ dataRatio solves evals dim s p ≤ (κ : WithTop ℝ))).card : ℝ) / (P.card : ℝ) := by
  unfold dataProfile; congr 3; ext p; simp

@[simp] theorem dataProfile_empty (s : σ) (κ : ℝ) :
    dataProfile (∅ : Finset ι) solves evals dim s κ = 0 := by classical simp [dataProfile_def]

/-- Nonnegativity of `dataProfile`. -/
theorem dataProfile_nonneg (s : σ) (κ : ℝ) : 0 ≤ dataProfile P solves evals dim s κ := by
  classical rw [dataProfile_def]; positivity

/-- Upper bound `dataProfile ≤ 1`. -/
theorem dataProfile_le_one (s : σ) (κ : ℝ) : dataProfile P solves evals dim s κ ≤ 1 := by
  classical rw [dataProfile_def]; exact card_filter_div_le_one P _

/-- Monotonicity of `dataProfile` in `κ`. -/
theorem dataProfile_mono (s : σ) : Monotone (dataProfile P solves evals dim s) := by
  classical intro κ₁ κ₂ hκ; rw [dataProfile_def, dataProfile_def]
  exact card_filter_div_le P fun _ _ hle ↦ le_trans hle (WithTop.coe_le_coe.2 hκ)

/-- Upper bound `dataProfile ≤ successRate` for every budget `κ`. -/
theorem dataProfile_le_successRate (s : σ) (κ : ℝ) [DecidablePred (solves s)] :
    dataProfile P solves evals dim s κ ≤ ((P.filter (solves s)).card : ℝ) / (P.card : ℝ) := by
  classical rw [dataProfile_def]
  exact card_filter_div_le P fun p _ hle ↦ ((dataRatio_le_coe_iff _ _ _ s p κ).1 hle).1

/-- Once `κ` dominates every solved normalized evaluation count, `dataProfile = successRate`. -/
theorem dataProfile_eq_successRate_of_forall_le {s : σ} {κ : ℝ} [DecidablePred (solves s)]
    (hκ : ∀ p ∈ P, solves s p → evals s p / ((dim p : ℝ) + 1) ≤ κ) :
    dataProfile P solves evals dim s κ = ((P.filter (solves s)).card : ℝ) / (P.card : ℝ) := by
  classical rw [dataProfile_def]
  exact card_filter_div_eq P fun p hp ↦ by
    rw [dataRatio_le_coe_iff]; exact and_iff_left_of_imp (hκ p hp)

/-- Once `κ` exceeds the max solved normalized evaluation count, `dataProfile = successRate`. -/
theorem dataProfile_eq_successRate_of_sup'_le {s : σ} {κ : ℝ} [DecidablePred (solves s)]
    (hne : (P.filter (solves s)).Nonempty)
    (hκ : (P.filter (solves s)).sup' hne (fun p ↦ evals s p / ((dim p : ℝ) + 1)) ≤ κ) :
    dataProfile P solves evals dim s κ = ((P.filter (solves s)).card : ℝ) / (P.card : ℝ) :=
  dataProfile_eq_successRate_of_forall_le P solves evals dim fun _ hp hsol ↦
    le_trans (Finset.le_sup' (fun q ↦ evals s q / ((dim q : ℝ) + 1))
      (Finset.mem_filter.2 ⟨hp, hsol⟩)) hκ

/-- Base-2 logarithmic Moré–Wild data profile at log-budget `τ` (`2 ^ τ` simplex gradients). -/
noncomputable def logDataProfile (s : σ) (τ : ℝ) : ℝ :=
  dataProfile P solves evals dim s ((2 : ℝ) ^ τ)

theorem logDataProfile_def (s : σ) (τ : ℝ) :
    logDataProfile P solves evals dim s τ = dataProfile P solves evals dim s ((2 : ℝ) ^ τ) := rfl

@[simp] theorem logDataProfile_empty (s : σ) (τ : ℝ) :
    logDataProfile (∅ : Finset ι) solves evals dim s τ = 0 := by
  rw [logDataProfile_def, dataProfile_empty]

/-- Under positive evals, `logDataProfile` counts solved `p ∈ P` with
`logb 2 (evals s p / (dim p + 1)) ≤ τ`. -/
theorem logDataProfile_eq_card_filter_logb {s : σ} {τ : ℝ}
    (hpos : ∀ p ∈ P, solves s p → 0 < evals s p)
    [DecidablePred (fun p ↦ solves s p ∧ Real.logb 2 (evals s p / ((dim p : ℝ) + 1)) ≤ τ)] :
    logDataProfile P solves evals dim s τ = ((P.filter (fun p ↦ solves s p ∧
      Real.logb 2 (evals s p / ((dim p : ℝ) + 1)) ≤ τ)).card : ℝ) / (P.card : ℝ) := by
  classical rw [logDataProfile_def, dataProfile_def]
  exact card_filter_div_eq P fun p hp ↦ by
    rw [dataRatio_le_coe_iff]
    exact and_congr_right fun hs ↦
      (Real.logb_le_iff_le_rpow one_lt_two (div_pos (hpos p hp hs) (by positivity))).symm

/-- Monotonicity of `logDataProfile` in `τ`. -/
theorem logDataProfile_mono (s : σ) : Monotone (logDataProfile P solves evals dim s) :=
  fun _ _ hτ ↦ dataProfile_mono _ _ _ _ s (Real.rpow_le_rpow_of_exponent_le one_le_two hτ)

/-- Nonnegativity of `logDataProfile`. -/
theorem logDataProfile_nonneg (s : σ) (τ : ℝ) : 0 ≤ logDataProfile P solves evals dim s τ :=
  dataProfile_nonneg P solves evals dim s _

/-- Upper bound `logDataProfile ≤ 1`. -/
theorem logDataProfile_le_one (s : σ) (τ : ℝ) : logDataProfile P solves evals dim s τ ≤ 1 :=
  dataProfile_le_one P solves evals dim s _

/-- Upper bound `logDataProfile ≤ successRate`. -/
theorem logDataProfile_le_successRate (s : σ) (τ : ℝ) [DecidablePred (solves s)] :
    logDataProfile P solves evals dim s τ ≤ ((P.filter (solves s)).card : ℝ) / (P.card : ℝ) :=
  dataProfile_le_successRate P solves evals dim s _

/-- Once `τ` dominates `logb 2 (evals s p / (dim p + 1))`, `logDataProfile = successRate`. -/
theorem logDataProfile_eq_successRate_of_forall_logb_le {s : σ} {τ : ℝ} [DecidablePred (solves s)]
    (hpos : ∀ p ∈ P, solves s p → 0 < evals s p)
    (hτ : ∀ p ∈ P, solves s p → Real.logb 2 (evals s p / ((dim p : ℝ) + 1)) ≤ τ) :
    logDataProfile P solves evals dim s τ = ((P.filter (solves s)).card : ℝ) / (P.card : ℝ) :=
  dataProfile_eq_successRate_of_forall_le _ _ _ _ fun p hp hsol ↦
    (Real.logb_le_iff_le_rpow one_lt_two
      (div_pos (hpos p hp hsol) (by positivity))).1 (hτ p hp hsol)

end DataProfile

/-! ### Section 5: Concrete `Fin 2 × Fin 2` Witnesses and Sharpness at `β = 1` -/

section BenchmarkWitness

/-- Two-solver, two-problem solve relation: solver `0` solves both; solver `1` solves only `0`. -/
def benchmarkSolves (s p : Fin 2) : Prop := s = 0 ∨ p = 0

/-- Decidability of `benchmarkSolves`. -/
instance : DecidableRel benchmarkSolves := fun s p ↦ inferInstanceAs (Decidable (s = 0 ∨ p = 0))

/-- Positive cost table on `Fin 2 × Fin 2`: costs `4, 2` on problem `0`, and `5` on problem `1`. -/
def benchmarkCost (s p : Fin 2) : ℝ := if p = 0 then (if s = 0 then 4 else 2) else 5

/-- Dimension table on `Fin 2`: `dim 0 = 1` (`dim + 1 = 2`) and `dim 1 = 4` (`dim + 1 = 5`). -/
def benchmarkDim (p : Fin 2) : ℕ := if p = 0 then 1 else 4

/-- Positivity witness confirming `benchmarkCost` is positive everywhere. -/
theorem benchmarkCost_pos (s p : Fin 2) : 0 < benchmarkCost s p := by
  fin_cases s <;> fin_cases p <;> norm_num [benchmarkCost]

private lemma benchmark_hex : ∃ s ∈ (Finset.univ : Finset (Fin 2)),
    ∃ p ∈ (Finset.univ : Finset (Fin 2)), benchmarkSolves s p :=
  ⟨0, Finset.mem_univ _, 0, Finset.mem_univ _, Or.inl rfl⟩

private lemma benchmark_filter_one :
    (Finset.univ : Finset (Fin 2)).filter (benchmarkSolves 1) = {0} := by
  ext p; fin_cases p <;> simp [benchmarkSolves]

private lemma minSolverCost_benchmark_zero :
    minSolverCost (Finset.univ : Finset (Fin 2)) benchmarkSolves benchmarkCost 0 = 2 := by
  refine le_antisymm ?_ (MonotoneEquation.le_minSolverCost _ _ _
    ⟨1, Finset.mem_univ _, Or.inr rfl⟩ fun s _ _ ↦ by fin_cases s <;> norm_num [benchmarkCost])
  simpa [benchmarkCost] using MonotoneEquation.minSolverCost_le Finset.univ benchmarkSolves
    benchmarkCost (Finset.mem_univ (1 : Fin 2)) (show benchmarkSolves 1 0 from Or.inr rfl)

private lemma minSolverCost_benchmark_one :
    minSolverCost (Finset.univ : Finset (Fin 2)) benchmarkSolves benchmarkCost 1 = 5 := by
  refine le_antisymm ?_ (MonotoneEquation.le_minSolverCost _ _ _
    ⟨0, Finset.mem_univ _, Or.inl rfl⟩ fun s _ _ ↦ by fin_cases s <;> norm_num [benchmarkCost])
  simpa [benchmarkCost] using MonotoneEquation.minSolverCost_le Finset.univ benchmarkSolves
    benchmarkCost (Finset.mem_univ (0 : Fin 2)) (show benchmarkSolves 0 1 from Or.inl rfl)

/-- Exact maximum solved performance ratio on the `Fin 2 × Fin 2` benchmark (`r_max = 2`). -/
theorem maxSolvedPerfRatio_fin2_witness :
    maxSolvedPerfRatio (Finset.univ : Finset (Fin 2)) Finset.univ
      benchmarkSolves benchmarkCost = 2 := by
  refine le_antisymm (maxSolvedPerfRatio_le _ _ _ _ benchmark_hex fun s _ p _ hsol ↦ ?_)
    (le_maxSolvedPerfRatio_of_exists _ _ _ _ ⟨0, Finset.mem_univ _, 0, Finset.mem_univ _,
      Or.inl rfl, by rw [minSolverCost_benchmark_zero]; norm_num [benchmarkCost]⟩)
  revert s p hsol
  simp [Fin.forall_fin_two, benchmarkSolves, benchmarkCost,
    minSolverCost_benchmark_zero, minSolverCost_benchmark_one]; norm_num

/-- Exact base-2 log performance profile values on `Fin 2 × Fin 2` with `β = 2`, matching
`MonotoneEquation.perfProfile` at `τ = 0` (`2 ^ 0 = 1`) and `τ = logb 2 r_max` (`2 ^ 1 = 2`). -/
theorem logPerfProfile_fin2_witness :
    let S : Finset (Fin 2) := Finset.univ
    let rMax := maxSolvedPerfRatio S S benchmarkSolves benchmarkCost
    rMax = 2 ∧ logPerfProfile S S benchmarkSolves benchmarkCost 2 0 0 = 1 / 2 ∧
    logPerfProfile S S benchmarkSolves benchmarkCost 2 0 (Real.logb 2 rMax) = 1 ∧
    logPerfProfile S S benchmarkSolves benchmarkCost 2 1 0 = 1 / 2 ∧
    logPerfProfile S S benchmarkSolves benchmarkCost 2 1 (Real.logb 2 rMax) = 1 / 2 ∧
    logPerfProfile S S benchmarkSolves benchmarkCost 2 1 (Real.logb 2 (2 * rMax)) = 1 ∧
    (∀ s : Fin 2, logPerfProfile S S benchmarkSolves benchmarkCost 2 s 0 =
      perfProfile S S benchmarkSolves benchmarkCost s 1) ∧
    (∀ s : Fin 2, logPerfProfile S S benchmarkSolves benchmarkCost 2 s (Real.logb 2 rMax) =
      perfProfile S S benchmarkSolves benchmarkCost s 2) := by
  classical
  set S : Finset (Fin 2) := Finset.univ
  have hrMax := maxSolvedPerfRatio_fin2_witness
  have hp : ∀ s ∈ S, ∀ p ∈ S, benchmarkSolves s p → 0 < benchmarkCost s p :=
    fun s _ p _ _ ↦ benchmarkCost_pos s p
  refine ⟨hrMax, ?_, ?_, ?_, ?_, ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [logPerfProfile_zero_eq _ _ _ _ benchmark_hex hp (Finset.mem_univ _) one_lt_two,
      show S.filter (fun p ↦ benchmarkSolves 0 p ∧
        benchmarkCost 0 p = minSolverCost S benchmarkSolves benchmarkCost p) = {1} by
        ext p; fin_cases p <;> simp [S, benchmarkSolves, benchmarkCost,
          minSolverCost_benchmark_zero, minSolverCost_benchmark_one]]; norm_num [S]
  · rw [logPerfProfile_at_log_max_eq_successRate _ _ _ _ benchmark_hex hp (Finset.mem_univ _)
      one_lt_two, show S.filter (benchmarkSolves 0) = S by ext p; simp [S, benchmarkSolves]]
    norm_num [S]
  · rw [logPerfProfile_zero_eq _ _ _ _ benchmark_hex hp (Finset.mem_univ _) one_lt_two,
      show S.filter (fun p ↦ benchmarkSolves 1 p ∧
        benchmarkCost 1 p = minSolverCost S benchmarkSolves benchmarkCost p) = {0} by
        ext p; fin_cases p <;> simp [S, benchmarkSolves, benchmarkCost,
          minSolverCost_benchmark_zero]]; norm_num [S]
  · rw [logPerfProfile_at_log_max_eq_successRate _ _ _ _ benchmark_hex hp (Finset.mem_univ _)
      one_lt_two, benchmark_filter_one]; norm_num [S]
  · exact logPerfProfile_eq_one_of_ge_cap _ _ _ _ benchmark_hex hp Finset.univ_nonempty
      (Finset.mem_univ _) (by norm_num) le_rfl
  · rw [logPerfProfile_eq_perfProfile_two_rpow _ _ _ _ benchmark_hex hp (Finset.mem_univ _)
      one_lt_two (by rw [hrMax, Real.logb_self_eq_one one_lt_two]; norm_num), Real.rpow_zero]
  · rw [logPerfProfile_eq_perfProfile_two_rpow _ _ _ _ benchmark_hex hp (Finset.mem_univ _)
      one_lt_two le_rfl, hrMax, Real.logb_self_eq_one one_lt_two, Real.rpow_one]

/-- Sharpness counterexample at `β = 1`: solver `1` fails problem `1` (`successRate = 1 / 2 < 1`),
yet `logPerfProfile ... 1 1 (logb 2 r_max) = 1 ≠ 1 / 2`, proving `1 < β` is strictly necessary. -/
theorem logPerfProfile_beta_one_sharpness :
    let S : Finset (Fin 2) := Finset.univ
    (∀ s ∈ S, ∀ p ∈ S, benchmarkSolves s p → 0 < benchmarkCost s p) ∧
    (∃ p ∈ S, ¬ benchmarkSolves 1 p) ∧
    ((S.filter (benchmarkSolves 1)).card : ℝ) / (S.card : ℝ) = 1 / 2 ∧
    ((S.filter (benchmarkSolves 1)).card : ℝ) / (S.card : ℝ) < 1 ∧
    logPerfProfile S S benchmarkSolves benchmarkCost 1 1
      (Real.logb 2 (maxSolvedPerfRatio S S benchmarkSolves benchmarkCost)) = 1 ∧
    logPerfProfile S S benchmarkSolves benchmarkCost 1 1
      (Real.logb 2 (maxSolvedPerfRatio S S benchmarkSolves benchmarkCost)) ≠
      ((S.filter (benchmarkSolves 1)).card : ℝ) / (S.card : ℝ) := by
  set S : Finset (Fin 2) := Finset.univ
  have hrate : ((S.filter (benchmarkSolves 1)).card : ℝ) / (S.card : ℝ) = 1 / 2 := by
    rw [benchmark_filter_one]; norm_num [S]
  have hval := logPerfProfile_eq_one_of_ge_cap S S benchmarkSolves benchmarkCost benchmark_hex
    (fun s _ p _ _ ↦ benchmarkCost_pos s p) Finset.univ_nonempty
    (s := (1 : Fin 2)) (Finset.mem_univ _) (β := 1) le_rfl (by rw [one_mul])
  exact ⟨fun s _ p _ _ ↦ benchmarkCost_pos s p, ⟨1, Finset.mem_univ _, by decide⟩,
    hrate, by linarith [hrate], hval, by rw [hval, hrate]; norm_num⟩

/-- Exact Moré–Wild linear and base-2 log data profile values on `Fin 2 × Fin 2`. -/
theorem dataProfile_fin2_witness :
    let P : Finset (Fin 2) := Finset.univ
    dataProfile P benchmarkSolves benchmarkCost benchmarkDim 0 1 = 1 / 2 ∧
    dataProfile P benchmarkSolves benchmarkCost benchmarkDim 0 2 = 1 ∧
    dataProfile P benchmarkSolves benchmarkCost benchmarkDim 1 1 = 1 / 2 ∧
    dataProfile P benchmarkSolves benchmarkCost benchmarkDim 1 2 = 1 / 2 ∧
    logDataProfile P benchmarkSolves benchmarkCost benchmarkDim 0 0 = 1 / 2 ∧
    logDataProfile P benchmarkSolves benchmarkCost benchmarkDim 0 1 = 1 ∧
    logDataProfile P benchmarkSolves benchmarkCost benchmarkDim 1 0 = 1 / 2 ∧
    logDataProfile P benchmarkSolves benchmarkCost benchmarkDim 1 1 = 1 / 2 := by
  classical
  set P : Finset (Fin 2) := Finset.univ
  have hcard : ∀ (s : Fin 2) (q : Fin 2),
      P.filter (fun p ↦ dataRatio benchmarkSolves benchmarkCost benchmarkDim s p ≤
        ((1 : ℝ) : WithTop ℝ)) = {q} →
      dataProfile P benchmarkSolves benchmarkCost benchmarkDim s 1 = 1 / 2 := fun s q h ↦ by
    rw [dataProfile_def, h]; norm_num [P]
  have h01 := hcard 0 1 (by ext p; fin_cases p <;> rw [Finset.mem_filter, dataRatio_le_coe_iff] <;>
    norm_num [P, benchmarkSolves, benchmarkCost, benchmarkDim])
  have h02 : dataProfile P benchmarkSolves benchmarkCost benchmarkDim 0 2 = 1 := by
    rw [dataProfile_eq_successRate_of_forall_le _ _ _ _ fun p _ _ ↦ by
      fin_cases p <;> norm_num [benchmarkCost, benchmarkDim],
      show P.filter (benchmarkSolves 0) = P by ext p; simp [P, benchmarkSolves]]; norm_num [P]
  have h11 := hcard 1 0 (by ext p; fin_cases p <;> rw [Finset.mem_filter, dataRatio_le_coe_iff] <;>
    norm_num [P, benchmarkSolves, benchmarkCost, benchmarkDim])
  have h12 : dataProfile P benchmarkSolves benchmarkCost benchmarkDim 1 2 = 1 / 2 := by
    rw [dataProfile_eq_successRate_of_forall_le _ _ _ _ fun p _ hsol ↦ by
      fin_cases p; · norm_num [benchmarkCost, benchmarkDim]
      · exact absurd hsol (by decide), benchmark_filter_one]; norm_num [P]
  simp only [logDataProfile_def, Real.rpow_zero, Real.rpow_one]
  exact ⟨h01, h02, h11, h12, h01, h02, h11, h12⟩
end BenchmarkWitness
end Optimization
