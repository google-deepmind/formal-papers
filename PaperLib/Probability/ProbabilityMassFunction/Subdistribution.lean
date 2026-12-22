module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.ProbabilityMassFunction.Marginal

/-!
# Subdistributions, Couplings, and Geometric Retry Laws

This module develops conditional expectation bounds for `PMF.filter`, real-valued subdistributions
(`PMF.IsSubdistribution`) of a target probability mass function on `Option α`, explicit coupling
characterizations (`PMF.subdistributionCoupling`, `PMF.isSubdistribution_iff_exists_coupling`),
recursive i.i.d. product distributions (`PMF.iidPMF`) on arbitrary types, geometric retry laws via
the first non-`none` outcome (`PMF.firstSomeVal`, `PMF.firstSome`), and nontrivial positive and
negative witnesses on `Fin 2`.

## Main declarations

- `PMF.tsum_indicator_ne_top`, `PMF.tsum_indicator_toReal_pos`, `PMF.tsum_indicator_toReal_le_one`,
  `PMF.toReal_filter_apply`, `PMF.sum_filter_toReal_mul_eq`, `PMF.sum_filter_toReal_mul_le_ite`,
  `PMF.sum_filter_toReal_mul_le`: mass bounds, pointwise evaluation, and filtered expectation
  inequalities for `PMF.filter`.
- `PMF.IsSubdistribution`, `PMF.isSubdistribution_def`, `PMF.isSubdistribution_iff`,
  `PMF.isSubdistribution_iff_ennreal`, `PMF.IsSubdistribution.map`,
  `PMF.sum_some_toReal_mul_le_of_isSubdistribution`, `PMF.tsum_sub_some_eq_none`:
  `Option α` subdistribution predicate with failure mass at most $\gamma$, functorial pushforward
  preservation along arbitrary maps, expectation domination, and complement mass identities.
- `PMF.subdistributionCoupling`, `PMF.exists_coupling_of_isSubdistribution`,
  `PMF.isSubdistribution_iff_exists_coupling`: explicit coupling construction on `Option α × α`
  and equivalence between subdistributions and couplings supported on diagonal `some` pairs and
  `none` failures.
- `PMF.iidPMF`, `PMF.iidPMF_apply`, `PMF.map_eval_iidPMF`, `PMF.firstSomeVal`, `PMF.firstSome`,
  `PMF.firstSome_none`, `PMF.firstSome_some`, `PMF.toReal_firstSome_none_le`,
  `PMF.toReal_firstSome_some_le`, `PMF.toReal_firstSome_some_le_of_isSubdistribution`:
  recursive i.i.d. product `PMF` on `Fin n → α`, first-`some` retry reduction over $r$
  independent trials, exact geometric failure and success mass formulas, and real-valued bounds.
- `PMF.exists_nontrivial_isSubdistribution`, `PMF.exists_nontrivial_not_isSubdistribution`,
  `PMF.exists_isSubdistribution_half_not_quarter`, `PMF.exists_firstSome_two_witness`:
  nontrivial positive and negative separation witnesses on `Fin 2` and `Option (Fin 2)`.

## References

* Mohsen Ghaffari, Bernhard Haeupler, Goran Zuzic, *Hop-Constrained Oblivious Routing*,
  arXiv:2011.10446 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PMF

private lemma tsum_option_ennreal {α : Type*} (g : Option α → ℝ≥0∞) :
    ∑' x : Option α, g x = g none + ∑' a : α, g (some a) := by
  rw [← tsum_comp_eq_tsum_of_equiv (Equiv.optionEquivSumPUnit.{0} α).symm,
    Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  simp [tsum_fintype, Equiv.optionEquivSumPUnit_symm_inl,
    Equiv.optionEquivSumPUnit_symm_inr, add_comm]

section FilterExpectation

variable {α : Type*}

/-- The total `ℝ≥0∞` mass assigned to any subset `s : Set α` by a probability mass function `μ`
is finite. -/
lemma tsum_indicator_ne_top (μ : PMF α) (s : Set α) : ∑' a, s.indicator μ a ≠ ⊤ :=
  μ.tsum_coe_indicator_ne_top s

/-- The total `ℝ≥0∞` mass assigned to any subset `s : Set α` by a probability mass function `μ`
is at most `1`. -/
lemma tsum_indicator_le_one (μ : PMF α) (s : Set α) : ∑' a, s.indicator μ a ≤ 1 :=
  (tsum_le_tsum fun _ ↦ Set.indicator_apply_le fun _ ↦ le_rfl).trans_eq μ.tsum_coe

/-- If `s : Set α` intersects `μ.support`, then the total `ℝ≥0∞` mass of `s` under `μ` is
strictly positive. -/
lemma tsum_indicator_pos (μ : PMF α) {s : Set α} (h : ∃ a ∈ s, a ∈ μ.support) :
    0 < ∑' a, s.indicator μ a := by
  obtain ⟨a, has, ha⟩ := h
  exact lt_of_lt_of_le ((μ.apply_pos_iff a).2 ha)
    ((Set.indicator_of_mem has (μ ·)).symm.trans_le (le_tsum (s.indicator μ) a))

/-- If `s : Set α` intersects `μ.support`, then the real mass `(∑' a, s.indicator μ a).toReal`
is strictly positive. -/
lemma tsum_indicator_toReal_pos (μ : PMF α) {s : Set α} (h : ∃ a ∈ s, a ∈ μ.support) :
    0 < (∑' a, s.indicator μ a).toReal :=
  ENNReal.toReal_pos (ne_of_gt (tsum_indicator_pos μ h)) (tsum_indicator_ne_top μ s)

/-- The real mass `(∑' a, s.indicator μ a).toReal` assigned to `s : Set α` by `μ` is at most
`1`. -/
lemma tsum_indicator_toReal_le_one (μ : PMF α) (s : Set α) :
    (∑' a, s.indicator μ a).toReal ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top (tsum_indicator_le_one μ s)).trans_eq ENNReal.toReal_one

/-- Pointwise evaluation of `((μ.filter s h) a).toReal` in terms of `Set.indicator`. -/
lemma toReal_filter_apply_eq_indicator (μ : PMF α) (s : Set α)
    (h : ∃ a ∈ s, a ∈ μ.support) (a : α) :
    ((μ.filter s h) a).toReal =
      s.indicator (fun x ↦ (μ x).toReal) a / (∑' a', s.indicator μ a').toReal := by
  rw [PMF.filter_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_mul_inv]
  by_cases ha : a ∈ s
  · simp [Set.indicator_of_mem ha]
  · simp [Set.indicator_of_notMem ha]

/-- Pointwise evaluation of `((μ.filter s h) a).toReal` in conditional `if-then-else` form. -/
lemma toReal_filter_apply (μ : PMF α) (s : Set α) (h : ∃ a ∈ s, a ∈ μ.support)
    (a : α) [Decidable (a ∈ s)] :
    ((μ.filter s h) a).toReal =
      (if a ∈ s then (μ a).toReal else 0) / (∑' a', s.indicator μ a').toReal := by
  rw [toReal_filter_apply_eq_indicator]
  by_cases ha : a ∈ s <;> simp [ha]

/-- Restriction to `s : Set α` preserves summability of `(μ a).toReal * f a` when `0 ≤ f a`. -/
lemma summable_ite_toReal_mul_of_nonneg (μ : PMF α) (s : Set α) [DecidablePred (· ∈ s)]
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (hf_sum : Summable (fun a ↦ (μ a).toReal * f a)) :
    Summable (fun a ↦ if a ∈ s then (μ a).toReal * f a else 0) := by
  refine Summable.of_nonneg_of_le (fun a ↦ ?_) (fun a ↦ ?_) hf_sum
  · split_ifs
    · exact mul_nonneg ENNReal.toReal_nonneg (hf a)
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact mul_nonneg ENNReal.toReal_nonneg (hf a)

/-- Filtering `μ` on `s` preserves summability of the weighted series `((μ.filter s h) a).toReal *
f a` when `0 ≤ f a` and `fun a ↦ (μ a).toReal * f a` is summable. -/
lemma summable_filter_toReal_mul (μ : PMF α) (s : Set α) (h : ∃ a ∈ s, a ∈ μ.support)
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (hf_sum : Summable (fun a ↦ (μ a).toReal * f a)) :
    Summable (fun a ↦ ((μ.filter s h) a).toReal * f a) := by
  classical
  have hite := summable_ite_toReal_mul_of_nonneg μ s hf hf_sum
  have hmul : Summable (fun a ↦ (if a ∈ s then (μ a).toReal * f a else 0) *
      (∑' a', s.indicator μ a').toReal⁻¹) := hite.mul_right _
  refine hmul.congr fun a ↦ ?_
  rw [toReal_filter_apply, div_eq_mul_inv]
  split_ifs <;> ring

/-- Exact series formula for the expectation of `f` under `μ.filter s h`. -/
theorem tsum_filter_toReal_mul_eq (μ : PMF α) (s : Set α) [DecidablePred (· ∈ s)]
    (h : ∃ a ∈ s, a ∈ μ.support) (f : α → ℝ) :
    ∑' a, ((μ.filter s h) a).toReal * f a =
      (∑' a, if a ∈ s then (μ a).toReal * f a else 0) /
        (∑' a', s.indicator μ a').toReal := by
  have hpt : (fun a ↦ ((μ.filter s h) a).toReal * f a) =
      fun a ↦ (if a ∈ s then (μ a).toReal * f a else 0) *
        (∑' a', s.indicator μ a').toReal⁻¹ := by
    ext a
    rw [toReal_filter_apply, div_eq_mul_inv]
    split_ifs <;> ring
  rw [hpt, tsum_mul_right, div_eq_mul_inv]

/-- Upper bound for the filtered expectation series of a nonnegative function `f` in terms of a
positive lower bound `p` on the conditioning event's mass. -/
theorem tsum_filter_toReal_mul_le_ite (μ : PMF α) (s : Set α) [DecidablePred (· ∈ s)]
    (h : ∃ a ∈ s, a ∈ μ.support) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ (∑' a, s.indicator μ a).toReal) :
    ∑' a, ((μ.filter s h) a).toReal * f a ≤
      p⁻¹ * ∑' a, if a ∈ s then (μ a).toReal * f a else 0 := by
  rw [tsum_filter_toReal_mul_eq, div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ((inv_le_inv₀ (tsum_indicator_toReal_pos μ h) hp0).mpr hp) ?_
  exact tsum_nonneg fun a ↦ by split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg (hf a); rfl]

/-- Upper bound for the filtered expectation series of a nonnegative function `f` by `p⁻¹` times
the unconditional expectation series under `μ`. -/
theorem tsum_filter_toReal_mul_le (μ : PMF α) (s : Set α) (h : ∃ a ∈ s, a ∈ μ.support)
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (hf_sum : Summable (fun a ↦ (μ a).toReal * f a))
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ (∑' a, s.indicator μ a).toReal) :
    ∑' a, ((μ.filter s h) a).toReal * f a ≤ p⁻¹ * ∑' a, (μ a).toReal * f a := by
  classical
  have h1 := tsum_filter_toReal_mul_le_ite μ s h hf hp0 hp
  have h2 : ∑' a, (if a ∈ s then (μ a).toReal * f a else 0) ≤ ∑' a, (μ a).toReal * f a := by
    refine (summable_ite_toReal_mul_of_nonneg μ s hf hf_sum).tsum_le_tsum (fun a ↦ ?_) hf_sum
    split_ifs
    · exact le_rfl
    · exact mul_nonneg ENNReal.toReal_nonneg (hf a)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hp0.le))

/-- On a finite type, exact formula for the expectation of `f` under `μ.filter s h`. -/
theorem sum_filter_toReal_mul_eq [Fintype α] (μ : PMF α) (s : Set α) [DecidablePred (· ∈ s)]
    (h : ∃ a ∈ s, a ∈ μ.support) (f : α → ℝ) :
    ∑ a, ((μ.filter s h) a).toReal * f a =
      (∑ a, if a ∈ s then (μ a).toReal * f a else 0) /
        (∑' a', s.indicator μ a').toReal := by
  simpa only [tsum_fintype] using tsum_filter_toReal_mul_eq μ s h f

/-- On a finite type, upper bound for the filtered expectation of a nonnegative function `f` by
`p⁻¹` times the restricted sum over `s`. -/
theorem sum_filter_toReal_mul_le_ite [Fintype α] (μ : PMF α) (s : Set α)
    [DecidablePred (· ∈ s)] (h : ∃ a ∈ s, a ∈ μ.support) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ (∑' a, s.indicator μ a).toReal) :
    ∑ a, ((μ.filter s h) a).toReal * f a ≤
      p⁻¹ * ∑ a, if a ∈ s then (μ a).toReal * f a else 0 := by
  simpa only [tsum_fintype] using tsum_filter_toReal_mul_le_ite μ s h hf hp0 hp

/-- On a finite type, upper bound for the filtered expectation of a nonnegative function `f` by
`p⁻¹` times the unconditional expectation under `μ`. -/
theorem sum_filter_toReal_mul_le [Fintype α] (μ : PMF α) (s : Set α)
    (h : ∃ a ∈ s, a ∈ μ.support) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ (∑' a, s.indicator μ a).toReal) :
    ∑ a, ((μ.filter s h) a).toReal * f a ≤ p⁻¹ * ∑ a, (μ a).toReal * f a := by
  simpa only [tsum_fintype] using
    tsum_filter_toReal_mul_le μ s h hf (Summable.of_finite) hp0 hp

end FilterExpectation

section Subdistribution

variable {α β : Type*}

/-- A probability mass function `μ : PMF (Option α)` is a `γ`-subdistribution of `ν : PMF α` if
each outcome `some a` carries at most as much mass as `ν a` and the failure probability
`(μ none).toReal` is at most `γ`. -/
def IsSubdistribution (γ : ℝ) (μ : PMF (Option α)) (ν : PMF α) : Prop :=
  (∀ a : α, (μ (some a)).toReal ≤ (ν a).toReal) ∧ (μ none).toReal ≤ γ

/-- Unfolding formula for `PMF.IsSubdistribution`. -/
lemma isSubdistribution_def (γ : ℝ) (μ : PMF (Option α)) (ν : PMF α) :
    IsSubdistribution γ μ ν =
      ((∀ a : α, (μ (some a)).toReal ≤ (ν a).toReal) ∧ (μ none).toReal ≤ γ) :=
  rfl

/-- Characterization of `PMF.IsSubdistribution`. -/
@[simp, grind =]
lemma isSubdistribution_iff {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α} :
    IsSubdistribution γ μ ν ↔
      (∀ a : α, (μ (some a)).toReal ≤ (ν a).toReal) ∧ (μ none).toReal ≤ γ :=
  Iff.rfl

/-- The failure-probability bound `γ` of any subdistribution is nonnegative. -/
lemma IsSubdistribution.nonneg {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α}
    (h : IsSubdistribution γ μ ν) : 0 ≤ γ :=
  ENNReal.toReal_nonneg.trans h.2

/-- Each `some a` real mass of a subdistribution is bounded by `(ν a).toReal`. -/
lemma IsSubdistribution.apply_some_le {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α}
    (h : IsSubdistribution γ μ ν) (a : α) : (μ (some a)).toReal ≤ (ν a).toReal :=
  h.1 a

/-- Each `some a` `ℝ≥0∞` mass of a subdistribution is bounded by `ν a`. -/
lemma IsSubdistribution.apply_some_le_ennreal {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α}
    (h : IsSubdistribution γ μ ν) (a : α) : μ (some a) ≤ ν a :=
  (ENNReal.toReal_le_toReal (μ.apply_ne_top _) (ν.apply_ne_top _)).mp (h.1 a)

/-- The real failure probability `(μ none).toReal` of a `γ`-subdistribution is at most `γ`. -/
lemma IsSubdistribution.apply_none_le {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α}
    (h : IsSubdistribution γ μ ν) : (μ none).toReal ≤ γ :=
  h.2

/-- Characterization of `PMF.IsSubdistribution` using `ℝ≥0∞` domination at `some a`. -/
lemma isSubdistribution_iff_ennreal {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α} :
    IsSubdistribution γ μ ν ↔ (∀ a : α, μ (some a) ≤ ν a) ∧ (μ none).toReal ≤ γ := by
  simp only [isSubdistribution_iff, and_congr_left_iff]
  intro _
  refine forall_congr' fun a ↦ ENNReal.toReal_le_toReal (μ.apply_ne_top _) (ν.apply_ne_top _)

/-- Monotonicity of `PMF.IsSubdistribution` in the failure threshold `γ`. -/
lemma IsSubdistribution.mono {γ₁ γ₂ : ℝ} {μ : PMF (Option α)} {ν : PMF α}
    (h : IsSubdistribution γ₁ μ ν) (hγ : γ₁ ≤ γ₂) : IsSubdistribution γ₂ μ ν :=
  ⟨h.1, h.2.trans hγ⟩

/-- Pushing forward `ν : PMF α` along `some` produces a `0`-subdistribution of `ν`. -/
lemma isSubdistribution_map_some (ν : PMF α) : IsSubdistribution 0 (ν.map some) ν := by
  classical
  rw [isSubdistribution_iff_ennreal]
  refine ⟨fun a ↦ ?_, ?_⟩
  · simp [PMF.map_apply]
  · simp [PMF.map_apply]

/-- Pushforward along `Option.map f` preserves the failure mass at `none`. -/
lemma map_option_map_apply_none (μ : PMF (Option α)) (f : α → β) :
    (μ.map (Option.map f)) none = μ none := by
  classical
  rw [PMF.map_apply, tsum_option_ennreal]
  simp

/-- Pushforward along `Option.map f` evaluates at `some b` as the fiber sum over `f a = b`. -/
lemma map_option_map_apply_some (μ : PMF (Option α)) (f : α → β) (b : β) :
    (μ.map (Option.map f)) (some b) =
      ∑' a : α, @ite _ (b = f a) (Classical.propDecidable _) (μ (some a)) 0 := by
  classical
  rw [PMF.map_apply, tsum_option_ennreal]
  simp

/-- Pushing forward a `γ`-subdistribution along an arbitrary map `f : α → β` yields a
`γ`-subdistribution of `ν.map f`, without injectivity assumptions on `f`. -/
theorem IsSubdistribution.map {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α}
    (f : α → β) (h : IsSubdistribution γ μ ν) :
    IsSubdistribution γ (μ.map (Option.map f)) (ν.map f) := by
  classical
  rw [isSubdistribution_iff_ennreal]
  refine ⟨fun b ↦ ?_, ?_⟩
  · rw [map_option_map_apply_some, PMF.map_apply]
    refine tsum_le_tsum fun a ↦ ?_
    split_ifs
    · exact h.apply_some_le_ennreal a
    · exact le_rfl
  · rw [map_option_map_apply_none]
    exact h.apply_none_le

/-- For a subdistribution `μ` of `ν`, summability of `(ν a).toReal * g a` with `0 ≤ g a` implies
summability of `(μ (some a)).toReal * g a`. -/
lemma summable_some_toReal_mul_of_isSubdistribution {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α}
    (h : IsSubdistribution γ μ ν) {g : α → ℝ} (hg : ∀ a, 0 ≤ g a)
    (hg_sum : Summable (fun a ↦ (ν a).toReal * g a)) :
    Summable (fun a ↦ (μ (some a)).toReal * g a) :=
  Summable.of_nonneg_of_le (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hg a))
    (fun a ↦ mul_le_mul_of_nonneg_right (h.apply_some_le a) (hg a)) hg_sum

/-- Series expectation domination: for a subdistribution `μ` of `ν` and a nonnegative function `g`
with summable `ν`-expectation, `∑' a, (μ (some a)).toReal * g a ≤ ∑' a, (ν a).toReal * g a`. -/
theorem tsum_some_toReal_mul_le_of_isSubdistribution {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α}
    (h : IsSubdistribution γ μ ν) {g : α → ℝ} (hg : ∀ a, 0 ≤ g a)
    (hg_sum : Summable (fun a ↦ (ν a).toReal * g a)) :
    ∑' a, (μ (some a)).toReal * g a ≤ ∑' a, (ν a).toReal * g a :=
  (summable_some_toReal_mul_of_isSubdistribution h hg hg_sum).tsum_le_tsum
    (fun a ↦ mul_le_mul_of_nonneg_right (h.apply_some_le a) (hg a)) hg_sum

/-- Finite expectation domination: on a finite type, for a subdistribution `μ` of `ν` and a
nonnegative function `g`, `∑ a, (μ (some a)).toReal * g a ≤ ∑ a, (ν a).toReal * g a`. -/
theorem sum_some_toReal_mul_le_of_isSubdistribution [Fintype α] {γ : ℝ}
    {μ : PMF (Option α)} {ν : PMF α} (h : IsSubdistribution γ μ ν) {g : α → ℝ}
    (hg : ∀ a, 0 ≤ g a) :
    ∑ a, (μ (some a)).toReal * g a ≤ ∑ a, (ν a).toReal * g a :=
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (h.apply_some_le a) (hg a)

/-- Nonnegativity of the pointwise deficit `(ν a).toReal - (μ (some a)).toReal` for a
subdistribution `μ` of `ν`. -/
lemma toReal_sub_some_nonneg {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α}
    (h : IsSubdistribution γ μ ν) (a : α) :
    0 ≤ (ν a).toReal - (μ (some a)).toReal :=
  sub_nonneg.mpr (h.apply_some_le a)

/-- Whenever `μ (some a) ≤ ν a` for all `a`, the `ℝ≥0∞` pointwise deficits sum to `μ none`. -/
lemma tsum_sub_some_eq_none_of_le {μ : PMF (Option α)} {ν : PMF α}
    (h : ∀ a : α, μ (some a) ≤ ν a) :
    ∑' a : α, (ν a - μ (some a)) = μ none := by
  have hμ : μ none + ∑' a : α, μ (some a) = 1 := by
    rw [← tsum_option_ennreal, μ.tsum_coe]
  have hsum : (∑' a : α, (ν a - μ (some a))) + ∑' a : α, μ (some a) =
      μ none + ∑' a : α, μ (some a) := by
    calc
      (∑' a : α, (ν a - μ (some a))) + ∑' a : α, μ (some a)
          = ∑' a : α, ((ν a - μ (some a)) + μ (some a)) := tsum_add.symm
      _ = ∑' a : α, ν a := tsum_congr fun a ↦ tsub_add_cancel_of_le (h a)
      _ = 1 := ν.tsum_coe
      _ = μ none + ∑' a : α, μ (some a) := hμ.symm
  have hne : ∑' a : α, μ (some a) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hμ)
  exact (ENNReal.add_left_inj hne).mp hsum

/-- Complement mass identity in `ℝ≥0∞`: the deficits `ν a - μ (some a)` sum to `μ none`. -/
theorem tsum_sub_some_eq_none {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α}
    (h : IsSubdistribution γ μ ν) :
    ∑' a : α, (ν a - μ (some a)) = μ none :=
  tsum_sub_some_eq_none_of_le h.apply_some_le_ennreal

/-- The real-valued pointwise deficits `(ν a).toReal - (μ (some a)).toReal` form a summable
family. -/
lemma summable_toReal_sub_some {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α}
    (h : IsSubdistribution γ μ ν) :
    Summable (fun a : α ↦ (ν a).toReal - (μ (some a)).toReal) := by
  have hsum : ∑' a : α, (ν a - μ (some a)) ≠ ⊤ := by
    rw [tsum_sub_some_eq_none h]
    exact μ.apply_ne_top none
  refine (ENNReal.summable_toReal hsum).congr fun a ↦ ?_
  exact ENNReal.toReal_sub_of_le (h.apply_some_le_ennreal a) (ν.apply_ne_top a)

/-- Real-valued complement mass identity: the series of `(ν a).toReal - (μ (some a)).toReal`
equals `(μ none).toReal`. -/
theorem tsum_toReal_sub_some_eq_none {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α}
    (h : IsSubdistribution γ μ ν) :
    ∑' a : α, ((ν a).toReal - (μ (some a)).toReal) = (μ none).toReal := by
  have hpt : (fun a : α ↦ (ν a).toReal - (μ (some a)).toReal) =
      fun a : α ↦ (ν a - μ (some a)).toReal :=
    funext fun a ↦ (ENNReal.toReal_sub_of_le (h.apply_some_le_ennreal a) (ν.apply_ne_top a)).symm
  rw [hpt, ← ENNReal.tsum_toReal_eq fun a ↦ ENNReal.sub_ne_top (ν.apply_ne_top a),
    tsum_sub_some_eq_none h]

/-- Real-valued deficit bound: the series of `(ν a).toReal - (μ (some a)).toReal` is at most
`γ`. -/
theorem tsum_toReal_sub_some_le {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α}
    (h : IsSubdistribution γ μ ν) :
    ∑' a : α, ((ν a).toReal - (μ (some a)).toReal) ≤ γ :=
  (tsum_toReal_sub_some_eq_none h).trans_le h.apply_none_le

/-- Finite `ℝ≥0∞` complement mass identity for subdistributions. -/
theorem sum_sub_some_eq_none [Fintype α] {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α}
    (h : IsSubdistribution γ μ ν) :
    ∑ a : α, (ν a - μ (some a)) = μ none := by
  simpa only [tsum_fintype] using tsum_sub_some_eq_none h

/-- Finite real-valued complement mass identity for subdistributions. -/
theorem sum_toReal_sub_some_eq_none [Fintype α] {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α}
    (h : IsSubdistribution γ μ ν) :
    ∑ a : α, ((ν a).toReal - (μ (some a)).toReal) = (μ none).toReal := by
  simpa only [tsum_fintype] using tsum_toReal_sub_some_eq_none h

/-- Finite real-valued deficit bound for subdistributions. -/
theorem sum_toReal_sub_some_le [Fintype α] {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α}
    (h : IsSubdistribution γ μ ν) :
    ∑ a : α, ((ν a).toReal - (μ (some a)).toReal) ≤ γ :=
  (sum_toReal_sub_some_eq_none h).trans_le h.apply_none_le

/-- Explicit coupling of `μ : PMF (Option α)` and `ν : PMF α` whenever `μ (some a) ≤ ν a` for
all `a : α`: assigns `μ (some a)` to `(some a, a)`, `0` to off-diagonal `(some a, x)`, and the
deficit `ν x - μ (some x)` to `(none, x)`. -/
noncomputable def subdistributionCoupling (μ : PMF (Option α)) (ν : PMF α)
    (h : ∀ a : α, μ (some a) ≤ ν a) : PMF (Option α × α) :=
  ⟨fun p ↦
    match p.1 with
    | some a => Set.indicator {a} (fun _ ↦ μ (some a)) p.2
    | none => ν p.2 - μ (some p.2), by
    rw [CompleteLattice.summable.hasSum_iff, _root_.tsum_prod', tsum_comm]
    have hcol : ∀ y : α, ∑' x : Option α,
        (match x with
        | some a => Set.indicator {a} (fun _ ↦ μ (some a)) y
        | none => ν y - μ (some y)) = ν y := by
      intro y
      rw [tsum_option_ennreal]
      have hsome : ∑' a : α, Set.indicator {a} (fun _ ↦ μ (some a)) y = μ (some y) := by
        rw [tsum_eq_single y]
        · simp
        · intro a ha
          simp [Set.indicator_of_notMem, ha.symm]
      dsimp only
      rw [hsome]
      exact tsub_add_cancel_of_le (h y)
    simp_rw [hcol, ν.tsum_coe]⟩

/-- Function-level unfolding formula for `PMF.subdistributionCoupling`. -/
lemma subdistributionCoupling_def (μ : PMF (Option α)) (ν : PMF α)
    (h : ∀ a : α, μ (some a) ≤ ν a) :
    (subdistributionCoupling μ ν h : Option α × α → ℝ≥0∞) = fun p ↦
      match p.1 with
      | some a => Set.indicator {a} (fun _ ↦ μ (some a)) p.2
      | none => ν p.2 - μ (some p.2) :=
  rfl

/-- Diagonal evaluation of `PMF.subdistributionCoupling` at `(some a, a)`. -/
@[simp, grind =]
lemma subdistributionCoupling_apply_some_self (μ : PMF (Option α)) (ν : PMF α)
    (h : ∀ a : α, μ (some a) ≤ ν a) (a : α) :
    subdistributionCoupling μ ν h (some a, a) = μ (some a) := by
  change Set.indicator {a} (fun _ ↦ μ (some a)) a = μ (some a)
  simp

/-- Off-diagonal evaluation of `PMF.subdistributionCoupling` at `(some a, x)` for `x ≠ a`. -/
lemma subdistributionCoupling_apply_some_of_ne {μ : PMF (Option α)} {ν : PMF α}
    (h : ∀ a : α, μ (some a) ≤ ν a) {a x : α} (hx : x ≠ a) :
    subdistributionCoupling μ ν h (some a, x) = 0 := by
  change Set.indicator {a} (fun _ ↦ μ (some a)) x = 0
  simp [hx]

/-- Failure-row evaluation of `PMF.subdistributionCoupling` at `(none, x)`. -/
@[simp, grind =]
lemma subdistributionCoupling_apply_none (μ : PMF (Option α)) (ν : PMF α)
    (h : ∀ a : α, μ (some a) ≤ ν a) (x : α) :
    subdistributionCoupling μ ν h (none, x) = ν x - μ (some x) :=
  rfl

/-- The first marginal of `PMF.subdistributionCoupling` is `μ`. -/
@[simp]
theorem map_fst_subdistributionCoupling (μ : PMF (Option α)) (ν : PMF α)
    (h : ∀ a : α, μ (some a) ≤ ν a) :
    (subdistributionCoupling μ ν h).map Prod.fst = μ := by
  rw [map_fst_eq_iff]
  rintro (a | a)
  · simpa [subdistributionCoupling_apply_none] using tsum_sub_some_eq_none_of_le h
  · rw [tsum_eq_single a]
    · exact subdistributionCoupling_apply_some_self μ ν h a
    · intro x hx
      exact subdistributionCoupling_apply_some_of_ne h hx

/-- The second marginal of `PMF.subdistributionCoupling` is `ν`. -/
@[simp]
theorem map_snd_subdistributionCoupling (μ : PMF (Option α)) (ν : PMF α)
    (h : ∀ a : α, μ (some a) ≤ ν a) :
    (subdistributionCoupling μ ν h).map Prod.snd = ν := by
  rw [map_snd_eq_iff]
  intro y
  rw [tsum_option_ennreal, subdistributionCoupling_apply_none]
  have hsome : ∑' a : α, subdistributionCoupling μ ν h (some a, y) = μ (some y) := by
    rw [tsum_eq_single y]
    · exact subdistributionCoupling_apply_some_self μ ν h y
    · intro a ha
      exact subdistributionCoupling_apply_some_of_ne h ha.symm
  rw [hsome]
  exact tsub_add_cancel_of_le (h y)

/-- Every point in the support of `PMF.subdistributionCoupling` has first coordinate either
`some p.2` or `none`. -/
theorem mem_support_subdistributionCoupling {μ : PMF (Option α)} {ν : PMF α}
    (h : ∀ a : α, μ (some a) ≤ ν a) {p : Option α × α}
    (hp : p ∈ (subdistributionCoupling μ ν h).support) :
    p.1 = some p.2 ∨ p.1 = none := by
  rcases p with ⟨x | a, y⟩
  · exact Or.inr rfl
  · by_cases hya : y = a
    · subst hya
      exact Or.inl rfl
    · exfalso
      rw [mem_support_iff] at hp
      exact hp (subdistributionCoupling_apply_some_of_ne h hya)

/-- Any subdistribution `μ` of `ν` admits a coupling `π : PMF (Option α × α)` with marginals `μ`
and `ν` whose support lies in `{(some y, y)} ∪ ({none} × Set.univ)`. -/
theorem exists_coupling_of_isSubdistribution {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α}
    (h : IsSubdistribution γ μ ν) :
    ∃ π : PMF (Option α × α),
      π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
        ∀ p ∈ π.support, p.1 = some p.2 ∨ p.1 = none :=
  ⟨subdistributionCoupling μ ν h.apply_some_le_ennreal,
    map_fst_subdistributionCoupling μ ν _,
    map_snd_subdistributionCoupling μ ν _,
    fun _ hp ↦ mem_support_subdistributionCoupling _ hp⟩

/-- Coupling characterization of `PMF.IsSubdistribution`: `μ` is a `γ`-subdistribution of `ν`
if and only if `(μ none).toReal ≤ γ` and there exists a coupling `π : PMF (Option α × α)` with
marginals `μ` and `ν` supported on `p.1 = some p.2 ∨ p.1 = none`. -/
theorem isSubdistribution_iff_exists_coupling {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α} :
    IsSubdistribution γ μ ν ↔
      (∃ π : PMF (Option α × α),
        π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
          ∀ p ∈ π.support, p.1 = some p.2 ∨ p.1 = none) ∧
      (μ none).toReal ≤ γ := by
  refine ⟨fun h ↦ ⟨exists_coupling_of_isSubdistribution h, h.apply_none_le⟩, ?_⟩
  rintro ⟨⟨π, hfst, hsnd, hsupp⟩, hnone⟩
  rw [isSubdistribution_iff_ennreal]
  refine ⟨fun a ↦ ?_, hnone⟩
  have h1 : μ (some a) = π (some a, a) := by
    have hfa := DFunLike.congr_fun hfst (some a)
    rw [map_fst_apply] at hfa
    rw [← hfa, tsum_eq_single a]
    intro y hy
    by_contra hne
    have hmem : (some a, y) ∈ π.support := (π.mem_support_iff _).2 hne
    rcases hsupp _ hmem with hsome | hnone'
    · exact hy (Option.some.inj hsome).symm
    · simp at hnone'
  have h2 : π (some a, a) ≤ ν a := by
    have hsa := DFunLike.congr_fun hsnd a
    rw [map_snd_apply] at hsa
    rw [← hsa]
    exact le_tsum (fun x : Option α ↦ π (x, a)) (some a)
  exact h1.symm ▸ h2

end Subdistribution

section IidAndFirstSome

variable {α : Type*}

/-- Independent `n`-fold product probability mass function on `Fin n → α` formed recursively from
`μ : PMF α`. -/
noncomputable def iidPMF : (n : ℕ) → PMF α → PMF (Fin n → α)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, μ => μ.bind fun hd ↦ (iidPMF n μ).map (Fin.cons hd)

/-- Zero-length i.i.d. product `PMF` is the Dirac mass at `Fin.elim0`. -/
lemma iidPMF_zero (μ : PMF α) : iidPMF 0 μ = PMF.pure Fin.elim0 :=
  rfl

/-- Successor recurrence for `PMF.iidPMF`. -/
lemma iidPMF_succ (n : ℕ) (μ : PMF α) :
    iidPMF (n + 1) μ = μ.bind fun hd ↦ (iidPMF n μ).map (Fin.cons hd) :=
  rfl

/-- Pointwise product evaluation formula for `PMF.iidPMF`. -/
@[simp, grind =]
theorem iidPMF_apply (n : ℕ) (μ : PMF α) (f : Fin n → α) :
    iidPMF n μ f = ∏ i : Fin n, μ (f i) := by
  induction n with
  | zero =>
    have hf : f = Fin.elim0 := Subsingleton.elim f Fin.elim0
    subst hf
    simp [iidPMF_zero]
  | succ n ih =>
    classical
    rw [iidPMF_succ, PMF.bind_apply]
    have hsplit : ∀ hd : α, ((iidPMF n μ).map (Fin.cons hd)) f =
        if hd = f 0 then iidPMF n μ (Fin.tail f) else 0 := by
      intro hd
      rw [PMF.map_apply]
      by_cases hhd : hd = f 0
      · subst hhd
        simp only [↓reduceIte]
        rw [tsum_eq_single (Fin.tail f)]
        · split_ifs with heq
          · rfl
          · exact absurd (Fin.cons_self_tail f).symm heq
        · intro tl htl
          split_ifs with heq
          · exfalso
            apply htl
            have := congrArg Fin.tail heq
            simpa only [Fin.tail_cons] using this.symm
          · rfl
      · simp only [hhd, ↓reduceIte]
        refine tsum_eq_zero_iff.mpr fun tl ↦ ?_
        split_ifs with heq
        · exfalso
          apply hhd
          have := congrArg (fun g : Fin (n + 1) → α ↦ g 0) heq
          simpa only [Fin.cons_zero] using this.symm
        · rfl
    simp_rw [hsplit]
    rw [tsum_eq_single (f 0)]
    · simp only [↓reduceIte]
      rw [ih (Fin.tail f), Fin.prod_univ_succ]
      rfl
    · intro hd hhd
      simp [hhd]

/-- Projecting `PMF.iidPMF n μ` onto any coordinate `i : Fin n` recovers `μ`. -/
@[simp]
theorem map_eval_iidPMF {n : ℕ} (μ : PMF α) (i : Fin n) :
    (iidPMF n μ).map (fun f ↦ f i) = μ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [iidPMF_succ, PMF.map_bind]
      have hconst : (fun hd ↦ ((iidPMF n μ).map (Fin.cons hd)).map
          (fun f : Fin (n + 1) → α ↦ f 0)) = PMF.pure := by
        funext hd
        rw [PMF.map_comp]
        have hfn : ((fun f : Fin (n + 1) → α ↦ f 0) ∘ Fin.cons hd) =
            Function.const (Fin n → α) hd := by
          funext tl
          simp
        rw [hfn, PMF.map_const]
      rw [hconst, PMF.bind_pure]
    · rw [iidPMF_succ, PMF.map_bind]
      have htail : ∀ hd, ((iidPMF n μ).map (Fin.cons hd)).map
          (fun f : Fin (n + 1) → α ↦ f j.succ) = μ := by
        intro hd
        rw [PMF.map_comp]
        have hfn : ((fun f : Fin (n + 1) → α ↦ f j.succ) ∘ Fin.cons hd) =
            fun tl : Fin n → α ↦ tl j := by
          funext tl
          simp
        rw [hfn, ih j]
      simp_rw [htail, PMF.bind_const]

/-- Deterministic scan returning the first `some a` entry in `x : Fin r → Option α` in index
order `0, 1, ..., r - 1`, or `none` if all entries are `none`. -/
def firstSomeVal : ∀ {r : ℕ}, (Fin r → Option α) → Option α
  | 0, _ => none
  | _ + 1, x =>
    match x 0 with
    | some a => some a
    | none => firstSomeVal (Fin.tail x)

/-- Evaluation of `PMF.firstSomeVal` on empty tuples. -/
@[simp, grind =]
lemma firstSomeVal_zero (x : Fin 0 → Option α) : firstSomeVal x = none :=
  rfl

/-- Evaluation of `PMF.firstSomeVal` when the leading entry is `some a`. -/
@[simp, grind =]
lemma firstSomeVal_cons_some {r : ℕ} (a : α) (tl : Fin r → Option α) :
    firstSomeVal (Fin.cons (some a) tl) = some a :=
  rfl

/-- Evaluation of `PMF.firstSomeVal` when the leading entry is `none`. -/
@[simp, grind =]
lemma firstSomeVal_cons_none {r : ℕ} (tl : Fin r → Option α) :
    firstSomeVal (Fin.cons none tl) = firstSomeVal tl :=
  rfl

/-- Evaluating `PMF.firstSomeVal` on a nonempty tuple whose leading coordinate is `some a`. -/
lemma firstSomeVal_succ_of_zero_eq_some {r : ℕ} {x : Fin (r + 1) → Option α} {a : α}
    (hx : x 0 = some a) : firstSomeVal x = some a := by
  rw [← Fin.cons_self_tail x, hx, firstSomeVal_cons_some]

/-- Evaluating `PMF.firstSomeVal` on a nonempty tuple whose leading coordinate is `none`. -/
lemma firstSomeVal_succ_of_zero_eq_none {r : ℕ} {x : Fin (r + 1) → Option α}
    (hx : x 0 = none) : firstSomeVal x = firstSomeVal (Fin.tail x) := by
  conv_lhs => rw [← Fin.cons_self_tail x, hx, firstSomeVal_cons_none]

/-- `PMF.firstSomeVal x` equals `none` if and only if every coordinate `x i` is `none`. -/
lemma firstSomeVal_eq_none_iff {r : ℕ} (x : Fin r → Option α) :
    firstSomeVal x = none ↔ ∀ i : Fin r, x i = none := by
  induction r with
  | zero => simp [firstSomeVal_zero]
  | succ r ih =>
    rw [Fin.forall_fin_succ]
    cases hx0 : x 0 with
    | some a =>
      rw [firstSomeVal_succ_of_zero_eq_some hx0]
      simp
    | none =>
      rw [firstSomeVal_succ_of_zero_eq_none hx0]
      simp only [true_and]
      exact ih (Fin.tail x)

/-- If `PMF.firstSomeVal x = some a`, then some coordinate `x i` equals `some a`. -/
theorem exists_eq_some_of_firstSomeVal_eq_some {r : ℕ} {x : Fin r → Option α} {a : α}
    (h : firstSomeVal x = some a) : ∃ i : Fin r, x i = some a := by
  induction r with
  | zero => simp at h
  | succ r ih =>
    cases hx0 : x 0 with
    | some b =>
      rw [firstSomeVal_succ_of_zero_eq_some hx0] at h
      cases h
      exact ⟨0, hx0⟩
    | none =>
      rw [firstSomeVal_succ_of_zero_eq_none hx0] at h
      obtain ⟨j, hj⟩ := ih h
      exact ⟨j.succ, hj⟩

/-- Independent `r`-trial geometric retry law returning the first non-`none` outcome of `r`
independent draws from `μ : PMF (Option α)`, or `none` if all `r` trials fail. -/
noncomputable def firstSome (r : ℕ) (μ : PMF (Option α)) : PMF (Option α) :=
  (iidPMF r μ).map firstSomeVal

/-- Unfolding formula for `PMF.firstSome`. -/
lemma firstSome_def (r : ℕ) (μ : PMF (Option α)) :
    firstSome r μ = (iidPMF r μ).map firstSomeVal :=
  rfl

/-- Zero retries always return `none`. -/
lemma firstSome_zero (μ : PMF (Option α)) : firstSome 0 μ = PMF.pure none := by
  rw [firstSome_def, iidPMF_zero, PMF.pure_map, firstSomeVal_zero]

/-- Recursive decomposition of `r + 1` retries by conditioning on the first trial. -/
lemma firstSome_succ (r : ℕ) (μ : PMF (Option α)) :
    firstSome (r + 1) μ =
      μ.bind fun hd ↦
        match hd with
        | some a => PMF.pure (some a)
        | none => firstSome r μ := by
  rw [firstSome_def, iidPMF_succ, PMF.map_bind]
  refine congr_arg (μ.bind ·) (funext fun hd ↦ ?_)
  rw [PMF.map_comp]
  cases hd with
  | some a =>
    have hfn : (@firstSomeVal α (r + 1) ∘ Fin.cons (some a)) =
        Function.const (Fin r → Option α) (some a) := by
      funext tl
      exact firstSomeVal_cons_some a tl
    rw [hfn, PMF.map_const]
  | none =>
    have hfn : (@firstSomeVal α (r + 1) ∘ Fin.cons (none : Option α)) = firstSomeVal := by
      funext tl
      exact firstSomeVal_cons_none tl
    rw [hfn, ← firstSome_def]

/-- Exact failure probability of `PMF.firstSome r μ`. -/
@[simp, grind =]
theorem firstSome_none (r : ℕ) (μ : PMF (Option α)) :
    firstSome r μ none = (μ none) ^ r := by
  induction r with
  | zero => simp [firstSome_zero]
  | succ r ih =>
    rw [firstSome_succ, PMF.bind_apply, tsum_option_ennreal, ih]
    simp [pow_succ']

/-- Exact success probability of `PMF.firstSome r μ` at `some a`. -/
@[simp, grind =]
theorem firstSome_some (r : ℕ) (μ : PMF (Option α)) (a : α) :
    firstSome r μ (some a) = μ (some a) * ∑ k ∈ Finset.range r, (μ none) ^ k := by
  induction r with
  | zero => simp [firstSome_zero]
  | succ r ih =>
    rw [firstSome_succ, PMF.bind_apply, tsum_option_ennreal, ih]
    have hsum_some :
        ∑' b : α, μ (some b) * PMF.pure (some b) (some a) = μ (some a) := by
      rw [tsum_eq_single a]
      · simp
      · intro b hb
        simp [hb.symm]
    rw [hsum_some]
    calc
      μ none * (μ (some a) * ∑ k ∈ Finset.range r, μ none ^ k) + μ (some a)
          = μ (some a) + μ (some a) * ∑ k ∈ Finset.range r, μ none ^ (k + 1) := by
            rw [add_comm, mul_left_comm (μ none)]
            congr 2
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            exact (pow_succ' (μ none) k).symm
      _ = μ (some a) * (1 + ∑ k ∈ Finset.range r, μ none ^ (k + 1)) := by
            rw [mul_add, mul_one]
      _ = μ (some a) * ∑ k ∈ Finset.range (r + 1), μ none ^ k := by
            rw [Finset.sum_range_succ', pow_zero, add_comm]

/-- Geometric failure decay: if `(μ none).toReal ≤ γ`, then
`(firstSome r μ none).toReal ≤ γ ^ r`. -/
theorem toReal_firstSome_none_le {γ : ℝ} {μ : PMF (Option α)}
    (hnone : (μ none).toReal ≤ γ) (r : ℕ) :
    (firstSome r μ none).toReal ≤ γ ^ r := by
  rw [firstSome_none, ENNReal.toReal_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hnone r

/-- Geometric amplification bound: if `(μ none).toReal ≤ γ` with `γ < 1`, then
`((firstSome r μ) (some a)).toReal ≤ (1 - γ)⁻¹ * (μ (some a)).toReal`. -/
theorem toReal_firstSome_some_le {γ : ℝ} {μ : PMF (Option α)}
    (hnone : (μ none).toReal ≤ γ) (hγ : γ < 1) (r : ℕ) (a : α) :
    ((firstSome r μ) (some a)).toReal ≤ (1 - γ)⁻¹ * (μ (some a)).toReal := by
  have hγ0 : 0 ≤ γ := ENNReal.toReal_nonneg.trans hnone
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  rw [firstSome_some, ENNReal.toReal_mul,
    ENNReal.toReal_sum fun k _ ↦ ENNReal.pow_ne_top (μ.apply_ne_top none)]
  have hsum_le : ∑ k ∈ Finset.range r, (μ none ^ k).toReal ≤ (1 - γ)⁻¹ := by
    calc
      ∑ k ∈ Finset.range r, (μ none ^ k).toReal
          = ∑ k ∈ Finset.range r, (μ none).toReal ^ k :=
            Finset.sum_congr rfl fun k _ ↦ ENNReal.toReal_pow (μ none) k
      _ ≤ ∑ k ∈ Finset.range r, γ ^ k :=
            Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ ENNReal.toReal_nonneg hnone k
      _ ≤ (1 - γ)⁻¹ := by
            rw [← one_div, le_div_iff₀ h1γ]
            have hgm := geom_sum_mul_neg γ r
            nlinarith [pow_nonneg hγ0 r]
  rw [mul_comm (1 - γ)⁻¹]
  exact mul_le_mul_of_nonneg_left hsum_le ENNReal.toReal_nonneg

/-- Target-dominated retry bound: for a `γ`-subdistribution `μ` of `ν` with `γ < 1`,
`((firstSome r μ) (some a)).toReal ≤ (1 - γ)⁻¹ * (ν a).toReal`. -/
theorem toReal_firstSome_some_le_of_isSubdistribution {γ : ℝ} {μ : PMF (Option α)} {ν : PMF α}
    (h : IsSubdistribution γ μ ν) (hγ : γ < 1) (r : ℕ) (a : α) :
    ((firstSome r μ) (some a)).toReal ≤ (1 - γ)⁻¹ * (ν a).toReal := by
  have hinv0 : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hγ).le
  exact (toReal_firstSome_some_le h.apply_none_le hγ r a).trans
    (mul_le_mul_of_nonneg_left (h.apply_some_le a) hinv0)

end IidAndFirstSome

section Witnesses

private noncomputable def uniformFinTwoPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ ENNReal.ofReal (1 / 2)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private lemma uniformFinTwoPMF_apply (a : Fin 2) : uniformFinTwoPMF a = 2⁻¹ := by
  change ENNReal.ofReal (1 / 2) = 2⁻¹
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private noncomputable def halfDropFinTwoPMF : PMF (Option (Fin 2)) :=
  PMF.ofFintype (fun x : Option (Fin 2) ↦
      match x with
      | some _ => ENNReal.ofReal (1 / 4)
      | none => ENNReal.ofReal (1 / 2)) (by
    rw [Fintype.sum_option, Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private lemma halfDropFinTwoPMF_some (a : Fin 2) : halfDropFinTwoPMF (some a) = 4⁻¹ := by
  change ENNReal.ofReal (1 / 4) = 4⁻¹
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private lemma halfDropFinTwoPMF_none : halfDropFinTwoPMF none = 2⁻¹ := by
  change ENNReal.ofReal (1 / 2) = 2⁻¹
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private lemma isSubdistribution_halfDropFinTwoPMF :
    IsSubdistribution (1 / 2) halfDropFinTwoPMF uniformFinTwoPMF := by
  rw [isSubdistribution_iff]
  refine ⟨fun a ↦ ?_, ?_⟩
  · rw [halfDropFinTwoPMF_some, uniformFinTwoPMF_apply]
    norm_num
  · rw [halfDropFinTwoPMF_none]
    norm_num

/-- Concrete separation witness on `Fin 2`: against the uniform distribution on `Fin 2`, there
exists a `(1 / 2)`-subdistribution that is not a `(1 / 4)`-subdistribution. -/
theorem exists_isSubdistribution_half_not_quarter :
    ∃ (μ : PMF (Option (Fin 2))) (ν : PMF (Fin 2)),
      (∀ a, ν a = 2⁻¹) ∧ IsSubdistribution (1 / 2) μ ν ∧ ¬ IsSubdistribution (1 / 4) μ ν := by
  refine ⟨halfDropFinTwoPMF, uniformFinTwoPMF, uniformFinTwoPMF_apply,
    isSubdistribution_halfDropFinTwoPMF, ?_⟩
  rw [isSubdistribution_iff, not_and]
  intro _
  rw [halfDropFinTwoPMF_none]
  norm_num

/-- Geometric retry witness on `Fin 2`: two independent retries under `firstSome 2` reduce the
failure probability from `1 / 2` to `1 / 4` while assigning real mass `3 / 8` to each `some a`. -/
theorem exists_firstSome_two_witness :
    ∃ (μ : PMF (Option (Fin 2))) (ν : PMF (Fin 2)),
      (∀ a, ν a = 2⁻¹) ∧ IsSubdistribution (1 / 2) μ ν ∧
        (μ none).toReal = 1 / 2 ∧ (firstSome 2 μ none).toReal = 1 / 4 ∧
          ∀ a, ((firstSome 2 μ) (some a)).toReal = 3 / 8 := by
  refine ⟨halfDropFinTwoPMF, uniformFinTwoPMF, uniformFinTwoPMF_apply,
    isSubdistribution_halfDropFinTwoPMF, ?_, ?_, fun a ↦ ?_⟩
  · rw [halfDropFinTwoPMF_none]
    norm_num
  · rw [firstSome_none, halfDropFinTwoPMF_none, ENNReal.toReal_pow]
    norm_num
  · rw [firstSome_some, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      halfDropFinTwoPMF_some, halfDropFinTwoPMF_none, ENNReal.toReal_mul, ENNReal.toReal_add
      ENNReal.one_ne_top (by norm_num)]
    norm_num

/-- Nontrivial positive witness: there exists a nontrivial finite type carrying a valid
subdistribution. -/
theorem exists_nontrivial_isSubdistribution :
    ∃ (α : Type) (_ : Fintype α) (_ : Nontrivial α) (γ : ℝ)
      (μ : PMF (Option α)) (ν : PMF α), IsSubdistribution γ μ ν :=
  ⟨Fin 2, inferInstance, inferInstance, 1 / 2, halfDropFinTwoPMF, uniformFinTwoPMF,
    isSubdistribution_halfDropFinTwoPMF⟩

/-- Nontrivial negative witness: there exists a nontrivial finite type carrying a pair `(μ, ν)`
and threshold `γ` failing `PMF.IsSubdistribution`. -/
theorem exists_nontrivial_not_isSubdistribution :
    ∃ (α : Type) (_ : Fintype α) (_ : Nontrivial α) (γ : ℝ)
      (μ : PMF (Option α)) (ν : PMF α), ¬ IsSubdistribution γ μ ν := by
  obtain ⟨μ, ν, _, _, hnot⟩ := exists_isSubdistribution_half_not_quarter
  exact ⟨Fin 2, inferInstance, inferInstance, 1 / 4, μ, ν, hnot⟩

/-- Concrete filtering witness on `Fin 2`: conditioning the uniform distribution on `{0}`
scales the expected value of `![2, 4]` to `2 ≤ (1 / 2 : ℝ)⁻¹ * 3`. -/
theorem exists_filter_toReal_witness :
    ∃ (μ : PMF (Fin 2)) (s : Set (Fin 2)) (h : ∃ a ∈ s, a ∈ μ.support) (f : Fin 2 → ℝ),
      (∀ a, 0 ≤ f a) ∧ (1 / 2 : ℝ) ≤ (∑' a, s.indicator μ a).toReal ∧
        ∑ a, ((μ.filter s h) a).toReal * f a = 2 ∧
          ∑ a, ((μ.filter s h) a).toReal * f a ≤ (1 / 2 : ℝ)⁻¹ * ∑ a, (μ a).toReal * f a := by
  classical
  have hmem : ∃ a ∈ ({0} : Set (Fin 2)), a ∈ uniformFinTwoPMF.support := by
    refine ⟨0, rfl, ?_⟩
    rw [mem_support_iff, uniformFinTwoPMF_apply]
    norm_num
  have hmass : (∑' a, ({0} : Set (Fin 2)).indicator uniformFinTwoPMF a) = 2⁻¹ := by
    rw [tsum_eq_single (0 : Fin 2)]
    · simp [uniformFinTwoPMF_apply]
    · intro b hb
      simp [Set.indicator_of_notMem, hb]
  have hmass_real : (∑' a, ({0} : Set (Fin 2)).indicator uniformFinTwoPMF a).toReal = 1 / 2 := by
    rw [hmass]
    norm_num
  let f : Fin 2 → ℝ := ![2, 4]
  have hf : ∀ a, 0 ≤ f a := fun a ↦ by fin_cases a <;> norm_num [f]
  refine ⟨uniformFinTwoPMF, {0}, hmem, f, hf, hmass_real.ge, ?_, ?_⟩
  · rw [sum_filter_toReal_mul_eq, hmass_real, Fin.sum_univ_two]
    simp [f, uniformFinTwoPMF_apply]
  · exact sum_filter_toReal_mul_le uniformFinTwoPMF {0} hmem hf (by norm_num) hmass_real.ge

end Witnesses

end PMF
