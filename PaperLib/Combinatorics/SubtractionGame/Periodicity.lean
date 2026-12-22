module

public import PaperLib.Computability.Automata.Substitution

import TauCeti.Data.Nat.Periodic.Interval

/-!
# Eventual Periodicity, Minimal Periods, and Minimal Preperiods of Sequences

This module develops the structural theory of eventually periodic sequences `a : ℕ → α` in
`namespace Function`, building directly on `Function.IsEventuallyPeriodicSeq` from
`PaperLib.Computability.Automata.Substitution` without duplicating its predicate.

1. **Fixed-preperiod and fixed-period eventual periodicity (`Function.IsEventuallyPeriodicFrom`)**:
   - `Function.IsEventuallyPeriodicFrom a p t` (`0 < t ∧ ∀ i ≥ p, a (i + t) = a i`), bridged to
     `Function.IsEventuallyPeriodicSeq` via `Function.isEventuallyPeriodicSeq_iff_exists_from`;
   - tail-multiple shifts (`Function.IsEventuallyPeriodicFrom.add_mul`), preperiod monotonicity
     (`Function.IsEventuallyPeriodicFrom.mono_preperiod`), period multiples
     (`Function.IsEventuallyPeriodicFrom.mul_period`), modular tail reduction
     (`Function.IsEventuallyPeriodicFrom.apply_eq_of_modEq`,
     `Function.IsEventuallyPeriodicFrom.apply_eq_add_sub_mod`), post-composition functoriality and
     injective invariance (`Function.IsEventuallyPeriodicFrom.comp`,
     `Function.IsEventuallyPeriodicFrom.of_comp_injective`,
     `Function.IsEventuallyPeriodicFrom.comp_injective_iff`);
   - Euclidean period-GCD closure (`Function.IsEventuallyPeriodicFrom.gcd`) and preperiod transfer
     across arbitrary periods (`Function.IsEventuallyPeriodicFrom.preperiod_transfer`).
2. **Canonical minimal eventual period and minimal eventual preperiod**:
   - `Function.minimalEventualPeriod` and `Function.minimalEventualPreperiod`, defaulting to `0`
     off `Function.IsEventuallyPeriodicSeq`, with realizability
     (`Function.exists_isEventuallyPeriodicFrom_minimalEventualPeriod`,
     `Function.isEventuallyPeriodicFrom_minimalEventualPreperiod_minimalEventualPeriod`), universal
     divisibility (`Function.minimalEventualPeriod_dvd`), universal preperiod minimality
     (`Function.minimalEventualPreperiod_le`), the simultaneous characterization
     `Function.isEventuallyPeriodicFrom_iff_dvd_and_le`, equality characterizations
     (`Function.minimalEventualPeriod_eq_iff`, `Function.minimalEventualPeriod_eq_iff_dvd`,
     `Function.minimalEventualPreperiod_eq_iff`), and injective post-composition invariance
     (`Function.minimalEventualPeriod_comp_injective`,
     `Function.minimalEventualPreperiod_comp_injective`).
3. **Countability and unbounded-gap non-periodicity criteria**:
   - `Function.countable_setOf_isEventuallyPeriodicSeq` over any `[Countable α]`;
   - `Function.not_isEventuallyPeriodicSeq_of_long_avoidance` and its indicator-sequence corollary
     `Function.not_isEventuallyPeriodicSeq_indicator_of_unbounded_gaps`;
   - concrete witnesses computing `minimalEventualPeriod = 3` and `minimalEventualPreperiod = 2`
     on `fun n ↦ if n < 2 then 9 else n % 3`, and refuting eventual periodicity on `id` and on
     dyadic power indicators via unbounded avoidance gaps.

## Main declarations

* `Function.IsEventuallyPeriodicFrom`, `Function.isEventuallyPeriodicSeq_iff_exists_from`,
  `Function.IsEventuallyPeriodicFrom.apply_eq_add_sub_mod`,
  `Function.IsEventuallyPeriodicFrom.gcd`, `Function.IsEventuallyPeriodicFrom.preperiod_transfer`
* `Function.minimalEventualPeriod`, `Function.minimalEventualPreperiod`,
  `Function.isEventuallyPeriodicFrom_minimalEventualPreperiod_minimalEventualPeriod`
* `Function.minimalEventualPeriod_dvd`, `Function.minimalEventualPreperiod_le`,
  `Function.isEventuallyPeriodicFrom_iff_dvd_and_le`, `Function.minimalEventualPeriod_eq_iff`,
  `Function.minimalEventualPeriod_eq_iff_dvd`, `Function.minimalEventualPreperiod_eq_iff`,
  `Function.minimalEventualPeriod_comp_injective`,
  `Function.minimalEventualPreperiod_comp_injective`
* `Function.countable_setOf_isEventuallyPeriodicSeq`,
  `Function.not_isEventuallyPeriodicSeq_of_long_avoidance`,
  `Function.not_isEventuallyPeriodicSeq_indicator_of_unbounded_gaps`

## References

* Kai Liang, *Infinite Subtraction Games with Periodic Outcomes and Aperiodic SG Values*,
  arXiv:2608.17654 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Function

/-! ### Explicit-preperiod eventual periodicity (`Function.IsEventuallyPeriodicFrom`) -/

section IsEventuallyPeriodicFrom

variable {α β : Type*}

/-- A sequence `a : ℕ → α` is eventually periodic from preperiod `p : ℕ` with period `t : ℕ`
(`Function.IsEventuallyPeriodicFrom a p t`) if `0 < t` and `a (i + t) = a i` for all `i ≥ p`. -/
def IsEventuallyPeriodicFrom (a : ℕ → α) (p t : ℕ) : Prop :=
  0 < t ∧ ∀ i ≥ p, a (i + t) = a i

/-- Unfolded definition of `Function.IsEventuallyPeriodicFrom`. -/
theorem isEventuallyPeriodicFrom_def (a : ℕ → α) (p t : ℕ) :
    IsEventuallyPeriodicFrom a p t = (0 < t ∧ ∀ i ≥ p, a (i + t) = a i) := rfl

/-- Characterization of `Function.IsEventuallyPeriodicFrom`. -/
@[simp, grind =]
theorem isEventuallyPeriodicFrom_iff {a : ℕ → α} {p t : ℕ} :
    IsEventuallyPeriodicFrom a p t ↔ 0 < t ∧ ∀ i ≥ p, a (i + t) = a i := Iff.rfl

/-- Bridge between `Function.IsEventuallyPeriodicSeq` and `Function.IsEventuallyPeriodicFrom`: a
sequence is eventually periodic if and only if it is eventually periodic from some preperiod `p`
with some period `t`. -/
theorem isEventuallyPeriodicSeq_iff_exists_from {a : ℕ → α} :
    IsEventuallyPeriodicSeq a ↔ ∃ p t : ℕ, IsEventuallyPeriodicFrom a p t := by
  rw [isEventuallyPeriodicSeq_iff]
  exact ⟨fun ⟨p, t, ht, h⟩ ↦ ⟨p, t, ht, h⟩, fun ⟨p, t, ht, h⟩ ↦ ⟨p, t, ht, h⟩⟩

/-- Any `Function.IsEventuallyPeriodicFrom a p t` witness implies
`Function.IsEventuallyPeriodicSeq a`. -/
theorem IsEventuallyPeriodicFrom.isEventuallyPeriodicSeq {a : ℕ → α} {p t : ℕ}
    (h : IsEventuallyPeriodicFrom a p t) : IsEventuallyPeriodicSeq a :=
  isEventuallyPeriodicSeq_iff_exists_from.mpr ⟨p, t, h⟩

/-- Tail-multiple periodicity: if `IsEventuallyPeriodicFrom a p t`, then `a (i + k * t) = a i` for
every `k : ℕ` and `i ≥ p`. -/
theorem IsEventuallyPeriodicFrom.add_mul {a : ℕ → α} {p t : ℕ}
    (h : IsEventuallyPeriodicFrom a p t) (k : ℕ) {i : ℕ} (hi : p ≤ i) :
    a (i + k * t) = a i :=
  add_mul_eventually_period_eq h.2 k hi

/-- Increasing the preperiod preserves `Function.IsEventuallyPeriodicFrom`. -/
theorem IsEventuallyPeriodicFrom.mono_preperiod {a : ℕ → α} {p p' t : ℕ}
    (h : IsEventuallyPeriodicFrom a p t) (hp : p ≤ p') :
    IsEventuallyPeriodicFrom a p' t :=
  ⟨h.1, fun i hi ↦ h.2 i (hp.trans hi)⟩

/-- Scaling the period by a positive factor `k > 0` preserves
`Function.IsEventuallyPeriodicFrom`. -/
theorem IsEventuallyPeriodicFrom.mul_period {a : ℕ → α} {p t k : ℕ}
    (h : IsEventuallyPeriodicFrom a p t) (hk : 0 < k) :
    IsEventuallyPeriodicFrom a p (k * t) :=
  ⟨Nat.mul_pos hk h.1, fun _ hi ↦ h.add_mul k hi⟩

/-- Congruence on the periodic tail: if `IsEventuallyPeriodicFrom a p t`, then `a i = a j` for all
`i ≥ p` and `j ≥ p` satisfying `i ≡ j [MOD t]`. -/
theorem IsEventuallyPeriodicFrom.apply_eq_of_modEq {a : ℕ → α} {p t i j : ℕ}
    (h : IsEventuallyPeriodicFrom a p t) (hi : p ≤ i) (hj : p ≤ j) (hij : i ≡ j [MOD t]) :
    a i = a j :=
  TauCeti.Nat.apply_eq_of_modEq_of_period_on_Icc (l := p) (r := max i j)
    (fun k hk _ ↦ h.2 k hk) ⟨hi, le_max_left i j⟩ ⟨hj, le_max_right i j⟩ hij

/-- Canonical tail reduction modulo the period: if `IsEventuallyPeriodicFrom a p t` and `p ≤ i`,
then `a i = a (p + (i - p) % t)`. -/
theorem IsEventuallyPeriodicFrom.apply_eq_add_sub_mod {a : ℕ → α} {p t i : ℕ}
    (h : IsEventuallyPeriodicFrom a p t) (hi : p ≤ i) :
    a i = a (p + (i - p) % t) := by
  refine h.apply_eq_of_modEq hi (Nat.le_add_right p _) ?_
  simpa [Nat.add_sub_of_le hi] using ((Nat.mod_modEq (i - p) t).add_left p).symm

/-- Post-composition with `g : α → β` preserves `Function.IsEventuallyPeriodicFrom` with the same
preperiod `p` and period `t`. -/
theorem IsEventuallyPeriodicFrom.comp {a : ℕ → α} {p t : ℕ}
    (h : IsEventuallyPeriodicFrom a p t) (g : α → β) :
    IsEventuallyPeriodicFrom (g ∘ a) p t :=
  ⟨h.1, fun i hi ↦ congrArg g (h.2 i hi)⟩

/-- If `g : α → β` is injective and `g ∘ a` is eventually periodic from `p` with period `t`, then
`a` is eventually periodic from `p` with period `t`. -/
theorem IsEventuallyPeriodicFrom.of_comp_injective {a : ℕ → α} {g : α → β} {p t : ℕ}
    (hg : Injective g) (h : IsEventuallyPeriodicFrom (g ∘ a) p t) :
    IsEventuallyPeriodicFrom a p t :=
  ⟨h.1, fun i hi ↦ hg (h.2 i hi)⟩

/-- Invariance of `Function.IsEventuallyPeriodicFrom` under injective post-composition. -/
theorem IsEventuallyPeriodicFrom.comp_injective_iff {a : ℕ → α} {g : α → β} {p t : ℕ}
    (hg : Injective g) :
    IsEventuallyPeriodicFrom (g ∘ a) p t ↔ IsEventuallyPeriodicFrom a p t :=
  ⟨IsEventuallyPeriodicFrom.of_comp_injective hg, fun h ↦ h.comp g⟩

private lemma isEventuallyPeriodicFrom_sub {a : ℕ → α} {p t₁ t₂ : ℕ}
    (h₁ : IsEventuallyPeriodicFrom a p t₁) (h₂ : IsEventuallyPeriodicFrom a p t₂)
    (hlt : t₁ < t₂) : IsEventuallyPeriodicFrom a p (t₂ - t₁) := by
  refine ⟨Nat.sub_pos_of_lt hlt, fun i hi ↦ ?_⟩
  have hstep : i + (t₂ - t₁) + t₁ = i + t₂ := by omega
  exact (h₁.2 (i + (t₂ - t₁)) (Nat.le_add_right_of_le hi)).symm.trans (hstep ▸ h₂.2 i hi)

private lemma isEventuallyPeriodicFrom_gcd_same {a : ℕ → α} {p : ℕ} :
    ∀ n : ℕ, ∀ {t₁ t₂ : ℕ}, t₁ + t₂ = n →
      IsEventuallyPeriodicFrom a p t₁ → IsEventuallyPeriodicFrom a p t₂ →
      IsEventuallyPeriodicFrom a p (Nat.gcd t₁ t₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t₁ t₂ hsum h₁ h₂
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have hsub := isEventuallyPeriodicFrom_sub h₁ h₂ hlt
      have hgcd : Nat.gcd t₁ (t₂ - t₁) = Nat.gcd t₁ t₂ := by
        conv_rhs => rw [← Nat.sub_add_cancel hlt.le]
        exact (Nat.gcd_add_self_right t₁ (t₂ - t₁)).symm
      rw [← hgcd]
      exact ih (t₁ + (t₂ - t₁)) (by have := h₁.1; omega) rfl h₁ hsub
    · simpa [Nat.gcd_self] using h₁
    · have hsub := isEventuallyPeriodicFrom_sub h₂ h₁ hgt
      have hgcd : Nat.gcd t₂ (t₁ - t₂) = Nat.gcd t₁ t₂ := by
        rw [Nat.gcd_comm t₁ t₂]
        conv_rhs => rw [← Nat.sub_add_cancel hgt.le]
        exact (Nat.gcd_add_self_right t₂ (t₁ - t₂)).symm
      rw [← hgcd]
      exact ih (t₂ + (t₁ - t₂)) (by have := h₂.1; omega) rfl h₂ hsub

/-- Period-GCD closure: if `IsEventuallyPeriodicFrom a p₁ t₁` and
`IsEventuallyPeriodicFrom a p₂ t₂`, then
`IsEventuallyPeriodicFrom a (max p₁ p₂) (Nat.gcd t₁ t₂)`. -/
theorem IsEventuallyPeriodicFrom.gcd {a : ℕ → α} {p₁ t₁ p₂ t₂ : ℕ}
    (h₁ : IsEventuallyPeriodicFrom a p₁ t₁) (h₂ : IsEventuallyPeriodicFrom a p₂ t₂) :
    IsEventuallyPeriodicFrom a (max p₁ p₂) (Nat.gcd t₁ t₂) :=
  isEventuallyPeriodicFrom_gcd_same (t₁ + t₂) rfl
    (h₁.mono_preperiod (le_max_left p₁ p₂)) (h₂.mono_preperiod (le_max_right p₁ p₂))

/-- Preperiod transfer: if `a` is eventually periodic from `p₁` with period `t₁` and also
eventually periodic from `p₂` with period `t₂`, then `a` is already eventually periodic from `p₂`
with period `t₁`. -/
theorem IsEventuallyPeriodicFrom.preperiod_transfer {a : ℕ → α} {p₁ t₁ p₂ t₂ : ℕ}
    (h₁ : IsEventuallyPeriodicFrom a p₁ t₁) (h₂ : IsEventuallyPeriodicFrom a p₂ t₂) :
    IsEventuallyPeriodicFrom a p₂ t₁ := by
  refine ⟨h₁.1, fun i hi ↦ ?_⟩
  have hm : p₁ ≤ p₁ * t₂ := Nat.le_mul_of_pos_right p₁ h₂.1
  calc
    a (i + t₁) = a (i + t₁ + p₁ * t₂) := (h₂.add_mul p₁ (Nat.le_add_right_of_le hi)).symm
    _ = a (i + p₁ * t₂ + t₁) := congrArg a (by omega)
    _ = a (i + p₁ * t₂) := h₁.2 (i + p₁ * t₂) (by omega)
    _ = a i := h₂.add_mul p₁ hi

end IsEventuallyPeriodicFrom

/-! ### Canonical minimal eventual period and minimal eventual preperiod -/

section MinimalPeriodAndPreperiod

variable {α β : Type*}

private lemma exists_pos_period_iff_isEventuallyPeriodicSeq {a : ℕ → α} :
    (∃ t : ℕ, 0 < t ∧ ∃ p : ℕ, IsEventuallyPeriodicFrom a p t) ↔ IsEventuallyPeriodicSeq a := by
  rw [isEventuallyPeriodicSeq_iff_exists_from]
  exact ⟨fun ⟨t, _, p, h⟩ ↦ ⟨p, t, h⟩, fun ⟨p, t, h⟩ ↦ ⟨t, h.1, p, h⟩⟩

/-- The canonical minimal eventual period of `a : ℕ → α`, defined as the least `t > 0` admitting a
preperiod `p` with `IsEventuallyPeriodicFrom a p t`, or `0` if `a` is not eventually periodic. -/
noncomputable def minimalEventualPeriod (a : ℕ → α) : ℕ :=
  @dite ℕ (∃ t : ℕ, 0 < t ∧ ∃ p : ℕ, IsEventuallyPeriodicFrom a p t)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h) (fun _ ↦ 0)

/-- Unfolded definition of `Function.minimalEventualPeriod`. -/
theorem minimalEventualPeriod_def (a : ℕ → α) :
    minimalEventualPeriod a =
      @dite ℕ (∃ t : ℕ, 0 < t ∧ ∃ p : ℕ, IsEventuallyPeriodicFrom a p t)
        (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h) (fun _ ↦ 0) := rfl

/-- When `a` is not eventually periodic, `Function.minimalEventualPeriod a = 0`. -/
theorem minimalEventualPeriod_eq_zero_of_not {a : ℕ → α} (h : ¬ IsEventuallyPeriodicSeq a) :
    minimalEventualPeriod a = 0 := by
  rw [minimalEventualPeriod_def]
  split_ifs with hex
  · exact (h (exists_pos_period_iff_isEventuallyPeriodicSeq.mp hex)).elim
  · rfl

/-- Every eventually periodic sequence realizes its `Function.minimalEventualPeriod` from some
preperiod `p : ℕ`. -/
theorem exists_isEventuallyPeriodicFrom_minimalEventualPeriod {a : ℕ → α}
    (h : IsEventuallyPeriodicSeq a) :
    ∃ p : ℕ, IsEventuallyPeriodicFrom a p (minimalEventualPeriod a) := by
  have hex : ∃ t : ℕ, 0 < t ∧ ∃ p : ℕ, IsEventuallyPeriodicFrom a p t :=
    exists_pos_period_iff_isEventuallyPeriodicSeq.mpr h
  rw [minimalEventualPeriod_def]
  split_ifs
  exact (@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex).2

/-- When `a` is eventually periodic, `0 < Function.minimalEventualPeriod a`. -/
theorem minimalEventualPeriod_pos_of_isEventuallyPeriodicSeq {a : ℕ → α}
    (h : IsEventuallyPeriodicSeq a) : 0 < minimalEventualPeriod a :=
  let ⟨_, hp⟩ := exists_isEventuallyPeriodicFrom_minimalEventualPeriod h; hp.1

/-- `Function.minimalEventualPeriod a = 0` holds if and only if `a` is not eventually periodic. -/
theorem minimalEventualPeriod_eq_zero_iff {a : ℕ → α} :
    minimalEventualPeriod a = 0 ↔ ¬ IsEventuallyPeriodicSeq a :=
  ⟨fun h0 ha ↦ (minimalEventualPeriod_pos_of_isEventuallyPeriodicSeq ha).ne' h0,
    minimalEventualPeriod_eq_zero_of_not⟩

/-- `Function.minimalEventualPeriod a` is less than or equal to every eventual period `t` of `a`. -/
theorem minimalEventualPeriod_le {a : ℕ → α} {p t : ℕ} (h : IsEventuallyPeriodicFrom a p t) :
    minimalEventualPeriod a ≤ t := by
  rw [minimalEventualPeriod_def]
  split_ifs with hex
  · exact @Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) hex t ⟨h.1, p, h⟩
  · exact Nat.zero_le t

/-- Every constant sequence has minimal eventual period `1`. -/
@[simp]
theorem minimalEventualPeriod_const (c : α) :
    minimalEventualPeriod (fun _ : ℕ ↦ c) = 1 := by
  have h1 : IsEventuallyPeriodicFrom (fun _ : ℕ ↦ c) 0 1 := ⟨Nat.one_pos, fun _ _ ↦ rfl⟩
  have hle : minimalEventualPeriod (fun _ : ℕ ↦ c) ≤ 1 := minimalEventualPeriod_le h1
  have hpos : 0 < minimalEventualPeriod (fun _ : ℕ ↦ c) :=
    minimalEventualPeriod_pos_of_isEventuallyPeriodicSeq h1.isEventuallyPeriodicSeq
  omega

/-- The canonical minimal eventual preperiod of `a : ℕ → α`, defined as the least `p : ℕ` such that
`IsEventuallyPeriodicFrom a p (minimalEventualPeriod a)` when `a` is eventually periodic, or `0`
otherwise. -/
noncomputable def minimalEventualPreperiod (a : ℕ → α) : ℕ :=
  @dite ℕ (IsEventuallyPeriodicSeq a) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _)
      (exists_isEventuallyPeriodicFrom_minimalEventualPeriod h))
    (fun _ ↦ 0)

/-- Unfolded definition of `Function.minimalEventualPreperiod`. -/
theorem minimalEventualPreperiod_def (a : ℕ → α) :
    minimalEventualPreperiod a =
      @dite ℕ (IsEventuallyPeriodicSeq a) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _)
          (exists_isEventuallyPeriodicFrom_minimalEventualPeriod h))
        (fun _ ↦ 0) := rfl

/-- When `a` is not eventually periodic, `Function.minimalEventualPreperiod a = 0`. -/
theorem minimalEventualPreperiod_eq_zero_of_not {a : ℕ → α} (h : ¬ IsEventuallyPeriodicSeq a) :
    minimalEventualPreperiod a = 0 := by
  rw [minimalEventualPreperiod_def]
  split_ifs
  rfl

/-- Every eventually periodic sequence is eventually periodic from its minimal eventual preperiod
with its minimal eventual period. -/
theorem isEventuallyPeriodicFrom_minimalEventualPreperiod_minimalEventualPeriod {a : ℕ → α}
    (h : IsEventuallyPeriodicSeq a) :
    IsEventuallyPeriodicFrom a (minimalEventualPreperiod a) (minimalEventualPeriod a) := by
  rw [minimalEventualPreperiod_def]
  split_ifs
  exact @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _)
    (exists_isEventuallyPeriodicFrom_minimalEventualPeriod h)

/-! ### Divisibility, minimality, and invariance of minimal period and preperiod -/

/-- Universal period divisibility: if `IsEventuallyPeriodicFrom a p t`, then
`minimalEventualPeriod a ∣ t`. -/
theorem minimalEventualPeriod_dvd {a : ℕ → α} {p t : ℕ}
    (h : IsEventuallyPeriodicFrom a p t) : minimalEventualPeriod a ∣ t := by
  have ha : IsEventuallyPeriodicSeq a := h.isEventuallyPeriodicSeq
  have h₀ := isEventuallyPeriodicFrom_minimalEventualPreperiod_minimalEventualPeriod ha
  have hgcd := h₀.gcd h
  have h_eq : Nat.gcd (minimalEventualPeriod a) t = minimalEventualPeriod a :=
    le_antisymm (Nat.gcd_le_left t h₀.1) (minimalEventualPeriod_le hgcd)
  exact h_eq ▸ Nat.gcd_dvd_right (minimalEventualPeriod a) t

/-- Universal preperiod minimality: if `IsEventuallyPeriodicFrom a p t` for any eventual period
`t`, then `minimalEventualPreperiod a ≤ p`. -/
theorem minimalEventualPreperiod_le {a : ℕ → α} {p t : ℕ}
    (h : IsEventuallyPeriodicFrom a p t) : minimalEventualPreperiod a ≤ p := by
  have ha : IsEventuallyPeriodicSeq a := h.isEventuallyPeriodicSeq
  have h₀ := isEventuallyPeriodicFrom_minimalEventualPreperiod_minimalEventualPeriod ha
  have hp : IsEventuallyPeriodicFrom a p (minimalEventualPeriod a) := h₀.preperiod_transfer h
  rw [minimalEventualPreperiod_def]
  split_ifs
  exact @Nat.find_min' _ (fun _ ↦ Classical.propDecidable _)
    (exists_isEventuallyPeriodicFrom_minimalEventualPeriod ha) p hp

/-- Every constant sequence has minimal eventual preperiod `0`. -/
@[simp]
theorem minimalEventualPreperiod_const (c : α) :
    minimalEventualPreperiod (fun _ : ℕ ↦ c) = 0 := by
  have h1 : IsEventuallyPeriodicFrom (fun _ : ℕ ↦ c) 0 1 := ⟨Nat.one_pos, fun _ _ ↦ rfl⟩
  exact Nat.eq_zero_of_le_zero (minimalEventualPreperiod_le h1)

/-- Simultaneous characterization of all valid `(p, t)` pairs (`0 < t`) for an eventually periodic
sequence `a`: `IsEventuallyPeriodicFrom a p t` holds if and only if `minimalEventualPeriod a ∣ t`
and `minimalEventualPreperiod a ≤ p`. -/
theorem isEventuallyPeriodicFrom_iff_dvd_and_le {a : ℕ → α} (ha : IsEventuallyPeriodicSeq a)
    {p t : ℕ} (ht : 0 < t) :
    IsEventuallyPeriodicFrom a p t ↔
      minimalEventualPeriod a ∣ t ∧ minimalEventualPreperiod a ≤ p := by
  constructor
  · exact fun h ↦ ⟨minimalEventualPeriod_dvd h, minimalEventualPreperiod_le h⟩
  · rintro ⟨⟨k, rfl⟩, hle⟩
    have hk : 0 < k := Nat.pos_of_mul_pos_left ht
    have h₀ := isEventuallyPeriodicFrom_minimalEventualPreperiod_minimalEventualPeriod ha
    rw [Nat.mul_comm]
    exact (h₀.mul_period hk).mono_preperiod hle

/-- Order-minimality characterization of `Function.minimalEventualPeriod a = t` for an eventually
periodic sequence `a`. -/
theorem minimalEventualPeriod_eq_iff {a : ℕ → α} (ha : IsEventuallyPeriodicSeq a) {t : ℕ} :
    minimalEventualPeriod a = t ↔
      0 < t ∧ (∃ p : ℕ, IsEventuallyPeriodicFrom a p t) ∧
        ∀ t' p' : ℕ, IsEventuallyPeriodicFrom a p' t' → t ≤ t' := by
  constructor
  · rintro rfl
    exact ⟨minimalEventualPeriod_pos_of_isEventuallyPeriodicSeq ha,
      exists_isEventuallyPeriodicFrom_minimalEventualPeriod ha,
      fun _ _ h' ↦ minimalEventualPeriod_le h'⟩
  · rintro ⟨_, ⟨p, hp⟩, hmin⟩
    have h₀ := isEventuallyPeriodicFrom_minimalEventualPreperiod_minimalEventualPeriod ha
    exact le_antisymm (minimalEventualPeriod_le hp) (hmin _ _ h₀)

/-- Divisibility characterization of `Function.minimalEventualPeriod a = t` for an eventually
periodic sequence `a`. -/
theorem minimalEventualPeriod_eq_iff_dvd {a : ℕ → α} (ha : IsEventuallyPeriodicSeq a) {t : ℕ} :
    minimalEventualPeriod a = t ↔
      0 < t ∧ (∃ p : ℕ, IsEventuallyPeriodicFrom a p t) ∧
        ∀ t' p' : ℕ, IsEventuallyPeriodicFrom a p' t' → t ∣ t' := by
  constructor
  · rintro rfl
    exact ⟨minimalEventualPeriod_pos_of_isEventuallyPeriodicSeq ha,
      exists_isEventuallyPeriodicFrom_minimalEventualPeriod ha,
      fun _ _ h' ↦ minimalEventualPeriod_dvd h'⟩
  · rintro ⟨_, ⟨p, hp⟩, hdvd⟩
    have h₀ := isEventuallyPeriodicFrom_minimalEventualPreperiod_minimalEventualPeriod ha
    exact Nat.dvd_antisymm (minimalEventualPeriod_dvd hp) (hdvd _ _ h₀)

/-- Order-minimality characterization of `Function.minimalEventualPeriod a = t` for any positive
candidate `t > 0`, without a prior `IsEventuallyPeriodicSeq a` assumption. -/
theorem minimalEventualPeriod_eq_iff_of_pos {a : ℕ → α} {t : ℕ} (ht : 0 < t) :
    minimalEventualPeriod a = t ↔
      (∃ p : ℕ, IsEventuallyPeriodicFrom a p t) ∧
        ∀ t' p' : ℕ, IsEventuallyPeriodicFrom a p' t' → t ≤ t' := by
  by_cases ha : IsEventuallyPeriodicSeq a
  · rw [minimalEventualPeriod_eq_iff ha]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨ht, h1, h2⟩⟩
  · refine ⟨fun heq ↦ ?_, fun ⟨⟨p, hp⟩, _⟩ ↦ (ha hp.isEventuallyPeriodicSeq).elim⟩
    rw [minimalEventualPeriod_eq_zero_of_not ha] at heq
    omega

/-- Characterization of `Function.minimalEventualPreperiod a = p` for an eventually periodic
sequence `a`. -/
theorem minimalEventualPreperiod_eq_iff {a : ℕ → α} (ha : IsEventuallyPeriodicSeq a) {p : ℕ} :
    minimalEventualPreperiod a = p ↔
      (∃ t : ℕ, IsEventuallyPeriodicFrom a p t) ∧
        ∀ p' t' : ℕ, IsEventuallyPeriodicFrom a p' t' → p ≤ p' := by
  constructor
  · rintro rfl
    exact ⟨⟨minimalEventualPeriod a,
        isEventuallyPeriodicFrom_minimalEventualPreperiod_minimalEventualPeriod ha⟩,
      fun _ _ h' ↦ minimalEventualPreperiod_le h'⟩
  · rintro ⟨⟨t, ht⟩, hmin⟩
    have h₀ := isEventuallyPeriodicFrom_minimalEventualPreperiod_minimalEventualPeriod ha
    exact le_antisymm (minimalEventualPreperiod_le ht) (hmin _ _ h₀)

/-- Injective post-composition preserves `Function.minimalEventualPeriod`. -/
theorem minimalEventualPeriod_comp_injective {a : ℕ → α} {g : α → β} (hg : Injective g) :
    minimalEventualPeriod (g ∘ a) = minimalEventualPeriod a := by
  by_cases ha : IsEventuallyPeriodicSeq a
  · have hga : IsEventuallyPeriodicSeq (g ∘ a) := ha.comp g
    rw [minimalEventualPeriod_eq_iff hga]
    refine ⟨minimalEventualPeriod_pos_of_isEventuallyPeriodicSeq ha, ?_, ?_⟩
    · obtain ⟨p, hp⟩ := exists_isEventuallyPeriodicFrom_minimalEventualPeriod ha
      exact ⟨p, hp.comp g⟩
    · exact fun t' p' h' ↦ minimalEventualPeriod_le (h'.of_comp_injective hg)
  · have hga : ¬ IsEventuallyPeriodicSeq (g ∘ a) :=
      mt (IsEventuallyPeriodicSeq.of_comp_injective hg) ha
    rw [minimalEventualPeriod_eq_zero_of_not hga, minimalEventualPeriod_eq_zero_of_not ha]

/-- Injective post-composition preserves `Function.minimalEventualPreperiod`. -/
theorem minimalEventualPreperiod_comp_injective {a : ℕ → α} {g : α → β} (hg : Injective g) :
    minimalEventualPreperiod (g ∘ a) = minimalEventualPreperiod a := by
  by_cases ha : IsEventuallyPeriodicSeq a
  · have hga : IsEventuallyPeriodicSeq (g ∘ a) := ha.comp g
    rw [minimalEventualPreperiod_eq_iff hga]
    refine ⟨⟨minimalEventualPeriod a,
        (isEventuallyPeriodicFrom_minimalEventualPreperiod_minimalEventualPeriod ha).comp g⟩,
      fun p' t' h' ↦ minimalEventualPreperiod_le (h'.of_comp_injective hg)⟩
  · have hga : ¬ IsEventuallyPeriodicSeq (g ∘ a) :=
      mt (IsEventuallyPeriodicSeq.of_comp_injective hg) ha
    rw [minimalEventualPreperiod_eq_zero_of_not hga, minimalEventualPreperiod_eq_zero_of_not ha]

end MinimalPeriodAndPreperiod

/-! ### Countability and unbounded-gap non-periodicity criteria -/

section CountabilityAndGaps

/-- Over any countable alphabet `α`, the set `{a : ℕ → α | IsEventuallyPeriodicSeq a}` of
eventually periodic sequences is countable. -/
theorem countable_setOf_isEventuallyPeriodicSeq {α : Type*} [Countable α] :
    {a : ℕ → α | IsEventuallyPeriodicSeq a}.Countable := by
  have hcover : {a : ℕ → α | IsEventuallyPeriodicSeq a} =
      ⋃ p : ℕ, ⋃ t : ℕ, {a : ℕ → α | IsEventuallyPeriodicFrom a p t} := by
    ext a
    simp
  rw [hcover]
  refine Set.countable_iUnion fun p ↦ Set.countable_iUnion fun t ↦ ?_
  have hinj : Injective
      (fun (a : {a : ℕ → α | IsEventuallyPeriodicFrom a p t}) (j : Fin (p + t)) ↦ a.val j.val) := by
    intro a b hab
    ext i
    have hfin : ∀ k : ℕ, (hk : k < p + t) → a.val k = b.val k := fun k hk ↦
      congrFun hab ⟨k, hk⟩
    rcases lt_or_ge i p with hlt | hge
    · exact hfin i (Nat.lt_add_right t hlt)
    · rw [a.property.apply_eq_add_sub_mod hge, b.property.apply_eq_add_sub_mod hge]
      exact hfin (p + (i - p) % t) (Nat.add_lt_add_left (Nat.mod_lt _ a.property.1) p)
  exact Set.countable_coe_iff.mp hinj.countable

/-- Unbounded-avoidance criterion for non-eventual-periodicity: if a value `c : α` occurs at
infinitely many indices of `a : ℕ → α`, yet `a` avoids `c` on arbitrarily long contiguous windows,
then `a` is not eventually periodic. -/
theorem not_isEventuallyPeriodicSeq_of_long_avoidance {α : Type*} {a : ℕ → α} {c : α}
    (hinf : Set.Infinite {n : ℕ | a n = c})
    (hgap : ∀ G : ℕ, ∃ n : ℕ, ∀ j < G, a (n + j) ≠ c) :
    ¬ IsEventuallyPeriodicSeq a := by
  intro ha
  obtain ⟨p, t, hper⟩ := isEventuallyPeriodicSeq_iff_exists_from.mp ha
  obtain ⟨m, hm_mem⟩ := (hinf.sdiff (Set.finite_Iio p)).nonempty
  have hm_eq : a m = c := hm_mem.1
  have hm_ge : p ≤ m := not_lt.mp hm_mem.2
  obtain ⟨n, hn⟩ := hgap (m + t + 1)
  rcases le_or_gt n m with hle | hgt
  · have hhit := hn (m - n) (by have := hper.1; omega)
    rw [Nat.add_sub_of_le hle] at hhit
    exact hhit hm_eq
  · let q : ℕ := (n - m) / t + 1
    have hdiv : t * ((n - m) / t) + (n - m) % t = n - m := Nat.div_add_mod (n - m) t
    have hmod : (n - m) % t < t := Nat.mod_lt (n - m) hper.1
    have hqt : q * t = t * ((n - m) / t) + t := by
      dsimp only [q]; rw [Nat.add_one_mul, Nat.mul_comm]
    have hhit := hn (m + q * t - n) (by omega)
    have hidx : n + (m + q * t - n) = m + q * t := by omega
    rw [hidx, hper.add_mul q hm_ge] at hhit
    exact hhit hm_eq

/-- Indicator-sequence specialization of `Function.not_isEventuallyPeriodicSeq_of_long_avoidance`:
if `S : Set ℕ` is infinite and admits arbitrarily long contiguous gap intervals disjoint from `S`,
then its Boolean indicator sequence is not eventually periodic. -/
theorem not_isEventuallyPeriodicSeq_indicator_of_unbounded_gaps {S : Set ℕ} (hinf : S.Infinite)
    (hgap : ∀ G : ℕ, ∃ n : ℕ, ∀ j < G, n + j ∉ S) :
    ¬ IsEventuallyPeriodicSeq
      (fun n ↦ @ite Bool (n ∈ S) (Classical.propDecidable _) true false) := by
  refine not_isEventuallyPeriodicSeq_of_long_avoidance (c := true) ?_ (fun G ↦ ?_)
  · refine hinf.mono fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq]
    split_ifs
    rfl
  · obtain ⟨n, hn⟩ := hgap G
    refine ⟨n, fun j hj ↦ ?_⟩
    have hnot : n + j ∉ S := hn j hj
    split_ifs
    decide

end CountabilityAndGaps

/-! ### Concrete witnesses -/

section Witnesses

/-- Explicit witness `fun n ↦ if n < 2 then 9 else n % 3` is eventually periodic from preperiod `2`
with period `3`. -/
theorem isEventuallyPeriodicFrom_ite_lt_two_mod_three :
    IsEventuallyPeriodicFrom (fun n : ℕ ↦ if n < 2 then 9 else n % 3) 2 3 := by
  refine ⟨by decide, fun i hi ↦ ?_⟩
  have hi2 : ¬ i < 2 := by omega
  have hi3 : ¬ i + 3 < 2 := by omega
  simp [hi2, hi3, Nat.add_mod_right]

/-- Explicit witness realizing `minimalEventualPeriod = 3` on
`fun n ↦ if n < 2 then 9 else n % 3`. -/
theorem minimalEventualPeriod_ite_lt_two_mod_three :
    minimalEventualPeriod (fun n : ℕ ↦ if n < 2 then 9 else n % 3) = 3 := by
  set a : ℕ → ℕ := fun n ↦ if n < 2 then 9 else n % 3
  have h23 : IsEventuallyPeriodicFrom a 2 3 := isEventuallyPeriodicFrom_ite_lt_two_mod_three
  have ha : IsEventuallyPeriodicSeq a := h23.isEventuallyPeriodicSeq
  have hpos : 0 < minimalEventualPeriod a := minimalEventualPeriod_pos_of_isEventuallyPeriodicSeq ha
  have hdvd : minimalEventualPeriod a ∣ 3 := minimalEventualPeriod_dvd h23
  have hle : minimalEventualPeriod a ≤ 3 := minimalEventualPeriod_le h23
  have hne1 : minimalEventualPeriod a ≠ 1 := by
    intro h1
    obtain ⟨p, hp⟩ := exists_isEventuallyPeriodicFrom_minimalEventualPeriod ha
    rw [h1] at hp
    have heq := hp.2 (max p 2) (le_max_left p 2)
    have hge : 2 ≤ max p 2 := le_max_right p 2
    have hm1 : ¬ max p 2 < 2 := by omega
    have hm2 : ¬ max p 2 + 1 < 2 := by omega
    simp only [a, hm1, hm2, ↓reduceIte] at heq
    omega
  have hne2 : minimalEventualPeriod a ≠ 2 := fun h2 ↦ by
    rw [h2] at hdvd; revert hdvd; decide
  omega

/-- Explicit witness realizing `minimalEventualPreperiod = 2` on
`fun n ↦ if n < 2 then 9 else n % 3`. -/
theorem minimalEventualPreperiod_ite_lt_two_mod_three :
    minimalEventualPreperiod (fun n : ℕ ↦ if n < 2 then 9 else n % 3) = 2 := by
  have hperiod : minimalEventualPeriod (fun n : ℕ ↦ if n < 2 then 9 else n % 3) = 3 :=
    minimalEventualPeriod_ite_lt_two_mod_three
  set a : ℕ → ℕ := fun n ↦ if n < 2 then 9 else n % 3
  have h23 : IsEventuallyPeriodicFrom a 2 3 := isEventuallyPeriodicFrom_ite_lt_two_mod_three
  have ha : IsEventuallyPeriodicSeq a := h23.isEventuallyPeriodicSeq
  have hle : minimalEventualPreperiod a ≤ 2 := minimalEventualPreperiod_le h23
  by_contra hne
  have hle1 : minimalEventualPreperiod a ≤ 1 := by omega
  have h0 := isEventuallyPeriodicFrom_minimalEventualPreperiod_minimalEventualPeriod ha
  rw [hperiod] at h0
  have h13 : IsEventuallyPeriodicFrom a 1 3 := h0.mono_preperiod hle1
  have heq := h13.2 1 (le_refl 1)
  simp [a] at heq

/-- The identity sequence `fun n : ℕ ↦ n` is not eventually periodic. -/
theorem not_isEventuallyPeriodicSeq_id : ¬ IsEventuallyPeriodicSeq (fun n : ℕ ↦ n) := by
  rw [not_isEventuallyPeriodicSeq_iff]
  exact fun N m hm ↦ ⟨N, le_refl N, by omega⟩

private lemma infinite_range_two_pow : Set.Infinite (Set.range (fun k : ℕ ↦ 2 ^ k)) := by
  have hsm : StrictMono (fun k : ℕ ↦ 2 ^ k) := fun _ _ hab ↦
    Nat.pow_lt_pow_right (by decide : 1 < 2) hab
  exact Set.infinite_range_of_injective hsm.injective

private lemma ne_two_pow_of_lt_gap {G j : ℕ} (hj : j < G) (k : ℕ) :
    2 ^ (G + 1) + 1 + j ≠ 2 ^ k := by
  intro hk
  have hlt_pow : G < 2 ^ G := Nat.lt_two_pow_self
  have hpow1 : 2 ^ (G + 1) = 2 * 2 ^ G := by ring
  have hpow2 : 2 ^ (G + 2) = 4 * 2 ^ G := by ring
  rcases le_or_gt k (G + 1) with hkle | hkgt
  · have hpow_le : 2 ^ k ≤ 2 ^ (G + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hkle
    omega
  · have hpow_ge : 2 ^ (G + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hkgt
    omega

/-- Concrete witness for `Function.not_isEventuallyPeriodicSeq_of_long_avoidance`: the dyadic power
indicator sequence `fun n : ℕ ↦ decide (∃ k ≤ n, n = 2 ^ k)` takes the value `true` infinitely
often yet avoids `true` on arbitrarily long contiguous windows, so it is not eventually
periodic. -/
theorem not_isEventuallyPeriodicSeq_decide_pow_two :
    ¬ IsEventuallyPeriodicSeq (fun n : ℕ ↦ decide (∃ k ≤ n, n = 2 ^ k)) := by
  refine not_isEventuallyPeriodicSeq_of_long_avoidance (c := true) ?_ (fun G ↦ ?_)
  · refine infinite_range_two_pow.mono ?_
    rintro _ ⟨k, rfl⟩
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq]
    exact ⟨k, Nat.lt_two_pow_self.le, rfl⟩
  · refine ⟨2 ^ (G + 1) + 1, fun j hj ↦ ?_⟩
    simp only [ne_eq, decide_eq_true_eq]
    rintro ⟨k, -, hk⟩
    exact ne_two_pow_of_lt_gap hj k hk

/-- Concrete witness for `Function.not_isEventuallyPeriodicSeq_indicator_of_unbounded_gaps` on the
infinite set `{n : ℕ | ∃ k : ℕ, n = 2 ^ k}` of powers of `2`. -/
theorem not_isEventuallyPeriodicSeq_indicator_pow_two :
    ¬ IsEventuallyPeriodicSeq
      (fun n ↦ @ite Bool (n ∈ {m : ℕ | ∃ k : ℕ, m = 2 ^ k})
        (Classical.propDecidable _) true false) := by
  refine not_isEventuallyPeriodicSeq_indicator_of_unbounded_gaps ?_ (fun G ↦ ?_)
  · refine infinite_range_two_pow.mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨k, rfl⟩
  · exact ⟨2 ^ (G + 1) + 1, fun j hj ⟨k, hk⟩ ↦ ne_two_pow_of_lt_gap hj k hk⟩

end Witnesses

end Function
