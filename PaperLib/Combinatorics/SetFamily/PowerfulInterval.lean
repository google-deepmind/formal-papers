module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Monotone.Basic

import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Interval

/-!
# Powerful Integer Interval Families and Endpoint Separation

This module develops the combinatorics of integer intervals `(a, b) ∈ ℤ × ℤ` (`a ≤ b`),
`ℓ`-powerful interval families in `[0, n]`, minimal `ℓ`-powerful families, canonical standard form,
and greedy endpoint-separation reductions:

1. **Interval capture, `ℓ`-powerful families, minimal families, and reversal**:
   `Set.IntervalCaptures`, `Set.SetCapturesInterval`, `Set.IsPowerfulIntervalSet`,
   `Set.IsMinPowerfulIntervalSet`, and the `[0, n]`-reversal involution `Set.flipInterval`,
   together with automatic finiteness, downward length monotonicity, existence of minimal
   `ℓ`-powerful subsets, unique-witness existence, and length lower bounds.
2. **Standard form, non-nesting characterization, uniqueness, and subset heredity**:
   `Set.IsIntervalStandardForm`, equivalence with absence of nested distinct intervals, uniqueness
   of standard-form length and endpoint sequences, boundary values `a 0 = 0` and `b (t - 1) = n`
   for `ℓ`-powerful families, reversal under `Set.flipInterval`, strictly monotone index embeddings
   for nonempty subsets, and heredity of non-adjacent disjointness and interior right-endpoint gaps.
3. **Non-adjacent endpoint separation for minimal `ℓ`-powerful families**:
   for any minimal `ℓ`-powerful family in standard form, `b i - ℓ + 2 ≤ a j` whenever
   `i + 2 ≤ j`, and `ℓ - 1 ≤ b (i - 1) - a i` for all `0 < i`.
4. **Half-length powerful reduction and sharp minimal repair**:
   from any `2ℓ`-powerful family `ℋ`, both a greedy `ℓ`-powerful standard-form subset `ℋ' ⊆ ℋ`
   satisfying exact `b (i - 1) - a i ≥ ℓ`, `b i - b (i - 1) ≥ ℓ` (`0 < i < t - 1`),
   `b i - ℓ + 1 ≤ a j` (`i + 2 ≤ j`), and `b i - a i ≥ 2ℓ`, and a minimal `ℓ`-powerful subset
   satisfying `b i - ℓ + 2 ≤ a j`, `b i - b (i - 1) ≥ ℓ`, and the sharp bound
   `b (i - 1) - a i ≥ ℓ - 1`, paired with a counterexample (under standard Lean axioms) refuting `b
   (i - 1) - a i ≥ ℓ`
   under minimality.
5. **Quarter-length powerful endpoint separation and boundary counterexamples**:
   from any `4ℓ`-powerful family `ℋ`, an `ℓ`-powerful standard-form subset `ℋ' ⊆ ℋ` whose
   endpoints satisfy pairwise `ℓ`-separation outside `(a 0, a 1)`, `(b (t - 2), b (t - 1))`, and
   `(b i, a (i + 2))`, together with the complete interleaved endpoint ordering for `t ≥ 2` and
   counterexamples (under standard Lean axioms) for `t = 1` degeneration and `min (a i) (b (i - 2))
   =
   max (a i) (b (i - 2))` coincidence.
6. **Non-vacuity witnesses**: explicit positive and negative witnesses on `ℤ × ℤ` for all core
   predicates.

## Main declarations

* `Set.IntervalCaptures`, `Set.intervalCaptures_def`, `Set.intervalCaptures_iff`,
  `Set.intervalCaptures_mk`, `Set.intervalCaptures_refl`, `Set.IntervalCaptures.trans`,
  `Set.IntervalCaptures.antisymm`.
* `Set.SetCapturesInterval`, `Set.setCapturesInterval_def`, `Set.setCapturesInterval_iff`,
  `Set.not_setCapturesInterval_empty`, `Set.setCapturesInterval_singleton`,
  `Set.SetCapturesInterval.mono`, `Set.SetCapturesInterval.trans`.
* `Set.IsPowerfulIntervalSet`, `Set.isPowerfulIntervalSet_def`, `Set.isPowerfulIntervalSet_iff`,
  `Set.not_isPowerfulIntervalSet_empty`, `Set.IsPowerfulIntervalSet.nonempty`,
  `Set.IsPowerfulIntervalSet.finite`, `Set.IsPowerfulIntervalSet.anti_len`,
  `Set.IsPowerfulIntervalSet.mono_subset`.
* `Set.IsMinPowerfulIntervalSet`, `Set.isMinPowerfulIntervalSet_def`,
  `Set.isMinPowerfulIntervalSet_iff`, `Set.IsPowerfulIntervalSet.exists_min_subset`,
  `Set.IsMinPowerfulIntervalSet.exists_unique_capturing`, `Set.IsMinPowerfulIntervalSet.len_le`,
  `Set.IsMinPowerfulIntervalSet.no_nested`.
* `Set.flipInterval`, `Set.flipInterval_def`, `Set.flipInterval_fst`, `Set.flipInterval_snd`,
  `Set.flipInterval_mk`, `Set.flipInterval_flipInterval`, `Set.flipInterval_involutive`,
  `Set.flipInterval_injective`, `Set.image_flipInterval_image_flipInterval`,
  `Set.intervalCaptures_flipInterval_iff`, `Set.isPowerfulIntervalSet_image_flipInterval_iff`,
  `Set.isMinPowerfulIntervalSet_image_flipInterval_iff`.
* `Set.IsIntervalStandardForm`, `Set.isIntervalStandardForm_def`,
  `Set.isIntervalStandardForm_iff`, `Set.IsIntervalStandardForm.nonempty`,
  `Set.IsIntervalStandardForm.bounds_of_mem`, `Set.IsIntervalStandardForm.no_nested`,
  `Set.exists_isIntervalStandardForm_iff_no_nested`,
  `Set.IsMinPowerfulIntervalSet.exists_standardForm`,
  `Set.IsIntervalStandardForm.card_eq`, `Set.IsIntervalStandardForm.eq_of_card_eq`,
  `Set.IsPowerfulIntervalSet.first_eq_zero`, `Set.IsPowerfulIntervalSet.last_eq_n`,
  `Set.IsIntervalStandardForm.image_flipInterval`,
  `Set.IsIntervalStandardForm.subset_embedding`,
  `Set.IsIntervalStandardForm.hereditary_le_left_of_add_two_le`,
  `Set.IsIntervalStandardForm.hereditary_interior_right_gap`.
* `Set.IsMinPowerfulIntervalSet.le_left_of_add_two_le`,
  `Set.IsMinPowerfulIntervalSet.sub_one_le_right_pred_sub_left`.
* `Set.IsPowerfulIntervalSet.exists_standardForm_half_powerful`,
  `Set.IsPowerfulIntervalSet.exists_min_standardForm_half_powerful`,
  `Set.exists_counterexample_int2_minimal_strict_overlap`.
* `Set.IsPowerfulIntervalSet.exists_standardForm_quarter_powerful_signed`,
  `Set.IsPowerfulIntervalSet.exists_standardForm_quarter_powerful`,
  `Set.exists_counterexample_mainint_two_le_card`,
  `Set.exists_counterexample_mainint_strict_min_lt_max`.
* `Set.intervalCaptures_witness`, `Set.not_intervalCaptures_witness`,
  `Set.isPowerfulIntervalSet_witness`, `Set.not_isPowerfulIntervalSet_witness`,
  `Set.isMinPowerfulIntervalSet_witness`, `Set.not_isMinPowerfulIntervalSet_witness`,
  `Set.isIntervalStandardForm_witness`, `Set.not_exists_isIntervalStandardForm_witness`.

## References

* Tung Nguyen, Alex Scott, Paul Seymour, *A counterexample to the coarse Menger conjecture*,
  arXiv:2401.06685 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Set

/-! ### 1. Interval Capture, Powerful Families, Minimal Families, and Reversal -/

/-- An integer pair `p = (a, b)` **captures** `q = (c, d)` if `a ≤ c ≤ d ≤ b` (so `q` is a valid
integer interval contained in `p`). -/
def IntervalCaptures (p q : ℤ × ℤ) : Prop :=
  p.1 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ p.2

/-- Definitional expansion of `Set.IntervalCaptures`. -/
theorem intervalCaptures_def (p q : ℤ × ℤ) :
    IntervalCaptures p q = (p.1 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ p.2) := rfl

/-- Characterization of `Set.IntervalCaptures` via endpoint inequalities. -/
@[grind =] theorem intervalCaptures_iff (p q : ℤ × ℤ) :
    IntervalCaptures p q ↔ p.1 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ p.2 := Iff.rfl

/-- Explicit pair characterization of `Set.IntervalCaptures`. -/
@[simp] theorem intervalCaptures_mk (a b c d : ℤ) :
    IntervalCaptures (a, b) (c, d) ↔ a ≤ c ∧ c ≤ d ∧ d ≤ b := Iff.rfl

/-- Every valid integer interval `p` (`p.1 ≤ p.2`) captures itself. -/
theorem intervalCaptures_refl {p : ℤ × ℤ} (hp : p.1 ≤ p.2) : IntervalCaptures p p :=
  ⟨le_rfl, hp, le_rfl⟩

/-- Interval capture is transitive. -/
theorem IntervalCaptures.trans {p q r : ℤ × ℤ} (hpq : IntervalCaptures p q)
    (hqr : IntervalCaptures q r) : IntervalCaptures p r :=
  ⟨le_trans hpq.1 hqr.1, hqr.2.1, le_trans hqr.2.2 hpq.2.2⟩

/-- Mutual interval capture implies equality of endpoint pairs. -/
theorem IntervalCaptures.antisymm {p q : ℤ × ℤ} (hpq : IntervalCaptures p q)
    (hqp : IntervalCaptures q p) : p = q :=
  Prod.ext (le_antisymm hpq.1 hqp.1) (le_antisymm hqp.2.2 hpq.2.2)

/-- A family `ℋ : Set (ℤ × ℤ)` **captures** `q` if some member `p ∈ ℋ` captures `q`. -/
def SetCapturesInterval (ℋ : Set (ℤ × ℤ)) (q : ℤ × ℤ) : Prop :=
  ∃ p ∈ ℋ, IntervalCaptures p q

/-- Definitional expansion of `Set.SetCapturesInterval`. -/
theorem setCapturesInterval_def (ℋ : Set (ℤ × ℤ)) (q : ℤ × ℤ) :
    ℋ.SetCapturesInterval q = (∃ p ∈ ℋ, IntervalCaptures p q) := rfl

/-- Characterization of `Set.SetCapturesInterval`. -/
@[grind =] theorem setCapturesInterval_iff (ℋ : Set (ℤ × ℤ)) (q : ℤ × ℤ) :
    ℋ.SetCapturesInterval q ↔ ∃ p ∈ ℋ, IntervalCaptures p q := Iff.rfl

/-- The empty set captures no interval. -/
@[simp] theorem not_setCapturesInterval_empty (q : ℤ × ℤ) :
    ¬ (∅ : Set (ℤ × ℤ)).SetCapturesInterval q := by
  rintro ⟨_, ⟨⟩, _⟩

/-- A singleton family `{p}` captures `q` if and only if `p` captures `q`. -/
@[simp] theorem setCapturesInterval_singleton (p q : ℤ × ℤ) :
    ({p} : Set (ℤ × ℤ)).SetCapturesInterval q ↔ IntervalCaptures p q := by
  simp [setCapturesInterval_iff]

/-- Capturing an interval is monotone in the ambient family. -/
theorem SetCapturesInterval.mono {ℋ ℋ' : Set (ℤ × ℤ)} {q : ℤ × ℤ} (hsub : ℋ ⊆ ℋ')
    (h : ℋ.SetCapturesInterval q) : ℋ'.SetCapturesInterval q := by
  rcases h with ⟨p, hp, hpq⟩
  exact ⟨p, hsub hp, hpq⟩

/-- If `ℋ` captures `q` and `q` captures `r`, then `ℋ` captures `r`. -/
theorem SetCapturesInterval.trans {ℋ : Set (ℤ × ℤ)} {q r : ℤ × ℤ}
    (hq : ℋ.SetCapturesInterval q) (hqr : IntervalCaptures q r) :
    ℋ.SetCapturesInterval r := by
  rcases hq with ⟨p, hp, hpq⟩
  exact ⟨p, hp, hpq.trans hqr⟩

/-- A family `ℋ : Set (ℤ × ℤ)` is **`ℓ`-powerful** in `(0, n)` if `0 < ℓ ≤ n`, every `(a, b) ∈ ℋ`
satisfies `0 ≤ a ≤ b ≤ n`, and `ℋ` captures every length-`ℓ` subinterval `(h, h + ℓ)` with
`0 ≤ h ≤ n - ℓ`. -/
def IsPowerfulIntervalSet (ℋ : Set (ℤ × ℤ)) (ℓ n : ℤ) : Prop :=
  0 < ℓ ∧ ℓ ≤ n ∧ (∀ p ∈ ℋ, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) ∧
    ∀ h : ℤ, 0 ≤ h → h ≤ n - ℓ → ℋ.SetCapturesInterval (h, h + ℓ)

/-- Definitional expansion of `Set.IsPowerfulIntervalSet`. -/
theorem isPowerfulIntervalSet_def (ℋ : Set (ℤ × ℤ)) (ℓ n : ℤ) :
    ℋ.IsPowerfulIntervalSet ℓ n =
      (0 < ℓ ∧ ℓ ≤ n ∧ (∀ p ∈ ℋ, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) ∧
        ∀ h : ℤ, 0 ≤ h → h ≤ n - ℓ → ℋ.SetCapturesInterval (h, h + ℓ)) := rfl

/-- Characterization of `Set.IsPowerfulIntervalSet`. -/
@[grind =] theorem isPowerfulIntervalSet_iff (ℋ : Set (ℤ × ℤ)) (ℓ n : ℤ) :
    ℋ.IsPowerfulIntervalSet ℓ n ↔
      0 < ℓ ∧ ℓ ≤ n ∧ (∀ p ∈ ℋ, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) ∧
        ∀ h : ℤ, 0 ≤ h → h ≤ n - ℓ → ℋ.SetCapturesInterval (h, h + ℓ) := Iff.rfl

/-- The empty family is never `ℓ`-powerful. -/
@[simp] theorem not_isPowerfulIntervalSet_empty (ℓ n : ℤ) :
    ¬ (∅ : Set (ℤ × ℤ)).IsPowerfulIntervalSet ℓ n := by
  rintro ⟨_, hℓn, _, hcap⟩
  exact not_setCapturesInterval_empty (0, 0 + ℓ) (hcap 0 le_rfl (by omega))

/-- Every `ℓ`-powerful interval family is nonempty. -/
theorem IsPowerfulIntervalSet.nonempty {ℋ : Set (ℤ × ℤ)} {ℓ n : ℤ}
    (hℋ : ℋ.IsPowerfulIntervalSet ℓ n) : ℋ.Nonempty := by
  have hℓn : ℓ ≤ n := hℋ.2.1
  rcases hℋ.2.2.2 0 le_rfl (by omega) with ⟨p, hp, _⟩
  exact ⟨p, hp⟩

private lemma finite_of_bounds {ℋ : Set (ℤ × ℤ)} {n : ℤ}
    (hbnd : ∀ p ∈ ℋ, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) : ℋ.Finite := by
  refine ((Finset.Icc 0 n ×ˢ Finset.Icc 0 n).finite_toSet).subset fun p hp ↦ ?_
  rcases hbnd p hp with ⟨h1, h2, h3⟩
  simp only [Finset.coe_product, Finset.coe_Icc, mem_prod, mem_Icc]
  exact ⟨⟨h1, le_trans h2 h3⟩, ⟨le_trans h1 h2, h3⟩⟩

/-- Every `ℓ`-powerful interval family in `(0, n)` is automatically finite. -/
theorem IsPowerfulIntervalSet.finite {ℋ : Set (ℤ × ℤ)} {ℓ n : ℤ}
    (hℋ : ℋ.IsPowerfulIntervalSet ℓ n) : ℋ.Finite :=
  finite_of_bounds hℋ.2.2.1

/-- Downward monotonicity in the target length: if `ℋ` is `ℓ`-powerful in `(0, n)` and
`0 < ℓ' ≤ ℓ`, then `ℋ` is `ℓ'`-powerful in `(0, n)`. -/
theorem IsPowerfulIntervalSet.anti_len {ℋ : Set (ℤ × ℤ)} {ℓ' ℓ n : ℤ}
    (hℋ : ℋ.IsPowerfulIntervalSet ℓ n) (hℓ'0 : 0 < ℓ') (hℓ' : ℓ' ≤ ℓ) :
    ℋ.IsPowerfulIntervalSet ℓ' n := by
  rcases hℋ with ⟨_, hℓn, hbnd, hcap⟩
  refine ⟨hℓ'0, le_trans hℓ' hℓn, hbnd, fun h hh0 hhn ↦ ?_⟩
  let h₀ : ℤ := min h (n - ℓ)
  refine (hcap h₀ (le_min hh0 (by omega)) (min_le_right h (n - ℓ))).trans ?_
  rw [intervalCaptures_mk]
  have hmin2 : h + ℓ' ≤ h₀ + ℓ := by
    rcases min_cases h (n - ℓ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp [h₀] <;> omega
  exact ⟨min_le_left h (n - ℓ), by omega, hmin2⟩

/-- Upward monotonicity in the family within `[0, n]`. -/
theorem IsPowerfulIntervalSet.mono_subset {ℋ ℋ' : Set (ℤ × ℤ)} {ℓ n : ℤ}
    (hℋ : ℋ.IsPowerfulIntervalSet ℓ n) (hsub : ℋ ⊆ ℋ')
    (hbnd : ∀ p ∈ ℋ', 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) :
    ℋ'.IsPowerfulIntervalSet ℓ n :=
  ⟨hℋ.1, hℋ.2.1, hbnd, fun h hh0 hhn ↦ (hℋ.2.2.2 h hh0 hhn).mono hsub⟩

/-- A family `ℋ` is **minimally `ℓ`-powerful** in `(0, n)` if it is `ℓ`-powerful in `(0, n)` and no
proper subset of `ℋ` is `ℓ`-powerful in `(0, n)`. -/
def IsMinPowerfulIntervalSet (ℋ : Set (ℤ × ℤ)) (ℓ n : ℤ) : Prop :=
  ℋ.IsPowerfulIntervalSet ℓ n ∧ ∀ ℋ' ⊆ ℋ, ℋ'.IsPowerfulIntervalSet ℓ n → ℋ' = ℋ

/-- Definitional expansion of `Set.IsMinPowerfulIntervalSet`. -/
theorem isMinPowerfulIntervalSet_def (ℋ : Set (ℤ × ℤ)) (ℓ n : ℤ) :
    ℋ.IsMinPowerfulIntervalSet ℓ n =
      (ℋ.IsPowerfulIntervalSet ℓ n ∧ ∀ ℋ' ⊆ ℋ, ℋ'.IsPowerfulIntervalSet ℓ n → ℋ' = ℋ) := rfl

/-- Characterization of `Set.IsMinPowerfulIntervalSet`. -/
@[grind =] theorem isMinPowerfulIntervalSet_iff (ℋ : Set (ℤ × ℤ)) (ℓ n : ℤ) :
    ℋ.IsMinPowerfulIntervalSet ℓ n ↔
      ℋ.IsPowerfulIntervalSet ℓ n ∧ ∀ ℋ' ⊆ ℋ, ℋ'.IsPowerfulIntervalSet ℓ n → ℋ' = ℋ := Iff.rfl

/-- Every `ℓ`-powerful family in `(0, n)` contains a minimal `ℓ`-powerful subset. -/
theorem IsPowerfulIntervalSet.exists_min_subset {ℋ : Set (ℤ × ℤ)} {ℓ n : ℤ}
    (hℋ : ℋ.IsPowerfulIntervalSet ℓ n) :
    ∃ ℋ' ⊆ ℋ, ℋ'.IsMinPowerfulIntervalSet ℓ n := by
  classical
  suffices ∀ (k : ℕ) (ℱ : Set (ℤ × ℤ)) (hℱ : ℱ.IsPowerfulIntervalSet ℓ n),
      hℱ.finite.toFinset.card = k → ∃ ℋ' ⊆ ℱ, ℋ'.IsMinPowerfulIntervalSet ℓ n from
    this hℋ.finite.toFinset.card ℋ hℋ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro ℱ hℱ hcard
    by_cases hmin : ℱ.IsMinPowerfulIntervalSet ℓ n
    · exact ⟨ℱ, Subset.rfl, hmin⟩
    · simp only [IsMinPowerfulIntervalSet, hℱ, true_and, not_forall] at hmin
      rcases hmin with ⟨ℱ₁, hsub₁, hpow₁, hne₁⟩
      have hlt : hpow₁.finite.toFinset.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finite.toFinset_subset_toFinset.mpr hsub₁, fun heq ↦ hne₁ (Finite.toFinset_inj.mp heq)⟩)
      rcases ih _ hlt ℱ₁ hpow₁ rfl with ⟨ℋ', hsub', hmin'⟩
      exact ⟨ℋ', Subset.trans hsub' hsub₁, hmin'⟩

/-- In a minimal `ℓ`-powerful family `ℋ`, every member `p ∈ ℋ` uniquely captures at least one
length-`ℓ` subinterval `(h, h + ℓ)` of `[0, n]`. -/
theorem IsMinPowerfulIntervalSet.exists_unique_capturing {ℋ : Set (ℤ × ℤ)} {ℓ n : ℤ}
    (hℋ : ℋ.IsMinPowerfulIntervalSet ℓ n) {p : ℤ × ℤ} (hp : p ∈ ℋ) :
    ∃ h : ℤ, 0 ≤ h ∧ h ≤ n - ℓ ∧ IntervalCaptures p (h, h + ℓ) ∧
      ∀ q ∈ ℋ, q ≠ p → ¬ IntervalCaptures q (h, h + ℓ) := by
  by_contra hno
  push Not at hno
  have hpow' : (ℋ \ {p}).IsPowerfulIntervalSet ℓ n := by
    refine ⟨hℋ.1.1, hℋ.1.2.1, fun q hq ↦ hℋ.1.2.2.1 q hq.1, fun h hh0 hhn ↦ ?_⟩
    rcases hℋ.1.2.2.2 h hh0 hhn with ⟨r, hr, hrcap⟩
    by_cases hrp : r = p
    · subst hrp
      rcases hno h hh0 hhn hrcap with ⟨q, hq, hqp, hqcap⟩
      exact ⟨q, ⟨hq, hqp⟩, hqcap⟩
    · exact ⟨r, ⟨hr, hrp⟩, hrcap⟩
  have hp' : p ∈ ℋ \ {p} := (hℋ.2 (ℋ \ {p}) sdiff_subset hpow').symm ▸ hp
  exact hp'.2 rfl

/-- Every interval in a minimal `ℓ`-powerful family has length at least `ℓ`. -/
theorem IsMinPowerfulIntervalSet.len_le {ℋ : Set (ℤ × ℤ)} {ℓ n : ℤ}
    (hℋ : ℋ.IsMinPowerfulIntervalSet ℓ n) {p : ℤ × ℤ} (hp : p ∈ ℋ) :
    ℓ ≤ p.2 - p.1 := by
  rcases hℋ.exists_unique_capturing hp with ⟨h, _, _, hcap, _⟩
  rw [intervalCaptures_iff] at hcap
  omega

/-- Distinct members of a minimal `ℓ`-powerful family are never nested under capture. -/
theorem IsMinPowerfulIntervalSet.no_nested {ℋ : Set (ℤ × ℤ)} {ℓ n : ℤ}
    (hℋ : ℋ.IsMinPowerfulIntervalSet ℓ n) {p q : ℤ × ℤ} (hp : p ∈ ℋ) (hq : q ∈ ℋ)
    (hne : p ≠ q) : ¬ IntervalCaptures p q := by
  intro hpq
  rcases hℋ.exists_unique_capturing hq with ⟨h, _, _, hqcap, huniq⟩
  exact huniq p hp hne (hpq.trans hqcap)

/-- Reflection of an integer interval `(a, b)` inside `[0, n]`, sending `(a, b)` to
`(n - b, n - a)`. -/
def flipInterval (n : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (n - p.2, n - p.1)

/-- Definitional expansion of `Set.flipInterval`. -/
theorem flipInterval_def (n : ℤ) (p : ℤ × ℤ) :
    flipInterval n p = (n - p.2, n - p.1) := rfl

/-- First coordinate of `Set.flipInterval`. -/
@[simp, grind =] theorem flipInterval_fst (n : ℤ) (p : ℤ × ℤ) :
    (flipInterval n p).1 = n - p.2 := rfl

/-- Second coordinate of `Set.flipInterval`. -/
@[simp, grind =] theorem flipInterval_snd (n : ℤ) (p : ℤ × ℤ) :
    (flipInterval n p).2 = n - p.1 := rfl

/-- Explicit pair evaluation of `Set.flipInterval`. -/
theorem flipInterval_mk (n a b : ℤ) :
    flipInterval n (a, b) = (n - b, n - a) := rfl

/-- Applying `Set.flipInterval n` twice returns the original pair. -/
@[simp] theorem flipInterval_flipInterval (n : ℤ) (p : ℤ × ℤ) :
    flipInterval n (flipInterval n p) = p := by
  ext <;> simp

/-- Interval reversal on `[0, n]` is an involution. -/
theorem flipInterval_involutive (n : ℤ) : Function.Involutive (flipInterval n) :=
  flipInterval_flipInterval n

/-- Interval reversal on `[0, n]` is injective. -/
theorem flipInterval_injective (n : ℤ) : Function.Injective (flipInterval n) :=
  (flipInterval_involutive n).injective

/-- Double image of a family under `Set.flipInterval n`. -/
@[simp] theorem image_flipInterval_image_flipInterval (n : ℤ) (ℋ : Set (ℤ × ℤ)) :
    flipInterval n '' (flipInterval n '' ℋ) = ℋ :=
  image_image (flipInterval n) (flipInterval n) ℋ ▸ by simp

/-- Interval capture is invariant under `Set.flipInterval n`. -/
@[simp] theorem intervalCaptures_flipInterval_iff (n : ℤ) (p q : ℤ × ℤ) :
    IntervalCaptures (flipInterval n p) (flipInterval n q) ↔ IntervalCaptures p q := by
  simp only [intervalCaptures_iff, flipInterval_fst, flipInterval_snd]
  omega

private lemma isPowerfulIntervalSet_image_flipInterval {ℋ : Set (ℤ × ℤ)} {ℓ n : ℤ}
    (hℋ : ℋ.IsPowerfulIntervalSet ℓ n) :
    (flipInterval n '' ℋ).IsPowerfulIntervalSet ℓ n := by
  rcases hℋ with ⟨hℓ0, hℓn, hbnd, hcap⟩
  refine ⟨hℓ0, hℓn, ?_, fun h hh0 hhn ↦ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rcases hbnd p hp with ⟨h1, h2, h3⟩
    simp only [flipInterval_fst, flipInterval_snd]
    omega
  · rcases hcap (n - ℓ - h) (by omega) (by omega) with ⟨p, hp, hpcap⟩
    refine ⟨flipInterval n p, mem_image_of_mem _ hp, ?_⟩
    rw [intervalCaptures_iff] at hpcap ⊢
    simp only [flipInterval_fst, flipInterval_snd]
    omega

/-- `Set.flipInterval n '' ℋ` is `ℓ`-powerful in `(0, n)` iff `ℋ` is. -/
@[simp] theorem isPowerfulIntervalSet_image_flipInterval_iff (n ℓ : ℤ) (ℋ : Set (ℤ × ℤ)) :
    (flipInterval n '' ℋ).IsPowerfulIntervalSet ℓ n ↔ ℋ.IsPowerfulIntervalSet ℓ n :=
  ⟨fun h ↦ image_flipInterval_image_flipInterval n ℋ ▸ isPowerfulIntervalSet_image_flipInterval h,
   isPowerfulIntervalSet_image_flipInterval⟩

/-- `Set.flipInterval n '' ℋ` is minimally `ℓ`-powerful in `(0, n)` iff `ℋ` is. -/
@[simp] theorem isMinPowerfulIntervalSet_image_flipInterval_iff (n ℓ : ℤ) (ℋ : Set (ℤ × ℤ)) :
    (flipInterval n '' ℋ).IsMinPowerfulIntervalSet ℓ n ↔ ℋ.IsMinPowerfulIntervalSet ℓ n := by
  constructor
  · rintro ⟨hpow, hmin⟩
    refine ⟨(isPowerfulIntervalSet_image_flipInterval_iff n ℓ ℋ).mp hpow, fun ℋ' hsub hpow' ↦ ?_⟩
    have heq := hmin (flipInterval n '' ℋ') (image_mono hsub)
      ((isPowerfulIntervalSet_image_flipInterval_iff n ℓ ℋ').mpr hpow')
    simpa using congrArg (image (flipInterval n)) heq
  · rintro ⟨hpow, hmin⟩
    refine ⟨(isPowerfulIntervalSet_image_flipInterval_iff n ℓ ℋ).mpr hpow, fun ℋ' hsub hpow' ↦ ?_⟩
    have hsub' : flipInterval n '' ℋ' ⊆ ℋ := by simpa using image_mono (f := flipInterval n) hsub
    have heq := hmin (flipInterval n '' ℋ') hsub'
      ((isPowerfulIntervalSet_image_flipInterval_iff n ℓ ℋ').mpr hpow')
    simpa using congrArg (image (flipInterval n)) heq

/-! ### 2. Standard Form, Non-Nesting Equivalence, Uniqueness, and Subset Heredity -/

/-- A family `ℋ : Set (ℤ × ℤ)` is written in **standard form** `(t, a, b)` in `[0, n]` if `1 ≤ t`,
`ℋ = {(a i, b i) | i : Fin t}`, `a` and `b` are strictly increasing, and `0 ≤ a i ≤ b i ≤ n` for
all `i : Fin t`. -/
def IsIntervalStandardForm (ℋ : Set (ℤ × ℤ)) (n : ℤ) (t : ℕ) (a b : Fin t → ℤ) : Prop :=
  1 ≤ t ∧ ℋ = range (fun i : Fin t ↦ (a i, b i)) ∧ StrictMono a ∧ StrictMono b ∧
    ∀ i : Fin t, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ n

/-- Definitional expansion of `Set.IsIntervalStandardForm`. -/
theorem isIntervalStandardForm_def (ℋ : Set (ℤ × ℤ)) (n : ℤ) (t : ℕ) (a b : Fin t → ℤ) :
    ℋ.IsIntervalStandardForm n t a b =
      (1 ≤ t ∧ ℋ = range (fun i : Fin t ↦ (a i, b i)) ∧ StrictMono a ∧ StrictMono b ∧
        ∀ i : Fin t, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ n) := rfl

/-- Characterization of `Set.IsIntervalStandardForm`. -/
@[grind =] theorem isIntervalStandardForm_iff (ℋ : Set (ℤ × ℤ)) (n : ℤ) (t : ℕ)
    (a b : Fin t → ℤ) :
    ℋ.IsIntervalStandardForm n t a b ↔
      1 ≤ t ∧ ℋ = range (fun i : Fin t ↦ (a i, b i)) ∧ StrictMono a ∧ StrictMono b ∧
        ∀ i : Fin t, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ n := Iff.rfl

/-- Every family admitting a standard form is nonempty. -/
theorem IsIntervalStandardForm.nonempty {ℋ : Set (ℤ × ℤ)} {n : ℤ} {t : ℕ} {a b : Fin t → ℤ}
    (hstd : ℋ.IsIntervalStandardForm n t a b) : ℋ.Nonempty :=
  let i₀ : Fin t := ⟨0, hstd.1⟩
  ⟨(a i₀, b i₀), hstd.2.1 ▸ mem_range_self i₀⟩

/-- Every member of a family in standard form in `[0, n]` satisfies `0 ≤ p.1 ≤ p.2 ≤ n`. -/
theorem IsIntervalStandardForm.bounds_of_mem {ℋ : Set (ℤ × ℤ)} {n : ℤ} {t : ℕ} {a b : Fin t → ℤ}
    (hstd : ℋ.IsIntervalStandardForm n t a b) {p : ℤ × ℤ} (hp : p ∈ ℋ) :
    0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n := by
  rw [hstd.2.1] at hp
  rcases hp with ⟨i, rfl⟩
  exact hstd.2.2.2.2 i

/-- Distinct intervals of a family in standard form are never nested under capture. -/
theorem IsIntervalStandardForm.no_nested {ℋ : Set (ℤ × ℤ)} {n : ℤ} {t : ℕ} {a b : Fin t → ℤ}
    (hstd : ℋ.IsIntervalStandardForm n t a b) {p q : ℤ × ℤ} (hp : p ∈ ℋ) (hq : q ∈ ℋ)
    (hne : p ≠ q) : ¬ IntervalCaptures p q := by
  rw [hstd.2.1] at hp hq
  rcases hp with ⟨i, rfl⟩
  rcases hq with ⟨j, rfl⟩
  intro hcap
  rw [intervalCaptures_mk] at hcap
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hlt := hstd.2.2.2.1 hij; omega
  · exact hne rfl
  · have hlt := hstd.2.2.1 hji; omega

/-- A set `ℋ : Set (ℤ × ℤ)` admits a standard form in `[0, n]` if and only if `ℋ` is nonempty,
every `(a, b) ∈ ℋ` satisfies `0 ≤ a ≤ b ≤ n`, and no two distinct members of `ℋ` satisfy
`IntervalCaptures p q`. -/
theorem exists_isIntervalStandardForm_iff_no_nested {ℋ : Set (ℤ × ℤ)} {n : ℤ} :
    (∃ (t : ℕ) (a b : Fin t → ℤ), ℋ.IsIntervalStandardForm n t a b) ↔
      ℋ.Nonempty ∧ (∀ p ∈ ℋ, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) ∧
        ∀ p ∈ ℋ, ∀ q ∈ ℋ, p ≠ q → ¬ IntervalCaptures p q := by
  constructor
  · rintro ⟨t, a, b, hstd⟩
    exact ⟨hstd.nonempty, fun p hp ↦ hstd.bounds_of_mem hp,
      fun p hp q hq hne ↦ hstd.no_nested hp hq hne⟩
  · rintro ⟨hne, hbnd, hno⟩
    classical
    have hfst_inj : ∀ p ∈ ℋ, ∀ q ∈ ℋ, p.1 = q.1 → p = q := by
      intro p hp q hq heq
      by_contra hne'
      rcases le_total p.2 q.2 with hpq | hqp
      · exact hno q hq p hp (Ne.symm hne') ⟨heq.symm.le, (hbnd p hp).2.1, hpq⟩
      · exact hno p hp q hq hne' ⟨heq.le, (hbnd q hq).2.1, hqp⟩
    have hfin : ℋ.Finite := finite_of_bounds hbnd
    let H : Finset (ℤ × ℤ) := hfin.toFinset
    let A : Finset ℤ := H.image Prod.fst
    have hA_ne : A.Nonempty := by
      rcases hne with ⟨p, hp⟩
      exact ⟨p.1, Finset.mem_image.mpr ⟨p, hfin.mem_toFinset.mpr hp, rfl⟩⟩
    let t : ℕ := A.card
    let a : Fin t → ℤ := fun i ↦ A.orderEmbOfFin rfl i
    have ha_mem : ∀ i : Fin t, ∃ p ∈ ℋ, p.1 = a i := by
      intro i
      rcases Finset.mem_image.mp (A.orderEmbOfFin_mem rfl i) with ⟨p, hpH, hp1⟩
      exact ⟨p, hfin.mem_toFinset.mp hpH, hp1⟩
    let b : Fin t → ℤ := fun i ↦ (Classical.choose (ha_mem i)).2
    have hp_mem : ∀ i : Fin t, (a i, b i) ∈ ℋ := by
      intro i
      have hspec := Classical.choose_spec (ha_mem i)
      exact (Prod.ext hspec.2.symm rfl : (a i, b i) = Classical.choose (ha_mem i)) ▸ hspec.1
    refine ⟨t, a, b, Finset.card_pos.mpr hA_ne, ?_, (A.orderEmbOfFin rfl).strictMono, ?_,
      fun i ↦ hbnd _ (hp_mem i)⟩
    · ext q
      simp only [mem_range]
      refine ⟨fun hq ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ hp_mem i⟩
      have hqA : q.1 ∈ Set.range (A.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, hfin.mem_toFinset.mpr hq, rfl⟩)
      rcases hqA with ⟨i, hi⟩
      exact ⟨i, hfst_inj (a i, b i) (hp_mem i) q hq hi⟩
    · intro i j hij
      have haij : a i < a j := (A.orderEmbOfFin rfl).strictMono hij
      by_contra hbij
      push Not at hbij
      exact hno (a i, b i) (hp_mem i) (a j, b j) (hp_mem j)
        (fun heq ↦ haij.ne (congrArg Prod.fst heq)) ⟨haij.le, (hbnd _ (hp_mem j)).2.1, hbij⟩

/-- Every minimal `ℓ`-powerful family in `(0, n)` can be written in standard form. -/
theorem IsMinPowerfulIntervalSet.exists_standardForm {ℋ : Set (ℤ × ℤ)} {ℓ n : ℤ}
    (hmin : ℋ.IsMinPowerfulIntervalSet ℓ n) :
    ∃ (t : ℕ) (a b : Fin t → ℤ), ℋ.IsIntervalStandardForm n t a b :=
  exists_isIntervalStandardForm_iff_no_nested.mpr
    ⟨hmin.1.nonempty, hmin.1.2.2.1, fun _ hp _ hq hne ↦ hmin.no_nested hp hq hne⟩

/-- Any standard form `(t', a', b')` of a subset `ℋ' ⊆ ℋ` embeds into a standard form `(t, a, b)`
of `ℋ` via a strictly increasing index map `φ : Fin t' → Fin t`. -/
theorem IsIntervalStandardForm.subset_embedding {ℋ ℋ' : Set (ℤ × ℤ)} {n : ℤ} {t t' : ℕ}
    {a b : Fin t → ℤ} {a' b' : Fin t' → ℤ}
    (hstd : ℋ.IsIntervalStandardForm n t a b)
    (hstd' : ℋ'.IsIntervalStandardForm n t' a' b') (hsub : ℋ' ⊆ ℋ) :
    ∃ φ : Fin t' → Fin t, StrictMono φ ∧ a' = a ∘ φ ∧ b' = b ∘ φ := by
  have hex : ∀ k : Fin t', ∃ i : Fin t, a i = a' k ∧ b i = b' k := by
    intro k
    have hmem : (a' k, b' k) ∈ ℋ := hsub (hstd'.2.1 ▸ mem_range_self k)
    rw [hstd.2.1] at hmem
    rcases hmem with ⟨i, hi⟩
    exact ⟨i, congrArg Prod.fst hi, congrArg Prod.snd hi⟩
  let φ : Fin t' → Fin t := fun k ↦ Classical.choose (hex k)
  have hφ : ∀ k : Fin t', a (φ k) = a' k ∧ b (φ k) = b' k :=
    fun k ↦ Classical.choose_spec (hex k)
  refine ⟨φ, fun k₁ k₂ hk ↦ ?_, funext fun k ↦ (hφ k).1.symm, funext fun k ↦ (hφ k).2.symm⟩
  have ha_lt : a (φ k₁) < a (φ k₂) := (hφ k₁).1.symm ▸ (hφ k₂).1.symm ▸ hstd'.2.2.1 hk
  by_contra hge
  exact not_le_of_gt ha_lt (hstd.2.2.1.monotone (not_lt.mp hge))

/-- Uniqueness of the length `t` of any standard form for `ℋ`. -/
theorem IsIntervalStandardForm.card_eq {ℋ : Set (ℤ × ℤ)} {n₁ n₂ : ℤ} {t₁ t₂ : ℕ}
    {a₁ b₁ : Fin t₁ → ℤ} {a₂ b₂ : Fin t₂ → ℤ}
    (h₁ : ℋ.IsIntervalStandardForm n₁ t₁ a₁ b₁)
    (h₂ : ℋ.IsIntervalStandardForm n₂ t₂ a₂ b₂) : t₁ = t₂ := by
  have h₁' : ℋ.IsIntervalStandardForm (max n₁ n₂) t₁ a₁ b₁ :=
    ⟨h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2.1, fun i ↦
      ⟨(h₁.2.2.2.2 i).1, (h₁.2.2.2.2 i).2.1, le_trans (h₁.2.2.2.2 i).2.2 (le_max_left _ _)⟩⟩
  have h₂' : ℋ.IsIntervalStandardForm (max n₁ n₂) t₂ a₂ b₂ :=
    ⟨h₂.1, h₂.2.1, h₂.2.2.1, h₂.2.2.2.1, fun i ↦
      ⟨(h₂.2.2.2.2 i).1, (h₂.2.2.2.2 i).2.1, le_trans (h₂.2.2.2.2 i).2.2 (le_max_right _ _)⟩⟩
  rcases h₂'.subset_embedding h₁' Subset.rfl with ⟨φ₁, hφ₁, _, _⟩
  rcases h₁'.subset_embedding h₂' Subset.rfl with ⟨φ₂, hφ₂, _, _⟩
  have hle₁ : t₁ ≤ t₂ := by simpa using Fintype.card_le_of_injective φ₁ hφ₁.injective
  have hle₂ : t₂ ≤ t₁ := by simpa using Fintype.card_le_of_injective φ₂ hφ₂.injective
  exact le_antisymm hle₁ hle₂

/-- Uniqueness of the endpoint sequences `(a, b)` of a standard form once lengths match. -/
theorem IsIntervalStandardForm.eq_of_card_eq {ℋ : Set (ℤ × ℤ)} {n₁ n₂ : ℤ} {t : ℕ}
    {a₁ b₁ a₂ b₂ : Fin t → ℤ}
    (h₁ : ℋ.IsIntervalStandardForm n₁ t a₁ b₁)
    (h₂ : ℋ.IsIntervalStandardForm n₂ t a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hrange : range (fun i : Fin t ↦ (a₁ i, b₁ i)) = range (fun i : Fin t ↦ (a₂ i, b₂ i)) :=
    h₁.2.1.symm.trans h₂.2.1
  have hr_a : range a₁ = range a₂ := by
    ext x
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · rcases (hrange ▸ mem_range_self i : (a₁ i, b₁ i) ∈ range _) with ⟨j, hj⟩
      exact ⟨j, (congrArg Prod.fst hj).trans hi⟩
    · rcases (hrange.symm ▸ mem_range_self j : (a₂ j, b₂ j) ∈ range _) with ⟨i, hi⟩
      exact ⟨i, (congrArg Prod.fst hi).trans hj⟩
  have hr_b : range b₁ = range b₂ := by
    ext y
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · rcases (hrange ▸ mem_range_self i : (a₁ i, b₁ i) ∈ range _) with ⟨j, hj⟩
      exact ⟨j, (congrArg Prod.snd hj).trans hi⟩
    · rcases (hrange.symm ▸ mem_range_self j : (a₂ j, b₂ j) ∈ range _) with ⟨i, hi⟩
      exact ⟨i, (congrArg Prod.snd hi).trans hj⟩
  exact ⟨(StrictMono.range_inj_of_wellFoundedLT h₁.2.2.1 h₂.2.2.1).mp hr_a,
    (StrictMono.range_inj_of_wellFoundedLT h₁.2.2.2.1 h₂.2.2.2.1).mp hr_b⟩

/-- For any `ℓ`-powerful family in `(0, n)` written in standard form `(t, a, b)`, the first left
endpoint equals `0`. -/
theorem IsPowerfulIntervalSet.first_eq_zero {ℋ : Set (ℤ × ℤ)} {ℓ n : ℤ} {t : ℕ}
    {a b : Fin t → ℤ} (hpow : ℋ.IsPowerfulIntervalSet ℓ n)
    (hstd : ℋ.IsIntervalStandardForm n t a b) :
    a ⟨0, hstd.1⟩ = 0 := by
  have hℓn : ℓ ≤ n := hpow.2.1
  rcases hpow.2.2.2 0 le_rfl (by omega) with ⟨p, hp, hpcap⟩
  rw [hstd.2.1] at hp
  rcases hp with ⟨i, rfl⟩
  rw [intervalCaptures_mk] at hpcap
  have h0i : a ⟨0, hstd.1⟩ ≤ a i := hstd.2.2.1.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have h0_nonneg : 0 ≤ a ⟨0, hstd.1⟩ := (hstd.2.2.2.2 ⟨0, hstd.1⟩).1
  omega

/-- For any `ℓ`-powerful family in `(0, n)` written in standard form `(t, a, b)`, the last right
endpoint equals `n`. -/
theorem IsPowerfulIntervalSet.last_eq_n {ℋ : Set (ℤ × ℤ)} {ℓ n : ℤ} {t : ℕ}
    {a b : Fin t → ℤ} (hpow : ℋ.IsPowerfulIntervalSet ℓ n)
    (hstd : ℋ.IsIntervalStandardForm n t a b) :
    b ⟨t - 1, Nat.sub_lt hstd.1 Nat.one_pos⟩ = n := by
  have hℓn : ℓ ≤ n := hpow.2.1
  let last : Fin t := ⟨t - 1, Nat.sub_lt hstd.1 Nat.one_pos⟩
  rcases hpow.2.2.2 (n - ℓ) (by omega) le_rfl with ⟨p, hp, hpcap⟩
  rw [hstd.2.1] at hp
  rcases hp with ⟨i, rfl⟩
  rw [intervalCaptures_mk] at hpcap
  have hilast : i ≤ last := Fin.le_def.mpr (by have := i.is_lt; change (i : ℕ) ≤ t - 1; omega)
  have hbi : b i ≤ b last := hstd.2.2.2.1.monotone hilast
  have hlast_le : b last ≤ n := (hstd.2.2.2.2 last).2.2
  change b last = n
  omega

/-- Reversing `[0, n]` sends a standard form `(t, a, b)` for `ℋ` to the standard form
`(t, fun i ↦ n - b i.rev, fun i ↦ n - a i.rev)` for `flipInterval n '' ℋ`. -/
theorem IsIntervalStandardForm.image_flipInterval {ℋ : Set (ℤ × ℤ)} {n : ℤ} {t : ℕ}
    {a b : Fin t → ℤ} (hstd : ℋ.IsIntervalStandardForm n t a b) :
    (flipInterval n '' ℋ).IsIntervalStandardForm n t
      (fun i : Fin t ↦ n - b i.rev) (fun i : Fin t ↦ n - a i.rev) := by
  refine ⟨hstd.1, ?_, ?_, ?_, ?_⟩
  · rw [hstd.2.1, ← range_comp]
    ext p
    simp only [mem_range, Function.comp_apply, flipInterval_mk]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, by simpa using hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.rev, by simpa using hi⟩⟩
  · intro i j hij
    have hlt := hstd.2.2.2.1 (Fin.rev_lt_rev.mpr hij)
    dsimp only; omega
  · intro i j hij
    have hlt := hstd.2.2.1 (Fin.rev_lt_rev.mpr hij)
    dsimp only; omega
  · intro i
    rcases hstd.2.2.2.2 i.rev with ⟨h1, h2, h3⟩
    dsimp only; omega

private lemma strictMono_nat_sub_le {t t' : ℕ} {φ : Fin t' → Fin t} (hφ : StrictMono φ)
    {i j : Fin t'} (hij : i ≤ j) :
    (φ i : ℕ) + ((j : ℕ) - (i : ℕ)) ≤ (φ j : ℕ) := by
  rcases i with ⟨iv, hi⟩
  rcases j with ⟨jv, hj⟩
  have hle : iv ≤ jv := Fin.le_def.mp hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  change (φ ⟨iv, hi⟩ : ℕ) + (iv + d - iv) ≤ (φ ⟨iv + d, hj⟩ : ℕ)
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hd : iv + d < t' := by omega
    have hstep : (φ ⟨iv + d, hd⟩ : ℕ) < (φ ⟨iv + (d + 1), hj⟩ : ℕ) :=
      hφ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    have hprev := ih hd (Fin.mk_le_mk.mpr (Nat.le_add_right _ _))
    omega

/-- Heredity of non-adjacent disjointness `b i + c ≤ a j` (`i + 2 ≤ j`) along subsets in standard
form. -/
theorem IsIntervalStandardForm.hereditary_le_left_of_add_two_le {ℋ ℋ' : Set (ℤ × ℤ)} {n c : ℤ}
    {t t' : ℕ} {a b : Fin t → ℤ} {a' b' : Fin t' → ℤ}
    (hstd : ℋ.IsIntervalStandardForm n t a b)
    (hstd' : ℋ'.IsIntervalStandardForm n t' a' b') (hsub : ℋ' ⊆ ℋ)
    (hsep : ∀ i j : Fin t, (i : ℕ) + 2 ≤ (j : ℕ) → b i + c ≤ a j) :
    ∀ i j : Fin t', (i : ℕ) + 2 ≤ (j : ℕ) → b' i + c ≤ a' j := by
  rcases hstd.subset_embedding hstd' hsub with ⟨φ, hφ, rfl, rfl⟩
  intro i j hij
  have hij_le : i ≤ j := Fin.le_def.mpr (by omega)
  have hφ_gap := strictMono_nat_sub_le hφ hij_le
  exact hsep (φ i) (φ j) (by omega)

/-- Heredity of the interior right-endpoint gap `L ≤ b i - b (i - 1)` (`0 < i` and `i + 1 < t`)
along arbitrary subsets in standard form. -/
theorem IsIntervalStandardForm.hereditary_interior_right_gap {ℋ ℋ' : Set (ℤ × ℤ)} {n L : ℤ}
    {t t' : ℕ} {a b : Fin t → ℤ} {a' b' : Fin t' → ℤ}
    (hstd : ℋ.IsIntervalStandardForm n t a b)
    (hstd' : ℋ'.IsIntervalStandardForm n t' a' b') (hsub : ℋ' ⊆ ℋ)
    (hgap : ∀ (i : Fin t) (hi : 0 < (i : ℕ)), (i : ℕ) + 1 < t →
      L ≤ b i - b ⟨(i : ℕ) - 1, by omega⟩) :
    ∀ (k : Fin t') (hk : 0 < (k : ℕ)), (k : ℕ) + 1 < t' →
      L ≤ b' k - b' ⟨(k : ℕ) - 1, by omega⟩ := by
  rcases hstd.subset_embedding hstd' hsub with ⟨φ, hφ, _, rfl⟩
  intro k hk0 hkt'
  let k₀ : Fin t' := ⟨(k : ℕ) - 1, by omega⟩
  let k₁ : Fin t' := ⟨t' - 1, by omega⟩
  have hφ0 : (φ k₀ : ℕ) < (φ k : ℕ) := hφ (Fin.mk_lt_mk.mpr (by omega))
  have hφ1 : (φ k : ℕ) < (φ k₁ : ℕ) := hφ (Fin.mk_lt_mk.mpr (by omega))
  have hφk₁_lt : (φ k₁ : ℕ) < t := (φ k₁).is_lt
  have hm0 : 0 < (φ k : ℕ) := by omega
  have hmt : (φ k : ℕ) + 1 < t := by omega
  have hpred_le : φ k₀ ≤ ⟨(φ k : ℕ) - 1, by omega⟩ :=
    Fin.le_def.mpr (by change (φ k₀ : ℕ) ≤ (φ k : ℕ) - 1; omega)
  have hb_mono : b (φ k₀) ≤ b ⟨(φ k : ℕ) - 1, by omega⟩ := hstd.2.2.2.1.monotone hpred_le
  have hstep := hgap (φ k) hm0 hmt
  change L ≤ b (φ k) - b (φ k₀)
  omega

/-! ### 3. Endpoint Disjointness for Minimal Powerful Families -/

/-- For any minimal `ℓ`-powerful family `ℋ` in `(0, n)` written in standard form `(t, a, b)`,
every pair of indices `i, j : Fin t` with `i + 2 ≤ j` satisfies `b i - ℓ + 2 ≤ a j`. -/
theorem IsMinPowerfulIntervalSet.le_left_of_add_two_le {ℋ : Set (ℤ × ℤ)} {ℓ n : ℤ}
    {t : ℕ} {a b : Fin t → ℤ} (hmin : ℋ.IsMinPowerfulIntervalSet ℓ n)
    (hstd : ℋ.IsIntervalStandardForm n t a b) {i j : Fin t}
    (hij : (i : ℕ) + 2 ≤ (j : ℕ)) :
    b i - ℓ + 2 ≤ a j := by
  have hj_lt : (j : ℕ) < t := j.is_lt
  let m : Fin t := ⟨(i : ℕ) + 1, by omega⟩
  have him : i < m := Fin.mk_lt_mk.mpr (by omega)
  have hmj : m < j := Fin.mk_lt_mk.mpr (by omega)
  rcases hmin.exists_unique_capturing (hstd.2.1 ▸ mem_range_self m) with
    ⟨h, _, _, hmcap, huniq⟩
  rw [intervalCaptures_mk] at hmcap
  have hai_lt : a i < a m := hstd.2.2.1 him
  have hbj_gt : b m < b j := hstd.2.2.2.1 hmj
  have hi_not := huniq (a i, b i) (hstd.2.1 ▸ mem_range_self i)
    (fun heq ↦ hai_lt.ne (congrArg Prod.fst heq))
  have hj_not := huniq (a j, b j) (hstd.2.1 ▸ mem_range_self j)
    (fun heq ↦ hbj_gt.ne.symm (congrArg Prod.snd heq))
  rw [intervalCaptures_mk] at hi_not hj_not
  have hℓ0 : 0 < ℓ := hmin.1.1
  omega

/-- For any minimal `ℓ`-powerful family `ℋ` in `(0, n)` written in standard form `(t, a, b)`,
every consecutive pair satisfies the sharp integer overlap bound `ℓ - 1 ≤ b (i - 1) - a i`. -/
theorem IsMinPowerfulIntervalSet.sub_one_le_right_pred_sub_left {ℋ : Set (ℤ × ℤ)} {ℓ n : ℤ}
    {t : ℕ} {a b : Fin t → ℤ} (hmin : ℋ.IsMinPowerfulIntervalSet ℓ n)
    (hstd : ℋ.IsIntervalStandardForm n t a b) {i : Fin t} (hi : 0 < (i : ℕ)) :
    ℓ - 1 ≤ b ⟨(i : ℕ) - 1, by omega⟩ - a i := by
  have hi_lt : (i : ℕ) < t := i.is_lt
  let i₀ : Fin t := ⟨(i : ℕ) - 1, by omega⟩
  let first : Fin t := ⟨0, hstd.1⟩
  let last : Fin t := ⟨t - 1, Nat.sub_lt hstd.1 Nat.one_pos⟩
  have ha0 : a first = 0 := hmin.1.first_eq_zero hstd
  have hb0_len : ℓ ≤ b first - a first := hmin.len_le (hstd.2.1 ▸ mem_range_self first)
  have hb0_le : b first ≤ b i₀ := hstd.2.2.2.1.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hbi₀_lt : b i₀ < b last := hstd.2.2.2.1 (Fin.mk_lt_mk.mpr (by omega))
  have hblast_le : b last ≤ n := (hstd.2.2.2.2 last).2.2
  rcases hmin.1.2.2.2 (b i₀ - ℓ + 1) (by omega) (by omega) with ⟨p, hp, hpcap⟩
  rw [hstd.2.1] at hp
  rcases hp with ⟨m, rfl⟩
  rw [intervalCaptures_mk] at hpcap
  have hi₀_lt_m : (i : ℕ) - 1 < (m : ℕ) := by
    by_contra hle
    have hbm : b m ≤ b i₀ := hstd.2.2.2.1.monotone (Fin.le_def.mpr (not_lt.mp hle))
    omega
  have hai_le : a i ≤ a m := hstd.2.2.1.monotone (Fin.le_def.mpr (by omega))
  change ℓ - 1 ≤ b i₀ - a i
  omega

/-! ### 4. Half-Length Powerful Reduction and Minimal Overlap Sharpness -/

private def greedyNextIdx {s : ℕ} (ℓ n : ℤ) (A B : Fin s → ℤ)
    (hpow : (range fun m : Fin s ↦ (A m, B m)).IsPowerfulIntervalSet (2 * ℓ) n)
    (hB_ge : ∀ m : Fin s, 2 * ℓ ≤ B m) (idx : Fin s) (hmid : B idx < n - ℓ) : Fin s :=
  let S := Finset.univ.filter fun m : Fin s ↦ A m ≤ B idx - ℓ ∧ B idx + ℓ ≤ B m
  have hS : S.Nonempty := by
    have h2ℓ0 : 0 < 2 * ℓ := hpow.1
    have hbi := hB_ge idx
    rcases hpow.2.2.2 (B idx - ℓ) (by omega) (by omega) with ⟨p, ⟨m, rfl⟩, hpcap⟩
    rw [intervalCaptures_mk] at hpcap
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hpcap.1, by omega⟩⟩
  S.max' hS

private lemma greedyNextIdx_mem {s : ℕ} (ℓ n : ℤ) (A B : Fin s → ℤ)
    (hpow : (range fun m : Fin s ↦ (A m, B m)).IsPowerfulIntervalSet (2 * ℓ) n)
    (hB_ge : ∀ m : Fin s, 2 * ℓ ≤ B m) (idx : Fin s) (hmid : B idx < n - ℓ) :
    A (greedyNextIdx ℓ n A B hpow hB_ge idx hmid) ≤ B idx - ℓ ∧
      B idx + ℓ ≤ B (greedyNextIdx ℓ n A B hpow hB_ge idx hmid) ∧
      ∀ w : Fin s, A w ≤ B idx - ℓ → B idx + ℓ ≤ B w →
        w ≤ greedyNextIdx ℓ n A B hpow hB_ge idx hmid := by
  let S := Finset.univ.filter fun m : Fin s ↦ A m ≤ B idx - ℓ ∧ B idx + ℓ ≤ B m
  rcases (Finset.mem_filter.mp (Finset.max'_mem S _)).2 with ⟨hA, hB⟩
  exact ⟨hA, hB, fun w hwA hwB ↦ Finset.le_max' S w
    (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwA, hwB⟩)⟩

private lemma idx_lt_greedyNextIdx {s : ℕ} (ℓ n : ℤ) (A B : Fin s → ℤ)
    (hB_mono : StrictMono B)
    (hpow : (range fun m : Fin s ↦ (A m, B m)).IsPowerfulIntervalSet (2 * ℓ) n)
    (hB_ge : ∀ m : Fin s, 2 * ℓ ≤ B m) (idx : Fin s) (hmid : B idx < n - ℓ) :
    idx < greedyNextIdx ℓ n A B hpow hB_ge idx hmid := by
  have hB := (greedyNextIdx_mem ℓ n A B hpow hB_ge idx hmid).2.1
  have h2ℓ : 0 < 2 * ℓ := hpow.1
  by_contra hle
  have hmono := hB_mono.monotone (not_lt.mp hle)
  omega

private def greedyChain {s : ℕ} (hs : 1 ≤ s) (ℓ n : ℤ) (A B : Fin s → ℤ)
    (hB_mono : StrictMono B)
    (hpow : (range fun m : Fin s ↦ (A m, B m)).IsPowerfulIntervalSet (2 * ℓ) n)
    (hB_ge : ∀ m : Fin s, 2 * ℓ ≤ B m) (idx : Fin s) : List (Fin s) :=
  if hlast : (idx : ℕ) + 1 = s then
    [idx]
  else if hmid : B idx < n - ℓ then
    have hlt := idx_lt_greedyNextIdx ℓ n A B hB_mono hpow hB_ge idx hmid
    have _ : s - (greedyNextIdx ℓ n A B hpow hB_ge idx hmid : ℕ) < s - (idx : ℕ) := by
      have hm_lt : (greedyNextIdx ℓ n A B hpow hB_ge idx hmid : ℕ) < s := Fin.is_lt _
      have hi_lt : (idx : ℕ) < (greedyNextIdx ℓ n A B hpow hB_ge idx hmid : ℕ) := hlt
      omega
    idx :: greedyChain hs ℓ n A B hB_mono hpow hB_ge
      (greedyNextIdx ℓ n A B hpow hB_ge idx hmid)
  else
    let last : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
    have _ : s - (last : ℕ) < s - (idx : ℕ) := by
      have hi_lt : (idx : ℕ) < s := idx.is_lt
      change s - (s - 1) < s - (idx : ℕ); omega
    idx :: greedyChain hs ℓ n A B hB_mono hpow hB_ge last
termination_by s - (idx : ℕ)

private def GreedyStep {s : ℕ} (hs : 1 ≤ s) (ℓ n : ℤ) (A B : Fin s → ℤ) (u v : Fin s) : Prop :=
  u < v ∧
    ((B u < n - ℓ ∧ A v ≤ B u - ℓ ∧ B u + ℓ ≤ B v ∧
        ∀ w : Fin s, A w ≤ B u - ℓ → B u + ℓ ≤ B w → w ≤ v) ∨
      (n - ℓ ≤ B u ∧ v = ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩))

private lemma greedyChain_spec {s : ℕ} (hs : 1 ≤ s) (ℓ n : ℤ) (A B : Fin s → ℤ)
    (hB_mono : StrictMono B)
    (hpow : (range fun m : Fin s ↦ (A m, B m)).IsPowerfulIntervalSet (2 * ℓ) n)
    (hB_ge : ∀ m : Fin s, 2 * ℓ ≤ B m) (idx : Fin s) :
    ∃ tail : List (Fin s),
      greedyChain hs ℓ n A B hB_mono hpow hB_ge idx = idx :: tail ∧
      (idx :: tail).getLast (List.cons_ne_nil idx tail) = ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ∧
      (idx :: tail).IsChain (GreedyStep hs ℓ n A B) := by
  suffices ∀ (k : ℕ) (i : Fin s), s - (i : ℕ) = k →
      ∃ tail : List (Fin s),
        greedyChain hs ℓ n A B hB_mono hpow hB_ge i = i :: tail ∧
        (i :: tail).getLast (List.cons_ne_nil i tail) = ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ∧
        (i :: tail).IsChain (GreedyStep hs ℓ n A B) from
    this (s - (idx : ℕ)) idx rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hk
    rw [greedyChain]
    split_ifs with hlast hmid
    · refine ⟨[], rfl, ?_, List.isChain_singleton i⟩
      simp only [List.getLast_singleton]
      exact Fin.ext (by change (i : ℕ) = s - 1; omega)
    · let m := greedyNextIdx ℓ n A B hpow hB_ge i hmid
      have hlt : i < m := idx_lt_greedyNextIdx ℓ n A B hB_mono hpow hB_ge i hmid
      have hm_lt_k : s - (m : ℕ) < k := by
        have hm_lt_s : (m : ℕ) < s := m.is_lt
        have hi_lt_m : (i : ℕ) < (m : ℕ) := hlt
        omega
      rcases ih (s - (m : ℕ)) hm_lt_k m rfl with ⟨tail', hrec, hlast', hchain'⟩
      rcases greedyNextIdx_mem ℓ n A B hpow hB_ge i hmid with ⟨hA, hB, hmax⟩
      exact ⟨m :: tail', congrArg (List.cons i) hrec, by simpa using hlast',
        List.IsChain.cons_cons ⟨hlt, Or.inl ⟨hmid, hA, hB, hmax⟩⟩ hchain'⟩
    · let last : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
      have hlt : i < last := Fin.mk_lt_mk.mpr (by have := i.is_lt; omega)
      have hlast_lt_k : s - (last : ℕ) < k := by
        have hi_lt : (i : ℕ) < s := i.is_lt
        change s - (s - 1) < k; omega
      rcases ih (s - (last : ℕ)) hlast_lt_k last rfl with ⟨tail', hrec, hlast', hchain'⟩
      exact ⟨last :: tail', congrArg (List.cons i) hrec, by simpa using hlast',
        List.IsChain.cons_cons ⟨hlt, Or.inr ⟨by omega, rfl⟩⟩ hchain'⟩

/-- **Greedy half-powerful reduction**: if `0 < ℓ`, `2ℓ ≤ n`, and `ℋ` is `2ℓ`-powerful in `(0, n)`,
then there exists an `ℓ`-powerful subset `ℋ' ⊆ ℋ` in standard form `(t, a, b)` satisfying:
1. `b i - ℓ + 1 ≤ a j` whenever `i + 2 ≤ j`,
2. `ℓ ≤ b i - b (i - 1)` whenever `0 < i` and `i + 1 < t`,
3. `ℓ ≤ b (i - 1) - a i` whenever `0 < i`, and
4. `2ℓ ≤ b i - a i` for all `i : Fin t`. -/
theorem IsPowerfulIntervalSet.exists_standardForm_half_powerful {ℋ : Set (ℤ × ℤ)} {ℓ n : ℤ}
    (hℓ : 0 < ℓ) (hn : 2 * ℓ ≤ n) (hℋ : ℋ.IsPowerfulIntervalSet (2 * ℓ) n) :
    ∃ (ℋ' : Set (ℤ × ℤ)) (t : ℕ) (a b : Fin t → ℤ),
      ℋ' ⊆ ℋ ∧ ℋ'.IsPowerfulIntervalSet ℓ n ∧ ℋ'.IsIntervalStandardForm n t a b ∧
        (∀ i j : Fin t, (i : ℕ) + 2 ≤ (j : ℕ) → b i - ℓ + 1 ≤ a j) ∧
        (∀ (i : Fin t) (hi : 0 < (i : ℕ)), (i : ℕ) + 1 < t →
          ℓ ≤ b i - b ⟨(i : ℕ) - 1, by omega⟩) ∧
        (∀ (i : Fin t) (hi : 0 < (i : ℕ)), ℓ ≤ b ⟨(i : ℕ) - 1, by omega⟩ - a i) ∧
        ∀ i : Fin t, 2 * ℓ ≤ b i - a i := by
  rcases hℋ.exists_min_subset with ⟨ℋ₀, hsub₀, hmin₀⟩
  rcases hmin₀.exists_standardForm with ⟨s, A, B, hstd₀⟩
  have hs : 1 ≤ s := hstd₀.1
  let s0 : Fin s := ⟨0, hs⟩
  let slast : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  have hA0 : A s0 = 0 := hmin₀.1.first_eq_zero hstd₀
  have hBlast : B slast = n := hmin₀.1.last_eq_n hstd₀
  have hlen₀ : ∀ m : Fin s, 2 * ℓ ≤ B m - A m :=
    fun m ↦ hmin₀.len_le (hstd₀.2.1 ▸ mem_range_self m)
  have hB_ge : ∀ m : Fin s, 2 * ℓ ≤ B m := by
    intro m
    have h0m : B s0 ≤ B m := hstd₀.2.2.2.1.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have h0len := hlen₀ s0
    omega
  have hAslast : A slast ≤ n - 2 * ℓ := by have := hlen₀ slast; omega
  have hpow_range : (range fun m : Fin s ↦ (A m, B m)).IsPowerfulIntervalSet (2 * ℓ) n :=
    hstd₀.2.1 ▸ hmin₀.1
  rcases greedyChain_spec hs ℓ n A B hstd₀.2.2.2.1 hpow_range hB_ge s0 with
    ⟨tail, _, hL_last, hL_chain⟩
  let L : List (Fin s) := s0 :: tail
  let t : ℕ := L.length
  have ht : 1 ≤ t := by simp [t, L]
  let φ : Fin t → Fin s := fun k ↦ L[k.val]
  have hL_pair : L.Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp (hL_chain.imp fun _ _ h ↦ h.1)
  have hφ_mono : StrictMono φ :=
    fun i j hij ↦ List.pairwise_iff_getElem.mp hL_pair i.val j.val i.isLt j.isLt hij
  have hφ_zero : φ ⟨0, ht⟩ = s0 := rfl
  have hL_ne : L ≠ [] := List.cons_ne_nil s0 tail
  have hφ_last : φ ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ = slast :=
    (List.getLast_eq_getElem hL_ne).symm.trans hL_last
  have hstep : ∀ (k : ℕ) (hk : k + 1 < t),
      GreedyStep hs ℓ n A B (φ ⟨k, by omega⟩) (φ ⟨k + 1, hk⟩) :=
    fun k hk ↦ List.isChain_iff_getElem.mp hL_chain k hk
  let a : Fin t → ℤ := fun k ↦ A (φ k)
  let b : Fin t → ℤ := fun k ↦ B (φ k)
  let ℋ' : Set (ℤ × ℤ) := range fun k : Fin t ↦ (a k, b k)
  have hsub' : ℋ' ⊆ ℋ := fun _ ⟨k, hk⟩ ↦ hk ▸ hsub₀ (hstd₀.2.1 ▸ mem_range_self (φ k))
  have hstd' : ℋ'.IsIntervalStandardForm n t a b :=
    ⟨ht, rfl, hstd₀.2.2.1.comp hφ_mono, hstd₀.2.2.2.1.comp hφ_mono,
      fun k ↦ hstd₀.2.2.2.2 (φ k)⟩
  have hb_gap : ∀ (i : Fin t) (hi : 0 < (i : ℕ)), (i : ℕ) + 1 < t →
      ℓ ≤ b i - b ⟨(i : ℕ) - 1, by omega⟩ := by
    intro i hi hit
    have hst := hstep ((i : ℕ) - 1) (by omega)
    rw [(Fin.ext (Nat.sub_add_cancel hi) : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin t) = i)] at hst
    rcases hst.2 with ⟨_, _, hBstep, _⟩ | ⟨_, hvlast⟩
    · change ℓ ≤ B (φ i) - B (φ ⟨(i : ℕ) - 1, by omega⟩); omega
    · exfalso
      have hφlt := hφ_mono (Fin.mk_lt_mk.mpr (by omega) : i < ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩)
      rw [hvlast, hφ_last] at hφlt
      exact lt_irrefl slast hφlt
  have hba_ov : ∀ (i : Fin t) (hi : 0 < (i : ℕ)),
      ℓ ≤ b ⟨(i : ℕ) - 1, by omega⟩ - a i := by
    intro i hi
    have h_ilt : (i : ℕ) < t := i.is_lt
    have hst := hstep ((i : ℕ) - 1) (by omega)
    rw [(Fin.ext (Nat.sub_add_cancel hi) : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin t) = i)] at hst
    rcases hst.2 with ⟨_, hAstep, _, _⟩ | ⟨hBge, hvlast⟩
    · change ℓ ≤ B (φ ⟨(i : ℕ) - 1, by omega⟩) - A (φ i); omega
    · change ℓ ≤ B (φ ⟨(i : ℕ) - 1, by omega⟩) - A (φ i)
      have hvlast' : φ i = slast := hvlast
      rw [hvlast']; omega
  have hdisj : ∀ i j : Fin t, (i : ℕ) + 2 ≤ (j : ℕ) → b i - ℓ + 1 ≤ a j := by
    intro i j hij
    have hj_lt : (j : ℕ) < t := j.is_lt
    have hit : (i : ℕ) + 1 < t := by omega
    have hst := hstep (i : ℕ) hit
    rw [(Fin.ext rfl : (⟨(i : ℕ), by omega⟩ : Fin t) = i)] at hst
    let i1 : Fin t := ⟨(i : ℕ) + 1, hit⟩
    have hφ_i1_j : φ i1 < φ j := hφ_mono (Fin.mk_lt_mk.mpr (by omega))
    rcases hst.2 with ⟨_, _, hBstep, hmax⟩ | ⟨_, hvlast⟩
    · by_contra hcontra
      have hcontra' : A (φ j) < B (φ i) - ℓ + 1 := not_le.mp hcontra
      have hB_ij : B (φ i1) < B (φ j) := hstd₀.2.2.2.1 hφ_i1_j
      have hBstep' : B (φ i) + ℓ ≤ B (φ i1) := hBstep
      exact not_le_of_gt hφ_i1_j (hmax (φ j) (by omega) (by omega))
    · exfalso
      have hlt_slast : (φ j : ℕ) < s := (φ j).is_lt
      have h1 : (φ i1 : ℕ) < (φ j : ℕ) := hφ_i1_j
      have h2 : (φ i1 : ℕ) = s - 1 := congrArg Fin.val hvlast
      omega
  have hpow' : ℋ'.IsPowerfulIntervalSet ℓ n := by
    refine ⟨hℓ, by omega, fun p hp ↦ hstd'.bounds_of_mem hp, fun h hh0 hhn ↦ ?_⟩
    by_cases htail : n - 2 * ℓ ≤ h
    · let tlast : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩
      refine ⟨(a tlast, b tlast), mem_range_self tlast, ?_⟩
      rw [intervalCaptures_mk]
      have ha_last : a tlast ≤ n - 2 * ℓ := by change A (φ tlast) ≤ n - 2 * ℓ; rwa [hφ_last]
      have hb_last : b tlast = n := by change B (φ tlast) = n; rw [hφ_last, hBlast]
      omega
    · push Not at htail
      let S := Finset.univ.filter fun k : Fin t ↦ a k ≤ h
      have hS : S.Nonempty := ⟨⟨0, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by change A (φ ⟨0, ht⟩) ≤ h; rwa [hφ_zero, hA0]⟩⟩
      let k := S.max' hS
      have hk_mem : a k ≤ h := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      by_cases hbk : h + ℓ ≤ b k
      · exact ⟨(a k, b k), mem_range_self k, ⟨hk_mem, by omega, hbk⟩⟩
      · push Not at hbk
        have hk_lt_t : (k : ℕ) < t := k.is_lt
        have hkt : (k : ℕ) + 1 < t := by
          by_contra hge
          have hklast : k = ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ :=
            Fin.ext (by change (k : ℕ) = t - 1; omega)
          have hb_last : b k = n := by
            rw [hklast]; change B (φ ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩) = n; rw [hφ_last, hBlast]
          omega
        let k1 : Fin t := ⟨(k : ℕ) + 1, hkt⟩
        have hov := hba_ov k1 (by change 0 < (k : ℕ) + 1; omega)
        rw [(Fin.ext rfl : (⟨(k1 : ℕ) - 1, by omega⟩ : Fin t) = k)] at hov
        have hk1_le_k : k1 ≤ k :=
          Finset.le_max' S k1 (Finset.mem_filter.mpr ⟨Finset.mem_univ k1, by omega⟩)
        have hlt_k : (k : ℕ) < (k1 : ℕ) := Nat.lt_succ_self (k : ℕ)
        have hle_k : (k1 : ℕ) ≤ (k : ℕ) := hk1_le_k
        omega
  exact ⟨ℋ', t, a, b, hsub', hpow', hstd', hdisj, hb_gap, hba_ov, fun k ↦ hlen₀ (φ k)⟩

/-- **Repaired minimal half-powerful reduction**: if `0 < ℓ`, `2ℓ ≤ n`, and `ℋ` is `2ℓ`-powerful in
`(0, n)`, then there exists a **minimal** `ℓ`-powerful subset `ℋ' ⊆ ℋ` in standard form `(t, a, b)`
satisfying:
1. `b i - ℓ + 2 ≤ a j` whenever `i + 2 ≤ j`,
2. `ℓ ≤ b i - b (i - 1)` whenever `0 < i` and `i + 1 < t`,
3. `ℓ - 1 ≤ b (i - 1) - a i` whenever `0 < i` (repaired from `ℓ` to `ℓ - 1`), and
4. `2ℓ ≤ b i - a i` for all `i : Fin t`. -/
theorem IsPowerfulIntervalSet.exists_min_standardForm_half_powerful {ℋ : Set (ℤ × ℤ)} {ℓ n : ℤ}
    (hℓ : 0 < ℓ) (hn : 2 * ℓ ≤ n) (hℋ : ℋ.IsPowerfulIntervalSet (2 * ℓ) n) :
    ∃ (ℋ' : Set (ℤ × ℤ)) (t : ℕ) (a b : Fin t → ℤ),
      ℋ' ⊆ ℋ ∧ ℋ'.IsMinPowerfulIntervalSet ℓ n ∧ ℋ'.IsIntervalStandardForm n t a b ∧
        (∀ i j : Fin t, (i : ℕ) + 2 ≤ (j : ℕ) → b i - ℓ + 2 ≤ a j) ∧
        (∀ (i : Fin t) (hi : 0 < (i : ℕ)), (i : ℕ) + 1 < t →
          ℓ ≤ b i - b ⟨(i : ℕ) - 1, by omega⟩) ∧
        (∀ (i : Fin t) (hi : 0 < (i : ℕ)), ℓ - 1 ≤ b ⟨(i : ℕ) - 1, by omega⟩ - a i) ∧
        ∀ i : Fin t, 2 * ℓ ≤ b i - a i := by
  rcases hℋ.exists_standardForm_half_powerful hℓ hn with
    ⟨ℋ₁, t₁, a₁, b₁, hsub₁, hpow₁, hstd₁, _, hb_gap₁, _, hlen₁⟩
  rcases hpow₁.exists_min_subset with ⟨ℋ', hsub', hmin'⟩
  rcases hmin'.exists_standardForm with ⟨t, a, b, hstd'⟩
  rcases hstd₁.subset_embedding hstd' hsub' with ⟨φ, _, ha_eq, hb_eq⟩
  refine ⟨ℋ', t, a, b, Subset.trans hsub' hsub₁, hmin', hstd',
    fun i j hij ↦ hmin'.le_left_of_add_two_le hstd' hij,
    hstd₁.hereditary_interior_right_gap hstd' hsub' hb_gap₁,
    fun i hi ↦ hmin'.sub_one_le_right_pred_sub_left hstd' hi,
    fun i ↦ ?_⟩
  rw [ha_eq, hb_eq]
  exact hlen₁ (φ i)

/-- **Counterexample to the unamended minimal half-powerful overlap bound**: at `ℓ = 2, n = 7`, the
family `ℋ = {(0, 4), (1, 5), (2, 6), (3, 7)}` is `4`-powerful in `(0, 7)`, yet no minimal
`2`-powerful subset `ℋ' ⊆ ℋ` in standard form `(t, a, b)` satisfies `2 ≤ b (i - 1) - a i` for all
`0 < i` (its unique minimal `2`-powerful subset is `{(0, 4), (3, 7)}`, where
`b 0 - a 1 = 4 - 3 = 1 < 2`). -/
theorem exists_counterexample_int2_minimal_strict_overlap :
    ∃ (ℓ n : ℤ) (ℋ : Set (ℤ × ℤ)),
      0 < 2 * ℓ ∧ 2 * ℓ ≤ n ∧ ℋ.IsPowerfulIntervalSet (2 * ℓ) n ∧
        ¬ ∃ (ℋ' : Set (ℤ × ℤ)) (t : ℕ) (a b : Fin t → ℤ),
            ℋ' ⊆ ℋ ∧ ℋ'.IsMinPowerfulIntervalSet ℓ n ∧
              ℋ'.IsIntervalStandardForm n t a b ∧
              ∀ (i : Fin t) (hi : 0 < (i : ℕ)), ℓ ≤ b ⟨(i : ℕ) - 1, by omega⟩ - a i := by
  let ℋ : Set (ℤ × ℤ) := {(0, 4), (1, 5), (2, 6), (3, 7)}
  refine ⟨2, 7, ℋ, by omega, by omega, ?_, ?_⟩
  · refine ⟨by omega, by omega, ?_, fun h hh0 hhn ↦ ?_⟩
    · rintro p (rfl | rfl | rfl | rfl) <;> simp
    · exact ⟨(h, h + 4), by
        rcases (by omega : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3) with rfl | rfl | rfl | rfl <;>
          simp [ℋ], by simp⟩
  · rintro ⟨ℋ', t, a, b, hsub, hmin, hstd, hov⟩
    let ℋ₀ : Set (ℤ × ℤ) := {(0, 4), (3, 7)}
    have h04_mem : (0, 4) ∈ ℋ' := by
      rcases hmin.1.2.2.2 0 le_rfl (by omega) with ⟨p, hp, hpcap⟩
      rcases hsub hp with rfl | rfl | rfl | rfl <;> first | exact hp | simp at hpcap
    have h37_mem : (3, 7) ∈ ℋ' := by
      rcases hmin.1.2.2.2 5 (by omega) (by omega) with ⟨p, hp, hpcap⟩
      rcases hsub hp with rfl | rfl | rfl | rfl <;> first | exact hp | simp at hpcap
    have hsub₀ : ℋ₀ ⊆ ℋ' := by rintro p (rfl | rfl); exacts [h04_mem, h37_mem]
    have hpow₀ : ℋ₀.IsPowerfulIntervalSet 2 7 := by
      refine ⟨by omega, by omega, fun p hp ↦ ?_, fun h hh0 hhn ↦ ?_⟩
      · rcases hp with rfl | rfl <;> simp
      · by_cases hle2 : h ≤ 2
        · exact ⟨(0, 4), Or.inl rfl, by rw [intervalCaptures_mk]; omega⟩
        · exact ⟨(3, 7), Or.inr rfl, by rw [intervalCaptures_mk]; omega⟩
    have hℋ'_eq : ℋ' = ℋ₀ := (hmin.2 ℋ₀ hsub₀ hpow₀).symm
    let a₀ : Fin 2 → ℤ := fun i ↦ if (i : ℕ) = 0 then 0 else 3
    let b₀ : Fin 2 → ℤ := fun i ↦ if (i : ℕ) = 0 then 4 else 7
    have hstd₀ : ℋ'.IsIntervalStandardForm 7 2 a₀ b₀ := by
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · rw [hℋ'_eq]
        ext p
        simp only [ℋ₀, mem_insert_iff, mem_singleton_iff, mem_range]
        refine ⟨fun hp ↦ ?_, fun ⟨⟨k, hk⟩, hkp⟩ ↦ ?_⟩
        · rcases hp with rfl | rfl
          · exact ⟨⟨0, by omega⟩, by simp [a₀, b₀]⟩
          · exact ⟨⟨1, by omega⟩, by simp [a₀, b₀]⟩
        · subst hkp
          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [a₀, b₀]
      · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
        have hij' : i < j := hij
        simp [a₀, show i = 0 by omega, show j = 1 by omega]
      · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
        have hij' : i < j := hij
        simp [b₀, show i = 0 by omega, show j = 1 by omega]
      · rintro ⟨i, hi⟩
        by_cases hi0 : i = 0 <;> simp [a₀, b₀, hi0]
    have ht_eq : t = 2 := hstd.card_eq hstd₀
    subst ht_eq
    rcases hstd.eq_of_card_eq hstd₀ with ⟨rfl, rfl⟩
    have h1 := hov ⟨1, by omega⟩ Nat.zero_lt_one
    simp [a₀, b₀] at h1

/-! ### 5. Quarter-Length Powerful Endpoint Separation and Counterexamples -/

/-- **Signed quarter-powerful endpoint separation**: if `0 < ℓ`, `4ℓ ≤ n`, and `ℋ` is `4ℓ`-powerful
in `(0, n)`, then there exists an `ℓ`-powerful subset `ℋ' ⊆ ℋ` in standard form `(t, a, b)` with
signed pairwise `ℓ`-separation:
1. `ℓ ≤ a j - a i` for `i < j` with `(i, j) ≠ (0, 1)`,
2. `ℓ ≤ b j - b i` for `i < j` with `(i, j) ≠ (t - 2, t - 1)`,
3. `ℓ ≤ b i - a j` whenever `j ≤ i + 1`, and
4. `ℓ ≤ a j - b i` whenever `i + 3 ≤ j`. -/
theorem IsPowerfulIntervalSet.exists_standardForm_quarter_powerful_signed {ℋ : Set (ℤ × ℤ)}
    {ℓ n : ℤ} (hℓ : 0 < ℓ) (hn : 4 * ℓ ≤ n) (hℋ : ℋ.IsPowerfulIntervalSet (4 * ℓ) n) :
    ∃ (ℋ' : Set (ℤ × ℤ)) (t : ℕ) (a b : Fin t → ℤ),
      ℋ' ⊆ ℋ ∧ ℋ'.IsPowerfulIntervalSet ℓ n ∧ ℋ'.IsIntervalStandardForm n t a b ∧
        (∀ i j : Fin t, i < j → ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 1) → ℓ ≤ a j - a i) ∧
        (∀ i j : Fin t, i < j → ¬ ((i : ℕ) + 2 = t ∧ (j : ℕ) + 1 = t) → ℓ ≤ b j - b i) ∧
        (∀ i j : Fin t, (j : ℕ) ≤ (i : ℕ) + 1 → ℓ ≤ b i - a j) ∧
        ∀ i j : Fin t, (i : ℕ) + 3 ≤ (j : ℕ) → ℓ ≤ a j - b i := by
  have h22 : 2 * (2 * ℓ) = 4 * ℓ := by omega
  have hℋ_4 : ℋ.IsPowerfulIntervalSet (2 * (2 * ℓ)) n := h22.symm ▸ hℋ
  rcases hℋ_4.exists_min_standardForm_half_powerful (by omega) (by omega) with
    ⟨ℋ₁, t₁, a₁, b₁, hsub₁, hmin₁, hstd₁, _, hb_gap₁, _, _⟩
  have hpow₁_rev : (flipInterval n '' ℋ₁).IsPowerfulIntervalSet (2 * ℓ) n :=
    (isPowerfulIntervalSet_image_flipInterval_iff n (2 * ℓ) ℋ₁).mpr hmin₁.1
  rcases hpow₁_rev.exists_standardForm_half_powerful hℓ (by omega) with
    ⟨ℋ₂_rev, t, α, β, hsub₂_rev, hpow₂_rev, hstd₂_rev, hdisj_rev, hβ_gap, hβα_ov, hlen_rev⟩
  let ℋ' : Set (ℤ × ℤ) := flipInterval n '' ℋ₂_rev
  let a : Fin t → ℤ := fun i ↦ n - β i.rev
  let b : Fin t → ℤ := fun i ↦ n - α i.rev
  have hsub'_₁ : ℋ' ⊆ ℋ₁ := by
    calc ℋ' = flipInterval n '' ℋ₂_rev := rfl
      _ ⊆ flipInterval n '' (flipInterval n '' ℋ₁) := image_mono hsub₂_rev
      _ = ℋ₁ := image_flipInterval_image_flipInterval n ℋ₁
  have hpow' : ℋ'.IsPowerfulIntervalSet ℓ n :=
    (isPowerfulIntervalSet_image_flipInterval_iff n ℓ ℋ₂_rev).mpr hpow₂_rev
  have hstd' : ℋ'.IsIntervalStandardForm n t a b := hstd₂_rev.image_flipInterval
  have hb_gap : ∀ (i : Fin t) (hi : 0 < (i : ℕ)), (i : ℕ) + 1 < t →
      2 * ℓ ≤ b i - b ⟨(i : ℕ) - 1, by omega⟩ :=
    hstd₁.hereditary_interior_right_gap hstd' hsub'_₁ hb_gap₁
  have ha_gap : ∀ (i : Fin t), 0 < (i : ℕ) → (h : (i : ℕ) + 1 < t) →
      ℓ ≤ a ⟨(i : ℕ) + 1, h⟩ - a i := by
    intro i hi0 hit
    let i1 : Fin t := ⟨(i : ℕ) + 1, hit⟩
    have hu0 : 0 < (i.rev : ℕ) := by rw [Fin.val_rev]; omega
    have hut : (i.rev : ℕ) + 1 < t := by rw [Fin.val_rev]; omega
    have hstep := hβ_gap i.rev hu0 hut
    have hpred : (⟨(i.rev : ℕ) - 1, by omega⟩ : Fin t) = i1.rev := by
      ext; simp only [Fin.val_rev, i1]; omega
    rw [hpred] at hstep
    change ℓ ≤ (n - β i1.rev) - (n - β i.rev); omega
  have hba_adj : ∀ (j : Fin t) (hj : 0 < (j : ℕ)),
      ℓ ≤ b ⟨(j : ℕ) - 1, by omega⟩ - a j := by
    intro j hj0
    have hjt : (j : ℕ) < t := j.is_lt
    let j0 : Fin t := ⟨(j : ℕ) - 1, by omega⟩
    have hu0 : 0 < (j0.rev : ℕ) := by rw [Fin.val_rev]; change 0 < t - ((j : ℕ) - 1 + 1); omega
    have hstep := hβα_ov j0.rev hu0
    have hpred : (⟨(j0.rev : ℕ) - 1, by omega⟩ : Fin t) = j.rev := by
      ext; simp only [Fin.val_rev, j0]; omega
    rw [hpred] at hstep
    change ℓ ≤ (n - α j0.rev) - (n - β j.rev); omega
  have hlen' : ∀ i : Fin t, 2 * ℓ ≤ b i - a i := by
    intro i
    have h := hlen_rev i.rev
    change 2 * ℓ ≤ (n - α i.rev) - (n - β i.rev); omega
  have hdisj' : ∀ i j : Fin t, (i : ℕ) + 2 ≤ (j : ℕ) → b i - ℓ + 1 ≤ a j := by
    intro i j hij
    have hj_lt : (j : ℕ) < t := j.is_lt
    have h := hdisj_rev j.rev i.rev (by simp only [Fin.val_rev]; omega)
    change (n - α i.rev) - ℓ + 1 ≤ n - β j.rev; omega
  refine ⟨ℋ', t, a, b, Subset.trans hsub'_₁ hsub₁, hpow', hstd', ?_, ?_, ?_, ?_⟩
  · intro i j hij hnot01
    have hij_val : (i : ℕ) < (j : ℕ) := hij
    have hj_lt : (j : ℕ) < t := j.is_lt
    by_cases hi0 : (i : ℕ) = 0
    · have hj2 : 2 ≤ (j : ℕ) := by omega
      have h1t : 1 + 1 < t := by omega
      have hstep := ha_gap ⟨1, by omega⟩ Nat.zero_lt_one h1t
      have ha01 : a i < a ⟨1, by omega⟩ := hstd'.2.2.1 (Fin.mk_lt_mk.mpr (by omega))
      have ha2j : a ⟨2, h1t⟩ ≤ a j := hstd'.2.2.1.monotone (Fin.le_def.mpr hj2)
      change ℓ ≤ a ⟨2, h1t⟩ - a ⟨1, by omega⟩ at hstep; omega
    · have hit : (i : ℕ) + 1 < t := by omega
      have hstep := ha_gap i (Nat.pos_of_ne_zero hi0) hit
      have hai1j : a ⟨(i : ℕ) + 1, hit⟩ ≤ a j :=
        hstd'.2.2.1.monotone (Fin.le_def.mpr (by change (i : ℕ) + 1 ≤ (j : ℕ); omega))
      omega
  · intro i j hij hnotlast
    have hij_val : (i : ℕ) < (j : ℕ) := hij
    have hj_lt : (j : ℕ) < t := j.is_lt
    by_cases hjt : (j : ℕ) + 1 < t
    · have hstep := hb_gap j (by omega) hjt
      have hbi : b i ≤ b ⟨(j : ℕ) - 1, by omega⟩ :=
        hstd'.2.2.2.1.monotone (Fin.le_def.mpr (by change (i : ℕ) ≤ (j : ℕ) - 1; omega))
      omega
    · have hi_lt : (i : ℕ) + 2 < t := by omega
      let m : Fin t := ⟨t - 2, by omega⟩
      have hstep := hb_gap m (by change 0 < t - 2; omega) (by change t - 2 + 1 < t; omega)
      have hbi : b i ≤ b ⟨(m : ℕ) - 1, by omega⟩ :=
        hstd'.2.2.2.1.monotone (Fin.le_def.mpr (by change (i : ℕ) ≤ t - 2 - 1; omega))
      have hbm : b m < b j := hstd'.2.2.2.1 (Fin.mk_lt_mk.mpr (by omega))
      omega
  · intro i j hji
    by_cases heq : (j : ℕ) = (i : ℕ) + 1
    · have hj0 : 0 < (j : ℕ) := by omega
      have hstep := hba_adj j hj0
      have hidx : (⟨(j : ℕ) - 1, by omega⟩ : Fin t) = i :=
        Fin.ext (by change (j : ℕ) - 1 = (i : ℕ); omega)
      rwa [hidx] at hstep
    · have haj_le : a j ≤ a i := hstd'.2.2.1.monotone (Fin.le_def.mpr (by omega))
      have hleni := hlen' i
      omega
  · intro i j hij3
    have hj_lt : (j : ℕ) < t := j.is_lt
    let m : Fin t := ⟨(j : ℕ) - 2, by omega⟩
    have hgap_m := hb_gap m (by change 0 < (j : ℕ) - 2; omega)
      (by change (j : ℕ) - 2 + 1 < t; omega)
    have hdisj_mj := hdisj' m j (by change (j : ℕ) - 2 + 2 ≤ (j : ℕ); omega)
    have hbi_le : b i ≤ b ⟨(m : ℕ) - 1, by omega⟩ :=
      hstd'.2.2.2.1.monotone (Fin.le_def.mpr (by change (i : ℕ) ≤ (j : ℕ) - 2 - 1; omega))
    omega

/-- **Repaired quarter-powerful endpoint separation and interleaved order**: if `0 < ℓ`, `4ℓ ≤ n`,
and `ℋ` is `4ℓ`-powerful in `(0, n)`, then there exists an `ℓ`-powerful subset `ℋ' ⊆ ℋ` in standard
form `(t, a, b)` such that:
1. `a 0 = 0` and `b (t - 1) = n`;
2. when `2 ≤ t`, `a 0 < a 1` and `b (t - 2) < b (t - 1)`, with `a 1 < b 0` when `t = 2`, and when
   `3 ≤ t`:
   `a 1 < min (a 2) (b 0)`, `min (a i) (b (i - 2)) ≤ max (a i) (b (i - 2))` (`2 ≤ i`),
   `max (a i) (b (i - 2)) < min (a (i + 1)) (b (i - 1))` (`2 ≤ i` and `i + 1 < t`), and
   `max (a (t - 1)) (b (t - 3)) < b (t - 2)`;
3. every two endpoints differ by at least `ℓ` except possibly `(a 0, a 1)`,
   `(b (t - 2), b (t - 1))`, and `(b i, a (i + 2))`. -/
theorem IsPowerfulIntervalSet.exists_standardForm_quarter_powerful {ℋ : Set (ℤ × ℤ)}
    {ℓ n : ℤ} (hℓ : 0 < ℓ) (hn : 4 * ℓ ≤ n) (hℋ : ℋ.IsPowerfulIntervalSet (4 * ℓ) n) :
    ∃ (ℋ' : Set (ℤ × ℤ)) (t : ℕ) (a b : Fin t → ℤ)
      (hstd : ℋ'.IsIntervalStandardForm n t a b),
      ℋ' ⊆ ℋ ∧ ℋ'.IsPowerfulIntervalSet ℓ n ∧
        a ⟨0, hstd.1⟩ = 0 ∧
        b ⟨t - 1, Nat.sub_lt hstd.1 Nat.one_pos⟩ = n ∧
        (∀ ht2 : 2 ≤ t,
          a ⟨0, by omega⟩ < a ⟨1, by omega⟩ ∧
          b ⟨t - 2, by omega⟩ < b ⟨t - 1, by omega⟩ ∧
          (t = 2 → a ⟨1, by omega⟩ < b ⟨0, by omega⟩) ∧
          (∀ ht3 : 3 ≤ t,
            a ⟨1, by omega⟩ < min (a ⟨2, by omega⟩) (b ⟨0, by omega⟩) ∧
            max (a ⟨t - 1, by omega⟩) (b ⟨t - 3, by omega⟩) < b ⟨t - 2, by omega⟩ ∧
            (∀ (i : Fin t) (hi : 2 ≤ (i : ℕ)),
              min (a i) (b ⟨(i : ℕ) - 2, by omega⟩) ≤
                max (a i) (b ⟨(i : ℕ) - 2, by omega⟩)) ∧
            ∀ (i : Fin t) (hi : 2 ≤ (i : ℕ)) (hit : (i : ℕ) + 1 < t),
              max (a i) (b ⟨(i : ℕ) - 2, by omega⟩) <
                min (a ⟨(i : ℕ) + 1, hit⟩) (b ⟨(i : ℕ) - 1, by omega⟩))) ∧
        (∀ i j : Fin t, i < j → ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 1) → ℓ ≤ a j - a i) ∧
        (∀ i j : Fin t, i < j → ¬ ((i : ℕ) + 2 = t ∧ (j : ℕ) + 1 = t) → ℓ ≤ b j - b i) ∧
        ∀ i j : Fin t, (j : ℕ) ≠ (i : ℕ) + 2 → ℓ ≤ |a j - b i| := by
  rcases hℋ.exists_standardForm_quarter_powerful_signed hℓ hn with
    ⟨ℋ', t, a, b, hsub, hpow, hstd, ha_sep, hb_sep, hba_le, hab_ge⟩
  refine ⟨ℋ', t, a, b, hstd, hsub, hpow, hpow.first_eq_zero hstd, hpow.last_eq_n hstd,
    ?_, ha_sep, hb_sep, ?_⟩
  · intro ht2
    have ha01 : a ⟨0, by omega⟩ < a ⟨1, by omega⟩ :=
      hstd.2.2.1 (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    have hbt : b ⟨t - 2, by omega⟩ < b ⟨t - 1, by omega⟩ :=
      hstd.2.2.2.1 (Fin.mk_lt_mk.mpr (by omega))
    have ha1_lt_b0 : a ⟨1, by omega⟩ < b ⟨0, by omega⟩ := by
      have h := hba_le ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
      omega
    refine ⟨ha01, hbt, fun _ ↦ ha1_lt_b0, fun ht3 ↦ ?_⟩
    refine ⟨lt_min (hstd.2.2.1 (Fin.mk_lt_mk.mpr (by omega))) ha1_lt_b0, ?_,
      fun _ _ ↦ le_trans (min_le_left _ _) (le_max_left _ _), ?_⟩
    · refine max_lt ?_ (hstd.2.2.2.1 (Fin.mk_lt_mk.mpr (by omega)))
      have h := hba_le ⟨t - 2, by omega⟩ ⟨t - 1, by omega⟩ (by simp; omega)
      omega
    · intro i hi hit
      refine max_lt (lt_min (hstd.2.2.1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))) ?_)
        (lt_min ?_ (hstd.2.2.2.1 (Fin.mk_lt_mk.mpr (by omega))))
      · have h := hba_le ⟨(i : ℕ) - 1, by omega⟩ i (by simp; omega); omega
      · have h := hab_ge ⟨(i : ℕ) - 2, by omega⟩ ⟨(i : ℕ) + 1, hit⟩ (by simp; omega); omega
  · intro i j hne
    by_cases hle : (j : ℕ) ≤ (i : ℕ) + 1
    · have h := hba_le i j hle
      exact le_trans (by omega : ℓ ≤ -(a j - b i)) (neg_le_abs (a j - b i))
    · exact le_trans (hab_ge i j (by omega)) (le_abs_self (a j - b i))

/-- **First boundary counterexample to the unamended quarter-powerful display (`t = 1`)**: at
`ℓ = 1, n = 4`, `ℋ = {(0, 4)}` satisfies `0 < 4ℓ ≤ n` and is `4ℓ`-powerful in `(0, n)`, yet every
`ℓ`-powerful subset `ℋ' ⊆ ℋ` in standard form `(t, a, b)` has `t = 1` (not `2 ≤ t`). -/
theorem exists_counterexample_mainint_two_le_card :
    ∃ (ℓ n : ℤ) (ℋ : Set (ℤ × ℤ)),
      0 < 4 * ℓ ∧ 4 * ℓ ≤ n ∧ ℋ.IsPowerfulIntervalSet (4 * ℓ) n ∧
        ¬ ∃ (ℋ' : Set (ℤ × ℤ)) (t : ℕ) (a b : Fin t → ℤ),
            ℋ' ⊆ ℋ ∧ ℋ'.IsPowerfulIntervalSet ℓ n ∧
              ℋ'.IsIntervalStandardForm n t a b ∧ 2 ≤ t := by
  let ℋ : Set (ℤ × ℤ) := {(0, 4)}
  refine ⟨1, 4, ℋ, by omega, by omega, ?_, ?_⟩
  · refine ⟨by omega, by omega, fun p hp ↦ ?_, fun h hh0 hhn ↦ ?_⟩
    · rcases hp with rfl; simp
    · have h0 : h = 0 := by omega
      subst h0; exact ⟨(0, 4), rfl, by simp⟩
  · rintro ⟨ℋ', t, a, b, hsub, _, hstd, ht2⟩
    let i0 : Fin t := ⟨0, by omega⟩
    let i1 : Fin t := ⟨1, by omega⟩
    have hp0 := hsub (hstd.2.1 ▸ mem_range_self i0)
    have hp1 := hsub (hstd.2.1 ▸ mem_range_self i1)
    simp only [ℋ, mem_singleton_iff] at hp0 hp1
    have ha_lt : a i0 < a i1 := hstd.2.2.1 (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    have ha0 : a i0 = 0 := congrArg Prod.fst hp0
    have ha1 : a i1 = 0 := congrArg Prod.fst hp1
    omega

/-- **Second boundary counterexample to the unamended quarter-powerful display (`min = max`)**: at
`ℓ = 2, n = 16`, `ℋ = {(0, 8), (1, 15), (8, 16)}` satisfies `0 < 4ℓ ≤ n` and is `4ℓ`-powerful in
`(0, n)`, yet no `ℓ`-powerful subset `ℋ' ⊆ ℋ` in standard form `(t, a, b)` satisfies either
`t = 2 ∧ a 1 < b 0` or `3 ≤ t ∧ ∀ i ≥ 2, min (a i) (b (i - 2)) < max (a i) (b (i - 2))`. -/
theorem exists_counterexample_mainint_strict_min_lt_max :
    ∃ (ℓ n : ℤ) (ℋ : Set (ℤ × ℤ)),
      0 < 4 * ℓ ∧ 4 * ℓ ≤ n ∧ ℋ.IsPowerfulIntervalSet (4 * ℓ) n ∧
        ¬ ∃ (ℋ' : Set (ℤ × ℤ)) (t : ℕ) (a b : Fin t → ℤ),
            ℋ' ⊆ ℋ ∧ ℋ'.IsPowerfulIntervalSet ℓ n ∧
              ℋ'.IsIntervalStandardForm n t a b ∧ 2 ≤ t ∧
              ((t = 2 ∧ ∀ ht2 : 2 ≤ t, a ⟨1, by omega⟩ < b ⟨0, by omega⟩) ∨
                (3 ≤ t ∧ ∀ (i : Fin t) (hi : 2 ≤ (i : ℕ)),
                  min (a i) (b ⟨(i : ℕ) - 2, by omega⟩) <
                    max (a i) (b ⟨(i : ℕ) - 2, by omega⟩))) := by
  let ℋ : Set (ℤ × ℤ) := {(0, 8), (1, 15), (8, 16)}
  refine ⟨2, 16, ℋ, by omega, by omega, ?_, ?_⟩
  · refine ⟨by omega, by omega, fun p hp ↦ ?_, fun h hh0 hhn ↦ ?_⟩
    · rcases hp with rfl | rfl | rfl <;> simp
    · by_cases h0 : h = 0
      · subst h0; exact ⟨(0, 8), by simp [ℋ], by simp⟩
      · by_cases h8 : h = 8
        · subst h8; exact ⟨(8, 16), by simp [ℋ], by simp⟩
        · exact ⟨(1, 15), by simp [ℋ], by rw [intervalCaptures_mk]; omega⟩
  · rintro ⟨ℋ', t, a, b, hsub, hpow, hstd, _, hcases⟩
    have h08_mem : (0, 8) ∈ ℋ' := by
      rcases hpow.2.2.2 0 le_rfl (by omega) with ⟨p, hp, hpcap⟩
      rcases hsub hp with rfl | rfl | rfl <;> first | exact hp | simp at hpcap
    have h816_mem : (8, 16) ∈ ℋ' := by
      rcases hpow.2.2.2 14 (by omega) (by omega) with ⟨p, hp, hpcap⟩
      rcases hsub hp with rfl | rfl | rfl <;> first | exact hp | simp at hpcap
    rw [hstd.2.1] at h08_mem h816_mem
    rcases h08_mem with ⟨i₀, hi₀⟩
    rcases h816_mem with ⟨i₂, hi₂⟩
    have hi₀_eq : i₀ = ⟨0, hstd.1⟩ := by
      by_contra hne
      have hlt : ⟨0, hstd.1⟩ < i₀ := Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h))
      have ha_lt := hstd.2.2.1 hlt
      have ha_nonneg := (hstd.2.2.2.2 ⟨0, hstd.1⟩).1
      have hi₀_fst : a i₀ = 0 := congrArg Prod.fst hi₀
      omega
    have hi₂_eq : i₂ = ⟨t - 1, Nat.sub_lt hstd.1 Nat.one_pos⟩ := by
      by_contra hne
      have hi₂_lt : (i₂ : ℕ) < t := i₂.is_lt
      have hne_val : (i₂ : ℕ) ≠ t - 1 := fun h ↦ hne (Fin.ext h)
      have hlt : i₂ < ⟨t - 1, Nat.sub_lt hstd.1 Nat.one_pos⟩ := Fin.mk_lt_mk.mpr (by omega)
      have hb_lt := hstd.2.2.2.1 hlt
      have hb_le := (hstd.2.2.2.2 ⟨t - 1, Nat.sub_lt hstd.1 Nat.one_pos⟩).2.2
      have hi₂_snd : b i₂ = 16 := congrArg Prod.snd hi₂
      omega
    rcases hcases with ⟨ht_eq, hlt2⟩ | ⟨ht3, hlt3⟩
    · subst ht_eq
      have hb0 : b ⟨0, by omega⟩ = 8 := hi₀_eq ▸ congrArg Prod.snd hi₀
      have ha1 : a ⟨1, by omega⟩ = 8 := hi₂_eq ▸ congrArg Prod.fst hi₂
      have hlt := hlt2 (by omega)
      omega
    · have ht_le : t ≤ 3 := by
        let a₃ : Fin 3 → ℤ := fun k ↦ if (k : ℕ) = 0 then 0 else if (k : ℕ) = 1 then 1 else 8
        let b₃ : Fin 3 → ℤ := fun k ↦ if (k : ℕ) = 0 then 8 else if (k : ℕ) = 1 then 15 else 16
        have hstd₃ : ℋ.IsIntervalStandardForm 16 3 a₃ b₃ := by
          refine ⟨by omega, ?_, ?_, ?_, ?_⟩
          · ext p
            simp only [ℋ, mem_insert_iff, mem_singleton_iff, mem_range]
            refine ⟨fun hp ↦ ?_, fun ⟨⟨k, hk⟩, hkp⟩ ↦ ?_⟩
            · rcases hp with rfl | rfl | rfl
              · exact ⟨⟨0, by omega⟩, rfl⟩
              · exact ⟨⟨1, by omega⟩, rfl⟩
              · exact ⟨⟨2, by omega⟩, rfl⟩
            · subst hkp
              rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp [a₃, b₃]
          · intro ⟨u, hu⟩ ⟨v, hv⟩ huv
            have huv' : u < v := huv
            rcases (by omega : (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)) with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [a₃]
          · intro ⟨u, hu⟩ ⟨v, hv⟩ huv
            have huv' : u < v := huv
            rcases (by omega : (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)) with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [b₃]
          · rintro ⟨u, hu⟩
            rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl <;> simp [a₃, b₃]
        rcases hstd₃.subset_embedding hstd hsub with ⟨φ, hφ, _, _⟩
        simpa using Fintype.card_le_of_injective φ hφ.injective
      have ht_eq : t = 3 := by omega
      subst ht_eq
      have hb0 : b ⟨0, by omega⟩ = 8 := hi₀_eq ▸ congrArg Prod.snd hi₀
      have ha2 : a ⟨2, by omega⟩ = 8 := hi₂_eq ▸ congrArg Prod.fst hi₂
      have hlt := hlt3 ⟨2, by omega⟩ (by simp)
      change min (a ⟨2, by omega⟩) (b ⟨0, by omega⟩) <
        max (a ⟨2, by omega⟩) (b ⟨0, by omega⟩) at hlt
      rw [ha2, hb0] at hlt
      simp at hlt

/-! ### 6. Non-Vacuity and Non-Tautology Witnesses -/

/-- Positive witness for `Set.IntervalCaptures` on `ℤ × ℤ`. -/
theorem intervalCaptures_witness : IntervalCaptures (0, 5) (1, 3) := by simp

/-- Negative witness for `Set.IntervalCaptures` on `ℤ × ℤ`. -/
theorem not_intervalCaptures_witness : ¬ IntervalCaptures (2, 5) (1, 3) := by simp

/-- Positive witness for `Set.IsPowerfulIntervalSet` on `ℤ × ℤ`. -/
theorem isPowerfulIntervalSet_witness :
    ({(0, 3), (1, 4)} : Set (ℤ × ℤ)).IsPowerfulIntervalSet 2 4 := by
  refine ⟨by omega, by omega, fun p hp ↦ ?_, fun h hh0 hhn ↦ ?_⟩
  · rcases hp with rfl | rfl <;> simp
  · by_cases h1 : h ≤ 1
    · exact ⟨(0, 3), Or.inl rfl, by rw [intervalCaptures_mk]; omega⟩
    · exact ⟨(1, 4), Or.inr rfl, by rw [intervalCaptures_mk]; omega⟩

/-- Negative witness for `Set.IsPowerfulIntervalSet` on `ℤ × ℤ`. -/
theorem not_isPowerfulIntervalSet_witness :
    ¬ ({(0, 2), (2, 4)} : Set (ℤ × ℤ)).IsPowerfulIntervalSet 2 4 := by
  intro hpow
  rcases hpow.2.2.2 1 (by omega) (by omega) with ⟨p, rfl | rfl, hpcap⟩ <;> simp at hpcap

/-- Positive witness for `Set.IsMinPowerfulIntervalSet` on `ℤ × ℤ`. -/
theorem isMinPowerfulIntervalSet_witness :
    ({(0, 3), (1, 4)} : Set (ℤ × ℤ)).IsMinPowerfulIntervalSet 2 4 := by
  refine ⟨isPowerfulIntervalSet_witness, fun ℋ' hsub hpow' ↦ Subset.antisymm hsub ?_⟩
  rintro p (rfl | rfl)
  · rcases hpow'.2.2.2 0 le_rfl (by omega) with ⟨q, hq, hqcap⟩
    rcases hsub hq with rfl | rfl <;> first | exact hq | simp at hqcap
  · rcases hpow'.2.2.2 2 (by omega) (by omega) with ⟨q, hq, hqcap⟩
    rcases hsub hq with rfl | rfl <;> first | exact hq | simp at hqcap

/-- Negative witness for `Set.IsMinPowerfulIntervalSet` on a `2`-powerful family in `(0, 4)`. -/
theorem not_isMinPowerfulIntervalSet_witness :
    ({(0, 4), (1, 3)} : Set (ℤ × ℤ)).IsPowerfulIntervalSet 2 4 ∧
      ¬ ({(0, 4), (1, 3)} : Set (ℤ × ℤ)).IsMinPowerfulIntervalSet 2 4 := by
  have hpow0 : ({(0, 4)} : Set (ℤ × ℤ)).IsPowerfulIntervalSet 2 4 :=
    ⟨by omega, by omega, fun p hp ↦ by rcases hp with rfl; simp,
      fun h _ _ ↦ ⟨(0, 4), rfl, by rw [intervalCaptures_mk]; omega⟩⟩
  refine ⟨hpow0.mono_subset (fun _ hp ↦ Or.inl hp)
    (fun p hp ↦ by rcases hp with rfl | rfl <;> simp), fun hmin ↦ ?_⟩
  have heq := hmin.2 {(0, 4)} (fun _ hp ↦ Or.inl hp) hpow0
  have hmem : ((1, 3) : ℤ × ℤ) ∈ ({(0, 4)} : Set (ℤ × ℤ)) := heq.symm ▸ Or.inr rfl
  simp at hmem

/-- Positive witness for `Set.IsIntervalStandardForm` on `ℤ × ℤ`. -/
theorem isIntervalStandardForm_witness :
    ({(0, 3), (1, 4)} : Set (ℤ × ℤ)).IsIntervalStandardForm 4 2
      (fun i ↦ (i : ℕ)) (fun i ↦ (i : ℕ) + 3) := by
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · ext p
    simp only [mem_insert_iff, mem_singleton_iff, mem_range]
    refine ⟨fun hp ↦ ?_, fun ⟨⟨k, hk⟩, hkp⟩ ↦ ?_⟩
    · rcases hp with rfl | rfl
      · exact ⟨⟨0, by omega⟩, by simp⟩
      · exact ⟨⟨1, by omega⟩, by simp⟩
    · subst hkp
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hij' : i < j := hij; dsimp; omega
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hij' : i < j := hij; dsimp; omega
  · rintro ⟨i, hi⟩; dsimp; omega

/-- Negative witness for existence of `Set.IsIntervalStandardForm`: nested intervals in `[0, 4]`
admit no standard form. -/
theorem not_exists_isIntervalStandardForm_witness :
    ¬ ∃ (t : ℕ) (a b : Fin t → ℤ),
        ({(0, 4), (1, 3)} : Set (ℤ × ℤ)).IsIntervalStandardForm 4 t a b := by
  rw [exists_isIntervalStandardForm_iff_no_nested]
  rintro ⟨_, _, hno⟩
  exact hno (0, 4) (Or.inl rfl) (1, 3) (Or.inr rfl) (by simp) (by simp)

end Set
