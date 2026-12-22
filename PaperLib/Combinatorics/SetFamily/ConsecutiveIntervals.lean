module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Consecutive Interval Runs and Indexed Set-Family Intersections

This module develops maximal consecutive integer intervals (runs) in finite subsets `I : Finset ℕ`
and the exact consecutive-intersection union identity for indexed families of finite sets:

1. **Consecutive intervals and maximal runs**: `Finset.IsConsecutiveInterval`,
   `Finset.IsMaximalConsecutiveInterval`, and `Finset.consecutiveIntervalCount`, together with
   sharp minimum–maximum endpoint characterizations and constructive `DecidablePred` instances.
2. **Left-endpoint bijection and run–adjacency identities**:
   `I.consecutiveIntervalCount = (I.filter fun j ↦ j = 0 ∨ j - 1 ∉ I).card`,
   `I.card = I.consecutiveIntervalCount + (I.filter fun j ↦ 0 < j ∧ j - 1 ∈ I).card`, and
   `I.card = I.consecutiveIntervalCount + (I.filter fun j ↦ j + 1 ∈ I).card`, together with
   base-case evaluations (`∅`, `{a}`, `Icc a b`) and single-run rigidity
   `I.consecutiveIntervalCount = 1 ↔ I.IsConsecutiveInterval`.
3. **Consecutive-intersection union identity**: for any finite indexed family `A : ℕ → Finset α`
   on `0, …, m` (and any `B : Fin (m + 1) → Finset α`), the exact additive `ℕ` identity, exact
   `ℤ` and `ℕ` subtraction identities, union-plus-intersection inequality, and consecutive-ones
   equality characterization.
4. **Non-vacuity and strictness witnesses**: positive and negative witnesses for consecutive
   intervals and maximal runs on `{0, 1, 3, 4, 5}`, and a concrete `Fin 3 → Finset (Fin 2)`
   family achieving strict inequality (`4 < 5`) with run count `2`.

## Main declarations

* `Finset.IsConsecutiveInterval`, `Finset.isConsecutiveInterval_def`,
  `Finset.isConsecutiveInterval_iff`, `Finset.isConsecutiveInterval_Icc`,
  `Finset.isConsecutiveInterval_singleton`, `Finset.not_isConsecutiveInterval_empty`,
  `Finset.IsConsecutiveInterval.nonempty`, `Finset.IsConsecutiveInterval.mem_of_le_of_le`,
  `Finset.isConsecutiveInterval_iff_eq_Icc_min'_max'`,
  `Finset.instDecidablePredIsConsecutiveInterval`.
* `Finset.IsMaximalConsecutiveInterval`, `Finset.isMaximalConsecutiveInterval_def`,
  `Finset.isMaximalConsecutiveInterval_iff`, `Finset.not_isMaximalConsecutiveInterval_empty`,
  `Finset.isMaximalConsecutiveInterval_iff_Icc`,
  `Finset.isMaximalConsecutiveInterval_iff_min'_max'`,
  `Finset.instDecidablePredIsMaximalConsecutiveInterval`.
* `Finset.consecutiveIntervalCount`, `Finset.consecutiveIntervalCount_def`,
  `Finset.consecutiveIntervalCount_eq_card_leftEndpoints`,
  `Finset.card_filter_succ_mem_eq_card_filter_pred_mem`,
  `Finset.card_eq_consecutiveIntervalCount_add_adjacentPred`,
  `Finset.card_eq_consecutiveIntervalCount_add_adjacentPairs`,
  `Finset.consecutiveIntervalCount_empty`, `Finset.consecutiveIntervalCount_singleton`,
  `Finset.consecutiveIntervalCount_Icc`, `Finset.one_le_consecutiveIntervalCount`,
  `Finset.consecutiveIntervalCount_eq_one_iff`.
* `Finset.familyIndexSet`, `Finset.familyIndexSet_def`, `Finset.mem_familyIndexSet`,
  `Finset.familyIndexSet_nonempty_iff`, `Finset.familyIndexSet_nonempty_of_mem_biUnion`,
  `Finset.familyIndexSetFin`, `Finset.familyIndexSetFin_def`, `Finset.mem_familyIndexSetFin`,
  `Finset.familyIndexSetFin_nonempty_iff`.
* `Finset.sum_card_eq_card_biUnion_add_sum_inter_add_sum_consecutiveIntervalCount_sub_one`,
  `Finset.sum_card_sub_biUnion_sub_inter_eq_sum_consecutiveIntervalCount_int`,
  `Finset.sum_card_sub_biUnion_sub_inter_eq_sum_consecutiveIntervalCount_nat`,
  `Finset.card_biUnion_add_sum_inter_le_sum_card`,
  `Finset.card_biUnion_add_sum_inter_eq_sum_card_iff`,
  `Finset.sum_card_eq_card_biUnion_add_sum_inter_add_sum_consecutiveIntervalCount_fin`,
  `Finset.sum_card_sub_biUnion_sub_inter_eq_sum_consecutiveIntervalCount_fin_int`,
  `Finset.card_biUnion_add_sum_inter_le_sum_card_fin`,
  `Finset.card_biUnion_add_sum_inter_eq_sum_card_fin_iff`.
* `Finset.isConsecutiveInterval_Icc_one_three`,
  `Finset.not_isConsecutiveInterval_pair_one_three`,
  `Finset.isMaximalConsecutiveInterval_witness_left`,
  `Finset.isMaximalConsecutiveInterval_witness_right`,
  `Finset.not_isMaximalConsecutiveInterval_witness`,
  `Finset.consecutiveIntervalCount_witness_two`,
  `Finset.exists_strict_card_biUnion_add_sum_inter_lt_sum_card_fin`.

## References

* Shi Chen, Xuanlong Ma, Tingzeng Wu, *On two problems concerning the geodesic transversal
  number of graphs*, arXiv:2610.39298 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

/-! ### 1. Consecutive Intervals and Maximal Runs -/

/-- A finite set `J : Finset ℕ` is a **consecutive interval** if `J = Icc a b` for some `a ≤ b`. -/
def IsConsecutiveInterval (J : Finset ℕ) : Prop :=
  ∃ a b : ℕ, a ≤ b ∧ J = Icc a b

/-- Definitional expansion of `Finset.IsConsecutiveInterval`. -/
theorem isConsecutiveInterval_def (J : Finset ℕ) :
    J.IsConsecutiveInterval = (∃ a b : ℕ, a ≤ b ∧ J = Icc a b) := rfl

/-- Logical characterization of `Finset.IsConsecutiveInterval`. -/
@[grind =] theorem isConsecutiveInterval_iff (J : Finset ℕ) :
    J.IsConsecutiveInterval ↔ ∃ a b : ℕ, a ≤ b ∧ J = Icc a b := Iff.rfl

/-- Every nonempty closed interval `Icc a b` (`a ≤ b`) is a consecutive interval. -/
@[simp] theorem isConsecutiveInterval_Icc {a b : ℕ} (hab : a ≤ b) :
    (Icc a b).IsConsecutiveInterval :=
  ⟨a, b, hab, rfl⟩

/-- Every singleton `{a}` is a consecutive interval. -/
@[simp] theorem isConsecutiveInterval_singleton (a : ℕ) :
    ({a} : Finset ℕ).IsConsecutiveInterval :=
  ⟨a, a, le_rfl, (Icc_self a).symm⟩

/-- Every consecutive interval is nonempty. -/
theorem IsConsecutiveInterval.nonempty {J : Finset ℕ} (hJ : J.IsConsecutiveInterval) :
    J.Nonempty := by
  rcases hJ with ⟨a, b, hab, rfl⟩
  exact ⟨a, mem_Icc.mpr ⟨le_rfl, hab⟩⟩

/-- The empty finset is not a consecutive interval. -/
@[simp] theorem not_isConsecutiveInterval_empty :
    ¬ (∅ : Finset ℕ).IsConsecutiveInterval :=
  fun h ↦ not_nonempty_empty h.nonempty

/-- Consecutive intervals are order-convex: if `a, b ∈ J` and `a ≤ x ≤ b`, then `x ∈ J`. -/
theorem IsConsecutiveInterval.mem_of_le_of_le {J : Finset ℕ} (hJ : J.IsConsecutiveInterval)
    {a b x : ℕ} (ha : a ∈ J) (hb : b ∈ J) (hax : a ≤ x) (hxb : x ≤ b) : x ∈ J := by
  rcases hJ with ⟨u, v, _, rfl⟩
  rw [mem_Icc] at ha hb ⊢
  exact ⟨le_trans ha.1 hax, le_trans hxb hb.2⟩

private lemma min'_Icc_eq {a b : ℕ} (hab : a ≤ b) :
    (Icc a b).min' ⟨a, mem_Icc.mpr ⟨le_rfl, hab⟩⟩ = a :=
  le_antisymm (min'_le _ a (mem_Icc.mpr ⟨le_rfl, hab⟩))
    (le_min' _ _ _ fun _ hx ↦ (mem_Icc.mp hx).1)

private lemma max'_Icc_eq {a b : ℕ} (hab : a ≤ b) :
    (Icc a b).max' ⟨a, mem_Icc.mpr ⟨le_rfl, hab⟩⟩ = b :=
  le_antisymm (max'_le _ _ _ fun _ hx ↦ (mem_Icc.mp hx).2)
    (le_max' _ b (mem_Icc.mpr ⟨hab, le_rfl⟩))

/-- A finite set `J : Finset ℕ` is a consecutive interval iff it is nonempty and equals
`Icc (J.min' h) (J.max' h)`. -/
theorem isConsecutiveInterval_iff_eq_Icc_min'_max' (J : Finset ℕ) :
    J.IsConsecutiveInterval ↔ ∃ h : J.Nonempty, J = Icc (J.min' h) (J.max' h) := by
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨⟨a, mem_Icc.mpr ⟨le_rfl, hab⟩⟩, ?_⟩
    rw [min'_Icc_eq hab, max'_Icc_eq hab]
  · rintro ⟨h, hJ⟩
    exact ⟨J.min' h, J.max' h, J.min'_le _ (J.max'_mem h), hJ⟩

/-- Constructive decidability of `Finset.IsConsecutiveInterval`. -/
instance instDecidablePredIsConsecutiveInterval : DecidablePred IsConsecutiveInterval := fun J ↦
  if h : J.Nonempty then
    decidable_of_iff (J = Icc (J.min' h) (J.max' h))
      ⟨fun hJ ↦ (isConsecutiveInterval_iff_eq_Icc_min'_max' J).mpr ⟨h, hJ⟩,
       fun hJ ↦ ((isConsecutiveInterval_iff_eq_Icc_min'_max' J).mp hJ).2⟩
  else
    isFalse fun hJ ↦ h hJ.nonempty

/-- `J` is a **maximal consecutive interval** (or run) in `I` if `J` is a consecutive interval
contained in `I` that is not properly contained in any consecutive interval inside `I`. -/
def IsMaximalConsecutiveInterval (I J : Finset ℕ) : Prop :=
  J.IsConsecutiveInterval ∧ J ⊆ I ∧
    ∀ K : Finset ℕ, K.IsConsecutiveInterval → K ⊆ I → J ⊆ K → K = J

/-- Definitional expansion of `Finset.IsMaximalConsecutiveInterval`. -/
theorem isMaximalConsecutiveInterval_def (I J : Finset ℕ) :
    I.IsMaximalConsecutiveInterval J =
      (J.IsConsecutiveInterval ∧ J ⊆ I ∧
        ∀ K : Finset ℕ, K.IsConsecutiveInterval → K ⊆ I → J ⊆ K → K = J) := rfl

/-- Logical characterization of `Finset.IsMaximalConsecutiveInterval`. -/
@[grind =] theorem isMaximalConsecutiveInterval_iff (I J : Finset ℕ) :
    I.IsMaximalConsecutiveInterval J ↔
      J.IsConsecutiveInterval ∧ J ⊆ I ∧
        ∀ K : Finset ℕ, K.IsConsecutiveInterval → K ⊆ I → J ⊆ K → K = J := Iff.rfl

/-- The empty finset is never a maximal consecutive interval. -/
@[simp] theorem not_isMaximalConsecutiveInterval_empty (I : Finset ℕ) :
    ¬ I.IsMaximalConsecutiveInterval ∅ :=
  fun h ↦ not_isConsecutiveInterval_empty h.1

/-- Endpoint characterization of maximal consecutive intervals: `J` is a maximal consecutive
interval in `I` iff `J = Icc a b ⊆ I` (`a ≤ b`) with `a = 0 ∨ a - 1 ∉ I` and `b + 1 ∉ I`. -/
theorem isMaximalConsecutiveInterval_iff_Icc (I J : Finset ℕ) :
    I.IsMaximalConsecutiveInterval J ↔
      ∃ a b : ℕ, a ≤ b ∧ J = Icc a b ∧ J ⊆ I ∧ (a = 0 ∨ a - 1 ∉ I) ∧ b + 1 ∉ I := by
  constructor
  · rintro ⟨⟨a, b, hab, rfl⟩, hsub, hmax⟩
    refine ⟨a, b, hab, rfl, hsub, ?_, ?_⟩
    · by_contra h
      push Not at h
      have hK : Icc (a - 1) b ⊆ I := by
        intro x hx
        rw [mem_Icc] at hx
        by_cases hxa : x = a - 1
        · exact hxa ▸ h.2
        · exact hsub (mem_Icc.mpr ⟨by omega, hx.2⟩)
      have heq : Icc (a - 1) b = Icc a b :=
        hmax _ (isConsecutiveInterval_Icc (by omega)) hK (Icc_subset_Icc_left (Nat.sub_le a 1))
      have hmem : a - 1 ∈ Icc a b := heq ▸ mem_Icc.mpr ⟨le_rfl, by omega⟩
      rw [mem_Icc] at hmem
      omega
    · intro hb
      have hK : Icc a (b + 1) ⊆ I := by
        intro x hx
        rw [mem_Icc] at hx
        by_cases hxb : x = b + 1
        · exact hxb ▸ hb
        · exact hsub (mem_Icc.mpr ⟨hx.1, by omega⟩)
      have heq : Icc a (b + 1) = Icc a b :=
        hmax _ (isConsecutiveInterval_Icc (by omega)) hK (Icc_subset_Icc_right (Nat.le_succ b))
      have hmem : b + 1 ∈ Icc a b := heq ▸ mem_Icc.mpr ⟨by omega, le_rfl⟩
      rw [mem_Icc] at hmem
      omega
  · rintro ⟨a, b, hab, rfl, hsub, ha, hb⟩
    refine ⟨isConsecutiveInterval_Icc hab, hsub, ?_⟩
    rintro K ⟨c, d, hcd, rfl⟩ hKI hJK
    have hca : c ≤ a := (mem_Icc.mp (hJK (mem_Icc.mpr ⟨le_rfl, hab⟩))).1
    have hbd : b ≤ d := (mem_Icc.mp (hJK (mem_Icc.mpr ⟨hab, le_rfl⟩))).2
    have hc : c = a := by
      by_contra hne
      have hlt : c < a := lt_of_le_of_ne hca hne
      have hpred : a - 1 ∈ I := hKI (mem_Icc.mpr ⟨by omega, by omega⟩)
      rcases ha with rfl | ha'
      · omega
      · exact ha' hpred
    have hd : d = b := by
      by_contra hne
      have hlt : b < d := lt_of_le_of_ne hbd (Ne.symm hne)
      exact hb (hKI (mem_Icc.mpr ⟨by omega, by omega⟩))
    rw [hc, hd]

/-- Minimum–maximum characterization of maximal consecutive intervals in `I`. -/
theorem isMaximalConsecutiveInterval_iff_min'_max' (I J : Finset ℕ) :
    I.IsMaximalConsecutiveInterval J ↔
      ∃ h : J.Nonempty,
        J = Icc (J.min' h) (J.max' h) ∧ J ⊆ I ∧
          (J.min' h = 0 ∨ J.min' h - 1 ∉ I) ∧ J.max' h + 1 ∉ I := by
  rw [isMaximalConsecutiveInterval_iff_Icc]
  constructor
  · rintro ⟨a, b, hab, rfl, hsub, ha, hb⟩
    refine ⟨⟨a, mem_Icc.mpr ⟨le_rfl, hab⟩⟩, ?_, hsub, ?_, ?_⟩
    · rw [min'_Icc_eq hab, max'_Icc_eq hab]
    · rwa [min'_Icc_eq hab]
    · rwa [max'_Icc_eq hab]
  · rintro ⟨h, hJ, hsub, ha, hb⟩
    exact ⟨J.min' h, J.max' h, J.min'_le _ (J.max'_mem h), hJ, hsub, ha, hb⟩

/-- Constructive decidability of `Finset.IsMaximalConsecutiveInterval`. -/
instance instDecidablePredIsMaximalConsecutiveInterval (I : Finset ℕ) :
    DecidablePred (IsMaximalConsecutiveInterval I) := fun J ↦
  if h : J.Nonempty then
    decidable_of_iff
      (J = Icc (J.min' h) (J.max' h) ∧ J ⊆ I ∧
        (J.min' h = 0 ∨ J.min' h - 1 ∉ I) ∧ J.max' h + 1 ∉ I)
      ⟨fun hJ ↦ (isMaximalConsecutiveInterval_iff_min'_max' I J).mpr ⟨h, hJ⟩,
       fun hJ ↦ ((isMaximalConsecutiveInterval_iff_min'_max' I J).mp hJ).2⟩
  else
    isFalse fun hJ ↦ h hJ.1.nonempty

/-- The number of maximal consecutive intervals (runs) contained in `I : Finset ℕ`. -/
def consecutiveIntervalCount (I : Finset ℕ) : ℕ :=
  (I.powerset.filter (IsMaximalConsecutiveInterval I)).card

/-- Definitional expansion of `Finset.consecutiveIntervalCount`. -/
theorem consecutiveIntervalCount_def (I : Finset ℕ) :
    I.consecutiveIntervalCount =
      (I.powerset.filter (IsMaximalConsecutiveInterval I)).card := rfl

/-! ### 2. Left-Endpoint Bijection, Run–Adjacency Identities, and Base Cases -/

/-- **Left-endpoint bijection**: the number of maximal consecutive intervals in `I` equals the
number of elements `j ∈ I` whose predecessor is not in `I` (or `j = 0`). -/
theorem consecutiveIntervalCount_eq_card_leftEndpoints (I : Finset ℕ) :
    I.consecutiveIntervalCount = (I.filter fun j ↦ j = 0 ∨ j - 1 ∉ I).card := by
  rw [consecutiveIntervalCount_def]
  refine Finset.card_bij (fun J hJ ↦ J.min' (mem_filter.mp hJ).2.1.nonempty) ?_ ?_ ?_
  · intro J hJ
    obtain ⟨hJ', _, hsub, ha, _⟩ := (isMaximalConsecutiveInterval_iff_min'_max' I J).mp
      (mem_filter.mp hJ).2
    exact mem_filter.mpr ⟨hsub (J.min'_mem hJ'), ha⟩
  · intro J₁ hJ₁ J₂ hJ₂ hmin
    obtain ⟨h₁, hJ₁_eq, hsub₁, _, hb₁⟩ := (isMaximalConsecutiveInterval_iff_min'_max' I J₁).mp
      (mem_filter.mp hJ₁).2
    obtain ⟨h₂, hJ₂_eq, hsub₂, _, hb₂⟩ := (isMaximalConsecutiveInterval_iff_min'_max' I J₂).mp
      (mem_filter.mp hJ₂).2
    have hmax : J₁.max' h₁ = J₂.max' h₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : J₁.min' h₁ ≤ J₁.max' h₁ := J₁.min'_le _ (J₁.max'_mem h₁)
        have hmem : J₁.max' h₁ + 1 ∈ J₂ := by
          rw [hJ₂_eq, mem_Icc, ← hmin]
          omega
        exact hb₁ (hsub₂ hmem)
      · have hle : J₂.min' h₂ ≤ J₂.max' h₂ := J₂.min'_le _ (J₂.max'_mem h₂)
        have hmem : J₂.max' h₂ + 1 ∈ J₁ := by
          rw [hJ₁_eq, mem_Icc, hmin]
          omega
        exact hb₂ (hsub₁ hmem)
    rw [hJ₁_eq, hJ₂_eq, hmin, hmax]
  · intro a ha
    obtain ⟨haI, ha_left⟩ := mem_filter.mp ha
    let M : ℕ := I.max' ⟨a, haI⟩ + 1
    let S : Finset ℕ := (Icc a M).filter (· ∉ I)
    have hM_not_mem : M ∉ I := fun hM ↦ by
      have := I.le_max' M hM
      omega
    have haM : a ≤ M := le_trans (I.le_max' a haI) (Nat.le_succ _)
    have hS : S.Nonempty := ⟨M, mem_filter.mpr ⟨mem_Icc.mpr ⟨haM, le_rfl⟩, hM_not_mem⟩⟩
    let c : ℕ := S.min' hS
    have hc_mem : c ∈ S := S.min'_mem hS
    have hac : a ≤ c := (mem_Icc.mp (mem_filter.mp hc_mem).1).1
    have hcM : c ≤ M := (mem_Icc.mp (mem_filter.mp hc_mem).1).2
    have hc_not_mem : c ∉ I := (mem_filter.mp hc_mem).2
    have ha_lt_c : a < c := lt_of_le_of_ne hac fun h ↦ hc_not_mem (h ▸ haI)
    let b : ℕ := c - 1
    have hab : a ≤ b := by omega
    have hsub : Icc a b ⊆ I := by
      intro x hx
      rw [mem_Icc] at hx
      by_contra hxI
      have hxS : x ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hx.1, by omega⟩, hxI⟩
      have hcx : c ≤ x := S.min'_le x hxS
      omega
    have hb_succ : b + 1 ∉ I := by
      have : b + 1 = c := by omega
      rwa [this]
    have hmax : I.IsMaximalConsecutiveInterval (Icc a b) :=
      (isMaximalConsecutiveInterval_iff_Icc I (Icc a b)).mpr
        ⟨a, b, hab, rfl, hsub, ha_left, hb_succ⟩
    refine ⟨Icc a b, mem_filter.mpr ⟨mem_powerset.mpr hsub, hmax⟩, ?_⟩
    exact min'_Icc_eq hab

/-- The successor map `j ↦ j + 1` establishes a bijection between `{j ∈ I | j + 1 ∈ I}` and
`{j ∈ I | 0 < j ∧ j - 1 ∈ I}`. -/
theorem card_filter_succ_mem_eq_card_filter_pred_mem (I : Finset ℕ) :
    (I.filter fun j ↦ j + 1 ∈ I).card = (I.filter fun j ↦ 0 < j ∧ j - 1 ∈ I).card := by
  refine Finset.card_bij (fun j _ ↦ j + 1) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hjI, hj1⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj1, Nat.succ_pos j, by simpa using hjI⟩
  · intro j₁ _ j₂ _ h
    omega
  · intro k hk
    obtain ⟨hkI, hkpos, hkpred⟩ := mem_filter.mp hk
    refine ⟨k - 1, mem_filter.mpr ⟨hkpred, ?_⟩, by omega⟩
    have : k - 1 + 1 = k := by omega
    rwa [this]

/-- **Run–predecessor identity**: every element of `I` is either a left endpoint of a maximal run
or has its predecessor in `I`. -/
theorem card_eq_consecutiveIntervalCount_add_adjacentPred (I : Finset ℕ) :
    I.card = I.consecutiveIntervalCount + (I.filter fun j ↦ 0 < j ∧ j - 1 ∈ I).card := by
  rw [consecutiveIntervalCount_eq_card_leftEndpoints]
  have hpred : (I.filter fun j ↦ 0 < j ∧ j - 1 ∈ I) =
      I.filter fun j ↦ ¬ (j = 0 ∨ j - 1 ∉ I) := by
    ext j
    simp only [mem_filter]
    constructor <;> rintro ⟨hj, h⟩ <;> refine ⟨hj, ?_⟩
    · push Not; exact ⟨by omega, h.2⟩
    · push Not at h; exact ⟨by omega, h.2⟩
  rw [hpred, card_filter_add_card_filter_not]

/-- **Run–adjacency identity**: `|I| = r(I) + |{j ∈ I | j + 1 ∈ I}|`. -/
theorem card_eq_consecutiveIntervalCount_add_adjacentPairs (I : Finset ℕ) :
    I.card = I.consecutiveIntervalCount + (I.filter fun j ↦ j + 1 ∈ I).card := by
  rw [card_filter_succ_mem_eq_card_filter_pred_mem,
    card_eq_consecutiveIntervalCount_add_adjacentPred]

/-- The empty finset has `0` maximal consecutive intervals. -/
@[simp] theorem consecutiveIntervalCount_empty :
    (∅ : Finset ℕ).consecutiveIntervalCount = 0 := by
  simp [consecutiveIntervalCount_eq_card_leftEndpoints]

/-- Every singleton `{a}` has `1` maximal consecutive interval. -/
@[simp] theorem consecutiveIntervalCount_singleton (a : ℕ) :
    ({a} : Finset ℕ).consecutiveIntervalCount = 1 := by
  rw [consecutiveIntervalCount_eq_card_leftEndpoints]
  have h : (({a} : Finset ℕ).filter fun j ↦ j = 0 ∨ j - 1 ∉ ({a} : Finset ℕ)) = {a} := by
    ext x
    simp only [mem_filter, mem_singleton]
    constructor
    · exact fun hx ↦ hx.1
    · rintro rfl
      refine ⟨rfl, ?_⟩
      omega
  rw [h, card_singleton]

/-- Every nonempty closed interval `Icc a b` (`a ≤ b`) has `1` maximal consecutive interval. -/
@[simp] theorem consecutiveIntervalCount_Icc {a b : ℕ} (hab : a ≤ b) :
    (Icc a b).consecutiveIntervalCount = 1 := by
  rw [consecutiveIntervalCount_eq_card_leftEndpoints]
  have h : ((Icc a b).filter fun j ↦ j = 0 ∨ j - 1 ∉ Icc a b) = {a} := by
    ext x
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨hax, hxb⟩, h0 | hpred⟩
      · omega
      · by_contra hne
        exact hpred ⟨by omega, by omega⟩
    · rintro rfl
      refine ⟨⟨le_rfl, hab⟩, ?_⟩
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr fun h ↦ by omega
  rw [h, card_singleton]

/-- Every nonempty finite set `I : Finset ℕ` has at least `1` maximal consecutive interval. -/
theorem one_le_consecutiveIntervalCount {I : Finset ℕ} (hI : I.Nonempty) :
    1 ≤ I.consecutiveIntervalCount := by
  rw [consecutiveIntervalCount_eq_card_leftEndpoints]
  refine Finset.card_pos.mpr ⟨I.min' hI, mem_filter.mpr ⟨I.min'_mem hI, ?_⟩⟩
  by_cases h0 : I.min' hI = 0
  · exact Or.inl h0
  · exact Or.inr fun hmem ↦ by
      have := I.min'_le _ hmem
      omega

/-- **Single-run rigidity**: `I` has exactly one maximal consecutive interval iff `I` is itself a
consecutive interval. -/
theorem consecutiveIntervalCount_eq_one_iff (I : Finset ℕ) :
    I.consecutiveIntervalCount = 1 ↔ I.IsConsecutiveInterval := by
  constructor
  · intro h1
    rw [consecutiveIntervalCount_eq_card_leftEndpoints] at h1
    let L : Finset ℕ := I.filter fun j ↦ j = 0 ∨ j - 1 ∉ I
    have hL_card : L.card = 1 := h1
    have hL_ne : L.Nonempty := card_pos.mp (by omega)
    have hI_ne : I.Nonempty := hL_ne.mono (filter_subset _ _)
    let a : ℕ := I.min' hI_ne
    let b : ℕ := I.max' hI_ne
    have haL : a ∈ L := mem_filter.mpr ⟨I.min'_mem hI_ne, by
      by_cases h0 : a = 0
      · exact Or.inl h0
      · exact Or.inr fun hmem ↦ by
          have := I.min'_le _ hmem
          omega⟩
    have hL_eq : L = {a} := (card_eq_one.mp hL_card).elim fun x hx ↦ by
      have hxa : a = x := mem_singleton.mp (hx ▸ haL)
      rw [hx, hxa]
    refine ⟨a, b, I.min'_le _ (I.max'_mem hI_ne), ?_⟩
    ext x
    constructor
    · intro hx
      exact mem_Icc.mpr ⟨I.min'_le x hx, I.le_max' x hx⟩
    · intro hx
      by_contra hxI
      let S : Finset ℕ := (Icc a b).filter (· ∉ I)
      have hS : S.Nonempty := ⟨x, mem_filter.mpr ⟨hx, hxI⟩⟩
      let y : ℕ := S.max' hS
      have hy_mem : y ∈ S := S.max'_mem hS
      have hy_Icc : y ∈ Icc a b := (mem_filter.mp hy_mem).1
      have hy_not_I : y ∉ I := (mem_filter.mp hy_mem).2
      have hy_lt_b : y < b := lt_of_le_of_ne (mem_Icc.mp hy_Icc).2 fun h ↦
        hy_not_I (h ▸ I.max'_mem hI_ne)
      have hy1_I : y + 1 ∈ I := by
        by_contra hy1_not_I
        have hy1_S : y + 1 ∈ S := mem_filter.mpr
          ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp hy_Icc).1; omega, by omega⟩, hy1_not_I⟩
        have := S.le_max' (y + 1) hy1_S
        omega
      have hy1_L : y + 1 ∈ L := mem_filter.mpr ⟨hy1_I, Or.inr (by simpa using hy_not_I)⟩
      rw [hL_eq, mem_singleton] at hy1_L
      have := (mem_Icc.mp hy_Icc).1
      omega
  · rintro ⟨a, b, hab, rfl⟩
    exact consecutiveIntervalCount_Icc hab

/-! ### 3. Consecutive-Intersection Union Identity for Indexed Set Families -/

section IndexedFamily

variable {α : Type*} [DecidableEq α]

/-- For a family `A : ℕ → Finset α` and `m : ℕ`, the finite set of indices `j ≤ m` with `x ∈ A j`.
-/
def familyIndexSet (A : ℕ → Finset α) (m : ℕ) (x : α) : Finset ℕ :=
  (range (m + 1)).filter fun j ↦ x ∈ A j

/-- Definitional expansion of `Finset.familyIndexSet`. -/
theorem familyIndexSet_def (A : ℕ → Finset α) (m : ℕ) (x : α) :
    familyIndexSet A m x = (range (m + 1)).filter fun j ↦ x ∈ A j := rfl

/-- Membership characterization for `Finset.familyIndexSet`. -/
@[simp, grind =] theorem mem_familyIndexSet {A : ℕ → Finset α} {m j : ℕ} {x : α} :
    j ∈ familyIndexSet A m x ↔ j ≤ m ∧ x ∈ A j := by
  simp [familyIndexSet_def, Nat.lt_succ_iff]

/-- `familyIndexSet A m x` is nonempty iff `x` belongs to the union `⋃_{j ≤ m} A j`. -/
theorem familyIndexSet_nonempty_iff {A : ℕ → Finset α} {m : ℕ} {x : α} :
    (familyIndexSet A m x).Nonempty ↔ x ∈ (range (m + 1)).biUnion A := by
  simp only [Finset.Nonempty, mem_familyIndexSet, mem_biUnion, mem_range, Nat.lt_succ_iff]

/-- If `x ∈ (range (m + 1)).biUnion A`, then `familyIndexSet A m x` is nonempty. -/
theorem familyIndexSet_nonempty_of_mem_biUnion {A : ℕ → Finset α} {m : ℕ} {x : α}
    (hx : x ∈ (range (m + 1)).biUnion A) : (familyIndexSet A m x).Nonempty :=
  familyIndexSet_nonempty_iff.mpr hx

private lemma sum_card_filter_mem_eq_sum_card {ι : Type*} (s : Finset ι) (F : ι → Finset α)
    (U : Finset α) (hU : ∀ i ∈ s, F i ⊆ U) :
    ∑ x ∈ U, (s.filter fun i ↦ x ∈ F i).card = ∑ i ∈ s, (F i).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← card_filter]
  congr 1
  ext x
  simp only [mem_filter, and_iff_right_iff_imp]
  exact fun hx ↦ hU i hi hx

private lemma familyIndexSet_filter_pred_eq (A : ℕ → Finset α) (m : ℕ) (x : α) :
    ((familyIndexSet A m x).filter fun j ↦ 0 < j ∧ j - 1 ∈ familyIndexSet A m x) =
      (Icc 1 m).filter fun j ↦ x ∈ A (j - 1) ∩ A j := by
  ext j
  simp only [mem_filter, mem_familyIndexSet, mem_Icc, mem_inter]
  constructor
  · rintro ⟨⟨hjm, hxAj⟩, hjpos, ⟨_, hxApred⟩⟩
    exact ⟨⟨by omega, hjm⟩, hxApred, hxAj⟩
  · rintro ⟨⟨hj1, hjm⟩, hxApred, hxAj⟩
    exact ⟨⟨hjm, hxAj⟩, by omega, ⟨by omega, hxApred⟩⟩

/-- **Exact additive consecutive-intersection union identity (`ℕ`, unclamped)**:
`∑_{j ≤ m} |A j| = |⋃_{j ≤ m} A j| + ∑_{1 ≤ j ≤ m} |A (j - 1) ∩ A j| + ∑_{x ∈ U} (r(I_x) - 1)`.
-/
theorem sum_card_eq_card_biUnion_add_sum_inter_add_sum_consecutiveIntervalCount_sub_one
    (A : ℕ → Finset α) (m : ℕ) :
    ∑ j ∈ range (m + 1), (A j).card =
      ((range (m + 1)).biUnion A).card +
      ∑ j ∈ Icc 1 m, (A (j - 1) ∩ A j).card +
      ∑ x ∈ (range (m + 1)).biUnion A,
        ((familyIndexSet A m x).consecutiveIntervalCount - 1) := by
  set U : Finset α := (range (m + 1)).biUnion A
  have hsum_A : ∑ x ∈ U, (familyIndexSet A m x).card = ∑ j ∈ range (m + 1), (A j).card := by
    simpa only [familyIndexSet_def] using
      sum_card_filter_mem_eq_sum_card (range (m + 1)) A U (fun j hj ↦ subset_biUnion_of_mem A hj)
  have hsum_inter :
      ∑ x ∈ U, ((Icc 1 m).filter fun j ↦ x ∈ A (j - 1) ∩ A j).card =
        ∑ j ∈ Icc 1 m, (A (j - 1) ∩ A j).card := by
    refine sum_card_filter_mem_eq_sum_card (Icc 1 m) (fun j ↦ A (j - 1) ∩ A j) U fun j hj ↦ ?_
    have hj_range : j ∈ range (m + 1) := mem_range.mpr (by have := (mem_Icc.mp hj).2; omega)
    exact Subset.trans inter_subset_right (subset_biUnion_of_mem A hj_range)
  have hpointwise : ∀ x ∈ U,
      (familyIndexSet A m x).card =
        1 + ((Icc 1 m).filter fun j ↦ x ∈ A (j - 1) ∩ A j).card +
          ((familyIndexSet A m x).consecutiveIntervalCount - 1) := by
    intro x hx
    have h1 : 1 ≤ (familyIndexSet A m x).consecutiveIntervalCount :=
      one_le_consecutiveIntervalCount (familyIndexSet_nonempty_of_mem_biUnion hx)
    have hcard := card_eq_consecutiveIntervalCount_add_adjacentPred (familyIndexSet A m x)
    rw [familyIndexSet_filter_pred_eq] at hcard
    omega
  rw [← hsum_A, sum_congr rfl hpointwise, sum_add_distrib, sum_add_distrib, sum_const,
    nsmul_eq_mul, mul_one, Nat.cast_id, hsum_inter]

/-- **Exact consecutive-intersection union identity in `ℤ`**:
`∑ |A j| - |⋃ A j| - ∑ |A (j - 1) ∩ A j| = ∑_{x ∈ U} (r(I_x) - 1)`. -/
theorem sum_card_sub_biUnion_sub_inter_eq_sum_consecutiveIntervalCount_int
    (A : ℕ → Finset α) (m : ℕ) :
    (∑ j ∈ range (m + 1), ((A j).card : ℤ)) -
      (((range (m + 1)).biUnion A).card : ℤ) -
      (∑ j ∈ Icc 1 m, ((A (j - 1) ∩ A j).card : ℤ)) =
    ∑ x ∈ (range (m + 1)).biUnion A,
      (((familyIndexSet A m x).consecutiveIntervalCount : ℤ) - 1) := by
  have hnat :=
    sum_card_eq_card_biUnion_add_sum_inter_add_sum_consecutiveIntervalCount_sub_one A m
  have hint :
      (∑ j ∈ range (m + 1), ((A j).card : ℤ)) =
        (((range (m + 1)).biUnion A).card : ℤ) +
        (∑ j ∈ Icc 1 m, ((A (j - 1) ∩ A j).card : ℤ)) +
        ∑ x ∈ (range (m + 1)).biUnion A,
          (((familyIndexSet A m x).consecutiveIntervalCount - 1 : ℕ) : ℤ) := by
    exact_mod_cast hnat
  have hcast :
      ∑ x ∈ (range (m + 1)).biUnion A,
          (((familyIndexSet A m x).consecutiveIntervalCount - 1 : ℕ) : ℤ) =
        ∑ x ∈ (range (m + 1)).biUnion A,
          (((familyIndexSet A m x).consecutiveIntervalCount : ℤ) - 1) := by
    refine sum_congr rfl fun x hx ↦ ?_
    have h1 : 1 ≤ (familyIndexSet A m x).consecutiveIntervalCount :=
      one_le_consecutiveIntervalCount (familyIndexSet_nonempty_of_mem_biUnion hx)
    rw [Nat.cast_sub h1, Nat.cast_one]
  linarith

/-- **Exact consecutive-intersection union identity in `ℕ`** (unclamped since
`|⋃ A j| + ∑ |A (j - 1) ∩ A j| ≤ ∑ |A j|`). -/
theorem sum_card_sub_biUnion_sub_inter_eq_sum_consecutiveIntervalCount_nat
    (A : ℕ → Finset α) (m : ℕ) :
    (∑ j ∈ range (m + 1), (A j).card) - ((range (m + 1)).biUnion A).card -
      ∑ j ∈ Icc 1 m, (A (j - 1) ∩ A j).card =
    ∑ x ∈ (range (m + 1)).biUnion A,
      ((familyIndexSet A m x).consecutiveIntervalCount - 1) := by
  have h := sum_card_eq_card_biUnion_add_sum_inter_add_sum_consecutiveIntervalCount_sub_one A m
  omega

/-- **Consecutive-intersection union inequality**:
`|⋃_{j ≤ m} A j| + ∑_{1 ≤ j ≤ m} |A (j - 1) ∩ A j| ≤ ∑_{j ≤ m} |A j|`. -/
theorem card_biUnion_add_sum_inter_le_sum_card (A : ℕ → Finset α) (m : ℕ) :
    ((range (m + 1)).biUnion A).card + ∑ j ∈ Icc 1 m, (A (j - 1) ∩ A j).card ≤
      ∑ j ∈ range (m + 1), (A j).card := by
  have h := sum_card_eq_card_biUnion_add_sum_inter_add_sum_consecutiveIntervalCount_sub_one A m
  omega

/-- **Consecutive-ones equality characterization**: the consecutive-intersection union bound is
tight iff every element of `⋃_{j ≤ m} A j` appears on a single consecutive interval of indices. -/
theorem card_biUnion_add_sum_inter_eq_sum_card_iff (A : ℕ → Finset α) (m : ℕ) :
    ((range (m + 1)).biUnion A).card + ∑ j ∈ Icc 1 m, (A (j - 1) ∩ A j).card =
        ∑ j ∈ range (m + 1), (A j).card ↔
      ∀ x ∈ (range (m + 1)).biUnion A, (familyIndexSet A m x).IsConsecutiveInterval := by
  have h := sum_card_eq_card_biUnion_add_sum_inter_add_sum_consecutiveIntervalCount_sub_one A m
  have hzero :
      ((range (m + 1)).biUnion A).card + ∑ j ∈ Icc 1 m, (A (j - 1) ∩ A j).card =
          ∑ j ∈ range (m + 1), (A j).card ↔
        ∑ x ∈ (range (m + 1)).biUnion A,
          ((familyIndexSet A m x).consecutiveIntervalCount - 1) = 0 := by
    omega
  rw [hzero, sum_eq_zero_iff]
  refine forall₂_congr fun x hx ↦ ?_
  have h1 : 1 ≤ (familyIndexSet A m x).consecutiveIntervalCount :=
    one_le_consecutiveIntervalCount (familyIndexSet_nonempty_of_mem_biUnion hx)
  rw [← consecutiveIntervalCount_eq_one_iff]
  omega

/-! ### 4. `Fin (m + 1)`-Indexed Convenience Formulations -/

/-- For a finite-index family `B : Fin (m + 1) → Finset α`, the finite set of natural-number
indices `j ≤ m` with `x ∈ B ⟨j, _⟩`. -/
def familyIndexSetFin {m : ℕ} (B : Fin (m + 1) → Finset α) (x : α) : Finset ℕ :=
  (univ.filter fun j : Fin (m + 1) ↦ x ∈ B j).image Fin.val

/-- Definitional expansion of `Finset.familyIndexSetFin`. -/
theorem familyIndexSetFin_def {m : ℕ} (B : Fin (m + 1) → Finset α) (x : α) :
    familyIndexSetFin B x = (univ.filter fun j : Fin (m + 1) ↦ x ∈ B j).image Fin.val := rfl

/-- Membership characterization for `Finset.familyIndexSetFin`. -/
@[simp, grind =] theorem mem_familyIndexSetFin {m : ℕ} {B : Fin (m + 1) → Finset α}
    {j : ℕ} {x : α} :
    j ∈ familyIndexSetFin B x ↔ ∃ hj : j < m + 1, x ∈ B ⟨j, hj⟩ := by
  simp only [familyIndexSetFin_def, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, hi⟩
  · rintro ⟨hj, hx⟩
    exact ⟨⟨j, hj⟩, hx, rfl⟩

/-- `familyIndexSetFin B x` is nonempty iff `x ∈ univ.biUnion B`. -/
theorem familyIndexSetFin_nonempty_iff {m : ℕ} {B : Fin (m + 1) → Finset α} {x : α} :
    (familyIndexSetFin B x).Nonempty ↔ x ∈ univ.biUnion B := by
  simp only [Finset.Nonempty, mem_familyIndexSetFin, mem_biUnion, mem_univ, true_and]
  exact ⟨fun ⟨_, hj, hx⟩ ↦ ⟨⟨_, hj⟩, hx⟩, fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩⟩

end IndexedFamily

section ExtendFinFamily

variable {α : Type*}

private def extendFinFamily {m : ℕ} (B : Fin (m + 1) → Finset α) (j : ℕ) : Finset α :=
  if h : j < m + 1 then B ⟨j, h⟩ else ∅

private lemma sum_card_extendFinFamily {m : ℕ} (B : Fin (m + 1) → Finset α) :
    ∑ j ∈ range (m + 1), (extendFinFamily B j).card = ∑ j : Fin (m + 1), (B j).card := by
  symm
  refine Finset.sum_bij (fun (j : Fin (m + 1)) _ ↦ j.val) ?_ ?_ ?_ ?_
  · intro j _
    exact mem_range.mpr j.isLt
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro j hj
    exact ⟨⟨j, mem_range.mp hj⟩, mem_univ _, rfl⟩
  · intro j _
    simp [extendFinFamily]

end ExtendFinFamily

section IndexedFamilyFin

variable {α : Type*} [DecidableEq α]

private lemma familyIndexSet_extendFinFamily {m : ℕ} (B : Fin (m + 1) → Finset α) (x : α) :
    familyIndexSet (extendFinFamily B) m x = familyIndexSetFin B x := by
  ext j
  simp only [mem_familyIndexSet, mem_familyIndexSetFin, extendFinFamily]
  constructor
  · rintro ⟨hjm, hx⟩
    have hj : j < m + 1 := Nat.lt_succ_of_le hjm
    rw [dite_eq_left hj] at hx
    exact ⟨hj, hx⟩
  · rintro ⟨hj, hx⟩
    refine ⟨Nat.lt_succ_iff.mp hj, ?_⟩
    rwa [dite_eq_left hj]

private lemma biUnion_extendFinFamily {m : ℕ} (B : Fin (m + 1) → Finset α) :
    (range (m + 1)).biUnion (extendFinFamily B) = univ.biUnion B := by
  ext x
  simp only [mem_biUnion, mem_range, mem_univ, true_and, extendFinFamily]
  constructor
  · rintro ⟨j, hj, hx⟩
    rw [dite_eq_left hj] at hx
    exact ⟨⟨j, hj⟩, hx⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.val, i.isLt, by rwa [dite_eq_left i.isLt]⟩

private lemma sum_inter_extendFinFamily {m : ℕ} (B : Fin (m + 1) → Finset α) :
    ∑ j ∈ Icc 1 m, (extendFinFamily B (j - 1) ∩ extendFinFamily B j).card =
      ∑ j : Fin m, (B j.castSucc ∩ B j.succ).card := by
  symm
  refine Finset.sum_bij (fun (j : Fin m) _ ↦ j.val + 1) ?_ ?_ ?_ ?_
  · intro j _
    exact mem_Icc.mpr ⟨Nat.succ_pos _, j.isLt⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by omega)
  · intro j hj
    have hj1 := (mem_Icc.mp hj).1
    have hjm := (mem_Icc.mp hj).2
    exact ⟨⟨j - 1, by omega⟩, mem_univ _, by dsimp; omega⟩
  · intro j _
    have h1 : j.val < m + 1 := Nat.lt_succ_of_lt j.isLt
    have h2 : j.val + 1 < m + 1 := Nat.succ_lt_succ j.isLt
    simp only [extendFinFamily, Nat.add_sub_cancel, dite_eq_left h1, dite_eq_left h2]
    rfl

/-- **Exact additive consecutive-intersection union identity for `Fin (m + 1)`-indexed families**.
-/
theorem sum_card_eq_card_biUnion_add_sum_inter_add_sum_consecutiveIntervalCount_fin
    {m : ℕ} (B : Fin (m + 1) → Finset α) :
    ∑ j : Fin (m + 1), (B j).card =
      (univ.biUnion B).card +
      ∑ j : Fin m, (B j.castSucc ∩ B j.succ).card +
      ∑ x ∈ univ.biUnion B, ((familyIndexSetFin B x).consecutiveIntervalCount - 1) := by
  have h := sum_card_eq_card_biUnion_add_sum_inter_add_sum_consecutiveIntervalCount_sub_one
    (extendFinFamily B) m
  rw [sum_card_extendFinFamily, biUnion_extendFinFamily, sum_inter_extendFinFamily] at h
  simpa only [familyIndexSet_extendFinFamily] using h

/-- **Exact `ℤ` consecutive-intersection union identity for `Fin (m + 1)`-indexed families**. -/
theorem sum_card_sub_biUnion_sub_inter_eq_sum_consecutiveIntervalCount_fin_int
    {m : ℕ} (B : Fin (m + 1) → Finset α) :
    (∑ j : Fin (m + 1), ((B j).card : ℤ)) - ((univ.biUnion B).card : ℤ) -
      (∑ j : Fin m, ((B j.castSucc ∩ B j.succ).card : ℤ)) =
    ∑ x ∈ univ.biUnion B, (((familyIndexSetFin B x).consecutiveIntervalCount : ℤ) - 1) := by
  have h := sum_card_sub_biUnion_sub_inter_eq_sum_consecutiveIntervalCount_int
    (extendFinFamily B) m
  have hsum :
      (∑ j ∈ range (m + 1), ((extendFinFamily B j).card : ℤ)) =
        ∑ j : Fin (m + 1), ((B j).card : ℤ) := by
    exact_mod_cast sum_card_extendFinFamily B
  have hinter :
      (∑ j ∈ Icc 1 m, ((extendFinFamily B (j - 1) ∩ extendFinFamily B j).card : ℤ)) =
        ∑ j : Fin m, ((B j.castSucc ∩ B j.succ).card : ℤ) := by
    exact_mod_cast sum_inter_extendFinFamily B
  rw [hsum, hinter, biUnion_extendFinFamily] at h
  simpa only [familyIndexSet_extendFinFamily] using h

/-- **Consecutive-intersection union inequality for `Fin (m + 1)`-indexed families**:
`|⋃ j, B j| + ∑ j : Fin m, |B j.castSucc ∩ B j.succ| ≤ ∑ j : Fin (m + 1), |B j|`. -/
theorem card_biUnion_add_sum_inter_le_sum_card_fin {m : ℕ} (B : Fin (m + 1) → Finset α) :
    (univ.biUnion B).card + ∑ j : Fin m, (B j.castSucc ∩ B j.succ).card ≤
      ∑ j : Fin (m + 1), (B j).card := by
  have h := sum_card_eq_card_biUnion_add_sum_inter_add_sum_consecutiveIntervalCount_fin B
  omega

/-- **Consecutive-ones equality characterization for `Fin (m + 1)`-indexed families**. -/
theorem card_biUnion_add_sum_inter_eq_sum_card_fin_iff {m : ℕ} (B : Fin (m + 1) → Finset α) :
    (univ.biUnion B).card + ∑ j : Fin m, (B j.castSucc ∩ B j.succ).card =
        ∑ j : Fin (m + 1), (B j).card ↔
      ∀ x ∈ univ.biUnion B, (familyIndexSetFin B x).IsConsecutiveInterval := by
  have h := card_biUnion_add_sum_inter_eq_sum_card_iff (extendFinFamily B) m
  rw [biUnion_extendFinFamily, sum_inter_extendFinFamily, sum_card_extendFinFamily] at h
  simpa only [familyIndexSet_extendFinFamily] using h

end IndexedFamilyFin

/-! ### 5. Non-Vacuity and Strict-Inequality Witnesses -/

/-- Positive witness: `Icc 1 3` is a consecutive interval. -/
theorem isConsecutiveInterval_Icc_one_three : (Icc 1 3).IsConsecutiveInterval :=
  isConsecutiveInterval_Icc (by omega)

/-- Negative witness: `{1, 3}` is not a consecutive interval. -/
theorem not_isConsecutiveInterval_pair_one_three :
    ¬ ({1, 3} : Finset ℕ).IsConsecutiveInterval := fun h ↦ by
  have h2 : (2 : ℕ) ∈ ({1, 3} : Finset ℕ) :=
    h.mem_of_le_of_le (a := 1) (b := 3) (by simp) (by simp) (by omega) (by omega)
  simp at h2

/-- Positive maximal-run witness: `{0, 1}` is a maximal consecutive interval in `{0, 1, 3, 4, 5}`.
-/
theorem isMaximalConsecutiveInterval_witness_left :
    ({0, 1, 3, 4, 5} : Finset ℕ).IsMaximalConsecutiveInterval {0, 1} := by
  decide

/-- Positive maximal-run witness: `{3, 4, 5}` is a maximal consecutive interval in
`{0, 1, 3, 4, 5}`. -/
theorem isMaximalConsecutiveInterval_witness_right :
    ({0, 1, 3, 4, 5} : Finset ℕ).IsMaximalConsecutiveInterval {3, 4, 5} := by
  decide

/-- Negative maximal-run witness: `{3, 4}` is not maximal in `{0, 1, 3, 4, 5}`. -/
theorem not_isMaximalConsecutiveInterval_witness :
    ¬ ({0, 1, 3, 4, 5} : Finset ℕ).IsMaximalConsecutiveInterval {3, 4} := by
  decide

/-- Concrete run-count evaluation: `{0, 1, 3, 4, 5}` has exactly `2` maximal consecutive intervals.
-/
theorem consecutiveIntervalCount_witness_two :
    ({0, 1, 3, 4, 5} : Finset ℕ).consecutiveIntervalCount = 2 := by
  rw [consecutiveIntervalCount_eq_card_leftEndpoints]
  decide

/-- Concrete strict-inequality witness on the nontrivial carrier `Fin 2`: the `3`-set family
`B 0 = {0, 1}`, `B 1 = {1}`, `B 2 = {0, 1}` has
`(familyIndexSetFin B 0).consecutiveIntervalCount = 2` and satisfies
`|⋃ j, B j| + ∑ j, |B j.castSucc ∩ B j.succ| = 4 < 5 = ∑ j, |B j|`. -/
theorem exists_strict_card_biUnion_add_sum_inter_lt_sum_card_fin :
    ∃ B : Fin 3 → Finset (Fin 2),
      (familyIndexSetFin B 0).consecutiveIntervalCount = 2 ∧
      (univ.biUnion B).card + ∑ j : Fin 2, (B j.castSucc ∩ B j.succ).card <
        ∑ j : Fin 3, (B j).card := by
  let B : Fin 3 → Finset (Fin 2) := fun
    | 0 => {0, 1}
    | 1 => {1}
    | 2 => {0, 1}
  refine ⟨B, ?_, ?_⟩
  · have hidx : familyIndexSetFin B 0 = {0, 2} := by decide
    rw [hidx, consecutiveIntervalCount_eq_card_leftEndpoints]
    decide
  · decide

end Finset
