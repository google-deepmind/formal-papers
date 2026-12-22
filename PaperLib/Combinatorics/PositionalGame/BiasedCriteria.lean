module

public import PaperLib.Combinatorics.PositionalGame.BiasedMakerBreaker
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Potential and Pair-Degree Winning Criteria for Biased Maker–Breaker Games

Classical sufficient criteria for biased Maker–Breaker positional games played on a finite board
`B ⊆ X` with winning family $\mathcal{F} \subseteq \mathcal{P}(X)$:

- **Biased Erdős–Selfridge criterion**: if $\mathcal{F}$ is contained in the upper closure of a
  finite family $\mathcal{G}$ satisfying
  $\sum_{T \in \mathcal{G}} (q + 1)^{-|T|} < (q + 1)^{-1}$, then Breaker wins the `(1, q)`-game.
- **Beck's pair-degree Maker-win criterion** (Beck 1982, Theorem 2): if a `k`-uniform family
  $\mathcal{G} \subseteq \mathcal{P}(B)$ (`k ≥ 2`) with maximum pair-degree at most `d₂` satisfies
  `|\mathcal{G}| (q + 1)^3 > d₂ |B| q^2 (q + 1)^k`, then Maker wins the `(1, q)`-game on any
  winning family containing the upper closure of $\mathcal{G}$.
- **KRSS pair-degree Breaker-win criterion**: if every $T \in \mathcal{G}$ satisfies
  `T ⊆ B` and `|T| ≥ 3`, $\mathcal{G}$ has maximum pair-degree at most `d₂`, and
  `d₂ * ((|B| - 1) / (q + 1)) ≤ q` (in particular whenever `d₂ * |B| < (q + 1)^2` or
  `d₂ * |B| ≤ q^2`), then Breaker wins the `(1, q)`-game by blocking every immediate threat on
  each round.

## Main declarations

- `Combinatorics.breakerWinsBiased_of_sum_lt`
- `Combinatorics.makerWinsBiased_of_pairDegree`
- `Combinatorics.breakerWinsBiased_of_pairDegree`
- `Combinatorics.breakerWinsBiased_of_pairDegree_mul_lt_sq_succ`
- `Combinatorics.breakerWinsBiased_of_pairDegree_mul_succ`
- `Combinatorics.breakerWinsBiased_of_pairDegree_sq`
- `Combinatorics.exists_erdosSelfridge_fin_four_witness`
- `Combinatorics.exists_pairDegree_fin_three_witness`

## References

* Albert Cao, Felix Christian Clemen, Sean English, Xiaojian Li, Tatum Schmidt, et al., *Chasing
  the Threshold Bias of the 3-AP Game*, arXiv:2109.03083 (2021) (source licensed under CC BY
  4.0).
-/

public section

namespace Combinatorics

section ClassicalCriteria

variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
private lemma exists_superset_subset_card_eq {A U : Finset X} (hAU : A ⊆ U) {m : ℕ}
    (hAm : A.card ≤ m) (hmU : m ≤ U.card) :
    ∃ R : Finset X, A ⊆ R ∧ R ⊆ U ∧ R.card = m := by
  classical
  have hDiff : m - A.card ≤ (U \ A).card := by
    rw [Finset.card_sdiff_of_subset hAU]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hDiff
  refine ⟨A ∪ T, Finset.subset_union_left,
    Finset.union_subset hAU (hTsub.trans Finset.sdiff_subset), ?_⟩
  have hDisj : Disjoint A T := Finset.disjoint_left.mpr fun x hxA hxT ↦
    (Finset.mem_sdiff.mp (hTsub hxT)).2 hxA
  rw [Finset.card_union_of_disjoint hDisj, hTcard]
  omega

private noncomputable def esPot (q : ℕ) (𝒢 : Finset (Finset X)) (D S : Finset X) : ℝ :=
  ∑ T ∈ 𝒢, if Disjoint T S then (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0

private lemma esPot_nonneg (q : ℕ) (𝒢 : Finset (Finset X)) (D S : Finset X) :
    0 ≤ esPot q 𝒢 D S := by
  refine Finset.sum_nonneg fun T _ ↦ ?_
  split_ifs
  · positivity
  · exact le_rfl

private noncomputable def vertexWeight (q : ℕ) (𝒢 : Finset (Finset X)) (D S : Finset X)
    (v : X) : ℝ :=
  ∑ T ∈ 𝒢, if Disjoint T S ∧ v ∈ T \ D then (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0

private lemma vertexWeight_nonneg (q : ℕ) (𝒢 : Finset (Finset X)) (D S : Finset X) (v : X) :
    0 ≤ vertexWeight q 𝒢 D S v :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

private lemma esPot_maker_step (q : ℕ) (𝒢 : Finset (Finset X)) (D S : Finset X) (v : X) :
    esPot q 𝒢 (insert v D) S = esPot q 𝒢 D S + (q : ℝ) * vertexWeight q 𝒢 D S v := by
  have hqPos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  simp only [esPot, vertexWeight, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases hDisj : Disjoint T S
  · by_cases hv : v ∈ T \ D
    · have hvT : v ∈ T := (Finset.mem_sdiff.mp hv).1
      have hSdiff : T \ D = insert v (T \ insert v D) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨hxT, hxD⟩
          by_cases hxv : x = v
          · exact Or.inl hxv
          · exact Or.inr ⟨hxT, fun h ↦ h.elim hxv hxD⟩
        · rintro (rfl | ⟨hxT, hxIns⟩)
          · exact Finset.mem_sdiff.mp hv
          · exact ⟨hxT, fun hxD ↦ hxIns (Or.inr hxD)⟩
      have hvNot : v ∉ T \ insert v D := by simp
      have hCard : (T \ D).card = (T \ insert v D).card + 1 := by
        rw [hSdiff, Finset.card_insert_of_notMem hvNot]
      simp only [hDisj, hv, and_self, ↓reduceIte, hCard, pow_succ']
      have hMul : ((q : ℝ) + 1) * (((q : ℝ) + 1)⁻¹ * (((q : ℝ) + 1)⁻¹) ^ (T \ insert v D).card) =
          (((q : ℝ) + 1)⁻¹) ^ (T \ insert v D).card := by
        rw [← mul_assoc, mul_inv_cancel₀ hqPos.ne', one_mul]
      linarith [hMul]
    · have hSdiff : T \ insert v D = T \ D := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        exact ⟨fun ⟨hxT, _, hxD⟩ ↦ ⟨hxT, hxD⟩,
          fun ⟨hxT, hxD⟩ ↦ ⟨hxT, fun hEq ↦ hv (hEq ▸ Finset.mem_sdiff.mpr ⟨hxT, hxD⟩), hxD⟩⟩
      simp [hDisj, hv, hSdiff]
  · simp [hDisj]

private lemma esPot_breaker_step (q : ℕ) (𝒢 : Finset (Finset X)) (D S : Finset X) {s : X}
    (hsD : s ∉ D) :
    esPot q 𝒢 D (insert s S) = esPot q 𝒢 D S - vertexWeight q 𝒢 D S s := by
  simp only [esPot, vertexWeight, sub_eq_add_neg]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases hDisj : Disjoint T S
  · by_cases hsT : s ∈ T
    · have hNotDisj : ¬ Disjoint T (insert s S) := fun h ↦
        Finset.disjoint_left.mp h hsT (Finset.mem_insert_self s S)
      have hsTD : s ∈ T \ D := Finset.mem_sdiff.mpr ⟨hsT, hsD⟩
      simp [hDisj, hNotDisj, hsTD]
    · have hDisj' : Disjoint T (insert s S) := Finset.disjoint_insert_right.mpr ⟨hsT, hDisj⟩
      have hsTD : s ∉ T \ D := fun h ↦ hsT (Finset.mem_sdiff.mp h).1
      simp [hDisj, hDisj', hsTD]
  · have hNotDisj : ¬ Disjoint T (insert s S) := fun h ↦
      hDisj (h.mono_right (Finset.subset_insert s S))
    simp [hDisj, hNotDisj]

private lemma vertexWeight_anti_S (q : ℕ) (𝒢 : Finset (Finset X)) {D S₁ S₂ : Finset X}
    (hS : S₁ ⊆ S₂) (v : X) :
    vertexWeight q 𝒢 D S₂ v ≤ vertexWeight q 𝒢 D S₁ v := by
  refine Finset.sum_le_sum fun T _ ↦ ?_
  by_cases h₂ : Disjoint T S₂ ∧ v ∈ T \ D
  · have h₁ : Disjoint T S₁ ∧ v ∈ T \ D := ⟨h₂.1.mono_right hS, h₂.2⟩
    simp [h₁, h₂]
  · simp only [h₂, ↓reduceIte]
    split_ifs
    · positivity
    · exact le_rfl

private lemma sum_vertexWeight_le_esPot (q : ℕ) (𝒢 : Finset (Finset X)) (D S : Finset X) (v : X) :
    vertexWeight q 𝒢 D S v ≤ esPot q 𝒢 D S := by
  refine Finset.sum_le_sum fun T _ ↦ ?_
  by_cases h : Disjoint T S ∧ v ∈ T \ D
  · simp [h]
  · simp only [h, ↓reduceIte]
    split_ifs
    · positivity
    · exact le_rfl

private lemma greedy_breaker_choice (q : ℕ) (𝒢 : Finset (Finset X)) (B D : Finset X) :
    ∀ r : ℕ, ∀ S : Finset X, r ≤ (B \ (D ∪ S)).card →
      ∃ Q ⊆ B \ (D ∪ S), Q.card = r ∧
        (r = (B \ (D ∪ S)).card ∨
          ∀ w ∈ B \ (D ∪ (S ∪ Q)),
            esPot q 𝒢 D (S ∪ Q) + (q : ℝ) * vertexWeight q 𝒢 D (S ∪ Q) w ≤
              esPot q 𝒢 D S + ((q - r : ℕ) : ℝ) * vertexWeight q 𝒢 D (S ∪ Q) w) := by
  intro r
  induction r with
  | zero =>
    intro S _
    refine ⟨∅, Finset.empty_subset _, Finset.card_empty, Or.inr fun w _ ↦ ?_⟩
    simp
  | succ r ih =>
    intro S hr
    have hne : (B \ (D ∪ S)).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s₀, hs₀mem, hs₀max⟩ := Finset.exists_max_image (B \ (D ∪ S))
      (vertexWeight q 𝒢 D S) hne
    have hs₀D : s₀ ∉ D := fun h ↦
      (Finset.mem_sdiff.mp hs₀mem).2 (Finset.mem_union_left _ h)
    have hr' : r ≤ (B \ (D ∪ insert s₀ S)).card := by
      have hEq : (B \ (D ∪ insert s₀ S)).card + 1 = (B \ (D ∪ S)).card := by
        have hSub : B \ (D ∪ insert s₀ S) = (B \ (D ∪ S)).erase s₀ := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          tauto
        rw [hSub, Finset.card_erase_add_one hs₀mem]
      omega
    obtain ⟨Q', hQ'sub, hQ'card, hStep⟩ := ih (insert s₀ S) hr'
    have hs₀NotQ' : s₀ ∉ Q' := fun h ↦
      (Finset.mem_sdiff.mp (hQ'sub h)).2 (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have hUnion : S ∪ insert s₀ Q' = insert s₀ S ∪ Q' := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    refine ⟨insert s₀ Q', Finset.insert_subset_iff.mpr ⟨hs₀mem, ?_⟩,
      by rw [Finset.card_insert_of_notMem hs₀NotQ', hQ'card], ?_⟩
    · intro x hx
      have hx' := Finset.mem_sdiff.mp (hQ'sub hx)
      exact Finset.mem_sdiff.mpr ⟨hx'.1, fun hU ↦ hx'.2 (by
        rcases Finset.mem_union.mp hU with hD | hS
        · exact Finset.mem_union_left _ hD
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hS))⟩
    · rcases hStep with hFull | hBound
      · left
        have hEq : (B \ (D ∪ insert s₀ S)).card + 1 = (B \ (D ∪ S)).card := by
          have hSub : B \ (D ∪ insert s₀ S) = (B \ (D ∪ S)).erase s₀ := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            tauto
          rw [hSub, Finset.card_erase_add_one hs₀mem]
        omega
      · right
        intro w hw
        rw [hUnion] at hw ⊢
        have hw' : w ∈ B \ (D ∪ S) := by
          have hwm := Finset.mem_sdiff.mp hw
          exact Finset.mem_sdiff.mpr ⟨hwm.1, fun hU ↦ hwm.2 (by
            rcases Finset.mem_union.mp hU with hD | hS
            · exact Finset.mem_union_left _ hD
            · exact Finset.mem_union_right _
                (Finset.mem_union_left _ (Finset.mem_insert_of_mem hS)))⟩
        have hWanti : vertexWeight q 𝒢 D (insert s₀ S ∪ Q') w ≤ vertexWeight q 𝒢 D S w :=
          vertexWeight_anti_S q 𝒢
            (Finset.subset_union_left.trans' (Finset.subset_insert s₀ S)) w
        have hWmax : vertexWeight q 𝒢 D S w ≤ vertexWeight q 𝒢 D S s₀ := hs₀max w hw'
        have hStepPot := hBound w hw
        have hPotS : esPot q 𝒢 D (insert s₀ S) = esPot q 𝒢 D S - vertexWeight q 𝒢 D S s₀ :=
          esPot_breaker_step q 𝒢 D S hs₀D
        by_cases hqr : r + 1 ≤ q
        · have hCast : ((q - r : ℕ) : ℝ) = ((q - (r + 1) : ℕ) : ℝ) + 1 := by
            have : q - r = q - (r + 1) + 1 := by omega
            rw [this, Nat.cast_add, Nat.cast_one]
          rw [hCast] at hStepPot
          have hle1 : vertexWeight q 𝒢 D (insert s₀ S ∪ Q') w ≤ vertexWeight q 𝒢 D S s₀ :=
            hWanti.trans hWmax
          linarith
        · have hCast1 : q - r = 0 := by omega
          have hCast2 : q - (r + 1) = 0 := by omega
          rw [hCast1] at hStepPot
          rw [hCast2]
          have hnn : 0 ≤ vertexWeight q 𝒢 D S s₀ := vertexWeight_nonneg q 𝒢 D S s₀
          linarith

private lemma esPot_anti_S (q : ℕ) (𝒢 : Finset (Finset X)) {D S₁ S₂ : Finset X}
    (hS : S₁ ⊆ S₂) : esPot q 𝒢 D S₂ ≤ esPot q 𝒢 D S₁ := by
  refine Finset.sum_le_sum fun T _ ↦ ?_
  by_cases h₂ : Disjoint T S₂
  · have h₁ : Disjoint T S₁ := h₂.mono_right hS
    simp [h₁, h₂]
  · simp only [h₂, ↓reduceIte]
    split_ifs
    · positivity
    · exact le_rfl

/-- **Biased Erdős–Selfridge criterion**: if `ℱ` is contained in the upper closure of a finite
family `𝒢 : Finset (Finset X)` and `∑ T ∈ 𝒢, ((q + 1 : ℝ)⁻¹) ^ T.card < (q + 1 : ℝ)⁻¹`, then
Breaker has a winning strategy in the `(1, q)`-Maker–Breaker game on `B` with winning family
`ℱ`. -/
theorem breakerWinsBiased_of_sum_lt {q : ℕ} {B : Finset X} {ℱ : Set (Finset X)}
    {𝒢 : Finset (Finset X)} (hCov : ℱ ⊆ {D : Finset X | ∃ T ∈ 𝒢, T ⊆ D})
    (hSum : (∑ T ∈ 𝒢, (((q : ℝ) + 1)⁻¹) ^ T.card) < ((q : ℝ) + 1)⁻¹) :
    BreakerWinsBiased 1 q B ℱ := by
  intro k hk
  let Inv : Finset X → Finset X → Prop := fun D S ↦
    Disjoint D S ∧
      (∀ T ∈ 𝒢, ¬ (Disjoint T S ∧ T ⊆ D)) ∧
      esPot q 𝒢 D S < 1 ∧
      ∀ v ∈ B \ (D ∪ S), esPot q 𝒢 (insert v D) S < 1
  have hInv₀ : Inv ∅ ∅ := by
    have hPot0 : esPot q 𝒢 ∅ ∅ = ∑ T ∈ 𝒢, (((q : ℝ) + 1)⁻¹) ^ T.card := by
      simp [esPot]
    have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hPotLt1 : esPot q 𝒢 ∅ ∅ < 1 := by
      rw [hPot0]
      exact hSum.trans_le (inv_le_one_of_one_le₀ (by linarith))
    refine ⟨Finset.disjoint_empty_left _, fun T hT ⟨_, hTEmp⟩ ↦ ?_, hPotLt1, fun v _ ↦ ?_⟩
    · have hEq0 : T = ∅ := Finset.subset_empty.mp hTEmp
      have hTerm : (((q : ℝ) + 1)⁻¹) ^ T.card = 1 := by simp [hEq0]
      have h1le : (1 : ℝ) ≤ ∑ T' ∈ 𝒢, (((q : ℝ) + 1)⁻¹) ^ T'.card := by
        calc (1 : ℝ) = (((q : ℝ) + 1)⁻¹) ^ T.card := hTerm.symm
          _ ≤ ∑ T' ∈ 𝒢, (((q : ℝ) + 1)⁻¹) ^ T'.card :=
            Finset.single_le_sum (f := fun T' ↦ (((q : ℝ) + 1)⁻¹) ^ T'.card)
              (fun _ _ ↦ by positivity) hT
      linarith [hPotLt1, hPot0]
    · rw [esPot_maker_step]
      have hvw : vertexWeight q 𝒢 ∅ ∅ v ≤ esPot q 𝒢 ∅ ∅ := sum_vertexWeight_le_esPot q 𝒢 ∅ ∅ v
      have hle : esPot q 𝒢 ∅ ∅ + (q : ℝ) * vertexWeight q 𝒢 ∅ ∅ v ≤
          ((q : ℝ) + 1) * esPot q 𝒢 ∅ ∅ := by nlinarith
      have hMulLt : ((q : ℝ) + 1) * esPot q 𝒢 ∅ ∅ < 1 := by
        rw [hPot0]
        calc ((q : ℝ) + 1) * ∑ T ∈ 𝒢, (((q : ℝ) + 1)⁻¹) ^ T.card
            < ((q : ℝ) + 1) * ((q : ℝ) + 1)⁻¹ := mul_lt_mul_of_pos_left hSum hq1
          _ = 1 := mul_inv_cancel₀ hq1.ne'
      exact hle.trans_lt hMulLt
  refine not_biasedMakerWins_of_invariant Inv hInv₀
    (fun D S hInv hD ↦ ?_) (fun D S P hInv hPsub hPcard hne ↦ ?_) k hk
  · obtain ⟨T, hT𝒢, hTD⟩ := hCov hD
    exact hInv.2.1 T hT𝒢 ⟨hInv.1.mono_left hTD, hTD⟩
  · have hP1 : P.card = 1 := by rw [hPcard]; exact min_eq_left (Finset.card_pos.mpr hne)
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hP1
    have hvMem : v ∈ B \ (D ∪ S) := hPsub (Finset.mem_singleton_self v)
    have hvNotS : v ∉ S := fun h ↦
      (Finset.mem_sdiff.mp hvMem).2 (Finset.mem_union_right _ h)
    have hIns : D ∪ ({v} : Finset X) = insert v D := by ext x; simp
    have hDisj' : Disjoint (insert v D) S := Finset.disjoint_insert_left.mpr ⟨hvNotS, hInv.1⟩
    have hPotIns : esPot q 𝒢 (insert v D) S < 1 := hInv.2.2.2 v hvMem
    have hNoWin : ∀ T ∈ 𝒢, ¬ (Disjoint T S ∧ T ⊆ insert v D) := fun T hT ⟨hTS, hTD⟩ ↦ by
      have hCard0 : (T \ insert v D).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr hTD)
      have hTerm : (if Disjoint T S then (((q : ℝ) + 1)⁻¹) ^ (T \ insert v D).card else 0) =
          1 := by simp [hTS, hCard0]
      have hOne : (1 : ℝ) ≤ esPot q 𝒢 (insert v D) S := by
        calc (1 : ℝ) = if Disjoint T S then (((q : ℝ) + 1)⁻¹) ^ (T \ insert v D).card else 0 :=
            hTerm.symm
          _ ≤ ∑ T' ∈ 𝒢, if Disjoint T' S then (((q : ℝ) + 1)⁻¹) ^ (T' \ insert v D).card else 0 :=
            Finset.single_le_sum (f := fun T' ↦
                if Disjoint T' S then (((q : ℝ) + 1)⁻¹) ^ (T' \ insert v D).card else 0)
              (fun _ _ ↦ by split_ifs <;> positivity) hT
      linarith
    have hNotℱ : D ∪ {v} ∉ ℱ := fun hWin ↦ by
      rw [hIns] at hWin
      obtain ⟨T, hT𝒢, hTD⟩ := hCov hWin
      exact hNoWin T hT𝒢 ⟨hDisj'.mono_left hTD, hTD⟩
    refine ⟨hNotℱ, fun _ ↦ ?_⟩
    rw [hIns]
    obtain ⟨Q, hQsub, hQcard, hQcase⟩ := greedy_breaker_choice q 𝒢 B (insert v D)
      (min q (B \ (insert v D ∪ S)).card) S (min_le_right _ _)
    refine ⟨Q, hQsub, hQcard, Finset.disjoint_union_right.mpr ⟨hDisj', ?_⟩,
      fun T hT ⟨hTSQ, hTD⟩ ↦ ?_, ?_, ?_⟩
    · exact Finset.disjoint_left.mpr fun x hxD hxQ ↦
        (Finset.mem_sdiff.mp (hQsub hxQ)).2 (Finset.mem_union_left _ hxD)
    · exact hNoWin T hT ⟨hTSQ.mono_right Finset.subset_union_left, hTD⟩
    · exact (esPot_anti_S q 𝒢 (Finset.subset_union_left (s₁ := S) (s₂ := Q))).trans_lt hPotIns
    · rcases hQcase with hFull | hBound
      · intro w hw
        exfalso
        have hEq0 : (B \ (insert v D ∪ (S ∪ Q))).card = 0 := by
          have hSub : B \ (insert v D ∪ (S ∪ Q)) = (B \ (insert v D ∪ S)) \ Q := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
          rw [hSub, Finset.card_sdiff_of_subset hQsub, ← hFull]
          omega
        rw [Finset.card_eq_zero.mp hEq0] at hw
        simp at hw
      · intro w hw
        have hU''ne : (B \ (insert v D ∪ (S ∪ Q))).Nonempty := ⟨w, hw⟩
        have hCardLt : Q.card < (B \ (insert v D ∪ S)).card := by
          have hSub : B \ (insert v D ∪ (S ∪ Q)) = (B \ (insert v D ∪ S)) \ Q := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
          have hPos : 0 < ((B \ (insert v D ∪ S)) \ Q).card :=
            Finset.card_pos.mpr (hSub ▸ hU''ne)
          rw [Finset.card_sdiff_of_subset hQsub] at hPos
          omega
        have hMinEq : min q (B \ (insert v D ∪ S)).card = q := by
          rw [hQcard] at hCardLt
          exact min_eq_left (by omega)
        have hBoundw := hBound w hw
        rw [hMinEq, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at hBoundw
        rw [esPot_maker_step]
        exact hBoundw.trans_lt hPotIns

private lemma beck_step_ineq (q : ℕ) (𝒢 : Finset (Finset X)) {D S Q : Finset X} {v : X}
    (hQD : Disjoint Q D) :
    esPot q 𝒢 (insert v D) (S ∪ Q) ≥
      esPot q 𝒢 D S + (q : ℝ) * vertexWeight q 𝒢 D S v -
        ∑ s ∈ Q, vertexWeight q 𝒢 D S s -
        (q : ℝ) * ∑ s ∈ Q, ∑ T ∈ 𝒢,
          if Disjoint T S ∧ v ∈ T \ D ∧ s ∈ T \ D then
            (((q : ℝ) + 1)⁻¹) ^ (T \ D).card
          else 0 := by
  have hqPos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  simp only [esPot, vertexWeight]
  have hSwap1 : (∑ s ∈ Q, ∑ T ∈ 𝒢,
      if Disjoint T S ∧ s ∈ T \ D then (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0) =
      ∑ T ∈ 𝒢, ∑ s ∈ Q,
        if Disjoint T S ∧ s ∈ T \ D then (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0 :=
    Finset.sum_comm
  have hSwap2' : ∑ s ∈ Q, (q : ℝ) * ∑ T ∈ 𝒢,
      (if Disjoint T S ∧ v ∈ T \ D ∧ s ∈ T \ D then
        (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0) =
      ∑ T ∈ 𝒢, (q : ℝ) * ∑ s ∈ Q,
        if Disjoint T S ∧ v ∈ T \ D ∧ s ∈ T \ D then
          (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0 := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hRewrite :
      (∑ T ∈ 𝒢, if Disjoint T S then (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0) +
        (∑ T ∈ 𝒢, (q : ℝ) *
          if Disjoint T S ∧ v ∈ T \ D then (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0) -
        (∑ T ∈ 𝒢, ∑ s ∈ Q,
          if Disjoint T S ∧ s ∈ T \ D then (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0) -
        (∑ T ∈ 𝒢, (q : ℝ) * ∑ s ∈ Q,
          if Disjoint T S ∧ v ∈ T \ D ∧ s ∈ T \ D then
            (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0) =
      ∑ T ∈ 𝒢, ((if Disjoint T S then (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0) +
        (q : ℝ) *
          (if Disjoint T S ∧ v ∈ T \ D then (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0) -
        (∑ s ∈ Q, if Disjoint T S ∧ s ∈ T \ D then (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0) -
        (q : ℝ) * ∑ s ∈ Q,
          if Disjoint T S ∧ v ∈ T \ D ∧ s ∈ T \ D then
            (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [Finset.mul_sum, Finset.mul_sum, hSwap1, hSwap2', hRewrite]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  by_cases hDS : Disjoint T S
  · by_cases hDQ : Disjoint T Q
    · have hDSQ : Disjoint T (S ∪ Q) := Finset.disjoint_union_right.mpr ⟨hDS, hDQ⟩
      have hS1 : (∑ s ∈ Q, if Disjoint T S ∧ s ∈ T \ D then
          (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          have hsNot : s ∉ T \ D := fun hsTD ↦
            Finset.disjoint_left.mp hDQ (Finset.mem_sdiff.mp hsTD).1 hs
          simp [hsNot]
      have hS2 : (∑ s ∈ Q, if Disjoint T S ∧ v ∈ T \ D ∧ s ∈ T \ D then
          (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          have hsNot : s ∉ T \ D := fun hsTD ↦
            Finset.disjoint_left.mp hDQ (Finset.mem_sdiff.mp hsTD).1 hs
          simp [hsNot]
      rw [hS1, hS2, mul_zero, sub_zero, sub_zero]
      simp only [hDSQ, hDS, true_and, ↓reduceIte]
      by_cases hv : v ∈ T \ D
      · have hSdiff : T \ D = insert v (T \ insert v D) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨hxT, hxD⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨hxT, fun h ↦ h.elim hxv hxD⟩
          · rintro (rfl | ⟨hxT, hxIns⟩)
            · exact Finset.mem_sdiff.mp hv
            · exact ⟨hxT, fun hxD ↦ hxIns (Or.inr hxD)⟩
        have hvNot : v ∉ T \ insert v D := by simp
        have hCard : (T \ D).card = (T \ insert v D).card + 1 := by
          rw [hSdiff, Finset.card_insert_of_notMem hvNot]
        simp only [hv, ↓reduceIte, hCard, pow_succ']
        have hMul : ((q : ℝ) + 1) * (((q : ℝ) + 1)⁻¹ *
            (((q : ℝ) + 1)⁻¹) ^ (T \ insert v D).card) =
            (((q : ℝ) + 1)⁻¹) ^ (T \ insert v D).card := by
          rw [← mul_assoc, mul_inv_cancel₀ hqPos.ne', one_mul]
        linarith [hMul]
      · have hSdiff : T \ insert v D = T \ D := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
          exact ⟨fun ⟨hxT, _, hxD⟩ ↦ ⟨hxT, hxD⟩,
            fun ⟨hxT, hxD⟩ ↦ ⟨hxT, fun hEq ↦ hv (hEq ▸ Finset.mem_sdiff.mpr ⟨hxT, hxD⟩), hxD⟩⟩
        simp [hv, hSdiff]
    · have hNotDSQ : ¬ Disjoint T (S ∪ Q) := fun h ↦
        hDQ (h.mono_right Finset.subset_union_right)
      rw [Finset.not_disjoint_iff] at hDQ
      obtain ⟨s₀, hs₀T, hs₀Q⟩ := hDQ
      have hs₀D : s₀ ∉ D := Finset.disjoint_left.mp hQD hs₀Q
      have hs₀TD : s₀ ∈ T \ D := Finset.mem_sdiff.mpr ⟨hs₀T, hs₀D⟩
      let w : ℝ := (((q : ℝ) + 1)⁻¹) ^ (T \ D).card
      have hS1ge : w ≤ ∑ s ∈ Q, if Disjoint T S ∧ s ∈ T \ D then w else 0 := by
        have hEq : (if Disjoint T S ∧ s₀ ∈ T \ D then w else 0) = w := by simp [hDS, hs₀TD]
        calc w = if Disjoint T S ∧ s₀ ∈ T \ D then w else 0 := hEq.symm
          _ ≤ ∑ s ∈ Q, if Disjoint T S ∧ s ∈ T \ D then w else 0 :=
            Finset.single_le_sum (f := fun s ↦ if Disjoint T S ∧ s ∈ T \ D then w else 0)
              (fun _ _ ↦ by split_ifs <;> positivity) hs₀Q
      by_cases hv : v ∈ T \ D
      · have hS2ge : w ≤ ∑ s ∈ Q, if Disjoint T S ∧ v ∈ T \ D ∧ s ∈ T \ D then w else 0 := by
          have hEq : (if Disjoint T S ∧ v ∈ T \ D ∧ s₀ ∈ T \ D then w else 0) = w := by
            simp [hDS, hv, hs₀TD]
          calc w = if Disjoint T S ∧ v ∈ T \ D ∧ s₀ ∈ T \ D then w else 0 := hEq.symm
            _ ≤ ∑ s ∈ Q, if Disjoint T S ∧ v ∈ T \ D ∧ s ∈ T \ D then w else 0 :=
              Finset.single_le_sum
                (f := fun s ↦ if Disjoint T S ∧ v ∈ T \ D ∧ s ∈ T \ D then w else 0)
                (fun _ _ ↦ by split_ifs <;> positivity) hs₀Q
        have hLHS : (if Disjoint T S then w else 0) = w := by simp [hDS]
        have hIf : (if Disjoint T S ∧ v ∈ T \ D then w else 0) = w := by simp [hDS, hv]
        have hRHS0 : (if Disjoint T (S ∪ Q) then
            (((q : ℝ) + 1)⁻¹) ^ (T \ insert v D).card else 0) = 0 := by simp [hNotDSQ]
        change (if Disjoint T S then w else 0) +
          (q : ℝ) * (if Disjoint T S ∧ v ∈ T \ D then w else 0) -
          (∑ s ∈ Q, if Disjoint T S ∧ s ∈ T \ D then w else 0) -
          (q : ℝ) * (∑ s ∈ Q, if Disjoint T S ∧ v ∈ T \ D ∧ s ∈ T \ D then w else 0) ≤
          if Disjoint T (S ∪ Q) then (((q : ℝ) + 1)⁻¹) ^ (T \ insert v D).card else 0
        rw [hLHS, hIf, hRHS0]
        nlinarith [hS1ge, hS2ge]
      · have hRHS0 : (if Disjoint T (S ∪ Q) then
            (((q : ℝ) + 1)⁻¹) ^ (T \ insert v D).card else 0) = 0 := by simp [hNotDSQ]
        have hS2eq : (∑ s ∈ Q, if Disjoint T S ∧ v ∈ T \ D ∧ s ∈ T \ D then w else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp [hv]
        have hIf : (if Disjoint T S ∧ v ∈ T \ D then w else 0) = 0 := by simp [hv]
        have hLHS : (if Disjoint T S then w else 0) = w := by simp [hDS]
        change (if Disjoint T S then w else 0) +
          (q : ℝ) * (if Disjoint T S ∧ v ∈ T \ D then w else 0) -
          (∑ s ∈ Q, if Disjoint T S ∧ s ∈ T \ D then w else 0) -
          (q : ℝ) * (∑ s ∈ Q, if Disjoint T S ∧ v ∈ T \ D ∧ s ∈ T \ D then w else 0) ≤
          if Disjoint T (S ∪ Q) then (((q : ℝ) + 1)⁻¹) ^ (T \ insert v D).card else 0
        rw [hLHS, hIf, hS2eq, hRHS0]
        linarith [hS1ge]
  · have hNotDSQ : ¬ Disjoint T (S ∪ Q) := fun h ↦
      hDS (h.mono_right Finset.subset_union_left)
    simp [hNotDSQ, hDS]

private lemma card_pair_offDiag_le (U : Finset X) :
    ((U ×ˢ U).filter fun p : X × X ↦ p.1 ≠ p.2).card ≤ U.card * (U.card - 1) := by
  let diag : Finset (X × X) := U.image fun x ↦ (x, x)
  let off : Finset (X × X) := (U ×ˢ U).filter fun p : X × X ↦ p.1 ≠ p.2
  have hDisj : Disjoint off diag := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hOff hDiag
    have hab : a ≠ b := (Finset.mem_filter.mp hOff).2
    obtain ⟨x, _, hEq⟩ := Finset.mem_image.mp hDiag
    exact hab ((Prod.ext_iff.mp hEq).1.symm.trans (Prod.ext_iff.mp hEq).2)
  have hSub : off ∪ diag ⊆ U ×ˢ U := by
    refine Finset.union_subset (Finset.filter_subset _ _) fun p hp ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨hx, hx⟩
  have hDiagCard : diag.card = U.card :=
    Finset.card_image_of_injective U fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hSum : off.card + U.card ≤ U.card * U.card := by
    calc off.card + U.card = off.card + diag.card := by rw [hDiagCard]
      _ = (off ∪ diag).card := (Finset.card_union_of_disjoint hDisj).symm
      _ ≤ (U ×ˢ U).card := Finset.card_le_card hSub
      _ = U.card * U.card := Finset.card_product U U
  have hEq : U.card * U.card - U.card = U.card * (U.card - 1) := by
    cases hU : U.card with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one, Nat.mul_succ]
      omega
  exact (Nat.le_sub_of_add_le hSum).trans_eq hEq

/-- **Beck's Pair-Degree Maker-Win Criterion** (Beck 1982, Theorem 2): on a finite board `B` with
a `k`-uniform family `𝒢` (`k ≥ 2`, `∀ T ∈ 𝒢, T ⊆ B`) of maximum pair-degree at most `d₂`, Maker
has a winning strategy in the `(1, q)`-game (`q ≥ 1`) for any winning family `ℱ` containing the
upper closure of `𝒢` whenever `𝒢.card * (q + 1)^3 > d₂ * B.card * q^2 * (q + 1)^k`. -/
theorem makerWinsBiased_of_pairDegree {q k d₂ : ℕ} (hq : 1 ≤ q)
    {B : Finset X} {ℱ : Set (Finset X)} {𝒢 : Finset (Finset X)}
    (hSub : ∀ T ∈ 𝒢, T ⊆ B) (hUnif : ∀ T ∈ 𝒢, T.card = k)
    (hCov : {D : Finset X | ∃ T ∈ 𝒢, T ⊆ D} ⊆ ℱ)
    (hPair : ∀ u v : X, u ≠ v → (𝒢.filter fun T ↦ u ∈ T ∧ v ∈ T).card ≤ d₂)
    (hCond : (𝒢.card : ℝ) * ((q : ℝ) + 1) ^ 3 >
      (d₂ : ℝ) * (B.card : ℝ) * (q : ℝ) ^ 2 * ((q : ℝ) + 1) ^ k) :
    MakerWinsBiased 1 q B ℱ := by
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hqNe : (q : ℝ) + 1 ≠ 0 := hq1.ne'
  let lossCoeff : ℝ := (d₂ : ℝ) * (q : ℝ) ^ 2 * (((q : ℝ) + 1)⁻¹) ^ 3
  let Inv : Finset X → Finset X → Prop := fun D S ↦
    Disjoint D S ∧ D ⊆ B ∧ S ⊆ B ∧
      esPot q 𝒢 D S > lossCoeff * ((B \ (D ∪ S)).card : ℝ)
  have hInv₀ : Inv ∅ ∅ := by
    refine ⟨Finset.disjoint_empty_left _, Finset.empty_subset _, Finset.empty_subset _, ?_⟩
    have hPot0 : esPot q 𝒢 ∅ ∅ = (𝒢.card : ℝ) * (((q : ℝ) + 1)⁻¹) ^ k := by
      simp only [esPot, Finset.disjoint_empty_right, ↓reduceIte, Finset.sdiff_empty]
      rw [Finset.sum_congr rfl fun T hT ↦ by rw [hUnif T hT], Finset.sum_const, nsmul_eq_mul]
    have hEmp : B \ (∅ ∪ ∅) = B := by simp
    rw [hPot0, hEmp]
    dsimp only [lossCoeff]
    have hPowPos : (0 : ℝ) < ((q : ℝ) + 1) ^ (k + 3) := by positivity
    have hCond' : (d₂ : ℝ) * (B.card : ℝ) * (q : ℝ) ^ 2 * ((q : ℝ) + 1) ^ k <
        (𝒢.card : ℝ) * ((q : ℝ) + 1) ^ 3 := hCond
    have hDiv := div_lt_div_of_pos_right hCond' hPowPos
    have hLHS : (d₂ : ℝ) * (B.card : ℝ) * (q : ℝ) ^ 2 * ((q : ℝ) + 1) ^ k /
        ((q : ℝ) + 1) ^ (k + 3) =
        (d₂ : ℝ) * (q : ℝ) ^ 2 * (((q : ℝ) + 1)⁻¹) ^ 3 * (B.card : ℝ) := by
      rw [pow_add]
      field_simp
    have hRHS : (𝒢.card : ℝ) * ((q : ℝ) + 1) ^ 3 / ((q : ℝ) + 1) ^ (k + 3) =
        (𝒢.card : ℝ) * (((q : ℝ) + 1)⁻¹) ^ k := by
      rw [pow_add, inv_pow]
      field_simp
    linarith [hDiv, hLHS, hRHS]
  have hStep : ∀ D S : Finset X, Inv D S → D ∉ ℱ →
      ∃ P ⊆ B \ (D ∪ S), P.card = min 1 (B \ (D ∪ S)).card ∧ (B \ (D ∪ S)).Nonempty ∧
        (D ∪ P ∈ ℱ ∨ ((B \ (D ∪ P ∪ S)).Nonempty ∧
          ∀ Q ⊆ B \ (D ∪ P ∪ S), Q.card = min q (B \ (D ∪ P ∪ S)).card →
            Inv (D ∪ P) (S ∪ Q))) := by
    intro D S ⟨hDS, hDB, hSB, hPot⟩ hDnot
    let U : Finset X := B \ (D ∪ S)
    by_cases hImm : ∃ v ∈ U, D ∪ ({v} : Finset X) ∈ ℱ
    · obtain ⟨v, hvU, hvWin⟩ := hImm
      have hne : U.Nonempty := ⟨v, hvU⟩
      have hCard1 : ({v} : Finset X).card = min 1 U.card := by
        rw [Finset.card_singleton]; exact (min_eq_left (Finset.card_pos.mpr hne)).symm
      exact ⟨{v}, Finset.singleton_subset_iff.mpr hvU, hCard1, hne, Or.inl hvWin⟩
    · have hTwo : ∀ T ∈ 𝒢, Disjoint T S → 2 ≤ (T \ D).card := by
        intro T hT hTS
        by_cases h0 : (T \ D).card = 0
        · exfalso
          have hTD : T ⊆ D := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
          exact hDnot (hCov ⟨T, hT, hTD⟩)
        · by_cases h1 : (T \ D).card = 1
          · exfalso
            obtain ⟨v, hvEq⟩ := Finset.card_eq_one.mp h1
            have hvTD : v ∈ T \ D := hvEq ▸ Finset.mem_singleton_self v
            have hvT : v ∈ T := (Finset.mem_sdiff.mp hvTD).1
            have hvNotD : v ∉ D := (Finset.mem_sdiff.mp hvTD).2
            have hvNotS : v ∉ S := Finset.disjoint_left.mp hTS hvT
            have hvU : v ∈ U := Finset.mem_sdiff.mpr
              ⟨hSub T hT hvT, fun hM ↦ (Finset.mem_union.mp hM).elim hvNotD hvNotS⟩
            have hTsub : T ⊆ D ∪ {v} := fun x hxT ↦ by
              by_cases hxD : x ∈ D
              · exact Finset.mem_union_left _ hxD
              · have hxTD : x ∈ T \ D := Finset.mem_sdiff.mpr ⟨hxT, hxD⟩
                rw [hvEq, Finset.mem_singleton] at hxTD
                exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hxTD)
            exact hImm ⟨v, hvU, hCov ⟨T, hT, hTsub⟩⟩
          · omega
      have hPotLe : esPot q 𝒢 D S ≤
          (U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ) * (d₂ : ℝ) * (((q : ℝ) + 1)⁻¹) ^ 2 := by
        let live : Finset (Finset X) := 𝒢.filter fun T ↦ Disjoint T S
        let off : Finset (X × X) := (U ×ˢ U).filter fun p : X × X ↦ p.1 ≠ p.2
        have hLiveSub : live ⊆ off.biUnion fun p ↦ 𝒢.filter fun T ↦ p.1 ∈ T ∧ p.2 ∈ T := by
          intro T hTlive
          obtain ⟨hT𝒢, hTS⟩ := Finset.mem_filter.mp hTlive
          have hTwoT : 2 ≤ (T \ D).card := hTwo T hT𝒢 hTS
          obtain ⟨a, haTD⟩ := Finset.card_pos.mp (by omega : 0 < (T \ D).card)
          have hErPos : 0 < ((T \ D).erase a).card := by
            rw [Finset.card_erase_of_mem haTD]; omega
          obtain ⟨b, hbEr⟩ := Finset.card_pos.mp hErPos
          obtain ⟨hab, hbTD⟩ := Finset.mem_erase.mp hbEr
          have haU : a ∈ U := by
            have ha' := Finset.mem_sdiff.mp haTD
            exact Finset.mem_sdiff.mpr ⟨hSub T hT𝒢 ha'.1, fun hM ↦ (Finset.mem_union.mp hM).elim
              ha'.2 (Finset.disjoint_left.mp hTS ha'.1)⟩
          have hbU : b ∈ U := by
            have hb' := Finset.mem_sdiff.mp hbTD
            exact Finset.mem_sdiff.mpr ⟨hSub T hT𝒢 hb'.1, fun hM ↦ (Finset.mem_union.mp hM).elim
              hb'.2 (Finset.disjoint_left.mp hTS hb'.1)⟩
          refine Finset.mem_biUnion.mpr ⟨(a, b),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haU, hbU⟩, hab.symm⟩,
            Finset.mem_filter.mpr ⟨hT𝒢, (Finset.mem_sdiff.mp haTD).1,
              (Finset.mem_sdiff.mp hbTD).1⟩⟩
        have hLiveCard : live.card ≤ U.card * (U.card - 1) * d₂ := by
          calc live.card
              ≤ (off.biUnion fun p ↦ 𝒢.filter fun T ↦ p.1 ∈ T ∧ p.2 ∈ T).card :=
                Finset.card_le_card hLiveSub
            _ ≤ ∑ p ∈ off, (𝒢.filter fun T ↦ p.1 ∈ T ∧ p.2 ∈ T).card := Finset.card_biUnion_le
            _ ≤ ∑ _p ∈ off, d₂ := Finset.sum_le_sum fun p hp ↦
                hPair p.1 p.2 (Finset.mem_filter.mp hp).2
            _ = off.card * d₂ := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ U.card * (U.card - 1) * d₂ := Nat.mul_le_mul_right d₂ (card_pair_offDiag_le U)
        have hInvLe : (((q : ℝ) + 1)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have hPotSum : esPot q 𝒢 D S ≤ (live.card : ℝ) * (((q : ℝ) + 1)⁻¹) ^ 2 := by
          have hSumEq : esPot q 𝒢 D S =
              ∑ T ∈ live, (((q : ℝ) + 1)⁻¹) ^ (T \ D).card := by
            rw [esPot, ← Finset.sum_filter]
          rw [hSumEq]
          calc ∑ T ∈ live, (((q : ℝ) + 1)⁻¹) ^ (T \ D).card
              ≤ ∑ _T ∈ live, (((q : ℝ) + 1)⁻¹) ^ 2 := by
                refine Finset.sum_le_sum fun T hTlive ↦ ?_
                obtain ⟨hT𝒢, hTS⟩ := Finset.mem_filter.mp hTlive
                exact pow_le_pow_of_le_one (by positivity) hInvLe (hTwo T hT𝒢 hTS)
            _ = (live.card : ℝ) * (((q : ℝ) + 1)⁻¹) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have hCardReal : (live.card : ℝ) ≤ (U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ) * (d₂ : ℝ) := by
          exact_mod_cast hLiveCard
        exact hPotSum.trans (mul_le_mul_of_nonneg_right hCardReal (by positivity))
      have hUge : q + 1 ≤ U.card := by
        by_contra hUlt
        push Not at hUlt
        have hUle : U.card ≤ q := Nat.lt_succ_iff.mp hUlt
        by_cases hZero : U.card = 0 ∨ d₂ = 0
        · rcases hZero with hU0 | hd0
          · have hNonpos : esPot q 𝒢 D S ≤ 0 := by simpa [hU0] using hPotLe
            have hNonneg : 0 ≤ lossCoeff * (U.card : ℝ) := by positivity
            linarith [hPot, hNonpos, hNonneg]
          · have hNonpos : esPot q 𝒢 D S ≤ 0 := by simpa [hd0] using hPotLe
            have hNonneg : 0 ≤ lossCoeff * (U.card : ℝ) := by positivity
            linarith [hPot, hNonpos, hNonneg]
        · push Not at hZero
          have hU1 : 1 ≤ U.card := Nat.pos_of_ne_zero hZero.1
          have hd1 : 1 ≤ d₂ := Nat.pos_of_ne_zero hZero.2
          have hSubLt : ((U.card - 1 : ℕ) : ℝ) * ((q : ℝ) + 1) < (q : ℝ) ^ 2 := by
            have h1 : U.card - 1 ≤ q - 1 := Nat.sub_le_sub_right hUle 1
            have h2 : (U.card - 1) * (q + 1) ≤ (q - 1) * (q + 1) := Nat.mul_le_mul_right (q + 1) h1
            have h3 : (q - 1) * (q + 1) < q * q := by
              cases hq0 : q with
              | zero => omega
              | succ m =>
                rw [Nat.succ_sub_one]
                ring_nf
                omega
            have h4 : (U.card - 1) * (q + 1) < q ^ 2 := by
              rw [sq]
              exact h2.trans_lt h3
            exact_mod_cast h4
          have hMulPos : (0 : ℝ) < (U.card : ℝ) * (d₂ : ℝ) * (((q : ℝ) + 1)⁻¹) ^ 3 := by
            have : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU1
            have : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast hd1
            positivity
          have hStrict : (U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ) * (d₂ : ℝ) *
              (((q : ℝ) + 1)⁻¹) ^ 2 < lossCoeff * (U.card : ℝ) := by
            have hEqL : (U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ) * (d₂ : ℝ) *
                (((q : ℝ) + 1)⁻¹) ^ 2 =
                ((U.card - 1 : ℕ) : ℝ) * ((q : ℝ) + 1) *
                  ((U.card : ℝ) * (d₂ : ℝ) * (((q : ℝ) + 1)⁻¹) ^ 3) := by
              field_simp
            have hEqR : lossCoeff * (U.card : ℝ) =
                (q : ℝ) ^ 2 * ((U.card : ℝ) * (d₂ : ℝ) * (((q : ℝ) + 1)⁻¹) ^ 3) := by
              dsimp only [lossCoeff]; ring
            rw [hEqL, hEqR]
            exact mul_lt_mul_of_pos_right hSubLt hMulPos
          linarith [hPotLe, hStrict, hPot]
      have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvU, hvMax⟩ := Finset.exists_max_image U (vertexWeight q 𝒢 D S) hUne
      have hvB : v ∈ B := (Finset.mem_sdiff.mp hvU).1
      have hvNotD : v ∉ D := fun h ↦
        (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_left _ h)
      have hvNotS : v ∉ S := fun h ↦
        (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_right _ h)
      have hIns : D ∪ ({v} : Finset X) = insert v D := by ext x; simp
      have hU'eq : B \ (D ∪ {v} ∪ S) = U.erase v := by
        ext x
        simp only [U, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
        tauto
      have hU'card : (B \ (D ∪ {v} ∪ S)).card = U.card - 1 := by
        rw [hU'eq, Finset.card_erase_of_mem hvU]
      have hU'ne : (B \ (D ∪ {v} ∪ S)).Nonempty :=
        Finset.card_pos.mp (by rw [hU'card]; omega)
      have hPcard : ({v} : Finset X).card = min 1 U.card := by
        rw [Finset.card_singleton]; exact (min_eq_left (Finset.card_pos.mpr hUne)).symm
      refine ⟨{v}, Finset.singleton_subset_iff.mpr hvU, hPcard, hUne, Or.inr ⟨hU'ne, ?_⟩⟩
      intro Q hQsub hQcard
      have hQcardEq : Q.card = q := by
        rw [hQcard, min_eq_left (by rw [hU'card]; omega)]
      have hQD : Disjoint Q D := Finset.disjoint_left.mpr fun s hsQ hsD ↦
        (Finset.mem_sdiff.mp (hQsub hsQ)).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hsD))
      have hvNotQ : v ∉ Q := fun hvQ ↦
        (Finset.mem_sdiff.mp (hQsub hvQ)).2
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self v)))
      have hQS : Disjoint Q S := Finset.disjoint_left.mpr fun s hsQ hsS ↦
        (Finset.mem_sdiff.mp (hQsub hsQ)).2 (Finset.mem_union_right _ hsS)
      have hQB : Q ⊆ B := fun s hsQ ↦ (Finset.mem_sdiff.mp (hQsub hsQ)).1
      rw [hIns]
      refine ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_insert_left.mpr ⟨hvNotS, hDS⟩,
        Finset.disjoint_insert_left.mpr ⟨hvNotQ, hQD.symm⟩⟩,
        Finset.insert_subset_iff.mpr ⟨hvB, hDB⟩, Finset.union_subset hSB hQB, ?_⟩
      have hU''eq : B \ (insert v D ∪ (S ∪ Q)) = (U.erase v) \ Q := by
        ext x
        simp only [U, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        tauto
      have hQsubErase : Q ⊆ U.erase v := by rwa [← hU'eq]
      have hU''card : (B \ (insert v D ∪ (S ∪ Q))).card = U.card - (q + 1) := by
        rw [hU''eq, Finset.card_sdiff_of_subset hQsubErase, Finset.card_erase_of_mem hvU, hQcardEq]
        omega
      have hIneq := beck_step_ineq q 𝒢 hQD (v := v) (S := S)
      have hQmax : ∑ s ∈ Q, vertexWeight q 𝒢 D S s ≤ (q : ℝ) * vertexWeight q 𝒢 D S v := by
        calc ∑ s ∈ Q, vertexWeight q 𝒢 D S s
            ≤ ∑ _s ∈ Q, vertexWeight q 𝒢 D S v :=
              Finset.sum_le_sum fun s hsQ ↦
                hvMax s ((Finset.mem_erase.mp (hQsubErase hsQ)).2)
          _ = (q : ℝ) * vertexWeight q 𝒢 D S v := by
              rw [Finset.sum_const, hQcardEq, nsmul_eq_mul]
      have hInvLe : (((q : ℝ) + 1)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hPairBound : ∀ s ∈ Q,
          (∑ T ∈ 𝒢, if Disjoint T S ∧ v ∈ T \ D ∧ s ∈ T \ D then
            (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0) ≤
          (d₂ : ℝ) * (((q : ℝ) + 1)⁻¹) ^ 2 := by
        intro s hsQ
        have hvs : v ≠ s := fun hEq ↦ hvNotQ (hEq ▸ hsQ)
        let 𝒢vs := 𝒢.filter fun T ↦ v ∈ T ∧ s ∈ T
        have hSubvs : ∀ T ∈ 𝒢, Disjoint T S ∧ v ∈ T \ D ∧ s ∈ T \ D → T ∈ 𝒢vs := by
          intro T hT ⟨_, hvTD, hsTD⟩
          exact Finset.mem_filter.mpr
            ⟨hT, (Finset.mem_sdiff.mp hvTD).1, (Finset.mem_sdiff.mp hsTD).1⟩
        calc (∑ T ∈ 𝒢, if Disjoint T S ∧ v ∈ T \ D ∧ s ∈ T \ D then
              (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0)
            ≤ ∑ T ∈ 𝒢vs, (((q : ℝ) + 1)⁻¹) ^ 2 := by
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg
                (fun T hTf ↦ hSubvs T (Finset.mem_filter.mp hTf).1 (Finset.mem_filter.mp hTf).2)
                (fun _ _ _ ↦ by positivity) |>.trans ?_
              refine Finset.sum_le_sum fun T hTvs ↦ ?_
              have hvT : v ∈ T := (Finset.mem_filter.mp hTvs).2.1
              have hsT : s ∈ T := (Finset.mem_filter.mp hTvs).2.2
              by_cases hTwoCard : 2 ≤ (T \ D).card
              · exact pow_le_pow_of_le_one (by positivity) hInvLe hTwoCard
              · exfalso
                have hsD : s ∉ D := Finset.disjoint_left.mp hQD hsQ
                have h2Sub : ({v, s} : Finset X) ⊆ T \ D := by
                  intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hx'
                  · exact Finset.mem_sdiff.mpr ⟨hvT, hvNotD⟩
                  · rw [Finset.mem_singleton.mp hx']
                    exact Finset.mem_sdiff.mpr ⟨hsT, hsD⟩
                have h2 : 2 ≤ (T \ D).card := by
                  calc 2 = ({v, s} : Finset X).card := (Finset.card_pair hvs).symm
                    _ ≤ (T \ D).card := Finset.card_le_card h2Sub
                exact hTwoCard h2
          _ = (𝒢vs.card : ℝ) * (((q : ℝ) + 1)⁻¹) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d₂ : ℝ) * (((q : ℝ) + 1)⁻¹) ^ 2 := by
              have hle : (𝒢vs.card : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hPair v s hvs
              exact mul_le_mul_of_nonneg_right hle (by positivity)
      have hQPairBound : (q : ℝ) * ∑ s ∈ Q, ∑ T ∈ 𝒢,
            (if Disjoint T S ∧ v ∈ T \ D ∧ s ∈ T \ D then
              (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0) ≤
          lossCoeff * ((q : ℝ) + 1) := by
        have hSumQ : (∑ s ∈ Q, ∑ T ∈ 𝒢,
            if Disjoint T S ∧ v ∈ T \ D ∧ s ∈ T \ D then
              (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0) ≤
            (q : ℝ) * ((d₂ : ℝ) * (((q : ℝ) + 1)⁻¹) ^ 2) := by
          calc (∑ s ∈ Q, ∑ T ∈ 𝒢,
                if Disjoint T S ∧ v ∈ T \ D ∧ s ∈ T \ D then
                  (((q : ℝ) + 1)⁻¹) ^ (T \ D).card else 0)
              ≤ ∑ _s ∈ Q, (d₂ : ℝ) * (((q : ℝ) + 1)⁻¹) ^ 2 := Finset.sum_le_sum hPairBound
            _ = (q : ℝ) * ((d₂ : ℝ) * (((q : ℝ) + 1)⁻¹) ^ 2) := by
              rw [Finset.sum_const, hQcardEq, nsmul_eq_mul]
        have hMulQ := mul_le_mul_of_nonneg_left hSumQ (by positivity : (0 : ℝ) ≤ q)
        have hEqCoeff : (q : ℝ) * ((q : ℝ) * ((d₂ : ℝ) * (((q : ℝ) + 1)⁻¹) ^ 2)) =
            lossCoeff * ((q : ℝ) + 1) := by
          dsimp only [lossCoeff]
          field_simp
        exact hMulQ.trans_eq hEqCoeff
      have hCastSub : ((B \ (insert v D ∪ (S ∪ Q))).card : ℝ) = (U.card : ℝ) - ((q : ℝ) + 1) := by
        rw [hU''card, Nat.cast_sub hUge]
        push_cast
        ring
      rw [hCastSub]
      linarith [hIneq, hQmax, hQPairBound, hPot]
  exact ⟨(B \ (∅ ∪ ∅)).card, biasedMakerWins_of_invariant (by omega) Inv hInv₀ hStep⟩

/-- **KRSS Pair-Degree Breaker-Win Criterion**: if every winning set in a finite family `𝒢`
satisfies `T ⊆ B` and `3 ≤ T.card`, `ℱ ⊆ {D | ∃ T ∈ 𝒢, T ⊆ D}`, the maximum pair-degree of `𝒢`
is at most `d₂`, and `d₂ * ((B.card - 1) / (q + 1)) ≤ q` (`1 ≤ q`), then Breaker has a winning
strategy in the `(1, q)`-Maker–Breaker game on `(B, ℱ)`. -/
theorem breakerWinsBiased_of_pairDegree {q d₂ : ℕ} (hq : 1 ≤ q)
    {B : Finset X} {ℱ : Set (Finset X)} {𝒢 : Finset (Finset X)}
    (hSub : ∀ T ∈ 𝒢, T ⊆ B) (hCard : ∀ T ∈ 𝒢, 3 ≤ T.card)
    (hCov : ℱ ⊆ {D : Finset X | ∃ T ∈ 𝒢, T ⊆ D})
    (hPair : ∀ u v : X, u ≠ v → (𝒢.filter fun T ↦ u ∈ T ∧ v ∈ T).card ≤ d₂)
    (hCond : d₂ * ((B.card - 1) / (q + 1)) ≤ q) :
    BreakerWinsBiased 1 q B ℱ := by
  intro k hk
  let Inv : Finset X → Finset X → Prop := fun D S ↦
    D ⊆ B ∧ S ⊆ B ∧ Disjoint D S ∧
      (S.card = q * D.card ∨ B \ (D ∪ S) = ∅) ∧
      ∀ T ∈ 𝒢, Disjoint T S → 2 ≤ (T \ D).card
  have hInv₀ : Inv ∅ ∅ := by
    refine ⟨Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      Or.inl (by simp), fun T hT _ ↦ ?_⟩
    rw [Finset.sdiff_empty]
    exact (hCard T hT).trans' (by omega)
  refine not_biasedMakerWins_of_invariant Inv hInv₀ (fun D S hInv hD ↦ ?_)
    (fun D S P hInv hPsub hPcard hne ↦ ?_) k hk
  · obtain ⟨T, hT, hTD⟩ := hCov hD
    have h2 : 2 ≤ (T \ D).card := hInv.2.2.2.2 T hT (hInv.2.2.1.mono_left hTD)
    have h0 : (T \ D).card = 0 := Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr hTD)
    omega
  · have hP1 : P.card = 1 := by rw [hPcard]; exact min_eq_left (Finset.card_pos.mpr hne)
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hP1
    have hvMem : v ∈ B \ (D ∪ S) := hPsub (Finset.mem_singleton_self v)
    have hvB : v ∈ B := (Finset.mem_sdiff.mp hvMem).1
    have hvNotD : v ∉ D := fun h ↦ (Finset.mem_sdiff.mp hvMem).2 (Finset.mem_union_left _ h)
    have hvNotS : v ∉ S := fun h ↦ (Finset.mem_sdiff.mp hvMem).2 (Finset.mem_union_right _ h)
    have hIns : D ∪ ({v} : Finset X) = insert v D := by ext x; simp
    have hNoWin : insert v D ∉ ℱ := fun hWin ↦ by
      obtain ⟨T, hT, hTD⟩ := hCov hWin
      have hTS : Disjoint T S :=
        (Finset.disjoint_insert_left.mpr ⟨hvNotS, hInv.2.2.1⟩).mono_left hTD
      have h2 : 2 ≤ (T \ D).card := hInv.2.2.2.2 T hT hTS
      have hSubV : T \ D ⊆ {v} := fun x hx ↦ by
        obtain ⟨hxT, hxD⟩ := Finset.mem_sdiff.mp hx
        exact (Finset.mem_insert.mp (hTD hxT)).elim Finset.mem_singleton.mpr (fun h ↦ absurd h hxD)
      have hLe1 : (T \ D).card ≤ 1 := (Finset.card_le_card hSubV).trans_eq (Finset.card_singleton v)
      omega
    have hNotℱ : D ∪ {v} ∉ ℱ := by rwa [hIns]
    refine ⟨hNotℱ, fun hne' ↦ ?_⟩
    rw [hIns] at hne' ⊢
    have hScard : S.card = q * D.card := by
      rcases hInv.2.2.2.1 with hEq | hEmp
      · exact hEq
      · exfalso
        exact hne.ne_empty hEmp
    have hDB : D ⊆ B := hInv.1
    have hSB : S ⊆ B := hInv.2.1
    have hDisj : Disjoint D S := hInv.2.2.1
    have hBCard : (q + 1) * D.card + 1 ≤ B.card := by
      have hUnion : insert v D ∪ S ⊆ B :=
        Finset.union_subset (Finset.insert_subset_iff.mpr ⟨hvB, hDB⟩) hSB
      have hDisj' : Disjoint (insert v D) S := Finset.disjoint_insert_left.mpr ⟨hvNotS, hDisj⟩
      have hCardU : (insert v D ∪ S).card = D.card + 1 + S.card := by
        rw [Finset.card_union_of_disjoint hDisj', Finset.card_insert_of_notMem hvNotD]
      have hLeB := Finset.card_le_card hUnion
      rw [hCardU, hScard] at hLeB
      nlinarith
    have hDle : D.card ≤ (B.card - 1) / (q + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      rw [Nat.mul_comm] at hBCard
      omega
    let U' : Finset X := B \ (insert v D ∪ S)
    let 𝒯 : Finset (Finset X) := 𝒢.filter fun T ↦ Disjoint T S ∧ (T \ insert v D).card = 1
    let Threats : Finset X := 𝒯.biUnion fun T ↦ T \ insert v D
    have hThreatsSub : Threats ⊆ U' := by
      intro w hw
      obtain ⟨T, hT𝒯, hwT⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨hT𝒢, hTS, _⟩ := Finset.mem_filter.mp hT𝒯
      obtain ⟨hwT', hwIns⟩ := Finset.mem_sdiff.mp hwT
      exact Finset.mem_sdiff.mpr ⟨hSub T hT𝒢 hwT',
        fun hU ↦ (Finset.mem_union.mp hU).elim hwIns (Finset.disjoint_left.mp hTS hwT')⟩
    have h𝒯Sub : 𝒯 ⊆ D.biUnion fun u ↦ 𝒢.filter fun T ↦ u ∈ T ∧ v ∈ T := by
      intro T hT𝒯
      obtain ⟨hT𝒢, hTS, hCard1⟩ := Finset.mem_filter.mp hT𝒯
      have h2 : 2 ≤ (T \ D).card := hInv.2.2.2.2 T hT𝒢 hTS
      have hvTD : v ∈ T \ D := by
        by_contra hvNotTD
        have hEq : T \ insert v D = T \ D := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
          exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, fun hEq ↦ hvNotTD (hEq ▸ Finset.mem_sdiff.mpr ⟨h1, h2⟩), h2⟩⟩
        rw [hEq] at hCard1
        omega
      have hvT : v ∈ T := (Finset.mem_sdiff.mp hvTD).1
      have hEraseEq : (T \ D).erase v = T \ insert v D := by
        ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; tauto
      have hTDcard : (T \ D).card = 2 := by
        have hSub1 : (T \ D).card - 1 = (T \ insert v D).card := by
          rw [← hEraseEq, Finset.card_erase_of_mem hvTD]
        omega
      have hInterNe : (T ∩ D).Nonempty := by
        by_contra hEmpty
        rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
        have hEq : T \ D = T :=
          Finset.sdiff_eq_self_iff_disjoint.mpr (Finset.disjoint_iff_inter_eq_empty.mpr hEmpty)
        have h3 := hCard T hT𝒢
        rw [hEq] at hTDcard
        omega
      obtain ⟨u, huInter⟩ := hInterNe
      obtain ⟨huT, huD⟩ := Finset.mem_inter.mp huInter
      exact Finset.mem_biUnion.mpr ⟨u, huD, Finset.mem_filter.mpr ⟨hT𝒢, huT, hvT⟩⟩
    have hThreatsCard : Threats.card ≤ q := by
      calc Threats.card
          ≤ ∑ T ∈ 𝒯, (T \ insert v D).card := Finset.card_biUnion_le
        _ = ∑ _T ∈ 𝒯, 1 := Finset.sum_congr rfl fun T hT ↦ (Finset.mem_filter.mp hT).2.2
        _ = 𝒯.card := by simp
        _ ≤ (D.biUnion fun u ↦ 𝒢.filter fun T ↦ u ∈ T ∧ v ∈ T).card := Finset.card_le_card h𝒯Sub
        _ ≤ ∑ u ∈ D, (𝒢.filter fun T ↦ u ∈ T ∧ v ∈ T).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ D, d₂ := Finset.sum_le_sum fun u huD ↦
            hPair u v (fun huv ↦ hvNotD (huv ▸ huD))
        _ = D.card * d₂ := by rw [Finset.sum_const, smul_eq_mul]
        _ = d₂ * D.card := Nat.mul_comm _ _
        _ ≤ d₂ * ((B.card - 1) / (q + 1)) := Nat.mul_le_mul_left d₂ hDle
        _ ≤ q := hCond
    have hZeroImpossible : ∀ T ∈ 𝒢, Disjoint T S → (T \ insert v D).card ≠ 0 := by
      intro T hT hTS h0
      have hSubIns : T ⊆ insert v D :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
      have h2 : 2 ≤ (T \ D).card := hInv.2.2.2.2 T hT hTS
      have hSubV : T \ D ⊆ {v} := fun x hx ↦ by
        obtain ⟨hxT, hxD⟩ := Finset.mem_sdiff.mp hx
        exact (Finset.mem_insert.mp (hSubIns hxT)).elim Finset.mem_singleton.mpr
          (fun h ↦ absurd h hxD)
      have hLe1 : (T \ D).card ≤ 1 := (Finset.card_le_card hSubV).trans_eq (Finset.card_singleton v)
      omega
    by_cases hUle : U'.card ≤ q
    · refine ⟨U', Finset.Subset.rfl, (min_eq_right hUle).symm, ?_⟩
      have hEnd : B \ (insert v D ∪ (S ∪ U')) = ∅ := by
        ext x; simp only [U', Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty,
          iff_false, not_and, not_or]; tauto
      have hDisj'' : Disjoint (insert v D) (S ∪ U') := Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_insert_left.mpr ⟨hvNotS, hDisj⟩,
          Finset.disjoint_left.mpr fun x hxD hxU ↦
            (Finset.mem_sdiff.mp hxU).2 (Finset.mem_union_left _ hxD)⟩
      refine ⟨Finset.insert_subset_iff.mpr ⟨hvB, hDB⟩,
        Finset.union_subset hSB (fun x hx ↦ (Finset.mem_sdiff.mp hx).1), hDisj'',
        Or.inr hEnd, fun T hT hTSQ ↦ ?_⟩
      have hTS : Disjoint T S := hTSQ.mono_right Finset.subset_union_left
      have hTQ : Disjoint T U' := hTSQ.mono_right Finset.subset_union_right
      by_contra hLt2
      have h1 : (T \ insert v D).card = 1 := by
        have hNe0 := hZeroImpossible T hT hTS
        omega
      obtain ⟨w, hwTD⟩ := Finset.card_eq_one.mp h1
      have hwMem : w ∈ T \ insert v D := hwTD ▸ Finset.mem_singleton_self w
      have hwT := (Finset.mem_sdiff.mp hwMem).1
      have hwTh : w ∈ Threats :=
        Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, hTS, h1⟩, hwMem⟩
      exact Finset.disjoint_left.mp hTQ hwT (hThreatsSub hwTh)
    · have hqLt : q < U'.card := Nat.lt_of_not_ge hUle
      obtain ⟨Q, hThQ, hQsub, hQcard⟩ :=
        exists_superset_subset_card_eq hThreatsSub hThreatsCard (le_of_lt hqLt)
      have hQdisjS : Disjoint Q S := Finset.disjoint_left.mpr fun x hxQ hxS ↦
        (Finset.mem_sdiff.mp (hQsub hxQ)).2 (Finset.mem_union_right _ hxS)
      have hQdisjD : Disjoint Q (insert v D) := Finset.disjoint_left.mpr fun x hxQ hxD ↦
        (Finset.mem_sdiff.mp (hQsub hxQ)).2 (Finset.mem_union_left _ hxD)
      have hSQcard : (S ∪ Q).card = q * (insert v D).card := by
        rw [Finset.card_union_of_disjoint hQdisjS.symm, Finset.card_insert_of_notMem hvNotD,
          hScard, hQcard]
        ring
      refine ⟨Q, hQsub, hQcard.trans (min_eq_left (le_of_lt hqLt)).symm, ?_⟩
      refine ⟨Finset.insert_subset_iff.mpr ⟨hvB, hDB⟩,
        Finset.union_subset hSB (hQsub.trans Finset.sdiff_subset),
        Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_insert_left.mpr ⟨hvNotS, hDisj⟩, hQdisjD.symm⟩,
        Or.inl hSQcard, fun T hT hTSQ ↦ ?_⟩
      have hTS : Disjoint T S := hTSQ.mono_right Finset.subset_union_left
      have hTQ : Disjoint T Q := hTSQ.mono_right Finset.subset_union_right
      by_contra hLt2
      have h1 : (T \ insert v D).card = 1 := by
        have hNe0 := hZeroImpossible T hT hTS
        omega
      obtain ⟨w, hwTD⟩ := Finset.card_eq_one.mp h1
      have hwMem : w ∈ T \ insert v D := hwTD ▸ Finset.mem_singleton_self w
      have hwT := (Finset.mem_sdiff.mp hwMem).1
      have hwTh : w ∈ Threats :=
        Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, hTS, h1⟩, hwMem⟩
      exact Finset.disjoint_left.mp hTQ hwT (hThQ hwTh)

/-- Helper arithmetic implication for KRSS pair-degree criterion: `d₂ * n < (q + 1)^2` implies
`d₂ * ((n - 1) / (q + 1)) ≤ q`. -/
private lemma pairDegree_cond_of_mul_lt_sq_succ {d₂ n q : ℕ} (hLt : d₂ * n < (q + 1) ^ 2) :
    d₂ * ((n - 1) / (q + 1)) ≤ q := by
  by_cases hd0 : d₂ = 0
  · simp [hd0]
  · by_cases hn0 : n = 0
    · simp [hn0]
    · have hdPos : 0 < d₂ := Nat.pos_of_ne_zero hd0
      have hk : q + 1 ≤ d₂ * (q / d₂ + 1) := by
        have hMod : q % d₂ < d₂ := Nat.mod_lt q hdPos
        have hDiv : d₂ * (q / d₂) + q % d₂ = q := Nat.div_add_mod q d₂
        nlinarith
      have hProdLt : d₂ * (n - 1) < d₂ * ((q / d₂ + 1) * (q + 1)) := by
        calc d₂ * (n - 1) < d₂ * n := Nat.mul_lt_mul_of_pos_left (by omega) hdPos
          _ < (q + 1) ^ 2 := hLt
          _ = (q + 1) * (q + 1) := sq (q + 1)
          _ ≤ d₂ * (q / d₂ + 1) * (q + 1) := Nat.mul_le_mul_right (q + 1) hk
          _ = d₂ * ((q / d₂ + 1) * (q + 1)) := Nat.mul_assoc _ _ _
      have hSubLt : n - 1 < (q / d₂ + 1) * (q + 1) := Nat.lt_of_mul_lt_mul_left hProdLt
      have hDivLe : (n - 1) / (q + 1) ≤ q / d₂ := by
        have h1 : (n - 1) / (q + 1) < q / d₂ + 1 :=
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        omega
      calc d₂ * ((n - 1) / (q + 1)) ≤ d₂ * (q / d₂) := Nat.mul_le_mul_left d₂ hDivLe
        _ ≤ q := Nat.mul_div_le q d₂

/-- **KRSS Pair-Degree Breaker-Win Criterion (`d₂ * |B| < (q + 1)^2` form)**: whenever
`d₂ * B.card < (q + 1)^2` (`1 ≤ q`), Breaker wins the `(1, q)`-game. -/
theorem breakerWinsBiased_of_pairDegree_mul_lt_sq_succ {q d₂ : ℕ} (hq : 1 ≤ q)
    {B : Finset X} {ℱ : Set (Finset X)} {𝒢 : Finset (Finset X)}
    (hSub : ∀ T ∈ 𝒢, T ⊆ B) (hCard : ∀ T ∈ 𝒢, 3 ≤ T.card)
    (hCov : ℱ ⊆ {D : Finset X | ∃ T ∈ 𝒢, T ⊆ D})
    (hPair : ∀ u v : X, u ≠ v → (𝒢.filter fun T ↦ u ∈ T ∧ v ∈ T).card ≤ d₂)
    (hCond : d₂ * B.card < (q + 1) ^ 2) :
    BreakerWinsBiased 1 q B ℱ :=
  breakerWinsBiased_of_pairDegree hq hSub hCard hCov hPair
    (pairDegree_cond_of_mul_lt_sq_succ hCond)

/-- **KRSS Pair-Degree Breaker-Win Criterion (`d₂ * |B| ≤ q * (q + 1)` form)**: whenever
`d₂ * B.card ≤ q * (q + 1)` (`1 ≤ q`), Breaker wins the `(1, q)`-game. -/
theorem breakerWinsBiased_of_pairDegree_mul_succ {q d₂ : ℕ} (hq : 1 ≤ q)
    {B : Finset X} {ℱ : Set (Finset X)} {𝒢 : Finset (Finset X)}
    (hSub : ∀ T ∈ 𝒢, T ⊆ B) (hCard : ∀ T ∈ 𝒢, 3 ≤ T.card)
    (hCov : ℱ ⊆ {D : Finset X | ∃ T ∈ 𝒢, T ⊆ D})
    (hPair : ∀ u v : X, u ≠ v → (𝒢.filter fun T ↦ u ∈ T ∧ v ∈ T).card ≤ d₂)
    (hCond : d₂ * B.card ≤ q * (q + 1)) :
    BreakerWinsBiased 1 q B ℱ :=
  breakerWinsBiased_of_pairDegree_mul_lt_sq_succ hq hSub hCard hCov hPair
    (hCond.trans_lt (by nlinarith))

/-- **KRSS Pair-Degree Breaker-Win Criterion (quadratic real form)**: whenever
`(d₂ : ℝ) * B.card ≤ (q : ℝ)^2` (`1 ≤ q`), Breaker wins the `(1, q)`-game. -/
theorem breakerWinsBiased_of_pairDegree_sq {q d₂ : ℕ} (hq : 1 ≤ q)
    {B : Finset X} {ℱ : Set (Finset X)} {𝒢 : Finset (Finset X)}
    (hSub : ∀ T ∈ 𝒢, T ⊆ B) (hCard : ∀ T ∈ 𝒢, 3 ≤ T.card)
    (hCov : ℱ ⊆ {D : Finset X | ∃ T ∈ 𝒢, T ⊆ D})
    (hPair : ∀ u v : X, u ≠ v → (𝒢.filter fun T ↦ u ∈ T ∧ v ∈ T).card ≤ d₂)
    (hCond : (d₂ : ℝ) * (B.card : ℝ) ≤ (q : ℝ) ^ 2) :
    BreakerWinsBiased 1 q B ℱ := by
  have hNat : d₂ * B.card ≤ q * (q + 1) := by
    have hNatSq : d₂ * B.card ≤ q ^ 2 := by exact_mod_cast hCond
    exact hNatSq.trans (by rw [sq]; exact Nat.mul_le_mul_left q (Nat.le_succ q))
  exact breakerWinsBiased_of_pairDegree_mul_succ hq hSub hCard hCov hPair hNat

end ClassicalCriteria

/-! ### Finite Criterion Witnesses -/

section CriterionWitnesses

/-- Positive Erdős–Selfridge witness on `Fin 4`: for the single `3`-element winning set
`{0, 1, 2}`, the potential sum `(1/2)^3 = 1/8 < 1/2` gives `BreakerWinsBiased 1 1` and hence
`thresholdBias = 1`. -/
theorem exists_erdosSelfridge_fin_four_witness :
    ∃ (B : Finset (Fin 4)) (ℱ : Set (Finset (Fin 4))),
      IsUpperSet ℱ ∧ BreakerWinsBiased 1 1 B ℱ ∧ thresholdBias B ℱ = 1 := by
  let 𝒢 : Finset (Finset (Fin 4)) := {({0, 1, 2} : Finset (Fin 4))}
  let ℱ : Set (Finset (Fin 4)) := {D : Finset (Fin 4) | ∃ T ∈ 𝒢, T ⊆ D}
  have hUpper : IsUpperSet ℱ := fun _ _ hSub ⟨T, hT, hTD⟩ ↦ ⟨T, hT, hTD.trans hSub⟩
  have hSum : (∑ T ∈ 𝒢, ((((1 : ℕ) : ℝ) + 1)⁻¹) ^ T.card) < (((1 : ℕ) : ℝ) + 1)⁻¹ := by
    simp [𝒢]
    norm_num
  have hBreaker : BreakerWinsBiased 1 1 Finset.univ ℱ :=
    breakerWinsBiased_of_sum_lt (fun _ h ↦ h) hSum
  have hThresh : thresholdBias Finset.univ ℱ = 1 :=
    le_antisymm (thresholdBias_le_of_breakerWinsBiased le_rfl hBreaker)
      (one_le_thresholdBias Finset.univ ℱ)
  exact ⟨Finset.univ, ℱ, hUpper, hBreaker, hThresh⟩

/-- Positive pair-degree witness on `Fin 3`: for the full `3`-uniform family `{{0, 1, 2}}`
(`d₂ = 1`, `|B| = 3`), KRSS pair-degree criterion yields `BreakerWinsBiased 1 1` (`1 * 2 / 2 = 1`)
and Beck's Maker-win condition fails since `1 * 8 ≤ 1 * 3 * 1 * 8`. -/
theorem exists_pairDegree_fin_three_witness :
    ∃ (B : Finset (Fin 3)) (ℱ : Set (Finset (Fin 3))),
      IsUpperSet ℱ ∧ BreakerWinsBiased 1 1 B ℱ ∧ thresholdBias B ℱ = 1 := by
  let 𝒢 : Finset (Finset (Fin 3)) := {({0, 1, 2} : Finset (Fin 3))}
  let ℱ : Set (Finset (Fin 3)) := {D : Finset (Fin 3) | ∃ T ∈ 𝒢, T ⊆ D}
  have hUpper : IsUpperSet ℱ := fun _ _ hSub ⟨T, hT, hTD⟩ ↦ ⟨T, hT, hTD.trans hSub⟩
  have hBreaker : BreakerWinsBiased 1 1 Finset.univ ℱ :=
    breakerWinsBiased_of_pairDegree (d₂ := 1) le_rfl
      (fun _ _ _ hx ↦ Finset.mem_univ _)
      (fun T hT ↦ by
        obtain rfl : T = ({0, 1, 2} : Finset (Fin 3)) := Finset.mem_singleton.mp hT
        decide)
      (fun _ h ↦ h)
      (fun u v _ ↦ by
        calc (𝒢.filter fun T ↦ u ∈ T ∧ v ∈ T).card ≤ 𝒢.card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          _ = 1 := Finset.card_singleton _)
      (by decide)
  have hThresh : thresholdBias Finset.univ ℱ = 1 :=
    le_antisymm (thresholdBias_le_of_breakerWinsBiased le_rfl hBreaker)
      (one_le_thresholdBias Finset.univ ℱ)
  exact ⟨Finset.univ, ℱ, hUpper, hBreaker, hThresh⟩

end CriterionWitnesses

end Combinatorics
