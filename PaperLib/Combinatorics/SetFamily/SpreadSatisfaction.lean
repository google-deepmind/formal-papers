module

public import PaperLib.Combinatorics.BooleanFunction.SpreadThreshold

import PaperLib.Combinatorics.BooleanFunction.ParkPham
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log

/-!
# Spread Satisfaction and Pairwise Disjointness via $p$-Biased Measures

This module develops two fundamental probabilistic combinatorics tools connecting $p$-biased
product measures, pairwise disjointness, and spread set families on a finite ground type
`X : Type u` under standard Lean axioms:

1. **ALWZ disjointness criterion**
   (`BooleanFunction.exists_pairwise_disjoint_of_pBiasedMeasure_gt`):
   if $\emptyset \notin \mathcal{F}$ and $\mu_{1/r}(\langle \mathcal{F} \rangle) > 1 - 1/r$, then
   $\mathcal{F}$ contains $r$ pairwise disjoint sets, accompanied by sharpness witnesses
   (`BooleanFunction.not_exists_pairwise_disjoint_singleton_empty` and
   `BooleanFunction.not_exists_pairwise_disjoint_dictator_half`).
2. **Rao's spread-satisfaction theorem** (`BooleanFunction.rao_spread_measure_satisfaction`):
   there exists an absolute constant $C > 1$ such that whenever every $S \in \mathcal{F}$ has
   $|S| \le n$ ($n \ge 1$), $\alpha, \beta \in (0, 1/2)$, and $\langle \mathcal{F} \rangle$
   supports an $\alpha / (C \log(n / \beta))$-spread probability measure, one has
   $\mu_\alpha(\langle \mathcal{F} \rangle) > 1 - \beta$. This achieves the additive-logarithm
   $\log(n / \beta)$ dependence via an amplified fragment-halving induction, together with
   specializations to uniform spread families (`BooleanFunction.rao_spread_family_satisfaction`)
   and general nonnegative weighted spread families
   (`BooleanFunction.isSpreadMeasure_of_weighted_spread`,
   `BooleanFunction.rao_weighted_spread_satisfaction`).

## Main declarations

- `BooleanFunction.exists_pairwise_disjoint_of_pBiasedMeasure_gt`
- `BooleanFunction.not_exists_pairwise_disjoint_singleton_empty`
- `BooleanFunction.not_exists_pairwise_disjoint_dictator_half`
- `BooleanFunction.rao_spread_measure_satisfaction`
- `BooleanFunction.isSpreadMeasure_of_weighted_spread`
- `BooleanFunction.rao_weighted_spread_satisfaction`
- `BooleanFunction.rao_spread_family_satisfaction`

## References

* Jeremy Chizewer, *On Restricted Intersections and the Sunflower Problem*, arXiv:2307.01374
  (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace BooleanFunction

/-! ### Pairwise Disjointness from $p$-Biased Satisfaction -/

section DisjointFromSatisfaction

private def colorFiber {X : Type*} [Fintype X] {r : ℕ} (c : X → Fin r) (i : Fin r) : Finset X :=
  Finset.univ.filter fun x ↦ c x = i

private lemma card_colorings_fiber_eq {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}
    (i : Fin r) (A : Finset X) :
    ((Finset.univ : Finset (X → Fin r)).filter fun c ↦ colorFiber c i = A).card =
      (r - 1) ^ (Fintype.card X - A.card) := by
  let e : {c : X → Fin r // colorFiber c i = A} ≃ ({x : X // x ∉ A} → {j : Fin r // j ≠ i}) :=
    { toFun := fun c x ↦ ⟨c.val x.val, fun hEq ↦ by
        have hxF : x.val ∈ colorFiber c.val i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
        rw [c.property] at hxF
        exact x.property hxF⟩
      invFun := fun g ↦ ⟨fun x ↦ if hx : x ∈ A then i else (g ⟨x, hx⟩).val, by
        ext x
        simp only [colorFiber, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx : x ∈ A
        · simp [hx]
        · simp [hx, (g ⟨x, hx⟩).property]⟩
      left_inv := fun c ↦ by
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ A
        · simp only [hx, ↓reduceDIte]
          have hMem : x ∈ colorFiber c.val i := c.property.symm ▸ hx
          exact (Finset.mem_filter.mp hMem).2.symm
        · simp [hx]
      right_inv := fun g ↦ by
        funext x
        apply Subtype.ext
        simp [x.property] }
  have hL : ((Finset.univ : Finset (X → Fin r)).filter fun c ↦ colorFiber c i = A).card =
      Fintype.card {c : X → Fin r // colorFiber c i = A} := by rw [Fintype.card_subtype]
  have hCardJ : Fintype.card {j : Fin r // j ≠ i} = r - 1 := by
    rw [Fintype.card_subtype,
      show (Finset.univ : Finset (Fin r)).filter (· ≠ i) = Finset.univ.erase i by
        ext j; simp [Finset.mem_erase],
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hCardX : Fintype.card {x : X // x ∉ A} = Fintype.card X - A.card := by
    rw [Fintype.card_subtype,
      show (Finset.univ : Finset X).filter (· ∉ A) = Aᶜ by ext x; simp, Finset.card_compl]
  rw [hL, Fintype.card_congr e, Fintype.card_fun, hCardJ, hCardX]

private lemma card_colorings_fiber_eq_pBiasedWeight {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}
    (hr : 1 ≤ r) (i : Fin r) (A : Finset X) :
    (((Finset.univ : Finset (X → Fin r)).filter fun c ↦ colorFiber c i = A).card : ℝ) =
      (r : ℝ) ^ Fintype.card X * pBiasedWeight (1 / (r : ℝ)) A := by
  have hrPos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrNe : (r : ℝ) ≠ 0 := hrPos.ne'
  rw [card_colorings_fiber_eq i A, pBiasedWeight_def]
  push_cast
  have hSub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
  have hOneSub : (1 : ℝ) - 1 / (r : ℝ) = ((r : ℝ) - 1) / (r : ℝ) := by field_simp
  have hPow : (r : ℝ) ^ Fintype.card X =
      (r : ℝ) ^ A.card * (r : ℝ) ^ (Fintype.card X - A.card) := by
    rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_univ A)]
  rw [hSub, hOneSub, hPow, one_div, inv_pow, div_pow]
  field_simp

private lemma card_colorings_fiber_mem {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}
    (hr : 1 ≤ r) (i : Fin r) (𝒢 : Set (Finset X)) [DecidablePred (· ∈ 𝒢)] :
    (((Finset.univ : Finset (X → Fin r)).filter fun c ↦ colorFiber c i ∈ 𝒢).card : ℝ) =
      (r : ℝ) ^ Fintype.card X * pBiasedMeasure (1 / (r : ℝ)) 𝒢 := by
  have hPart :
      ∑ c : X → Fin r, (if colorFiber c i ∈ 𝒢 then (1 : ℝ) else 0) =
        ∑ A : Finset X,
          ∑ c ∈ (Finset.univ : Finset (X → Fin r)).filter (fun c ↦ colorFiber c i = A),
            if colorFiber c i ∈ 𝒢 then (1 : ℝ) else 0 :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
  have hLHS :
      (((Finset.univ : Finset (X → Fin r)).filter fun c ↦ colorFiber c i ∈ 𝒢).card : ℝ) =
        ∑ c : X → Fin r, if colorFiber c i ∈ 𝒢 then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hLHS, hPart, pBiasedMeasure_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hCongr :
      ∑ c ∈ (Finset.univ : Finset (X → Fin r)).filter (fun c ↦ colorFiber c i = A),
          (if colorFiber c i ∈ 𝒢 then (1 : ℝ) else 0) =
        ∑ _c ∈ (Finset.univ : Finset (X → Fin r)).filter (fun c ↦ colorFiber c i = A),
          if A ∈ 𝒢 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]
  rw [hCongr, Finset.sum_const, nsmul_eq_mul]
  by_cases hA : A ∈ 𝒢
  · simp only [hA, ↓reduceIte, mul_one]
    exact card_colorings_fiber_eq_pBiasedWeight hr i A
  · simp [hA]

/-- **ALWZ disjointness criterion**: if $\emptyset \notin \mathcal{F}$ and
$\mu_{1/r}(\langle \mathcal{F} \rangle) > 1 - 1/r$, then $\mathcal{F}$ contains $r$ pairwise
disjoint sets. -/
theorem exists_pairwise_disjoint_of_pBiasedMeasure_gt {X : Type*} [Fintype X]
    {ℱ : Finset (Finset X)} {r : ℕ} (hEmpty : ∅ ∉ ℱ)
    (hSat : 1 - (1 : ℝ) / (r : ℝ) < pBiasedMeasure (1 / (r : ℝ)) (upperClosureFamily ℱ)) :
    ∃ 𝒮 ⊆ ℱ, 𝒮.card = r ∧ (𝒮 : Set (Finset X)).Pairwise Disjoint := by
  classical
  rcases r with _ | r
  · exact ⟨∅, Finset.empty_subset ℱ, rfl, by simp⟩
  · rcases r with _ | r
    · norm_num at hSat
      split_ifs at hSat with hEx
      · obtain ⟨S, hS⟩ := hEx
        exact ⟨{S}, Finset.singleton_subset_iff.mpr hS, Finset.card_singleton S, by simp⟩
      · linarith
    · set m : ℕ := r + 2
      have hmPos : 1 ≤ m := by omega
      have hmRPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hPowPos : (0 : ℝ) < (m : ℝ) ^ Fintype.card X := pow_pos hmRPos _
      let bad : Fin m → Finset (X → Fin m) := fun i ↦
        (Finset.univ : Finset (X → Fin m)).filter fun c ↦ colorFiber c i ∉ upperClosureFamily ℱ
      have hBadCard : ∀ i : Fin m, ((bad i).card : ℝ) < (m : ℝ) ^ Fintype.card X / (m : ℝ) := by
        intro i
        have hEq := card_colorings_fiber_mem hmPos i (upperClosureFamily ℱ)ᶜ
        have hBadEq : bad i =
            (Finset.univ : Finset (X → Fin m)).filter
              fun c ↦ colorFiber c i ∈ (upperClosureFamily ℱ)ᶜ := rfl
        rw [hBadEq, hEq, pBiasedMeasure_compl, div_eq_mul_inv]
        have hLt : 1 - pBiasedMeasure (1 / (m : ℝ)) (upperClosureFamily ℱ) < (m : ℝ)⁻¹ := by
          linarith [show (m : ℝ)⁻¹ = 1 / (m : ℝ) from (one_div _).symm]
        exact mul_lt_mul_of_pos_left hLt hPowPos
      have hUnionLt : ((Finset.univ.biUnion bad).card : ℝ) < (m : ℝ) ^ Fintype.card X := by
        have hCardLe : ((Finset.univ.biUnion bad).card : ℝ) ≤ ∑ i : Fin m, ((bad i).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have hSumLt : ∑ i : Fin m, ((bad i).card : ℝ) <
            ∑ _i : Fin m, (m : ℝ) ^ Fintype.card X / (m : ℝ) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            fun i _ ↦ hBadCard i
        have hRHS :
            ∑ _i : Fin m, (m : ℝ) ^ Fintype.card X / (m : ℝ) = (m : ℝ) ^ Fintype.card X := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
        linarith
      have hSubNe : Finset.univ.biUnion bad ≠ (Finset.univ : Finset (X → Fin m)) := fun hEq ↦ by
        rw [hEq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hUnionLt
        exact lt_irrefl _ hUnionLt
      have hExists : ∃ c : X → Fin m, c ∉ Finset.univ.biUnion bad := by
        by_contra hAll; push Not at hAll
        exact hSubNe (Finset.eq_univ_iff_forall.mpr hAll)
      obtain ⟨c, hc⟩ := hExists
      have hAllSat : ∀ i : Fin m, colorFiber c i ∈ upperClosureFamily ℱ := fun i ↦ by
        by_contra hNot
        exact hc (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ c, hNot⟩⟩)
      choose S hSMem hSSub using fun i : Fin m ↦ mem_upperClosureFamily_iff.mp (hAllSat i)
      have hDisjS : ∀ i j : Fin m, i ≠ j → Disjoint (S i) (S j) := fun i j hij ↦
        (Finset.disjoint_left.mpr fun x hxi hxj ↦
          hij ((Finset.mem_filter.mp hxi).2.symm.trans (Finset.mem_filter.mp hxj).2)).mono
          (hSSub i) (hSSub j)
      have hInj : Function.Injective S := fun i j hEq ↦ by
        by_contra hij
        have hE : S i = ∅ := Finset.bot_eq_empty ▸ disjoint_self.mp (hEq ▸ hDisjS i j hij)
        exact hEmpty (hE ▸ hSMem i)
      refine ⟨Finset.univ.image S, fun A hA ↦ ?_, ?_, fun A hA B hB hAB ↦ ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; exact hSMem i
      · rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
        exact hDisjS i j (fun hij ↦ hAB (congrArg S hij))

/-- Sharpness witness for `exists_pairwise_disjoint_of_pBiasedMeasure_gt`: the hypothesis
$\emptyset \notin \mathcal{F}$ cannot be omitted. -/
theorem not_exists_pairwise_disjoint_singleton_empty :
    let ℱ : Finset (Finset (Fin 1)) := {∅}
    1 - (1 : ℝ) / ((2 : ℕ) : ℝ) < pBiasedMeasure (1 / ((2 : ℕ) : ℝ)) (upperClosureFamily ℱ) ∧
      ¬ ∃ 𝒮 ⊆ ℱ, 𝒮.card = 2 ∧ (𝒮 : Set (Finset (Fin 1))).Pairwise Disjoint := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have hUp : upperClosureFamily ({∅} : Finset (Finset (Fin 1))) = Set.univ := by
      ext A
      simp [mem_upperClosureFamily_iff]
    rw [hUp, pBiasedMeasure_univ]
    norm_num
  · rintro ⟨𝒮, hSub, hCard, _⟩
    have hLe : 𝒮.card ≤ ({∅} : Finset (Finset (Fin 1))).card := Finset.card_le_card hSub
    rw [hCard, Finset.card_singleton] at hLe
    omega

/-- Sharpness witness for `exists_pairwise_disjoint_of_pBiasedMeasure_gt`: the strict inequality
$1 - 1/r < \mu_{1/r}(\langle \mathcal{F} \rangle)$ cannot be weakened to $\le$ at $r = 2$. -/
theorem not_exists_pairwise_disjoint_dictator_half :
    let ℱ : Finset (Finset (Fin 1)) := {{0}}
    ∅ ∉ ℱ ∧
      1 - (1 : ℝ) / ((2 : ℕ) : ℝ) = pBiasedMeasure (1 / ((2 : ℕ) : ℝ)) (upperClosureFamily ℱ) ∧
      ¬ ∃ 𝒮 ⊆ ℱ, 𝒮.card = 2 ∧ (𝒮 : Set (Finset (Fin 1))).Pairwise Disjoint := by
  dsimp only
  refine ⟨by decide, ?_, ?_⟩
  · have hUp : upperClosureFamily ({{(0 : Fin 1)}} : Finset (Finset (Fin 1))) =
        principalUpper ({(0 : Fin 1)} : Finset (Fin 1)) := by
      ext A
      simp [mem_upperClosureFamily_iff, mem_principalUpper_iff]
    rw [hUp, pBiasedMeasure_principalUpper]
    norm_num
  · rintro ⟨𝒮, hSub, hCard, _⟩
    have hLe : 𝒮.card ≤ ({{(0 : Fin 1)}} : Finset (Finset (Fin 1))).card :=
      Finset.card_le_card hSub
    rw [hCard, Finset.card_singleton] at hLe
    omega

end DisjointFromSatisfaction

/-! ### Rao's Spread-Satisfaction Theorem via Amplified Fragment Halving -/

section RaoSpreadSatisfaction

private def raoCanonMember {X : Type*} (ℋ : Finset (Finset X)) (Z : Finset X) : Finset X :=
  by classical exact if h : ∃ S ∈ ℋ, S ⊆ Z then h.choose else ∅

private lemma raoCanonMember_mem {X : Type*} {ℋ : Finset (Finset X)} {Z : Finset X}
    (h : ∃ S ∈ ℋ, S ⊆ Z) : raoCanonMember ℋ Z ∈ ℋ := by
  classical simp only [raoCanonMember, h, ↓reduceDIte]; exact h.choose_spec.1

private lemma raoCanonMember_subset {X : Type*} {ℋ : Finset (Finset X)} {Z : Finset X}
    (h : ∃ S ∈ ℋ, S ⊆ Z) : raoCanonMember ℋ Z ⊆ Z := by
  classical simp only [raoCanonMember, h, ↓reduceDIte]; exact h.choose_spec.2

private lemma exists_isSpreadMeasure_support_of_upperClosure {X : Type*} [Fintype X] [DecidableEq X]
    {q : ℝ} {ℱ : Finset (Finset X)} {μ : Finset X → ℝ}
    (hμ : IsSpreadMeasure q (upperClosureFamily ℱ) μ) :
    ∃ ν : Finset X → ℝ, IsSpreadMeasure q (ℱ : Set (Finset X)) ν := by
  classical
  obtain ⟨hq0, hμ0, hSupp, hTot, hSpread⟩ := hμ
  let ν : Finset X → ℝ := fun S ↦
    ∑ A : Finset X, if A ∈ upperClosureFamily ℱ ∧ raoCanonMember ℱ A = S then μ A else 0
  refine ⟨ν, hq0, fun S ↦ Finset.sum_nonneg fun A _ ↦ by split_ifs; exacts [hμ0 A, le_rfl],
    ?_, ?_, ?_⟩
  · intro S hSNot
    refine Finset.sum_eq_zero fun A _ ↦ ?_
    split_ifs with h
    · exact absurd (h.2 ▸ raoCanonMember_mem (mem_upperClosureFamily_iff.mp h.1)) hSNot
    · rfl
  · simp only [ν]
    rw [Finset.sum_comm]
    calc ∑ A : Finset X, ∑ S : Finset X,
            (if A ∈ upperClosureFamily ℱ ∧ raoCanonMember ℱ A = S then μ A else 0)
          = ∑ A : Finset X, μ A := by
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            by_cases hA : A ∈ upperClosureFamily ℱ
            · simp [hA]
            · simp [hA, hSupp A hA]
      _ = 1 := hTot
  · intro T
    have hEq : (∑ S : Finset X with T ⊆ S, ν S) =
        ∑ A : Finset X, if A ∈ upperClosureFamily ℱ ∧ T ⊆ raoCanonMember ℱ A then μ A else 0 := by
      rw [Finset.sum_filter]
      simp only [ν]
      calc ∑ S : Finset X, (if T ⊆ S then
              ∑ A : Finset X,
                (if A ∈ upperClosureFamily ℱ ∧ raoCanonMember ℱ A = S then μ A else 0)
              else 0)
            = ∑ S : Finset X, ∑ A : Finset X,
                if T ⊆ S ∧ A ∈ upperClosureFamily ℱ ∧ raoCanonMember ℱ A = S then μ A else 0 := by
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              by_cases hTS : T ⊆ S
              · simp [hTS]
              · simp [hTS]
        _ = ∑ A : Finset X, ∑ S : Finset X,
              if T ⊆ S ∧ A ∈ upperClosureFamily ℱ ∧ raoCanonMember ℱ A = S then μ A else 0 :=
            Finset.sum_comm
        _ = ∑ A : Finset X,
              if A ∈ upperClosureFamily ℱ ∧ T ⊆ raoCanonMember ℱ A then μ A else 0 := by
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            by_cases hA : A ∈ upperClosureFamily ℱ
            · by_cases hT : T ⊆ raoCanonMember ℱ A
              · rw [Finset.sum_eq_single (raoCanonMember ℱ A)]
                · simp [hA, hT]
                · intro S _ hNe; simp [Ne.symm hNe]
                · intro hAbs; exact absurd (Finset.mem_univ _) hAbs
              · simp only [hA, hT, and_false, ↓reduceIte]
                refine Finset.sum_eq_zero fun S _ ↦ ?_
                split_ifs with h
                · exact absurd (h.2.2 ▸ h.1) hT
                · rfl
            · simp [hA]
    rw [hEq]
    calc ∑ A : Finset X,
            (if A ∈ upperClosureFamily ℱ ∧ T ⊆ raoCanonMember ℱ A then μ A else 0)
          ≤ ∑ A : Finset X, if T ⊆ A then μ A else 0 := Finset.sum_le_sum fun A _ ↦ by
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd
                (h1.2.trans (raoCanonMember_subset (mem_upperClosureFamily_iff.mp h1.1))) h2
            · exact hμ0 A
            · exact le_rfl
      _ = ∑ A : Finset X with T ⊆ A, μ A := (Finset.sum_filter _ _).symm
      _ ≤ q ^ T.card := hSpread T

private lemma isSpreadMeasure_mono_q {X : Type*} [Fintype X] [DecidableEq X]
    {q₁ q₂ : ℝ} {ℱ : Set (Finset X)} {ν : Finset X → ℝ} (hLe : q₁ ≤ q₂)
    (hν : IsSpreadMeasure q₁ ℱ ν) : IsSpreadMeasure q₂ ℱ ν := by
  obtain ⟨hq1, hν0, hSupp, hTot, hSp⟩ := hν
  exact ⟨hq1.trans hLe, hν0, hSupp, hTot, fun S ↦
    (hSp S).trans (pow_le_pow_left₀ hq1 hLe S.card)⟩

private def deltaSeq (k : ℕ) : ℝ := (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ k

private lemma deltaSeq_pos (k : ℕ) : 0 < deltaSeq k := by dsimp only [deltaSeq]; positivity

private lemma deltaSeq_le_eighth (k : ℕ) : deltaSeq k ≤ 1 / 8 := by
  dsimp only [deltaSeq]
  have hPow : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private lemma one_sub_deltaSeq_pos (k : ℕ) : 0 < 1 - deltaSeq k := by
  linarith [deltaSeq_le_eighth k]

private lemma one_sub_deltaSeq_le_one (k : ℕ) : 1 - deltaSeq k ≤ 1 := by linarith [deltaSeq_pos k]

private def prodFactor (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (1 - deltaSeq i)

private lemma prodFactor_zero : prodFactor 0 = 1 := by simp [prodFactor]

private lemma prodFactor_succ (k : ℕ) : prodFactor (k + 1) = prodFactor k * (1 - deltaSeq k) := by
  simp [prodFactor, Finset.prod_range_succ]

private lemma prodFactor_le_one (k : ℕ) : prodFactor k ≤ 1 := by
  induction k with
  | zero => simp [prodFactor]
  | succ k ih =>
    rw [prodFactor_succ]
    have hNonneg : 0 ≤ 1 - deltaSeq k := (one_sub_deltaSeq_pos k).le
    have hLe : 1 - deltaSeq k ≤ 1 := one_sub_deltaSeq_le_one k
    nlinarith [show 0 ≤ prodFactor k from Finset.prod_nonneg fun i _ ↦ (one_sub_deltaSeq_pos i).le]

private lemma half_add_half_pow_le_prodFactor (k : ℕ) :
    (1 / 2 : ℝ) + (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k ≤ prodFactor k := by
  induction k with
  | zero => rw [prodFactor_zero]; norm_num
  | succ k ih =>
    rw [prodFactor_succ]
    have hMul := mul_le_mul_of_nonneg_right ih (one_sub_deltaSeq_pos k).le
    have hPowNonneg : 0 ≤ (3 / 4 : ℝ) ^ k := by positivity
    have hPowLe : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hStep : (1 / 2 : ℝ) + (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (k + 1) ≤
        ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k) * (1 - deltaSeq k) := by
      dsimp only [deltaSeq]; rw [pow_succ]; nlinarith
    exact hStep.trans hMul

private lemma half_lt_prodFactor (k : ℕ) : (1 / 2 : ℝ) < prodFactor k := by
  have hPow : 0 < (3 / 4 : ℝ) ^ k := by positivity
  linarith [half_add_half_pow_le_prodFactor k]

private def raoBadFragments {X : Type*} [Fintype X] [DecidableEq X]
    (ℋ : Finset (Finset X)) (k : ℕ) (W : Finset X) : Finset (Finset X) :=
  by classical
  exact Finset.univ.filter fun T ↦
    Disjoint W T ∧ 2 ^ k ≤ T.card ∧ (∃ S ∈ ℋ, S ⊆ W ∪ T) ∧
      T = raoCanonMember ℋ (W ∪ T) \ W

private def goodSets {X : Type*} [DecidableEq X]
    (ℋ : Finset (Finset X)) (k : ℕ) (W : Finset X) : Finset (Finset X) :=
  by classical
  exact ℋ.filter fun S ↦ ∃ S' ∈ ℋ, S' \ W ⊆ S \ W ∧ (S' \ W).card ≤ 2 ^ k - 1

private lemma goodSets_mono {X : Type*} [DecidableEq X]
    (ℋ : Finset (Finset X)) (k : ℕ) {W₁ W₂ : Finset X} (hW : W₁ ⊆ W₂) :
    goodSets ℋ k W₁ ⊆ goodSets ℋ k W₂ := by
  classical
  intro S hS
  simp only [goodSets, Finset.mem_filter] at hS ⊢
  obtain ⟨hSℋ, S', hS'ℋ, hSub, hCard⟩ := hS
  refine ⟨hSℋ, S', hS'ℋ, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxS', hxW2⟩ := Finset.mem_sdiff.mp hx
    have hxW1 : x ∉ W₁ := fun h ↦ hxW2 (hW h)
    have hxS : x ∈ S := (Finset.mem_sdiff.mp (hSub (Finset.mem_sdiff.mpr ⟨hxS', hxW1⟩))).1
    exact Finset.mem_sdiff.mpr ⟨hxS, hxW2⟩
  · exact (Finset.card_le_card (Finset.sdiff_subset_sdiff subset_rfl hW)).trans hCard

private lemma exists_badFragment_of_not_goodSet {X : Type*} [Fintype X] [DecidableEq X]
    (ℋ : Finset (Finset X)) (k : ℕ) (W : Finset X) {S : Finset X}
    (hS : S ∈ ℋ \ goodSets ℋ k W) :
    ∃ T ∈ raoBadFragments ℋ k W, T ⊆ S := by
  classical
  obtain ⟨hSℋ, hSNot⟩ := Finset.mem_sdiff.mp hS
  let ℱS : Finset (Finset X) := (ℋ.filter fun S' ↦ S' ⊆ W ∪ S).image (· \ W)
  have hNe : ℱS.Nonempty :=
    ⟨S \ W, Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hSℋ, Finset.subset_union_right⟩, rfl⟩⟩
  obtain ⟨T, hTMem, hTMin⟩ := Finset.exists_min_image ℱS Finset.card hNe
  obtain ⟨S', hS'Filt, rfl⟩ := Finset.mem_image.mp hTMem
  obtain ⟨hS'ℋ, hS'Sub⟩ := Finset.mem_filter.mp hS'Filt
  have hSdiffSub : S' \ W ⊆ S \ W := fun x hx ↦ by
    obtain ⟨hxS', hxW⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp (hS'Sub hxS')).resolve_left hxW, hxW⟩
  have hTSubS : S' \ W ⊆ S := hSdiffSub.trans Finset.sdiff_subset
  have hNotSmall : ¬ (S' \ W).card ≤ 2 ^ k - 1 := fun hSmall ↦ by
    apply hSNot
    simp only [goodSets, Finset.mem_filter]
    exact ⟨hSℋ, S', hS'ℋ, hSdiffSub, hSmall⟩
  have hCardGe : 2 ^ k ≤ (S' \ W).card := by
    have hOne : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hZ : ∃ R ∈ ℋ, R ⊆ W ∪ (S' \ W) := ⟨S', hS'ℋ, fun x hx ↦ by
    by_cases hxW : x ∈ W
    · exact Finset.mem_union_left _ hxW
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxW⟩)⟩
  have hCanonEq : S' \ W = raoCanonMember ℋ (W ∪ (S' \ W)) \ W := by
    set Sstar := raoCanonMember ℋ (W ∪ (S' \ W))
    have hSstarℋ : Sstar ∈ ℋ := raoCanonMember_mem hZ
    have hSstarSub : Sstar ⊆ W ∪ (S' \ W) := raoCanonMember_subset hZ
    have hSubT : Sstar \ W ⊆ S' \ W := fun x hx ↦ by
      obtain ⟨hxSt, hxW⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp (hSstarSub hxSt)).resolve_left hxW
    have hSstarInℱ : Sstar \ W ∈ ℱS :=
      Finset.mem_image.mpr ⟨Sstar, Finset.mem_filter.mpr ⟨hSstarℋ,
        hSstarSub.trans (Finset.union_subset_union_right hTSubS)⟩, rfl⟩
    exact (Finset.eq_of_subset_of_card_le hSubT (hTMin _ hSstarInℱ)).symm
  refine ⟨S' \ W, ?_, hTSubS⟩
  simp only [raoBadFragments, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨Finset.disjoint_sdiff, hCardGe, hZ, hCanonEq⟩

private lemma sum_badSets_le_sum_badFragments {X : Type*} [Fintype X] [DecidableEq X]
    {q' : ℝ} {ℋ : Finset (Finset X)} {ν : Finset X → ℝ}
    (hν : IsSpreadMeasure q' (ℋ : Set (Finset X)) ν) (k : ℕ) (W : Finset X) :
    (∑ S ∈ ℋ \ goodSets ℋ k W, ν S) ≤ ∑ T ∈ raoBadFragments ℋ k W, q' ^ T.card := by
  classical
  obtain ⟨_, hν0, _, _, hSpread⟩ := hν
  set B : Finset (Finset X) := ℋ \ goodSets ℋ k W
  have hStep1 : (∑ S ∈ B, ν S) ≤
      ∑ S ∈ B, ν S * ∑ T ∈ raoBadFragments ℋ k W, if T ⊆ S then (1 : ℝ) else 0 := by
    refine Finset.sum_le_sum fun S hS ↦ ?_
    obtain ⟨T₀, hT₀Mem, hT₀Sub⟩ := exists_badFragment_of_not_goodSet ℋ k W hS
    have hOneLe : (1 : ℝ) ≤ ∑ T ∈ raoBadFragments ℋ k W, if T ⊆ S then (1 : ℝ) else 0 := by
      have hTerm := Finset.single_le_sum (s := raoBadFragments ℋ k W)
        (f := fun T ↦ if T ⊆ S then (1 : ℝ) else 0)
        (fun T _ ↦ by split_ifs <;> norm_num) hT₀Mem
      simpa [hT₀Sub] using hTerm
    simpa using mul_le_mul_of_nonneg_left hOneLe (hν0 S)
  have hStep2 :
      (∑ S ∈ B, ν S * ∑ T ∈ raoBadFragments ℋ k W, if T ⊆ S then (1 : ℝ) else 0) =
        ∑ T ∈ raoBadFragments ℋ k W, ∑ S ∈ B, if T ⊆ S then ν S else 0 := by
    simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
  have hStep3 :
      (∑ T ∈ raoBadFragments ℋ k W, ∑ S ∈ B, if T ⊆ S then ν S else 0) ≤
        ∑ T ∈ raoBadFragments ℋ k W, q' ^ T.card := by
    refine Finset.sum_le_sum fun T _ ↦ ?_
    have hSub : (∑ S ∈ B, if T ⊆ S then ν S else 0) ≤
        ∑ S : Finset X, if T ⊆ S then ν S else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun S _ _ ↦ by
        split_ifs; exacts [hν0 S, le_rfl]
    conv_rhs at hSub => rw [← Finset.sum_filter]
    exact hSub.trans (hSpread T)
  exact hStep1.trans (hStep2 ▸ hStep3)

private lemma rao_pBiasedWeight_mul_pow_le_union {X : Type*} [Fintype X] [DecidableEq X]
    {q' pStar : ℝ} (hq : 0 < q') (hp : pStar ∈ Set.Ioc (0 : ℝ) 1)
    {W T : Finset X} (hDisj : Disjoint W T) :
    pBiasedWeight pStar W * q' ^ T.card ≤ pBiasedWeight pStar (W ∪ T) * (q' / pStar) ^ T.card := by
  have hCardU : (W ∪ T).card = W.card + T.card := Finset.card_union_of_disjoint hDisj
  have hLeUniv : (W ∪ T).card ≤ Fintype.card X := Finset.card_le_univ _
  have hSub : Fintype.card X - W.card = (Fintype.card X - (W ∪ T).card) + T.card := by omega
  have hqEq : q' ^ T.card = pStar ^ T.card * (q' / pStar) ^ T.card := by
    rw [← mul_pow, mul_div_cancel₀ q' hp.1.ne']
  have hEq : pBiasedWeight pStar W * q' ^ T.card =
      pBiasedWeight pStar (W ∪ T) * (1 - pStar) ^ T.card * (q' / pStar) ^ T.card := by
    rw [pBiasedWeight_def, pBiasedWeight_def, hSub, hCardU, hqEq, pow_add, pow_add]
    ring
  rw [hEq]
  have hPowLe : (1 - pStar) ^ T.card ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1])
  have hWNonneg : 0 ≤ pBiasedWeight pStar (W ∪ T) := pBiasedWeight_nonneg ⟨hp.1.le, hp.2⟩ (W ∪ T)
  have hRatioNonneg : 0 ≤ (q' / pStar) ^ T.card := pow_nonneg (div_nonneg hq.le hp.1.le) _
  calc pBiasedWeight pStar (W ∪ T) * (1 - pStar) ^ T.card * (q' / pStar) ^ T.card
        ≤ pBiasedWeight pStar (W ∪ T) * 1 * (q' / pStar) ^ T.card := by gcongr
    _ = pBiasedWeight pStar (W ∪ T) * (q' / pStar) ^ T.card := by ring

private lemma two_pow_pred_mul_inv_sixtyfour_pow_eq (k : ℕ) :
    (2 : ℝ) ^ (2 ^ (k + 1) - 1) * (1 / 64 : ℝ) ^ (2 ^ k) =
      (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (2 ^ k) := by
  have hPowPos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have hMul2 : (2 : ℝ) * ((2 : ℝ) ^ (2 ^ (k + 1) - 1) * (1 / 64 : ℝ) ^ (2 ^ k)) =
      (1 / 16 : ℝ) ^ (2 ^ k) := by
    calc (2 : ℝ) * ((2 : ℝ) ^ (2 ^ (k + 1) - 1) * (1 / 64 : ℝ) ^ (2 ^ k))
          = (2 : ℝ) ^ (2 ^ (k + 1) - 1 + 1) * (1 / 64 : ℝ) ^ (2 ^ k) := by
            rw [pow_succ']; ring
      _ = (2 : ℝ) ^ (2 * 2 ^ k) * (1 / 64 : ℝ) ^ (2 ^ k) := by
            rw [Nat.sub_add_cancel hPowPos, pow_succ']
      _ = ((2 : ℝ) ^ 2 * (1 / 64 : ℝ)) ^ (2 ^ k) := by rw [pow_mul, ← mul_pow]
      _ = (1 / 16 : ℝ) ^ (2 ^ k) := by norm_num
  linarith

private lemma sum_pBiasedWeight_raoBadFragments_le {X : Type*} [Fintype X] [DecidableEq X]
    {q' pStar : ℝ} (hq : 0 < q') (hp : pStar ∈ Set.Ioc (0 : ℝ) 1) (h64 : 64 * q' ≤ pStar)
    (k : ℕ) (ℋ : Finset (Finset X)) (hCard : ∀ S ∈ ℋ, S.card ≤ 2 ^ (k + 1) - 1) :
    ∑ W : Finset X, pBiasedWeight pStar W * (∑ T ∈ raoBadFragments ℋ k W, q' ^ T.card) ≤
      (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (2 ^ k) := by
  classical
  let P : Finset (Finset X × Finset X) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.2 ∈ raoBadFragments ℋ k p.1
  let Q : Finset (Finset X × Finset X) :=
    (Finset.univ ×ˢ Finset.univ).filter fun y ↦
      (∃ S ∈ ℋ, S ⊆ y.1) ∧ y.2 ⊆ raoCanonMember ℋ y.1 ∧ 2 ^ k ≤ y.2.card
  let Φ : Finset X × Finset X → Finset X × Finset X := fun p ↦ (p.1 ∪ p.2, p.2)
  have hInj : Set.InjOn Φ (P : Set (Finset X × Finset X)) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
    simp only [raoBadFragments, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨hU, hT⟩ := Prod.mk.inj hEq
    refine Prod.ext ?_ hT
    calc p₁.1 = (p₁.1 ∪ p₁.2) \ p₁.2 := (Finset.union_sdiff_cancel_right h1.1).symm
      _ = (p₂.1 ∪ p₂.2) \ p₂.2 := by rw [hU, hT]
      _ = p₂.1 := Finset.union_sdiff_cancel_right h2.1
  have hImgSub : P.image Φ ⊆ Q := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    have hBad := (Finset.mem_filter.mp hp).2
    simp only [raoBadFragments, Finset.mem_filter, Finset.mem_univ, true_and] at hBad
    obtain ⟨_, hGe, hZ, hEqT⟩ := hBad
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hZ, ?_, hGe⟩
    rw [hEqT]
    exact Finset.sdiff_subset
  have hRatio : q' / pStar ≤ 1 / 64 := by
    rw [div_le_div_iff₀ hp.1 (by norm_num : (0 : ℝ) < 64)]
    linarith
  have hSum1 :
      ∑ W : Finset X, pBiasedWeight pStar W * (∑ T ∈ raoBadFragments ℋ k W, q' ^ T.card) =
        ∑ p ∈ P, pBiasedWeight pStar p.1 * q' ^ p.2.card := by
    simp_rw [Finset.mul_sum]
    simp only [P, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hSum2 : ∑ p ∈ P, pBiasedWeight pStar p.1 * q' ^ p.2.card ≤
      ∑ p ∈ P, pBiasedWeight pStar (Φ p).1 * (q' / pStar) ^ (Φ p).2.card := by
    refine Finset.sum_le_sum fun p hpP ↦ ?_
    have hBad := (Finset.mem_filter.mp hpP).2
    simp only [raoBadFragments, Finset.mem_filter, Finset.mem_univ, true_and] at hBad
    exact rao_pBiasedWeight_mul_pow_le_union hq hp hBad.1
  have hSum3 : ∑ p ∈ P, pBiasedWeight pStar (Φ p).1 * (q' / pStar) ^ (Φ p).2.card ≤
      ∑ y ∈ Q, pBiasedWeight pStar y.1 * (q' / pStar) ^ y.2.card := by
    rw [← Finset.sum_image (f := fun y : Finset X × Finset X ↦
      pBiasedWeight pStar y.1 * (q' / pStar) ^ y.2.card) hInj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hImgSub fun y _ _ ↦
      mul_nonneg (pBiasedWeight_nonneg ⟨hp.1.le, hp.2⟩ y.1)
        (pow_nonneg (div_nonneg hq.le hp.1.le) _)
  have hSum4 : ∑ y ∈ Q, pBiasedWeight pStar y.1 * (q' / pStar) ^ y.2.card ≤
      ∑ Z : Finset X, pBiasedWeight pStar Z * ((1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (2 ^ k)) := by
    simp only [Q, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_le_sum fun Z _ ↦ ?_
    have hWNonneg : 0 ≤ pBiasedWeight pStar Z := pBiasedWeight_nonneg ⟨hp.1.le, hp.2⟩ Z
    by_cases hZ : ∃ S ∈ ℋ, S ⊆ Z
    · have hSCard : (raoCanonMember ℋ Z).card ≤ 2 ^ (k + 1) - 1 :=
        hCard _ (raoCanonMember_mem hZ)
      have hTerm : ∀ T : Finset X,
          (if (∃ S ∈ ℋ, S ⊆ Z) ∧ T ⊆ raoCanonMember ℋ Z ∧ 2 ^ k ≤ T.card then
              pBiasedWeight pStar Z * (q' / pStar) ^ T.card else 0) ≤
            if T ∈ (raoCanonMember ℋ Z).powerset then
              pBiasedWeight pStar Z * (1 / 64 : ℝ) ^ (2 ^ k) else 0 := fun T ↦ by
        by_cases hT : T ⊆ raoCanonMember ℋ Z
        · have hMemP : T ∈ (raoCanonMember ℋ Z).powerset := Finset.mem_powerset.mpr hT
          simp only [hZ, hT, hMemP, true_and, ↓reduceIte]
          by_cases hGe : 2 ^ k ≤ T.card
          · simp only [hGe, ↓reduceIte]
            refine mul_le_mul_of_nonneg_left ?_ hWNonneg
            calc (q' / pStar) ^ T.card ≤ (1 / 64 : ℝ) ^ T.card :=
                  pow_le_pow_left₀ (div_nonneg hq.le hp.1.le) hRatio T.card
              _ ≤ (1 / 64 : ℝ) ^ (2 ^ k) :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hGe
          · simp only [hGe, ↓reduceIte]; positivity
        · have hNotMemP : T ∉ (raoCanonMember ℋ Z).powerset := by
            simpa [Finset.mem_powerset] using hT
          simp [hT, hNotMemP]
      calc ∑ T : Finset X,
              (if (∃ S ∈ ℋ, S ⊆ Z) ∧ T ⊆ raoCanonMember ℋ Z ∧ 2 ^ k ≤ T.card then
                pBiasedWeight pStar Z * (q' / pStar) ^ T.card else 0)
            ≤ ∑ T : Finset X, (if T ∈ (raoCanonMember ℋ Z).powerset then
                pBiasedWeight pStar Z * (1 / 64 : ℝ) ^ (2 ^ k) else 0) :=
              Finset.sum_le_sum fun T _ ↦ hTerm T
        _ = ((raoCanonMember ℋ Z).powerset.card : ℝ) *
              (pBiasedWeight pStar Z * (1 / 64 : ℝ) ^ (2 ^ k)) := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul]
        _ = pBiasedWeight pStar Z *
              ((2 : ℝ) ^ (raoCanonMember ℋ Z).card * (1 / 64 : ℝ) ^ (2 ^ k)) := by
              rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]; ring
        _ ≤ pBiasedWeight pStar Z *
              ((2 : ℝ) ^ (2 ^ (k + 1) - 1) * (1 / 64 : ℝ) ^ (2 ^ k)) := by
              gcongr; exact one_le_two
        _ = pBiasedWeight pStar Z * ((1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (2 ^ k)) := by
              rw [two_pow_pred_mul_inv_sixtyfour_pow_eq k]
    · simp only [hZ, false_and, ↓reduceIte, Finset.sum_const_zero]
      positivity
  calc ∑ W : Finset X, pBiasedWeight pStar W * (∑ T ∈ raoBadFragments ℋ k W, q' ^ T.card)
        ≤ ∑ Z : Finset X, pBiasedWeight pStar Z * ((1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (2 ^ k)) :=
          hSum1 ▸ (hSum2.trans (hSum3.trans hSum4))
    _ = (∑ Z : Finset X, pBiasedWeight pStar Z) * ((1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (2 ^ k)) :=
          (Finset.sum_mul ..).symm
    _ = (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (2 ^ k) := by rw [sum_pBiasedWeight_eq_one, one_mul]

private def goodEvent {X : Type*} [DecidableEq X]
    (ℋ : Finset (Finset X)) (ν : Finset X → ℝ) (k : ℕ) : Set (Finset X) :=
  {W : Finset X | ∑ S ∈ ℋ \ goodSets ℋ k W, ν S ≤ deltaSeq k}

private lemma isUpperSet_goodEvent {X : Type*} [DecidableEq X]
    {ℋ : Finset (Finset X)} {ν : Finset X → ℝ} (hν0 : ∀ S, 0 ≤ ν S) (k : ℕ) :
    IsUpperSet (goodEvent ℋ ν k) := by
  intro W₁ W₂ hW hMem
  have hSub : ℋ \ goodSets ℋ k W₂ ⊆ ℋ \ goodSets ℋ k W₁ :=
    Finset.sdiff_subset_sdiff subset_rfl (goodSets_mono ℋ k hW)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hSub fun S _ _ ↦ hν0 S).trans hMem

private lemma add_two_le_three_mul_two_pow (k : ℕ) : k + 2 ≤ 3 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

private lemma markov_factor_le (k : ℕ) :
    ((1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (2 ^ k)) / deltaSeq k ≤ (1 / 2 : ℝ) ^ (2 ^ k) := by
  have hEq : ((1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (2 ^ k)) / deltaSeq k =
      4 * (4 / 3 : ℝ) ^ k * (1 / 16 : ℝ) ^ (2 ^ k) := by
    dsimp only [deltaSeq]
    rw [div_pow (3 : ℝ) 4 k, div_pow (4 : ℝ) 3 k]
    have h3 : (3 : ℝ) ^ k ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    ring
  rw [hEq]
  have hPow1 : (4 / 3 : ℝ) ^ k ≤ (2 : ℝ) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hPow2 : (4 : ℝ) * (2 : ℝ) ^ k ≤ (8 : ℝ) ^ (2 ^ k) := by
    calc (4 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 2) := by rw [pow_add]; norm_num; ring
      _ ≤ (2 : ℝ) ^ (3 * 2 ^ k) := pow_le_pow_right₀ one_le_two (add_two_le_three_mul_two_pow k)
      _ = (8 : ℝ) ^ (2 ^ k) := by rw [pow_mul]; norm_num
  have hEight : (4 : ℝ) * (4 / 3 : ℝ) ^ k ≤ (8 : ℝ) ^ (2 ^ k) :=
    (mul_le_mul_of_nonneg_left hPow1 (by norm_num)).trans hPow2
  calc 4 * (4 / 3 : ℝ) ^ k * (1 / 16 : ℝ) ^ (2 ^ k)
        ≤ (8 : ℝ) ^ (2 ^ k) * (1 / 16 : ℝ) ^ (2 ^ k) :=
          mul_le_mul_of_nonneg_right hEight (by positivity)
    _ = ((8 : ℝ) * (1 / 16 : ℝ)) ^ (2 ^ k) := (mul_pow ..).symm
    _ = (1 / 2 : ℝ) ^ (2 ^ k) := by norm_num

private lemma pBiasedMeasure_compl_goodEvent_le {X : Type*} [Fintype X] [DecidableEq X]
    {q' pStar : ℝ} (hq : 0 < q') (hp : pStar ∈ Set.Ioc (0 : ℝ) 1) (h64 : 64 * q' ≤ pStar)
    (k : ℕ) {ℋ : Finset (Finset X)} (hCard : ∀ S ∈ ℋ, S.card ≤ 2 ^ (k + 1) - 1)
    {ν : Finset X → ℝ} (hν : IsSpreadMeasure q' (ℋ : Set (Finset X)) ν) :
    pBiasedMeasure pStar (goodEvent ℋ ν k)ᶜ ≤ (1 / 2 : ℝ) ^ (2 ^ k) := by
  classical
  have hδPos : 0 < deltaSeq k := deltaSeq_pos k
  have hpIcc : pStar ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2⟩
  have hMarkov : deltaSeq k * pBiasedMeasure pStar (goodEvent ℋ ν k)ᶜ ≤
      ∑ W : Finset X, pBiasedWeight pStar W * (∑ S ∈ ℋ \ goodSets ℋ k W, ν S) := by
    rw [pBiasedMeasure_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun W _ ↦ ?_
    have hW := pBiasedWeight_nonneg hpIcc W
    by_cases hMem : W ∈ (goodEvent ℋ ν k)ᶜ
    · simp only [hMem, ↓reduceIte]
      have hGt : deltaSeq k < ∑ S ∈ ℋ \ goodSets ℋ k W, ν S := by
        simpa [goodEvent, Set.mem_compl_iff, not_le] using hMem
      nlinarith
    · simp only [hMem, ↓reduceIte, mul_zero]
      exact mul_nonneg hW (Finset.sum_nonneg fun S _ ↦ hν.2.1 S)
  have hAvg : ∑ W : Finset X, pBiasedWeight pStar W * (∑ S ∈ ℋ \ goodSets ℋ k W, ν S) ≤
      (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (2 ^ k) := by
    calc ∑ W : Finset X, pBiasedWeight pStar W * (∑ S ∈ ℋ \ goodSets ℋ k W, ν S)
          ≤ ∑ W : Finset X, pBiasedWeight pStar W * (∑ T ∈ raoBadFragments ℋ k W, q' ^ T.card) :=
            Finset.sum_le_sum fun W _ ↦
              mul_le_mul_of_nonneg_left (sum_badSets_le_sum_badFragments hν k W)
                (pBiasedWeight_nonneg hpIcc W)
      _ ≤ (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (2 ^ k) :=
            sum_pBiasedWeight_raoBadFragments_le hq hp h64 k ℋ hCard
  have hDiv : pBiasedMeasure pStar (goodEvent ℋ ν k)ᶜ ≤
      ((1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (2 ^ k)) / deltaSeq k :=
    (le_div_iff₀' hδPos).mpr (hMarkov.trans hAvg)
  exact hDiv.trans (markov_factor_le k)

private def rSeq (β : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil (((k : ℝ) + 2 + Real.log (1 / β) / Real.log 2) / (2 : ℝ) ^ k)

private def pStep (pStar β : ℝ) (k : ℕ) : ℝ :=
  1 - (1 - pStar) ^ rSeq β k

private def cumProb (pStar β : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => pStep pStar β k + cumProb pStar β k - pStep pStar β k * cumProb pStar β k

private lemma pStep_mem_Icc {pStar : ℝ} (hp : pStar ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) (k : ℕ) :
    pStep pStar β k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1])),
    sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hp.2) _)⟩

private lemma pStep_le_mul {pStar : ℝ} (hp : pStar ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) (k : ℕ) :
    pStep pStar β k ≤ (rSeq β k : ℝ) * pStar := by
  dsimp only [pStep]
  generalize rSeq β k = m
  induction m with
  | zero => simp
  | succ m ih =>
    have hPowLe : (1 - pStar) ^ m ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1])
    push_cast
    rw [pow_succ]
    nlinarith [hp.1]

private lemma cumProb_mem_Icc {pStar : ℝ} (hp : pStar ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) (k : ℕ) :
    cumProb pStar β k ∈ Set.Icc (0 : ℝ) 1 := by
  induction k with
  | zero => simp [cumProb]
  | succ k ih =>
    have hps := pStep_mem_Icc hp β k
    have hEq : cumProb pStar β (k + 1) = 1 - (1 - pStep pStar β k) * (1 - cumProb pStar β k) := by
      simp only [cumProb]; ring
    rw [hEq]
    have h1 : 0 ≤ 1 - pStep pStar β k := sub_nonneg.mpr hps.2
    have h2 : 0 ≤ 1 - cumProb pStar β k := sub_nonneg.mpr ih.2
    have h3 : 1 - pStep pStar β k ≤ 1 := by linarith [hps.1]
    have h4 : 1 - cumProb pStar β k ≤ 1 := by linarith [ih.1]
    exact ⟨sub_nonneg.mpr (by nlinarith), sub_le_self 1 (mul_nonneg h1 h2)⟩

private lemma cumProb_le_sum_pStep {pStar : ℝ} (hp : pStar ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) (k : ℕ) :
    cumProb pStar β k ≤ ∑ j ∈ Finset.range k, pStep pStar β j := by
  induction k with
  | zero => simp [cumProb]
  | succ k ih =>
    rw [Finset.sum_range_succ, cumProb]
    have hps := (pStep_mem_Icc hp β k).1
    have hcp := (cumProb_mem_Icc hp β k).1
    nlinarith

private lemma half_pow_mul_rSeq_le {β : ℝ} (hβPos : 0 < β) (k : ℕ) :
    ((1 / 2 : ℝ) ^ (2 ^ k)) ^ rSeq β k ≤ β * (1 / 2 : ℝ) ^ (k + 2) := by
  have hLog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hCeil : ((k : ℝ) + 2 + Real.log (1 / β) / Real.log 2) / (2 : ℝ) ^ k ≤ (rSeq β k : ℝ) :=
    Nat.le_ceil _
  have hMul : (k : ℝ) + 2 + Real.log (1 / β) / Real.log 2 ≤
      ((2 ^ k * rSeq β k : ℕ) : ℝ) := by
    have h := (div_le_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ k by positivity)).mp hCeil
    push_cast
    linarith
  have hHalfExp : ∀ m : ℕ, (1 / 2 : ℝ) ^ m = Real.exp (- (m : ℝ) * Real.log 2) := fun m ↦ by
    rw [show - (m : ℝ) * Real.log 2 = (m : ℝ) * (- Real.log 2) by ring,
      Real.exp_natCast_mul, Real.exp_neg, Real.exp_log zero_lt_two, one_div]
  rw [← pow_mul, hHalfExp (2 ^ k * rSeq β k)]
  have hRHS : β * (1 / 2 : ℝ) ^ (k + 2) =
      Real.exp (- ((k : ℝ) + 2 + Real.log (1 / β) / Real.log 2) * Real.log 2) := by
    have hArg : - ((k : ℝ) + 2 + Real.log (1 / β) / Real.log 2) * Real.log 2 =
        Real.log β + (- ((k + 2 : ℕ) : ℝ) * Real.log 2) := by
      rw [one_div, Real.log_inv]
      push_cast
      field_simp
      ring
    rw [hArg, Real.exp_add, Real.exp_log hβPos, ← hHalfExp (k + 2)]
  rw [hRHS]
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma one_sub_pBiasedMeasure_pStep_goodEvent_le {X : Type*} [Fintype X] [DecidableEq X]
    {q' pStar β : ℝ} (hq : 0 < q') (hp : pStar ∈ Set.Ioc (0 : ℝ) 1) (h64 : 64 * q' ≤ pStar)
    (hβPos : 0 < β) (k : ℕ) {ℋ : Finset (Finset X)} (hCard : ∀ S ∈ ℋ, S.card ≤ 2 ^ (k + 1) - 1)
    {ν : Finset X → ℝ} (hν : IsSpreadMeasure q' (ℋ : Set (Finset X)) ν) :
    1 - pBiasedMeasure (pStep pStar β k) (goodEvent ℋ ν k) ≤ β * (1 / 2 : ℝ) ^ (k + 2) := by
  have hpIcc : pStar ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2⟩
  have hUp : IsUpperSet (goodEvent ℋ ν k) := isUpperSet_goodEvent hν.2.1 k
  have hAmp := one_sub_pBiasedMeasure_one_sub_pow_le hUp hpIcc (rSeq β k)
  have hCompl : 1 - pBiasedMeasure pStar (goodEvent ℋ ν k) =
      pBiasedMeasure pStar (goodEvent ℋ ν k)ᶜ := (pBiasedMeasure_compl pStar _).symm
  have hNonneg : 0 ≤ pBiasedMeasure pStar (goodEvent ℋ ν k)ᶜ := pBiasedMeasure_nonneg hpIcc _
  have hBase := pBiasedMeasure_compl_goodEvent_le hq hp h64 k hCard hν
  calc 1 - pBiasedMeasure (pStep pStar β k) (goodEvent ℋ ν k)
        ≤ (pBiasedMeasure pStar (goodEvent ℋ ν k)ᶜ) ^ rSeq β k := hCompl ▸ hAmp
    _ ≤ ((1 / 2 : ℝ) ^ (2 ^ k)) ^ rSeq β k := pow_le_pow_left₀ hNonneg hBase _
    _ ≤ β * (1 / 2 : ℝ) ^ (k + 2) := half_pow_mul_rSeq_le hβPos k

private def shrinkSet {X : Type*} [DecidableEq X]
    (ℋ : Finset (Finset X)) (k : ℕ) (W S : Finset X) : Finset X :=
  by classical
  exact if h : ∃ S' ∈ ℋ, S' \ W ⊆ S \ W ∧ (S' \ W).card ≤ 2 ^ k - 1 then h.choose \ W else ∅

private lemma shrinkSet_spec {X : Type*} [DecidableEq X]
    {ℋ : Finset (Finset X)} {k : ℕ} {W S : Finset X} (hS : S ∈ goodSets ℋ k W) :
    ∃ S' ∈ ℋ, shrinkSet ℋ k W S = S' \ W ∧ S' \ W ⊆ S \ W ∧ (S' \ W).card ≤ 2 ^ k - 1 := by
  classical
  simp only [goodSets, Finset.mem_filter] at hS
  have hEx : ∃ S' ∈ ℋ, S' \ W ⊆ S \ W ∧ (S' \ W).card ≤ 2 ^ k - 1 := hS.2
  refine ⟨hEx.choose, hEx.choose_spec.1, ?_, hEx.choose_spec.2.1, hEx.choose_spec.2.2⟩
  simp only [shrinkSet, hEx, ↓reduceDIte]

private lemma exists_conditioned_family {X : Type*} [Fintype X] [DecidableEq X]
    {q₀ : ℝ} (hq₀ : 0 < q₀) (k : ℕ) {ℋ : Finset (Finset X)}
    {ν : Finset X → ℝ} (hν : IsSpreadMeasure (q₀ * prodFactor (k + 1)) (ℋ : Set (Finset X)) ν)
    {W : Finset X} (hW : W ∈ goodEvent ℋ ν k) :
    ∃ (ℋ' : Finset (Finset X)) (ν' : Finset X → ℝ),
      (∀ U ∈ ℋ', U.card ≤ 2 ^ k - 1) ∧
      IsSpreadMeasure (q₀ * prodFactor k) (ℋ' : Set (Finset X)) ν' ∧
      upperClosureFamily ℋ' ⊆ {A : Finset X | W ∪ A ∈ upperClosureFamily ℋ} := by
  classical
  obtain ⟨_, hν0, hSupp, hTot, hSpread⟩ := hν
  set G : Finset (Finset X) := goodSets ℋ k W
  have hGSub : G ⊆ ℋ := Finset.filter_subset _ ℋ
  have hSumℋ : ∑ S ∈ ℋ, ν S = 1 := by
    rw [← hTot]
    exact Finset.sum_subset (Finset.subset_univ ℋ) fun S _ hNot ↦ hSupp S hNot
  have hSplit : (∑ S ∈ G, ν S) + ∑ S ∈ ℋ \ G, ν S = 1 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hGSub, hSumℋ]
  set Z : ℝ := ∑ S ∈ G, ν S
  have hZGe : 1 - deltaSeq k ≤ Z := by linarith [show ∑ S ∈ ℋ \ G, ν S ≤ deltaSeq k from hW]
  have hZPos : 0 < Z := lt_of_lt_of_le (one_sub_deltaSeq_pos k) hZGe
  let ℋ' : Finset (Finset X) := G.image (shrinkSet ℋ k W)
  let ν' : Finset X → ℝ := fun U ↦ (∑ S ∈ G, if shrinkSet ℋ k W S = U then ν S else 0) / Z
  have hTot' : ∑ U : Finset X, ν' U = 1 := by
    simp only [ν', div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_comm]
    have hInner : (∑ S ∈ G, ∑ U : Finset X, if shrinkSet ℋ k W S = U then ν S else 0) = Z :=
      Finset.sum_congr rfl fun S _ ↦ by simp
    rw [hInner, mul_inv_cancel₀ hZPos.ne']
  refine ⟨ℋ', ν', ?_, ⟨?_, ?_, ?_, hTot', ?_⟩, ?_⟩
  · intro U hU
    obtain ⟨S, hSG, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨_, _, hEq, _, hCard⟩ := shrinkSet_spec hSG
    rw [hEq]; exact hCard
  · exact mul_nonneg hq₀.le (Finset.prod_nonneg fun i _ ↦ (one_sub_deltaSeq_pos i).le)
  · intro U
    exact div_nonneg (Finset.sum_nonneg fun S _ ↦ by split_ifs; exacts [hν0 S, le_rfl]) hZPos.le
  · intro U hUNot
    have hZero : ∑ S ∈ G, (if shrinkSet ℋ k W S = U then ν S else 0) = 0 :=
      Finset.sum_eq_zero fun S hSG ↦ by
        split_ifs with hEq
        · exact absurd (Finset.mem_image.mpr ⟨S, hSG, hEq⟩) hUNot
        · rfl
    simp [ν', hZero]
  · intro T
    by_cases hTEmpty : T = ∅
    · subst hTEmpty
      simp only [Finset.empty_subset, Finset.filter_true, Finset.card_empty, pow_zero]
      exact hTot'.le
    · have hCardPos : 1 ≤ T.card := Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr
        (Finset.ne_empty_iff_nonempty.mp hTEmpty))
      have hLHS : (∑ U : Finset X with T ⊆ U, ν' U) =
          (∑ S ∈ G, if T ⊆ shrinkSet ℋ k W S then ν S else 0) / Z := by
        rw [Finset.sum_filter]
        simp only [ν', div_eq_mul_inv]
        have hFactorZ :
            (∑ U : Finset X, if T ⊆ U then
                (∑ S ∈ G, if shrinkSet ℋ k W S = U then ν S else 0) * Z⁻¹ else 0) =
              (∑ U : Finset X, if T ⊆ U then
                ∑ S ∈ G, (if shrinkSet ℋ k W S = U then ν S else 0) else 0) * Z⁻¹ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun U _ ↦ by by_cases hTU : T ⊆ U <;> simp [hTU]
        rw [hFactorZ]
        congr 1
        calc ∑ U : Finset X, (if T ⊆ U then
                ∑ S ∈ G, (if shrinkSet ℋ k W S = U then ν S else 0) else 0)
              = ∑ U : Finset X, ∑ S ∈ G,
                  if T ⊆ U ∧ shrinkSet ℋ k W S = U then ν S else 0 :=
                Finset.sum_congr rfl fun U _ ↦ by by_cases hTU : T ⊆ U <;> simp [hTU]
          _ = ∑ S ∈ G, ∑ U : Finset X,
                if T ⊆ U ∧ shrinkSet ℋ k W S = U then ν S else 0 := Finset.sum_comm
          _ = ∑ S ∈ G, if T ⊆ shrinkSet ℋ k W S then ν S else 0 := by
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              by_cases hTS : T ⊆ shrinkSet ℋ k W S
              · rw [Finset.sum_eq_single (shrinkSet ℋ k W S)]
                · simp [hTS]
                · intro U _ hNe; simp [Ne.symm hNe]
                · intro hAbs; exact absurd (Finset.mem_univ _) hAbs
              · simp only [hTS, ↓reduceIte]
                refine Finset.sum_eq_zero fun U _ ↦ ?_
                split_ifs with h
                · exact absurd (h.2 ▸ h.1) hTS
                · rfl
      rw [hLHS]
      have hNumLe : (∑ S ∈ G, if T ⊆ shrinkSet ℋ k W S then ν S else 0) ≤
          (q₀ * prodFactor (k + 1)) ^ T.card := by
        have hSub1 : (∑ S ∈ G, if T ⊆ shrinkSet ℋ k W S then ν S else 0) ≤
            ∑ S ∈ G, if T ⊆ S then ν S else 0 := by
          refine Finset.sum_le_sum fun S hSG ↦ ?_
          obtain ⟨_, _, hEq, hSdiffSub, _⟩ := shrinkSet_spec hSG
          have hSubS : shrinkSet ℋ k W S ⊆ S := hEq ▸ hSdiffSub.trans Finset.sdiff_subset
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (h1.trans hSubS) h2
          · exact hν0 S
          · exact le_rfl
        have hSub2 : (∑ S ∈ G, if T ⊆ S then ν S else 0) ≤
            ∑ S : Finset X, if T ⊆ S then ν S else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) fun S _ _ ↦ by
            split_ifs; exacts [hν0 S, le_rfl]
        conv_rhs at hSub2 => rw [← Finset.sum_filter]
        exact (hSub1.trans hSub2).trans (hSpread T)
      have hProdNonneg : 0 ≤ (q₀ * prodFactor (k + 1)) ^ T.card :=
        pow_nonneg (mul_nonneg hq₀.le (by linarith [half_lt_prodFactor (k + 1)])) _
      have hDiv1 : (∑ S ∈ G, if T ⊆ shrinkSet ℋ k W S then ν S else 0) / Z ≤
          (q₀ * prodFactor (k + 1)) ^ T.card / (1 - deltaSeq k) :=
        (div_le_div_of_nonneg_right hNumLe hZPos.le).trans
          (div_le_div_of_nonneg_left hProdNonneg (one_sub_deltaSeq_pos k) hZGe)
      have hFactor : (q₀ * prodFactor (k + 1)) ^ T.card / (1 - deltaSeq k) =
          (q₀ * prodFactor k) ^ T.card * (1 - deltaSeq k) ^ (T.card - 1) := by
        rw [prodFactor_succ, ← mul_assoc, mul_pow]
        have hPow : (1 - deltaSeq k) ^ T.card =
            (1 - deltaSeq k) ^ (T.card - 1) * (1 - deltaSeq k) := by
          conv_lhs => rw [← Nat.sub_add_cancel hCardPos, pow_succ]
        rw [hPow, ← mul_assoc, mul_div_cancel_right₀ _ (one_sub_deltaSeq_pos k).ne']
      have hPowLe1 : (1 - deltaSeq k) ^ (T.card - 1) ≤ 1 :=
        pow_le_one₀ (one_sub_deltaSeq_pos k).le (one_sub_deltaSeq_le_one k)
      have hBaseNonneg : 0 ≤ (q₀ * prodFactor k) ^ T.card :=
        pow_nonneg (mul_nonneg hq₀.le (by linarith [half_lt_prodFactor k])) _
      exact hDiv1.trans (hFactor ▸ by nlinarith)
  · intro A hA
    obtain ⟨U, hUℋ', hUA⟩ := mem_upperClosureFamily_iff.mp hA
    obtain ⟨S, hSG, rfl⟩ := Finset.mem_image.mp hUℋ'
    obtain ⟨S', hS'ℋ, hEq, _, _⟩ := shrinkSet_spec hSG
    refine mem_upperClosureFamily_iff.mpr ⟨S', hS'ℋ, fun x hx ↦ ?_⟩
    by_cases hxW : x ∈ W
    · exact Finset.mem_union_left _ hxW
    · exact Finset.mem_union_right _ (hUA (hEq ▸ Finset.mem_sdiff.mpr ⟨hx, hxW⟩))

private lemma pBiasedMeasure_cumProb_ge {X : Type*} [Fintype X] [DecidableEq X]
    {q₀ β : ℝ} (hq₀ : 0 < q₀) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hpStarLe : 64 * q₀ ≤ 1) :
    ∀ (k : ℕ) (ℋ : Finset (Finset X)) (ν : Finset X → ℝ),
      (∀ S ∈ ℋ, S.card ≤ 2 ^ k - 1) →
      IsSpreadMeasure (q₀ * prodFactor k) (ℋ : Set (Finset X)) ν →
      1 - (β / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ k) ≤
        pBiasedMeasure (cumProb (64 * q₀) β k) (upperClosureFamily ℋ)
  | 0, ℋ, ν, hCard, hν => by
    classical
    have hℋNe : ℋ.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have hZero : ∑ S : Finset X, ν S = 0 :=
        Finset.sum_eq_zero fun S _ ↦ hν.2.2.1 S (by simp [hE])
      linarith [hν.2.2.2.1]
    obtain ⟨S, hS⟩ := hℋNe
    have hSEmpty : S = ∅ := Finset.card_eq_zero.mp (by simpa using hCard S hS)
    have hMem : (∅ : Finset X) ∈ upperClosureFamily ℋ :=
      mem_upperClosureFamily_iff.mpr ⟨∅, hSEmpty ▸ hS, subset_rfl⟩
    simp [cumProb, hMem]
  | k + 1, ℋ, ν, hCard, hν => by
    classical
    set pStar : ℝ := 64 * q₀
    have hpStarIoc : pStar ∈ Set.Ioc (0 : ℝ) 1 := ⟨by dsimp only [pStar]; positivity, hpStarLe⟩
    have hpStarIcc : pStar ∈ Set.Icc (0 : ℝ) 1 := ⟨hpStarIoc.1.le, hpStarIoc.2⟩
    have hq'Pos : 0 < q₀ * prodFactor (k + 1) :=
      mul_pos hq₀ (by linarith [half_lt_prodFactor (k + 1)])
    have h64 : 64 * (q₀ * prodFactor (k + 1)) ≤ pStar := by
      have hLe := prodFactor_le_one (k + 1)
      dsimp only [pStar]
      nlinarith
    have hStepFail :
        1 - pBiasedMeasure (pStep pStar β k) (goodEvent ℋ ν k) ≤ β * (1 / 2 : ℝ) ^ (k + 2) :=
      one_sub_pBiasedMeasure_pStep_goodEvent_le hq'Pos hpStarIoc h64 hβ.1 k hCard hν
    set c : ℝ := 1 - (β / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ k)
    have hcNonneg : 0 ≤ c := by
      have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      have h2 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp only [c]
      nlinarith [hβ.1, hβ.2]
    have hcLeOne : c ≤ 1 := by
      have h2 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp only [c]
      nlinarith [hβ.1]
    have hpsIcc : pStep pStar β k ∈ Set.Icc (0 : ℝ) 1 := pStep_mem_Icc hpStarIcc β k
    have hcpIcc : cumProb pStar β k ∈ Set.Icc (0 : ℝ) 1 := cumProb_mem_Icc hpStarIcc β k
    have hCoupl :
        pBiasedMeasure (cumProb pStar β (k + 1)) (upperClosureFamily ℋ) =
          ∑ W : Finset X, pBiasedWeight (pStep pStar β k) W *
            pBiasedMeasure (cumProb pStar β k) {A : Finset X | W ∪ A ∈ upperClosureFamily ℋ} := by
      simpa only [cumProb] using
        pBiasedMeasure_union_coupling (pStep pStar β k) (cumProb pStar β k) (upperClosureFamily ℋ)
    have hLower :
        pBiasedMeasure (pStep pStar β k) (goodEvent ℋ ν k) * c ≤
          pBiasedMeasure (cumProb pStar β (k + 1)) (upperClosureFamily ℋ) := by
      rw [hCoupl, pBiasedMeasure_def, Finset.sum_mul]
      refine Finset.sum_le_sum fun W _ ↦ ?_
      have hWNonneg := pBiasedWeight_nonneg hpsIcc W
      by_cases hW : W ∈ goodEvent ℋ ν k
      · simp only [hW, ↓reduceIte]
        obtain ⟨ℋ', ν', hCard', hν', hSub'⟩ := exists_conditioned_family hq₀ k hν hW
        have hIH := pBiasedMeasure_cumProb_ge hq₀ hβ hpStarLe k ℋ' ν' hCard' hν'
        have hMono := pBiasedMeasure_mono hcpIcc hSub'
        exact mul_le_mul_of_nonneg_left (hIH.trans hMono) hWNonneg
      · simp only [hW, ↓reduceIte, zero_mul]
        exact mul_nonneg hWNonneg (pBiasedMeasure_nonneg hcpIcc _)
    have hProdGe :
        1 - (β / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ (k + 1)) ≤
          pBiasedMeasure (pStep pStar β k) (goodEvent ℋ ν k) * c := by
      set a : ℝ := pBiasedMeasure (pStep pStar β k) (goodEvent ℋ ν k)
      have haLe : a ≤ 1 := pBiasedMeasure_le_one hpsIcc _
      have hCross : 0 ≤ (1 - a) * (1 - c) :=
        mul_nonneg (sub_nonneg.mpr haLe) (sub_nonneg.mpr hcLeOne)
      have hAlg : (β / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ k) + β * (1 / 2 : ℝ) ^ (k + 2) =
          (β / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, pow_succ]
        ring
      dsimp only [c] at hCross ⊢
      nlinarith
    exact hProdGe.trans hLower

private lemma sum_inv_two_pow_eq (K : ℕ) :
    ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j = 2 * (1 - (1 / 2 : ℝ) ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_add_two_div_two_pow_eq (K : ℕ) :
    ∑ j ∈ Finset.range K, ((j : ℝ) + 2) / (2 : ℝ) ^ j =
      6 - (2 * (K : ℝ) + 6) / (2 : ℝ) ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    have hPowNe : (2 : ℝ) ^ K ≠ 0 := by positivity
    field_simp
    ring

private lemma sum_rSeq_le {n : ℕ} {β : ℝ} (hn : 1 ≤ n) (hβ0 : 0 < β) (hβHalf : β < 1 / 2) :
    ∑ j ∈ Finset.range (Nat.log 2 n + 1), (rSeq β j : ℝ) ≤
      9 * (Real.log ((n : ℝ) / β) / Real.log 2) := by
  set K : ℕ := Nat.log 2 n + 1
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hLogN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hOneDivGt : (2 : ℝ) < 1 / β := by
    rw [lt_div_iff₀ hβ0]
    linarith
  have hLog2LtLogBeta : Real.log 2 < Real.log (1 / β) := Real.log_lt_log zero_lt_two hOneDivGt
  have hLogBetaPos : 0 < Real.log (1 / β) := hLog2Pos.trans hLog2LtLogBeta
  have hLogSplit : Real.log ((n : ℝ) / β) = Real.log (n : ℝ) + Real.log (1 / β) := by
    rw [Real.log_div hnPos.ne' hβ0.ne', one_div, Real.log_inv]
    ring
  have hTermLe : ∀ j : ℕ, (rSeq β j : ℝ) ≤
      ((j : ℝ) + 2) / (2 : ℝ) ^ j +
        (Real.log (1 / β) / Real.log 2) * (1 / 2 : ℝ) ^ j + 1 := fun j ↦ by
    have hArgNonneg : 0 ≤ ((j : ℝ) + 2 + Real.log (1 / β) / Real.log 2) / (2 : ℝ) ^ j := by
      positivity
    have hCeil : (rSeq β j : ℝ) <
        ((j : ℝ) + 2 + Real.log (1 / β) / Real.log 2) / (2 : ℝ) ^ j + 1 :=
      Nat.ceil_lt_add_one hArgNonneg
    have hSplit : ((j : ℝ) + 2 + Real.log (1 / β) / Real.log 2) / (2 : ℝ) ^ j =
        ((j : ℝ) + 2) / (2 : ℝ) ^ j +
          (Real.log (1 / β) / Real.log 2) * (1 / 2 : ℝ) ^ j := by
      rw [add_div, div_eq_mul_inv (Real.log (1 / β) / Real.log 2), ← inv_pow, ← one_div]
    linarith
  have hSumLe : ∑ j ∈ Finset.range K, (rSeq β j : ℝ) ≤
      (∑ j ∈ Finset.range K, ((j : ℝ) + 2) / (2 : ℝ) ^ j) +
        (Real.log (1 / β) / Real.log 2) * (∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j) +
        (K : ℝ) := by
    calc ∑ j ∈ Finset.range K, (rSeq β j : ℝ)
          ≤ ∑ j ∈ Finset.range K, (((j : ℝ) + 2) / (2 : ℝ) ^ j +
              (Real.log (1 / β) / Real.log 2) * (1 / 2 : ℝ) ^ j + 1) :=
            Finset.sum_le_sum fun j _ ↦ hTermLe j
      _ = (∑ j ∈ Finset.range K, ((j : ℝ) + 2) / (2 : ℝ) ^ j) +
            (Real.log (1 / β) / Real.log 2) * (∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j) +
            (K : ℝ) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul, mul_one]
  have hS1 : ∑ j ∈ Finset.range K, ((j : ℝ) + 2) / (2 : ℝ) ^ j ≤ 6 := by
    rw [sum_add_two_div_two_pow_eq]
    have hNonneg : 0 ≤ (2 * (K : ℝ) + 6) / (2 : ℝ) ^ K := by positivity
    linarith
  have hS2 : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [sum_inv_two_pow_eq]
    have hNonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
    linarith
  have hKLe : (K : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by
    have hPowLe : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hLogPow : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h := Real.log_le_log (pow_pos zero_lt_two _) hPowLe
      rwa [Real.log_pow] at h
    have hDiv : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
      (le_div_iff₀ hLog2Pos).mpr hLogPow
    dsimp only [K]
    push_cast
    linarith
  have hOneLe : (1 : ℝ) ≤ Real.log ((n : ℝ) / β) / Real.log 2 := by
    rw [le_div_iff₀ hLog2Pos, one_mul, hLogSplit]
    linarith
  have hBetaNonneg : 0 ≤ Real.log (1 / β) / Real.log 2 := div_nonneg hLogBetaPos.le hLog2Pos.le
  have hSplitDiv : Real.log ((n : ℝ) / β) / Real.log 2 =
      Real.log (n : ℝ) / Real.log 2 + Real.log (1 / β) / Real.log 2 := by
    rw [hLogSplit, add_div]
  have hLogNDivNonneg : 0 ≤ Real.log (n : ℝ) / Real.log 2 := div_nonneg hLogN hLog2Pos.le
  nlinarith

/-- **Rao's spread-satisfaction theorem**: there exists an absolute constant $C > 1$ such that
for any finite family $\mathcal{F}$ of sets of size at most $n \ge 1$ and any
$\alpha, \beta \in (0, 1/2)$, if $\langle \mathcal{F} \rangle$ supports an
$\alpha / (C \log(n / \beta))$-spread probability measure, then
$\mu_\alpha(\langle \mathcal{F} \rangle) > 1 - \beta$. -/
theorem rao_spread_measure_satisfaction.{u} :
    ∃ C : ℝ, 1 < C ∧
      ∀ {X : Type u} [Fintype X] [DecidableEq X] {n : ℕ} {α β : ℝ}
        {ℱ : Finset (Finset X)} {μ : Finset X → ℝ},
        1 ≤ n → 0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
        (∀ S ∈ ℱ, S.card ≤ n) →
        IsSpreadMeasure (α / (C * Real.log ((n : ℝ) / β))) (upperClosureFamily ℱ) μ →
        1 - β < pBiasedMeasure α (upperClosureFamily ℱ) := by
  refine ⟨2500, by norm_num, ?_⟩
  intro X _ _ n α β ℱ μ hn hα0 hαHalf hβ0 hβHalf hCard hSpread
  set C : ℝ := 2500
  set K : ℕ := Nat.log 2 n + 1
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hHalfLeLog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hLog2Pos : 0 < Real.log 2 := by linarith
  have hDivGtTwo : (2 : ℝ) < (n : ℝ) / β := by
    rw [lt_div_iff₀ hβ0]
    have hnGe : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hLogGtLog2 : Real.log 2 < Real.log ((n : ℝ) / β) := Real.log_lt_log zero_lt_two hDivGtTwo
  have hLogPos : 0 < Real.log ((n : ℝ) / β) := hLog2Pos.trans hLogGtLog2
  set q : ℝ := α / (C * Real.log ((n : ℝ) / β))
  have hqPos : 0 < q := div_pos hα0 (mul_pos (by dsimp only [C]; norm_num) hLogPos)
  set q₀ : ℝ := 2 * q
  have hq₀Pos : 0 < q₀ := by dsimp only [q₀]; positivity
  set pStar : ℝ := 64 * q₀
  have hpStarEq : pStar = 128 * α / (C * Real.log ((n : ℝ) / β)) := by
    dsimp only [pStar, q₀, q]; ring
  have hpStarLe1 : pStar ≤ 1 := by
    rw [hpStarEq, div_le_one (mul_pos (by dsimp only [C]; norm_num) hLogPos)]
    dsimp only [C]
    nlinarith
  have hpStarIcc : pStar ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp only [pStar]; positivity, hpStarLe1⟩
  obtain ⟨ν, hν⟩ := exists_isSpreadMeasure_support_of_upperClosure hSpread
  have hqLe : q ≤ q₀ * prodFactor K := by
    have hPf := half_lt_prodFactor K
    dsimp only [q₀]
    nlinarith
  have hνScaled : IsSpreadMeasure (q₀ * prodFactor K) (ℱ : Set (Finset X)) ν :=
    isSpreadMeasure_mono_q hqLe hν
  have hCard2 : ∀ S ∈ ℱ, S.card ≤ 2 ^ K - 1 := fun S hS ↦ by
    have hLt : n < 2 ^ K := Nat.lt_pow_succ_log_self one_lt_two n
    have hSLe := hCard S hS
    omega
  have hInd := pBiasedMeasure_cumProb_ge hq₀Pos ⟨hβ0, by linarith⟩ hpStarLe1 K ℱ ν hCard2 hνScaled
  have hCumLeAlpha : cumProb pStar β K ≤ α := by
    have h1 := cumProb_le_sum_pStep hpStarIcc β K
    have h2 : ∑ j ∈ Finset.range K, pStep pStar β j ≤
        pStar * ∑ j ∈ Finset.range K, (rSeq β j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_comm]
      exact pStep_le_mul hpStarIcc β j
    have h3 : pStar * ∑ j ∈ Finset.range K, (rSeq β j : ℝ) ≤
        pStar * (9 * (Real.log ((n : ℝ) / β) / Real.log 2)) :=
      mul_le_mul_of_nonneg_left (sum_rSeq_le hn hβ0 hβHalf) hpStarIcc.1
    have h4 : pStar * (9 * (Real.log ((n : ℝ) / β) / Real.log 2)) =
        (1152 / (C * Real.log 2)) * α := by
      rw [hpStarEq]
      have hLogNe : Real.log ((n : ℝ) / β) ≠ 0 := hLogPos.ne'
      have hLog2Ne : Real.log 2 ≠ 0 := hLog2Pos.ne'
      field_simp
      ring
    have h5 : (1152 / (C * Real.log 2)) * α ≤ α := by
      have hDen : (1152 : ℝ) ≤ C * Real.log 2 := by dsimp only [C]; linarith
      have hFracLe : 1152 / (C * Real.log 2) ≤ 1 :=
        (div_le_one (mul_pos (by dsimp only [C]; norm_num) hLog2Pos)).mpr hDen
      nlinarith
    exact h1.trans (h2.trans (h3.trans (h4 ▸ h5)))
  have hMono : pBiasedMeasure (cumProb pStar β K) (upperClosureFamily ℱ) ≤
      pBiasedMeasure α (upperClosureFamily ℱ) :=
    monotoneOn_pBiasedMeasure (isUpperSet_upperClosureFamily ℱ)
      (cumProb_mem_Icc hpStarIcc β K) ⟨hα0.le, by linarith⟩ hCumLeAlpha
  have hStrict : 1 - β < 1 - (β / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ K) := by
    have hPowNonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
    nlinarith
  exact hStrict.trans_le (hInd.trans hMono)

/-- Normalizing a nonnegative weight function on $\mathcal{F}$ with positive total weight and
$q$-spread upper-set bounds yields a $q$-spread probability measure supported on
$\langle \mathcal{F} \rangle$. -/
theorem isSpreadMeasure_of_weighted_spread {X : Type*} [Fintype X] [DecidableEq X]
    {q : ℝ} {ℱ : Finset (Finset X)} {w : Finset X → ℝ}
    (hq : 0 ≤ q) (hw : ∀ A ∈ ℱ, 0 ≤ w A) (hTotPos : 0 < ∑ A ∈ ℱ, w A)
    (hSpread : ∀ S : Finset X, (∑ A ∈ ℱ with S ⊆ A, w A) ≤ q ^ S.card * ∑ A ∈ ℱ, w A) :
    IsSpreadMeasure q (upperClosureFamily ℱ)
      (fun A ↦ if A ∈ ℱ then w A / ∑ B ∈ ℱ, w B else 0) := by
  set W : ℝ := ∑ B ∈ ℱ, w B
  refine ⟨hq, ?_, ?_, ?_, ?_⟩
  · intro A
    dsimp only
    split_ifs with hA
    · exact div_nonneg (hw A hA) hTotPos.le
    · exact le_rfl
  · intro A hNot
    have hANot : A ∉ ℱ := fun hA ↦ hNot (mem_upperClosureFamily_iff.mpr ⟨A, hA, subset_rfl⟩)
    simp [hANot]
  · simp only [Finset.sum_ite_mem, Finset.univ_inter, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hTotPos.ne'
  · intro S
    have hFilt : (Finset.univ.filter (fun A : Finset X ↦ S ⊆ A)).filter (· ∈ ℱ) =
        ℱ.filter (fun A ↦ S ⊆ A) := by
      ext A; simp [and_comm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hFilt]
    have hDiv : (∑ A ∈ ℱ with S ⊆ A, w A / W) = (∑ A ∈ ℱ with S ⊆ A, w A) / W := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hDiv, div_le_iff₀ hTotPos]
    exact hSpread S

/-- **Rao's spread-satisfaction theorem for nonnegative weighted families**: if $w$ is a
nonnegative weight function on $\mathcal{F}$ with positive total weight satisfying the
$\alpha / (C \log(n / \beta))$-spread bound, then
$\mu_\alpha(\langle \mathcal{F} \rangle) > 1 - \beta$. -/
theorem rao_weighted_spread_satisfaction.{u} :
    ∃ C : ℝ, 1 < C ∧
      ∀ {X : Type u} [Fintype X] [DecidableEq X] {n : ℕ} {α β : ℝ}
        {ℱ : Finset (Finset X)} {w : Finset X → ℝ},
        1 ≤ n → 0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
        (∀ S ∈ ℱ, S.card ≤ n) →
        (∀ A ∈ ℱ, 0 ≤ w A) → 0 < ∑ A ∈ ℱ, w A →
        (∀ S : Finset X, (∑ A ∈ ℱ with S ⊆ A, w A) ≤
          (α / (C * Real.log ((n : ℝ) / β))) ^ S.card * ∑ A ∈ ℱ, w A) →
        1 - β < pBiasedMeasure α (upperClosureFamily ℱ) := by
  obtain ⟨C, hC, hMain⟩ := rao_spread_measure_satisfaction.{u}
  refine ⟨C, hC, fun {X} _ _ {n α β ℱ w} hn hα0 hαHalf hβ0 hβHalf hCard hw hPos hSp ↦ ?_⟩
  have hLogPos : 0 < Real.log ((n : ℝ) / β) := by
    have hGt : (1 : ℝ) < (n : ℝ) / β := by
      rw [lt_div_iff₀ hβ0]
      have hnGe : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact Real.log_pos hGt
  have hq0 : 0 ≤ α / (C * Real.log ((n : ℝ) / β)) :=
    div_nonneg hα0.le (mul_nonneg (by linarith) hLogPos.le)
  exact hMain hn hα0 hαHalf hβ0 hβHalf hCard
    (isSpreadMeasure_of_weighted_spread hq0 hw hPos hSp)

/-- **Rao's spread-satisfaction theorem for uniform spread families**: if $\mathcal{F}$ is an
$\alpha / (C \log(n / \beta))$-spread family of sets of size at most $n \ge 1$, then
$\mu_\alpha(\langle \mathcal{F} \rangle) > 1 - \beta$. -/
theorem rao_spread_family_satisfaction.{u} :
    ∃ C : ℝ, 1 < C ∧
      ∀ {X : Type u} [Fintype X] [DecidableEq X] {n : ℕ} {α β : ℝ}
        {ℱ : Finset (Finset X)},
        1 ≤ n → 0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
        (∀ S ∈ ℱ, S.card ≤ n) →
        IsSpreadFamily (α / (C * Real.log ((n : ℝ) / β))) ℱ →
        1 - β < pBiasedMeasure α (upperClosureFamily ℱ) := by
  obtain ⟨C, hC, hMain⟩ := rao_spread_measure_satisfaction.{u}
  exact ⟨C, hC, fun hn hα0 hαHalf hβ0 hβHalf hCard hFam ↦
    hMain hn hα0 hαHalf hβ0 hβHalf hCard hFam.isSpreadMeasure_uniform⟩

end RaoSpreadSatisfaction

end BooleanFunction
