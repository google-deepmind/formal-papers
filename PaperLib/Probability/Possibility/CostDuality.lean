module

public import PaperLib.Probability.Possibility.Pushforward
public import PaperLib.Probability.Possibility.TropicalSemifield
import Mathlib.Tactic.Linarith

/-!
# Maslov Infimal Cost Calculus and Possibility–Cost Intertwining

This module develops the set-level and pushforward Maslov cost calculus in both `WithTop ℝ`
(`(-∞, +∞]`) and `EReal` (`[-∞, +∞]`), and proves exact logarithmic intertwining with `possSet`,
`possSetReal`, `possPushforward`, `possPushforwardReal`, and `supIntegralReal`:

1. **Bounded-below `WithTop ℝ` Maslov cost calculus and intertwining**
   (`ProbabilityTheory.maslovSetCost`, `ProbabilityTheory.infCostPushforward`): complete minitivity,
   preimage commutation, functoriality, Bellman additive change of variables, ground-state
   nonnegativity, and exact intertwining with bounded nonnegative real possibility profiles.
2. **Two-sided complete-lattice `EReal` cost calculus and intertwining**
   (`ProbabilityTheory.erealSetCost`, `ProbabilityTheory.erealCostPushforward`): unconditional
   complete minitivity, ground-state nonnegativity, preimage commutation, functoriality, and exact
   intertwining with `possSet` and `possPushforward` via `ProbabilityTheory.ennrealMaslovCost`.

## Main declarations

* `ProbabilityTheory.maslovSetCost`, `ProbabilityTheory.infCostPushforward`,
  `ProbabilityTheory.sInf_range_add_infCostPushforward`,
  `ProbabilityTheory.maslovCostVal_possSetReal`,
  `ProbabilityTheory.maslovCostVal_possPushforwardReal`,
  `ProbabilityTheory.maslovCostVal_supIntegralReal`,
  `ProbabilityTheory.isRealPossibilityDist_iff_maslovCostVal`: `WithTop ℝ` infimal cost calculus and
  real possibility–cost intertwining.
* `ProbabilityTheory.erealSetCost`, `ProbabilityTheory.erealCostPushforward`,
  `ProbabilityTheory.ennrealMaslovCost_possSet`,
  `ProbabilityTheory.ennrealMaslovCost_possPushforward`: complete-lattice `EReal` cost calculus and
  `ℝ≥0∞` possibility–cost intertwining.

## References

* Oliver J. Maclaren, *Is profile likelihood a true likelihood? An argument in favor*,
  arXiv:1801.04369 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Real Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Infimal set cost and Bellman pushforward calculus in `WithTop ℝ` -/

section WithTopCostCalculus

/-- **Maslov infimal set cost** `maslovSetCost c A := sInf (c '' A)` in `WithTop ℝ`. -/
noncomputable def maslovSetCost {X : Type*} (c : X → WithTop ℝ) (A : Set X) : WithTop ℝ :=
  sInf (c '' A)

/-- Function-level unfolding of `maslovSetCost c`. -/
theorem maslovSetCost_def {X : Type*} (c : X → WithTop ℝ) :
    maslovSetCost c = fun A ↦ sInf (c '' A) := rfl

/-- Pointwise evaluation formula `maslovSetCost c A = sInf (c '' A)`. -/
theorem maslovSetCost_apply {X : Type*} (c : X → WithTop ℝ) (A : Set X) :
    maslovSetCost c A = sInf (c '' A) := rfl

/-- Empty-set infimal cost equals `⊤` (`+∞`). -/
@[simp, grind =] theorem maslovSetCost_empty {X : Type*} (c : X → WithTop ℝ) :
    maslovSetCost c ∅ = ⊤ := by simp [maslovSetCost_apply]

/-- Singleton infimal cost recovers `c x`. -/
@[simp, grind =] theorem maslovSetCost_singleton {X : Type*} (c : X → WithTop ℝ) (x : X) :
    maslovSetCost c {x} = c x := by simp [maslovSetCost_apply]

/-- Full-space infimal cost equals `sInf (Set.range c)`. -/
theorem maslovSetCost_univ {X : Type*} (c : X → WithTop ℝ) :
    maslovSetCost c Set.univ = sInf (Set.range c) := by rw [maslovSetCost_apply, Set.image_univ]

/-- Pointwise upper bound `maslovSetCost c A ≤ c x` for `x ∈ A` when `Set.range c` is bounded
below. -/
theorem maslovSetCost_le {X : Type*} {c : X → WithTop ℝ}
    (hbdd : BddBelow (Set.range c)) {A : Set X} {x : X} (hx : x ∈ A) :
    maslovSetCost c A ≤ c x :=
  (WithTop.isGLB_sInf' (hbdd.mono (Set.image_subset_range c A))).1 (Set.mem_image_of_mem c hx)

/-- Greatest-lower-bound characterization `b ≤ maslovSetCost c A ↔ ∀ x ∈ A, b ≤ c x` for
bounded-below `c : X → WithTop ℝ`. -/
theorem le_maslovSetCost_iff {X : Type*} {c : X → WithTop ℝ}
    (hbdd : BddBelow (Set.range c)) {A : Set X} {b : WithTop ℝ} :
    b ≤ maslovSetCost c A ↔ ∀ x ∈ A, b ≤ c x := by
  rw [maslovSetCost_apply, isGLB_iff_le_iff.mp
    (WithTop.isGLB_sInf' (hbdd.mono (Set.image_subset_range c A))), mem_lowerBounds,
    Set.forall_mem_image]

/-- Antitonicity `A ⊆ B → maslovSetCost c B ≤ maslovSetCost c A` for bounded-below `c`. -/
theorem maslovSetCost_anti {X : Type*} {c : X → WithTop ℝ}
    (hbdd : BddBelow (Set.range c)) {A B : Set X} (h : A ⊆ B) :
    maslovSetCost c B ≤ maslovSetCost c A :=
  (le_maslovSetCost_iff hbdd).mpr fun _ hx ↦ maslovSetCost_le hbdd (h hx)

/-- Ground-state nonnegativity: if `Set.range c` is bounded below with `sInf (Set.range c) = 0`,
then `maslovSetCost c Set.univ = 0` and `0 ≤ maslovSetCost c A` for every `A : Set X`. -/
theorem maslovSetCost_nonneg_of_sInf_eq_zero {X : Type*} {c : X → WithTop ℝ}
    (hbdd : BddBelow (Set.range c)) (h0 : sInf (Set.range c) = 0) (A : Set X) :
    maslovSetCost c Set.univ = 0 ∧ 0 ≤ maslovSetCost c A := by
  have huniv : maslovSetCost c Set.univ = 0 := (maslovSetCost_univ c).trans h0
  exact ⟨huniv, huniv ▸ maslovSetCost_anti hbdd (Set.subset_univ A)⟩

/-- Binary union minitivity `maslovSetCost c (A ∪ B) = min (maslovSetCost c A) (maslovSetCost c B)`
for bounded-below `c`. -/
theorem maslovSetCost_union {X : Type*} {c : X → WithTop ℝ}
    (hbdd : BddBelow (Set.range c)) (A B : Set X) :
    maslovSetCost c (A ∪ B) = min (maslovSetCost c A) (maslovSetCost c B) := by
  apply le_antisymm
  · exact le_min (maslovSetCost_anti hbdd Set.subset_union_left)
      (maslovSetCost_anti hbdd Set.subset_union_right)
  · refine (le_maslovSetCost_iff hbdd).mpr ?_
    rintro x (hx | hx)
    · exact (min_le_left _ _).trans (maslovSetCost_le hbdd hx)
    · exact (min_le_right _ _).trans (maslovSetCost_le hbdd hx)

/-- Complete minitivity `maslovSetCost c (⋃ i, A i) = ⨅ i, maslovSetCost c (A i)` over arbitrary
indexed unions for bounded-below `c`. -/
theorem maslovSetCost_iUnion {X ι : Type*} {c : X → WithTop ℝ}
    (hbdd : BddBelow (Set.range c)) (A : ι → Set X) :
    maslovSetCost c (⋃ i, A i) = ⨅ i, maslovSetCost c (A i) := by
  obtain ⟨m, hm⟩ := hbdd
  have hfam : BddBelow (Set.range fun i ↦ maslovSetCost c (A i)) := by
    refine ⟨m, ?_⟩
    rintro y ⟨i, rfl⟩
    exact (le_maslovSetCost_iff ⟨m, hm⟩).mpr fun x _ ↦ hm ⟨x, rfl⟩
  have hglb := WithTop.isGLB_sInf' hfam
  apply le_antisymm
  · rw [iInf, isGLB_iff_le_iff.mp hglb, mem_lowerBounds, Set.forall_mem_range]
    exact fun i ↦ maslovSetCost_anti ⟨m, hm⟩ (Set.subset_iUnion A i)
  · refine (le_maslovSetCost_iff ⟨m, hm⟩).mpr fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact (hglb.1 ⟨i, rfl⟩).trans (maslovSetCost_le ⟨m, hm⟩ hi)

/-- **Infimal-cost pushforward** `(T ⋆_c c)(t) := maslovSetCost c (T ⁻¹' {t})` in `WithTop ℝ`. -/
noncomputable def infCostPushforward {X Y : Type*} (T : X → Y) (c : X → WithTop ℝ) (t : Y) :
    WithTop ℝ := maslovSetCost c (T ⁻¹' {t})

/-- Function-level unfolding of `infCostPushforward T c`. -/
theorem infCostPushforward_def {X Y : Type*} (T : X → Y) (c : X → WithTop ℝ) :
    infCostPushforward T c = fun t ↦ maslovSetCost c (T ⁻¹' {t}) := rfl

/-- Fiber-infimum evaluation `infCostPushforward T c t = sInf (c '' {x | T x = t})`. -/
theorem infCostPushforward_apply {X Y : Type*} (T : X → Y) (c : X → WithTop ℝ) (t : Y) :
    infCostPushforward T c t = sInf (c '' {x | T x = t}) := by
  rw [infCostPushforward, maslovSetCost_apply]; rfl

/-- Identity functoriality `infCostPushforward id c = c`. -/
@[simp] theorem infCostPushforward_id {X : Type*} (c : X → WithTop ℝ) :
    infCostPushforward id c = c := by ext x; simp [infCostPushforward_def]

/-- `Set.range (infCostPushforward T c)` remains bounded below when `Set.range c` is bounded
below. -/
theorem bddBelow_range_infCostPushforward {X Y : Type*} (T : X → Y) {c : X → WithTop ℝ}
    (hbdd : BddBelow (Set.range c)) :
    BddBelow (Set.range (infCostPushforward T c)) := by
  obtain ⟨m, hm⟩ := hbdd
  refine ⟨m, ?_⟩
  rintro y ⟨t, rfl⟩
  exact (le_maslovSetCost_iff ⟨m, hm⟩).mpr fun x _ ↦ hm ⟨x, rfl⟩

/-- Exact commutation `maslovSetCost (infCostPushforward T c) B = maslovSetCost c (T ⁻¹' B)`. -/
theorem maslovSetCost_infCostPushforward {X Y : Type*} (T : X → Y) {c : X → WithTop ℝ}
    (hbdd : BddBelow (Set.range c)) (B : Set Y) :
    maslovSetCost (infCostPushforward T c) B = maslovSetCost c (T ⁻¹' B) := by
  have hT := bddBelow_range_infCostPushforward T hbdd
  apply le_antisymm
  · refine (le_maslovSetCost_iff hbdd).mpr fun x hx ↦ ?_
    exact (maslovSetCost_le hT hx).trans (maslovSetCost_le hbdd (rfl : T x = T x))
  · refine (le_maslovSetCost_iff hT).mpr fun t ht ↦ ?_
    exact maslovSetCost_anti hbdd fun x hx ↦ by
      simpa [Set.mem_preimage] using (Set.mem_singleton_iff.mp hx) ▸ ht

/-- Global infimum preservation `sInf (Set.range (infCostPushforward T c)) = sInf (Set.range c)`. -/
theorem sInf_range_infCostPushforward {X Y : Type*} (T : X → Y) {c : X → WithTop ℝ}
    (hbdd : BddBelow (Set.range c)) :
    sInf (Set.range (infCostPushforward T c)) = sInf (Set.range c) := by
  rw [← maslovSetCost_univ, maslovSetCost_infCostPushforward T hbdd, Set.preimage_univ,
    maslovSetCost_univ]

/-- Composition functoriality `infCostPushforward (S ∘ T) c =
infCostPushforward S (infCostPushforward T c)` for bounded-below `c`. -/
theorem infCostPushforward_comp {X Y Z : Type*} (S : Y → Z) (T : X → Y) {c : X → WithTop ℝ}
    (hbdd : BddBelow (Set.range c)) :
    infCostPushforward (S ∘ T) c = infCostPushforward S (infCostPushforward T c) := by
  ext z
  rw [infCostPushforward, infCostPushforward, Set.preimage_comp,
    maslovSetCost_infCostPushforward T hbdd]

/-- Bellman infimal change-of-variables identity:
`sInf (Set.range fun t ↦ h t + infCostPushforward T c t) =
sInf (Set.range fun x ↦ h (T x) + c x)`. -/
theorem sInf_range_add_infCostPushforward {X Y : Type*} (T : X → Y)
    {c : X → WithTop ℝ} {h : Y → WithTop ℝ}
    (hc : BddBelow (Set.range c)) (hh : BddBelow (Set.range h)) :
    sInf (Set.range fun t ↦ h t + infCostPushforward T c t) =
      sInf (Set.range fun x ↦ h (T x) + c x) := by
  obtain ⟨mc, hmc⟩ := hc; obtain ⟨mh, hmh⟩ := hh
  have hbddL : BddBelow (Set.range fun t ↦ h t + infCostPushforward T c t) := by
    refine ⟨mh + mc, ?_⟩; rintro y ⟨t, rfl⟩
    exact add_le_add (hmh ⟨t, rfl⟩)
      ((le_maslovSetCost_iff ⟨mc, hmc⟩).mpr fun x _ ↦ hmc ⟨x, rfl⟩)
  have hbddR : BddBelow (Set.range fun x ↦ h (T x) + c x) := by
    refine ⟨mh + mc, ?_⟩; rintro y ⟨x, rfl⟩
    exact add_le_add (hmh ⟨T x, rfl⟩) (hmc ⟨x, rfl⟩)
  have hglbL := WithTop.isGLB_sInf' hbddL
  have hglbR := WithTop.isGLB_sInf' hbddR
  apply le_antisymm
  · rw [isGLB_iff_le_iff.mp hglbR, mem_lowerBounds, Set.forall_mem_range]
    exact fun x ↦ (hglbL.1 ⟨T x, rfl⟩).trans
      (add_le_add le_rfl (maslovSetCost_le ⟨mc, hmc⟩ (rfl : T x = T x)))
  · rw [isGLB_iff_le_iff.mp hglbL, mem_lowerBounds, Set.forall_mem_range]
    intro t
    cases hht : h t with
    | top => exact le_top
    | coe r =>
      cases hs : sInf (Set.range fun x ↦ h (T x) + c x) with
      | top =>
        have htop : (⊤ : WithTop ℝ) ≤ infCostPushforward T c t := by
          refine (le_maslovSetCost_iff ⟨mc, hmc⟩).mpr fun x hx ↦ ?_
          have hx' : T x = t := hx
          have hmem : h (T x) + c x ∈ Set.range fun z ↦ h (T z) + c z := ⟨x, rfl⟩
          have htx : h (T x) + c x = ⊤ := top_le_iff.mp (hs ▸ hglbR.1 hmem)
          rw [hx', hht, WithTop.add_eq_top] at htx
          exact (htx.resolve_left WithTop.coe_ne_top).ge
        simp [top_le_iff.mp htop]
      | coe u =>
        have hsub : ((u - r : ℝ) : WithTop ℝ) ≤ infCostPushforward T c t := by
          refine (le_maslovSetCost_iff ⟨mc, hmc⟩).mpr fun x hx ↦ ?_
          have hx' : T x = t := hx
          have hmem : h (T x) + c x ∈ Set.range fun z ↦ h (T z) + c z := ⟨x, rfl⟩
          have hle0 : (u : WithTop ℝ) ≤ h (T x) + c x := hs ▸ hglbR.1 hmem
          have hle : (u : WithTop ℝ) ≤ (r : WithTop ℝ) + c x := by simpa [hx', hht] using hle0
          cases hcx : c x with
          | top => exact le_top
          | coe w =>
            rw [hcx, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
            exact WithTop.coe_le_coe.mpr (by linarith)
        calc (u : WithTop ℝ) = (r : WithTop ℝ) + ↑(u - r) := by
              rw [← WithTop.coe_add, add_sub_cancel]
          _ ≤ (r : WithTop ℝ) + infCostPushforward T c t := add_le_add le_rfl hsub

/-- For any bounded nonnegative profile `L : X → ℝ`, its Maslov cost profile
`fun x ↦ maslovCostVal (L x)` is bounded below in `WithTop ℝ`. -/
theorem bddBelow_range_maslovCostVal {X : Type*} {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) :
    BddBelow (Set.range fun x ↦ maslovCostVal (L x)) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨maslovCostVal (max M 1), ?_⟩
  rintro y ⟨x, rfl⟩
  exact maslovCostVal_antitoneOn (h0 x) (zero_le_one.trans (le_max_right M 1))
    ((hM ⟨x, rfl⟩).trans (le_max_left M 1))

/-- **Exact Maslov intertwining for set possibility**: for bounded nonnegative `L : X → ℝ`,
`maslovCostVal (possSetReal L A) = maslovSetCost (fun x ↦ maslovCostVal (L x)) A`. -/
theorem maslovCostVal_possSetReal {X : Type*} {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) (A : Set X) :
    maslovCostVal (possSetReal L A) = maslovSetCost (fun x ↦ maslovCostVal (L x)) A := by
  have hc := bddBelow_range_maslovCostVal h0 hbdd
  apply le_antisymm
  · exact (le_maslovSetCost_iff hc).mpr fun x hx ↦
      maslovCostVal_antitoneOn (h0 x) (possSetReal_nonneg h0 hbdd A) (le_possSetReal hbdd hx)
  · set v := maslovSetCost (fun x ↦ maslovCostVal (L x)) A
    rw [← maslovCostVal_maslovExpVal v,
      maslovCostVal_le_maslovCostVal_iff (possSetReal_nonneg h0 hbdd A) (maslovExpVal_nonneg v),
      possSetReal_le_iff hbdd (maslovExpVal_nonneg v)]
    intro x hx
    rw [← maslovExpVal_maslovCostVal (h0 x)]
    exact maslovExpVal_antitone (maslovSetCost_le hc hx)

/-- Dual exponential recovery
`possSetReal L A = maslovExpVal (maslovSetCost (fun x ↦ maslovCostVal (L x)) A)`. -/
theorem possSetReal_eq_maslovExpVal_maslovSetCost {X : Type*} {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) (A : Set X) :
    possSetReal L A = maslovExpVal (maslovSetCost (fun x ↦ maslovCostVal (L x)) A) := by
  rw [← maslovCostVal_possSetReal h0 hbdd,
    maslovExpVal_maslovCostVal (possSetReal_nonneg h0 hbdd A)]

/-- **Exact Maslov intertwining for possibilistic pushforwards**:
`maslovCostVal (possPushforwardReal T L t) =
infCostPushforward T (fun x ↦ maslovCostVal (L x)) t`. -/
theorem maslovCostVal_possPushforwardReal {X Y : Type*} (T : X → Y) {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) (t : Y) :
    maslovCostVal (possPushforwardReal T L t) =
      infCostPushforward T (fun x ↦ maslovCostVal (L x)) t :=
  maslovCostVal_possSetReal h0 hbdd (T ⁻¹' {t})

/-- Dual exponential recovery of `possPushforwardReal` from `infCostPushforward`. -/
theorem possPushforwardReal_eq_maslovExpVal_infCostPushforward {X Y : Type*} (T : X → Y)
    {L : X → ℝ} (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) (t : Y) :
    possPushforwardReal T L t =
      maslovExpVal (infCostPushforward T (fun x ↦ maslovCostVal (L x)) t) := by
  rw [← maslovCostVal_possPushforwardReal T h0 hbdd,
    maslovExpVal_maslovCostVal (possPushforwardReal_nonneg T h0 hbdd t)]

/-- Maslov negative-logarithm identity transforming `supIntegralReal L f` into an infimal sum of
costs `sInf (Set.range fun x ↦ maslovCostVal (f x) + maslovCostVal (L x))`. -/
theorem maslovCostVal_supIntegralReal {X : Type*} {L f : X → ℝ}
    (hL0 : ∀ x, 0 ≤ L x) (hLb : BddAbove (Set.range L))
    (hf0 : ∀ x, 0 ≤ f x) (hfb : BddAbove (Set.range f)) :
    maslovCostVal (supIntegralReal L f) =
      sInf (Set.range fun x ↦ maslovCostVal (f x) + maslovCostVal (L x)) := by
  have hmul_bdd : BddAbove (Set.range fun x ↦ f x * L x) := by
    obtain ⟨ML, hML⟩ := hLb; obtain ⟨Mf, hMf⟩ := hfb
    refine ⟨max Mf 0 * max ML 0, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact mul_le_mul ((hMf ⟨x, rfl⟩).trans (le_max_left _ _))
      ((hML ⟨x, rfl⟩).trans (le_max_left _ _)) (hL0 x) (le_max_right _ _)
  have hfun : (fun x ↦ maslovCostVal (f x * L x)) =
      fun x ↦ maslovCostVal (f x) + maslovCostVal (L x) :=
    funext fun x ↦ maslovCostVal_mul (hf0 x) (hL0 x)
  rw [supIntegralReal_def, ← possSetReal_univ,
    maslovCostVal_possSetReal (fun x ↦ mul_nonneg (hf0 x) (hL0 x)) hmul_bdd,
    maslovSetCost_univ, hfun]

/-- Ground-state cost characterization of `IsRealPossibilityDist`: for bounded nonnegative
`L : X → ℝ`, `L` is normalized iff `maslovCostVal ∘ L` is nonnegative with zero infimum. -/
theorem isRealPossibilityDist_iff_maslovCostVal {X : Type*} {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) :
    IsRealPossibilityDist L ↔
      (∀ x, 0 ≤ maslovCostVal (L x)) ∧ sInf (Set.range fun x ↦ maslovCostVal (L x)) = 0 := by
  rw [isRealPossibilityDist_iff]
  constructor
  · rintro ⟨-, -, hsup⟩
    refine ⟨fun x ↦ ?_, ?_⟩
    · rw [← maslovCostVal_one]
      exact maslovCostVal_antitoneOn (h0 x) zero_le_one
        ((le_csSup hbdd (Set.mem_range_self x)).trans_eq hsup)
    · rw [← maslovSetCost_univ, ← maslovCostVal_possSetReal h0 hbdd, possSetReal_univ, hsup,
        maslovCostVal_one]
  · rintro ⟨_, hinf⟩
    refine ⟨h0, hbdd, ?_⟩
    rw [← possSetReal_univ, possSetReal_eq_maslovExpVal_maslovSetCost h0 hbdd,
      maslovSetCost_univ, hinf, maslovExpVal_zero]

end WithTopCostCalculus

/-! ### 2. Complete-lattice `EReal` (`[-∞, +∞]`) cost calculus and `ℝ≥0∞` intertwining -/

section ERealCostCalculus

/-- Two-sided infimal set cost `erealSetCost c A := sInf (c '' A)` in the complete lattice
`EReal` (`[-∞, +∞]`). -/
noncomputable def erealSetCost {X : Type*} (c : X → EReal) (A : Set X) : EReal :=
  sInf (c '' A)

/-- Function-level unfolding of `erealSetCost c`. -/
theorem erealSetCost_def {X : Type*} (c : X → EReal) :
    erealSetCost c = fun A ↦ sInf (c '' A) := rfl

/-- Pointwise evaluation formula `erealSetCost c A = sInf (c '' A)`. -/
theorem erealSetCost_apply {X : Type*} (c : X → EReal) (A : Set X) :
    erealSetCost c A = sInf (c '' A) := rfl

/-- Empty-set `EReal` cost equals `⊤` (`+∞`). -/
@[simp, grind =] theorem erealSetCost_empty {X : Type*} (c : X → EReal) :
    erealSetCost c ∅ = ⊤ := by simp [erealSetCost_apply]

/-- Singleton `EReal` cost recovers `c x`. -/
@[simp, grind =] theorem erealSetCost_singleton {X : Type*} (c : X → EReal) (x : X) :
    erealSetCost c {x} = c x := by simp [erealSetCost_apply]

/-- Full-space `EReal` cost equals `sInf (Set.range c)`. -/
theorem erealSetCost_univ {X : Type*} (c : X → EReal) :
    erealSetCost c Set.univ = sInf (Set.range c) := by rw [erealSetCost_apply, Set.image_univ]

/-- Antitonicity `A ⊆ B → erealSetCost c B ≤ erealSetCost c A` in `EReal`. -/
theorem erealSetCost_anti {X : Type*} (c : X → EReal) {A B : Set X} (h : A ⊆ B) :
    erealSetCost c B ≤ erealSetCost c A := sInf_le_sInf (Set.image_mono h)

/-- Ground-state nonnegativity in `EReal`: if `sInf (Set.range c) = 0`, then
`erealSetCost c Set.univ = 0` and `0 ≤ erealSetCost c A` for every `A : Set X`. -/
theorem erealSetCost_nonneg_of_sInf_eq_zero {X : Type*} {c : X → EReal}
    (h0 : sInf (Set.range c) = 0) (A : Set X) :
    erealSetCost c Set.univ = 0 ∧ 0 ≤ erealSetCost c A := by
  have huniv : erealSetCost c Set.univ = 0 := (erealSetCost_univ c).trans h0
  exact ⟨huniv, huniv ▸ erealSetCost_anti c (Set.subset_univ A)⟩

/-- Binary union minitivity `erealSetCost c (A ∪ B) = min (erealSetCost c A) (erealSetCost c B)`. -/
@[simp, grind =] theorem erealSetCost_union {X : Type*} (c : X → EReal) (A B : Set X) :
    erealSetCost c (A ∪ B) = min (erealSetCost c A) (erealSetCost c B) := by
  apply le_antisymm
  · exact le_min (erealSetCost_anti c Set.subset_union_left)
      (erealSetCost_anti c Set.subset_union_right)
  · rw [erealSetCost_apply c (A ∪ B), le_sInf_iff, Set.forall_mem_image]
    rintro x (hx | hx)
    · exact (min_le_left _ _).trans (sInf_le (Set.mem_image_of_mem c hx))
    · exact (min_le_right _ _).trans (sInf_le (Set.mem_image_of_mem c hx))

/-- Unconditional complete minitivity `erealSetCost c (⋃ i, A i) = ⨅ i, erealSetCost c (A i)`
in `EReal`. -/
theorem erealSetCost_iUnion {X ι : Type*} (c : X → EReal) (A : ι → Set X) :
    erealSetCost c (⋃ i, A i) = ⨅ i, erealSetCost c (A i) := by
  apply le_antisymm
  · exact le_iInf fun i ↦ erealSetCost_anti c (Set.subset_iUnion A i)
  · rw [erealSetCost_apply c (⋃ i, A i), le_sInf_iff, Set.forall_mem_image]
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact (iInf_le (fun j ↦ erealSetCost c (A j)) i).trans (sInf_le (Set.mem_image_of_mem c hi))

/-- Two-sided infimal-cost pushforward `erealCostPushforward T c t := erealSetCost c (T ⁻¹' {t})`
in `EReal`. -/
noncomputable def erealCostPushforward {X Y : Type*} (T : X → Y) (c : X → EReal) (t : Y) :
    EReal := erealSetCost c (T ⁻¹' {t})

/-- Function-level unfolding of `erealCostPushforward T c`. -/
theorem erealCostPushforward_def {X Y : Type*} (T : X → Y) (c : X → EReal) :
    erealCostPushforward T c = fun t ↦ erealSetCost c (T ⁻¹' {t}) := rfl

/-- Fiber-infimum formula `erealCostPushforward T c t = sInf (c '' {x | T x = t})`. -/
theorem erealCostPushforward_apply {X Y : Type*} (T : X → Y) (c : X → EReal) (t : Y) :
    erealCostPushforward T c t = sInf (c '' {x | T x = t}) := rfl

/-- Identity functoriality `erealCostPushforward id c = c`. -/
@[simp] theorem erealCostPushforward_id {X : Type*} (c : X → EReal) :
    erealCostPushforward id c = c := by ext x; simp [erealCostPushforward_def]

/-- Exact preimage commutation `erealSetCost (erealCostPushforward T c) B =
erealSetCost c (T ⁻¹' B)` in `EReal`. -/
theorem erealSetCost_erealCostPushforward {X Y : Type*} (T : X → Y) (c : X → EReal) (B : Set Y) :
    erealSetCost (erealCostPushforward T c) B = erealSetCost c (T ⁻¹' B) := by
  apply le_antisymm
  · rw [erealSetCost_apply c (T ⁻¹' B), le_sInf_iff, Set.forall_mem_image]
    intro x hx
    exact (sInf_le (Set.mem_image_of_mem (erealCostPushforward T c) hx)).trans
      (sInf_le (Set.mem_image_of_mem c (rfl : T x = T x)))
  · rw [erealSetCost_apply (erealCostPushforward T c) B, le_sInf_iff, Set.forall_mem_image]
    intro t ht
    exact erealSetCost_anti c fun x hx ↦ by
      simpa [Set.mem_preimage] using (Set.mem_singleton_iff.mp hx) ▸ ht

/-- Global infimum preservation `sInf (Set.range (erealCostPushforward T c)) = sInf (Set.range c)`
in `EReal`. -/
@[simp] theorem sInf_range_erealCostPushforward {X Y : Type*} (T : X → Y) (c : X → EReal) :
    sInf (Set.range (erealCostPushforward T c)) = sInf (Set.range c) := by
  rw [← erealSetCost_univ, erealSetCost_erealCostPushforward, Set.preimage_univ, erealSetCost_univ]

/-- Unconditional composition functoriality for `erealCostPushforward`. -/
theorem erealCostPushforward_comp {X Y Z : Type*} (S : Y → Z) (T : X → Y) (c : X → EReal) :
    erealCostPushforward (S ∘ T) c = erealCostPushforward S (erealCostPushforward T c) := by
  ext z
  rw [erealCostPushforward, erealCostPushforward, Set.preimage_comp,
    erealSetCost_erealCostPushforward]

/-- Exact complete-lattice intertwining `ennrealMaslovCost (possSet L A) =
erealSetCost (fun x ↦ ennrealMaslovCost (L x)) A` for arbitrary `L : X → ℝ≥0∞`. -/
theorem ennrealMaslovCost_possSet {X : Type*} (L : X → ℝ≥0∞) (A : Set X) :
    ennrealMaslovCost (possSet L A) = erealSetCost (fun x ↦ ennrealMaslovCost (L x)) A := by
  rw [possSet_apply, ennrealMaslovCost_sSup, erealSetCost_apply, Set.image_image]

/-- Dual exponential recovery `possSet L A =
erealMaslovExp (erealSetCost (fun x ↦ ennrealMaslovCost (L x)) A)`. -/
theorem possSet_eq_erealMaslovExp_erealSetCost {X : Type*} (L : X → ℝ≥0∞) (A : Set X) :
    possSet L A = erealMaslovExp (erealSetCost (fun x ↦ ennrealMaslovCost (L x)) A) := by
  rw [← ennrealMaslovCost_possSet, erealMaslovExp_ennrealMaslovCost]

/-- Exact complete-lattice intertwining `ennrealMaslovCost (possPushforward T L t) =
erealCostPushforward T (fun x ↦ ennrealMaslovCost (L x)) t`. -/
theorem ennrealMaslovCost_possPushforward {X Y : Type*} (T : X → Y) (L : X → ℝ≥0∞) (t : Y) :
    ennrealMaslovCost (possPushforward T L t) =
      erealCostPushforward T (fun x ↦ ennrealMaslovCost (L x)) t :=
  ennrealMaslovCost_possSet L (T ⁻¹' {t})

/-- Dual exponential recovery `possPushforward T L t =
erealMaslovExp (erealCostPushforward T (fun x ↦ ennrealMaslovCost (L x)) t)`. -/
theorem possPushforward_eq_erealMaslovExp_erealCostPushforward {X Y : Type*}
    (T : X → Y) (L : X → ℝ≥0∞) (t : Y) :
    possPushforward T L t =
      erealMaslovExp (erealCostPushforward T (fun x ↦ ennrealMaslovCost (L x)) t) := by
  rw [← ennrealMaslovCost_possPushforward, erealMaslovExp_ennrealMaslovCost]

end ERealCostCalculus

end ProbabilityTheory
