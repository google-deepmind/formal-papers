module

public import PaperLib.Combinatorics.SetFamily.BorgCrossIntersecting
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Chvátal Downsets, Kleitman Upward Star Flows, and Monotone-Weighted Cubes

This module develops the formal hierarchy connecting Kleitman's upward star-flow property, the
monotone-weighted Boolean cube star bound, and Chvátal's downset star bound on arbitrary finite
ground sets `D : Finset α`, together with unconditional results under standard Lean axioms for `#D
≤ 3` and
size-antitone weights (including Hamming balls) of arbitrary dimension, and sharpness/necessity
witnesses on `Fin 3`.

## Main declarations

- `Finset.HasUpwardStarFlow`, `Finset.hasUpwardStarFlow_def`, `Finset.hasUpwardStarFlow_iff`,
  `Finset.hasUpwardStarFlow_empty`, `Finset.HasUpwardStarFlow.mono`,
  `Finset.HasUpwardStarFlow.notMem_empty`, `Finset.HasUpwardStarFlow.of_subset_star`,
  `Finset.hasUpwardStarFlow_map`: upward star flows, monotonicity, principal-star flows, and
  embedding equivariance.
- `Finset.HasKleitmanUpwardFlowOn`, `Finset.HasKleitmanUpwardFlow`,
  `Finset.hasKleitmanUpwardFlow_iff_forall_finset`: local and global Kleitman upward star-flow
  properties and finite-set transfer.
- `Finset.HasMonotoneCubeStarBoundOn`, `Finset.hasMonotoneCubeStarBoundOn_iff_exists_mem`,
  `Finset.HasMonotoneCubeStarBoundOn.exists_mem_of_nonempty`,
  `Finset.HasMonotoneCubeStarBoundOn.sum_le_of_forall_star_le`, `Finset.HasMonotoneCubeStarBound`,
  `Finset.hasMonotoneCubeStarBound_iff_forall_finset`: local and global monotone-weighted Boolean
  cube star bounds.
- `Finset.HasChvatalStarBoundOn`, `Finset.hasChvatalStarBoundOn_iff_exists_mem`,
  `Finset.HasChvatalStarBoundOn.card_le_of_forall_star_le`, `Finset.HasChvatalStarBound`,
  `Finset.hasChvatalStarBound_iff_forall_finset`, `Finset.HasChvatalStarBound.card_le_sup_biUnion`:
  local and global Chvátal downset star bounds.
- `Finset.HasUpwardStarFlow.sum_le_of_antitone_real`,
  `Finset.HasUpwardStarFlow.exists_mem_sum_le_of_antitone_real`,
  `Finset.HasUpwardStarFlow.sum_le_sup_of_antitone_nat`,
  `Finset.HasKleitmanUpwardFlowOn.hasMonotoneCubeStarBoundOn`,
  `Finset.HasKleitmanUpwardFlow.hasMonotoneCubeStarBound`,
  `Finset.HasMonotoneCubeStarBoundOn.hasChvatalStarBoundOn`,
  `Finset.HasMonotoneCubeStarBound.hasChvatalStarBound`: the Kleitman → monotone-cube → Chvátal
  implication hierarchy.
- `Finset.hasUpwardStarFlow_majority_of_card_eq_three`,
  `Finset.hasKleitmanUpwardFlowOn_of_card_le_three`,
  `Finset.hasMonotoneCubeStarBoundOn_of_card_le_three`,
  `Finset.hasChvatalStarBoundOn_of_card_le_three`: unconditional `#D ≤ 3` theorems.
- `Finset.sum_le_star_of_intersecting_size_antitone`,
  `Finset.sum_le_sup_star_of_intersecting_size_antitone`,
  `Finset.card_le_star_powersetCardLe_of_intersecting`,
  `Finset.card_le_sup_star_powersetCardLe_of_intersecting`: unconditional size-antitone and
  Hamming-ball star bounds on arbitrary finite ground sets.
- `Finset.exists_not_star_hasUpwardStarFlow_fin_three`,
  `Finset.exists_not_hasUpwardStarFlow_fin_three`,
  `Finset.exists_intersecting_gt_sup_star_of_not_antitone_fin_three`: concrete `[Nontrivial]`
  sharpness and necessity witnesses on `Fin 3`.
-/

@[expose] public section

namespace Finset

/-! ### 1. Upward star flows, monotone-weighted cubes, and Chvátal downsets -/

section UpwardStarFlow

variable {α : Type*}

/-- A family `𝒜` of subsets of a finite ground set `D` admits an *upward star flow* if either
`𝒜 = ∅`, or there exist convex star weights `lam : α → ℝ` summing to `1` on `D` and a nonnegative
upward routing `F : Finset α → Finset α → ℝ` supported on `S ⊆ T` such that every `T ∈ 𝒜` receives
total flow `1` from `D.powerset` and every `S ∈ D.powerset` emits at most `∑ x ∈ S, lam x`. -/
def HasUpwardStarFlow (D : Finset α) (𝒜 : Finset (Finset α)) : Prop :=
  𝒜 = ∅ ∨
    ∃ (lam : α → ℝ) (F : Finset α → Finset α → ℝ),
      (∀ x ∈ D, 0 ≤ lam x) ∧ ∑ x ∈ D, lam x = 1 ∧
      (∀ S ∈ D.powerset, ∀ T ∈ 𝒜, 0 ≤ F S T) ∧ (∀ S ∈ D.powerset, ∀ T ∈ 𝒜, F S T ≠ 0 → S ⊆ T) ∧
      (∀ T ∈ 𝒜, ∑ S ∈ D.powerset, F S T = 1) ∧ (∀ S ∈ D.powerset, ∑ T ∈ 𝒜, F S T ≤ ∑ x ∈ S, lam x)

/-- Definitional unfolding of `Finset.HasUpwardStarFlow`. -/
theorem hasUpwardStarFlow_def (D : Finset α) (𝒜 : Finset (Finset α)) :
    HasUpwardStarFlow D 𝒜 =
      (𝒜 = ∅ ∨ ∃ (lam : α → ℝ) (F : Finset α → Finset α → ℝ),
        (∀ x ∈ D, 0 ≤ lam x) ∧ ∑ x ∈ D, lam x = 1 ∧
        (∀ S ∈ D.powerset, ∀ T ∈ 𝒜, 0 ≤ F S T) ∧ (∀ S ∈ D.powerset, ∀ T ∈ 𝒜, F S T ≠ 0 → S ⊆ T) ∧
        (∀ T ∈ 𝒜, ∑ S ∈ D.powerset, F S T = 1) ∧
        (∀ S ∈ D.powerset, ∑ T ∈ 𝒜, F S T ≤ ∑ x ∈ S, lam x)) := rfl

/-- Characterization of `Finset.HasUpwardStarFlow`. -/
@[grind =]
theorem hasUpwardStarFlow_iff {D : Finset α} {𝒜 : Finset (Finset α)} :
    HasUpwardStarFlow D 𝒜 ↔
      𝒜 = ∅ ∨ ∃ (lam : α → ℝ) (F : Finset α → Finset α → ℝ),
        (∀ x ∈ D, 0 ≤ lam x) ∧ ∑ x ∈ D, lam x = 1 ∧
        (∀ S ∈ D.powerset, ∀ T ∈ 𝒜, 0 ≤ F S T) ∧ (∀ S ∈ D.powerset, ∀ T ∈ 𝒜, F S T ≠ 0 → S ⊆ T) ∧
        (∀ T ∈ 𝒜, ∑ S ∈ D.powerset, F S T = 1) ∧
        (∀ S ∈ D.powerset, ∑ T ∈ 𝒜, F S T ≤ ∑ x ∈ S, lam x) := Iff.rfl

/-- The empty family trivially admits an upward star flow on any ground set `D`. -/
@[simp]
theorem hasUpwardStarFlow_empty (D : Finset α) : HasUpwardStarFlow D ∅ := Or.inl rfl

/-- Downward monotonicity of `Finset.HasUpwardStarFlow` in the family `𝒜`. -/
theorem HasUpwardStarFlow.mono {D : Finset α} {𝒜 ℬ : Finset (Finset α)}
    (h : 𝒜 ⊆ ℬ) (hℬ : HasUpwardStarFlow D ℬ) : HasUpwardStarFlow D 𝒜 := by
  by_cases hA : 𝒜 = ∅
  · exact Or.inl hA
  · rcases hℬ with rfl | ⟨lam, F, hlam0, hlam1, hF0, hFsupp, hFsum, hFcap⟩
    · exact absurd (subset_empty.mp h) hA
    · exact Or.inr ⟨lam, F, hlam0, hlam1, fun S hS T hT ↦ hF0 S hS T (h hT),
        fun S hS T hT ↦ hFsupp S hS T (h hT), fun T hT ↦ hFsum T (h hT), fun S hS ↦
        (sum_le_sum_of_subset_of_nonneg h fun T hT _ ↦ hF0 S hS T hT).trans (hFcap S hS)⟩

/-- No family admitting an upward star flow can contain the empty set. -/
theorem HasUpwardStarFlow.notMem_empty {D : Finset α} {𝒜 : Finset (Finset α)}
    (h : HasUpwardStarFlow D 𝒜) : ∅ ∉ 𝒜 := by
  intro hmem
  rcases h with rfl | ⟨lam, F, _, _, hF0, hFsupp, hFsum, hFcap⟩
  · exact Finset.notMem_empty ∅ hmem
  · have h1 : F ∅ ∅ = 1 := by
      have hsum := hFsum ∅ hmem
      rwa [sum_eq_single ∅
        (fun S hS hSne ↦ by by_contra hne; exact hSne (subset_empty.mp (hFsupp S hS ∅ hmem hne)))
        (fun hnot ↦ absurd (empty_mem_powerset D) hnot)] at hsum
    have hle : F ∅ ∅ ≤ 0 :=
      (single_le_sum (fun T hT ↦ hF0 ∅ (empty_mem_powerset D) T hT) hmem).trans
        ((hFcap ∅ (empty_mem_powerset D)).trans (by simp))
    linarith

/-- Any family `𝒜 ⊆ D.powerset` contained in the principal star centered at `x ∈ D` admits an
upward star flow (with unit mass at `x` and diagonal identity routing). -/
theorem HasUpwardStarFlow.of_subset_star {D : Finset α} {𝒜 : Finset (Finset α)}
    {x : α} (hx : x ∈ D) (h𝒜D : 𝒜 ⊆ D.powerset) (h𝒜x : ∀ T ∈ 𝒜, x ∈ T) :
    HasUpwardStarFlow D 𝒜 := by
  classical
  by_cases hA : 𝒜 = ∅
  · exact Or.inl hA
  · refine Or.inr ⟨fun y ↦ if y = x then 1 else 0, fun S T ↦ if S = T then 1 else 0,
      fun y _ ↦ by dsimp only; split_ifs <;> norm_num,
      by rw [sum_ite_eq' D x (fun _ ↦ (1 : ℝ)), ite_eq_left hx],
      fun S _ T _ ↦ by dsimp only; split_ifs <;> norm_num,
      fun S _ T _ hne ↦ by
        dsimp only at hne; by_cases hST : S = T
        · exact hST ▸ Subset.rfl
        · exact absurd (ite_eq_right hST) hne,
      fun T hT ↦ by
        dsimp only; rw [sum_ite_eq' D.powerset T (fun _ ↦ (1 : ℝ)), ite_eq_left (h𝒜D hT)],
      fun S _ ↦ by
        dsimp only; rw [sum_ite_eq 𝒜 S (fun _ ↦ (1 : ℝ))]
        split_ifs with hSA
        · rw [sum_ite_eq' S x (fun _ ↦ (1 : ℝ)), ite_eq_left (h𝒜x S hSA)]
        · exact sum_nonneg fun y _ ↦ by split_ifs <;> norm_num⟩

end UpwardStarFlow

section StarBoundPredicates

variable {α : Type*} [DecidableEq α]

/-- Kleitman's upward star-flow property on a finite ground set `D`: every intersecting family
`𝒜 ⊆ D.powerset` admits an upward star flow on `D`. -/
def HasKleitmanUpwardFlowOn (D : Finset α) : Prop :=
  ∀ ⦃𝒜 : Finset (Finset α)⦄, 𝒜 ⊆ D.powerset → (𝒜 : Set (Finset α)).Intersecting →
    HasUpwardStarFlow D 𝒜

/-- Definitional unfolding of `Finset.HasKleitmanUpwardFlowOn`. -/
theorem hasKleitmanUpwardFlowOn_def (D : Finset α) :
    HasKleitmanUpwardFlowOn D =
      (∀ ⦃𝒜 : Finset (Finset α)⦄, 𝒜 ⊆ D.powerset → (𝒜 : Set (Finset α)).Intersecting →
        HasUpwardStarFlow D 𝒜) := rfl

/-- Characterization of `Finset.HasKleitmanUpwardFlowOn`. -/
@[grind =]
theorem hasKleitmanUpwardFlowOn_iff {D : Finset α} :
    HasKleitmanUpwardFlowOn D ↔
      ∀ ⦃𝒜 : Finset (Finset α)⦄, 𝒜 ⊆ D.powerset → (𝒜 : Set (Finset α)).Intersecting →
        HasUpwardStarFlow D 𝒜 := Iff.rfl

/-- Global Kleitman upward star-flow property on `Fin n` for every `n : ℕ`. -/
def HasKleitmanUpwardFlow : Prop :=
  ∀ n : ℕ, HasKleitmanUpwardFlowOn (univ : Finset (Fin n))

/-- Definitional unfolding of `Finset.HasKleitmanUpwardFlow`. -/
theorem hasKleitmanUpwardFlow_def :
    HasKleitmanUpwardFlow = ∀ n : ℕ, HasKleitmanUpwardFlowOn (univ : Finset (Fin n)) := rfl

/-- Characterization of `Finset.HasKleitmanUpwardFlow`. -/
@[grind =]
theorem hasKleitmanUpwardFlow_iff :
    HasKleitmanUpwardFlow ↔ ∀ n : ℕ, HasKleitmanUpwardFlowOn (univ : Finset (Fin n)) := Iff.rfl

/-- The monotone-weighted Boolean cube star bound on a finite ground set `D`: for every antitone
weight `w : Finset α → ℕ` on `D.powerset` and every intersecting `𝒜 ⊆ D.powerset`, the weighted sum
of `𝒜` is at most the supremum of principal-star weighted sums over `x ∈ D`. -/
def HasMonotoneCubeStarBoundOn (D : Finset α) : Prop :=
  ∀ (w : Finset α → ℕ), (∀ ⦃A B⦄, A ⊆ B → B ⊆ D → w B ≤ w A) →
    ∀ ⦃𝒜 : Finset (Finset α)⦄, 𝒜 ⊆ D.powerset → (𝒜 : Set (Finset α)).Intersecting →
      ∑ A ∈ 𝒜, w A ≤ D.sup fun x ↦ ∑ A ∈ {A ∈ D.powerset | x ∈ A}, w A

/-- Definitional unfolding of `Finset.HasMonotoneCubeStarBoundOn`. -/
theorem hasMonotoneCubeStarBoundOn_def (D : Finset α) :
    HasMonotoneCubeStarBoundOn D =
      (∀ (w : Finset α → ℕ), (∀ ⦃A B⦄, A ⊆ B → B ⊆ D → w B ≤ w A) →
        ∀ ⦃𝒜 : Finset (Finset α)⦄, 𝒜 ⊆ D.powerset → (𝒜 : Set (Finset α)).Intersecting →
          ∑ A ∈ 𝒜, w A ≤ D.sup fun x ↦ ∑ A ∈ {A ∈ D.powerset | x ∈ A}, w A) := rfl

/-- Characterization of `Finset.HasMonotoneCubeStarBoundOn`. -/
@[grind =]
theorem hasMonotoneCubeStarBoundOn_iff {D : Finset α} :
    HasMonotoneCubeStarBoundOn D ↔
      ∀ (w : Finset α → ℕ), (∀ ⦃A B⦄, A ⊆ B → B ⊆ D → w B ≤ w A) →
        ∀ ⦃𝒜 : Finset (Finset α)⦄, 𝒜 ⊆ D.powerset → (𝒜 : Set (Finset α)).Intersecting →
          ∑ A ∈ 𝒜, w A ≤ D.sup fun x ↦ ∑ A ∈ {A ∈ D.powerset | x ∈ A}, w A := Iff.rfl

/-- On a nonempty ground set `D`, `HasMonotoneCubeStarBoundOn D` is equivalent to the existence of
`x ∈ D` whose principal star dominates every intersecting family under each antitone weight. -/
theorem hasMonotoneCubeStarBoundOn_iff_exists_mem {D : Finset α} (hD : D.Nonempty) :
    HasMonotoneCubeStarBoundOn D ↔
      ∀ (w : Finset α → ℕ), (∀ ⦃A B⦄, A ⊆ B → B ⊆ D → w B ≤ w A) →
        ∀ ⦃𝒜 : Finset (Finset α)⦄, 𝒜 ⊆ D.powerset → (𝒜 : Set (Finset α)).Intersecting →
          ∃ x ∈ D, ∑ A ∈ 𝒜, w A ≤ ∑ A ∈ {A ∈ D.powerset | x ∈ A}, w A := by
  refine ⟨fun h w hw 𝒜 h𝒜 hinter ↦ ?_, fun h w hw 𝒜 h𝒜 hinter ↦ ?_⟩
  · obtain ⟨x, hx, hsup⟩ := exists_mem_eq_sup D hD (fun y ↦ ∑ A ∈ {A ∈ D.powerset | y ∈ A}, w A)
    exact ⟨x, hx, hsup ▸ h w hw h𝒜 hinter⟩
  · obtain ⟨x, hx, hle⟩ := h w hw h𝒜 hinter
    exact hle.trans (le_sup (f := fun y ↦ ∑ A ∈ {A ∈ D.powerset | y ∈ A}, w A) hx)

/-- If `HasMonotoneCubeStarBoundOn D` holds and `𝒜 ⊆ D.powerset` is a nonempty intersecting
family, then some `x ∈ D` attains a principal-star weight at least `∑ A ∈ 𝒜, w A`. -/
theorem HasMonotoneCubeStarBoundOn.exists_mem_of_nonempty {D : Finset α}
    (h : HasMonotoneCubeStarBoundOn D) {w : Finset α → ℕ}
    (hw : ∀ ⦃A B⦄, A ⊆ B → B ⊆ D → w B ≤ w A) {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ D.powerset)
    (hinter : (𝒜 : Set (Finset α)).Intersecting) (h𝒜ne : 𝒜.Nonempty) :
    ∃ x ∈ D, ∑ A ∈ 𝒜, w A ≤ ∑ A ∈ {A ∈ D.powerset | x ∈ A}, w A := by
  obtain ⟨A, hA⟩ := h𝒜ne
  have hAne : A.Nonempty :=
    ne_empty_iff_nonempty.mp fun h0 ↦ hinter hA hA (h0 ▸ disjoint_empty_left ∅)
  obtain ⟨a, ha⟩ := hAne
  exact (hasMonotoneCubeStarBoundOn_iff_exists_mem ⟨a, mem_powerset.mp (h𝒜 hA) ha⟩).mp
    h w hw h𝒜 hinter

/-- If `HasMonotoneCubeStarBoundOn D` holds and every principal star on `D` has weight at most `M`,
then every intersecting family `𝒜 ⊆ D.powerset` also has weight at most `M`. -/
theorem HasMonotoneCubeStarBoundOn.sum_le_of_forall_star_le {D : Finset α}
    (h : HasMonotoneCubeStarBoundOn D) {w : Finset α → ℕ}
    (hw : ∀ ⦃A B⦄, A ⊆ B → B ⊆ D → w B ≤ w A) {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ D.powerset)
    (hinter : (𝒜 : Set (Finset α)).Intersecting)
    {M : ℕ} (hM : ∀ x ∈ D, ∑ A ∈ {A ∈ D.powerset | x ∈ A}, w A ≤ M) :
    ∑ A ∈ 𝒜, w A ≤ M :=
  (h w hw h𝒜 hinter).trans (Finset.sup_le hM)

/-- Global monotone-weighted Boolean cube star bound on `Fin n` for every `n : ℕ`. -/
def HasMonotoneCubeStarBound : Prop :=
  ∀ n : ℕ, HasMonotoneCubeStarBoundOn (univ : Finset (Fin n))

/-- Definitional unfolding of `Finset.HasMonotoneCubeStarBound`. -/
theorem hasMonotoneCubeStarBound_def :
    HasMonotoneCubeStarBound = ∀ n : ℕ, HasMonotoneCubeStarBoundOn (univ : Finset (Fin n)) := rfl

/-- Characterization of `Finset.HasMonotoneCubeStarBound`. -/
@[grind =]
theorem hasMonotoneCubeStarBound_iff :
    HasMonotoneCubeStarBound ↔
      ∀ n : ℕ, HasMonotoneCubeStarBoundOn (univ : Finset (Fin n)) := Iff.rfl

/-- Chvátal's downset star bound on a finite ground set `D`: for every downward-closed family
`𝒟 ⊆ D.powerset` and every intersecting subfamily `𝒜 ⊆ 𝒟`, `#𝒜` is bounded above by the supremum
of principal-star sizes `#{A ∈ 𝒟 | x ∈ A}` over `x ∈ D`. -/
def HasChvatalStarBoundOn (D : Finset α) : Prop :=
  ∀ ⦃𝒟 : Finset (Finset α)⦄, 𝒟 ⊆ D.powerset → IsLowerSet (𝒟 : Set (Finset α)) →
    ∀ ⦃𝒜 : Finset (Finset α)⦄, 𝒜 ⊆ 𝒟 → (𝒜 : Set (Finset α)).Intersecting →
      #𝒜 ≤ D.sup fun x ↦ #{A ∈ 𝒟 | x ∈ A}

/-- Definitional unfolding of `Finset.HasChvatalStarBoundOn`. -/
theorem hasChvatalStarBoundOn_def (D : Finset α) :
    HasChvatalStarBoundOn D =
      (∀ ⦃𝒟 : Finset (Finset α)⦄, 𝒟 ⊆ D.powerset → IsLowerSet (𝒟 : Set (Finset α)) →
        ∀ ⦃𝒜 : Finset (Finset α)⦄, 𝒜 ⊆ 𝒟 → (𝒜 : Set (Finset α)).Intersecting →
          #𝒜 ≤ D.sup fun x ↦ #{A ∈ 𝒟 | x ∈ A}) := rfl

/-- Characterization of `Finset.HasChvatalStarBoundOn`. -/
@[grind =]
theorem hasChvatalStarBoundOn_iff {D : Finset α} :
    HasChvatalStarBoundOn D ↔
      ∀ ⦃𝒟 : Finset (Finset α)⦄, 𝒟 ⊆ D.powerset → IsLowerSet (𝒟 : Set (Finset α)) →
        ∀ ⦃𝒜 : Finset (Finset α)⦄, 𝒜 ⊆ 𝒟 → (𝒜 : Set (Finset α)).Intersecting →
          #𝒜 ≤ D.sup fun x ↦ #{A ∈ 𝒟 | x ∈ A} := Iff.rfl

/-- On a nonempty ground set `D`, `HasChvatalStarBoundOn D` is equivalent to the existence of
`x ∈ D` whose star in each downset `𝒟 ⊆ D.powerset` has cardinality at least `#𝒜`. -/
theorem hasChvatalStarBoundOn_iff_exists_mem {D : Finset α} (hD : D.Nonempty) :
    HasChvatalStarBoundOn D ↔
      ∀ ⦃𝒟 : Finset (Finset α)⦄, 𝒟 ⊆ D.powerset → IsLowerSet (𝒟 : Set (Finset α)) →
        ∀ ⦃𝒜 : Finset (Finset α)⦄, 𝒜 ⊆ 𝒟 → (𝒜 : Set (Finset α)).Intersecting →
          ∃ x ∈ D, #𝒜 ≤ #{A ∈ 𝒟 | x ∈ A} := by
  refine ⟨fun h 𝒟 h𝒟 hlow 𝒜 h𝒜 hinter ↦ ?_, fun h 𝒟 h𝒟 hlow 𝒜 h𝒜 hinter ↦ ?_⟩
  · obtain ⟨x, hx, hsup⟩ := exists_mem_eq_sup D hD (fun y ↦ #{A ∈ 𝒟 | y ∈ A})
    exact ⟨x, hx, hsup ▸ h h𝒟 hlow h𝒜 hinter⟩
  · obtain ⟨x, hx, hle⟩ := h h𝒟 hlow h𝒜 hinter
    exact hle.trans (le_sup (f := fun y ↦ #{A ∈ 𝒟 | y ∈ A}) hx)

/-- If `HasChvatalStarBoundOn D` holds and every principal star in a downset `𝒟 ⊆ D.powerset` has
cardinality at most `M`, then every intersecting subfamily `𝒜 ⊆ 𝒟` satisfies `#𝒜 ≤ M`. -/
theorem HasChvatalStarBoundOn.card_le_of_forall_star_le {D : Finset α}
    (h : HasChvatalStarBoundOn D) {𝒟 : Finset (Finset α)} (h𝒟 : 𝒟 ⊆ D.powerset)
    (hlow : IsLowerSet (𝒟 : Set (Finset α))) {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ 𝒟)
    (hinter : (𝒜 : Set (Finset α)).Intersecting) {M : ℕ}
    (hM : ∀ x ∈ D, #{A ∈ 𝒟 | x ∈ A} ≤ M) :
    #𝒜 ≤ M :=
  (h h𝒟 hlow h𝒜 hinter).trans (Finset.sup_le hM)

/-- Global Chvátal downset star bound on `Fin n` for every `n : ℕ`. -/
def HasChvatalStarBound : Prop :=
  ∀ n : ℕ, HasChvatalStarBoundOn (univ : Finset (Fin n))

/-- Definitional unfolding of `Finset.HasChvatalStarBound`. -/
theorem hasChvatalStarBound_def :
    HasChvatalStarBound = ∀ n : ℕ, HasChvatalStarBoundOn (univ : Finset (Fin n)) := rfl

/-- Characterization of `Finset.HasChvatalStarBound`. -/
@[grind =]
theorem hasChvatalStarBound_iff :
    HasChvatalStarBound ↔ ∀ n : ℕ, HasChvatalStarBoundOn (univ : Finset (Fin n)) := Iff.rfl

end StarBoundPredicates

/-! ### 2. Equivariance under embeddings and universal finite-set transfer -/

section Equivariance

private noncomputable def extendEmb {α β γ : Type*} [Zero γ] (f : α ↪ β) (g : α → γ) (b : β) : γ :=
  by classical exact if h : ∃ a : α, f a = b then g h.choose else 0

private lemma extendEmb_apply {α β γ : Type*} [Zero γ] (f : α ↪ β) (g : α → γ) (a : α) :
    extendEmb f g (f a) = g a := by
  classical
  have ha : ∃ x : α, f x = f a := ⟨a, rfl⟩
  simp only [extendEmb, dite_eq_left ha]
  exact congrArg g (f.injective ha.choose_spec)

private lemma extendEmb_map_apply {α β γ : Type*} [Zero γ] (f : α ↪ β)
    (g : Finset α → γ) (S : Finset α) :
    extendEmb (mapEmbedding f).toEmbedding g (S.map f) = g S :=
  extendEmb_apply (mapEmbedding f).toEmbedding g S

private lemma powerset_map_eq {α β : Type*} (f : α ↪ β) (D : Finset α) :
    (D.map f).powerset = D.powerset.map (mapEmbedding f).toEmbedding := by
  classical
  ext S'; simp only [mem_powerset, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  refine ⟨fun hS' ↦ ⟨{x ∈ D | f x ∈ S'}, filter_subset _ D, ?_⟩,
    fun ⟨_, hSD, h⟩ ↦ h ▸ map_subset_map.mpr hSD⟩
  ext y; simp only [mem_map, mem_filter]
  exact ⟨fun ⟨_, ⟨_, hfx⟩, hxy⟩ ↦ hxy ▸ hfx,
    fun hy ↦ let ⟨x, hxD, hxy⟩ := mem_map.mp (hS' hy); ⟨x, ⟨hxD, hxy.symm ▸ hy⟩, hxy⟩⟩

private lemma exists_preimage_subset_powerset {α β : Type*} (f : α ↪ β) {D : Finset α}
    {𝒜' : Finset (Finset β)} (h𝒜' : 𝒜' ⊆ (D.map f).powerset) :
    ∃ 𝒜 : Finset (Finset α), 𝒜 ⊆ D.powerset ∧ 𝒜.map (mapEmbedding f).toEmbedding = 𝒜' := by
  classical
  refine ⟨{A ∈ D.powerset | A.map f ∈ 𝒜'}, filter_subset _ _, ?_⟩
  ext S'; simp only [mem_map, mem_filter, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  refine ⟨fun ⟨_, ⟨_, hA⟩, hAS⟩ ↦ hAS ▸ hA, fun hS' ↦ ?_⟩
  obtain ⟨A, hAD, hAS⟩ := mem_map.mp (powerset_map_eq f D ▸ h𝒜' hS')
  simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply] at hAS
  exact ⟨A, ⟨hAD, hAS.symm ▸ hS'⟩, hAS⟩

private lemma intersecting_map_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (𝒜 : Finset (Finset α)) :
    ((𝒜.map (mapEmbedding f).toEmbedding : Finset (Finset β)) : Set (Finset β)).Intersecting ↔
      (𝒜 : Set (Finset α)).Intersecting := by
  refine ⟨fun h A hA B hB hdisj ↦ h (mem_map.mpr ⟨A, hA, rfl⟩) (mem_map.mpr ⟨B, hB, rfl⟩) ?_,
    fun h A' hA' B' hB' hdisj ↦ ?_⟩
  · refine disjoint_left.mpr fun _ hyA hyB ↦ ?_
    obtain ⟨a, haA, rfl⟩ := mem_map.mp hyA; obtain ⟨b, hbB, hba⟩ := mem_map.mp hyB
    exact disjoint_left.mp hdisj haA (f.injective hba ▸ hbB)
  · obtain ⟨A, hA, rfl⟩ := mem_map.mp hA'; obtain ⟨B, hB, rfl⟩ := mem_map.mp hB'
    exact h hA hB (disjoint_left.mpr fun a haA haB ↦
      disjoint_left.mp hdisj (mem_map.mpr ⟨a, haA, rfl⟩) (mem_map.mpr ⟨a, haB, rfl⟩))

private lemma isLowerSet_map_iff {α β : Type*} (f : α ↪ β) (𝒟 : Finset (Finset α)) :
    IsLowerSet
        ((𝒟.map (mapEmbedding f).toEmbedding : Finset (Finset β)) : Set (Finset β)) ↔
      IsLowerSet (𝒟 : Set (Finset α)) := by
  classical
  refine ⟨fun h A B hBA hA ↦ ?_, fun h A' B' hBA hA' ↦ ?_⟩
  · obtain ⟨C, hC, hCB⟩ := mem_map.mp (h (map_subset_map.mpr hBA) (mem_map.mpr ⟨A, hA, rfl⟩))
    exact ((mapEmbedding f).injective hCB) ▸ hC
  · obtain ⟨A, hA, rfl⟩ := mem_map.mp hA'
    have hB' : B' = ({x ∈ A | f x ∈ B'}).map f := by
      ext y; simp only [mem_map, mem_filter]
      exact ⟨fun hy ↦ let ⟨x, hxA, hxy⟩ := mem_map.mp (hBA hy); ⟨x, ⟨hxA, hxy.symm ▸ hy⟩, hxy⟩,
        fun ⟨_, ⟨_, hfx⟩, hxy⟩ ↦ hxy ▸ hfx⟩
    rw [mem_coe, hB']
    exact mem_map.mpr ⟨{x ∈ A | f x ∈ B'}, h (filter_subset _ A) hA, rfl⟩

private lemma filter_mem_map_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (𝒟 : Finset (Finset α)) (x : α) :
    {A' ∈ 𝒟.map (mapEmbedding f).toEmbedding | f x ∈ A'} =
      ({A ∈ 𝒟 | x ∈ A}).map (mapEmbedding f).toEmbedding := by
  ext A'; simp only [mem_filter, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  refine ⟨fun ⟨⟨A, hA, hEq⟩, hfx⟩ ↦ ?_, fun ⟨A, ⟨hA, hxA⟩, hEq⟩ ↦
    ⟨⟨A, hA, hEq⟩, hEq ▸ mem_map.mpr ⟨x, hxA, rfl⟩⟩⟩
  subst hEq; obtain ⟨a, haA, hfa⟩ := mem_map.mp hfx
  exact ⟨A, ⟨hA, f.injective hfa ▸ haA⟩, rfl⟩

private noncomputable def finCardEmbedding {α : Type*} (D : Finset α) : Fin #D ↪ α where
  toFun i := ((D.equivFin).symm i).val
  inj' _ _ hij := (D.equivFin).symm.injective (Subtype.ext hij)

private lemma univ_map_finCardEmbedding {α : Type*} (D : Finset α) :
    univ.map (finCardEmbedding D) = D := by
  ext x; simp only [mem_map, mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((D.equivFin).symm i).property, fun hx ↦ ⟨D.equivFin ⟨x, hx⟩, ?_⟩⟩
  change ((D.equivFin).symm (D.equivFin ⟨x, hx⟩)).val = x; rw [Equiv.symm_apply_apply]

private lemma univ_map_ulift.{u} (n : ℕ) :
    (univ : Finset (Fin n)).map Equiv.ulift.{u}.symm.toEmbedding =
      (univ : Finset (ULift.{u} (Fin n))) := by ext x; simp

/-- `Finset.HasUpwardStarFlow` is invariant under pushing both the ground set and family forward
along any injection `f : α ↪ β`. -/
theorem hasUpwardStarFlow_map {α β : Type*} (f : α ↪ β) (D : Finset α) (𝒜 : Finset (Finset α)) :
    HasUpwardStarFlow (D.map f) (𝒜.map (mapEmbedding f).toEmbedding) ↔ HasUpwardStarFlow D 𝒜 := by
  constructor
  · rintro (hempty | ⟨lam', F', hlam0, hlam1, hF0, hFsupp, hFsum, hFcap⟩)
    · exact Or.inl (map_eq_empty.mp hempty)
    · refine Or.inr ⟨fun x ↦ lam' (f x), fun S T ↦ F' (S.map f) (T.map f),
        fun x hx ↦ hlam0 (f x) (mem_map.mpr ⟨x, hx, rfl⟩), by rwa [← sum_map D f lam'],
        fun S hS T hT ↦ hF0 _ (powerset_map_eq f D ▸ mem_map.mpr ⟨S, hS, rfl⟩) _
          (mem_map.mpr ⟨T, hT, rfl⟩),
        fun S hS T hT hne ↦ map_subset_map.mp (hFsupp _
          (powerset_map_eq f D ▸ mem_map.mpr ⟨S, hS, rfl⟩) _ (mem_map.mpr ⟨T, hT, rfl⟩) hne),
        fun T hT ↦ by
          have hsum := hFsum (T.map f) (mem_map.mpr ⟨T, hT, rfl⟩)
          rwa [powerset_map_eq, sum_map] at hsum,
        fun S hS ↦ by
          have hcap := hFcap (S.map f) (powerset_map_eq f D ▸ mem_map.mpr ⟨S, hS, rfl⟩)
          rwa [sum_map, sum_map] at hcap⟩
  · rintro (rfl | ⟨lam, F, hlam0, hlam1, hF0, hFsupp, hFsum, hFcap⟩)
    · simp
    · let F' : Finset β → Finset β → ℝ := fun S' T' ↦
        extendEmb (mapEmbedding f).toEmbedding
          (fun S ↦ extendEmb (mapEmbedding f).toEmbedding (F S) T') S'
      have hF' : ∀ S T : Finset α, F' (S.map f) (T.map f) = F S T := fun S T ↦ by
        simp only [F', extendEmb_map_apply]
      refine Or.inr ⟨extendEmb f lam, F',
        fun _ hy ↦ by
          obtain ⟨x, hxD, rfl⟩ := mem_map.mp hy; rw [extendEmb_apply]; exact hlam0 x hxD,
        by rw [sum_map]; simpa only [extendEmb_apply] using hlam1,
        fun _ hS' _ hT' ↦ by
          obtain ⟨S, hS, rfl⟩ := mem_map.mp (powerset_map_eq f D ▸ hS')
          obtain ⟨T, hT, rfl⟩ := mem_map.mp hT'
          simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, hF']; exact hF0 S hS T hT,
        fun _ hS' _ hT' hne ↦ by
          obtain ⟨S, hS, rfl⟩ := mem_map.mp (powerset_map_eq f D ▸ hS')
          obtain ⟨T, hT, rfl⟩ := mem_map.mp hT'
          simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, hF'] at hne ⊢
          exact map_subset_map.mpr (hFsupp S hS T hT hne),
        fun _ hT' ↦ by
          obtain ⟨T, hT, rfl⟩ := mem_map.mp hT'; rw [powerset_map_eq, sum_map]
          simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, hF'] using hFsum T hT,
        fun _ hS' ↦ by
          obtain ⟨S, hS, rfl⟩ := mem_map.mp (powerset_map_eq f D ▸ hS')
          simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply]; rw [sum_map, sum_map]
          simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, hF', extendEmb_apply] using
            hFcap S hS⟩

/-- `Finset.HasKleitmanUpwardFlowOn` is invariant under pushing the ground set forward along any
injection `f : α ↪ β`. -/
theorem hasKleitmanUpwardFlowOn_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (D : Finset α) :
    HasKleitmanUpwardFlowOn (D.map f) ↔ HasKleitmanUpwardFlowOn D := by
  refine ⟨fun h 𝒜 h𝒜 hinter ↦ (hasUpwardStarFlow_map f D 𝒜).mp
    (h (powerset_map_eq f D ▸ map_subset_map.mpr h𝒜) ((intersecting_map_iff f 𝒜).mpr hinter)),
    fun h 𝒜' h𝒜' hinter' ↦ ?_⟩
  obtain ⟨𝒜, h𝒜, rfl⟩ := exists_preimage_subset_powerset f h𝒜'
  exact (hasUpwardStarFlow_map f D 𝒜).mpr (h h𝒜 ((intersecting_map_iff f 𝒜).mp hinter'))

/-- From `HasKleitmanUpwardFlow`, deduce `HasKleitmanUpwardFlowOn D` for any finite set `D`. -/
theorem HasKleitmanUpwardFlow.on_finset {α : Type*} [DecidableEq α]
    (h : HasKleitmanUpwardFlow) (D : Finset α) : HasKleitmanUpwardFlowOn D := by
  rw [← univ_map_finCardEmbedding D, hasKleitmanUpwardFlowOn_map]; exact h #D

/-- `HasKleitmanUpwardFlow` holds on all `Fin n` iff `HasKleitmanUpwardFlowOn D` holds on every
finite ground set `D` in an arbitrary universe `u`. -/
theorem hasKleitmanUpwardFlow_iff_forall_finset.{u} :
    HasKleitmanUpwardFlow ↔
      ∀ (α : Type u) [DecidableEq α] (D : Finset α), HasKleitmanUpwardFlowOn D := by
  refine ⟨fun h _ _ D ↦ h.on_finset D, fun h n ↦ ?_⟩
  rw [← hasKleitmanUpwardFlowOn_map Equiv.ulift.{u}.symm.toEmbedding, univ_map_ulift]
  exact h (ULift.{u} (Fin n)) univ

/-- `Finset.HasMonotoneCubeStarBoundOn` is invariant under pushing the ground set forward along
any injection `f : α ↪ β`. -/
theorem hasMonotoneCubeStarBoundOn_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (D : Finset α) :
    HasMonotoneCubeStarBoundOn (D.map f) ↔ HasMonotoneCubeStarBoundOn D := by
  have hsup_eq : ∀ w' : Finset β → ℕ,
      (D.map f).sup (fun y ↦ ∑ A' ∈ {A' ∈ (D.map f).powerset | y ∈ A'}, w' A') =
        D.sup (fun x ↦ ∑ A ∈ {A ∈ D.powerset | x ∈ A}, w' (A.map f)) := fun w' ↦ by
    rw [sup_map]; refine sup_congr rfl fun x _ ↦ ?_
    dsimp only [Function.comp_apply]; rw [powerset_map_eq, filter_mem_map_eq, sum_map]; rfl
  refine ⟨fun h w hw 𝒜 h𝒜 hinter ↦ ?_, fun h w' hw' 𝒜' h𝒜' hinter' ↦ ?_⟩
  · let w' : Finset β → ℕ := extendEmb (mapEmbedding f).toEmbedding w
    have hw'_anti : ∀ ⦃A' B'⦄, A' ⊆ B' → B' ⊆ D.map f → w' B' ≤ w' A' := fun A' B' hAB hBD ↦ by
      obtain ⟨A, _, rfl⟩ := mem_map.mp (powerset_map_eq f D ▸ mem_powerset.mpr (hAB.trans hBD))
      obtain ⟨B, hB, rfl⟩ := mem_map.mp (powerset_map_eq f D ▸ mem_powerset.mpr hBD)
      simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, w', extendEmb_map_apply] at hAB ⊢
      exact hw (map_subset_map.mp hAB) (mem_powerset.mp hB)
    have hbound := h w' hw'_anti (powerset_map_eq f D ▸ map_subset_map.mpr h𝒜)
      ((intersecting_map_iff f 𝒜).mpr hinter)
    rw [sum_map, hsup_eq] at hbound
    simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, w', extendEmb_map_apply] using
      hbound
  · obtain ⟨𝒜, h𝒜, rfl⟩ := exists_preimage_subset_powerset f h𝒜'
    have hbound := h (fun A ↦ w' (A.map f))
      (fun _ _ hAB hBD ↦ hw' (map_subset_map.mpr hAB) (map_subset_map.mpr hBD))
      h𝒜 ((intersecting_map_iff f 𝒜).mp hinter')
    rwa [sum_map, hsup_eq]

/-- From `HasMonotoneCubeStarBound`, deduce `HasMonotoneCubeStarBoundOn D` for any `D`. -/
theorem HasMonotoneCubeStarBound.on_finset {α : Type*} [DecidableEq α]
    (h : HasMonotoneCubeStarBound) (D : Finset α) : HasMonotoneCubeStarBoundOn D := by
  rw [← univ_map_finCardEmbedding D, hasMonotoneCubeStarBoundOn_map]; exact h #D

/-- `HasMonotoneCubeStarBound` holds on all `Fin n` iff `HasMonotoneCubeStarBoundOn D` holds on
every finite ground set `D` in an arbitrary universe `u`. -/
theorem hasMonotoneCubeStarBound_iff_forall_finset.{u} :
    HasMonotoneCubeStarBound ↔
      ∀ (α : Type u) [DecidableEq α] (D : Finset α), HasMonotoneCubeStarBoundOn D := by
  refine ⟨fun h _ _ D ↦ h.on_finset D, fun h n ↦ ?_⟩
  rw [← hasMonotoneCubeStarBoundOn_map Equiv.ulift.{u}.symm.toEmbedding, univ_map_ulift]
  exact h (ULift.{u} (Fin n)) univ

/-- `Finset.HasChvatalStarBoundOn` is invariant under pushing the ground set forward along any
injection `f : α ↪ β`. -/
theorem hasChvatalStarBoundOn_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (D : Finset α) :
    HasChvatalStarBoundOn (D.map f) ↔ HasChvatalStarBoundOn D := by
  have hsup_eq : ∀ 𝒟 : Finset (Finset α),
      (D.map f).sup (fun y ↦ #{A' ∈ 𝒟.map (mapEmbedding f).toEmbedding | y ∈ A'}) =
        D.sup (fun x ↦ #{A ∈ 𝒟 | x ∈ A}) := fun 𝒟 ↦ by
    rw [sup_map]; refine sup_congr rfl fun x _ ↦ ?_
    dsimp only [Function.comp_apply]; rw [filter_mem_map_eq, card_map]
  refine ⟨fun h 𝒟 h𝒟 hlow 𝒜 h𝒜 hinter ↦ ?_, fun h 𝒟' h𝒟' hlow' 𝒜' h𝒜' hinter' ↦ ?_⟩
  · have hbound := h (powerset_map_eq f D ▸ map_subset_map.mpr h𝒟)
      ((isLowerSet_map_iff f 𝒟).mpr hlow) (map_subset_map.mpr h𝒜)
      ((intersecting_map_iff f 𝒜).mpr hinter)
    rwa [card_map, hsup_eq] at hbound
  · obtain ⟨𝒟, h𝒟, rfl⟩ := exists_preimage_subset_powerset f h𝒟'
    obtain ⟨𝒜, _, rfl⟩ := exists_preimage_subset_powerset f (h𝒜'.trans h𝒟')
    have hbound := h h𝒟 ((isLowerSet_map_iff f 𝒟).mp hlow') (map_subset_map.mp h𝒜')
      ((intersecting_map_iff f 𝒜).mp hinter')
    rwa [card_map, hsup_eq]

/-- From `HasChvatalStarBound`, deduce `HasChvatalStarBoundOn D` for any finite set `D`. -/
theorem HasChvatalStarBound.on_finset {α : Type*} [DecidableEq α]
    (h : HasChvatalStarBound) (D : Finset α) : HasChvatalStarBoundOn D := by
  rw [← univ_map_finCardEmbedding D, hasChvatalStarBoundOn_map]; exact h #D

/-- `HasChvatalStarBound` holds on all `Fin n` iff `HasChvatalStarBoundOn D` holds on every finite
ground set `D` in an arbitrary universe `u`. -/
theorem hasChvatalStarBound_iff_forall_finset.{u} :
    HasChvatalStarBound ↔
      ∀ (α : Type u) [DecidableEq α] (D : Finset α), HasChvatalStarBoundOn D := by
  refine ⟨fun h _ _ D ↦ h.on_finset D, fun h n ↦ ?_⟩
  rw [← hasChvatalStarBoundOn_map Equiv.ulift.{u}.symm.toEmbedding, univ_map_ulift]
  exact h (ULift.{u} (Fin n)) univ

/-- Ground-set-free form of `HasChvatalStarBound`: for any finite downset `𝒟` and any intersecting
subfamily `𝒜 ⊆ 𝒟`, `#𝒜` is bounded above by the supremum of principal-star sizes over
`𝒟.biUnion id`. -/
theorem HasChvatalStarBound.card_le_sup_biUnion {α : Type*} [DecidableEq α]
    (h : HasChvatalStarBound) {𝒟 𝒜 : Finset (Finset α)}
    (hlow : IsLowerSet (𝒟 : Set (Finset α))) (h𝒜 : 𝒜 ⊆ 𝒟)
    (hinter : (𝒜 : Set (Finset α)).Intersecting) :
    #𝒜 ≤ (𝒟.biUnion id).sup fun x ↦ #{A ∈ 𝒟 | x ∈ A} :=
  h.on_finset (𝒟.biUnion id) (fun A hA ↦ mem_powerset.mpr fun _ hx ↦ mem_biUnion.mpr ⟨A, hA, hx⟩)
    hlow h𝒜 hinter

end Equivariance

/-! ### 3. The Kleitman → monotone-cube → Chvátal implication hierarchy -/

section Hierarchy

variable {α : Type*} [DecidableEq α]

/-- **Flow-to-weight domination (real weights)**: if `𝒜 ⊆ D.powerset` admits an upward star flow
and `w : Finset α → ℝ` is nonnegative and antitone on `D.powerset`, then any nonnegative upper
bound `M` on all principal-star sums `∑ A ∈ {A ∈ D.powerset | x ∈ A}, w A` (`x ∈ D`) also bounds
`∑ A ∈ 𝒜, w A`. -/
theorem HasUpwardStarFlow.sum_le_of_antitone_real {D : Finset α} {𝒜 : Finset (Finset α)}
    {w : Finset α → ℝ} {M : ℝ} (h𝒜 : 𝒜 ⊆ D.powerset) (hflow : HasUpwardStarFlow D 𝒜)
    (hw_nonneg : ∀ A ∈ D.powerset, 0 ≤ w A) (hw_anti : ∀ ⦃A B⦄, A ⊆ B → B ⊆ D → w B ≤ w A)
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ D, ∑ A ∈ {A ∈ D.powerset | x ∈ A}, w A ≤ M) :
    ∑ A ∈ 𝒜, w A ≤ M := by
  rcases hflow with rfl | ⟨lam, F, hlam0, hlam1, hF0, hFsupp, hFsum, hFcap⟩
  · simpa using hM0
  · calc ∑ T ∈ 𝒜, w T
        = ∑ T ∈ 𝒜, ∑ S ∈ D.powerset, F S T * w T :=
            sum_congr rfl fun T hT ↦ by rw [← sum_mul, hFsum T hT, one_mul]
      _ ≤ ∑ T ∈ 𝒜, ∑ S ∈ D.powerset, F S T * w S :=
            sum_le_sum fun T hT ↦ sum_le_sum fun S hS ↦ by
              by_cases h0 : F S T = 0
              · simp [h0]
              · exact mul_le_mul_of_nonneg_left
                  (hw_anti (hFsupp S hS T hT h0) (mem_powerset.mp (h𝒜 hT))) (hF0 S hS T hT)
      _ = ∑ S ∈ D.powerset, (∑ T ∈ 𝒜, F S T) * w S := by
            rw [sum_comm]; exact sum_congr rfl fun S _ ↦ (sum_mul ..).symm
      _ ≤ ∑ S ∈ D.powerset, (∑ x ∈ S, lam x) * w S :=
            sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_right (hFcap S hS) (hw_nonneg S hS)
      _ = ∑ S ∈ D.powerset, ∑ x ∈ D, if x ∈ S then lam x * w S else 0 :=
            sum_congr rfl fun S hS ↦ by
              rw [sum_mul, ← sum_filter]
              have hfilt : {x ∈ D | x ∈ S} = S := by
                ext x; simp only [mem_filter, and_iff_right_iff_imp]
                exact fun hx ↦ mem_powerset.mp hS hx
              rw [hfilt]
      _ = ∑ x ∈ D, lam x * ∑ S ∈ {S ∈ D.powerset | x ∈ S}, w S := by
            rw [sum_comm]; exact sum_congr rfl fun x _ ↦ by rw [← sum_filter, mul_sum]
      _ ≤ ∑ x ∈ D, lam x * M :=
            sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hM x hx) (hlam0 x hx)
      _ = M := by rw [← sum_mul, hlam1, one_mul]

/-- Existential real-weight star domination on any nonempty finite ground set `D`: if
`𝒜 ⊆ D.powerset` admits an upward star flow and `w : Finset α → ℝ` is nonnegative and antitone on
`D.powerset`, then some `x ∈ D` has principal-star weight at least `∑ A ∈ 𝒜, w A`. -/
theorem HasUpwardStarFlow.exists_mem_sum_le_of_antitone_real {D : Finset α}
    {𝒜 : Finset (Finset α)} {w : Finset α → ℝ} (hD : D.Nonempty) (h𝒜 : 𝒜 ⊆ D.powerset)
    (hflow : HasUpwardStarFlow D 𝒜) (hw_nonneg : ∀ A ∈ D.powerset, 0 ≤ w A)
    (hw_anti : ∀ ⦃A B⦄, A ⊆ B → B ⊆ D → w B ≤ w A) :
    ∃ x ∈ D, ∑ A ∈ 𝒜, w A ≤ ∑ A ∈ {A ∈ D.powerset | x ∈ A}, w A := by
  obtain ⟨x, hx, hmax⟩ := exists_max_image D (fun y ↦ ∑ A ∈ {A ∈ D.powerset | y ∈ A}, w A) hD
  exact ⟨x, hx, hflow.sum_le_of_antitone_real h𝒜 hw_nonneg hw_anti
    (sum_nonneg fun A hA ↦ hw_nonneg A (mem_filter.mp hA).1) hmax⟩

/-- **Flow-to-weight domination (`ℕ` weights)**: if `𝒜 ⊆ D.powerset` admits an upward star flow
and `w : Finset α → ℕ` is antitone on `D.powerset`, then `∑ A ∈ 𝒜, w A` is bounded above by the
supremum of principal-star weights over `x ∈ D`. -/
theorem HasUpwardStarFlow.sum_le_sup_of_antitone_nat {D : Finset α} {𝒜 : Finset (Finset α)}
    {w : Finset α → ℕ} (h𝒜 : 𝒜 ⊆ D.powerset) (hflow : HasUpwardStarFlow D 𝒜)
    (hw : ∀ ⦃A B⦄, A ⊆ B → B ⊆ D → w B ≤ w A) :
    ∑ A ∈ 𝒜, w A ≤ D.sup fun x ↦ ∑ A ∈ {A ∈ D.powerset | x ∈ A}, w A := by
  have hreal : ∑ A ∈ 𝒜, (w A : ℝ) ≤
      ((D.sup fun x ↦ ∑ A ∈ {A ∈ D.powerset | x ∈ A}, w A : ℕ) : ℝ) :=
    hflow.sum_le_of_antitone_real h𝒜 (fun A _ ↦ Nat.cast_nonneg (w A))
      (fun _ _ hAB hBD ↦ Nat.cast_le.mpr (hw hAB hBD)) (Nat.cast_nonneg _)
      (fun x hx ↦ by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr (le_sup (f := fun y ↦ ∑ A ∈ {A ∈ D.powerset | y ∈ A}, w A) hx))
  rw [← Nat.cast_sum] at hreal; exact Nat.cast_le.mp hreal

/-- Kleitman's upward star-flow property on `D` implies the monotone-weighted cube star bound. -/
theorem HasKleitmanUpwardFlowOn.hasMonotoneCubeStarBoundOn {D : Finset α}
    (h : HasKleitmanUpwardFlowOn D) : HasMonotoneCubeStarBoundOn D :=
  fun _ hw _ h𝒜 hinter ↦ (h h𝒜 hinter).sum_le_sup_of_antitone_nat h𝒜 hw

/-- Globally, `HasKleitmanUpwardFlow` implies `HasMonotoneCubeStarBound`. -/
theorem HasKleitmanUpwardFlow.hasMonotoneCubeStarBound (h : HasKleitmanUpwardFlow) :
    HasMonotoneCubeStarBound := fun n ↦ (h n).hasMonotoneCubeStarBoundOn

/-- On any finite ground set `D`, the monotone-weighted Boolean cube star bound implies Chvátal's
downset star bound (via `{0, 1}` downset indicator weights). -/
theorem HasMonotoneCubeStarBoundOn.hasChvatalStarBoundOn {D : Finset α}
    (h : HasMonotoneCubeStarBoundOn D) : HasChvatalStarBoundOn D := by
  intro 𝒟 h𝒟 hlow 𝒜 h𝒜 hinter
  let w : Finset α → ℕ := fun A ↦ if A ∈ 𝒟 then 1 else 0
  have hw : ∀ ⦃A B⦄, A ⊆ B → B ⊆ D → w B ≤ w A := fun _ _ hAB _ ↦ by
    simp only [w]; split_ifs with hB hA <;> first | omega | exact absurd (hlow hAB hB) hA
  have hbound := h w hw (h𝒜.trans h𝒟) hinter
  have hL : ∑ A ∈ 𝒜, w A = #𝒜 := by
    rw [sum_congr rfl fun A hA ↦ ite_eq_left (h𝒜 hA), sum_const, smul_eq_mul, mul_one]
  have hR : (D.sup fun x ↦ ∑ A ∈ {A ∈ D.powerset | x ∈ A}, w A) =
      D.sup fun x ↦ #{A ∈ 𝒟 | x ∈ A} := sup_congr rfl fun x _ ↦ by
    simp only [w, sum_boole, Nat.cast_id]; congr 1; ext A; simp only [mem_filter]
    exact ⟨fun ⟨⟨_, hxA⟩, hA𝒟⟩ ↦ ⟨hA𝒟, hxA⟩, fun ⟨hA𝒟, hxA⟩ ↦ ⟨⟨h𝒟 hA𝒟, hxA⟩, hA𝒟⟩⟩
  rwa [hL, hR] at hbound

/-- Globally, `HasMonotoneCubeStarBound` implies `HasChvatalStarBound`. -/
theorem HasMonotoneCubeStarBound.hasChvatalStarBound (h : HasMonotoneCubeStarBound) :
    HasChvatalStarBound := fun n ↦ (h n).hasChvatalStarBoundOn

end Hierarchy

/-! ### 4. Unconditional (under standard Lean axioms) cases (`#D ≤ 3` and size-antitone weights) -/

section UnconditionalCases

/-- On any 3-element ground set `D`, the majority family `{A ∈ D.powerset | 2 ≤ #A}` admits an
explicit `(1 / 3)`-uniform upward star flow: full weight `1` stays on `D`, weight `2 / 3` stays on
each pair `T`, and weight `1 / 6` flows from each singleton `{a} ⊆ T` into `T`. -/
theorem hasUpwardStarFlow_majority_of_card_eq_three {α : Type*} {D : Finset α} (hD : #D = 3) :
    HasUpwardStarFlow D {A ∈ D.powerset | 2 ≤ #A} := by
  classical
  let ℳ : Finset (Finset α) := {A ∈ D.powerset | 2 ≤ #A}
  let lam : α → ℝ := fun _ ↦ 1 / 3
  let F : Finset α → Finset α → ℝ := fun S T ↦
    if S = T ∧ #T = 3 then 1 else if S = T ∧ #T = 2 then 2 / 3
    else if S ⊆ T ∧ #S = 1 ∧ #T = 2 then 1 / 6 else 0
  refine Or.inr ⟨lam, F, fun _ _ ↦ by positivity, by simp [lam, hD],
    fun _ _ _ _ ↦ by simp only [F]; split_ifs <;> positivity,
    fun _ _ _ _ hne ↦ by
      simp only [F] at hne; split_ifs at hne with h1 h2 h3
      · exact h1.1 ▸ Subset.rfl
      · exact h2.1 ▸ Subset.rfl
      · exact h3.1
      · exact absurd rfl hne, ?_, ?_⟩
  · intro T hT
    have hTD : T ⊆ D := mem_powerset.mp (mem_filter.mp hT).1
    have hTge : 2 ≤ #T := (mem_filter.mp hT).2
    have hTle : #T ≤ 3 := hD ▸ card_le_card hTD
    rcases (by omega : #T = 3 ∨ #T = 2) with hT3 | hT2
    · rw [sum_eq_single T (fun _ _ hST ↦ by simp [F, hST, hT3])
        (fun hnot ↦ absurd (mem_powerset.mpr hTD) hnot)]; simp [F, hT3]
    · have hTeq : ∑ S ∈ D.powerset, F S T = F T T + ∑ S ∈ powersetCard 1 T, F S T := by
        have hdisj : Disjoint {T} (powersetCard 1 T) :=
          disjoint_singleton_left.mpr fun hmem ↦ by have := (mem_powersetCard.mp hmem).2; omega
        rw [← sum_singleton (f := fun S ↦ F S T), ← sum_union hdisj]
        refine (sum_subset (union_subset (singleton_subset_iff.mpr (mem_powerset.mpr hTD))
          fun _ hS ↦ mem_powerset.mpr ((mem_powersetCard.mp hS).1.trans hTD))
          fun _ _ hnot ↦ ?_).symm
        simp only [mem_union, mem_singleton, mem_powersetCard, not_or] at hnot
        simp [F, hT2, hnot.1, hnot.2]
      have hsecond : ∑ S ∈ powersetCard 1 T, F S T = 1 / 3 := by
        rw [sum_congr rfl fun S hS ↦ show F S T = 1 / 6 by
          obtain ⟨hST, hS1⟩ := mem_powersetCard.mp hS
          have hne : S ≠ T := fun hEq ↦ by subst hEq; omega
          simp [F, hT2, hne, hST, hS1], sum_const, card_powersetCard, hT2, Nat.choose_one_right]
        norm_num
      rw [hTeq, hsecond]; simp only [F, hT2]; norm_num
  · intro S hS
    have hSD : S ⊆ D := mem_powerset.mp hS
    have hSle : #S ≤ 3 := hD ▸ card_le_card hSD
    rw [show ∑ x ∈ S, lam x = (#S : ℝ) / 3 by simp [lam, div_eq_mul_inv]]
    rcases (by omega : #S = 0 ∨ #S = 1 ∨ 2 ≤ #S) with hS0 | hS1 | hS2
    · rw [sum_eq_zero fun T hT ↦ by
        have hT2 : 2 ≤ #T := (mem_filter.mp hT).2
        have hne : S ≠ T := fun hEq ↦ by subst hEq; omega
        simp [F, hne, hS0], hS0]; norm_num
    · obtain ⟨a, rfl⟩ := card_eq_one.mp hS1
      have haD : a ∈ D := hSD (mem_singleton_self a)
      have hterm : ∑ T ∈ ℳ, F {a} T = ∑ _T ∈ {T ∈ ℳ | {a} ⊆ T ∧ #T = 2}, (1 / 6 : ℝ) := by
        symm; rw [sum_filter]; refine sum_congr rfl fun T hT ↦ ?_
        have hT2 : 2 ≤ #T := (mem_filter.mp hT).2
        have hne : {a} ≠ T := fun hEq ↦ by
          have : #({a} : Finset α) = 1 := card_singleton a; subst hEq; omega
        simp [F, hne]
      have hsub : {T ∈ ℳ | {a} ⊆ T ∧ #T = 2} ⊆ (D.erase a).image (fun b ↦ ({a, b} : Finset α)) := by
        intro T hT; obtain ⟨hTℳ, haT, hT2⟩ := mem_filter.mp hT
        have haMem : a ∈ T := haT (mem_singleton_self a)
        obtain ⟨b, hb⟩ := card_eq_one.mp (by rw [card_erase_of_mem haMem, hT2])
        have hbMem : b ∈ T.erase a := hb ▸ mem_singleton_self b
        exact mem_image.mpr ⟨b, mem_erase.mpr ⟨(mem_erase.mp hbMem).1,
          mem_powerset.mp (mem_filter.mp hTℳ).1 (mem_of_mem_erase hbMem)⟩,
          by rw [← insert_erase haMem, hb]⟩
      have hcard_real : (#{T ∈ ℳ | {a} ⊆ T ∧ #T = 2} : ℝ) ≤ 2 := by
        exact_mod_cast (card_le_card hsub).trans
          (card_image_le.trans (by rw [card_erase_of_mem haD, hD]))
      rw [hterm, sum_const, nsmul_eq_mul, card_singleton]; linarith
    · rw [sum_eq_single S (fun _ _ hTS ↦ by simp [F, hTS.symm, show #S ≠ 1 by omega])
        (fun hnot ↦ absurd (mem_filter.mpr ⟨hS, hS2⟩) hnot)]
      rcases (by omega : #S = 2 ∨ #S = 3) with h2 | h3
      · simp [F, h2]
      · simp [F, h3]

section DecidableUnconditional

variable {α : Type*} [DecidableEq α]

private lemma eq_empty_of_subset_powerset_empty_intersecting {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜 ⊆ (∅ : Finset α).powerset) (hinter : (𝒜 : Set (Finset α)).Intersecting) : 𝒜 = ∅ := by
  ext A; simp only [notMem_empty, iff_false]
  intro hA; have hA0 : A = ∅ := by simpa using h𝒜 hA
  exact hinter hA hA (hA0 ▸ disjoint_empty_left ∅)

/-- **Unconditional Kleitman upward star-flow theorem for `#D ≤ 3`**: every intersecting family on
a finite ground set of cardinality at most `3` admits an upward star flow. -/
theorem hasKleitmanUpwardFlowOn_of_card_le_three {D : Finset α} (hD : #D ≤ 3) :
    HasKleitmanUpwardFlowOn D := by
  intro 𝒜 h𝒜 hinter
  by_cases hA : 𝒜 = ∅
  · exact Or.inl hA
  · have hnotEmpty : ∅ ∉ 𝒜 := fun hmem ↦ hinter hmem hmem (disjoint_empty_left ∅)
    by_cases hsing : ∃ A ∈ 𝒜, #A = 1
    · obtain ⟨A, hA𝒜, hA1⟩ := hsing; obtain ⟨x, rfl⟩ := card_eq_one.mp hA1
      exact HasUpwardStarFlow.of_subset_star (mem_powerset.mp (h𝒜 hA𝒜) (mem_singleton_self x)) h𝒜
        fun T hT ↦ by by_contra hxT; exact hinter hA𝒜 hT (disjoint_singleton_left.mpr hxT)
    · push Not at hsing
      have hge2 : ∀ A ∈ 𝒜, 2 ≤ #A := fun A hA𝒜 ↦ by
        have hpos : 0 < #A := card_pos.mpr (ne_empty_iff_nonempty.mp fun h0 ↦ hnotEmpty (h0 ▸ hA𝒜))
        have hne1 : #A ≠ 1 := hsing A hA𝒜
        omega
      by_cases hD3 : #D = 3
      · exact (hasUpwardStarFlow_majority_of_card_eq_three hD3).mono
          fun A hA𝒜 ↦ mem_filter.mpr ⟨h𝒜 hA𝒜, hge2 A hA𝒜⟩
      · obtain ⟨A₀, hA₀⟩ := ne_empty_iff_nonempty.mp hA
        have hDge2 : 2 ≤ #D := (hge2 A₀ hA₀).trans (card_le_card (mem_powerset.mp (h𝒜 hA₀)))
        obtain ⟨x, hxD⟩ := card_pos.mp (by omega : 0 < #D)
        exact HasUpwardStarFlow.of_subset_star hxD h𝒜 fun T hT ↦
          eq_of_subset_of_card_le (mem_powerset.mp (h𝒜 hT)) (by have := hge2 T hT; omega) ▸ hxD

/-- **Unconditional monotone-weighted cube star bound for `#D ≤ 3`**. -/
theorem hasMonotoneCubeStarBoundOn_of_card_le_three {D : Finset α} (hD : #D ≤ 3) :
    HasMonotoneCubeStarBoundOn D :=
  (hasKleitmanUpwardFlowOn_of_card_le_three hD).hasMonotoneCubeStarBoundOn

/-- **Unconditional Chvátal downset star bound for `#D ≤ 3`**. -/
theorem hasChvatalStarBoundOn_of_card_le_three {D : Finset α} (hD : #D ≤ 3) :
    HasChvatalStarBoundOn D :=
  (hasMonotoneCubeStarBoundOn_of_card_le_three hD).hasChvatalStarBoundOn

/-- **Unconditional size-antitone star bound (fixed center)**: for any finite ground set `D`,
element `x ∈ D`, weight `f : ℕ → ℕ` antitone on `Set.Icc 1 #D`, and intersecting `𝒜 ⊆ D.powerset`,
`∑ A ∈ 𝒜, f #A` is at most the weighted sum of the principal star at `x`. -/
theorem sum_le_star_of_intersecting_size_antitone {D : Finset α} {𝒜 : Finset (Finset α)}
    {f : ℕ → ℕ} {x : α} (hx : x ∈ D) (h𝒜 : 𝒜 ⊆ D.powerset)
    (hinter : (𝒜 : Set (Finset α)).Intersecting) (hf : AntitoneOn f (Set.Icc 1 #D)) :
    ∑ A ∈ 𝒜, f #A ≤ ∑ A ∈ {A ∈ D.powerset | x ∈ A}, f #A := by
  have hsq := sum_weight_mul_sum_weight_le_sq_of_crossIntersecting_antitone
    (fun A hA ↦ mem_powerset.mp (h𝒜 hA)) (fun A hA ↦ mem_powerset.mp (h𝒜 hA))
    (Set.crossIntersecting_self_iff.mpr hinter) hf
  rw [sq] at hsq
  have hle : ∑ A ∈ 𝒜, f #A ≤ ∑ i ∈ Finset.range #D, (#D - 1).choose i * f (i + 1) := by
    by_contra hlt; push Not at hlt; have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
  rwa [← sum_weight_principalStar hx f] at hle

/-- **Unconditional size-antitone star bound (supremum form)**: for any finite ground set `D`,
weight `f : ℕ → ℕ` antitone on `Set.Icc 1 #D`, and intersecting `𝒜 ⊆ D.powerset`, `∑ A ∈ 𝒜, f #A`
is at most the supremum of principal-star weighted sums over `x ∈ D`. -/
theorem sum_le_sup_star_of_intersecting_size_antitone {D : Finset α} {𝒜 : Finset (Finset α)}
    {f : ℕ → ℕ} (h𝒜 : 𝒜 ⊆ D.powerset) (hinter : (𝒜 : Set (Finset α)).Intersecting)
    (hf : AntitoneOn f (Set.Icc 1 #D)) :
    ∑ A ∈ 𝒜, f #A ≤ D.sup fun x ↦ ∑ A ∈ {A ∈ D.powerset | x ∈ A}, f #A := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [eq_empty_of_subset_powerset_empty_intersecting h𝒜 hinter]
  · exact (sum_le_star_of_intersecting_size_antitone hx h𝒜 hinter hf).trans
      (le_sup (f := fun y ↦ ∑ A ∈ {A ∈ D.powerset | y ∈ A}, f #A) hx)

/-- **Unconditional Chvátal star bound on Hamming balls (fixed center)**: for any `D`, radius `r`,
`x ∈ D`, and intersecting `𝒜 ⊆ powersetCardLe r D`, `#𝒜 ≤ #{A ∈ powersetCardLe r D | x ∈ A}`. -/
theorem card_le_star_powersetCardLe_of_intersecting {D : Finset α} {r : ℕ}
    {𝒜 : Finset (Finset α)} {x : α} (hx : x ∈ D) (h𝒜 : 𝒜 ⊆ powersetCardLe r D)
    (hinter : (𝒜 : Set (Finset α)).Intersecting) :
    #𝒜 ≤ #{A ∈ powersetCardLe r D | x ∈ A} := by
  let f : ℕ → ℕ := fun k ↦ if k ≤ r then 1 else 0
  have hf : AntitoneOn f (Set.Icc 1 #D) := fun _ _ _ _ hab ↦ by simp only [f]; split_ifs <;> omega
  have hbound := sum_le_star_of_intersecting_size_antitone hx
    (fun A hA ↦ mem_powerset.mpr (mem_powersetCardLe.mp (h𝒜 hA)).1) hinter hf
  have hL : ∑ A ∈ 𝒜, f #A = #𝒜 := by
    rw [sum_congr rfl fun A hA ↦ ite_eq_left (mem_powersetCardLe.mp (h𝒜 hA)).2,
      sum_const, smul_eq_mul, mul_one]
  have hR : ∑ A ∈ {A ∈ D.powerset | x ∈ A}, f #A = #{A ∈ powersetCardLe r D | x ∈ A} := by
    simp only [f, sum_boole, Nat.cast_id]
    congr 1; ext A; simp only [mem_filter, mem_powerset, mem_powersetCardLe]; tauto
  rwa [hL, hR] at hbound

/-- **Unconditional Chvátal star bound on Hamming balls (supremum form)**: for any `D`, radius `r`,
and intersecting `𝒜 ⊆ powersetCardLe r D`, `#𝒜` is bounded by the supremum of star sizes. -/
theorem card_le_sup_star_powersetCardLe_of_intersecting {D : Finset α} {r : ℕ}
    {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ powersetCardLe r D)
    (hinter : (𝒜 : Set (Finset α)).Intersecting) :
    #𝒜 ≤ D.sup fun x ↦ #{A ∈ powersetCardLe r D | x ∈ A} := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [eq_empty_of_subset_powerset_empty_intersecting
      (fun A hA ↦ mem_powerset.mpr (mem_powersetCardLe.mp (h𝒜 hA)).1) hinter]
  · exact (card_le_star_powersetCardLe_of_intersecting hx h𝒜 hinter).trans
      (le_sup (f := fun y ↦ #{A ∈ powersetCardLe r D | y ∈ A}) hx)

end DecidableUnconditional

end UnconditionalCases

/-! ### 5. Sharpness and necessity counterexamples on `Fin 3` -/

section Witnesses

private lemma intersecting_majority_fin_three :
    (({A ∈ (univ : Finset (Fin 3)).powerset | 2 ≤ #A} : Finset (Finset (Fin 3))) :
      Set (Finset (Fin 3))).Intersecting := fun A hA B hB hdisj ↦ by
  have hA2 : 2 ≤ #A := (mem_filter.mp hA).2
  have hB2 : 2 ≤ #B := (mem_filter.mp hB).2
  have hle : #(A ∪ B) ≤ 3 := by simpa using card_le_card (subset_univ (A ∪ B))
  rw [card_union_of_disjoint hdisj] at hle; omega

/-- Positive non-star witness for `HasUpwardStarFlow` on `Fin 3`: the majority family
`ℳ = {A ∈ univ.powerset | 2 ≤ #A}` is intersecting and admits an upward star flow, yet is not
contained in any single principal star. -/
theorem exists_not_star_hasUpwardStarFlow_fin_three :
    Nontrivial (Fin 3) ∧
      ∃ ℳ : Finset (Finset (Fin 3)),
        ℳ ⊆ (univ : Finset (Fin 3)).powerset ∧ (ℳ : Set (Finset (Fin 3))).Intersecting ∧
        HasUpwardStarFlow (univ : Finset (Fin 3)) ℳ ∧
        ∀ x : Fin 3, ¬ ℳ ⊆ {A ∈ (univ : Finset (Fin 3)).powerset | x ∈ A} := by
  let ℳ : Finset (Finset (Fin 3)) := {A ∈ (univ : Finset (Fin 3)).powerset | 2 ≤ #A}
  refine ⟨inferInstance, ℳ, filter_subset _ _, intersecting_majority_fin_three,
    hasUpwardStarFlow_majority_of_card_eq_three (by simp), fun x hsub ↦ ?_⟩
  have hmem : (univ.erase x : Finset (Fin 3)) ∈ ℳ :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), by rw [card_erase_of_mem (mem_univ x)]; simp⟩
  exact notMem_erase x univ (mem_filter.mp (hsub hmem)).2

/-- Negative witness for `HasUpwardStarFlow` on `Fin 3`: the non-intersecting pair of singletons
`{{0}, {1}}` does not admit an upward star flow on `Fin 3`. -/
theorem exists_not_hasUpwardStarFlow_fin_three :
    Nontrivial (Fin 3) ∧
      ∃ 𝒜 : Finset (Finset (Fin 3)),
        𝒜 ⊆ (univ : Finset (Fin 3)).powerset ∧ ¬ HasUpwardStarFlow (univ : Finset (Fin 3)) 𝒜 := by
  let 𝒜 : Finset (Finset (Fin 3)) := {{0}, {1}}
  refine ⟨inferInstance, 𝒜, fun A _ ↦ mem_powerset.mpr (subset_univ A), fun hflow ↦ ?_⟩
  let w : Finset (Fin 3) → ℕ := fun A ↦ if #A ≤ 1 then 1 else 0
  have hw : ∀ ⦃A B : Finset (Fin 3)⦄, A ⊆ B → B ⊆ univ → w B ≤ w A := fun _ _ hAB _ ↦ by
    have := card_le_card hAB; simp only [w]; split_ifs <;> omega
  have hbound := hflow.sum_le_sup_of_antitone_nat (fun A _ ↦ mem_powerset.mpr (subset_univ A)) hw
  have hL : ∑ A ∈ 𝒜, w A = 2 := by decide
  have hR : (univ : Finset (Fin 3)).sup
      (fun x ↦ ∑ A ∈ {A ∈ (univ : Finset (Fin 3)).powerset | x ∈ A}, w A) = 1 := by decide
  omega

/-- Necessity of antitonicity / downward-closedness on `Fin 3`: for the majority family
`ℳ = {A ∈ univ.powerset | 2 ≤ #A}` and its non-antitone indicator weight
`w A = if 2 ≤ #A then 1 else 0`, `ℳ` is intersecting yet `∑ A ∈ ℳ, w A = 4 > 3`, strictly
exceeding every principal-star sum. -/
theorem exists_intersecting_gt_sup_star_of_not_antitone_fin_three :
    Nontrivial (Fin 3) ∧
      ∃ (ℳ : Finset (Finset (Fin 3))) (w : Finset (Fin 3) → ℕ),
        ℳ ⊆ (univ : Finset (Fin 3)).powerset ∧ (ℳ : Set (Finset (Fin 3))).Intersecting ∧
        ¬ IsLowerSet (ℳ : Set (Finset (Fin 3))) ∧
        ¬ (∀ ⦃A B : Finset (Fin 3)⦄, A ⊆ B → B ⊆ univ → w B ≤ w A) ∧
        ∑ A ∈ ℳ, w A = 4 ∧
        (univ : Finset (Fin 3)).sup
          (fun x ↦ ∑ A ∈ {A ∈ (univ : Finset (Fin 3)).powerset | x ∈ A}, w A) = 3 ∧
        (univ : Finset (Fin 3)).sup
          (fun x ↦ ∑ A ∈ {A ∈ (univ : Finset (Fin 3)).powerset | x ∈ A}, w A) <
            ∑ A ∈ ℳ, w A := by
  let ℳ : Finset (Finset (Fin 3)) := {A ∈ (univ : Finset (Fin 3)).powerset | 2 ≤ #A}
  let w : Finset (Fin 3) → ℕ := fun A ↦ if 2 ≤ #A then 1 else 0
  refine ⟨inferInstance, ℳ, w, filter_subset _ _, intersecting_majority_fin_three,
    fun hlow ↦ absurd (hlow (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 1}) (by decide)) (by decide),
    fun hanti ↦ by
      have hle := hanti (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 1}) (subset_univ _)
      revert hle; decide,
    by decide, by decide, by decide⟩

end Witnesses

end Finset
