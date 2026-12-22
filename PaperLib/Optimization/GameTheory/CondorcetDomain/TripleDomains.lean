module

public import PaperLib.Optimization.GameTheory.CondorcetDomain.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Canonical Three-Alternative Condorcet Domains

This module defines the `neverTripleDomain x a b c k` domains and the three canonical
four-element domains on a triple `{a, b, c}` (`triple31`, `triple32`, `triple33`) under standard
Lean axioms:

1. **Never-rank domains (`neverTripleDomain`, `triple31`, `triple32`, `triple33`)**: membership,
   set congruence, reversal, subset characterization of `SatisfiesNever`, and cardinality `4` on
   any three-element alternative type (`encard_neverTripleDomain_eq_four`).
2. **Condorcet property and size bound**: every `neverTripleDomain` on a three-element type is a
   Condorcet domain (`isCondorcet_neverTripleDomain`), any Condorcet domain restricted to a
   distinct triple has cardinality at most `4` (`encard_restrictSet_triple_le_four`), and any
   four-element domain on a triple satisfies a unique never-condition
   (`eq_neverTripleDomain_of_satisfiesNever_of_encard_eq_four`,
   `satisfiesNever_unique_of_encard_eq_four`).

## Main definitions

- `PaperLib.CondorcetDomain.neverTripleDomain`, `PaperLib.CondorcetDomain.triple31`,
  `PaperLib.CondorcetDomain.triple32`, `PaperLib.CondorcetDomain.triple33`

## Main results

- `PaperLib.CondorcetDomain.satisfiesNever_iff_subset_neverTripleDomain`
- `PaperLib.CondorcetDomain.encard_neverTripleDomain_eq_four`,
  `PaperLib.CondorcetDomain.encard_triple31_eq_four`,
  `PaperLib.CondorcetDomain.encard_triple32_eq_four`,
  `PaperLib.CondorcetDomain.encard_triple33_eq_four`
- `PaperLib.CondorcetDomain.isCondorcet_neverTripleDomain`,
  `PaperLib.CondorcetDomain.encard_restrictSet_triple_le_four`
- `PaperLib.CondorcetDomain.eq_neverTripleDomain_of_satisfiesNever_of_encard_eq_four`,
  `PaperLib.CondorcetDomain.satisfiesNever_unique_of_encard_eq_four`

## References

- A. K. Sen, *A Possibility Theorem on Majority Decisions*, Econometrica 34 (1966), 491–499,
  DOI: 10.2307/1909947.
- P. C. Fishburn, *Acyclic sets of linear orders*, Social Choice and Welfare 14 (1996), 113–124,
  DOI: 10.1007/s003550050055.
* Dominic Keehan, Arkadii Slinko, *A composition of Condorcet domains*, arXiv:2412.09852 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.CondorcetDomain

section TripleDomains

variable {α β : Type*}

/-- `neverTripleDomain x a b c k` consists of orderings where `x` avoids rank `k` in `{a, b, c}`. -/
def neverTripleDomain (x a b c : α) (k : RankPos) : Set (LinearOrdering α) :=
  {w | ¬AtTripleRank w x a b c k}

/-- Definitional unfolding of `neverTripleDomain`. -/
theorem neverTripleDomain_def (x a b c : α) (k : RankPos) :
    neverTripleDomain x a b c k = {w | ¬AtTripleRank w x a b c k} := by
  unfold neverTripleDomain; rfl

/-- Membership characterization for `neverTripleDomain`. -/
@[simp]
theorem mem_neverTripleDomain (x a b c : α) (k : RankPos) (w : LinearOrdering α) :
    w ∈ neverTripleDomain x a b c k ↔ ¬AtTripleRank w x a b c k := by
  rw [neverTripleDomain_def]; rfl

/-- `neverTripleDomain` depends only on the unordered set `{a, b, c}`. -/
theorem neverTripleDomain_congr_set (x : α) {a b c a' b' c' : α}
    (h : ({a, b, c} : Set α) = ({a', b', c'} : Set α)) (k : RankPos) :
    neverTripleDomain x a b c k = neverTripleDomain x a' b' c' k := by
  ext w; simp only [mem_neverTripleDomain, atTripleRank_congr_set _ x h k]

/-- `D` satisfies `SatisfiesNever D x a b c k` iff `D ⊆ neverTripleDomain x a b c k`. -/
theorem satisfiesNever_iff_subset_neverTripleDomain (D : Set (LinearOrdering α)) (x a b c : α)
    (k : RankPos) :
    SatisfiesNever D x a b c k ↔ D ⊆ neverTripleDomain x a b c k := by
  rw [satisfiesNever_def, neverTripleDomain_def]; rfl

/-- Reversal of `neverTripleDomain x a b c k` equals `neverTripleDomain x a b c k.reverse`. -/
theorem image_reverse_neverTripleDomain (x a b c : α) (k : RankPos) :
    LinearOrdering.reverse '' neverTripleDomain x a b c k =
      neverTripleDomain x a b c k.reverse := by
  ext w; simp only [Set.mem_image, mem_neverTripleDomain]
  refine ⟨?_, fun hw ↦ ⟨w.reverse, ?_, w.reverse_reverse⟩⟩
  · rintro ⟨u, hu, rfl⟩; simpa [atTripleRank_reverse_iff] using hu
  · simpa [atTripleRank_reverse_iff] using hw

/-- Canonical 4-element domain avoiding `b` at rank `.first` among `{a, b, c}`. -/
def triple31 (a b c : α) : Set (LinearOrdering α) := neverTripleDomain b a b c .first

/-- Definitional unfolding of `triple31`. -/
theorem triple31_def (a b c : α) :
    triple31 a b c = neverTripleDomain b a b c .first := by
  unfold triple31; rfl

/-- Membership characterization for `triple31`. -/
@[simp]
theorem mem_triple31 (a b c : α) (w : LinearOrdering α) :
    w ∈ triple31 a b c ↔ ¬AtTripleRank w b a b c .first := by
  rw [triple31_def, mem_neverTripleDomain]

/-- Canonical 4-element domain avoiding `a` at rank `.second` among `{a, b, c}`. -/
def triple32 (a b c : α) : Set (LinearOrdering α) := neverTripleDomain a a b c .second

/-- Definitional unfolding of `triple32`. -/
theorem triple32_def (a b c : α) :
    triple32 a b c = neverTripleDomain a a b c .second := by
  unfold triple32; rfl

/-- Membership characterization for `triple32`. -/
@[simp]
theorem mem_triple32 (a b c : α) (w : LinearOrdering α) :
    w ∈ triple32 a b c ↔ ¬AtTripleRank w a a b c .second := by
  rw [triple32_def, mem_neverTripleDomain]

/-- Canonical 4-element domain avoiding `b` at rank `.third` among `{a, b, c}`. -/
def triple33 (a b c : α) : Set (LinearOrdering α) := neverTripleDomain b a b c .third

/-- Definitional unfolding of `triple33`. -/
theorem triple33_def (a b c : α) :
    triple33 a b c = neverTripleDomain b a b c .third := by
  unfold triple33; rfl

/-- Membership characterization for `triple33`. -/
@[simp]
theorem mem_triple33 (a b c : α) (w : LinearOrdering α) :
    w ∈ triple33 a b c ↔ ¬AtTripleRank w b a b c .third := by
  rw [triple33_def, mem_neverTripleDomain]

private noncomputable def equivFin3 {γ : Type*} {a b c : γ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hcov : ∀ y : γ, y = a ∨ y = b ∨ y = c) : Fin 3 ≃ γ where
  toFun i := match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
  invFun y := let _ := Classical.propDecidable; if y = a then 0 else if y = b then 1 else 2
  left_inv i := by
    let _ := Classical.propDecidable
    fin_cases i
    · simp
    · simp [hab.symm]
    · simp [hac.symm, hbc.symm]
  right_inv y := by
    let _ := Classical.propDecidable
    rcases hcov y with rfl | rfl | rfl
    · simp
    · simp [hab.symm]
    · simp [hac.symm, hbc.symm]

private def rankPosToFin3 : RankPos → Fin 3
  | .first => 0
  | .second => 1
  | .third => 2

private theorem rankPosToFin3_injective : Function.Injective rankPosToFin3 := by
  intro k₁ k₂ h; cases k₁ <;> cases k₂ <;> cases h <;> rfl

private theorem atTripleRank_ofEquiv_fin3_iff (σ : Fin 3 ≃ Fin 3) (i : Fin 3) (k : RankPos) :
    AtTripleRank (LinearOrdering.ofEquiv σ) i 0 1 2 k ↔ σ.symm i = rankPosToFin3 k := by
  have hmem : ∀ u : Fin 3, u ∈ ({0, 1, 2} : Set (Fin 3)) := fun u ↦ by fin_cases u <;> simp
  cases k with
  | first =>
      rw [atTripleRank_first_iff]; simp only [LinearOrdering.ofEquiv_lt, rankPosToFin3]
      refine ⟨fun h ↦ ?_, fun h ↦ ⟨hmem i, fun y _ hyi ↦ ?_⟩⟩
      · have h0 : ∀ m : Fin 3, m ≠ σ.symm i → σ.symm i < m := fun m hm ↦ by
          simpa using h.2 (σ m) (hmem (σ m)) (fun heq ↦ hm (by simpa using congrArg σ.symm heq))
        by_contra hne; have := h0 0 (Ne.symm hne); omega
      · have hne : σ.symm y ≠ σ.symm i := fun heq ↦ hyi (σ.symm.injective heq)
        rw [h] at hne ⊢; omega
  | second =>
      rw [atTripleRank_second_iff]; simp only [LinearOrdering.ofEquiv_lt, rankPosToFin3]
      refine ⟨fun ⟨_, _, _, _, _, _, _, _, hy, hz⟩ ↦ by omega, fun h ↦
        ⟨hmem i, σ 0, hmem (σ 0), σ 2, hmem (σ 2), fun heq ↦ ?_, fun heq ↦ ?_,
          fun heq ↦ ?_, by simp [h], by simp [h]⟩⟩
      · have := congrArg σ.symm heq; simp [h] at this
      · have := congrArg σ.symm heq; simp [h] at this
      · have := σ.injective heq; omega
  | third =>
      rw [atTripleRank_third_iff]; simp only [LinearOrdering.ofEquiv_lt, rankPosToFin3]
      refine ⟨fun h ↦ ?_, fun h ↦ ⟨hmem i, fun y _ hyi ↦ ?_⟩⟩
      · have h2 : ∀ m : Fin 3, m ≠ σ.symm i → m < σ.symm i := fun m hm ↦ by
          simpa using h.2 (σ m) (hmem (σ m)) (fun heq ↦ hm (by simpa using congrArg σ.symm heq))
        by_contra hne; have := h2 2 (Ne.symm hne); omega
      · have hne : σ.symm y ≠ σ.symm i := fun heq ↦ hyi (σ.symm.injective heq)
        rw [h] at hne ⊢; omega

private theorem card_perm_fin3_ne (i j : Fin 3) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦ σ i ≠ j).card = 4 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem exists_perm_fin3_eq_and_ne {i₁ i₂ j₁ j₂ : Fin 3} (hne : i₁ ≠ i₂ ∨ j₁ ≠ j₂) :
    ∃ σ : Equiv.Perm (Fin 3), σ i₁ = j₁ ∧ σ i₂ ≠ j₂ := by
  have hall : ∀ a₁ a₂ b₁ b₂ : Fin 3, a₁ ≠ a₂ ∨ b₁ ≠ b₂ →
      ∃ σ : Equiv.Perm (Fin 3), σ a₁ = b₁ ∧ σ a₂ ≠ b₂ := by decide
  exact hall i₁ i₂ j₁ j₂ hne

private theorem encard_neverTripleDomain_fin3 (i : Fin 3) (k : RankPos) :
    (neverTripleDomain (α := Fin 3) i 0 1 2 k).encard = 4 := by
  classical
  let e1 : LinearOrdering (Fin 3) ≃ Equiv.Perm (Fin 3) :=
    (LinearOrdering.equivFinEquiv (n := 3) (Fintype.card_fin 3)).trans
      ⟨fun σ ↦ σ.symm, fun σ ↦ σ.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have himg : e1 '' neverTripleDomain (α := Fin 3) i 0 1 2 k =
      ({σ : Equiv.Perm (Fin 3) | σ i ≠ rankPosToFin3 k} : Set (Equiv.Perm (Fin 3))) := by
    ext σ; simp only [Set.mem_image, Set.mem_ofPred_eq, mem_neverTripleDomain]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw, rfl⟩
      have hw' : w = LinearOrdering.ofEquiv (e1 w).symm := by
        rw [← LinearOrdering.equivFinEquiv_symm_apply (Fintype.card_fin 3)]
        exact (e1.symm_apply_apply w).symm
      rw [hw', atTripleRank_ofEquiv_fin3_iff] at hw; simpa using hw
    · intro hne; refine ⟨e1.symm σ, ?_, e1.apply_symm_apply σ⟩
      have hsymm : e1.symm σ = LinearOrdering.ofEquiv σ.symm := by simp [e1]
      rw [hsymm, atTripleRank_ofEquiv_fin3_iff]; simpa using hne
  rw [← e1.injective.encard_image, himg]
  have hcoe : ({σ : Equiv.Perm (Fin 3) | σ i ≠ rankPosToFin3 k} : Set (Equiv.Perm (Fin 3))) =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦ σ i ≠ rankPosToFin3 k :
        Finset (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) := by ext σ; simp
  rw [hcoe, Set.encard_coe_eq_coe_finsetCard, card_perm_fin3_ne]; rfl

/-- Every `neverTripleDomain x a b c k` on a 3-element type has cardinality `4`. -/
theorem encard_neverTripleDomain_eq_four {a b c x : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) (k : RankPos) :
    (neverTripleDomain x a b c k).encard = 4 := by
  let e : Fin 3 ≃ β := equivFin3 hab hac hbc hcov
  have he0 : e 0 = a := by simp [e, equivFin3]
  have he1 : e 1 = b := by simp [e, equivFin3]
  have he2 : e 2 = c := by simp [e, equivFin3]
  have hinv : e.symm a = 0 ∧ e.symm b = 1 ∧ e.symm c = 2 :=
    ⟨by rw [← he0]; exact e.symm_apply_apply 0,
     by rw [← he1]; exact e.symm_apply_apply 1,
     by rw [← he2]; exact e.symm_apply_apply 2⟩
  let i : Fin 3 := e.symm x
  have himg : LinearOrdering.map e '' neverTripleDomain (α := Fin 3) i 0 1 2 k =
      neverTripleDomain x a b c k := by
    ext w; simp only [Set.mem_image, mem_neverTripleDomain]
    refine ⟨?_, fun hw ↦ ⟨w.map e.symm, ?_, by rw [LinearOrdering.map_trans]; simp⟩⟩
    · rintro ⟨u, hu, rfl⟩; rw [atTripleRank_map_iff, hinv.1, hinv.2.1, hinv.2.2]; exact hu
    · dsimp only [i]
      rw [← hinv.1, ← hinv.2.1, ← hinv.2.2, atTripleRank_map_apply_iff]
      exact hw
  rw [← himg, (LinearOrdering.map_injective e).encard_image, encard_neverTripleDomain_fin3]

/-- `triple31 a b c` has cardinality `4` on any 3-element type `{a, b, c}`. -/
theorem encard_triple31_eq_four {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) : (triple31 a b c).encard = 4 :=
  encard_neverTripleDomain_eq_four hab hac hbc hcov .first

/-- `triple32 a b c` has cardinality `4` on any 3-element type `{a, b, c}`. -/
theorem encard_triple32_eq_four {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) : (triple32 a b c).encard = 4 :=
  encard_neverTripleDomain_eq_four hab hac hbc hcov .second

/-- `triple33 a b c` has cardinality `4` on any 3-element type `{a, b, c}`. -/
theorem encard_triple33_eq_four {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) : (triple33 a b c).encard = 4 :=
  encard_neverTripleDomain_eq_four hab hac hbc hcov .third

private theorem triple_eq_univ_of_cov {a b c a' b' c' : β} (hab' : a' ≠ b') (hac' : a' ≠ c')
    (hbc' : b' ≠ c') (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) :
    ({a', b', c'} : Set β) = Set.univ := by
  ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  rcases hcov y with rfl | rfl | rfl <;> rcases hcov a' with ha | ha | ha <;>
    rcases hcov b' with hb | hb | hb <;> rcases hcov c' with hc | hc | hc <;> simp_all

/-- Every `neverTripleDomain` on a 3-element type is a Condorcet domain. -/
theorem isCondorcet_neverTripleDomain {a b c x : β} (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c)
    (k : RankPos) :
    IsCondorcet (neverTripleDomain x a b c k) := by
  rw [isCondorcet_iff_forall_hasNeverCondition]
  intro a' b' c' hab' hac' hbc'
  have hset : ({a', b', c'} : Set β) = ({a, b, c} : Set β) := by
    rw [triple_eq_univ_of_cov hab' hac' hbc' hcov]; ext y; simp [hcov y]
  have hx : x ∈ ({a, b, c} : Set β) := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hcov x
  rw [hasNeverCondition_def]
  refine ⟨x, hset.symm ▸ hx, k, ?_⟩
  rw [satisfiesNever_congr_set _ x hset k, satisfiesNever_def]; exact fun _ hw ↦ hw

/-- `triple31 a b c` is a Condorcet domain on any 3-element type `{a, b, c}`. -/
theorem isCondorcet_triple31 {a b c : β} (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) :
    IsCondorcet (triple31 a b c) :=
  isCondorcet_neverTripleDomain hcov .first

/-- `triple32 a b c` is a Condorcet domain on any 3-element type `{a, b, c}`. -/
theorem isCondorcet_triple32 {a b c : β} (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) :
    IsCondorcet (triple32 a b c) :=
  isCondorcet_neverTripleDomain hcov .second

/-- `triple33 a b c` is a Condorcet domain on any 3-element type `{a, b, c}`. -/
theorem isCondorcet_triple33 {a b c : β} (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) :
    IsCondorcet (triple33 a b c) :=
  isCondorcet_neverTripleDomain hcov .third

/-- Restricting a Condorcet domain to any distinct triple `{a, b, c}` gives at most `4`
linear orderings. -/
theorem encard_restrictSet_triple_le_four {D : Set (LinearOrdering α)} (hD : IsCondorcet D)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (restrictSet ({a, b, c} : Set α) D).encard ≤ 4 := by
  rw [isCondorcet_iff_forall_hasNeverCondition] at hD
  obtain ⟨x, hx, k, hk⟩ := (hasNeverCondition_def _ _ _ _).mp (hD a b c hab hac hbc)
  let S : Set α := {a, b, c}
  let a' : S := ⟨a, by simp [S]⟩
  let b' : S := ⟨b, by simp [S]⟩
  let c' : S := ⟨c, by simp [S]⟩
  let x' : S := ⟨x, hx⟩
  have hcov : ∀ v : S, v = a' ∨ v = b' ∨ v = c' := fun ⟨v, hv⟩ ↦ by
    rcases hv with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
      exact Or.inr (Or.inr rfl)]
  have hsub : restrictSet S D ⊆ neverTripleDomain x' a' b' c' k := by
    rintro u hu hat
    rcases (mem_restrictSet S D u).mp hu with ⟨w, hw, rfl⟩
    rw [atTripleRank_restrict_iff] at hat
    exact (satisfiesNever_def _ _ _ _ _ _).mp hk w hw hat
  refine (Set.encard_le_encard hsub).trans ?_
  rw [encard_neverTripleDomain_eq_four (mt (congrArg Subtype.val) hab)
    (mt (congrArg Subtype.val) hac) (mt (congrArg Subtype.val) hbc) hcov k]

/-- A Condorcet domain on a 3-element type has cardinality at most `4`. -/
theorem encard_le_four_of_isCondorcet_triple {D : Set (LinearOrdering β)} (hD : IsCondorcet D)
    {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) : D.encard ≤ 4 := by
  rw [isCondorcet_iff_forall_hasNeverCondition] at hD
  obtain ⟨x, _, k, hk⟩ := (hasNeverCondition_def _ _ _ _).mp (hD a b c hab hac hbc)
  refine (Set.encard_le_encard
    ((satisfiesNever_iff_subset_neverTripleDomain D x a b c k).mp hk)).trans ?_
  exact (encard_neverTripleDomain_eq_four hab hac hbc hcov k).le

/-- On a 3-element type, any 4-element domain satisfying a never-condition equals the
corresponding `neverTripleDomain`. -/
theorem eq_neverTripleDomain_of_satisfiesNever_of_encard_eq_four {D : Set (LinearOrdering β)}
    {a b c x : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) (k : RankPos)
    (hcard : D.encard = 4) (hnever : SatisfiesNever D x a b c k) :
    D = neverTripleDomain x a b c k := by
  have _ := Fintype.ofEquiv (Fin 3) (equivFin3 hab hac hbc hcov)
  have hsub : D ⊆ neverTripleDomain x a b c k :=
    (satisfiesNever_iff_subset_neverTripleDomain D x a b c k).mp hnever
  exact (Set.toFinite _).eq_of_subset_of_encard_le' hsub
    (by rw [hcard, encard_neverTripleDomain_eq_four hab hac hbc hcov k])

/-- A 4-element domain on a 3-element type cannot satisfy two distinct never-conditions. -/
theorem satisfiesNever_unique_of_encard_eq_four {D : Set (LinearOrdering β)}
    {a b c x₁ x₂ : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) (k₁ k₂ : RankPos)
    (hcard : D.encard = 4)
    (h₁ : SatisfiesNever D x₁ a b c k₁) (h₂ : SatisfiesNever D x₂ a b c k₂) :
    x₁ = x₂ ∧ k₁ = k₂ := by
  have heq₁ :=
    eq_neverTripleDomain_of_satisfiesNever_of_encard_eq_four hab hac hbc hcov k₁ hcard h₁
  have heq₂ :=
    eq_neverTripleDomain_of_satisfiesNever_of_encard_eq_four hab hac hbc hcov k₂ hcard h₂
  have heq : neverTripleDomain x₁ a b c k₁ = neverTripleDomain x₂ a b c k₂ :=
    heq₁.symm.trans heq₂
  let e : Fin 3 ≃ β := equivFin3 hab hac hbc hcov
  have he0 : e 0 = a := by simp [e, equivFin3]
  have he1 : e 1 = b := by simp [e, equivFin3]
  have he2 : e 2 = c := by simp [e, equivFin3]
  have hinv : e.symm a = 0 ∧ e.symm b = 1 ∧ e.symm c = 2 :=
    ⟨by rw [← he0]; exact e.symm_apply_apply 0,
     by rw [← he1]; exact e.symm_apply_apply 1,
     by rw [← he2]; exact e.symm_apply_apply 2⟩
  by_contra hne
  have hfin : e.symm x₁ ≠ e.symm x₂ ∨ rankPosToFin3 k₁ ≠ rankPosToFin3 k₂ := by
    by_cases hx : x₁ = x₂
    · right; intro hk; exact hne ⟨hx, rankPosToFin3_injective hk⟩
    · left; exact fun h ↦ hx (e.symm.injective h)
  obtain ⟨σ, hσ₁, hσ₂⟩ := exists_perm_fin3_eq_and_ne hfin
  let w : LinearOrdering β := (LinearOrdering.ofEquiv σ.symm).map e
  have hmem2 : w ∈ neverTripleDomain x₂ a b c k₂ := by
    rw [mem_neverTripleDomain, atTripleRank_map_iff, hinv.1, hinv.2.1, hinv.2.2,
      atTripleRank_ofEquiv_fin3_iff]
    simpa using hσ₂
  have hmem1 : w ∈ neverTripleDomain x₁ a b c k₁ := heq ▸ hmem2
  rw [mem_neverTripleDomain, atTripleRank_map_iff, hinv.1, hinv.2.1, hinv.2.2,
    atTripleRank_ofEquiv_fin3_iff] at hmem1
  exact hmem1 (by simpa using hσ₁)

end TripleDomains

end PaperLib.CondorcetDomain

end
