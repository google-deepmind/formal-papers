module

public import PaperLib.Combinatorics.LegendrePair.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Link-Graph Structure of Ternary Norm-3 Families Without Dot Product 1

Support bounds, intersecting link-graph trichotomy, signed 2-cycle bounds, and 3-core structure
for finite families `V ⊆ {0, 1, -1}ⁿ` of vectors of squared norm `3` avoiding dot product `1`.
All results are proved under standard Lean axioms.
-/

namespace Combinatorics.CKR

open Finset

public section

variable {n : ℕ} {V W : Finset (Fin n → ℤ)} {v v₁ v₂ : Fin n → ℤ}

private theorem finset_eq_pair {α : Type*} [DecidableEq α] {e : Finset α} {a b : α}
    (hc : e.card = 2) (hab : a ≠ b) (ha : a ∈ e) (hb : b ∈ e) : e = {a, b} :=
  (eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    (by rw [hc, card_pair hab])).symm

private theorem finset_eq_triple {α : Type*} [DecidableEq α] {S : Finset α} {a b c : α}
    (hc : S.card = 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ S) (hb : b ∈ S) (hc' : c ∈ S) : S = {a, b, c} :=
  (eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    (by rw [hc, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc])).symm

private theorem exists_third_of_card_three {α : Type*} [DecidableEq α] {S : Finset α}
    (hc : S.card = 3) {i j : α} (hij : i ≠ j) (hi : i ∈ S) (hj : j ∈ S) :
    ∃ k : α, k ≠ i ∧ k ≠ j ∧ k ∈ S ∧ S = {i, j, k} := by
  have hj' : j ∈ S.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  obtain ⟨k, hk_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hj', card_erase_of_mem hi, hc])
  obtain ⟨hkj, hk_er⟩ := mem_erase.mp (hk_eq ▸ mem_singleton_self k)
  obtain ⟨hki, hk⟩ := mem_erase.mp hk_er
  exact ⟨k, hki, hkj, hk, finset_eq_triple hc hij hki.symm hkj.symm hi hj hk⟩

private theorem mem_pair_of_inter_nonempty {α : Type*} [DecidableEq α] {a b : α}
    {e : Finset α} (h : ({a, b} ∩ e).Nonempty) (hna : a ∉ e) : b ∈ e := by
  obtain ⟨x, hx⟩ := h; rw [mem_inter, mem_insert, mem_singleton] at hx
  rcases hx.1 with rfl | rfl
  · exact absurd hx.2 hna
  · exact hx.2

private theorem card_le_mul_of_mapsTo {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} (f : α → β) {k : ℕ}
    (hmap : ∀ a ∈ s, f a ∈ t) (hf : ∀ b ∈ t, (s.filter (fun a ↦ f a = b)).card ≤ k) :
    s.card ≤ t.card * k := by
  rw [card_eq_sum_card_fiberwise hmap]
  exact (sum_le_sum hf).trans (by simp)

private theorem card_le_of_val_pm (F : Finset (Fin n → ℤ)) {j : Fin n} {k : ℕ}
    (hpm : ∀ w ∈ F, w j = 1 ∨ w j = -1)
    (h1 : (F.filter (fun w ↦ w j = 1)).card ≤ k)
    (h2 : (F.filter (fun w ↦ w j = -1)).card ≤ k) : F.card ≤ k + k :=
  ((card_le_card fun w hw ↦ by
    rw [mem_union, mem_filter, mem_filter]
    rcases hpm w hw with h | h
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, h⟩).trans
    (card_union_le _ _)).trans (Nat.add_le_add h1 h2)

/-! ## CKR Families and Support Bounds -/

/-- A finite family of ternary vectors in `ℤⁿ` of squared norm `3` avoiding dot product `1`. -/
def IsCKRFamily (V : Finset (Fin n → ℤ)) : Prop :=
  (∀ v ∈ V, IsTernarySeq v ∧ v ⬝ᵥ v = 3) ∧ (∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → v₁ ⬝ᵥ v₂ ≠ 1)

/-- Definitional unfolding of `IsCKRFamily`. -/
theorem isCKRFamily_def (V : Finset (Fin n → ℤ)) :
    IsCKRFamily V = ((∀ v ∈ V, IsTernarySeq v ∧ v ⬝ᵥ v = 3) ∧
      (∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → v₁ ⬝ᵥ v₂ ≠ 1)) := by rfl

/-- Characterization of `IsCKRFamily`. -/
@[simp] theorem isCKRFamily_iff :
    IsCKRFamily V ↔ (∀ v ∈ V, IsTernarySeq v ∧ v ⬝ᵥ v = 3) ∧
      (∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → v₁ ⬝ᵥ v₂ ≠ 1) := by rfl

/-- Every vector in a CKR family is ternary. -/
theorem IsCKRFamily.isTernarySeq (hV : IsCKRFamily V) (hv : v ∈ V) : IsTernarySeq v := (hV.1 v hv).1

/-- Every vector in a CKR family has squared norm `3`. -/
theorem IsCKRFamily.dotProduct_self (hV : IsCKRFamily V) (hv : v ∈ V) : v ⬝ᵥ v = 3 := (hV.1 v hv).2

/-- Distinct vectors in a CKR family do not have dot product `1`. -/
theorem IsCKRFamily.dotProduct_ne_one (hV : IsCKRFamily V) (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V)
    (hne : v₁ ≠ v₂) : v₁ ⬝ᵥ v₂ ≠ 1 := hV.2 v₁ hv₁ v₂ hv₂ hne

/-- Any subfamily of a CKR family is a CKR family. -/
theorem IsCKRFamily.subset (hV : IsCKRFamily V) (hsub : W ⊆ V) : IsCKRFamily W :=
  ⟨fun _ hv ↦ hV.1 _ (hsub hv), fun _ h₁ _ h₂ ↦ hV.2 _ (hsub h₁) _ (hsub h₂)⟩

/-- The support of a vector `v : Fin n → ℤ`. -/
def vecSupp (v : Fin n → ℤ) : Finset (Fin n) := univ.filter (fun i ↦ v i ≠ 0)

/-- Definitional unfolding of `vecSupp`. -/
theorem vecSupp_def (v : Fin n → ℤ) : vecSupp v = univ.filter (fun i ↦ v i ≠ 0) := by rfl

/-- Membership characterization for `vecSupp`. -/
@[simp] theorem mem_vecSupp {i : Fin n} : i ∈ vecSupp v ↔ v i ≠ 0 := by simp [vecSupp_def]

/-- Every nonzero coordinate of a ternary sequence equals `1` or `-1`. -/
theorem val_eq_one_or_neg_one_of_mem_vecSupp (hv : IsTernarySeq v) {i : Fin n}
    (hi : i ∈ vecSupp v) : v i = 1 ∨ v i = -1 := by
  rcases isTernarySeq_iff.mp hv i with h | h | h
  · exact Or.inl h
  · exact absurd h (mem_vecSupp.mp hi)
  · exact Or.inr h

/-- The dot product of two vectors equals the sum over their shared support. -/
theorem dotProduct_eq_sum_inter_vecSupp (v₁ v₂ : Fin n → ℤ) :
    v₁ ⬝ᵥ v₂ = ∑ i ∈ vecSupp v₁ ∩ vecSupp v₂, v₁ i * v₂ i := by
  rw [dotProduct]; symm
  refine sum_subset (subset_univ _) fun i _ hi ↦ ?_
  rw [mem_inter, mem_vecSupp, mem_vecSupp, not_and_or, not_not, not_not] at hi
  rcases hi with h | h <;> simp [h]

/-- Every vector in a CKR family has support of cardinality `3`. -/
theorem card_vecSupp_eq_three (hV : IsCKRFamily V) (hv : v ∈ V) : (vecSupp v).card = 3 := by
  have hdot := hV.dotProduct_self hv
  rw [dotProduct_eq_sum_inter_vecSupp, inter_self] at hdot
  have hsum : ∑ i ∈ vecSupp v, v i * v i = ((vecSupp v).card : ℤ) := by
    rw [sum_congr rfl (g := fun _ ↦ (1 : ℤ)) fun i hi ↦ by
      rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv) hi with h | h <;> simp [h]]
    simp
  omega

/-- If two CKR vectors have supports meeting in `{i}`, they have opposite signs at `i`. -/
theorem sign_neg_of_inter_vecSupp_eq_singleton (hV : IsCKRFamily V) (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V)
    {i : Fin n} (hinter : vecSupp v₁ ∩ vecSupp v₂ = {i}) : v₁ i = -v₂ i := by
  have hne : v₁ ≠ v₂ := by
    rintro rfl; have hc := card_vecSupp_eq_three hV hv₁
    rw [inter_self] at hinter; rw [hinter, card_singleton] at hc; omega
  have hdot := hV.dotProduct_ne_one hv₁ hv₂ hne
  rw [dotProduct_eq_sum_inter_vecSupp, hinter, sum_singleton] at hdot
  have hi := mem_inter.mp (hinter ▸ mem_singleton_self i)
  rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv₁) hi.1 with h₁ | h₁ <;>
    rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv₂) hi.2 with h₂ | h₂ <;>
    simp [h₁, h₂] at hdot ⊢

/-- Two CKR vectors with the same support agreeing on two distinct coordinates are equal. -/
theorem eq_of_vecSupp_eq_of_eq_on_two (hV : IsCKRFamily V) (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V)
    (hsupp : vecSupp v₁ = vecSupp v₂) {i j : Fin n} (hij : i ≠ j)
    (hi : i ∈ vecSupp v₁) (hj : j ∈ vecSupp v₁) (hvi : v₁ i = v₂ i) (hvj : v₁ j = v₂ j) :
    v₁ = v₂ := by
  by_contra hne
  obtain ⟨k, hki, hkj, hk, htriple⟩ :=
    exists_third_of_card_three (card_vecSupp_eq_three hV hv₁) hij hi hj
  have hvk : v₁ k ≠ v₂ k := fun heq ↦ hne (funext fun x ↦ by
    by_cases hx : x ∈ vecSupp v₁
    · rw [htriple] at hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · have h₁ : v₁ x = 0 := by simpa [mem_vecSupp] using hx
      have h₂ : v₂ x = 0 := by simpa [hsupp, mem_vecSupp] using hx
      omega)
  have hdot := hV.dotProduct_ne_one hv₁ hv₂ hne
  rw [dotProduct_eq_sum_inter_vecSupp, ← hsupp, inter_self, htriple,
    sum_insert (by simp [hij, hki.symm]), sum_insert (by simp [hkj.symm]),
    sum_singleton, ← hvi, ← hvj] at hdot
  rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv₁) hi with hi₁ | hi₁ <;>
    rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv₁) hj with hj₁ | hj₁ <;>
    rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv₁) hk with hk₁ | hk₁ <;>
    rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv₂)
      (hsupp ▸ hk) with hk₂ | hk₂ <;>
    simp [hi₁, hj₁, hk₁, hk₂] at hdot hvk

/-- Two distinct CKR vectors with support `S` agreeing at `i ∈ S` have opposite signs elsewhere. -/
theorem neg_of_vecSupp_eq_of_coord_eq_of_ne (hV : IsCKRFamily V) (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V)
    (hne : v₁ ≠ v₂) {S : Finset (Fin n)} (hs₁ : vecSupp v₁ = S) (hs₂ : vecSupp v₂ = S)
    {i j : Fin n} (hi : i ∈ S) (hvi : v₁ i = v₂ i) (hj : j ∈ S) (hji : j ≠ i) : v₁ j = -v₂ j := by
  have hneq : v₁ j ≠ v₂ j := fun heq ↦ hne (eq_of_vecSupp_eq_of_eq_on_two hV hv₁ hv₂
    (hs₁.trans hs₂.symm) hji.symm (hs₁ ▸ hi) (hs₁ ▸ hj) hvi heq)
  rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv₁) (hs₁ ▸ hj) with h₁ | h₁ <;>
    rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv₂) (hs₂ ▸ hj) with h₂ | h₂ <;>
    omega

/-- At most one CKR vector has support `S` and prescribed values at two distinct `i, j ∈ S`. -/
theorem card_filter_vecSupp_eq_and_two_coords_le_one (hV : IsCKRFamily V) (S : Finset (Fin n))
    {i j : Fin n} (hij : i ≠ j) (hi : i ∈ S) (hj : j ∈ S) (si sj : ℤ) :
    (V.filter (fun v ↦ vecSupp v = S ∧ v i = si ∧ v j = sj)).card ≤ 1 :=
  card_le_one.mpr fun _ h₁ _ h₂ ↦ by
    rw [mem_filter] at h₁ h₂
    exact eq_of_vecSupp_eq_of_eq_on_two hV h₁.1 h₂.1 (h₁.2.1.trans h₂.2.1.symm) hij
      (h₁.2.1 ▸ hi) (h₁.2.1 ▸ hj) (h₁.2.2.1.trans h₂.2.2.1.symm) (h₁.2.2.2.trans h₂.2.2.2.symm)

/-- At most two CKR vectors have support `S` and a prescribed value at `i ∈ S`. -/
theorem card_filter_vecSupp_eq_and_coord_le_two (hV : IsCKRFamily V) (S : Finset (Fin n))
    {i : Fin n} (hi : i ∈ S) (s : ℤ) : (V.filter (fun v ↦ vecSupp v = S ∧ v i = s)).card ≤ 2 := by
  by_cases hS : S.card = 3
  · obtain ⟨j, hj⟩ := card_pos.mp (by rw [card_erase_of_mem hi, hS]; omega : 0 < (S.erase i).card)
    obtain ⟨hji, hjS⟩ := mem_erase.mp hj
    refine card_le_of_val_pm (V.filter (fun v ↦ vecSupp v = S ∧ v i = s)) (j := j) (k := 1)
      (fun v hv ↦ val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq (mem_filter.mp hv).1)
        ((mem_filter.mp hv).2.1 ▸ hjS)) ?_ ?_
    · exact (card_le_card fun v hv ↦ by simp only [mem_filter] at hv ⊢; exact ⟨hv.1.1, hv.1.2.1,
        hv.1.2.2, hv.2⟩).trans
        (card_filter_vecSupp_eq_and_two_coords_le_one hV S hji.symm hi hjS s 1)
    · exact (card_le_card fun v hv ↦ by simp only [mem_filter] at hv ⊢; exact ⟨hv.1.1, hv.1.2.1,
        hv.1.2.2, hv.2⟩).trans
        (card_filter_vecSupp_eq_and_two_coords_le_one hV S hji.symm hi hjS s (-1))
  · have h0 : V.filter (fun v ↦ vecSupp v = S ∧ v i = s) = ∅ :=
      filter_eq_empty_iff.mpr fun v hv h ↦ hS (h.1 ▸ card_vecSupp_eq_three hV hv)
    simp [h0]

/-- At most four CKR vectors share a given support `S`. -/
theorem card_filter_vecSupp_eq_le_four (hV : IsCKRFamily V) (S : Finset (Fin n)) :
    (V.filter (fun v ↦ vecSupp v = S)).card ≤ 4 := by
  by_cases hS : S.Nonempty
  · obtain ⟨i, hi⟩ := hS
    refine card_le_of_val_pm (V.filter (fun v ↦ vecSupp v = S)) (j := i) (k := 2)
      (fun v hv ↦ val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq (mem_filter.mp hv).1)
        ((mem_filter.mp hv).2 ▸ hi)) ?_ ?_
    · exact (card_le_card fun v hv ↦ by simp only [mem_filter] at hv ⊢; exact ⟨hv.1.1, hv.1.2,
      hv.2⟩)
        |>.trans (card_filter_vecSupp_eq_and_coord_le_two hV S hi 1)
    · exact (card_le_card fun v hv ↦ by simp only [mem_filter] at hv ⊢; exact ⟨hv.1.1, hv.1.2,
      hv.2⟩)
        |>.trans (card_filter_vecSupp_eq_and_coord_le_two hV S hi (-1))
  · rw [not_nonempty_iff_eq_empty] at hS
    have h0 : V.filter (fun v ↦ vecSupp v = S) = ∅ := filter_eq_empty_iff.mpr fun v hv h ↦ by
      have hc := card_vecSupp_eq_three hV hv; rw [h, hS, card_empty] at hc; omega
    simp [h0]

/-- If at least `3` CKR vectors have support `S`, both signs appear at every `i ∈ S`. -/
theorem exists_mem_vecSupp_eq_and_coord_eq_of_three_le_card (hV : IsCKRFamily V)
    {S : Finset (Fin n)} (hcard : 3 ≤ (V.filter (fun v ↦ vecSupp v = S)).card)
    {i : Fin n} (hi : i ∈ S) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ v ∈ V, vecSupp v = S ∧ v i = s := by
  by_contra hnone; push Not at hnone
  have hle := (card_le_card (show V.filter (fun v ↦ vecSupp v = S) ⊆
      V.filter (fun v ↦ vecSupp v = S ∧ v i = -s) from fun v hv ↦ by
    rw [mem_filter] at hv ⊢; refine ⟨hv.1, hv.2, ?_⟩
    have hne := hnone v hv.1 hv.2
    rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv.1) (hv.2 ▸ hi) with h | h <;>
      rcases hs with rfl | rfl <;> omega)).trans
    (card_filter_vecSupp_eq_and_coord_le_two hV S hi (-s))
  omega

/-- At most `16` CKR vectors have support contained in a fixed `4`-element set `Q`. -/
theorem card_filter_vecSupp_subset_four_le_sixteen (hV : IsCKRFamily V)
    {Q : Finset (Fin n)} (hQ : Q.card = 4) : (V.filter (fun v ↦ vecSupp v ⊆ Q)).card ≤ 16 := by
  have h := card_le_mul_of_mapsTo (s := V.filter (fun v ↦ vecSupp v ⊆ Q)) (t := Q.powersetCard 3)
    vecSupp (k := 4)
    (fun v hv ↦ mem_powersetCard.mpr
      ⟨(mem_filter.mp hv).2, card_vecSupp_eq_three hV (mem_filter.mp hv).1⟩)
    (fun S _ ↦ (card_le_card fun v hv ↦ by simp only [mem_filter] at hv ⊢; exact ⟨hv.1.1, hv.2⟩)
      |>.trans (card_filter_vecSupp_eq_le_four hV S))
  simpa [card_powersetCard, hQ] using h

/-- If no CKR vector supported in a `4`-set `Q` takes value `s ∈ {1, -1}` at `i ∈ Q`, then at
most `10` vectors have support contained in `Q`. -/
theorem card_filter_vecSupp_subset_four_le_ten_of_empty_lit (hV : IsCKRFamily V)
    {Q : Finset (Fin n)} (hQ : Q.card = 4) {i : Fin n} (hi : i ∈ Q) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (hempty : ∀ v ∈ V, vecSupp v ⊆ Q → v i ≠ s) :
    (V.filter (fun v ↦ vecSupp v ⊆ Q)).card ≤ 10 := by
  set F := V.filter (fun v ↦ vecSupp v ⊆ Q); set P := Q.powersetCard 3
  have hcard_eq := card_eq_sum_card_fiberwise (s := F) (t := P) (f := vecSupp) fun v hv ↦
    mem_powersetCard.mpr ⟨(mem_filter.mp hv).2, card_vecSupp_eq_three hV (mem_filter.mp hv).1⟩
  rw [← sum_filter_add_sum_filter_not P (fun S ↦ i ∈ S)] at hcard_eq
  have h1 : ∑ S ∈ P.filter (fun S ↦ i ∈ S), (F.filter (fun v ↦ vecSupp v = S)).card ≤
      (P.filter (fun S ↦ i ∈ S)).card * 2 := (sum_le_sum fun S hS ↦ by
    obtain ⟨_, hiS⟩ := mem_filter.mp hS
    refine (card_le_card fun v hv ↦ ?_).trans
      (card_filter_vecSupp_eq_and_coord_le_two hV S hiS (-s))
    simp only [F, mem_filter] at hv ⊢; refine ⟨hv.1.1, hv.2, ?_⟩
    have hne := hempty v hv.1.1 hv.1.2
    rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv.1.1) (hv.2 ▸ hiS) with h | h <;>
      rcases hs with rfl | rfl <;> omega).trans (by simp)
  have h2 : ∑ S ∈ P.filter (fun S ↦ i ∉ S), (F.filter (fun v ↦ vecSupp v = S)).card ≤
      (P.filter (fun S ↦ i ∉ S)).card * 4 := (sum_le_sum fun S _ ↦
    (card_le_card fun v hv ↦ by simp only [F, mem_filter] at hv ⊢; exact ⟨hv.1.1, hv.2⟩).trans
      (card_filter_vecSupp_eq_le_four hV S)).trans (by simp)
  have hnot_le : (P.filter (fun S ↦ i ∉ S)).card ≤ 1 :=
    (card_le_card fun S hS ↦ by
      obtain ⟨hSP, hni⟩ := mem_filter.mp hS; obtain ⟨hSQ, hSc⟩ := mem_powersetCard.mp hSP
      exact mem_singleton.mpr (eq_of_subset_of_card_le
        (fun x hx ↦ mem_erase.mpr ⟨fun h ↦ hni (h ▸ hx), hSQ hx⟩)
        (by rw [card_erase_of_mem hi, hQ, hSc]))).trans (by simp : ({Q.erase i} : Finset _).card ≤
          1)
  have htot : (P.filter (fun S ↦ i ∈ S)).card + (P.filter (fun S ↦ i ∉ S)).card = 4 := by
    rw [card_filter_add_card_filter_not, card_powersetCard, hQ]; rfl
  omega

/-! ## Signed Literals and Link-Graph Trichotomy -/

/-- A signed coordinate literal `(i, b)` representing `v i = 1` (`true`) or `-1` (`false`). -/
abbrev Lit (n : ℕ) := Fin n × Bool

/-- The integer sign `±1` associated with a Boolean polarity. -/
def litSign (b : Bool) : ℤ := if b then 1 else -1

/-- Definitional unfolding of `litSign`. -/
theorem litSign_def (b : Bool) : litSign b = if b then 1 else -1 := by rfl

/-- `litSign true = 1`. -/
@[simp] theorem litSign_true : litSign true = 1 := by rfl

/-- `litSign false = -1`. -/
@[simp] theorem litSign_false : litSign false = -1 := by rfl

/-- Negating a Boolean negates its sign. -/
@[simp] theorem litSign_not (b : Bool) : litSign (!b) = -litSign b := by cases b <;> rfl

/-- The square of a literal sign is `1`. -/
@[simp] theorem litSign_mul_self (b : Bool) : litSign b * litSign b = 1 := by cases b <;> rfl

/-- A literal sign is never zero. -/
@[simp] theorem litSign_ne_zero (b : Bool) : litSign b ≠ 0 := by cases b <;> decide

/-- A literal sign is either `1` or `-1`. -/
theorem litSign_eq_one_or_neg_one (b : Bool) : litSign b = 1 ∨ litSign b = -1 := by cases b <;> simp

/-- `litSign` is injective. -/
@[simp] theorem litSign_inj {b₁ b₂ : Bool} : litSign b₁ = litSign b₂ ↔ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> decide

/-- The opposite literal on the same coordinate. -/
def litNeg (l : Lit n) : Lit n := (l.1, !l.2)

/-- Definitional unfolding of `litNeg`. -/
theorem litNeg_def (l : Lit n) : litNeg l = (l.1, !l.2) := by rfl

/-- The coordinate of `litNeg l` equals that of `l`. -/
@[simp] theorem litNeg_fst (l : Lit n) : (litNeg l).1 = l.1 := by rfl

/-- The polarity of `litNeg l` is `!l.2`. -/
@[simp] theorem litNeg_snd (l : Lit n) : (litNeg l).2 = !l.2 := by rfl

/-- `litNeg` is an involution. -/
@[simp] theorem litNeg_litNeg (l : Lit n) : litNeg (litNeg l) = l := by
  rcases l with ⟨i, b⟩; cases b <;> rfl

/-- A literal is never equal to its negation. -/
theorem litNeg_ne (l : Lit n) : litNeg l ≠ l := fun h ↦ by
  have h2 := congrArg Prod.snd h; cases hb : l.2 <;> simp [litNeg_snd, hb] at h2

/-- The subfamily of vectors in `V` matching literal `l`. -/
def litVecs (V : Finset (Fin n → ℤ)) (l : Lit n) : Finset (Fin n → ℤ) :=
  V.filter (fun v ↦ v l.1 = litSign l.2)

/-- Definitional unfolding of `litVecs`. -/
theorem litVecs_def (V : Finset (Fin n → ℤ)) (l : Lit n) :
    litVecs V l = V.filter (fun v ↦ v l.1 = litSign l.2) := by rfl

/-- Membership characterization for `litVecs`. -/
@[simp] theorem mem_litVecs {l : Lit n} : v ∈ litVecs V l ↔ v ∈ V ∧ v l.1 = litSign l.2 := by
  simp [litVecs_def]

/-- The link graph edges of literal `l`: `(vecSupp v).erase l.1` for `v ∈ litVecs V l`. -/
def litEdges (V : Finset (Fin n → ℤ)) (l : Lit n) : Finset (Finset (Fin n)) :=
  (litVecs V l).image (fun v ↦ (vecSupp v).erase l.1)

/-- Definitional unfolding of `litEdges`. -/
theorem litEdges_def (V : Finset (Fin n → ℤ)) (l : Lit n) :
    litEdges V l = (litVecs V l).image (fun v ↦ (vecSupp v).erase l.1) := by rfl

/-- Membership characterization for `litEdges`. -/
@[simp] theorem mem_litEdges {l : Lit n} {e : Finset (Fin n)} :
    e ∈ litEdges V l ↔ ∃ v ∈ litVecs V l, (vecSupp v).erase l.1 = e := by simp [litEdges_def]

/-- Every link edge of a literal in a CKR family has cardinality `2` and avoids `l.1`. -/
theorem litEdges_card_eq_two (hV : IsCKRFamily V) {l : Lit n} {e : Finset (Fin n)}
    (he : e ∈ litEdges V l) : e.card = 2 ∧ l.1 ∉ e := by
  obtain ⟨v, hv, rfl⟩ := mem_litEdges.mp he; have hlv := mem_litVecs.mp hv
  exact ⟨by rw [card_erase_of_mem (mem_vecSupp.mpr (hlv.2 ▸ litSign_ne_zero l.2)),
    card_vecSupp_eq_three hV hlv.1], notMem_erase l.1 (vecSupp v)⟩

/-- The link graph of any literal in a CKR family is an intersecting family of `2`-sets. -/
theorem litEdges_intersecting (hV : IsCKRFamily V) {l : Lit n} {e₁ e₂ : Finset (Fin n)}
    (he₁ : e₁ ∈ litEdges V l) (he₂ : e₂ ∈ litEdges V l) : (e₁ ∩ e₂).Nonempty := by
  obtain ⟨v₁, hv₁, rfl⟩ := mem_litEdges.mp he₁; obtain ⟨v₂, hv₂, rfl⟩ := mem_litEdges.mp he₂
  have h₁ := mem_litVecs.mp hv₁; have h₂ := mem_litVecs.mp hv₂
  by_contra hdisj; rw [not_nonempty_iff_eq_empty] at hdisj
  have hneg := sign_neg_of_inter_vecSupp_eq_singleton hV h₁.1 h₂.1 (show vecSupp v₁ ∩ vecSupp v₂ =
    {l.1} by
    ext x; simp only [mem_inter, mem_singleton]
    refine ⟨fun ⟨hx₁, hx₂⟩ ↦ by_contra fun hne ↦ notMem_empty x (hdisj ▸
      mem_inter.mpr ⟨mem_erase.mpr ⟨hne, hx₁⟩, mem_erase.mpr ⟨hne, hx₂⟩⟩),
      fun hx ↦ hx ▸ ⟨mem_vecSupp.mpr (h₁.2 ▸ litSign_ne_zero l.2),
        mem_vecSupp.mpr (h₂.2 ▸ litSign_ne_zero l.2)⟩⟩)
  rw [h₁.2, h₂.2] at hneg; have := litSign_ne_zero l.2; omega

/-- Every intersecting family of `2`-sets is empty, a star, or a strict triangle. -/
theorem intersecting_two_sets_trichotomy {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (hcard : ∀ e ∈ E, e.card = 2)
    (hinter : ∀ e₁ ∈ E, ∀ e₂ ∈ E, (e₁ ∩ e₂).Nonempty) :
    E = ∅ ∨ (∃ c : α, ∀ e ∈ E, c ∈ e) ∨
    (∃ T : Finset α, T.card = 3 ∧ E = T.powersetCard 2 ∧ ¬ ∃ c : α, ∀ e ∈ E, c ∈ e) := by
  by_cases hE : E = ∅; · exact Or.inl hE
  by_cases hstar : ∃ c : α, ∀ e ∈ E, c ∈ e; · exact Or.inr (Or.inl hstar)
  right; right
  obtain ⟨e₁, he₁⟩ := ne_empty_iff_nonempty.mp hE
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hcard e₁ he₁)
  obtain ⟨e₂, he₂, hae₂⟩ : ∃ e₂ ∈ E, a ∉ e₂ := by by_contra h; push Not at h; exact hstar ⟨a, h⟩
  have hbe₂ := mem_pair_of_inter_nonempty (hinter {a, b} he₁ e₂ he₂) hae₂
  obtain ⟨c, hc_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hbe₂, hcard e₂ he₂])
  obtain ⟨hcb, hce₂⟩ := mem_erase.mp (hc_eq ▸ mem_singleton_self c)
  have hca : c ≠ a := fun h ↦ hae₂ (h ▸ hce₂)
  have he₂_eq : e₂ = {b, c} := finset_eq_pair (hcard e₂ he₂) hcb.symm hbe₂ hce₂
  subst he₂_eq
  obtain ⟨e₃, he₃, hbe₃⟩ : ∃ e₃ ∈ E, b ∉ e₃ := by by_contra h; push Not at h; exact hstar ⟨b, h⟩
  have he₃_eq : e₃ = {a, c} := finset_eq_pair (hcard e₃ he₃) hca.symm
    (mem_pair_of_inter_nonempty (by rw [pair_comm]; exact hinter {a, b} he₁ e₃ he₃) hbe₃)
    (mem_pair_of_inter_nonempty (hinter {b, c} he₂ e₃ he₃) hbe₃)
  subst he₃_eq
  refine ⟨{a, b, c}, by rw [card_insert_of_notMem (by simp [hab, hca.symm]), card_pair hcb.symm],
    ?_, hstar⟩
  ext e; rw [mem_powersetCard]; constructor
  · intro he; refine ⟨fun x hx ↦ by_contra fun hxT ↦ ?_, hcard e he⟩
    obtain ⟨y, hy_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hx, hcard e he])
    obtain ⟨hyx, hye⟩ := mem_erase.mp (hy_eq ▸ mem_singleton_self y)
    have he_eq := finset_eq_pair (hcard e he) hyx.symm hx hye
    have hmem : ∀ {p q : α}, {p, q} ∈ E → p ∈ ({a, b, c} : Finset α) →
        q ∈ ({a, b, c} : Finset α) → y = p ∨ y = q := fun {p q} hE' hp hq ↦ by
      simpa using mem_pair_of_inter_nonempty (a := x) (b := y) (e := {p, q})
        (by rw [inter_comm, ← he_eq]; exact hinter _ hE' e he)
        (fun hxp ↦ by
          simp only [mem_insert, mem_singleton] at hxp
          rcases hxp with rfl | rfl
          · exact hxT hp
          · exact hxT hq)
    rcases hmem he₁ (by simp) (by simp) with rfl | rfl
    · rcases hmem he₂ (by simp) (by simp) with h | h
      · exact hab h
      · exact hca h.symm
    · rcases hmem he₃ (by simp) (by simp) with h | h
      · exact hab h.symm
      · exact hcb h.symm
  · rintro ⟨hsub, hce⟩
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hce
    have hx := hsub (by simp : x ∈ ({x, y} : Finset α))
    have hy := hsub (by simp : y ∈ ({x, y} : Finset α))
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact absurd rfl hxy | assumption | rwa [pair_comm]

/-- Classification of the link graph of a signed literal. -/
inductive LitKind (n : ℕ) where | empty | star (c : Fin n) | triangle (T : Finset (Fin n))

/-- The link-graph classification of a literal `l` with respect to `V`. -/
noncomputable def litKind (V : Finset (Fin n → ℤ)) (l : Lit n) : LitKind n := by
  classical
  exact if litVecs V l = ∅ then .empty
    else if hStar : ∃ c : Fin n, ∀ e ∈ litEdges V l, c ∈ e then .star hStar.choose
    else if hTri : ∃ T : Finset (Fin n), T.card = 3 ∧ litEdges V l = T.powersetCard 2 then
      .triangle hTri.choose
    else .empty

/-- A literal in a CKR family has link kind `.empty` iff `litVecs V l = ∅`. -/
theorem litKind_empty_iff (hV : IsCKRFamily V) {l : Lit n} :
    litKind V l = .empty ↔ litVecs V l = ∅ := by
  classical
  unfold litKind
  by_cases hE : litVecs V l = ∅; · simp only [hE, ↓reduceIte]
  simp only [hE, ↓reduceIte, iff_false]
  by_cases hStar : ∃ c : Fin n, ∀ e ∈ litEdges V l, c ∈ e
  · simp only [hStar, ↓reduceDIte, reduceCtorEq, not_false_eq_true]
  simp only [hStar, ↓reduceDIte]
  rcases intersecting_two_sets_trichotomy (litEdges V l) (fun _ h ↦ (litEdges_card_eq_two hV h).1)
      (fun _ h₁ _ h₂ ↦ litEdges_intersecting hV h₁ h₂) with h0 | h1 | ⟨T, hTc, hTe, _⟩
  · exact absurd h0 (by rw [litEdges_def, image_eq_empty]; exact hE)
  · exact absurd h1 hStar
  · have hTri : ∃ T : Finset (Fin n), T.card = 3 ∧ litEdges V l = T.powersetCard 2 := ⟨T, hTc, hTe⟩
    simp only [hTri, ↓reduceDIte, reduceCtorEq, not_false_eq_true]

/-- Full specification of a star literal. -/
theorem litKind_star_spec {l : Lit n} {c : Fin n} (hstar : litKind V l = .star c) :
    (litVecs V l).Nonempty ∧ c ≠ l.1 ∧
    (∀ e ∈ litEdges V l, c ∈ e) ∧ (∀ v ∈ litVecs V l, c ∈ vecSupp v) := by
  classical
  unfold litKind at hstar
  by_cases hE : litVecs V l = ∅; · simp only [hE, ↓reduceIte, reduceCtorEq] at hstar
  simp only [hE, ↓reduceIte] at hstar
  by_cases hS : ∃ c' : Fin n, ∀ e ∈ litEdges V l, c' ∈ e
  · simp only [hS, ↓reduceDIte, LitKind.star.injEq] at hstar; subst hstar
    obtain ⟨v₀, hv₀⟩ := ne_empty_iff_nonempty.mp hE; have hall := hS.choose_spec
    exact ⟨⟨v₀, hv₀⟩, (mem_erase.mp (hall _ (mem_litEdges.mpr ⟨v₀, hv₀, rfl⟩))).1, hall,
      fun v hv ↦ erase_subset l.1 (vecSupp v) (hall _ (mem_litEdges.mpr ⟨v, hv, rfl⟩))⟩
  · simp only [hS, ↓reduceDIte] at hstar; split_ifs at hstar

/-- If `litKind V l = .star c`, then `c ≠ l.1` and `c ∈ vecSupp v` for all `v ∈ litVecs V l`. -/
theorem litKind_star_mem_vecSupp {l : Lit n} {c : Fin n} (hstar : litKind V l = .star c) :
    c ≠ l.1 ∧ ∀ v ∈ litVecs V l, c ∈ vecSupp v :=
  ⟨(litKind_star_spec hstar).2.1, (litKind_star_spec hstar).2.2.2⟩

/-- Full specification of a triangle literal in a CKR family. -/
theorem litKind_triangle_spec (hV : IsCKRFamily V) {l : Lit n} {T : Finset (Fin n)}
    (htri : litKind V l = .triangle T) :
    T.card = 3 ∧ l.1 ∉ T ∧ litEdges V l = T.powersetCard 2 ∧
    (¬ ∃ c : Fin n, ∀ e ∈ litEdges V l, c ∈ e) ∧ (litVecs V l).card ≤ 6 := by
  classical
  unfold litKind at htri
  by_cases hE : litVecs V l = ∅; · simp only [hE, ↓reduceIte, reduceCtorEq] at htri
  simp only [hE, ↓reduceIte] at htri
  by_cases hS : ∃ c : Fin n, ∀ e ∈ litEdges V l, c ∈ e
  · simp only [hS, ↓reduceDIte, reduceCtorEq] at htri
  simp only [hS, ↓reduceDIte] at htri
  by_cases hT : ∃ T' : Finset (Fin n), T'.card = 3 ∧ litEdges V l = T'.powersetCard 2
  · simp only [hT, ↓reduceDIte, LitKind.triangle.injEq] at htri; subst htri
    have hspec := hT.choose_spec
    have hnotmem : l.1 ∉ hT.choose := fun hmem ↦ by
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem hmem, hspec.1]; omega :
        0 < (hT.choose.erase l.1).card)
      exact (litEdges_card_eq_two hV (hspec.2 ▸ mem_powersetCard.mpr ⟨fun y hy ↦ by
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hmem
        · exact (mem_erase.mp hx).2, card_pair (mem_erase.mp hx).1.symm⟩)).2 (by simp)
    have hcard_le : (litVecs V l).card ≤ (hT.choose.powersetCard 2).card * 2 :=
      card_le_mul_of_mapsTo (fun v ↦ (vecSupp v).erase l.1)
        (fun v hv ↦ hspec.2 ▸ mem_litEdges.mpr ⟨v, hv, rfl⟩)
        (fun e _ ↦ (card_le_card fun v hv ↦ by
          rw [mem_filter] at hv ⊢; have hlv := mem_litVecs.mp hv.1
          exact ⟨hlv.1, by rw [← hv.2,
            insert_erase (mem_vecSupp.mpr (hlv.2 ▸ litSign_ne_zero l.2))],
            hlv.2⟩).trans (card_filter_vecSupp_eq_and_coord_le_two hV (insert l.1 e)
            (mem_insert_self l.1 e) (litSign l.2)))
    exact ⟨hspec.1, hnotmem, hspec.2, hS, by simpa [card_powersetCard, hspec.1] using hcard_le⟩
  · simp only [hT, ↓reduceDIte, reduceCtorEq] at htri

/-- In a family of at least two `2`-element sets, a common vertex is unique. -/
theorem star_center_unique_of_two_le_card {α : Type*}
    {E : Finset (Finset α)} (hcard : ∀ e ∈ E, e.card = 2) (h2 : 2 ≤ E.card)
    {c c' : α} (hc : ∀ e ∈ E, c ∈ e) (hc' : ∀ e ∈ E, c' ∈ e) : c = c' := by
  classical
  by_contra hne
  have hle := card_le_card (show E ⊆ {{c, c'}} from fun e he ↦
    mem_singleton.mpr (finset_eq_pair (hcard e he) hne (hc e he) (hc' e he)))
  simp only [card_singleton] at hle; omega

/-- If a literal has at least `3` distinct link edges containing `c`, its link kind is `.star c`. -/
theorem litKind_star_of_three_edges_containing (hV : IsCKRFamily V) {l : Lit n} {c : Fin n}
    {E' : Finset (Finset (Fin n))} (hsub : E' ⊆ litEdges V l)
    (h3 : 3 ≤ E'.card) (hc : ∀ e ∈ E', c ∈ e) : litKind V l = .star c := by
  obtain ⟨e₀, he₀⟩ := card_pos.mp (by omega : 0 < E'.card)
  obtain ⟨v₀, hv₀, _⟩ := mem_litEdges.mp (hsub he₀)
  cases hk : litKind V l with
  | empty => exact absurd ((litKind_empty_iff hV).mp hk) (ne_empty_iff_nonempty.mpr ⟨v₀, hv₀⟩)
  | star c' => rw [star_center_unique_of_two_le_card
      (fun _ h ↦ (litEdges_card_eq_two hV (hsub h)).1) (by omega)
      (fun _ h ↦ (litKind_star_spec hk).2.2.1 _ (hsub h)) hc]
  | triangle T =>
    obtain ⟨hTcard, _, hTeq, _, _⟩ := litKind_triangle_spec hV hk
    have hEsub : E' ⊆ (T.erase c).image (fun x ↦ {c, x}) := fun e he ↦ by
      have heT := mem_powersetCard.mp (hTeq ▸ hsub he)
      obtain ⟨x, hx_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (hc e he), heT.2])
      obtain ⟨hxc, hxe⟩ := mem_erase.mp (hx_eq ▸ mem_singleton_self x)
      exact mem_image.mpr ⟨x, mem_erase.mpr ⟨hxc, heT.1 hxe⟩,
        (finset_eq_pair heT.2 hxc.symm (hc e he) hxe).symm⟩
    have hcT : c ∈ T := (mem_powersetCard.mp (hTeq ▸ hsub he₀)).1 (hc e₀ he₀)
    have hle := (card_le_card hEsub).trans card_image_le
    rw [card_erase_of_mem hcT, hTcard] at hle; omega

/-! ## Signed 2-Cycles and 3-Cores -/

/-- Two literals form a signed 2-cycle if each is a star centered at the other's coordinate. -/
def IsTwoCycle (V : Finset (Fin n → ℤ)) (l₁ l₂ : Lit n) : Prop :=
  litKind V l₁ = .star l₂.1 ∧ litKind V l₂ = .star l₁.1

/-- Definitional unfolding of `IsTwoCycle`. -/
theorem isTwoCycle_def (V : Finset (Fin n → ℤ)) (l₁ l₂ : Lit n) :
    IsTwoCycle V l₁ l₂ = (litKind V l₁ = .star l₂.1 ∧ litKind V l₂ = .star l₁.1) := by rfl

/-- Characterization of `IsTwoCycle`. -/
@[simp] theorem isTwoCycle_iff {l₁ l₂ : Lit n} :
    IsTwoCycle V l₁ l₂ ↔ litKind V l₁ = .star l₂.1 ∧ litKind V l₂ = .star l₁.1 := by rfl

/-- `IsTwoCycle` is symmetric. -/
theorem IsTwoCycle.symm {l₁ l₂ : Lit n} (h : IsTwoCycle V l₁ l₂) : IsTwoCycle V l₂ l₁ := ⟨h.2, h.1⟩

/-- The two literals in a 2-cycle lie on distinct coordinates. -/
theorem IsTwoCycle.fst_ne {l₁ l₂ : Lit n} (h : IsTwoCycle V l₁ l₂) :
    l₁.1 ≠ l₂.1 := (litKind_star_mem_vecSupp h.1).1.symm

/-- The partner coordinate of a literal in a 2-cycle is uniquely determined. -/
theorem IsTwoCycle.fst_eq_of_eq_left {l₁ l₂ l₂' : Lit n}
    (h : IsTwoCycle V l₁ l₂) (h' : IsTwoCycle V l₁ l₂') : l₂.1 = l₂'.1 :=
  LitKind.star.inj (h.1.symm.trans h'.1)

/-- For a 2-cycle `l₁, l₂` and `x`, at most one CKR vector has support `{l₁.1, l₂.1, x}`
matching both literals. -/
theorem card_filter_twoCycle_eq_triple_le_one (hV : IsCKRFamily V) {l₁ l₂ : Lit n}
    (hcyc : IsTwoCycle V l₁ l₂) (x : Fin n) :
    (V.filter (fun v ↦ vecSupp v = {l₁.1, l₂.1, x} ∧
      v l₁.1 = litSign l₁.2 ∧ v l₂.1 = litSign l₂.2)).card ≤ 1 :=
  card_filter_vecSupp_eq_and_two_coords_le_one hV {l₁.1, l₂.1, x} hcyc.fst_ne
    (by simp) (by simp) (litSign l₁.2) (litSign l₂.2)

/-- At most `n - 2` CKR vectors match both literals of a 2-cycle `l₁, l₂`. -/
theorem card_filter_twoCycle_le (hV : IsCKRFamily V) {l₁ l₂ : Lit n} (hcyc : IsTwoCycle V l₁ l₂) :
    (V.filter (fun v ↦ v l₁.1 = litSign l₁.2 ∧ v l₂.1 = litSign l₂.2)).card ≤ n - 2 := by
  set U := (univ.erase l₁.1).erase l₂.1
  have h := card_le_mul_of_mapsTo
    (s := V.filter (fun v ↦ v l₁.1 = litSign l₁.2 ∧ v l₂.1 = litSign l₂.2))
    (t := U.image (fun x ↦ {l₁.1, l₂.1, x})) vecSupp (k := 1)
    (fun v hv ↦ by
      rw [mem_filter] at hv
      obtain ⟨x, hx₁, hx₂, _, hsupp⟩ := exists_third_of_card_three (card_vecSupp_eq_three hV hv.1)
        hcyc.fst_ne (mem_vecSupp.mpr (hv.2.1 ▸ litSign_ne_zero l₁.2))
        (mem_vecSupp.mpr (hv.2.2 ▸ litSign_ne_zero l₂.2))
      exact mem_image.mpr ⟨x, mem_erase.mpr ⟨hx₂, mem_erase.mpr ⟨hx₁, mem_univ x⟩⟩, hsupp.symm⟩)
    (fun S hS ↦ by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hS
      exact (card_le_card fun v hv ↦ by simp only [mem_filter] at hv ⊢; exact ⟨hv.1.1, hv.2,
        hv.1.2.1, hv.1.2.2⟩).trans (card_filter_twoCycle_eq_triple_le_one hV hcyc x))
  have hU : U.card = n - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hcyc.fst_ne.symm, mem_univ l₂.1⟩),
      card_erase_of_mem (mem_univ l₁.1), card_univ, Fintype.card_fin]; omega
  exact h.trans (by simpa [hU] using card_image_le (s := U) (f := fun x ↦ {l₁.1, l₂.1, x}))

/-- A `3`-core of `V` is a `3`-set `A` whose six literals form three 2-cycles within `A`. -/
def IsThreeCore (V : Finset (Fin n → ℤ)) (A : Finset (Fin n)) : Prop :=
  A.card = 3 ∧ ∀ a ∈ A, ∃ c₁ c₂ : Fin n, ∃ s₁ s₂ : Bool, c₁ ∈ A ∧ c₂ ∈ A ∧ c₁ ≠ c₂ ∧
    IsTwoCycle V (a, true) (c₁, s₁) ∧ IsTwoCycle V (a, false) (c₂, s₂)

/-- Definitional unfolding of `IsThreeCore`. -/
theorem isThreeCore_def (V : Finset (Fin n → ℤ)) (A : Finset (Fin n)) :
    IsThreeCore V A = (A.card = 3 ∧ ∀ a ∈ A, ∃ c₁ c₂ : Fin n, ∃ s₁ s₂ : Bool,
      c₁ ∈ A ∧ c₂ ∈ A ∧ c₁ ≠ c₂ ∧
      IsTwoCycle V (a, true) (c₁, s₁) ∧ IsTwoCycle V (a, false) (c₂, s₂)) := by rfl

/-- Characterization of `IsThreeCore`. -/
theorem isThreeCore_iff {A : Finset (Fin n)} :
    IsThreeCore V A ↔ A.card = 3 ∧ ∀ a ∈ A, ∃ c₁ c₂ : Fin n, ∃ s₁ s₂ : Bool,
      c₁ ∈ A ∧ c₂ ∈ A ∧ c₁ ≠ c₂ ∧
      IsTwoCycle V (a, true) (c₁, s₁) ∧ IsTwoCycle V (a, false) (c₂, s₂) := by rfl

/-- Every `3`-core has cardinality `3`. -/
theorem IsThreeCore.card_eq {A : Finset (Fin n)} (hA : IsThreeCore V A) : A.card = 3 := hA.1

/-- Distinct `3`-cores are pairwise disjoint. -/
theorem IsThreeCore.disjoint_of_ne {A B : Finset (Fin n)}
    (hA : IsThreeCore V A) (hB : IsThreeCore V B) (hne : A ≠ B) : Disjoint A B := by
  rw [disjoint_left]; intro a haA haB
  obtain ⟨c₁, c₂, _, _, hc₁A, hc₂A, hc₁₂, hA1, hA2⟩ := hA.2 a haA
  obtain ⟨d₁, d₂, _, _, hd₁B, hd₂B, _, hB1, hB2⟩ := hB.2 a haB
  have h1 := hA1.fst_eq_of_eq_left hB1; have h2 := hA2.fst_eq_of_eq_left hB2; subst h1; subst h2
  exact hne ((finset_eq_triple hA.1 hA1.fst_ne hA2.fst_ne hc₁₂ haA hc₁A hc₂A).trans
    (finset_eq_triple hB.1 hA1.fst_ne hA2.fst_ne hc₁₂ haB hd₁B hd₂B).symm)

/-- Any CKR vector whose support meets a `3`-core `A` meets `A` in at least `2` coordinates. -/
theorem IsThreeCore.inter_vecSupp_card_ge_two (hV : IsCKRFamily V) {A : Finset (Fin n)}
    (hA : IsThreeCore V A) (hv : v ∈ V) (hinter : (vecSupp v ∩ A).Nonempty) :
    2 ≤ (vecSupp v ∩ A).card := by
  obtain ⟨a, ha⟩ := hinter; rw [mem_inter] at ha
  obtain ⟨c₁, c₂, _, _, hc₁A, hc₂A, _, h1, h2⟩ := hA.2 a ha.2
  have hpair : ∀ (c : Fin n), a ≠ c → c ∈ vecSupp v → c ∈ A → 2 ≤ (vecSupp v ∩ A).card :=
    fun c hne hcv hcA ↦ (card_pair hne).symm.trans_le (card_le_card fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.mpr ha
      · exact mem_inter.mpr ⟨hcv, hcA⟩)
  rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv) ha.1 with hva | hva
  · exact hpair c₁ h1.fst_ne
      ((litKind_star_mem_vecSupp h1.1).2 v (mem_litVecs.mpr ⟨hv, by simp [hva]⟩)) hc₁A
  · exact hpair c₂ h2.fst_ne
      ((litKind_star_mem_vecSupp h2.1).2 v (mem_litVecs.mpr ⟨hv, by simp [hva]⟩)) hc₂A

/-- At most `4` CKR vectors have support contained in a `3`-core `A`. -/
theorem IsThreeCore.card_inside_le_four (hV : IsCKRFamily V) {A : Finset (Fin n)}
    (hA : IsThreeCore V A) : (V.filter (fun v ↦ vecSupp v ⊆ A)).card ≤ 4 :=
  (card_le_card fun v hv ↦ by
    rw [mem_filter] at hv ⊢
    exact ⟨hv.1, eq_of_subset_of_card_le hv.2 (by rw [hA.1, card_vecSupp_eq_three hV hv.1])⟩).trans
    (card_filter_vecSupp_eq_le_four hV A)

private theorem threeCore_coord_eq_of_vecSupp_eq (hV : IsCKRFamily V) {A : Finset (Fin n)}
    (hA : IsThreeCore V A) {z a b : Fin n} (hz : z ∉ A) (ha : a ∈ A)
    (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V)
    (hs₁ : vecSupp v₁ = {z, a, b}) (hs₂ : vecSupp v₂ = {z, a, b}) : v₁ a = v₂ a := by
  obtain ⟨c₁, c₂, _, _, hc₁A, hc₂A, hc₁₂, h1, h2⟩ := hA.2 a ha
  have hforce : ∀ {w : Fin n → ℤ} {c : Fin n} {s : Bool}, w ∈ V → vecSupp w = {z, a, b} →
      litKind V (a, s) = .star c → c ∈ A → w a = litSign s → c = b :=
    fun {w c s} hw hsupp hst hcA hwa ↦ by
      have hc := (litKind_star_mem_vecSupp hst).2 w (mem_litVecs.mpr ⟨hw, hwa⟩)
      rw [hsupp] at hc; simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact absurd hcA hz
      · exact absurd rfl (litKind_star_mem_vecSupp hst).1.symm
      · rfl
  rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv₁)
      (show a ∈ vecSupp v₁ by rw [hs₁]; simp) with h | h <;>
    rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv₂)
      (show a ∈ vecSupp v₂ by rw [hs₂]; simp) with h' | h'
  · omega
  · exact absurd ((hforce hv₁ hs₁ h1.1 hc₁A (by simpa)).trans
      (hforce hv₂ hs₂ h2.1 hc₂A (by simpa)).symm) hc₁₂
  · exact absurd ((hforce hv₂ hs₂ h1.1 hc₁A (by simpa)).trans
      (hforce hv₁ hs₁ h2.1 hc₂A (by simpa)).symm) hc₁₂
  · omega

/-- For any external coordinate `z ∉ A` of a `3`-core `A`, at most `3` CKR vectors contain `z`
and meet `A`. -/
theorem IsThreeCore.card_cross_vertex_le_three (hV : IsCKRFamily V) {A : Finset (Fin n)}
    (hA : IsThreeCore V A) {z : Fin n} (hz : z ∉ A) :
    (V.filter (fun v ↦ z ∈ vecSupp v ∧ (vecSupp v ∩ A).Nonempty)).card ≤ 3 := by
  have h := card_le_mul_of_mapsTo
    (s := V.filter (fun v ↦ z ∈ vecSupp v ∧ (vecSupp v ∩ A).Nonempty))
    (t := A.powersetCard 2) (fun v ↦ vecSupp v ∩ A) (k := 1)
    (fun v hv ↦ by
      rw [mem_filter] at hv; have hge := hA.inter_vecSupp_card_ge_two hV hv.1 hv.2.2
      have hle := card_le_card (show vecSupp v ∩ A ⊆ (vecSupp v).erase z from fun x hx ↦
        mem_erase.mpr ⟨fun h ↦ hz (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩)
      rw [card_erase_of_mem hv.2.1, card_vecSupp_eq_three hV hv.1] at hle
      exact mem_powersetCard.mpr ⟨inter_subset_right, by omega⟩)
    (fun P hP ↦ by
      obtain ⟨hPA, hPc⟩ := mem_powersetCard.mp hP; obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hPc
      refine card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_; rw [mem_filter, mem_filter] at hw₁ hw₂
      have hsupp : ∀ {w : Fin n → ℤ}, w ∈ V → z ∈ vecSupp w → vecSupp w ∩ A = {a, b} →
          vecSupp w = {z, a, b} := fun {w} hw hzw hinter ↦ by
        have heq := eq_of_subset_of_card_le (show vecSupp w ∩ A ⊆ (vecSupp w).erase z from
          fun x hx ↦ mem_erase.mpr ⟨fun h ↦ hz (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩)
          (by rw [card_erase_of_mem hzw, card_vecSupp_eq_three hV hw, hinter, card_pair hab])
        rw [← insert_erase hzw, ← heq, hinter]
      have hs₁ := hsupp hw₁.1.1 hw₁.1.2.1 hw₁.2; have hs₂ := hsupp hw₂.1.1 hw₂.1.2.1 hw₂.2
      have hva := threeCore_coord_eq_of_vecSupp_eq hV hA hz (hPA (by simp : a ∈ ({a,
        b} : Finset _)))
        hw₁.1.1 hw₂.1.1 hs₁ hs₂
      have hvb := threeCore_coord_eq_of_vecSupp_eq hV hA hz (hPA (by simp : b ∈ ({a,
        b} : Finset _)))
        hw₁.1.1 hw₂.1.1 (by rw [hs₁]; ext x; simp; tauto) (by rw [hs₂]; ext x; simp; tauto)
      exact eq_of_vecSupp_eq_of_eq_on_two hV hw₁.1.1 hw₂.1.1 (hs₁.trans hs₂.symm)
        hab (by rw [hs₁]; simp) (by rw [hs₁]; simp) hva hvb)
  simpa [card_powersetCard, hA.1] using h

/-- If some vector matching an external literal `(z, s)` meets a `3`-core `A`, then every vector
matching `(z, s)` meets `A` in at least `2` coordinates and at most `3` vectors match `(z, s)`. -/
theorem IsThreeCore.litVecs_subset_touch_of_exists (hV : IsCKRFamily V) {A : Finset (Fin n)}
    (hA : IsThreeCore V A) {z : Fin n} (hz : z ∉ A) (s : Bool)
    (hex : ∃ v ∈ litVecs V (z, s), (vecSupp v ∩ A).Nonempty) :
    (∀ v ∈ litVecs V (z, s), 2 ≤ (vecSupp v ∩ A).card) ∧ (litVecs V (z, s)).card ≤ 3 := by
  obtain ⟨v₀, hv₀, hv₀A⟩ := hex; have hv₀' := mem_litVecs.mp hv₀
  have her_eq : (vecSupp v₀).erase z = vecSupp v₀ ∩ A :=
    (eq_of_subset_of_card_le (t := (vecSupp v₀).erase z) (fun x hx ↦ mem_erase.mpr
      ⟨fun h ↦ hz (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩)
      (by rw [card_erase_of_mem (mem_vecSupp.mpr (hv₀'.2 ▸ litSign_ne_zero s)),
        card_vecSupp_eq_three hV hv₀'.1]; exact hA.inter_vecSupp_card_ge_two hV hv₀'.1 hv₀A)).symm
  have htouch : ∀ v ∈ litVecs V (z, s), (vecSupp v ∩ A).Nonempty := fun v hv ↦ by
    obtain ⟨x, hx⟩ := litEdges_intersecting hV
      (mem_litEdges.mpr ⟨v₀, hv₀, rfl⟩) (mem_litEdges.mpr ⟨v, hv, rfl⟩)
    rw [mem_inter, her_eq, mem_inter] at hx
    exact ⟨x, mem_inter.mpr ⟨erase_subset z (vecSupp v) hx.2, hx.1.2⟩⟩
  exact ⟨fun v hv ↦ hA.inter_vecSupp_card_ge_two hV (mem_litVecs.mp hv).1 (htouch v hv),
    (card_le_card fun v hv ↦ mem_filter.mpr
      ⟨(mem_litVecs.mp hv).1, mem_vecSupp.mpr ((mem_litVecs.mp hv).2 ▸ litSign_ne_zero s),
        htouch v hv⟩).trans (hA.card_cross_vertex_le_three hV hz)⟩

end

end Combinatorics.CKR
