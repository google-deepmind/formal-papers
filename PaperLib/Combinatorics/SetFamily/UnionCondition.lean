module

public import PaperLib.Combinatorics.SetFamily.UpwardShift

/-!
# The $U(s, q)$ Union Condition, Coordinate Shifting, and Shifted Shadows

This module develops Frankl's union condition $U(s, q)$ (`Finset.HasUnionProperty`) for finite set
families over arbitrary ground types `α`, together with shadow preservation and minimum-element
lifting for left-compressed and coordinatewise shifted families:

1. **The $U(s, q)$ union condition and structural API**: defines `Finset.HasUnionProperty s q ℱ`
   requiring that every `s`-tuple of members of `ℱ` has union of cardinality at most `q`, together
   with empty and `s = 0` base cases, `s = 1` and `s = 2` characterizations, family and threshold
   monotonicity, the unconditional finite-subfamily characterization
   `Finset.hasUnionProperty_iff_forall_subset_card_le`, left antitonicity, and the `k`-uniform
   equivalences with `(2 * k - q)`-intersection (`Finset.hasUnionProperty_two_iff_isTIntersecting`)
   and ordinary intersection (`Finset.hasUnionProperty_two_iff_intersecting`).
2. **Coordinate-shift invariance and termination**: proves that elementary `(i, j)`-coordinate
   shifting preserves `HasUnionProperty s q` (`Finset.HasUnionProperty.coordShift`) on arbitrary
   ground types, and deduces termination into a coordinatewise shifted family preserving
   `HasUnionProperty s q`, cardinality, and `k`-uniformity on finite linearly ordered types
   (`Finset.exists_isCoordShifted_hasUnionProperty`).
3. **Shadow preservation of shiftedness**: proves that taking the lower shadow `∂ ℱ` preserves
   both `IsLeftCompressed` (`Finset.IsLeftCompressed.shadow`) and `IsCoordShifted`
   (`Finset.IsCoordShifted.shadow`), and establishes minimum-element shadow lifting
   (`Finset.IsLeftCompressed.insert_mem_of_mem_shadow`,
   `Finset.IsCoordShifted.insert_mem_of_mem_shadow`).
4. **Concrete witnesses**: exhibits `3`-uniform positive and negative `HasUnionProperty 2 5`
   witnesses on `Fin 6` (`Finset.exists_hasUnionProperty_and_not_fin_six`) and a shifted-shadow
   lifting witness on `Fin 3` (`Finset.exists_isLeftCompressed_shadow_fin_three`).

## Main declarations

- `Finset.HasUnionProperty`, `Finset.hasUnionProperty_def`, `Finset.hasUnionProperty_iff`,
  `Finset.hasUnionProperty_empty`, `Finset.hasUnionProperty_zero_left`,
  `Finset.hasUnionProperty_one_iff`, `Finset.hasUnionProperty_two_iff`,
  `Finset.HasUnionProperty.mono`, `Finset.HasUnionProperty.mono_right`,
  `Finset.hasUnionProperty_iff_forall_subset_card_le`,
  `Finset.HasUnionProperty.card_biUnion_le_of_subset`, `Finset.HasUnionProperty.anti_left`,
  `Finset.HasUnionProperty.card_union_le_of_mem`,
  `Finset.hasUnionProperty_two_iff_isTIntersecting`,
  `Finset.hasUnionProperty_two_iff_intersecting`: the `U(s, q)` union condition and its API.
- `Finset.HasUnionProperty.coordShift`, `Finset.exists_isCoordShifted_hasUnionProperty`:
  coordinate-shift invariance and shifted termination for `HasUnionProperty`.
- `Finset.IsLeftCompressed.shadow`, `Finset.IsCoordShifted.shadow`,
  `Finset.IsLeftCompressed.insert_mem_of_mem_shadow`,
  `Finset.IsCoordShifted.insert_mem_of_mem_shadow`: shadow preservation of shiftedness and
  minimum-element shadow lifting.
- `Finset.exists_hasUnionProperty_and_not_fin_six`,
  `Finset.exists_isLeftCompressed_shadow_fin_three`: concrete `[Nontrivial]` positive and
  negative witnesses.

## References

* Hongliang Lu, Xuechun Zhang, *A proof of Frankl-Kupavskii's conjecture on edge-union
  condition*, arXiv:2206.06218 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped FinsetFamily

namespace Finset

/-! ### 1. The $U(s, q)$ union condition and basic structural properties -/

section UnionProperty

variable {α : Type*} [DecidableEq α]

/-- A finite set family `ℱ` satisfies the `(s, q)`-union property `U(s, q)` if the union of any
`s`-tuple of members of `ℱ` (with repetitions allowed) has cardinality at most `q`. -/
def HasUnionProperty (s q : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  ∀ e : Fin s → Finset α, (∀ i, e i ∈ ℱ) → #(univ.biUnion e) ≤ q

/-- Definitional unfolding of `Finset.HasUnionProperty`. -/
theorem hasUnionProperty_def (s q : ℕ) (ℱ : Finset (Finset α)) :
    HasUnionProperty s q ℱ =
      (∀ e : Fin s → Finset α, (∀ i, e i ∈ ℱ) → #(univ.biUnion e) ≤ q) := rfl

/-- Indexed-union characterization of `Finset.HasUnionProperty`. -/
@[grind =] theorem hasUnionProperty_iff {s q : ℕ} {ℱ : Finset (Finset α)} :
    HasUnionProperty s q ℱ ↔
      ∀ e : Fin s → Finset α, (∀ i, e i ∈ ℱ) → #(univ.biUnion e) ≤ q := Iff.rfl

/-- The empty set family satisfies `HasUnionProperty s q` for all `s, q : ℕ`. -/
@[simp] theorem hasUnionProperty_empty (s q : ℕ) :
    HasUnionProperty s q (∅ : Finset (Finset α)) := by
  intro e he
  have hemp : univ.biUnion e = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx ↦
      let ⟨i, _, _⟩ := mem_biUnion.mp hx
      notMem_empty (e i) (he i)
  simp [hemp]

/-- Every finite set family satisfies `HasUnionProperty 0 q` for every `q : ℕ`. -/
@[simp] theorem hasUnionProperty_zero_left (q : ℕ) (ℱ : Finset (Finset α)) :
    HasUnionProperty 0 q ℱ := by
  intro e _
  simp

/-- Downward monotonicity of `HasUnionProperty` in the set family. -/
theorem HasUnionProperty.mono {s q : ℕ} {ℱ 𝒢 : Finset (Finset α)} (hℱ𝒢 : ℱ ⊆ 𝒢)
    (h𝒢 : HasUnionProperty s q 𝒢) : HasUnionProperty s q ℱ :=
  fun e he ↦ h𝒢 e fun i ↦ hℱ𝒢 (he i)

/-- Upward monotonicity of `HasUnionProperty` in the union-size bound `q`. -/
theorem HasUnionProperty.mono_right {s q₁ q₂ : ℕ} {ℱ : Finset (Finset α)} (hq : q₁ ≤ q₂)
    (hℱ : HasUnionProperty s q₁ ℱ) : HasUnionProperty s q₂ ℱ :=
  fun e he ↦ (hℱ e he).trans hq

/-- Unconditional subfamily characterization of `HasUnionProperty`: `HasUnionProperty s q ℱ` holds
if and only if every subfamily `M ⊆ ℱ` of cardinality at most `s` has union of size at most
`q`. -/
theorem hasUnionProperty_iff_forall_subset_card_le {s q : ℕ} {ℱ : Finset (Finset α)} :
    HasUnionProperty s q ℱ ↔ ∀ M ⊆ ℱ, #M ≤ s → #(M.biUnion id) ≤ q := by
  constructor
  · intro h M hM hcard
    by_cases hne : M.Nonempty
    · obtain ⟨A₀, hA₀⟩ := hne
      let eM : M ≃ Fin #M := Fintype.equivFinOfCardEq (Fintype.card_coe M)
      let e : Fin s → Finset α :=
        fun i ↦ if hi : i.val < #M then (eM.symm ⟨i.val, hi⟩).val else A₀
      have he : ∀ i, e i ∈ ℱ := fun i ↦ by
        dsimp only [e]
        split_ifs with hi
        · exact hM (eM.symm ⟨i.val, hi⟩).property
        · exact hM hA₀
      have hsub : M.biUnion id ⊆ univ.biUnion e := fun x hx ↦ by
        obtain ⟨A, hAM, hxA⟩ := mem_biUnion.mp hx
        let k : Fin #M := eM ⟨A, hAM⟩
        let i : Fin s := ⟨k.val, k.isLt.trans_le hcard⟩
        have hei : e i = A := by
          have hk : eM.symm k = ⟨A, hAM⟩ := eM.symm_apply_apply ⟨A, hAM⟩
          dsimp only [e, i]
          split_ifs with hi
          · exact congrArg Subtype.val hk
          · exact absurd k.isLt hi
        exact mem_biUnion.mpr ⟨i, mem_univ i, hei.symm ▸ hxA⟩
      exact (card_le_card hsub).trans (h e he)
    · rw [not_nonempty_iff_eq_empty.mp hne, biUnion_empty, card_empty]
      exact Nat.zero_le q
  · intro h e he
    have hM : univ.image e ⊆ ℱ := fun A hA ↦ by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hA
      exact he i
    have hcard : #(univ.image e) ≤ s := card_image_le.trans_eq (card_fin s)
    have hun : univ.biUnion e = (univ.image e).biUnion id := by
      ext x; simp
    rw [hun]
    exact h (univ.image e) hM hcard

/-- Any subfamily `M ⊆ ℱ` of cardinality at most `s` has union of cardinality at most `q` when
`ℱ` satisfies `HasUnionProperty s q`. -/
theorem HasUnionProperty.card_biUnion_le_of_subset {s q : ℕ} {ℱ M : Finset (Finset α)}
    (h : HasUnionProperty s q ℱ) (hM : M ⊆ ℱ) (hcard : #M ≤ s) : #(M.biUnion id) ≤ q :=
  hasUnionProperty_iff_forall_subset_card_le.mp h M hM hcard

/-- Antitonicity of `HasUnionProperty` in the tuple length `s`. -/
theorem HasUnionProperty.anti_left {s₁ s₂ q : ℕ} {ℱ : Finset (Finset α)} (hs : s₁ ≤ s₂)
    (h : HasUnionProperty s₂ q ℱ) : HasUnionProperty s₁ q ℱ :=
  hasUnionProperty_iff_forall_subset_card_le.mpr fun _M hM hcard ↦
    h.card_biUnion_le_of_subset hM (hcard.trans hs)

/-- Under `HasUnionProperty 2 q ℱ`, any two members `e₁, e₂ ∈ ℱ` satisfy `#(e₁ ∪ e₂) ≤ q`. -/
theorem HasUnionProperty.card_union_le_of_mem {q : ℕ} {ℱ : Finset (Finset α)}
    (h : HasUnionProperty 2 q ℱ) {e₁ e₂ : Finset α} (h₁ : e₁ ∈ ℱ) (h₂ : e₂ ∈ ℱ) :
    #(e₁ ∪ e₂) ≤ q := by
  let e : Fin 2 → Finset α := fun i ↦ if i = 0 then e₁ else e₂
  have he : ∀ i : Fin 2, e i ∈ ℱ := fun i ↦ by
    by_cases hi : i = 0 <;> simp [e, hi, h₁, h₂]
  have hun : univ.biUnion e = e₁ ∪ e₂ := by
    ext x; simp [e, Fin.exists_fin_two]
  rw [← hun]
  exact h e he

/-- Characterization of `HasUnionProperty 1 q ℱ`: every member of `ℱ` has size at most `q`. -/
theorem hasUnionProperty_one_iff {q : ℕ} {ℱ : Finset (Finset α)} :
    HasUnionProperty 1 q ℱ ↔ ∀ ⦃e⦄, e ∈ ℱ → #e ≤ q := by
  refine ⟨fun h e he ↦ ?_, fun h e he ↦ ?_⟩
  · have hun : univ.biUnion (fun _ : Fin 1 ↦ e) = e := by ext x; simp
    simpa [hun] using h (fun _ ↦ e) (fun _ ↦ he)
  · have hun : univ.biUnion e = e 0 := by ext x; simp
    rw [hun]; exact h (he 0)

/-- Pairwise union characterization of `HasUnionProperty 2 q ℱ`. -/
theorem hasUnionProperty_two_iff {q : ℕ} {ℱ : Finset (Finset α)} :
    HasUnionProperty 2 q ℱ ↔ ∀ ⦃e₁⦄, e₁ ∈ ℱ → ∀ ⦃e₂⦄, e₂ ∈ ℱ → #(e₁ ∪ e₂) ≤ q := by
  refine ⟨fun h _ h₁ _ h₂ ↦ h.card_union_le_of_mem h₁ h₂, fun h e he ↦ ?_⟩
  have hun : univ.biUnion e = e 0 ∪ e 1 := by ext x; simp [Fin.exists_fin_two]
  rw [hun]; exact h (he 0) (he 1)

/-- For a `k`-uniform family `ℱ` and `q ≤ 2 * k`, `HasUnionProperty 2 q ℱ` holds if and only if
`ℱ` is `(2 * k - q)`-intersecting. -/
theorem hasUnionProperty_two_iff_isTIntersecting {k q : ℕ} {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hq : q ≤ 2 * k) :
    HasUnionProperty 2 q ℱ ↔ (ℱ : Set (Finset α)).IsTIntersecting (2 * k - q) := by
  rw [hasUnionProperty_two_iff, Set.isTIntersecting_iff]
  refine forall₂_congr fun e₁ h₁ ↦ forall₂_congr fun e₂ h₂ ↦ ?_
  have hinc := card_union_add_card_inter e₁ e₂
  have h1 : #e₁ = k := hsz h₁
  have h2 : #e₂ = k := hsz h₂
  omega

/-- For a `k`-uniform family `ℱ` with `1 ≤ k`, `HasUnionProperty 2 (2 * k - 1) ℱ` holds if and
only if `ℱ` is intersecting. -/
theorem hasUnionProperty_two_iff_intersecting {k : ℕ} (hk : 1 ≤ k) {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) :
    HasUnionProperty 2 (2 * k - 1) ℱ ↔ (ℱ : Set (Finset α)).Intersecting := by
  rw [hasUnionProperty_two_iff_isTIntersecting hsz (by omega : 2 * k - 1 ≤ 2 * k),
    show 2 * k - (2 * k - 1) = 1 by omega, Set.isTIntersecting_one_iff]

/-- Elementary `(i, j)`-coordinate shifting preserves `HasUnionProperty s q` for arbitrary
coordinates `i, j : α`. -/
theorem HasUnionProperty.coordShift {i j : α} {s q : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : HasUnionProperty s q ℱ) : HasUnionProperty s q (coordShift i j ℱ) := by
  intro e he
  let f : Fin s → Finset α := fun t ↦ if e t ∈ ℱ then e t else insert j ((e t).erase i)
  have hf : ∀ t, f t ∈ ℱ := fun t ↦ by
    dsimp only [f]
    split_ifs with ht
    · exact ht
    · rcases mem_coordShift.mp (he t) with ⟨ht', _⟩ | ⟨_, _, _, hins⟩
      · exact (ht ht').elim
      · exact hins
  let U : Finset α := univ.biUnion e
  let V : Finset α := univ.biUnion f
  have hV : #V ≤ q := hℱ f hf
  have hUV : ∀ x, x ≠ i → x ≠ j → (x ∈ U ↔ x ∈ V) := fun x hxi hxj ↦ by
    simp only [U, V, mem_biUnion, mem_univ, true_and]
    refine exists_congr fun t ↦ ?_
    dsimp only [f]
    split_ifs with ht
    · rfl
    · simp [hxj, hxi]
  by_cases hmem : ∀ t, e t ∈ ℱ
  · have heq : U = V := by
      ext x; simp only [U, V, mem_biUnion, mem_univ, true_and]
      exact exists_congr fun t ↦ by simp [f, hmem t]
    change #U ≤ q
    exact heq ▸ hV
  · push Not at hmem
    obtain ⟨t₀, ht₀⟩ := hmem
    have hjV : j ∈ V := mem_biUnion.mpr ⟨t₀, mem_univ t₀, by simp [f, ht₀]⟩
    by_cases hjU : j ∈ U
    · by_cases hiV : i ∈ V
      · have hsub : U ⊆ V := fun x hx ↦ by
          by_cases hxi : x = i
          · exact hxi ▸ hiV
          · by_cases hxj : x = j
            · exact hxj ▸ hjV
            · exact (hUV x hxi hxj).mp hx
        exact (card_le_card hsub).trans hV
      · have hi_notMem : ∀ t, e t ∈ ℱ → i ∉ e t := fun t ht hi_et ↦
          hiV (mem_biUnion.mpr ⟨t, mem_univ t, by simpa [f, ht] using hi_et⟩)
        obtain ⟨t₁, _, hj₁⟩ := mem_biUnion.mp hjU
        have ht₁ : e t₁ ∈ ℱ := by
          by_contra hnot
          rcases mem_coordShift.mp (he t₁) with ⟨ht₁', _⟩ | ⟨_, _, hj_not, _⟩
          · exact hnot ht₁'
          · exact hj_not hj₁
        let g : Fin s → Finset α := fun t ↦
          if e t ∈ ℱ then (if j ∈ e t then insert i ((e t).erase j) else e t)
          else insert j ((e t).erase i)
        have hg : ∀ t, g t ∈ ℱ := fun t ↦ by
          dsimp only [g]
          split_ifs with ht hjt
          · rcases mem_coordShift.mp (he t) with ⟨_, himp⟩ | ⟨hnot, _⟩
            · exact himp (hi_notMem t ht) hjt
            · exact (hnot ht).elim
          · exact ht
          · rcases mem_coordShift.mp (he t) with ⟨ht', _⟩ | ⟨_, _, _, hins⟩
            · exact (ht ht').elim
            · exact hins
        let W : Finset α := univ.biUnion g
        have hW : #W ≤ q := hℱ g hg
        have hsub : U ⊆ W := fun x hx ↦ by
          obtain ⟨t, _, hxt⟩ := mem_biUnion.mp hx
          by_cases hxi : x = i
          · subst hxi
            exact mem_biUnion.mpr ⟨t₁, mem_univ t₁, by simp [g, ht₁, hj₁]⟩
          · by_cases hxj : x = j
            · subst hxj
              exact mem_biUnion.mpr ⟨t₀, mem_univ t₀, by simp [g, ht₀]⟩
            · refine mem_biUnion.mpr ⟨t, mem_univ t, ?_⟩
              dsimp only [g]
              split_ifs with ht hjt
              · exact mem_insert_of_mem (mem_erase.mpr ⟨hxj, hxt⟩)
              · exact hxt
              · exact mem_insert_of_mem (mem_erase.mpr ⟨hxi, hxt⟩)
        exact (card_le_card hsub).trans hW
    · have hsub : U ⊆ insert i (V.erase j) := fun x hx ↦ by
        have hxj : x ≠ j := fun h ↦ hjU (h ▸ hx)
        by_cases hxi : x = i
        · exact mem_insert.mpr (Or.inl hxi)
        · exact mem_insert_of_mem (mem_erase.mpr ⟨hxj, (hUV x hxi hxj).mp hx⟩)
      have hcard_ins : #(insert i (V.erase j)) ≤ #V := by
        calc #(insert i (V.erase j)) ≤ #(V.erase j) + 1 := card_insert_le _ _
          _ = #V := card_erase_add_one hjV
      exact ((card_le_card hsub).trans hcard_ins).trans hV

end UnionProperty

section UnionShifting

variable {α : Type*} [LinearOrder α]

/-- Over a finite linearly ordered type `α`, any family `ℱ` satisfying `HasUnionProperty s q`
can be transformed into a coordinatewise shifted family `ℱ'` preserving `HasUnionProperty s q`,
cardinality, and `k`-uniformity for every `k : ℕ`. -/
theorem exists_isCoordShifted_hasUnionProperty [Finite α] {s q : ℕ} (ℱ : Finset (Finset α))
    (hℱ : HasUnionProperty s q ℱ) :
    ∃ ℱ' : Finset (Finset α), IsCoordShifted ℱ' ∧ HasUnionProperty s q ℱ' ∧ #ℱ' = #ℱ ∧
      ∀ k, (ℱ : Set (Finset α)).Sized k → (ℱ' : Set (Finset α)).Sized k := by
  obtain ⟨ℱ', hreach, hlc, hU, hcard, _⟩ :=
    exists_isCoordShiftReachable_isLeftCompressed_of_invariant (P := HasUnionProperty s q) hℱ
      fun _ h𝒜 _ _ _ ↦ h𝒜.coordShift
  exact ⟨ℱ', isCoordShifted_iff_isLeftCompressed.mpr hlc, hU, hcard, fun _ hk ↦ hreach.sized hk⟩

end UnionShifting

/-! ### 2. Shadow preservation of shiftedness and minimum-element lifting -/

section ShadowShifted

variable {α : Type*} [LinearOrder α]

/-- The lower shadow `∂ ℱ` of a left-compressed family `ℱ` is left-compressed. -/
theorem IsLeftCompressed.shadow {ℱ : Finset (Finset α)} (hℱ : IsLeftCompressed ℱ) :
    IsLeftCompressed (∂ ℱ) := by
  rw [isLeftCompressed_iff_forall_mem_insert_erase]
  intro i j hij A hA hj hi
  obtain ⟨a, haA, haℱ⟩ := mem_shadow_iff_insert_mem.mp hA
  by_cases hai : a = i
  · subst a
    have hmem : (insert i A).erase j ∈ ∂ ℱ :=
      erase_mem_shadow haℱ (mem_insert_of_mem hj)
    have heq : (insert i A).erase j = insert i (A.erase j) := by
      ext x; simp only [mem_erase, mem_insert]
      exact ⟨fun ⟨hxj, hx⟩ ↦ hx.elim Or.inl fun hxA ↦ Or.inr ⟨hxj, hxA⟩,
        fun hx ↦ hx.elim (fun hxi ↦ ⟨hxi ▸ hij.ne, Or.inl hxi⟩)
          fun ⟨hxj, hxA⟩ ↦ ⟨hxj, Or.inr hxA⟩⟩
    rwa [← heq]
  · have haj : a ≠ j := fun h ↦ haA (h ▸ hj)
    have hsh : insert i ((insert a A).erase j) ∈ ℱ :=
      hℱ.insert_erase_mem hij haℱ (mem_insert_of_mem hj)
        fun hmem ↦ (mem_insert.mp hmem).elim (fun hia ↦ hai hia.symm) hi
    have heq : insert i ((insert a A).erase j) = insert a (insert i (A.erase j)) := by
      ext x; simp only [mem_insert, mem_erase]
      exact ⟨fun hx ↦ hx.elim (fun hxi ↦ Or.inr (Or.inl hxi))
          fun ⟨hxj, hx'⟩ ↦ hx'.elim Or.inl fun hxA ↦ Or.inr (Or.inr ⟨hxj, hxA⟩),
        fun hx ↦ hx.elim (fun hxa ↦ Or.inr ⟨hxa ▸ haj, Or.inl hxa⟩)
          fun hx' ↦ hx'.elim Or.inl fun ⟨hxj, hxA⟩ ↦ Or.inr ⟨hxj, Or.inr hxA⟩⟩
    rw [heq] at hsh
    exact mem_shadow_iff_insert_mem.mpr
      ⟨a, fun hmem ↦ (mem_insert.mp hmem).elim hai fun hmem' ↦ haA (mem_of_mem_erase hmem'), hsh⟩

/-- The lower shadow `∂ ℱ` of a coordinatewise shifted family `ℱ` is coordinatewise shifted. -/
theorem IsCoordShifted.shadow {ℱ : Finset (Finset α)} (hℱ : IsCoordShifted ℱ) :
    IsCoordShifted (∂ ℱ) :=
  isCoordShifted_iff_isLeftCompressed.mpr (isCoordShifted_iff_isLeftCompressed.mp hℱ).shadow

/-- If `ℱ` is left-compressed, `e ∈ ∂ ℱ`, and `x ∉ e` is a global minimum of `α`, then
`insert x e ∈ ℱ`. -/
theorem IsLeftCompressed.insert_mem_of_mem_shadow {ℱ : Finset (Finset α)}
    (hℱ : IsLeftCompressed ℱ) {e : Finset α} (he : e ∈ ∂ ℱ) {x : α} (hx : x ∉ e)
    (hmin : ∀ y, x ≤ y) : insert x e ∈ ℱ := by
  obtain ⟨y, hy, hyℱ⟩ := mem_shadow_iff_insert_mem.mp he
  rcases eq_or_lt_of_le (hmin y) with rfl | hxy
  · exact hyℱ
  · have hxins : x ∉ insert y e := fun h ↦
      (mem_insert.mp h).elim (fun hxy' ↦ hxy.ne hxy') hx
    have hsh := hℱ.insert_erase_mem hxy hyℱ (mem_insert_self y e) hxins
    rwa [erase_insert hy] at hsh

/-- If `ℱ` is coordinatewise shifted, `e ∈ ∂ ℱ`, and `x ∉ e` is a global minimum of `α`, then
`insert x e ∈ ℱ`. -/
theorem IsCoordShifted.insert_mem_of_mem_shadow {ℱ : Finset (Finset α)}
    (hℱ : IsCoordShifted ℱ) {e : Finset α} (he : e ∈ ∂ ℱ) {x : α} (hx : x ∉ e)
    (hmin : ∀ y, x ≤ y) : insert x e ∈ ℱ :=
  (isCoordShifted_iff_isLeftCompressed.mp hℱ).insert_mem_of_mem_shadow he hx hmin

end ShadowShifted

/-! ### 3. Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive and negative witnesses on `Fin 6` for `HasUnionProperty 2 5`
among `3`-uniform families: `{{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}}` is `3`-uniform and
satisfies `HasUnionProperty 2 5`, whereas `{{0, 1, 2}, {3, 4, 5}}` is `3`-uniform and fails
`HasUnionProperty 2 5`. -/
theorem exists_hasUnionProperty_and_not_fin_six :
    Nontrivial (Fin 6) ∧
      ∃ ℱ₁ ℱ₂ : Finset (Finset (Fin 6)),
        (ℱ₁ : Set (Finset (Fin 6))).Sized 3 ∧ HasUnionProperty 2 5 ℱ₁ ∧
        (ℱ₂ : Set (Finset (Fin 6))).Sized 3 ∧ ¬ HasUnionProperty 2 5 ℱ₂ := by
  let ℱ₁ : Finset (Finset (Fin 6)) := {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}}
  let ℱ₂ : Finset (Finset (Fin 6)) := {{0, 1, 2}, {3, 4, 5}}
  have hsz₁ : (ℱ₁ : Set (Finset (Fin 6))).Sized 3 := fun A hA ↦ by
    simp only [ℱ₁, mem_coe, mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl <;> decide
  have hsz₂ : (ℱ₂ : Set (Finset (Fin 6))).Sized 3 := fun A hA ↦ by
    simp only [ℱ₂, mem_coe, mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl <;> decide
  have hint₁ : (ℱ₁ : Set (Finset (Fin 6))).Intersecting := fun A hA B hB ↦ by
    simp only [ℱ₁, mem_coe, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;> decide
  have hU₁ : HasUnionProperty 2 5 ℱ₁ :=
    (hasUnionProperty_two_iff_intersecting (k := 3) (by omega) hsz₁).mpr hint₁
  have hU₂ : ¬ HasUnionProperty 2 5 ℱ₂ := fun h ↦ by
    have hle := h.card_union_le_of_mem (by decide : ({0, 1, 2} : Finset (Fin 6)) ∈ ℱ₂)
      (by decide : ({3, 4, 5} : Finset (Fin 6)) ∈ ℱ₂)
    have hcard : #(({0, 1, 2} : Finset (Fin 6)) ∪ {3, 4, 5}) = 6 := by decide
    omega
  exact ⟨inferInstance, ℱ₁, ℱ₂, hsz₁, hU₁, hsz₂, hU₂⟩

/-- Concrete `[Nontrivial]` witness on `Fin 3` for shadow preservation and minimum-element lifting
on left-compressed families: `{{0, 1}, {0, 2}}` is left-compressed, its shadow `∂ {{0, 1}, {0, 2}}`
is left-compressed, and lifting `{2} ∈ ∂ {{0, 1}, {0, 2}}` by `0` stays in `{{0, 1}, {0, 2}}`. -/
theorem exists_isLeftCompressed_shadow_fin_three :
    Nontrivial (Fin 3) ∧
      let ℱ : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}}
      IsLeftCompressed ℱ ∧ IsLeftCompressed (∂ ℱ) ∧
        ({2} : Finset (Fin 3)) ∈ ∂ ℱ ∧ insert (0 : Fin 3) {2} ∈ ℱ := by
  let ℱ : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}}
  have hlc : IsLeftCompressed ℱ := by
    rw [isLeftCompressed_iff_forall_mem_insert_erase]
    decide
  have hshad : ({2} : Finset (Fin 3)) ∈ ∂ ℱ :=
    mem_shadow_iff_insert_mem.mpr ⟨0, by decide, by decide⟩
  exact ⟨inferInstance, hlc, hlc.shadow, hshad,
    hlc.insert_mem_of_mem_shadow hshad (by decide) Fin.zero_le⟩

end Witnesses

end Finset
