module

public import PaperLib.Combinatorics.Enumerative.EulerMahonian.ADenert
public import PaperLib.Combinatorics.Enumerative.EulerMahonian.ActiveInsertion
public import Mathlib.GroupTheory.Perm.List

/-!
# Generalized Liu Insertion Bijection on Permutations

This module constructs the generalized Liu space labeling and insertion bijection on
`Equiv.Perm (Fin n)` ($0$-indexed) for arbitrary gap and level parameters $1 \le g, \ell$ with
$\max(g, \ell) \le n + 1$, together with the grande-fixed position characterization of the
insertion slot, under standard Lean axioms.

## Main declarations

* `Equiv.Perm.card_gGapLevelExcl_le`: upper bound `(π.gGapLevelExcl g ℓ).card ≤ n - g`.
* `Equiv.Perm.gapLevelLiuRemSpaces`, `Equiv.Perm.gapLevelLiuRemSpaces_def`,
  `Equiv.Perm.mem_gapLevelLiuRemSpaces_iff`: Liu-remaining insertion spaces.
* `Equiv.Perm.gapLevelLiuLabelFun`, `Equiv.Perm.gapLevelLiuLabel`,
  `Equiv.Perm.gapLevelLiuLabel_apply_ge`, `Equiv.Perm.gapLevelLiuLabel_apply_last`,
  `Equiv.Perm.gapLevelLiuLabel_apply_excl`, `Equiv.Perm.gapLevelLiuLabel_apply_rem`,
  `Equiv.Perm.gapLevelLiuLabel_symm_zero`, `Equiv.Perm.gapLevelLiuLabel_symm_lt_g`,
  `Equiv.Perm.gapLevelLiuLabel_symm_ge_g_lt_add`, `Equiv.Perm.gapLevelLiuLabel_symm_ge_add`:
  generalized Liu space labeling permutation `Fin (n + 1) ≃ Fin (n + 1)` and its inverse.
* `Equiv.Perm.gapLevelLiuTail`, `Equiv.Perm.gapLevelLiuTail_def`,
  `Equiv.Perm.mem_gapLevelLiuTail_iff`, `Equiv.Perm.sortedLT_gapLevelLiuTail`,
  `Equiv.Perm.gapLevelLiuTail_eq_nil_of_ge`, `Equiv.Perm.head_gapLevelLiuTail_eq`,
  `Equiv.Perm.head_le_of_mem_gapLevelLiuTail`, `Equiv.Perm.gapLevelLiuCycleList`,
  `Equiv.Perm.gapLevelLiuCycleList_def`, `Equiv.Perm.mem_gapLevelLiuCycleList_iff`,
  `Equiv.Perm.sortedLT_gapLevelLiuCycleList`, `Equiv.Perm.formPerm_gapLevelLiuCycleList_last`,
  `Equiv.Perm.formPerm_gapLevelLiuCycleList_notMem`,
  `Equiv.Perm.formPerm_gapLevelLiuCycleList_tail_getElem`,
  `Equiv.Perm.formPerm_gapLevelLiuCycleList_mem_gt`,
  `Equiv.Perm.formPerm_gapLevelLiuCycleList_pred_of_mem`,
  `Equiv.Perm.formPerm_gapLevelLiuCycleList_strictMonoOn`: sorted Liu tail and cyclic value shift.
* `Equiv.Perm.IsGapLevelGrandeFixedAt`, `Equiv.Perm.isGapLevelGrandeFixedAt_iff`:
  $g$-gap $\ell$-level grande-fixed places of a permutation.
* `Equiv.Perm.gapLevelLiuInsertAt`, `Equiv.Perm.gapLevelLiuInsertAt_def`,
  `Equiv.Perm.gapLevelLiuInsertAt_apply_same`, `Equiv.Perm.gapLevelLiuInsertAt_apply_succAbove`,
  `Equiv.Perm.mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_succAbove_iff`,
  `Equiv.Perm.mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_self_iff`,
  `Equiv.Perm.gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_eq`,
  `Equiv.Perm.isGapLevelGrandeFixedAt_gapLevelLiuInsertAt_self`,
  `Equiv.Perm.not_isGapLevelGrandeFixedAt_gapLevelLiuInsertAt_of_lt`:
  slot-indexed Liu insertion and its excedance and grande-fixed properties.
* `Equiv.Perm.gapLevelLiuInsert`, `Equiv.Perm.gapLevelLiuInsert_apply`,
  `Equiv.Perm.gapLevelLiuInsert_zero`, `Equiv.Perm.gapLevelLiuInsert_eq_formPerm`:
  generalized Liu insertion bijection `Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1))`.
* `Equiv.Perm.gapLevelLiuInsert_witness_fin3`: concrete non-vacuity witness on `Fin 3` -> `Fin 4`.

## References

* Kaimei Huang, Sherry H. F. Yan, *Further results on $r$-Euler-Mahonian statistics*,
  arXiv:2501.12083 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Equiv.Perm

/-! ### Private Finset-filter ordering helpers -/

private lemma card_filter_lt_add_one_add_card_filter_gt {α : Type*} [LinearOrder α]
    (T : Finset α) {x : α} (hx : x ∈ T) :
    (T.filter fun y ↦ y < x).card + 1 + (T.filter fun y ↦ x < y).card = T.card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (p := fun y ↦ y < x)
  rw [show (T.filter fun y ↦ ¬ (y < x)) = insert x (T.filter fun y ↦ x < y) from by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hy, hnot⟩ ↦ (eq_or_lt_of_le (not_lt.mp hnot)).elim (Or.inl ∘ Eq.symm)
        (fun h ↦ Or.inr ⟨hy, h⟩),
      by rintro (rfl | ⟨hy, h⟩) <;> [exact ⟨hx, lt_irrefl _⟩; exact ⟨hy, lt_asymm h⟩]⟩,
    Finset.card_insert_of_notMem (by simp)] at hsplit
  omega

private lemma card_filter_lt_injOn {α : Type*} [LinearOrder α] (T : Finset α)
    {x y : α} (hx : x ∈ T) (hy : y ∈ T)
    (h : (T.filter fun z ↦ z < x).card = (T.filter fun z ↦ z < y).card) : x = y := by
  have hlt : ∀ {a b : α}, a ∈ T → a < b →
      (T.filter fun z ↦ z < a).card < (T.filter fun z ↦ z < b).card := fun {a b} ha hab ↦
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
          lt_trans (Finset.mem_filter.mp hz).2 hab⟩,
        fun heq ↦ by
          have ha' : a ∈ T.filter fun z ↦ z < b := Finset.mem_filter.mpr ⟨ha, hab⟩
          rw [← heq] at ha'
          exact lt_irrefl a (Finset.mem_filter.mp ha').2⟩)
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact absurd h (hlt hx hxy).ne
  · rfl
  · exact absurd h.symm (hlt hy hyx).ne

/-! ### Generalized Liu labeling `gapLevelLiuLabel` -/

section LiuLabel

/-- Upper bound `(π.gGapLevelExcl g ℓ).card ≤ n - g`. -/
theorem card_gGapLevelExcl_le {n g ℓ : ℕ} (π : Perm (Fin n)) :
    (π.gGapLevelExcl g ℓ).card ≤ n - g := by
  by_cases hgn : g < n
  · exact (Finset.card_le_card (s := π.gGapLevelExcl g ℓ) (t := Finset.Ici ⟨g, hgn⟩) fun v hv ↦
      Finset.mem_Ici.mpr (Fin.le_def.mpr
        (by have := (mem_gGapLevelExcl_iff_symm π g ℓ v).mp hv; dsimp; omega))).trans
      (by rw [Fin.card_Ici])
  · have he : π.gGapLevelExcl g ℓ = ∅ := Finset.eq_empty_of_forall_notMem fun v hv ↦ by
      have := (mem_gGapLevelExcl_iff_symm π g ℓ v).mp hv; have := v.isLt; omega
    simp [he]

/-- The finite set of Liu-remaining spaces `q : Fin (n + 1)` with `q.val < n + 1 - g` not of the
form `v.val + 1 - g` for any `v ∈ π.gGapLevelExcl g ℓ`. -/
def gapLevelLiuRemSpaces {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun q : Fin (n + 1) ↦
    q.val < n + 1 - g ∧ ∀ v ∈ π.gGapLevelExcl g ℓ, v.val + 1 - g ≠ q.val

/-- Definitional expansion of `gapLevelLiuRemSpaces`. -/
lemma gapLevelLiuRemSpaces_def {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) :
    π.gapLevelLiuRemSpaces g ℓ =
      Finset.univ.filter fun q : Fin (n + 1) ↦
        q.val < n + 1 - g ∧ ∀ v ∈ π.gGapLevelExcl g ℓ, v.val + 1 - g ≠ q.val := by rfl

/-- Membership characterization of `gapLevelLiuRemSpaces`. -/
@[grind =]
theorem mem_gapLevelLiuRemSpaces_iff {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (q : Fin (n + 1)) :
    q ∈ π.gapLevelLiuRemSpaces g ℓ ↔
      q.val < n + 1 - g ∧ ∀ v ∈ π.gGapLevelExcl g ℓ, v.val + 1 - g ≠ q.val := by
  rw [gapLevelLiuRemSpaces_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ q, h⟩⟩

private lemma not_mem_gGapLevelExcl_iff_forall_ne {n g ℓ : ℕ} (π : Perm (Fin n)) (hg : 1 ≤ g)
    (hg_le : g ≤ n + 1) {p : Fin (n + 1)} (hp : p.val < n + 1 - g) :
    (⟨p.val + g - 1, by omega⟩ : Fin n) ∉ π.gGapLevelExcl g ℓ ↔
      ∀ v ∈ π.gGapLevelExcl g ℓ, v.val + 1 - g ≠ p.val := by
  refine ⟨fun hn v hv heq ↦ ?_, fun ha hm ↦ ?_⟩
  · have := (mem_gGapLevelExcl_iff_symm π g ℓ v).mp hv
    have hveq : (⟨p.val + g - 1, by omega⟩ : Fin n) = v := Fin.ext (by dsimp; omega)
    exact hn (hveq ▸ hv)
  · have := (mem_gGapLevelExcl_iff_symm π g ℓ _).mp hm
    exact ha ⟨p.val + g - 1, by omega⟩ hm (by dsimp; omega)

private lemma card_Iio_split_excl {n g ℓ : ℕ} (π : Perm (Fin n)) (b : Fin (n + 1)) :
    (Finset.univ.filter fun q : Fin (n + 1) ↦
        q < b ∧ ∀ v ∈ π.gGapLevelExcl g ℓ, v.val + 1 - g ≠ q.val).card +
      ((π.gGapLevelExcl g ℓ).filter fun v : Fin n ↦ v.val + 1 - g < b.val).card = b.val := by
  have hIio := Finset.card_filter_add_card_filter_not (s := Finset.Iio b)
    (p := fun q : Fin (n + 1) ↦ ∀ v ∈ π.gGapLevelExcl g ℓ, v.val + 1 - g ≠ q.val)
  rw [Fin.card_Iio, show (Finset.Iio b).filter (fun q ↦
      ∀ v ∈ π.gGapLevelExcl g ℓ, v.val + 1 - g ≠ q.val) = Finset.univ.filter (fun q : Fin (n + 1) ↦
        q < b ∧ ∀ v ∈ π.gGapLevelExcl g ℓ, v.val + 1 - g ≠ q.val) from
      by ext q; simp [Finset.mem_Iio],
    show ((Finset.Iio b).filter fun q ↦ ¬ ∀ v ∈ π.gGapLevelExcl g ℓ, v.val + 1 - g ≠ q.val).card =
      ((π.gGapLevelExcl g ℓ).filter fun v : Fin n ↦ v.val + 1 - g < b.val).card from by
      symm; exact Finset.card_bij (fun v hv ↦ ⟨v.val + 1 - g, by
          have := (Finset.mem_filter.mp hv).2; omega⟩)
        (fun v hv ↦ by
          obtain ⟨hvE, hvb⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hvb, fun h ↦ h v hvE rfl⟩)
        (fun v₁ hv₁ v₂ hv₂ h ↦ by
          have := (mem_gGapLevelExcl_iff_symm π g ℓ v₁).mp (Finset.mem_filter.mp hv₁).1
          have := (mem_gGapLevelExcl_iff_symm π g ℓ v₂).mp (Finset.mem_filter.mp hv₂).1
          have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
        (fun q hq ↦ by
          obtain ⟨hqb, hnot⟩ := Finset.mem_filter.mp hq; push Not at hnot
          obtain ⟨v, hvE, hveq⟩ := hnot; have := (mem_gGapLevelExcl_iff_symm π g ℓ v).mp hvE
          exact ⟨v, Finset.mem_filter.mpr ⟨hvE, hveq.symm ▸ Fin.lt_def.mp (Finset.mem_Iio.mp hqb)⟩,
            Fin.ext (by dsimp; omega)⟩)] at hIio
  exact hIio

private lemma card_gapLevelLiuRemSpaces {n g ℓ : ℕ} (π : Perm (Fin n)) (hg : 1 ≤ g)
    (hg_le : g ≤ n + 1) :
    g + (π.gGapLevelExcl g ℓ).card + (π.gapLevelLiuRemSpaces g ℓ).card = n + 1 := by
  have h := card_Iio_split_excl (g := g) (ℓ := ℓ) π ⟨n + 1 - g, by omega⟩
  rw [show (Finset.univ.filter fun q : Fin (n + 1) ↦
        q < ⟨n + 1 - g, by omega⟩ ∧ ∀ v ∈ π.gGapLevelExcl g ℓ, v.val + 1 - g ≠ q.val) =
      π.gapLevelLiuRemSpaces g ℓ from by
        ext q; rw [mem_gapLevelLiuRemSpaces_iff, Finset.mem_filter]
        simp [Fin.lt_def],
    show ((π.gGapLevelExcl g ℓ).filter fun v : Fin n ↦ v.val + 1 - g < n + 1 - g) =
      π.gGapLevelExcl g ℓ from Finset.filter_true_of_mem fun v hv ↦ by
      have := (mem_gGapLevelExcl_iff_symm π g ℓ v).mp hv; have := v.isLt; omega] at h
  dsimp only at h; omega

/-- Underlying function of `gapLevelLiuLabel`. -/
def gapLevelLiuLabelFun {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (hg : 1 ≤ g)
    (hn : max g ℓ ≤ n + 1) (p : Fin (n + 1)) : Fin (n + 1) :=
  if hp : n + 1 - g ≤ p.val then ⟨n - p.val, by omega⟩
  else if hv : (⟨p.val + g - 1, by omega⟩ : Fin n) ∈ π.gGapLevelExcl g ℓ then
    ⟨g + ((π.gGapLevelExcl g ℓ).filter fun w ↦ ⟨p.val + g - 1, by omega⟩ < w).card, by
      have := card_gGapLevelExcl_le (ℓ := ℓ) (g := g) π
      have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ) hv; omega⟩
  else
    ⟨g + (π.gGapLevelExcl g ℓ).card + ((π.gapLevelLiuRemSpaces g ℓ).filter fun q ↦ q < p).card, by
      have hg_le : g ≤ n + 1 := le_trans (le_max_left g ℓ) hn
      have := card_gapLevelLiuRemSpaces (ℓ := ℓ) π hg hg_le
      have := card_filter_lt_add_one_add_card_filter_gt (π.gapLevelLiuRemSpaces g ℓ)
        ((mem_gapLevelLiuRemSpaces_iff π g ℓ p).mpr ⟨Nat.lt_of_not_ge hp,
          (not_mem_gGapLevelExcl_iff_forall_ne π hg hg_le (Nat.lt_of_not_ge hp)).mp hv⟩)
      omega⟩

/-- Generalized Liu space labeling `Fin (n + 1) ≃ Fin (n + 1)` for `1 ≤ g`, `1 ≤ ℓ`,
and `max g ℓ ≤ n + 1`. -/
noncomputable def gapLevelLiuLabel {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (hg : 1 ≤ g) (_hℓ : 1 ≤ ℓ)
    (hn : max g ℓ ≤ n + 1) : Perm (Fin (n + 1)) :=
  Equiv.ofBijective (gapLevelLiuLabelFun π g ℓ hg hn) <| by
    have hg_le : g ≤ n + 1 := le_trans (le_max_left g ℓ) hn
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨fun p₁ p₂ h ↦ ?_, rfl⟩
    have hv_eq := congrArg Fin.val h
    simp only [gapLevelLiuLabelFun] at hv_eq
    by_cases hp₁ : n + 1 - g ≤ p₁.val <;> by_cases hp₂ : n + 1 - g ≤ p₂.val
    · simp only [hp₁, ↓reduceDIte, hp₂] at hv_eq; exact Fin.ext (by omega)
    · simp only [hp₁, ↓reduceDIte, hp₂] at hv_eq
      split_ifs at hv_eq <;> dsimp at hv_eq <;> omega
    · simp only [hp₁, ↓reduceDIte, hp₂] at hv_eq
      split_ifs at hv_eq <;> dsimp at hv_eq <;> omega
    · simp only [hp₁, ↓reduceDIte, hp₂] at hv_eq
      by_cases hv₁ : (⟨p₁.val + g - 1, by omega⟩ : Fin n) ∈ π.gGapLevelExcl g ℓ <;>
        by_cases hv₂ : (⟨p₂.val + g - 1, by omega⟩ : Fin n) ∈ π.gGapLevelExcl g ℓ
      · simp only [hv₁, ↓reduceDIte, hv₂] at hv_eq
        have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ) hv₁
        have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ) hv₂
        have hv := congrArg Fin.val (card_filter_lt_injOn (π.gGapLevelExcl g ℓ) hv₁ hv₂ (by omega))
        dsimp at hv; exact Fin.ext (by omega)
      · simp only [hv₁, ↓reduceDIte, hv₂] at hv_eq
        have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ) hv₁; omega
      · simp only [hv₁, ↓reduceDIte, hv₂] at hv_eq
        have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ) hv₂; omega
      · simp only [hv₁, ↓reduceDIte, hv₂] at hv_eq
        exact card_filter_lt_injOn (π.gapLevelLiuRemSpaces g ℓ)
          ((mem_gapLevelLiuRemSpaces_iff π g ℓ p₁).mpr ⟨Nat.lt_of_not_ge hp₁,
            (not_mem_gGapLevelExcl_iff_forall_ne π hg hg_le (Nat.lt_of_not_ge hp₁)).mp hv₁⟩)
          ((mem_gapLevelLiuRemSpaces_iff π g ℓ p₂).mpr ⟨Nat.lt_of_not_ge hp₂,
            (not_mem_gGapLevelExcl_iff_forall_ne π hg hg_le (Nat.lt_of_not_ge hp₂)).mp hv₂⟩)
          (by omega)

/-- Evaluation of `gapLevelLiuLabel` on the rightmost `g` spaces `n + 1 - g ≤ p.val`. -/
theorem gapLevelLiuLabel_apply_ge {n g ℓ : ℕ} (π : Perm (Fin n)) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : max g ℓ ≤ n + 1) {p : Fin (n + 1)} (hp : n + 1 - g ≤ p.val) :
    (π.gapLevelLiuLabel g ℓ hg hℓ hn p).val = n - p.val := by
  change (gapLevelLiuLabelFun π g ℓ hg hn p).val = n - p.val
  rw [gapLevelLiuLabelFun, dite_eq_left hp]

/-- Evaluation of `gapLevelLiuLabel` at the rightmost space `Fin.last n`. -/
@[simp, grind =]
theorem gapLevelLiuLabel_apply_last {n g ℓ : ℕ} (π : Perm (Fin n)) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : max g ℓ ≤ n + 1) : π.gapLevelLiuLabel g ℓ hg hℓ hn (Fin.last n) = 0 := by
  ext1; rw [gapLevelLiuLabel_apply_ge π hg hℓ hn (by simp; omega)]; simp

/-- Evaluation of `gapLevelLiuLabel` at an excedance space `⟨v.val + 1 - g, _⟩`. -/
theorem gapLevelLiuLabel_apply_excl {n g ℓ : ℕ} (π : Perm (Fin n)) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : max g ℓ ≤ n + 1) {v : Fin n} (hv : v ∈ π.gGapLevelExcl g ℓ)
    (hbound : v.val + 1 - g < n + 1 := by omega) :
    (π.gapLevelLiuLabel g ℓ hg hℓ hn ⟨v.val + 1 - g, hbound⟩).val =
      g + ((π.gGapLevelExcl g ℓ).filter fun w ↦ v < w).card := by
  have := (mem_gGapLevelExcl_iff_symm π g ℓ v).mp hv; have := v.isLt
  have hg_le : g ≤ n + 1 := le_trans (le_max_left g ℓ) hn
  have hveq : (⟨v.val + 1 - g + g - 1, by omega⟩ : Fin n) = v := Fin.ext (by dsimp; omega)
  change (gapLevelLiuLabelFun π g ℓ hg hn ⟨v.val + 1 - g, hbound⟩).val = _
  rw [gapLevelLiuLabelFun, dite_eq_right (by dsimp; omega),
    dite_eq_left (by simpa only [hveq] using hv)]
  simp [hveq]

/-- Evaluation of `gapLevelLiuLabel` at a remaining space `p`. -/
theorem gapLevelLiuLabel_apply_rem {n g ℓ : ℕ} (π : Perm (Fin n)) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : max g ℓ ≤ n + 1) {p : Fin (n + 1)} (hp : p.val < n + 1 - g)
    (hrem : ∀ v ∈ π.gGapLevelExcl g ℓ, v.val + 1 - g ≠ p.val) :
    (π.gapLevelLiuLabel g ℓ hg hℓ hn p).val =
      g + (π.gGapLevelExcl g ℓ).card +
        (Finset.univ.filter fun q : Fin (n + 1) ↦
          q < p ∧ ∀ v ∈ π.gGapLevelExcl g ℓ, v.val + 1 - g ≠ q.val).card := by
  have hv := (not_mem_gGapLevelExcl_iff_forall_ne π hg (le_trans (le_max_left g ℓ) hn) hp).mpr hrem
  change (gapLevelLiuLabelFun π g ℓ hg hn p).val = _
  rw [gapLevelLiuLabelFun, dite_eq_right (Nat.not_le_of_gt hp), dite_eq_right hv]
  dsimp only; congr 2; ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_gapLevelLiuRemSpaces_iff]
  exact ⟨fun ⟨⟨_, hq⟩, hqp⟩ ↦ ⟨hqp, hq⟩, fun ⟨hqp, hq⟩ ↦ ⟨⟨lt_trans hqp hp, hq⟩, hqp⟩⟩

/-- Inverse of `gapLevelLiuLabel` at `0` is `Fin.last n`. -/
@[simp, grind =]
theorem gapLevelLiuLabel_symm_zero {n g ℓ : ℕ} (π : Perm (Fin n)) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : max g ℓ ≤ n + 1) : (π.gapLevelLiuLabel g ℓ hg hℓ hn).symm 0 = Fin.last n :=
  (π.gapLevelLiuLabel g ℓ hg hℓ hn).injective (by simp)

/-- Inverse of `gapLevelLiuLabel` at a label `c` with `c.val < g` equals `n - c.val`. -/
theorem gapLevelLiuLabel_symm_lt_g {n g ℓ : ℕ} (π : Perm (Fin n)) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : max g ℓ ≤ n + 1) {c : Fin (n + 1)} (hc : c.val < g) :
    ((π.gapLevelLiuLabel g ℓ hg hℓ hn).symm c).val = n - c.val := by
  have hg_le : g ≤ n + 1 := le_trans (le_max_left g ℓ) hn
  have hfw : π.gapLevelLiuLabel g ℓ hg hℓ hn ⟨n - c.val, by omega⟩ = c :=
    Fin.ext (by rw [gapLevelLiuLabel_apply_ge π hg hℓ hn (by dsimp; omega)]; dsimp; omega)
  conv_lhs => rw [← hfw, Equiv.symm_apply_apply]

/-- Inverse of `gapLevelLiuLabel` at `c` with `g ≤ c.val < g + (π.gGapLevelExcl g ℓ).card`. -/
theorem gapLevelLiuLabel_symm_ge_g_lt_add {n g ℓ : ℕ} (π : Perm (Fin n)) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : max g ℓ ≤ n + 1) {c : Fin (n + 1)} (hc1 : g ≤ c.val)
    (hc2 : c.val < g + (π.gGapLevelExcl g ℓ).card) :
    ∃ v ∈ π.gGapLevelExcl g ℓ,
      ((π.gapLevelLiuLabel g ℓ hg hℓ hn).symm c).val = v.val + 1 - g ∧
        ((π.gGapLevelExcl g ℓ).filter fun w ↦ v < w).card = c.val - g := by
  have hg_le : g ≤ n + 1 := le_trans (le_max_left g ℓ) hn
  set x := (π.gapLevelLiuLabel g ℓ hg hℓ hn).symm c
  have hxc : (π.gapLevelLiuLabel g ℓ hg hℓ hn x).val = c.val := by simp [x]
  by_cases hge : n + 1 - g ≤ x.val
  · rw [gapLevelLiuLabel_apply_ge π hg hℓ hn hge] at hxc; omega
  · have hplt : x.val < n + 1 - g := Nat.lt_of_not_ge hge
    by_cases hv : (⟨x.val + g - 1, by omega⟩ : Fin n) ∈ π.gGapLevelExcl g ℓ
    · rw [show x = ⟨(⟨x.val + g - 1, by omega⟩ : Fin n).val + 1 - g, by dsimp; omega⟩ from
        Fin.ext (by dsimp; omega), gapLevelLiuLabel_apply_excl π hg hℓ hn hv] at hxc
      exact ⟨⟨x.val + g - 1, by omega⟩, hv, by dsimp; omega, by omega⟩
    · rw [gapLevelLiuLabel_apply_rem π hg hℓ hn hplt
        ((not_mem_gGapLevelExcl_iff_forall_ne π hg hg_le hplt).mp hv)] at hxc; omega

/-- Inverse of `gapLevelLiuLabel` at `c` with `g + (π.gGapLevelExcl g ℓ).card ≤ c.val` lies in the
remaining spaces. -/
theorem gapLevelLiuLabel_symm_ge_add {n g ℓ : ℕ} (π : Perm (Fin n)) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : max g ℓ ≤ n + 1) {c : Fin (n + 1)} (hc : g + (π.gGapLevelExcl g ℓ).card ≤ c.val) :
    let x := (π.gapLevelLiuLabel g ℓ hg hℓ hn).symm c
    x.val < n + 1 - g ∧ (∀ v ∈ π.gGapLevelExcl g ℓ, v.val + 1 - g ≠ x.val) ∧
      (Finset.univ.filter fun q : Fin (n + 1) ↦
        q < x ∧ ∀ v ∈ π.gGapLevelExcl g ℓ, v.val + 1 - g ≠ q.val).card =
          c.val - (g + (π.gGapLevelExcl g ℓ).card) := by
  dsimp only; have hg_le : g ≤ n + 1 := le_trans (le_max_left g ℓ) hn
  set x := (π.gapLevelLiuLabel g ℓ hg hℓ hn).symm c
  have hxc : (π.gapLevelLiuLabel g ℓ hg hℓ hn x).val = c.val := by simp [x]
  by_cases hge : n + 1 - g ≤ x.val
  · rw [gapLevelLiuLabel_apply_ge π hg hℓ hn hge] at hxc; omega
  · have hplt : x.val < n + 1 - g := Nat.lt_of_not_ge hge
    by_cases hv : (⟨x.val + g - 1, by omega⟩ : Fin n) ∈ π.gGapLevelExcl g ℓ
    · have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ) hv
      rw [show x = ⟨(⟨x.val + g - 1, by omega⟩ : Fin n).val + 1 - g, by dsimp; omega⟩ from
        Fin.ext (by dsimp; omega), gapLevelLiuLabel_apply_excl π hg hℓ hn hv] at hxc; omega
    · have hforall := (not_mem_gGapLevelExcl_iff_forall_ne π hg hg_le hplt).mp hv
      rw [gapLevelLiuLabel_apply_rem π hg hℓ hn hplt hforall] at hxc
      exact ⟨hplt, hforall, by omega⟩

end LiuLabel

/-! ### Generalized Liu cycle list and insertion `gapLevelLiuInsert` -/

section LiuInsert

/-- Sorted list of `g`-gap `ℓ`-level excedance letters `v` of `π` with `x.val ≤ v.val + 1 - g`. -/
def gapLevelLiuTail {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (x : Fin (n + 1)) : List (Fin n) :=
  ((π.gGapLevelExcl g ℓ).filter fun v : Fin n ↦ x.val ≤ v.val + 1 - g).sort (· ≤ ·)

/-- Definitional expansion of `gapLevelLiuTail`. -/
lemma gapLevelLiuTail_def {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (x : Fin (n + 1)) :
    π.gapLevelLiuTail g ℓ x =
      ((π.gGapLevelExcl g ℓ).filter fun v : Fin n ↦ x.val ≤ v.val + 1 - g).sort (· ≤ ·) := by
  rfl

/-- Membership characterization of `gapLevelLiuTail`. -/
@[grind =]
theorem mem_gapLevelLiuTail_iff {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (x : Fin (n + 1))
    (v : Fin n) :
    v ∈ π.gapLevelLiuTail g ℓ x ↔ v ∈ π.gGapLevelExcl g ℓ ∧ x.val ≤ v.val + 1 - g := by
  rw [gapLevelLiuTail_def, Finset.mem_sort, Finset.mem_filter]

/-- The list `π.gapLevelLiuTail g ℓ x` is strictly increasing. -/
theorem sortedLT_gapLevelLiuTail {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (x : Fin (n + 1)) :
    (π.gapLevelLiuTail g ℓ x).SortedLT :=
  Finset.sortedLT_sort _

/-- When `n + 1 - g ≤ x.val`, `π.gapLevelLiuTail g ℓ x` is empty. -/
theorem gapLevelLiuTail_eq_nil_of_ge {n g ℓ : ℕ} (π : Perm (Fin n))
    {x : Fin (n + 1)} (hx : n + 1 - g ≤ x.val) : π.gapLevelLiuTail g ℓ x = [] := by
  rw [gapLevelLiuTail_def, Finset.filter_eq_empty_iff.mpr fun v hv ↦ by
    have := (mem_gGapLevelExcl_iff_symm π g ℓ v).mp hv; have := v.isLt; omega, Finset.sort_empty]

/-- If `v ∈ π.gGapLevelExcl g ℓ` and `x.val = v.val + 1 - g`, then `π.gapLevelLiuTail g ℓ x` is
nonempty with head `v`. -/
theorem head_gapLevelLiuTail_eq {n g ℓ : ℕ} (π : Perm (Fin n)) {v : Fin n}
    (hv : v ∈ π.gGapLevelExcl g ℓ) {x : Fin (n + 1)} (hx : x.val = v.val + 1 - g) :
    ∃ hne : π.gapLevelLiuTail g ℓ x ≠ [], (π.gapLevelLiuTail g ℓ x).head hne = v := by
  have hv_symm := (mem_gGapLevelExcl_iff_symm π g ℓ v).mp hv
  have hvt : v ∈ π.gapLevelLiuTail g ℓ x := (mem_gapLevelLiuTail_iff π g ℓ x v).mpr ⟨hv, by omega⟩
  have hne : π.gapLevelLiuTail g ℓ x ≠ [] := List.ne_nil_of_mem hvt
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · obtain ⟨i, _, hiv⟩ := List.getElem_of_mem hvt; rw [List.head_eq_getElem_zero hne]
    exact ((π.sortedLT_gapLevelLiuTail g ℓ x).strictMono_get.monotone
      (Fin.le_def.mpr (Nat.zero_le i))).trans_eq hiv
  · have hm := (mem_gapLevelLiuTail_iff π g ℓ x _).mp (List.head_mem hne)
    have := (mem_gGapLevelExcl_iff_symm π g ℓ _).mp hm.1
    change v.val ≤ ((π.gapLevelLiuTail g ℓ x).head hne).val; omega

/-- Every member `v` of `π.gapLevelLiuTail g ℓ x` is at least the head of the tail (cast into
`Fin (n + 1)`). -/
theorem head_le_of_mem_gapLevelLiuTail {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (x : Fin (n + 1))
    {v : Fin n} (hv : v ∈ π.gapLevelLiuTail g ℓ x) :
    ((π.gapLevelLiuTail g ℓ x).head (List.ne_nil_of_mem hv)).castSucc ≤ v.castSucc := by
  obtain ⟨k, _, rfl⟩ := List.getElem_of_mem hv
  rw [Fin.castSucc_le_castSucc_iff, List.head_eq_getElem_zero (List.ne_nil_of_mem hv)]
  exact (π.sortedLT_gapLevelLiuTail g ℓ x).strictMono_get.monotone (Fin.le_def.mpr (Nat.zero_le k))

/-- The cyclic value-shift list `tail.map Fin.castSucc ++ [Fin.last n]`. -/
def gapLevelLiuCycleList {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (x : Fin (n + 1)) :
    List (Fin (n + 1)) :=
  (π.gapLevelLiuTail g ℓ x).map Fin.castSucc ++ [Fin.last n]

/-- Definitional expansion of `gapLevelLiuCycleList`. -/
lemma gapLevelLiuCycleList_def {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (x : Fin (n + 1)) :
    π.gapLevelLiuCycleList g ℓ x =
      (π.gapLevelLiuTail g ℓ x).map Fin.castSucc ++ [Fin.last n] := by rfl

/-- The list `π.gapLevelLiuCycleList g ℓ x` is strictly increasing. -/
theorem sortedLT_gapLevelLiuCycleList {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ)
    (x : Fin (n + 1)) : (π.gapLevelLiuCycleList g ℓ x).SortedLT := by
  rw [gapLevelLiuCycleList_def, List.sortedLT_iff_pairwise, List.pairwise_append]
  exact ⟨(π.sortedLT_gapLevelLiuTail g ℓ x).pairwise.map _ fun _ _ h ↦ Fin.strictMono_castSucc h,
    List.pairwise_singleton _ _, fun a ha b hb ↦ by
      simp only [List.mem_map, List.mem_singleton] at ha hb
      obtain ⟨v, _, rfl⟩ := ha; subst hb; exact Fin.castSucc_lt_last v⟩

/-- Membership characterization of `gapLevelLiuCycleList`. -/
@[simp, grind =]
theorem mem_gapLevelLiuCycleList_iff {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (x : Fin (n + 1))
    (w : Fin (n + 1)) :
    w ∈ π.gapLevelLiuCycleList g ℓ x ↔
      w = Fin.last n ∨ ∃ v ∈ π.gapLevelLiuTail g ℓ x, v.castSucc = w := by
  simp [gapLevelLiuCycleList_def, or_comm]

/-- Value of `(π.gapLevelLiuCycleList g ℓ x).formPerm` at `Fin.last n`. -/
theorem formPerm_gapLevelLiuCycleList_last {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ)
    (x : Fin (n + 1)) :
    (π.gapLevelLiuCycleList g ℓ x).formPerm (Fin.last n) =
      if h : π.gapLevelLiuTail g ℓ x = [] then Fin.last n
      else ((π.gapLevelLiuTail g ℓ x).head h).castSucc := by
  rw [gapLevelLiuCycleList_def]
  cases π.gapLevelLiuTail g ℓ x <;> simp [List.formPerm_cons_concat_apply_last]

/-- Outside `π.gapLevelLiuTail g ℓ x`, `(π.gapLevelLiuCycleList g ℓ x).formPerm` fixes `v.castSucc`.
-/
theorem formPerm_gapLevelLiuCycleList_notMem {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ)
    (x : Fin (n + 1)) {v : Fin n} (hv : v ∉ π.gapLevelLiuTail g ℓ x) :
    (π.gapLevelLiuCycleList g ℓ x).formPerm v.castSucc = v.castSucc :=
  List.formPerm_apply_of_notMem fun h ↦ by
    rw [mem_gapLevelLiuCycleList_iff] at h
    rcases h with hlast | ⟨w, hw, hweq⟩
    · exact Fin.castSucc_ne_last v hlast
    · exact hv (Fin.castSucc_inj.mp hweq ▸ hw)

/-- Step formula for `(π.gapLevelLiuCycleList g ℓ x).formPerm` along `π.gapLevelLiuTail g ℓ x`. -/
theorem formPerm_gapLevelLiuCycleList_tail_getElem {n : ℕ} (π : Perm (Fin n))
    (g ℓ : ℕ) (x : Fin (n + 1)) {i : ℕ} (hi : i < (π.gapLevelLiuTail g ℓ x).length) :
    (π.gapLevelLiuCycleList g ℓ x).formPerm ((π.gapLevelLiuTail g ℓ x)[i]).castSucc =
      if h : i + 1 < (π.gapLevelLiuTail g ℓ x).length
      then ((π.gapLevelLiuTail g ℓ x)[i + 1]).castSucc else Fin.last n := by
  have hlen : (π.gapLevelLiuCycleList g ℓ x).length = (π.gapLevelLiuTail g ℓ x).length + 1 := by
    simp [gapLevelLiuCycleList_def]
  have hiL : i < (π.gapLevelLiuCycleList g ℓ x).length := by omega
  rw [← show (π.gapLevelLiuCycleList g ℓ x)[i]'hiL = ((π.gapLevelLiuTail g ℓ x)[i]).castSucc from
      by simp [gapLevelLiuCycleList_def, hi],
    List.formPerm_apply_getElem _ (π.sortedLT_gapLevelLiuCycleList g ℓ x).nodup i hiL]
  simp_rw [Nat.mod_eq_of_lt (show i + 1 < (π.gapLevelLiuCycleList g ℓ x).length by omega)]
  split_ifs with hnext
  · simp [gapLevelLiuCycleList_def, hnext]
  · simp [gapLevelLiuCycleList_def, show i + 1 = (π.gapLevelLiuTail g ℓ x).length by omega]

/-- For every `v ∈ π.gapLevelLiuTail g ℓ x`, `(π.gapLevelLiuCycleList g ℓ x).formPerm` strictly
increases `v.castSucc`. -/
theorem formPerm_gapLevelLiuCycleList_mem_gt {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ)
    (x : Fin (n + 1)) {v : Fin n} (hv : v ∈ π.gapLevelLiuTail g ℓ x) :
    v.castSucc < (π.gapLevelLiuCycleList g ℓ x).formPerm v.castSucc := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  rw [formPerm_gapLevelLiuCycleList_tail_getElem π g ℓ x hi]; split_ifs with hnext
  · exact Fin.castSucc_lt_castSucc_iff.mpr
      ((π.sortedLT_gapLevelLiuTail g ℓ x).getElem_lt_getElem_of_lt (Nat.lt_succ_self i))
  · exact Fin.castSucc_lt_last _

/-- Predecessor characterization in `π.gapLevelLiuTail g ℓ x` for the cyclic shift
`(π.gapLevelLiuCycleList g ℓ x).formPerm`. -/
theorem formPerm_gapLevelLiuCycleList_pred_of_mem {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ)
    (x : Fin (n + 1)) {v : Fin n} (hv : v ∈ π.gapLevelLiuTail g ℓ x) :
    v = (π.gapLevelLiuTail g ℓ x).head (List.ne_nil_of_mem hv) ∨
      ∃ u ∈ π.gapLevelLiuTail g ℓ x,
        u < v ∧ (π.gapLevelLiuCycleList g ℓ x).formPerm u.castSucc = v.castSucc ∧
          (π.gapLevelLiuTail g ℓ x).head (List.ne_nil_of_mem hv) ≤ u := by
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hv
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · left; rw [List.head_eq_getElem_zero (List.ne_nil_of_mem hv), hkeq]
  · right; have hk1 : k - 1 < (π.gapLevelLiuTail g ℓ x).length := by omega
    refine ⟨_, List.getElem_mem hk1,
      hkeq ▸ (π.sortedLT_gapLevelLiuTail g ℓ x).getElem_lt_getElem_of_lt (by omega),
      by rw [formPerm_gapLevelLiuCycleList_tail_getElem π g ℓ x hk1, dite_eq_left (by omega)]
         simp_rw [Nat.sub_add_cancel hk_pos]; rw [hkeq],
      by rw [List.head_eq_getElem_zero (List.ne_nil_of_mem hv)]
         exact (π.sortedLT_gapLevelLiuTail g ℓ x).strictMono_get.monotone
           (Fin.le_def.mpr (Nat.zero_le _))⟩

/-- On `π.gGapLevelExcl g ℓ`, `fun v ↦ (π.gapLevelLiuCycleList g ℓ x).formPerm v.castSucc` is
strictly monotone. -/
theorem formPerm_gapLevelLiuCycleList_strictMonoOn {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ)
    (x : Fin (n + 1)) :
    ∀ a ∈ π.gGapLevelExcl g ℓ, ∀ b ∈ π.gGapLevelExcl g ℓ, a < b →
      (π.gapLevelLiuCycleList g ℓ x).formPerm a.castSucc <
        (π.gapLevelLiuCycleList g ℓ x).formPerm b.castSucc := by
  intro a ha b hb hab; by_cases hbt : b ∈ π.gapLevelLiuTail g ℓ x
  · by_cases hat : a ∈ π.gapLevelLiuTail g ℓ x
    · obtain ⟨ia, hia, haeq⟩ := List.getElem_of_mem hat
      obtain ⟨ib, hib, hbeq⟩ := List.getElem_of_mem hbt
      have hiab : ia < ib := Nat.lt_of_not_ge fun hnot ↦ not_le_of_gt hab (by
        have hle := (π.sortedLT_gapLevelLiuTail g ℓ x).strictMono_get.monotone
          (show (⟨ib, hib⟩ : Fin _) ≤ ⟨ia, hia⟩ from hnot)
        change (π.gapLevelLiuTail g ℓ x)[ib] ≤ (π.gapLevelLiuTail g ℓ x)[ia] at hle
        rwa [hbeq, haeq] at hle)
      rw [← haeq, ← hbeq, formPerm_gapLevelLiuCycleList_tail_getElem π g ℓ x hia,
        formPerm_gapLevelLiuCycleList_tail_getElem π g ℓ x hib]
      split_ifs <;> [exact Fin.castSucc_lt_castSucc_iff.mpr
        ((π.sortedLT_gapLevelLiuTail g ℓ x).getElem_lt_getElem_of_lt (Nat.succ_lt_succ hiab));
        exact Fin.castSucc_lt_last _; omega; omega]
    · rw [formPerm_gapLevelLiuCycleList_notMem π g ℓ x hat]
      exact lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hab)
        (formPerm_gapLevelLiuCycleList_mem_gt π g ℓ x hbt)
  · have hat : a ∉ π.gapLevelLiuTail g ℓ x := fun hm ↦ by
      rw [mem_gapLevelLiuTail_iff] at hm hbt
      exact hbt ⟨hb, le_trans hm.2 (by have : a.val < b.val := hab; omega)⟩
    rw [formPerm_gapLevelLiuCycleList_notMem π g ℓ x hat,
      formPerm_gapLevelLiuCycleList_notMem π g ℓ x hbt, Fin.castSucc_lt_castSucc_iff]; exact hab

/-- Position `z : Fin m` is a $g$-gap $\ell$-level grande-fixed place of `τ : Perm (Fin m)` when
either `τ z = Fin.last (m - 1)` with `m - g ≤ z.val`, `(τ z).val + 1 = z.val + g` with
`ℓ ≤ (τ z).val + 1`, or `z ∈ τ.gGapLevelExcedanceLetterPos g ℓ` with `[z.val + g - 1, (τ z).val)`
disjoint from `τ.gGapLevelExcl g ℓ`. -/
def IsGapLevelGrandeFixedAt {m : ℕ} (τ : Perm (Fin m)) (g ℓ : ℕ) (z : Fin m) : Prop :=
  ((τ z).val + 1 = m ∧ m - g ≤ z.val) ∨
    ((τ z).val + 1 = z.val + g ∧ ℓ ≤ (τ z).val + 1) ∨
    (z ∈ τ.gGapLevelExcedanceLetterPos g ℓ ∧
      ∀ w ∈ τ.gGapLevelExcl g ℓ, ¬ (z.val + g ≤ w.val + 1 ∧ w.val < (τ z).val))

/-- Definitional characterization of `IsGapLevelGrandeFixedAt`. -/
@[grind =]
theorem isGapLevelGrandeFixedAt_iff {m : ℕ} (τ : Perm (Fin m)) (g ℓ : ℕ) (z : Fin m) :
    τ.IsGapLevelGrandeFixedAt g ℓ z ↔
      ((τ z).val + 1 = m ∧ m - g ≤ z.val) ∨
        ((τ z).val + 1 = z.val + g ∧ ℓ ≤ (τ z).val + 1) ∨
        (z ∈ τ.gGapLevelExcedanceLetterPos g ℓ ∧
          ∀ w ∈ τ.gGapLevelExcl g ℓ, ¬ (z.val + g ≤ w.val + 1 ∧ w.val < (τ z).val)) :=
  Iff.rfl

/-- Liu insertion at an explicit space `x : Fin (n + 1)`. -/
noncomputable def gapLevelLiuInsertAt {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (x : Fin (n + 1)) :
    Perm (Fin (n + 1)) :=
  (π.gapLevelLiuCycleList g ℓ x).formPerm * insertMaxPerm x π

/-- Definitional expansion of `gapLevelLiuInsertAt`. -/
lemma gapLevelLiuInsertAt_def {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (x : Fin (n + 1)) :
    π.gapLevelLiuInsertAt g ℓ x =
      (π.gapLevelLiuCycleList g ℓ x).formPerm * insertMaxPerm x π := by rfl

/-- Evaluating `gapLevelLiuInsertAt π g ℓ x` at the insertion slot `x`. -/
@[simp, grind =]
theorem gapLevelLiuInsertAt_apply_same {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (x : Fin (n + 1)) :
    gapLevelLiuInsertAt π g ℓ x x = (π.gapLevelLiuCycleList g ℓ x).formPerm (Fin.last n) := by
  simp [gapLevelLiuInsertAt_def, mul_apply]

/-- Evaluating `gapLevelLiuInsertAt π g ℓ x` away from `x` at `x.succAbove i`. -/
@[simp, grind =]
theorem gapLevelLiuInsertAt_apply_succAbove {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ)
    (x : Fin (n + 1)) (i : Fin n) :
    gapLevelLiuInsertAt π g ℓ x (x.succAbove i) =
      (π.gapLevelLiuCycleList g ℓ x).formPerm (π i).castSucc := by
  simp [gapLevelLiuInsertAt_def, mul_apply]

/-- Shifting position `i` across insertion space `x` preserves membership in
`gGapLevelExcedanceLetterPos g ℓ`. -/
theorem mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_succAbove_iff {n : ℕ}
    (π : Perm (Fin n)) (g ℓ : ℕ) (x : Fin (n + 1)) (i : Fin n) :
    x.succAbove i ∈ (gapLevelLiuInsertAt π g ℓ x).gGapLevelExcedanceLetterPos g ℓ ↔
      i ∈ π.gGapLevelExcedanceLetterPos g ℓ := by
  rw [mem_gGapLevelExcedanceLetterPos_iff, gapLevelLiuInsertAt_apply_succAbove]; constructor
  · rintro ⟨hgap, hlev⟩; by_contra hnot
    have hnt : π i ∉ π.gapLevelLiuTail g ℓ x := fun hm ↦ by
      rw [mem_gapLevelLiuTail_iff, mem_gGapLevelExcl_iff_symm] at hm
      exact hnot ((mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mpr (by simpa using hm.1))
    rw [formPerm_gapLevelLiuCycleList_notMem π g ℓ x hnt, Fin.val_castSucc] at hgap hlev
    have hle : i.val ≤ (x.succAbove i).val := by
      rcases lt_or_ge i.castSucc x with h | h <;> [rw [Fin.succAbove_of_castSucc_lt x i h];
        rw [Fin.succAbove_of_le_castSucc x i h]] <;> simp
    exact hnot ((mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mpr ⟨by omega, hlev⟩)
  · intro hi
    have hv_excl : π i ∈ π.gGapLevelExcl g ℓ :=
      (mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hi, rfl⟩
    rw [mem_gGapLevelExcedanceLetterPos_iff] at hi; rcases lt_or_ge i.castSucc x with hix | hxi
    · rw [Fin.succAbove_of_castSucc_lt x i hix, Fin.val_castSucc]
      have hge : (π i).val ≤ ((π.gapLevelLiuCycleList g ℓ x).formPerm (π i).castSucc).val := by
        by_cases hm : π i ∈ π.gapLevelLiuTail g ℓ x
        · exact (formPerm_gapLevelLiuCycleList_mem_gt π g ℓ x hm).le
        · rw [formPerm_gapLevelLiuCycleList_notMem π g ℓ x hm]; rfl
      exact ⟨by omega, by omega⟩
    · have hxi' : x.val ≤ i.val := hxi
      have hgt : (π i).val < ((π.gapLevelLiuCycleList g ℓ x).formPerm (π i).castSucc).val :=
        formPerm_gapLevelLiuCycleList_mem_gt π g ℓ x
          ((mem_gapLevelLiuTail_iff π g ℓ x (π i)).mpr ⟨hv_excl, by omega⟩)
      rw [Fin.succAbove_of_le_castSucc x i hxi, Fin.val_succ]; exact ⟨by omega, by omega⟩

/-- The insertion slot `x` is a `g`-gap `ℓ`-level excedance-letter position of
`gapLevelLiuInsertAt π g ℓ x` iff `x ∈ π.gapLevelLiuRemSpaces g ℓ`. -/
theorem mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_self_iff {n g ℓ : ℕ}
    (π : Perm (Fin n)) (hg : 1 ≤ g) (hn : max g ℓ ≤ n + 1) (x : Fin (n + 1)) :
    x ∈ (gapLevelLiuInsertAt π g ℓ x).gGapLevelExcedanceLetterPos g ℓ ↔
      x ∈ π.gapLevelLiuRemSpaces g ℓ := by
  have hg_le : g ≤ n + 1 := le_trans (le_max_left g ℓ) hn
  have hℓ_le : ℓ ≤ n + 1 := le_trans (le_max_right g ℓ) hn
  rw [mem_gGapLevelExcedanceLetterPos_iff, gapLevelLiuInsertAt_apply_same,
    formPerm_gapLevelLiuCycleList_last, mem_gapLevelLiuRemSpaces_iff]
  by_cases hge : n + 1 - g ≤ x.val
  · rw [dite_eq_left (gapLevelLiuTail_eq_nil_of_ge π hge), Fin.val_last]; omega
  · have hplt : x.val < n + 1 - g := Nat.lt_of_not_ge hge
    by_cases hv : (⟨x.val + g - 1, by omega⟩ : Fin n) ∈ π.gGapLevelExcl g ℓ
    · have := (mem_gGapLevelExcl_iff_symm π g ℓ ⟨x.val + g - 1, by omega⟩).mp hv
      have hx_eq : x.val = (⟨x.val + g - 1, by omega⟩ : Fin n).val + 1 - g := by
        dsimp only; omega
      obtain ⟨hne, hhead⟩ := head_gapLevelLiuTail_eq π hv hx_eq
      rw [dite_eq_right hne, hhead, Fin.val_castSucc]; dsimp only
      exact ⟨fun h ↦ by omega, fun h ↦ absurd hx_eq.symm (h.2 ⟨x.val + g - 1, by omega⟩ hv)⟩
    · have hforall := (not_mem_gGapLevelExcl_iff_forall_ne π hg hg_le hplt).mp hv
      split_ifs with hnil
      · simp only [Fin.val_last]; exact ⟨fun _ ↦ ⟨hplt, hforall⟩, fun _ ↦ ⟨by omega, by omega⟩⟩
      · have hm := (mem_gapLevelLiuTail_iff π g ℓ x _).mp (List.head_mem hnil)
        have := (mem_gGapLevelExcl_iff_symm π g ℓ _).mp hm.1
        have := hforall _ hm.1; have := hm.2
        simp only [Fin.val_castSucc]; exact ⟨fun _ ↦ ⟨hplt, hforall⟩, fun _ ↦ ⟨by omega, by omega⟩⟩

/-- Explicit decomposition of `(gapLevelLiuInsertAt π g ℓ x).gGapLevelExcedanceLetterPos g ℓ`. -/
theorem gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_eq {n : ℕ} (π : Perm (Fin n))
    (g ℓ : ℕ) (x : Fin (n + 1)) :
    (gapLevelLiuInsertAt π g ℓ x).gGapLevelExcedanceLetterPos g ℓ =
      if x ∈ (gapLevelLiuInsertAt π g ℓ x).gGapLevelExcedanceLetterPos g ℓ then
        insert x ((π.gGapLevelExcedanceLetterPos g ℓ).map x.succAboveEmb)
      else (π.gGapLevelExcedanceLetterPos g ℓ).map x.succAboveEmb := by
  ext j; split_ifs with hx <;> rcases eq_or_ne j x with rfl | hjx
  · simp [hx]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjx
    simp only [Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply, x.succAbove_ne,
      false_or, mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_succAbove_iff]
    exact ⟨fun h ↦ ⟨i, h, rfl⟩,
      by rintro ⟨k, hk, hk_eq⟩; rwa [← x.succAbove_right_injective hk_eq]⟩
  · simp [hx]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjx
    simp only [Finset.mem_map, Fin.succAboveEmb_apply,
      mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_succAbove_iff]
    exact ⟨fun h ↦ ⟨i, h, rfl⟩,
      by rintro ⟨k, hk, hk_eq⟩; rwa [← x.succAbove_right_injective hk_eq]⟩

/-- The insertion slot `x` is a `g`-gap `ℓ`-level grande-fixed place of
`gapLevelLiuInsertAt π g ℓ x`. -/
theorem isGapLevelGrandeFixedAt_gapLevelLiuInsertAt_self {n g ℓ : ℕ} (π : Perm (Fin n))
    (hg : 1 ≤ g) (hn : max g ℓ ≤ n + 1) (x : Fin (n + 1)) :
    (gapLevelLiuInsertAt π g ℓ x).IsGapLevelGrandeFixedAt g ℓ x := by
  have hg_le : g ≤ n + 1 := le_trans (le_max_left g ℓ) hn
  by_cases hge : n + 1 - g ≤ x.val
  · exact Or.inl ⟨by rw [gapLevelLiuInsertAt_apply_same, formPerm_gapLevelLiuCycleList_last,
      dite_eq_left (gapLevelLiuTail_eq_nil_of_ge π hge), Fin.val_last], hge⟩
  · have hplt : x.val < n + 1 - g := Nat.lt_of_not_ge hge
    by_cases hv : (⟨x.val + g - 1, by omega⟩ : Fin n) ∈ π.gGapLevelExcl g ℓ
    · have hv_symm := (mem_gGapLevelExcl_iff_symm π g ℓ ⟨x.val + g - 1, by omega⟩).mp hv
      have hx_eq : x.val = (⟨x.val + g - 1, by omega⟩ : Fin n).val + 1 - g := by
        dsimp only; omega
      obtain ⟨hne, hhead⟩ := head_gapLevelLiuTail_eq π hv hx_eq
      refine Or.inr (Or.inl ⟨?_, ?_⟩) <;>
        rw [gapLevelLiuInsertAt_apply_same, formPerm_gapLevelLiuCycleList_last, dite_eq_right hne,
          hhead, Fin.val_castSucc]
      · dsimp only; omega
      · exact hv_symm.2
    · refine Or.inr (Or.inr
        ⟨(mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_self_iff π hg hn x).mpr
          ((mem_gapLevelLiuRemSpaces_iff π g ℓ x).mpr
            ⟨hplt, (not_mem_gGapLevelExcl_iff_forall_ne π hg hg_le hplt).mp hv⟩),
          fun w hw hband ↦ ?_⟩)
      obtain ⟨j, hj_excp, hj_eq⟩ := (mem_gGapLevelExcl_iff _ _ _ _).mp hw
      have hwx : w < gapLevelLiuInsertAt π g ℓ x x := hband.2
      have hjx : j ≠ x := fun h ↦ by subst h; exact lt_irrefl _ (hj_eq ▸ hwx)
      obtain ⟨i, hji⟩ := Fin.exists_succAbove_eq hjx; rw [← hji] at hj_excp hj_eq
      have hi_excp :=
        (mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_succAbove_iff π g ℓ x i).mp hj_excp
      have hv_excl : π i ∈ π.gGapLevelExcl g ℓ :=
        (mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hi_excp, rfl⟩
      have hj_val : w = (π.gapLevelLiuCycleList g ℓ x).formPerm (π i).castSucc :=
        hj_eq.symm.trans (gapLevelLiuInsertAt_apply_succAbove π g ℓ x i)
      rw [gapLevelLiuInsertAt_apply_same, formPerm_gapLevelLiuCycleList_last] at hwx
      by_cases hit : π i ∈ π.gapLevelLiuTail g ℓ x
      · split_ifs at hwx with hnil
        · exact absurd hit (by rw [hnil]; simp)
        · exact lt_asymm hwx (lt_of_le_of_lt (head_le_of_mem_gapLevelLiuTail π g ℓ x hit)
            (hj_val ▸ formPerm_gapLevelLiuCycleList_mem_gt π g ℓ x hit))
      · rw [formPerm_gapLevelLiuCycleList_notMem π g ℓ x hit] at hj_val
        have hlt_x : (π i).val + 1 - g < x.val := by
          by_contra hnot
          exact hit ((mem_gapLevelLiuTail_iff _ _ _ _ _).mpr ⟨hv_excl, by omega⟩)
        have := (mem_gGapLevelExcl_iff_symm π g ℓ (π i)).mp hv_excl
        have hwv : w.val = (π i).val := by rw [hj_val, Fin.val_castSucc]
        omega

/-- No position `z` strictly to the right of the insertion slot `x` is a `g`-gap `ℓ`-level
grande-fixed place of `gapLevelLiuInsertAt π g ℓ x`. -/
theorem not_isGapLevelGrandeFixedAt_gapLevelLiuInsertAt_of_lt {n g ℓ : ℕ}
    (π : Perm (Fin n)) (hg : 1 ≤ g) (hn : max g ℓ ≤ n + 1) {x z : Fin (n + 1)} (hxz : x < z) :
    ¬ (gapLevelLiuInsertAt π g ℓ x).IsGapLevelGrandeFixedAt g ℓ z := by
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxz.ne'
  have hxi_le : x.val ≤ i.val := Nat.le_of_not_lt fun hlt ↦ by
    have hix : i.castSucc < x := hlt
    rw [Fin.succAbove_of_castSucc_lt x i hix] at hxz; exact lt_asymm hxz hix
  have hz_succ : x.succAbove i = i.succ := Fin.succAbove_of_le_castSucc x i hxi_le
  rintro (⟨h1_last, h1_ge⟩ | ⟨h2_eq, h2_lev⟩ | ⟨h3_excp, h3_empty⟩)
  · rw [gapLevelLiuInsertAt_apply_succAbove] at h1_last
    have htail : π i ∈ π.gapLevelLiuTail g ℓ x := by
      by_contra hnot; rw [formPerm_gapLevelLiuCycleList_notMem π g ℓ x hnot] at h1_last
      exact Fin.castSucc_ne_last (π i) (Fin.ext (by simp only [Fin.val_last]; omega))
    rw [mem_gapLevelLiuTail_iff, mem_gGapLevelExcl_iff_symm, Equiv.symm_apply_apply] at htail
    have := (π i).isLt; rw [hz_succ, Fin.val_succ] at h1_ge; omega
  · rw [gapLevelLiuInsertAt_apply_succAbove] at h2_eq h2_lev; rw [hz_succ, Fin.val_succ] at h2_eq
    by_cases htail : π i ∈ π.gapLevelLiuTail g ℓ x
    · have := formPerm_gapLevelLiuCycleList_mem_gt π g ℓ x htail
      rw [mem_gapLevelLiuTail_iff, mem_gGapLevelExcl_iff_symm, Equiv.symm_apply_apply] at htail
      have : (π i).val < ((π.gapLevelLiuCycleList g ℓ x).formPerm (π i).castSucc).val := ‹_›
      omega
    · rw [formPerm_gapLevelLiuCycleList_notMem π g ℓ x htail, Fin.val_castSucc] at h2_eq h2_lev
      exact htail ((mem_gapLevelLiuTail_iff π g ℓ x (π i)).mpr
        ⟨(mem_gGapLevelExcl_iff_symm π g ℓ (π i)).mpr (by simp; omega), by omega⟩)
  · have hi_excp :=
      (mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_succAbove_iff π g ℓ x i).mp h3_excp
    have hv_excl : π i ∈ π.gGapLevelExcl g ℓ :=
      (mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hi_excp, rfl⟩
    rw [mem_gGapLevelExcedanceLetterPos_iff] at hi_excp
    have htail : π i ∈ π.gapLevelLiuTail g ℓ x :=
      (mem_gapLevelLiuTail_iff π g ℓ x (π i)).mpr ⟨hv_excl, by omega⟩
    have hw_in : (π i).castSucc ∈ (gapLevelLiuInsertAt π g ℓ x).gGapLevelExcl g ℓ := by
      rcases formPerm_gapLevelLiuCycleList_pred_of_mem π g ℓ x htail with hhead |
          ⟨u, hu_mem, _, hueq, _⟩
      · refine (mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨x, ?_,
          by rw [gapLevelLiuInsertAt_apply_same, formPerm_gapLevelLiuCycleList_last,
               dite_eq_right (List.ne_nil_of_mem htail), ← hhead]⟩
        rw [mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_self_iff π hg hn x,
          mem_gapLevelLiuRemSpaces_iff]
        exact ⟨Nat.lt_of_not_ge fun hnot ↦ by
            rw [gapLevelLiuTail_eq_nil_of_ge π (ℓ := ℓ) hnot] at htail; simp at htail,
          fun v hv heq ↦ by
            obtain ⟨_, hhead_v⟩ := head_gapLevelLiuTail_eq π hv heq.symm
            rw [hhead.trans hhead_v] at hi_excp; omega⟩
      · obtain ⟨j, hj_excp, hj_eq⟩ := (mem_gGapLevelExcl_iff _ _ _ _).mp
          ((mem_gapLevelLiuTail_iff _ _ _ _ _).mp hu_mem).1
        exact (mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨x.succAbove j,
          (mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_succAbove_iff π g ℓ x j).mpr
            hj_excp,
          by rw [gapLevelLiuInsertAt_apply_succAbove, hj_eq, hueq]⟩
    exact h3_empty (π i).castSucc hw_in ⟨by rw [hz_succ, Fin.val_succ, Fin.val_castSucc]; omega,
      by rw [gapLevelLiuInsertAt_apply_succAbove, Fin.val_castSucc]
         exact formPerm_gapLevelLiuCycleList_mem_gt π g ℓ x htail⟩

private lemma gapLevelLiuInsertAt_filter_gt_sort {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ)
    (x : Fin (n + 1)) :
    let τ := gapLevelLiuInsertAt π g ℓ x
    τ x :: ((τ.gGapLevelExcl g ℓ).filter fun w ↦ τ x < w).sort (· ≤ ·) =
      π.gapLevelLiuCycleList g ℓ x := by
  dsimp only; set τ := gapLevelLiuInsertAt π g ℓ x
  refine (show (τ x :: ((τ.gGapLevelExcl g ℓ).filter fun w ↦ τ x < w).sort (· ≤ ·)).SortedLT from
    by rw [List.sortedLT_iff_pairwise, List.pairwise_cons]
       exact ⟨fun w hw ↦ (Finset.mem_filter.mp ((Finset.mem_sort _).mp hw)).2,
         (Finset.sortedLT_sort _).pairwise⟩).eq_of_mem_iff
    (π.sortedLT_gapLevelLiuCycleList g ℓ x) fun w ↦ ?_
  rw [List.mem_cons, Finset.mem_sort, Finset.mem_filter, mem_gapLevelLiuCycleList_iff]; constructor
  · rintro (rfl | ⟨hwE, hwx⟩)
    · rw [gapLevelLiuInsertAt_apply_same, formPerm_gapLevelLiuCycleList_last]
      split_ifs with hnil <;> [exact Or.inl rfl; exact Or.inr ⟨_, List.head_mem hnil, rfl⟩]
    · obtain ⟨z, hz_excp, rfl⟩ := (mem_gGapLevelExcl_iff _ _ _ _).mp hwE
      have hzx : z ≠ x := fun h ↦ by subst h; exact lt_irrefl _ hwx
      obtain ⟨i, hzi⟩ := Fin.exists_succAbove_eq hzx; rw [← hzi] at hz_excp hwx ⊢
      have hi_excp :=
        (mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_succAbove_iff π g ℓ x i).mp hz_excp
      rw [gapLevelLiuInsertAt_apply_succAbove] at hwx ⊢
      by_cases hit : π i ∈ π.gapLevelLiuTail g ℓ x
      · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hit
        rw [← hkeq, formPerm_gapLevelLiuCycleList_tail_getElem π g ℓ x hk]
        split_ifs <;> [exact Or.inr ⟨_, List.getElem_mem _, rfl⟩; exact Or.inl rfl]
      · rw [formPerm_gapLevelLiuCycleList_notMem π g ℓ x hit, gapLevelLiuInsertAt_apply_same,
          formPerm_gapLevelLiuCycleList_last] at hwx
        split_ifs at hwx with hnil
        · exact absurd hwx (not_lt_of_ge (Fin.le_last _))
        · have : ((π.gapLevelLiuTail g ℓ x).head hnil).val < (π i).val :=
            Fin.castSucc_lt_castSucc_iff.mp hwx
          have := (mem_gapLevelLiuTail_iff π g ℓ x _).mp (List.head_mem hnil)
          exact absurd ((mem_gapLevelLiuTail_iff π g ℓ x (π i)).mpr
            ⟨(mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hi_excp, rfl⟩, by omega⟩) hit
  · rintro (rfl | ⟨v, hv_tail, rfl⟩)
    · rw [gapLevelLiuInsertAt_apply_same, formPerm_gapLevelLiuCycleList_last]
      split_ifs with hnil
      · exact Or.inl rfl
      · have hk : (π.gapLevelLiuTail g ℓ x).length - 1 < (π.gapLevelLiuTail g ℓ x).length :=
          Nat.sub_lt (List.length_pos_of_ne_nil hnil) Nat.zero_lt_one
        obtain ⟨j, hj_excp, hj_eq⟩ := (mem_gGapLevelExcl_iff _ _ _ _).mp
          ((mem_gapLevelLiuTail_iff _ _ _ _ _).mp (List.getElem_mem hk)).1
        exact Or.inr ⟨(mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨x.succAbove j,
          (mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_succAbove_iff π g ℓ x j).mpr
            hj_excp,
          by rw [gapLevelLiuInsertAt_apply_succAbove, hj_eq,
               formPerm_gapLevelLiuCycleList_tail_getElem π g ℓ x hk, dite_eq_right (by omega)]⟩,
          Fin.castSucc_lt_last _⟩
    · rcases formPerm_gapLevelLiuCycleList_pred_of_mem π g ℓ x hv_tail with hhead |
          ⟨u, hu_mem, hu_lt_v, hu_form, hhead_le_u⟩
      · exact Or.inl (by rw [gapLevelLiuInsertAt_apply_same, formPerm_gapLevelLiuCycleList_last,
          dite_eq_right (List.ne_nil_of_mem hv_tail), ← hhead])
      · obtain ⟨j, hj_excp, hj_eq⟩ := (mem_gGapLevelExcl_iff _ _ _ _).mp
          ((mem_gapLevelLiuTail_iff _ _ _ _ _).mp hu_mem).1
        exact Or.inr ⟨(mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨x.succAbove j,
          (mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_succAbove_iff π g ℓ x j).mpr
            hj_excp,
          by rw [gapLevelLiuInsertAt_apply_succAbove, hj_eq, hu_form]⟩,
          by rw [gapLevelLiuInsertAt_apply_same, formPerm_gapLevelLiuCycleList_last,
               dite_eq_right (List.ne_nil_of_mem hv_tail), Fin.castSucc_lt_castSucc_iff]
             exact lt_of_le_of_lt hhead_le_u hu_lt_v⟩

/-- Generalized Liu insertion bijection `Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1))`
for `1 ≤ g`, `1 ≤ ℓ`, and `max g ℓ ≤ n + 1`. -/
noncomputable def gapLevelLiuInsert (n g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : max g ℓ ≤ n + 1) : Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1)) :=
  Equiv.ofBijective
    (fun p : Perm (Fin n) × Fin (n + 1) ↦
      gapLevelLiuInsertAt p.1 g ℓ ((p.1.gapLevelLiuLabel g ℓ hg hℓ hn).symm p.2)) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun ⟨π₁, c₁⟩ ⟨π₂, c₂⟩ h ↦ ?_, by
      rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin,
        Nat.mul_comm, Nat.factorial_succ]⟩
    dsimp only at h
    set x₁ := (π₁.gapLevelLiuLabel g ℓ hg hℓ hn).symm c₁
    set x₂ := (π₂.gapLevelLiuLabel g ℓ hg hℓ hn).symm c₂
    have hx : x₁ = x₂ := by
      apply le_antisymm
      · by_contra hlt; exact not_isGapLevelGrandeFixedAt_gapLevelLiuInsertAt_of_lt π₂ hg hn
          (lt_of_not_ge hlt) (h ▸ isGapLevelGrandeFixedAt_gapLevelLiuInsertAt_self π₁ hg hn x₁)
      · by_contra hlt; exact not_isGapLevelGrandeFixedAt_gapLevelLiuInsertAt_of_lt π₁ hg hn
          (lt_of_not_ge hlt)
          (h.symm ▸ isGapLevelGrandeFixedAt_gapLevelLiuInsertAt_self π₂ hg hn x₂)
    have hL : π₁.gapLevelLiuCycleList g ℓ x₁ = π₂.gapLevelLiuCycleList g ℓ x₁ := by
      rw [← gapLevelLiuInsertAt_filter_gt_sort π₁ g ℓ x₁,
        ← gapLevelLiuInsertAt_filter_gt_sort π₂ g ℓ x₁,
        show gapLevelLiuInsertAt π₁ g ℓ x₁ = gapLevelLiuInsertAt π₂ g ℓ x₁ from hx ▸ h]
    have hins : insertMaxPerm x₁ π₁ = insertMaxPerm x₁ π₂ := by
      have h' : (π₁.gapLevelLiuCycleList g ℓ x₁).formPerm * insertMaxPerm x₁ π₁ =
          (π₂.gapLevelLiuCycleList g ℓ x₁).formPerm * insertMaxPerm x₁ π₂ := by
        simpa only [gapLevelLiuInsertAt_def] using (hx ▸ h)
      rwa [hL, mul_left_cancel_iff] at h'
    have hπ : π₁ = π₂ := Equiv.ext fun i ↦ by
      simpa only [insertMaxPerm_apply_succAbove, Fin.castSucc_inj] using
        congrArg (fun σ : Perm (Fin (n + 1)) ↦ σ (x₁.succAbove i)) hins
    subst hπ; exact Prod.ext rfl ((π₁.gapLevelLiuLabel g ℓ hg hℓ hn).symm.injective hx)

/-- Forward evaluation of `gapLevelLiuInsert`. -/
@[grind =]
theorem gapLevelLiuInsert_apply {n g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : max g ℓ ≤ n + 1) (π : Perm (Fin n)) (c : Fin (n + 1)) :
    gapLevelLiuInsert n g ℓ hg hℓ hn (π, c) =
      gapLevelLiuInsertAt π g ℓ ((π.gapLevelLiuLabel g ℓ hg hℓ hn).symm c) := by rfl

/-- Inserting with label `0` places `Fin.last n` at the rightmost slot `Fin.last n`. -/
@[simp, grind =]
theorem gapLevelLiuInsert_zero {n g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : max g ℓ ≤ n + 1) (π : Perm (Fin n)) :
    gapLevelLiuInsert n g ℓ hg hℓ hn (π, 0) = insertMaxPerm (Fin.last n) π := by
  rw [gapLevelLiuInsert_apply, gapLevelLiuLabel_symm_zero, gapLevelLiuInsertAt_def,
    gapLevelLiuCycleList_def, gapLevelLiuTail_eq_nil_of_ge π (by simp; omega),
    List.map_nil, List.nil_append, List.formPerm_singleton, one_mul]

/-- Explicit `List.formPerm` formula for `gapLevelLiuInsert`. -/
theorem gapLevelLiuInsert_eq_formPerm {n g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : max g ℓ ≤ n + 1) (π : Perm (Fin n)) (c : Fin (n + 1)) :
    let x := (π.gapLevelLiuLabel g ℓ hg hℓ hn).symm c
    let tail := ((π.gGapLevelExcl g ℓ).filter fun v : Fin n ↦ x.val ≤ v.val + 1 - g).sort (· ≤ ·)
    gapLevelLiuInsert n g ℓ hg hℓ hn (π, c) =
      (tail.map Fin.castSucc ++ [Fin.last n]).formPerm * insertMaxPerm x π := by rfl

end LiuInsert

/-! ### Non-vacuity witness -/

section Witnesses

/-- Concrete non-vacuity witness on `Fin 3` -> `Fin 4` checking `gapLevelLiuLabel`,
`gapLevelLiuInsert`, `gapLevelLiuInsert.symm`, and `IsGapLevelGrandeFixedAt` across both
`(g, ℓ) = (1, 1)` (remaining-space insertion) and `(g, ℓ) = (2, 2)` (excedance-space and
rightmost-space insertions). -/
theorem gapLevelLiuInsert_witness_fin3 :
    let π₃ : Perm (Fin 3) := ofWord [1, 2, 0] (by decide)
    let τ₄ : Perm (Fin 4) := ofWord [1, 2, 3, 0] (by decide)
    let σ₃ : Perm (Fin 3) := ofWord [2, 0, 1] (by decide)
    let τ₄' : Perm (Fin 4) := ofWord [3, 2, 0, 1] (by decide)
    π₃.gapLevelLiuLabel 1 1 le_rfl le_rfl (by decide) 0 = 3 ∧
      π₃.gapLevelLiuLabel 1 1 le_rfl le_rfl (by decide) 1 = 2 ∧
      π₃.gapLevelLiuLabel 1 1 le_rfl le_rfl (by decide) 2 = 1 ∧
      π₃.gapLevelLiuLabel 1 1 le_rfl le_rfl (by decide) 3 = 0 ∧
      gapLevelLiuInsert 3 1 1 le_rfl le_rfl (by decide) (π₃, 3) = τ₄ ∧
      (gapLevelLiuInsert 3 1 1 le_rfl le_rfl (by decide)).symm τ₄ = (π₃, 3) ∧
      τ₄.IsGapLevelGrandeFixedAt 1 1 0 ∧
      ¬ τ₄.IsGapLevelGrandeFixedAt 1 1 1 ∧
      σ₃.gapLevelLiuLabel 2 2 (by decide) (by decide) (by decide) 1 = 2 ∧
      gapLevelLiuInsert 3 2 2 (by decide) (by decide) (by decide) (σ₃, 2) = τ₄' ∧
      τ₄'.IsGapLevelGrandeFixedAt 2 2 1 ∧
      ¬ τ₄'.IsGapLevelGrandeFixedAt 2 2 2 ∧
      gapLevelLiuInsert 3 2 2 (by decide) (by decide) (by decide) (σ₃, 0) =
        insertMaxPerm (Fin.last 3) σ₃ := by
  intro π₃ τ₄ σ₃ τ₄'
  have hexcl_π : π₃.gGapLevelExcl 1 1 = {1, 2} := by
    ext v; rw [mem_gGapLevelExcl_iff_symm]; fin_cases v <;> decide
  have hexcl_σ : σ₃.gGapLevelExcl 2 2 = {2} := by
    ext v; rw [mem_gGapLevelExcl_iff_symm]; fin_cases v <;> decide
  have hl0 : π₃.gapLevelLiuLabel 1 1 le_rfl le_rfl (by decide) 0 = 3 := by
    rw [Fin.ext_iff, gapLevelLiuLabel_apply_rem _ _ _ _ (by decide)
      (by rw [hexcl_π]; decide), hexcl_π]
    decide
  have hl1 : π₃.gapLevelLiuLabel 1 1 le_rfl le_rfl (by decide) 1 = 2 := by
    rw [Fin.ext_iff, show (1 : Fin 4) = ⟨(1 : Fin 3).val + 1 - 1, by decide⟩ from rfl,
      gapLevelLiuLabel_apply_excl _ _ _ _ (by rw [hexcl_π]; decide), hexcl_π]
    decide
  have hl2 : π₃.gapLevelLiuLabel 1 1 le_rfl le_rfl (by decide) 2 = 1 := by
    rw [Fin.ext_iff, show (2 : Fin 4) = ⟨(2 : Fin 3).val + 1 - 1, by decide⟩ from rfl,
      gapLevelLiuLabel_apply_excl _ _ _ _ (by rw [hexcl_π]; decide), hexcl_π]
    decide
  have hl3 : π₃.gapLevelLiuLabel 1 1 le_rfl le_rfl (by decide) 3 = 0 :=
    gapLevelLiuLabel_apply_last π₃ le_rfl le_rfl (by decide)
  have hsymm_π : (π₃.gapLevelLiuLabel 1 1 le_rfl le_rfl (by decide)).symm 3 = 0 :=
    (Equiv.symm_apply_eq _).mpr hl0.symm
  have hins_π : gapLevelLiuInsert 3 1 1 le_rfl le_rfl (by decide) (π₃, 3) = τ₄ := by
    rw [gapLevelLiuInsert_apply, hsymm_π, gapLevelLiuInsertAt_def, gapLevelLiuCycleList_def,
      show π₃.gapLevelLiuTail 1 1 0 = [1, 2] from
        (π₃.sortedLT_gapLevelLiuTail 1 1 0).eq_of_mem_iff (by decide) fun v ↦ by
          rw [mem_gapLevelLiuTail_iff, hexcl_π]; fin_cases v <;> decide]
    ext i; fin_cases i <;> decide
  have hins_symm_π : (gapLevelLiuInsert 3 1 1 le_rfl le_rfl (by decide)).symm τ₄ = (π₃, 3) :=
    (Equiv.symm_apply_eq _).mpr hins_π.symm
  have hgf_τ₄ : τ₄.IsGapLevelGrandeFixedAt 1 1 0 := by
    have hexcl_τ₄ : τ₄.gGapLevelExcl 1 1 = {1, 2, 3} := by
      ext v; rw [mem_gGapLevelExcl_iff_symm]; fin_cases v <;> decide
    rw [isGapLevelGrandeFixedAt_iff]
    refine Or.inr (Or.inr ⟨by rw [mem_gGapLevelExcedanceLetterPos_iff]; decide, fun w hw ↦ ?_⟩)
    rw [hexcl_τ₄] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> decide
  have hngf_τ₄ : ¬ τ₄.IsGapLevelGrandeFixedAt 1 1 1 := by
    have hexcl_τ₄ : τ₄.gGapLevelExcl 1 1 = {1, 2, 3} := by
      ext v; rw [mem_gGapLevelExcl_iff_symm]; fin_cases v <;> decide
    rw [isGapLevelGrandeFixedAt_iff]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, hfor⟩)
    · revert h1; decide
    · revert h1; decide
    · exact hfor 1 (by rw [hexcl_τ₄]; decide) (by decide)
  have hlσ1 : σ₃.gapLevelLiuLabel 2 2 (by decide) (by decide) (by decide) 1 = 2 := by
    rw [Fin.ext_iff, show (1 : Fin 4) = ⟨(2 : Fin 3).val + 1 - 2, by decide⟩ from rfl,
      gapLevelLiuLabel_apply_excl _ _ _ _ (by rw [hexcl_σ]; decide), hexcl_σ]
    decide
  have hsymm_σ : (σ₃.gapLevelLiuLabel 2 2 (by decide) (by decide) (by decide)).symm 2 = 1 :=
    (Equiv.symm_apply_eq _).mpr hlσ1.symm
  have hins_σ : gapLevelLiuInsert 3 2 2 (by decide) (by decide) (by decide) (σ₃, 2) = τ₄' := by
    rw [gapLevelLiuInsert_apply, hsymm_σ, gapLevelLiuInsertAt_def, gapLevelLiuCycleList_def,
      show σ₃.gapLevelLiuTail 2 2 1 = [2] from
        (σ₃.sortedLT_gapLevelLiuTail 2 2 1).eq_of_mem_iff (by decide) fun v ↦ by
          rw [mem_gapLevelLiuTail_iff, hexcl_σ]; fin_cases v <;> decide]
    ext i; fin_cases i <;> decide
  have hgf_τ₄' : τ₄'.IsGapLevelGrandeFixedAt 2 2 1 := by
    rw [isGapLevelGrandeFixedAt_iff]
    exact Or.inr (Or.inl (by decide))
  have hngf_τ₄' : ¬ τ₄'.IsGapLevelGrandeFixedAt 2 2 2 := by
    rw [isGapLevelGrandeFixedAt_iff]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hpos, _⟩)
    · revert h1; decide
    · revert h1; decide
    · rw [mem_gGapLevelExcedanceLetterPos_iff] at hpos; revert hpos; decide
  exact ⟨hl0, hl1, hl2, hl3, hins_π, hins_symm_π, hgf_τ₄, hngf_τ₄, hlσ1, hins_σ, hgf_τ₄',
    hngf_τ₄', gapLevelLiuInsert_zero (by decide) (by decide) (by decide) σ₃⟩

end Witnesses

end Equiv.Perm
