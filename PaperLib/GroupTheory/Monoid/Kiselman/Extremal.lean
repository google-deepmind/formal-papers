module

public import PaperLib.GroupTheory.Monoid.Kiselman.NormalForm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.BoundedOrder.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# Exponential Multiplicity Bounds, Finiteness, and Extremal-Letter Cancellation in Kiselman Monoids

Sharp exponential letter-multiplicity bounds for canonical words over an arbitrary linearly ordered
alphabet `α`, finiteness of `PaperLib.KiselmanMonoid α` for finite `α`, exact low-rank enumerations
and cardinalities for `PaperLib.KiselmanMonoid (Fin 0)`, `PaperLib.KiselmanMonoid (Fin 1)`, and
`PaperLib.KiselmanMonoid (Fin 2)`, extremal-letter canonical prefix preservation, and erasure
cancellation injectivity.

## Main declarations

* `PaperLib.KiselmanMonoid.count_le_two_pow_card_filter_lt`,
  `PaperLib.KiselmanMonoid.count_le_two_pow_card_filter_gt`,
  `PaperLib.KiselmanMonoid.count_le_two_pow_toFinset_Iio`,
  `PaperLib.KiselmanMonoid.count_le_two_pow_toFinset_Ioi`: sharp predecessor and successor
  multiplicity bounds on canonical words over an arbitrary linearly ordered alphabet.
* `PaperLib.KiselmanMonoid.count_le_two_pow_card_lt`,
  `PaperLib.KiselmanMonoid.count_le_two_pow_card_gt`,
  `PaperLib.KiselmanMonoid.count_le_two_pow_min_card`,
  `PaperLib.KiselmanMonoid.length_le_sum_two_pow_min`: multiplicity and total word-length bounds
  over a finite linearly ordered alphabet.
* `PaperLib.KiselmanMonoid.count_le_two_pow_val`,
  `PaperLib.KiselmanMonoid.count_le_two_pow_sub`,
  `PaperLib.KiselmanMonoid.count_le_two_pow_min_fin`: rank-`n` letter-multiplicity bounds on
  `FreeMonoid (Fin n)`.
* `PaperLib.KiselmanMonoid.count_eq_zero_or_one_of_forall_le`,
  `PaperLib.KiselmanMonoid.count_bot_le_one`,
  `PaperLib.KiselmanMonoid.count_eq_zero_or_one_of_forall_ge`,
  `PaperLib.KiselmanMonoid.count_top_le_one`: at-most-once occurrence of minimal and maximal
  letters in canonical words.
* `PaperLib.KiselmanMonoid.finite_canonicalSubtype`,
  `PaperLib.KiselmanMonoid.instFintypeCanonicalSubtype`,
  `PaperLib.KiselmanMonoid.instFintype`, `PaperLib.KiselmanMonoid.instFinite`,
  `PaperLib.KiselmanMonoid.card_eq_card_canonical`: finiteness of canonical words and of
  `PaperLib.KiselmanMonoid α` for finite `α`.
* `PaperLib.KiselmanMonoid.instUniqueOfIsEmpty`, `PaperLib.KiselmanMonoid.card_fin_zero`,
  `PaperLib.KiselmanMonoid.isCanonicalWord_fin_one_iff`, `PaperLib.KiselmanMonoid.univ_fin_one`,
  `PaperLib.KiselmanMonoid.card_fin_one`, `PaperLib.KiselmanMonoid.isCanonicalWord_fin_two_iff`,
  `PaperLib.KiselmanMonoid.univ_fin_two`, `PaperLib.KiselmanMonoid.card_fin_two`: low-rank
  canonical-word classifications and exact cardinalities `|K_0| = 1`, `|K_1| = 2`, and `|K_2| = 5`.
* `PaperLib.KiselmanMonoid.exists_sublist_can_mul_of_forall_gt`,
  `PaperLib.KiselmanMonoid.exists_sublist_can_mul_bot_mul`,
  `PaperLib.KiselmanMonoid.exists_eq_mul_bot_mul_of_can_mul_eq`,
  `PaperLib.KiselmanMonoid.eq_of_mk_mul_eq_of_isCanonicalWord_bot`,
  `PaperLib.KiselmanMonoid.mk_mul_ne_of_ne_of_isCanonicalWord_bot`: extremal-letter canonical
  prefix preservation and erasure cancellation injectivity for a least element.

## References

* C. O. Kiselman, *A semigroup of operators in convexity theory*, Trans. Amer. Math. Soc. 354
  (2002), 2035–2053, doi:10.1090/s0002-9947-02-02915-x.
* G. Kudryavtseva and V. Mazorchuk, *On Kiselman's semigroup*, Yokohama Math. J. 55 (2009),
  21–46.
* Luka Andrenšek, *Zero Cancellation and Equation Structure in Kiselman's Semigroup*,
  arXiv:2604.22007 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.KiselmanMonoid
open scoped List
universe u

/-! ### Section 1: List Splitting Helpers & Exponential Letter-Multiplicity Bounds -/

section ListHelpers
variable {α : Type u}

private lemma append_eq_append_split {x₁ y₁ x₂ y₂ : List α} (h : x₁ ++ y₁ = x₂ ++ y₂)
    (hle : x₁.length ≤ x₂.length) : ∃ m : List α, x₂ = x₁ ++ m ∧ y₁ = m ++ y₂ := by
  induction x₁ generalizing x₂ with
  | nil => exact ⟨x₂, rfl, by simpa using h⟩
  | cons a as ih =>
    cases x₂ with
    | nil => simp at hle
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih h.2 (Nat.le_of_succ_le_succ hle) with ⟨m, rfl, rfl⟩; exact ⟨m, by simp [h.1], rfl⟩

private lemma split_of_mem {i : α} :
    ∀ {L : List α}, i ∈ L → ∃ p q : List α, L = p ++ i :: q ∧ i ∉ p
  | [], h => absurd h List.not_mem_nil
  | a :: tl, h => by
    classical
    by_cases hai : a = i
    · subst hai; exact ⟨[], tl, rfl, List.not_mem_nil⟩
    · rcases split_of_mem ((List.mem_cons.mp h).resolve_left (Ne.symm hai)) with ⟨p, q, rfl, hp⟩
      exact ⟨a :: p, q, rfl, fun hm ↦ (List.mem_cons.mp hm).elim (fun hia ↦ hai hia.symm) hp⟩

private lemma split_two_of_two_le_count [DecidableEq α] {i : α} {L : List α}
    (h : 2 ≤ L.count i) : ∃ p u q : List α, L = p ++ i :: (u ++ i :: q) := by
  rcases split_of_mem (List.count_pos_iff.mp (by omega : 0 < L.count i)) with ⟨p, rest, rfl, hp⟩
  have hp0 : p.count i = 0 := List.count_eq_zero.mpr hp
  have hrest : 1 ≤ rest.count i := by
    simp only [List.count_append, List.count_cons_self, hp0, zero_add] at h; omega
  rcases split_of_mem (List.count_pos_iff.mp hrest) with ⟨u, q, rfl, _⟩; exact ⟨p, u, q, rfl⟩

private lemma exists_mul_of_mul_of_mem_of_count_le_one [DecidableEq α] {i : α}
    {w : FreeMonoid α} (hmem : i ∈ w.toList) (hcnt : w.toList.count i ≤ 1) :
    ∃ w₁ w₂ : FreeMonoid α,
      w = w₁ * FreeMonoid.of i * w₂ ∧ i ∉ w₁.toList ∧ i ∉ w₂.toList := by
  rcases split_of_mem hmem with ⟨p, q, hL, hp⟩
  have hp0 : p.count i = 0 := List.count_eq_zero.mpr hp
  have hq0 : q.count i = 0 := by
    rw [hL] at hcnt; simp only [List.count_append, List.count_cons_self, hp0, zero_add] at hcnt
    omega
  refine ⟨FreeMonoid.ofList p, FreeMonoid.ofList q, FreeMonoid.ext ?_, hp,
    List.count_eq_zero.mp hq0⟩
  simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_of,
    List.cons_append, List.nil_append, List.append_assoc] using hL

private lemma first_mem_split (i : α) :
    ∀ (s q : List α), ∃ z₀ rest : List α,
      s ++ i :: q = z₀ ++ i :: rest ∧ (∀ x ∈ z₀, x ∈ s ∧ x ≠ i)
  | [], q => ⟨[], q, rfl, by simp⟩
  | a :: tl, q => by
    classical
    by_cases hai : a = i
    · subst hai; exact ⟨[], tl ++ a :: q, rfl, by simp⟩
    · rcases first_mem_split i tl q with ⟨z₀', rest, hEq, hz₀'⟩
      refine ⟨a :: z₀', rest, by simpa only [List.cons_append] using congr_arg (a :: ·) hEq, ?_⟩
      intro x hx; rcases List.mem_cons.mp hx with rfl | hxtl
      exacts [⟨List.mem_cons_self, hai⟩, ⟨List.mem_cons_of_mem a (hz₀' x hxtl).1, (hz₀' x hxtl).2⟩]

private lemma count_map_of_injective {β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) :
    ∀ (L : List α) (a : α), (L.map f).count (f a) = L.count a
  | [], _ => rfl
  | b :: tl, a => by
    by_cases hba : b = a
    · subst hba; simp [count_map_of_injective f hf tl b]
    · rw [List.map_cons, List.count_cons_of_ne fun h ↦ hba (hf h),
        List.count_cons_of_ne hba, count_map_of_injective f hf tl a]

private lemma eq_of_append_cons_eq_of_not_mem {a : α} {x₁ x₂ y₁ y₂ : List α}
    (hx₁ : a ∉ x₁) (hx₂ : a ∉ x₂) (h : x₁ ++ a :: x₂ = y₁ ++ a :: y₂) : x₁ = y₁ := by
  rcases lt_trichotomy x₁.length y₁.length with hlt | heq | hgt
  · exfalso
    have hlen := congr_arg List.length h; simp only [List.length_append, List.length_cons] at hlen
    have hrev : x₂.reverse ++ a :: x₁.reverse = y₂.reverse ++ a :: y₁.reverse := by
      simpa only [List.reverse_append, List.reverse_cons, List.cons_append, List.nil_append,
        List.append_assoc] using congr_arg List.reverse h
    have hr_le : y₂.reverse.length ≤ x₂.reverse.length := by simp only [List.length_reverse]; omega
    rcases append_eq_append_split hrev.symm hr_le with ⟨_ | ⟨c, mid'⟩, hx₂r, hay₁⟩
    · rw [List.append_nil] at hx₂r
      have hlen_r := congr_arg List.length hx₂r; simp only [List.length_reverse] at hlen_r; omega
    · simp only [List.cons_append, List.cons.injEq] at hay₁
      exact hx₂ (hay₁.1 ▸ List.mem_reverse.mp (hx₂r ▸ List.mem_append_right _ List.mem_cons_self))
  · exact (List.append_inj h heq).1
  · exfalso
    rcases append_eq_append_split h.symm (Nat.le_of_lt hgt) with ⟨_ | ⟨c, mid'⟩, hx₁_eq, hay₂⟩
    · rw [List.append_nil] at hx₁_eq; rw [hx₁_eq] at hgt; exact absurd hgt (lt_irrefl _)
    · simp only [List.cons_append, List.cons.injEq] at hay₂
      exact hx₁ (hay₂.1 ▸ hx₁_eq ▸ List.mem_append_right _ List.mem_cons_self)
end ListHelpers

section LetterBounds
variable {α : Type u} [LinearOrder α]

/-- If `m : α` is less than or equal to every letter occurring in a canonical word
`w : FreeMonoid α`, then `m` occurs at most once in `w`. -/
theorem count_eq_zero_or_one_of_forall_le {w : FreeMonoid α} (hw : IsCanonicalWord w) {m : α}
    (hm : ∀ a ∈ w.toList, m ≤ a) : w.toList.count m ≤ 1 := by
  by_contra! hgt
  rcases split_two_of_two_le_count hgt with ⟨pL, uL, qL, hL⟩
  have hw_eq : w = FreeMonoid.ofList pL *
      (FreeMonoid.of m * FreeMonoid.ofList uL * FreeMonoid.of m) * FreeMonoid.ofList qL :=
    FreeMonoid.ext (by
      simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_of,
        List.cons_append, List.nil_append, List.append_assoc] using hL)
  rcases (isCanonicalWord_iff.mp hw m (FreeMonoid.ofList pL) (FreeMonoid.ofList uL)
    (FreeMonoid.ofList qL) hw_eq).2 with ⟨k, hk, hkm⟩
  have hkw : k ∈ w.toList :=
    hL ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hk))
  exact not_lt_of_ge (hm k hkw) hkm

private lemma count_le_two_pow_of_card_filter_lt_le :
    ∀ (n : ℕ) {w : FreeMonoid α}, IsCanonicalWord w → ∀ (i : α),
      (w.toList.toFinset.filter (· < i)).card ≤ n → w.toList.count i ≤ 2 ^ n
  | 0, w, hw, i, hcard => by
    refine (count_eq_zero_or_one_of_forall_le hw fun a ha ↦ ?_).trans (by simp)
    by_contra! hlt
    have hpos : 0 < (w.toList.toFinset.filter (· < i)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha, hlt⟩⟩
    omega
  | n + 1, w, hw, i, hcard => by
    let S := w.toList.toFinset.filter (· < i)
    by_cases hS : S.Nonempty
    · let k₀ := S.min' hS
      have hk₀S : k₀ ∈ S := S.min'_mem hS
      have hk₀_mem : k₀ ∈ w.toList := List.mem_toFinset.mp (Finset.mem_filter.mp hk₀S).1
      have hk₀_lt : k₀ < i := (Finset.mem_filter.mp hk₀S).2
      have hk₀_min : ∀ a ∈ w.toList, k₀ ≤ a := fun a ha ↦ by
        by_contra! hlt
        exact not_lt_of_ge (S.min'_le a
          (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha, lt_trans hlt hk₀_lt⟩)) hlt
      rcases exists_mul_of_mul_of_mem_of_count_le_one hk₀_mem
        (count_eq_zero_or_one_of_forall_le hw hk₀_min) with ⟨w₁, w₂, hsplit_w, hk₀_w₁, hk₀_w₂⟩
      have hw₁ : IsCanonicalWord w₁ := (hsplit_w ▸ hw).of_mul_left.of_mul_left
      have hw₂ : IsCanonicalWord w₂ := (hsplit_w ▸ hw).of_mul_right
      have hsub₁ : w₁.toList.toFinset.filter (· < i) ⊆ S.erase k₀ := fun a ha ↦ by
        rcases Finset.mem_filter.mp ha with ⟨haw₁, hai⟩; rw [List.mem_toFinset] at haw₁
        refine Finset.mem_erase.mpr ⟨fun hak ↦ hk₀_w₁ (hak ▸ haw₁), Finset.mem_filter.mpr ⟨?_, hai⟩⟩
        rw [List.mem_toFinset, hsplit_w, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
          List.mem_append, List.mem_append]; exact Or.inl (Or.inl haw₁)
      have hsub₂ : w₂.toList.toFinset.filter (· < i) ⊆ S.erase k₀ := fun a ha ↦ by
        rcases Finset.mem_filter.mp ha with ⟨haw₂, hai⟩; rw [List.mem_toFinset] at haw₂
        refine Finset.mem_erase.mpr ⟨fun hak ↦ hk₀_w₂ (hak ▸ haw₂), Finset.mem_filter.mpr ⟨?_, hai⟩⟩
        rw [List.mem_toFinset, hsplit_w, FreeMonoid.toList_mul, List.mem_append]; exact Or.inr haw₂
      have herase : (S.erase k₀).card ≤ n := by
        have hc : (S.erase k₀).card = S.card - 1 := Finset.card_erase_of_mem hk₀S
        have hScard : S.card ≤ n + 1 := hcard; omega
      have hc₁ := count_le_two_pow_of_card_filter_lt_le n hw₁ i
        ((Finset.card_le_card hsub₁).trans herase)
      have hc₂ := count_le_two_pow_of_card_filter_lt_le n hw₂ i
        ((Finset.card_le_card hsub₂).trans herase)
      have hof_cnt : ([k₀] : List α).count i = 0 :=
        List.count_eq_zero.mpr (by simp [Ne.symm (ne_of_lt hk₀_lt)])
      rw [hsplit_w]
      calc
        (w₁ * FreeMonoid.of k₀ * w₂).toList.count i
            = w₁.toList.count i + ([k₀] : List α).count i + w₂.toList.count i := by
              simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.count_append]
        _ = w₁.toList.count i + w₂.toList.count i := by rw [hof_cnt, add_zero]
        _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add hc₁ hc₂
        _ = 2 ^ (n + 1) := by omega
    · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      have h0 : (w.toList.toFinset.filter (· < i)).card ≤ n := by change S.card ≤ n; simp [hempty]
      exact (count_le_two_pow_of_card_filter_lt_le n hw i h0).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))

/-- **Exponential predecessor multiplicity bound**: in any canonical word `w : FreeMonoid α`, each
letter `i : α` occurs at most `2 ^ |{k ∈ supp(w) | k < i}|` times. -/
theorem count_le_two_pow_card_filter_lt {w : FreeMonoid α} (hw : IsCanonicalWord w) (i : α) :
    w.toList.count i ≤ 2 ^ (w.toList.toFinset.filter (· < i)).card :=
  count_le_two_pow_of_card_filter_lt_le _ hw i le_rfl

/-- **Exponential successor multiplicity bound**: in any canonical word `w : FreeMonoid α`, each
letter `i : α` occurs at most `2 ^ |{j ∈ supp(w) | i < j}|` times. -/
theorem count_le_two_pow_card_filter_gt {w : FreeMonoid α} (hw : IsCanonicalWord w) (i : α) :
    w.toList.count i ≤ 2 ^ (w.toList.toFinset.filter (i < ·)).card := by
  let wDual : FreeMonoid αᵒᵈ := FreeMonoid.map OrderDual.toDual w
  have hmap_id :
      FreeMonoid.map (fun d : αᵒᵈ ↦ OrderDual.ofDual (OrderIso.refl αᵒᵈ d)) wDual = w :=
    FreeMonoid.ext (by
      simp only [wDual, FreeMonoid.toList_map, List.map_map]
      rw [show ((fun d : αᵒᵈ ↦ OrderDual.ofDual (OrderIso.refl αᵒᵈ d)) ∘ OrderDual.toDual) = id
        from rfl, List.map_id])
  have hwDual : IsCanonicalWord wDual :=
    (isCanonicalWord_map_orderDual_iff (OrderIso.refl αᵒᵈ) (w := wDual)).mp (hmap_id.symm ▸ hw)
  have hbound := count_le_two_pow_card_filter_lt hwDual (OrderDual.toDual i)
  have hcnt : wDual.toList.count (OrderDual.toDual i) = w.toList.count i := by
    rw [show wDual.toList = w.toList.map OrderDual.toDual from FreeMonoid.toList_map _ _]
    exact count_map_of_injective OrderDual.toDual OrderDual.toDual.injective w.toList i
  let emb : α ↪ αᵒᵈ := ⟨OrderDual.toDual, OrderDual.toDual.injective⟩
  have hcard : (wDual.toList.toFinset.filter (· < OrderDual.toDual i)).card =
      (w.toList.toFinset.filter (i < ·)).card := by
    rw [← Finset.card_map emb]; congr 1; ext d
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_map, emb,
      Function.Embedding.coeFn_mk, wDual, FreeMonoid.toList_map, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨a, ha, had⟩, hlt⟩
      have ha_eq : OrderDual.ofDual d = a := (congr_arg OrderDual.ofDual had).symm
      exact ⟨a, ⟨ha, ha_eq ▸ (hlt : i < OrderDual.ofDual d)⟩, had⟩
    · rintro ⟨a, ⟨ha, hlt⟩, had⟩
      exact ⟨⟨a, ha, had⟩, had ▸ (hlt : OrderDual.toDual a < OrderDual.toDual i)⟩
  rwa [hcnt, hcard] at hbound

/-- If the strict predecessor set `Set.Iio i = {k : α | k < i}` is finite, then `i` occurs at most
`2 ^ |(Set.Iio i)|` times in any canonical word `w : FreeMonoid α`. -/
theorem count_le_two_pow_toFinset_Iio {w : FreeMonoid α} (hw : IsCanonicalWord w) {i : α}
    (hi : (Set.Iio i).Finite) : w.toList.count i ≤ 2 ^ hi.toFinset.card :=
  (count_le_two_pow_card_filter_lt hw i).trans (Nat.pow_le_pow_right (by omega)
    (Finset.card_le_card fun _ hk ↦ hi.mem_toFinset.mpr (Finset.mem_filter.mp hk).2))

/-- If the strict successor set `Set.Ioi i = {j : α | i < j}` is finite, then `i` occurs at most
`2 ^ |(Set.Ioi i)|` times in any canonical word `w : FreeMonoid α`. -/
theorem count_le_two_pow_toFinset_Ioi {w : FreeMonoid α} (hw : IsCanonicalWord w) {i : α}
    (hi : (Set.Ioi i).Finite) : w.toList.count i ≤ 2 ^ hi.toFinset.card :=
  (count_le_two_pow_card_filter_gt hw i).trans (Nat.pow_le_pow_right (by omega)
    (Finset.card_le_card fun _ hj ↦ hi.mem_toFinset.mpr (Finset.mem_filter.mp hj).2))

/-- If `M : α` is greater than or equal to every letter occurring in a canonical word
`w : FreeMonoid α`, then `M` occurs at most once in `w`. -/
theorem count_eq_zero_or_one_of_forall_ge {w : FreeMonoid α} (hw : IsCanonicalWord w) {M : α}
    (hM : ∀ a ∈ w.toList, a ≤ M) : w.toList.count M ≤ 1 := by
  have hempty : w.toList.toFinset.filter (M < ·) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦
      not_lt_of_ge (hM a (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1))
        (Finset.mem_filter.mp ha).2
  simpa only [hempty, Finset.card_empty, pow_zero] using count_le_two_pow_card_filter_gt hw M

/-- When `α` has a least element `⊥`, `⊥` occurs at most once in any canonical word
`w : FreeMonoid α`. -/
theorem count_bot_le_one [OrderBot α] {w : FreeMonoid α} (hw : IsCanonicalWord w) :
    w.toList.count (⊥ : α) ≤ 1 :=
  count_eq_zero_or_one_of_forall_le hw fun _ _ ↦ bot_le

/-- When `α` has a greatest element `⊤`, `⊤` occurs at most once in any canonical word
`w : FreeMonoid α`. -/
theorem count_top_le_one [OrderTop α] {w : FreeMonoid α} (hw : IsCanonicalWord w) :
    w.toList.count (⊤ : α) ≤ 1 :=
  count_eq_zero_or_one_of_forall_ge hw fun _ _ ↦ le_top

private def listsLeLength (s : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => listsLeLength s n ∪ s.biUnion fun a ↦ (listsLeLength s n).image (a :: ·)

private lemma mem_listsLeLength {s : Finset α} (hs : ∀ a : α, a ∈ s) :
    ∀ (n : ℕ) (L : List α), L.length ≤ n → L ∈ listsLeLength s n
  | 0, _, h => Finset.mem_singleton.mpr (List.length_eq_zero_iff.mp (Nat.le_zero.mp h))
  | n + 1, [], _ => Finset.mem_union.mpr (Or.inl (mem_listsLeLength hs n [] (Nat.zero_le n)))
  | n + 1, a :: tl, h => Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨a, hs a, Finset.mem_image.mpr
        ⟨tl, mem_listsLeLength hs n tl (Nat.le_of_succ_le_succ h), rfl⟩⟩))
end LetterBounds

/-! ### Section 2: Finite-Alphabet Bounds, Finiteness, and Low-Rank Cardinalities -/

section FintypeBounds
variable {α : Type u} [LinearOrder α] [Fintype α]

/-- Over a finite linearly ordered alphabet `α`, each letter `i` occurs at most
`2 ^ |{k : α | k < i}|` times in any canonical word `w`. -/
theorem count_le_two_pow_card_lt {w : FreeMonoid α} (hw : IsCanonicalWord w) (i : α) :
    w.toList.count i ≤ 2 ^ (Finset.univ.filter (· < i)).card :=
  (count_le_two_pow_card_filter_lt hw i).trans (Nat.pow_le_pow_right (by omega)
    (Finset.card_le_card fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2⟩))

/-- Over a finite linearly ordered alphabet `α`, each letter `i` occurs at most
`2 ^ |{j : α | i < j}|` times in any canonical word `w`. -/
theorem count_le_two_pow_card_gt {w : FreeMonoid α} (hw : IsCanonicalWord w) (i : α) :
    w.toList.count i ≤ 2 ^ (Finset.univ.filter (i < ·)).card :=
  (count_le_two_pow_card_filter_gt hw i).trans (Nat.pow_le_pow_right (by omega)
    (Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩))

/-- Over a finite linearly ordered alphabet `α`, each letter `i` occurs at most
`2 ^ min (|{k | k < i}|) (|{j | i < j}|)` times in any canonical word `w`. -/
theorem count_le_two_pow_min_card {w : FreeMonoid α} (hw : IsCanonicalWord w) (i : α) :
    w.toList.count i ≤
      2 ^ min (Finset.univ.filter (· < i)).card (Finset.univ.filter (i < ·)).card := by
  rcases le_total (Finset.univ.filter (· < i)).card (Finset.univ.filter (i < ·)).card with h | h
  · rw [min_eq_left h]; exact count_le_two_pow_card_lt hw i
  · rw [min_eq_right h]; exact count_le_two_pow_card_gt hw i

private lemma list_length_eq_sum_count (L : List α) : L.length = ∑ i : α, L.count i := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have hcnt : ∀ i : α, (a :: tl).count i = tl.count i + (if i = a then 1 else 0) := fun i ↦ by
      by_cases hia : i = a
      · subst hia; simp
      · simp [Ne.symm hia, hia]
    simp only [List.length_cons, ih, hcnt, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]

/-- Uniform length bound on canonical words over a finite linearly ordered alphabet `α`. -/
theorem length_le_sum_two_pow_min {w : FreeMonoid α} (hw : IsCanonicalWord w) :
    w.toList.length ≤
      ∑ i : α, 2 ^ min (Finset.univ.filter (· < i)).card (Finset.univ.filter (i < ·)).card := by
  rw [list_length_eq_sum_count]
  exact Finset.sum_le_sum fun i _ ↦ count_le_two_pow_min_card hw i
end FintypeBounds
/-- For any finite linearly ordered alphabet `α`, the subtype of canonical words is finite. -/
theorem finite_canonicalSubtype {α : Type u} [LinearOrder α] [Finite α] :
    Finite {w : FreeMonoid α // IsCanonicalWord w} := by
  cases nonempty_fintype α; classical
  let B := ∑ i : α, 2 ^ min (Finset.univ.filter (· < i)).card (Finset.univ.filter (i < ·)).card
  let words : Finset (FreeMonoid α) := (listsLeLength (Finset.univ : Finset α) B).map
    ⟨FreeMonoid.ofList, fun _ _ h ↦ congr_arg FreeMonoid.toList h⟩
  let ft : Fintype {w : FreeMonoid α // IsCanonicalWord w} :=
    ⟨words.subtype IsCanonicalWord, fun w ↦ Finset.mem_subtype.mpr
      (Finset.mem_map.mpr ⟨w.val.toList,
        mem_listsLeLength Finset.mem_univ B w.val.toList (length_le_sum_two_pow_min w.property),
        FreeMonoid.ofList_toList w.val⟩)⟩
  exact @Finite.of_fintype _ ft

/-- `Fintype` instance on the subtype `{w : FreeMonoid α // IsCanonicalWord w}` of canonical words
over a finite linearly ordered alphabet `α`. -/
noncomputable instance instFintypeCanonicalSubtype {α : Type u} [LinearOrder α] [Fintype α] :
    Fintype {w : FreeMonoid α // IsCanonicalWord w} :=
  @Fintype.ofFinite _ (@finite_canonicalSubtype α _ (Finite.of_fintype α))

/-- **Finiteness of `KiselmanMonoid α`** for any finite linearly ordered alphabet `α`. -/
noncomputable instance instFintype {α : Type u} [LinearOrder α] [Fintype α] :
    Fintype (KiselmanMonoid α) :=
  Fintype.ofEquiv {w : FreeMonoid α // IsCanonicalWord w} canonicalEquiv

/-- The cardinality of `KiselmanMonoid α` equals the number of canonical words over `α`. -/
theorem card_eq_card_canonical (α : Type u) [LinearOrder α] [Fintype α] :
    Fintype.card (KiselmanMonoid α) =
      Fintype.card {w : FreeMonoid α // IsCanonicalWord (α := α) w} :=
  (Fintype.card_congr canonicalEquiv).symm

/-- `Finite` instance on `KiselmanMonoid α` for any finite linearly ordered alphabet `α`. -/
@[expose] instance instFinite {α : Type u} [LinearOrder α] [Finite α] :
    Finite (KiselmanMonoid α) :=
  @Finite.of_equiv _ _ finite_canonicalSubtype canonicalEquiv
section FinBounds
private lemma card_filter_lt_fin {n : ℕ} (i : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter (· < i)).card = (i : ℕ) := by
  let emb : Fin (i : ℕ) ↪ Fin n :=
    ⟨fun k ↦ ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  have himg : (Finset.univ : Finset (Fin (i : ℕ))).map emb =
      (Finset.univ : Finset (Fin n)).filter (· < i) := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, emb, Fin.lt_def]
    exact ⟨fun ⟨k, hkx⟩ ↦ hkx ▸ k.isLt, fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩⟩
  rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_gt_fin {n : ℕ} (i : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter (i < ·)).card = n - 1 - (i : ℕ) := by
  let revEmb : Fin n ↪ Fin n := ⟨Fin.rev, Fin.rev_injective⟩
  have himg : ((Finset.univ : Finset (Fin n)).filter (i < ·)).map revEmb =
      (Finset.univ : Finset (Fin n)).filter (· < i.rev) := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, revEmb,
      Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨a, hai, hax⟩ ↦ hax ▸ Fin.rev_lt_rev.mpr hai, fun hx ↦ ⟨x.rev, ?_, x.rev_rev⟩⟩
    simpa only [Fin.rev_rev] using (Fin.rev_lt_rev.mpr hx : i.rev.rev < x.rev)
  rw [← Finset.card_map revEmb, himg, card_filter_lt_fin, Fin.val_rev]; omega

/-- On `FreeMonoid (Fin n)`, each letter `i : Fin n` occurs at most `2 ^ (i : ℕ)` times in any
canonical word `w`. -/
theorem count_le_two_pow_val {n : ℕ} {w : FreeMonoid (Fin n)} (hw : IsCanonicalWord w)
    (i : Fin n) : w.toList.count i ≤ 2 ^ (i : ℕ) := by
  simpa only [card_filter_lt_fin] using count_le_two_pow_card_lt hw i

/-- On `FreeMonoid (Fin n)`, each letter `i : Fin n` occurs at most `2 ^ (n - 1 - (i : ℕ))` times
in any canonical word `w`. -/
theorem count_le_two_pow_sub {n : ℕ} {w : FreeMonoid (Fin n)} (hw : IsCanonicalWord w)
    (i : Fin n) : w.toList.count i ≤ 2 ^ (n - 1 - (i : ℕ)) := by
  simpa only [card_filter_gt_fin] using count_le_two_pow_card_gt hw i

/-- Combined rank-`n` letter-multiplicity bound `count i ≤ 2 ^ min i (n - 1 - i)` for canonical
words in `FreeMonoid (Fin n)`. -/
theorem count_le_two_pow_min_fin {n : ℕ} {w : FreeMonoid (Fin n)} (hw : IsCanonicalWord w)
    (i : Fin n) : w.toList.count i ≤ 2 ^ min (i : ℕ) (n - 1 - (i : ℕ)) := by
  simpa only [card_filter_lt_fin, card_filter_gt_fin] using count_le_two_pow_min_card hw i
end FinBounds

section LowRank
/-- Over an empty alphabet `α`, `KiselmanMonoid α` is trivial with unique element `1`. -/
instance instUniqueOfIsEmpty {α : Type u} [LinearOrder α] [IsEmpty α] :
    Unique (KiselmanMonoid α) where
  default := 1
  uniq x := by
    induction x with | _ w =>
    rw [show w = 1 from FreeMonoid.ext (List.eq_nil_iff_forall_not_mem.mpr fun a _ ↦ isEmptyElim a),
      map_one]

/-- Exact cardinality `|K_0| = 1` of the rank-`0` Kiselman monoid `KiselmanMonoid (Fin 0)`. -/
theorem card_fin_zero : Fintype.card (KiselmanMonoid (Fin 0)) = 1 := Fintype.card_unique

/-- On `FreeMonoid (Fin 1)`, the canonical words are precisely `1` and `FreeMonoid.of 0`. -/
theorem isCanonicalWord_fin_one_iff {w : FreeMonoid (Fin 1)} :
    IsCanonicalWord w ↔ w = 1 ∨ w = FreeMonoid.of 0 := by
  refine ⟨fun hw ↦ ?_, by rintro (rfl | rfl); exacts [isCanonicalWord_one, isCanonicalWord_of 0]⟩
  have hcnt : w.toList.count (0 : Fin 1) ≤ 1 := by simpa using count_le_two_pow_val hw 0
  rcases hx : w.toList with _ | ⟨a, _ | ⟨b, tl⟩⟩
  · exact Or.inl (FreeMonoid.ext hx)
  · rw [Fin.eq_zero a] at hx; exact Or.inr (FreeMonoid.ext hx)
  · rw [Fin.eq_zero a, Fin.eq_zero b] at hx; rw [hx] at hcnt
    simp only [List.count_cons_self] at hcnt; omega

/-- Explicit enumeration `K_1 = {1, of 0}` of `KiselmanMonoid (Fin 1)`. -/
theorem univ_fin_one : (Set.univ : Set (KiselmanMonoid (Fin 1))) = {1, of 0} := by
  ext x; simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
  rcases isCanonicalWord_fin_one_iff.mp (isCanonicalWord_toCanonicalWord x) with h | h
  · left; rw [← mk_toCanonicalWord x, h, map_one]
  · right; rw [← mk_toCanonicalWord x, h, mk_of]

/-- Exact cardinality `|K_1| = 2` of the rank-`1` Kiselman monoid `KiselmanMonoid (Fin 1)`. -/
@[simp] theorem card_fin_one : Fintype.card (KiselmanMonoid (Fin 1)) = 2 := by
  classical
  have huniv : (Finset.univ : Finset (KiselmanMonoid (Fin 1))) = {1, of 0} := by
    ext x
    have hx : x ∈ (Set.univ : Set (KiselmanMonoid (Fin 1))) := trivial
    rw [univ_fin_one] at hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simpa only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff] using hx
  have hne : (1 : KiselmanMonoid (Fin 1)) ≠ of 0 := fun h ↦ by
    have hc := congr_arg content h
    simp only [content_one, content_of] at hc
    exact (Finset.singleton_nonempty (0 : Fin 1)).ne_empty hc.symm
  rw [← Finset.card_univ, huniv]; simp [hne]

/-- On `FreeMonoid (Fin 2)`, a word is canonical if and only if it has no repeated letters. -/
theorem isCanonicalWord_fin_two_iff {w : FreeMonoid (Fin 2)} :
    IsCanonicalWord w ↔ w.toList.Nodup := by
  refine ⟨fun hw ↦ List.nodup_iff_count_le_one.mpr fun i ↦ ?_, isCanonicalWord_of_nodup⟩
  rcases i with ⟨_ | _ | k, hk⟩
  · exact count_le_two_pow_val hw ⟨0, hk⟩
  · exact count_le_two_pow_sub hw ⟨1, hk⟩
  · omega

private lemma nodup_list_fin_two {L : List (Fin 2)} (hL : L.Nodup) :
    L = [] ∨ L = [0] ∨ L = [1] ∨ L = [0, 1] ∨ L = [1, 0] := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
  · exact Or.inl rfl
  · rcases a with ⟨_ | _ | k, hk⟩
    exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), by omega]
  · have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hL).1 (List.mem_singleton.mpr h)
    rcases a with ⟨_ | _ | ka, hka⟩ <;> rcases b with ⟨_ | _ | kb, hkb⟩ <;> try omega
    exacts [Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inr rfl)))]
  · exfalso
    rcases List.nodup_cons.mp hL with ⟨hna, hL₁⟩; rcases List.nodup_cons.mp hL₁ with ⟨hnb, _⟩
    have : a.val ≠ b.val := Fin.val_ne_of_ne fun h ↦ hna (List.mem_cons.mpr (Or.inl h))
    have : a.val ≠ c.val :=
      Fin.val_ne_of_ne fun h ↦ hna (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h))))
    have : b.val ≠ c.val := Fin.val_ne_of_ne fun h ↦ hnb (List.mem_cons.mpr (Or.inl h)); omega

/-- Explicit enumeration `K_2 = {1, of 0, of 1, of 0 * of 1, of 1 * of 0}` of
`KiselmanMonoid (Fin 2)`. -/
theorem univ_fin_two :
    (Set.univ : Set (KiselmanMonoid (Fin 2))) = {1, of 0, of 1, of 0 * of 1, of 1 * of 0} := by
  ext x; simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
  rcases nodup_list_fin_two (isCanonicalWord_fin_two_iff.mp (isCanonicalWord_toCanonicalWord x))
    with h | h | h | h | h
  · left; rw [← mk_toCanonicalWord x, show x.toCanonicalWord = 1 from FreeMonoid.ext h, map_one]
  · right; left
    rw [← mk_toCanonicalWord x, show x.toCanonicalWord = FreeMonoid.of 0 from FreeMonoid.ext h,
      mk_of]
  · right; right; left
    rw [← mk_toCanonicalWord x, show x.toCanonicalWord = FreeMonoid.of 1 from FreeMonoid.ext h,
      mk_of]
  · right; right; right; left
    rw [← mk_toCanonicalWord x,
      show x.toCanonicalWord = FreeMonoid.of 0 * FreeMonoid.of 1 from FreeMonoid.ext h,
      map_mul, mk_of, mk_of]
  · right; right; right; right
    rw [← mk_toCanonicalWord x,
      show x.toCanonicalWord = FreeMonoid.of 1 * FreeMonoid.of 0 from FreeMonoid.ext h,
      map_mul, mk_of, mk_of]

/-- Exact cardinality `|K_2| = 5` of the rank-`2` Kiselman monoid `KiselmanMonoid (Fin 2)`. -/
@[simp] theorem card_fin_two : Fintype.card (KiselmanMonoid (Fin 2)) = 5 := by
  classical
  have huniv : (Finset.univ : Finset (KiselmanMonoid (Fin 2))) =
      {1, of 0, of 1, of 0 * of 1, of 1 * of 0} := by
    ext x; have hx : x ∈ (Set.univ : Set (KiselmanMonoid (Fin 2))) := trivial
    rw [univ_fin_two] at hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simpa only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff] using hx
  rw [← Finset.card_univ, huniv]
  have hcw : ∀ (w : FreeMonoid (Fin 2)),
      w.toList.Nodup → (mk w).toCanonicalWord.toList = w.toList :=
    fun w hw ↦ by rw [toCanonicalWord_mk, (isCanonicalWord_fin_two_iff.mpr hw).can_eq_self]
  have h0 : (1 : KiselmanMonoid (Fin 2)).toCanonicalWord.toList = [] := by
    rw [toCanonicalWord_one]; rfl
  have h1 : (of (0 : Fin 2)).toCanonicalWord.toList = [0] := by rw [toCanonicalWord_of]; rfl
  have h2 : (of (1 : Fin 2)).toCanonicalWord.toList = [1] := by rw [toCanonicalWord_of]; rfl
  have h3 : (of (0 : Fin 2) * of 1).toCanonicalWord.toList = [0, 1] := by
    rw [← mk_of, ← mk_of, ← map_mul]; exact hcw (FreeMonoid.of 0 * FreeMonoid.of 1) (by decide)
  have h4 : (of (1 : Fin 2) * of 0).toCanonicalWord.toList = [1, 0] := by
    rw [← mk_of, ← mk_of, ← map_mul]; exact hcw (FreeMonoid.of 1 * FreeMonoid.of 0) (by decide)
  have ne_l {x y : KiselmanMonoid (Fin 2)}
      (h : x.toCanonicalWord.toList ≠ y.toCanonicalWord.toList) : x ≠ y := fun hxy ↦ h (by rw [hxy])
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]; exact ne_l (by rw [h3, h4]; decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_l (by rw [h2, h3]; decide), ne_l (by rw [h2, h4]; decide)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_l (by rw [h1, h2]; decide), ne_l (by rw [h1, h3]; decide),
      ne_l (by rw [h1, h4]; decide)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_l (by rw [h0, h1]; decide), ne_l (by rw [h0, h2]; decide),
      ne_l (by rw [h0, h3]; decide), ne_l (by rw [h0, h4]; decide)⟩
end LowRank

/-! ### Section 3: Extremal-Letter Prefix Preservation & Cancellation Injectivity -/

section PrefixPreservation
variable {α : Type u} [LinearOrder α]

private lemma step_mul_of_mul_of_forall_gt {m : α} {w u' v : FreeMonoid α}
    (hw : IsCanonicalWord w) (hwm : ∀ a ∈ w.toList, m < a) (hum : ∀ a ∈ u'.toList, m < a)
    (hstep : Step α (w * FreeMonoid.of m * u') v) :
    ∃ u'' : FreeMonoid α, u''.toList <+ u'.toList ∧ v = w * FreeMonoid.of m * u'' := by
  rw [step_iff] at hstep
  rcases hstep with ⟨i, p, s, q, heq, hbranch⟩
  have hL : w.toList ++ m :: u'.toList = p.toList ++ i :: (s.toList ++ i :: q.toList) := by
    simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append,
      List.append_assoc] using congr_arg FreeMonoid.toList heq
  have hcnt_m : (w.toList ++ m :: u'.toList).count m = 1 := by
    have hw0 : w.toList.count m = 0 := List.count_eq_zero.mpr fun hm ↦ lt_irrefl m (hwm m hm)
    have hu0 : u'.toList.count m = 0 := List.count_eq_zero.mpr fun hm ↦ lt_irrefl m (hum m hm)
    simp [hw0, hu0]
  have hmi_ne : m ≠ i := by
    rintro rfl
    have hcnt2 : 2 ≤ (p.toList ++ m :: (s.toList ++ m :: q.toList)).count m := by
      simp only [List.count_append, List.count_cons_self]; omega
    rw [← hL, hcnt_m] at hcnt2; omega
  have hmi : m < i := by
    have hi_mem : i ∈ w.toList ++ m :: u'.toList := hL ▸ List.mem_append_right _ List.mem_cons_self
    rcases List.mem_append.mp hi_mem with hiw | hiu
    · exact hwm i hiw
    · exact (List.mem_cons.mp hiu).elim (fun him ↦ absurd him.symm hmi_ne) (hum i)
  rcases le_or_gt w.toList.length p.toList.length with hle | hlt
  · rcases append_eq_append_split hL hle with ⟨_ | ⟨c, mid'⟩, hpL, hmu⟩
    · simp only [List.nil_append, List.cons.injEq] at hmu; exact absurd hmu.1 hmi_ne
    · simp only [List.cons_append, List.cons.injEq] at hmu
      rcases hmu with ⟨hmc, hu'L⟩; subst c
      let p' := FreeMonoid.ofList mid'
      have hp_eq : p = w * FreeMonoid.of m * p' := FreeMonoid.ext (by
        simpa only [p', FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_ofList,
          List.cons_append, List.nil_append, List.append_assoc] using hpL)
      have hu'_eq : u' = p' * (FreeMonoid.of i * s * FreeMonoid.of i) * q :=
        FreeMonoid.ext (by
          simpa only [p', FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_of,
            List.cons_append, List.nil_append, List.append_assoc] using hu'L)
      rcases hbranch with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
      · exact ⟨p' * (FreeMonoid.of i * s) * q,
          sublist_of_step (step_iff.mpr ⟨i, p', s, q, hu'_eq, Or.inl ⟨hs, rfl⟩⟩),
          by simp only [hp_eq, mul_assoc]⟩
      · exact ⟨p' * (s * FreeMonoid.of i) * q,
          sublist_of_step (step_iff.mpr ⟨i, p', s, q, hu'_eq, Or.inr ⟨hs, rfl⟩⟩),
          by simp only [hp_eq, mul_assoc]⟩
  · rcases append_eq_append_split hL.symm (Nat.le_of_lt hlt) with ⟨_ | ⟨c, mid'⟩, hwL, his⟩
    · rw [List.append_nil] at hwL; rw [hwL] at hlt; exact absurd hlt (lt_irrefl _)
    · simp only [List.cons_append, List.cons.injEq] at his
      rcases his with ⟨hic, hsm⟩; subst c
      rcases le_or_gt mid'.length s.toList.length with hs_ge | hs_lt
      · rcases append_eq_append_split hsm.symm hs_ge with ⟨_ | ⟨d, tail'⟩, hsL, hmu⟩
        · simp only [List.nil_append, List.cons.injEq] at hmu; exact absurd hmu.1 hmi_ne
        · simp only [List.cons_append, List.cons.injEq] at hmu
          rcases hmu with ⟨hmd, hu'L⟩; subst d
          rcases hbranch with ⟨_, rfl⟩ | ⟨hs_gt, _⟩
          · refine ⟨FreeMonoid.ofList (tail' ++ q.toList), ?_, FreeMonoid.ext ?_⟩
            · rw [FreeMonoid.toList_ofList, hu'L]
              exact List.Sublist.append_left (List.sublist_cons_self i q.toList) tail'
            · simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of,
                hsL, hwL, List.cons_append, List.nil_append, List.append_assoc]
          · exact absurd (hs_gt m (hsL ▸ List.mem_append_right _ List.mem_cons_self))
              (not_lt_of_gt hmi)
      · rcases append_eq_append_split hsm (Nat.le_of_lt hs_lt) with ⟨_ | ⟨e, rem'⟩, hmidL, hiq⟩
        · rw [List.append_nil] at hmidL; rw [hmidL] at hs_lt; exact absurd hs_lt (lt_irrefl _)
        · simp only [List.cons_append, List.cons.injEq] at hiq
          rcases hiq with ⟨hie, _⟩; subst e
          have hw_fac : w = p * (FreeMonoid.of i * s * FreeMonoid.of i) * FreeMonoid.ofList rem' :=
            FreeMonoid.ext (by
              simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_ofList,
                hmidL, List.cons_append, List.nil_append, List.append_assoc] using hwL)
          rcases isCanonicalWord_iff.mp hw i p s (FreeMonoid.ofList rem') hw_fac with
            ⟨⟨j, hj, hij⟩, ⟨k, hk, hki⟩⟩
          exact hbranch.elim (fun h ↦ absurd (h.1 j hj) (not_lt_of_gt hij))
            (fun h ↦ absurd (h.1 k hk) (not_lt_of_gt hki))

/-- **Generalized canonical prefix preservation**: if `w : FreeMonoid α` is canonical and every
letter occurring in `w` and in `u` is strictly greater than `m : α`, then
`can (w * FreeMonoid.of m * u) = w * FreeMonoid.of m * u'` for some scattered subword `u'` of
`u`. -/
theorem exists_sublist_can_mul_of_forall_gt {m : α} {w u : FreeMonoid α}
    (hw : IsCanonicalWord w) (hwm : ∀ a ∈ w.toList, m < a) (hum : ∀ a ∈ u.toList, m < a) :
    ∃ u' : FreeMonoid α, u'.toList <+ u.toList ∧
      can (w * FreeMonoid.of m * u) = w * FreeMonoid.of m * u' := by
  have hsteps := stepsTo_can (w * FreeMonoid.of m * u)
  rw [stepsTo_def, PaperLib.FreeMonoid.rewritesTo_iff_reflTransGen] at hsteps
  suffices ∀ z : FreeMonoid α,
      Relation.ReflTransGen (PaperLib.FreeMonoid.RewriteStep (StepRule α))
        (w * FreeMonoid.of m * u) z →
      ∃ u' : FreeMonoid α, u'.toList <+ u.toList ∧ z = w * FreeMonoid.of m * u' from this _ hsteps
  intro z hz
  induction hz with
  | refl => exact ⟨u, List.Sublist.refl _, rfl⟩
  | tail _ hs ih =>
    rw [← step_def] at hs
    rcases ih with ⟨u₁, hu₁, rfl⟩
    rcases step_mul_of_mul_of_forall_gt hw hwm (fun a ha ↦ hum a (hu₁.subset ha)) hs with
      ⟨u₂, hu₂, rfl⟩
    exact ⟨u₂, hu₂.trans hu₁, rfl⟩

/-- **Least-letter canonical prefix preservation**: when `α` has a least element `⊥`, for any
canonical word `w` avoiding `⊥` and any word `u` avoiding `⊥`,
`can (w * FreeMonoid.of ⊥ * u) = w * FreeMonoid.of ⊥ * u'` for some scattered subword `u'` of
`u`. -/
theorem exists_sublist_can_mul_bot_mul [OrderBot α] {w u : FreeMonoid α}
    (hw : IsCanonicalWord w) (hw_bot : (⊥ : α) ∉ w.toList) (hu_bot : (⊥ : α) ∉ u.toList) :
    ∃ u' : FreeMonoid α, u'.toList <+ u.toList ∧
      can (w * FreeMonoid.of ⊥ * u) = w * FreeMonoid.of ⊥ * u' :=
  exists_sublist_can_mul_of_forall_gt hw
    (fun _ ha ↦ bot_lt_iff_ne_bot.mpr fun hab ↦ hw_bot (hab ▸ ha))
    (fun _ ha ↦ bot_lt_iff_ne_bot.mpr fun hab ↦ hu_bot (hab ▸ ha))

/-- **Least-letter canonical prefix extraction**: if `w : FreeMonoid α` is canonical, `u`, `v₁`,
and `v₂` avoid `⊥`, and `can (w * u) = v₁ * FreeMonoid.of ⊥ * v₂`, then
`w = v₁ * FreeMonoid.of ⊥ * v'` for some word `v'` avoiding `⊥`. -/
theorem exists_eq_mul_bot_mul_of_can_mul_eq [OrderBot α] {w u v₁ v₂ : FreeMonoid α}
    (hw : IsCanonicalWord w) (hu : (⊥ : α) ∉ u.toList)
    (hv₁ : (⊥ : α) ∉ v₁.toList) (hv₂ : (⊥ : α) ∉ v₂.toList)
    (hcan : can (w * u) = v₁ * FreeMonoid.of ⊥ * v₂) :
    ∃ v' : FreeMonoid α, (⊥ : α) ∉ v'.toList ∧ w = v₁ * FreeMonoid.of ⊥ * v' := by
  have hbot_can : (⊥ : α) ∈ (can (w * u)).toList := by
    rw [hcan]; simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]
  have hbot_w : (⊥ : α) ∈ w.toList := by
    have hwu := mem_can_toList_iff.mp hbot_can
    rw [FreeMonoid.toList_mul, List.mem_append] at hwu; exact hwu.resolve_right hu
  rcases exists_mul_of_mul_of_mem_of_count_le_one hbot_w (count_bot_le_one hw) with
    ⟨w₁, w₂, rfl, hw₁_bot, hw₂_bot⟩
  have hw₂u_bot : (⊥ : α) ∉ (w₂ * u).toList := by
    rw [FreeMonoid.toList_mul, List.mem_append]; exact fun h ↦ h.elim hw₂_bot hu
  rcases exists_sublist_can_mul_bot_mul hw.of_mul_left.of_mul_left hw₁_bot hw₂u_bot with
    ⟨u', _, hcan'⟩
  have hcan_assoc : can (w₁ * FreeMonoid.of ⊥ * (w₂ * u)) = v₁ * FreeMonoid.of ⊥ * v₂ := by
    simpa only [mul_assoc] using hcan
  have hL : v₁.toList ++ (⊥ : α) :: v₂.toList = w₁.toList ++ (⊥ : α) :: u'.toList := by
    simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append,
      List.append_assoc] using congr_arg FreeMonoid.toList (hcan_assoc.symm.trans hcan')
  exact ⟨w₂, hw₂_bot, by rw [FreeMonoid.ext (eq_of_append_cons_eq_of_not_mem hv₁ hv₂ hL)]⟩

end PrefixPreservation

section CancellationInjectivity
variable {α : Type u} [LinearOrder α] [OrderBot α]

private def HasLeftDelPrefix (i : α) (z : FreeMonoid α) : Prop :=
  ∃ z₀ z' : FreeMonoid α, z = z₀ * FreeMonoid.of i * z' ∧ ∀ a ∈ z₀.toList, i < a

private lemma isCanonicalWord_mul_bot_mul_of_cross {A B : FreeMonoid α}
    (hA : IsCanonicalWord A) (hB : IsCanonicalWord B)
    (hA_bot : (⊥ : α) ∉ A.toList) (hB_bot : (⊥ : α) ∉ B.toList)
    (hcross : ∀ (r : α) (p s₁ s₂ q : FreeMonoid α),
      A = p * FreeMonoid.of r * s₁ → B = s₂ * FreeMonoid.of r * q →
      ∃ j ∈ (s₁ * s₂).toList, r < j) :
    IsCanonicalWord (A * FreeMonoid.of ⊥ * B) := by
  rw [isCanonicalWord_iff]; intro r p s q heq
  have hL : A.toList ++ (⊥ : α) :: B.toList = p.toList ++ r :: (s.toList ++ r :: q.toList) := by
    simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append,
      List.append_assoc] using congr_arg FreeMonoid.toList heq
  rcases le_or_gt A.toList.length p.toList.length with hle | hlt
  · rcases append_eq_append_split hL hle with ⟨_ | ⟨c, mid'⟩, _, hbotB⟩
    · simp only [List.nil_append, List.cons.injEq] at hbotB
      exact absurd (hbotB.1 ▸ hbotB.2 ▸ List.mem_append_right _ List.mem_cons_self) hB_bot
    · simp only [List.cons_append, List.cons.injEq] at hbotB
      have hB_eq : B = FreeMonoid.ofList mid' * (FreeMonoid.of r * s * FreeMonoid.of r) * q :=
        FreeMonoid.ext (by
          simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_of,
            List.cons_append, List.nil_append, List.append_assoc] using hbotB.2)
      exact isCanonicalWord_iff.mp hB r (FreeMonoid.ofList mid') s q hB_eq
  · rcases append_eq_append_split hL.symm (Nat.le_of_lt hlt) with ⟨_ | ⟨c, mid'⟩, hAL, hrs⟩
    · rw [List.append_nil] at hAL; rw [hAL] at hlt; exact absurd hlt (lt_irrefl _)
    · simp only [List.cons_append, List.cons.injEq] at hrs
      rcases hrs with ⟨hrc, hsm⟩; subst c
      rcases le_or_gt mid'.length s.toList.length with hs_ge | hs_lt
      · rcases append_eq_append_split hsm.symm hs_ge with ⟨_ | ⟨d, s₂L⟩, hsL, hbotB⟩
        · simp only [List.nil_append, List.cons.injEq] at hbotB
          exact absurd (hbotB.1 ▸ hAL ▸ List.mem_append_right _ List.mem_cons_self) hA_bot
        · simp only [List.cons_append, List.cons.injEq] at hbotB
          rcases hbotB with ⟨hbd, hBL⟩; subst d
          have hA_eq : A = p * FreeMonoid.of r * FreeMonoid.ofList mid' := FreeMonoid.ext (by
            simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_ofList,
              List.cons_append, List.nil_append, List.append_assoc] using hAL)
          have hB_eq : B = FreeMonoid.ofList s₂L * FreeMonoid.of r * q := FreeMonoid.ext (by
            simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_of,
              List.cons_append, List.nil_append, List.append_assoc] using hBL)
          rcases hcross r p (FreeMonoid.ofList mid') (FreeMonoid.ofList s₂L) q hA_eq hB_eq with
            ⟨j, hj, hrj⟩
          rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList,
            List.mem_append] at hj
          have hj_s : j ∈ s.toList := hsL ▸ hj.elim (List.mem_append_left _)
            (fun h₂ ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h₂))
          have hrA : r ∈ A.toList := hAL ▸ List.mem_append_right _ List.mem_cons_self
          exact ⟨⟨j, hj_s, hrj⟩, ⟨⊥, hsL ▸ List.mem_append_right _ List.mem_cons_self,
            bot_lt_iff_ne_bot.mpr fun hrb ↦ hA_bot (hrb ▸ hrA)⟩⟩
      · rcases append_eq_append_split hsm (Nat.le_of_lt hs_lt) with ⟨_ | ⟨e, rem'⟩, hmidL, hrq⟩
        · rw [List.append_nil] at hmidL; rw [hmidL] at hs_lt; exact absurd hs_lt (lt_irrefl _)
        · simp only [List.cons_append, List.cons.injEq] at hrq
          rcases hrq with ⟨hre, _⟩; subst e
          have hA_eq : A = p * (FreeMonoid.of r * s * FreeMonoid.of r) * FreeMonoid.ofList rem' :=
            FreeMonoid.ext (by
              simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_ofList,
                hmidL, List.cons_append, List.nil_append, List.append_assoc] using hAL)
          exact isCanonicalWord_iff.mp hA r p s (FreeMonoid.ofList rem') hA_eq

private lemma can_of_mul_and_head_of_hasLeftDelPrefix {i : α} {z : FreeMonoid α}
    (hz : IsCanonicalWord z) (hiz : IsCanonicalWord (FreeMonoid.of i * FreeMonoid.of ⊥ * z))
    (hdel : HasLeftDelPrefix i z) :
    can (FreeMonoid.of i * z) = z ∧ (can (FreeMonoid.of i * z)).toList.head? ≠ some i := by
  rcases hdel with ⟨z₀, z', rfl, hz₀⟩
  have hstep : Step α (FreeMonoid.of i * (z₀ * FreeMonoid.of i * z'))
      (z₀ * FreeMonoid.of i * z') :=
    step_iff_rightStep_or_leftStep.mpr (Or.inr (leftStep_iff.mpr
      ⟨i, 1, z₀, z', hz₀, by simp only [one_mul, mul_assoc], by simp only [one_mul, mul_assoc]⟩))
  have hcan : can (FreeMonoid.of i * (z₀ * FreeMonoid.of i * z')) = z₀ * FreeMonoid.of i * z' :=
    (mk_eq_mk_iff_can_eq.mp (mk_eq_of_step hstep)).trans hz.can_eq_self
  refine ⟨hcan, ?_⟩; rw [hcan]
  have hfac : FreeMonoid.of i * FreeMonoid.of ⊥ * (z₀ * FreeMonoid.of i * z') =
      1 * (FreeMonoid.of i * (FreeMonoid.of ⊥ * z₀) * FreeMonoid.of i) * z' := by
    simp only [one_mul, mul_assoc]
  rcases (isCanonicalWord_iff.mp hiz i 1 (FreeMonoid.of ⊥ * z₀) z' hfac).1 with ⟨j, hj, hij⟩
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.mem_cons] at hj
  have hjz₀ : j ∈ z₀.toList := hj.resolve_left fun hjb ↦ not_lt_bot (hjb ▸ hij)
  rcases hp : z₀.toList with _ | ⟨c, tl⟩
  · rw [hp] at hjz₀; exact absurd hjz₀ List.not_mem_nil
  · simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, hp, List.cons_append,
      List.head?_cons, ne_eq, Option.some.injEq]
    exact ne_of_gt (hz₀ c (hp ▸ List.mem_cons_self))

private lemma isCanonicalWord_of_mul_of_not_hasLeftDelPrefix {i : α} {z : FreeMonoid α}
    (hz : IsCanonicalWord z) (hiz : IsCanonicalWord (FreeMonoid.of i * FreeMonoid.of ⊥ * z))
    (hndel : ¬ HasLeftDelPrefix i z) : IsCanonicalWord (FreeMonoid.of i * z) := by
  rw [isCanonicalWord_iff]; intro r p s q heq
  have hL : i :: z.toList = p.toList ++ r :: (s.toList ++ r :: q.toList) := by
    simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append,
      List.append_assoc] using congr_arg FreeMonoid.toList heq
  rcases hp : p.toList with _ | ⟨c, p'⟩
  · simp only [hp, List.nil_append, List.cons.injEq] at hL
    rcases hL with ⟨hir, hzL⟩; subst r
    rcases first_mem_split i s.toList q.toList with ⟨z₀L, restL, hsplit, hz₀_sub⟩
    have hz_eq : z = FreeMonoid.ofList z₀L * FreeMonoid.of i * FreeMonoid.ofList restL :=
      FreeMonoid.ext (by
        simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_of,
          List.cons_append, List.nil_append, List.append_assoc] using hzL.trans hsplit)
    have hfac : FreeMonoid.of i * FreeMonoid.of ⊥ * z =
        1 * (FreeMonoid.of i * (FreeMonoid.of ⊥ * FreeMonoid.ofList z₀L) * FreeMonoid.of i) *
          FreeMonoid.ofList restL := by simp only [hz_eq, one_mul, mul_assoc]
    rcases (isCanonicalWord_iff.mp hiz i 1 (FreeMonoid.of ⊥ * FreeMonoid.ofList z₀L)
      (FreeMonoid.ofList restL) hfac).1 with ⟨j, hj, hij⟩
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.mem_cons] at hj
    have hjz₀ : j ∈ z₀L := hj.resolve_left fun hjb ↦ not_lt_bot (hjb ▸ hij)
    have hnot_all : ¬ ∀ a ∈ z₀L, i < a := fun hall ↦
      hndel ⟨FreeMonoid.ofList z₀L, FreeMonoid.ofList restL, hz_eq, hall⟩
    push Not at hnot_all; rcases hnot_all with ⟨k, hkz₀, hki⟩
    exact ⟨⟨j, (hz₀_sub j hjz₀).1, hij⟩,
      ⟨k, (hz₀_sub k hkz₀).1, lt_of_le_of_ne hki (hz₀_sub k hkz₀).2⟩⟩
  · simp only [hp, List.cons_append, List.cons.injEq] at hL
    have hz_eq : z = FreeMonoid.ofList p' * (FreeMonoid.of r * s * FreeMonoid.of r) * q :=
      FreeMonoid.ext (by
        simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_of,
          List.cons_append, List.nil_append, List.append_assoc] using hL.2)
    exact isCanonicalWord_iff.mp hz r (FreeMonoid.ofList p') s q hz_eq

private lemma isCanonicalWord_mul_bot_can_of_mul {w' z : FreeMonoid α} {i : α}
    (hw'i : IsCanonicalWord (w' * FreeMonoid.of i)) (hz : IsCanonicalWord z)
    (hw'_bot : (⊥ : α) ∉ w'.toList) (hz_bot : (⊥ : α) ∉ z.toList) (hi_ne : i ≠ ⊥)
    (hw'iz : IsCanonicalWord (w' * FreeMonoid.of i * FreeMonoid.of ⊥ * z)) :
    IsCanonicalWord (w' * FreeMonoid.of ⊥ * can (FreeMonoid.of i * z)) := by
  have hw' := hw'i.of_mul_left
  have hiz : IsCanonicalWord (FreeMonoid.of i * FreeMonoid.of ⊥ * z) :=
    (show IsCanonicalWord (w' * (FreeMonoid.of i * FreeMonoid.of ⊥ * z)) by
      simpa only [mul_assoc] using hw'iz).of_mul_right
  by_cases hdel : HasLeftDelPrefix i z
  · rw [(can_of_mul_and_head_of_hasLeftDelPrefix hz hiz hdel).1]
    rcases hdel with ⟨z₀, z', rfl, hz₀⟩
    refine isCanonicalWord_mul_bot_mul_of_cross hw' hz hw'_bot hz_bot fun r p s₁ s₂ q he₁ he₂ ↦ ?_
    have hfac : w' * FreeMonoid.of i * FreeMonoid.of ⊥ * (z₀ * FreeMonoid.of i * z') =
        p * (FreeMonoid.of r * (s₁ * FreeMonoid.of i * FreeMonoid.of ⊥ * s₂) * FreeMonoid.of r) *
          q := by rw [he₁, he₂]; simp only [mul_assoc]
    rcases (isCanonicalWord_iff.mp hw'iz r p (s₁ * FreeMonoid.of i * FreeMonoid.of ⊥ * s₂) q
      hfac).1 with ⟨j, hj, hrj⟩
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.mem_append,
      List.mem_singleton] at hj ⊢
    rcases hj with ((hjs₁ | hj_i) | hj_bot) | hjs₂
    · exact ⟨j, Or.inl hjs₁, hrj⟩
    · subst j
      have hzL : s₂.toList ++ r :: q.toList = z₀.toList ++ i :: z'.toList := by
        simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append,
          List.append_assoc] using congr_arg FreeMonoid.toList he₂.symm
      rcases lt_trichotomy s₂.toList.length z₀.toList.length with hlt | heq | hgt
      · rcases append_eq_append_split hzL (Nat.le_of_lt hlt) with ⟨_ | ⟨c, mid'⟩, hz₀L, hrq⟩
        · rw [List.append_nil] at hz₀L; rw [hz₀L] at hlt; exact absurd hlt (lt_irrefl _)
        · simp only [List.cons_append, List.cons.injEq] at hrq
          exact absurd (hz₀ r (hz₀L ▸ hrq.1 ▸ List.mem_append_right _ List.mem_cons_self))
            (not_lt_of_gt hrj)
      · have hcons := (List.append_inj hzL heq).2
        simp only [List.cons.injEq] at hcons; exact absurd hcons.1 (ne_of_lt hrj)
      · rcases append_eq_append_split hzL.symm (Nat.le_of_lt hgt) with ⟨_ | ⟨c, mid'⟩, hs₂L, hiz'⟩
        · rw [List.append_nil] at hs₂L; rw [hs₂L] at hgt; exact absurd hgt (lt_irrefl _)
        · simp only [List.cons_append, List.cons.injEq] at hiz'
          exact ⟨i, Or.inr (hs₂L ▸ hiz'.1 ▸ List.mem_append_right _ List.mem_cons_self), hrj⟩
    · subst j; exact absurd hrj not_lt_bot
    · exact ⟨j, Or.inr hjs₂, hrj⟩
  · have hcan_iz := isCanonicalWord_of_mul_of_not_hasLeftDelPrefix hz hiz hdel
    rw [hcan_iz.can_eq_self]
    have hiz_bot : (⊥ : α) ∉ (FreeMonoid.of i * z).toList := by
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.mem_cons, not_or]; exact ⟨hi_ne.symm, hz_bot⟩
    refine isCanonicalWord_mul_bot_mul_of_cross hw' hcan_iz hw'_bot hiz_bot
      fun r p s₁ s₂ q hw'_eq hiz_eq ↦ ?_
    have hizL : i :: z.toList = s₂.toList ++ r :: q.toList := by
      simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append,
        List.append_assoc] using congr_arg FreeMonoid.toList hiz_eq
    rcases hs₂ : s₂.toList with _ | ⟨c, s₂'⟩
    · simp only [hs₂, List.nil_append, List.cons.injEq] at hizL
      rcases hizL with ⟨hir, _⟩; subst r
      have hw'i_eq : w' * FreeMonoid.of i = p * (FreeMonoid.of i * s₁ * FreeMonoid.of i) * 1 := by
        rw [hw'_eq]; simp only [mul_assoc, mul_one]
      rcases (isCanonicalWord_iff.mp hw'i i p s₁ 1 hw'i_eq).1 with ⟨j, hj, hij⟩
      exact ⟨j, by simp [hs₂, hj], hij⟩
    · simp only [hs₂, List.cons_append, List.cons.injEq] at hizL
      rcases hizL with ⟨hic, hzL⟩; subst c
      have hz_eq : z = FreeMonoid.ofList s₂' * FreeMonoid.of r * q := FreeMonoid.ext (by
        simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_of,
          List.cons_append, List.nil_append, List.append_assoc] using hzL)
      have hfac : w' * FreeMonoid.of i * FreeMonoid.of ⊥ * z =
          p * (FreeMonoid.of r *
            (s₁ * FreeMonoid.of i * FreeMonoid.of ⊥ * FreeMonoid.ofList s₂') * FreeMonoid.of r) *
            q := by rw [hw'_eq, hz_eq]; simp only [mul_assoc]
      rcases (isCanonicalWord_iff.mp hw'iz r p
        (s₁ * FreeMonoid.of i * FreeMonoid.of ⊥ * FreeMonoid.ofList s₂') q hfac).1 with
        ⟨j, hj, hrj⟩
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.mem_append,
        List.mem_singleton] at hj
      refine ⟨j, ?_, hrj⟩; rw [FreeMonoid.toList_mul, hs₂, List.mem_append, List.mem_cons]
      rcases hj with ((hjs₁ | rfl) | hj_bot) | hjs₂'
      · exact Or.inl hjs₁
      · exact Or.inr (Or.inl rfl)
      · subst j; exact absurd hrj not_lt_bot
      · exact Or.inr (Or.inr hjs₂')

private lemma eq_of_can_of_mul_eq {i : α} {u v : FreeMonoid α}
    (hu : IsCanonicalWord u) (hv : IsCanonicalWord v)
    (hiu : IsCanonicalWord (FreeMonoid.of i * FreeMonoid.of ⊥ * u))
    (hiv : IsCanonicalWord (FreeMonoid.of i * FreeMonoid.of ⊥ * v))
    (hcan : can (FreeMonoid.of i * u) = can (FreeMonoid.of i * v)) : u = v := by
  by_cases hdu : HasLeftDelPrefix i u <;> by_cases hdv : HasLeftDelPrefix i v
  · rwa [(can_of_mul_and_head_of_hasLeftDelPrefix hu hiu hdu).1,
      (can_of_mul_and_head_of_hasLeftDelPrefix hv hiv hdv).1] at hcan
  · exfalso
    have h2 : (can (FreeMonoid.of i * v)).toList.head? = some i := by
      rw [(isCanonicalWord_of_mul_of_not_hasLeftDelPrefix hv hiv hdv).can_eq_self]; rfl
    exact (can_of_mul_and_head_of_hasLeftDelPrefix hu hiu hdu).2 (hcan ▸ h2)
  · exfalso
    have h1 : (can (FreeMonoid.of i * u)).toList.head? = some i := by
      rw [(isCanonicalWord_of_mul_of_not_hasLeftDelPrefix hu hiu hdu).can_eq_self]; rfl
    exact (can_of_mul_and_head_of_hasLeftDelPrefix hv hiv hdv).2 (hcan ▸ h1)
  · rw [(isCanonicalWord_of_mul_of_not_hasLeftDelPrefix hu hiu hdu).can_eq_self,
      (isCanonicalWord_of_mul_of_not_hasLeftDelPrefix hv hiv hdv).can_eq_self] at hcan
    have hL : i :: u.toList = i :: v.toList := by
      simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append] using
        congr_arg FreeMonoid.toList hcan
    exact FreeMonoid.ext (List.cons.inj hL).2

/-- **Extremal-letter erasure cancellation injectivity**: if `u`, `v`, and `w` are canonical words
avoiding `⊥`, and both `w * FreeMonoid.of ⊥ * u` and `w * FreeMonoid.of ⊥ * v` are canonical, then
`mk (w * u) = mk (w * v)` implies `u = v`. -/
theorem eq_of_mk_mul_eq_of_isCanonicalWord_bot {u v w : FreeMonoid α}
    (hu : IsCanonicalWord u) (hv : IsCanonicalWord v) (hw : IsCanonicalWord w)
    (hu_bot : (⊥ : α) ∉ u.toList) (hv_bot : (⊥ : α) ∉ v.toList) (hw_bot : (⊥ : α) ∉ w.toList)
    (hwu : IsCanonicalWord (w * FreeMonoid.of ⊥ * u))
    (hwv : IsCanonicalWord (w * FreeMonoid.of ⊥ * v))
    (heq : mk (w * u) = mk (w * v)) : u = v := by
  have hmain : ∀ L : List α, ∀ {u v : FreeMonoid α}, IsCanonicalWord u → IsCanonicalWord v →
      IsCanonicalWord (FreeMonoid.ofList L) → (⊥ : α) ∉ u.toList → (⊥ : α) ∉ v.toList →
      (⊥ : α) ∉ L → IsCanonicalWord (FreeMonoid.ofList L * FreeMonoid.of ⊥ * u) →
      IsCanonicalWord (FreeMonoid.ofList L * FreeMonoid.of ⊥ * v) →
      mk (FreeMonoid.ofList L * u) = mk (FreeMonoid.ofList L * v) → u = v := by
    intro L; induction L using List.reverseRecOn with
    | nil =>
      intro u v hu' hv' _ _ _ _ _ _ heq'
      have hcan : can u = can v :=
        mk_eq_mk_iff_can_eq.mp (by simpa only [FreeMonoid.ofList_nil, one_mul] using heq')
      rwa [hu'.can_eq_self, hv'.can_eq_self] at hcan
    | append_singleton L' i ih =>
      intro u v hu' hv' hw' hu_b hv_b hw_b hwu' hwv' heq'
      set w' := FreeMonoid.ofList L'
      have hsplit : FreeMonoid.ofList (L' ++ [i]) = w' * FreeMonoid.of i :=
        FreeMonoid.ext (by simp only [w', FreeMonoid.toList_mul, FreeMonoid.toList_of])
      rw [hsplit] at hw' hwu' hwv' heq'; rw [List.mem_append, List.mem_singleton, not_or] at hw_b
      have hi_ne : i ≠ ⊥ := Ne.symm hw_b.2
      set u₁ := can (FreeMonoid.of i * u); set v₁ := can (FreeMonoid.of i * v)
      have hu₁_b : (⊥ : α) ∉ u₁.toList := by
        rw [mem_can_toList_iff, FreeMonoid.toList_mul, FreeMonoid.toList_of,
          List.singleton_append, List.mem_cons, not_or]; exact ⟨hi_ne.symm, hu_b⟩
      have hv₁_b : (⊥ : α) ∉ v₁.toList := by
        rw [mem_can_toList_iff, FreeMonoid.toList_mul, FreeMonoid.toList_of,
          List.singleton_append, List.mem_cons, not_or]; exact ⟨hi_ne.symm, hv_b⟩
      have hcan_eq : u₁ = v₁ :=
        ih (isCanonicalWord_can _) (isCanonicalWord_can _) hw'.of_mul_left hu₁_b hv₁_b hw_b.1
          (isCanonicalWord_mul_bot_can_of_mul hw' hu' hw_b.1 hu_b hi_ne hwu')
          (isCanonicalWord_mul_bot_can_of_mul hw' hv' hw_b.1 hv_b hi_ne hwv') (by
            simp only [u₁, v₁, map_mul, mk_can]; simpa only [map_mul, mul_assoc] using heq')
      exact eq_of_can_of_mul_eq hu' hv'
        (show IsCanonicalWord (w' * (FreeMonoid.of i * FreeMonoid.of ⊥ * u)) by
          simpa only [mul_assoc] using hwu').of_mul_right
        (show IsCanonicalWord (w' * (FreeMonoid.of i * FreeMonoid.of ⊥ * v)) by
          simpa only [mul_assoc] using hwv').of_mul_right hcan_eq
  have hw_eq : FreeMonoid.ofList w.toList = w := FreeMonoid.ofList_toList w
  exact hmain w.toList hu hv (hw_eq.symm ▸ hw) hu_bot hv_bot hw_bot
    (hw_eq.symm ▸ hwu) (hw_eq.symm ▸ hwv) (hw_eq.symm ▸ heq)

/-- Contrapositive form of extremal-letter erasure cancellation: distinct canonical words `u ≠ v`
avoiding `⊥` with `w * FreeMonoid.of ⊥ * u` and `w * FreeMonoid.of ⊥ * v` canonical satisfy
`mk (w * u) ≠ mk (w * v)`. -/
theorem mk_mul_ne_of_ne_of_isCanonicalWord_bot {u v w : FreeMonoid α}
    (hu : IsCanonicalWord u) (hv : IsCanonicalWord v) (hw : IsCanonicalWord w)
    (hu_bot : (⊥ : α) ∉ u.toList) (hv_bot : (⊥ : α) ∉ v.toList) (hw_bot : (⊥ : α) ∉ w.toList)
    (hwu : IsCanonicalWord (w * FreeMonoid.of ⊥ * u))
    (hwv : IsCanonicalWord (w * FreeMonoid.of ⊥ * v))
    (hne : u ≠ v) : mk (w * u) ≠ mk (w * v) :=
  fun heq ↦ hne (eq_of_mk_mul_eq_of_isCanonicalWord_bot hu hv hw hu_bot hv_bot hw_bot hwu hwv heq)
end CancellationInjectivity
end PaperLib.KiselmanMonoid
