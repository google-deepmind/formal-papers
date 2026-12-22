module

public import PaperLib.Combinatorics.Enumerative.EulerMahonian.LiuInsertion
public import PaperLib.Combinatorics.Enumerative.EulerMahonian.RawlingsCriterion

import Mathlib.Tactic.Ring

/-!
# Additivity, Mahonianness, and Bivariate Recurrence for $g$-Gap $\ell$-Level Denert Statistics

This module establishes the fundamental metric and enumerative properties of the generalized Liu
insertion bijection `Equiv.Perm.gapLevelLiuInsert` for arbitrary gap and level parameters
$1 \le g, \ell$ under standard Lean axioms:

1. **Additivity and Mahonianness of `gGapLevelDenert`**: inserting with label `c : Fin (n + 1)`
   increments `gGapLevelDenert g ℓ` by `c.val`, equating the generating polynomial of
   `gGapLevelDenert g ℓ` on `Perm (Fin n)` with that of `inversionsSet.card` and proving
   `IsMahonian` for all `g, ℓ ≥ 1`.
2. **Specialization to `ℓ = 1` and bivariate step recurrence**: at `ℓ = 1`,
   `gGapLevelExcedanceCount g 1` agrees with `(gGapLevelExcedanceLetterPos g 1).card`, stays
   unchanged when `c.val ≤ π.gGapLevelExcedanceCount g 1 + (g - 1)` and increments by `1`
   otherwise, yielding the general `AddCommMonoid`-valued bivariate step recurrence and the
   `(1 - q)`-difference bivariate generating-polynomial recurrence `liu_bivariate_step_one_sub`.

## Main declarations

* `Equiv.Perm.gGapLevelDenert_gapLevelLiuInsert`: additivity of `gGapLevelDenert g ℓ` under
  `gapLevelLiuInsert`.
* `Equiv.Perm.sum_pow_gGapLevelDenert_eq_sum_pow_card_inversionsSet`,
  `Equiv.Perm.gGapLevelDenert_isMahonian`: generating-polynomial equality with
  `inversionsSet.card` and `IsMahonian` for `gGapLevelDenert g ℓ`.
* `Equiv.Perm.gGapLevelExcedanceCount_one_eq_card`,
  `Equiv.Perm.gGapLevelExcedanceCount_gapLevelLiuInsert_one`: $\ell = 1$ cardinality bridge and
  step update law for `gGapLevelExcedanceCount g 1`.
* `Equiv.Perm.sum_perm_succ_gGapLevelExcedanceCount_gGapLevelDenert_one`,
  `Equiv.Perm.liu_bivariate_step`, `Equiv.Perm.liu_bivariate_step_one_sub`: bivariate step
  summation and generating-polynomial recurrences at `ℓ = 1`.

## References

* Kaimei Huang, Sherry H. F. Yan, *Further results on $r$-Euler-Mahonian statistics*,
  arXiv:2501.12083 (2025) (source licensed under CC BY 4.0).
-/

open Equiv

namespace Equiv.Perm

/-! ### Private Finset-filter, word-inversion, and insertion helpers -/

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

private lemma wordInvCount_insert_between {α : Type*} [LinearOrder α] (u v : List α) (a : α) :
    (u ++ a :: v).wordInvCount =
      (u ++ v).wordInvCount + u.countP (fun y ↦ decide (a < y)) +
        v.countP (fun y ↦ decide (y < a)) := by
  rw [List.wordInvCount_append, List.wordInvCount_append, List.wordInvCount_cons]
  have hs : (u.map fun x ↦ (a :: v).countP (· < x)).sum =
      u.countP (fun y ↦ decide (a < y)) + (u.map fun x ↦ v.countP (· < x)).sum := by
    induction u with
    | nil => simp
    | cons b u ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
        List.countP_cons, List.countP_cons]
      by_cases h : a < b
      · simp only [h, decide_true, ↓reduceIte]
        omega
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
  rw [hs]
  omega

private lemma wordInvCount_map_of_strictMonoOn {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} {w : List α} (hf : ∀ a ∈ w, ∀ b ∈ w, a < b → f a < f b) :
    (w.map f).wordInvCount = w.wordInvCount := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.wordInvCount_cons, List.wordInvCount_cons,
      ih (fun x hx y hy ↦ hf x (.tail _ hx) y (.tail _ hy)), List.countP_map]
    refine congrArg (· + w.wordInvCount) (List.countP_congr fun x hx ↦ ?_)
    simp only [Function.comp_apply, decide_eq_true_eq]
    refine ⟨fun hlt ↦ lt_of_not_ge fun hge ↦
        (eq_or_lt_of_le hge).elim (fun h ↦ lt_irrefl _ (h ▸ hlt))
          (fun h ↦ lt_asymm hlt (hf a List.mem_cons_self x (List.mem_cons_of_mem a hx) h)),
      fun hlt ↦ hf x (List.mem_cons_of_mem a hx) a List.mem_cons_self hlt⟩

private lemma finRange_split_succAbove {n : ℕ} (x : Fin (n + 1)) :
    List.finRange (n + 1) =
      ((List.finRange n).filter fun i ↦ decide (i.castSucc < x)).map x.succAbove ++
        x :: ((List.finRange n).filter fun i ↦ decide (x ≤ i.castSucc)).map x.succAbove := by
  rw [List.map_congr_left (f := x.succAbove) (g := Fin.castSucc) fun i hi ↦
      Fin.succAbove_of_castSucc_lt x i
        (by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hi).2),
    List.map_congr_left (f := x.succAbove) (g := Fin.succ) fun i hi ↦
      Fin.succAbove_of_le_castSucc x i
        (by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hi).2)]
  refine (List.sortedLT_finRange (n + 1)).eq_of_mem_iff (by
    rw [List.sortedLT_iff_pairwise, List.pairwise_append]
    refine ⟨((List.sortedLT_finRange n).pairwise.filter _).map _ fun _ _ h ↦
        Fin.strictMono_castSucc h, List.pairwise_cons.mpr ⟨fun y hy ↦ by
          simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            at hy
          obtain ⟨i, hi, rfl⟩ := hy
          exact lt_of_le_of_lt hi Fin.castSucc_lt_succ,
        ((List.sortedLT_finRange n).pairwise.filter _).map _ fun _ _ h ↦ Fin.strictMono_succ h⟩,
      fun a ha b hb ↦ by
        simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          at ha
        obtain ⟨i, hi, rfl⟩ := ha
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hi
        · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            at hb'
          obtain ⟨j, hj, rfl⟩ := hb'
          exact lt_trans hi (lt_of_le_of_lt hj Fin.castSucc_lt_succ)⟩) fun y ↦ by
    simp only [List.mem_finRange, List.mem_append, List.mem_map, List.mem_filter, true_and,
      decide_eq_true_eq, List.mem_cons, true_iff]
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · exact Or.inl ⟨⟨y.val, lt_of_lt_of_le hyx (Nat.le_of_lt_succ x.isLt)⟩, hyx, Fin.ext rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨⟨y.val - 1, by omega⟩,
        show x.val ≤ y.val - 1 from Nat.le_sub_one_of_lt hxy, Fin.ext (by dsimp; omega)⟩)

private lemma countP_map_filter_finRange {n : ℕ} {α : Type*} (P : Fin n → Bool) (f : Fin n → α)
    (p : α → Bool) :
    (((List.finRange n).filter P).map f).countP p =
      (Finset.univ.filter fun i : Fin n ↦ P i = true ∧ p (f i) = true).card := by
  rw [List.countP_map, List.countP_filter, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp [and_comm]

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
      symm
      exact Finset.card_bij (fun v hv ↦ ⟨v.val + 1 - g, by
          have := (Finset.mem_filter.mp hv).2; omega⟩)
        (fun v hv ↦ by
          obtain ⟨hvE, hvb⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hvb, fun h ↦ h v hvE rfl⟩)
        (fun v₁ hv₁ v₂ hv₂ h ↦ by
          have := (mem_gGapLevelExcl_iff_symm π g ℓ v₁).mp (Finset.mem_filter.mp hv₁).1
          have := (mem_gGapLevelExcl_iff_symm π g ℓ v₂).mp (Finset.mem_filter.mp hv₂).1
          have hv := congrArg Fin.val h
          dsimp at hv
          exact Fin.ext (by omega))
        (fun q hq ↦ by
          obtain ⟨hqb, hnot⟩ := Finset.mem_filter.mp hq
          push Not at hnot
          obtain ⟨v, hvE, hveq⟩ := hnot
          have := (mem_gGapLevelExcl_iff_symm π g ℓ v).mp hvE
          exact ⟨v, Finset.mem_filter.mpr ⟨hvE, hveq.symm ▸ Fin.lt_def.mp (Finset.mem_Iio.mp hqb)⟩,
            Fin.ext (by dsimp; omega)⟩)] at hIio
  exact hIio

private lemma sum_pow_card_inversionsSet_succ {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    ∑ τ : Perm (Fin (n + 1)), q ^ τ.inversionsSet.card =
      (∑ c : Fin (n + 1), q ^ c.val) * ∑ π : Perm (Fin n), q ^ π.inversionsSet.card := by
  rw [← (insertMaxPermEquiv n).sum_comp, Fintype.sum_prod_type]
  simp only [insertMaxPermEquiv_apply, card_inversionsSet_insertMaxPerm, pow_add]
  rw [show (∑ x : Fin (n + 1), ∑ π : Perm (Fin n), q ^ π.inversionsSet.card * q ^ (n - x.val)) =
      (∑ x : Fin (n + 1), q ^ (n - x.val)) * ∑ π : Perm (Fin n), q ^ π.inversionsSet.card from by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, mul_comm],
    show (∑ x : Fin (n + 1), q ^ (n - x.val)) = ∑ x : Fin (n + 1), q ^ (Fin.revPerm x).val from
      Finset.sum_congr rfl fun x _ ↦ by
        simp only [Fin.revPerm_apply, Fin.val_rev]
        congr 1
        omega,
    Equiv.sum_comp Fin.revPerm (fun c : Fin (n + 1) ↦ q ^ c.val)]

/-! ### Denert additivity and Mahonianness of `gGapLevelDenert` -/

private lemma notMem_tail_of_notMem_excp {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (x : Fin (n + 1))
    {i : Fin n} (hi : i ∉ π.gGapLevelExcedanceLetterPos g ℓ) :
    π i ∉ π.gapLevelLiuTail g ℓ x := fun hm ↦ by
  rw [mem_gapLevelLiuTail_iff, mem_gGapLevelExcl_iff_symm] at hm
  exact hi ((mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mpr (by simpa using hm.1))

private lemma mem_tail_of_le_castSucc {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (x : Fin (n + 1))
    {i : Fin n} (hi : i ∈ π.gGapLevelExcedanceLetterPos g ℓ) (hxi : x ≤ i.castSucc) :
    π i ∈ π.gapLevelLiuTail g ℓ x :=
  (mem_gapLevelLiuTail_iff _ _ _ _ _).mpr ⟨(mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hi, rfl⟩,
    by have := (mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mp hi
       have : x.val ≤ i.val := hxi
       omega⟩

private lemma wordInvCount_filter_finRange_insertAt {n : ℕ} (τ : Perm (Fin (n + 1)))
    (x : Fin (n + 1)) (Q : Fin (n + 1) → Bool) (P : Fin n → Bool)
    (hQ : ∀ i : Fin n, Q (x.succAbove i) = P i) :
    (((List.finRange (n + 1)).filter Q).map τ).wordInvCount =
      (((List.finRange n).filter P).map (τ ∘ x.succAbove)).wordInvCount +
        if Q x then
          (Finset.univ.filter fun i : Fin n ↦
            P i = true ∧ i.castSucc < x ∧ τ x < τ (x.succAbove i)).card +
          (Finset.univ.filter fun i : Fin n ↦
            P i = true ∧ x ≤ i.castSucc ∧ τ (x.succAbove i) < τ x).card
        else 0 := by
  let L := (List.finRange n).filter fun i ↦ decide (i.castSucc < x)
  let R := (List.finRange n).filter fun i ↦ decide (x ≤ i.castSucc)
  have hLR : L.filter P ++ R.filter P = (List.finRange n).filter P := by
    rw [← List.filter_append]
    congr 1
    exact ((List.sortedLT_finRange n).eq_of_mem_iff (by
      rw [List.sortedLT_iff_pairwise, List.pairwise_append]
      exact ⟨(List.sortedLT_finRange n).pairwise.filter _,
        (List.sortedLT_finRange n).pairwise.filter _, fun a ha b hb ↦ by
          simp only [L, R, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            at ha hb
          exact Fin.castSucc_lt_castSucc_iff.mp (lt_of_lt_of_le ha hb)⟩)
      fun i ↦ by
        simp only [L, R, List.mem_finRange, List.mem_append, List.mem_filter, true_and,
          decide_eq_true_eq, true_iff]
        exact lt_or_ge i.castSucc x).symm
  have hf : ∀ S : List (Fin n), (S.map x.succAbove).filter Q = (S.filter P).map x.succAbove :=
    fun S ↦ by
      rw [List.filter_map]
      congr 1
      exact List.filter_congr fun i _ ↦ hQ i
  rw [show (((List.finRange (n + 1)).filter Q).map τ) = ((L.filter P).map (τ ∘ x.succAbove)) ++
      ((if Q x then [τ x] else []) ++ ((R.filter P).map (τ ∘ x.succAbove))) from by
    conv_lhs => rw [finRange_split_succAbove x]
    rw [List.filter_append, List.filter_cons, hf L, hf R, List.map_append, List.map_map]
    split_ifs <;> simp [List.map_map]]
  have hcP : ∀ (p : Fin n → Bool) (q : Fin (n + 1) → Bool),
      (((List.finRange n).filter p).filter P |>.map (τ ∘ x.succAbove)).countP q =
        (Finset.univ.filter fun i : Fin n ↦
          P i = true ∧ p i = true ∧ q (τ (x.succAbove i))).card :=
    fun p q ↦ by
      rw [show ((List.finRange n).filter p).filter P =
          (List.finRange n).filter (fun i ↦ p i && P i)
        from by simp [List.filter_filter, Bool.and_comm], countP_map_filter_finRange]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.and_eq_true, Function.comp_apply]
      tauto
  split_ifs
  · simp only [List.singleton_append]
    rw [wordInvCount_insert_between, ← List.map_append, hLR,
      hcP (fun i ↦ decide (i.castSucc < x)) (fun y ↦ decide (τ x < y)),
      hcP (fun i ↦ decide (x ≤ i.castSucc)) (fun y ↦ decide (y < τ x))]
    simp only [decide_eq_true_eq, add_assoc]
  · simp only [List.nil_append, add_zero, ← List.map_append, hLR]

private lemma sum_excp_succAbove {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (x : Fin (n + 1)) :
    ∑ i ∈ (π.gGapLevelExcedanceLetterPos g ℓ).map x.succAboveEmb, ((i : ℕ) + g) =
      (∑ i ∈ π.gGapLevelExcedanceLetterPos g ℓ, ((i : ℕ) + g)) +
        ((π.gGapLevelExcedanceLetterPos g ℓ).filter fun i : Fin n ↦ x ≤ i.castSucc).card := by
  rw [Finset.sum_map]
  have hterm : ∀ i ∈ π.gGapLevelExcedanceLetterPos g ℓ,
      ((x.succAboveEmb i : Fin (n + 1)).val + g) =
        (i.val + g) + if x ≤ i.castSucc then 1 else 0 := fun i _ ↦ by
    rcases lt_or_ge i.castSucc x with h | h
    · simp only [Fin.succAboveEmb_apply, Fin.succAbove_of_castSucc_lt x i h, Fin.val_castSucc,
        not_le_of_gt h, ↓reduceIte, add_zero]
    · simp only [Fin.succAboveEmb_apply, Fin.succAbove_of_le_castSucc x i h, Fin.val_succ, h,
        ↓reduceIte]
      omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, smul_eq_mul, mul_one, add_zero]

private lemma excWord_invCount_insertAt {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (x : Fin (n + 1)) :
    ((gapLevelLiuInsertAt π g ℓ x).gGapLevelExcWord g ℓ).wordInvCount =
      (π.gGapLevelExcWord g ℓ).wordInvCount +
      if x ∈ (gapLevelLiuInsertAt π g ℓ x).gGapLevelExcedanceLetterPos g ℓ then
        (Finset.univ.filter fun i : Fin n ↦
          decide (i ∈ π.gGapLevelExcedanceLetterPos g ℓ) = true ∧ i.castSucc < x ∧
          gapLevelLiuInsertAt π g ℓ x x < gapLevelLiuInsertAt π g ℓ x (x.succAbove i)).card +
        (Finset.univ.filter fun i : Fin n ↦
          decide (i ∈ π.gGapLevelExcedanceLetterPos g ℓ) = true ∧ x ≤ i.castSucc ∧
          gapLevelLiuInsertAt π g ℓ x (x.succAbove i) < gapLevelLiuInsertAt π g ℓ x x).card
      else 0 := by
  have h := wordInvCount_filter_finRange_insertAt (gapLevelLiuInsertAt π g ℓ x) x
    (fun j ↦ decide (j ∈ (gapLevelLiuInsertAt π g ℓ x).gGapLevelExcedanceLetterPos g ℓ))
    (fun i ↦ decide (i ∈ π.gGapLevelExcedanceLetterPos g ℓ))
    fun i ↦ decide_eq_decide.mpr
      (mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_succAbove_iff π g ℓ x i)
  rw [← gGapLevelExcWord_def, show (((List.finRange n).filter fun i ↦
      decide (i ∈ π.gGapLevelExcedanceLetterPos g ℓ)).map
        (gapLevelLiuInsertAt π g ℓ x ∘ x.succAbove)).wordInvCount =
      (π.gGapLevelExcWord g ℓ).wordInvCount from by
    rw [show ((List.finRange n).filter fun i ↦
        decide (i ∈ π.gGapLevelExcedanceLetterPos g ℓ)).map
          (gapLevelLiuInsertAt π g ℓ x ∘ x.succAbove) =
        (π.gGapLevelExcWord g ℓ).map (fun v ↦ (π.gapLevelLiuCycleList g ℓ x).formPerm v.castSucc)
      from by
        rw [gGapLevelExcWord_def, List.map_map]
        exact List.map_congr_left fun i _ ↦ by simp [gapLevelLiuInsertAt_apply_succAbove]]
    have hmem : ∀ v ∈ π.gGapLevelExcWord g ℓ, v ∈ π.gGapLevelExcl g ℓ := fun v hv ↦ by
      rw [gGapLevelExcWord_def, List.mem_map] at hv
      obtain ⟨i, hi, rfl⟩ := hv
      exact (mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, by simpa [List.mem_filter] using hi, rfl⟩
    exact wordInvCount_map_of_strictMonoOn fun a ha b hb ↦
      formPerm_gapLevelLiuCycleList_strictMonoOn π g ℓ x a (hmem a ha) b (hmem b hb)] at h
  simpa only [decide_eq_true_eq] using h

private lemma nexcWord_invCount_insertAt {n : ℕ} (π : Perm (Fin n)) (g ℓ : ℕ) (x : Fin (n + 1)) :
    ((gapLevelLiuInsertAt π g ℓ x).gGapLevelNexcWord g ℓ).wordInvCount =
      (π.gGapLevelNexcWord g ℓ).wordInvCount +
      if x ∉ (gapLevelLiuInsertAt π g ℓ x).gGapLevelExcedanceLetterPos g ℓ then
        (Finset.univ.filter fun i : Fin n ↦
          decide (i ∉ π.gGapLevelExcedanceLetterPos g ℓ) = true ∧ i.castSucc < x ∧
          gapLevelLiuInsertAt π g ℓ x x < gapLevelLiuInsertAt π g ℓ x (x.succAbove i)).card +
        (Finset.univ.filter fun i : Fin n ↦
          decide (i ∉ π.gGapLevelExcedanceLetterPos g ℓ) = true ∧ x ≤ i.castSucc ∧
          gapLevelLiuInsertAt π g ℓ x (x.succAbove i) < gapLevelLiuInsertAt π g ℓ x x).card
      else 0 := by
  have h := wordInvCount_filter_finRange_insertAt (gapLevelLiuInsertAt π g ℓ x) x
    (fun j ↦ decide (j ∉ (gapLevelLiuInsertAt π g ℓ x).gGapLevelExcedanceLetterPos g ℓ))
    (fun i ↦ decide (i ∉ π.gGapLevelExcedanceLetterPos g ℓ))
    fun i ↦ decide_eq_decide.mpr
      (not_congr (mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_succAbove_iff π g ℓ x i))
  rw [← gGapLevelNexcWord_def, show ((List.finRange n).filter fun i ↦
      decide (i ∉ π.gGapLevelExcedanceLetterPos g ℓ)).map
        (gapLevelLiuInsertAt π g ℓ x ∘ x.succAbove) =
      (π.gGapLevelNexcWord g ℓ).map Fin.castSucc from by
    rw [gGapLevelNexcWord_def, List.map_map]
    refine List.map_congr_left fun i hi ↦ ?_
    simp [gapLevelLiuInsertAt_apply_succAbove, formPerm_gapLevelLiuCycleList_notMem π g ℓ x
      (notMem_tail_of_notMem_excp π g ℓ x (decide_eq_true_eq.mp (List.mem_filter.mp hi).2))],
    List.wordInvCount_map_of_strictMono Fin.strictMono_castSucc] at h
  simpa only [decide_eq_true_eq] using h

private lemma card_excp_filter_eq_excl_filter {n g ℓ : ℕ} (π : Perm (Fin n)) (P : Fin n → Prop)
    [DecidablePred P] :
    ((π.gGapLevelExcedanceLetterPos g ℓ).filter fun i ↦ P (π i)).card =
      ((π.gGapLevelExcl g ℓ).filter P).card :=
  Finset.card_bij (fun i _ ↦ π i)
    (fun i hi ↦ Finset.mem_filter.mpr
      ⟨(mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩,
        (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ π.injective h)
    (fun w hw ↦ by
      obtain ⟨i, hi, rfl⟩ := (mem_gGapLevelExcl_iff _ _ _ _).mp (Finset.mem_filter.mp hw).1
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, (Finset.mem_filter.mp hw).2⟩, rfl⟩)

private lemma gGapLevelDenert_insertAt_rem {n g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : max g ℓ ≤ n + 1) (π : Perm (Fin n)) {x : Fin (n + 1)}
    (hrem : x ∈ π.gapLevelLiuRemSpaces g ℓ) :
    (gapLevelLiuInsertAt π g ℓ x).gGapLevelDenert g ℓ =
      π.gGapLevelDenert g ℓ + (π.gapLevelLiuLabel g ℓ hg hℓ hn x).val := by
  set τ := gapLevelLiuInsertAt π g ℓ x
  obtain ⟨hplt, hforall⟩ := (mem_gapLevelLiuRemSpaces_iff π g ℓ x).mp hrem
  have hx_in : x ∈ τ.gGapLevelExcedanceLetterPos g ℓ :=
    (mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_self_iff π hg hn x).mpr hrem
  have hExc_left : ∀ i ∈ π.gGapLevelExcedanceLetterPos g ℓ, i.castSucc < x →
      (τ x < τ (x.succAbove i) ↔ π i ∈ π.gapLevelLiuTail g ℓ x) := fun i hi _ ↦ by
    have hv_excl : π i ∈ π.gGapLevelExcl g ℓ := (mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hi, rfl⟩
    rw [gapLevelLiuInsertAt_apply_same, gapLevelLiuInsertAt_apply_succAbove,
      formPerm_gapLevelLiuCycleList_last]
    split_ifs with hnil
    · simp [hnil, not_lt_of_ge (Fin.le_last _)]
    · refine ⟨fun hlt ↦ ?_, fun hit ↦ lt_of_le_of_lt (head_le_of_mem_gapLevelLiuTail π g ℓ x hit)
        (formPerm_gapLevelLiuCycleList_mem_gt π g ℓ x hit)⟩
      by_contra hnt
      rw [formPerm_gapLevelLiuCycleList_notMem π g ℓ x hnt, Fin.castSucc_lt_castSucc_iff] at hlt
      have hhm := (mem_gapLevelLiuTail_iff π g ℓ x _).mp (List.head_mem hnil)
      exact hnt ((mem_gapLevelLiuTail_iff π g ℓ x _).mpr
        ⟨hv_excl, le_trans hhm.2 (by have h := Fin.lt_def.mp hlt; omega)⟩)
  have htail_bij : ((π.gGapLevelExcedanceLetterPos g ℓ).filter fun i ↦ x ≤ i.castSucc).card +
      (Finset.univ.filter fun i : Fin n ↦
        decide (i ∈ π.gGapLevelExcedanceLetterPos g ℓ) = true ∧
          i.castSucc < x ∧ τ x < τ (x.succAbove i)).card =
      ((π.gGapLevelExcl g ℓ).filter fun v : Fin n ↦ x.val ≤ v.val + 1 - g).card := by
    rw [show (Finset.univ.filter fun i : Fin n ↦
        decide (i ∈ π.gGapLevelExcedanceLetterPos g ℓ) = true ∧
          i.castSucc < x ∧ τ x < τ (x.succAbove i)) =
        (π.gGapLevelExcedanceLetterPos g ℓ).filter fun i ↦
          i.castSucc < x ∧ π i ∈ π.gapLevelLiuTail g ℓ x from by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        exact ⟨fun ⟨hi, hix, hlt⟩ ↦ ⟨hi, hix, (hExc_left i hi hix).mp hlt⟩,
          fun ⟨hi, hix, hit⟩ ↦ ⟨hi, hix, (hExc_left i hi hix).mpr hit⟩⟩,
      ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦
        not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1),
      show ((π.gGapLevelExcedanceLetterPos g ℓ).filter fun i ↦ x ≤ i.castSucc) ∪
        ((π.gGapLevelExcedanceLetterPos g ℓ).filter fun i ↦
          i.castSucc < x ∧ π i ∈ π.gapLevelLiuTail g ℓ x) =
        (π.gGapLevelExcedanceLetterPos g ℓ).filter fun i ↦ π i ∈ π.gapLevelLiuTail g ℓ x from by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨by rintro (⟨hi, hxi⟩ | ⟨hi, _, hit⟩) <;>
          [exact ⟨hi, mem_tail_of_le_castSucc π g ℓ x hi hxi⟩; exact ⟨hi, hit⟩],
          fun ⟨hi, hit⟩ ↦ (lt_or_ge i.castSucc x).elim (fun h ↦ Or.inr ⟨hi, h, hit⟩)
            (fun h ↦ Or.inl ⟨hi, h⟩)⟩,
      card_excp_filter_eq_excl_filter π (· ∈ π.gapLevelLiuTail g ℓ x)]
    congr 1
    ext v
    simp [mem_gapLevelLiuTail_iff]
  have hIio := card_Iio_split_excl (g := g) (ℓ := ℓ) π x
  have hExcl_split := Finset.card_filter_add_card_filter_not (s := π.gGapLevelExcl g ℓ)
    (p := fun v : Fin n ↦ v.val + 1 - g < x.val)
  simp_rw [not_lt] at hExcl_split
  rw [gGapLevelDenert_eq_sum_add_wordInvCount, gGapLevelDenert_eq_sum_add_wordInvCount,
    gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_eq π g ℓ x, ite_eq_left hx_in,
    Finset.sum_insert (by simp), sum_excp_succAbove, excWord_invCount_insertAt,
    nexcWord_invCount_insertAt, ite_eq_left hx_in, ite_eq_right (not_not.mpr hx_in),
    show (Finset.univ.filter fun i : Fin n ↦
        decide (i ∈ π.gGapLevelExcedanceLetterPos g ℓ) = true ∧
          x ≤ i.castSucc ∧ τ (x.succAbove i) < τ x).card = 0 from
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ⟨hi, hxi, hlt⟩ ↦ by
        have hit := mem_tail_of_le_castSucc π g ℓ x (by simpa using hi) hxi
        rw [gapLevelLiuInsertAt_apply_same, gapLevelLiuInsertAt_apply_succAbove,
          formPerm_gapLevelLiuCycleList_last, dite_eq_right (List.ne_nil_of_mem hit)] at hlt
        exact lt_asymm hlt (lt_of_le_of_lt (head_le_of_mem_gapLevelLiuTail π g ℓ x hit)
          (formPerm_gapLevelLiuCycleList_mem_gt π g ℓ x hit))),
    gapLevelLiuLabel_apply_rem π hg hℓ hn hplt hforall]
  dsimp only [τ] at htail_bij
  omega

private lemma gGapLevelDenert_insertAt_ge {n g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : max g ℓ ≤ n + 1) (π : Perm (Fin n)) {x : Fin (n + 1)} (hge : n + 1 - g ≤ x.val) :
    (gapLevelLiuInsertAt π g ℓ x).gGapLevelDenert g ℓ =
      π.gGapLevelDenert g ℓ + (π.gapLevelLiuLabel g ℓ hg hℓ hn x).val := by
  set τ := gapLevelLiuInsertAt π g ℓ x
  have hx_out : x ∉ τ.gGapLevelExcedanceLetterPos g ℓ := by
    rw [mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_self_iff π hg hn x,
      mem_gapLevelLiuRemSpaces_iff]
    omega
  have hτx : τ x = Fin.last n := by
    rw [gapLevelLiuInsertAt_apply_same, formPerm_gapLevelLiuCycleList_last,
      dite_eq_left (gapLevelLiuTail_eq_nil_of_ge π hge)]
  rw [gGapLevelDenert_eq_sum_add_wordInvCount, gGapLevelDenert_eq_sum_add_wordInvCount,
    gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_eq π g ℓ x, ite_eq_right hx_out,
    sum_excp_succAbove, show ((π.gGapLevelExcedanceLetterPos g ℓ).filter fun i : Fin n ↦
        x ≤ i.castSucc).card = 0 from
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i hi ↦ by
        have := (mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mp hi
        have := (π i).isLt
        change ¬ (x.val ≤ i.val)
        omega),
    add_zero, excWord_invCount_insertAt, nexcWord_invCount_insertAt, ite_eq_right hx_out,
    ite_eq_left hx_out,
    show (Finset.univ.filter fun i : Fin n ↦
        decide (i ∉ π.gGapLevelExcedanceLetterPos g ℓ) = true ∧
          i.castSucc < x ∧ τ x < τ (x.succAbove i)).card = 0 from
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ⟨_, _, hlt⟩ ↦ by
        rw [hτx] at hlt
        exact not_lt_of_ge (Fin.le_last _) hlt),
    show (Finset.univ.filter fun i : Fin n ↦
        decide (i ∉ π.gGapLevelExcedanceLetterPos g ℓ) = true ∧
          x ≤ i.castSucc ∧ τ (x.succAbove i) < τ x).card = n - x.val from by
      rw [show (Finset.univ.filter fun i : Fin n ↦
          decide (i ∉ π.gGapLevelExcedanceLetterPos g ℓ) = true ∧
            x ≤ i.castSucc ∧ τ (x.succAbove i) < τ x) =
          Finset.univ.filter fun i : Fin n ↦ x.val ≤ i.val from by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        exact ⟨fun ⟨_, hxi, _⟩ ↦ hxi, fun hxi ↦ ⟨fun hi ↦ by
            have := (mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mp hi
            have := (π i).isLt
            omega,
          hxi, by
            rw [hτx]
            exact lt_of_le_of_ne (Fin.le_last _) fun h ↦
              x.succAbove_ne i (τ.injective (h.trans hτx.symm))⟩⟩]
      by_cases hxn : x.val < n
      · rw [show (Finset.univ.filter fun i : Fin n ↦ x.val ≤ i.val) = Finset.Ici ⟨x.val, hxn⟩ from
          by ext i; simp [Finset.mem_Ici, Fin.le_def], Fin.card_Ici]
      · rw [show (Finset.univ.filter fun i : Fin n ↦ x.val ≤ i.val) = ∅ from
          Finset.eq_empty_of_forall_notMem fun i hi ↦ by
            have := (Finset.mem_filter.mp hi).2
            omega,
          Finset.card_empty]
        omega,
    gapLevelLiuLabel_apply_ge π hg hℓ hn hge]
  omega

private lemma gGapLevelDenert_insertAt_excl {n g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : max g ℓ ≤ n + 1) (π : Perm (Fin n)) {x : Fin (n + 1)}
    {v : Fin n} (hvE : v ∈ π.gGapLevelExcl g ℓ) (hvx : v.val + 1 - g = x.val) :
    (gapLevelLiuInsertAt π g ℓ x).gGapLevelDenert g ℓ =
      π.gGapLevelDenert g ℓ + (π.gapLevelLiuLabel g ℓ hg hℓ hn x).val := by
  set τ := gapLevelLiuInsertAt π g ℓ x
  have hv_symm := (mem_gGapLevelExcl_iff_symm π g ℓ v).mp hvE
  have hx_out : x ∉ τ.gGapLevelExcedanceLetterPos g ℓ := by
    rw [mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_self_iff π hg hn x,
      mem_gapLevelLiuRemSpaces_iff]
    exact fun h ↦ absurd hvx (h.2 v hvE)
  obtain ⟨hne, hhead⟩ := head_gapLevelLiuTail_eq π hvE hvx.symm
  have hτx : τ x = v.castSucc := by
    rw [gapLevelLiuInsertAt_apply_same, formPerm_gapLevelLiuCycleList_last,
      dite_eq_right hne, hhead]
  let A := Finset.univ.filter fun i : Fin n ↦ π i < v
  let B := Finset.univ.filter fun i : Fin n ↦ i.castSucc < x
  have hdiff := Finset.card_sdiff_add_card_inter A B
  have hdiff2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hdiff2
  rw [show A.card = v.val from by
      rw [← Fin.card_Iio v]
      exact Finset.card_bij (fun i _ ↦ π i)
        (fun _ hi ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ π.injective h)
        (fun w hw ↦ ⟨π.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using Finset.mem_Iio.mp hw⟩, π.apply_symm_apply w⟩)] at hdiff
  rw [show B.card = x.val from by
      have hxn : x.val < n := by have := le_trans (le_max_left g ℓ) hn; omega
      rw [show B = Finset.Iio ⟨x.val, hxn⟩ from by ext i; simp [B, Finset.mem_Iio, Fin.lt_def],
        Fin.card_Iio]] at hdiff2
  have hAB : A \ B = Finset.univ.filter fun i : Fin n ↦
      i ∉ π.gGapLevelExcedanceLetterPos g ℓ ∧ x ≤ i.castSucc ∧ π i < v := by
    ext i
    simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    refine ⟨fun ⟨hlt, hxi⟩ ↦ ⟨fun hiE ↦ ?_, hxi, hlt⟩, fun ⟨_, hxi, hlt⟩ ↦ ⟨hlt, hxi⟩⟩
    have := (mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mp hiE
    have : x.val ≤ i.val := hxi
    have := Fin.lt_def.mp hlt
    omega
  have hExcl_ge : (B \ A).card +
      ((π.gGapLevelExcedanceLetterPos g ℓ).filter fun i : Fin n ↦ x ≤ i.castSucc).card =
      1 + ((π.gGapLevelExcl g ℓ).filter fun w ↦ v < w).card := by
    rw [show B \ A = Finset.univ.filter fun i : Fin n ↦
        i ∈ π.gGapLevelExcedanceLetterPos g ℓ ∧ i.castSucc < x ∧ v ≤ π i from by
        ext i
        simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        refine ⟨fun ⟨hix, hle⟩ ↦ ⟨?_, hix, hle⟩, fun ⟨_, hix, hle⟩ ↦ ⟨hix, hle⟩⟩
        by_contra hiN
        have hne : π i ≠ v := fun heq ↦ hiN (by
          rw [← heq] at hvE
          rw [mem_gGapLevelExcl_iff_symm] at hvE
          simpa [mem_gGapLevelExcedanceLetterPos_iff] using hvE)
        have : i.val < x.val := hix
        have := Fin.lt_def.mp (lt_of_le_of_ne hle hne.symm)
        exact hiN ((mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mpr ⟨by omega, by omega⟩),
      ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦
        not_lt_of_ge (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.2.1),
      show (Finset.univ.filter fun i : Fin n ↦
          i ∈ π.gGapLevelExcedanceLetterPos g ℓ ∧ i.castSucc < x ∧ v ≤ π i) ∪
          ((π.gGapLevelExcedanceLetterPos g ℓ).filter fun i : Fin n ↦ x ≤ i.castSucc) =
        (π.gGapLevelExcedanceLetterPos g ℓ).filter fun i : Fin n ↦ v ≤ π i from by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rintro (⟨hi, _, h⟩ | ⟨hi, hxi⟩) <;> [exact ⟨hi, h⟩;
            exact ⟨hi, Fin.le_def.mpr (by
              have := (mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mp hi
              have : x.val ≤ i.val := hxi
              omega)⟩],
          fun ⟨hi, h⟩ ↦ (lt_or_ge i.castSucc x).elim (fun hx ↦ Or.inl ⟨hi, hx, h⟩)
            (fun hx ↦ Or.inr ⟨hi, hx⟩)⟩,
      card_excp_filter_eq_excl_filter π (v ≤ ·)]
    have := card_filter_lt_add_one_add_card_filter_gt (π.gGapLevelExcl g ℓ) hvE
    have hs := Finset.card_filter_add_card_filter_not (s := π.gGapLevelExcl g ℓ) (p := (· < v))
    simp_rw [not_lt] at hs
    omega
  have hx_fin : x = ⟨v.val + 1 - g, by have := v.isLt; omega⟩ := Fin.ext hvx.symm
  rw [gGapLevelDenert_eq_sum_add_wordInvCount, gGapLevelDenert_eq_sum_add_wordInvCount,
    gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_eq π g ℓ x, ite_eq_right hx_out,
    sum_excp_succAbove, excWord_invCount_insertAt, nexcWord_invCount_insertAt,
    ite_eq_right hx_out, ite_eq_left hx_out, show (Finset.univ.filter fun i : Fin n ↦
        decide (i ∉ π.gGapLevelExcedanceLetterPos g ℓ) = true ∧
          i.castSucc < x ∧ τ x < τ (x.succAbove i)).card = 0 from
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ⟨hiN, hix, hlt⟩ ↦ by
        have hiN' : i ∉ π.gGapLevelExcedanceLetterPos g ℓ := decide_eq_true_eq.mp hiN
        rw [gapLevelLiuInsertAt_apply_succAbove,
          formPerm_gapLevelLiuCycleList_notMem π g ℓ x (notMem_tail_of_notMem_excp π g ℓ x hiN'),
          hτx, Fin.castSucc_lt_castSucc_iff] at hlt
        have : i.val < x.val := hix
        have : v.val < (π i).val := hlt
        exact hiN' ((mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mpr ⟨by omega, by omega⟩)),
    show (Finset.univ.filter fun i : Fin n ↦
        decide (i ∉ π.gGapLevelExcedanceLetterPos g ℓ) = true ∧
          x ≤ i.castSucc ∧ τ (x.succAbove i) < τ x) = A \ B from by
      rw [hAB]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      refine ⟨fun ⟨hiN, hxi, hlt⟩ ↦ ⟨hiN, hxi, ?_⟩, fun ⟨hiN, hxi, hlt⟩ ↦ ⟨hiN, hxi, ?_⟩⟩ <;>
      · rw [gapLevelLiuInsertAt_apply_succAbove,
          formPerm_gapLevelLiuCycleList_notMem π g ℓ x (notMem_tail_of_notMem_excp π g ℓ x hiN),
          hτx, Fin.castSucc_lt_castSucc_iff] at *
        exact hlt,
    hx_fin, gapLevelLiuLabel_apply_excl π hg hℓ hn hvE]
  rw [← hx_fin]
  omega

/-- Generalized Liu insertion increments `gGapLevelDenert g ℓ` by `c.val`. -/
public theorem gGapLevelDenert_gapLevelLiuInsert {n g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : max g ℓ ≤ n + 1) (π : Perm (Fin n)) (c : Fin (n + 1)) :
    (gapLevelLiuInsert n g ℓ hg hℓ hn (π, c)).gGapLevelDenert g ℓ =
      π.gGapLevelDenert g ℓ + c.val := by
  rw [gapLevelLiuInsert_apply]
  set x := (π.gapLevelLiuLabel g ℓ hg hℓ hn).symm c
  have hcx : c.val = (π.gapLevelLiuLabel g ℓ hg hℓ hn x).val := by simp [x]
  rw [hcx]
  by_cases hrem : x ∈ π.gapLevelLiuRemSpaces g ℓ
  · exact gGapLevelDenert_insertAt_rem hg hℓ hn π hrem
  · by_cases hge : n + 1 - g ≤ x.val
    · exact gGapLevelDenert_insertAt_ge hg hℓ hn π hge
    · rw [mem_gapLevelLiuRemSpaces_iff] at hrem
      push Not at hrem
      obtain ⟨v, hvE, hvx⟩ := hrem (Nat.lt_of_not_ge hge)
      exact gGapLevelDenert_insertAt_excl hg hℓ hn π hvE hvx

/-- For every `1 ≤ g`, `1 ≤ ℓ`, `n : ℕ`, and `q : R`, the `gGapLevelDenert g ℓ` generating
polynomial equals the `inversionsSet.card` generating polynomial on `Perm (Fin n)`. -/
public theorem sum_pow_gGapLevelDenert_eq_sum_pow_card_inversionsSet {R : Type*} [CommSemiring R]
    {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (n : ℕ) (q : R) :
    ∑ σ : Perm (Fin n), q ^ σ.gGapLevelDenert g ℓ =
      ∑ σ : Perm (Fin n), q ^ σ.inversionsSet.card := by
  induction n with
  | zero => simp [Finset.univ_unique]
  | succ m ih =>
    by_cases hn : max g ℓ ≤ m + 1
    · rw [← (gapLevelLiuInsert m g ℓ hg hℓ hn).sum_comp, Fintype.sum_prod_type]
      simp_rw [gGapLevelDenert_gapLevelLiuInsert hg hℓ hn, pow_add, ← Finset.mul_sum,
        ← Finset.sum_mul, ih, sum_pow_card_inversionsSet_succ, mul_comm]
    · rcases lt_max_iff.mp (lt_of_not_ge hn) with hlt | hlt
      · exact Finset.sum_congr rfl fun σ _ ↦ by
          rw [gGapLevelDenert_eq_card_inversionsSet_of_le σ hlt.le ℓ]
      · exact Finset.sum_congr rfl fun σ _ ↦ by
          rw [gGapLevelDenert_eq_card_inversionsSet_of_lt σ g hlt]

/-- **Mahonianness of `gGapLevelDenert`**: for all `g, ℓ ≥ 1`, the $g$-gap $\ell$-level Denert
statistic `gGapLevelDenert g ℓ` is Mahonian on `Perm (Fin n)` for every `n : ℕ`. -/
public theorem gGapLevelDenert_isMahonian {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) :
    IsMahonian (fun {n} (σ : Perm (Fin n)) ↦ σ.gGapLevelDenert g ℓ) :=
  (isMahonian_iff_sum_pow.{0} _).mpr fun n _ _ q ↦
    (sum_pow_gGapLevelDenert_eq_sum_pow_card_inversionsSet hg hℓ n q).trans
      (sum_pow_card_inversionsSet_eq_qFactorial q n)

/-! ### Specialization to `ℓ = 1` and bivariate step recurrence -/

/-- At `ℓ = 1`, `gGapLevelExcedanceCount π g 1` equals
`(π.gGapLevelExcedanceLetterPos g 1).card`. -/
@[grind =]
public theorem gGapLevelExcedanceCount_one_eq_card {n g : ℕ} (π : Perm (Fin n)) :
    π.gGapLevelExcedanceCount g 1 = (π.gGapLevelExcedanceLetterPos g 1).card := by
  rw [gGapLevelExcedanceCount_def, gGapLevelExcedanceSet_one_right,
    gGapLevelExcedanceLetterPos_one_right]

/-- At `ℓ = 1`, `gapLevelLiuInsert` leaves `gGapLevelExcedanceCount g 1` unchanged when
`c.val ≤ π.gGapLevelExcedanceCount g 1 + (g - 1)` and increments it by `1` otherwise. -/
public theorem gGapLevelExcedanceCount_gapLevelLiuInsert_one {n g : ℕ} (hg : 1 ≤ g)
    (hn : max g 1 ≤ n + 1) (π : Perm (Fin n)) (c : Fin (n + 1)) :
    (gapLevelLiuInsert n g 1 hg le_rfl hn (π, c)).gGapLevelExcedanceCount g 1 =
      if c.val ≤ π.gGapLevelExcedanceCount g 1 + (g - 1) then π.gGapLevelExcedanceCount g 1
      else π.gGapLevelExcedanceCount g 1 + 1 := by
  rw [gapLevelLiuInsert_apply, gGapLevelExcedanceCount_one_eq_card,
    gGapLevelExcedanceCount_one_eq_card]
  set x := (π.gapLevelLiuLabel g 1 hg le_rfl hn).symm c
  set τ := gapLevelLiuInsertAt π g 1 x
  have hcard_excl :
      (π.gGapLevelExcl g 1).card = (π.gGapLevelExcedanceLetterPos g 1).card :=
    card_gGapLevelExcl π g 1
  have hx_excp : x ∈ τ.gGapLevelExcedanceLetterPos g 1 ↔
      ¬ (c.val ≤ (π.gGapLevelExcedanceLetterPos g 1).card + (g - 1)) := by
    rw [mem_gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_self_iff π hg hn x, ← hcard_excl]
    constructor
    · intro hx hle
      by_cases hc1 : c.val < g
      · have := gapLevelLiuLabel_symm_lt_g π hg le_rfl hn hc1
        have h2 := (mem_gapLevelLiuRemSpaces_iff π g 1 x).mp hx
        dsimp only [x] at h2
        omega
      · obtain ⟨v, hvE, hvx, _⟩ := gapLevelLiuLabel_symm_ge_g_lt_add π hg le_rfl hn
          (Nat.le_of_not_lt hc1) (by rw [hcard_excl]; omega)
        exact ((mem_gapLevelLiuRemSpaces_iff π g 1 x).mp hx).2 v hvE hvx.symm
    · intro hnot
      obtain ⟨hplt, hforall, _⟩ :=
        gapLevelLiuLabel_symm_ge_add π hg le_rfl hn (c := c) (by omega)
      exact (mem_gapLevelLiuRemSpaces_iff π g 1 x).mpr ⟨hplt, hforall⟩
  by_cases hle : c.val ≤ (π.gGapLevelExcedanceLetterPos g 1).card + (g - 1)
  · rw [ite_eq_left hle, gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_eq π g 1 x,
      ite_eq_right (by rwa [hx_excp, not_not]), Finset.card_map]
  · rw [ite_eq_right hle, gGapLevelExcedanceLetterPos_gapLevelLiuInsertAt_eq π g 1 x,
      ite_eq_left (hx_excp.mpr hle), Finset.card_insert_of_notMem (by simp), Finset.card_map]

/-- Bivariate step summation recurrence for
`(gGapLevelExcedanceCount · g 1, gGapLevelDenert · g 1)` over `Perm (Fin (n + 1))` valued in any
`AddCommMonoid M`. -/
public theorem sum_perm_succ_gGapLevelExcedanceCount_gGapLevelDenert_one {M : Type*}
    [AddCommMonoid M] {n g : ℕ} (hg : 1 ≤ g) (f : ℕ → ℕ → M) :
    ∑ τ : Perm (Fin (n + 1)), f (τ.gGapLevelExcedanceCount g 1) (τ.gGapLevelDenert g 1) =
      ∑ π : Perm (Fin n), ∑ c : Fin (n + 1),
        f (if c.val ≤ π.gGapLevelExcedanceCount g 1 + (g - 1)
            then π.gGapLevelExcedanceCount g 1 else π.gGapLevelExcedanceCount g 1 + 1)
          (π.gGapLevelDenert g 1 + c.val) := by
  by_cases hn : max g 1 ≤ n + 1
  · rw [← (gapLevelLiuInsert n g 1 hg le_rfl hn).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [gGapLevelExcedanceCount_gapLevelLiuInsert_one hg hn,
      gGapLevelDenert_gapLevelLiuInsert hg le_rfl hn]
  · have hgt : n + 1 < g := by have := max_eq_left hg; omega
    have hgt' : n < g := Nat.lt_of_succ_lt hgt
    rw [Finset.sum_congr rfl (fun τ _ ↦ by
        rw [gGapLevelExcedanceCount_eq_zero_of_lt τ (by omega),
          gGapLevelDenert_eq_card_inversionsSet_of_le τ hgt.le 1]),
      Finset.sum_congr rfl (fun π _ ↦ Finset.sum_congr rfl fun c _ ↦ by
        rw [gGapLevelExcedanceCount_eq_zero_of_lt π (by omega),
          gGapLevelDenert_eq_card_inversionsSet_of_le π hgt'.le 1,
          ite_eq_left (show c.val ≤ 0 + (g - 1) by omega)]),
      ← (insertMaxPermEquiv n).sum_comp, Fintype.sum_prod_type]
    simp_rw [insertMaxPermEquiv_apply, card_inversionsSet_insertMaxPerm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [show (∑ x : Fin (n + 1), f 0 (π.inversionsSet.card + (n - x.val))) =
        ∑ x : Fin (n + 1), f 0 (π.inversionsSet.card + (Fin.revPerm x).val) from
      Finset.sum_congr rfl fun x _ ↦ by
        simp only [Fin.revPerm_apply, Fin.val_rev]
        congr 2
        omega]
    exact Equiv.sum_comp Fin.revPerm (fun c : Fin (n + 1) ↦ f 0 (π.inversionsSet.card + c.val))

/-- Bivariate generating-polynomial step recurrence for
`(gGapLevelExcedanceCount · g 1, gGapLevelDenert · g 1)` over any commutative semiring `R`. -/
public theorem liu_bivariate_step {R : Type*} [CommSemiring R] (t q : R) {n g : ℕ} (hg : 1 ≤ g) :
    ∑ τ : Perm (Fin (n + 1)), t ^ τ.gGapLevelExcedanceCount g 1 * q ^ τ.gGapLevelDenert g 1 =
      ∑ π : Perm (Fin n), t ^ π.gGapLevelExcedanceCount g 1 * q ^ π.gGapLevelDenert g 1 *
        ∑ c : Fin (n + 1),
          (if c.val ≤ π.gGapLevelExcedanceCount g 1 + (g - 1) then (1 : R) else t) * q ^ c.val := by
  rw [sum_perm_succ_gGapLevelExcedanceCount_gGapLevelDenert_one hg (fun a b ↦ t ^ a * q ^ b)]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs <;> simp only [pow_add, pow_succ] <;> ring

/-- Closed-form `(1 - q)`-difference bivariate recurrence for
`(gGapLevelExcedanceCount · g 1, gGapLevelDenert · g 1)` over any commutative ring `R` when
`1 ≤ g ≤ n + 1`. -/
public theorem liu_bivariate_step_one_sub {R : Type*} [CommRing R] (t q : R) {n g : ℕ} (hg : 1 ≤ g)
    (hgn : g ≤ n + 1) :
    (1 - q) * ∑ τ : Perm (Fin (n + 1)),
        t ^ τ.gGapLevelExcedanceCount g 1 * q ^ τ.gGapLevelDenert g 1 =
      ∑ π : Perm (Fin n), t ^ π.gGapLevelExcedanceCount g 1 * q ^ π.gGapLevelDenert g 1 *
        (1 - t * q ^ (n + 1) - (1 - t) * q ^ (π.gGapLevelExcedanceCount g 1 + g)) := by
  rw [liu_bivariate_step t q hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hk : π.gGapLevelExcedanceCount g 1 + g ≤ n + 1 := by
    by_cases hgn' : g ≤ n
    · have := card_gGapLevelExcl_le (ℓ := 1) (g := g) π
      rw [card_gGapLevelExcl, ← gGapLevelExcedanceCount_one_eq_card] at this
      omega
    · rw [gGapLevelExcedanceCount_eq_zero_of_lt π (by omega)]
      omega
  have hsum : (∑ c : Fin (n + 1),
      (if c.val ≤ π.gGapLevelExcedanceCount g 1 + (g - 1) then (1 : R) else t) * q ^ c.val) =
      (1 - t) * ∑ i ∈ Finset.range (π.gGapLevelExcedanceCount g 1 + g), q ^ i +
        t * ∑ i ∈ Finset.range (n + 1), q ^ i := by
    rw [Fin.sum_univ_eq_sum_range (f := fun i ↦
        (if i ≤ π.gGapLevelExcedanceCount g 1 + (g - 1) then (1 : R) else t) * q ^ i)]
    have hl : ∑ i ∈ Finset.range (π.gGapLevelExcedanceCount g 1 + g),
        (if i ≤ π.gGapLevelExcedanceCount g 1 + (g - 1) then (1 : R) else t) * q ^ i =
        ∑ i ∈ Finset.range (π.gGapLevelExcedanceCount g 1 + g), q ^ i :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [ite_eq_left (by have := Finset.mem_range.mp hi; omega), one_mul]
    have hr : ∑ i ∈ Finset.range (n + 1) \ Finset.range (π.gGapLevelExcedanceCount g 1 + g),
        (if i ≤ π.gGapLevelExcedanceCount g 1 + (g - 1) then (1 : R) else t) * q ^ i =
        t * ∑ i ∈ Finset.range (n + 1) \ Finset.range (π.gGapLevelExcedanceCount g 1 + g),
          q ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by
        have := (Finset.mem_sdiff.mp hi).2
        rw [Finset.mem_range] at this
        rw [ite_eq_right (by omega)]
    rw [← Finset.sum_sdiff (Finset.range_mono hk)
      (f := fun i ↦
        (if i ≤ π.gGapLevelExcedanceCount g 1 + (g - 1) then (1 : R) else t) * q ^ i),
      hl, hr, ← Finset.sum_sdiff (Finset.range_mono hk) (f := fun i ↦ q ^ i)]
    ring
  have hpow : ∀ k : ℕ, (1 - q) * ∑ i ∈ Finset.range k, q ^ i = 1 - q ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  rw [hsum, show (1 - q) *
      (t ^ π.gGapLevelExcedanceCount g 1 * q ^ π.gGapLevelDenert g 1 *
        ((1 - t) * ∑ i ∈ Finset.range (π.gGapLevelExcedanceCount g 1 + g), q ^ i +
          t * ∑ i ∈ Finset.range (n + 1), q ^ i)) =
      t ^ π.gGapLevelExcedanceCount g 1 * q ^ π.gGapLevelDenert g 1 * ((1 - t) *
        ((1 - q) * ∑ i ∈ Finset.range (π.gGapLevelExcedanceCount g 1 + g), q ^ i) +
        t * ((1 - q) * ∑ i ∈ Finset.range (n + 1), q ^ i)) by ring, hpow, hpow]
  ring

end Equiv.Perm
