module

public import PaperLib.Combinatorics.Words.RunLength
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Contiguous Run-Block Decompositions, Order-`k` Run Statistics, and Multinomial Token Fibers

This module develops fixed-multiplicity word enumeration over arbitrary alphabets with decidable
equality, maximal contiguous `b`-run block sequences and classical run statistics on finite words
`List α`, and two canonical bijective token factorizations:

1. **Multinomial fixed-multiplicity fibers** (`List.wordsWithCount`, `List.card_wordsWithCount`):
   words `L : List α` supported in `s : Finset α` with `L.count a = c a` for all `a ∈ s` have exact
   cardinality `Nat.multinomial s c` without requiring `[Fintype α]`.
2. **Maximal contiguous run blocks and classical run statistics** (`List.runsOf`,
   `List.trailingRun`, `List.nonoverlapRunCount`, `List.exactRunCount`, `List.shortestRun`,
   `List.longestRunFreq`, `List.shortestRunFreq`): left-to-right block lengths, prefix monotonicity,
   and `List.nonoverlapRunCount_eq_sum_runsOf_div`.
3. **Canonical separator-block token factorization** (`List.separatorTokenEquiv`): bijection
   `List α ≃ List (ℕ × {a : α // a ≠ b}) × ℕ` with exact length, count, and run-statistic formulas.
4. **Order-`k` split-block factorization and renewal waiting times** (`List.orderKTokenEquiv`,
   `List.FinishesRthRunAtEnd`): bijection `List α ≃ List (OrderKToken α b k) × Fin k` (`0 < k`),
   pure-token run count `tokens.count none`, and unique terminal waiting-time decomposition.

## Main declarations

- `List.wordsWithCount`, `List.card_wordsWithCount`.
- `List.runsOf`, `List.trailingRun`, `List.nonoverlapRunCount`, `List.exactRunCount`,
  `List.shortestRun`, `List.longestRunFreq`, `List.shortestRunFreq`,
  `List.nonoverlapRunCount_eq_sum_runsOf_div`.
- `List.reconstructFromTokens`, `List.separatorTokens`, `List.separatorTokenEquiv`.
- `List.OrderKToken`, `List.reconstructOrderK`, `List.encodeOrderK`, `List.orderKTokenEquiv`,
  `List.FinishesRthRunAtEnd`, `List.finishesRthRunAtEnd_iff_exists_orderKTokens`,
  `List.finishesRthRunAtEnd_iff_existsUnique_orderKTokens`.

## References

* Jungtaek Oh, *Distribution of runs and patterns in four state trials*, arXiv:2211.00774 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

/-! ### 1. Multinomial Enumeration of Fixed-Multiplicity Word Fibers -/

section WordMultiplicity

variable {α : Type*} [DecidableEq α]

/-- Every word `L : List α` whose letters all lie in a finite set `s` has length equal to the sum
of its letter multiplicities over `s`. -/
lemma length_eq_sum_count_of_mem {s : Finset α} {L : List α} (h : ∀ x ∈ L, x ∈ s) :
    L.length = ∑ a ∈ s, L.count a := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∈ s := h x mem_cons_self
    have hxs : ∀ y ∈ xs, y ∈ s := fun y hy ↦ h y (mem_cons_of_mem x hy)
    have hcongr : ∀ a ∈ s, (x :: xs).count a = xs.count a + if x = a then 1 else 0 := fun a _ ↦ by
      by_cases hxa : x = a
      · subst x; simp
      · simp [count_cons_of_ne hxa, hxa]
    rw [length_cons, ih hxs, Finset.sum_congr rfl hcongr, Finset.sum_add_distrib]; simp [hx]

/-- The finite set of words `L : List α` supported in `s` in which each `a ∈ s` occurs with exact
multiplicity `L.count a = c a`. -/
def wordsWithCount (s : Finset α) (c : α → ℕ) : Finset (List α) :=
  (((Fintype.piFinset fun _ : Fin (∑ a ∈ s, c a) ↦ s).map
    ⟨List.ofFn, List.ofFn_injective⟩)).filter fun L ↦ ∀ a ∈ s, L.count a = c a

lemma wordsWithCount_def (s : Finset α) (c : α → ℕ) :
    wordsWithCount s c =
      (((Fintype.piFinset fun _ : Fin (∑ a ∈ s, c a) ↦ s).map
        ⟨List.ofFn, List.ofFn_injective⟩)).filter fun L ↦ ∀ a ∈ s, L.count a = c a := rfl

@[simp, grind =] lemma mem_wordsWithCount {s : Finset α} {c : α → ℕ} {L : List α} :
    L ∈ wordsWithCount s c ↔ (∀ x ∈ L, x ∈ s) ∧ ∀ a ∈ s, L.count a = c a := by
  rw [wordsWithCount_def, Finset.mem_filter, Finset.mem_map]
  refine ⟨?_, fun ⟨hmem, hcnt⟩ ↦ ?_⟩
  · rintro ⟨⟨f, hf, rfl⟩, hcnt⟩
    rw [Fintype.mem_piFinset] at hf
    exact ⟨fun x hx ↦ by obtain ⟨i, rfl⟩ := mem_ofFn.mp hx; exact hf i, hcnt⟩
  · have hlen : L.length = ∑ a ∈ s, c a :=
      (length_eq_sum_count_of_mem hmem).trans (Finset.sum_congr rfl hcnt)
    exact ⟨⟨fun i ↦ L[i.val]'(by omega), Fintype.mem_piFinset.mpr fun _ ↦ hmem _ (getElem_mem _),
      ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp⟩, hcnt⟩

/-- Every word in `wordsWithCount s c` has length `∑ a ∈ s, c a`. -/
lemma length_of_mem_wordsWithCount {s : Finset α} {c : α → ℕ} {L : List α}
    (hL : L ∈ wordsWithCount s c) : L.length = ∑ a ∈ s, c a :=
  (length_eq_sum_count_of_mem (mem_wordsWithCount.mp hL).1).trans
    (Finset.sum_congr rfl (mem_wordsWithCount.mp hL).2)

/-- Every letter outside `s` has multiplicity `0` in any word belonging to `wordsWithCount s c`. -/
lemma count_eq_zero_of_mem_wordsWithCount {s : Finset α} {c : α → ℕ} {L : List α} {a : α}
    (hL : L ∈ wordsWithCount s c) (ha : a ∉ s) : L.count a = 0 :=
  count_eq_zero.mpr fun hmem ↦ ha ((mem_wordsWithCount.mp hL).1 a hmem)

/-- `wordsWithCount s c` depends only on the values of `c` on `s`. -/
lemma wordsWithCount_congr {s : Finset α} {c₁ c₂ : α → ℕ} (h : ∀ a ∈ s, c₁ a = c₂ a) :
    wordsWithCount s c₁ = wordsWithCount s c₂ := by
  ext L; simp only [mem_wordsWithCount]
  exact ⟨fun ⟨hm, hc⟩ ↦ ⟨hm, fun a ha ↦ (hc a ha).trans (h a ha)⟩,
    fun ⟨hm, hc⟩ ↦ ⟨hm, fun a ha ↦ (hc a ha).trans (h a ha).symm⟩⟩

/-- Distinct multiplicity profiles on `s` determine disjoint word fibers. -/
lemma disjoint_wordsWithCount {s : Finset α} {c₁ c₂ : α → ℕ} (h : ∃ a ∈ s, c₁ a ≠ c₂ a) :
    _root_.Disjoint (wordsWithCount s c₁) (wordsWithCount s c₂) := by
  obtain ⟨a, ha, hne⟩ := h
  refine Finset.disjoint_left.mpr fun L h₁ h₂ ↦ hne ?_
  rw [← (mem_wordsWithCount.mp h₁).2 a ha, (mem_wordsWithCount.mp h₂).2 a ha]

@[simp] lemma wordsWithCount_empty (c : α → ℕ) : wordsWithCount (∅ : Finset α) c = {[]} := by
  ext L; simp only [mem_wordsWithCount, Finset.notMem_empty, Finset.mem_singleton]
  refine ⟨fun ⟨h, _⟩ ↦ ?_, by rintro rfl; simp⟩
  cases L with | nil => rfl | cons x _ => exact (h x mem_cons_self).elim

private lemma length_filter_of_mem_wordsWithCount {s : Finset α} {c : α → ℕ} {L : List α}
    (P : α → Bool) (hL : L ∈ wordsWithCount s c) :
    (L.filter P).length = ∑ a ∈ s with P a, c a := by
  obtain ⟨hmem, hcnt⟩ := mem_wordsWithCount.mp hL
  have haux : ∀ {M : List α}, (∀ x ∈ M, x ∈ s) →
      (M.filter P).length = ∑ a ∈ s with P a, M.count a := by
    intro M hM; induction M with
    | nil => simp
    | cons y ys ih =>
      have hy : y ∈ s := hM y mem_cons_self
      have hys : ∀ x ∈ ys, x ∈ s := fun x hx ↦ hM x (mem_cons_of_mem y hx)
      rw [filter_cons]; by_cases hPy : P y = true
      · have hmemP : y ∈ s.filter (fun x ↦ P x = true) := Finset.mem_filter.mpr ⟨hy, hPy⟩
        have hcongr : ∀ a ∈ s.filter (fun x ↦ P x = true),
            (y :: ys).count a = ys.count a + if y = a then 1 else 0 := fun a _ ↦ by
          by_cases hya : y = a
          · subst y; simp
          · simp [count_cons_of_ne hya, hya]
        simp only [hPy, ↓reduceIte, length_cons, ih hys, Finset.sum_congr rfl hcongr,
          Finset.sum_add_distrib]
        simp [hmemP]
      · have hcongr : ∀ a ∈ s.filter (fun x ↦ P x = true),
            (y :: ys).count a = ys.count a := fun a ha ↦
          count_cons_of_ne (by rintro rfl; exact hPy (Finset.mem_filter.mp ha).2)
        simp [hPy, ih hys, Finset.sum_congr rfl hcongr]
  exact (haux hmem).trans (Finset.sum_congr rfl fun a ha ↦ hcnt a (Finset.mem_filter.mp ha).1)

private def shiftDownFinset {n : ℕ} (P : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j.succ ∈ P

private lemma mem_shiftDownFinset {n : ℕ} {P : Finset (Fin (n + 1))} {j : Fin n} :
    j ∈ shiftDownFinset P ↔ j.succ ∈ P := by simp [shiftDownFinset]

private lemma card_fin_succ_eq {n : ℕ} (P : Finset (Fin (n + 1))) :
    P.card = (if (0 : Fin (n + 1)) ∈ P then 1 else 0) + (shiftDownFinset P).card := by
  have hpart : P = (if (0 : Fin (n + 1)) ∈ P then {(0 : Fin (n + 1))} else ∅) ∪
      (shiftDownFinset P).map ⟨Fin.succ, Fin.succ_injective n⟩ := by
    ext i; refine Fin.cases ?_ ?_ i
    · by_cases h0 : (0 : Fin (n + 1)) ∈ P <;> simp [h0]
    · intro j; by_cases h0 : (0 : Fin (n + 1)) ∈ P <;> simp [h0, mem_shiftDownFinset]
  have hdisj : _root_.Disjoint (if (0 : Fin (n + 1)) ∈ P then {(0 : Fin (n + 1))} else ∅)
      ((shiftDownFinset P).map ⟨Fin.succ, Fin.succ_injective n⟩) := by split_ifs <;> simp
  conv_lhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]; split_ifs <;> simp

private def posFinset (a : α) (n : ℕ) (L : List α) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ L[j.val]? = some a

private lemma zero_mem_posFinset_cons (a x : α) (n : ℕ) (xs : List α) :
    (0 : Fin (n + 1)) ∈ posFinset a (n + 1) (x :: xs) ↔ x = a := by simp [posFinset]

private lemma shiftDownFinset_posFinset_cons (a x : α) (n : ℕ) (xs : List α) :
    shiftDownFinset (posFinset a (n + 1) (x :: xs)) = posFinset a n xs := by
  ext j; simp [mem_shiftDownFinset, posFinset]

private lemma card_posFinset (a : α) :
    ∀ {n : ℕ} (L : List α), L.length = n → (posFinset a n L).card = L.count a
  | 0, [], _ => by simp [posFinset]
  | n + 1, x :: xs, hL => by
    rw [card_fin_succ_eq, shiftDownFinset_posFinset_cons, card_posFinset a xs (Nat.succ.inj hL)]
    simp only [zero_mem_posFinset_cons]
    by_cases hxa : x = a
    · subst x; simp [Nat.add_comm]
    · simp [count_cons_of_ne hxa, hxa]

private def interleaveAt (a : α) : (n : ℕ) → Finset (Fin n) → List α → List α
  | 0, _, _ => []
  | n + 1, P, L' =>
    if (0 : Fin (n + 1)) ∈ P then a :: interleaveAt a n (shiftDownFinset P) L'
    else match L' with | [] => [] | x :: xs => x :: interleaveAt a n (shiftDownFinset P) xs

private lemma interleaveAt_posFinset_filter (a : α) :
    ∀ {n : ℕ} (L : List α), L.length = n →
      interleaveAt a n (posFinset a n L) (L.filter (· != a)) = L
  | 0, [], _ => rfl
  | n + 1, x :: xs, hL => by
    by_cases hxa : x = a
    · subst x
      simp only [interleaveAt, zero_mem_posFinset_cons, ↓reduceIte, shiftDownFinset_posFinset_cons,
        filter_cons, bne_self_eq_false, Bool.false_eq_true]
      exact congrArg (a :: ·) (interleaveAt_posFinset_filter a xs (Nat.succ.inj hL))
    · simp only [interleaveAt, zero_mem_posFinset_cons, hxa, ↓reduceIte,
        shiftDownFinset_posFinset_cons, filter_cons, bne_iff_ne.mpr hxa]
      exact congrArg (x :: ·) (interleaveAt_posFinset_filter a xs (Nat.succ.inj hL))

private lemma interleaveAt_spec (a : α) :
    ∀ (n : ℕ) (P : Finset (Fin n)) (L' : List α),
      P.card + L'.length = n → a ∉ L' →
      (interleaveAt a n P L').length = n ∧
        (interleaveAt a n P L').filter (· != a) = L' ∧
        posFinset a n (interleaveAt a n P L') = P
  | 0, P, L', hsum, _ => by
    obtain rfl : P = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain rfl : L' = [] := length_eq_zero_iff.mp (by omega)
    exact ⟨rfl, rfl, by ext j; exact Fin.elim0 j⟩
  | n + 1, P, L', hsum, haL' => by
    have hcard := card_fin_succ_eq P
    by_cases h0 : (0 : Fin (n + 1)) ∈ P
    · simp only [h0, ↓reduceIte] at hcard
      obtain ⟨hlen', hfilt', hpos'⟩ :=
        interleaveAt_spec a n (shiftDownFinset P) L' (by omega) haL'
      refine ⟨by simp [interleaveAt, h0, hlen'], by simp [interleaveAt, h0, hfilt'], ?_⟩
      ext i; refine Fin.cases (by simp [interleaveAt, h0, posFinset]) (fun j ↦ ?_) i
      simp only [interleaveAt, h0, ↓reduceIte]
      rw [← mem_shiftDownFinset, shiftDownFinset_posFinset_cons, hpos', mem_shiftDownFinset]
    · simp only [h0, ↓reduceIte, Nat.zero_add] at hcard
      have hle : (shiftDownFinset P).card ≤ n := by
        simpa using Finset.card_le_univ (shiftDownFinset P)
      cases L' with
      | nil => simp at hsum; omega
      | cons x xs =>
        have hxa : x ≠ a := by rintro rfl; exact haL' mem_cons_self
        have ha_xs : a ∉ xs := fun h ↦ haL' (mem_cons_of_mem x h)
        have hsum' : (shiftDownFinset P).card + xs.length = n := by
          simp only [length_cons] at hsum; omega
        obtain ⟨hlen', hfilt', hpos'⟩ := interleaveAt_spec a n (shiftDownFinset P) xs hsum' ha_xs
        refine ⟨by simp [interleaveAt, h0, hlen'],
          by simp [interleaveAt, h0, bne_iff_ne.mpr hxa, hfilt'], ?_⟩
        ext i; refine Fin.cases (by simp [interleaveAt, h0, posFinset, hxa]) (fun j ↦ ?_) i
        simp only [interleaveAt, h0, ↓reduceIte]
        rw [← mem_shiftDownFinset, shiftDownFinset_posFinset_cons, hpos', mem_shiftDownFinset]

private lemma count_filter_bne {L : List α} {a b : α} (hba : b ≠ a) :
    (L.filter (· != a)).count b = L.count b := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst x; simp [count_cons_of_ne hba.symm, ih]
    · simp [bne_iff_ne.mpr hxa, count_cons, ih]

/-- The number of words over `s` in which each letter `a ∈ s` appears exactly `c a` times equals
the multinomial coefficient `Nat.multinomial s c`. -/
theorem card_wordsWithCount (s : Finset α) (c : α → ℕ) :
    (wordsWithCount s c).card = Nat.multinomial s c := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    let N := c a + ∑ b ∈ s, c b
    have hN : (∑ b ∈ s.cons a ha, c b) = N := Finset.sum_cons ha
    have hbij : (wordsWithCount (s.cons a ha) c).card =
        (((Finset.univ : Finset (Fin N)).powersetCard (c a)) ×ˢ wordsWithCount s c).card := by
      refine Finset.card_bij (fun L _ ↦ (posFinset a N L, L.filter (· != a)))
        (fun L hL ↦ ?_) (fun L₁ hL₁ L₂ hL₂ heq ↦ ?_) (fun ⟨P, L'⟩ hPL' ↦ ?_)
      · obtain ⟨hmem, hcnt⟩ := mem_wordsWithCount.mp hL
        have hlenL : L.length = N := (length_of_mem_wordsWithCount hL).trans hN
        rw [Finset.mem_product, Finset.mem_powersetCard, mem_wordsWithCount]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_, ?_⟩
        · rw [card_posFinset a L hlenL, hcnt a (Finset.mem_cons_self a s)]
        · intro x hx; obtain ⟨hxL, hxne⟩ := mem_filter.mp hx
          rcases Finset.mem_cons.mp (hmem x hxL) with rfl | hxs
          · simp at hxne
          · exact hxs
        · intro b hb; have hba : b ≠ a := by rintro rfl; exact ha hb
          rw [count_filter_bne hba, hcnt b (Finset.mem_cons_of_mem hb)]
      · have hlen₁ : L₁.length = N := (length_of_mem_wordsWithCount hL₁).trans hN
        have hlen₂ : L₂.length = N := (length_of_mem_wordsWithCount hL₂).trans hN
        obtain ⟨hP, hF⟩ := Prod.mk.inj heq
        rw [← interleaveAt_posFinset_filter a L₁ hlen₁,
          ← interleaveAt_posFinset_filter a L₂ hlen₂, hP, hF]
      · rw [Finset.mem_product, Finset.mem_powersetCard] at hPL'
        obtain ⟨⟨_, hPcard⟩, hL'⟩ := hPL'
        obtain ⟨hmemL', hcntL'⟩ := mem_wordsWithCount.mp hL'
        have hsum : P.card + L'.length = N := by rw [hPcard, length_of_mem_wordsWithCount hL']
        obtain ⟨hlenI, hfiltI, hposI⟩ :=
          interleaveAt_spec a N P L' hsum (fun h ↦ ha (hmemL' a h))
        refine ⟨interleaveAt a N P L', mem_wordsWithCount.mpr ⟨?_, ?_⟩, Prod.ext hposI hfiltI⟩
        · intro x hx; by_cases hxa : x = a
          · subst x; exact Finset.mem_cons_self _ s
          · have hxfilt : x ∈ L' := hfiltI ▸ mem_filter.mpr ⟨hx, bne_iff_ne.mpr hxa⟩
            exact Finset.mem_cons_of_mem (hmemL' x hxfilt)
        · intro b hb; rcases Finset.mem_cons.mp hb with rfl | hbs
          · rw [← card_posFinset b (interleaveAt b N P L') hlenI, hposI, hPcard]
          · have hba : b ≠ a := by rintro rfl; exact ha hbs
            rw [← count_filter_bne hba, hfiltI, hcntL' b hbs]
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      ih, Nat.multinomial_cons]

end WordMultiplicity

/-! ### 2. Maximal Contiguous `b`-Runs and Classical Run Statistics -/

section RunBlocks

variable {α : Type*} [DecidableEq α]

/-- The list of positive lengths of maximal contiguous `b`-runs of `w`, ordered left-to-right. -/
def runsOf (b : α) : List α → List ℕ
  | [] => []
  | x :: xs =>
    if x = b then
      match xs with
      | y :: _ =>
        if y = b then match runsOf b xs with | [] => [1] | r :: rs => (r + 1) :: rs
        else 1 :: runsOf b xs
      | [] => [1]
    else runsOf b xs

lemma runsOf_def (b : α) (w : List α) :
    runsOf b w = match w with
      | [] => []
      | x :: xs =>
        if x = b then
          match xs with
          | y :: _ =>
            if y = b then match runsOf b xs with | [] => [1] | r :: rs => (r + 1) :: rs
            else 1 :: runsOf b xs
          | [] => [1]
        else runsOf b xs := by cases w <;> rfl

@[simp, grind =] lemma runsOf_nil (b : α) : runsOf b [] = [] := rfl

@[simp, grind =] lemma runsOf_singleton_self (b : α) : runsOf b [b] = [1] := by simp [runsOf]

@[simp, grind =] lemma runsOf_cons_of_ne {x b : α} (h : x ≠ b) (xs : List α) :
    runsOf b (x :: xs) = runsOf b xs := by simp [runsOf, h]

@[simp, grind =] lemma runsOf_cons_self_cons_of_ne {a b : α} (h : a ≠ b) (xs : List α) :
    runsOf b (b :: a :: xs) = 1 :: runsOf b xs := by simp [runsOf, h]

/-- Peeling the initial maximal `b`-run from `b :: xs` yields `leadingRun b (b :: xs)` followed by
`runsOf b` of the remaining suffix. -/
lemma runsOf_cons_self (b : α) (xs : List α) :
    runsOf b (b :: xs) =
      leadingRun b (b :: xs) :: runsOf b ((b :: xs).drop (leadingRun b (b :: xs))) := by
  induction xs with
  | nil => simp [runsOf]
  | cons y ys ih =>
    by_cases hy : y = b
    · subst y; conv_lhs => rw [runsOf]
      simp only [↓reduceIte, ih]; rw [leadingRun_cons_self b (b :: ys), drop_succ_cons]
    · simp [runsOf, hy]

private lemma leadingRun_replicate_append (b : α) (r : ℕ) (xs : List α) :
    leadingRun b (replicate r b ++ xs) = r + leadingRun b xs := by
  induction r with
  | zero => simp
  | succ r ih => simp [replicate_succ, ih, Nat.succ_add]

/-- A pure block `replicate r b` of positive length `0 < r` has run-block sequence `[r]`. -/
lemma runsOf_replicate {b : α} {r : ℕ} (hr : 0 < r) : runsOf b (replicate r b) = [r] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [replicate_succ, runsOf_cons_self, ← replicate_succ, leadingRun_replicate, drop_replicate,
    Nat.sub_self, replicate_zero, runsOf_nil]

/-- Prepending `replicate r b ++ [a]` (`0 < r`, `a ≠ b`) prepends `r` to `runsOf b xs`. -/
lemma runsOf_replicate_append_cons_of_ne {a b : α} {r : ℕ} (hr : 0 < r) (ha : a ≠ b)
    (xs : List α) : runsOf b (replicate r b ++ a :: xs) = r :: runsOf b xs := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hlead : leadingRun b (replicate (m + 1) b ++ a :: xs) = m + 1 := by
    rw [leadingRun_replicate_append, leadingRun_cons_of_ne ha, Nat.add_zero]
  rw [replicate_succ, cons_append, runsOf_cons_self, ← cons_append, ← replicate_succ, hlead,
    drop_left' length_replicate, runsOf_cons_of_ne ha]

/-- Splitting a word across a separator letter `a ≠ b` concatenates its `b`-run sequences. -/
theorem runsOf_append_of_ne_left {a b : α} (ha : a ≠ b) (u v : List α) :
    runsOf b (u ++ a :: v) = runsOf b u ++ runsOf b v := by
  induction u with
  | nil => simp [runsOf_cons_of_ne ha]
  | cons x xs ih =>
    by_cases hxb : x = b
    · subst x; cases xs with
      | nil => simp [runsOf_cons_self_cons_of_ne ha]
      | cons y ys =>
        by_cases hyb : y = b
        · subst y
          obtain ⟨r, rs, hruns⟩ : ∃ r rs, runsOf b (b :: ys) = r :: rs :=
            ⟨_, _, runsOf_cons_self b ys⟩
          have ih' : runsOf b ((b :: ys) ++ a :: v) = r :: (rs ++ runsOf b v) := by
            rw [ih, hruns, cons_append]
          conv_lhs => rw [cons_append, cons_append, runsOf]
          simp only [↓reduceIte]; rw [← cons_append, ih']
          conv_rhs => rw [runsOf]
          simp [hruns]
        · rw [cons_append, runsOf_cons_of_ne hyb, runsOf_cons_of_ne hyb] at ih
          rw [cons_append, cons_append, runsOf_cons_self_cons_of_ne hyb, ih,
            runsOf_cons_self_cons_of_ne hyb, cons_append]
    · simp [cons_append, runsOf_cons_of_ne hxb, ih]

/-- Every entry of `runsOf b w` is strictly positive. -/
lemma pos_of_mem_runsOf {b : α} {w : List α} {r : ℕ} (hr : r ∈ runsOf b w) : 0 < r := by
  induction hlen : w.length using Nat.strongRecOn generalizing w with
  | ind n ih =>
    subst hlen; cases w with
    | nil => simp at hr
    | cons x xs =>
      by_cases hxb : x = b
      · subst x; rw [runsOf_cons_self] at hr
        rcases mem_cons.mp hr with rfl | htail
        · rw [leadingRun_cons_self]; omega
        · refine ih _ ?_ htail rfl; rw [length_drop, leadingRun_cons_self, length_cons]; omega
      · rw [runsOf_cons_of_ne hxb] at hr; exact ih xs.length (Nat.lt_succ_self _) hr rfl

/-- The run-block sequence `runsOf b w` is empty if and only if `b ∉ w`. -/
@[simp] lemma runsOf_eq_nil_iff {b : α} {w : List α} : runsOf b w = [] ↔ b ∉ w := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    by_cases hxb : x = b
    · subst x; simp [runsOf_cons_self]
    · rw [runsOf_cons_of_ne hxb, ih, mem_cons, not_or]; simp [Ne.symm hxb]

/-- The sum of all maximal `b`-run lengths of `w` equals the total multiplicity `w.count b`. -/
theorem sum_runsOf_eq_count (b : α) (w : List α) : (runsOf b w).sum = w.count b := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    by_cases hxb : x = b
    · subst x; cases xs with
      | nil => simp
      | cons y ys =>
        by_cases hyb : y = b
        · subst y
          obtain ⟨r, rs, hruns⟩ : ∃ r rs, runsOf b (b :: ys) = r :: rs :=
            ⟨_, _, runsOf_cons_self b ys⟩
          rw [hruns, sum_cons] at ih; conv_lhs => rw [runsOf]
          simp only [↓reduceIte, hruns, sum_cons]; rw [count_cons_self]; omega
        · rw [runsOf_cons_of_ne hyb, count_cons_of_ne hyb] at ih
          rw [runsOf_cons_self_cons_of_ne hyb, sum_cons, ih, count_cons_self,
            count_cons_of_ne hyb]; omega
    · rw [runsOf_cons_of_ne hxb, ih, count_cons_of_ne hxb]

private lemma le_foldr_max_of_mem {x : ℕ} {L : List ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    rcases mem_cons.mp hx with rfl | hys
    · exact le_max_left _ _
    · exact (ih hys).trans (le_max_right _ _)

private lemma foldr_max_mem : ∀ {L : List ℕ}, L ≠ [] → L.foldr max 0 ∈ L
  | [], h => absurd rfl h
  | [x], _ => by simp
  | x :: y :: ys, _ => by
    rw [foldr_cons]; rcases max_choice x ((y :: ys).foldr max 0) with h | h <;> rw [h]
    · exact mem_cons_self
    · exact mem_cons_of_mem x (foldr_max_mem (cons_ne_nil y ys))

/-- The longest `b`-run of `w` equals the maximum entry `(runsOf b w).foldr max 0` of
`runsOf b w`. -/
theorem longestRun_eq_foldr_max_runsOf (b : α) (w : List α) :
    longestRun b w = (runsOf b w).foldr max 0 := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    by_cases hxb : x = b
    · subst x; cases xs with
      | nil => simp
      | cons y ys =>
        by_cases hyb : y = b
        · subst y; have hruns := runsOf_cons_self b ys
          rw [hruns, foldr_cons] at ih
          rw [longestRun_cons, leadingRun_cons_self b (b :: ys), ih]; conv_rhs => rw [runsOf]
          simp only [↓reduceIte, hruns, foldr_cons]; omega
        · rw [longestRun_cons_of_ne hyb, runsOf_cons_of_ne hyb] at ih
          rw [longestRun_cons, longestRun_cons_of_ne hyb, runsOf_cons_self_cons_of_ne hyb,
            foldr_cons, ← ih]; simp [hyb]
    · rw [longestRun_cons_of_ne hxb, runsOf_cons_of_ne hxb, ih]

/-- Every maximal `b`-run length in `runsOf b w` is bounded above by `longestRun b w`. -/
lemma le_longestRun_of_mem_runsOf {b : α} {w : List α} {r : ℕ} (hr : r ∈ runsOf b w) :
    r ≤ longestRun b w := longestRun_eq_foldr_max_runsOf b w ▸ le_foldr_max_of_mem hr

/-- Whenever `b ∈ w`, `longestRun b w` occurs as an entry of `runsOf b w`. -/
lemma mem_runsOf_longestRun {b : α} {w : List α} (hb : b ∈ w) : longestRun b w ∈ runsOf b w := by
  rw [longestRun_eq_foldr_max_runsOf]
  exact foldr_max_mem (fun hnil ↦ (runsOf_eq_nil_iff.mp hnil) hb)

/-- The length of the maximal suffix of `w` consisting entirely of copies of `b`. -/
def trailingRun (b : α) (w : List α) : ℕ := leadingRun b w.reverse

lemma trailingRun_def (b : α) (w : List α) : trailingRun b w = leadingRun b w.reverse := rfl

@[simp, grind =] lemma trailingRun_nil (b : α) : trailingRun b [] = 0 := rfl

@[simp, grind =] lemma trailingRun_replicate (b : α) (n : ℕ) :
    trailingRun b (replicate n b) = n := by simp [trailingRun]

@[simp, grind =] lemma trailingRun_append_singleton_self (b : α) (w : List α) :
    trailingRun b (w ++ [b]) = trailingRun b w + 1 := by simp [trailingRun]

lemma trailingRun_append_singleton_of_ne {a b : α} (ha : a ≠ b) (w : List α) :
    trailingRun b (w ++ [a]) = 0 := by simp [trailingRun, leadingRun_cons_of_ne ha]

lemma trailingRun_le_length (b : α) (w : List α) : trailingRun b w ≤ w.length := by
  simpa [trailingRun] using leadingRun_le_length b w.reverse

private lemma leadingRun_append_cons_of_ne {a b : α} (ha : a ≠ b) (u v : List α) :
    leadingRun b (u ++ a :: v) = leadingRun b u := by
  induction u with
  | nil => simp [leadingRun_cons_of_ne ha]
  | cons x xs ih =>
    by_cases hxb : x = b
    · subst x; simp [ih]
    · simp [leadingRun_cons_of_ne hxb]

/-- A separator `a ≠ b` shields `trailingRun b` from any prefix to its left. -/
lemma trailingRun_append_cons_of_ne {a b : α} (ha : a ≠ b) (u v : List α) :
    trailingRun b (u ++ a :: v) = trailingRun b v := by
  rw [trailingRun_def, trailingRun_def, reverse_append, reverse_cons, append_assoc,
    singleton_append]
  exact leadingRun_append_cons_of_ne ha v.reverse u.reverse

/-- Auxiliary left-to-right renewal counter for nonoverlapping order-`k` `b`-runs, starting with
`cur` already-accumulated consecutive copies of `b`. -/
def nonoverlapRunCountAux (b : α) (k cur : ℕ) : List α → ℕ
  | [] => 0
  | x :: xs =>
    if x = b then
      if cur + 1 = k then 1 + nonoverlapRunCountAux b k 0 xs
      else nonoverlapRunCountAux b k (cur + 1) xs
    else nonoverlapRunCountAux b k 0 xs

private def nonoverlapRunRem (b : α) (k cur : ℕ) : List α → ℕ
  | [] => cur
  | x :: xs =>
    if x = b then
      if cur + 1 = k then nonoverlapRunRem b k 0 xs else nonoverlapRunRem b k (cur + 1) xs
    else nonoverlapRunRem b k 0 xs

/-- Feller's nonoverlapping order-`k` `b`-run count on a finite word `w` (`0` when `k = 0`). -/
def nonoverlapRunCount (b : α) (k : ℕ) (w : List α) : ℕ :=
  if k = 0 then 0 else nonoverlapRunCountAux b k 0 w

lemma nonoverlapRunCount_def (b : α) (k : ℕ) (w : List α) :
    nonoverlapRunCount b k w = if k = 0 then 0 else nonoverlapRunCountAux b k 0 w := rfl

@[simp, grind =] lemma nonoverlapRunCount_nil (b : α) (k : ℕ) :
    nonoverlapRunCount b k [] = 0 := by simp [nonoverlapRunCount, nonoverlapRunCountAux]

@[simp, grind =] lemma nonoverlapRunCount_zero (b : α) (w : List α) :
    nonoverlapRunCount b 0 w = 0 := rfl

@[simp, grind =] lemma nonoverlapRunCount_cons_of_ne {x b : α} (h : x ≠ b) (k : ℕ) (xs : List α) :
    nonoverlapRunCount b k (x :: xs) = nonoverlapRunCount b k xs := by
  by_cases hk : k = 0 <;> simp [nonoverlapRunCount, nonoverlapRunCountAux, hk, h]

private lemma nonoverlapRunCountAux_append (b : α) (k cur : ℕ) (u v : List α) :
    nonoverlapRunCountAux b k cur (u ++ v) =
      nonoverlapRunCountAux b k cur u +
        nonoverlapRunCountAux b k (nonoverlapRunRem b k cur u) v := by
  induction u generalizing cur with
  | nil => simp [nonoverlapRunCountAux, nonoverlapRunRem]
  | cons x xs ih =>
    simp only [cons_append, nonoverlapRunCountAux, nonoverlapRunRem]
    split_ifs <;> simp [ih, Nat.add_assoc]

/-- Prefix monotonicity of Feller's nonoverlapping order-`k` run count. -/
theorem nonoverlapRunCount_prefix_mono (b : α) (k : ℕ) {u w : List α} (h : u <+: w) :
    nonoverlapRunCount b k u ≤ nonoverlapRunCount b k w := by
  obtain ⟨v, rfl⟩ := h
  by_cases hk : k = 0
  · simp [hk]
  · simp only [nonoverlapRunCount, hk, ↓reduceIte, nonoverlapRunCountAux_append]
    exact Nat.le_add_right _ _

private lemma nonoverlapRunCountAux_replicate (b : α) {k : ℕ} (hk : 0 < k) :
    ∀ (r cur : ℕ), cur < k →
      nonoverlapRunCountAux b k cur (replicate r b) = (cur + r) / k ∧
        nonoverlapRunRem b k cur (replicate r b) = (cur + r) % k
  | 0, cur, hcur => by
    simp [nonoverlapRunCountAux, nonoverlapRunRem, Nat.div_eq_of_lt hcur, Nat.mod_eq_of_lt hcur]
  | r + 1, cur, _ => by
    rw [replicate_succ]; simp only [nonoverlapRunCountAux, nonoverlapRunRem, ↓reduceIte]
    by_cases heq : cur + 1 = k
    · obtain ⟨ihc, ihr⟩ := nonoverlapRunCountAux_replicate b hk r 0 hk
      rw [Nat.zero_add] at ihc ihr
      have hsum : cur + (r + 1) = r + k := by omega
      have hdiv : (cur + (r + 1)) / k = 1 + r / k := by
        rw [hsum, Nat.add_div_right r hk, Nat.add_comm]
      have hmod : (cur + (r + 1)) % k = r % k := by rw [hsum, Nat.add_mod_right]
      simp [heq, ihc, ihr, hdiv, hmod]
    · obtain ⟨ihc, ihr⟩ := nonoverlapRunCountAux_replicate b hk r (cur + 1) (by omega)
      have hsum : cur + 1 + r = cur + (r + 1) := by omega
      simp [heq, ihc, ihr, hsum]

/-- Left-to-right renewal step: for `0 < k`, prepending `replicate k b` increments
`nonoverlapRunCount b k` by `1`. -/
lemma nonoverlapRunCount_replicate_append {b : α} {k : ℕ} (hk : 0 < k) (w : List α) :
    nonoverlapRunCount b k (replicate k b ++ w) = 1 + nonoverlapRunCount b k w := by
  obtain ⟨hc, hr⟩ := nonoverlapRunCountAux_replicate b hk k 0 hk
  simp only [Nat.zero_add, Nat.div_self hk, Nat.mod_self] at hc hr
  simp [nonoverlapRunCount, hk.ne', nonoverlapRunCountAux_append, hc, hr]

/-- For `a ≠ b`, a leading `b`-block `replicate r b` followed by `a` contributes `r / k` to
`nonoverlapRunCount b k`. -/
lemma nonoverlapRunCount_replicate_append_cons_of_ne {a b : α} (ha : a ≠ b) (k r : ℕ)
    (w : List α) :
    nonoverlapRunCount b k (replicate r b ++ a :: w) = r / k + nonoverlapRunCount b k w := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · obtain ⟨hc, _⟩ := nonoverlapRunCountAux_replicate b (Nat.pos_of_ne_zero hk0) r 0
      (Nat.pos_of_ne_zero hk0)
    simp only [Nat.zero_add] at hc
    simp [nonoverlapRunCount, hk0, nonoverlapRunCountAux_append, hc, nonoverlapRunCountAux, ha]

@[simp, grind =] lemma nonoverlapRunCount_replicate (b : α) (k r : ℕ) :
    nonoverlapRunCount b k (replicate r b) = r / k := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · obtain ⟨hc, _⟩ := nonoverlapRunCountAux_replicate b (Nat.pos_of_ne_zero hk0) r 0
      (Nat.pos_of_ne_zero hk0)
    simp [nonoverlapRunCount, hk0, hc]

private lemma take_leadingRun_eq_replicate (b : α) (w : List α) :
    w.take (leadingRun b w) = replicate (leadingRun b w) b := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    by_cases hxb : x = b
    · subst x; rw [leadingRun_cons_self, take_succ_cons, ih, replicate_succ]
    · simp [leadingRun_cons_of_ne hxb]

private lemma leadingRun_drop_leadingRun (b : α) (w : List α) :
    leadingRun b (w.drop (leadingRun b w)) = 0 := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    by_cases hxb : x = b
    · subst x; rw [leadingRun_cons_self, drop_succ_cons, ih]
    · simp [leadingRun_cons_of_ne hxb]

/-- Feller's nonoverlapping order-`k` run count equals the sum of floor quotients `r / k` across
the maximal contiguous `b`-runs `r ∈ runsOf b w`. -/
theorem nonoverlapRunCount_eq_sum_runsOf_div (b : α) (k : ℕ) (w : List α) :
    nonoverlapRunCount b k w = ((runsOf b w).map (· / k)).sum := by
  induction hlen : w.length using Nat.strongRecOn generalizing w with
  | ind n ih =>
    subst hlen; cases w with
    | nil => simp
    | cons x xs =>
      by_cases hxb : x = b
      · subst x; set r := leadingRun b (b :: xs)
        have hr_pos : 0 < r := by simp [r]
        have hdecomp : b :: xs = replicate r b ++ (b :: xs).drop r := by
          conv_lhs => rw [← take_append_drop r (b :: xs), take_leadingRun_eq_replicate b (b :: xs)]
        have hdrop0 : leadingRun b ((b :: xs).drop r) = 0 := leadingRun_drop_leadingRun b (b :: xs)
        cases hrest : (b :: xs).drop r with
        | nil =>
          rw [hrest, append_nil] at hdecomp
          rw [hdecomp, nonoverlapRunCount_replicate, runsOf_replicate hr_pos]; simp
        | cons a ys =>
          rw [hrest] at hdrop0 hdecomp
          have ha : a ≠ b := by rintro rfl; rw [leadingRun_cons_self] at hdrop0; omega
          have hlt : ys.length < (b :: xs).length := by
            have := congrArg length hdecomp
            simp only [length_cons, length_append, length_replicate] at this ⊢; omega
          rw [hdecomp, nonoverlapRunCount_replicate_append_cons_of_ne ha,
            runsOf_replicate_append_cons_of_ne hr_pos ha, map_cons, sum_cons,
            ih ys.length hlt ys rfl]
      · rw [nonoverlapRunCount_cons_of_ne hxb, runsOf_cons_of_ne hxb]
        exact ih xs.length (Nat.lt_succ_self _) xs rfl

/-- Mood's count of maximal contiguous `b`-runs of exact length `k` in `w`. -/
def exactRunCount (b : α) (k : ℕ) (w : List α) : ℕ := (runsOf b w).count k

lemma exactRunCount_def (b : α) (k : ℕ) (w : List α) :
    exactRunCount b k w = (runsOf b w).count k := rfl

@[simp, grind =] lemma exactRunCount_nil (b : α) (k : ℕ) : exactRunCount b k [] = 0 := rfl

@[simp, grind =] lemma exactRunCount_zero (b : α) (w : List α) : exactRunCount b 0 w = 0 :=
  count_eq_zero.mpr fun h0 ↦ (pos_of_mem_runsOf h0).ne' rfl

/-- The length of the shortest maximal contiguous `b`-run in `w` (`0` when `b ∉ w`). -/
def shortestRun (b : α) (w : List α) : ℕ :=
  match runsOf b w with | [] => 0 | r :: rs => rs.foldr min r

lemma shortestRun_def (b : α) (w : List α) :
    shortestRun b w = match runsOf b w with | [] => 0 | r :: rs => rs.foldr min r := rfl

@[simp, grind =] lemma shortestRun_nil (b : α) : shortestRun b [] = 0 := rfl

private lemma foldr_min_le_of_mem (r : ℕ) :
    ∀ (rs : List ℕ) {x : ℕ}, x ∈ r :: rs → rs.foldr min r ≤ x
  | [], x, hx => by simp only [mem_singleton] at hx; subst x; exact le_rfl
  | y :: ys, x, hx => by
    rw [foldr_cons]; rcases mem_cons.mp hx with hxr | htail
    · subst x; exact (min_le_right y _).trans (foldr_min_le_of_mem r ys mem_cons_self)
    · rcases mem_cons.mp htail with hxy | hys
      · subst x; exact min_le_left y _
      · exact (min_le_right y _).trans (foldr_min_le_of_mem r ys (mem_cons_of_mem r hys))

private lemma foldr_min_mem (r : ℕ) : ∀ (rs : List ℕ), rs.foldr min r ∈ r :: rs
  | [] => mem_cons_self
  | y :: ys => by
    rw [foldr_cons]; rcases min_choice y (ys.foldr min r) with h | h <;> rw [h]
    · exact mem_cons_of_mem r mem_cons_self
    · rcases mem_cons.mp (foldr_min_mem r ys) with hhead | htail
      · rw [hhead]; exact mem_cons_self
      · exact mem_cons_of_mem r (mem_cons_of_mem y htail)

/-- `shortestRun b w` is a lower bound on every maximal `b`-run length in `runsOf b w`. -/
lemma shortestRun_le_of_mem_runsOf {b : α} {w : List α} {r : ℕ} (hr : r ∈ runsOf b w) :
    shortestRun b w ≤ r := by
  rw [shortestRun_def]; cases h : runsOf b w with
  | nil => rw [h] at hr; cases hr
  | cons r₀ rs => exact foldr_min_le_of_mem r₀ rs (h ▸ hr)

/-- Whenever `b ∈ w`, `shortestRun b w` occurs as an entry of `runsOf b w`. -/
lemma mem_runsOf_shortestRun {b : α} {w : List α} (hb : b ∈ w) :
    shortestRun b w ∈ runsOf b w := by
  rw [shortestRun_def]; cases h : runsOf b w with
  | nil => exact absurd hb (runsOf_eq_nil_iff.mp h)
  | cons r₀ rs => exact foldr_min_mem r₀ rs

/-- `shortestRun b w` vanishes if and only if `b ∉ w`. -/
@[simp] lemma shortestRun_eq_zero_iff (b : α) (w : List α) : shortestRun b w = 0 ↔ b ∉ w :=
  ⟨fun h0 hb ↦ (pos_of_mem_runsOf (mem_runsOf_shortestRun hb)).ne' h0,
    fun hnb ↦ by rw [shortestRun_def, runsOf_eq_nil_iff.mpr hnb]⟩

/-- `shortestRun b w` is strictly positive if and only if `b ∈ w`. -/
lemma shortestRun_pos_iff (b : α) (w : List α) : 0 < shortestRun b w ↔ b ∈ w := by
  rw [Nat.pos_iff_ne_zero, not_iff_comm, shortestRun_eq_zero_iff]

/-- The shortest maximal `b`-run never exceeds the longest maximal `b`-run. -/
lemma shortestRun_le_longestRun (b : α) (w : List α) : shortestRun b w ≤ longestRun b w := by
  by_cases hb : b ∈ w
  · exact le_longestRun_of_mem_runsOf (mem_runsOf_shortestRun hb)
  · rw [(shortestRun_eq_zero_iff b w).mpr hb]; exact Nat.zero_le _

@[simp, grind =] lemma shortestRun_replicate (b : α) (n : ℕ) :
    shortestRun b (replicate n b) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · rw [shortestRun_def, runsOf_replicate hn]; rfl

/-- Multiplicity of the longest maximal `b`-run length in `w` (`0` when `b ∉ w`). -/
def longestRunFreq (b : α) (w : List α) : ℕ :=
  if longestRun b w = 0 then 0 else exactRunCount b (longestRun b w) w

lemma longestRunFreq_def (b : α) (w : List α) :
    longestRunFreq b w =
      if longestRun b w = 0 then 0 else exactRunCount b (longestRun b w) w := rfl

lemma longestRunFreq_eq_exactRunCount (b : α) (w : List α) :
    longestRunFreq b w = exactRunCount b (longestRun b w) w := by
  rw [longestRunFreq_def]; split_ifs with h <;> simp [h]

/-- Multiplicity of the shortest maximal `b`-run length in `w` (`0` when `b ∉ w`). -/
def shortestRunFreq (b : α) (w : List α) : ℕ :=
  if shortestRun b w = 0 then 0 else exactRunCount b (shortestRun b w) w

lemma shortestRunFreq_def (b : α) (w : List α) :
    shortestRunFreq b w =
      if shortestRun b w = 0 then 0 else exactRunCount b (shortestRun b w) w := rfl

lemma shortestRunFreq_eq_exactRunCount (b : α) (w : List α) :
    shortestRunFreq b w = exactRunCount b (shortestRun b w) w := by
  rw [shortestRunFreq_def]; split_ifs with h <;> simp [h]

end RunBlocks

/-! ### 3. Canonical Separator-Block Token Factorization -/

section SeparatorTokens

variable {α : Type*}

/-- Reconstructs a finite word over `α` from separator-terminated `b`-run tokens `(r, ⟨a, ha⟩)`
(each encoding `replicate r b ++ [a]`) followed by a trailing block `replicate i b`. -/
def reconstructFromTokens (b : α) (tokens : List (ℕ × {a : α // a ≠ b})) (i : ℕ) : List α :=
  (tokens.flatMap fun p ↦ replicate p.1 b ++ [p.2.val]) ++ replicate i b

lemma reconstructFromTokens_def (b : α) (tokens : List (ℕ × {a : α // a ≠ b})) (i : ℕ) :
    reconstructFromTokens b tokens i =
      (tokens.flatMap fun p ↦ replicate p.1 b ++ [p.2.val]) ++ replicate i b := rfl

@[simp, grind =] lemma reconstructFromTokens_nil (b : α) (i : ℕ) :
    reconstructFromTokens b [] i = replicate i b := rfl

@[simp, grind =] lemma reconstructFromTokens_cons (b : α) (p : ℕ × {a : α // a ≠ b})
    (tokens : List (ℕ × {a : α // a ≠ b})) (i : ℕ) :
    reconstructFromTokens b (p :: tokens) i =
      replicate p.1 b ++ p.2.val :: reconstructFromTokens b tokens i := by
  simp [reconstructFromTokens, append_assoc]

/-- Exact word length of `reconstructFromTokens b tokens i`. -/
@[simp, grind =] theorem length_reconstructFromTokens (b : α)
    (tokens : List (ℕ × {a : α // a ≠ b})) (i : ℕ) :
    (reconstructFromTokens b tokens i).length = (tokens.map fun p ↦ p.1 + 1).sum + i := by
  induction tokens with
  | nil => simp
  | cons p ts ih =>
    simp only [reconstructFromTokens_cons, length_append, length_replicate, length_cons, ih,
      map_cons, sum_cons]; omega

private lemma count_filterMap_pos {b : α} {k : ℕ} (hk : 0 < k)
    (tokens : List (ℕ × {x : α // x ≠ b})) :
    (tokens.filterMap fun p ↦ if p.1 = 0 then none else some p.1).count k =
      (tokens.map Prod.fst).count k := by
  induction tokens with
  | nil => rfl
  | cons p ts ih =>
    rw [filterMap_cons, map_cons]; by_cases hp0 : p.1 = 0
    · simp [hp0, count_cons_of_ne hk.ne, ih]
    · simp [hp0, count_cons, ih]

private lemma foldr_max_append (L₁ L₂ : List ℕ) :
    (L₁ ++ L₂).foldr max 0 = max (L₁.foldr max 0) (L₂.foldr max 0) := by
  induction L₁ with | nil => simp | cons x xs ih => simp [ih, max_assoc]

private lemma foldr_max_filterMap_pos {b : α} (tokens : List (ℕ × {x : α // x ≠ b})) :
    (tokens.filterMap fun p ↦ if p.1 = 0 then none else some p.1).foldr max 0 =
      (tokens.map Prod.fst).foldr max 0 := by
  induction tokens with
  | nil => rfl
  | cons p ts ih => rw [filterMap_cons, map_cons, foldr_cons]; by_cases h : p.1 = 0 <;> simp [h, ih]

variable [DecidableEq α]

/-- Left-to-right accumulator extracting separator-terminated `b`-run tokens from a suffix `w`
given `cur` preceding consecutive copies of `b`. -/
def separatorTokensAux (b : α) (cur : ℕ) : List α → List (ℕ × {a : α // a ≠ b})
  | [] => []
  | x :: xs =>
    if hx : x = b then separatorTokensAux b (cur + 1) xs
    else (cur, ⟨x, hx⟩) :: separatorTokensAux b 0 xs

/-- The canonical sequence of separator-terminated `b`-run tokens of a finite word `w`. -/
def separatorTokens (b : α) (w : List α) : List (ℕ × {a : α // a ≠ b}) := separatorTokensAux b 0 w

lemma separatorTokens_def (b : α) (w : List α) :
    separatorTokens b w = separatorTokensAux b 0 w := rfl

@[simp, grind =] lemma separatorTokens_nil (b : α) : separatorTokens b [] = [] := rfl

private lemma separatorTokensAux_replicate_append (b : α) :
    ∀ (r cur : ℕ) (v : List α),
      separatorTokensAux b cur (replicate r b ++ v) = separatorTokensAux b (cur + r) v
  | 0, cur, v => by simp
  | r + 1, cur, v => by
    simp only [replicate_succ, cons_append, separatorTokensAux, ↓reduceDIte,
      separatorTokensAux_replicate_append b r (cur + 1) v]
    congr 1; omega

@[simp, grind =] lemma separatorTokens_replicate (b : α) (r : ℕ) :
    separatorTokens b (replicate r b) = [] := by
  simpa [separatorTokens, separatorTokensAux] using separatorTokensAux_replicate_append b r 0 []

lemma separatorTokens_replicate_append_cons_of_ne {a b : α} (ha : a ≠ b) (r : ℕ) (xs : List α) :
    separatorTokens b (replicate r b ++ a :: xs) = (r, ⟨a, ha⟩) :: separatorTokens b xs := by
  simp [separatorTokens_def, separatorTokensAux_replicate_append, separatorTokensAux, ha]

private lemma reconstructFromTokens_separatorTokensAux (b : α) :
    ∀ (w : List α) (cur : ℕ),
      reconstructFromTokens b (separatorTokensAux b cur w)
          (trailingRun b (replicate cur b ++ w)) = replicate cur b ++ w
  | [], cur => by simp [separatorTokensAux]
  | x :: xs, cur => by
    by_cases hxb : x = b
    · subst x
      have hrep : replicate cur b ++ b :: xs = replicate (cur + 1) b ++ xs := by
        rw [replicate_add, replicate_one, append_assoc, singleton_append]
      simp only [separatorTokensAux, ↓reduceDIte, hrep]
      exact reconstructFromTokens_separatorTokensAux b xs (cur + 1)
    · simp only [separatorTokensAux, hxb, ↓reduceDIte, trailingRun_append_cons_of_ne hxb,
        reconstructFromTokens_cons]
      simpa using congrArg (fun t ↦ replicate cur b ++ x :: t)
        (reconstructFromTokens_separatorTokensAux b xs 0)

/-- Reconstructing from `separatorTokens b w` and `trailingRun b w` recovers `w`. -/
@[simp, grind =] theorem reconstructFromTokens_separatorTokens (b : α) (w : List α) :
    reconstructFromTokens b (separatorTokens b w) (trailingRun b w) = w := by
  simpa [separatorTokens] using reconstructFromTokens_separatorTokensAux b w 0

/-- Extracting `separatorTokens b` from `reconstructFromTokens b tokens i` recovers `tokens`. -/
@[simp, grind =] theorem separatorTokens_reconstructFromTokens (b : α)
    (tokens : List (ℕ × {a : α // a ≠ b})) (i : ℕ) :
    separatorTokens b (reconstructFromTokens b tokens i) = tokens := by
  induction tokens with
  | nil => simp
  | cons p ts ih =>
    rcases p with ⟨r, ⟨a, ha⟩⟩
    rw [reconstructFromTokens_cons, separatorTokens_replicate_append_cons_of_ne ha, ih]

/-- Extracting `trailingRun b` from `reconstructFromTokens b tokens i` recovers `i`. -/
@[simp, grind =] theorem trailingRun_reconstructFromTokens (b : α)
    (tokens : List (ℕ × {a : α // a ≠ b})) (i : ℕ) :
    trailingRun b (reconstructFromTokens b tokens i) = i := by
  induction tokens with
  | nil => simp
  | cons p ts ih =>
    rcases p with ⟨r, ⟨a, ha⟩⟩
    rw [reconstructFromTokens_cons, trailingRun_append_cons_of_ne ha, ih]

/-- Canonical equivalence between finite words `List α` and pairs `(tokens, i)` consisting of
separator-terminated `b`-run tokens and a trailing `b`-run length. -/
def separatorTokenEquiv (b : α) : List α ≃ List (ℕ × {a : α // a ≠ b}) × ℕ where
  toFun w := (separatorTokens b w, trailingRun b w)
  invFun ti := reconstructFromTokens b ti.1 ti.2
  left_inv w := reconstructFromTokens_separatorTokens b w
  right_inv := fun ⟨tokens, i⟩ ↦
    Prod.ext (separatorTokens_reconstructFromTokens b tokens i)
      (trailingRun_reconstructFromTokens b tokens i)

@[simp, grind =] lemma separatorTokenEquiv_apply (b : α) (w : List α) :
    separatorTokenEquiv b w = (separatorTokens b w, trailingRun b w) := rfl

@[simp, grind =] lemma separatorTokenEquiv_symm_apply (b : α)
    (ti : List (ℕ × {a : α // a ≠ b}) × ℕ) :
    (separatorTokenEquiv b).symm ti = reconstructFromTokens b ti.1 ti.2 := rfl

/-- Multiplicity of any non-`b` symbol `a ≠ b` in `reconstructFromTokens b tokens i`. -/
theorem count_ne_reconstructFromTokens {a b : α} (ha : a ≠ b)
    (tokens : List (ℕ × {x : α // x ≠ b})) (i : ℕ) :
    (reconstructFromTokens b tokens i).count a = (tokens.filter fun p ↦ p.2.val = a).length := by
  induction tokens with
  | nil => simp [count_replicate, ha.symm]
  | cons p ts ih =>
    simp only [reconstructFromTokens_cons, count_append, count_replicate, beq_iff_eq, ha.symm,
      ↓reduceIte, Nat.zero_add, filter_cons]
    by_cases hpa : p.2.val = a
    · simp [hpa, ih, Nat.add_comm]
    · simp [count_cons_of_ne hpa, hpa, ih]

/-- On a fixed-multiplicity token fiber `wordsWithCount (T ×ˢ U) c`, the count of `a ≠ b` (with
`⟨a, ha⟩ ∈ U`) in `reconstructFromTokens b tokens i` equals `∑ r ∈ T, c (r, ⟨a, ha⟩)`. -/
theorem count_ne_reconstructFromTokens_product {a b : α} (ha : a ≠ b)
    {T : Finset ℕ} {U : Finset {x : α // x ≠ b}} (haU : ⟨a, ha⟩ ∈ U)
    {c : ℕ × {x : α // x ≠ b} → ℕ} {tokens : List (ℕ × {x : α // x ≠ b})}
    (htok : tokens ∈ wordsWithCount (T ×ˢ U) c) (i : ℕ) :
    (reconstructFromTokens b tokens i).count a = ∑ r ∈ T, c (r, ⟨a, ha⟩) := by
  rw [count_ne_reconstructFromTokens ha,
    length_filter_of_mem_wordsWithCount (fun p ↦ decide (p.2.val = a)) htok]
  refine Finset.sum_bij (fun p _ ↦ p.1)
    (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext heq (Subtype.ext
      ((of_decide_eq_true (Finset.mem_filter.mp hp₁).2).trans
        (of_decide_eq_true (Finset.mem_filter.mp hp₂).2).symm)))
    (fun r hr ↦ ⟨(r, ⟨a, ha⟩), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hr, haU⟩, decide_eq_true rfl⟩, rfl⟩)
    (fun p hp ↦ by
      have hp2 : p.2 = ⟨a, ha⟩ := Subtype.ext (of_decide_eq_true (Finset.mem_filter.mp hp).2)
      rcases p with ⟨r, x⟩; subst hp2; rfl)

/-- Multiplicity of `b` itself in `reconstructFromTokens b tokens i`. -/
@[simp, grind =] theorem count_self_reconstructFromTokens (b : α)
    (tokens : List (ℕ × {x : α // x ≠ b})) (i : ℕ) :
    (reconstructFromTokens b tokens i).count b = (tokens.map Prod.fst).sum + i := by
  induction tokens with
  | nil => simp
  | cons p ts ih =>
    simp only [reconstructFromTokens_cons, count_append, count_replicate_self,
      count_cons_of_ne p.2.property, ih, map_cons, sum_cons]; omega

/-- Exact run-block sequence `runsOf b` of `reconstructFromTokens b tokens i`. -/
theorem runsOf_reconstructFromTokens (b : α) (tokens : List (ℕ × {x : α // x ≠ b})) (i : ℕ) :
    runsOf b (reconstructFromTokens b tokens i) =
      (tokens.filterMap fun p ↦ if p.1 = 0 then none else some p.1) ++
        (if i = 0 then [] else [i]) := by
  induction tokens with
  | nil =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · simp [hi.ne', runsOf_replicate hi]
  | cons p ts ih =>
    rw [reconstructFromTokens_cons, filterMap_cons]
    rcases Nat.eq_zero_or_pos p.1 with hp0 | hp_pos
    · simp [hp0, runsOf_cons_of_ne p.2.property, ih]
    · simp [hp_pos.ne', runsOf_replicate_append_cons_of_ne hp_pos p.2.property, ih]

/-- Token-level formula for Mood's exact-length run count (`0 < k`). -/
theorem exactRunCount_reconstructFromTokens {b : α} {k : ℕ} (hk : 0 < k)
    (tokens : List (ℕ × {x : α // x ≠ b})) (i : ℕ) :
    exactRunCount b k (reconstructFromTokens b tokens i) =
      (tokens.map Prod.fst).count k + if i = k then 1 else 0 := by
  rw [exactRunCount_def, runsOf_reconstructFromTokens, count_append, count_filterMap_pos hk]
  congr 1; by_cases hi : i = 0
  · simp [hi, hk.ne]
  · simp only [hi, ↓reduceIte]; by_cases hik : i = k <;> simp [hik]

/-- Token-level formula for `longestRun b` on `reconstructFromTokens b tokens i`. -/
theorem longestRun_reconstructFromTokens (b : α)
    (tokens : List (ℕ × {x : α // x ≠ b})) (i : ℕ) :
    longestRun b (reconstructFromTokens b tokens i) =
      max ((tokens.map Prod.fst).foldr max 0) i := by
  rw [longestRun_eq_foldr_max_runsOf, runsOf_reconstructFromTokens, foldr_max_append,
    foldr_max_filterMap_pos]
  by_cases hi : i = 0 <;> simp [hi]

/-- Token-level formula for `longestRunFreq b` on `reconstructFromTokens b tokens i`. -/
theorem longestRunFreq_reconstructFromTokens (b : α)
    (tokens : List (ℕ × {x : α // x ≠ b})) (i : ℕ) :
    longestRunFreq b (reconstructFromTokens b tokens i) =
      let m := max ((tokens.map Prod.fst).foldr max 0) i
      if m = 0 then 0 else (tokens.map Prod.fst).count m + if i = m then 1 else 0 := by
  rw [longestRunFreq_def, longestRun_reconstructFromTokens]; dsimp only
  by_cases hm : max ((tokens.map Prod.fst).foldr max 0) i = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    exact exactRunCount_reconstructFromTokens (Nat.pos_of_ne_zero hm) tokens i

/-- Token-level formula for `shortestRun b` on `reconstructFromTokens b tokens i`. -/
theorem shortestRun_reconstructFromTokens (b : α)
    (tokens : List (ℕ × {x : α // x ≠ b})) (i : ℕ) :
    shortestRun b (reconstructFromTokens b tokens i) =
      match (tokens.filterMap fun p ↦ if p.1 = 0 then none else some p.1) ++
          (if i = 0 then [] else [i]) with
      | [] => 0
      | r :: rs => rs.foldr min r := by
  rw [shortestRun_def, runsOf_reconstructFromTokens]

/-- Token-level formula for `shortestRunFreq b` on `reconstructFromTokens b tokens i`. -/
theorem shortestRunFreq_reconstructFromTokens (b : α)
    (tokens : List (ℕ × {x : α // x ≠ b})) (i : ℕ) :
    shortestRunFreq b (reconstructFromTokens b tokens i) =
      let m := shortestRun b (reconstructFromTokens b tokens i)
      if m = 0 then 0 else (tokens.map Prod.fst).count m + if i = m then 1 else 0 := by
  rw [shortestRunFreq_def]; dsimp only
  by_cases hm : shortestRun b (reconstructFromTokens b tokens i) = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    exact exactRunCount_reconstructFromTokens (Nat.pos_of_ne_zero hm) tokens i

end SeparatorTokens

/-! ### 4. Split-Block Factorization for Order-`k` Runs and Waiting Times -/

section OrderKTokens

variable {α : Type*}

/-- Token alphabet for the order-`k` split-block factorization at symbol `b`: `none` encodes the
pure run block `replicate k b` of length `k`, while `some (rem, a)` encodes the remainder-separator
block `replicate rem.1 b ++ [a.1]` of length `rem.1 + 1 ∈ {1, ..., k}`. -/
abbrev OrderKToken (α : Type*) (b : α) (k : ℕ) : Type _ := Option (Fin k × {a : α // a ≠ b})

/-- Reconstructs a finite word over `α` from order-`k` split-block tokens `tokens` and a residual
trailing block `replicate i.1 b` (`i : Fin k`). -/
def reconstructOrderK (b : α) {k : ℕ} (tokens : List (OrderKToken α b k)) (i : Fin k) : List α :=
  (tokens.flatMap fun | none => replicate k b | some (rem, a) => replicate rem.val b ++ [a.val]) ++
    replicate i.val b

lemma reconstructOrderK_def (b : α) {k : ℕ} (tokens : List (OrderKToken α b k)) (i : Fin k) :
    reconstructOrderK b tokens i =
      (tokens.flatMap fun
        | none => replicate k b
        | some (rem, a) => replicate rem.val b ++ [a.val]) ++
        replicate i.val b := rfl

@[simp, grind =] lemma reconstructOrderK_nil (b : α) {k : ℕ} (i : Fin k) :
    reconstructOrderK b [] i = replicate i.val b := rfl

@[simp, grind =] lemma reconstructOrderK_cons_none (b : α) {k : ℕ}
    (tokens : List (OrderKToken α b k)) (i : Fin k) :
    reconstructOrderK b (none :: tokens) i = replicate k b ++ reconstructOrderK b tokens i := by
  simp [reconstructOrderK, append_assoc]

@[simp, grind =] lemma reconstructOrderK_cons_some (b : α) {k : ℕ} (rem : Fin k)
    (a : {x : α // x ≠ b}) (tokens : List (OrderKToken α b k)) (i : Fin k) :
    reconstructOrderK b (some (rem, a) :: tokens) i =
      replicate rem.val b ++ a.val :: reconstructOrderK b tokens i := by
  simp [reconstructOrderK, append_assoc]

lemma reconstructOrderK_append (b : α) {k : ℕ} (hk : 0 < k)
    (t₁ t₂ : List (OrderKToken α b k)) (i : Fin k) :
    reconstructOrderK b (t₁ ++ t₂) i =
      reconstructOrderK b t₁ ⟨0, hk⟩ ++ reconstructOrderK b t₂ i := by
  simp [reconstructOrderK, flatMap_append, append_assoc]

private lemma reconstructOrderK_replicate_none (b : α) {k : ℕ} (q : ℕ)
    (rest : List (OrderKToken α b k)) (i : Fin k) :
    reconstructOrderK b (replicate q none ++ rest) i =
      replicate (k * q) b ++ reconstructOrderK b rest i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [replicate_succ, cons_append, reconstructOrderK_cons_none, ih, ← append_assoc,
      ← replicate_add, Nat.mul_succ, Nat.add_comm]

/-- Exact word length of `reconstructOrderK b tokens i`. -/
@[simp, grind =] theorem length_reconstructOrderK (b : α) {k : ℕ}
    (tokens : List (OrderKToken α b k)) (i : Fin k) :
    (reconstructOrderK b tokens i).length =
      (tokens.map (Option.elim · k fun p ↦ p.1.val + 1)).sum + i.val := by
  induction tokens with
  | nil => simp
  | cons t ts ih =>
    cases t with
    | none => simp [ih, Nat.add_assoc]
    | some pa =>
      rcases pa with ⟨rem, a⟩
      simp only [reconstructOrderK_cons_some, length_append, length_replicate, length_cons, ih,
        map_cons, Option.elim_some, sum_cons]; omega

private lemma take_length_of_prefix {u w : List α} (h : u <+: w) : w.take u.length = u := by
  obtain ⟨t, rfl⟩ := h; exact take_left

private lemma prefix_of_prefix_of_length_le {u v w : List α}
    (hu : u <+: w) (hv : v <+: w) (hlen : u.length ≤ v.length) : u <+: v := by
  obtain ⟨t₂, rfl⟩ := hv
  have htake : (v ++ t₂).take u.length = v.take u.length := take_append_of_le_length hlen
  rw [← take_length_of_prefix hu, htake]; exact take_prefix u.length v

variable [DecidableEq α]

/-- Canonical Euclidean encoder mapping `w : List α` (`0 < k`) to its sequence of order-`k`
split-block tokens together with its trailing `b`-run remainder in `Fin k`. -/
def encodeOrderK (b : α) {k : ℕ} (hk : 0 < k) (w : List α) :
    List (OrderKToken α b k) × Fin k :=
  ((separatorTokens b w).flatMap
      (fun p ↦ replicate (p.1 / k) none ++ [some (⟨p.1 % k, Nat.mod_lt p.1 hk⟩, p.2)]) ++
    replicate (trailingRun b w / k) none,
    ⟨trailingRun b w % k, Nat.mod_lt (trailingRun b w) hk⟩)

lemma encodeOrderK_def (b : α) {k : ℕ} (hk : 0 < k) (w : List α) :
    encodeOrderK b hk w =
      ((separatorTokens b w).flatMap
          (fun p ↦ replicate (p.1 / k) none ++ [some (⟨p.1 % k, Nat.mod_lt p.1 hk⟩, p.2)]) ++
        replicate (trailingRun b w / k) none,
        ⟨trailingRun b w % k, Nat.mod_lt (trailingRun b w) hk⟩) := rfl

/-- Reconstructing from `encodeOrderK b hk w` recovers `w`. -/
@[simp, grind =] theorem reconstructOrderK_encodeOrderK (b : α) {k : ℕ} (hk : 0 < k) (w : List α) :
    reconstructOrderK b (encodeOrderK b hk w).1 (encodeOrderK b hk w).2 = w := by
  suffices ∀ (sts : List (ℕ × {x : α // x ≠ b})) (R : ℕ),
      reconstructOrderK b
        (sts.flatMap
          (fun p ↦ replicate (p.1 / k) none ++ [some (⟨p.1 % k, Nat.mod_lt p.1 hk⟩, p.2)]) ++
          replicate (R / k) none) ⟨R % k, Nat.mod_lt R hk⟩ =
      reconstructFromTokens b sts R by
    simpa [encodeOrderK] using this (separatorTokens b w) (trailingRun b w)
  intro sts R; induction sts with
  | nil =>
    simpa [reconstructOrderK, ← replicate_add, Nat.div_add_mod] using
      reconstructOrderK_replicate_none b (R / k) [] ⟨R % k, Nat.mod_lt R hk⟩
  | cons p ts ih =>
    rw [flatMap_cons, append_assoc, append_assoc, reconstructOrderK_replicate_none,
      cons_append, reconstructOrderK_cons_some, nil_append, ← append_assoc, ← replicate_add,
      Nat.div_add_mod, ih, reconstructFromTokens_cons]

private lemma encodeOrderK_replicate_append (b : α) {k : ℕ} (hk : 0 < k) (w : List α) :
    encodeOrderK b hk (replicate k b ++ w) =
      (none :: (encodeOrderK b hk w).1, (encodeOrderK b hk w).2) := by
  conv_lhs => rw [← reconstructFromTokens_separatorTokens b w]
  cases hsts : separatorTokens b w with
  | nil =>
    simp only [reconstructFromTokens_nil, ← replicate_add]
    have hdiv : (k + trailingRun b w) / k = trailingRun b w / k + 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ hk]
    have hmod : (k + trailingRun b w) % k = trailingRun b w % k := by
      rw [Nat.add_comm, Nat.add_mod_right]
    simp [encodeOrderK, hsts, hdiv, hmod, replicate_succ]
  | cons p ts =>
    rcases p with ⟨r, ⟨a, ha⟩⟩
    simp only [reconstructFromTokens_cons, ← append_assoc, ← replicate_add]
    have hsep : separatorTokens b
        (replicate (k + r) b ++ a :: reconstructFromTokens b ts (trailingRun b w)) =
        (k + r, ⟨a, ha⟩) :: ts := by
      rw [separatorTokens_replicate_append_cons_of_ne ha, separatorTokens_reconstructFromTokens]
    have htrail : trailingRun b
        (replicate (k + r) b ++ a :: reconstructFromTokens b ts (trailingRun b w)) =
        trailingRun b w := by
      rw [trailingRun_append_cons_of_ne ha, trailingRun_reconstructFromTokens]
    have hdiv : (k + r) / k = r / k + 1 := by rw [Nat.add_comm, Nat.add_div_right r hk]
    have hmod : (k + r) % k = r % k := by rw [Nat.add_comm, Nat.add_mod_right]
    simp [encodeOrderK, hsep, htrail, hsts, hdiv, hmod, replicate_succ]

/-- Encoding `reconstructOrderK b tokens i` via `encodeOrderK b hk` recovers `(tokens, i)`. -/
@[simp, grind =] theorem encodeOrderK_reconstructOrderK (b : α) {k : ℕ} (hk : 0 < k)
    (tokens : List (OrderKToken α b k)) (i : Fin k) :
    encodeOrderK b hk (reconstructOrderK b tokens i) = (tokens, i) := by
  induction tokens with
  | nil => simp [encodeOrderK, Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]
  | cons t ts ih =>
    cases t with
    | none => rw [reconstructOrderK_cons_none, encodeOrderK_replicate_append b hk, ih]
    | some pa =>
      rcases pa with ⟨rem, ⟨a, ha⟩⟩; rw [reconstructOrderK_cons_some]
      have h1 := separatorTokens_replicate_append_cons_of_ne ha rem.val (reconstructOrderK b ts i)
      have h2 := trailingRun_append_cons_of_ne ha (replicate rem.val b) (reconstructOrderK b ts i)
      have hfin : (⟨rem.val % k, Nat.mod_lt rem.val hk⟩ : Fin k) = rem := by
        ext; exact Nat.mod_eq_of_lt rem.isLt
      have heq := ih; rw [encodeOrderK_def] at heq ⊢
      rw [h1, h2, flatMap_cons]; dsimp only
      rw [Nat.div_eq_of_lt rem.isLt, hfin, replicate_zero, nil_append, singleton_append,
        cons_append]
      obtain ⟨heq₁, heq₂⟩ := Prod.mk.inj heq
      exact Prod.ext (congrArg (some (rem, ⟨a, ha⟩) :: ·) heq₁) heq₂

/-- Canonical equivalence (for `0 < k`) between finite words `List α` and pairs `(tokens, i)` of
order-`k` split-block tokens and a trailing remainder `i : Fin k`. -/
def orderKTokenEquiv (b : α) {k : ℕ} (hk : 0 < k) :
    List α ≃ List (OrderKToken α b k) × Fin k where
  toFun := encodeOrderK b hk
  invFun ti := reconstructOrderK b ti.1 ti.2
  left_inv := reconstructOrderK_encodeOrderK b hk
  right_inv := fun ⟨tokens, i⟩ ↦ encodeOrderK_reconstructOrderK b hk tokens i

@[simp, grind =] lemma orderKTokenEquiv_apply (b : α) {k : ℕ} (hk : 0 < k) (w : List α) :
    orderKTokenEquiv b hk w = encodeOrderK b hk w := rfl

@[simp, grind =] lemma orderKTokenEquiv_symm_apply (b : α) {k : ℕ} (hk : 0 < k)
    (ti : List (OrderKToken α b k) × Fin k) :
    (orderKTokenEquiv b hk).symm ti = reconstructOrderK b ti.1 ti.2 := rfl

/-- Multiplicity of any non-`b` symbol `a ≠ b` in `reconstructOrderK b tokens i`. -/
theorem count_ne_reconstructOrderK {a b : α} (ha : a ≠ b) {k : ℕ}
    (tokens : List (OrderKToken α b k)) (i : Fin k) :
    (reconstructOrderK b tokens i).count a =
      (tokens.filter fun t ↦ match t with
        | none => false
        | some (_, x) => x.val = a).length := by
  induction tokens with
  | nil => simp [count_replicate, ha.symm]
  | cons t ts ih =>
    cases t with
    | none => simp [count_append, count_replicate, ha.symm, ih]
    | some pa =>
      rcases pa with ⟨rem, x⟩
      simp only [reconstructOrderK_cons_some, count_append, count_replicate, beq_iff_eq, ha.symm,
        ↓reduceIte, Nat.zero_add, filter_cons]
      by_cases hxa : x.val = a
      · simp [hxa, ih, Nat.add_comm]
      · simp [count_cons_of_ne hxa, hxa, ih]

/-- Multiplicity of `b` itself in `reconstructOrderK b tokens i`. -/
@[simp, grind =] theorem count_self_reconstructOrderK (b : α) {k : ℕ}
    (tokens : List (OrderKToken α b k)) (i : Fin k) :
    (reconstructOrderK b tokens i).count b =
      (tokens.map (Option.elim · k fun p ↦ p.1.val)).sum + i.val := by
  induction tokens with
  | nil => simp
  | cons t ts ih =>
    cases t with
    | none => simp [count_append, ih, Nat.add_assoc]
    | some pa =>
      rcases pa with ⟨rem, x⟩
      simp only [reconstructOrderK_cons_some, count_append, count_replicate_self,
        count_cons_of_ne x.property, ih, map_cons, Option.elim_some, sum_cons]; omega

/-- Under the order-`k` split-block factorization, Feller's nonoverlapping order-`k` run count
equals the multiplicity `tokens.count none` of the pure block token `none`. -/
@[simp, grind =] theorem nonoverlapRunCount_reconstructOrderK (b : α) {k : ℕ}
    (tokens : List (OrderKToken α b k)) (i : Fin k) :
    nonoverlapRunCount b k (reconstructOrderK b tokens i) = tokens.count none := by
  have hk : 0 < k := i.pos
  induction tokens with
  | nil => simp [Nat.div_eq_of_lt i.isLt]
  | cons t ts ih =>
    cases t with
    | none =>
      rw [reconstructOrderK_cons_none, nonoverlapRunCount_replicate_append hk, ih,
        count_cons_self, Nat.add_comm]
    | some pa =>
      rcases pa with ⟨rem, a⟩
      rw [reconstructOrderK_cons_some, nonoverlapRunCount_replicate_append_cons_of_ne a.property,
        Nat.div_eq_of_lt rem.isLt, Nat.zero_add, ih, count_cons_of_ne (Option.some_ne_none _)]

/-- Predicate asserting that the finite word `w` completes its `r`-th nonoverlapping order-`k`
`b`-run at its final letter: `nonoverlapRunCount b k w = r`, and every proper prefix `u <+: w`
(`u.length < w.length`) satisfies `nonoverlapRunCount b k u < r`. -/
def FinishesRthRunAtEnd (b : α) (k r : ℕ) (w : List α) : Prop :=
  nonoverlapRunCount b k w = r ∧
    ∀ u : List α, u <+: w → u.length < w.length → nonoverlapRunCount b k u < r

lemma finishesRthRunAtEnd_def (b : α) (k r : ℕ) (w : List α) :
    FinishesRthRunAtEnd b k r w ↔
      nonoverlapRunCount b k w = r ∧
        ∀ u : List α, u <+: w → u.length < w.length → nonoverlapRunCount b k u < r := Iff.rfl

/-- Decidability of `List.FinishesRthRunAtEnd`. -/
instance instDecidableFinishesRthRunAtEnd (b : α) (k r : ℕ) (w : List α) :
    Decidable (FinishesRthRunAtEnd b k r w) :=
  decidable_of_iff
    (nonoverlapRunCount b k w = r ∧
      ∀ j : Fin w.length, nonoverlapRunCount b k (w.take j.val) < r)
    ⟨fun ⟨hrw, hpref⟩ ↦ ⟨hrw, fun u hu hlt ↦ by
      simpa [take_length_of_prefix hu] using hpref ⟨u.length, hlt⟩⟩,
    fun ⟨hrw, hpref⟩ ↦ ⟨hrw, fun j ↦
      hpref (w.take j.val) (take_prefix j.val w)
        (by rw [length_take_of_le j.isLt.le]; exact j.isLt)⟩⟩

/-- Waiting-time prefix characterization: for `0 < k` and `0 < r`, a word `w` finishes its `r`-th
nonoverlapping order-`k` `b`-run at its last letter iff `w` reconstructs from `tokens ++ [none]`
and remainder `0` for some token list `tokens` with `tokens.count none = r - 1`. -/
theorem finishesRthRunAtEnd_iff_exists_orderKTokens (b : α) {k r : ℕ}
    (hk : 0 < k) (hr : 0 < r) (w : List α) :
    FinishesRthRunAtEnd b k r w ↔
      ∃ tokens : List (OrderKToken α b k),
        tokens.count none = r - 1 ∧
          w = reconstructOrderK b (tokens ++ [none]) ⟨0, hk⟩ := by
  constructor
  · rintro ⟨hcnt, hpref⟩
    set enc := encodeOrderK b hk w
    have hw : w = reconstructOrderK b enc.1 enc.2 := (reconstructOrderK_encodeOrderK b hk w).symm
    have hnone : enc.1.count none = r := by
      rw [← nonoverlapRunCount_reconstructOrderK b enc.1 enc.2, ← hw, hcnt]
    have hi0 : enc.2 = ⟨0, hk⟩ := by
      ext; by_contra hi_ne
      have hi_pos : 0 < enc.2.val := Nat.pos_of_ne_zero hi_ne
      have hu_eq : w = reconstructOrderK b enc.1 ⟨0, hk⟩ ++ replicate enc.2.val b := by
        simpa [reconstructOrderK] using hw
      have hu_pref : reconstructOrderK b enc.1 ⟨0, hk⟩ <+: w := ⟨replicate enc.2.val b, hu_eq.symm⟩
      have hu_len : (reconstructOrderK b enc.1 ⟨0, hk⟩).length < w.length := by
        conv_rhs => rw [hu_eq]
        rw [length_append, length_replicate]; omega
      have hu_cnt : nonoverlapRunCount b k (reconstructOrderK b enc.1 ⟨0, hk⟩) = r := by
        rw [nonoverlapRunCount_reconstructOrderK, hnone]
      exact (hpref _ hu_pref hu_len).ne hu_cnt
    have henc_ne : enc.1 ≠ [] := fun hnil ↦ by rw [hnil, count_nil] at hnone; omega
    obtain ⟨tokens, lastTok, hsplit⟩ :
        ∃ (tokens : List (OrderKToken α b k)) (lastTok : OrderKToken α b k),
          enc.1 = tokens ++ [lastTok] :=
      ⟨enc.1.dropLast, enc.1.getLast henc_ne, (dropLast_append_getLast henc_ne).symm⟩
    have hlast : lastTok = none := by
      cases lastTok with
      | none => rfl
      | some pa =>
        rcases pa with ⟨rem, a⟩
        have hw' : w = reconstructOrderK b tokens rem ++ [a.val] := by
          rw [hw, hsplit, hi0, reconstructOrderK_append b hk]
          simp [reconstructOrderK, append_assoc]
        have hu_pref : reconstructOrderK b tokens rem <+: w := ⟨[a.val], hw'.symm⟩
        have hu_len : (reconstructOrderK b tokens rem).length < w.length := by
          conv_rhs => rw [hw']
          rw [length_append, length_singleton]; omega
        have hu_cnt : nonoverlapRunCount b k (reconstructOrderK b tokens rem) = r := by
          rw [nonoverlapRunCount_reconstructOrderK]
          rw [hsplit, count_append, count_cons_of_ne (Option.some_ne_none _), count_nil,
            Nat.add_zero] at hnone
          exact hnone
        exact False.elim ((hpref _ hu_pref hu_len).ne hu_cnt)
    subst hlast; rw [hsplit, count_append, count_singleton_self] at hnone
    exact ⟨tokens, by omega, by rw [hw, hsplit, hi0]⟩
  · rintro ⟨tokens, hnone, rfl⟩
    refine ⟨?_, fun u hu hlt ↦ ?_⟩
    · rw [nonoverlapRunCount_reconstructOrderK, count_append, count_singleton_self]; omega
    · let remMax : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
      let wMax := reconstructOrderK b tokens remMax
      have hw_eq : reconstructOrderK b (tokens ++ [none]) ⟨0, hk⟩ =
          reconstructOrderK b tokens ⟨0, hk⟩ ++ replicate k b := by
        rw [reconstructOrderK_append b hk]; simp [reconstructOrderK]
      have hwMax_eq : wMax = reconstructOrderK b tokens ⟨0, hk⟩ ++ replicate (k - 1) b := by
        simp [wMax, remMax, reconstructOrderK]
      have hu_le : u.length ≤ wMax.length := by
        rw [hw_eq, length_append, length_replicate] at hlt
        rw [hwMax_eq, length_append, length_replicate]; omega
      have h1 : wMax <+: reconstructOrderK b (tokens ++ [none]) ⟨0, hk⟩ := by
        refine ⟨[b], ?_⟩
        rw [hw_eq, hwMax_eq, append_assoc, ← replicate_succ', Nat.sub_add_cancel hk]
      have hmono := nonoverlapRunCount_prefix_mono b k (prefix_of_prefix_of_length_le hu h1 hu_le)
      rw [nonoverlapRunCount_reconstructOrderK, hnone] at hmono; omega

/-- Unique-token refinement of `List.finishesRthRunAtEnd_iff_exists_orderKTokens`. -/
theorem finishesRthRunAtEnd_iff_existsUnique_orderKTokens (b : α) {k r : ℕ}
    (hk : 0 < k) (hr : 0 < r) (w : List α) :
    FinishesRthRunAtEnd b k r w ↔
      ∃! tokens : List (OrderKToken α b k),
        tokens.count none = r - 1 ∧
          w = reconstructOrderK b (tokens ++ [none]) ⟨0, hk⟩ := by
  rw [finishesRthRunAtEnd_iff_exists_orderKTokens b hk hr w]
  refine ⟨fun ⟨tokens, hcnt, hw⟩ ↦ ⟨tokens, ⟨hcnt, hw⟩, fun tokens' ⟨_, hw'⟩ ↦ ?_⟩,
    fun ⟨tokens, h, _⟩ ↦ ⟨tokens, h⟩⟩
  have henc := congrArg (encodeOrderK b hk) (hw'.symm.trans hw)
  rw [encodeOrderK_reconstructOrderK, encodeOrderK_reconstructOrderK] at henc
  exact append_cancel_right (Prod.mk.inj henc).1

end OrderKTokens

/-! ### 5. Concrete Multistate Benchmark Witnesses -/

section Witnesses

/-- Concrete 4-state benchmark verifying `runsOf`, `trailingRun`, `exactRunCount`, `longestRun`,
`shortestRun`, `longestRunFreq`, and `shortestRunFreq`. -/
lemma runsOf_fin4_witness :
    let w₁ : List (Fin 4) := [0, 0, 1, 0, 0, 0, 2, 3, 0, 0, 2, 0]
    let w₂ : List (Fin 4) := [1, 0, 0, 2, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0]
    runsOf (0 : Fin 4) w₁ = [2, 3, 2, 1] ∧
      trailingRun (0 : Fin 4) w₁ = 1 ∧
      exactRunCount (0 : Fin 4) 2 w₁ = 2 ∧
      longestRun (0 : Fin 4) w₁ = 3 ∧
      shortestRun (0 : Fin 4) w₁ = 1 ∧
      longestRunFreq (0 : Fin 4) w₂ = 2 ∧
      shortestRunFreq (0 : Fin 4) w₂ = 2 := by decide

/-- Concrete 4-state benchmark verifying Feller's `nonoverlapRunCount` at orders `2` and `3`. -/
lemma nonoverlapRunCount_fin4_witness :
    nonoverlapRunCount (0 : Fin 4) 2 [0, 0, 1, 0, 0, 0, 2, 3, 0, 0, 2, 0] = 3 ∧
      nonoverlapRunCount (0 : Fin 4) 3 [1, 0, 0, 2, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0] = 2 := by
  decide

/-- Positive waiting-time benchmark: `[1, 0, 0, 2, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0]` completes its
2nd order-3 `0`-run at its final symbol. -/
lemma finishesRthRunAtEnd_fin4_witness :
    FinishesRthRunAtEnd (0 : Fin 4) 3 2 [1, 0, 0, 2, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0] := by decide

/-- Negative waiting-time benchmark: `[0, 0, 1, 0, 0, 0, 2, 3, 0, 0, 2, 0]` has 3 nonoverlapping
order-2 `0`-runs, but does not complete the 3rd run at its final symbol. -/
lemma not_finishesRthRunAtEnd_fin4_witness :
    ¬ FinishesRthRunAtEnd (0 : Fin 4) 2 3 [0, 0, 1, 0, 0, 0, 2, 3, 0, 0, 2, 0] := by decide

/-- Concrete 4-state multinomial fiber benchmark: words over `Fin 4` with multiplicities
`![2, 1, 1, 1]` have exact cardinality `5! / (2! 1! 1! 1!) = 60`. -/
lemma card_wordsWithCount_fin4_witness :
    (wordsWithCount (Finset.univ : Finset (Fin 4)) ![2, 1, 1, 1]).card = 60 := by
  rw [card_wordsWithCount]; decide

end Witnesses

end List
