module

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Reversal Quotients, Continuant Multiplicity, and the Ramharter–Zamboni Conjecture

Combinatorial multiplicity theory of Euler continuants on Abelian word classes modulo reversal:

1. **Reversal quotient (`GenContFract.revRel`, `RevClass`, `revMk`, `revContinuant`)**:
   equivalence identifying `u` with `u.reverse`, decidable quotient `RevClass α`, and continuant
   descent `revContinuant : RevClass R → R` over commutative semirings.
2. **Permutation and Abelian reversal classes (`wordPerms`, `abelianRevClass`)**: exact
   permutation counts via `Multiset.countPerms` and `Nat.multinomial`
   (`card_wordPerms_eq_countPerms`, `card_wordPerms_eq_multinomial`,
   `card_wordPerms_flatMap_replicate`, `card_wordPerms_flatMap_replicate_real`), and the factor-`2`
   bound `|(wordPerms w)| ≤ 2 * |abelianRevClass w|`.
3. **Continuant multiplicity and pigeonhole (`continuantMultiplicity`,
   `distinctContinuantCount`)**: multiplicity fibers, distinct continuant count,
   `card_abelianRevClass_le_distinctContinuantCount_mul_max`, and
   `exists_perm_lt_continuantMultiplicity_of_mul_lt`.
4. **Ramharter–Zamboni 2021 conjecture (`ExactContinuantMultiplicityConjecture`)**: `Prop`-level
   statement over alphabets `{a₁ < ⋯ < aₛ} ⊆ ℕ_{≥ 1}` (`s ≥ 2`) and equivalence on `RevClass ℕ`.
5. **Concrete witnesses on `List ℕ`**: `continuant_multiplicity_four_witness`,
   `continuant_multiplicity_one_witness`, and `continuant_multiplicity_three_witness`.

## Main declarations

- `GenContFract.revRel`, `GenContFract.revSetoid`, `GenContFract.RevClass`, `GenContFract.revMk`,
  `GenContFract.revContinuant`, `GenContFract.revContinuant_revMk`
- `GenContFract.wordPerms`, `GenContFract.card_wordPerms_eq_countPerms`,
  `GenContFract.card_wordPerms_eq_multinomial`, `GenContFract.card_wordPerms_flatMap_replicate`,
  `GenContFract.card_wordPerms_flatMap_replicate_real`, `GenContFract.abelianRevClass`,
  `GenContFract.card_wordPerms_le_two_mul_card_abelianRevClass`
- `GenContFract.continuantMultiplicity`, `GenContFract.distinctContinuantCount`,
  `GenContFract.card_abelianRevClass_le_distinctContinuantCount_mul_max`,
  `GenContFract.exists_perm_lt_continuantMultiplicity_of_mul_lt`
- `GenContFract.ExactContinuantMultiplicityConjecture`,
  `GenContFract.exactContinuantMultiplicityConjecture_iff_revClass`
- `GenContFract.continuant_multiplicity_four_witness`,
  `GenContFract.continuant_multiplicity_one_witness`,
  `GenContFract.continuant_multiplicity_three_witness`

## References

* Gerhard Ramharter, Luca Q. Zamboni, *Continuants with equal values, a combinatorial approach*,
  arXiv:2105.09000 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace GenContFract

/-! ### 1. Reversal Equivalence and Quotient -/

section ReversalQuotient

/-- Reversal equivalence relation on finite lists: `u = v` or `u = v.reverse`. -/
@[expose] def revRel (α : Type*) (u v : List α) : Prop := u = v ∨ u = v.reverse

/-- Defining formula for `GenContFract.revRel`. -/
theorem revRel_def (α : Type*) (u v : List α) : revRel α u v = (u = v ∨ u = v.reverse) := by rfl

/-- Equivalence characterization for `GenContFract.revRel`. -/
@[simp, grind =]
theorem revRel_iff {α : Type*} {u v : List α} : revRel α u v ↔ u = v ∨ u = v.reverse := Iff.rfl

/-- Decidability of `revRel α` when `α` has decidable equality. -/
instance instDecidableRelRevRel {α : Type*} [DecidableEq α] : DecidableRel (revRel α) :=
  fun _ _ ↦ decidable_of_iff' _ revRel_iff

/-- The setoid on `List α` induced by reversal equivalence `revRel α`. -/
@[expose] def revSetoid (α : Type*) : Setoid (List α) where
  r := revRel α
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ by
       rcases h with rfl | rfl
       · exact Or.inl rfl
       · exact Or.inr (List.reverse_reverse _).symm,
     fun huv hvw ↦ by
       rcases huv with rfl | rfl <;> rcases hvw with rfl | rfl
       · exact Or.inl rfl
       · exact Or.inr rfl
       · exact Or.inr rfl
       · exact Or.inl (List.reverse_reverse _)⟩

/-- Membership in `(revSetoid α).r`. -/
theorem revSetoid_r {α : Type*} (u v : List α) :
    (revSetoid α).r u v ↔ u = v ∨ u = v.reverse := Iff.rfl

/-- The quotient `RevClass α` of finite lists modulo reversal `u ~ u.reverse`. -/
@[expose] def RevClass (α : Type*) : Type _ := Quotient (revSetoid α)

/-- Defining formula for `GenContFract.RevClass`. -/
theorem revClass_def (α : Type*) : RevClass α = Quotient (revSetoid α) := by rfl

/-- Canonical quotient map `List α → RevClass α`. -/
@[expose] def revMk {α : Type*} : List α → RevClass α := Quotient.mk (revSetoid α)

/-- Defining formula for `GenContFract.revMk`. -/
theorem revMk_def {α : Type*} (u : List α) : revMk u = Quotient.mk (revSetoid α) u := by rfl

/-- Surjectivity of `revMk`. -/
theorem revMk_surjective {α : Type*} : Function.Surjective (revMk (α := α)) :=
  Quotient.mk_surjective

/-- Induction principle on `RevClass α` via list representatives. -/
@[elab_as_elim, induction_eliminator]
protected theorem RevClass.ind {α : Type*} {P : RevClass α → Prop}
    (h : ∀ u : List α, P (revMk u)) (x : RevClass α) : P x := Quotient.ind h x

/-- Decidable equality on `RevClass α` induced by `DecidableEq α`. -/
instance instDecidableEqRevClass {α : Type*} [DecidableEq α] : DecidableEq (RevClass α) :=
  @Quotient.decidableEq (List α) (revSetoid α) instDecidableRelRevRel

/-- Equality in `RevClass α` holds iff the lists are equal or mutually reverse. -/
@[simp, grind =]
theorem revMk_eq_iff {α : Type*} {u v : List α} :
    revMk u = revMk v ↔ u = v ∨ u = v.reverse := Quotient.eq

/-- Reversing a list preserves its `RevClass` representative. -/
@[simp, grind =]
theorem revMk_reverse {α : Type*} (u : List α) : revMk u.reverse = revMk u :=
  revMk_eq_iff.mpr (Or.inr rfl)

/-- Over a commutative semiring, reversal-equivalent lists have equal Euler continuants. -/
theorem continuant_eq_of_revRel {R : Type*} [CommSemiring R] {u v : List R}
    (h : revRel R u v) : continuant u = continuant v := by
  rcases h with rfl | rfl
  · rfl
  · exact continuant_reverse _

/-- The Euler continuant descended to `RevClass R → R` over a commutative semiring `R`. -/
def revContinuant {R : Type*} [CommSemiring R] : RevClass R → R :=
  Quotient.lift continuant fun _ _ h ↦ continuant_eq_of_revRel h

/-- Defining formula for `GenContFract.revContinuant`. -/
theorem revContinuant_def {R : Type*} [CommSemiring R] (x : RevClass R) :
    revContinuant x = Quotient.lift (s := revSetoid R) continuant
      (fun _ _ h ↦ continuant_eq_of_revRel ((revSetoid_r _ _).mp h)) x := by rfl

/-- Evaluating `revContinuant` on `revMk l` returns `continuant l`. -/
@[simp, grind =]
theorem revContinuant_revMk {R : Type*} [CommSemiring R] (l : List R) :
    revContinuant (revMk l) = continuant l := by rfl

end ReversalQuotient

/-! ### 2. Permutation Class and Abelian Reversal Class -/

section PermutationClass

/-- The finite set of all distinct list permutations of a finite list `w`. -/
def wordPerms {α : Type*} [DecidableEq α] (w : List α) : Finset (List α) := w.permutations.toFinset

/-- Defining formula for `GenContFract.wordPerms`. -/
theorem wordPerms_def {α : Type*} [DecidableEq α] (w : List α) :
    wordPerms w = w.permutations.toFinset := by rfl

/-- Membership in `wordPerms w` is list permutation equivalence `v.Perm w`. -/
@[simp, grind =]
theorem mem_wordPerms {α : Type*} [DecidableEq α] {w v : List α} :
    v ∈ wordPerms w ↔ v.Perm w := by simp [wordPerms, List.mem_permutations]

/-- Every list belongs to its own permutation set `wordPerms w`. -/
theorem self_mem_wordPerms {α : Type*} [DecidableEq α] (w : List α) : w ∈ wordPerms w :=
  mem_wordPerms.mpr List.Perm.rfl

/-- The reversal `w.reverse` belongs to `wordPerms w`. -/
theorem reverse_mem_wordPerms {α : Type*} [DecidableEq α] (w : List α) : w.reverse ∈ wordPerms w :=
  mem_wordPerms.mpr (List.reverse_perm w)

/-- If `v ∈ wordPerms w`, then `v.reverse ∈ wordPerms w`. -/
theorem reverse_mem_of_mem_wordPerms {α : Type*} [DecidableEq α] {w v : List α}
    (hv : v ∈ wordPerms w) : v.reverse ∈ wordPerms w :=
  mem_wordPerms.mpr ((List.reverse_perm v).trans (mem_wordPerms.mp hv))

/-- Every list in `wordPerms w` has the same length as `w`. -/
theorem length_eq_of_mem_wordPerms {α : Type*} [DecidableEq α] {w v : List α}
    (hv : v ∈ wordPerms w) : v.length = w.length := (mem_wordPerms.mp hv).length_eq

/-- Permutation-equivalent lists have identical `wordPerms` sets. -/
theorem wordPerms_perm_congr {α : Type*} [DecidableEq α] {u w : List α} (h : u.Perm w) :
    wordPerms u = wordPerms w := by
  ext v; simp only [mem_wordPerms]; exact ⟨fun hvu ↦ hvu.trans h, fun hvw ↦ hvw.trans h.symm⟩

private def boolLists : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | n + 1, 0 => (boolLists n 0).image (false :: ·)
  | n + 1, k + 1 => (boolLists n k).image (true :: ·) ∪ (boolLists n (k + 1)).image (false :: ·)

private lemma mem_boolLists :
    ∀ {n k : ℕ} {b : List Bool}, b ∈ boolLists n k ↔ b.length = n ∧ b.count true = k
  | 0, 0, b => by cases b <;> simp [boolLists]
  | 0, _ + 1, b => by cases b <;> simp [boolLists]
  | n + 1, 0, b => by cases b with | nil => simp [boolLists] | cons h _ => cases h <;>
      simp [boolLists, mem_boolLists]
  | n + 1, k + 1, b => by cases b with | nil => simp [boolLists] | cons h _ => cases h <;>
      simp [boolLists, mem_boolLists]

private lemma card_boolLists : ∀ n k : ℕ, (boolLists n k).card = Nat.choose n k
  | 0, 0 => by simp [boolLists]
  | 0, _ + 1 => by simp [boolLists]
  | n + 1, 0 => by
    simp only [boolLists, Nat.choose_zero_right]
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
      card_boolLists n 0, Nat.choose_zero_right]
  | n + 1, k + 1 => by
    rw [boolLists, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
      card_boolLists n k, card_boolLists n (k + 1), Nat.choose_succ_succ', add_comm]
    rw [Finset.disjoint_left]; rintro x hx hy
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨_, _, h⟩ := Finset.mem_image.mp hy
    exact Bool.noConfusion (List.cons.inj h).1

private lemma count_true_add_count_false :
    ∀ b : List Bool, b.count true + b.count false = b.length
  | [] => rfl
  | hd :: tl => by have ih := count_true_add_count_false tl; cases hd <;> simp <;> omega

private lemma count_map_beq {α : Type*} [DecidableEq α] (a : α) :
    ∀ l : List α, (l.map (· == a)).count true = l.count a
  | [] => rfl
  | x :: tl => by
    have ih := count_map_beq a tl
    by_cases hx : x = a
    · subst x; simp [ih]
    · simp [hx, ih]

private lemma count_false_map_beq {α : Type*} [DecidableEq α] (a : α) :
    ∀ l : List α, (l.map (· == a)).count false = (l.filter (fun x ↦ decide (a ≠ x))).length
  | [] => rfl
  | y :: tl => by
    have ih := count_false_map_beq a tl; rw [List.map_cons, List.filter_cons]
    by_cases hy : a = y
    · subst y
      simp only [beq_self_eq_true, List.count_cons, decide_eq_true_eq, ne_self_iff_false,
        ↓reduceIte]
      exact ih
    · have hne : decide (a ≠ y) = true := decide_eq_true hy
      simp only [beq_false_of_ne (Ne.symm hy), List.count_cons, hne, ↓reduceIte, List.length_cons]
      simp [ih]

private def placeAtBool {α : Type*} (a : α) : List Bool → List α → List α
  | [], _ => []
  | true :: bs, r => a :: placeAtBool a bs r
  | false :: _, [] => []
  | false :: bs, x :: r => x :: placeAtBool a bs r

private lemma placeAtBool_spec {α : Type*} [DecidableEq α] (a : α) :
    ∀ (b : List Bool) (r : List α), (∀ x ∈ r, a ≠ x) → b.count false = r.length →
      (placeAtBool a b r).map (· == a) = b ∧
        (placeAtBool a b r).filter (fun x ↦ decide (a ≠ x)) = r
  | [], r, _, hlen => by cases r <;> [exact ⟨rfl, rfl⟩; simp at hlen]
  | true :: bs, r, hr, hlen => by
    obtain ⟨ih1, ih2⟩ := placeAtBool_spec a bs r hr (by simpa using hlen)
    refine ⟨by simp [placeAtBool, ih1], ?_⟩
    rw [placeAtBool, List.filter_cons]
    simp only [decide_eq_true_eq, ne_self_iff_false, ↓reduceIte]; exact ih2
  | false :: _, [], _, hlen => by simp at hlen
  | false :: bs, x :: r', hr, hlen => by
    have hne : a ≠ x := hr x List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := placeAtBool_spec a bs r'
      (fun y hy ↦ hr y (List.mem_cons_of_mem x hy)) (by simpa [List.count_cons] using hlen)
    refine ⟨by simp [placeAtBool, hne.symm, ih1], ?_⟩
    rw [placeAtBool, List.filter_cons]
    simp only [decide_eq_true_eq, eq_true hne, ↓reduceIte, List.cons.injEq, true_and]; exact ih2

private lemma list_eq_of_map_beq_of_filter_ne {α : Type*} [DecidableEq α] (a : α) :
    ∀ {l₁ l₂ : List α}, l₁.map (· == a) = l₂.map (· == a) →
      l₁.filter (fun x ↦ decide (a ≠ x)) = l₂.filter (fun x ↦ decide (a ≠ x)) → l₁ = l₂
  | [], [], _, _ => rfl
  | [], _ :: _, hm, _ => by simp at hm
  | _ :: _, [], hm, _ => by simp at hm
  | x :: t₁, y :: t₂, hm, hf => by
    simp only [List.map_cons, List.cons.injEq] at hm; obtain ⟨hxy_b, hm'⟩ := hm
    by_cases hx : x = a
    · subst x; have hy : y = a := by simpa using hxy_b.symm
      rw [hy] at hf ⊢; rw [List.filter_cons, List.filter_cons] at hf
      simp only [decide_eq_true_eq, ne_self_iff_false, ↓reduceIte] at hf
      rw [list_eq_of_map_beq_of_filter_ne a hm' hf]
    · have hy : y ≠ a := fun h ↦ by subst h; simp [beq_false_of_ne hx] at hxy_b
      rw [List.filter_cons, List.filter_cons] at hf
      simp only [decide_eq_true_eq, eq_true (Ne.symm hx), eq_true (Ne.symm hy), ↓reduceIte] at hf
      obtain ⟨hxy, hf'⟩ := List.cons.inj hf
      rw [hxy, list_eq_of_map_beq_of_filter_ne a hm' hf']

/-- The number of distinct permutations of a list `w` equals `(w : Multiset α).countPerms`. -/
theorem card_wordPerms_eq_countPerms {α : Type*} [DecidableEq α] (w : List α) :
    (wordPerms w).card = (w : Multiset α).countPerms := by
  induction hn : w.length using Nat.strongRecOn generalizing w with
  | ind n ih =>
    cases w with
    | nil => simp [wordPerms]
    | cons a tail =>
      let w0 := a :: tail; let p : α → Bool := fun x ↦ decide (a ≠ x); let w' := w0.filter p
      have hw'_len : w'.length < n := by
        have hle : w'.length ≤ tail.length := by
          simpa [w', w0, p] using List.length_filter_le p tail
        rw [← hn]; exact Nat.lt_succ_of_le hle
      have ih' : (wordPerms w').card = (w' : Multiset α).countPerms := ih w'.length hw'_len w' rfl
      have hmul : (w0 : Multiset α).countPerms =
          w0.length.choose (w0.count a) * (w' : Multiset α).countPerms := by
        have hf : ((w0 : Multiset α).filter (a ≠ ·)) = (w' : Multiset α) :=
          Multiset.filter_coe (fun x ↦ a ≠ x) w0
        simpa [hf] using Multiset.countPerms_filter_ne a (w0 : Multiset α)
      rw [hmul, ← ih', ← card_boolLists w0.length (w0.count a), ← Finset.card_product]
      refine Finset.card_bij (fun l _ ↦ (l.map (· == a), l.filter p)) ?_ ?_ ?_
      · intro l hl; have hp : l.Perm w0 := mem_wordPerms.mp hl
        refine Finset.mem_product.mpr ⟨mem_boolLists.mpr ?_, mem_wordPerms.mpr (hp.filter p)⟩
        rw [List.length_map, hp.length_eq, count_map_beq, hp.count_eq]; exact ⟨rfl, rfl⟩
      · intro _ _ _ _ heq
        obtain ⟨hm, hf⟩ := Prod.ext_iff.mp heq; exact list_eq_of_map_beq_of_filter_ne a hm hf
      · intro ⟨b, r⟩ hbr
        obtain ⟨hb, hr⟩ := Finset.mem_product.mp hbr
        obtain ⟨hblen, hbcnt⟩ := mem_boolLists.mp hb
        have hblen' : b.length = w0.length := hblen
        have hbcnt' : b.count true = w0.count a := hbcnt
        have hr_perm : r.Perm w' := mem_wordPerms.mp hr
        have hr_mem : ∀ x ∈ r, a ≠ x := fun x hx ↦ by
          simpa [p] using (List.mem_filter.mp (hr_perm.subset hx)).2
        have hw'_cnt : w'.length + w0.count a = w0.length := by
          have hsum := count_true_add_count_false (w0.map (· == a))
          rw [count_map_beq, count_false_map_beq, List.length_map] at hsum
          change w0.count a + w'.length = w0.length at hsum; omega
        have hbfalse : b.count false = r.length := by
          have hsum := count_true_add_count_false b; rw [hr_perm.length_eq]; omega
        obtain ⟨hl_map, hl_filt⟩ := placeAtBool_spec a b r hr_mem hbfalse
        have hl_perm : (placeAtBool a b r).Perm w0 := by
          rw [List.perm_iff_count]; intro x
          by_cases hx : a = x
          · subst hx; rw [← count_map_beq a _, hl_map, hbcnt']
          · have hcf : ∀ l : List α, (l.filter p).count x = l.count x := fun l ↦ by
              rw [← Multiset.coe_count, ← Multiset.filter_coe,
                Multiset.count_filter_of_pos (by simpa [p] using hx), Multiset.coe_count]
            rw [← hcf (placeAtBool a b r), hl_filt, ← hcf w0]
            simpa [w'] using hr_perm.count_eq (a := x)
        exact ⟨placeAtBool a b r, mem_wordPerms.mpr hl_perm, Prod.ext hl_map hl_filt⟩

/-- Multinomial cardinality formula for `wordPerms w` over any containing `s : Finset α` with
`∀ x ∈ s, w.count x = p x`. -/
theorem card_wordPerms_eq_multinomial {α : Type*} [DecidableEq α] {w : List α}
    {s : Finset α} {p : α → ℕ} (hs : ∀ x ∈ w, x ∈ s) (hp : ∀ x ∈ s, w.count x = p x) :
    (wordPerms w).card = Nat.multinomial s p := by
  rw [card_wordPerms_eq_countPerms]
  change (w : Multiset α).toFinsupp.multinomial = Nat.multinomial s p
  have hsub : (w : Multiset α).toFinsupp.support ⊆ s := fun x hx ↦ by
    rw [Finsupp.mem_support_iff, Multiset.toFinsupp_apply, Multiset.coe_count, ne_eq,
      List.count_eq_zero] at hx
    exact hs x (not_not.mp hx)
  rw [Finsupp.multinomial_eq_of_support_subset hsub]
  exact Nat.multinomial_congr fun x hx ↦ by simpa [Multiset.toFinsupp_apply] using hp x hx

private lemma count_flatMap_replicate {α : Type*} [DecidableEq α] {d : ℕ} {a : Fin d → α}
    (ha : Function.Injective a) (p : Fin d → ℕ) :
    ∀ {l : List (Fin d)}, l.Nodup →
      ∀ i : Fin d,
        (l.flatMap fun j ↦ List.replicate (p j) (a j)).count (a i) = if i ∈ l then p i else 0
  | [], _, _ => by simp
  | j :: tl, hnd, i => by
    rw [List.nodup_cons] at hnd; have ih := count_flatMap_replicate ha p hnd.2 i
    rw [List.flatMap_cons, List.count_append, ih]
    by_cases hij : i = j
    · subst hij; simp [hnd.1]
    · have hne : a j ≠ a i := fun h ↦ hij (ha h).symm
      have hc0 : (List.replicate (p j) (a j)).count (a i) = 0 :=
        List.count_eq_zero.mpr (fun h ↦ hne (List.mem_replicate.mp h).2.symm)
      simp [hij, hc0]

/-- Multinomial cardinality formula for injective digit-block words
`(List.finRange d).flatMap (fun i ↦ List.replicate (p i) (a i))`. -/
theorem card_wordPerms_flatMap_replicate {α : Type*} [DecidableEq α] {d : ℕ} {a : Fin d → α}
    (ha : Function.Injective a) (p : Fin d → ℕ) :
    (wordPerms ((List.finRange d).flatMap fun i ↦ List.replicate (p i) (a i))).card =
      Nat.multinomial Finset.univ p := by
  let w := (List.finRange d).flatMap fun i ↦ List.replicate (p i) (a i)
  have hsub : ∀ x ∈ w, x ∈ (Finset.univ : Finset (Fin d)).image a := fun x hx ↦ by
    rw [List.mem_flatMap] at hx; obtain ⟨i, _, hxi⟩ := hx
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (List.mem_replicate.mp hxi).2.symm⟩
  rw [card_wordPerms_eq_multinomial hsub (fun _ _ ↦ rfl)]
  have hcnt : ∀ i : Fin d, w.count (a i) = p i := fun i ↦ by
    simpa [w] using count_flatMap_replicate ha p (List.nodup_finRange d) i
  have hinj : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      ∀ j ∈ (Finset.univ : Finset (Fin d)), a i = a j → i = j := fun _ _ _ _ h ↦ ha h
  rw [Nat.multinomial, Nat.multinomial, Finset.sum_image hinj, Finset.prod_image hinj]
  congr 1; · congr 1; exact Finset.sum_congr rfl fun i _ ↦ hcnt i
  · exact Finset.prod_congr rfl fun i _ ↦ by rw [hcnt i]

/-- Real-valued factorial ratio for `(wordPerms w).card` on injective digit-block words. -/
theorem card_wordPerms_flatMap_replicate_real {α : Type*} [DecidableEq α] {d : ℕ} {a : Fin d → α}
    (ha : Function.Injective a) (p : Fin d → ℕ) :
    ((wordPerms ((List.finRange d).flatMap fun i ↦ List.replicate (p i) (a i))).card : ℝ) =
      ((∑ i, p i).factorial : ℝ) / ∏ i, ((p i).factorial : ℝ) := by
  rw [card_wordPerms_flatMap_replicate ha p]
  have hcast : ((Nat.multinomial Finset.univ p : ℕ) : ℝ) *
      (∏ i : Fin d, ((p i).factorial : ℝ)) = ((∑ i, p i).factorial : ℝ) := by
    exact_mod_cast (mul_comm _ _).trans (Nat.multinomial_spec (Finset.univ : Finset (Fin d)) p)
  have hne : (∏ i : Fin d, ((p i).factorial : ℝ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro i _; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact eq_div_of_mul_eq hne hcast

/-- The Abelian reversal class `abelianRevClass w` of reversal classes `[v]` for `v ~ w`. -/
def abelianRevClass {α : Type*} [DecidableEq α] (w : List α) : Finset (RevClass α) :=
  (wordPerms w).image revMk

/-- Defining formula for `GenContFract.abelianRevClass`. -/
theorem abelianRevClass_def {α : Type*} [DecidableEq α] (w : List α) :
    abelianRevClass w = (wordPerms w).image revMk := by rfl

/-- Membership characterization for `abelianRevClass w`. -/
@[simp, grind =]
theorem mem_abelianRevClass {α : Type*} [DecidableEq α] {w : List α} {x : RevClass α} :
    x ∈ abelianRevClass w ↔ ∃ v ∈ wordPerms w, revMk v = x := by simp [abelianRevClass]

/-- `revMk v` lies in `abelianRevClass w` if and only if `v ∈ wordPerms w`. -/
theorem revMk_mem_abelianRevClass_iff {α : Type*} [DecidableEq α] {w v : List α} :
    revMk v ∈ abelianRevClass w ↔ v ∈ wordPerms w := by
  constructor
  · intro hv; obtain ⟨u, hu, huv⟩ := mem_abelianRevClass.mp hv
    rcases revMk_eq_iff.mp huv with rfl | rfl
    · exact hu
    · simpa using reverse_mem_of_mem_wordPerms hu
  · intro hv; exact mem_abelianRevClass.mpr ⟨v, hv, rfl⟩

/-- Permutation-equivalent lists have identical `abelianRevClass` sets. -/
theorem abelianRevClass_perm_congr {α : Type*} [DecidableEq α] {u w : List α} (h : u.Perm w) :
    abelianRevClass u = abelianRevClass w := by simp [abelianRevClass, wordPerms_perm_congr h]

/-- Each reversal class contains at most two words: `|(wordPerms w)| ≤ 2 * |abelianRevClass w|`.
-/
theorem card_wordPerms_le_two_mul_card_abelianRevClass {α : Type*} [DecidableEq α] (w : List α) :
    (wordPerms w).card ≤ 2 * (abelianRevClass w).card := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := revMk) (s := wordPerms w)
    (t := abelianRevClass w) fun v hv ↦ revMk_mem_abelianRevClass_iff.mpr hv
  rw [hfib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx ↦ ?_; obtain ⟨u, _, rfl⟩ := mem_abelianRevClass.mp hx
  have hsub : (wordPerms w).filter (fun v ↦ revMk v = revMk u) ⊆ {u, u.reverse} := fun v hv ↦ by
    have huv := revMk_eq_iff.mp (Finset.mem_filter.mp hv).2
    simpa [Finset.mem_insert, Finset.mem_singleton] using huv
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

end PermutationClass

/-! ### 3. Continuant Multiplicity and Distinct-Value Count -/

section Multiplicity

variable {R : Type*} [CommSemiring R] [DecidableEq R]

/-- The **continuant multiplicity** of `w : List R`: number of classes in `abelianRevClass w`
with continuant `continuant w`. -/
def continuantMultiplicity (w : List R) : ℕ :=
  ((abelianRevClass w).filter fun x ↦ revContinuant x = continuant w).card

/-- Defining formula for `GenContFract.continuantMultiplicity`. -/
theorem continuantMultiplicity_def (w : List R) :
    continuantMultiplicity w =
      ((abelianRevClass w).filter fun x ↦ revContinuant x = continuant w).card := by rfl

/-- Every list `w` has continuant multiplicity at least `1`. -/
theorem one_le_continuantMultiplicity (w : List R) : 1 ≤ continuantMultiplicity w := by
  rw [continuantMultiplicity_def]
  exact Finset.card_pos.mpr ⟨revMk w, Finset.mem_filter.mpr
    ⟨revMk_mem_abelianRevClass_iff.mpr (self_mem_wordPerms w), revContinuant_revMk w⟩⟩

/-- Reversing a list preserves its continuant multiplicity. -/
@[simp]
theorem continuantMultiplicity_reverse (w : List R) :
    continuantMultiplicity w.reverse = continuantMultiplicity w := by
  simp only [continuantMultiplicity_def, continuant_reverse]
  rw [abelianRevClass_perm_congr (List.reverse_perm w)]

/-- Reversal-equivalent lists have equal continuant multiplicity. -/
theorem continuantMultiplicity_eq_of_revEquiv {u v : List R} (h : revRel R u v) :
    continuantMultiplicity u = continuantMultiplicity v := by
  rcases h with rfl | rfl
  · rfl
  · exact continuantMultiplicity_reverse _

/-- Permutation-equivalent lists with equal Euler continuants have equal multiplicity. -/
theorem continuantMultiplicity_eq_of_perm_rev {u v : List R}
    (hperm : u.Perm v) (hcont : continuant u = continuant v) :
    continuantMultiplicity u = continuantMultiplicity v := by
  simp only [continuantMultiplicity_def, hcont]; rw [abelianRevClass_perm_congr hperm]

/-- The number of distinct continuant values attained on `abelianRevClass w`. -/
def distinctContinuantCount (w : List R) : ℕ := ((abelianRevClass w).image revContinuant).card

/-- Defining formula for `GenContFract.distinctContinuantCount`. -/
theorem distinctContinuantCount_def (w : List R) :
    distinctContinuantCount w = ((abelianRevClass w).image revContinuant).card := by rfl

/-- Every list `w` attains at least `1` distinct continuant value in `abelianRevClass w`. -/
theorem one_le_distinctContinuantCount (w : List R) : 1 ≤ distinctContinuantCount w := by
  rw [distinctContinuantCount_def]
  exact Finset.card_pos.mpr ⟨continuant w, Finset.mem_image.mpr
    ⟨revMk w, revMk_mem_abelianRevClass_iff.mpr (self_mem_wordPerms w), revContinuant_revMk w⟩⟩

/-- The number of distinct continuant values is at most `|(abelianRevClass w)|`. -/
theorem distinctContinuantCount_le_card_abelianRevClass (w : List R) :
    distinctContinuantCount w ≤ (abelianRevClass w).card := Finset.card_image_le

/-- Pigeonhole upper bound: `|(abelianRevClass w)|` is bounded by `distinctContinuantCount w` times
the maximum continuant multiplicity attained in `wordPerms w`. -/
theorem card_abelianRevClass_le_distinctContinuantCount_mul_max (w : List R) :
    (abelianRevClass w).card ≤
      distinctContinuantCount w * (wordPerms w).sup continuantMultiplicity := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := revContinuant) (s := abelianRevClass w)
    (t := (abelianRevClass w).image revContinuant) fun x hx ↦ Finset.mem_image_of_mem _ hx
  rw [hfib, distinctContinuantCount_def, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  obtain ⟨x, hx, hcx⟩ := Finset.mem_image.mp hc; obtain ⟨v, hv, rfl⟩ := mem_abelianRevClass.mp hx
  have hfib_eq : ((abelianRevClass w).filter fun y ↦ revContinuant y = c).card =
      continuantMultiplicity v := by
    rw [continuantMultiplicity_def, ← hcx, revContinuant_revMk,
      abelianRevClass_perm_congr (mem_wordPerms.mp hv)]
  rw [hfib_eq]; exact Finset.le_sup hv

/-- Pigeonhole criterion: if `μ₀ * distinctContinuantCount w < |(abelianRevClass w)|`, some
permutation `v ∈ wordPerms w` has `μ₀ < continuantMultiplicity v`. -/
theorem exists_perm_lt_continuantMultiplicity_of_mul_lt {w : List R} {μ₀ : ℕ}
    (hlt : μ₀ * distinctContinuantCount w < (abelianRevClass w).card) :
    ∃ v ∈ wordPerms w, μ₀ < continuantMultiplicity v := by
  have hle := card_abelianRevClass_le_distinctContinuantCount_mul_max w
  have hsup : μ₀ < (wordPerms w).sup continuantMultiplicity := by
    have hlt' : μ₀ * distinctContinuantCount w <
        (wordPerms w).sup continuantMultiplicity * distinctContinuantCount w := by
      linarith [mul_comm (distinctContinuantCount w) ((wordPerms w).sup continuantMultiplicity)]
    exact Nat.lt_of_mul_lt_mul_right hlt'
  obtain ⟨v, hv, hveq⟩ := Finset.exists_mem_eq_sup (wordPerms w)
    ⟨w, self_mem_wordPerms w⟩ continuantMultiplicity
  exact ⟨v, hv, hveq ▸ hsup⟩

end Multiplicity

/-! ### 4. Open Conjecture (`Ramharter–Zamboni 2021`) -/

section Conjecture

/-- **Ramharter–Zamboni exact continuant multiplicity conjecture** (2021, open problem): for
every alphabet `a : Fin s → ℕ` (`s ≥ 2`, `StrictMono a`, `∀ i, 1 ≤ a i`) and every `μ ≥ 2`,
infinitely many words `w : List ℕ` over the range of `a` have `continuantMultiplicity w = μ`. -/
def ExactContinuantMultiplicityConjecture : Prop :=
  ∀ (s : ℕ), 2 ≤ s → ∀ (a : Fin s → ℕ), StrictMono a → (∀ i, 1 ≤ a i) →
    ∀ (μ : ℕ), 2 ≤ μ →
      {w : List ℕ | (∀ x ∈ w, ∃ i, a i = x) ∧ continuantMultiplicity w = μ}.Infinite

/-- Definitional unfolding of `GenContFract.ExactContinuantMultiplicityConjecture`. -/
theorem exactContinuantMultiplicityConjecture_def :
    ExactContinuantMultiplicityConjecture =
      (∀ (s : ℕ), 2 ≤ s → ∀ (a : Fin s → ℕ), StrictMono a → (∀ i, 1 ≤ a i) →
        ∀ (μ : ℕ), 2 ≤ μ →
          {w : List ℕ | (∀ x ∈ w, ∃ i, a i = x) ∧ continuantMultiplicity w = μ}.Infinite) := by
  rfl

/-- For any alphabet `a : Fin s → ℕ` and `μ : ℕ`, infinitude of words with
`continuantMultiplicity w = μ` is equivalent to infinitude of their image in `RevClass ℕ`. -/
theorem infinite_words_iff_infinite_revClass {s : ℕ} (a : Fin s → ℕ) (μ : ℕ) :
    {w : List ℕ | (∀ x ∈ w, ∃ i, a i = x) ∧ continuantMultiplicity w = μ}.Infinite ↔
      {x : RevClass ℕ | ∃ w : List ℕ, revMk w = x ∧
        (∀ z ∈ w, ∃ i, a i = z) ∧ continuantMultiplicity w = μ}.Infinite := by
  let S : Set (List ℕ) := {w | (∀ z ∈ w, ∃ i, a i = z) ∧ continuantMultiplicity w = μ}
  let T : Set (RevClass ℕ) :=
    {x | ∃ w : List ℕ, revMk w = x ∧ (∀ z ∈ w, ∃ i, a i = z) ∧ continuantMultiplicity w = μ}
  have himg : revMk '' S = T := by
    ext x; simp only [Set.mem_image, S, T, Set.mem_ofPred_eq]
    exact ⟨fun ⟨w, hw, hx⟩ ↦ ⟨w, hx, hw⟩, fun ⟨w, hx, hw⟩ ↦ ⟨w, hw, hx⟩⟩
  constructor
  · intro hSinf hTfin
    have hfib : ∀ x : RevClass ℕ, ({w : List ℕ | revMk w = x}).Finite := fun x ↦ by
      induction x using RevClass.ind with | _ u =>
      refine Set.Finite.subset (Set.Finite.insert u (Set.finite_singleton u.reverse)) ?_
      intro w hw; simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using revMk_eq_iff.mp hw
    have hsub : S ⊆ ⋃ x ∈ T, {w : List ℕ | revMk w = x} := fun w hw ↦
      Set.mem_biUnion ⟨w, rfl, hw⟩ rfl
    exact hSinf ((hTfin.biUnion fun x _ ↦ hfib x).subset hsub)
  · intro hTinf; change T.Infinite at hTinf; rw [← himg] at hTinf; exact hTinf.of_image revMk

/-- Equivalence between `ExactContinuantMultiplicityConjecture` on `List ℕ` and on `RevClass ℕ`.
-/
theorem exactContinuantMultiplicityConjecture_iff_revClass :
    ExactContinuantMultiplicityConjecture ↔
      ∀ (s : ℕ), 2 ≤ s → ∀ (a : Fin s → ℕ), StrictMono a → (∀ i, 1 ≤ a i) →
        ∀ (μ : ℕ), 2 ≤ μ →
          {x : RevClass ℕ | ∃ w : List ℕ, revMk w = x ∧
            (∀ z ∈ w, ∃ i, a i = z) ∧ continuantMultiplicity w = μ}.Infinite := by
  rw [exactContinuantMultiplicityConjecture_def]
  exact forall₅_congr fun _ _ a _ _ ↦ forall₂_congr fun μ _ ↦
    infinite_words_iff_infinite_revClass a μ

end Conjecture

/-! ### 5. Concrete Witnesses on `List ℕ` -/

section Witnesses

private lemma mem_continuantFilter_of_perm {w v : List ℕ}
    (hp : v.Perm w) (hk : continuant v = continuant w) :
    revMk v ∈ (abelianRevClass w).filter fun x ↦ revContinuant x = continuant w :=
  Finset.mem_filter.mpr ⟨revMk_mem_abelianRevClass_iff.mpr (mem_wordPerms.mpr hp),
    by rw [revContinuant_revMk, hk]⟩

/-- Concrete witness on `[1, 2, 3, 4]`: both `[1, 2, 3, 4]` and `[2, 3, 1, 4]` evaluate to `43` in
distinct reversal classes, yielding `2 ≤ continuantMultiplicity [1, 2, 3, 4]`. -/
theorem continuant_multiplicity_four_witness :
    continuant ([1, 2, 3, 4] : List ℕ) = 43 ∧
      continuant ([2, 3, 1, 4] : List ℕ) = 43 ∧
      revMk ([1, 2, 3, 4] : List ℕ) ≠ revMk ([2, 3, 1, 4] : List ℕ) ∧
      2 ≤ continuantMultiplicity ([1, 2, 3, 4] : List ℕ) := by
  have hk1 : continuant ([1, 2, 3, 4] : List ℕ) = 43 := by simp
  have hk2 : continuant ([2, 3, 1, 4] : List ℕ) = 43 := by simp
  have hne : revMk ([1, 2, 3, 4] : List ℕ) ≠ revMk ([2, 3, 1, 4] : List ℕ) := by
    rw [ne_eq, revMk_eq_iff]; decide
  have hperm : ([2, 3, 1, 4] : List ℕ).Perm [1, 2, 3, 4] := by
    rw [List.perm_iff_count]; intro a; simp only [List.count_cons, List.count_nil]; omega
  have hsub : {revMk ([1, 2, 3, 4] : List ℕ), revMk ([2, 3, 1, 4] : List ℕ)} ⊆
      (abelianRevClass ([1, 2, 3, 4] : List ℕ)).filter
        fun x ↦ revContinuant x = continuant ([1, 2, 3, 4] : List ℕ) := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact mem_continuantFilter_of_perm List.Perm.rfl rfl
    · rw [Finset.mem_singleton.mp hx']
      exact mem_continuantFilter_of_perm hperm (hk2.trans hk1.symm)
  have h2 : 2 ≤ continuantMultiplicity ([1, 2, 3, 4] : List ℕ) := by
    rw [continuantMultiplicity_def, ← Finset.card_pair hne]; exact Finset.card_le_card hsub
  exact ⟨hk1, hk2, hne, h2⟩

/-- Concrete multiplicity-`1` witness: `continuantMultiplicity [1, 1, 2, 2] = 1`. -/
theorem continuant_multiplicity_one_witness :
    continuantMultiplicity ([1, 1, 2, 2] : List ℕ) = 1 := by
  apply Nat.le_antisymm _ (one_le_continuantMultiplicity _)
  rw [continuantMultiplicity_def, Finset.card_le_one]
  have h_eq : ∀ z ∈ (abelianRevClass ([1, 1, 2, 2] : List ℕ)).filter
      (fun u ↦ revContinuant u = continuant ([1, 1, 2, 2] : List ℕ)),
      z = revMk ([1, 1, 2, 2] : List ℕ) := by
    intro z hz; obtain ⟨hz_ab, hz_cont⟩ := Finset.mem_filter.mp hz
    obtain ⟨v, hv, rfl⟩ := mem_abelianRevClass.mp hz_ab
    have hp : v.Perm [1, 1, 2, 2] := mem_wordPerms.mp hv
    have hlen : v.length = 4 := hp.length_eq
    have hmem : ∀ e ∈ v, e = 1 ∨ e = 2 := fun e he ↦ by simpa using hp.subset he
    have hc1 : v.count 1 = 2 := by rw [hp.count_eq]; simp
    have hkv : continuant v = 12 := by simpa [revContinuant_revMk] using hz_cont
    clear hz_ab hv hp
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, v = [a, b, c, d] := by
      rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | e⟩⟩⟩⟩ <;>
        first | exact ⟨_, _, _, _, rfl⟩ | simp at hlen
    have ha := hmem a (by simp); have hb := hmem b (by simp)
    have hc := hmem c (by simp); have hd := hmem d (by simp)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    all_goals
      first
      | (exfalso; revert hc1; decide)
      | (exfalso; simp only [continuant_cons_cons, continuant_singleton] at hkv; omega)
      | (rw [revMk_eq_iff]; decide)
  intro x hx y hy; rw [h_eq x hx, h_eq y hy]

/-- Concrete witness of multiplicity at least `3`: `3 ≤ continuantMultiplicity [1, 1, 1, 3, 2]`
via `[1, 1, 1, 3, 2]`, `[3, 1, 1, 2, 1]`, and `[2, 1, 3, 1, 1]`, all evaluating to `25`. -/
theorem continuant_multiplicity_three_witness :
    3 ≤ continuantMultiplicity ([1, 1, 1, 3, 2] : List ℕ) := by
  let w₁ : List ℕ := [1, 1, 1, 3, 2]
  let w₂ : List ℕ := [3, 1, 1, 2, 1]
  let w₃ : List ℕ := [2, 1, 3, 1, 1]
  have h12 : revMk w₁ ≠ revMk w₂ := by rw [ne_eq, revMk_eq_iff]; decide
  have h13 : revMk w₁ ≠ revMk w₃ := by rw [ne_eq, revMk_eq_iff]; decide
  have h23 : revMk w₂ ≠ revMk w₃ := by rw [ne_eq, revMk_eq_iff]; decide
  have hp2 : w₂.Perm w₁ := by
    rw [List.perm_iff_count]; intro a; simp [w₁, w₂, List.count_cons]; omega
  have hp3 : w₃.Perm w₁ := by
    rw [List.perm_iff_count]; intro a; simp [w₁, w₃, List.count_cons]; omega
  have hsub : {revMk w₁, revMk w₂, revMk w₃} ⊆
      (abelianRevClass w₁).filter fun x ↦ revContinuant x = continuant w₁ := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_continuantFilter_of_perm List.Perm.rfl rfl
    · exact mem_continuantFilter_of_perm hp2 (by simp [w₁, w₂])
    · exact mem_continuantFilter_of_perm hp3 (by simp [w₁, w₃])
  have hcard : ({revMk w₁, revMk w₂, revMk w₃} : Finset (RevClass ℕ)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]; simp [h12, h13]
  rw [continuantMultiplicity_def, ← hcard]; exact Finset.card_le_card hsub

end Witnesses

end GenContFract
