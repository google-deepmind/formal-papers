module

public import PaperLib.Combinatorics.PermutationPattern.StackSort

/-!
# Right-Greedy Pattern-Avoiding Stack-Sorting and Knuth's Theorem

Defines pattern containment and avoidance on finite lists of natural numbers
(`List.ListContainsPattern`, `List.ListAvoidsPattern`), the right-greedy `T`-avoiding
stack-sorting operator (`List.stackSortWithFuel`, `List.stackSortWithAux`, `List.stackSortWith`),
stack reachability and LIFO ordering invariants, reduction under `123`-avoidance when `321` is
forbidden, the lift to `Equiv.Perm (Fin n)` (`Equiv.Perm.stackSortWith`, `Equiv.Perm.stackSortBy`,
`Equiv.Perm.westStackSort`, `Equiv.Perm.pairMachineSort`, `Equiv.Perm.pairMachineSortable`),
coincidence of the `{21}`-avoiding machine with West's recursive stack-sorting map (`StackSort`),
Knuth's characterization of West-stack-sortable permutations via `231`-avoidance, and the
canonical open conjecture of Baril, Cerbai, Khalil, and Vajnovszki on two-stack sorting.

## Main declarations

- **List pattern containment and avoidance**: `List.ListContainsPattern`,
  `List.ListAvoidsPattern`, `List.listContainsPattern_def`, `List.listAvoidsPattern_def`,
  `List.listAvoidsPattern_iff`, computable `Decidable` instances,
  `List.listContainsPattern_ofFn_iff`, `List.listAvoidsPattern_ofFn_iff`,
  `List.ListContainsPattern.of_sublist`, `List.listContainsPattern_reverse_iff`,
  `List.listAvoidsPattern_perm21_iff`.
- **Right-greedy pattern-avoiding stack-sorting on `List ℕ`**: `List.stackSortWithFuel`,
  `List.stackSortWithAux`, `List.stackSortWith`, `List.stackSortWithAux_perm`,
  `List.stackSortWith_perm`, `List.length_stackSortWith`, `List.Nodup.stackSortWith`,
  `List.stackSortWith_perm21_eq_stackSort`.
- **Stack invariants and reduction**: `List.StackSortReachable`,
  `List.stackSortWithAux_stack_avoids`, `List.idxOf_lt_of_above_in_stack`,
  `List.idxOf_lt_of_pop_step`, `List.stackSortWithAux_congr`, `List.stackSortWith_congr`,
  `List.stackSortWith_erase_perm321_of_avoids_perm123`.
- **Permutation operators, Knuth's theorem, and open conjecture**: `Equiv.Perm.stackSortWith`,
  `Equiv.Perm.stackSortBy`, `Equiv.Perm.westStackSort`, `Equiv.Perm.westStackSort_eq_stackSort`,
  `Equiv.Perm.pairMachineSort`, `Equiv.Perm.pairMachineSortable`,
  `Equiv.Perm.westStackSort_eq_one_iff_avoidsPattern_perm231`,
  `Equiv.Perm.mem_pairMachineSortable_iff`, `Equiv.Perm.BarilCerbaiKhalilVajnovszkiConjecture`,
  `Equiv.Perm.barilCerbaiKhalilVajnovszkiConjecture_def`.

## References

* Christopher Bao, Giulio Cerbai, Yunseo Choi, Katelyn Gan, Owen Zhang, *On a conjecture on
  pattern-avoiding machines*, arXiv:2308.09344 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace List

section ListPattern

/-- A list `l : List ℕ` contains the permutation pattern `π : PatternPerm` when there exists a
strictly increasing index map `f : Fin π.size → Fin l.length` whose selected entries `l[(f i).val]`
are order-isomorphic to `π.perm`. -/
@[expose] def ListContainsPattern (π : PatternPerm) (l : List ℕ) : Prop :=
  ∃ f : Fin π.size → Fin l.length,
    StrictMono f ∧ IsOrderIsomorphic (fun i ↦ l[(f i).val]) π.perm

/-- A list `l : List ℕ` avoids the permutation pattern `π : PatternPerm` when it does not contain
`π`. -/
@[expose] def ListAvoidsPattern (π : PatternPerm) (l : List ℕ) : Prop :=
  ¬ ListContainsPattern π l

theorem listContainsPattern_def (π : PatternPerm) (l : List ℕ) :
    ListContainsPattern π l ↔
      ∃ f : Fin π.size → Fin l.length,
        StrictMono f ∧ IsOrderIsomorphic (fun i ↦ l[(f i).val]) π.perm :=
  Iff.rfl

theorem listAvoidsPattern_def (π : PatternPerm) (l : List ℕ) :
    ListAvoidsPattern π l ↔ ¬ ListContainsPattern π l :=
  Iff.rfl

@[simp, grind =] theorem listAvoidsPattern_iff (π : PatternPerm) (l : List ℕ) :
    ListAvoidsPattern π l ↔ ¬ ListContainsPattern π l :=
  Iff.rfl

/-- Computable decidability of `List.ListContainsPattern`. -/
instance instDecidableListContainsPattern (π : PatternPerm) (l : List ℕ) :
    Decidable (ListContainsPattern π l) :=
  decidable_of_iff
    (∃ f : Fin π.size → Fin l.length,
      (∀ i j : Fin π.size, i < j → f i < f j) ∧
        ∀ i j : Fin π.size, l[(f i).val] < l[(f j).val] ↔ π.perm i < π.perm j)
    Iff.rfl

/-- Computable decidability of `List.ListAvoidsPattern`. -/
instance instDecidableListAvoidsPattern (π : PatternPerm) (l : List ℕ) :
    Decidable (ListAvoidsPattern π l) :=
  inferInstanceAs (Decidable (¬ ListContainsPattern π l))

theorem size_le_length_of_listContainsPattern {π : PatternPerm} {l : List ℕ}
    (h : ListContainsPattern π l) : π.size ≤ l.length := by
  rcases h with ⟨f, hf, _⟩
  simpa using Fintype.card_le_of_injective f hf.injective

theorem not_listContainsPattern_of_length_lt {π : PatternPerm} {l : List ℕ}
    (h : l.length < π.size) : ¬ ListContainsPattern π l :=
  fun hc ↦ not_le_of_gt h (size_le_length_of_listContainsPattern hc)

theorem listAvoidsPattern_of_length_lt {π : PatternPerm} {l : List ℕ}
    (h : l.length < π.size) : ListAvoidsPattern π l :=
  not_listContainsPattern_of_length_lt h

theorem listAvoidsPattern_nil (π : PatternPerm) : ListAvoidsPattern π [] :=
  listAvoidsPattern_of_length_lt π.size_pos

private theorem exists_sublist_embedding {l₁ l₂ : List ℕ} (hsub : l₁ <+ l₂) :
    ∃ g : Fin l₁.length → Fin l₂.length,
      StrictMono g ∧ ∀ i : Fin l₁.length, l₂[(g i).val] = l₁[i.val] := by
  induction hsub with
  | slnil =>
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | cons _ _ ih =>
    rcases ih with ⟨g, hg_mono, hg_get⟩
    exact ⟨fun i ↦ (g i).succ, fun i j hij ↦ Fin.succ_lt_succ_iff.mpr (hg_mono hij), hg_get⟩
  | cons_cons _ _ ih =>
    rcases ih with ⟨g, hg_mono, hg_get⟩
    refine ⟨Fin.cases ⟨0, Nat.zero_lt_succ _⟩ (fun i ↦ (g i).succ), ?_, ?_⟩
    · intro i j hij
      rcases i with ⟨_ | i', hi⟩ <;> rcases j with ⟨_ | j', hj⟩
      · exact absurd hij (lt_irrefl _)
      · exact Nat.zero_lt_succ _
      · exact absurd hij (Nat.not_lt_zero _)
      · exact Fin.succ_lt_succ_iff.mpr (hg_mono (Nat.lt_of_succ_lt_succ hij))
    · intro i
      exact Fin.cases rfl (fun i' ↦ hg_get i') i

/-- Pattern containment is upward closed along sublists. -/
theorem ListContainsPattern.of_sublist {π : PatternPerm} {l₁ l₂ : List ℕ}
    (hsub : l₁ <+ l₂) (h : ListContainsPattern π l₁) : ListContainsPattern π l₂ := by
  rcases h with ⟨f, hf, hiso⟩
  rcases exists_sublist_embedding hsub with ⟨g, hg_mono, hg_get⟩
  refine ⟨g ∘ f, hg_mono.comp hf, ?_⟩
  intro i j
  dsimp only [Function.comp_apply]
  rw [hg_get (f i), hg_get (f j)]
  exact hiso i j

/-- Pattern avoidance is downward closed along sublists. -/
theorem ListAvoidsPattern.of_sublist {π : PatternPerm} {l₁ l₂ : List ℕ}
    (hsub : l₁ <+ l₂) (h : ListAvoidsPattern π l₂) : ListAvoidsPattern π l₁ :=
  fun hc ↦ h (hc.of_sublist hsub)

theorem ListContainsPattern.of_cons {π : PatternPerm} {x : ℕ} {l : List ℕ}
    (h : ListContainsPattern π l) : ListContainsPattern π (x :: l) :=
  h.of_sublist (List.sublist_cons_self x l)

theorem ListAvoidsPattern.tail {π : PatternPerm} {x : ℕ} {l : List ℕ}
    (h : ListAvoidsPattern π (x :: l)) : ListAvoidsPattern π l :=
  h.of_sublist (List.sublist_cons_self x l)

theorem ListContainsPattern.of_append_left {π : PatternPerm} {l₁ l₂ : List ℕ}
    (h : ListContainsPattern π l₁) : ListContainsPattern π (l₁ ++ l₂) :=
  h.of_sublist (List.sublist_append_left l₁ l₂)

theorem ListContainsPattern.of_append_right {π : PatternPerm} {l₁ l₂ : List ℕ}
    (h : ListContainsPattern π l₂) : ListContainsPattern π (l₁ ++ l₂) :=
  h.of_sublist (List.sublist_append_right l₁ l₂)

/-- List pattern containment on the one-line value list of `ω : Equiv.Perm (Fin n)` agrees with
`Equiv.Perm.ContainsPattern`. -/
theorem listContainsPattern_ofFn_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) (π : PatternPerm) :
    ListContainsPattern π (List.ofFn fun i : Fin n ↦ (ω i).val) ↔ ω.ContainsPattern π := by
  rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  let l := List.ofFn fun i : Fin n ↦ (ω i).val
  have hlen : l.length = n := List.length_ofFn
  constructor
  · rintro ⟨f, hf, hiso⟩
    let e : Fin π.size ↪o Fin n :=
      OrderEmbedding.ofStrictMono (fun i ↦ (f i).cast hlen) fun i j hij ↦ hf hij
    refine ⟨e, fun i j ↦ ?_⟩
    dsimp only
    have hi : l[(f i).val] = (ω (e i)).val := List.getElem_ofFn (f i).isLt
    have hj : l[(f j).val] = (ω (e j)).val := List.getElem_ofFn (f j).isLt
    exact Fin.lt_def.trans (by rw [← hi, ← hj]; exact hiso i j)
  · rintro ⟨e, hiso⟩
    refine ⟨fun i ↦ (e i).cast hlen.symm, fun i j hij ↦ e.strictMono hij, fun i j ↦ ?_⟩
    dsimp only
    have hi : l[((e i).cast hlen.symm).val] = (ω (e i)).val := List.getElem_ofFn _
    have hj : l[((e j).cast hlen.symm).val] = (ω (e j)).val := List.getElem_ofFn _
    rw [hi, hj, ← Fin.lt_def]
    exact hiso i j

/-- List pattern avoidance on the one-line value list of `ω : Equiv.Perm (Fin n)` agrees with
`Equiv.Perm.AvoidsPattern`. -/
theorem listAvoidsPattern_ofFn_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) (π : PatternPerm) :
    ListAvoidsPattern π (List.ofFn fun i : Fin n ↦ (ω i).val) ↔ ω.AvoidsPattern π :=
  (listContainsPattern_ofFn_iff ω π).not

/-- Reversing a list reflects pattern containment via `π.reverse`. -/
theorem listContainsPattern_reverse_iff (π : PatternPerm) (l : List ℕ) :
    ListContainsPattern π l.reverse ↔ ListContainsPattern π.reverse l := by
  have hrev_len : l.reverse.length = l.length := List.length_reverse
  have hsz : π.reverse.size = π.size := PatternPerm.size_reverse π
  constructor
  · rintro ⟨f, hf, hiso⟩
    refine ⟨fun i ↦ ((f (i.rev.cast hsz)).cast hrev_len).rev,
      fun i j hij ↦ ?_, fun i j ↦ ?_⟩
    · exact Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hij))
    · dsimp only
      have hi : l[(((f (i.rev.cast hsz)).cast hrev_len).rev).val] =
          l.reverse[(f (i.rev.cast hsz)).val] := by
        rw [List.getElem_reverse]
        congr 1
        simp only [Fin.val_rev, Fin.val_cast]
        omega
      have hj : l[(((f (j.rev.cast hsz)).cast hrev_len).rev).val] =
          l.reverse[(f (j.rev.cast hsz)).val] := by
        rw [List.getElem_reverse]
        congr 1
        simp only [Fin.val_rev, Fin.val_cast]
        omega
      rw [hi, hj, hiso _ _]
      rfl
  · rintro ⟨f, hf, hiso⟩
    refine ⟨fun i ↦ ((f (i.rev.cast hsz.symm)).cast hrev_len.symm).rev,
      fun i j hij ↦ ?_, fun i j ↦ ?_⟩
    · exact Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hij))
    · dsimp only
      have hi : l.reverse[(((f (i.rev.cast hsz.symm)).cast hrev_len.symm).rev).val] =
          l[(f (i.rev.cast hsz.symm)).val] := by
        rw [List.getElem_reverse]
        congr 1
        simp only [Fin.val_rev, Fin.val_cast]
        omega
      have hj : l.reverse[(((f (j.rev.cast hsz.symm)).cast hrev_len.symm).rev).val] =
          l[(f (j.rev.cast hsz.symm)).val] := by
        rw [List.getElem_reverse]
        congr 1
        simp only [Fin.val_rev, Fin.val_cast]
        omega
      rw [hi, hj, hiso _ _]
      change π.perm (i.rev.cast hsz.symm).rev < π.perm (j.rev.cast hsz.symm).rev ↔
        π.perm i < π.perm j
      rw [show (i.rev.cast hsz.symm).rev = i by ext; simp,
        show (j.rev.cast hsz.symm).rev = j by ext; simp]

theorem listAvoidsPattern_reverse_iff (π : PatternPerm) (l : List ℕ) :
    ListAvoidsPattern π l.reverse ↔ ListAvoidsPattern π.reverse l :=
  (listContainsPattern_reverse_iff π l).not

/-- A list contains `21` iff it has an inversion `i < j` with `l[j] < l[i]`. -/
theorem listContainsPattern_perm21_iff (l : List ℕ) :
    ListContainsPattern PatternPerm.perm21 l ↔
      ∃ i j : Fin l.length, i < j ∧ l[j.val] < l[i.val] := by
  let p₀ : Fin PatternPerm.perm21.size := ⟨0, by decide⟩
  let p₁ : Fin PatternPerm.perm21.size := ⟨1, by decide⟩
  constructor
  · rintro ⟨f, hf, hiso⟩
    refine ⟨f p₀, f p₁, hf (by decide : p₀ < p₁), ?_⟩
    exact (hiso p₁ p₀).mpr (by decide)
  · rintro ⟨i, j, hij, hval⟩
    let f : Fin PatternPerm.perm21.size → Fin l.length := ![i, j]
    refine ⟨f, fun a b hab ↦ ?_, fun a b ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all [f]
    · fin_cases a <;> fin_cases b <;> dsimp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
      · exact ⟨fun h ↦ absurd h (lt_asymm hval), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ hval⟩
      · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩

/-- A list avoids `21` iff it is sorted non-decreasingly (`l.Pairwise (· ≤ ·)`). -/
theorem listAvoidsPattern_perm21_iff (l : List ℕ) :
    ListAvoidsPattern PatternPerm.perm21 l ↔ l.Pairwise (· ≤ ·) := by
  rw [listAvoidsPattern_iff, listContainsPattern_perm21_iff, List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    by_contra hnot
    exact h ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, Nat.lt_of_not_ge hnot⟩
  · rintro h ⟨i, j, hij, hlt⟩
    exact Nat.not_lt_of_ge (h i.val j.val i.isLt j.isLt hij) hlt

end ListPattern

section StackSort

/-- Fuel-bounded structural recursion implementing right-greedy `T`-avoiding stack-sorting
transitions so kernel reduction (`rfl` and `decide`) computes directly. -/
@[expose] def stackSortWithFuel (T : Finset PatternPerm) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, stk => stk
  | _ + 1, [], stk => stk
  | fuel + 1, x :: rem', stk =>
      if stk = [] ∨ ∀ π ∈ T, ListAvoidsPattern π (x :: stk) then
        stackSortWithFuel T fuel rem' (x :: stk)
      else
        match stk with
        | [] => stackSortWithFuel T fuel rem' [x]
        | y :: stk' => y :: stackSortWithFuel T fuel (x :: rem') stk'

private theorem stackSortWithFuel_congr {T : Finset PatternPerm} :
    ∀ {f₁ f₂ : ℕ} {rem stk : List ℕ},
      2 * rem.length + stk.length ≤ f₁ →
      2 * rem.length + stk.length ≤ f₂ →
      stackSortWithFuel T f₁ rem stk = stackSortWithFuel T f₂ rem stk
  | 0, f₂, rem, stk, h₁, _ => by
    have hrem : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hstk : stk = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hrem; subst hstk
    cases f₂ <;> rfl
  | f₁ + 1, 0, rem, stk, _, h₂ => by
    have hrem : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hstk : stk = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hrem; subst hstk
    rfl
  | f₁ + 1, f₂ + 1, [], stk, _, _ => rfl
  | f₁ + 1, f₂ + 1, x :: rem', stk, h₁, h₂ => by
    cases stk with
    | nil =>
      simp only [stackSortWithFuel, true_or, ↓reduceIte]
      exact stackSortWithFuel_congr (by simp at h₁ ⊢; omega) (by simp at h₂ ⊢; omega)
    | cons y stk' =>
      simp only [stackSortWithFuel, List.cons_ne_nil, false_or]
      split_ifs
      · exact stackSortWithFuel_congr (by simp at h₁ ⊢; omega) (by simp at h₂ ⊢; omega)
      · exact congrArg (y :: ·)
          (stackSortWithFuel_congr (by simp at h₁ ⊢; omega) (by simp at h₂ ⊢; omega))

/-- Right-greedy `T`-avoiding stack-sorting auxiliary transition on `(rem, stk)`, pushing the next
input item `x` whenever `stk = []` or `x :: stk` avoids every pattern in `T`, and otherwise
popping the top element `y` of `stk` to the output. -/
@[expose] def stackSortWithAux (T : Finset PatternPerm) (rem stk : List ℕ) : List ℕ :=
  stackSortWithFuel T (2 * rem.length + stk.length) rem stk

/-- Right-greedy `T`-avoiding stack-sorting on `List ℕ`, starting with an empty stack. -/
@[expose] def stackSortWith (T : Finset PatternPerm) (l : List ℕ) : List ℕ :=
  stackSortWithAux T l []

theorem stackSortWith_def (T : Finset PatternPerm) (l : List ℕ) :
    stackSortWith T l = stackSortWithAux T l [] := rfl

@[simp] theorem stackSortWithAux_nil (T : Finset PatternPerm) (stk : List ℕ) :
    stackSortWithAux T [] stk = stk := by
  unfold stackSortWithAux
  cases h : 2 * ([] : List ℕ).length + stk.length <;> rfl

@[simp] theorem stackSortWith_nil (T : Finset PatternPerm) : stackSortWith T [] = [] := rfl

theorem stackSortWithAux_cons_of_push (T : Finset PatternPerm) (x : ℕ) (rem stk : List ℕ)
    (h : stk = [] ∨ ∀ π ∈ T, ListAvoidsPattern π (x :: stk)) :
    stackSortWithAux T (x :: rem) stk = stackSortWithAux T rem (x :: stk) := by
  have hlen : 2 * (x :: rem).length + stk.length = (2 * rem.length + stk.length + 1) + 1 := by
    simp; omega
  unfold stackSortWithAux
  rw [hlen]
  simp only [stackSortWithFuel, ite_eq_left_iff.mpr (fun hc ↦ absurd h hc)]
  rfl

theorem stackSortWithAux_cons_of_pop (T : Finset PatternPerm) (x y : ℕ) (rem stk : List ℕ)
    (h : ¬ ∀ π ∈ T, ListAvoidsPattern π (x :: y :: stk)) :
    stackSortWithAux T (x :: rem) (y :: stk) = y :: stackSortWithAux T (x :: rem) stk := by
  have hcond : ¬ ((y :: stk) = [] ∨ ∀ π ∈ T, ListAvoidsPattern π (x :: y :: stk)) := by
    rintro (hnil | hall)
    · cases hnil
    · exact h hall
  have hlen :
      2 * (x :: rem).length + (y :: stk).length = (2 * (x :: rem).length + stk.length) + 1 := by
    simp; omega
  unfold stackSortWithAux
  rw [hlen]
  simp only [stackSortWithFuel, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcond)]

private theorem stackSortWithAux_rec {T : Finset PatternPerm}
    {motive : List ℕ → List ℕ → Prop}
    (nil : ∀ stk, motive [] stk)
    (push : ∀ x rem' stk, (stk = [] ∨ ∀ π ∈ T, ListAvoidsPattern π (x :: stk)) →
      motive rem' (x :: stk) → motive (x :: rem') stk)
    (pop : ∀ x y rem' stk', (¬ ∀ π ∈ T, ListAvoidsPattern π (x :: y :: stk')) →
      motive (x :: rem') stk' → motive (x :: rem') (y :: stk')) :
    ∀ (rem stk : List ℕ), motive rem stk := by
  suffices h : ∀ (fuel : ℕ) (rem stk : List ℕ),
      2 * rem.length + stk.length ≤ fuel → motive rem stk from
    fun rem stk ↦ h (2 * rem.length + stk.length) rem stk le_rfl
  intro fuel
  induction fuel with
  | zero =>
    intro rem stk hf
    have hrem : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hrem
    exact nil stk
  | succ fuel ih =>
    intro rem stk hf
    cases rem with
    | nil => exact nil stk
    | cons x rem' =>
      by_cases hcond : stk = [] ∨ ∀ π ∈ T, ListAvoidsPattern π (x :: stk)
      · refine push x rem' stk hcond (ih rem' (x :: stk) ?_)
        simp at hf ⊢; omega
      · cases stk with
        | nil => exact absurd (Or.inl rfl) hcond
        | cons y stk' =>
          have hnot : ¬ ∀ π ∈ T, ListAvoidsPattern π (x :: y :: stk') := fun hall ↦
            hcond (Or.inr hall)
          refine pop x y rem' stk' hnot (ih (x :: rem') stk' ?_)
          simp at hf ⊢; omega

/-- `stackSortWithAux T rem stk` permutes `stk.reverse ++ rem`. -/
theorem stackSortWithAux_perm (T : Finset PatternPerm) (rem stk : List ℕ) :
    (stackSortWithAux T rem stk).Perm (stk.reverse ++ rem) := by
  induction rem, stk using stackSortWithAux_rec (T := T) with
  | nil stk =>
    simp [List.perm_reverse.symm]
  | push x rem' stk h ih =>
    rw [stackSortWithAux_cons_of_push T x rem' stk h]
    simpa [List.reverse_cons, List.append_assoc] using ih
  | pop x y rem' stk' h ih =>
    rw [stackSortWithAux_cons_of_pop T x y rem' stk' h]
    refine (ih.cons y).trans ?_
    simpa [List.reverse_cons, List.append_assoc] using
      (List.perm_middle (a := y) (l₁ := stk'.reverse) (l₂ := x :: rem')).symm

/-- `stackSortWith T l` permutes `l`. -/
theorem stackSortWith_perm (T : Finset PatternPerm) (l : List ℕ) :
    (stackSortWith T l).Perm l := by
  simpa [stackSortWith] using stackSortWithAux_perm T l []

@[simp, grind =] theorem length_stackSortWithAux (T : Finset PatternPerm) (rem stk : List ℕ) :
    (stackSortWithAux T rem stk).length = stk.length + rem.length := by
  simpa using (stackSortWithAux_perm T rem stk).length_eq

@[simp, grind =] theorem length_stackSortWith (T : Finset PatternPerm) (l : List ℕ) :
    (stackSortWith T l).length = l.length :=
  (stackSortWith_perm T l).length_eq

theorem Nodup.stackSortWithAux {T : Finset PatternPerm} {rem stk : List ℕ}
    (h : (stk.reverse ++ rem).Nodup) : (stackSortWithAux T rem stk).Nodup :=
  (stackSortWithAux_perm T rem stk).nodup_iff.mpr h

theorem Nodup.stackSortWith {T : Finset PatternPerm} {l : List ℕ} (hl : l.Nodup) :
    (stackSortWith T l).Nodup :=
  (stackSortWith_perm T l).nodup_iff.mpr hl

@[simp, grind =] theorem mem_stackSortWithAux {T : Finset PatternPerm} {rem stk : List ℕ} {a : ℕ} :
    a ∈ stackSortWithAux T rem stk ↔ a ∈ stk.reverse ++ rem :=
  (stackSortWithAux_perm T rem stk).mem_iff

@[simp, grind =] theorem mem_stackSortWith {T : Finset PatternPerm} {l : List ℕ} {a : ℕ} :
    a ∈ stackSortWith T l ↔ a ∈ l :=
  (stackSortWith_perm T l).mem_iff

/-- Reachability relation for intermediate `(rem, stk)` configurations of `stackSortWithAux T`. -/
inductive StackSortReachable (T : Finset PatternPerm) :
    List ℕ × List ℕ → List ℕ × List ℕ → Prop
  | refl (rem stk : List ℕ) : StackSortReachable T (rem, stk) (rem, stk)
  | push {x : ℕ} {rem' stk : List ℕ}
      (h : stk = [] ∨ ∀ π ∈ T, ListAvoidsPattern π (x :: stk)) :
      StackSortReachable T (x :: rem', stk) (rem', x :: stk)
  | pop {x y : ℕ} {rem' stk' : List ℕ}
      (h : ¬ ∀ π ∈ T, ListAvoidsPattern π (x :: y :: stk')) :
      StackSortReachable T (x :: rem', y :: stk') (x :: rem', stk')
  | trans {s₁ s₂ s₃ : List ℕ × List ℕ} :
      StackSortReachable T s₁ s₂ → StackSortReachable T s₂ s₃ → StackSortReachable T s₁ s₃

private theorem stackSortWithAux_stack_avoids_pair {T : Finset PatternPerm}
    {s₁ s₂ : List ℕ × List ℕ}
    (hr : StackSortReachable T s₁ s₂)
    (hstk : (∃ x, s₁.2 = [x]) ∨ ∀ π ∈ T, ListAvoidsPattern π s₁.2) :
    (∃ x, s₂.2 = [x]) ∨ ∀ π ∈ T, ListAvoidsPattern π s₂.2 := by
  induction hr with
  | refl _ _ => exact hstk
  | @push x _ _ h =>
    rcases h with rfl | hall
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr hall
  | pop _ =>
    rcases hstk with ⟨x, hx⟩ | hall
    · cases hx
      exact Or.inr fun π _ ↦ listAvoidsPattern_nil π
    · exact Or.inr fun π hπ ↦ (hall π hπ).tail
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hstk)

/-- Every intermediate stack reachable from a `T`-avoiding stack (or singleton stack) either
avoids every `π ∈ T` or is a singleton `[x]`. -/
theorem stackSortWithAux_stack_avoids_or_singleton {T : Finset PatternPerm}
    {rem stk rem' stk' : List ℕ}
    (hr : StackSortReachable T (rem, stk) (rem', stk'))
    (hstk : (∃ x, stk = [x]) ∨ ∀ π ∈ T, ListAvoidsPattern π stk) :
    (∃ x, stk' = [x]) ∨ ∀ π ∈ T, ListAvoidsPattern π stk' :=
  stackSortWithAux_stack_avoids_pair hr hstk

/-- Every intermediate stack reachable from a `T`-avoiding stack avoids every `π ∈ T` whenever
every pattern in `T` has size at least `2`. -/
theorem stackSortWithAux_stack_avoids {T : Finset PatternPerm}
    (hsize : ∀ π ∈ T, 2 ≤ π.size)
    {rem stk rem' stk' : List ℕ}
    (hr : StackSortReachable T (rem, stk) (rem', stk'))
    (hstk : ∀ π ∈ T, ListAvoidsPattern π stk) :
    ∀ π ∈ T, ListAvoidsPattern π stk' := by
  rcases stackSortWithAux_stack_avoids_or_singleton hr (Or.inr hstk) with ⟨x, rfl⟩ | hall
  · intro π hπ
    exact listAvoidsPattern_of_length_lt (by have := hsize π hπ; simp; omega)
  · exact hall

/-- Every intermediate stack of `stackSortWith T l` avoids every `π ∈ T` whenever every pattern
in `T` has size at least `2`. -/
theorem stackSortWith_stack_avoids {T : Finset PatternPerm}
    (hsize : ∀ π ∈ T, 2 ≤ π.size)
    {l rem' stk' : List ℕ}
    (hr : StackSortReachable T (l, []) (rem', stk')) :
    ∀ π ∈ T, ListAvoidsPattern π stk' :=
  stackSortWithAux_stack_avoids hsize hr fun π _ ↦ listAvoidsPattern_nil π

private theorem stackSortWithAux_sublist_pair {T : Finset PatternPerm}
    {s₁ s₂ : List ℕ × List ℕ}
    (hr : StackSortReachable T s₁ s₂) :
    s₂.2.reverse ++ s₂.1 <+ s₁.2.reverse ++ s₁.1 := by
  induction hr with
  | refl _ _ => exact List.Sublist.refl _
  | @push x r s _ =>
    simp [List.reverse_cons, List.append_assoc]
  | @pop x y r s _ =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact (List.Sublist.refl s.reverse).append (List.sublist_cons_self y (x :: r))
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

/-- Throughout `stackSortWithAux T`, `stk'.reverse ++ rem'` remains a sublist of
`stk.reverse ++ rem`. -/
theorem stackSortWithAux_sublist_of_reachable {T : Finset PatternPerm}
    {rem stk rem' stk' : List ℕ}
    (hr : StackSortReachable T (rem, stk) (rem', stk')) :
    stk'.reverse ++ rem' <+ stk.reverse ++ rem :=
  stackSortWithAux_sublist_pair hr

/-- Every reachable configuration `(rem', stk')` of `stackSortWith T l` satisfies
`stk'.reverse ++ rem' <+ l`. -/
theorem stackSortWith_sublist_of_reachable {T : Finset PatternPerm}
    {l rem' stk' : List ℕ}
    (hr : StackSortReachable T (l, []) (rem', stk')) :
    stk'.reverse ++ rem' <+ l := by
  simpa using stackSortWithAux_sublist_of_reachable hr

private theorem idxOf_lt_of_nodup_split {l top mid bot : List ℕ} {a b : ℕ}
    (hl : l.Nodup) (heq : l = top ++ a :: mid ++ b :: bot) :
    l.idxOf a < l.idxOf b := by
  subst heq
  have ha_lt : top.length < (top ++ a :: mid ++ b :: bot).length := by simp
  have hb_lt : top.length + 1 + mid.length < (top ++ a :: mid ++ b :: bot).length := by simp; omega
  have ha_get : (top ++ a :: mid ++ b :: bot)[top.length]'ha_lt = a := by simp
  have hb_get : (top ++ a :: mid ++ b :: bot)[top.length + 1 + mid.length]'hb_lt = b := by
    simp only [List.append_assoc,
      List.getElem_append_right (show top.length ≤ top.length + 1 + mid.length by omega)]
    have hk : top.length + 1 + mid.length - top.length = mid.length + 1 := by omega
    simp [hk, List.getElem_append_right (le_refl mid.length)]
  have hia : (top ++ a :: mid ++ b :: bot).idxOf a = top.length := by
    have := hl.idxOf_getElem top.length ha_lt
    rwa [ha_get] at this
  have hib : (top ++ a :: mid ++ b :: bot).idxOf b = top.length + 1 + mid.length := by
    have := hl.idxOf_getElem (top.length + 1 + mid.length) hb_lt
    rwa [hb_get] at this
  omega

/-- LIFO stack-order lemma: if `a` lies above `b` in `stk` (`stk = top ++ a :: mid ++ b :: bot`)
and `(stk.reverse ++ rem).Nodup`, then `a` precedes `b` in `stackSortWithAux T rem stk`. -/
theorem idxOf_lt_of_above_in_stack (T : Finset PatternPerm) {rem stk top mid bot : List ℕ}
    {a b : ℕ}
    (hnodup : (stk.reverse ++ rem).Nodup)
    (hstk : stk = top ++ a :: mid ++ b :: bot) :
    (stackSortWithAux T rem stk).idxOf a < (stackSortWithAux T rem stk).idxOf b := by
  induction rem, stk using stackSortWithAux_rec (T := T) generalizing top with
  | nil stk =>
    rw [stackSortWithAux_nil]
    have hstk_nodup : stk.Nodup := by
      rw [← List.nodup_reverse]
      exact (List.nodup_append.mp hnodup).1
    exact idxOf_lt_of_nodup_split hstk_nodup hstk
  | push x rem' stk h ih =>
    rw [stackSortWithAux_cons_of_push T x rem' stk h]
    have hnodup' : ((x :: stk).reverse ++ rem').Nodup := by
      simpa [List.reverse_cons, List.append_assoc] using hnodup
    exact ih (top := x :: top) hnodup' (congrArg (x :: ·) hstk)
  | pop x y rem' stk' h ih =>
    rw [stackSortWithAux_cons_of_pop T x y rem' stk' h]
    have hab_ne : a ≠ b := by
      have hstk_nodup : (y :: stk').Nodup := by
        rw [← List.nodup_reverse]
        exact (List.nodup_append.mp hnodup).1
      rw [hstk] at hstk_nodup
      have h1 := List.nodup_append.mp hstk_nodup
      exact h1.2.2 a (List.mem_append_right top List.mem_cons_self) b List.mem_cons_self
    cases top with
    | nil =>
      simp only [List.nil_append] at hstk
      rcases List.cons.inj hstk with ⟨rfl, rfl⟩
      rw [List.idxOf_cons_self,
        List.idxOf_cons_ne (l := stackSortWithAux T (x :: rem') _) hab_ne]
      exact Nat.zero_lt_succ _
    | cons z top' =>
      simp only [List.cons_append] at hstk
      rcases List.cons.inj hstk with ⟨rfl, hstk'⟩
      have hmid := List.nodup_middle.mp
        (by simpa [List.reverse_cons, List.append_assoc] using hnodup :
          (stk'.reverse ++ y :: (x :: rem')).Nodup)
      have ⟨hy_not_mem, hnodup'⟩ := List.nodup_cons.mp hmid
      have hya : y ≠ a := by
        intro heq; subst heq
        apply hy_not_mem
        simp [hstk']
      have hyb : y ≠ b := by
        intro heq; subst heq
        apply hy_not_mem
        simp [hstk']
      rw [List.idxOf_cons_ne (l := stackSortWithAux T (x :: rem') stk') hya,
        List.idxOf_cons_ne (l := stackSortWithAux T (x :: rem') stk') hyb]
      exact Nat.succ_lt_succ (ih (top := top') hnodup' hstk')

/-- Pop-before-push lemma: if `y` is popped before pushing `x` onto `y :: stk'` and
`((y :: stk').reverse ++ (x :: rem)).Nodup`, then `y` precedes every `z ∈ stk' ++ (x :: rem)` in
`stackSortWithAux T (x :: rem) (y :: stk')`. -/
theorem idxOf_lt_of_pop_step (T : Finset PatternPerm) {x y : ℕ} {rem stk' : List ℕ}
    (hnodup : ((y :: stk').reverse ++ (x :: rem)).Nodup)
    (hpop : ¬ ∀ π ∈ T, ListAvoidsPattern π (x :: y :: stk'))
    {z : ℕ} (hz : z ∈ stk' ++ (x :: rem)) :
    (stackSortWithAux T (x :: rem) (y :: stk')).idxOf y <
      (stackSortWithAux T (x :: rem) (y :: stk')).idxOf z := by
  rw [stackSortWithAux_cons_of_pop T x y rem stk' hpop]
  have hmid := List.nodup_middle.mp
    (by simpa [List.reverse_cons, List.append_assoc] using hnodup :
      (stk'.reverse ++ y :: (x :: rem)).Nodup)
  have hy_not_mem : y ∉ stk'.reverse ++ (x :: rem) := (List.nodup_cons.mp hmid).1
  have hyz : y ≠ z := by
    intro heq; subst heq
    apply hy_not_mem
    simp only [List.mem_append, List.mem_reverse] at hz ⊢
    exact hz
  rw [List.idxOf_cons_self, List.idxOf_cons_ne (l := stackSortWithAux T (x :: rem) stk') hyz]
  exact Nat.zero_lt_succ _

/-- Congruence of `stackSortWithAux` when `T₁` and `T₂` agree on all reachable non-empty push
configurations `x :: stk'`. -/
theorem stackSortWithAux_congr {T₁ T₂ : Finset PatternPerm} {rem stk : List ℕ}
    (hagree : ∀ {x : ℕ} {rem' stk' : List ℕ},
      StackSortReachable T₁ (rem, stk) (x :: rem', stk') → stk' ≠ [] →
      ((∀ π ∈ T₁, ListAvoidsPattern π (x :: stk')) ↔
        (∀ π ∈ T₂, ListAvoidsPattern π (x :: stk')))) :
    stackSortWithAux T₁ rem stk = stackSortWithAux T₂ rem stk := by
  induction rem, stk using stackSortWithAux_rec (T := T₁) with
  | nil stk =>
    rw [stackSortWithAux_nil, stackSortWithAux_nil]
  | push x rem' stk h ih =>
    rw [stackSortWithAux_cons_of_push T₁ x rem' stk h]
    have h₂ : stk = [] ∨ ∀ π ∈ T₂, ListAvoidsPattern π (x :: stk) := by
      rcases h with rfl | hall
      · exact Or.inl rfl
      · by_cases hnil : stk = []
        · exact Or.inl hnil
        · exact Or.inr ((hagree (StackSortReachable.refl (x :: rem') stk) hnil).mp hall)
    rw [stackSortWithAux_cons_of_push T₂ x rem' stk h₂]
    refine ih fun {x'} {rem''} {stk''} hr hne ↦ hagree (rem' := rem'') ?_ hne
    exact StackSortReachable.trans (StackSortReachable.push h) hr
  | pop x y rem' stk' h ih =>
    have hnot₂ : ¬ ∀ π ∈ T₂, ListAvoidsPattern π (x :: y :: stk') := fun hall ↦
      h ((hagree (StackSortReachable.refl (x :: rem') (y :: stk')) (List.cons_ne_nil y stk')).mpr
        hall)
    rw [stackSortWithAux_cons_of_pop T₁ x y rem' stk' h,
      stackSortWithAux_cons_of_pop T₂ x y rem' stk' hnot₂]
    congr 1
    refine ih fun {x'} {rem''} {stk''} hr hne ↦ hagree (rem' := rem'') ?_ hne
    exact StackSortReachable.trans (StackSortReachable.pop h) hr

/-- Congruence of `stackSortWith` when `T₁` and `T₂` agree on all reachable non-empty push
configurations `x :: stk'`. -/
theorem stackSortWith_congr {T₁ T₂ : Finset PatternPerm} {l : List ℕ}
    (hagree : ∀ {x : ℕ} {rem' stk' : List ℕ},
      StackSortReachable T₁ (l, []) (x :: rem', stk') → stk' ≠ [] →
      ((∀ π ∈ T₁, ListAvoidsPattern π (x :: stk')) ↔
        (∀ π ∈ T₂, ListAvoidsPattern π (x :: stk')))) :
    stackSortWith T₁ l = stackSortWith T₂ l :=
  stackSortWithAux_congr hagree

/-- When the input list `l` avoids `123`, every reachable push configuration `x :: stk'`
automatically avoids `321`, so inserting `321` into `T` does not change `stackSortWith T l`. -/
theorem stackSortWith_insert_perm321_of_avoids_perm123 (T : Finset PatternPerm) {l : List ℕ}
    (h123 : ListAvoidsPattern PatternPerm.perm123 l) :
    stackSortWith (insert PatternPerm.perm321 T) l = stackSortWith T l := by
  refine (stackSortWith_congr (T₁ := T) (T₂ := insert PatternPerm.perm321 T) ?_).symm
  intro x rem' stk' hr _
  have hsub : stk'.reverse ++ (x :: rem') <+ l := stackSortWith_sublist_of_reachable hr
  have hpref : (x :: stk').reverse <+ stk'.reverse ++ (x :: rem') := by
    simp only [List.reverse_cons]
    exact (List.Sublist.refl stk'.reverse).append ((List.nil_sublist rem').cons_cons x)
  have hrev_avoids : ListAvoidsPattern PatternPerm.perm123 (x :: stk').reverse :=
    h123.of_sublist (hpref.trans hsub)
  have h321 : ListAvoidsPattern PatternPerm.perm321 (x :: stk') := by
    rw [← PatternPerm.reverse_perm123, ← listAvoidsPattern_reverse_iff]
    exact hrev_avoids
  constructor
  · intro hall π hπ
    rcases Finset.mem_insert.mp hπ with rfl | hπ'
    · exact h321
    · exact hall π hπ'
  · intro hall π hπ
    exact hall π (Finset.mem_insert_of_mem hπ)

/-- When `perm321 ∈ T` and the input list `l` avoids `123`, `stackSortWith T l` reduces to
`stackSortWith (T.erase PatternPerm.perm321) l`. -/
theorem stackSortWith_erase_perm321_of_avoids_perm123 {T : Finset PatternPerm}
    (hmem : PatternPerm.perm321 ∈ T) {l : List ℕ}
    (h123 : ListAvoidsPattern PatternPerm.perm123 l) :
    stackSortWith T l = stackSortWith (T.erase PatternPerm.perm321) l := by
  have h := stackSortWith_insert_perm321_of_avoids_perm123 (T.erase PatternPerm.perm321) h123
  rwa [Finset.insert_erase hmem] at h

end StackSort

section WestStackSortList

private theorem avoids_singleton_perm21_iff (l : List ℕ) :
    (∀ π ∈ ({PatternPerm.perm21} : Finset PatternPerm), ListAvoidsPattern π l) ↔
      l.Pairwise (· ≤ ·) := by
  simp only [Finset.mem_singleton, forall_eq, listAvoidsPattern_perm21_iff]

private def splitRun21 : List ℕ → List ℕ → List ℕ × List ℕ
  | [], stk => ([], stk)
  | x :: rem', [] => splitRun21 rem' [x]
  | x :: rem', y :: stk' =>
    if x ≤ y then splitRun21 rem' (x :: y :: stk')
    else
      let res := splitRun21 (x :: rem') stk'
      (y :: res.1, res.2)
termination_by rem stk => 2 * rem.length + stk.length

private theorem stackSortWithAux_perm21_eq_splitRun21 {rem stk : List ℕ}
    (hstk : stk.Pairwise (· ≤ ·)) :
    stackSortWithAux {PatternPerm.perm21} rem stk =
      (splitRun21 rem stk).1 ++ (splitRun21 rem stk).2 := by
  induction rem, stk using stackSortWithAux_rec (T := {PatternPerm.perm21}) with
  | nil stk =>
    rw [stackSortWithAux_nil, splitRun21]
    simp
  | push x rem' stk h ih =>
    rw [stackSortWithAux_cons_of_push {PatternPerm.perm21} x rem' stk h]
    cases stk with
    | nil =>
      rw [splitRun21]
      exact ih (List.pairwise_singleton _ x)
    | cons y stk' =>
      have hpw : (x :: y :: stk').Pairwise (· ≤ ·) := by
        rcases h with hnil | hall
        · cases hnil
        · exact (avoids_singleton_perm21_iff (x :: y :: stk')).mp hall
      have hxy : x ≤ y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
      simp only [splitRun21, hxy, ↓reduceIte]
      exact ih hpw
  | pop x y rem' stk' h ih =>
    rw [stackSortWithAux_cons_of_pop {PatternPerm.perm21} x y rem' stk' h]
    have hstk'_pw : stk'.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hstk).2
    have hnot_le : ¬ x ≤ y := fun hxy ↦ by
      have hcons : (x :: y :: stk').Pairwise (· ≤ ·) :=
        List.pairwise_cons.mpr ⟨fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hxy
          · exact hxy.trans ((List.pairwise_cons.mp hstk).1 z hz'), hstk⟩
      exact h ((avoids_singleton_perm21_iff (x :: y :: stk')).mpr hcons)
    simp only [splitRun21, hnot_le, ↓reduceIte]
    simpa using congrArg (y :: ·) (ih hstk'_pw)

private theorem splitRun21_append (L R stk : List ℕ) :
    splitRun21 (L ++ R) stk =
      ((splitRun21 L stk).1 ++ (splitRun21 R (splitRun21 L stk).2).1,
        (splitRun21 R (splitRun21 L stk).2).2) := by
  match L, stk with
  | [], stk => simp [splitRun21]
  | x :: xs, [] =>
    rw [List.cons_append, splitRun21, splitRun21]
    exact splitRun21_append xs R [x]
  | x :: xs, y :: stk' =>
    rw [List.cons_append, splitRun21, splitRun21]
    split_ifs with hxy
    · exact splitRun21_append xs R (x :: y :: stk')
    · have ih := splitRun21_append (x :: xs) R stk'
      rw [List.cons_append] at ih
      simp [ih]
termination_by 2 * L.length + stk.length

private theorem splitRun21_barrier {L s₀ stack : List ℕ}
    (hL : ∀ x ∈ L, ∀ s ∈ stack, x ≤ s) (hs₀ : ∀ x ∈ s₀, ∀ s ∈ stack, x ≤ s) :
    splitRun21 L (s₀ ++ stack) =
      ((splitRun21 L s₀).1, (splitRun21 L s₀).2 ++ stack) := by
  match L, s₀ with
  | [], s₀ => simp [splitRun21]
  | x :: xs, [] =>
    have hxs : ∀ y ∈ xs, ∀ s ∈ stack, y ≤ s := fun y hy ↦ hL y (List.mem_cons_of_mem x hy)
    have hx : ∀ s ∈ stack, x ≤ s := hL x List.mem_cons_self
    cases stack with
    | nil => simp
    | cons a s =>
      have hxa : x ≤ a := hx a List.mem_cons_self
      simp only [List.nil_append, splitRun21, hxa, ↓reduceIte]
      exact splitRun21_barrier (s₀ := [x]) (stack := a :: s) hxs fun y hy ↦ by
        rcases List.mem_singleton.mp hy with rfl; exact hx
  | x :: xs, a :: s₀' =>
    rw [List.cons_append, splitRun21, splitRun21]
    split_ifs with hxa
    · have hxs : ∀ y ∈ xs, ∀ s ∈ stack, y ≤ s := fun y hy ↦ hL y (List.mem_cons_of_mem x hy)
      have hx : ∀ s ∈ stack, x ≤ s := hL x List.mem_cons_self
      exact splitRun21_barrier hxs fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx
        · exact hs₀ y hy'
    · have hrec := splitRun21_barrier hL (fun y hy ↦ hs₀ y (List.mem_cons_of_mem a hy))
      exact Prod.ext (by simp [hrec]) (by simp [hrec])
termination_by 2 * L.length + s₀.length

private theorem splitRun21_pop_stack_push {m : ℕ} {R sL stack : List ℕ}
    (hsL : ∀ x ∈ sL, x < m) (hstack : ∀ s ∈ stack, m ≤ s) :
    splitRun21 (m :: R) (sL ++ stack) =
      (sL ++ (splitRun21 R (m :: stack)).1, (splitRun21 R (m :: stack)).2) := by
  induction sL with
  | nil =>
    cases stack with
    | nil => simp [splitRun21]
    | cons a s =>
      have hma : m ≤ a := hstack a List.mem_cons_self
      simp [splitRun21, hma]
  | cons a s ih =>
    have ham : ¬ m ≤ a := Nat.not_le_of_gt (hsL a List.mem_cons_self)
    have hs : ∀ x ∈ s, x < m := fun x hx ↦ hsL x (List.mem_cons_of_mem a hx)
    simp only [List.cons_append, splitRun21, ham, ↓reduceIte, ih hs]

private theorem mem_splitRun21_snd {L s₀ : List ℕ} {y : ℕ}
    (hy : y ∈ (splitRun21 L s₀).2) : y ∈ L ∨ y ∈ s₀ := by
  match L, s₀ with
  | [], s₀ => simp only [splitRun21] at hy; exact Or.inr hy
  | x :: xs, [] =>
    rw [splitRun21] at hy
    rcases mem_splitRun21_snd hy with h1 | h2
    · exact Or.inl (List.mem_cons_of_mem x h1)
    · simp only [List.mem_singleton] at h2; subst h2; exact Or.inl List.mem_cons_self
  | x :: xs, a :: s =>
    rw [splitRun21] at hy
    split_ifs at hy
    · rcases mem_splitRun21_snd hy with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem x h1)
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h2'
    · rcases mem_splitRun21_snd hy with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem a h2)
termination_by 2 * L.length + s₀.length

private theorem splitRun21_eq_stackSort_aux :
    ∀ (n : ℕ) (l : List ℕ), l.length ≤ n →
      (splitRun21 l []).1 ++ (splitRun21 l []).2 = l.stackSort
  | 0, l, hlen => by
    have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hl; simp [splitRun21]
  | n + 1, l, hlen => by
    match hsp : l.splitMax with
    | (_, none, _) =>
      have hl : l = [] := (splitMax_eq_none_iff l).mp (by rw [hsp])
      subst hl; simp [splitRun21]
    | (L, some m, R) =>
      have hLlen : L.length ≤ n := Nat.lt_succ_iff.mp ((splitMax_left_length_lt hsp).trans_le hlen)
      have hRlen : R.length ≤ n :=
        Nat.lt_succ_iff.mp ((splitMax_right_length_lt hsp).trans_le hlen)
      have hcat : L ++ m :: R = l := splitMax_append_eq hsp
      have hLlt : ∀ x ∈ L, x < m := fun _ hx ↦ splitMax_left_lt hsp hx
      have hRle : ∀ x ∈ R, x ≤ m := fun _ hx ↦ splitMax_right_le hsp hx
      have hsL_lt : ∀ x ∈ (splitRun21 L []).2, x < m := fun x hx ↦ by
        rcases mem_splitRun21_snd hx with hxL | hx0
        · exact hLlt x hxL
        · cases hx0
      have hpop := splitRun21_pop_stack_push (R := R) (stack := []) hsL_lt
        (fun _ hs ↦ False.elim (List.not_mem_nil hs))
      have hbar := splitRun21_barrier (L := R) (s₀ := []) (stack := [m])
        (fun x hx _ hs ↦ by simp only [List.mem_singleton] at hs; subst hs; exact hRle x hx)
        (fun _ hs ↦ False.elim (List.not_mem_nil hs))
      simp only [List.append_nil, List.nil_append] at hpop hbar
      have ihL := splitRun21_eq_stackSort_aux n L hLlen
      have ihR := splitRun21_eq_stackSort_aux n R hRlen
      rw [← hcat, splitRun21_append, hpop, hbar]
      dsimp only
      rw [stackSort_append_max_append L R m hLlt hRle, ← ihL, ← ihR]
      simp only [List.append_assoc]

/-- At the singleton pattern `21`, `List.stackSortWith {PatternPerm.perm21}` coincides with
West's recursive stack-sorting map `List.stackSort`. -/
theorem stackSortWith_perm21_eq_stackSort (l : List ℕ) :
    stackSortWith {PatternPerm.perm21} l = l.stackSort := by
  rw [stackSortWith_def, stackSortWithAux_perm21_eq_splitRun21 List.Pairwise.nil]
  exact splitRun21_eq_stackSort_aux l.length l le_rfl

private theorem listContainsPattern_perm231_iff (l : List ℕ) :
    ListContainsPattern PatternPerm.perm231 l ↔
      ∃ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < l.length),
        l[k] < l[i] ∧ l[i] < l[j] := by
  let p₀ : Fin PatternPerm.perm231.size := ⟨0, by decide⟩
  let p₁ : Fin PatternPerm.perm231.size := ⟨1, by decide⟩
  let p₂ : Fin PatternPerm.perm231.size := ⟨2, by decide⟩
  constructor
  · rintro ⟨f, hf, hiso⟩
    exact ⟨(f p₀).val, (f p₁).val, (f p₂).val,
      hf (by decide : p₀ < p₁), hf (by decide : p₁ < p₂), (f p₂).isLt,
      (hiso p₂ p₀).mpr (by decide), (hiso p₀ p₁).mpr (by decide)⟩
  · rintro ⟨i, j, k, hij, hjk, hk, hki, hij_val⟩
    let fi : Fin l.length := ⟨i, hij.trans (hjk.trans hk)⟩
    let fj : Fin l.length := ⟨j, hjk.trans hk⟩
    let fk : Fin l.length := ⟨k, hk⟩
    let f : Fin PatternPerm.perm231.size → Fin l.length := ![fi, fj, fk]
    refine ⟨f, fun a b hab ↦ ?_, fun a b ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all [f, fi, fj, fk, hij.trans hjk]
    · fin_cases a <;> fin_cases b <;>
        dsimp only [f, fi, fj, fk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ hij_val⟩
      · exact ⟨fun h ↦ absurd h (lt_asymm hki), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (lt_asymm hij_val), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
      · exact ⟨fun h ↦ absurd h (lt_asymm (hki.trans hij_val)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ hki⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ hki.trans hij_val⟩
      · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩

private theorem pairwise_le_iff_pairwise_lt_of_nodup {s : List ℕ} (hs : s.Nodup) :
    s.Pairwise (· ≤ ·) ↔ s.Pairwise (· < ·) := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have hcons := List.nodup_cons.mp hs
    rw [List.pairwise_cons, List.pairwise_cons, ih hcons.2]
    refine ⟨fun ⟨hle, hpw⟩ ↦ ⟨fun b hb ↦ lt_of_le_of_ne (hle b hb) ?_, hpw⟩,
      fun ⟨hlt, hpw⟩ ↦ ⟨fun b hb ↦ (hlt b hb).le, hpw⟩⟩
    rintro rfl
    exact hcons.1 hb

/-- Knuth's characterization on duplicate-free lists: West's stack-sorting operator
`stackSortWith {perm21} l` produces a non-decreasing list iff `l` avoids `231`. -/
theorem pairwise_stackSortWith_perm21_iff_listAvoidsPattern_perm231 {l : List ℕ} (hl : l.Nodup) :
    (stackSortWith {PatternPerm.perm21} l).Pairwise (· ≤ ·) ↔
      ListAvoidsPattern PatternPerm.perm231 l := by
  rw [stackSortWith_perm21_eq_stackSort,
    pairwise_le_iff_pairwise_lt_of_nodup (List.nodup_stackSort hl),
    List.pairwise_lt_stackSort_iff hl, listAvoidsPattern_iff, listContainsPattern_perm231_iff]
  push Not
  rfl

private theorem eq_of_perm_of_pairwise {s t : List ℕ} (hperm : s.Perm t)
    (hs : s.Pairwise (· ≤ ·)) (ht : t.Pairwise (· ≤ ·)) : s = t := by
  induction s generalizing t with
  | nil => exact hperm.nil_eq
  | cons a s' ih =>
    cases t with
    | nil => exact absurd hperm (by simp)
    | cons b t' =>
      have ha_mem : a ∈ b :: t' := hperm.mem_iff.mp List.mem_cons_self
      have hb_mem : b ∈ a :: s' := hperm.mem_iff.mpr List.mem_cons_self
      have hba : b ≤ a := by
        rcases List.mem_cons.mp ha_mem with rfl | ha'
        · exact le_rfl
        · exact (List.pairwise_cons.mp ht).1 a ha'
      have hab : a ≤ b := by
        rcases List.mem_cons.mp hb_mem with rfl | hb'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hs).1 b hb'
      have heq : a = b := le_antisymm hab hba
      subst heq
      congr 1
      exact ih ((List.perm_cons a).mp hperm)
        (List.pairwise_cons.mp hs).2 (List.pairwise_cons.mp ht).2

private theorem pairwise_range (n : ℕ) : (List.range n).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.getElem_range, List.getElem_range]
  exact Nat.le_of_lt hij

/-- On any permutation `l` of `List.range n`, `stackSortWith {perm21} l = List.range n` iff `l`
avoids `231`. -/
theorem stackSortWith_perm21_eq_range_iff_listAvoidsPattern_perm231 {n : ℕ} {l : List ℕ}
    (hperm : l.Perm (List.range n)) :
    stackSortWith {PatternPerm.perm21} l = List.range n ↔
      ListAvoidsPattern PatternPerm.perm231 l := by
  have hl : l.Nodup := hperm.nodup_iff.mpr List.nodup_range
  rw [← pairwise_stackSortWith_perm21_iff_listAvoidsPattern_perm231 hl]
  refine ⟨fun heq ↦ heq ▸ pairwise_range n, fun hpw ↦ ?_⟩
  exact eq_of_perm_of_pairwise ((stackSortWith_perm _ l).trans hperm) hpw (pairwise_range n)

private theorem stackSort_map_of_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (l : List α) :
    (l.map f).stackSort = l.stackSort.map f := by
  match h : l.splitMax with
  | (_, none, _) =>
    have hl : l = [] := (splitMax_eq_none_iff l).mp (by rw [h])
    subst hl; simp
  | (L, some m, R) =>
    have hLlen : L.length < l.length := splitMax_left_length_lt h
    have hRlen : R.length < l.length := splitMax_right_length_lt h
    have hcat : L ++ m :: R = l := splitMax_append_eq h
    have hLlt : ∀ x ∈ L, x < m := fun _ hx ↦ splitMax_left_lt h hx
    have hRle : ∀ x ∈ R, x ≤ m := fun _ hx ↦ splitMax_right_le h hx
    have hLf : ∀ y ∈ L.map f, y < f m := by
      rintro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact hf (hLlt x hx)
    have hRf : ∀ y ∈ R.map f, y ≤ f m := by
      rintro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact hf.monotone (hRle x hx)
    rw [← hcat, List.map_append, List.map_cons,
      List.stackSort_append_max_append (L.map f) (R.map f) (f m) hLf hRf,
      List.stackSort_append_max_append L R m hLlt hRle,
      stackSort_map_of_strictMono hf L, stackSort_map_of_strictMono hf R]
    simp
termination_by l.length

end WestStackSortList

end List

namespace Equiv.Perm

section StackSorting

/-- Right-greedy `T`-avoiding stack-sorting operator on `Equiv.Perm (Fin n)`, computed via the
one-line value list `[ω(0), ..., ω(n - 1)]`. -/
@[expose] def stackSortWith (T : Finset PatternPerm) {n : ℕ} (ω : Perm (Fin n)) : Perm (Fin n) :=
  let l := List.ofFn fun j : Fin n ↦ (ω j).val
  let s := List.stackSortWith T l
  have hs_len : s.length = n := (List.length_stackSortWith T l).trans List.length_ofFn
  have hi_lt : ∀ i : Fin n, i.val < s.length := fun i ↦ hs_len.symm ▸ i.isLt
  have hl_nodup : l.Nodup := List.nodup_ofFn.mpr (Fin.val_injective.comp ω.injective)
  have hs_nodup : s.Nodup := hl_nodup.stackSortWith
  have hs_lt : ∀ i : Fin n, s[i.val]'(hi_lt i) < n := fun i ↦ by
    have hmem : s[i.val]'(hi_lt i) ∈ l :=
      (List.mem_stackSortWith (T := T)).mp (List.getElem_mem (hi_lt i))
    rcases List.mem_ofFn.mp hmem with ⟨j, hj⟩
    rw [← hj]
    exact (ω j).isLt
  let toF : Fin n → Fin n := fun i ↦ ⟨s[i.val]'(hi_lt i), hs_lt i⟩
  have htoF_inj : Function.Injective toF := fun i j hij ↦ by
    have hval : s[i.val]'(hi_lt i) = s[j.val]'(hi_lt j) := congrArg Fin.val hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hs_nodup).mp hval)
  have hmem_s : ∀ k : Fin n, k.val ∈ s := fun k ↦ by
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective htoF_inj k
    have hval : s[i.val]'(hi_lt i) = k.val := congrArg Fin.val hi
    rw [← hval]
    exact List.getElem_mem (hi_lt i)
  { toFun := toF
    invFun := fun k ↦
      ⟨s.idxOf k.val, by have h := List.idxOf_lt_length_iff.mpr (hmem_s k); omega⟩
    left_inv := fun i ↦ Fin.ext <| hs_nodup.idxOf_getElem i.val (hi_lt i)
    right_inv := fun k ↦ Fin.ext <|
      List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem_s k)) }

@[simp, grind =] theorem val_stackSortWith (T : Finset PatternPerm) {n : ℕ}
    (ω : Perm (Fin n)) (i : Fin n) :
    (stackSortWith T ω i).val =
      (List.stackSortWith T (List.ofFn fun j : Fin n ↦ (ω j).val))[i.val]'(by
        rw [List.length_stackSortWith, List.length_ofFn]; exact i.isLt) :=
  rfl

/-- Right-greedy `σ`-avoiding stack-sorting operator `stackSortWith {σ}` on `Equiv.Perm (Fin n)`. -/
@[expose] def stackSortBy (σ : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) : Perm (Fin n) :=
  stackSortWith {σ} ω

theorem stackSortBy_def (σ : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) :
    stackSortBy σ ω = stackSortWith {σ} ω := rfl

/-- West's classical stack-sorting operator (`21`-avoiding right-greedy stack) on
`Equiv.Perm (Fin n)`. -/
@[expose] def westStackSort {n : ℕ} (ω : Perm (Fin n)) : Perm (Fin n) :=
  stackSortBy PatternPerm.perm21 ω

theorem westStackSort_def {n : ℕ} (ω : Perm (Fin n)) :
    westStackSort ω = stackSortBy PatternPerm.perm21 ω := rfl

/-- West's `{perm21}`-avoiding right-greedy stack-sorting operator coincides with
`Equiv.Perm.stackSort`. -/
theorem westStackSort_eq_stackSort {n : ℕ} (ω : Perm (Fin n)) :
    westStackSort ω = ω.stackSort := by
  ext i
  have hofFn : (List.ofFn fun j : Fin n ↦ (ω j).val) =
      ((List.finRange n).map ω).map Fin.val :=
    List.ext_getElem (by simp) (fun j hj _ ↦ by simp)
  have hlist : List.stackSortWith {PatternPerm.perm21}
      (List.ofFn fun j : Fin n ↦ (ω j).val) =
      ((List.finRange n).map ω.stackSort).map Fin.val := by
    rw [List.stackSortWith_perm21_eq_stackSort, hofFn,
      List.stackSort_map_of_strictMono Fin.val_strictMono, ← map_finRange_stackSort]
  have hget := congrArg (fun l : List ℕ ↦ l[i.val]?) hlist
  change ((stackSortWith {PatternPerm.perm21} ω) i).val = (ω.stackSort i).val
  simpa [val_stackSortWith, List.getElem?_eq_getElem] using hget

/-- Two-stack sorting machine `S_{σ,τ}` composing a `{σ, τ}`-avoiding stack with West's
`21`-avoiding stack. -/
@[expose] def pairMachineSort (σ τ : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) : Perm (Fin n) :=
  westStackSort (stackSortWith {σ, τ} ω)

theorem pairMachineSort_def (σ τ : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) :
    pairMachineSort σ τ ω = westStackSort (stackSortWith {σ, τ} ω) := rfl

/-- The finset of permutations in `Perm (Fin n)` sortable by the two-stack machine
`pairMachineSort σ τ`. -/
@[expose] def pairMachineSortable (n : ℕ) (σ τ : PatternPerm) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun ω ↦ pairMachineSort σ τ ω = 1

@[simp, grind =] theorem mem_pairMachineSortable {n : ℕ} {σ τ : PatternPerm}
    {ω : Perm (Fin n)} :
    ω ∈ pairMachineSortable n σ τ ↔ pairMachineSort σ τ ω = 1 := by
  simp [pairMachineSortable]

/-- **Knuth's Theorem**: a permutation `ω : Equiv.Perm (Fin n)` is sorted to the identity by
West's stack-sorting operator `westStackSort` iff `ω` avoids the pattern `231`. -/
theorem westStackSort_eq_one_iff_avoidsPattern_perm231 {n : ℕ} (ω : Perm (Fin n)) :
    westStackSort ω = 1 ↔ ω.AvoidsPattern PatternPerm.perm231 := by
  rw [westStackSort_eq_stackSort, stackSort_eq_one_iff_avoidsPattern_perm231]

/-- Characterization of permutations sortable by the two-stack machine `pairMachineSort σ τ`:
`ω` is sortable iff `stackSortWith {σ, τ} ω` avoids `231`. -/
theorem mem_pairMachineSortable_iff {n : ℕ} {σ τ : PatternPerm} {ω : Perm (Fin n)} :
    ω ∈ pairMachineSortable n σ τ ↔
      (stackSortWith {σ, τ} ω).AvoidsPattern PatternPerm.perm231 := by
  rw [mem_pairMachineSortable, pairMachineSort_def, westStackSort_eq_one_iff_avoidsPattern_perm231]

end StackSorting

section ConjectureAndWitnesses

/-- **Baril–Cerbai–Khalil–Vajnovszki Conjecture** (Baril, Cerbai, Khalil, and Vajnovszki,
*Information Processing Letters* **171**, 2021, Conjecture 1): for every `n : ℕ`, the two-stack
sorting machines `S_{132, 213}` and `S_{213, 312}` sort the same number of permutations of
length `n`. -/
def BarilCerbaiKhalilVajnovszkiConjecture : Prop :=
  ∀ n : ℕ,
    (pairMachineSortable n PatternPerm.perm132 PatternPerm.perm213).card =
      (pairMachineSortable n PatternPerm.perm213 PatternPerm.perm312).card

theorem barilCerbaiKhalilVajnovszkiConjecture_def :
    BarilCerbaiKhalilVajnovszkiConjecture ↔
      ∀ n : ℕ,
        (pairMachineSortable n PatternPerm.perm132 PatternPerm.perm213).card =
          (pairMachineSortable n PatternPerm.perm213 PatternPerm.perm312).card :=
  Iff.rfl

/-- Concrete verification of the Baril–Cerbai–Khalil–Vajnovszki Wilf-equivalence for `n ≤ 4`,
establishing both pairwise equality and the exact counts `1, 1, 2, 5, 16`. -/
theorem card_pairMachineSortable_perm132_perm213_le_four :
    ((pairMachineSortable 0 PatternPerm.perm132 PatternPerm.perm213).card =
          (pairMachineSortable 0 PatternPerm.perm213 PatternPerm.perm312).card ∧
        (pairMachineSortable 0 PatternPerm.perm132 PatternPerm.perm213).card = 1) ∧
      ((pairMachineSortable 1 PatternPerm.perm132 PatternPerm.perm213).card =
          (pairMachineSortable 1 PatternPerm.perm213 PatternPerm.perm312).card ∧
        (pairMachineSortable 1 PatternPerm.perm132 PatternPerm.perm213).card = 1) ∧
      ((pairMachineSortable 2 PatternPerm.perm132 PatternPerm.perm213).card =
          (pairMachineSortable 2 PatternPerm.perm213 PatternPerm.perm312).card ∧
        (pairMachineSortable 2 PatternPerm.perm132 PatternPerm.perm213).card = 2) ∧
      ((pairMachineSortable 3 PatternPerm.perm132 PatternPerm.perm213).card =
          (pairMachineSortable 3 PatternPerm.perm213 PatternPerm.perm312).card ∧
        (pairMachineSortable 3 PatternPerm.perm132 PatternPerm.perm213).card = 5) ∧
      ((pairMachineSortable 4 PatternPerm.perm132 PatternPerm.perm213).card =
          (pairMachineSortable 4 PatternPerm.perm213 PatternPerm.perm312).card ∧
        (pairMachineSortable 4 PatternPerm.perm132 PatternPerm.perm213).card = 16) := by
  decide

/-- Concrete witness: West's stack-sorting operator sorts `4213` to the identity permutation `1`
(since `4213` avoids `231`). -/
theorem westStackSort_ofList_4213 :
    westStackSort
        (PatternPerm.ofList [4, 2, 1, 3] (by decide) (by decide) (by decide)).perm = 1 := by
  decide

/-- Concrete witness: the two-stack machine `pairMachineSort perm132 perm321` maps `2314` to
`3124`. -/
theorem pairMachineSort_perm132_perm321_ofList_2314 :
    pairMachineSort PatternPerm.perm132 PatternPerm.perm321
        (PatternPerm.sizeEquiv 4 (by decide)
          ⟨PatternPerm.ofList [2, 3, 1, 4] (by decide) (by decide) (by decide), rfl⟩) =
      PatternPerm.sizeEquiv 4 (by decide)
        ⟨PatternPerm.ofList [3, 1, 2, 4] (by decide) (by decide) (by decide), rfl⟩ := by
  decide

/-- Boundary witness: on `Fin 0`, `westStackSort` fixes the unique permutation. -/
theorem westStackSort_zero (ω : Perm (Fin 0)) : westStackSort ω = 1 :=
  Subsingleton.elim _ _

end ConjectureAndWitnesses

end Equiv.Perm
