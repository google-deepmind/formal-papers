module

public import PaperLib.Combinatorics.PermutationPattern.StackSort
public import PaperLib.Combinatorics.PermutationPattern.TopStatistics

/-!
# Consecutive-Pattern-Avoiding Stack-Sorting Maps

Computable formalization of consecutive pattern containment/avoidance and the Defant–Zheng (2021)
consecutive-pattern-avoiding stack-sorting operator $\mathrm{SC}_C$ on linearly ordered lists
(`List.consecutiveStackSort`), finite symmetric groups (`Equiv.Perm.consecutiveStackSort`), and
nonempty pattern permutations (`PatternPerm.consecutiveStackSort`), together with its step-by-step
execution trace, stack consecutive-avoidance invariant, permutation/length/order-isomorphism
invariances, fertility counts (`Equiv.Perm.consecutiveFertility`), exact coincidence with West's
classical stack-sorting operator at `PatternPerm.perm21`, and Kemeklis's (2024) power-of-two
fertility interval conjecture (`PatternPerm.KemeklisFertilityConjecture`).

## Main declarations

- **Consecutive pattern matching and avoidance (`List`)**:
  `List.ContainsConsecutivePattern`, `List.AvoidsConsecutivePattern`,
  `List.HasConsecutiveTop`, `List.HasConsecutiveTopSet`,
  `List.hasConsecutiveTop_perm21_iff`, `List.hasConsecutiveTop_perm12_iff`,
  `List.hasConsecutiveTop_perm123_iff`, `List.hasConsecutiveTop_perm132_iff`,
  `List.hasConsecutiveTop_perm213_iff`, `List.hasConsecutiveTop_perm231_iff`,
  `List.hasConsecutiveTop_perm312_iff`, `List.hasConsecutiveTop_perm321_iff`.
- **Execution trace, stack invariant, and list-level map (`List`)**:
  `List.consecutiveStackSortStep`, `List.consecutiveStackSortAux`,
  `List.avoidsConsecutivePattern_stack_consecutiveStackSortAux`,
  `List.consecutiveStackSort`, `List.perm_consecutiveStackSort`,
  `List.length_consecutiveStackSort`, `List.mem_consecutiveStackSort`,
  `List.nodup_consecutiveStackSort`, `List.consecutiveStackSort_map_of_strictMono`, and
  `List.consecutiveStackSort_perm21_eq_stackSort`.
- **Permutation-level and pattern-level maps (`Equiv.Perm`, `PatternPerm`)**:
  `Equiv.Perm.consecutiveStackSort`, `Equiv.Perm.toWord_consecutiveStackSort`,
  `Equiv.Perm.consecutiveStackSort_perm21_eq_stackSort`, `Equiv.Perm.consecutiveFertility`,
  `PatternPerm.consecutiveStackSort`, `PatternPerm.consecutiveStackSort_perm21_eq_stackSort`,
  `PatternPerm.KemeklisFertilityConjecture`, `PatternPerm.kemeklisFertilityConjecture_def`, and
  `PatternPerm.exists_consecutiveFertility_of_kemeklisFertilityConjecture`.
- **Concrete witnesses**:
  `List.consecutiveStackSort_perm213_52413_witness`,
  `Equiv.Perm.consecutiveStackSort_fin0_witness`,
  `Equiv.Perm.consecutiveFertility_fin3_witness`, and
  `PatternPerm.consecutiveStackSort_witness`.

## References

* Jurgis Kemeklis, *Fertility Numbers of Consecutive $S_3$ Pattern-Avoiding Stack-Sorting maps*,
  arXiv:2408.05378 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Top-of-stack consecutive pattern matching -/

namespace List

section ConsecutiveTop

variable {α : Type*} [LinearOrder α]

/-- A list `l` contains a pattern permutation `σ` consecutively if some contiguous block of length
`σ.size` in `l` is order-isomorphic to `σ.perm`. -/
def ContainsConsecutivePattern (l : List α) (σ : PatternPerm) : Prop :=
  ∃ (pos : ℕ) (_hpos : pos + σ.size ≤ l.length),
    IsOrderIsomorphic
      (fun i : Fin σ.size ↦ l[pos + i.val]'(by have := i.isLt; omega))
      σ.perm

theorem containsConsecutivePattern_def (l : List α) (σ : PatternPerm) :
    l.ContainsConsecutivePattern σ ↔
      ∃ (pos : ℕ) (_hpos : pos + σ.size ≤ l.length),
        IsOrderIsomorphic
          (fun i : Fin σ.size ↦ l[pos + i.val]'(by have := i.isLt; omega))
          σ.perm :=
  Iff.rfl

/-- A list `l` avoids a pattern permutation `σ` consecutively if no contiguous block of length
`σ.size` in `l` is order-isomorphic to `σ.perm`. -/
def AvoidsConsecutivePattern (l : List α) (σ : PatternPerm) : Prop :=
  ¬ l.ContainsConsecutivePattern σ

@[simp, grind =] theorem avoidsConsecutivePattern_iff (l : List α) (σ : PatternPerm) :
    l.AvoidsConsecutivePattern σ ↔ ¬ l.ContainsConsecutivePattern σ :=
  Iff.rfl

@[simp] theorem not_containsConsecutivePattern_nil (σ : PatternPerm) :
    ¬ ([] : List α).ContainsConsecutivePattern σ := by
  rintro ⟨pos, hpos, _⟩
  have := σ.size_pos
  simp at hpos
  omega

theorem avoidsConsecutivePattern_nil (σ : PatternPerm) :
    ([] : List α).AvoidsConsecutivePattern σ :=
  not_containsConsecutivePattern_nil σ

theorem avoidsConsecutivePattern_of_length_lt {l : List α} {σ : PatternPerm}
    (h : l.length < σ.size) : l.AvoidsConsecutivePattern σ := by
  rintro ⟨pos, hpos, _⟩
  omega

/-- Placing `x` on top of `stack` forms a consecutive top occurrence of `σ` when `2 ≤ σ.size`,
`σ.size - 1 ≤ stack.length`, and the top `σ.size` elements of `x :: stack` (read from top to
bottom) are order-isomorphic to `σ.perm`. -/
def HasConsecutiveTop (σ : PatternPerm) (x : α) (stack : List α) : Prop :=
  ∃ (_h2 : 2 ≤ σ.size) (_hlen : σ.size - 1 ≤ stack.length),
    IsOrderIsomorphic
      (fun i : Fin σ.size ↦ (x :: stack)[i.val]'(by have := i.isLt; simp; omega))
      σ.perm

theorem hasConsecutiveTop_def (σ : PatternPerm) (x : α) (stack : List α) :
    HasConsecutiveTop σ x stack ↔
      ∃ (_h2 : 2 ≤ σ.size) (_hlen : σ.size - 1 ≤ stack.length),
        IsOrderIsomorphic
          (fun i : Fin σ.size ↦ (x :: stack)[i.val]'(by have := i.isLt; simp; omega))
          σ.perm :=
  Iff.rfl

/-- Computable decidability of `List.HasConsecutiveTop`. -/
instance instDecidableHasConsecutiveTop (σ : PatternPerm) (x : α) (stack : List α) :
    Decidable (HasConsecutiveTop σ x stack) :=
  if h2 : 2 ≤ σ.size then
    if hlen : σ.size - 1 ≤ stack.length then
      decidable_of_iff
        (∀ i j : Fin σ.size,
          (x :: stack)[i.val]'(by have := i.isLt; simp; omega) <
              (x :: stack)[j.val]'(by have := j.isLt; simp; omega) ↔
            σ.perm i < σ.perm j)
        ⟨fun h ↦ ⟨h2, hlen, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    else isFalse fun ⟨_, h, _⟩ ↦ hlen h
  else isFalse fun ⟨h, _⟩ ↦ h2 h

@[simp] theorem hasConsecutiveTop_nil (σ : PatternPerm) (x : α) :
    ¬ HasConsecutiveTop σ x [] := by
  rintro ⟨h2, hlen, _⟩
  simp at hlen
  omega

theorem hasConsecutiveTop_of_length_lt {σ : PatternPerm} {x : α} {stack : List α}
    (h : stack.length < σ.size - 1) : ¬ HasConsecutiveTop σ x stack :=
  fun ⟨_, hlen, _⟩ ↦ Nat.not_le_of_gt h hlen

theorem length_pos_of_hasConsecutiveTop {σ : PatternPerm} {x : α} {stack : List α}
    (h : HasConsecutiveTop σ x stack) : 0 < stack.length := by
  rcases h with ⟨h2, hlen, _⟩
  omega

/-- Tail monotonicity of `AvoidsConsecutivePattern`. -/
theorem AvoidsConsecutivePattern.tail {a : α} {s : List α} {σ : PatternPerm}
    (h : (a :: s).AvoidsConsecutivePattern σ) : s.AvoidsConsecutivePattern σ := by
  rintro ⟨pos, hpos, hiso⟩
  refine h ⟨pos + 1, by simp; omega, ?_⟩
  have hfn :
      (fun i : Fin σ.size ↦ (a :: s)[(pos + 1) + i.val]'(by have := i.isLt; simp; omega)) =
        (fun i : Fin σ.size ↦ s[pos + i.val]'(by have := i.isLt; omega)) := by
    ext i
    simp [Nat.add_right_comm]
  rwa [hfn]

/-- Pushing `x` onto `stack` preserves `AvoidsConsecutivePattern σ` whenever `2 ≤ σ.size` and
`¬ HasConsecutiveTop σ x stack`. -/
theorem avoidsConsecutivePattern_cons_of_not_hasConsecutiveTop {x : α} {stack : List α}
    {σ : PatternPerm} (h2 : 2 ≤ σ.size) (hstack : stack.AvoidsConsecutivePattern σ)
    (htop : ¬ HasConsecutiveTop σ x stack) :
    (x :: stack).AvoidsConsecutivePattern σ := by
  rintro ⟨pos, hpos, hiso⟩
  cases pos with
  | zero =>
    apply htop
    refine ⟨h2, by simp at hpos; omega, ?_⟩
    simpa only [Nat.zero_add] using hiso
  | succ p =>
    apply hstack
    refine ⟨p, by simp at hpos; omega, ?_⟩
    simpa only [Nat.succ_add, List.getElem_cons_succ] using hiso

/-- Placing `x` on top of `stack` triggers a consecutive-pattern pop for the pattern set `pats`
when some `σ ∈ pats` matches the top of `x :: stack`. -/
def HasConsecutiveTopSet (pats : Finset PatternPerm) (x : α) (stack : List α) : Prop :=
  ∃ σ ∈ pats, HasConsecutiveTop σ x stack

theorem hasConsecutiveTopSet_def (pats : Finset PatternPerm) (x : α) (stack : List α) :
    HasConsecutiveTopSet pats x stack ↔ ∃ σ ∈ pats, HasConsecutiveTop σ x stack :=
  Iff.rfl

/-- Computable decidability of `List.HasConsecutiveTopSet`. -/
instance instDecidableHasConsecutiveTopSet (pats : Finset PatternPerm) (x : α)
    (stack : List α) : Decidable (HasConsecutiveTopSet pats x stack) :=
  Finset.decidableExistsAndFinset

@[simp] theorem hasConsecutiveTopSet_empty (x : α) (stack : List α) :
    ¬ HasConsecutiveTopSet (∅ : Finset PatternPerm) x stack := by
  rintro ⟨_, h, _⟩
  simp at h

@[simp] theorem hasConsecutiveTopSet_nil (pats : Finset PatternPerm) (x : α) :
    ¬ HasConsecutiveTopSet pats x [] := by
  rintro ⟨_, _, h⟩
  exact hasConsecutiveTop_nil _ _ h

@[simp] theorem hasConsecutiveTopSet_singleton_iff (σ : PatternPerm) (x : α) (stack : List α) :
    HasConsecutiveTopSet {σ} x stack ↔ HasConsecutiveTop σ x stack := by
  simp [hasConsecutiveTopSet_def]

theorem length_pos_of_hasConsecutiveTopSet {pats : Finset PatternPerm} {x : α} {stack : List α}
    (h : HasConsecutiveTopSet pats x stack) : 0 < stack.length := by
  rcases h with ⟨_, _, hσ⟩
  exact length_pos_of_hasConsecutiveTop hσ

omit [LinearOrder α] in
private lemma getElem_cons_map {β : Type*} (f : α → β) (x : α) (stack : List α) (n : ℕ)
    (hn : n < (x :: stack).length) :
    (f x :: stack.map f)[n]'(by simpa using hn) = f ((x :: stack)[n]'hn) := by
  cases n <;> simp

/-- Strictly monotone maps preserve `HasConsecutiveTop`. -/
theorem hasConsecutiveTop_map_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (σ : PatternPerm) (x : α) (stack : List α) :
    HasConsecutiveTop σ (f x) (stack.map f) ↔ HasConsecutiveTop σ x stack := by
  simp only [hasConsecutiveTop_def, List.length_map, isOrderIsomorphic_def]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · have hij := h i j
    rwa [getElem_cons_map f x stack i.val _, getElem_cons_map f x stack j.val _, hf.lt_iff_lt]
      at hij
  · rw [getElem_cons_map f x stack i.val _, getElem_cons_map f x stack j.val _, hf.lt_iff_lt]
    exact h i j

/-- Strictly monotone maps preserve `HasConsecutiveTopSet`. -/
theorem hasConsecutiveTopSet_map_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (pats : Finset PatternPerm) (x : α) (stack : List α) :
    HasConsecutiveTopSet pats (f x) (stack.map f) ↔ HasConsecutiveTopSet pats x stack := by
  simp only [hasConsecutiveTopSet_def, hasConsecutiveTop_map_of_strictMono hf]

private lemma isOrderIsomorphic_perm_iff_strictMono {k : ℕ} (f : Fin k → α)
    (p : Equiv.Perm (Fin k)) :
    IsOrderIsomorphic f p ↔ StrictMono (fun i : Fin k ↦ f (p.symm i)) := by
  rw [isOrderIsomorphic_def]
  refine ⟨fun h x y hxy ↦ (h (p.symm x) (p.symm y)).mpr ?_, fun hsm i j ↦ ?_⟩
  · simpa only [Equiv.apply_symm_apply] using hxy
  · simpa only [Equiv.symm_apply_apply] using hsm.lt_iff_lt (a := p i) (b := p j)

private lemma hasConsecutiveTop_size2_iff {σ : PatternPerm} (hsz : σ.size = 2)
    (i₀ i₁ : Fin 2) (h0 : (σ.perm (i₀.cast hsz.symm)).val = 0)
    (h1 : (σ.perm (i₁.cast hsz.symm)).val = 1) (x a : α) (s : List α) :
    HasConsecutiveTop σ x (a :: s) ↔
      (x :: a :: s)[i₀.val]'(by have := i₀.isLt; simp; omega) <
        (x :: a :: s)[i₁.val]'(by have := i₁.isLt; simp; omega) := by
  cases σ with
  | mk m hm p =>
    dsimp only at hsz h0 h1; subst hsz
    have hp0 : p.symm 0 = i₀ := (Equiv.symm_apply_eq p).mpr (Fin.ext h0).symm
    have hp1 : p.symm 1 = i₁ := (Equiv.symm_apply_eq p).mpr (Fin.ext h1).symm
    rw [hasConsecutiveTop_def]
    have h2 : 2 ≤ 2 := le_rfl
    have hlen : 2 - 1 ≤ (a :: s).length := by simp
    refine ⟨fun ⟨_, _, hiso⟩ ↦ ?_, fun hlt ↦ ⟨h2, hlen, ?_⟩⟩
    · have hsm := (isOrderIsomorphic_perm_iff_strictMono _ p).mp hiso
      have h01 := hsm (by decide : (0 : Fin 2) < 1)
      simpa only [hp0, hp1] using h01
    · rw [isOrderIsomorphic_perm_iff_strictMono, Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      change (x :: a :: s)[(p.symm 0).val] < (x :: a :: s)[(p.symm 1).val]
      simpa only [hp0, hp1] using hlt

private lemma hasConsecutiveTop_size3_iff {σ : PatternPerm} (hsz : σ.size = 3)
    (i₀ i₁ i₂ : Fin 3) (h0 : (σ.perm (i₀.cast hsz.symm)).val = 0)
    (h1 : (σ.perm (i₁.cast hsz.symm)).val = 1)
    (h2 : (σ.perm (i₂.cast hsz.symm)).val = 2) (x a b : α) (s : List α) :
    HasConsecutiveTop σ x (a :: b :: s) ↔
      (x :: a :: b :: s)[i₀.val]'(by have := i₀.isLt; simp; omega) <
          (x :: a :: b :: s)[i₁.val]'(by have := i₁.isLt; simp; omega) ∧
        (x :: a :: b :: s)[i₁.val]'(by have := i₁.isLt; simp; omega) <
          (x :: a :: b :: s)[i₂.val]'(by have := i₂.isLt; simp; omega) := by
  cases σ with
  | mk m hm p =>
    dsimp only at hsz h0 h1 h2; subst hsz
    have hp0 : p.symm 0 = i₀ := (Equiv.symm_apply_eq p).mpr (Fin.ext h0).symm
    have hp1 : p.symm 1 = i₁ := (Equiv.symm_apply_eq p).mpr (Fin.ext h1).symm
    have hp2 : p.symm 2 = i₂ := (Equiv.symm_apply_eq p).mpr (Fin.ext h2).symm
    rw [hasConsecutiveTop_def]
    have hge : 2 ≤ 3 := by decide
    have hlen : 3 - 1 ≤ (a :: b :: s).length := by simp
    refine ⟨fun ⟨_, _, hiso⟩ ↦ ?_, fun ⟨hlt1, hlt2⟩ ↦ ⟨hge, hlen, ?_⟩⟩
    · have hsm := (isOrderIsomorphic_perm_iff_strictMono _ p).mp hiso
      exact ⟨by simpa only [hp0, hp1] using hsm (by decide : (0 : Fin 3) < 1),
        by simpa only [hp1, hp2] using hsm (by decide : (1 : Fin 3) < 2)⟩
    · rw [isOrderIsomorphic_perm_iff_strictMono, Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      · change (x :: a :: b :: s)[(p.symm 0).val] < (x :: a :: b :: s)[(p.symm 1).val]
        simpa only [hp0, hp1] using hlt1
      · change (x :: a :: b :: s)[(p.symm 1).val] < (x :: a :: b :: s)[(p.symm 2).val]
        simpa only [hp1, hp2] using hlt2

@[simp] theorem hasConsecutiveTop_perm21_iff (x a : α) (s : List α) :
    HasConsecutiveTop PatternPerm.perm21 x (a :: s) ↔ a < x :=
  hasConsecutiveTop_size2_iff rfl 1 0 rfl rfl x a s

@[simp] theorem hasConsecutiveTop_perm12_iff (x a : α) (s : List α) :
    HasConsecutiveTop PatternPerm.perm12 x (a :: s) ↔ x < a :=
  hasConsecutiveTop_size2_iff rfl 0 1 rfl rfl x a s

@[simp] theorem hasConsecutiveTop_perm123_iff (x a b : α) (s : List α) :
    HasConsecutiveTop PatternPerm.perm123 x (a :: b :: s) ↔ x < a ∧ a < b :=
  hasConsecutiveTop_size3_iff rfl 0 1 2 rfl rfl rfl x a b s

@[simp] theorem hasConsecutiveTop_perm132_iff (x a b : α) (s : List α) :
    HasConsecutiveTop PatternPerm.perm132 x (a :: b :: s) ↔ x < b ∧ b < a :=
  hasConsecutiveTop_size3_iff rfl 0 2 1 rfl rfl rfl x a b s

@[simp] theorem hasConsecutiveTop_perm213_iff (x a b : α) (s : List α) :
    HasConsecutiveTop PatternPerm.perm213 x (a :: b :: s) ↔ a < x ∧ x < b :=
  hasConsecutiveTop_size3_iff rfl 1 0 2 rfl rfl rfl x a b s

@[simp] theorem hasConsecutiveTop_perm231_iff (x a b : α) (s : List α) :
    HasConsecutiveTop PatternPerm.perm231 x (a :: b :: s) ↔ b < x ∧ x < a :=
  hasConsecutiveTop_size3_iff rfl 2 0 1 rfl rfl rfl x a b s

@[simp] theorem hasConsecutiveTop_perm312_iff (x a b : α) (s : List α) :
    HasConsecutiveTop PatternPerm.perm312 x (a :: b :: s) ↔ a < b ∧ b < x :=
  hasConsecutiveTop_size3_iff rfl 1 2 0 rfl rfl rfl x a b s

@[simp] theorem hasConsecutiveTop_perm321_iff (x a b : α) (s : List α) :
    HasConsecutiveTop PatternPerm.perm321 x (a :: b :: s) ↔ b < a ∧ a < x :=
  hasConsecutiveTop_size3_iff rfl 2 1 0 rfl rfl rfl x a b s

end ConsecutiveTop

/-! ### 2. Step-by-step execution trace and list-level map -/

section ListConsecutiveStackSort

variable {α : Type*} [LinearOrder α]

/-- One step of the Defant–Zheng consecutive-pattern-avoiding stack-sorting machine on a state
`(inp, stack, outRev)` (with `stack` read top-to-bottom and `outRev` storing output in reverse):
- if `inp` is nonempty and placing `inp.head` onto `stack` matches some `σ ∈ pats`, pop `stack`
  onto `outRev`;
- otherwise, if `inp` is nonempty, push `inp.head` onto `stack`;
- if `inp = []`, flush `stack` onto `outRev`. -/
def consecutiveStackSortStep (pats : Finset PatternPerm) :
    List α × List α × List α → List α × List α × List α
  | ([], [], outRev) => ([], [], outRev)
  | ([], a :: s, outRev) => ([], s, a :: outRev)
  | (x :: xs, [], outRev) => (xs, [x], outRev)
  | (x :: xs, a :: s, outRev) =>
    if HasConsecutiveTopSet pats x (a :: s) then (x :: xs, s, a :: outRev)
    else (xs, x :: a :: s, outRev)

@[simp] theorem consecutiveStackSortStep_nil_nil (pats : Finset PatternPerm) (outRev : List α) :
    consecutiveStackSortStep pats ([], [], outRev) = ([], [], outRev) := rfl

@[simp] theorem consecutiveStackSortStep_nil_cons (pats : Finset PatternPerm) (a : α)
    (s outRev : List α) :
    consecutiveStackSortStep pats ([], a :: s, outRev) = ([], s, a :: outRev) := rfl

@[simp] theorem consecutiveStackSortStep_cons_nil (pats : Finset PatternPerm) (x : α)
    (xs outRev : List α) :
    consecutiveStackSortStep pats (x :: xs, [], outRev) = (xs, [x], outRev) := rfl

theorem consecutiveStackSortStep_cons_cons_pos (pats : Finset PatternPerm) {x a : α}
    {xs s outRev : List α} (h : HasConsecutiveTopSet pats x (a :: s)) :
    consecutiveStackSortStep pats (x :: xs, a :: s, outRev) = (x :: xs, s, a :: outRev) := by
  simp only [consecutiveStackSortStep, h, ↓reduceIte]

theorem consecutiveStackSortStep_cons_cons_neg (pats : Finset PatternPerm) {x a : α}
    {xs s outRev : List α} (h : ¬ HasConsecutiveTopSet pats x (a :: s)) :
    consecutiveStackSortStep pats (x :: xs, a :: s, outRev) = (xs, x :: a :: s, outRev) := by
  simp only [consecutiveStackSortStep, h, ↓reduceIte]

/-- On a state `(inp, stack, outRev)` with `inp ≠ [] ∨ stack ≠ []`, `consecutiveStackSortStep`
strictly decreases `2 * inp.length + stack.length` by `1`. -/
theorem potential_consecutiveStackSortStep {pats : Finset PatternPerm}
    {inp stack outRev : List α} (hne : inp ≠ [] ∨ stack ≠ []) :
    let st' := consecutiveStackSortStep pats (inp, stack, outRev)
    2 * st'.1.length + st'.2.1.length + 1 = 2 * inp.length + stack.length := by
  cases inp with
  | nil =>
    cases stack with
    | nil => rcases hne with h | h <;> exact absurd rfl h
    | cons a s => simp [consecutiveStackSortStep]
  | cons x xs =>
    cases stack with
    | nil => simp [consecutiveStackSortStep]; omega
    | cons a s =>
      dsimp only [consecutiveStackSortStep]
      split_ifs <;> simp <;> omega

/-- Each step preserves the multiset / list permutation of
`outRev.reverse ++ stack.reverse ++ inp`. -/
theorem perm_consecutiveStackSortStep (pats : Finset PatternPerm)
    (st : List α × List α × List α) :
    let st' := consecutiveStackSortStep pats st
    (st'.2.2.reverse ++ st'.2.1.reverse ++ st'.1).Perm
      (st.2.2.reverse ++ st.2.1.reverse ++ st.1) := by
  rcases st with ⟨inp, stack, outRev⟩
  cases inp with
  | nil =>
    cases stack with
    | nil => exact List.Perm.refl _
    | cons a s =>
      simp only [consecutiveStackSortStep, List.reverse_cons, List.append_nil, List.append_assoc,
        List.cons_append, List.nil_append]
      exact List.Perm.append_left _ (List.perm_append_singleton a s.reverse).symm
  | cons x xs =>
    cases stack with
    | nil =>
      simp only [consecutiveStackSortStep, List.reverse_cons, List.reverse_nil, List.append_assoc,
        List.cons_append, List.nil_append]
      exact List.Perm.refl _
    | cons a s =>
      dsimp only [consecutiveStackSortStep]
      split_ifs
      · simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
        exact List.Perm.append_left _ List.perm_middle.symm
      · simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
        exact List.Perm.refl _

/-- Fuel-bounded iteration of `consecutiveStackSortStep` so small inputs reduce directly by
`decide`. -/
def consecutiveStackSortAux (pats : Finset PatternPerm) :
    ℕ → List α × List α × List α → List α × List α × List α
  | 0, st => st
  | k + 1, st => consecutiveStackSortAux pats k (consecutiveStackSortStep pats st)

@[simp] theorem consecutiveStackSortAux_zero (pats : Finset PatternPerm)
    (st : List α × List α × List α) : consecutiveStackSortAux pats 0 st = st := rfl

theorem consecutiveStackSortAux_succ (pats : Finset PatternPerm) (k : ℕ)
    (st : List α × List α × List α) :
    consecutiveStackSortAux pats (k + 1) st =
      consecutiveStackSortAux pats k (consecutiveStackSortStep pats st) := rfl

theorem consecutiveStackSortAux_add (pats : Finset PatternPerm) (a b : ℕ)
    (st : List α × List α × List α) :
    consecutiveStackSortAux pats (a + b) st =
      consecutiveStackSortAux pats b (consecutiveStackSortAux pats a st) := by
  induction a generalizing st with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, consecutiveStackSortAux_succ, consecutiveStackSortAux_succ, ih]

@[simp] theorem consecutiveStackSortAux_nil_nil (pats : Finset PatternPerm) (k : ℕ)
    (outRev : List α) :
    consecutiveStackSortAux pats k ([], [], outRev) = ([], [], outRev) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [consecutiveStackSortAux_succ, consecutiveStackSortStep_nil_nil] using ih

theorem consecutiveStackSortAux_eq_of_ge {pats : Finset PatternPerm} :
    ∀ {k₁ k₂ : ℕ} {st : List α × List α × List α},
      2 * st.1.length + st.2.1.length ≤ k₁ →
      2 * st.1.length + st.2.1.length ≤ k₂ →
      consecutiveStackSortAux pats k₁ st = consecutiveStackSortAux pats k₂ st
  | k₁, k₂, ([], [], outRev), _, _ => by simp
  | 0, _, (x :: xs, stack, outRev), h1, _ => by simp at h1
  | _, 0, (x :: xs, stack, outRev), _, h2 => by simp at h2
  | 0, _, ([], a :: s, outRev), h1, _ => by simp at h1
  | _, 0, ([], a :: s, outRev), _, h2 => by simp at h2
  | k₁ + 1, k₂ + 1, (x :: xs, stack, outRev), h1, h2 => by
    have hpot := potential_consecutiveStackSortStep (pats := pats)
      (inp := x :: xs) (stack := stack) (outRev := outRev) (Or.inl (List.cons_ne_nil x xs))
    dsimp only at hpot h1 h2
    rw [consecutiveStackSortAux_succ, consecutiveStackSortAux_succ]
    exact consecutiveStackSortAux_eq_of_ge (by omega) (by omega)
  | k₁ + 1, k₂ + 1, ([], a :: s, outRev), h1, h2 => by
    simp only [List.length_nil, List.length_cons, Nat.mul_zero, Nat.zero_add] at h1 h2
    rw [consecutiveStackSortAux_succ, consecutiveStackSortStep_nil_cons,
      consecutiveStackSortAux_succ, consecutiveStackSortStep_nil_cons]
    exact consecutiveStackSortAux_eq_of_ge (by simp; omega) (by simp; omega)

theorem perm_consecutiveStackSortAux (pats : Finset PatternPerm) (k : ℕ)
    (st : List α × List α × List α) :
    let st' := consecutiveStackSortAux pats k st
    (st'.2.2.reverse ++ st'.2.1.reverse ++ st'.1).Perm
      (st.2.2.reverse ++ st.2.1.reverse ++ st.1) := by
  induction k generalizing st with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    rw [consecutiveStackSortAux_succ]
    exact (ih _).trans (perm_consecutiveStackSortStep pats st)

/-- Defant–Zheng stack consecutive-avoidance invariant: for every `σ ∈ pats` with `2 ≤ σ.size`,
if `st.2.1` avoids `σ` consecutively, then so does `(consecutiveStackSortAux pats k st).2.1`. -/
theorem avoidsConsecutivePattern_stack_consecutiveStackSortAux {pats : Finset PatternPerm}
    {σ : PatternPerm} (hσ : σ ∈ pats) (h2 : 2 ≤ σ.size) (k : ℕ)
    {st : List α × List α × List α} (hstack : st.2.1.AvoidsConsecutivePattern σ) :
    (consecutiveStackSortAux pats k st).2.1.AvoidsConsecutivePattern σ := by
  induction k generalizing st with
  | zero => exact hstack
  | succ k ih =>
    rw [consecutiveStackSortAux_succ]
    apply ih
    rcases st with ⟨inp, stack, outRev⟩
    cases inp with
    | nil =>
      cases stack with
      | nil => exact hstack
      | cons a s => exact hstack.tail
    | cons x xs =>
      cases stack with
      | nil =>
        exact avoidsConsecutivePattern_of_length_lt (by simp; omega)
      | cons a s =>
        dsimp only [consecutiveStackSortStep]
        split_ifs with htop
        · exact hstack.tail
        · exact avoidsConsecutivePattern_cons_of_not_hasConsecutiveTop h2 hstack
            fun h ↦ htop ⟨σ, hσ, h⟩

theorem consecutiveStackSortAux_terminates {pats : Finset PatternPerm} :
    ∀ {k : ℕ} {st : List α × List α × List α},
      2 * st.1.length + st.2.1.length ≤ k →
      (consecutiveStackSortAux pats k st).1 = [] ∧
        (consecutiveStackSortAux pats k st).2.1 = []
  | _, ([], [], outRev), _ => by simp
  | 0, (x :: xs, stack, outRev), hk => by simp at hk
  | 0, ([], a :: s, outRev), hk => by simp at hk
  | k + 1, (x :: xs, stack, outRev), hk => by
    have hpot := potential_consecutiveStackSortStep (pats := pats)
      (inp := x :: xs) (stack := stack) (outRev := outRev) (Or.inl (List.cons_ne_nil x xs))
    dsimp only at hpot hk
    exact consecutiveStackSortAux_terminates (k := k) (by omega)
  | k + 1, ([], a :: s, outRev), hk => by
    simp only [List.length_nil, List.length_cons, Nat.mul_zero, Nat.zero_add] at hk
    rw [consecutiveStackSortAux_succ, consecutiveStackSortStep_nil_cons]
    exact consecutiveStackSortAux_terminates (k := k) (by simp; omega)

/-- The Defant–Zheng consecutive-pattern-avoiding stack-sorting map $\mathrm{SC}_C$ on lists:
repeatedly push or pop whenever placing the next input element on top of the stack would create
a consecutive occurrence of some pattern in `pats` at the top, then flush the stack. -/
def consecutiveStackSort (pats : Finset PatternPerm) (l : List α) : List α :=
  (consecutiveStackSortAux pats (2 * l.length) (l, [], [])).2.2.reverse

theorem consecutiveStackSort_def (pats : Finset PatternPerm) (l : List α) :
    l.consecutiveStackSort pats =
      (consecutiveStackSortAux pats (2 * l.length) (l, [], [])).2.2.reverse := rfl

@[simp, grind =] theorem consecutiveStackSort_nil (pats : Finset PatternPerm) :
    ([] : List α).consecutiveStackSort pats = [] := rfl

@[simp, grind =] theorem consecutiveStackSort_singleton (pats : Finset PatternPerm) (a : α) :
    [a].consecutiveStackSort pats = [a] := rfl

/-- `l.consecutiveStackSort pats` is always a permutation of `l`. -/
theorem perm_consecutiveStackSort (pats : Finset PatternPerm) (l : List α) :
    (l.consecutiveStackSort pats).Perm l := by
  have hperm := perm_consecutiveStackSortAux pats (2 * l.length) (l, [], [])
  obtain ⟨h1, h2⟩ := consecutiveStackSortAux_terminates (pats := pats) (k := 2 * l.length)
    (st := (l, [], [])) (by simp)
  dsimp only at h1 h2 hperm
  rw [h1, h2] at hperm
  simpa only [consecutiveStackSort_def, List.reverse_nil, List.append_nil, List.nil_append]
    using hperm

@[simp, grind =] theorem length_consecutiveStackSort (pats : Finset PatternPerm) (l : List α) :
    (l.consecutiveStackSort pats).length = l.length :=
  (perm_consecutiveStackSort pats l).length_eq

@[simp, grind =] theorem mem_consecutiveStackSort {pats : Finset PatternPerm} {l : List α}
    {x : α} : x ∈ l.consecutiveStackSort pats ↔ x ∈ l :=
  (perm_consecutiveStackSort pats l).mem_iff

theorem nodup_consecutiveStackSort {pats : Finset PatternPerm} {l : List α} (h : l.Nodup) :
    (l.consecutiveStackSort pats).Nodup :=
  (perm_consecutiveStackSort pats l).nodup_iff.mpr h

private lemma consecutiveStackSortStep_map {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (pats : Finset PatternPerm) (inp stack outRev : List α) :
    consecutiveStackSortStep pats (inp.map f, stack.map f, outRev.map f) =
      let st := consecutiveStackSortStep pats (inp, stack, outRev)
      (st.1.map f, st.2.1.map f, st.2.2.map f) := by
  cases inp with
  | nil =>
    cases stack with
    | nil => simp
    | cons a s => simp [consecutiveStackSortStep]
  | cons x xs =>
    cases stack with
    | nil => simp [consecutiveStackSortStep]
    | cons a s =>
      dsimp only [List.map, consecutiveStackSortStep]
      have htop : HasConsecutiveTopSet pats (f x) (f a :: s.map f) ↔
          HasConsecutiveTopSet pats x (a :: s) := by
        simpa only [List.map] using hasConsecutiveTopSet_map_of_strictMono hf pats x (a :: s)
      by_cases h : HasConsecutiveTopSet pats x (a :: s)
      · have hf_pos : HasConsecutiveTopSet pats (f x) (f a :: s.map f) := htop.mpr h
        simp [h, hf_pos]
      · have hf_neg : ¬ HasConsecutiveTopSet pats (f x) (f a :: s.map f) :=
          fun h' ↦ h (htop.mp h')
        simp [h, hf_neg]

private lemma consecutiveStackSortAux_map {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (pats : Finset PatternPerm) (k : ℕ) (inp stack outRev : List α) :
    consecutiveStackSortAux pats k (inp.map f, stack.map f, outRev.map f) =
      let st := consecutiveStackSortAux pats k (inp, stack, outRev)
      (st.1.map f, st.2.1.map f, st.2.2.map f) := by
  induction k generalizing inp stack outRev with
  | zero => rfl
  | succ k ih =>
    rw [consecutiveStackSortAux_succ, consecutiveStackSortStep_map hf,
      consecutiveStackSortAux_succ]
    exact ih _ _ _

/-- Strictly monotone maps commute with `List.consecutiveStackSort`. -/
theorem consecutiveStackSort_map_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (pats : Finset PatternPerm) (l : List α) :
    (l.map f).consecutiveStackSort pats = (l.consecutiveStackSort pats).map f := by
  rw [consecutiveStackSort_def, consecutiveStackSort_def, List.length_map]
  have h := congrArg (fun st ↦ st.2.2.reverse)
    (consecutiveStackSortAux_map hf pats (2 * l.length) l [] [])
  simpa only [List.map_nil, List.map_reverse] using h

/-! ### 3. Equivalence with West's `stackSort` at `perm21` -/

private def runPerm21 (inp stack outRev : List α) : List α :=
  (consecutiveStackSortAux {PatternPerm.perm21}
    (2 * inp.length + stack.length) (inp, stack, outRev)).2.2.reverse

private lemma runPerm21_nil (stack outRev : List α) :
    runPerm21 ([] : List α) stack outRev = outRev.reverse ++ stack := by
  induction stack generalizing outRev with
  | nil => simp [runPerm21]
  | cons a s ih =>
    unfold runPerm21
    rw [show 2 * ([] : List α).length + (a :: s).length = s.length + 1 by simp]
    rw [consecutiveStackSortAux_succ, consecutiveStackSortStep_nil_cons]
    have h := ih (a :: outRev)
    simp only [runPerm21, List.length_nil, Nat.mul_zero, Nat.zero_add] at h
    rw [h]
    simp

private lemma runPerm21_cons_cons_pos {x a : α} {xs s outRev : List α} (h : a < x) :
    runPerm21 (x :: xs) (a :: s) outRev = runPerm21 (x :: xs) s (a :: outRev) := by
  have htop : HasConsecutiveTopSet {PatternPerm.perm21} x (a :: s) :=
    (hasConsecutiveTopSet_singleton_iff _ _ _).mpr ((hasConsecutiveTop_perm21_iff x a s).mpr h)
  unfold runPerm21
  have hlen : 2 * (x :: xs).length + (a :: s).length =
      (2 * (x :: xs).length + s.length) + 1 := by simp; omega
  rw [hlen, consecutiveStackSortAux_succ, consecutiveStackSortStep_cons_cons_pos _ htop]

private lemma runPerm21_cons_cons_neg {x a : α} {xs s outRev : List α} (h : ¬ a < x) :
    runPerm21 (x :: xs) (a :: s) outRev = runPerm21 xs (x :: a :: s) outRev := by
  have htop : ¬ HasConsecutiveTopSet {PatternPerm.perm21} x (a :: s) := by
    rw [hasConsecutiveTopSet_singleton_iff, hasConsecutiveTop_perm21_iff]; exact h
  unfold runPerm21
  have hlen : 2 * (x :: xs).length + (a :: s).length =
      (2 * xs.length + (x :: a :: s).length) + 1 := by simp; omega
  rw [hlen, consecutiveStackSortAux_succ, consecutiveStackSortStep_cons_cons_neg _ htop]

private lemma runPerm21_cons_nil {x : α} {xs outRev : List α} :
    runPerm21 (x :: xs) [] outRev = runPerm21 xs [x] outRev := by
  unfold runPerm21
  have hlen : 2 * (x :: xs).length + ([] : List α).length =
      (2 * xs.length + [x].length) + 1 := by simp; omega
  rw [hlen, consecutiveStackSortAux_succ, consecutiveStackSortStep_cons_nil]

private def pushPhase21 : List α → List α → List α → List α × List α
  | [], stack, outRev => (stack, outRev)
  | x :: xs, [], outRev => pushPhase21 xs [x] outRev
  | x :: xs, a :: s, outRev =>
    if a < x then pushPhase21 (x :: xs) s (a :: outRev)
    else pushPhase21 xs (x :: a :: s) outRev
termination_by inp stack _ => 2 * inp.length + stack.length

private lemma pushPhase21_run (inp stack outRev : List α) :
    runPerm21 inp stack outRev =
      (pushPhase21 inp stack outRev).2.reverse ++ (pushPhase21 inp stack outRev).1 := by
  match inp, stack with
  | [], stack => simp [pushPhase21, runPerm21_nil]
  | x :: xs, [] =>
    rw [runPerm21_cons_nil, pushPhase21]
    exact pushPhase21_run xs [x] outRev
  | x :: xs, a :: s =>
    rw [pushPhase21]
    split_ifs with h
    · rw [runPerm21_cons_cons_pos h]
      exact pushPhase21_run (x :: xs) s (a :: outRev)
    · rw [runPerm21_cons_cons_neg h]
      exact pushPhase21_run xs (x :: a :: s) outRev
termination_by 2 * inp.length + stack.length

private lemma runPerm21_append (L R stack outRev : List α) :
    runPerm21 (L ++ R) stack outRev =
      runPerm21 R (pushPhase21 L stack outRev).1 (pushPhase21 L stack outRev).2 := by
  match L, stack with
  | [], stack => simp [pushPhase21]
  | x :: xs, [] =>
    rw [List.cons_append, runPerm21_cons_nil, pushPhase21]
    exact runPerm21_append xs R [x] outRev
  | x :: xs, a :: s =>
    rw [List.cons_append, pushPhase21]
    split_ifs with h
    · rw [runPerm21_cons_cons_pos h]
      exact runPerm21_append (x :: xs) R s (a :: outRev)
    · rw [runPerm21_cons_cons_neg h]
      exact runPerm21_append xs R (x :: a :: s) outRev
termination_by 2 * L.length + stack.length

private lemma pushPhase21_barrier {L s₀ stack outRev : List α}
    (hL : ∀ x ∈ L, ∀ s ∈ stack, x ≤ s) (hs₀ : ∀ x ∈ s₀, ∀ s ∈ stack, x ≤ s) :
    let res := pushPhase21 L s₀ outRev
    pushPhase21 L (s₀ ++ stack) outRev = (res.1 ++ stack, res.2) ∧
      ∀ x ∈ res.1, ∀ s ∈ stack, x ≤ s := by
  match L, s₀ with
  | [], s₀ =>
    exact ⟨by simp [pushPhase21], by simpa [pushPhase21] using hs₀⟩
  | x :: xs, [] =>
    have hxs : ∀ y ∈ xs, ∀ s ∈ stack, y ≤ s := fun y hy ↦ hL y (List.mem_cons_of_mem x hy)
    have hx : ∀ s ∈ stack, x ≤ s := hL x List.mem_cons_self
    cases stack with
    | nil =>
      exact ⟨by simp [pushPhase21], fun _ _ _ hs ↦ False.elim (List.not_mem_nil hs)⟩
    | cons a s =>
      have hna : ¬ a < x := not_lt_of_ge (hx a List.mem_cons_self)
      have hstep : pushPhase21 (x :: xs) ([] ++ a :: s) outRev =
          pushPhase21 xs ([x] ++ a :: s) outRev := by
        simp [pushPhase21, hna]
      have hrec := pushPhase21_barrier (L := xs) (s₀ := [x]) (stack := a :: s) (outRev := outRev)
        hxs (fun y hy ↦ by simp only [List.mem_singleton] at hy; subst hy; exact hx)
      dsimp only at hrec
      rw [hstep]
      simpa only [pushPhase21] using hrec
  | x :: xs, a :: s₀' =>
    simp only [List.cons_append, pushPhase21]
    split_ifs with h
    · exact pushPhase21_barrier hL (fun y hy ↦ hs₀ y (List.mem_cons_of_mem a hy))
    · have hxs : ∀ y ∈ xs, ∀ s ∈ stack, y ≤ s := fun y hy ↦ hL y (List.mem_cons_of_mem x hy)
      have hx : ∀ s ∈ stack, x ≤ s := hL x List.mem_cons_self
      exact pushPhase21_barrier hxs fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx
        · exact hs₀ y hy'
termination_by 2 * L.length + s₀.length

private lemma runPerm21_pop_stack_push {m : α} {R sL stack outRev : List α}
    (hsL : ∀ x ∈ sL, x < m) (hstack : ∀ s ∈ stack, m ≤ s) :
    runPerm21 (m :: R) (sL ++ stack) outRev =
      runPerm21 R (m :: stack) (sL.reverse ++ outRev) := by
  induction sL generalizing outRev with
  | nil =>
    cases stack with
    | nil => simp [runPerm21_cons_nil]
    | cons a s =>
      have hna : ¬ a < m := not_lt_of_ge (hstack a List.mem_cons_self)
      simpa using runPerm21_cons_cons_neg (xs := R) (outRev := outRev) hna
  | cons a s ih =>
    have ha : a < m := hsL a List.mem_cons_self
    have hs : ∀ x ∈ s, x < m := fun x hx ↦ hsL x (List.mem_cons_of_mem a hx)
    rw [List.cons_append, runPerm21_cons_cons_pos ha, ih (outRev := a :: outRev) hs]
    simp

private lemma mem_pushPhase21_fst {L s₀ outRev : List α} {y : α}
    (hy : y ∈ (pushPhase21 L s₀ outRev).1) : y ∈ L ∨ y ∈ s₀ := by
  match L, s₀ with
  | [], s₀ => simp only [pushPhase21] at hy; exact Or.inr hy
  | x :: xs, [] =>
    simp only [pushPhase21] at hy
    rcases mem_pushPhase21_fst hy with h1 | h2
    · exact Or.inl (List.mem_cons_of_mem x h1)
    · simp only [List.mem_singleton] at h2; subst h2; exact Or.inl List.mem_cons_self
  | x :: xs, a :: s =>
    simp only [pushPhase21] at hy
    split_ifs at hy
    · rcases mem_pushPhase21_fst hy with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem a h2)
    · rcases mem_pushPhase21_fst hy with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem x h1)
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h2'
termination_by 2 * L.length + s₀.length

private lemma runPerm21_eq_stackSort_aux :
    ∀ (n : ℕ) (inp stack outRev : List α),
      inp.length ≤ n →
      (∀ x ∈ inp, ∀ s ∈ stack, x ≤ s) →
      runPerm21 inp stack outRev = outRev.reverse ++ inp.stackSort ++ stack
  | 0, inp, stack, outRev, hlen, _ => by
    have hinp : inp = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hinp
    simp [runPerm21_nil]
  | n + 1, inp, stack, outRev, hlen, h => by
    match hsp : inp.splitMax with
    | (_, none, _) =>
      have hinp : inp = [] := (splitMax_eq_none_iff inp).mp (by rw [hsp])
      subst hinp
      simp [runPerm21_nil]
    | (L, some m, R) =>
      have hLlen : L.length ≤ n := Nat.lt_succ_iff.mp ((splitMax_left_length_lt hsp).trans_le hlen)
      have hRlen : R.length ≤ n :=
        Nat.lt_succ_iff.mp ((splitMax_right_length_lt hsp).trans_le hlen)
      have hcat : L ++ m :: R = inp := splitMax_append_eq hsp
      have hLlt : ∀ x ∈ L, x < m := fun _ hx ↦ splitMax_left_lt hsp hx
      have hRle : ∀ x ∈ R, x ≤ m := fun _ hx ↦ splitMax_right_le hsp hx
      have hm_le_stack : ∀ s ∈ stack, m ≤ s :=
        h m (hcat ▸ List.mem_append.mpr (Or.inr List.mem_cons_self))
      have hL_le_stack : ∀ x ∈ L, ∀ s ∈ stack, x ≤ s := fun x hx s hs ↦
        (hLlt x hx).le.trans (hm_le_stack s hs)
      have hbar := (pushPhase21_barrier (outRev := outRev) hL_le_stack
        (fun _ hx ↦ False.elim (List.not_mem_nil hx))).1
      simp only [List.nil_append] at hbar
      have ihL := runPerm21_eq_stackSort_aux n L [] outRev hLlen
        (fun _ _ _ hs ↦ False.elim (List.not_mem_nil hs))
      have hpL := pushPhase21_run L [] outRev
      have hsL_lt : ∀ x ∈ (pushPhase21 L [] outRev).1, x < m := fun x hx ↦ by
        rcases mem_pushPhase21_fst hx with hxL | hx0
        · exact hLlt x hxL
        · exact False.elim (List.not_mem_nil hx0)
      have hR_le_stack : ∀ x ∈ R, ∀ s ∈ (m :: stack), x ≤ s := fun x hx s hs ↦ by
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact hRle x hx
        · exact (hRle x hx).trans (hm_le_stack s hs')
      have ihR := runPerm21_eq_stackSort_aux n R (m :: stack)
        ((pushPhase21 L [] outRev).1.reverse ++ (pushPhase21 L [] outRev).2) hRlen hR_le_stack
      rw [← hcat, runPerm21_append, hbar, runPerm21_pop_stack_push hsL_lt hm_le_stack, ihR]
      have hcat_out :
          ((pushPhase21 L [] outRev).1.reverse ++ (pushPhase21 L [] outRev).2).reverse =
            outRev.reverse ++ L.stackSort := by
        rw [List.reverse_append, List.reverse_reverse, ← hpL, ihL, List.append_nil]
      rw [hcat, hcat_out, stackSort_eq_of_splitMax hsp]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- At the singleton pattern `21`, `List.consecutiveStackSort {PatternPerm.perm21}` coincides
with West's recursive stack-sorting map `List.stackSort` for every list. -/
theorem consecutiveStackSort_perm21_eq_stackSort (l : List α) :
    l.consecutiveStackSort {PatternPerm.perm21} = l.stackSort := by
  have h := runPerm21_eq_stackSort_aux l.length l [] [] le_rfl
    (fun _ _ _ hs ↦ False.elim (List.not_mem_nil hs))
  simpa only [consecutiveStackSort_def, runPerm21, List.length_nil, Nat.add_zero,
    List.reverse_nil, List.nil_append, List.append_nil] using h

end ListConsecutiveStackSort

end List

/-! ### 4. Permutation-level and pattern-level consecutive stack-sorting -/

namespace Equiv.Perm

section PermConsecutiveStackSort

/-- Defant–Zheng's consecutive-pattern-avoiding stack-sorting operator $\mathrm{SC}_C$ on
`Equiv.Perm (Fin n)`. -/
def consecutiveStackSort (pats : Finset PatternPerm) {n : ℕ} (p : Perm (Fin n)) :
    Perm (Fin n) :=
  ofWord (p.toWord.consecutiveStackSort pats)
    ((List.perm_consecutiveStackSort pats p.toWord).trans p.perm_toWord_finRange)

theorem consecutiveStackSort_def (pats : Finset PatternPerm) {n : ℕ} (p : Perm (Fin n)) :
    p.consecutiveStackSort pats =
      ofWord (p.toWord.consecutiveStackSort pats)
        ((List.perm_consecutiveStackSort pats p.toWord).trans p.perm_toWord_finRange) := rfl

/-- The one-line word of `p.consecutiveStackSort pats` equals
`p.toWord.consecutiveStackSort pats`. -/
@[simp, grind =] theorem toWord_consecutiveStackSort (pats : Finset PatternPerm) {n : ℕ}
    (p : Perm (Fin n)) :
    (p.consecutiveStackSort pats).toWord = p.toWord.consecutiveStackSort pats := by
  rw [consecutiveStackSort_def, toWord_ofWord]

/-- Consecutive stack-sorting on `Fin 0` fixes the unique permutation. -/
@[simp] theorem consecutiveStackSort_zero (pats : Finset PatternPerm) (p : Perm (Fin 0)) :
    p.consecutiveStackSort pats = 1 :=
  Subsingleton.elim _ _

/-- Consecutive stack-sorting on `Fin 1` fixes the unique permutation. -/
@[simp] theorem consecutiveStackSort_one_fin1 (pats : Finset PatternPerm) (p : Perm (Fin 1)) :
    p.consecutiveStackSort pats = 1 :=
  Subsingleton.elim _ _

/-- At `{PatternPerm.perm21}`, `Equiv.Perm.consecutiveStackSort` coincides with West's
`Equiv.Perm.stackSort`. -/
theorem consecutiveStackSort_perm21_eq_stackSort {n : ℕ} (p : Perm (Fin n)) :
    p.consecutiveStackSort {PatternPerm.perm21} = p.stackSort := by
  apply toWord_injective
  rw [toWord_consecutiveStackSort, List.consecutiveStackSort_perm21_eq_stackSort]
  simpa only [toWord_def] using (map_finRange_stackSort p).symm

/-- The fertility of a permutation `π : Perm (Fin n)` with respect to the consecutive-pattern
stack-sorting map $\mathrm{SC}_{\text{pats}}$ is the number of preimages
$|\mathrm{SC}_{\text{pats}}^{-1}(\pi)|$. -/
def consecutiveFertility (pats : Finset PatternPerm) {n : ℕ} (π : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun τ : Perm (Fin n) ↦ τ.consecutiveStackSort pats = π).card

theorem consecutiveFertility_def (pats : Finset PatternPerm) {n : ℕ} (π : Perm (Fin n)) :
    π.consecutiveFertility pats =
      (Finset.univ.filter fun τ : Perm (Fin n) ↦ τ.consecutiveStackSort pats = π).card := rfl

end PermConsecutiveStackSort

end Equiv.Perm

namespace PatternPerm

section PatternConsecutiveStackSort

/-- Defant–Zheng's consecutive-pattern-avoiding stack-sorting operator lifted to `PatternPerm`. -/
def consecutiveStackSort (pats : Finset PatternPerm) (π : PatternPerm) : PatternPerm :=
  ofPerm π.size_pos (π.perm.consecutiveStackSort pats)

theorem consecutiveStackSort_def (pats : Finset PatternPerm) (π : PatternPerm) :
    π.consecutiveStackSort pats = ofPerm π.size_pos (π.perm.consecutiveStackSort pats) := rfl

@[simp, grind =] theorem size_consecutiveStackSort (pats : Finset PatternPerm)
    (π : PatternPerm) : (π.consecutiveStackSort pats).size = π.size := rfl

@[simp, grind =] theorem perm_consecutiveStackSort (pats : Finset PatternPerm)
    (π : PatternPerm) :
    (π.consecutiveStackSort pats).perm = π.perm.consecutiveStackSort pats := rfl

/-- At `{PatternPerm.perm21}`, `PatternPerm.consecutiveStackSort` coincides with
`PatternPerm.stackSort`. -/
theorem consecutiveStackSort_perm21_eq_stackSort (π : PatternPerm) :
    π.consecutiveStackSort {perm21} = π.stackSort := by
  rw [consecutiveStackSort_def, Equiv.Perm.consecutiveStackSort_perm21_eq_stackSort]
  rfl

/-- Kemeklis's conjecture (2024) on consecutive-pattern stack-sorting fertility intervals:
for every `n ≥ 3` and every `σ ∈ {perm213, perm231}`, every integer `f` in the interval
`1 ≤ f ≤ 2 ^ (n - 3)` is achieved as the `{σ}`-consecutive fertility of some permutation in
`Equiv.Perm (Fin n)`. -/
def KemeklisFertilityConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ σ ∈ ({perm213, perm231} : Finset PatternPerm),
    ∀ f : ℕ, 1 ≤ f → f ≤ 2 ^ (n - 3) →
      ∃ π : Equiv.Perm (Fin n), π.consecutiveFertility {σ} = f

theorem kemeklisFertilityConjecture_def :
    KemeklisFertilityConjecture ↔
      ∀ n : ℕ, 3 ≤ n → ∀ σ ∈ ({perm213, perm231} : Finset PatternPerm),
        ∀ f : ℕ, 1 ≤ f → f ≤ 2 ^ (n - 3) →
          ∃ π : Equiv.Perm (Fin n), π.consecutiveFertility {σ} = f :=
  Iff.rfl

/-- Conditional specialization of `KemeklisFertilityConjecture` to `perm213` and `perm231` at
any length `n ≥ 3`. -/
theorem exists_consecutiveFertility_of_kemeklisFertilityConjecture
    (hK : KemeklisFertilityConjecture) {n f : ℕ} (hn : 3 ≤ n) (hf1 : 1 ≤ f)
    (hf2 : f ≤ 2 ^ (n - 3)) :
    (∃ π : Equiv.Perm (Fin n), π.consecutiveFertility {perm213} = f) ∧
      (∃ π : Equiv.Perm (Fin n), π.consecutiveFertility {perm231} = f) :=
  ⟨hK n hn perm213 (by simp) f hf1 hf2, hK n hn perm231 (by simp) f hf1 hf2⟩

end PatternConsecutiveStackSort

end PatternPerm

/-! ### 5. Concrete witnesses -/

namespace List

/-- Concrete Defant–Zheng / Kemeklis witness: `SC_{213}(52413) = 21345`. -/
theorem consecutiveStackSort_perm213_52413_witness :
    ([5, 2, 4, 1, 3] : List ℕ).consecutiveStackSort {PatternPerm.perm213} = [2, 1, 3, 4, 5] := by
  decide

end List

namespace Equiv.Perm

/-- Boundary witness for `n = 0`: `SC_{213}` on `Fin 0` has fertility `1` at `1`. -/
theorem consecutiveStackSort_fin0_witness :
    (1 : Perm (Fin 0)).consecutiveStackSort {PatternPerm.perm213} = 1 ∧
      (1 : Perm (Fin 0)).consecutiveFertility {PatternPerm.perm213} = 1 := by
  decide

/-- Base-case witness on `Fin 3` (`n = 3`, `2 ^ (3 - 3) = 1`): both `{perm213}` and `{perm231}`
achieve fertility `1` (at `perm321.perm` and `1`, respectively) and fertility `2` (at `1` and
`perm321.perm`, respectively). -/
theorem consecutiveFertility_fin3_witness :
    (PatternPerm.perm321.perm : Perm (Fin 3)).consecutiveFertility {PatternPerm.perm213} = 1 ∧
      (1 : Perm (Fin 3)).consecutiveFertility {PatternPerm.perm213} = 2 ∧
      (1 : Perm (Fin 3)).consecutiveFertility {PatternPerm.perm231} = 1 ∧
      (PatternPerm.perm321.perm : Perm (Fin 3)).consecutiveFertility {PatternPerm.perm231} = 2 := by
  decide

end Equiv.Perm

namespace PatternPerm

/-- Concrete pattern-level witness comparing `SC_{21}` (`West`) and `SC_{213}` on `231`. -/
theorem consecutiveStackSort_witness :
    perm231.consecutiveStackSort {perm21} = perm213 ∧
      perm231.consecutiveStackSort {perm213} = perm132 := by
  decide

end PatternPerm
