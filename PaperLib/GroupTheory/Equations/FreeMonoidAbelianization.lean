module

public import PaperLib.Computability.EffectiveAlgebra.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Multiset.Basic

/-!
# Free Monoid Abelianization, Primitive-Word Commutation, and Diophantine Equivalence

This module develops the combinatorial and computability foundations for the Büchi–Senger
theorem on free monoids `FreeMonoid Σ`:

1. **Word evaluation, letter counts, and abelianization**: `FreeMonoid.wordEval`,
   `FreeMonoid.letterCount`, `FreeMonoid.abelianize`, and the equivalence between `ab(u) = ab(v)`,
   list permutation `u.toList.Perm v.toList`, and equality of all letter counts `∀ s, ||u||_s =
   ||v||_s`.
2. **Primitive-word commutation**: characterization of centralizers `W * a = a * W ↔ ∃ n, W = a^n`
   and `W * (a^m * b) = (a^m * b) * W ↔ ∃ t, W = (a^m * b)^t` for distinct letters `a ≠ b`.
3. **Diophantine satisfiability and constraint equivalence**: `FreeMonoid.EqSystemSatisfiableCount`,
   `FreeMonoid.EqSystemSatisfiableAb`, and primitive-recursive many-one inter-reducibility between
   them over any finite alphabet `[Finite Σ] [Primcodable Σ]`.

## Main declarations

- `FreeMonoid.wordEval`, `FreeMonoid.letterCount`, `FreeMonoid.abelianize`,
  `FreeMonoid.abelianize_eq_iff_perm`, `FreeMonoid.abelianize_eq_iff_forall_letterCount`.
- `FreeMonoid.mul_of_eq_of_mul_iff`, `FreeMonoid.comm_of_pow_mul_of_ne`.
- `FreeMonoid.EqSystemSatisfiableCount`, `FreeMonoid.EqSystemSatisfiableAb`.
- `FreeMonoid.computablePred_eqSystemSatisfiableAb_of_count`,
  `FreeMonoid.computablePred_eqSystemSatisfiableCount_of_ab`,
  `FreeMonoid.computablePred_eqSystemSatisfiableCount_iff_ab`.

## References

* Laura Ciobanu, Albert Garreta, *Group equations with abelian predicates*, arXiv:2204.13946
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Encodable

namespace FreeMonoid

/-! ### 1. Word Evaluation, Letter Counts, and Abelianization -/

section EvaluationAndAbelianization

variable {α : Type*}

/-- Evaluate a syntactic monoid word in `FreeMonoid (α ⊕ ℕ)` under variable valuation
`σ : ℕ → FreeMonoid α`. -/
def wordEval (σ : ℕ → FreeMonoid α) (w : FreeMonoid (α ⊕ ℕ)) : FreeMonoid α :=
  FreeMonoid.lift (Sum.elim FreeMonoid.of σ) w

/-- Definitional unfolding of `FreeMonoid.wordEval`. -/
theorem wordEval_def (σ : ℕ → FreeMonoid α) (w : FreeMonoid (α ⊕ ℕ)) :
    wordEval σ w = FreeMonoid.lift (Sum.elim FreeMonoid.of σ) w := rfl

@[simp, grind =] theorem wordEval_one (σ : ℕ → FreeMonoid α) :
    wordEval σ (1 : FreeMonoid (α ⊕ ℕ)) = 1 := map_one _

@[simp, grind =] theorem wordEval_mul (σ : ℕ → FreeMonoid α) (u v : FreeMonoid (α ⊕ ℕ)) :
    wordEval σ (u * v) = wordEval σ u * wordEval σ v := map_mul _ u v

@[simp, grind =] theorem wordEval_pow (σ : ℕ → FreeMonoid α) (u : FreeMonoid (α ⊕ ℕ)) (n : ℕ) :
    wordEval σ (u ^ n) = wordEval σ u ^ n := map_pow _ u n

@[simp, grind =] theorem wordEval_of_inl (σ : ℕ → FreeMonoid α) (s : α) :
    wordEval σ (FreeMonoid.of (.inl s)) = FreeMonoid.of s := rfl

@[simp, grind =] theorem wordEval_of_inr (σ : ℕ → FreeMonoid α) (v : ℕ) :
    wordEval σ (FreeMonoid.of (.inr v)) = σ v := rfl

/-- Evaluation after renaming variable indices along `f : ℕ → ℕ`. -/
@[simp, grind =]
theorem wordEval_map_sumMap (σ : ℕ → FreeMonoid α) (f : ℕ → ℕ) (w : FreeMonoid (α ⊕ ℕ)) :
    wordEval σ (FreeMonoid.map (Sum.map id f) w) = wordEval (σ ∘ f) w := by
  change (FreeMonoid.lift (Sum.elim FreeMonoid.of σ)).comp (FreeMonoid.map (Sum.map id f)) w = _
  rw [← FreeMonoid.lift_of_comp_eq_map, FreeMonoid.comp_lift]
  congr 1; ext x; cases x <;> rfl

/-- Number of occurrences of letter `s : α` in a word `w : FreeMonoid α`. -/
noncomputable def letterCount (s : α) (w : FreeMonoid α) : ℕ :=
  @List.count α (@instBEqOfDecidableEq α (Classical.decEq α)) s w.toList

/-- Definitional unfolding of `FreeMonoid.letterCount`. -/
theorem letterCount_def (s : α) (w : FreeMonoid α) :
    letterCount s w =
      @List.count α (@instBEqOfDecidableEq α (Classical.decEq α)) s w.toList :=
  rfl

/-- Under any `[DecidableEq α]`, `FreeMonoid.letterCount` equals `List.count`. -/
@[simp, grind =]
theorem letterCount_eq_count [DecidableEq α] (s : α) (w : FreeMonoid α) :
    letterCount s w = w.toList.count s := by
  unfold letterCount
  congr 2
  exact Subsingleton.elim _ _

@[simp, grind =] theorem letterCount_one (s : α) : letterCount s (1 : FreeMonoid α) = 0 := by
  classical simp [letterCount_eq_count]

@[simp, grind =] theorem letterCount_mul (s : α) (u v : FreeMonoid α) :
    letterCount s (u * v) = letterCount s u + letterCount s v := by
  classical simp [letterCount_eq_count, List.count_append]

@[simp, grind =] theorem letterCount_pow (s : α) (u : FreeMonoid α) (n : ℕ) :
    letterCount s (u ^ n) = n * letterCount s u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, letterCount_mul, ih, Nat.succ_mul]

theorem letterCount_of [DecidableEq α] (s a : α) :
    letterCount s (FreeMonoid.of a) = if a = s then 1 else 0 := by
  simp only [letterCount_eq_count, toList_of, List.count_singleton, beq_iff_eq]

@[simp, grind =] theorem letterCount_of_self (s : α) :
    letterCount s (FreeMonoid.of s) = 1 := by
  classical simp

theorem letterCount_of_ne {s a : α} (h : a ≠ s) :
    letterCount s (FreeMonoid.of a) = 0 := by
  classical simp [h]

private theorem letterCount_listProd (s : α) (l : List (FreeMonoid α)) :
    letterCount s l.prod = (l.map (letterCount s)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Abelianization homomorphism `FreeMonoid α →* Multiplicative (Multiset α)` mapping a word to
its multiset of letters. -/
def abelianize : FreeMonoid α →* Multiplicative (Multiset α) where
  toFun w := Multiplicative.ofAdd (w.toList : Multiset α)
  map_one' := rfl
  map_mul' _ _ := by
    simp only [toList_mul]
    rfl

/-- Definitional unfolding of `FreeMonoid.abelianize`. -/
theorem abelianize_def (w : FreeMonoid α) :
    abelianize w = Multiplicative.ofAdd (w.toList : Multiset α) := rfl

@[simp, grind =] theorem abelianize_of (s : α) :
    abelianize (FreeMonoid.of s) = Multiplicative.ofAdd ({s} : Multiset α) := rfl

/-- Two words have equal abelianizations if and only if their underlying lists are permutations. -/
theorem abelianize_eq_iff_perm (u v : FreeMonoid α) :
    abelianize u = abelianize v ↔ u.toList.Perm v.toList :=
  Multiplicative.ofAdd.injective.eq_iff.trans Multiset.coe_eq_coe

/-- Two words have equal abelianizations if and only if every letter occurs equally often in
both. -/
theorem abelianize_eq_iff_forall_letterCount (u v : FreeMonoid α) :
    abelianize u = abelianize v ↔ ∀ s : α, letterCount s u = letterCount s v := by
  classical
  simpa [abelianize_eq_iff_perm, letterCount_eq_count] using List.perm_iff_count

end EvaluationAndAbelianization

/-! ### 2. Primitive-Word Commutation in Free Monoids -/

section PrimitiveCommutation

variable {α : Type*}

private theorem toList_of_pow (a : α) (n : ℕ) :
    ((FreeMonoid.of a) ^ n).toList = List.replicate n a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', toList_mul, ih, toList_of, List.singleton_append, List.replicate_succ]

/-- In `FreeMonoid α`, a word commutes with a generator `of a` if and only if it is a power of
`of a`. -/
theorem mul_of_eq_of_mul_iff (a : α) (W : FreeMonoid α) :
    W * FreeMonoid.of a = FreeMonoid.of a * W ↔ ∃ n : ℕ, W = (FreeMonoid.of a) ^ n := by
  constructor
  · intro h
    induction W using FreeMonoid.mulRecOn with
    | one => exact ⟨0, rfl⟩
    | of_mul c W' ih =>
      have hlist : (FreeMonoid.of c * W' * FreeMonoid.of a).toList =
          (FreeMonoid.of a * (FreeMonoid.of c * W')).toList := congrArg toList h
      simp only [toList_mul, toList_of, List.singleton_append] at hlist
      have hc : c = a := (List.cons.inj hlist).1
      subst hc
      have hW' : W' * FreeMonoid.of c = FreeMonoid.of c * W' :=
        mul_left_cancel (a := FreeMonoid.of c) (by simpa [mul_assoc] using h)
      obtain ⟨n, rfl⟩ := ih hW'
      exact ⟨n + 1, by rw [pow_succ']⟩
  · rintro ⟨n, rfl⟩
    rw [← pow_succ, ← pow_succ']

/-- For distinct letters `a ≠ b` and any `m : ℕ`, the word `(of a)^m * of b` is primitive, so a
word commutes with `(of a)^m * of b` if and only if it is a power of `(of a)^m * of b`. -/
theorem comm_of_pow_mul_of_ne {a b : α} (hab : a ≠ b) (m : ℕ) (W : FreeMonoid α) :
    W * ((FreeMonoid.of a) ^ m * FreeMonoid.of b) =
        ((FreeMonoid.of a) ^ m * FreeMonoid.of b) * W ↔
      ∃ t : ℕ, W = ((FreeMonoid.of a) ^ m * FreeMonoid.of b) ^ t := by
  constructor
  · intro h
    set p : FreeMonoid α := (FreeMonoid.of a) ^ m * FreeMonoid.of b
    have hp_list : p.toList = List.replicate m a ++ [b] := by
      simp [p, toList_of_pow]
    have hp_len : p.toList.length = m + 1 := by simp [hp_list]
    suffices ∀ n : ℕ, ∀ W : FreeMonoid α, W.toList.length = n → W * p = p * W →
        ∃ t : ℕ, W = p ^ t from this W.toList.length W rfl h
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W hn hW
      by_cases hn0 : n = 0
      · subst hn0
        exact ⟨0, FreeMonoid.ext (List.eq_nil_of_length_eq_zero hn)⟩
      · have hWne : W.toList ≠ [] := fun hnil ↦ hn0 (hn ▸ congrArg List.length hnil)
        have hlist : W.toList ++ p.toList = p.toList ++ W.toList := by
          simpa only [toList_mul] using congrArg toList hW
        by_cases hle : p.toList.length ≤ W.toList.length
        · have htake : W.toList.take p.toList.length = p.toList := by
            have h1 := congrArg (List.take p.toList.length) hlist
            rw [List.take_append_of_le_length hle,
              List.take_append_of_le_length (le_refl _), List.take_length] at h1
            exact h1
          let W' : FreeMonoid α := FreeMonoid.ofList (W.toList.drop p.toList.length)
          have hdecomp : W = p * W' := by
            apply FreeMonoid.ext
            rw [toList_mul, toList_ofList, ← htake, List.take_append_drop]
          have hW'len : W'.toList.length < n := by
            rw [← hn]; dsimp only [W']; rw [toList_ofList, List.length_drop, hp_len]; omega
          have hW'comm : W' * p = p * W' :=
            mul_left_cancel (a := p) (by simpa [hdecomp, mul_assoc] using hW)
          obtain ⟨t, ht⟩ := ih W'.toList.length hW'len W' rfl hW'comm
          exact ⟨t + 1, by rw [hdecomp, ht, pow_succ']⟩
        · have hlt : W.toList.length ≤ m := by omega
          have htake : W.toList = List.replicate W.toList.length a := by
            have h1 := congrArg (List.take W.toList.length) hlist
            rw [List.take_append_of_le_length (le_refl _), List.take_length,
              List.take_append_of_le_length (by rw [hp_len]; exact Nat.le_succ_of_le hlt),
              hp_list, List.take_append_of_le_length (by simp [hlt]),
              List.take_replicate, min_eq_left hlt] at h1
            exact h1
          have hlast1 : (W.toList ++ p.toList).getLast
              (List.append_ne_nil_of_right_ne_nil W.toList (by simp [hp_list])) = b := by
            rw [List.getLast_append_right (by simp [hp_list])]
            simp [hp_list]
          have hlast2 : (p.toList ++ W.toList).getLast
              (List.append_ne_nil_of_right_ne_nil p.toList hWne) = a := by
            rw [List.getLast_append_right hWne]
            have hmem : W.toList.getLast hWne ∈ List.replicate W.toList.length a :=
              htake ▸ List.getLast_mem hWne
            exact (List.mem_replicate.mp hmem).2
          have hlast_eq : b = a := hlast1.symm.trans (by
            have h_eq : (W.toList ++ p.toList).getLast
                  (List.append_ne_nil_of_right_ne_nil W.toList (by simp [hp_list])) =
                (p.toList ++ W.toList).getLast
                  (List.append_ne_nil_of_right_ne_nil p.toList hWne) := by
              congr 1
            exact h_eq.trans hlast2)
          exact False.elim (hab hlast_eq.symm)
  · rintro ⟨t, rfl⟩
    rw [← pow_succ, ← pow_succ']

@[grind =]
theorem letterCount_of_pow_mul_of_left {a b : α} (hab : a ≠ b) (m t : ℕ) :
    letterCount a (((FreeMonoid.of a) ^ m * FreeMonoid.of b) ^ t) = t * m := by
  simp [letterCount_of_ne hab.symm]

@[grind =]
theorem letterCount_of_pow_mul_of_right {a b : α} (hab : a ≠ b) (m t : ℕ) :
    letterCount b (((FreeMonoid.of a) ^ m * FreeMonoid.of b) ^ t) = t := by
  simp [letterCount_of_ne hab]

end PrimitiveCommutation

/-! ### 3. Diophantine Satisfiability Predicates and Constraint Equivalence -/

section SatisfiabilityPredicates

variable {α : Type*}

/-- Satisfiability of a system of word equations paired with equal-letter-count constraints
`(s, u, v)` (`||u||_s = ||v||_s`) over `FreeMonoid α`. -/
def EqSystemSatisfiableCount
    (sys : List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) ×
      List (α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ))) : Prop :=
  ∃ σ : ℕ → FreeMonoid α,
    (∀ p ∈ sys.1, wordEval σ p.1 = wordEval σ p.2) ∧
    (∀ q ∈ sys.2, letterCount q.1 (wordEval σ q.2.1) = letterCount q.1 (wordEval σ q.2.2))

/-- Definitional unfolding of `FreeMonoid.EqSystemSatisfiableCount`. -/
theorem eqSystemSatisfiableCount_def
    (sys : List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) ×
      List (α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ))) :
    EqSystemSatisfiableCount sys = (∃ σ : ℕ → FreeMonoid α,
      (∀ p ∈ sys.1, wordEval σ p.1 = wordEval σ p.2) ∧
      (∀ q ∈ sys.2, letterCount q.1 (wordEval σ q.2.1) = letterCount q.1 (wordEval σ q.2.2))) :=
  rfl

/-- Characterization of `FreeMonoid.EqSystemSatisfiableCount`. -/
@[simp, grind =]
theorem eqSystemSatisfiableCount_iff
    (sys : List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) ×
      List (α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ))) :
    EqSystemSatisfiableCount sys ↔ ∃ σ : ℕ → FreeMonoid α,
      (∀ p ∈ sys.1, wordEval σ p.1 = wordEval σ p.2) ∧
      (∀ q ∈ sys.2, letterCount q.1 (wordEval σ q.2.1) = letterCount q.1 (wordEval σ q.2.2)) :=
  Iff.rfl

/-- Satisfiability of a system of word equations paired with abelianization constraints
`ab(u) = ab(v)` over `FreeMonoid α`. -/
def EqSystemSatisfiableAb
    (sys : List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) ×
      List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ))) : Prop :=
  ∃ σ : ℕ → FreeMonoid α,
    (∀ p ∈ sys.1, wordEval σ p.1 = wordEval σ p.2) ∧
    (∀ q ∈ sys.2, abelianize (wordEval σ q.1) = abelianize (wordEval σ q.2))

/-- Definitional unfolding of `FreeMonoid.EqSystemSatisfiableAb`. -/
theorem eqSystemSatisfiableAb_def
    (sys : List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) ×
      List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ))) :
    EqSystemSatisfiableAb sys = (∃ σ : ℕ → FreeMonoid α,
      (∀ p ∈ sys.1, wordEval σ p.1 = wordEval σ p.2) ∧
      (∀ q ∈ sys.2, abelianize (wordEval σ q.1) = abelianize (wordEval σ q.2))) := rfl

/-- Characterization of `FreeMonoid.EqSystemSatisfiableAb`. -/
@[simp, grind =]
theorem eqSystemSatisfiableAb_iff
    (sys : List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) ×
      List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ))) :
    EqSystemSatisfiableAb sys ↔ ∃ σ : ℕ → FreeMonoid α,
      (∀ p ∈ sys.1, wordEval σ p.1 = wordEval σ p.2) ∧
      (∀ q ∈ sys.2, abelianize (wordEval σ q.1) = abelianize (wordEval σ q.2)) := Iff.rfl

end SatisfiabilityPredicates

section ConstraintEquivalence

private lemma primrec_map {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : Primrec f) : Primrec (FreeMonoid.map f) :=
  (FreeMonoid.primrec_ofList.comp (Primrec.list_map FreeMonoid.primrec_toList
    (hf.comp Primrec.snd).to₂)).of_eq fun _ ↦ rfl

private lemma primrec_sumMap_id {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {f : β → γ} (hf : Primrec f) : Primrec (Sum.map (@id α) f) :=
  (Primrec.sumCasesOn Primrec.id (Primrec.sumInl.comp Primrec.snd).to₂
    (Primrec.sumInr.comp (hf.comp Primrec.snd)).to₂).of_eq fun x ↦ by cases x <;> rfl

private lemma primrec_fmMul {α : Type*} [Primcodable α] :
    Primrec₂ ((· * ·) : FreeMonoid α → FreeMonoid α → FreeMonoid α) :=
  (FreeMonoid.primrec_ofList.comp (Primrec.list_append.comp
    (FreeMonoid.primrec_toList.comp Primrec.fst)
    (FreeMonoid.primrec_toList.comp Primrec.snd))).to₂.of_eq fun _ _ ↦ rfl

private lemma primrec_fmOf {α : Type*} [Primcodable α] :
    Primrec (FreeMonoid.of : α → FreeMonoid α) :=
  (FreeMonoid.primrec_ofList.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))).of_eq
    fun _ ↦ rfl

/-- Decidability of word equations with letter-count constraints implies decidability of word
equations with abelianization constraints on any finite alphabet. -/
theorem computablePred_eqSystemSatisfiableAb_of_count {α : Type*} [Finite α] [Primcodable α]
    (h : ComputablePred (EqSystemSatisfiableCount (α := α))) :
    ComputablePred (EqSystemSatisfiableAb (α := α)) := by
  classical
  let instFin : Fintype α := Fintype.ofFinite α
  let allLetters : List α := Finset.univ.toList
  let red :
      List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) ×
        List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) →
      List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) ×
        List (α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) :=
    fun sys ↦ (sys.1, sys.2.flatMap fun q ↦ allLetters.map fun s ↦ (s, q.1, q.2))
  have hred : Primrec red :=
    Primrec.pair Primrec.fst
      (Primrec.list_flatMap Primrec.snd
        (Primrec.to₂ (Primrec.list_map (Primrec.const allLetters)
          (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂)))
  refine ComputablePred.computable_of_manyOneReducible ⟨red, hred.to_comp, fun sys ↦ ?_⟩ h
  refine exists_congr fun σ ↦ and_congr_right fun _ ↦ ?_
  simp only [red, List.mem_flatMap, List.mem_map, forall_exists_index, and_imp]
  constructor
  · rintro hAb _ q hq s hs rfl
    exact (abelianize_eq_iff_forall_letterCount _ _).mp (hAb q hq) s
  · intro hCnt q hq
    refine (abelianize_eq_iff_forall_letterCount _ _).mpr fun s ↦ ?_
    exact hCnt (s, q.1, q.2) q hq s (Finset.mem_toList.mpr (Finset.mem_univ s)) rfl

private def shiftEvenWord {α : Type*} : FreeMonoid (α ⊕ ℕ) → FreeMonoid (α ⊕ ℕ) :=
  FreeMonoid.map (Sum.map id (2 * ·))

private def oddVar {α : Type*} (k : ℕ) : FreeMonoid (α ⊕ ℕ) :=
  FreeMonoid.of (.inr (2 * k + 1))

private def blockEqs {α : Type*} (L : List α) (j : ℕ) (s : α) (dec : DecidableEq α) :
    List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) :=
  let stride := 1 + 2 * L.length
  let base := j * stride
  let w : FreeMonoid (α ⊕ ℕ) := oddVar base
  let commW : FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ) :=
    (w * FreeMonoid.of (.inl s), FreeMonoid.of (.inl s) * w)
  let others := L.zipIdx.flatMap fun p ↦
    if p.1 = s then []
    else
      let z1 : FreeMonoid (α ⊕ ℕ) := oddVar (base + 1 + 2 * p.2)
      let z2 : FreeMonoid (α ⊕ ℕ) := oddVar (base + 1 + 2 * p.2 + 1)
      let lit : FreeMonoid (α ⊕ ℕ) := FreeMonoid.of (.inl p.1)
      [(z1 * lit, lit * z1), (z2 * lit, lit * z2)]
  commW :: others

private def blockAb {α : Type*} (L : List α) (j : ℕ)
    (q : α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) (dec : DecidableEq α) :
    List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) :=
  let stride := 1 + 2 * L.length
  let base := j * stride
  let w : FreeMonoid (α ⊕ ℕ) := oddVar base
  let z1Prod : FreeMonoid (α ⊕ ℕ) :=
    (L.zipIdx.map fun p ↦ if p.1 = q.1 then 1 else oddVar (base + 1 + 2 * p.2)).prod
  let z2Prod : FreeMonoid (α ⊕ ℕ) :=
    (L.zipIdx.map fun p ↦ if p.1 = q.1 then 1 else oddVar (base + 1 + 2 * p.2 + 1)).prod
  [(shiftEvenWord q.2.1, w * z1Prod), (shiftEvenWord q.2.2, w * z2Prod)]

private def encodeCounts {α : Type*} (L : List α) (dec : DecidableEq α) :
    List (α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) →
      List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) ×
        List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ))
  | [] => ([], [])
  | q :: tl =>
    let res := encodeCounts L dec tl
    (blockEqs L tl.length q.1 dec ++ res.1, blockAb L tl.length q dec ++ res.2)

private lemma primrec_encodeCounts {α : Type*} [Primcodable α] (L : List α)
    (dec : DecidableEq α) : Primrec (encodeCounts L dec) := by
  let _ := dec
  have hodd : Primrec (oddVar (α := α)) :=
    primrec_fmOf.comp (Primrec.sumInr.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)))
  have hlit : Primrec fun s : α ↦ FreeMonoid.of (Sum.inl s : α ⊕ ℕ) :=
    primrec_fmOf.comp Primrec.sumInl
  have hmul : Primrec₂ ((· * ·) : FreeMonoid (α ⊕ ℕ) → FreeMonoid (α ⊕ ℕ) →
      FreeMonoid (α ⊕ ℕ)) := primrec_fmMul
  have hidx : Primrec fun q : ((α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) × ℕ) × (α × ℕ) ↦
      q.1.2 * (1 + 2 * L.length) + 1 + 2 * q.2.2 :=
    Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.const _)) (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
  have hEqs : Primrec₂ fun (q : α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) (j : ℕ) ↦
      blockEqs L j q.1 dec := by
    refine Primrec₂.mk ?_
    have hw : Primrec fun p : (α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) × ℕ ↦
        oddVar (α := α) (p.2 * (1 + 2 * L.length)) :=
      hodd.comp (Primrec.nat_mul.comp Primrec.snd (Primrec.const _))
    have hs : Primrec fun p : (α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) × ℕ ↦
        FreeMonoid.of (Sum.inl p.1.1 : α ⊕ ℕ) := hlit.comp (Primrec.fst.comp Primrec.fst)
    have hz1 := hodd.comp hidx
    have hz2 := hodd.comp (Primrec.nat_add.comp hidx (Primrec.const 1))
    have hxlit : Primrec fun p :
        ((α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) × ℕ) × (α × ℕ) ↦
        FreeMonoid.of (Sum.inl p.2.1 : α ⊕ ℕ) :=
      hlit.comp (Primrec.fst.comp Primrec.snd)
    have hFlat := Primrec.list_flatMap (Primrec.const L.zipIdx) (Primrec.to₂
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) (Primrec.const [])
        (Primrec.list_cons.comp (Primrec.pair (hmul.comp hz1 hxlit) (hmul.comp hxlit hz1))
          (Primrec.list_cons.comp (Primrec.pair (hmul.comp hz2 hxlit) (hmul.comp hxlit hz2))
            (Primrec.const [])))))
    exact Primrec.list_cons.comp (Primrec.pair (hmul.comp hw hs) (hmul.comp hs hw)) hFlat
  have hAb : Primrec₂ fun (q : α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) (j : ℕ) ↦
      blockAb L j q dec := by
    refine Primrec₂.mk ?_
    have hShift : Primrec (shiftEvenWord (α := α)) :=
      primrec_map (primrec_sumMap_id (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
    have hprod : Primrec fun l : List (FreeMonoid (α ⊕ ℕ)) ↦ l.prod :=
      (Primrec.list_foldr Primrec.id (Primrec.const 1)
        (hmul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
        fun l ↦ by
        induction l with | nil => rfl | cons a tl ih => exact congrArg (a * ·) ih
    have hw : Primrec fun p : (α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) × ℕ ↦
        oddVar (α := α) (p.2 * (1 + 2 * L.length)) :=
      hodd.comp (Primrec.nat_mul.comp Primrec.snd (Primrec.const _))
    have hz1L := hprod.comp (Primrec.list_map (Primrec.const L.zipIdx) (Primrec.to₂
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) (Primrec.const 1) (hodd.comp hidx))))
    have hz2L := hprod.comp (Primrec.list_map (Primrec.const L.zipIdx) (Primrec.to₂
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) (Primrec.const 1)
        (hodd.comp (Primrec.nat_add.comp hidx (Primrec.const 1))))))
    exact Primrec.list_cons.comp
      (Primrec.pair (hShift.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (hmul.comp hw hz1L))
      (Primrec.list_cons.comp
        (Primrec.pair (hShift.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (hmul.comp hw hz2L))
        (Primrec.const []))
  let step : List (α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) →
      (α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) ×
        List (α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) ×
        List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) ×
        List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) →
      List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) ×
        List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) :=
    fun _ p ↦
      (blockEqs L p.2.1.length p.1.1 dec ++ p.2.2.1,
        blockAb L p.2.1.length p.1 dec ++ p.2.2.2)
  have hstep : Primrec₂ step :=
    Primrec.to₂ (Primrec.pair
      (Primrec.list_append.comp
        (hEqs.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.list_append.comp
        (hAb.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  refine (Primrec.list_rec Primrec.id (Primrec.const ([], [])) hstep).of_eq fun xs ↦ ?_
  dsimp only [step]
  induction xs with
  | nil => rfl
  | cons hd tl ih => exact congrArg (fun r ↦
      (blockEqs L tl.length hd.1 dec ++ r.1, blockAb L tl.length hd dec ++ r.2)) ih

private lemma mem_zipIdx_bounds {α : Type*} {L : List α} {k : ℕ} {p : α × ℕ}
    (hp : p ∈ L.zipIdx k) : p.1 ∈ L ∧ k ≤ p.2 ∧ p.2 < k + L.length := by
  induction L generalizing k with
  | nil => simp at hp
  | cons a tl ih =>
    rw [List.zipIdx_cons, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨List.mem_cons_self, le_refl _, by simp⟩
    · obtain ⟨h1, h2, h3⟩ := ih hp'
      exact ⟨List.mem_cons_of_mem _ h1, by omega, by simp; omega⟩

private lemma sum_map_zipIdx {α : Type*} [DecidableEq α] (L : List α) (hnd : L.Nodup) (s : α)
    (hs : s ∈ L) (c : ℕ) :
    ∀ k : ℕ, ∀ f : α × ℕ → ℕ, (∀ p ∈ L.zipIdx k, f p = if p.1 = s then c else 0) →
      ((L.zipIdx k).map f).sum = c := by
  induction L with
  | nil => cases hs
  | cons a tl ih =>
    intro k f hf
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons]
    have hnd_tl := (List.nodup_cons.mp hnd).2
    have ha_not : a ∉ tl := (List.nodup_cons.mp hnd).1
    by_cases has : a = s
    · subst has
      have h0 : ((tl.zipIdx (k + 1)).map f).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro y hy
        rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
        have hp_mem : p.1 ∈ tl := (mem_zipIdx_bounds hp).1
        have hpa : p.1 ≠ a := fun heq ↦ ha_not (heq ▸ hp_mem)
        rw [hf p (List.mem_cons_of_mem _ hp), ite_eq_right (fun h ↦ absurd h hpa)]
      rw [hf (a, k) List.mem_cons_self]
      dsimp only
      simp only [ite_true, h0, add_zero]
    · have h0 : f (a, k) = 0 := by
        rw [hf (a, k) List.mem_cons_self]
        dsimp only
        rw [ite_eq_right (fun h ↦ absurd h has)]
      have hstl : s ∈ tl := (List.mem_cons.mp hs).resolve_left (Ne.symm has)
      rw [h0, zero_add]
      exact ih hnd_tl hstl (k + 1) f fun p hp ↦ hf p (List.mem_cons_of_mem _ hp)

private lemma encodeCounts_sound {α : Type*} (L : List α) (dec : DecidableEq α)
    (l : List (α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ))) (σ : ℕ → FreeMonoid α)
    (heqs : ∀ p ∈ (encodeCounts L dec l).1, wordEval σ p.1 = wordEval σ p.2)
    (hab : ∀ q ∈ (encodeCounts L dec l).2,
      abelianize (wordEval σ q.1) = abelianize (wordEval σ q.2)) :
    ∀ q ∈ l,
      letterCount q.1 (wordEval (fun v ↦ σ (2 * v)) q.2.1) =
        letterCount q.1 (wordEval (fun v ↦ σ (2 * v)) q.2.2) := by
  let _ := dec
  induction l with
  | nil => intro _ hq; cases hq
  | cons hd tl ih =>
    intro q hq
    have heqs_hd : ∀ p ∈ blockEqs L tl.length hd.1 dec, wordEval σ p.1 = wordEval σ p.2 :=
      fun p hp ↦ heqs p (List.mem_append_left _ hp)
    have hab_hd : ∀ p ∈ blockAb L tl.length hd dec,
        abelianize (wordEval σ p.1) = abelianize (wordEval σ p.2) :=
      fun p hp ↦ hab p (List.mem_append_left _ hp)
    rcases List.mem_cons.mp hq with rfl | hq_tl
    · have hCommW : σ (2 * (tl.length * (1 + 2 * L.length)) + 1) * FreeMonoid.of q.1 =
          FreeMonoid.of q.1 * σ (2 * (tl.length * (1 + 2 * L.length)) + 1) := by
        simpa [blockEqs, oddVar] using heqs_hd _ List.mem_cons_self
      obtain ⟨t, ht⟩ := (mul_of_eq_of_mul_iff q.1 _).mp hCommW
      have hOther : ∀ p ∈ L.zipIdx, p.1 ≠ q.1 →
          (∃ n₁ : ℕ, σ (2 * (tl.length * (1 + 2 * L.length) + 1 + 2 * p.2) + 1) =
            (FreeMonoid.of p.1) ^ n₁) ∧
          (∃ n₂ : ℕ, σ (2 * (tl.length * (1 + 2 * L.length) + 1 + 2 * p.2 + 1) + 1) =
            (FreeMonoid.of p.1) ^ n₂) := by
        intro p hp hpne
        have hmem1 : (oddVar (α := α) (tl.length * (1 + 2 * L.length) + 1 + 2 * p.2) *
              FreeMonoid.of (.inl p.1),
            FreeMonoid.of (.inl p.1) *
              oddVar (tl.length * (1 + 2 * L.length) + 1 + 2 * p.2)) ∈
            blockEqs L tl.length q.1 dec :=
          List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp, by simp [hpne]⟩)
        have hmem2 : (oddVar (α := α) (tl.length * (1 + 2 * L.length) + 1 + 2 * p.2 + 1) *
              FreeMonoid.of (.inl p.1),
            FreeMonoid.of (.inl p.1) *
              oddVar (tl.length * (1 + 2 * L.length) + 1 + 2 * p.2 + 1)) ∈
            blockEqs L tl.length q.1 dec :=
          List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp, by simp [hpne]⟩)
        have h1 := heqs_hd _ hmem1; have h2 := heqs_hd _ hmem2
        simp only [oddVar, wordEval_mul, wordEval_of_inr, wordEval_of_inl] at h1 h2
        exact ⟨(mul_of_eq_of_mul_iff p.1 _).mp h1, (mul_of_eq_of_mul_iff p.1 _).mp h2⟩
      have hAb1 := (abelianize_eq_iff_forall_letterCount _ _).mp
        (hab_hd _ (by dsimp only [blockAb]; exact List.mem_cons_self)) q.1
      have hAb2 := (abelianize_eq_iff_forall_letterCount _ _).mp
        (hab_hd _ (by dsimp only [blockAb]; exact List.mem_cons_of_mem _ List.mem_cons_self)) q.1
      have hzZero : ∀ (off : ℕ) (hpow : ∀ p ∈ L.zipIdx, p.1 ≠ q.1 →
            ∃ n : ℕ, σ (2 * (tl.length * (1 + 2 * L.length) + 1 + 2 * p.2 + off) + 1) =
              (FreeMonoid.of p.1) ^ n),
          letterCount q.1 (wordEval σ (L.zipIdx.map fun p ↦
            if p.1 = q.1 then 1
            else oddVar (tl.length * (1 + 2 * L.length) + 1 + 2 * p.2 + off)).prod) = 0 := by
        intro off hpow
        rw [show wordEval σ (List.prod _) = ((L.zipIdx.map fun p ↦
            if p.1 = q.1 then 1
            else oddVar (tl.length * (1 + 2 * L.length) + 1 + 2 * p.2 + off)).map
              (wordEval σ)).prod from map_list_prod _ _,
          letterCount_listProd, List.sum_eq_zero_iff]
        intro k hk
        rcases List.mem_map.mp hk with ⟨_, hk', rfl⟩
        rcases List.mem_map.mp hk' with ⟨_, hk'', rfl⟩
        rcases List.mem_map.mp hk'' with ⟨p, hp, rfl⟩
        by_cases hpe : p.1 = q.1
        · simp [hpe]
        · obtain ⟨n, hn⟩ := hpow p hp hpe
          simp only [hpe, ↓reduceIte, oddVar, wordEval_of_inr, hn, letterCount_pow,
            letterCount_of_ne hpe, mul_zero]
      simp only [shiftEvenWord, wordEval_map_sumMap, wordEval_mul, letterCount_mul] at hAb1 hAb2
      change letterCount q.1 (wordEval (fun v ↦ σ (2 * v)) q.2.1) = _ + _ at hAb1
      change letterCount q.1 (wordEval (fun v ↦ σ (2 * v)) q.2.2) = _ + _ at hAb2
      have hZ1 := hzZero 0 (fun p hp hpe ↦ (hOther p hp hpe).1)
      have hZ2 := hzZero 1 (fun p hp hpe ↦ (hOther p hp hpe).2)
      simp only [add_zero] at hZ1
      rw [hZ1] at hAb1
      rw [hZ2] at hAb2
      simp only [oddVar, wordEval_of_inr, ht, letterCount_pow, letterCount_of_self, mul_one,
        add_zero] at hAb1 hAb2
      exact hAb1.trans hAb2.symm
    · exact ih (fun p hp ↦ heqs p (List.mem_append_right _ hp))
        (fun p hp ↦ hab p (List.mem_append_right _ hp)) q hq_tl

private lemma encodeCounts_vars_lt {α : Type*} (L : List α) (dec : DecidableEq α)
    (l : List (α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ))) :
    (∀ p ∈ (encodeCounts L dec l).1,
      (∀ x ∈ p.1.toList, ∀ v, x = .inr v →
        v % 2 = 0 ∨ ∃ k < l.length * (1 + 2 * L.length), v = 2 * k + 1) ∧
      (∀ x ∈ p.2.toList, ∀ v, x = .inr v →
        v % 2 = 0 ∨ ∃ k < l.length * (1 + 2 * L.length), v = 2 * k + 1)) ∧
    (∀ p ∈ (encodeCounts L dec l).2,
      (∀ x ∈ p.1.toList, ∀ v, x = .inr v →
        v % 2 = 0 ∨ ∃ k < l.length * (1 + 2 * L.length), v = 2 * k + 1) ∧
      (∀ x ∈ p.2.toList, ∀ v, x = .inr v →
        v % 2 = 0 ∨ ∃ k < l.length * (1 + 2 * L.length), v = 2 * k + 1)) := by
  let _ := dec
  induction l with
  | nil =>
    exact ⟨fun _ h ↦ False.elim (List.not_mem_nil h),
      fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons hd tl ih =>
    let stride := 1 + 2 * L.length
    have hle : tl.length * stride ≤ (hd :: tl).length * stride :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hstride : ∀ k < stride, tl.length * stride + k < (hd :: tl).length * stride := by
      intro k hk
      rw [List.length_cons, Nat.succ_mul]
      omega
    dsimp only [stride] at hstride
    have mono : ∀ u : FreeMonoid (α ⊕ ℕ),
        (∀ x ∈ u.toList, ∀ v, x = .inr v → v % 2 = 0 ∨ ∃ k < tl.length * stride, v = 2 * k + 1) →
        (∀ x ∈ u.toList, ∀ v, x = .inr v →
          v % 2 = 0 ∨ ∃ k < (hd :: tl).length * stride, v = 2 * k + 1) :=
      fun u hu x hx v hv ↦ (hu x hx v hv).imp id fun ⟨k, hk, he⟩ ↦ ⟨k, hk.trans_le hle, he⟩
    have hcomm_vars : ∀ (k : ℕ) (hk : k < 1 + 2 * L.length) (s : α),
        (∀ x ∈ (oddVar (tl.length * stride + k) * FreeMonoid.of (Sum.inl s : α ⊕ ℕ)).toList,
          ∀ v, x = .inr v → v % 2 = 0 ∨ ∃ m < (hd :: tl).length * stride, v = 2 * m + 1) ∧
        (∀ x ∈ (FreeMonoid.of (Sum.inl s : α ⊕ ℕ) * oddVar (tl.length * stride + k)).toList,
          ∀ v, x = .inr v → v % 2 = 0 ∨ ∃ m < (hd :: tl).length * stride, v = 2 * m + 1) := by
      intro k hk s
      constructor <;> intro x hx v hv <;>
      · simp only [oddVar, toList_mul, toList_of, List.mem_append, List.mem_singleton] at hx
        rcases hx with rfl | rfl <;> cases hv
        exact Or.inr ⟨tl.length * stride + k, hstride k hk, rfl⟩
    constructor
    · intro p hp
      rcases List.mem_append.mp hp with hp_hd | hp_tl
      · simp only [blockEqs, List.mem_cons, List.mem_flatMap] at hp_hd
        rcases hp_hd with rfl | ⟨q, hq, hqm⟩
        · simpa using hcomm_vars 0 (by omega) hd.1
        · by_cases hqa : q.1 = hd.1
          · simp [hqa] at hqm
          · have hqr : q.2 < L.length := by simpa using (mem_zipIdx_bounds hq).2.2
            simp only [hqa, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl
            · simpa [Nat.add_assoc] using hcomm_vars (1 + 2 * q.2) (by omega) q.1
            · simpa [Nat.add_assoc] using hcomm_vars (1 + 2 * q.2 + 1) (by omega) q.1
      · exact ⟨mono _ (ih.1 p hp_tl).1, mono _ (ih.1 p hp_tl).2⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp_hd | hp_tl
      · simp only [blockAb, List.mem_cons, List.not_mem_nil, or_false] at hp_hd
        have hLHS : ∀ u : FreeMonoid (α ⊕ ℕ), ∀ x ∈ (shiftEvenWord u).toList, ∀ v,
            x = .inr v → v % 2 = 0 ∨ ∃ k < (hd :: tl).length * stride, v = 2 * k + 1 := by
          intro u x hx v hv
          simp only [shiftEvenWord, toList_map, List.mem_map] at hx
          rcases hx with ⟨y, _, rfl⟩
          rcases y with _ | k <;> cases hv
          exact Or.inl (Nat.mul_mod_right 2 k)
        have hRHS : ∀ off : ℕ, off ≤ 1 → ∀ x ∈ (oddVar (α := α) (tl.length * stride) *
              (L.zipIdx.map fun (q : α × ℕ) ↦ if q.1 = hd.1 then 1
                else oddVar (tl.length * stride + 1 + 2 * q.2 + off)).prod).toList,
            ∀ v, x = .inr v → v % 2 = 0 ∨ ∃ k < (hd :: tl).length * stride, v = 2 * k + 1 := by
          intro off hoff x hx v hv
          rw [toList_mul, List.mem_append] at hx
          rcases hx with hx | hprod
          · simp only [oddVar, toList_of, List.mem_singleton] at hx
            subst hx; cases hv
            exact Or.inr ⟨tl.length * stride, hstride 0 (by omega), rfl⟩
          · rw [toList_prod] at hprod
            rcases List.mem_flatten.mp hprod with ⟨_, hmem1, hmem⟩
            rcases List.mem_map.mp hmem1 with ⟨_, hmem2, rfl⟩
            rcases List.mem_map.mp hmem2 with ⟨q, hq, rfl⟩
            have hqr : q.2 < L.length := by simpa using (mem_zipIdx_bounds hq).2.2
            by_cases hqa : q.1 = hd.1
            · rw [ite_eq_left hqa] at hmem; simp at hmem
            · rw [ite_eq_right hqa] at hmem
              simp only [oddVar, toList_of, List.mem_singleton] at hmem
              subst hmem; cases hv
              exact Or.inr ⟨tl.length * stride + (1 + 2 * q.2 + off),
                hstride (1 + 2 * q.2 + off) (by omega), by dsimp only [stride]; omega⟩
        rcases hp_hd with rfl | rfl
        · exact ⟨hLHS _, hRHS 0 (by omega)⟩
        · exact ⟨hLHS _, hRHS 1 (by omega)⟩
      · exact ⟨mono _ (ih.2 p hp_tl).1, mono _ (ih.2 p hp_tl).2⟩

private lemma encodeCounts_complete {α : Type*} (L : List α) (hnd : L.Nodup)
    (hl : ∀ s : α, s ∈ L) (dec : DecidableEq α)
    (l : List (α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ))) (σ₀ : ℕ → FreeMonoid α)
    (hcnt : ∀ q ∈ l, letterCount q.1 (wordEval σ₀ q.2.1) = letterCount q.1 (wordEval σ₀ q.2.2)) :
    ∃ σ : ℕ → FreeMonoid α,
      (∀ v, σ (2 * v) = σ₀ v) ∧
      (∀ p ∈ (encodeCounts L dec l).1, wordEval σ p.1 = wordEval σ p.2) ∧
      (∀ q ∈ (encodeCounts L dec l).2,
        abelianize (wordEval σ q.1) = abelianize (wordEval σ q.2)) := by
  let _ := dec
  induction l with
  | nil =>
    refine ⟨fun v ↦ if v % 2 = 0 then σ₀ (v / 2) else 1, fun v ↦ by simp,
      fun _ h ↦ False.elim (List.not_mem_nil h), fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons hd tl ih =>
    obtain ⟨σ₁, hσ₁_even, hσ₁_eqs, hσ₁_ab⟩ :=
      ih (fun q hq ↦ hcnt q (List.mem_cons_of_mem _ hq))
    let stride := 1 + 2 * L.length
    let base := tl.length * stride
    let wVal := (FreeMonoid.of hd.1) ^ (letterCount hd.1 (wordEval σ₀ hd.2.1))
    let σ : ℕ → FreeMonoid α := fun v ↦
      if v = 2 * base + 1 then wVal
      else if (v - 1) % 2 = 0 ∧ base < (v - 1) / 2 ∧ (v - 1) / 2 < base + stride then
        let k := (v - 1) / 2 - (base + 1)
        match L[k / 2]? with
        | none => 1
        | some s' =>
          if k % 2 = 0 then (FreeMonoid.of s') ^ (letterCount s' (wordEval σ₀ hd.2.1))
          else (FreeMonoid.of s') ^ (letterCount s' (wordEval σ₀ hd.2.2))
      else σ₁ v
    have hσ_even : ∀ v, σ (2 * v) = σ₀ v := fun v ↦ by
      dsimp only [σ]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hσ₁_even v
    have hσ_old : ∀ k < base, σ (2 * k + 1) = σ₁ (2 * k + 1) := fun k hk ↦ by
      dsimp only [σ]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hσ_w : σ (2 * base + 1) = wVal := by simp [σ]
    have hσ_z : ∀ (r : ℕ) (hr : r < L.length) (off : ℕ), off ≤ 1 →
        σ (2 * (base + 1 + 2 * r + off) + 1) = (FreeMonoid.of (L[r])) ^
          (letterCount (L[r]) (wordEval σ₀ (if off = 0 then hd.2.1 else hd.2.2))) := by
      intro r hr off hoff
      have hcond : (2 * (base + 1 + 2 * r + off) + 1 - 1) % 2 = 0 ∧
          base < (2 * (base + 1 + 2 * r + off) + 1 - 1) / 2 ∧
          (2 * (base + 1 + 2 * r + off) + 1 - 1) / 2 < base + stride := by
        dsimp only [stride]; omega
      dsimp only [σ]
      rw [ite_eq_right (by omega), ite_eq_left hcond]
      have hdiv : (2 * (base + 1 + 2 * r + off) + 1 - 1) / 2 - (base + 1) = 2 * r + off := by
        omega
      have hr2 : (2 * r + off) / 2 = r := by omega
      simp only [hdiv, hr2, List.getElem?_eq_getElem hr]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hoff with rfl | rfl <;> simp
    have hword_tl : ∀ u : FreeMonoid (α ⊕ ℕ),
        (∀ x ∈ u.toList, ∀ v, x = .inr v → v % 2 = 0 ∨ ∃ k < base, v = 2 * k + 1) →
        wordEval σ u = wordEval σ₁ u := by
      intro u hu
      rw [wordEval_def, wordEval_def, FreeMonoid.lift_apply, FreeMonoid.lift_apply]
      congr 1
      exact List.map_congr_left fun x hx ↦ by
        rcases x with s | v
        · rfl
        · rcases hu _ hx v rfl with hv | ⟨k, hk, rfl⟩
          · simp only [Sum.elim_inr]; rw [show v = 2 * (v / 2) by omega, hσ_even, hσ₁_even]
          · simp only [Sum.elim_inr, hσ_old k hk]
    have htl_vars := encodeCounts_vars_lt L dec tl
    refine ⟨σ, hσ_even, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp_hd | hp_tl
      · simp only [blockEqs, List.mem_cons, List.mem_flatMap] at hp_hd
        rcases hp_hd with rfl | ⟨q, hq, hqm⟩
        · simp only [oddVar, wordEval_mul, wordEval_of_inr, wordEval_of_inl]
          rw [show tl.length * (1 + 2 * L.length) = base from rfl, hσ_w]
          exact (mul_of_eq_of_mul_iff hd.1 _).mpr ⟨_, rfl⟩
        · by_cases hqa : q.1 = hd.1
          · simp [hqa] at hqm
          · have hqr : q.2 < L.length := by simpa using (mem_zipIdx_bounds hq).2.2
            have hqget : L[q.2] = q.1 := by
              have hz := List.mem_zipIdx (by simpa using hq)
              simpa using hz.2.2.symm
            simp only [hqa, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl
            · simp only [oddVar, wordEval_mul, wordEval_of_inr, wordEval_of_inl]
              rw [show tl.length * (1 + 2 * L.length) = base from rfl,
                show 2 * (base + 1 + 2 * q.2) + 1 = 2 * (base + 1 + 2 * q.2 + 0) + 1 from rfl,
                hσ_z q.2 hqr 0 (by omega), hqget]
              exact (mul_of_eq_of_mul_iff _ _).mpr ⟨_, rfl⟩
            · simp only [oddVar, wordEval_mul, wordEval_of_inr, wordEval_of_inl]
              rw [show tl.length * (1 + 2 * L.length) = base from rfl, hσ_z q.2 hqr 1 (by omega),
                hqget]
              exact (mul_of_eq_of_mul_iff _ _).mpr ⟨_, rfl⟩
      · rw [hword_tl p.1 (htl_vars.1 p hp_tl).1, hword_tl p.2 (htl_vars.1 p hp_tl).2]
        exact hσ₁_eqs p hp_tl
    · intro q hq
      rcases List.mem_append.mp hq with hq_hd | hq_tl
      · have hcountEq := hcnt hd List.mem_cons_self
        have hev : ∀ u, wordEval (σ ∘ (2 * ·)) u = wordEval σ₀ u :=
          fun u ↦ congrArg (fun f ↦ wordEval f u) (funext hσ_even)
        have hside : ∀ off ≤ 1,
            abelianize (wordEval σ (shiftEvenWord (if off = 0 then hd.2.1 else hd.2.2))) =
              abelianize (wordEval σ (oddVar base *
                (L.zipIdx.map fun p ↦ if p.1 = hd.1 then 1
                  else oddVar (base + 1 + 2 * p.2 + off)).prod)) := by
          intro off hoff
          refine (abelianize_eq_iff_forall_letterCount _ _).mpr fun s ↦ ?_
          simp only [shiftEvenWord, wordEval_map_sumMap, hev, wordEval_mul, letterCount_mul]
          rw [show wordEval σ (List.prod _) = ((L.zipIdx.map fun p ↦
              if p.1 = hd.1 then 1 else oddVar (base + 1 + 2 * p.2 + off)).map
                (wordEval σ)).prod from map_list_prod _ _,
            letterCount_listProd, List.map_map]
          simp only [oddVar, wordEval_of_inr, hσ_w]
          by_cases hs : s = hd.1
          · subst hs
            have hsum0 : (L.zipIdx.map (fun x ↦ letterCount hd.1 (wordEval σ
                (if x.1 = hd.1 then 1 else oddVar (base + 1 + 2 * x.2 + off))))).sum = 0 := by
              rw [List.sum_eq_zero_iff]
              intro y hy
              rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
              by_cases hps : p.1 = hd.1
              · simp [hps]
              · have hpr : p.2 < L.length := by simpa using (mem_zipIdx_bounds hp).2.2
                have hpget : L[p.2] = p.1 := by
                  have hz := List.mem_zipIdx (by simpa using hp)
                  simpa using hz.2.2.symm
                simp only [hps, ↓reduceIte, oddVar, wordEval_of_inr, hσ_z p.2 hpr off hoff, hpget,
                  letterCount_pow, letterCount_of_ne hps, mul_zero]
            have hsum0' : (L.zipIdx.map ((letterCount hd.1 ∘ wordEval σ) ∘ fun p ↦
                if p.1 = hd.1 then 1
                  else of (Sum.inr (2 * (base + 1 + 2 * p.2 + off) + 1)))).sum = 0 := hsum0
            rw [List.map_map, hsum0', add_zero]
            simp only [wVal, letterCount_pow, letterCount_of_self, mul_one]
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hoff with rfl | rfl
            · simp
            · simpa using hcountEq.symm
          · have hw0 : letterCount s wVal = 0 := by
              simp only [wVal, letterCount_pow, letterCount_of_ne (Ne.symm hs), mul_zero]
            rw [hw0, zero_add, List.map_map]
            refine (sum_map_zipIdx L hnd s (hl s)
              (letterCount s (wordEval σ₀ (if off = 0 then hd.2.1 else hd.2.2))) 0
              ((letterCount s ∘ wordEval σ) ∘ fun p ↦
                if p.1 = hd.1 then 1
                  else of (Sum.inr (2 * (base + 1 + 2 * p.2 + off) + 1))) ?_).symm
            intro p hp
            have hpr : p.2 < L.length := by simpa using (mem_zipIdx_bounds hp).2.2
            have hpget : L[p.2] = p.1 := by
              have hz := List.mem_zipIdx (by simpa using hp)
              simpa using hz.2.2.symm
            dsimp only [Function.comp_def]
            by_cases hph : p.1 = hd.1
            · simp [hph, Ne.symm hs]
            · simp only [hph, ↓reduceIte, wordEval_of_inr, hσ_z p.2 hpr off hoff, hpget,
                letterCount_pow]
              by_cases hps : p.1 = s
              · simp [hps]
              · simp [hps]
        simp only [blockAb, List.mem_cons, List.not_mem_nil, or_false] at hq_hd
        rcases hq_hd with rfl | rfl
        · simpa using hside 0 (by omega)
        · simpa using hside 1 (by omega)
      · rw [hword_tl q.1 (htl_vars.2 q hq_tl).1, hword_tl q.2 (htl_vars.2 q hq_tl).2]
        exact hσ₁_ab q hq_tl

/-- Decidability of word equations with abelianization constraints implies decidability of word
equations with letter-count constraints on any finite alphabet. -/
theorem computablePred_eqSystemSatisfiableCount_of_ab {α : Type*} [Finite α] [Primcodable α]
    (h : ComputablePred (EqSystemSatisfiableAb (α := α))) :
    ComputablePred (EqSystemSatisfiableCount (α := α)) := by
  classical
  let instFin : Fintype α := Fintype.ofFinite α
  let L : List α := Finset.univ.toList
  let dec : DecidableEq α := Classical.decEq α
  let red :
      List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) ×
        List (α × FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) →
      List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) ×
        List (FreeMonoid (α ⊕ ℕ) × FreeMonoid (α ⊕ ℕ)) :=
    fun sys ↦
      let enc := encodeCounts L dec sys.2
      (sys.1.map (fun p ↦ (shiftEvenWord p.1, shiftEvenWord p.2)) ++ enc.1, enc.2)
  have hShift : Primrec (shiftEvenWord (α := α)) :=
    primrec_map (primrec_sumMap_id (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
  have hred : Primrec red :=
    Primrec.pair
      (Primrec.list_append.comp
        (Primrec.list_map Primrec.fst
          (Primrec.pair (hShift.comp (Primrec.fst.comp Primrec.snd))
            (hShift.comp (Primrec.snd.comp Primrec.snd))).to₂)
        (Primrec.fst.comp ((primrec_encodeCounts L dec).comp Primrec.snd)))
      (Primrec.snd.comp ((primrec_encodeCounts L dec).comp Primrec.snd))
  refine ComputablePred.computable_of_manyOneReducible ⟨red, hred.to_comp, fun sys ↦ ?_⟩ h
  constructor
  · rintro ⟨σ₀, heqs, hcnt⟩
    obtain ⟨σ, hσ_even, heqs_c, hab_c⟩ :=
      encodeCounts_complete L (Finset.nodup_toList _)
        (fun s ↦ Finset.mem_toList.mpr (Finset.mem_univ s)) dec sys.2 σ₀ hcnt
    refine ⟨σ, fun p hp ↦ ?_, hab_c⟩
    rcases List.mem_append.mp hp with hp_1 | hp_2
    · rcases List.mem_map.mp hp_1 with ⟨q, hq, rfl⟩
      simp only [shiftEvenWord, wordEval_map_sumMap]
      have hev : ∀ u, wordEval (σ ∘ (2 * ·)) u = wordEval σ₀ u :=
        fun u ↦ congrArg (fun f ↦ wordEval f u) (funext hσ_even)
      rw [hev, hev]
      exact heqs q hq
    · exact heqs_c p hp_2
  · rintro ⟨σ, heqs, hab⟩
    refine ⟨fun v ↦ σ (2 * v), fun p hp ↦ ?_, ?_⟩
    · have hmem : (shiftEvenWord p.1, shiftEvenWord p.2) ∈ (red sys).1 :=
        List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      simpa [shiftEvenWord, Function.comp_def] using heqs _ hmem
    · exact encodeCounts_sound L dec sys.2 σ
        (fun p hp ↦ heqs p (List.mem_append_right _ hp)) hab

/-- On any finite alphabet `α`, decidability of word equations with letter-count constraints is
equivalent to decidability of word equations with abelianization constraints. -/
theorem computablePred_eqSystemSatisfiableCount_iff_ab {α : Type*} [Finite α] [Primcodable α] :
    ComputablePred (EqSystemSatisfiableCount (α := α)) ↔
      ComputablePred (EqSystemSatisfiableAb (α := α)) :=
  ⟨computablePred_eqSystemSatisfiableAb_of_count, computablePred_eqSystemSatisfiableCount_of_ab⟩

end ConstraintEquivalence

end FreeMonoid
