module

public import PaperLib.Algebra.Semiring.AddIdempotentWord
public import PaperLib.Algebra.Semiring.AdditivelyIdempotent

/-!
# Flat Semirings, Representation Lemma, and Word Flat Semirings `S(W)`

This module develops flat additively idempotent semirings (`IsFlatSemiring`), their equivalence
with nontrivial `0`-cancellative semigroups with zero (`ofZeroCancellative`), congruence-ideal
correspondence, nilpotence, root divisibility, the coordinate-tuple representation lemma
(`AddIdempSemiring.representation_mem_variety`), and the word flat semiring construction
`FlatWordSemiring W` (`S(W)`) built over `FreeSemigroup.toList` and `FreeSemigroup.IsSubword`,
together with reversal duality and subdirect decomposition.

## Main declarations

- `IsFlatSemiring`, `AddIdempSemiring.flatZero`, `AddIdempSemiring.mul_left_cancel_of_ne_flatZero`,
  `AddIdempSemiring.mul_right_cancel_of_ne_flatZero`, `AddIdempSemiring.ofZeroCancellative`,
  `AddIdempSemiring.congruence_eq_idealCongruence`: flat semirings, `0`-cancellation, and
  congruence-ideal correspondence.
- `AddIdempSemiring.IsNilpotentOf`, `AddIdempSemiring.IsNilpotent`, `AddIdempSemiring.Divides`,
  `AddIdempSemiring.IsRoot`: nilpotence and root divisibility.
- `AddIdempSemiring.representation_mem_variety`: coordinate-tuple representation criterion for
  `A ∈ V(B)`.
- `FreeSemigroup.IsSubword`, `wordSubwords`, `FlatWordSemiring`: contiguous subwords (via
  `FreeSemigroup.toList`) and word flat semirings `S(W) = W^≤ ∪ {0}`,
  `FlatWordSemiring.mulOppositeEquiv`, `FlatWordSemiring.isFinitelyBased_reverse_iff`,
  `FlatWordSemiring.projOfSubset`, `FlatWordSemiring.subdirectEmbedding`,
  `FlatWordSemiring.variety_eq_classHSP_singletons`,
  `FlatWordSemiring.exists_isFlatSemiring_nontrivial`, and
  `FlatWordSemiring.exists_nontrivial_not_isFlatSemiring`.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Flat Semirings, `0`-Cancellation, and Congruence-Ideal Correspondence -/

/-- A *flat semiring* is a nontrivial additively idempotent semiring equipped with a
multiplicatively absorbing element `0` such that `a + b = 0` for all distinct `a, b ∈ S` (hence
`0` is also the additive top element). -/
class IsFlatSemiring (S : Type u) [AddIdempSemiring S] : Prop where
  /-- The underlying carrier is nontrivial. -/
  nontrivial : Nontrivial S
  /-- Existence of a multiplicatively absorbing element that equals `a + b` for all `a ≠ b`. -/
  exists_zero : ∃ z : S, (∀ a : S, z * a = z ∧ a * z = z) ∧
    (∀ a b : S, a ≠ b → a + b = z)

namespace AddIdempSemiring

/-- Extract the unique multiplicative zero / additive top element of a flat semiring. -/
noncomputable def flatZero (S : Type u) [AddIdempSemiring S] [h : IsFlatSemiring S] : S :=
  h.exists_zero.choose

section FlatSemiring

variable {S : Type u} [AddIdempSemiring S]

/-- `flatZero S` is left multiplicatively absorbing. -/
theorem flatZero_mul [h : IsFlatSemiring S] (a : S) : flatZero S * a = flatZero S :=
  (h.exists_zero.choose_spec.1 a).1

/-- `flatZero S` is right multiplicatively absorbing. -/
theorem mul_flatZero [h : IsFlatSemiring S] (a : S) : a * flatZero S = flatZero S :=
  (h.exists_zero.choose_spec.1 a).2

/-- The sum of any two distinct elements in a flat semiring equals `flatZero S`. -/
theorem add_eq_flatZero_of_ne [h : IsFlatSemiring S] {a b : S} (hab : a ≠ b) :
    a + b = flatZero S :=
  h.exists_zero.choose_spec.2 a b hab

/-- `flatZero S` is right additively absorbing. -/
@[simp] theorem add_flatZero [h : IsFlatSemiring S] (a : S) : a + flatZero S = flatZero S := by
  by_cases ha : a = flatZero S
  · rw [ha, add_self]
  · exact add_eq_flatZero_of_ne ha

/-- `flatZero S` is left additively absorbing. -/
@[simp] theorem flatZero_add [h : IsFlatSemiring S] (a : S) : flatZero S + a = flatZero S := by
  rw [add_comm, add_flatZero]

/-- Any left multiplicatively absorbing element of a flat semiring equals `flatZero S`. -/
theorem eq_flatZero_of_mul_absorbing [h : IsFlatSemiring S] {z : S}
    (hz : ∀ a : S, z * a = z) : z = flatZero S :=
  (hz (flatZero S)).symm.trans (mul_flatZero z)

/-- Left `0`-cancellation in a flat semiring: if `a * b = a * c` and `a * b ≠ flatZero S`,
then `b = c`. -/
theorem mul_left_cancel_of_ne_flatZero [h : IsFlatSemiring S] {a b c : S}
    (heq : a * b = a * c) (hne : a * b ≠ flatZero S) : b = c := by
  by_contra hbc
  have h1 : a * (b + c) = a * flatZero S := by rw [add_eq_flatZero_of_ne hbc]
  rw [left_distrib, ← heq, add_self, mul_flatZero] at h1
  exact hne h1

/-- Right `0`-cancellation in a flat semiring: if `a * b = c * b` and `a * b ≠ flatZero S`,
then `a = c`. -/
theorem mul_right_cancel_of_ne_flatZero [h : IsFlatSemiring S] {a b c : S}
    (heq : a * b = c * b) (hne : a * b ≠ flatZero S) : a = c := by
  by_contra hac
  have h1 : (a + c) * b = flatZero S * b := by rw [add_eq_flatZero_of_ne hac]
  rw [right_distrib, ← heq, add_self, flatZero_mul] at h1
  exact hne h1

/-- If `a + b ≠ flatZero S` in a flat semiring, then `a = b`. -/
theorem eq_of_add_ne_flatZero [IsFlatSemiring S] {a b : S} (h : a + b ≠ flatZero S) :
    a = b := by
  by_contra hab
  exact h (add_eq_flatZero_of_ne hab)

/-- If the `listSum` of a nonempty list in a flat semiring is nonzero, then every element of the
list equals that sum. -/
theorem eq_of_mem_listSum_ne_flatZero [IsFlatSemiring S] {l : List S} (hl : l ≠ [])
    (hne : listSum l hl ≠ flatZero S) {a : S} (ha : a ∈ l) :
    a = listSum l hl :=
  eq_of_add_ne_flatZero (by
    rw [natLE_iff.mp (natLE_listSum_of_mem hl ha)]
    exact hne)

/-- Any `0`-cancellative semigroup with zero becomes an ai-semiring under flat addition
`a + b := if a = b then a else 0`. -/
@[instance_reducible]
def ofZeroCancellative {α : Type u} [SemigroupWithZero α] [DecidableEq α]
    (hleft : ∀ a b c : α, a * b = a * c → a * b ≠ 0 → b = c)
    (hright : ∀ a b c : α, a * b = c * b → a * b ≠ 0 → a = c) :
    AddIdempSemiring α where
  add a b := if a = b then a else 0
  add_assoc a b c := by
    change (if (if a = b then a else (0 : α)) = c then (if a = b then a else 0) else 0) =
      (if a = (if b = c then b else 0) then a else 0)
    by_cases hab : a = b
    · subst hab
      by_cases hac : a = c
      · subst hac; simp only [↓reduceIte]
      · simp only [hac, ↓reduceIte]
        by_cases ha0 : a = 0
        · subst ha0; simp only [↓reduceIte]
        · simp only [ha0, ↓reduceIte]
    · by_cases hbc : b = c
      · subst hbc
        simp only [hab, ↓reduceIte]
        by_cases h0b : (0 : α) = b
        · subst h0b; simp only [↓reduceIte]
        · simp only [h0b, ↓reduceIte]
      · simp only [hab, hbc, ↓reduceIte]
        by_cases h0c : (0 : α) = c
        · subst h0c; simp only [↓reduceIte]
          by_cases ha0 : a = 0
          · subst ha0; simp only [↓reduceIte]
          · simp only [ha0, ↓reduceIte]
        · simp only [h0c, ↓reduceIte]
          by_cases ha0 : a = 0
          · subst ha0; simp only [↓reduceIte]
          · simp only [ha0, ↓reduceIte]
  add_comm a b := by
    change (if a = b then a else (0 : α)) = (if b = a then b else 0)
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
    · simp only [hab, Ne.symm hab, ↓reduceIte]
  add_self a := by
    change (if a = a then a else (0 : α)) = a
    simp only [↓reduceIte]
  mul := (· * ·)
  mul_assoc := mul_assoc
  left_distrib a b c := by
    change a * (if b = c then b else (0 : α)) = (if a * b = a * c then a * b else 0)
    by_cases hbc : b = c
    · subst hbc; simp only [↓reduceIte]
    · simp only [hbc, ↓reduceIte, mul_zero]
      by_cases habc : a * b = a * c
      · simp only [habc, ↓reduceIte]
        by_contra hne
        exact hbc (hleft a b c habc (habc ▸ Ne.symm hne))
      · simp only [habc, ↓reduceIte]
  right_distrib a b c := by
    change (if a = b then a else (0 : α)) * c = (if a * c = b * c then a * c else 0)
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
    · simp only [hab, ↓reduceIte, zero_mul]
      by_cases habc : a * c = b * c
      · simp only [habc, ↓reduceIte]
        by_contra hne
        exact hab (hright a c b habc (habc ▸ Ne.symm hne))
      · simp only [habc, ↓reduceIte]

/-- A nontrivial `0`-cancellative semigroup with zero equipped with `ofZeroCancellative` is a flat
semiring. -/
theorem isFlatSemiring_ofZeroCancellative {α : Type u} [SemigroupWithZero α] [DecidableEq α]
    [Nontrivial α]
    (hleft : ∀ a b c : α, a * b = a * c → a * b ≠ 0 → b = c)
    (hright : ∀ a b c : α, a * b = c * b → a * b ≠ 0 → a = c) :
    @IsFlatSemiring α (ofZeroCancellative hleft hright) :=
  let _ : AddIdempSemiring α := ofZeroCancellative hleft hright
  { nontrivial := inferInstance
    exists_zero := ⟨(0 : α), fun a ↦ ⟨@zero_mul α _ a, @mul_zero α _ a⟩,
      fun a b hab ↦ by
        change (if a = b then a else (0 : α)) = 0
        simp only [hab, ↓reduceIte]⟩ }

/-- The `flatZero` of `ofZeroCancellative` coincides with `0 : α`. -/
theorem flatZero_ofZeroCancellative {α : Type u} [SemigroupWithZero α] [DecidableEq α]
    [Nontrivial α]
    (hleft : ∀ a b c : α, a * b = a * c → a * b ≠ 0 → b = c)
    (hright : ∀ a b c : α, a * b = c * b → a * b ≠ 0 → a = c) :
    @flatZero α (ofZeroCancellative hleft hright)
      (isFlatSemiring_ofZeroCancellative hleft hright) = 0 := by
  let _ : AddIdempSemiring α := ofZeroCancellative hleft hright
  have _ : IsFlatSemiring α := isFlatSemiring_ofZeroCancellative hleft hright
  exact (eq_flatZero_of_mul_absorbing (z := (0 : α)) (fun a ↦ @zero_mul α _ a)).symm

/-- In a flat semiring, any two-sided multiplicative ideal containing `flatZero S` is an
ideal-filter. -/
theorem isIdealFilter_of_mulIdeal [IsFlatSemiring S] {J : Set S}
    (hzero : flatZero S ∈ J)
    (hleft : ∀ a : S, ∀ b ∈ J, a * b ∈ J)
    (hright : ∀ a ∈ J, ∀ b : S, a * b ∈ J) :
    IsIdealFilter J where
  nonempty := ⟨flatZero S, hzero⟩
  mul_mem_left := hleft
  mul_mem_right := hright
  add_mem_right a ha b := by
    by_cases hab : a = b
    · rw [← hab, add_self]; exact ha
    · rw [add_eq_flatZero_of_ne hab]; exact hzero

/-- Every congruence on a flat semiring coincides with `idealCongruence` for its `0`-class. -/
theorem congruence_eq_idealCongruence [IsFlatSemiring S]
    (c : addIdempSemiring.Congruence S) :
    ∃ (J : Set S) (hJ : IsIdealFilter J),
      J = {a : S | c a (flatZero S)} ∧ c = idealCongruence hJ := by
  let J : Set S := {a : S | c a (flatZero S)}
  have hJ : IsIdealFilter J := isIdealFilter_of_mulIdeal (c.refl _)
    (fun a b hb ↦ by
      have h1 : c (a * b) (a * flatZero S) :=
        c.fun_equiv' addIdempMulFunc
          (x := ![a, b]) (y := ![a, flatZero S])
          (fun i ↦ by fin_cases i <;> [exact c.refl a; exact hb])
      rwa [mul_flatZero] at h1)
    (fun a ha b ↦ by
      have h1 : c (a * b) (flatZero S * b) :=
        c.fun_equiv' addIdempMulFunc
          (x := ![a, b]) (y := ![flatZero S, b])
          (fun i ↦ by fin_cases i <;> [exact ha; exact c.refl b])
      rwa [flatZero_mul] at h1)
  refine ⟨J, hJ, rfl, ?_⟩
  cases c with
  | mk r hfun =>
    congr 1
    ext a b
    constructor
    · intro hab
      by_cases h : a = b
      · exact Or.inl h
      · have ha0 : r a (flatZero S) := by
          have h1 : r (a + a) (a + b) :=
            hfun addIdempAddFunc
              (x := ![a, a]) (y := ![a, b])
              (fun i ↦ by fin_cases i <;> [exact r.refl a; exact hab])
          rwa [add_self, add_eq_flatZero_of_ne h] at h1
        exact Or.inr ⟨ha0, r.trans (r.symm hab) ha0⟩
    · rintro (rfl | ⟨ha, hb⟩)
      · exact r.refl a
      · exact r.trans ha (r.symm hb)

/-- A flat semiring `T` is *`k`-nilpotent* (`k ≥ 1`) if every product of `k` elements equals
`flatZero T`. -/
def IsNilpotentOf (T : Type u) [AddIdempSemiring T] [IsFlatSemiring T] (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ (l : List T) (hl : l ≠ []), l.length = k → listProd l hl = flatZero T

/-- Definitional equality for `IsNilpotentOf`. -/
theorem isNilpotentOf_def (T : Type u) [AddIdempSemiring T] [IsFlatSemiring T] (k : ℕ) :
    IsNilpotentOf T k =
      (1 ≤ k ∧ ∀ (l : List T) (hl : l ≠ []), l.length = k → listProd l hl = flatZero T) := rfl

/-- A flat semiring is *nilpotent* if it is `k`-nilpotent for some `k ≥ 1`. -/
def IsNilpotent (T : Type u) [AddIdempSemiring T] [IsFlatSemiring T] : Prop :=
  ∃ k : ℕ, IsNilpotentOf T k

/-- Definitional equality for `IsNilpotent`. -/
theorem isNilpotent_def (T : Type u) [AddIdempSemiring T] [IsFlatSemiring T] :
    IsNilpotent T = ∃ k : ℕ, IsNilpotentOf T k := rfl

/-- In a `k`-nilpotent flat semiring, every product of at least `k` elements equals `flatZero S`. -/
theorem listProd_eq_flatZero_of_le_length [IsFlatSemiring S] {k : ℕ}
    (hk : IsNilpotentOf S k) {l : List S} (hl : l ≠ []) (hlen : k ≤ l.length) :
    listProd l hl = flatZero S := by
  have hk1 : 1 ≤ k := hk.1
  have htake_ne : l.take k ≠ [] := by
    intro h
    have h0 : (l.take k).length = 0 := by rw [h]; rfl
    rw [List.length_take, min_eq_left hlen] at h0
    omega
  have htake_len : (l.take k).length = k := by rw [List.length_take, min_eq_left hlen]
  have hsplit : l.take k ++ l.drop k = l := List.take_append_drop k l
  by_cases hdrop : l.drop k = []
  · have heq : l.take k = l := by simpa [hdrop] using hsplit
    exact hk.2 l hl (by rw [← heq, htake_len])
  · calc listProd l hl
        = listProd (l.take k ++ l.drop k) (List.append_ne_nil_of_left_ne_nil htake_ne _) :=
          listProd_eq_of_eq hsplit.symm _ _
      _ = listProd (l.take k) htake_ne * listProd (l.drop k) hdrop :=
          listProd_append _ _ htake_ne hdrop
      _ = flatZero S * listProd (l.drop k) hdrop := by rw [hk.2 _ htake_ne htake_len]
      _ = flatZero S := flatZero_mul _

/-- In an ai-semiring, `s` *divides* `ω` if `ω = s`, `ω = x * s`, `ω = s * y`, or
`ω = x * s * y` for some `x, y ∈ S`. -/
def Divides (s ω : S) : Prop :=
  s = ω ∨ (∃ x : S, x * s = ω) ∨ (∃ y : S, s * y = ω) ∨ (∃ x y : S, x * s * y = ω)

/-- Definitional equality for `Divides`. -/
theorem divides_def (s ω : S) :
    Divides s ω = (s = ω ∨ (∃ x : S, x * s = ω) ∨ (∃ y : S, s * y = ω) ∨
      (∃ x y : S, x * s * y = ω)) := rfl

/-- A nonzero element `ω` of a flat semiring `S` is a *root* if every nonzero element
divides `ω`. -/
def IsRoot [IsFlatSemiring S] (ω : S) : Prop :=
  ω ≠ flatZero S ∧ ∀ s : S, s ≠ flatZero S → Divides s ω

/-- Definitional equality for `IsRoot`. -/
theorem isRoot_def [IsFlatSemiring S] (ω : S) :
    IsRoot ω = (ω ≠ flatZero S ∧ ∀ s : S, s ≠ flatZero S → Divides s ω) := rfl

end FlatSemiring

/-! ### Coordinate-Tuple Representation Lemma -/

section Representation

private lemma list_append_map_ne_nil {α β : Type*} (f : α → β) {l₁ l₂ : List α} (hl₁ : l₁ ≠ []) :
    (l₁ ++ l₂).map f ≠ [] :=
  List.map_eq_nil_iff.not.mpr (List.append_ne_nil_of_left_ne_nil hl₁ l₂)

/-- **Representation lemma**: Let `A` and `B` be flat semirings, let `ω` be
a root of `A`, and let `I` be a nonempty index set. Suppose `E : {s : A // s ≠ flatZero A} → I → B`
is injective, has no zero coordinate, preserves nonzero binary products, and reflects `ω` on
arbitrary finite nonempty products. Then `bundled A ∈ variety B`. -/
theorem representation_mem_variety
    {A : Type u} [AddIdempSemiring A] [IsFlatSemiring A]
    {B : Type u} [AddIdempSemiring B] [IsFlatSemiring B]
    {I : Type u} [Nonempty I]
    {ω : A} (hω : IsRoot ω)
    (E : {s : A // s ≠ flatZero A} → (I → B))
    (hinj : Function.Injective E)
    (hnonzero : ∀ (s : {s : A // s ≠ flatZero A}) (i : I), E s i ≠ flatZero B)
    (hmul : ∀ (s t : {s : A // s ≠ flatZero A}) (hst : s.val * t.val ≠ flatZero A),
      E s * E t = E ⟨s.val * t.val, hst⟩)
    (hroot : ∀ (l : List {s : A // s ≠ flatZero A}) (hl : l ≠ []),
      listProd (l.map E) (List.map_eq_nil_iff.not.mpr hl) = E ⟨ω, hω.1⟩ →
        listProd (l.map Subtype.val) (List.map_eq_nil_iff.not.mpr hl) = ω) :
    bundled A ∈ variety B := by
  classical
  have hprod_nz : ∀ (l : List {s : A // s ≠ flatZero A}) (hl : l ≠ [])
      (hne : listProd (l.map Subtype.val) (List.map_eq_nil_iff.not.mpr hl) ≠ flatZero A),
      listProd (l.map E) (List.map_eq_nil_iff.not.mpr hl) =
        E ⟨listProd (l.map Subtype.val) (List.map_eq_nil_iff.not.mpr hl), hne⟩ := by
    intro l
    induction l with
    | nil => intro hl; exact (hl rfl).elim
    | cons x t ih =>
      cases t with
      | nil => intro _ _; simp
      | cons y t' =>
        intro _ hne
        have htail_ne : listProd ((y :: t').map Subtype.val)
            (List.map_eq_nil_iff.not.mpr (List.cons_ne_nil y t')) ≠ flatZero A := by
          intro hz
          apply hne
          change x.val * listProd ((y :: t').map Subtype.val) _ = flatZero A
          rw [hz, mul_flatZero]
        have hih := ih (List.cons_ne_nil y t') htail_ne
        change E x * listProd ((y :: t').map E) _ = _
        rw [hih]
        exact hmul x ⟨listProd ((y :: t').map Subtype.val) _, htail_ne⟩ hne
  have hprod_zero_ne : ∀ (l : List {s : A // s ≠ flatZero A}) (hl : l ≠ []),
      listProd (l.map Subtype.val) (List.map_eq_nil_iff.not.mpr hl) = flatZero A →
      ∀ s : {s : A // s ≠ flatZero A},
        listProd (l.map E) (List.map_eq_nil_iff.not.mpr hl) ≠ E s := by
    intro l hl hz s heq
    rcases hω.2 s.val s.property with hsw | ⟨x, hxs⟩ | ⟨y, hsy⟩ | ⟨x, y, hxsy⟩
    · have heq' : listProd (l.map E) (List.map_eq_nil_iff.not.mpr hl) = E ⟨ω, hω.1⟩ := by
        rw [heq]; congr 1; exact Subtype.ext hsw
      exact hω.1 ((hroot l hl heq').symm.trans hz)
    · have hx : x ≠ flatZero A := fun hx0 ↦ hω.1 (by rw [← hxs, hx0, flatZero_mul])
      let l' : List {s : A // s ≠ flatZero A} := ⟨x, hx⟩ :: l
      have hprod' : listProd (l'.map E) (List.map_eq_nil_iff.not.mpr (List.cons_ne_nil _ _)) =
          E ⟨ω, hω.1⟩ := by
        have h1 : listProd (l'.map E) (List.map_eq_nil_iff.not.mpr (List.cons_ne_nil _ _)) =
            E ⟨x, hx⟩ * listProd (l.map E) (List.map_eq_nil_iff.not.mpr hl) := by
          cases l with
          | nil => exact (hl rfl).elim
          | cons a t => rfl
        rw [h1, heq, hmul ⟨x, hx⟩ s (hxs.symm ▸ hω.1)]
        congr 1; exact Subtype.ext hxs
      have hsrc' : listProd (l'.map Subtype.val)
          (List.map_eq_nil_iff.not.mpr (List.cons_ne_nil _ _)) = flatZero A := by
        have h1 : listProd (l'.map Subtype.val)
            (List.map_eq_nil_iff.not.mpr (List.cons_ne_nil _ _)) =
            x * listProd (l.map Subtype.val) (List.map_eq_nil_iff.not.mpr hl) := by
          cases l with
          | nil => exact (hl rfl).elim
          | cons a t => rfl
        rw [h1, hz, mul_flatZero]
      exact hω.1 ((hroot l' (List.cons_ne_nil _ _) hprod').symm.trans hsrc')
    · have hy : y ≠ flatZero A := fun hy0 ↦ hω.1 (by rw [← hsy, hy0, mul_flatZero])
      let l' : List {s : A // s ≠ flatZero A} := l ++ [⟨y, hy⟩]
      have hl' : l' ≠ [] := List.append_ne_nil_of_left_ne_nil hl _
      have hprod' : listProd (l'.map E) (List.map_eq_nil_iff.not.mpr hl') = E ⟨ω, hω.1⟩ := by
        calc listProd (l'.map E) (List.map_eq_nil_iff.not.mpr hl')
            = listProd (l.map E ++ [E ⟨y, hy⟩])
                (List.append_ne_nil_of_left_ne_nil (List.map_eq_nil_iff.not.mpr hl) _) :=
              listProd_eq_of_eq List.map_append _ _
          _ = listProd (l.map E) (List.map_eq_nil_iff.not.mpr hl) * E ⟨y, hy⟩ :=
              listProd_append _ _ (List.map_eq_nil_iff.not.mpr hl) (List.cons_ne_nil _ _)
          _ = E s * E ⟨y, hy⟩ := by rw [heq]
          _ = E ⟨ω, hω.1⟩ := by
              rw [hmul s ⟨y, hy⟩ (hsy.symm ▸ hω.1)]; congr 1; exact Subtype.ext hsy
      have hsrc' : listProd (l'.map Subtype.val) (List.map_eq_nil_iff.not.mpr hl') =
          flatZero A := by
        calc listProd (l'.map Subtype.val) (List.map_eq_nil_iff.not.mpr hl')
            = listProd (l.map Subtype.val ++ [y])
                (List.append_ne_nil_of_left_ne_nil (List.map_eq_nil_iff.not.mpr hl) _) :=
              listProd_eq_of_eq List.map_append _ _
          _ = listProd (l.map Subtype.val) (List.map_eq_nil_iff.not.mpr hl) * y :=
              listProd_append _ _ (List.map_eq_nil_iff.not.mpr hl) (List.cons_ne_nil _ _)
          _ = flatZero A := by rw [hz, flatZero_mul]
      exact hω.1 ((hroot l' hl' hprod').symm.trans hsrc')
    · have hx : x ≠ flatZero A := fun hx0 ↦ hω.1 (by rw [← hxsy, hx0, flatZero_mul, flatZero_mul])
      have hy : y ≠ flatZero A := fun hy0 ↦ hω.1 (by rw [← hxsy, hy0, mul_flatZero])
      have hxs_ne : x * s.val ≠ flatZero A := fun h0 ↦ hω.1 (by rw [← hxsy, h0, flatZero_mul])
      let lmid : List {s : A // s ≠ flatZero A} := l ++ [⟨y, hy⟩]
      have hlmid : lmid ≠ [] := List.append_ne_nil_of_left_ne_nil hl _
      let l' : List {s : A // s ≠ flatZero A} := ⟨x, hx⟩ :: lmid
      have hmidE : listProd (lmid.map E) (List.map_eq_nil_iff.not.mpr hlmid) = E s * E ⟨y, hy⟩ := by
        calc listProd (lmid.map E) (List.map_eq_nil_iff.not.mpr hlmid)
            = listProd (l.map E ++ [E ⟨y, hy⟩])
                (List.append_ne_nil_of_left_ne_nil (List.map_eq_nil_iff.not.mpr hl) _) :=
              listProd_eq_of_eq List.map_append _ _
          _ = listProd (l.map E) (List.map_eq_nil_iff.not.mpr hl) * E ⟨y, hy⟩ :=
              listProd_append _ _ (List.map_eq_nil_iff.not.mpr hl) (List.cons_ne_nil _ _)
          _ = E s * E ⟨y, hy⟩ := by rw [heq]
      have hprod' : listProd (l'.map E) (List.map_eq_nil_iff.not.mpr (List.cons_ne_nil _ _)) =
          E ⟨ω, hω.1⟩ := by
        have h1 : listProd (l'.map E) (List.map_eq_nil_iff.not.mpr (List.cons_ne_nil _ _)) =
            E ⟨x, hx⟩ * listProd (lmid.map E) (List.map_eq_nil_iff.not.mpr hlmid) := by
          cases l with
          | nil => exact (hl rfl).elim
          | cons a t => rfl
        rw [h1, hmidE, ← mul_assoc, hmul ⟨x, hx⟩ s hxs_ne,
          hmul ⟨x * s.val, hxs_ne⟩ ⟨y, hy⟩ (hxsy.symm ▸ hω.1)]
        congr 1; exact Subtype.ext hxsy
      have hmidS : listProd (lmid.map Subtype.val) (List.map_eq_nil_iff.not.mpr hlmid) =
          flatZero A := by
        calc listProd (lmid.map Subtype.val) (List.map_eq_nil_iff.not.mpr hlmid)
            = listProd (l.map Subtype.val ++ [y])
                (List.append_ne_nil_of_left_ne_nil (List.map_eq_nil_iff.not.mpr hl) _) :=
              listProd_eq_of_eq List.map_append _ _
          _ = listProd (l.map Subtype.val) (List.map_eq_nil_iff.not.mpr hl) * y :=
              listProd_append _ _ (List.map_eq_nil_iff.not.mpr hl) (List.cons_ne_nil _ _)
          _ = flatZero A := by rw [hz, flatZero_mul]
      have hsrc' : listProd (l'.map Subtype.val)
          (List.map_eq_nil_iff.not.mpr (List.cons_ne_nil _ _)) = flatZero A := by
        have h1 : listProd (l'.map Subtype.val)
            (List.map_eq_nil_iff.not.mpr (List.cons_ne_nil _ _)) =
            x * listProd (lmid.map Subtype.val) (List.map_eq_nil_iff.not.mpr hlmid) := by
          cases l with
          | nil => exact (hl rfl).elim
          | cons a t => rfl
        rw [h1, hmidS, mul_flatZero]
      exact hω.1 ((hroot l' (List.cons_ne_nil _ _) hprod').symm.trans hsrc')
  let z0 : I → B := fun _ ↦ flatZero B
  have hz0_ne : ∀ s : {s : A // s ≠ flatZero A}, z0 ≠ E s := fun s h ↦
    hnonzero s (Classical.arbitrary I) (congrFun h.symm (Classical.arbitrary I))
  let gens : Set (I → B) := Set.range E ∪ {z0}
  let D : addIdempSemiring.Substructure (I → B) := Substructure.closure addIdempSemiring gens
  let IsMonomial (x : I → B) : Prop :=
    x = z0 ∨ ∃ (l : List {s : A // s ≠ flatZero A}) (hl : l ≠ []),
      x = listProd (l.map E) (List.map_eq_nil_iff.not.mpr hl)
  let SumMon : Set (I → B) :=
    {x | ∃ (ms : List (I → B)) (hms : ms ≠ []), (∀ m ∈ ms, IsMonomial m) ∧ x = listSum ms hms}
  have hmon_mul : ∀ {x y : I → B}, IsMonomial x → IsMonomial y → IsMonomial (x * y) := by
    intro x y hx hy
    rcases hx with rfl | ⟨l₁, hl₁, rfl⟩
    · left; funext i; exact flatZero_mul (y i)
    · rcases hy with rfl | ⟨l₂, hl₂, rfl⟩
      · left; funext i; exact mul_flatZero _
      · right
        refine ⟨l₁ ++ l₂, List.append_ne_nil_of_left_ne_nil hl₁ l₂, ?_⟩
        calc listProd (l₁.map E) (List.map_eq_nil_iff.not.mpr hl₁) *
              listProd (l₂.map E) (List.map_eq_nil_iff.not.mpr hl₂)
            = listProd (l₁.map E ++ l₂.map E)
                (List.append_ne_nil_of_left_ne_nil (List.map_eq_nil_iff.not.mpr hl₁) _) :=
              (listProd_append _ _ (List.map_eq_nil_iff.not.mpr hl₁)
                (List.map_eq_nil_iff.not.mpr hl₂)).symm
          _ = listProd ((l₁ ++ l₂).map E) (list_append_map_ne_nil E hl₁) :=
              listProd_eq_of_eq List.map_append.symm _ _
  have hD_sub : (D : Set (I → B)) ⊆ SumMon := by
    let Ssub : addIdempSemiring.Substructure (I → B) :=
      { carrier := SumMon
        fun_mem := fun {_} f xs hx ↦ by
          cases f with
          | add =>
            obtain ⟨ms₁, hms₁, hm₁, h1⟩ := hx 0
            obtain ⟨ms₂, hms₂, hm₂, h2⟩ := hx 1
            refine ⟨ms₁ ++ ms₂, List.append_ne_nil_of_left_ne_nil hms₁ ms₂, ?_, ?_⟩
            · intro m hm
              rcases List.mem_append.mp hm with hm | hm
              · exact hm₁ m hm
              · exact hm₂ m hm
            · change xs 0 + xs 1 = _
              rw [h1, h2, listSum_append ms₁ ms₂ hms₁ hms₂]
          | mul =>
            obtain ⟨ms₁, hms₁, hm₁, h1⟩ := hx 0
            obtain ⟨ms₂, hms₂, hm₂, h2⟩ := hx 1
            change xs 0 * xs 1 ∈ SumMon
            rw [h1, h2]
            have hmul_sum : ∀ (l₁ : List (I → B)) (hl₁ : l₁ ≠ []),
                (∀ m ∈ l₁, IsMonomial m) →
                listSum l₁ hl₁ * listSum ms₂ hms₂ ∈ SumMon := by
              intro l₁
              induction l₁ with
              | nil => intro h; exact (h rfl).elim
              | cons m t ih =>
                intro _ hmt
                have hm_mul : m * listSum ms₂ hms₂ ∈ SumMon := by
                  refine ⟨ms₂.map (m * ·), List.map_eq_nil_iff.not.mpr hms₂, ?_,
                    mul_listSum m ms₂ hms₂⟩
                  intro y hy
                  rcases List.mem_map.mp hy with ⟨m₂, hm₂', rfl⟩
                  exact hmon_mul (hmt m List.mem_cons_self) (hm₂ m₂ hm₂')
                cases t with
                | nil => simpa using hm_mul
                | cons m' t' =>
                  rw [listSum_cons_cons, right_distrib]
                  obtain ⟨a₁, ha₁, hma₁, heq₁⟩ := hm_mul
                  obtain ⟨a₂, ha₂, hma₂, heq₂⟩ := ih (List.cons_ne_nil m' t')
                    (fun x hx ↦ hmt x (List.mem_cons_of_mem m hx))
                  refine ⟨a₁ ++ a₂, List.append_ne_nil_of_left_ne_nil ha₁ a₂, ?_, ?_⟩
                  · intro z hz
                    rcases List.mem_append.mp hz with hz | hz
                    · exact hma₁ z hz
                    · exact hma₂ z hz
                  · rw [heq₁, heq₂, listSum_append a₁ a₂ ha₁ ha₂]
            exact hmul_sum ms₁ hms₁ hm₁ }
    have hgens : gens ⊆ (Ssub : Set (I → B)) := by
      rintro x (⟨s, rfl⟩ | rfl)
      · exact ⟨[E s], List.cons_ne_nil _ _, fun m hm ↦ by
          rw [List.mem_singleton.mp hm]; exact Or.inr ⟨[s], List.cons_ne_nil _ _, by simp⟩, rfl⟩
      · exact ⟨[z0], List.cons_ne_nil _ _, fun m hm ↦ by
          rw [List.mem_singleton.mp hm]; exact Or.inl rfl, rfl⟩
    exact Substructure.closure_le.mpr hgens
  have hD_add : ∀ x y : D, x.val + y.val ∈ D := fun x y ↦
    D.fun_mem addIdempAddFunc ![x.val, y.val]
        (fun i ↦ by fin_cases i <;> [exact x.property; exact y.property])
  have hD_mul : ∀ x y : D, x.val * y.val ∈ D := fun x y ↦
    D.fun_mem addIdempMulFunc ![x.val, y.val]
        (fun i ↦ by fin_cases i <;> [exact x.property; exact y.property])
  let _ : AddIdempSemiring D :=
    { add := fun x y ↦ ⟨x.val + y.val, hD_add x y⟩
      add_assoc := fun x y z ↦ Subtype.ext (add_assoc x.val y.val z.val)
      add_comm := fun x y ↦ Subtype.ext (add_comm x.val y.val)
      add_self := fun x ↦ Subtype.ext (add_self x.val)
      mul := fun x y ↦ ⟨x.val * y.val, hD_mul x y⟩
      mul_assoc := fun x y z ↦ Subtype.ext (mul_assoc x.val y.val z.val)
      left_distrib := fun x y z ↦ Subtype.ext (left_distrib x.val y.val z.val)
      right_distrib := fun x y z ↦ Subtype.ext (right_distrib x.val y.val z.val) }
  have hE_mem : ∀ s : {s : A // s ≠ flatZero A}, E s ∈ D := fun s ↦
    Substructure.subset_closure (Or.inl ⟨s, rfl⟩)
  have hz0_mem : z0 ∈ D := Substructure.subset_closure (Or.inr rfl)
  let J : Set D := {x : D | ∀ s : {s : A // s ≠ flatZero A}, x.val ≠ E s}
  have hcoord_eval : ∀ (ms : List (I → B)) (hms : ms ≠ []) (i : I),
      listSum ms hms i = listSum (ms.map (fun f ↦ f i)) (List.map_eq_nil_iff.not.mpr hms) := by
    intro ms
    induction ms with
    | nil => intro h; exact (h rfl).elim
    | cons a t ih =>
      cases t with
      | nil => intro _ _; rfl
      | cons b t' =>
        intro _ i
        change a i + listSum (b :: t') _ i = a i + listSum ((b :: t').map (fun f ↦ f i)) _
        rw [ih (List.cons_ne_nil b t') i]
  have hsum_eq_E : ∀ {ms : List (I → B)} {hms : ms ≠ []} {s : {s : A // s ≠ flatZero A}},
      listSum ms hms = E s → ∀ m ∈ ms, m = E s := by
    intro ms hms s hsum m hm
    funext i
    have hci : listSum (ms.map (fun f ↦ f i)) (List.map_eq_nil_iff.not.mpr hms) = E s i := by
      rw [← hcoord_eval ms hms i, hsum]
    have hne : listSum (ms.map (fun f ↦ f i)) (List.map_eq_nil_iff.not.mpr hms) ≠ flatZero B :=
      hci.symm ▸ hnonzero s i
    exact (eq_of_mem_listSum_ne_flatZero (List.map_eq_nil_iff.not.mpr hms) hne
      (List.mem_map_of_mem (f := fun f : I → B ↦ f i) hm)).trans hci
  have hJ_char : ∀ x : D, x ∈ J →
      (∃ i : I, x.val i = flatZero B) ∨
      (∃ (l : List {s : A // s ≠ flatZero A}) (hl : l ≠ []),
        listProd (l.map Subtype.val) (List.map_eq_nil_iff.not.mpr hl) = flatZero A ∧
        x.val = listProd (l.map E) (List.map_eq_nil_iff.not.mpr hl)) := by
    intro x hxJ
    by_cases hzc : ∃ i : I, x.val i = flatZero B
    · exact Or.inl hzc
    · push Not at hzc
      obtain ⟨ms, hms, hmon, hsum⟩ := hD_sub x.property
      have halleq : ∀ m ∈ ms, m = x.val := by
        intro m hm
        funext i
        have hne :
            listSum (ms.map (fun f ↦ f i)) (List.map_eq_nil_iff.not.mpr hms) ≠ flatZero B := by
          rw [← hcoord_eval ms hms i, ← hsum]; exact hzc i
        have hmi := eq_of_mem_listSum_ne_flatZero (List.map_eq_nil_iff.not.mpr hms) hne
          (List.mem_map_of_mem (f := fun f : I → B ↦ f i) hm)
        rw [hmi, ← hcoord_eval ms hms i, ← hsum]
      obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil ms hms
      have hmx : m = x.val := halleq m hm
      rcases hmon m hm with rfl | ⟨l, hl, hml⟩
      · exfalso; exact hzc (Classical.arbitrary I) (congrFun hmx.symm (Classical.arbitrary I))
      · right
        refine ⟨l, hl, ?_, hmx.symm.trans hml⟩
        by_contra hne
        exact hxJ ⟨listProd (l.map Subtype.val) (List.map_eq_nil_iff.not.mpr hl), hne⟩
          ((hmx.symm.trans hml).trans (hprod_nz l hl hne))
  have hJ_filter : IsIdealFilter J :=
    { nonempty := ⟨⟨z0, hz0_mem⟩, hz0_ne⟩
      mul_mem_left := fun a b hb s heq ↦ by
        rcases hJ_char b hb with ⟨i, hi⟩ | ⟨l₂, hl₂, hz₂, hb₂⟩
        · have h1 : (a.val * b.val) i = flatZero B := by
            change a.val i * b.val i = flatZero B; rw [hi, mul_flatZero]
          exact hnonzero s i (h1 ▸ congrFun heq.symm i)
        · obtain ⟨ms, hms, hmon, hasum⟩ := hD_sub a.property
          have heq' : listSum (ms.map (· * b.val)) (List.map_eq_nil_iff.not.mpr hms) = E s := by
            rw [← listSum_mul ms hms b.val, ← hasum]; exact heq
          obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil ms hms
          have hmb : m * b.val = E s :=
            hsum_eq_E heq' (m * b.val) (List.mem_map_of_mem hm)
          rcases hmon m hm with rfl | ⟨l₁, hl₁, rfl⟩
          · exact hnonzero s (Classical.arbitrary I) (by
              have := congrFun hmb (Classical.arbitrary I)
              simpa [z0, flatZero_mul] using this.symm)
          · have hcat : listProd ((l₁ ++ l₂).map E) (list_append_map_ne_nil E hl₁) = E s := by
              calc listProd ((l₁ ++ l₂).map E) (list_append_map_ne_nil E hl₁)
                  = listProd (l₁.map E ++ l₂.map E)
                      (List.append_ne_nil_of_left_ne_nil (List.map_eq_nil_iff.not.mpr hl₁) _) :=
                    listProd_eq_of_eq List.map_append _ _
                _ = listProd (l₁.map E) (List.map_eq_nil_iff.not.mpr hl₁) *
                    listProd (l₂.map E) (List.map_eq_nil_iff.not.mpr hl₂) :=
                    listProd_append _ _ (List.map_eq_nil_iff.not.mpr hl₁)
                      (List.map_eq_nil_iff.not.mpr hl₂)
                _ = E s := by rw [← hb₂, hmb]
            have hsrc0 : listProd ((l₁ ++ l₂).map Subtype.val)
                (list_append_map_ne_nil Subtype.val hl₁) = flatZero A := by
              calc listProd ((l₁ ++ l₂).map Subtype.val) (list_append_map_ne_nil Subtype.val hl₁)
                  = listProd (l₁.map Subtype.val ++ l₂.map Subtype.val)
                      (List.append_ne_nil_of_left_ne_nil (List.map_eq_nil_iff.not.mpr hl₁) _) :=
                    listProd_eq_of_eq List.map_append _ _
                _ = listProd (l₁.map Subtype.val) (List.map_eq_nil_iff.not.mpr hl₁) *
                    listProd (l₂.map Subtype.val) (List.map_eq_nil_iff.not.mpr hl₂) :=
                    listProd_append _ _ (List.map_eq_nil_iff.not.mpr hl₁)
                      (List.map_eq_nil_iff.not.mpr hl₂)
                _ = flatZero A := by rw [hz₂, mul_flatZero]
            exact hprod_zero_ne (l₁ ++ l₂) (List.append_ne_nil_of_left_ne_nil hl₁ l₂) hsrc0 s hcat
      mul_mem_right := fun a ha b s heq ↦ by
        rcases hJ_char a ha with ⟨i, hi⟩ | ⟨l₁, hl₁, hz₁, ha₁⟩
        · have h1 : (a.val * b.val) i = flatZero B := by
            change a.val i * b.val i = flatZero B; rw [hi, flatZero_mul]
          exact hnonzero s i (h1 ▸ congrFun heq.symm i)
        · obtain ⟨ms, hms, hmon, hbsum⟩ := hD_sub b.property
          have heq' : listSum (ms.map (a.val * ·)) (List.map_eq_nil_iff.not.mpr hms) = E s := by
            rw [← mul_listSum a.val ms hms, ← hbsum]; exact heq
          obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil ms hms
          have ham : a.val * m = E s :=
            hsum_eq_E heq' (a.val * m) (List.mem_map_of_mem hm)
          rcases hmon m hm with rfl | ⟨l₂, hl₂, rfl⟩
          · exact hnonzero s (Classical.arbitrary I) (by
              have := congrFun ham (Classical.arbitrary I)
              simpa [z0, mul_flatZero] using this.symm)
          · have hcat : listProd ((l₁ ++ l₂).map E) (list_append_map_ne_nil E hl₁) = E s := by
              calc listProd ((l₁ ++ l₂).map E) (list_append_map_ne_nil E hl₁)
                  = listProd (l₁.map E ++ l₂.map E)
                      (List.append_ne_nil_of_left_ne_nil (List.map_eq_nil_iff.not.mpr hl₁) _) :=
                    listProd_eq_of_eq List.map_append _ _
                _ = listProd (l₁.map E) (List.map_eq_nil_iff.not.mpr hl₁) *
                    listProd (l₂.map E) (List.map_eq_nil_iff.not.mpr hl₂) :=
                    listProd_append _ _ (List.map_eq_nil_iff.not.mpr hl₁)
                      (List.map_eq_nil_iff.not.mpr hl₂)
                _ = E s := by rw [← ha₁, ham]
            have hsrc0 : listProd ((l₁ ++ l₂).map Subtype.val)
                (list_append_map_ne_nil Subtype.val hl₁) = flatZero A := by
              calc listProd ((l₁ ++ l₂).map Subtype.val) (list_append_map_ne_nil Subtype.val hl₁)
                  = listProd (l₁.map Subtype.val ++ l₂.map Subtype.val)
                      (List.append_ne_nil_of_left_ne_nil (List.map_eq_nil_iff.not.mpr hl₁) _) :=
                    listProd_eq_of_eq List.map_append _ _
                _ = listProd (l₁.map Subtype.val) (List.map_eq_nil_iff.not.mpr hl₁) *
                    listProd (l₂.map Subtype.val) (List.map_eq_nil_iff.not.mpr hl₂) :=
                    listProd_append _ _ (List.map_eq_nil_iff.not.mpr hl₁)
                      (List.map_eq_nil_iff.not.mpr hl₂)
                _ = flatZero A := by rw [hz₁, flatZero_mul]
            exact hprod_zero_ne (l₁ ++ l₂) (List.append_ne_nil_of_left_ne_nil hl₁ l₂) hsrc0 s hcat
      add_mem_right := fun a ha b s heq ↦ by
        have haeq : a.val = E s := by
          funext i
          have h1 : a.val i + b.val i = E s i := congrFun heq i
          have hne : a.val i + b.val i ≠ flatZero B := h1.symm ▸ hnonzero s i
          have habi := eq_of_add_ne_flatZero hne
          rw [habi, add_self] at h1
          exact habi.trans h1
        exact ha s haeq }
  let c := idealCongruence hJ_filter
  let Q : Type u := IdealQuotient hJ_filter
  let qmkHom := @Congruence.quotMk _ _ toStructure c
  let qmk : D → Q := qmkHom
  have hqmk_eq : ∀ x y : D, qmk x = qmk y ↔ x = y ∨ (x ∈ J ∧ y ∈ J) :=
    fun _ _ ↦ idealQuotMk_eq_iff hJ_filter
  have hqmk_surj : Function.Surjective qmk := @Congruence.quotMk_surjective _ _ toStructure c
  let toQ : A → Q := fun a ↦
    if ha : a = flatZero A then qmk ⟨z0, hz0_mem⟩ else qmk ⟨E ⟨a, ha⟩, hE_mem ⟨a, ha⟩⟩
  have htoQ_bij : Function.Bijective toQ := by
    constructor
    · intro a b hab
      by_cases ha : a = flatZero A <;> by_cases hb : b = flatZero A
      · exact ha.trans hb.symm
      · exfalso
        simp only [toQ, ha, hb, ↓reduceDIte] at hab
        rcases (hqmk_eq _ _).mp hab with h1 | ⟨_, h2⟩
        · exact hz0_ne ⟨b, hb⟩ (congrArg Subtype.val h1)
        · exact h2 ⟨b, hb⟩ rfl
      · exfalso
        simp only [toQ, ha, hb, ↓reduceDIte] at hab
        rcases (hqmk_eq _ _).mp hab with h1 | ⟨h1, _⟩
        · exact hz0_ne ⟨a, ha⟩ (congrArg Subtype.val h1).symm
        · exact h1 ⟨a, ha⟩ rfl
      · simp only [toQ, ha, hb, ↓reduceDIte] at hab
        rcases (hqmk_eq _ _).mp hab with h1 | ⟨h1, _⟩
        · exact congrArg Subtype.val (hinj (congrArg Subtype.val h1))
        · exact (h1 ⟨a, ha⟩ rfl).elim
    · intro q
      obtain ⟨x, rfl⟩ := hqmk_surj q
      by_cases hx : x ∈ J
      · refine ⟨flatZero A, ?_⟩
        simp only [toQ, ↓reduceDIte]
        exact (hqmk_eq _ _).mpr (Or.inr ⟨hz0_ne, hx⟩)
      · have hx' : ∃ s : {s : A // s ≠ flatZero A}, x.val = E s := by
          by_contra h
          push Not at h
          exact hx h
        obtain ⟨s, hs⟩ := hx'
        refine ⟨s.val, ?_⟩
        simp only [toQ, s.property, ↓reduceDIte]
        exact congrArg qmk (Subtype.ext hs.symm)
  let _ : AddIdempSemiring Q := instAddIdempSemiringIdealQuotient hJ_filter
  have hQ_str : toStructure (S := Q) = @Congruence.instStructureQuotient _ _ toStructure c :=
    toStructure_idealQuotient_eq hJ_filter
  have hqmk_add : ∀ x y : D, qmk (x + y) = qmk x + qmk y := fun x y ↦ by
    have h1 := @Hom.map_fun' _ _ _ toStructure _ qmkHom 2 addIdempAddFunc ![x, y]
    have h2 : (@Congruence.instStructureQuotient _ _ toStructure c).funMap addIdempAddFunc
        (qmk ∘ ![x, y]) =
        (toStructure (S := Q)).funMap addIdempAddFunc (qmk ∘ ![x, y]) := by
      rw [hQ_str]
    exact h1.trans h2
  have hqmk_mul : ∀ x y : D, qmk (x * y) = qmk x * qmk y := fun x y ↦ by
    have h1 := @Hom.map_fun' _ _ _ toStructure _ qmkHom 2 addIdempMulFunc ![x, y]
    have h2 : (@Congruence.instStructureQuotient _ _ toStructure c).funMap addIdempMulFunc
        (qmk ∘ ![x, y]) =
        (toStructure (S := Q)).funMap addIdempMulFunc (qmk ∘ ![x, y]) := by
      rw [hQ_str]
    exact h1.trans h2
  have htoQ_add : ∀ a b : A, toQ (a + b) = toQ a + toQ b := by
    intro a b
    by_cases hab : a = b
    · subst hab; rw [add_self, add_self]
    · rw [add_eq_flatZero_of_ne hab]
      simp only [toQ, ↓reduceDIte]
      by_cases ha : a = flatZero A
      · subst ha
        have hb : b ≠ flatZero A := Ne.symm hab
        simp only [hb, ↓reduceDIte, ← hqmk_add]
        exact (hqmk_eq _ _).mpr (Or.inr ⟨hz0_ne, hJ_filter.add_mem_right _ hz0_ne _⟩)
      · by_cases hb : b = flatZero A
        · subst hb
          simp only [ha, ↓reduceDIte, ← hqmk_add]
          exact (hqmk_eq _ _).mpr (Or.inr ⟨hz0_ne, hJ_filter.add_mem_left hz0_ne⟩)
        · simp only [ha, hb, ↓reduceDIte, ← hqmk_add]
          refine (hqmk_eq _ _).mpr (Or.inr ⟨hz0_ne, ?_⟩)
          intro s hEq
          have hEq' : E ⟨a, ha⟩ + E ⟨b, hb⟩ = E s := hEq
          have h1 : E ⟨a, ha⟩ = E s := by
            funext i
            have hi : E ⟨a, ha⟩ i + E ⟨b, hb⟩ i = E s i := congrFun hEq' i
            have hne : E ⟨a, ha⟩ i + E ⟨b, hb⟩ i ≠ flatZero B := hi.symm ▸ hnonzero s i
            have he := eq_of_add_ne_flatZero hne
            rw [he, add_self] at hi
            exact he.trans hi
          have h2 : E ⟨b, hb⟩ = E s := by
            funext i
            have hi : E ⟨a, ha⟩ i + E ⟨b, hb⟩ i = E s i := congrFun hEq' i
            have hne : E ⟨a, ha⟩ i + E ⟨b, hb⟩ i ≠ flatZero B := hi.symm ▸ hnonzero s i
            have he := eq_of_add_ne_flatZero hne
            rw [← he, add_self] at hi
            exact he.symm.trans hi
          exact hab (congrArg Subtype.val (hinj (h1.trans h2.symm)))
  have htoQ_mul : ∀ a b : A, toQ (a * b) = toQ a * toQ b := by
    intro a b
    by_cases ha : a = flatZero A
    · subst ha
      rw [flatZero_mul]
      simp only [toQ, ↓reduceDIte]
      split_ifs <;> rw [← hqmk_mul] <;>
        exact (hqmk_eq _ _).mpr (Or.inr ⟨hz0_ne, hJ_filter.mul_mem_right _ hz0_ne _⟩)
    · by_cases hb : b = flatZero A
      · subst hb
        rw [mul_flatZero]
        simp only [toQ, ha, ↓reduceDIte, ← hqmk_mul]
        exact (hqmk_eq _ _).mpr (Or.inr ⟨hz0_ne, hJ_filter.mul_mem_left _ _ hz0_ne⟩)
      · by_cases hab : a * b = flatZero A
        · simp only [toQ, ha, hb, hab, ↓reduceDIte, ← hqmk_mul]
          refine (hqmk_eq _ _).mpr (Or.inr ⟨hz0_ne, ?_⟩)
          intro s hEq
          exact hprod_zero_ne [⟨a, ha⟩, ⟨b, hb⟩] (List.cons_ne_nil _ _) hab s hEq
        · simp only [toQ, ha, hb, hab, ↓reduceDIte, ← hqmk_mul]
          congr 1
          exact Subtype.ext (hmul ⟨a, ha⟩ ⟨b, hb⟩ hab).symm
  have hcl := isEquationalVariety_iff_closed.mp (isEquationalVariety_variety B)
  have hBI : Bundled.of (c := addIdempSemiring.Structure) (∀ _ : I, bundled B) ∈ variety B :=
    hcl.2.2 (pi_mem_classP fun _ ↦ subset_classHSP _ (Set.mem_singleton _))
  have hD_var : bundled D ∈ variety B := by
    refine hcl.2.1 ⟨Bundled.of (c := addIdempSemiring.Structure) (∀ _ : I, bundled B), hBI, ⟨?_⟩⟩
    exact
      { toFun := Subtype.val
        inj' := Subtype.val_injective
        map_fun' := fun {_} f xs ↦ by cases f <;> rfl
        map_rel' := fun {_} r _ ↦ Empty.elim r }
  let qHom := mkHom (S := D) (T := Q) qmk hqmk_add hqmk_mul
  have hQ_var : bundled Q ∈ variety B :=
    hcl.1 ⟨bundled D, hD_var, qHom, hqmk_surj⟩
  let eAQ := mkEquiv (S := A) (T := Q) (Equiv.ofBijective toQ htoQ_bij) htoQ_add htoQ_mul
  let eQA := @Language.Equiv.symm _ A Q toStructure toStructure eAQ
  let qToA := @Language.Equiv.toHom _ Q A toStructure toStructure eQA
  exact hcl.1 ⟨bundled Q, hQ_var, qToA, (Equiv.ofBijective toQ htoQ_bij).symm.surjective⟩

end Representation

end AddIdempSemiring

/-! ### Word Flat Semirings `S(W)` -/

section FlatWordSemiring

/-- Contiguous subword relation on `FreeSemigroup α`: `u` is a subword of `w` if
`u.toList <:+: w.toList`. -/
def FreeSemigroup.IsSubword {α : Type u} (u w : FreeSemigroup α) : Prop :=
  u.toList <:+: w.toList

/-- Definitional equality for `FreeSemigroup.IsSubword`. -/
theorem FreeSemigroup.isSubword_def {α : Type u} (u w : FreeSemigroup α) :
    u.IsSubword w = (u.toList <:+: w.toList) := rfl

/-- `u.IsSubword w` holds iff `u.toList` is a contiguous infix of `w.toList`. -/
@[simp, grind =] theorem FreeSemigroup.isSubword_iff {α : Type u} (u w : FreeSemigroup α) :
    u.IsSubword w ↔ u.toList <:+: w.toList := Iff.rfl

/-- Every word is a contiguous subword of itself. -/
theorem FreeSemigroup.IsSubword.refl {α : Type u} (w : FreeSemigroup α) : w.IsSubword w :=
  List.infix_refl _

/-- Transitivity of the contiguous subword relation. -/
theorem FreeSemigroup.IsSubword.trans {α : Type u} {u v w : FreeSemigroup α}
    (h₁ : u.IsSubword v) (h₂ : v.IsSubword w) : u.IsSubword w :=
  List.IsInfix.trans h₁ h₂

/-- A left factor `u` is a contiguous subword of `u * v`. -/
theorem FreeSemigroup.IsSubword.left_of_mul {α : Type u} (u v : FreeSemigroup α) :
    u.IsSubword (u * v) := by
  rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_mul]
  exact (List.prefix_append u.toList v.toList).isInfix

/-- A right factor `v` is a contiguous subword of `u * v`. -/
theorem FreeSemigroup.IsSubword.right_of_mul {α : Type u} (u v : FreeSemigroup α) :
    v.IsSubword (u * v) := by
  rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_mul]
  exact (List.suffix_append u.toList v.toList).isInfix

/-- The set `W^≤` of all nonempty contiguous subwords of words in `W : Set (FreeSemigroup α)`. -/
def wordSubwords {α : Type u} (W : Set (FreeSemigroup α)) : Set (FreeSemigroup α) :=
  {u | ∃ w ∈ W, u.IsSubword w}

/-- Definitional equality for `wordSubwords`. -/
theorem wordSubwords_def {α : Type u} (W : Set (FreeSemigroup α)) :
    wordSubwords W = {u | ∃ w ∈ W, u.IsSubword w} := rfl

/-- Membership characterization of `wordSubwords W`. -/
@[simp, grind =] theorem mem_wordSubwords_iff {α : Type u} {W : Set (FreeSemigroup α)}
    {u : FreeSemigroup α} :
    u ∈ wordSubwords W ↔ ∃ w ∈ W, u.IsSubword w := Iff.rfl

/-- Every word in `W` belongs to its subword closure `wordSubwords W`. -/
theorem subset_wordSubwords {α : Type u} (W : Set (FreeSemigroup α)) :
    W ⊆ wordSubwords W := fun w hw ↦ ⟨w, hw, FreeSemigroup.IsSubword.refl w⟩

/-- `wordSubwords` is monotone with respect to set inclusion. -/
theorem wordSubwords_mono {α : Type u} {W₁ W₂ : Set (FreeSemigroup α)} (h : W₁ ⊆ W₂) :
    wordSubwords W₁ ⊆ wordSubwords W₂ :=
  fun _ ⟨w, hw, huw⟩ ↦ ⟨w, h hw, huw⟩

/-- `wordSubwords` is an idempotent closure operator. -/
theorem wordSubwords_idem {α : Type u} (W : Set (FreeSemigroup α)) :
    wordSubwords (wordSubwords W) = wordSubwords W :=
  Set.Subset.antisymm (fun _ ⟨_, ⟨w, hw, hvw⟩, huv⟩ ↦ ⟨w, hw, huv.trans hvw⟩)
    (subset_wordSubwords _)

/-- Reversal preserves and reflects the contiguous subword relation. -/
theorem FreeSemigroup.isSubword_reverse_iff {α : Type u} {u w : FreeSemigroup α} :
    u.reverse.IsSubword w.reverse ↔ u.IsSubword w := by
  simp only [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_reverse, List.reverse_infix]

/-- The word flat semiring `S(W) = W^≤ ∪ {0}` for a set `W : Set (FreeSemigroup α)`. -/
inductive FlatWordSemiring {α : Type u} (W : Set (FreeSemigroup α)) : Type u
  /-- The absorbing zero element `0`. -/
  | zero : FlatWordSemiring W
  /-- A contiguous subword `u ∈ wordSubwords W`. -/
  | word (u : FreeSemigroup α) (hu : u ∈ wordSubwords W) : FlatWordSemiring W

namespace FlatWordSemiring

variable {α : Type u} {W : Set (FreeSemigroup α)}

/-- `Zero` instance on `FlatWordSemiring W`, given by `FlatWordSemiring.zero`. -/
instance instZero : Zero (FlatWordSemiring W) := ⟨FlatWordSemiring.zero⟩

/-- `FlatWordSemiring.zero` coincides with `0`. -/
theorem zero_eq : (FlatWordSemiring.zero : FlatWordSemiring W) = 0 := rfl

/-- No word constructor equals `0 : FlatWordSemiring W`. -/
@[simp] theorem word_ne_zero (u : FreeSemigroup α) (hu : u ∈ wordSubwords W) :
    word u hu ≠ (0 : FlatWordSemiring W) := fun h ↦ by cases h

/-- Injectivity of the `word` constructor on `FlatWordSemiring W`. -/
theorem word_inj {u v : FreeSemigroup α} {hu : u ∈ wordSubwords W}
    {hv : v ∈ wordSubwords W} :
    word u hu = word v hv ↔ u = v :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ by subst h; rfl⟩

/-- Noncomputable multiplication on `FlatWordSemiring W`. -/
noncomputable def mulOp : FlatWordSemiring W → FlatWordSemiring W → FlatWordSemiring W
  | .zero, _ => .zero
  | _, .zero => .zero
  | .word u _, .word v _ =>
      @dite _ (u * v ∈ wordSubwords W) (Classical.propDecidable _)
        (fun huv ↦ .word (u * v) huv) (fun _ ↦ .zero)

/-- Noncomputable `SemigroupWithZero` instance on `FlatWordSemiring W`. -/
noncomputable instance instSemigroupWithZero : SemigroupWithZero (FlatWordSemiring W) where
  zero := .zero
  mul := mulOp
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by
    classical
    cases a with
    | zero => rfl
    | word u hu =>
      cases b with
      | zero => rfl
      | word v hv =>
        cases c with
        | zero =>
          change mulOp (mulOp (word u hu) (word v hv)) .zero =
            mulOp (word u hu) (mulOp (word v hv) .zero)
          simp only [mulOp]
          split_ifs <;> rfl
        | word w hw =>
          change mulOp (mulOp (word u hu) (word v hv)) (word w hw) =
            mulOp (word u hu) (mulOp (word v hv) (word w hw))
          simp only [mulOp]
          by_cases huv : u * v ∈ wordSubwords W <;> by_cases hvw : v * w ∈ wordSubwords W
          · simp only [huv, hvw, ↓reduceDIte, mul_assoc]
          · simp only [huv, hvw, ↓reduceDIte]
            split_ifs with huvw
            · exfalso
              obtain ⟨x, hxW, hx⟩ := huvw
              have hsub : (v * w).IsSubword ((u * v) * w) := by
                rw [mul_assoc]; exact FreeSemigroup.IsSubword.right_of_mul u (v * w)
              exact hvw ⟨x, hxW, hsub.trans hx⟩
            · rfl
          · simp only [huv, hvw, ↓reduceDIte]
            split_ifs with huvw
            · exfalso
              obtain ⟨x, hxW, hx⟩ := huvw
              have hsub : (u * v).IsSubword (u * (v * w)) := by
                rw [← mul_assoc]; exact FreeSemigroup.IsSubword.left_of_mul (u * v) w
              exact huv ⟨x, hxW, hsub.trans hx⟩
            · rfl
          · simp [huv, hvw]

/-- Explicit formula for the product of two word elements in `FlatWordSemiring W`. -/
theorem mul_word_word (u v : FreeSemigroup α) (hu : u ∈ wordSubwords W)
    (hv : v ∈ wordSubwords W) :
    word u hu * word v hv =
      @dite _ (u * v ∈ wordSubwords W) (Classical.propDecidable _)
        (fun huv ↦ word (u * v) huv) (fun _ ↦ 0) := rfl

/-- When `u * v ∈ wordSubwords W`, multiplying `word u hu` and `word v hv` yields `word (u * v)`. -/
theorem mul_word_word_of_mem {u v : FreeSemigroup α} (hu : u ∈ wordSubwords W)
    (hv : v ∈ wordSubwords W) (huv : u * v ∈ wordSubwords W) :
    word u hu * word v hv = word (u * v) huv := by
  classical
  simp [mul_word_word, huv]

/-- When `u * v ∉ wordSubwords W`, multiplying `word u hu` and `word v hv` yields `0`. -/
theorem mul_word_word_of_notMem {u v : FreeSemigroup α} (hu : u ∈ wordSubwords W)
    (hv : v ∈ wordSubwords W) (huv : u * v ∉ wordSubwords W) :
    word u hu * word v hv = 0 := by
  classical
  simp [mul_word_word, huv]

/-- Left `0`-cancellation for multiplication in `FlatWordSemiring W`. -/
theorem mul_left_cancel_of_ne_zero {a b c : FlatWordSemiring W}
    (heq : a * b = a * c) (hne : a * b ≠ 0) : b = c := by
  classical
  cases a with
  | zero => exact (hne (zero_mul b)).elim
  | word u hu =>
    cases b with
    | zero => exact (hne (mul_zero _)).elim
    | word v hv =>
      cases c with
      | zero => exact (hne (heq.trans (mul_zero _))).elim
      | word w hw =>
        simp only [mul_word_word] at heq hne
        split_ifs at heq hne with huv huw
        · have hvw : u * v = u * w := word_inj.mp heq
          have hl : u.toList ++ v.toList = u.toList ++ w.toList := by
            simpa [FreeSemigroup.toList_mul] using congrArg FreeSemigroup.toList hvw
          exact word_inj.mpr (FreeSemigroup.toList_injective (List.append_cancel_left hl))
        · exact (hne heq).elim

/-- Right `0`-cancellation for multiplication in `FlatWordSemiring W`. -/
theorem mul_right_cancel_of_ne_zero {a b c : FlatWordSemiring W}
    (heq : a * b = c * b) (hne : a * b ≠ 0) : a = c := by
  classical
  cases b with
  | zero => exact (hne (mul_zero a)).elim
  | word v hv =>
    cases a with
    | zero => exact (hne (zero_mul _)).elim
    | word u hu =>
      cases c with
      | zero => exact (hne (heq.trans (zero_mul _))).elim
      | word w hw =>
        simp only [mul_word_word] at heq hne
        split_ifs at heq hne with huv hwv
        · have huw : u * v = w * v := word_inj.mp heq
          have hl : u.toList ++ v.toList = w.toList ++ v.toList := by
            simpa [FreeSemigroup.toList_mul] using congrArg FreeSemigroup.toList huw
          exact word_inj.mpr (FreeSemigroup.toList_injective (List.append_cancel_right hl))
        · exact (hne heq).elim

/-- Canonical `AddIdempSemiring` instance on `FlatWordSemiring W`. -/
noncomputable instance instAddIdempSemiring : AddIdempSemiring (FlatWordSemiring W) :=
  @AddIdempSemiring.ofZeroCancellative (FlatWordSemiring W) _ (Classical.decEq _)
    (fun _ _ _ ↦ mul_left_cancel_of_ne_zero)
    (fun _ _ _ ↦ mul_right_cancel_of_ne_zero)

/-- In `FlatWordSemiring W`, the sum of any two distinct elements equals `0`. -/
theorem add_eq_of_ne {a b : FlatWordSemiring W} (hab : a ≠ b) : a + b = 0 :=
  @ite_eq_right_of_eq_false _ _ (Classical.decEq _ a b) a 0 (eq_false hab)

/-- `FlatWordSemiring W` is nontrivial whenever `W` is nonempty. -/
theorem nontrivial_of_nonempty (hW : W.Nonempty) : Nontrivial (FlatWordSemiring W) := by
  obtain ⟨w, hw⟩ := hW
  exact ⟨⟨word w (subset_wordSubwords W hw), 0, word_ne_zero w _⟩⟩

/-- `FlatWordSemiring W` is a flat semiring whenever `W` is nonempty. -/
theorem isFlatSemiring (hW : W.Nonempty) : IsFlatSemiring (FlatWordSemiring W) := by
  have _ : Nontrivial (FlatWordSemiring W) := nontrivial_of_nonempty hW
  exact @AddIdempSemiring.isFlatSemiring_ofZeroCancellative (FlatWordSemiring W) _
    (Classical.decEq _) _
    (fun _ _ _ ↦ mul_left_cancel_of_ne_zero)
    (fun _ _ _ ↦ mul_right_cancel_of_ne_zero)

/-- The `flatZero` of `FlatWordSemiring W` (for nonempty `W`) equals `0`. -/
theorem flatZero_eq (hW : W.Nonempty) :
    @AddIdempSemiring.flatZero (FlatWordSemiring W) _ (isFlatSemiring hW) = 0 := by
  have _ : Nontrivial (FlatWordSemiring W) := nontrivial_of_nonempty hW
  exact @AddIdempSemiring.flatZero_ofZeroCancellative (FlatWordSemiring W) _
    (Classical.decEq _) _
    (fun _ _ _ ↦ mul_left_cancel_of_ne_zero)
    (fun _ _ _ ↦ mul_right_cancel_of_ne_zero)

/-- The opposite of `FlatWordSemiring W` is isomorphic to
`FlatWordSemiring (FreeSemigroup.reverse '' W)`. -/
noncomputable def mulOppositeEquiv (W : Set (FreeSemigroup α)) :
    (FlatWordSemiring W)ᵐᵒᵖ ≃[addIdempSemiring]
      FlatWordSemiring (FreeSemigroup.reverse '' W) := by
  have hrev_mem : ∀ {u : FreeSemigroup α},
      u ∈ wordSubwords W ↔ u.reverse ∈ wordSubwords (FreeSemigroup.reverse '' W) := by
    intro u
    constructor
    · rintro ⟨w, hw, huw⟩
      exact ⟨w.reverse, ⟨w, hw, rfl⟩, FreeSemigroup.isSubword_reverse_iff.mpr huw⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, huw⟩
      exact ⟨w, hw, FreeSemigroup.isSubword_reverse_iff.mp huw⟩
  let toF : (FlatWordSemiring W)ᵐᵒᵖ → FlatWordSemiring (FreeSemigroup.reverse '' W) := fun x ↦
    match x.unop with
    | .zero => .zero
    | .word u hu => .word u.reverse (hrev_mem.mp hu)
  let invF : FlatWordSemiring (FreeSemigroup.reverse '' W) → (FlatWordSemiring W)ᵐᵒᵖ := fun y ↦
    MulOpposite.op <|
      match y with
      | .zero => .zero
      | .word u hu => .word u.reverse (hrev_mem.mpr (by simpa using hu))
  let e : (FlatWordSemiring W)ᵐᵒᵖ ≃ FlatWordSemiring (FreeSemigroup.reverse '' W) :=
    { toFun := toF
      invFun := invF
      left_inv := fun x ↦ by
        rcases x with ⟨x⟩
        cases x with
        | zero => rfl
        | word u hu =>
          change MulOpposite.op (word u.reverse.reverse _) = MulOpposite.op (word u hu)
          congr 1; exact word_inj.mpr (FreeSemigroup.reverse_reverse u)
      right_inv := fun y ↦ by
        cases y with
        | zero => rfl
        | word u hu =>
          change word u.reverse.reverse _ = word u hu
          exact word_inj.mpr (FreeSemigroup.reverse_reverse u) }
  refine AddIdempSemiring.mkEquiv e ?_ ?_
  · intro a b
    by_cases hab : a = b
    · subst hab; rw [AddIdempSemiring.add_self, AddIdempSemiring.add_self]
    · have hne1 : a.unop ≠ b.unop := fun h ↦ hab (MulOpposite.unop_injective h)
      have hne2 : e a ≠ e b := fun h ↦ hab (e.injective h)
      have h1 : a + b = MulOpposite.op (0 : FlatWordSemiring W) :=
        congrArg MulOpposite.op (add_eq_of_ne hne1)
      have h2 : e a + e b = 0 := add_eq_of_ne hne2
      rw [h1, h2]; rfl
  · intro a b
    refine MulOpposite.rec' (fun a ↦ MulOpposite.rec' (fun b ↦ ?_) b) a
    cases a with
    | zero =>
      cases b <;> rfl
    | word u hu =>
      cases b with
      | zero => rfl
      | word v hv =>
        change toF (MulOpposite.op (mulOp (word v hv) (word u hu))) =
          mulOp (word u.reverse (hrev_mem.mp hu)) (word v.reverse (hrev_mem.mp hv))
        by_cases hvu : v * u ∈ wordSubwords W
        · have huv : u.reverse * v.reverse ∈ wordSubwords (FreeSemigroup.reverse '' W) := by
            rw [← FreeSemigroup.reverse_mul]; exact hrev_mem.mp hvu
          have hL : mulOp (word v hv) (word u hu) = word (v * u) hvu :=
            mul_word_word_of_mem hv hu hvu
          have hR : mulOp (word u.reverse (hrev_mem.mp hu)) (word v.reverse (hrev_mem.mp hv)) =
              word (u.reverse * v.reverse) huv :=
            mul_word_word_of_mem _ _ huv
          rw [hL, hR]
          change word (v * u).reverse _ = word (u.reverse * v.reverse) huv
          exact word_inj.mpr (FreeSemigroup.reverse_mul v u)
        · have huv : u.reverse * v.reverse ∉ wordSubwords (FreeSemigroup.reverse '' W) := by
            rw [← FreeSemigroup.reverse_mul]; exact fun h ↦ hvu (hrev_mem.mpr h)
          have hL : mulOp (word v hv) (word u hu) = .zero :=
            mul_word_word_of_notMem hv hu hvu
          have hR : mulOp (word u.reverse (hrev_mem.mp hu)) (word v.reverse (hrev_mem.mp hv)) =
              .zero :=
            mul_word_word_of_notMem _ _ huv
          rw [hL, hR]; rfl

/-- **Reversal invariance**: `S(W)` is finitely based iff `S(W^rev)` is. -/
theorem isFinitelyBased_reverse_iff (W : Set (FreeSemigroup α)) :
    FirstOrder.Language.IsFinitelyBased FirstOrder.Language.addIdempSemiring
        (FlatWordSemiring W) ↔
      FirstOrder.Language.IsFinitelyBased FirstOrder.Language.addIdempSemiring
        (FlatWordSemiring (FreeSemigroup.reverse '' W)) :=
  (AddIdempSemiring.isFinitelyBased_mulOpposite_iff (S := FlatWordSemiring W)).symm.trans
    (mulOppositeEquiv W).isFinitelyBased_iff

/-- For any `W' ⊆ wordSubwords W`, there is a surjective `addIdempSemiring`-homomorphism
`S(W) → S(W')` collapsing subwords outside `wordSubwords W'` to `0`. -/
noncomputable def projOfSubset {W' : Set (FreeSemigroup α)} (hsub : W' ⊆ wordSubwords W) :
    FlatWordSemiring W →[addIdempSemiring] FlatWordSemiring W' := by
  classical
  have hsub' : wordSubwords W' ⊆ wordSubwords W := by
    rw [← wordSubwords_idem W]
    exact wordSubwords_mono hsub
  let f : FlatWordSemiring W → FlatWordSemiring W'
    | .zero => .zero
    | .word u _ => if hu' : u ∈ wordSubwords W' then .word u hu' else .zero
  refine AddIdempSemiring.mkHom f ?_ ?_
  · intro a b
    by_cases hab : a = b
    · subst hab; rw [AddIdempSemiring.add_self, AddIdempSemiring.add_self]
    · rw [add_eq_of_ne hab]
      change (0 : FlatWordSemiring W') = f a + f b
      cases a with
      | zero =>
        cases b with
        | zero => exact (hab rfl).elim
        | word v hv =>
          simp only [f]
          split_ifs with hv'
          · exact (add_eq_of_ne (Ne.symm (word_ne_zero v hv'))).symm
          · exact (AddIdempSemiring.add_self (0 : FlatWordSemiring W')).symm
      | word u hu =>
        cases b with
        | zero =>
          simp only [f]
          split_ifs with hu'
          · exact (add_eq_of_ne (word_ne_zero u hu')).symm
          · exact (AddIdempSemiring.add_self (0 : FlatWordSemiring W')).symm
        | word v hv =>
          have huv : u ≠ v := fun h ↦ hab (word_inj.mpr h)
          simp only [f]
          by_cases hu' : u ∈ wordSubwords W' <;> by_cases hv' : v ∈ wordSubwords W'
          · simp only [hu', hv', ↓reduceDIte]
            exact (add_eq_of_ne fun h ↦ huv (word_inj.mp h)).symm
          · simp only [hu', hv', ↓reduceDIte]
            exact (add_eq_of_ne (word_ne_zero u hu')).symm
          · simp only [hu', hv', ↓reduceDIte]
            exact (add_eq_of_ne (Ne.symm (word_ne_zero v hv'))).symm
          · simp only [hu', hv', ↓reduceDIte]
            exact (AddIdempSemiring.add_self (0 : FlatWordSemiring W')).symm
  · intro a b
    cases a with
    | zero =>
      cases b <;> rfl
    | word u hu =>
      cases b with
      | zero =>
        change (.zero : FlatWordSemiring W') = mulOp (f (word u hu)) .zero
        cases f (word u hu) <;> rfl
      | word v hv =>
        change f (mulOp (word u hu) (word v hv)) = mulOp (f (word u hu)) (f (word v hv))
        by_cases huv' : u * v ∈ wordSubwords W'
        · have huv : u * v ∈ wordSubwords W := hsub' huv'
          obtain ⟨w, hw, hx⟩ := huv'
          have hu' : u ∈ wordSubwords W' :=
            ⟨w, hw, (FreeSemigroup.IsSubword.left_of_mul u v).trans hx⟩
          have hv' : v ∈ wordSubwords W' :=
            ⟨w, hw, (FreeSemigroup.IsSubword.right_of_mul u v).trans hx⟩
          have huv'_mem : u * v ∈ wordSubwords W' := ⟨w, hw, hx⟩
          have hL : mulOp (word u hu) (word v hv) = word (u * v) huv :=
            mul_word_word_of_mem hu hv huv
          rw [hL]
          change (if h : u * v ∈ wordSubwords W' then word (u * v) h else .zero) =
            mulOp (if h : u ∈ wordSubwords W' then word u h else .zero)
              (if h : v ∈ wordSubwords W' then word v h else .zero)
          simp only [huv'_mem, hu', hv', ↓reduceDIte]
          exact (mul_word_word_of_mem hu' hv' huv'_mem).symm
        · by_cases huv : u * v ∈ wordSubwords W
          · have hL : mulOp (word u hu) (word v hv) = word (u * v) huv :=
              mul_word_word_of_mem hu hv huv
            rw [hL]
            change (if h : u * v ∈ wordSubwords W' then word (u * v) h else .zero) =
              mulOp (if h : u ∈ wordSubwords W' then word u h else .zero)
                (if h : v ∈ wordSubwords W' then word v h else .zero)
            simp only [huv', ↓reduceDIte]
            split_ifs with hu' hv'
            · exact (mul_word_word_of_notMem hu' hv' huv').symm
            · rfl
            · rfl
            · rfl
          · have hL : mulOp (word u hu) (word v hv) = .zero :=
              mul_word_word_of_notMem hu hv huv
            rw [hL]
            change (.zero : FlatWordSemiring W') =
              mulOp (if h : u ∈ wordSubwords W' then word u h else .zero)
                (if h : v ∈ wordSubwords W' then word v h else .zero)
            split_ifs with hu' hv'
            · exact (mul_word_word_of_notMem hu' hv' huv').symm
            · rfl
            · rfl
            · rfl

/-- The canonical projection `projOfSubset hsub : S(W) → S(W')` is surjective. -/
theorem projOfSubset_surjective {W' : Set (FreeSemigroup α)} (hsub : W' ⊆ wordSubwords W) :
    Function.Surjective (projOfSubset hsub) := by
  classical
  have hsub' : wordSubwords W' ⊆ wordSubwords W := by
    rw [← wordSubwords_idem W]
    exact wordSubwords_mono hsub
  intro y
  cases y with
  | zero => exact ⟨0, rfl⟩
  | word u hu =>
    refine ⟨word u (hsub' hu), ?_⟩
    change (if h : u ∈ wordSubwords W' then word u h else 0) = word u hu
    simp [hu]

/-- **Homomorphic image for subwords**: whenever `u ∈ wordSubwords W`, `S({u})` is a homomorphic
image of `S(W)`, hence `V(S({u})) ⊆ V(S(W))`. -/
theorem variety_singleton_subset_of_mem_wordSubwords {u : FreeSemigroup α}
    (hu : u ∈ wordSubwords W) :
    AddIdempSemiring.variety (FlatWordSemiring ({u} : Set (FreeSemigroup α))) ⊆
      AddIdempSemiring.variety (FlatWordSemiring W) := by
  have hcl := isEquationalVariety_iff_closed.mp
    (AddIdempSemiring.isEquationalVariety_variety (FlatWordSemiring W))
  rw [AddIdempSemiring.variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2,
    Set.singleton_subset_iff]
  have hsub : ({u} : Set (FreeSemigroup α)) ⊆ wordSubwords W := Set.singleton_subset_iff.mpr hu
  exact hcl.1 ⟨AddIdempSemiring.bundled (FlatWordSemiring W),
    subset_classHSP _ (Set.mem_singleton _),
    projOfSubset hsub, projOfSubset_surjective hsub⟩

/-- **Subdirect representation**: `S(W)` embeds subdirectly into `∏ w ∈ W, S({w})`. -/
noncomputable def subdirectEmbedding (W : Set (FreeSemigroup α)) :
    FlatWordSemiring W ↪[addIdempSemiring]
      ∀ w : W, FlatWordSemiring ({w.val} : Set (FreeSemigroup α)) :=
  { toFun := fun a w ↦ projOfSubset (Set.singleton_subset_iff.mpr
      (subset_wordSubwords W w.property)) a
    inj' := by
      classical
      intro a b hab
      cases a with
      | zero =>
        cases b with
        | zero => rfl
        | word v hv =>
          obtain ⟨w, hw, hvw⟩ := hv
          have h := congrFun hab ⟨w, hw⟩
          have hmem : v ∈ wordSubwords ({w} : Set (FreeSemigroup α)) := ⟨w, rfl, hvw⟩
          change (0 : FlatWordSemiring ({w} : Set (FreeSemigroup α))) =
            (if h : v ∈ wordSubwords ({w} : Set (FreeSemigroup α)) then word v h else 0) at h
          simp [hmem] at h
      | word u hu =>
        cases b with
        | zero =>
          obtain ⟨w, hw, huw⟩ := hu
          have h := congrFun hab ⟨w, hw⟩
          have hmem : u ∈ wordSubwords ({w} : Set (FreeSemigroup α)) := ⟨w, rfl, huw⟩
          change (if h : u ∈ wordSubwords ({w} : Set (FreeSemigroup α)) then word u h else 0) =
            (0 : FlatWordSemiring ({w} : Set (FreeSemigroup α))) at h
          simp [hmem] at h
        | word v hv =>
          obtain ⟨w, hw, huw⟩ := hu
          have h := congrFun hab ⟨w, hw⟩
          have hmem : u ∈ wordSubwords ({w} : Set (FreeSemigroup α)) := ⟨w, rfl, huw⟩
          change (if h : u ∈ wordSubwords ({w} : Set (FreeSemigroup α)) then word u h else 0) =
            (if h : v ∈ wordSubwords ({w} : Set (FreeSemigroup α)) then word v h else 0) at h
          simp only [hmem, ↓reduceDIte] at h
          split_ifs at h with hv'
          · exact word_inj.mpr (word_inj.mp h)
    map_fun' := fun {_} f xs ↦ funext fun w ↦
      (projOfSubset (Set.singleton_subset_iff.mpr (subset_wordSubwords W w.property))).map_fun f xs
    map_rel' := fun {_} r _ ↦ Empty.elim r }

/-- `FlatWordSemiring.subdirectEmbedding W` is a subdirect embedding. -/
theorem subdirectEmbedding_isSubdirect (W : Set (FreeSemigroup α)) :
    (subdirectEmbedding W).IsSubdirect := fun w y ↦ by
  obtain ⟨a, ha⟩ :=
    projOfSubset_surjective (Set.singleton_subset_iff.mpr (subset_wordSubwords W w.property)) y
  exact ⟨a, ha⟩

/-- **Equational characterization**: `V(S(W)) = HSP({S({w}) | w ∈ W})`. -/
theorem variety_eq_classHSP_singletons (W : Set (FreeSemigroup α)) :
    AddIdempSemiring.variety (FlatWordSemiring W) =
      classHSP.{0, 0, u}
        (Set.range fun w : W ↦
          AddIdempSemiring.bundled (FlatWordSemiring ({w.val} : Set (FreeSemigroup α)))) := by
  let K : Set (Bundled.{u} addIdempSemiring.Structure) :=
    Set.range fun w : W ↦
      AddIdempSemiring.bundled (FlatWordSemiring ({w.val} : Set (FreeSemigroup α)))
  refine Set.Subset.antisymm ?_ ?_
  · have hcl := isEquationalVariety_iff_closed.mp
      (isEquationalVariety_iff_eq_classHSP.mpr (classHSP_idem K).symm)
    rw [AddIdempSemiring.variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2,
      Set.singleton_subset_iff]
    have hP : Bundled.of (c := addIdempSemiring.Structure)
        (∀ w : W, FlatWordSemiring ({w.val} : Set (FreeSemigroup α))) ∈
        classHSP.{0, 0, u} K :=
      hcl.2.2 (pi_mem_classP
        (A := fun w : W ↦
          AddIdempSemiring.bundled (FlatWordSemiring ({w.val} : Set (FreeSemigroup α))))
        fun w ↦ subset_classHSP K ⟨w, rfl⟩)
    exact hcl.2.1 ⟨_, hP, ⟨subdirectEmbedding W⟩⟩
  · have hcl := isEquationalVariety_iff_closed.mp
      (AddIdempSemiring.isEquationalVariety_variety (FlatWordSemiring W))
    rw [classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2]
    rintro _ ⟨w, rfl⟩
    exact variety_singleton_subset_of_mem_wordSubwords (subset_wordSubwords W w.property)
      (subset_classHSP _ (Set.mem_singleton _))

/-- Positive witness: `FlatWordSemiring {of ()}` is a nontrivial flat semiring. -/
theorem exists_isFlatSemiring_nontrivial :
    ∃ (S : Type) (_ : AddIdempSemiring S), IsFlatSemiring S ∧ Nontrivial S := by
  refine ⟨FlatWordSemiring ({FreeSemigroup.of ()} : Set (FreeSemigroup Unit)), inferInstance,
    isFlatSemiring ⟨FreeSemigroup.of (), Set.mem_singleton _⟩,
    nontrivial_of_nonempty ⟨FreeSemigroup.of (), Set.mem_singleton _⟩⟩

/-- Negative witness: `Bool` under `(· || ·, · && ·)` is a nontrivial `AddIdempSemiring` that is
not a flat semiring (since `false + true = true` forces any flat zero to be `true`, contradicting
`true * false = false ≠ true`). -/
theorem exists_nontrivial_not_isFlatSemiring :
    ∃ (S : Type) (_ : AddIdempSemiring S), Nontrivial S ∧ ¬ IsFlatSemiring S := by
  let instBool : AddIdempSemiring Bool :=
    { add := (· || ·)
      add_assoc := fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl
      add_comm := fun a b ↦ by cases a <;> cases b <;> rfl
      add_self := fun a ↦ by cases a <;> rfl
      mul := (· && ·)
      mul_assoc := fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl
      left_distrib := fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl
      right_distrib := fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl }
  refine ⟨Bool, instBool, inferInstance, fun h ↦ ?_⟩
  obtain ⟨z, hmul, hadd⟩ := h.exists_zero
  have hz : z = true := (hadd false true Bool.false_ne_true).symm
  have h1 : z * false = z := (hmul false).1
  rw [hz] at h1
  exact Bool.false_ne_true h1

end FlatWordSemiring

end FlatWordSemiring
