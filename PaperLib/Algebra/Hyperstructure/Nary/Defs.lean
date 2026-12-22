module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Lattice.Bounded

/-!
# Set-Valued $n$-ary Hyperoperations and Krasner $(m,n)$-Hyperring Definitions

This module develops foundational definitions for $n$-ary set-valued hyperoperations
`hop : (Fin n → H) → Set H`, $n$-ary single-valued operations `nop : (Fin n → R) → R`,
and the algebraic hierarchy of $n$-ary semihypergroups, $n$-ary hypergroups, canonical
$m$-ary hypergroups, and Krasner $(m,n)$-hyperrings inside `Hyperstructure.Nary`:

1. **Vector-slot helpers (`Hyperstructure.Nary.constWith`, `Hyperstructure.Nary.pairConst`,
   `Hyperstructure.Nary.NaryHyperop.splice`)**: canonical tuple constructors for scalar-identity
   evaluation $f(0^{(i-1)}, x, 0^{(n-i)})$, two-slot evaluation $g(a, b, 1^{(n-2)})$, and
   associativity splicing on `Fin (n + (n - 1))`.
2. **Pointwise-to-setwise liftings (`NaryHyperop`, `NaryMulop`)**: setwise evaluation
   (`hopSet`, `nmulSet`), single-slot set insertion (`hopAt`, `nmulAt`), and structural
   predicates (`IsTotal`, `IsComm`, `IsAssoc`, `IsQuasihypergroup`, `IsHypergroup`,
   `IsScalarNeutral`, `IsSubhypergroup`).
3. **Core algebraic typeclasses**: `NaryHyperAdd`, `NarySemihypergroup`, `NaryHypergroup`,
   `CanonicalNaryHypergroup`, `NaryMul`, `NarySemigroup`, `CommNarySemigroup`,
   `KrasnerMNHyperring`, `CommKrasnerMNHyperring`, and `UnitalCommKrasnerMNHyperring`.

## Main declarations

- `Hyperstructure.Nary.constWith`, `Hyperstructure.Nary.pairConst`: canonical $n$-tuple
  constructors with constant padding.
- `Hyperstructure.Nary.NaryHyperop.hopSet`, `Hyperstructure.Nary.NaryHyperop.hopAt`,
  `Hyperstructure.Nary.NaryHyperop.splice`, `Hyperstructure.Nary.NaryHyperop.slice`:
  setwise, slotwise, and associativity-splicing operations on $n$-ary hyperoperations.
- `Hyperstructure.Nary.NaryHyperop.IsTotal`, `Hyperstructure.Nary.NaryHyperop.IsComm`,
  `Hyperstructure.Nary.NaryHyperop.IsAssoc`, `Hyperstructure.Nary.NaryHyperop.IsQuasihypergroup`,
  `Hyperstructure.Nary.NaryHyperop.IsHypergroup`,
  `Hyperstructure.Nary.NaryHyperop.IsScalarNeutral`,
  `Hyperstructure.Nary.NaryHyperop.IsSubhypergroup`: structural predicates.
- `Hyperstructure.Nary.NaryHyperAdd`, `Hyperstructure.Nary.NarySemihypergroup`,
  `Hyperstructure.Nary.NaryHypergroup`, `Hyperstructure.Nary.CanonicalNaryHypergroup`:
  additive $m$-ary hypergroup hierarchy.
- `Hyperstructure.Nary.NaryMul`, `Hyperstructure.Nary.NarySemigroup`,
  `Hyperstructure.Nary.CommNarySemigroup`: multiplicative $n$-ary semigroup hierarchy.
- `Hyperstructure.Nary.KrasnerMNHyperring`, `Hyperstructure.Nary.CommKrasnerMNHyperring`,
  `Hyperstructure.Nary.UnitalCommKrasnerMNHyperring`: Krasner $(m,n)$-hyperrings, commutative
  Krasner $(m,n)$-hyperrings, and unital commutative Krasner $(m,n)$-hyperrings with `1`.

## References

* M. Anbarloei, *Extensions of $n$-ary prime hyperideals via an $n$-ary multiplicative subset in
  a Krasner $(m,n)$-hyperring*, arXiv:2205.15318 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Hyperstructure.Nary

/-! ### Section 1: Finite Tuple Constructors and Splicing Helpers -/

section TupleHelpers

/-- The `n`-tuple equal to `e` everywhere except at index `i`, where it takes value `x`. -/
def constWith (n : ℕ) {α : Type*} (e : α) (i : Fin n) (x : α) : Fin n → α :=
  Function.update (fun _ ↦ e) i x

/-- Definitional unfolding of `Hyperstructure.Nary.constWith`. -/
lemma constWith_def (n : ℕ) {α : Type*} (e : α) (i : Fin n) (x : α) :
    constWith n e i x = Function.update (fun _ ↦ e) i x := rfl

/-- Evaluation of `Hyperstructure.Nary.constWith` at the updated index `i` gives `x`. -/
@[simp, grind =] lemma constWith_self {n : ℕ} {α : Type*} (e : α) (i : Fin n) (x : α) :
    constWith n e i x i = x := by
  simp [constWith_def]

/-- Evaluation of `Hyperstructure.Nary.constWith` at any index `j ≠ i` gives `e`. -/
@[simp] lemma constWith_of_ne {n : ℕ} {α : Type*} (e : α) {i j : Fin n} (h : j ≠ i) (x : α) :
    constWith n e i x j = e := by
  simp [constWith_def, h]

/-- Evaluation of `Hyperstructure.Nary.constWith` at arbitrary index `j`. -/
lemma constWith_apply {n : ℕ} {α : Type*} (e : α) (i j : Fin n) (x : α) :
    constWith n e i x j = if j = i then x else e := by
  simp [constWith_def, Function.update_apply]

/-- Updating `constWith n e i x` at `i` with `y` yields `constWith n e i y`. -/
@[simp] lemma update_constWith_self {n : ℕ} {α : Type*} (e : α) (i : Fin n) (x y : α) :
    Function.update (constWith n e i x) i y = constWith n e i y := by
  ext j; by_cases h : j = i <;> simp [constWith_def, h]

/-- The `n`-tuple equal to `a` at index `0`, `b` at index `1`, and `e` at all indices `≥ 2`. -/
def pairConst (n : ℕ) {α : Type*} (a b e : α) : Fin n → α :=
  fun k ↦ if k.val = 0 then a else if k.val = 1 then b else e

/-- Definitional unfolding of `Hyperstructure.Nary.pairConst`. -/
lemma pairConst_def (n : ℕ) {α : Type*} (a b e : α) :
    pairConst n a b e = fun k ↦ if k.val = 0 then a else if k.val = 1 then b else e := rfl

/-- Evaluation of `Hyperstructure.Nary.pairConst` at index `k`. -/
@[grind =] lemma pairConst_apply {n : ℕ} {α : Type*} (a b e : α) (k : Fin n) :
    pairConst n a b e k = if k.val = 0 then a else if k.val = 1 then b else e := rfl

/-- At `0`, `pairConst (n + 1) a b e` evaluates to `a`. -/
@[simp] lemma pairConst_zero {n : ℕ} {α : Type*} (a b e : α) :
    pairConst (n + 1) a b e 0 = a := rfl

/-- At `1`, `pairConst (n + 2) a b e` evaluates to `b`. -/
@[simp] lemma pairConst_one {n : ℕ} {α : Type*} (a b e : α) :
    pairConst (n + 2) a b e 1 = b := rfl

/-- At indices `k` with `2 ≤ k.1`, `pairConst n a b e` evaluates to `e`. -/
@[simp] lemma pairConst_of_two_le {n : ℕ} {α : Type*} (a b e : α) {k : Fin n} (hk : 2 ≤ k.val) :
    pairConst n a b e k = e := by
  simp [pairConst_apply, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]

/-- `pairConst n a e e` coincides with `constWith n e ⟨0, hn⟩ a`. -/
lemma pairConst_right_const {n : ℕ} (hn : 0 < n) {α : Type*} (a e : α) :
    pairConst n a e e = constWith n e ⟨0, hn⟩ a := by
  ext k
  simp only [pairConst_apply, constWith_apply, Fin.ext_iff]
  split_ifs <;> rfl

/-- `pairConst n e b e` coincides with `constWith n e ⟨1, hn⟩ b` when `2 ≤ n`. -/
lemma pairConst_left_const {n : ℕ} (hn : 2 ≤ n) {α : Type*} (b e : α) :
    pairConst n e b e = constWith n e ⟨1, by omega⟩ b := by
  ext k
  simp only [pairConst_apply, constWith_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- For `n = 2`, `pairConst 2 a b e` is simply `![a, b]`. -/
@[simp] lemma pairConst_two {α : Type*} (a b e : α) :
    pairConst 2 a b e = ![a, b] := by
  ext k
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

end TupleHelpers

/-! ### Section 2: Set-Valued $n$-ary Hyperoperations and Structural Predicates -/

namespace NaryHyperop
section Liftings
variable {H : Type*} {n : ℕ}

/-- Setwise lifting of an $n$-ary hyperoperation to an $n$-tuple of subsets of `H`. -/
def hopSet (hop : (Fin n → H) → Set H) (A : Fin n → Set H) : Set H :=
  ⋃ (x : Fin n → H) (_ : ∀ i, x i ∈ A i), hop x

/-- Definitional unfolding of `NaryHyperop.hopSet`. -/
lemma hopSet_def (hop : (Fin n → H) → Set H) (A : Fin n → Set H) :
    hopSet hop A = ⋃ (x : Fin n → H) (_ : ∀ i, x i ∈ A i), hop x := rfl

/-- Membership characterization for `NaryHyperop.hopSet`. -/
@[simp, grind =] lemma mem_hopSet_iff {hop : (Fin n → H) → Set H} {A : Fin n → Set H} {z : H} :
    z ∈ hopSet hop A ↔ ∃ x : Fin n → H, (∀ i, x i ∈ A i) ∧ z ∈ hop x := by
  simp [hopSet_def]

/-- `hopSet` applied to a family of singletons `{x i}` recovers `hop x`. -/
@[simp] lemma hopSet_singleton (hop : (Fin n → H) → Set H) (x : Fin n → H) :
    hopSet hop (fun i ↦ {x i}) = hop x := by
  ext z; simp only [mem_hopSet_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨y, hy, hz⟩ ↦ (funext hy) ▸ hz, fun hz ↦ ⟨x, fun _ ↦ rfl, hz⟩⟩

/-- `hopSet` is monotone in its family of set arguments. -/
lemma hopSet_mono {hop : (Fin n → H) → Set H} {A B : Fin n → Set H} (h : ∀ i, A i ⊆ B i) :
    hopSet hop A ⊆ hopSet hop B := by
  intro z hz
  rcases mem_hopSet_iff.mp hz with ⟨x, hx, hzx⟩
  exact mem_hopSet_iff.mpr ⟨x, fun i ↦ h i (hx i), hzx⟩

/-- Single-slot set lifting: evaluates `hop` with set `S` inserted at index `i` in `x`. -/
def hopAt (hop : (Fin n → H) → Set H) (x : Fin n → H) (i : Fin n) (S : Set H) : Set H :=
  ⋃ y ∈ S, hop (Function.update x i y)

/-- Definitional unfolding of `NaryHyperop.hopAt`. -/
lemma hopAt_def (hop : (Fin n → H) → Set H) (x : Fin n → H) (i : Fin n) (S : Set H) :
    hopAt hop x i S = ⋃ y ∈ S, hop (Function.update x i y) := rfl

/-- Membership characterization for `NaryHyperop.hopAt`. -/
@[simp, grind =] lemma mem_hopAt_iff {hop : (Fin n → H) → Set H} {x : Fin n → H} {i : Fin n}
    {S : Set H} {z : H} :
    z ∈ hopAt hop x i S ↔ ∃ y ∈ S, z ∈ hop (Function.update x i y) := by
  simp [hopAt_def]

/-- Single-slot lifting of `∅` is empty. -/
@[simp] lemma hopAt_empty (hop : (Fin n → H) → Set H) (x : Fin n → H) (i : Fin n) :
    hopAt hop x i ∅ = ∅ := by
  simp [hopAt_def]

/-- Single-slot lifting of `{y}` reduces to `hop (Function.update x i y)`. -/
@[simp] lemma hopAt_singleton (hop : (Fin n → H) → Set H) (x : Fin n → H) (i : Fin n) (y : H) :
    hopAt hop x i {y} = hop (Function.update x i y) := by
  simp [hopAt_def]

/-- Single-slot lifting is monotone in the inserted set. -/
lemma hopAt_mono {hop : (Fin n → H) → Set H} {x : Fin n → H} {i : Fin n} {S T : Set H}
    (h : S ⊆ T) : hopAt hop x i S ⊆ hopAt hop x i T := by
  intro z hz
  rcases mem_hopAt_iff.mp hz with ⟨y, hy, hzy⟩
  exact mem_hopAt_iff.mpr ⟨y, h hy, hzy⟩

/-- Single-slot lifting distributes over binary unions. -/
lemma hopAt_union (hop : (Fin n → H) → Set H) (x : Fin n → H) (i : Fin n) (S T : Set H) :
    hopAt hop x i (S ∪ T) = hopAt hop x i S ∪ hopAt hop x i T := by
  ext z; simp only [mem_hopAt_iff, Set.mem_union]
  exact ⟨fun ⟨y, hy, hz⟩ ↦ hy.elim (fun h ↦ .inl ⟨y, h, hz⟩) (fun h ↦ .inr ⟨y, h, hz⟩),
    fun h ↦ h.elim (fun ⟨y, hy, hz⟩ ↦ ⟨y, .inl hy, hz⟩) (fun ⟨y, hy, hz⟩ ↦ ⟨y, .inr hy, hz⟩)⟩

/-- `hopAt` agrees with `hopSet` on `Function.update (fun j ↦ {x j}) i S`. -/
lemma hopAt_eq_hopSet (hop : (Fin n → H) → Set H) (x : Fin n → H) (i : Fin n) (S : Set H) :
    hopAt hop x i S = hopSet hop (Function.update (fun j ↦ {x j}) i S) := by
  ext z; simp only [mem_hopAt_iff, mem_hopSet_iff]
  constructor
  · rintro ⟨y, hy, hz⟩
    refine ⟨Function.update x i y, fun j ↦ ?_, hz⟩
    by_cases hj : j = i
    · subst hj; simpa using hy
    · simp [hj]
  · rintro ⟨v, hv, hz⟩
    refine ⟨v i, ?_, ?_⟩
    · have := hv i; simpa using this
    · convert hz using 2
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · have hne : x j = v j := (by simpa [hj] using hv j : v j = x j).symm
        simp [hj, hne]

/-- Extracts the length-`n` window starting at index `k` from `v : Fin (n + (n - 1)) → H`. -/
def slice (n : ℕ) (k : Fin n) (v : Fin (n + (n - 1)) → H) : Fin n → H :=
  fun t ↦ v ⟨k.val + t.val, by omega⟩

/-- Definitional unfolding of `NaryHyperop.slice`. -/
lemma slice_def (n : ℕ) (k : Fin n) (v : Fin (n + (n - 1)) → H) :
    slice n k v = fun t ↦ v ⟨k.val + t.val, by omega⟩ := rfl

/-- Evaluation of `NaryHyperop.slice`. -/
@[simp, grind =] lemma slice_apply (n : ℕ) (k t : Fin n) (v : Fin (n + (n - 1)) → H) :
    slice n k v t = v ⟨k.val + t.val, by omega⟩ := rfl

/-- Replaces the length-`n` window starting at `k` in `v : Fin (n + (n - 1)) → H`
by the single element `y`, producing an `n`-tuple. -/
def splice (n : ℕ) (k : Fin n) (v : Fin (n + (n - 1)) → H) (y : H) : Fin n → H :=
  fun t ↦ if t.val < k.val then v ⟨t.val, by omega⟩
    else if t.val = k.val then y
    else v ⟨t.val + (n - 1), by omega⟩

/-- Definitional unfolding of `NaryHyperop.splice`. -/
lemma splice_def (n : ℕ) (k : Fin n) (v : Fin (n + (n - 1)) → H) (y : H) :
    splice n k v y = fun t ↦ if t.val < k.val then v ⟨t.val, by omega⟩
      else if t.val = k.val then y
      else v ⟨t.val + (n - 1), by omega⟩ := rfl

/-- Evaluation of `NaryHyperop.splice` at `k` returns `y`. -/
@[simp, grind =] lemma splice_self (n : ℕ) (k : Fin n) (v : Fin (n + (n - 1)) → H) (y : H) :
    splice n k v y k = y := by
  simp [splice_def]

/-- Nested $n$-ary hyperoperation evaluation at position `k`:
`hop(v_0, ..., v_{k-1}, hop(v_k, ..., v_{k+n-1}), v_{k+n}, ..., v_{2n-2})`. -/
def nestAt (hop : (Fin n → H) → Set H) (k : Fin n) (v : Fin (n + (n - 1)) → H) : Set H :=
  hopAt hop (splice n k v (v ⟨k.val, by omega⟩)) k (hop (slice n k v))

/-- Definitional unfolding of `NaryHyperop.nestAt`. -/
lemma nestAt_def (hop : (Fin n → H) → Set H) (k : Fin n) (v : Fin (n + (n - 1)) → H) :
    nestAt hop k v = hopAt hop (splice n k v (v ⟨k.val, by omega⟩)) k (hop (slice n k v)) := rfl

/-- Membership characterization for `NaryHyperop.nestAt`. -/
@[simp, grind =] lemma mem_nestAt_iff {hop : (Fin n → H) → Set H} {k : Fin n}
    {v : Fin (n + (n - 1)) → H} {z : H} :
    z ∈ nestAt hop k v ↔ ∃ y ∈ hop (slice n k v), z ∈ hop (splice n k v y) := by
  simp only [nestAt_def, mem_hopAt_iff]
  constructor
  · rintro ⟨y, hy, hz⟩
    refine ⟨y, hy, ?_⟩
    convert hz using 2
    ext t
    by_cases ht : t = k
    · subst ht; simp
    · simp [splice_def, ht, Fin.val_ne_of_ne ht]
  · rintro ⟨y, hy, hz⟩
    refine ⟨y, hy, ?_⟩
    convert hz using 2
    ext t
    by_cases ht : t = k
    · subst ht; simp
    · simp [splice_def, ht, Fin.val_ne_of_ne ht]

end Liftings

section Predicates
variable {H : Type*} {n : ℕ}

/-- An $n$-ary hyperoperation is total if every hyperproduct `hop x` is nonempty. -/
def IsTotal (hop : (Fin n → H) → Set H) : Prop := ∀ x : Fin n → H, (hop x).Nonempty

/-- Definitional unfolding of `NaryHyperop.IsTotal`. -/
lemma isTotal_def (hop : (Fin n → H) → Set H) :
    IsTotal hop = ∀ x : Fin n → H, (hop x).Nonempty := rfl

/-- Characterization of `NaryHyperop.IsTotal`. -/
@[grind =] lemma isTotal_iff {hop : (Fin n → H) → Set H} :
    IsTotal hop ↔ ∀ x : Fin n → H, (hop x).Nonempty := Iff.rfl

/-- An $n$-ary hyperoperation is commutative if it is invariant under permutations of `Fin n`. -/
def IsComm (hop : (Fin n → H) → Set H) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → H), hop (x ∘ σ) = hop x

/-- Definitional unfolding of `NaryHyperop.IsComm`. -/
lemma isComm_def (hop : (Fin n → H) → Set H) :
    IsComm hop = ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → H), hop (x ∘ σ) = hop x := rfl

/-- Characterization of `NaryHyperop.IsComm`. -/
@[grind =] lemma isComm_iff {hop : (Fin n → H) → Set H} :
    IsComm hop ↔ ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → H), hop (x ∘ σ) = hop x := Iff.rfl

/-- An $n$-ary hyperoperation is associative if all nested compositions `nestAt hop i v` agree. -/
def IsAssoc (hop : (Fin n → H) → Set H) : Prop :=
  ∀ (i j : Fin n) (v : Fin (n + (n - 1)) → H), nestAt hop i v = nestAt hop j v

/-- Definitional unfolding of `NaryHyperop.IsAssoc`. -/
lemma isAssoc_def (hop : (Fin n → H) → Set H) :
    IsAssoc hop =
      ∀ (i j : Fin n) (v : Fin (n + (n - 1)) → H), nestAt hop i v = nestAt hop j v := rfl

/-- Characterization of `NaryHyperop.IsAssoc`. -/
@[grind =] lemma isAssoc_iff {hop : (Fin n → H) → Set H} :
    IsAssoc hop ↔ ∀ (i j : Fin n) (v : Fin (n + (n - 1)) → H),
      nestAt hop i v = nestAt hop j v := Iff.rfl

/-- An $n$-ary hyperoperation satisfies the quasihypergroup (reproduction) axiom if for every
`a : Fin n → H`, `b : H`, and `i : Fin n`, there exists `x : H` with
`b ∈ hop (Function.update a i x)`. -/
def IsQuasihypergroup (hop : (Fin n → H) → Set H) : Prop :=
  ∀ (a : Fin n → H) (b : H) (i : Fin n), ∃ x : H, b ∈ hop (Function.update a i x)

/-- Definitional unfolding of `NaryHyperop.IsQuasihypergroup`. -/
lemma isQuasihypergroup_def (hop : (Fin n → H) → Set H) :
    IsQuasihypergroup hop =
      ∀ (a : Fin n → H) (b : H) (i : Fin n), ∃ x : H, b ∈ hop (Function.update a i x) := rfl

/-- Characterization of `NaryHyperop.IsQuasihypergroup`. -/
@[grind =] lemma isQuasihypergroup_iff {hop : (Fin n → H) → Set H} :
    IsQuasihypergroup hop ↔
      ∀ (a : Fin n → H) (b : H) (i : Fin n), ∃ x : H, b ∈ hop (Function.update a i x) := Iff.rfl

/-- An $n$-ary hypergroup predicate: total, associative, and quasihypergroup. -/
def IsHypergroup (hop : (Fin n → H) → Set H) : Prop :=
  IsTotal hop ∧ IsAssoc hop ∧ IsQuasihypergroup hop

/-- Definitional unfolding of `NaryHyperop.IsHypergroup`. -/
lemma isHypergroup_def (hop : (Fin n → H) → Set H) :
    IsHypergroup hop = (IsTotal hop ∧ IsAssoc hop ∧ IsQuasihypergroup hop) := rfl

/-- Characterization of `NaryHyperop.IsHypergroup`. -/
@[grind =] lemma isHypergroup_iff {hop : (Fin n → H) → Set H} :
    IsHypergroup hop ↔ IsTotal hop ∧ IsAssoc hop ∧ IsQuasihypergroup hop := Iff.rfl

/-- An element `e : H` is a scalar neutral element of `hop` if `hop (e,...,x,...,e) = {x}`
for every slot `i : Fin n` and every `x : H`. -/
def IsScalarNeutral (hop : (Fin n → H) → Set H) (e : H) : Prop :=
  ∀ (i : Fin n) (x : H), hop (constWith n e i x) = {x}

/-- Definitional unfolding of `NaryHyperop.IsScalarNeutral`. -/
lemma isScalarNeutral_def (hop : (Fin n → H) → Set H) (e : H) :
    IsScalarNeutral hop e = ∀ (i : Fin n) (x : H), hop (constWith n e i x) = {x} := rfl

/-- Characterization of `NaryHyperop.IsScalarNeutral`. -/
@[grind =] lemma isScalarNeutral_iff {hop : (Fin n → H) → Set H} {e : H} :
    IsScalarNeutral hop e ↔ ∀ (i : Fin n) (x : H), hop (constWith n e i x) = {x} := Iff.rfl

/-- A nonempty subset `B ⊆ H` is an $n$-ary subhypergroup if it is closed under `hop`
and every equation `b ∈ hop (Function.update a i x)` with `a : Fin n → B`, `b ∈ B` has
a solution `x ∈ B`. -/
def IsSubhypergroup (hop : (Fin n → H) → Set H) (B : Set H) : Prop :=
  B.Nonempty ∧
    (∀ a : Fin n → H, (∀ j, a j ∈ B) → hop a ⊆ B) ∧
    (∀ (a : Fin n → H), (∀ j, a j ∈ B) → ∀ b ∈ B, ∀ i : Fin n, ∃ x ∈ B,
      b ∈ hop (Function.update a i x))

/-- Definitional unfolding of `NaryHyperop.IsSubhypergroup`. -/
lemma isSubhypergroup_def (hop : (Fin n → H) → Set H) (B : Set H) :
    IsSubhypergroup hop B = (B.Nonempty ∧
      (∀ a : Fin n → H, (∀ j, a j ∈ B) → hop a ⊆ B) ∧
      (∀ (a : Fin n → H), (∀ j, a j ∈ B) → ∀ b ∈ B, ∀ i : Fin n, ∃ x ∈ B,
        b ∈ hop (Function.update a i x))) := rfl

/-- Characterization of `NaryHyperop.IsSubhypergroup`. -/
@[grind =] lemma isSubhypergroup_iff {hop : (Fin n → H) → Set H} {B : Set H} :
    IsSubhypergroup hop B ↔
      B.Nonempty ∧
      (∀ a : Fin n → H, (∀ j, a j ∈ B) → hop a ⊆ B) ∧
      (∀ (a : Fin n → H), (∀ j, a j ∈ B) → ∀ b ∈ B, ∀ i : Fin n, ∃ x ∈ B,
        b ∈ hop (Function.update a i x)) := Iff.rfl

end Predicates
end NaryHyperop

/-! ### Section 3: Single-Valued $n$-ary Multiplication Liftings and Predicates -/

namespace NaryMulop
section Liftings
variable {R : Type*} {m n : ℕ}

/-- Setwise lifting of a single-valued $n$-ary operation to an $n$-tuple of subsets of `R`. -/
def nmulSet (nop : (Fin n → R) → R) (A : Fin n → Set R) : Set R :=
  {z | ∃ x : Fin n → R, (∀ i, x i ∈ A i) ∧ nop x = z}

/-- Definitional unfolding of `NaryMulop.nmulSet`. -/
lemma nmulSet_def (nop : (Fin n → R) → R) (A : Fin n → Set R) :
    nmulSet nop A = {z | ∃ x : Fin n → R, (∀ i, x i ∈ A i) ∧ nop x = z} := rfl

/-- Membership characterization for `NaryMulop.nmulSet`. -/
@[simp, grind =] lemma mem_nmulSet_iff {nop : (Fin n → R) → R} {A : Fin n → Set R} {z : R} :
    z ∈ nmulSet nop A ↔ ∃ x : Fin n → R, (∀ i, x i ∈ A i) ∧ nop x = z := Iff.rfl

/-- Single-slot set lifting of `nop`: evaluates `nop` with set `S` at slot `i` in `x`. -/
def nmulAt (nop : (Fin n → R) → R) (x : Fin n → R) (i : Fin n) (S : Set R) : Set R :=
  (fun y ↦ nop (Function.update x i y)) '' S

/-- Definitional unfolding of `NaryMulop.nmulAt`. -/
lemma nmulAt_def (nop : (Fin n → R) → R) (x : Fin n → R) (i : Fin n) (S : Set R) :
    nmulAt nop x i S = (fun y ↦ nop (Function.update x i y)) '' S := rfl

/-- Membership characterization for `NaryMulop.nmulAt`. -/
@[simp, grind =] lemma mem_nmulAt_iff {nop : (Fin n → R) → R} {x : Fin n → R} {i : Fin n}
    {S : Set R} {z : R} :
    z ∈ nmulAt nop x i S ↔ ∃ y ∈ S, nop (Function.update x i y) = z := Iff.rfl

/-- Nested single-valued $n$-ary composition at position `k`. -/
def nestAt (nop : (Fin n → R) → R) (k : Fin n) (v : Fin (n + (n - 1)) → R) : R :=
  nop (NaryHyperop.splice n k v (nop (NaryHyperop.slice n k v)))

/-- Definitional unfolding of `NaryMulop.nestAt`. -/
lemma nestAt_def (nop : (Fin n → R) → R) (k : Fin n) (v : Fin (n + (n - 1)) → R) :
    nestAt nop k v = nop (NaryHyperop.splice n k v (nop (NaryHyperop.slice n k v))) := rfl

/-- Single-valued $n$-ary associativity: all nested compositions `nestAt nop i v` agree. -/
def IsAssoc (nop : (Fin n → R) → R) : Prop :=
  ∀ (i j : Fin n) (v : Fin (n + (n - 1)) → R), nestAt nop i v = nestAt nop j v

/-- Single-valued $n$-ary commutativity: invariance under permutations of `Fin n`. -/
def IsComm (nop : (Fin n → R) → R) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → R), nop (x ∘ σ) = nop x

/-- Single-valued zero-absorption predicate in every slot. -/
def IsZero (nop : (Fin n → R) → R) (z : R) : Prop :=
  ∀ (x : Fin n → R) (i : Fin n), nop (Function.update x i z) = z

/-- Single-valued scalar identity predicate in every slot. -/
def IsOne (nop : (Fin n → R) → R) (e : R) : Prop :=
  ∀ (i : Fin n) (x : R), nop (constWith n e i x) = x

/-- Distributivity of an $n$-ary operation `nop` over an $m$-ary hyperoperation `hop`. -/
def IsDistributive (nop : (Fin n → R) → R) (hop : (Fin m → R) → Set R) : Prop :=
  ∀ (a : Fin n → R) (i : Fin n) (x : Fin m → R),
    nmulAt nop a i (hop x) = hop (fun j ↦ nop (Function.update a i (x j)))

end Liftings
end NaryMulop

/-! ### Section 4: Algebraic Typeclass Hierarchy for Krasner $(m,n)$-Hyperrings -/

/-- Carrier equipped with an $m$-ary set-valued hyperaddition `hadd : (Fin m → H) → Set H`. -/
class NaryHyperAdd (H : Type*) (m : ℕ) where
  /-- The $m$-ary hyperaddition operation. -/
  hadd : (Fin m → H) → Set H

/-- Setwise lifting of `NaryHyperAdd.hadd`. -/
def nhaddSet {H : Type*} {m : ℕ} [NaryHyperAdd H m] (A : Fin m → Set H) : Set H :=
  NaryHyperop.hopSet NaryHyperAdd.hadd A

/-- Definitional unfolding of `nhaddSet`. -/
lemma nhaddSet_def {H : Type*} {m : ℕ} [NaryHyperAdd H m] (A : Fin m → Set H) :
    nhaddSet A = NaryHyperop.hopSet NaryHyperAdd.hadd A := rfl

/-- Membership characterization for `nhaddSet`. -/
@[simp, grind =] lemma mem_nhaddSet_iff {H : Type*} {m : ℕ} [NaryHyperAdd H m]
    {A : Fin m → Set H} {z : H} :
    z ∈ nhaddSet A ↔ ∃ x : Fin m → H, (∀ i, x i ∈ A i) ∧ z ∈ NaryHyperAdd.hadd x := by
  simp [nhaddSet_def]

/-- Single-slot set insertion in `NaryHyperAdd.hadd`. -/
def nhaddAt {H : Type*} {m : ℕ} [NaryHyperAdd H m] (x : Fin m → H) (i : Fin m)
    (S : Set H) : Set H :=
  NaryHyperop.hopAt NaryHyperAdd.hadd x i S

/-- Definitional unfolding of `nhaddAt`. -/
lemma nhaddAt_def {H : Type*} {m : ℕ} [NaryHyperAdd H m] (x : Fin m → H) (i : Fin m)
    (S : Set H) :
    nhaddAt x i S = NaryHyperop.hopAt NaryHyperAdd.hadd x i S := rfl

/-- Membership characterization for `nhaddAt`. -/
@[simp, grind =] lemma mem_nhaddAt_iff {H : Type*} {m : ℕ} [NaryHyperAdd H m]
    {x : Fin m → H} {i : Fin m} {S : Set H} {z : H} :
    z ∈ nhaddAt x i S ↔ ∃ y ∈ S, z ∈ NaryHyperAdd.hadd (Function.update x i y) := by
  simp [nhaddAt_def]

/-- An $m$-ary semihypergroup: total and associative $m$-ary hyperaddition. -/
class NarySemihypergroup (H : Type*) (m : ℕ) extends NaryHyperAdd H m where
  /-- Every hyperaddition output is nonempty. -/
  hadd_total : NaryHyperop.IsTotal hadd
  /-- Hyperaddition is associative across all nesting positions. -/
  hadd_assoc : NaryHyperop.IsAssoc hadd

/-- An $m$-ary hypergroup: an $m$-ary semihypergroup satisfying reproduction (solvability). -/
class NaryHypergroup (H : Type*) (m : ℕ) extends NarySemihypergroup H m where
  /-- Reproduction / solvability in every slot. -/
  hadd_quasi : NaryHyperop.IsQuasihypergroup hadd

/-- A canonical $m$-ary hypergroup ($m \ge 2$): a commutative $m$-ary hypergroup with unique
scalar identity `0` and unique additive inverse `-x` satisfying the reversibility axiom. -/
class CanonicalNaryHypergroup (H : Type*) (m : ℕ) extends NaryHypergroup H m, Zero H, Neg H where
  /-- Arity lower bound `2 ≤ m`. -/
  two_le_m : 2 ≤ m
  /-- Commutativity of $m$-ary hyperaddition. -/
  hadd_comm : NaryHyperop.IsComm hadd
  /-- `0` is a scalar identity in every slot. -/
  zero_scalar : NaryHyperop.IsScalarNeutral hadd (0 : H)
  /-- Existence of additive inverse: `0 ∈ f(x, -x, 0^(m-2))`. -/
  zero_mem_hadd_neg : ∀ x : H, (0 : H) ∈ hadd (pairConst m x (-x) 0)
  /-- Uniqueness of additive inverse: `0 ∈ f(x, y, 0^(m-2)) → y = -x`. -/
  neg_unique : ∀ x y : H, (0 : H) ∈ hadd (pairConst m x y 0) → y = -x
  /-- Reversibility: `x ∈ f(v) → v i ∈ f(x, -(v 0), ..., -(v (i-1)), -(v (i+1)), ...)`. -/
  hadd_rev : ∀ (x : H) (v : Fin m → H) (i : Fin m),
    x ∈ hadd v → v i ∈ hadd (Function.update (fun j ↦ -(v j)) i x)

/-- Carrier equipped with a single-valued $n$-ary multiplication `nmul : (Fin n → R) → R`. -/
class NaryMul (R : Type*) (n : ℕ) where
  /-- The $n$-ary multiplication operation. -/
  nmul : (Fin n → R) → R

/-- Setwise lifting of `NaryMul.nmul`. -/
def nmulSet {R : Type*} {n : ℕ} [NaryMul R n] (A : Fin n → Set R) : Set R :=
  NaryMulop.nmulSet NaryMul.nmul A

/-- Definitional unfolding of `nmulSet`. -/
lemma nmulSet_def {R : Type*} {n : ℕ} [NaryMul R n] (A : Fin n → Set R) :
    nmulSet A = NaryMulop.nmulSet NaryMul.nmul A := rfl

/-- Membership characterization for `nmulSet`. -/
@[simp, grind =] lemma mem_nmulSet_iff {R : Type*} {n : ℕ} [NaryMul R n]
    {A : Fin n → Set R} {z : R} :
    z ∈ nmulSet A ↔ ∃ x : Fin n → R, (∀ i, x i ∈ A i) ∧ NaryMul.nmul x = z := Iff.rfl

/-- Single-slot set insertion in `NaryMul.nmul`. -/
def nmulAt {R : Type*} {n : ℕ} [NaryMul R n] (x : Fin n → R) (i : Fin n) (S : Set R) : Set R :=
  NaryMulop.nmulAt NaryMul.nmul x i S

/-- Definitional unfolding of `nmulAt`. -/
lemma nmulAt_def {R : Type*} {n : ℕ} [NaryMul R n] (x : Fin n → R) (i : Fin n) (S : Set R) :
    nmulAt x i S = NaryMulop.nmulAt NaryMul.nmul x i S := rfl

/-- Membership characterization for `nmulAt`. -/
@[simp, grind =] lemma mem_nmulAt_iff {R : Type*} {n : ℕ} [NaryMul R n]
    {x : Fin n → R} {i : Fin n} {S : Set R} {z : R} :
    z ∈ nmulAt x i S ↔ ∃ y ∈ S, NaryMul.nmul (Function.update x i y) = z := Iff.rfl

/-- An $n$-ary semigroup: associative single-valued $n$-ary multiplication. -/
class NarySemigroup (R : Type*) (n : ℕ) extends NaryMul R n where
  /-- Associativity across all nesting positions. -/
  nmul_assoc : NaryMulop.IsAssoc nmul

/-- A commutative $n$-ary semigroup: associative and permutation-invariant $n$-ary
multiplication. -/
class CommNarySemigroup (R : Type*) (n : ℕ) extends NarySemigroup R n where
  /-- Permutation invariance of `nmul`. -/
  nmul_comm : NaryMulop.IsComm nmul

/-- A Krasner $(m,n)$-hyperring: compatibility mixin linking a canonical $m$-ary hypergroup
`(R, hadd, 0, -)` and an $n$-ary semigroup `(R, nmul)` (`n ≥ 1`) via zero absorption and
bilateral distributivity. -/
class KrasnerMNHyperring (R : Type*) (m n : ℕ)
    [CanonicalNaryHypergroup R m] [NarySemigroup R n] : Prop where
  /-- Arity lower bound `1 ≤ n`. -/
  one_le_n : 1 ≤ n
  /-- `nmul` distributes over `hadd` in every slot. -/
  nmul_hadd : NaryMulop.IsDistributive (NaryMul.nmul (R := R) (n := n))
    (NaryHyperAdd.hadd (H := R) (m := m))
  /-- `0` is a zero (absorbing) element for `nmul` in every slot. -/
  zero_nmul : NaryMulop.IsZero (NaryMul.nmul (R := R) (n := n)) (0 : R)

/-- A commutative Krasner $(m,n)$-hyperring: a Krasner $(m,n)$-hyperring over a
commutative $n$-ary semigroup. -/
class CommKrasnerMNHyperring (R : Type*) (m n : ℕ)
    [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] : Prop
    extends KrasnerMNHyperring R m n

/-- A unital commutative Krasner $(m,n)$-hyperring ($n \ge 2$): a commutative Krasner
$(m,n)$-hyperring equipped with a multiplicative scalar identity `1 : R`. -/
class UnitalCommKrasnerMNHyperring (R : Type*) (m n : ℕ)
    [CanonicalNaryHypergroup R m] [CommNarySemigroup R n] [One R] : Prop
    extends CommKrasnerMNHyperring R m n where
  /-- Arity lower bound `2 ≤ n` for two-element products `g(a, b, 1^(n-2))`. -/
  two_le_n : 2 ≤ n
  /-- `1` is a scalar identity for `nmul` in every slot. -/
  nmul_one : NaryMulop.IsOne (NaryMul.nmul (R := R) (n := n)) (1 : R)

end Hyperstructure.Nary

end
