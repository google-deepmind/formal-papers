module

public import Mathlib.Order.WellFoundedSet

/-!
# Sequence Trees and the Kleene–Brouwer Linear Order

This module formalizes prefix-closed sequence trees `List.IsSeqTree` and infinite branches
`List.HasInfiniteBranch` over an alphabet `α`, and defines the strict and weak Kleene–Brouwer
orderings `List.kleeneBrouwerLT` and `List.kleeneBrouwerLE` on `List α` together with the
linear-ordered wrapper type `List.KleeneBrouwer α` (with top element `[]` and no bottom over any
nonempty alphabet).

## Main declarations

- `List.take_ofFn_of_le`: truncation identity for initial prefixes `List.ofFn` of `ℕ`-indexed
  sequences.
- `List.IsSeqTree`, `List.HasInfiniteBranch`, `List.IsSeqTree.inter`, `List.IsSeqTree.union`,
  `List.isSeqTree_iff_nil_mem_and_append_singleton`, `List.HasInfiniteBranch.mono`,
  `List.HasInfiniteBranch.nil_mem`: prefix-closed sequence trees on `Set (List α)`, closure and
  one-step characterizations, infinite branches `ℕ → α`, and nontrivial witnesses.
- `List.kleeneBrouwerLT`, `List.kleeneBrouwerLE`, `List.KleeneBrouwer`,
  `List.KleeneBrouwer.instLinearOrder`, `List.KleeneBrouwer.instOrderTop`,
  `List.KleeneBrouwer.instNoBotOrder`,
  `List.KleeneBrouwer.wellFoundedOn_iff_wellFoundedOn_kleeneBrouwerLT`: the decidable
  Kleene–Brouwer linear ordering on finite sequences `List α`, prefix-comparison laws, and its
  dedicated wrapper type `List.KleeneBrouwer α`.
-/

@[expose] public section

namespace List

section SequencePrefixes

universe u

/-- Truncating the length-$m$ initial prefix of $f : \mathbb{N} \to \alpha$ to length $n \le m$
recovers the length-$n$ initial prefix of $f$. -/
theorem take_ofFn_of_le {α : Type u} (f : ℕ → α) {n m : ℕ} (hnm : n ≤ m) :
    (List.ofFn (fun i : Fin m ↦ f i)).take n = List.ofFn (fun i : Fin n ↦ f i) :=
  List.ext_getElem (by simp [hnm]) (by simp)

end SequencePrefixes

section SequenceTrees

universe u

variable {α : Type u}

/-- A subset $T \subseteq \mathrm{List}\;\alpha$ is a prefix-closed sequence tree if it contains
the empty sequence $[]$ and is closed under taking prefixes
($\sigma \mathbin{+\!+} \tau \in T \implies \sigma \in T$). -/
def IsSeqTree (T : Set (List α)) : Prop :=
  [] ∈ T ∧ ∀ ⦃σ τ : List α⦄, σ ++ τ ∈ T → σ ∈ T

/-- Definitional unfolding of `List.IsSeqTree`. -/
lemma isSeqTree_def (T : Set (List α)) :
    IsSeqTree T = ([] ∈ T ∧ ∀ ⦃σ τ : List α⦄, σ ++ τ ∈ T → σ ∈ T) :=
  rfl

/-- Characterization of `List.IsSeqTree` by root membership and prefix-closure. -/
@[simp, grind =]
theorem isSeqTree_iff {T : Set (List α)} :
    IsSeqTree T ↔ [] ∈ T ∧ ∀ ⦃σ τ : List α⦄, σ ++ τ ∈ T → σ ∈ T :=
  Iff.rfl

/-- Every sequence tree contains the empty list $[]$. -/
theorem IsSeqTree.nil_mem {T : Set (List α)} (hT : IsSeqTree T) : [] ∈ T :=
  hT.1

/-- Every sequence tree is nonempty, witnessed by $[]$. -/
theorem IsSeqTree.nonempty {T : Set (List α)} (hT : IsSeqTree T) : T.Nonempty :=
  ⟨[], hT.nil_mem⟩

/-- If $\sigma \mathbin{+\!+} \tau \in T$ in a sequence tree $T$, then $\sigma \in T$. -/
theorem IsSeqTree.mem_of_append_mem {T : Set (List α)} (hT : IsSeqTree T) {σ τ : List α}
    (h : σ ++ τ ∈ T) : σ ∈ T :=
  hT.2 h

/-- If $\sigma <+: \tau$ and $\tau \in T$ in a sequence tree $T$, then $\sigma \in T$. -/
theorem IsSeqTree.mem_of_isPrefix {T : Set (List α)} (hT : IsSeqTree T) {σ τ : List α}
    (hpref : σ <+: τ) (hτ : τ ∈ T) : σ ∈ T :=
  let ⟨_, h⟩ := hpref
  hT.mem_of_append_mem (h ▸ hτ)

/-- Every initial segment `σ.take n` of $\sigma \in T$ in a sequence tree belongs to $T$. -/
theorem IsSeqTree.take_mem {T : Set (List α)} (hT : IsSeqTree T) {σ : List α}
    (hσ : σ ∈ T) (n : ℕ) : σ.take n ∈ T :=
  hT.mem_of_isPrefix (σ.take_prefix n) hσ

/-- If $\sigma \mathbin{+\!+} [a] \in T$ in a sequence tree $T$, then $\sigma \in T$. -/
theorem IsSeqTree.mem_of_append_singleton {T : Set (List α)} (hT : IsSeqTree T) {σ : List α}
    {a : α} (h : σ ++ [a] ∈ T) : σ ∈ T :=
  hT.mem_of_append_mem h

/-- The intersection of two sequence trees is a sequence tree. -/
theorem IsSeqTree.inter {S T : Set (List α)} (hS : IsSeqTree S) (hT : IsSeqTree T) :
    IsSeqTree (S ∩ T) :=
  isSeqTree_iff.mpr ⟨⟨hS.nil_mem, hT.nil_mem⟩,
    fun _ _ h ↦ ⟨hS.mem_of_append_mem h.1, hT.mem_of_append_mem h.2⟩⟩

/-- The union of two sequence trees is a sequence tree. -/
theorem IsSeqTree.union {S T : Set (List α)} (hS : IsSeqTree S) (hT : IsSeqTree T) :
    IsSeqTree (S ∪ T) :=
  isSeqTree_iff.mpr ⟨Or.inl hS.nil_mem,
    fun _ _ h ↦ h.elim (Or.inl ∘ hS.mem_of_append_mem) (Or.inr ∘ hT.mem_of_append_mem)⟩

/-- One-step characterization: $T \subseteq \mathrm{List}\;\alpha$ is a sequence tree iff
$[] \in T$ and $\sigma \mathbin{+\!+} [a] \in T \to \sigma \in T$ for all $\sigma$ and $a$. -/
theorem isSeqTree_iff_nil_mem_and_append_singleton {T : Set (List α)} :
    IsSeqTree T ↔ [] ∈ T ∧ ∀ ⦃σ : List α⦄ ⦃a : α⦄, σ ++ [a] ∈ T → σ ∈ T := by
  refine ⟨fun hT ↦ ⟨hT.nil_mem, fun _ _ h ↦ hT.mem_of_append_singleton h⟩,
    fun ⟨hnil, hstep⟩ ↦ isSeqTree_iff.mpr ⟨hnil, ?_⟩⟩
  intro σ τ hστ
  induction τ generalizing σ with
  | nil => simpa using hστ
  | cons a τ ih => exact hstep (ih (by simpa [List.append_assoc] using hστ))

/-- The full tree `Set.univ` of all finite sequences in `List α` is a sequence tree. -/
theorem isSeqTree_univ (α : Type u) : IsSeqTree (Set.univ : Set (List α)) :=
  ⟨trivial, fun _ _ _ ↦ trivial⟩

/-- The root-only singleton `{[]}` is a prefix-closed sequence tree. -/
theorem isSeqTree_singleton_nil (α : Type u) : IsSeqTree ({[]} : Set (List α)) :=
  ⟨Set.mem_singleton [], fun _ _ h ↦
    Set.mem_singleton_iff.mpr (List.append_eq_nil_iff.mp (Set.mem_singleton_iff.mp h)).1⟩

/-- For any $a \in \alpha$, the two-element set `{[], [a]}` is a sequence tree. -/
theorem isSeqTree_pair_nil_singleton (a : α) :
    IsSeqTree ({[], [a]} : Set (List α)) := by
  refine isSeqTree_iff.mpr ⟨Set.mem_insert [] {[a]}, fun σ τ h ↦ ?_⟩
  rcases Set.mem_insert_iff.mp h with hnil | hsing
  · exact (List.append_eq_nil_iff.mp hnil).1 ▸ Set.mem_insert [] {[a]}
  · rw [Set.mem_singleton_iff] at hsing
    cases σ with
    | nil => exact Set.mem_insert [] {[a]}
    | cons b σ' =>
      simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at hsing
      rcases hsing with ⟨rfl, rfl, rfl⟩
      exact Set.mem_insert_of_mem [] (Set.mem_singleton [b])

/-- The empty subset of `List α` is not a sequence tree since it omits `[]`. -/
theorem not_isSeqTree_empty (α : Type u) : ¬ IsSeqTree (∅ : Set (List α)) :=
  fun h ↦ h.nil_mem

/-- No singleton `{a :: σ}` of a nonempty list is a sequence tree, since it omits $[]$. -/
theorem not_isSeqTree_singleton_cons (a : α) (σ : List α) :
    ¬ IsSeqTree ({a :: σ} : Set (List α)) :=
  fun h ↦ List.cons_ne_nil a σ (Set.mem_singleton_iff.mp h.nil_mem).symm

/-- On any alphabet `α`, there exists a sequence tree. -/
theorem exists_isSeqTree (α : Type u) : ∃ T : Set (List α), IsSeqTree T :=
  ⟨Set.univ, isSeqTree_univ α⟩

/-- On any alphabet `α`, `List.IsSeqTree` is non-tautological. -/
theorem exists_not_isSeqTree (α : Type u) : ∃ T : Set (List α), ¬ IsSeqTree T :=
  ⟨∅, not_isSeqTree_empty α⟩

/-- Over any nonempty alphabet `α`, there exists a sequence tree with at least two distinct
nodes. -/
theorem exists_isSeqTree_nontrivial (α : Type u) [Nonempty α] :
    ∃ T : Set (List α), T.Nontrivial ∧ IsSeqTree T := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨{[], [a]}, ⟨[], Set.mem_insert [] {[a]}, [a],
    Set.mem_insert_of_mem [] (Set.mem_singleton [a]), (List.cons_ne_nil a []).symm⟩,
    isSeqTree_pair_nil_singleton a⟩

/-- Over any nonempty alphabet `α`, there exists a nonempty set of lists that is not a sequence
tree. -/
theorem exists_not_isSeqTree_nonempty (α : Type u) [Nonempty α] :
    ∃ T : Set (List α), T.Nonempty ∧ ¬ IsSeqTree T := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨{[a]}, ⟨[a], Set.mem_singleton [a]⟩, not_isSeqTree_singleton_cons a []⟩

/-- A subset $T \subseteq \mathrm{List}\;\alpha$ has an infinite branch if there exists
$f : \mathbb{N} \to \alpha$ whose initial prefix of length $n$ belongs to $T$ for every
$n \in \mathbb{N}$. -/
def HasInfiniteBranch (T : Set (List α)) : Prop :=
  ∃ f : ℕ → α, ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ f i) ∈ T

/-- Definitional unfolding of `List.HasInfiniteBranch`. -/
lemma hasInfiniteBranch_def (T : Set (List α)) :
    HasInfiniteBranch T = ∃ f : ℕ → α, ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ f i) ∈ T :=
  rfl

/-- Characterization of `List.HasInfiniteBranch` via prefix sequences `List.ofFn`. -/
@[simp, grind =]
theorem hasInfiniteBranch_iff {T : Set (List α)} :
    HasInfiniteBranch T ↔ ∃ f : ℕ → α, ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ f i) ∈ T :=
  Iff.rfl

/-- $T \subseteq \mathrm{List}\;\alpha$ has no infinite branch iff every
$f : \mathbb{N} \to \alpha$ has a prefix outside $T$. -/
theorem not_hasInfiniteBranch_iff {T : Set (List α)} :
    ¬ HasInfiniteBranch T ↔ ∀ f : ℕ → α, ∃ n : ℕ, List.ofFn (fun i : Fin n ↦ f i) ∉ T := by
  rw [hasInfiniteBranch_iff]
  push Not
  rfl

/-- Monotonicity of `List.HasInfiniteBranch` with respect to set inclusion. -/
theorem HasInfiniteBranch.mono {S T : Set (List α)}
    (hST : S ⊆ T) (hS : HasInfiniteBranch S) : HasInfiniteBranch T :=
  let ⟨f, hf⟩ := hasInfiniteBranch_iff.mp hS
  hasInfiniteBranch_iff.mpr ⟨f, fun n ↦ hST (hf n)⟩

/-- Any set $T \subseteq \mathrm{List}\;\alpha$ admitting an infinite branch contains $[]$ as the
length-$0$ prefix. -/
theorem HasInfiniteBranch.nil_mem {T : Set (List α)} (h : HasInfiniteBranch T) : [] ∈ T := by
  rcases hasInfiniteBranch_iff.mp h with ⟨f, hf⟩
  simpa using hf 0

/-- Over any nonempty alphabet `α`, the full tree `Set.univ` has an infinite branch. -/
theorem hasInfiniteBranch_univ (α : Type u) [Nonempty α] :
    HasInfiniteBranch (Set.univ : Set (List α)) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨fun _ ↦ a, fun _ ↦ trivial⟩

/-- The empty set $\emptyset \subseteq \mathrm{List}\;\alpha$ has no infinite branch. -/
theorem not_hasInfiniteBranch_empty (α : Type u) : ¬ HasInfiniteBranch (∅ : Set (List α)) :=
  fun h ↦ h.nil_mem

/-- The root-only sequence tree `{[]}` has no infinite branch. -/
theorem not_hasInfiniteBranch_singleton_nil (α : Type u) :
    ¬ HasInfiniteBranch ({[]} : Set (List α)) := by
  rintro ⟨f, hf⟩
  have h1 := Set.mem_singleton_iff.mp (hf 1)
  simp at h1

/-- For any $a \in \alpha$, the two-node sequence tree `{[], [a]}` has no infinite branch. -/
theorem not_hasInfiniteBranch_pair_nil_singleton (a : α) :
    ¬ HasInfiniteBranch ({[], [a]} : Set (List α)) := by
  intro h
  rcases hasInfiniteBranch_iff.mp h with ⟨f, hf⟩
  have h2 := hf 2
  simp [List.ofFn_succ] at h2

/-- Over any nonempty alphabet `α`, there exists a sequence tree with an infinite branch. -/
theorem exists_hasInfiniteBranch (α : Type u) [Nonempty α] :
    ∃ T : Set (List α), IsSeqTree T ∧ HasInfiniteBranch T :=
  ⟨Set.univ, isSeqTree_univ α, hasInfiniteBranch_univ α⟩

/-- Over any alphabet `α`, there exists a sequence tree with no infinite branch. -/
theorem exists_not_hasInfiniteBranch (α : Type u) :
    ∃ T : Set (List α), IsSeqTree T ∧ ¬ HasInfiniteBranch T :=
  ⟨{[]}, isSeqTree_singleton_nil α, not_hasInfiniteBranch_singleton_nil α⟩

/-- Over any nonempty alphabet `α`, there exists a nontrivial sequence tree without an infinite
branch. -/
theorem exists_isSeqTree_nontrivial_not_hasInfiniteBranch (α : Type u) [Nonempty α] :
    ∃ T : Set (List α), T.Nontrivial ∧ IsSeqTree T ∧ ¬ HasInfiniteBranch T := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨{[], [a]}, ⟨[], Set.mem_insert [] {[a]}, [a],
    Set.mem_insert_of_mem [] (Set.mem_singleton [a]), (List.cons_ne_nil a []).symm⟩,
    isSeqTree_pair_nil_singleton a, not_hasInfiniteBranch_pair_nil_singleton a⟩

/-- Over any nontrivial alphabet `α`, there exists a proper sequence tree strictly smaller than
`Set.univ` that admits an infinite branch. -/
theorem exists_isSeqTree_ne_univ_hasInfiniteBranch (α : Type u) [Nontrivial α] :
    ∃ T : Set (List α), T ≠ Set.univ ∧ IsSeqTree T ∧ HasInfiniteBranch T := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨{σ : List α | ∀ x ∈ σ, x = a}, ?_,
    isSeqTree_iff.mpr ⟨by simp, fun σ τ h x hx ↦ h x (List.mem_append_left τ hx)⟩,
    hasInfiniteBranch_iff.mpr ⟨fun _ ↦ a, fun n ↦ by simp⟩⟩
  intro huniv
  have hmem : ([b] : List α) ∈ ({σ : List α | ∀ x ∈ σ, x = a} : Set (List α)) :=
    huniv ▸ Set.mem_univ [b]
  exact hab (hmem b List.mem_cons_self).symm

end SequenceTrees

section KleeneBrouwerOrder

universe u

/-- The strict Kleene–Brouwer ordering $<_{\mathrm{KB}}$ on finite sequences `List α` over a type
`α` equipped with `<`: $\sigma <_{\mathrm{KB}} \tau$ holds if and only if either $\tau$ is a proper
prefix of $\sigma$, or at the first index where $\sigma$ and $\tau$ differ, the entry of $\sigma$
is strictly less than the entry of $\tau$. -/
def kleeneBrouwerLT {α : Type u} [LT α] : List α → List α → Prop
  | [], _ => False
  | _ :: _, [] => True
  | a :: σ, b :: τ => a < b ∨ (a = b ∧ kleeneBrouwerLT σ τ)

/-- The empty sequence `[]` is the top element under `List.kleeneBrouwerLT`: `[]` is never strictly
below any sequence `σ`. -/
@[simp]
theorem not_kleeneBrouwerLT_nil {α : Type u} [LT α] (σ : List α) :
    ¬ kleeneBrouwerLT [] σ :=
  id

/-- Every nonempty sequence `a :: σ` is strictly below `[]` in `List.kleeneBrouwerLT`. -/
@[simp]
theorem kleeneBrouwerLT_cons_nil {α : Type u} [LT α] (a : α) (σ : List α) :
    kleeneBrouwerLT (a :: σ) [] :=
  trivial

/-- Recursive cons-comparison law for `List.kleeneBrouwerLT`. -/
@[simp, grind =]
theorem kleeneBrouwerLT_cons_cons {α : Type u} [LT α] (a b : α) (σ τ : List α) :
    kleeneBrouwerLT (a :: σ) (b :: τ) ↔ a < b ∨ (a = b ∧ kleeneBrouwerLT σ τ) :=
  Iff.rfl

/-- A sequence $\sigma$ is strictly Kleene–Brouwer below $[]$ if and only if $\sigma \ne []$. -/
theorem kleeneBrouwerLT_nil_right_iff {α : Type u} [LT α] {σ : List α} :
    kleeneBrouwerLT σ [] ↔ σ ≠ [] := by
  cases σ <;> simp

/-- Constructive decidability of `List.kleeneBrouwerLT` when equality and `<` on `α` are
decidable. -/
@[instance_reducible]
def instDecidableRelKleeneBrouwerLT {α : Type u} [LT α] [DecidableEq α] [DecidableLT α] :
    DecidableRel (kleeneBrouwerLT (α := α))
  | [], _ => isFalse id
  | _ :: _, [] => isTrue trivial
  | a :: σ, b :: τ =>
    let _ : Decidable (kleeneBrouwerLT σ τ) := instDecidableRelKleeneBrouwerLT σ τ
    inferInstanceAs (Decidable (a < b ∨ (a = b ∧ kleeneBrouwerLT σ τ)))

attribute [instance] instDecidableRelKleeneBrouwerLT

/-- The weak Kleene–Brouwer relation $\sigma \le_{\mathrm{KB}} \tau$, defined by
$\sigma <_{\mathrm{KB}} \tau \lor \sigma = \tau$. -/
def kleeneBrouwerLE {α : Type u} [LT α] (σ τ : List α) : Prop :=
  kleeneBrouwerLT σ τ ∨ σ = τ

/-- Definitional unfolding of `List.kleeneBrouwerLE`. -/
lemma kleeneBrouwerLE_def {α : Type u} [LT α] (σ τ : List α) :
    kleeneBrouwerLE σ τ = (kleeneBrouwerLT σ τ ∨ σ = τ) :=
  rfl

/-- Characterization of `List.kleeneBrouwerLE` as strict inequality or equality. -/
@[simp, grind =]
theorem kleeneBrouwerLE_iff {α : Type u} [LT α] {σ τ : List α} :
    kleeneBrouwerLE σ τ ↔ kleeneBrouwerLT σ τ ∨ σ = τ :=
  Iff.rfl

/-- Constructive decidability of `List.kleeneBrouwerLE` when equality and `<` on `α` are
decidable. -/
@[instance_reducible, instance]
def instDecidableRelKleeneBrouwerLE {α : Type u} [LT α] [DecidableEq α] [DecidableLT α] :
    DecidableRel (kleeneBrouwerLE (α := α)) :=
  fun σ τ ↦ inferInstanceAs (Decidable (kleeneBrouwerLT σ τ ∨ σ = τ))

/-- Reflexivity of `List.kleeneBrouwerLE`. -/
theorem kleeneBrouwerLE_refl {α : Type u} [LT α] (σ : List α) : kleeneBrouwerLE σ σ :=
  kleeneBrouwerLE_iff.mpr (Or.inr rfl)

/-- Every finite sequence $\sigma$ is weakly Kleene–Brouwer below $[]$. -/
theorem kleeneBrouwerLE_nil_right {α : Type u} [LT α] (σ : List α) : kleeneBrouwerLE σ [] := by
  cases σ with
  | nil => exact kleeneBrouwerLE_refl []
  | cons a σ => exact kleeneBrouwerLE_iff.mpr (Or.inl (kleeneBrouwerLT_cons_nil a σ))

/-- Every nonempty sequence $a :: \sigma$ is weakly Kleene–Brouwer below $[]$. -/
theorem kleeneBrouwerLE_cons_nil {α : Type u} [LT α] (a : α) (σ : List α) :
    kleeneBrouwerLE (a :: σ) [] :=
  kleeneBrouwerLE_iff.mpr (Or.inl (kleeneBrouwerLT_cons_nil a σ))

/-- The empty sequence $[]$ is never weakly Kleene–Brouwer below any nonempty sequence
$a :: \sigma$. -/
theorem not_kleeneBrouwerLE_nil_cons {α : Type u} [LT α] (a : α) (σ : List α) :
    ¬ kleeneBrouwerLE [] (a :: σ) := by
  rw [kleeneBrouwerLE_iff]
  rintro (hlt | heq)
  · exact not_kleeneBrouwerLT_nil (a :: σ) hlt
  · exact List.cons_ne_nil a σ heq.symm

/-- Shift-invariance of the strict Kleene–Brouwer ordering under prepending a common prefix. -/
@[simp, grind =]
theorem kleeneBrouwerLT_append_left_iff {α : Type u} [Preorder α] (σ τ₁ τ₂ : List α) :
    kleeneBrouwerLT (σ ++ τ₁) (σ ++ τ₂) ↔ kleeneBrouwerLT τ₁ τ₂ := by
  induction σ with
  | nil => rfl
  | cons a σ ih => simp [ih]

/-- Shift-invariance of `List.kleeneBrouwerLE` under prepending a common prefix $\sigma$. -/
@[grind =]
theorem kleeneBrouwerLE_append_left_iff {α : Type u} [Preorder α] (σ τ₁ τ₂ : List α) :
    kleeneBrouwerLE (σ ++ τ₁) (σ ++ τ₂) ↔ kleeneBrouwerLE τ₁ τ₂ := by
  simp [kleeneBrouwerLE_iff]

/-- Extending any sequence $\sigma$ by a nonempty suffix $\tau \ne []$ produces a strictly smaller
sequence in the Kleene–Brouwer ordering: $\sigma \mathbin{+\!+} \tau <_{\mathrm{KB}} \sigma$. -/
theorem kleeneBrouwerLT_append_of_ne_nil {α : Type u} [Preorder α] (σ : List α) {τ : List α}
    (hτ : τ ≠ []) : kleeneBrouwerLT (σ ++ τ) σ := by
  have h := (kleeneBrouwerLT_append_left_iff σ τ []).mpr
  rw [List.append_nil] at h
  apply h
  cases τ with
  | nil => exact False.elim (hτ rfl)
  | cons _ _ => exact trivial

/-- Extending a sequence $\sigma$ by a single entry $i \in \alpha$ produces a strictly smaller
sequence in the Kleene–Brouwer ordering: $\sigma \mathbin{+\!+} [i] <_{\mathrm{KB}} \sigma$. -/
theorem kleeneBrouwerLT_append_singleton {α : Type u} [Preorder α] (σ : List α) (i : α) :
    kleeneBrouwerLT (σ ++ [i]) σ :=
  kleeneBrouwerLT_append_of_ne_nil σ (List.cons_ne_nil i [])

/-- If $\tau$ is a proper prefix of $\sigma$ ($\tau <+: \sigma$ and $\sigma \ne \tau$), then
$\sigma <_{\mathrm{KB}} \tau$. -/
theorem kleeneBrouwerLT_of_isPrefix_ne {α : Type u} [Preorder α] {σ τ : List α}
    (hpref : τ <+: σ) (hne : σ ≠ τ) : kleeneBrouwerLT σ τ := by
  rcases hpref with ⟨w, rfl⟩
  exact kleeneBrouwerLT_append_of_ne_nil τ (fun hw ↦ hne (by simp [hw]))

/-- Prefix antitone property: if $\tau <+: \sigma$, then $\sigma \le_{\mathrm{KB}} \tau$. -/
theorem kleeneBrouwerLE_of_isPrefix {α : Type u} [Preorder α] {σ τ : List α}
    (hpref : τ <+: σ) : kleeneBrouwerLE σ τ := by
  by_cases h : σ = τ
  · exact kleeneBrouwerLE_iff.mpr (Or.inr h)
  · exact kleeneBrouwerLE_iff.mpr (Or.inl (kleeneBrouwerLT_of_isPrefix_ne hpref h))

/-- If $\sigma_1 <+: \tau$, $\sigma_1 <_{\mathrm{KB}} \sigma_2$, and $|\sigma_2| \le |\sigma_1|$,
then $\tau <_{\mathrm{KB}} \sigma_2$. -/
theorem kleeneBrouwerLT_of_isPrefix_of_length_le {α : Type u} [LT α] {σ₁ σ₂ τ : List α}
    (hpref : σ₁ <+: τ) (hlt : kleeneBrouwerLT σ₁ σ₂) (hlen : σ₂.length ≤ σ₁.length) :
    kleeneBrouwerLT τ σ₂ := by
  induction σ₁ generalizing σ₂ τ with
  | nil => exact False.elim (not_kleeneBrouwerLT_nil σ₂ hlt)
  | cons a σ₁ ih =>
    rcases hpref with ⟨w, rfl⟩
    cases σ₂ with
    | nil => exact kleeneBrouwerLT_cons_nil a (σ₁ ++ w)
    | cons b σ₂ =>
      simp only [List.cons_append, kleeneBrouwerLT_cons_cons] at hlt ⊢
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      exact hlt.elim Or.inl (fun ⟨rfl, hlt'⟩ ↦ Or.inr ⟨rfl, ih ⟨w, rfl⟩ hlt' hlen⟩)

/-- If $\sigma_1 <+: \tau$, $\sigma_1 <_{\mathrm{KB}} \sigma_2$, and $|\sigma_1| = |\sigma_2|$,
then $\tau <_{\mathrm{KB}} \sigma_2$. -/
theorem kleeneBrouwerLT_of_isPrefix_of_length_eq {α : Type u} [LT α] {σ₁ σ₂ τ : List α}
    (hpref : σ₁ <+: τ) (hlt : kleeneBrouwerLT σ₁ σ₂) (hlen : σ₁.length = σ₂.length) :
    kleeneBrouwerLT τ σ₂ :=
  kleeneBrouwerLT_of_isPrefix_of_length_le hpref hlt hlen.symm.le

/-- Irreflexivity of the strict Kleene–Brouwer ordering `List.kleeneBrouwerLT` over a preorder
`α`. -/
theorem kleeneBrouwerLT_irrefl {α : Type u} [Preorder α] (σ : List α) :
    ¬ kleeneBrouwerLT σ σ := by
  induction σ with
  | nil => exact id
  | cons a σ ih =>
    simp only [kleeneBrouwerLT_cons_cons, lt_self_iff_false, true_and, false_or]
    exact ih

/-- Transitivity of the strict Kleene–Brouwer ordering `List.kleeneBrouwerLT` over a preorder
`α`. -/
theorem kleeneBrouwerLT_trans {α : Type u} [Preorder α] {σ τ υ : List α}
    (h₁ : kleeneBrouwerLT σ τ) (h₂ : kleeneBrouwerLT τ υ) : kleeneBrouwerLT σ υ := by
  induction σ generalizing τ υ with
  | nil => exact False.elim h₁
  | cons a σ ih =>
    cases τ with
    | nil => exact False.elim h₂
    | cons b τ =>
      cases υ with
      | nil => exact trivial
      | cons c υ =>
        simp only [kleeneBrouwerLT_cons_cons] at h₁ h₂ ⊢
        rcases h₁ with hab | ⟨rfl, hστ⟩
        · rcases h₂ with hbc | ⟨rfl, _⟩
          · exact Or.inl (lt_trans hab hbc)
          · exact Or.inl hab
        · rcases h₂ with hbc | ⟨rfl, hτυ⟩
          · exact Or.inl hbc
          · exact Or.inr ⟨rfl, ih hστ hτυ⟩

/-- Asymmetry of the strict Kleene–Brouwer ordering `List.kleeneBrouwerLT` over a preorder `α`. -/
theorem kleeneBrouwerLT_asymm {α : Type u} [Preorder α] {σ τ : List α}
    (h : kleeneBrouwerLT σ τ) : ¬ kleeneBrouwerLT τ σ :=
  fun h' ↦ kleeneBrouwerLT_irrefl σ (kleeneBrouwerLT_trans h h')

/-- Transitivity of `List.kleeneBrouwerLE` over a preorder `α`. -/
theorem kleeneBrouwerLE_trans {α : Type u} [Preorder α] {σ τ υ : List α}
    (h₁ : kleeneBrouwerLE σ τ) (h₂ : kleeneBrouwerLE τ υ) : kleeneBrouwerLE σ υ := by
  rw [kleeneBrouwerLE_iff] at h₁ h₂ ⊢
  rcases h₁ with h₁ | rfl
  · exact h₂.elim (fun h₂ ↦ Or.inl (kleeneBrouwerLT_trans h₁ h₂)) (fun h₂ ↦ Or.inl (h₂ ▸ h₁))
  · exact h₂

/-- Antisymmetry of `List.kleeneBrouwerLE` over a preorder `α`. -/
theorem kleeneBrouwerLE_antisymm {α : Type u} [Preorder α] {σ τ : List α}
    (h₁ : kleeneBrouwerLE σ τ) (h₂ : kleeneBrouwerLE τ σ) : σ = τ := by
  rw [kleeneBrouwerLE_iff] at h₁ h₂
  exact h₁.elim (fun h₁ ↦ h₂.elim (fun h₂ ↦ False.elim (kleeneBrouwerLT_asymm h₁ h₂)) Eq.symm) id

/-- Trichotomy of the strict Kleene–Brouwer ordering `List.kleeneBrouwerLT` over a linear order
`α`. -/
theorem kleeneBrouwerLT_trichotomous {α : Type u} [LinearOrder α] (σ τ : List α) :
    kleeneBrouwerLT σ τ ∨ σ = τ ∨ kleeneBrouwerLT τ σ := by
  induction σ generalizing τ with
  | nil =>
    cases τ with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b τ => exact Or.inr (Or.inr trivial)
  | cons a σ ih =>
    cases τ with
    | nil => exact Or.inl trivial
    | cons b τ =>
      simp only [kleeneBrouwerLT_cons_cons, List.cons.injEq]
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact Or.inl (Or.inl hab)
      · rcases ih τ with hστ | rfl | hτσ
        · exact Or.inl (Or.inr ⟨rfl, hστ⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hτσ⟩))
      · exact Or.inr (Or.inr (Or.inl hba))

/-- Totality of the weak Kleene–Brouwer ordering `List.kleeneBrouwerLE` over a linear order `α`. -/
theorem kleeneBrouwerLE_total {α : Type u} [LinearOrder α] (σ τ : List α) :
    kleeneBrouwerLE σ τ ∨ kleeneBrouwerLE τ σ := by
  rcases kleeneBrouwerLT_trichotomous σ τ with hστ | rfl | hτσ
  · exact Or.inl (Or.inl hστ)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr (Or.inl hτσ)

/-- Negating `List.kleeneBrouwerLT σ τ` is equivalent to `List.kleeneBrouwerLE τ σ` over a linear
order `α`. -/
theorem not_kleeneBrouwerLT_iff {α : Type u} [LinearOrder α] {σ τ : List α} :
    ¬ kleeneBrouwerLT σ τ ↔ kleeneBrouwerLE τ σ := by
  rw [kleeneBrouwerLE_iff]
  refine ⟨fun hnot ↦ ?_, fun hle hlt ↦ ?_⟩
  · rcases kleeneBrouwerLT_trichotomous σ τ with hστ | rfl | hτσ
    · exact False.elim (hnot hστ)
    · exact Or.inr rfl
    · exact Or.inl hτσ
  · exact hle.elim (kleeneBrouwerLT_asymm hlt) (fun h ↦ kleeneBrouwerLT_irrefl _ (h ▸ hlt))

/-- Negating `List.kleeneBrouwerLE σ τ` is equivalent to `List.kleeneBrouwerLT τ σ` over a linear
order `α`. -/
theorem not_kleeneBrouwerLE_iff {α : Type u} [LinearOrder α] {σ τ : List α} :
    ¬ kleeneBrouwerLE σ τ ↔ kleeneBrouwerLT τ σ := by
  rw [kleeneBrouwerLE_iff]
  refine ⟨fun hnot ↦ ?_, fun hlt hle ↦
    (not_kleeneBrouwerLT_iff.mpr (kleeneBrouwerLE_iff.mpr hle)) hlt⟩
  rcases kleeneBrouwerLT_trichotomous σ τ with hστ | rfl | hτσ
  · exact False.elim (hnot (Or.inl hστ))
  · exact False.elim (hnot (Or.inr rfl))
  · exact hτσ

/-- Dedicated type wrapper around `List α` equipped with the Kleene–Brouwer linear order. -/
@[ext]
structure KleeneBrouwer (α : Type u) : Type u where
  /-- The underlying finite sequence of elements of `α`. -/
  toList : List α

namespace KleeneBrouwer

variable {α : Type u}

/-- Wraps a finite sequence $\sigma \in \mathrm{List}\;\alpha$ into `List.KleeneBrouwer α`. -/
def ofList (σ : List α) : KleeneBrouwer α := ⟨σ⟩

/-- Definitional unfolding of `List.KleeneBrouwer.ofList`. -/
lemma ofList_def (σ : List α) : ofList σ = ⟨σ⟩ := rfl

/-- Unwrapping `ofList σ` via `toList` recovers `σ`. -/
@[simp, grind =]
theorem toList_ofList (σ : List α) : (ofList σ).toList = σ := rfl

/-- Wrapping `x.toList` via `ofList` recovers `x`. -/
@[simp, grind =]
theorem ofList_toList (x : KleeneBrouwer α) : ofList x.toList = x := rfl

/-- Injectivity of `List.KleeneBrouwer.toList`. -/
theorem toList_injective : Function.Injective (toList (α := α)) :=
  fun _ _ ↦ KleeneBrouwer.ext

/-- Injectivity of `List.KleeneBrouwer.ofList`. -/
theorem ofList_injective : Function.Injective (ofList (α := α)) :=
  fun _ _ h ↦ congrArg toList h

/-- Equality of wrapped sequences in `List.KleeneBrouwer α` reduces to equality in `List α`. -/
@[simp]
theorem ofList_inj {σ τ : List α} : ofList σ = ofList τ ↔ σ = τ :=
  ofList_injective.eq_iff

/-- Canonical bijection between `List.KleeneBrouwer α` and `List α`. -/
def equivList : KleeneBrouwer α ≃ List α where
  toFun := toList
  invFun := ofList
  left_inv := ofList_toList
  right_inv := toList_ofList

/-- Definitional unfolding of `List.KleeneBrouwer.equivList`. -/
lemma equivList_def :
    (equivList : KleeneBrouwer α ≃ List α) =
      ⟨toList, ofList, ofList_toList, toList_ofList⟩ :=
  rfl

/-- Applying `equivList` extracts the underlying list `toList`. -/
@[simp, grind =]
theorem equivList_apply (x : KleeneBrouwer α) : equivList x = x.toList := rfl

/-- Applying `equivList.symm` wraps a list via `ofList`. -/
@[simp, grind =]
theorem equivList_symm_apply (σ : List α) : equivList.symm σ = ofList σ := rfl

/-- `List.KleeneBrouwer α` is inhabited by the empty sequence `ofList []`. -/
instance instInhabited : Inhabited (KleeneBrouwer α) := ⟨ofList []⟩

/-- The default element of `List.KleeneBrouwer α` is `ofList []`. -/
@[simp]
theorem default_eq : (default : KleeneBrouwer α) = ofList [] := rfl

/-- Decidable equality on `List.KleeneBrouwer α` induced by decidable equality on `α`. -/
@[instance_reducible]
def instDecidableEq [DecidableEq α] : DecidableEq (KleeneBrouwer α) :=
  fun x y ↦ decidable_of_iff (x.toList = y.toList) KleeneBrouwer.ext_iff.symm

attribute [instance] instDecidableEq

/-- Over any nonempty alphabet `α`, `List.KleeneBrouwer α` is nontrivial. -/
instance instNontrivial [Nonempty α] : Nontrivial (KleeneBrouwer α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨⟨ofList [], ofList [a], fun h ↦ ?_⟩⟩
  have hlist := congrArg KleeneBrouwer.toList h
  simp at hlist

/-- The Kleene–Brouwer linear order on `List.KleeneBrouwer α` induced by a linear order on `α`. -/
instance instLinearOrder [LinearOrder α] : LinearOrder (KleeneBrouwer α) where
  le x y := kleeneBrouwerLE x.toList y.toList
  lt x y := kleeneBrouwerLT x.toList y.toList
  le_refl x := kleeneBrouwerLE_refl x.toList
  le_trans _ _ _ := kleeneBrouwerLE_trans
  lt_iff_le_not_ge x y := by
    constructor
    · intro hxy
      exact ⟨Or.inl hxy, not_kleeneBrouwerLE_iff.mpr hxy⟩
    · rintro ⟨hxy | hxy, hnot⟩
      · exact hxy
      · exact False.elim (hnot (Or.inr hxy.symm))
  le_antisymm _ _ hxy hyx := KleeneBrouwer.ext (kleeneBrouwerLE_antisymm hxy hyx)
  le_total x y := kleeneBrouwerLE_total x.toList y.toList
  toDecidableLE x y := instDecidableRelKleeneBrouwerLE x.toList y.toList
  toDecidableLT x y := instDecidableRelKleeneBrouwerLT x.toList y.toList
  toDecidableEq := instDecidableEq

/-- Strict inequality on `List.KleeneBrouwer α` unfolds to `List.kleeneBrouwerLT`. -/
@[simp, grind =]
theorem lt_iff_kleeneBrouwerLT [LinearOrder α] {x y : KleeneBrouwer α} :
    x < y ↔ kleeneBrouwerLT x.toList y.toList :=
  Iff.rfl

/-- Weak inequality on `List.KleeneBrouwer α` unfolds to `List.kleeneBrouwerLE`. -/
@[simp, grind =]
theorem le_iff_kleeneBrouwerLE [LinearOrder α] {x y : KleeneBrouwer α} :
    x ≤ y ↔ kleeneBrouwerLE x.toList y.toList :=
  Iff.rfl

/-- Strict inequality on `List.KleeneBrouwer.ofList` is equivalent to `List.kleeneBrouwerLT`. -/
@[grind =]
theorem ofList_lt_ofList_iff [LinearOrder α] {σ τ : List α} :
    ofList σ < ofList τ ↔ kleeneBrouwerLT σ τ :=
  Iff.rfl

/-- Weak inequality on `List.KleeneBrouwer.ofList` is equivalent to `List.kleeneBrouwerLE`. -/
@[grind =]
theorem ofList_le_ofList_iff [LinearOrder α] {σ τ : List α} :
    ofList σ ≤ ofList τ ↔ kleeneBrouwerLE σ τ :=
  Iff.rfl

/-- Extending a sequence $\sigma$ by a nonempty suffix $\tau \ne []$ gives a strictly smaller
element in `List.KleeneBrouwer α`. -/
theorem append_lt_of_ne_nil [LinearOrder α] (σ : List α) {τ : List α} (hτ : τ ≠ []) :
    ofList (σ ++ τ) < ofList σ :=
  kleeneBrouwerLT_append_of_ne_nil σ hτ

/-- Extending a sequence $\sigma$ by a single entry $i \in \alpha$ gives a strictly smaller element
in `List.KleeneBrouwer α`:
$\mathrm{ofList}(\sigma \mathbin{+\!+} [i]) < \mathrm{ofList}\;\sigma$. -/
theorem append_singleton_lt [LinearOrder α] (σ : List α) (i : α) :
    ofList (σ ++ [i]) < ofList σ :=
  kleeneBrouwerLT_append_singleton σ i

/-- The empty sequence `ofList []` is the top element of `List.KleeneBrouwer α`. -/
instance instOrderTop [LinearOrder α] : OrderTop (KleeneBrouwer α) where
  top := ofList []
  le_top x := le_iff_kleeneBrouwerLE.mpr (kleeneBrouwerLE_nil_right x.toList)

/-- Characterization of `⊤ : List.KleeneBrouwer α` as `ofList []`. -/
theorem top_eq_ofList_nil [LinearOrder α] : (⊤ : KleeneBrouwer α) = ofList [] :=
  rfl

/-- Underlying list of the top element `⊤ : List.KleeneBrouwer α`. -/
@[simp]
theorem toList_top [LinearOrder α] : (⊤ : KleeneBrouwer α).toList = [] :=
  rfl

/-- Over any nonempty linear order `α`, `List.KleeneBrouwer α` has no bottom element because
appending an element strictly decreases every sequence. -/
instance instNoBotOrder [LinearOrder α] [Nonempty α] : NoBotOrder (KleeneBrouwer α) where
  exists_not_ge x := by
    obtain ⟨a⟩ := ‹Nonempty α›
    exact ⟨ofList (x.toList ++ [a]), not_le_of_gt (append_singleton_lt x.toList a)⟩

/-- For any $T \subseteq \mathrm{List}\;\alpha$ over a linear order `α`,
`List.KleeneBrouwer.toList ⁻¹' T` is well-founded under `<` on `List.KleeneBrouwer α` iff $T$ is
well-founded under `List.kleeneBrouwerLT`. -/
theorem wellFoundedOn_iff_wellFoundedOn_kleeneBrouwerLT [LinearOrder α] (T : Set (List α)) :
    (toList ⁻¹' T).WellFoundedOn (· < ·) ↔ T.WellFoundedOn kleeneBrouwerLT := by
  let S : Set (KleeneBrouwer α) := toList ⁻¹' T
  have h_to : ∀ x : S, Acc (fun u v : S ↦ u.val < v.val) x →
      Acc (fun u v : T ↦ kleeneBrouwerLT u.val v.val) ⟨x.val.toList, x.property⟩ := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      exact Acc.intro (r := fun u v : T ↦ kleeneBrouwerLT u.val v.val) ⟨x.val.toList, x.property⟩
        (fun u hlt ↦ ih ⟨ofList u.val, u.property⟩ (lt_iff_kleeneBrouwerLT.mpr hlt))
  have h_of : ∀ y : T, Acc (fun u v : T ↦ kleeneBrouwerLT u.val v.val) y →
      Acc (fun u v : S ↦ u.val < v.val) ⟨ofList y.val, y.property⟩ := by
    intro y hy
    induction hy with
    | intro y _ ih =>
      exact Acc.intro (r := fun u v : S ↦ u.val < v.val) ⟨ofList y.val, y.property⟩
        (fun u hlt ↦ ih ⟨u.val.toList, u.property⟩ (lt_iff_kleeneBrouwerLT.mp hlt))
  exact ⟨fun ⟨h⟩ ↦ ⟨fun y ↦ h_to ⟨ofList y.val, y.property⟩ (h _)⟩,
    fun ⟨h⟩ ↦ ⟨fun x ↦ h_of ⟨x.val.toList, x.property⟩ (h _)⟩⟩

end KleeneBrouwer

end KleeneBrouwerOrder

end List
