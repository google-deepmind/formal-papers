module

public import PaperLib.ModelTheory.MultiSorted.Morleyization

/-!
# Multi-Sorted Relationalized Languages and Function-Graph Structures

This module constructs the canonical **relationalized language** (`MSLanguage.relationalize`) and
**function-graph theory** (`MSLanguage.functionGraphTheory`) of a multi-sorted first-order language
`L : MSLanguage S` over an arbitrary sort type `S : Type w` (allowing empty sort carriers
unconditionally). Every `n`-ary function symbol `f : L.Functions n σ s` is replaced by an
`(n + 1)`-ary graph relation symbol `graphRel f` on `appendOneSort σ s`, yielding a purely
relational language (`isRelational_relationalize`) whose models of `L.functionGraphTheory` stand in
canonical bijection (`relationalizeModelEquiv`) with `L`-structures on the same carrier family via
`relationalizeStructure` and `unrelationalizeStructure`.

## Main declarations

- `FirstOrder.MSLanguage.appendOneSort`, `FirstOrder.MSLanguage.snocDepTuple`,
  `FirstOrder.MSLanguage.initDepTuple`, `FirstOrder.MSLanguage.lastDepTuple`: dependent sort-profile
  and tuple append/projection combinators for `(n + 1)`-ary function graphs.
- `FirstOrder.MSLanguage.FunctionGraphSymbol`, `FirstOrder.MSLanguage.relationalize`,
  `FirstOrder.MSLanguage.isRelational_relationalize`, `FirstOrder.MSLanguage.origRel`,
  `FirstOrder.MSLanguage.graphRel`: relationalized multi-sorted language and relation symbol
  constructors.
- `FirstOrder.MSLanguage.relationalizeStructure`, `FirstOrder.MSLanguage.functionGraphAxiom`,
  `FirstOrder.MSLanguage.functionGraphTheory`,
  `FirstOrder.MSLanguage.models_functionGraphTheory_relationalizeStructure`,
  `FirstOrder.MSLanguage.unrelationalizeStructure`,
  `FirstOrder.MSLanguage.relationalizeModelEquiv`: canonical relationalized structure,
  function-graph totality and single-valuedness axioms, structure reconstruction, and canonical
  model bijection.
-/

@[expose] public section

section RelationalLanguage

/- Explicit universe variables parameterize symbol, sort, variable, and carrier universes. -/
universe u v w w₁ z₁

namespace FirstOrder.MSLanguage

open Set
open scoped FirstOrder.MSLanguage

variable {S : Type w}

/-- Appends an output sort `s` at the end of an input sort profile `σ : Fin n → S`, producing a
sort profile `Fin (n + 1) → S` with definitional head/tail reduction. -/
def appendOneSort : ∀ {n : ℕ}, (Fin n → S) → S → Fin (n + 1) → S
  | 0, _, s, _ => s
  | _ + 1, σ, s, i => Fin.cases (σ 0) (fun j ↦ appendOneSort (fun k ↦ σ k.succ) s j) i

/-- Definitional unfolding of `appendOneSort`. -/
lemma appendOneSort_def {n : ℕ} (σ : Fin n → S) (s : S) :
    appendOneSort σ s =
      (match n, σ with
       | 0, _ => fun _ ↦ s
       | _ + 1, σ => fun i ↦ Fin.cases (σ 0) (fun j ↦ appendOneSort (fun k ↦ σ k.succ) s j) i) := by
  cases n <;> rfl

/-- Appending `s` to the empty sort profile `Fin 0 → S` constantly returns `s`. -/
@[simp, grind =] lemma appendOneSort_zero (σ : Fin 0 → S) (s : S) (i : Fin 1) :
    appendOneSort σ s i = s := rfl

/-- The `0`-th coordinate of `appendOneSort σ s` for nonempty `σ` is `σ 0`. -/
@[simp, grind =] lemma appendOneSort_succ_zero {n : ℕ} (σ : Fin (n + 1) → S) (s : S) :
    appendOneSort σ s 0 = σ 0 := rfl

/-- Successor coordinates of `appendOneSort σ s` recurse on the tail profile. -/
@[simp, grind =] lemma appendOneSort_succ_succ {n : ℕ} (σ : Fin (n + 1) → S) (s : S)
    (j : Fin (n + 1)) :
    appendOneSort σ s j.succ = appendOneSort (fun k ↦ σ k.succ) s j := rfl

/-- Packs an input tuple `xs : ∀ i : Fin n, α (σ i)` and output `y : α s` into a dependent tuple
`∀ j : Fin (n + 1), α (appendOneSort σ s j)`. -/
def snocDepTuple {α : S → Type z₁} :
    ∀ {n : ℕ} {σ : Fin n → S} {s : S},
      (∀ i : Fin n, α (σ i)) → α s → ∀ j : Fin (n + 1), α (appendOneSort σ s j)
  | 0, _, _, _, y, ⟨0, _⟩ => y
  | _ + 1, σ, _, xs, y, i =>
    Fin.cases (xs 0) (fun j ↦ snocDepTuple (σ := fun k ↦ σ k.succ) (fun k ↦ xs k.succ) y j) i

/-- Definitional unfolding of `snocDepTuple`. -/
lemma snocDepTuple_def {α : S → Type z₁} {n : ℕ} {σ : Fin n → S} {s : S}
    (xs : ∀ i : Fin n, α (σ i)) (y : α s) (j : Fin (n + 1)) :
    snocDepTuple xs y j =
      (match n, σ, xs, j with
       | 0, _, _, ⟨0, _⟩ => y
       | _ + 1, σ, xs, i =>
         Fin.cases (xs 0)
           (fun k ↦ snocDepTuple (σ := fun l ↦ σ l.succ) (fun l ↦ xs l.succ) y k) i) := by
  cases n with
  | zero =>
    rcases j with ⟨_ | k, hk⟩
    · rfl
    · omega
  | succ _ => rfl

/-- Appending `y` to a `0`-tuple yields `y` at index `0`. -/
@[simp, grind =] lemma snocDepTuple_zero {α : S → Type z₁} {σ : Fin 0 → S} {s : S}
    (xs : ∀ i : Fin 0, α (σ i)) (y : α s) :
    snocDepTuple xs y 0 = y := rfl

/-- The `0`-th coordinate of `snocDepTuple xs y` for nonempty `xs` is `xs 0`. -/
@[simp, grind =] lemma snocDepTuple_succ_zero {α : S → Type z₁} {n : ℕ} {σ : Fin (n + 1) → S}
    {s : S} (xs : ∀ i : Fin (n + 1), α (σ i)) (y : α s) :
    snocDepTuple xs y 0 = xs 0 := rfl

/-- Successor coordinates of `snocDepTuple xs y` recurse on the tail tuple. -/
@[simp, grind =] lemma snocDepTuple_succ_succ {α : S → Type z₁} {n : ℕ} {σ : Fin (n + 1) → S}
    {s : S} (xs : ∀ i : Fin (n + 1), α (σ i)) (y : α s) (j : Fin (n + 1)) :
    snocDepTuple xs y j.succ =
      snocDepTuple (σ := fun k ↦ σ k.succ) (fun k ↦ xs k.succ) y j := rfl

/-- Extracts the input tuple `∀ i : Fin n, α (σ i)` from a `Fin (n + 1)` tuple over
`appendOneSort σ s`. -/
def initDepTuple {α : S → Type z₁} :
    ∀ {n : ℕ} {σ : Fin n → S} {s : S},
      (∀ j : Fin (n + 1), α (appendOneSort σ s j)) → ∀ i : Fin n, α (σ i)
  | 0, _, _, _, i => i.elim0
  | _ + 1, _, _, zs, ⟨0, _⟩ => zs 0
  | _ + 1, σ, s, zs, ⟨i + 1, hi⟩ =>
    initDepTuple (σ := fun k ↦ σ k.succ) (s := s) (fun j ↦ zs j.succ)
      ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- Definitional unfolding of `initDepTuple`. -/
lemma initDepTuple_def {α : S → Type z₁} {n : ℕ} {σ : Fin n → S} {s : S}
    (zs : ∀ j : Fin (n + 1), α (appendOneSort σ s j)) (i : Fin n) :
    initDepTuple zs i =
      (match n, σ, zs, i with
       | 0, _, _, i => i.elim0
       | _ + 1, _, zs, ⟨0, _⟩ => zs 0
       | _ + 1, σ, zs, ⟨k + 1, hk⟩ =>
         initDepTuple (σ := fun l ↦ σ l.succ) (s := s) (fun j ↦ zs j.succ)
           ⟨k, Nat.lt_of_succ_lt_succ hk⟩) := by
  cases n with
  | zero => exact i.elim0
  | succ _ => rcases i with ⟨_ | k, _⟩ <;> rfl

/-- The `0`-th coordinate of `initDepTuple zs` is `zs 0`. -/
@[simp, grind =] lemma initDepTuple_zero {α : S → Type z₁} {n : ℕ} {σ : Fin (n + 1) → S} {s : S}
    (zs : ∀ j : Fin (n + 2), α (appendOneSort σ s j)) :
    initDepTuple zs 0 = zs 0 := rfl

/-- Successor coordinates of `initDepTuple zs` recurse on the tail of `zs`. -/
@[simp, grind =] lemma initDepTuple_succ {α : S → Type z₁} {n : ℕ} {σ : Fin (n + 1) → S} {s : S}
    (zs : ∀ j : Fin (n + 2), α (appendOneSort σ s j)) (k : Fin n) :
    initDepTuple zs k.succ =
      initDepTuple (σ := fun l ↦ σ l.succ) (s := s) (fun j ↦ zs j.succ) k := rfl

/-- Extracts the final output element `α s` from a `Fin (n + 1)` tuple over `appendOneSort σ s`. -/
def lastDepTuple {α : S → Type z₁} :
    ∀ {n : ℕ} {σ : Fin n → S} {s : S},
      (∀ j : Fin (n + 1), α (appendOneSort σ s j)) → α s
  | 0, _, _, zs => zs 0
  | _ + 1, σ, s, zs => lastDepTuple (σ := fun k ↦ σ k.succ) (s := s) (fun j ↦ zs j.succ)

/-- Definitional unfolding of `lastDepTuple`. -/
lemma lastDepTuple_def {α : S → Type z₁} {n : ℕ} {σ : Fin n → S} {s : S}
    (zs : ∀ j : Fin (n + 1), α (appendOneSort σ s j)) :
    lastDepTuple zs =
      (match n, σ, zs with
       | 0, _, zs => zs 0
       | _ + 1, σ, zs => lastDepTuple (σ := fun k ↦ σ k.succ) (s := s) (fun j ↦ zs j.succ)) := by
  cases n <;> rfl

/-- The last element of a `1`-tuple `zs` is `zs 0`. -/
@[simp, grind =] lemma lastDepTuple_zero {α : S → Type z₁} {σ : Fin 0 → S} {s : S}
    (zs : ∀ j : Fin 1, α (appendOneSort σ s j)) :
    lastDepTuple zs = zs 0 := rfl

/-- The last element of an `(n + 2)`-tuple `zs` equals the last element of its tail. -/
@[simp, grind =] lemma lastDepTuple_succ {α : S → Type z₁} {n : ℕ} {σ : Fin (n + 1) → S} {s : S}
    (zs : ∀ j : Fin (n + 2), α (appendOneSort σ s j)) :
    lastDepTuple zs = lastDepTuple (σ := fun k ↦ σ k.succ) (s := s) (fun j ↦ zs j.succ) := rfl

/-- `initDepTuple` recovers the input prefix `xs` from `snocDepTuple xs y`. -/
@[simp, grind =] lemma initDepTuple_snocDepTuple {α : S → Type z₁} :
    ∀ {n : ℕ} {σ : Fin n → S} {s : S} (xs : ∀ i : Fin n, α (σ i)) (y : α s) (i : Fin n),
      initDepTuple (snocDepTuple xs y) i = xs i
  | _ + 1, _, _, _, _, ⟨0, _⟩ => rfl
  | _ + 1, σ, _, xs, y, ⟨i + 1, hi⟩ =>
    initDepTuple_snocDepTuple (σ := fun k ↦ σ k.succ) (fun k ↦ xs k.succ) y
      ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- `lastDepTuple` recovers the appended element `y` from `snocDepTuple xs y`. -/
@[simp, grind =] lemma lastDepTuple_snocDepTuple {α : S → Type z₁} :
    ∀ {n : ℕ} {σ : Fin n → S} {s : S} (xs : ∀ i : Fin n, α (σ i)) (y : α s),
      lastDepTuple (snocDepTuple xs y) = y
  | 0, _, _, _, _ => rfl
  | _ + 1, σ, _, xs, y =>
    lastDepTuple_snocDepTuple (σ := fun k ↦ σ k.succ) (fun k ↦ xs k.succ) y

/-- Reassembling `initDepTuple zs` and `lastDepTuple zs` via `snocDepTuple` recovers `zs`. -/
lemma snocDepTuple_init_last {α : S → Type z₁} :
    ∀ {n : ℕ} {σ : Fin n → S} {s : S} (zs : ∀ j : Fin (n + 1), α (appendOneSort σ s j))
      (j : Fin (n + 1)),
      snocDepTuple (initDepTuple zs) (lastDepTuple zs) j = zs j
  | 0, _, _, _, ⟨0, _⟩ => rfl
  | _ + 1, _, _, _, ⟨0, _⟩ => rfl
  | _ + 1, σ, s, zs, ⟨j + 1, hj⟩ =>
    snocDepTuple_init_last (σ := fun k ↦ σ k.succ) (s := s) (fun k ↦ zs k.succ)
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- `initDepTuple` commutes with sort-wise maps `h : ∀ r, α r → β r`. -/
lemma map_initDepTuple {α : S → Type z₁} {β : S → Type w₁} (h : ∀ r, α r → β r) :
    ∀ {n : ℕ} {σ : Fin n → S} {s : S} (zs : ∀ j : Fin (n + 1), α (appendOneSort σ s j))
      (i : Fin n),
      initDepTuple (fun j ↦ h _ (zs j)) i = h (σ i) (initDepTuple zs i)
  | _ + 1, _, _, _, ⟨0, _⟩ => rfl
  | _ + 1, σ, s, zs, ⟨i + 1, hi⟩ =>
    map_initDepTuple h (σ := fun k ↦ σ k.succ) (s := s) (fun j ↦ zs j.succ)
      ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- `lastDepTuple` commutes with sort-wise maps `h : ∀ r, α r → β r`. -/
lemma map_lastDepTuple {α : S → Type z₁} {β : S → Type w₁} (h : ∀ r, α r → β r) :
    ∀ {n : ℕ} {σ : Fin n → S} {s : S} (zs : ∀ j : Fin (n + 1), α (appendOneSort σ s j)),
      lastDepTuple (fun j ↦ h _ (zs j)) = h s (lastDepTuple zs)
  | 0, _, _, _ => rfl
  | _ + 1, σ, s, zs =>
    map_lastDepTuple h (σ := fun k ↦ σ k.succ) (s := s) (fun j ↦ zs j.succ)

/-- `snocDepTuple` commutes with sort-wise maps `h : ∀ r, α r → β r`. -/
lemma map_snocDepTuple {α : S → Type z₁} {β : S → Type w₁} (h : ∀ r, α r → β r) :
    ∀ {n : ℕ} {σ : Fin n → S} {s : S} (xs : ∀ i : Fin n, α (σ i)) (y : α s) (j : Fin (n + 1)),
      h _ (snocDepTuple xs y j) = snocDepTuple (fun i ↦ h (σ i) (xs i)) (h s y) j
  | 0, _, _, _, _, ⟨0, _⟩ => rfl
  | _ + 1, _, _, _, _, ⟨0, _⟩ => rfl
  | _ + 1, σ, _, xs, y, ⟨j + 1, hj⟩ =>
    map_snocDepTuple h (σ := fun k ↦ σ k.succ) (fun k ↦ xs k.succ) y
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Indexed family of `(n + 1)`-ary relation symbols encoding the graphs of `n`-ary function
symbols `f : L.Functions n σ s` on `appendOneSort σ s`. -/
inductive FunctionGraphSymbol (L : MSLanguage.{u, v, w} S) :
    ∀ (m : ℕ), (Fin m → S) → Type (max u w)
  /-- Graph relation symbol of `f : L.Functions n σ s`. -/
  | mk {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s) :
      FunctionGraphSymbol L (n + 1) (appendOneSort σ s)

/-- The *relationalization* `L.relationalize` of a multi-sorted language `L : MSLanguage S`, having
no function symbols (`PEmpty`) and replacing every function symbol `f : L.Functions n σ s` of `L`
by an `(n + 1)`-ary graph relation symbol `FunctionGraphSymbol.mk f` on `appendOneSort σ s`. -/
def relationalize (L : MSLanguage.{u, v, w} S) : MSLanguage.{0, max u v w, w} S where
  Functions _ _ _ := PEmpty.{1}
  Relations m τ := ULift.{max u w} (L.Relations m τ) ⊕ ULift.{v} (FunctionGraphSymbol L m τ)

/-- Definitional unfolding of `MSLanguage.relationalize`. -/
lemma relationalize_def (L : MSLanguage.{u, v, w} S) :
    L.relationalize =
      ⟨fun _ _ _ ↦ PEmpty.{1},
        fun m τ ↦ ULift.{max u w} (L.Relations m τ) ⊕ ULift.{v} (FunctionGraphSymbol L m τ)⟩ := rfl

/-- The relationalized language `L.relationalize` has no function symbols (`PEmpty`). -/
@[simp, grind =] lemma relationalize_functions (L : MSLanguage.{u, v, w} S)
    (n : ℕ) (σ : Fin n → S) (s : S) :
    L.relationalize.Functions n σ s = PEmpty.{1} := rfl

/-- Relation symbols of `L.relationalize` are lifted `L`-relations disjointly united with lifted
function-graph symbols. -/
@[simp, grind =] lemma relationalize_relations (L : MSLanguage.{u, v, w} S)
    (m : ℕ) (τ : Fin m → S) :
    L.relationalize.Relations m τ =
      (ULift.{max u w} (L.Relations m τ) ⊕ ULift.{v} (FunctionGraphSymbol L m τ)) := rfl

/-- The relationalized language `L.relationalize` is always purely relational (`IsRelational`). -/
theorem isRelational_relationalize (L : MSLanguage.{u, v, w} S) :
    L.relationalize.IsRelational :=
  fun _ _ _ ↦ ⟨PEmpty.elim⟩

/-- Original relation symbol `R : L.Relations m τ` viewed in `L.relationalize`. -/
def origRel {L : MSLanguage.{u, v, w} S} {m : ℕ} {τ : Fin m → S}
    (R : L.Relations m τ) : L.relationalize.Relations m τ :=
  Sum.inl (ULift.up R)

/-- Definitional unfolding of `origRel`. -/
lemma origRel_def {L : MSLanguage.{u, v, w} S} {m : ℕ} {τ : Fin m → S}
    (R : L.Relations m τ) : origRel R = Sum.inl (ULift.up R) := rfl

/-- `origRel` is injective on relation symbols of a fixed arity and sort profile. -/
@[simp, grind =] lemma origRel_inj {L : MSLanguage.{u, v, w} S} {m : ℕ} {τ : Fin m → S}
    {R₁ R₂ : L.Relations m τ} :
    origRel R₁ = origRel R₂ ↔ R₁ = R₂ :=
  ⟨fun h ↦ ULift.up.inj (Sum.inl.inj h), congrArg origRel⟩

/-- Graph relation symbol `R_f` in `L.relationalize` of arity `n + 1` and sort profile
`appendOneSort σ s` attached to a function symbol `f : L.Functions n σ s`. -/
def graphRel {L : MSLanguage.{u, v, w} S} {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) : L.relationalize.Relations (n + 1) (appendOneSort σ s) :=
  Sum.inr (ULift.up (.mk f))

/-- Definitional unfolding of `graphRel`. -/
lemma graphRel_def {L : MSLanguage.{u, v, w} S} {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) : graphRel f = Sum.inr (ULift.up (.mk f)) := rfl

/-- Original relation symbols and function-graph relation symbols are always disjoint. -/
@[simp] lemma origRel_ne_graphRel {L : MSLanguage.{u, v, w} S} {n : ℕ} {σ : Fin n → S} {s : S}
    (R : L.Relations (n + 1) (appendOneSort σ s)) (f : L.Functions n σ s) :
    origRel R ≠ graphRel f :=
  fun h ↦ nomatch h

/-- Canonical relationalized structure `L.relationalizeStructure M` associated to any multi-sorted
`L`-structure `M`, interpreting `origRel R` by `relMap R` and `graphRel f` by the graph
`{zs | funMap f (initDepTuple zs) = lastDepTuple zs}`. -/
@[instance_reducible] def relationalizeStructure (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) [L.MSStructure M] : L.relationalize.MSStructure M where
  funMap e _ := PEmpty.elim e
  relMap {m τ} sym :=
    match (sym : ULift (L.Relations m τ) ⊕ ULift (FunctionGraphSymbol L m τ)) with
    | Sum.inl R => MSStructure.relMap (L := L) R.down
    | Sum.inr G =>
      match m, τ, G.down with
      | _, _, .mk f => { zs | MSStructure.funMap (L := L) f (initDepTuple zs) = lastDepTuple zs }

/-- Definitional unfolding of `relationalizeStructure`. -/
lemma relationalizeStructure_def (L : MSLanguage.{u, v, w} S) (M : S → Type w₁)
    [L.MSStructure M] :
    relationalizeStructure L M =
      { funMap := fun e _ ↦ PEmpty.elim e
        relMap := fun {m τ} sym ↦
          match (sym : ULift (L.Relations m τ) ⊕ ULift (FunctionGraphSymbol L m τ)) with
          | Sum.inl R => MSStructure.relMap (L := L) R.down
          | Sum.inr G =>
            match m, τ, G.down with
            | _, _, .mk f =>
              { zs | MSStructure.funMap (L := L) f (initDepTuple zs) = lastDepTuple zs } } := rfl

/-- Interpretation of an original relation symbol `origRel R` in `relationalizeStructure L M`. -/
@[simp, grind =] lemma mem_relationalizeStructure_origRel {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] {m : ℕ} {τ : Fin m → S}
    (R : L.Relations m τ) (xs : ∀ i, M (τ i)) :
    xs ∈ @MSStructure.relMap S L.relationalize M (relationalizeStructure L M) m τ (origRel R) ↔
      xs ∈ MSStructure.relMap (L := L) R := Iff.rfl

/-- Interpretation of a function-graph relation symbol `graphRel f` in
`relationalizeStructure L M`. -/
@[simp, grind =] lemma mem_relationalizeStructure_graphRel {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) (zs : ∀ j : Fin (n + 1), M (appendOneSort σ s j)) :
    zs ∈ @MSStructure.relMap S L.relationalize M (relationalizeStructure L M)
        (n + 1) (appendOneSort σ s) (graphRel f) ↔
      MSStructure.funMap (L := L) f (initDepTuple zs) = lastDepTuple zs := Iff.rfl

/-- Membership of `snocDepTuple xs y` in `graphRel f` under `relationalizeStructure L M` is
equivalent to `funMap f xs = y`. -/
lemma snocDepTuple_mem_relationalizeStructure_graphRel {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) (xs : ∀ i : Fin n, M (σ i)) (y : M s) :
    snocDepTuple xs y ∈ @MSStructure.relMap S L.relationalize M (relationalizeStructure L M)
        (n + 1) (appendOneSort σ s) (graphRel f) ↔
      MSStructure.funMap (L := L) f xs = y := by
  rw [mem_relationalizeStructure_graphRel]
  have hinit : initDepTuple (snocDepTuple xs y) = xs :=
    funext fun i ↦ initDepTuple_snocDepTuple xs y i
  rw [hinit, lastDepTuple_snocDepTuple]

/-- Sentence `∀ x, (∃ y : s, R_f(x, y)) ∧ (∀ y₁ y₂ : s, R_f(x, y₁) → R_f(x, y₂) → y₁ = y₂)`
asserting that `graphRel f` is the graph of a total single-valued function `M^σ → M_s`. -/
def functionGraphAxiom {L : MSLanguage.{u, v, w} S} {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) : L.relationalize.MSSentence :=
  let Δ := finProfileList σ
  let xTermOne : ∀ i : Fin n,
      L.relationalize.MSTerm (fun r ↦ Empty ⊕ BVar (s :: (Δ ++ [])) r) (σ i) :=
    fun i ↦ .var (Sum.inr (.succ (BVar.inlAppend (finToBVarProfile i))))
  let xTermTwo : ∀ i : Fin n,
      L.relationalize.MSTerm (fun r ↦ Empty ⊕ BVar (s :: s :: (Δ ++ [])) r) (σ i) :=
    fun i ↦ .var (Sum.inr (.succ (.succ (BVar.inlAppend (finToBVarProfile i)))))
  let exPart : L.relationalize.MSBoundedFormula (fun _ ↦ Empty) (Δ ++ []) :=
    MSBoundedFormula.ex s <|
      .rel (graphRel f) (snocDepTuple xTermOne (.var (Sum.inr .zero)))
  let uniqPart : L.relationalize.MSBoundedFormula (fun _ ↦ Empty) (Δ ++ []) :=
    MSBoundedFormula.all s <| MSBoundedFormula.all s <|
      (MSBoundedFormula.rel (graphRel f)
        (snocDepTuple xTermTwo (.var (Sum.inr (.succ .zero))))).imp <|
      (MSBoundedFormula.rel (graphRel f)
        (snocDepTuple xTermTwo (.var (Sum.inr .zero)))).imp <|
      .equal (.var (Sum.inr (.succ .zero))) (.var (Sum.inr .zero))
  (exPart ⊓ uniqPart).alls Δ

/-- Definitional unfolding of `functionGraphAxiom`. -/
lemma functionGraphAxiom_def {L : MSLanguage.{u, v, w} S} {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) :
    functionGraphAxiom f =
      (let Δ := finProfileList σ
       let xTermOne : ∀ i : Fin n,
           L.relationalize.MSTerm (fun r ↦ Empty ⊕ BVar (s :: (Δ ++ [])) r) (σ i) :=
         fun i ↦ .var (Sum.inr (.succ (BVar.inlAppend (finToBVarProfile i))))
       let xTermTwo : ∀ i : Fin n,
           L.relationalize.MSTerm (fun r ↦ Empty ⊕ BVar (s :: s :: (Δ ++ [])) r) (σ i) :=
         fun i ↦ .var (Sum.inr (.succ (.succ (BVar.inlAppend (finToBVarProfile i)))))
       ((MSBoundedFormula.ex s <|
           .rel (graphRel f) (snocDepTuple xTermOne (.var (Sum.inr .zero)))) ⊓
        (MSBoundedFormula.all s <| MSBoundedFormula.all s <|
           (MSBoundedFormula.rel (graphRel f)
             (snocDepTuple xTermTwo (.var (Sum.inr (.succ .zero))))).imp <|
           (MSBoundedFormula.rel (graphRel f)
             (snocDepTuple xTermTwo (.var (Sum.inr .zero)))).imp <|
           .equal (.var (Sum.inr (.succ .zero))) (.var (Sum.inr .zero)))).alls Δ) := rfl

/-- Realization of a `graphRel f` atom applied to `snocDepTuple ts u` pushes term evaluation inside
`snocDepTuple`. -/
lemma realize_snocDepTuple_rel {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L.relationalize.MSStructure M] {α : S → Type z₁} {Γ : List S}
    {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s)
    (ts : ∀ i : Fin n, L.relationalize.MSTerm (fun r ↦ α r ⊕ BVar Γ r) (σ i))
    (u : L.relationalize.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s)
    (v : ∀ r, α r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r) :
    (MSBoundedFormula.rel (graphRel f) (snocDepTuple ts u)).Realize v xs ↔
      snocDepTuple (fun i ↦ (ts i).realize (fun r ↦ Sum.elim (v r) (@xs r)))
        (u.realize (fun r ↦ Sum.elim (v r) (@xs r))) ∈
        MSStructure.relMap (L := L.relationalize) (M := M) (graphRel f) := by
  rw [MSBoundedFormula.realize_rel]
  exact Eq.to_iff (congrArg (· ∈ MSStructure.relMap (graphRel f))
    (funext fun j ↦ map_snocDepTuple
      (fun _ t ↦ t.realize (fun r ↦ Sum.elim (v r) (@xs r))) ts u j))

/-- Satisfaction of `functionGraphAxiom f` characterizes totality and single-valuedness of
`graphRel f` in `M`. -/
@[grind =] lemma realize_functionGraphAxiom_iff {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.relationalize.MSStructure M] {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) :
    M ⊨ functionGraphAxiom f ↔
      ∀ xs : (∀ i : Fin n, M (σ i)),
        (∃ y : M s, snocDepTuple xs y ∈ MSStructure.relMap (M := M) (graphRel f)) ∧
        (∀ y₁ y₂ : M s,
          snocDepTuple xs y₁ ∈ MSStructure.relMap (M := M) (graphRel f) →
          snocDepTuple xs y₂ ∈ MSStructure.relMap (M := M) (graphRel f) → y₁ = y₂) := by
  rw [functionGraphAxiom_def, MSSentence.realize_iff, MSBoundedFormula.realize_alls]
  refine ⟨fun hall xs ↦ ?_, fun hxs ys ↦ ?_⟩
  · have h := hall (profileTupleToBVarVal xs)
    rw [MSBoundedFormula.realize_inf, MSBoundedFormula.realize_ex] at h
    rcases h with ⟨⟨y, hy⟩, huniq⟩
    rw [realize_snocDepTuple_rel] at hy
    simp only [MSTerm.realize_var, Sum.elim_inr, BVar.cons_succ, BVar.cons_zero,
      BVar.appendVals_inlAppend, profileTupleToBVarVal_finToBVarProfile] at hy
    refine ⟨⟨y, hy⟩, fun y₁ y₂ hy₁ hy₂ ↦ ?_⟩
    have hu := huniq y₁ y₂
    rw [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_imp,
      realize_snocDepTuple_rel, realize_snocDepTuple_rel, MSBoundedFormula.realize_equal] at hu
    simp only [MSTerm.realize_var, Sum.elim_inr, BVar.cons_succ, BVar.cons_zero,
      BVar.appendVals_inlAppend, profileTupleToBVarVal_finToBVarProfile] at hu
    exact hu hy₁ hy₂
  · obtain ⟨⟨y, hy⟩, huniq⟩ := hxs (fun i ↦ ys (σ i) (finToBVarProfile i))
    rw [MSBoundedFormula.realize_inf, MSBoundedFormula.realize_ex]
    refine ⟨⟨y, ?_⟩, fun y₁ y₂ ↦ ?_⟩
    · rw [realize_snocDepTuple_rel]
      simpa only [MSTerm.realize_var, Sum.elim_inr, BVar.cons_succ, BVar.cons_zero,
        BVar.appendVals_inlAppend] using hy
    · rw [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_imp,
        realize_snocDepTuple_rel, realize_snocDepTuple_rel, MSBoundedFormula.realize_equal]
      simp only [MSTerm.realize_var, Sum.elim_inr, BVar.cons_succ, BVar.cons_zero,
        BVar.appendVals_inlAppend]
      exact huniq y₁ y₂

/-- Theory of function-graph totality and single-valuedness axioms in `L.relationalize`. -/
def functionGraphTheory (L : MSLanguage.{u, v, w} S) : L.relationalize.MSTheory :=
  { ξ | ∃ (n : ℕ) (σ : Fin n → S) (s : S) (f : L.Functions n σ s), ξ = functionGraphAxiom f }

/-- Definitional unfolding of `functionGraphTheory`. -/
lemma functionGraphTheory_def (L : MSLanguage.{u, v, w} S) :
    L.functionGraphTheory =
      { ξ | ∃ (n : ℕ) (σ : Fin n → S) (s : S) (f : L.Functions n σ s),
          ξ = functionGraphAxiom f } := rfl

/-- Membership characterization for `L.functionGraphTheory`. -/
@[grind =] lemma mem_functionGraphTheory_iff {L : MSLanguage.{u, v, w} S}
    {ξ : L.relationalize.MSSentence} :
    ξ ∈ L.functionGraphTheory ↔
      ∃ (n : ℕ) (σ : Fin n → S) (s : S) (f : L.Functions n σ s),
        ξ = functionGraphAxiom f := Iff.rfl

/-- Every canonical relationalized structure `L.relationalizeStructure M` satisfies
`L.functionGraphTheory`. -/
theorem models_functionGraphTheory_relationalizeStructure (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) [L.MSStructure M] :
    @MSTheory.Models S L.relationalize M (relationalizeStructure L M) L.functionGraphTheory := by
  rintro _ ⟨n, σ, s, f, rfl⟩
  let _ : L.relationalize.MSStructure M := relationalizeStructure L M
  rw [realize_functionGraphAxiom_iff]
  intro xs
  refine ⟨⟨MSStructure.funMap f xs, ?_⟩, fun y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  · exact (snocDepTuple_mem_relationalizeStructure_graphRel f xs _).mpr rfl
  · have h₁ := (snocDepTuple_mem_relationalizeStructure_graphRel f xs y₁).mp hy₁
    have h₂ := (snocDepTuple_mem_relationalizeStructure_graphRel f xs y₂).mp hy₂
    exact h₁.symm.trans h₂

/-- Reconstructs the unique `L`-structure on `M` from an `L.relationalize`-structure modeling
`L.functionGraphTheory`. -/
@[instance_reducible] noncomputable def unrelationalizeStructure {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.relationalize.MSStructure M] (hmod : M ⊨ L.functionGraphTheory) :
    L.MSStructure M where
  funMap {n σ s} f xs :=
    Classical.choose (((realize_functionGraphAxiom_iff f).mp (hmod _ ⟨n, σ, s, f, rfl⟩) xs).1)
  relMap {_ _} R := MSStructure.relMap (L := L.relationalize) (origRel R)

/-- Definitional unfolding of `unrelationalizeStructure`. -/
lemma unrelationalizeStructure_def {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L.relationalize.MSStructure M] (hmod : M ⊨ L.functionGraphTheory) :
    unrelationalizeStructure hmod =
      { funMap := fun {n σ s} f xs ↦
          Classical.choose (((realize_functionGraphAxiom_iff f).mp
            (hmod _ ⟨n, σ, s, f, rfl⟩) xs).1)
        relMap := fun {_ _} R ↦ MSStructure.relMap (L := L.relationalize) (origRel R) } := rfl

/-- Relation interpretation in `unrelationalizeStructure hmod` matches `origRel R`. -/
@[simp, grind =] lemma mem_unrelationalizeStructure_relMap {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.relationalize.MSStructure M] (hmod : M ⊨ L.functionGraphTheory)
    {m : ℕ} {τ : Fin m → S} (R : L.Relations m τ) (xs : ∀ i, M (τ i)) :
    xs ∈ @MSStructure.relMap S L M (unrelationalizeStructure hmod) m τ R ↔
      xs ∈ MSStructure.relMap (L := L.relationalize) (M := M) (origRel R) := Iff.rfl

/-- Function evaluation in `unrelationalizeStructure hmod` is characterized by membership in
`graphRel f`. -/
@[simp] lemma unrelationalizeStructure_funMap_eq_iff {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.relationalize.MSStructure M] (hmod : M ⊨ L.functionGraphTheory)
    {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s)
    (xs : ∀ i : Fin n, M (σ i)) (y : M s) :
    @MSStructure.funMap S L M (unrelationalizeStructure hmod) n σ s f xs = y ↔
      snocDepTuple xs y ∈ MSStructure.relMap (L := L.relationalize) (M := M) (graphRel f) := by
  have hax := (realize_functionGraphAxiom_iff f).mp (hmod _ ⟨n, σ, s, f, rfl⟩) xs
  have hchoose : snocDepTuple xs (Classical.choose hax.1) ∈
      MSStructure.relMap (L := L.relationalize) (M := M) (graphRel f) :=
    Classical.choose_spec hax.1
  exact ⟨fun heq ↦ heq ▸ hchoose, fun hy ↦ hax.2 _ y hchoose hy⟩

/-- Unrelationalizing `relationalizeStructure L M` recovers the original `L`-structure on `M`. -/
@[simp] lemma unrelationalizeStructure_relationalizeStructure (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) [instM : L.MSStructure M] :
    @unrelationalizeStructure S L M (relationalizeStructure L M)
      (models_functionGraphTheory_relationalizeStructure L M) = instM := by
  refine MSStructure.ext ?_ ?_
  · funext n σ s f xs
    exact (@unrelationalizeStructure_funMap_eq_iff S L M (relationalizeStructure L M)
      (models_functionGraphTheory_relationalizeStructure L M) n σ s f xs
      (MSStructure.funMap f xs)).mpr
      ((snocDepTuple_mem_relationalizeStructure_graphRel f xs _).mpr rfl)
  · funext _ _ _; rfl

/-- Relationalizing `unrelationalizeStructure hmod` recovers the original `L.relationalize`-
structure on `M`. -/
@[simp] lemma relationalizeStructure_unrelationalizeStructure {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [instR : L.relationalize.MSStructure M] (hmod : M ⊨ L.functionGraphTheory) :
    @relationalizeStructure S L M (unrelationalizeStructure hmod) = instR := by
  refine MSStructure.ext
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun e ↦ PEmpty.elim e) ?_
  funext m τ sym
  cases sym with
  | inl R => rfl
  | inr G =>
    cases G with
    | up g =>
      cases g with
      | mk f =>
        ext zs
        have hsym : (Sum.inr (ULift.up (FunctionGraphSymbol.mk f)) :
            L.relationalize.Relations _ _) = graphRel f := rfl
        rw [hsym, @mem_relationalizeStructure_graphRel S L M (unrelationalizeStructure hmod),
          unrelationalizeStructure_funMap_eq_iff hmod f (initDepTuple zs) (lastDepTuple zs)]
        exact Eq.to_iff (congrArg (· ∈ MSStructure.relMap (graphRel f))
          (funext (snocDepTuple_init_last zs)))

/-- Canonical bijection between `L`-structures on `M` and `L.relationalize`-structures on `M`
modeling `L.functionGraphTheory`. -/
@[simps] noncomputable def relationalizeModelEquiv (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) :
    L.MSStructure M ≃
      { instR : L.relationalize.MSStructure M //
        @MSTheory.Models S L.relationalize M instR L.functionGraphTheory } where
  toFun instM :=
    ⟨@relationalizeStructure S L M instM,
      @models_functionGraphTheory_relationalizeStructure S L M instM⟩
  invFun p := @unrelationalizeStructure S L M p.val p.property
  left_inv instM := @unrelationalizeStructure_relationalizeStructure S L M instM
  right_inv p := Subtype.ext
      (@relationalizeStructure_unrelationalizeStructure S L M p.val p.property)

/-- Definitional unfolding of `relationalizeModelEquiv`. -/
lemma relationalizeModelEquiv_def (L : MSLanguage.{u, v, w} S) (M : S → Type w₁) :
    relationalizeModelEquiv L M =
      { toFun := fun instM ↦
          ⟨@relationalizeStructure S L M instM,
            @models_functionGraphTheory_relationalizeStructure S L M instM⟩
        invFun := fun p ↦ @unrelationalizeStructure S L M p.val p.property
        left_inv := fun instM ↦ @unrelationalizeStructure_relationalizeStructure S L M instM
        right_inv := fun p ↦
          Subtype.ext
            (@relationalizeStructure_unrelationalizeStructure S L M p.val p.property) } := rfl

end FirstOrder.MSLanguage

end RelationalLanguage
