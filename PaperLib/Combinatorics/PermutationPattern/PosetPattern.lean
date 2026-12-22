module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.RingTheory.PowerSeries.Basic
public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import PaperLib.Combinatorics.PermutationPattern.TopStatistics

import Mathlib.Tactic.FinCases

/-!
# Partially Ordered Permutation Patterns

Foundational theory of partially ordered permutation patterns (`PosetPattern`) under standard Lean
axioms, defined by finite nonempty labeled partially ordered sets on `Fin k` (`k = predSize + 1`),
embeddings and avoidance in permutations (`Equiv.Perm.ContainsPosetPattern`,
`Equiv.Perm.AvoidsPosetPattern`), comparability and Hasse graphs with the bipartite-pattern
characterization (no $3$-chains), complete bipartite patterns `PosetPattern.completeBipartite`,
classical pattern embedding `PosetPattern.ofPatternPerm`, label-complement
(`PosetPattern.complement`) and order-dual (`PosetPattern.dual`) symmetries, avoidance counting
(`PosetPattern.avoidCount`), ordinary and exponential generating functions
(`PosetPattern.avoidOgf`, `PosetPattern.avoidEgf`), and Wilf-equivalence
(`PosetPattern.IsWilfEquivalent`).

## Main declarations

- `PosetPattern`, `PosetPattern.size`, `PosetPattern.size_pos`, `PosetPattern.le`,
  `PosetPattern.lt`, `PosetPattern.eq_of_size_eq`, `PosetPattern.eq_of_size_eq_lt`,
  `PosetPattern.ext_iff`, `PosetPattern.ofPartialOrder`, `PosetPattern.ofStrictRel`: core labeled
  poset pattern type and constructors.
- `PosetPattern.ofPatternPerm`, `PosetPattern.completeBipartite`, `PosetPattern.complement`,
  `PosetPattern.dual`: classical patterns as linear posets, complete bipartite POPs, and trivial
  label-complement and order-dual operations.
- `PosetPattern.comparabilityGraph`, `PosetPattern.hasseGraph`, `PosetPattern.IsBipartite`,
  `PosetPattern.isBipartite_iff_not_exists_chain_three`,
  `PosetPattern.hasseGraph_eq_comparabilityGraph_of_isBipartite`,
  `PosetPattern.isBipartite_completeBipartite`: comparability and Hasse graphs of a POP and the
  equivalence between graph bipartiteness and having no $3$-chain.
- `PosetPattern.IsEmbedding`, `Equiv.Perm.ContainsPosetPattern`, `Equiv.Perm.AvoidsPosetPattern`,
  `Equiv.Perm.avoidsPosetPattern_ofPatternPerm_iff`,
  `Equiv.Perm.avoidsPosetPattern_mul_revPerm_iff`, `Equiv.Perm.avoidsPosetPattern_revPerm_mul_iff`,
  `Equiv.Perm.avoidsPosetPattern_revComplement_iff`,
  `Equiv.Perm.avoidsPosetPattern_completeBipartite_iff`: pattern embeddings, avoidance, bridge to
  classical permutation patterns, and trivial bijection transport.
- `PosetPattern.avoidFinset`, `PosetPattern.avoidCount`, `PosetPattern.avoidOgf`,
  `PosetPattern.avoidEgf`, `PosetPattern.IsWilfEquivalent`,
  `PosetPattern.isWilfEquivalent_complement`, `PosetPattern.isWilfEquivalent_dual`,
  `PosetPattern.isWilfEquivalent_iff_avoidOgf_eq`, `PosetPattern.isWilfEquivalent_iff_avoidEgf_eq`:
  avoidance enumeration, generating functions, and Wilf-equivalence.

## References

* Sergey Kitaev, Artem Pyatkin, *On permutations avoiding partially ordered patterns defined by
  bipartite graphs*, arXiv:2204.08936 (2022) (source licensed under CC BY 4.0).
-/

public section

private lemma preorder_lt_irrefl {α : Type*} (r : Preorder α) (a : α) :
    ¬ @LT.lt α r.toLT a a := @lt_irrefl α r a

private lemma preorder_lt_trans {α : Type*} (r : Preorder α) {a b c : α} :
    @LT.lt α r.toLT a b → @LT.lt α r.toLT b c → @LT.lt α r.toLT a c := @lt_trans α r a b c

private lemma preorder_lt_asymm {α : Type*} (r : Preorder α) {a b : α} :
    @LT.lt α r.toLT a b → ¬ @LT.lt α r.toLT b a := @lt_asymm α r a b

private lemma preorder_le_refl {α : Type*} (r : Preorder α) (a : α) :
    @LE.le α r.toLE a a := @le_refl α r a

private lemma preorder_le_trans {α : Type*} (r : Preorder α) {a b c : α} :
    @LE.le α r.toLE a b → @LE.le α r.toLE b c → @LE.le α r.toLE a c := @le_trans α r a b c

private lemma partialOrder_le_antisymm {α : Type*} (r : PartialOrder α) {a b : α} :
    @LE.le α r.toLE a b → @LE.le α r.toLE b a → a = b := @le_antisymm α r a b

private lemma preorder_lt_iff_le_not_ge {α : Type*} (r : Preorder α) {a b : α} :
    @LT.lt α r.toLT a b ↔ @LE.le α r.toLE a b ∧ ¬ @LE.le α r.toLE b a :=
  @lt_iff_le_not_ge α r a b

private lemma partialOrder_le_iff_eq_or_lt {α : Type*} (r : PartialOrder α) {a b : α} :
    @LE.le α r.toLE a b ↔ a = b ∨ @LT.lt α r.toLT a b := @le_iff_eq_or_lt α r a b

private lemma preorder_ne_of_lt {α : Type*} (r : Preorder α) {a b : α}
    (h : @LT.lt α r.toLT a b) : a ≠ b := @ne_of_lt α r a b h

/-- A partially ordered pattern (POP) of positive length `predSize + 1`, represented by a partial
order `rel` on `Fin (predSize + 1)`. -/
structure PosetPattern where
  /-- One less than the cardinality of the pattern, ensuring positivity. -/
  predSize : ℕ
  /-- The underlying partial order on positions `Fin (predSize + 1)`. -/
  rel : PartialOrder (Fin (predSize + 1))

namespace PosetPattern

section Core

/-- The number of elements (length) of a partially ordered pattern `p`. -/
@[expose] def size (p : PosetPattern) : ℕ := p.predSize + 1

theorem size_def (p : PosetPattern) : p.size = p.predSize + 1 := rfl

/-- Every `PosetPattern` has strictly positive size. -/
theorem size_pos (p : PosetPattern) : 0 < p.size := Nat.succ_pos p.predSize

/-- The non-strict order relation on positions of `p`. -/
def le (p : PosetPattern) (a b : Fin p.size) : Prop :=
  @LE.le (Fin p.size) p.rel.toLE a b

/-- The strict order relation on positions of `p`. -/
def lt (p : PosetPattern) (a b : Fin p.size) : Prop :=
  @LT.lt (Fin p.size) p.rel.toLT a b

theorem le_def (p : PosetPattern) (a b : Fin p.size) :
    p.le a b ↔ @LE.le (Fin p.size) p.rel.toLE a b := Iff.rfl

theorem lt_def (p : PosetPattern) (a b : Fin p.size) :
    p.lt a b ↔ @LT.lt (Fin p.size) p.rel.toLT a b := Iff.rfl

@[simp] theorem lt_irrefl (p : PosetPattern) (a : Fin p.size) : ¬ p.lt a a :=
  preorder_lt_irrefl p.rel.toPreorder a

/-- Transitivity of the strict order relation of a `PosetPattern`. -/
theorem lt_trans (p : PosetPattern) {a b c : Fin p.size} :
    p.lt a b → p.lt b c → p.lt a c :=
  preorder_lt_trans p.rel.toPreorder

/-- Asymmetry of the strict order relation of a `PosetPattern`. -/
theorem lt_asymm (p : PosetPattern) {a b : Fin p.size} :
    p.lt a b → ¬ p.lt b a :=
  preorder_lt_asymm p.rel.toPreorder

/-- Reflexivity of the non-strict order relation of a `PosetPattern`. -/
theorem le_refl (p : PosetPattern) (a : Fin p.size) : p.le a a :=
  preorder_le_refl p.rel.toPreorder a

/-- Transitivity of the non-strict order relation of a `PosetPattern`. -/
theorem le_trans (p : PosetPattern) {a b c : Fin p.size} :
    p.le a b → p.le b c → p.le a c :=
  preorder_le_trans p.rel.toPreorder

/-- Antisymmetry of the non-strict order relation of a `PosetPattern`. -/
theorem le_antisymm (p : PosetPattern) {a b : Fin p.size} :
    p.le a b → p.le b a → a = b :=
  partialOrder_le_antisymm p.rel

theorem lt_iff_le_not_le (p : PosetPattern) {a b : Fin p.size} :
    p.lt a b ↔ p.le a b ∧ ¬ p.le b a :=
  preorder_lt_iff_le_not_ge p.rel.toPreorder

theorem le_iff_eq_or_lt (p : PosetPattern) {a b : Fin p.size} :
    p.le a b ↔ a = b ∨ p.lt a b :=
  partialOrder_le_iff_eq_or_lt p.rel

/-- Distinctness of strictly comparable elements in a `PosetPattern`. -/
theorem ne_of_lt {p : PosetPattern} {a b : Fin p.size} (h : p.lt a b) : a ≠ b :=
  preorder_ne_of_lt p.rel.toPreorder h

private lemma partialOrder_eq_of_le_iff {α : Type*} {r₁ r₂ : PartialOrder α}
    (h : ∀ a b : α, @LE.le α r₁.toLE a b ↔ @LE.le α r₂.toLE a b) : r₁ = r₂ :=
  @PartialOrder.ext α r₁ r₂ fun a b ↦ h a b

/-- Two `PosetPattern` values with equal size and equivalent non-strict relations are equal. -/
theorem eq_of_size_eq {p q : PosetPattern} (hsz : p.size = q.size)
    (hle : ∀ a b : Fin p.size, p.le a b ↔ q.le (a.cast hsz) (b.cast hsz)) : p = q := by
  cases p with
  | mk m rp =>
    cases q with
    | mk n rq =>
      have hmn : m = n := Nat.succ.inj hsz
      subst hmn
      congr 1
      exact partialOrder_eq_of_le_iff fun a b ↦ hle a b

/-- Two `PosetPattern` values with equal size and equivalent strict relations are equal. -/
theorem eq_of_size_eq_lt {p q : PosetPattern} (hsz : p.size = q.size)
    (hlt : ∀ a b : Fin p.size, p.lt a b ↔ q.lt (a.cast hsz) (b.cast hsz)) : p = q :=
  eq_of_size_eq hsz fun a b ↦ by
    rw [p.le_iff_eq_or_lt, q.le_iff_eq_or_lt, hlt a b, (Fin.cast_injective hsz).eq_iff]

/-- Extensionality characterization of `PosetPattern`. -/
theorem ext_iff {p q : PosetPattern} :
    p = q ↔ ∃ hsz : p.size = q.size,
      ∀ a b : Fin p.size, p.lt a b ↔ q.lt (a.cast hsz) (b.cast hsz) :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, fun _ _ ↦ Iff.rfl⟩, fun ⟨hsz, hlt⟩ ↦ eq_of_size_eq_lt hsz hlt⟩

/-- Construct a `PosetPattern` from any positive size `n` and partial order on `Fin n`. -/
@[expose] def ofPartialOrder {n : ℕ} (hn : 0 < n) (r : PartialOrder (Fin n)) : PosetPattern :=
  match n, hn with
  | m + 1, _ => ⟨m, r⟩

@[simp, grind =] theorem size_ofPartialOrder {n : ℕ} (hn : 0 < n) (r : PartialOrder (Fin n)) :
    (ofPartialOrder hn r).size = n := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m => rfl

@[grind =] theorem le_ofPartialOrder_iff {n : ℕ} (hn : 0 < n) (r : PartialOrder (Fin n))
    (a b : Fin (ofPartialOrder hn r).size) :
    (ofPartialOrder hn r).le a b ↔
      @LE.le (Fin n) r.toLE (a.cast (size_ofPartialOrder hn r))
        (b.cast (size_ofPartialOrder hn r)) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m => rfl

@[grind =] theorem lt_ofPartialOrder_iff {n : ℕ} (hn : 0 < n) (r : PartialOrder (Fin n))
    (a b : Fin (ofPartialOrder hn r).size) :
    (ofPartialOrder hn r).lt a b ↔
      @LT.lt (Fin n) r.toLT (a.cast (size_ofPartialOrder hn r))
        (b.cast (size_ofPartialOrder hn r)) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m => rfl

/-- Construct a `PosetPattern` from any irreflexive transitive strict relation `r` on `Fin n`
(`0 < n`), preserving `r` as the strict order relation. -/
@[expose] def ofStrictRel {n : ℕ} (hn : 0 < n) (r : Fin n → Fin n → Prop)
    (hirr : ∀ i, ¬ r i i) (htrans : ∀ i j k, r i j → r j k → r i k) : PosetPattern :=
  ofPartialOrder hn
    { le := fun i j ↦ i = j ∨ r i j
      lt := r
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun _ _ _ h1 h2 ↦ by
        rcases h1 with rfl | h1
        · exact h2
        · rcases h2 with rfl | h2
          · exact Or.inr h1
          · exact Or.inr (htrans _ _ _ h1 h2)
      le_antisymm := fun _ _ h1 h2 ↦ by
        rcases h1 with rfl | h1
        · rfl
        · rcases h2 with rfl | h2
          · rfl
          · exact absurd (htrans _ _ _ h1 h2) (hirr _)
      lt_iff_le_not_ge := fun i j ↦
        ⟨fun hij ↦ ⟨Or.inr hij, fun hji ↦ by
            rcases hji with rfl | hji
            · exact hirr _ hij
            · exact hirr _ (htrans _ _ _ hij hji)⟩,
         fun ⟨hij, hji⟩ ↦ hij.elim (fun heq ↦ absurd (Or.inl heq.symm) hji) id⟩ }

@[simp, grind =] theorem size_ofStrictRel {n : ℕ} (hn : 0 < n) (r : Fin n → Fin n → Prop)
    (hirr : ∀ i, ¬ r i i) (htrans : ∀ i j k, r i j → r j k → r i k) :
    (ofStrictRel hn r hirr htrans).size = n :=
  size_ofPartialOrder hn _

@[simp, grind =] theorem lt_ofStrictRel_iff {n : ℕ} (hn : 0 < n) (r : Fin n → Fin n → Prop)
    (hirr : ∀ i, ¬ r i i) (htrans : ∀ i j k, r i j → r j k → r i k)
    (a b : Fin (ofStrictRel hn r hirr htrans).size) :
    (ofStrictRel hn r hirr htrans).lt a b ↔
      r (a.cast (size_ofStrictRel hn r hirr htrans))
        (b.cast (size_ofStrictRel hn r hirr htrans)) :=
  lt_ofPartialOrder_iff hn _ a b

/-- Embed a classical `PatternPerm` as a linear `PosetPattern` where `i < j` iff
`σ.perm i < σ.perm j`. -/
def ofPatternPerm (σ : PatternPerm) : PosetPattern :=
  ofStrictRel σ.size_pos (fun i j ↦ σ.perm i < σ.perm j)
    (fun _ h ↦ Nat.lt_irrefl _ h) (fun _ _ _ h1 h2 ↦ Nat.lt_trans h1 h2)

@[simp, grind =] theorem size_ofPatternPerm (σ : PatternPerm) :
    (ofPatternPerm σ).size = σ.size :=
  size_ofStrictRel σ.size_pos _ _ _

@[simp, grind =] theorem lt_ofPatternPerm_iff (σ : PatternPerm) (a b : Fin (ofPatternPerm σ).size) :
    (ofPatternPerm σ).lt a b ↔
      σ.perm (a.cast (size_ofPatternPerm σ)) < σ.perm (b.cast (size_ofPatternPerm σ)) :=
  lt_ofStrictRel_iff σ.size_pos _ _ _ a b

/-- The complete bipartite POP `(A / B)` of length `k > 0`, where every position outside `A`
is strictly below every position inside `A`. -/
def completeBipartite (k : ℕ) (hk : 0 < k) (A : Finset (Fin k)) : PosetPattern :=
  ofStrictRel hk (fun i j ↦ i ∉ A ∧ j ∈ A) (fun _ h ↦ h.1 h.2) (fun _ _ _ h1 h2 ↦ ⟨h1.1, h2.2⟩)

@[simp, grind =] theorem size_completeBipartite (k : ℕ) (hk : 0 < k) (A : Finset (Fin k)) :
    (completeBipartite k hk A).size = k :=
  size_ofStrictRel hk _ _ _

@[simp, grind =] theorem lt_completeBipartite_iff (k : ℕ) (hk : 0 < k) (A : Finset (Fin k))
    (a b : Fin (completeBipartite k hk A).size) :
    (completeBipartite k hk A).lt a b ↔
      a.cast (size_completeBipartite k hk A) ∉ A ∧
        b.cast (size_completeBipartite k hk A) ∈ A :=
  lt_ofStrictRel_iff hk _ _ _ a b

end Core

section Symmetries

/-- Applying the label-complement involution `x ↦ p.size - 1 - x` (`Fin.rev`) to the labels of
`p` without reversing the poset relation: `a < b` in `p.complement` iff `a.rev < b.rev` in `p`. -/
def complement (p : PosetPattern) : PosetPattern :=
  ofStrictRel p.size_pos (fun a b ↦ p.lt a.rev b.rev)
    (fun a ↦ p.lt_irrefl a.rev) (fun _ _ _ h1 h2 ↦ p.lt_trans h1 h2)

@[simp, grind =] theorem size_complement (p : PosetPattern) : p.complement.size = p.size :=
  size_ofStrictRel p.size_pos _ _ _

@[simp, grind =] theorem lt_complement_iff (p : PosetPattern) (a b : Fin p.complement.size) :
    p.complement.lt a b ↔
      p.lt (a.cast (size_complement p)).rev (b.cast (size_complement p)).rev :=
  lt_ofStrictRel_iff p.size_pos _ _ _ a b

private lemma rev_cast {m n : ℕ} (h : m = n) (a : Fin m) :
    (a.cast h).rev = a.rev.cast h := by
  subst h; rfl

@[simp, grind =] theorem complement_complement (p : PosetPattern) :
    p.complement.complement = p := by
  refine eq_of_size_eq_lt (by simp) fun a b ↦ ?_
  simp only [lt_complement_iff, rev_cast, Fin.cast_cast, Fin.rev_rev]

/-- Order-dual `PosetPattern` obtained by flipping the underlying poset upside down (`a < b` in
`p.dual` iff `b < a` in `p`). -/
def dual (p : PosetPattern) : PosetPattern :=
  ofStrictRel p.size_pos (fun a b ↦ p.lt b a)
    (fun a ↦ p.lt_irrefl a) (fun _ _ _ h1 h2 ↦ p.lt_trans h2 h1)

@[simp, grind =] theorem size_dual (p : PosetPattern) : p.dual.size = p.size :=
  size_ofStrictRel p.size_pos _ _ _

@[simp, grind =] theorem lt_dual_iff (p : PosetPattern) (a b : Fin p.dual.size) :
    p.dual.lt a b ↔ p.lt (b.cast (size_dual p)) (a.cast (size_dual p)) :=
  lt_ofStrictRel_iff p.size_pos _ _ _ a b

@[simp, grind =] theorem dual_dual (p : PosetPattern) : p.dual.dual = p := by
  refine eq_of_size_eq_lt (by simp) fun a b ↦ ?_
  simp only [lt_dual_iff, Fin.cast_cast]

/-- Label-complementation commutes with order-duality. -/
theorem dual_complement (p : PosetPattern) : p.complement.dual = p.dual.complement := by
  refine eq_of_size_eq_lt (by simp) fun a b ↦ ?_
  simp only [lt_dual_iff, lt_complement_iff, rev_cast, Fin.cast_cast]

/-- Label-complementing a complete bipartite POP maps its upper set via `Fin.revPerm`. -/
theorem completeBipartite_complement (k : ℕ) (hk : 0 < k) (A : Finset (Fin k)) :
    (completeBipartite k hk A).complement =
      completeBipartite k hk (A.map Fin.revPerm.toEmbedding) := by
  refine eq_of_size_eq_lt (by simp) fun a b ↦ ?_
  have hmem : ∀ x : Fin k, x ∈ A.map Fin.revPerm.toEmbedding ↔ x.rev ∈ A := fun x ↦ by
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Fin.revPerm_apply]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, Fin.rev_rev]; exact hy,
      fun hx ↦ ⟨x.rev, hx, Fin.rev_rev x⟩⟩
  simp only [lt_complement_iff, lt_completeBipartite_iff, hmem, rev_cast, Fin.cast_cast]

/-- Taking the order-dual of a complete bipartite POP replaces `A` by `Finset.univ \ A`. -/
theorem completeBipartite_dual (k : ℕ) (hk : 0 < k) (A : Finset (Fin k)) :
    (completeBipartite k hk A).dual = completeBipartite k hk (Finset.univ \ A) := by
  refine eq_of_size_eq_lt (by simp) fun a b ↦ ?_
  simp only [lt_dual_iff, lt_completeBipartite_iff, Fin.cast_cast, Finset.mem_sdiff,
    Finset.mem_univ, true_and, not_not]
  exact and_comm

end Symmetries

section BipartiteGraph

/-- The comparability simple graph of a POP `p`, joining distinct comparable elements `p.lt a b`
or `p.lt b a`. -/
def comparabilityGraph (p : PosetPattern) : SimpleGraph (Fin p.size) where
  Adj a b := p.lt a b ∨ p.lt b a
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun a h ↦ h.elim (p.lt_irrefl a) (p.lt_irrefl a)⟩

theorem comparabilityGraph_adj_iff (p : PosetPattern) (a b : Fin p.size) :
    p.comparabilityGraph.Adj a b ↔ p.lt a b ∨ p.lt b a := Iff.rfl

/-- The Hasse diagram simple graph of a POP `p`, joining `a` and `b` iff one covers the other in
`p`. -/
def hasseGraph (p : PosetPattern) : SimpleGraph (Fin p.size) where
  Adj a b := (p.lt a b ∧ ¬ ∃ m, p.lt a m ∧ p.lt m b) ∨
    (p.lt b a ∧ ¬ ∃ m, p.lt b m ∧ p.lt m a)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun a h ↦ h.elim (fun h1 ↦ p.lt_irrefl a h1.1) (fun h2 ↦ p.lt_irrefl a h2.1)⟩

theorem hasseGraph_adj_iff (p : PosetPattern) (a b : Fin p.size) :
    p.hasseGraph.Adj a b ↔
      (p.lt a b ∧ ¬ ∃ m, p.lt a m ∧ p.lt m b) ∨
        (p.lt b a ∧ ¬ ∃ m, p.lt b m ∧ p.lt m a) := Iff.rfl

/-- A POP is *bipartite* when its comparability graph is a bipartite simple graph. -/
def IsBipartite (p : PosetPattern) : Prop := p.comparabilityGraph.IsBipartite

theorem isBipartite_def (p : PosetPattern) : p.IsBipartite ↔ p.comparabilityGraph.IsBipartite :=
  Iff.rfl

/-- A partially ordered pattern is bipartite if and only if its poset contains no $3$-element
strictly increasing chain (`a < b < c`). -/
theorem isBipartite_iff_not_exists_chain_three (p : PosetPattern) :
    p.IsBipartite ↔ ¬ ∃ a b c : Fin p.size, p.lt a b ∧ p.lt b c := by
  classical
  constructor
  · intro hb ⟨a, b, c, hab, hbc⟩
    have hac : p.lt a c := p.lt_trans hab hbc
    rcases hb with ⟨col⟩
    have h1 : (col a).val ≠ (col b).val := Fin.val_ne_of_ne (col.valid (Or.inl hab))
    have h2 : (col b).val ≠ (col c).val := Fin.val_ne_of_ne (col.valid (Or.inl hbc))
    have h3 : (col a).val ≠ (col c).val := Fin.val_ne_of_ne (col.valid (Or.inl hac))
    have ha := (col a).isLt
    have hb' := (col b).isLt
    have hc := (col c).isLt
    omega
  · intro hno
    let s : Set (Fin p.size) := {a | ¬ ∃ x, p.lt x a}
    let t : Set (Fin p.size) := {a | ∃ x, p.lt x a}
    refine (SimpleGraph.IsBipartiteWith.isBipartite (G := p.comparabilityGraph) (s := s) (t := t)
      ⟨Set.disjoint_left.mpr fun a ha1 ha2 ↦ ha1 ha2, ?_⟩)
    intro u v huv
    rw [comparabilityGraph_adj_iff] at huv
    rcases huv with hlt | hlt
    · left
      refine ⟨fun ⟨w, hw⟩ ↦ hno ⟨w, u, v, hw, hlt⟩, ⟨u, hlt⟩⟩
    · right
      refine ⟨⟨v, hlt⟩, fun ⟨w, hw⟩ ↦ hno ⟨w, v, u, hw, hlt⟩⟩

/-- Every bipartite POP has identical Hasse and comparability graphs. -/
theorem hasseGraph_eq_comparabilityGraph_of_isBipartite {p : PosetPattern} (hp : p.IsBipartite) :
    p.hasseGraph = p.comparabilityGraph := by
  have hno := (isBipartite_iff_not_exists_chain_three p).mp hp
  ext u v
  rw [hasseGraph_adj_iff, comparabilityGraph_adj_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨h, fun ⟨m, hm1, hm2⟩ ↦ hno ⟨u, m, v, hm1, hm2⟩⟩
    · exact Or.inr ⟨h, fun ⟨m, hm1, hm2⟩ ↦ hno ⟨v, m, u, hm1, hm2⟩⟩

/-- For bipartite POPs, the Hasse graph is also bipartite. -/
theorem isBipartite_hasseGraph_of_isBipartite {p : PosetPattern} (hp : p.IsBipartite) :
    p.hasseGraph.IsBipartite := by
  rw [hasseGraph_eq_comparabilityGraph_of_isBipartite hp]
  exact (isBipartite_def p).mp hp

/-- Every complete bipartite POP `(A / B)` is bipartite. -/
theorem isBipartite_completeBipartite (k : ℕ) (hk : 0 < k) (A : Finset (Fin k)) :
    (completeBipartite k hk A).IsBipartite := by
  rw [isBipartite_iff_not_exists_chain_three]
  rintro ⟨a, b, c, hab, hbc⟩
  simp only [lt_completeBipartite_iff] at hab hbc
  exact hbc.1 hab.2

theorem isBipartite_complement_iff (p : PosetPattern) :
    p.complement.IsBipartite ↔ p.IsBipartite := by
  simp only [isBipartite_iff_not_exists_chain_three, lt_complement_iff]
  constructor
  · intro h ⟨a, b, c, hab, hbc⟩
    refine h ⟨a.rev.cast p.size_complement.symm, b.rev.cast p.size_complement.symm,
      c.rev.cast p.size_complement.symm, ?_, ?_⟩ <;>
      simpa only [Fin.cast_cast, Fin.cast_eq_self, Fin.rev_rev]
  · intro h ⟨a, b, c, hab, hbc⟩
    exact h ⟨(a.cast p.size_complement).rev, (b.cast p.size_complement).rev,
      (c.cast p.size_complement).rev, hab, hbc⟩

theorem isBipartite_dual_iff (p : PosetPattern) :
    p.dual.IsBipartite ↔ p.IsBipartite := by
  simp only [isBipartite_iff_not_exists_chain_three, lt_dual_iff]
  constructor
  · intro h ⟨a, b, c, hab, hbc⟩
    exact h ⟨c.cast p.size_dual.symm, b.cast p.size_dual.symm, a.cast p.size_dual.symm,
      by simpa only [Fin.cast_cast, Fin.cast_eq_self] using hbc,
      by simpa only [Fin.cast_cast, Fin.cast_eq_self] using hab⟩
  · intro h ⟨a, b, c, hab, hbc⟩
    exact h ⟨c.cast p.size_dual, b.cast p.size_dual, a.cast p.size_dual, hbc, hab⟩

end BipartiteGraph

/-- An order-embedding `e : Fin p.size ↪o Fin n` is an occurrence of POP `p` in `ω` when `p.lt a b`
implies `ω (e a) < ω (e b)`. -/
def IsEmbedding (p : PosetPattern) {n : ℕ} (ω : Equiv.Perm (Fin n))
    (e : Fin p.size ↪o Fin n) : Prop :=
  ∀ a b : Fin p.size, p.lt a b → ω (e a) < ω (e b)

theorem isEmbedding_def (p : PosetPattern) {n : ℕ} (ω : Equiv.Perm (Fin n))
    (e : Fin p.size ↪o Fin n) :
    p.IsEmbedding ω e ↔ ∀ a b : Fin p.size, p.lt a b → ω (e a) < ω (e b) := Iff.rfl

end PosetPattern

namespace Equiv.Perm

section Avoidance

/-- `ω : Perm (Fin n)` contains a POP `p` when there exists an occurrence of `p` in `ω`. -/
def ContainsPosetPattern {n : ℕ} (ω : Perm (Fin n)) (p : PosetPattern) : Prop :=
  ∃ e : Fin p.size ↪o Fin n, p.IsEmbedding ω e

theorem containsPosetPattern_iff {n : ℕ} (ω : Perm (Fin n)) (p : PosetPattern) :
    ω.ContainsPosetPattern p ↔ ∃ e : Fin p.size ↪o Fin n, p.IsEmbedding ω e := Iff.rfl

/-- `ω : Perm (Fin n)` avoids a POP `p` when `ω` contains no occurrence of `p`. -/
def AvoidsPosetPattern {n : ℕ} (ω : Perm (Fin n)) (p : PosetPattern) : Prop :=
  ¬ ω.ContainsPosetPattern p

theorem avoidsPosetPattern_iff {n : ℕ} (ω : Perm (Fin n)) (p : PosetPattern) :
    ω.AvoidsPosetPattern p ↔ ¬ ω.ContainsPosetPattern p := Iff.rfl

theorem avoidsPosetPattern_iff_forall {n : ℕ} (ω : Perm (Fin n)) (p : PosetPattern) :
    ω.AvoidsPosetPattern p ↔ ∀ e : Fin p.size ↪o Fin n, ¬ p.IsEmbedding ω e := by
  rw [avoidsPosetPattern_iff, containsPosetPattern_iff, not_exists]

end Avoidance

end Equiv.Perm

namespace PosetPattern

/-- Any permutation containing a POP `p` has length at least `p.size`. -/
theorem size_le_of_containsPosetPattern {n : ℕ} {ω : Equiv.Perm (Fin n)} {p : PosetPattern}
    (h : ω.ContainsPosetPattern p) : p.size ≤ n := by
  rw [Equiv.Perm.containsPosetPattern_iff] at h
  rcases h with ⟨e, _⟩
  simpa using Fintype.card_le_of_injective e e.injective

end PosetPattern

namespace Equiv.Perm

section AvoidanceTransport

/-- Every permutation of length strictly smaller than `p.size` avoids `p`. -/
theorem avoidsPosetPattern_of_lt {n : ℕ} (ω : Perm (Fin n)) {p : PosetPattern}
    (hlt : n < p.size) : ω.AvoidsPosetPattern p := by
  rw [avoidsPosetPattern_iff]
  exact fun h ↦ not_le_of_gt hlt (PosetPattern.size_le_of_containsPosetPattern h)

/-- A classical permutation pattern embedded as a linear POP occurs in `ω` iff the classical
pattern `σ` occurs in `ω`. -/
theorem containsPosetPattern_ofPatternPerm_iff {n : ℕ} (ω : Perm (Fin n)) (σ : PatternPerm) :
    ω.ContainsPosetPattern (PosetPattern.ofPatternPerm σ) ↔ ω.ContainsPattern σ := by
  rw [containsPattern_iff_exists_orderEmbedding, containsPosetPattern_iff]
  let castIso : Fin (PosetPattern.ofPatternPerm σ).size ≃o Fin σ.size :=
    Fin.castOrderIso (PosetPattern.size_ofPatternPerm σ)
  constructor
  · rintro ⟨e, he⟩
    rw [PosetPattern.isEmbedding_def] at he
    refine ⟨castIso.symm.toOrderEmbedding.trans e, fun i j ↦ ?_⟩
    change ω (e (castIso.symm i)) < ω (e (castIso.symm j)) ↔ σ.perm i < σ.perm j
    constructor
    · intro hlt
      rcases lt_trichotomy (σ.perm i) (σ.perm j) with h | h | h
      · exact h
      · exact absurd (σ.perm.injective h) fun hij ↦ lt_irrefl _ (hij ▸ hlt)
      · have hrev : (PosetPattern.ofPatternPerm σ).lt (castIso.symm j) (castIso.symm i) := by
          rw [PosetPattern.lt_ofPatternPerm_iff]
          simpa [castIso] using h
        exact absurd (lt_trans hlt (he _ _ hrev)) (lt_irrefl _)
    · intro hlt
      refine he (castIso.symm i) (castIso.symm j) ?_
      rw [PosetPattern.lt_ofPatternPerm_iff]
      simpa [castIso] using hlt
  · rintro ⟨e, he⟩
    refine ⟨castIso.toOrderEmbedding.trans e, ?_⟩
    rw [PosetPattern.isEmbedding_def]
    intro a b hab
    rw [PosetPattern.lt_ofPatternPerm_iff] at hab
    exact (he (a.cast (PosetPattern.size_ofPatternPerm σ))
      (b.cast (PosetPattern.size_ofPatternPerm σ))).mpr hab

/-- Classical pattern avoidance coincides with POP avoidance of `ofPatternPerm σ`. -/
theorem avoidsPosetPattern_ofPatternPerm_iff {n : ℕ} (ω : Perm (Fin n)) (σ : PatternPerm) :
    ω.AvoidsPosetPattern (PosetPattern.ofPatternPerm σ) ↔ ω.AvoidsPattern σ :=
  (ω.avoidsPosetPattern_iff _).trans
    ((ω.containsPosetPattern_ofPatternPerm_iff σ).not.trans (ω.avoidsPattern_iff σ).symm)

private def compRevEmbedding {m m' n : ℕ} (hsz : m' = m) (e : Fin m ↪o Fin n) :
    Fin m' ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i ↦ (e (i.cast hsz).rev).rev) fun _ _ hij ↦
    Fin.rev_lt_rev.mpr (e.strictMono (Fin.rev_lt_rev.mpr ((Fin.cast_strictMono hsz) hij)))

private lemma compRevEmbedding_apply {m m' n : ℕ} (hsz : m' = m)
    (e : Fin m ↪o Fin n) (i : Fin m') :
    compRevEmbedding hsz e i = (e (i.cast hsz).rev).rev := rfl

private lemma rev_cast_fin {m n : ℕ} (h : m = n) (a : Fin m) :
    (a.cast h).rev = a.rev.cast h := by
  subst h; rfl

/-- Position reversal `ω * Fin.revPerm` reflects POP containment via label-complementation
`p.complement`. -/
theorem containsPosetPattern_mul_revPerm_iff {n : ℕ} (ω : Perm (Fin n)) (p : PosetPattern) :
    (ω * Fin.revPerm).ContainsPosetPattern p ↔ ω.ContainsPosetPattern p.complement := by
  simp only [containsPosetPattern_iff, PosetPattern.isEmbedding_def]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨compRevEmbedding p.size_complement e, fun a b hab ↦ ?_⟩
    rw [PosetPattern.lt_complement_iff] at hab
    simpa only [compRevEmbedding_apply, mul_apply, Fin.revPerm_apply, Fin.rev_rev] using he _ _ hab
  · rintro ⟨e, he⟩
    refine ⟨compRevEmbedding p.size_complement.symm e, fun a b hab ↦ ?_⟩
    have hcomp : p.complement.lt (a.rev.cast p.size_complement.symm)
        (b.rev.cast p.size_complement.symm) := by
      rw [PosetPattern.lt_complement_iff]
      simpa only [Fin.cast_cast, Fin.cast_eq_self, Fin.rev_rev] using hab
    simpa only [mul_apply, Fin.revPerm_apply, compRevEmbedding_apply, rev_cast_fin,
      Fin.rev_rev] using he _ _ hcomp

/-- Position reversal `ω * Fin.revPerm` reflects POP avoidance via `p.complement`. -/
theorem avoidsPosetPattern_mul_revPerm_iff {n : ℕ} (ω : Perm (Fin n)) (p : PosetPattern) :
    (ω * Fin.revPerm).AvoidsPosetPattern p ↔ ω.AvoidsPosetPattern p.complement :=
  (avoidsPosetPattern_iff _ _).trans
    ((ω.containsPosetPattern_mul_revPerm_iff p).not.trans (avoidsPosetPattern_iff _ _).symm)

private def compCastEmbedding {m m' n : ℕ} (hsz : m' = m) (e : Fin m ↪o Fin n) :
    Fin m' ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i ↦ e (i.cast hsz)) fun _ _ hij ↦
    e.strictMono ((Fin.cast_strictMono hsz) hij)

private lemma compCastEmbedding_apply {m m' n : ℕ} (hsz : m' = m)
    (e : Fin m ↪o Fin n) (i : Fin m') :
    compCastEmbedding hsz e i = e (i.cast hsz) := rfl

/-- Value complementation `Fin.revPerm * ω` reflects POP containment via horizontal poset flip
`p.dual`. -/
theorem containsPosetPattern_revPerm_mul_iff {n : ℕ} (ω : Perm (Fin n)) (p : PosetPattern) :
    (Fin.revPerm * ω).ContainsPosetPattern p ↔ ω.ContainsPosetPattern p.dual := by
  simp only [containsPosetPattern_iff, PosetPattern.isEmbedding_def]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨compCastEmbedding p.size_dual e, fun a b hab ↦ ?_⟩
    rw [PosetPattern.lt_dual_iff] at hab
    have hlt := he (b.cast p.size_dual) (a.cast p.size_dual) hab
    simpa only [compCastEmbedding_apply, mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev] using hlt
  · rintro ⟨e, he⟩
    refine ⟨compCastEmbedding p.size_dual.symm e, fun a b hab ↦ ?_⟩
    have hlt := he (b.cast p.size_dual.symm) (a.cast p.size_dual.symm) (by
      rw [PosetPattern.lt_dual_iff]
      simpa only [Fin.cast_cast, Fin.cast_eq_self] using hab)
    simpa only [compCastEmbedding_apply, mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev] using hlt

/-- Value complementation `Fin.revPerm * ω` reflects POP avoidance via `p.dual`. -/
theorem avoidsPosetPattern_revPerm_mul_iff {n : ℕ} (ω : Perm (Fin n)) (p : PosetPattern) :
    (Fin.revPerm * ω).AvoidsPosetPattern p ↔ ω.AvoidsPosetPattern p.dual :=
  (avoidsPosetPattern_iff _ _).trans
    ((ω.containsPosetPattern_revPerm_mul_iff p).not.trans (avoidsPosetPattern_iff _ _).symm)

/-- Reverse-complementation `Fin.revPerm * ω * Fin.revPerm` reflects POP avoidance via
`p.complement.dual`. -/
theorem avoidsPosetPattern_revComplement_iff {n : ℕ} (ω : Perm (Fin n)) (p : PosetPattern) :
    (Fin.revPerm * ω * Fin.revPerm).AvoidsPosetPattern p ↔
      ω.AvoidsPosetPattern p.complement.dual := by
  rw [avoidsPosetPattern_mul_revPerm_iff, avoidsPosetPattern_revPerm_mul_iff,
    PosetPattern.dual_complement]

/-- Explicit position-order characterization of containment for a complete bipartite POP
`PosetPattern.completeBipartite k hk A`. -/
theorem containsPosetPattern_completeBipartite_iff {k n : ℕ} (hk : 0 < k) (A : Finset (Fin k))
    (ω : Perm (Fin n)) :
    ω.ContainsPosetPattern (PosetPattern.completeBipartite k hk A) ↔
      ∃ e : Fin k ↪o Fin n, ∀ a ∈ A, ∀ b : Fin k, b ∉ A → ω (e b) < ω (e a) := by
  simp only [containsPosetPattern_iff, PosetPattern.isEmbedding_def]
  let castIso : Fin (PosetPattern.completeBipartite k hk A).size ≃o Fin k :=
    Fin.castOrderIso (PosetPattern.size_completeBipartite k hk A)
  constructor
  · rintro ⟨e, he⟩
    refine ⟨castIso.symm.toOrderEmbedding.trans e, fun a ha b hb ↦ ?_⟩
    refine he (castIso.symm b) (castIso.symm a) ?_
    rw [PosetPattern.lt_completeBipartite_iff]
    simpa [castIso] using ⟨hb, ha⟩
  · rintro ⟨e, he⟩
    refine ⟨castIso.toOrderEmbedding.trans e, fun b a hba ↦ ?_⟩
    rw [PosetPattern.lt_completeBipartite_iff] at hba
    exact he (a.cast (PosetPattern.size_completeBipartite k hk A)) hba.2
      (b.cast (PosetPattern.size_completeBipartite k hk A)) hba.1

/-- Explicit avoidance characterization for a complete bipartite POP
`PosetPattern.completeBipartite k hk A`. -/
theorem avoidsPosetPattern_completeBipartite_iff {k n : ℕ} (hk : 0 < k) (A : Finset (Fin k))
    (ω : Perm (Fin n)) :
    ω.AvoidsPosetPattern (PosetPattern.completeBipartite k hk A) ↔
      ∀ e : Fin k ↪o Fin n, ∃ a ∈ A, ∃ b : Fin k, b ∉ A ∧ ω (e a) < ω (e b) := by
  rw [avoidsPosetPattern_iff, containsPosetPattern_completeBipartite_iff]
  constructor
  · intro h e
    by_contra hcon
    push Not at hcon
    refine h ⟨e, fun a ha b hb ↦ ?_⟩
    rcases lt_trichotomy (ω (e b)) (ω (e a)) with hlt | heq | hgt
    · exact hlt
    · have hab : a = b := e.injective (ω.injective heq.symm)
      exact absurd (hab ▸ ha) hb
    · exact absurd hgt (not_lt_of_ge (hcon a ha b hb))
  · rintro h ⟨e, he⟩
    rcases h e with ⟨a, ha, b, hb, hlt⟩
    exact lt_asymm hlt (he a ha b hb)

end AvoidanceTransport

end Equiv.Perm

namespace PosetPattern

section CountingAndWilf

/-- The finset of `n`-permutations avoiding a POP `p`. -/
noncomputable def avoidFinset (p : PosetPattern) (n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPosetPattern p

@[simp] theorem mem_avoidFinset {p : PosetPattern} {n : ℕ} {ω : Equiv.Perm (Fin n)} :
    ω ∈ p.avoidFinset n ↔ ω.AvoidsPosetPattern p := by
  classical
  simp [avoidFinset]

/-- The number `|S_n(p)|` of `n`-permutations avoiding `p`. -/
noncomputable def avoidCount (p : PosetPattern) (n : ℕ) : ℕ :=
  (p.avoidFinset n).card

theorem avoidCount_def (p : PosetPattern) (n : ℕ) : p.avoidCount n = (p.avoidFinset n).card := by
  rfl

/-- Bridges `p.avoidCount n` to any computable decidable characterization `P` of `p`-avoidance
on `Equiv.Perm (Fin n)`. -/
theorem avoidCount_eq_card_filter_of_iff (p : PosetPattern) (n : ℕ)
    {P : Equiv.Perm (Fin n) → Prop} [DecidablePred P]
    (h : ∀ ω : Equiv.Perm (Fin n), ω.AvoidsPosetPattern p ↔ P ω) :
    p.avoidCount n = (Finset.univ.filter P).card := by
  rw [avoidCount_def]
  congr 1
  ext ω
  simp only [mem_avoidFinset, Finset.mem_filter, Finset.mem_univ, true_and, h ω]

@[simp, grind =] theorem avoidCount_zero (p : PosetPattern) : p.avoidCount 0 = 1 := by
  rw [avoidCount_eq_card_filter_of_iff p 0 (P := fun _ ↦ True) fun ω ↦ by
    simpa only [iff_true] using ω.avoidsPosetPattern_of_lt p.size_pos]
  simp

/-- Whenever `n < p.size`, all `n!` permutations of `Fin n` avoid `p`. -/
theorem avoidCount_of_lt {p : PosetPattern} {n : ℕ} (hlt : n < p.size) :
    p.avoidCount n = n.factorial := by
  rw [avoidCount_eq_card_filter_of_iff p n (P := fun _ ↦ True) fun ω ↦ by
    simpa only [iff_true] using ω.avoidsPosetPattern_of_lt hlt]
  simp [Fintype.card_perm]

@[simp, grind =] theorem avoidCount_ofPatternPerm (σ : PatternPerm) (n : ℕ) :
    (ofPatternPerm σ).avoidCount n =
      (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPattern σ).card :=
  avoidCount_eq_card_filter_of_iff _ n fun ω ↦ ω.avoidsPosetPattern_ofPatternPerm_iff σ

/-- Two partially ordered patterns `p` and `q` are *Wilf-equivalent* when they have the same
number of avoiding permutations in `Equiv.Perm (Fin n)` for every `n : ℕ`. -/
def IsWilfEquivalent (p q : PosetPattern) : Prop :=
  ∀ n : ℕ, p.avoidCount n = q.avoidCount n

theorem isWilfEquivalent_def (p q : PosetPattern) :
    IsWilfEquivalent p q ↔ ∀ n : ℕ, p.avoidCount n = q.avoidCount n := Iff.rfl

@[refl] theorem IsWilfEquivalent.refl (p : PosetPattern) : IsWilfEquivalent p p := fun _ ↦ rfl

@[symm] theorem IsWilfEquivalent.symm {p q : PosetPattern} (h : IsWilfEquivalent p q) :
    IsWilfEquivalent q p := fun n ↦ (h n).symm

@[trans] theorem IsWilfEquivalent.trans {p q r : PosetPattern} (h1 : IsWilfEquivalent p q)
    (h2 : IsWilfEquivalent q r) : IsWilfEquivalent p r := fun n ↦ (h1 n).trans (h2 n)

/-- A family of levelwise bijections between `p`-avoiding and `q`-avoiding permutations
witnesses Wilf-equivalence of `p` and `q`. -/
theorem isWilfEquivalent_of_equiv {p q : PosetPattern}
    (e : ∀ n : ℕ,
      {ω : Equiv.Perm (Fin n) // ω.AvoidsPosetPattern p} ≃
        {ω : Equiv.Perm (Fin n) // ω.AvoidsPosetPattern q}) :
    IsWilfEquivalent p q := fun n ↦ by
  classical
  have hcard : ∀ r : PosetPattern,
      r.avoidCount n = Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPosetPattern r} :=
    fun r ↦ by
      rw [avoidCount_def, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨ω, hω⟩ ↦ ⟨ω, mem_avoidFinset.mp hω⟩
          invFun := fun ⟨ω, hω⟩ ↦ ⟨ω, mem_avoidFinset.mpr hω⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hcard p, hcard q]
  exact Fintype.card_congr (e n)

/-- Classical Wilf-equivalence coincides with POP Wilf-equivalence of `ofPatternPerm`. -/
theorem isWilfEquivalent_ofPatternPerm_iff (σ τ : PatternPerm) :
    IsWilfEquivalent (ofPatternPerm σ) (ofPatternPerm τ) ↔ PatternPerm.IsWilfEquivalent σ τ := by
  simp only [isWilfEquivalent_def, avoidCount_ofPatternPerm, PatternPerm.isWilfEquivalent_def]

/-- Label complementation preserves avoidance counts (`|S_n(p)| = |S_n(p.complement)|`). -/
@[simp, grind =] theorem avoidCount_complement (p : PosetPattern) (n : ℕ) :
    p.complement.avoidCount n = p.avoidCount n := by
  refine (isWilfEquivalent_of_equiv fun m ↦ ?_) n
  exact
    { toFun := fun ⟨ω, hω⟩ ↦ ⟨ω * Fin.revPerm,
        (Equiv.Perm.avoidsPosetPattern_mul_revPerm_iff ω p).mpr hω⟩
      invFun := fun ⟨ω, hω⟩ ↦ ⟨ω * Fin.revPerm,
        (Equiv.Perm.avoidsPosetPattern_mul_revPerm_iff ω p.complement).mpr
          (by simpa only [complement_complement] using hω)⟩
      left_inv := fun ⟨ω, _⟩ ↦ Subtype.ext (by ext i; simp)
      right_inv := fun ⟨ω, _⟩ ↦ Subtype.ext (by ext i; simp) }

/-- Order-duality preserves avoidance counts (`|S_n(p)| = |S_n(p.dual)|`). -/
@[simp, grind =] theorem avoidCount_dual (p : PosetPattern) (n : ℕ) :
    p.dual.avoidCount n = p.avoidCount n := by
  refine (isWilfEquivalent_of_equiv fun m ↦ ?_) n
  exact
    { toFun := fun ⟨ω, hω⟩ ↦ ⟨Fin.revPerm * ω,
        (Equiv.Perm.avoidsPosetPattern_revPerm_mul_iff ω p).mpr hω⟩
      invFun := fun ⟨ω, hω⟩ ↦ ⟨Fin.revPerm * ω,
        (Equiv.Perm.avoidsPosetPattern_revPerm_mul_iff ω p.dual).mpr
          (by simpa only [dual_dual] using hω)⟩
      left_inv := fun ⟨ω, _⟩ ↦ Subtype.ext (by ext i; simp)
      right_inv := fun ⟨ω, _⟩ ↦ Subtype.ext (by ext i; simp) }

/-- Any POP `p` is Wilf-equivalent to its label-complement `p.complement`. -/
theorem isWilfEquivalent_complement (p : PosetPattern) : IsWilfEquivalent p p.complement :=
  fun n ↦ (avoidCount_complement p n).symm

/-- Any POP `p` is Wilf-equivalent to its horizontal flip (order dual) `p.dual`. -/
theorem isWilfEquivalent_dual (p : PosetPattern) : IsWilfEquivalent p p.dual :=
  fun n ↦ (avoidCount_dual p n).symm

/-- Complementing the upper part `A ↦ [k] \ A` of a complete bipartite POP yields a
Wilf-equivalent POP. -/
theorem isWilfEquivalent_completeBipartite_sdiff (k : ℕ) (hk : 0 < k) (A : Finset (Fin k)) :
    IsWilfEquivalent (completeBipartite k hk A) (completeBipartite k hk (Finset.univ \ A)) := by
  rw [← completeBipartite_dual]
  exact isWilfEquivalent_dual _

end CountingAndWilf

section GeneratingFunctions

/-- The ordinary generating function `∑_{n ≥ 0} a_p(n) X^n` in `PowerSeries ℚ` for permutations
avoiding `p`. -/
noncomputable def avoidOgf (p : PosetPattern) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (p.avoidCount n : ℚ)

theorem avoidOgf_def (p : PosetPattern) :
    p.avoidOgf = PowerSeries.mk fun n ↦ (p.avoidCount n : ℚ) := by rfl

@[simp, grind =] theorem coeff_avoidOgf (p : PosetPattern) (n : ℕ) :
    PowerSeries.coeff n p.avoidOgf = (p.avoidCount n : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =] theorem constantCoeff_avoidOgf (p : PosetPattern) :
    PowerSeries.constantCoeff p.avoidOgf = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_avoidOgf, avoidCount_zero,
    Nat.cast_one]

/-- The exponential generating function `∑_{n ≥ 0} a_p(n) X^n / n!` in `PowerSeries ℚ` for
permutations avoiding `p`. -/
noncomputable def avoidEgf (p : PosetPattern) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (p.avoidCount n : ℚ) / (n.factorial : ℚ)

theorem avoidEgf_def (p : PosetPattern) :
    p.avoidEgf = PowerSeries.mk fun n ↦ (p.avoidCount n : ℚ) / (n.factorial : ℚ) := by rfl

@[simp, grind =] theorem coeff_avoidEgf (p : PosetPattern) (n : ℕ) :
    PowerSeries.coeff n p.avoidEgf = (p.avoidCount n : ℚ) / (n.factorial : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =] theorem constantCoeff_avoidEgf (p : PosetPattern) :
    PowerSeries.constantCoeff p.avoidEgf = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_avoidEgf, avoidCount_zero]
  simp

/-- Label-complementation preserves the avoidance ordinary generating function. -/
@[simp, grind =] theorem avoidOgf_complement (p : PosetPattern) :
    p.complement.avoidOgf = p.avoidOgf := by
  ext n; simp

/-- Order-duality preserves the avoidance ordinary generating function. -/
@[simp, grind =] theorem avoidOgf_dual (p : PosetPattern) :
    p.dual.avoidOgf = p.avoidOgf := by
  ext n; simp

/-- Label-complementation preserves the avoidance exponential generating function. -/
@[simp, grind =] theorem avoidEgf_complement (p : PosetPattern) :
    p.complement.avoidEgf = p.avoidEgf := by
  ext n; simp

/-- Order-duality preserves the avoidance exponential generating function. -/
@[simp, grind =] theorem avoidEgf_dual (p : PosetPattern) :
    p.dual.avoidEgf = p.avoidEgf := by
  ext n; simp

/-- Two POPs `p` and `q` are Wilf-equivalent if and only if their ordinary generating functions
`p.avoidOgf` and `q.avoidOgf` coincide in `PowerSeries ℚ`. -/
theorem isWilfEquivalent_iff_avoidOgf_eq (p q : PosetPattern) :
    p.IsWilfEquivalent q ↔ p.avoidOgf = q.avoidOgf := by
  rw [isWilfEquivalent_def, PowerSeries.ext_iff]
  refine forall_congr' fun n ↦ ?_
  rw [coeff_avoidOgf, coeff_avoidOgf, Nat.cast_inj]

/-- Two POPs `p` and `q` are Wilf-equivalent if and only if their exponential generating functions
`p.avoidEgf` and `q.avoidEgf` coincide in `PowerSeries ℚ`. -/
theorem isWilfEquivalent_iff_avoidEgf_eq (p q : PosetPattern) :
    p.IsWilfEquivalent q ↔ p.avoidEgf = q.avoidEgf := by
  rw [isWilfEquivalent_def, PowerSeries.ext_iff]
  refine forall_congr' fun n ↦ ?_
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [coeff_avoidEgf, coeff_avoidEgf, div_left_inj₀ hfac, Nat.cast_inj]

end GeneratingFunctions

section Witnesses

/-- Positive witness: `completeBipartite 3 (by decide) {0}` (`2, 3 < 1`) is bipartite, occurs in
`41253`, and fails to occur in the increasing permutation `1234`. -/
theorem witness_completeBipartite_bipartite_and_avoidance :
    let p := completeBipartite 3 (by decide) {0}
    let ω41253 : Equiv.Perm (Fin 5) := (PatternPerm.ofList [4, 1, 2, 5, 3]
      (by decide) (by decide) (by decide)).perm
    p.IsBipartite ∧ ω41253.ContainsPosetPattern p ∧
      (1 : Equiv.Perm (Fin 4)).AvoidsPosetPattern p := by
  refine ⟨isBipartite_completeBipartite 3 (by decide) {0}, ?_, ?_⟩
  · let ω : Equiv.Perm (Fin 5) := (PatternPerm.ofList [4, 1, 2, 5, 3]
      (by decide) (by decide) (by decide)).perm
    have hω : ω.ContainsPosetPattern (completeBipartite 3 (by decide) {0}) := by
      rw [Equiv.Perm.containsPosetPattern_completeBipartite_iff]
      refine ⟨OrderEmbedding.ofStrictMono (Fin.castLE (by decide)) fun _ _ h ↦ h,
        fun a ha b hb ↦ ?_⟩
      rcases Finset.mem_singleton.mp ha with rfl
      fin_cases b
      · exact absurd (Finset.mem_singleton_self 0) hb
      · decide
      · decide
    exact hω
  · rw [Equiv.Perm.avoidsPosetPattern_completeBipartite_iff]
    intro e
    refine ⟨0, Finset.mem_singleton_self 0, 1, by decide, ?_⟩
    exact e.strictMono (by decide : (0 : Fin 3) < 1)

/-- Negative witness: `ofPatternPerm PatternPerm.perm123` is a $3$-element chain, hence not
bipartite. -/
theorem witness_not_isBipartite_perm123 :
    ¬ (ofPatternPerm PatternPerm.perm123).IsBipartite := by
  rw [isBipartite_iff_not_exists_chain_three]
  push Not
  refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩, ?_, ?_⟩ <;>
    rw [lt_ofPatternPerm_iff] <;> decide

end Witnesses

end PosetPattern
