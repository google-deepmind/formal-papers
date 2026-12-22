module

public import PaperLib.Order.Filter.Tukey.Basic

import Mathlib.Data.Set.Finite.Lattice

/-!
# Countable Directedness and Canonical Cofinal Types

This module develops countable directedness (`PaperLib.Order.IsCountablyDirected`) on types
equipped with an order relation, its structural closure and downward invariance along Tukey
quotients, the characterization of countable directedness among nonempty upward-directed preorders
via absence of a Tukey quotient onto $\mathbb{N}$, the cofinal universality of $\mathbb{N}$ among
countable nonempty upward-directed preorders, and the Tukey structure of the countable-subset poset
`PaperLib.Order.CountableSubsetPoset` ($[X]^{\le \omega}$) and the finite-subset poset
`Finset ℕ` ($[\mathbb{N}]^{<\omega}$).

## Main declarations

- `PaperLib.Order.IsCountablyDirected`: mixin class asserting that every countable subset is bounded
  above.
- `PaperLib.Order.IsTukeyQuotient.isCountablyDirected`,
  `PaperLib.Order.TukeyGe.isCountablyDirected`,
  `PaperLib.Order.TukeyEquiv.isCountablyDirected_iff`: downward Tukey invariance and equivalence
  invariance of countable directedness.
- `PaperLib.Order.isCountablyDirected_iff_not_tukeyGe_nat`,
  `PaperLib.Order.tukeyGe_nat_iff_not_isCountablyDirected`: characterization of countable
  directedness on nonempty upward-directed preorders via $\neg (P \ge_T \mathbb{N})$.
- `PaperLib.Order.tukeyGe_nat_of_countable_isDirectedOrder`,
  `PaperLib.Order.tukeyEquiv_nat_of_countable_noTopOrder`: Tukey dominance by $\mathbb{N}$ and
  Tukey equivalence with $\mathbb{N}$ for countable nonempty upward-directed preorders.
- `PaperLib.Order.CountableSubsetPoset`: the poset $[X]^{\le \omega}$ of countable subsets of $X$
  ordered by inclusion, equipped with `SetLike`, constructor
  `PaperLib.Order.CountableSubsetPoset.ofCountable`, `PartialOrder`, `SemilatticeSup`, `OrderBot`,
  `Inhabited`, explicit countable-union least upper bounds
  (`PaperLib.Order.CountableSubsetPoset.biUnion`,
  `PaperLib.Order.CountableSubsetPoset.isLUB_biUnion`,
  `PaperLib.Order.CountableSubsetPoset.exists_isLUB_of_countable`),
  `PaperLib.Order.IsCountablyDirected`, and pushforward functoriality
  (`PaperLib.Order.CountableSubsetPoset.map`, `PaperLib.Order.CountableSubsetPoset.monotone_map`,
  `PaperLib.Order.CountableSubsetPoset.isTukeyQuotient_map`,
  `PaperLib.Order.CountableSubsetPoset.tukeyGe_of_surjective`,
  `PaperLib.Order.CountableSubsetPoset.tukeyEquiv_of_equiv`).
- `PaperLib.Order.relTukeyEquiv_range_singleton_finset_nat`,
  `PaperLib.Order.tukeyEquiv_finset_nat_nat`,
  `PaperLib.Order.relTukeyEquiv_range_singleton_finset_nat_nat`: relative, absolute, and chained
  two-link Tukey equivalences for `Finset ℕ` and $\mathbb{N}$.

## Source correspondence

- `PaperLib.Order.IsCountablyDirected`,
  `PaperLib.Order.isCountablyDirected_iff`, `PaperLib.Order.isCountablyDirected_iff_bddAbove`,
  `PaperLib.Order.IsCountablyDirected.bddAbove`, `PaperLib.Order.CountableSubsetPoset`,
  `PaperLib.Order.CountableSubsetPoset.ofCountable`.
- `PaperLib.Order.IsCountablyDirected.nonempty`,
  `PaperLib.Order.IsCountablyDirected.instIsDirectedOrder`,
  `PaperLib.Order.instIsCountablyDirectedOfOrderTop`,
  `PaperLib.Order.instIsCountablyDirectedProd`,
  `PaperLib.Order.IsTukeyQuotient.isCountablyDirected`,
  `PaperLib.Order.TukeyGe.isCountablyDirected`,
  `PaperLib.Order.TukeyEquiv.isCountablyDirected_iff`.
-
  `PaperLib.Order.not_isCountablyDirected_nat`,
  `PaperLib.Order.exists_not_isCountablyDirected_nontrivial`,
  `PaperLib.Order.isCountablyDirected_iff_not_tukeyGe_nat`,
  `PaperLib.Order.tukeyGe_nat_iff_not_isCountablyDirected`,
  `PaperLib.Order.tukeyGe_nat_of_countable_isDirectedOrder`,
  `PaperLib.Order.tukeyEquiv_nat_of_countable_noTopOrder` (with finite-subset upper bounds
  supplied by Mathlib's `Set.Finite.bddAbove`).
-
  `PaperLib.Order.instSetLikeCountableSubsetPoset`,
  `PaperLib.Order.CountableSubsetPoset.ofCountable`,
  `PaperLib.Order.instPartialOrderCountableSubsetPoset`,
  `PaperLib.Order.CountableSubsetPoset.ext`,
  `PaperLib.Order.instSemilatticeSupCountableSubsetPoset`,
  `PaperLib.Order.instOrderBotCountableSubsetPoset`,
  `PaperLib.Order.instInhabitedCountableSubsetPoset`,
  `PaperLib.Order.CountableSubsetPoset.biUnion`,
  `PaperLib.Order.CountableSubsetPoset.isLUB_biUnion`,
  `PaperLib.Order.CountableSubsetPoset.exists_isLUB_of_countable`,
  `PaperLib.Order.instIsCountablyDirectedCountableSubsetPoset`,
  `PaperLib.Order.isCountablyDirected_countableSubsetPoset`,
  `PaperLib.Order.exists_isCountablyDirected_nontrivial`,
  `PaperLib.Order.not_tukeyGe_countableSubsetPoset_nat`,
  `PaperLib.Order.CountableSubsetPoset.map`,
  `PaperLib.Order.CountableSubsetPoset.monotone_map`,
  `PaperLib.Order.CountableSubsetPoset.isTukeyQuotient_map`,
  `PaperLib.Order.CountableSubsetPoset.tukeyGe_of_surjective`,
  `PaperLib.Order.CountableSubsetPoset.tukeyEquiv_of_equiv`,
  `PaperLib.Order.relTukeyEquiv_range_singleton_finset_nat`,
  `PaperLib.Order.tukeyEquiv_finset_nat_nat`,
  `PaperLib.Order.relTukeyEquiv_range_singleton_finset_nat_nat`.
-/

public section

namespace PaperLib.Order

section IsCountablyDirected

/-- A type $P$ equipped with $\le$ is *countably directed* if every countable subset $A \subseteq P$
is bounded above in $P$. -/
class IsCountablyDirected (P : Type*) [LE P] : Prop where
  /-- Every countable subset of `P` admits an upper bound in `P`. -/
  bddAbove_of_countable : ∀ ⦃A : Set P⦄, A.Countable → BddAbove A

/-- Explicit upper-bound characterization of `IsCountablyDirected P`. -/
@[grind =]
theorem isCountablyDirected_iff {P : Type*} [LE P] :
    IsCountablyDirected P ↔ ∀ A : Set P, A.Countable → ∃ u : P, ∀ a ∈ A, a ≤ u :=
  ⟨fun h A hA ↦ by
    rcases h.bddAbove_of_countable hA with ⟨u, hu⟩
    exact ⟨u, fun a ha ↦ hu ha⟩,
   fun h ↦ ⟨fun A hA ↦ by
    rcases h A hA with ⟨u, hu⟩
    exact ⟨u, fun a ha ↦ hu a ha⟩⟩⟩

/-- `IsCountablyDirected P` holds if and only if every countable subset of $P$ is bounded above in
$P$. -/
theorem isCountablyDirected_iff_bddAbove {P : Type*} [LE P] :
    IsCountablyDirected P ↔ ∀ A : Set P, A.Countable → BddAbove A :=
  ⟨fun h _ hA ↦ h.bddAbove_of_countable hA, fun h ↦ ⟨fun _ hA ↦ h _ hA⟩⟩

/-- Every countable subset of a countably directed type is bounded above. -/
theorem IsCountablyDirected.bddAbove {P : Type*} [LE P] [IsCountablyDirected P]
    {A : Set P} (hA : A.Countable) : BddAbove A :=
  IsCountablyDirected.bddAbove_of_countable hA

/-- Every countably directed type is nonempty, witnessed by an upper bound of the empty set. -/
theorem IsCountablyDirected.nonempty (P : Type*) [LE P] [IsCountablyDirected P] : Nonempty P := by
  rcases IsCountablyDirected.bddAbove (P := P) Set.countable_empty with ⟨u, _⟩
  exact ⟨u⟩

namespace IsCountablyDirected

/-- Every countably directed type is upward directed, witnessed by bounding each pair $\{a, b\}$. -/
scoped instance (priority := 100) instIsDirectedOrder (P : Type*) [LE P]
    [IsCountablyDirected P] : IsDirectedOrder P where
  directed a b := by
    have hcount : ({a, b} : Set P).Countable :=
      Set.countable_insert.mpr (Set.countable_singleton b)
    rcases IsCountablyDirected.bddAbove hcount with ⟨u, hu⟩
    exact ⟨u, hu (Set.mem_insert a {b}), hu (Set.mem_insert_of_mem a (Set.mem_singleton b))⟩

end IsCountablyDirected

/-- Every type equipped with $\le$ and a greatest element (`OrderTop P`) is countably directed. -/
instance (priority := 100) instIsCountablyDirectedOfOrderTop (P : Type*) [LE P] [OrderTop P] :
    IsCountablyDirected P where
  bddAbove_of_countable _ _ := ⟨⊤, fun _ _ ↦ le_top⟩

/-- The binary product $P \times Q$ of two countably directed types equipped with the
coordinatewise relation is countably directed. -/
instance instIsCountablyDirectedProd (P Q : Type*) [LE P] [LE Q]
    [IsCountablyDirected P] [IsCountablyDirected Q] : IsCountablyDirected (P × Q) where
  bddAbove_of_countable A hA := by
    rcases IsCountablyDirected.bddAbove (hA.image Prod.fst) with ⟨u, hu⟩
    rcases IsCountablyDirected.bddAbove (hA.image Prod.snd) with ⟨v, hv⟩
    exact ⟨(u, v), fun x hx ↦ ⟨hu (Set.mem_image_of_mem Prod.fst hx),
      hv (Set.mem_image_of_mem Prod.snd hx)⟩⟩

/-- Downward invariance of countable directedness along a Tukey quotient $\varphi : P \to Q$. -/
theorem IsTukeyQuotient.isCountablyDirected {P Q : Type*} [Preorder P] [Preorder Q]
    [IsCountablyDirected P] {φ : P → Q} (hφ : IsTukeyQuotient φ) : IsCountablyDirected Q where
  bddAbove_of_countable B hB := by
    rw [isTukeyQuotient_iff_forall_exists_le] at hφ
    choose f hf using fun b : B ↦ hφ b.val
    have : Countable B := hB.to_subtype
    rcases IsCountablyDirected.bddAbove (Set.countable_range f) with ⟨u, hu⟩
    exact ⟨φ u, fun b hb ↦ hf ⟨b, hb⟩ u (hu (Set.mem_range_self (f := f) ⟨b, hb⟩))⟩

/-- Downward Tukey invariance of countable directedness: if $P \ge_T Q$ and $P$ is countably
directed, then $Q$ is countably directed. -/
theorem TukeyGe.isCountablyDirected {P Q : Type*} [Preorder P] [Preorder Q]
    (hPQ : TukeyGe P Q) (hP : IsCountablyDirected P) : IsCountablyDirected Q := by
  rcases tukeyGe_iff_exists_isTukeyQuotient.mp hPQ with ⟨φ, hφ⟩
  exact @IsTukeyQuotient.isCountablyDirected P Q _ _ hP φ hφ

/-- Countable directedness is invariant under absolute Tukey equivalence $P \equiv_T Q$. -/
theorem TukeyEquiv.isCountablyDirected_iff {P Q : Type*} [Preorder P] [Preorder Q]
    (hPQ : TukeyEquiv P Q) : IsCountablyDirected P ↔ IsCountablyDirected Q := by
  rcases tukeyEquiv_iff_tukeyGe.mp hPQ with ⟨h₁, h₂⟩
  exact ⟨h₁.isCountablyDirected, h₂.isCountablyDirected⟩

end IsCountablyDirected

section TukeyNatCharacterization

/-- The natural numbers $(\mathbb{N}, \le)$ are not countably directed. -/
theorem not_isCountablyDirected_nat : ¬ IsCountablyDirected ℕ := by
  intro h
  rcases IsCountablyDirected.bddAbove (A := (Set.univ : Set ℕ)) Set.countable_univ with ⟨u, hu⟩
  have hle := hu (Set.mem_univ (u + 1))
  omega

/-- Non-tautology witness: `IsCountablyDirected` fails on the nontrivial preorder $\mathbb{N}$. -/
theorem exists_not_isCountablyDirected_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P), ¬ IsCountablyDirected P :=
  ⟨ℕ, inferInstance, inferInstance, not_isCountablyDirected_nat⟩

/-- A nonempty upward-directed preorder $P$ is countably directed if and only if
$P \not\ge_T \mathbb{N}$. -/
theorem isCountablyDirected_iff_not_tukeyGe_nat {P : Type*} [Preorder P] [Nonempty P]
    [IsDirectedOrder P] : IsCountablyDirected P ↔ ¬ TukeyGe P ℕ := by
  refine ⟨fun hP hPQ ↦ not_isCountablyDirected_nat (hPQ.isCountablyDirected hP), fun hnot ↦ ?_⟩
  by_contra hnot_cd
  apply hnot
  rw [isCountablyDirected_iff_bddAbove] at hnot_cd
  push Not at hnot_cd
  rcases hnot_cd with ⟨A, hA_count, hunb⟩
  have hA_ne : A.Nonempty := by
    by_contra hA_emp
    rw [Set.not_nonempty_iff_eq_empty] at hA_emp
    exact hunb (hA_emp ▸ bddAbove_empty)
  rcases hA_count.exists_eq_range hA_ne with ⟨f, rfl⟩
  have hunb_range : ∀ u : P, ∃ m : ℕ, ¬ f m ≤ u := fun u ↦ by
    by_contra! hle
    exact hunb ⟨u, by rintro _ ⟨m, rfl⟩; exact hle m⟩
  choose φ hφ using hunb_range
  have hb_exists : ∀ n : ℕ, ∃ b : P, ∀ k ≤ n, f k ≤ b := fun n ↦ by
    rcases ((Set.finite_le_nat n).image f).bddAbove with ⟨b, hb⟩
    exact ⟨b, fun k hk ↦ hb (Set.mem_image_of_mem f hk)⟩
  choose b hb using hb_exists
  rw [tukeyGe_iff_exists_forall_exists_le]
  refine ⟨φ, fun n ↦ ⟨b n, fun p hp ↦ ?_⟩⟩
  by_contra! hlt
  exact hφ p ((hb n (φ p) (Nat.le_of_lt hlt)).trans hp)

/-- For a nonempty upward-directed preorder $P$, $P \ge_T \mathbb{N}$ holds if and only if $P$ is
not countably directed. -/
theorem tukeyGe_nat_iff_not_isCountablyDirected {P : Type*} [Preorder P] [Nonempty P]
    [IsDirectedOrder P] : TukeyGe P ℕ ↔ ¬ IsCountablyDirected P := by
  rw [isCountablyDirected_iff_not_tukeyGe_nat, Classical.not_not]

/-- Every countable nonempty upward-directed preorder $P$ is Tukey reducible to $\mathbb{N}$
($\mathbb{N} \ge_T P$). -/
theorem tukeyGe_nat_of_countable_isDirectedOrder (P : Type*) [Preorder P] [Countable P]
    [Nonempty P] [IsDirectedOrder P] : TukeyGe ℕ P := by
  rcases exists_surjective_nat P with ⟨f, hf⟩
  have hφ : ∀ n : ℕ, ∃ b : P, ∀ k ≤ n, f k ≤ b := fun n ↦ by
    rcases ((Set.finite_le_nat n).image f).bddAbove with ⟨b, hb⟩
    exact ⟨b, fun k hk ↦ hb (Set.mem_image_of_mem f hk)⟩
  choose φ hφ using hφ
  rw [tukeyGe_iff_exists_forall_exists_le]
  refine ⟨φ, fun p ↦ ?_⟩
  rcases hf p with ⟨n₀, rfl⟩
  exact ⟨n₀, fun n hn ↦ hφ n n₀ hn⟩

/-- Every countable nonempty upward-directed preorder $P$ with no greatest element (`NoTopOrder P`)
is Tukey equivalent to $\mathbb{N}$ ($P \equiv_T \mathbb{N}$). -/
theorem tukeyEquiv_nat_of_countable_noTopOrder (P : Type*) [Preorder P] [Countable P]
    [Nonempty P] [IsDirectedOrder P] [NoTopOrder P] : TukeyEquiv P ℕ := by
  refine tukeyEquiv_iff_tukeyGe.mpr ⟨?_, tukeyGe_nat_of_countable_isDirectedOrder P⟩
  rw [tukeyGe_nat_iff_not_isCountablyDirected]
  intro hcd
  rcases IsCountablyDirected.bddAbove (A := (Set.univ : Set P)) Set.countable_univ with ⟨u, hu⟩
  rcases exists_not_le u with ⟨p, hp⟩
  exact hp (hu (Set.mem_univ p))

end TukeyNatCharacterization

section CountableSubsetAndFinsetNat

/-- The poset $[X]^{\le \omega}$ of countable subsets of a type $X$ ordered by inclusion. -/
@[expose] def CountableSubsetPoset (X : Type*) : Type _ :=
  {C : Set X // C.Countable}

/-- Definitional unfolding of `CountableSubsetPoset`. -/
lemma countableSubsetPoset_def (X : Type*) :
    CountableSubsetPoset X = {C : Set X // C.Countable} :=
  rfl

/-- `SetLike` instance identifying each element of `CountableSubsetPoset X` with its underlying
countable subset of $X$. -/
instance instSetLikeCountableSubsetPoset (X : Type*) : SetLike (CountableSubsetPoset X) X :=
  SetLike.instSubtypeSet

/-- Construct an element of `CountableSubsetPoset X` from a subset $s \subseteq X$ and a proof that
$s$ is countable. -/
@[expose] def CountableSubsetPoset.ofCountable {X : Type*} (s : Set X) (hs : s.Countable) :
    CountableSubsetPoset X :=
  ⟨s, hs⟩

/-- Definitional unfolding of `CountableSubsetPoset.ofCountable`. -/
lemma CountableSubsetPoset.ofCountable_def {X : Type*} (s : Set X) (hs : s.Countable) :
    CountableSubsetPoset.ofCountable s hs = ⟨s, hs⟩ :=
  rfl

/-- Coercing `CountableSubsetPoset.ofCountable s hs` to `Set X` recovers `s`. -/
@[simp, norm_cast]
theorem CountableSubsetPoset.coe_ofCountable {X : Type*} (s : Set X) (hs : s.Countable) :
    ((CountableSubsetPoset.ofCountable s hs : CountableSubsetPoset X) : Set X) = s :=
  rfl

/-- Membership in `CountableSubsetPoset.ofCountable s hs` agrees with membership in `s`. -/
@[simp]
theorem CountableSubsetPoset.mem_ofCountable {X : Type*} {s : Set X} {hs : s.Countable} {x : X} :
    x ∈ CountableSubsetPoset.ofCountable s hs ↔ x ∈ s :=
  Iff.rfl

/-- Partial order on `CountableSubsetPoset X` induced by subset inclusion. -/
instance instPartialOrderCountableSubsetPoset (X : Type*) :
    PartialOrder (CountableSubsetPoset X) :=
  .ofSetLike (CountableSubsetPoset X)

/-- Two elements of `CountableSubsetPoset X` are equal if their underlying subsets of $X$ are
equal. -/
@[ext]
theorem CountableSubsetPoset.ext {X : Type*} {C₁ C₂ : CountableSubsetPoset X}
    (h : (C₁ : Set X) = (C₂ : Set X)) : C₁ = C₂ :=
  SetLike.ext' h

/-- The underlying set of any element of `CountableSubsetPoset X` is countable. -/
@[simp]
theorem CountableSubsetPoset.countable_coe {X : Type*} (C : CountableSubsetPoset X) :
    (C : Set X).Countable :=
  C.property

/-- Join-semilattice structure on `CountableSubsetPoset X` given by binary union. -/
instance instSemilatticeSupCountableSubsetPoset (X : Type*) :
    SemilatticeSup (CountableSubsetPoset X) where
  sup C₁ C₂ := ⟨(C₁ : Set X) ∪ (C₂ : Set X), C₁.property.union C₂.property⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset

/-- The underlying set of a binary join in `CountableSubsetPoset X` is the binary union. -/
@[simp, norm_cast]
theorem CountableSubsetPoset.coe_sup {X : Type*} (C₁ C₂ : CountableSubsetPoset X) :
    ((C₁ ⊔ C₂ : CountableSubsetPoset X) : Set X) = (C₁ : Set X) ∪ (C₂ : Set X) :=
  rfl

/-- Membership in a binary join `C₁ ⊔ C₂` in `CountableSubsetPoset X`. -/
@[simp]
theorem CountableSubsetPoset.mem_sup {X : Type*} {C₁ C₂ : CountableSubsetPoset X} {x : X} :
    x ∈ C₁ ⊔ C₂ ↔ x ∈ C₁ ∨ x ∈ C₂ :=
  Iff.rfl

/-- Bottom element $\emptyset$ of `CountableSubsetPoset X`. -/
instance instOrderBotCountableSubsetPoset (X : Type*) : OrderBot (CountableSubsetPoset X) where
  bot := ⟨∅, Set.countable_empty⟩
  bot_le _ _ hx := False.elim hx

/-- The underlying set of the bottom element of `CountableSubsetPoset X` is empty. -/
@[simp, norm_cast]
theorem CountableSubsetPoset.coe_bot (X : Type*) :
    ((⊥ : CountableSubsetPoset X) : Set X) = ∅ :=
  rfl

/-- No element belongs to the bottom element of `CountableSubsetPoset X`. -/
@[simp]
theorem CountableSubsetPoset.notMem_bot {X : Type*} {x : X} :
    x ∉ (⊥ : CountableSubsetPoset X) :=
  id

/-- `CountableSubsetPoset X` is inhabited by its bottom element $\emptyset$. -/
instance instInhabitedCountableSubsetPoset (X : Type*) : Inhabited (CountableSubsetPoset X) :=
  ⟨⊥⟩

/-- The default element of `CountableSubsetPoset X` is the bottom element `⊥`. -/
@[simp]
theorem CountableSubsetPoset.default_eq_bot (X : Type*) :
    (default : CountableSubsetPoset X) = ⊥ :=
  rfl

/-- The union $\bigcup_{C \in A} C$ of a countable family $A$ of countable subsets of $X$, as an
element of `CountableSubsetPoset X`. -/
@[expose] def CountableSubsetPoset.biUnion {X : Type*} (A : Set (CountableSubsetPoset X))
    (hA : A.Countable) : CountableSubsetPoset X :=
  ⟨⋃ C ∈ A, (C : Set X), hA.biUnion fun C _ ↦ C.property⟩

/-- Definitional unfolding of `CountableSubsetPoset.biUnion`. -/
lemma CountableSubsetPoset.biUnion_def {X : Type*} (A : Set (CountableSubsetPoset X))
    (hA : A.Countable) :
    CountableSubsetPoset.biUnion A hA = ⟨⋃ C ∈ A, (C : Set X), hA.biUnion fun C _ ↦ C.property⟩ :=
  rfl

/-- The underlying set of `CountableSubsetPoset.biUnion A hA` is the union of the sets in `A`. -/
@[simp, norm_cast]
theorem CountableSubsetPoset.coe_biUnion {X : Type*} (A : Set (CountableSubsetPoset X))
    (hA : A.Countable) :
    ((CountableSubsetPoset.biUnion A hA : CountableSubsetPoset X) : Set X) =
      ⋃ C ∈ A, (C : Set X) :=
  rfl

/-- Membership in `CountableSubsetPoset.biUnion A hA`. -/
@[simp]
theorem CountableSubsetPoset.mem_biUnion {X : Type*} {A : Set (CountableSubsetPoset X)}
    {hA : A.Countable} {x : X} :
    x ∈ CountableSubsetPoset.biUnion A hA ↔ ∃ C ∈ A, x ∈ C :=
  ⟨fun hx ↦ let ⟨C, hCA, hxC⟩ := Set.mem_iUnion₂.mp hx; ⟨C, hCA, hxC⟩,
   fun ⟨_, hCA, hxC⟩ ↦ Set.mem_biUnion hCA hxC⟩

/-- For any countable subset $A$ of `CountableSubsetPoset X`, `CountableSubsetPoset.biUnion A hA` is
the least upper bound of $A$ in `CountableSubsetPoset X`. -/
theorem CountableSubsetPoset.isLUB_biUnion {X : Type*} {A : Set (CountableSubsetPoset X)}
    (hA : A.Countable) :
    IsLUB A (CountableSubsetPoset.biUnion A hA) := by
  refine ⟨fun C hCA x hx ↦ Set.mem_biUnion hCA hx, fun W hW x hx ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp hx with ⟨C, hCA, hxC⟩
  exact hW hCA hxC

/-- Every countable subset $A$ of `CountableSubsetPoset X` admits a least upper bound, given by the
union $\bigcup_{C \in A} C$. -/
theorem CountableSubsetPoset.exists_isLUB_of_countable {X : Type*}
    {A : Set (CountableSubsetPoset X)} (hA : A.Countable) :
    ∃ U : CountableSubsetPoset X, IsLUB A U :=
  ⟨CountableSubsetPoset.biUnion A hA, CountableSubsetPoset.isLUB_biUnion hA⟩

/-- For any type $X$, `CountableSubsetPoset X` is countably directed. -/
instance instIsCountablyDirectedCountableSubsetPoset (X : Type*) :
    IsCountablyDirected (CountableSubsetPoset X) where
  bddAbove_of_countable _ hA :=
    let ⟨U, hU⟩ := CountableSubsetPoset.exists_isLUB_of_countable hA
    ⟨U, hU.1⟩

/-- For any type $X$, `CountableSubsetPoset X` is countably directed. -/
theorem isCountablyDirected_countableSubsetPoset (X : Type*) :
    IsCountablyDirected (CountableSubsetPoset X) :=
  inferInstance

/-- Non-vacuity witness: `IsCountablyDirected` holds on the nontrivial poset
`CountableSubsetPoset ℕ`. -/
theorem exists_isCountablyDirected_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P), IsCountablyDirected P :=
  ⟨CountableSubsetPoset ℕ, inferInstance,
    ⟨⊥, CountableSubsetPoset.ofCountable Set.univ Set.countable_univ,
      fun h ↦ Set.empty_ne_univ (congrArg SetLike.coe h)⟩,
    inferInstance⟩

/-- For any type $X$, `CountableSubsetPoset X` does not Tukey dominate $\mathbb{N}$. -/
theorem not_tukeyGe_countableSubsetPoset_nat (X : Type*) :
    ¬ TukeyGe (CountableSubsetPoset X) ℕ :=
  isCountablyDirected_iff_not_tukeyGe_nat.mp (isCountablyDirected_countableSubsetPoset X)

/-- Pushforward (direct image) map $C \mapsto f(C)$ from `CountableSubsetPoset X` to
`CountableSubsetPoset Y` induced by any function $f : X \to Y$. -/
@[expose] def CountableSubsetPoset.map {X Y : Type*} (f : X → Y) (C : CountableSubsetPoset X) :
    CountableSubsetPoset Y :=
  ⟨f '' (C : Set X), C.property.image f⟩

/-- Definitional unfolding of `CountableSubsetPoset.map`. -/
lemma CountableSubsetPoset.map_def {X Y : Type*} (f : X → Y) (C : CountableSubsetPoset X) :
    CountableSubsetPoset.map f C = ⟨f '' (C : Set X), C.property.image f⟩ :=
  rfl

/-- The underlying set of `CountableSubsetPoset.map f C` is the image `f '' C`. -/
@[simp, norm_cast]
theorem CountableSubsetPoset.coe_map {X Y : Type*} (f : X → Y) (C : CountableSubsetPoset X) :
    ((CountableSubsetPoset.map f C : CountableSubsetPoset Y) : Set Y) = f '' (C : Set X) :=
  rfl

/-- Membership in the pushforward `CountableSubsetPoset.map f C`. -/
@[simp]
theorem CountableSubsetPoset.mem_map {X Y : Type*} {f : X → Y} {C : CountableSubsetPoset X}
    {y : Y} :
    y ∈ CountableSubsetPoset.map f C ↔ ∃ x ∈ C, f x = y :=
  Set.mem_image f C y

/-- For any function $f : X \to Y$, the pushforward map `CountableSubsetPoset.map f` is monotone
with respect to inclusion. -/
theorem CountableSubsetPoset.monotone_map {X Y : Type*} (f : X → Y) :
    Monotone (CountableSubsetPoset.map f) :=
  fun _ _ hC ↦ Set.image_mono hC

/-- For any surjective map $f : X \to Y$, the pushforward map `CountableSubsetPoset.map f` is a
Tukey quotient from `CountableSubsetPoset X` to `CountableSubsetPoset Y`. -/
theorem CountableSubsetPoset.isTukeyQuotient_map {X Y : Type*} {f : X → Y}
    (hf : Function.Surjective f) :
    IsTukeyQuotient (CountableSubsetPoset.map f) := by
  choose s hs using hf
  rw [isTukeyQuotient_iff_forall_exists_le]
  refine fun D ↦ ⟨CountableSubsetPoset.map s D, fun C hC y hy ↦ ?_⟩
  exact ⟨s y, hC (Set.mem_image_of_mem s hy), hs y⟩

/-- Any surjective map $f : X \to Y$ induces Tukey dominance from `CountableSubsetPoset X` to
`CountableSubsetPoset Y` via `CountableSubsetPoset.map f`. -/
theorem CountableSubsetPoset.tukeyGe_of_surjective {X Y : Type*} {f : X → Y}
    (hf : Function.Surjective f) :
    TukeyGe (CountableSubsetPoset X) (CountableSubsetPoset Y) :=
  tukeyGe_iff_exists_isTukeyQuotient.mpr
    ⟨CountableSubsetPoset.map f, CountableSubsetPoset.isTukeyQuotient_map hf⟩

/-- Any equivalence $e : X \simeq Y$ induces Tukey equivalence between `CountableSubsetPoset X` and
`CountableSubsetPoset Y`. -/
theorem CountableSubsetPoset.tukeyEquiv_of_equiv {X Y : Type*} (e : X ≃ Y) :
    TukeyEquiv (CountableSubsetPoset X) (CountableSubsetPoset Y) :=
  tukeyEquiv_iff_tukeyGe.mpr
    ⟨CountableSubsetPoset.tukeyGe_of_surjective e.surjective,
     CountableSubsetPoset.tukeyGe_of_surjective e.symm.surjective⟩

/-- On the finite-subset poset $\mathrm{Finset}\ \mathbb{N}$ ordered by inclusion, the relative pair
of singletons is Tukey equivalent to the whole poset. -/
theorem relTukeyEquiv_range_singleton_finset_nat :
    RelTukeyEquiv (Set.range (fun n : ℕ ↦ ({n} : Finset ℕ)))
      (Set.univ : Set (Finset ℕ)) := by
  rw [relTukeyEquiv_iff]
  refine ⟨?_, (RelTukeyGe.refl (Set.univ : Set (Finset ℕ))).mono_right (Set.subset_univ _)⟩
  rw [relTukeyGe_iff_exists_forall_exists_le]
  refine ⟨fun s ↦ Finset.range (s.sup id + 1), fun F _ ↦
    ⟨{F.sup id}, Set.mem_range_self (F.sup id), fun s hs m hm ↦ ?_⟩⟩
  have h1 : m ≤ F.sup id := Finset.le_sup (f := id) hm
  have h2 : F.sup id ≤ s.sup id := Finset.le_sup (f := id) (Finset.singleton_subset_iff.mp hs)
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h1.trans h2))

/-- The finite-subset poset $\mathrm{Finset}\ \mathbb{N}$ ordered by inclusion is Tukey equivalent
to $\mathbb{N}$. -/
theorem tukeyEquiv_finset_nat_nat : TukeyEquiv (Finset ℕ) ℕ := by
  rw [tukeyEquiv_iff_tukeyGe, tukeyGe_iff_exists_forall_exists_le,
    tukeyGe_iff_exists_forall_exists_le]
  refine ⟨⟨fun s ↦ s.sup id, fun n ↦ ⟨{n}, fun s hs ↦
      Finset.le_sup (f := id) (Finset.singleton_subset_iff.mp hs)⟩⟩,
    ⟨fun n ↦ Finset.range (n + 1), fun F ↦ ⟨F.sup id, fun n hn m hm ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hm).trans hn))⟩⟩⟩

/-- Relative Tukey equivalence between the singleton subset of $\mathrm{Finset}\ \mathbb{N}$ (inside
$\mathrm{Finset}\ \mathbb{N}$ ordered by inclusion) and $(\mathrm{univ}, \mathbb{N})$. -/
theorem relTukeyEquiv_range_singleton_finset_nat_nat :
    RelTukeyEquiv (Set.range (fun n : ℕ ↦ ({n} : Finset ℕ))) (Set.univ : Set ℕ) :=
  relTukeyEquiv_range_singleton_finset_nat.trans (tukeyEquiv_iff.mp tukeyEquiv_finset_nat_nat)

end CountableSubsetAndFinsetNat

end PaperLib.Order
