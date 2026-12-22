module

public import PaperLib.Combinatorics.SetFamily.ErdosMatching
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.Shadow
public import Mathlib.Data.Finset.Slice
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Sunflowers, Erdős–Rado Lemma, Proper Sunflowers, and Shadow Bounds

This module develops ordinary and proper sunflowers (`Δ`-systems), the Erdős–Rado sunflower lemma,
the complete `k`-partite transversal lower bound, `PaperLib.Finset.sunflowerNum`,
and the shadow–sunflower inequality under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Sunflowers in meet-semilattices and generalized Boolean algebras**:
   `PaperLib.Sunflower.IsSunflowerWithCore` and `PaperLib.Sunflower.IsSunflower`, degenerate cases,
   monotonicity, core uniqueness on nontrivial families, bottom-core disjointness, petal
   disjointness in generalized Boolean algebras, distributive-lattice join lifting, and `Finset`
   point-insertion lifting.
2. **Erdős–Rado sunflower lemma and partite transversal lower bound**:
   for any type `α` with decidable equality and finite family `ℱ : Finset (Finset α)` with
   `∀ A ∈ ℱ, #A ≤ k` and `(p - 1) ^ k * k.factorial < #ℱ`, `ℱ` contains a `p`-sunflower
   (`PaperLib.Finset.exists_sunflower_of_card_lt` and `exists_sunflower_of_sized_of_card_lt`).
   Conversely, `PaperLib.Finset.partiteTransversalFamily k (p - 1)` is `k`-uniform of size
   `(p - 1) ^ k` and contains no `p`-sunflower for `1 ≤ k`.
3. **Proper sunflowers in generalized Boolean algebras and finite sets**:
   `PaperLib.Sunflower.IsProperSunflowerWithCore` and `PaperLib.Sunflower.IsProperSunflower` rule
   out degenerate empty-petal configurations (`{∅}` or `{{0}, {0, 1}}`), coincide with ordinary
   sunflowers on `k`-uniform families for `1 ≤ k`, include pairwise disjoint families avoiding `∅`,
   and lift under point insertion and injective embeddings.
4. **Sunflower number and shadow–sunflower inequality**:
   `PaperLib.Finset.sunflowerNum` with attainment, monotonicity, empty/singleton values, embedding
   and equivalence invariance, matching lower bound (`setMatchingNum ℱ ≤ sunflowerNum ℱ` when
   `∅ ∉ ℱ` or `k`-uniform with `1 ≤ k`), and the bipartite double-counting shadow inequality
   `k * #ℱ ≤ sunflowerNum ℱ * #(∂ ℱ)`.
5. **Concrete `[Nontrivial]` witnesses on `Finset ℤ`**:
   positive and negative sunflower witnesses (`PaperLib.Sunflower.isSunflowerWithCore_int_petals`,
   `not_isSunflowerWithCore_empty_int_petals`, `exists_nontrivial_finset_int_isSunflower`,
   `not_isSunflower_int_triangle`, `exists_nontrivial_finset_int_not_isSunflower`).

## Main declarations

- `PaperLib.Sunflower.IsSunflowerWithCore`, `PaperLib.Sunflower.isSunflowerWithCore_def`,
  `PaperLib.Sunflower.isSunflowerWithCore_iff`, `PaperLib.Sunflower.IsSunflower`,
  `PaperLib.Sunflower.isSunflower_def`,
  `PaperLib.Sunflower.isSunflower_iff`, `PaperLib.Sunflower.IsSunflowerWithCore.mono`,
  `PaperLib.Sunflower.IsSunflowerWithCore.core_unique`,
  `PaperLib.Sunflower.isSunflowerWithCore_bot_iff`,
  `PaperLib.Sunflower.isSunflowerWithCore_iff_pairwise_disjoint_sdiff`,
  `PaperLib.Sunflower.IsSunflowerWithCore.image_insert`,
  `PaperLib.Sunflower.IsSunflower.image_insert`:
  ordinary meet-semilattice sunflowers and lifting API.
- `PaperLib.Finset.card_image_insert_of_notMem`, `PaperLib.Finset.exists_sunflower_of_card_lt`,
  `PaperLib.Finset.exists_sunflower_of_sized_of_card_lt`: Erdős–Rado sunflower lemma.
- `PaperLib.Finset.partiteTransversalGraph`, `PaperLib.Finset.partiteTransversalFamily`,
  `PaperLib.Finset.not_exists_sunflower_partiteTransversalFamily`,
  `PaperLib.Finset.exists_sized_card_eq_pow_not_exists_sunflower`: complete `k`-partite transversal
  family and `(p - 1) ^ k` sunflower lower bound.
- `PaperLib.Sunflower.IsProperSunflowerWithCore`, `PaperLib.Sunflower.IsProperSunflower`,
  `PaperLib.Finset.isProperSunflowerWithCore_of_sized_two_le`,
  `PaperLib.Finset.isProperSunflower_iff_isSunflower_of_sized`,
  `PaperLib.Finset.pairwiseDisjoint_isProperSunflower`,
  `PaperLib.Sunflower.IsProperSunflowerWithCore.image_insert`,
  `PaperLib.Sunflower.IsProperSunflowerWithCore.image_map_embedding`,
  `PaperLib.Sunflower.isProperSunflower_image_map_embedding_iff`: proper sunflowers and invariances.
- `PaperLib.Finset.sunflowerNum`, `PaperLib.Finset.le_sunflowerNum_of_isProperSunflower`,
  `PaperLib.Finset.sunflowerNum_le_iff`,
  `PaperLib.Finset.exists_isProperSunflower_card_eq_sunflowerNum`,
  `PaperLib.Finset.sunflowerNum_image_embedding`, `PaperLib.Finset.sunflowerNum_image_equiv`,
  `PaperLib.Finset.setMatchingNum_le_sunflowerNum`,
  `PaperLib.Finset.setMatchingNum_le_sunflowerNum_of_sized`,
  `PaperLib.Finset.mul_card_le_sunflowerNum_mul_card_shadow`,
  `PaperLib.Finset.card_le_sunflowerNum_div_mul_card_shadow`: sunflower number and shadow bounds.
- `PaperLib.Sunflower.isSunflowerWithCore_int_petals`,
  `PaperLib.Sunflower.not_isSunflowerWithCore_empty_int_petals`,
  `PaperLib.Sunflower.exists_nontrivial_finset_int_isSunflower`,
  `PaperLib.Sunflower.not_isSunflower_int_triangle`,
  `PaperLib.Sunflower.exists_nontrivial_finset_int_not_isSunflower`: `[Nontrivial]` witnesses on
  `Finset ℤ`.

## References

- P. Erdős and R. Rado, *Intersection theorems for systems of sets*, J. London Math. Soc. **35**
  (1960), 85–90, doi:10.1112/jlms/s1-35.1.85.
- S. Jukna, *Extremal Combinatorics*, Springer, 2011, doi:10.1007/978-3-642-17364-6.
- P. Frankl and N. Tokushige, *Extremal Problems for Finite Sets*, American Mathematical Society,
  2018, doi:10.1090/stml/086.
- R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower lemma*, Annals of
  Mathematics **194** (2021), no. 3, 795–815, doi:10.4007/annals.2021.194.3.5.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley, 2008, doi:10.1002/9780470277331.
- C. Berge, *Hypergraphs: Combinatorics of Finite Sets*, North-Holland, 1989,
  doi:10.1016/s0924-6509(08)x7007-2.
* Tapas Kumar Mishra, *Erdős Rado Sunflower Theorem for Shifted Families*, arXiv:2606.02667
  (2026) (source licensed under CC BY 4.0).

## Tags

combinatorics, set families, sunflower, delta-system, Erdős-Rado, shadow bound
-/

public section

open scoped FinsetFamily

namespace PaperLib

namespace Sunflower

section SemilatticeInf

variable {L : Type*} [SemilatticeInf L]

/-- A subset `s` of a meet-semilattice `L` is a *sunflower with core `c`* (or `Δ`-system with
kernel `c`) if every pair of distinct elements `x, y ∈ s` satisfies `x ⊓ y = c`. -/
def IsSunflowerWithCore (c : L) (s : Set L) : Prop :=
  s.Pairwise fun x y ↦ x ⊓ y = c

/-- Definitional equality unfolding `Sunflower.IsSunflowerWithCore` in terms of
`_root_.Set.Pairwise`. -/
theorem isSunflowerWithCore_def (c : L) (s : Set L) :
    IsSunflowerWithCore c s = s.Pairwise fun x y ↦ x ⊓ y = c := by
  rfl

/-- Elementwise characterization of `Sunflower.IsSunflowerWithCore`. -/
@[grind =]
theorem isSunflowerWithCore_iff {c : L} {s : Set L} :
    IsSunflowerWithCore c s ↔ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → x ⊓ y = c := by
  rfl

/-- A subset `s` of a meet-semilattice `L` is a *sunflower* (or `Δ`-system) if there exists an
element `c : L` such that `s` is a sunflower with core `c`. -/
def IsSunflower (s : Set L) : Prop :=
  ∃ c : L, IsSunflowerWithCore c s

/-- Definitional equality unfolding `Sunflower.IsSunflower`. -/
theorem isSunflower_def (s : Set L) :
    IsSunflower s = ∃ c : L, IsSunflowerWithCore c s := by
  rfl

/-- Elementwise characterization of `Sunflower.IsSunflower`. -/
@[grind =]
theorem isSunflower_iff {s : Set L} :
    IsSunflower s ↔ ∃ c : L, ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → x ⊓ y = c := by
  rfl

/-- The empty subset of a meet-semilattice is vacuously a sunflower with any core `c`. -/
@[simp, grind ←]
theorem isSunflowerWithCore_empty (c : L) : IsSunflowerWithCore c (∅ : Set L) :=
  _root_.Set.pairwise_empty _

/-- In a nonempty meet-semilattice, the empty set is a sunflower. -/
@[simp]
theorem isSunflower_empty [Nonempty L] : IsSunflower (∅ : Set L) :=
  let ⟨c⟩ := ‹Nonempty L›
  ⟨c, isSunflowerWithCore_empty c⟩

/-- Every singleton `{x}` in a meet-semilattice is vacuously a sunflower with any core `c`. -/
@[simp, grind ←]
theorem isSunflowerWithCore_singleton (c x : L) : IsSunflowerWithCore c ({x} : Set L) :=
  _root_.Set.pairwise_singleton x _

/-- Every singleton `{x}` in a meet-semilattice is a sunflower, canonically witnessed by core `x`
without requiring a separate global `[Nonempty L]` assumption. -/
@[simp]
theorem isSunflower_singleton (x : L) : IsSunflower ({x} : Set L) :=
  ⟨x, isSunflowerWithCore_singleton x x⟩

/-- Every subsingleton subset of a meet-semilattice is vacuously a sunflower with any core `c`. -/
theorem Subsingleton.isSunflowerWithCore {s : Set L} (hs : s.Subsingleton) (c : L) :
    IsSunflowerWithCore c s :=
  hs.pairwise _

/-- Any pair `{x, y}` in a meet-semilattice is a sunflower with core `x ⊓ y`. -/
theorem isSunflowerWithCore_pair (x y : L) : IsSunflowerWithCore (x ⊓ y) ({x, y} : Set L) := by
  rintro u (rfl | rfl) v (rfl | rfl) huv
  · exact absurd rfl huv
  · rfl
  · exact inf_comm u v
  · exact absurd rfl huv

/-- Any pair `{x, y}` in a meet-semilattice is a sunflower. -/
theorem isSunflower_pair (x y : L) : IsSunflower ({x, y} : Set L) :=
  ⟨x ⊓ y, isSunflowerWithCore_pair x y⟩

/-- Being a sunflower with core `c` is downward closed under set inclusion. -/
@[gcongr]
theorem IsSunflowerWithCore.mono {s t : Set L} {c : L} (hst : t ⊆ s)
    (hs : IsSunflowerWithCore c s) : IsSunflowerWithCore c t :=
  by rw [isSunflowerWithCore_def] at hs ⊢; exact _root_.Set.Pairwise.mono hst hs

/-- Being a sunflower is downward closed under set inclusion. -/
@[gcongr]
theorem IsSunflower.mono {s t : Set L} (hst : t ⊆ s) (hs : IsSunflower s) : IsSunflower t :=
  let ⟨c, hc⟩ := hs
  ⟨c, hc.mono hst⟩

/-- If `s` contains at least two distinct elements and is a sunflower with core `c`, then `c ≤ x`
for every `x ∈ s`. -/
theorem IsSunflowerWithCore.core_le_of_nontrivial {s : Set L} {c : L}
    (hs : IsSunflowerWithCore c s) (hnt : s.Nontrivial) {x : L} (hx : x ∈ s) : c ≤ x := by
  obtain ⟨y, hy, hyx⟩ := hnt.exists_ne x
  exact hs hx hy hyx.symm ▸ inf_le_left

/-- On a nontrivial subset `s` (containing at least two distinct elements), the core of a sunflower
is uniquely determined. -/
theorem IsSunflowerWithCore.core_unique {s : Set L} {c c' : L} (hs : IsSunflowerWithCore c s)
    (hs' : IsSunflowerWithCore c' s) (hnt : s.Nontrivial) : c = c' := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  exact (hs hx hy hxy).symm.trans (hs' hx hy hxy)

end SemilatticeInf

section OrderBot

variable {L : Type*} [SemilatticeInf L] [OrderBot L]

/-- In a meet-semilattice with bottom `⊥`, a subset `s` is a sunflower with core `⊥` if and only if
`s` is pairwise disjoint. -/
@[simp, grind =]
theorem isSunflowerWithCore_bot_iff {s : Set L} :
    IsSunflowerWithCore ⊥ s ↔ s.Pairwise Disjoint :=
  forall₄_congr fun _ _ _ _ ↦ forall_congr' fun _ ↦ disjoint_iff.symm

/-- Every pairwise disjoint subset of a meet-semilattice with bottom `⊥` is a sunflower (with core
`⊥`). -/
theorem Pairwise.isSunflower {s : Set L} (hs : s.Pairwise Disjoint) : IsSunflower s :=
  ⟨⊥, isSunflowerWithCore_bot_iff.mpr hs⟩

end OrderBot

section DistribLattice

variable {L : Type*} [DistribLattice L]

/-- In a distributive lattice, joining a fixed element `a` on the left maps a sunflower with core
`c` to a sunflower with core `a ⊔ c`. -/
theorem IsSunflowerWithCore.image_sup_left {s : Set L} {c : L} (hs : IsSunflowerWithCore c s)
    (a : L) : IsSunflowerWithCore (a ⊔ c) ((a ⊔ ·) '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun h ↦ hne (congrArg (a ⊔ ·) h)
  rw [← sup_inf_left, hs hx hy hxy]

/-- In a distributive lattice, joining a fixed element `a` on the left preserves sunflowers. -/
theorem IsSunflower.image_sup_left {s : Set L} (hs : IsSunflower s) (a : L) :
    IsSunflower ((a ⊔ ·) '' s) :=
  let ⟨c, hc⟩ := hs
  ⟨a ⊔ c, hc.image_sup_left a⟩

end DistribLattice

section GeneralizedBooleanAlgebra

variable {L : Type*} [GeneralizedBooleanAlgebra L]

/-- In a generalized Boolean algebra, if `c ≤ x` for every `x ∈ s`, then `s` is a sunflower with
core `c` if and only if the petals `x \ c` for `x ∈ s` are pairwise disjoint. -/
theorem isSunflowerWithCore_iff_pairwise_disjoint_sdiff {s : Set L} {c : L}
    (hc : ∀ x ∈ s, c ≤ x) :
    IsSunflowerWithCore c s ↔ s.Pairwise fun x y ↦ Disjoint (x \ c) (y \ c) := by
  refine ⟨fun hs x hx y hy hxy ↦ ?_, fun hd x hx y hy hxy ↦ ?_⟩
  · change Disjoint (x \ c) (y \ c)
    rw [disjoint_iff, ← inf_sdiff, hs hx hy hxy]
    exact _root_.sdiff_self
  · have hle : x ⊓ y ≤ c := sdiff_eq_bot_iff.mp (inf_sdiff.trans (disjoint_iff.mp (hd hx hy hxy)))
    exact le_antisymm hle (le_inf (hc x hx) (hc y hy))

end GeneralizedBooleanAlgebra

section PointInsertion

variable {α : Type*} [DecidableEq α]

/-- Inserting an element `a` into every member of a `Finset` sunflower with core `C` produces a
sunflower with core `insert a C` (holding unconditionally even without requiring `a ∉ B`). -/
theorem IsSunflowerWithCore.image_insert {a : α} {𝒮' : Finset (Finset α)} {C : Finset α}
    (hC : IsSunflowerWithCore C (𝒮' : Set (Finset α))) :
    IsSunflowerWithCore (insert a C) ((𝒮'.image (insert a) : Finset (Finset α)) : Set (Finset α))
      := by
  rw [_root_.Finset.coe_image]
  rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hne
  have hB₁₂ : B₁ ≠ B₂ := fun h ↦ hne (congrArg (insert a) h)
  change insert a B₁ ∩ insert a B₂ = insert a C
  rw [← _root_.Finset.insert_inter_distrib, hC hB₁ hB₂ hB₁₂]

/-- Inserting an element `a` into every member of a `Finset` sunflower preserves the sunflower
property. -/
theorem IsSunflower.image_insert {a : α} {𝒮' : Finset (Finset α)}
    (h𝒮' : IsSunflower (𝒮' : Set (Finset α))) :
    IsSunflower ((𝒮'.image (insert a) : Finset (Finset α)) : Set (Finset α)) :=
  let ⟨C, hC⟩ := h𝒮'
  ⟨insert a C, hC.image_insert⟩

end PointInsertion

section GeneralizedBooleanAlgebra

variable {L : Type*} [GeneralizedBooleanAlgebra L]

/-- A subset `s` of a generalized Boolean algebra `L` is a *proper sunflower with core `c`* if it
is a sunflower with core `c` (`x ⊓ y = c` for all distinct `x, y ∈ s`) and every petal `x \ c` is
non-bottom (`x \ c ≠ ⊥`). -/
@[expose]
def IsProperSunflowerWithCore (c : L) (s : Set L) : Prop :=
  IsSunflowerWithCore c s ∧ ∀ x ∈ s, x \ c ≠ ⊥

/-- Definitional equality unfolding `Sunflower.IsProperSunflowerWithCore`. -/
theorem isProperSunflowerWithCore_def (c : L) (s : Set L) :
    IsProperSunflowerWithCore c s = (IsSunflowerWithCore c s ∧ ∀ x ∈ s, x \ c ≠ ⊥) := by
  rfl

/-- Elementwise characterization of `Sunflower.IsProperSunflowerWithCore`. -/
@[grind =]
theorem isProperSunflowerWithCore_iff {c : L} {s : Set L} :
    IsProperSunflowerWithCore c s ↔
      (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → x ⊓ y = c) ∧ ∀ x ∈ s, x \ c ≠ ⊥ := by
  rw [isProperSunflowerWithCore_def, isSunflowerWithCore_iff]

/-- A subset `s` of a generalized Boolean algebra `L` is a *proper sunflower* if there exists a
core `c : L` such that `s` is a proper sunflower with core `c`. -/
def IsProperSunflower (s : Set L) : Prop :=
  ∃ c : L, IsProperSunflowerWithCore c s

/-- Definitional equality unfolding `Sunflower.IsProperSunflower`. -/
theorem isProperSunflower_def (s : Set L) :
    IsProperSunflower s = ∃ c : L, IsProperSunflowerWithCore c s := by
  rfl

/-- Elementwise characterization of `Sunflower.IsProperSunflower`. -/
@[grind =]
theorem isProperSunflower_iff {s : Set L} :
    IsProperSunflower s ↔
      ∃ c : L, (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → x ⊓ y = c) ∧ ∀ x ∈ s, x \ c ≠ ⊥ := by
  rw [isProperSunflower_def]
  exact exists_congr fun _ ↦ isProperSunflowerWithCore_iff

/-- A proper sunflower with core `c` is in particular a sunflower with core `c`. -/
theorem IsProperSunflowerWithCore.isSunflowerWithCore {c : L} {s : Set L}
    (hs : IsProperSunflowerWithCore c s) : IsSunflowerWithCore c s :=
  hs.1

/-- Every proper sunflower is a sunflower. -/
theorem IsProperSunflower.isSunflower {s : Set L} (hs : IsProperSunflower s) : IsSunflower s := by
  obtain ⟨c, hc⟩ := hs
  exact isSunflower_iff.mpr ⟨c, isSunflowerWithCore_iff.mp hc.1⟩

/-- Every element of a proper sunflower with core `c` is non-bottom. -/
theorem IsProperSunflowerWithCore.ne_bot_of_mem {c : L} {s : Set L}
    (hs : IsProperSunflowerWithCore c s) {x : L} (hx : x ∈ s) : x ≠ ⊥ := by
  intro hbot
  apply hs.2 x hx
  simp [hbot]

/-- Every element of a proper sunflower is non-bottom. -/
theorem IsProperSunflower.ne_bot_of_mem {s : Set L} (hs : IsProperSunflower s) {x : L}
    (hx : x ∈ s) : x ≠ ⊥ :=
  let ⟨_, hc⟩ := hs
  hc.ne_bot_of_mem hx

/-- The empty set is a proper sunflower with any core `c`. -/
@[simp, grind ←]
theorem isProperSunflowerWithCore_empty (c : L) : IsProperSunflowerWithCore c (∅ : Set L) :=
  ⟨isSunflowerWithCore_empty c, fun _ hx ↦ hx.elim⟩

/-- The empty set in any generalized Boolean algebra is a proper sunflower. -/
@[simp]
theorem isProperSunflower_empty : IsProperSunflower (∅ : Set L) :=
  ⟨⊥, isProperSunflowerWithCore_empty ⊥⟩

/-- A singleton `{x}` is a proper sunflower with core `c` if and only if `x \ c ≠ ⊥`. -/
@[simp, grind =]
theorem isProperSunflowerWithCore_singleton (c x : L) :
    IsProperSunflowerWithCore c ({x} : Set L) ↔ x \ c ≠ ⊥ := by
  simp [isProperSunflowerWithCore_def]

/-- A singleton `{x}` in a generalized Boolean algebra is a proper sunflower if and only if
`x ≠ ⊥`. -/
@[simp]
theorem isProperSunflower_singleton (x : L) : IsProperSunflower ({x} : Set L) ↔ x ≠ ⊥ := by
  refine ⟨fun h ↦ h.ne_bot_of_mem rfl, fun hx ↦ ⟨⊥, ?_⟩⟩
  simp [hx]

/-- Being a proper sunflower with core `c` is downward closed under set inclusion. -/
@[gcongr]
theorem IsProperSunflowerWithCore.mono {s t : Set L} {c : L} (hst : t ⊆ s)
    (hs : IsProperSunflowerWithCore c s) : IsProperSunflowerWithCore c t :=
  ⟨hs.1.mono hst, fun x hx ↦ hs.2 x (hst hx)⟩

/-- Being a proper sunflower is downward closed under set inclusion. -/
@[gcongr]
theorem IsProperSunflower.mono {s t : Set L} (hst : t ⊆ s) (hs : IsProperSunflower s) :
    IsProperSunflower t :=
  let ⟨c, hc⟩ := hs
  ⟨c, hc.mono hst⟩

/-- In a generalized Boolean algebra, `s` is a proper sunflower with core `⊥` if and only if `s`
is pairwise disjoint and contains no `⊥`. -/
@[grind =]
theorem isProperSunflowerWithCore_bot_iff {s : Set L} :
    IsProperSunflowerWithCore ⊥ s ↔ s.Pairwise Disjoint ∧ ∀ x ∈ s, x ≠ ⊥ := by
  simp [isProperSunflowerWithCore_def]

/-- In a generalized Boolean algebra, if `c ≤ x` for all `x ∈ s`, then `s` is a proper sunflower
with core `c` if and only if the petals `x \ c` are pairwise disjoint and non-bottom. -/
theorem isProperSunflowerWithCore_iff_pairwise_disjoint_sdiff {s : Set L} {c : L}
    (hc : ∀ x ∈ s, c ≤ x) :
    IsProperSunflowerWithCore c s ↔
      (s.Pairwise fun x y ↦ Disjoint (x \ c) (y \ c)) ∧ ∀ x ∈ s, x \ c ≠ ⊥ := by
  rw [isProperSunflowerWithCore_def, isSunflowerWithCore_iff_pairwise_disjoint_sdiff hc]

end GeneralizedBooleanAlgebra

end Sunflower

namespace Finset

open _root_.Finset

section MaxDisjoint

variable {α : Type*}

/-- Every finite set family `𝒢` admits a maximum-cardinality pairwise disjoint subfamily `𝒟 ⊆ 𝒢`. -/
private lemma exists_max_pairwiseDisjoint_subset (𝒢 : Finset (Finset α)) :
    ∃ 𝒟 ⊆ 𝒢, (𝒟 : Set (Finset α)).Pairwise Disjoint ∧
      ∀ 𝒟' ⊆ 𝒢, (𝒟' : Set (Finset α)).Pairwise Disjoint → #𝒟' ≤ #𝒟 := by
  classical
  let candidates : Finset (Finset (Finset α)) :=
    {𝒟 ∈ 𝒢.powerset | (𝒟 : Set (Finset α)).Pairwise Disjoint}
  have hne : candidates.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset 𝒢, by simp⟩⟩
  obtain ⟨𝒟, h𝒟, hmax⟩ := exists_max_image candidates card hne
  obtain ⟨h𝒟_sub, h𝒟_disj⟩ := mem_filter.mp h𝒟
  exact ⟨𝒟, mem_powerset.mp h𝒟_sub, h𝒟_disj,
    fun 𝒟' h𝒟'_sub h𝒟'_disj ↦ hmax 𝒟' (mem_filter.mpr ⟨mem_powerset.mpr h𝒟'_sub, h𝒟'_disj⟩)⟩

end MaxDisjoint

section ErdosRado

variable {α : Type*} [DecidableEq α]

/-- Inserting a fresh element `a` not belonging to any member `B ∈ 𝒮'` is injective on `𝒮'` and
therefore preserves the cardinality of the family. -/
theorem card_image_insert_of_notMem {a : α} {𝒮' : Finset (Finset α)}
    (ha : ∀ B ∈ 𝒮', a ∉ B) : #(𝒮'.image (insert a)) = #𝒮' := by
  refine card_image_of_injOn fun B₁ hB₁ B₂ hB₂ hins ↦ ?_
  have h₁ : (insert a B₁).erase a = B₁ := erase_insert (ha B₁ hB₁)
  have h₂ : (insert a B₂).erase a = B₂ := erase_insert (ha B₂ hB₂)
  exact h₁.symm.trans ((congrArg (·.erase a) hins).trans h₂)

/-- If `ℱ` contains no `p`-sunflower, then every pairwise disjoint subfamily `ℰ ⊆ ℱ` has
cardinality strictly less than `p`. -/
private lemma card_lt_of_pairwiseDisjoint_of_not_exists_sunflower {ℱ ℰ : Finset (Finset α)} {p : ℕ}
    (hno : ¬ ∃ 𝒮 ⊆ ℱ, #𝒮 = p ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α)))
    (hℰℱ : ℰ ⊆ ℱ) (hℰ : (ℰ : Set (Finset α)).Pairwise Disjoint) : #ℰ < p := by
  by_contra! hpℰ
  obtain ⟨𝒮, h𝒮ℰ, h𝒮_card⟩ := exists_subset_card_eq hpℰ
  exact hno ⟨𝒮, h𝒮ℰ.trans hℰℱ, h𝒮_card,
    Sunflower.Pairwise.isSunflower (hℰ.mono (coe_subset.mpr h𝒮ℰ))⟩

/-- In the inductive step of Erdős–Rado (`3 ≤ p`), whether `∅ ∈ ℱ` or `∅ ∉ ℱ`, any pairwise
disjoint subfamily `𝒟 ⊆ ℱ.erase ∅` satisfies
`#𝒟 * (k + 1) * ((p - 1) ^ k * k.factorial) < #(ℱ.erase ∅)`. -/
private lemma mul_card_lt_card_erase_empty {ℱ 𝒟 : Finset (Finset α)} {k p : ℕ}
    (hp : 3 ≤ p) (hcard : (p - 1) ^ (k + 1) * (k + 1).factorial < #ℱ)
    (hno : ¬ ∃ 𝒮 ⊆ ℱ, #𝒮 = p ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α)))
    (h𝒟 : 𝒟 ⊆ ℱ.erase ∅) (h𝒟_disj : (𝒟 : Set (Finset α)).Pairwise Disjoint) :
    #𝒟 * (k + 1) * ((p - 1) ^ k * k.factorial) < #(ℱ.erase ∅) := by
  have hident : (p - 1) * (k + 1) * ((p - 1) ^ k * k.factorial) =
      (p - 1) ^ (k + 1) * (k + 1).factorial := by
    rw [Nat.pow_succ, Nat.factorial_succ]
    ac_rfl
  by_cases hempty : ∅ ∈ ℱ
  · have hnotMem : ∅ ∉ 𝒟 := fun h ↦ (mem_erase.mp (h𝒟 h)).1 rfl
    have hins_sub : insert ∅ 𝒟 ⊆ ℱ :=
      insert_subset_iff.mpr ⟨hempty, h𝒟.trans (erase_subset ∅ ℱ)⟩
    have hins_disj : ((insert ∅ 𝒟 : Finset (Finset α)) : Set (Finset α)).Pairwise Disjoint := by
      rw [coe_insert]
      exact _root_.Set.pairwise_insert_of_symm.mpr
        ⟨h𝒟_disj, fun _ _ _ ↦ disjoint_bot_left⟩
    have hlt_ins : #(insert ∅ 𝒟) < p :=
      card_lt_of_pairwiseDisjoint_of_not_exists_sunflower hno hins_sub hins_disj
    rw [card_insert_of_notMem hnotMem] at hlt_ins
    have h𝒟_lt : #𝒟 < p - 1 := by omega
    have hpos : 0 < (k + 1) * ((p - 1) ^ k * k.factorial) :=
      Nat.mul_pos (Nat.succ_pos k)
        (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos k))
    have hstrict : #𝒟 * (k + 1) * ((p - 1) ^ k * k.factorial) <
        (p - 1) ^ (k + 1) * (k + 1).factorial := by
      calc #𝒟 * (k + 1) * ((p - 1) ^ k * k.factorial)
        _ = #𝒟 * ((k + 1) * ((p - 1) ^ k * k.factorial)) := Nat.mul_assoc _ _ _
        _ < (p - 1) * ((k + 1) * ((p - 1) ^ k * k.factorial)) :=
          Nat.mul_lt_mul_of_pos_right h𝒟_lt hpos
        _ = (p - 1) * (k + 1) * ((p - 1) ^ k * k.factorial) := (Nat.mul_assoc _ _ _).symm
        _ = (p - 1) ^ (k + 1) * (k + 1).factorial := hident
    have hcard_erase : (p - 1) ^ (k + 1) * (k + 1).factorial ≤ #(ℱ.erase ∅) := by
      have her := card_erase_add_one hempty
      omega
    exact hstrict.trans_le hcard_erase
  · rw [erase_eq_of_notMem hempty]
    have h𝒟_lt : #𝒟 < p :=
      card_lt_of_pairwiseDisjoint_of_not_exists_sunflower hno (h𝒟.trans (erase_subset ∅ ℱ)) h𝒟_disj
    have h𝒟_le : #𝒟 ≤ p - 1 := by omega
    calc #𝒟 * (k + 1) * ((p - 1) ^ k * k.factorial)
      _ ≤ (p - 1) * (k + 1) * ((p - 1) ^ k * k.factorial) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h𝒟_le)
      _ = (p - 1) ^ (k + 1) * (k + 1).factorial := hident
      _ < #ℱ := hcard

/-- Every nonempty set `A ∈ ℱ₁` intersects the union `𝒟.biUnion id` of a maximum-cardinality
pairwise disjoint subfamily `𝒟 ⊆ ℱ₁`. -/
private lemma exists_mem_biUnion_of_max_pairwiseDisjoint {ℱ₁ 𝒟 : Finset (Finset α)}
    (hne : ∀ A ∈ ℱ₁, A ≠ ∅) (h𝒟 : 𝒟 ⊆ ℱ₁)
    (h𝒟_disj : (𝒟 : Set (Finset α)).Pairwise Disjoint)
    (h𝒟_max : ∀ 𝒟' ⊆ ℱ₁, (𝒟' : Set (Finset α)).Pairwise Disjoint → #𝒟' ≤ #𝒟)
    {A : Finset α} (hA : A ∈ ℱ₁) : ∃ x ∈ 𝒟.biUnion id, x ∈ A := by
  by_cases hA𝒟 : A ∈ 𝒟
  · obtain ⟨x, hxA⟩ := ne_empty_iff_nonempty.mp (hne A hA)
    exact ⟨x, mem_biUnion.mpr ⟨A, hA𝒟, hxA⟩, hxA⟩
  · have hnot_all : ¬ ∀ B ∈ 𝒟, Disjoint A B := by
      intro hall
      have hins_sub : insert A 𝒟 ⊆ ℱ₁ := insert_subset_iff.mpr ⟨hA, h𝒟⟩
      have hins_disj : ((insert A 𝒟 : Finset (Finset α)) : Set (Finset α)).Pairwise Disjoint := by
        rw [coe_insert]
        exact _root_.Set.pairwise_insert_of_symm.mpr
          ⟨h𝒟_disj, fun B hB _ ↦ hall B hB⟩
      have hle := h𝒟_max (insert A 𝒟) hins_sub hins_disj
      rw [card_insert_of_notMem hA𝒟] at hle
      omega
    push Not at hnot_all
    obtain ⟨B, hB, hAB⟩ := hnot_all
    obtain ⟨x, hxA, hxB⟩ := not_disjoint_iff.mp hAB
    exact ⟨x, mem_biUnion.mpr ⟨B, hB, hxB⟩, hxA⟩

/-- Pigeonhole covering step: if every `A ∈ ℱ₁` meets `𝒟.biUnion id`, each `B ∈ 𝒟` has size at most
`k + 1`, and `#𝒟 * (k + 1) * M < #ℱ₁`, then some element `x₀ ∈ 𝒟.biUnion id` lies in strictly more
than `M` members of `ℱ₁`. -/
private lemma exists_mem_lt_card_filter_mem {ℱ₁ 𝒟 : Finset (Finset α)} {k M : ℕ}
    (hk : ∀ B ∈ 𝒟, #B ≤ k + 1)
    (hhit : ∀ A ∈ ℱ₁, ∃ x ∈ 𝒟.biUnion id, x ∈ A)
    (hbound : #𝒟 * (k + 1) * M < #ℱ₁) :
    ∃ x₀ ∈ 𝒟.biUnion id, M < #{A ∈ ℱ₁ | x₀ ∈ A} := by
  let U : Finset α := 𝒟.biUnion id
  have hU_card : #U ≤ #𝒟 * (k + 1) := by
    calc #(𝒟.biUnion id)
      _ ≤ ∑ B ∈ 𝒟, #B := card_biUnion_le
      _ ≤ ∑ _B ∈ 𝒟, (k + 1) := sum_le_sum fun B hB ↦ hk B hB
      _ = #𝒟 * (k + 1) := by simp
  have hcov : ℱ₁ ⊆ U.biUnion fun x ↦ {A ∈ ℱ₁ | x ∈ A} := by
    intro A hA
    obtain ⟨x, hxU, hxA⟩ := hhit A hA
    exact mem_biUnion.mpr ⟨x, hxU, mem_filter.mpr ⟨hA, hxA⟩⟩
  have hsum : #U * M < ∑ x ∈ U, #{A ∈ ℱ₁ | x ∈ A} := by
    calc #U * M
      _ ≤ #𝒟 * (k + 1) * M := Nat.mul_le_mul_right M hU_card
      _ < #ℱ₁ := hbound
      _ ≤ #(U.biUnion fun x ↦ {A ∈ ℱ₁ | x ∈ A}) := card_le_card hcov
      _ ≤ ∑ x ∈ U, #{A ∈ ℱ₁ | x ∈ A} := card_biUnion_le
  by_contra! hall
  have hle : ∑ x ∈ U, #{A ∈ ℱ₁ | x ∈ A} ≤ #U * M := by
    calc ∑ x ∈ U, #{A ∈ ℱ₁ | x ∈ A}
      _ ≤ ∑ _x ∈ U, M := sum_le_sum hall
      _ = #U * M := by simp
  omega

/-- Inductive core of the Erdős–Rado sunflower lemma in the non-degenerate regime `3 ≤ p`. -/
private lemma exists_sunflower_of_three_le {k p : ℕ} (hp : 3 ≤ p) :
    ∀ {ℱ : Finset (Finset α)}, (∀ A ∈ ℱ, #A ≤ k) →
      (p - 1) ^ k * k.factorial < #ℱ →
      ∃ 𝒮 ⊆ ℱ, #𝒮 = p ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α)) := by
  induction k with
  | zero =>
    intro ℱ hk hcard
    have hsub : ℱ ⊆ {∅} := fun A hA ↦
      mem_singleton.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero (hk A hA)))
    have hle : #ℱ ≤ 1 := (card_le_card hsub).trans (by simp)
    simp only [pow_zero, Nat.factorial_zero, mul_one] at hcard
    omega
  | succ k ih =>
    intro ℱ hk hcard
    by_contra hno
    let ℱ₁ : Finset (Finset α) := ℱ.erase ∅
    obtain ⟨𝒟, h𝒟, h𝒟_disj, h𝒟_max⟩ := exists_max_pairwiseDisjoint_subset ℱ₁
    have hbound : #𝒟 * (k + 1) * ((p - 1) ^ k * k.factorial) < #ℱ₁ :=
      mul_card_lt_card_erase_empty hp hcard hno h𝒟 h𝒟_disj
    have hhit : ∀ A ∈ ℱ₁, ∃ x ∈ 𝒟.biUnion id, x ∈ A :=
      fun _ hA ↦ exists_mem_biUnion_of_max_pairwiseDisjoint
        (fun _ hB ↦ ne_of_mem_erase hB) h𝒟 h𝒟_disj h𝒟_max hA
    obtain ⟨x₀, -, hx₀_lt⟩ := exists_mem_lt_card_filter_mem
      (fun B hB ↦ hk B (mem_of_mem_erase (h𝒟 hB))) hhit hbound
    let 𝒢 : Finset (Finset α) := {A ∈ ℱ₁ | x₀ ∈ A}
    let ℱ' : Finset (Finset α) := 𝒢.image (·.erase x₀)
    have h𝒢_inj : _root_.Set.InjOn (fun A : Finset α ↦ A.erase x₀) 𝒢 := by
      intro A₁ hA₁ A₂ hA₂ (her : A₁.erase x₀ = A₂.erase x₀)
      have hx₁ : x₀ ∈ A₁ := (mem_filter.mp hA₁).2
      have hx₂ : x₀ ∈ A₂ := (mem_filter.mp hA₂).2
      rw [← insert_erase hx₁, her, insert_erase hx₂]
    have hℱ'_card : (p - 1) ^ k * k.factorial < #ℱ' := by
      rwa [card_image_of_injOn h𝒢_inj]
    have hℱ'_le : ∀ B ∈ ℱ', #B ≤ k := by
      intro B hB
      obtain ⟨A, hA𝒢, rfl⟩ := mem_image.mp hB
      obtain ⟨hAℱ₁, hx₀A⟩ := mem_filter.mp hA𝒢
      have hAle : #A ≤ k + 1 := hk A (mem_of_mem_erase hAℱ₁)
      rw [card_erase_of_mem hx₀A]
      omega
    obtain ⟨𝒮', h𝒮'ℱ', h𝒮'_card, h𝒮'_sun⟩ := ih hℱ'_le hℱ'_card
    have hx₀_notMem : ∀ B ∈ 𝒮', x₀ ∉ B := by
      intro B hB
      obtain ⟨A, -, rfl⟩ := mem_image.mp (h𝒮'ℱ' hB)
      exact notMem_erase x₀ A
    have h𝒮_sub : 𝒮'.image (insert x₀) ⊆ ℱ := by
      intro C hC
      obtain ⟨B, hB𝒮', rfl⟩ := mem_image.mp hC
      obtain ⟨A, hA𝒢, rfl⟩ := mem_image.mp (h𝒮'ℱ' hB𝒮')
      obtain ⟨hAℱ₁, hx₀A⟩ := mem_filter.mp hA𝒢
      rw [insert_erase hx₀A]
      exact mem_of_mem_erase hAℱ₁
    exact hno ⟨𝒮'.image (insert x₀), h𝒮_sub,
      (card_image_insert_of_notMem hx₀_notMem).trans h𝒮'_card,
      Sunflower.IsSunflower.image_insert h𝒮'_sun⟩

/-- **Erdős–Rado Sunflower Lemma**: for any ground type `α` with decidable equality and any finite
family `ℱ : Finset (Finset α)` whose members have cardinality at most `k`, if
`(p - 1) ^ k * k.factorial < #ℱ` (with saturating subtraction on `ℕ`), then `ℱ` contains a
sunflower `𝒮 ⊆ ℱ` of cardinality `#𝒮 = p`. -/
theorem exists_sunflower_of_card_lt {ℱ : Finset (Finset α)} {k p : ℕ}
    (hk : ∀ A ∈ ℱ, #A ≤ k) (hcard : (p - 1) ^ k * k.factorial < #ℱ) :
    ∃ 𝒮 ⊆ ℱ, #𝒮 = p ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α)) := by
  rcases p with _ | _ | _ | p'
  · exact ⟨∅, empty_subset ℱ, card_empty, by simp⟩
  · obtain ⟨A, hA⟩ := card_pos.mp (Nat.zero_lt_of_lt hcard)
    exact ⟨{A}, singleton_subset_iff.mpr hA, card_singleton A, by simp⟩
  · have h1 : 1 < #ℱ := by
      calc 1 ≤ k.factorial := Nat.factorial_pos k
        _ = (2 - 1) ^ k * k.factorial := by simp
        _ < #ℱ := hcard
    obtain ⟨A₁, A₂, hA₁, hA₂, hA₁₂⟩ := one_lt_card_iff.mp h1
    refine ⟨{A₁, A₂}, insert_subset_iff.mpr ⟨hA₁, singleton_subset_iff.mpr hA₂⟩,
      card_pair hA₁₂, ?_⟩
    rw [coe_insert, coe_singleton]
    exact Sunflower.isSunflower_pair A₁ A₂
  · exact exists_sunflower_of_three_le (by omega) hk hcard

/-- **Uniform Erdős–Rado Sunflower Lemma**: every `k`-uniform finite family `ℱ : Finset (Finset α)`
satisfying `(p - 1) ^ k * k.factorial < #ℱ` contains a sunflower `𝒮 ⊆ ℱ` of cardinality `p`. -/
theorem exists_sunflower_of_sized_of_card_lt {ℱ : Finset (Finset α)} {k p : ℕ}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (hcard : (p - 1) ^ k * k.factorial < #ℱ) :
    ∃ 𝒮 ⊆ ℱ, #𝒮 = p ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α)) :=
  exists_sunflower_of_card_lt (fun _ hA ↦ (hℱ hA).le) hcard

end ErdosRado

section PartiteTransversal

/-- The graph `{(i, f i) | i : Fin k}` of a function `f : Fin k → Fin m`, viewed as a `k`-element
transversal in `Fin k × Fin m`. -/
def partiteTransversalGraph {k m : ℕ} (f : Fin k → Fin m) : Finset (Fin k × Fin m) :=
  univ.image fun i : Fin k ↦ (i, f i)

/-- Definitional equality unfolding `Finset.partiteTransversalGraph`. -/
theorem partiteTransversalGraph_def {k m : ℕ} (f : Fin k → Fin m) :
    partiteTransversalGraph f = univ.image fun i : Fin k ↦ (i, f i) := by
  rfl

/-- Membership in `Finset.partiteTransversalGraph f` holds if and only if the second coordinate
equals `f` evaluated at the first coordinate. -/
@[simp, grind =]
theorem mem_partiteTransversalGraph {k m : ℕ} {f : Fin k → Fin m} {x : Fin k × Fin m} :
    x ∈ partiteTransversalGraph f ↔ x.2 = f x.1 := by
  rw [partiteTransversalGraph_def, mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩
    rfl
  · intro hx
    exact ⟨x.1, mem_univ x.1, Prod.ext rfl hx.symm⟩

/-- Every transversal graph `Finset.partiteTransversalGraph f` has cardinality `k`. -/
@[simp]
theorem card_partiteTransversalGraph {k m : ℕ} (f : Fin k → Fin m) :
    #(partiteTransversalGraph f) = k := by
  rw [partiteTransversalGraph_def, card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h,
    card_univ, Fintype.card_fin]

/-- A function `f : Fin k → Fin m` is uniquely determined by its transversal graph. -/
theorem partiteTransversalGraph_injective {k m : ℕ} :
    Function.Injective (partiteTransversalGraph (k := k) (m := m)) := by
  intro f g hfg
  funext i
  have hi : (i, f i) ∈ partiteTransversalGraph g := hfg ▸ mem_partiteTransversalGraph.mpr rfl
  exact mem_partiteTransversalGraph.mp hi

/-- The complete `k`-partite transversal family `{partiteTransversalGraph f | f : Fin k → Fin m}`
on `Fin k × Fin m`. -/
def partiteTransversalFamily (k m : ℕ) : Finset (Finset (Fin k × Fin m)) :=
  univ.image partiteTransversalGraph

/-- Definitional equality unfolding `Finset.partiteTransversalFamily`. -/
theorem partiteTransversalFamily_def (k m : ℕ) :
    partiteTransversalFamily k m = univ.image partiteTransversalGraph := by
  rfl

/-- Membership characterization for `Finset.partiteTransversalFamily k m`. -/
@[simp, grind =]
theorem mem_partiteTransversalFamily {k m : ℕ} {A : Finset (Fin k × Fin m)} :
    A ∈ partiteTransversalFamily k m ↔ ∃ f : Fin k → Fin m, partiteTransversalGraph f = A := by
  simp [partiteTransversalFamily_def]

/-- Every member of `Finset.partiteTransversalFamily k m` has cardinality `k`. -/
theorem sized_partiteTransversalFamily (k m : ℕ) :
    (partiteTransversalFamily k m : Set (Finset (Fin k × Fin m))).Sized k := by
  rintro A hA
  obtain ⟨f, rfl⟩ := mem_partiteTransversalFamily.mp hA
  exact card_partiteTransversalGraph f

/-- The complete `k`-partite transversal family on `Fin k × Fin m` has cardinality `m ^ k`. -/
@[simp]
theorem card_partiteTransversalFamily (k m : ℕ) : #(partiteTransversalFamily k m) = m ^ k := by
  rw [partiteTransversalFamily_def, card_image_of_injective _ partiteTransversalGraph_injective,
    card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- **Partite Transversal Lower Bound**: for `1 ≤ k`, the complete `k`-partite transversal family
`Finset.partiteTransversalFamily k m` of cardinality `m ^ k` contains no sunflower of cardinality
`m + 1`. -/
theorem not_exists_sunflower_partiteTransversalFamily {k m : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ 𝒮 ⊆ partiteTransversalFamily k m,
      #𝒮 = m + 1 ∧ Sunflower.IsSunflower (𝒮 : Set (Finset (Fin k × Fin m))) := by
  rintro ⟨𝒮, h𝒮_sub, h𝒮_card, C, hC⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hle : #𝒮 ≤ 0 := by
      calc #𝒮 ≤ #(partiteTransversalFamily k 0) := card_le_card h𝒮_sub
        _ = 0 ^ k := card_partiteTransversalFamily k 0
        _ = 0 := Nat.zero_pow (by omega)
    omega
  · have h1 : 1 < #𝒮 := by omega
    obtain ⟨A₁, A₂, hA₁, hA₂, hA₁₂⟩ := one_lt_card_iff.mp h1
    have hCA₁ : C ⊆ A₁ := by
      have hcap : A₁ ∩ A₂ = C := hC hA₁ hA₂ hA₁₂
      exact hcap ▸ inter_subset_left
    have hnot_sub : ¬ A₁ ⊆ C := by
      intro hA₁C
      have hCA₂ : C ⊆ A₂ := by
        have hcap : A₁ ∩ A₂ = C := hC hA₁ hA₂ hA₁₂
        exact hcap ▸ inter_subset_right
      have hcard₁ : #A₁ = k := sized_partiteTransversalFamily k m (h𝒮_sub hA₁)
      have hcard₂ : #A₂ = k := sized_partiteTransversalFamily k m (h𝒮_sub hA₂)
      exact hA₁₂ (eq_of_subset_of_card_le (hA₁C.trans hCA₂) (by omega))
    obtain ⟨x₀, hx₀A₁, hx₀C⟩ := not_subset.mp hnot_sub
    obtain ⟨f₁, rfl⟩ := mem_partiteTransversalFamily.mp (h𝒮_sub hA₁)
    let i₀ : Fin k := x₀.1
    have hno_coord : ∀ y : Fin m, (i₀, y) ∉ C := by
      intro y hyC
      have hyf₁ : y = f₁ i₀ := mem_partiteTransversalGraph.mp (hCA₁ hyC)
      have hx₀_eq : (i₀, y) = x₀ :=
        Prod.ext rfl (hyf₁.trans (mem_partiteTransversalGraph.mp hx₀A₁).symm)
      exact hx₀C (hx₀_eq ▸ hyC)
    let ℐ : Finset (Fin k → Fin m) := {f ∈ univ | partiteTransversalGraph f ∈ 𝒮}
    have hℐ_img : ℐ.image partiteTransversalGraph = 𝒮 := by
      ext A
      simp only [mem_image, mem_filter, mem_univ, true_and, ℐ]
      refine ⟨?_, fun hA ↦ ?_⟩
      · rintro ⟨f, hf𝒮, rfl⟩
        exact hf𝒮
      · obtain ⟨f, rfl⟩ := mem_partiteTransversalFamily.mp (h𝒮_sub hA)
        exact ⟨f, hA, rfl⟩
    have hlt_ℐ : #(univ : Finset (Fin m)) < #ℐ := by
      calc #(univ : Finset (Fin m))
        _ = m := by simp
        _ < m + 1 := Nat.lt_succ_self m
        _ = #(ℐ.image partiteTransversalGraph) := by rw [hℐ_img, h𝒮_card]
        _ ≤ #ℐ := card_image_le
    obtain ⟨g, hgℐ, h, hhℐ, hgh, hgh_eval⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to hlt_ℐ
        (f := fun f : Fin k → Fin m ↦ f i₀) (fun _ _ ↦ mem_univ _)
    have hg𝒮 : partiteTransversalGraph g ∈ 𝒮 := (mem_filter.mp hgℐ).2
    have hh𝒮 : partiteTransversalGraph h ∈ 𝒮 := (mem_filter.mp hhℐ).2
    have hgh_graph : partiteTransversalGraph g ≠ partiteTransversalGraph h :=
      partiteTransversalGraph_injective.ne hgh
    have hcap_gh : partiteTransversalGraph g ∩ partiteTransversalGraph h = C :=
      hC hg𝒮 hh𝒮 hgh_graph
    have hmem_C : (i₀, g i₀) ∈ C := by
      rw [← hcap_gh, mem_inter]
      exact ⟨mem_partiteTransversalGraph.mpr rfl, mem_partiteTransversalGraph.mpr hgh_eval⟩
    exact hno_coord (g i₀) hmem_C

/-- For every `1 ≤ k` and `1 ≤ p`, there exists a `k`-uniform family on `Fin k × Fin (p - 1)` of
cardinality `(p - 1) ^ k` containing no sunflower of cardinality `p`. -/
theorem exists_sized_card_eq_pow_not_exists_sunflower {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    ∃ ℱ : Finset (Finset (Fin k × Fin (p - 1))),
      (ℱ : Set (Finset (Fin k × Fin (p - 1)))).Sized k ∧
        #ℱ = (p - 1) ^ k ∧
        ¬ ∃ 𝒮 ⊆ ℱ, #𝒮 = p ∧ Sunflower.IsSunflower (𝒮 : Set (Finset (Fin k × Fin (p - 1)))) :=
  ⟨partiteTransversalFamily k (p - 1),
    sized_partiteTransversalFamily k (p - 1),
    card_partiteTransversalFamily k (p - 1),
    Nat.sub_add_cancel hp ▸ not_exists_sunflower_partiteTransversalFamily hk⟩

end PartiteTransversal

section ProperSunflowerFinset

variable {α : Type*} [DecidableEq α]

/-- On `Finset α`, `𝒮` is a proper sunflower with core `C` if and only if it is a sunflower with
core `C` and every petal `A \ C` is nonempty. -/
theorem isProperSunflowerWithCore_iff_sdiff_nonempty {C : Finset α} {𝒮 : Finset (Finset α)} :
    Sunflower.IsProperSunflowerWithCore C (𝒮 : Set (Finset α)) ↔
      Sunflower.IsSunflowerWithCore C (𝒮 : Set (Finset α)) ∧ ∀ A ∈ 𝒮, (A \ C).Nonempty := by
  rw [Sunflower.isProperSunflowerWithCore_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ?_
  rw [bot_eq_empty, ne_empty_iff_nonempty]

/-- For a `k`-uniform family `𝒮` with `2 ≤ #𝒮`, any core `C` witnessing `IsSunflowerWithCore`
automatically leaves nonempty petals `A \ C` and therefore witnesses `IsProperSunflowerWithCore`. -/
theorem isProperSunflowerWithCore_of_sized_two_le {k : ℕ} {C : Finset α} {𝒮 : Finset (Finset α)}
    (hsz : (𝒮 : Set (Finset α)).Sized k) (h2 : 2 ≤ #𝒮)
    (hC : Sunflower.IsSunflowerWithCore C (𝒮 : Set (Finset α))) :
    Sunflower.IsProperSunflowerWithCore C (𝒮 : Set (Finset α)) := by
  rw [isProperSunflowerWithCore_iff_sdiff_nonempty]
  refine ⟨hC, fun A hA ↦ ?_⟩
  obtain ⟨A₁, hA₁, A₂, hA₂, h12⟩ := one_lt_card.mp (by omega : 1 < #𝒮)
  obtain ⟨B, hB, hAB⟩ : ∃ B ∈ 𝒮, B ≠ A := by
    by_cases hAA₁ : A = A₁
    · exact ⟨A₂, hA₂, hAA₁ ▸ h12.symm⟩
    · exact ⟨A₁, hA₁, Ne.symm hAA₁⟩
  have hcap : A ∩ B = C := Sunflower.isSunflowerWithCore_iff.mp hC hA hB hAB.symm
  rw [← ne_empty_iff_nonempty]
  intro hemp
  have hAC : A ⊆ C := sdiff_eq_empty_iff_subset.mp hemp
  have hAB_sub : A ⊆ B := hAC.trans (hcap ▸ inter_subset_right)
  have hcard : #B ≤ #A := by rw [hsz hA, hsz hB]
  exact hAB (eq_of_subset_of_card_le hAB_sub hcard).symm

/-- For a `k`-uniform family `𝒮` with `1 ≤ k`, being a proper sunflower is equivalent to being a
sunflower. -/
theorem isProperSunflower_iff_isSunflower_of_sized {k : ℕ} (hk : 1 ≤ k) {𝒮 : Finset (Finset α)}
    (hsz : (𝒮 : Set (Finset α)).Sized k) :
    Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) ↔
      Sunflower.IsSunflower (𝒮 : Set (Finset α)) := by
  refine ⟨fun h ↦ Sunflower.IsProperSunflower.isSunflower h, fun hsun ↦ ?_⟩
  obtain ⟨C, hC⟩ := Sunflower.isSunflower_iff.mp hsun
  have hC' : Sunflower.IsSunflowerWithCore C (𝒮 : Set (Finset α)) :=
    Sunflower.isSunflowerWithCore_iff.mpr hC
  rcases Nat.lt_trichotomy #𝒮 1 with h0 | h1 | h2
  · have hemp : 𝒮 = ∅ := card_eq_zero.mp (by omega)
    subst hemp
    simp
  · obtain ⟨A, rfl⟩ := card_eq_one.mp h1
    have hAne : A ≠ ∅ := by
      rw [ne_empty_iff_nonempty, ← card_pos, hsz (mem_singleton_self A)]
      omega
    rw [coe_singleton, Sunflower.isProperSunflower_singleton]
    exact hAne
  · exact ⟨C, isProperSunflowerWithCore_of_sized_two_le hsz (by omega) hC'⟩

/-- Any pairwise disjoint family `𝒮 : Finset (Finset α)` with `∅ ∉ 𝒮` is a proper sunflower. -/
theorem pairwiseDisjoint_isProperSunflower {𝒮 : Finset (Finset α)}
    (h𝒮 : (𝒮 : Set (Finset α)).PairwiseDisjoint id) (h0 : ∅ ∉ 𝒮) :
    Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) := by
  refine ⟨∅, Sunflower.isProperSunflowerWithCore_bot_iff.mpr ⟨h𝒮, fun A hA hbot ↦ ?_⟩⟩
  rw [bot_eq_empty] at hbot
  exact h0 (hbot ▸ hA)

end ProperSunflowerFinset


end Finset

namespace Sunflower

section PointInsertionAndEmbedding

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Inserting an element `a` avoiding every member of `𝒮'` lifts a proper sunflower with core `C`
to a proper sunflower with core `insert a C`. -/
theorem IsProperSunflowerWithCore.image_insert {a : α} {𝒮' : Finset (Finset α)} {C : Finset α}
    (hC : IsProperSunflowerWithCore C (𝒮' : Set (Finset α))) (ha : ∀ B ∈ 𝒮', a ∉ B) :
    IsProperSunflowerWithCore (insert a C)
      ((𝒮'.image (insert a) : Finset (Finset α)) : Set (Finset α)) := by
  rw [Finset.isProperSunflowerWithCore_iff_sdiff_nonempty]
  refine ⟨hC.1.image_insert, fun A hA ↦ ?_⟩
  obtain ⟨B, hB𝒮', rfl⟩ := _root_.Finset.mem_image.mp hA
  obtain ⟨x, hx⟩ := (Finset.isProperSunflowerWithCore_iff_sdiff_nonempty.mp hC).2 B hB𝒮'
  rw [_root_.Finset.mem_sdiff] at hx
  have hxa : x ≠ a := fun h ↦ ha B hB𝒮' (h ▸ hx.1)
  exact ⟨x, _root_.Finset.mem_sdiff.mpr ⟨_root_.Finset.mem_insert_of_mem hx.1,
    fun hmem ↦ (_root_.Finset.mem_insert.mp hmem).elim hxa hx.2⟩⟩

/-- Inserting an element `a` avoiding every member of `𝒮'` preserves the proper sunflower
property. -/
theorem IsProperSunflower.image_insert {a : α} {𝒮' : Finset (Finset α)}
    (h𝒮' : IsProperSunflower (𝒮' : Set (Finset α))) (ha : ∀ B ∈ 𝒮', a ∉ B) :
    IsProperSunflower ((𝒮'.image (insert a) : Finset (Finset α)) : Set (Finset α)) :=
  let ⟨C, hC⟩ := h𝒮'
  ⟨insert a C, hC.image_insert ha⟩

/-- Mapping a proper sunflower with core `C` along an injective embedding `f : α ↪ β` yields a
proper sunflower with core `C.map f`. -/
theorem IsProperSunflowerWithCore.image_map_embedding {𝒮 : Finset (Finset α)} {C : Finset α}
    (hC : IsProperSunflowerWithCore C (𝒮 : Set (Finset α))) (f : α ↪ β) :
    IsProperSunflowerWithCore (C.map f)
      ((𝒮.image (_root_.Finset.map f) : Finset (Finset β)) : Set (Finset β)) := by
  rw [Finset.isProperSunflowerWithCore_iff_sdiff_nonempty]
  refine ⟨Sunflower.isSunflowerWithCore_iff.mpr ?_, fun A' hA' ↦ ?_⟩
  · rw [_root_.Finset.coe_image]
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    have hAB : A ≠ B := fun h ↦ hne (congrArg (_root_.Finset.map f) h)
    change A.map f ∩ B.map f = C.map f
    rw [← _root_.Finset.map_inter, Sunflower.isSunflowerWithCore_iff.mp hC.1 hA hB hAB]
  · obtain ⟨A, hA, rfl⟩ := _root_.Finset.mem_image.mp hA'
    obtain ⟨x, hx⟩ := (Finset.isProperSunflowerWithCore_iff_sdiff_nonempty.mp hC).2 A hA
    rw [← _root_.Finset.map_sdiff]
    exact ⟨f x, _root_.Finset.mem_map_of_mem f hx⟩

/-- Mapping a finite set family along an injective embedding `f : α ↪ β` preserves the proper
sunflower property. -/
theorem IsProperSunflower.image_map_embedding {𝒮 : Finset (Finset α)}
    (h𝒮 : IsProperSunflower (𝒮 : Set (Finset α))) (f : α ↪ β) :
    IsProperSunflower ((𝒮.image (_root_.Finset.map f) : Finset (Finset β)) : Set (Finset β)) :=
  let ⟨C, hC⟩ := h𝒮
  ⟨C.map f, hC.image_map_embedding f⟩

/-- Mapping a finite set family along an injective embedding `f : α ↪ β` preserves and reflects the
proper sunflower property. -/
theorem isProperSunflower_image_map_embedding_iff {𝒮 : Finset (Finset α)} (f : α ↪ β) :
    IsProperSunflower ((𝒮.image (_root_.Finset.map f) : Finset (Finset β)) : Set (Finset β)) ↔
      IsProperSunflower (𝒮 : Set (Finset α)) := by
  refine ⟨?_, fun h𝒮 ↦ Sunflower.IsProperSunflower.image_map_embedding h𝒮 f⟩
  rintro ⟨C', hC'⟩
  let C : Finset α := C'.preimage f f.injective.injOn
  refine ⟨C, Finset.isProperSunflowerWithCore_iff_sdiff_nonempty.mpr
    ⟨Sunflower.isSunflowerWithCore_iff.mpr ?_, fun A hA ↦ ?_⟩⟩
  · intro A hA B hB hAB
    have hcap : A.map f ∩ B.map f = C' := Sunflower.isSunflowerWithCore_iff.mp hC'.1
      (_root_.Finset.mem_coe.mpr (_root_.Finset.mem_image_of_mem _ hA))
      (_root_.Finset.mem_coe.mpr (_root_.Finset.mem_image_of_mem _ hB))
      (fun h ↦ hAB (_root_.Finset.map_injective f h))
    ext x
    simp only [C, Finset.mem_inter, _root_.Finset.mem_preimage]
    rw [← hcap, Finset.mem_inter, _root_.Finset.mem_map' f, _root_.Finset.mem_map' f]
  · obtain ⟨y, hy⟩ := (Finset.isProperSunflowerWithCore_iff_sdiff_nonempty.mp hC').2 (A.map f)
      (_root_.Finset.mem_image_of_mem _ hA)
    rw [_root_.Finset.mem_sdiff, _root_.Finset.mem_map] at hy
    obtain ⟨⟨x, hxA, rfl⟩, hyC'⟩ := hy
    exact ⟨x, _root_.Finset.mem_sdiff.mpr ⟨hxA, fun hxC ↦ hyC' (_root_.Finset.mem_preimage.mp hxC)⟩⟩

end PointInsertionAndEmbedding

section Witnesses

/-- Concrete positive sunflower witness over `Finset ℤ`: the `3`-petal family
`{{0, 1}, {0, 2}, {0, 3}}` is a sunflower with core `{0}`. -/
theorem isSunflowerWithCore_int_petals :
    IsSunflowerWithCore {0} (({({0, 1} : Finset ℤ), {0, 2}, {0,
      3}} : Finset (Finset ℤ)) : Set (Finset ℤ)) := by
  rintro A hA B hB hAB
  simp only [_root_.Finset.coe_insert, _root_.Finset.coe_singleton, _root_.Set.mem_insert_iff,
    _root_.Set.mem_singleton_iff] at hA hB
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
  · exact absurd rfl hAB
  · decide
  · decide
  · decide
  · exact absurd rfl hAB
  · decide
  · decide
  · decide
  · exact absurd rfl hAB

/-- Concrete negative `IsSunflowerWithCore` witness over `Finset ℤ`: the `3`-petal family
`{{0, 1}, {0, 2}, {0, 3}}` (whose true core is `{0}`) is *not* a sunflower with core `∅`. -/
theorem not_isSunflowerWithCore_empty_int_petals :
    ¬ IsSunflowerWithCore ∅ (({({0, 1} : Finset ℤ), {0, 2}, {0,
      3}} : Finset (Finset ℤ)) : Set (Finset ℤ)) := by
  intro h
  have hcap : ({0, 1} : Finset ℤ) ∩ {0, 2} = ∅ := h (by simp) (by simp) (by decide)
  exact absurd hcap (by decide)

/-- Non-vacuity witness on the `[Nontrivial]` carrier `Finset ℤ`: there exists a nontrivial family
of finite subsets of `ℤ` that is a sunflower with core `{0}`. -/
theorem exists_nontrivial_finset_int_isSunflower :
    ∃ (𝒮 : Set (Finset ℤ)) (c : Finset ℤ),
      Nontrivial (Finset ℤ) ∧ 𝒮.Nontrivial ∧ IsSunflowerWithCore c 𝒮 ∧ IsSunflower 𝒮 := by
  refine ⟨(({({0, 1} : Finset ℤ), {0, 2}, {0, 3}} : Finset (Finset ℤ)) : Set (Finset ℤ)), {0},
    ⟨∅, {0}, by decide⟩, ⟨{0, 1}, by simp, {0, 2}, by simp, by decide⟩,
    Sunflower.isSunflowerWithCore_int_petals, ⟨{0}, Sunflower.isSunflowerWithCore_int_petals⟩⟩

/-- Concrete negative sunflower witness over `Finset ℤ`: the `2`-uniform triangle family
`{{0, 1}, {1, 2}, {0, 3}}` is *not* a sunflower because `{0, 1} ∩ {1, 2} = {1}` whereas
`{0, 1} ∩ {0, 3} = {0}`. -/
theorem not_isSunflower_int_triangle :
    ¬ IsSunflower (({({0, 1} : Finset ℤ), {1, 2}, {0,
      3}} : Finset (Finset ℤ)) : Set (Finset ℤ)) := by
  rintro ⟨c, hc⟩
  have h₁ : ({0, 1} : Finset ℤ) ∩ {1, 2} = c :=
    hc (by simp) (by simp) (by decide)
  have h₂ : ({0, 1} : Finset ℤ) ∩ {0, 3} = c :=
    hc (by simp) (by simp) (by decide)
  have hneq : (({0, 1} : Finset ℤ) ∩ {1, 2}) ≠ ({0, 1} : Finset ℤ) ∩ {0, 3} := by decide
  exact hneq (h₁.trans h₂.symm)

/-- Non-tautology witness on the `[Nontrivial]` carrier `Finset ℤ`: there exists a nontrivial
family of finite subsets of `ℤ` that is not a sunflower. -/
theorem exists_nontrivial_finset_int_not_isSunflower :
    ∃ 𝒮 : Set (Finset ℤ), Nontrivial (Finset ℤ) ∧ 𝒮.Nontrivial ∧ ¬ IsSunflower 𝒮 :=
  ⟨(({({0, 1} : Finset ℤ), {1, 2}, {0, 3}} : Finset (Finset ℤ)) : Set (Finset ℤ)),
    ⟨∅, {0}, by decide⟩, ⟨{0, 1}, by simp, {1, 2}, by simp, by decide⟩,
    Sunflower.not_isSunflower_int_triangle⟩

end Witnesses

end Sunflower

namespace Finset

open _root_.Finset

section SunflowerNum

variable {α : Type*} [DecidableEq α]

/-- The sunflower number `s(ℱ)` of a finite set family `ℱ`: the maximum cardinality of a proper
sunflower subfamily `𝒮 ⊆ ℱ`. -/
noncomputable def sunflowerNum (ℱ : Finset (Finset α)) : ℕ :=
  sSup {m : ℕ | ∃ 𝒮 ⊆ ℱ, Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) ∧ #𝒮 = m}

/-- Definitional equality unfolding `Finset.sunflowerNum`. -/
theorem sunflowerNum_def (ℱ : Finset (Finset α)) :
    sunflowerNum ℱ =
      sSup {m : ℕ | ∃ 𝒮 ⊆ ℱ, Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) ∧ #𝒮 = m} := by
  rfl

private lemma sunflowerNum_set_bddAbove (ℱ : Finset (Finset α)) :
    BddAbove {m : ℕ | ∃ 𝒮 ⊆ ℱ, Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) ∧ #𝒮 = m} :=
  ⟨#ℱ, by rintro _ ⟨_, h𝒮ℱ, _, rfl⟩; exact card_le_card h𝒮ℱ⟩

private lemma sunflowerNum_set_nonempty (ℱ : Finset (Finset α)) :
    {m : ℕ | ∃ 𝒮 ⊆ ℱ, Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) ∧ #𝒮 = m}.Nonempty :=
  ⟨0, ∅, empty_subset ℱ, by simp, card_empty⟩

/-- Every proper sunflower `𝒮 ⊆ ℱ` has cardinality at most `sunflowerNum ℱ`. -/
theorem le_sunflowerNum_of_isProperSunflower {𝒮 ℱ : Finset (Finset α)} (h𝒮ℱ : 𝒮 ⊆ ℱ)
    (h𝒮 : Sunflower.IsProperSunflower (𝒮 : Set (Finset α))) : #𝒮 ≤ sunflowerNum ℱ :=
  le_csSup (sunflowerNum_set_bddAbove ℱ) ⟨𝒮, h𝒮ℱ, h𝒮, rfl⟩

/-- Characterization of `sunflowerNum ℱ ≤ s`: every proper sunflower `𝒮 ⊆ ℱ` has cardinality at
most `s`. -/
theorem sunflowerNum_le_iff {ℱ : Finset (Finset α)} {s : ℕ} :
    sunflowerNum ℱ ≤ s ↔
      ∀ 𝒮 ⊆ ℱ, Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) → #𝒮 ≤ s := by
  refine ⟨fun h 𝒮 h𝒮ℱ h𝒮 ↦ (le_sunflowerNum_of_isProperSunflower h𝒮ℱ h𝒮).trans h, fun h ↦ ?_⟩
  refine csSup_le (sunflowerNum_set_nonempty ℱ) ?_
  rintro m ⟨𝒮, h𝒮ℱ, h𝒮, rfl⟩
  exact h 𝒮 h𝒮ℱ h𝒮

/-- There exists a proper sunflower `𝒮 ⊆ ℱ` attaining `#𝒮 = sunflowerNum ℱ`. -/
theorem exists_isProperSunflower_card_eq_sunflowerNum (ℱ : Finset (Finset α)) :
    ∃ 𝒮 ⊆ ℱ, Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) ∧ #𝒮 = sunflowerNum ℱ :=
  Nat.sSup_mem (sunflowerNum_set_nonempty ℱ) (sunflowerNum_set_bddAbove ℱ)

/-- The sunflower number of `ℱ` is at most `#ℱ`. -/
theorem sunflowerNum_le_card (ℱ : Finset (Finset α)) : sunflowerNum ℱ ≤ #ℱ :=
  sunflowerNum_le_iff.mpr fun _ h𝒮ℱ _ ↦ card_le_card h𝒮ℱ

/-- The sunflower number of the empty family is `0`. -/
@[simp]
theorem sunflowerNum_empty : sunflowerNum (∅ : Finset (Finset α)) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using sunflowerNum_le_card (∅ : Finset (Finset α)))

/-- The sunflower number of `{∅}` is `0` because `∅` cannot belong to any proper sunflower. -/
@[simp]
theorem sunflowerNum_singleton_empty : sunflowerNum ({∅} : Finset (Finset α)) = 0 := by
  refine Nat.eq_zero_of_le_zero (sunflowerNum_le_iff.mpr fun 𝒮 h𝒮sub h𝒮 ↦ ?_)
  have hemp : 𝒮 = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
    have hA0 : A = ∅ := mem_singleton.mp (h𝒮sub hA)
    exact h𝒮.ne_bot_of_mem hA hA0
  simp [hemp]

/-- The sunflower number of a singleton family `{A}` with `A.Nonempty` is `1`. -/
theorem sunflowerNum_singleton_of_nonempty {A : Finset α} (hA : A.Nonempty) :
    sunflowerNum ({A} : Finset (Finset α)) = 1 := by
  refine le_antisymm ?_ ?_
  · exact (sunflowerNum_le_card {A}).trans_eq (card_singleton A)
  · have hprop : Sunflower.IsProperSunflower (({A} : Finset (Finset α)) : Set (Finset α)) := by
      rw [coe_singleton, Sunflower.isProperSunflower_singleton]
      exact ne_empty_iff_nonempty.mpr hA
    simpa using le_sunflowerNum_of_isProperSunflower Subset.rfl hprop

/-- Monotonicity of `Finset.sunflowerNum` under family inclusion. -/
theorem sunflowerNum_mono {ℱ 𝒢 : Finset (Finset α)} (hℱ𝒢 : ℱ ⊆ 𝒢) :
    sunflowerNum ℱ ≤ sunflowerNum 𝒢 :=
  sunflowerNum_le_iff.mpr fun _ h𝒮ℱ h𝒮 ↦ le_sunflowerNum_of_isProperSunflower (h𝒮ℱ.trans hℱ𝒢) h𝒮

/-- Mapping a family along an injective embedding `f : α ↪ β` preserves `Finset.sunflowerNum`. -/
theorem sunflowerNum_image_embedding {β : Type*} [DecidableEq β] (f : α ↪ β)
    (ℱ : Finset (Finset α)) :
    sunflowerNum (ℱ.image (_root_.Finset.map f)) = sunflowerNum ℱ := by
  refine le_antisymm ?_ ?_
  · rw [sunflowerNum_le_iff]
    intro 𝒮' h𝒮'sub h𝒮'
    let 𝒮 : Finset (Finset α) := ℱ.filter fun A ↦ A.map f ∈ 𝒮'
    have h𝒮_img : 𝒮.image (_root_.Finset.map f) = 𝒮' := by
      ext B
      simp only [𝒮, mem_image, mem_filter]
      refine ⟨fun ⟨_, ⟨_, hB⟩, hEq⟩ ↦ hEq ▸ hB, fun hB ↦ ?_⟩
      obtain ⟨A, hA, rfl⟩ := mem_image.mp (h𝒮'sub hB)
      exact ⟨A, ⟨hA, hB⟩, rfl⟩
    have h𝒮_prop : Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) :=
      (Sunflower.isProperSunflower_image_map_embedding_iff f).mp (h𝒮_img.symm ▸ h𝒮')
    calc #𝒮' = #(𝒮.image (_root_.Finset.map f)) := by rw [h𝒮_img]
      _ = #𝒮 := card_image_of_injective 𝒮 (map_injective f)
      _ ≤ sunflowerNum ℱ := le_sunflowerNum_of_isProperSunflower (filter_subset _ ℱ) h𝒮_prop
  · rw [sunflowerNum_le_iff]
    intro 𝒮 h𝒮ℱ h𝒮
    calc #𝒮 = #(𝒮.image (_root_.Finset.map f)) := (card_image_of_injective 𝒮 (map_injective f)).symm
      _ ≤ sunflowerNum (ℱ.image (_root_.Finset.map f)) :=
        le_sunflowerNum_of_isProperSunflower (image_subset_image h𝒮ℱ)
          (Sunflower.IsProperSunflower.image_map_embedding h𝒮 f)

/-- Equivalence invariance of `Finset.sunflowerNum`. -/
theorem sunflowerNum_image_equiv {β : Type*} [DecidableEq β] (e : α ≃ β)
    (ℱ : Finset (Finset α)) :
    sunflowerNum (ℱ.image (_root_.Finset.map e.toEmbedding)) = sunflowerNum ℱ :=
  sunflowerNum_image_embedding e.toEmbedding ℱ


/-- When `∅ ∉ ℱ`, the matching number `setMatchingNum ℱ` is at most `sunflowerNum ℱ`. -/
theorem setMatchingNum_le_sunflowerNum {ℱ : Finset (Finset α)} (h0 : ∅ ∉ ℱ) :
    setMatchingNum ℱ ≤ sunflowerNum ℱ := by
  obtain ⟨M, hM, hcard⟩ := exists_isSetMatching_card_eq_setMatchingNum ℱ
  have hM0 : ∅ ∉ M := fun h ↦ h0 (hM.1 h)
  have hMprop : Sunflower.IsProperSunflower (M : Set (Finset α)) :=
    pairwiseDisjoint_isProperSunflower hM.2 hM0
  exact hcard ▸ le_sunflowerNum_of_isProperSunflower hM.1 hMprop

/-- For any `k`-uniform family `ℱ` with `1 ≤ k`, `setMatchingNum ℱ ≤ sunflowerNum ℱ`. -/
theorem setMatchingNum_le_sunflowerNum_of_sized {k : ℕ} (hk : 1 ≤ k) {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) : setMatchingNum ℱ ≤ sunflowerNum ℱ := by
  refine setMatchingNum_le_sunflowerNum fun h0 ↦ ?_
  have hc := hsz h0
  rw [card_empty] at hc
  omega


end SunflowerNum

/-! ### 3. The Shadow–Sunflower Inequality -/

section ShadowSunflower

variable {α : Type*} [DecidableEq α]

/-- **Shadow–Sunflower Inequality**: for any `k`-uniform finite set family `ℱ`,
`k * #ℱ ≤ sunflowerNum ℱ * #(∂ ℱ)`. -/
theorem mul_card_le_sunflowerNum_mul_card_shadow {k : ℕ} {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) :
    k * #ℱ ≤ sunflowerNum ℱ * #(∂ ℱ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hdeg_A : ∀ A ∈ ℱ, #{B ∈ ∂ ℱ | B ⊆ A} = k := fun A hA ↦ by
      have heq : {B ∈ ∂ ℱ | B ⊆ A} = A.image (A.erase ·) := by
        ext B
        simp only [mem_filter, mem_image]
        refine ⟨fun ⟨hBshad, hBA⟩ ↦ ?_, ?_⟩
        · have hBcard : #B = k - 1 := hsz.shadow hBshad
          have hsdiff : #(A \ B) = 1 := by
            rw [card_sdiff_of_subset hBA, hsz hA, hBcard]
            omega
          obtain ⟨x, hx⟩ := card_eq_one.mp hsdiff
          have hxA : x ∈ A := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
          refine ⟨x, hxA, ?_⟩
          ext y
          simp only [mem_erase]
          refine ⟨fun ⟨hyx, hyA⟩ ↦ ?_, fun hyB ↦ ⟨fun h ↦ ?_, hBA hyB⟩⟩
          · by_contra hyB
            have hy_mem : y ∈ A \ B := mem_sdiff.mpr ⟨hyA, hyB⟩
            rw [hx, mem_singleton] at hy_mem
            exact hyx hy_mem
          · have hmem : x ∈ A \ B := hx ▸ mem_singleton_self x
            exact (mem_sdiff.mp hmem).2 (h ▸ hyB)
        · rintro ⟨x, hxA, rfl⟩
          exact ⟨erase_mem_shadow hA hxA, erase_subset x A⟩
      rw [heq, card_image_of_injOn A.erase_injOn, hsz hA]
    have hdeg_B : ∀ B ∈ ∂ ℱ, #{A ∈ ℱ | B ⊆ A} ≤ sunflowerNum ℱ := fun B hB ↦ by
      let 𝒮 : Finset (Finset α) := {A ∈ ℱ | B ⊆ A}
      have hBcard : #B = k - 1 := hsz.shadow hB
      have h𝒮_prop : Sunflower.IsProperSunflowerWithCore B (𝒮 : Set (Finset α)) := by
        rw [isProperSunflowerWithCore_iff_sdiff_nonempty]
        refine ⟨Sunflower.isSunflowerWithCore_iff.mpr fun A₁ hA₁ A₂ hA₂ h12 ↦ ?_, fun A hA ↦ ?_⟩
        · obtain ⟨hA₁ℱ, hBA₁⟩ := mem_filter.mp (mem_coe.mp hA₁)
          obtain ⟨hA₂ℱ, hBA₂⟩ := mem_filter.mp (mem_coe.mp hA₂)
          change A₁ ∩ A₂ = B
          refine Subset.antisymm (fun x hx ↦ ?_) (subset_inter hBA₁ hBA₂)
          by_contra hxB
          obtain ⟨hx₁, hx₂⟩ := mem_inter.mp hx
          have h1_sub : insert x B ⊆ A₁ := insert_subset hx₁ hBA₁
          have h2_sub : insert x B ⊆ A₂ := insert_subset hx₂ hBA₂
          have hins_card : #(insert x B) = k := by
            rw [card_insert_of_notMem hxB, hBcard]
            omega
          have h1_eq : insert x B = A₁ :=
            eq_of_subset_of_card_le h1_sub (by rw [hins_card, hsz hA₁ℱ])
          have h2_eq : insert x B = A₂ :=
            eq_of_subset_of_card_le h2_sub (by rw [hins_card, hsz hA₂ℱ])
          exact h12 (h1_eq.symm.trans h2_eq)
        · obtain ⟨hAℱ, hBA⟩ := mem_filter.mp hA
          rw [← card_pos, card_sdiff_of_subset hBA, hsz hAℱ, hBcard]
          omega
      exact le_sunflowerNum_of_isProperSunflower (filter_subset _ ℱ) ⟨B, h𝒮_prop⟩
    have hdbl : ∑ A ∈ ℱ, #{B ∈ ∂ ℱ | B ⊆ A} = ∑ B ∈ ∂ ℱ, #{A ∈ ℱ | B ⊆ A} := by
      simp only [card_filter]
      exact sum_comm
    calc k * #ℱ
        = ∑ _A ∈ ℱ, k := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ = ∑ A ∈ ℱ, #{B ∈ ∂ ℱ | B ⊆ A} := sum_congr rfl fun A hA ↦ (hdeg_A A hA).symm
      _ = ∑ B ∈ ∂ ℱ, #{A ∈ ℱ | B ⊆ A} := hdbl
      _ ≤ ∑ _B ∈ ∂ ℱ, sunflowerNum ℱ := sum_le_sum hdeg_B
      _ = sunflowerNum ℱ * #(∂ ℱ) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

/-- Real-valued **Shadow–Sunflower Inequality**: for `1 ≤ k` and a `k`-uniform finite set family
`ℱ`, `(#ℱ : ℝ) ≤ (sunflowerNum ℱ : ℝ) / k * #(∂ ℱ)`. -/
theorem card_le_sunflowerNum_div_mul_card_shadow {k : ℕ} (hk : 1 ≤ k) {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) :
    (#ℱ : ℝ) ≤ (sunflowerNum ℱ : ℝ) / (k : ℝ) * (#(∂ ℱ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmul : (k : ℝ) * (#ℱ : ℝ) ≤ (sunflowerNum ℱ : ℝ) * (#(∂ ℱ) : ℝ) := by
    exact_mod_cast mul_card_le_sunflowerNum_mul_card_shadow hsz
  rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos, mul_comm _ (k : ℝ)]
  exact hmul

end ShadowSunflower

end Finset

end PaperLib

end
