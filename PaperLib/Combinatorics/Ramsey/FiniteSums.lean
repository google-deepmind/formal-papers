module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Lattice.Indexed

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Combinatorics.Hindman
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Lattice.Order

/-!
# Finite-Sums Sets and Hindman Solutions

This module develops the set-based finite-sums operator $\mathrm{FS}(H)$ and bounded-length
finite-sums operator $\mathrm{FS}_{\le k}(H)$ for subsets $H$ of an additive commutative monoid
$M$, introduces monochromatic infinite solution sets (`Combinatorics.IsHindmanSolution` and
`Combinatorics.IsRestrictedHindmanSolution`) for colorings $c : M \to \kappa$, and proves
Hindman's Finite Sums Theorem on $\mathbb{N}$ together with infinite-palette sharpness results
under standard Lean axioms.

## Main declarations

- `Set.finiteSums`: the set $\mathrm{FS}(H)$ of sums $\sum_{y \in F} y$ over nonempty finite
  subsets $F \subseteq H$, with membership, singleton/pair/triple sum, disjoint-union sum,
  monotonicity, and positivity lemmas.
- `Set.finiteSumsLe`: the bounded-cardinality finite-sums set $\mathrm{FS}_{\le k}(H)$ of sums
  over nonempty finite subsets $F \subseteq H$ with $|F| \le k$, satisfying
  $\mathrm{FS}_{\le 0}(H) = \emptyset$, $\mathrm{FS}_{\le 1}(H) = H$, and
  $\bigcup_{k \in \mathbb{N}} \mathrm{FS}_{\le k}(H) = \mathrm{FS}(H)$.
- `Combinatorics.IsHindmanSolution`, `Combinatorics.IsRestrictedHindmanSolution`: predicates
  asserting that $H \subseteq M$ is infinite and $c$ is constant on $\mathrm{FS}(H)$ (or on
  $\mathrm{FS}_{\le k}(H)$), with subset, color-map, equivalence, and product-coloring closure
  properties.
- `Combinatorics.exists_isHindmanSolution_pos`, `Combinatorics.exists_isHindmanSolution`,
  `Combinatorics.exists_isHindmanSolution_fin`,
  `Combinatorics.exists_isRestrictedHindmanSolution`,
  `Combinatorics.exists_isRestrictedHindmanSolution_fin`: Hindman's theorem producing an infinite
  subset $H \subseteq \mathbb{N} \setminus \{0\}$ with monochromatic $\mathrm{FS}(H)$ for every
  finite coloring of $\mathbb{N}$.
- `Combinatorics.not_exists_isHindmanSolution_id`,
  `Combinatorics.not_exists_isRestrictedHindmanSolution_id`: sharpness of finiteness of the color
  set $\kappa$, refuting monochromatic solutions for the identity coloring on $\mathbb{N}$.

## References

* Yuke Liao, *A recursive coloring function without $\Pi_3^0$ solution for Hindman theorem*,
  arXiv:2206.06859 (2022) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Finite-sums sets and bounded-length finite-sums sets -/

namespace Set

section AddCommMonoid

variable {M : Type*} [AddCommMonoid M]

/-- The set $\mathrm{FS}(H)$ of all sums $\sum_{y \in F} y$ over nonempty finite subsets
$F \subseteq H$ of an additive commutative monoid $M$. -/
def finiteSums (H : Set M) : Set M :=
  {x : M | ∃ F : Finset M, (F : Set M) ⊆ H ∧ F.Nonempty ∧ ∑ y ∈ F, y = x}

/-- Explicit set-comprehension characterization of `Set.finiteSums`. -/
theorem finiteSums_def (H : Set M) :
    H.finiteSums = {x : M | ∃ F : Finset M, (F : Set M) ⊆ H ∧ F.Nonempty ∧ ∑ y ∈ F, y = x} := by
  rfl

/-- Membership in `H.finiteSums` holds if and only if the element is the sum of a nonempty finite
subset of `H`. -/
@[simp, grind =]
theorem mem_finiteSums_iff {H : Set M} {x : M} :
    x ∈ H.finiteSums ↔ ∃ F : Finset M, (F : Set M) ⊆ H ∧ F.Nonempty ∧ ∑ y ∈ F, y = x := by
  rfl

/-- Every element of `H` belongs to `H.finiteSums` via its singleton subset. -/
theorem mem_finiteSums_of_mem {H : Set M} {x : M} (hx : x ∈ H) : x ∈ H.finiteSums :=
  ⟨{x}, by simpa using hx, Finset.singleton_nonempty x, Finset.sum_singleton _ _⟩

/-- Every subset `H` is contained in its finite-sums set `H.finiteSums`. -/
theorem subset_finiteSums (H : Set M) : H ⊆ H.finiteSums :=
  fun _ hx ↦ mem_finiteSums_of_mem hx

/-- The sum of two distinct elements of `H` belongs to `H.finiteSums`. -/
theorem add_mem_finiteSums {H : Set M} {x y : M} (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y) :
    x + y ∈ H.finiteSums := by
  classical
  refine ⟨{x, y}, ?_, Finset.insert_nonempty x {y}, Finset.sum_pair hxy⟩
  intro z hz
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl <;> assumption

/-- The sum of three pairwise distinct elements of `H` belongs to `H.finiteSums`. -/
theorem add_three_mem_finiteSums {H : Set M} {x y z : M} (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : x + y + z ∈ H.finiteSums := by
  classical
  refine ⟨{x, y, z}, ?_, Finset.insert_nonempty x {y, z}, ?_⟩
  · intro w hw
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · have hx_notMem : x ∉ ({y, z} : Finset M) := by
      simp [hxy, hxz]
    rw [Finset.sum_insert hx_notMem, Finset.sum_pair hyz, add_assoc]

/-- The sum over two disjoint finite subsets of `H`, at least one of which is nonempty, belongs to
`H.finiteSums`. -/
theorem add_mem_finiteSums_of_disjoint {H : Set M} {F₁ F₂ : Finset M}
    (h₁ : (F₁ : Set M) ⊆ H) (h₂ : (F₂ : Set M) ⊆ H) (hne : F₁.Nonempty ∨ F₂.Nonempty)
    (hd : Disjoint F₁ F₂) : (∑ x ∈ F₁, x) + (∑ x ∈ F₂, x) ∈ H.finiteSums := by
  classical
  refine ⟨F₁ ∪ F₂, ?_, ?_, Finset.sum_union hd⟩
  · rw [Finset.coe_union]
    exact union_subset h₁ h₂
  · rcases hne with hne₁ | hne₂
    · exact hne₁.mono Finset.subset_union_left
    · exact hne₂.mono Finset.subset_union_right

/-- The finite-sums operator `Set.finiteSums` is monotone with respect to set inclusion. -/
theorem finiteSums_mono {H₁ H₂ : Set M} (h : H₁ ⊆ H₂) : H₁.finiteSums ⊆ H₂.finiteSums := by
  rintro x ⟨F, hF, hne, rfl⟩
  exact ⟨F, hF.trans h, hne, rfl⟩

/-- The finite-sums set of the empty set is empty. -/
@[simp]
theorem finiteSums_empty : (∅ : Set M).finiteSums = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨F, hF, hne, -⟩ := hx
  rw [subset_empty_iff, Finset.coe_eq_empty] at hF
  exact Finset.not_nonempty_empty (hF ▸ hne)

/-- The finite-sums set of a singleton `{x}` is `{x}`. -/
@[simp]
theorem finiteSums_singleton (x : M) : ({x} : Set M).finiteSums = {x} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_finiteSums_of_mem (mem_singleton x)))
  rintro y ⟨F, hF, ⟨a, ha⟩, rfl⟩
  have hax : a = x := mem_singleton_iff.mp (hF ha)
  have hFx : F = {x} := by
    ext z
    constructor
    · exact fun hz ↦ Finset.mem_singleton.mpr (mem_singleton_iff.mp (hF hz))
    · rintro hz
      rw [Finset.mem_singleton.mp hz, ← hax]
      exact ha
  rw [hFx, Finset.sum_singleton]
  exact mem_singleton x

/-- If `H` is nonempty, then `H.finiteSums` is nonempty. -/
theorem Nonempty.finiteSums {H : Set M} (h : H.Nonempty) : H.finiteSums.Nonempty :=
  h.mono (subset_finiteSums H)

/-- The set $\mathrm{FS}_{\le k}(H)$ of sums $\sum_{y \in F} y$ over nonempty finite subsets
$F \subseteq H$ of cardinality at most $k$. -/
def finiteSumsLe (k : ℕ) (H : Set M) : Set M :=
  {x : M | ∃ F : Finset M, (F : Set M) ⊆ H ∧ F.card ≤ k ∧ F.Nonempty ∧ ∑ y ∈ F, y = x}

/-- Explicit set-comprehension characterization of `Set.finiteSumsLe`. -/
theorem finiteSumsLe_def (k : ℕ) (H : Set M) :
    H.finiteSumsLe k =
      {x : M | ∃ F : Finset M, (F : Set M) ⊆ H ∧ F.card ≤ k ∧ F.Nonempty ∧ ∑ y ∈ F, y = x} := by
  rfl

/-- Membership in `H.finiteSumsLe k` holds if and only if the element is the sum of a nonempty
finite subset of `H` with at most `k` elements. -/
@[simp, grind =]
theorem mem_finiteSumsLe_iff {k : ℕ} {H : Set M} {x : M} :
    x ∈ H.finiteSumsLe k ↔
      ∃ F : Finset M, (F : Set M) ⊆ H ∧ F.card ≤ k ∧ F.Nonempty ∧ ∑ y ∈ F, y = x := by
  rfl

/-- No nonempty subset has cardinality at most `0`, so `H.finiteSumsLe 0 = ∅`. -/
@[simp]
theorem finiteSumsLe_zero (H : Set M) : H.finiteSumsLe 0 = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨F, -, hcard, hne, -⟩ := hx
  exact Finset.not_nonempty_empty (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard) ▸ hne)

/-- Nonempty subsets of cardinality at most `1` are singletons, so `H.finiteSumsLe 1 = H`. -/
@[simp]
theorem finiteSumsLe_one (H : Set M) : H.finiteSumsLe 1 = H := by
  ext x
  constructor
  · rintro ⟨F, hF, hcard, hne, rfl⟩
    have hcard1 : F.card = 1 := Nat.le_antisymm hcard (Finset.card_pos.mpr hne)
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
    rw [Finset.sum_singleton]
    exact hF (Finset.mem_singleton_self a)
  · intro hx
    exact ⟨{x}, by simpa using hx, by simp, Finset.singleton_nonempty x, Finset.sum_singleton _ _⟩

/-- The bounded finite-sums set of the empty set is empty for every bound `k`. -/
@[simp]
theorem finiteSumsLe_empty (k : ℕ) : (∅ : Set M).finiteSumsLe k = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨F, hF, -, hne, -⟩ := hx
  rw [subset_empty_iff, Finset.coe_eq_empty] at hF
  exact Finset.not_nonempty_empty (hF ▸ hne)

/-- Any element of `H` belongs to `H.finiteSumsLe k` whenever `1 ≤ k`. -/
theorem mem_finiteSumsLe_of_mem {k : ℕ} {H : Set M} {x : M} (hk : 1 ≤ k) (hx : x ∈ H) :
    x ∈ H.finiteSumsLe k :=
  ⟨{x}, by simpa using hx, by simpa using hk, Finset.singleton_nonempty x,
    Finset.sum_singleton _ _⟩

/-- The sum of two distinct elements of `H` belongs to `H.finiteSumsLe k` whenever `2 ≤ k`. -/
theorem add_mem_finiteSumsLe {k : ℕ} {H : Set M} {x y : M} (hk : 2 ≤ k) (hx : x ∈ H) (hy : y ∈ H)
    (hxy : x ≠ y) : x + y ∈ H.finiteSumsLe k := by
  classical
  refine ⟨{x, y}, ?_, ?_, Finset.insert_nonempty x {y}, Finset.sum_pair hxy⟩
  · intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption
  · rw [Finset.card_pair hxy]
    exact hk

/-- The sum of three pairwise distinct elements of `H` belongs to `H.finiteSumsLe k` whenever
`3 ≤ k`. -/
theorem add_three_mem_finiteSumsLe {k : ℕ} {H : Set M} {x y z : M} (hk : 3 ≤ k) (hx : x ∈ H)
    (hy : y ∈ H) (hz : z ∈ H) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x + y + z ∈ H.finiteSumsLe k := by
  classical
  have hx_notMem : x ∉ ({y, z} : Finset M) := by simp [hxy, hxz]
  refine ⟨{x, y, z}, ?_, ?_, Finset.insert_nonempty x {y, z}, ?_⟩
  · intro w hw
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem hx_notMem, Finset.card_pair hyz]
    exact hk
  · rw [Finset.sum_insert hx_notMem, Finset.sum_pair hyz, add_assoc]

/-- `Set.finiteSumsLe k` is monotone in the underlying set `H`. -/
theorem finiteSumsLe_mono_set {k : ℕ} {H₁ H₂ : Set M} (h : H₁ ⊆ H₂) :
    H₁.finiteSumsLe k ⊆ H₂.finiteSumsLe k := by
  rintro x ⟨F, hF, hcard, hne, rfl⟩
  exact ⟨F, hF.trans h, hcard, hne, rfl⟩

/-- `Set.finiteSumsLe` is monotone in the cardinality bound `k`. -/
theorem finiteSumsLe_mono_card {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (H : Set M) :
    H.finiteSumsLe k₁ ⊆ H.finiteSumsLe k₂ := by
  rintro x ⟨F, hF, hcard, hne, rfl⟩
  exact ⟨F, hF, hcard.trans hk, hne, rfl⟩

/-- Every bounded finite-sums set `H.finiteSumsLe k` is contained in `H.finiteSums`. -/
theorem finiteSumsLe_subset_finiteSums (k : ℕ) (H : Set M) : H.finiteSumsLe k ⊆ H.finiteSums := by
  rintro x ⟨F, hF, -, hne, rfl⟩
  exact ⟨F, hF, hne, rfl⟩

/-- The union of `H.finiteSumsLe k` over all bounds `k : ℕ` equals `H.finiteSums`. -/
theorem iUnion_finiteSumsLe (H : Set M) : (⋃ k : ℕ, H.finiteSumsLe k) = H.finiteSums := by
  refine Subset.antisymm (iUnion_subset fun k ↦ finiteSumsLe_subset_finiteSums k H) ?_
  rintro x ⟨F, hF, hne, rfl⟩
  exact mem_iUnion.mpr ⟨F.card, F, hF, le_rfl, hne, rfl⟩

end AddCommMonoid

section Nat

/-- Every element of `H.finiteSums` is strictly positive when `H ⊆ ℕ` consists of positive
integers. -/
theorem pos_of_mem_finiteSums {H : Set ℕ} (hpos : ∀ x ∈ H, 0 < x) {s : ℕ}
    (hs : s ∈ H.finiteSums) : 0 < s := by
  obtain ⟨F, hFH, ⟨a, ha⟩, rfl⟩ := hs
  exact lt_of_lt_of_le (hpos a (hFH ha))
    (Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) ha)

/-- Every element of `H.finiteSumsLe k` is strictly positive when `H ⊆ ℕ` consists of positive
integers. -/
theorem pos_of_mem_finiteSumsLe {k : ℕ} {H : Set ℕ} (hpos : ∀ x ∈ H, 0 < x) {s : ℕ}
    (hs : s ∈ H.finiteSumsLe k) : 0 < s :=
  pos_of_mem_finiteSums hpos (finiteSumsLe_subset_finiteSums k H hs)

end Nat

end Set

/-! ### 2. Hindman solutions and restricted Hindman solutions -/

namespace Combinatorics

section General

variable {M κ κ' : Type*} [AddCommMonoid M]

/-- An infinite subset `H ⊆ M` is a Hindman solution for a coloring `c : M → κ` if `c` is constant
on the entire finite-sums set `H.finiteSums`. -/
def IsHindmanSolution (c : M → κ) (H : Set M) : Prop :=
  H.Infinite ∧ ∃ col : κ, ∀ x ∈ H.finiteSums, c x = col

/-- Unfolded definition of `Combinatorics.IsHindmanSolution`. -/
theorem isHindmanSolution_def (c : M → κ) (H : Set M) :
    IsHindmanSolution c H = (H.Infinite ∧ ∃ col : κ, ∀ x ∈ H.finiteSums, c x = col) := by
  rfl

/-- Characterization of `Combinatorics.IsHindmanSolution`. -/
@[simp, grind =]
theorem isHindmanSolution_iff {c : M → κ} {H : Set M} :
    IsHindmanSolution c H ↔ H.Infinite ∧ ∃ col : κ, ∀ x ∈ H.finiteSums, c x = col := by
  rfl

/-- Every Hindman solution is an infinite subset. -/
theorem IsHindmanSolution.infinite {c : M → κ} {H : Set M} (h : IsHindmanSolution c H) :
    H.Infinite :=
  h.1

/-- Passing to an infinite subset whose finite-sums set is contained in `H₂.finiteSums` preserves
`Combinatorics.IsHindmanSolution`. -/
theorem IsHindmanSolution.of_finiteSums_subset {c : M → κ} {H₁ H₂ : Set M}
    (hsub : H₁.finiteSums ⊆ H₂.finiteSums) (hinf : H₁.Infinite) (h : IsHindmanSolution c H₂) :
    IsHindmanSolution c H₁ := by
  obtain ⟨-, col, hcol⟩ := h
  exact ⟨hinf, col, fun x hx ↦ hcol x (hsub hx)⟩

/-- Any infinite subset of a Hindman solution is a Hindman solution for the same coloring. -/
theorem IsHindmanSolution.subset {c : M → κ} {H₁ H₂ : Set M} (hsub : H₁ ⊆ H₂)
    (hinf : H₁.Infinite) (h : IsHindmanSolution c H₂) : IsHindmanSolution c H₁ :=
  h.of_finiteSums_subset (Set.finiteSums_mono hsub) hinf

/-- Post-composing a coloring with an arbitrary map preserves Hindman solutions. -/
theorem IsHindmanSolution.map_color {c : M → κ} {H : Set M} (f : κ → κ')
    (h : IsHindmanSolution c H) : IsHindmanSolution (f ∘ c) H := by
  obtain ⟨hinf, col, hcol⟩ := h
  exact ⟨hinf, f col, fun x hx ↦ congr_arg f (hcol x hx)⟩

/-- Post-composing a coloring with an equivalence preserves and reflects Hindman solutions. -/
theorem isHindmanSolution_comp_equiv {c : M → κ} {H : Set M} (e : κ ≃ κ') :
    IsHindmanSolution (e ∘ c) H ↔ IsHindmanSolution c H := by
  constructor
  · intro h
    have h' := h.map_color e.symm
    have heq : (e.symm ∘ e ∘ c) = c := funext fun x ↦ e.symm_apply_apply (c x)
    rwa [heq] at h'
  · exact fun h ↦ h.map_color e

/-- A subset `H` is a Hindman solution for a product coloring `x ↦ (c₁ x, c₂ x)` if and only if it
is simultaneously a Hindman solution for `c₁` and `c₂`. -/
theorem isHindmanSolution_prod_iff {κ₁ κ₂ : Type*} {c₁ : M → κ₁} {c₂ : M → κ₂} {H : Set M} :
    IsHindmanSolution (fun x ↦ (c₁ x, c₂ x)) H ↔
      IsHindmanSolution c₁ H ∧ IsHindmanSolution c₂ H := by
  constructor
  · intro h
    exact ⟨h.map_color Prod.fst, h.map_color Prod.snd⟩
  · rintro ⟨⟨hinf, col₁, hcol₁⟩, ⟨-, col₂, hcol₂⟩⟩
    exact ⟨hinf, (col₁, col₂), fun x hx ↦ Prod.ext (hcol₁ x hx) (hcol₂ x hx)⟩

/-- Two elements of `H.finiteSums` with distinct colors witness that `H` is not a Hindman
solution. -/
theorem not_isHindmanSolution_of_ne {c : M → κ} {H : Set M} {x y : M} (hx : x ∈ H.finiteSums)
    (hy : y ∈ H.finiteSums) (hne : c x ≠ c y) : ¬ IsHindmanSolution c H := by
  rintro ⟨-, col, hcol⟩
  exact hne ((hcol x hx).trans (hcol y hy).symm)

/-- An infinite subset `H ⊆ M` is a `k`-restricted Hindman solution for a coloring `c : M → κ` if
`c` is constant on `H.finiteSumsLe k`. -/
def IsRestrictedHindmanSolution (k : ℕ) (c : M → κ) (H : Set M) : Prop :=
  H.Infinite ∧ ∃ col : κ, ∀ x ∈ H.finiteSumsLe k, c x = col

/-- Unfolded definition of `Combinatorics.IsRestrictedHindmanSolution`. -/
theorem isRestrictedHindmanSolution_def (k : ℕ) (c : M → κ) (H : Set M) :
    IsRestrictedHindmanSolution k c H =
      (H.Infinite ∧ ∃ col : κ, ∀ x ∈ H.finiteSumsLe k, c x = col) := by
  rfl

/-- Characterization of `Combinatorics.IsRestrictedHindmanSolution`. -/
@[simp, grind =]
theorem isRestrictedHindmanSolution_iff {k : ℕ} {c : M → κ} {H : Set M} :
    IsRestrictedHindmanSolution k c H ↔
      H.Infinite ∧ ∃ col : κ, ∀ x ∈ H.finiteSumsLe k, c x = col := by
  rfl

/-- Every restricted Hindman solution is an infinite subset. -/
theorem IsRestrictedHindmanSolution.infinite {k : ℕ} {c : M → κ} {H : Set M}
    (h : IsRestrictedHindmanSolution k c H) : H.Infinite :=
  h.1

/-- Every full Hindman solution is also a `k`-restricted Hindman solution for every `k : ℕ`. -/
theorem IsHindmanSolution.isRestrictedHindmanSolution {c : M → κ} {H : Set M} (k : ℕ)
    (h : IsHindmanSolution c H) : IsRestrictedHindmanSolution k c H := by
  obtain ⟨hinf, col, hcol⟩ := h
  exact ⟨hinf, col, fun x hx ↦ hcol x (Set.finiteSumsLe_subset_finiteSums k H hx)⟩

/-- Lowering the bound from `k₂` to `k₁ ≤ k₂` preserves restricted Hindman solutions. -/
theorem IsRestrictedHindmanSolution.mono_card {k₁ k₂ : ℕ} {c : M → κ} {H : Set M} (hk : k₁ ≤ k₂)
    (h : IsRestrictedHindmanSolution k₂ c H) : IsRestrictedHindmanSolution k₁ c H := by
  obtain ⟨hinf, col, hcol⟩ := h
  exact ⟨hinf, col, fun x hx ↦ hcol x (Set.finiteSumsLe_mono_card hk H hx)⟩

/-- Passing to an infinite subset preserves `k`-restricted Hindman solutions. -/
theorem IsRestrictedHindmanSolution.subset {k : ℕ} {c : M → κ} {H₁ H₂ : Set M} (hsub : H₁ ⊆ H₂)
    (hinf : H₁.Infinite) (h : IsRestrictedHindmanSolution k c H₂) :
    IsRestrictedHindmanSolution k c H₁ := by
  obtain ⟨-, col, hcol⟩ := h
  exact ⟨hinf, col, fun x hx ↦ hcol x (Set.finiteSumsLe_mono_set hsub hx)⟩

/-- Post-composing a coloring with any map preserves `k`-restricted Hindman solutions. -/
theorem IsRestrictedHindmanSolution.map_color {k : ℕ} {c : M → κ} {H : Set M} (f : κ → κ')
    (h : IsRestrictedHindmanSolution k c H) : IsRestrictedHindmanSolution k (f ∘ c) H := by
  obtain ⟨hinf, col, hcol⟩ := h
  exact ⟨hinf, f col, fun x hx ↦ congr_arg f (hcol x hx)⟩

/-- Post-composing a coloring with an equivalence preserves and reflects `k`-restricted Hindman
solutions. -/
theorem isRestrictedHindmanSolution_comp_equiv {k : ℕ} {c : M → κ} {H : Set M} (e : κ ≃ κ') :
    IsRestrictedHindmanSolution k (e ∘ c) H ↔ IsRestrictedHindmanSolution k c H := by
  constructor
  · intro h
    have h' := h.map_color e.symm
    have heq : (e.symm ∘ e ∘ c) = c := funext fun x ↦ e.symm_apply_apply (c x)
    rwa [heq] at h'
  · exact fun h ↦ h.map_color e

/-- A subset `H` is a `k`-restricted Hindman solution for a product coloring `x ↦ (c₁ x, c₂ x)` if
and only if it is simultaneously a `k`-restricted Hindman solution for `c₁` and `c₂`. -/
theorem isRestrictedHindmanSolution_prod_iff {κ₁ κ₂ : Type*} {k : ℕ} {c₁ : M → κ₁} {c₂ : M → κ₂}
    {H : Set M} :
    IsRestrictedHindmanSolution k (fun x ↦ (c₁ x, c₂ x)) H ↔
      IsRestrictedHindmanSolution k c₁ H ∧ IsRestrictedHindmanSolution k c₂ H := by
  constructor
  · intro h
    exact ⟨h.map_color Prod.fst, h.map_color Prod.snd⟩
  · rintro ⟨⟨hinf, col₁, hcol₁⟩, ⟨-, col₂, hcol₂⟩⟩
    exact ⟨hinf, (col₁, col₂), fun x hx ↦ Prod.ext (hcol₁ x hx) (hcol₂ x hx)⟩

/-- Two elements of `H.finiteSumsLe k` with distinct colors witness that `H` is not a
`k`-restricted Hindman solution. -/
theorem not_isRestrictedHindmanSolution_of_ne {k : ℕ} {c : M → κ} {H : Set M} {x y : M}
    (hx : x ∈ H.finiteSumsLe k) (hy : y ∈ H.finiteSumsLe k) (hne : c x ≠ c y) :
    ¬ IsRestrictedHindmanSolution k c H := by
  rintro ⟨-, col, hcol⟩
  exact hne ((hcol x hx).trans (hcol y hy).symm)

end General

/-! ### 3. Hindman's Finite Sums Theorem on `ℕ` and sharpness -/

/-- Lifting a finite sum in the coerced stream `Subtype.val ∘ b : Stream' ℕ` back to a positive
finite sum in `b : Stream' ℕ+`. -/
private lemma lift_fs_pnat_val {a : Stream' ℕ} {n : ℕ} (h : Hindman.FS a n) :
    ∀ b : Stream' ℕ+, a = Subtype.val ∘ b → ∃ m : ℕ+, m.val = n ∧ Hindman.FS b m := by
  induction h with
  | head a =>
    rintro b rfl
    exact ⟨b.head, rfl, Hindman.FS.head b⟩
  | of_tail a n _ ih =>
    rintro b rfl
    obtain ⟨m, rfl, hm⟩ := ih b.tail rfl
    exact ⟨m, rfl, Hindman.FS.of_tail b m hm⟩
  | cons a n _ ih =>
    rintro b rfl
    obtain ⟨m, rfl, hm⟩ := ih b.tail rfl
    exact ⟨b.head + m, rfl, Hindman.FS.cons b m hm⟩

/-- **Hindman's Finite Sums Theorem** (positive subset form): for every coloring `c : ℕ → κ` into
a finite color type `κ`, there exists an infinite subset `H ⊆ ℕ` of strictly positive integers on
whose finite-sums set `H.finiteSums` the coloring `c` is constant. -/
theorem exists_isHindmanSolution_pos {κ : Type*} [Finite κ] (c : ℕ → κ) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ IsHindmanSolution c H := by
  let c' : ℕ+ → κ × Fin 2 := fun x ↦
    (c x.val, ⟨Nat.log 2 x.val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩)
  let cover : Set (Set ℕ+) := Set.range fun p : κ × Fin 2 ↦ {x : ℕ+ | c' x = p}
  have hfin : cover.Finite := Set.finite_range _
  have hcov : (⊤ : Set ℕ+) ⊆ ⋃₀ cover := fun x _ ↦
    Set.mem_sUnion.mpr ⟨{y : ℕ+ | c' y = c' x}, ⟨c' x, rfl⟩, rfl⟩
  obtain ⟨part, ⟨⟨col, par⟩, rfl⟩, b, hb⟩ := Hindman.exists_FS_of_finite_cover cover hfin hcov
  have hb_lt_ne : ∀ {i j : ℕ}, i < j → b.get i ≠ b.get j := by
    intro i j hij heq
    let x : ℕ+ := b.get i
    have hx1 : c' x = (col, par) := hb x (Hindman.FS.singleton b i)
    have hx2 : c' (x + x) = (col, par) := by
      have h2 := Hindman.FS.add_two b i j hij
      change Hindman.FS b (x + b.get j) at h2
      rw [← heq] at h2
      exact hb (x + x) h2
    have hpar : (c' (x + x)).2 = (c' x).2 := by rw [hx1, hx2]
    have hval : (x + x).val = x.val * 2 := by
      change x.val + x.val = x.val * 2
      omega
    have hlog : Nat.log 2 (x + x).val = Nat.log 2 x.val + 1 := by
      rw [hval]
      exact Nat.log_mul_base (by decide) (Nat.ne_of_gt x.property)
    have hmod : Nat.log 2 (x + x).val % 2 = Nat.log 2 x.val % 2 := congr_arg Fin.val hpar
    rw [hlog] at hmod
    omega
  let g : ℕ → ℕ := fun i ↦ (b.get i).val
  have hg_inj : Function.Injective g := by
    intro i j hij
    have hbij : b.get i = b.get j := Subtype.ext hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hbij (hb_lt_ne hlt)
    · rfl
    · exact absurd hbij.symm (hb_lt_ne hgt)
  let H : Set ℕ := Set.range g
  refine ⟨H, ?_, Set.infinite_range_of_injective hg_inj, col, ?_⟩
  · rintro x ⟨i, rfl⟩
    exact (b.get i).property
  · rintro z ⟨F, hFH, hne, rfl⟩
    classical
    let idx : ℕ → ℕ := fun y ↦ if hy : y ∈ H then hy.choose else 0
    have hidx_spec : ∀ y ∈ F, g (idx y) = y := by
      intro y hyF
      have hyH : y ∈ H := hFH hyF
      dsimp only [idx]
      split_ifs
      exact hyH.choose_spec
    have hidx_inj : Set.InjOn idx F := by
      intro y₁ hy₁ y₂ hy₂ heq
      rw [← hidx_spec y₁ hy₁, ← hidx_spec y₂ hy₂, heq]
    let I : Finset ℕ := F.image idx
    have hsum_eq : ∑ y ∈ F, y = ∑ i ∈ I, g i := by
      rw [Finset.sum_image hidx_inj]
      exact Finset.sum_congr rfl fun y hy ↦ (hidx_spec y hy).symm
    let a : Stream' ℕ := Subtype.val ∘ b
    have hfs_nat : Hindman.FS a (∑ i ∈ I, a.get i) :=
      Hindman.FS.finsetSum a I (hne.image idx)
    change Hindman.FS a (∑ i ∈ I, g i) at hfs_nat
    rw [← hsum_eq] at hfs_nat
    obtain ⟨m, hm_val, hm_fs⟩ := lift_fs_pnat_val hfs_nat b rfl
    have hcm : c' m = (col, par) := hb m hm_fs
    have hc1 : c m.val = col := congr_arg Prod.fst hcm
    rwa [hm_val] at hc1

/-- **Hindman's Finite Sums Theorem**: every finite coloring of `ℕ` admits an infinite Hindman
solution. -/
theorem exists_isHindmanSolution {κ : Type*} [Finite κ] (c : ℕ → κ) :
    ∃ H : Set ℕ, IsHindmanSolution c H := by
  obtain ⟨H, -, hH⟩ := exists_isHindmanSolution_pos c
  exact ⟨H, hH⟩

/-- **Hindman's Finite Sums Theorem** for `Fin r`-colorings of `ℕ`: every `r`-coloring admits an
infinite positive Hindman solution. -/
theorem exists_isHindmanSolution_fin (r : ℕ) (c : ℕ → Fin r) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ IsHindmanSolution c H :=
  exists_isHindmanSolution_pos c

/-- Every finite coloring of `ℕ` admits an infinite positive `k`-restricted Hindman solution for
every sum-length bound `k : ℕ`. -/
theorem exists_isRestrictedHindmanSolution {κ : Type*} [Finite κ] (k : ℕ) (c : ℕ → κ) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ IsRestrictedHindmanSolution k c H := by
  obtain ⟨H, hpos, hH⟩ := exists_isHindmanSolution_pos c
  exact ⟨H, hpos, hH.isRestrictedHindmanSolution k⟩

/-- Every `Fin r`-coloring of `ℕ` admits an infinite positive `k`-restricted Hindman solution. -/
theorem exists_isRestrictedHindmanSolution_fin (r k : ℕ) (c : ℕ → Fin r) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ IsRestrictedHindmanSolution k c H :=
  exists_isRestrictedHindmanSolution k c

/-- Sharpness of finiteness of the palette `κ`: for every `k ≥ 1`, the identity coloring
`id : ℕ → ℕ` admits no `k`-restricted Hindman solution. -/
theorem not_exists_isRestrictedHindmanSolution_id {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ H : Set ℕ, IsRestrictedHindmanSolution k id H := by
  rintro ⟨H, hinf, col, hcol⟩
  obtain ⟨x, hxH, hxne⟩ := (hinf.sdiff (Set.finite_singleton col)).nonempty
  exact Set.mem_singleton_iff.not.mp hxne (hcol x (Set.mem_finiteSumsLe_of_mem hk hxH))

/-- Sharpness of finiteness of the palette `κ`: the identity coloring `id : ℕ → ℕ` admits no
Hindman solution. -/
theorem not_exists_isHindmanSolution_id : ¬ ∃ H : Set ℕ, IsHindmanSolution id H := by
  rintro ⟨H, hH⟩
  exact not_exists_isRestrictedHindmanSolution_id le_rfl ⟨H, hH.isRestrictedHindmanSolution 1⟩

end Combinatorics
