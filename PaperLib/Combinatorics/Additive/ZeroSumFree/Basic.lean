module

public import PaperLib.Combinatorics.Additive.ZeroSumFree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Zero-Sum-Free Subsets of Abelian Groups

Fixed-size `k`-zero-sum-free subsets and `3`-zero-sum-free subsets of additive commutative monoids
and groups under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), factored onto
the canonical `PaperLib.Set.IsZeroSumFree` carrier and bridged to `Multiset.IsZeroSumFree` and
`AddCommMonoid.IsZeroSumFree`, together with their extremal maximum-cardinality invariants on
finite carriers, the `|G| / 2` lower bound in even-order finite abelian groups via the primary
structure theorem, the sharp `|G| / 2 + 1` upper bound in elementary `2`-torsion groups together
with the exact evaluation `2 ^ (n - 1) + 1` on `Fin n → ZMod 2`, Costello's quadratic pair-counting
inequality in finite abelian groups of exponent dividing `4`, and concrete benchmark evaluations in
`ZMod 3` and `ZMod 4`.

## Main declarations

* `PaperLib.Set.IsZeroSumFree`, `PaperLib.Set.IsThreeZeroSumFree`, `PaperLib.Finset.IsZeroSumFree`,
  `PaperLib.Finset.IsThreeZeroSumFree`: `k`-element zero-sum avoidance and distinct-triple zero-sum
  avoidance on sets and finite sets, with `Decidable` instances on `Finset`.
* `PaperLib.Set.isThreeZeroSumFree_iff_isZeroSumFree_three`,
  `PaperLib.Finset.isThreeZeroSumFree_iff_isZeroSumFree_three`,
  `PaperLib.Finset.isZeroSumFree_coe`, `PaperLib.Finset.isThreeZeroSumFree_coe`,
  `PaperLib.Finset.multiset_isZeroSumFree_val_iff`,
  `PaperLib.Finset.multiset_isZeroSumFree_val_iff_forall`,
  `PaperLib.Finset.isZeroSumFree_of_multiset`, `PaperLib.Finset.isThreeZeroSumFree_of_multiset`,
  `PaperLib.Finset.isZeroSumFree_image_of_seq`:
  equivalence of `3`-zero-sum-freeness with `k = 3`, coercion compatibility, and bridges from
  `Multiset.IsZeroSumFree` and `AddCommMonoid.IsZeroSumFree`.
* `PaperLib.Set.isZeroSumFree_image_of_injective`,
  `PaperLib.Set.isThreeZeroSumFree_image_of_injective`,
  `PaperLib.AddEquiv.isZeroSumFree_image_iff`, `PaperLib.AddEquiv.isThreeZeroSumFree_image_iff`,
  `PaperLib.Set.isZeroSumFree_neg`, `PaperLib.Set.isThreeZeroSumFree_neg`,
  `PaperLib.Set.isThreeZeroSumFree_preimage`, `PaperLib.Finset.isThreeZeroSumFree_filter_of_map`,
  `PaperLib.AddSubgroup.isThreeZeroSumFree_compl_of_index_two`,
  `PaperLib.AddSubgroup.card_filter_notMem_of_index_two`: functoriality, negation symmetry, strong
  homomorphic pullbacks, and index-two subgroup complements.
* `PaperLib.AddCommMonoid.maxZeroSumFreeCard`, `PaperLib.AddCommMonoid.maxThreeZeroSumFreeCard`,
  `PaperLib.AddCommMonoid.isGreatest_maxZeroSumFreeCard`,
  `PaperLib.AddCommMonoid.isGreatest_maxThreeZeroSumFreeCard`,
  `PaperLib.AddCommMonoid.maxThreeZeroSumFreeCard_le_iff`,
  `PaperLib.AddEquiv.maxZeroSumFreeCard_eq`, `PaperLib.AddEquiv.maxThreeZeroSumFreeCard_eq`:
  extremal zero-sum-free cardinalities, unconditional attainment, and isomorphism invariance.
* `PaperLib.AddCommGroup.exists_zmod_two_pow_prod_equiv_of_even_card`,
  `PaperLib.AddCommGroup.exists_isThreeZeroSumFree_card_eq_half_of_even_card`,
  `PaperLib.AddCommGroup.div_two_le_maxThreeZeroSumFreeCard_of_even_card`:
  cyclic `2`-power factor splitting and `|G| / 2` lower bound for finite abelian groups of even
  order.
* `PaperLib.AddCommGroup.card_le_half_of_two_nsmul_eq_zero_of_zero_notMem`,
  `PaperLib.AddCommGroup.card_le_half_add_one_of_two_nsmul_eq_zero`,
  `PaperLib.ZMod.maxThreeZeroSumFreeCard_fin_two`:
  elementary `2`-torsion upper bounds and exact hypercube evaluation `2 ^ (n - 1) + 1`.
* `PaperLib.AddCommGroup.two_mul_card_sq_le_of_four_nsmul_eq_zero`:
  Costello's pair-counting inequality
  `2 * (#H) ^ 2 ≤ Fintype.card G * #H + 3 * #(H.filter fun x ↦ 2 • x ∈ H)` in exponent dividing `4`.
* `PaperLib.ZMod.maxThreeZeroSumFreeCard_three`,
  `PaperLib.ZMod.isThreeZeroSumFree_zmod_four_nonzero`,
  `PaperLib.ZMod.not_isThreeZeroSumFree_zmod_four_zero_one_three`,
  `PaperLib.ZMod.maxThreeZeroSumFreeCard_four`:
  positive and negative benchmark witnesses on `ZMod 3` and `ZMod 4`.

## References

* Alfonso Davila Vera, *Explicit Constructions of Maximal 3-Zero-Sum-Free Subsets in $
  (\mathbb{Z}/4\mathbb{Z})^n $*, arXiv:2509.01735 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Pointwise

namespace PaperLib

/-! ### 1. Zero-Sum-Free and Three-Zero-Sum-Free Sets and Finsets -/

namespace Set

section AddCommMonoid
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- A subset `S ⊆ M` of an additive commutative monoid is `k`-zero-sum-free if no `k`-element
finite subset `T ⊆ S` has sum equal to `0`. -/
def IsZeroSumFree (k : ℕ) (S : Set M) : Prop :=
  ∀ T : Finset M, ↑T ⊆ S → #T = k → ∑ x ∈ T, x ≠ 0

theorem isZeroSumFree_def (k : ℕ) (S : Set M) :
    IsZeroSumFree k S = (∀ T : Finset M, ↑T ⊆ S → #T = k → ∑ x ∈ T, x ≠ 0) := by rfl

/-- A subset `S ⊆ M` of an additive commutative monoid is `3`-zero-sum-free if no three pairwise
distinct elements `x, y, z ∈ S` satisfy `x + y + z = 0`. -/
def IsThreeZeroSumFree (S : Set M) : Prop := IsZeroSumFree 3 S

/-- A subset `S ⊆ M` is `3`-zero-sum-free if and only if it is `k`-zero-sum-free for `k = 3`. -/
theorem isThreeZeroSumFree_iff_isZeroSumFree_three {S : Set M} :
    IsThreeZeroSumFree S ↔ IsZeroSumFree 3 S := Iff.rfl

theorem isThreeZeroSumFree_def (S : Set M) :
    IsThreeZeroSumFree S = (∀ ⦃x : M⦄, x ∈ S → ∀ ⦃y : M⦄, y ∈ S → ∀ ⦃z : M⦄, z ∈ S →
      x ≠ y → x ≠ z → y ≠ z → x + y + z ≠ 0) := by
  classical
  apply propext
  constructor
  · intro h x hx y hy z hz hxy hxz hyz
    have hsub : ↑({x, y, z} : Finset M) ⊆ S := by
      intro w hw
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hcard : #({x, y, z} : Finset M) = 3 :=
      Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    have hsum : ∑ w ∈ ({x, y, z} : Finset M), w = x + y + z := by
      rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
        Finset.sum_singleton, add_assoc]
    exact hsum ▸ h {x, y, z} hsub hcard
  · intro h T hTS hcard
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
    have hsum : ∑ w ∈ ({x, y, z} : Finset M), w = x + y + z := by
      rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
        Finset.sum_singleton, add_assoc]
    rw [hsum]
    exact h (hTS (by simp)) (hTS (by simp)) (hTS (by simp)) hxy hxz hyz

/-- Downward closure of `Set.IsZeroSumFree` under set inclusion. -/
theorem IsZeroSumFree.mono {k : ℕ} {S S' : Set M} (h : IsZeroSumFree k S') (hsub : S ⊆ S') :
    IsZeroSumFree k S :=
  fun T hTS hcard ↦ h T (hTS.trans hsub) hcard

/-- Downward closure of `Set.IsThreeZeroSumFree` under set inclusion. -/
theorem IsThreeZeroSumFree.mono {S S' : Set M} (h : IsThreeZeroSumFree S') (hsub : S ⊆ S') :
    IsThreeZeroSumFree S :=
  IsZeroSumFree.mono h hsub

/-- For every `0 < k`, the empty set is `k`-zero-sum-free. -/
@[simp] theorem isZeroSumFree_empty_of_pos {k : ℕ} (hk : 0 < k) :
    IsZeroSumFree k (∅ : Set M) := by
  intro T hT hcard
  have hTe : T = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hT)
  rw [hTe, Finset.card_empty] at hcard
  omega

/-- No set is `0`-zero-sum-free because the empty finset has cardinality `0` and sum `0`. -/
@[simp] theorem not_isZeroSumFree_zero (S : Set M) : ¬ IsZeroSumFree 0 S :=
  fun h ↦ h ∅ (by simp) Finset.card_empty Finset.sum_empty

/-- The empty set is `3`-zero-sum-free. -/
@[simp] theorem isThreeZeroSumFree_empty : IsThreeZeroSumFree (∅ : Set M) :=
  isZeroSumFree_empty_of_pos (by decide)

/-- Every singleton `{a}` is `3`-zero-sum-free. -/
@[simp] theorem isThreeZeroSumFree_singleton (a : M) : IsThreeZeroSumFree ({a} : Set M) := by
  rw [isThreeZeroSumFree_def]
  intro x hx y hy _ _ hxy
  rw [Set.mem_singleton_iff] at hx hy
  exact False.elim (hxy (hx.trans hy.symm))

/-- Every pair `{a, b} ⊆ M` is `3`-zero-sum-free by pigeonhole on three pairwise distinct
elements. -/
theorem isThreeZeroSumFree_pair (a b : M) : IsThreeZeroSumFree ({a, b} : Set M) := by
  rw [isThreeZeroSumFree_def]
  intro x hx y hy z hz hxy hxz hyz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  all_goals first | exact False.elim (hxy rfl) | exact False.elim (hxz rfl) |
    exact False.elim (hyz rfl)

/-- Injective additive monoid homomorphisms preserve and reflect `Set.IsZeroSumFree`. -/
theorem isZeroSumFree_image_of_injective {f : M →+ N} (hf : Function.Injective f)
    {k : ℕ} {S : Set M} : IsZeroSumFree k (f '' S) ↔ IsZeroSumFree k S := by
  classical
  constructor
  · intro h T hTS hcard
    have hsub : ↑(T.image f) ⊆ f '' S := by
      rw [Finset.coe_image]
      exact Set.image_mono hTS
    have hcard' : #(T.image f) = k := (Finset.card_image_of_injective T hf).trans hcard
    have hne := h (T.image f) hsub hcard'
    rw [Finset.sum_image (fun _ _ _ _ hxy ↦ hf hxy), ← map_sum] at hne
    exact fun hzero ↦ hne (by rw [hzero, map_zero])
  · intro h T' hT' hcard'
    have hex : ∀ y ∈ T', ∃ x ∈ S, f x = y := fun y hy ↦ hT' (Finset.mem_coe.mpr hy)
    choose g hgS hgf using hex
    let T : Finset M := T'.attach.image (fun y ↦ g y.val y.property)
    have hg_inj : ∀ a ∈ T'.attach, ∀ b ∈ T'.attach,
        g a.val a.property = g b.val b.property → a = b := by
      intro a _ b _ hab
      apply Subtype.ext
      rw [← hgf a.val a.property, ← hgf b.val b.property, hab]
    have hTsub : ↑T ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨y, _, rfl⟩
      exact hgS y.val y.property
    have hTcard : #T = k := by
      rw [Finset.card_image_of_injOn hg_inj, Finset.card_attach, hcard']
    have hT'eq : T.image f = T' := by
      ext y
      simp only [T, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨x, ⟨y', hy', rfl⟩, hfx⟩
        rwa [← hfx, hgf y' hy']
      · intro hy
        exact ⟨g y hy, ⟨y, hy, rfl⟩, hgf y hy⟩
    rw [← hT'eq, Finset.sum_image (fun _ _ _ _ hxy ↦ hf hxy), ← map_sum]
    exact (map_ne_zero_iff f hf).mpr (h T hTsub hTcard)

/-- Injective additive monoid homomorphisms preserve and reflect `Set.IsThreeZeroSumFree`. -/
theorem isThreeZeroSumFree_image_of_injective {f : M →+ N} (hf : Function.Injective f)
    {S : Set M} : IsThreeZeroSumFree (f '' S) ↔ IsThreeZeroSumFree S :=
  isZeroSumFree_image_of_injective hf

/-- Strong pullback criterion: if `U ⊆ N` contains no three (not necessarily distinct) elements
summing to `0`, then `f ⁻¹' U` is `3`-zero-sum-free for any `f : M →+ N`. -/
theorem isThreeZeroSumFree_preimage (f : M →+ N) {U : Set N}
    (hU : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x + y + z ≠ 0) :
    IsThreeZeroSumFree (f ⁻¹' U) := by
  rw [isThreeZeroSumFree_def]
  intro x hx y hy z hz _ _ _ hsum
  apply hU (f x) hx (f y) hy (f z) hz
  rw [← map_add, ← map_add, hsum, map_zero]

end AddCommMonoid

section AddCommGroup
variable {G : Type*} [AddCommGroup G]

/-- Negation invariance of `Set.IsZeroSumFree` in an additive commutative group. -/
@[simp] theorem isZeroSumFree_neg {k : ℕ} {S : Set G} :
    IsZeroSumFree k (-S) ↔ IsZeroSumFree k S := by
  have himg : (-S : Set G) = (AddEquiv.neg G : G →+ G) '' S := by
    ext x
    simp [AddEquiv.neg_apply]
  rw [himg]
  exact isZeroSumFree_image_of_injective (AddEquiv.neg G).injective

/-- Negation invariance of `Set.IsThreeZeroSumFree` in an additive commutative group. -/
@[simp] theorem isThreeZeroSumFree_neg {S : Set G} :
    IsThreeZeroSumFree (-S) ↔ IsThreeZeroSumFree S :=
  isZeroSumFree_neg

end AddCommGroup

end Set

namespace Finset

section AddCommMonoid
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- A finite subset `H` of an additive commutative monoid `M` is `k`-zero-sum-free if every
`k`-element subset `T ⊆ H` has nonzero sum. -/
def IsZeroSumFree (k : ℕ) (H : Finset M) : Prop :=
  Set.IsZeroSumFree k (H : _root_.Set M)

theorem isZeroSumFree_def (k : ℕ) (H : Finset M) :
    IsZeroSumFree k H = (∀ T ⊆ H, #T = k → ∑ x ∈ T, x ≠ 0) := by
  simp [IsZeroSumFree, Set.isZeroSumFree_def]

/-- A finite subset `H` of an additive commutative monoid `M` is `3`-zero-sum-free if no three
pairwise distinct elements `x, y, z ∈ H` satisfy `x + y + z = 0`. -/
def IsThreeZeroSumFree (H : Finset M) : Prop :=
  Set.IsThreeZeroSumFree (H : _root_.Set M)

theorem isThreeZeroSumFree_def (H : Finset M) :
    IsThreeZeroSumFree H = (∀ ⦃x : M⦄, x ∈ H → ∀ ⦃y : M⦄, y ∈ H → ∀ ⦃z : M⦄, z ∈ H →
      x ≠ y → x ≠ z → y ≠ z → x + y + z ≠ 0) := by
  simp [IsThreeZeroSumFree, Set.isThreeZeroSumFree_def]

/-- Coercion compatibility between `Set.IsZeroSumFree` and `Finset.IsZeroSumFree`. -/
@[simp, grind =] theorem isZeroSumFree_coe {k : ℕ} {H : Finset M} :
    Set.IsZeroSumFree k (H : _root_.Set M) ↔ IsZeroSumFree k H := Iff.rfl

/-- Coercion compatibility between `Set.IsThreeZeroSumFree` and `Finset.IsThreeZeroSumFree`. -/
@[simp, grind =] theorem isThreeZeroSumFree_coe {H : Finset M} :
    Set.IsThreeZeroSumFree (H : _root_.Set M) ↔ IsThreeZeroSumFree H := Iff.rfl

/-- Equivalence between `Finset.IsThreeZeroSumFree` and `Finset.IsZeroSumFree 3`. -/
theorem isThreeZeroSumFree_iff_isZeroSumFree_three {H : Finset M} :
    IsThreeZeroSumFree H ↔ IsZeroSumFree 3 H := Iff.rfl

/-- Decidability of `Finset.IsZeroSumFree` over `[DecidableEq M]` via `H.powersetCard k`. -/
instance instDecidableIsZeroSumFree [DecidableEq M] (k : ℕ) (H : Finset M) :
    Decidable (IsZeroSumFree k H) :=
  decidable_of_iff (∀ T ∈ H.powersetCard k, ∑ x ∈ T, x ≠ 0) <| by
    simp [isZeroSumFree_def, Finset.mem_powersetCard]

/-- Decidability of `Finset.IsThreeZeroSumFree` over `[DecidableEq M]`. -/
instance instDecidableIsThreeZeroSumFree [DecidableEq M] (H : Finset M) :
    Decidable (IsThreeZeroSumFree H) :=
  decidable_of_iff (IsZeroSumFree 3 H) isThreeZeroSumFree_iff_isZeroSumFree_three.symm

/-- Downward closure of `Finset.IsZeroSumFree` under subset inclusion. -/
theorem IsZeroSumFree.subset {k : ℕ} {H H' : Finset M} (h : IsZeroSumFree k H') (hsub : H ⊆ H') :
    IsZeroSumFree k H :=
  h.mono (Finset.coe_subset.mpr hsub)

/-- Downward closure of `Finset.IsThreeZeroSumFree` under subset inclusion. -/
theorem IsThreeZeroSumFree.subset {H H' : Finset M} (h : IsThreeZeroSumFree H') (hsub : H ⊆ H') :
    IsThreeZeroSumFree H :=
  IsZeroSumFree.subset h hsub

/-- Every finite subset `H` of cardinality strictly less than `k` is vacuously `k`-zero-sum-free. -/
theorem isZeroSumFree_of_card_lt {k : ℕ} {H : Finset M} (hcard : #H < k) :
    IsZeroSumFree k H := by
  rw [isZeroSumFree_def]
  intro T hTH hT
  have hle : #T ≤ #H := Finset.card_le_card hTH
  omega

/-- Every finite subset `H` with `#H ≤ 2` is `3`-zero-sum-free. -/
theorem isThreeZeroSumFree_of_card_le_two {H : Finset M} (hcard : #H ≤ 2) :
    IsThreeZeroSumFree H :=
  isZeroSumFree_of_card_lt (by omega)

@[simp] theorem isZeroSumFree_empty_of_pos {k : ℕ} (hk : 0 < k) :
    IsZeroSumFree k (∅ : Finset M) :=
  isZeroSumFree_of_card_lt (by simpa using hk)

@[simp] theorem not_isZeroSumFree_zero (H : Finset M) : ¬ IsZeroSumFree 0 H :=
  Set.not_isZeroSumFree_zero _

@[simp] theorem isThreeZeroSumFree_empty : IsThreeZeroSumFree (∅ : Finset M) :=
  isThreeZeroSumFree_of_card_le_two (by simp)

@[simp] theorem isThreeZeroSumFree_singleton (a : M) : IsThreeZeroSumFree ({a} : Finset M) :=
  isThreeZeroSumFree_of_card_le_two (by simp)

/-- Injective additive monoid embeddings preserve and reflect `Finset.IsZeroSumFree` under
`Finset.map`. -/
@[simp] theorem isZeroSumFree_map {f : M →+ N} (hf : Function.Injective f)
    {k : ℕ} {H : Finset M} :
    IsZeroSumFree k (H.map ⟨f, hf⟩) ↔ IsZeroSumFree k H := by
  rw [← isZeroSumFree_coe, Finset.coe_map, ← isZeroSumFree_coe]
  exact Set.isZeroSumFree_image_of_injective hf

/-- Injective additive monoid embeddings preserve and reflect `Finset.IsThreeZeroSumFree` under
`Finset.map`. -/
@[simp] theorem isThreeZeroSumFree_map {f : M →+ N} (hf : Function.Injective f)
    {H : Finset M} :
    IsThreeZeroSumFree (H.map ⟨f, hf⟩) ↔ IsThreeZeroSumFree H :=
  isZeroSumFree_map hf

/-- Injective additive monoid homomorphisms preserve and reflect `Finset.IsZeroSumFree` under
`Finset.image`. -/
theorem isZeroSumFree_image_of_injective [DecidableEq N] {f : M →+ N} (hf : Function.Injective f)
    {k : ℕ} {H : Finset M} :
    IsZeroSumFree k (H.image f) ↔ IsZeroSumFree k H := by
  rw [← isZeroSumFree_coe, Finset.coe_image, ← isZeroSumFree_coe]
  exact Set.isZeroSumFree_image_of_injective hf

/-- Injective additive monoid homomorphisms preserve and reflect `Finset.IsThreeZeroSumFree` under
`Finset.image`. -/
theorem isThreeZeroSumFree_image_of_injective [DecidableEq N] {f : M →+ N}
    (hf : Function.Injective f) {H : Finset M} :
    IsThreeZeroSumFree (H.image f) ↔ IsThreeZeroSumFree H :=
  isZeroSumFree_image_of_injective hf

/-- Strong `Finset.filter` pullback criterion: filtering a finset `A` by `f x ∈ U` where no three
elements of `U` sum to `0` produces a `3`-zero-sum-free finset. -/
theorem isThreeZeroSumFree_filter_of_map (A : Finset M) (f : M →+ N) {U : Set N}
    [DecidablePred (fun x ↦ f x ∈ U)]
    (hU : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x + y + z ≠ 0) :
    IsThreeZeroSumFree (A.filter fun x ↦ f x ∈ U) := by
  rw [← isThreeZeroSumFree_coe]
  refine (Set.isThreeZeroSumFree_preimage f hU).mono ?_
  intro x hx
  exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2

/-- A finset `H` has a zero-sum-free underlying multiset `H.val` if and only if every nonempty
subset `T ⊆ H` has nonzero sum. -/
theorem multiset_isZeroSumFree_val_iff {H : Finset M} :
    Multiset.IsZeroSumFree H.val ↔ ∀ T ⊆ H, T.Nonempty → ∑ x ∈ T, x ≠ 0 := by
  refine ⟨fun h T hTH hT ↦ ?_, fun h T₀ hT₀ hne ↦ ?_⟩
  · simpa [Finset.sum_val] using
      h T.val (Finset.val_le_iff.mpr hTH) (by simpa using hT)
  · let T : Finset M := ⟨T₀, Multiset.nodup_of_le hT₀ H.nodup⟩
    have hT : T.Nonempty := Finset.ne_empty_iff_nonempty.mp fun hT0 ↦
      hne (congrArg Finset.val hT0)
    have hsum := h T (Finset.val_le_iff.mp hT₀) hT
    simpa [T, Finset.sum_val] using hsum

/-- A finset `H` has a zero-sum-free underlying multiset `H.val` if and only if `H` is
`k`-zero-sum-free for every `0 < k`. -/
theorem multiset_isZeroSumFree_val_iff_forall {H : Finset M} :
    Multiset.IsZeroSumFree H.val ↔ ∀ k : ℕ, 0 < k → IsZeroSumFree k H := by
  rw [multiset_isZeroSumFree_val_iff]
  refine ⟨fun h k hk ↦ ?_, fun h T hTH hT ↦ ?_⟩
  · rw [isZeroSumFree_def]
    intro T hTH hcard
    exact h T hTH (Finset.card_pos.mp (hcard ▸ hk))
  · exact (isZeroSumFree_def (#T) H).mp (h (#T) (Finset.card_pos.mpr hT)) T hTH rfl

/-- Every finset `H` whose underlying multiset `H.val` is zero-sum-free is `k`-zero-sum-free
for every `0 < k`. -/
theorem isZeroSumFree_of_multiset {k : ℕ} (hk : 0 < k) {H : Finset M}
    (h : Multiset.IsZeroSumFree H.val) : IsZeroSumFree k H :=
  multiset_isZeroSumFree_val_iff_forall.mp h k hk

/-- Every finset `H` whose underlying multiset `H.val` is zero-sum-free is `3`-zero-sum-free. -/
theorem isThreeZeroSumFree_of_multiset {H : Finset M} (h : Multiset.IsZeroSumFree H.val) :
    IsThreeZeroSumFree H :=
  isZeroSumFree_of_multiset (by decide) h

/-- If a sequence `f : Fin n → M` is zero-sum-free in the sense of `AddCommMonoid.IsZeroSumFree`,
then its image finset `Finset.univ.image f` is `k`-zero-sum-free for every `0 < k`. -/
theorem isZeroSumFree_image_of_seq {n k : ℕ} (hk : 0 < k) {f : Fin n → M} [DecidableEq M]
    (h : _root_.AddCommMonoid.IsZeroSumFree f) :
    IsZeroSumFree k (Finset.univ.image f) := by
  have hmult : Multiset.IsZeroSumFree (Finset.univ.image f).val := by
    rw [Finset.image_val]
    exact ((Multiset.isZeroSumFree_map_univ_iff f).mpr h).mono (Multiset.dedup_le _)
  exact isZeroSumFree_of_multiset hk hmult

end AddCommMonoid

section AddCommGroup
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Negation invariance of `Finset.IsZeroSumFree`. -/
@[simp] theorem isZeroSumFree_neg {k : ℕ} {H : Finset G} :
    IsZeroSumFree k (-H) ↔ IsZeroSumFree k H := by
  rw [← isZeroSumFree_coe, Finset.coe_neg, Set.isZeroSumFree_neg, isZeroSumFree_coe]

/-- Negation invariance of `Finset.IsThreeZeroSumFree`. -/
@[simp] theorem isThreeZeroSumFree_neg {H : Finset G} :
    IsThreeZeroSumFree (-H) ↔ IsThreeZeroSumFree H :=
  isZeroSumFree_neg

end AddCommGroup

end Finset

namespace AddEquiv

section Invariance
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (e : M ≃+ N)

/-- Additive equivalences preserve and reflect `Set.IsZeroSumFree`. -/
@[simp] theorem isZeroSumFree_image_iff {k : ℕ} {S : Set M} :
    Set.IsZeroSumFree k (e '' S) ↔ Set.IsZeroSumFree k S :=
  Set.isZeroSumFree_image_of_injective (f := e.toAddMonoidHom) e.injective

/-- Additive equivalences preserve and reflect `Set.IsThreeZeroSumFree`. -/
@[simp] theorem isThreeZeroSumFree_image_iff {S : Set M} :
    Set.IsThreeZeroSumFree (e '' S) ↔ Set.IsThreeZeroSumFree S :=
  Set.isThreeZeroSumFree_image_of_injective (f := e.toAddMonoidHom) e.injective

/-- Additive equivalences preserve and reflect `Finset.IsZeroSumFree` under `Finset.map`. -/
theorem isZeroSumFree_map_iff {k : ℕ} {H : Finset M} :
    Finset.IsZeroSumFree k (H.map e.toEmbedding) ↔ Finset.IsZeroSumFree k H :=
  Finset.isZeroSumFree_map (f := e.toAddMonoidHom) e.injective

@[simp] theorem isZeroSumFree_map_toEquiv_iff {k : ℕ} {H : Finset M} :
    Finset.IsZeroSumFree k (H.map (e : M ≃ N).toEmbedding) ↔ Finset.IsZeroSumFree k H :=
  isZeroSumFree_map_iff e

/-- Additive equivalences preserve and reflect `Finset.IsThreeZeroSumFree` under `Finset.map`. -/
theorem isThreeZeroSumFree_map_iff {H : Finset M} :
    Finset.IsThreeZeroSumFree (H.map e.toEmbedding) ↔ Finset.IsThreeZeroSumFree H :=
  Finset.isThreeZeroSumFree_map (f := e.toAddMonoidHom) e.injective

@[simp] theorem isThreeZeroSumFree_map_toEquiv_iff {H : Finset M} :
    Finset.IsThreeZeroSumFree (H.map (e : M ≃ N).toEmbedding) ↔ Finset.IsThreeZeroSumFree H :=
  isThreeZeroSumFree_map_iff e

end Invariance

end AddEquiv

namespace AddSubgroup

section IndexTwo
variable {G : Type*} [AddCommGroup G]

/-- If `K : AddSubgroup G` has index `2`, its complement `(K : Set G)ᶜ` is `3`-zero-sum-free:
every element outside `K` projects to the unique nonzero element `q` of `G ⧸ K`, which satisfies
`2 • q = 0` and hence `q + q + q = q ≠ 0`. -/
theorem isThreeZeroSumFree_compl_of_index_two {K : AddSubgroup G} (hK : K.index = 2) :
    Set.IsThreeZeroSumFree (K : _root_.Set G)ᶜ := by
  rw [Set.isThreeZeroSumFree_def]
  intro x hx y hy z hz _ _ _ hsum
  have hxyK : x + y ∈ K := (K.add_mem_iff_of_index_two hK).mpr (iff_of_false hx hy)
  have hxyzK : x + y + z ∉ K := fun hmem ↦
    hz ((K.add_mem_cancel_left hxyK).mp hmem)
  exact hxyzK (hsum ▸ K.zero_mem)

/-- On a finite additive commutative group `G`, the complement finset of an index-`2` subgroup `K`
is `3`-zero-sum-free. -/
theorem isThreeZeroSumFree_filter_notMem_of_index_two [Fintype G] {K : AddSubgroup G}
    [DecidablePred (· ∈ K)] (hK : K.index = 2) :
    Finset.IsThreeZeroSumFree (Finset.univ.filter (· ∉ K)) := by
  rw [← Finset.isThreeZeroSumFree_coe]
  refine (isThreeZeroSumFree_compl_of_index_two hK).mono ?_
  intro x hx
  exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2

/-- Twice the cardinality of the complement of an index-`2` subgroup `K ≤ G` equals
`Fintype.card G`. -/
theorem two_mul_card_filter_notMem_of_index_two [Fintype G] {K : AddSubgroup G}
    [DecidablePred (· ∈ K)] (hK : K.index = 2) :
    2 * #(Finset.univ.filter (· ∉ K)) = Fintype.card G := by
  have hlag : 2 * Nat.card K = Fintype.card G := by
    simpa [hK, Nat.card_eq_fintype_card] using K.index_mul_card
  have hKcard : #(Finset.univ.filter (· ∈ K)) = Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype (Finset.univ.filter (· ∈ K)) (by simp)).symm
  have hpart : #(Finset.univ.filter (· ∈ K)) + #(Finset.univ.filter (· ∉ K)) = Fintype.card G := by
    simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G)) (· ∈ K)
  omega

/-- The complement of an index-`2` subgroup `K ≤ G` has cardinality `Fintype.card G / 2`. -/
theorem card_filter_notMem_of_index_two [Fintype G] {K : AddSubgroup G}
    [DecidablePred (· ∈ K)] (hK : K.index = 2) :
    #(Finset.univ.filter (· ∉ K)) = Fintype.card G / 2 := by
  have h := two_mul_card_filter_notMem_of_index_two hK
  omega

end IndexTwo

end AddSubgroup

/-! ### 2. Extremal Zero-Sum-Free Cardinality Invariants -/

namespace AddCommMonoid

/-- The supremum $f_k(G)$ of cardinalities of `k`-zero-sum-free finite subsets of an additive
commutative monoid `G`. Over a finite carrier `G`, this is the maximum cardinality of a
`k`-zero-sum-free subset (for `0 < k`, and `0` at `k = 0`; on infinite carriers where the set of
cardinalities is unbounded above in `ℕ`, `sSup` defaults to `0`). -/
noncomputable def maxZeroSumFreeCard (G : Type*) [AddCommMonoid G] (k : ℕ) : ℕ :=
  sSup {#H | (H : Finset G) (_ : Finset.IsZeroSumFree k H)}

theorem maxZeroSumFreeCard_def (G : Type*) [AddCommMonoid G] (k : ℕ) :
    maxZeroSumFreeCard G k = sSup {#H | (H : Finset G) (_ : Finset.IsZeroSumFree k H)} := by rfl

/-- The supremum $f_3(G)$ of cardinalities of `3`-zero-sum-free finite subsets of an additive
commutative monoid `G`. Over a finite carrier `G`, this is the maximum cardinality of a
`3`-zero-sum-free subset (defaulting to `0` if unbounded above on an infinite carrier). -/
noncomputable def maxThreeZeroSumFreeCard (G : Type*) [AddCommMonoid G] : ℕ :=
  maxZeroSumFreeCard G 3

theorem maxThreeZeroSumFreeCard_def (G : Type*) [AddCommMonoid G] :
    maxThreeZeroSumFreeCard G =
      sSup {#H | (H : Finset G) (_ : Finset.IsThreeZeroSumFree H)} := by
  simp [maxThreeZeroSumFreeCard, maxZeroSumFreeCard_def,
    Finset.isThreeZeroSumFree_iff_isZeroSumFree_three]

section GeneralExtremalProps
variable {G : Type*} [AddCommMonoid G]

/-- Consistency of `maxThreeZeroSumFreeCard G` with `maxZeroSumFreeCard G 3`. -/
theorem maxThreeZeroSumFreeCard_eq_maxZeroSumFreeCard_three :
    maxThreeZeroSumFreeCard G = maxZeroSumFreeCard G 3 := by
  rw [maxThreeZeroSumFreeCard]

@[simp] theorem maxZeroSumFreeCard_zero : maxZeroSumFreeCard G 0 = 0 := by
  rw [maxZeroSumFreeCard_def]
  have hemp : {#H | (H : Finset G) (_ : Finset.IsZeroSumFree 0 H)} = ∅ := by
    ext c
    simp [Finset.not_isZeroSumFree_zero]
  rw [hemp]
  simp

end GeneralExtremalProps

section FiniteExtremalProps

private lemma bddAbove_zeroSumFreeCard_set {G : Type*} [AddCommMonoid G] [Finite G] (k : ℕ) :
    BddAbove {#H | (H : Finset G) (_ : Finset.IsZeroSumFree k H)} := by
  let _ : Fintype G := Fintype.ofFinite G
  exact ⟨Fintype.card G, by rintro _ ⟨H, _, rfl⟩; exact Finset.card_le_univ H⟩

/-- For every `0 < k` and finite additive commutative monoid `G`, `maxZeroSumFreeCard G k` is
attained as the greatest element of `{#H | (H : Finset G) (_ : Finset.IsZeroSumFree k H)}`, with
nonemptiness witnessed by `∅`. -/
theorem isGreatest_maxZeroSumFreeCard {G : Type*} [AddCommMonoid G] [Finite G] {k : ℕ}
    (hk : 0 < k) :
    IsGreatest {#H | (H : Finset G) (_ : Finset.IsZeroSumFree k H)} (maxZeroSumFreeCard G k) := by
  have hne : {#H | (H : Finset G) (_ : Finset.IsZeroSumFree k H)}.Nonempty :=
    ⟨0, ∅, Finset.isZeroSumFree_empty_of_pos hk, Finset.card_empty⟩
  have hbdd := bddAbove_zeroSumFreeCard_set (G := G) k
  exact ⟨Nat.sSup_mem hne hbdd, fun _ hc ↦ le_csSup hbdd hc⟩

/-- Unconditionally on any finite additive commutative monoid `G`, `maxThreeZeroSumFreeCard G` is
attained as the greatest element of `{#H | (H : Finset G) (_ : Finset.IsThreeZeroSumFree H)}`. -/
theorem isGreatest_maxThreeZeroSumFreeCard {G : Type*} [AddCommMonoid G] [Finite G] :
    IsGreatest {#H | (H : Finset G) (_ : Finset.IsThreeZeroSumFree H)}
      (maxThreeZeroSumFreeCard G) := by
  simpa [Finset.isThreeZeroSumFree_iff_isZeroSumFree_three,
    maxThreeZeroSumFreeCard_eq_maxZeroSumFreeCard_three] using
    isGreatest_maxZeroSumFreeCard (G := G) (k := 3) (by decide)

end FiniteExtremalProps

end AddCommMonoid

namespace Finset

/-- Every `k`-zero-sum-free finset `H` in a finite `G` has cardinality at most
`AddCommMonoid.maxZeroSumFreeCard G k`. -/
theorem IsZeroSumFree.card_le_maxZeroSumFreeCard {G : Type*} [AddCommMonoid G]
    [Finite G] {k : ℕ} {H : Finset G} (hH : Finset.IsZeroSumFree k H) :
    #H ≤ AddCommMonoid.maxZeroSumFreeCard G k :=
  le_csSup (AddCommMonoid.bddAbove_zeroSumFreeCard_set k) ⟨H, hH, rfl⟩

/-- Every `3`-zero-sum-free finset `H` in a finite `G` has cardinality at most
`AddCommMonoid.maxThreeZeroSumFreeCard G`. -/
theorem IsThreeZeroSumFree.card_le_maxThreeZeroSumFreeCard {G : Type*}
    [AddCommMonoid G] [Finite G] {H : Finset G} (hH : Finset.IsThreeZeroSumFree H) :
    #H ≤ AddCommMonoid.maxThreeZeroSumFreeCard G :=
  (isThreeZeroSumFree_iff_isZeroSumFree_three.mp hH).card_le_maxZeroSumFreeCard

end Finset

namespace AddCommMonoid

section FiniteExtremalProps

/-- Upper-bound characterization of `maxZeroSumFreeCard G k` for `0 < k` on a finite carrier `G`. -/
theorem maxZeroSumFreeCard_le_iff {G : Type*} [AddCommMonoid G] [Finite G] {k B : ℕ}
    (hk : 0 < k) :
    maxZeroSumFreeCard G k ≤ B ↔ ∀ H : Finset G, Finset.IsZeroSumFree k H → #H ≤ B := by
  refine ⟨fun h H hH ↦ hH.card_le_maxZeroSumFreeCard.trans h, fun h ↦ ?_⟩
  obtain ⟨H, hH, heq⟩ := (isGreatest_maxZeroSumFreeCard (G := G) hk).1
  exact heq ▸ h H hH

/-- Upper-bound characterization of `maxThreeZeroSumFreeCard G` on a finite carrier `G`. -/
theorem maxThreeZeroSumFreeCard_le_iff {G : Type*} [AddCommMonoid G] [Finite G] {B : ℕ} :
    maxThreeZeroSumFreeCard G ≤ B ↔ ∀ H : Finset G, Finset.IsThreeZeroSumFree H → #H ≤ B :=
  maxZeroSumFreeCard_le_iff (by decide)

variable {G : Type*} [AddCommMonoid G] [Fintype G]

/-- Upper bound `maxZeroSumFreeCard G k ≤ Fintype.card G`. -/
theorem maxZeroSumFreeCard_le_card (k : ℕ) :
    maxZeroSumFreeCard G k ≤ Fintype.card G := by
  rw [maxZeroSumFreeCard_def]
  by_cases hne : {#H | (H : Finset G) (_ : Finset.IsZeroSumFree k H)}.Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨H, _, rfl⟩
    exact Finset.card_le_univ H
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Upper bound `maxThreeZeroSumFreeCard G ≤ Fintype.card G`. -/
theorem maxThreeZeroSumFreeCard_le_card :
    maxThreeZeroSumFreeCard G ≤ Fintype.card G :=
  maxZeroSumFreeCard_le_card 3

/-- If `Fintype.card G ≤ 2`, then the entire group `Finset.univ` is `3`-zero-sum-free, so
`maxThreeZeroSumFreeCard G = Fintype.card G`. -/
theorem maxThreeZeroSumFreeCard_of_card_le_two (hG : Fintype.card G ≤ 2) :
    maxThreeZeroSumFreeCard G = Fintype.card G := by
  apply le_antisymm maxThreeZeroSumFreeCard_le_card
  have huniv : Finset.IsThreeZeroSumFree (Finset.univ : Finset G) :=
    Finset.isThreeZeroSumFree_of_card_le_two (by simpa using hG)
  simpa using huniv.card_le_maxThreeZeroSumFreeCard

end FiniteExtremalProps

end AddCommMonoid

namespace AddEquiv

section ExtremalInvariance
variable {G G' : Type*} [AddCommMonoid G] [AddCommMonoid G']

/-- Additive equivalences preserve `AddCommMonoid.maxZeroSumFreeCard`. -/
theorem maxZeroSumFreeCard_eq (e : G ≃+ G') (k : ℕ) :
    AddCommMonoid.maxZeroSumFreeCard G k = AddCommMonoid.maxZeroSumFreeCard G' k := by
  rw [AddCommMonoid.maxZeroSumFreeCard_def, AddCommMonoid.maxZeroSumFreeCard_def]
  congr 1
  ext c
  constructor
  · rintro ⟨H, hH, rfl⟩
    exact ⟨H.map e.toEmbedding, (isZeroSumFree_map_iff e).mpr hH, Finset.card_map _⟩
  · rintro ⟨H', hH', rfl⟩
    exact ⟨H'.map e.symm.toEmbedding, (isZeroSumFree_map_iff e.symm).mpr hH', Finset.card_map _⟩

/-- Additive equivalences preserve `AddCommMonoid.maxThreeZeroSumFreeCard`. -/
theorem maxThreeZeroSumFreeCard_eq (e : G ≃+ G') :
    AddCommMonoid.maxThreeZeroSumFreeCard G = AddCommMonoid.maxThreeZeroSumFreeCard G' := by
  rw [AddCommMonoid.maxThreeZeroSumFreeCard_eq_maxZeroSumFreeCard_three,
    AddCommMonoid.maxThreeZeroSumFreeCard_eq_maxZeroSumFreeCard_three]
  exact maxZeroSumFreeCard_eq e 3

end ExtremalInvariance

end AddEquiv

/-! ### 3. Even-Order Finite Abelian Group Decomposition and `|G| / 2` Lower Bound -/

namespace ZMod

section OddResidueProd

private lemma castHom_two_eq_one_iff_odd {k : ℕ} (hk : 1 ≤ k) (x : ZMod (2 ^ k)) :
    ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) x = 1 ↔ Odd (ZMod.val x) := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hcast :
      ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) x = ((ZMod.val x : ℕ) : ZMod 2) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [hcast, Nat.odd_iff]
  have hmod : ZMod.val ((ZMod.val x : ℕ) : ZMod 2) = ZMod.val x % 2 :=
    ZMod.val_natCast (n := 2) (ZMod.val x)
  constructor
  · intro h1
    rw [← hmod, h1]
    rfl
  · intro h1
    apply ZMod.val_injective (n := 2)
    rw [hmod, h1]
    rfl

/-- In `ZMod (2 ^ k) × G'` with `1 ≤ k`, the finset of pairs `(x, g')` whose first coordinate has
odd canonical representative `ZMod.val x` is `3`-zero-sum-free. -/
theorem isThreeZeroSumFree_odd_prod {G' : Type*} [AddCommGroup G'] [Fintype G']
    {k : ℕ} (hk : 1 ≤ k) :
    Finset.IsThreeZeroSumFree
      (Finset.univ.filter fun p : ZMod (2 ^ k) × G' ↦ Odd (ZMod.val p.1)) := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  let ρ : ZMod (2 ^ k) →+ ZMod 2 :=
    (ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)).toAddMonoidHom
  let π : ZMod (2 ^ k) × G' →+ ZMod 2 := ρ.comp (AddMonoidHom.fst (ZMod (2 ^ k)) G')
  have hfilter : (Finset.univ.filter fun p : ZMod (2 ^ k) × G' ↦ Odd (ZMod.val p.1)) =
      Finset.univ.filter (fun p : ZMod (2 ^ k) × G' ↦ π p ∈ ({(1 : ZMod 2)} : Set (ZMod 2))) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff]
    exact (castHom_two_eq_one_iff_odd hk p.1).symm
  rw [hfilter]
  refine Finset.isThreeZeroSumFree_filter_of_map Finset.univ π ?_
  intro x hx y hy z hz
  rw [Set.mem_singleton_iff] at hx hy hz
  subst hx hy hz
  decide

private lemma card_odd_zmod_two_pow {k : ℕ} (hk : 1 ≤ k) :
    #(Finset.univ.filter fun x : ZMod (2 ^ k) ↦ Odd (ZMod.val x)) = 2 ^ (k - 1) := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
    simp [pow_succ']
  refine (Finset.card_bij (fun (j : Fin (2 ^ (k - 1))) _ ↦ ((2 * j.val + 1 : ℕ) : ZMod (2 ^ k)))
    (fun j _ ↦ ?_) (fun i _ j _ hij ↦ ?_) (fun x hx ↦ ?_)).symm.trans (Finset.card_fin _)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt : 2 * j.val + 1 < 2 ^ k := by omega
    rw [ZMod.val_natCast_of_lt hlt]
    exact ⟨j.val, rfl⟩
  · have hlt_i : 2 * i.val + 1 < 2 ^ k := by omega
    have hlt_j : 2 * j.val + 1 < 2 ^ k := by omega
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hlt_i, ZMod.val_natCast_of_lt hlt_j] at hval
    exact Fin.ext (by omega)
  · have hodd : Odd (ZMod.val x) := (Finset.mem_filter.mp hx).2
    have hlt : ZMod.val x < 2 ^ k := ZMod.val_lt x
    rcases hodd with ⟨m, hm⟩
    refine ⟨⟨m, by omega⟩, Finset.mem_univ _, ?_⟩
    rw [← hm, ZMod.natCast_zmod_val]

/-- Cardinality of the odd-residue half-set in `ZMod (2 ^ k) × G'` (`1 ≤ k`). -/
theorem card_odd_prod {G' : Type*} [Fintype G'] {k : ℕ} (hk : 1 ≤ k) :
    #(Finset.univ.filter fun p : ZMod (2 ^ k) × G' ↦ Odd (ZMod.val p.1)) =
      2 ^ (k - 1) * Fintype.card G' := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hprod : (Finset.univ.filter fun p : ZMod (2 ^ k) × G' ↦ Odd (ZMod.val p.1)) =
      (Finset.univ.filter fun x : ZMod (2 ^ k) ↦ Odd (ZMod.val x)) ×ˢ
        (Finset.univ : Finset G') := by
    ext ⟨x, g'⟩
    simp
  rw [hprod, Finset.card_product, card_odd_zmod_two_pow hk, Finset.card_univ]

/-- Twice the cardinality of the odd-residue half-set in `ZMod (2 ^ k) × G'` equals the ambient
cardinality `Fintype.card (ZMod (2 ^ k) × G')`. -/
theorem two_mul_card_odd_prod {G' : Type*} [Fintype G'] {k : ℕ} (hk : 1 ≤ k) :
    2 * #(Finset.univ.filter fun p : ZMod (2 ^ k) × G' ↦ Odd (ZMod.val p.1)) =
      Fintype.card (ZMod (2 ^ k) × G') := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by
    rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
    simp [pow_succ']
  rw [card_odd_prod hk, ← mul_assoc, hpow, Fintype.card_prod, ZMod.card]

end OddResidueProd

end ZMod

namespace AddCommGroup

universe u

/-- Primary `2`-power factor splitting: every finite additive commutative group `G : Type u` of
even cardinality splits as `G ≃+ ZMod (2 ^ k) × G'` for some `1 ≤ k` and some finite additive
commutative group `G' : Type u`. -/
theorem exists_zmod_two_pow_prod_equiv_of_even_card (G : Type u) [AddCommGroup G] [Fintype G]
    (hEven : Even (Fintype.card G)) :
    ∃ (k : ℕ) (G' : Type u) (_ : AddCommGroup G') (_ : Fintype G'),
      1 ≤ k ∧ Nonempty (G ≃+ ZMod (2 ^ k) × G') := by
  classical
  obtain ⟨ι, fι, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let ePi : G ≃+ (∀ i : ι, ZMod (p i ^ e i)) := φ.trans (DirectSum.addEquivProd _)
  have : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  have hcard : Fintype.card G = ∏ i : ι, p i ^ e i := by
    calc
      Fintype.card G = Fintype.card (∀ i : ι, ZMod (p i ^ e i)) := Fintype.card_congr ePi.toEquiv
      _ = ∏ i : ι, Fintype.card (ZMod (p i ^ e i)) := Fintype.card_pi
      _ = ∏ i : ι, p i ^ e i := by simp [ZMod.card]
  have hdvd : 2 ∣ ∏ i : ι, p i ^ e i := hcard ▸ even_iff_two_dvd.mp hEven
  obtain ⟨i₀, _, hi₀⟩ := Prime.exists_mem_finset_dvd Nat.prime_two.prime hdvd
  have he₀ : 1 ≤ e i₀ := by
    by_contra h0
    have hzero : e i₀ = 0 := by omega
    rw [hzero, pow_zero] at hi₀
    omega
  have hp₀ : p i₀ = 2 := by
    have hdvd_p : 2 ∣ p i₀ := Nat.prime_two.dvd_of_dvd_pow hi₀
    exact ((Nat.dvd_prime (hp i₀)).mp hdvd_p |>.resolve_left (by decide)).symm
  let splitEquiv : (∀ i : ι, ZMod (p i ^ e i)) ≃+
      ZMod (p i₀ ^ e i₀) × (∀ j : {i : ι // i ≠ i₀}, ZMod (p j.val ^ e j.val)) :=
    { toEquiv := Equiv.piSplitAt i₀ (fun i ↦ ZMod (p i ^ e i))
      map_add' := fun f g ↦ by ext <;> rfl }
  let zmodCongr : ZMod (p i₀ ^ e i₀) ≃+ ZMod (2 ^ e i₀) :=
    (ZMod.ringEquivCongr (by rw [hp₀])).toAddEquiv
  let G₀ : Type := ∀ j : {i : ι // i ≠ i₀}, ZMod (p j.val ^ e j.val)
  let uliftAddEquiv : G₀ ≃+ ULift.{u} G₀ :=
    { toFun := ULift.up
      invFun := ULift.down
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  refine ⟨e i₀, ULift.{u} G₀, inferInstance, inferInstance, he₀,
    ⟨ePi.trans (splitEquiv.trans (zmodCongr.prodCongr uliftAddEquiv))⟩⟩

/-- Every finite additive commutative group `G` of even order contains a `3`-zero-sum-free subset
`H` satisfying `2 * #H = Fintype.card G` and `#H = Fintype.card G / 2`. -/
theorem exists_isThreeZeroSumFree_card_eq_half_of_even_card {G : Type*} [AddCommGroup G]
    [Fintype G] (hEven : Even (Fintype.card G)) :
    ∃ H : Finset G,
      Finset.IsThreeZeroSumFree H ∧ 2 * #H = Fintype.card G ∧ #H = Fintype.card G / 2 := by
  obtain ⟨k, G', _, _, hk, ⟨e⟩⟩ := exists_zmod_two_pow_prod_equiv_of_even_card G hEven
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  let H' : Finset (ZMod (2 ^ k) × G') :=
    Finset.univ.filter fun p : ZMod (2 ^ k) × G' ↦ Odd (ZMod.val p.1)
  let H : Finset G := H'.map e.symm.toEmbedding
  have hH : Finset.IsThreeZeroSumFree H :=
    (AddEquiv.isThreeZeroSumFree_map_iff e.symm).mpr (ZMod.isThreeZeroSumFree_odd_prod hk)
  have h2card : 2 * #H = Fintype.card G := by
    rw [Finset.card_map, ZMod.two_mul_card_odd_prod hk]
    exact Fintype.card_congr e.symm.toEquiv
  exact ⟨H, hH, h2card, by omega⟩

/-- Lower bound `Fintype.card G / 2 ≤ maxThreeZeroSumFreeCard G` for every finite additive
commutative group `G` of even cardinality. -/
theorem div_two_le_maxThreeZeroSumFreeCard_of_even_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hEven : Even (Fintype.card G)) :
    Fintype.card G / 2 ≤ AddCommMonoid.maxThreeZeroSumFreeCard G := by
  obtain ⟨H, hH, _, hcard⟩ := exists_isThreeZeroSumFree_card_eq_half_of_even_card hEven
  exact hcard ▸ hH.card_le_maxThreeZeroSumFreeCard

/-! ### 4. Elementary Two-Torsion Upper Bound and Exact `(Fin n → ZMod 2)` Value -/

section TwoTorsion
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- In a finite elementary `2`-torsion abelian group (`∀ x : G, 2 • x = 0`), every
`3`-zero-sum-free subset `H` avoiding `0` has cardinality at most `Fintype.card G / 2`. -/
theorem card_le_half_of_two_nsmul_eq_zero_of_zero_notMem (h2 : ∀ x : G, 2 • x = 0)
    {H : Finset G} (hH : Finset.IsThreeZeroSumFree H) (h0 : (0 : G) ∉ H) :
    #H ≤ Fintype.card G / 2 := by
  classical
  by_cases hne : H.Nonempty
  · obtain ⟨v, hvH⟩ := hne
    have hv0 : v ≠ 0 := fun hv ↦ h0 (hv ▸ hvH)
    have hneg : ∀ x : G, -x = x := fun x ↦ by
      symm
      rw [← add_eq_zero_iff_eq_neg, ← two_nsmul]
      exact h2 x
    let P : Finset G := {0, v}
    let U : Finset G := Finset.univ \ P
    have hPcard : #P = 2 := Finset.card_pair hv0.symm
    have hUcard : #U = Fintype.card G - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, hPcard]
    have hGge2 : 2 ≤ Fintype.card G := hPcard ▸ Finset.card_le_univ P
    let A : Finset G := H ∩ U
    let τ : G ↪ G := ⟨fun x ↦ x + v, fun x y hxy ↦ add_right_cancel hxy⟩
    have hτU : A.map τ ⊆ U := by
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨x, hxA, rfl⟩
      have hxU : x ∈ U := (Finset.mem_inter.mp hxA).2
      have hx0 : x ≠ 0 := by
        intro hx0; apply (Finset.mem_sdiff.mp hxU).2; simp [P, hx0]
      have hxv : x ≠ v := by
        intro hxv; apply (Finset.mem_sdiff.mp hxU).2; simp [P, hxv]
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun hsum0 ↦ hxv ?_, fun hsumv ↦ hx0 ?_⟩
      · have : x = -v := eq_neg_of_add_eq_zero_left hsum0
        rwa [hneg v] at this
      · exact add_right_cancel (hsumv.trans (zero_add v).symm)
    have hdisj : Disjoint A (A.map τ) := by
      refine Finset.disjoint_left.mpr fun y hyA hyτ ↦ ?_
      rcases Finset.mem_map.mp hyτ with ⟨x, hxA, rfl⟩
      have hxH : x ∈ H := (Finset.mem_inter.mp hxA).1
      have hxU : x ∈ U := (Finset.mem_inter.mp hxA).2
      have hxvH : x + v ∈ H := (Finset.mem_inter.mp hyA).1
      have hx0 : x ≠ 0 := fun h ↦ (Finset.mem_sdiff.mp hxU).2 (by simp [P, h])
      have hxv : x ≠ v := fun h ↦ (Finset.mem_sdiff.mp hxU).2 (by simp [P, h])
      have hx_ne_xv : x ≠ x + v := fun h ↦ hv0 (add_left_cancel (h.symm.trans (add_zero x).symm))
      have hxv_ne_v : x + v ≠ v := fun h ↦ hx0 (add_right_cancel (h.trans (zero_add v).symm))
      have hsum : x + (x + v) + v = 0 := by
        calc
          x + (x + v) + v = (x + x) + (v + v) := by abel
          _ = 2 • x + 2 • v := by rw [two_nsmul, two_nsmul]
          _ = 0 := by rw [h2 x, h2 v, add_zero]
      exact (Finset.isThreeZeroSumFree_def H).mp hH hxH hxvH hvH hx_ne_xv hxv hxv_ne_v hsum
    have h2A : 2 * #A ≤ Fintype.card G - 2 := by
      have hunion : #(A ∪ A.map τ) ≤ #U :=
        Finset.card_le_card (Finset.union_subset Finset.inter_subset_right hτU)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hUcard] at hunion
      omega
    have hHP : H ∩ P = {v} := by
      ext x
      simp only [P, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxH, rfl | rfl⟩
        · exact False.elim (h0 hxH)
        · rfl
      · rintro rfl
        exact ⟨hvH, Or.inr rfl⟩
    have hHpart : #H = #(H ∩ P) + #A := by
      have hunion : H = (H ∩ P) ∪ A := by
        ext x
        simp only [A, U, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        tauto
      have hdPU : Disjoint (H ∩ P) A :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
      conv_lhs => rw [hunion]
      exact Finset.card_union_of_disjoint hdPU
    rw [hHpart, hHP, Finset.card_singleton]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- In a finite elementary `2`-torsion abelian group (`∀ x : G, 2 • x = 0`), every
`3`-zero-sum-free subset `H` satisfies `#H ≤ Fintype.card G / 2 + 1`. -/
theorem card_le_half_add_one_of_two_nsmul_eq_zero (h2 : ∀ x : G, 2 • x = 0)
    {H : Finset G} (hH : Finset.IsThreeZeroSumFree H) :
    #H ≤ Fintype.card G / 2 + 1 := by
  classical
  have hH' : Finset.IsThreeZeroSumFree (H.erase 0) := hH.subset (Finset.erase_subset 0 H)
  have hle := card_le_half_of_two_nsmul_eq_zero_of_zero_notMem h2 hH' (Finset.notMem_erase 0 H)
  have herase : #H ≤ #(H.erase 0) + 1 := by
    by_cases h0 : (0 : G) ∈ H
    · rw [Finset.card_erase_add_one h0]
    · rw [Finset.erase_eq_of_notMem h0]
      omega
  omega

/-- Extremal upper bound `maxThreeZeroSumFreeCard G ≤ Fintype.card G / 2 + 1` in any finite
elementary `2`-torsion abelian group. -/
theorem maxThreeZeroSumFreeCard_le_half_add_one_of_two_nsmul_eq_zero (h2 : ∀ x : G, 2 • x = 0) :
    AddCommMonoid.maxThreeZeroSumFreeCard G ≤ Fintype.card G / 2 + 1 :=
  AddCommMonoid.maxThreeZeroSumFreeCard_le_iff.mpr fun _ hH ↦
    card_le_half_add_one_of_two_nsmul_eq_zero h2 hH

end TwoTorsion

/-! ### 5. Costello's Exponent-Four Pair-Counting Inequality -/

/-- **Costello's exponent-`4` pair-counting inequality**: in any finite additive commutative group
`G` satisfying `∀ x : G, 4 • x = 0`, every `3`-zero-sum-free subset `H : Finset G` satisfies
`2 * (#H) ^ 2 ≤ Fintype.card G * #H + 3 * #(H.filter fun x ↦ 2 • x ∈ H)`. -/
theorem two_mul_card_sq_le_of_four_nsmul_eq_zero {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (h4 : ∀ x : G, 4 • x = 0) {H : Finset G} (hH : Finset.IsThreeZeroSumFree H) :
    2 * (#H) ^ 2 ≤ Fintype.card G * #H + 3 * #(H.filter fun x ↦ 2 • x ∈ H) := by
  by_cases hH0 : #H = 0
  · simp [hH0]
  · have hHpos : 1 ≤ #H := Nat.pos_of_ne_zero hH0
    have hHle : #H ≤ Fintype.card G := Finset.card_le_univ H
    have hneg2 : ∀ x : G, -((2 : ℕ) • x) = (2 : ℕ) • x := fun x ↦ by
      symm
      rw [← add_eq_zero_iff_eq_neg, ← add_nsmul x 2 2]
      exact h4 x
    let Pin : Finset (G × G) := H.offDiag.filter fun p ↦ -(p.1 + p.2) ∈ H
    let Pout : Finset (G × G) := H.offDiag.filter fun p ↦ -(p.1 + p.2) ∉ H
    let A : Finset G := H.filter fun x ↦ 2 • x ∈ H
    let B : Finset G := H.filter fun x ↦ 2 • x ∉ H
    have hPpart : #Pin + #Pout = #H * #H - #H := by
      have h := Finset.card_filter_add_card_filter_not
        (s := H.offDiag) (fun p : G × G ↦ -(p.1 + p.2) ∈ H)
      simpa [Pin, Pout, Finset.offDiag_card] using h
    have hABpart : #A + #B = #H :=
      Finset.card_filter_add_card_filter_not (s := H) (fun x : G ↦ 2 • x ∈ H)
    have hPin_sub : Pin ⊆ A.image (fun x ↦ (x, 2 • x)) ∪ A.image (fun y ↦ (2 • y, y)) := by
      intro ⟨x, y⟩ hp
      have hp' := Finset.mem_filter.mp hp
      obtain ⟨hxH, hyH, hxy⟩ := Finset.mem_offDiag.mp hp'.1
      have hzH : -(x + y) ∈ H := hp'.2
      have hsum0 : x + y + -(x + y) = 0 := add_neg_cancel (x + y)
      by_cases hzx : -(x + y) = x
      · have hy2x : y = 2 • x := by
          have h1 : x + y = -x := neg_eq_iff_eq_neg.mp hzx
          have h2 : y = -x + -x := eq_neg_add_of_add_eq (by simpa [add_comm] using h1)
          rw [h2, ← neg_add, ← two_nsmul, hneg2]
        have hxA : x ∈ A := Finset.mem_filter.mpr ⟨hxH, hy2x ▸ hyH⟩
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨x, hxA, by rw [hy2x]⟩))
      · by_cases hzy : -(x + y) = y
        · have hx2y : x = 2 • y := by
            have h1 : x + y = -y := neg_eq_iff_eq_neg.mp hzy
            have h2 : x = -y + -y := eq_add_neg_of_add_eq h1
            rw [h2, ← neg_add, ← two_nsmul, hneg2]
          have hyA : y ∈ A := Finset.mem_filter.mpr ⟨hyH, hx2y ▸ hxH⟩
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨y, hyA, by rw [hx2y]⟩))
        · exact False.elim
            ((Finset.isThreeZeroSumFree_def H).mp hH hxH hyH hzH hxy (Ne.symm hzx)
              (Ne.symm hzy) hsum0)
    have hPin_le : #Pin ≤ 2 * #A := by
      calc
        #Pin ≤ #(A.image (fun x ↦ (x, 2 • x)) ∪ A.image (fun y ↦ (2 • y, y))) :=
          Finset.card_le_card hPin_sub
        _ ≤ #(A.image (fun x ↦ (x, 2 • x))) + #(A.image (fun y ↦ (2 • y, y))) :=
          Finset.card_union_le _ _
        _ ≤ #A + #A := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * #A := by omega
    let Φ : G × G ↪ G × G :=
      ⟨fun p ↦ (-(p.1 + p.2), p.1), fun p q hpq ↦ by
        have h1 : p.1 = q.1 := (Prod.mk.inj hpq).2
        have h0 : -(p.1 + p.2) = -(q.1 + q.2) := (Prod.mk.inj hpq).1
        have hsum : p.1 + p.2 = q.1 + q.2 := neg_inj.mp h0
        rw [h1] at hsum
        exact Prod.ext h1 (add_left_cancel hsum)⟩
    let Ψ : G ↪ G × G :=
      ⟨fun x ↦ (-(2 • x), x), fun x y hxy ↦ (Prod.mk.inj hxy).2⟩
    let Target : Finset (G × G) := (Finset.univ \ H) ×ˢ H
    have hΦsub : Pout.map Φ ⊆ Target := by
      intro q hq
      rcases Finset.mem_map.mp hq with ⟨⟨x, y⟩, hp, rfl⟩
      have hp' := Finset.mem_filter.mp hp
      obtain ⟨hxH, _, _⟩ := Finset.mem_offDiag.mp hp'.1
      exact Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp'.2⟩, hxH⟩
    have hΨsub : B.map Ψ ⊆ Target := by
      intro q hq
      rcases Finset.mem_map.mp hq with ⟨x, hxB, rfl⟩
      obtain ⟨hxH, hx2⟩ := Finset.mem_filter.mp hxB
      refine Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hxH⟩
      change -(2 • x) ∉ H
      rwa [hneg2 x]
    have hdisj : Disjoint (Pout.map Φ) (B.map Ψ) := by
      refine Finset.disjoint_left.mpr fun q hq1 hq2 ↦ ?_
      rcases Finset.mem_map.mp hq1 with ⟨⟨x, y⟩, hp, rfl⟩
      rcases Finset.mem_map.mp hq2 with ⟨x', _, heq⟩
      have hxx' : x' = x := (Prod.mk.inj heq).2
      have hfst : -(2 • x') = -(x + y) := (Prod.mk.inj heq).1
      rw [hxx', two_nsmul] at hfst
      have hyx : y = x := add_left_cancel (neg_inj.mp hfst).symm
      exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.2 hyx.symm
    have hPoutB_le : #Pout + #B ≤ (Fintype.card G - #H) * #H := by
      have hunion : #(Pout.map Φ ∪ B.map Ψ) ≤ #Target :=
        Finset.card_le_card (Finset.union_subset hΦsub hΨsub)
      have hTcard : #Target = (Fintype.card G - #H) * #H := by
        rw [Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ H),
          Finset.card_univ]
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hTcard] at hunion
      exact hunion
    have hPpart' : #Pin + #Pout + #H = (#H) ^ 2 := by
      have hHH : #H ≤ #H * #H := Nat.le_mul_of_pos_left #H hHpos
      rw [sq]
      omega
    have hPoutB_le' : #Pout + #B + (#H) ^ 2 ≤ Fintype.card G * #H := by
      have hexpand : (Fintype.card G - #H) * #H + (#H) ^ 2 = Fintype.card G * #H := by
        rw [sq, ← Nat.add_mul, Nat.sub_add_cancel hHle]
      omega
    change 2 * (#H) ^ 2 ≤ Fintype.card G * #H + 3 * #A
    omega

end AddCommGroup

/-! ### 6. Exact Hypercube Value and Cyclic Benchmarks on `ZMod 3` and `ZMod 4` -/

namespace ZMod

private lemma two_nsmul_zmod_two (a : ZMod 2) : 2 • a = 0 := by
  revert a; decide

private lemma eq_zero_of_ne_one_zmod_two {a : ZMod 2} (ha : a ≠ 1) : a = 0 := by
  revert a ha; decide

/-- For every `n ≥ 1`, the maximum `3`-zero-sum-free subset size in `(Fin n → ZMod 2)` is
`2 ^ (n - 1) + 1`, attained by adjoining `0` to the odd-weight affine hyperplane
`{v | ∑ i, v i = 1}`. -/
theorem maxThreeZeroSumFreeCard_fin_two (n : ℕ) [NeZero n] :
    AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 2) = 2 ^ (n - 1) + 1 := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h2 : ∀ v : Fin n → ZMod 2, 2 • v = 0 := fun v ↦ by
    ext i
    exact two_nsmul_zmod_two (v i)
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
    simp [pow_succ']
  have hcardV : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp
  apply le_antisymm
  · have hle := AddCommGroup.maxThreeZeroSumFreeCard_le_half_add_one_of_two_nsmul_eq_zero
      (G := Fin n → ZMod 2) h2
    rw [hcardV, hpow] at hle
    omega
  · let W1 : Finset (Fin n → ZMod 2) := Finset.univ.filter fun v ↦ ∑ i, v i = 1
    let W0 : Finset (Fin n → ZMod 2) := Finset.univ.filter fun v ↦ ∑ i, v i ≠ 1
    let i0 : Fin n := ⟨0, hn⟩
    let e0 : Fin n → ZMod 2 := Pi.single i0 1
    have he0_sum : ∑ i, e0 i = 1 := by simp [e0]
    have hbij : #W1 = #W0 := by
      refine Finset.card_bij (fun v _ ↦ v + e0) (fun v hv ↦ ?_) (fun u _ v _ huv ↦ ?_)
        (fun w hw ↦ ?_)
      · simp only [W0, Finset.mem_filter, Finset.mem_univ, true_and]
        have hv1 : ∑ i, v i = 1 := (Finset.mem_filter.mp hv).2
        rw [Pi.add_def, Finset.sum_add_distrib, hv1, he0_sum]
        decide
      · exact add_right_cancel huv
      · have hw0 : ∑ i, w i = 0 := eq_zero_of_ne_one_zmod_two (Finset.mem_filter.mp hw).2
        refine ⟨w + e0, ?_, ?_⟩
        · simp only [W1, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Pi.add_def, Finset.sum_add_distrib, hw0, he0_sum, zero_add]
        · rw [add_assoc, ← two_nsmul, h2 e0, add_zero]
    have hpart : #W1 + #W0 = 2 ^ n := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n → ZMod 2))) (fun v : Fin n → ZMod 2 ↦ ∑ i, v i = 1)
      simpa [W1, W0, hcardV] using h
    have hW1card : #W1 = 2 ^ (n - 1) := by omega
    have h0not : (0 : Fin n → ZMod 2) ∉ W1 := by simp [W1]
    let H : Finset (Fin n → ZMod 2) := insert 0 W1
    have hHcard : #H = 2 ^ (n - 1) + 1 := by
      rw [Finset.card_insert_of_notMem h0not, hW1card]
    have hHzsf : Finset.IsThreeZeroSumFree H := by
      rw [Finset.isThreeZeroSumFree_def]
      intro x hx y hy z hz hxy hxz hyz hsum
      have hneg : ∀ w : Fin n → ZMod 2, -w = w := fun w ↦ by
        symm
        rw [← add_eq_zero_iff_eq_neg, ← two_nsmul]
        exact h2 w
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · rw [zero_add] at hsum
        exact hyz ((eq_neg_of_add_eq_zero_left hsum).trans (hneg z))
      · rcases Finset.mem_insert.mp hy with rfl | hy1
        · rw [add_zero] at hsum
          exact hxz ((eq_neg_of_add_eq_zero_left hsum).trans (hneg z))
        · rcases Finset.mem_insert.mp hz with rfl | hz1
          · rw [add_zero] at hsum
            exact hxy ((eq_neg_of_add_eq_zero_left hsum).trans (hneg y))
          · have hsum_eval : ∑ i, (x + y + z) i = 0 := by
              rw [hsum]
              simp
            rw [Pi.add_def, Pi.add_def, Finset.sum_add_distrib, Finset.sum_add_distrib,
              (Finset.mem_filter.mp hx1).2, (Finset.mem_filter.mp hy1).2,
              (Finset.mem_filter.mp hz1).2] at hsum_eval
            exact absurd hsum_eval (by decide)
    exact hHcard ▸ hHzsf.card_le_maxThreeZeroSumFreeCard

/-- Positive benchmark on `ZMod 3`: the maximum `3`-zero-sum-free subset size in `ZMod 3` is `2`. -/
theorem maxThreeZeroSumFreeCard_three :
    AddCommMonoid.maxThreeZeroSumFreeCard (ZMod 3) = 2 := by
  apply le_antisymm
  · rw [AddCommMonoid.maxThreeZeroSumFreeCard_le_iff]
    intro H hH
    by_contra! hgt
    have hle : #H ≤ #(Finset.univ : Finset (ZMod 3)) := Finset.card_le_univ H
    have hcard3 : #(Finset.univ : Finset (ZMod 3)) = 3 := by simp
    have heq : H = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ H) (by omega)
    subst heq
    have hnot : ¬ Finset.IsThreeZeroSumFree (Finset.univ : Finset (ZMod 3)) := by decide
    exact hnot hH
  · have hpair : Finset.IsThreeZeroSumFree ({0, 1} : Finset (ZMod 3)) := by decide
    have hle := hpair.card_le_maxThreeZeroSumFreeCard
    have hcard : #({0, 1} : Finset (ZMod 3)) = 2 := by decide
    rwa [hcard] at hle

/-- Positive benchmark on `ZMod 4`: the subset `{1, 2, 3}` of all nonzero residues in `ZMod 4` is
`3`-zero-sum-free (avoiding `0` while exceeding `Fintype.card (ZMod 4) / 2 = 2`, witnessing
sharpness of the `2`-torsion hypothesis in
`AddCommGroup.card_le_half_of_two_nsmul_eq_zero_of_zero_notMem`). -/
theorem isThreeZeroSumFree_zmod_four_nonzero :
    Finset.IsThreeZeroSumFree ({1, 2, 3} : Finset (ZMod 4)) := by decide

/-- Negative benchmark on `ZMod 4`: the `3`-element subset `{0, 1, 3}` is not `3`-zero-sum-free
since `0 + 1 + 3 = 0` in `ZMod 4`. -/
theorem not_isThreeZeroSumFree_zmod_four_zero_one_three :
    ¬ Finset.IsThreeZeroSumFree ({0, 1, 3} : Finset (ZMod 4)) := by decide

/-- Exact benchmark evaluation `maxThreeZeroSumFreeCard (ZMod 4) = 3`. -/
theorem maxThreeZeroSumFreeCard_four :
    AddCommMonoid.maxThreeZeroSumFreeCard (ZMod 4) = 3 := by
  apply le_antisymm
  · rw [AddCommMonoid.maxThreeZeroSumFreeCard_le_iff]
    intro H hH
    by_contra! hgt
    have hle : #H ≤ #(Finset.univ : Finset (ZMod 4)) := Finset.card_le_univ H
    have hcard4 : #(Finset.univ : Finset (ZMod 4)) = 4 := by simp
    have heq : H = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ H) (by omega)
    subst heq
    have hnot : ¬ Finset.IsThreeZeroSumFree (Finset.univ : Finset (ZMod 4)) :=
      fun huniv ↦ not_isThreeZeroSumFree_zmod_four_zero_one_three
        (huniv.subset (Finset.subset_univ _))
    exact hnot hH
  · have hle := isThreeZeroSumFree_zmod_four_nonzero.card_le_maxThreeZeroSumFreeCard
    have hcard : #({1, 2, 3} : Finset (ZMod 4)) = 3 := by decide
    rwa [hcard] at hle

end ZMod

end PaperLib

end
