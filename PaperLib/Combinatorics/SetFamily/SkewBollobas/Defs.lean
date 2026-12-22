module

public import PaperLib.Combinatorics.SetFamily.SetPair
public import PaperLib.Combinatorics.SetFamily.SkewTwoFamilies
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Finsupp.Supported

import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Skew Bollobás Systems of Sets and Subspaces

This module defines ordered skew Bollobás systems of finite sets, Bollobás and skew Bollobás
systems of subspaces over division rings, finitely supported coordinate-subspace realizations,
the upper-triangular exterior-algebra linear independence criterion, and concrete `[Nontrivial]`
separation witnesses:

1. **Ordered skew Bollobás set systems**: `Finset.IsOrderedSkewBollobas` over an arbitrary
   preordered index type `ι` and ground type `α` (without finiteness or decidable equality on `α`),
   its intermediate position strictly between symmetric `Finset.IsCrossDisjointPairs` and unordered
   `Finset.IsSkewCrossDisjointPairs`, monotone/antitone pullbacks, `Fin.rev` reversal, enlargement,
   and uniform size padding in `α ⊕ (Fin m × Bool × ℕ)`.
2. **Bollobás and skew Bollobás subspace systems**: `Submodule.IsBollobasSystem` and
   `Submodule.IsSkewBollobasSystem` over any division ring `F`, functoriality along injective
   `F`-linear maps, `Module.finrank` characterizations for finite-dimensional subspaces, and exact
   coordinate-subspace realizations via `Finsupp.supported`.
3. **Triangular exterior-algebra linear independence**: `LinearIndependent F u` in
   `ExteriorAlgebra F V` and `⋀[F]^a V` from `u i * v i ≠ 0` and `u i * v j = 0` (`i < j`),
   together with the binomial dimension bound `m ≤ (Module.finrank F V).choose a`.
4. **Separation witnesses**: concrete `[Nontrivial]` witnesses separating `IsOrderedSkewBollobas`
   from both `IsCrossDisjointPairs` and `IsSkewCrossDisjointPairs`, refuting the nonuniform
   LYM-type reciprocal-binomial sum bound for ordered skew systems, and separating
   `Submodule.IsSkewBollobasSystem` from `Submodule.IsBollobasSystem`.

## Main declarations

- `Finset.IsOrderedSkewBollobas`, `Finset.isOrderedSkewBollobas_def`,
  `Finset.isOrderedSkewBollobas_iff`, `Finset.IsOrderedSkewBollobas.disjoint`,
  `Finset.IsOrderedSkewBollobas.not_disjoint`,
  `Finset.IsOrderedSkewBollobas.of_isCrossDisjointPairs`,
  `Finset.IsOrderedSkewBollobas.isSkewCrossDisjointPairs`,
  `Finset.IsOrderedSkewBollobas.comp_strictMono`,
  `Finset.IsOrderedSkewBollobas.comp_strictAnti`,
  `Finset.IsOrderedSkewBollobas.reverse`, `Finset.IsOrderedSkewBollobas.mono`,
  `Finset.IsOrderedSkewBollobas.map_embedding`,
  `Finset.IsOrderedSkewBollobas.exists_card_eq_of_le`: ordered skew Bollobás set systems and API.
- `Submodule.IsBollobasSystem`, `Submodule.isBollobasSystem_def`,
  `Submodule.isBollobasSystem_iff`, `Submodule.IsBollobasSystem.disjoint`,
  `Submodule.IsBollobasSystem.not_disjoint`, `Submodule.IsBollobasSystem.symm`,
  `Submodule.IsBollobasSystem.comp_injective`,
  `Submodule.IsBollobasSystem.isSkewBollobasSystem`,
  `Submodule.IsBollobasSystem.map_of_injective`,
  `Submodule.isBollobasSystem_map_iff_of_injective`,
  `Submodule.isBollobasSystem_iff_finrank`: Bollobás subspace systems and API.
- `Submodule.IsSkewBollobasSystem`, `Submodule.isSkewBollobasSystem_def`,
  `Submodule.isSkewBollobasSystem_iff`, `Submodule.IsSkewBollobasSystem.disjoint`,
  `Submodule.IsSkewBollobasSystem.not_disjoint`,
  `Submodule.IsSkewBollobasSystem.comp_strictMono`,
  `Submodule.IsSkewBollobasSystem.comp_strictAnti`,
  `Submodule.IsSkewBollobasSystem.reverse`,
  `Submodule.IsSkewBollobasSystem.map_of_injective`,
  `Submodule.isSkewBollobasSystem_map_iff_of_injective`,
  `Submodule.isSkewBollobasSystem_iff_finrank`: skew Bollobás subspace systems and API.
- `Finsupp.finiteDimensional_supported_finset`, `Finsupp.finrank_supported_finset`,
  `Finsupp.isBollobasSystem_supported_iff`, `Finsupp.isSkewBollobasSystem_supported_iff`:
  coordinate-subspace realization of set-pair systems.
- `ExteriorAlgebra.linearIndependent_of_mul_ne_zero_of_lt_eq_zero`,
  `exteriorPower.linearIndependent_of_coe_mul_ne_zero_of_lt_eq_zero`,
  `exteriorPower.card_le_choose_of_coe_mul_ne_zero_of_lt_eq_zero`: upper-triangular wedge linear
  independence criteria.
- `Finset.exists_isOrderedSkewBollobas_not_isCrossDisjointPairs`,
  `Finset.exists_isSkewCrossDisjointPairs_forall_not_isOrderedSkewBollobas`,
  `Finset.exists_isOrderedSkewBollobas_sum_inv_choose_gt_one`,
  `Submodule.exists_isSkewBollobasSystem_not_isBollobasSystem`: `[Nontrivial]` separation witnesses.

## References

* Erfei Yue, Benjian Lv, Péter Sziklai, Kaishun Wang, *A Bollob\'ass-type theorem on singular
  linear spaces*, arXiv:2408.05630 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Finset

section OrderedSkewBollobas

variable {α ι : Type*}

/-- An indexed family `(A i, B i)` of pairs of finite subsets of `α` over a preordered index type
`ι` is an *ordered skew Bollobás system* if `Disjoint (A i) (B i)` for every `i` and
`¬ Disjoint (A i) (B j)` whenever `i < j`. -/
def IsOrderedSkewBollobas [Preorder ι] (A B : ι → Finset α) : Prop :=
  (∀ i, Disjoint (A i) (B i)) ∧ ∀ ⦃i j : ι⦄, i < j → ¬ Disjoint (A i) (B j)

/-- Definitional unfolding of `Finset.IsOrderedSkewBollobas`. -/
lemma isOrderedSkewBollobas_def [Preorder ι] (A B : ι → Finset α) :
    IsOrderedSkewBollobas A B =
      ((∀ i, Disjoint (A i) (B i)) ∧ ∀ ⦃i j : ι⦄, i < j → ¬ Disjoint (A i) (B j)) :=
  propext Iff.rfl

/-- Characterization of `Finset.IsOrderedSkewBollobas` by diagonal disjointness and strict
upper-triangular non-disjointness. -/
@[simp, grind =]
lemma isOrderedSkewBollobas_iff [Preorder ι] {A B : ι → Finset α} :
    IsOrderedSkewBollobas A B ↔
      (∀ i, Disjoint (A i) (B i)) ∧ ∀ ⦃i j : ι⦄, i < j → ¬ Disjoint (A i) (B j) :=
  Iff.rfl

/-- In an ordered skew Bollobás family `(A, B)`, each diagonal pair `(A i, B i)` is disjoint. -/
lemma IsOrderedSkewBollobas.disjoint [Preorder ι] {A B : ι → Finset α}
    (h : IsOrderedSkewBollobas A B) (i : ι) : Disjoint (A i) (B i) :=
  h.1 i

/-- In an ordered skew Bollobás family `(A, B)`, strictly ordered indices `i < j` satisfy
`¬ Disjoint (A i) (B j)`. -/
lemma IsOrderedSkewBollobas.not_disjoint [Preorder ι] {A B : ι → Finset α}
    (h : IsOrderedSkewBollobas A B) {i j : ι} (hij : i < j) : ¬ Disjoint (A i) (B j) :=
  h.2 hij

/-- Every symmetric cross-disjoint pair family is an ordered skew Bollobás system for any preorder
on the index type `ι`. -/
theorem IsOrderedSkewBollobas.of_isCrossDisjointPairs [Preorder ι] {A B : ι → Finset α}
    (h : PaperLib.Finset.IsCrossDisjointPairs A B) : IsOrderedSkewBollobas A B :=
  ⟨h.disjoint, fun _ _ hij ↦ h.not_disjoint hij.ne⟩

/-- Over a linearly ordered index type `ι`, every ordered skew Bollobás system is a skew
cross-disjoint pair family. -/
theorem IsOrderedSkewBollobas.isSkewCrossDisjointPairs [LinearOrder ι] {A B : ι → Finset α}
    (h : IsOrderedSkewBollobas A B) : IsSkewCrossDisjointPairs A B := by
  refine isSkewCrossDisjointPairs_iff.2 ⟨h.disjoint, fun i j hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Or.inl (h.not_disjoint hlt)
  · exact Or.inr (h.not_disjoint hgt)

/-- Pulling back an ordered skew Bollobás system along a strictly monotone map preserves
`Finset.IsOrderedSkewBollobas`. -/
theorem IsOrderedSkewBollobas.comp_strictMono {ι' : Type*} [Preorder ι] [Preorder ι']
    {A B : ι → Finset α} (h : IsOrderedSkewBollobas A B) {e : ι' → ι} (he : StrictMono e) :
    IsOrderedSkewBollobas (A ∘ e) (B ∘ e) :=
  ⟨fun i ↦ h.disjoint (e i), fun _ _ hij ↦ h.not_disjoint (he hij)⟩

/-- Pulling back along a strictly antitone map while swapping `A` and `B` preserves
`Finset.IsOrderedSkewBollobas`. -/
theorem IsOrderedSkewBollobas.comp_strictAnti {ι' : Type*} [Preorder ι] [Preorder ι']
    {A B : ι → Finset α} (h : IsOrderedSkewBollobas A B) {e : ι' → ι} (he : StrictAnti e) :
    IsOrderedSkewBollobas (B ∘ e) (A ∘ e) :=
  ⟨fun i ↦ (h.disjoint (e i)).symm, fun _ _ hij hdisj ↦ h.not_disjoint (he hij) hdisj.symm⟩

/-- Reversing the index order on `Fin m` via `Fin.rev` while swapping `A` and `B` preserves
`Finset.IsOrderedSkewBollobas`. -/
theorem IsOrderedSkewBollobas.reverse {m : ℕ} {A B : Fin m → Finset α}
    (h : IsOrderedSkewBollobas A B) :
    IsOrderedSkewBollobas (B ∘ Fin.rev) (A ∘ Fin.rev) :=
  h.comp_strictAnti fun _ _ hij ↦ Fin.rev_lt_rev.2 hij

/-- Enlarging `A i ⊆ A' i` and `B i ⊆ B' i` while maintaining diagonal disjointness
`Disjoint (A' i) (B' i)` preserves `Finset.IsOrderedSkewBollobas`. -/
theorem IsOrderedSkewBollobas.mono [Preorder ι] {A B A' B' : ι → Finset α}
    (h : IsOrderedSkewBollobas A B) (hA : ∀ i, A i ⊆ A' i) (hB : ∀ i, B i ⊆ B' i)
    (hdisj : ∀ i, Disjoint (A' i) (B' i)) : IsOrderedSkewBollobas A' B' :=
  ⟨hdisj, fun i j hij hAB' ↦ h.not_disjoint hij (hAB'.mono (hA i) (hB j))⟩

private lemma disjoint_map_iff {β : Type*} (f : α ↪ β) (s t : Finset α) :
    Disjoint (s.map f) (t.map f) ↔ Disjoint s t := by
  simp only [Finset.disjoint_left, Finset.mem_map]
  constructor
  · intro h x hxs hxt
    exact h ⟨x, hxs, rfl⟩ ⟨x, hxt, rfl⟩
  · rintro h _ ⟨x, hxs, rfl⟩ ⟨y, hyt, hyx⟩
    exact h hxs (f.injective hyx ▸ hyt)

/-- Pushing forward an ordered skew Bollobás system along an embedding `f : α ↪ β` preserves
`Finset.IsOrderedSkewBollobas`. -/
theorem IsOrderedSkewBollobas.map_embedding {β : Type*} [Preorder ι] {A B : ι → Finset α}
    (h : IsOrderedSkewBollobas A B) (f : α ↪ β) :
    IsOrderedSkewBollobas (fun i ↦ (A i).map f) (fun i ↦ (B i).map f) := by
  refine ⟨fun i ↦ (disjoint_map_iff f _ _).2 (h.disjoint i), fun i j hij ↦ ?_⟩
  rw [disjoint_map_iff]
  exact h.not_disjoint hij

/-- Uniform padding for ordered skew Bollobás set systems: any `Fin m`-indexed ordered skew
Bollobás family `(A, B)` on `α` with `#(A i) ≤ a` and `#(B i) ≤ b` extends inside
`α ⊕ (Fin m × Bool × ℕ)` to an ordered skew Bollobás family `(A', B')` of exact cardinalities
`#(A' i) = a` and `#(B' i) = b`. -/
theorem IsOrderedSkewBollobas.exists_card_eq_of_le {m a b : ℕ} {A B : Fin m → Finset α}
    (h : IsOrderedSkewBollobas A B) (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) ≤ b) :
    ∃ A' B' : Fin m → Finset (α ⊕ (Fin m × Bool × ℕ)),
      IsOrderedSkewBollobas A' B' ∧ (∀ i, #(A' i) = a) ∧ ∀ i, #(B' i) = b := by
  classical
  let padEmb (i : Fin m) (flag : Bool) : ℕ ↪ α ⊕ (Fin m × Bool × ℕ) :=
    ⟨fun t ↦ Sum.inr (i, flag, t), fun t₁ t₂ ht ↦ by
      cases Sum.inr.inj ht
      rfl⟩
  let padA (i : Fin m) : Finset (α ⊕ (Fin m × Bool × ℕ)) :=
    (Finset.range (a - #(A i))).map (padEmb i false)
  let padB (i : Fin m) : Finset (α ⊕ (Fin m × Bool × ℕ)) :=
    (Finset.range (b - #(B i))).map (padEmb i true)
  let A' (i : Fin m) : Finset (α ⊕ (Fin m × Bool × ℕ)) :=
    (A i).map Function.Embedding.inl ∪ padA i
  let B' (i : Fin m) : Finset (α ⊕ (Fin m × Bool × ℕ)) :=
    (B i).map Function.Embedding.inl ∪ padB i
  have hinl_pad (i : Fin m) (S : Finset α) (flag : Bool) (n : ℕ) :
      Disjoint (S.map Function.Embedding.inl) ((Finset.range n).map (padEmb i flag)) := by
    rw [Finset.disjoint_left]
    intro x hxS hxP
    rcases Finset.mem_map.1 hxS with ⟨_, _, rfl⟩
    rcases Finset.mem_map.1 hxP with ⟨_, _, hcontra⟩
    simp [padEmb] at hcontra
  have hdisj' : ∀ i, Disjoint (A' i) (B' i) := by
    intro i
    simp only [A', B', padA, padB, Finset.disjoint_union_left, Finset.disjoint_union_right]
    refine ⟨⟨(disjoint_map_iff _ _ _).2 (h.disjoint i), (hinl_pad i (B i) false _).symm⟩,
      ⟨hinl_pad i (A i) true _, ?_⟩⟩
    rw [Finset.disjoint_left]
    intro x hxPA hxPB
    rcases Finset.mem_map.1 hxPA with ⟨t₁, _, rfl⟩
    rcases Finset.mem_map.1 hxPB with ⟨t₂, _, hcontra⟩
    change Sum.inr (i, true, t₂) = Sum.inr (i, false, t₁) at hcontra
    simp at hcontra
  refine ⟨A', B',
    (h.map_embedding Function.Embedding.inl).mono
      (fun _ ↦ Finset.subset_union_left) (fun _ ↦ Finset.subset_union_left) hdisj',
    fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [Finset.card_union_of_disjoint (hinl_pad i (A i) false _), Finset.card_map, Finset.card_map,
      Finset.card_range]
    have := hA i
    omega
  · rw [Finset.card_union_of_disjoint (hinl_pad i (B i) true _), Finset.card_map, Finset.card_map,
      Finset.card_range]
    have := hB i
    omega

end OrderedSkewBollobas

end Finset

namespace Submodule

section BollobasAndSkewSystems

variable {F V W ι : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- An indexed family `(A i, B i)` of `F`-subspaces of `V` is a *Bollobás system of subspaces* if
`Disjoint (A i) (B i)` for every `i` and `¬ Disjoint (A i) (B j)` for all distinct `i ≠ j`. -/
def IsBollobasSystem (A B : ι → Submodule F V) : Prop :=
  (∀ i, Disjoint (A i) (B i)) ∧ ∀ ⦃i j : ι⦄, i ≠ j → ¬ Disjoint (A i) (B j)

/-- Definitional unfolding of `Submodule.IsBollobasSystem`. -/
lemma isBollobasSystem_def (A B : ι → Submodule F V) :
    IsBollobasSystem A B =
      ((∀ i, Disjoint (A i) (B i)) ∧ ∀ ⦃i j : ι⦄, i ≠ j → ¬ Disjoint (A i) (B j)) :=
  propext Iff.rfl

/-- Characterization of `Submodule.IsBollobasSystem` by diagonal disjointness and off-diagonal
nontrivial intersection. -/
@[simp, grind =]
lemma isBollobasSystem_iff {A B : ι → Submodule F V} :
    IsBollobasSystem A B ↔
      (∀ i, Disjoint (A i) (B i)) ∧ ∀ ⦃i j : ι⦄, i ≠ j → ¬ Disjoint (A i) (B j) :=
  Iff.rfl

/-- In a Bollobás subspace system `(A, B)`, each diagonal pair `(A i, B i)` has trivial
intersection. -/
lemma IsBollobasSystem.disjoint {A B : ι → Submodule F V} (h : IsBollobasSystem A B) (i : ι) :
    Disjoint (A i) (B i) :=
  h.1 i

/-- In a Bollobás subspace system `(A, B)`, distinct indices `i ≠ j` satisfy
`¬ Disjoint (A i) (B j)`. -/
lemma IsBollobasSystem.not_disjoint {A B : ι → Submodule F V} (h : IsBollobasSystem A B)
    {i j : ι} (hij : i ≠ j) : ¬ Disjoint (A i) (B j) :=
  h.2 hij

/-- Swapping `A` and `B` preserves `Submodule.IsBollobasSystem`. -/
theorem IsBollobasSystem.symm {A B : ι → Submodule F V} (h : IsBollobasSystem A B) :
    IsBollobasSystem B A :=
  ⟨fun i ↦ (h.disjoint i).symm, fun _ _ hij hdisj ↦ h.not_disjoint hij.symm hdisj.symm⟩

/-- Pulling back along an injective index map preserves `Submodule.IsBollobasSystem`. -/
theorem IsBollobasSystem.comp_injective {ι' : Type*} {A B : ι → Submodule F V}
    (h : IsBollobasSystem A B) {e : ι' → ι} (he : Function.Injective e) :
    IsBollobasSystem (A ∘ e) (B ∘ e) :=
  ⟨fun i ↦ h.disjoint (e i), fun _ _ hij ↦ h.not_disjoint (he.ne hij)⟩

/-- An indexed family `(A i, B i)` of `F`-subspaces of `V` over a preordered index type `ι` is a
*skew Bollobás system of subspaces* if `Disjoint (A i) (B i)` for every `i` and
`¬ Disjoint (A i) (B j)` whenever `i < j`. -/
def IsSkewBollobasSystem [Preorder ι] (A B : ι → Submodule F V) : Prop :=
  (∀ i, Disjoint (A i) (B i)) ∧ ∀ ⦃i j : ι⦄, i < j → ¬ Disjoint (A i) (B j)

/-- Definitional unfolding of `Submodule.IsSkewBollobasSystem`. -/
lemma isSkewBollobasSystem_def [Preorder ι] (A B : ι → Submodule F V) :
    IsSkewBollobasSystem A B =
      ((∀ i, Disjoint (A i) (B i)) ∧ ∀ ⦃i j : ι⦄, i < j → ¬ Disjoint (A i) (B j)) :=
  propext Iff.rfl

/-- Characterization of `Submodule.IsSkewBollobasSystem` by diagonal disjointness and strict
upper-triangular nontrivial intersection. -/
@[simp, grind =]
lemma isSkewBollobasSystem_iff [Preorder ι] {A B : ι → Submodule F V} :
    IsSkewBollobasSystem A B ↔
      (∀ i, Disjoint (A i) (B i)) ∧ ∀ ⦃i j : ι⦄, i < j → ¬ Disjoint (A i) (B j) :=
  Iff.rfl

/-- In a skew Bollobás subspace system `(A, B)`, each diagonal pair `(A i, B i)` has trivial
intersection. -/
lemma IsSkewBollobasSystem.disjoint [Preorder ι] {A B : ι → Submodule F V}
    (h : IsSkewBollobasSystem A B) (i : ι) : Disjoint (A i) (B i) :=
  h.1 i

/-- In a skew Bollobás subspace system `(A, B)`, strictly ordered indices `i < j` satisfy
`¬ Disjoint (A i) (B j)`. -/
lemma IsSkewBollobasSystem.not_disjoint [Preorder ι] {A B : ι → Submodule F V}
    (h : IsSkewBollobasSystem A B) {i j : ι} (hij : i < j) : ¬ Disjoint (A i) (B j) :=
  h.2 hij

/-- Every Bollobás system of subspaces is a skew Bollobás system for any preorder on `ι`. -/
theorem IsBollobasSystem.isSkewBollobasSystem [Preorder ι] {A B : ι → Submodule F V}
    (h : IsBollobasSystem A B) : IsSkewBollobasSystem A B :=
  ⟨h.disjoint, fun _ _ hij ↦ h.not_disjoint hij.ne⟩

/-- Pulling back a skew Bollobás subspace system along a strictly monotone map preserves
`Submodule.IsSkewBollobasSystem`. -/
theorem IsSkewBollobasSystem.comp_strictMono {ι' : Type*} [Preorder ι] [Preorder ι']
    {A B : ι → Submodule F V} (h : IsSkewBollobasSystem A B) {e : ι' → ι} (he : StrictMono e) :
    IsSkewBollobasSystem (A ∘ e) (B ∘ e) :=
  ⟨fun i ↦ h.disjoint (e i), fun _ _ hij ↦ h.not_disjoint (he hij)⟩

/-- Pulling back along a strictly antitone map while swapping `A` and `B` preserves
`Submodule.IsSkewBollobasSystem`. -/
theorem IsSkewBollobasSystem.comp_strictAnti {ι' : Type*} [Preorder ι] [Preorder ι']
    {A B : ι → Submodule F V} (h : IsSkewBollobasSystem A B) {e : ι' → ι} (he : StrictAnti e) :
    IsSkewBollobasSystem (B ∘ e) (A ∘ e) :=
  ⟨fun i ↦ (h.disjoint (e i)).symm, fun _ _ hij hdisj ↦ h.not_disjoint (he hij) hdisj.symm⟩

/-- Reversing the index order on `Fin m` via `Fin.rev` while swapping `A` and `B` preserves
`Submodule.IsSkewBollobasSystem`. -/
theorem IsSkewBollobasSystem.reverse {m : ℕ} {A B : Fin m → Submodule F V}
    (h : IsSkewBollobasSystem A B) :
    IsSkewBollobasSystem (B ∘ Fin.rev) (A ∘ Fin.rev) :=
  h.comp_strictAnti fun _ _ hij ↦ Fin.rev_lt_rev.2 hij

private lemma disjoint_map_iff_of_injective {f : V →ₗ[F] W} (hf : Function.Injective f)
    (U U' : Submodule F V) : Disjoint (U.map f) (U'.map f) ↔ Disjoint U U' := by
  rw [Submodule.disjoint_def, Submodule.disjoint_def]
  constructor
  · intro h x hxU hxU'
    exact hf (by simpa using h (f x) (Submodule.mem_map_of_mem hxU) (Submodule.mem_map_of_mem hxU'))
  · rintro h _ ⟨x, hxU, rfl⟩ ⟨y, hxU', hyx⟩
    have hxy : y = x := hf hyx
    subst hxy
    simp [h y hxU hxU']

/-- Pushing forward subspaces along an injective linear map `f : V →ₗ[F] W` preserves
`Submodule.IsBollobasSystem` in both directions. -/
theorem isBollobasSystem_map_iff_of_injective {f : V →ₗ[F] W} (hf : Function.Injective f)
    {A B : ι → Submodule F V} :
    IsBollobasSystem (fun i ↦ (A i).map f) (fun i ↦ (B i).map f) ↔ IsBollobasSystem A B := by
  simp only [isBollobasSystem_iff, disjoint_map_iff_of_injective hf]

/-- Pushing forward a Bollobás subspace system along an injective linear map preserves
`Submodule.IsBollobasSystem`. -/
theorem IsBollobasSystem.map_of_injective {A B : ι → Submodule F V} (h : IsBollobasSystem A B)
    {f : V →ₗ[F] W} (hf : Function.Injective f) :
    IsBollobasSystem (fun i ↦ (A i).map f) (fun i ↦ (B i).map f) :=
  (isBollobasSystem_map_iff_of_injective hf).2 h

/-- Pushing forward subspaces along an injective linear map `f : V →ₗ[F] W` preserves
`Submodule.IsSkewBollobasSystem` in both directions. -/
theorem isSkewBollobasSystem_map_iff_of_injective [Preorder ι] {f : V →ₗ[F] W}
    (hf : Function.Injective f) {A B : ι → Submodule F V} :
    IsSkewBollobasSystem (fun i ↦ (A i).map f) (fun i ↦ (B i).map f) ↔
      IsSkewBollobasSystem A B := by
  simp only [isSkewBollobasSystem_iff, disjoint_map_iff_of_injective hf]

/-- Pushing forward a skew Bollobás subspace system along an injective linear map preserves
`Submodule.IsSkewBollobasSystem`. -/
theorem IsSkewBollobasSystem.map_of_injective [Preorder ι] {A B : ι → Submodule F V}
    (h : IsSkewBollobasSystem A B) {f : V →ₗ[F] W} (hf : Function.Injective f) :
    IsSkewBollobasSystem (fun i ↦ (A i).map f) (fun i ↦ (B i).map f) :=
  (isSkewBollobasSystem_map_iff_of_injective hf).2 h

private lemma disjoint_iff_finrank_inf_eq_zero {U U' : Submodule F V} [FiniteDimensional F U] :
    Disjoint U U' ↔ Module.finrank F ↥(U ⊓ U') = 0 := by
  have : FiniteDimensional F ↥(U ⊓ U') :=
    FiniteDimensional.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective inf_le_left)
  rw [disjoint_iff, Submodule.finrank_eq_zero]

/-- Dimension characterization of `Submodule.IsBollobasSystem` for finite-dimensional subspaces:
`(A, B)` is a Bollobás system iff `finrank F ↥(A i ⊓ B i) = 0` for all `i` and
`0 < finrank F ↥(A i ⊓ B j)` for all `i ≠ j`. -/
theorem isBollobasSystem_iff_finrank {A B : ι → Submodule F V}
    [∀ i, FiniteDimensional F (A i)] :
    IsBollobasSystem A B ↔
      (∀ i, Module.finrank F ↥(A i ⊓ B i) = 0) ∧
        ∀ ⦃i j : ι⦄, i ≠ j → 0 < Module.finrank F ↥(A i ⊓ B j) := by
  simp only [isBollobasSystem_iff, disjoint_iff_finrank_inf_eq_zero, Nat.pos_iff_ne_zero]

/-- Dimension characterization of `Submodule.IsSkewBollobasSystem` for finite-dimensional
subspaces: `(A, B)` is a skew Bollobás system iff `finrank F ↥(A i ⊓ B i) = 0` for all `i` and
`0 < finrank F ↥(A i ⊓ B j)` whenever `i < j`. -/
theorem isSkewBollobasSystem_iff_finrank [Preorder ι] {A B : ι → Submodule F V}
    [∀ i, FiniteDimensional F (A i)] :
    IsSkewBollobasSystem A B ↔
      (∀ i, Module.finrank F ↥(A i ⊓ B i) = 0) ∧
        ∀ ⦃i j : ι⦄, i < j → 0 < Module.finrank F ↥(A i ⊓ B j) := by
  simp only [isSkewBollobasSystem_iff, disjoint_iff_finrank_inf_eq_zero, Nat.pos_iff_ne_zero]

end BollobasAndSkewSystems

end Submodule

namespace Finsupp

section SupportedBollobas

variable {α ι F : Type*} [DivisionRing F]

/-- For any finite subset `S : Finset α`, the finitely supported coordinate subspace
`Finsupp.supported F F (S : Set α)` of `α →₀ F` is finite-dimensional over `F`. -/
theorem finiteDimensional_supported_finset (S : Finset α) :
    FiniteDimensional F (Finsupp.supported F F (S : Set α)) :=
  (Finsupp.supportedEquivFinsupp (M := F) (R := F) (S : Set α)).symm.finiteDimensional

/-- The `F`-dimension of `Finsupp.supported F F (S : Set α)` equals `#S`. -/
theorem finrank_supported_finset (S : Finset α) :
    Module.finrank F (Finsupp.supported F F (S : Set α)) = #S := by
  rw [(Finsupp.supportedEquivFinsupp (M := F) (R := F) (S : Set α)).finrank_eq,
    Module.finrank_finsupp_self]
  simp

/-- Coordinate subspaces `Finsupp.supported F F (A i)` and `Finsupp.supported F F (B i)` form a
Bollobás system of subspaces iff `(A, B)` is a cross-disjoint set-pair family. -/
theorem isBollobasSystem_supported_iff {A B : ι → Finset α} :
    Submodule.IsBollobasSystem
      (fun i ↦ Finsupp.supported F F (A i : Set α))
      (fun i ↦ Finsupp.supported F F (B i : Set α)) ↔
      PaperLib.Finset.IsCrossDisjointPairs A B := by
  simp only [Submodule.isBollobasSystem_iff, PaperLib.Finset.isCrossDisjointPairs_iff, Pairwise,
    Finsupp.disjoint_supported_supported_iff, Finset.disjoint_coe]

/-- Coordinate subspaces `Finsupp.supported F F (A i)` and `Finsupp.supported F F (B i)` form a
skew Bollobás system of subspaces iff `(A, B)` is an ordered skew Bollobás set system. -/
theorem isSkewBollobasSystem_supported_iff [Preorder ι] {A B : ι → Finset α} :
    Submodule.IsSkewBollobasSystem
      (fun i ↦ Finsupp.supported F F (A i : Set α))
      (fun i ↦ Finsupp.supported F F (B i : Set α)) ↔
      Finset.IsOrderedSkewBollobas A B := by
  simp only [Submodule.isSkewBollobasSystem_iff, Finset.isOrderedSkewBollobas_iff,
    Finsupp.disjoint_supported_supported_iff, Finset.disjoint_coe]

end SupportedBollobas

end Finsupp

namespace ExteriorAlgebra

/-- **Upper-triangular wedge criterion for linear independence**: over a field `F`, if elements
`u, v : Fin m → ExteriorAlgebra F V` satisfy `u i * v i ≠ 0` for all `i` and `u i * v j = 0`
whenever `i < j`, then `u` is `F`-linearly independent. -/
theorem linearIndependent_of_mul_ne_zero_of_lt_eq_zero
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {m : ℕ}
    {u v : Fin m → ExteriorAlgebra F V}
    (hdiag : ∀ i, u i * v i ≠ 0) (hlt : ∀ i j, i < j → u i * v j = 0) :
    LinearIndependent F u := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra! hne
  let supp : Finset (Fin m) := Finset.univ.filter fun i ↦ c i ≠ 0
  have hsupp : supp.Nonempty := by
    rcases hne with ⟨i₀, hi₀⟩
    exact ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let k : Fin m := supp.max' hsupp
  have hck : c k ≠ 0 := (Finset.mem_filter.1 (Finset.max'_mem supp hsupp)).2
  have hmul : (∑ i : Fin m, c i • u i) * v k = 0 := by rw [hc, zero_mul]
  rw [Finset.sum_mul, Finset.sum_eq_single k] at hmul
  · rw [Algebra.smul_mul_assoc] at hmul
    exact (smul_eq_zero.1 hmul).elim hck (hdiag k)
  · intro i _ hik
    rw [Algebra.smul_mul_assoc]
    rcases lt_or_gt_of_ne hik with hlt_ik | hgt_ik
    · rw [hlt i k hlt_ik, smul_zero]
    · have hci : c i = 0 := by
        by_contra hci
        have hi_le : i ≤ k := Finset.le_max' supp i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hci⟩)
        exact hgt_ik.not_ge hi_le
      rw [hci, zero_smul]
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

end ExteriorAlgebra

namespace exteriorPower

/-- Degree-`a` exterior-power form of
`ExteriorAlgebra.linearIndependent_of_mul_ne_zero_of_lt_eq_zero`: if `u : Fin m → ⋀[F]^a V` and
`v : Fin m → ExteriorAlgebra F V` satisfy `(u i : ExteriorAlgebra F V) * v i ≠ 0` for all `i` and
`(u i : ExteriorAlgebra F V) * v j = 0` for `i < j`, then `u` is `F`-linearly independent in
`⋀[F]^a V`. -/
theorem linearIndependent_of_coe_mul_ne_zero_of_lt_eq_zero
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {a m : ℕ}
    {u : Fin m → ⋀[F]^a V} {v : Fin m → ExteriorAlgebra F V}
    (hdiag : ∀ i, (u i : ExteriorAlgebra F V) * v i ≠ 0)
    (hlt : ∀ i j, i < j → (u i : ExteriorAlgebra F V) * v j = 0) :
    LinearIndependent F u :=
  (ExteriorAlgebra.linearIndependent_of_mul_ne_zero_of_lt_eq_zero hdiag hlt).of_comp
    (⋀[F]^a V).subtype

/-- Binomial cardinality bound from upper-triangular exterior pairing: if `V` is
finite-dimensional over a field `F` and `u : Fin m → ⋀[F]^a V`, `v : Fin m → ExteriorAlgebra F V`
satisfy `(u i : ExteriorAlgebra F V) * v i ≠ 0` and `(u i : ExteriorAlgebra F V) * v j = 0` for
`i < j`, then `m ≤ (Module.finrank F V).choose a`. -/
theorem card_le_choose_of_coe_mul_ne_zero_of_lt_eq_zero
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] {a m : ℕ}
    {u : Fin m → ⋀[F]^a V} {v : Fin m → ExteriorAlgebra F V}
    (hdiag : ∀ i, (u i : ExteriorAlgebra F V) * v i ≠ 0)
    (hlt : ∀ i j, i < j → (u i : ExteriorAlgebra F V) * v j = 0) :
    m ≤ (Module.finrank F V).choose a := by
  have hli := linearIndependent_of_coe_mul_ne_zero_of_lt_eq_zero hdiag hlt
  simpa using hli.fintype_card_le_finrank

end exteriorPower

section SeparationWitnesses

/-- Uniform `1`-set witness on `Fin 3` separating `Finset.IsOrderedSkewBollobas` from symmetric
`Finset.IsCrossDisjointPairs`: `A = ![{0}, {2}]` and `B = ![{1}, {0}]` satisfy
`#(A i) = #(B i) = 1` and `IsOrderedSkewBollobas A B`, yet fail `IsCrossDisjointPairs A B` since
`Disjoint (A 1) (B 0)`. -/
theorem Finset.exists_isOrderedSkewBollobas_not_isCrossDisjointPairs :
    Nontrivial (Fin 3) ∧
      ∃ A B : Fin 2 → Finset (Fin 3),
        (∀ i, #(A i) = 1 ∧ #(B i) = 1) ∧
          Finset.IsOrderedSkewBollobas A B ∧ ¬ PaperLib.Finset.IsCrossDisjointPairs A B := by
  let A : Fin 2 → Finset (Fin 3) := ![{0}, {2}]
  let B : Fin 2 → Finset (Fin 3) := ![{1}, {0}]
  refine ⟨inferInstance, A, B, by decide, ⟨by decide, fun i j hij ↦ ?_⟩, ?_⟩
  · revert i j hij
    decide
  · intro hcross
    have h10 : ¬ Disjoint (A 1) (B 0) := hcross.not_disjoint (by decide : (1 : Fin 2) ≠ 0)
    revert h10
    decide

/-- Cyclic `1`-set witness on `Fin 3` separating `Finset.IsSkewCrossDisjointPairs` from
`Finset.IsOrderedSkewBollobas` under every injective reindexing `σ : Fin 3 → Fin 3`. -/
theorem Finset.exists_isSkewCrossDisjointPairs_forall_not_isOrderedSkewBollobas :
    Nontrivial (Fin 3) ∧
      ∃ A B : Fin 3 → Finset (Fin 3),
        (∀ i, #(A i) = 1 ∧ #(B i) = 1) ∧
          Finset.IsSkewCrossDisjointPairs A B ∧
          ∀ σ : Fin 3 → Fin 3, Function.Injective σ →
            ¬ Finset.IsOrderedSkewBollobas (A ∘ σ) (B ∘ σ) := by
  let A : Fin 3 → Finset (Fin 3) := fun i ↦ {i}
  let B : Fin 3 → Finset (Fin 3) := fun i ↦ {i + 1}
  refine ⟨inferInstance, A, B, by decide, ⟨by decide, fun i j hij ↦ ?_⟩, fun σ hσ hord ↦ ?_⟩
  · revert i j hij
    decide
  · have h01 : ¬ Disjoint (A (σ 0)) (B (σ 1)) :=
      hord.not_disjoint (by decide : (0 : Fin 3) < 1)
    have h02 : ¬ Disjoint (A (σ 0)) (B (σ 2)) :=
      hord.not_disjoint (by decide : (0 : Fin 3) < 2)
    have hne12 : σ 1 ≠ σ 2 := hσ.ne (by decide : (1 : Fin 3) ≠ 2)
    revert h01 h02 hne12
    generalize σ 0 = x0
    generalize σ 1 = x1
    generalize σ 2 = x2
    revert x0 x1 x2
    decide

/-- Nonuniform `3`-pair witness on `Fin 2` demonstrating that Bollobás's LYM-type reciprocal
binomial inequality `∑ i, ((#(A i) + #(B i)).choose #(A i))⁻¹ ≤ 1` fails for ordered skew Bollobás
systems (`∑ i, ... = 5 / 2 > 1`). -/
theorem Finset.exists_isOrderedSkewBollobas_sum_inv_choose_gt_one :
    Nontrivial (Fin 2) ∧
      ∃ A B : Fin 3 → Finset (Fin 2),
        Finset.IsOrderedSkewBollobas A B ∧
          (1 : ℚ) < ∑ i : Fin 3, (((#(A i) + #(B i)).choose #(A i) : ℚ)⁻¹) := by
  let A : Fin 3 → Finset (Fin 2) := ![{0, 1}, {1}, ∅]
  let B : Fin 3 → Finset (Fin 2) := ![∅, {0}, {1}]
  refine ⟨inferInstance, A, B, ⟨by decide, fun i j hij ↦ ?_⟩, ?_⟩
  · revert i j hij
    decide
  · simp only [Fin.sum_univ_three, A, B]
    norm_num

/-- `1`-dimensional subspace witness in `Fin 3 → ℚ` separating `Submodule.IsSkewBollobasSystem`
from symmetric `Submodule.IsBollobasSystem`. -/
theorem Submodule.exists_isSkewBollobasSystem_not_isBollobasSystem :
    Nontrivial (Fin 3 → ℚ) ∧
      ∃ A B : Fin 2 → Submodule ℚ (Fin 3 → ℚ),
        (∀ i, Module.finrank ℚ (A i) = 1 ∧ Module.finrank ℚ (B i) = 1) ∧
          Submodule.IsSkewBollobasSystem A B ∧ ¬ Submodule.IsBollobasSystem A B := by
  let e : (Fin 3 →₀ ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ) := Finsupp.linearEquivFunOnFinite ℚ ℚ (Fin 3)
  let Aset : Fin 2 → Finset (Fin 3) := ![{0}, {2}]
  let Bset : Fin 2 → Finset (Fin 3) := ![{1}, {0}]
  let A : Fin 2 → Submodule ℚ (Fin 3 → ℚ) :=
    fun i ↦ (Finsupp.supported ℚ ℚ (Aset i : Set (Fin 3))).map e.toLinearMap
  let B : Fin 2 → Submodule ℚ (Fin 3 → ℚ) :=
    fun i ↦ (Finsupp.supported ℚ ℚ (Bset i : Set (Fin 3))).map e.toLinearMap
  have hskew_set : Finset.IsOrderedSkewBollobas Aset Bset := by
    refine ⟨by decide, fun i j hij ↦ ?_⟩
    revert i j hij
    decide
  have hnot_cross : ¬ PaperLib.Finset.IsCrossDisjointPairs Aset Bset := by
    intro hcross
    have h10 : ¬ Disjoint (Aset 1) (Bset 0) := hcross.not_disjoint (by decide : (1 : Fin 2) ≠ 0)
    revert h10
    decide
  refine ⟨inferInstance, A, B, fun i ↦ ?_, ?_, ?_⟩
  · have hcard : #(Aset i) = 1 ∧ #(Bset i) = 1 := by fin_cases i <;> decide
    simp only [A, B, LinearEquiv.finrank_map_eq, Finsupp.finrank_supported_finset, hcard, and_self]
  · rw [Submodule.isSkewBollobasSystem_map_iff_of_injective e.injective,
      Finsupp.isSkewBollobasSystem_supported_iff]
    exact hskew_set
  · rw [Submodule.isBollobasSystem_map_iff_of_injective e.injective,
      Finsupp.isBollobasSystem_supported_iff]
    exact hnot_cross

end SeparationWitnesses
