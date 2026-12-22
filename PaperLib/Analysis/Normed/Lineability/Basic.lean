/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Nth
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Defs.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Basic

/-!
# Lineability, Pair-Spaceability, Submodule Union Avoidance, and Finite Projections

Foundational linear-algebraic, topological, and combinatorial infrastructure for lineability,
spaceability, $(\alpha, \beta)$-lineability, and $(\alpha, \beta)$-spaceability of subsets of
vector spaces over a division ring.

## Main definitions

* `PaperLib.Set.IsLineable`, `PaperLib.Set.IsPointwiseLineable`, `PaperLib.Set.IsSpaceable`,
  `PaperLib.Set.IsCardinalSpaceable`, `PaperLib.Set.IsPointwiseSpaceable`,
  `PaperLib.Set.IsPointwiseCardinalSpaceable`: classical and pointwise lineability and spaceability
  predicates on subsets of a vector space.
* `PaperLib.Set.IsPairLineable`, `PaperLib.Set.IsPairSpaceable`: $(\alpha, \beta)$-lineability and
  $(\alpha, \beta)$-spaceability extension predicates.
* `PaperLib.Nat.partitionSubseq`: Cantor-pairing decomposition of an infinite subset of `ℕ` into
  pairwise disjoint strictly increasing infinite subsequences covering the set.

## Main results

* `PaperLib.Set.isPairLineable_zero_left_iff`, `PaperLib.Set.isPairLineable_one_left_iff`,
  `PaperLib.Set.isPairSpaceable_zero_left_iff`, `PaperLib.Set.isPairSpaceable_one_left_iff`:
  basic properties, boundary characterizations at $\alpha = 0$ and $\alpha = 1$, and
  universal/empty witnesses for pair-lineability and pair-spaceability.
* `PaperLib.Submodule.le_or_le_of_subset_union`: a submodule contained in the union of two
  submodules is contained in one of them.
* `PaperLib.Nat.disjoint_range_partitionSubseq`, `PaperLib.Nat.iUnion_range_partitionSubseq`:
  pairwise disjointness, infinitude, and coverage of `PaperLib.Nat.partitionSubseq`.
* `PaperLib.LinearIndependent.exists_fin_restrict`: any finite linearly independent family of
  sequences `ℕ → 𝕜` remains linearly independent after restriction to finitely many initial
  coordinates.

## References

* R. Aron, V. I. Gurariy, and J. B. Seoane, *Lineability and spaceability of sets of functions on
  R*, Proceedings of the American Mathematical Society 133 (2004), no. 3, 795–803,
  DOI: 10.1090/s0002-9939-04-07533-1.
* L. Bernal-González, D. Pellegrino, and J. Seoane-Sepúlveda, *Linear subsets of nonlinear sets in
  topological vector spaces*, Bulletin of the American Mathematical Society 51 (2013), no. 1,
  71–130, DOI: 10.1090/s0273-0979-2013-01421-6.
* M. Fabian, P. Habala, P. Hájek, V. Montesinos, and V. Zizler, *Banach Space Theory*, Springer,
  2010, DOI: 10.1007/978-1-4419-7515-7.
* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998,
  DOI: 10.1007/978-1-4612-0603-3.
-/

public section

open scoped Cardinal

/-! ### Lineability, spaceability, and pair-lineability -/

namespace PaperLib.Set

section Lineability

/-- A subset `A` of a `𝕜`-vector space `V` is `κ`-lineable if `A ∪ {0}` contains a
`𝕜`-subspace of algebraic dimension `κ`. -/
def IsLineable (𝕜 : Type*) [DivisionRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (A : _root_.Set V) (κ : Cardinal) : Prop :=
  ∃ W : Submodule 𝕜 V, Module.rank 𝕜 W = κ ∧ (W : _root_.Set V) ⊆ A ∪ {0}

/-- A subset `A` of a `𝕜`-vector space `V` is pointwise `κ`-lineable if every `x ∈ A` lies in
a `𝕜`-subspace of algebraic dimension `κ` contained in `A ∪ {0}`. -/
def IsPointwiseLineable (𝕜 : Type*) [DivisionRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (A : _root_.Set V) (κ : Cardinal) : Prop :=
  ∀ x ∈ A, ∃ W : Submodule 𝕜 V, Module.rank 𝕜 W = κ ∧ x ∈ W ∧ (W : _root_.Set V) ⊆ A ∪ {0}

/-- A subset `A` of a `𝕜`-vector space `V` is `(α, β)`-lineable if it is `α`-lineable and every
`α`-dimensional `𝕜`-subspace contained in `A ∪ {0}` extends to a `β`-dimensional `𝕜`-subspace
contained in `A ∪ {0}`. -/
def IsPairLineable (𝕜 : Type*) [DivisionRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (A : _root_.Set V) (α β : Cardinal) : Prop :=
  IsLineable 𝕜 A α ∧
    ∀ W : Submodule 𝕜 V, (W : _root_.Set V) ⊆ A ∪ {0} → Module.rank 𝕜 W = α →
      ∃ W' : Submodule 𝕜 V, Module.rank 𝕜 W' = β ∧ W ≤ W' ∧ (W' : _root_.Set V) ⊆ A ∪ {0}

variable {𝕜 : Type*} [DivisionRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- Characterization of `PaperLib.Set.IsLineable`. -/
theorem isLineable_iff {A : _root_.Set V} {κ : Cardinal} :
    IsLineable 𝕜 A κ ↔
      ∃ W : Submodule 𝕜 V, Module.rank 𝕜 W = κ ∧ (W : _root_.Set V) ⊆ A ∪ {0} := by
  rfl

/-- Characterization of `PaperLib.Set.IsPointwiseLineable`. -/
theorem isPointwiseLineable_iff {A : _root_.Set V} {κ : Cardinal} :
    IsPointwiseLineable 𝕜 A κ ↔
      ∀ x ∈ A, ∃ W : Submodule 𝕜 V, Module.rank 𝕜 W = κ ∧ x ∈ W ∧ (W : _root_.Set V) ⊆ A ∪ {0} := by
  rfl

/-- Characterization of `PaperLib.Set.IsPairLineable`. -/
theorem isPairLineable_iff {A : _root_.Set V} {α β : Cardinal} :
    IsPairLineable 𝕜 A α β ↔
      IsLineable 𝕜 A α ∧
        ∀ W : Submodule 𝕜 V, (W : _root_.Set V) ⊆ A ∪ {0} → Module.rank 𝕜 W = α →
          ∃ W' : Submodule 𝕜 V, Module.rank 𝕜 W' = β ∧ W ≤ W' ∧ (W' : _root_.Set V) ⊆ A ∪ {0} := by
  rfl

/-- Every subset of a vector space is `0`-lineable (witnessed by the zero subspace). -/
@[simp]
theorem isLineable_zero (A : _root_.Set V) : IsLineable 𝕜 A 0 :=
  ⟨⊥, rank_bot 𝕜 V, fun _ hx ↦ Or.inr ((Submodule.mem_bot 𝕜).mp hx)⟩

/-- Lineability is monotone in the ambient set. -/
theorem IsLineable.mono {A B : _root_.Set V} {κ : Cardinal} (hA : IsLineable 𝕜 A κ)
    (hAB : A ⊆ B) : IsLineable 𝕜 B κ := by
  rcases hA with ⟨W, hW, hWA⟩
  exact ⟨W, hW, hWA.trans (_root_.Set.union_subset_union_left {0} hAB)⟩

/-- A nonempty pointwise `κ`-lineable set is `κ`-lineable. -/
theorem IsPointwiseLineable.isLineable {A : _root_.Set V} {κ : Cardinal}
    (hA : IsPointwiseLineable 𝕜 A κ) (hne : A.Nonempty) : IsLineable 𝕜 A κ := by
  rcases hne with ⟨x, hx⟩
  rcases hA x hx with ⟨W, hW, _, hWA⟩
  exact ⟨W, hW, hWA⟩

/-- An `(α, β)`-lineable set is `α`-lineable. -/
theorem IsPairLineable.isLineable_left {A : _root_.Set V} {α β : Cardinal}
    (h : IsPairLineable 𝕜 A α β) : IsLineable 𝕜 A α :=
  h.1

/-- An `(α, β)`-lineable set is `β`-lineable. -/
theorem IsPairLineable.isLineable_right {A : _root_.Set V} {α β : Cardinal}
    (h : IsPairLineable 𝕜 A α β) : IsLineable 𝕜 A β := by
  rcases h.1 with ⟨W, hW, hWA⟩
  rcases h.2 W hWA hW with ⟨W', hW', _, hW'A⟩
  exact ⟨W', hW', hW'A⟩

/-- If `A` is `(α, β)`-lineable, then `α ≤ β`. -/
theorem IsPairLineable.le {A : _root_.Set V} {α β : Cardinal} (h : IsPairLineable 𝕜 A α β) :
    α ≤ β := by
  rcases h.1 with ⟨W, hW, hWA⟩
  rcases h.2 W hWA hW with ⟨W', hW', hle, _⟩
  exact hW ▸ hW' ▸ Submodule.rank_mono hle

/-- If `A` is `(α, β)`-lineable in `V`, then `β ≤ Module.rank 𝕜 V`. -/
theorem IsPairLineable.le_rank {A : _root_.Set V} {α β : Cardinal} (h : IsPairLineable 𝕜 A α β) :
    β ≤ Module.rank 𝕜 V := by
  rcases h.isLineable_right with ⟨W', hW', _⟩
  exact hW' ▸ Submodule.rank_le W'

/-- Pair-lineability is transitive in the dimension parameters. -/
theorem IsPairLineable.trans {A : _root_.Set V} {α β γ : Cardinal}
    (h₁ : IsPairLineable 𝕜 A α β) (h₂ : IsPairLineable 𝕜 A β γ) :
    IsPairLineable 𝕜 A α γ := by
  refine ⟨h₁.1, fun W hWA hW ↦ ?_⟩
  rcases h₁.2 W hWA hW with ⟨W₁, hW₁, hle₁, hW₁A⟩
  rcases h₂.2 W₁ hW₁A hW₁ with ⟨W₂, hW₂, hle₂, hW₂A⟩
  exact ⟨W₂, hW₂, hle₁.trans hle₂, hW₂A⟩

/-- A set is `(α, α)`-lineable if and only if it is `α`-lineable. -/
@[simp]
theorem isPairLineable_self_iff {A : _root_.Set V} {α : Cardinal} :
    IsPairLineable 𝕜 A α α ↔ IsLineable 𝕜 A α :=
  ⟨IsPairLineable.isLineable_left, fun h ↦ ⟨h, fun W hWA hW ↦ ⟨W, hW, le_rfl, hWA⟩⟩⟩

private theorem eq_bot_of_rank_eq_zero {W : Submodule 𝕜 V} (hW : Module.rank 𝕜 W = 0) : W = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rcases (rank_eq_zero_iff (R := 𝕜) (M := W)).mp hW ⟨x, hx⟩ with ⟨a, ha, hax⟩
  exact (smul_eq_zero.mp (congrArg Subtype.val hax)).resolve_left ha

private theorem rank_span_singleton_eq_one {x : V} (hx : x ≠ 0) :
    Module.rank 𝕜 (𝕜 ∙ x) = 1 :=
  (rank_submodule_eq_one_iff (𝕜 ∙ x)).mpr ⟨x, Submodule.mem_span_singleton_self x, hx, le_rfl⟩

/-- A set is `(0, β)`-lineable if and only if it is `β`-lineable. -/
@[simp]
theorem isPairLineable_zero_left_iff {A : _root_.Set V} {β : Cardinal} :
    IsPairLineable 𝕜 A 0 β ↔ IsLineable 𝕜 A β := by
  refine ⟨IsPairLineable.isLineable_right, fun h ↦ ⟨isLineable_zero A, fun W _ hW ↦ ?_⟩⟩
  rcases h with ⟨W', hW', hW'A⟩
  exact ⟨W', hW', (eq_bot_of_rank_eq_zero hW) ▸ bot_le, hW'A⟩

/-- If `A` contains a nonzero vector and every nonzero `x ∈ A` belongs to a `β`-dimensional
subspace inside `A ∪ {0}`, then `A` is `(1, β)`-lineable. -/
theorem isPairLineable_one_left_of_forall {A : _root_.Set V} {β : Cardinal}
    (hne : ∃ x ∈ A, x ≠ 0)
    (h : ∀ x ∈ A, x ≠ 0 → ∃ W : Submodule 𝕜 V, Module.rank 𝕜 W = β ∧ x ∈ W ∧
      (W : _root_.Set V) ⊆ A ∪ {0}) :
    IsPairLineable 𝕜 A 1 β := by
  refine ⟨?_, fun W hWA hW ↦ ?_⟩
  · rcases hne with ⟨x, hxA, hx0⟩
    rcases h x hxA hx0 with ⟨W, _, hxW, hWA⟩
    refine ⟨𝕜 ∙ x, rank_span_singleton_eq_one hx0, ?_⟩
    exact _root_.Set.Subset.trans ((Submodule.span_singleton_le_iff_mem x W).mpr hxW) hWA
  · rcases (rank_submodule_eq_one_iff W).mp hW with ⟨v₀, hv₀W, hv₀ne, hWle⟩
    have hv₀A : v₀ ∈ A := (hWA hv₀W).resolve_right hv₀ne
    rcases h v₀ hv₀A hv₀ne with ⟨W', hW', hv₀W', hW'A⟩
    exact ⟨W', hW', hWle.trans ((Submodule.span_singleton_le_iff_mem v₀ W').mpr hv₀W'), hW'A⟩

/-- When `A ∪ {0}` is closed under scalar multiplication, `(1, β)`-lineability is equivalent to
having a nonzero vector and covering every nonzero `x ∈ A` by a `β`-dimensional subspace inside
`A ∪ {0}`. -/
theorem isPairLineable_one_left_iff {A : _root_.Set V} {β : Cardinal}
    (hsmul : ∀ c : 𝕜, ∀ x ∈ A, c • x ∈ A ∪ {0}) :
    IsPairLineable 𝕜 A 1 β ↔
      (∃ x ∈ A, x ≠ 0) ∧
        ∀ x ∈ A, x ≠ 0 → ∃ W : Submodule 𝕜 V, Module.rank 𝕜 W = β ∧ x ∈ W ∧
          (W : _root_.Set V) ⊆ A ∪ {0} := by
  refine ⟨fun h ↦ ⟨?_, fun x hxA hx0 ↦ ?_⟩, fun ⟨hne, hall⟩ ↦
    isPairLineable_one_left_of_forall hne hall⟩
  · rcases h.1 with ⟨W, hW, hWA⟩
    rcases (rank_submodule_eq_one_iff W).mp hW with ⟨v₀, hv₀W, hv₀ne, _⟩
    exact ⟨v₀, (hWA hv₀W).resolve_right hv₀ne, hv₀ne⟩
  · have hspan : ((𝕜 ∙ x : Submodule 𝕜 V) : _root_.Set V) ⊆ A ∪ {0} := by
      rintro y hy
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      exact hsmul c x hxA
    rcases h.2 (𝕜 ∙ x) hspan (rank_span_singleton_eq_one hx0) with ⟨W', hW', hle, hW'A⟩
    exact ⟨W', hW', hle (Submodule.mem_span_singleton_self x), hW'A⟩

private theorem exists_submodule_ge_rank_eq (W : Submodule 𝕜 V) {β : Cardinal}
    (hWβ : Module.rank 𝕜 W ≤ β) (hβV : β ≤ Module.rank 𝕜 V) :
    ∃ W' : Submodule 𝕜 V, W ≤ W' ∧ Module.rank 𝕜 W' = β := by
  classical
  rcases eq_or_lt_of_le hWβ with rfl | hlt
  · exact ⟨W, le_rfl, rfl⟩
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  have hsum : Module.rank 𝕜 W + Module.rank 𝕜 U = Module.rank 𝕜 V := by
    have h1 := Submodule.rank_sup_add_rank_inf_eq W U
    rw [hWU.sup_eq_top, hWU.inf_eq_bot, rank_top, rank_bot, add_zero] at h1
    exact h1.symm
  have hγ : ∃ γ : Cardinal, Module.rank 𝕜 W + γ = β ∧ γ ≤ Module.rank 𝕜 U := by
    by_cases hinf : ℵ₀ ≤ β
    · refine ⟨β, Cardinal.add_eq_right hinf hlt.le, ?_⟩
      by_contra hU
      rw [not_le] at hU
      exact (Cardinal.add_lt_of_lt hinf hlt hU).not_ge (hsum ▸ hβV)
    · rw [not_le] at hinf
      rcases Cardinal.lt_aleph0.mp hinf with ⟨n, rfl⟩
      rcases Cardinal.lt_aleph0.mp (hlt.trans hinf) with ⟨m, hm⟩
      have hmn : m ≤ n := Nat.cast_le.mp (hm ▸ hlt.le)
      refine ⟨((n - m : ℕ) : Cardinal), ?_, ?_⟩
      · rw [hm, ← Nat.cast_add, Nat.add_sub_of_le hmn]
      · by_contra hU
        rw [not_le] at hU
        have hUfin : Module.rank 𝕜 U < ℵ₀ := hU.trans (Cardinal.natCast_lt_aleph0)
        rcases Cardinal.lt_aleph0.mp hUfin with ⟨k, hk⟩
        have hkm : k < n - m := Nat.cast_lt.mp (hk ▸ hU)
        have hlt' : ((m + k : ℕ) : Cardinal) < (n : Cardinal) := by
          exact_mod_cast Nat.add_lt_of_lt_sub' hkm
        rw [Nat.cast_add, ← hm, ← hk, hsum] at hlt'
        exact hlt'.not_ge hβV
  rcases hγ with ⟨γ, hadd, hγU⟩
  let b := Module.Basis.ofVectorSpace 𝕜 U
  have hγmk : γ ≤ #(_root_.Set.univ : _root_.Set (Module.Basis.ofVectorSpaceIndex 𝕜 U)) := by
    rw [Cardinal.mk_univ, b.mk_eq_rank'']
    exact hγU
  rcases Cardinal.le_mk_iff_exists_subset.mp hγmk with ⟨s, _, hs⟩
  let U' : Submodule 𝕜 V := (Submodule.span 𝕜 (b '' s)).map U.subtype
  have hU'le : U' ≤ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hU'rank : Module.rank 𝕜 U' = γ := by
    have hinj : Function.Injective (U.subtype : U → V) := Subtype.val_injective
    have hdom_range :
        LinearMap.range (U.subtype.domRestrict (Submodule.span 𝕜 (b '' s))) = U' := by
      ext v
      simp [U']
    have hmap : Module.rank 𝕜 U' = Module.rank 𝕜 (Submodule.span 𝕜 (b '' s)) := by
      rw [← hdom_range]
      exact (LinearEquiv.ofInjective (U.subtype.domRestrict (Submodule.span 𝕜 (b '' s)))
        (fun x y h ↦ Subtype.ext (hinj h))).rank_eq.symm
    rw [hmap]
    have hli : LinearIndependent 𝕜 (fun x : s ↦ b x.val) :=
      b.linearIndependent.comp (Subtype.val : s → _) Subtype.val_injective
    have hrange : _root_.Set.range (fun x : s ↦ b x.val) = b '' s := by
      ext x
      simp
    rw [← hrange, rank_span hli, Cardinal.mk_range_eq _ hli.injective, hs]
  refine ⟨W ⊔ U', le_sup_left, ?_⟩
  have hinf : W ⊓ U' = ⊥ := eq_bot_iff.mpr ((inf_le_inf_left W hU'le).trans hWU.inf_eq_bot.le)
  have hsup := Submodule.rank_sup_add_rank_inf_eq W U'
  rw [hinf, rank_bot, add_zero, hU'rank, hadd] at hsup
  exact hsup

/-- For any `α ≤ β ≤ Module.rank 𝕜 V`, the whole space `Set.univ` is `(α, β)`-lineable. -/
theorem isPairLineable_univ {α β : Cardinal} (hαβ : α ≤ β) (hβV : β ≤ Module.rank 𝕜 V) :
    IsPairLineable 𝕜 (_root_.Set.univ : _root_.Set V) α β := by
  refine ⟨?_, fun W _ hW ↦ ?_⟩
  · rcases exists_submodule_ge_rank_eq (⊥ : Submodule 𝕜 V) (by simp) (hαβ.trans hβV) with
      ⟨W, _, hW⟩
    exact ⟨W, hW, fun _ _ ↦ Or.inl trivial⟩
  · rcases exists_submodule_ge_rank_eq W (hW ▸ hαβ) hβV with ⟨W', hle, hW'⟩
    exact ⟨W', hW', hle, fun _ _ ↦ Or.inl trivial⟩

/-- For `β ≠ 0`, the empty set is not `(α, β)`-lineable. -/
theorem not_isPairLineable_empty {α β : Cardinal} (hβ : β ≠ 0) :
    ¬ IsPairLineable 𝕜 (∅ : _root_.Set V) α β := by
  intro h
  rcases h.isLineable_right with ⟨W, hW, hWsub⟩
  have hbot : W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    simpa using hWsub hx
  exact hβ (hW.symm.trans (hbot ▸ rank_bot 𝕜 V))

end Lineability

section Spaceability

/-- A subset `A` of a topological `𝕜`-vector space `V` is spaceable if `A ∪ {0}` contains a
closed infinite-dimensional `𝕜`-subspace. -/
def IsSpaceable (𝕜 : Type*) [DivisionRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] (A : _root_.Set V) : Prop :=
  ∃ W : Submodule 𝕜 V, IsClosed (W : _root_.Set V) ∧ ℵ₀ ≤ Module.rank 𝕜 W ∧
    (W : _root_.Set V) ⊆ A ∪ {0}

/-- A subset `A` of a topological `𝕜`-vector space `V` is `κ`-spaceable (cardinal spaceable) if
`A ∪ {0}` contains a closed `𝕜`-subspace of algebraic dimension `κ`. -/
def IsCardinalSpaceable (𝕜 : Type*) [DivisionRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] (A : _root_.Set V) (κ : Cardinal) : Prop :=
  ∃ W : Submodule 𝕜 V, IsClosed (W : _root_.Set V) ∧ Module.rank 𝕜 W = κ ∧
    (W : _root_.Set V) ⊆ A ∪ {0}

/-- A subset `A` of a topological `𝕜`-vector space `V` is pointwise spaceable if every `x ∈ A`
lies in a closed infinite-dimensional `𝕜`-subspace contained in `A ∪ {0}`. -/
def IsPointwiseSpaceable (𝕜 : Type*) [DivisionRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] (A : _root_.Set V) : Prop :=
  ∀ x ∈ A, ∃ W : Submodule 𝕜 V, IsClosed (W : _root_.Set V) ∧ ℵ₀ ≤ Module.rank 𝕜 W ∧ x ∈ W ∧
    (W : _root_.Set V) ⊆ A ∪ {0}

/-- A subset `A` of a topological `𝕜`-vector space `V` is pointwise `κ`-spaceable if every
`x ∈ A` lies in a closed `𝕜`-subspace of algebraic dimension `κ` contained in `A ∪ {0}`. -/
def IsPointwiseCardinalSpaceable (𝕜 : Type*) [DivisionRing 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] [TopologicalSpace V] (A : _root_.Set V) (κ : Cardinal) : Prop :=
  ∀ x ∈ A, ∃ W : Submodule 𝕜 V, IsClosed (W : _root_.Set V) ∧ Module.rank 𝕜 W = κ ∧ x ∈ W ∧
    (W : _root_.Set V) ⊆ A ∪ {0}

/-- A subset `A` of a topological `𝕜`-vector space `V` is `(α, β)`-spaceable if it is
`α`-lineable and every `α`-dimensional `𝕜`-subspace contained in `A ∪ {0}` extends to a closed
`β`-dimensional `𝕜`-subspace contained in `A ∪ {0}`. -/
def IsPairSpaceable (𝕜 : Type*) [DivisionRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] (A : _root_.Set V) (α β : Cardinal) : Prop :=
  IsLineable 𝕜 A α ∧
    ∀ W : Submodule 𝕜 V, (W : _root_.Set V) ⊆ A ∪ {0} → Module.rank 𝕜 W = α →
      ∃ W' : Submodule 𝕜 V, IsClosed (W' : _root_.Set V) ∧ Module.rank 𝕜 W' = β ∧ W ≤ W' ∧
        (W' : _root_.Set V) ⊆ A ∪ {0}

variable {𝕜 : Type*} [DivisionRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
  [TopologicalSpace V]

/-- Characterization of `PaperLib.Set.IsSpaceable`. -/
theorem isSpaceable_iff {A : _root_.Set V} :
    IsSpaceable 𝕜 A ↔
      ∃ W : Submodule 𝕜 V, IsClosed (W : _root_.Set V) ∧ ℵ₀ ≤ Module.rank 𝕜 W ∧
        (W : _root_.Set V) ⊆ A ∪ {0} := by
  rfl

/-- Spaceability expressed via non-finiteness of the closed subspace. -/
theorem isSpaceable_iff_not_finite {A : _root_.Set V} :
    IsSpaceable 𝕜 A ↔
      ∃ W : Submodule 𝕜 V, IsClosed (W : _root_.Set V) ∧ ¬ Module.Finite 𝕜 W ∧
        (W : _root_.Set V) ⊆ A ∪ {0} := by
  simp only [isSpaceable_iff, ← Module.rank_lt_aleph0_iff, not_lt]

/-- Characterization of `PaperLib.Set.IsCardinalSpaceable`. -/
theorem isCardinalSpaceable_iff {A : _root_.Set V} {κ : Cardinal} :
    IsCardinalSpaceable 𝕜 A κ ↔
      ∃ W : Submodule 𝕜 V, IsClosed (W : _root_.Set V) ∧ Module.rank 𝕜 W = κ ∧
        (W : _root_.Set V) ⊆ A ∪ {0} := by
  rfl

/-- Characterization of `PaperLib.Set.IsPointwiseSpaceable`. -/
theorem isPointwiseSpaceable_iff {A : _root_.Set V} :
    IsPointwiseSpaceable 𝕜 A ↔
      ∀ x ∈ A, ∃ W : Submodule 𝕜 V, IsClosed (W : _root_.Set V) ∧ ℵ₀ ≤ Module.rank 𝕜 W ∧ x ∈ W ∧
        (W : _root_.Set V) ⊆ A ∪ {0} := by
  rfl

/-- Pointwise spaceability expressed via non-finiteness of the closed subspace. -/
theorem isPointwiseSpaceable_iff_not_finite {A : _root_.Set V} :
    IsPointwiseSpaceable 𝕜 A ↔
      ∀ x ∈ A, ∃ W : Submodule 𝕜 V, IsClosed (W : _root_.Set V) ∧ ¬ Module.Finite 𝕜 W ∧ x ∈ W ∧
        (W : _root_.Set V) ⊆ A ∪ {0} := by
  simp only [isPointwiseSpaceable_iff, ← Module.rank_lt_aleph0_iff, not_lt]

/-- Characterization of `PaperLib.Set.IsPointwiseCardinalSpaceable`. -/
theorem isPointwiseCardinalSpaceable_iff {A : _root_.Set V} {κ : Cardinal} :
    IsPointwiseCardinalSpaceable 𝕜 A κ ↔
      ∀ x ∈ A, ∃ W : Submodule 𝕜 V, IsClosed (W : _root_.Set V) ∧ Module.rank 𝕜 W = κ ∧ x ∈ W ∧
        (W : _root_.Set V) ⊆ A ∪ {0} := by
  rfl

/-- Characterization of `PaperLib.Set.IsPairSpaceable`. -/
theorem isPairSpaceable_iff {A : _root_.Set V} {α β : Cardinal} :
    IsPairSpaceable 𝕜 A α β ↔
      IsLineable 𝕜 A α ∧
        ∀ W : Submodule 𝕜 V, (W : _root_.Set V) ⊆ A ∪ {0} → Module.rank 𝕜 W = α →
          ∃ W' : Submodule 𝕜 V, IsClosed (W' : _root_.Set V) ∧ Module.rank 𝕜 W' = β ∧ W ≤ W' ∧
            (W' : _root_.Set V) ⊆ A ∪ {0} := by
  rfl

/-- Spaceability is monotone in the ambient set. -/
theorem IsSpaceable.mono {A B : _root_.Set V} (hA : IsSpaceable 𝕜 A) (hAB : A ⊆ B) :
    IsSpaceable 𝕜 B := by
  rcases hA with ⟨W, hcl, hrank, hWA⟩
  exact ⟨W, hcl, hrank, hWA.trans (_root_.Set.union_subset_union_left {0} hAB)⟩

/-- Cardinal spaceability is monotone in the ambient set. -/
theorem IsCardinalSpaceable.mono {A B : _root_.Set V} {κ : Cardinal}
    (hA : IsCardinalSpaceable 𝕜 A κ) (hAB : A ⊆ B) : IsCardinalSpaceable 𝕜 B κ := by
  rcases hA with ⟨W, hcl, hrank, hWA⟩
  exact ⟨W, hcl, hrank, hWA.trans (_root_.Set.union_subset_union_left {0} hAB)⟩

/-- Every `κ`-spaceable set is `κ`-lineable. -/
theorem IsCardinalSpaceable.isLineable {A : _root_.Set V} {κ : Cardinal}
    (h : IsCardinalSpaceable 𝕜 A κ) : IsLineable 𝕜 A κ := by
  rcases h with ⟨W, _, hrank, hWA⟩
  exact ⟨W, hrank, hWA⟩

/-- Every `κ`-spaceable set with `ℵ₀ ≤ κ` is spaceable. -/
theorem IsCardinalSpaceable.isSpaceable {A : _root_.Set V} {κ : Cardinal}
    (h : IsCardinalSpaceable 𝕜 A κ) (hκ : ℵ₀ ≤ κ) : IsSpaceable 𝕜 A := by
  rcases h with ⟨W, hcl, hrank, hWA⟩
  exact ⟨W, hcl, hrank ▸ hκ, hWA⟩

/-- Every nonempty pointwise spaceable set is spaceable. -/
theorem IsPointwiseSpaceable.isSpaceable {A : _root_.Set V}
    (h : IsPointwiseSpaceable 𝕜 A) (hne : A.Nonempty) : IsSpaceable 𝕜 A := by
  rcases hne with ⟨x, hx⟩
  rcases h x hx with ⟨W, hcl, hrank, _, hWA⟩
  exact ⟨W, hcl, hrank, hWA⟩

/-- Every pointwise `κ`-spaceable set is pointwise `κ`-lineable. -/
theorem IsPointwiseCardinalSpaceable.isPointwiseLineable {A : _root_.Set V} {κ : Cardinal}
    (h : IsPointwiseCardinalSpaceable 𝕜 A κ) : IsPointwiseLineable 𝕜 A κ := fun x hx ↦ by
  rcases h x hx with ⟨W, _, hrank, hxW, hWA⟩
  exact ⟨W, hrank, hxW, hWA⟩

/-- Every pointwise `κ`-spaceable set with `ℵ₀ ≤ κ` is pointwise spaceable. -/
theorem IsPointwiseCardinalSpaceable.isPointwiseSpaceable {A : _root_.Set V} {κ : Cardinal}
    (h : IsPointwiseCardinalSpaceable 𝕜 A κ) (hκ : ℵ₀ ≤ κ) : IsPointwiseSpaceable 𝕜 A :=
  fun x hx ↦ by
    rcases h x hx with ⟨W, hcl, hrank, hxW, hWA⟩
    exact ⟨W, hcl, hrank ▸ hκ, hxW, hWA⟩

/-- Every `(α, β)`-spaceable set is `(α, β)`-lineable. -/
theorem IsPairSpaceable.isPairLineable {A : _root_.Set V} {α β : Cardinal}
    (h : IsPairSpaceable 𝕜 A α β) : IsPairLineable 𝕜 A α β :=
  ⟨h.1, fun W hWA hW ↦ by
    rcases h.2 W hWA hW with ⟨W', _, hW', hle, hW'A⟩
    exact ⟨W', hW', hle, hW'A⟩⟩

/-- Every `(α, β)`-spaceable set is `β`-spaceable. -/
theorem IsPairSpaceable.isCardinalSpaceable_right {A : _root_.Set V} {α β : Cardinal}
    (h : IsPairSpaceable 𝕜 A α β) : IsCardinalSpaceable 𝕜 A β := by
  rcases h.1 with ⟨W, hW, hWA⟩
  rcases h.2 W hWA hW with ⟨W', hcl, hW', _, hW'A⟩
  exact ⟨W', hcl, hW', hW'A⟩

/-- Every `(α, β)`-spaceable set with `ℵ₀ ≤ β` is spaceable. -/
theorem IsPairSpaceable.isSpaceable {A : _root_.Set V} {α β : Cardinal}
    (h : IsPairSpaceable 𝕜 A α β) (hβ : ℵ₀ ≤ β) : IsSpaceable 𝕜 A :=
  h.isCardinalSpaceable_right.isSpaceable hβ

/-- A set is `(0, β)`-spaceable if and only if it is `β`-spaceable. -/
@[simp]
theorem isPairSpaceable_zero_left_iff {A : _root_.Set V} {β : Cardinal} :
    IsPairSpaceable 𝕜 A 0 β ↔ IsCardinalSpaceable 𝕜 A β := by
  refine ⟨IsPairSpaceable.isCardinalSpaceable_right,
    fun h ↦ ⟨isLineable_zero A, fun W _ hW ↦ ?_⟩⟩
  rcases h with ⟨W', hcl, hW', hW'A⟩
  exact ⟨W', hcl, hW', (eq_bot_of_rank_eq_zero hW) ▸ bot_le, hW'A⟩

/-- If `A` contains a nonzero vector and every nonzero `x ∈ A` belongs to a closed `β`-dimensional
subspace inside `A ∪ {0}`, then `A` is `(1, β)`-spaceable. -/
theorem isPairSpaceable_one_left_of_forall {A : _root_.Set V} {β : Cardinal}
    (hne : ∃ x ∈ A, x ≠ 0)
    (h : ∀ x ∈ A, x ≠ 0 → ∃ W : Submodule 𝕜 V, IsClosed (W : _root_.Set V) ∧ Module.rank 𝕜 W = β ∧
      x ∈ W ∧ (W : _root_.Set V) ⊆ A ∪ {0}) :
    IsPairSpaceable 𝕜 A 1 β := by
  refine ⟨?_, fun W hWA hW ↦ ?_⟩
  · rcases hne with ⟨x, hxA, hx0⟩
    rcases h x hxA hx0 with ⟨W, _, _, hxW, hWA⟩
    refine ⟨𝕜 ∙ x, rank_span_singleton_eq_one hx0, ?_⟩
    exact _root_.Set.Subset.trans ((Submodule.span_singleton_le_iff_mem x W).mpr hxW) hWA
  · rcases (rank_submodule_eq_one_iff W).mp hW with ⟨v₀, hv₀W, hv₀ne, hWle⟩
    have hv₀A : v₀ ∈ A := (hWA hv₀W).resolve_right hv₀ne
    rcases h v₀ hv₀A hv₀ne with ⟨W', hcl, hW', hv₀W', hW'A⟩
    exact ⟨W', hcl, hW', hWle.trans ((Submodule.span_singleton_le_iff_mem v₀ W').mpr hv₀W'), hW'A⟩

/-- When `A ∪ {0}` is closed under scalar multiplication, `(1, β)`-spaceability is equivalent to
having a nonzero vector and covering every nonzero `x ∈ A` by a closed `β`-dimensional subspace
inside `A ∪ {0}`. -/
theorem isPairSpaceable_one_left_iff {A : _root_.Set V} {β : Cardinal}
    (hsmul : ∀ c : 𝕜, ∀ x ∈ A, c • x ∈ A ∪ {0}) :
    IsPairSpaceable 𝕜 A 1 β ↔
      (∃ x ∈ A, x ≠ 0) ∧
        ∀ x ∈ A, x ≠ 0 → ∃ W : Submodule 𝕜 V, IsClosed (W : _root_.Set V) ∧ Module.rank 𝕜 W = β ∧
          x ∈ W ∧ (W : _root_.Set V) ⊆ A ∪ {0} := by
  refine ⟨fun h ↦ ⟨?_, fun x hxA hx0 ↦ ?_⟩, fun ⟨hne, hall⟩ ↦
    isPairSpaceable_one_left_of_forall hne hall⟩
  · rcases h.1 with ⟨W, hW, hWA⟩
    rcases (rank_submodule_eq_one_iff W).mp hW with ⟨v₀, hv₀W, hv₀ne, _⟩
    exact ⟨v₀, (hWA hv₀W).resolve_right hv₀ne, hv₀ne⟩
  · have hspan : ((𝕜 ∙ x : Submodule 𝕜 V) : _root_.Set V) ⊆ A ∪ {0} := by
      rintro y hy
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      exact hsmul c x hxA
    rcases h.2 (𝕜 ∙ x) hspan (rank_span_singleton_eq_one hx0) with ⟨W', hcl, hW', hle, hW'A⟩
    exact ⟨W', hcl, hW', hle (Submodule.mem_span_singleton_self x), hW'A⟩

/-- For any `α ≤ Module.rank 𝕜 V`, the whole space `Set.univ` is
`(α, Module.rank 𝕜 V)`-spaceable. -/
theorem isPairSpaceable_univ_rank {α : Cardinal} (hα : α ≤ Module.rank 𝕜 V) :
    IsPairSpaceable 𝕜 (_root_.Set.univ : _root_.Set V) α (Module.rank 𝕜 V) :=
  ⟨(isPairLineable_univ hα le_rfl).isLineable_left,
    fun _ _ _ ↦ ⟨⊤, isClosed_univ, rank_top 𝕜 V, le_top, fun _ _ ↦ Or.inl trivial⟩⟩

/-- For `β ≠ 0`, the empty set is not `(α, β)`-spaceable. -/
theorem not_isPairSpaceable_empty {α β : Cardinal} (hβ : β ≠ 0) :
    ¬ IsPairSpaceable 𝕜 (∅ : _root_.Set V) α β :=
  fun h ↦ not_isPairLineable_empty hβ h.isPairLineable

end Spaceability

end PaperLib.Set

/-! ### Submodule union avoidance -/

namespace PaperLib.Submodule

/-- A submodule contained in the union of two submodules is contained in one of them. -/
theorem le_or_le_of_subset_union {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {W U₁ U₂ : _root_.Submodule R M} (h : (W : Set M) ⊆ (U₁ : Set M) ∪ (U₂ : Set M)) :
    W ≤ U₁ ∨ W ≤ U₂ := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  rcases not_le_iff_exists_mem_notMem.mp h1 with ⟨x, hxW, hx1⟩
  rcases not_le_iff_exists_mem_notMem.mp h2 with ⟨y, hyW, hy2⟩
  have hx2 : x ∈ U₂ := (h hxW).resolve_left hx1
  have hy1 : y ∈ U₁ := (h hyW).resolve_right hy2
  rcases h (W.add_mem hxW hyW) with hxy1 | hxy2
  · exact hx1 (by simpa using U₁.sub_mem hxy1 hy1)
  · exact hy2 (by simpa using U₂.sub_mem hxy2 hx2)

end PaperLib.Submodule

/-! ### Countable partition of infinite subsets of `ℕ` -/

namespace PaperLib.Nat

/-- Given an infinite subset `S ⊆ ℕ`, `partitionSubseq hS k` is the `k`-th strictly increasing
subsequence in a Cantor-pairing partition of `S` into countably many pairwise disjoint infinite
blocks. -/
noncomputable def partitionSubseq {S : Set ℕ} (hS : S.Infinite) (k r : ℕ) : ℕ :=
  (@_root_.Nat.Subtype.orderIsoOfNat S hS.to_subtype (_root_.Nat.pair k r) : ℕ)

/-- `PaperLib.Nat.partitionSubseq hS k r` agrees with `Nat.nth (· ∈ S) (Nat.pair k r)`. -/
theorem partitionSubseq_eq_nth {S : Set ℕ} (hS : S.Infinite) (k r : ℕ) :
    partitionSubseq hS k r = _root_.Nat.nth (· ∈ S) (_root_.Nat.pair k r) :=
  (_root_.Nat.nth_apply_eq_orderIsoOfNat hS (_root_.Nat.pair k r)).symm

/-- Every term of `PaperLib.Nat.partitionSubseq hS k` lies in `S`. -/
theorem partitionSubseq_mem {S : Set ℕ} (hS : S.Infinite) (k r : ℕ) :
    partitionSubseq hS k r ∈ S := by
  rw [partitionSubseq_eq_nth]
  exact _root_.Nat.nth_mem_of_infinite hS (_root_.Nat.pair k r)

/-- For each block index `k`, `PaperLib.Nat.partitionSubseq hS k` is strictly increasing. -/
theorem partitionSubseq_strictMono {S : Set ℕ} (hS : S.Infinite) (k : ℕ) :
    StrictMono (partitionSubseq hS k) := by
  intro r₁ r₂ h
  rw [partitionSubseq_eq_nth, partitionSubseq_eq_nth]
  exact _root_.Nat.nth_strictMono hS (_root_.Nat.pair_lt_pair_right k h)

/-- For each block index `k`, `PaperLib.Nat.partitionSubseq hS k` is injective. -/
theorem partitionSubseq_injective {S : Set ℕ} (hS : S.Infinite) (k : ℕ) :
    Function.Injective (partitionSubseq hS k) :=
  (partitionSubseq_strictMono hS k).injective

/-- Two terms of `PaperLib.Nat.partitionSubseq hS` coincide if and only if both their block and
position indices coincide. -/
@[simp]
theorem partitionSubseq_inj {S : Set ℕ} (hS : S.Infinite) {k₁ r₁ k₂ r₂ : ℕ} :
    partitionSubseq hS k₁ r₁ = partitionSubseq hS k₂ r₂ ↔ k₁ = k₂ ∧ r₁ = r₂ := by
  rw [partitionSubseq_eq_nth, partitionSubseq_eq_nth,
    (_root_.Nat.nth_injective (p := (· ∈ S)) hS).eq_iff, _root_.Nat.pair_eq_pair]

/-- Distinct blocks of `PaperLib.Nat.partitionSubseq hS` have disjoint ranges. -/
theorem disjoint_range_partitionSubseq {S : Set ℕ} (hS : S.Infinite) {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) :
    Disjoint (Set.range (partitionSubseq hS k₁)) (Set.range (partitionSubseq hS k₂)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨r₁, rfl⟩ ⟨r₂, h⟩
  exact hk ((partitionSubseq_inj hS).mp h.symm).1

/-- Each block of `PaperLib.Nat.partitionSubseq hS` has infinite range. -/
theorem infinite_range_partitionSubseq {S : Set ℕ} (hS : S.Infinite) (k : ℕ) :
    (Set.range (partitionSubseq hS k)).Infinite :=
  Set.infinite_range_of_injective (partitionSubseq_injective hS k)

/-- The ranges of the blocks `PaperLib.Nat.partitionSubseq hS k` cover `S`. -/
theorem iUnion_range_partitionSubseq {S : Set ℕ} (hS : S.Infinite) :
    (⋃ k : ℕ, Set.range (partitionSubseq hS k)) = S := by
  classical
  ext n
  simp only [Set.mem_iUnion, Set.mem_range]
  refine ⟨?_, fun hn ↦ ?_⟩
  · rintro ⟨k, r, rfl⟩
    exact partitionSubseq_mem hS k r
  · refine ⟨(_root_.Nat.unpair (_root_.Nat.count (· ∈ S) n)).1,
      (_root_.Nat.unpair (_root_.Nat.count (· ∈ S) n)).2, ?_⟩
    rw [partitionSubseq_eq_nth, _root_.Nat.pair_unpair, _root_.Nat.nth_count hn]

end PaperLib.Nat

/-! ### Finite-coordinate linear independence projection -/

namespace PaperLib.LinearIndependent

/-- Any finite `𝕜`-linearly independent family of sequences `ℕ → 𝕜` over a division ring `𝕜`
remains linearly independent after restriction to the first `n₀` coordinates for some `n₀`. -/
theorem exists_fin_restrict {𝕜 ι : Type*} [DivisionRing 𝕜] [Finite ι]
    {v : ι → ℕ → 𝕜} (hv : _root_.LinearIndependent 𝕜 v) :
    ∃ n₀ : ℕ, _root_.LinearIndependent 𝕜 (fun i (j : Fin n₀) ↦ v i j) := by
  classical
  cases nonempty_fintype ι
  let φ (n : ℕ) : (ι → 𝕜) →ₗ[𝕜] (Fin n → 𝕜) :=
    { toFun := fun c j ↦ ∑ i, c i * v i j
      map_add' := fun c d ↦ by
        ext j
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        ext j
        simp [mul_assoc, Finset.mul_sum] }
  let K (n : ℕ) : Submodule 𝕜 (ι → 𝕜) := LinearMap.ker (φ n)
  have hK_anti : ∀ {n m : ℕ}, n ≤ m → K m ≤ K n := by
    intro n m hnm c hc
    rw [LinearMap.mem_ker] at hc ⊢
    ext j
    have hj := congrFun hc ⟨j.val, lt_of_lt_of_le j.isLt hnm⟩
    simpa [φ] using hj
  have hdesc : ∀ d : ℕ, ∀ n : ℕ, Module.finrank 𝕜 (K n) = d → ∃ n₀ : ℕ, K n₀ = ⊥ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro n hd
      by_cases hbot : K n = ⊥
      · exact ⟨n, hbot⟩
      · rcases Submodule.exists_mem_ne_zero_of_ne_bot hbot with ⟨c, hcK, hc0⟩
        have hsum_ne : ∑ i, c i • v i ≠ 0 := by
          intro hzero
          exact hc0 (funext (Fintype.linearIndependent_iff.mp hv c hzero))
        have hexj : ∃ j : ℕ, (∑ i, c i • v i) j ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hsum_ne (funext hall)
        rcases hexj with ⟨j, hj⟩
        let m := max n (j + 1)
        have hlt_sub : K m < K n := by
          refine lt_of_le_of_ne (hK_anti (le_max_left n (j + 1))) ?_
          intro heq
          have hcm : c ∈ K m := heq ▸ hcK
          have hjm : j < m := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right n (j + 1))
          have hzero := congrFun (LinearMap.mem_ker.mp hcm) ⟨j, hjm⟩
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hzero
          have hval : (∑ i, c i • v i) j = ∑ i, c i * v i j := by
            simp [Finset.sum_apply, smul_eq_mul]
          exact hj (hval.trans hzero)
        have hfin_lt : Module.finrank 𝕜 (K m) < d :=
          hd ▸ Submodule.finrank_lt_finrank_of_lt hlt_sub
        exact ih (Module.finrank 𝕜 (K m)) hfin_lt m rfl
  rcases hdesc (Module.finrank 𝕜 (K 0)) 0 rfl with ⟨n₀, hn₀⟩
  refine ⟨n₀, Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_⟩
  have hcK : c ∈ K n₀ := by
    rw [LinearMap.mem_ker]
    ext j
    have hj := congrFun hc j
    simpa [φ, Finset.sum_apply, smul_eq_mul] using hj
  rw [hn₀, Submodule.mem_bot] at hcK
  exact fun i ↦ congrFun hcK i

end PaperLib.LinearIndependent
