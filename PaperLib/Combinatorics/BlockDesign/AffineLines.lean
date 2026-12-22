module

public import PaperLib.Combinatorics.BlockDesign.AdditiveDesign
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Affine Lines, Point--Line Designs of `AG(n, q)`, and Disjoint-Line Unions

Foundational affine geometry block designs over finite fields: vanishing of
$\sum_{t \in \mathbb{F}_q} t$ for $q > 2$, `AffineSubspace.IsAffineLine`, the point--line
family `Finset.affineLines` of $\mathrm{AG}(n, q)$ forming a $(q^n, q, 1)$-BIBD (strictly
additive for $q > 2$), strict additivity for arbitrary families of pairwise disjoint affine
line unions when $q > 2$, and non-additivity obstructions when $q = 2$.

## Main declarations

- `FiniteField.sum_univ_eq_zero_of_two_lt_card`: vanishing of `∑ t : F, t` when `2 < #F`.
- `AffineSubspace.IsAffineLine`, `AffineSubspace.IsAffineLine.parallel_iff_direction_eq`,
  `AffineSubspace.IsAffineLine.disjoint_of_parallel_of_ne`,
  `AffineSubspace.IsAffineLine.exists_mk'_span_singleton`: `1`-dimensional nonempty affine
  subspaces and their direction representation.
- `Finset.affineLineFinset`, `Finset.card_affineLineFinset`, `Finset.coe_affineLineFinset`,
  `Finset.affineLineFinset_smul_right`, `Finset.affineLineFinset_add_smul_left`,
  `Finset.affineLineFinset_eq_of_mem_of_mem_of_ne`, `Finset.eq_or_disjoint_affineLineFinset`,
  `Finset.affineLineFinset_eq_iff`, `Finset.card_field_nsmul_eq_zero`,
  `Finset.sum_affineLineFinset_eq_smul`, `Finset.sum_affineLineFinset_eq_zero`: explicit finite
  point sets `L_V(a, v) = {a + t • v | t ∈ F}`, line sum identity, and zero-sum property for
  `2 < #F`.
- `Finset.affineLines`, `Finset.mem_affineLines_iff_exists_isAffineLine`,
  `Finset.isZeroSumBlocks_affineLines`, `Finset.isStrictlyAdditiveDesign_affineLines`,
  `Finset.isBIBD_affineLines`: point--line family of $\mathrm{AG}(n, q)$, $(q^n, q, 1)$-BIBD,
  and strict additivity for $q > 2$.
- `Finset.sum_biUnion_eq_zero_of_subset_affineLines`,
  `Finset.isZeroSumBlocks_of_forall_eq_biUnion_affineLines`,
  `Finset.isStrictlyAdditiveDesign_of_forall_eq_biUnion_affineLines`,
  `BlockIncidence.isZeroSumBlocks_of_forall_eq_biUnion_affineLines`,
  `BlockIncidence.isStrictlyAdditiveDesign_of_forall_eq_biUnion_affineLines`: strict additivity
  for unions of pairwise disjoint affine lines when `2 < #F`.
- `Finset.not_isZeroSumBlocks_affineLines_of_card_eq_two`,
  `Finset.not_isAdditiveDesign_affineLines_of_card_eq_two`,
  `Finset.not_isStrictlyAdditiveDesign_affineLines_of_card_eq_two`: non-additivity obstructions
  over $\mathbb{F}_2$.

## References

* Anamari Nakic, *The first example of a simple $2-(81,6,2)$ design*, arXiv:2307.08784 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Affine

namespace FiniteField

/-- In any finite field `F` with `2 < Fintype.card F`, the sum of all elements vanishes. -/
theorem sum_univ_eq_zero_of_two_lt_card {F : Type*} [Field F] [Fintype F]
    (hF : 2 < Fintype.card F) : (∑ t : F, t) = 0 := by
  simpa using FiniteField.sum_pow_lt_card_sub_one F 1 (by omega)

end FiniteField

namespace AffineSubspace

section AffineLine

variable {F V P : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [AddTorsor V P]

/-- An affine subspace `L : AffineSubspace F P` is an *affine line* (`AffineSubspace.IsAffineLine`)
if it is nonempty and its direction has `F`-dimension `1`. -/
def IsAffineLine (L : AffineSubspace F P) : Prop :=
  (L : Set P).Nonempty ∧ Module.finrank F L.direction = 1

/-- Definitional unfolding of `AffineSubspace.IsAffineLine`. -/
lemma isAffineLine_def (L : AffineSubspace F P) :
    L.IsAffineLine = ((L : Set P).Nonempty ∧ Module.finrank F L.direction = 1) :=
  rfl

/-- Characterization of `AffineSubspace.IsAffineLine`. -/
@[simp, grind =]
lemma isAffineLine_iff {L : AffineSubspace F P} :
    L.IsAffineLine ↔ (L : Set P).Nonempty ∧ Module.finrank F L.direction = 1 :=
  Iff.rfl

/-- Every affine line is nonempty as a set of points. -/
lemma IsAffineLine.nonempty {L : AffineSubspace F P} (hL : L.IsAffineLine) :
    (L : Set P).Nonempty :=
  hL.1

/-- Every affine line has `1`-dimensional direction subspace. -/
lemma IsAffineLine.finrank_direction {L : AffineSubspace F P} (hL : L.IsAffineLine) :
    Module.finrank F L.direction = 1 :=
  hL.2

/-- Every affine line is distinct from `⊥`. -/
lemma IsAffineLine.ne_bot {L : AffineSubspace F P} (hL : L.IsAffineLine) : L ≠ ⊥ :=
  (nonempty_iff_ne_bot L).mp hL.nonempty

/-- Two affine lines are parallel iff they have equal direction subspaces. -/
theorem IsAffineLine.parallel_iff_direction_eq {L₁ L₂ : AffineSubspace F P}
    (h₁ : L₁.IsAffineLine) (h₂ : L₂.IsAffineLine) :
    L₁ ∥ L₂ ↔ L₁.direction = L₂.direction := by
  rw [parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  exact and_iff_left ⟨fun h ↦ absurd h h₁.ne_bot, fun h ↦ absurd h h₂.ne_bot⟩

/-- Two distinct parallel affine lines are disjoint. -/
theorem IsAffineLine.disjoint_of_parallel_of_ne {L₁ L₂ : AffineSubspace F P}
    (hpar : L₁ ∥ L₂) (hne : L₁ ≠ L₂) : Disjoint (L₁ : Set P) (L₂ : Set P) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne_empty
  exact hne (ext_of_direction_eq hpar.direction_eq (Set.ne_empty_iff_nonempty.mp hne_empty))

/-- The affine subspace `mk' a (F ∙ v)` with `v ≠ 0` is an affine line. -/
theorem isAffineLine_mk'_span_singleton (a : P) {v : V} (hv : v ≠ 0) :
    (mk' a (F ∙ v)).IsAffineLine :=
  ⟨⟨a, self_mem_mk' a _⟩, by rw [direction_mk', finrank_span_singleton hv]⟩

/-- Every affine line `L : AffineSubspace F P` equals `mk' a (F ∙ v)` for some `a ∈ L` and
`v ≠ 0`. -/
theorem IsAffineLine.exists_mk'_span_singleton {L : AffineSubspace F P} (hL : L.IsAffineLine) :
    ∃ (a : P) (v : V), v ≠ 0 ∧ L = mk' a (F ∙ v) := by
  obtain ⟨a, ha⟩ := hL.nonempty
  obtain ⟨⟨v, hv_mem⟩, hv₀, hv_span⟩ := finrank_eq_one_iff'.mp hL.finrank_direction
  have hv : v ≠ 0 := Subtype.coe_ne_coe.mpr hv₀
  have hdir : L.direction = F ∙ v := by
    ext x
    rw [Submodule.mem_span_singleton]
    exact ⟨fun hx ↦ let ⟨c, hc⟩ := hv_span ⟨x, hx⟩; ⟨c, congrArg Subtype.val hc⟩,
      fun ⟨c, hc⟩ ↦ hc ▸ L.direction.smul_mem c hv_mem⟩
  refine ⟨a, v, hv, ext_of_direction_eq ?_ ⟨a, ha, self_mem_mk' a _⟩⟩
  rw [direction_mk', hdir]

end AffineLine

end AffineSubspace

namespace Finset

section AffineLineExplicit

/-- For any finite field `F`, `Fintype.card F` annihilates every `F`-module element. -/
lemma card_field_nsmul_eq_zero (F : Type*) [Field F] [Fintype F] {V : Type*}
    [AddCommGroup V] [Module F V] (x : V) : Fintype.card F • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul F (Fintype.card F) x, Nat.cast_card_eq_zero, zero_smul]

private lemma add_smul_injective (F : Type*) [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] (a : V) {v : V} (hv : v ≠ 0) :
    Function.Injective (fun t : F ↦ a + t • v) := by
  intro t₁ t₂ h
  have hsub : (t₁ - t₂) • v = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel h
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)

/-- The finite affine line `L_V(a, v) = {a + t • v | t ∈ F}` in an `F`-vector space `V`. -/
def affineLineFinset (F : Type*) [Field F] [Fintype F] {V : Type*} [AddCommGroup V] [Module F V]
    [DecidableEq V] (a v : V) : Finset V :=
  (Finset.univ : Finset F).image (fun t ↦ a + t • v)

/-- Definitional unfolding of `Finset.affineLineFinset`. -/
lemma affineLineFinset_def (F : Type*) [Field F] [Fintype F] {V : Type*} [AddCommGroup V]
    [Module F V] [DecidableEq V] (a v : V) :
    affineLineFinset F a v = (Finset.univ : Finset F).image (fun t ↦ a + t • v) :=
  rfl

/-- An element `x : V` lies on `Finset.affineLineFinset F a v` iff `x = a + t • v` for some
`t : F`. -/
@[simp, grind =]
lemma mem_affineLineFinset_iff {F : Type*} [Field F] [Fintype F] {V : Type*} [AddCommGroup V]
    [Module F V] [DecidableEq V] {a v x : V} :
    x ∈ affineLineFinset F a v ↔ ∃ t : F, a + t • v = x := by
  simp [affineLineFinset_def]

/-- The base point `a` lies on `Finset.affineLineFinset F a v`. -/
lemma mem_affineLineFinset_self (F : Type*) [Field F] [Fintype F] {V : Type*} [AddCommGroup V]
    [Module F V] [DecidableEq V] (a v : V) : a ∈ affineLineFinset F a v :=
  mem_affineLineFinset_iff.mpr ⟨0, by simp⟩

/-- The point `a + v` lies on `Finset.affineLineFinset F a v`. -/
lemma add_mem_affineLineFinset (F : Type*) [Field F] [Fintype F] {V : Type*} [AddCommGroup V]
    [Module F V] [DecidableEq V] (a v : V) : a + v ∈ affineLineFinset F a v :=
  mem_affineLineFinset_iff.mpr ⟨1, by simp⟩

/-- When `v ≠ 0`, `Finset.affineLineFinset F a v` has cardinality `Fintype.card F`. -/
lemma card_affineLineFinset (F : Type*) [Field F] [Fintype F] {V : Type*} [AddCommGroup V]
    [Module F V] [DecidableEq V] (a : V) {v : V} (hv : v ≠ 0) :
    #(affineLineFinset F a v) = Fintype.card F := by
  rw [affineLineFinset_def, card_image_of_injective _ (add_smul_injective F a hv), card_univ]

/-- As a set, `Finset.affineLineFinset F a v` coincides with `AffineSubspace.mk' a (F ∙ v)`. -/
lemma coe_affineLineFinset (F : Type*) [Field F] [Fintype F] {V : Type*} [AddCommGroup V]
    [Module F V] [DecidableEq V] (a v : V) :
    (affineLineFinset F a v : Set V) = (AffineSubspace.mk' a (F ∙ v) : Set V) := by
  ext x
  rw [mem_coe, mem_affineLineFinset_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_span_singleton]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rw [← ht, add_sub_cancel_left]⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht, add_sub_cancel]⟩⟩

/-- Replacing `v` by a nonzero scalar multiple `c • v` preserves `Finset.affineLineFinset`. -/
lemma affineLineFinset_smul_right (F : Type*) [Field F] [Fintype F] {V : Type*} [AddCommGroup V]
    [Module F V] [DecidableEq V] (a : V) {v : V} {c : F} (hc : c ≠ 0) :
    affineLineFinset F a (c • v) = affineLineFinset F a v := by
  ext x
  simp only [mem_affineLineFinset_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t * c, by rwa [← smul_smul]⟩, fun ⟨t, ht⟩ ↦ ⟨t * c⁻¹, ?_⟩⟩
  rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one, ht]

/-- Shifting the base point `a` along `F ∙ v` preserves `Finset.affineLineFinset`. -/
lemma affineLineFinset_add_smul_left (F : Type*) [Field F] [Fintype F] {V : Type*} [AddCommGroup V]
    [Module F V] [DecidableEq V] (a v : V) (t₀ : F) :
    affineLineFinset F (a + t₀ • v) v = affineLineFinset F a v := by
  ext x
  simp only [mem_affineLineFinset_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t₀ + t, by rwa [add_smul, ← add_assoc]⟩, fun ⟨t, ht⟩ ↦ ⟨t - t₀, ?_⟩⟩
  rw [add_assoc, ← add_smul, add_sub_cancel, ht]

/-- Two affine lines with the same direction vector are either equal or disjoint. -/
lemma eq_or_disjoint_affineLineFinset (F : Type*) [Field F] [Fintype F] {V : Type*}
    [AddCommGroup V] [Module F V] [DecidableEq V] {a₁ a₂ v : V} :
    affineLineFinset F a₁ v = affineLineFinset F a₂ v ∨
      Disjoint (affineLineFinset F a₁ v) (affineLineFinset F a₂ v) := by
  by_cases hne : ∃ z, z ∈ affineLineFinset F a₁ v ∧ z ∈ affineLineFinset F a₂ v
  · obtain ⟨z, hz₁, hz₂⟩ := hne
    rcases mem_affineLineFinset_iff.mp hz₁ with ⟨t₁, rfl⟩
    rcases mem_affineLineFinset_iff.mp hz₂ with ⟨t₂, htz⟩
    left
    calc
      affineLineFinset F a₁ v = affineLineFinset F (a₁ + t₁ • v) v :=
        (affineLineFinset_add_smul_left F a₁ v t₁).symm
      _ = affineLineFinset F (a₂ + t₂ • v) v := by rw [htz]
      _ = affineLineFinset F a₂ v := affineLineFinset_add_smul_left F a₂ v t₂
  · push Not at hne
    exact Or.inr (disjoint_left.mpr hne)

end AffineLineExplicit

section AffineLineProps

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [DecidableEq V]

/-- Any two distinct points `x ≠ y` on `affineLineFinset F a v` determine the same line
`affineLineFinset F x (y - x)`. -/
theorem affineLineFinset_eq_of_mem_of_mem_of_ne {a v x y : V}
    (hx : x ∈ affineLineFinset F a v) (hy : y ∈ affineLineFinset F a v) (hxy : x ≠ y) :
    affineLineFinset F a v = affineLineFinset F x (y - x) := by
  rcases mem_affineLineFinset_iff.mp hx with ⟨t₁, rfl⟩
  rcases mem_affineLineFinset_iff.mp hy with ⟨t₂, hy_eq⟩
  have hsub : y - (a + t₁ • v) = (t₂ - t₁) • v := by rw [← hy_eq, sub_smul]; abel
  have ht : t₂ - t₁ ≠ 0 := fun h0 ↦ hxy (by rw [← hy_eq, sub_eq_zero.mp h0])
  rw [hsub, affineLineFinset_smul_right F (a + t₁ • v) ht, affineLineFinset_add_smul_left]

/-- Two lines `affineLineFinset F a₁ v₁` and `affineLineFinset F a₂ v₂` (`v₂ ≠ 0`) are equal iff
`v₂ ∈ F ∙ v₁` and `a₂ - a₁ ∈ F ∙ v₁`. -/
lemma affineLineFinset_eq_iff {a₁ a₂ v₁ v₂ : V} (hv₂ : v₂ ≠ 0) :
    affineLineFinset F a₁ v₁ = affineLineFinset F a₂ v₂ ↔
      v₂ ∈ F ∙ v₁ ∧ a₂ - a₁ ∈ F ∙ v₁ := by
  constructor
  · intro heq
    have ha₂ : a₂ ∈ affineLineFinset F a₁ v₁ := heq ▸ mem_affineLineFinset_self F a₂ v₂
    have ha₂v : a₂ + v₂ ∈ affineLineFinset F a₁ v₁ := heq ▸ add_mem_affineLineFinset F a₂ v₂
    rcases mem_affineLineFinset_iff.mp ha₂ with ⟨t₀, ht₀⟩
    rcases mem_affineLineFinset_iff.mp ha₂v with ⟨t₁, ht₁⟩
    simp only [Submodule.mem_span_singleton]
    refine ⟨⟨t₁ - t₀, ?_⟩, ⟨t₀, ?_⟩⟩
    · rw [sub_smul]
      calc t₁ • v₁ - t₀ • v₁ = (a₁ + t₁ • v₁) - (a₁ + t₀ • v₁) := by abel
        _ = (a₂ + v₂) - a₂ := by rw [ht₁, ht₀]
        _ = v₂ := add_sub_cancel_left a₂ v₂
    · rw [← ht₀, add_sub_cancel_left]
  · rintro ⟨hv_mem, ha_mem⟩
    simp only [Submodule.mem_span_singleton] at hv_mem ha_mem
    rcases hv_mem with ⟨c, rfl⟩
    rcases ha_mem with ⟨t₀, ht₀⟩
    have hc : c ≠ 0 := by rintro rfl; exact hv₂ (zero_smul F v₁)
    rw [eq_add_of_sub_eq' ht₀.symm, affineLineFinset_smul_right F _ hc,
      affineLineFinset_add_smul_left]

/-- For any finite field `F` and `v ≠ 0`, the sum over `affineLineFinset F a v` is
`(∑ t : F, t) • v`. -/
theorem sum_affineLineFinset_eq_smul (a : V) {v : V} (hv : v ≠ 0) :
    ∑ x ∈ affineLineFinset F a v, x = (∑ t : F, t) • v := by
  rw [affineLineFinset_def, sum_image (fun _ _ _ _ h ↦ add_smul_injective F a hv h),
    sum_add_distrib, sum_const, card_univ, card_field_nsmul_eq_zero F a, zero_add, ← sum_smul]

/-- For `2 < Fintype.card F` and `v ≠ 0`, the sum of all points on `affineLineFinset F a v` is
`0`. -/
theorem sum_affineLineFinset_eq_zero (hF : 2 < Fintype.card F) (a : V) {v : V} (hv : v ≠ 0) :
    ∑ x ∈ affineLineFinset F a v, x = 0 := by
  rw [sum_affineLineFinset_eq_smul a hv, FiniteField.sum_univ_eq_zero_of_two_lt_card hF, zero_smul]

end AffineLineProps

section PointLineFamily

/-- The point--line family `L(V)` of `AG(n, q)`, consisting of all `Finset.affineLineFinset F a v`
with `a ∈ V` and `v ∈ V \ {0}`. -/
def affineLines (F V : Type*) [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
    [DecidableEq V] : Finset (Finset V) :=
  ((Finset.univ : Finset V) ×ˢ ((Finset.univ : Finset V).erase 0)).image
    (fun p ↦ affineLineFinset F p.1 p.2)

/-- Definitional unfolding of `Finset.affineLines`. -/
lemma affineLines_def (F V : Type*) [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V] :
    affineLines F V =
      ((Finset.univ : Finset V) ×ˢ ((Finset.univ : Finset V).erase 0)).image
        (fun p ↦ affineLineFinset F p.1 p.2) :=
  rfl

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
  [DecidableEq V]

/-- Characterization of membership in `Finset.affineLines F V`. -/
@[simp, grind =]
lemma mem_affineLines_iff {β : Finset V} :
    β ∈ affineLines F V ↔ ∃ a v : V, v ≠ 0 ∧ affineLineFinset F a v = β := by
  simp [affineLines_def]

/-- Bridge between `Finset.affineLines F V` and `1`-dimensional `AffineSubspace F V`s: a finite
subset `β ⊆ V` lies in `affineLines F V` iff `(β : Set V) = (L : Set V)` for an affine line
`L : AffineSubspace F V`. -/
theorem mem_affineLines_iff_exists_isAffineLine {β : Finset V} :
    β ∈ affineLines F V ↔
      ∃ L : AffineSubspace F V, L.IsAffineLine ∧ (β : Set V) = (L : Set V) := by
  rw [mem_affineLines_iff]
  constructor
  · rintro ⟨a, v, hv, rfl⟩
    exact ⟨AffineSubspace.mk' a (F ∙ v), AffineSubspace.isAffineLine_mk'_span_singleton a hv,
      coe_affineLineFinset F a v⟩
  · rintro ⟨L, hL, hβ⟩
    obtain ⟨a, v, hv, rfl⟩ := hL.exists_mk'_span_singleton
    exact ⟨a, v, hv, coe_injective (by rw [coe_affineLineFinset, hβ])⟩

/-- Filter bridge between `Finset.affineLines F V` and `AffineSubspace.IsAffineLine`: `β` lies in
`affineLines F V` iff `β = Finset.univ.filter (· ∈ L)` for an affine line `L`. -/
theorem mem_affineLines_iff_exists_isAffineLine_filter {β : Finset V} :
    β ∈ affineLines F V ↔
      ∃ L : AffineSubspace F V,
        L.IsAffineLine ∧ (by classical exact (Finset.univ : Finset V).filter (· ∈ L)) = β := by
  rw [mem_affineLines_iff_exists_isAffineLine]
  refine exists_congr fun L ↦ and_congr_right fun _ ↦ ?_
  classical
  rw [← coe_inj, coe_filter]
  exact ⟨fun h ↦ by ext x; simp [← SetLike.mem_coe, ← h],
    fun h ↦ by ext x; simp [← SetLike.mem_coe, ← h]⟩

/-- For `2 < Fintype.card F`, every block in `Finset.affineLines F V` sums to `0`. -/
theorem isZeroSumBlocks_affineLines (hF : 2 < Fintype.card F) :
    (affineLines F V).IsZeroSumBlocks := by
  rw [isZeroSumBlocks_iff]
  intro β hβ
  rcases mem_affineLines_iff.mp hβ with ⟨a, v, hv, rfl⟩
  exact sum_affineLineFinset_eq_zero hF a hv

/-- For `2 < Fintype.card F`, `Finset.affineLines F V` is a strictly additive design. -/
theorem isStrictlyAdditiveDesign_affineLines (hF : 2 < Fintype.card F) :
    (affineLines F V).IsStrictlyAdditiveDesign :=
  (isZeroSumBlocks_affineLines hF).isStrictlyAdditiveDesign

/-- Whenever `1 ≤ Module.finrank F V`, `Finset.affineLines F V` is a
`(Fintype.card V, Fintype.card F, 1)`-BIBD. -/
theorem isBIBD_affineLines :
    1 ≤ Module.finrank F V → (affineLines F V).IsBIBD (Fintype.card V) (Fintype.card F) 1 := by
  intro _
  rw [isBIBD_iff]
  refine ⟨rfl, Nat.one_pos, ?_, fun T hT ↦ ?_⟩
  · intro β hβ
    rcases mem_affineLines_iff.mp hβ with ⟨a, v, hv, rfl⟩
    exact card_affineLineFinset F a hv
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hT
    have hv : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    let L₀ : Finset V := affineLineFinset F x (y - x)
    have hfilter : (affineLines F V).filter ({x, y} ⊆ ·) = {L₀} := by
      ext β
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hβ, hsub⟩
        rcases mem_affineLines_iff.mp hβ with ⟨a, v, _, rfl⟩
        rw [insert_subset_iff, singleton_subset_iff] at hsub
        exact affineLineFinset_eq_of_mem_of_mem_of_ne hsub.1 hsub.2 hxy
      · rintro rfl
        refine ⟨mem_affineLines_iff.mpr ⟨x, y - x, hv, rfl⟩,
          insert_subset_iff.mpr ⟨mem_affineLineFinset_self F x (y - x),
            singleton_subset_iff.mpr (mem_affineLineFinset_iff.mpr ⟨1, by simp⟩)⟩⟩
    rw [hfilter, card_singleton]

/-- When `1 ≤ Module.finrank F V`, `Finset.affineLines F V` is nonempty. -/
lemma affineLines_nonempty (hdim : 1 ≤ Module.finrank F V) :
    (affineLines F V).Nonempty := by
  have hlt : 1 < Fintype.card F := Fintype.one_lt_card
  have hcard : 2 ≤ Fintype.card V := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V)]
    exact le_trans hlt (Nat.le_self_pow (by omega) _)
  exact (isBIBD_affineLines (F := F) (V := V) hdim).nonempty hcard

/-- For `2 < Fintype.card F`, any union of pairwise disjoint lines from `Finset.affineLines F V`
sums to `0`. -/
theorem sum_biUnion_eq_zero_of_subset_affineLines (hF : 2 < Fintype.card F)
    {M : Finset (Finset V)} (hM : M ⊆ affineLines F V)
    (hdisj : (M : Set (Finset V)).PairwiseDisjoint id) :
    ∑ x ∈ M.biUnion id, x = 0 := by
  rw [sum_biUnion fun L₁ hL₁ L₂ hL₂ hne ↦ hdisj hL₁ hL₂ hne]
  exact sum_eq_zero fun L hL ↦ isZeroSumBlocks_affineLines hF L (hM hL)

/-- For `2 < Fintype.card F`, any `Finset` block family whose blocks are unions of pairwise disjoint
affine lines in `Finset.affineLines F V` has zero-sum blocks. -/
theorem isZeroSumBlocks_of_forall_eq_biUnion_affineLines (hF : 2 < Fintype.card F)
    {B : Finset (Finset V)}
    (hB : ∀ β ∈ B, ∃ M ⊆ affineLines F V,
      (M : Set (Finset V)).PairwiseDisjoint id ∧ M.biUnion id = β) :
    B.IsZeroSumBlocks := by
  rw [isZeroSumBlocks_iff]
  intro β hβ
  obtain ⟨M, hM, hdisj, rfl⟩ := hB β hβ
  exact sum_biUnion_eq_zero_of_subset_affineLines hF hM hdisj

/-- For `2 < Fintype.card F`, any `Finset` block family whose blocks are unions of pairwise disjoint
affine lines in `Finset.affineLines F V` is strictly additive. -/
theorem isStrictlyAdditiveDesign_of_forall_eq_biUnion_affineLines (hF : 2 < Fintype.card F)
    {B : Finset (Finset V)}
    (hB : ∀ β ∈ B, ∃ M ⊆ affineLines F V,
      (M : Set (Finset V)).PairwiseDisjoint id ∧ M.biUnion id = β) :
    B.IsStrictlyAdditiveDesign :=
  (isZeroSumBlocks_of_forall_eq_biUnion_affineLines hF hB).isStrictlyAdditiveDesign

end PointLineFamily

end Finset

namespace BlockIncidence

section DisjointLineUnions

variable {F V B : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
  [DecidableEq V]

/-- For `2 < Fintype.card F`, any indexed block family whose blocks are unions of pairwise disjoint
affine lines in `Finset.affineLines F V` has zero-sum blocks. -/
theorem isZeroSumBlocks_of_forall_eq_biUnion_affineLines (hF : 2 < Fintype.card F)
    {blocks : B → Finset V}
    (hB : ∀ b : B, ∃ M ⊆ Finset.affineLines F V,
      (M : Set (Finset V)).PairwiseDisjoint id ∧ M.biUnion id = blocks b) :
    IsZeroSumBlocks blocks := by
  rw [isZeroSumBlocks_iff]
  intro b
  obtain ⟨M, hM, hdisj, hb⟩ := hB b
  rw [← hb]
  exact Finset.sum_biUnion_eq_zero_of_subset_affineLines hF hM hdisj

/-- For `2 < Fintype.card F`, any indexed block family whose blocks are unions of pairwise disjoint
affine lines in `Finset.affineLines F V` is strictly additive. -/
theorem isStrictlyAdditiveDesign_of_forall_eq_biUnion_affineLines (hF : 2 < Fintype.card F)
    {blocks : B → Finset V}
    (hB : ∀ b : B, ∃ M ⊆ Finset.affineLines F V,
      (M : Set (Finset V)).PairwiseDisjoint id ∧ M.biUnion id = blocks b) :
    IsStrictlyAdditiveDesign blocks :=
  (isZeroSumBlocks_of_forall_eq_biUnion_affineLines hF hB).isStrictlyAdditiveDesign

end DisjointLineUnions

end BlockIncidence

namespace Finset

section CardTwoObstructions

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [DecidableEq V]

private lemma card_eq_two_elems (hF : Fintype.card F = 2) (t : F) : t = 0 ∨ t = 1 := by
  classical
  have huniv : (Finset.univ : Finset F) = {0, 1} := by
    refine Eq.symm (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_)
    rw [Finset.card_univ, hF, Finset.card_pair zero_ne_one]
  simpa using (huniv ▸ Finset.mem_univ t : t ∈ ({0, 1} : Finset F))

private lemma affineLineFinset_of_card_eq_two (hF : Fintype.card F = 2) (a v : V) :
    affineLineFinset F a v = {a, a + v} := by
  ext x
  rw [mem_affineLineFinset_iff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    rcases card_eq_two_elems hF t with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

omit [DecidableEq V] in
private lemma exists_three_distinct_of_two_le_finrank [Finite V] (hF : Fintype.card F = 2)
    (hdim : 2 ≤ Module.finrank F V) :
    ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hV4 : 4 ≤ Fintype.card V := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V), hF]
    exact le_trans (by decide) (Nat.pow_le_pow_right (by decide) hdim)
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := 3)
    (by rw [card_univ]; omega)
  obtain ⟨x, S', hxS', rfl, hS'⟩ := card_eq_succ.mp hS
  obtain ⟨y, z, hyz, rfl⟩ := card_eq_two.mp hS'
  simp only [mem_insert, mem_singleton, not_or] at hxS'
  exact ⟨x, y, z, hxS'.1, hxS'.2, hyz⟩

variable [Fintype V]

/-- When `Fintype.card F = 2` and `1 ≤ Module.finrank F V`, `Finset.affineLines F V` does not have
zero-sum blocks. -/
theorem not_isZeroSumBlocks_affineLines_of_card_eq_two (hF : Fintype.card F = 2)
    (hdim : 1 ≤ Module.finrank F V) : ¬ (affineLines F V).IsZeroSumBlocks := by
  intro hzero
  obtain ⟨L, hL⟩ := affineLines_nonempty (F := F) (V := V) hdim
  rcases mem_affineLines_iff.mp hL with ⟨a, v, hv, rfl⟩
  have hsum := hzero (affineLineFinset F a v) hL
  rw [affineLineFinset_of_card_eq_two hF a v, sum_pair (fun h ↦ hv (by simpa using h.symm)),
    ← add_assoc, ← two_smul ℕ a, ← hF, card_field_nsmul_eq_zero F a, zero_add] at hsum
  exact hv hsum

/-- When `Fintype.card F = 2` and `2 ≤ Module.finrank F V`, `Finset.affineLines F V` is not an
additive design (via the swap obstruction). -/
theorem not_isAdditiveDesign_affineLines_of_card_eq_two (hF : Fintype.card F = 2)
    (hdim : 2 ≤ Module.finrank F V) : ¬ (affineLines F V).IsAdditiveDesign := by
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := exists_three_distinct_of_two_le_finrank hF hdim
  have hL₁ : affineLineFinset F x (y - x) ∈ affineLines F V :=
    mem_affineLines_iff.mpr ⟨x, y - x, sub_ne_zero.mpr hxy.symm, rfl⟩
  have hL₂ : affineLineFinset F x (z - x) ∈ affineLines F V :=
    mem_affineLines_iff.mpr ⟨x, z - x, sub_ne_zero.mpr hxz.symm, rfl⟩
  have hb₁ : (⟨affineLineFinset F x (y - x), hL₁⟩ : ↥(affineLines F V)).val = insert y {x} := by
    change affineLineFinset F x (y - x) = insert y {x}
    rw [affineLineFinset_of_card_eq_two hF, add_sub_cancel, pair_comm]
  have hb₂ : (⟨affineLineFinset F x (z - x), hL₂⟩ : ↥(affineLines F V)).val = insert z {x} := by
    change affineLineFinset F x (z - x) = insert z {x}
    rw [affineLineFinset_of_card_eq_two hF, add_sub_cancel, pair_comm]
  exact BlockIncidence.not_isAdditiveDesign_of_insert_eq hyz (by simp [hxy.symm])
    (by simp [hxz.symm]) hb₁ hb₂

/-- When `Fintype.card F = 2` and `1 ≤ Module.finrank F V`, `Finset.affineLines F V` is not a
strictly additive design. -/
theorem not_isStrictlyAdditiveDesign_affineLines_of_card_eq_two (hF : Fintype.card F = 2)
    (hdim : 1 ≤ Module.finrank F V) : ¬ (affineLines F V).IsStrictlyAdditiveDesign := by
  rcases Nat.lt_or_eq_of_le hdim with h2 | h1
  · exact fun h ↦ not_isAdditiveDesign_affineLines_of_card_eq_two hF h2 h.isAdditiveDesign
  · rintro ⟨G, _, e, hsum⟩
    classical
    let _ : Fintype G := Fintype.ofEquiv V e
    have hV2 : Fintype.card V = 2 := by
      rw [Module.card_eq_pow_finrank (K := F) (V := V), hF, ← h1, pow_one]
    have hG2 : Fintype.card G = 2 := (Fintype.card_congr e.symm).trans hV2
    have hGnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨L, hL⟩ := affineLines_nonempty (F := F) (V := V) hdim
    rcases mem_affineLines_iff.mp hL with ⟨a, v, hv, rfl⟩
    have hline : affineLineFinset F a v = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [card_affineLineFinset F a hv, hF, hV2])
    have hs := hsum ⟨_, hL⟩
    dsimp only at hs
    rw [hline] at hs
    have himg : Finset.univ.image e = (Finset.univ : Finset G) := by
      ext g
      exact ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_image.mpr ⟨e.symm g, mem_univ _, e.apply_symm_apply g⟩⟩
    have hsumG : ∑ g : G, g = 0 := by
      rw [← himg, sum_image (fun x _ y _ h ↦ e.injective h)]
      exact hs
    obtain ⟨g, hg0⟩ := exists_ne (0 : G)
    have hGuniv : (Finset.univ : Finset G) = {0, g} := by
      refine Eq.symm (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_)
      rw [Finset.card_univ, hG2, Finset.card_pair hg0.symm]
    rw [hGuniv, sum_pair hg0.symm, zero_add] at hsumG
    exact hg0 hsumG

end CardTwoObstructions

end Finset
