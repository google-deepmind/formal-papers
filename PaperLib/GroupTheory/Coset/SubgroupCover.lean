module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ENat.Lattice

import PaperLib.GroupTheory.Coset.Cover
import Mathlib.GroupTheory.IndexNormal

/-!
# Proper Subgroup Coverings and Scorza's Three-Subgroup Theorem

This module develops the theory of finite proper subgroup coverings of multiplicative groups
(`Subgroup`) and additive groups (`AddSubgroup`), without unnecessary finiteness, commutativity, or
decidability hypotheses:

1. **Proper subgroup coverings and covering number (`ℕ∞`)**: `Subgroup.IsProperCover`,
   `Subgroup.IsCoverable`, and `Subgroup.coveringNumber` (together with their `@[to_additive]`
   `AddSubgroup` counterparts), complete `ℕ∞` characterization lemmas (`coveringNumber_eq_top_iff`,
   `coveringNumber_ne_top_iff`, `coveringNumber_lt_top_iff`, `le_coveringNumber_iff`,
   `coveringNumber_le_of_cover`, `coveringNumber_le_card_of_isProperCover`,
   `coveringNumber_eq_nat_iff`), and isomorphism invariance
   (`Subgroup.coveringNumber_congr`, `AddEquiv.addSubgroupCoveringNumber_eq`).
2. **Impossible sizes $0, 1, 2$, cyclic obstruction, and quotient bounds**: no group is covered by
   at most two proper subgroups (`Subgroup.union_proper_ne_univ`,
   `Subgroup.three_le_coveringNumber`), cyclic and subsingleton groups are not coverable
   (`Subgroup.not_isCoverable_of_isCyclic`, `Subgroup.coveringNumber_eq_top_of_isCyclic`,
   `Subgroup.coveringNumber_eq_top_of_subsingleton`), and surjective pullbacks and normal quotients
   satisfy `Subgroup.coveringNumber_le_of_surjective`, `Subgroup.coveringNumber_le_quotient`,
   `Subgroup.coveringNumber_quotient_le_of_cover`, and
   `Subgroup.coveringNumber_quotient_eq_of_cover`.
3. **Scorza's Theorem (1926)**: complete structural decomposition of any three-subgroup cover
   $G = H_0 \cup H_1 \cup H_2$ without commutativity or finiteness (pairwise intersections equal
   $K = H_0 \cap H_1 \cap H_2$, relative indices $[H_i : K] = 2$, automatic normality
   $K \trianglelefteq G$ of index $4$, universal square-membership $g^2 \in K$, and explicit
   isomorphism $G / K \simeq (\mathbb{Z}/2\mathbb{Z})^2$ carrying $H_0, H_1, H_2$ to the three
   lines of $(\mathbb{Z}/2\mathbb{Z})^2$), culminating in `Subgroup.coveringNumber_eq_three_iff`,
   `AddSubgroup.coveringNumber_eq_three_iff`, and `AddSubgroup.coveringNumber_eq_three_iff_comm`.
4. **Domain-authentic `[Nontrivial]` witnesses**: `ZMod 2 × ZMod 2` ($\sigma = 3$), `ℤ`
   ($\sigma = \infty$), and `ZMod 4` ($\sigma = \infty$).

## Main declarations

- `Subgroup.IsProperCover`, `AddSubgroup.IsProperCover`, `Subgroup.IsCoverable`,
  `AddSubgroup.IsCoverable`, `Subgroup.coveringNumber`, `AddSubgroup.coveringNumber`,
  `Subgroup.coveringNumber_eq_top_iff`, `Subgroup.coveringNumber_ne_top_iff`,
  `Subgroup.le_coveringNumber_iff`, `Subgroup.coveringNumber_le_of_cover`,
  `Subgroup.coveringNumber_le_card_of_isProperCover`, `Subgroup.coveringNumber_eq_nat_iff`,
  `Subgroup.coveringNumber_congr`, `AddEquiv.addSubgroupCoveringNumber_eq`.
- `Subgroup.union_proper_ne_univ`, `AddSubgroup.union_proper_ne_univ`,
  `Subgroup.three_le_coveringNumber`, `AddSubgroup.three_le_coveringNumber`,
  `Subgroup.not_isCoverable_of_isCyclic`, `Subgroup.coveringNumber_eq_top_of_isCyclic`,
  `AddSubgroup.coveringNumber_eq_top_of_isAddCyclic`, `Subgroup.coveringNumber_le_of_surjective`,
  `Subgroup.isProperCover_map_mk'_of_le`, `Subgroup.coveringNumber_quotient_le_of_cover`,
  `Subgroup.coveringNumber_quotient_eq_of_cover`.
- `Subgroup.inf_eq_inf_inf_of_union_three_eq_univ`,
  `Subgroup.relIndex_inf_inf_eq_two_of_union_three_eq_univ`,
  `Subgroup.normal_inf_inf_of_union_three_eq_univ`,
  `Subgroup.sq_mem_inf_inf_of_union_three_eq_univ`,
  `Subgroup.index_inf_inf_eq_four_of_union_three_eq_univ`,
  `AddSubgroup.exists_addEquiv_quotient_inf_inf_of_union_three_eq_univ`,
  `Subgroup.exists_mulEquiv_quotient_inf_inf_of_union_three_eq_univ`,
  `Subgroup.coveringNumber_eq_three_iff`, `AddSubgroup.coveringNumber_eq_three_iff`,
  `AddSubgroup.coveringNumber_eq_three_iff_comm`.
- `AddSubgroup.coveringNumber_zmod_two_prod_zmod_two`, `AddSubgroup.coveringNumber_int`,
  `AddSubgroup.coveringNumber_zmod_four`.

## References

* Malcolm Hoong Wai Chen, *Rings as unions of proper ideals*, arXiv:2508.05455 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

/-! ### 1. Proper subgroup coverings and covering number (`ℕ∞`) -/

namespace Subgroup

section Defs
variable {G G' ι : Type*} [Group G] [Group G']

/-- A finite family `(H i)_{i ∈ s}` of subgroups of `G` is a *proper subgroup covering* if every
`H i` (`i ∈ s`) is a proper subgroup (`H i ≠ ⊤`) and their union equals `G`. -/
@[to_additive /-- A finite family `(H i)_{i ∈ s}` of additive subgroups of `G` is a *proper
subgroup covering* if every `H i` (`i ∈ s`) is a proper subgroup (`H i ≠ ⊤`) and their union
equals `G`. -/]
def IsProperCover (s : Finset ι) (H : ι → Subgroup G) : Prop :=
  (∀ i ∈ s, H i ≠ ⊤) ∧ (⋃ i ∈ s, (H i : Set G)) = Set.univ

/-- Definitional unfolding of `Subgroup.IsProperCover`. -/
@[to_additive /-- Definitional unfolding of `AddSubgroup.IsProperCover`. -/]
theorem isProperCover_def (s : Finset ι) (H : ι → Subgroup G) :
    IsProperCover s H = ((∀ i ∈ s, H i ≠ ⊤) ∧ (⋃ i ∈ s, (H i : Set G)) = Set.univ) := (rfl)

/-- Characterization of `Subgroup.IsProperCover`. -/
@[to_additive (attr := simp, grind =)]
theorem isProperCover_iff {s : Finset ι} {H : ι → Subgroup G} :
    IsProperCover s H ↔ (∀ i ∈ s, H i ≠ ⊤) ∧ (⋃ i ∈ s, (H i : Set G)) = Set.univ := Iff.rfl

/-- Properness of members of a proper subgroup covering. -/
@[to_additive]
theorem IsProperCover.ne_top {s : Finset ι} {H : ι → Subgroup G} (h : IsProperCover s H) {i : ι}
    (hi : i ∈ s) : H i ≠ ⊤ :=
  h.1 i hi

/-- Union identity of a proper subgroup covering. -/
@[to_additive]
theorem IsProperCover.iUnion_eq_univ {s : Finset ι} {H : ι → Subgroup G} (h : IsProperCover s H) :
    (⋃ i ∈ s, (H i : Set G)) = Set.univ :=
  h.2

/-- Every element of `G` belongs to at least one member of a proper subgroup covering. -/
@[to_additive]
theorem IsProperCover.exists_mem {s : Finset ι} {H : ι → Subgroup G} (h : IsProperCover s H)
    (g : G) : ∃ i ∈ s, g ∈ H i := by
  have hg : g ∈ ⋃ i ∈ s, (H i : Set G) := h.2.symm ▸ Set.mem_univ g
  simpa using hg

/-- A proper subgroup covering on `Finset.univ` of `Fin n` corresponds to properness and full union
over `Fin n`. -/
@[to_additive]
theorem isProperCover_univ_iff {n : ℕ} {H : Fin n → Subgroup G} :
    IsProperCover Finset.univ H ↔ (∀ i, H i ≠ ⊤) ∧ (⋃ i, (H i : Set G)) = Set.univ := by
  simp [IsProperCover]

variable (G) in
/-- A group `G` is *coverable by proper subgroups* if `G` is the union of finitely many proper
subgroups. -/
@[to_additive /-- An additive group `G` is *coverable by proper subgroups* if `G` is the union of
finitely many proper additive subgroups. -/]
def IsCoverable : Prop :=
  ∃ (n : ℕ) (H : Fin n → Subgroup G), (∀ i, H i ≠ ⊤) ∧ (⋃ i, (H i : Set G)) = Set.univ

variable (G) in
/-- Definitional unfolding of `Subgroup.IsCoverable`. -/
@[to_additive /-- Definitional unfolding of `AddSubgroup.IsCoverable`. -/]
theorem isCoverable_def :
    IsCoverable G =
      ∃ (n : ℕ) (H : Fin n → Subgroup G), (∀ i, H i ≠ ⊤) ∧ (⋃ i, (H i : Set G)) = Set.univ :=
  (rfl)

/-- Characterization of `Subgroup.IsCoverable`. -/
@[to_additive]
theorem isCoverable_iff :
    IsCoverable G ↔
      ∃ (n : ℕ) (H : Fin n → Subgroup G), (∀ i, H i ≠ ⊤) ∧ (⋃ i, (H i : Set G)) = Set.univ :=
  Iff.rfl

/-- Equivalence between `Subgroup.IsCoverable G` and the existence of a `Finset` of subgroups
forming a proper cover via `id`. -/
@[to_additive]
theorem isCoverable_iff_exists_finset :
    IsCoverable G ↔ ∃ s : Finset (Subgroup G), IsProperCover s id := by
  classical
  constructor
  · rintro ⟨n, H, hproper, hcov⟩
    refine ⟨Finset.univ.image H, ?_, by simpa [Set.biUnion_image] using hcov⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
    rintro _ i rfl; exact hproper i
  · rintro ⟨s, hproper, hcov⟩
    let e := s.equivFin
    refine ⟨s.card, fun i ↦ (e.symm i).val, fun i ↦ hproper _ (e.symm i).property, ?_⟩
    ext g; simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
    obtain ⟨K, hKs, hgK⟩ := Set.mem_iUnion₂.mp (hcov.symm ▸ Set.mem_univ g)
    exact ⟨e ⟨K, hKs⟩, by simpa using hgK⟩

/-- Any `IsProperCover` witnesses `IsCoverable`. -/
@[to_additive]
theorem IsProperCover.isCoverable {s : Finset ι} {H : ι → Subgroup G} (h : IsProperCover s H) :
    IsCoverable G := by
  let e := s.equivFin
  refine ⟨s.card, fun i ↦ H (e.symm i).val, fun i ↦ h.1 _ (e.symm i).property, ?_⟩
  ext g; simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
  obtain ⟨k, hks, hgk⟩ := h.exists_mem g
  exact ⟨e ⟨k, hks⟩, by simpa using hgk⟩

variable (G) in
/-- The *subgroup covering number* $\sigma(G) \in \mathbb{N}\infty$ of a group `G`: the minimum
number of proper subgroups of `G` whose union equals `G`, or `⊤` if `G` is not coverable by proper
subgroups. -/
@[to_additive /-- The *additive subgroup covering number* $\sigma(G) \in \mathbb{N}\infty$ of an
additive group `G`: the minimum number of proper additive subgroups of `G` whose union equals `G`,
or `⊤` if `G` is not coverable by proper additive subgroups. -/]
noncomputable def coveringNumber : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ H : Fin n → Subgroup G, (∀ i, H i ≠ ⊤) ∧ (⋃ i, (H i : Set G)) = Set.univ),
    (n : ℕ∞)

variable (G) in
/-- Definitional unfolding of `Subgroup.coveringNumber`. -/
@[to_additive /-- Definitional unfolding of `AddSubgroup.coveringNumber`. -/]
theorem coveringNumber_def :
    coveringNumber G =
      ⨅ (n : ℕ) (_ : ∃ H : Fin n → Subgroup G, (∀ i, H i ≠ ⊤) ∧ (⋃ i, (H i : Set G)) = Set.univ),
        (n : ℕ∞) := (rfl)

/-- Universal lower-bound characterization of `Subgroup.coveringNumber`. -/
@[to_additive]
theorem le_coveringNumber_iff {m : ℕ∞} :
    m ≤ coveringNumber G ↔
      ∀ (n : ℕ) (H : Fin n → Subgroup G),
        (∀ i, H i ≠ ⊤) → (⋃ i, (H i : Set G)) = Set.univ → m ≤ (n : ℕ∞) := by
  simp only [coveringNumber, le_iInf_iff, forall_exists_index, and_imp]

/-- Any proper cover of `G` indexed by `Fin n` bounds `coveringNumber G` above by `n`. -/
@[to_additive]
theorem coveringNumber_le_of_cover {n : ℕ} (H : Fin n → Subgroup G) (hproper : ∀ i, H i ≠ ⊤)
    (hcov : (⋃ i, (H i : Set G)) = Set.univ) : coveringNumber G ≤ n :=
  iInf₂_le n ⟨H, hproper, hcov⟩

/-- Any `Finset`-indexed proper subgroup covering bounds `coveringNumber G` above by `s.card`. -/
@[to_additive]
theorem coveringNumber_le_card_of_isProperCover {s : Finset ι} {H : ι → Subgroup G}
    (h : IsProperCover s H) : coveringNumber G ≤ s.card := by
  let e := s.equivFin
  refine coveringNumber_le_of_cover (fun i ↦ H (e.symm i).val) (fun i ↦ h.1 _
      (e.symm i).property) ?_
  ext g; simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
  obtain ⟨k, hks, hgk⟩ := h.exists_mem g
  exact ⟨e ⟨k, hks⟩, by simpa using hgk⟩

/-- `Subgroup.coveringNumber G = ⊤` if and only if `G` is not coverable by proper subgroups. -/
@[to_additive]
theorem coveringNumber_eq_top_iff : coveringNumber G = ⊤ ↔ ¬ IsCoverable G := by
  simp only [coveringNumber, iInf_eq_top, ENat.natCast_ne_top, imp_false, IsCoverable, not_exists]

/-- `Subgroup.coveringNumber G ≠ ⊤` if and only if `G` is coverable by proper subgroups. -/
@[to_additive]
theorem coveringNumber_ne_top_iff : coveringNumber G ≠ ⊤ ↔ IsCoverable G :=
  coveringNumber_eq_top_iff.not_left

/-- `Subgroup.coveringNumber G < ⊤` if and only if `G` is coverable by proper subgroups. -/
@[to_additive]
theorem coveringNumber_lt_top_iff : coveringNumber G < ⊤ ↔ IsCoverable G := by
  rw [lt_top_iff_ne_top, coveringNumber_ne_top_iff]

/-- If `coveringNumber G` equals a natural number `n`, there exists a proper cover of size `n`. -/
@[to_additive]
theorem exists_cover_of_coveringNumber_eq_nat {n : ℕ} (h : coveringNumber G = n) :
    ∃ H : Fin n → Subgroup G, (∀ i, H i ≠ ⊤) ∧ (⋃ i, (H i : Set G)) = Set.univ := by
  by_contra hno
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ coveringNumber G := by
    rw [le_coveringNumber_iff]; intro m H hproper hcov
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hm := coveringNumber_le_of_cover H hproper hcov; rw [h, Nat.cast_le] at hm; omega
    · exact (hno ⟨H, hproper, hcov⟩).elim
    · exact Nat.cast_le.mpr hgt
  rw [h, Nat.cast_le] at hle; omega

/-- Exact natural-number characterization of `Subgroup.coveringNumber G = n`: `G` admits a cover by
`n` proper subgroups and admits no cover by fewer than `n` proper subgroups. -/
@[to_additive]
theorem coveringNumber_eq_nat_iff {n : ℕ} :
    coveringNumber G = n ↔
      (∃ H : Fin n → Subgroup G, (∀ i, H i ≠ ⊤) ∧ (⋃ i, (H i : Set G)) = Set.univ) ∧
        ∀ m : ℕ, m < n →
          ¬ ∃ H : Fin m → Subgroup G, (∀ i, H i ≠ ⊤) ∧ (⋃ i, (H i : Set G)) = Set.univ := by
  refine ⟨fun h ↦ ⟨exists_cover_of_coveringNumber_eq_nat h, fun m hm ⟨H, hp, hc⟩ ↦ ?_⟩, ?_⟩
  · have hle := coveringNumber_le_of_cover H hp hc; rw [h, Nat.cast_le] at hle; omega
  · rintro ⟨⟨H, hproper, hcov⟩, hmin⟩
    refine le_antisymm (coveringNumber_le_of_cover H hproper hcov) (le_coveringNumber_iff.mpr ?_)
    intro m H' hproper' hcov'; by_contra! hlt; rw [Nat.cast_lt] at hlt
    exact hmin m hlt ⟨H', hproper', hcov'⟩

end Defs

/-! ### 2. Impossible sizes $0, 1, 2$, cyclic obstruction, and quotient bounds -/

section BasicBounds
variable {G Q : Type*} [Group G] [Group Q]

/-- Pulling back proper covers along a surjective homomorphism `f : G →* Q` gives
`coveringNumber G ≤ coveringNumber Q`. -/
@[to_additive /-- Pulling back proper covers along a surjective additive homomorphism `f : G →+ Q`
gives `coveringNumber G ≤ coveringNumber Q`. -/]
theorem coveringNumber_le_of_surjective (f : G →* Q) (hf : Function.Surjective f) :
    coveringNumber G ≤ coveringNumber Q := by
  rw [le_coveringNumber_iff]; intro n K hproper hcov
  refine coveringNumber_le_of_cover (fun i ↦ (K i).comap f) (fun i htop ↦ hproper i ?_) ?_
  · rw [eq_top_iff]; intro q _; obtain ⟨g, rfl⟩ := hf q
    exact (show g ∈ (K i).comap f by rw [htop]; trivial)
  · ext g; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    simpa using (show f g ∈ ⋃ i, (K i : Set Q) from hcov.symm ▸ Set.mem_univ (f g))

/-- Quotient monotonicity: for every normal subgroup `N` of `G`,
`coveringNumber G ≤ coveringNumber (G ⧸ N)`. -/
@[to_additive /-- Quotient monotonicity: for every normal additive subgroup `N` of `G`,
`coveringNumber G ≤ coveringNumber (G ⧸ N)`. -/]
theorem coveringNumber_le_quotient (N : Subgroup G) [N.Normal] :
    coveringNumber G ≤ coveringNumber (G ⧸ N) :=
  coveringNumber_le_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Pushing forward a proper subgroup covering `(H i)_{i ∈ s}` of `G` with `N ≤ H i` along
`QuotientGroup.mk' N` yields a proper subgroup covering of `G ⧸ N`. -/
@[to_additive /-- Pushing forward a proper additive subgroup covering `(H i)_{i ∈ s}` of `G` with
`N ≤ H i` along `QuotientAddGroup.mk' N` yields a proper additive subgroup covering of `G ⧸ N`. -/]
theorem isProperCover_map_mk'_of_le {ι : Type*} {s : Finset ι} {H : ι → Subgroup G}
    (N : Subgroup G) [N.Normal] (hcov : IsProperCover s H) (hN : ∀ i ∈ s, N ≤ H i) :
    IsProperCover s (fun i ↦ (H i).map (QuotientGroup.mk' N)) := by
  refine ⟨fun i hi htop ↦ hcov.1 i hi ?_, ?_⟩
  · change (H i).map (QuotientGroup.mk' N) = ⊤ at htop
    rw [eq_top_iff]; intro g _
    obtain ⟨h, hh, hgh⟩ := Subgroup.mem_map.mp
      (show QuotientGroup.mk' N g ∈ (H i).map (QuotientGroup.mk' N) by rw [htop]; trivial)
    have hker : h⁻¹ * g ∈ N := by
      rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]; exact hgh
    simpa using (H i).mul_mem hh (hN i hi hker)
  · ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    simp only [Set.mem_iUnion, SetLike.mem_coe, Subgroup.mem_map, Set.mem_univ, iff_true]
    obtain ⟨i, hi, hg⟩ := hcov.exists_mem g; exact ⟨i, hi, g, hg, rfl⟩

/-- If `(H i)_{i : Fin n}` is a proper cover of `G` and `N ≤ H i` for all `i`, then
`coveringNumber (G ⧸ N) ≤ n`. -/
@[to_additive /-- If `(H i)_{i : Fin n}` is a proper cover of `G` and `N ≤ H i` for all `i`, then
`coveringNumber (G ⧸ N) ≤ n`. -/]
theorem coveringNumber_quotient_le_of_cover {n : ℕ} (N : Subgroup G) [N.Normal]
    (H : Fin n → Subgroup G) (hproper : ∀ i, H i ≠ ⊤) (hcov : (⋃ i, (H i : Set G)) = Set.univ)
    (hN : ∀ i, N ≤ H i) : coveringNumber (G ⧸ N) ≤ n := by
  simpa using coveringNumber_le_card_of_isProperCover
    (isProperCover_map_mk'_of_le N (isProperCover_univ_iff.mpr ⟨hproper, hcov⟩) fun i _ ↦ hN i)

/-- Exact quotient invariance: if `coveringNumber G = n` is achieved by proper subgroups `H i` all
containing a normal subgroup `N`, then `coveringNumber (G ⧸ N) = coveringNumber G`. -/
@[to_additive /-- Exact quotient invariance: if `coveringNumber G = n` is achieved by proper
additive subgroups `H i` all containing a normal additive subgroup `N`, then
`coveringNumber (G ⧸ N) = coveringNumber G`. -/]
theorem coveringNumber_quotient_eq_of_cover {n : ℕ} (N : Subgroup G) [N.Normal]
    (hn : coveringNumber G = n) (H : Fin n → Subgroup G) (hproper : ∀ i, H i ≠ ⊤)
    (hcov : (⋃ i, (H i : Set G)) = Set.univ) (hN : ∀ i, N ≤ H i) :
    coveringNumber (G ⧸ N) = coveringNumber G :=
  le_antisymm (hn ▸ coveringNumber_quotient_le_of_cover N H hproper hcov hN)
    (coveringNumber_le_quotient N)

/-- No group is the union of two proper subgroups. -/
@[to_additive /-- No additive group is the union of two proper additive subgroups. -/]
theorem union_proper_ne_univ {H₁ H₂ : Subgroup G} (h₁ : H₁ ≠ ⊤) (h₂ : H₂ ≠ ⊤) :
    (H₁ : Set G) ∪ (H₂ : Set G) ≠ Set.univ := by
  intro hcov
  have ⟨x, hx₁⟩ : ∃ x : G, x ∉ H₁ := by by_contra! hall; exact h₁ (eq_top_iff.mpr fun g _ ↦ hall g)
  have ⟨y, hy₂⟩ : ∃ y : G, y ∉ H₂ := by by_contra! hall; exact h₂ (eq_top_iff.mpr fun g _ ↦ hall g)
  have hx₂ : x ∈ H₂ :=
    (show x ∈ (H₁ : Set G) ∪ (H₂ : Set G) from hcov.symm ▸ Set.mem_univ x).resolve_left hx₁
  have hy₁ : y ∈ H₁ :=
    (show y ∈ (H₁ : Set G) ∪ (H₂ : Set G) from hcov.symm ▸ Set.mem_univ y).resolve_right hy₂
  rcases (show x * y ∈ (H₁ : Set G) ∪ (H₂ : Set G) from hcov.symm ▸ Set.mem_univ (x * y)) with
    hxy₁ | hxy₂
  · exact hx₁ (by simpa using H₁.mul_mem hxy₁ (H₁.inv_mem hy₁))
  · exact hy₂ (by simpa using H₂.mul_mem (H₂.inv_mem hx₂) hxy₂)

variable (G) in
/-- Every group (including trivial and infinite groups) has subgroup covering number at least
`3`. -/
@[to_additive /-- Every additive group (including trivial and infinite additive groups) has additive
subgroup covering number at least `3`. -/]
theorem three_le_coveringNumber : (3 : ℕ∞) ≤ coveringNumber G := by
  rw [le_coveringNumber_iff]; intro n H hproper hcov
  rcases n with _ | _ | _ | n
  · have h1 : (1 : G) ∈ ⋃ i : Fin 0, (H i : Set G) := hcov.symm ▸ Set.mem_univ 1; simp at h1
  · refine (hproper 0 (eq_top_iff.mpr fun g _ ↦ ?_)).elim
    simpa [Fin.exists_fin_one] using (show g ∈ ⋃ i : Fin 1, (H i : Set G) from
      hcov.symm ▸ Set.mem_univ g)
  · refine (union_proper_ne_univ (hproper 0) (hproper 1) ?_).elim
    ext g; simp only [Set.mem_union, SetLike.mem_coe, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ g)
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · exact (Nat.cast_le (α := ℕ∞)).mpr (Nat.le_add_left 3 n)

/-- Subsingleton groups are not coverable by proper subgroups. -/
@[to_additive /-- Subsingleton additive groups are not coverable by proper additive subgroups. -/]
theorem not_isCoverable_of_subsingleton [Subsingleton G] : ¬ IsCoverable G := by
  rintro ⟨_ | n, H, hproper, hcov⟩
  · have h1 : (1 : G) ∈ ⋃ i : Fin 0, (H i : Set G) := hcov.symm ▸ Set.mem_univ 1; simp at h1
  · exact hproper 0 (Subsingleton.elim (H 0) ⊤)

/-- Subsingleton groups have covering number `⊤`. -/
@[to_additive (attr := simp)]
theorem coveringNumber_eq_top_of_subsingleton [Subsingleton G] : coveringNumber G = ⊤ :=
  coveringNumber_eq_top_iff.mpr not_isCoverable_of_subsingleton

/-- No cyclic group is coverable by finitely many proper subgroups. -/
@[to_additive /-- No cyclic additive group is coverable by finitely many proper additive
subgroups. -/]
theorem not_isCoverable_of_isCyclic [IsCyclic G] : ¬ IsCoverable G := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  rintro ⟨n, H, hproper, hcov⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ g)
  exact hproper i (eq_top_iff.mpr fun x _ ↦ let ⟨k, hk⟩ := hg x; hk ▸ Subgroup.zpow_mem (H i) hi k)

/-- Every cyclic group has subgroup covering number `⊤`. -/
@[to_additive /-- Every cyclic additive group has additive subgroup covering number `⊤`. -/]
theorem coveringNumber_eq_top_of_isCyclic [IsCyclic G] : coveringNumber G = ⊤ :=
  coveringNumber_eq_top_iff.mpr not_isCoverable_of_isCyclic

end BasicBounds

/-- Isomorphic groups have the same subgroup covering number. -/
theorem coveringNumber_congr {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    coveringNumber G = coveringNumber G' :=
  le_antisymm (coveringNumber_le_of_surjective e.toMonoidHom e.surjective)
    (coveringNumber_le_of_surjective e.symm.toMonoidHom e.symm.surjective)

end Subgroup

namespace MulEquiv

/-- Isomorphic groups are simultaneously coverable by proper subgroups. -/
theorem isSubgroupCoverable_iff {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Subgroup.IsCoverable G ↔ Subgroup.IsCoverable G' := by
  rw [← Subgroup.coveringNumber_ne_top_iff, ← Subgroup.coveringNumber_ne_top_iff,
    Subgroup.coveringNumber_congr e]

end MulEquiv

namespace AddEquiv

/-- Isomorphic additive groups have the same additive subgroup covering number. -/
theorem addSubgroupCoveringNumber_eq {A A' : Type*} [AddGroup A] [AddGroup A'] (e : A ≃+ A') :
    AddSubgroup.coveringNumber A = AddSubgroup.coveringNumber A' :=
  le_antisymm (AddSubgroup.coveringNumber_le_of_surjective e.toAddMonoidHom e.surjective)
    (AddSubgroup.coveringNumber_le_of_surjective e.symm.toAddMonoidHom e.symm.surjective)

/-- Isomorphic additive groups are simultaneously coverable by proper additive subgroups. -/
theorem isAddSubgroupCoverable_iff {A A' : Type*} [AddGroup A] [AddGroup A'] (e : A ≃+ A') :
    AddSubgroup.IsCoverable A ↔ AddSubgroup.IsCoverable A' := by
  rw [← AddSubgroup.coveringNumber_ne_top_iff, ← AddSubgroup.coveringNumber_ne_top_iff,
    e.addSubgroupCoveringNumber_eq]

end AddEquiv

attribute [to_additive existing AddEquiv.addSubgroupCoveringNumber_eq] Subgroup.coveringNumber_congr
attribute [to_additive existing] MulEquiv.isSubgroupCoverable_iff

/-! ### 3. Scorza's Theorem (1926) — three-subgroup covers and `coveringNumber G = 3` -/

namespace Subgroup

section Scorza
variable {G : Type*} [Group G]

/-- Helper: in any three-subgroup cover `H₀ ∪ H₁ ∪ H₂ = univ` by proper subgroups, there exists an
element of `H₀` lying outside `H₁ ∪ H₂`. -/
@[to_additive]
private theorem exists_mem_diff_union_of_union_three_eq_univ {H₀ H₁ H₂ : Subgroup G}
    (h₁ : H₁ ≠ ⊤) (h₂ : H₂ ≠ ⊤) (hcov : (H₀ : Set G) ∪ (H₁ : Set G) ∪ (H₂ : Set G) = Set.univ) :
    ∃ a ∈ H₀, a ∉ H₁ ∧ a ∉ H₂ := by
  have hne : (H₁ : Set G) ∪ (H₂ : Set G) ≠ Set.univ := union_proper_ne_univ h₁ h₂
  have ⟨a, ha⟩ : ∃ a : G, a ∉ (H₁ : Set G) ∪ (H₂ : Set G) := by
    by_contra! hall
    exact hne (Set.eq_univ_of_forall hall)
  rw [Set.mem_union, not_or] at ha
  have ha_all : a ∈ (H₀ : Set G) ∪ (H₁ : Set G) ∪ (H₂ : Set G) := hcov.symm ▸ Set.mem_univ a
  rcases ha_all with (ha₀ | ha₁) | ha₂
  · exact ⟨a, ha₀, ha.1, ha.2⟩
  · exact (ha.1 ha₁).elim
  · exact (ha.2 ha₂).elim

/-- Pairwise intersection identity in Scorza's theorem: if `H₀, H₁, H₂` are proper subgroups whose
union covers `G`, then `H₀ ⊓ H₁ = H₀ ⊓ H₁ ⊓ H₂` (and symmetrically for all pairs). -/
@[to_additive]
theorem inf_eq_inf_inf_of_union_three_eq_univ {H₀ H₁ H₂ : Subgroup G} (h₀ : H₀ ≠ ⊤) (h₁ : H₁ ≠ ⊤)
    (h₂ : H₂ ≠ ⊤) (hcov : (H₀ : Set G) ∪ (H₁ : Set G) ∪ (H₂ : Set G) = Set.univ) :
    H₀ ⊓ H₁ = H₀ ⊓ H₁ ⊓ H₂ ∧ H₀ ⊓ H₂ = H₀ ⊓ H₁ ⊓ H₂ ∧ H₁ ⊓ H₂ = H₀ ⊓ H₁ ⊓ H₂ := by
  have core : ∀ {A B C : Subgroup G}, A ≠ ⊤ → B ≠ ⊤ → C ≠ ⊤ →
      (A : Set G) ∪ (B : Set G) ∪ (C : Set G) = Set.univ → A ⊓ B ≤ C := by
    intro A B C hA hB hC hABC k ⟨hkA, hkB⟩
    obtain ⟨a, haA, haB, haC⟩ := exists_mem_diff_union_of_union_three_eq_univ hB hC hABC
    have hBCA : (B : Set G) ∪ (A : Set G) ∪ (C : Set G) = Set.univ := by
      rwa [Set.union_comm (B : Set G) (A : Set G)]
    obtain ⟨b, hbB, hbA, _⟩ := exists_mem_diff_union_of_union_three_eq_univ hA hC hBCA
    let c := a * b
    have hcA : c ∉ A := fun hc ↦ hbA (by simpa [c] using A.mul_mem (A.inv_mem haA) hc)
    have hcB : c ∉ B := fun hc ↦ haB (by simpa [c] using B.mul_mem hc (B.inv_mem hbB))
    have hcC : c ∈ C :=
      (show c ∈ (A : Set G) ∪ (B : Set G) ∪ (C : Set G) from
        hABC.symm ▸ Set.mem_univ c).resolve_left fun h ↦ h.elim hcA hcB
    have hck_all : c * k ∈ (A : Set G) ∪ (B : Set G) ∪ (C : Set G) :=
      hABC.symm ▸ Set.mem_univ (c * k)
    rcases hck_all with (hckA | hckB) | hckC
    · exact (hcA (by simpa using A.mul_mem hckA (A.inv_mem hkA))).elim
    · have hbkB : b * k ∈ B := B.mul_mem hbB hkB
      have haB' : a ∈ B := by
        have h1 : (c * k) * (b * k)⁻¹ = a := by simp [c, mul_assoc]
        exact h1 ▸ B.mul_mem hckB (B.inv_mem hbkB)
      exact (haB haB').elim
    · simpa using C.mul_mem (C.inv_mem hcC) hckC
  have h01 : H₀ ⊓ H₁ ≤ H₂ := core h₀ h₁ h₂ hcov
  have hcov021 : (H₀ : Set G) ∪ (H₂ : Set G) ∪ (H₁ : Set G) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hx : x ∈ (H₀ : Set G) ∪ (H₁ : Set G) ∪ (H₂ : Set G) := hcov.symm ▸ Set.mem_univ x
    simp only [Set.mem_union] at hx ⊢
    tauto
  have h02 : H₀ ⊓ H₂ ≤ H₁ := core h₀ h₂ h₁ hcov021
  have hcov120 : (H₁ : Set G) ∪ (H₂ : Set G) ∪ (H₀ : Set G) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hx : x ∈ (H₀ : Set G) ∪ (H₁ : Set G) ∪ (H₂ : Set G) := hcov.symm ▸ Set.mem_univ x
    simp only [Set.mem_union] at hx ⊢
    tauto
  have h12 : H₁ ⊓ H₂ ≤ H₀ := core h₁ h₂ h₀ hcov120
  refine ⟨le_antisymm (le_inf le_rfl h01) inf_le_left,
    le_antisymm (le_inf (le_inf inf_le_left h02) inf_le_right)
      (le_inf (inf_le_left.trans inf_le_left) inf_le_right),
    le_antisymm (le_inf (le_inf h12 inf_le_left) inf_le_right)
      (le_inf (inf_le_left.trans inf_le_right) inf_le_right)⟩

/-- Relative index 2 in Scorza's theorem: for any proper cover `G = H₀ ∪ H₁ ∪ H₂`, the common
intersection `K = H₀ ⊓ H₁ ⊓ H₂` has index `2` inside each `Hᵢ`. -/
@[to_additive]
theorem relIndex_inf_inf_eq_two_of_union_three_eq_univ {H₀ H₁ H₂ : Subgroup G} (h₀ : H₀ ≠ ⊤)
    (h₁ : H₁ ≠ ⊤) (h₂ : H₂ ≠ ⊤) (hcov : (H₀ : Set G) ∪ (H₁ : Set G) ∪ (H₂ : Set G) = Set.univ) :
    (H₀ ⊓ H₁ ⊓ H₂).relIndex H₀ = 2 ∧
      (H₀ ⊓ H₁ ⊓ H₂).relIndex H₁ = 2 ∧
      (H₀ ⊓ H₁ ⊓ H₂).relIndex H₂ = 2 := by
  have single : ∀ {A B C : Subgroup G}, A ≠ ⊤ → B ≠ ⊤ → C ≠ ⊤ →
      (A : Set G) ∪ (B : Set G) ∪ (C : Set G) = Set.univ → (A ⊓ B ⊓ C).relIndex A = 2 := by
    intro A B C hA hB hC hABC
    obtain ⟨hAB, hAC, _⟩ := inf_eq_inf_inf_of_union_three_eq_univ hA hB hC hABC
    obtain ⟨a, haA, haB, haC⟩ := exists_mem_diff_union_of_union_three_eq_univ hB hC hABC
    have hBCA : (B : Set G) ∪ (A : Set G) ∪ (C : Set G) = Set.univ := by
      rwa [Set.union_comm (B : Set G) (A : Set G)]
    obtain ⟨b, hbB, hbA, _⟩ := exists_mem_diff_union_of_union_three_eq_univ hA hC hBCA
    rw [relIndex_eq_two_iff_exists_notMem_and]
    refine ⟨a, haA, fun haK ↦ haC haK.2, fun x hxA ↦ ?_⟩
    by_cases hxK : x ∈ A ⊓ B ⊓ C
    · exact Or.inr hxK
    · left
      have hxB : x ∉ B := fun h ↦ hxK (hAB ▸ ⟨hxA, h⟩)
      have hbxC : ∀ y ∈ A, y ∉ B → b * y ∈ C := by
        intro y hyA hyB
        have hall : b * y ∈ (A : Set G) ∪ (B : Set G) ∪ (C : Set G) :=
          hABC.symm ▸ Set.mem_univ (b * y)
        rcases hall with (hbyA | hbyB) | hbyC
        · exact (hbA (by simpa using A.mul_mem hbyA (A.inv_mem hyA))).elim
        · exact (hyB (by simpa using B.mul_mem (B.inv_mem hbB) hbyB)).elim
        · exact hbyC
      have hbaC : b * a ∈ C := hbxC a haA haB
      have hxinvB : x⁻¹ ∉ B := fun h ↦ hxB (by simpa using B.inv_mem h)
      have hbxinvC : b * x⁻¹ ∈ C := hbxC x⁻¹ (A.inv_mem hxA) hxinvB
      have hxaC : x * a ∈ C := by
        have : (b * x⁻¹)⁻¹ * (b * a) = x * a := by simp [mul_assoc]
        exact this ▸ C.mul_mem (C.inv_mem hbxinvC) hbaC
      rw [← hAC]
      exact ⟨A.mul_mem hxA haA, hxaC⟩
  have h0 := single h₀ h₁ h₂ hcov
  have hcov102 : (H₁ : Set G) ∪ (H₀ : Set G) ∪ (H₂ : Set G) = Set.univ := by
    rwa [Set.union_comm (H₁ : Set G) (H₀ : Set G)]
  have h1 : (H₁ ⊓ H₀ ⊓ H₂).relIndex H₁ = 2 := single h₁ h₀ h₂ hcov102
  rw [inf_comm H₁ H₀] at h1
  have hcov201 : (H₂ : Set G) ∪ (H₀ : Set G) ∪ (H₁ : Set G) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hx : x ∈ (H₀ : Set G) ∪ (H₁ : Set G) ∪ (H₂ : Set G) := hcov.symm ▸ Set.mem_univ x
    simp only [Set.mem_union] at hx ⊢
    tauto
  have h2 : (H₂ ⊓ H₀ ⊓ H₁).relIndex H₂ = 2 := single h₂ h₀ h₁ hcov201
  have heq2 : H₂ ⊓ H₀ ⊓ H₁ = H₀ ⊓ H₁ ⊓ H₂ := by ac_rfl
  rw [heq2] at h2
  exact ⟨h0, h1, h2⟩

/-- Automatic normality of `K = H₀ ⊓ H₁ ⊓ H₂` in `G` for any proper three-subgroup cover (without
assuming `G` is abelian or finite). -/
@[to_additive /-- Automatic normality of `K = H₀ ⊓ H₁ ⊓ H₂` in `G` for any proper three-subgroup
cover of an additive group `G`. -/]
theorem normal_inf_inf_of_union_three_eq_univ {H₀ H₁ H₂ : Subgroup G} (h₀ : H₀ ≠ ⊤)
    (h₁ : H₁ ≠ ⊤) (h₂ : H₂ ≠ ⊤) (hcov : (H₀ : Set G) ∪ (H₁ : Set G) ∪ (H₂ : Set G) = Set.univ) :
    (H₀ ⊓ H₁ ⊓ H₂).Normal := by
  set K := H₀ ⊓ H₁ ⊓ H₂
  obtain ⟨hr0, hr1, hr2⟩ := relIndex_inf_inf_eq_two_of_union_three_eq_univ h₀ h₁ h₂ hcov
  have hn0 : (K.subgroupOf H₀).Normal := normal_of_index_eq_two hr0
  have hn1 : (K.subgroupOf H₁).Normal := normal_of_index_eq_two hr1
  have hn2 : (K.subgroupOf H₂).Normal := normal_of_index_eq_two hr2
  refine ⟨fun k hk g ↦ ?_⟩
  have hg : g ∈ (H₀ : Set G) ∪ (H₁ : Set G) ∪ (H₂ : Set G) := hcov.symm ▸ Set.mem_univ g
  rcases hg with (hg0 | hg1) | hg2
  · exact hn0.conj_mem ⟨k, hk.1.1⟩ hk ⟨g, hg0⟩
  · exact hn1.conj_mem ⟨k, hk.1.2⟩ hk ⟨g, hg1⟩
  · exact hn2.conj_mem ⟨k, hk.2⟩ hk ⟨g, hg2⟩

/-- Every square `g ^ 2` lies in `H₀ ⊓ H₁ ⊓ H₂` for any proper three-subgroup cover of `G`. -/
@[to_additive two_nsmul_mem_inf_inf_of_union_three_eq_univ
  /-- Every double `2 • g` lies in `H₀ ⊓ H₁ ⊓ H₂` for any proper three-subgroup cover of `G`. -/]
theorem sq_mem_inf_inf_of_union_three_eq_univ {H₀ H₁ H₂ : Subgroup G} (h₀ : H₀ ≠ ⊤)
    (h₁ : H₁ ≠ ⊤) (h₂ : H₂ ≠ ⊤) (hcov : (H₀ : Set G) ∪ (H₁ : Set G) ∪ (H₂ : Set G) = Set.univ)
    (g : G) : g ^ 2 ∈ H₀ ⊓ H₁ ⊓ H₂ := by
  obtain ⟨hr0, hr1, hr2⟩ := relIndex_inf_inf_eq_two_of_union_three_eq_univ h₀ h₁ h₂ hcov
  have hg : g ∈ (H₀ : Set G) ∪ (H₁ : Set G) ∪ (H₂ : Set G) := hcov.symm ▸ Set.mem_univ g
  rcases hg with (hg0 | hg1) | hg2
  · exact sq_mem_of_index_two hr0 ⟨g, hg0⟩
  · exact sq_mem_of_index_two hr1 ⟨g, hg1⟩
  · exact sq_mem_of_index_two hr2 ⟨g, hg2⟩

/-- In any proper three-subgroup cover `G = H₀ ∪ H₁ ∪ H₂`, each `Hᵢ` has index `2` in `G` and the
common intersection `H₀ ⊓ H₁ ⊓ H₂` has index `4` in `G`. -/
@[to_additive /-- In any proper three-subgroup cover `G = H₀ ∪ H₁ ∪ H₂` of an additive group `G`,
the intersection `H₀ ⊓ H₁ ⊓ H₂` has index `4` in `G`. -/]
theorem index_inf_inf_eq_four_of_union_three_eq_univ {H₀ H₁ H₂ : Subgroup G} (h₀ : H₀ ≠ ⊤)
    (h₁ : H₁ ≠ ⊤) (h₂ : H₂ ≠ ⊤) (hcov : (H₀ : Set G) ∪ (H₁ : Set G) ∪ (H₂ : Set G) = Set.univ) :
    (H₀ ⊓ H₁ ⊓ H₂).index = 4 := by
  set K := H₀ ⊓ H₁ ⊓ H₂
  obtain ⟨hr0, hr1, hr2⟩ := relIndex_inf_inf_eq_two_of_union_three_eq_univ h₀ h₁ h₂ hcov
  obtain ⟨a, ha0, ha1, ha2⟩ := exists_mem_diff_union_of_union_three_eq_univ h₁ h₂ hcov
  have hcov102 : (H₁ : Set G) ∪ (H₀ : Set G) ∪ (H₂ : Set G) = Set.univ := by
    rwa [Set.union_comm (H₁ : Set G) (H₀ : Set G)]
  obtain ⟨b, hb1, hb0, hb2⟩ := exists_mem_diff_union_of_union_three_eq_univ h₀ h₂ hcov102
  have haK : a ∉ K := fun h ↦ ha2 h.2
  have hbK : b ∉ K := fun h ↦ hb2 h.2
  have hab0 : a * b ∉ H₀ := fun h ↦ hb0 (by simpa using H₀.mul_mem (H₀.inv_mem ha0) h)
  have hab1 : a * b ∉ H₁ := fun h ↦ ha1 (by simpa using H₁.mul_mem h (H₁.inv_mem hb1))
  have hab2 : a * b ∈ H₂ :=
    (show a * b ∈ (H₀ : Set G) ∪ (H₁ : Set G) ∪ (H₂ : Set G) from
      hcov.symm ▸ Set.mem_univ (a * b)).resolve_left fun h ↦ h.elim hab0 hab1
  have habK : a * b ∉ K := fun h ↦ hab0 h.1.1
  have hidx0 : H₀.index = 2 := by
    rw [index_eq_two_iff_exists_notMem_and]
    refine ⟨b, hb0, fun x ↦ ?_⟩
    have hx_all : x ∈ (H₀ : Set G) ∪ (H₁ : Set G) ∪ (H₂ : Set G) := hcov.symm ▸ Set.mem_univ x
    rcases hx_all with (hx0 | hx1) | hx2
    · exact Or.inr hx0
    · by_cases hxK : x ∈ K
      · exact Or.inr hxK.1.1
      · left
        have hiff := mul_mem_iff_of_index_two hr1 (a := ⟨x, hx1⟩) (b := ⟨b, hb1⟩)
        have hxbK : x * b ∈ K := hiff.mpr (iff_of_false hxK hbK)
        exact hxbK.1.1
    · by_cases hxK : x ∈ K
      · exact Or.inr hxK.1.1
      · left
        have hb2_mem : b ^ 2 ∈ K := sq_mem_inf_inf_of_union_three_eq_univ h₀ h₁ h₂ hcov b
        have hiff := mul_mem_iff_of_index_two hr2 (a := ⟨x, hx2⟩)
          (b := ⟨(a * b)⁻¹, H₂.inv_mem hab2⟩)
        have hxabK : x * (a * b)⁻¹ ∈ K :=
          hiff.mpr (iff_of_false hxK (fun h ↦ habK (by simpa using K.inv_mem h)))
        have hxb_eq : x * b = (x * (a * b)⁻¹) * a * b ^ 2 := by
          simp [sq, mul_assoc]
        rw [hxb_eq]
        exact H₀.mul_mem (H₀.mul_mem hxabK.1.1 ha0) hb2_mem.1.1
  rw [← relIndex_mul_index (inf_le_left.trans inf_le_left : K ≤ H₀), hr0, hidx0]

end Scorza

end Subgroup

namespace AddSubgroup

/-- Structural Scorza isomorphism (additive version on arbitrary `AddGroup`): for any proper cover
`A = H₀ ∪ H₁ ∪ H₂` with `K = H₀ ⊓ H₁ ⊓ H₂`, there exist `a ∈ H₀`, `b ∈ H₁` with `a + b ∈ H₂`,
normality `K.Normal`, and an explicit additive equivalence `e : A ⧸ K ≃+ ZMod 2 × ZMod 2` mapping
`mk K a ↦ (1, 0)`, `mk K b ↦ (0, 1)`, `mk K (a + b) ↦ (1, 1)` and identifying `H₀, H₁, H₂` with the
preimages of the three order-`2` lines of `ZMod 2 × ZMod 2`. -/
theorem exists_addEquiv_quotient_inf_inf_of_union_three_eq_univ
    {A : Type*} [AddGroup A] {H₀ H₁ H₂ : AddSubgroup A} (h₀ : H₀ ≠ ⊤) (h₁ : H₁ ≠ ⊤) (h₂ : H₂ ≠ ⊤)
    (hcov : (H₀ : Set A) ∪ (H₁ : Set A) ∪ (H₂ : Set A) = Set.univ) :
    let K := H₀ ⊓ H₁ ⊓ H₂
    ∃ (_ : K.Normal) (a b : A),
      a ∈ H₀ ∧ a ∉ K ∧ b ∈ H₁ ∧ b ∉ K ∧ a + b ∈ H₂ ∧ a + b ∉ K ∧
      ∃ e : (A ⧸ K) ≃+ ZMod 2 × ZMod 2,
        e (QuotientAddGroup.mk' K a) = (1, 0) ∧
        e (QuotientAddGroup.mk' K b) = (0, 1) ∧
        e (QuotientAddGroup.mk' K (a + b)) = (1, 1) ∧
        H₀ = (zmultiples ((1 : ZMod 2), (0 : ZMod 2))).comap
          (e.toAddMonoidHom.comp (QuotientAddGroup.mk' K)) ∧
        H₁ = (zmultiples ((0 : ZMod 2), (1 : ZMod 2))).comap
          (e.toAddMonoidHom.comp (QuotientAddGroup.mk' K)) ∧
        H₂ = (zmultiples ((1 : ZMod 2), (1 : ZMod 2))).comap
          (e.toAddMonoidHom.comp (QuotientAddGroup.mk' K)) := by
  intro K
  have hK : K.Normal := normal_inf_inf_of_union_three_eq_univ h₀ h₁ h₂ hcov
  obtain ⟨hr0, hr1, hr2⟩ := relIndex_inf_inf_eq_two_of_union_three_eq_univ h₀ h₁ h₂ hcov
  obtain ⟨a, ha0, ha1, ha2⟩ := exists_mem_diff_union_of_union_three_eq_univ h₁ h₂ hcov
  have hcov102 : (H₁ : Set A) ∪ (H₀ : Set A) ∪ (H₂ : Set A) = Set.univ := by
    rwa [Set.union_comm (H₁ : Set A) (H₀ : Set A)]
  obtain ⟨b, hb1, hb0, hb2⟩ := exists_mem_diff_union_of_union_three_eq_univ h₀ h₂ hcov102
  have haK : a ∉ K := fun h ↦ ha2 h.2
  have hbK : b ∉ K := fun h ↦ hb2 h.2
  have hab0 : a + b ∉ H₀ := fun h ↦ hb0 (by simpa using H₀.add_mem (H₀.neg_mem ha0) h)
  have hab1 : a + b ∉ H₁ := fun h ↦ ha1 (by simpa using H₁.add_mem h (H₁.neg_mem hb1))
  have hab2 : a + b ∈ H₂ :=
    (show a + b ∈ (H₀ : Set A) ∪ (H₁ : Set A) ∪ (H₂ : Set A) from
      hcov.symm ▸ Set.mem_univ (a + b)).resolve_left fun h ↦ h.elim hab0 hab1
  have habK : a + b ∉ K := fun h ↦ hab0 h.1.1
  have coset_decomp : ∀ {H : AddSubgroup A} (hr : K.relIndex H = 2) {u : A} (huH : u ∈ H)
      (huK : u ∉ K) {x : A} (hxH : x ∈ H), x ∈ K ∨ -u + x ∈ K :=
    fun {H} hr {u} huH huK {x} hxH ↦ by
      by_cases hxK : x ∈ K
      · exact Or.inl hxK
      · have hiff := add_mem_iff_of_index_two hr (a := ⟨-u, H.neg_mem huH⟩) (b := ⟨x, hxH⟩)
        exact Or.inr (hiff.mpr (iff_of_false (fun h ↦ huK (by simpa using K.neg_mem h)) hxK))
  let π : A →+ A ⧸ K := QuotientAddGroup.mk' K
  have h2q : ∀ q : A ⧸ K, q + q = 0 := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective K q
    change π g + π g = 0
    rw [← map_add, (two_nsmul g).symm, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact two_nsmul_mem_inf_inf_of_union_three_eq_univ h₀ h₁ h₂ hcov g
  have hnegq : ∀ q : A ⧸ K, -q = q := fun q ↦ neg_eq_iff_add_eq_zero.mpr (h2q q)
  have hcommq : ∀ q₁ q₂ : A ⧸ K, q₁ + q₂ = q₂ + q₁ := fun q₁ q₂ ↦ by
    rw [← hnegq (q₁ + q₂), neg_add_rev, hnegq, hnegq]
  have hq_cases : ∀ x : A,
      (x ∈ H₀ ↔ π x = 0 ∨ π x = π a) ∧
      (x ∈ H₁ ↔ π x = 0 ∨ π x = π b) ∧
      (x ∈ H₂ ↔ π x = 0 ∨ π x = π (a + b)) := by
    have single_iff : ∀ {H : AddSubgroup A} (hr : K.relIndex H = 2) {u : A} (huH : u ∈ H)
        (huK : u ∉ K) (hKH : K ≤ H) (x : A), x ∈ H ↔ π x = 0 ∨ π x = π u :=
      fun {H} hr {u} huH huK hKH x ↦ ⟨fun hxH ↦ (coset_decomp hr huH huK hxH).imp
        ((QuotientAddGroup.eq_zero_iff x).mpr) fun huxK ↦ by
          have h1 : π (-u + x) = 0 := (QuotientAddGroup.eq_zero_iff (-u + x)).mpr huxK
          rw [map_add, map_neg, neg_add_eq_zero] at h1; exact h1.symm,
        fun h ↦ h.elim (fun hx0 ↦ hKH ((QuotientAddGroup.eq_zero_iff x).mp hx0)) fun hxu ↦ by
          have hdiff : -u + x ∈ K := (QuotientAddGroup.eq_zero_iff (-u + x)).mp
            (by change π (-u + x) = 0; rw [map_add, map_neg, hxu, neg_add_cancel])
          simpa using H.add_mem huH (hKH hdiff)⟩
    exact fun x ↦ ⟨single_iff hr0 ha0 haK (inf_le_left.trans inf_le_left) x,
      single_iff hr1 hb1 hbK (inf_le_left.trans inf_le_right) x,
      single_iff hr2 hab2 habK inf_le_right x⟩
  have hπa_ne0 : π a ≠ 0 := fun h ↦ haK ((QuotientAddGroup.eq_zero_iff a).mp h)
  have hπb_ne0 : π b ≠ 0 := fun h ↦ hbK ((QuotientAddGroup.eq_zero_iff b).mp h)
  have hπab_ne0 : π (a + b) ≠ 0 := fun h ↦ habK ((QuotientAddGroup.eq_zero_iff (a + b)).mp h)
  have hπa_neb : π a ≠ π b := fun h ↦ ha1 ((hq_cases a).2.1.mpr (Or.inr h))
  have hπa_neab : π a ≠ π (a + b) := fun h ↦ ha2 ((hq_cases a).2.2.mpr (Or.inr h))
  have hπb_neab : π b ≠ π (a + b) := fun h ↦ hb2 ((hq_cases b).2.2.mpr (Or.inr h))
  have hq_exhaust : ∀ q : A ⧸ K, q = 0 ∨ q = π a ∨ q = π b ∨ q = π (a + b) := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K q
    rcases (show x ∈ (H₀ : Set A) ∪ (H₁ : Set A) ∪ (H₂ : Set A) from
      hcov.symm ▸ Set.mem_univ x) with (hx0 | hx1) | hx2
    · exact ((hq_cases x).1.mp hx0).imp id Or.inl
    · exact ((hq_cases x).2.1.mp hx1).imp id (Or.inr ∘ Or.inl)
    · exact ((hq_cases x).2.2.mp hx2).imp id (Or.inr ∘ Or.inr)
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hval_nsmul : ∀ (q : A ⧸ K) (x y : ZMod 2), (x + y).val • q = x.val • q + y.val • q := by
    intro q x y
    rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl
    · simp [hval0]
    · simp [hval0, hval1]
    · simp [hval0, hval1]
    · rw [show ((1 : ZMod 2) + 1).val = 0 from rfl, hval1]; simpa using (h2q q).symm
  let invHom : ZMod 2 × ZMod 2 →+ A ⧸ K :=
    { toFun := fun p ↦ p.1.val • π a + p.2.val • π b
      map_zero' := by change (0 : ℕ) • π a + (0 : ℕ) • π b = 0; simp
      map_add' := fun p₁ p₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, hval_nsmul]
        rw [add_assoc, ← add_assoc (p₂.1.val • π a), hcommq (p₂.1.val • π a) (p₁.2.val • π b),
          add_assoc, add_assoc] }
  have hinv_00 : invHom (0, 0) = 0 := map_zero invHom
  have hinv_10 : invHom (1, 0) = π a := by
    change (1 : ZMod 2).val • π a + (0 : ZMod 2).val • π b = π a; simp [hval0, hval1]
  have hinv_01 : invHom (0, 1) = π b := by
    change (0 : ZMod 2).val • π a + (1 : ZMod 2).val • π b = π b; simp [hval0, hval1]
  have hinv_11 : invHom (1, 1) = π (a + b) := by
    change (1 : ZMod 2).val • π a + (1 : ZMod 2).val • π b = π (a + b); simp [hval1, map_add]
  have hbij : Function.Bijective invHom := by
    refine ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hp ↦ ?_, fun q ↦ ?_⟩
    · rcases hz2 x₁ with rfl | rfl <;> rcases hz2 y₁ with rfl | rfl <;>
        rcases hz2 x₂ with rfl | rfl <;> rcases hz2 y₂ with rfl | rfl
      all_goals try rfl
      all_goals
        exfalso
        change invHom _ = invHom _ at hp
        simp only [hinv_00, hinv_10, hinv_01, hinv_11] at hp
        first
        | exact hπa_ne0 hp | exact hπa_ne0 hp.symm | exact hπb_ne0 hp | exact hπb_ne0 hp.symm
        | exact hπab_ne0 hp | exact hπab_ne0 hp.symm | exact hπa_neb hp | exact hπa_neb hp.symm
        | exact hπa_neab hp | exact hπa_neab hp.symm | exact hπb_neab hp | exact hπb_neab hp.symm
    · rcases hq_exhaust q with rfl | rfl | rfl | rfl
      · exact ⟨(0, 0), hinv_00⟩
      · exact ⟨(1, 0), hinv_10⟩
      · exact ⟨(0, 1), hinv_01⟩
      · exact ⟨(1, 1), hinv_11⟩
  let e := (AddEquiv.ofBijective invHom hbij).symm
  have he_a : e (π a) = (1, 0) :=
    (AddEquiv.ofBijective invHom hbij).injective (by simpa [e] using hinv_10.symm)
  have he_b : e (π b) = (0, 1) :=
    (AddEquiv.ofBijective invHom hbij).injective (by simpa [e] using hinv_01.symm)
  have he_ab : e (π (a + b)) = (1, 1) :=
    (AddEquiv.ofBijective invHom hbij).injective (by simpa [e] using hinv_11.symm)
  have zmult_pair : ∀ (v w : ZMod 2 × ZMod 2), w ∈ zmultiples v ↔ w = 0 ∨ w = v := by
    intro v w; rw [mem_zmultiples_iff]
    refine ⟨?_, fun h ↦ h.elim (fun hw ↦ ⟨0, by simp [hw]⟩) (fun hw ↦ ⟨1, by simp [hw]⟩)⟩
    rintro ⟨k, rfl⟩
    have h2v : (2 : ℤ) • v = 0 := by ext <;> exact CharTwo.two_nsmul _
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [← two_mul, mul_comm, mul_zsmul, h2v, zsmul_zero]
    · right; rw [add_zsmul, one_zsmul, mul_comm, mul_zsmul, h2v, zsmul_zero, zero_add]
  refine ⟨hK, a, b, ha0, haK, hb1, hbK, hab2, habK, e, he_a, he_b, he_ab, ?_, ?_, ?_⟩
  · ext x; rw [mem_comap, AddMonoidHom.coe_comp, Function.comp_apply,
      AddEquiv.coe_toAddMonoidHom, (hq_cases x).1, zmult_pair (1, 0), ← he_a,
      map_eq_zero_iff e e.injective, e.injective.eq_iff]
  · ext x; rw [mem_comap, AddMonoidHom.coe_comp, Function.comp_apply,
      AddEquiv.coe_toAddMonoidHom, (hq_cases x).2.1, zmult_pair (0, 1), ← he_b,
      map_eq_zero_iff e e.injective, e.injective.eq_iff]
  · ext x; rw [mem_comap, AddMonoidHom.coe_comp, Function.comp_apply,
      AddEquiv.coe_toAddMonoidHom, (hq_cases x).2.2, zmult_pair (1, 1), ← he_ab,
      map_eq_zero_iff e e.injective, e.injective.eq_iff]

private theorem kleinFourCoverSubgroup_proper (i : Fin 3) :
    kleinFourCoverSubgroup i ≠ ⊤ := by
  intro htop
  have hi := index_kleinFourCoverSubgroup i
  rw [htop, index_top] at hi
  exact absurd hi (by decide)

private theorem kleinFourCoverSubgroup_iUnion :
    (⋃ i : Fin 3, (kleinFourCoverSubgroup i : Set (ZMod 2 × ZMod 2))) = Set.univ := by
  simpa using (isIrredundantLeftCosetCover_iff.mp isIrredundantLeftCosetCover_kleinFour).1

/-- **Scorza's Theorem** (additive version, arbitrary `AddGroup A`): `A` has additive subgroup
covering number `3` if and only if `A` admits a normal additive subgroup `N` whose quotient `A ⧸ N`
is isomorphic to `ZMod 2 × ZMod 2`. -/
theorem coveringNumber_eq_three_iff {A : Type*} [AddGroup A] :
    coveringNumber A = 3 ↔
      ∃ (N : AddSubgroup A) (_ : N.Normal), Nonempty (A ⧸ N ≃+ ZMod 2 × ZMod 2) := by
  constructor
  · intro h3
    obtain ⟨H, hproper, hcov⟩ := exists_cover_of_coveringNumber_eq_nat (n := 3) h3
    have hcov3 : (H 0 : Set A) ∪ (H 1 : Set A) ∪ (H 2 : Set A) = Set.univ := by
      ext g; simp only [Set.mem_union, SetLike.mem_coe, Set.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ g)
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    obtain ⟨hK, _, _, _, _, _, _, _, _, e, -⟩ :=
      exists_addEquiv_quotient_inf_inf_of_union_three_eq_univ (hproper 0) (hproper 1) (hproper 2)
        hcov3
    exact ⟨H 0 ⊓ H 1 ⊓ H 2, hK, ⟨e⟩⟩
  · rintro ⟨N, hN, ⟨e⟩⟩
    refine le_antisymm ?_ (three_le_coveringNumber A)
    calc coveringNumber A ≤ coveringNumber (A ⧸ N) := coveringNumber_le_quotient N
      _ = coveringNumber (ZMod 2 × ZMod 2) := e.addSubgroupCoveringNumber_eq
      _ ≤ (3 : ℕ) := coveringNumber_le_of_cover kleinFourCoverSubgroup
          kleinFourCoverSubgroup_proper kleinFourCoverSubgroup_iUnion

/-- **Scorza's Theorem** for abelian groups (`[AddCommGroup A]`): `AddSubgroup.coveringNumber A = 3`
if and only if `A` admits an additive subgroup `N` with `A ⧸ N ≃+ ZMod 2 × ZMod 2`. -/
theorem coveringNumber_eq_three_iff_comm {A : Type*} [AddCommGroup A] :
    coveringNumber A = 3 ↔ ∃ N : AddSubgroup A, Nonempty (A ⧸ N ≃+ ZMod 2 × ZMod 2) := by
  rw [coveringNumber_eq_three_iff]
  exact ⟨fun ⟨N, _, h⟩ ↦ ⟨N, h⟩, fun ⟨N, h⟩ ↦ ⟨N, inferInstance, h⟩⟩

end AddSubgroup

namespace Subgroup

/-- Multiplicative structural Scorza isomorphism on arbitrary `Group G`: for any proper cover
`G = H₀ ∪ H₁ ∪ H₂` with `K = H₀ ⊓ H₁ ⊓ H₂`, `K` is normal in `G` and `G ⧸ K` is isomorphic to
`Multiplicative (ZMod 2 × ZMod 2)`. -/
theorem exists_mulEquiv_quotient_inf_inf_of_union_three_eq_univ {G : Type*} [Group G]
    {H₀ H₁ H₂ : Subgroup G} (h₀ : H₀ ≠ ⊤) (h₁ : H₁ ≠ ⊤) (h₂ : H₂ ≠ ⊤)
    (hcov : (H₀ : Set G) ∪ (H₁ : Set G) ∪ (H₂ : Set G) = Set.univ) :
    let K := H₀ ⊓ H₁ ⊓ H₂
    ∃ (_ : K.Normal), Nonempty ((G ⧸ K) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  intro K
  have hA₀ : Subgroup.toAddSubgroup H₀ ≠ ⊤ := fun h ↦ h₀ (Subgroup.toAddSubgroup.injective h)
  have hA₁ : Subgroup.toAddSubgroup H₁ ≠ ⊤ := fun h ↦ h₁ (Subgroup.toAddSubgroup.injective h)
  have hA₂ : Subgroup.toAddSubgroup H₂ ≠ ⊤ := fun h ↦ h₂ (Subgroup.toAddSubgroup.injective h)
  obtain ⟨hAK, _, _, _, _, _, _, _, _, e, -⟩ :=
    AddSubgroup.exists_addEquiv_quotient_inf_inf_of_union_three_eq_univ hA₀ hA₁ hA₂ hcov
  have hK : K.Normal := normal_inf_inf_of_union_three_eq_univ h₀ h₁ h₂ hcov
  let AK := Subgroup.toAddSubgroup H₀ ⊓ Subgroup.toAddSubgroup H₁ ⊓ Subgroup.toAddSubgroup H₂
  let ψ : Additive G →+ ZMod 2 × ZMod 2 := e.toAddMonoidHom.comp (QuotientAddGroup.mk' AK)
  let φ : G →* Multiplicative (ZMod 2 × ZMod 2) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (ψ (Additive.ofMul g))
      map_one' := by change Multiplicative.ofAdd (ψ 0) = 1; rw [map_zero]; rfl
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd (ψ (Additive.ofMul x + Additive.ofMul y)) = _
        rw [map_add]; rfl }
  have hker : φ.ker = K := by
    ext g; rw [MonoidHom.mem_ker]
    change Multiplicative.ofAdd (e (QuotientAddGroup.mk' AK (Additive.ofMul g))) = 1 ↔ g ∈ K
    rw [ofAdd_eq_one, map_eq_zero_iff e e.injective, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]; rfl
  have hsurj : Function.Surjective φ := fun y ↦ by
    obtain ⟨q, hq⟩ := e.surjective (Multiplicative.toAdd y)
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective AK q
    exact ⟨Additive.toMul g, Multiplicative.toAdd.injective hq⟩
  exact ⟨hK, ⟨(QuotientGroup.quotientMulEquivOfEq hker).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)⟩⟩

/-- **Scorza's Theorem** (multiplicative version, arbitrary `Group G`): `G` has subgroup covering
number `3` if and only if `G` admits a normal subgroup `N` whose quotient `G ⧸ N` is isomorphic to
the Klein four-group `Multiplicative (ZMod 2 × ZMod 2)`. -/
theorem coveringNumber_eq_three_iff {G : Type*} [Group G] :
    coveringNumber G = 3 ↔
      ∃ (N : Subgroup G) (_ : N.Normal), Nonempty (G ⧸ N ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  constructor
  · intro h3
    obtain ⟨H, hproper, hcov⟩ := exists_cover_of_coveringNumber_eq_nat (n := 3) h3
    have hcov3 : (H 0 : Set G) ∪ (H 1 : Set G) ∪ (H 2 : Set G) = Set.univ := by
      ext g; simp only [Set.mem_union, SetLike.mem_coe, Set.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ g)
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    obtain ⟨hK, ⟨e⟩⟩ := exists_mulEquiv_quotient_inf_inf_of_union_three_eq_univ
      (hproper 0) (hproper 1) (hproper 2) hcov3
    exact ⟨H 0 ⊓ H 1 ⊓ H 2, hK, ⟨e⟩⟩
  · rintro ⟨N, hN, ⟨e⟩⟩
    refine le_antisymm ?_ (three_le_coveringNumber G)
    calc coveringNumber G ≤ coveringNumber (G ⧸ N) := coveringNumber_le_quotient N
      _ = coveringNumber (Multiplicative (ZMod 2 × ZMod 2)) := coveringNumber_congr e
      _ ≤ (3 : ℕ) := coveringNumber_le_of_cover
          (fun i ↦ AddSubgroup.toSubgroup (AddSubgroup.kleinFourCoverSubgroup i))
          (fun i htop ↦ AddSubgroup.kleinFourCoverSubgroup_proper i
            (AddSubgroup.toSubgroup.injective htop))
          AddSubgroup.kleinFourCoverSubgroup_iUnion

end Subgroup

/-! ### 4. Domain-authentic `[Nontrivial]` witnesses -/

namespace AddSubgroup

section Witnesses

/-- The Klein four-group `ZMod 2 × ZMod 2` has additive subgroup covering number `3`. -/
theorem coveringNumber_zmod_two_prod_zmod_two : coveringNumber (ZMod 2 × ZMod 2) = 3 :=
  coveringNumber_eq_three_iff_comm.mpr ⟨⊥, ⟨QuotientAddGroup.quotientBot⟩⟩

/-- The infinite cyclic group `ℤ` is not coverable by proper subgroups (`coveringNumber ℤ = ⊤`). -/
@[simp]
theorem coveringNumber_int : coveringNumber ℤ = ⊤ :=
  coveringNumber_eq_top_of_isAddCyclic

/-- The cyclic group `ZMod 4` of order `4` is not coverable by proper subgroups
(`coveringNumber (ZMod 4) = ⊤`), separating `ZMod 4` from `ZMod 2 × ZMod 2`. -/
@[simp]
theorem coveringNumber_zmod_four : coveringNumber (ZMod 4) = ⊤ :=
  coveringNumber_eq_top_of_isAddCyclic

end Witnesses

end AddSubgroup
