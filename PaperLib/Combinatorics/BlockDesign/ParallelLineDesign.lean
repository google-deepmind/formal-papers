module

public import PaperLib.Combinatorics.BlockDesign.AffineLines

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# `AG(2, q)` Parallel Line-Pair Unions, `(q^2, 2q, 2q - 1)`-BIBDs, and Intersection Dichotomy

Combinatorial designs of parallel line-pair unions in finite affine planes $\mathrm{AG}(2, q)$:
unordered pairs of distinct parallel affine lines (`Finset.unorderedParallelLinePairs`), their
point-set unions (`Finset.parallelLinePairUnions`), and the indexed block family
`BlockIncidence.parallelLinePairs`. We prove that for every finite field $F$ of order $q \ge 2$
and $2$-dimensional $F$-vector space $V$, `BlockIncidence.parallelLinePairs F V` is a strictly
additive $(q^2, 2q, 2q - 1)$-BIBD whose distinct index pairs intersect in $0$, $4$, or $q$
points. For $q > 2$, distinct pairs yield distinct unions, so `Finset.parallelLinePairUnions F V`
is a simple strictly additive $(q^2, 2q, 2q - 1)$-BIBD; for $q = 2$, every pair has union $V$,
so `Finset.parallelLinePairUnions F V = {Finset.univ}` collapses to a $(4, 4, 1)$-BIBD rather
than a $(4, 4, 3)$-BIBD.

## Main declarations

- `Finset.unorderedParallelLinePairs`, `Finset.parallelLinePairUnions`,
  `Finset.mem_parallelLinePairUnions_iff_exists_parallel_lines`: unordered pairs of distinct
  parallel lines in $\mathrm{AG}(n, q)$ and their point-set unions.
- `BlockIncidence.parallelLinePairs`, `BlockIncidence.image_parallelLinePairs_eq`,
  `BlockIncidence.isZeroSumBlocks_parallelLinePairs`,
  `BlockIncidence.isStrictlyAdditiveDesign_parallelLinePairs`,
  `BlockIncidence.isBIBD_parallelLinePairs`: indexed family of parallel line pairs in
  $\mathrm{AG}(2, q)$ as a strictly additive $(q^2, 2q, 2q - 1)$-BIBD for all $q \ge 2$.
- `BlockIncidence.card_inter_parallelLinePairs_eq`, `BlockIncidence.isSimple_parallelLinePairs`:
  block intersection dichotomy in $\{0, 4, q\}$ and simplicity for $q > 2$.
- `Finset.isZeroSumBlocks_parallelLinePairUnions`,
  `Finset.isStrictlyAdditiveDesign_parallelLinePairUnions`,
  `Finset.isBIBD_parallelLinePairUnions`, `Finset.card_inter_parallelLinePairUnions_eq`:
  set-based strictly additive $(q^2, 2q, 2q - 1)$-BIBD when $q > 2$.
- `Finset.parallelLinePairUnions_eq_singleton_univ`,
  `Finset.parallelLinePairUnions_props_of_card_eq_two`,
  `BlockIncidence.not_isSimple_parallelLinePairs_of_card_eq_two`: collapse of
  `Finset.parallelLinePairUnions` to `{Finset.univ}` (`card = 1`, `(4, 4, 1)`-BIBD, not
  `(4, 4, 3)`) and non-simplicity of `BlockIncidence.parallelLinePairs` at $q = 2$.

## References

* Anamari Nakic, *The first example of a simple $2-(81,6,2)$ design*, arXiv:2307.08784 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Affine LinearAlgebra.Projectivization Pointwise

namespace Finset

section ParallelPairDefs

variable (F V : Type*) [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
  [DecidableEq V]

/-- Finite set of all unordered pairs `{L₁, L₂}` of distinct parallel affine lines in
`Finset.affineLines F V`. -/
def unorderedParallelLinePairs : Finset (Finset (Finset V)) :=
  (((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V) ×ˢ
    ((Finset.univ : Finset V).erase 0)).image
      fun t ↦ ({affineLineFinset F t.1 t.2.2, affineLineFinset F t.2.1 t.2.2} :
        Finset (Finset V))).filter (fun S ↦ S.card = 2)

/-- Definitional unfolding of `Finset.unorderedParallelLinePairs`. -/
lemma unorderedParallelLinePairs_def :
    unorderedParallelLinePairs F V =
      (((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V) ×ˢ
        ((Finset.univ : Finset V).erase 0)).image
          fun t ↦ ({affineLineFinset F t.1 t.2.2, affineLineFinset F t.2.1 t.2.2} :
            Finset (Finset V))).filter (fun S ↦ S.card = 2) :=
  rfl

/-- Set of all unions `L₁ ∪ L₂` of distinct parallel affine lines in `AG(n, q)`. -/
def parallelLinePairUnions : Finset (Finset V) :=
  (unorderedParallelLinePairs F V).image (fun S ↦ S.biUnion id)

/-- Definitional unfolding of `Finset.parallelLinePairUnions`. -/
lemma parallelLinePairUnions_def :
    parallelLinePairUnions F V =
      (unorderedParallelLinePairs F V).image (fun S ↦ S.biUnion id) :=
  rfl

end ParallelPairDefs

section ParallelPairAPI

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
  [DecidableEq V]

/-- Characterization of membership in `Finset.unorderedParallelLinePairs F V`. -/
@[simp, grind =]
lemma mem_unorderedParallelLinePairs_iff {S : Finset (Finset V)} :
    S ∈ unorderedParallelLinePairs F V ↔
      S.card = 2 ∧ ∃ a₁ a₂ v : V, v ≠ 0 ∧
        S = {affineLineFinset F a₁ v, affineLineFinset F a₂ v} := by
  rw [unorderedParallelLinePairs_def, mem_filter, mem_image, and_comm]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨⟨a₁, a₂, v⟩, hp, rfl⟩
    rw [mem_product, mem_product, mem_erase] at hp
    exact ⟨a₁, a₂, v, hp.2.2.1, rfl⟩
  · rintro ⟨a₁, a₂, v, hv, rfl⟩
    exact ⟨(a₁, a₂, v), mem_product.mpr ⟨mem_univ _,
      mem_product.mpr ⟨mem_univ _, mem_erase.mpr ⟨hv, mem_univ _⟩⟩⟩, rfl⟩

/-- Every element `S ∈ unorderedParallelLinePairs F V` consists of two distinct disjoint parallel
lines in `affineLines F V` sharing a nonzero direction vector. -/
lemma exists_parallel_of_mem_unorderedParallelLinePairs {S : Finset (Finset V)}
    (hS : S ∈ unorderedParallelLinePairs F V) :
    ∃ a₁ a₂ v : V, v ≠ 0 ∧ affineLineFinset F a₁ v ≠ affineLineFinset F a₂ v ∧
      Disjoint (affineLineFinset F a₁ v) (affineLineFinset F a₂ v) ∧
      S = {affineLineFinset F a₁ v, affineLineFinset F a₂ v} := by
  rcases mem_unorderedParallelLinePairs_iff.mp hS with ⟨hcard, a₁, a₂, v, hv, rfl⟩
  have hne : affineLineFinset F a₁ v ≠ affineLineFinset F a₂ v := fun heq ↦ by
    rw [heq, pair_eq_singleton, card_singleton] at hcard; omega
  exact ⟨a₁, a₂, v, hv, hne, (eq_or_disjoint_affineLineFinset F).resolve_left hne, rfl⟩

/-- Characterization of membership in `Finset.parallelLinePairUnions F V`. -/
@[simp, grind =]
lemma mem_parallelLinePairUnions_iff {β : Finset V} :
    β ∈ parallelLinePairUnions F V ↔
      ∃ S ∈ unorderedParallelLinePairs F V, S.biUnion id = β := by
  rw [parallelLinePairUnions_def, mem_image]

/-- Bridge expressing `Finset.parallelLinePairUnions F V` in terms of distinct parallel affine
lines `A₁, A₂ : AffineSubspace F V`. -/
theorem mem_parallelLinePairUnions_iff_exists_parallel_lines {β : Finset V} :
    β ∈ parallelLinePairUnions F V ↔
      ∃ (L₁ L₂ : Finset V) (A₁ A₂ : AffineSubspace F V),
        A₁.IsAffineLine ∧ A₂.IsAffineLine ∧ A₁ ∥ A₂ ∧ A₁ ≠ A₂ ∧
          (L₁ : Set V) = A₁ ∧ (L₂ : Set V) = A₂ ∧ β = L₁ ∪ L₂ := by
  rw [mem_parallelLinePairUnions_iff]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rcases exists_parallel_of_mem_unorderedParallelLinePairs hS with
      ⟨a₁, a₂, v, hv, hne, _, rfl⟩
    refine ⟨affineLineFinset F a₁ v, affineLineFinset F a₂ v,
      AffineSubspace.mk' a₁ (F ∙ v), AffineSubspace.mk' a₂ (F ∙ v),
      AffineSubspace.isAffineLine_mk'_span_singleton a₁ hv,
      AffineSubspace.isAffineLine_mk'_span_singleton a₂ hv, ?_, ?_,
      coe_affineLineFinset F a₁ v, coe_affineLineFinset F a₂ v, ?_⟩
    · rw [(AffineSubspace.isAffineLine_mk'_span_singleton a₁ hv).parallel_iff_direction_eq
        (AffineSubspace.isAffineLine_mk'_span_singleton a₂ hv),
        AffineSubspace.direction_mk', AffineSubspace.direction_mk']
    · intro heq
      apply hne
      apply coe_injective
      rw [coe_affineLineFinset, coe_affineLineFinset, heq]
    · simp [biUnion_insert]
  · rintro ⟨L₁, L₂, A₁, A₂, hA₁, hA₂, hpar, hne, hL₁, hL₂, rfl⟩
    obtain ⟨a₁, v₁, hv₁, rfl⟩ := hA₁.exists_mk'_span_singleton
    obtain ⟨a₂, v₂, hv₂, rfl⟩ := hA₂.exists_mk'_span_singleton
    have hdir : F ∙ v₁ = F ∙ v₂ := by
      have hp := (hA₁.parallel_iff_direction_eq hA₂).mp hpar
      simpa [AffineSubspace.direction_mk'] using hp
    rcases Submodule.mem_span_singleton.mp (hdir ▸ Submodule.mem_span_singleton_self v₂) with
      ⟨c, hc⟩
    have hc0 : c ≠ 0 := by rintro rfl; exact hv₂ (by simpa using hc.symm)
    have hL₁_eq : L₁ = affineLineFinset F a₁ v₁ :=
      coe_injective (hL₁.trans (coe_affineLineFinset F a₁ v₁).symm)
    have hL₂_eq : L₂ = affineLineFinset F a₂ v₁ := coe_injective (hL₂.trans (by
      rw [← coe_affineLineFinset F a₂ v₂, ← hc, affineLineFinset_smul_right F a₂ hc0]))
    have hneL : affineLineFinset F a₁ v₁ ≠ affineLineFinset F a₂ v₁ := fun heq ↦ hne
      (by rw [← SetLike.coe_set_eq, ← hL₁, ← hL₂, hL₁_eq, hL₂_eq, heq])
    refine ⟨{affineLineFinset F a₁ v₁, affineLineFinset F a₂ v₁},
      mem_unorderedParallelLinePairs_iff.mpr ⟨card_pair hneL, a₁, a₂, v₁, hv₁, rfl⟩, ?_⟩
    rw [hL₁_eq, hL₂_eq]
    simp [biUnion_insert]

lemma card_biUnion_of_mem_unorderedParallelLinePairs {S : Finset (Finset V)}
    (hS : S ∈ unorderedParallelLinePairs F V) : #(S.biUnion id) = 2 * Fintype.card F := by
  rcases exists_parallel_of_mem_unorderedParallelLinePairs hS with
    ⟨a₁, a₂, v, hv, _, hdisj, rfl⟩
  simp only [biUnion_insert, singleton_biUnion, id_eq]
  rw [card_union_of_disjoint hdisj, card_affineLineFinset F a₁ hv,
    card_affineLineFinset F a₂ hv, two_mul]

lemma sum_biUnion_of_mem_unorderedParallelLinePairs {S : Finset (Finset V)}
    (hS : S ∈ unorderedParallelLinePairs F V) : ∑ x ∈ S.biUnion id, x = 0 := by
  rcases exists_parallel_of_mem_unorderedParallelLinePairs hS with
    ⟨a₁, a₂, v, hv, _, hdisj, rfl⟩
  simp only [biUnion_insert, singleton_biUnion, id_eq]
  rw [sum_union hdisj, sum_affineLineFinset_eq_smul a₁ hv, sum_affineLineFinset_eq_smul a₂ hv]
  rcases lt_trichotomy (Fintype.card F) 2 with hlt | heq | hgt
  · exact absurd hlt (not_lt_of_ge Fintype.one_lt_card)
  · rw [← two_smul ℕ, ← heq, card_field_nsmul_eq_zero F]
  · rw [FiniteField.sum_univ_eq_zero_of_two_lt_card hgt, zero_smul, add_zero]

end ParallelPairAPI

end Finset

namespace BlockIncidence

section IndexedParallelPairs

variable (F V : Type*) [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
  [DecidableEq V]

/-- Indexed block family `BlockIncidence.parallelLinePairs F V` of parallel line pairs in
`AG(2, q)`, indexed by unordered pairs `S ∈ Finset.unorderedParallelLinePairs F V` with block
`S.1.biUnion id`. -/
def parallelLinePairs : ↥(Finset.unorderedParallelLinePairs F V) → Finset V :=
  fun S ↦ S.val.biUnion id

/-- Definitional unfolding of `BlockIncidence.parallelLinePairs`. -/
lemma parallelLinePairs_def (S : ↥(Finset.unorderedParallelLinePairs F V)) :
    parallelLinePairs F V S = S.val.biUnion id :=
  rfl

variable {F V}

/-- Membership characterization for `BlockIncidence.parallelLinePairs`. -/
@[simp, grind =]
lemma mem_parallelLinePairs_iff {S : ↥(Finset.unorderedParallelLinePairs F V)} {x : V} :
    x ∈ parallelLinePairs F V S ↔ ∃ L ∈ S.val, x ∈ L := by
  simp [parallelLinePairs_def]

/-- Image of `BlockIncidence.parallelLinePairs F V` is `Finset.parallelLinePairUnions F V`. -/
lemma image_parallelLinePairs_eq :
    Finset.univ.image (parallelLinePairs F V) = Finset.parallelLinePairUnions F V := by
  ext β
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop,
    Finset.mem_parallelLinePairUnions_iff, parallelLinePairs_def]

/-- Every block of `BlockIncidence.parallelLinePairs F V` sums to `0` over any finite field `F`. -/
theorem isZeroSumBlocks_parallelLinePairs :
    IsZeroSumBlocks (parallelLinePairs F V) := by
  rw [isZeroSumBlocks_iff]
  intro S
  exact Finset.sum_biUnion_of_mem_unorderedParallelLinePairs S.property

/-- `BlockIncidence.parallelLinePairs F V` is strictly additive over every finite field `F`. -/
theorem isStrictlyAdditiveDesign_parallelLinePairs :
    IsStrictlyAdditiveDesign (parallelLinePairs F V) :=
  (isZeroSumBlocks_parallelLinePairs (F := F) (V := V)).isStrictlyAdditiveDesign

private lemma card_filter_same_parallelLinePairs (hdim : Module.finrank F V = 2)
    {x y : V} (hxy : x ≠ y) :
    ((Finset.univ : Finset ↥(Finset.unorderedParallelLinePairs F V)).filter
      (fun S ↦ ({x, y} : Finset V) ⊆ parallelLinePairs F V S ∧
        Finset.affineLineFinset F x (y - x) ∈ S.val)).card = Fintype.card F - 1 := by
  classical
  let v₀ : V := y - x
  have hv₀ : v₀ ≠ 0 := sub_ne_zero.mpr hxy.symm
  let L₀ : Finset V := Finset.affineLineFinset F x v₀
  let D₀ : Submodule F V := F ∙ v₀
  have hfin_V : Module.Finite F V := Module.Finite.of_finite
  have hrankQ : Module.finrank F (V ⧸ D₀) = 1 := by
    have hsum := Submodule.finrank_quotient_add_finrank D₀
    rw [hdim, finrank_span_singleton hv₀] at hsum; omega
  have hcardQ : Fintype.card (V ⧸ D₀) = Fintype.card F := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V ⧸ D₀), hrankQ, pow_one]
  let q₀ : V ⧸ D₀ := Submodule.Quotient.mk x
  have hne_L : ∀ q : V ⧸ D₀, q ≠ q₀ → Finset.affineLineFinset F q.out v₀ ≠ L₀ := by
    intro q hq heq
    rcases Finset.mem_affineLineFinset_iff.mp
      (heq ▸ Finset.mem_affineLineFinset_self F q.out v₀) with ⟨t, ht⟩
    apply hq
    rw [← Quotient.out_eq q]
    exact (Submodule.Quotient.eq D₀).mpr
      (Submodule.mem_span_singleton.mpr ⟨t, by rw [← ht, add_sub_cancel_left]⟩)
  have hcard_erase : ((Finset.univ : Finset (V ⧸ D₀)).erase q₀).card = Fintype.card F - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ q₀), Finset.card_univ, hcardQ]
  rw [← hcard_erase]
  symm
  refine Finset.card_bij
    (fun q hq ↦ ⟨{L₀, Finset.affineLineFinset F q.out v₀},
      Finset.mem_unorderedParallelLinePairs_iff.mpr
        ⟨Finset.card_pair (hne_L q (Finset.mem_erase.mp hq).1).symm,
          x, q.out, v₀, hv₀, rfl⟩⟩) ?_ ?_ ?_
  · intro q _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, Finset.mem_insert_self L₀ _⟩
    rw [parallelLinePairs_def, Finset.biUnion_insert]
    intro z hz
    rw [Finset.mem_union]
    left
    rcases Finset.mem_insert.mp hz with hzx | hzy
    · rw [hzx]; exact Finset.mem_affineLineFinset_self F x v₀
    · rw [Finset.mem_singleton.mp hzy]
      exact Finset.mem_affineLineFinset_iff.mpr ⟨1, by simp [v₀]⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    have hset : ({L₀, Finset.affineLineFinset F q₁.out v₀} : Finset (Finset V)) =
        {L₀, Finset.affineLineFinset F q₂.out v₀} := congrArg Subtype.val heq
    have hmem : Finset.affineLineFinset F q₁.out v₀ ∈
        ({L₀, Finset.affineLineFinset F q₂.out v₀} : Finset (Finset V)) := by
      rw [← hset]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact absurd h1 (hne_L q₁ (Finset.mem_erase.mp hq₁).1)
    · rw [Finset.mem_singleton] at h2
      rcases Finset.mem_affineLineFinset_iff.mp
        (h2 ▸ Finset.mem_affineLineFinset_self F q₁.out v₀) with ⟨t, ht⟩
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact (Submodule.Quotient.eq D₀).mpr
        (Submodule.mem_span_singleton.mpr ⟨t, by rw [← ht, add_sub_cancel_left]⟩)
  · intro S hS
    rw [Finset.mem_filter] at hS
    rcases Finset.exists_parallel_of_mem_unorderedParallelLinePairs S.property with
      ⟨a₁, a₂, v, hv, hne12, _, hS_eq⟩
    have hL₀_mem : L₀ ∈ ({Finset.affineLineFinset F a₁ v,
        Finset.affineLineFinset F a₂ v} : Finset (Finset V)) := hS_eq ▸ hS.2.2
    have hv_dir : v₀ ∈ F ∙ v := by
      rcases Finset.mem_insert.mp hL₀_mem with h1 | h2
      · exact ((Finset.affineLineFinset_eq_iff hv₀).mp h1.symm).1
      · exact ((Finset.affineLineFinset_eq_iff hv₀).mp
          (Finset.mem_singleton.mp h2).symm).1
    rcases Submodule.mem_span_singleton.mp hv_dir with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by rintro rfl; exact hv₀ (by simpa using hc.symm)
    have hpair_eq : ∀ a : V, Finset.affineLineFinset F a v = Finset.affineLineFinset F a v₀ :=
      fun a ↦ by rw [← hc, Finset.affineLineFinset_smul_right F a hc0]
    rw [hpair_eq a₁, hpair_eq a₂] at hS_eq hne12 hL₀_mem
    obtain ⟨b, hb_ne, hb_eq⟩ : ∃ b : V, Finset.affineLineFinset F b v₀ ≠ L₀ ∧
        S.val = {L₀, Finset.affineLineFinset F b v₀} := by
      rcases Finset.mem_insert.mp hL₀_mem with h1 | h2
      · exact ⟨a₂, fun h ↦ hne12 (h1.symm.trans h.symm), by rw [hS_eq, h1]⟩
      · rw [Finset.mem_singleton] at h2
        exact ⟨a₁, fun h ↦ hne12 (h.trans h2), by rw [hS_eq, h2, Finset.pair_comm]⟩
    let qb : V ⧸ D₀ := Submodule.Quotient.mk b
    have hqb_ne : qb ≠ q₀ := fun heq ↦ hb_ne <| by
      rcases Submodule.mem_span_singleton.mp ((Submodule.Quotient.eq D₀).mp heq) with ⟨t, ht⟩
      rw [eq_add_of_sub_eq' ht.symm, Finset.affineLineFinset_add_smul_left]
    have hqb_line : Finset.affineLineFinset F qb.out v₀ = Finset.affineLineFinset F b v₀ := by
      rcases Submodule.mem_span_singleton.mp
        ((Submodule.Quotient.eq D₀).mp (Quotient.out_eq qb)) with ⟨t, ht⟩
      rw [eq_add_of_sub_eq' ht.symm, Finset.affineLineFinset_add_smul_left]
    refine ⟨qb, Finset.mem_erase.mpr ⟨hqb_ne, Finset.mem_univ _⟩, Subtype.ext ?_⟩
    dsimp only
    rw [hqb_line, ← hb_eq]

private lemma card_filter_diff_parallelLinePairs (hdim : Module.finrank F V = 2)
    {x y : V} (hxy : x ≠ y) :
    ((Finset.univ : Finset ↥(Finset.unorderedParallelLinePairs F V)).filter
      (fun S ↦ ({x, y} : Finset V) ⊆ parallelLinePairs F V S ∧
        Finset.affineLineFinset F x (y - x) ∉ S.val)).card = Fintype.card F := by
  classical
  let _ : Fintype (ℙ F V) := Fintype.ofFinite (ℙ F V)
  let v₀ : V := y - x
  have hv₀ : v₀ ≠ 0 := sub_ne_zero.mpr hxy.symm
  let L₀ : Finset V := Finset.affineLineFinset F x v₀
  let p₀ : ℙ F V := Projectivization.mk F v₀ hv₀
  have hcardP : Fintype.card (ℙ F V) = Fintype.card F + 1 := by
    rw [← Nat.card_eq_fintype_card, Projectivization.card_of_finrank_two F V hdim,
      Nat.card_eq_fintype_card]
  have hne_pair : ∀ p : ℙ F V, p ≠ p₀ →
      Finset.affineLineFinset F x p.rep ≠ Finset.affineLineFinset F y p.rep := by
    intro p hp heq
    rcases Finset.mem_affineLineFinset_iff.mp
      (heq ▸ Finset.mem_affineLineFinset_self F y p.rep) with ⟨t, ht⟩
    have hv_eq : v₀ = t • p.rep := by dsimp [v₀]; rw [← ht, add_sub_cancel_left]
    have ht0 : t ≠ 0 := by rintro rfl; exact hv₀ (by simpa using hv_eq)
    apply hp
    rw [← Projectivization.mk_rep p]
    exact (Projectivization.mk_eq_mk_iff' F p.rep v₀ p.rep_ne_zero hv₀).mpr
      ⟨t⁻¹, by rw [hv_eq, smul_smul, inv_mul_cancel₀ ht0, one_smul]⟩
  have hnot_L₀ : ∀ p : ℙ F V, p ≠ p₀ →
      L₀ ∉ ({Finset.affineLineFinset F x p.rep,
        Finset.affineLineFinset F y p.rep} : Finset (Finset V)) := by
    intro p hp hmem
    have hmem_span : v₀ ∈ F ∙ p.rep := by
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact ((Finset.affineLineFinset_eq_iff hv₀).mp h1.symm).1
      · exact ((Finset.affineLineFinset_eq_iff hv₀).mp
          (Finset.mem_singleton.mp h2).symm).1
    rcases Submodule.mem_span_singleton.mp hmem_span with ⟨t, ht⟩
    apply hp
    rw [← Projectivization.mk_rep p]
    exact ((Projectivization.mk_eq_mk_iff' F v₀ p.rep hv₀ p.rep_ne_zero).mpr ⟨t, ht⟩).symm
  have hcard_erase : ((Finset.univ : Finset (ℙ F V)).erase p₀).card = Fintype.card F := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, hcardP]; omega
  rw [← hcard_erase]
  symm
  refine Finset.card_bij
    (fun p hp ↦ ⟨{Finset.affineLineFinset F x p.rep, Finset.affineLineFinset F y p.rep},
      Finset.mem_unorderedParallelLinePairs_iff.mpr
        ⟨Finset.card_pair (hne_pair p (Finset.mem_erase.mp hp).1),
          x, y, p.rep, p.rep_ne_zero, rfl⟩⟩) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, hnot_L₀ p (Finset.mem_erase.mp hp).1⟩
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, parallelLinePairs_def]
    exact ⟨Finset.mem_biUnion.mpr ⟨Finset.affineLineFinset F x p.rep, Finset.mem_insert_self _ _,
        Finset.mem_affineLineFinset_self F x p.rep⟩,
      Finset.mem_biUnion.mpr ⟨Finset.affineLineFinset F y p.rep,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        Finset.mem_affineLineFinset_self F y p.rep⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hset : ({Finset.affineLineFinset F x p₁.rep,
        Finset.affineLineFinset F y p₁.rep} : Finset (Finset V)) =
        {Finset.affineLineFinset F x p₂.rep, Finset.affineLineFinset F y p₂.rep} :=
      congrArg Subtype.val heq
    have hmem : Finset.affineLineFinset F x p₁.rep ∈
        ({Finset.affineLineFinset F x p₂.rep,
          Finset.affineLineFinset F y p₂.rep} : Finset (Finset V)) := by
      rw [← hset]
      exact Finset.mem_insert_self _ _
    have hx_eq : Finset.affineLineFinset F x p₁.rep = Finset.affineLineFinset F x p₂.rep := by
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact h1
      · rw [Finset.mem_singleton] at h2
        have hdisj := (Finset.eq_or_disjoint_affineLineFinset F (a₁ := x) (a₂ := y)
          (v := p₂.rep)).resolve_left (hne_pair p₂ (Finset.mem_erase.mp hp₂).1)
        exact absurd (h2 ▸ Finset.mem_affineLineFinset_self F x p₁.rep)
          (Finset.disjoint_left.mp hdisj (Finset.mem_affineLineFinset_self F x _))
    rcases Submodule.mem_span_singleton.mp
      ((Finset.affineLineFinset_eq_iff p₂.rep_ne_zero).mp hx_eq).1 with ⟨c, hc⟩
    rw [← Projectivization.mk_rep p₁, ← Projectivization.mk_rep p₂]
    exact ((Projectivization.mk_eq_mk_iff' F p₂.rep p₁.rep p₂.rep_ne_zero p₁.rep_ne_zero).mpr
      ⟨c, hc⟩).symm
  · intro S hS
    rw [Finset.mem_filter] at hS
    rcases Finset.exists_parallel_of_mem_unorderedParallelLinePairs S.property with
      ⟨a₁, a₂, v, hv, hne12, _, hS_eq⟩
    have hx_mem : x ∈ Finset.affineLineFinset F a₁ v ∨ x ∈ Finset.affineLineFinset F a₂ v := by
      have hxs := hS.2.1 (Finset.mem_insert_self x {y})
      rwa [parallelLinePairs_def, hS_eq, Finset.biUnion_insert, Finset.singleton_biUnion,
        id_eq, Finset.mem_union] at hxs
    have hy_mem : y ∈ Finset.affineLineFinset F a₁ v ∨ y ∈ Finset.affineLineFinset F a₂ v := by
      have hys := hS.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      rwa [parallelLinePairs_def, hS_eq, Finset.biUnion_insert, Finset.singleton_biUnion,
        id_eq, Finset.mem_union] at hys
    have hnot_both : ∀ a : V, Finset.affineLineFinset F a v ∈ S.val →
        ¬ (x ∈ Finset.affineLineFinset F a v ∧ y ∈ Finset.affineLineFinset F a v) := by
      rintro a ha ⟨hx', hy'⟩
      apply hS.2.2
      rwa [← Finset.affineLineFinset_eq_of_mem_of_mem_of_ne hx' hy' hxy]
    have hjoin : ∀ a p : V, p ∈ Finset.affineLineFinset F a v →
        Finset.affineLineFinset F a v = Finset.affineLineFinset F p v := fun a p hp ↦
      (Finset.eq_or_disjoint_affineLineFinset F).resolve_right (Finset.not_disjoint_iff.mpr
        ⟨p, hp, Finset.mem_affineLineFinset_self F p v⟩)
    have hsplit : (Finset.affineLineFinset F a₁ v = Finset.affineLineFinset F x v ∧
        Finset.affineLineFinset F a₂ v = Finset.affineLineFinset F y v) ∨
        (Finset.affineLineFinset F a₁ v = Finset.affineLineFinset F y v ∧
        Finset.affineLineFinset F a₂ v = Finset.affineLineFinset F x v) := by
      rcases hx_mem with hx₁ | hx₂ <;> rcases hy_mem with hy₁ | hy₂
      · exact absurd ⟨hx₁, hy₁⟩ (hnot_both a₁ (hS_eq ▸ Finset.mem_insert_self _ _))
      · exact Or.inl ⟨hjoin a₁ x hx₁, hjoin a₂ y hy₂⟩
      · exact Or.inr ⟨hjoin a₁ y hy₁, hjoin a₂ x hx₂⟩
      · exact absurd ⟨hx₂, hy₂⟩
          (hnot_both a₂ (hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    let p : ℙ F V := Projectivization.mk F v hv
    have hp_ne : p ≠ p₀ := fun hp ↦ by
      rcases (Projectivization.mk_eq_mk_iff' F v v₀ hv hv₀).mp hp with ⟨c, hc⟩
      have hc0 : c ≠ 0 := by rintro rfl; exact hv (by simpa using hc.symm)
      have hL₁_xy : Finset.affineLineFinset F x v = L₀ := by
        rw [← hc, Finset.affineLineFinset_smul_right F x hc0]
      have hL₂_xy : Finset.affineLineFinset F y v = L₀ := by
        rw [← hc, Finset.affineLineFinset_smul_right F y hc0]
        exact (Finset.eq_or_disjoint_affineLineFinset F).resolve_right
          (Finset.not_disjoint_iff.mpr ⟨x, Finset.mem_affineLineFinset_iff.mpr
            ⟨-1, by dsimp [v₀]; rw [neg_one_smul]; abel⟩,
            Finset.mem_affineLineFinset_self F x v₀⟩)
      rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne12 (h1.trans (hL₁_xy.trans hL₂_xy.symm) |>.trans h2.symm)
      · exact hne12 (h1.trans (hL₂_xy.trans hL₁_xy.symm) |>.trans h2.symm)
    have hp_rep : ∀ a : V, Finset.affineLineFinset F a p.rep = Finset.affineLineFinset F a v :=
      fun a ↦ by
        obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
        rw [← hc, Units.smul_def, Finset.affineLineFinset_smul_right F a c.ne_zero]
    refine ⟨p, Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_univ _⟩, Subtype.ext ?_⟩
    dsimp only
    rw [hp_rep x, hp_rep y, hS_eq]
    rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Finset.pair_comm]

/-- In `AG(2, q)` (`Module.finrank F V = 2`), `BlockIncidence.parallelLinePairs F V` is an indexed
`(Fintype.card V, 2 * Fintype.card F, 2 * Fintype.card F - 1)`-BIBD for every finite field `F`. -/
theorem isBIBD_parallelLinePairs (hdim : Module.finrank F V = 2) :
    IsBIBD (parallelLinePairs F V) (Fintype.card V) (2 * Fintype.card F)
      (2 * Fintype.card F - 1) := by
  rw [isBIBD_iff]
  have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  refine ⟨rfl, by omega, fun S ↦ Finset.card_biUnion_of_mem_unorderedParallelLinePairs S.property,
    fun T hT ↦ ?_⟩
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT
  let Pxy := (Finset.univ : Finset ↥(Finset.unorderedParallelLinePairs F V)).filter
    (fun S ↦ ({x, y} : Finset V) ⊆ parallelLinePairs F V S)
  have hsplit := Finset.card_filter_add_card_filter_not (s := Pxy)
    (fun S : ↥(Finset.unorderedParallelLinePairs F V) ↦ Finset.affineLineFinset F x (y - x) ∈ S.val)
  have hf1 : Pxy.filter (fun S ↦ Finset.affineLineFinset F x (y - x) ∈ S.val) =
      (Finset.univ : Finset ↥(Finset.unorderedParallelLinePairs F V)).filter
        (fun S ↦ ({x, y} : Finset V) ⊆ parallelLinePairs F V S ∧
          Finset.affineLineFinset F x (y - x) ∈ S.val) := by ext S; simp [Pxy]
  have hf2 : Pxy.filter (fun S ↦ ¬ Finset.affineLineFinset F x (y - x) ∈ S.val) =
      (Finset.univ : Finset ↥(Finset.unorderedParallelLinePairs F V)).filter
        (fun S ↦ ({x, y} : Finset V) ⊆ parallelLinePairs F V S ∧
          Finset.affineLineFinset F x (y - x) ∉ S.val) := by ext S; simp [Pxy]
  rw [hf1, hf2, card_filter_same_parallelLinePairs hdim hxy,
    card_filter_diff_parallelLinePairs hdim hxy] at hsplit
  change Pxy.card = 2 * Fintype.card F - 1
  omega

omit [Fintype V] in
private lemma card_inter_affineLineFinset_of_ne_direction [Finite V]
    (hdim : Module.finrank F V = 2)
    (a b : V) {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) (hne : F ∙ v ≠ F ∙ w) :
    (Finset.affineLineFinset F a v ∩ Finset.affineLineFinset F b w).card = 1 := by
  have hfin : Module.Finite F V := inferInstance
  have hinf : (F ∙ v) ⊓ (F ∙ w) = ⊥ := by
    by_contra hbot
    have hnt : Nontrivial ↥((F ∙ v) ⊓ (F ∙ w)) := Submodule.nontrivial_iff_ne_bot.mpr hbot
    have hpos : 0 < Module.finrank F ↥((F ∙ v) ⊓ (F ∙ w)) := Module.finrank_pos
    have hle1 : Module.finrank F ↥((F ∙ v) ⊓ (F ∙ w)) ≤ 1 :=
      (Submodule.finrank_mono inf_le_left).trans_eq (finrank_span_singleton hv)
    have hle2 : Module.finrank F ↥((F ∙ v) ⊓ (F ∙ w)) ≤ 1 :=
      (Submodule.finrank_mono inf_le_right).trans_eq (finrank_span_singleton hw)
    have heq1 : (F ∙ v) ⊓ (F ∙ w) = F ∙ v := Submodule.eq_of_le_of_finrank_eq inf_le_left
      (by rw [finrank_span_singleton hv]; omega)
    have heq2 : (F ∙ v) ⊓ (F ∙ w) = F ∙ w := Submodule.eq_of_le_of_finrank_eq inf_le_right
      (by rw [finrank_span_singleton hw]; omega)
    exact hne (heq1.symm.trans heq2)
  have hsup : (F ∙ v) ⊔ (F ∙ w) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have h := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ v) (F ∙ w)
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv, finrank_span_singleton hw] at h
    rw [h, hdim]
  rcases Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top : b - a ∈ (F ∙ v) ⊔ (F ∙ w)) with
    ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩
  rcases Submodule.mem_span_singleton.mp hu₁ with ⟨t₁, rfl⟩
  rcases Submodule.mem_span_singleton.mp hu₂ with ⟨t₂, rfl⟩
  let z : V := a + t₁ • v
  have hz_eq : z = b + (-t₂) • w := by
    rw [neg_smul]
    calc a + t₁ • v = b - (t₁ • v + t₂ • w) + t₁ • v := by rw [hu_eq]; abel
      _ = b + -(t₂ • w) := by abel
  have hmem : Finset.affineLineFinset F a v ∩ Finset.affineLineFinset F b w = {z} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Finset.mem_inter.mpr ⟨Finset.mem_affineLineFinset_iff.mpr ⟨t₁, rfl⟩,
        Finset.mem_affineLineFinset_iff.mpr ⟨-t₂, hz_eq.symm⟩⟩, fun p hp ↦ ?_⟩
    rw [Finset.mem_inter, Finset.mem_affineLineFinset_iff, Finset.mem_affineLineFinset_iff] at hp
    rcases hp with ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩
    have hdiff : (s₁ - t₁) • v = (s₂ - (-t₂)) • w := by
      rw [sub_smul, sub_smul]
      calc s₁ • v - t₁ • v = (a + s₁ • v) - (a + t₁ • v) := by abel
        _ = (b + s₂ • w) - (b + (-t₂) • w) := by rw [hs₁, ← hz_eq, hs₂]
        _ = s₂ • w - (-t₂) • w := by abel
    have hmem_inf : (s₁ - t₁) • v ∈ (F ∙ v) ⊓ (F ∙ w) :=
      Submodule.mem_inf.mpr ⟨Submodule.mem_span_singleton.mpr ⟨s₁ - t₁, rfl⟩,
        hdiff ▸ Submodule.mem_span_singleton.mpr ⟨s₂ - (-t₂), rfl⟩⟩
    rw [hinf, Submodule.mem_bot] at hmem_inf
    rw [← hs₁, sub_eq_zero.mp ((smul_eq_zero.mp hmem_inf).resolve_right hv)]
  rw [hmem, Finset.card_singleton]

/-- Intersection number dichotomy in `AG(2, q)`: any two distinct unordered parallel line pairs
`S₁ ≠ S₂` satisfy `#(parallelLinePairs F V S₁ ∩ parallelLinePairs F V S₂) ∈ {0, 4, q}`. -/
theorem card_inter_parallelLinePairs_eq (hdim : Module.finrank F V = 2)
    {S₁ S₂ : ↥(Finset.unorderedParallelLinePairs F V)} (hne : S₁ ≠ S₂) :
    (parallelLinePairs F V S₁ ∩ parallelLinePairs F V S₂).card = 0 ∨
      (parallelLinePairs F V S₁ ∩ parallelLinePairs F V S₂).card = 4 ∨
      (parallelLinePairs F V S₁ ∩ parallelLinePairs F V S₂).card = Fintype.card F := by
  rcases Finset.exists_parallel_of_mem_unorderedParallelLinePairs S₁.property with
    ⟨a₁, a₂, v₁, hv₁, _, hdisj₁, hS₁⟩
  rcases Finset.exists_parallel_of_mem_unorderedParallelLinePairs S₂.property with
    ⟨b₁, b₂, v₂, hv₂, _, hdisj₂, hS₂⟩
  have hblk₁ : parallelLinePairs F V S₁ =
      Finset.affineLineFinset F a₁ v₁ ∪ Finset.affineLineFinset F a₂ v₁ := by
    simp only [parallelLinePairs_def, hS₁, Finset.biUnion_insert, Finset.singleton_biUnion, id_eq]
  have hblk₂ : parallelLinePairs F V S₂ =
      Finset.affineLineFinset F b₁ v₂ ∪ Finset.affineLineFinset F b₂ v₂ := by
    simp only [parallelLinePairs_def, hS₂, Finset.biUnion_insert, Finset.singleton_biUnion, id_eq]
  rw [hblk₁, hblk₂]
  set L₁ := Finset.affineLineFinset F a₁ v₁
  set L₂ := Finset.affineLineFinset F a₂ v₁
  set M₁ := Finset.affineLineFinset F b₁ v₂
  set M₂ := Finset.affineLineFinset F b₂ v₂
  by_cases hdir : F ∙ v₁ = F ∙ v₂
  · rcases Submodule.mem_span_singleton.mp (hdir ▸ Submodule.mem_span_singleton_self v₂) with
      ⟨c, hc⟩
    have hc0 : c ≠ 0 := by rintro rfl; exact hv₂ (by simpa using hc.symm)
    have hM₁ : M₁ = Finset.affineLineFinset F b₁ v₁ := by
      dsimp [M₁]; rw [← hc, Finset.affineLineFinset_smul_right F b₁ hc0]
    have hM₂ : M₂ = Finset.affineLineFinset F b₂ v₁ := by
      dsimp [M₂]; rw [← hc, Finset.affineLineFinset_smul_right F b₂ hc0]
    have hinter_eq : (L₁ ∪ L₂) ∩ (M₁ ∪ M₂) = (S₁.val ∩ S₂.val).biUnion id := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, id_eq, hS₁, hS₂,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzL, hzM⟩
        have hmeet : ∀ L M : Finset V, (L = L₁ ∨ L = L₂) → (M = M₁ ∨ M = M₂) →
            z ∈ L → z ∈ M → L = M := by
          intro L M hL hM hz₁ hz₂
          rcases hL with rfl | rfl <;> rcases hM with rfl | rfl <;>
            [rw [hM₁] at hz₂ ⊢; rw [hM₂] at hz₂ ⊢; rw [hM₁] at hz₂ ⊢; rw [hM₂] at hz₂ ⊢] <;>
            exact (Finset.eq_or_disjoint_affineLineFinset F).resolve_right
              (Finset.not_disjoint_iff.mpr ⟨z, hz₁, hz₂⟩)
        rcases hzL with hz₁ | hz₂ <;> rcases hzM with hz₃ | hz₄
        · exact ⟨L₁, ⟨Or.inl rfl, hmeet L₁ M₁ (Or.inl rfl) (Or.inl rfl) hz₁ hz₃ ▸ Or.inl rfl⟩,
            hz₁⟩
        · exact ⟨L₁, ⟨Or.inl rfl, hmeet L₁ M₂ (Or.inl rfl) (Or.inr rfl) hz₁ hz₄ ▸ Or.inr rfl⟩,
            hz₁⟩
        · exact ⟨L₂, ⟨Or.inr rfl, hmeet L₂ M₁ (Or.inr rfl) (Or.inl rfl) hz₂ hz₃ ▸ Or.inl rfl⟩,
            hz₂⟩
        · exact ⟨L₂, ⟨Or.inr rfl, hmeet L₂ M₂ (Or.inr rfl) (Or.inr rfl) hz₂ hz₄ ▸ Or.inr rfl⟩,
            hz₂⟩
      · rintro ⟨L, ⟨hL₁, hL₂⟩, hz⟩
        exact ⟨hL₁.elim (fun h ↦ Or.inl (h ▸ hz)) (fun h ↦ Or.inr (h ▸ hz)),
          hL₂.elim (fun h ↦ Or.inl (h ▸ hz)) (fun h ↦ Or.inr (h ▸ hz))⟩
    rw [hinter_eq]
    have hlt2 : (S₁.val ∩ S₂.val).card < 2 := by
      by_contra hge
      have hle : 2 ≤ (S₁.val ∩ S₂.val).card := by omega
      have hcard₁ : S₁.val.card = 2 := (Finset.mem_unorderedParallelLinePairs_iff.mp S₁.property).1
      have hcard₂ : S₂.val.card = 2 := (Finset.mem_unorderedParallelLinePairs_iff.mp S₂.property).1
      have h1 : S₁.val ∩ S₂.val = S₁.val :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2 : S₁.val ∩ S₂.val = S₂.val :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hne (Subtype.ext (h1.symm.trans h2))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt2) with hc0' | hc1'
    · left
      rw [Finset.card_eq_zero.mp hc0', Finset.biUnion_empty, Finset.card_empty]
    · right; right
      obtain ⟨L, hL⟩ := Finset.card_eq_one.mp hc1'
      rw [hL, Finset.singleton_biUnion, id_eq]
      have hLS : L ∈ S₁.val := Finset.inter_subset_left (hL ▸ Finset.mem_singleton_self L)
      rw [hS₁, Finset.mem_insert, Finset.mem_singleton] at hLS
      rcases hLS with rfl | rfl
      · exact Finset.card_affineLineFinset F a₁ hv₁
      · exact Finset.card_affineLineFinset F a₂ hv₁
  · right; left
    have hinter_eq : (L₁ ∪ L₂) ∩ (M₁ ∪ M₂) =
        (L₁ ∩ M₁) ∪ (L₁ ∩ M₂) ∪ (L₂ ∩ M₁) ∪ (L₂ ∩ M₂) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    have hd1 : Disjoint (L₁ ∩ M₁) (L₁ ∩ M₂) :=
      hdisj₂.mono Finset.inter_subset_right Finset.inter_subset_right
    have hd2 : Disjoint ((L₁ ∩ M₁) ∪ (L₁ ∩ M₂)) (L₂ ∩ M₁) :=
      Finset.disjoint_union_left.mpr
        ⟨hdisj₁.mono Finset.inter_subset_left Finset.inter_subset_left,
          hdisj₁.mono Finset.inter_subset_left Finset.inter_subset_left⟩
    have hd3 : Disjoint ((L₁ ∩ M₁) ∪ (L₁ ∩ M₂) ∪ (L₂ ∩ M₁)) (L₂ ∩ M₂) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨hdisj₁.mono Finset.inter_subset_left Finset.inter_subset_left,
            hdisj₁.mono Finset.inter_subset_left Finset.inter_subset_left⟩,
          hdisj₂.mono Finset.inter_subset_right Finset.inter_subset_right⟩
    rw [hinter_eq, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1,
      card_inter_affineLineFinset_of_ne_direction hdim a₁ b₁ hv₁ hv₂ hdir,
      card_inter_affineLineFinset_of_ne_direction hdim a₁ b₂ hv₁ hv₂ hdir,
      card_inter_affineLineFinset_of_ne_direction hdim a₂ b₁ hv₁ hv₂ hdir,
      card_inter_affineLineFinset_of_ne_direction hdim a₂ b₂ hv₁ hv₂ hdir]

/-- For `2 < Fintype.card F` and `Module.finrank F V = 2`, `BlockIncidence.parallelLinePairs F V`
is simple (no two distinct parallel line pairs have the same point-set union). -/
theorem isSimple_parallelLinePairs (hdim : Module.finrank F V = 2) (hF : 2 < Fintype.card F) :
    IsSimple (parallelLinePairs F V) := by
  intro S₁ S₂ heq
  by_contra hne
  have hcard := Finset.card_biUnion_of_mem_unorderedParallelLinePairs S₁.property
  have hinter := card_inter_parallelLinePairs_eq hdim hne
  rw [← heq, Finset.inter_self] at hinter
  rw [← parallelLinePairs_def F V S₁] at hcard
  rw [hcard] at hinter
  omega

end IndexedParallelPairs

end BlockIncidence

namespace Finset

section SetParallelPairs

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
  [DecidableEq V]

/-- Every block of `Finset.parallelLinePairUnions F V` sums to `0` over any finite field `F`. -/
theorem isZeroSumBlocks_parallelLinePairUnions :
    (parallelLinePairUnions F V).IsZeroSumBlocks := by
  rw [isZeroSumBlocks_iff]
  intro β hβ
  rcases mem_parallelLinePairUnions_iff.mp hβ with ⟨S, hS, rfl⟩
  exact sum_biUnion_of_mem_unorderedParallelLinePairs hS

/-- `Finset.parallelLinePairUnions F V` is strictly additive over every finite field `F`. -/
theorem isStrictlyAdditiveDesign_parallelLinePairUnions :
    (parallelLinePairUnions F V).IsStrictlyAdditiveDesign :=
  (isZeroSumBlocks_parallelLinePairUnions (F := F) (V := V)).isStrictlyAdditiveDesign

/-- For `2 < Fintype.card F` and `Module.finrank F V = 2`, `Finset.parallelLinePairUnions F V` is
a `(Fintype.card V, 2 * Fintype.card F, 2 * Fintype.card F - 1)`-BIBD. -/
theorem isBIBD_parallelLinePairUnions (hdim : Module.finrank F V = 2)
    (hF : 2 < Fintype.card F) :
    (parallelLinePairUnions F V).IsBIBD (Fintype.card V) (2 * Fintype.card F)
      (2 * Fintype.card F - 1) := by
  rw [← BlockIncidence.image_parallelLinePairs_eq]
  exact (BlockIncidence.isBIBD_parallelLinePairs hdim).isBIBD_image_of_isSimple
    (BlockIncidence.isSimple_parallelLinePairs hdim hF)

/-- Intersection number dichotomy for `Finset.parallelLinePairUnions F V` when
`Module.finrank F V = 2`: any two distinct blocks `β₁ ≠ β₂` satisfy
`#(β₁ ∩ β₂) = 0 ∨ #(β₁ ∩ β₂) = 4 ∨ #(β₁ ∩ β₂) = Fintype.card F`. -/
theorem card_inter_parallelLinePairUnions_eq (hdim : Module.finrank F V = 2)
    {β₁ β₂ : Finset V} (hβ₁ : β₁ ∈ parallelLinePairUnions F V)
    (hβ₂ : β₂ ∈ parallelLinePairUnions F V) (hne : β₁ ≠ β₂) :
    #(β₁ ∩ β₂) = 0 ∨ #(β₁ ∩ β₂) = 4 ∨ #(β₁ ∩ β₂) = Fintype.card F := by
  rcases mem_parallelLinePairUnions_iff.mp hβ₁ with ⟨S₁, hS₁, rfl⟩
  rcases mem_parallelLinePairUnions_iff.mp hβ₂ with ⟨S₂, hS₂, rfl⟩
  have hSne : (⟨S₁, hS₁⟩ : ↥(unorderedParallelLinePairs F V)) ≠ ⟨S₂, hS₂⟩ :=
    fun h ↦ hne (congrArg (fun S : ↥(unorderedParallelLinePairs F V) ↦ S.val.biUnion id) h)
  exact BlockIncidence.card_inter_parallelLinePairs_eq hdim hSne

/-- When `Fintype.card F = 2` and `Module.finrank F V = 2`, every parallel line-pair union equals
`Finset.univ`, so `Finset.parallelLinePairUnions F V = {Finset.univ}`. -/
theorem parallelLinePairUnions_eq_singleton_univ (hdim : Module.finrank F V = 2)
    (hF : Fintype.card F = 2) : parallelLinePairUnions F V = {Finset.univ} := by
  have hV4 : Fintype.card V = 4 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V), hF, hdim]; norm_num
  have hbibd := BlockIncidence.isBIBD_parallelLinePairs (F := F) (V := V) hdim
  obtain ⟨S₀⟩ := hbibd.nonempty (by rw [hV4]; decide)
  have hS₀_univ : S₀.val.biUnion id = Finset.univ :=
    eq_univ_of_card _ (by rw [card_biUnion_of_mem_unorderedParallelLinePairs S₀.property, hF, hV4])
  ext β
  rw [mem_singleton]
  refine ⟨fun hβ ↦ ?_, fun h ↦ h ▸ mem_parallelLinePairUnions_iff.mpr ⟨S₀.val, S₀.property,
      hS₀_univ⟩⟩
  rcases mem_parallelLinePairUnions_iff.mp hβ with ⟨S, hS, rfl⟩
  exact eq_univ_of_card _ (by rw [card_biUnion_of_mem_unorderedParallelLinePairs hS, hF, hV4])

/-- When `Fintype.card F = 2` and `Module.finrank F V = 2`, `Finset.parallelLinePairUnions F V` has
cardinality `1`, forms a `(4, 4, 1)`-BIBD, and is not a `(4, 4, 3)`-BIBD. -/
theorem parallelLinePairUnions_props_of_card_eq_two (hdim : Module.finrank F V = 2)
    (hF : Fintype.card F = 2) :
    #(parallelLinePairUnions F V) = 1 ∧ (parallelLinePairUnions F V).IsBIBD 4 4 1 ∧
      ¬ (parallelLinePairUnions F V).IsBIBD 4 4 3 := by
  have hV4 : Fintype.card V = 4 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V), hF, hdim]; norm_num
  rw [parallelLinePairUnions_eq_singleton_univ hdim hF]
  refine ⟨card_singleton _, isBIBD_iff.mpr ⟨hV4, Nat.one_pos, fun β hβ ↦ ?_, fun T hT ↦ ?_⟩,
    fun h3 ↦ ?_⟩
  · rw [mem_singleton.mp hβ, card_univ, hV4]
  · rw [filter_eq_self.mpr (fun β hβ ↦ by rw [mem_singleton.mp hβ]; exact subset_univ T),
      card_singleton]
  · obtain ⟨T, -, hT⟩ := exists_subset_card_eq (n := 2) (s := (univ : Finset V))
      (by rw [card_univ, hV4]; decide)
    have hc := h3.card_filter_subset_eq hT
    have hle : #(({Finset.univ} : Finset (Finset V)).filter (T ⊆ ·)) ≤ 1 :=
      (card_le_card (filter_subset _ _)).trans_eq (card_singleton _)
    omega

/-- When `Fintype.card F = 2` and `Module.finrank F V = 2`, `BlockIncidence.parallelLinePairs F V`
is not simple. -/
theorem _root_.BlockIncidence.not_isSimple_parallelLinePairs_of_card_eq_two
    (hdim : Module.finrank F V = 2) (hF : Fintype.card F = 2) :
    ¬ BlockIncidence.IsSimple (BlockIncidence.parallelLinePairs F V) := by
  intro hsim
  have hV4 : Fintype.card V = 4 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V), hF, hdim]; norm_num
  have hbibd := (BlockIncidence.isBIBD_parallelLinePairs (F := F) (V := V)
    hdim).isBIBD_image_of_isSimple hsim
  rw [BlockIncidence.image_parallelLinePairs_eq, hF, hV4] at hbibd
  exact (parallelLinePairUnions_props_of_card_eq_two hdim hF).2.2 (by simpa using hbibd)

end SetParallelPairs

end Finset
