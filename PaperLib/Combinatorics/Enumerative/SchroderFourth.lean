module

public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Order.Partition.Finpartition

/-!
# Schröder's Fourth Problem and Total Partitions

This module develops the combinatorial theory of the Schröder fourth-problem sequence
`Combinatorics.schroderFourth` (OEIS A000311), which enumerates total partitions (equivalently,
leaf-labelled rooted phylogenetic trees without unary internal nodes) of a finite set of size `k`
and governs iterated Faà di Bruno bounds for compositions of smooth maps.

We establish:
1. The canonical equivalence `Combinatorics.orderedFinpartitionEquivFinpartition` between
   `OrderedFinpartition k` and `Finpartition (Finset.univ : Finset (Fin k))`, preserving block
   count (`length ↔ parts.card`) and arbitrary block-cardinality products.
2. The integer-partition block-cardinality shape `Finpartition.shape` of a `Finpartition s` in
   `Nat.Partition s.card`.
3. The computable binomial recurrence definitions `Combinatorics.schroderFourth` (`M_k`) and
   `Combinatorics.schroderFourthTotal` (`T_k`) and their simultaneous identification with the
   weighted set-partition sums over `Finpartition (Finset.univ : Finset (Fin k))`,
   `OrderedFinpartition k`, block-count strata `Finset.Icc 2 k`, and `Nat.Partition k` shapes.
4. Exact evaluations `M_0 = 1, M_1 = 1, M_2 = 1, M_3 = 4, M_4 = 26, M_5 = 236, M_6 = 2752,
   M_7 = 39208, M_8 = 660032, M_9 = 12818912, M_10 = 282137824`.
5. Positivity, the singleton-complement lower bound `k * M_{k - 1} ≤ M_k` for `3 ≤ k`,
   monotonicity `Monotone schroderFourth`, and their real-cast counterparts.

## Main declarations

* `Combinatorics.orderedFinpartitionEquivFinpartition`: canonical equivalence
  `OrderedFinpartition k ≃ Finpartition (Finset.univ : Finset (Fin k))`, with
  `Combinatorics.card_parts_orderedFinpartitionEquivFinpartition` and
  `Combinatorics.prod_partSize_eq_prod_card_orderedFinpartitionEquivFinpartition`.
* `Finpartition.shape`: block-cardinality integer partition in `Nat.Partition s.card`.
* `Combinatorics.schroderFourth`, `Combinatorics.schroderFourthTotal`: the Schröder fourth-problem
  sequence `M_k` and total partition sum `T_k`.
* `Combinatorics.schroderFourthTotal_eq_sum_finpartition`:
  `schroderFourthTotal k = ∑ P : Finpartition (Finset.univ : Finset (Fin k)), ∏ I ∈ P.parts,
  schroderFourth I.card`.
* `Combinatorics.schroderFourth_eq_sum_finpartition`,
  `Combinatorics.schroderFourth_eq_sum_orderedFinpartition`,
  `Combinatorics.schroderFourth_eq_sum_Icc_finpartition`,
  `Combinatorics.schroderFourth_eq_sum_partition`,
  `Combinatorics.schroderFourth_eq_sum_Icc_partition`: unordered, ordered, block-count stratified,
  and shape-grouped partition characterizations of `schroderFourth k` for `2 ≤ k`.
* `Combinatorics.schroderFourth_zero` through `Combinatorics.schroderFourth_ten`: exact values for
  `0 ≤ k ≤ 10`.
* `Combinatorics.schroderFourth_pos`, `Combinatorics.one_le_schroderFourth`,
  `Combinatorics.mul_schroderFourth_pred_le`, `Combinatorics.monotone_schroderFourth`:
  positivity, factorial-type lower bound, and monotonicity.
* `Combinatorics.schroderFourth_cast_pos`, `Combinatorics.one_le_schroderFourth_cast`,
  `Combinatorics.monotone_schroderFourth_cast`,
  `Combinatorics.schroderFourth_cast_eq_sum_orderedFinpartition`: real-cast counterparts.

## References

* Elena Celledoni, Helge Glöckner, Jørgen Riseth, Alexander Schmeding, *Deep neural networks on
  diffeomorphism groups for optimal shape reparameterization*, arXiv:2207.11141 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

/-! ### Block-cardinality shape of a finite set partition -/

namespace Finpartition

/-- The integer-partition shape of a finite set partition `P` of `s`, given by the multiset of
block cardinalities `P.parts.val.map Finset.card`. -/
@[expose] public def shape {α : Type*} [DecidableEq α] {s : Finset α} (P : Finpartition s) :
    Nat.Partition s.card where
  parts := P.parts.val.map Finset.card
  parts_pos := by
    intro i hi
    rcases Multiset.mem_map.1 hi with ⟨I, hI, rfl⟩
    exact Finset.card_pos.2 (P.nonempty_of_mem_parts hI)
  parts_sum := P.sum_card_parts

@[simp, grind =]
theorem shape_parts {α : Type*} [DecidableEq α] {s : Finset α} (P : Finpartition s) :
    P.shape.parts = P.parts.val.map Finset.card := rfl

/-- The number of parts of `P.shape` equals the number of blocks of `P`. -/
@[grind =]
theorem card_shape_parts {α : Type*} [DecidableEq α] {s : Finset α} (P : Finpartition s) :
    P.shape.parts.card = P.parts.card := by
  simp [shape_parts]

/-- For any commutative monoid `M` and block-size weight `f : ℕ → M`, the product of `f I.card`
over blocks `I ∈ P.parts` equals the multiset product `(P.shape.parts.map f).prod`. -/
theorem prod_card_parts_eq_prod_shape {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ I ∈ P.parts, f I.card = (P.shape.parts.map f).prod := by
  rw [shape_parts, Multiset.map_map]
  rfl

end Finpartition

namespace Combinatorics

/-! ### Canonical equivalence between `OrderedFinpartition` and `Finpartition` -/

section OrderedEquiv

/-- The `m`-th block of an `OrderedFinpartition k` as a `Finset (Fin k)`. -/
private def orderedBlock {k : ℕ} (c : OrderedFinpartition k) (m : Fin c.length) : Finset (Fin k) :=
  Finset.univ.image (c.emb m)

private lemma coe_orderedBlock {k : ℕ} (c : OrderedFinpartition k) (m : Fin c.length) :
    (orderedBlock c m : Set (Fin k)) = Set.range (c.emb m) := by
  simp [orderedBlock]

private lemma card_orderedBlock {k : ℕ} (c : OrderedFinpartition k) (m : Fin c.length) :
    (orderedBlock c m).card = c.partSize m := by
  rw [orderedBlock, Finset.card_image_of_injective _ (c.emb_strictMono m).injective,
    Finset.card_univ, Fintype.card_fin]

private lemma orderedBlock_nonempty {k : ℕ} (c : OrderedFinpartition k) (m : Fin c.length) :
    (orderedBlock c m).Nonempty := by
  rw [← Finset.card_pos, card_orderedBlock]
  exact c.partSize_pos m

private lemma orderedBlock_injective {k : ℕ} (c : OrderedFinpartition k) :
    Function.Injective (orderedBlock c) := by
  intro m₁ m₂ h
  by_contra hne
  have hdisj : Disjoint (Set.range (c.emb m₁)) (Set.range (c.emb m₂)) :=
    c.disjoint (Set.mem_univ m₁) (Set.mem_univ m₂) hne
  rw [← coe_orderedBlock, ← coe_orderedBlock, h] at hdisj
  obtain ⟨x, hx⟩ := orderedBlock_nonempty c m₂
  exact Set.disjoint_left.1 hdisj hx hx

private lemma max'_orderedBlock {k : ℕ} (c : OrderedFinpartition k) (m : Fin c.length) :
    (orderedBlock c m).max' (orderedBlock_nonempty c m) =
      c.emb m ⟨c.partSize m - 1, Nat.sub_one_lt_of_lt (c.partSize_pos m)⟩ := by
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨r, -, rfl⟩
    exact (c.emb_strictMono m).monotone (by
      change r.val ≤ c.partSize m - 1
      omega)
  · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

private def orderedToFinpartition {k : ℕ} (c : OrderedFinpartition k) :
    Finpartition (Finset.univ : Finset (Fin k)) :=
  Finpartition.ofExistsUnique
    (Finset.univ.image (orderedBlock c))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun x _ ↦ by
      obtain ⟨m, r, hmr⟩ := c.cover x
      refine ⟨orderedBlock c m, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_image.2 ⟨r, Finset.mem_univ _, hmr⟩⟩, ?_⟩
      rintro I ⟨hI, hxI⟩
      rcases Finset.mem_image.1 hI with ⟨m', -, rfl⟩
      rcases Finset.mem_image.1 hxI with ⟨r', -, hmr'⟩
      have hm : m' = m := by
        have h := c.emb_injective (a₁ := ⟨m', r'⟩) (a₂ := ⟨m, r⟩) (hmr'.trans hmr.symm)
        exact congrArg Sigma.fst h
      subst hm
      rfl)
    (fun h ↦ by
      rcases Finset.mem_image.1 h with ⟨m, -, hm⟩
      exact (orderedBlock_nonempty c m).ne_empty hm)

private def blockMaxima {k : ℕ} (P : Finpartition (Finset.univ : Finset (Fin k))) :
    Finset (Fin k) :=
  P.parts.attach.image fun I ↦ I.val.max' (P.nonempty_of_mem_parts I.property)

private lemma card_blockMaxima {k : ℕ} (P : Finpartition (Finset.univ : Finset (Fin k))) :
    (blockMaxima P).card = P.parts.card := by
  rw [blockMaxima, Finset.card_image_of_injective, Finset.card_attach]
  intro ⟨I, hI⟩ ⟨J, hJ⟩ hmax
  dsimp only at hmax
  have hI_mem : I.max' (P.nonempty_of_mem_parts hI) ∈ I := Finset.max'_mem _ _
  have hJ_mem : I.max' (P.nonempty_of_mem_parts hI) ∈ J := by
    rw [hmax]
    exact Finset.max'_mem _ _
  exact Subtype.ext (P.eq_of_mem_parts hI hJ hI_mem hJ_mem)

private lemma mem_blockMaxima_iff {k : ℕ} (P : Finpartition (Finset.univ : Finset (Fin k)))
    {x : Fin k} :
    x ∈ blockMaxima P ↔ ∃ I : P.parts, I.val.max' (P.nonempty_of_mem_parts I.property) = x := by
  simp [blockMaxima]

private lemma part_mem_of_mem_blockMaxima {k : ℕ} (P : Finpartition (Finset.univ : Finset (Fin k)))
    {x : Fin k} (hx : x ∈ blockMaxima P) :
    (P.part x).max' (P.part_nonempty.2 (Finset.mem_univ x)) = x := by
  rcases (mem_blockMaxima_iff P).1 hx with ⟨⟨I, hI⟩, rfl⟩
  have hmem : I.max' (P.nonempty_of_mem_parts hI) ∈ I := Finset.max'_mem _ _
  have hpart : P.part (I.max' (P.nonempty_of_mem_parts hI)) = I := P.part_eq_of_mem hI hmem
  congr 1

private def finpartitionToOrdered {k : ℕ} (P : Finpartition (Finset.univ : Finset (Fin k))) :
    OrderedFinpartition k where
  length := P.parts.card
  partSize m := (P.part ((blockMaxima P).orderEmbOfFin (card_blockMaxima P) m)).card
  partSize_pos m := Finset.card_pos.2 (P.part_nonempty.2 (Finset.mem_univ _))
  emb m := (P.part ((blockMaxima P).orderEmbOfFin (card_blockMaxima P) m)).orderEmbOfFin rfl
  emb_strictMono m :=
    ((P.part ((blockMaxima P).orderEmbOfFin (card_blockMaxima P) m)).orderEmbOfFin rfl).strictMono
  parts_strictMono := by
    have hlast : ∀ m : Fin P.parts.card,
        ((P.part ((blockMaxima P).orderEmbOfFin (card_blockMaxima P) m)).orderEmbOfFin rfl)
          ⟨(P.part ((blockMaxima P).orderEmbOfFin (card_blockMaxima P) m)).card - 1,
            Nat.sub_one_lt_of_lt (Finset.card_pos.2 (P.part_nonempty.2 (Finset.mem_univ _)))⟩ =
          (blockMaxima P).orderEmbOfFin (card_blockMaxima P) m := by
      intro m
      have hpos : 0 < (P.part ((blockMaxima P).orderEmbOfFin (card_blockMaxima P) m)).card :=
        Finset.card_pos.2 (P.part_nonempty.2 (Finset.mem_univ _))
      rw [Finset.orderEmbOfFin_last rfl hpos]
      exact part_mem_of_mem_blockMaxima P (Finset.orderEmbOfFin_mem _ _ _)
    intro m₁ m₂ hm
    simpa only [hlast] using ((blockMaxima P).orderEmbOfFin (card_blockMaxima P)).strictMono hm
  disjoint := by
    intro m₁ _ m₂ _ hne
    change Disjoint (Set.range _) (Set.range _)
    rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin, Finset.disjoint_coe]
    have hmax_ne : (blockMaxima P).orderEmbOfFin (card_blockMaxima P) m₁ ≠
        (blockMaxima P).orderEmbOfFin (card_blockMaxima P) m₂ :=
      ((blockMaxima P).orderEmbOfFin (card_blockMaxima P)).injective.ne hne
    have hpart_ne :
        P.part ((blockMaxima P).orderEmbOfFin (card_blockMaxima P) m₁) ≠
        P.part ((blockMaxima P).orderEmbOfFin (card_blockMaxima P) m₂) := by
      intro heq
      apply hmax_ne
      rw [← part_mem_of_mem_blockMaxima P (Finset.orderEmbOfFin_mem _ _ m₁),
        ← part_mem_of_mem_blockMaxima P (Finset.orderEmbOfFin_mem _ _ m₂)]
      congr 1
    exact P.disjoint (P.part_mem.2 (Finset.mem_univ _)) (P.part_mem.2 (Finset.mem_univ _)) hpart_ne
  cover x := by
    let I := P.part x
    have hI : I ∈ P.parts := P.part_mem.2 (Finset.mem_univ x)
    let mx := I.max' (P.nonempty_of_mem_parts hI)
    have hmx_mem : mx ∈ blockMaxima P := (mem_blockMaxima_iff P).2 ⟨⟨I, hI⟩, rfl⟩
    have hrange := Finset.range_orderEmbOfFin (blockMaxima P) (card_blockMaxima P)
    have hmx_range : mx ∈ Set.range ((blockMaxima P).orderEmbOfFin (card_blockMaxima P)) := by
      rw [hrange]; exact hmx_mem
    rcases hmx_range with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [Finset.range_orderEmbOfFin, hm]
    change x ∈ P.part mx
    rw [P.part_eq_of_mem hI (Finset.max'_mem _ _)]
    exact P.mem_part (Finset.mem_univ x)

private lemma orderedToFinpartition_finpartitionToOrdered {k : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin k))) :
    orderedToFinpartition (finpartitionToOrdered P) = P := by
  ext I
  change I ∈ Finset.univ.image (orderedBlock (finpartitionToOrdered P)) ↔ I ∈ P.parts
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, rfl⟩
    have hblk : orderedBlock (finpartitionToOrdered P) m =
        P.part ((blockMaxima P).orderEmbOfFin (card_blockMaxima P) m) := by
      apply Finset.coe_injective
      rw [coe_orderedBlock]
      exact Finset.range_orderEmbOfFin _ rfl
    rw [hblk]
    exact P.part_mem.2 (Finset.mem_univ _)
  · intro hI
    let mx := I.max' (P.nonempty_of_mem_parts hI)
    have hmx : mx ∈ blockMaxima P := (mem_blockMaxima_iff P).2 ⟨⟨I, hI⟩, rfl⟩
    have hmx_range : mx ∈ Set.range ((blockMaxima P).orderEmbOfFin (card_blockMaxima P)) := by
      rw [Finset.range_orderEmbOfFin]; exact hmx
    rcases hmx_range with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    apply Finset.coe_injective
    have hcoe : (orderedBlock (finpartitionToOrdered P) m : Set (Fin k)) =
        Set.range ((finpartitionToOrdered P).emb m) := coe_orderedBlock (finpartitionToOrdered P) m
    rw [hcoe]
    change Set.range ((P.part ((blockMaxima P).orderEmbOfFin (card_blockMaxima P) m)).orderEmbOfFin
      rfl) = (I : Set (Fin k))
    rw [Finset.range_orderEmbOfFin, hm, P.part_eq_of_mem hI (Finset.max'_mem _ _)]

private lemma orderEmbOfFin_cast_eq {k : ℕ} (s t : Finset (Fin k)) (hst : s = t)
    {a b : ℕ} (ha : s.card = a) (hb : t.card = b) (hab : a = b) (r : Fin a) :
    (s.orderEmbOfFin ha) r = (t.orderEmbOfFin hb) (r.cast hab) := by
  subst hst
  subst hab
  rfl

private lemma finpartitionToOrdered_orderedToFinpartition {k : ℕ} (c : OrderedFinpartition k) :
    finpartitionToOrdered (orderedToFinpartition c) = c := by
  let P := orderedToFinpartition c
  have hlen : (finpartitionToOrdered P).length = c.length := by
    change (Finset.univ.image (orderedBlock c)).card = c.length
    rw [Finset.card_image_of_injective _ (orderedBlock_injective c),
      Finset.card_univ, Fintype.card_fin]
  have hlenP : P.parts.card = c.length := hlen
  let fmax : Fin c.length → Fin k :=
    fun m ↦ c.emb m ⟨c.partSize m - 1, Nat.sub_one_lt_of_lt (c.partSize_pos m)⟩
  have hfmax_mem : ∀ m : Fin c.length, fmax m ∈ blockMaxima P := by
    intro m
    have hmem : orderedBlock c m ∈ P.parts := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact (mem_blockMaxima_iff P).2 ⟨⟨orderedBlock c m, hmem⟩, max'_orderedBlock c m⟩
  have hcard_max : (blockMaxima P).card = c.length := (card_blockMaxima P).trans hlenP
  have horder_eq : fmax = (blockMaxima P).orderEmbOfFin hcard_max :=
    Finset.orderEmbOfFin_unique hcard_max hfmax_mem c.parts_strictMono
  have hpart_at : ∀ m : Fin P.parts.card,
      P.part ((blockMaxima P).orderEmbOfFin (card_blockMaxima P) m) =
        orderedBlock c (m.cast hlenP) := by
    intro m
    have hval : (blockMaxima P).orderEmbOfFin (card_blockMaxima P) m = fmax (m.cast hlenP) := by
      rw [horder_eq]
      exact orderEmbOfFin_cast_eq _ _ rfl (card_blockMaxima P) hcard_max hlenP m
    rw [hval]
    have hmem_parts : orderedBlock c (m.cast hlenP) ∈ P.parts :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hmem_blk : fmax (m.cast hlenP) ∈ orderedBlock c (m.cast hlenP) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact P.part_eq_of_mem hmem_parts hmem_blk
  apply OrderedFinpartition.ext hlen
  · refine Function.hfunext (by rw [hlen]) fun m₁ m₂ hmeq ↦ ?_
    have hm₂ : m₂ = m₁.cast hlen :=
      Fin.ext ((Fin.heq_ext_iff hlen).1 hmeq).symm
    subst hm₂
    change (P.part ((blockMaxima P).orderEmbOfFin (card_blockMaxima P) m₁)).card ≍
      c.partSize (m₁.cast hlenP)
    rw [hpart_at m₁, card_orderedBlock]
  · refine Function.hfunext (by rw [hlen]) fun m₁ m₂ hmeq ↦ ?_
    have hm₂ : m₂ = m₁.cast hlen :=
      Fin.ext ((Fin.heq_ext_iff hlen).1 hmeq).symm
    subst hm₂
    have hpart := hpart_at m₁
    have hsz : (finpartitionToOrdered P).partSize m₁ = c.partSize (m₁.cast hlen) := by
      change (P.part ((blockMaxima P).orderEmbOfFin (card_blockMaxima P) m₁)).card =
        c.partSize (m₁.cast hlenP)
      rw [hpart, card_orderedBlock]
    refine Function.hfunext (by rw [hsz]) fun r₁ r₂ hreq ↦ ?_
    have hr₂ : r₂ = r₁.cast hsz :=
      Fin.ext ((Fin.heq_ext_iff hsz).1 hreq).symm
    subst hr₂
    change ((P.part ((blockMaxima P).orderEmbOfFin (card_blockMaxima P) m₁)).orderEmbOfFin rfl)
      r₁ ≍ c.emb (m₁.cast hlenP) (r₁.cast hsz)
    apply heq_of_eq
    have hemb : c.emb (m₁.cast hlenP) =
        (orderedBlock c (m₁.cast hlenP)).orderEmbOfFin (card_orderedBlock c (m₁.cast hlenP)) :=
      Finset.orderEmbOfFin_unique (card_orderedBlock c (m₁.cast hlenP))
        (fun r ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r)) (c.emb_strictMono _)
    rw [hemb]
    exact orderEmbOfFin_cast_eq _ _ hpart rfl (card_orderedBlock c (m₁.cast hlenP)) hsz r₁

/-- Canonical equivalence between ordered finite partitions `OrderedFinpartition k` (ordered by
increasing block maxima) and unordered set partitions `Finpartition (Finset.univ : Finset (Fin k))`.
-/
def orderedFinpartitionEquivFinpartition (k : ℕ) :
    OrderedFinpartition k ≃ Finpartition (Finset.univ : Finset (Fin k)) where
  toFun := orderedToFinpartition
  invFun := finpartitionToOrdered
  left_inv := finpartitionToOrdered_orderedToFinpartition
  right_inv := orderedToFinpartition_finpartitionToOrdered

/-- `orderedFinpartitionEquivFinpartition` preserves the number of blocks. -/
@[simp, grind =]
theorem card_parts_orderedFinpartitionEquivFinpartition {k : ℕ} (c : OrderedFinpartition k) :
    (orderedFinpartitionEquivFinpartition k c).parts.card = c.length := by
  change (Finset.univ.image (orderedBlock c)).card = c.length
  rw [Finset.card_image_of_injective _ (orderedBlock_injective c), Finset.card_univ,
    Fintype.card_fin]

/-- `orderedFinpartitionEquivFinpartition` preserves products of any block-cardinality weight. -/
theorem prod_partSize_eq_prod_card_orderedFinpartitionEquivFinpartition {k : ℕ}
    {M : Type*} [CommMonoid M] (f : ℕ → M) (c : OrderedFinpartition k) :
    ∏ i : Fin c.length, f (c.partSize i) =
      ∏ I ∈ (orderedFinpartitionEquivFinpartition k c).parts, f I.card := by
  change ∏ i : Fin c.length, f (c.partSize i) =
    ∏ I ∈ Finset.univ.image (orderedBlock c), f I.card
  rw [Finset.prod_image (fun m₁ _ m₂ _ h ↦ orderedBlock_injective c h)]
  exact Finset.prod_congr rfl fun m _ ↦ by rw [card_orderedBlock]

end OrderedEquiv

/-! ### Weighted set-partition block-containing-zero recurrence -/

section WeightedFinpartition

/-- Equivalence between `Finpartition s` and `Finpartition (Finset.univ : Finset (Fin k))`
whenever `s.card = k`. -/
private noncomputable def finpartitionEquivFin {α : Type*} [DecidableEq α] {s : Finset α} {k : ℕ}
    (hs : s.card = k) : Finpartition s ≃ Finpartition (Finset.univ : Finset (Fin k)) := by
  let e : ↥s ≃ Fin k := s.equivFinOfCardEq hs
  refine
    { toFun := fun P ↦
        Finpartition.ofExistsUnique
          (P.parts.image fun I ↦ Finset.univ.filter fun i : Fin k ↦ (e.symm i).val ∈ I)
          (fun _ _ ↦ Finset.subset_univ _)
          (fun i _ ↦ by
            obtain ⟨J, ⟨hJ, hxJ⟩, huniq⟩ := P.existsUnique_mem (e.symm i).property
            refine ⟨Finset.univ.filter fun j ↦ (e.symm j).val ∈ J,
              ⟨Finset.mem_image_of_mem _ hJ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxJ⟩⟩, ?_⟩
            rintro B ⟨hB, hiB⟩
            rcases Finset.mem_image.1 hB with ⟨J', hJ', rfl⟩
            have hmem : (e.symm i).val ∈ J' := (Finset.mem_filter.1 hiB).2
            rw [huniq J' ⟨hJ', hmem⟩])
          (fun h ↦ by
            rcases Finset.mem_image.1 h with ⟨J, hJ, hJ0⟩
            obtain ⟨x, hxJ⟩ := P.nonempty_of_mem_parts hJ
            have hx_s : x ∈ s := P.le hJ hxJ
            have : e ⟨x, hx_s⟩ ∈ Finset.univ.filter fun j : Fin k ↦ (e.symm j).val ∈ J := by
              simp [hxJ]
            rw [hJ0] at this
            exact Finset.notMem_empty _ this)
      invFun := fun Q ↦
        Finpartition.ofExistsUnique
          (Q.parts.image fun B ↦ B.image fun i ↦ (e.symm i).val)
          (fun J hJ ↦ by
            rcases Finset.mem_image.1 hJ with ⟨B, -, rfl⟩
            intro x hx
            rcases Finset.mem_image.1 hx with ⟨i, -, rfl⟩
            exact (e.symm i).property)
          (fun x hx ↦ by
            obtain ⟨B, ⟨hB, hiB⟩, huniq⟩ := Q.existsUnique_mem (Finset.mem_univ (e ⟨x, hx⟩))
            refine ⟨B.image fun i ↦ (e.symm i).val,
              ⟨Finset.mem_image_of_mem _ hB,
                Finset.mem_image.2 ⟨e ⟨x, hx⟩, hiB, by simp⟩⟩, ?_⟩
            rintro J ⟨hJ, hxJ⟩
            rcases Finset.mem_image.1 hJ with ⟨B', hB', rfl⟩
            rcases Finset.mem_image.1 hxJ with ⟨i', hi', hEq⟩
            have hi'_eq : i' = e ⟨x, hx⟩ := by
              apply e.symm.injective
              ext
              simpa using hEq
            rw [huniq B' ⟨hB', hi'_eq ▸ hi'⟩])
          (fun h ↦ by
            rcases Finset.mem_image.1 h with ⟨B, hB, hB0⟩
            obtain ⟨i, hiB⟩ := Q.nonempty_of_mem_parts hB
            have : (e.symm i).val ∈ B.image fun j ↦ (e.symm j).val := Finset.mem_image_of_mem _ hiB
            rw [hB0] at this
            exact Finset.notMem_empty _ this)
      left_inv := fun P ↦ by
        ext J
        change J ∈ (P.parts.image fun I ↦ Finset.univ.filter fun i : Fin k ↦
          (e.symm i).val ∈ I).image
          (fun B ↦ B.image fun i ↦ (e.symm i).val) ↔ J ∈ P.parts
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨I, hI, rfl⟩, rfl⟩
          convert hI using 1
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi,
            fun hxI ↦ ⟨e ⟨x, P.le hI hxI⟩, by simpa using hxI, by simp⟩⟩
        · intro hJ
          refine ⟨Finset.univ.filter fun i : Fin k ↦ (e.symm i).val ∈ J, ⟨J, hJ, rfl⟩, ?_⟩
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi,
            fun hxJ ↦ ⟨e ⟨x, P.le hJ hxJ⟩, by simpa using hxJ, by simp⟩⟩
      right_inv := fun Q ↦ by
        ext B
        change B ∈ (Q.parts.image fun C ↦ C.image fun i ↦ (e.symm i).val).image
          (fun I ↦ Finset.univ.filter fun i : Fin k ↦ (e.symm i).val ∈ I) ↔ B ∈ Q.parts
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
          convert hC using 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨j, hj, hji⟩
            have : j = i := e.symm.injective (Subtype.ext hji)
            exact this ▸ hj
          · intro hiC
            exact ⟨i, hiC, rfl⟩
        · intro hB
          refine ⟨B.image fun i ↦ (e.symm i).val, ⟨B, hB, rfl⟩, ?_⟩
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨j, hj, hji⟩
            have : j = i := e.symm.injective (Subtype.ext hji)
            exact this ▸ hj
          · intro hiB
            exact ⟨i, hiB, rfl⟩ }

private lemma prod_card_finpartitionEquivFin {α : Type*} [DecidableEq α] {s : Finset α} {k : ℕ}
    (hs : s.card = k) {M : Type*} [CommMonoid M] (w : ℕ → M) (P : Finpartition s) :
    ∏ B ∈ (finpartitionEquivFin hs P).parts, w B.card = ∏ I ∈ P.parts, w I.card := by
  let e : ↥s ≃ Fin k := s.equivFinOfCardEq hs
  change ∏ B ∈ P.parts.image (fun I ↦ Finset.univ.filter fun i : Fin k ↦ (e.symm i).val ∈ I),
    w B.card = ∏ I ∈ P.parts, w I.card
  rw [Finset.prod_image]
  · refine Finset.prod_congr rfl fun I hI ↦ congrArg w ?_
    refine Finset.card_bij (fun i _ ↦ (e.symm i).val) (fun i hi ↦ (Finset.mem_filter.1 hi).2)
      (fun i₁ _ i₂ _ h ↦ e.symm.injective (Subtype.ext h))
      (fun x hx ↦ ⟨e ⟨x, P.le hI hx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hx⟩,
        by simp⟩)
  · intro I₁ hI₁ I₂ hI₂ hEq
    dsimp only at hEq
    ext x
    constructor
    · intro hx
      have hmem : e ⟨x, P.le hI₁ hx⟩ ∈
          Finset.univ.filter fun i : Fin k ↦ (e.symm i).val ∈ I₁ :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hx⟩
      rw [hEq] at hmem
      simpa using (Finset.mem_filter.1 hmem).2
    · intro hx
      have hmem : e ⟨x, P.le hI₂ hx⟩ ∈
          Finset.univ.filter fun i : Fin k ↦ (e.symm i).val ∈ I₂ :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hx⟩
      rw [← hEq] at hmem
      simpa using (Finset.mem_filter.1 hmem).2

/-- For any finite set `s` of cardinality `k` and any block-cardinality weight `w : ℕ → R`, the
weighted partition sum over `Finpartition s` depends only on `k`. -/
theorem sum_finpartition_prod_card_eq_univ {α : Type*} [DecidableEq α] {s : Finset α} {k : ℕ}
    (hs : s.card = k) {R : Type*} [CommSemiring R] (w : ℕ → R) :
    ∑ P : Finpartition s, ∏ I ∈ P.parts, w I.card =
      ∑ P : Finpartition (Finset.univ : Finset (Fin k)), ∏ I ∈ P.parts, w I.card := by
  refine Fintype.sum_equiv (finpartitionEquivFin hs) _ _ fun P ↦ ?_
  exact (prod_card_finpartitionEquivFin hs w P).symm

/-- Extend a partition `Q` of `s \ B` (where `a ∉ s` and `B ⊆ s`) by adding `insert a B` as a new
block. -/
private def extendByBlock {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (ha : a ∉ s)
    {B : Finset α} (hB : B ⊆ s) (Q : Finpartition (s \ B)) : Finpartition (insert a s) :=
  Finpartition.ofExistsUnique
    (insert (insert a B) Q.parts)
    (fun I hI ↦ by
      rcases Finset.mem_insert.1 hI with rfl | hIQ
      · exact Finset.insert_subset_insert a hB
      · exact (Q.le hIQ).trans (Finset.sdiff_subset.trans (Finset.subset_insert a s)))
    (fun x hx ↦ by
      by_cases hxB : x ∈ insert a B
      · refine ⟨insert a B, ⟨Finset.mem_insert_self _ _, hxB⟩, ?_⟩
        rintro I ⟨hI, hxI⟩
        rcases Finset.mem_insert.1 hI with rfl | hIQ
        · rfl
        · exfalso
          have hx_sdiff := Q.le hIQ hxI
          rcases Finset.mem_insert.1 hxB with rfl | hxB'
          · exact ha (Finset.mem_sdiff.1 hx_sdiff).1
          · exact (Finset.mem_sdiff.1 hx_sdiff).2 hxB'
      · have hx_sdiff : x ∈ s \ B := by
          rcases Finset.mem_insert.1 hx with hxa | hxs
          · exact absurd (hxa ▸ Finset.mem_insert_self a B) hxB
          · exact Finset.mem_sdiff.2 ⟨hxs, fun h ↦ hxB (Finset.mem_insert_of_mem h)⟩
        obtain ⟨J, ⟨hJ, hxJ⟩, huniq⟩ := Q.existsUnique_mem hx_sdiff
        refine ⟨J, ⟨Finset.mem_insert_of_mem hJ, hxJ⟩, ?_⟩
        rintro I ⟨hI, hxI⟩
        rcases Finset.mem_insert.1 hI with rfl | hIQ
        · exact absurd hxI hxB
        · exact huniq I ⟨hIQ, hxI⟩)
    (fun h ↦ by
      rcases Finset.mem_insert.1 h with h0 | hQ0
      · exact (Finset.insert_nonempty a B).ne_empty h0.symm
      · exact Q.ne_empty hQ0 rfl)

private lemma insert_notMem_sdiff_parts {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∉ s) {B : Finset α} (Q : Finpartition (s \ B)) :
    insert a B ∉ Q.parts := fun h ↦
  ha (Finset.mem_sdiff.1 (Q.le h (Finset.mem_insert_self a B))).1

private def eraseBlockPartsEquiv {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∉ s) :
    Finpartition (insert a s) ≃ Σ B : s.powerset, Finpartition (s \ B.val) where
  toFun P :=
    have ha_in : a ∈ insert a s := Finset.mem_insert_self a s
    have hsub : P.part a \ {a} ⊆ s := fun x hx ↦
      (Finset.mem_insert.1 (P.part_subset a (Finset.mem_sdiff.1 hx).1)).resolve_left
        (Finset.notMem_singleton.1 (Finset.mem_sdiff.1 hx).2)
    ⟨⟨P.part a \ {a}, Finset.mem_powerset.2 hsub⟩,
      Finpartition.ofExistsUnique
        (P.parts.erase (P.part a))
        (fun I hI ↦ by
          obtain ⟨hIne, hIP⟩ := Finset.mem_erase.1 hI
          intro x hxI
          have hxnot : x ∉ P.part a :=
            Finset.disjoint_left.1 (P.disjoint hIP (P.part_mem.2 ha_in) hIne) hxI
          exact Finset.mem_sdiff.2
            ⟨(Finset.mem_insert.1 (P.le hIP hxI)).resolve_left
                fun hxa ↦ hxnot (hxa ▸ P.mem_part ha_in),
              fun hx' ↦ hxnot (Finset.mem_sdiff.1 hx').1⟩)
        (fun x hx ↦ by
          obtain ⟨hxs, hxnot⟩ := Finset.mem_sdiff.1 hx
          have hxnotP : x ∉ P.part a := fun hxP ↦
            hxnot (Finset.mem_sdiff.2 ⟨hxP, fun hxa ↦ ha (Finset.mem_singleton.1 hxa ▸ hxs)⟩)
          obtain ⟨I, ⟨hIP, hxI⟩, huniq⟩ := P.existsUnique_mem (Finset.mem_insert_of_mem hxs)
          have hIne : I ≠ P.part a := fun hEq ↦ hxnotP (hEq ▸ hxI)
          refine ⟨I, ⟨Finset.mem_erase.2 ⟨hIne, hIP⟩, hxI⟩, ?_⟩
          rintro J ⟨hJ, hxJ⟩
          exact huniq J ⟨Finset.mem_of_mem_erase hJ, hxJ⟩)
        (fun h ↦ P.ne_empty (Finset.mem_of_mem_erase h) rfl)⟩
  invFun q := extendByBlock ha (Finset.mem_powerset.1 q.1.property) q.2
  left_inv P := by
    ext I
    have ha_in : a ∈ insert a s := Finset.mem_insert_self a s
    have hPa_eq : insert a (P.part a \ {a}) = P.part a := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨by rintro (rfl | ⟨hx, _⟩); exacts [P.mem_part ha_in, hx],
        fun hx ↦ if h : x = a then Or.inl h else Or.inr ⟨hx, h⟩⟩
    change I ∈ insert (insert a (P.part a \ {a})) (P.parts.erase (P.part a)) ↔ I ∈ P.parts
    rw [hPa_eq, Finset.insert_erase (P.part_mem.2 ha_in)]
  right_inv := by
    rintro ⟨⟨B, hB⟩, Q⟩
    have hBs : B ⊆ s := Finset.mem_powerset.1 hB
    have hPa : (extendByBlock ha hBs Q).part a = insert a B :=
      Finpartition.part_eq_of_mem _ (Finset.mem_insert_self _ _) (Finset.mem_insert_self a B)
    have hB_eq : (extendByBlock ha hBs Q).part a \ {a} = B := by
      rw [hPa]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hxa⟩ ↦ hx.resolve_left hxa,
        fun hxB ↦ ⟨Or.inr hxB, fun hxa ↦ ha (hxa ▸ hBs hxB)⟩⟩
    refine Sigma.ext (Subtype.ext hB_eq) ?_
    have hparts : ((extendByBlock ha hBs Q).parts.erase ((extendByBlock ha hBs Q).part a)) =
        Q.parts := by
      rw [hPa]
      change (insert (insert a B) Q.parts).erase (insert a B) = Q.parts
      exact Finset.erase_insert (insert_notMem_sdiff_parts ha Q)
    have hcast : ∀ (t₁ t₂ : Finset α) (ht : t₁ = t₂) (P₁ : Finpartition t₁) (P₂ : Finpartition t₂),
        P₁.parts = P₂.parts → P₁ ≍ P₂ := by
      rintro t _ rfl P₁ P₂ hp
      exact heq_of_eq (Finpartition.ext hp)
    exact hcast _ _ (congrArg (s \ ·) hB_eq) _ Q hparts

private lemma sum_finpartition_prod_card_insert {α : Type*} [DecidableEq α] {R : Type*}
    [CommSemiring R] (w : ℕ → R) {s : Finset α} {a : α} (ha : a ∉ s) :
    ∑ P : Finpartition (insert a s), (∏ I ∈ P.parts, w I.card) =
      ∑ B ∈ s.powerset, w (B.card + 1) *
        ∑ Q : Finpartition (s \ B), ∏ J ∈ Q.parts, w J.card := by
  have h1 :
      ∑ P : Finpartition (insert a s), (∏ I ∈ P.parts, w I.card) =
        ∑ q : Σ B : s.powerset, Finpartition (s \ B.val),
          ∏ I ∈ ((eraseBlockPartsEquiv ha).symm q).parts, w I.card :=
    (Equiv.sum_comp (eraseBlockPartsEquiv ha).symm
      (fun P : Finpartition (insert a s) ↦ ∏ I ∈ P.parts, w I.card)).symm
  rw [h1, Fintype.sum_sigma]
  rw [← Finset.sum_coe_sort s.powerset
    (fun B ↦ w (B.card + 1) * ∑ Q : Finpartition (s \ B), ∏ J ∈ Q.parts, w J.card)]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hBs : B.val ⊆ s := Finset.mem_powerset.1 B.property
  have haB : a ∉ B.val := fun h ↦ ha (hBs h)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  change ∏ I ∈ insert (insert a B.val) Q.parts, w I.card = _
  rw [Finset.prod_insert (insert_notMem_sdiff_parts ha Q), Finset.card_insert_of_notMem haB]

/-- Block-containing-zero binomial recurrence for any block-cardinality weighted sum over
`Finpartition (Finset.univ : Finset (Fin (n + 1)))`. -/
theorem sum_finpartition_prod_card_succ {R : Type*} [CommSemiring R] (w : ℕ → R) (n : ℕ) :
    ∑ P : Finpartition (Finset.univ : Finset (Fin (n + 1))), (∏ I ∈ P.parts, w I.card) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : R) * w (i + 1) *
        ∑ Q : Finpartition (Finset.univ : Finset (Fin (n - i))), ∏ J ∈ Q.parts, w J.card := by
  let s : Finset (Fin (n + 1)) := Finset.univ.erase 0
  have h0 : (0 : Fin (n + 1)) ∉ s := Finset.notMem_erase 0 _
  have hs_ins : insert (0 : Fin (n + 1)) s = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ 0)
  have hs_card : s.card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    omega
  have hcopy :
      ∑ P : Finpartition (Finset.univ : Finset (Fin (n + 1))), (∏ I ∈ P.parts, w I.card) =
        ∑ P : Finpartition (insert (0 : Fin (n + 1)) s), ∏ I ∈ P.parts, w I.card := by
    rw [hs_ins]
  rw [hcopy, sum_finpartition_prod_card_insert w h0]
  have hterm : ∀ B ∈ s.powerset,
      w (B.card + 1) * ∑ Q : Finpartition (s \ B), (∏ J ∈ Q.parts, w J.card) =
        w (B.card + 1) *
          ∑ Q : Finpartition (Finset.univ : Finset (Fin (n - B.card))),
            ∏ J ∈ Q.parts, w J.card := by
    intro B hB
    have hBs : B ⊆ s := Finset.mem_powerset.1 hB
    have hcard_sdiff : (s \ B).card = n - B.card := by
      rw [Finset.card_sdiff_of_subset hBs, hs_card]
    rw [sum_finpartition_prod_card_eq_univ hcard_sdiff w]
  rw [Finset.sum_congr rfl hterm, Finset.sum_powerset_apply_card (f := fun i ↦
    w (i + 1) * ∑ Q : Finpartition (Finset.univ : Finset (Fin (n - i))),
      ∏ J ∈ Q.parts, w J.card), hs_card]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nsmul_eq_mul, mul_assoc]

end WeightedFinpartition

/-! ### Definition and recurrence of the Schröder fourth-problem sequence -/

/-- The Schröder fourth-problem sequence `M_k` (OEIS A000311), counting total partitions
(equivalently, leaf-labelled rooted phylogenetic trees without unary internal nodes) of a
`k`-element set. We have `M_0 = M_1 = 1` and, for `k ≥ 2`,
`M_k = ∑_{P ∈ Π_k, |P| ≥ 2} ∏_{I ∈ P} M_{|I|}`. -/
@[expose] public def schroderFourth : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 =>
    ∑ i : Fin (n + 1),
      (n + 1).choose i.val * schroderFourth (i.val + 1) *
        (if n + 1 - i.val ≤ 1 then 1 else 2 * schroderFourth (n + 1 - i.val))
termination_by k => k
decreasing_by all_goals omega

/-- The total partition sum `T_k = ∑_{P ∈ Π_k} ∏_{I ∈ P} M_{|I|}` associated with
`schroderFourth`, satisfying `T_0 = 1`, `T_1 = 1`, and `T_k = 2 * M_k` for `k ≥ 2`. -/
@[expose] public def schroderFourthTotal : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => 2 * schroderFourth (k + 2)

@[simp, grind =]
theorem schroderFourth_zero : schroderFourth 0 = 1 := by
  rw [schroderFourth]

@[simp, grind =]
theorem schroderFourth_one : schroderFourth 1 = 1 := by
  rw [schroderFourth]

@[simp, grind =]
theorem schroderFourthTotal_zero : schroderFourthTotal 0 = 1 := rfl

@[simp, grind =]
theorem schroderFourthTotal_one : schroderFourthTotal 1 = 1 := rfl

@[simp, grind =]
theorem schroderFourthTotal_add_two (k : ℕ) :
    schroderFourthTotal (k + 2) = 2 * schroderFourth (k + 2) := rfl

/-- For `2 ≤ k`, `schroderFourthTotal k = 2 * schroderFourth k`. -/
theorem schroderFourthTotal_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    schroderFourthTotal k = 2 * schroderFourth k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

private lemma ite_eq_schroderFourthTotal (m : ℕ) :
    (if m ≤ 1 then 1 else 2 * schroderFourth m) = schroderFourthTotal m := by
  match m with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    have hnot : ¬ (k + 2 ≤ 1) := by omega
    simp [hnot, schroderFourthTotal]

/-- Fast binomial recurrence for `schroderFourth (n + 2)` (equivalently `n + 1 ≥ 2`). -/
theorem schroderFourth_add_two (n : ℕ) :
    schroderFourth (n + 2) =
      ∑ i ∈ Finset.range (n + 1),
        (n + 1).choose i * schroderFourth (i + 1) * schroderFourthTotal (n + 1 - i) := by
  rw [schroderFourth, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ite_eq_schroderFourthTotal]

/-- Fast binomial recurrence for `schroderFourth (n + 1)` when `1 ≤ n`. -/
theorem schroderFourth_succ {n : ℕ} (hn : 1 ≤ n) :
    schroderFourth (n + 1) =
      ∑ i ∈ Finset.range n,
        n.choose i * schroderFourth (i + 1) * schroderFourthTotal (n - i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact schroderFourth_add_two m

/-- Full binomial convolution recurrence for `schroderFourthTotal (n + 1)` for all `n : ℕ`. -/
theorem schroderFourthTotal_succ (n : ℕ) :
    schroderFourthTotal (n + 1) =
      ∑ i ∈ Finset.range (n + 1),
        n.choose i * schroderFourth (i + 1) * schroderFourthTotal (n - i) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, schroderFourthTotal_zero,
      one_mul, mul_one, ← schroderFourth_add_two m, schroderFourthTotal_add_two m, two_mul]

/-! ### Partition characterizations of `schroderFourth` and `schroderFourthTotal` -/

/-- Total partition sum identity: for every `k : ℕ`, `schroderFourthTotal k` equals the sum of
`∏ I ∈ P.parts, schroderFourth I.card` over all `P : Finpartition (Finset.univ : Finset (Fin k))`.
-/
theorem schroderFourthTotal_eq_sum_finpartition (k : ℕ) :
    schroderFourthTotal k =
      ∑ P : Finpartition (Finset.univ : Finset (Fin k)), ∏ I ∈ P.parts, schroderFourth I.card := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      have hempty : (Finset.univ : Finset (Fin 0)) = ⊥ := rfl
      have : Unique (Finpartition (Finset.univ : Finset (Fin 0))) := by
        rw [hempty]; infer_instance
      rw [Fintype.sum_unique]
      have hparts : (default : Finpartition (Finset.univ : Finset (Fin 0))).parts = ∅ :=
        Finpartition.parts_eq_empty_iff.2 hempty
      simp [hparts]
    | succ n =>
      rw [schroderFourthTotal_succ, sum_finpartition_prod_card_succ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_id, ih (n - i) (by omega)]

/-- For `k ≥ 2`, `schroderFourth k` equals the sum of `∏ I ∈ P.parts, schroderFourth I.card` over
all unordered set partitions of `Fin k` with at least two blocks. -/
theorem schroderFourth_eq_sum_finpartition {k : ℕ} (hk : 2 ≤ k) :
    schroderFourth k =
      ∑ P ∈ Finset.univ.filter
          (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ 2 ≤ P.parts.card),
        ∏ I ∈ P.parts, schroderFourth I.card := by
  have huniv_ne : (Finset.univ : Finset (Fin k)) ≠ ⊥ := by
    rw [Finset.bot_eq_empty, Finset.ne_empty_iff_nonempty]
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Ptop : Finpartition (Finset.univ : Finset (Fin k)) := Finpartition.indiscrete huniv_ne
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin k))))
    (fun P ↦ 2 ≤ P.parts.card)
    (fun P ↦ ∏ I ∈ P.parts, schroderFourth I.card)
  have hlt2 : Finset.univ.filter
      (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ ¬ 2 ≤ P.parts.card) = {Ptop} := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hnot
      have hpos : 0 < P.parts.card := Finset.card_pos.2 (P.parts_nonempty huniv_ne)
      have hcard1 : P.parts.card = 1 := by omega
      obtain ⟨I, hI⟩ := Finset.card_eq_one.1 hcard1
      have hI_eq : I = Finset.univ := by
        have hsup := P.sup_parts
        rw [hI, Finset.sup_singleton] at hsup
        exact hsup
      ext J
      simp [Ptop, hI, hI_eq]
    · rintro rfl
      simp [Ptop]
  have htop_prod : ∏ I ∈ Ptop.parts, schroderFourth I.card = schroderFourth k := by
    simp [Ptop]
  have htot := schroderFourthTotal_eq_sum_finpartition k
  rw [schroderFourthTotal_of_two_le hk] at htot
  rw [hlt2, Finset.sum_singleton, htop_prod, ← htot] at hsplit
  omega

/-- For `k ≥ 2`, `schroderFourth k` equals the sum of `∏ i, schroderFourth (c.partSize i)` over
all `OrderedFinpartition k` with at least two blocks. -/
theorem schroderFourth_eq_sum_orderedFinpartition {k : ℕ} (hk : 2 ≤ k) :
    schroderFourth k =
      ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition k ↦ 2 ≤ c.length),
        ∏ i : Fin c.length, schroderFourth (c.partSize i) := by
  rw [schroderFourth_eq_sum_finpartition hk]
  refine (Finset.sum_bij (fun c _ ↦ orderedFinpartitionEquivFinpartition k c) ?_ ?_ ?_ ?_).symm
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨Finset.mem_univ _, by simpa using hc.2⟩
  · intro c₁ _ c₂ _ h
    exact (orderedFinpartitionEquivFinpartition k).injective h
  · intro P hP
    rw [Finset.mem_filter] at hP
    refine ⟨(orderedFinpartitionEquivFinpartition k).symm P, ?_,
      (orderedFinpartitionEquivFinpartition k).apply_symm_apply P⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcard := card_parts_orderedFinpartitionEquivFinpartition
      ((orderedFinpartitionEquivFinpartition k).symm P)
    rw [(orderedFinpartitionEquivFinpartition k).apply_symm_apply] at hcard
    omega
  · intro c _
    exact prod_partSize_eq_prod_card_orderedFinpartitionEquivFinpartition schroderFourth c

/-- Block-count stratified formula: for `k ≥ 2`, `schroderFourth k` sums over block counts
`j ∈ Finset.Icc 2 k` and `j`-block partitions of `Fin k`. -/
theorem schroderFourth_eq_sum_Icc_finpartition {k : ℕ} (hk : 2 ≤ k) :
    schroderFourth k =
      ∑ j ∈ Finset.Icc 2 k,
        ∑ P ∈ Finset.univ.filter
            (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ P.parts.card = j),
          ∏ I ∈ P.parts, schroderFourth I.card := by
  rw [schroderFourth_eq_sum_finpartition hk]
  have hmaps : ∀ P ∈ Finset.univ.filter
      (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ 2 ≤ P.parts.card),
      P.parts.card ∈ Finset.Icc 2 k := by
    intro P hP
    rw [Finset.mem_filter] at hP
    refine Finset.mem_Icc.2 ⟨hP.2, ?_⟩
    simpa using P.card_parts_le_card
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  congr 1
  ext P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

/-- Shape-grouped formula: for `k ≥ 2`, `schroderFourth k` equals the sum over integer partitions
`μ : Nat.Partition k` with `2 ≤ μ.parts.card` of the count of set partitions of `Fin k` of shape
`μ` times `(μ.parts.map schroderFourth).prod`. -/
theorem schroderFourth_eq_sum_partition {k : ℕ} (hk : 2 ≤ k) :
    schroderFourth k =
      ∑ μ ∈ Finset.univ.filter (fun μ : Nat.Partition k ↦ 2 ≤ μ.parts.card),
        (Finset.univ.filter
          (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦
            P.shape.parts = μ.parts)).card *
          (μ.parts.map schroderFourth).prod := by
  rw [schroderFourth_eq_sum_finpartition hk]
  let toPart : Finpartition (Finset.univ : Finset (Fin k)) → Nat.Partition k := fun P ↦
    { parts := P.shape.parts
      parts_pos := P.shape.parts_pos
      parts_sum := P.shape.parts_sum.trans (by simp) }
  have hmaps : ∀ P ∈ Finset.univ.filter
      (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ 2 ≤ P.parts.card),
      toPart P ∈ Finset.univ.filter (fun μ : Nat.Partition k ↦ 2 ≤ μ.parts.card) := by
    intro P hP
    rw [Finset.mem_filter] at hP ⊢
    exact ⟨Finset.mem_univ _, by simpa [toPart] using hP.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [Finset.mem_filter] at hμ
  have hfilt :
      Finset.filter (fun x ↦ toPart x = μ)
        (Finset.filter (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ 2 ≤ P.parts.card)
          Finset.univ) =
      Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ P.shape.parts = μ.parts) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hEq⟩
      exact congrArg Nat.Partition.parts hEq
    · intro hEq
      have hcard : 2 ≤ P.parts.card := by
        rw [← P.card_shape_parts, hEq]
        exact hμ.2
      exact ⟨hcard, Nat.Partition.ext hEq⟩
  rw [hfilt]
  calc
    ∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ P.shape.parts = μ.parts),
        ∏ I ∈ P.parts, schroderFourth I.card
        = ∑ P ∈ Finset.univ.filter
            (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ P.shape.parts = μ.parts),
            (μ.parts.map schroderFourth).prod := by
          refine Finset.sum_congr rfl fun P hP ↦ ?_
          rw [Finset.mem_filter] at hP
          rw [P.prod_card_parts_eq_prod_shape, hP.2]
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-- Block-count stratified shape-grouped formula for `schroderFourth k` (`2 ≤ k`). -/
theorem schroderFourth_eq_sum_Icc_partition {k : ℕ} (hk : 2 ≤ k) :
    schroderFourth k =
      ∑ j ∈ Finset.Icc 2 k,
        ∑ μ ∈ Finset.univ.filter (fun μ : Nat.Partition k ↦ μ.parts.card = j),
          (Finset.univ.filter
            (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦
              P.shape.parts = μ.parts)).card *
            (μ.parts.map schroderFourth).prod := by
  rw [schroderFourth_eq_sum_partition hk]
  have hmaps : ∀ μ ∈ Finset.univ.filter (fun μ : Nat.Partition k ↦ 2 ≤ μ.parts.card),
      μ.parts.card ∈ Finset.Icc 2 k := by
    intro μ hμ
    rw [Finset.mem_filter] at hμ
    refine Finset.mem_Icc.2 ⟨hμ.2, ?_⟩
    calc
      μ.parts.card = (μ.parts.map fun _ ↦ 1).sum := by simp
      _ ≤ (μ.parts.map id).sum :=
        Multiset.sum_map_le_sum_map (fun _ ↦ 1) id fun a ha ↦ μ.parts_pos ha
      _ = k := by simpa using μ.parts_sum
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  congr 1
  ext μ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

/-! ### Exact initial values `M_0` through `M_10` -/

/-- `schroderFourth 2 = 1`. -/
@[simp, grind =]
theorem schroderFourth_two : schroderFourth 2 = 1 := by
  rw [schroderFourth_add_two 0]
  norm_num

/-- `schroderFourth 3 = 4`. -/
@[simp, grind =]
theorem schroderFourth_three : schroderFourth 3 = 4 := by
  rw [schroderFourth_add_two 1, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- `schroderFourth 4 = 26`. -/
@[simp, grind =]
theorem schroderFourth_four : schroderFourth 4 = 26 := by
  rw [schroderFourth_add_two 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [schroderFourth_two, schroderFourth_three]

/-- `schroderFourth 5 = 236`. -/
@[simp, grind =]
theorem schroderFourth_five : schroderFourth 5 = 236 := by
  rw [schroderFourth_add_two 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [schroderFourth_two, schroderFourth_three, schroderFourth_four, Nat.choose]

/-- `schroderFourth 6 = 2752`. -/
@[simp, grind =]
theorem schroderFourth_six : schroderFourth 6 = 2752 := by
  rw [schroderFourth_add_two 4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [schroderFourth_two, schroderFourth_three, schroderFourth_four, schroderFourth_five,
    Nat.choose]

/-- `schroderFourth 7 = 39208`. -/
@[simp, grind =]
theorem schroderFourth_seven : schroderFourth 7 = 39208 := by
  rw [schroderFourth_add_two 5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [schroderFourth_two, schroderFourth_three, schroderFourth_four, schroderFourth_five,
    schroderFourth_six, Nat.choose]

/-- `schroderFourth 8 = 660032`. -/
@[simp, grind =]
theorem schroderFourth_eight : schroderFourth 8 = 660032 := by
  rw [schroderFourth_add_two 6]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [schroderFourth_two, schroderFourth_three, schroderFourth_four, schroderFourth_five,
    schroderFourth_six, schroderFourth_seven, Nat.choose]

/-- `schroderFourth 9 = 12818912`. -/
@[simp, grind =]
theorem schroderFourth_nine : schroderFourth 9 = 12818912 := by
  rw [schroderFourth_add_two 7]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [schroderFourth_two, schroderFourth_three, schroderFourth_four, schroderFourth_five,
    schroderFourth_six, schroderFourth_seven, schroderFourth_eight, Nat.choose]

/-- `schroderFourth 10 = 282137824`. -/
@[simp, grind =]
theorem schroderFourth_ten : schroderFourth 10 = 282137824 := by
  rw [schroderFourth_add_two 8]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [schroderFourth_two, schroderFourth_three, schroderFourth_four, schroderFourth_five,
    schroderFourth_six, schroderFourth_seven, schroderFourth_eight, schroderFourth_nine,
    Nat.choose]

/-! ### Positivity, factorial-type lower bound, and monotonicity -/

/-- Every Schröder fourth-problem number is at least `1`. -/
theorem one_le_schroderFourth (k : ℕ) : 1 ≤ schroderFourth k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      rw [schroderFourth_add_two n]
      have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.succ_pos n)
      have hle := Finset.single_le_sum
        (f := fun i ↦ (n + 1).choose i * schroderFourth (i + 1) * schroderFourthTotal (n + 1 - i))
        (fun _ _ ↦ Nat.zero_le _) h0
      simp only [Nat.choose_zero_right, zero_add, schroderFourth_one, mul_one, one_mul,
        Nat.sub_zero] at hle
      have hT : 1 ≤ schroderFourthTotal (n + 1) := by
        cases n with
        | zero => simp
        | succ m =>
          rw [schroderFourthTotal_add_two m]
          have := ih (m + 2) (by omega)
          omega
      exact hT.trans hle

/-- Every Schröder fourth-problem number is strictly positive. -/
theorem schroderFourth_pos (k : ℕ) : 0 < schroderFourth k :=
  one_le_schroderFourth k

/-- For `k ≥ 3`, the two-block partition `{{a}, univ.erase a}` of `Fin k`. -/
private def singletonComplementPartition {k : ℕ} (hk : 3 ≤ k) (a : Fin k) :
    Finpartition (Finset.univ : Finset (Fin k)) :=
  Finpartition.ofExistsUnique
    {{a}, Finset.univ.erase a}
    (fun _ _ ↦ Finset.subset_univ _)
    (fun x _ ↦ by
      by_cases hxa : x = a
      · subst hxa
        refine ⟨{x}, ⟨Finset.mem_insert_self _ _, Finset.mem_singleton_self x⟩, ?_⟩
        rintro I ⟨hI, hxI⟩
        rcases Finset.mem_insert.1 hI with rfl | hI'
        · rfl
        · rw [Finset.mem_singleton.1 hI'] at hxI
          exact absurd hxI (Finset.notMem_erase x _)
      · refine ⟨Finset.univ.erase a,
          ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            Finset.mem_erase.2 ⟨hxa, Finset.mem_univ x⟩⟩, ?_⟩
        rintro I ⟨hI, hxI⟩
        rcases Finset.mem_insert.1 hI with rfl | hI'
        · exact absurd (Finset.mem_singleton.1 hxI) hxa
        · exact Finset.mem_singleton.1 hI')
    (fun h ↦ by
      rcases Finset.mem_insert.1 h with h0 | h0
      · exact (Finset.singleton_nonempty a).ne_empty h0.symm
      · have hcard : (Finset.univ.erase a).card = k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
        rw [← Finset.mem_singleton.1 h0] at hcard
        simp at hcard
        omega)

private lemma singleton_ne_erase {k : ℕ} (hk : 3 ≤ k) (a : Fin k) :
    ({a} : Finset (Fin k)) ≠ Finset.univ.erase a := by
  intro h
  have hc := congrArg Finset.card h
  rw [Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin] at hc
  omega

private lemma card_parts_singletonComplementPartition {k : ℕ} (hk : 3 ≤ k) (a : Fin k) :
    (singletonComplementPartition hk a).parts.card = 2 := by
  change ({({a} : Finset (Fin k)), Finset.univ.erase a} : Finset (Finset (Fin k))).card = 2
  exact Finset.card_pair (singleton_ne_erase hk a)

private lemma singletonComplementPartition_injective {k : ℕ} (hk : 3 ≤ k) :
    Function.Injective (singletonComplementPartition hk) := by
  intro a b hab
  have hmem : ({a} : Finset (Fin k)) ∈ (singletonComplementPartition hk b).parts := by
    rw [← hab]
    exact Finset.mem_insert_self _ _
  change ({a} : Finset (Fin k)) ∈ ({({b} : Finset (Fin k)), Finset.univ.erase b} :
    Finset (Finset (Fin k))) at hmem
  rcases Finset.mem_insert.1 hmem with h | h
  · exact Finset.singleton_injective h
  · have hc := congrArg Finset.card (Finset.mem_singleton.1 h)
    rw [Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ b),
      Finset.card_univ, Fintype.card_fin] at hc
    omega

/-- Factorial-type lower bound: for every `k ≥ 3`, `k * M_{k - 1} ≤ M_k`, obtained by restricting
the partition sum to the `k` two-block partitions `{{a}, {a}ᶜ}` of `Fin k`. -/
theorem mul_schroderFourth_pred_le {k : ℕ} (hk : 3 ≤ k) :
    k * schroderFourth (k - 1) ≤ schroderFourth k := by
  let S : Finset (Finpartition (Finset.univ : Finset (Fin k))) :=
    Finset.univ.image (singletonComplementPartition hk)
  have hS_sub : S ⊆ Finset.univ.filter
      (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ 2 ≤ P.parts.card) := by
    intro P hP
    rcases Finset.mem_image.1 hP with ⟨a, -, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [card_parts_singletonComplementPartition]⟩
  calc
    k * schroderFourth (k - 1)
        = ∑ _a : Fin k, schroderFourth (k - 1) := by simp
    _ = ∑ a : Fin k, ∏ I ∈ (singletonComplementPartition hk a).parts, schroderFourth I.card := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          change _ = ∏ I ∈ ({({a} : Finset (Fin k)), Finset.univ.erase a} :
            Finset (Finset (Fin k))), schroderFourth I.card
          rw [Finset.prod_pair (singleton_ne_erase hk a), Finset.card_singleton,
            schroderFourth_one, one_mul, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_univ, Fintype.card_fin]
    _ = ∑ P ∈ S, ∏ I ∈ P.parts, schroderFourth I.card := by
          rw [Finset.sum_image fun a₁ _ a₂ _ h ↦ singletonComplementPartition_injective hk h]
    _ ≤ ∑ P ∈ Finset.univ.filter
          (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ 2 ≤ P.parts.card),
          ∏ I ∈ P.parts, schroderFourth I.card :=
        Finset.sum_le_sum_of_subset hS_sub
    _ = schroderFourth k := (schroderFourth_eq_sum_finpartition (by omega)).symm

/-- The Schröder fourth-problem sequence `k ↦ schroderFourth k` is monotone nondecreasing. -/
theorem monotone_schroderFourth : Monotone schroderFourth := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  match k with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    have hmul : (n + 3) * schroderFourth (n + 2) ≤ schroderFourth (n + 3) :=
      mul_schroderFourth_pred_le (k := n + 3) (by omega)
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans hmul

/-! ### Real-cast counterparts -/

/-- Real-cast positivity: `0 < (schroderFourth k : ℝ)` for every `k : ℕ`. -/
theorem schroderFourth_cast_pos (k : ℕ) : (0 : ℝ) < (schroderFourth k : ℝ) :=
  Nat.cast_pos.2 (schroderFourth_pos k)

/-- Real-cast unit lower bound: `1 ≤ (schroderFourth k : ℝ)` for every `k : ℕ`. -/
theorem one_le_schroderFourth_cast (k : ℕ) : (1 : ℝ) ≤ (schroderFourth k : ℝ) :=
  Nat.one_le_cast.2 (one_le_schroderFourth k)

/-- Real-cast monotonicity: `k ↦ (schroderFourth k : ℝ)` is monotone nondecreasing. -/
theorem monotone_schroderFourth_cast : Monotone fun k ↦ (schroderFourth k : ℝ) :=
  fun _ _ h ↦ Nat.cast_le.2 (monotone_schroderFourth h)

/-- Real-cast ordered-partition sum identity for `2 ≤ k`. -/
theorem schroderFourth_cast_eq_sum_orderedFinpartition {k : ℕ} (hk : 2 ≤ k) :
    (schroderFourth k : ℝ) =
      ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition k ↦ 2 ≤ c.length),
        ∏ i : Fin c.length, (schroderFourth (c.partSize i) : ℝ) := by
  rw [schroderFourth_eq_sum_orderedFinpartition hk]
  push_cast
  rfl

end Combinatorics
