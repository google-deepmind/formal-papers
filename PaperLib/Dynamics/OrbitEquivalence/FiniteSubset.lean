module

public import PaperLib.Dynamics.OrbitEquivalence.EssentiallyFree
public import PaperLib.SetTheory.Descriptive.LusinNovikov
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Nonempty Finite-Subset Relations, Kaya's Reduction, and Wreath-Product Actions

This module develops the standard Borel space of nonempty finite subsets and its finite-subset
equivalence relation `R^{\mathrm{fin}}`, Kaya's reduction from finite-index extensions, and the
wreath-product free-action argument showing that finite-index extensions of essentially free
countable Borel equivalence relations are essentially free:

1. **Nonempty Borel finite subsets and image/filter measurability**:
   `Descriptive.NonemptyBorelFinset` carries the standard Borel subspace σ-algebra of nonempty
   elements of `Descriptive.BorelFinset X` (`Descriptive.standardBorelSpace_nonemptyBorelFinset`).
   We prove general measurability criteria for filtered subsets
   (`Descriptive.measurable_borelFinset_filter`), image maps
   (`Descriptive.measurable_borelFinset_image`, `Descriptive.NonemptyBorelFinset.measurable_image`),
   and piecewise maps on countable measurable partitions
   (`Descriptive.measurable_of_countable_partition`).
2. **Finite-subset relation `R^{\mathrm{fin}}` and Kaya's reduction**:
   `Setoid.finRel R` equates two nonempty finite subsets `a, b : Descriptive.NonemptyBorelFinset X`
   when they intersect the same `R`-equivalence classes. We establish functoriality under Borel
   reducibility (`Setoid.BorelReducible.finRel`) and Kaya's finite-subset reduction
   `F ≤_B E^{\mathrm{fin}}` when `E` is Borel, `F` is countable Borel, and `E` has finite index in
   `F` (`Setoid.HasFiniteIndex.borelReducible_finRel`).
3. **Distinct-class tuple spaces and permutation wreath products**:
   For an equivalence relation `Q` on `Y` and `n : ℕ`, `Setoid.distinctClassTupleSet Q n` is the
   standard Borel subspace `D_n ⊆ Fin n → Y` of tuples whose coordinates lie in distinct
   `Q`-classes. When `Q = MulAction.orbitRel Γ Y` for a free measurable countable group action, the
   wreath product `TauCeti.WreathProduct Γ (Fin n)` acts freely and Borel-measurably on `D_n`
   (`Setoid.isFreeBorel_orbitRel_distinctClassTupleSet`), two tuples are orbit-equivalent iff they
   represent the same `Q`-classes (`Setoid.orbitRel_distinctClassTupleSet_iff`), and choosing the
   `BorelLE`-least element of each `Q`-class met by `a ∈ NonemptyBorelFinset Y` reduces
   `Q.finRel` to `⨁ k : ℕ, R_{k + 1}` (`Setoid.finRel_borelReducible_disjointSum_wreath`).
4. **Finite-index preservation of essential freeness**:
   `Setoid.IsEssentiallyFree.of_hasFiniteIndex` combines Kaya's reduction, functoriality, the
   wreath-product reduction, and closure under countable disjoint sums and Borel reducibility.
5. **Domain-authentic witnesses**:
   Benchmarks on `TauCeti.eZero` verify `Setoid.finRel` behavior on singletons/pairs
   (`Setoid.finRel_eZero_singleton_flip_pos`, `Setoid.not_finRel_eZero_const_false_true`),
   nonemptiness of `distinctClassTupleSet TauCeti.eZero 2`
   (`Setoid.mem_distinctClassTupleSet_eZero_two`), essential freeness and non-smoothness of the
   index-2 extension of `TauCeti.eZero × ⊥` on `(ℕ → Bool) × Bool`
   (`Setoid.isEssentiallyFree_eZero_prod_fst`, `Setoid.not_isSmooth_eZero_prod_fst`).

## Main declarations

- `Descriptive.NonemptyBorelFinset`, `Descriptive.NonemptyBorelFinset.pair`,
  `Descriptive.NonemptyBorelFinset.measurableEmbedding_toBorelFinset`,
  `Descriptive.NonemptyBorelFinset.measurable_toBorelFinset`,
  `Descriptive.NonemptyBorelFinset.standardBorelSpace_nonemptyBorelFinset`,
  `Descriptive.NonemptyBorelFinset.image`, `Descriptive.NonemptyBorelFinset.measurable_image`:
  standard Borel space of nonempty finite subsets and Borel functoriality.
- `Setoid.finRel`, `Setoid.finRel_iff_forall_exists`, `Setoid.finRel_image_iff`,
  `Setoid.BorelReducible.finRel`, `Setoid.HasFiniteIndex.borelReducible_finRel`: the finite-subset
  equivalence relation `R^{\mathrm{fin}}`, functoriality, and Kaya's reduction.
- `Setoid.distinctClassTupleSet`, `Setoid.standardBorelSpace_distinctClassTupleSet`,
  `Setoid.isFreeBorel_orbitRel_distinctClassTupleSet`, `Setoid.orbitRel_distinctClassTupleSet_iff`,
  `Setoid.finRel_borelReducible_disjointSum_wreath`: wreath-product free actions on `D_n` and
  Borel linear-order reduction of `Q^{\mathrm{fin}}`.
- `Setoid.IsEssentiallyFree.of_hasFiniteIndex`: preservation of essential freeness under
  finite-index extensions.
- `Setoid.isCountableBorel_eZero_prod_bot`, `Setoid.isCountableBorel_eZero_prod_fst`,
  `Setoid.isEssentiallyFree_eZero_prod_bot`, `Setoid.hasFiniteIndex_eZero_pair`,
  `Setoid.eZero_pair_classes_ncard_eq_two`, `Setoid.isEssentiallyFree_eZero_prod_fst`,
  `Setoid.not_isSmooth_eZero_prod_bot`, `Setoid.not_isSmooth_eZero_prod_fst`:
  index-2 non-smooth Cantor product witness API.

## References

* Jason Zesheng Chen, *Finite-index extensions of essentially free countable Borel equivalence
  relations*, arXiv:2609.02997 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Descriptive Function MeasureTheory Set

namespace Descriptive

section PartitionMeasurability

/-- A function `f : α → β` is measurable whenever `α` is partitioned into countably many measurable
pieces `S i` on each of which `f` agrees with a measurable map `g i : α → β`. -/
theorem measurable_of_countable_partition {ι α β : Type*} [Countable ι]
    [MeasurableSpace α] [MeasurableSpace β] {f : α → β} {S : ι → Set α}
    (hS_meas : ∀ i : ι, MeasurableSet (S i)) (hS_cover : (⋃ i : ι, S i) = Set.univ)
    {g : ι → α → β} (hg_meas : ∀ i : ι, Measurable (g i))
    (hfg : ∀ i : ι, ∀ a ∈ S i, f a = g i a) : Measurable f := by
  intro U hU
  have hpre : f ⁻¹' U = ⋃ i : ι, S i ∩ g i ⁻¹' U := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro haU
      have hcov : a ∈ ⋃ i : ι, S i := hS_cover ▸ Set.mem_univ a
      rw [Set.mem_iUnion] at hcov
      obtain ⟨i, hi⟩ := hcov
      exact ⟨i, hi, by rwa [← hfg i a hi]⟩
    · rintro ⟨i, hi, hga⟩
      rwa [hfg i a hi]
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦ (hS_meas i).inter (hg_meas i hU)

private lemma measurable_nat_iff {α : Type*} [MeasurableSpace α] {f : α → ℕ} :
    Measurable f ↔ ∀ n : ℕ, MeasurableSet {a : α | f a = n} := by
  refine ⟨fun hf n ↦ hf (measurableSet_singleton n), fun h s _ ↦ ?_⟩
  have hpre : f ⁻¹' s = ⋃ n ∈ s, {a : α | f a = n} := by
    ext a
    simp [Set.mem_preimage, Set.mem_iUnion]
  rw [hpre]
  exact MeasurableSet.biUnion s.to_countable fun n _ ↦ h n

private lemma measurable_nat_add {α : Type*} [MeasurableSpace α] {f g : α → ℕ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ f a + g a) :=
  (measurable_of_countable (fun p : ℕ × ℕ ↦ p.1 + p.2)).comp (hf.prodMk hg)

private lemma measurable_nat_finset_sum {α κ : Type*} [MeasurableSpace α] (s : Finset κ)
    {f : κ → α → ℕ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [measurable_const]
  | @insert i s hi ih =>
    have heq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a
      exact Finset.sum_insert hi
    rw [heq]
    exact measurable_nat_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma card_image_univ_fin {γ : Type*} [DecidableEq γ] {k : ℕ} (u : Fin k → γ) :
    (Finset.univ.image u).card =
      ∑ i : Fin k, if (∀ j : Fin k, j < i → u j ≠ u i) then 1 else 0 := by
  let first : Finset (Fin k) :=
    Finset.univ.filter (fun i : Fin k ↦ ∀ j : Fin k, j < i → u j ≠ u i)
  have hsum : (∑ i : Fin k, if (∀ j : Fin k, j < i → u j ≠ u i) then 1 else 0) = first.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  rw [hsum]
  symm
  refine Finset.card_bij (fun i _ ↦ u i)
    (fun i _ ↦ Finset.mem_image_of_mem u (Finset.mem_univ i)) ?_ ?_
  · intro a ha b hb hab
    simp only [first, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (hb a hlt)
    · rfl
    · exact absurd hab.symm (ha b hgt)
  · intro y hy
    obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp hy
    let S := Finset.univ.filter (fun i : Fin k ↦ u i = y)
    have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    let m := S.min' hSne
    have hm : m ∈ S := Finset.min'_mem S hSne
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun j hj hjm ↦ ?_⟩,
      (Finset.mem_filter.mp hm).2⟩
    have hjS : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, hjm.trans (Finset.mem_filter.mp hm).2⟩
    exact absurd (Finset.min'_le S j hjS) (not_le_of_gt hj)

end PartitionMeasurability

/-- Type of nonempty finite subsets of `X`, carrying the standard Borel subspace σ-algebra
inherited from `BorelFinset X` when `X` is a standard Borel space. -/
@[ext]
structure NonemptyBorelFinset (X : Type*) where
  /-- The underlying `BorelFinset X`. -/
  toBorelFinset : BorelFinset X
  /-- Nonemptiness of the underlying finite subset. -/
  nonempty' : toBorelFinset.toFinset.Nonempty

namespace NonemptyBorelFinset

section Basic

variable {X : Type*}

/-- Membership in `NonemptyBorelFinset X` is membership in `toBorelFinset`. -/
instance instMembership : Membership X (NonemptyBorelFinset X) :=
  ⟨fun s x ↦ x ∈ s.toBorelFinset⟩

/-- Definitional characterization of membership in `NonemptyBorelFinset X`. -/
theorem mem_def {s : NonemptyBorelFinset X} {x : X} : x ∈ s ↔ x ∈ s.toBorelFinset := Iff.rfl

/-- Membership in the constructor `NonemptyBorelFinset.mk`. -/
@[simp, grind =]
theorem mem_mk {s : BorelFinset X} {h : s.toFinset.Nonempty} {x : X} :
    x ∈ (⟨s, h⟩ : NonemptyBorelFinset X) ↔ x ∈ s :=
  Iff.rfl

/-- Membership in `s.toBorelFinset` agrees with membership in `s`. -/
@[simp, grind =]
theorem mem_toBorelFinset {s : NonemptyBorelFinset X} {x : X} :
    x ∈ s.toBorelFinset ↔ x ∈ s :=
  Iff.rfl

/-- Every `s : NonemptyBorelFinset X` has nonempty underlying `Finset X`. -/
theorem nonempty (s : NonemptyBorelFinset X) : s.toBorelFinset.toFinset.Nonempty := s.nonempty'

/-- Every `s : NonemptyBorelFinset X` contains at least one element. -/
theorem exists_mem (s : NonemptyBorelFinset X) : ∃ x : X, x ∈ s := s.nonempty'

/-- Injectivity of the coercion `toBorelFinset`. -/
theorem toBorelFinset_injective : Function.Injective (toBorelFinset (X := X))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Cardinality of `s : NonemptyBorelFinset X`. -/
def card (s : NonemptyBorelFinset X) : ℕ := s.toBorelFinset.card

/-- Definitional characterization of `NonemptyBorelFinset.card`. -/
theorem card_def (s : NonemptyBorelFinset X) : s.card = s.toBorelFinset.card := rfl

/-- Cardinality agrees with `toBorelFinset.card`. -/
@[simp, grind =]
theorem card_toBorelFinset (s : NonemptyBorelFinset X) : s.toBorelFinset.card = s.card := rfl

/-- Cardinality of any `NonemptyBorelFinset` is positive. -/
theorem card_pos (s : NonemptyBorelFinset X) : 0 < s.card :=
  Finset.card_pos.mpr s.nonempty'

/-- Singleton `NonemptyBorelFinset X`. -/
def singleton (x : X) : NonemptyBorelFinset X where
  toBorelFinset := ⟨{x}⟩
  nonempty' := Finset.singleton_nonempty x

/-- Membership in `NonemptyBorelFinset.singleton x`. -/
@[simp, grind =]
theorem mem_singleton {x y : X} : y ∈ singleton x ↔ y = x := by
  simp [mem_def, singleton, BorelFinset.mem_def]

/-- Cardinality of `NonemptyBorelFinset.singleton x`. -/
@[simp, grind =]
theorem card_singleton (x : X) : (singleton x).card = 1 := rfl

/-- Two-element (or one-element if `x = y`) pair in `NonemptyBorelFinset X`. -/
noncomputable def pair (x y : X) : NonemptyBorelFinset X where
  toBorelFinset :=
    let _ := Classical.decEq X
    ⟨{x, y}⟩
  nonempty' := by
    let _ := Classical.decEq X
    exact Finset.insert_nonempty x _

/-- Membership in `NonemptyBorelFinset.pair x y`. -/
@[simp, grind =]
theorem mem_pair {x y z : X} : z ∈ pair x y ↔ z = x ∨ z = y := by
  let _ := Classical.decEq X
  simp [mem_def, pair, BorelFinset.mem_def]

/-- Characterization of the range of `toBorelFinset` in `BorelFinset X`. -/
theorem range_toBorelFinset_eq :
    Set.range (toBorelFinset (X := X)) = {s : BorelFinset X | 0 < s.card} := by
  ext s
  simp only [Set.mem_range, Set.mem_ofPred_eq, BorelFinset.card_def, Finset.card_pos]
  exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ t.nonempty', fun hs ↦ ⟨⟨s, hs⟩, rfl⟩⟩

/-- Image of a `NonemptyBorelFinset` under any function `f : X → Y`. -/
noncomputable def image {Y : Type*} (f : X → Y) (s : NonemptyBorelFinset X) :
    NonemptyBorelFinset Y where
  toBorelFinset := ⟨@Finset.image X Y (Classical.decEq Y) f s.toBorelFinset.toFinset⟩
  nonempty' := by
    let _ := Classical.decEq Y
    exact s.nonempty'.image f

/-- Membership in `s.image f`. -/
@[simp, grind =]
theorem mem_image {Y : Type*} {f : X → Y} {s : NonemptyBorelFinset X} {y : Y} :
    y ∈ s.image f ↔ ∃ x ∈ s, f x = y := by
  let _ := Classical.decEq Y
  simp [mem_def, image, BorelFinset.mem_def]

/-- `NonemptyBorelFinset X` is nonempty whenever `X` is nonempty. -/
instance instNonempty [Nonempty X] : Nonempty (NonemptyBorelFinset X) :=
  ⟨singleton (Classical.arbitrary X)⟩

/-- `NonemptyBorelFinset X` is nontrivial whenever `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (NonemptyBorelFinset X) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  refine ⟨singleton x, singleton y, fun h ↦ hxy ?_⟩
  have hx : x ∈ singleton y := h ▸ (mem_singleton.mpr rfl)
  exact mem_singleton.mp hx

end Basic

section StandardBorel

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- Canonical `MeasurableSpace` on `NonemptyBorelFinset X`, pulled back from `BorelFinset X`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (NonemptyBorelFinset X) :=
  MeasurableSpace.comap toBorelFinset inferInstance

/-- `toBorelFinset : NonemptyBorelFinset X → BorelFinset X` is a `MeasurableEmbedding`. -/
theorem measurableEmbedding_toBorelFinset :
    MeasurableEmbedding (toBorelFinset (X := X)) where
  injective := toBorelFinset_injective
  measurable := Measurable.of_comap_le le_rfl
  measurableSet_image' := by
    rintro _ ⟨U, hU, rfl⟩
    rw [Set.image_preimage_eq_inter_range, range_toBorelFinset_eq]
    have hpos : {s : BorelFinset X | 0 < s.card} = BorelFinset.card ⁻¹' {n : ℕ | 0 < n} := rfl
    rw [hpos]
    exact hU.inter (measurable_borelFinsetCard (DiscreteMeasurableSpace.forall_measurableSet _))

/-- The canonical inclusion `toBorelFinset : NonemptyBorelFinset X → BorelFinset X` is
measurable. -/
theorem measurable_toBorelFinset : Measurable (toBorelFinset (X := X)) :=
  measurableEmbedding_toBorelFinset.measurable

/-- `NonemptyBorelFinset X` is a `StandardBorelSpace` whenever `X` is. -/
instance instStandardBorelSpace : StandardBorelSpace (NonemptyBorelFinset X) :=
  measurableEmbedding_toBorelFinset.standardBorel

/-- Named witness that `NonemptyBorelFinset X` is a `StandardBorelSpace`. -/
theorem standardBorelSpace_nonemptyBorelFinset : StandardBorelSpace (NonemptyBorelFinset X) :=
  inferInstance

/-- The cardinality map `NonemptyBorelFinset.card : NonemptyBorelFinset X → ℕ` is measurable. -/
theorem measurable_card : Measurable (card (X := X)) :=
  measurable_borelFinsetCard.comp measurable_toBorelFinset

end StandardBorel

end NonemptyBorelFinset

section FilterAndImageMeasurability

variable {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α]
  [MeasurableSpace β] [StandardBorelSpace β]

private lemma card_filter_eq_sum_fin {g : BorelFinset α} {k : ℕ} (hk : g.card = k)
    (P : α → Prop) [DecidablePred P] [Nonempty α] :
    (g.toFinset.filter P).card = ∑ i : Fin k, if P (finsetBorelElem i.val g) then 1 else 0 := by
  let _ : LinearOrder α := borelLinearOrder α
  have hcard : g.toFinset.card = k := hk
  let φ : Fin k → α := fun i ↦ g.toFinset.orderEmbOfFin hcard i
  have hφ_inj : Function.Injective φ := (g.toFinset.orderEmbOfFin hcard).injective
  have hφ_eq : ∀ i : Fin k, finsetBorelElem i.val g = φ i := fun i ↦ by
    have hik : i.val < g.card := hk.symm ▸ i.isLt
    rw [finsetBorelElem_eq_orderEmbOfFin hik]
    congr!
  have hsum_eq : (∑ i : Fin k, if P (finsetBorelElem i.val g) then 1 else 0) =
      (Finset.univ.filter (fun i : Fin k ↦ P (φ i))).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hφ_eq i]
  rw [hsum_eq]
  symm
  refine Finset.card_bij (fun i _ ↦ φ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ hφ_inj h) ?_
  · exact Finset.mem_filter.mpr
      ⟨Finset.orderEmbOfFin_mem g.toFinset hcard i, (Finset.mem_filter.mp hi).2⟩
  · intro x hx
    obtain ⟨hxmem, hxP⟩ := Finset.mem_filter.mp hx
    have hmem : x ∈ Set.range (g.toFinset.orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin]; exact hxmem
    obtain ⟨i, rfl⟩ := Set.mem_range.mp hmem
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxP⟩, rfl⟩

/-- If `g : β → BorelFinset α` is measurable and `P : β → α → Prop` has measurable graph in
`β × α`, then filtering `g b` by `P b` defines a measurable `BorelFinset α`-valued map. -/
theorem measurable_borelFinset_filter {g : β → BorelFinset α} (hg : Measurable g)
    (P : β → α → Prop) [∀ b a, Decidable (P b a)]
    (hP : MeasurableSet {p : β × α | P p.1 p.2}) :
    Measurable (fun b : β ↦ (⟨(g b).toFinset.filter (P b)⟩ : BorelFinset α)) := by
  refine measurable_borelFinset_of_measurableSet_mem ?_ ?_
  · have heq : {p : β × α | p.2 ∈ (⟨(g p.1).toFinset.filter (P p.1)⟩ : BorelFinset α)} =
        {p : β × α | p.2 ∈ g p.1} ∩ {p : β × α | P p.1 p.2} := by
      ext ⟨b, a⟩
      simp [BorelFinset.mem_def]
    rw [heq]
    exact (measurable_snd.measurableSet_mem_borelFinset (hg.comp measurable_fst)).inter hP
  · by_cases hne : Nonempty α
    · refine measurable_nat_iff.mpr fun m ↦ ?_
      have hcov : {b : β | (⟨(g b).toFinset.filter (P b)⟩ : BorelFinset α).card = m} =
          ⋃ k : ℕ, {b : β | (g b).card = k} ∩
            {b : β | (∑ i : Fin k, if P b (finsetBorelElem i.val (g b)) then 1 else 0) = m} := by
        ext b
        simp only [Set.mem_ofPred_eq, BorelFinset.card_mk, Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · intro hm
          refine ⟨(g b).card, rfl, ?_⟩
          rw [← card_filter_eq_sum_fin rfl (P b)]
          exact hm
        · rintro ⟨k, hk, hsum⟩
          rwa [card_filter_eq_sum_fin hk (P b)]
      rw [hcov]
      refine MeasurableSet.iUnion fun k ↦ MeasurableSet.inter
        ((measurable_borelFinsetCard.comp hg) (measurableSet_singleton k)) ?_
      refine (measurable_nat_finset_sum Finset.univ fun i _ ↦ ?_) (measurableSet_singleton m)
      have hi_meas : MeasurableSet {b : β | P b (finsetBorelElem i.val (g b))} :=
        (measurable_id.prodMk ((measurable_finsetBorelElem i.val).comp hg)) hP
      exact Measurable.ite hi_meas measurable_const measurable_const
    · have hemp : IsEmpty α := not_nonempty_iff.mp hne
      have hzero : (fun b : β ↦ (⟨(g b).toFinset.filter (P b)⟩ : BorelFinset α).card) =
          fun _ ↦ 0 := funext fun b ↦
        Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun a _ ↦ hemp.elim a)
      rw [hzero]
      exact measurable_const

/-- For any measurable map `f : α → γ` between standard Borel spaces, the finite-subset image map
`BorelFinset α → BorelFinset γ` is measurable. -/
theorem measurable_borelFinset_image {γ : Type*} [MeasurableSpace γ] [StandardBorelSpace γ]
    {f : α → γ} (hf : Measurable f) :
    Measurable (fun s : BorelFinset α ↦
      (⟨@Finset.image α γ (Classical.decEq γ) f s.toFinset⟩ : BorelFinset γ)) := by
  let _ := Classical.decEq γ
  let im : BorelFinset α → BorelFinset γ := fun s ↦ ⟨s.toFinset.image f⟩
  refine measurable_borelFinset_of_measurableSet_mem (g := im) ?_ ?_
  · have heq : {p : BorelFinset α × γ | p.2 ∈ im p.1} =
        {p : BorelFinset α × γ | ∃ a ∈ p.1, (p, a) ∈ {q : (BorelFinset α × γ) × α |
          f q.2 = q.1.2}} := by
      ext ⟨s, y⟩
      simp [im, BorelFinset.mem_def]
    rw [heq]
    refine Measurable.measurableSet_exists_mem_borelFinset
      (measurable_fst : Measurable (Prod.fst : BorelFinset α × γ → BorelFinset α)) ?_
    exact (hf.comp measurable_snd).measurableSet_eq_of_standardBorel
      (measurable_snd.comp measurable_fst)
  · by_cases hne : Nonempty α
    · refine measurable_nat_iff.mpr fun m ↦ ?_
      have hcov : {s : BorelFinset α | (im s).card = m} =
          ⋃ k : ℕ, {s : BorelFinset α | s.card = k} ∩
          {s : BorelFinset α | (∑ i : Fin k, if ∀ j : Fin k, j < i →
            f (finsetBorelElem j.val s) ≠ f (finsetBorelElem i.val s) then 1 else 0) = m} := by
        ext s
        simp only [im, BorelFinset.card_mk, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        have hsum_card : ∀ {k : ℕ} (hk : s.card = k),
            (s.toFinset.image f).card = ∑ i : Fin k, if ∀ j : Fin k, j < i →
              f (finsetBorelElem j.val s) ≠ f (finsetBorelElem i.val s) then 1 else 0 := by
          intro k hk
          have him : s.toFinset.image f = Finset.univ.image (fun i : Fin k ↦
              f (finsetBorelElem i.val s)) := by
            ext y
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨a, ha, rfl⟩
              obtain ⟨i, hi, rfl⟩ := mem_iff_exists_finsetBorelElem.mp ha
              exact ⟨⟨i, hk ▸ hi⟩, rfl⟩
            · rintro ⟨i, rfl⟩
              exact ⟨finsetBorelElem i.val s,
                mem_iff_exists_finsetBorelElem.mpr ⟨i.val, hk.symm ▸ i.isLt, rfl⟩, rfl⟩
          rw [him, card_image_univ_fin]
        constructor
        · intro hm
          exact ⟨s.card, rfl, (hsum_card rfl).symm.trans hm⟩
        · rintro ⟨k, hk, hsum⟩
          rwa [hsum_card hk]
      rw [hcov]
      refine MeasurableSet.iUnion fun k ↦ MeasurableSet.inter
        (measurable_borelFinsetCard (measurableSet_singleton k)) ?_
      refine (measurable_nat_finset_sum Finset.univ fun i _ ↦ ?_) (measurableSet_singleton m)
      have hpred : MeasurableSet {s : BorelFinset α | ∀ j : Fin k, j < i →
          f (finsetBorelElem j.val s) ≠ f (finsetBorelElem i.val s)} := by
        rw [Set.ofPred_forall]
        refine MeasurableSet.iInter fun j ↦ MeasurableSet.imp (MeasurableSet.const _) ?_
        exact ((hf.comp (measurable_finsetBorelElem j.val)).measurableSet_eq_of_standardBorel
          (hf.comp (measurable_finsetBorelElem i.val))).compl
      exact Measurable.ite hpred measurable_const measurable_const
    · have hemp : IsEmpty α := not_nonempty_iff.mp hne
      have hzero : (fun s : BorelFinset α ↦ (im s).card) = fun _ ↦ 0 := funext fun s ↦ by
        have hs0 : s.toFinset = ∅ := Finset.eq_empty_of_forall_notMem fun a _ ↦ hemp.elim a
        simp [im, hs0]
      rw [hzero]
      exact measurable_const

/-- For any measurable map `f : α → γ` between standard Borel spaces,
`NonemptyBorelFinset.image f : NonemptyBorelFinset α → NonemptyBorelFinset γ` is measurable. -/
theorem NonemptyBorelFinset.measurable_image {γ : Type*} [MeasurableSpace γ] [StandardBorelSpace γ]
    {f : α → γ} (hf : Measurable f) : Measurable (NonemptyBorelFinset.image f) := by
  rw [← NonemptyBorelFinset.measurableEmbedding_toBorelFinset.measurable_comp_iff]
  exact (measurable_borelFinset_image hf).comp NonemptyBorelFinset.measurable_toBorelFinset

end FilterAndImageMeasurability

end Descriptive

namespace Setoid

section FinRel

/-- The finite-subset equivalence relation `R^{\mathrm{fin}}` on `NonemptyBorelFinset X`,
relating `a` and `b` iff `{[z]_R : z ∈ a} = {[z]_R : z ∈ b}`. -/
def finRel {X : Type*} (R : Setoid X) : Setoid (NonemptyBorelFinset X) where
  r a b := {q : Quotient R | ∃ z ∈ a, ⟦z⟧ = q} = {q : Quotient R | ∃ z ∈ b, ⟦z⟧ = q}
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := Eq.symm
      trans := Eq.trans }

/-- Definitional characterization of `Setoid.finRel`. -/
theorem finRel_def {X : Type*} (R : Setoid X) (a b : NonemptyBorelFinset X) :
    R.finRel a b =
      ({q : Quotient R | ∃ z ∈ a, ⟦z⟧ = q} = {q : Quotient R | ∃ z ∈ b, ⟦z⟧ = q}) :=
  rfl

/-- Characterization of `Setoid.finRel`. -/
@[simp, grind =]
theorem finRel_iff {X : Type*} (R : Setoid X) (a b : NonemptyBorelFinset X) :
    R.finRel a b ↔
      {q : Quotient R | ∃ z ∈ a, ⟦z⟧ = q} = {q : Quotient R | ∃ z ∈ b, ⟦z⟧ = q} :=
  Iff.rfl

/-- Elementwise saturation characterization of `Setoid.finRel`. -/
theorem finRel_iff_forall_exists {X : Type*} {R : Setoid X} {a b : NonemptyBorelFinset X} :
    R.finRel a b ↔ (∀ z ∈ a, ∃ w ∈ b, R z w) ∧ (∀ w ∈ b, ∃ z ∈ a, R w z) := by
  constructor
  · intro h
    refine ⟨fun z hz ↦ ?_, fun w hw ↦ ?_⟩
    · have hmem : (⟦z⟧ : Quotient R) ∈ {q : Quotient R | ∃ y ∈ b, ⟦y⟧ = q} := by
        rw [← h]; exact ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hzw⟩ := hmem
      exact ⟨w, hw, Quotient.exact hzw.symm⟩
    · have hmem : (⟦w⟧ : Quotient R) ∈ {q : Quotient R | ∃ y ∈ a, ⟦y⟧ = q} := by
        rw [h]; exact ⟨w, hw, rfl⟩
      obtain ⟨z, hz, hwz⟩ := hmem
      exact ⟨z, hz, Quotient.exact hwz.symm⟩
  · rintro ⟨hab, hba⟩
    ext q
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hzw⟩ := hab z hz
      exact ⟨w, hw, Quotient.sound (R.symm hzw)⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, hwz⟩ := hba w hw
      exact ⟨z, hz, Quotient.sound (R.symm hwz)⟩

/-- Preservation of `Setoid.finRel` under direct image along any equivalence-preserving map
`f : X → Y`. -/
theorem finRel_image_iff {X Y : Type*} {E : Setoid X} {Q : Setoid Y} {f : X → Y}
    (hf_red : ∀ x₁ x₂ : X, E x₁ x₂ ↔ Q (f x₁) (f x₂))
    (a b : NonemptyBorelFinset X) :
    E.finRel a b ↔ Q.finRel (a.image f) (b.image f) := by
  rw [finRel_iff_forall_exists, finRel_iff_forall_exists]
  constructor
  · rintro ⟨hab, hba⟩
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨z, hz, rfl⟩ := NonemptyBorelFinset.mem_image.mp hy
      obtain ⟨w, hw, hzw⟩ := hab z hz
      exact ⟨f w, NonemptyBorelFinset.mem_image.mpr ⟨w, hw, rfl⟩, (hf_red z w).mp hzw⟩
    · obtain ⟨w, hw, rfl⟩ := NonemptyBorelFinset.mem_image.mp hy
      obtain ⟨z, hz, hwz⟩ := hba w hw
      exact ⟨f z, NonemptyBorelFinset.mem_image.mpr ⟨z, hz, rfl⟩, (hf_red w z).mp hwz⟩
  · rintro ⟨hab, hba⟩
    refine ⟨fun z hz ↦ ?_, fun w hw ↦ ?_⟩
    · obtain ⟨y, hy, hzy⟩ := hab (f z) (NonemptyBorelFinset.mem_image.mpr ⟨z, hz, rfl⟩)
      obtain ⟨w, hw, rfl⟩ := NonemptyBorelFinset.mem_image.mp hy
      exact ⟨w, hw, (hf_red z w).mpr hzy⟩
    · obtain ⟨y, hy, hwy⟩ := hba (f w) (NonemptyBorelFinset.mem_image.mpr ⟨w, hw, rfl⟩)
      obtain ⟨z, hz, rfl⟩ := NonemptyBorelFinset.mem_image.mp hy
      exact ⟨z, hz, (hf_red w z).mpr hwy⟩

/-- Functoriality of `finRel`: a Borel reduction of `E` to `Q` induces a Borel reduction
`E^{\mathrm{fin}} ≤_B Q^{\mathrm{fin}}`. -/
theorem BorelReducible.finRel {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {E : Setoid X} {Q : Setoid Y}
    (hred : E.BorelReducible Q) : E.finRel.BorelReducible Q.finRel := by
  obtain ⟨f, hf_meas, hf_red⟩ := borelReducible_iff.mp hred
  exact borelReducible_iff.mpr ⟨NonemptyBorelFinset.image f,
    NonemptyBorelFinset.measurable_image hf_meas, finRel_image_iff hf_red⟩

/-- **Kaya's reduction**: if `E ≤ F` with `E` Borel and `F` countable Borel on a standard Borel
space and `E` has finite index in `F`, then `F ≤_B E^{\mathrm{fin}}`. -/
theorem HasFiniteIndex.borelReducible_finRel {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {E F : Setoid X} (hE_graph : MeasurableSet {p : X × X | E p.1 p.2})
    (hF : F.IsCountableBorel) (hEF : E.HasFiniteIndex F) :
    F.BorelReducible E.finRel := by
  classical
  by_cases hne : Nonempty X
  · obtain ⟨g, hg0, hg_meas, hg_iff⟩ := hF.exists_measurable_generators_id
    let A : ℕ → Set X := fun N ↦ {x : X | ∀ m : ℕ, ∃ k : Fin (N + 1), E (g m x) (g k.val x)}
    have hA_meas : ∀ N : ℕ, MeasurableSet (A N) := fun N ↦ by
      have heq : A N = ⋂ m : ℕ, ⋃ k : Fin (N + 1), {x : X | E (g m x) (g k.val x)} := by
        ext x
        simp [A]
      rw [heq]
      exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun k ↦
        ((hg_meas m).prodMk (hg_meas k.val)) hE_graph
    have hex : ∀ x : X, ∃ N : ℕ, x ∈ A N := fun x ↦ by
      let S : Finset (Quotient E) := (hEF.finite_classes x).toFinset
      have hhit : ∀ q ∈ S, ∃ k : ℕ, (⟦g k x⟧ : Quotient E) = q := fun q hq ↦ by
        obtain ⟨y, hy, rfl⟩ := (hEF.finite_classes x).mem_toFinset.mp hq
        obtain ⟨k, rfl⟩ := (hg_iff x y).mp hy
        exact ⟨k, rfl⟩
      let N : ℕ := S.sup (fun q ↦ if hq : q ∈ S then (hhit q hq).choose else 0)
      refine ⟨N, fun m ↦ ?_⟩
      have hqm : (⟦g m x⟧ : Quotient E) ∈ S :=
        (hEF.finite_classes x).mem_toFinset.mpr ⟨g m x, (hg_iff x (g m x)).mpr ⟨m, rfl⟩, rfl⟩
      let k := (hhit (⟦g m x⟧ : Quotient E) hqm).choose
      have hk_spec : (⟦g k x⟧ : Quotient E) = ⟦g m x⟧ :=
        (hhit (⟦g m x⟧ : Quotient E) hqm).choose_spec
      have hkN : k ≤ N := by
        have hle := Finset.le_sup (f := fun q ↦ if hq : q ∈ S then (hhit q hq).choose else 0) hqm
        simpa [hqm] using hle
      exact ⟨⟨k, Nat.lt_succ_of_le hkN⟩, Quotient.exact hk_spec.symm⟩
    let S : ℕ → Set X := fun N ↦ A N \ ⋃ j : Fin N, A j.val
    have hS_meas : ∀ N : ℕ, MeasurableSet (S N) := fun N ↦
      (hA_meas N).diff (MeasurableSet.iUnion fun j : Fin N ↦ hA_meas j.val)
    have hS_cov : (⋃ N : ℕ, S N) = Set.univ := by
      refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨Nat.find (hex x), ?_⟩
      refine ⟨Nat.find_spec (hex x), fun hmem ↦ ?_⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
      exact Nat.find_min (hex x) j.isLt hj
    let piece : ℕ → X → NonemptyBorelFinset X := fun N x ↦
      ⟨⟨Finset.univ.image (fun k : Fin (N + 1) ↦ g k.val x)⟩, Finset.univ_nonempty.image _⟩
    have hpiece_meas : ∀ N : ℕ, Measurable (piece N) := fun N ↦ by
      rw [← NonemptyBorelFinset.measurableEmbedding_toBorelFinset.measurable_comp_iff]
      refine measurable_borelFinset_of_measurableSet_mem ?_ ?_
      · have heq : {p : X × X | p.2 ∈ (piece N p.1).toBorelFinset} =
            ⋃ k : Fin (N + 1), {p : X × X | p.2 = g k.val p.1} := by
          ext ⟨x, y⟩
          simp [piece, BorelFinset.mem_def, eq_comm]
        dsimp only [Function.comp_apply]
        rw [heq]
        exact MeasurableSet.iUnion fun k ↦
          measurable_snd.measurableSet_eq_of_standardBorel ((hg_meas k.val).comp measurable_fst)
      · refine measurable_nat_iff.mpr fun m ↦ ?_
        have hfun : ∀ x : X, (piece N x).toBorelFinset.card =
            ∑ i : Fin (N + 1), if ∀ j : Fin (N + 1), j < i → g j.val x ≠ g i.val x then 1 else 0 :=
          fun x ↦ card_image_univ_fin (fun k : Fin (N + 1) ↦ g k.val x)
        dsimp only [Function.comp_apply]
        simp_rw [hfun]
        refine (measurable_nat_finset_sum Finset.univ fun i _ ↦ ?_) (measurableSet_singleton m)
        have hpred : MeasurableSet {x : X | ∀ j : Fin (N + 1), j < i → g j.val x ≠ g i.val x} := by
          rw [Set.ofPred_forall]
          refine MeasurableSet.iInter fun j ↦ MeasurableSet.imp (MeasurableSet.const _) ?_
          exact ((hg_meas j.val).measurableSet_eq_of_standardBorel (hg_meas i.val)).compl
        exact Measurable.ite hpred measurable_const measurable_const
    let Φ : X → NonemptyBorelFinset X := fun x ↦ piece (Nat.find (hex x)) x
    have hΦ_meas : Measurable Φ :=
      measurable_of_countable_partition hS_meas hS_cov hpiece_meas fun N x hx ↦ by
        have hfind : Nat.find (hex x) = N := by
          refine le_antisymm (Nat.find_min' (hex x) hx.1) ?_
          by_contra hlt
          exact hx.2 (Set.mem_iUnion.mpr ⟨⟨Nat.find (hex x), by omega⟩, Nat.find_spec (hex x)⟩)
        simp [Φ, hfind]
    have hΦ_self : ∀ x : X, x ∈ Φ x := fun x ↦ by
      refine NonemptyBorelFinset.mem_toBorelFinset.mp ?_
      simp only [Φ, piece, BorelFinset.mem_mk, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨0, Nat.succ_pos _⟩, by rw [hg0, id_eq]⟩
    have hΦ_rel : ∀ x z : X, z ∈ Φ x → F x z := fun x z hz ↦ by
      simp only [Φ, piece, NonemptyBorelFinset.mem_def, BorelFinset.mem_mk, Finset.mem_image,
        Finset.mem_univ, true_and] at hz
      obtain ⟨k, rfl⟩ := hz
      exact (hg_iff x (g k.val x)).mpr ⟨k.val, rfl⟩
    have hΦ_cov : ∀ x u : X, F x u → ∃ z ∈ Φ x, E u z := fun x u hxu ↦ by
      obtain ⟨m, rfl⟩ := (hg_iff x u).mp hxu
      obtain ⟨k, hk⟩ := Nat.find_spec (hex x) m
      refine ⟨g k.val x, ?_, hk⟩
      simp only [Φ, piece, NonemptyBorelFinset.mem_def, BorelFinset.mem_mk, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨k, rfl⟩
    refine borelReducible_iff.mpr ⟨Φ, hΦ_meas, fun x y ↦ ?_⟩
    rw [finRel_iff_forall_exists]
    constructor
    · intro hxy
      refine ⟨fun z hz ↦ hΦ_cov y z (F.trans (F.symm hxy) (hΦ_rel x z hz)),
        fun w hw ↦ hΦ_cov x w (F.trans hxy (hΦ_rel y w hw))⟩
    · rintro ⟨hxy, _⟩
      obtain ⟨w, hw, hxw⟩ := hxy x (hΦ_self x)
      exact F.trans (hEF.le hxw) (F.symm (hΦ_rel y w hw))
  · have hemp : IsEmpty X := not_nonempty_iff.mp hne
    refine borelReducible_iff.mpr ⟨fun x ↦ hemp.elim x, measurable_of_countable _,
      fun x _ ↦ hemp.elim x⟩

end FinRel

section WreathDistinctTuples

/-- Standard Borel subspace `D_n ⊆ Fin n → Y` of `n`-tuples whose coordinates lie in pairwise
distinct `Q`-equivalence classes. -/
def distinctClassTupleSet {Y : Type*} (Q : Setoid Y) (n : ℕ) : Set (Fin n → Y) :=
  {y : Fin n → Y | ∀ i j : Fin n, i ≠ j → ¬ Q (y i) (y j)}

/-- Definitional characterization of `Setoid.distinctClassTupleSet`. -/
theorem distinctClassTupleSet_def {Y : Type*} (Q : Setoid Y) (n : ℕ) :
    distinctClassTupleSet Q n =
      {y : Fin n → Y | ∀ i j : Fin n, i ≠ j → ¬ Q (y i) (y j)} :=
  rfl

/-- Membership characterization for `Setoid.distinctClassTupleSet`. -/
@[simp, grind =]
theorem mem_distinctClassTupleSet {Y : Type*} {Q : Setoid Y} {n : ℕ} {y : Fin n → Y} :
    y ∈ distinctClassTupleSet Q n ↔ ∀ i j : Fin n, i ≠ j → ¬ Q (y i) (y j) :=
  Iff.rfl

/-- Measurability of `distinctClassTupleSet Q n` when `Q` has a Borel graph. -/
theorem measurableSet_distinctClassTupleSet {Y : Type*} [MeasurableSpace Y]
    {Q : Setoid Y} (hQ : MeasurableSet {p : Y × Y | Q p.1 p.2}) (n : ℕ) :
    MeasurableSet (distinctClassTupleSet Q n) := by
  rw [distinctClassTupleSet_def, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.imp (MeasurableSet.const _) ?_
  have hcoord : Measurable (fun y : Fin n → Y ↦ (y i, y j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  exact (hQ.preimage hcoord).compl

/-- When `Y` is standard Borel and `Q` has a Borel graph, `distinctClassTupleSet Q n` is a
`StandardBorelSpace`. -/
theorem standardBorelSpace_distinctClassTupleSet {Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] {Q : Setoid Y} (hQ : MeasurableSet {p : Y × Y | Q p.1 p.2})
    (n : ℕ) : StandardBorelSpace (distinctClassTupleSet Q n) :=
  (measurableSet_distinctClassTupleSet hQ n).standardBorel

private lemma countable_wreathProduct {Γ : Type*} (n : ℕ) [Group Γ] [Countable Γ] :
    Countable (TauCeti.WreathProduct Γ (Fin n)) := by
  refine Function.Injective.countable
    (f := fun w : TauCeti.WreathProduct Γ (Fin n) ↦ (w.left, w.right)) ?_
  intro w₁ w₂ h
  exact SemidirectProduct.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2

/-- Restriction of the product wreath-product action of `TauCeti.WreathProduct Γ (Fin n)` to
`distinctClassTupleSet (MulAction.orbitRel Γ Y) n`. -/
instance instMulActionWreathDistinctClassTupleSet {Γ Y : Type*} [Group Γ] [MulAction Γ Y]
    {n : ℕ} :
    MulAction (TauCeti.WreathProduct Γ (Fin n))
      (distinctClassTupleSet (MulAction.orbitRel Γ Y) n) where
  smul w y := ⟨w • y.val, fun i j hij hrel ↦ by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hrel
    obtain ⟨γ, hγ⟩ := hrel
    simp only [TauCeti.WreathProduct.product_smul] at hγ
    apply y.property (w.right⁻¹ i) (w.right⁻¹ j) (w.right⁻¹.injective.ne hij)
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    refine ⟨(w.left i)⁻¹ * γ * w.left j, ?_⟩
    rw [mul_assoc, mul_smul, mul_smul, hγ, inv_smul_smul]⟩
  one_smul y := Subtype.ext (one_smul (TauCeti.WreathProduct Γ (Fin n)) y.val)
  mul_smul w₁ w₂ y := Subtype.ext (mul_smul w₁ w₂ y.val)

/-- Coordinatewise evaluation of the wreath-product action on
`distinctClassTupleSet (MulAction.orbitRel Γ Y) n`. -/
@[simp, grind =]
theorem wreath_smul_distinctClassTupleSet_apply {Γ Y : Type*} [Group Γ] [MulAction Γ Y]
    {n : ℕ} (w : TauCeti.WreathProduct Γ (Fin n))
    (y : distinctClassTupleSet (MulAction.orbitRel Γ Y) n) (i : Fin n) :
    (w • y).val i = w.left i • y.val (w.right⁻¹ i) :=
  rfl

/-- Measurability of `w • -` on `distinctClassTupleSet (MulAction.orbitRel Γ Y) n`. -/
instance instMeasurableConstSMulWreathDistinctClassTupleSet {Γ Y : Type*}
    [Group Γ] [MeasurableSpace Y] [MulAction Γ Y] [MeasurableConstSMul Γ Y] {n : ℕ} :
    MeasurableConstSMul (TauCeti.WreathProduct Γ (Fin n))
      (distinctClassTupleSet (MulAction.orbitRel Γ Y) n) :=
  ⟨fun w ↦ by
    have hm : Measurable (fun y : distinctClassTupleSet (MulAction.orbitRel Γ Y) n ↦
        fun i : Fin n ↦ w.left i • y.val (w.right⁻¹ i)) :=
      measurable_pi_iff.mpr fun i ↦
        (measurable_const_smul (w.left i)).comp
          ((measurable_pi_apply (w.right⁻¹ i)).comp measurable_subtypeVal)
    exact hm.subtype_mk⟩

/-- Freeness (`IsCancelSMul`) of the wreath-product action on
`distinctClassTupleSet (MulAction.orbitRel Γ Y) n` whenever `Γ ↷ Y` is free. -/
instance instIsCancelSMulWreathDistinctClassTupleSet {Γ Y : Type*}
    [Group Γ] [MulAction Γ Y] [IsCancelSMul Γ Y] {n : ℕ} :
    IsCancelSMul (TauCeti.WreathProduct Γ (Fin n))
      (distinctClassTupleSet (MulAction.orbitRel Γ Y) n) := by
  refine ⟨fun {w₁ w₂ y} h ↦ ?_⟩
  have hpi : ∀ i : Fin n,
      w₁.left i • y.val (w₁.right⁻¹ i) = w₂.left i • y.val (w₂.right⁻¹ i) := fun i ↦
    congrFun (congrArg Subtype.val h) i
  have hinv_eq : w₁.right⁻¹ = w₂.right⁻¹ := by
    apply Equiv.ext
    intro i
    by_contra hne
    apply y.property (w₁.right⁻¹ i) (w₂.right⁻¹ i) hne
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    refine ⟨(w₁.left i)⁻¹ * w₂.left i, ?_⟩
    rw [mul_smul, ← hpi i, inv_smul_smul]
  have hright : w₁.right = w₂.right := inv_injective hinv_eq
  have hleft : w₁.left = w₂.left := by
    funext i
    apply IsCancelSMul.right_cancel' (w₁.left i) (w₂.left i) (y.val (w₂.right⁻¹ i))
    calc
      w₁.left i • y.val (w₂.right⁻¹ i) = w₁.left i • y.val (w₁.right⁻¹ i) := by rw [hinv_eq]
      _ = w₂.left i • y.val (w₂.right⁻¹ i) := hpi i
  exact SemidirectProduct.ext hleft hright

/-- Orbit equivalence relation `R_n` on `distinctClassTupleSet (MulAction.orbitRel Γ Y) n`
equates two tuples iff their coordinates represent the same collection of `Q`-classes. -/
theorem orbitRel_distinctClassTupleSet_iff {Γ Y : Type*} [Group Γ] [MulAction Γ Y]
    {n : ℕ} (y z : distinctClassTupleSet (MulAction.orbitRel Γ Y) n) :
    MulAction.orbitRel (TauCeti.WreathProduct Γ (Fin n))
        (distinctClassTupleSet (MulAction.orbitRel Γ Y) n) y z ↔
      ∀ a : Y, (∃ i : Fin n, MulAction.orbitRel Γ Y (y.val i) a) ↔
        (∃ j : Fin n, MulAction.orbitRel Γ Y (z.val j) a) := by
  classical
  let Q : Setoid Y := MulAction.orbitRel Γ Y
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨w, hw⟩ a
    have hcoord : ∀ i : Fin n, Q (y.val i) (z.val (w.right⁻¹ i)) := fun i ↦ by
      have hi : y.val i = w.left i • z.val (w.right⁻¹ i) :=
          congrFun (congrArg Subtype.val hw) i |>.symm
      exact (MulAction.mem_orbit_iff).mpr ⟨w.left i, hi.symm⟩
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨w.right⁻¹ i, Q.trans (Q.symm (hcoord i)) hi⟩
    · rintro ⟨j, hj⟩
      refine ⟨w.right j, Q.trans ?_ hj⟩
      simpa using hcoord (w.right j)
  · intro hsame
    have hz_to_y : ∀ j : Fin n, ∃! i : Fin n, Q (y.val i) (z.val j) := fun j ↦ by
      obtain ⟨i, hi⟩ := (hsame (z.val j)).mpr ⟨j, Q.refl (z.val j)⟩
      refine ⟨i, hi, fun i' hi' ↦ ?_⟩
      by_contra hne
      exact y.property i' i hne (Q.trans hi' (Q.symm hi))
    have hy_to_z : ∀ i : Fin n, ∃! j : Fin n, Q (z.val j) (y.val i) := fun i ↦ by
      obtain ⟨j, hj⟩ := (hsame (y.val i)).mp ⟨i, Q.refl (y.val i)⟩
      refine ⟨j, hj, fun j' hj' ↦ ?_⟩
      by_contra hne
      exact z.property j' j hne (Q.trans hj' (Q.symm hj))
    let σfun : Fin n → Fin n := fun j ↦ (hz_to_y j).choose
    let σinv : Fin n → Fin n := fun i ↦ (hy_to_z i).choose
    let hσ : Equiv.Perm (Fin n) :=
      { toFun := σfun
        invFun := σinv
        left_inv := fun j ↦ by
          have h1 : Q (y.val (σfun j)) (z.val j) := (hz_to_y j).choose_spec.1
          have h2 : Q (z.val (σinv (σfun j))) (y.val (σfun j)) := (hy_to_z (σfun j)).choose_spec.1
          by_contra hne
          exact z.property _ _ hne (Q.trans h2 h1)
        right_inv := fun i ↦ by
          have h1 : Q (z.val (σinv i)) (y.val i) := (hy_to_z i).choose_spec.1
          have h2 : Q (y.val (σfun (σinv i))) (z.val (σinv i)) := (hz_to_y (σinv i)).choose_spec.1
          by_contra hne
          exact y.property _ _ hne (Q.trans h2 h1) }
    have hinv_rel : ∀ i : Fin n, ∃ γ : Γ, γ • z.val (hσ⁻¹ i) = y.val i := fun i ↦ by
      have hspec : Q (y.val i) (z.val (σinv i)) := Q.symm (hy_to_z i).choose_spec.1
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hspec
      simpa [hσ] using hspec
    let w : TauCeti.WreathProduct Γ (Fin n) := ⟨fun i ↦ (hinv_rel i).choose, hσ⟩
    refine ⟨w, Subtype.ext (funext fun i ↦ ?_)⟩
    exact (hinv_rel i).choose_spec

/-- The wreath-product orbit equivalence relation on
`distinctClassTupleSet (MulAction.orbitRel Γ Y) n` is a free Borel equivalence relation. -/
theorem isFreeBorel_orbitRel_distinctClassTupleSet {Γ Y : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Y] [MulAction Γ Y] [MeasurableConstSMul Γ Y] [IsCancelSMul Γ Y] (n : ℕ) :
    (MulAction.orbitRel (TauCeti.WreathProduct Γ (Fin n))
      (distinctClassTupleSet (MulAction.orbitRel Γ Y) n)).IsFreeBorel := by
  have instCntW : Countable (TauCeti.WreathProduct Γ (Fin n)) := countable_wreathProduct n
  exact isFreeBorel_of_action
    (Γ := TauCeti.WreathProduct Γ (Fin n)) rfl

/-- Reduction `Q^{\mathrm{fin}} ≤_B ⨁_{n ≥ 1} R_n` for the orbit equivalence relation
`Q = MulAction.orbitRel Γ Y` of a countable group `Γ` acting Borel-measurably on a standard
Borel space `Y`, choosing the `BorelLE`-least element of each `Q`-class met by a nonempty
finite subset `a`. -/
theorem finRel_borelReducible_disjointSum_wreath {Γ Y : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MulAction Γ Y] [MeasurableConstSMul Γ Y] :
    let Q : Setoid Y := MulAction.orbitRel Γ Y
    Q.finRel.BorelReducible
      (disjointSum (fun k : ℕ ↦ distinctClassTupleSet Q (k + 1))
        (fun k ↦ MulAction.orbitRel (TauCeti.WreathProduct Γ (Fin (k + 1)))
          (distinctClassTupleSet Q (k + 1)))) := by
  classical
  let Q : Setoid Y := MulAction.orbitRel Γ Y
  by_cases hne : Nonempty Y
  · have hQ_cber : Q.IsCountableBorel := instIsCountableBorelOrbitRel
    let R := fun k : ℕ ↦ MulAction.orbitRel (TauCeti.WreathProduct Γ (Fin (k + 1)))
      (distinctClassTupleSet Q (k + 1))
    let repFn : NonemptyBorelFinset Y → BorelFinset Y := fun a ↦
      ⟨a.toBorelFinset.toFinset.filter (fun y ↦ ∀ z ∈ a.toBorelFinset, Q y z → BorelLE y z)⟩
    have hrep_sub : ∀ {a : NonemptyBorelFinset Y} {y : Y}, y ∈ repFn a → y ∈ a := fun hy ↦
      (Finset.mem_filter.mp hy).1
    have hrep_min : ∀ {a : NonemptyBorelFinset Y} {y z : Y},
        y ∈ repFn a → z ∈ a → Q y z → BorelLE y z := @fun a y z hy hz hQyz ↦
      (Finset.mem_filter.mp hy).2 z hz hQyz
    have hrep_has_min : ∀ (a : NonemptyBorelFinset Y) {w : Y}, w ∈ a →
        ∃ y ∈ repFn a, Q w y := fun a w hw ↦ by
      let S : Set Y := {z : Y | z ∈ a ∧ Q w z}
      have hSne : S.Nonempty := ⟨w, hw, Q.refl w⟩
      have hSfin : S.Finite := (a.toBorelFinset.toFinset.finite_toSet).subset fun _ h ↦ h.1
      let m := borelMin S
      have hmS : m ∈ S := borelMin_mem hSne hSfin
      refine ⟨m, Finset.mem_filter.mpr ⟨hmS.1, fun z hz hQmz ↦ ?_⟩, hmS.2⟩
      exact borelLE_borelMin hSne hSfin ⟨hz, Q.trans hmS.2 hQmz⟩
    have hrep_pos : ∀ a : NonemptyBorelFinset Y, 0 < (repFn a).card := fun a ↦ by
      obtain ⟨w, hw⟩ := a.exists_mem
      obtain ⟨y, hy, _⟩ := hrep_has_min a hw
      exact Finset.card_pos.mpr ⟨y, hy⟩
    have hrep_distinct : ∀ (a : NonemptyBorelFinset Y) (i j : ℕ),
        i < (repFn a).card → j < (repFn a).card → i ≠ j →
        ¬ Q (finsetBorelElem i (repFn a)) (finsetBorelElem j (repFn a)) :=
      fun a i j hi hj hij hQij ↦ by
        let _ : LinearOrder Y := borelLinearOrder Y
        have hi_mem : finsetBorelElem i (repFn a) ∈ repFn a :=
          mem_iff_exists_finsetBorelElem.mpr ⟨i, hi, rfl⟩
        have hj_mem : finsetBorelElem j (repFn a) ∈ repFn a :=
          mem_iff_exists_finsetBorelElem.mpr ⟨j, hj, rfl⟩
        have hle1 : BorelLE (finsetBorelElem i (repFn a)) (finsetBorelElem j (repFn a)) :=
          hrep_min hi_mem (hrep_sub hj_mem) hQij
        have hle2 : BorelLE (finsetBorelElem j (repFn a)) (finsetBorelElem i (repFn a)) :=
          hrep_min hj_mem (hrep_sub hi_mem) (Q.symm hQij)
        have heq := borelLE_antisymm hle1 hle2
        rw [finsetBorelElem_eq_orderEmbOfFin hi, finsetBorelElem_eq_orderEmbOfFin hj] at heq
        have hfin_eq := (Finset.orderEmbOfFin (repFn a).toFinset rfl).injective heq
        exact hij (congrArg Fin.val hfin_eq)
    have hrep_meas : Measurable repFn := by
      refine measurable_borelFinset_filter NonemptyBorelFinset.measurable_toBorelFinset _ ?_
      have heq :
          {p : NonemptyBorelFinset Y × Y | ∀ z ∈ p.1.toBorelFinset, Q p.2 z → BorelLE p.2 z} =
          {p : NonemptyBorelFinset Y × Y | ∃ z ∈ p.1.toBorelFinset,
            (p, z) ∈ {q : (NonemptyBorelFinset Y × Y) × Y |
              (Q q.1.2 q.2 → BorelLE q.1.2 q.2)}ᶜ}ᶜ := by
        ext p
        simp
      rw [heq]
      refine MeasurableSet.compl (Measurable.measurableSet_exists_mem_borelFinset
        (NonemptyBorelFinset.measurable_toBorelFinset.comp measurable_fst) ?_)
      refine MeasurableSet.compl ?_
      have himp : {q : (NonemptyBorelFinset Y × Y) × Y | Q q.1.2 q.2 → BorelLE q.1.2 q.2} =
          {q : (NonemptyBorelFinset Y × Y) × Y | Q q.1.2 q.2}ᶜ ∪
            {q : (NonemptyBorelFinset Y × Y) × Y | BorelLE q.1.2 q.2} := by
        ext q
        simp [imp_iff_not_or]
      rw [himp]
      exact (hQ_cber.measurableSet_graph.preimage
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).compl.union
        ((measurable_snd.comp measurable_fst).measurableSet_borelLE measurable_snd)
    have hcard_meas : Measurable (fun a : NonemptyBorelFinset Y ↦ (repFn a).card - 1) :=
      (measurable_of_countable (fun n : ℕ ↦ n - 1)).comp
        (measurable_borelFinsetCard.comp hrep_meas)
    let Φ : NonemptyBorelFinset Y → Σ k : ℕ, distinctClassTupleSet Q (k + 1) := fun a ↦
      ⟨(repFn a).card - 1, ⟨fun i ↦ finsetBorelElem i.val (repFn a), fun i j hij ↦ by
        have hpos := hrep_pos a
        exact hrep_distinct a i.val j.val (by omega) (by omega) (Fin.val_ne_of_ne hij)⟩⟩
    have hΦ_meas : Measurable Φ := fun U hU ↦ by
      have hSigmaU : ∀ k : ℕ, ∃ V : Set (Fin (k + 1) → Y), MeasurableSet V ∧
          (@Sigma.mk ℕ (fun j ↦ distinctClassTupleSet Q (j + 1)) k) ⁻¹' U = Subtype.val ⁻¹' V :=
        fun k ↦ by
        have hsig :
            Measurable (@Sigma.mk ℕ (fun j ↦ distinctClassTupleSet Q (j + 1)) k) :=
          Measurable.of_le_map (iInf_le (fun j : ℕ ↦
            MeasurableSpace.map (@Sigma.mk ℕ (fun l ↦ distinctClassTupleSet Q (l + 1)) j)
              inferInstance) k)
        have hmk :
            MeasurableSet
              ((@Sigma.mk ℕ (fun j ↦ distinctClassTupleSet Q (j + 1)) k) ⁻¹' U) :=
          hsig hU
        rcases hmk with ⟨V, hV, hVeq⟩
        exact ⟨V, hV, hVeq.symm⟩
      choose V hV_meas hV_eq using hSigmaU
      have hpre : Φ ⁻¹' U = ⋃ k : ℕ, {a : NonemptyBorelFinset Y | (repFn a).card - 1 = k} ∩
          {a : NonemptyBorelFinset Y |
            (fun i : Fin (k + 1) ↦ finsetBorelElem i.val (repFn a)) ∈ V k} := by
        ext a
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro haU
          refine ⟨(repFn a).card - 1, rfl, ?_⟩
          have ha_mem :
              (Φ a).2 ∈ (@Sigma.mk ℕ (fun j ↦ distinctClassTupleSet Q (j + 1))
                ((repFn a).card - 1)) ⁻¹' U :=
            haU
          rw [hV_eq ((repFn a).card - 1)] at ha_mem
          exact ha_mem
        · rintro ⟨k, hk, haV⟩
          have hpos := hrep_pos a
          have hmemD : (fun i : Fin (k + 1) ↦ finsetBorelElem i.val (repFn a)) ∈
              distinctClassTupleSet Q (k + 1) := fun i j hij ↦
            hrep_distinct a i.val j.val (by omega) (by omega) (Fin.val_ne_of_ne hij)
          have ha_sub : (⟨fun i : Fin (k + 1) ↦ finsetBorelElem i.val (repFn a), hmemD⟩ :
              distinctClassTupleSet Q (k + 1)) ∈
                (@Sigma.mk ℕ (fun j ↦ distinctClassTupleSet Q (j + 1)) k) ⁻¹' U := by
            rw [hV_eq k]
            exact haV
          have hΦeq : Φ a = ⟨k, ⟨fun i : Fin (k + 1) ↦ finsetBorelElem i.val (repFn a),
              hmemD⟩⟩ := by
            refine Sigma.ext hk ?_
            subst hk
            rfl
          rwa [hΦeq]
      rw [hpre]
      refine MeasurableSet.iUnion fun k ↦ MeasurableSet.inter
        (hcard_meas (measurableSet_singleton k)) ?_
      have hg_meas : Measurable (fun a : NonemptyBorelFinset Y ↦
          fun i : Fin (k + 1) ↦ finsetBorelElem i.val (repFn a)) :=
        measurable_pi_iff.mpr fun i ↦ (measurable_finsetBorelElem i.val).comp hrep_meas
      exact hg_meas (hV_meas k)
    have hΦ_classes : ∀ (a : NonemptyBorelFinset Y) (y : Y),
        (∃ i : Fin ((repFn a).card - 1 + 1), Q ((Φ a).2.val i) y) ↔ (∃ z ∈ a, Q z y) := fun a y ↦ by
      have hpos := hrep_pos a
      constructor
      · rintro ⟨i, hi⟩
        have himem : finsetBorelElem i.val (repFn a) ∈ repFn a :=
          mem_iff_exists_finsetBorelElem.mpr ⟨i.val, by omega, rfl⟩
        exact ⟨finsetBorelElem i.val (repFn a), hrep_sub himem, hi⟩
      · rintro ⟨z, hz, hzy⟩
        obtain ⟨m, hm_rep, hzm⟩ := hrep_has_min a hz
        obtain ⟨i, hi, him⟩ := mem_iff_exists_finsetBorelElem.mp hm_rep
        refine ⟨⟨i, by omega⟩, Q.trans (Q.symm (him ▸ hzm)) hzy⟩
    have hrel_mk : ∀ {k₁ k₂ : ℕ} {d₁ : distinctClassTupleSet Q (k₁ + 1)}
        {d₂ : distinctClassTupleSet Q (k₂ + 1)} (hk : k₁ = k₂),
        R k₂ (hk ▸ d₁) d₂ ↔ ∀ y : Y, (∃ i : Fin (k₁ + 1), Q (d₁.val i) y) ↔
          (∃ j : Fin (k₂ + 1), Q (d₂.val j) y) := by
      rintro k _ d₁ d₂ rfl
      exact orbitRel_distinctClassTupleSet_iff d₁ d₂
    refine borelReducible_iff.mpr ⟨Φ, hΦ_meas, fun a b ↦ ?_⟩
    rw [finRel_iff_forall_exists, disjointSum_rel]
    constructor
    · rintro ⟨hab, hba⟩
      have hcard_eq : (Φ a).1 = (Φ b).1 := by
        have hposA := hrep_pos a
        have hposB := hrep_pos b
        have hcardAB : (repFn a).card = (repFn b).card := by
          let f : Y → Y := fun y ↦
            if hy : y ∈ repFn a then (hrep_has_min b (hab y (hrep_sub hy)).choose_spec.1).choose
            else y
          have hf_spec : ∀ y ∈ repFn a, f y ∈ repFn b ∧ Q y (f y) := fun y hy ↦ by
            have hw := (hab y (hrep_sub hy)).choose_spec
            have hm := (hrep_has_min b hw.1).choose_spec
            dsimp only [f]
            rw [dite_eq_left hy]
            exact ⟨hm.1, Q.trans hw.2 hm.2⟩
          refine Finset.card_bij (fun y _ ↦ f y) (fun y hy ↦ (hf_spec y hy).1) ?_ ?_
          · intro y₁ hy₁ y₂ hy₂ heq
            have hQ12 : Q y₁ y₂ :=
              Q.trans (hf_spec y₁ hy₁).2 (Q.symm (heq ▸ (hf_spec y₂ hy₂).2))
            exact borelLE_antisymm (hrep_min hy₁ (hrep_sub hy₂) hQ12)
              (hrep_min hy₂ (hrep_sub hy₁) (Q.symm hQ12))
          · intro w hw
            obtain ⟨z, hz, hwz⟩ := hba w (hrep_sub hw)
            obtain ⟨y, hy, hzy⟩ := hrep_has_min a hz
            refine ⟨y, hy, ?_⟩
            have hQwy : Q w (f y) := Q.trans hwz (Q.trans hzy (hf_spec y hy).2)
            exact borelLE_antisymm (hrep_min (hf_spec y hy).1 (hrep_sub hw) (Q.symm hQwy))
              (hrep_min hw (hrep_sub (hf_spec y hy).1) hQwy)
        change (repFn a).card - 1 = (repFn b).card - 1
        omega
      refine ⟨hcard_eq, ?_⟩
      change R (Φ b).1 (hcard_eq ▸ (Φ a).2) (Φ b).2
      rw [hrel_mk hcard_eq]
      intro y
      rw [hΦ_classes a y, hΦ_classes b y]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ let ⟨w, hw, hzw⟩ := hab z hz; ⟨w, hw, Q.trans (Q.symm hzw) hzy⟩,
        fun ⟨w, hw, hwy⟩ ↦ let ⟨z, hz, hwz⟩ := hba w hw; ⟨z, hz, Q.trans (Q.symm hwz) hwy⟩⟩
    · rintro ⟨h, hR⟩
      change R (Φ b).1 (h ▸ (Φ a).2) (Φ b).2 at hR
      rw [hrel_mk h] at hR
      refine ⟨fun z hz ↦ ?_, fun w hw ↦ ?_⟩
      · obtain ⟨i, hi⟩ := (hΦ_classes a z).mpr ⟨z, hz, Q.refl z⟩
        obtain ⟨j, hj⟩ := (hR z).mp ⟨i, hi⟩
        obtain ⟨w, hw, hwz⟩ := (hΦ_classes b z).mp ⟨j, hj⟩
        exact ⟨w, hw, Q.symm hwz⟩
      · obtain ⟨j, hj⟩ := (hΦ_classes b w).mpr ⟨w, hw, Q.refl w⟩
        obtain ⟨i, hi⟩ := (hR w).mpr ⟨j, hj⟩
        obtain ⟨z, hz, hzw⟩ := (hΦ_classes a w).mp ⟨i, hi⟩
        exact ⟨z, hz, Q.symm hzw⟩
  · have hemp : IsEmpty (NonemptyBorelFinset Y) :=
      ⟨fun s ↦ let ⟨y, _⟩ := s.exists_mem; (not_nonempty_iff.mp hne).elim y⟩
    refine borelReducible_iff.mpr ⟨fun s ↦ hemp.elim s, measurable_of_countable _,
      fun s _ ↦ hemp.elim s⟩

end WreathDistinctTuples

section FiniteIndexTheorem

/-- If `E ≤ F` are countable Borel equivalence relations on a standard Borel space `X`, `E` is
essentially free, and `E` has finite index in `F`, then `F` is essentially free. -/
theorem IsEssentiallyFree.of_hasFiniteIndex {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {E F : Setoid X} (hE : E.IsCountableBorel) (hF : F.IsCountableBorel)
    (hE_free : E.IsEssentiallyFree) (hEF : E.HasFiniteIndex F) : F.IsEssentiallyFree := by
  have hF_finRel : F.BorelReducible E.finRel :=
    hEF.borelReducible_finRel hE.measurableSet_graph hF
  obtain ⟨Y, instMY, instStdY, Q, hQ_free, hEQ⟩ := (isEssentiallyFree_iff E).mp hE_free
  obtain ⟨Γ, instGrp, instCnt, instAct, instMC, instCanc, rfl⟩ := (isFreeBorel_iff Q).mp hQ_free
  let Q₀ : Setoid Y := MulAction.orbitRel Γ Y
  have hQ₀_cber : Q₀.IsCountableBorel := instIsCountableBorelOrbitRel
  have hE_to_Q₀ : E.BorelReducible Q₀ := (borelBireducible_iff.mp hEQ).1
  have hEfin_to_Q₀fin : E.finRel.BorelReducible Q₀.finRel := hE_to_Q₀.finRel
  have hQ₀fin_to_sum : Q₀.finRel.BorelReducible
      (disjointSum (fun k : ℕ ↦ distinctClassTupleSet Q₀ (k + 1))
        (fun k ↦ MulAction.orbitRel (TauCeti.WreathProduct Γ (Fin (k + 1)))
          (distinctClassTupleSet Q₀ (k + 1)))) :=
    finRel_borelReducible_disjointSum_wreath
  have instStdD : ∀ k : ℕ, StandardBorelSpace (distinctClassTupleSet Q₀ (k + 1)) := fun k ↦
    standardBorelSpace_distinctClassTupleSet hQ₀_cber.measurableSet_graph (k + 1)
  have hsum_free : (disjointSum (fun k : ℕ ↦ distinctClassTupleSet Q₀ (k + 1))
      (fun k ↦ MulAction.orbitRel (TauCeti.WreathProduct Γ (Fin (k + 1)))
        (distinctClassTupleSet Q₀ (k + 1)))).IsEssentiallyFree :=
    isEssentiallyFree_disjointSum _ fun k ↦
      (isFreeBorel_orbitRel_distinctClassTupleSet (Γ := Γ) (Y := Y) (k + 1)).isEssentiallyFree
  exact (hF_finRel.trans (hEfin_to_Q₀fin.trans hQ₀fin_to_sum)).isEssentiallyFree hF hsum_free

end FiniteIndexTheorem

section Witnesses

private lemma eZero_pair_classes_eq (x : (ℕ → Bool) × Bool) :
    {q : Quotient (Setoid.comap Prod.fst TauCeti.eZero ⊓ Setoid.comap Prod.snd (⊥ : Setoid Bool)) |
        ∃ y : (ℕ → Bool) × Bool, Setoid.comap Prod.fst TauCeti.eZero x y ∧ ⟦y⟧ = q} =
      {⟦(x.1, false)⟧, ⟦(x.1, true)⟧} := by
  let E : Setoid ((ℕ → Bool) × Bool) :=
    Setoid.comap Prod.fst TauCeti.eZero ⊓ Setoid.comap Prod.snd (⊥ : Setoid Bool)
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨y, c⟩, hxy, rfl⟩
    have heq : E (y, c) (x.1, c) := ⟨TauCeti.eZero.symm hxy, rfl⟩
    cases c
    · exact Or.inl (Quotient.sound heq)
    · exact Or.inr (Quotient.sound heq)
  · rintro (rfl | rfl)
    · exact ⟨(x.1, false), TauCeti.eZero.refl x.1, rfl⟩
    · exact ⟨(x.1, true), TauCeti.eZero.refl x.1, rfl⟩

private lemma eZero_pair_classes_ne (x : ℕ → Bool) :
    (⟦(x, false)⟧ :
        Quotient (Setoid.comap Prod.fst TauCeti.eZero ⊓ Setoid.comap Prod.snd (⊥ : Setoid Bool))) ≠
      ⟦(x, true)⟧ := fun h ↦ by
  have heq := Quotient.exact h
  exact Bool.noConfusion heq.2

/-- The product relation `E₀ × Δ_Bool` on `(ℕ → Bool) × Bool` is countable Borel. -/
theorem isCountableBorel_eZero_prod_bot :
    (Setoid.comap Prod.fst TauCeti.eZero ⊓
      Setoid.comap Prod.snd (⊥ : Setoid Bool) : Setoid ((ℕ → Bool) × Bool)).IsCountableBorel := by
  let E : Setoid ((ℕ → Bool) × Bool) :=
    Setoid.comap Prod.fst TauCeti.eZero ⊓ Setoid.comap Prod.snd (⊥ : Setoid Bool)
  have hfst : Measurable (fun p : ((ℕ → Bool) × Bool) × ((ℕ → Bool) × Bool) ↦ (p.1.1, p.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  refine ⟨?_, fun ⟨x, b⟩ ↦ ?_⟩
  · have hg : {p : ((ℕ → Bool) × Bool) × ((ℕ → Bool) × Bool) | E p.1 p.2} =
        ((fun p : ((ℕ → Bool) × Bool) × ((ℕ → Bool) × Bool) ↦ (p.1.1, p.2.1)) ⁻¹'
          {q : (ℕ → Bool) × (ℕ → Bool) | TauCeti.eZero q.1 q.2}) ∩
        {p : ((ℕ → Bool) × Bool) × ((ℕ → Bool) × Bool) | p.1.2 = p.2.2} := by
      ext ⟨⟨x₁, b₁⟩, ⟨x₂, b₂⟩⟩
      rfl
    rw [hg]
    exact (TauCeti.measurableSet_eZero.preimage hfst).inter
      (measurableSet_eq_fun (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd))
  · refine ((TauCeti.instIsCountableBorelEZero.countable_equivClass x).image
        (fun y : ℕ → Bool ↦ (y, b))).mono ?_
    rintro ⟨y, c⟩ ⟨hxy, hbc⟩
    have hcb : c = b := hbc.symm
    subst hcb
    exact ⟨y, hxy, rfl⟩

/-- The collapsed extension `comap Prod.fst E₀` on `(ℕ → Bool) × Bool` is countable Borel. -/
theorem isCountableBorel_eZero_prod_fst :
    (Setoid.comap Prod.fst TauCeti.eZero : Setoid ((ℕ → Bool) × Bool)).IsCountableBorel := by
  have hfst : Measurable (fun p : ((ℕ → Bool) × Bool) × ((ℕ → Bool) × Bool) ↦ (p.1.1, p.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  refine ⟨TauCeti.measurableSet_eZero.preimage hfst, fun ⟨x, b⟩ ↦ ?_⟩
  refine ((TauCeti.instIsCountableBorelEZero.countable_equivClass x).image
      (fun y : ℕ → Bool ↦ (y, false)) |>.union
    ((TauCeti.instIsCountableBorelEZero.countable_equivClass x).image
      (fun y : ℕ → Bool ↦ (y, true)))).mono ?_
  rintro ⟨y, c⟩ hxy
  cases c
  · exact Or.inl ⟨y, hxy, rfl⟩
  · exact Or.inr ⟨y, hxy, rfl⟩

/-- The product relation `E₀ × Δ_Bool` on `(ℕ → Bool) × Bool` is Borel bireducible with the
two-copy disjoint sum `E₀ ⊕ E₀`. -/
theorem eZero_prod_bot_borelBireducible_disjointSum :
    (Setoid.comap Prod.fst TauCeti.eZero ⊓
        Setoid.comap Prod.snd (⊥ : Setoid Bool) : Setoid ((ℕ → Bool) × Bool)).BorelBireducible
      (disjointSum (fun _ : Bool ↦ ℕ → Bool) (fun _ ↦ TauCeti.eZero)) := by
  let E : Setoid ((ℕ → Bool) × Bool) :=
    Setoid.comap Prod.fst TauCeti.eZero ⊓ Setoid.comap Prod.snd (⊥ : Setoid Bool)
  let D : Setoid (Σ _ : Bool, ℕ → Bool) :=
    disjointSum (fun _ ↦ ℕ → Bool) (fun _ ↦ TauCeti.eZero)
  let Φ₀ : ((ℕ → Bool) × Bool) ≃ (Σ _ : Bool, ℕ → Bool) :=
    { toFun := fun p ↦ ⟨p.2, p.1⟩
      invFun := fun q ↦ (q.2, q.1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hΦ₀_meas : Measurable Φ₀ := fun U hU ↦ by
    have hpre : Φ₀ ⁻¹' U =
        (Prod.snd ⁻¹' ({false} : Set Bool) ∩
          (Prod.fst ⁻¹' (@Sigma.mk Bool (fun _ ↦ ℕ → Bool) false ⁻¹' U))) ∪
          (Prod.snd ⁻¹' ({true} : Set Bool) ∩
            (Prod.fst ⁻¹' (@Sigma.mk Bool (fun _ ↦ ℕ → Bool) true ⁻¹' U))) := by
      ext ⟨x, b⟩
      cases b <;> simp [Φ₀]
    rw [hpre]
    have hsig : ∀ b : Bool,
        Measurable (@Sigma.mk Bool (fun _ ↦ ℕ → Bool) b) := fun b ↦
      Measurable.of_le_map
        (iInf_le (fun c : Bool ↦ MeasurableSpace.map (Sigma.mk c) inferInstance) b)
    exact ((measurable_snd (measurableSet_singleton false)).inter
        (((hsig false) hU).preimage measurable_fst)).union
      ((measurable_snd (measurableSet_singleton true)).inter
        (((hsig true) hU).preimage measurable_fst))
  have hΦ₀_symm_meas : Measurable Φ₀.symm :=
    Measurable.of_comap_le (le_iInf fun b ↦ MeasurableSpace.comap_le_iff_le_map.2
      (measurable_id.prodMk measurable_const))
  let Φ : ((ℕ → Bool) × Bool) ≃ᵐ (Σ _ : Bool, ℕ → Bool) := ⟨Φ₀, hΦ₀_meas, hΦ₀_symm_meas⟩
  refine borelBireducible_iff.mpr
    ⟨borelReducible_iff.mpr ⟨Φ, Φ.measurable, fun ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ ↦ ?_⟩,
      borelReducible_iff.mpr ⟨Φ.symm, Φ.symm.measurable, fun ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ ↦ ?_⟩⟩
  · by_cases hb : b₁ = b₂
    · subst hb
      refine ⟨fun h ↦ (disjointSum_mk_mk (fun _ ↦ TauCeti.eZero) b₁ x₁ x₂).mpr h.1,
        fun h ↦ ⟨(disjointSum_mk_mk (fun _ ↦ TauCeti.eZero) b₁ x₁ x₂).mp h, rfl⟩⟩
    · exact ⟨fun h ↦ absurd h.2 hb, fun ⟨h, _⟩ ↦ absurd h hb⟩
  · by_cases hb : b₁ = b₂
    · subst hb
      refine ⟨fun h ↦ ⟨(disjointSum_mk_mk (fun _ ↦ TauCeti.eZero) b₁ x₁ x₂).mp h, rfl⟩,
        fun h ↦ (disjointSum_mk_mk (fun _ ↦ TauCeti.eZero) b₁ x₁ x₂).mpr h.1⟩
    · exact ⟨fun ⟨h, _⟩ ↦ absurd h hb, fun h ↦ absurd h.2 hb⟩

/-- The product relation `E₀ × Δ_Bool` on `(ℕ → Bool) × Bool` is essentially free. -/
theorem isEssentiallyFree_eZero_prod_bot :
    (Setoid.comap Prod.fst TauCeti.eZero ⊓
      Setoid.comap Prod.snd (⊥ : Setoid Bool) : Setoid ((ℕ → Bool) × Bool)).IsEssentiallyFree :=
  eZero_prod_bot_borelBireducible_disjointSum.isEssentiallyFree
    (isEssentiallyFree_disjointSum _ fun _ ↦ TauCeti.isEssentiallyFree_eZero)

/-- Finite-index extension witness on `(ℕ → Bool) × Bool`: `E₀ × Δ_Bool` has finite index in
`comap Prod.fst E₀`. -/
theorem hasFiniteIndex_eZero_pair :
    (Setoid.comap Prod.fst TauCeti.eZero ⊓ Setoid.comap Prod.snd (⊥ : Setoid Bool)).HasFiniteIndex
      (Setoid.comap Prod.fst TauCeti.eZero) := by
  refine ⟨fun {p₁ p₂} hp ↦ hp.1, fun x ↦ ?_⟩
  rw [eZero_pair_classes_eq x]
  exact (Set.finite_singleton _).insert _

/-- Every equivalence class of `comap Prod.fst E₀` on `(ℕ → Bool) × Bool` splits into exactly
two `E₀ × Δ_Bool`-classes. -/
theorem eZero_pair_classes_ncard_eq_two (x : (ℕ → Bool) × Bool) :
    {q : Quotient (Setoid.comap Prod.fst TauCeti.eZero ⊓
        Setoid.comap Prod.snd (⊥ : Setoid Bool)) |
      ∃ y : (ℕ → Bool) × Bool, Setoid.comap Prod.fst TauCeti.eZero x y ∧ ⟦y⟧ = q}.ncard =
        2 := by
  rw [eZero_pair_classes_eq x]
  exact Set.ncard_pair (eZero_pair_classes_ne x.1)

/-- The index-2 extension `Setoid.comap Prod.fst TauCeti.eZero` on `(ℕ → Bool) × Bool` is
essentially free. -/
theorem isEssentiallyFree_eZero_prod_fst :
    (Setoid.comap Prod.fst TauCeti.eZero : Setoid ((ℕ → Bool) × Bool)).IsEssentiallyFree :=
  IsEssentiallyFree.of_hasFiniteIndex isCountableBorel_eZero_prod_bot
    isCountableBorel_eZero_prod_fst isEssentiallyFree_eZero_prod_bot hasFiniteIndex_eZero_pair

/-- The product relation `E₀ × Δ_Bool` on `(ℕ → Bool) × Bool` is genuinely non-smooth. -/
theorem not_isSmooth_eZero_prod_bot :
    ¬ (Setoid.comap Prod.fst TauCeti.eZero ⊓
      Setoid.comap Prod.snd (⊥ : Setoid Bool) : Setoid ((ℕ → Bool) × Bool)).IsSmooth :=
  TauCeti.not_isSmooth_of_borelReducible_eZero (borelReducible_iff.mpr
    ⟨fun x : ℕ → Bool ↦ (x, false), measurable_id.prodMk measurable_const,
      fun _ _ ↦ ⟨fun h ↦ ⟨h, rfl⟩, fun h ↦ h.1⟩⟩)

/-- The index-2 extension `Setoid.comap Prod.fst TauCeti.eZero` is genuinely non-smooth. -/
theorem not_isSmooth_eZero_prod_fst :
    ¬ (Setoid.comap Prod.fst TauCeti.eZero : Setoid ((ℕ → Bool) × Bool)).IsSmooth :=
  TauCeti.not_isSmooth_of_borelReducible_eZero (borelReducible_iff.mpr
    ⟨fun x : ℕ → Bool ↦ (x, false), measurable_id.prodMk measurable_const, fun _ _ ↦ Iff.rfl⟩)

/-- Positive benchmark for `Setoid.finRel`: adding a point in the same `TauCeti.eZero`-class
produces an `eZero.finRel`-equivalent finite subset. -/
theorem finRel_eZero_singleton_flip_pos (x : ℕ → Bool) :
    TauCeti.eZero.finRel (NonemptyBorelFinset.singleton x)
      (NonemptyBorelFinset.pair x (PiNat.flipAt 0 x)) := by
  rw [finRel_iff_forall_exists]
  refine ⟨fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · rw [NonemptyBorelFinset.mem_singleton] at hz
    subst hz
    exact ⟨z, NonemptyBorelFinset.mem_pair.mpr (Or.inl rfl), TauCeti.eZero.refl z⟩
  · rw [NonemptyBorelFinset.mem_pair] at hw
    rcases hw with rfl | rfl
    · exact ⟨w, NonemptyBorelFinset.mem_singleton.mpr rfl, TauCeti.eZero.refl w⟩
    · exact ⟨x, NonemptyBorelFinset.mem_singleton.mpr rfl, TauCeti.eZero_flipAt 0 x⟩

/-- Negative benchmark for `Setoid.finRel`: singletons of constant `false` and constant `true`
sequences are not `eZero.finRel`-related. -/
theorem not_finRel_eZero_const_false_true :
    ¬ TauCeti.eZero.finRel (NonemptyBorelFinset.singleton (fun _ : ℕ ↦ false))
      (NonemptyBorelFinset.singleton (fun _ : ℕ ↦ true)) := by
  intro hrel
  rw [finRel_iff_forall_exists] at hrel
  obtain ⟨w, hw, hft⟩ := hrel.1 (fun _ ↦ false) (NonemptyBorelFinset.mem_singleton.mpr rfl)
  rw [NonemptyBorelFinset.mem_singleton] at hw
  subst hw
  have hfin := TauCeti.eZero_iff_finite.mp hft
  have huniv : {n : ℕ | (fun _ : ℕ ↦ false) n ≠ (fun _ : ℕ ↦ true) n} = Set.univ := by
    ext n
    simp
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- Benchmark element in `Setoid.distinctClassTupleSet TauCeti.eZero 2`: constant `false` and
constant `true` lie in distinct `E₀`-classes. -/
theorem mem_distinctClassTupleSet_eZero_two :
    (![fun _ : ℕ ↦ false, fun _ : ℕ ↦ true] : Fin 2 → ℕ → Bool) ∈
      distinctClassTupleSet TauCeti.eZero 2 := by
  intro i j hij hrel
  have hfin := TauCeti.eZero_iff_finite.mp hrel
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · have huniv : {n : ℕ | (fun _ : ℕ ↦ false) n ≠ (fun _ : ℕ ↦ true) n} = Set.univ := by
      ext n; simp
    exact Set.infinite_univ (huniv ▸ hfin)
  · have huniv : {n : ℕ | (fun _ : ℕ ↦ true) n ≠ (fun _ : ℕ ↦ false) n} = Set.univ := by
      ext n; simp
    exact Set.infinite_univ (huniv ▸ hfin)
  · exact hij rfl

end Witnesses

end Setoid
