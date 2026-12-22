module

public import PaperLib.Combinatorics.Matroid.Greedoid.Basic
public import Mathlib.Order.KrullDimension

/-!
# Finite Antimatroids, Upper Semimodular Lattices, and Pre-Antimatroids

This module develops finite antimatroids and pre-antimatroids on a ground `Finset α`,
following Korte–Lovász–Schrader (1991) and Doignon–Yoshikawa, together with their upper
semimodular lattice structure and height theory.

A family `ℱ : Set (Finset α)` on a finite ground set `E : Finset α` is an *antimatroid*
(`PaperLib.Greedoid.IsAntimatroid E ℱ`) if every member of `ℱ` is contained in `E`, `∅ ∈ ℱ`,
`E ∈ ℱ`, `ℱ` is closed under finite binary unions, and every nonempty feasible set `X ∈ ℱ`
contains an element `e ∈ X` with `X.erase e ∈ ℱ`. Every antimatroid is a greedoid
(`PaperLib.Greedoid.IsAntimatroid.isGreedoid`), and conversely a family `ℱ` is an antimatroid on
`E` if and only if it is a normal union-closed greedoid on `E`
(`PaperLib.Greedoid.isAntimatroid_iff_isGreedoid_and`).

On the subtype `↥ℱ` ordered by inclusion, `ℱ` carries a bounded lattice structure
(`PaperLib.Greedoid.IsAntimatroid.lattice`, `PaperLib.Greedoid.IsAntimatroid.boundedOrder`) with
join `X ∪ Y` and meet equal to the union of all feasible subsets of `X ∩ Y`. Covering pairs in
`↥ℱ` are single-step inclusions (`PaperLib.Greedoid.IsAntimatroid.covBy_iff`), making
`(↥ℱ, hA.lattice)` an upper modular (semimodular) lattice
(`PaperLib.Greedoid.IsAntimatroid.isUpperModularLattice`) of finite Krull dimension in which the
order height of every feasible set equals its cardinality
(`PaperLib.Greedoid.IsAntimatroid.height_coe_eq_card`).

Relaxing accessibility to the existence of at least one full-length chain from `∅` to `E` inside
`ℱ` yields *pre-antimatroids* (`PaperLib.Greedoid.IsPreAntimatroid`). The union of all full-length
chains in `ℱ` (`PaperLib.Greedoid.maxChainUnion E ℱ`) is an idempotent operator that fixes every
antimatroid, and by the Doignon–Yoshikawa theorem
(`PaperLib.Greedoid.IsPreAntimatroid.isAntimatroid_maxChainUnion`), `maxChainUnion E ℱ` is an
antimatroid whenever `IsPreAntimatroid E ℱ`.

## Main declarations

- `PaperLib.Greedoid.IsAntimatroid`, `PaperLib.Greedoid.isAntimatroid_def`,
  `PaperLib.Greedoid.isAntimatroid_iff`, `PaperLib.Greedoid.IsAntimatroid.subset_ground`,
  `PaperLib.Greedoid.IsAntimatroid.empty_mem`, `PaperLib.Greedoid.IsAntimatroid.ground_mem`,
  `PaperLib.Greedoid.IsAntimatroid.union_mem`, `PaperLib.Greedoid.IsAntimatroid.exists_erase_mem`,
  `PaperLib.Greedoid.IsAntimatroid.map_equiv`:
  antimatroid predicate and basic structural API.
- `PaperLib.Greedoid.IsAntimatroid.isGreedoid`,
  `PaperLib.Greedoid.isAntimatroid_iff_isGreedoid_and`,
  `PaperLib.Greedoid.IsAntimatroid.exists_chain`: bridges from antimatroids to greedoids and
  feasible chains.
- `PaperLib.Greedoid.IsAntimatroid.lattice`, `PaperLib.Greedoid.IsAntimatroid.boundedOrder`,
  `PaperLib.Greedoid.IsAntimatroid.coe_sup`, `PaperLib.Greedoid.IsAntimatroid.mem_inf_iff`,
  `PaperLib.Greedoid.IsAntimatroid.coe_inf_eq_sup`, `PaperLib.Greedoid.IsAntimatroid.covBy_iff`,
  `PaperLib.Greedoid.IsAntimatroid.isUpperModularLattice`,
  `PaperLib.Greedoid.IsAntimatroid.finiteDimensionalOrder`,
  `PaperLib.Greedoid.IsAntimatroid.height_coe_eq_card`: bounded upper semimodular lattice
  structure and height formula on `↥ℱ`.
- `PaperLib.Greedoid.IsPreAntimatroid`, `PaperLib.Greedoid.isPreAntimatroid_def`,
  `PaperLib.Greedoid.isPreAntimatroid_iff`, `PaperLib.Greedoid.IsPreAntimatroid.subset_ground`,
  `PaperLib.Greedoid.IsPreAntimatroid.empty_mem`, `PaperLib.Greedoid.IsPreAntimatroid.ground_mem`,
  `PaperLib.Greedoid.IsPreAntimatroid.union_mem`, `PaperLib.Greedoid.IsPreAntimatroid.exists_chain`,
  `PaperLib.Greedoid.IsPreAntimatroid.map_equiv`,
  `PaperLib.Greedoid.IsAntimatroid.isPreAntimatroid`,
  `PaperLib.Greedoid.isPreAntimatroid_iff_exists_ltSeries`: pre-antimatroid predicate and
  `LTSeries` characterization.
- `PaperLib.Greedoid.maxChainUnion`, `PaperLib.Greedoid.maxChainUnion_def`,
  `PaperLib.Greedoid.mem_maxChainUnion_iff`, `PaperLib.Greedoid.maxChainUnion_subset`,
  `PaperLib.Greedoid.IsAntimatroid.maxChainUnion_eq_self`,
  `PaperLib.Greedoid.maxChainUnion_idempotent`, `PaperLib.Greedoid.maxChainUnion_map_equiv`,
  `PaperLib.Greedoid.IsPreAntimatroid.isAntimatroid_maxChainUnion`: maximal-chain union operator
  and the Doignon–Yoshikawa theorem.
- `PaperLib.Greedoid.nonDistributiveAntimatroidFin3`,
  `PaperLib.Greedoid.strictPreAntimatroidFin3`, `PaperLib.Greedoid.nonPreAntimatroidFin2`:
  concrete non-modularity, strict pre-antimatroid, and non-pre-antimatroid separation witnesses.

## References

* Koyo Hayashi, Hiroshi Hirai, *Two flags in a semimodular lattice generate an antimatroid*,
  arXiv:2204.03188 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Greedoid

variable {α β : Type*}

/-! ### Private Helpers -/

private lemma exists_eq_insert_of_subset_of_card_eq_succ [DecidableEq α] {X Y : Finset α}
    (hXY : X ⊆ Y) (hcard : Y.card = X.card + 1) :
    ∃ x ∈ Y \ X, Y = insert x X := by
  have hscard : (Y \ X).card = 1 := by
    rw [Finset.card_sdiff_of_subset hXY, hcard, Nat.add_sub_cancel_left]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hscard
  have hxmem : x ∈ Y \ X := hx ▸ Finset.mem_singleton_self x
  refine ⟨x, hxmem, ?_⟩
  rcases Finset.mem_sdiff.mp hxmem with ⟨hxY, hxX⟩
  exact (Finset.eq_of_subset_of_card_le (Finset.insert_subset hxY hXY)
    (by rw [Finset.card_insert_of_notMem hxX, hcard])).symm

private lemma chain_card_eq {E : Finset α} {c : Fin (E.card + 1) → Finset α}
    (hc : StrictMono c) (hsub : ∀ i, c i ⊆ E) (i : Fin (E.card + 1)) :
    (c i).card = i.val := by
  let p : LTSeries ℕ :=
    ⟨E.card, fun k ↦ (c k).card, fun k ↦ Finset.card_lt_card (hc Fin.castSucc_lt_succ)⟩
  have h1 : p.head + i.val ≤ p i + (0 : Fin (E.card + 1)).val :=
    LTSeries.apply_add_index_le_apply_add_index_nat p 0 i (Fin.zero_le i)
  have h2 : p i + (Fin.last E.card).val ≤ p (Fin.last E.card) + i.val :=
    LTSeries.apply_add_index_le_apply_add_index_nat p i (Fin.last E.card) (Fin.le_last i)
  have hlast : p (Fin.last E.card) ≤ E.card := Finset.card_le_card (hsub (Fin.last E.card))
  simp only [p, RelSeries.head, Fin.val_zero, add_zero, Fin.val_last] at h1 h2 hlast
  omega

private lemma chain_zero_eq_empty {E : Finset α} {c : Fin (E.card + 1) → Finset α}
    (hc : StrictMono c) (hsub : ∀ i, c i ⊆ E) : c 0 = ∅ :=
  Finset.card_eq_zero.mp (by simpa using chain_card_eq hc hsub 0)

private lemma chain_last_eq_ground {E : Finset α} {c : Fin (E.card + 1) → Finset α}
    (hc : StrictMono c) (hsub : ∀ i, c i ⊆ E) : c (Fin.last E.card) = E :=
  Finset.eq_of_subset_of_card_le (hsub (Fin.last E.card))
    (by simpa using (chain_card_eq hc hsub (Fin.last E.card)).ge)

private lemma chain_step_insert [DecidableEq α] {E : Finset α}
    {c : Fin (E.card + 1) → Finset α} (hc : StrictMono c) (hsub : ∀ i, c i ⊆ E)
    (i : Fin E.card) :
    ∃ x ∈ c i.succ \ c i.castSucc, c i.succ = insert x (c i.castSucc) := by
  refine exists_eq_insert_of_subset_of_card_eq_succ
    (hc.monotone (Fin.castSucc_lt_succ (i := i)).le) ?_
  rw [chain_card_eq hc hsub i.succ, chain_card_eq hc hsub i.castSucc,
    Fin.val_succ, Fin.val_castSucc]

private lemma antimatroidInf_mem [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    [DecidablePred (· ∈ ℱ)] (hempty : ∅ ∈ ℱ)
    (hunion : ∀ ⦃X Y : Finset α⦄, X ∈ ℱ → Y ∈ ℱ → X ∪ Y ∈ ℱ) (X Y : Finset α) :
    (E.powerset.filter fun Z ↦ Z ∈ ℱ ∧ Z ⊆ X ∩ Y).sup id ∈ ℱ :=
  Finset.sup_mem ℱ hempty (fun _ h₁ _ h₂ ↦ hunion h₁ h₂) _ id
    fun _ hZ ↦ (Finset.mem_filter.mp hZ).2.1

private lemma antimatroidInf_subset_left [DecidableEq α] (E : Finset α) (ℱ : Set (Finset α))
    [DecidablePred (· ∈ ℱ)] (X Y : Finset α) :
    (E.powerset.filter fun Z ↦ Z ∈ ℱ ∧ Z ⊆ X ∩ Y).sup id ⊆ X :=
  Finset.sup_le fun _ hZ ↦ (Finset.mem_filter.mp hZ).2.2.trans Finset.inter_subset_left

private lemma antimatroidInf_subset_right [DecidableEq α] (E : Finset α) (ℱ : Set (Finset α))
    [DecidablePred (· ∈ ℱ)] (X Y : Finset α) :
    (E.powerset.filter fun Z ↦ Z ∈ ℱ ∧ Z ⊆ X ∩ Y).sup id ⊆ Y :=
  Finset.sup_le fun _ hZ ↦ (Finset.mem_filter.mp hZ).2.2.trans Finset.inter_subset_right

private lemma subset_antimatroidInf [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    [DecidablePred (· ∈ ℱ)] (hsub : ∀ ⦃X : Finset α⦄, X ∈ ℱ → X ⊆ E) {Z X Y : Finset α}
    (hZ : Z ∈ ℱ) (hZX : Z ⊆ X) (hZY : Z ⊆ Y) :
    Z ⊆ (E.powerset.filter fun W ↦ W ∈ ℱ ∧ W ⊆ X ∩ Y).sup id :=
  Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsub hZ), hZ, Finset.subset_inter hZX hZY⟩)

/-! ### Antimatroids: Definition, Basic API, and Greedoid Bridge -/

section Antimatroid

/-- A family `ℱ : Set (Finset α)` of subsets of a finite ground set `E : Finset α` is an
*antimatroid* if every member of `ℱ` is contained in `E`, `∅ ∈ ℱ`, `E ∈ ℱ`, `ℱ` is closed
under finite binary unions, and every nonempty feasible set `X ∈ ℱ` contains an element `e ∈ X`
such that `X.erase e ∈ ℱ`. -/
@[expose]
def IsAntimatroid [DecidableEq α] (E : Finset α) (ℱ : Set (Finset α)) : Prop :=
  (∀ ⦃X : Finset α⦄, X ∈ ℱ → X ⊆ E) ∧
    ∅ ∈ ℱ ∧
    E ∈ ℱ ∧
    (∀ ⦃X Y : Finset α⦄, X ∈ ℱ → Y ∈ ℱ → X ∪ Y ∈ ℱ) ∧
    ∀ ⦃X : Finset α⦄, X ∈ ℱ → X.Nonempty → ∃ e ∈ X, X.erase e ∈ ℱ

/-- Definitional equality for `PaperLib.Greedoid.IsAntimatroid`. -/
theorem isAntimatroid_def [DecidableEq α] (E : Finset α) (ℱ : Set (Finset α)) :
    IsAntimatroid E ℱ =
      ((∀ ⦃X : Finset α⦄, X ∈ ℱ → X ⊆ E) ∧
        ∅ ∈ ℱ ∧
        E ∈ ℱ ∧
        (∀ ⦃X Y : Finset α⦄, X ∈ ℱ → Y ∈ ℱ → X ∪ Y ∈ ℱ) ∧
        ∀ ⦃X : Finset α⦄, X ∈ ℱ → X.Nonempty → ∃ e ∈ X, X.erase e ∈ ℱ) :=
  rfl

/-- Logical characterization of `PaperLib.Greedoid.IsAntimatroid`. -/
@[grind =]
theorem isAntimatroid_iff [DecidableEq α] (E : Finset α) (ℱ : Set (Finset α)) :
    IsAntimatroid E ℱ ↔
      (∀ ⦃X : Finset α⦄, X ∈ ℱ → X ⊆ E) ∧
        ∅ ∈ ℱ ∧
        E ∈ ℱ ∧
        (∀ ⦃X Y : Finset α⦄, X ∈ ℱ → Y ∈ ℱ → X ∪ Y ∈ ℱ) ∧
        ∀ ⦃X : Finset α⦄, X ∈ ℱ → X.Nonempty → ∃ e ∈ X, X.erase e ∈ ℱ :=
  Iff.rfl

/-- Every feasible set of an antimatroid is a subset of the ground set. -/
theorem IsAntimatroid.subset_ground [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) {X : Finset α} (hX : X ∈ ℱ) : X ⊆ E :=
  hA.1 hX

/-- The empty set is feasible in every antimatroid. -/
theorem IsAntimatroid.empty_mem [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) : ∅ ∈ ℱ :=
  hA.2.1

/-- The full ground set is feasible in every antimatroid. -/
theorem IsAntimatroid.ground_mem [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) : E ∈ ℱ :=
  hA.2.2.1

/-- Every antimatroid is closed under finite binary unions. -/
theorem IsAntimatroid.union_mem [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) {X Y : Finset α} (hX : X ∈ ℱ) (hY : Y ∈ ℱ) : X ∪ Y ∈ ℱ :=
  hA.2.2.2.1 hX hY

/-- Accessibility in an antimatroid: every nonempty feasible set `X ∈ ℱ` contains an element
`e ∈ X` such that `X.erase e ∈ ℱ`. -/
theorem IsAntimatroid.exists_erase_mem [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) {X : Finset α} (hX : X ∈ ℱ) (hne : X.Nonempty) :
    ∃ e ∈ X, X.erase e ∈ ℱ :=
  hA.2.2.2.2 hX hne

/-- Transport of an antimatroid along an equivalence `e : α ≃ β`. -/
theorem IsAntimatroid.map_equiv [DecidableEq α] [DecidableEq β] {E : Finset α}
    {ℱ : Set (Finset α)} (hA : IsAntimatroid E ℱ) (e : α ≃ β) :
    IsAntimatroid (E.map e.toEmbedding) ((fun X : Finset α ↦ X.map e.toEmbedding) '' ℱ) := by
  refine ⟨?_, ⟨∅, hA.empty_mem, Finset.map_empty _⟩, ⟨E, hA.ground_mem, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩; exact Finset.map_subset_map.mpr (hA.subset_ground hX)
  · rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    exact ⟨X ∪ Y, hA.union_mem hX hY, Finset.map_union X Y⟩
  · rintro _ ⟨X, hX, rfl⟩ hne
    obtain ⟨x, hxX, hxerase⟩ := hA.exists_erase_mem hX (Finset.map_nonempty.mp hne)
    exact ⟨e x, Finset.mem_map_of_mem _ hxX, ⟨X.erase x, hxerase, by simp⟩⟩

/-- Every antimatroid is a greedoid. -/
theorem IsAntimatroid.isGreedoid [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) : IsGreedoid E ℱ := by
  classical
  refine (isGreedoid_iff E ℱ).mpr ⟨fun _ ↦ hA.subset_ground, hA.empty_mem, ?_⟩
  intro X Y hX hY hcard
  have hnot : ¬ Y ⊆ X := fun hsub ↦ (Finset.card_le_card hsub).not_gt hcard
  let candidates : Finset (Finset α) := Y.powerset.filter fun Z ↦ Z ∈ ℱ ∧ ¬ Z ⊆ X
  have hYmem : Y ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hY, hnot⟩
  obtain ⟨Z, hZmem, hZmin⟩ := Finset.exists_min_image candidates Finset.card ⟨Y, hYmem⟩
  rcases Finset.mem_filter.mp hZmem with ⟨hZpow, hZℱ, hZnot⟩
  have hZY : Z ⊆ Y := Finset.mem_powerset.mp hZpow
  have hZne : Z.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h ↦
    hZnot (h ▸ Finset.empty_subset X)
  obtain ⟨z, hzZ, hzerase⟩ := hA.exists_erase_mem hZℱ hZne
  have herase_sub_X : Z.erase z ⊆ X := by_contra fun hcon ↦
    (Finset.card_erase_lt_of_mem hzZ).not_ge <| hZmin (Z.erase z) <|
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset z Z).trans hZY),
        hzerase, hcon⟩
  have hzX : z ∉ X := fun hzX ↦ hZnot fun w hw ↦
    (eq_or_ne w z).elim (fun h ↦ h ▸ hzX) fun hwz ↦ herase_sub_X (Finset.mem_erase.mpr ⟨hwz, hw⟩)
  refine ⟨z, Finset.mem_sdiff.mpr ⟨hZY hzZ, hzX⟩, ?_⟩
  have hins_eq : insert z X = X ∪ Z := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_union]
    refine ⟨?_, ?_⟩
    · rintro (rfl | hw)
      · exact Or.inr hzZ
      · exact Or.inl hw
    · rintro (hw | hw)
      · exact Or.inr hw
      · exact (eq_or_ne w z).imp_right fun hwz ↦ herase_sub_X (Finset.mem_erase.mpr ⟨hwz, hw⟩)
  rw [hins_eq]
  exact hA.union_mem hX hZℱ

/-- A family `ℱ` on `E` is an antimatroid if and only if it is a greedoid containing `E` that is
closed under finite binary unions. -/
theorem isAntimatroid_iff_isGreedoid_and [DecidableEq α] (E : Finset α)
    (ℱ : Set (Finset α)) :
    IsAntimatroid E ℱ ↔
      IsGreedoid E ℱ ∧ E ∈ ℱ ∧ ∀ ⦃X Y : Finset α⦄, X ∈ ℱ → Y ∈ ℱ → X ∪ Y ∈ ℱ :=
  ⟨fun hA ↦ ⟨hA.isGreedoid, hA.ground_mem, fun _ _ ↦ hA.union_mem⟩,
   fun ⟨hG, hE, hunion⟩ ↦ ⟨fun _ ↦ hG.subset_ground, hG.empty_mem, hE, hunion,
     fun _ hX hne ↦ hG.exists_erase_mem hX hne⟩⟩

/-- Every feasible set `X ∈ ℱ` of an antimatroid is reached from `∅` by a chain of feasible sets
increasing by one element of `X` at each step. -/
theorem IsAntimatroid.exists_chain [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) {X : Finset α} (hX : X ∈ ℱ) :
    ∃ c : Fin (X.card + 1) → Finset α,
      c 0 = ∅ ∧
      c (Fin.last X.card) = X ∧
      (∀ i : Fin (X.card + 1), c i ∈ ℱ) ∧
      (∀ i : Fin (X.card + 1), (c i).card = i.val) ∧
      ∀ i : Fin X.card, ∃ x ∈ X \ c i.castSucc, c i.succ = insert x (c i.castSucc) :=
  hA.isGreedoid.exists_chain hX

end Antimatroid

/-! ### Semimodular Lattice Structure and Order Height -/

section LatticeStructure

/-- An antimatroid `(E, ℱ)` equips the subtype `↥ℱ` (ordered by inclusion) with a lattice
structure whose join is set union and whose meet is the union of all feasible sets contained in
the intersection. -/
@[expose, instance_reducible]
noncomputable def IsAntimatroid.lattice [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) : Lattice ↥ℱ where
  sup X Y := ⟨X.val ∪ Y.val, hA.union_mem X.property Y.property⟩
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ hXZ hYZ := Finset.union_subset hXZ hYZ
  inf X Y :=
    ⟨let _ : DecidablePred (· ∈ ℱ) := Classical.decPred (· ∈ ℱ)
     (E.powerset.filter fun Z ↦ Z ∈ ℱ ∧ Z ⊆ X.val ∩ Y.val).sup id,
     by
       let _ : DecidablePred (· ∈ ℱ) := Classical.decPred (· ∈ ℱ)
       exact antimatroidInf_mem hA.empty_mem (fun _ _ ↦ hA.union_mem) X.val Y.val⟩
  inf_le_left X Y := by
    let _ : DecidablePred (· ∈ ℱ) := Classical.decPred (· ∈ ℱ)
    exact antimatroidInf_subset_left E ℱ X.val Y.val
  inf_le_right X Y := by
    let _ : DecidablePred (· ∈ ℱ) := Classical.decPred (· ∈ ℱ)
    exact antimatroidInf_subset_right E ℱ X.val Y.val
  le_inf Z X Y hZX hZY := by
    let _ : DecidablePred (· ∈ ℱ) := Classical.decPred (· ∈ ℱ)
    exact subset_antimatroidInf (fun _ ↦ hA.subset_ground) Z.property hZX hZY

/-- An antimatroid `(E, ℱ)` equips `↥ℱ` with a `BoundedOrder` with `⊥ = ∅` and `⊤ = E`. -/
@[expose, instance_reducible]
def IsAntimatroid.boundedOrder [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) : BoundedOrder ↥ℱ where
  bot := ⟨∅, hA.empty_mem⟩
  bot_le X := Finset.empty_subset X.val
  top := ⟨E, hA.ground_mem⟩
  le_top X := hA.subset_ground X.property

/-- The bottom element of `hA.boundedOrder` has underlying `Finset α` equal to `∅`. -/
theorem IsAntimatroid.coe_bot [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) :
    ((let _ := hA.boundedOrder; ⊥ : ↥ℱ) : Finset α) = ∅ :=
  rfl

/-- The top element of `hA.boundedOrder` has underlying `Finset α` equal to `E`. -/
theorem IsAntimatroid.coe_top [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) :
    ((let _ := hA.boundedOrder; ⊤ : ↥ℱ) : Finset α) = E :=
  rfl

/-- The join in `hA.lattice` has underlying `Finset α` equal to `X.1 ∪ Y.1`. -/
theorem IsAntimatroid.coe_sup [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) (X Y : ↥ℱ) :
    ((let _ := hA.lattice; X ⊔ Y : ↥ℱ) : Finset α) = X.val ∪ Y.val :=
  rfl

/-- The meet in `hA.lattice` has underlying `Finset α` equal to the union of all feasible subsets
of `X.1 ∩ Y.1`. -/
theorem IsAntimatroid.coe_inf_eq_sup [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) (X Y : ↥ℱ) [DecidablePred (· ∈ ℱ)] :
    ((let _ := hA.lattice; X ⊓ Y : ↥ℱ) : Finset α) =
      (E.powerset.filter fun Z ↦ Z ∈ ℱ ∧ Z ⊆ X.val ∩ Y.val).sup id := by
  change (let _ : DecidablePred (· ∈ ℱ) := Classical.decPred (· ∈ ℱ)
    (E.powerset.filter fun Z ↦ Z ∈ ℱ ∧ Z ⊆ X.val ∩ Y.val).sup id) = _
  dsimp only
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Element membership characterization for the meet in `hA.lattice`: `a` lies in `X ⊓ Y` if and
only if there is a feasible set `Z ∈ ℱ` with `Z ⊆ X.1 ∩ Y.1` and `a ∈ Z`. -/
theorem IsAntimatroid.mem_inf_iff [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) (X Y : ↥ℱ) (a : α) :
    a ∈ ((let _ := hA.lattice; X ⊓ Y : ↥ℱ) : Finset α) ↔
      ∃ Z ∈ ℱ, Z ⊆ X.val ∩ Y.val ∧ a ∈ Z := by
  classical
  rw [hA.coe_inf_eq_sup, Finset.mem_sup]
  constructor
  · rintro ⟨Z, hZ, haZ⟩
    rcases Finset.mem_filter.mp hZ with ⟨_, hZℱ, hZsub⟩
    exact ⟨Z, hZℱ, hZsub, haZ⟩
  · rintro ⟨Z, hZℱ, hZsub, haZ⟩
    exact ⟨Z, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hA.subset_ground hZℱ), hZℱ, hZsub⟩, haZ⟩

/-- Covering pairs in an antimatroid `↥ℱ` are precisely single-element inclusions:
`X ⋖ Y` if and only if `X.1 ⊂ Y.1` and `#Y.1 = #X.1 + 1`. -/
theorem IsAntimatroid.covBy_iff [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) (X Y : ↥ℱ) :
    X ⋖ Y ↔ X.val ⊂ Y.val ∧ Y.val.card = X.val.card + 1 := by
  constructor
  · intro hcov
    refine ⟨hcov.lt, ?_⟩
    obtain ⟨y, hy, hins⟩ :=
        hA.isGreedoid.augment X.property Y.property (Finset.card_lt_card hcov.lt)
    rcases Finset.mem_sdiff.mp hy with ⟨hyY, hyX⟩
    let Z : ↥ℱ := ⟨insert y X.val, hins⟩
    have hXZ : X < Z := Finset.ssubset_insert hyX
    have hZY : Z ≤ Y := Finset.insert_subset hyY hcov.lt.le
    have hZeq : Z = Y := hZY.lt_or_eq.resolve_left (hcov.2 hXZ)
    have hYeq : Y.val = insert y X.val := congrArg Subtype.val hZeq.symm
    rw [hYeq, Finset.card_insert_of_notMem hyX]
  · rintro ⟨hXY, hcard⟩
    refine ⟨hXY, fun Z hXZ hZY ↦ ?_⟩
    have h1 := Finset.card_lt_card hXZ
    have h2 := Finset.card_lt_card hZY
    omega

/-- The lattice `(↥ℱ, hA.lattice)` of feasible sets of an antimatroid is upper modular
(semimodular). -/
theorem IsAntimatroid.isUpperModularLattice [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) : @IsUpperModularLattice ↥ℱ hA.lattice := by
  let _ := hA.lattice
  refine ⟨fun {X Y} hcov ↦ ?_⟩
  obtain ⟨hinf_lt, hcard⟩ := (hA.covBy_iff (X ⊓ Y) X).mp hcov
  obtain ⟨x, hx, hXeq⟩ := exists_eq_insert_of_subset_of_card_eq_succ hinf_lt.le hcard
  rcases Finset.mem_sdiff.mp hx with ⟨_, _⟩
  have hinf_sub_Y : (X ⊓ Y : ↥ℱ).val ⊆ Y.val := (inf_le_right : X ⊓ Y ≤ Y)
  have hxY : x ∉ Y.val := fun hxY ↦ hcov.lt.not_ge <| le_inf le_rfl
    (show X.val ⊆ Y.val from hXeq ▸ Finset.insert_subset hxY hinf_sub_Y)
  have hsup_eq : (X ⊔ Y : ↥ℱ).val = insert x Y.val := by
    rw [hA.coe_sup, hXeq, Finset.insert_union, Finset.union_eq_right.mpr hinf_sub_Y]
  refine (hA.covBy_iff Y (X ⊔ Y)).mpr ⟨?_, by rw [hsup_eq, Finset.card_insert_of_notMem hxY]⟩
  rw [hsup_eq]
  exact Finset.ssubset_insert hxY

private lemma ltSeries_of_antimatroid_between [DecidableEq α] {E : Finset α}
    {ℱ : Set (Finset α)} (hA : IsAntimatroid E ℱ) :
    ∀ (k : ℕ) {X Y : ↥ℱ}, X ≤ Y → Y.val.card - X.val.card = k →
      ∃ s : LTSeries ↥ℱ, s.head = X ∧ s.last = Y ∧ s.length = k
  | 0, X, Y, hXY, hdiff => by
      have hcard : Y.val.card ≤ X.val.card := by omega
      exact ⟨RelSeries.singleton _ X, rfl,
        Subtype.ext (Finset.eq_of_subset_of_card_le hXY hcard), rfl⟩
  | k + 1, X, Y, hXY, hdiff => by
      have hlt : X.val.card < Y.val.card := by have hle := Finset.card_le_card hXY; omega
      obtain ⟨y, hy, hins⟩ := hA.isGreedoid.augment X.property Y.property hlt
      rcases Finset.mem_sdiff.mp hy with ⟨hyY, hyX⟩
      let X' : ↥ℱ := ⟨insert y X.val, hins⟩
      have hXX' : X < X' := Finset.ssubset_insert hyX
      have hX'Y : X' ≤ Y := Finset.insert_subset hyY hXY
      have hdiff' : Y.val.card - X'.val.card = k := by
        simp only [X', Finset.card_insert_of_notMem hyX]; omega
      obtain ⟨s, hshead, hslast, hslen⟩ := ltSeries_of_antimatroid_between hA k hX'Y hdiff'
      exact ⟨s.cons X (hshead ▸ hXX'), rfl, by simpa using hslast, by simp [hslen]⟩

private lemma length_le_last_card {ℱ : Set (Finset α)} (p : LTSeries ↥ℱ) :
    p.length ≤ (p.last).val.card := by
  let q : LTSeries ℕ := p.map (fun X : ↥ℱ ↦ X.val.card) (fun _ _ h ↦ Finset.card_lt_card h)
  have hq : q.head + q.length ≤ q.last := LTSeries.head_add_length_le_nat q
  change (p.head).val.card + p.length ≤ (p.last).val.card at hq
  omega

/-- The poset `↥ℱ` of feasible sets of an antimatroid has finite Krull dimension. -/
theorem IsAntimatroid.finiteDimensionalOrder [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) : FiniteDimensionalOrder ↥ℱ := by
  let botF : ↥ℱ := ⟨∅, hA.empty_mem⟩
  let topF : ↥ℱ := ⟨E, hA.ground_mem⟩
  have hle : botF ≤ topF := Finset.empty_subset E
  obtain ⟨s, _, _, hslen⟩ := ltSeries_of_antimatroid_between hA E.card hle (by simp [botF, topF])
  exact ⟨⟨s, fun y ↦ hslen ▸ (length_le_last_card y).trans
    (Finset.card_le_card (hA.subset_ground y.last.property))⟩⟩

/-- In the poset `↥ℱ` of feasible sets of an antimatroid, the order height of every feasible set
`X : ↥ℱ` equals its cardinality `#X.1`. -/
theorem IsAntimatroid.height_coe_eq_card [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) (X : ↥ℱ) :
    Order.height X = (X.val.card : ℕ∞) := by
  apply le_antisymm
  · exact Order.height_le_iff.mpr fun p hlast ↦
      Nat.cast_le.mpr ((length_le_last_card p).trans (Finset.card_le_card hlast))
  · let botF : ↥ℱ := ⟨∅, hA.empty_mem⟩
    have hle : botF ≤ X := Finset.empty_subset X.val
    obtain ⟨s, _, hslast, hslen⟩ :=
        ltSeries_of_antimatroid_between hA X.val.card hle (by simp [botF])
    calc
      (X.val.card : ℕ∞) = s.length := by rw [hslen]
      _ ≤ Order.height s.last := Order.length_le_height_last
      _ = Order.height X := by rw [hslast]

end LatticeStructure

/-! ### Pre-Antimatroids and the Doignon–Yoshikawa Theorem -/

section PreAntimatroid

/-- A family `ℱ : Set (Finset α)` on a finite ground set `E : Finset α` is a *pre-antimatroid*
if every member of `ℱ` is contained in `E`, `∅ ∈ ℱ`, `E ∈ ℱ`, `ℱ` is closed under finite binary
unions, and `ℱ` contains at least one strictly increasing chain of length `#E`. -/
@[expose]
def IsPreAntimatroid [DecidableEq α] (E : Finset α) (ℱ : Set (Finset α)) : Prop :=
  (∀ ⦃X : Finset α⦄, X ∈ ℱ → X ⊆ E) ∧
    ∅ ∈ ℱ ∧
    E ∈ ℱ ∧
    (∀ ⦃X Y : Finset α⦄, X ∈ ℱ → Y ∈ ℱ → X ∪ Y ∈ ℱ) ∧
    ∃ c : Fin (E.card + 1) → Finset α, StrictMono c ∧ ∀ i, c i ∈ ℱ

/-- Definitional equality for `PaperLib.Greedoid.IsPreAntimatroid`. -/
theorem isPreAntimatroid_def [DecidableEq α] (E : Finset α) (ℱ : Set (Finset α)) :
    IsPreAntimatroid E ℱ =
      ((∀ ⦃X : Finset α⦄, X ∈ ℱ → X ⊆ E) ∧
        ∅ ∈ ℱ ∧
        E ∈ ℱ ∧
        (∀ ⦃X Y : Finset α⦄, X ∈ ℱ → Y ∈ ℱ → X ∪ Y ∈ ℱ) ∧
        ∃ c : Fin (E.card + 1) → Finset α, StrictMono c ∧ ∀ i, c i ∈ ℱ) :=
  rfl

/-- Logical characterization of `PaperLib.Greedoid.IsPreAntimatroid`. -/
@[grind =]
theorem isPreAntimatroid_iff [DecidableEq α] (E : Finset α) (ℱ : Set (Finset α)) :
    IsPreAntimatroid E ℱ ↔
      (∀ ⦃X : Finset α⦄, X ∈ ℱ → X ⊆ E) ∧
        ∅ ∈ ℱ ∧
        E ∈ ℱ ∧
        (∀ ⦃X Y : Finset α⦄, X ∈ ℱ → Y ∈ ℱ → X ∪ Y ∈ ℱ) ∧
        ∃ c : Fin (E.card + 1) → Finset α, StrictMono c ∧ ∀ i, c i ∈ ℱ :=
  Iff.rfl

/-- Every feasible set of a pre-antimatroid is a subset of the ground set. -/
theorem IsPreAntimatroid.subset_ground [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hP : IsPreAntimatroid E ℱ) {X : Finset α} (hX : X ∈ ℱ) : X ⊆ E :=
  hP.1 hX

/-- The empty set belongs to every pre-antimatroid. -/
theorem IsPreAntimatroid.empty_mem [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hP : IsPreAntimatroid E ℱ) : ∅ ∈ ℱ :=
  hP.2.1

/-- The full ground set belongs to every pre-antimatroid. -/
theorem IsPreAntimatroid.ground_mem [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hP : IsPreAntimatroid E ℱ) : E ∈ ℱ :=
  hP.2.2.1

/-- Every pre-antimatroid is closed under finite binary unions. -/
theorem IsPreAntimatroid.union_mem [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hP : IsPreAntimatroid E ℱ) {X Y : Finset α} (hX : X ∈ ℱ) (hY : Y ∈ ℱ) : X ∪ Y ∈ ℱ :=
  hP.2.2.2.1 hX hY

/-- Every pre-antimatroid admits a strictly increasing chain of length `#E` in `ℱ`. -/
theorem IsPreAntimatroid.exists_chain [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hP : IsPreAntimatroid E ℱ) :
    ∃ c : Fin (E.card + 1) → Finset α, StrictMono c ∧ ∀ i, c i ∈ ℱ :=
  hP.2.2.2.2

/-- Transport of a pre-antimatroid along an equivalence `e : α ≃ β`. -/
theorem IsPreAntimatroid.map_equiv [DecidableEq α] [DecidableEq β] {E : Finset α}
    {ℱ : Set (Finset α)} (hP : IsPreAntimatroid E ℱ) (e : α ≃ β) :
    IsPreAntimatroid (E.map e.toEmbedding) ((fun X : Finset α ↦ X.map e.toEmbedding) '' ℱ) := by
  refine ⟨?_, ⟨∅, hP.empty_mem, Finset.map_empty _⟩, ⟨E, hP.ground_mem, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact Finset.map_subset_map.mpr (hP.subset_ground hX)
  · rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    exact ⟨X ∪ Y, hP.union_mem hX hY, Finset.map_union X Y⟩
  · obtain ⟨c, hc, hcmem⟩ := hP.exists_chain
    let c' : Fin ((E.map e.toEmbedding).card + 1) → Finset β :=
      fun i ↦ (c (Fin.cast (by rw [Finset.card_map]) i)).map e.toEmbedding
    refine ⟨c', fun i j hij ↦ ?_, fun i ↦ ⟨c _, hcmem _, rfl⟩⟩
    exact Finset.map_ssubset_map.mpr (hc (Fin.cast_strictMono _ hij))

/-- Every antimatroid is a pre-antimatroid. -/
theorem IsAntimatroid.isPreAntimatroid [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hA : IsAntimatroid E ℱ) : IsPreAntimatroid E ℱ := by
  refine ⟨fun _ ↦ hA.subset_ground, hA.empty_mem, hA.ground_mem, fun _ _ ↦ hA.union_mem, ?_⟩
  obtain ⟨c, _, _, hcmem, _, hcstep⟩ := hA.exists_chain hA.ground_mem
  refine ⟨c, Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_, hcmem⟩
  obtain ⟨x, hx, hins⟩ := hcstep i
  rw [hins]
  exact Finset.ssubset_insert (Finset.mem_sdiff.mp hx).2

/-- A family `ℱ` on `E` is a pre-antimatroid if and only if every member of `ℱ` is a subset of
`E`, `ℱ` is closed under finite binary unions, and `↥ℱ` admits an `LTSeries` of length `#E`. -/
theorem isPreAntimatroid_iff_exists_ltSeries [DecidableEq α] (E : Finset α)
    (ℱ : Set (Finset α)) :
    IsPreAntimatroid E ℱ ↔
      (∀ ⦃X : Finset α⦄, X ∈ ℱ → X ⊆ E) ∧
        (∀ ⦃X Y : Finset α⦄, X ∈ ℱ → Y ∈ ℱ → X ∪ Y ∈ ℱ) ∧
        ∃ s : LTSeries ↥ℱ, s.length = E.card := by
  constructor
  · intro hP
    obtain ⟨c, hc, hcmem⟩ := hP.exists_chain
    refine ⟨fun _ ↦ hP.subset_ground, fun _ _ ↦ hP.union_mem,
      ⟨LTSeries.mk E.card (fun i ↦ ⟨c i, hcmem i⟩) (fun _ _ hij ↦ hc hij), rfl⟩⟩
  · rintro ⟨hsub, hunion, s, hslen⟩
    let c : Fin (E.card + 1) → Finset α := fun i ↦ (s (Fin.cast (by rw [hslen]) i)).val
    have hc : StrictMono c := fun i j hij ↦ s.strictMono (Fin.cast_strictMono _ hij)
    have hcmem : ∀ i, c i ∈ ℱ := fun i ↦ (s _).property
    have h0 : c 0 = ∅ := chain_zero_eq_empty hc fun i ↦ hsub (hcmem i)
    have hlast : c (Fin.last E.card) = E := chain_last_eq_ground hc fun i ↦ hsub (hcmem i)
    exact ⟨hsub, h0 ▸ hcmem 0, hlast ▸ hcmem (Fin.last E.card), hunion, c, hc, hcmem⟩

/-- The union of all full-length chains in `ℱ`: the set of members `X ∈ ℱ` that lie on some
strictly increasing chain of length `#E` in `ℱ`. -/
@[expose]
def maxChainUnion (E : Finset α) (ℱ : Set (Finset α)) : Set (Finset α) :=
  {X ∈ ℱ | ∃ c : Fin (E.card + 1) → Finset α, StrictMono c ∧ (∀ i, c i ∈ ℱ) ∧ X ∈ Set.range c}

/-- Definitional equality for `PaperLib.Greedoid.maxChainUnion`. -/
theorem maxChainUnion_def (E : Finset α) (ℱ : Set (Finset α)) :
    maxChainUnion E ℱ =
      {X ∈ ℱ | ∃ c : Fin (E.card + 1) → Finset α,
        StrictMono c ∧ (∀ i, c i ∈ ℱ) ∧ X ∈ Set.range c} :=
  rfl

/-- Membership characterization for `PaperLib.Greedoid.maxChainUnion`. -/
@[grind =]
theorem mem_maxChainUnion_iff (E : Finset α) (ℱ : Set (Finset α))
    (X : Finset α) :
    X ∈ maxChainUnion E ℱ ↔
      X ∈ ℱ ∧ ∃ c : Fin (E.card + 1) → Finset α,
        StrictMono c ∧ (∀ i, c i ∈ ℱ) ∧ X ∈ Set.range c :=
  Iff.rfl

/-- Every member of `maxChainUnion E ℱ` belongs to `ℱ`. -/
theorem maxChainUnion_subset (E : Finset α) (ℱ : Set (Finset α)) :
    maxChainUnion E ℱ ⊆ ℱ :=
  fun _ hX ↦ hX.1

/-- For any antimatroid `(E, ℱ)`, `maxChainUnion E ℱ = ℱ`. -/
theorem IsAntimatroid.maxChainUnion_eq_self [DecidableEq α] {E : Finset α}
    {ℱ : Set (Finset α)} (hA : IsAntimatroid E ℱ) :
    maxChainUnion E ℱ = ℱ := by
  refine Set.Subset.antisymm (maxChainUnion_subset E ℱ) fun X hX ↦ ⟨hX, ?_⟩
  let botF : ↥ℱ := ⟨∅, hA.empty_mem⟩
  let XF : ↥ℱ := ⟨X, hX⟩
  let topF : ↥ℱ := ⟨E, hA.ground_mem⟩
  have hbotX : botF ≤ XF := Finset.empty_subset X
  have hXtop : XF ≤ topF := hA.subset_ground hX
  obtain ⟨s₁, _, hs₁last, hs₁len⟩ :=
    ltSeries_of_antimatroid_between hA X.card hbotX (by simp [botF, XF])
  obtain ⟨s₂, hs₂head, _, hs₂len⟩ :=
    ltSeries_of_antimatroid_between hA (E.card - X.card) hXtop (by simp [XF, topF])
  let s : LTSeries ↥ℱ := s₁.smash s₂ (hs₁last.trans hs₂head.symm)
  have hslen : s.length = E.card := by
    have hle := Finset.card_le_card (hA.subset_ground hX)
    simp only [s, RelSeries.smash_length, hs₁len, hs₂len]
    omega
  refine ⟨fun i ↦ (s (Fin.cast (by rw [hslen]) i)).val,
    fun _ _ hij ↦ s.strictMono (Fin.cast_strictMono _ hij), fun i ↦ (s _).property, ?_⟩
  let idx : Fin (s.length + 1) :=
    (Fin.last s₁.length).castLE (Nat.add_le_add_right (Nat.le_add_right s₁.length s₂.length) 1)
  refine ⟨Fin.cast (congrArg (· + 1) hslen) idx, ?_⟩
  have hcast : Fin.cast (by rw [hslen]) (Fin.cast (congrArg (· + 1) hslen) idx) = idx :=
    Fin.ext rfl
  dsimp only; rw [hcast]
  change (s ((Fin.last s₁.length).castLE _)).val = X
  rw [RelSeries.smash_castLE]
  exact congrArg Subtype.val hs₁last

/-- `maxChainUnion E` is idempotent on arbitrary set families `ℱ`. -/
theorem maxChainUnion_idempotent (E : Finset α) (ℱ : Set (Finset α)) :
    maxChainUnion E (maxChainUnion E ℱ) = maxChainUnion E ℱ :=
  Set.Subset.antisymm (maxChainUnion_subset E _) fun _ ⟨hX, c, hc, hcmem, hXrange⟩ ↦
    ⟨⟨hX, c, hc, hcmem, hXrange⟩, c, hc, fun i ↦ ⟨hcmem i, c, hc, hcmem, ⟨i, rfl⟩⟩, hXrange⟩

/-- `maxChainUnion` commutes with transport along an equivalence `e : α ≃ β`. -/
theorem maxChainUnion_map_equiv (E : Finset α)
    (ℱ : Set (Finset α)) (e : α ≃ β) :
    maxChainUnion (E.map e.toEmbedding) ((fun X : Finset α ↦ X.map e.toEmbedding) '' ℱ) =
      (fun X : Finset α ↦ X.map e.toEmbedding) '' maxChainUnion E ℱ := by
  ext Y
  simp only [mem_maxChainUnion_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨X, hX, rfl⟩, c', hc', hc'mem, i, hi⟩
    let c : Fin (E.card + 1) → Finset α :=
      fun k ↦ (c' (Fin.cast (by rw [Finset.card_map]) k)).map e.symm.toEmbedding
    have hcmem : ∀ k, c k ∈ ℱ := fun k ↦ by
      obtain ⟨Z, hZ, hZk⟩ := hc'mem (Fin.cast (by rw [Finset.card_map]) k)
      exact (show c k = Z by simp only [c, ← hZk]; ext a; simp) ▸ hZ
    let i' : Fin (E.card + 1) := Fin.cast (by rw [Finset.card_map]) i
    have hcast : Fin.cast (by rw [Finset.card_map]) i' = i := Fin.ext rfl
    have hXi : c i' = X := by simp only [c, hcast, hi]; ext a; simp
    exact ⟨X, ⟨hX, c, fun _ _ hkl ↦ Finset.map_ssubset_map.mpr (hc' (Fin.cast_strictMono _ hkl)),
      hcmem, ⟨i', hXi⟩⟩, rfl⟩
  · rintro ⟨X, ⟨hX, c, hc, hcmem, i, rfl⟩, rfl⟩
    let c' : Fin ((E.map e.toEmbedding).card + 1) → Finset β :=
      fun k ↦ (c (Fin.cast (by rw [Finset.card_map]) k)).map e.toEmbedding
    let i' : Fin ((E.map e.toEmbedding).card + 1) := Fin.cast (by rw [Finset.card_map]) i
    have hcast : Fin.cast (by rw [Finset.card_map]) i' = i := Fin.ext rfl
    exact ⟨⟨c i, hX, rfl⟩, c',
      fun _ _ hkl ↦ Finset.map_ssubset_map.mpr (hc (Fin.cast_strictMono _ hkl)),
      fun k ↦ ⟨c _, hcmem _, rfl⟩, ⟨i', by simp [c', hcast]⟩⟩

private lemma ltSeries_union_chain_step [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hP : IsPreAntimatroid E ℱ) {Z : Finset α} (hZ : Z ∈ ℱ)
    {c : Fin (E.card + 1) → Finset α} (hc : StrictMono c) (hcmem : ∀ i, c i ∈ ℱ) :
    ∀ k : Fin (E.card + 1),
      ∃ s : LTSeries ↥ℱ,
        s.head = ⟨Z, hZ⟩ ∧
        s.last = ⟨Z ∪ c k, hP.union_mem hZ (hcmem k)⟩ ∧
        s.length = (Z ∪ c k).card - Z.card := by
  intro k
  induction k using Fin.induction with
  | zero =>
    have h0 : c 0 = ∅ := chain_zero_eq_empty hc fun i ↦ hP.subset_ground (hcmem i)
    exact ⟨RelSeries.singleton _ ⟨Z, hZ⟩, rfl, by ext x; simp [h0], by simp [h0]⟩
  | succ j ih =>
    obtain ⟨s, hshead, hslast, hslen⟩ := ih
    obtain ⟨x, _, hstep⟩ := chain_step_insert hc (fun i ↦ hP.subset_ground (hcmem i)) j
    have hunion : Z ∪ c j.succ = insert x (Z ∪ c j.castSucc) := by rw [hstep, Finset.union_insert]
    by_cases hxmem : x ∈ Z ∪ c j.castSucc
    · have heq : Z ∪ c j.succ = Z ∪ c j.castSucc := by rw [hunion, Finset.insert_eq_of_mem hxmem]
      exact ⟨s, hshead, hslast.trans (Subtype.ext heq.symm), by rw [hslen, heq]⟩
    · let newLast : ↥ℱ := ⟨Z ∪ c j.succ, hP.union_mem hZ (hcmem j.succ)⟩
      have hlt : s.last < newLast := by
        rw [hslast]; change Z ∪ c j.castSucc ⊂ Z ∪ c j.succ; rw [hunion]
        exact Finset.ssubset_insert hxmem
      refine ⟨s.snoc newLast hlt, by simpa using hshead, RelSeries.last_snoc _ _ _, ?_⟩
      have hcard : (Z ∪ c j.succ).card = (Z ∪ c j.castSucc).card + 1 := by
        rw [hunion, Finset.card_insert_of_notMem hxmem]
      have hsub := Finset.card_le_card (Finset.subset_union_left : Z ⊆ Z ∪ c j.castSucc)
      rw [RelSeries.snoc_length, hslen, hcard]
      omega

/-- **Doignon–Yoshikawa Theorem**: If `(E, ℱ)` is a pre-antimatroid, then `maxChainUnion E ℱ`
is an antimatroid on `E`. -/
theorem IsPreAntimatroid.isAntimatroid_maxChainUnion [DecidableEq α] {E : Finset α}
    {ℱ : Set (Finset α)} (hP : IsPreAntimatroid E ℱ) :
    IsAntimatroid E (maxChainUnion E ℱ) := by
  refine ⟨fun X hX ↦ hP.subset_ground hX.1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, hcmem⟩ := hP.exists_chain
    exact ⟨hP.empty_mem, c, hc, hcmem,
      ⟨0, chain_zero_eq_empty hc fun i ↦ hP.subset_ground (hcmem i)⟩⟩
  · obtain ⟨c, hc, hcmem⟩ := hP.exists_chain
    exact ⟨hP.ground_mem, c, hc, hcmem,
      ⟨Fin.last E.card, chain_last_eq_ground hc fun i ↦ hP.subset_ground (hcmem i)⟩⟩
  · rintro X Y ⟨hX, c₁, hc₁, hc₁mem, i₀, rfl⟩ ⟨hY, c₂, hc₂, hc₂mem, j₀, rfl⟩
    have hU : c₁ i₀ ∪ c₂ j₀ ∈ ℱ := hP.union_mem hX hY
    refine ⟨hU, ?_⟩
    obtain ⟨s₂, hs₂head, hs₂last, hs₂len⟩ := ltSeries_union_chain_step hP hX hc₂ hc₂mem j₀
    obtain ⟨s₃, hs₃head, _, hs₃len⟩ :=
      ltSeries_union_chain_step hP hU hc₁ hc₁mem (Fin.last E.card)
    have hU_eq_E : (c₁ i₀ ∪ c₂ j₀) ∪ c₁ (Fin.last E.card) = E := by
      rw [chain_last_eq_ground hc₁ fun i ↦ hP.subset_ground (hc₁mem i)]
      exact Finset.union_eq_right.mpr
        (Finset.union_subset (hP.subset_ground hX) (hP.subset_ground hY))
    let s₀ : LTSeries ↥ℱ :=
      LTSeries.mk E.card (fun i ↦ ⟨c₁ i, hc₁mem i⟩) (fun _ _ hij ↦ hc₁ hij)
    let s₁ : LTSeries ↥ℱ := s₀.take i₀
    have hs₁last : s₁.last = ⟨c₁ i₀, hX⟩ := RelSeries.last_take s₀ i₀
    have hs₁len : s₁.length = (c₁ i₀).card :=
      (chain_card_eq hc₁ (fun i ↦ hP.subset_ground (hc₁mem i)) i₀).symm
    let s₁₂ : LTSeries ↥ℱ := s₁.smash s₂ (hs₁last.trans hs₂head.symm)
    have hs₁₂last : s₁₂.last = ⟨c₁ i₀ ∪ c₂ j₀, hU⟩ := by simpa [s₁₂] using hs₂last
    let s : LTSeries ↥ℱ := s₁₂.smash s₃ (hs₁₂last.trans hs₃head.symm)
    have hslen : s.length = E.card := by
      have hsub1 := Finset.card_le_card (Finset.subset_union_left : c₁ i₀ ⊆ c₁ i₀ ∪ c₂ j₀)
      have hsub2 := Finset.card_le_card (hP.subset_ground hU)
      simp only [s, s₁₂, RelSeries.smash_length, hs₁len, hs₂len, hs₃len, hU_eq_E]
      omega
    refine ⟨fun i ↦ (s (Fin.cast (by rw [hslen]) i)).val,
      fun _ _ hij ↦ s.strictMono (Fin.cast_strictMono _ hij), fun i ↦ (s _).property, ?_⟩
    let idx : Fin (s.length + 1) :=
      (Fin.last s₁₂.length).castLE (Nat.add_le_add_right (Nat.le_add_right s₁₂.length s₃.length) 1)
    refine ⟨Fin.cast (congrArg (· + 1) hslen) idx, ?_⟩
    have hcast : Fin.cast (by rw [hslen]) (Fin.cast (congrArg (· + 1) hslen) idx) = idx :=
      Fin.ext rfl
    dsimp only; rw [hcast]
    change (s ((Fin.last s₁₂.length).castLE _)).val = c₁ i₀ ∪ c₂ j₀
    rw [RelSeries.smash_castLE]
    exact congrArg Subtype.val hs₁₂last
  · rintro X ⟨hX, c, hc, hcmem, i, rfl⟩ hne
    have hcard : (c i).card = i.val :=
      chain_card_eq hc (fun k ↦ hP.subset_ground (hcmem k)) i
    have hpos : 0 < i.val := hcard ▸ Finset.card_pos.mpr hne
    let j : Fin E.card := ⟨i.val - 1, by omega⟩
    have hj : j.succ = i := Fin.ext (by simp [j]; omega)
    obtain ⟨e, he, hins⟩ := chain_step_insert hc (fun k ↦ hP.subset_ground (hcmem k)) j
    rw [hj] at he hins
    rcases Finset.mem_sdiff.mp he with ⟨heci, hepred⟩
    exact ⟨e, heci, (hins ▸ Finset.erase_insert hepred).symm ▸
      ⟨hcmem j.castSucc, c, hc, hcmem, ⟨j.castSucc, rfl⟩⟩⟩

end PreAntimatroid

/-! ### Concrete Witnesses -/

section Witnesses

/-- The family `{∅, {0}, {1}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}` on `Fin 3` (all subsets except
`{2}`), witnessing an antimatroid whose lattice of feasible sets is upper semimodular yet not
modular (and hence not distributive). -/
@[expose]
def nonDistributiveAntimatroidFin3 : Set (Finset (Fin 3)) :=
  {∅, ({0} : Finset (Fin 3)), ({1} : Finset (Fin 3)), ({0, 1} : Finset (Fin 3)),
    ({0, 2} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3)), ({0, 1, 2} : Finset (Fin 3))}

/-- Definitional equality for `PaperLib.Greedoid.nonDistributiveAntimatroidFin3`. -/
theorem nonDistributiveAntimatroidFin3_def :
    nonDistributiveAntimatroidFin3 =
      {∅, ({0} : Finset (Fin 3)), ({1} : Finset (Fin 3)), ({0, 1} : Finset (Fin 3)),
        ({0, 2} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3)), ({0, 1, 2} : Finset (Fin 3))} :=
  rfl

/-- Membership characterization for `PaperLib.Greedoid.nonDistributiveAntimatroidFin3`. -/
@[simp, grind =]
theorem mem_nonDistributiveAntimatroidFin3_iff (X : Finset (Fin 3)) :
    X ∈ nonDistributiveAntimatroidFin3 ↔
      X = ∅ ∨ X = {0} ∨ X = {1} ∨ X = {0, 1} ∨ X = {0, 2} ∨ X = {1, 2} ∨ X = {0, 1, 2} :=
  Iff.rfl

/-- `nonDistributiveAntimatroidFin3` is an antimatroid on `Finset.univ : Finset (Fin 3)`. -/
theorem isAntimatroid_nonDistributiveAntimatroidFin3 :
    IsAntimatroid (Finset.univ : Finset (Fin 3)) nonDistributiveAntimatroidFin3 := by
  refine ⟨fun X _ ↦ Finset.subset_univ X, Or.inl rfl, ?_, ?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))
  · intro X Y hX hY
    rw [mem_nonDistributiveAntimatroidFin3_iff] at hX hY ⊢
    exact (by decide : ∀ A B : Finset (Fin 3),
      (A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {0, 1} ∨ A = {0, 2} ∨ A = {1, 2} ∨ A = {0, 1, 2}) →
      (B = ∅ ∨ B = {0} ∨ B = {1} ∨ B = {0, 1} ∨ B = {0, 2} ∨ B = {1, 2} ∨ B = {0, 1, 2}) →
      A ∪ B = ∅ ∨ A ∪ B = {0} ∨ A ∪ B = {1} ∨ A ∪ B = {0, 1} ∨ A ∪ B = {0, 2} ∨
        A ∪ B = {1, 2} ∨ A ∪ B = {0, 1, 2}) X Y hX hY
  · intro X hX hne
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp at hne
    · exact ⟨0, by decide, Or.inl rfl⟩
    · exact ⟨1, by decide, Or.inl rfl⟩
    · exact ⟨0, by decide, Or.inr (Or.inr (Or.inl (by decide)))⟩
    · exact ⟨2, by decide, Or.inr (Or.inl (by decide))⟩
    · exact ⟨2, by decide, Or.inr (Or.inr (Or.inl (by decide)))⟩
    · exact ⟨2, by decide, Or.inr (Or.inr (Or.inr (Or.inl (by decide))))⟩

/-- The lattice `isAntimatroid_nonDistributiveAntimatroidFin3.lattice` is not modular:
for `X = {0}`, `Y = {1, 2}`, and `Z = {0, 2}` we have `X ≤ Z`, yet `(X ⊔ Y) ⊓ Z = {0, 2}` while
`X ⊔ (Y ⊓ Z) = {0}`. -/
theorem not_isModularLattice_nonDistributiveAntimatroidFin3 :
    ¬ @IsModularLattice ↥nonDistributiveAntimatroidFin3
        isAntimatroid_nonDistributiveAntimatroidFin3.lattice := by
  intro hM
  let _ := isAntimatroid_nonDistributiveAntimatroidFin3.lattice
  let _ := hM
  let X : ↥nonDistributiveAntimatroidFin3 := ⟨{0}, Or.inr (Or.inl rfl)⟩
  let Y : ↥nonDistributiveAntimatroidFin3 :=
    ⟨{1, 2}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
  let Z : ↥nonDistributiveAntimatroidFin3 :=
    ⟨{0, 2}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  have hXZ : X ≤ Z := by decide
  have hmod : (X ⊔ Y) ⊓ Z ≤ X ⊔ (Y ⊓ Z) := sup_inf_le_assoc_of_le Y hXZ
  have hZle : Z ≤ (X ⊔ Y) ⊓ Z := le_inf (show Z.val ⊆ X.val ∪ Y.val by decide) le_rfl
  have hYZ_bot : (Y ⊓ Z).val = ∅ := by
    ext a
    rw [isAntimatroid_nonDistributiveAntimatroidFin3.mem_inf_iff]
    refine ⟨fun ⟨W, hW, hWsub, haW⟩ ↦ ?_, fun ha ↦ absurd ha (Finset.notMem_empty a)⟩
    have hWempty : W = ∅ := by
      rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      all_goals exact absurd hWsub (by decide)
    exact absurd (hWempty ▸ haW) (Finset.notMem_empty a)
  have hle : Z.val ⊆ X.val := by
    have h1 : Z.val ⊆ ((X ⊔ Y) ⊓ Z).val := hZle
    have h2 : ((X ⊔ Y) ⊓ Z).val ⊆ (X ⊔ (Y ⊓ Z)).val := hmod
    have h3 : (X ⊔ (Y ⊓ Z)).val = X.val := by
      rw [isAntimatroid_nonDistributiveAntimatroidFin3.coe_sup, hYZ_bot, Finset.union_empty]
    exact h1.trans (h2.trans h3.le)
  exact absurd hle (by decide)

/-- No `DistribLattice` structure on `↥nonDistributiveAntimatroidFin3` can have underlying
lattice `isAntimatroid_nonDistributiveAntimatroidFin3.lattice`. -/
theorem not_distribLattice_nonDistributiveAntimatroidFin3
    (hD : DistribLattice ↥nonDistributiveAntimatroidFin3) :
    hD.toLattice ≠ isAntimatroid_nonDistributiveAntimatroidFin3.lattice := fun heq ↦
  not_isModularLattice_nonDistributiveAntimatroidFin3 (heq ▸ inferInstance)

/-- The family `{∅, {0}, {0, 1}, {1, 2}, {0, 1, 2}}` on `Fin 3`, witnessing a strict
pre-antimatroid that is not an antimatroid and in which `{1, 2}` lies outside `maxChainUnion`. -/
@[expose]
def strictPreAntimatroidFin3 : Set (Finset (Fin 3)) :=
  {∅, ({0} : Finset (Fin 3)), ({0, 1} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3)),
    ({0, 1, 2} : Finset (Fin 3))}

/-- Definitional equality for `PaperLib.Greedoid.strictPreAntimatroidFin3`. -/
theorem strictPreAntimatroidFin3_def :
    strictPreAntimatroidFin3 =
      {∅, ({0} : Finset (Fin 3)), ({0, 1} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3)),
        ({0, 1, 2} : Finset (Fin 3))} :=
  rfl

/-- Membership characterization for `PaperLib.Greedoid.strictPreAntimatroidFin3`. -/
@[simp, grind =]
theorem mem_strictPreAntimatroidFin3_iff (X : Finset (Fin 3)) :
    X ∈ strictPreAntimatroidFin3 ↔
      X = ∅ ∨ X = {0} ∨ X = {0, 1} ∨ X = {1, 2} ∨ X = {0, 1, 2} :=
  Iff.rfl

/-- `strictPreAntimatroidFin3` is a pre-antimatroid on `Finset.univ : Finset (Fin 3)`. -/
theorem isPreAntimatroid_strictPreAntimatroidFin3 :
    IsPreAntimatroid (Finset.univ : Finset (Fin 3)) strictPreAntimatroidFin3 := by
  refine ⟨fun X _ ↦ Finset.subset_univ X, Or.inl rfl,
    Or.inr (Or.inr (Or.inr (Or.inr (by decide)))), ?_, ?_⟩
  · intro X Y hX hY
    rw [mem_strictPreAntimatroidFin3_iff] at hX hY ⊢
    exact (by decide : ∀ A B : Finset (Fin 3),
      (A = ∅ ∨ A = {0} ∨ A = {0, 1} ∨ A = {1, 2} ∨ A = {0, 1, 2}) →
      (B = ∅ ∨ B = {0} ∨ B = {0, 1} ∨ B = {1, 2} ∨ B = {0, 1, 2}) →
      A ∪ B = ∅ ∨ A ∪ B = {0} ∨ A ∪ B = {0, 1} ∨ A ∪ B = {1, 2} ∨ A ∪ B = {0, 1, 2}) X Y hX hY
  · let c0 : Fin 4 → Finset (Fin 3) := ![∅, {0}, {0, 1}, {0, 1, 2}]
    let c : Fin ((Finset.univ : Finset (Fin 3)).card + 1) → Finset (Fin 3) :=
      fun i ↦ c0 (Fin.cast (by decide) i)
    refine ⟨c, Fin.strictMono_iff_lt_succ.mpr
      (by decide : ∀ j : Fin (Finset.univ : Finset (Fin 3)).card, c j.castSucc ⊂ c j.succ),
      fun i ↦ ?_⟩
    rw [mem_strictPreAntimatroidFin3_iff]
    exact (by decide : ∀ j : Fin ((Finset.univ : Finset (Fin 3)).card + 1),
      c j = ∅ ∨ c j = {0} ∨ c j = {0, 1} ∨ c j = {1, 2} ∨ c j = {0, 1, 2}) i

/-- `strictPreAntimatroidFin3` is not an antimatroid: `{1, 2}` is nonempty yet neither `{2}` nor
`{1}` belongs to `strictPreAntimatroidFin3`. -/
theorem not_isAntimatroid_strictPreAntimatroidFin3 :
    ¬ IsAntimatroid (Finset.univ : Finset (Fin 3)) strictPreAntimatroidFin3 := by
  intro hA
  obtain ⟨e, he, herase⟩ := hA.exists_erase_mem (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (by decide : ({1, 2} : Finset (Fin 3)).Nonempty)
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;>
    (rcases herase with h | h | h | h | h <;> revert h <;> decide)

/-- `{1, 2}` does not belong to `maxChainUnion Finset.univ strictPreAntimatroidFin3`. -/
theorem pair_one_two_notMem_maxChainUnion_strictPreAntimatroidFin3 :
    ({1, 2} : Finset (Fin 3)) ∉
      maxChainUnion (Finset.univ : Finset (Fin 3)) strictPreAntimatroidFin3 := by
  rintro ⟨_, c, hc, hcmem, i, hi⟩
  have hcard : (c i).card = i.val := chain_card_eq hc (fun k ↦ Finset.subset_univ (c k)) i
  have huniv : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  have hi2 : i.val = 2 := by
    have hcard12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    rw [hi, hcard12] at hcard; omega
  let idx1 : Fin ((Finset.univ : Finset (Fin 3)).card + 1) := Fin.cast (by rw [huniv]) (1 : Fin 4)
  have h1lt2 : idx1 < i := show (1 : ℕ) < i.val by omega
  have hc1_sub : c idx1 ⊂ ({1, 2} : Finset (Fin 3)) := hi ▸ hc h1lt2
  have hc1_card : (c idx1).card = 1 := chain_card_eq hc (fun k ↦ Finset.subset_univ (c k)) idx1
  rcases hcmem idx1 with h | h | h | h | h
  · rw [h] at hc1_card; simp at hc1_card
  · rw [h] at hc1_sub; revert hc1_sub; decide
  · rw [h] at hc1_card; revert hc1_card; decide
  · rw [h] at hc1_sub; exact hc1_sub.ne rfl
  · rw [h] at hc1_card; revert hc1_card; decide

/-- The family `{∅, {0, 1}}` on `Fin 2`, witnessing a union-closed family containing `∅` and
`Finset.univ` that fails to be a pre-antimatroid. -/
@[expose]
def nonPreAntimatroidFin2 : Set (Finset (Fin 2)) :=
  {∅, ({0, 1} : Finset (Fin 2))}

/-- Definitional equality for `PaperLib.Greedoid.nonPreAntimatroidFin2`. -/
theorem nonPreAntimatroidFin2_def :
    nonPreAntimatroidFin2 = {∅, ({0, 1} : Finset (Fin 2))} :=
  rfl

/-- Membership characterization for `PaperLib.Greedoid.nonPreAntimatroidFin2`. -/
@[simp, grind =]
theorem mem_nonPreAntimatroidFin2_iff (X : Finset (Fin 2)) :
    X ∈ nonPreAntimatroidFin2 ↔ X = ∅ ∨ X = {0, 1} :=
  Iff.rfl

/-- `∅` belongs to `nonPreAntimatroidFin2`. -/
theorem empty_mem_nonPreAntimatroidFin2 : (∅ : Finset (Fin 2)) ∈ nonPreAntimatroidFin2 :=
  Or.inl rfl

/-- `Finset.univ` belongs to `nonPreAntimatroidFin2`. -/
theorem univ_mem_nonPreAntimatroidFin2 :
    (Finset.univ : Finset (Fin 2)) ∈ nonPreAntimatroidFin2 :=
  Or.inr (by decide)

/-- `nonPreAntimatroidFin2` is closed under finite binary unions. -/
theorem union_mem_nonPreAntimatroidFin2 {X Y : Finset (Fin 2)}
    (hX : X ∈ nonPreAntimatroidFin2) (hY : Y ∈ nonPreAntimatroidFin2) :
    X ∪ Y ∈ nonPreAntimatroidFin2 := by
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> simp

/-- `nonPreAntimatroidFin2` is not a pre-antimatroid on `Finset.univ : Finset (Fin 2)`. -/
theorem not_isPreAntimatroid_nonPreAntimatroidFin2 :
    ¬ IsPreAntimatroid (Finset.univ : Finset (Fin 2)) nonPreAntimatroidFin2 := by
  intro hP
  obtain ⟨c, hc, hcmem⟩ := hP.exists_chain
  have hc1_card : (c 1).card = 1 :=
    chain_card_eq hc (fun k ↦ Finset.subset_univ (c k)) 1
  rcases hcmem 1 with h | h
  · rw [h] at hc1_card; simp at hc1_card
  · rw [h] at hc1_card; revert hc1_card; decide

end Witnesses

end Greedoid

end PaperLib
