module

public import Mathlib.Order.Filter.CountableInter
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Sublattice
public import Mathlib.SetTheory.Ordinal.Basic

import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.List
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Filter Sublattices, Countably Incomplete Filters, Hat Maps, and Semilattice Goodness

This module establishes the foundational order-theoretic and filter-theoretic infrastructure for
good ultrafilters (κ-goodness in the sense of Keisler):

1. **Filter sublattices (`PaperLib.Filter.toSublattice`) and the cofinite subset semilattice**:
   every filter `F : Filter α` yields a sublattice `toSublattice F : Sublattice (Set α)` under
   union and intersection, and `toSublattice (Filter.cofinite : Filter α)` is in explicit bijection
   (`PaperLib.Filter.powcofEquivFinset`) with `Finset α`, giving
   `#(toSublattice (Filter.cofinite : Filter α)) = #α` for infinite `α` and `≤ max ℵ₀ #α` in
   general.
2. **Countably incomplete filters and ultrafilters (`PaperLib.Filter.IsSeqCountablyIncomplete`)**:
   a filter is countably incomplete if it contains a countable family with empty intersection
   (equivalently an antitone chain). We relate this to `CountableInterFilter` (equivalence for
   ultrafilters, strict separation on `Filter.cofinite : Filter (Set ℕ)`), establish countable
   incompleteness of cofinite filters on countably infinite types, and rule it out for principal
   ultrafilters.
3. **Hat maps (`PaperLib.Order.hatMap`)**:
   for `h : 𝒳 → Set α` on a meet-semilattice `𝒳`, `PaperLib.Order.hatMap h x = ⋃ y ≤ x, h y` is the
   least monotone upper envelope of `h`, preserves binary meets (`PaperLib.Order.hatInfHom`)
   whenever `h` is pairwise disjoint, and stays inside any nonempty-union-closed family.
4. **Order-theoretic goodness (`PaperLib.Order.IsGoodMap`, `PaperLib.Order.IsSemilatticeGood`,
   `PaperLib.Filter.IsGood`, `PaperLib.Filter.IsKappaGood`)**:
   monotone maps admitting a multiplicative (`InfHom`) minorant, invariance of semilattice goodness
   under retractions, order isomorphisms, and cofinite embeddings, trivial goodness for domains
   with bottom and principal filters, unconditional `ℵ₁`-goodness (`Order.succ ℵ₀`) of every
   filter, and failure of `ℵ₂`-goodness (`Order.succ (Order.succ ℵ₀)`) for
   `(Filter.cofinite : Filter ℕ)`.

## Main declarations

- `PaperLib.Filter.toSublattice`, `PaperLib.Filter.powcofEquivFinset`,
  `PaperLib.Filter.mk_powcof_eq_of_infinite`, `PaperLib.Filter.mk_powcof_le`:
  sublattice structure of a filter and cardinality of the cofinite semilattice.
- `PaperLib.Filter.IsSeqCountablyIncomplete`,
  `PaperLib.Filter.IsSeqCountablyIncomplete.exists_antitone`,
  `PaperLib.Filter.IsSeqCountablyIncomplete.mono`,
  `PaperLib.Filter.IsSeqCountablyIncomplete.not_countableInterFilter`,
  `PaperLib.Ultrafilter.isSeqCountablyIncomplete_iff_not_countableInterFilter`,
  `PaperLib.Filter.isSeqCountablyIncomplete_cofinite_of_infinite_countable`,
  `PaperLib.Ultrafilter.not_isSeqCountablyIncomplete_pure`,
  `PaperLib.Filter.exists_not_countableInterFilter_and_not_isSeqCountablyIncomplete`:
  countably incomplete filters and ultrafilters, characterizations, and separating witnesses.
- `PaperLib.Order.hatMap`, `PaperLib.Order.hatOrderHom`, `PaperLib.Order.hatInfHom`,
  `PaperLib.Order.hatMap_mem_of_sUnion_closed`:
  monotone envelope construction on meet-semilattices and meet preservation under disjointness.
- `PaperLib.Order.IsGoodMap`, `PaperLib.Order.IsSemilatticeGood`,
  `PaperLib.Order.IsSemilatticeGood.of_retraction`,
  `PaperLib.Order.IsSemilatticeGood.powcof_of_embedding`,
  `PaperLib.Order.IsSemilatticeGood.of_orderBot`,
  `PaperLib.Filter.IsGood`, `PaperLib.Filter.IsKappaGood`,
  `PaperLib.Filter.isKappaGood_succ_iff`, `PaperLib.Filter.isKappaGood_aleph_one`,
  `PaperLib.Filter.not_isKappaGood_cofinite_nat_succ_aleph_one`:
  goodness for meet-semilattices and filters, retraction invariance, `ℵ₁`-goodness, and failure
  of `ℵ₂`-goodness for the cofinite filter on `ℕ`.

## References

* H. J. Keisler, *Good ideals in fields of sets*, Annals of Mathematics **79** (1964), 338–359,
  DOI: 10.2307/1970549.
* W. W. Comfort and S. Negrepontis, *The Theory of Ultrafilters*, Grundlehren der mathematischen
  Wissenschaften **211**, Springer-Verlag, Berlin, 1974, DOI: 10.1007/978-3-642-65780-1.
* Paul E. Lammert, *Good ultrafilters and highly saturated models: a friendly explanation*,
  arXiv:1512.01827 (2015) (source licensed under CC BY 4.0).
-/

public section

open Cardinal Function Ordinal Set

universe u v w z

/-! ### Filter Sublattices and Cofinite Subset Semilattices -/

namespace PaperLib.Filter

section Sublattice

variable {α : Type u}

/-- The sublattice of `Set α` formed by the sets belonging to a filter `F : Filter α`. -/
@[expose]
def toSublattice (F : Filter α) : Sublattice (Set α) where
  carrier := F.sets
  supClosed' _ ha _ _ := F.mem_of_superset ha Set.subset_union_left
  infClosed' _ ha _ hb := F.inter_sets ha hb

/-- Definitional unfolding of `PaperLib.Filter.toSublattice`. -/
theorem toSublattice_def (F : Filter α) :
    toSublattice F =
      ⟨F.sets, fun _ ha _ _ ↦ F.mem_of_superset ha Set.subset_union_left,
        fun _ ha _ hb ↦ F.inter_sets ha hb⟩ :=
  rfl

/-- Membership in `toSublattice F` agrees with membership in `F`. -/
@[simp, grind =]
theorem mem_toSublattice {F : Filter α} {s : Set α} : s ∈ toSublattice F ↔ s ∈ F :=
  Iff.rfl

/-- The order on `toSublattice F` is set inclusion of the underlying subsets of `α`. -/
theorem toSublattice_le_iff {F : Filter α} {a b : toSublattice F} :
    a ≤ b ↔ (a : Set α) ⊆ b :=
  Iff.rfl

/-- The underlying set of the meet `a ⊓ b` in `toSublattice F` is the intersection
`(a : Set α) ∩ (b : Set α)`. -/
theorem toSublattice_inf_coe {F : Filter α} (a b : toSublattice F) :
    ((a ⊓ b : toSublattice F) : Set α) = (a : Set α) ∩ (b : Set α) :=
  rfl

/-- Explicit bijection between `toSublattice (Filter.cofinite : Filter α)` and `Finset α`,
sending each cofinite set `s` to the finite set `sᶜ`. -/
@[expose]
noncomputable def powcofEquivFinset (α : Type u) :
    toSublattice (Filter.cofinite : Filter α) ≃ Finset α where
  toFun s := (Filter.mem_cofinite.mp s.prop).toFinset
  invFun t := ⟨(t : Set α)ᶜ, t.finite_toSet.compl_mem_cofinite⟩
  left_inv s := Subtype.ext (by
    change ((Filter.mem_cofinite.mp s.prop).toFinset : Set α)ᶜ = (s : Set α)
    rw [Set.Finite.coe_toFinset, compl_compl])
  right_inv t := by
    ext x
    simp

/-- Forward evaluation of `PaperLib.Filter.powcofEquivFinset` via `Set.Finite.toFinset`. -/
@[simp]
theorem powcofEquivFinset_apply {α : Type u}
    (s : toSublattice (Filter.cofinite : Filter α)) :
    powcofEquivFinset α s = (Filter.mem_cofinite.mp s.prop).toFinset :=
  rfl

/-- Inverse evaluation of `PaperLib.Filter.powcofEquivFinset` via finite-set complementation. -/
@[simp]
theorem powcofEquivFinset_symm_apply (t : Finset α) :
    (powcofEquivFinset α).symm t = ⟨(t : Set α)ᶜ, t.finite_toSet.compl_mem_cofinite⟩ :=
  rfl

/-- On an infinite type `α`, `toSublattice (Filter.cofinite : Filter α)` has cardinality `#α`. -/
theorem mk_powcof_eq_of_infinite [Infinite α] :
    #(toSublattice (Filter.cofinite : Filter α)) = #α :=
  (Cardinal.mk_congr (powcofEquivFinset α)).trans (Cardinal.mk_finset_of_infinite α)

/-- On any type `α`, `#(toSublattice (Filter.cofinite : Filter α)) ≤ max ℵ₀ #α`. -/
theorem mk_powcof_le :
    #(toSublattice (Filter.cofinite : Filter α)) ≤ max ℵ₀ #α := by
  cases finite_or_infinite α with
  | inl hfin =>
    have : Fintype α := Fintype.ofFinite α
    have : Finite (toSublattice (Filter.cofinite : Filter α)) :=
      Finite.of_equiv (Finset α) (powcofEquivFinset α).symm
    exact Cardinal.mk_le_aleph0.trans (le_max_left _ _)
  | inr hinf =>
    have : Infinite α := hinf
    rw [mk_powcof_eq_of_infinite]
    exact le_max_right _ _

end Sublattice

/-! ### Countably Incomplete Filters and Ultrafilters -/

section CountablyIncomplete

variable {α : Type u}

/-- A filter `F : Filter α` is *countably incomplete* if there exists a countable sequence of
member sets `K : ℕ → Set α` whose total intersection is empty. -/
@[expose]
def IsSeqCountablyIncomplete (F : Filter α) : Prop :=
  ∃ K : ℕ → Set α, (∀ n, K n ∈ F) ∧ ⋂ n, K n = ∅

/-- Definitional equality characterizing `PaperLib.Filter.IsSeqCountablyIncomplete`. -/
theorem isSeqCountablyIncomplete_def (F : Filter α) :
    IsSeqCountablyIncomplete F = (∃ K : ℕ → Set α, (∀ n, K n ∈ F) ∧ ⋂ n, K n = ∅) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Filter.IsSeqCountablyIncomplete`. -/
@[grind =]
theorem isSeqCountablyIncomplete_iff {F : Filter α} :
    IsSeqCountablyIncomplete F ↔ ∃ K : ℕ → Set α, (∀ n, K n ∈ F) ∧ ⋂ n, K n = ∅ :=
  Iff.rfl

/-- Any countably incomplete filter contains an antitone sequence of sets with empty
intersection. -/
theorem IsSeqCountablyIncomplete.exists_antitone {F : Filter α} (hF : IsSeqCountablyIncomplete F) :
    ∃ I : ℕ → Set α, Antitone I ∧ (∀ n, I n ∈ F) ∧ ⋂ n, I n = ∅ := by
  obtain ⟨K, hK_mem, hK_inter⟩ := hF
  refine ⟨fun n ↦ ⋂ k ≤ n, K k, fun m n hmn ↦ ?_, fun n ↦ ?_, ?_⟩
  · exact Set.iInter₂_mono' fun k hk ↦ ⟨k, hk.trans hmn, Subset.rfl⟩
  · exact (Filter.biInter_mem (Set.finite_le_nat n)).mpr fun k _ ↦ hK_mem k
  · refine Set.eq_empty_of_subset_empty (hK_inter ▸ fun x hx ↦ ?_)
    exact Set.mem_iInter.mpr fun n ↦ Set.mem_iInter₂.mp (Set.mem_iInter.mp hx n) n le_rfl

/-- A filter `F` is countably incomplete if and only if it admits an antitone sequence of sets
with empty intersection. -/
theorem isSeqCountablyIncomplete_iff_exists_antitone {F : Filter α} :
    IsSeqCountablyIncomplete F ↔ ∃ I : ℕ → Set α, Antitone I ∧ (∀ n, I n ∈ F) ∧ ⋂ n, I n = ∅ :=
  ⟨fun h ↦ h.exists_antitone, fun ⟨I, _, hmem, hinter⟩ ↦ ⟨I, hmem, hinter⟩⟩

/-- Countable incompleteness passes downward to finer filters (`F ≤ G`). -/
theorem IsSeqCountablyIncomplete.mono {F G : Filter α} (hFG : F ≤ G)
    (hG : IsSeqCountablyIncomplete G) : IsSeqCountablyIncomplete F := by
  obtain ⟨K, hK_mem, hK_inter⟩ := hG
  exact ⟨K, fun n ↦ hFG (hK_mem n), hK_inter⟩

/-- A proper (`NeBot`) countably incomplete filter cannot satisfy `CountableInterFilter`. -/
theorem IsSeqCountablyIncomplete.not_countableInterFilter {F : Filter α} [F.NeBot]
    (hF : IsSeqCountablyIncomplete F) : ¬ CountableInterFilter F := by
  intro hci
  obtain ⟨K, hK_mem, hK_inter⟩ := hF
  have hinter : (⋂ n, K n) ∈ F := countable_iInter_mem.mpr hK_mem
  rw [hK_inter] at hinter
  exact Filter.empty_notMem (f := F) hinter

/-- On any countably infinite type `α`, the cofinite filter is countably incomplete. -/
theorem isSeqCountablyIncomplete_cofinite_of_infinite_countable [Infinite α] [Countable α] :
    IsSeqCountablyIncomplete (Filter.cofinite : Filter α) := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := α) (β := ℕ)
  refine ⟨fun n ↦ {x : α | n ≤ e x}, fun n ↦ ?_, ?_⟩
  · have hcompl : {x : α | n ≤ e x}ᶜ = e ⁻¹' {m : ℕ | m < n} := by
      ext x
      simp
    rw [Filter.mem_cofinite, hcompl]
    exact (Set.finite_lt_nat n).preimage e.injective.injOn
  · ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    exact ⟨e x + 1, Nat.lt_succ_self (e x)⟩

/-- On any infinite type `α`, `Filter.cofinite` fails `CountableInterFilter`. -/
theorem not_countableInterFilter_cofinite [Infinite α] :
    ¬ CountableInterFilter (Filter.cofinite : Filter α) := by
  intro hci
  let e : ℕ ↪ α := Infinite.natEmbedding α
  let S : ℕ → Set α := fun n ↦ ({e n} : Set α)ᶜ
  have hS : ∀ n, S n ∈ (Filter.cofinite : Filter α) := fun n ↦
    (Set.finite_singleton (e n)).compl_mem_cofinite
  have hinter : (⋂ n, S n) ∈ (Filter.cofinite : Filter α) := countable_iInter_mem.mpr hS
  have hfin : (⋂ n, S n)ᶜ.Finite := Filter.mem_cofinite.mp hinter
  have hcompl : (⋂ n, S n)ᶜ = Set.range e := by
    ext x
    simp [S]
  rw [hcompl] at hfin
  exact Set.infinite_range_of_injective e.injective hfin

/-- On any uncountable type `α`, `Filter.cofinite` is not countably incomplete. -/
theorem not_isSeqCountablyIncomplete_cofinite [Uncountable α] :
    ¬ IsSeqCountablyIncomplete (Filter.cofinite : Filter α) := by
  rintro ⟨K, hK_mem, hK_inter⟩
  have hcount : (⋃ n, (K n)ᶜ).Countable :=
    Set.countable_iUnion fun n ↦ (Filter.mem_cofinite.mp (hK_mem n)).countable
  have huniv : (⋃ n, (K n)ᶜ) = Set.univ := by
    rw [← Set.compl_iInter, hK_inter, Set.compl_empty]
  rw [huniv] at hcount
  exact Set.not_countable_univ hcount

/-- Separating witness showing that failing `CountableInterFilter` does not imply
`PaperLib.Filter.IsSeqCountablyIncomplete` for proper filters: on `Set ℕ`, `Filter.cofinite` is
proper, lacks countable intersections, yet is not countably incomplete. -/
theorem exists_not_countableInterFilter_and_not_isSeqCountablyIncomplete :
    ∃ (α : Type) (F : Filter α),
      F.NeBot ∧ ¬ CountableInterFilter F ∧ ¬ IsSeqCountablyIncomplete F := by
  have hunc : Uncountable (Set ℕ) :=
    Cardinal.aleph0_lt_mk_iff.mp (by
      rw [Cardinal.mk_set, Cardinal.mk_nat]
      exact Cardinal.cantor ℵ₀)
  exact ⟨Set ℕ, Filter.cofinite, inferInstance,
    not_countableInterFilter_cofinite, not_isSeqCountablyIncomplete_cofinite⟩

/-- Nontrivial positive witness for `PaperLib.Filter.IsSeqCountablyIncomplete`:
`Filter.hyperfilter ℕ` is a proper countably incomplete filter on the nontrivial type `ℕ`. -/
theorem exists_nontrivial_isSeqCountablyIncomplete :
    ∃ (α : Type) (F : Filter α), Nontrivial α ∧ F.NeBot ∧ IsSeqCountablyIncomplete F :=
  ⟨ℕ, (Filter.hyperfilter ℕ : Filter ℕ), inferInstance, inferInstance,
    isSeqCountablyIncomplete_cofinite_of_infinite_countable.mono Filter.hyperfilter_le_cofinite⟩

/-- Nontrivial negative witness for `PaperLib.Filter.IsSeqCountablyIncomplete`: the principal
ultrafilter `pure 0` on `ℕ` is a proper filter that is not countably incomplete. -/
theorem exists_nontrivial_not_isSeqCountablyIncomplete :
    ∃ (α : Type) (F : Filter α), Nontrivial α ∧ F.NeBot ∧ ¬ IsSeqCountablyIncomplete F := by
  refine ⟨ℕ, ((pure 0 : Ultrafilter ℕ) : Filter ℕ), inferInstance, inferInstance, ?_⟩
  rintro ⟨K, hK_mem, hK_inter⟩
  have h0 : (0 : ℕ) ∈ ⋂ n, K n := Set.mem_iInter.mpr fun n ↦ hK_mem n
  rw [hK_inter] at h0
  exact h0

end CountablyIncomplete

end PaperLib.Filter

namespace PaperLib.Ultrafilter

variable {α : Type u}

/-- An ultrafilter `U` is countably incomplete if and only if its underlying filter fails
`CountableInterFilter`. -/
theorem isSeqCountablyIncomplete_iff_not_countableInterFilter (U : Ultrafilter α) :
    PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter α) ↔
      ¬ CountableInterFilter (U : Filter α) := by
  refine ⟨fun h ↦ h.not_countableInterFilter, fun hnot ↦ ?_⟩
  by_contra hnot_inc
  refine hnot ⟨fun S hSc hSU ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · rw [Set.sInter_empty]
    exact Filter.univ_mem
  · obtain ⟨A, rfl⟩ := hSc.exists_eq_range hSne
    rw [Set.sInter_range]
    by_contra hnot_mem
    have hcompl : (⋂ n, A n)ᶜ ∈ U := U.compl_mem_iff_notMem.mpr hnot_mem
    refine hnot_inc ⟨fun n ↦ A n ∩ (⋂ m, A m)ᶜ, fun n ↦ ?_, ?_⟩
    · exact Filter.inter_mem (hSU (A n) (Set.mem_range_self n)) hcompl
    · ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_empty_iff_false, iff_false]
      intro hx
      exact (hx 0).2 (fun m ↦ (hx m).1)

/-- No principal ultrafilter `pure a` on `α` is countably incomplete. -/
theorem not_isSeqCountablyIncomplete_pure (a : α) :
    ¬ PaperLib.Filter.IsSeqCountablyIncomplete ((pure a : Ultrafilter α) : Filter α) := by
  rintro ⟨K, hK_mem, hK_inter⟩
  have ha : a ∈ ⋂ n, K n := Set.mem_iInter.mpr fun n ↦ hK_mem n
  rw [hK_inter] at ha
  exact ha

end PaperLib.Ultrafilter

/-! ### Hat Map on Meet-Semilattices -/

namespace PaperLib.Order

section HatMap

variable {𝒳 : Type v} {α : Type u}

/-- Given a map `h : 𝒳 → Set α` on a type `𝒳` with `≤`, `PaperLib.Order.hatMap h x` is the union of
`h y` over all `y ≤ x`. -/
def hatMap [LE 𝒳] (h : 𝒳 → Set α) (x : 𝒳) : Set α :=
  ⋃ (y : 𝒳) (_ : y ≤ x), h y

/-- Definitional unfolding of `PaperLib.Order.hatMap`. -/
theorem hatMap_def [LE 𝒳] (h : 𝒳 → Set α) (x : 𝒳) :
    hatMap h x = ⋃ (y : 𝒳) (_ : y ≤ x), h y := by
  rfl

/-- Membership characterization for `PaperLib.Order.hatMap`. -/
@[grind =]
theorem mem_hatMap_iff [LE 𝒳] {h : 𝒳 → Set α} {x : 𝒳} {a : α} :
    a ∈ hatMap h x ↔ ∃ y ≤ x, a ∈ h y := by
  simp [hatMap]

/-- `PaperLib.Order.hatMap h` is monotone on any preorder `𝒳`. -/
theorem monotone_hatMap [Preorder 𝒳] (h : 𝒳 → Set α) : Monotone (hatMap h) := by
  intro x₁ x₂ hx a ha
  obtain ⟨y, hy₁, hay⟩ := mem_hatMap_iff.mp ha
  exact mem_hatMap_iff.mpr ⟨y, hy₁.trans hx, hay⟩

/-- Bundled monotone map `𝒳 →o Set α` associated to `PaperLib.Order.hatMap h`. -/
def hatOrderHom [Preorder 𝒳] (h : 𝒳 → Set α) : 𝒳 →o Set α where
  toFun := hatMap h
  monotone' := monotone_hatMap h

/-- Evaluation of `PaperLib.Order.hatOrderHom`. -/
@[simp]
theorem hatOrderHom_apply [Preorder 𝒳] (h : 𝒳 → Set α) (x : 𝒳) :
    hatOrderHom h x = hatMap h x := by
  rfl

/-- Every value `h x` is contained in `PaperLib.Order.hatMap h x`. -/
theorem le_hatMap [Preorder 𝒳] (h : 𝒳 → Set α) (x : 𝒳) : h x ⊆ hatMap h x :=
  fun _ ha ↦ mem_hatMap_iff.mpr ⟨x, le_rfl, ha⟩

/-- `PaperLib.Order.hatMap h` is the least monotone map `𝒳 → Set α` dominating `h` pointwise. -/
theorem hatMap_le_of_monotone [Preorder 𝒳] {h m : 𝒳 → Set α} (hm : Monotone m)
    (hle : ∀ x, h x ⊆ m x) (x : 𝒳) : hatMap h x ⊆ m x := by
  intro a ha
  obtain ⟨y, hyx, hay⟩ := mem_hatMap_iff.mp ha
  exact hm hyx (hle y hay)

/-- If `h : 𝒳 → Set α` is pairwise disjoint on a meet-semilattice `𝒳`, then
`PaperLib.Order.hatMap h` preserves binary meets `⊓`. -/
theorem hatMap_inf_of_pairwise_disjoint [SemilatticeInf 𝒳] {h : 𝒳 → Set α}
    (hd : Pairwise (Disjoint on h)) (x y : 𝒳) :
    hatMap h (x ⊓ y) = hatMap h x ∩ hatMap h y := by
  apply Subset.antisymm
  · exact Set.subset_inter (monotone_hatMap h inf_le_left) (monotone_hatMap h inf_le_right)
  · rintro a ⟨hax, hay⟩
    obtain ⟨z₁, hz₁x, haz₁⟩ := mem_hatMap_iff.mp hax
    obtain ⟨z₂, hz₂y, haz₂⟩ := mem_hatMap_iff.mp hay
    by_cases hne : z₁ = z₂
    · subst hne
      exact mem_hatMap_iff.mpr ⟨z₁, le_inf hz₁x hz₂y, haz₁⟩
    · exact False.elim ((Set.disjoint_left.mp (hd hne) haz₁) haz₂)

/-- Bundled meet-semilattice homomorphism `InfHom 𝒳 (Set α)` associated to `PaperLib.Order.hatMap h`
for a pairwise disjoint family `h`. -/
def hatInfHom [SemilatticeInf 𝒳] (h : 𝒳 → Set α) (hd : Pairwise (Disjoint on h)) :
    InfHom 𝒳 (Set α) where
  toFun := hatMap h
  map_inf' := hatMap_inf_of_pairwise_disjoint hd

/-- Evaluation of `PaperLib.Order.hatInfHom`. -/
@[simp]
theorem hatInfHom_apply [SemilatticeInf 𝒳] (h : 𝒳 → Set α) (hd : Pairwise (Disjoint on h))
    (x : 𝒳) : hatInfHom h hd x = hatMap h x := by
  rfl

/-- If `𝒴 : Set (Set α)` is closed under nonempty unions and contains every `h x`, then
`PaperLib.Order.hatMap h x ∈ 𝒴` for every `x : 𝒳`. -/
theorem hatMap_mem_of_sUnion_closed [Preorder 𝒳] {h : 𝒳 → Set α} {𝒴 : Set (Set α)}
    (hU : ∀ S ⊆ 𝒴, S.Nonempty → ⋃₀ S ∈ 𝒴) (hh : ∀ x, h x ∈ 𝒴) (x : 𝒳) :
    hatMap h x ∈ 𝒴 := by
  have hS : (h '' {y : 𝒳 | y ≤ x}) ⊆ 𝒴 := by
    rintro _ ⟨y, _, rfl⟩
    exact hh y
  have hne : (h '' {y : 𝒳 | y ≤ x}).Nonempty := ⟨h x, x, le_rfl, rfl⟩
  have hEq : ⋃₀ (h '' {y : 𝒳 | y ≤ x}) = hatMap h x := by
    ext a
    simp only [Set.mem_sUnion, Set.mem_image, Set.mem_ofPred_eq, mem_hatMap_iff]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, ha⟩ ↦ ⟨y, hy, ha⟩, fun ⟨y, hy, ha⟩ ↦ ⟨h y, ⟨y, hy, rfl⟩, ha⟩⟩
  exact hEq ▸ hU _ hS hne

end HatMap

/-! ### Order-Theoretic Goodness on Meet-Semilattices -/

section SemilatticeGood

/-- A monotone map `f : 𝒳 →o 𝒴` between meet-semilattices is *good* if it dominates some
meet-preserving map `g : InfHom 𝒳 𝒴` pointwise (`∀ x, g x ≤ f x`). -/
@[expose]
def IsGoodMap {𝒳 : Type v} {𝒴 : Type u} [SemilatticeInf 𝒳] [SemilatticeInf 𝒴]
    (f : 𝒳 →o 𝒴) : Prop :=
  ∃ g : InfHom 𝒳 𝒴, ∀ x, g x ≤ f x

/-- Definitional unfolding of `PaperLib.Order.IsGoodMap`. -/
theorem isGoodMap_def {𝒳 : Type v} {𝒴 : Type u} [SemilatticeInf 𝒳] [SemilatticeInf 𝒴]
    (f : 𝒳 →o 𝒴) :
    IsGoodMap f = ∃ g : InfHom 𝒳 𝒴, ∀ x, g x ≤ f x :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Order.IsGoodMap`. -/
@[grind =]
theorem isGoodMap_iff {𝒳 : Type v} {𝒴 : Type u} [SemilatticeInf 𝒳] [SemilatticeInf 𝒴]
    {f : 𝒳 →o 𝒴} :
    IsGoodMap f ↔ ∃ g : InfHom 𝒳 𝒴, ∀ x, g x ≤ f x :=
  Iff.rfl

/-- A meet-semilattice pair `(𝒳, 𝒴)` is *semilattice-good* if every monotone map `f : 𝒳 →o 𝒴`
is good (`PaperLib.Order.IsGoodMap f`). -/
@[expose]
def IsSemilatticeGood (𝒳 : Type v) (𝒴 : Type u) [SemilatticeInf 𝒳] [SemilatticeInf 𝒴] : Prop :=
  ∀ f : 𝒳 →o 𝒴, IsGoodMap f

/-- Definitional unfolding of `PaperLib.Order.IsSemilatticeGood`. -/
theorem isSemilatticeGood_def (𝒳 : Type v) (𝒴 : Type u) [SemilatticeInf 𝒳] [SemilatticeInf 𝒴] :
    IsSemilatticeGood 𝒳 𝒴 = ∀ f : 𝒳 →o 𝒴, IsGoodMap f :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Order.IsSemilatticeGood`. -/
@[grind =]
theorem isSemilatticeGood_iff {𝒳 : Type v} {𝒴 : Type u} [SemilatticeInf 𝒳] [SemilatticeInf 𝒴] :
    IsSemilatticeGood 𝒳 𝒴 ↔ ∀ f : 𝒳 →o 𝒴, IsGoodMap f :=
  Iff.rfl

/-- Semilattice goodness passes downward along a meet-semilattice retraction: if `𝒳` is good
for `𝒴` and `r ∘ s = id` for `s : InfHom 𝒲 𝒳` and `r : InfHom 𝒳 𝒲`, then `𝒲` is good for
`𝒴`. -/
theorem IsSemilatticeGood.of_retraction {𝒲 : Type w} {𝒳 : Type v} {𝒴 : Type u}
    [SemilatticeInf 𝒲] [SemilatticeInf 𝒳] [SemilatticeInf 𝒴]
    (h : IsSemilatticeGood 𝒳 𝒴) (s : InfHom 𝒲 𝒳) (r : InfHom 𝒳 𝒲)
    (hrs : ∀ w, r (s w) = w) :
    IsSemilatticeGood 𝒲 𝒴 := by
  intro f
  let rOrd : 𝒳 →o 𝒲 := ⟨r, fun _ _ hab ↦ OrderHomClass.mono r hab⟩
  obtain ⟨g, hg⟩ := h (f.comp rOrd)
  exact ⟨g.comp s, fun w ↦ (hg (s w)).trans_eq (congrArg f (hrs w))⟩

/-- Semilattice goodness is preserved on the left under order isomorphisms. -/
theorem IsSemilatticeGood.of_orderIso_left {𝒲 : Type w} {𝒳 : Type v} {𝒴 : Type u}
    [SemilatticeInf 𝒲] [SemilatticeInf 𝒳] [SemilatticeInf 𝒴]
    (h : IsSemilatticeGood 𝒳 𝒴) (e : 𝒲 ≃o 𝒳) :
    IsSemilatticeGood 𝒲 𝒴 :=
  h.of_retraction ⟨e, map_inf e⟩ ⟨e.symm, map_inf e.symm⟩ e.symm_apply_apply

/-- Semilattice goodness is preserved on the right under order isomorphisms. -/
theorem IsSemilatticeGood.of_orderIso_right {𝒳 : Type v} {𝒴 : Type u} {𝒵 : Type w}
    [SemilatticeInf 𝒳] [SemilatticeInf 𝒴] [SemilatticeInf 𝒵]
    (h : IsSemilatticeGood 𝒳 𝒴) (e : 𝒴 ≃o 𝒵) :
    IsSemilatticeGood 𝒳 𝒵 := by
  intro f
  obtain ⟨g, hg⟩ := h (OrderHom.comp ⟨e.symm, e.symm.monotone⟩ f)
  refine ⟨(⟨e, map_inf e⟩ : InfHom 𝒴 𝒵).comp g, fun x ↦ ?_⟩
  simpa using e.monotone (hg x)

/-- Semilattice goodness is invariant under order isomorphisms in both arguments. -/
theorem IsSemilatticeGood.congr {𝒲 : Type w} {𝒳 : Type v} {𝒴 : Type u} {𝒵 : Type z}
    [SemilatticeInf 𝒲] [SemilatticeInf 𝒳] [SemilatticeInf 𝒴] [SemilatticeInf 𝒵]
    (e₁ : 𝒲 ≃o 𝒳) (e₂ : 𝒴 ≃o 𝒵) :
    IsSemilatticeGood 𝒲 𝒴 ↔ IsSemilatticeGood 𝒳 𝒵 :=
  ⟨fun h ↦ (h.of_orderIso_left e₁.symm).of_orderIso_right e₂,
    fun h ↦ (h.of_orderIso_left e₁).of_orderIso_right e₂.symm⟩

/-- An injection `e : α ↪ β` induces a meet-semilattice retraction from
`PaperLib.Filter.toSublattice (Filter.cofinite : Filter β)` onto
`PaperLib.Filter.toSublattice (Filter.cofinite : Filter α)`, transferring semilattice goodness
from `β` to `α`. -/
theorem IsSemilatticeGood.powcof_of_embedding {α : Type v} {β : Type w} {𝒴 : Type u}
    [SemilatticeInf 𝒴]
    (h : IsSemilatticeGood (PaperLib.Filter.toSublattice (Filter.cofinite : Filter β)) 𝒴)
    (e : α ↪ β) :
    IsSemilatticeGood (PaperLib.Filter.toSublattice (Filter.cofinite : Filter α)) 𝒴 := by
  let s : InfHom (PaperLib.Filter.toSublattice (Filter.cofinite : Filter α))
      (PaperLib.Filter.toSublattice (Filter.cofinite : Filter β)) :=
    { toFun := fun S ↦ ⟨(e '' (S : Set α)ᶜ)ᶜ, by
        rw [PaperLib.Filter.mem_toSublattice, Filter.mem_cofinite, compl_compl]
        exact (Filter.mem_cofinite.mp S.prop).image e⟩
      map_inf' := fun S₁ S₂ ↦ Subtype.ext (by
        change (e '' ((S₁ : Set α) ∩ (S₂ : Set α))ᶜ)ᶜ =
          (e '' (S₁ : Set α)ᶜ)ᶜ ∩ (e '' (S₂ : Set α)ᶜ)ᶜ
        rw [Set.compl_inter, Set.image_union, Set.compl_union]) }
  let r : InfHom (PaperLib.Filter.toSublattice (Filter.cofinite : Filter β))
      (PaperLib.Filter.toSublattice (Filter.cofinite : Filter α)) :=
    { toFun := fun T ↦ ⟨e ⁻¹' (T : Set β), by
        rw [PaperLib.Filter.mem_toSublattice, Filter.mem_cofinite, ← Set.preimage_compl]
        exact (Filter.mem_cofinite.mp T.prop).preimage e.injective.injOn⟩
      map_inf' := fun T₁ T₂ ↦ Subtype.ext rfl }
  refine h.of_retraction s r fun S ↦ Subtype.ext ?_
  change e ⁻¹' (e '' (S : Set α)ᶜ)ᶜ = (S : Set α)
  rw [Set.preimage_compl, e.injective.preimage_image, compl_compl]

/-- Every meet-semilattice `𝒳` with a least element (`OrderBot 𝒳`) is good for any
meet-semilattice `𝒴`, witnessed by the constant map `x ↦ f ⊥`. -/
theorem IsSemilatticeGood.of_orderBot {𝒳 : Type v} {𝒴 : Type u}
    [SemilatticeInf 𝒳] [OrderBot 𝒳] [SemilatticeInf 𝒴] :
    IsSemilatticeGood 𝒳 𝒴 :=
  fun f ↦ ⟨InfHom.const 𝒳 (f ⊥), fun _ ↦ f.monotone bot_le⟩

end SemilatticeGood

end PaperLib.Order

/-! ### Goodness and `κ`-Goodness for Filters -/

namespace PaperLib.Filter

section FilterGood

variable {α : Type u}

/-- A filter `F : Filter α` is *good* for a meet-semilattice `𝒳` if every monotone map
`𝒳 →o toSublattice F` admits a meet-preserving minorant `InfHom 𝒳 (toSublattice F)`. -/
@[expose]
def IsGood (F : Filter α) (𝒳 : Type v) [SemilatticeInf 𝒳] : Prop :=
  PaperLib.Order.IsSemilatticeGood 𝒳 (toSublattice F)

/-- Definitional unfolding of `PaperLib.Filter.IsGood`. -/
theorem isGood_def (F : Filter α) (𝒳 : Type v) [SemilatticeInf 𝒳] :
    IsGood F 𝒳 = PaperLib.Order.IsSemilatticeGood 𝒳 (toSublattice F) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Filter.IsGood`. -/
@[simp, grind =]
theorem isGood_iff {F : Filter α} {𝒳 : Type v} [SemilatticeInf 𝒳] :
    IsGood F 𝒳 ↔ PaperLib.Order.IsSemilatticeGood 𝒳 (toSublattice F) :=
  Iff.rfl

/-- A filter `F : Filter α` is *`κ`-good* for a cardinal `κ : Cardinal.{v}` if `IsGood F` holds
for `toSublattice (Filter.cofinite : Filter β)` whenever `#β < κ`. -/
@[expose]
def IsKappaGood (F : Filter α) (κ : Cardinal.{v}) : Prop :=
  ∀ β : Type v, #β < κ → IsGood F (toSublattice (Filter.cofinite : Filter β))

/-- Definitional unfolding of `PaperLib.Filter.IsKappaGood`. -/
theorem isKappaGood_def (F : Filter α) (κ : Cardinal.{v}) :
    IsKappaGood F κ =
      ∀ β : Type v, #β < κ → IsGood F (toSublattice (Filter.cofinite : Filter β)) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Filter.IsKappaGood`. -/
@[grind =]
theorem isKappaGood_iff {F : Filter α} {κ : Cardinal.{v}} :
    IsKappaGood F κ ↔
      ∀ β : Type v, #β < κ → IsGood F (toSublattice (Filter.cofinite : Filter β)) :=
  Iff.rfl

/-- A filter `F` is `κ`-good if and only if it is good for the cofinite semilattice on
`μ.ord.ToType` for every cardinal `μ < κ`. -/
theorem isKappaGood_iff_forall_card_lt {F : Filter α} {κ : Cardinal.{v}} :
    IsKappaGood F κ ↔
      ∀ μ < κ, IsGood F (toSublattice (Filter.cofinite : Filter μ.ord.ToType)) := by
  refine ⟨fun h μ hμ ↦ h μ.ord.ToType ((Cardinal.mk_ord_toType μ).symm ▸ hμ), fun h β hβ ↦ ?_⟩
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_ord_toType #β).symm
  exact (h #β hβ).powcof_of_embedding e.toEmbedding

/-- A filter `F` is `(Order.succ κ)`-good if and only if it is good for the cofinite semilattice
on `κ.ord.ToType`. -/
theorem isKappaGood_succ_iff {F : Filter α} {κ : Cardinal.{v}} :
    IsKappaGood F (Order.succ κ) ↔
      IsGood F (toSublattice (Filter.cofinite : Filter κ.ord.ToType)) := by
  refine ⟨fun h ↦ h κ.ord.ToType ?_, fun h β hβ ↦ ?_⟩
  · rw [Cardinal.mk_ord_toType]
    exact Order.lt_succ κ
  · have hle : #β ≤ #κ.ord.ToType := by
      rw [Cardinal.mk_ord_toType]
      exact Order.lt_succ_iff.mp hβ
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
    exact h.powcof_of_embedding e

/-- A filter `F` is `(Order.succ κ)`-good if and only if it is good for the cofinite semilattice
on any type `β` of cardinality `κ`. -/
theorem isKappaGood_succ_iff_of_card_eq {F : Filter α} {β : Type v} {κ : Cardinal.{v}}
    (hβ : #β = κ) :
    IsKappaGood F (Order.succ κ) ↔ IsGood F (toSublattice (Filter.cofinite : Filter β)) := by
  rw [isKappaGood_succ_iff]
  obtain ⟨e⟩ := Cardinal.eq.mp (hβ.trans (Cardinal.mk_ord_toType κ).symm)
  exact ⟨fun h ↦ h.powcof_of_embedding e.toEmbedding,
    fun h ↦ h.powcof_of_embedding e.symm.toEmbedding⟩

/-- Downward monotonicity of `PaperLib.Filter.IsKappaGood` in the cardinal `κ`. -/
theorem IsKappaGood.mono {F : Filter α} {μ κ : Cardinal.{v}} (hF : IsKappaGood F κ)
    (hμκ : μ ≤ κ) : IsKappaGood F μ :=
  fun β hβ ↦ hF β (hβ.trans_le hμκ)

/-- Every principal pure filter `pure a` is good for every meet-semilattice `𝒳`. -/
theorem isGood_pure (a : α) (𝒳 : Type v) [SemilatticeInf 𝒳] :
    IsGood (pure a : Filter α) 𝒳 := by
  intro f
  refine ⟨InfHom.const 𝒳 ⟨{a}, Filter.mem_pure.mpr rfl⟩, fun x ↦ ?_⟩
  rw [toSublattice_le_iff]
  exact Set.singleton_subset_iff.mpr (Filter.mem_pure.mp (f x).prop)

/-- Every principal pure filter `pure a` is `κ`-good for every cardinal `κ`. -/
theorem isKappaGood_pure (a : α) (κ : Cardinal.{v}) :
    IsKappaGood (pure a : Filter α) κ :=
  fun β _ ↦ isGood_pure a (toSublattice (Filter.cofinite : Filter β))

private lemma isGood_powcof_nat (F : Filter α) :
    IsGood F (toSublattice (Filter.cofinite : Filter ℕ)) := by
  classical
  intro f
  let X : ℕ → toSublattice (Filter.cofinite : Filter ℕ) := fun n ↦
    ⟨{m : ℕ | n ≤ m}, by
      rw [mem_toSublattice, Filter.mem_cofinite]
      simpa [Set.compl_def, not_le] using Set.finite_lt_nat n⟩
  have hX_antitone : Antitone X := fun m n hmn k hk ↦ hmn.trans hk
  let μ : toSublattice (Filter.cofinite : Filter ℕ) → ℕ :=
    fun S ↦ (Filter.mem_cofinite.mp S.prop).toFinset.sup Nat.succ
  have hX_le : ∀ S, X (μ S) ≤ S := fun S m hm ↦ by
    by_contra hnot
    have hmem : m ∈ (Filter.mem_cofinite.mp S.prop).toFinset :=
      (Filter.mem_cofinite.mp S.prop).mem_toFinset.mpr hnot
    have hle : m + 1 ≤ μ S := Finset.le_sup (f := Nat.succ) hmem
    exact Nat.lt_le_asymm hle hm
  have hμ_inf : ∀ S₁ S₂, μ (S₁ ⊓ S₂) = μ S₁ ⊔ μ S₂ := fun S₁ S₂ ↦ by
    have hunion : (Filter.mem_cofinite.mp (S₁ ⊓ S₂).prop).toFinset =
        (Filter.mem_cofinite.mp S₁.prop).toFinset ∪ (Filter.mem_cofinite.mp S₂.prop).toFinset := by
      ext m
      simp [Set.Finite.mem_toFinset]
    change (Filter.mem_cofinite.mp (S₁ ⊓ S₂).prop).toFinset.sup Nat.succ = _
    rw [hunion, Finset.sup_union]
  refine ⟨{ toFun := fun S ↦ f (X (μ S)), map_inf' := fun S₁ S₂ ↦ ?_ },
    fun S ↦ f.monotone (hX_le S)⟩
  rw [hμ_inf]
  rcases le_total (μ S₁) (μ S₂) with hle | hle
  · have hf_le : f (X (μ S₂)) ≤ f (X (μ S₁)) := f.monotone (hX_antitone hle)
    rw [sup_of_le_right hle, inf_of_le_right hf_le]
  · have hf_le : f (X (μ S₁)) ≤ f (X (μ S₂)) := f.monotone (hX_antitone hle)
    rw [sup_of_le_left hle, inf_of_le_left hf_le]

/-- Every filter `F : Filter α` is unconditionally `ℵ₁`-good (`Order.succ ℵ₀`), proved via the
decreasing cofinite chain `X n = {m : ℕ | n ≤ m}`. -/
theorem isKappaGood_aleph_one (F : Filter α) :
    IsKappaGood F (Order.succ (ℵ₀ : Cardinal.{v})) := by
  have hcard : #(ULift.{v} ℕ) = (ℵ₀ : Cardinal.{v}) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  rw [isKappaGood_succ_iff_of_card_eq hcard]
  exact (isGood_powcof_nat F).powcof_of_embedding Equiv.ulift.toEmbedding

/-- The cofinite filter on `ℕ` is not `ℵ₂`-good (`Order.succ (Order.succ ℵ₀)`), witnessed by the
monotone map `S ↦ {k : ℕ | (Sᶜ).ncard ≤ k}` on `((Order.succ ℵ₀).ord.ToType)` and a pigeonhole
argument over `Finset ℕ`. -/
theorem not_isKappaGood_cofinite_nat_succ_aleph_one :
    ¬ IsKappaGood (Filter.cofinite : Filter ℕ)
      (Order.succ (Order.succ (ℵ₀ : Cardinal.{v}))) := by
  classical
  rw [isKappaGood_succ_iff]
  intro hgood
  let I := (Order.succ (ℵ₀ : Cardinal.{v})).ord.ToType
  have hI_unc : Uncountable I := by
    rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_ord_toType]
    exact Order.lt_succ ℵ₀
  let f : toSublattice (Filter.cofinite : Filter I) →o
      toSublattice (Filter.cofinite : Filter ℕ) :=
    { toFun := fun S ↦ ⟨{k : ℕ | (S : Set I)ᶜ.ncard ≤ k}, by
        rw [mem_toSublattice, Filter.mem_cofinite]
        simpa [Set.compl_def, not_le] using Set.finite_lt_nat ((S : Set I)ᶜ.ncard)⟩
      monotone' := fun S₁ S₂ hS k hk ↦ by
        have hsub : (S₂ : Set I)ᶜ ⊆ (S₁ : Set I)ᶜ := Set.compl_subset_compl.mpr hS
        have hfin : (S₁ : Set I)ᶜ.Finite := Filter.mem_cofinite.mp S₁.prop
        exact (Set.ncard_le_ncard hsub hfin).trans hk }
  obtain ⟨g, hg⟩ := hgood f
  let sing : I → toSublattice (Filter.cofinite : Filter I) := fun i ↦
    ⟨({i} : Set I)ᶜ, (Set.finite_singleton i).compl_mem_cofinite⟩
  let φ : I → Finset ℕ := fun i ↦ (Filter.mem_cofinite.mp (g (sing i)).prop).toFinset
  have hinf : ∃ A : Finset ℕ, (φ ⁻¹' {A}).Infinite := by
    by_contra h
    push Not at h
    have hcount : (Set.univ : Set I).Countable := by
      have huniv : (Set.univ : Set I) = ⋃ A : Finset ℕ, φ ⁻¹' {A} := by
        ext i
        simp
      rw [huniv]
      exact Set.countable_iUnion fun A ↦ (h A).countable
    exact Set.not_countable_univ hcount
  obtain ⟨A, hA_inf⟩ := hinf
  let M : ℕ := A.sup Nat.succ
  have hM_notMem : M ∉ A := fun hMA ↦
    Nat.lt_le_asymm (Nat.lt_succ_self M) (Finset.le_sup (f := Nat.succ) hMA)
  obtain ⟨T, hT_sub, hT_card⟩ := hA_inf.exists_subset_card_eq (M + 1)
  have hT_ne : T.Nonempty := Finset.card_pos.mp (hT_card ▸ Nat.succ_pos M)
  let finsetCompl : Finset I → toSublattice (Filter.cofinite : Filter I) := fun U ↦
    ⟨(U : Set I)ᶜ, mem_toSublattice.mpr U.finite_toSet.compl_mem_cofinite⟩
  have hg_T : ∀ (U : Finset I), U.Nonempty → (U : Set I) ⊆ φ ⁻¹' {A} →
      ((g (finsetCompl U) : toSublattice (Filter.cofinite : Filter ℕ)) : Set ℕ) =
        (A : Set ℕ)ᶜ := by
    intro U hUne hUsub
    induction hUne using Finset.Nonempty.cons_induction with
    | singleton i =>
      have hφi : φ i = A := by simpa using hUsub (Finset.mem_singleton_self i)
      have hsing : finsetCompl {i} = sing i := Subtype.ext (by simp [finsetCompl, sing])
      rw [hsing, ← hφi, Set.Finite.coe_toFinset, compl_compl]
    | cons i U hi hUne ih =>
      have hφi : φ i = A := by
        simpa using hUsub (Finset.mem_cons_self i U)
      have hUsub' : (U : Set I) ⊆ φ ⁻¹' {A} :=
        Set.Subset.trans (by simp) hUsub
      have hi_eq : (g (sing i) : Set ℕ) = (A : Set ℕ)ᶜ := by
        rw [← hφi, Set.Finite.coe_toFinset, compl_compl]
      have hS_eq : finsetCompl (Finset.cons i U hi) = sing i ⊓ finsetCompl U := by
        apply Subtype.ext
        change ((Finset.cons i U hi : Finset I) : Set I)ᶜ = _
        rw [Finset.coe_cons, Set.insert_eq, Set.compl_union]
        rfl
      rw [hS_eq, InfHomClass.map_inf, toSublattice_inf_coe, hi_eq, ih hUsub', Set.inter_self]
  let S_T := finsetCompl T
  have hM_in_g : M ∈ (g S_T : Set ℕ) := by
    rw [hg_T T hT_ne hT_sub]
    exact hM_notMem
  have hM_in_f : M ∈ (f S_T : Set ℕ) := hg S_T hM_in_g
  change (S_T : Set I)ᶜ.ncard ≤ M at hM_in_f
  have hncard : (S_T : Set I)ᶜ.ncard = M + 1 := by
    change ((T : Set I)ᶜᶜ).ncard = M + 1
    rw [compl_compl, Set.ncard_coe_finset, hT_card]
  omega

end FilterGood

end PaperLib.Filter
