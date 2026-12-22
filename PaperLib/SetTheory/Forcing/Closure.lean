module

public import PaperLib.SetTheory.Forcing.Basic
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Closure, Distributivity, Baire Dense Intersections, and Product Forcing

This module develops downward chain closure, directed closure, dense-open distributivity, ground
sequence realization, and binary, full, and bounded-support product constructions on forcing
preorders `(P, ≤)` in which `q ≤ p` signifies that `q` is a stronger condition extending `p`:

1. **Closure and distributivity classes**:
   `ω`-closure (`Forcing.IsOmegaClosed`), ordinal `< κ`-chain closure (`Forcing.IsClosedBelow`),
   `< κ`-directed closure (`Forcing.IsDirectedClosedBelow`), `ω`-distributivity
   (`Forcing.IsOmegaDistributive`), and `< κ`-distributivity (`Forcing.IsDistributiveBelow`), with
   monotonicity in `κ` and base finite-intersection closure below `ℵ₀`.
2. **Baire dense-open intersections, hierarchy equivalences, and ground sequence realization**:
   finite intersections of dense lower sets (`Forcing.IsDense.inter_of_isLowerSet`,
   `Forcing.isDense_biInter_finset`), `κ`-directed closure implying `κ`-closure
   (`Forcing.IsDirectedClosedBelow.isClosedBelow`), equivalence of `ℵ₁`-closure with `ω`-closure
   (`Forcing.isClosedBelow_aleph_one_iff_isOmegaClosed`) and `< ℵ₁`-distributivity with
   `ω`-distributivity (`Forcing.isDistributiveBelow_aleph_one_iff_isOmegaDistributive`), transfinite
   Baire recursion deriving `< κ`-distributivity from `κ`-closure
   (`Forcing.IsClosedBelow.isDistributiveBelow`, `Forcing.IsOmegaClosed.isOmegaDistributive`), and
   ground choice realization for `< κ`-indexed families of downward-persistent densely deciding
   relations (`Forcing.exists_ground_choice_of_isDistributiveBelow`,
   `Forcing.exists_ground_seq_of_isOmegaClosed`).
3. **Binary, full, and `< κ`-support product forcing**:
   coordinatewise compatibility and dense Cartesian products on `P × Q` (`Forcing.compat_prod_iff`,
   `Forcing.IsDense.prod`; openness of `D₁ ×ˢ D₂` is Mathlib's `IsLowerSet.prod`), filter
   projections `Order.PFilter.fst` and `Order.PFilter.snd` with `G = G.fst ×ˢ G.snd`
   (`Order.PFilter.coe_eq_fst_prod_snd`) and projected genericity (`Order.PFilter.IsGeneric.fst`,
   `Order.PFilter.IsGeneric.snd`), closure preservation on full products `∀ i, P i`, the
   `< κ`-support product `Forcing.BoundedSupportProd` and finite-support product
   `Forcing.FinSupportProd`, coordinatewise compatibility in `Forcing.FinSupportProd`
   (`Forcing.compat_finSupportProd_iff`), and regular-cardinal closure preservation
   (`Forcing.isClosedBelow_boundedSupportProd`,
   `Forcing.isDirectedClosedBelow_boundedSupportProd`).
4. **Concrete `[Nontrivial]` witnesses**:
   positive closure and distributivity witnesses on `(ℕ, ≤)` and `BoundedSupportProd ℵ₁` over
   `WithTop ℕ`, contrasted with negative witnesses on `ℕᵒᵈ` (`(ℕ, ≥)`) and the Cohen binary tree
   `Forcing.BinaryTreeCond`.

## Main declarations

- `Forcing.IsOmegaClosed`, `Forcing.IsClosedBelow`, `Forcing.IsDirectedClosedBelow`: countable
  chain closure, `< κ`-ordinal chain closure, and `< κ`-directed closure of a forcing preorder.
- `Forcing.IsOmegaDistributive`, `Forcing.IsDistributiveBelow`: density of countable and
  `< κ`-sized intersections of dense lower (open) sets.
- `Forcing.IsDense.inter_of_isLowerSet`, `Forcing.isDense_biInter_finset`,
  `Forcing.isDense_iInter_finite`: finite intersections of dense lower sets are dense.
- `Forcing.IsDirectedClosedBelow.isClosedBelow`,
  `Forcing.isClosedBelow_aleph_one_iff_isOmegaClosed`,
  `Forcing.isDistributiveBelow_aleph_one_iff_isOmegaDistributive`: hierarchy implications and `ℵ₁`
  characterizations of `ω`-closure and `ω`-distributivity.
- `Forcing.IsClosedBelow.isDistributiveBelow`, `Forcing.IsOmegaClosed.isOmegaDistributive`:
  transfinite Baire theorem that `κ`-closure implies `< κ`-distributivity.
- `Forcing.exists_ground_choice_of_isDistributiveBelow`,
  `Forcing.exists_ground_seq_of_isOmegaDistributive`,
  `Forcing.exists_ground_seq_of_isOmegaClosed`: ground-model realization of `< κ`-sequences and
  `ℕ`-sequences under distributivity and `ω`-closure.
- `Forcing.compat_prod_iff`, `Forcing.IsDense.prod`, `Order.PFilter.fst`, `Order.PFilter.snd`,
  `Order.PFilter.coe_eq_fst_prod_snd`, `Order.PFilter.IsGeneric.fst`,
  `Order.PFilter.IsGeneric.snd`: binary product compatibility, density, filter decomposition, and
  projected genericity.
- `Forcing.support`, `Forcing.BoundedSupportProd`, `Forcing.FinSupportProd`,
  `Forcing.compat_finSupportProd_iff`, `Forcing.isClosedBelow_boundedSupportProd`,
  `Forcing.isDirectedClosedBelow_boundedSupportProd`: `< κ`-support and finite-support products,
  coordinatewise compatibility, and closure under regular cardinals.
- `Forcing.isOmegaClosed_nat`, `Forcing.isDirectedClosedBelow_nat`,
  `Forcing.not_isOmegaClosed_orderDual_nat`, `Forcing.not_isOmegaClosed_binaryTreeCond`,
  `Forcing.not_isOmegaDistributive_binaryTreeCond`: nontrivial positive and negative witnesses.

## References

* Vera Fischer, Corey Bacal Switzer, *Cohen Preservation and Independence*, arXiv:2208.09854
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Cardinal Ordinal

universe u v

namespace Forcing

/-! ### Closure and distributivity classes -/

section Defs

/-- A forcing preorder `P` is `ω`-closed (countably closed) if every descending sequence
`f : ℕ → P` admits a lower bound in `P`. -/
class IsOmegaClosed (P : Type u) [Preorder P] : Prop where
  /-- Every antitone `ℕ`-sequence in `P` admits a lower bound `q : P`. -/
  exists_lowerBound_nat : ∀ f : ℕ → P, Antitone f → ∃ q : P, ∀ n : ℕ, q ≤ f n

@[grind =]
theorem isOmegaClosed_iff (P : Type u) [Preorder P] :
    IsOmegaClosed P ↔ ∀ f : ℕ → P, Antitone f → ∃ q : P, ∀ n : ℕ, q ≤ f n :=
  ⟨fun h ↦ h.exists_lowerBound_nat, fun h ↦ ⟨h⟩⟩

/-- A forcing preorder `P` is `κ`-closed if every nonempty descending transfinite sequence indexed
by `Set.Iio γ` for an ordinal `0 < γ` of cardinality `γ.card < κ` admits a lower bound in `P`. -/
class IsClosedBelow (P : Type u) [Preorder P] (κ : Cardinal.{u}) : Prop where
  /-- Every nonempty antitone ordinal-indexed chain of length `< κ` admits a lower bound. -/
  exists_lowerBound_ord :
    ∀ ⦃γ : Ordinal.{u}⦄, 0 < γ → γ.card < κ →
      ∀ f : Set.Iio γ → P, Antitone f → ∃ q : P, ∀ x : Set.Iio γ, q ≤ f x

@[grind =]
theorem isClosedBelow_iff (P : Type u) [Preorder P] (κ : Cardinal.{u}) :
    IsClosedBelow P κ ↔
      ∀ ⦃γ : Ordinal.{u}⦄, 0 < γ → γ.card < κ →
        ∀ f : Set.Iio γ → P, Antitone f → ∃ q : P, ∀ x : Set.Iio γ, q ≤ f x :=
  ⟨fun h ↦ h.exists_lowerBound_ord, fun h ↦ ⟨h⟩⟩

/-- `κ`-closure is antitone in the cardinal bound `κ`: if `P` is `κ₂`-closed and `κ₁ ≤ κ₂`, then
`P` is `κ₁`-closed. -/
theorem IsClosedBelow.mono {P : Type u} [Preorder P] {κ₁ κ₂ : Cardinal.{u}}
    (h : IsClosedBelow P κ₂) (hκ : κ₁ ≤ κ₂) : IsClosedBelow P κ₁ where
  exists_lowerBound_ord _ hγ0 hγ f hf := h.exists_lowerBound_ord hγ0 (hγ.trans_le hκ) f hf

/-- A forcing preorder `P` is `κ`-directed closed if every nonempty downward-directed subset
`D ⊆ P` with `#D < κ` admits a lower bound in `P`. -/
class IsDirectedClosedBelow (P : Type u) [Preorder P] (κ : Cardinal.{u}) : Prop where
  /-- Every nonempty downward-directed subset of `P` of cardinality `< κ` admits a lower bound. -/
  exists_lowerBound_directed :
    ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≥ ·) D → #D < κ → ∃ q : P, ∀ d ∈ D, q ≤ d

@[grind =]
theorem isDirectedClosedBelow_iff (P : Type u) [Preorder P] (κ : Cardinal.{u}) :
    IsDirectedClosedBelow P κ ↔
      ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≥ ·) D → #D < κ → ∃ q : P, ∀ d ∈ D, q ≤ d :=
  ⟨fun h ↦ h.exists_lowerBound_directed, fun h ↦ ⟨h⟩⟩

/-- `κ`-directed closure is antitone in the cardinal bound `κ`: if `P` is `κ₂`-directed closed and
`κ₁ ≤ κ₂`, then `P` is `κ₁`-directed closed. -/
theorem IsDirectedClosedBelow.mono {P : Type u} [Preorder P] {κ₁ κ₂ : Cardinal.{u}}
    (h : IsDirectedClosedBelow P κ₂) (hκ : κ₁ ≤ κ₂) : IsDirectedClosedBelow P κ₁ where
  exists_lowerBound_directed _ hne hdir hcard :=
    h.exists_lowerBound_directed hne hdir (hcard.trans_le hκ)

/-- A forcing preorder `P` is `ω`-distributive if the intersection of every countable sequence of
dense lower (open) subsets of `P` is dense in `P`. -/
class IsOmegaDistributive (P : Type u) [Preorder P] : Prop where
  /-- Countable intersections of dense lower subsets of `P` are dense in `P`. -/
  isDense_iInter_nat :
    ∀ D : ℕ → Set P, (∀ n, IsDense (D n)) → (∀ n, IsLowerSet (D n)) → IsDense (⋂ n : ℕ, D n)

@[grind =]
theorem isOmegaDistributive_iff (P : Type u) [Preorder P] :
    IsOmegaDistributive P ↔
      ∀ D : ℕ → Set P, (∀ n, IsDense (D n)) → (∀ n, IsLowerSet (D n)) → IsDense (⋂ n : ℕ, D n) :=
  ⟨fun h ↦ h.isDense_iInter_nat, fun h ↦ ⟨h⟩⟩

/-- In an `ω`-distributive forcing preorder, the intersection of any family of dense lower subsets
indexed by a countable sort is dense. -/
theorem isDense_iInter_countable {P : Type u} [Preorder P] [IsOmegaDistributive P]
    {ι : Sort*} [Countable ι] {D : ι → Set P}
    (hd : ∀ i, IsDense (D i)) (hlow : ∀ i, IsLowerSet (D i)) : IsDense (⋂ i : ι, D i) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    rw [← he.iInter_comp]
    exact IsOmegaDistributive.isDense_iInter_nat (fun n ↦ D (e n))
      (fun n ↦ hd (e n)) (fun n ↦ hlow (e n))

/-- A forcing preorder `P` is `< κ`-distributive if for every index type `I` in the same universe
with `#I < κ`, the intersection of any `I`-indexed family of dense lower (open) subsets of `P` is
dense in `P`. -/
class IsDistributiveBelow (P : Type u) [Preorder P] (κ : Cardinal.{u}) : Prop where
  /-- Intersections of `< κ`-many dense lower subsets of `P` are dense in `P`. -/
  isDense_iInter :
    ∀ {I : Type u}, #I < κ → ∀ D : I → Set P,
      (∀ i, IsDense (D i)) → (∀ i, IsLowerSet (D i)) → IsDense (⋂ i : I, D i)

@[grind =]
theorem isDistributiveBelow_iff (P : Type u) [Preorder P] (κ : Cardinal.{u}) :
    IsDistributiveBelow P κ ↔
      ∀ {I : Type u}, #I < κ → ∀ D : I → Set P,
        (∀ i, IsDense (D i)) → (∀ i, IsLowerSet (D i)) → IsDense (⋂ i : I, D i) :=
  ⟨fun h ↦ h.isDense_iInter, fun h ↦ ⟨h⟩⟩

/-- `< κ`-distributivity is antitone in the cardinal bound `κ`: if `P` is `< κ₂`-distributive and
`κ₁ ≤ κ₂`, then `P` is `< κ₁`-distributive. -/
theorem IsDistributiveBelow.mono {P : Type u} [Preorder P] {κ₁ κ₂ : Cardinal.{u}}
    (h : IsDistributiveBelow P κ₂) (hκ : κ₁ ≤ κ₂) : IsDistributiveBelow P κ₁ where
  isDense_iInter hI D hd hlow := h.isDense_iInter (hI.trans_le hκ) D hd hlow

end Defs

/-! ### Baire dense-open intersections, hierarchy equivalences, and ground sequences -/

section BaireAndHierarchy

/-- The intersection of a dense lower (open) subset `D₁` with any dense subset `D₂` is dense. -/
theorem IsDense.inter_of_isLowerSet {P : Type*} [Preorder P] {D₁ D₂ : Set P}
    (hD₁ : IsDense D₁) (hlow₁ : IsLowerSet D₁) (hD₂ : IsDense D₂) : IsDense (D₁ ∩ D₂) := by
  rw [isDense_iff] at hD₁ hD₂ ⊢
  intro p
  obtain ⟨q₁, hq₁p, hq₁⟩ := hD₁ p
  obtain ⟨q₂, hq₂q₁, hq₂⟩ := hD₂ q₁
  exact ⟨q₂, hq₂q₁.trans hq₁p, hlow₁ hq₂q₁ hq₁, hq₂⟩

/-- Every finite intersection of dense lower (open) subsets of a forcing preorder is dense. -/
theorem isDense_biInter_finset {P : Type*} [Preorder P] {ι : Type*} {s : Finset ι}
    {D : ι → Set P} (hd : ∀ i ∈ s, IsDense (D i)) (hlow : ∀ i ∈ s, IsLowerSet (D i)) :
    IsDense (⋂ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hd a (Finset.mem_insert_self a s)).inter_of_isLowerSet
      (hlow a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hlow i (Finset.mem_insert_of_mem hi)))

/-- Every intersection of dense lower (open) subsets indexed by a finite sort is dense. -/
theorem isDense_iInter_finite {P : Type*} [Preorder P] {ι : Sort*} [Finite ι]
    {D : ι → Set P} (hd : ∀ i, IsDense (D i)) (hlow : ∀ i, IsLowerSet (D i)) :
    IsDense (⋂ i : ι, D i) := by
  cases nonempty_fintype (PLift ι)
  have heq : (⋂ i : ι, D i) = ⋂ x ∈ (Finset.univ : Finset (PLift ι)), D x.down := by
    ext p; simp [PLift.forall]
  exact heq ▸ isDense_biInter_finset (fun x _ ↦ hd x.down) (fun x _ ↦ hlow x.down)

/-- Every forcing preorder is `ℵ₀`-directed closed because every nonempty finite downward-directed
set contains a lower bound of all its elements. -/
instance instIsDirectedClosedBelowAleph0 (P : Type u) [Preorder P] :
    IsDirectedClosedBelow P ℵ₀ where
  exists_lowerBound_directed D hne hdir hcard := by
    classical
    have hfin : D.Finite := Cardinal.mk_set_lt_aleph0_iff.mp hcard
    have haux : ∀ t : Finset P, (↑t : Set P) ⊆ D → ∃ q ∈ D, ∀ d ∈ t, q ≤ d := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _
        obtain ⟨q, hq⟩ := hne
        exact ⟨q, hq, by simp⟩
      | insert a t _ ih =>
        intro hsub
        obtain ⟨q₁, hq₁D, hq₁⟩ := ih fun x hx ↦ hsub (Finset.mem_insert_of_mem hx)
        obtain ⟨q, hqD, hqa, hqq₁⟩ := hdir a (hsub (Finset.mem_insert_self a t)) q₁ hq₁D
        refine ⟨q, hqD, fun d hd ↦ ?_⟩
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact hqa
        · exact hqq₁.trans (hq₁ d hd)
    obtain ⟨q, _, hq⟩ := haux hfin.toFinset (by simp)
    exact ⟨q, fun d hd ↦ hq d (hfin.mem_toFinset.mpr hd)⟩

/-- Every `κ`-directed closed forcing preorder is `κ`-closed. -/
theorem IsDirectedClosedBelow.isClosedBelow {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    (h : IsDirectedClosedBelow P κ) : IsClosedBelow P κ where
  exists_lowerBound_ord γ hγ0 hγ f hf := by
    let g : γ.ToType → P := fun z ↦ f (Ordinal.ToType.toOrd z)
    have hrange : Set.range f = Set.range g := by
      ext p
      simp only [Set.mem_range, g]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨Ordinal.ToType.mk x, by simpa using hx⟩,
        fun ⟨z, hz⟩ ↦ ⟨Ordinal.ToType.toOrd z, hz⟩⟩
    have hdir : DirectedOn (· ≥ ·) (Set.range f) := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      exact ⟨f (max x y), Set.mem_range_self _, hf (le_max_left x y), hf (le_max_right x y)⟩
    have hcard : #(Set.range f) < κ := by
      rw [hrange]
      exact Cardinal.mk_range_le.trans_lt ((Cardinal.mk_toType γ).trans_lt hγ)
    obtain ⟨q, hq⟩ := h.exists_lowerBound_directed
      ⟨f ⟨0, hγ0⟩, Set.mem_range_self (⟨0, hγ0⟩ : Set.Iio γ)⟩ hdir hcard
    exact ⟨q, fun x ↦ hq (f x) (Set.mem_range_self x)⟩

/-- Typeclass instance deriving `IsClosedBelow P κ` from `[IsDirectedClosedBelow P κ]`. -/
instance instIsClosedBelowOfIsDirectedClosedBelow {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    [h : IsDirectedClosedBelow P κ] : IsClosedBelow P κ :=
  h.isClosedBelow

private def cumMax {α : Type*} [LinearOrder α] (e : ℕ → α) : ℕ → α
  | 0 => e 0
  | n + 1 => max (cumMax e n) (e (n + 1))

private lemma cumMax_monotone {α : Type*} [LinearOrder α] (e : ℕ → α) : Monotone (cumMax e) :=
  monotone_nat_of_le_succ fun n ↦ le_max_left (cumMax e n) (e (n + 1))

private lemma le_cumMax_self {α : Type*} [LinearOrder α] (e : ℕ → α) (n : ℕ) :
    e n ≤ cumMax e n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right (cumMax e n) (e (n + 1))

/-- A forcing preorder `P` is `ℵ₁`-closed if and only if `P` is `ω`-closed. -/
theorem isClosedBelow_aleph_one_iff_isOmegaClosed {P : Type u} [Preorder P] :
    IsClosedBelow P (Cardinal.aleph 1) ↔ IsOmegaClosed P := by
  refine ⟨fun h ↦ ⟨fun f hf ↦ ?_⟩, fun h ↦ ⟨fun γ hγ0 hγ f hf ↦ ?_⟩⟩
  · let idx : Set.Iio (ω : Ordinal.{u}) → ℕ :=
      fun x ↦ Classical.choose (Ordinal.lt_omega0.mp x.property)
    have hidx : ∀ x : Set.Iio (ω : Ordinal.{u}), (idx x : Ordinal.{u}) = x.val :=
      fun x ↦ (Classical.choose_spec (Ordinal.lt_omega0.mp x.property)).symm
    have hanti : Antitone (fun x : Set.Iio (ω : Ordinal.{u}) ↦ f (idx x)) := by
      intro x y hxy
      have hcast : (idx x : Ordinal.{u}) ≤ (idx y : Ordinal.{u}) :=
        (hidx x).trans_le ((Subtype.coe_le_coe.mpr hxy).trans_eq (hidx y).symm)
      exact hf (Nat.cast_le.mp hcast)
    have hcard : (ω : Ordinal.{u}).card < Cardinal.aleph 1 := by simp
    obtain ⟨q, hq⟩ := h.exists_lowerBound_ord Ordinal.omega0_pos hcard _ hanti
    refine ⟨q, fun n ↦ ?_⟩
    let x : Set.Iio (ω : Ordinal.{u}) := ⟨n, Ordinal.natCast_lt_omega0 n⟩
    have hxn : idx x = n := Nat.cast_injective (hidx x)
    exact hxn ▸ hq x
  · have hlt : γ < ω_ 1 := Cardinal.lt_omega_iff_card_lt.mpr hγ
    have hcnt : Countable (Set.Iio γ) :=
      Set.countable_coe_iff.mp (Cardinal.countable_Iio_of_lt_omega_one hlt)
    have hne : Nonempty (Set.Iio γ) := ⟨⟨0, hγ0⟩⟩
    obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio γ)
    obtain ⟨q, hq⟩ := h.exists_lowerBound_nat (fun n ↦ f (cumMax e n))
      (hf.comp_monotone (cumMax_monotone e))
    refine ⟨q, fun x ↦ ?_⟩
    obtain ⟨n, rfl⟩ := he x
    exact (hq n).trans (hf (le_cumMax_self e n))

/-- A forcing preorder `P` is `< ℵ₁`-distributive if and only if `P` is `ω`-distributive. -/
theorem isDistributiveBelow_aleph_one_iff_isOmegaDistributive {P : Type u} [Preorder P] :
    IsDistributiveBelow P (Cardinal.aleph 1) ↔ IsOmegaDistributive P := by
  refine ⟨fun h ↦ ⟨fun D hd hlow ↦ ?_⟩, fun h ↦ ⟨fun {I} hI D hd hlow ↦ ?_⟩⟩
  · have hcard : #(ULift.{u} ℕ) < Cardinal.aleph 1 := by simp
    have heq : (⋂ n : ℕ, D n) = ⋂ k : ULift.{u} ℕ, D k.down := by
      ext p; simp [ULift.forall]
    exact heq ▸ h.isDense_iInter hcard (fun k ↦ D k.down) (fun k ↦ hd k.down) (fun k ↦ hlow k.down)
  · have hcnt : Countable I := Cardinal.mk_le_aleph0_iff.mp (Cardinal.lt_aleph_one_iff.mp hI)
    exact @isDense_iInter_countable P _ h I hcnt D hd hlow

private noncomputable def baireStep {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    (hP : IsClosedBelow P κ) {γ : Ordinal.{u}} (hγ : γ.card < κ)
    (E : Set.Iio γ → Set P) (hd : ∀ x, IsDense (E x)) (p : P)
    (x : Set.Iio γ) (rec : ∀ z : Set.Iio γ, z < x → P) : P :=
  let pref : Set.Iio x.val → P := fun y ↦
    rec ⟨y.val, Set.mem_Iio.mpr (lt_trans y.property x.property)⟩ (Subtype.coe_lt_coe.mp
        (Set.mem_Iio.mp y.property))
  if hx0 : x.val = 0 then
    Classical.choose ((isDense_iff.mp (hd x)) p)
  else
    @dite P (Antitone pref) (Classical.propDecidable _)
      (fun hanti ↦
        let hpos : 0 < x.val := pos_iff_ne_zero.mpr hx0
        let hcard : x.val.card < κ := (Ordinal.card_le_card (le_of_lt x.property)).trans_lt hγ
        let r := Classical.choose (hP.exists_lowerBound_ord hpos hcard pref hanti)
        Classical.choose ((isDense_iff.mp (hd x)) r))
      (fun _ ↦ p)

private noncomputable def baireChain {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    (hP : IsClosedBelow P κ) {γ : Ordinal.{u}} (hγ : γ.card < κ)
    (E : Set.Iio γ → Set P) (hd : ∀ x, IsDense (E x)) (p : P) : Set.Iio γ → P :=
  (wellFounded_lt (α := Set.Iio γ)).fix (baireStep hP hγ E hd p)

private lemma baireChain_spec {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    (hP : IsClosedBelow P κ) {γ : Ordinal.{u}} (hγ : γ.card < κ)
    (E : Set.Iio γ → Set P) (hd : ∀ x, IsDense (E x)) (p : P) (x : Set.Iio γ) :
    (∀ y : Set.Iio γ, y < x →
      baireChain hP hγ E hd p x ≤ baireChain hP hγ E hd p y) ∧
    baireChain hP hγ E hd p x ≤ p ∧
    baireChain hP hγ E hd p x ∈ E x := by
  classical
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    have hunf : baireChain hP hγ E hd p x =
        baireStep hP hγ E hd p x (fun z _ ↦ baireChain hP hγ E hd p z) :=
      WellFounded.fix_eq _ _ x
    let pref : Set.Iio x.val → P := fun y ↦
      baireChain hP hγ E hd p ⟨y.val, Set.mem_Iio.mpr (lt_trans y.property x.property)⟩
    by_cases hx0 : x.val = 0
    · have hval : baireChain hP hγ E hd p x = Classical.choose ((isDense_iff.mp (hd x)) p) := by
        rw [hunf, baireStep]; simp [hx0]
      have hspec := Classical.choose_spec ((isDense_iff.mp (hd x)) p)
      refine ⟨fun y hyx ↦ ?_, hval ▸ hspec.1, hval ▸ hspec.2⟩
      exact False.elim ((not_lt.mpr (zero_le)) (hx0 ▸ Subtype.coe_lt_coe.mpr hyx))
    · have hanti : Antitone pref := by
        intro y₁ y₂ hy₁₂
        rcases eq_or_lt_of_le hy₁₂ with rfl | hlt
        · exact le_rfl
        · let z₁ : Set.Iio γ := ⟨y₁.val, Set.mem_Iio.mpr (lt_trans y₁.property x.property)⟩
          let z₂ : Set.Iio γ := ⟨y₂.val, Set.mem_Iio.mpr (lt_trans y₂.property x.property)⟩
          exact (ih z₂ (Subtype.coe_lt_coe.mp (Set.mem_Iio.mp y₂.property))).1 z₁ hlt
      have hpos : 0 < x.val := pos_iff_ne_zero.mpr hx0
      have hcard : x.val.card < κ := (Ordinal.card_le_card (le_of_lt x.property)).trans_lt hγ
      let r := Classical.choose (hP.exists_lowerBound_ord hpos hcard pref hanti)
      have hr := Classical.choose_spec (hP.exists_lowerBound_ord hpos hcard pref hanti)
      have hval : baireChain hP hγ E hd p x = Classical.choose ((isDense_iff.mp (hd x)) r) := by
        rw [hunf, baireStep]; simp [hx0, pref, hanti, r]
      have hqspec := Classical.choose_spec ((isDense_iff.mp (hd x)) r)
      have hstep : ∀ y : Set.Iio γ, y < x →
          baireChain hP hγ E hd p x ≤ baireChain hP hγ E hd p y :=
        fun y hyx ↦ hval ▸ hqspec.1.trans (hr ⟨y.val, Subtype.coe_lt_coe.mpr hyx⟩)
      let x₀ : Set.Iio γ := ⟨0, Set.mem_Iio.mpr (lt_trans hpos x.property)⟩
      have hx₀ : x₀ < x := Subtype.coe_lt_coe.mp hpos
      exact ⟨hstep, (hstep x₀ hx₀).trans (ih x₀ hx₀).2.1, hval ▸ hqspec.2⟩

/-- **Baire Dense-Open Intersection Theorem**: every `κ`-closed forcing preorder is
`< κ`-distributive. -/
theorem IsClosedBelow.isDistributiveBelow {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    (h : IsClosedBelow P κ) : IsDistributiveBelow P κ where
  isDense_iInter {I} hI D hd hlow := by
    let γ : Ordinal.{u} := (#I).ord
    have hγcard : γ.card = #I := Cardinal.card_ord (#I)
    have hγ : γ.card < κ := hγcard.trans_lt hI
    obtain ⟨e₀⟩ := Cardinal.eq.mp ((Cardinal.mk_toType γ).trans hγcard)
    let φ : Set.Iio γ ≃ I := Ordinal.ToType.mk.toEquiv.trans e₀
    rw [isDense_iff]
    intro p
    rcases eq_zero_or_pos γ with h0 | hγpos
    · have hEmptyI : IsEmpty I := by
        rw [← Cardinal.mk_eq_zero_iff, ← hγcard, h0, Ordinal.card_zero]
      exact ⟨p, le_rfl, by simp⟩
    · let E : Set.Iio γ → Set P := fun x ↦ D (φ x)
      have hEd : ∀ x, IsDense (E x) := fun x ↦ hd (φ x)
      let seq := baireChain h hγ E hEd p
      have hanti : Antitone seq := fun x y hxy ↦
        (eq_or_lt_of_le hxy).elim (fun heq ↦ heq ▸ le_rfl)
          fun hlt ↦ (baireChain_spec h hγ E hEd p y).1 x hlt
      obtain ⟨q, hq⟩ := h.exists_lowerBound_ord hγpos hγ seq hanti
      let x₀ : Set.Iio γ := ⟨0, hγpos⟩
      refine ⟨q, (hq x₀).trans (baireChain_spec h hγ E hEd p x₀).2.1, Set.mem_iInter.mpr fun i ↦ ?_⟩
      let x : Set.Iio γ := φ.symm i
      have hmem : seq x ∈ D i := by simpa [E, x] using (baireChain_spec h hγ E hEd p x).2.2
      exact hlow i (hq x) hmem

/-- Typeclass instance deriving `IsDistributiveBelow P κ` from `[IsClosedBelow P κ]`. -/
instance instIsDistributiveBelowOfIsClosedBelow {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    [h : IsClosedBelow P κ] : IsDistributiveBelow P κ :=
  h.isDistributiveBelow

/-- Every `ω`-closed forcing preorder is `ω`-distributive. -/
theorem IsOmegaClosed.isOmegaDistributive {P : Type u} [Preorder P]
    (h : IsOmegaClosed P) : IsOmegaDistributive P :=
  isDistributiveBelow_aleph_one_iff_isOmegaDistributive.mp
    (isClosedBelow_aleph_one_iff_isOmegaClosed.mpr h).isDistributiveBelow

/-- Typeclass instance deriving `IsOmegaDistributive P` from `[IsOmegaClosed P]`. -/
instance instIsOmegaDistributiveOfIsOmegaClosed {P : Type u} [Preorder P]
    [h : IsOmegaClosed P] : IsOmegaDistributive P :=
  h.isOmegaDistributive

/-- **Ground Realization of `< κ`-Sequences**: if `P` is `< κ`-distributive, `#I < κ`, and each
relation `R i : P → Y i → Prop` is downward persistent and densely deciding in `P`, then every
condition `p : P` admits a strengthening `q ≤ p` and a ground choice function `g : ∀ i, Y i`
simultaneously deciding `R i q (g i)` for all `i : I`. -/
theorem exists_ground_choice_of_isDistributiveBelow {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    [IsDistributiveBelow P κ] {I : Type u} (hI : #I < κ) {Y : I → Type*}
    (R : ∀ i, P → Y i → Prop)
    (hpersist : ∀ i {p q : P} {y : Y i}, q ≤ p → R i p y → R i q y)
    (hdense : ∀ i (p : P), ∃ q ≤ p, ∃ y : Y i, R i q y) (p : P) :
    ∃ q ≤ p, ∃ g : ∀ i : I, Y i, ∀ i : I, R i q (g i) := by
  let D : I → Set P := fun i ↦ {r : P | ∃ y : Y i, R i r y}
  have hd : ∀ i, IsDense (D i) := fun i ↦ isDense_iff.mpr (hdense i)
  have hlow : ∀ i, IsLowerSet (D i) := fun i _ _ hle ⟨y, hy⟩ ↦ ⟨y, hpersist i hle hy⟩
  obtain ⟨q, hqp, hqmem⟩ := (isDense_iff.mp (IsDistributiveBelow.isDense_iInter hI D hd hlow)) p
  have hall : ∀ i : I, ∃ y : Y i, R i q y := fun i ↦ Set.mem_iInter.mp hqmem i
  exact ⟨q, hqp, fun i ↦ Classical.choose (hall i), fun i ↦ Classical.choose_spec (hall i)⟩

/-- Countable ground-sequence realization in any `ω`-distributive forcing preorder. -/
theorem exists_ground_seq_of_isOmegaDistributive {P : Type u} [Preorder P]
    [IsOmegaDistributive P] {Y : ℕ → Type*} (R : ∀ n, P → Y n → Prop)
    (hpersist : ∀ n {p q : P} {y : Y n}, q ≤ p → R n p y → R n q y)
    (hdense : ∀ n (p : P), ∃ q ≤ p, ∃ y : Y n, R n q y) (p : P) :
    ∃ q ≤ p, ∃ g : ∀ n : ℕ, Y n, ∀ n : ℕ, R n q (g n) := by
  let D : ℕ → Set P := fun n ↦ {r : P | ∃ y : Y n, R n r y}
  have hd : ∀ n, IsDense (D n) := fun n ↦ isDense_iff.mpr (hdense n)
  have hlow : ∀ n, IsLowerSet (D n) := fun n _ _ hle ⟨y, hy⟩ ↦ ⟨y, hpersist n hle hy⟩
  obtain ⟨q, hqp, hqmem⟩ := (isDense_iff.mp (IsOmegaDistributive.isDense_iInter_nat D hd hlow)) p
  have hall : ∀ n : ℕ, ∃ y : Y n, R n q y := fun n ↦ Set.mem_iInter.mp hqmem n
  exact ⟨q, hqp, fun n ↦ Classical.choose (hall n), fun n ↦ Classical.choose_spec (hall n)⟩

/-- Countable ground-sequence realization in any `ω`-closed forcing preorder. -/
theorem exists_ground_seq_of_isOmegaClosed {P : Type u} [Preorder P]
    [IsOmegaClosed P] {Y : ℕ → Type*} (R : ∀ n, P → Y n → Prop)
    (hpersist : ∀ n {p q : P} {y : Y n}, q ≤ p → R n p y → R n q y)
    (hdense : ∀ n (p : P), ∃ q ≤ p, ∃ y : Y n, R n q y) (p : P) :
    ∃ q ≤ p, ∃ g : ∀ n : ℕ, Y n, ∀ n : ℕ, R n q (g n) :=
  exists_ground_seq_of_isOmegaDistributive R hpersist hdense p

end BaireAndHierarchy

/-! ### Binary product forcing and filter projections -/

section BinaryProd

variable {P : Type*} [Preorder P] {Q : Type*} [Preorder Q]

/-- Two pairs in `P × Q` are compatible if and only if their first and second coordinates are
compatible in `P` and `Q`, respectively. -/
@[simp, grind =]
theorem compat_prod_iff {p₁ p₂ : P} {q₁ q₂ : Q} :
    Compat (p₁, q₁) (p₂, q₂) ↔ Compat p₁ p₂ ∧ Compat q₁ q₂ := by
  simp only [compat_iff, Prod.exists, Prod.mk_le_mk]
  exact ⟨fun ⟨r₁, r₂, ⟨hr₁p₁, hr₂q₁⟩, hr₁p₂, hr₂q₂⟩ ↦ ⟨⟨r₁, hr₁p₁, hr₁p₂⟩, ⟨r₂, hr₂q₁, hr₂q₂⟩⟩,
    fun ⟨⟨r₁, hr₁p₁, hr₁p₂⟩, ⟨r₂, hr₂q₁, hr₂q₂⟩⟩ ↦ ⟨r₁, r₂, ⟨hr₁p₁, hr₂q₁⟩, hr₁p₂, hr₂q₂⟩⟩

/-- If `D₁ ⊆ P` is dense in `P` and `D₂ ⊆ Q` is dense in `Q`, then `D₁ ×ˢ D₂` is dense in
`P × Q`. -/
theorem IsDense.prod {D₁ : Set P} {D₂ : Set Q} (hD₁ : IsDense D₁) (hD₂ : IsDense D₂) :
    IsDense (D₁ ×ˢ D₂) := by
  rw [isDense_iff] at hD₁ hD₂ ⊢
  rintro ⟨p, q⟩
  obtain ⟨p', hp', hp'D⟩ := hD₁ p
  obtain ⟨q', hq', hq'D⟩ := hD₂ q
  exact ⟨(p', q'), ⟨hp', hq'⟩, hp'D, hq'D⟩

/-- Binary product of `ω`-closed forcing preorders is `ω`-closed. -/
instance instIsOmegaClosedProd [IsOmegaClosed P] [IsOmegaClosed Q] : IsOmegaClosed (P × Q) where
  exists_lowerBound_nat f hf := by
    obtain ⟨p, hp⟩ := IsOmegaClosed.exists_lowerBound_nat (fun n ↦ (f n).1) fun _ _ h ↦ (hf h).1
    obtain ⟨q, hq⟩ := IsOmegaClosed.exists_lowerBound_nat (fun n ↦ (f n).2) fun _ _ h ↦ (hf h).2
    exact ⟨(p, q), fun n ↦ ⟨hp n, hq n⟩⟩

end BinaryProd

section BinaryProdCard

variable {P Q : Type u} [Preorder P] [Preorder Q] {κ : Cardinal.{u}}

/-- Binary product of `κ`-closed forcing preorders is `κ`-closed. -/
instance instIsClosedBelowProd [IsClosedBelow P κ] [IsClosedBelow Q κ] :
    IsClosedBelow (P × Q) κ where
  exists_lowerBound_ord _ hγ0 hγ f hf := by
    obtain ⟨p, hp⟩ :=
      IsClosedBelow.exists_lowerBound_ord hγ0 hγ (fun x ↦ (f x).1) fun _ _ h ↦ (hf h).1
    obtain ⟨q, hq⟩ :=
      IsClosedBelow.exists_lowerBound_ord hγ0 hγ (fun x ↦ (f x).2) fun _ _ h ↦ (hf h).2
    exact ⟨(p, q), fun x ↦ ⟨hp x, hq x⟩⟩

/-- Binary product of `κ`-directed closed forcing preorders is `κ`-directed closed. -/
instance instIsDirectedClosedBelowProd [IsDirectedClosedBelow P κ] [IsDirectedClosedBelow Q κ] :
    IsDirectedClosedBelow (P × Q) κ where
  exists_lowerBound_directed D hne hdir hcard := by
    have hdir₁ : DirectedOn (· ≥ ·) (Prod.fst '' D) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨z, hzD, hzx, hzy⟩ := hdir x hx y hy
      exact ⟨z.1, Set.mem_image_of_mem _ hzD, hzx.1, hzy.1⟩
    have hdir₂ : DirectedOn (· ≥ ·) (Prod.snd '' D) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨z, hzD, hzx, hzy⟩ := hdir x hx y hy
      exact ⟨z.2, Set.mem_image_of_mem _ hzD, hzx.2, hzy.2⟩
    obtain ⟨p, hp⟩ := IsDirectedClosedBelow.exists_lowerBound_directed
      (hne.image Prod.fst) hdir₁ (Cardinal.mk_image_le.trans_lt hcard)
    obtain ⟨q, hq⟩ := IsDirectedClosedBelow.exists_lowerBound_directed
      (hne.image Prod.snd) hdir₂ (Cardinal.mk_image_le.trans_lt hcard)
    exact ⟨(p, q), fun z hz ↦
      ⟨hp z.1 (Set.mem_image_of_mem _ hz), hq z.2 (Set.mem_image_of_mem _ hz)⟩⟩

end BinaryProdCard

end Forcing

namespace Order.PFilter

section Prod

variable {P : Type*} [Preorder P] {Q : Type*} [Preorder Q]

/-- First coordinate projection of an order filter `G : Order.PFilter (P × Q)`. -/
def fst (G : Order.PFilter (P × Q)) : Order.PFilter P :=
  (Order.IsPFilter.of_def (F := {p : P | ∃ q : Q, (p, q) ∈ G})
    (let ⟨⟨p, q⟩, hpq⟩ := G.nonempty; ⟨p, q, hpq⟩)
    (fun p₁ ⟨q₁, h₁⟩ p₂ ⟨q₂, h₂⟩ ↦
      let ⟨⟨r₁, r₂⟩, hrG, ⟨hr₁p₁, _⟩, ⟨hr₁p₂, _⟩⟩ := G.directed (p₁, q₁) h₁ (p₂, q₂) h₂
      ⟨r₁, ⟨r₂, hrG⟩, hr₁p₁, hr₁p₂⟩)
    (fun {p₁ p₂} hp ⟨q, hpq⟩ ↦
      ⟨q, G.mem_of_le (x := (p₁, q)) (y := (p₂, q)) ⟨hp, le_rfl⟩ hpq⟩)).toPFilter

@[simp, grind =]
theorem mem_fst_iff {G : Order.PFilter (P × Q)} {p : P} :
    p ∈ G.fst ↔ ∃ q : Q, (p, q) ∈ G :=
  Iff.rfl

/-- Carrier of `G.fst` as the image of `G` under `Prod.fst`. -/
theorem coe_fst (G : Order.PFilter (P × Q)) :
    (G.fst : Set P) = Prod.fst '' (G : Set (P × Q)) := by
  ext p; simp [Prod.exists]

/-- Second coordinate projection of an order filter `G : Order.PFilter (P × Q)`. -/
def snd (G : Order.PFilter (P × Q)) : Order.PFilter Q :=
  (Order.IsPFilter.of_def (F := {q : Q | ∃ p : P, (p, q) ∈ G})
    (let ⟨⟨p, q⟩, hpq⟩ := G.nonempty; ⟨q, p, hpq⟩)
    (fun q₁ ⟨p₁, h₁⟩ q₂ ⟨p₂, h₂⟩ ↦
      let ⟨⟨r₁, r₂⟩, hrG, ⟨_, hr₂q₁⟩, ⟨_, hr₂q₂⟩⟩ := G.directed (p₁, q₁) h₁ (p₂, q₂) h₂
      ⟨r₂, ⟨r₁, hrG⟩, hr₂q₁, hr₂q₂⟩)
    (fun {q₁ q₂} hq ⟨p, hpq⟩ ↦
      ⟨p, G.mem_of_le (x := (p, q₁)) (y := (p, q₂)) ⟨le_rfl, hq⟩ hpq⟩)).toPFilter

@[simp, grind =]
theorem mem_snd_iff {G : Order.PFilter (P × Q)} {q : Q} :
    q ∈ G.snd ↔ ∃ p : P, (p, q) ∈ G :=
  Iff.rfl

/-- Carrier of `G.snd` as the image of `G` under `Prod.snd`. -/
theorem coe_snd (G : Order.PFilter (P × Q)) :
    (G.snd : Set Q) = Prod.snd '' (G : Set (P × Q)) := by
  ext q; simp [Prod.exists]

/-- An element `z : P × Q` belongs to a product filter `G` if and only if its coordinates belong
to `G.fst` and `G.snd`. -/
theorem mem_prod_iff_mem_fst_and_mem_snd {G : Order.PFilter (P × Q)} {z : P × Q} :
    z ∈ G ↔ z.1 ∈ G.fst ∧ z.2 ∈ G.snd := by
  rw [mem_fst_iff, mem_snd_iff]
  refine ⟨fun hz ↦ ⟨⟨z.2, hz⟩, ⟨z.1, hz⟩⟩, ?_⟩
  rintro ⟨⟨q', h₁⟩, ⟨p', h₂⟩⟩
  obtain ⟨⟨r₁, r₂⟩, hrG, ⟨hr₁, _⟩, ⟨_, hr₂⟩⟩ := G.directed (z.1, q') h₁ (p', z.2) h₂
  exact G.mem_of_le (x := (r₁, r₂)) (y := z) ⟨hr₁, hr₂⟩ hrG

/-- Every filter `G : Order.PFilter (P × Q)` equals the Cartesian product `G.fst ×ˢ G.snd` of its
coordinate filter projections. -/
theorem coe_eq_fst_prod_snd (G : Order.PFilter (P × Q)) :
    (G : Set (P × Q)) = (G.fst : Set P) ×ˢ (G.snd : Set Q) :=
  Set.ext fun _ ↦ mem_prod_iff_mem_fst_and_mem_snd

/-- If `G : Order.PFilter (P × Q)` is `𝒟`-generic and `D ×ˢ Set.univ ∈ 𝒟` for every `D ∈ 𝒟₁`,
then `G.fst` is `𝒟₁`-generic. -/
theorem IsGeneric.fst {𝒟 : Set (Set (P × Q))} {𝒟₁ : Set (Set P)} {G : Order.PFilter (P × Q)}
    (h𝒟₁ : ∀ D ∈ 𝒟₁, D ×ˢ (Set.univ : Set Q) ∈ 𝒟) (hG : G.IsGeneric 𝒟) : G.fst.IsGeneric 𝒟₁ := by
  rw [isGeneric_iff] at hG ⊢
  intro D hD
  obtain ⟨⟨p, q⟩, ⟨hpD, _⟩, hpqG⟩ := hG (D ×ˢ Set.univ) (h𝒟₁ D hD)
  exact ⟨p, hpD, mem_fst_iff.mpr ⟨q, hpqG⟩⟩

/-- If `G : Order.PFilter (P × Q)` is `𝒟`-generic and `Set.univ ×ˢ E ∈ 𝒟` for every `E ∈ 𝒟₂`,
then `G.snd` is `𝒟₂`-generic. -/
theorem IsGeneric.snd {𝒟 : Set (Set (P × Q))} {𝒟₂ : Set (Set Q)} {G : Order.PFilter (P × Q)}
    (h𝒟₂ : ∀ E ∈ 𝒟₂, (Set.univ : Set P) ×ˢ E ∈ 𝒟) (hG : G.IsGeneric 𝒟) : G.snd.IsGeneric 𝒟₂ := by
  rw [isGeneric_iff] at hG ⊢
  intro E hE
  obtain ⟨⟨p, q⟩, ⟨_, hqE⟩, hpqG⟩ := hG (Set.univ ×ˢ E) (h𝒟₂ E hE)
  exact ⟨q, hqE, mem_snd_iff.mpr ⟨p, hpqG⟩⟩

/-- If `G : Order.PFilter (P × Q)` is generic for `{D ×ˢ Set.univ | D ∈ 𝒟₁} ∪
{Set.univ ×ˢ E | E ∈ 𝒟₂}`, then `G.fst` is `𝒟₁`-generic and `G.snd` is `𝒟₂`-generic. -/
theorem isGeneric_fst_and_snd_of_union {𝒟₁ : Set (Set P)} {𝒟₂ : Set (Set Q)}
    {G : Order.PFilter (P × Q)}
    (hG : G.IsGeneric (((fun D : Set P ↦ D ×ˢ (Set.univ : Set Q)) '' 𝒟₁) ∪
      ((fun E : Set Q ↦ (Set.univ : Set P) ×ˢ E) '' 𝒟₂))) :
    G.fst.IsGeneric 𝒟₁ ∧ G.snd.IsGeneric 𝒟₂ :=
  ⟨hG.fst fun _ hD ↦ Or.inl (Set.mem_image_of_mem _ hD),
    hG.snd fun _ hE ↦ Or.inr (Set.mem_image_of_mem _ hE)⟩

end Prod

end Order.PFilter

namespace Forcing

/-! ### Full products and `< κ`-support products -/

section FullProd

/-- Full dependent product of `ω`-closed forcing preorders is `ω`-closed. -/
instance instIsOmegaClosedPi {I : Type*} {P : I → Type*} [∀ i, Preorder (P i)]
    [∀ i, IsOmegaClosed (P i)] : IsOmegaClosed (∀ i : I, P i) where
  exists_lowerBound_nat f hf := by
    have hex : ∀ i : I, ∃ q : P i, ∀ n : ℕ, q ≤ f n i := fun i ↦
      IsOmegaClosed.exists_lowerBound_nat (fun n ↦ f n i) fun _ _ hmn ↦ hf hmn i
    exact ⟨fun i ↦ Classical.choose (hex i), fun n i ↦ Classical.choose_spec (hex i) n⟩

/-- Full dependent product of `κ`-closed forcing preorders is `κ`-closed. -/
instance instIsClosedBelowPi {I : Type u} {P : I → Type u} [∀ i, Preorder (P i)]
    {κ : Cardinal.{u}} [∀ i, IsClosedBelow (P i) κ] : IsClosedBelow (∀ i : I, P i) κ where
  exists_lowerBound_ord _ hγ0 hγ f hf := by
    have hex : ∀ i : I, ∃ q : P i, ∀ x, q ≤ f x i := fun i ↦
      IsClosedBelow.exists_lowerBound_ord hγ0 hγ (fun x ↦ f x i) fun _ _ hxy ↦ hf hxy i
    exact ⟨fun i ↦ Classical.choose (hex i), fun x i ↦ Classical.choose_spec (hex i) x⟩

/-- Full dependent product of `κ`-directed closed forcing preorders is `κ`-directed closed. -/
instance instIsDirectedClosedBelowPi {I : Type u} {P : I → Type u} [∀ i, Preorder (P i)]
    {κ : Cardinal.{u}} [∀ i, IsDirectedClosedBelow (P i) κ] :
    IsDirectedClosedBelow (∀ i : I, P i) κ where
  exists_lowerBound_directed D hne hdir hcard := by
    have hex : ∀ i : I, ∃ q : P i, ∀ p ∈ D, q ≤ p i := by
      intro i
      let Di : Set (P i) := (fun p : ∀ j, P j ↦ p i) '' D
      have hdiri : DirectedOn (· ≥ ·) Di := by
        rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
        obtain ⟨r, hrD, hr₁, hr₂⟩ := hdir p₁ hp₁ p₂ hp₂
        exact ⟨r i, Set.mem_image_of_mem _ hrD, hr₁ i, hr₂ i⟩
      obtain ⟨q, hq⟩ := IsDirectedClosedBelow.exists_lowerBound_directed
        (hne.image _) hdiri (Cardinal.mk_image_le.trans_lt hcard)
      exact ⟨q, fun p hp ↦ hq (p i) (Set.mem_image_of_mem _ hp)⟩
    exact ⟨fun i ↦ Classical.choose (hex i), fun p hp i ↦ Classical.choose_spec (hex i) p hp⟩

end FullProd

section Support

/-- The support `{i : I | p i ≠ ⊤}` of a tuple `p : ∀ i : I, P i` where each `P i` has a top
element `⊤`. -/
def support {I : Type u} {P : I → Type v} [∀ i, Top (P i)] (p : ∀ i, P i) : Set I :=
  {i : I | p i ≠ ⊤}

theorem support_def {I : Type u} {P : I → Type v} [∀ i, Top (P i)] (p : ∀ i, P i) :
    support p = {i : I | p i ≠ ⊤} :=
  rfl

@[simp, grind =]
theorem mem_support_iff {I : Type u} {P : I → Type v} [∀ i, Top (P i)] {p : ∀ i, P i} {i : I} :
    i ∈ support p ↔ p i ≠ ⊤ :=
  Iff.rfl

theorem notMem_support_iff {I : Type u} {P : I → Type v} [∀ i, Top (P i)] {p : ∀ i, P i} {i : I} :
    i ∉ support p ↔ p i = ⊤ :=
  not_ne_iff

@[simp]
theorem support_top {I : Type u} {P : I → Type v} [∀ i, Top (P i)] :
    support (⊤ : ∀ i : I, P i) = ∅ := by
  ext i; simp

end Support

section BoundedSupportProd

/-- The `< κ`-support product `∏^{< κ}_{i : I} P i` of forcing preorders with greatest elements
`⊤`, consisting of coordinate tuples `toFun : ∀ i, P i` with `#(support toFun) < κ`. -/
structure BoundedSupportProd (κ : Cardinal.{u}) {I : Type u} (P : I → Type v)
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)] where
  /-- Underlying coordinate tuple in `∀ i, P i`. -/
  toFun : ∀ i, P i
  /-- The coordinate support `{i : I | toFun i ≠ ⊤}` has cardinality `< κ`. -/
  card_support_lt : #(support toFun) < κ

/-- The finite-support product `∏^{< ℵ₀}_{i : I} P i` of forcing preorders with greatest
elements `⊤`. -/
abbrev FinSupportProd {I : Type u} (P : I → Type v)
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)] :=
  BoundedSupportProd ℵ₀ P

namespace BoundedSupportProd

section Preorder

variable {κ : Cardinal.{u}} {I : Type u} {P : I → Type v}
  [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)]

/-- `DFunLike` coercion evaluating a `< κ`-support product condition at each coordinate `i : I`. -/
instance instDFunLike : DFunLike (BoundedSupportProd κ P) I P where
  coe p := p.toFun
  coe_injective := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by subst h; rfl

@[simp]
theorem toFun_eq_coe (p : BoundedSupportProd κ P) : p.toFun = p :=
  rfl

@[simp, grind =]
theorem mk_apply (f : ∀ i, P i) (hf : #(support f) < κ) (i : I) :
    (⟨f, hf⟩ : BoundedSupportProd κ P) i = f i :=
  rfl

/-- Two conditions in `BoundedSupportProd κ P` are equal iff they agree at every coordinate. -/
@[ext, grind ext]
theorem ext {p q : BoundedSupportProd κ P} (h : ∀ i, p i = q i) : p = q :=
  DFunLike.ext p q h

/-- Cardinality of `support ⇑p` is strictly less than `κ`. -/
theorem card_support_coe_lt (p : BoundedSupportProd κ P) : #(support (p : ∀ i, P i)) < κ :=
  p.card_support_lt

/-- Coordinatewise forcing preorder on `BoundedSupportProd κ P`: `q ≤ p ↔ ∀ i, q i ≤ p i`. -/
instance instPreorder : Preorder (BoundedSupportProd κ P) where
  le q p := ∀ i, q i ≤ p i
  le_refl _ _ := le_rfl
  le_trans _ _ _ hrq hqp i := (hrq i).trans (hqp i)

@[grind =]
theorem le_iff {p q : BoundedSupportProd κ P} : q ≤ p ↔ ∀ i, q i ≤ p i :=
  Iff.rfl

theorem le_def {p q : BoundedSupportProd κ P} : (q ≤ p) = ∀ i, q i ≤ p i :=
  rfl

/-- Greatest element `⊤` on `BoundedSupportProd κ P` whenever `0 < κ`, given by the constant `⊤`
tuple of empty support. -/
@[instance_reducible]
def orderTopOfPos (hκ : 0 < κ) : OrderTop (BoundedSupportProd κ P) where
  top := ⟨⊤, by simpa using hκ⟩
  le_top _ _ := le_top

/-- `OrderTop` instance on `BoundedSupportProd κ P` from `[Fact (0 < κ)]`. -/
instance instOrderTopOfFactPos [hκ : Fact (0 < κ)] : OrderTop (BoundedSupportProd κ P) :=
  orderTopOfPos hκ.out

/-- `OrderTop` instance on `BoundedSupportProd κ P` from `[NeZero κ]`. -/
instance instOrderTopOfNeZero [NeZero κ] : OrderTop (BoundedSupportProd κ P) :=
  orderTopOfPos (pos_iff_ne_zero.mpr (NeZero.ne κ))

/-- `OrderTop` instance on `BoundedSupportProd κ P` from `[Fact κ.IsRegular]`. -/
instance instOrderTopOfFactIsRegular [hκ : Fact κ.IsRegular] :
    OrderTop (BoundedSupportProd κ P) :=
  orderTopOfPos hκ.out.pos

/-- Unconditional `OrderTop` instance on the finite-support product `FinSupportProd P`. -/
instance instOrderTopAleph0 : OrderTop (FinSupportProd P) :=
  orderTopOfPos Cardinal.aleph0_pos

/-- Unconditional `OrderTop` instance on `BoundedSupportProd (Cardinal.aleph o) P`. -/
noncomputable instance instOrderTopAleph (o : Ordinal.{u}) :
    OrderTop (BoundedSupportProd (Cardinal.aleph o) P) :=
  orderTopOfPos (Cardinal.aleph_pos o)

@[simp]
theorem coe_top [hκ : Fact (0 < κ)] : ((⊤ : BoundedSupportProd κ P) : ∀ i, P i) = ⊤ :=
  rfl

@[simp, grind =]
theorem top_apply [hκ : Fact (0 < κ)] (i : I) : (⊤ : BoundedSupportProd κ P) i = ⊤ :=
  rfl

end Preorder

section PartialOrder

variable {κ : Cardinal.{u}} {I : Type u} {P : I → Type v}
  [∀ i, PartialOrder (P i)] [∀ i, OrderTop (P i)]

/-- Coordinatewise partial order on `BoundedSupportProd κ P` when each `P i` is a partial order. -/
instance instPartialOrder : PartialOrder (BoundedSupportProd κ P) :=
  { instPreorder with
    le_antisymm := fun _ _ hqp hpq ↦ ext fun i ↦ (hqp i).antisymm (hpq i) }

end PartialOrder

end BoundedSupportProd

@[simp]
theorem coe_top_finSupportProd {I : Type u} {P : I → Type v}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)] :
    ((⊤ : FinSupportProd P) : ∀ i, P i) = ⊤ :=
  rfl

@[simp, grind =]
theorem top_apply_finSupportProd {I : Type u} {P : I → Type v}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)] (i : I) :
    (⊤ : FinSupportProd P) i = ⊤ :=
  rfl

/-- Compatibility of two conditions in `BoundedSupportProd κ P` implies compatibility at every
coordinate. -/
theorem compat_boundedSupportProd_imp {κ : Cardinal.{u}} {I : Type u} {P : I → Type v}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)]
    {p q : BoundedSupportProd κ P} (h : Compat p q) (i : I) : Compat (p i) (q i) := by
  obtain ⟨r, hrp, hrq⟩ := compat_iff.mp h
  exact compat_iff.mpr ⟨r i, hrp i, hrq i⟩

/-- For an infinite cardinal `κ ≥ ℵ₀`, two conditions `p, q : BoundedSupportProd κ P` are
compatible if and only if `p i` and `q i` are compatible for every `i ∈ support p ∪ support q`. -/
theorem compat_boundedSupportProd_iff_mem_union_support_of_aleph0_le {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) {I : Type u} {P : I → Type v}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)] {p q : BoundedSupportProd κ P} :
    Compat p q ↔ ∀ i ∈ support (p : ∀ i, P i) ∪ support (q : ∀ i, P i), Compat (p i) (q i) := by
  classical
  refine ⟨fun h i _ ↦ compat_boundedSupportProd_imp h i, fun h ↦ ?_⟩
  let U : Set I := support (p : ∀ i, P i) ∪ support (q : ∀ i, P i)
  let rFun : ∀ i : I, P i := fun i ↦
    if hi : i ∈ U then Classical.choose (compat_iff.mp (h i hi)) else ⊤
  have hsupp : support rFun ⊆ U := fun i hi ↦ by
    by_contra hnot; exact hi (by simp [rFun, hnot])
  have hcardU : #U < κ :=
    (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt hκ p.card_support_lt q.card_support_lt)
  let r : BoundedSupportProd κ P := ⟨rFun, (Cardinal.mk_le_mk_of_subset hsupp).trans_lt hcardU⟩
  refine compat_iff.mpr ⟨r, fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i ∈ U
    · simpa [r, rFun, hi] using (Classical.choose_spec (compat_iff.mp (h i hi))).1
    · have hp_top : p i = ⊤ := notMem_support_iff.mp fun hp ↦ hi (Or.inl hp)
      simp [r, rFun, hi, hp_top]
  · by_cases hi : i ∈ U
    · simpa [r, rFun, hi] using (Classical.choose_spec (compat_iff.mp (h i hi))).2
    · have hq_top : q i = ⊤ := notMem_support_iff.mp fun hq ↦ hi (Or.inr hq)
      simp [r, rFun, hi, hq_top]

/-- For an infinite cardinal `κ ≥ ℵ₀`, two conditions `p, q : BoundedSupportProd κ P` are
compatible if and only if they are compatible at every coordinate `i : I`. -/
theorem compat_boundedSupportProd_iff_of_aleph0_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {I : Type u} {P : I → Type v} [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)]
    {p q : BoundedSupportProd κ P} : Compat p q ↔ ∀ i : I, Compat (p i) (q i) :=
  (compat_boundedSupportProd_iff_mem_union_support_of_aleph0_le hκ).trans
    ⟨fun h i ↦ by
      by_cases hi : i ∈ support (p : ∀ i, P i) ∪ support (q : ∀ i, P i)
      · exact h i hi
      · have hp_top : p i = ⊤ := notMem_support_iff.mp fun hp ↦ hi (Or.inl hp)
        have hq_top : q i = ⊤ := notMem_support_iff.mp fun hq ↦ hi (Or.inr hq)
        exact (hp_top.trans hq_top.symm) ▸ Compat.refl (q i),
      fun h i _ ↦ h i⟩

/-- In the finite-support product `FinSupportProd P`, two conditions are compatible if and only if
they are compatible at every coordinate `i : I`. -/
@[simp, grind =]
theorem compat_finSupportProd_iff {I : Type u} {P : I → Type v}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)] {p q : FinSupportProd P} :
    Compat p q ↔ ∀ i : I, Compat (p i) (q i) :=
  compat_boundedSupportProd_iff_of_aleph0_le le_rfl

/-- In the finite-support product `FinSupportProd P`, two conditions `p` and `q` are compatible if
and only if `p i` and `q i` are compatible for every `i ∈ support p ∪ support q`. -/
theorem compat_finSupportProd_iff_mem_union_support {I : Type u} {P : I → Type v}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)] {p q : FinSupportProd P} :
    Compat p q ↔ ∀ i ∈ support (p : ∀ i, P i) ∪ support (q : ∀ i, P i), Compat (p i) (q i) :=
  compat_boundedSupportProd_iff_mem_union_support_of_aleph0_le le_rfl

/-- If `κ` is a regular cardinal and every coordinate preorder `P i` is `κ`-closed, then the
`< κ`-support product `BoundedSupportProd κ P` is `κ`-closed. -/
theorem isClosedBelow_boundedSupportProd {I : Type u} {P : I → Type u}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)] {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) [∀ i, IsClosedBelow (P i) κ] :
    IsClosedBelow (BoundedSupportProd κ P) κ where
  exists_lowerBound_ord γ hγ0 hγ f hf := by
    classical
    let S : Set I := ⋃ z : γ.ToType, support ((f (Ordinal.ToType.toOrd z) : ∀ i, P i))
    have hS : #S < κ :=
      (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hκ
        ((Cardinal.mk_toType γ).trans_lt hγ)).mpr fun z ↦
          (f (Ordinal.ToType.toOrd z)).card_support_lt
    have hex : ∀ i : I, ∃ q : P i, ∀ x : Set.Iio γ, q ≤ f x i := fun i ↦
      IsClosedBelow.exists_lowerBound_ord hγ0 hγ (fun x ↦ f x i) fun _ _ hxy ↦ hf hxy i
    let qFun : ∀ i : I, P i := fun i ↦ if i ∈ S then Classical.choose (hex i) else ⊤
    have hsupp : support qFun ⊆ S := fun i hi ↦ by
      by_contra hnot; exact hi (by simp [qFun, hnot])
    refine ⟨⟨qFun, (Cardinal.mk_le_mk_of_subset hsupp).trans_lt hS⟩, fun x i ↦ ?_⟩
    by_cases hi : i ∈ S
    · simpa [qFun, hi] using Classical.choose_spec (hex i) x
    · have hxS : support (f x : ∀ j, P j) ⊆ S := fun j hj ↦
        Set.mem_iUnion.mpr ⟨Ordinal.ToType.mk x, by simpa using hj⟩
      have htop : f x i = ⊤ := notMem_support_iff.mp fun hmem ↦ hi (hxS hmem)
      simp [qFun, hi, htop]

/-- If `κ` is a regular cardinal and every coordinate preorder `P i` is `κ`-directed closed, then
the `< κ`-support product `BoundedSupportProd κ P` is `κ`-directed closed. -/
theorem isDirectedClosedBelow_boundedSupportProd {I : Type u} {P : I → Type u}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)] {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) [∀ i, IsDirectedClosedBelow (P i) κ] :
    IsDirectedClosedBelow (BoundedSupportProd κ P) κ where
  exists_lowerBound_directed D hne hdir hcard := by
    classical
    let S : Set I := ⋃ p : D, support (p.val : ∀ i, P i)
    have hS : #S < κ :=
      (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hκ hcard).mpr fun p ↦ p.val.card_support_lt
    have hex : ∀ i : I, ∃ q : P i, ∀ p ∈ D, q ≤ p i := by
      intro i
      let Di : Set (P i) := (fun p : BoundedSupportProd κ P ↦ p i) '' D
      have hdiri : DirectedOn (· ≥ ·) Di := by
        rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
        obtain ⟨r, hrD, hr₁, hr₂⟩ := hdir p₁ hp₁ p₂ hp₂
        exact ⟨r i, Set.mem_image_of_mem _ hrD, hr₁ i, hr₂ i⟩
      obtain ⟨q, hq⟩ := IsDirectedClosedBelow.exists_lowerBound_directed
        (hne.image _) hdiri (Cardinal.mk_image_le.trans_lt hcard)
      exact ⟨q, fun p hp ↦ hq (p i) (Set.mem_image_of_mem _ hp)⟩
    let qFun : ∀ i : I, P i := fun i ↦ if i ∈ S then Classical.choose (hex i) else ⊤
    have hsupp : support qFun ⊆ S := fun i hi ↦ by
      by_contra hnot; exact hi (by simp [qFun, hnot])
    refine ⟨⟨qFun, (Cardinal.mk_le_mk_of_subset hsupp).trans_lt hS⟩, fun p hp i ↦ ?_⟩
    by_cases hi : i ∈ S
    · simpa [qFun, hi] using Classical.choose_spec (hex i) p hp
    · have hpS : support (p : ∀ j, P j) ⊆ S := fun j hj ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hj⟩
      have htop : p i = ⊤ := notMem_support_iff.mp fun hmem ↦ hi (hpS hmem)
      simp [qFun, hi, htop]

end BoundedSupportProd

/-! ### Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- Every forcing preorder with a least element `⊥` is `ω`-closed. -/
instance instIsOmegaClosedOfOrderBot {P : Type u} [Preorder P] [OrderBot P] : IsOmegaClosed P where
  exists_lowerBound_nat _ _ := ⟨⊥, fun _ ↦ bot_le⟩

/-- Every forcing preorder with a least element `⊥` is `κ`-directed closed for every cardinal
`κ`. -/
instance instIsDirectedClosedBelowOfOrderBot {P : Type u} [Preorder P] [OrderBot P]
    (κ : Cardinal.{u}) : IsDirectedClosedBelow P κ where
  exists_lowerBound_directed _ _ _ _ := ⟨⊥, fun _ _ ↦ bot_le⟩

/-- Positive `[Nontrivial]` witness: `(ℕ, ≤)` is `ω`-closed because `0` is a global lower bound. -/
theorem isOmegaClosed_nat : IsOmegaClosed ℕ := inferInstance

/-- Positive `[Nontrivial]` witness: `(ℕ, ≤)` is `κ`-directed closed for every cardinal `κ`. -/
theorem isDirectedClosedBelow_nat (κ : Cardinal.{0}) : IsDirectedClosedBelow ℕ κ := inferInstance

/-- Positive `[Nontrivial]` witness: `(ℕ, ≤)` is `κ`-closed for every cardinal `κ`. -/
theorem isClosedBelow_nat (κ : Cardinal.{0}) : IsClosedBelow ℕ κ := inferInstance

/-- Positive `[Nontrivial]` witness: `(ℕ, ≤)` is `ω`-distributive. -/
theorem isOmegaDistributive_nat : IsOmegaDistributive ℕ := inferInstance

/-- Positive `[Nontrivial]` witness: `(ℕ, ≤)` is `< κ`-distributive for every cardinal `κ`. -/
theorem isDistributiveBelow_nat (κ : Cardinal.{0}) : IsDistributiveBelow ℕ κ := inferInstance

/-- Nontriviality of `BoundedSupportProd κ P` whenever `1 < κ` and some coordinate `i₀ : I` is
nontrivial. -/
theorem nontrivial_boundedSupportProd_of_one_lt {κ : Cardinal.{u}} (hκ : 1 < κ)
    {I : Type u} {P : I → Type v} [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)]
    (i₀ : I) [Nontrivial (P i₀)] : Nontrivial (BoundedSupportProd κ P) := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (⊤ : P i₀)
  let f : ∀ i : I, P i := Function.update ⊤ i₀ a
  have hsupp : support f ⊆ {i₀} := fun i hi ↦ by
    by_contra hne
    exact hi (Function.update_of_ne (Set.mem_singleton_iff.not.mp hne) a ⊤)
  have hcard : #(support f) < κ :=
    ((Cardinal.mk_le_mk_of_subset hsupp).trans_eq (Cardinal.mk_singleton i₀)).trans_lt hκ
  have hpos : 0 < κ := zero_lt_one.trans hκ
  refine ⟨⟨f, hcard⟩, ⟨⊤, by simpa using hpos⟩, fun heq ↦ ha ?_⟩
  simpa [f] using congr_arg (fun p : BoundedSupportProd κ P ↦ p i₀) heq

/-- `FinSupportProd` over `ℕ` with `BinaryTreeCond` coordinates is `[Nontrivial]`. -/
instance instNontrivialFinSupportProdBinaryTreeCond :
    Nontrivial (FinSupportProd (fun _ : ℕ ↦ BinaryTreeCond)) :=
  nontrivial_boundedSupportProd_of_one_lt Cardinal.one_lt_aleph0 0

/-- Active `[Nontrivial]` witness for regular `< κ`-support closure: the `< ℵ₁`-support product of
`WithTop ℕ` over `ℕ` is both nontrivial and `ℵ₁`-directed closed (hence `ℵ₁`-closed and
`< ℵ₁`-distributive). -/
theorem nontrivial_and_isDirectedClosedBelow_boundedSupportProd_aleph_one :
    Nontrivial (BoundedSupportProd (Cardinal.aleph 1) (fun _ : ℕ ↦ WithTop ℕ)) ∧
      IsDirectedClosedBelow
        (BoundedSupportProd (Cardinal.aleph 1) (fun _ : ℕ ↦ WithTop ℕ)) (Cardinal.aleph 1) :=
  ⟨nontrivial_boundedSupportProd_of_one_lt
      (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one) 0,
    isDirectedClosedBelow_boundedSupportProd Cardinal.isRegular_aleph_one⟩

/-- Negative `[Nontrivial]` witness: `ℕᵒᵈ` (`(ℕ, ≥)`) is not `ω`-closed, witnessed by the strictly
descending sequence `n ↦ OrderDual.toDual n`. -/
theorem not_isOmegaClosed_orderDual_nat : ¬ IsOmegaClosed ℕᵒᵈ := by
  intro h
  obtain ⟨q, hq⟩ := h.exists_lowerBound_nat OrderDual.toDual
    fun _ _ hmn ↦ OrderDual.toDual_le_toDual.mpr hmn
  exact Nat.not_succ_le_self (OrderDual.ofDual q)
    (OrderDual.toDual_le_toDual.mp (hq (OrderDual.ofDual q + 1)))

/-- Negative `[Nontrivial]` witness: `ℕᵒᵈ` is not `ℵ₁`-closed. -/
theorem not_isClosedBelow_aleph_one_orderDual_nat : ¬ IsClosedBelow ℕᵒᵈ (Cardinal.aleph 1) :=
  mt isClosedBelow_aleph_one_iff_isOmegaClosed.mp not_isOmegaClosed_orderDual_nat

/-- Negative `[Nontrivial]` witness: `ℕᵒᵈ` is not `ℵ₁`-directed closed. -/
theorem not_isDirectedClosedBelow_aleph_one_orderDual_nat :
    ¬ IsDirectedClosedBelow ℕᵒᵈ (Cardinal.aleph 1) :=
  fun h ↦ not_isClosedBelow_aleph_one_orderDual_nat h.isClosedBelow

/-- Negative `[Nontrivial]` witness: `ℕᵒᵈ` (`(ℕ, ≥)`) is not `ω`-distributive because the dense
lower tails `{k : ℕᵒᵈ | n ≤ OrderDual.ofDual k}` have empty intersection. -/
theorem not_isOmegaDistributive_orderDual_nat : ¬ IsOmegaDistributive ℕᵒᵈ := by
  intro h
  let D : ℕ → Set ℕᵒᵈ := fun n ↦ {k : ℕᵒᵈ | n ≤ OrderDual.ofDual k}
  have hd : ∀ n, IsDense (D n) := fun n ↦ isDense_iff.mpr fun p ↦
    ⟨OrderDual.toDual (max (OrderDual.ofDual p) n),
      OrderDual.toDual_le_toDual.mpr (le_max_left _ _),
      show n ≤ max (OrderDual.ofDual p) n from le_max_right _ _⟩
  have hlow : ∀ n, IsLowerSet (D n) := fun _ _ _ hba ha ↦
    ha.trans (OrderDual.toDual_le_toDual.mp hba)
  obtain ⟨q, _, hqmem⟩ :=
    (isDense_iff.mp (h.isDense_iInter_nat D hd hlow)) (OrderDual.toDual 0)
  exact Nat.not_succ_le_self (OrderDual.ofDual q)
    (Set.mem_iInter.mp hqmem (OrderDual.ofDual q + 1))

/-- Negative `[Nontrivial]` witness: `ℕᵒᵈ` is not `< ℵ₁`-distributive. -/
theorem not_isDistributiveBelow_aleph_one_orderDual_nat :
    ¬ IsDistributiveBelow ℕᵒᵈ (Cardinal.aleph 1) :=
  mt isDistributiveBelow_aleph_one_iff_isOmegaDistributive.mp
    not_isOmegaDistributive_orderDual_nat

/-- Negative `[Nontrivial]` witness: the Cohen binary tree `BinaryTreeCond` (`{0, 1}^{< ω}`) is not
`ω`-closed, witnessed by `n ↦ ⟨List.replicate n false⟩`. -/
theorem not_isOmegaClosed_binaryTreeCond : ¬ IsOmegaClosed BinaryTreeCond := by
  intro h
  let f : ℕ → BinaryTreeCond := fun n ↦ ⟨List.replicate n false⟩
  have hanti : Antitone f := fun m n hmn ↦
    binaryTreeCond_le_iff.mpr ⟨List.replicate (n - m) false, by
      rw [← List.replicate_add, Nat.add_sub_of_le hmn]⟩
  obtain ⟨q, hq⟩ := h.exists_lowerBound_nat f hanti
  have hlen : q.val.length + 1 ≤ q.val.length := by
    simpa [f] using (binaryTreeCond_le_iff.mp (hq (q.val.length + 1))).length_le
  exact Nat.not_succ_le_self q.val.length hlen

/-- Negative `[Nontrivial]` witness: `BinaryTreeCond` is not `ℵ₁`-closed. -/
theorem not_isClosedBelow_aleph_one_binaryTreeCond :
    ¬ IsClosedBelow BinaryTreeCond (Cardinal.aleph 1) :=
  mt isClosedBelow_aleph_one_iff_isOmegaClosed.mp not_isOmegaClosed_binaryTreeCond

/-- Negative `[Nontrivial]` witness: `BinaryTreeCond` is not `ℵ₁`-directed closed. -/
theorem not_isDirectedClosedBelow_aleph_one_binaryTreeCond :
    ¬ IsDirectedClosedBelow BinaryTreeCond (Cardinal.aleph 1) :=
  fun h ↦ not_isClosedBelow_aleph_one_binaryTreeCond h.isClosedBelow

/-- Negative `[Nontrivial]` witness: `BinaryTreeCond` is not `ω`-distributive because the dense
lower sets `{u | n ≤ u.val.length}` have empty intersection. -/
theorem not_isOmegaDistributive_binaryTreeCond : ¬ IsOmegaDistributive BinaryTreeCond := by
  intro h
  let D : ℕ → Set BinaryTreeCond := fun n ↦ {u | n ≤ u.val.length}
  have hd : ∀ n, IsDense (D n) := fun n ↦ isDense_iff.mpr fun p ↦
    ⟨⟨p.val ++ List.replicate n false⟩,
      binaryTreeCond_le_iff.mpr (List.prefix_append _ _), by simp [D]⟩
  have hlow : ∀ n, IsLowerSet (D n) := fun _ _ _ hba ha ↦
    ha.trans (binaryTreeCond_le_iff.mp hba).length_le
  obtain ⟨q, _, hqmem⟩ := (isDense_iff.mp (h.isDense_iInter_nat D hd hlow)) ⊤
  exact Nat.not_succ_le_self q.val.length (Set.mem_iInter.mp hqmem (q.val.length + 1))

/-- Negative `[Nontrivial]` witness: `BinaryTreeCond` is not `< ℵ₁`-distributive. -/
theorem not_isDistributiveBelow_aleph_one_binaryTreeCond :
    ¬ IsDistributiveBelow BinaryTreeCond (Cardinal.aleph 1) :=
  mt isDistributiveBelow_aleph_one_iff_isOmegaDistributive.mp
    not_isOmegaDistributive_binaryTreeCond

end Witnesses

end Forcing
