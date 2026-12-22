module

public import PaperLib.SetTheory.CumulativeHierarchy.Hereditarily
public import PaperLib.SetTheory.CumulativeHierarchy.MostowskiCollapse

/-!
# Grothendieck Universes, Inaccessible Classification, and Universe Lifting

This module develops the theory of Grothendieck universes in ZFC set theory (`ZFSet.{u}`), proves
the Zermelo–Grothendieck–Verdier classification theorem identifying Grothendieck universes with
`∅`, `V_ ω`, and stages `V_ κ.ord` at strongly inaccessible cardinals `κ`, establishes the
canonical bijection between uncountable Grothendieck universes (those containing `ZFSet.omega`) and
strongly inaccessible cardinals, and constructs the canonical universe lift
`ZFSet.ulift : ZFSet.{u} → ZFSet.{u + 1}` via the Mostowski collapse to realize `V_ Ordinal.univ`
unconditionally as an uncountable Grothendieck universe in `ZFSet.{u + 1}`.

## Main declarations

* `ZFSet.mem_omega_iff`, `ZFSet.card_omega`, `ZFSet.transitiveClosure_omega`:
  membership, cardinality, and transitive-closure identities for `ZFSet.omega`.
* `ZFSet.IsGrothendieckUniverse`, `ZFSet.isGrothendieckUniverse_iff_axioms`: typeclass predicate
  for Grothendieck universes (transitive sets closed under unordered pairs, powersets, and
  set-indexed unions) and its defining characterization.
* `ZFSet.IsGrothendieckUniverse.mem_of_subset`, `ZFSet.IsGrothendieckUniverse.sep_mem`,
  `ZFSet.IsGrothendieckUniverse.empty_mem_of_nonempty`,
  `ZFSet.IsGrothendieckUniverse.singleton_mem`, `ZFSet.IsGrothendieckUniverse.sUnion_mem`,
  `ZFSet.IsGrothendieckUniverse.union_mem`, `ZFSet.IsGrothendieckUniverse.insert_mem`,
  `ZFSet.IsGrothendieckUniverse.inter_mem`, `ZFSet.IsGrothendieckUniverse.sdiff_mem`,
  `ZFSet.IsGrothendieckUniverse.kuratowskiPair_mem`, `ZFSet.IsGrothendieckUniverse.pairSep_mem`,
  `ZFSet.IsGrothendieckUniverse.prod_mem`, `ZFSet.IsGrothendieckUniverse.funs_mem`,
  `ZFSet.IsGrothendieckUniverse.iUnion_subtype_mem`, `ZFSet.IsGrothendieckUniverse.image_mem`,
  `ZFSet.IsGrothendieckUniverse.map_mem`: derived ZFC set-forming closure laws inside a
  Grothendieck universe.
* `ZFSet.IsGrothendieckUniverse.vonNeumann_mem_of_lt_rank`,
  `ZFSet.IsGrothendieckUniverse.isSuccPrelimit_rank`,
  `ZFSet.IsGrothendieckUniverse.eq_vonNeumann_rank`,
  `ZFSet.IsGrothendieckUniverse.toZFSet_rank_mem`,
  `ZFSet.IsGrothendieckUniverse.transitiveClosure_mem`,
  `ZFSet.IsGrothendieckUniverse.of_relIso_of_isTransitive`: cumulative-stage recovery
  `U = V_ U.rank`, closure under ordinal ranks and transitive closures, and transfer across
  `∈`-isomorphisms.
* `ZFSet.instIsGrothendieckUniverseEmpty`, `ZFSet.instIsGrothendieckUniverseVonNeumannOmega0`,
  `Cardinal.IsInaccessible.isGrothendieckUniverse_vonNeumann_ord`,
  `Cardinal.IsInaccessible.omega_mem_vonNeumann_ord`,
  `ZFSet.isGrothendieckUniverse_vonNeumann_iff`, `ZFSet.isGrothendieckUniverse_iff_trichotomy`,
  `ZFSet.isGrothendieckUniverse_iff_trichotomy_hereditarilyLt`,
  `ZFSet.IsGrothendieckUniverse.eq_hereditarilyLt_card_of_nonempty`,
  `ZFSet.isGrothendieckUniverse_and_omega_mem_iff`, `ZFSet.grothendieckUniverseInaccessibleEquiv`,
  `ZFSet.not_isGrothendieckUniverse_vonNeumann_one`,
  `ZFSet.exists_isGrothendieckUniverse_and_exists_not`: the Zermelo–Grothendieck–Verdier
  classification theorem, the bijection `{U // IsGrothendieckUniverse U ∧ omega ∈ U} ≃
  {κ // Cardinal.IsInaccessible κ}`, and non-vacuity / non-tautology witnesses.
* `ZFSet.ulift`, `ZFSet.ulift_injective`, `ZFSet.ulift_mem_ulift_iff`, `ZFSet.mem_ulift_iff`,
  `ZFSet.rank_ulift`, `ZFSet.mostowskiCollapseSet_zfset_mem_eq_vonNeumann_univ`,
  `ZFSet.mostowskiCollapseSet_zfset_mem_eq_hereditarilyLt_univ`,
  `ZFSet.range_ulift`, `ZFSet.instIsGrothendieckUniverseVonNeumannUniv`,
  `ZFSet.omega_mem_vonNeumann_univ`, `ZFSet.exists_uncountable_grothendieckUniverse`,
  `ZFSet.uliftRelIso`: canonical universe lifting `ZFSet.{u} → ZFSet.{u + 1}`, rank preservation,
  identification of the collapsed image with `V_ Ordinal.univ`, unconditional realization of an
  uncountable Grothendieck universe in `ZFSet.{u + 1}`, and the canonical `∈`-isomorphism
  `ZFSet.uliftRelIso`.

## Source correspondence

* `def:grothendieck_universe` (`ZFSet.mem_omega_iff`, `ZFSet.card_omega`,
  `ZFSet.transitiveClosure_omega`, `ZFSet.IsGrothendieckUniverse`,
  `ZFSet.isGrothendieckUniverse_iff_axioms`)
* `thm:grothendieck_universe_classification` (`ZFSet.IsGrothendieckUniverse.mem_of_subset`,
  `ZFSet.IsGrothendieckUniverse.sep_mem`, `ZFSet.IsGrothendieckUniverse.empty_mem_of_nonempty`,
  `ZFSet.IsGrothendieckUniverse.singleton_mem`, `ZFSet.IsGrothendieckUniverse.sUnion_mem`,
  `ZFSet.IsGrothendieckUniverse.union_mem`, `ZFSet.IsGrothendieckUniverse.insert_mem`,
  `ZFSet.IsGrothendieckUniverse.inter_mem`, `ZFSet.IsGrothendieckUniverse.sdiff_mem`,
  `ZFSet.IsGrothendieckUniverse.kuratowskiPair_mem`, `ZFSet.IsGrothendieckUniverse.pairSep_mem`,
  `ZFSet.IsGrothendieckUniverse.prod_mem`, `ZFSet.IsGrothendieckUniverse.funs_mem`,
  `ZFSet.IsGrothendieckUniverse.iUnion_subtype_mem`, `ZFSet.IsGrothendieckUniverse.image_mem`,
  `ZFSet.IsGrothendieckUniverse.map_mem`,
  `ZFSet.IsGrothendieckUniverse.vonNeumann_mem_of_lt_rank`,
  `ZFSet.IsGrothendieckUniverse.isSuccPrelimit_rank`,
  `ZFSet.IsGrothendieckUniverse.eq_vonNeumann_rank`,
  `ZFSet.IsGrothendieckUniverse.toZFSet_rank_mem`,
  `ZFSet.IsGrothendieckUniverse.transitiveClosure_mem`,
  `ZFSet.IsGrothendieckUniverse.of_relIso_of_isTransitive`,
  `ZFSet.instIsGrothendieckUniverseEmpty`,
  `ZFSet.instIsGrothendieckUniverseVonNeumannOmega0`,
  `Cardinal.IsInaccessible.isGrothendieckUniverse_vonNeumann_ord`,
  `Cardinal.IsInaccessible.omega_mem_vonNeumann_ord`,
  `ZFSet.isGrothendieckUniverse_vonNeumann_iff`, `ZFSet.isGrothendieckUniverse_iff_trichotomy`,
  `ZFSet.isGrothendieckUniverse_iff_trichotomy_hereditarilyLt`,
  `ZFSet.IsGrothendieckUniverse.eq_hereditarilyLt_card_of_nonempty`,
  `ZFSet.isGrothendieckUniverse_and_omega_mem_iff`,
  `ZFSet.IsGrothendieckUniverse.isInaccessible_card_of_omega_mem`,
  `ZFSet.IsGrothendieckUniverse.eq_vonNeumann_ord_card_of_omega_mem`,
  `ZFSet.IsGrothendieckUniverse.existsUnique_isInaccessible_of_omega_mem`,
  `ZFSet.vonNeumann_omega0_ne_empty`, `Cardinal.IsInaccessible.vonNeumann_ord_ne_empty`,
  `Cardinal.IsInaccessible.vonNeumann_ord_ne_vonNeumann_omega0`,
  `ZFSet.grothendieckUniverseInaccessibleEquiv`,
  `ZFSet.grothendieckUniverseInaccessibleEquiv_def`,
  `ZFSet.grothendieckUniverseInaccessibleEquiv_apply`,
  `ZFSet.grothendieckUniverseInaccessibleEquiv_symm_apply`,
  `ZFSet.grothendieckUniverseInaccessibleEquiv_apply_coe`,
  `ZFSet.grothendieckUniverseInaccessibleEquiv_symm_apply_coe`,
  `ZFSet.nonempty_vonNeumann_omega0`, `ZFSet.not_isGrothendieckUniverse_vonNeumann_one`,
  `ZFSet.exists_isGrothendieckUniverse_and_exists_not`)
* `thm:universe_lift_grothendieck` (`ZFSet.ulift`, `ZFSet.ulift_def`, `ZFSet.ulift_injective`,
  `ZFSet.ulift_inj`, `ZFSet.ulift_mem_ulift_iff`, `ZFSet.mem_ulift_iff`,
  `ZFSet.ulift_subset_ulift_iff`, `ZFSet.ulift_empty`, `ZFSet.ulift_singleton`,
  `ZFSet.ulift_insert`, `ZFSet.ulift_toZFSet`, `ZFSet.ulift_omega`, `ZFSet.rank_ulift`,
  `ZFSet.mostowskiCollapseSet_zfset_mem_eq_vonNeumann_univ`, `ZFSet.range_ulift`,
  `ZFSet.mem_vonNeumann_univ_iff_exists_ulift`, `ZFSet.ulift_mem_vonNeumann_univ`,
  `ZFSet.ulift_vonNeumann`,
  `ZFSet.card_vonNeumann_univ`, `ZFSet.instIsGrothendieckUniverseVonNeumannUniv`,
  `ZFSet.omega_mem_vonNeumann_univ`, `ZFSet.exists_uncountable_grothendieckUniverse`,
  `ZFSet.uliftRelIso`, `ZFSet.uliftRelIso_def`, `ZFSet.uliftRelIso_apply`,
  `ZFSet.uliftRelIso_apply_coe`, `ZFSet.ulift_uliftRelIso_symm`,
  `ZFSet.uliftRelIso_symm_apply`,
  `ZFSet.mostowskiCollapseSet_zfset_mem_eq_hereditarilyLt_univ`)
-/

public section

universe u

namespace ZFSet

/-! ### Bridge for `ZFSet.omega` and definition of Grothendieck universes -/

section OmegaAndDef

/-- Membership in `ZFSet.omega` holds iff the set equals `(n : Ordinal).toZFSet` for some `n`. -/
theorem mem_omega_iff {x : ZFSet.{u}} :
    x ∈ ZFSet.omega.{u} ↔ ∃ n : ℕ, (n : Ordinal.{u}).toZFSet = x := by
  rw [omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff]
  refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, fun ⟨n, hnx⟩ ↦ ⟨n, Ordinal.lt_omega0.2 ⟨n, rfl⟩, hnx⟩⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
  exact ⟨n, hax⟩

/-- The cardinality of `ZFSet.omega` is `Cardinal.aleph0`. -/
@[simp]
theorem card_omega : ZFSet.omega.{u}.card = Cardinal.aleph0 := by
  rw [omega_eq_toZFSet_omega0, Ordinal.card_toZFSet, Ordinal.card_omega0]

/-- The transitive closure of `ZFSet.omega` is `ZFSet.omega` itself. -/
@[simp]
theorem transitiveClosure_omega : ZFSet.omega.{u}.transitiveClosure = ZFSet.omega.{u} :=
  isTransitive_omega.transitiveClosure_eq

/-- A ZFC set `U` is a *Grothendieck universe* if it is transitive and closed under unordered
pairs, powersets, and `U`-indexed unions. -/
class IsGrothendieckUniverse (U : ZFSet.{u}) : Prop where
  /-- A Grothendieck universe is a transitive set (`x ∈ U → y ∈ x → y ∈ U`). -/
  isTransitive : U.IsTransitive
  /-- A Grothendieck universe is closed under unordered pairs `{x, y}`. -/
  pair_mem : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ U → y ∈ U → ({x, y} : ZFSet.{u}) ∈ U
  /-- A Grothendieck universe is closed under powersets `powerset x`. -/
  powerset_mem : ∀ ⦃x : ZFSet.{u}⦄, x ∈ U → powerset x ∈ U
  /-- A Grothendieck universe is closed under `U`-indexed unions `⋃ i : I, f i.1`. -/
  iUnion_mem : ∀ ⦃I : ZFSet.{u}⦄, I ∈ U → ∀ f : ZFSet.{u} → ZFSet.{u},
    (∀ i ∈ I, f i ∈ U) → (⋃ i : I, f i.val) ∈ U

/-- Axiomatic characterization of `ZFSet.IsGrothendieckUniverse` by transitivity and closure under
unordered pairs, powersets, and set-indexed unions. -/
@[simp, grind =]
theorem isGrothendieckUniverse_iff_axioms {U : ZFSet.{u}} :
    IsGrothendieckUniverse U ↔
      U.IsTransitive ∧
        (∀ ⦃x y : ZFSet.{u}⦄, x ∈ U → y ∈ U → ({x, y} : ZFSet.{u}) ∈ U) ∧
        (∀ ⦃x : ZFSet.{u}⦄, x ∈ U → powerset x ∈ U) ∧
        (∀ ⦃I : ZFSet.{u}⦄, I ∈ U → ∀ f : ZFSet.{u} → ZFSet.{u},
          (∀ i ∈ I, f i ∈ U) → (⋃ i : I, f i.val) ∈ U) :=
  ⟨fun h ↦ ⟨h.isTransitive, h.pair_mem, h.powerset_mem, h.iUnion_mem⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

end OmegaAndDef

/-! ### Derived closure laws and cumulative-stage equality -/

namespace IsGrothendieckUniverse

section ClosureAndStage

variable {U : ZFSet.{u}} [IsGrothendieckUniverse U]

/-- A Grothendieck universe is downward closed under subsets: `y ⊆ x → x ∈ U → y ∈ U`. -/
theorem mem_of_subset {x y : ZFSet.{u}} (hyx : y ⊆ x) (hx : x ∈ U) : y ∈ U :=
  isTransitive.mem_trans (mem_powerset.2 hyx) (powerset_mem hx)

/-- A Grothendieck universe is closed under ZFC separation `ZFSet.sep p x`. -/
theorem sep_mem (p : ZFSet.{u} → Prop) {x : ZFSet.{u}} (hx : x ∈ U) : x.sep p ∈ U :=
  mem_of_subset sep_subset hx

/-- Every nonempty Grothendieck universe contains the empty set `∅`. -/
theorem empty_mem_of_nonempty (hU : U.Nonempty) : (∅ : ZFSet.{u}) ∈ U := by
  obtain ⟨x, hx⟩ := hU
  exact mem_of_subset (empty_subset x) hx

/-- A Grothendieck universe is closed under singletons `{x}`. -/
theorem singleton_mem {x : ZFSet.{u}} (hx : x ∈ U) : ({x} : ZFSet.{u}) ∈ U :=
  pair_eq_singleton x ▸ pair_mem hx hx

/-- A Grothendieck universe is closed under arbitrary set unions `⋃₀ x`. -/
theorem sUnion_mem {x : ZFSet.{u}} (hx : x ∈ U) : ⋃₀ x ∈ U := by
  have h_eq : ⋃₀ x = ⋃ i : x, i.val := by
    ext z
    simp [Subtype.exists]
  rw [h_eq]
  exact iUnion_mem hx id fun i hi ↦ isTransitive.mem_trans hi hx

/-- A Grothendieck universe is closed under binary unions `x ∪ y`. -/
theorem union_mem {x y : ZFSet.{u}} (hx : x ∈ U) (hy : y ∈ U) : x ∪ y ∈ U :=
  sUnion_pair x y ▸ sUnion_mem (pair_mem hx hy)

/-- A Grothendieck universe is closed under element insertion `insert x y`. -/
theorem insert_mem {x y : ZFSet.{u}} (hx : x ∈ U) (hy : y ∈ U) : insert x y ∈ U :=
  (insert_eq x y).symm ▸ union_mem (singleton_mem hx) hy

/-- A Grothendieck universe is closed under binary intersections `x ∩ y` whenever `x ∈ U`. -/
theorem inter_mem {x y : ZFSet.{u}} (hx : x ∈ U) : x ∩ y ∈ U :=
  sep_mem (· ∈ y) hx

/-- A Grothendieck universe is closed under set differences `x \ y` whenever `x ∈ U`. -/
theorem sdiff_mem {x y : ZFSet.{u}} (hx : x ∈ U) : x \ y ∈ U :=
  sep_mem (· ∉ y) hx

/-- A Grothendieck universe is closed under Kuratowski ordered pairs `ZFSet.pair x y`. -/
theorem kuratowskiPair_mem {x y : ZFSet.{u}} (hx : x ∈ U) (hy : y ∈ U) : pair x y ∈ U :=
  pair_mem (singleton_mem hx) (pair_mem hx hy)

/-- A Grothendieck universe is closed under separated Cartesian products `ZFSet.pairSep p x y`. -/
theorem pairSep_mem (p : ZFSet.{u} → ZFSet.{u} → Prop) {x y : ZFSet.{u}}
    (hx : x ∈ U) (hy : y ∈ U) : pairSep p x y ∈ U :=
  sep_mem _ (powerset_mem (powerset_mem (union_mem hx hy)))

/-- A Grothendieck universe is closed under Cartesian products `ZFSet.prod x y`. -/
theorem prod_mem {x y : ZFSet.{u}} (hx : x ∈ U) (hy : y ∈ U) : prod x y ∈ U :=
  pairSep_mem _ hx hy

/-- A Grothendieck universe is closed under ZFC function spaces `ZFSet.funs x y`. -/
theorem funs_mem {x y : ZFSet.{u}} (hx : x ∈ U) (hy : y ∈ U) : funs x y ∈ U :=
  sep_mem _ (powerset_mem (prod_mem hx hy))

/-- Subtype-indexed union closure: for `I ∈ U` and `f : I → ZFSet`, if every `f i ∈ U`, then
`⋃ i : I, f i ∈ U`. -/
theorem iUnion_subtype_mem {I : ZFSet.{u}} (hI : I ∈ U) (f : I → ZFSet.{u})
    (hf : ∀ i : I, f i ∈ U) : (⋃ i : I, f i) ∈ U := by
  classical
  let g : ZFSet.{u} → ZFSet.{u} := fun z ↦ if hz : z ∈ I then f ⟨z, hz⟩ else ∅
  have h_eq : (⋃ i : I, f i) = ⋃ i : I, g i.val := by
    ext z
    simp [g]
  rw [h_eq]
  exact iUnion_mem hI g fun i hi ↦ by
    simp only [g, hi, ↓reduceDIte]
    exact hf ⟨i, hi⟩

/-- Replacement closure inside a Grothendieck universe: if `x ∈ U` and a definable function `f`
maps every element of `x` into `U`, then `ZFSet.image f x ∈ U`. -/
theorem image_mem {f : ZFSet.{u} → ZFSet.{u}} [Definable₁ f] {x : ZFSet.{u}}
    (hx : x ∈ U) (hf : ∀ y ∈ x, f y ∈ U) : image f x ∈ U := by
  have h_eq : image f x = ⋃ y : x, ({f y.val} : ZFSet.{u}) := by
    ext z
    simp [Subtype.exists, eq_comm]
  rw [h_eq]
  exact iUnion_subtype_mem hx (fun y ↦ {f y.val}) fun y ↦ singleton_mem (hf y.val y.property)

/-- Function-graph closure inside a Grothendieck universe: if `x ∈ U` and a definable function `f`
maps every element of `x` into `U`, then `ZFSet.map f x ∈ U`. -/
theorem map_mem {f : ZFSet.{u} → ZFSet.{u}} [Definable₁ f] {x : ZFSet.{u}}
    (hx : x ∈ U) (hf : ∀ y ∈ x, f y ∈ U) : map f x ∈ U :=
  image_mem hx fun y hy ↦ kuratowskiPair_mem (isTransitive.mem_trans hy hx) (hf y hy)

/-- Every cumulative stage `V_ α` strictly below `U.rank` belongs to `U`. -/
theorem vonNeumann_mem_of_lt_rank {α : Ordinal.{u}} (hα : α < U.rank) : V_ α ∈ U := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [vonNeumann_zero]
    rcases eq_empty_or_nonempty U with rfl | hne
    · simp at hα
    · exact empty_mem_of_nonempty hne
  | add_one β ih =>
    rw [vonNeumann_add_one]
    exact powerset_mem (ih ((Order.lt_add_one_iff.2 le_rfl).trans hα))
  | limit α hα_lim ih =>
    obtain ⟨s, hsU, hs_rank⟩ := isTransitive.exists_mem_rank_eq hα
    have h_eq : V_ α = ⋃ y : s, V_ (y.val.rank + 1) := by
      ext z
      rw [mem_vonNeumann, mem_iUnion]
      constructor
      · intro hz
        rw [← hs_rank] at hz
        obtain ⟨y, hys, hzy⟩ := lt_rank_iff.1 hz
        exact ⟨⟨y, hys⟩, mem_vonNeumann.2 (Order.lt_add_one_iff.2 hzy)⟩
      · rintro ⟨y, hz⟩
        exact (mem_vonNeumann.1 hz).trans
          (hα_lim.add_one_lt (hs_rank ▸ rank_lt_of_mem y.property))
    rw [h_eq]
    refine iUnion_mem hsU (fun y ↦ V_ (y.rank + 1)) fun y hys ↦ ?_
    have hyα : y.rank + 1 < α := hα_lim.add_one_lt (hs_rank ▸ rank_lt_of_mem hys)
    exact ih (y.rank + 1) hyα (hyα.trans hα)

/-- The ordinal rank of any Grothendieck universe `U` is `0` or a limit ordinal. -/
theorem isSuccPrelimit_rank : Order.IsSuccPrelimit U.rank := by
  by_contra hnot
  rw [Order.not_isSuccPrelimit_iff_mem_range_succ] at hnot
  obtain ⟨α, hα_eq⟩ := hnot
  rw [Order.succ_eq_add_one] at hα_eq
  have hα_lt : α < U.rank := by
    rw [← hα_eq]
    exact Order.lt_add_one_iff.2 le_rfl
  have hvU : V_ U.rank ∈ U := by
    rw [← hα_eq, vonNeumann_add_one]
    exact powerset_mem (vonNeumann_mem_of_lt_rank hα_lt)
  have hlt := rank_lt_of_mem hvU
  rw [rank_vonNeumann] at hlt
  exact lt_irrefl _ hlt

/-- Every Grothendieck universe `U` equals the cumulative stage `V_ U.rank`. -/
theorem eq_vonNeumann_rank : U = V_ U.rank := by
  refine subset_antisymm (subset_vonNeumann_self U) fun x hx ↦ ?_
  have hx1 : x.rank + 1 < U.rank :=
    (isSuccPrelimit_rank (U := U)).add_one_lt (mem_vonNeumann.1 hx)
  exact isTransitive.mem_trans
    (mem_vonNeumann.2 (Order.lt_add_one_iff.2 le_rfl))
    (vonNeumann_mem_of_lt_rank hx1)

/-- A Grothendieck universe is closed under ordinal ranks: `x ∈ U → x.rank.toZFSet ∈ U`. -/
theorem toZFSet_rank_mem {x : ZFSet.{u}} (hx : x ∈ U) : x.rank.toZFSet ∈ U := by
  rw [eq_vonNeumann_rank (U := U), mem_vonNeumann, Ordinal.rank_toZFSet]
  exact rank_lt_of_mem hx

/-- Every Grothendieck universe is closed under `ZFSet.transitiveClosure`. -/
theorem transitiveClosure_mem {x : ZFSet.{u}} (hx : x ∈ U) : x.transitiveClosure ∈ U := by
  rw [eq_vonNeumann_rank (U := U), mem_vonNeumann, rank_transitiveClosure]
  exact rank_lt_of_mem hx

/-- Any transitive ZFC set `∈`-isomorphic to a Grothendieck universe `U` equals `U` and is
therefore a Grothendieck universe. -/
theorem of_relIso_of_isTransitive {T : ZFSet.{u}} (hT : T.IsTransitive)
    (e : Subrel (· ∈ ·) (· ∈ U) ≃r Subrel (· ∈ ·) (· ∈ T)) :
    IsGrothendieckUniverse T :=
  (isTransitive.eq_and_relIso_apply_eq hT e).1 ▸ inferInstance

end ClosureAndStage

end IsGrothendieckUniverse

/-! ### Zermelo–Grothendieck–Verdier classification and inaccessible bijection -/

section Classification

/-- The empty ZFC set `∅` is a Grothendieck universe. -/
instance instIsGrothendieckUniverseEmpty : IsGrothendieckUniverse (∅ : ZFSet.{u}) where
  isTransitive := isTransitive_empty
  pair_mem _ _ hx _ := (notMem_empty _ hx).elim
  powerset_mem _ hx := (notMem_empty _ hx).elim
  iUnion_mem _ hI _ _ := (notMem_empty _ hI).elim

/-- Exact ordinal-stage criterion: for any ordinal `o`, `V_ o` is a Grothendieck universe if and
only if either `o = 0` or `o` is a limit ordinal satisfying `Cardinal.preBeth o ≤ o.cof`. -/
theorem isGrothendieckUniverse_vonNeumann_iff {o : Ordinal.{u}} :
    IsGrothendieckUniverse (V_ o) ↔
      o = 0 ∨ Order.IsSuccLimit o ∧ Cardinal.preBeth o ≤ o.cof := by
  constructor
  · intro hU
    rcases eq_or_ne o 0 with rfl | ho0
    · exact Or.inl rfl
    · refine Or.inr ?_
      have hpre : Order.IsSuccPrelimit o := by
        simpa [rank_vonNeumann] using IsGrothendieckUniverse.isSuccPrelimit_rank (U := V_ o)
      have hlim : Order.IsSuccLimit o := Ordinal.isSuccLimit_iff.2 ⟨ho0, hpre⟩
      refine ⟨hlim, ?_⟩
      have hall : ∀ α < o, Cardinal.preBeth α < o.cof := by
        intro α hα
        by_contra! hle
        have hI_mem : V_ α ∈ V_ o := vonNeumann_mem_of_lt hα
        obtain ⟨s, hs_cof, hs_mk⟩ := Order.exists_cof_eq o.ToType
        rw [Ordinal.cof_toType] at hs_mk
        have hcard : Cardinal.mk s ≤ Cardinal.mk (Shrink.{u} (V_ α)) := by
          rw [hs_mk]
          exact hle.trans_eq (card_vonNeumann α).symm
        obtain ⟨e⟩ := (Cardinal.le_def _ _).1 hcard
        let idx : s → ZFSet.{u} := fun y ↦ ((equivShrink.{u} (V_ α)).symm (e y)).val
        have hidx_inj : Function.Injective idx := fun y₁ y₂ h ↦
          e.injective ((equivShrink.{u} (V_ α)).symm.injective (Subtype.ext h))
        classical
        let f : ZFSet.{u} → ZFSet.{u} := fun z ↦
          if hz : ∃ y : s, idx y = z then
            V_ ((Ordinal.ToType.mk.symm hz.choose.val).val + 1)
          else ∅
        have hf_mem : ∀ z : ZFSet.{u}, f z ∈ V_ o := by
          intro z
          dsimp only [f]
          split_ifs with hz
          · exact vonNeumann_mem_of_lt
              (hlim.add_one_lt (Ordinal.ToType.mk.symm hz.choose.val).property)
          · rw [← vonNeumann_zero]
            exact vonNeumann_mem_of_lt (pos_iff_ne_zero.2 ho0)
        have hW_mem : (⋃ i : V_ α, f i.val) ∈ V_ o :=
          IsGrothendieckUniverse.iUnion_mem hI_mem f fun z _ ↦ hf_mem z
        have hW_lt : (⋃ i : V_ α, f i.val).rank < o := mem_vonNeumann.1 hW_mem
        have ho_le : o ≤ (⋃ i : V_ α, f i.val).rank := by
          refine le_of_forall_lt fun γ hγ ↦ ?_
          obtain ⟨y, hys, hy_ge⟩ := hs_cof (Ordinal.ToType.mk ⟨γ, hγ⟩)
          let i : V_ α := (equivShrink.{u} (V_ α)).symm (e ⟨y, hys⟩)
          have hi_eq : idx ⟨y, hys⟩ = i.val := rfl
          have hfi : f i.val = V_ ((Ordinal.ToType.mk.symm y).val + 1) := by
            dsimp only [f]
            have hex : ∃ w : s, idx w = i.val := ⟨⟨y, hys⟩, hi_eq⟩
            rw [dite_eq_left_of_eq_true (eq_true hex)]
            have hw : hex.choose = ⟨y, hys⟩ := hidx_inj hex.choose_spec
            rw [hw]
          have hγ_le : γ ≤ (Ordinal.ToType.mk.symm y).val := by
            have hmono := Ordinal.ToType.mk.symm.monotone hy_ge
            rwa [OrderIso.symm_apply_apply] at hmono
          have hsub : V_ ((Ordinal.ToType.mk.symm y).val + 1) ⊆ ⋃ j : V_ α, f j.val := by
            rw [← hfi]
            exact subset_iUnion (fun j : V_ α ↦ f j.val) i
          have hrank_le : (Ordinal.ToType.mk.symm y).val + 1 ≤ (⋃ j : V_ α, f j.val).rank := by
            simpa [rank_vonNeumann] using rank_mono hsub
          exact (Order.lt_add_one_iff.2 hγ_le).trans_le hrank_le
        exact hW_lt.not_ge ho_le
      rw [Cardinal.preBeth_limit hlim.isSuccPrelimit,
        ciSup_le_iff' Cardinal.bddAbove_of_small]
      intro a
      exact (hall a.val a.property).le
  · rintro (rfl | ⟨hlim, hbeth⟩)
    · rw [vonNeumann_zero]
      infer_instance
    · refine ⟨isTransitive_vonNeumann o, ?_, ?_, ?_⟩
      · intro x y hx hy
        rw [mem_vonNeumann, rank_pair]
        exact max_lt (hlim.succ_lt (mem_vonNeumann.1 hx))
          (hlim.succ_lt (mem_vonNeumann.1 hy))
      · intro x hx
        rw [mem_vonNeumann, rank_powerset]
        exact hlim.succ_lt (mem_vonNeumann.1 hx)
      · intro I hI f hf
        rw [mem_vonNeumann, rank_iUnion,
          ← (equivShrink.{u} I).symm.iSup_comp (g := fun i : I ↦ (f i.val).rank)]
        refine Ordinal.iSup_lt_of_lt_cof ?_ fun s ↦
          mem_vonNeumann.1 (hf _ ((equivShrink.{u} I).symm s).property)
        have hI_card : I.card ≤ Cardinal.preBeth I.rank :=
          (card_mono (subset_vonNeumann_self I)).trans_eq (card_vonNeumann I.rank)
        have hlt_beth : Cardinal.preBeth I.rank < Cardinal.preBeth o :=
          Cardinal.preBeth_strictMono (mem_vonNeumann.1 hI)
        exact (hI_card.trans_lt hlt_beth).trans_le hbeth

/-- Stage `V_ ω` (hereditarily finite sets) is a Grothendieck universe. -/
instance instIsGrothendieckUniverseVonNeumannOmega0 :
    IsGrothendieckUniverse (V_ (Ordinal.omega0 : Ordinal.{u})) :=
  isGrothendieckUniverse_vonNeumann_iff.2 <|
    Or.inr ⟨Ordinal.isSuccLimit_omega0, by simp⟩

/-- For any strongly inaccessible cardinal `κ`, `V_ κ.ord` is a Grothendieck universe. -/
theorem _root_.Cardinal.IsInaccessible.isGrothendieckUniverse_vonNeumann_ord {κ : Cardinal.{u}}
    (hκ : Cardinal.IsInaccessible κ) : IsGrothendieckUniverse (V_ κ.ord) :=
  isGrothendieckUniverse_vonNeumann_iff.2 <|
    Or.inr ⟨Cardinal.isSuccLimit_ord hκ.aleph0_lt.le, by
      rw [hκ.preBeth_ord, hκ.isRegular.cof_ord]⟩

/-- For any strongly inaccessible cardinal `κ`, `ZFSet.omega` belongs to `V_ κ.ord`. -/
theorem _root_.Cardinal.IsInaccessible.omega_mem_vonNeumann_ord {κ : Cardinal.{u}}
    (hκ : Cardinal.IsInaccessible κ) : ZFSet.omega.{u} ∈ V_ κ.ord := by
  rw [mem_vonNeumann, rank_omega, ← Cardinal.ord_aleph0, Cardinal.ord_lt_ord]
  exact hκ.aleph0_lt

/-- **Zermelo–Grothendieck–Verdier classification theorem**: a ZFC set `U` is a Grothendieck
universe if and only if `U = ∅`, `U = V_ ω`, or `U = V_ κ.ord` for a strongly inaccessible
cardinal `κ`. -/
theorem isGrothendieckUniverse_iff_trichotomy {U : ZFSet.{u}} :
    IsGrothendieckUniverse U ↔
      U = ∅ ∨ U = V_ Ordinal.omega0 ∨
        ∃ κ : Cardinal.{u}, Cardinal.IsInaccessible κ ∧ U = V_ κ.ord := by
  constructor
  · intro hU
    have hU_eq : U = V_ U.rank := IsGrothendieckUniverse.eq_vonNeumann_rank (U := U)
    have hv : IsGrothendieckUniverse (V_ U.rank) := hU_eq ▸ hU
    rcases isGrothendieckUniverse_vonNeumann_iff.1 hv with h0 | ⟨hlim, hbeth⟩
    · exact Or.inl (hU_eq.trans (by rw [h0, vonNeumann_zero]))
    · let κ : Cardinal.{u} := Cardinal.preBeth U.rank
      have hκ_eq_cof : U.rank.cof = κ :=
        le_antisymm ((Ordinal.cof_le_card U.rank).trans (Ordinal.card_le_preBeth U.rank)) hbeth
      have hκ_eq_card : U.rank.card = κ :=
        le_antisymm (Ordinal.card_le_preBeth U.rank)
          (hbeth.trans (Ordinal.cof_le_card U.rank))
      have hord_le : κ.ord ≤ U.rank := by
        rw [← hκ_eq_card]
        exact Cardinal.ord_card_le U.rank
      have hrank_eq_ord : U.rank = κ.ord := by
        refine le_antisymm ?_ hord_le
        by_contra! hlt
        have hlt_beth : Cardinal.preBeth κ.ord < Cardinal.preBeth U.rank :=
          Cardinal.preBeth_strictMono hlt
        exact hlt_beth.not_ge (Cardinal.le_preBeth_ord κ)
      have hlim_κ : Cardinal.IsStrongLimit κ := Cardinal.isStrongLimit_preBeth.2 hlim
      have hreg_κ : Cardinal.IsRegular κ :=
        ⟨hlim_κ.aleph0_le, by rw [← hrank_eq_ord, hκ_eq_cof]⟩
      rcases hlim_κ.aleph0_le.eq_or_lt with h_eq_aleph0 | h_gt_aleph0
      · refine Or.inr (Or.inl ?_)
        rw [hU_eq, hrank_eq_ord, ← h_eq_aleph0, Cardinal.ord_aleph0]
      · refine Or.inr (Or.inr ⟨κ, ?_, ?_⟩)
        · exact Cardinal.isInaccessible_def.2 ⟨h_gt_aleph0, hreg_κ, hlim_κ⟩
        · rw [hU_eq, hrank_eq_ord]
  · rintro (rfl | rfl | ⟨κ, hκ, rfl⟩)
    · infer_instance
    · infer_instance
    · exact hκ.isGrothendieckUniverse_vonNeumann_ord

/-- A ZFC set `U` is a Grothendieck universe containing `ZFSet.omega` if and only if `U = V_ κ.ord`
for some strongly inaccessible cardinal `κ`. -/
theorem isGrothendieckUniverse_and_omega_mem_iff {U : ZFSet.{u}} :
    IsGrothendieckUniverse U ∧ ZFSet.omega.{u} ∈ U ↔
      ∃ κ : Cardinal.{u}, Cardinal.IsInaccessible κ ∧ U = V_ κ.ord := by
  constructor
  · rintro ⟨hU, hω⟩
    rcases isGrothendieckUniverse_iff_trichotomy.1 hU with rfl | rfl | ⟨κ, hκ, rfl⟩
    · exact (notMem_empty _ hω).elim
    · rw [mem_vonNeumann, rank_omega] at hω
      exact (lt_irrefl _ hω).elim
    · exact ⟨κ, hκ, rfl⟩
  · rintro ⟨κ, hκ, rfl⟩
    exact ⟨hκ.isGrothendieckUniverse_vonNeumann_ord, hκ.omega_mem_vonNeumann_ord⟩

/-- If `U` is a Grothendieck universe containing `ZFSet.omega`, then its cardinality `U.card` is
strongly inaccessible. -/
theorem IsGrothendieckUniverse.isInaccessible_card_of_omega_mem {U : ZFSet.{u}}
    [IsGrothendieckUniverse U] (hω : ZFSet.omega.{u} ∈ U) :
    Cardinal.IsInaccessible U.card := by
  obtain ⟨κ, hκ, rfl⟩ := isGrothendieckUniverse_and_omega_mem_iff.1 ⟨inferInstance, hω⟩
  rwa [card_vonNeumann, hκ.preBeth_ord]

/-- If `U` is a Grothendieck universe containing `ZFSet.omega`, then `U = V_ U.card.ord`. -/
theorem IsGrothendieckUniverse.eq_vonNeumann_ord_card_of_omega_mem {U : ZFSet.{u}}
    [IsGrothendieckUniverse U] (hω : ZFSet.omega.{u} ∈ U) :
    U = V_ U.card.ord := by
  obtain ⟨κ, hκ, rfl⟩ := isGrothendieckUniverse_and_omega_mem_iff.1 ⟨inferInstance, hω⟩
  rw [card_vonNeumann, hκ.preBeth_ord]

/-- Every Grothendieck universe `U` containing `ZFSet.omega` determines a unique strongly
inaccessible cardinal `κ` with `U = V_ κ.ord`. -/
theorem IsGrothendieckUniverse.existsUnique_isInaccessible_of_omega_mem {U : ZFSet.{u}}
    [IsGrothendieckUniverse U] (hω : ZFSet.omega.{u} ∈ U) :
    ∃! κ : Cardinal.{u}, Cardinal.IsInaccessible κ ∧ U = V_ κ.ord := by
  refine ⟨U.card, ⟨IsGrothendieckUniverse.isInaccessible_card_of_omega_mem hω,
    IsGrothendieckUniverse.eq_vonNeumann_ord_card_of_omega_mem hω⟩, ?_⟩
  rintro κ ⟨hκ, rfl⟩
  rw [card_vonNeumann, hκ.preBeth_ord]

/-- Stage `V_ ω` is distinct from `∅`. -/
theorem vonNeumann_omega0_ne_empty : (V_ (Ordinal.omega0 : Ordinal.{u})) ≠ ∅ := by
  rw [← vonNeumann_zero, ne_eq, vonNeumann_inj]
  exact Ordinal.omega0_ne_zero

/-- For any strongly inaccessible cardinal `κ`, `V_ κ.ord` is distinct from `∅`. -/
theorem _root_.Cardinal.IsInaccessible.vonNeumann_ord_ne_empty {κ : Cardinal.{u}}
    (hκ : Cardinal.IsInaccessible κ) : V_ κ.ord ≠ ∅ := by
  rw [← vonNeumann_zero, ne_eq, vonNeumann_inj]
  exact hκ.isRegular.ord_pos.ne'

/-- For any strongly inaccessible cardinal `κ`, `V_ κ.ord` is distinct from `V_ ω`. -/
theorem _root_.Cardinal.IsInaccessible.vonNeumann_ord_ne_vonNeumann_omega0 {κ : Cardinal.{u}}
    (hκ : Cardinal.IsInaccessible κ) : V_ κ.ord ≠ V_ Ordinal.omega0 := by
  rw [ne_eq, vonNeumann_inj, ← Cardinal.ord_aleph0, Cardinal.ord_inj]
  exact hκ.aleph0_lt.ne'

/-- Canonical bijection between Grothendieck universes containing `ZFSet.omega` and strongly
inaccessible cardinals, given by `U ↦ U.card` and `κ ↦ V_ κ.ord`. -/
noncomputable def grothendieckUniverseInaccessibleEquiv :
    {U : ZFSet.{u} // IsGrothendieckUniverse U ∧ ZFSet.omega.{u} ∈ U} ≃
      {κ : Cardinal.{u} // Cardinal.IsInaccessible κ} where
  toFun U := ⟨U.val.card, @IsGrothendieckUniverse.isInaccessible_card_of_omega_mem U.val
      U.property.1 U.property.2⟩
  invFun κ := ⟨V_ κ.val.ord, κ.property.isGrothendieckUniverse_vonNeumann_ord,
    κ.property.omega_mem_vonNeumann_ord⟩
  left_inv U := Subtype.ext
    (@IsGrothendieckUniverse.eq_vonNeumann_ord_card_of_omega_mem U.val U.property.1
        U.property.2).symm
  right_inv κ := Subtype.ext ((card_vonNeumann κ.val.ord).trans κ.property.preBeth_ord)

/-- Definitional characterization of `ZFSet.grothendieckUniverseInaccessibleEquiv`. -/
theorem grothendieckUniverseInaccessibleEquiv_def :
    grothendieckUniverseInaccessibleEquiv.{u} =
      { toFun := fun U ↦
          ⟨U.val.card, @IsGrothendieckUniverse.isInaccessible_card_of_omega_mem U.val U.property.1
              U.property.2⟩
        invFun := fun κ ↦
          ⟨V_ κ.val.ord, κ.property.isGrothendieckUniverse_vonNeumann_ord,
              κ.property.omega_mem_vonNeumann_ord⟩
        left_inv := fun U ↦ Subtype.ext
          (@IsGrothendieckUniverse.eq_vonNeumann_ord_card_of_omega_mem U.val U.property.1
              U.property.2).symm
        right_inv := fun κ ↦ Subtype.ext
            ((card_vonNeumann κ.val.ord).trans κ.property.preBeth_ord) } := by
  rfl

/-- Evaluating `grothendieckUniverseInaccessibleEquiv` at `U` yields `U.1.card` in the subtype of
strongly inaccessible cardinals. -/
theorem grothendieckUniverseInaccessibleEquiv_apply
    (U : {U : ZFSet.{u} // IsGrothendieckUniverse U ∧ ZFSet.omega.{u} ∈ U}) :
    grothendieckUniverseInaccessibleEquiv U =
      ⟨U.val.card, @IsGrothendieckUniverse.isInaccessible_card_of_omega_mem U.val U.property.1
          U.property.2⟩ := by
  rfl

/-- Evaluating `grothendieckUniverseInaccessibleEquiv.symm` at `κ` yields `V_ κ.1.ord` in the
subtype of Grothendieck universes containing `ZFSet.omega`. -/
theorem grothendieckUniverseInaccessibleEquiv_symm_apply
    (κ : {κ : Cardinal.{u} // Cardinal.IsInaccessible κ}) :
    grothendieckUniverseInaccessibleEquiv.symm κ =
      ⟨V_ κ.val.ord, κ.property.isGrothendieckUniverse_vonNeumann_ord,
          κ.property.omega_mem_vonNeumann_ord⟩ := by
  rfl

/-- Forward evaluation of `grothendieckUniverseInaccessibleEquiv` coerced to `Cardinal`. -/
@[simp, grind =]
theorem grothendieckUniverseInaccessibleEquiv_apply_coe
    (U : {U : ZFSet.{u} // IsGrothendieckUniverse U ∧ ZFSet.omega.{u} ∈ U}) :
    (grothendieckUniverseInaccessibleEquiv U : Cardinal.{u}) = U.val.card := by
  rfl

/-- Inverse evaluation of `grothendieckUniverseInaccessibleEquiv` coerced to `ZFSet`. -/
@[simp, grind =]
theorem grothendieckUniverseInaccessibleEquiv_symm_apply_coe
    (κ : {κ : Cardinal.{u} // Cardinal.IsInaccessible κ}) :
    (grothendieckUniverseInaccessibleEquiv.symm κ : ZFSet.{u}) = V_ κ.val.ord := by
  rfl

/-- Stage `V_ ω` is nonempty since `∅ ∈ V_ ω`. -/
theorem nonempty_vonNeumann_omega0 : (V_ (Ordinal.omega0 : Ordinal.{u})).Nonempty :=
  ⟨∅, by simpa [vonNeumann_zero] using vonNeumann_mem_of_lt Ordinal.omega0_pos⟩

/-- Stage `V_ 1 = {∅}` is not a Grothendieck universe because `powerset ∅ = V_ 1 ∉ V_ 1`. -/
theorem not_isGrothendieckUniverse_vonNeumann_one :
    ¬ IsGrothendieckUniverse (V_ (1 : Ordinal.{u})) := fun _ ↦ by
  have h0 : (∅ : ZFSet.{u}) ∈ V_ (1 : Ordinal.{u}) :=
    vonNeumann_zero ▸ vonNeumann_mem_of_lt zero_lt_one
  have hv1 : V_ (1 : Ordinal.{u}) = powerset (∅ : ZFSet.{u}) := by
    rw [← zero_add (1 : Ordinal.{u}), vonNeumann_add_one, vonNeumann_zero]
  exact mem_irrefl _ (hv1 ▸ IsGrothendieckUniverse.powerset_mem h0)

/-- Non-vacuity and non-tautology witness on `ZFSet.{u}`: there exist both a nonempty Grothendieck
universe (`V_ ω`) and a ZFC set that is not a Grothendieck universe (`V_ 1`). -/
theorem exists_isGrothendieckUniverse_and_exists_not :
    (∃ U : ZFSet.{u}, IsGrothendieckUniverse U ∧ U.Nonempty) ∧
      (∃ U : ZFSet.{u}, ¬ IsGrothendieckUniverse U) :=
  ⟨⟨V_ Ordinal.omega0, inferInstance, nonempty_vonNeumann_omega0⟩,
    ⟨V_ 1, not_isGrothendieckUniverse_vonNeumann_one⟩⟩

end Classification

/-! ### Universe lifting and unconditional realization of uncountable Grothendieck universes -/

section UniverseLift

/-- Canonical universe lift of ZFC sets from `ZFSet.{u}` into `ZFSet.{u + 1}`, defined as the
Mostowski collapse of `(ZFSet.{u}, ∈)` inside `ZFSet.{u + 1}`. -/
@[pp_with_univ]
noncomputable def ulift : ZFSet.{u} → ZFSet.{u + 1} :=
  mostowskiCollapse.{u + 1, u + 1} ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop)

/-- Unfolding equation for `ZFSet.ulift` as the Mostowski collapse of `(ZFSet.{u}, ∈)`. -/
theorem ulift_def :
    ZFSet.ulift.{u} =
      mostowskiCollapse.{u + 1, u + 1} ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop) := by
  rfl

/-- The canonical universe lift `ZFSet.ulift` is injective. -/
theorem ulift_injective : Function.Injective ZFSet.ulift.{u} := by
  rw [ulift_def]
  exact mostowskiCollapse_injective

/-- Equality of lifted ZFC sets reduces to equality in `ZFSet.{u}`. -/
@[simp]
theorem ulift_inj {x y : ZFSet.{u}} : ulift.{u} x = ulift.{u} y ↔ x = y :=
  ulift_injective.eq_iff

/-- `ZFSet.ulift` embeds set membership faithfully (`ulift x ∈ ulift y ↔ x ∈ y`). -/
@[simp high, grind =]
theorem ulift_mem_ulift_iff {x y : ZFSet.{u}} : ulift.{u} x ∈ ulift.{u} y ↔ x ∈ y := by
  rw [ulift_def]
  exact mostowskiCollapse_mem_mostowskiCollapse_iff

/-- Membership in `ulift y` holds if and only if the element is of the form `ulift x` for some
`x ∈ y`. -/
@[simp, grind =]
theorem mem_ulift_iff {y : ZFSet.{u}} {z : ZFSet.{u + 1}} :
    z ∈ ulift.{u} y ↔ ∃ x ∈ y, ulift.{u} x = z := by
  rw [ulift_def, mem_mostowskiCollapse_iff]

/-- `ZFSet.ulift` reflects and preserves subset inclusion. -/
@[simp]
theorem ulift_subset_ulift_iff {x y : ZFSet.{u}} : ulift.{u} x ⊆ ulift.{u} y ↔ x ⊆ y := by
  constructor
  · intro h z hz
    exact ulift_mem_ulift_iff.1 (h (ulift_mem_ulift_iff.2 hz))
  · intro h z hz
    obtain ⟨w, hwx, rfl⟩ := mem_ulift_iff.1 hz
    exact ulift_mem_ulift_iff.2 (h hwx)

/-- `ZFSet.ulift` maps `∅` to `∅`. -/
@[simp]
theorem ulift_empty : ulift.{u} ∅ = ∅ := by
  ext z
  simp

/-- `ZFSet.ulift` commutes with singletons. -/
@[simp]
theorem ulift_singleton (x : ZFSet.{u}) : ulift.{u} {x} = {ulift.{u} x} := by
  ext z
  simp [eq_comm]

/-- `ZFSet.ulift` commutes with `insert`. -/
@[simp]
theorem ulift_insert (x y : ZFSet.{u}) :
    ulift.{u} (insert x y) = insert (ulift.{u} x) (ulift.{u} y) := by
  ext z
  simp [eq_comm]

/-- `ZFSet.ulift` maps von Neumann ordinals compatibly with `Ordinal.lift`. -/
@[simp]
theorem ulift_toZFSet (o : Ordinal.{u}) :
    ulift.{u} o.toZFSet = (Ordinal.lift.{u + 1, u} o).toZFSet := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    ext z
    rw [mem_ulift_iff, Ordinal.mem_toZFSet_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
      exact ⟨Ordinal.lift.{u + 1, u} a, Ordinal.lift_lt.2 ha, (ih a ha).symm⟩
    · rintro ⟨b, hb, rfl⟩
      rw [Ordinal.lt_lift_iff] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      exact ⟨a.toZFSet, Ordinal.mem_toZFSet_iff.2 ⟨a, ha, rfl⟩, ih a ha⟩

/-- `ZFSet.ulift` preserves `ZFSet.omega`. -/
@[simp]
theorem ulift_omega : ulift.{u} ZFSet.omega.{u} = ZFSet.omega.{u + 1} := by
  rw [omega_eq_toZFSet_omega0, omega_eq_toZFSet_omega0, ulift_toZFSet, Ordinal.lift_omega0]

/-- `ZFSet.ulift` preserves ordinal rank up to `Ordinal.lift`. -/
@[simp]
theorem rank_ulift (x : ZFSet.{u}) :
    (ulift.{u} x).rank = Ordinal.lift.{u + 1, u} x.rank := by
  refine ZFSet.inductionOn x fun x ih ↦ le_antisymm ?_ ?_
  · rw [rank_le_iff]
    intro z hz
    obtain ⟨y, hyx, rfl⟩ := mem_ulift_iff.1 hz
    rw [ih y hyx, Ordinal.lift_lt]
    exact rank_lt_of_mem hyx
  · refine le_of_forall_lt fun β hβ ↦ ?_
    rw [Ordinal.lt_lift_iff] at hβ
    obtain ⟨α, hα, rfl⟩ := hβ
    obtain ⟨y, hyx, hαy⟩ := lt_rank_iff.1 hα
    have hmem : ulift.{u} y ∈ ulift.{u} x := ulift_mem_ulift_iff.2 hyx
    exact (Ordinal.lift_le.2 hαy).trans_lt ((ih y hyx).symm ▸ rank_lt_of_mem hmem)

/-- The Mostowski collapsed set of `(ZFSet.{u}, ∈)` inside `ZFSet.{u + 1}` equals the cumulative
stage `V_ (Ordinal.univ.{u, u + 1})`. -/
theorem mostowskiCollapseSet_zfset_mem_eq_vonNeumann_univ :
    mostowskiCollapseSet.{u + 1, u + 1} ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop) =
      V_ (Ordinal.univ.{u, u + 1}) := by
  ext z
  rw [mem_mostowskiCollapseSet_iff, ← ulift_def]
  constructor
  · rintro ⟨x, rfl⟩
    rw [mem_vonNeumann, rank_ulift]
    simpa using Ordinal.liftPrincipalSeg.{u, u + 1}.lt_top x.rank
  · refine ZFSet.inductionOn z fun z ih hz ↦ ?_
    have hz_card : z.card < Cardinal.univ.{u, u + 1} := by
      calc
        z.card ≤ (V_ z.rank).card := card_mono (subset_vonNeumann_self z)
        _ = Cardinal.preBeth z.rank := card_vonNeumann z.rank
        _ < Cardinal.preBeth (Ordinal.univ.{u, u + 1}) :=
          Cardinal.preBeth_strictMono (mem_vonNeumann.1 hz)
        _ = Cardinal.univ.{u, u + 1} := Cardinal.preBeth_univ
    obtain ⟨c, hc⟩ := Cardinal.lt_univ.1 hz_card
    have hsmall : Small.{u} z := by
      refine Cardinal.small_of_lift_mk_le_lift (c := c) ?_
      rw [Cardinal.lift_id'.{u, u + 2}, cardinalMk_coe_sort, hc, Cardinal.lift_lift]
    have hall : ∀ w : z, ∃ x : ZFSet.{u}, ulift.{u} x = w.val := fun w ↦
      ih w.val w.property ((isTransitive_vonNeumann (Ordinal.univ.{u, u +
          1})).mem_trans w.property hz)
    choose g hg using hall
    refine ⟨ZFSet.range g, ?_⟩
    ext w
    rw [mem_ulift_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨y, rfl⟩ := mem_range.1 ha
      rw [hg y]
      exact y.property
    · intro hw
      exact ⟨g (⟨w, hw⟩ : z), mem_range_self (⟨w, hw⟩ : z), hg (⟨w, hw⟩ : z)⟩

/-- The set-theoretic range of `ZFSet.ulift` equals `V_ (Ordinal.univ.{u, u + 1})`. -/
@[simp]
theorem range_ulift :
    Set.range ZFSet.ulift.{u} = (V_ (Ordinal.univ.{u, u + 1}) : Set ZFSet.{u + 1}) := by
  rw [ulift_def, ← coe_mostowskiCollapseSet, mostowskiCollapseSet_zfset_mem_eq_vonNeumann_univ]

/-- A set in `ZFSet.{u + 1}` belongs to `V_ (Ordinal.univ.{u, u + 1})` if and only if it lies in
the image of `ZFSet.ulift`. -/
theorem mem_vonNeumann_univ_iff_exists_ulift {z : ZFSet.{u + 1}} :
    z ∈ V_ (Ordinal.univ.{u, u + 1}) ↔ ∃ x : ZFSet.{u}, ulift.{u} x = z := by
  rw [← SetLike.mem_coe, ← range_ulift, Set.mem_range]

/-- Every lifted ZFC set `ulift x` belongs to `V_ (Ordinal.univ.{u, u + 1})`. -/
theorem ulift_mem_vonNeumann_univ (x : ZFSet.{u}) :
    ulift.{u} x ∈ V_ (Ordinal.univ.{u, u + 1}) :=
  mem_vonNeumann_univ_iff_exists_ulift.2 ⟨x, rfl⟩

/-- `ZFSet.ulift` commutes with cumulative stages `V_ o` up to `Ordinal.lift`. -/
@[simp]
theorem ulift_vonNeumann (o : Ordinal.{u}) :
    ulift.{u} (V_ o) = V_ (Ordinal.lift.{u + 1, u} o) := by
  ext z
  rw [mem_ulift_iff, mem_vonNeumann]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [rank_ulift, Ordinal.lift_lt]
    exact mem_vonNeumann.1 hx
  · intro hz
    have hz_univ : z ∈ V_ (Ordinal.univ.{u, u + 1}) := by
      rw [mem_vonNeumann]
      exact hz.trans (by simpa using Ordinal.liftPrincipalSeg.{u, u + 1}.lt_top o)
    obtain ⟨x, rfl⟩ := mem_vonNeumann_univ_iff_exists_ulift.1 hz_univ
    rw [rank_ulift, Ordinal.lift_lt] at hz
    exact ⟨x, mem_vonNeumann.2 hz, rfl⟩

/-- The cardinality of `V_ (Ordinal.univ.{u, u + 1})` equals `Cardinal.univ.{u, u + 1}`. -/
@[simp]
theorem card_vonNeumann_univ :
    (V_ (Ordinal.univ.{u, u + 1})).card = Cardinal.univ.{u, u + 1} := by
  rw [card_vonNeumann, Cardinal.preBeth_univ]

/-- Stage `V_ (Ordinal.univ.{u, u + 1})` is unconditionally a Grothendieck universe in
`ZFSet.{u + 1}`. -/
instance instIsGrothendieckUniverseVonNeumannUniv :
    IsGrothendieckUniverse (V_ (Ordinal.univ.{u, u + 1})) :=
  Cardinal.ord_univ.{u, u + 1} ▸
    Cardinal.IsInaccessible.univ.{u, u + 1}.isGrothendieckUniverse_vonNeumann_ord

/-- `ZFSet.omega` belongs to `V_ (Ordinal.univ.{u, u + 1})`. -/
theorem omega_mem_vonNeumann_univ :
    ZFSet.omega.{u + 1} ∈ V_ (Ordinal.univ.{u, u + 1}) :=
  Cardinal.ord_univ.{u, u + 1} ▸
    Cardinal.IsInaccessible.univ.{u, u + 1}.omega_mem_vonNeumann_ord

/-- Unconditional realization of an uncountable Grothendieck universe in `ZFSet.{u + 1}` containing
`ZFSet.omega` with zero additional axioms beyond Lean's type theory. -/
theorem exists_uncountable_grothendieckUniverse :
    ∃ U : ZFSet.{u + 1},
      IsGrothendieckUniverse U ∧ ZFSet.omega.{u + 1} ∈ U ∧ Cardinal.aleph0 < U.card :=
  ⟨V_ (Ordinal.univ.{u, u + 1}), inferInstance, omega_mem_vonNeumann_univ, by
    rw [card_vonNeumann_univ]
    exact Cardinal.IsInaccessible.univ.aleph0_lt⟩

/-- Canonical relational `∈`-isomorphism from `(ZFSet.{u}, ∈)` onto the Grothendieck universe
`(V_ (Ordinal.univ.{u, u + 1}), ∈)` in `ZFSet.{u + 1}`. -/
@[pp_with_univ]
noncomputable def uliftRelIso :
    ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop) ≃r
      Subrel (· ∈ ·) (· ∈ V_ (Ordinal.univ.{u, u + 1})) where
  toFun x := ⟨ulift.{u} x, ulift_mem_vonNeumann_univ x⟩
  invFun y := (mem_vonNeumann_univ_iff_exists_ulift.mp y.property).choose
  left_inv x := ulift_injective
    (mem_vonNeumann_univ_iff_exists_ulift.mp (ulift_mem_vonNeumann_univ x)).choose_spec
  right_inv y := Subtype.ext (mem_vonNeumann_univ_iff_exists_ulift.mp y.property).choose_spec
  map_rel_iff' := ulift_mem_ulift_iff

/-- Definitional characterization of `ZFSet.uliftRelIso`. -/
theorem uliftRelIso_def :
    uliftRelIso.{u} =
      { toFun := fun x ↦ ⟨ulift.{u} x, ulift_mem_vonNeumann_univ x⟩
        invFun := fun y ↦ (mem_vonNeumann_univ_iff_exists_ulift.mp y.property).choose
        left_inv := fun x ↦ ulift_injective
          (mem_vonNeumann_univ_iff_exists_ulift.mp (ulift_mem_vonNeumann_univ x)).choose_spec
        right_inv := fun y ↦ Subtype.ext
            (mem_vonNeumann_univ_iff_exists_ulift.mp y.property).choose_spec
        map_rel_iff' := ulift_mem_ulift_iff } := by
  rfl

/-- Evaluating `ZFSet.uliftRelIso` at `x` produces `ulift x` in `V_ (Ordinal.univ.{u, u + 1})`. -/
theorem uliftRelIso_apply (x : ZFSet.{u}) :
    uliftRelIso.{u} x = ⟨ulift.{u} x, ulift_mem_vonNeumann_univ x⟩ := by
  rfl

/-- Forward evaluation of `ZFSet.uliftRelIso` coerced to `ZFSet.{u + 1}`. -/
@[simp, grind =]
theorem uliftRelIso_apply_coe (x : ZFSet.{u}) :
    (uliftRelIso.{u} x : ZFSet.{u + 1}) = ulift.{u} x := by
  rfl

/-- Applying `ZFSet.ulift` to `uliftRelIso.symm y` recovers `y.1`. -/
@[simp, grind =]
theorem ulift_uliftRelIso_symm (y : V_ (Ordinal.univ.{u, u + 1})) :
    ulift.{u} (uliftRelIso.{u}.symm y) = y.val := by
  rw [← uliftRelIso_apply_coe, RelIso.apply_symm_apply]

/-- Inverse evaluation of `ZFSet.uliftRelIso` on a lifted ZFC set. -/
@[simp, grind =]
theorem uliftRelIso_symm_apply (x : ZFSet.{u})
    {hx : ulift.{u} x ∈ V_ (Ordinal.univ.{u, u + 1})} :
    uliftRelIso.{u}.symm ⟨ulift.{u} x, hx⟩ = x :=
  uliftRelIso.{u}.symm_apply_eq.mpr (Subtype.ext rfl)

/-- The Mostowski collapsed set of `(ZFSet.{u}, ∈)` inside `ZFSet.{u + 1}` coincides with the
hereditary cardinality stage `H_ (Cardinal.univ.{u, u + 1})`. -/
theorem mostowskiCollapseSet_zfset_mem_eq_hereditarilyLt_univ :
    mostowskiCollapseSet.{u + 1, u + 1} ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop) =
      H_ (Cardinal.univ.{u, u + 1}) := by
  rw [mostowskiCollapseSet_zfset_mem_eq_vonNeumann_univ, hereditarilyLt_univ]

end UniverseLift

section HereditaryBridges

/-- Hereditary-stage formulation of the Zermelo–Grothendieck–Verdier trichotomy: a ZFC set `U` is a
Grothendieck universe if and only if `U = ∅`, `U = H_ ℵ₀`, or `U = H_ κ` for a strongly
inaccessible cardinal `κ`. -/
theorem isGrothendieckUniverse_iff_trichotomy_hereditarilyLt {U : ZFSet.{u}} :
    IsGrothendieckUniverse U ↔
      U = ∅ ∨ U = H_ Cardinal.aleph0 ∨
        ∃ κ : Cardinal.{u}, Cardinal.IsInaccessible κ ∧ U = H_ κ := by
  rw [isGrothendieckUniverse_iff_trichotomy, hereditarilyLt_aleph0]
  refine or_congr_right (or_congr_right (exists_congr fun κ ↦ and_congr_right fun hκ ↦ ?_))
  rw [hκ.hereditarilyLt_eq_vonNeumann_ord]

/-- Every nonempty Grothendieck universe `U` equals `H_ U.card`. -/
theorem IsGrothendieckUniverse.eq_hereditarilyLt_card_of_nonempty {U : ZFSet.{u}}
    [IsGrothendieckUniverse U] (hU : U.Nonempty) :
    U = H_ U.card := by
  rcases isGrothendieckUniverse_iff_trichotomy.1 (inferInstance : IsGrothendieckUniverse U) with
    rfl | rfl | ⟨κ, hκ, rfl⟩
  · obtain ⟨x, hx⟩ := hU
    exact (notMem_empty x hx).elim
  · rw [card_vonNeumann_omega0, hereditarilyLt_aleph0]
  · rw [card_vonNeumann, hκ.preBeth_ord, hκ.hereditarilyLt_eq_vonNeumann_ord]

end HereditaryBridges

end ZFSet

end
