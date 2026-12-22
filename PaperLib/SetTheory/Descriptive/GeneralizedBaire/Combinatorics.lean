module

public import PaperLib.SetTheory.Cardinal.ClubFilter

import PaperLib.SetTheory.Cardinal.WeakPower

/-!
# Combinatorial Infrastructure for Generalized Baire Spaces

Combinatorial set theory on `κ.ord.ToType` for regular cardinals `κ : Cardinal.{u}` under
standard Lean axioms:

1. **Regular order helpers**: `IsRegularCardinalOrder κ.ord.ToType`, initial-segment bounds,
   boundedness and cofinality characterizations, `< κ` club intersections, and successor ordinals
   (`succOrdSet`).
2. **Subset and function families**: `smallSubsets` ($[\kappa]^{<\kappa}$), `largeSubsets`
   ($[\kappa]^\kappa$), `splitSubsets` ($[\kappa]^{\kappa,\kappa}$), `strictMonoFuns`
   ($\kappa^{\uparrow\kappa}$), increasing enumerations (`enumLarge`,
   `largeSubsetsEquivStrictMono`), and strongly inaccessible cardinality bounds.
3. **Dominance, centeredness, and pseudointersections**: `LeModSmall` ($\le_\kappa^*$),
   `LeFreqLarge` ($\le_\kappa^\kappa$), `SubsetModSmall` ($\subseteq_\kappa^*$),
   `IsBoundedModSmall`, `IsDominatingModSmall`, `IsBoundedLargeSubsets`,
   `IsDominatingLargeSubsets`, `IsKappaCentered`, `IsKappaPseudoIntersection`,
   `HasKappaPseudoIntersection`, normal bounds on successor ordinals, and club closure of
   pseudointersections.
4. **Benchmarks at $\aleph_0$**: positive and negative membership, dominance, and centeredness
   witnesses on `(ℵ₀ : Cardinal.{u}).ord.ToType`.

## Main declarations

- `Cardinal.isRegularCardinalOrder_ord_toType`, `Cardinal.nonempty_ord_toType_of_isRegular`,
  `Cardinal.noMaxOrder_ord_toType`, `Cardinal.mk_Iio_lt_ord_toType`,
  `Cardinal.mk_Iic_lt_of_isRegular`, `Cardinal.bddAbove_iff_mk_lt_of_isRegular`,
  `Cardinal.isCofinal_iff_mk_eq_of_isRegular`, `Cardinal.isClub_sInter_of_isRegular`,
  `Cardinal.succOrdSet`, `Cardinal.mk_succOrdSet_eq`
- `Cardinal.smallSubsets`, `Cardinal.largeSubsets`, `Cardinal.splitSubsets`,
  `Cardinal.strictMonoFuns`, `Cardinal.enumLarge`, `Cardinal.largeSubsetsEquivStrictMono`,
  `Cardinal.isNormal_enumLarge_iff_isClub`, `Cardinal.mk_smallSubsets_eq`,
  `Cardinal.mk_set_Iio_lt`, `Cardinal.mk_setOf_subset_Iio_lt`
- `Cardinal.LeModSmall`, `Cardinal.LeFreqLarge`, `Cardinal.SubsetModSmall`,
  `Cardinal.IsBoundedModSmall`, `Cardinal.IsDominatingModSmall`,
  `Cardinal.IsBoundedLargeSubsets`, `Cardinal.IsDominatingLargeSubsets`,
  `Cardinal.IsKappaCentered`, `Cardinal.IsKappaPseudoIntersection`,
  `Cardinal.HasKappaPseudoIntersection`, `Cardinal.exists_strictMono_ge`,
  `Cardinal.exists_isNormal_le_on_succ`, `Cardinal.isBoundedLarge_iff`,
  `Cardinal.isDominatingLarge_iff`, `Cardinal.isKappaPseudoIntersection_dirSupClosure`
- `Cardinal.empty_mem_smallSubsets_aleph0`, `Cardinal.singleton_mem_smallSubsets_aleph0`,
  `Cardinal.univ_notMem_smallSubsets_aleph0`, `Cardinal.univ_mem_largeSubsets_aleph0`,
  `Cardinal.empty_notMem_largeSubsets_aleph0`, `Cardinal.leModSmall_id_id_aleph0`,
  `Cardinal.not_leModSmall_succ_id_aleph0`, `Cardinal.isKappaCentered_singleton_univ_aleph0`,
  `Cardinal.not_isKappaCentered_singleton_empty_aleph0`

## References

* Ayelet Amsalem, Adi Jarden, Michał Pawlikowski, Piotr Szewczak, Boaz Tsaban, et al.,
  *Combinatorial covering properties in an uncountable setting: canonical examples*,
  arXiv:2606.16937 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Order Ordinal Set
open scoped Cardinal Ordinal

universe u

namespace Cardinal

variable {κ : Cardinal.{u}}

/-! ### 1. Regular cardinal order helpers on `κ.ord.ToType` -/

section RegularOrderHelpers

/-- For regular `κ`, `κ.ord.ToType` is a well-founded regular cardinal order. -/
theorem isRegularCardinalOrder_ord_toType (hκ : κ.IsRegular) :
    IsRegularCardinalOrder κ.ord.ToType :=
  ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, hκ.cof_ord]⟩

/-- For regular `κ`, `κ.ord.ToType` is nonempty. -/
theorem nonempty_ord_toType_of_isRegular (hκ : κ.IsRegular) : Nonempty κ.ord.ToType :=
  nonempty_ord_toType hκ.ne_zero

private lemma noMaxOrder_ord_toType_of_aleph0_le (hκ : ℵ₀ ≤ κ) : NoMaxOrder κ.ord.ToType := by
  rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
  exact (isSuccLimit_ord hκ).isSuccPrelimit

/-- For regular `κ`, `κ.ord.ToType` has no maximum element. -/
theorem noMaxOrder_ord_toType (hκ : κ.IsRegular) : NoMaxOrder κ.ord.ToType :=
  noMaxOrder_ord_toType_of_aleph0_le hκ.aleph0_le

/-- Every strict initial segment `Set.Iio a` of `κ.ord.ToType` has cardinality `< κ`. -/
theorem mk_Iio_lt_ord_toType (a : κ.ord.ToType) : #(Set.Iio a) < κ := by
  have hlt := Cardinal.mk_Iio_lt a (by rw [mk_ord_toType, Ordinal.type_toType])
  rwa [mk_ord_toType] at hlt

/-- Every closed initial segment `Set.Iic a` of `κ.ord.ToType` has cardinality `< κ`. -/
theorem mk_Iic_lt_of_isRegular (hκ : κ.IsRegular) (a : κ.ord.ToType) : #(Set.Iic a) < κ := by
  have hlt := Cardinal.mk_Iic_lt a (by rw [mk_ord_toType, Ordinal.type_toType])
    (by rw [mk_ord_toType]; exact hκ.aleph0_le)
  rwa [mk_ord_toType] at hlt

/-- For regular `κ`, `s ⊆ κ.ord.ToType` is bounded above iff `#s < κ`. -/
theorem bddAbove_iff_mk_lt_of_isRegular (hκ : κ.IsRegular) {s : Set κ.ord.ToType} :
    BddAbove s ↔ #s < κ := by
  refine ⟨fun ⟨a, ha⟩ ↦ (mk_le_mk_of_subset fun _ hx ↦ ha hx).trans_lt
    (mk_Iic_lt_of_isRegular hκ a), fun hlt ↦ ?_⟩
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ; by_contra hnb
  have h1 := Order.cof_le (not_bddAbove_iff_isCofinal.mp hnb)
  rw [Ordinal.cof_toType, hκ.cof_ord] at h1; exact hlt.not_ge h1

/-- For regular `κ`, `s ⊆ κ.ord.ToType` is cofinal iff `#s = κ`. -/
theorem isCofinal_iff_mk_eq_of_isRegular (hκ : κ.IsRegular) {s : Set κ.ord.ToType} :
    IsCofinal s ↔ #s = κ := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  rw [← not_bddAbove_iff_isCofinal, bddAbove_iff_mk_lt_of_isRegular hκ]
  have hle : #s ≤ κ := (mk_set_le s).trans_eq (mk_ord_toType κ)
  exact ⟨fun hlt ↦ hle.antisymm (not_lt.mp hlt), fun heq hlt ↦ hlt.ne heq⟩

/-- For uncountable regular `κ`, the intersection of `< κ` clubs in `κ.ord.ToType` is a club. -/
theorem isClub_sInter_of_isRegular (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ)
    {S : Set (Set κ.ord.ToType)} (hS : #S < κ) (hclub : ∀ c ∈ S, IsClub c) : IsClub (⋂₀ S) :=
  IsClub.sInter (by rw [Ordinal.cof_toType, hκ.cof_ord]; exact hκ0.ne')
    (by rw [Ordinal.cof_toType, hκ.cof_ord]; exact hS) hclub

/-- For uncountable regular `κ`, the intersection of two clubs in `κ.ord.ToType` is a club. -/
theorem isClub_inter_of_isRegular (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ)
    {c₁ c₂ : Set κ.ord.ToType} (hc₁ : IsClub c₁) (hc₂ : IsClub c₂) : IsClub (c₁ ∩ c₂) :=
  hc₁.inter (by rw [Ordinal.cof_toType, hκ.cof_ord]; exact hκ0.ne') hc₂

/-- For uncountable regular `κ`, the indexed intersection of `< κ` clubs is a club. -/
theorem isClub_iInter_of_isRegular (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ) {ι : Type u}
    (hι : #ι < κ) {f : ι → Set κ.ord.ToType} (hf : ∀ i, IsClub (f i)) : IsClub (⋂ i, f i) := by
  rw [← Set.sInter_range]
  exact isClub_sInter_of_isRegular hκ hκ0 (mk_range_le.trans_lt hι) (by simpa using hf)

variable (κ) in
/-- The subset of successor elements in `κ.ord.ToType`. -/
def succOrdSet : Set κ.ord.ToType := {α : κ.ord.ToType | ¬ Order.IsSuccPrelimit α}

theorem succOrdSet_def : succOrdSet κ = {α : κ.ord.ToType | ¬ Order.IsSuccPrelimit α} := rfl

@[simp, grind =] theorem mem_succOrdSet_iff {α : κ.ord.ToType} :
    α ∈ succOrdSet κ ↔ ¬ Order.IsSuccPrelimit α := Iff.rfl

/-- On `κ.ord.ToType` for an infinite cardinal `κ`, `Order.succ` is strictly monotone. -/
theorem strictMono_succ_ord_toType (hκ : ℵ₀ ≤ κ) :
    StrictMono (Order.succ : κ.ord.ToType → κ.ord.ToType) := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType_of_aleph0_le hκ
  exact fun _ b hab ↦ Order.succ_lt_succ_of_not_isMax hab (not_isMax b)

/-- On `κ.ord.ToType` for an infinite cardinal `κ`, `succOrdSet κ = Set.range Order.succ`. -/
theorem succOrdSet_eq_range_succ (hκ : ℵ₀ ≤ κ) :
    succOrdSet κ = Set.range (Order.succ : κ.ord.ToType → κ.ord.ToType) := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType_of_aleph0_le hκ
  ext α; exact ⟨fun h ↦ Order.mem_range_succ_of_not_isSuccPrelimit h,
    fun ⟨_, hβ⟩ ↦ hβ ▸ Order.not_isSuccPrelimit_succ _⟩

/-- For an infinite cardinal `κ`, `succOrdSet κ` is cofinal in `κ.ord.ToType`. -/
theorem isCofinal_succOrdSet (hκ : ℵ₀ ≤ κ) : IsCofinal (succOrdSet κ) := by
  rw [succOrdSet_eq_range_succ hκ]
  exact fun α ↦ ⟨Order.succ α, mem_range_self α, Order.le_succ α⟩

/-- For a regular cardinal `κ`, `#(succOrdSet κ) = κ`. -/
theorem mk_succOrdSet_eq (hκ : κ.IsRegular) : #(succOrdSet κ) = κ := by
  rw [succOrdSet_eq_range_succ hκ.aleph0_le,
    mk_range_eq _ (strictMono_succ_ord_toType hκ.aleph0_le).injective, mk_ord_toType]

end RegularOrderHelpers

/-! ### 2. Canonical subset and function families on `κ.ord.ToType` -/

section Families

variable (κ) in
/-- The family $[\kappa]^{<\kappa}$ of subsets of `κ.ord.ToType` of cardinality `< κ`. -/
def smallSubsets : Set (Set κ.ord.ToType) := {x : Set κ.ord.ToType | #x < κ}

theorem smallSubsets_def : smallSubsets κ = {x : Set κ.ord.ToType | #x < κ} := rfl

@[simp, grind =] theorem mem_smallSubsets_iff {x : Set κ.ord.ToType} :
    x ∈ smallSubsets κ ↔ #x < κ := Iff.rfl

variable (κ) in
/-- The family $[\kappa]^\kappa$ of subsets of `κ.ord.ToType` of cardinality `κ`. -/
def largeSubsets : Set (Set κ.ord.ToType) := {x : Set κ.ord.ToType | #x = κ}

theorem largeSubsets_def : largeSubsets κ = {x : Set κ.ord.ToType | #x = κ} := rfl

@[simp, grind =] theorem mem_largeSubsets_iff {x : Set κ.ord.ToType} :
    x ∈ largeSubsets κ ↔ #x = κ := Iff.rfl

variable (κ) in
/-- The family $[\kappa]^{\kappa,\kappa}$ of subsets `x` with `#x = κ` and `#(xᶜ) = κ`. -/
def splitSubsets : Set (Set κ.ord.ToType) :=
  {x : Set κ.ord.ToType | #x = κ ∧ #((xᶜ : Set κ.ord.ToType)) = κ}

theorem splitSubsets_def :
    splitSubsets κ = {x : Set κ.ord.ToType | #x = κ ∧ #((xᶜ : Set κ.ord.ToType)) = κ} := rfl

@[simp, grind =] theorem mem_splitSubsets_iff {x : Set κ.ord.ToType} :
    x ∈ splitSubsets κ ↔ #x = κ ∧ #((xᶜ : Set κ.ord.ToType)) = κ := Iff.rfl

/-- Every splitting subset belongs to `largeSubsets κ`. -/
theorem splitSubsets_subset_largeSubsets (κ : Cardinal.{u}) :
    splitSubsets κ ⊆ largeSubsets κ := fun _ hx ↦ hx.1

/-- Membership in `splitSubsets κ` is invariant under complementation. -/
@[grind =] theorem compl_mem_splitSubsets_iff {x : Set κ.ord.ToType} :
    xᶜ ∈ splitSubsets κ ↔ x ∈ splitSubsets κ := by
  simp only [mem_splitSubsets_iff, compl_compl, and_comm]

variable (κ) in
/-- The family $\kappa^{\uparrow\kappa}$ of strictly increasing functions on `κ.ord.ToType`. -/
def strictMonoFuns : Set (κ.ord.ToType → κ.ord.ToType) :=
  {f : κ.ord.ToType → κ.ord.ToType | StrictMono f}

theorem strictMonoFuns_def :
    strictMonoFuns κ = {f : κ.ord.ToType → κ.ord.ToType | StrictMono f} := rfl

@[simp, grind =] theorem mem_strictMonoFuns_iff {f : κ.ord.ToType → κ.ord.ToType} :
    f ∈ strictMonoFuns κ ↔ StrictMono f := Iff.rfl

/-- The range of any strictly increasing function on `κ.ord.ToType` lies in `largeSubsets κ`. -/
theorem range_mem_largeSubsets_of_strictMono {f : κ.ord.ToType → κ.ord.ToType}
    (hf : StrictMono f) : Set.range f ∈ largeSubsets κ := by
  rw [mem_largeSubsets_iff, mk_range_eq f hf.injective, mk_ord_toType]

/-- Increasing enumeration `κ.ord.ToType → κ.ord.ToType` of `x ∈ largeSubsets κ`. -/
noncomputable def enumLarge (hκ : κ.IsRegular) {x : Set κ.ord.ToType} (hx : x ∈ largeSubsets κ) :
    κ.ord.ToType → κ.ord.ToType :=
  let := isRegularCardinalOrder_ord_toType hκ
  Subtype.val ∘ Order.enum x ((isCofinal_iff_mk_eq_of_isRegular hκ).mpr hx)

/-- `enumLarge hκ hx` is the unique strictly monotone function with range `x`. -/
theorem enumLarge_eq_iff (hκ : κ.IsRegular) {x : Set κ.ord.ToType} (hx : x ∈ largeSubsets κ)
    {f : κ.ord.ToType → κ.ord.ToType} :
    enumLarge hκ hx = f ↔ StrictMono f ∧ Set.range f = x := by
  have : IsRegularCardinalOrder κ.ord.ToType := isRegularCardinalOrder_ord_toType hκ
  exact Order.enum_eq_iff

/-- `enumLarge hκ hx` is strictly monotone. -/
theorem strictMono_enumLarge (hκ : κ.IsRegular) {x : Set κ.ord.ToType}
    (hx : x ∈ largeSubsets κ) : StrictMono (enumLarge hκ hx) :=
  ((enumLarge_eq_iff hκ hx).mp rfl).1

/-- `enumLarge hκ hx` lies in `strictMonoFuns κ`. -/
theorem mem_strictMonoFuns_enumLarge (hκ : κ.IsRegular) {x : Set κ.ord.ToType}
    (hx : x ∈ largeSubsets κ) : enumLarge hκ hx ∈ strictMonoFuns κ := strictMono_enumLarge hκ hx

/-- The range of `enumLarge hκ hx` is `x`. -/
@[simp] theorem range_enumLarge (hκ : κ.IsRegular) {x : Set κ.ord.ToType}
    (hx : x ∈ largeSubsets κ) : Set.range (enumLarge hκ hx) = x :=
  ((enumLarge_eq_iff hκ hx).mp rfl).2

/-- Every value of `enumLarge hκ hx` lies in `x`. -/
theorem enumLarge_mem (hκ : κ.IsRegular) {x : Set κ.ord.ToType} (hx : x ∈ largeSubsets κ)
    (α : κ.ord.ToType) : enumLarge hκ hx α ∈ x :=
  (Set.ext_iff.mp (range_enumLarge hκ hx) _).mp (Set.mem_range_self α)

/-- Enumerating the range of `f ∈ strictMonoFuns κ` recovers `f`. -/
@[simp] theorem enumLarge_range (hκ : κ.IsRegular) {f : κ.ord.ToType → κ.ord.ToType}
    (hf : f ∈ strictMonoFuns κ) : enumLarge hκ (range_mem_largeSubsets_of_strictMono hf) = f :=
  (enumLarge_eq_iff hκ (range_mem_largeSubsets_of_strictMono hf)).mpr ⟨hf, rfl⟩

/-- `enumLarge hκ hx` satisfies `α ≤ enumLarge hκ hx α` for all `α`. -/
theorem id_le_enumLarge (hκ : κ.IsRegular) {x : Set κ.ord.ToType} (hx : x ∈ largeSubsets κ)
    (α : κ.ord.ToType) : α ≤ enumLarge hκ hx α := (strictMono_enumLarge hκ hx).id_le α

/-- `enumLarge` is antitone: if `x ⊆ y`, then `enumLarge hκ hy ≤ enumLarge hκ hx`. -/
theorem enumLarge_anti (hκ : κ.IsRegular) {x y : Set κ.ord.ToType} (hx : x ∈ largeSubsets κ)
    (hy : y ∈ largeSubsets κ) (hxy : x ⊆ y) : enumLarge hκ hy ≤ enumLarge hκ hx := by
  have : IsRegularCardinalOrder κ.ord.ToType := isRegularCardinalOrder_ord_toType hκ
  exact fun _ ↦ Order.enum_anti hxy

/-- For `x ∈ largeSubsets κ` and `κ` regular, `enumLarge hκ hx` is normal iff `x` is a club. -/
theorem isNormal_enumLarge_iff_isClub (hκ : κ.IsRegular) {x : Set κ.ord.ToType}
    (hx : x ∈ largeSubsets κ) : Order.IsNormal (enumLarge hκ hx) ↔ IsClub x := by
  have : IsRegularCardinalOrder κ.ord.ToType := isRegularCardinalOrder_ord_toType hκ
  exact Order.isNormal_enum_iff_isClub

/-- Canonical bijection `largeSubsets κ ≃ strictMonoFuns κ` for a regular cardinal `κ`. -/
noncomputable def largeSubsetsEquivStrictMono (hκ : κ.IsRegular) :
    largeSubsets κ ≃ strictMonoFuns κ where
  toFun x := ⟨enumLarge hκ x.property, strictMono_enumLarge hκ x.property⟩
  invFun f := ⟨Set.range f.val, range_mem_largeSubsets_of_strictMono f.property⟩
  left_inv x := Subtype.ext (range_enumLarge hκ x.property)
  right_inv f := Subtype.ext (enumLarge_range hκ f.property)

@[simp] theorem largeSubsetsEquivStrictMono_apply (hκ : κ.IsRegular) (x : largeSubsets κ) :
    (largeSubsetsEquivStrictMono hκ x).val = enumLarge hκ x.property := rfl

@[simp] theorem largeSubsetsEquivStrictMono_symm_apply (hκ : κ.IsRegular)
    (f : strictMonoFuns κ) : ((largeSubsetsEquivStrictMono hκ).symm f).val = Set.range f.val := rfl

/-- For a strongly inaccessible cardinal `κ`, `#(smallSubsets κ) = κ`. -/
theorem mk_smallSubsets_eq (hκ : κ.IsInaccessible) : #(smallSubsets κ) = κ := by
  apply le_antisymm
  · have hle := mk_setOf_card_lt_le (X := κ.ord.ToType)
      (by rw [mk_ord_toType]; exact hκ.aleph0_lt.le) κ
    rwa [mk_ord_toType, hκ.powerlt_self_eq] at hle
  · let ι : κ.ord.ToType → smallSubsets κ := fun α ↦
      ⟨{α}, by rw [mem_smallSubsets_iff, mk_singleton]; exact one_lt_aleph0.trans hκ.aleph0_lt⟩
    have hinj : Injective ι := fun _ _ h ↦ singleton_eq_singleton_iff.mp (congrArg Subtype.val h)
    exact (mk_ord_toType κ).symm.trans_le (mk_le_of_injective hinj)

/-- For strongly inaccessible `κ` and `a : κ.ord.ToType`, `#(Set (Set.Iio a)) < κ`. -/
theorem mk_set_Iio_lt (hκ : κ.IsInaccessible) (a : κ.ord.ToType) : #(Set (Set.Iio a)) < κ := by
  rw [mk_set]; exact hκ.isStrongPrelimit (mk_Iio_lt_ord_toType a)

/-- For strongly inaccessible `κ` and `a : κ.ord.ToType`,
`#{s : Set κ.ord.ToType | s ⊆ Set.Iio a} < κ`. -/
theorem mk_setOf_subset_Iio_lt (hκ : κ.IsInaccessible) (a : κ.ord.ToType) :
    #{s : Set κ.ord.ToType | s ⊆ Set.Iio a} < κ := by
  let ψ : {s : Set κ.ord.ToType | s ⊆ Set.Iio a} → Set (Set.Iio a) := fun s ↦ Subtype.val ⁻¹' s.val
  have hinj : Injective ψ := fun s t hst ↦ Subtype.ext <| Set.ext fun x ↦
    ⟨fun hx ↦ by have h : (⟨x, s.property hx⟩ : Set.Iio a) ∈ ψ s := hx; rwa [hst] at h,
     fun hx ↦ by have h : (⟨x, t.property hx⟩ : Set.Iio a) ∈ ψ t := hx; rwa [← hst] at h⟩
  exact (mk_le_of_injective hinj).trans_lt (mk_set_Iio_lt hκ a)

end Families

/-! ### 3. Eventual dominance, cofinal dominance, centeredness, and pseudointersections -/

section DominanceAndCenteredness

/-- Eventual dominance modulo `< κ` (`f ≤_κ^* g`): `#{α | g α < f α} < κ`. -/
def LeModSmall (κ : Cardinal.{u}) (f g : κ.ord.ToType → κ.ord.ToType) : Prop :=
  #{α : κ.ord.ToType | g α < f α} < κ

theorem leModSmall_def (κ : Cardinal.{u}) (f g : κ.ord.ToType → κ.ord.ToType) :
    LeModSmall κ f g = (#{α : κ.ord.ToType | g α < f α} < κ) := rfl

@[simp, grind =] theorem leModSmall_iff {f g : κ.ord.ToType → κ.ord.ToType} :
    LeModSmall κ f g ↔ #{α : κ.ord.ToType | g α < f α} < κ := Iff.rfl

/-- Cofinal dominance (`f ≤_κ^κ g`): `#{α | f α ≤ g α} = κ`. -/
def LeFreqLarge (κ : Cardinal.{u}) (f g : κ.ord.ToType → κ.ord.ToType) : Prop :=
  #{α : κ.ord.ToType | f α ≤ g α} = κ

theorem leFreqLarge_def (κ : Cardinal.{u}) (f g : κ.ord.ToType → κ.ord.ToType) :
    LeFreqLarge κ f g = (#{α : κ.ord.ToType | f α ≤ g α} = κ) := rfl

@[simp, grind =] theorem leFreqLarge_iff {f g : κ.ord.ToType → κ.ord.ToType} :
    LeFreqLarge κ f g ↔ #{α : κ.ord.ToType | f α ≤ g α} = κ := Iff.rfl

/-- Almost-inclusion modulo `< κ` (`a ⊆_κ^* b`): `#(a \ b) < κ`. -/
def SubsetModSmall (κ : Cardinal.{u}) (a b : Set κ.ord.ToType) : Prop :=
  #((a \ b : Set κ.ord.ToType)) < κ

theorem subsetModSmall_def (κ : Cardinal.{u}) (a b : Set κ.ord.ToType) :
    SubsetModSmall κ a b = (#((a \ b : Set κ.ord.ToType)) < κ) := rfl

@[simp, grind =] theorem subsetModSmall_iff {a b : Set κ.ord.ToType} :
    SubsetModSmall κ a b ↔ #((a \ b : Set κ.ord.ToType)) < κ := Iff.rfl

/-- For regular `κ`, `LeModSmall κ f g` holds iff `f α ≤ g α` on a final segment `[α₀, ∞)`. -/
theorem leModSmall_iff_exists_forall_le (hκ : κ.IsRegular) {f g : κ.ord.ToType → κ.ord.ToType} :
    LeModSmall κ f g ↔ ∃ α₀ : κ.ord.ToType, ∀ α, α₀ ≤ α → f α ≤ g α := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  rw [leModSmall_iff, ← bddAbove_iff_mk_lt_of_isRegular hκ]
  refine ⟨fun ⟨ξ, hξ⟩ ↦ ?_, fun ⟨α₀, hα₀⟩ ↦ ⟨α₀, fun α hα ↦ ?_⟩⟩
  · obtain ⟨α₀, hξα⟩ := exists_gt ξ
    exact ⟨α₀, fun α hα ↦ le_of_not_gt fun hlt ↦ (hξα.trans_le hα).not_ge (hξ hlt)⟩
  · by_contra! hle; exact hα.not_ge (hα₀ α hle.le)

/-- Reflexivity of `LeModSmall κ` for `0 < κ`. -/
theorem leModSmall_refl (hκ : 0 < κ) (f : κ.ord.ToType → κ.ord.ToType) : LeModSmall κ f f := by
  have hemp : {α : κ.ord.ToType | f α < f α} = ∅ := by ext α; simp
  simpa [leModSmall_iff, hemp] using hκ

/-- Transitivity of `LeModSmall κ` for infinite `κ`. -/
theorem leModSmall_trans (hκ : ℵ₀ ≤ κ) {f g h : κ.ord.ToType → κ.ord.ToType}
    (hfg : LeModSmall κ f g) (hgh : LeModSmall κ g h) : LeModSmall κ f h := by
  have hsub : {α : κ.ord.ToType | h α < f α} ⊆
      {α : κ.ord.ToType | g α < f α} ∪ {α : κ.ord.ToType | h α < g α} := fun α hlt ↦ by
    by_cases hgf : g α < f α
    · exact Or.inl hgf
    · exact Or.inr (hlt.trans_le (le_of_not_gt hgf))
  exact (mk_le_mk_of_subset hsub).trans_lt
    ((mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ hfg hgh))

/-- Pointwise inequality implies `LeModSmall κ` for `0 < κ`. -/
theorem leModSmall_of_le (hκ : 0 < κ) {f g : κ.ord.ToType → κ.ord.ToType}
    (hle : ∀ α, f α ≤ g α) : LeModSmall κ f g := by
  have hemp : {α : κ.ord.ToType | g α < f α} = ∅ := by
    ext α; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]; exact hle α
  simpa [leModSmall_iff, hemp] using hκ

/-- Negation of `LeModSmall κ f g` is equivalent to `#{α | g α < f α} = κ`. -/
theorem not_leModSmall_iff_ltFreqLarge {f g : κ.ord.ToType → κ.ord.ToType} :
    ¬ LeModSmall κ f g ↔ #{α : κ.ord.ToType | g α < f α} = κ := by
  have hle : #{α : κ.ord.ToType | g α < f α} ≤ κ := (mk_set_le _).trans_eq (mk_ord_toType κ)
  rw [leModSmall_iff]; exact ⟨fun h ↦ hle.antisymm (not_lt.mp h), fun heq h ↦ h.ne heq⟩

/-- `¬ LeModSmall κ g f` implies `LeFreqLarge κ f g`. -/
theorem leFreqLarge_of_not_leModSmall {f g : κ.ord.ToType → κ.ord.ToType}
    (h : ¬ LeModSmall κ g f) : LeFreqLarge κ f g := by
  have heq : #{α : κ.ord.ToType | f α < g α} = κ := not_leModSmall_iff_ltFreqLarge.mp h
  have hsub : {α : κ.ord.ToType | f α < g α} ⊆ {α : κ.ord.ToType | f α ≤ g α} :=
    fun _ (hlt : f _ < g _) ↦ le_of_lt hlt
  exact ((mk_set_le _).trans_eq (mk_ord_toType κ)).antisymm
    (heq.symm.trans_le (mk_le_mk_of_subset hsub))

/-- For regular `κ`, `LeFreqLarge κ f g` holds iff `{α | f α ≤ g α}` is cofinal. -/
theorem leFreqLarge_iff_isCofinal (hκ : κ.IsRegular) {f g : κ.ord.ToType → κ.ord.ToType} :
    LeFreqLarge κ f g ↔ IsCofinal {α : κ.ord.ToType | f α ≤ g α} :=
  (isCofinal_iff_mk_eq_of_isRegular hκ).symm

/-- For regular `κ`, `SubsetModSmall κ a b` iff `a ∩ Set.Ioi ξ ⊆ b` for some `ξ`. -/
theorem subsetModSmall_iff_exists_Ioi (hκ : κ.IsRegular) {a b : Set κ.ord.ToType} :
    SubsetModSmall κ a b ↔ ∃ ξ : κ.ord.ToType, a ∩ Set.Ioi ξ ⊆ b := by
  rw [subsetModSmall_iff, ← bddAbove_iff_mk_lt_of_isRegular hκ]
  refine ⟨fun ⟨ξ, hξ⟩ ↦ ⟨ξ, fun x ⟨hxa, hξx⟩ ↦ ?_⟩, fun ⟨ξ, hξ⟩ ↦ ⟨ξ, fun x hx ↦ ?_⟩⟩
  · by_contra hxb; exact hξx.not_ge (hξ ⟨hxa, hxb⟩)
  · by_contra! hlt; exact hx.2 (hξ ⟨hx.1, hlt⟩)

/-- For regular `κ`, `SubsetModSmall κ a b` iff `a \ Set.Iio ξ ⊆ b` for some `ξ`. -/
theorem subsetModSmall_iff_exists_sdiff_Iio (hκ : κ.IsRegular) {a b : Set κ.ord.ToType} :
    SubsetModSmall κ a b ↔ ∃ ξ : κ.ord.ToType, a \ Set.Iio ξ ⊆ b := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  refine ⟨fun h ↦ ?_, fun ⟨ξ, hξ⟩ ↦ ?_⟩
  · obtain ⟨ξ₀, hξ₀⟩ := (subsetModSmall_iff_exists_Ioi hκ).mp h; obtain ⟨ξ, hξ⟩ := exists_gt ξ₀
    exact ⟨ξ, fun x ⟨hxa, hx⟩ ↦ hξ₀ ⟨hxa, hξ.trans_le (not_lt.mp hx)⟩⟩
  · rw [subsetModSmall_iff]
    have hsub : a \ b ⊆ Set.Iio ξ := fun x ⟨hxa, hxb⟩ ↦ by
      by_contra hx; exact hxb (hξ ⟨hxa, hx⟩)
    exact (mk_le_mk_of_subset hsub).trans_lt (mk_Iio_lt_ord_toType ξ)

/-- Reflexivity of `SubsetModSmall κ` for `0 < κ`. -/
theorem subsetModSmall_refl (hκ : 0 < κ) (a : Set κ.ord.ToType) : SubsetModSmall κ a a := by
  simpa [subsetModSmall_iff] using hκ

/-- Transitivity of `SubsetModSmall κ` for infinite `κ`. -/
theorem subsetModSmall_trans (hκ : ℵ₀ ≤ κ) {a b c : Set κ.ord.ToType}
    (hab : SubsetModSmall κ a b) (hbc : SubsetModSmall κ b c) : SubsetModSmall κ a c := by
  have hsub : a \ c ⊆ (a \ b) ∪ (b \ c) := fun x ⟨hxa, hxc⟩ ↦ by
    by_cases hxb : x ∈ b
    · exact Or.inr ⟨hxb, hxc⟩
    · exact Or.inl ⟨hxa, hxb⟩
  exact (mk_le_mk_of_subset hsub).trans_lt ((mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt hκ (subsetModSmall_iff.mp hab) (subsetModSmall_iff.mp hbc)))

/-- Subset inclusion implies `SubsetModSmall κ` for `0 < κ`. -/
theorem subsetModSmall_of_subset (hκ : 0 < κ) {a b : Set κ.ord.ToType} (hab : a ⊆ b) :
    SubsetModSmall κ a b := by simpa [subsetModSmall_iff, Set.sdiff_eq_empty.mpr hab] using hκ

/-- A family `A` of functions on `κ.ord.ToType` is bounded modulo `< κ`. -/
def IsBoundedModSmall (κ : Cardinal.{u}) (A : Set (κ.ord.ToType → κ.ord.ToType)) : Prop :=
  ∃ b : κ.ord.ToType → κ.ord.ToType, ∀ f ∈ A, LeModSmall κ f b

theorem isBoundedModSmall_def (κ : Cardinal.{u}) (A : Set (κ.ord.ToType → κ.ord.ToType)) :
    IsBoundedModSmall κ A = (∃ b : κ.ord.ToType → κ.ord.ToType, ∀ f ∈ A, LeModSmall κ f b) := rfl

@[simp, grind =] theorem isBoundedModSmall_iff {A : Set (κ.ord.ToType → κ.ord.ToType)} :
    IsBoundedModSmall κ A ↔
      ∃ b : κ.ord.ToType → κ.ord.ToType, ∀ f ∈ A, LeModSmall κ f b := Iff.rfl

private lemma exists_strictMono_mem_of_isCofinal (hκ : κ.IsRegular)
    (C : κ.ord.ToType → Set κ.ord.ToType) (hC : ∀ α, IsCofinal (C α)) :
    ∃ g : κ.ord.ToType → κ.ord.ToType, StrictMono g ∧ ∀ α, g α ∈ C α := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  have hstep : ∀ (α : κ.ord.ToType) (ih : ∀ β < α, κ.ord.ToType),
      ∃ z ∈ C α, ∀ β (hβ : β < α), ih β hβ < z := fun α ih ↦ by
    have hS : #(Set.range (fun β : Set.Iio α ↦ ih β.val β.property)) < κ :=
      mk_range_le.trans_lt (mk_Iio_lt_ord_toType α)
    obtain ⟨u, hu⟩ := (bddAbove_iff_mk_lt_of_isRegular hκ).mpr hS
    obtain ⟨u', hu'⟩ := exists_gt u; obtain ⟨z, hzC, huz⟩ := hC α u'
    refine ⟨z, hzC, fun β hβ ↦ ?_⟩
    exact ((hu (Set.mem_range_self (⟨β, hβ⟩ : Set.Iio α))).trans_lt hu').trans_le huz
  let g : κ.ord.ToType → κ.ord.ToType := WellFoundedLT.fix fun α ih ↦ (hstep α ih).choose
  refine ⟨g, fun β α hβα ↦ ?_, fun α ↦ ?_⟩
  · rw [show g α = (hstep α (fun γ _ ↦ g γ)).choose from WellFoundedLT.fix_eq _ α]
    exact (hstep α (fun γ _ ↦ g γ)).choose_spec.2 β hβα
  · rw [show g α = (hstep α (fun γ _ ↦ g γ)).choose from WellFoundedLT.fix_eq _ α]
    exact (hstep α (fun γ _ ↦ g γ)).choose_spec.1

/-- For regular `κ`, every function `f` is bounded above by a strictly monotone `g`. -/
theorem exists_strictMono_ge (hκ : κ.IsRegular) (f : κ.ord.ToType → κ.ord.ToType) :
    ∃ g : κ.ord.ToType → κ.ord.ToType, StrictMono g ∧ ∀ α, f α ≤ g α := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  obtain ⟨g, hgmono, hgm⟩ := exists_strictMono_mem_of_isCofinal hκ (fun α ↦ Set.Ioi (f α))
    fun α ↦ IsCofinal.Ioi (f α)
  exact ⟨g, hgmono, fun α ↦ (hgm α).le⟩

/-- For regular `κ`, every function `f` is bounded on `succOrdSet κ` by a normal `g`. -/
theorem exists_isNormal_le_on_succ (hκ : κ.IsRegular) (f : κ.ord.ToType → κ.ord.ToType) :
    ∃ g : κ.ord.ToType → κ.ord.ToType, Order.IsNormal g ∧ ∀ α ∈ succOrdSet κ, f α ≤ g α := by
  classical
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  have : Nonempty κ.ord.ToType := nonempty_ord_toType_of_isRegular hκ
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot κ.ord.ToType
  obtain ⟨f', hf'mono, hf'ge⟩ := exists_strictMono_ge hκ f
  let g : κ.ord.ToType → κ.ord.ToType := fun α ↦
    if Order.IsSuccLimit α then sSup (f' '' Set.Iio α) else f' α
  have hg_le : ∀ α, g α ≤ f' α := fun α ↦ by
    dsimp only [g]; split_ifs with hlim
    · exact csSup_le (hlim.nonempty_Iio.image f') (by rintro _ ⟨_, hβ, rfl⟩; exact (hf'mono hβ).le)
    · exact le_rfl
  have hg_strict : StrictMono g := fun α β hαβ ↦ by
    by_cases hβlim : Order.IsSuccLimit β
    · simp only [g, hβlim, ↓reduceIte]
      have hbdd : BddAbove (f' '' Set.Iio β) :=
        ⟨f' β, by rintro _ ⟨_, hγ, rfl⟩; exact (hf'mono hγ).le⟩
      exact ((hg_le α).trans_lt (hf'mono (Order.lt_succ_of_not_isMax (not_isMax α)))).trans_le
        (le_csSup hbdd ⟨Order.succ α, hβlim.succ_lt hαβ, rfl⟩)
    · simp only [g, hβlim, ↓reduceIte]; exact (hg_le α).trans_lt (hf'mono hαβ)
  refine ⟨g, Order.isNormal_iff.mpr ⟨hg_strict, fun α hlim a ha ↦ ?_⟩, fun α hα ↦ ?_⟩
  · simp only [g, hlim, ↓reduceIte]; refine csSup_le (hlim.nonempty_Iio.image f') ?_
    rintro _ ⟨β, hβ, rfl⟩
    have hg_succ : g (Order.succ β) = f' (Order.succ β) := by
      simp only [g, Order.not_isSuccLimit_succ β, ↓reduceIte]
    exact (hf'mono (Order.lt_succ_of_not_isMax (not_isMax β))).le.trans
      (hg_succ ▸ ha (Order.succ β) (hlim.succ_lt hβ))
  · have hnotlim : ¬ Order.IsSuccLimit α := fun h ↦ hα h.isSuccPrelimit
    simp only [g, hnotlim, ↓reduceIte]; exact hf'ge α

/-- For regular `κ`, boundedness modulo `< κ` is witnessed by a strictly monotone bound. -/
theorem isBoundedModSmall_iff_exists_strictMono (hκ : κ.IsRegular)
    {A : Set (κ.ord.ToType → κ.ord.ToType)} :
    IsBoundedModSmall κ A ↔ ∃ b : κ.ord.ToType → κ.ord.ToType,
      StrictMono b ∧ ∀ f ∈ A, LeModSmall κ f b := by
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨b, _, hb⟩ ↦ ⟨b, hb⟩⟩
  obtain ⟨b', hb'mono, hb'ge⟩ := exists_strictMono_ge hκ b
  exact ⟨b', hb'mono, fun f hf ↦
    leModSmall_trans hκ.aleph0_le (hb f hf) (leModSmall_of_le hκ.pos hb'ge)⟩

/-- A family `A` of functions on `κ.ord.ToType` is dominating modulo `< κ`. -/
def IsDominatingModSmall (κ : Cardinal.{u}) (A : Set (κ.ord.ToType → κ.ord.ToType)) : Prop :=
  ∀ f : κ.ord.ToType → κ.ord.ToType, ∃ a ∈ A, LeModSmall κ f a

theorem isDominatingModSmall_def (κ : Cardinal.{u}) (A : Set (κ.ord.ToType → κ.ord.ToType)) :
    IsDominatingModSmall κ A =
      (∀ f : κ.ord.ToType → κ.ord.ToType, ∃ a ∈ A, LeModSmall κ f a) := rfl

@[simp, grind =] theorem isDominatingModSmall_iff {A : Set (κ.ord.ToType → κ.ord.ToType)} :
    IsDominatingModSmall κ A ↔
      ∀ f : κ.ord.ToType → κ.ord.ToType, ∃ a ∈ A, LeModSmall κ f a := Iff.rfl

/-- For regular `κ`, a family is dominating modulo `< κ` iff it dominates every strictly monotone
function modulo `< κ`. -/
theorem isDominatingModSmall_iff_forall_strictMono (hκ : κ.IsRegular)
    {A : Set (κ.ord.ToType → κ.ord.ToType)} :
    IsDominatingModSmall κ A ↔ ∀ f : κ.ord.ToType → κ.ord.ToType,
      StrictMono f → ∃ a ∈ A, LeModSmall κ f a := by
  refine ⟨fun h f _ ↦ h f, fun h f ↦ ?_⟩
  obtain ⟨f', hf'mono, hf'ge⟩ := exists_strictMono_ge hκ f; obtain ⟨a, haA, hfa⟩ := h f' hf'mono
  exact ⟨a, haA, leModSmall_trans hκ.aleph0_le (leModSmall_of_le hκ.pos hf'ge) hfa⟩

/-- A family `X ⊆ largeSubsets κ` is bounded modulo `< κ` via its strictly monotone
enumerations. -/
def IsBoundedLargeSubsets (κ : Cardinal.{u}) (X : Set (Set κ.ord.ToType)) : Prop :=
  X ⊆ largeSubsets κ ∧ ∃ b : κ.ord.ToType → κ.ord.ToType,
    ∀ x ∈ X, ∀ f : κ.ord.ToType → κ.ord.ToType, StrictMono f → Set.range f = x → LeModSmall κ f b

theorem isBoundedLargeSubsets_def (κ : Cardinal.{u}) (X : Set (Set κ.ord.ToType)) :
    IsBoundedLargeSubsets κ X = (X ⊆ largeSubsets κ ∧ ∃ b : κ.ord.ToType → κ.ord.ToType,
      ∀ x ∈ X, ∀ f : κ.ord.ToType → κ.ord.ToType,
        StrictMono f → Set.range f = x → LeModSmall κ f b) := rfl

@[simp, grind =] theorem isBoundedLargeSubsets_iff {X : Set (Set κ.ord.ToType)} :
    IsBoundedLargeSubsets κ X ↔ X ⊆ largeSubsets κ ∧ ∃ b : κ.ord.ToType → κ.ord.ToType,
      ∀ x ∈ X, ∀ f : κ.ord.ToType → κ.ord.ToType,
        StrictMono f → Set.range f = x → LeModSmall κ f b := Iff.rfl

/-- A family `X ⊆ largeSubsets κ` is dominating modulo `< κ` via its strictly monotone
enumerations. -/
def IsDominatingLargeSubsets (κ : Cardinal.{u}) (X : Set (Set κ.ord.ToType)) : Prop :=
  X ⊆ largeSubsets κ ∧ ∀ f : κ.ord.ToType → κ.ord.ToType,
    ∃ x ∈ X, ∀ g : κ.ord.ToType → κ.ord.ToType, StrictMono g → Set.range g = x → LeModSmall κ f g

theorem isDominatingLargeSubsets_def (κ : Cardinal.{u}) (X : Set (Set κ.ord.ToType)) :
    IsDominatingLargeSubsets κ X = (X ⊆ largeSubsets κ ∧ ∀ f : κ.ord.ToType → κ.ord.ToType,
      ∃ x ∈ X, ∀ g : κ.ord.ToType → κ.ord.ToType,
        StrictMono g → Set.range g = x → LeModSmall κ f g) := rfl

@[simp, grind =] theorem isDominatingLargeSubsets_iff {X : Set (Set κ.ord.ToType)} :
    IsDominatingLargeSubsets κ X ↔ X ⊆ largeSubsets κ ∧ ∀ f : κ.ord.ToType → κ.ord.ToType,
      ∃ x ∈ X, ∀ g : κ.ord.ToType → κ.ord.ToType,
        StrictMono g → Set.range g = x → LeModSmall κ f g := Iff.rfl

/-- Equivalence between `IsBoundedLargeSubsets κ X` and `IsBoundedModSmall κ` on enumerations. -/
theorem isBoundedLarge_iff {X : Set (Set κ.ord.ToType)} :
    IsBoundedLargeSubsets κ X ↔
      X ⊆ largeSubsets κ ∧ IsBoundedModSmall κ {f ∈ strictMonoFuns κ | Set.range f ∈ X} :=
  ⟨fun ⟨hX, b, hb⟩ ↦ ⟨hX, b, fun f ⟨hf, hrf⟩ ↦ hb _ hrf f hf rfl⟩,
   fun ⟨hX, b, hb⟩ ↦ ⟨hX, b, fun _ hx f hf hrf ↦ hb f ⟨hf, hrf.symm ▸ hx⟩⟩⟩

/-- Equivalence between `IsDominatingLargeSubsets κ X` and `IsDominatingModSmall κ` on
enumerations when `κ` is regular. -/
theorem isDominatingLarge_iff (hκ : κ.IsRegular) {X : Set (Set κ.ord.ToType)} :
    IsDominatingLargeSubsets κ X ↔
      X ⊆ largeSubsets κ ∧ IsDominatingModSmall κ {f ∈ strictMonoFuns κ | Set.range f ∈ X} := by
  refine ⟨fun ⟨hX, hdom⟩ ↦ ⟨hX, fun f ↦ ?_⟩, fun ⟨hX, hdom⟩ ↦ ⟨hX, fun f ↦ ?_⟩⟩
  · obtain ⟨x, hxX, hxg⟩ := hdom f; have hx := hX hxX
    exact ⟨enumLarge hκ hx, ⟨strictMono_enumLarge hκ hx, by rwa [range_enumLarge hκ hx]⟩,
      hxg _ (strictMono_enumLarge hκ hx) (range_enumLarge hκ hx)⟩
  · obtain ⟨g, ⟨hgmono, hrg⟩, hfg⟩ := hdom f
    exact ⟨Set.range g, hrg, fun _ hg'mono hrg' ↦
      (StrictMono.range_inj_of_wellFoundedLT hg'mono hgmono).mp hrg' ▸ hfg⟩

private lemma preimage_range_strictMono {A : Set (κ.ord.ToType → κ.ord.ToType)}
    (hA : A ⊆ strictMonoFuns κ) :
    (Set.range '' A ⊆ largeSubsets κ) ∧
      {f ∈ strictMonoFuns κ | Set.range f ∈ Set.range '' A} = A := by
  refine ⟨by rintro _ ⟨f, hf, rfl⟩; exact range_mem_largeSubsets_of_strictMono (hA hf), ?_⟩
  ext f; refine ⟨fun ⟨hf, _, hgA, hrg⟩ ↦ ?_, fun hfA ↦ ⟨hA hfA, f, hfA, rfl⟩⟩
  rwa [(StrictMono.range_inj_of_wellFoundedLT (hA hgA) hf).mp hrg] at hgA

/-- Transfer of `IsBoundedLargeSubsets` along `Set.range` for strictly monotone functions. -/
theorem isBoundedLargeSubsets_range_iff {A : Set (κ.ord.ToType → κ.ord.ToType)}
    (hA : A ⊆ strictMonoFuns κ) :
    IsBoundedLargeSubsets κ (Set.range '' A) ↔ IsBoundedModSmall κ A := by
  rw [isBoundedLarge_iff, (preimage_range_strictMono hA).2]
  exact and_iff_right (preimage_range_strictMono hA).1

/-- Transfer of `IsDominatingLargeSubsets` along `Set.range` for strictly monotone functions. -/
theorem isDominatingLargeSubsets_range_iff (hκ : κ.IsRegular)
    {A : Set (κ.ord.ToType → κ.ord.ToType)} (hA : A ⊆ strictMonoFuns κ) :
    IsDominatingLargeSubsets κ (Set.range '' A) ↔ IsDominatingModSmall κ A := by
  rw [isDominatingLarge_iff hκ, (preimage_range_strictMono hA).2]
  exact and_iff_right (preimage_range_strictMono hA).1

/-- A family `A ⊆ largeSubsets κ` is `κ`-centered if every nonempty `< κ`-subfamily has
intersection of cardinality `κ`. -/
def IsKappaCentered (κ : Cardinal.{u}) (A : Set (Set κ.ord.ToType)) : Prop :=
  A ⊆ largeSubsets κ ∧ ∀ B ⊆ A, B.Nonempty → #B < κ → #(⋂₀ B) = κ

theorem isKappaCentered_def (κ : Cardinal.{u}) (A : Set (Set κ.ord.ToType)) :
    IsKappaCentered κ A = (A ⊆ largeSubsets κ ∧ ∀ B ⊆ A, B.Nonempty → #B < κ → #(⋂₀ B) = κ) := rfl

@[simp, grind =] theorem isKappaCentered_iff {A : Set (Set κ.ord.ToType)} :
    IsKappaCentered κ A ↔
      A ⊆ largeSubsets κ ∧ ∀ B ⊆ A, B.Nonempty → #B < κ → #(⋂₀ B) = κ := Iff.rfl

/-- For uncountable regular `κ`, every family of club sets is `κ`-centered. -/
theorem isKappaCentered_of_forall_isClub (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ)
    {A : Set (Set κ.ord.ToType)} (hA : ∀ a ∈ A, IsClub a) : IsKappaCentered κ A :=
  ⟨fun a ha ↦ (isCofinal_iff_mk_eq_of_isRegular hκ).mp (hA a ha).isCofinal,
   fun _ hBA _ hB ↦ (isCofinal_iff_mk_eq_of_isRegular hκ).mp
    (isClub_sInter_of_isRegular hκ hκ0 hB fun c hc ↦ hA c (hBA hc)).isCofinal⟩

/-- `b` is a `κ`-pseudointersection of `A`. -/
def IsKappaPseudoIntersection (κ : Cardinal.{u}) (b : Set κ.ord.ToType)
    (A : Set (Set κ.ord.ToType)) : Prop :=
  b ∈ largeSubsets κ ∧ ∀ a ∈ A, SubsetModSmall κ b a

theorem isKappaPseudoIntersection_def (κ : Cardinal.{u}) (b : Set κ.ord.ToType)
    (A : Set (Set κ.ord.ToType)) :
    IsKappaPseudoIntersection κ b A = (b ∈ largeSubsets κ ∧ ∀ a ∈ A, SubsetModSmall κ b a) := rfl

@[simp, grind =] theorem isKappaPseudoIntersection_iff {b : Set κ.ord.ToType}
    {A : Set (Set κ.ord.ToType)} :
    IsKappaPseudoIntersection κ b A ↔
      b ∈ largeSubsets κ ∧ ∀ a ∈ A, SubsetModSmall κ b a := Iff.rfl

/-- A family `A` has a `κ`-pseudointersection. -/
def HasKappaPseudoIntersection (κ : Cardinal.{u}) (A : Set (Set κ.ord.ToType)) : Prop :=
  ∃ b : Set κ.ord.ToType, IsKappaPseudoIntersection κ b A

theorem hasKappaPseudoIntersection_def (κ : Cardinal.{u}) (A : Set (Set κ.ord.ToType)) :
    HasKappaPseudoIntersection κ A =
      (∃ b : Set κ.ord.ToType, IsKappaPseudoIntersection κ b A) := rfl

@[simp, grind =] theorem hasKappaPseudoIntersection_iff {A : Set (Set κ.ord.ToType)} :
    HasKappaPseudoIntersection κ A ↔
      ∃ b : Set κ.ord.ToType, IsKappaPseudoIntersection κ b A := Iff.rfl

/-- If `a` is a club in `κ.ord.ToType` for regular `κ` and `b ⊆_κ^* a`, then
`Order.dirSupClosure b ⊆_κ^* a`. -/
theorem subsetModSmall_dirSupClosure_of_isClub (hκ : κ.IsRegular) {a b : Set κ.ord.ToType}
    (ha : IsClub a) (hb : SubsetModSmall κ b a) : SubsetModSmall κ (Order.dirSupClosure b) a := by
  obtain ⟨ξ, hξ⟩ := (subsetModSmall_iff_exists_Ioi hκ).mp hb
  refine (subsetModSmall_iff_exists_Ioi hκ).mpr ⟨ξ, fun x ⟨hxcl, hξx⟩ ↦ ?_⟩
  rw [Order.mem_dirSupClosure_iff] at hxcl; obtain ⟨s, hsb, _, hslub⟩ := hxcl
  have hs'ne : (s ∩ Set.Ioi ξ).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    refine hξx.not_ge (hslub.2 fun y hy ↦ by
      by_contra! hgt; have hm : y ∈ s ∩ Set.Ioi ξ := ⟨hy, hgt⟩; rwa [hemp] at hm)
  have hs'lub : IsLUB (s ∩ Set.Ioi ξ) x :=
    ⟨by rintro _ ⟨hys, _⟩; exact hslub.1 hys, fun u hu ↦ hslub.2 fun y hy ↦ by
      obtain ⟨y₀, hy₀⟩ := hs'ne; have hξu : ξ ≤ u := hy₀.2.le.trans (hu hy₀)
      by_cases hyξ : y ≤ ξ
      · exact hyξ.trans hξu
      · exact hu ⟨hy, lt_of_not_ge hyξ⟩⟩
  exact ha.isLUB_mem (by rintro _ ⟨hys, hyξ⟩; exact hξ ⟨hsb hys, hyξ⟩) hs'ne hs'lub

/-- If `A` is a family of clubs for regular `κ` and `b` is a `κ`-pseudointersection of `A`, then
`Order.dirSupClosure b` is a club and a `κ`-pseudointersection of `A`. -/
theorem isKappaPseudoIntersection_dirSupClosure (hκ : κ.IsRegular) {A : Set (Set κ.ord.ToType)}
    (hA : ∀ a ∈ A, IsClub a) {b : Set κ.ord.ToType} (hb : IsKappaPseudoIntersection κ b A) :
    IsClub (Order.dirSupClosure b) ∧ IsKappaPseudoIntersection κ (Order.dirSupClosure b) A := by
  have hclub : IsClub (Order.dirSupClosure b) :=
    ((isCofinal_iff_mk_eq_of_isRegular hκ).mpr hb.1).isClub_dirSupClosure
  exact ⟨hclub, (isCofinal_iff_mk_eq_of_isRegular hκ).mp hclub.isCofinal,
    fun a ha ↦ subsetModSmall_dirSupClosure_of_isClub hκ (hA a ha) (hb.2 a ha)⟩

end DominanceAndCenteredness

/-! ### 4. Positive and negative benchmark witnesses at `ℵ₀` -/

section Witnesses

/-- Positive witness: `∅ ∈ smallSubsets ℵ₀`. -/
theorem empty_mem_smallSubsets_aleph0 :
    (∅ : Set (ℵ₀ : Cardinal.{u}).ord.ToType) ∈ smallSubsets (ℵ₀ : Cardinal.{u}) := by
  simp only [mem_smallSubsets_iff, Cardinal.mk_eq_zero, aleph0_pos]

/-- Positive witness: every singleton belongs to `smallSubsets ℵ₀`. -/
theorem singleton_mem_smallSubsets_aleph0 (α : (ℵ₀ : Cardinal.{u}).ord.ToType) :
    ({α} : Set (ℵ₀ : Cardinal.{u}).ord.ToType) ∈ smallSubsets (ℵ₀ : Cardinal.{u}) := by
  simp only [mem_smallSubsets_iff, mk_singleton, one_lt_aleph0]

/-- Negative witness: `Set.univ ∉ smallSubsets ℵ₀`. -/
theorem univ_notMem_smallSubsets_aleph0 :
    (Set.univ : Set (ℵ₀ : Cardinal.{u}).ord.ToType) ∉ smallSubsets (ℵ₀ : Cardinal.{u}) := by
  simp only [mem_smallSubsets_iff, mk_univ, mk_ord_toType, lt_self_iff_false, not_false_eq_true]

/-- Positive witness: `Set.univ ∈ largeSubsets ℵ₀`. -/
theorem univ_mem_largeSubsets_aleph0 :
    (Set.univ : Set (ℵ₀ : Cardinal.{u}).ord.ToType) ∈ largeSubsets (ℵ₀ : Cardinal.{u}) := by
  simp only [mem_largeSubsets_iff, mk_univ, mk_ord_toType]

/-- Negative witness: `∅ ∉ largeSubsets ℵ₀`. -/
theorem empty_notMem_largeSubsets_aleph0 :
    (∅ : Set (ℵ₀ : Cardinal.{u}).ord.ToType) ∉ largeSubsets (ℵ₀ : Cardinal.{u}) := by
  simp only [mem_largeSubsets_iff, Cardinal.mk_eq_zero, aleph0_ne_zero.symm, not_false_eq_true]

/-- Positive witness: `LeModSmall ℵ₀ id id`. -/
theorem leModSmall_id_id_aleph0 : LeModSmall (ℵ₀ : Cardinal.{u}) id id :=
  leModSmall_refl aleph0_pos id

/-- Negative witness: `¬ LeModSmall ℵ₀ Order.succ id`. -/
theorem not_leModSmall_succ_id_aleph0 : ¬ LeModSmall (ℵ₀ : Cardinal.{u}) Order.succ id := by
  have : NoMaxOrder (ℵ₀ : Cardinal.{u}).ord.ToType := noMaxOrder_ord_toType isRegular_aleph0
  have huniv : {α : (ℵ₀ : Cardinal.{u}).ord.ToType | id α < Order.succ α} = Set.univ := by
    ext α; simp only [Set.mem_ofPred_eq, id_eq, Set.mem_univ, iff_true]
    exact Order.lt_succ_of_not_isMax (not_isMax α)
  rw [leModSmall_iff, huniv, mk_univ, mk_ord_toType]; exact lt_irrefl ℵ₀

/-- Positive witness: `{Set.univ}` is `ℵ₀`-centered on `(ℵ₀).ord.ToType`. -/
theorem isKappaCentered_singleton_univ_aleph0 :
    IsKappaCentered (ℵ₀ : Cardinal.{u}) {(Set.univ : Set (ℵ₀ : Cardinal.{u}).ord.ToType)} := by
  refine ⟨fun x hx ↦ (Set.mem_singleton_iff.mp hx) ▸ univ_mem_largeSubsets_aleph0,
    fun B hB ⟨x, hxB⟩ _ ↦ ?_⟩
  have hxeq : x = Set.univ := Set.mem_singleton_iff.mp (hB hxB)
  have hB_eq : B = {Set.univ} :=
    Set.Subset.antisymm hB fun y hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hxeq ▸ hxB
  rw [hB_eq, Set.sInter_singleton, mk_univ, mk_ord_toType]

/-- Negative witness: `{∅}` is not `ℵ₀`-centered on `(ℵ₀).ord.ToType`. -/
theorem not_isKappaCentered_singleton_empty_aleph0 :
    ¬ IsKappaCentered (ℵ₀ : Cardinal.{u}) {(∅ : Set (ℵ₀ : Cardinal.{u}).ord.ToType)} :=
  fun h ↦ empty_notMem_largeSubsets_aleph0 (h.1 (Set.mem_singleton ∅))

end Witnesses

end Cardinal
