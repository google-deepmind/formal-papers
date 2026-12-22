module

public import PaperLib.Logic.Propositional.BasicLogic.TAlgebra

/-!
# Deductive Filters, Filter Congruences, and Quotient BL-Algebras

This module develops the theory of filters, deductive (implicative) filters, proper filters,
deductive homomorphism kernels, filter congruences, and quotient algebras for Hájek's Basic Logic
(`BLAlgebra`). We prove the equivalence between order-multiplicative filters and modus-ponens
deductive filters, establish lattice and residuation closure rules, construct the canonical
`BLAlgebra` structure on the quotient `BLAlgebra.FilterQuotient F hF`, characterize nontriviality
of quotients via proper filters and injectivity of `BLHom`s via singleton deductive kernels,
prove the universal quotient property (`BLAlgebra.FilterQuotient.homEquiv` and
`BLAlgebra.FilterQuotient.injective_lift_iff`), and instantiate the proper upper half-interval
filter `[1/2, 1]` on the Gödel `t`-algebra `TAlgebra TNorm.godel` to witness non-vacuity and
non-tautology across `[Nontrivial]` carriers.

## Main declarations

- `PaperLib.BLAlgebra.IsFilter`, `PaperLib.BLAlgebra.IsDeductiveFilter`,
  `PaperLib.BLAlgebra.IsProperFilter`: predicates for filters, modus-ponens deductive filters, and
  proper filters (`0 ∉ F`) of a `BLAlgebra`.
- `PaperLib.BLAlgebra.isFilter_iff_isDeductiveFilter`: equivalence of filters and deductive filters.
- `PaperLib.BLAlgebra.filterCongruence`, `PaperLib.BLAlgebra.filterSetoid`: bilateral residuation
  congruence `a ↠ b ∈ F ∧ b ↠ a ∈ F` and its `Setoid` for any filter `F`.
- `PaperLib.BLAlgebra.FilterQuotient`, `PaperLib.BLAlgebra.FilterQuotient.instBLAlgebra`,
  `PaperLib.BLAlgebra.FilterQuotient.mkHom`: quotient `BLAlgebra` modulo `filterSetoid F hF` and
  its canonical quotient projection homomorphism.
- `PaperLib.BLHom.kerFilter`, `PaperLib.BLHom.preimage_isFilter`,
  `PaperLib.BLHom.injective_iff_kerFilter_eq_singleton_one`: deductive kernel `{a | f a = 1}`,
  filter preimages, and kernel criterion for injectivity.
- `PaperLib.BLAlgebra.FilterQuotient.lift`, `PaperLib.BLAlgebra.FilterQuotient.homEquiv`,
  `PaperLib.BLAlgebra.FilterQuotient.injective_lift_iff`: universal quotient property of
  `FilterQuotient` and kernel characterization of injective descended homomorphisms.
- `PaperLib.BLAlgebra.godelUpperHalfFilter`,
  `PaperLib.BLAlgebra.isProperFilter_godelUpperHalfFilter`: proper upper half-interval filter
  `[1/2, 1]` in `TAlgebra TNorm.godel` and `[Nontrivial]` witnesses.
-/

public section

namespace PaperLib

section FiltersAndQuotients

namespace BLAlgebra

section FilterPredicates

variable {L : Type*} [BLAlgebra L]

/-- A subset `F` of a BL-algebra `L` is a filter if `1 ∈ F`, `F` is closed under monoid
multiplication (`a ∈ F → b ∈ F → a * b ∈ F`), and `F` is upward closed
(`a ∈ F → a ≤ b → b ∈ F`). -/
@[expose]
def IsFilter (F : Set L) : Prop :=
  (1 : L) ∈ F ∧ (∀ ⦃a b : L⦄, a ∈ F → b ∈ F → a * b ∈ F) ∧ ∀ ⦃a b : L⦄, a ∈ F → a ≤ b → b ∈ F

/-- Unfolding characterization of `BLAlgebra.IsFilter` via `1 ∈ F`, multiplicative closure, and
upward closure. -/
@[grind =]
lemma isFilter_iff {F : Set L} :
    IsFilter F ↔ (1 : L) ∈ F ∧ (∀ ⦃a b : L⦄, a ∈ F → b ∈ F → a * b ∈ F) ∧
      ∀ ⦃a b : L⦄, a ∈ F → a ≤ b → b ∈ F := Iff.rfl

/-- Every filter of a BL-algebra contains `1`. -/
lemma IsFilter.one_mem {F : Set L} (hF : IsFilter F) : (1 : L) ∈ F := hF.1

/-- Every filter of a BL-algebra is closed under monoid multiplication `*`. -/
lemma IsFilter.mul_mem {F : Set L} (hF : IsFilter F) {a b : L} (ha : a ∈ F) (hb : b ∈ F) :
    a * b ∈ F := hF.2.1 ha hb

/-- Every filter of a BL-algebra is upward closed with respect to `≤`. -/
lemma IsFilter.mem_of_le {F : Set L} (hF : IsFilter F) {a b : L} (ha : a ∈ F) (hab : a ≤ b) :
    b ∈ F := hF.2.2 ha hab

/-- Modus ponens closure for any filter `F` of a BL-algebra: if `a ∈ F` and `a ↠ b ∈ F`, then
`b ∈ F`. -/
lemma IsFilter.mp {F : Set L} (hF : IsFilter F) {a b : L} (ha : a ∈ F) (hab : a ↠ b ∈ F) :
    b ∈ F := hF.mem_of_le (hF.mul_mem ha hab) (mul_resid_le a b)

/-- A subset `F` of a BL-algebra `L` is a deductive (or implicative) filter if `1 ∈ F` and `F` is
closed under modus ponens (`a ∈ F → a ↠ b ∈ F → b ∈ F`). -/
@[expose]
def IsDeductiveFilter (F : Set L) : Prop :=
  (1 : L) ∈ F ∧ ∀ ⦃a b : L⦄, a ∈ F → a ↠ b ∈ F → b ∈ F

/-- Unfolding characterization of `BLAlgebra.IsDeductiveFilter` via `1 ∈ F` and modus ponens. -/
@[grind =]
lemma isDeductiveFilter_iff {F : Set L} :
    IsDeductiveFilter F ↔ (1 : L) ∈ F ∧ ∀ ⦃a b : L⦄, a ∈ F → a ↠ b ∈ F → b ∈ F := Iff.rfl

/-- Every deductive filter of a BL-algebra contains `1`. -/
lemma IsDeductiveFilter.one_mem {F : Set L} (hF : IsDeductiveFilter F) : (1 : L) ∈ F := hF.1

/-- Modus ponens closure for any deductive filter: if `a ∈ F` and `a ↠ b ∈ F`, then `b ∈ F`. -/
lemma IsDeductiveFilter.mp {F : Set L} (hF : IsDeductiveFilter F) {a b : L} (ha : a ∈ F)
    (hab : a ↠ b ∈ F) : b ∈ F := hF.2 ha hab

/-- A subset `F` of a BL-algebra `L` is a filter if and only if it is a deductive filter. -/
theorem isFilter_iff_isDeductiveFilter {F : Set L} : IsFilter F ↔ IsDeductiveFilter F := by
  refine ⟨fun hF ↦ ⟨hF.one_mem, fun _ _ ha hab ↦ hF.mp ha hab⟩, fun ⟨h1, hmp⟩ ↦ ⟨h1, ?_, ?_⟩⟩
  · intro a b ha hb
    have hup : ∀ ⦃x y : L⦄, x ∈ F → x ≤ y → y ∈ F := fun x y hx hxy ↦
      hmp hx ((le_iff_resid_eq_one.mp hxy).symm ▸ h1)
    exact hmp ha (hup hb (le_resid_mul' b a))
  · exact fun _ _ ha hab ↦ hmp ha ((le_iff_resid_eq_one.mp hab).symm ▸ h1)

/-- Every filter of a BL-algebra is closed under lattice meet: `a ∈ F → b ∈ F → a ⊓ b ∈ F`. -/
theorem IsFilter.inf_mem {F : Set L} (hF : IsFilter F) {a b : L} (ha : a ∈ F) (hb : b ∈ F) :
    a ⊓ b ∈ F := hF.mem_of_le (hF.mul_mem ha hb) (mul_le_inf a b)

/-- Every filter of a BL-algebra is closed under left lattice join: `a ∈ F → a ⊔ b ∈ F`. -/
theorem IsFilter.sup_mem_left {F : Set L} (hF : IsFilter F) {a : L} (ha : a ∈ F) (b : L) :
    a ⊔ b ∈ F := hF.mem_of_le ha le_sup_left

/-- Every filter of a BL-algebra is closed under right lattice join: `b ∈ F → a ⊔ b ∈ F`. -/
theorem IsFilter.sup_mem_right {F : Set L} (hF : IsFilter F) (a : L) {b : L} (hb : b ∈ F) :
    a ⊔ b ∈ F := hF.mem_of_le hb le_sup_right

/-- In a filter `F` of a BL-algebra, if `a ∈ F`, then `b ↠ a ∈ F` for every `b ∈ L`. -/
theorem IsFilter.resid_mem_of_mem {F : Set L} (hF : IsFilter F) {a : L} (ha : a ∈ F) (b : L) :
    b ↠ a ∈ F := hF.mem_of_le ha (le_resid a b)

/-- Internal syllogism closure for a filter `F`: if `a ↠ b ∈ F` and `b ↠ c ∈ F`, then
`a ↠ c ∈ F`. -/
theorem IsFilter.resid_trans {F : Set L} (hF : IsFilter F) {a b c : L}
    (hab : a ↠ b ∈ F) (hbc : b ↠ c ∈ F) : a ↠ c ∈ F :=
  hF.mem_of_le (hF.mul_mem hab hbc) (resid_mul_resid_le a b c)

/-- A subset `F` of a BL-algebra `L` is a proper filter if `F` is a filter and `0 ∉ F`. -/
@[expose]
def IsProperFilter (F : Set L) : Prop := IsFilter F ∧ (0 : L) ∉ F

/-- Unfolding characterization of `BLAlgebra.IsProperFilter` via `IsFilter F` and `0 ∉ F`. -/
@[simp, grind =]
lemma isProperFilter_iff {F : Set L} : IsProperFilter F ↔ IsFilter F ∧ (0 : L) ∉ F := Iff.rfl

/-- Every proper filter of a BL-algebra is a filter. -/
lemma IsProperFilter.isFilter {F : Set L} (hF : IsProperFilter F) : IsFilter F := hF.1

/-- Every proper filter of a BL-algebra excludes `0`. -/
lemma IsProperFilter.zero_notMem {F : Set L} (hF : IsProperFilter F) : (0 : L) ∉ F := hF.2

/-- A filter `F` of a BL-algebra `L` is proper if and only if `F ≠ Set.univ`. -/
theorem IsFilter.isProperFilter_iff_ne_univ {F : Set L} (hF : IsFilter F) :
    IsProperFilter F ↔ F ≠ Set.univ := by
  rw [isProperFilter_iff, and_iff_right hF]
  exact ⟨fun h0 huniv ↦ h0 (huniv ▸ Set.mem_univ 0), fun hne h0 ↦
    hne (Set.eq_univ_of_forall fun a ↦ hF.mem_of_le h0 (zero_le a))⟩

/-- For every BL-algebra `L`, the singleton `{1}` is a filter of `L`. -/
theorem isFilter_singleton_one : IsFilter ({1} : Set L) :=
  ⟨Set.mem_singleton 1,
    fun _ _ ha hb ↦ by rcases ha with rfl; rcases hb with rfl; rw [one_mul]; exact rfl,
    fun _ _ ha hab ↦ by rcases ha with rfl; rw [one_le_iff.mp hab]; exact rfl⟩

/-- For every BL-algebra `L`, the whole carrier `Set.univ` is a filter of `L`. -/
theorem isFilter_univ : IsFilter (Set.univ : Set L) :=
  ⟨Set.mem_univ 1, fun _ _ _ _ ↦ Set.mem_univ _, fun _ _ _ _ ↦ Set.mem_univ _⟩

/-- For every BL-algebra `L`, the empty set `∅` is not a filter of `L`. -/
theorem not_isFilter_empty : ¬ IsFilter (∅ : Set L) := fun h ↦ h.one_mem

/-- In any nontrivial BL-algebra `L`, the singleton `{1}` is a proper filter of `L`. -/
theorem isProperFilter_singleton_one [Nontrivial L] : IsProperFilter ({1} : Set L) :=
  ⟨isFilter_singleton_one, fun h0 ↦ zero_ne_one_of_nontrivial (Set.mem_singleton_iff.mp h0)⟩

/-- In any nontrivial BL-algebra `L`, the singleton `{0}` is not a filter of `L`. -/
theorem not_isFilter_singleton_zero [Nontrivial L] : ¬ IsFilter ({(0 : L)} : Set L) :=
  fun h ↦ zero_ne_one_of_nontrivial (Set.mem_singleton_iff.mp h.one_mem).symm

/-- For every BL-algebra `L`, the whole carrier `Set.univ` is not a proper filter of `L`. -/
theorem not_isProperFilter_univ : ¬ IsProperFilter (Set.univ : Set L) :=
  fun h ↦ h.zero_notMem (Set.mem_univ 0)

end FilterPredicates

section CongruenceAndQuotient

variable {L : Type*} [BLAlgebra L]

/-- The filter congruence relation `a ~_F b` on a BL-algebra `L` induced by a subset `F ⊆ L`,
defined by `a ↠ b ∈ F ∧ b ↠ a ∈ F`. -/
@[expose]
def filterCongruence (F : Set L) (a b : L) : Prop := a ↠ b ∈ F ∧ b ↠ a ∈ F

/-- Unfolding characterization of `BLAlgebra.filterCongruence` via `a ↠ b ∈ F` and `b ↠ a ∈ F`. -/
@[simp, grind =]
lemma filterCongruence_iff {F : Set L} {a b : L} :
    filterCongruence F a b ↔ a ↠ b ∈ F ∧ b ↠ a ∈ F := Iff.rfl

/-- Equivalence relation (`Setoid`) on `L` induced by `BLAlgebra.filterCongruence` for a filter
`F ⊆ L`. -/
@[expose]
def filterSetoid (F : Set L) (hF : IsFilter F) : Setoid L where
  r := filterCongruence F
  iseqv := {
    refl a := ⟨by rw [resid_self a]; exact hF.one_mem, by rw [resid_self a]; exact hF.one_mem⟩
    symm h := ⟨h.2, h.1⟩
    trans h₁ h₂ := ⟨hF.resid_trans h₁.1 h₂.1, hF.resid_trans h₂.2 h₁.2⟩
  }

/-- The underlying relation of `BLAlgebra.filterSetoid F hF` is `BLAlgebra.filterCongruence F`. -/
lemma filterSetoid_def (F : Set L) (hF : IsFilter F) :
    (filterSetoid F hF).r = filterCongruence F := rfl

/-- Membership in a filter `F` is invariant under `BLAlgebra.filterCongruence F`. -/
theorem IsFilter.mem_iff_of_filterCongruence {F : Set L} (hF : IsFilter F) {a b : L}
    (hab : filterCongruence F a b) : a ∈ F ↔ b ∈ F :=
  ⟨fun ha ↦ hF.mp ha hab.1, fun hb ↦ hF.mp hb hab.2⟩

/-- For any filter `F` of `L`, `filterCongruence F a 1` holds if and only if `a ∈ F`. -/
theorem IsFilter.filterCongruence_one_iff {F : Set L} (hF : IsFilter F) (a : L) :
    filterCongruence F a 1 ↔ a ∈ F := by
  rw [filterCongruence_iff, resid_one, one_resid, and_iff_right hF.one_mem]

/-- For any filter `F` of `L`, `BLAlgebra.filterCongruence F` respects monoid multiplication `*`. -/
theorem IsFilter.filterCongruence_mul {F : Set L} (hF : IsFilter F) {a₁ a₂ b₁ b₂ : L}
    (ha : filterCongruence F a₁ a₂) (hb : filterCongruence F b₁ b₂) :
    filterCongruence F (a₁ * b₁) (a₂ * b₂) :=
  ⟨hF.mem_of_le (hF.mul_mem ha.1 hb.1) (resid_mul_resid_le_mul_resid_mul a₁ a₂ b₁ b₂),
    hF.mem_of_le (hF.mul_mem ha.2 hb.2) (resid_mul_resid_le_mul_resid_mul a₂ a₁ b₂ b₁)⟩

/-- For any filter `F` of `L`, `BLAlgebra.filterCongruence F` respects residuation `↠`. -/
theorem IsFilter.filterCongruence_resid {F : Set L} (hF : IsFilter F) {a₁ a₂ b₁ b₂ : L}
    (ha : filterCongruence F a₁ a₂) (hb : filterCongruence F b₁ b₂) :
    filterCongruence F (a₁ ↠ b₁) (a₂ ↠ b₂) :=
  have hstep : ∀ {x₁ x₂ y₁ y₂ : L}, x₂ ↠ x₁ ∈ F → y₁ ↠ y₂ ∈ F →
      (x₁ ↠ y₁) ↠ (x₂ ↠ y₂) ∈ F := fun hx hy ↦
    hF.resid_trans (hF.mem_of_le hx (resid_le_resid_resid _ _ _))
      (hF.mem_of_le hy ((le_resid_iff _ _ _).mpr
        ((_root_.mul_comm _ _).trans_le (resid_mul_resid_le _ _ _))))
  ⟨hstep ha.2 hb.1, hstep ha.1 hb.2⟩

/-- For any filter `F` of `L`, `BLAlgebra.filterCongruence F` respects lattice meet `⊓`. -/
theorem IsFilter.filterCongruence_inf {F : Set L} (hF : IsFilter F) {a₁ a₂ b₁ b₂ : L}
    (ha : filterCongruence F a₁ a₂) (hb : filterCongruence F b₁ b₂) :
    filterCongruence F (a₁ ⊓ b₁) (a₂ ⊓ b₂) := by
  rw [inf_eq_mul_resid a₁ b₁, inf_eq_mul_resid a₂ b₂]
  exact hF.filterCongruence_mul ha (hF.filterCongruence_resid ha hb)

/-- For any filter `F` of `L`, `BLAlgebra.filterCongruence F` respects lattice join `⊔`. -/
theorem IsFilter.filterCongruence_sup {F : Set L} (hF : IsFilter F) {a₁ a₂ b₁ b₂ : L}
    (ha : filterCongruence F a₁ a₂) (hb : filterCongruence F b₁ b₂) :
    filterCongruence F (a₁ ⊔ b₁) (a₂ ⊔ b₂) := by
  rw [sup_eq_resid_resid_inf a₁ b₁, sup_eq_resid_resid_inf a₂ b₂]
  exact hF.filterCongruence_inf (hF.filterCongruence_resid (hF.filterCongruence_resid ha hb) hb)
    (hF.filterCongruence_resid (hF.filterCongruence_resid hb ha) ha)

/-- For any filter `F` of `L`, `BLAlgebra.filterCongruence F` respects residual negation `neg`. -/
theorem IsFilter.filterCongruence_neg {F : Set L} (hF : IsFilter F) {a₁ a₂ : L}
    (ha : filterCongruence F a₁ a₂) : filterCongruence F (neg a₁) (neg a₂) := by
  rw [neg_def, neg_def]
  exact hF.filterCongruence_resid ha ((filterSetoid F hF).refl 0)

/-- Quotient carrier `L / ~_F` of a BL-algebra `L` modulo `BLAlgebra.filterSetoid F hF` for a
filter `F ⊆ L`. -/
@[expose]
def FilterQuotient (F : Set L) (hF : IsFilter F) : Type _ :=
  Quotient (filterSetoid F hF)

namespace FilterQuotient

/-- Canonical quotient map `L → FilterQuotient F hF` sending `a` to its congruence class `[a]_F`. -/
@[expose]
def mk (F : Set L) (hF : IsFilter F) (a : L) : FilterQuotient F hF :=
  Quotient.mk (filterSetoid F hF) a

/-- Definitional unfolding of `FilterQuotient.mk F hF a` as `Quotient.mk`. -/
lemma mk_def (F : Set L) (hF : IsFilter F) (a : L) :
    mk F hF a = Quotient.mk (filterSetoid F hF) a := rfl

/-- Two classes `mk F hF a` and `mk F hF b` in `FilterQuotient F hF` are equal if and only if
`filterCongruence F a b`. -/
@[simp, grind =]
lemma mk_eq_mk_iff {F : Set L} {hF : IsFilter F} {a b : L} :
    mk F hF a = mk F hF b ↔ filterCongruence F a b := Quotient.eq

/-- The canonical projection `FilterQuotient.mk F hF` is surjective. -/
theorem surjective_mk {F : Set L} {hF : IsFilter F} : Function.Surjective (mk F hF) :=
  Quotient.mk_surjective

/-- Partial order on `FilterQuotient F hF` given by `[a]_F ≤ [b]_F ↔ a ↠ b ∈ F`. -/
instance instPartialOrder {F : Set L} {hF : IsFilter F} : PartialOrder (FilterQuotient F hF) where
  le := Quotient.lift₂ (fun a b ↦ a ↠ b ∈ F) fun _ _ _ _ ha hb ↦
    propext (hF.mem_iff_of_filterCongruence (hF.filterCongruence_resid ha hb))
  le_refl q := Quotient.inductionOn q fun a ↦ hF.mem_of_le hF.one_mem (resid_self a).ge
  le_trans q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun _ _ _ ↦ hF.resid_trans
  le_antisymm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun _ _ h₁ h₂ ↦ Quotient.sound ⟨h₁, h₂⟩

/-- In `FilterQuotient F hF`, `mk F hF a ≤ mk F hF b` holds if and only if `a ↠ b ∈ F`. -/
@[simp, grind =]
lemma mk_le_mk_iff {F : Set L} {hF : IsFilter F} {a b : L} :
    mk F hF a ≤ mk F hF b ↔ a ↠ b ∈ F := Iff.rfl

/-- Lattice structure on `FilterQuotient F hF` descended from the lattice operations of `L`. -/
instance instLattice {F : Set L} {hF : IsFilter F} : Lattice (FilterQuotient F hF) where
  sup := Quotient.map₂ (· ⊔ ·) fun _ _ ha _ _ hb ↦ hF.filterCongruence_sup ha hb
  le_sup_left q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun a b ↦
    hF.mem_of_le hF.one_mem (resid_eq_one_iff.mpr (le_sup_left (a := a) (b := b))).ge
  le_sup_right q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun a b ↦
    hF.mem_of_le hF.one_mem (resid_eq_one_iff.mpr (le_sup_right (a := a) (b := b))).ge
  sup_le q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun a b c h₁ h₂ ↦
    hF.mem_of_le (hF.inf_mem h₁ h₂) (sup_resid a b c).ge
  inf := Quotient.map₂ (· ⊓ ·) fun _ _ ha _ _ hb ↦ hF.filterCongruence_inf ha hb
  inf_le_left q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun a b ↦
    hF.mem_of_le hF.one_mem (resid_eq_one_iff.mpr (inf_le_left (a := a) (b := b))).ge
  inf_le_right q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun a b ↦
    hF.mem_of_le hF.one_mem (resid_eq_one_iff.mpr (inf_le_right (a := a) (b := b))).ge
  le_inf q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun c a b h₁ h₂ ↦
    hF.mem_of_le (hF.inf_mem h₁ h₂) (resid_inf c a b).ge

/-- Bounded-order structure on `FilterQuotient F hF` with bottom `[0]_F` and top `[1]_F`. -/
instance instBoundedOrder {F : Set L} {hF : IsFilter F} : BoundedOrder (FilterQuotient F hF) where
  bot := mk F hF 0
  bot_le q := Quotient.inductionOn q fun a ↦ hF.mem_of_le hF.one_mem (zero_resid a).ge
  top := mk F hF 1
  le_top q := Quotient.inductionOn q fun a ↦ hF.mem_of_le hF.one_mem (resid_one a).ge

/-- Zero element `[0]_F` in `FilterQuotient F hF`. -/
instance instZero {F : Set L} {hF : IsFilter F} : Zero (FilterQuotient F hF) where
  zero := mk F hF 0

/-- Commutative monoid structure on `FilterQuotient F hF` descended from multiplication on `L`. -/
instance instCommMonoid {F : Set L} {hF : IsFilter F} : CommMonoid (FilterQuotient F hF) where
  mul := Quotient.map₂ (· * ·) fun _ _ ha _ _ hb ↦ hF.filterCongruence_mul ha hb
  mul_assoc q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun a b c ↦
    congrArg (mk F hF) (_root_.mul_assoc a b c)
  one := mk F hF 1
  one_mul q := Quotient.inductionOn q fun a ↦ congrArg (mk F hF) (one_mul a)
  mul_one q := Quotient.inductionOn q fun a ↦ congrArg (mk F hF) (mul_one a)
  mul_comm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun a b ↦ congrArg (mk F hF) (_root_.mul_comm a b)

/-- Canonical `BLAlgebra` structure on the filter quotient `FilterQuotient F hF`. -/
instance instBLAlgebra {F : Set L} {hF : IsFilter F} : BLAlgebra (FilterQuotient F hF) where
  zero_eq_bot := rfl
  one_eq_top := rfl
  resid := Quotient.map₂ (· ↠ ·) fun _ _ ha _ _ hb ↦ hF.filterCongruence_resid ha hb
  le_resid_iff q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun a b c ↦
    Iff.of_eq (congrArg (· ∈ F) (resid_resid_eq_mul_resid c a b))
  inf_eq_mul_resid q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun a b ↦
    congrArg (mk F hF) (inf_eq_mul_resid a b)
  resid_sup_resid q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun a b ↦
    congrArg (mk F hF) (resid_sup_resid a b)

/-- In `FilterQuotient F hF`, the lattice bottom `⊥` equals `0`. -/
@[simp]
lemma bot_eq_zero {F : Set L} {hF : IsFilter F} : (⊥ : FilterQuotient F hF) = 0 := rfl

/-- In `FilterQuotient F hF`, the lattice top `⊤` equals `1`. -/
@[simp]
lemma top_eq_one {F : Set L} {hF : IsFilter F} : (⊤ : FilterQuotient F hF) = 1 := rfl

/-- The quotient class `mk F hF 0` equals `0` in `FilterQuotient F hF`. -/
@[simp, grind =]
lemma mk_zero {F : Set L} {hF : IsFilter F} : mk F hF 0 = 0 := rfl

/-- The quotient class `mk F hF 1` equals `1` in `FilterQuotient F hF`. -/
@[simp, grind =]
lemma mk_one {F : Set L} {hF : IsFilter F} : mk F hF 1 = 1 := rfl

/-- Multiplication in `FilterQuotient F hF` is computed on representatives. -/
@[simp, grind =]
lemma mk_mul_mk {F : Set L} {hF : IsFilter F} (a b : L) :
    mk F hF a * mk F hF b = mk F hF (a * b) := rfl

/-- Residuation in `FilterQuotient F hF` is computed on representatives. -/
@[simp, grind =]
lemma mk_resid_mk {F : Set L} {hF : IsFilter F} (a b : L) :
    (mk F hF a ↠ mk F hF b) = mk F hF (a ↠ b) := rfl

/-- Lattice meet in `FilterQuotient F hF` is computed on representatives. -/
@[simp, grind =]
lemma mk_inf_mk {F : Set L} {hF : IsFilter F} (a b : L) :
    mk F hF a ⊓ mk F hF b = mk F hF (a ⊓ b) := rfl

/-- Lattice join in `FilterQuotient F hF` is computed on representatives. -/
@[simp, grind =]
lemma mk_sup_mk {F : Set L} {hF : IsFilter F} (a b : L) :
    mk F hF a ⊔ mk F hF b = mk F hF (a ⊔ b) := rfl

/-- Residual negation in `FilterQuotient F hF` is computed on representatives. -/
@[simp, grind =]
lemma neg_mk {F : Set L} {hF : IsFilter F} (a : L) :
    neg (mk F hF a) = mk F hF (neg a) := by
  rw [neg_def, neg_def, ← mk_zero, mk_resid_mk]

/-- In `FilterQuotient F hF`, a class `[x]_F` equals `1` if and only if `x ∈ F`. -/
@[grind =]
theorem mk_eq_one_iff {F : Set L} {hF : IsFilter F} {x : L} :
    mk F hF x = 1 ↔ x ∈ F := by
  rw [← mk_one (F := F) (hF := hF), mk_eq_mk_iff, hF.filterCongruence_one_iff]

/-- The filter quotient `FilterQuotient F hF` is nontrivial if and only if `F` is a proper filter
of `L`. -/
theorem nontrivial_iff_isProperFilter {F : Set L} (hF : IsFilter F) :
    Nontrivial (FilterQuotient F hF) ↔ IsProperFilter F := by
  rw [isProperFilter_iff, and_iff_right hF]
  refine ⟨fun h h0 ↦ ?_, fun h0 ↦ ⟨⟨0, 1, fun h01 ↦ h0 ?_⟩⟩⟩
  · exact @zero_ne_one_of_nontrivial (FilterQuotient F hF) _ h
      ((mk_eq_one_iff (F := F) (hF := hF) (x := 0)).mpr h0)
  · exact (mk_eq_one_iff (F := F) (hF := hF) (x := 0)).mp h01

end FilterQuotient

/-- Any proper filter `F` of `L` yields a nontrivial quotient BL-algebra `FilterQuotient F hF.1`. -/
theorem IsProperFilter.nontrivial_filterQuotient {F : Set L} (hF : IsProperFilter F) :
    Nontrivial (FilterQuotient F hF.1) :=
  (FilterQuotient.nontrivial_iff_isProperFilter hF.1).mpr hF

end CongruenceAndQuotient

end BLAlgebra

end FiltersAndQuotients

section HomomorphismKernelsAndUniversalProperty

open BLAlgebra

namespace BLHom

section TwoAlgebras

variable {L M : Type*} [BLAlgebra L] [BLAlgebra M]

/-- Preimage of a filter `G ⊆ M` along a BL-algebra homomorphism `f : BLHom L M` is a filter of
`L`. -/
theorem preimage_isFilter {G : Set M} (hG : IsFilter G) (f : BLHom L M) : IsFilter (f ⁻¹' G) :=
  ⟨by rw [Set.mem_preimage, f.map_one]; exact hG.one_mem,
    fun _ _ ha hb ↦ by rw [Set.mem_preimage, f.map_mul]; exact hG.mul_mem ha hb,
    fun _ _ ha hab ↦ hG.mem_of_le ha (f.monotone hab)⟩

/-- Preimage of a proper filter `G ⊆ M` along a BL-algebra homomorphism `f : BLHom L M` is a
proper filter of `L`. -/
theorem preimage_isProperFilter {G : Set M} (hG : IsProperFilter G) (f : BLHom L M) :
    IsProperFilter (f ⁻¹' G) :=
  ⟨f.preimage_isFilter hG.isFilter, fun h0 ↦
    hG.zero_notMem (by rwa [Set.mem_preimage, f.map_zero] at h0)⟩

/-- The deductive kernel `{a ∈ L | f a = 1}` of a BL-algebra homomorphism `f : BLHom L M`. -/
@[expose]
def kerFilter (f : BLHom L M) : Set L := {a : L | f a = 1}

/-- Definitional unfolding of the deductive kernel `f.kerFilter` as `{a : L | f a = 1}`. -/
lemma kerFilter_def (f : BLHom L M) : f.kerFilter = {a : L | f a = 1} := rfl

/-- The deductive kernel `f.kerFilter` equals the preimage `f ⁻¹' {1}`. -/
lemma kerFilter_eq_preimage (f : BLHom L M) : f.kerFilter = f ⁻¹' {1} := rfl

/-- An element `a : L` belongs to the deductive kernel `f.kerFilter` if and only if `f a = 1`. -/
@[simp, grind =]
lemma mem_kerFilter_iff {f : BLHom L M} {a : L} : a ∈ f.kerFilter ↔ f a = 1 := Iff.rfl

/-- For every BL-algebra homomorphism `f : BLHom L M`, the deductive kernel `f.kerFilter` is a
filter of `L`. -/
theorem isFilter_kerFilter (f : BLHom L M) : IsFilter f.kerFilter :=
  f.preimage_isFilter isFilter_singleton_one

/-- For every BL-algebra homomorphism `f : BLHom L M` into a nontrivial BL-algebra `M`, the
deductive kernel `f.kerFilter` is a proper filter of `L`. -/
theorem isProperFilter_kerFilter [Nontrivial M] (f : BLHom L M) : IsProperFilter f.kerFilter :=
  f.preimage_isProperFilter isProperFilter_singleton_one

/-- Two elements `a, b ∈ L` are congruent modulo `f.kerFilter` if and only if `f a = f b`. -/
theorem filterCongruence_kerFilter_iff (f : BLHom L M) {a b : L} :
    filterCongruence f.kerFilter a b ↔ f a = f b := by
  rw [filterCongruence_iff, mem_kerFilter_iff, mem_kerFilter_iff, f.map_resid, f.map_resid,
    resid_eq_one_iff, resid_eq_one_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂, fun h ↦ ⟨h.le, h.symm.le⟩⟩

/-- A BL-algebra homomorphism `f : BLHom L M` is injective if and only if its deductive kernel
`f.kerFilter` equals `{1}`. -/
theorem injective_iff_kerFilter_eq_singleton_one (f : BLHom L M) :
    Function.Injective f ↔ f.kerFilter = {1} := by
  constructor
  · intro hf
    ext a
    rw [mem_kerFilter_iff, Set.mem_singleton_iff]
    exact ⟨fun ha ↦ hf (ha.trans f.map_one.symm), fun ha ↦ ha ▸ f.map_one⟩
  · intro hker a b hab
    have hcong : filterCongruence f.kerFilter a b := (f.filterCongruence_kerFilter_iff).mpr hab
    rw [hker, filterCongruence_iff, Set.mem_singleton_iff, Set.mem_singleton_iff,
      resid_eq_one_iff, resid_eq_one_iff] at hcong
    exact le_antisymm hcong.1 hcong.2

end TwoAlgebras

/-- The deductive kernel of the identity BL-algebra homomorphism `BLHom.id L` is `{1}`. -/
@[simp, grind =]
lemma kerFilter_id {L : Type*} [BLAlgebra L] : (BLHom.id L).kerFilter = {1} :=
  (BLHom.id L).injective_iff_kerFilter_eq_singleton_one.mp Function.injective_id

end BLHom

namespace BLEquiv

variable {L M : Type*} [BLAlgebra L] [BLAlgebra M]

/-- Preimage along a BL-algebra isomorphism `e : BLEquiv L M` preserves and reflects filters. -/
theorem preimage_isFilter_iff (e : BLEquiv L M) {G : Set M} : IsFilter (e ⁻¹' G) ↔ IsFilter G := by
  refine ⟨fun h ↦ ?_, fun hG ↦ e.toBLHom.preimage_isFilter hG⟩
  have hsymm : IsFilter (e.symm ⁻¹' (e ⁻¹' G)) := e.symm.toBLHom.preimage_isFilter h
  have heq : e.symm ⁻¹' (e ⁻¹' G) = G := by
    ext b
    rw [Set.mem_preimage, Set.mem_preimage, e.apply_symm_apply]
  rwa [heq] at hsymm

/-- Preimage along a BL-algebra isomorphism `e : BLEquiv L M` preserves and reflects proper
filters. -/
theorem preimage_isProperFilter_iff (e : BLEquiv L M) {G : Set M} :
    IsProperFilter (e ⁻¹' G) ↔ IsProperFilter G := by
  rw [isProperFilter_iff, isProperFilter_iff, e.preimage_isFilter_iff, Set.mem_preimage,
    e.map_zero]

end BLEquiv

namespace BLAlgebra.FilterQuotient

section QuotientProjection

variable {L : Type*} [BLAlgebra L]

/-- Canonical quotient projection `L → FilterQuotient F hF` bundled as a `BLHom`. -/
@[expose]
def mkHom (F : Set L) (hF : IsFilter F) : BLHom L (FilterQuotient F hF) where
  toFun := mk F hF
  map_zero' := mk_zero
  map_mul' a b := (mk_mul_mk a b).symm
  map_resid' a b := (mk_resid_mk a b).symm

/-- Definitional unfolding of the canonical quotient homomorphism `FilterQuotient.mkHom F hF`. -/
lemma mkHom_def (F : Set L) (hF : IsFilter F) :
    mkHom F hF =
      ⟨mk F hF, mk_zero, fun a b ↦ (mk_mul_mk a b).symm, fun a b ↦ (mk_resid_mk a b).symm⟩ := rfl

/-- Evaluation of `FilterQuotient.mkHom F hF` agrees with `FilterQuotient.mk F hF`. -/
@[simp, grind =]
lemma mkHom_apply (F : Set L) (hF : IsFilter F) (a : L) : mkHom F hF a = mk F hF a := rfl

/-- The bundled quotient projection `FilterQuotient.mkHom F hF` is surjective. -/
theorem surjective_mkHom {F : Set L} {hF : IsFilter F} : Function.Surjective (mkHom F hF) :=
  surjective_mk

/-- The deductive kernel of the canonical quotient projection `FilterQuotient.mkHom F hF` equals
`F`. -/
@[simp, grind =]
theorem kerFilter_mkHom (F : Set L) (hF : IsFilter F) : (mkHom F hF).kerFilter = F := by
  ext a
  exact mk_eq_one_iff

end QuotientProjection

section UniversalLift

variable {L M : Type*} [BLAlgebra L] [BLAlgebra M]

/-- Universal quotient lift: every BL-algebra homomorphism `f : BLHom L M` satisfying
`F ⊆ f.kerFilter` descends to a BL-algebra homomorphism `FilterQuotient F hF → M`. -/
@[expose]
def lift {F : Set L} (hF : IsFilter F) (f : BLHom L M) (hf : F ⊆ f.kerFilter) :
    BLHom (FilterQuotient F hF) M where
  toFun := Quotient.lift f fun _ _ hab ↦
    (f.filterCongruence_kerFilter_iff).mp ⟨hf hab.1, hf hab.2⟩
  map_zero' := f.map_zero
  map_mul' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun a b ↦ f.map_mul a b
  map_resid' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun a b ↦ f.map_resid a b

/-- Definitional unfolding of the universal quotient lift `FilterQuotient.lift hF f hf`. -/
lemma lift_def {F : Set L} (hF : IsFilter F) (f : BLHom L M) (hf : F ⊆ f.kerFilter) :
    lift hF f hf =
      ⟨Quotient.lift f fun _ _ hab ↦
          (f.filterCongruence_kerFilter_iff).mp ⟨hf hab.1, hf hab.2⟩,
        f.map_zero,
        fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun a b ↦ f.map_mul a b,
        fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun a b ↦ f.map_resid a b⟩ := rfl

/-- Evaluating `FilterQuotient.lift hF f hf` on the congruence class `mk F hF a` yields `f a`. -/
@[simp, grind =]
lemma lift_mk {F : Set L} (hF : IsFilter F) (f : BLHom L M) (hf : F ⊆ f.kerFilter) (a : L) :
    lift hF f hf (mk F hF a) = f a := rfl

/-- Precomposing `FilterQuotient.lift hF f hf` with `mkHom F hF` recovers `f`. -/
@[simp, grind =]
theorem lift_comp_mkHom {F : Set L} (hF : IsFilter F) (f : BLHom L M) (hf : F ⊆ f.kerFilter) :
    (lift hF f hf).comp (mkHom F hF) = f := by
  ext a
  rfl

/-- Two BL-algebra homomorphisms out of `FilterQuotient F hF` are equal whenever they agree after
precomposition with `mkHom F hF`. -/
theorem hom_ext {F : Set L} {hF : IsFilter F} {g₁ g₂ : BLHom (FilterQuotient F hF) M}
    (h : g₁.comp (mkHom F hF) = g₂.comp (mkHom F hF)) : g₁ = g₂ := by
  ext q
  rcases surjective_mk q with ⟨a, rfl⟩
  exact DFunLike.congr_fun h a

/-- Uniqueness in the universal quotient property: any `g : BLHom (FilterQuotient F hF) M`
satisfying `g.comp (mkHom F hF) = f` equals `FilterQuotient.lift hF f hf`. -/
theorem eq_lift_of_comp_mkHom {F : Set L} (hF : IsFilter F) {f : BLHom L M}
    (hf : F ⊆ f.kerFilter) {g : BLHom (FilterQuotient F hF) M}
    (hg : g.comp (mkHom F hF) = f) : g = lift hF f hf :=
  hom_ext (hg.trans (lift_comp_mkHom hF f hf).symm)

/-- For every homomorphism `g : BLHom (FilterQuotient F hF) M`, the filter `F` is contained in the
deductive kernel of `g.comp (mkHom F hF)`. -/
lemma subset_kerFilter_comp_mkHom {F : Set L} (hF : IsFilter F)
    (g : BLHom (FilterQuotient F hF) M) : F ⊆ (g.comp (mkHom F hF)).kerFilter := by
  intro a ha
  rw [BLHom.mem_kerFilter_iff, BLHom.comp_apply, mkHom_apply, mk_eq_one_iff.mpr ha, g.map_one]

/-- Lifting the precomposition `g.comp (mkHom F hF)` recovers `g`. -/
@[simp, grind =]
lemma lift_comp_mkHom_self {F : Set L} (hF : IsFilter F) (g : BLHom (FilterQuotient F hF) M) :
    lift hF (g.comp (mkHom F hF)) (subset_kerFilter_comp_mkHom hF g) = g :=
  (eq_lift_of_comp_mkHom hF (subset_kerFilter_comp_mkHom hF g) rfl).symm

/-- The descended homomorphism `FilterQuotient.lift hF f hf` is injective if and only if the
deductive kernel `f.kerFilter` equals `F`. -/
theorem injective_lift_iff {F : Set L} (hF : IsFilter F) (f : BLHom L M) (hf : F ⊆ f.kerFilter) :
    Function.Injective (lift hF f hf) ↔ f.kerFilter = F := by
  rw [(lift hF f hf).injective_iff_kerFilter_eq_singleton_one]
  constructor
  · intro hker
    ext a
    rw [BLHom.mem_kerFilter_iff, ← lift_mk hF f hf a, ← BLHom.mem_kerFilter_iff, hker,
      Set.mem_singleton_iff, mk_eq_one_iff]
  · intro hker
    ext q
    rcases surjective_mk q with ⟨a, rfl⟩
    rw [BLHom.mem_kerFilter_iff, lift_mk, ← BLHom.mem_kerFilter_iff, hker,
      Set.mem_singleton_iff, mk_eq_one_iff]

end UniversalLift

section HomEquiv

variable {L : Type*} [BLAlgebra L]

/-- Lifting the canonical quotient projection `mkHom F hF` produces the identity homomorphism on
`FilterQuotient F hF`. -/
@[simp, grind =]
lemma lift_mkHom {F : Set L} (hF : IsFilter F)
    (hf : F ⊆ (mkHom F hF).kerFilter := (kerFilter_mkHom F hF).symm.subset) :
    lift hF (mkHom F hF) hf = BLHom.id (FilterQuotient F hF) :=
  (eq_lift_of_comp_mkHom hF hf (BLHom.id_comp (mkHom F hF))).symm

/-- Universal quotient property of `FilterQuotient`: precomposition with `mkHom F hF` induces an
equivalence between `BLHom (FilterQuotient F hF) M` and `{f : BLHom L M // F ⊆ f.kerFilter}`,
whose inverse is `FilterQuotient.lift`. -/
@[expose]
def homEquiv (F : Set L) (hF : IsFilter F) (M : Type*) [BLAlgebra M] :
    BLHom (FilterQuotient F hF) M ≃ {f : BLHom L M // F ⊆ f.kerFilter} where
  toFun g := ⟨g.comp (mkHom F hF), subset_kerFilter_comp_mkHom hF g⟩
  invFun f := lift hF f.val f.property
  left_inv g := lift_comp_mkHom_self hF g
  right_inv f := Subtype.ext (lift_comp_mkHom hF f.val f.property)

/-- Definitional unfolding of the universal quotient equivalence `FilterQuotient.homEquiv`. -/
lemma homEquiv_def (F : Set L) (hF : IsFilter F) (M : Type*) [BLAlgebra M] :
    homEquiv F hF M =
      ⟨fun g ↦ ⟨g.comp (mkHom F hF), subset_kerFilter_comp_mkHom hF g⟩,
        fun f ↦ lift hF f.val f.property,
        fun g ↦ lift_comp_mkHom_self hF g,
        fun f ↦ Subtype.ext (lift_comp_mkHom hF f.val f.property)⟩ := rfl

/-- Evaluating `FilterQuotient.homEquiv F hF M` precomposes with `mkHom F hF`. -/
@[simp, grind =]
lemma homEquiv_apply (F : Set L) (hF : IsFilter F) (M : Type*) [BLAlgebra M]
    (g : BLHom (FilterQuotient F hF) M) :
    homEquiv F hF M g = ⟨g.comp (mkHom F hF), subset_kerFilter_comp_mkHom hF g⟩ := rfl

/-- Evaluating the inverse of `FilterQuotient.homEquiv F hF M` applies `FilterQuotient.lift`. -/
@[simp, grind =]
lemma homEquiv_symm_apply (F : Set L) (hF : IsFilter F) (M : Type*) [BLAlgebra M]
    (f : {f : BLHom L M // F ⊆ f.kerFilter}) :
    (homEquiv F hF M).symm f = lift hF f.val f.property := rfl

end HomEquiv

end BLAlgebra.FilterQuotient

end HomomorphismKernelsAndUniversalProperty

section GodelUpperHalfFilterAndWitnesses

open scoped TAlgebra

namespace BLAlgebra

/-- The upper half-interval `[1/2, 1] = {x ∈ [0, 1] | 1/2 ≤ x}` inside the Gödel `t`-algebra
`TAlgebra TNorm.godel`. -/
@[expose]
def godelUpperHalfFilter : Set (TAlgebra TNorm.godel) :=
  {x : TAlgebra TNorm.godel | (⟨halfUnitInterval⟩ : TAlgebra TNorm.godel) ≤ x}

/-- Definitional unfolding of `BLAlgebra.godelUpperHalfFilter` as `{x | ⟨halfUnitInterval⟩ ≤ x}`. -/
lemma godelUpperHalfFilter_def :
    godelUpperHalfFilter =
      {x : TAlgebra TNorm.godel | (⟨halfUnitInterval⟩ : TAlgebra TNorm.godel) ≤ x} := rfl

/-- An element `x : TAlgebra TNorm.godel` belongs to `BLAlgebra.godelUpperHalfFilter` if and only if
`1/2 ≤ x` (`⟨halfUnitInterval⟩ ≤ x`). -/
@[simp, grind =]
lemma mem_godelUpperHalfFilter_iff {x : TAlgebra TNorm.godel} :
    x ∈ godelUpperHalfFilter ↔ (⟨halfUnitInterval⟩ : TAlgebra TNorm.godel) ≤ x := Iff.rfl

/-- The upper half-interval `[1/2, 1]` is a proper filter of `TAlgebra TNorm.godel`. -/
theorem isProperFilter_godelUpperHalfFilter : IsProperFilter godelUpperHalfFilter := by
  refine ⟨⟨mem_godelUpperHalfFilter_iff.mpr (le_one _), fun _ _ ha hb ↦ ?_,
      fun _ _ ha hab ↦ mem_godelUpperHalfFilter_iff.mpr
        (le_trans (mem_godelUpperHalfFilter_iff.mp ha) hab)⟩, fun h0 ↦ ?_⟩
  · rw [mem_godelUpperHalfFilter_iff, ← TAlgebra.val_le_val_iff, TAlgebra.val_mul,
      TNorm.godel_apply]
    exact le_min (mem_godelUpperHalfFilter_iff.mp ha) (mem_godelUpperHalfFilter_iff.mp hb)
  · exact halfUnitInterval_ne_zero
      (congrArg TAlgebra.val (le_zero_iff.mp (mem_godelUpperHalfFilter_iff.mp h0)))

/-- In `TAlgebra TNorm.godel`, the midpoint `1/2` is distinct from `1`. -/
theorem halfUnitInterval_ne_one_godel : (⟨halfUnitInterval⟩ : TAlgebra TNorm.godel) ≠ 1 :=
  fun h ↦ halfUnitInterval_ne_one (congrArg TAlgebra.val h)

/-- In `TAlgebra TNorm.godel`, the midpoint `1/2` and `1` are congruent modulo
`BLAlgebra.godelUpperHalfFilter`. -/
theorem filterCongruence_godelUpperHalfFilter_half_one :
    filterCongruence godelUpperHalfFilter ⟨halfUnitInterval⟩ 1 :=
  (isProperFilter_godelUpperHalfFilter.isFilter.filterCongruence_one_iff _).mpr
    (mem_godelUpperHalfFilter_iff.mpr le_rfl)

/-- In `TAlgebra TNorm.godel`, the endpoints `0` and `1` are not congruent modulo
`BLAlgebra.godelUpperHalfFilter`. -/
theorem not_filterCongruence_godelUpperHalfFilter_zero_one :
    ¬ filterCongruence godelUpperHalfFilter 0 1 :=
  fun h ↦ isProperFilter_godelUpperHalfFilter.zero_notMem
    ((isProperFilter_godelUpperHalfFilter.isFilter.filterCongruence_one_iff 0).mp h)

/-- Non-vacuity witness: there exists a nontrivial BL-algebra carrying a filter. -/
theorem exists_isFilter :
    ∃ (L : Type) (_ : BLAlgebra L) (_ : Nontrivial L) (F : Set L), IsFilter F :=
  ⟨TAlgebra TNorm.godel, inferInstance, inferInstance, godelUpperHalfFilter,
    isProperFilter_godelUpperHalfFilter.isFilter⟩

/-- Non-tautology witness: there exists a nontrivial BL-algebra with a subset that is not a
filter. -/
theorem exists_not_isFilter :
    ∃ (L : Type) (_ : BLAlgebra L) (_ : Nontrivial L) (F : Set L), ¬ IsFilter F :=
  ⟨TAlgebra TNorm.godel, inferInstance, inferInstance, {0}, not_isFilter_singleton_zero⟩

/-- Non-vacuity witness: there exists a nontrivial BL-algebra carrying a deductive filter. -/
theorem exists_isDeductiveFilter :
    ∃ (L : Type) (_ : BLAlgebra L) (_ : Nontrivial L) (F : Set L), IsDeductiveFilter F :=
  ⟨TAlgebra TNorm.godel, inferInstance, inferInstance, godelUpperHalfFilter,
    isFilter_iff_isDeductiveFilter.mp isProperFilter_godelUpperHalfFilter.isFilter⟩

/-- Non-tautology witness: there exists a nontrivial BL-algebra with a subset that is not a
deductive filter. -/
theorem exists_not_isDeductiveFilter :
    ∃ (L : Type) (_ : BLAlgebra L) (_ : Nontrivial L) (F : Set L), ¬ IsDeductiveFilter F :=
  ⟨TAlgebra TNorm.godel, inferInstance, inferInstance, {0},
    mt isFilter_iff_isDeductiveFilter.mpr not_isFilter_singleton_zero⟩

/-- Non-vacuity witness: there exists a nontrivial BL-algebra carrying a proper filter. -/
theorem exists_isProperFilter :
    ∃ (L : Type) (_ : BLAlgebra L) (_ : Nontrivial L) (F : Set L), IsProperFilter F :=
  ⟨TAlgebra TNorm.godel, inferInstance, inferInstance, godelUpperHalfFilter,
    isProperFilter_godelUpperHalfFilter⟩

/-- Non-tautology witness: there exists a filter on a nontrivial BL-algebra that is not proper. -/
theorem exists_not_isProperFilter :
    ∃ (L : Type) (_ : BLAlgebra L) (_ : Nontrivial L) (F : Set L) (_ : IsFilter F),
      ¬ IsProperFilter F :=
  ⟨TAlgebra TNorm.godel, inferInstance, inferInstance, Set.univ, isFilter_univ,
    not_isProperFilter_univ⟩

/-- Non-vacuity witness: there exists a proper filter on a nontrivial BL-algebra identifying two
distinct elements. -/
theorem exists_filterCongruence :
    ∃ (L : Type) (_ : BLAlgebra L) (_ : Nontrivial L) (F : Set L) (_ : IsProperFilter F)
      (a b : L) (_ : a ≠ b), filterCongruence F a b :=
  ⟨TAlgebra TNorm.godel, inferInstance, inferInstance, godelUpperHalfFilter,
    isProperFilter_godelUpperHalfFilter, ⟨halfUnitInterval⟩, 1, halfUnitInterval_ne_one_godel,
    filterCongruence_godelUpperHalfFilter_half_one⟩

/-- Non-tautology witness: there exists a proper filter on a nontrivial BL-algebra separating a
pair of elements. -/
theorem exists_not_filterCongruence :
    ∃ (L : Type) (_ : BLAlgebra L) (_ : Nontrivial L) (F : Set L) (_ : IsProperFilter F)
      (a b : L), ¬ filterCongruence F a b :=
  ⟨TAlgebra TNorm.godel, inferInstance, inferInstance, godelUpperHalfFilter,
    isProperFilter_godelUpperHalfFilter, 0, 1,
    not_filterCongruence_godelUpperHalfFilter_zero_one⟩

end BLAlgebra

end GodelUpperHalfFilterAndWitnesses

end PaperLib
