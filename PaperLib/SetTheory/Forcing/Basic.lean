module

public import Mathlib.Data.Set.Countable
public import Mathlib.Order.PFilter
public import Mathlib.Order.UpperLower.Closure

import Mathlib.Order.Zorn

/-!
# Forcing Preorders, Compatibility, Separative Quotients, and Generic Filters

This module develops the order-theoretic foundation of forcing on an arbitrary preorder `(P, ≤)` in
which `q ≤ p` signifies that `q` is a stronger condition extending `p`. We formalize compatibility
of conditions, forcing antichains and maximal antichains, downward closures, density, density below
a condition, predensity, separativity and the separative quotient poset, splitting (atomless)
forcing preorders, `𝒟`-generic filters on `Order.PFilter P`, the Rasiowa–Sikorski theorem, generic
avoidance of countable filter families on splitting preorders, and concrete separating witnesses on
the finite binary tree `{0, 1}^{<ω}` (`Forcing.BinaryTreeCond`) and `(ℕ, ≤)`.

## Main declarations

- `Forcing.Compat`: compatibility `∃ r, r ≤ p ∧ r ≤ q` of two forcing conditions.
- `Forcing.IsDense`, `Forcing.IsDenseBelow`, `Forcing.IsPredense`: density, density below a
  condition `p`, and predensity in a forcing preorder.
- `Forcing.isMaxAntichain_compat_iff`, `Forcing.exists_maxAntichain_compat_superset`,
  `Forcing.exists_maxAntichain_compat`: equivalence between maximal forcing antichains and predense
  forcing antichains, and Zorn existence of maximal antichain extensions.
- `Forcing.IsSeparative`, `Forcing.separativeSetoid`, `Forcing.SeparativeQuotient`,
  `Forcing.toSeparativeQuotient`: separative preorders and the canonical separative partial-order
  quotient preserving and reflecting compatibility and predensity.
- `Forcing.IsSplitting`: splitting (atomless) forcing preorders in which every condition admits two
  incompatible strengthenings.
- `Order.PFilter.IsGeneric`: `𝒟`-genericity of an order filter `G : Order.PFilter P`.
- `Forcing.exists_generic_pfilter_of_isDenseBelow`, `Forcing.exists_generic_pfilter`,
  `Forcing.exists_generic_pfilter_nat`: the Rasiowa–Sikorski theorem for countable families of sets
  dense below a given condition.
- `Forcing.isDense_compl_pfilter`, `Forcing.not_forall_isDense_isLowerSet_inter_nonempty`,
  `Forcing.exists_generic_pfilter_avoiding_countable`: open density of filter complements and
  existence of generic filters avoiding countably many prescribed filters on splitting preorders.
- `Forcing.BinaryTreeCond`, `Forcing.not_isSeparative_nat`, `Forcing.not_isSplitting_nat`:
  nontrivial positive and negative witnesses for separativity, splitting, density, predensity, and
  genericity.
-/

@[expose] public section

namespace Forcing

/-! ### Compatibility and forcing antichains -/

section Compat

variable {P : Type*} [Preorder P]

/-- Two conditions `p, q : P` in a forcing preorder are compatible if they admit a common
strengthening `r ≤ p` and `r ≤ q`. -/
def Compat (p q : P) : Prop :=
  ∃ r : P, r ≤ p ∧ r ≤ q

theorem compat_def {p q : P} : Compat p q = ∃ r : P, r ≤ p ∧ r ≤ q :=
  rfl

@[grind =]
theorem compat_iff {p q : P} : Compat p q ↔ ∃ r : P, r ≤ p ∧ r ≤ q :=
  Iff.rfl

/-- Compatibility in a forcing preorder is reflexive. -/
@[refl, simp]
theorem Compat.refl (p : P) : Compat p p :=
  ⟨p, le_rfl, le_rfl⟩

/-- Compatibility in a forcing preorder is symmetric. -/
@[symm]
theorem Compat.symm {p q : P} (h : Compat p q) : Compat q p :=
  let ⟨r, hrp, hrq⟩ := h
  ⟨r, hrq, hrp⟩

/-- Symmetry equivalence for `Forcing.Compat`. -/
theorem compat_comm {p q : P} : Compat p q ↔ Compat q p :=
  ⟨Compat.symm, Compat.symm⟩

/-- Compatibility is preserved under weakening the left condition. -/
theorem Compat.of_le_left {p p' q : P} (h : Compat p' q) (hp : p' ≤ p) : Compat p q :=
  let ⟨r, hrp', hrq⟩ := h
  ⟨r, hrp'.trans hp, hrq⟩

/-- Compatibility is preserved under weakening the right condition. -/
theorem Compat.of_le_right {p q q' : P} (h : Compat p q') (hq : q' ≤ q) : Compat p q :=
  let ⟨r, hrp, hrq'⟩ := h
  ⟨r, hrp, hrq'.trans hq⟩

/-- If `q ≤ p`, then `p` and `q` are compatible via `q`. -/
theorem compat_of_le_left {p q : P} (h : q ≤ p) : Compat p q :=
  ⟨q, h, le_rfl⟩

/-- If `p ≤ q`, then `p` and `q` are compatible via `p`. -/
theorem compat_of_le_right {p q : P} (h : p ≤ q) : Compat p q :=
  ⟨p, le_rfl, h⟩

/-- Reflexivity instance for `Forcing.Compat`. -/
instance instReflCompat : Std.Refl (Compat (P := P)) where
  refl := Compat.refl

/-- Symmetry instance for `Forcing.Compat`. -/
instance instSymmCompat : Std.Symm (Compat (P := P)) where
  symm _ _ := Compat.symm

/-- A subset `A ⊆ P` is an antichain for `Forcing.Compat` if and only if any two distinct elements
of `A` are incompatible. -/
theorem isAntichain_compat_iff {A : Set P} :
    IsAntichain (Compat (P := P)) A ↔ ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → a ≠ b → ¬ Compat a b :=
  Iff.rfl

/-- A subset `A ⊆ P` is a forcing antichain (`IsAntichain Compat A`) if and only if no two distinct
elements of `A` admit a common lower bound (`IsStrongAntichain (· ≥ ·) A`). -/
theorem isAntichain_compat_iff_isStrongAntichain {A : Set P} :
    IsAntichain (Compat (P := P)) A ↔ IsStrongAntichain (· ≥ ·) A := by
  refine ⟨fun h a ha b hb hab c ↦ ?_, fun h a ha b hb hab ⟨c, hca, hcb⟩ ↦ ?_⟩
  · by_cases hca : c ≤ a
    · exact Or.inr fun hcb ↦ h ha hb hab ⟨c, hca, hcb⟩
    · exact Or.inl hca
  · exact (h ha hb hab c).elim (fun hna ↦ hna hca) (fun hnb ↦ hnb hcb)

end Compat

/-! ### Downward closures, density, density below a condition, and predensity -/

section Density

variable {P : Type*} [Preorder P]

/-- A subset `D ⊆ P` is dense in `P` if every condition admits a strengthening in `D`. -/
def IsDense (D : Set P) : Prop :=
  ∀ p : P, ∃ q ≤ p, q ∈ D

theorem isDense_def (D : Set P) : IsDense D = ∀ p : P, ∃ q ≤ p, q ∈ D :=
  rfl

@[grind =]
theorem isDense_iff {D : Set P} : IsDense D ↔ ∀ p : P, ∃ q ≤ p, q ∈ D :=
  Iff.rfl

@[simp]
theorem isDense_univ : IsDense (Set.univ : Set P) :=
  fun p ↦ ⟨p, le_rfl, trivial⟩

/-- Any superset of a dense set is dense. -/
theorem IsDense.mono {D E : Set P} (hD : IsDense D) (hDE : D ⊆ E) : IsDense E :=
  fun p ↦ let ⟨q, hqp, hq⟩ := hD p; ⟨q, hqp, hDE hq⟩

/-- A dense subset of a nonempty forcing preorder is nonempty. -/
theorem IsDense.nonempty [Nonempty P] {D : Set P} (hD : IsDense D) : D.Nonempty :=
  let ⟨p⟩ := ‹Nonempty P›
  let ⟨q, _, hq⟩ := hD p
  ⟨q, hq⟩

/-- A subset `D ⊆ P` is dense below `p : P` if every strengthening `q ≤ p` admits a further
strengthening `r ≤ q` in `D`. -/
def IsDenseBelow (p : P) (D : Set P) : Prop :=
  ∀ q ≤ p, ∃ r ≤ q, r ∈ D

theorem isDenseBelow_def (p : P) (D : Set P) :
    IsDenseBelow p D = ∀ q ≤ p, ∃ r ≤ q, r ∈ D :=
  rfl

@[grind =]
theorem isDenseBelow_iff {p : P} {D : Set P} :
    IsDenseBelow p D ↔ ∀ q ≤ p, ∃ r ≤ q, r ∈ D :=
  Iff.rfl

/-- Every globally dense subset of `P` is dense below every condition `p : P`. -/
theorem IsDense.isDenseBelow {D : Set P} (hD : IsDense D) (p : P) : IsDenseBelow p D :=
  fun q _ ↦ hD q

/-- Density below `p` restricts to any stronger condition `p' ≤ p`. -/
theorem IsDenseBelow.mono_cond {p p' : P} {D : Set P} (hle : p' ≤ p) (hD : IsDenseBelow p D) :
    IsDenseBelow p' D :=
  fun q hqp' ↦ hD q (hqp'.trans hle)

/-- Density below `p` is upward closed under set inclusion. -/
theorem IsDenseBelow.mono {p : P} {D E : Set P} (hD : IsDenseBelow p D) (hDE : D ⊆ E) :
    IsDenseBelow p E :=
  fun q hqp ↦ let ⟨r, hrq, hr⟩ := hD q hqp; ⟨r, hrq, hDE hr⟩

/-- A subset `D ⊆ P` is dense in `P` if and only if it is dense below every condition `p : P`. -/
theorem isDense_iff_forall_isDenseBelow {D : Set P} :
    IsDense D ↔ ∀ p : P, IsDenseBelow p D :=
  ⟨fun hD p ↦ hD.isDenseBelow p, fun h p ↦ h p p le_rfl⟩

/-- A subset `S ⊆ P` is predense in `P` if every condition is compatible with an element of `S`. -/
def IsPredense (S : Set P) : Prop :=
  ∀ p : P, ∃ s ∈ S, Compat p s

theorem isPredense_def (S : Set P) : IsPredense S = ∀ p : P, ∃ s ∈ S, Compat p s :=
  rfl

@[grind =]
theorem isPredense_iff {S : Set P} : IsPredense S ↔ ∀ p : P, ∃ s ∈ S, Compat p s :=
  Iff.rfl

@[simp]
theorem isPredense_univ : IsPredense (Set.univ : Set P) :=
  fun p ↦ ⟨p, trivial, Compat.refl p⟩

/-- Predensity is preserved under supersets. -/
theorem IsPredense.mono {S T : Set P} (hS : IsPredense S) (hST : S ⊆ T) : IsPredense T :=
  fun p ↦ let ⟨s, hs, hps⟩ := hS p; ⟨s, hST hs, hps⟩

/-- Every dense subset of `P` is predense in `P`. -/
theorem IsDense.isPredense {D : Set P} (hD : IsDense D) : IsPredense D :=
  fun p ↦ let ⟨q, hqp, hq⟩ := hD p; ⟨q, hq, compat_of_le_left hqp⟩

/-- A subset `S ⊆ P` is predense in `P` if and only if its lower (downward) closure
`lowerClosure S` is dense in `P`. -/
theorem isPredense_iff_isDense_lowerClosure {S : Set P} :
    IsPredense S ↔ IsDense (lowerClosure S : Set P) := by
  refine ⟨fun hS p ↦ ?_, fun hD p ↦ ?_⟩
  · obtain ⟨s, hs, r, hrp, hrs⟩ := hS p
    exact ⟨r, hrp, mem_lowerClosure.mpr ⟨s, hs, hrs⟩⟩
  · obtain ⟨r, hrp, hr⟩ := hD p
    obtain ⟨s, hs, hrs⟩ := mem_lowerClosure.mp hr
    exact ⟨s, hs, r, hrp, hrs⟩

/-- On a lower (open) subset `D ⊆ P`, density and predensity coincide. -/
theorem _root_.IsLowerSet.isDense_iff_isPredense {D : Set P} (hD : IsLowerSet D) :
    IsDense D ↔ IsPredense D := by
  rw [isPredense_iff_isDense_lowerClosure, hD.lowerClosure]

end Density

/-! ### Maximal forcing antichains -/

section MaxAntichain

variable {P : Type*} [Preorder P]

/-- A subset `A ⊆ P` is a maximal forcing antichain if and only if `A` is a forcing antichain and
`A` is predense in `P`. -/
theorem isMaxAntichain_compat_iff {A : Set P} :
    IsMaxAntichain (Compat (P := P)) A ↔ IsAntichain Compat A ∧ IsPredense A := by
  refine ⟨fun ⟨hA, hmax⟩ ↦ ⟨hA, fun p ↦ ?_⟩, fun ⟨hA, hpre⟩ ↦ ⟨hA, fun B hB hAB ↦ ?_⟩⟩
  · classical
    by_cases hp : p ∈ A
    · exact ⟨p, hp, Compat.refl p⟩
    · by_contra! hnc
      have hins : IsAntichain Compat (insert p A) :=
        hA.insert_of_symm fun b hb _ hpb ↦ hnc b hb hpb
      have heq : A = insert p A := hmax hins (Set.subset_insert p A)
      exact hp (heq.symm ▸ Set.mem_insert p A)
  · refine Set.Subset.antisymm hAB fun b hb ↦ ?_
    obtain ⟨a, ha, hba⟩ := hpre b
    exact (hB.eq hb (hAB ha) hba) ▸ ha

/-- Every forcing antichain `A₀ ⊆ P` can be extended to a maximal forcing antichain `A ⊇ A₀`. -/
theorem exists_maxAntichain_compat_superset {A₀ : Set P}
    (hA₀ : IsAntichain (Compat (P := P)) A₀) :
    ∃ A : Set P, A₀ ⊆ A ∧ IsMaxAntichain Compat A := by
  let S : Set (Set P) := {B | A₀ ⊆ B ∧ IsAntichain Compat B}
  obtain ⟨A, hA₀A, hmax⟩ := zorn_subset_nonempty S (fun c hcS hchain ⟨B₀, hB₀⟩ ↦ by
    refine ⟨⋃₀ c, ⟨fun x hx ↦ Set.mem_sUnion_of_mem ((hcS hB₀).1 hx) hB₀, ?_⟩,
      fun B hB ↦ Set.subset_sUnion_of_mem hB⟩
    rintro x ⟨Bx, hBx, hx⟩ y ⟨By, hBy, hy⟩ hxy
    obtain rfl | hne := eq_or_ne Bx By
    · exact (hcS hBx).2 hx hy hxy
    · rcases hchain hBx hBy hne with hsub | hsub
      · exact (hcS hBy).2 (hsub hx) hy hxy
      · exact (hcS hBx).2 hx (hsub hy) hxy) A₀ ⟨Set.Subset.rfl, hA₀⟩
  exact ⟨A, hA₀A, hmax.prop.2, fun B hB hAB ↦
    Set.Subset.antisymm hAB (hmax.le_of_ge ⟨hA₀A.trans hAB, hB⟩ hAB)⟩

/-- Every forcing preorder admits a maximal forcing antichain. -/
theorem exists_maxAntichain_compat : ∃ A : Set P, IsMaxAntichain (Compat (P := P)) A :=
  let ⟨A, _, hA⟩ := exists_maxAntichain_compat_superset (P := P) IsAntichain.empty
  ⟨A, hA⟩

end MaxAntichain

/-! ### Separativity and the separative quotient -/

section Separative

/-- A forcing preorder `P` is separative if whenever `¬ q ≤ p`, there exists a strengthening
`r ≤ q` incompatible with `p`. -/
class IsSeparative (P : Type*) [Preorder P] : Prop where
  /-- Failure of `q ≤ p` is witnessed by a strengthening `r ≤ q` incompatible with `p`. -/
  exists_incompat_of_not_le : ∀ ⦃p q : P⦄, ¬ q ≤ p → ∃ r ≤ q, ¬ Compat r p

theorem isSeparative_iff (P : Type*) [Preorder P] :
    IsSeparative P ↔ ∀ ⦃p q : P⦄, ¬ q ≤ p → ∃ r ≤ q, ¬ Compat r p :=
  ⟨fun h ↦ h.exists_incompat_of_not_le, fun h ↦ ⟨h⟩⟩

/-- In a separative forcing preorder, `q ≤ p` holds if and only if every strengthening `r ≤ q` is
compatible with `p`. -/
theorem le_iff_forall_compat {P : Type*} [Preorder P] [IsSeparative P] {p q : P} :
    q ≤ p ↔ ∀ r ≤ q, Compat r p := by
  refine ⟨fun hqp r hrq ↦ compat_of_le_right (hrq.trans hqp), fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨r, hrq, hrp⟩ := IsSeparative.exists_incompat_of_not_le hnot
  exact hrp (h r hrq)

/-- Compatibility-equivalence on a forcing preorder `P`: `p` and `q` are related if they are
compatible with the exact same conditions in `P`. -/
def separativeSetoid (P : Type*) [Preorder P] : Setoid P where
  r p q := ∀ x : P, Compat x p ↔ Compat x q
  iseqv :=
    { refl _ _ := Iff.rfl
      symm h x := (h x).symm
      trans h₁ h₂ x := (h₁ x).trans (h₂ x) }

@[simp, grind =]
theorem separativeSetoid_rel_iff {P : Type*} [Preorder P] {p q : P} :
    (separativeSetoid P).r p q ↔ ∀ x : P, Compat x p ↔ Compat x q :=
  Iff.rfl

/-- The separative quotient of a forcing preorder `P` by compatibility-equivalence. -/
abbrev SeparativeQuotient (P : Type*) [Preorder P] : Type _ :=
  Quotient (separativeSetoid P)

/-- Canonical projection from a forcing preorder `P` onto its separative quotient. -/
def toSeparativeQuotient {P : Type*} [Preorder P] (p : P) : SeparativeQuotient P :=
  Quotient.mk'' p

/-- Surjectivity of the canonical projection `toSeparativeQuotient`. -/
theorem toSeparativeQuotient_surjective {P : Type*} [Preorder P] :
    Function.Surjective (toSeparativeQuotient (P := P)) :=
  Quotient.mk''_surjective

/-- Congruence of the induced separative order relation across `separativeSetoid`. -/
theorem separativeSetoid_forall_compat_congr {P : Type*} [Preorder P] {q₁ q₂ p₁ p₂ : P}
    (hq : (separativeSetoid P).r q₁ q₂) (hp : (separativeSetoid P).r p₁ p₂) :
    (∀ r ≤ q₁, Compat r p₁) ↔ ∀ r ≤ q₂, Compat r p₂ := by
  have aux : ∀ {a b c d : P}, (separativeSetoid P).r a b → (separativeSetoid P).r c d →
      (∀ r ≤ a, Compat r c) → ∀ r ≤ b, Compat r d := by
    intro a b c d hab hcd h r hrb
    obtain ⟨s, hsr, hsa⟩ := (hab r).mpr (compat_of_le_right hrb)
    exact ((hcd s).mp (h s hsa)).of_le_left hsr
  exact ⟨aux hq hp, aux ((separativeSetoid P).symm hq) ((separativeSetoid P).symm hp)⟩

/-- Partial order on `SeparativeQuotient P` defined by
`toSeparativeQuotient q ≤ toSeparativeQuotient p ↔ ∀ r ≤ q, Compat r p`. -/
instance instPartialOrderSeparativeQuotient {P : Type*} [Preorder P] :
    PartialOrder (SeparativeQuotient P) where
  le := Quotient.lift₂ (fun q p : P ↦ ∀ r ≤ q, Compat r p) fun _ _ _ _ hq hp ↦
    propext (separativeSetoid_forall_compat_congr hq hp)
  le_refl := Quotient.ind fun _ _ hrp ↦ compat_of_le_right hrp
  le_trans u v w := by
    obtain ⟨r, rfl⟩ := toSeparativeQuotient_surjective u
    obtain ⟨q, rfl⟩ := toSeparativeQuotient_surjective v
    obtain ⟨p, rfl⟩ := toSeparativeQuotient_surjective w
    intro hrq hqp s hsr
    obtain ⟨t, hts, htq⟩ := hrq s hsr
    obtain ⟨z, hzt, hzp⟩ := hqp t htq
    exact ⟨z, hzt.trans hts, hzp⟩
  le_antisymm := Quotient.ind₂ fun q p hqp hpq ↦ Quotient.sound' fun x ↦
    ⟨fun ⟨s, hsx, hsq⟩ ↦ (hqp s hsq).of_le_left hsx,
      fun ⟨s, hsx, hsp⟩ ↦ (hpq s hsp).of_le_left hsx⟩

/-- Order characterization in `SeparativeQuotient P`: `toSeparativeQuotient q ≤
toSeparativeQuotient p` holds if and only if every `r ≤ q` is compatible with `p`. -/
@[simp]
theorem toSeparativeQuotient_le_iff {P : Type*} [Preorder P] {p q : P} :
    toSeparativeQuotient q ≤ toSeparativeQuotient p ↔ ∀ r ≤ q, Compat r p :=
  Iff.rfl

/-- Top element on `SeparativeQuotient P` induced by `[OrderTop P]`. -/
instance instOrderTopSeparativeQuotient {P : Type*} [Preorder P] [OrderTop P] :
    OrderTop (SeparativeQuotient P) where
  top := toSeparativeQuotient ⊤
  le_top := Quotient.ind fun _ _ _ ↦ compat_of_le_right le_top

@[simp]
theorem toSeparativeQuotient_top {P : Type*} [Preorder P] [OrderTop P] :
    toSeparativeQuotient (⊤ : P) = ⊤ :=
  rfl

/-- The canonical projection onto `SeparativeQuotient P` is monotone. -/
theorem toSeparativeQuotient_mono {P : Type*} [Preorder P] :
    Monotone (toSeparativeQuotient (P := P)) :=
  fun _ _ hqp _ hrq ↦ compat_of_le_right (hrq.trans hqp)

/-- The canonical projection onto `SeparativeQuotient P` preserves and reflects compatibility. -/
@[simp]
theorem compat_toSeparativeQuotient_iff {P : Type*} [Preorder P] {p q : P} :
    Compat (toSeparativeQuotient p) (toSeparativeQuotient q) ↔ Compat p q := by
  refine ⟨fun ⟨u, hup, huq⟩ ↦ ?_, fun ⟨r, hrp, hrq⟩ ↦
    ⟨toSeparativeQuotient r, toSeparativeQuotient_mono hrp, toSeparativeQuotient_mono hrq⟩⟩
  obtain ⟨r, rfl⟩ := toSeparativeQuotient_surjective u
  obtain ⟨s, hsr, hsp⟩ := toSeparativeQuotient_le_iff.mp hup r le_rfl
  obtain ⟨t, hts, htq⟩ := toSeparativeQuotient_le_iff.mp huq s hsr
  exact ⟨t, hts.trans hsp, htq⟩

/-- The separative quotient of any forcing preorder is separative. -/
instance instIsSeparativeSeparativeQuotient {P : Type*} [Preorder P] :
    IsSeparative (SeparativeQuotient P) where
  exists_incompat_of_not_le u v hnot := by
    obtain ⟨p, rfl⟩ := toSeparativeQuotient_surjective u
    obtain ⟨q, rfl⟩ := toSeparativeQuotient_surjective v
    rw [toSeparativeQuotient_le_iff] at hnot
    push Not at hnot
    obtain ⟨r, hrq, hrp⟩ := hnot
    refine ⟨toSeparativeQuotient r, toSeparativeQuotient_mono hrq, ?_⟩
    rwa [compat_toSeparativeQuotient_iff]

/-- A subset `S ⊆ P` is predense in `P` if and only if its image in `SeparativeQuotient P` is
predense. -/
theorem isPredense_image_toSeparativeQuotient_iff {P : Type*} [Preorder P] {S : Set P} :
    IsPredense (toSeparativeQuotient '' S) ↔ IsPredense S := by
  refine ⟨fun h p ↦ ?_, fun h u ↦ ?_⟩
  · obtain ⟨_, ⟨s, hs, rfl⟩, hps⟩ := h (toSeparativeQuotient p)
    exact ⟨s, hs, compat_toSeparativeQuotient_iff.mp hps⟩
  · obtain ⟨p, rfl⟩ := toSeparativeQuotient_surjective u
    obtain ⟨s, hs, hps⟩ := h p
    exact ⟨toSeparativeQuotient s, Set.mem_image_of_mem _ hs,
      compat_toSeparativeQuotient_iff.mpr hps⟩

/-- The image of a dense subset of `P` under `toSeparativeQuotient` is dense in
`SeparativeQuotient P`. -/
theorem IsDense.image_toSeparativeQuotient {P : Type*} [Preorder P] {D : Set P}
    (hD : IsDense D) : IsDense (toSeparativeQuotient '' D) := by
  intro u
  obtain ⟨p, rfl⟩ := toSeparativeQuotient_surjective u
  obtain ⟨q, hqp, hq⟩ := hD p
  exact ⟨toSeparativeQuotient q, toSeparativeQuotient_mono hqp, Set.mem_image_of_mem _ hq⟩

end Separative

/-! ### Splitting (atomless) forcing preorders -/

section Splitting

/-- A forcing preorder `P` is splitting (atomless) if every condition admits two incompatible
strengthenings. -/
class IsSplitting (P : Type*) [Preorder P] : Prop where
  /-- Every condition `p : P` splits into two incompatible strengthenings `q₁, q₂ ≤ p`. -/
  exists_incompat_le : ∀ p : P, ∃ q₁ q₂ : P, q₁ ≤ p ∧ q₂ ≤ p ∧ ¬ Compat q₁ q₂

theorem isSplitting_iff (P : Type*) [Preorder P] :
    IsSplitting P ↔ ∀ p : P, ∃ q₁ q₂ : P, q₁ ≤ p ∧ q₂ ≤ p ∧ ¬ Compat q₁ q₂ :=
  ⟨fun h ↦ h.exists_incompat_le, fun h ↦ ⟨h⟩⟩

end Splitting

end Forcing

/-! ### Order filters and `𝒟`-genericity -/

namespace Order.PFilter

section Generic

variable {P : Type*} [Preorder P]

/-- Any two conditions belonging to an order filter `F : Order.PFilter P` are compatible. -/
theorem compat {F : Order.PFilter P} {p q : P} (hp : p ∈ F) (hq : q ∈ F) :
    Forcing.Compat p q :=
  let ⟨r, _, hrp, hrq⟩ := F.directed p hp q hq
  ⟨r, hrp, hrq⟩

/-- A filter `G` meets the lower (downward) closure `lowerClosure S` if and only if `G` meets
`S`. -/
theorem nonempty_inter_lowerClosure_iff {S : Set P} {G : Order.PFilter P} :
    ((lowerClosure S : Set P) ∩ (G : Set P)).Nonempty ↔ (S ∩ (G : Set P)).Nonempty :=
  ⟨fun ⟨_, hrS, hrG⟩ ↦ let ⟨s, hs, hrs⟩ := mem_lowerClosure.mp hrS; ⟨s, hs, G.mem_of_le hrs hrG⟩,
    fun ⟨s, hs, hsG⟩ ↦ ⟨s, subset_lowerClosure hs, hsG⟩⟩

/-- Whenever a filter `G` meets a maximal forcing antichain `A`, there is a unique element of `A`
belonging to `G`. -/
theorem existsUnique_mem_of_isMaxAntichain {A : Set P} {G : Order.PFilter P}
    (hA : IsMaxAntichain (Forcing.Compat (P := P)) A) (hGA : (A ∩ (G : Set P)).Nonempty) :
    ∃! a, a ∈ A ∧ a ∈ G := by
  obtain ⟨a, haA, haG⟩ := hGA
  exact ⟨a, ⟨haA, haG⟩, fun b ⟨hbA, hbG⟩ ↦ hA.isAntichain.eq hbA haA (G.compat hbG haG)⟩

/-- An order filter `G : Order.PFilter P` is `𝒟`-generic for a family `𝒟 : Set (Set P)` if `G`
meets every `D ∈ 𝒟`. -/
def IsGeneric (𝒟 : Set (Set P)) (G : Order.PFilter P) : Prop :=
  ∀ D ∈ 𝒟, (D ∩ (G : Set P)).Nonempty

theorem isGeneric_def (𝒟 : Set (Set P)) (G : Order.PFilter P) :
    G.IsGeneric 𝒟 = ∀ D ∈ 𝒟, (D ∩ (G : Set P)).Nonempty :=
  rfl

@[grind =]
theorem isGeneric_iff {𝒟 : Set (Set P)} {G : Order.PFilter P} :
    G.IsGeneric 𝒟 ↔ ∀ D ∈ 𝒟, (D ∩ (G : Set P)).Nonempty :=
  Iff.rfl

@[simp]
theorem isGeneric_empty (G : Order.PFilter P) : G.IsGeneric ∅ :=
  fun _ hD ↦ False.elim hD

@[simp]
theorem isGeneric_singleton_iff {D : Set P} {G : Order.PFilter P} :
    G.IsGeneric {D} ↔ (D ∩ (G : Set P)).Nonempty := by
  simp [IsGeneric]

@[simp]
theorem isGeneric_insert_iff {D : Set P} {𝒟 : Set (Set P)} {G : Order.PFilter P} :
    G.IsGeneric (insert D 𝒟) ↔ (D ∩ (G : Set P)).Nonempty ∧ G.IsGeneric 𝒟 := by
  simp [IsGeneric]

@[simp]
theorem isGeneric_union_iff {𝒟₁ 𝒟₂ : Set (Set P)} {G : Order.PFilter P} :
    G.IsGeneric (𝒟₁ ∪ 𝒟₂) ↔ G.IsGeneric 𝒟₁ ∧ G.IsGeneric 𝒟₂ :=
  ⟨fun h ↦ ⟨fun D hD ↦ h D (Or.inl hD), fun D hD ↦ h D (Or.inr hD)⟩,
    fun ⟨h₁, h₂⟩ D hD ↦ hD.elim (h₁ D) (h₂ D)⟩

/-- `𝒟`-genericity is antitone in the family `𝒟` of dense sets. -/
theorem IsGeneric.mono {𝒟₁ 𝒟₂ : Set (Set P)} {G : Order.PFilter P}
    (hG : G.IsGeneric 𝒟₂) (hsub : 𝒟₁ ⊆ 𝒟₂) : G.IsGeneric 𝒟₁ :=
  fun D hD ↦ hG D (hsub hD)

end Generic

end Order.PFilter

namespace Forcing

/-! ### The Rasiowa–Sikorski lemma and filter avoidance on splitting preorders -/

section RasiowaSikorski

variable {P : Type*} [Preorder P]

private noncomputable def rasiowaStep {D : ℕ → Set P} {p : P}
    (hd : ∀ n, IsDenseBelow p (D n)) : ℕ → {q : P // q ≤ p}
  | 0 => ⟨p, le_rfl⟩
  | n + 1 =>
    let cur := rasiowaStep hd n
    let hex := hd n cur.val cur.property
    ⟨Classical.choose hex, (Classical.choose_spec hex).1.trans cur.property⟩

private lemma rasiowaStep_antitone {D : ℕ → Set P} {p : P}
    (hd : ∀ n, IsDenseBelow p (D n)) :
    Antitone (fun n ↦ (rasiowaStep hd n).val) :=
  antitone_nat_of_succ_le fun n ↦
    (Classical.choose_spec (hd n (rasiowaStep hd n).val (rasiowaStep hd n).property)).1

private lemma rasiowaStep_succ_mem {D : ℕ → Set P} {p : P}
    (hd : ∀ n, IsDenseBelow p (D n)) (n : ℕ) :
    (rasiowaStep hd (n + 1)).val ∈ D n :=
  (Classical.choose_spec (hd n (rasiowaStep hd n).val (rasiowaStep hd n).property)).2

private lemma exists_pfilter_nat_of_isDenseBelow (D : ℕ → Set P) (p : P)
    (hd : ∀ n, IsDenseBelow p (D n)) :
    ∃ G : Order.PFilter P, p ∈ G ∧ ∀ n, (D n ∩ (G : Set P)).Nonempty := by
  let seq : ℕ → P := fun n ↦ (rasiowaStep hd n).val
  have hF : Order.IsPFilter {q : P | ∃ n : ℕ, seq n ≤ q} := by
    refine Order.IsPFilter.of_def ⟨p, 0, le_rfl⟩ (fun q₁ ⟨m, hm⟩ q₂ ⟨n, hn⟩ ↦ ?_)
      (fun hxy ⟨n, hn⟩ ↦ ⟨n, hn.trans hxy⟩)
    exact ⟨seq (max m n), ⟨max m n, le_rfl⟩,
      (rasiowaStep_antitone hd (Nat.le_max_left m n)).trans hm,
      (rasiowaStep_antitone hd (Nat.le_max_right m n)).trans hn⟩
  refine ⟨hF.toPFilter, ?_, fun n ↦ ?_⟩
  · change ∃ k : ℕ, seq k ≤ p
    exact ⟨0, le_rfl⟩
  · refine ⟨seq (n + 1), rasiowaStep_succ_mem hd n, ?_⟩
    change ∃ k : ℕ, seq k ≤ seq (n + 1)
    exact ⟨n + 1, le_rfl⟩

/-- **Rasiowa–Sikorski Lemma (below a condition)**: if `𝒟` is a countable family of subsets of `P`
each dense below `p : P`, there exists a `𝒟`-generic filter `G : Order.PFilter P` with `p ∈ G`. -/
theorem exists_generic_pfilter_of_isDenseBelow (𝒟 : Set (Set P)) (h𝒟 : 𝒟.Countable) (p : P)
    (hd : ∀ D ∈ 𝒟, IsDenseBelow p D) :
    ∃ G : Order.PFilter P, p ∈ G ∧ G.IsGeneric 𝒟 := by
  rcases 𝒟.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Order.PFilter.principal p, Order.PFilter.mem_principal.mpr le_rfl,
      Order.PFilter.isGeneric_empty _⟩
  · obtain ⟨D, rfl⟩ := h𝒟.exists_eq_range hne
    obtain ⟨G, hpG, hmeet⟩ := exists_pfilter_nat_of_isDenseBelow D p fun n ↦
      hd (D n) (Set.mem_range_self n)
    refine ⟨G, hpG, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hmeet n

/-- **Rasiowa–Sikorski Lemma**: for any countable family `𝒟` of dense subsets of `P` and any
condition `p : P`, there exists a `𝒟`-generic filter `G : Order.PFilter P` containing `p`. -/
theorem exists_generic_pfilter (𝒟 : Set (Set P)) (h𝒟 : 𝒟.Countable)
    (hd : ∀ D ∈ 𝒟, IsDense D) (p : P) :
    ∃ G : Order.PFilter P, p ∈ G ∧ G.IsGeneric 𝒟 :=
  exists_generic_pfilter_of_isDenseBelow 𝒟 h𝒟 p fun D hD ↦ (hd D hD).isDenseBelow p

/-- Sequence form of the Rasiowa–Sikorski lemma for `D : ℕ → Set P`. -/
theorem exists_generic_pfilter_nat (D : ℕ → Set P) (hd : ∀ n, IsDense (D n)) (p : P) :
    ∃ G : Order.PFilter P, p ∈ G ∧ ∀ n, (D n ∩ (G : Set P)).Nonempty :=
  exists_pfilter_nat_of_isDenseBelow D p fun n ↦ (hd n).isDenseBelow p

/-- The complement of any order filter `F : Order.PFilter P` is a lower (open) set. -/
theorem isLowerSet_compl_pfilter (F : Order.PFilter P) : IsLowerSet (F : Set P)ᶜ :=
  fun _ _ hle hq hr ↦ hq (F.mem_of_le hle hr)

/-- On a splitting forcing preorder `P`, the complement `(F : Set P)ᶜ` of every order filter is
dense in `P`. -/
theorem isDense_compl_pfilter [IsSplitting P] (F : Order.PFilter P) :
    IsDense (F : Set P)ᶜ := by
  intro p
  obtain ⟨q₁, q₂, hq₁, hq₂, hincompat⟩ := IsSplitting.exists_incompat_le p
  by_cases h₁ : q₁ ∈ F
  · exact ⟨q₂, hq₂, fun h₂ ↦ hincompat (F.compat h₁ h₂)⟩
  · exact ⟨q₁, hq₁, h₁⟩

/-- On a splitting forcing preorder `P`, no order filter `G` meets every dense lower (open) subset
of `P`. -/
theorem not_forall_isDense_isLowerSet_inter_nonempty [IsSplitting P] (G : Order.PFilter P) :
    ¬ ∀ D : Set P, IsDense D → IsLowerSet D → (D ∩ (G : Set P)).Nonempty := by
  intro h
  obtain ⟨_, hxC, hxG⟩ := h (G : Set P)ᶜ (isDense_compl_pfilter G) (isLowerSet_compl_pfilter G)
  exact hxC hxG

/-- On a splitting forcing preorder `P`, given a countable family `𝒟` of dense sets, a countable
family `ℱ` of filters, and a condition `p : P`, there exists a `𝒟`-generic filter `G` containing
`p` that is not contained in (and hence is distinct from) every `F ∈ ℱ`. -/
theorem exists_generic_pfilter_avoiding_countable [IsSplitting P]
    (𝒟 : Set (Set P)) (h𝒟 : 𝒟.Countable) (hd : ∀ D ∈ 𝒟, IsDense D)
    (ℱ : Set (Order.PFilter P)) (hℱ : ℱ.Countable) (p : P) :
    ∃ G : Order.PFilter P, p ∈ G ∧ G.IsGeneric 𝒟 ∧
      ∀ F ∈ ℱ, ¬ (G : Set P) ⊆ (F : Set P) ∧ G ≠ F := by
  let 𝒞 : Set (Set P) := (fun F : Order.PFilter P ↦ (F : Set P)ᶜ) '' ℱ
  have hd_all : ∀ D ∈ 𝒟 ∪ 𝒞, IsDense D := by
    rintro D (hD | ⟨F, _, rfl⟩)
    · exact hd D hD
    · exact isDense_compl_pfilter F
  obtain ⟨G, hpG, hG⟩ := exists_generic_pfilter (𝒟 ∪ 𝒞) (h𝒟.union (hℱ.image _)) hd_all p
  rw [Order.PFilter.isGeneric_union_iff] at hG
  refine ⟨G, hpG, hG.1, fun F hF ↦ ?_⟩
  obtain ⟨q, hqF, hqG⟩ := hG.2 (F : Set P)ᶜ (Set.mem_image_of_mem _ hF)
  have hnsub : ¬ (G : Set P) ⊆ (F : Set P) := fun hsub ↦ hqF (hsub hqG)
  exact ⟨hnsub, fun hGF ↦ hnsub (hGF ▸ Set.Subset.rfl)⟩

end RasiowaSikorski

/-! ### Concrete `[Nontrivial]` witnesses: the finite binary tree `{0, 1}^{<ω}` and `ℕ` -/

section Witnesses

/-- Conditions in the Cohen binary-tree forcing poset `{0, 1}^{<ω}`, represented as finite Boolean
words ordered by reverse prefix (`u ≤ v` iff `v.val` is a prefix of `u.val`). -/
@[ext]
structure BinaryTreeCond where
  /-- The underlying finite Boolean word. -/
  val : List Bool
  deriving DecidableEq

/-- `BinaryTreeCond` is nontrivial (`[] ≠ [false]`). -/
instance instNontrivialBinaryTreeCond : Nontrivial BinaryTreeCond where
  exists_pair_ne := ⟨⟨[]⟩, ⟨[false]⟩, by decide⟩

/-- Reverse-prefix partial order on `BinaryTreeCond`: `u ≤ v` iff `v.val <+: u.val`. -/
instance instPartialOrderBinaryTreeCond : PartialOrder BinaryTreeCond where
  le u v := v.val <+: u.val
  le_refl _ := List.prefix_rfl
  le_trans _ _ _ huv hvw := hvw.trans huv
  le_antisymm _ _ huv hvu := BinaryTreeCond.ext
    (hvu.eq_of_length (hvu.length_le.antisymm huv.length_le))

@[simp, grind =]
theorem binaryTreeCond_le_iff {u v : BinaryTreeCond} :
    u ≤ v ↔ v.val <+: u.val :=
  Iff.rfl

/-- Top element of `BinaryTreeCond` given by the empty word `⟨[]⟩`. -/
instance instOrderTopBinaryTreeCond : OrderTop BinaryTreeCond where
  top := ⟨[]⟩
  le_top _ := List.nil_prefix

@[simp]
theorem binaryTreeCond_top_val : (⊤ : BinaryTreeCond).val = [] :=
  rfl

/-- Two binary-tree conditions are compatible if and only if one is a prefix of the other. -/
theorem compat_binaryTreeCond_iff {u v : BinaryTreeCond} :
    Compat u v ↔ u.val <+: v.val ∨ v.val <+: u.val := by
  refine ⟨fun ⟨_, hwu, hwv⟩ ↦ List.prefix_or_prefix_of_prefix hwu hwv, fun h ↦ ?_⟩
  rcases h with huv | hvu
  · exact ⟨v, huv, le_rfl⟩
  · exact ⟨u, le_rfl, hvu⟩

/-- The finite binary tree `{0, 1}^{<ω}` under reverse-prefix order is separative. -/
instance instIsSeparativeBinaryTreeCond : IsSeparative BinaryTreeCond where
  exists_incompat_of_not_le {v u} hnot := by
    rw [binaryTreeCond_le_iff] at hnot
    by_cases huv : u.val <+: v.val
    · have hlen : u.val.length < v.val.length :=
        Nat.lt_of_le_of_ne huv.length_le fun heq ↦ hnot (huv.eq_of_length heq ▸ List.prefix_rfl)
      let b : Bool := v.val[u.val.length]
      let r : BinaryTreeCond := ⟨u.val ++ [!b]⟩
      have hru : u.val <+: r.val := List.prefix_append u.val [!b]
      refine ⟨r, hru, ?_⟩
      rw [compat_binaryTreeCond_iff]
      have hvb : u.val ++ [b] <+: v.val := List.concat_get_prefix huv hlen
      rintro (hrv | hvr)
      · rcases List.prefix_or_prefix_of_prefix hrv hvb with h1 | h2
        · rw [List.prefix_append_right_inj] at h1
          cases b <;> simp at h1
        · rw [List.prefix_append_right_inj] at h2
          cases b <;> simp at h2
      · have hbr : u.val ++ [b] <+: r.val := hvb.trans hvr
        rw [List.prefix_append_right_inj] at hbr
        cases b <;> simp at hbr
    · refine ⟨u, le_rfl, ?_⟩
      rw [compat_binaryTreeCond_iff]
      exact not_or_intro huv hnot

/-- The finite binary tree `{0, 1}^{<ω}` under reverse-prefix order is splitting (atomless). -/
instance instIsSplittingBinaryTreeCond : IsSplitting BinaryTreeCond where
  exists_incompat_le u := by
    refine ⟨⟨u.val ++ [false]⟩, ⟨u.val ++ [true]⟩,
      List.prefix_append u.val [false], List.prefix_append u.val [true], ?_⟩
    rw [compat_binaryTreeCond_iff, List.prefix_append_right_inj, List.prefix_append_right_inj]
    simp

/-- Positive witness on `BinaryTreeCond`: the set of nonempty words is dense. -/
theorem isDense_nonemptyWords_binaryTreeCond :
    IsDense {u : BinaryTreeCond | u.val ≠ []} :=
  fun u ↦ ⟨⟨u.val ++ [false]⟩, List.prefix_append u.val [false], by simp⟩

/-- Negative witness on `BinaryTreeCond`: the set of words beginning with `false` is not dense. -/
theorem not_isDense_falseBranch_binaryTreeCond :
    ¬ IsDense {u : BinaryTreeCond | [false] <+: u.val} := by
  intro h
  obtain ⟨_, hq, hfalse⟩ := h ⟨[true]⟩
  rw [binaryTreeCond_le_iff] at hq
  rcases List.prefix_or_prefix_of_prefix hfalse hq with h1 | h2
  · simp at h1
  · simp at h2

/-- Positive non-dense predensity witness on `BinaryTreeCond`: `{⟨[false]⟩, ⟨[true]⟩}` is a
maximal antichain (and hence predense), yet is not dense in `BinaryTreeCond`. -/
theorem isMaxAntichain_lengthOne_binaryTreeCond :
    IsMaxAntichain (Compat (P := BinaryTreeCond)) {⟨[false]⟩, ⟨[true]⟩} := by
  rw [isMaxAntichain_compat_iff, isAntichain_compat_iff]
  refine ⟨fun x hx y hy hxy ↦ ?_, fun u ↦ ?_⟩
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact False.elim (hxy rfl)
    · rw [compat_binaryTreeCond_iff]; simp
    · rw [compat_binaryTreeCond_iff]; simp
    · exact False.elim (hxy rfl)
  · cases h : u.val with
    | nil =>
      refine ⟨⟨[false]⟩, Or.inl rfl, compat_binaryTreeCond_iff.mpr (Or.inl ?_)⟩
      simp [h]
    | cons b _ =>
      cases b
      · refine ⟨⟨[false]⟩, Or.inl rfl, compat_binaryTreeCond_iff.mpr (Or.inr ?_)⟩
        simp [h]
      · refine ⟨⟨[true]⟩, Or.inr rfl, compat_binaryTreeCond_iff.mpr (Or.inr ?_)⟩
        simp [h]

/-- `{⟨[false]⟩, ⟨[true]⟩}` is predense in `BinaryTreeCond` without being dense. -/
theorem isPredense_and_not_isDense_lengthOne_binaryTreeCond :
    IsPredense ({⟨[false]⟩, ⟨[true]⟩} : Set BinaryTreeCond) ∧
      ¬ IsDense ({⟨[false]⟩, ⟨[true]⟩} : Set BinaryTreeCond) := by
  refine ⟨(isMaxAntichain_compat_iff.mp isMaxAntichain_lengthOne_binaryTreeCond).2, fun h ↦ ?_⟩
  obtain ⟨q, hq, hmem⟩ := h ⟨[false, false]⟩
  rw [binaryTreeCond_le_iff] at hq
  have hlen : 2 ≤ q.val.length := hq.length_le
  rcases hmem with rfl | rfl <;> simp at hlen

/-- Negative predensity witness on `BinaryTreeCond`: `{⟨[false]⟩}` is not predense. -/
theorem not_isPredense_singleton_false_binaryTreeCond :
    ¬ IsPredense ({⟨[false]⟩} : Set BinaryTreeCond) := by
  intro h
  obtain ⟨s, hs, hcompat⟩ := h ⟨[true]⟩
  rw [Set.mem_singleton_iff] at hs
  subst hs
  rw [compat_binaryTreeCond_iff] at hcompat
  simp at hcompat

/-- Positive and negative `IsGeneric` witnesses on `BinaryTreeCond`: there exist both a generic
filter and a non-generic filter for `{ {u | u.val ≠ []} }`. -/
theorem exists_isGeneric_and_not_isGeneric_binaryTreeCond :
    (∃ G : Order.PFilter BinaryTreeCond, G.IsGeneric {{u : BinaryTreeCond | u.val ≠ []}}) ∧
      ∃ F : Order.PFilter BinaryTreeCond, ¬ F.IsGeneric {{u : BinaryTreeCond | u.val ≠ []}} := by
  refine ⟨?_, ⟨Order.PFilter.principal ⊤, ?_⟩⟩
  · obtain ⟨G, _, hG⟩ := exists_generic_pfilter {{u : BinaryTreeCond | u.val ≠ []}}
      (Set.countable_singleton _) (by simpa using isDense_nonemptyWords_binaryTreeCond) ⊤
    exact ⟨G, hG⟩
  · rw [Order.PFilter.isGeneric_singleton_iff]
    rintro ⟨u, hu, huF⟩
    rw [SetLike.mem_coe, Order.PFilter.mem_principal, binaryTreeCond_le_iff] at huF
    exact hu (List.prefix_nil.mp huF)

/-- Negative witness on `ℕ`: `(ℕ, ≤)` is not a separative forcing preorder because `0` is a common
lower bound of every pair while `¬ (1 ≤ 0)`. -/
theorem not_isSeparative_nat : ¬ IsSeparative ℕ := by
  intro h
  have hnot : ¬ (1 : ℕ) ≤ 0 := Nat.one_ne_zero ∘ Nat.eq_zero_of_le_zero
  obtain ⟨r, _, hincompat⟩ := @IsSeparative.exists_incompat_of_not_le ℕ _ h 0 1 hnot
  exact hincompat ⟨0, Nat.zero_le r, le_rfl⟩

/-- Negative witness on `ℕ`: `(ℕ, ≤)` is not a splitting forcing preorder because `0` is a common
lower bound of every pair of natural numbers. -/
theorem not_isSplitting_nat : ¬ IsSplitting ℕ := by
  intro h
  obtain ⟨q₁, q₂, _, _, hincompat⟩ := @IsSplitting.exists_incompat_le ℕ _ h 0
  exact hincompat ⟨0, Nat.zero_le q₁, Nat.zero_le q₂⟩

end Witnesses

end Forcing
