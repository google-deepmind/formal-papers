module

public import PaperLib.Order.Monotone.DebreuRepresentation
public import Mathlib.Order.Antichain
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Extension.Linear

/-!
# Multi-Utility Representations, Bijective Richter--Peleg Extensions, and Preorder Width

This module develops isotonic multi-utility representations of preorders (Evren--Ok), Richter--Peleg
multi-utility representations, finite bijective $\{1, \dots, |X|\}$-valued Richter--Peleg
multi-utilities on partially ordered sets via Szpilrajn linear extensions, preorder antichain width
and near-completeness on canonical `IsAntichain` subsets, finite chain-cover width bounds, and
concrete separation witnesses on finite posets. All results are proved under standard Lean axioms.

## Main declarations

- `Order.IsMultiUtility`, `Order.exists_nonempty_isMultiUtility`, `Order.exists_isMultiUtility`:
  isotonic multi-utility representations and universal $\{0, 1\}$-valued existence on preorders.
- `Order.IsRichterPelegMultiUtility`, `Order.IsRichterPelegMultiUtility.strict_iff_forall_lt`:
  Richter--Peleg multi-utilities and strict preference characterization.
- `Order.IsBijectiveRichterPelegMultiUtility`,
  `Order.IsBijectiveRichterPelegMultiUtility.injective`,
  `Order.IsBijectiveRichterPelegMultiUtility.add_one_le_of_lt`,
  `Order.exists_finite_bijectiveRichterPelegMultiUtility_card_le`,
  `Order.exists_finite_bijectiveRichterPelegMultiUtility`:
  bijective $\{1, \dots, \mathrm{Nat.card}\,X\}$-valued Richter--Peleg multi-utilities on posets
  and existence on finite posets with family size at most $1 + |X|(|X| - 1)$.
- `Order.HasPreorderWidth`, `Order.HasPreorderWidth.eq_of_hasPreorderWidth`,
  `Order.HasPreorderWidth.one_le`, `Order.IsNearCompletePreorder`,
  `Order.isNearCompletePreorder_iff_exists_bound`,
  `Order.antichain_finite_and_ncard_le_of_chain_cover`,
  `Order.isNearCompletePreorder_of_chain_cover`,
  `Order.exists_hasPreorderWidth_of_chain_cover`, `Order.hasPreorderWidth_one_of_stdTotal`:
  preorder width and near-completeness over `IsAntichain` and finite chain-cover bounds.
- `Order.isBijectiveRichterPelegMultiUtility_sum_unit`,
  `Order.not_exists_singleton_isMultiUtility_sum_unit`, `Order.hasPreorderWidth_two_sum_unit`,
  `Order.exists_isMultiUtility_not_isRichterPelegMultiUtility_fin_two`:
  concrete multi-utility and width separation witnesses on $\mathrm{Unit} \oplus \mathrm{Unit}$ and
  $\mathrm{Fin}\,2$.

## References

* Asier Estevan Muguerza, *A new approach on distributed systems: orderings and
  representability*, arXiv:2306.16888 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Order

/-! ### Multi-utility, Richter--Peleg multi-utility, and bijective poset multi-utility -/

section MultiUtility

variable {X : Type*}

/-- A family $U \subseteq (X \to \mathbb{R})$ is a multi-utility representation of a binary
relation $R$ on $X$ if every $u \in U$ is isotonic for $R$ and
$R(x, y) \iff \forall u \in U,\ u(x) \le u(y)$ for all $x, y \in X$. -/
def IsMultiUtility (R : X → X → Prop) (U : Set (X → ℝ)) : Prop :=
  (∀ u ∈ U, IsIsotonic R u) ∧ ∀ x y : X, R x y ↔ ∀ u ∈ U, u x ≤ u y

lemma isMultiUtility_def (R : X → X → Prop) (U : Set (X → ℝ)) :
    IsMultiUtility R U = ((∀ u ∈ U, IsIsotonic R u) ∧ ∀ x y : X, R x y ↔ ∀ u ∈ U, u x ≤ u y) := by
  rfl

@[simp, grind =] lemma isMultiUtility_iff {R : X → X → Prop} {U : Set (X → ℝ)} :
    IsMultiUtility R U ↔ (∀ u ∈ U, IsIsotonic R u) ∧ ∀ x y : X, R x y ↔ ∀ u ∈ U, u x ≤ u y :=
  Iff.rfl

lemma IsMultiUtility.isIsotonic {R : X → X → Prop} {U : Set (X → ℝ)}
    (hU : IsMultiUtility R U) {u : X → ℝ} (hu : u ∈ U) : IsIsotonic R u := hU.1 u hu

lemma IsMultiUtility.rel_iff_forall_le {R : X → X → Prop} {U : Set (X → ℝ)}
    (hU : IsMultiUtility R U) {x y : X} : R x y ↔ ∀ u ∈ U, u x ≤ u y := hU.2 x y

/-- Constructor for `Order.IsMultiUtility` from the pointwise intersection equivalence alone. -/
lemma IsMultiUtility.of_forall_iff {R : X → X → Prop} {U : Set (X → ℝ)}
    (h : ∀ x y : X, R x y ↔ ∀ u ∈ U, u x ≤ u y) : IsMultiUtility R U :=
  ⟨fun u hu ↦ isIsotonic_iff.mpr fun x y hxy ↦ (h x y).mp hxy u hu, h⟩

/-- Any relation admitting a multi-utility representation is a preorder. -/
theorem IsMultiUtility.isPreorder {R : X → X → Prop} {U : Set (X → ℝ)}
    (hU : IsMultiUtility R U) : IsPreorder X R where
  refl x := (hU.2 x x).mpr fun _ _ ↦ le_rfl
  trans x y z hxy hyz := (hU.2 x z).mpr fun u hu ↦
    ((hU.2 x y).mp hxy u hu).trans ((hU.2 y z).mp hyz u hu)

/-- **Evren--Ok Nonempty $\{0, 1\}$-Valued Multi-Utility Existence Theorem**: every preorder $R$ on
an arbitrary type $X$ admits a nonempty multi-utility representation consisting of $\{0, 1\}$-valued
isotonic functions. -/
theorem exists_nonempty_isMultiUtility (R : X → X → Prop) [IsPreorder X R] :
    ∃ U : Set (X → ℝ),
      U.Nonempty ∧ (∀ u ∈ U, ∀ x, u x = 0 ∨ u x = 1) ∧ IsMultiUtility R U := by
  classical
  let ind : X → X → ℝ := fun z x ↦ if R z x then 1 else 0
  let U : Set (X → ℝ) := insert (fun _ ↦ 0) (Set.range ind)
  refine ⟨U, Set.insert_nonempty _ _, ?_, IsMultiUtility.of_forall_iff fun x y ↦ ⟨?_, ?_⟩⟩
  · rintro u (rfl | ⟨z, rfl⟩) x
    · exact Or.inl rfl
    · simp only [ind]; split_ifs; exacts [Or.inr rfl, Or.inl rfl]
  · rintro hxy u (rfl | ⟨z, rfl⟩)
    · exact le_rfl
    · simp only [ind]; split_ifs with hzx hzy hzy
      · exact le_rfl
      · exact False.elim (hzy (_root_.trans hzx hxy))
      · norm_num
      · exact le_rfl
  · intro h
    have hxy : ind x x ≤ ind x y := h (ind x) (Or.inr ⟨x, rfl⟩)
    simp only [ind, refl_of R x, ↓reduceIte] at hxy
    by_contra hnxy
    simp only [hnxy, ↓reduceIte] at hxy
    linarith

/-- **Evren--Ok Multi-Utility Existence Theorem**: every preorder $R$ on an arbitrary type $X$
admits an isotonic multi-utility representation $U \subseteq (X \to \mathbb{R})$. -/
theorem exists_isMultiUtility (R : X → X → Prop) [IsPreorder X R] :
    ∃ U : Set (X → ℝ), IsMultiUtility R U := by
  obtain ⟨U, _, _, hU⟩ := exists_nonempty_isMultiUtility R
  exact ⟨U, hU⟩

/-- A family $U \subseteq (X \to \mathbb{R})$ is a Richter--Peleg multi-utility representation of
$R$ if $U$ is a multi-utility representation of $R$ and every $u \in U$ is a Richter--Peleg utility
for $R$. -/
def IsRichterPelegMultiUtility (R : X → X → Prop) (U : Set (X → ℝ)) : Prop :=
  IsMultiUtility R U ∧ ∀ u ∈ U, IsRichterPelegUtility R u

lemma isRichterPelegMultiUtility_def (R : X → X → Prop) (U : Set (X → ℝ)) :
    IsRichterPelegMultiUtility R U =
      (IsMultiUtility R U ∧ ∀ u ∈ U, IsRichterPelegUtility R u) := by rfl

@[simp, grind =] lemma isRichterPelegMultiUtility_iff {R : X → X → Prop} {U : Set (X → ℝ)} :
    IsRichterPelegMultiUtility R U ↔
      IsMultiUtility R U ∧ ∀ u ∈ U, IsRichterPelegUtility R u := Iff.rfl

lemma IsRichterPelegMultiUtility.isMultiUtility {R : X → X → Prop} {U : Set (X → ℝ)}
    (hU : IsRichterPelegMultiUtility R U) : IsMultiUtility R U := hU.1

lemma IsRichterPelegMultiUtility.isRichterPelegUtility {R : X → X → Prop} {U : Set (X → ℝ)}
    (hU : IsRichterPelegMultiUtility R U) {u : X → ℝ} (hu : u ∈ U) :
    IsRichterPelegUtility R u := hU.2 u hu

/-- Under `Order.IsRichterPelegMultiUtility R U` with $U$ nonempty, strict preference
$R(x, y) \wedge \neg R(y, x)$ is equivalent to $u(x) < u(y)$ for all $u \in U$. -/
theorem IsRichterPelegMultiUtility.strict_iff_forall_lt {R : X → X → Prop} {U : Set (X → ℝ)}
    (hU : IsRichterPelegMultiUtility R U) (hne : U.Nonempty) {x y : X} :
    R x y ∧ ¬ R y x ↔ ∀ u ∈ U, u x < u y := by
  refine ⟨fun hxy u hu ↦ (hU.2 u hu).lt_of_strict hxy, fun hlt ↦ ⟨?_, ?_⟩⟩
  · exact (hU.1.2 x y).mpr fun u hu ↦ (hlt u hu).le
  · obtain ⟨u₀, hu₀⟩ := hne
    exact fun hyx ↦ not_le_of_gt (hlt u₀ hu₀) ((hU.1.2 y x).mp hyx u₀ hu₀)

/-- On a partially ordered set $X$, a family $U \subseteq (X \to \mathbb{R})$ is a bijective
Richter--Peleg multi-utility representation if $U$ is a Richter--Peleg multi-utility for
$(\cdot \le \cdot)$ and each $u \in U$ maps $X$ bijectively onto
$\{1, \dots, \mathrm{Nat.card}\,X\} \subseteq \mathbb{R}$. -/
def IsBijectiveRichterPelegMultiUtility [PartialOrder X] (U : Set (X → ℝ)) : Prop :=
  IsRichterPelegMultiUtility (· ≤ ·) U ∧
    ∀ u ∈ U, Set.BijOn u Set.univ ((Nat.cast : ℕ → ℝ) '' Set.Icc 1 (Nat.card X))

lemma isBijectiveRichterPelegMultiUtility_def [PartialOrder X] (U : Set (X → ℝ)) :
    IsBijectiveRichterPelegMultiUtility U =
      (IsRichterPelegMultiUtility (· ≤ ·) U ∧
        ∀ u ∈ U, Set.BijOn u Set.univ ((Nat.cast : ℕ → ℝ) '' Set.Icc 1 (Nat.card X))) := by rfl

@[simp, grind =] lemma isBijectiveRichterPelegMultiUtility_iff [PartialOrder X]
    {U : Set (X → ℝ)} :
    IsBijectiveRichterPelegMultiUtility U ↔
      IsRichterPelegMultiUtility (· ≤ ·) U ∧
        ∀ u ∈ U, Set.BijOn u Set.univ ((Nat.cast : ℕ → ℝ) '' Set.Icc 1 (Nat.card X)) := Iff.rfl

lemma IsBijectiveRichterPelegMultiUtility.isRichterPelegMultiUtility [PartialOrder X]
    {U : Set (X → ℝ)} (hU : IsBijectiveRichterPelegMultiUtility U) :
    IsRichterPelegMultiUtility (· ≤ ·) U := hU.1

lemma IsBijectiveRichterPelegMultiUtility.bijOn [PartialOrder X]
    {U : Set (X → ℝ)} (hU : IsBijectiveRichterPelegMultiUtility U) {u : X → ℝ} (hu : u ∈ U) :
    Set.BijOn u Set.univ ((Nat.cast : ℕ → ℝ) '' Set.Icc 1 (Nat.card X)) := hU.2 u hu

/-- Every member of a bijective Richter--Peleg multi-utility is injective on $X$. -/
theorem IsBijectiveRichterPelegMultiUtility.injective [PartialOrder X]
    {U : Set (X → ℝ)} (hU : IsBijectiveRichterPelegMultiUtility U) {u : X → ℝ} (hu : u ∈ U) :
    Function.Injective u :=
  fun _ _ hxy ↦ (hU.2 u hu).injOn (Set.mem_univ _) (Set.mem_univ _) hxy

/-- Integer-gap property of bijective Richter--Peleg utilities: whenever $u \in U$ satisfies
$u(x) < u(y)$, one has $u(x) + 1 \le u(y)$. -/
theorem IsBijectiveRichterPelegMultiUtility.add_one_le_of_lt [PartialOrder X]
    {U : Set (X → ℝ)} (hU : IsBijectiveRichterPelegMultiUtility U) {u : X → ℝ} (hu : u ∈ U)
    {x y : X} (hlt : u x < u y) : u x + 1 ≤ u y := by
  obtain ⟨m, _, hmx⟩ := (hU.2 u hu).mapsTo (Set.mem_univ x)
  obtain ⟨n, _, hny⟩ := (hU.2 u hu).mapsTo (Set.mem_univ y)
  rw [← hmx, ← hny] at hlt ⊢
  exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hlt)

private structure LinCarrier (α : Type*) (s : α → α → Prop) where
  ofVal ::
  val : α

private noncomputable def rankUtilityOfLinearExtension [PartialOrder X] [Fintype X]
    (s : X → X → Prop) (hs : IsLinearOrder X s) (hle : ∀ ⦃x y : X⦄, x ≤ y → s x y) :
    {u : X → ℝ // (∀ x y : X, s x y ↔ u x ≤ u y) ∧ IsRichterPelegUtility (· ≤ ·) u ∧
      Set.BijOn u Set.univ ((Nat.cast : ℕ → ℝ) '' Set.Icc 1 (Nat.card X))} := by
  let eqv : LinCarrier X s ≃ X := ⟨LinCarrier.val, LinCarrier.ofVal, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  let ft : Fintype (LinCarrier X s) := Fintype.ofEquiv X eqv.symm
  have hcard : @Fintype.card (LinCarrier X s) ft = Fintype.card X :=
    Fintype.card_of_bijective eqv.bijective
  let lo : LinearOrder (LinCarrier X s) :=
    { le := fun a b ↦ s a.val b.val
      le_refl := fun a ↦ hs.toIsPartialOrder.toIsPreorder.toRefl.refl a.val
      le_trans := fun a b c hab hbc ↦
        hs.toIsPartialOrder.toIsPreorder.toIsTrans.trans a.val b.val c.val hab hbc
      le_antisymm := fun a b hab hba ↦
        congrArg LinCarrier.ofVal (hs.toIsPartialOrder.toAntisymm.antisymm a.val b.val hab hba)
      le_total := fun a b ↦ hs.toTotal.total a.val b.val
      toDecidableLE := Classical.decRel _ }
  let iso : @OrderIso (LinCarrier X s) (Fin (Fintype.card X)) lo.toLE _ :=
    (@Fintype.orderIsoFinOfCardEq (LinCarrier X s) lo ft (Fintype.card X) hcard).symm
  let u : X → ℝ := fun x ↦ ((iso ⟨x⟩ : ℕ) + 1 : ℝ)
  have hs_iff : ∀ x y : X, s x y ↔ u x ≤ u y := by
    intro x y
    change (⟨x⟩ : LinCarrier X s) ≤ ⟨y⟩ ↔ ((iso ⟨x⟩ : ℕ) + 1 : ℝ) ≤ ((iso ⟨y⟩ : ℕ) + 1 : ℝ)
    rw [← iso.le_iff_le, Fin.le_def, ← Nat.cast_le (α := ℝ), add_le_add_iff_right]
  have hrp : IsRichterPelegUtility (· ≤ ·) u := by
    refine isRichterPelegUtility_iff.mpr
      ⟨isIsotonic_iff.mpr fun x y hxy ↦ (hs_iff x y).mp (hle hxy), fun x y ⟨hxy, hnyx⟩ ↦ ?_⟩
    have hsxy : s x y := hle hxy
    have hnsyx : ¬ s y x := fun hsyx ↦
      hnyx (by rw [hs.toIsPartialOrder.toAntisymm.antisymm x y hsxy hsyx])
    exact lt_iff_le_not_ge.mpr ⟨(hs_iff x y).mp hsxy, fun huyx ↦ hnsyx ((hs_iff y x).mpr huyx)⟩
  have hbij : Set.BijOn u Set.univ ((Nat.cast : ℕ → ℝ) '' Set.Icc 1 (Nat.card X)) := by
    rw [Nat.card_eq_fintype_card]
    refine ⟨fun x _ ↦
        ⟨(iso ⟨x⟩ : ℕ) + 1, ⟨by omega, Nat.succ_le_of_lt (iso ⟨x⟩).isLt⟩, by simp [u]⟩,
      fun x _ y _ hxy ↦ ?_, fun r hr ↦ ?_⟩
    · have hcast : ((iso ⟨x⟩ : ℕ) : ℝ) = ((iso ⟨y⟩ : ℕ) : ℝ) := by dsimp only [u] at hxy; linarith
      exact congrArg LinCarrier.val (iso.injective (Fin.ext (Nat.cast_injective hcast)))
    · obtain ⟨m, ⟨hm1, hmn⟩, rfl⟩ := hr
      let j : Fin (Fintype.card X) := ⟨m - 1, by omega⟩
      refine ⟨(iso.symm j).val, Set.mem_univ _, ?_⟩
      have hj : iso ⟨(iso.symm j).val⟩ = j := iso.apply_symm_apply j
      dsimp only [u]; rw [hj]
      exact_mod_cast (by omega : m - 1 + 1 = m)
  exact ⟨u, hs_iff, hrp, hbij⟩

private lemma exists_linearOrder_separating [PartialOrder X] {a b : X} (hab : ¬ a ≤ b) :
    ∃ s : X → X → Prop, IsLinearOrder X s ∧ (∀ ⦃x y : X⦄, x ≤ y → s x y) ∧ s b a := by
  let r' : X → X → Prop := fun x y ↦ x ≤ y ∨ (x ≤ b ∧ a ≤ y)
  have hr' : IsPartialOrder X r' :=
    { refl := fun x ↦ Or.inl (le_refl x)
      trans := by
        rintro x y z (hxy | ⟨hxb, hay⟩) (hyz | ⟨hyb, haz⟩)
        · exact Or.inl (hxy.trans hyz)
        · exact Or.inr ⟨hxy.trans hyb, haz⟩
        · exact Or.inr ⟨hxb, hay.trans hyz⟩
        · exact Or.inr ⟨hxb, haz⟩
      antisymm := by
        rintro x y (hxy | ⟨hxb, hay⟩) (hyx | ⟨hyb, hax⟩)
        · exact le_antisymm hxy hyx
        · exact False.elim (hab (hax.trans (hxy.trans hyb)))
        · exact False.elim (hab (hay.trans (hyx.trans hxb)))
        · exact False.elim (hab (hay.trans hyb)) }
  obtain ⟨s, hs, hrs⟩ := @extend_partialOrder X r' hr'
  exact ⟨s, hs, fun x y hxy ↦ hrs x y (Or.inl hxy), hrs b a (Or.inr ⟨le_refl b, le_refl a⟩)⟩

/-- **Finite Bijective Richter--Peleg Multi-Utility Existence with Quantitative Bound**: every
finite partially ordered set $X$ of cardinality $n = |X|$ admits a nonempty finite family
$u : \mathrm{Fin}\,k \to X \to \mathbb{R}$ with $0 < k \le 1 + n(n - 1)$ whose range is a bijective
Richter--Peleg multi-utility representation onto $\{1, \dots, n\}$. -/
theorem exists_finite_bijectiveRichterPelegMultiUtility_card_le (X : Type*) [PartialOrder X]
    [Finite X] :
    ∃ (k : ℕ) (_ : 0 < k) (_ : k ≤ 1 + Nat.card X * (Nat.card X - 1)) (u : Fin k → X → ℝ),
      IsBijectiveRichterPelegMultiUtility (Set.range u) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let Incomp := {p : X × X // ¬ p.1 ≤ p.2}
  let Idx := Option Incomp
  let k : ℕ := Fintype.card Idx
  let eIdx : Fin k ≃ Idx := (Fintype.equivFin Idx).symm
  have hk_le : k ≤ 1 + Nat.card X * (Nat.card X - 1) := by
    let emb : X ⊕ Incomp → X × X := Sum.elim (fun x ↦ (x, x)) Subtype.val
    have hemb : Function.Injective emb := by
      rintro (x | p) (y | q) h
      · exact congrArg Sum.inl (Prod.mk.inj h).1
      · exact False.elim (q.property ((Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2 ▸ le_refl x))
      · exact False.elim (p.property ((Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2 ▸ le_refl y))
      · exact congrArg Sum.inr (Subtype.ext h)
    have hsum_le : Fintype.card X + Fintype.card Incomp ≤ Fintype.card X * Fintype.card X := by
      simpa [Fintype.card_sum, Fintype.card_prod] using Fintype.card_le_of_injective emb hemb
    have hinc_le : Fintype.card Incomp ≤ Fintype.card X * (Fintype.card X - 1) := by
      rw [Nat.mul_sub_one]; omega
    change Fintype.card (Option Incomp) ≤ _
    rw [Fintype.card_option, Nat.card_eq_fintype_card]
    omega
  obtain ⟨s₀, hs₀, hle₀⟩ := extend_partialOrder ((· ≤ ·) : X → X → Prop)
  choose sSep hsSep hleSep hbaSep using fun p : Incomp ↦ exists_linearOrder_separating p.property
  let g : Idx → X → ℝ := fun
    | none => (rankUtilityOfLinearExtension s₀ hs₀ fun _ _ h ↦ hle₀ _ _ h).val
    | some p => (rankUtilityOfLinearExtension (sSep p) (hsSep p) (hleSep p)).val
  have hg_rp : ∀ idx : Idx, IsRichterPelegUtility (· ≤ ·) (g idx) := by
    rintro (_ | p)
    · exact (rankUtilityOfLinearExtension s₀ hs₀ fun _ _ h ↦ hle₀ _ _ h).property.2.1
    · exact (rankUtilityOfLinearExtension (sSep p) (hsSep p) (hleSep p)).property.2.1
  have hg_bij : ∀ idx : Idx,
      Set.BijOn (g idx) Set.univ ((Nat.cast : ℕ → ℝ) '' Set.Icc 1 (Nat.card X)) := by
    rintro (_ | p)
    · exact (rankUtilityOfLinearExtension s₀ hs₀ fun _ _ h ↦ hle₀ _ _ h).property.2.2
    · exact (rankUtilityOfLinearExtension (sSep p) (hsSep p) (hleSep p)).property.2.2
  let u : Fin k → X → ℝ := fun i ↦ g (eIdx i)
  refine ⟨k, Fintype.card_pos, hk_le, u, ⟨IsMultiUtility.of_forall_iff fun x y ↦ ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro hxy _ ⟨i, rfl⟩; exact (hg_rp (eIdx i)).le_of_rel hxy
  · intro hle
    by_contra hxy
    let p : Incomp := ⟨(x, y), hxy⟩
    let i : Fin k := eIdx.symm (some p)
    have hxy_le : g (some p) x ≤ g (some p) y := by
      have hi_eq : u i = g (some p) := by simp [u, i]
      exact hi_eq ▸ hle (u i) ⟨i, rfl⟩
    have hsxy : sSep p x y :=
      ((rankUtilityOfLinearExtension (sSep p) (hsSep p) (hleSep p)).property.1 x y).mpr hxy_le
    exact hxy ((hsSep p).toIsPartialOrder.toAntisymm.antisymm x y hsxy (hbaSep p) ▸ le_refl x)
  · rintro _ ⟨i, rfl⟩; exact hg_rp (eIdx i)
  · rintro _ ⟨i, rfl⟩; exact hg_bij (eIdx i)

/-- **Finite Bijective Richter--Peleg Multi-Utility Existence Theorem**: every finite partially
ordered set $X$ admits a nonempty finite family $u : \mathrm{Fin}\,k \to X \to \mathbb{R}$ ($k > 0$)
whose range is a bijective Richter--Peleg multi-utility representation onto
$\{1, \dots, \mathrm{Nat.card}\,X\}$. -/
theorem exists_finite_bijectiveRichterPelegMultiUtility (X : Type*) [PartialOrder X] [Finite X] :
    ∃ (k : ℕ) (_ : 0 < k) (u : Fin k → X → ℝ),
      IsBijectiveRichterPelegMultiUtility (Set.range u) := by
  obtain ⟨k, hk, _, u, hu⟩ := exists_finite_bijectiveRichterPelegMultiUtility_card_le X
  exact ⟨k, hk, u, hu⟩

end MultiUtility

/-! ### Antichains, finite preorder width, and near-completeness under chain covers -/

section PreorderWidth

variable {X : Type*}

/-- A binary relation $R$ on $X$ has finite preorder width $n \in \mathbb{N}$ if every `IsAntichain`
subset is finite of cardinality at most $n$ and at least one finite antichain attains cardinality
$n$. -/
def HasPreorderWidth (R : X → X → Prop) (n : ℕ) : Prop :=
  (∀ s : Set X, IsAntichain R s → s.Finite ∧ s.ncard ≤ n) ∧
    ∃ s : Set X, s.Finite ∧ IsAntichain R s ∧ s.ncard = n

lemma hasPreorderWidth_def (R : X → X → Prop) (n : ℕ) :
    HasPreorderWidth R n =
      ((∀ s : Set X, IsAntichain R s → s.Finite ∧ s.ncard ≤ n) ∧
        ∃ s : Set X, s.Finite ∧ IsAntichain R s ∧ s.ncard = n) := by rfl

@[simp, grind =] lemma hasPreorderWidth_iff {R : X → X → Prop} {n : ℕ} :
    HasPreorderWidth R n ↔
      (∀ s : Set X, IsAntichain R s → s.Finite ∧ s.ncard ≤ n) ∧
        ∃ s : Set X, s.Finite ∧ IsAntichain R s ∧ s.ncard = n := Iff.rfl

/-- Preorder width is unique whenever it exists. -/
theorem HasPreorderWidth.eq_of_hasPreorderWidth {R : X → X → Prop} {m n : ℕ}
    (hm : HasPreorderWidth R m) (hn : HasPreorderWidth R n) : m = n := by
  obtain ⟨hmb, s, _, hs, hsm⟩ := hm
  obtain ⟨hnb, t, _, ht, htn⟩ := hn
  exact le_antisymm (hsm ▸ (hnb s hs).2) (htn ▸ (hmb t ht).2)

/-- On a nonempty carrier $X$, any finite preorder width is at least $1$. -/
lemma HasPreorderWidth.one_le [Nonempty X] {R : X → X → Prop} {n : ℕ}
    (hn : HasPreorderWidth R n) : 1 ≤ n := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  simpa using (hn.1 {x₀} (IsAntichain.singleton (r := R) (a := x₀))).2

/-- A binary relation $R$ on $X$ is near-complete if it admits some finite preorder width
$n \in \mathbb{N}$. -/
def IsNearCompletePreorder (R : X → X → Prop) : Prop := ∃ n : ℕ, HasPreorderWidth R n

lemma isNearCompletePreorder_def (R : X → X → Prop) :
    IsNearCompletePreorder R = ∃ n : ℕ, HasPreorderWidth R n := by rfl

@[simp, grind =] lemma isNearCompletePreorder_iff {R : X → X → Prop} :
    IsNearCompletePreorder R ↔ ∃ n : ℕ, HasPreorderWidth R n := Iff.rfl

/-- A relation $R$ is near-complete if and only if there is a uniform finite bound $m \in
\mathbb{N}$ on the size of all $R$-antichains. -/
theorem isNearCompletePreorder_iff_exists_bound (R : X → X → Prop) :
    IsNearCompletePreorder R ↔
      ∃ m : ℕ, ∀ s : Set X, IsAntichain R s → s.Finite ∧ s.ncard ≤ m := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.1⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  classical
  let P : ℕ → Prop := fun k ↦ ∃ s : Set X, s.Finite ∧ IsAntichain R s ∧ s.ncard = k
  have hP0 : P 0 := ⟨∅, Set.finite_empty, IsAntichain.empty, Set.ncard_empty X⟩
  let n : ℕ := Nat.findGreatest P m
  refine ⟨n, ⟨fun s hs ↦ ?_, Nat.findGreatest_spec (Nat.zero_le m) hP0⟩⟩
  obtain ⟨hs_fin, hs_le⟩ := hm s hs
  exact ⟨hs_fin, Nat.le_findGreatest hs_le ⟨s, hs_fin, hs, rfl⟩⟩

/-- **Chain-Cover Antichain Bound**: if $X$ is covered by $m$ pairwise $R$-comparable subsets
$C_0, \dots, C_{m-1}$, then every $R$-antichain $s \subseteq X$ is finite and satisfies
$|s| \le m$. -/
theorem antichain_finite_and_ncard_le_of_chain_cover {R : X → X → Prop} {m : ℕ}
    {C : Fin m → Set X} (hcov : (⋃ i : Fin m, C i) = Set.univ)
    (hchain : ∀ i : Fin m, (C i).Pairwise fun x y ↦ R x y ∨ R y x)
    {s : Set X} (hs : IsAntichain R s) : s.Finite ∧ s.ncard ≤ m := by
  have hmem : ∀ x : s, ∃ i : Fin m, x.val ∈ C i :=
    fun x ↦ Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x.val)
  choose idx hidx using hmem
  have hinj : Function.Injective idx := by
    intro x y hxy
    by_contra hne
    have hval_ne : x.val ≠ y.val := Subtype.coe_ne_coe.mpr hne
    have hcomp : R x.val y.val ∨ R y.val x.val := hchain (idx x) (hidx x) (hxy ▸ hidx y) hval_ne
    exact hcomp.elim (hs x.property y.property hval_ne) (hs y.property x.property hval_ne.symm)
  have _ : Finite s := Finite.of_injective idx hinj
  refine ⟨Set.toFinite s, ?_⟩
  rw [Set.ncard_def, ← Nat.card_fin m]
  exact Nat.card_le_card_of_injective idx hinj

/-- Any relation $R$ admitting a finite cover by $m$ pairwise $R$-comparable subsets is
near-complete. -/
theorem isNearCompletePreorder_of_chain_cover {R : X → X → Prop} {m : ℕ}
    {C : Fin m → Set X} (hcov : (⋃ i : Fin m, C i) = Set.univ)
    (hchain : ∀ i : Fin m, (C i).Pairwise fun x y ↦ R x y ∨ R y x) :
    IsNearCompletePreorder R :=
  (isNearCompletePreorder_iff_exists_bound R).mpr
    ⟨m, fun _ hs ↦ antichain_finite_and_ncard_le_of_chain_cover hcov hchain hs⟩

/-- On a nonempty carrier $X$, a cover by $m$ pairwise $R$-comparable subsets yields an exact
finite preorder width $n$ satisfying $1 \le n \le m$. -/
theorem exists_hasPreorderWidth_of_chain_cover [Nonempty X] {R : X → X → Prop} {m : ℕ}
    {C : Fin m → Set X} (hcov : (⋃ i : Fin m, C i) = Set.univ)
    (hchain : ∀ i : Fin m, (C i).Pairwise fun x y ↦ R x y ∨ R y x) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧ HasPreorderWidth R n := by
  obtain ⟨n, hn⟩ := isNearCompletePreorder_of_chain_cover hcov hchain
  obtain ⟨s, _, hs, rfl⟩ := hn.2
  exact ⟨s.ncard, hn.one_le, (antichain_finite_and_ncard_le_of_chain_cover hcov hchain hs).2, hn⟩

/-- Every total relation on a nonempty type has preorder width $1$. -/
theorem hasPreorderWidth_one_of_stdTotal [Nonempty X] (R : X → X → Prop) [Std.Total R] :
    HasPreorderWidth R 1 := by
  have hcov : (⋃ _ : Fin 1, (Set.univ : Set X)) = Set.univ := Set.iUnion_const Set.univ
  have hchain : ∀ _ : Fin 1, (Set.univ : Set X).Pairwise fun x y ↦ R x y ∨ R y x :=
    fun _ x _ y _ _ ↦ total_of R x y
  obtain ⟨n, h1, hm, hn⟩ := exists_hasPreorderWidth_of_chain_cover hcov hchain
  exact le_antisymm hm h1 ▸ hn

end PreorderWidth

/-! ### Concrete separation witnesses on finite posets -/

section SeparationWitnesses

/-- Concrete two-function bijective Richter--Peleg multi-utility on the $2$-element discrete poset
$\mathrm{Unit} \oplus \mathrm{Unit}$ taking values in $\{1, 2\}$. -/
theorem isBijectiveRichterPelegMultiUtility_sum_unit :
    IsBijectiveRichterPelegMultiUtility
      ({Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 2),
        Sum.elim (fun _ : Unit ↦ (2 : ℝ)) (fun _ ↦ 1)} : Set (Unit ⊕ Unit → ℝ)) := by
  let u₁ : Unit ⊕ Unit → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)
  let u₂ : Unit ⊕ Unit → ℝ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 1)
  have hcard : Nat.card (Unit ⊕ Unit) = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have himg : ((Nat.cast : ℕ → ℝ) '' Set.Icc 1 (Nat.card (Unit ⊕ Unit))) = {1, 2} := by
    rw [hcard]; ext r
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩
      rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨1, ⟨le_rfl, by omega⟩, by norm_num⟩
      · exact ⟨2, ⟨by omega, le_rfl⟩, by norm_num⟩
  have hsm : ∀ v : Unit ⊕ Unit → ℝ, StrictMono v := by
    rintro v (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hlt
    · exact False.elim (lt_irrefl _ hlt)
    · exact False.elim (Sum.not_inl_le_inr hlt.le)
    · exact False.elim (Sum.not_inr_le_inl hlt.le)
    · exact False.elim (lt_irrefl _ hlt)
  refine ⟨⟨IsMultiUtility.of_forall_iff fun x y ↦ ?_, ?_⟩, ?_⟩
  · rcases x with ⟨⟩ | ⟨⟩ <;> rcases y with ⟨⟩ | ⟨⟩
    · simp
    · refine ⟨fun h ↦ False.elim (Sum.not_inl_le_inr h), fun h ↦ ?_⟩
      have h2 := h u₂ (Or.inr rfl)
      norm_num [u₂] at h2
    · refine ⟨fun h ↦ False.elim (Sum.not_inr_le_inl h), fun h ↦ ?_⟩
      have h1 := h u₁ (Or.inl rfl)
      norm_num [u₁] at h1
    · simp
  · rintro u (rfl | rfl) <;> exact isRichterPelegUtility_le_iff_strictMono.mpr (hsm _)
  · rw [himg]
    rintro u (rfl | rfl)
    · refine ⟨?_, ?_, ?_⟩
      · rintro (⟨⟩ | ⟨⟩) _ <;> simp
      · rintro (⟨⟩ | ⟨⟩) _ (⟨⟩ | ⟨⟩) _ h <;> first | rfl | norm_num [u₁] at h
      · rintro r (rfl | rfl)
        · exact ⟨Sum.inl (), Set.mem_univ _, rfl⟩
        · exact ⟨Sum.inr (), Set.mem_univ _, rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      · rintro (⟨⟩ | ⟨⟩) _ <;> simp
      · rintro (⟨⟩ | ⟨⟩) _ (⟨⟩ | ⟨⟩) _ h <;> first | rfl | norm_num [u₂] at h
      · rintro r (rfl | rfl)
        · exact ⟨Sum.inr (), Set.mem_univ _, rfl⟩
        · exact ⟨Sum.inl (), Set.mem_univ _, rfl⟩

/-- No singleton utility family $\{u\}$ can represent the $2$-element discrete poset
$\mathrm{Unit} \oplus \mathrm{Unit}$ as a multi-utility. -/
theorem not_exists_singleton_isMultiUtility_sum_unit :
    ¬ ∃ u : Unit ⊕ Unit → ℝ, IsMultiUtility (· ≤ ·) {u} := by
  rintro ⟨u, hu⟩
  rcases le_total (u (Sum.inl ())) (u (Sum.inr ())) with h | h
  · exact Sum.not_inl_le_inr
      ((hu.rel_iff_forall_le).mpr fun v hv ↦ by rwa [Set.mem_singleton_iff.mp hv])
  · exact Sum.not_inr_le_inl
      ((hu.rel_iff_forall_le).mpr fun v hv ↦ by rwa [Set.mem_singleton_iff.mp hv])

/-- The $2$-element discrete poset $\mathrm{Unit} \oplus \mathrm{Unit}$ has exact preorder width
$2$. -/
theorem hasPreorderWidth_two_sum_unit :
    HasPreorderWidth (· ≤ · : Unit ⊕ Unit → Unit ⊕ Unit → Prop) 2 := by
  have hcard : (Set.univ : Set (Unit ⊕ Unit)).ncard = 2 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide
  refine ⟨fun s _ ↦ ⟨Set.toFinite s, (Set.ncard_le_ncard (Set.subset_univ s)).trans_eq hcard⟩,
    Set.univ, Set.finite_univ, ?_, hcard⟩
  rintro (⟨⟩ | ⟨⟩) _ (⟨⟩ | ⟨⟩) _ hne
  · exact False.elim (hne rfl)
  · exact Sum.not_inl_le_inr
  · exact Sum.not_inr_le_inl
  · exact False.elim (hne rfl)

/-- Separation witness on $\mathrm{Fin}\,2$: adding a constant function to a strictly monotone
utility yields an `Order.IsMultiUtility` family that is not an `Order.IsRichterPelegMultiUtility`
family. -/
theorem exists_isMultiUtility_not_isRichterPelegMultiUtility_fin_two :
    ∃ U : Set (Fin 2 → ℝ),
      IsMultiUtility (· ≤ ·) U ∧ ¬ IsRichterPelegMultiUtility (· ≤ ·) U := by
  let u₁ : Fin 2 → ℝ := fun i ↦ (i : ℕ)
  let u₂ : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨{u₁, u₂}, IsMultiUtility.of_forall_iff fun i j ↦ ⟨fun hij u hu ↦ ?_, fun h ↦ ?_⟩, ?_⟩
  · rcases hu with rfl | rfl
    · exact Nat.cast_le.mpr hij
    · exact le_rfl
  · exact Nat.cast_le.mp (h u₁ (Or.inl rfl))
  · intro hrp
    have hlt : u₂ 0 < u₂ 1 :=
      (hrp.isRichterPelegUtility (Or.inr rfl)).lt_of_strict (x := (0 : Fin 2)) (y := 1) (by decide)
    norm_num [u₂] at hlt

end SeparationWitnesses

end Order
