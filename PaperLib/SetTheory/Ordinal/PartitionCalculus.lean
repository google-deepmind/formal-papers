module

public import PaperLib.SetTheory.Cardinal.PartitionCalculus
public import Mathlib.SetTheory.Ordinal.Principal

import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.ToNat

/-!
# Ordinal Partition Calculus, Strong Order Types, and Indecomposable Decompositions

This module develops the ordinal partition calculus on canonical `Ordinal.{u}` and well-ordered
carrier types (`Ordinal.ToType`, arbitrary `[LinearOrder X] [WellFoundedLT X]`):

1. **Ordinal partition relations**: `Ordinal.PartitionArrow α targets n`
   ($\alpha \longrightarrow (\beta_0, \ldots, \beta_{k-1})^n$) and its binary specialization
   `Ordinal.PartitionArrow₂ α β γ` ($\alpha \longrightarrow (\beta, \gamma)^2$), together with
   order-isomorphism invariance across arbitrary well-ordered types of order type $\alpha$,
   `≤`-target characterizations, monotonicity, color symmetry, and boundary laws.
2. **Classical ordinal partition theorems**: the infinite Ramsey arrow
   $\omega \longrightarrow (\omega, \omega)^2$,
   trivial pairs $\alpha \longrightarrow (\alpha, 2)^2$,
   the Sierpiński–Erdős cardinal obstruction
   $\alpha \not\longrightarrow (|\alpha| + 1, \omega)^2$,
   and the decomposability obstruction
   $\neg \mathrm{IsPrincipal}\ (\cdot + \cdot)\ \alpha \implies
     \alpha \not\longrightarrow (\alpha, 3)^2$.
3. **Order-type decompositions and strongness**: concatenated unions
   `Ordinal.typeLT_union_of_forall_lt`, additively indecomposable tail extraction
   (`Ordinal.IsPrincipal.exists_subset_typeLT_eq_and_forall_lt`), and the Cantor-normal-form
   strong-order-type decomposition (`Ordinal.exists_list_isPrincipal_add_orderType`).

## Main declarations

- `Ordinal.PartitionArrow`, `Ordinal.partitionArrow_def`, `Ordinal.partitionArrow_iff`,
  `Ordinal.partitionArrow_iff_le`, `Ordinal.partitionArrow_iff_wellOrder`,
  `Ordinal.PartitionArrow.mono_left`, `Ordinal.PartitionArrow.mono_right`.
- `Ordinal.PartitionArrow₂`, `Ordinal.partitionArrow₂_def`, `Ordinal.partitionArrow₂_iff`,
  `Ordinal.partitionArrow₂_iff_le`, `Ordinal.partitionArrow₂_iff_wellOrder`,
  `Ordinal.PartitionArrow₂.symm`, `Ordinal.partitionArrow₂_comm`,
  `Ordinal.PartitionArrow₂.mono_left`, `Ordinal.PartitionArrow₂.mono_right`,
  `Ordinal.PartitionArrow₂.mono_left_target`, `Ordinal.PartitionArrow₂.mono_right_target`.
- `Ordinal.partitionArrow_omega0`, `Ordinal.partitionArrow₂_omega0_omega0`,
  `Ordinal.partitionArrow₂_self_two`, `Ordinal.partitionArrow₂_two_self`,
  `Ordinal.not_partitionArrow₂_card_succ_omega0`,
  `Ordinal.not_partitionArrow₂_self_three_of_not_isPrincipal_add`.
- `Ordinal.IsPrincipal.exists_subset_typeLT_eq_and_forall_lt`,
  `Ordinal.exists_list_isPrincipal_add_orderType`.

## References

* Lawrence C. Paulson, *A Formalised Theorem in the Partition Calculus*, arXiv:2104.11613 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set
open scoped Cardinal Ordinal

universe u

namespace Ordinal

section OrderTypeHelpers

/-- Order-type monotonicity: subsets of a well-ordered type have smaller-or-equal order type. -/
lemma typeLT_subset_le {X : Type u} [LinearOrder X] [WellFoundedLT X] {S T : Set X} (hST : S ⊆ T) :
    typeLT S ≤ typeLT T :=
  type_mono hST

/-- The order type of `Set.univ : Set X` equals `typeLT X`. -/
lemma typeLT_univ (X : Type u) [LinearOrder X] [WellFoundedLT X] :
    typeLT (Set.univ : Set X) = typeLT X := by
  let iso : (Set.univ : Set X) ≃o X :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact type_eq.mpr ⟨iso.toRelIsoLT⟩

/-- Every subset of `α.ToType` has order type at most `α`. -/
lemma typeLT_le_of_subset_toType {α : Ordinal.{u}} (S : Set α.ToType) : typeLT S ≤ α :=
  (type_set_le S).trans_eq (type_toType α)

/-- Order isomorphism between two subsets `S ⊆ X` and `e '' S ⊆ Y` induced by an `OrderIso`. -/
private noncomputable def orderIsoImage {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    (e : X ≃o Y) (S : Set X) : S ≃o (e '' S : Set Y) where
  toFun x := ⟨e x.val, x.val, x.property, rfl⟩
  invFun y := ⟨e.symm y.val, by
    obtain ⟨x, hx, hxy⟩ := y.property
    have hEq : e.symm y.val = x := by rw [← hxy, e.symm_apply_apply]
    rwa [hEq]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := fun {_ _} ↦ e.le_iff_le

/-- Image under an `OrderIso` preserves the order type of subsets. -/
lemma typeLT_image_orderIso {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    [WellFoundedLT X] [WellFoundedLT Y] (e : X ≃o Y) (S : Set X) :
    typeLT (e '' S : Set Y) = typeLT S :=
  (type_eq.mpr ⟨(orderIsoImage e S).toRelIsoLT⟩).symm

/-- Splitting a subset `H : Set X` at `β ≤ typeLT H` into an initial segment `H₁` of order type
`β` and its remainder `H₂ = H \ H₁`, with every element of `H₁` strictly below every element of
`H₂`. -/
lemma exists_split_typeLT_eq {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {H : Set X} {β : Ordinal.{u}} (hβ : β ≤ typeLT H) :
    ∃ H₁ ⊆ H, typeLT H₁ = β ∧ ∀ x ∈ H₁, ∀ y ∈ H \ H₁, x < y := by
  rcases hβ.eq_or_lt with rfl | hlt
  · exact ⟨H, Subset.rfl, rfl, fun _ _ _ hy ↦ False.elim (hy.2 hy.1)⟩
  · let x₀ : H := enum (α := H) (· < ·) ⟨β, hlt⟩
    let H₁ : Set X := {x ∈ H | x < x₀.val}
    refine ⟨H₁, fun _ hx ↦ hx.1, ?_, fun x hx y hy ↦ ?_⟩
    · let iso : H₁ ≃o Iio x₀ :=
        { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩
          invFun := fun y ↦ ⟨y.val.val, y.val.property, y.property⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          map_rel_iff' := Iff.rfl }
      rw [type_eq.mpr ⟨iso.toRelIsoLT⟩, type_Iio_lt]
      exact typein_enum (· < ·) hlt
    · have hyH : y ∈ H := hy.1
      have hnot : ¬ (y < x₀.val) := fun hlt' ↦ hy.2 ⟨hyH, hlt'⟩
      exact hx.2.trans_le (not_lt.mp hnot)

/-- If `β ≤ typeLT H`, then `H` contains a subset `H' ⊆ H` of order type `β`. -/
lemma exists_subset_typeLT_eq_of_le {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {H : Set X} {β : Ordinal.{u}} (hβ : β ≤ typeLT H) :
    ∃ H' ⊆ H, typeLT H' = β := by
  obtain ⟨H₁, hsub, htp, -⟩ := exists_split_typeLT_eq hβ
  exact ⟨H₁, hsub, htp⟩

/-- Concatenation formula: if `S` and `T` are subsets of a well-ordered type with `∀ x ∈ S,
∀ y ∈ T, x < y`, then `typeLT (S ∪ T : Set X) = typeLT S + typeLT T`. -/
lemma typeLT_union_of_forall_lt {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {S T : Set X} (hST : ∀ x ∈ S, ∀ y ∈ T, x < y) :
    typeLT (S ∪ T : Set X) = typeLT S + typeLT T := by
  classical
  have hdisj : Disjoint S T := Set.disjoint_left.mpr fun x hxS hxT ↦ (hST x hxS x hxT).false
  let f : S ⊕ₗ T → (S ∪ T : Set X)
    | Sum.inl x => ⟨x.val, Or.inl x.property⟩
    | Sum.inr y => ⟨y.val, Or.inr y.property⟩
  let g : (S ∪ T : Set X) → S ⊕ₗ T := fun z ↦
    if hz : z.val ∈ S then Sum.inl ⟨z.val, hz⟩ else Sum.inr ⟨z.val, z.property.resolve_left hz⟩
  let iso : S ⊕ₗ T ≃o (S ∪ T : Set X) :=
    { toFun := f
      invFun := g
      left_inv := by
        rintro (x | y)
        · dsimp only [f, g]
          simp [x.property]
          rfl
        · have hy : y.val ∉ S := fun hx ↦ hdisj.le_bot ⟨hx, y.property⟩
          dsimp only [f, g]
          simp [hy]
          rfl
      right_inv := fun z ↦ by
        dsimp only [f, g]
        by_cases hz : z.val ∈ S <;> simp [hz]
      map_rel_iff' := by
        rintro (x₁ | y₁) (x₂ | y₂)
        · exact ⟨fun h ↦ Sum.Lex.inl h, fun h ↦ by cases h; assumption⟩
        · exact iff_of_true (hST x₁.val x₁.property y₂.val y₂.property).le (Sum.Lex.sep _ _)
        · exact iff_of_false (not_le_of_gt (hST x₂.val x₂.property y₁.val y₁.property))
            (by rintro ⟨⟩)
        · exact ⟨fun h ↦ Sum.Lex.inr h, fun h ↦ by cases h; assumption⟩ }
  rw [← type_eq.mpr ⟨iso.toRelIsoLT⟩, type_lt_sum_lex]

end OrderTypeHelpers

section PartitionArrow

/-- The $k$-color, $n$-uniform ordinal partition arrow
$\alpha \longrightarrow (\beta_0, \ldots, \beta_{k-1})^n$: every $k$-coloring of the $n$-element
subsets of `α.ToType` admits a color `i : Fin k` and a subset `H : Set α.ToType` of order type
`targets i` whose $n$-element subsets are all colored `i`. -/
def PartitionArrow (α : Ordinal.{u}) {k : ℕ} (targets : Fin k → Ordinal.{u}) (n : ℕ) : Prop :=
  ∀ c : {s : Finset α.ToType // s.card = n} → Fin k,
    ∃ (i : Fin k) (H : Set α.ToType),
      typeLT H = targets i ∧
        ∀ s : {s : Finset α.ToType // s.card = n}, (s.val : Set α.ToType) ⊆ H → c s = i

/-- Unfolding identity for `Ordinal.PartitionArrow`. -/
lemma partitionArrow_def (α : Ordinal.{u}) {k : ℕ} (targets : Fin k → Ordinal.{u}) (n : ℕ) :
    PartitionArrow α targets n =
      (∀ c : {s : Finset α.ToType // s.card = n} → Fin k,
        ∃ (i : Fin k) (H : Set α.ToType),
          typeLT H = targets i ∧
            ∀ s : {s : Finset α.ToType // s.card = n}, (s.val : Set α.ToType) ⊆ H → c s = i) :=
  rfl

/-- Logical unfolding for `Ordinal.PartitionArrow`. -/
@[simp, grind =]
lemma partitionArrow_iff {α : Ordinal.{u}} {k : ℕ} {targets : Fin k → Ordinal.{u}} {n : ℕ} :
    PartitionArrow α targets n ↔
      ∀ c : {s : Finset α.ToType // s.card = n} → Fin k,
        ∃ (i : Fin k) (H : Set α.ToType),
          typeLT H = targets i ∧
            ∀ s : {s : Finset α.ToType // s.card = n}, (s.val : Set α.ToType) ⊆ H → c s = i :=
  Iff.rfl

/-- Characterization of `Ordinal.PartitionArrow` using `targets i ≤ typeLT H`. -/
lemma partitionArrow_iff_le {α : Ordinal.{u}} {k : ℕ} {targets : Fin k → Ordinal.{u}} {n : ℕ} :
    PartitionArrow α targets n ↔
      ∀ c : {s : Finset α.ToType // s.card = n} → Fin k,
        ∃ (i : Fin k) (H : Set α.ToType),
          targets i ≤ typeLT H ∧
            ∀ s : {s : Finset α.ToType // s.card = n}, (s.val : Set α.ToType) ⊆ H → c s = i := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨i, H, hH, hc⟩ := h c
    exact ⟨i, H, hH.ge, hc⟩
  · obtain ⟨i, H, hH, hc⟩ := h c
    obtain ⟨H', hH'H, hH'⟩ := exists_subset_typeLT_eq_of_le hH
    exact ⟨i, H', hH', fun s hs ↦ hc s (hs.trans hH'H)⟩

/-- Helper for pulling back a coloring along an embedding `e : Y ↪ X`. -/
private lemma pull_subset_map {X Y : Type*} {e : Y ↪ X} {H : Set Y} {s : Finset X}
    (hs : (s : Set X) ⊆ e '' H) :
    ∃ t : Finset Y, t.card = s.card ∧ (t : Set Y) ⊆ H ∧ t.map e = s := by
  classical
  choose g hgH hge using fun x : s ↦ hs x.property
  have hg_inj : Injective g := fun a b hab ↦ Subtype.ext (by rw [← hge a, ← hge b, hab])
  refine ⟨s.attach.map ⟨g, hg_inj⟩, ?_, ?_, ?_⟩
  · simp
  · intro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact hgH a
  · ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ Finset.mem_map.mpr
      ⟨g ⟨x, hx⟩, Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, hge ⟨x, hx⟩⟩⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hy
    change e (g a) ∈ s
    rw [hge a]
    exact a.property

/-- Transporting `Ordinal.PartitionArrow` to an arbitrary well-ordered type `X` of order type
`α`. -/
lemma partitionArrow_iff_wellOrder {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {α : Ordinal.{u}} (hX : typeLT X = α) {k : ℕ} {targets : Fin k → Ordinal.{u}} {n : ℕ} :
    PartitionArrow α targets n ↔
      ∀ c : {s : Finset X // s.card = n} → Fin k,
        ∃ (i : Fin k) (H : Set X),
          typeLT H = targets i ∧
            ∀ s : {s : Finset X // s.card = n}, (s.val : Set X) ⊆ H → c s = i := by
  have he : Nonempty (X ≃o α.ToType) := by
    obtain ⟨f⟩ := type_eq.mp (hX.trans (type_toType α).symm)
    exact ⟨OrderIso.ofRelIsoLT f⟩
  obtain ⟨e⟩ := he
  let emb : X ↪ α.ToType := e.toOrderEmbedding.toEmbedding
  let embInv : α.ToType ↪ X := e.symm.toOrderEmbedding.toEmbedding
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨i, H, hH, hc⟩ := h fun s ↦ c ⟨s.val.map embInv, by rw [Finset.card_map, s.property]⟩
    refine ⟨i, e.symm '' H, (typeLT_image_orderIso e.symm H).trans hH, fun s hs ↦ ?_⟩
    obtain ⟨t, ht_card, ht_sub, ht_map⟩ := pull_subset_map hs
    have hseq : (⟨t.map embInv, by rw [Finset.card_map, ht_card, s.property]⟩ :
        {r : Finset X // r.card = n}) = s := Subtype.ext ht_map
    exact hseq ▸ hc ⟨t, ht_card.trans s.property⟩ ht_sub
  · obtain ⟨i, H, hH, hc⟩ := h fun s ↦ c ⟨s.val.map emb, by rw [Finset.card_map, s.property]⟩
    refine ⟨i, e '' H, (typeLT_image_orderIso e H).trans hH, fun s hs ↦ ?_⟩
    obtain ⟨t, ht_card, ht_sub, ht_map⟩ := pull_subset_map hs
    have hseq : (⟨t.map emb, by rw [Finset.card_map, ht_card, s.property]⟩ :
        {r : Finset α.ToType // r.card = n}) = s := Subtype.ext ht_map
    exact hseq ▸ hc ⟨t, ht_card.trans s.property⟩ ht_sub

/-- Source monotonicity for `Ordinal.PartitionArrow`: if `α ≤ α'` and
`α → (targets)^n`, then `α' → (targets)^n`. -/
lemma PartitionArrow.mono_left {α α' : Ordinal.{u}} {k : ℕ} {targets : Fin k → Ordinal.{u}}
    {n : ℕ} (h : PartitionArrow α targets n) (hα : α ≤ α') :
    PartitionArrow α' targets n := by
  rw [partitionArrow_iff_le]
  intro c
  obtain ⟨S, -, hS⟩ := exists_subset_typeLT_eq_of_le (H := (Set.univ : Set α'.ToType)) (β := α)
    (by rw [typeLT_univ, type_toType]; exact hα)
  let emb : S ↪ α'.ToType := Embedding.subtype _
  obtain ⟨i, H, hH, hc⟩ := (partitionArrow_iff_wellOrder hS).mp h
    (fun s ↦ c ⟨s.val.map emb, by rw [Finset.card_map, s.property]⟩)
  refine ⟨i, emb '' H, ?_, fun s hs ↦ ?_⟩
  · have iso : H ≃o (emb '' H : Set α'.ToType) :=
      { toFun := fun x ↦ ⟨x.val.val, x.val, x.property, rfl⟩
        invFun := fun y ↦ ⟨⟨y.val, by obtain ⟨x, _, hxy⟩ := y.property; exact hxy ▸ x.property⟩, by
          obtain ⟨x, hx, hxy⟩ := y.property
          have hxS : y.val ∈ S := hxy ▸ x.property
          have hEq : (⟨y.val, hxS⟩ : S) = x := Subtype.ext hxy.symm
          rwa [hEq]⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    rw [← type_eq.mpr ⟨iso.toRelIsoLT⟩]
    exact hH.ge
  · obtain ⟨t, ht_card, ht_sub, ht_map⟩ := pull_subset_map hs
    have hseq : (⟨t.map emb, by rw [Finset.card_map, ht_card, s.property]⟩ :
        {r : Finset α'.ToType // r.card = n}) = s := Subtype.ext ht_map
    exact hseq ▸ hc ⟨t, ht_card.trans s.property⟩ ht_sub

/-- Target monotonicity for `Ordinal.PartitionArrow`: shrinking any target preserves the partition
arrow. -/
lemma PartitionArrow.mono_right {α : Ordinal.{u}} {k : ℕ} {targets targets' : Fin k → Ordinal.{u}}
    {n : ℕ} (h : PartitionArrow α targets n) (ht : ∀ i, targets' i ≤ targets i) :
    PartitionArrow α targets' n := by
  rw [partitionArrow_iff_le]
  intro c
  obtain ⟨i, H, hH, hc⟩ := h c
  exact ⟨i, H, (ht i).trans hH.ge, hc⟩

/-- The binary 2-exponent ordinal partition arrow $\alpha \longrightarrow (\beta, \gamma)^2$. -/
def PartitionArrow₂ (α β γ : Ordinal.{u}) : Prop :=
  PartitionArrow α (fun i : Fin 2 ↦ if i = 0 then β else γ) 2

/-- Unfolding identity for `Ordinal.PartitionArrow₂`. -/
lemma partitionArrow₂_def (α β γ : Ordinal.{u}) :
    PartitionArrow₂ α β γ = PartitionArrow α (fun i : Fin 2 ↦ if i = 0 then β else γ) 2 :=
  rfl

/-- Characterization of `Ordinal.PartitionArrow₂` by explicit 0- and 1-monochromatic cases. -/
lemma partitionArrow₂_iff {α β γ : Ordinal.{u}} :
    PartitionArrow₂ α β γ ↔
      ∀ c : {s : Finset α.ToType // s.card = 2} → Fin 2,
        (∃ H : Set α.ToType, typeLT H = β ∧
          ∀ s : {s : Finset α.ToType // s.card = 2}, (s.val : Set α.ToType) ⊆ H → c s = 0) ∨
        (∃ H : Set α.ToType, typeLT H = γ ∧
          ∀ s : {s : Finset α.ToType // s.card = 2}, (s.val : Set α.ToType) ⊆ H → c s = 1) := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨i, H, hH, hc⟩ := h c
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact Or.inl ⟨H, hH, hc⟩
    · exact Or.inr ⟨H, hH, hc⟩
  · rcases h c with ⟨H, hH, hc⟩ | ⟨H, hH, hc⟩
    · exact ⟨0, H, hH, hc⟩
    · exact ⟨1, H, hH, hc⟩

/-- Characterization of `Ordinal.PartitionArrow₂` via `≤`-order-type bounds. -/
lemma partitionArrow₂_iff_le {α β γ : Ordinal.{u}} :
    PartitionArrow₂ α β γ ↔
      ∀ c : {s : Finset α.ToType // s.card = 2} → Fin 2,
        (∃ H : Set α.ToType, β ≤ typeLT H ∧
          ∀ s : {s : Finset α.ToType // s.card = 2}, (s.val : Set α.ToType) ⊆ H → c s = 0) ∨
        (∃ H : Set α.ToType, γ ≤ typeLT H ∧
          ∀ s : {s : Finset α.ToType // s.card = 2}, (s.val : Set α.ToType) ⊆ H → c s = 1) := by
  rw [PartitionArrow₂, partitionArrow_iff_le]
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨i, H, hH, hc⟩ := h c
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact Or.inl ⟨H, hH, hc⟩
    · exact Or.inr ⟨H, hH, hc⟩
  · rcases h c with ⟨H, hH, hc⟩ | ⟨H, hH, hc⟩
    · exact ⟨0, H, hH, hc⟩
    · exact ⟨1, H, hH, hc⟩

/-- Transporting `Ordinal.PartitionArrow₂` to an arbitrary well-ordered type `X` of order type
`α`. -/
lemma partitionArrow₂_iff_wellOrder {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {α β γ : Ordinal.{u}} (hX : typeLT X = α) :
    PartitionArrow₂ α β γ ↔
      ∀ c : {s : Finset X // s.card = 2} → Fin 2,
        (∃ H : Set X, typeLT H = β ∧
          ∀ s : {s : Finset X // s.card = 2}, (s.val : Set X) ⊆ H → c s = 0) ∨
        (∃ H : Set X, typeLT H = γ ∧
          ∀ s : {s : Finset X // s.card = 2}, (s.val : Set X) ⊆ H → c s = 1) := by
  rw [PartitionArrow₂, partitionArrow_iff_wellOrder hX]
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨i, H, hH, hc⟩ := h c
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact Or.inl ⟨H, hH, hc⟩
    · exact Or.inr ⟨H, hH, hc⟩
  · rcases h c with ⟨H, hH, hc⟩ | ⟨H, hH, hc⟩
    · exact ⟨0, H, hH, hc⟩
    · exact ⟨1, H, hH, hc⟩

/-- Color symmetry for `Ordinal.PartitionArrow₂`. -/
lemma PartitionArrow₂.symm {α β γ : Ordinal.{u}} (h : PartitionArrow₂ α β γ) :
    PartitionArrow₂ α γ β := by
  rw [partitionArrow₂_iff] at h ⊢
  intro c
  rcases h (fun s ↦ 1 - c s) with ⟨H, hH, hc⟩ | ⟨H, hH, hc⟩
  · exact Or.inr ⟨H, hH, fun s hs ↦ by have := hc s hs; omega⟩
  · exact Or.inl ⟨H, hH, fun s hs ↦ by have := hc s hs; omega⟩

/-- Symmetry equivalence $\alpha \longrightarrow (\beta, \gamma)^2 \iff \alpha \longrightarrow
(\gamma, \beta)^2$. -/
lemma partitionArrow₂_comm {α β γ : Ordinal.{u}} :
    PartitionArrow₂ α β γ ↔ PartitionArrow₂ α γ β :=
  ⟨PartitionArrow₂.symm, PartitionArrow₂.symm⟩

/-- Source monotonicity for `Ordinal.PartitionArrow₂`. -/
lemma PartitionArrow₂.mono_left {α α' β γ : Ordinal.{u}} (h : PartitionArrow₂ α β γ)
    (hα : α ≤ α') : PartitionArrow₂ α' β γ := by
  rw [PartitionArrow₂] at h ⊢
  exact PartitionArrow.mono_left h hα

/-- Left-target monotonicity for `Ordinal.PartitionArrow₂`. -/
lemma PartitionArrow₂.mono_left_target {α β β' γ : Ordinal.{u}} (h : PartitionArrow₂ α β γ)
    (hβ : β' ≤ β) : PartitionArrow₂ α β' γ := by
  rw [PartitionArrow₂] at h ⊢
  refine PartitionArrow.mono_right h fun i ↦ ?_
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact hβ
  · exact le_rfl

/-- Right-target monotonicity for `Ordinal.PartitionArrow₂`. -/
lemma PartitionArrow₂.mono_right_target {α β γ γ' : Ordinal.{u}} (h : PartitionArrow₂ α β γ)
    (hγ : γ' ≤ γ) : PartitionArrow₂ α β γ' := by
  rw [PartitionArrow₂] at h ⊢
  refine PartitionArrow.mono_right h fun i ↦ ?_
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact le_rfl
  · exact hγ

/-- Joint target monotonicity for `Ordinal.PartitionArrow₂`. -/
lemma PartitionArrow₂.mono_right {α β β' γ γ' : Ordinal.{u}} (h : PartitionArrow₂ α β γ)
    (hβ : β' ≤ β) (hγ : γ' ≤ γ) : PartitionArrow₂ α β' γ' :=
  (h.mono_left_target hβ).mono_right_target hγ

end PartitionArrow

section BasicPartitionLaws

/-- Degenerate partition relation $\alpha \longrightarrow (0, \gamma)^2$. -/
@[simp]
lemma partitionArrow₂_zero_left (α γ : Ordinal.{u}) : PartitionArrow₂ α 0 γ := by
  rw [partitionArrow₂_iff]
  intro _
  refine Or.inl ⟨∅, ?_, fun s hs ↦ False.elim ?_⟩
  · simp
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [s.property]; decide)
    exact hs hx

/-- Degenerate partition relation $\alpha \longrightarrow (\beta, 0)^2$. -/
@[simp]
lemma partitionArrow₂_zero_right (α β : Ordinal.{u}) : PartitionArrow₂ α β 0 :=
  (partitionArrow₂_zero_left α β).symm

/-- Degenerate partition relation $\alpha \longrightarrow (1, \gamma)^2$ for $\alpha \ge 1$. -/
lemma partitionArrow₂_one_left {α : Ordinal.{u}} (hα : 1 ≤ α) (γ : Ordinal.{u}) :
    PartitionArrow₂ α 1 γ := by
  rw [partitionArrow₂_iff]
  intro _
  have hne : Nonempty α.ToType := nonempty_toType_iff.mpr (zero_lt_one.trans_le hα).ne'
  obtain ⟨x⟩ := hne
  refine Or.inl ⟨{x}, ?_, fun s hs ↦ False.elim ?_⟩
  · exact type_eq_one_of_unique _
  · have hle : s.val.card ≤ ({x} : Finset α.ToType).card := by
      have : s.val ⊆ ({x} : Finset α.ToType) := fun y hy ↦ by simpa using hs hy
      exact Finset.card_le_card this
    rw [s.property, Finset.card_singleton] at hle
    omega

/-- Degenerate partition relation $\alpha \longrightarrow (\beta, 1)^2$ for $\alpha \ge 1$. -/
lemma partitionArrow₂_one_right {α : Ordinal.{u}} (hα : 1 ≤ α) (β : Ordinal.{u}) :
    PartitionArrow₂ α β 1 :=
  (partitionArrow₂_one_left hα β).symm

/-- Trivial binary partition law: $\alpha \longrightarrow (\alpha, 2)^2$ for every ordinal
$\alpha$. -/
theorem partitionArrow₂_self_two (α : Ordinal.{u}) : PartitionArrow₂ α α 2 := by
  rw [partitionArrow₂_iff]
  intro c
  by_cases h : ∃ s : {s : Finset α.ToType // s.card = 2}, c s = 1
  · obtain ⟨s, hs⟩ := h
    refine Or.inr ⟨(s.val : Set α.ToType), ?_, fun t ht ↦ ?_⟩
    · have : Fintype (s.val : Set α.ToType) := inferInstance
      simp [type_fintype, s.property]
    · have hsub : t.val ⊆ s.val := fun x hx ↦ ht hx
      have heq : t.val = s.val :=
          Finset.eq_of_subset_of_card_le hsub (by rw [t.property, s.property])
      have hsubeq : t = s := Subtype.ext heq
      exact hsubeq ▸ hs
  · push Not at h
    refine Or.inl ⟨Set.univ, ?_, fun s _ ↦ ?_⟩
    · rw [typeLT_univ, type_toType]
    · have hlt := (c s).isLt
      have hne := h s
      omega

/-- Trivial binary partition law: $\alpha \longrightarrow (2, \alpha)^2$ for every ordinal
$\alpha$. -/
theorem partitionArrow₂_two_self (α : Ordinal.{u}) : PartitionArrow₂ α 2 α :=
  (partitionArrow₂_self_two α).symm

/-- **Infinite Ramsey's Theorem for Ordinals** (general $k$-color, $n$-uniform form):
$\omega \longrightarrow (\omega, \ldots, \omega)^n$. -/
theorem partitionArrow_omega0 (k n : ℕ) :
    PartitionArrow (ω : Ordinal.{u}) (fun _ : Fin k ↦ (ω : Ordinal.{u})) n := by
  have hω : typeLT (ULift.{u} ℕ) = (ω : Ordinal.{u}) := by
    rw [type_lt_ulift, type_nat_lt, lift_omega0]
  rw [partitionArrow_iff_wellOrder hω]
  intro c
  rcases eq_or_ne k 0 with rfl | hk0
  · exfalso
    exact Fin.elim0 (c ⟨(Finset.range n).map ⟨ULift.up, ULift.up_injective⟩, by simp⟩)
  · have hcard : #(ULift.{u} ℕ) = ℵ₀ := by simp
    obtain ⟨H, hHcard, hmono⟩ :=
      Cardinal.partitionArrow_iff.mp (Cardinal.partitionArrow_aleph0.{u} n k)
        (ULift.{u} ℕ) hcard c
    obtain ⟨i, hi⟩ := Set.isMonochromatic_iff.mp hmono
    refine ⟨i, H, ?_, hi⟩
    apply le_antisymm
    · exact (type_set_le H).trans_eq hω
    · by_contra! hlt
      obtain ⟨m, hm⟩ := lt_omega0.mp hlt
      have : Finite H := by
        rw [← Cardinal.mk_lt_aleph0_iff, ← card_type (α := H) (r := (· < ·)),
          show type (α := H) (· < ·) = typeLT H from rfl, hm, card_nat]
        exact Cardinal.natCast_lt_aleph0
      exact (Cardinal.mk_lt_aleph0_iff.mpr this).ne hHcard

/-- Binary infinite Ramsey theorem for ordinals: $\omega \longrightarrow (\omega, \omega)^2$. -/
theorem partitionArrow₂_omega0_omega0 :
    PartitionArrow₂ (ω : Ordinal.{u}) (ω : Ordinal.{u}) (ω : Ordinal.{u}) := by
  refine (partitionArrow_omega0 2 2).mono_right fun i ↦ ?_
  split_ifs <;> exact le_rfl

/-- **Sierpiński–Erdős Cardinal Obstruction**: for every ordinal $\alpha$,
$\alpha \not\longrightarrow (|\alpha| + 1, \omega)^2$. -/
theorem not_partitionArrow₂_card_succ_omega0 (α : Ordinal.{u}) :
    ¬ PartitionArrow₂ α (α.card.ord + 1) (ω : Ordinal.{u}) := by
  rw [partitionArrow₂_iff]
  push Not
  have hmk : #α.ToType = #α.card.ord.ToType := by simp
  obtain ⟨e⟩ := Cardinal.eq.mp hmk
  classical
  let c : {s : Finset α.ToType // s.card = 2} → Fin 2 := fun s ↦
    let a := s.val.min' (Finset.card_pos.mp (s.property.symm ▸ Nat.zero_lt_two))
    let b := s.val.max' (Finset.card_pos.mp (s.property.symm ▸ Nat.zero_lt_two))
    if e a < e b then 0 else 1
  refine ⟨c, ?_, ?_⟩
  · intro H hH
    by_contra! hc
    have he_mono : StrictMono (fun x : H ↦ e x.val) := by
      intro x y hxy
      let s : Finset α.ToType := {x.val, y.val}
      have hs_card : s.card = 2 := Finset.card_pair (Subtype.coe_ne_coe.mpr hxy.ne)
      have hs_sub : (s : Set α.ToType) ⊆ H := by
        intro z hz
        simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact x.property
        · exact y.property
      have h0 : c ⟨s, hs_card⟩ = 0 := hc ⟨s, hs_card⟩ hs_sub
      have hmin : s.min' (Finset.card_pos.mp (hs_card.symm ▸ Nat.zero_lt_two)) = x.val := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (by simp [s])
        · exact Finset.le_min' _ _ _ (fun z hz ↦ by
            simp only [s, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact le_rfl
            · exact hxy.le)
      have hmax : s.max' (Finset.card_pos.mp (hs_card.symm ▸ Nat.zero_lt_two)) = y.val := by
        apply le_antisymm
        · exact Finset.max'_le _ _ _ (fun z hz ↦ by
            simp only [s, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hxy.le
            · exact le_rfl)
        · exact Finset.le_max' _ _ (by simp [s])
      dsimp only [c] at h0
      rw [hmin, hmax] at h0
      by_contra hnot
      simp [hnot] at h0
    let emb : H ↪o α.card.ord.ToType := OrderEmbedding.ofStrictMono (fun x ↦ e x.val) he_mono
    have hle : typeLT H ≤ α.card.ord := by
      calc typeLT H ≤ typeLT α.card.ord.ToType := emb.ltEmbedding.ordinal_type_le
        _ = α.card.ord := type_toType _
    rw [hH] at hle
    exact (lt_add_one α.card.ord).not_ge hle
  · intro H hH
    by_contra! hc
    have hnat : ∀ n : ℕ, (n : Ordinal.{u}) < typeLT H := by
      intro n
      rw [hH]
      exact natCast_lt_omega0 n
    let seq : ℕ → H := fun n ↦ enum (α := H) (· < ·) ⟨(n : Ordinal.{u}), hnat n⟩
    have hseq_lt : ∀ n : ℕ, seq n < seq (n + 1) := fun n ↦
      (enum_lt_enum (r := (· < ·))).mpr
        (Subtype.mk_lt_mk.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self n)))
    have hdec : ∀ n : ℕ, e (seq (n + 1)).val < e (seq n).val := by
      intro n
      let x := seq n
      let y := seq (n + 1)
      have hxy : x.val < y.val := hseq_lt n
      let s : Finset α.ToType := {x.val, y.val}
      have hs_card : s.card = 2 := Finset.card_pair hxy.ne
      have hs_sub : (s : Set α.ToType) ⊆ H := by
        intro z hz
        simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact x.property
        · exact y.property
      have h1 : c ⟨s, hs_card⟩ = 1 := hc ⟨s, hs_card⟩ hs_sub
      have hmin : s.min' (Finset.card_pos.mp (hs_card.symm ▸ Nat.zero_lt_two)) = x.val := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (by simp [s])
        · exact Finset.le_min' _ _ _ (fun z hz ↦ by
            simp only [s, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact le_rfl
            · exact hxy.le)
      have hmax : s.max' (Finset.card_pos.mp (hs_card.symm ▸ Nat.zero_lt_two)) = y.val := by
        apply le_antisymm
        · exact Finset.max'_le _ _ _ (fun z hz ↦ by
            simp only [s, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hxy.le
            · exact le_rfl)
        · exact Finset.le_max' _ _ (by simp [s])
      dsimp only [c] at h1
      rw [hmin, hmax] at h1
      have hnot : ¬ e x.val < e y.val := by
        intro hlt
        simp [hlt] at h1
      exact lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦ hxy.ne (e.injective heq.symm)
    have hwf : ∀ a : α.card.ord.ToType, ∀ n : ℕ, e (seq n).val ≠ a := by
      intro a
      induction a using WellFoundedLT.induction with
      | ind a ih =>
        intro n han
        exact ih (e (seq (n + 1)).val) (han ▸ hdec n) (n + 1) rfl
    exact hwf (e (seq 0).val) 0 rfl

/-- **Decomposability Obstruction**: if $\alpha \ne 0$ is not additively indecomposable (i.e. not
a power of $\omega$ or $0$), then $\alpha$ splits as $\beta + \gamma$ with $\beta, \gamma < \alpha$
and consequently $\alpha \not\longrightarrow (\alpha, 3)^2$. -/
theorem not_partitionArrow₂_self_three_of_not_isPrincipal_add {α : Ordinal.{u}}
    (hnot : ¬ IsPrincipal (· + ·) α) : ¬ PartitionArrow₂ α α 3 := by
  obtain ⟨β, hβα, γ, hγα, hsum⟩ := exists_lt_add_of_not_isPrincipal_add hnot
  have huniv : typeLT (Set.univ : Set α.ToType) = α := by rw [typeLT_univ, type_toType]
  obtain ⟨S₁, -, hS₁, hsplit⟩ :=
    exists_split_typeLT_eq (H := (Set.univ : Set α.ToType)) (huniv.symm ▸ hβα.le)
  have hS₂_lt : typeLT (Set.univ \ S₁ : Set α.ToType) = γ := by
    have hunion : S₁ ∪ (Set.univ \ S₁) = (Set.univ : Set α.ToType) := by
      ext x
      simp
    have hlt_type := typeLT_union_of_forall_lt hsplit
    rw [hunion, hS₁] at hlt_type
    have hsum' : β + γ = β + typeLT (Set.univ \ S₁ : Set α.ToType) :=
      hsum.trans (huniv.symm.trans hlt_type)
    rw [add_right_inj] at hsum'
    exact hsum'.symm
  classical
  let c : {s : Finset α.ToType // s.card = 2} → Fin 2 := fun s ↦
    if (∃ x ∈ s.val, x ∈ S₁) ∧ (∃ y ∈ s.val, y ∉ S₁) then 1 else 0
  rw [partitionArrow₂_iff]
  push Not
  refine ⟨c, ?_, ?_⟩
  · intro H hH
    by_contra! hc
    by_cases h1 : ∃ x ∈ H, x ∈ S₁
    · by_cases h2 : ∃ y ∈ H, y ∉ S₁
      · obtain ⟨x, hxH, hxS⟩ := h1
        obtain ⟨y, hyH, hyS⟩ := h2
        have hxy : x ≠ y := fun heq ↦ hyS (heq ▸ hxS)
        let s : Finset α.ToType := {x, y}
        have hs_card : s.card = 2 := Finset.card_pair hxy
        have hs_sub : (s : Set α.ToType) ⊆ H := by
          intro z hz
          simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · exact hxH
          · exact hyH
        have h0 : c ⟨s, hs_card⟩ = 0 := hc ⟨s, hs_card⟩ hs_sub
        have hcond : (∃ a ∈ s, a ∈ S₁) ∧ (∃ b ∈ s, b ∉ S₁) :=
          ⟨⟨x, by simp [s], hxS⟩, ⟨y, by simp [s], hyS⟩⟩
        simp [c, hcond] at h0
      · push Not at h2
        have hsub : H ⊆ S₁ := fun y hyH ↦ h2 y hyH
        exact hβα.not_ge (hH ▸ (typeLT_subset_le hsub).trans_eq hS₁)
    · push Not at h1
      have hsub : H ⊆ Set.univ \ S₁ := fun x hxH ↦ ⟨trivial, h1 x hxH⟩
      exact hγα.not_ge (hH ▸ (typeLT_subset_le hsub).trans_eq hS₂_lt)
  · intro H hH
    by_contra! hc
    let a : H := enum (α := H) (· < ·)
      ⟨(0 : Ordinal.{u}), Set.mem_Iio.mpr (by rw [hH]; exact_mod_cast (by decide : 0 < 3))⟩
    let b : H := enum (α := H) (· < ·)
      ⟨(1 : Ordinal.{u}), Set.mem_Iio.mpr (by rw [hH]; exact_mod_cast (by decide : 1 < 3))⟩
    let d : H := enum (α := H) (· < ·)
      ⟨(2 : Ordinal.{u}), Set.mem_Iio.mpr (by rw [hH]; exact_mod_cast (by decide : 2 < 3))⟩
    have hab : a ≠ b := ne_of_lt ((enum_lt_enum (r := (· < ·))).mpr
      (Subtype.mk_lt_mk.mpr (by exact_mod_cast (by decide : 0 < 1))))
    have had : a ≠ d := ne_of_lt ((enum_lt_enum (r := (· < ·))).mpr
      (Subtype.mk_lt_mk.mpr (by exact_mod_cast (by decide : 0 < 2))))
    have hbd : b ≠ d := ne_of_lt ((enum_lt_enum (r := (· < ·))).mpr
      (Subtype.mk_lt_mk.mpr (by exact_mod_cast (by decide : 1 < 2))))
    have hp1 : (a.val ∈ S₁ ∧ b.val ∈ S₁) ∨ (a.val ∉ S₁ ∧ b.val ∉ S₁) ∨
        (a.val ∈ S₁ ∧ d.val ∈ S₁) ∨ (a.val ∉ S₁ ∧ d.val ∉ S₁) ∨
        (b.val ∈ S₁ ∧ d.val ∈ S₁) ∨ (b.val ∉ S₁ ∧ d.val ∉ S₁) := by
      tauto
    have check_pair : ∀ (u v : H), u ≠ v →
        (u.val ∈ S₁ ∧ v.val ∈ S₁) ∨ (u.val ∉ S₁ ∧ v.val ∉ S₁) → False := by
      intro u v huv hsame
      let s : Finset α.ToType := {u.val, v.val}
      have hs_card : s.card = 2 := Finset.card_pair (fun h ↦ huv (Subtype.ext h))
      have hs_sub : (s : Set α.ToType) ⊆ H := by
        intro z hz
        simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact u.property
        · exact v.property
      have h1 : c ⟨s, hs_card⟩ = 1 := hc ⟨s, hs_card⟩ hs_sub
      have hnot : ¬ ((∃ x ∈ s, x ∈ S₁) ∧ (∃ y ∈ s, y ∉ S₁)) := by
        rintro ⟨⟨x, hx, hxS⟩, ⟨y, hy, hyS⟩⟩
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hsame with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rcases hy with rfl | rfl <;> contradiction
        · rcases hx with rfl | rfl <;> contradiction
      simp [c, hnot] at h1
    rcases hp1 with h | h | h | h | h | h
    · exact check_pair a b hab (Or.inl h)
    · exact check_pair a b hab (Or.inr h)
    · exact check_pair a d had (Or.inl h)
    · exact check_pair a d had (Or.inr h)
    · exact check_pair b d hbd (Or.inl h)
    · exact check_pair b d hbd (Or.inr h)

end BasicPartitionLaws

section IndecomposableAndStrong

/-- **Additively Indecomposable Tail Extraction**: if $\alpha > 1$ is additively indecomposable,
$A_1 \subseteq A$ are subsets of a well-ordered type with $\mathrm{tp}(A) = \mathrm{tp}(A_1) =
\alpha$, and $x \in A$, then there exists $A_2 \subseteq A_1$ of order type $\alpha$ such that
$x < y$ for every $y \in A_2$. -/
theorem IsPrincipal.exists_subset_typeLT_eq_and_forall_lt {X : Type u} [LinearOrder X]
    [WellFoundedLT X] {α : Ordinal.{u}} (hα : IsPrincipal (· + ·) α) (hα1 : 1 < α)
    {A A₁ : Set X} (hA : typeLT A = α) (hA₁ : typeLT A₁ = α) (hsub : A₁ ⊆ A) {x : X}
    (hx : x ∈ A) :
    ∃ A₂ ⊆ A₁, typeLT A₂ = α ∧ ∀ y ∈ A₂, x < y := by
  let A_le : Set X := {y ∈ A₁ | y ≤ x}
  let A₂ : Set X := {y ∈ A₁ | x < y}
  have hsplit : ∀ u ∈ A_le, ∀ v ∈ A₂, u < v := fun _ hu _ hv ↦ hu.2.trans_lt hv.2
  have hunion : A_le ∪ A₂ = A₁ := by
    ext y
    simp only [A_le, A₂, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    · intro hy
      rcases le_or_gt y x with hle | hgt
      · exact Or.inl ⟨hy, hle⟩
      · exact Or.inr ⟨hy, hgt⟩
  have hsum : typeLT A_le + typeLT A₂ = α := by
    rw [← typeLT_union_of_forall_lt hsplit, hunion, hA₁]
  have hAle_lt : typeLT A_le < α := by
    let S_le : Set X := {y ∈ A | y ≤ x}
    have hsub_le : A_le ⊆ S_le := fun y hy ↦ ⟨hsub hy.1, hy.2⟩
    have hSle_lt : typeLT S_le < α := by
      have iso : S_le ≃o Iic (⟨x, hx⟩ : A) :=
        { toFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, y.property.2⟩
          invFun := fun y ↦ ⟨y.val.val, y.val.property, y.property⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          map_rel_iff' := Iff.rfl }
      rw [type_eq.mpr ⟨iso.toRelIsoLT⟩]
      have hIic_eq : (Iic (⟨x, hx⟩ : A) : Set A) = Iio (⟨x, hx⟩ : A) ∪ {⟨x, hx⟩} := by
        ext y
        simp [le_iff_lt_or_eq]
      have hsplit_x : ∀ u ∈ (Iio (⟨x, hx⟩ : A) : Set A),
          ∀ v ∈ ({(⟨x, hx⟩ : A)} : Set A), u < v := by
        intro u hu v hv
        rw [Set.mem_singleton_iff.mp hv]
        exact hu
      rw [hIic_eq, typeLT_union_of_forall_lt hsplit_x, type_Iio_lt]
      have hone : typeLT ({(⟨x, hx⟩ : A)} : Set A) = 1 := type_eq_one_of_unique _
      rw [hone]
      exact hα (hA ▸ typein_lt_type (· < ·) (⟨x, hx⟩ : A)) hα1
    exact (typeLT_subset_le hsub_le).trans_lt hSle_lt
  refine ⟨A₂, fun _ hy ↦ hy.1, ?_, fun _ hy ↦ hy.2⟩
  by_contra hne
  have hlt : typeLT A₂ < α :=
    lt_of_le_of_ne ((typeLT_subset_le (fun _ (hy : _ ∈ A₂) ↦ hy.1)).trans_eq hA₁) hne
  exact (hα hAle_lt hlt).ne hsum

/-- Every ordinal decomposes as a finite sum of positive additively indecomposable ordinals. -/
private lemma exists_list_isPrincipal_add_sum_eq (δ : Ordinal.{u}) :
    ∃ os : List Ordinal.{u}, (∀ o ∈ os, IsPrincipal (· + ·) o ∧ 0 < o) ∧ os.sum = δ := by
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
    rcases eq_or_ne δ 0 with rfl | hδ
    · exact ⟨[], by simp, rfl⟩
    · let e := log ω δ
      have hle : ω ^ e ≤ δ := opow_log_le_self ω hδ
      have hpos : 0 < ω ^ e := opow_pos e omega0_pos
      have hlt : δ - ω ^ e < δ := sub_omega0_opow_log_lt hδ
      obtain ⟨os', hos', hsum'⟩ := ih (δ - ω ^ e) hlt
      refine ⟨ω ^ e :: os', ?_, ?_⟩
      · intro o ho
        rw [List.mem_cons] at ho
        rcases ho with rfl | ho
        · exact ⟨isPrincipal_add_omega0_opow e, hpos⟩
        · exact hos' o ho
      · simp [hsum', Ordinal.add_sub_cancel_of_le hle]

/-- Splitting a subset `D : Set X` along a list `os : List Ordinal` whose sum equals `typeLT D`
into strictly ordered pieces `D₁ < D₂ < ... < Dₙ` covering `D`. -/
private lemma strong_decomp_aux {X : Type u} [LinearOrder X] [WellFoundedLT X] :
    ∀ (os : List Ordinal.{u}) (D : Set X), os.sum = typeLT D →
      ∃ L : List (Set X),
        (⋃ Y ∈ L, Y) = D ∧
        L.length = os.length ∧
        L.Pairwise (fun Y₁ Y₂ ↦ ∀ x ∈ Y₁, ∀ y ∈ Y₂, x < y) ∧
        (∀ Y ∈ L, ∃ o ∈ os, typeLT Y = o) ∧
        (∀ (M : Set X), M ⊆ D → (∀ Y ∈ L, typeLT Y ≤ typeLT (M ∩ Y : Set X)) →
          typeLT M = typeLT D)
  | [], D, hsum => by
    have hD : D = ∅ := by
      rw [List.sum_nil] at hsum
      rw [← Set.isEmpty_coe_sort, ← type_eq_zero_iff_isEmpty (r := (· < ·))]
      exact hsum.symm
    refine ⟨[], ?_, rfl, List.Pairwise.nil, by simp, fun M hMD _ ↦ ?_⟩
    · simp [hD]
    · have hM : M = ∅ := subset_empty_iff.mp (hD ▸ hMD)
      rw [hM, hD]
  | o :: os, D, hsum => by
    have hle : o ≤ typeLT D := by
      rw [← hsum, List.sum_cons]
      exact le_self_add
    obtain ⟨D₁, hD₁D, htp₁, hsplit⟩ := exists_split_typeLT_eq hle
    let D₂ : Set X := D \ D₁
    have hD_eq : D₁ ∪ D₂ = D := union_sdiff_cancel hD₁D
    have htp₂ : os.sum = typeLT D₂ := by
      have hcat := typeLT_union_of_forall_lt hsplit
      rw [hD_eq, htp₁, ← hsum, List.sum_cons, add_right_inj] at hcat
      exact hcat
    obtain ⟨L', hL'cov, hL'len, hL'pw, hL'tp, hL'strong⟩ := strong_decomp_aux os D₂ htp₂
    have hsub_D₂ : ∀ Y ∈ L', Y ⊆ D₂ := fun Y hY ↦ by
      rw [← hL'cov]
      exact Set.subset_iUnion₂_of_subset Y hY Subset.rfl
    refine ⟨D₁ :: L', ?_, by simp [hL'len], ?_, ?_, ?_⟩
    · simp [← hD_eq, hL'cov]
    · refine List.pairwise_cons.mpr ⟨fun Y hY x hx y hy ↦ hsplit x hx y (hsub_D₂ Y hY hy), hL'pw⟩
    · intro Y hY
      rw [List.mem_cons] at hY
      rcases hY with rfl | hY
      · exact ⟨o, List.mem_cons_self, htp₁⟩
      · obtain ⟨o', ho', hYo'⟩ := hL'tp Y hY
        exact ⟨o', List.mem_cons_of_mem o ho', hYo'⟩
    · intro M hMD hM_ge
      have hM₁ : typeLT (M ∩ D₁ : Set X) = typeLT D₁ :=
        le_antisymm (typeLT_subset_le inter_subset_right) (hM_ge D₁ List.mem_cons_self)
      have hM₂ : typeLT (M ∩ D₂ : Set X) = typeLT D₂ :=
        hL'strong (M ∩ D₂) inter_subset_right fun Y hY ↦ by
          have hsubY : M ∩ D₂ ∩ Y = M ∩ Y := by
            ext z
            simp only [Set.mem_inter_iff]
            exact ⟨fun ⟨⟨hzM, _⟩, hzY⟩ ↦ ⟨hzM, hzY⟩,
              fun ⟨hzM, hzY⟩ ↦ ⟨⟨hzM, hsub_D₂ Y hY hzY⟩, hzY⟩⟩
          rw [hsubY]
          exact hM_ge Y (List.mem_cons_of_mem D₁ hY)
      have hM_eq : M = (M ∩ D₁) ∪ (M ∩ D₂) := by
        ext z
        simp only [Set.mem_union, Set.mem_inter_iff]
        constructor
        · intro hz
          rcases (hD_eq ▸ hMD hz) with hz1 | hz2
          · exact Or.inl ⟨hz, hz1⟩
          · exact Or.inr ⟨hz, hz2⟩
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      have hM_lt : ∀ x ∈ M ∩ D₁, ∀ y ∈ M ∩ D₂, x < y := fun x hx y hy ↦ hsplit x hx.2 y hy.2
      rw [hM_eq, typeLT_union_of_forall_lt hM_lt, hM₁, hM₂, ← hD_eq,
        typeLT_union_of_forall_lt hsplit]

/-- **Every Ordinal is Strong** (Erdős–Milner): every subset `D : Set X` of a well-ordered type
splits into finitely many ordered additively indecomposable subsets $D_1 < D_2 < \dots < D_n$
covering $D$ such that any $M \subseteq D$ satisfying $\mathrm{tp}(M \cap D_i) \ge \mathrm{tp}(D_i)$
for all $i$ has $\mathrm{tp}(M) = \mathrm{tp}(D)$. -/
theorem exists_list_isPrincipal_add_orderType {X : Type u} [LinearOrder X] [WellFoundedLT X]
    (D : Set X) :
    ∃ L : List (Set X),
      (⋃ Y ∈ L, Y) = D ∧
      L.Pairwise (fun Y₁ Y₂ ↦ ∀ x ∈ Y₁, ∀ y ∈ Y₂, x < y) ∧
      (∀ Y ∈ L, IsPrincipal (· + ·) (typeLT Y) ∧ 0 < typeLT Y) ∧
      ∀ (M : Set X), M ⊆ D → (∀ Y ∈ L, typeLT Y ≤ typeLT (M ∩ Y : Set X)) →
        typeLT M = typeLT D := by
  obtain ⟨os, hos, hsum⟩ := exists_list_isPrincipal_add_sum_eq (typeLT D)
  obtain ⟨L, hcov, -, hpw, htp, hstrong⟩ := strong_decomp_aux os D hsum
  refine ⟨L, hcov, hpw, fun Y hY ↦ ?_, hstrong⟩
  obtain ⟨o, ho, hYo⟩ := htp Y hY
  rw [hYo]
  exact hos o ho

end IndecomposableAndStrong

section Witnesses

/-- Positive `[Nontrivial]` witness: `ω → (ω, ω)^2`. -/
theorem exists_nontrivial_partitionArrow₂ :
    ∃ α β γ : Ordinal.{u}, 1 < α ∧ 1 < β ∧ 1 < γ ∧ PartitionArrow₂ α β γ :=
  ⟨ω, ω, ω, one_lt_omega0, one_lt_omega0, one_lt_omega0, partitionArrow₂_omega0_omega0⟩

/-- Negative `[Nontrivial]` witness: `ω + 1` is not additively indecomposable, so
`ω + 1 ↛ (ω + 1, 3)^2`. -/
theorem exists_nontrivial_not_partitionArrow₂ :
    ∃ α β γ : Ordinal.{u}, 1 < α ∧ 1 < β ∧ 1 < γ ∧ ¬ PartitionArrow₂ α β γ :=
  ⟨ω + 1, ω + 1, 3,
    one_lt_omega0.trans (lt_add_one ω),
    one_lt_omega0.trans (lt_add_one ω),
    by norm_cast,
    not_partitionArrow₂_self_three_of_not_isPrincipal_add fun h ↦
      (h (lt_add_one ω) (one_lt_omega0.trans (lt_add_one ω))).false⟩

end Witnesses

end Ordinal
