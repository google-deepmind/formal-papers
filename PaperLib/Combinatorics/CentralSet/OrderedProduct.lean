module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.PNat.Basic

import Mathlib.Algebra.Group.WithOne.Basic

/-!
# Nonempty Finite Sets, Increasing Tuples, and Ordered Semigroup Products

This module develops identity-free finite operations and index-tuple primitives in arbitrary
semigroups (without requiring `One` or `Zero`):

1. **Nonempty finite subsets (`Semigroup.NonemptyFinset`)**: $\mathcal{P}_f(\alpha) = \{ F :
   \mathrm{Finset}\ \alpha \mid F.\mathrm{Nonempty} \}$, order/membership API, injective
   strict-subset image preservation (`Semigroup.NonemptyFinset.ssubset_image_of_injective`),
   extrema (`min'`, `max'`), and commutative identity-free products/sums
   (`Semigroup.NonemptyFinset.prod` / `Semigroup.NonemptyFinset.sum`) via `WithOne`/`WithZero`.
2. **Strictly increasing tuples (`Semigroup.IncreasingTuple`)**: $\mathcal{J}_m = \{ t :
   \mathrm{Fin}\ m \to \mathbb{N}^+ \mid \mathrm{StrictMono}\ t \}$, endpoints `first`/`last`,
   singletons, monotone concatenation `append`, and conversion to/from `NonemptyFinset ℕ+`.
3. **Ordered nonempty products and sums (`Semigroup.finProd` / `AddSemigroup.finSum`)**:
   one-based/recursive identities, `append` splitting, `MulHom`/`AddHom` preservation, commutative
   `NonemptyFinset` correspondence, `Multiplicative`/`toAdd` bridge, and `snocSeq` chain extensions
   together with `Semigroup.infinite_pnat_fun`.
4. **Concrete identity-free witnesses on `ℕ+`**: separating non-commutative / ordered `finProd`
   and `finSum` evaluations from monoidal identity defaults.

## Main declarations

- `Semigroup.NonemptyFinset`, `Semigroup.NonemptyFinset.toFinset`,
  `Semigroup.NonemptyFinset.nonempty`, `Semigroup.NonemptyFinset.mk'`,
  `Semigroup.NonemptyFinset.ext`, `Semigroup.NonemptyFinset.singleton`,
  `Semigroup.NonemptyFinset.insert`, `Semigroup.NonemptyFinset.union`,
  `Semigroup.NonemptyFinset.image`, `Semigroup.NonemptyFinset.ssubset_image_of_injective`,
  `Semigroup.NonemptyFinset.card`, `Semigroup.NonemptyFinset.min'`,
  `Semigroup.NonemptyFinset.max'`, `Semigroup.NonemptyFinset.prod`,
  `Semigroup.NonemptyFinset.sum`, `Semigroup.NonemptyFinset.prod_ofAdd`,
  `Semigroup.NonemptyFinset.toAdd_prod`: nonempty finite subsets and commutative operations.
- `Semigroup.IncreasingTuple`, `Semigroup.IncreasingTuple.first`,
  `Semigroup.IncreasingTuple.last`, `Semigroup.IncreasingTuple.first_le_last`,
  `Semigroup.IncreasingTuple.singleton`, `Semigroup.IncreasingTuple.append`,
  `Semigroup.IncreasingTuple.toNonemptyFinset`,
  `Semigroup.NonemptyFinset.toIncreasingTuple`: strictly increasing positive-integer tuples.
- `Semigroup.finProd`, `AddSemigroup.finSum`, `Semigroup.finProd_one`, `AddSemigroup.finSum_one`,
  `Semigroup.finProd_castSucc`, `Semigroup.finProd_succ`, `Semigroup.finProd_append`,
  `AddSemigroup.finSum_append`, `Semigroup.finProd_eq_list_prod`, `Semigroup.finProd_eq_prod`,
  `AddSemigroup.finSum_eq_sum`, `Semigroup.finProd_increasingTuple`,
  `AddSemigroup.finSum_increasingTuple`, `Semigroup.finProd_mul_distrib`,
  `AddSemigroup.finSum_add_distrib`, `MulHom.map_finProd`, `AddHom.map_finSum`,
  `Semigroup.finProd_ofAdd`, `Semigroup.toAdd_finProd`: ordered nonempty products and sums.
- `Semigroup.infinite_pnat_fun`, `Semigroup.snocSeq`, `Semigroup.snocSeq_zero`,
  `Semigroup.snocSeq_last`, `Semigroup.snocSeq_strictMono`, `Semigroup.mem_snocSeq`,
  `Semigroup.finProd_snocSeq`: sequence infinity and tuple extension helpers.
- `Semigroup.finSum_pnat_witness`: concrete identity-free witness on `(ℕ+, +)`.

## References

* John H. Johnson, *A dynamical characterization of C sets*, arXiv:1112.0715 (2011) (source
  licensed under CC BY 3.0).
-/

public section

namespace Semigroup

/-! ### 1. Nonempty Finite Sets $\mathcal{P}_f(\alpha)$ -/

section NonemptyFinset

/-- The type of nonempty finite subsets $\mathcal{P}_f(\alpha)$ of a type `α`. -/
@[expose] def NonemptyFinset (α : Type*) : Type _ := { F : Finset α // F.Nonempty }

namespace NonemptyFinset
variable {α β : Type*}

/-- Underlying `Finset α` of a `NonemptyFinset α`. -/
@[expose] def toFinset (F : NonemptyFinset α) : Finset α := F.val

/-- Nonemptiness witness of a `NonemptyFinset α`. -/
theorem nonempty (F : NonemptyFinset α) : F.toFinset.Nonempty := F.property

/-- Coercion from `NonemptyFinset α` to its underlying `Finset α`. -/
instance instCoeOutFinset : CoeOut (NonemptyFinset α) (Finset α) := ⟨toFinset⟩

/-- Membership in `NonemptyFinset α` via its underlying `Finset α`. -/
instance instMembership : Membership α (NonemptyFinset α) := ⟨fun F a ↦ a ∈ (F : Finset α)⟩

/-- Subset relation on `NonemptyFinset α` lifted from `Finset α`. -/
instance instHasSubset : HasSubset (NonemptyFinset α) := ⟨fun F G ↦ (F : Finset α) ⊆ (G : Finset α)⟩

/-- Strict subset relation on `NonemptyFinset α` lifted from `Finset α`. -/
instance instHasSSubset : HasSSubset (NonemptyFinset α) :=
  ⟨fun F G ↦ (F : Finset α) ⊂ (G : Finset α)⟩

/-- Partial order on `NonemptyFinset α` induced by inclusion of `Finset α`. -/
instance instPartialOrder : PartialOrder (NonemptyFinset α) :=
  PartialOrder.lift toFinset Subtype.coe_injective

/-- Constructor for `NonemptyFinset α` from a `Finset α` and a nonemptiness proof. -/
@[expose] def mk' (F : Finset α) (hF : F.Nonempty) : NonemptyFinset α := ⟨F, hF⟩

@[simp, grind =] theorem coe_mk' (F : Finset α) (hF : F.Nonempty) : (mk' F hF : Finset α) = F :=
  rfl

@[ext] theorem ext {F G : NonemptyFinset α} (h : (F : Finset α) = (G : Finset α)) : F = G :=
  Subtype.ext h

@[simp, grind =] theorem mem_coe {F : NonemptyFinset α} {a : α} : a ∈ (F : Finset α) ↔ a ∈ F := .rfl

@[simp, grind =] theorem coe_subset_coe {F G : NonemptyFinset α} :
    (F : Finset α) ⊆ (G : Finset α) ↔ F ⊆ G := .rfl

@[simp, grind =] theorem coe_ssubset_coe {F G : NonemptyFinset α} :
    (F : Finset α) ⊂ (G : Finset α) ↔ F ⊂ G := .rfl

@[simp, grind =] theorem lt_iff_ssubset {F G : NonemptyFinset α} : F < G ↔ F ⊂ G := .rfl

/-- Singleton nonempty finite set `{a}`. -/
@[expose] def singleton (a : α) : NonemptyFinset α := ⟨{a}, Finset.singleton_nonempty a⟩

@[simp, grind =] theorem coe_singleton (a : α) : (singleton a : Finset α) = {a} := rfl

@[simp, grind =] theorem mem_singleton {a b : α} : b ∈ singleton a ↔ b = a := Finset.mem_singleton

/-- Insert an element into a `NonemptyFinset α`. -/
@[expose] def insert [DecidableEq α] (a : α) (F : NonemptyFinset α) : NonemptyFinset α :=
  ⟨Insert.insert a (F : Finset α), Finset.insert_nonempty a (F : Finset α)⟩

@[simp, grind =] theorem coe_insert [DecidableEq α] (a : α) (F : NonemptyFinset α) :
    (F.insert a : Finset α) = Insert.insert a (F : Finset α) := rfl

@[simp, grind =] theorem mem_insert [DecidableEq α] {a b : α} {F : NonemptyFinset α} :
    b ∈ F.insert a ↔ b = a ∨ b ∈ F := Finset.mem_insert

/-- Binary union of two `NonemptyFinset α` values. -/
@[expose] def union [DecidableEq α] (F G : NonemptyFinset α) : NonemptyFinset α :=
  ⟨(F : Finset α) ∪ (G : Finset α), F.nonempty.mono Finset.subset_union_left⟩

/-- `Union` instance on `NonemptyFinset α` given by `NonemptyFinset.union`. -/
instance instUnion [DecidableEq α] : Union (NonemptyFinset α) := ⟨union⟩

@[simp, grind =] theorem coe_union [DecidableEq α] (F G : NonemptyFinset α) :
    ((F ∪ G : NonemptyFinset α) : Finset α) = (F : Finset α) ∪ (G : Finset α) := rfl

@[simp, grind =] theorem mem_union [DecidableEq α] {F G : NonemptyFinset α} {a : α} :
    a ∈ F ∪ G ↔ a ∈ F ∨ a ∈ G := Finset.mem_union

/-- Image of a `NonemptyFinset α` under `f : α → β`. -/
@[expose] def image [DecidableEq β] (f : α → β) (F : NonemptyFinset α) : NonemptyFinset β :=
  ⟨(F : Finset α).image f, F.nonempty.image f⟩

@[simp, grind =] theorem coe_image [DecidableEq β] (f : α → β) (F : NonemptyFinset α) :
    (F.image f : Finset β) = (F : Finset α).image f := rfl

@[simp, grind =] theorem mem_image [DecidableEq β] {f : α → β} {F : NonemptyFinset α} {b : β} :
    b ∈ F.image f ↔ ∃ a ∈ F, f a = b := Finset.mem_image

/-- Injective maps preserve strict subsets of `NonemptyFinset` under `image`. -/
theorem ssubset_image_of_injective [DecidableEq β] {g : α → β} (hg : Function.Injective g)
    {F G : NonemptyFinset α} (hFG : (F : Finset α) ⊂ (G : Finset α)) :
    ((F.image g : NonemptyFinset β) : Finset β) ⊂ (G.image g : Finset β) := by
  rw [coe_image, coe_image, Finset.ssubset_iff_of_subset (Finset.image_subset_image hFG.subset)]
  obtain ⟨x, hxG, hxF⟩ := Finset.not_subset.mp hFG.not_subset
  refine ⟨g x, Finset.mem_image_of_mem _ hxG, ?_⟩
  rw [Finset.mem_image]; rintro ⟨x', hx', hxx'⟩; exact hxF (hg hxx' ▸ hx')

/-- Positive cardinality of a `NonemptyFinset α`. -/
@[expose] def card (F : NonemptyFinset α) : ℕ+ := ⟨(F : Finset α).card, F.nonempty.card_pos⟩

@[simp, grind =] theorem card_coe (F : NonemptyFinset α) :
    (F.card : ℕ) = (F : Finset α).card := rfl

section LinearOrder
variable [LinearOrder α]
/-- Minimum element of a nonempty finite set in a linear order. -/
@[expose] def min' (F : NonemptyFinset α) : α := (F : Finset α).min' F.nonempty

/-- Maximum element of a nonempty finite set in a linear order. -/
@[expose] def max' (F : NonemptyFinset α) : α := (F : Finset α).max' F.nonempty

theorem min'_def (F : NonemptyFinset α) : F.min' = (F : Finset α).min' F.nonempty := rfl

theorem max'_def (F : NonemptyFinset α) : F.max' = (F : Finset α).max' F.nonempty := rfl

theorem min'_mem (F : NonemptyFinset α) : F.min' ∈ F := Finset.min'_mem _ _

theorem max'_mem (F : NonemptyFinset α) : F.max' ∈ F := Finset.max'_mem _ _

theorem min'_le (F : NonemptyFinset α) {a : α} (ha : a ∈ F) : F.min' ≤ a :=
  Finset.min'_le _ _ ha

theorem le_max' (F : NonemptyFinset α) {a : α} (ha : a ∈ F) : a ≤ F.max' :=
  Finset.le_max' _ _ ha

@[simp] theorem min'_singleton (a : α) : (singleton a).min' = a := Finset.min'_singleton a

@[simp] theorem max'_singleton (a : α) : (singleton a).max' = a := Finset.max'_singleton a
end LinearOrder

section CommSemigroup

/-- Product of `WithOne`-embedded values over any nonempty finite set is never `1`. -/
theorem finset_prod_coe_ne_one {S : Type*} [CommSemigroup S] (s : Finset α)
    (hs : s.Nonempty) (g : α → S) : ∏ x ∈ s, (g x : WithOne S) ≠ 1 := by
  classical
  obtain ⟨a, ha⟩ := hs
  rw [← Finset.mul_prod_erase s (fun x ↦ (g x : WithOne S)) ha]
  cases ∏ x ∈ s.erase a, (g x : WithOne S) with
  | one => simp
  | coe y => rw [← WithOne.coe_mul]; exact WithOne.coe_ne_one

/-- Sum of `WithZero`-embedded values over any nonempty finite set is never `0`. -/
theorem finset_sum_coe_ne_zero {S : Type*} [AddCommSemigroup S] (s : Finset α)
    (hs : s.Nonempty) (g : α → S) : ∑ x ∈ s, (g x : WithZero S) ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := hs
  rw [← Finset.add_sum_erase s (fun x ↦ (g x : WithZero S)) ha]
  cases ∑ x ∈ s.erase a, (g x : WithZero S) with
  | zero => simp
  | coe y => rw [← WithZero.coe_add]; exact WithZero.coe_ne_zero

/-- Product $\prod_{x \in F} g(x)$ over a nonempty finite set $F$ in any commutative semigroup. -/
@[expose] def prod {S : Type*} [CommSemigroup S] (F : NonemptyFinset α) (g : α → S) : S :=
  WithOne.unone (finset_prod_coe_ne_one F.val F.property g)

/-- Sum $\sum_{x \in F} g(x)$ over a nonempty finite set $F$ in any additive commutative
semigroup. -/
@[expose] def sum {S : Type*} [AddCommSemigroup S] (F : NonemptyFinset α) (g : α → S) : S :=
  WithZero.unzero (finset_sum_coe_ne_zero F.val F.property g)

@[simp, norm_cast]
theorem coe_prod {S : Type*} [CommSemigroup S] (F : NonemptyFinset α) (g : α → S) :
    ((F.prod g : S) : WithOne S) = ∏ x ∈ (F : Finset α), (g x : WithOne S) := WithOne.coe_unone _

@[simp, norm_cast]
theorem coe_sum {S : Type*} [AddCommSemigroup S] (F : NonemptyFinset α) (g : α → S) :
    ((F.sum g : S) : WithZero S) = ∑ x ∈ (F : Finset α), (g x : WithZero S) :=
  WithZero.coe_unzero _

@[simp]
theorem prod_singleton {S : Type*} [CommSemigroup S] (a : α) (g : α → S) :
    (singleton a).prod g = g a := by apply WithOne.coe_injective; simp

@[simp]
theorem sum_singleton {S : Type*} [AddCommSemigroup S] (a : α) (g : α → S) :
    (singleton a).sum g = g a := by apply WithZero.coe_injective; simp

@[congr]
theorem prod_congr {S : Type*} [CommSemigroup S] {F G : NonemptyFinset α}
    (hFG : F = G) {g₁ g₂ : α → S} (hg : ∀ x ∈ G, g₁ x = g₂ x) : F.prod g₁ = G.prod g₂ := by
  subst hFG; apply WithOne.coe_injective
  simp only [coe_prod]; exact Finset.prod_congr rfl fun x hx ↦ congrArg _ (hg x hx)

@[congr]
theorem sum_congr {S : Type*} [AddCommSemigroup S] {F G : NonemptyFinset α}
    (hFG : F = G) {g₁ g₂ : α → S} (hg : ∀ x ∈ G, g₁ x = g₂ x) : F.sum g₁ = G.sum g₂ := by
  subst hFG; apply WithZero.coe_injective
  simp only [coe_sum]; exact Finset.sum_congr rfl fun x hx ↦ congrArg _ (hg x hx)

theorem prod_image {S : Type*} [CommSemigroup S] [DecidableEq β] {F : NonemptyFinset α}
    {f : α → β} (hf : Set.InjOn f (F : Finset α)) (g : β → S) :
    (F.image f).prod g = F.prod (fun x ↦ g (f x)) := by
  apply WithOne.coe_injective; simp only [coe_prod, coe_image]; exact Finset.prod_image hf

theorem sum_image {S : Type*} [AddCommSemigroup S] [DecidableEq β] {F : NonemptyFinset α}
    {f : α → β} (hf : Set.InjOn f (F : Finset α)) (g : β → S) :
    (F.image f).sum g = F.sum (fun x ↦ g (f x)) := by
  apply WithZero.coe_injective; simp only [coe_sum, coe_image]; exact Finset.sum_image hf

theorem prod_eq_prod {S : Type*} [CommMonoid S] (F : NonemptyFinset α) (g : α → S) :
    F.prod g = ∏ x ∈ (F : Finset α), g x := by
  have h := congrArg (WithOne.lift (MulHom.id S)) (coe_prod F g)
  rw [map_prod] at h; simpa only [WithOne.lift_coe, MulHom.id_apply] using h

theorem sum_eq_sum {S : Type*} [AddCommMonoid S] (F : NonemptyFinset α) (g : α → S) :
    F.sum g = ∑ x ∈ (F : Finset α), g x := by
  have h := congrArg (WithZero.lift (AddHom.id S)) (coe_sum F g)
  rw [map_sum] at h; simpa only [WithZero.lift_coe, AddHom.id_apply] using h

/-- Commutative `NonemptyFinset.prod` in `Multiplicative S` agrees with `NonemptyFinset.sum`. -/
theorem prod_ofAdd {S : Type*} [AddCommSemigroup S] (F : NonemptyFinset α) (g : α → S) :
    F.prod (fun x ↦ Multiplicative.ofAdd (g x)) = Multiplicative.ofAdd (F.sum g) := by
  let φ : WithOne (Multiplicative S) →* Multiplicative (WithZero S) :=
    WithOne.lift ⟨fun x ↦ Multiplicative.ofAdd (x.toAdd : WithZero S),
      fun x y ↦ by simp [WithZero.coe_add]⟩
  have h := congrArg φ (coe_prod F (fun x ↦ Multiplicative.ofAdd (g x)))
  have hsum : ∀ s : Finset α, ∏ x ∈ s, Multiplicative.ofAdd ((g x : S) : WithZero S) =
      Multiplicative.ofAdd (∑ x ∈ s, (g x : WithZero S)) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp [ofAdd_zero]
    | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ofAdd_add, ih]
  have hR : φ (∏ x ∈ (F : Finset α),
      ((Multiplicative.ofAdd (g x) : Multiplicative S) : WithOne (Multiplicative S))) =
      Multiplicative.ofAdd ((F.sum g : S) : WithZero S) := by
    rw [map_prod]
    exact (hsum (F : Finset α)).trans (congrArg Multiplicative.ofAdd (coe_sum F g).symm)
  rw [hR] at h; exact Multiplicative.ext (WithZero.coe_injective (Multiplicative.ofAdd.injective h))

/-- Taking `.toAdd` of a `NonemptyFinset.prod` in `Multiplicative S` yields `NonemptyFinset.sum`. -/
theorem toAdd_prod {S : Type*} [AddCommSemigroup S] (F : NonemptyFinset α)
    (g : α → Multiplicative S) : (F.prod g).toAdd = F.sum (fun x ↦ (g x).toAdd) :=
  congrArg Multiplicative.toAdd (prod_ofAdd F (fun x ↦ (g x).toAdd))

end CommSemigroup
end NonemptyFinset
end NonemptyFinset

/-! ### 2. Strictly Increasing Tuples $\mathcal{J}_m$ -/

section IncreasingTuple

/-- Strictly increasing $m$-tuples $(t_1 < \dots < t_m)$ of positive integers, modeling
$\mathcal{J}_m = \{ (t_1, \dots, t_m) \in (\mathbb{N}^+)^m : t_1 < \dots < t_m \}$. -/
@[expose] def IncreasingTuple (m : ℕ+) : Type := { t : Fin (m : ℕ) → ℕ+ // StrictMono t }

namespace IncreasingTuple
/-- Underlying tuple function `Fin (m : ℕ) → ℕ+` of an `IncreasingTuple m`. -/
@[expose] def toFun {m : ℕ+} (t : IncreasingTuple m) : Fin (m : ℕ) → ℕ+ := t.val

/-- Strict monotonicity of an `IncreasingTuple m`. -/
theorem strictMono {m : ℕ+} (t : IncreasingTuple m) : StrictMono t.toFun := t.property

/-- `FunLike` coercion evaluating an `IncreasingTuple m` at `i : Fin (m : ℕ)`. -/
instance instFunLike (m : ℕ+) : FunLike (IncreasingTuple m) (Fin (m : ℕ)) ℕ+ where
  coe t := t.val; coe_injective _ _ h := Subtype.ext h

/-- Constructor for `IncreasingTuple m`. -/
@[expose] def mk' {m : ℕ+} (t : Fin (m : ℕ) → ℕ+) (ht : StrictMono t) : IncreasingTuple m :=
  ⟨t, ht⟩

@[simp, grind =] theorem coe_mk' {m : ℕ+} (t : Fin (m : ℕ) → ℕ+) (ht : StrictMono t) :
    ⇑(mk' t ht) = t := rfl

@[ext] theorem ext {m : ℕ+} {t₁ t₂ : IncreasingTuple m} (h : ∀ i, t₁ i = t₂ i) : t₁ = t₂ :=
  DFunLike.ext t₁ t₂ h

@[simp, grind =] theorem lt_iff_lt {m : ℕ+} (t : IncreasingTuple m) {i j : Fin (m : ℕ)} :
    t i < t j ↔ i < j := t.strictMono.lt_iff_lt

@[simp, grind =] theorem le_iff_le {m : ℕ+} (t : IncreasingTuple m) {i j : Fin (m : ℕ)} :
    t i ≤ t j ↔ i ≤ j := t.strictMono.le_iff_le

theorem injective {m : ℕ+} (t : IncreasingTuple m) : Function.Injective t := t.strictMono.injective

/-- First coordinate $t_1$ of a strictly increasing $m$-tuple $t \in \mathcal{J}_m$. -/
@[expose] def first {m : ℕ+} (t : IncreasingTuple m) : ℕ+ := t ⟨0, m.pos⟩

/-- Last coordinate $t_m$ of a strictly increasing $m$-tuple $t \in \mathcal{J}_m$. -/
@[expose] def last {m : ℕ+} (t : IncreasingTuple m) : ℕ+ :=
  t ⟨(m : ℕ) - 1, Nat.sub_lt m.pos Nat.one_pos⟩

theorem first_def {m : ℕ+} (t : IncreasingTuple m) : t.first = t ⟨0, m.pos⟩ := rfl

theorem last_def {m : ℕ+} (t : IncreasingTuple m) :
    t.last = t ⟨(m : ℕ) - 1, Nat.sub_lt m.pos Nat.one_pos⟩ := rfl

theorem first_le_apply {m : ℕ+} (t : IncreasingTuple m) (i : Fin (m : ℕ)) : t.first ≤ t i :=
  t.le_iff_le.mpr (Nat.zero_le _)

theorem apply_le_last {m : ℕ+} (t : IncreasingTuple m) (i : Fin (m : ℕ)) : t i ≤ t.last :=
  t.le_iff_le.mpr (Nat.le_pred_of_lt i.isLt)

theorem first_le_last {m : ℕ+} (t : IncreasingTuple m) : t.first ≤ t.last := t.first_le_apply _

/-- Singleton strictly increasing $1$-tuple `(n)`. -/
@[expose] def singleton (n : ℕ+) : IncreasingTuple 1 :=
  ⟨fun _ ↦ n, fun i j hij ↦ by
    exfalso; have hi : (i : ℕ) < 1 := i.isLt.trans_eq PNat.one_coe
    have hj : (j : ℕ) < 1 := j.isLt.trans_eq PNat.one_coe
    have hlt : (i : ℕ) < (j : ℕ) := hij; omega⟩

theorem coe_singleton (n : ℕ+) : ⇑(singleton n) = fun _ ↦ n := rfl

@[simp, grind =] theorem first_singleton (n : ℕ+) : (singleton n).first = n := rfl

@[simp, grind =] theorem last_singleton (n : ℕ+) : (singleton n).last = n := rfl

/-- Concatenation of two strictly increasing tuples `t₁` and `t₂` with `t₁.last < t₂.first`. -/
@[expose] def append {m₁ m₂ : ℕ+} (t₁ : IncreasingTuple m₁) (t₂ : IncreasingTuple m₂)
    (h : t₁.last < t₂.first) : IncreasingTuple (m₁ + m₂) := by
  refine ⟨fun k ↦ if hk : (k : ℕ) < (m₁ : ℕ) then t₁ ⟨k, hk⟩
    else t₂ ⟨(k : ℕ) - (m₁ : ℕ), by
      have hk' : (k : ℕ) < (m₁ : ℕ) + (m₂ : ℕ) := k.isLt.trans_eq (PNat.add_coe m₁ m₂); omega⟩,
    fun i j hij ↦ ?_⟩
  have hij' : (i : ℕ) < (j : ℕ) := hij
  by_cases hi : (i : ℕ) < (m₁ : ℕ) <;> by_cases hj : (j : ℕ) < (m₁ : ℕ)
  · simp only [dite_eq_left hi, dite_eq_left hj]; exact t₁.strictMono hij'
  · simp only [dite_eq_left hi, dite_eq_right hj]
    exact (t₁.apply_le_last _).trans_lt (h.trans_le (t₂.first_le_apply _))
  · exfalso; omega
  · simp only [dite_eq_right hi, dite_eq_right hj]
    exact t₂.strictMono (Fin.lt_def.mpr (by dsimp; omega))

theorem append_castAdd {m₁ m₂ : ℕ+} (t₁ : IncreasingTuple m₁) (t₂ : IncreasingTuple m₂)
    (h : t₁.last < t₂.first) (i : Fin (m₁ : ℕ)) :
    (t₁.append t₂ h) ((Fin.castAdd (m₂ : ℕ) i).cast (PNat.add_coe m₁ m₂).symm) = t₁ i := by
  change (if hk : _ then _ else _) = t₁ i; rw [dite_eq_left (by simp [i.isLt])]; rfl

theorem append_natAdd {m₁ m₂ : ℕ+} (t₁ : IncreasingTuple m₁) (t₂ : IncreasingTuple m₂)
    (h : t₁.last < t₂.first) (j : Fin (m₂ : ℕ)) :
    (t₁.append t₂ h) ((Fin.natAdd (m₁ : ℕ) j).cast (PNat.add_coe m₁ m₂).symm) = t₂ j := by
  have hnot : ¬ ((Fin.cast (PNat.add_coe m₁ m₂).symm (Fin.natAdd (m₁ : ℕ) j) :
      Fin ((m₁ + m₂ : ℕ+) : ℕ)) : ℕ) < (m₁ : ℕ) := by simp
  change (if hk : _ then _ else _) = t₂ j; rw [dite_eq_right hnot]; congr 1; exact Fin.ext (by simp)

@[simp] theorem first_append {m₁ m₂ : ℕ+} (t₁ : IncreasingTuple m₁) (t₂ : IncreasingTuple m₂)
    (h : t₁.last < t₂.first) : (t₁.append t₂ h).first = t₁.first := by
  have h0 : (⟨0, (m₁ + m₂).pos⟩ : Fin ((m₁ + m₂ : ℕ+) : ℕ)) =
      (Fin.castAdd (m₂ : ℕ) ⟨0, m₁.pos⟩).cast (PNat.add_coe m₁ m₂).symm := Fin.ext rfl
  rw [first_def, h0, append_castAdd, first_def]

@[simp] theorem last_append {m₁ m₂ : ℕ+} (t₁ : IncreasingTuple m₁) (t₂ : IncreasingTuple m₂)
    (h : t₁.last < t₂.first) : (t₁.append t₂ h).last = t₂.last := by
  have hL : (⟨((m₁ + m₂ : ℕ+) : ℕ) - 1, Nat.sub_lt (m₁ + m₂).pos Nat.one_pos⟩ :
      Fin ((m₁ + m₂ : ℕ+) : ℕ)) =
      (Fin.natAdd (m₁ : ℕ) ⟨(m₂ : ℕ) - 1, Nat.sub_lt m₂.pos Nat.one_pos⟩).cast
        (PNat.add_coe m₁ m₂).symm := by
    apply Fin.ext; have hm₂ : 1 ≤ (m₂ : ℕ) := m₂.pos
    change ((m₁ + m₂ : ℕ+) : ℕ) - 1 = (m₁ : ℕ) + ((m₂ : ℕ) - 1); rw [PNat.add_coe]; omega
  rw [last_def, hL, append_natAdd, last_def]

/-- The nonempty finite set `{t_1, ..., t_m}` of entries of `t : IncreasingTuple m`. -/
@[expose] def toNonemptyFinset {m : ℕ+} (t : IncreasingTuple m) : NonemptyFinset ℕ+ :=
  ⟨Finset.univ.image t, Finset.univ_nonempty.image t⟩

@[simp, grind =] theorem coe_toNonemptyFinset {m : ℕ+} (t : IncreasingTuple m) :
    (t.toNonemptyFinset : Finset ℕ+) = Finset.univ.image t := rfl

@[simp, grind =] theorem mem_toNonemptyFinset {m : ℕ+} (t : IncreasingTuple m) {n : ℕ+} :
    n ∈ t.toNonemptyFinset ↔ ∃ i : Fin (m : ℕ), t i = n := by
  change n ∈ Finset.univ.image t ↔ _; simp

@[simp] theorem min'_toNonemptyFinset {m : ℕ+} (t : IncreasingTuple m) :
    t.toNonemptyFinset.min' = t.first := by
  rw [NonemptyFinset.min'_def, Finset.min'_eq_iff]
  refine ⟨(mem_toNonemptyFinset t).mpr ⟨⟨0, m.pos⟩, rfl⟩, fun b hb ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (mem_toNonemptyFinset t).mp hb; exact t.first_le_apply i

@[simp] theorem max'_toNonemptyFinset {m : ℕ+} (t : IncreasingTuple m) :
    t.toNonemptyFinset.max' = t.last := by
  rw [NonemptyFinset.max'_def, Finset.max'_eq_iff]
  refine ⟨(mem_toNonemptyFinset t).mpr ⟨⟨(m : ℕ) - 1, Nat.sub_lt m.pos Nat.one_pos⟩, rfl⟩,
    fun b hb ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (mem_toNonemptyFinset t).mp hb; exact t.apply_le_last i
end IncreasingTuple

/-- Canonical increasing enumeration `IncreasingTuple H.card` of `H : NonemptyFinset ℕ+`. -/
@[expose] def NonemptyFinset.toIncreasingTuple (H : NonemptyFinset ℕ+) : IncreasingTuple H.card :=
  ⟨(H : Finset ℕ+).orderEmbOfFin rfl, ((H : Finset ℕ+).orderEmbOfFin rfl).strictMono⟩

@[simp] theorem NonemptyFinset.toNonemptyFinset_toIncreasingTuple (H : NonemptyFinset ℕ+) :
    H.toIncreasingTuple.toNonemptyFinset = H := by
  apply NonemptyFinset.ext
  change Finset.univ.image ((H : Finset ℕ+).orderEmbOfFin rfl) = (H : Finset ℕ+)
  convert Finset.image_orderEmbOfFin_univ (H : Finset ℕ+) rfl

@[simp] theorem NonemptyFinset.first_toIncreasingTuple (H : NonemptyFinset ℕ+) :
    H.toIncreasingTuple.first = H.min' := Finset.orderEmbOfFin_zero rfl H.nonempty.card_pos

@[simp] theorem NonemptyFinset.last_toIncreasingTuple (H : NonemptyFinset ℕ+) :
    H.toIncreasingTuple.last = H.max' := Finset.orderEmbOfFin_last rfl H.nonempty.card_pos

end IncreasingTuple

/-! ### 3. Ordered Nonempty Semigroup Products and Sums -/

section FinProd

/-- The `WithOne`-embedded product of any nonempty list of semigroup elements is never `1`. -/
@[to_additive
/-- The `WithZero`-embedded sum of any nonempty list of additive semigroup elements is
never `0`. -/]
theorem list_prod_coe_ne_one {S : Type*} [Semigroup S] :
    ∀ l : List S, l ≠ [] → (l.map (WithOne.coe : S → WithOne S)).prod ≠ 1
  | [], h => (h rfl).elim
  | [a], _ => by simp
  | a :: b :: l, _ => by
    have ih := list_prod_coe_ne_one (b :: l) (List.cons_ne_nil _ _)
    obtain ⟨y, hy⟩ := WithOne.ne_one_iff_exists.mp ih
    rw [List.map_cons, List.prod_cons, ← hy, ← WithOne.coe_mul]; exact WithOne.coe_ne_one

/-- Ordered nonempty product $\prod_{i=1}^n g(i)$ of a tuple $g : \mathrm{Fin}\, n \to S$ in a
semigroup $S$ (without requiring an identity element). -/
@[expose, to_additive
/-- Ordered nonempty sum $\sum_{i=1}^n g(i)$ of a tuple $g : \mathrm{Fin}\, n \to S$ in an
additive semigroup $S$ (without requiring a zero element). -/]
def finProd {S : Type*} [Semigroup S] (n : ℕ+) (g : Fin (n : ℕ) → S) : S :=
  WithOne.unone (list_prod_coe_ne_one (List.ofFn g) (List.ne_nil_of_length_pos (by simp [n.pos])))

@[to_additive (attr := simp, norm_cast)]
theorem coe_finProd_list {S : Type*} [Semigroup S] (n : ℕ+) (g : Fin (n : ℕ) → S) :
    ((finProd n g : S) : WithOne S) =
      (List.ofFn (fun i : Fin (n : ℕ) ↦ (g i : WithOne S))).prod := by
  rw [finProd, WithOne.coe_unone, List.map_ofFn]; rfl

@[to_additive (attr := simp, grind =) finSum_one]
theorem finProd_one {S : Type*} [Semigroup S] (g : Fin ((1 : ℕ+) : ℕ) → S) :
    finProd 1 g = g ⟨0, (1 : ℕ+).pos⟩ := by
  apply WithOne.coe_injective; rw [coe_finProd_list, List.ofFn_congr PNat.one_coe]; simp

@[to_additive]
theorem finProd_castSucc {S : Type*} [Semigroup S] (n : ℕ+) (g : Fin ((n + 1 : ℕ+) : ℕ) → S) :
    finProd (n + 1) g =
      finProd n (fun i ↦ g (i.castSucc.cast
        (by simp [PNat.add_coe] : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1).symm)) *
        g ((Fin.last (n : ℕ)).cast
          (by simp [PNat.add_coe] : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1).symm) := by
  apply WithOne.coe_injective
  rw [WithOne.coe_mul, coe_finProd_list, coe_finProd_list,
    List.ofFn_congr (by simp [PNat.add_coe] : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1),
    List.ofFn_succ', List.prod_concat]

@[to_additive]
theorem finProd_succ {S : Type*} [Semigroup S] (n : ℕ+) (g : Fin ((n + 1 : ℕ+) : ℕ) → S) :
    finProd (n + 1) g =
      g (Fin.cast (by simp [PNat.add_coe] : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1).symm 0) *
        finProd n (fun i ↦ g (Fin.cast
          (by simp [PNat.add_coe] : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1).symm i.succ)) := by
  apply WithOne.coe_injective
  rw [WithOne.coe_mul, coe_finProd_list, coe_finProd_list,
    List.ofFn_congr (by simp [PNat.add_coe] : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1),
    List.ofFn_succ, List.prod_cons]

@[to_additive]
theorem finProd_append {S : Type*} [Semigroup S] (n₁ n₂ : ℕ+)
    (g : Fin ((n₁ + n₂ : ℕ+) : ℕ) → S) :
    finProd (n₁ + n₂) g =
      finProd n₁ (fun i ↦ g ((Fin.castAdd (n₂ : ℕ) i).cast (PNat.add_coe n₁ n₂).symm)) *
        finProd n₂ (fun j ↦ g ((Fin.natAdd (n₁ : ℕ) j).cast (PNat.add_coe n₁ n₂).symm)) := by
  apply WithOne.coe_injective
  rw [WithOne.coe_mul, coe_finProd_list, coe_finProd_list, coe_finProd_list,
    List.ofFn_congr (PNat.add_coe n₁ n₂), List.ofFn_add, List.prod_append]; rfl

@[to_additive]
theorem finProd_congr {S : Type*} [Semigroup S] {n₁ n₂ : ℕ+} (hn : n₁ = n₂)
    {g₁ : Fin (n₁ : ℕ) → S} {g₂ : Fin (n₂ : ℕ) → S}
    (hg : ∀ i : Fin (n₁ : ℕ), g₁ i = g₂ (i.cast (congrArg PNat.val hn))) :
    finProd n₁ g₁ = finProd n₂ g₂ := by subst hn; congr 1; funext i; exact hg i

@[to_additive]
theorem finProd_eq_list_prod {S : Type*} [Monoid S] (n : ℕ+) (g : Fin (n : ℕ) → S) :
    finProd n g = (List.ofFn g).prod := by
  have h := congrArg (WithOne.lift (MulHom.id S)) (coe_finProd_list n g)
  rw [WithOne.lift_coe, MulHom.id_apply, map_list_prod, ← List.ofFn_comp'] at h; simpa using h

@[to_additive]
theorem finProd_eq_prod {S : Type*} [CommMonoid S] (n : ℕ+) (g : Fin (n : ℕ) → S) :
    finProd n g = ∏ i : Fin (n : ℕ), g i := by rw [finProd_eq_list_prod, Fin.prod_ofFn]

@[to_additive]
theorem coe_finProd_comm {S : Type*} [CommSemigroup S] (n : ℕ+) (g : Fin (n : ℕ) → S) :
    ((finProd n g : S) : WithOne S) = ∏ i : Fin (n : ℕ), (g i : WithOne S) := by
  rw [coe_finProd_list, Fin.prod_ofFn]

@[to_additive]
theorem finProd_mul_distrib {S : Type*} [CommSemigroup S] (n : ℕ+) (g₁ g₂ : Fin (n : ℕ) → S) :
    finProd n (fun i ↦ g₁ i * g₂ i) = finProd n g₁ * finProd n g₂ := by
  apply WithOne.coe_injective
  simp only [WithOne.coe_mul, coe_finProd_comm, Finset.prod_mul_distrib]

theorem finProd_increasingTuple {S : Type*} [CommSemigroup S] {m : ℕ+}
    (t : IncreasingTuple m) (g : ℕ+ → S) :
    finProd m (fun i ↦ g (t i)) = t.toNonemptyFinset.prod g := by
  apply WithOne.coe_injective
  rw [coe_finProd_comm, NonemptyFinset.coe_prod, IncreasingTuple.coe_toNonemptyFinset,
    Finset.prod_image (fun i _ j _ hij ↦ t.injective hij)]

end FinProd
end Semigroup

namespace AddSemigroup

theorem finSum_increasingTuple {S : Type*} [AddCommSemigroup S] {m : ℕ+}
    (t : Semigroup.IncreasingTuple m) (g : ℕ+ → S) :
    finSum m (fun i ↦ g (t i)) = t.toNonemptyFinset.sum g := by
  apply WithZero.coe_injective
  rw [coe_finSum_comm, Semigroup.NonemptyFinset.coe_sum,
    Semigroup.IncreasingTuple.coe_toNonemptyFinset,
    Finset.sum_image (fun i _ j _ hij ↦ t.injective hij)]

end AddSemigroup

namespace MulHom

@[to_additive]
theorem map_finProd {S T : Type*} [Semigroup S] [Semigroup T] (φ : S →ₙ* T)
    (n : ℕ+) (g : Fin (n : ℕ) → S) :
    φ (Semigroup.finProd n g) = Semigroup.finProd n (fun i ↦ φ (g i)) := by
  apply WithOne.coe_injective
  have h := congrArg (WithOne.mapMulHom φ) (Semigroup.coe_finProd_list n g)
  rw [WithOne.mapMulHom_coe, map_list_prod, ← List.ofFn_comp'] at h
  simpa [Semigroup.coe_finProd_list] using h

end MulHom

namespace Semigroup

/-- Ordered nonempty product in `Multiplicative S` agrees with `AddSemigroup.finSum` in `S`. -/
theorem finProd_ofAdd {S : Type*} [AddSemigroup S] (n : ℕ+) (g : Fin (n : ℕ) → S) :
    finProd n (fun i ↦ Multiplicative.ofAdd (g i)) =
      Multiplicative.ofAdd (AddSemigroup.finSum n g) := by
  induction n using PNat.recOn with
  | one => rw [finProd_one, AddSemigroup.finSum_one]
  | succ n ih => rw [finProd_succ, AddSemigroup.finSum_succ, ih, ofAdd_add]

/-- Taking `.toAdd` of an ordered nonempty product in `Multiplicative S` yields
`AddSemigroup.finSum` in `S`. -/
theorem toAdd_finProd {S : Type*} [AddSemigroup S] (n : ℕ+) (g : Fin (n : ℕ) → Multiplicative S) :
    (finProd n g).toAdd = AddSemigroup.finSum n (fun i ↦ (g i).toAdd) :=
  congrArg Multiplicative.toAdd (finProd_ofAdd n (fun i ↦ (g i).toAdd))

/-! ### 4. Sequence Infinity and Tuple Extension (`snocSeq`) -/

section SnocSeq

/-- Whenever `S` has at least two distinct elements (`[Nontrivial S]`), the sequence space
`ℕ+ → S` is infinite. -/
theorem infinite_pnat_fun {S : Type*} [Nontrivial S] : Infinite (ℕ+ → S) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  refine Infinite.of_injective (fun (n : ℕ) k ↦ if k = n.succPNat then a else b) ?_
  intro m n hmn; by_contra hne
  have hval := congrFun hmn m.succPNat
  simp only [Nat.succPNat_inj, ↓reduceIte, hne] at hval
  exact hab hval

/-- Append one element `x : α` at the end of `s : Fin k → α`, forming `Fin (k + 1) → α`. -/
def snocSeq {α : Type*} {k : ℕ+} (s : Fin (k : ℕ) → α) (x : α) :
    Fin ((k + 1 : ℕ+) : ℕ) → α :=
  fun i ↦ if hi : (i : ℕ) < (k : ℕ) then s ⟨i, hi⟩ else x

/-- Definitional unfolding of `Semigroup.snocSeq`. -/
theorem snocSeq_def {α : Type*} {k : ℕ+} (s : Fin (k : ℕ) → α) (x : α) :
    snocSeq s x = fun i : Fin ((k + 1 : ℕ+) : ℕ) ↦
      if hi : (i : ℕ) < (k : ℕ) then s ⟨i, hi⟩ else x := by rfl

/-- Evaluating `snocSeq s x` at an index `i < k` returns `s ⟨i, hi⟩`. -/
theorem snocSeq_of_lt {α : Type*} {k : ℕ+} (s : Fin (k : ℕ) → α) (x : α)
    {i : Fin ((k + 1 : ℕ+) : ℕ)} (hi : (i : ℕ) < (k : ℕ)) :
    snocSeq s x i = s ⟨i, hi⟩ :=
  dite_eq_left hi

/-- Evaluating `snocSeq s x` at an index `¬ i < k` returns the appended element `x`. -/
theorem snocSeq_of_not_lt {α : Type*} {k : ℕ+} (s : Fin (k : ℕ) → α) (x : α)
    {i : Fin ((k + 1 : ℕ+) : ℕ)} (hi : ¬ (i : ℕ) < (k : ℕ)) :
    snocSeq s x i = x :=
  dite_eq_right hi

/-- Evaluating `snocSeq s x` at `0` returns `s 0`. -/
theorem snocSeq_zero {α : Type*} {k : ℕ+} (s : Fin (k : ℕ) → α) (x : α) :
    snocSeq s x ⟨0, (k + 1).pos⟩ = s ⟨0, k.pos⟩ :=
  snocSeq_of_lt s x k.pos

/-- Evaluating `snocSeq s x` at the final index `k` returns `x`. -/
theorem snocSeq_last {α : Type*} {k : ℕ+} (s : Fin (k : ℕ) → α) (x : α) :
    snocSeq s x ⟨((k + 1 : ℕ+) : ℕ) - 1, Nat.sub_lt (k + 1).pos Nat.one_pos⟩ = x := by
  have hnot : ¬ ((((k + 1 : ℕ+) : ℕ) - 1 : ℕ) < (k : ℕ)) := by
    rw [PNat.add_coe, PNat.one_coe]; omega
  exact snocSeq_of_not_lt s x hnot

theorem snocSeq_strictMono {S : Type*} (k : ℕ+)
    (Gseq : Fin (k : ℕ) → NonemptyFinset (ℕ+ → S))
    {H G : NonemptyFinset (ℕ+ → S)}
    (hstrict : StrictMono (fun i ↦ (Gseq i : Finset (ℕ+ → S))))
    (hlast : Gseq ⟨(k : ℕ) - 1, Nat.sub_lt k.pos Nat.one_pos⟩ = H)
    (hHG : (H : Finset (ℕ+ → S)) ⊂ (G : Finset (ℕ+ → S))) :
    StrictMono (fun i ↦ ((snocSeq Gseq G i : NonemptyFinset (ℕ+ → S)) : Finset (ℕ+ → S))) := by
  intro i j hij
  have hij' : (i : ℕ) < (j : ℕ) := hij
  by_cases hi : (i : ℕ) < (k : ℕ) <;> by_cases hj : (j : ℕ) < (k : ℕ)
  · simp only [snocSeq, dite_eq_left hi, dite_eq_left hj]
    exact hstrict hij'
  · simp only [snocSeq, dite_eq_left hi, dite_eq_right hj]
    have hle : (Gseq ⟨i, hi⟩ : Finset (ℕ+ → S)) ≤
        (Gseq ⟨(k : ℕ) - 1, Nat.sub_lt k.pos Nat.one_pos⟩ : Finset (ℕ+ → S)) :=
      hstrict.monotone (Nat.le_pred_of_lt hi)
    exact lt_of_le_of_lt (hlast ▸ hle) hHG
  · exfalso; omega
  · have hlen : ((k + 1 : ℕ+) : ℕ) = (k : ℕ) + 1 := PNat.add_coe k 1
    have hi_lt := i.isLt.trans_eq hlen
    have hj_lt := j.isLt.trans_eq hlen
    exfalso; omega

theorem mem_snocSeq {S : Type*} (k : ℕ+)
    (Gseq : Fin (k : ℕ) → NonemptyFinset (ℕ+ → S)) (G : NonemptyFinset (ℕ+ → S))
    (fseq : Fin (k : ℕ) → (ℕ+ → S)) (f : ℕ+ → S)
    (hfseq : ∀ i, fseq i ∈ (Gseq i : Finset (ℕ+ → S))) (hf : f ∈ (G : Finset (ℕ+ → S)))
    (i : Fin ((k + 1 : ℕ+) : ℕ)) :
    snocSeq fseq f i ∈ ((snocSeq Gseq G i : NonemptyFinset (ℕ+ → S)) : Finset (ℕ+ → S)) := by
  by_cases hi : (i : ℕ) < (k : ℕ)
  · simp only [snocSeq, dite_eq_left hi]; exact hfseq _
  · simp only [snocSeq, dite_eq_right hi]; exact hf

theorem finProd_snocSeq {S α β : Type*} [Semigroup S] (k : ℕ+)
    (gseq : Fin (k : ℕ) → α) (g : α) (φ : α → β → S) (fseq : Fin (k : ℕ) → β) (f : β) :
    finProd k (fun i ↦ φ (gseq i) (fseq i)) * φ g f =
      finProd (k + 1) (fun i ↦ φ (snocSeq gseq g i) (snocSeq fseq f i)) := by
  have hlen : ((k + 1 : ℕ+) : ℕ) = (k : ℕ) + 1 := PNat.add_coe k 1
  rw [finProd_castSucc]
  have hinit : (fun i : Fin (k : ℕ) ↦
      φ (snocSeq gseq g (i.castSucc.cast hlen.symm))
        (snocSeq fseq f (i.castSucc.cast hlen.symm))) =
      fun i : Fin (k : ℕ) ↦ φ (gseq i) (fseq i) := funext fun i ↦ by
    have hi : ((i.castSucc.cast hlen.symm : Fin ((k + 1 : ℕ+) : ℕ)) : ℕ) < (k : ℕ) := by
      simp [i.isLt]
    simp only [snocSeq, dite_eq_left hi]; rfl
  have hnot : ¬ (((Fin.last (k : ℕ)).cast hlen.symm : Fin ((k + 1 : ℕ+) : ℕ)) : ℕ) <
      (k : ℕ) := by simp
  have htail : φ (snocSeq gseq g ((Fin.last (k : ℕ)).cast hlen.symm))
        (snocSeq fseq f ((Fin.last (k : ℕ)).cast hlen.symm)) = φ g f := by
    simp only [snocSeq, dite_eq_right hnot]
  rw [hinit, htail]

end SnocSeq

/-! ### 5. Concrete `[Nontrivial]` Witness on `ℕ+` -/

/-- Concrete identity-free witness on `(ℕ+, +)`: the ordered `finSum` along a 2-tuple `(2, 3)`
evaluates to `5`, matching the `NonemptyFinset.sum` over `{2, 3}`. -/
theorem finSum_pnat_witness :
    let t : IncreasingTuple 2 := ⟨fun i ↦ if (i : ℕ) = 0 then 2 else 3, by
      intro i j hij
      have : (i : ℕ) < 2 := i.isLt
      have : (j : ℕ) < 2 := j.isLt
      have : (i : ℕ) < (j : ℕ) := hij
      have hi0 : (i : ℕ) = 0 := by omega
      have hj0 : (j : ℕ) ≠ 0 := by omega
      simp [hi0, hj0]⟩
    AddSemigroup.finSum 2 (fun i ↦ t i) = 5 ∧ t.toNonemptyFinset.sum (fun x : ℕ+ ↦ x) = 5 := by
  intro t
  have hsum : AddSemigroup.finSum 2 (fun i ↦ t i) = 5 := by
    have h2 : (2 : ℕ+) = (1 : ℕ+) + (1 : ℕ+) := rfl
    have hcongr := AddSemigroup.finSum_congr h2 (g₁ := fun i ↦ t i)
      (g₂ := fun i ↦ t (i.cast (congrArg PNat.val h2.symm))) (fun _ ↦ rfl)
    rw [hcongr, AddSemigroup.finSum_succ, AddSemigroup.finSum_one]
    rfl
  refine ⟨hsum, ?_⟩
  rw [← AddSemigroup.finSum_increasingTuple t (fun x : ℕ+ ↦ x)]
  exact hsum

end Semigroup

end
