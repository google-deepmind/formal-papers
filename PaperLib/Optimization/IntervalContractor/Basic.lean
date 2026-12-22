module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Order.Interval.Basic

import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Interval.Set.Pi

/-!
# Box Hulls, Coordinate Bisection, and Chabert--Jaulin Interval Contractors

Order-theoretic and geometric foundations of interval boxes, coordinate bisection, and
Chabert--Jaulin interval contractors on `Interval` and `NonemptyInterval`:

1. **Finite-set box hulls (`Interval.boxHull`)**: join `S.sup Interval.pure` over arbitrary
   lattices, Galois universal property `(S : Set α) ⊆ (B : Set α) ↔ boxHull S ≤ B`, empty and
   singleton characterizations, endpoint formula `[inf' S, sup' S]`, convexity of boxes in
   `ι → ℝ`, convex-hull inclusion, and strict infinite relaxation when `1 < S.card`.
2. **Product boxes, coordinates, and bisection**: computable products (`Interval.prod`,
   `Interval.prodMap`), coordinate projections (`Interval.coord`), `Π`-boxes (`Interval.pi`),
   midpoints (`NonemptyInterval.boxMidpoint`), coordinate widths (`NonemptyInterval.coordWidth`),
   midpoint bisection (`NonemptyInterval.bisectCoord`), and smear-impact branching scores
   (`NonemptyInterval.smearImpact`).
3. **Chabert--Jaulin contractors, OBBT, and finite-set hull contractors**: the contractor
   predicate (`Optimization.IsContractor`) and its algebra, Optimization-Based Bound Tightening
   (`Optimization.obbtContractor`), the optimal finite-set box-hull contractor
   (`Optimization.finsetHullContractor`) with imperative `List.foldl` step
   (`Optimization.finsetHullStep`) and 3-case trichotomy, and `Fin 2 → ℝ` benchmarks.

## Main declarations

- **Box hulls**: `Interval.boxHull`, `Interval.boxHull_le_iff_subset_coe`,
  `Interval.subset_coe_iff_boxHull_le`, `Interval.boxHull_eq_bot_iff`,
  `Interval.boxHull_eq_pure_iff`, `Interval.boxHull_eq_coe_of_nonempty`, `Interval.convex_coe`,
  `Interval.convexHull_subset_coe_boxHull`, `Interval.infinite_coe_boxHull_of_one_lt_card`,
  `Interval.ssubset_coe_boxHull_of_one_lt_card`, `Interval.ssubset_coe_boxHull_iff`.
- **Products, coordinates, and bisection**: `Interval.prod`, `Interval.coe_prod`,
  `Interval.prodMap`, `Interval.coord`, `Interval.pi`, `Interval.coe_pi`, `Interval.pi_coord`,
  `Interval.coord_pi_of_forall_ne_bot`, `NonemptyInterval.boxMidpoint`,
  `NonemptyInterval.coordWidth`, `NonemptyInterval.bisectCoord`,
  `NonemptyInterval.coe_bisectCoord_union`,
  `NonemptyInterval.coordWidth_bisectCoord_fst_self`,
  `NonemptyInterval.coordWidth_bisectCoord_snd_self`, `NonemptyInterval.smearImpact`.
- **Contractors, OBBT, and finite-set hull contraction**: `Optimization.IsContractor`,
  `Optimization.isContractor_id`, `Optimization.IsContractor.comp`,
  `Optimization.IsContractor.mono_set`, `Optimization.IsContractor.inter`,
  `Optimization.IsContractor.inf`, `Optimization.IsContractor.union`,
  `Optimization.IsContractor.prodMap`, `Optimization.obbtContractor`,
  `Optimization.isContractor_obbtContractor`, `Optimization.finsetHullContractor`,
  `Optimization.isContractor_finsetHullContractor`, `Optimization.finsetHullContractor_idem`,
  `Optimization.finsetHullContractor_le_of_inter_subset`,
  `Optimization.finsetHullContractor_le_of_isContractor`, `Optimization.finsetHullStep`,
  `Optimization.foldl_finsetHullStep_eq_finsetHullContractor`,
  `Optimization.finsetHullContractor_eq_bot_iff`, `Optimization.finsetHullContractor_eq_pure_iff`,
  `Optimization.ssubset_coe_finsetHullContractor_iff`,
  `Optimization.fin2_finsetHullContractor_trichotomy_witness`,
  `Optimization.fin2_bisect_and_obbt_witness`.

## References

* Charlie Vanaret, *Interval constraint programming for globally solving catalog-based
  categorical optimization*, arXiv:2104.03652 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set

/-! ### Part 1: Finite-set box hulls and convexity -/

namespace NonemptyInterval

/-- Every nonempty closed box in `ι → ℝ` is convex over `ℝ`. -/
theorem convex_coe {ι : Type*} (B : NonemptyInterval (ι → ℝ)) : Convex ℝ (B : Set (ι → ℝ)) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · calc B.fst i = (a + b) * B.fst i := by rw [hab, one_mul]
      _ = a * B.fst i + b * B.fst i := add_mul a b _
      _ ≤ a * x i + b * y i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.1 i) ha) (mul_le_mul_of_nonneg_left (hy.1 i) hb)
  · calc a * x i + b * y i ≤ a * B.snd i + b * B.snd i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) ha) (mul_le_mul_of_nonneg_left (hy.2 i) hb)
      _ = (a + b) * B.snd i := (add_mul a b _).symm
      _ = B.snd i := by rw [hab, one_mul]

end NonemptyInterval

namespace Interval

private lemma coe_ne_bot {α : Type*} [LE α] (s : NonemptyInterval α) : (s : Interval α) ≠ ⊥ :=
  WithBot.coe_ne_bot

section BoxHull

variable {α : Type*} [Lattice α]

/-- Closed order-interval hull of a finite set `S : Finset α`, defined as `S.sup Interval.pure`. -/
def boxHull (S : Finset α) : Interval α := S.sup Interval.pure

/-- Unfolded join representation of `Interval.boxHull`. -/
theorem boxHull_def (S : Finset α) : boxHull S = S.sup Interval.pure := rfl

@[simp, grind =] theorem boxHull_empty : boxHull (∅ : Finset α) = ⊥ := Finset.sup_empty

@[simp, grind =] theorem boxHull_singleton (a : α) :
    boxHull ({a} : Finset α) = Interval.pure a := Finset.sup_singleton

/-- Box hull of `Finset.cons a S ha` splits as `Interval.pure a ⊔ boxHull S`. -/
theorem boxHull_cons {a : α} {S : Finset α} (ha : a ∉ S) :
    boxHull (S.cons a ha) = Interval.pure a ⊔ boxHull S := Finset.sup_cons ha

@[simp, grind =] theorem boxHull_insert [DecidableEq α] (a : α) (S : Finset α) :
    boxHull (insert a S) = Interval.pure a ⊔ boxHull S := Finset.sup_insert

/-- Box hull commutes with finite-set union via the interval join `⊔`. -/
theorem boxHull_union [DecidableEq α] (S T : Finset α) :
    boxHull (S ∪ T) = boxHull S ⊔ boxHull T := Finset.sup_union

/-- `Interval.boxHull` is monotone with respect to finite-set inclusion. -/
theorem boxHull_mono {S T : Finset α} (h : S ⊆ T) : boxHull S ≤ boxHull T := Finset.sup_mono h

/-- Galois universal property of `Interval.boxHull`: `boxHull S ≤ B` if and only if a closed
interval `B` contains all points of `S`. -/
@[simp, grind =] theorem boxHull_le_iff_subset_coe {S : Finset α} {B : Interval α} :
    boxHull S ≤ B ↔ (S : Set α) ⊆ (B : Set α) := by
  rw [boxHull_def, Finset.sup_le_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hxB := coe_subset_coe.2 (h x hx); rwa [coe_pure, singleton_subset_iff] at hxB
  · rw [← coe_subset_coe, coe_pure, singleton_subset_iff]; exact h hx

/-- Galois universal property of `Interval.boxHull` (set-inclusion orientation). -/
theorem subset_coe_iff_boxHull_le {S : Finset α} {B : Interval α} :
    (S : Set α) ⊆ (B : Set α) ↔ boxHull S ≤ B :=
  boxHull_le_iff_subset_coe.symm

/-- Every finite set is contained in the underlying set of its box hull. -/
theorem subset_coe_boxHull (S : Finset α) : (S : Set α) ⊆ (boxHull S : Set α) :=
  subset_coe_iff_boxHull_le.2 le_rfl

/-- Every element of a finite set belongs to its box hull. -/
theorem mem_boxHull_of_mem {S : Finset α} {a : α} (ha : a ∈ S) : a ∈ boxHull S :=
  subset_coe_boxHull S ha

/-- If a closed interval `B` encloses `S`, then `B` encloses `boxHull S`. -/
theorem coe_boxHull_subset_of_subset {S : Finset α} {B : Interval α}
    (h : (S : Set α) ⊆ (B : Set α)) : (boxHull S : Set α) ⊆ (B : Set α) :=
  coe_subset_coe.2 (subset_coe_iff_boxHull_le.1 h)

@[simp] theorem boxHull_eq_bot_iff {S : Finset α} : boxHull S = ⊥ ↔ S = ∅ := by
  rw [boxHull_def, Finset.sup_eq_bot_iff, Finset.eq_empty_iff_forall_notMem]; simp

/-- `boxHull S` is non-bottom if and only if `S` is nonempty. -/
theorem boxHull_ne_bot_iff {S : Finset α} : boxHull S ≠ ⊥ ↔ S.Nonempty := by
  rw [ne_eq, boxHull_eq_bot_iff, ← Finset.ne_empty_iff_nonempty]

/-- `boxHull S` equals `Interval.pure a` if and only if `S = {a}`. -/
theorem boxHull_eq_pure_iff {S : Finset α} {a : α} : boxHull S = Interval.pure a ↔ S = {a} := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ boxHull_singleton a⟩
  obtain ⟨x₀, hx₀⟩ := boxHull_ne_bot_iff.1 (h ▸ pure_ne_bot)
  have hmem : ∀ x ∈ S, x = a := fun x hx ↦ by
    have hx' : x ∈ (Interval.pure a : Set α) := h ▸ mem_boxHull_of_mem hx
    rwa [coe_pure, mem_singleton_iff] at hx'
  exact Finset.eq_singleton_iff_unique_mem.2 ⟨hmem x₀ hx₀ ▸ hx₀, hmem⟩

private lemma fst_sup'_pure {S : Finset α} (hS : S.Nonempty) :
    (S.sup' hS NonemptyInterval.pure).fst = S.inf' hS id := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton _ => rfl
  | cons _ _ _ hT ih =>
    rw [Finset.sup'_cons hT, Finset.inf'_cons hT, NonemptyInterval.fst_sup, ih]; rfl

private lemma snd_sup'_pure {S : Finset α} (hS : S.Nonempty) :
    (S.sup' hS NonemptyInterval.pure).snd = S.sup' hS id := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton _ => rfl
  | cons _ _ _ hT ih =>
    rw [Finset.sup'_cons hT, Finset.sup'_cons hT, NonemptyInterval.snd_sup, ih]; rfl

/-- Explicit endpoint representation `[inf' S, sup' S]` of `boxHull S` when `S` is nonempty. -/
theorem boxHull_eq_coe_of_nonempty {S : Finset α} (hS : S.Nonempty) :
    boxHull S = ((⟨⟨S.inf' hS id, S.sup' hS id⟩,
      Finset.inf'_le_of_le id hS.choose_spec (Finset.le_sup' id hS.choose_spec)⟩ :
      NonemptyInterval α) : Interval α) := by
  have hcoe : ((S.sup' hS NonemptyInterval.pure : NonemptyInterval α) : Interval α) = boxHull S :=
    Finset.coe_sup' hS NonemptyInterval.pure
  rw [← hcoe, coe_inj]
  exact NonemptyInterval.toProd_injective (Prod.ext (fst_sup'_pure hS) (snd_sup'_pure hS))

end BoxHull

section BoxHullReal

variable {ι : Type*}

/-- Every closed interval box in `ι → ℝ` (empty or nonempty) is convex over `ℝ`. -/
theorem convex_coe (B : Interval (ι → ℝ)) : Convex ℝ (B : Set (ι → ℝ)) := by
  cases B with
  | bot => exact convex_empty
  | coe s => exact s.convex_coe

/-- The convex hull of any finite point set `S : Finset (ι → ℝ)` is contained in `boxHull S`. -/
theorem convexHull_subset_coe_boxHull (S : Finset (ι → ℝ)) :
    convexHull ℝ (S : Set (ι → ℝ)) ⊆ (boxHull S : Set (ι → ℝ)) :=
  convexHull_min (subset_coe_boxHull S) (convex_coe (boxHull S))

/-- Whenever `S : Finset (ι → ℝ)` satisfies `1 < S.card`, `(boxHull S : Set (ι → ℝ))` is
infinite. -/
theorem infinite_coe_boxHull_of_one_lt_card {S : Finset (ι → ℝ)} (hS : 1 < S.card) :
    (boxHull S : Set (ι → ℝ)).Infinite := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hS
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  let segMap : ℝ → (ι → ℝ) := fun t ↦ (1 - t) • x + t • y
  have hinj : Injective segMap := fun t₁ t₂ ht ↦ by
    have hti := congr_fun ht i
    simp only [segMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hti
    have hmul : (t₁ - t₂) * (y i - x i) = 0 := by linarith
    exact (mul_eq_zero.1 hmul).elim sub_eq_zero.1 fun hyx ↦ absurd (sub_eq_zero.1 hyx).symm hi
  have hsub : segMap '' Icc (0 : ℝ) 1 ⊆ (boxHull S : Set (ι → ℝ)) := by
    rintro _ ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
    exact (convex_coe (boxHull S)) (mem_boxHull_of_mem hx) (mem_boxHull_of_mem hy)
      (sub_nonneg.2 ht₁) ht₀ (sub_add_cancel 1 t)
  exact ((Icc_infinite zero_lt_one).image hinj.injOn).mono hsub

/-- Whenever `S : Finset (ι → ℝ)` satisfies `1 < S.card`, `S` is a strict subset of its box hull. -/
theorem ssubset_coe_boxHull_of_one_lt_card {S : Finset (ι → ℝ)} (hS : 1 < S.card) :
    (S : Set (ι → ℝ)) ⊂ (boxHull S : Set (ι → ℝ)) :=
  ssubset_iff_subset_ne.2 ⟨subset_coe_boxHull S,
    fun heq ↦ infinite_coe_boxHull_of_one_lt_card hS (heq ▸ S.finite_toSet)⟩

/-- `(S : Set (ι → ℝ)) ⊂ (boxHull S : Set (ι → ℝ))` holds if and only if `1 < S.card`. -/
theorem ssubset_coe_boxHull_iff {S : Finset (ι → ℝ)} :
    (S : Set (ι → ℝ)) ⊂ (boxHull S : Set (ι → ℝ)) ↔ 1 < S.card := by
  refine ⟨fun hss ↦ ?_, ssubset_coe_boxHull_of_one_lt_card⟩
  by_contra hle; push Not at hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h0 | h1
  · rw [Finset.card_eq_zero.1 h0] at hss; simp at hss
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1; simp at hss

end BoxHullReal

/-! ### Part 2: Product boxes, coordinate projections, and `Π`-product boxes -/

section Prod
variable {α β : Type*}

section Preorder
variable [Preorder α] [Preorder β]

/-- Cartesian product of two order intervals, returning `⊥` whenever either factor is `⊥`. -/
def prod (X : Interval α) (Y : Interval β) : Interval (α × β) :=
  match X, Y with
  | ⊥, _ => ⊥
  | _, ⊥ => ⊥
  | some s, some t => coe ⟨⟨(s.fst, t.fst), (s.snd, t.snd)⟩, ⟨s.fst_le_snd, t.fst_le_snd⟩⟩

theorem prod_def (X : Interval α) (Y : Interval β) :
    X.prod Y = match X, Y with
      | ⊥, _ => ⊥
      | _, ⊥ => ⊥
      | some s, some t =>
        coe ⟨⟨(s.fst, t.fst), (s.snd, t.snd)⟩, ⟨s.fst_le_snd, t.fst_le_snd⟩⟩ := rfl

@[simp] theorem bot_prod (Y : Interval β) : (⊥ : Interval α).prod Y = ⊥ := rfl

@[simp] theorem prod_bot (X : Interval α) : X.prod (⊥ : Interval β) = ⊥ := by cases X <;> rfl

theorem coe_prod_coe (s : NonemptyInterval α) (t : NonemptyInterval β) :
    (s : Interval α).prod (t : Interval β) =
      (⟨⟨(s.fst, t.fst), (s.snd, t.snd)⟩, ⟨s.fst_le_snd, t.fst_le_snd⟩⟩ :
        NonemptyInterval (α × β)) := rfl

@[simp] theorem prod_eq_bot_iff {X : Interval α} {Y : Interval β} :
    X.prod Y = ⊥ ↔ X = ⊥ ∨ Y = ⊥ := by
  cases X with
  | bot => simp
  | coe _ => cases Y with
    | bot => simp
    | coe _ => exact iff_of_false (coe_ne_bot _) (by simp [coe_ne_bot])

/-- `Interval.prod` is monotone in both interval arguments. -/
theorem prod_mono {X₁ X₂ : Interval α} {Y₁ Y₂ : Interval β}
    (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) : X₁.prod Y₁ ≤ X₂.prod Y₂ := by
  cases X₁ with
  | bot => exact bot_le
  | coe s₁ => cases Y₁ with
    | bot => rw [prod_bot]; exact bot_le
    | coe t₁ => cases X₂ with
      | bot => exact (WithBot.not_coe_le_bot s₁ hX).elim
      | coe s₂ => cases Y₂ with
        | bot => exact (WithBot.not_coe_le_bot t₁ hY).elim
        | coe t₂ =>
          rw [coe_le_coe] at hX hY; rw [coe_prod_coe, coe_prod_coe, coe_le_coe]
          exact ⟨⟨hX.1, hY.1⟩, ⟨hX.2, hY.2⟩⟩

/-- Lift a pair of interval maps on `α` and `β` to a product-box map on `α × β`. -/
def prodMap (C₁ : Interval α → Interval α) (C₂ : Interval β → Interval β)
    (B : Interval (α × β)) : Interval (α × β) :=
  match B with
  | ⊥ => ⊥
  | some s =>
    (C₁ (⟨⟨s.fst.1, s.snd.1⟩, s.fst_le_snd.1⟩ : NonemptyInterval α)).prod
      (C₂ (⟨⟨s.fst.2, s.snd.2⟩, s.fst_le_snd.2⟩ : NonemptyInterval β))

theorem prodMap_def (C₁ : Interval α → Interval α) (C₂ : Interval β → Interval β)
    (B : Interval (α × β)) :
    prodMap C₁ C₂ B = match B with
      | ⊥ => ⊥
      | some s =>
        (C₁ (⟨⟨s.fst.1, s.snd.1⟩, s.fst_le_snd.1⟩ : NonemptyInterval α)).prod
          (C₂ (⟨⟨s.fst.2, s.snd.2⟩, s.fst_le_snd.2⟩ : NonemptyInterval β)) := rfl

@[simp] theorem prodMap_bot (C₁ : Interval α → Interval α) (C₂ : Interval β → Interval β) :
    prodMap C₁ C₂ ⊥ = ⊥ := rfl

theorem prodMap_coe (C₁ : Interval α → Interval α) (C₂ : Interval β → Interval β)
    (s : NonemptyInterval (α × β)) :
    prodMap C₁ C₂ (s : Interval (α × β)) =
      (C₁ (⟨⟨s.fst.1, s.snd.1⟩, s.fst_le_snd.1⟩ : NonemptyInterval α)).prod
        (C₂ (⟨⟨s.fst.2, s.snd.2⟩, s.fst_le_snd.2⟩ : NonemptyInterval β)) := rfl
end Preorder

section PartialOrder
variable [PartialOrder α] [PartialOrder β]
@[simp, norm_cast] theorem coe_prod (X : Interval α) (Y : Interval β) :
    (X.prod Y : Set (α × β)) = (X : Set α) ×ˢ (Y : Set β) := by
  cases X with
  | bot => simp
  | coe _ => cases Y with
    | bot => simp
    | coe _ =>
      ext p; exact ⟨fun hp ↦ ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2, hp.2.2⟩⟩,
        fun hp ↦ ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2, hp.2.2⟩⟩⟩

@[simp, grind =] theorem mem_prod_iff {X : Interval α} {Y : Interval β} {p : α × β} :
    p ∈ X.prod Y ↔ p.1 ∈ X ∧ p.2 ∈ Y := by rw [← SetLike.mem_coe, coe_prod, mem_prod]; rfl
end PartialOrder
end Prod

section CoordAndPi
variable {ι : Type*} {π : ι → Type*}

section CoordPreorder
variable [∀ i, Preorder (π i)]
/-- Projection of a box in `∀ i, π i` onto its `i`-th coordinate interval. -/
def coord (B : Interval (∀ i, π i)) (i : ι) : Interval (π i) :=
  match B with
  | ⊥ => ⊥
  | some s => coe ⟨⟨s.fst i, s.snd i⟩, s.fst_le_snd i⟩

theorem coord_def (B : Interval (∀ i, π i)) (i : ι) :
    B.coord i = match B with
      | ⊥ => ⊥
      | some s => coe ⟨⟨s.fst i, s.snd i⟩, s.fst_le_snd i⟩ := rfl

@[simp] theorem coord_bot (i : ι) : (⊥ : Interval (∀ j, π j)).coord i = ⊥ := rfl

theorem coord_coe (s : NonemptyInterval (∀ j, π j)) (i : ι) :
    (s : Interval (∀ j, π j)).coord i =
      (⟨⟨s.fst i, s.snd i⟩, s.fst_le_snd i⟩ : NonemptyInterval (π i)) := rfl

@[simp] theorem coord_eq_bot_iff {B : Interval (∀ i, π i)} {i : ι} : B.coord i = ⊥ ↔ B = ⊥ := by
  cases B with
  | bot => simp
  | coe s => exact iff_of_false (coe_ne_bot _) (coe_ne_bot s)

/-- `Interval.coord` is monotone with respect to the interval order. -/
theorem coord_mono {B₁ B₂ : Interval (∀ i, π i)} (h : B₁ ≤ B₂) (i : ι) :
    B₁.coord i ≤ B₂.coord i := by
  cases B₁ with
  | bot => exact bot_le
  | coe s₁ => cases B₂ with
    | bot => exact (WithBot.not_coe_le_bot s₁ h).elim
    | coe s₂ => rw [coe_le_coe] at h; rw [coord_coe, coord_coe, coe_le_coe]; exact ⟨h.1 i, h.2 i⟩
end CoordPreorder

/-- Extract the underlying `NonemptyInterval α` from a non-bottom `B : Interval α`. -/
def toNonempty {α : Type*} [LE α] : ∀ (B : Interval α), B ≠ ⊥ → NonemptyInterval α
  | ⊥, h => absurd rfl h
  | (s : NonemptyInterval α), _ => s

@[simp] theorem coe_toNonempty {α : Type*} [LE α] (B : Interval α) (h : B ≠ ⊥) :
    (toNonempty B h : Interval α) = B := by
  cases B with
  | bot => exact absurd rfl h
  | coe _ => rfl

private lemma mem_toNonempty_iff {α : Type*} [PartialOrder α] {B : Interval α} (h : B ≠ ⊥)
    {x : α} : x ∈ toNonempty B h ↔ x ∈ B := by
  cases B with
  | bot => exact absurd rfl h
  | coe _ => rfl

section PiPartialOrder

variable [∀ i, PartialOrder (π i)]

/-- Coordinate evaluation sends members of `B` to members of `B.coord i`. -/
theorem mem_coord_of_mem {B : Interval (∀ i, π i)} {x : ∀ i, π i} (hx : x ∈ B) (i : ι) :
    x i ∈ B.coord i := by
  cases B with
  | bot => cases hx
  | coe _ => exact ⟨hx.1 i, hx.2 i⟩

/-- Product box in `∀ i, π i` assembled from a coordinate family `f : ∀ i, Interval (π i)`:
if every `f i` is non-bottom, lifts each coordinate interval to `NonemptyInterval (π i)` and
forms the coordinatewise box; otherwise returns `⊥`. -/
noncomputable def pi (f : ∀ i, Interval (π i)) : Interval (∀ i, π i) := by
  classical
  exact if h : ∀ i, f i ≠ ⊥ then
    coe ⟨⟨fun i ↦ (toNonempty (f i) (h i)).fst, fun i ↦ (toNonempty (f i) (h i)).snd⟩,
      fun i ↦ (toNonempty (f i) (h i)).fst_le_snd⟩
  else ⊥

/-- Unfolded conditional definition of `Interval.pi`. -/
theorem pi_def (f : ∀ i, Interval (π i)) [Decidable (∀ i, f i ≠ ⊥)] :
    Interval.pi f = if h : ∀ i, f i ≠ ⊥ then
        coe ⟨⟨fun i ↦ (toNonempty (f i) (h i)).fst, fun i ↦ (toNonempty (f i) (h i)).snd⟩,
          fun i ↦ (toNonempty (f i) (h i)).fst_le_snd⟩
      else ⊥ := by unfold Interval.pi; congr!

@[simp, norm_cast] theorem coe_pi (f : ∀ i, Interval (π i)) :
    (Interval.pi f : Set (∀ i, π i)) = Set.univ.pi fun i ↦ (f i : Set (π i)) := by
  classical
  rw [pi_def]
  split_ifs with h
  · ext x
    simp only [coe_coe, NonemptyInterval.coe_def, mem_Icc, Pi.le_def, mem_univ_pi, ← forall_and]
    exact forall_congr' fun i ↦ mem_toNonempty_iff (h i)
  · push Not at h; obtain ⟨i, hi⟩ := h; rw [coe_bot]; ext x
    simp only [mem_empty_iff_false, mem_univ_pi, false_iff, not_forall]
    exact ⟨i, by simp [hi]⟩

/-- Membership in `Interval.pi f` is coordinatewise membership in each `f i`. -/
@[simp, grind =] theorem mem_pi_iff {f : ∀ i, Interval (π i)} {x : ∀ i, π i} :
    x ∈ Interval.pi f ↔ ∀ i, x i ∈ f i := by rw [← SetLike.mem_coe, coe_pi, mem_univ_pi]; rfl

@[simp] theorem pi_eq_bot_iff {f : ∀ i, Interval (π i)} : Interval.pi f = ⊥ ↔ ∃ i, f i = ⊥ := by
  classical
  rw [pi_def]; split_ifs with h
  · exact iff_of_false (coe_ne_bot _) fun ⟨i, hi⟩ ↦ h i hi
  · push Not at h; exact iff_of_true rfl h

/-- `Interval.pi` is coordinatewise monotone. -/
theorem pi_mono {f g : ∀ i, Interval (π i)} (h : ∀ i, f i ≤ g i) :
    Interval.pi f ≤ Interval.pi g := by
  rw [← coe_subset_coe, coe_pi, coe_pi]; exact Set.pi_mono fun i _ ↦ coe_subset_coe.2 (h i)

@[simp] theorem pi_coord [Nonempty ι] (B : Interval (∀ i, π i)) : Interval.pi B.coord = B := by
  apply SetLike.coe_injective; rw [coe_pi]
  cases B with
  | bot =>
    obtain ⟨i₀⟩ := ‹Nonempty ι›; ext x
    simp only [coord_bot, coe_bot, mem_univ_pi, mem_empty_iff_false, iff_false, not_forall]
    exact ⟨i₀, not_false⟩
  | coe s =>
    simpa only [coord_coe, coe_coe, NonemptyInterval.coe_def] using Set.pi_univ_Icc s.fst s.snd

/-- Coordinate projection of `Interval.pi f` recovers `f i` when all coordinates are non-bottom. -/
theorem coord_pi_of_forall_ne_bot {f : ∀ i, Interval (π i)} (hf : ∀ j, f j ≠ ⊥) (i : ι) :
    (Interval.pi f).coord i = f i := by
  classical rw [pi_def]; split_ifs; rw [coord_coe]; exact coe_toNonempty (f i) (hf i)

end PiPartialOrder

end CoordAndPi

end Interval

/-! ### Box midpoint, coordinate width, bisection, and smear impact -/

namespace NonemptyInterval
section MidpointWidthBisect
variable {ι : Type*}

/-- Coordinatewise midpoint `(B.fst i + B.snd i) / 2` of a nonempty box in `ι → ℝ`. -/
noncomputable def boxMidpoint (B : NonemptyInterval (ι → ℝ)) : ι → ℝ :=
  fun i ↦ (B.fst i + B.snd i) / 2

theorem boxMidpoint_def (B : NonemptyInterval (ι → ℝ)) :
    B.boxMidpoint = fun i ↦ (B.fst i + B.snd i) / 2 := rfl

@[simp, grind =] theorem boxMidpoint_apply (B : NonemptyInterval (ι → ℝ)) (i : ι) :
    B.boxMidpoint i = (B.fst i + B.snd i) / 2 := rfl

/-- The midpoint of any nonempty box in `ι → ℝ` belongs to that box. -/
theorem boxMidpoint_mem (B : NonemptyInterval (ι → ℝ)) : B.boxMidpoint ∈ B := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    · have hle := B.fst_le_snd i; simp [boxMidpoint_apply]; linarith

@[simp] theorem boxMidpoint_pure (x : ι → ℝ) : (NonemptyInterval.pure x).boxMidpoint = x := by
  ext i; simp [boxMidpoint_apply]

/-- Width `B.snd i - B.fst i` of a nonempty box `B` along coordinate `i`. -/
def coordWidth (B : NonemptyInterval (ι → ℝ)) (i : ι) : ℝ := B.snd i - B.fst i

theorem coordWidth_def (B : NonemptyInterval (ι → ℝ)) :
    B.coordWidth = fun i ↦ B.snd i - B.fst i := rfl

@[grind =] theorem coordWidth_apply (B : NonemptyInterval (ι → ℝ)) (i : ι) :
    B.coordWidth i = B.snd i - B.fst i := rfl

/-- Every coordinate width of a nonempty box in `ι → ℝ` is nonnegative. -/
theorem coordWidth_nonneg (B : NonemptyInterval (ι → ℝ)) (i : ι) : 0 ≤ B.coordWidth i :=
  sub_nonneg.2 (B.fst_le_snd i)

@[simp] theorem coordWidth_eq_zero_iff {B : NonemptyInterval (ι → ℝ)} {i : ι} :
    B.coordWidth i = 0 ↔ B.fst i = B.snd i := by rw [coordWidth_apply, sub_eq_zero, eq_comm]

@[simp] theorem coordWidth_pure (x : ι → ℝ) (i : ι) : (NonemptyInterval.pure x).coordWidth i = 0 :=
  sub_self (x i)

section Bisect
variable [DecidableEq ι]

/-- Bisect a nonempty box `B` in `ι → ℝ` along coordinate `i` at its midpoint. -/
noncomputable def bisectCoord (B : NonemptyInterval (ι → ℝ)) (i : ι) :
    NonemptyInterval (ι → ℝ) × NonemptyInterval (ι → ℝ) :=
  (⟨⟨B.fst, Function.update B.snd i (B.boxMidpoint i)⟩, fun j ↦ by
      obtain rfl | hji := eq_or_ne j i
      · simpa only [Function.update_self] using (B.boxMidpoint_mem).1 j
      · simpa only [Function.update_of_ne hji] using B.fst_le_snd j⟩,
   ⟨⟨Function.update B.fst i (B.boxMidpoint i), B.snd⟩, fun j ↦ by
      obtain rfl | hji := eq_or_ne j i
      · simpa only [Function.update_self] using (B.boxMidpoint_mem).2 j
      · simpa only [Function.update_of_ne hji] using B.fst_le_snd j⟩)

theorem bisectCoord_def (B : NonemptyInterval (ι → ℝ)) (i : ι) :
    (B.bisectCoord i).1.toProd = (B.fst, Function.update B.snd i (B.boxMidpoint i)) ∧
      (B.bisectCoord i).2.toProd = (Function.update B.fst i (B.boxMidpoint i), B.snd) := ⟨rfl, rfl⟩

@[simp] theorem fst_bisectCoord_fst (B : NonemptyInterval (ι → ℝ)) (i : ι) :
    (B.bisectCoord i).1.fst = B.fst := rfl

@[simp] theorem snd_bisectCoord_fst (B : NonemptyInterval (ι → ℝ)) (i : ι) :
    (B.bisectCoord i).1.snd = Function.update B.snd i (B.boxMidpoint i) := rfl

@[simp] theorem fst_bisectCoord_snd (B : NonemptyInterval (ι → ℝ)) (i : ι) :
    (B.bisectCoord i).2.fst = Function.update B.fst i (B.boxMidpoint i) := rfl

@[simp] theorem snd_bisectCoord_snd (B : NonemptyInterval (ι → ℝ)) (i : ι) :
    (B.bisectCoord i).2.snd = B.snd := rfl

/-- The lower child of `bisectCoord` is a sub-box of `B`. -/
theorem bisectCoord_fst_le (B : NonemptyInterval (ι → ℝ)) (i : ι) : (B.bisectCoord i).1 ≤ B := by
  refine ⟨le_rfl, fun j ↦ ?_⟩; obtain rfl | hji := eq_or_ne j i
  · simpa only [snd_bisectCoord_fst, Function.update_self] using (B.boxMidpoint_mem).2 j
  · simp [snd_bisectCoord_fst, Function.update_of_ne hji]

/-- The upper child of `bisectCoord` is a sub-box of `B`. -/
theorem bisectCoord_snd_le (B : NonemptyInterval (ι → ℝ)) (i : ι) : (B.bisectCoord i).2 ≤ B := by
  refine ⟨fun j ↦ ?_, le_rfl⟩; obtain rfl | hji := eq_or_ne j i
  · simpa only [fst_bisectCoord_snd, Function.update_self] using (B.boxMidpoint_mem).1 j
  · simp [fst_bisectCoord_snd, Function.update_of_ne hji]

/-- Coordinate bisection covers `B` without loss: the union of both child boxes equals `B`. -/
theorem coe_bisectCoord_union (B : NonemptyInterval (ι → ℝ)) (i : ι) :
    ((B.bisectCoord i).1 : Set (ι → ℝ)) ∪ ((B.bisectCoord i).2 : Set (ι → ℝ)) =
      (B : Set (ι → ℝ)) := by
  refine Subset.antisymm (union_subset
    (coe_subset_coe.2 (B.bisectCoord_fst_le i)) (coe_subset_coe.2 (B.bisectCoord_snd_le i))) ?_
  intro x hx; rcases le_total (x i) (B.boxMidpoint i) with hle | hge
  · refine Or.inl ⟨hx.1, fun j ↦ ?_⟩; obtain rfl | hji := eq_or_ne j i
    · simpa only [snd_bisectCoord_fst, Function.update_self] using hle
    · simpa only [snd_bisectCoord_fst, Function.update_of_ne hji] using hx.2 j
  · refine Or.inr ⟨fun j ↦ ?_, hx.2⟩; obtain rfl | hji := eq_or_ne j i
    · simpa only [fst_bisectCoord_snd, Function.update_self] using hge
    · simpa only [fst_bisectCoord_snd, Function.update_of_ne hji] using hx.1 j

/-- Bisecting `B` along coordinate `i` halves the width of the lower child along `i`. -/
@[simp] theorem coordWidth_bisectCoord_fst_self (B : NonemptyInterval (ι → ℝ)) (i : ι) :
    (B.bisectCoord i).1.coordWidth i = B.coordWidth i / 2 := by
  simp only [coordWidth_apply, fst_bisectCoord_fst, snd_bisectCoord_fst, Function.update_self,
    boxMidpoint_apply]; ring

/-- Bisecting `B` along coordinate `i` halves the width of the upper child along `i`. -/
@[simp] theorem coordWidth_bisectCoord_snd_self (B : NonemptyInterval (ι → ℝ)) (i : ι) :
    (B.bisectCoord i).2.coordWidth i = B.coordWidth i / 2 := by
  simp only [coordWidth_apply, fst_bisectCoord_snd, snd_bisectCoord_snd, Function.update_self,
    boxMidpoint_apply]; ring

/-- Bisecting `B` along `i` preserves every other coordinate width `j ≠ i` of the lower child. -/
theorem coordWidth_bisectCoord_fst_of_ne (B : NonemptyInterval (ι → ℝ)) {i j : ι} (hji : j ≠ i) :
    (B.bisectCoord i).1.coordWidth j = B.coordWidth j := by
  simp [coordWidth_apply, Function.update_of_ne hji]

/-- Bisecting `B` along `i` preserves every other coordinate width `j ≠ i` of the upper child. -/
theorem coordWidth_bisectCoord_snd_of_ne (B : NonemptyInterval (ι → ℝ)) {i j : ι} (hji : j ≠ i) :
    (B.bisectCoord i).2.coordWidth j = B.coordWidth j := by
  simp [coordWidth_apply, Function.update_of_ne hji]
end Bisect

/-- Kearfott--Csendes smear-impact branching score `|gradMag i| * B.coordWidth i`. -/
def smearImpact (B : NonemptyInterval (ι → ℝ)) (gradMag : ι → ℝ) (i : ι) : ℝ :=
  |gradMag i| * B.coordWidth i

theorem smearImpact_def (B : NonemptyInterval (ι → ℝ)) (gradMag : ι → ℝ) :
    B.smearImpact gradMag = fun i ↦ |gradMag i| * B.coordWidth i := rfl

@[simp, grind =] theorem smearImpact_apply (B : NonemptyInterval (ι → ℝ)) (gradMag : ι → ℝ)
    (i : ι) : B.smearImpact gradMag i = |gradMag i| * B.coordWidth i := rfl

/-- The smear-impact branching score is nonnegative along every coordinate. -/
theorem smearImpact_nonneg (B : NonemptyInterval (ι → ℝ)) (gradMag : ι → ℝ) (i : ι) :
    0 ≤ B.smearImpact gradMag i := mul_nonneg (abs_nonneg _) (B.coordWidth_nonneg i)

/-- Bisecting along coordinate `i` halves the smear impact of the lower child along `i`. -/
theorem smearImpact_bisectCoord_fst_self [DecidableEq ι] (B : NonemptyInterval (ι → ℝ))
    (gradMag : ι → ℝ) (i : ι) :
    (B.bisectCoord i).1.smearImpact gradMag i = B.smearImpact gradMag i / 2 := by
  rw [smearImpact_apply, coordWidth_bisectCoord_fst_self, smearImpact_apply, mul_div_assoc]

/-- Bisecting along coordinate `i` halves the smear impact of the upper child along `i`. -/
theorem smearImpact_bisectCoord_snd_self [DecidableEq ι] (B : NonemptyInterval (ι → ℝ))
    (gradMag : ι → ℝ) (i : ι) :
    (B.bisectCoord i).2.smearImpact gradMag i = B.smearImpact gradMag i / 2 := by
  rw [smearImpact_apply, coordWidth_bisectCoord_snd_self, smearImpact_apply, mul_div_assoc]
end MidpointWidthBisect
end NonemptyInterval

/-! ### Part 3: Chabert--Jaulin contractors, OBBT, and optimal finite-set contractors -/

namespace Optimization

section ContractorAlgebra

section PartialOrder
variable {α : Type*} [PartialOrder α]

/-- Chabert--Jaulin contractor predicate for `S : Set α`: an operator `C : Interval α → Interval α`
is contractive (`C B ≤ B`) and complete (`(B : Set α) ∩ S ⊆ (C B : Set α)`). -/
def IsContractor (S : Set α) (C : Interval α → Interval α) : Prop :=
  (∀ B : Interval α, C B ≤ B) ∧ (∀ B : Interval α, (B : Set α) ∩ S ⊆ (C B : Set α))

theorem isContractor_def (S : Set α) (C : Interval α → Interval α) :
    IsContractor S C =
      ((∀ B : Interval α, C B ≤ B) ∧ (∀ B : Interval α, (B : Set α) ∩ S ⊆ (C B : Set α))) := rfl

@[simp, grind =] theorem isContractor_iff {S : Set α} {C : Interval α → Interval α} :
    IsContractor S C ↔
      (∀ B : Interval α, C B ≤ B) ∧ (∀ B : Interval α, (B : Set α) ∩ S ⊆ (C B : Set α)) := Iff.rfl

/-- Contractiveness (`C B ≤ B`) of a contractor `C`. -/
theorem IsContractor.le {S : Set α} {C : Interval α → Interval α}
    (hC : IsContractor S C) (B : Interval α) : C B ≤ B := hC.1 B

/-- Set-level contractiveness `(C B : Set α) ⊆ (B : Set α)` of a contractor `C`. -/
theorem IsContractor.coe_subset {S : Set α} {C : Interval α → Interval α}
    (hC : IsContractor S C) (B : Interval α) : (C B : Set α) ⊆ (B : Set α) :=
  Interval.coe_subset_coe.2 (hC.le B)

/-- Completeness `(B : Set α) ∩ S ⊆ (C B : Set α)` of a contractor `C`. -/
theorem IsContractor.inter_subset {S : Set α} {C : Interval α → Interval α}
    (hC : IsContractor S C) (B : Interval α) : (B : Set α) ∩ S ⊆ (C B : Set α) := hC.2 B

/-- Exact preservation of feasible points inside `B`: `(C B : Set α) ∩ S = (B : Set α) ∩ S`. -/
theorem IsContractor.inter_eq {S : Set α} {C : Interval α → Interval α}
    (hC : IsContractor S C) (B : Interval α) : (C B : Set α) ∩ S = (B : Set α) ∩ S :=
  Subset.antisymm (inter_subset_inter_left S (hC.coe_subset B))
    (subset_inter (hC.inter_subset B) inter_subset_right)

/-- Pointwise completeness: every `x ∈ B` with `x ∈ S` remains in `C B`. -/
theorem IsContractor.mem_of_mem {S : Set α} {C : Interval α → Interval α}
    (hC : IsContractor S C) {B : Interval α} {x : α} (hxB : x ∈ B) (hxS : x ∈ S) : x ∈ C B :=
  hC.inter_subset B ⟨hxB, hxS⟩

/-- Certified pruning soundness: if `C B = ⊥`, then `B` contains no point of `S`. -/
theorem IsContractor.disjoint_of_eq_bot {S : Set α} {C : Interval α → Interval α}
    (hC : IsContractor S C) {B : Interval α} (hbot : C B = ⊥) : (B : Set α) ∩ S = ∅ :=
  Subset.antisymm (by simpa only [hbot, Interval.coe_bot] using hC.inter_subset B) (empty_subset _)

/-- Every contractor fixes the empty box `⊥`. -/
theorem IsContractor.apply_bot {S : Set α} {C : Interval α → Interval α}
    (hC : IsContractor S C) : C ⊥ = ⊥ := le_bot_iff.1 (hC.le ⊥)

/-- The identity map is a contractor for every target set `S`. -/
theorem isContractor_id (S : Set α) : IsContractor S id :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ inter_subset_left⟩

/-- Contractors for `S` are closed under sequential composition `C₁ ∘ C₂`. -/
theorem IsContractor.comp {S : Set α} {C₁ C₂ : Interval α → Interval α}
    (h₁ : IsContractor S C₁) (h₂ : IsContractor S C₂) : IsContractor S (C₁ ∘ C₂) :=
  ⟨fun B ↦ (h₁.le (C₂ B)).trans (h₂.le B),
   fun _ _ hx ↦ h₁.mem_of_mem (h₂.mem_of_mem hx.1 hx.2) hx.2⟩

/-- Target-set antimonotonicity: any contractor for `T` is also a contractor for `S ⊆ T`. -/
theorem IsContractor.mono_set {S T : Set α} {C : Interval α → Interval α}
    (hST : S ⊆ T) (hC : IsContractor T C) : IsContractor S C :=
  ⟨hC.le, fun B ↦ (inter_subset_inter_right (B : Set α) hST).trans (hC.inter_subset B)⟩

/-- Cartesian product lift: if `C₁` contracts for `S₁` and `C₂` contracts for `S₂`, then
`Interval.prodMap C₁ C₂` contracts for `S₁ ×ˢ S₂`. -/
theorem IsContractor.prodMap {β : Type*} [PartialOrder β] {S₁ : Set α} {S₂ : Set β}
    {C₁ : Interval α → Interval α} {C₂ : Interval β → Interval β}
    (h₁ : IsContractor S₁ C₁) (h₂ : IsContractor S₂ C₂) :
    IsContractor (S₁ ×ˢ S₂) (Interval.prodMap C₁ C₂) := by
  refine ⟨fun B ↦ ?_, fun B p hp ↦ ?_⟩
  · cases B with
    | bot => exact bot_le
    | coe s =>
      let s₁ : NonemptyInterval α := ⟨⟨s.fst.1, s.snd.1⟩, s.fst_le_snd.1⟩
      let s₂ : NonemptyInterval β := ⟨⟨s.fst.2, s.snd.2⟩, s.fst_le_snd.2⟩
      have hprod : (s₁ : Interval α).prod (s₂ : Interval β) = (s : Interval (α × β)) := rfl
      simpa only [Interval.prodMap_coe, hprod] using Interval.prod_mono (h₁.le s₁) (h₂.le s₂)
  · cases B with
    | bot => cases hp.1
    | coe _ =>
      rw [Interval.prodMap_coe, Interval.coe_prod]
      exact ⟨h₁.mem_of_mem ⟨hp.1.1.1, hp.1.2.1⟩ hp.2.1,
        h₂.mem_of_mem ⟨hp.1.1.2, hp.1.2.2⟩ hp.2.2⟩
end PartialOrder

section Lattice
variable {α : Type*} [Lattice α]

/-- Pointwise interval meet `B ↦ C₁ B ⊓ C₂ B` of contractors for `S₁` and `S₂` contracts for
`S₁ ∩ S₂`. -/
theorem IsContractor.inter [DecidableLE α] {S₁ S₂ : Set α} {C₁ C₂ : Interval α → Interval α}
    (h₁ : IsContractor S₁ C₁) (h₂ : IsContractor S₂ C₂) :
    IsContractor (S₁ ∩ S₂) (fun B ↦ C₁ B ⊓ C₂ B) := by
  refine ⟨fun B ↦ inf_le_left.trans (h₁.le B), fun B x hx ↦ ?_⟩
  rw [Interval.coe_inf]; exact ⟨h₁.mem_of_mem hx.1 hx.2.1, h₂.mem_of_mem hx.1 hx.2.2⟩

/-- Pointwise interval meet `B ↦ C₁ B ⊓ C₂ B` preserves contractors for a common target set `S`. -/
theorem IsContractor.inf [DecidableLE α] {S : Set α} {C₁ C₂ : Interval α → Interval α}
    (h₁ : IsContractor S C₁) (h₂ : IsContractor S C₂) :
    IsContractor S (fun B ↦ C₁ B ⊓ C₂ B) := by simpa only [inter_self] using h₁.inter h₂

/-- Pointwise interval join `B ↦ C₁ B ⊔ C₂ B` of contractors for `S₁` and `S₂` contracts for
`S₁ ∪ S₂`. -/
theorem IsContractor.union {S₁ S₂ : Set α} {C₁ C₂ : Interval α → Interval α}
    (h₁ : IsContractor S₁ C₁) (h₂ : IsContractor S₂ C₂) :
    IsContractor (S₁ ∪ S₂) (fun B ↦ C₁ B ⊔ C₂ B) := by
  refine ⟨fun B ↦ sup_le (h₁.le B) (h₂.le B), fun B x hx ↦ ?_⟩
  rcases hx.2 with hx₁ | hx₂
  · exact Interval.coe_subset_coe.2 le_sup_left (h₁.mem_of_mem hx.1 hx₁)
  · exact Interval.coe_subset_coe.2 le_sup_right (h₂.mem_of_mem hx.1 hx₂)

/-- Pointwise interval join `B ↦ C₁ B ⊔ C₂ B` preserves contractors for a common target set `S`. -/
theorem IsContractor.sup {S : Set α} {C₁ C₂ : Interval α → Interval α}
    (h₁ : IsContractor S C₁) (h₂ : IsContractor S C₂) :
    IsContractor S (fun B ↦ C₁ B ⊔ C₂ B) := by simpa only [union_self] using h₁.union h₂
end Lattice

end ContractorAlgebra

/-! ### Optimization-Based Bound Tightening (OBBT) contractor -/

section OBBT

variable {ι : Type*}

private lemma obbt_bddBelow {s : NonemptyInterval (ι → ℝ)} {T : Set (ι → ℝ)}
    (hsub : T ⊆ (s : Set (ι → ℝ))) (i : ι) : BddBelow ((fun z : ι → ℝ ↦ z i) '' T) :=
  ⟨s.fst i, by rintro _ ⟨z, hz, rfl⟩; exact (hsub hz).1 i⟩

private lemma obbt_bddAbove {s : NonemptyInterval (ι → ℝ)} {T : Set (ι → ℝ)}
    (hsub : T ⊆ (s : Set (ι → ℝ))) (i : ι) : BddAbove ((fun z : ι → ℝ ↦ z i) '' T) :=
  ⟨s.snd i, by rintro _ ⟨z, hz, rfl⟩; exact (hsub hz).2 i⟩

/-- Optimization-Based Bound Tightening (OBBT) coordinate contractor induced by a local relaxation
assignment `R : NonemptyInterval (ι → ℝ) → Set (ι → ℝ)`: on `⊥` returns `⊥`; on `some s`, if
`R s` is nonempty and `R s ⊆ (s : Set (ι → ℝ))`, tightens each coordinate `i` to
`[sInf ((fun z ↦ z i) '' R s), sSup ((fun z ↦ z i) '' R s)]`; else if `R s = ∅` returns `⊥`;
otherwise leaves `some s` unchanged. -/
noncomputable def obbtContractor (R : NonemptyInterval (ι → ℝ) → Set (ι → ℝ))
    (B : Interval (ι → ℝ)) : Interval (ι → ℝ) :=
  Interval.recBotCoe ⊥ (fun s ↦ by
    classical
    exact if h : (R s).Nonempty ∧ R s ⊆ (s : Set (ι → ℝ)) then
      Interval.coe ⟨⟨fun i ↦ sInf ((fun z : ι → ℝ ↦ z i) '' R s),
        fun i ↦ sSup ((fun z : ι → ℝ ↦ z i) '' R s)⟩, fun i ↦ by
          obtain ⟨z₀, hz₀⟩ := h.1
          have hbl : BddBelow ((fun z : ι → ℝ ↦ z i) '' R s) :=
            ⟨s.fst i, by rintro _ ⟨z, hz, rfl⟩; exact (h.2 hz).1 i⟩
          have hbu : BddAbove ((fun z : ι → ℝ ↦ z i) '' R s) :=
            ⟨s.snd i, by rintro _ ⟨z, hz, rfl⟩; exact (h.2 hz).2 i⟩
          exact (csInf_le hbl ⟨z₀, hz₀, rfl⟩).trans (le_csSup hbu ⟨z₀, hz₀, rfl⟩)⟩
    else if R s = ∅ then ⊥
    else Interval.coe s) B

private lemma recBotCoe_coe {α γ : Type*} [LE α] (b : γ) (f : NonemptyInterval α → γ)
    (s : NonemptyInterval α) : Interval.recBotCoe b f (s : Interval α) = f s := rfl

/-- Unfolded action of `obbtContractor` on a coerced nonempty box `s`. -/
theorem obbtContractor_def (R : NonemptyInterval (ι → ℝ) → Set (ι → ℝ))
    (s : NonemptyInterval (ι → ℝ)) [Decidable ((R s).Nonempty ∧ R s ⊆ (s : Set (ι → ℝ)))]
    [Decidable (R s = ∅)] :
    obbtContractor R s =
      if h : (R s).Nonempty ∧ R s ⊆ (s : Set (ι → ℝ)) then
        Interval.coe ⟨⟨fun i ↦ sInf ((fun z : ι → ℝ ↦ z i) '' R s),
          fun i ↦ sSup ((fun z : ι → ℝ ↦ z i) '' R s)⟩, fun i ↦ by
            obtain ⟨z₀, hz₀⟩ := h.1
            have hbl : BddBelow ((fun z : ι → ℝ ↦ z i) '' R s) :=
              ⟨s.fst i, by rintro _ ⟨z, hz, rfl⟩; exact (h.2 hz).1 i⟩
            have hbu : BddAbove ((fun z : ι → ℝ ↦ z i) '' R s) :=
              ⟨s.snd i, by rintro _ ⟨z, hz, rfl⟩; exact (h.2 hz).2 i⟩
            exact (csInf_le hbl ⟨z₀, hz₀, rfl⟩).trans (le_csSup hbu ⟨z₀, hz₀, rfl⟩)⟩
      else if R s = ∅ then ⊥
      else Interval.coe s := by rw [obbtContractor, recBotCoe_coe]; congr!

@[simp] theorem obbtContractor_bot (R : NonemptyInterval (ι → ℝ) → Set (ι → ℝ)) :
    obbtContractor R ⊥ = ⊥ := rfl

/-- When the local relaxation `R s` is empty, `obbtContractor` prunes `s` to `⊥`. -/
theorem obbtContractor_of_eq_empty {R : NonemptyInterval (ι → ℝ) → Set (ι → ℝ)}
    {s : NonemptyInterval (ι → ℝ)} (hemp : R s = ∅) : obbtContractor R s = ⊥ := by
  classical rw [obbtContractor_def]; split_ifs with h
  · exact absurd hemp h.1.ne_empty
  · rfl

/-- `obbtContractor R` is unconditionally contractive (`obbtContractor R B ≤ B`) for every `R`. -/
theorem obbtContractor_le (R : NonemptyInterval (ι → ℝ) → Set (ι → ℝ))
    (B : Interval (ι → ℝ)) : obbtContractor R B ≤ B := by
  cases B with
  | bot => exact bot_le
  | coe s =>
    classical rw [obbtContractor_def]; split_ifs with h
    · rw [Interval.coe_le_coe]
      refine ⟨fun i ↦ le_csInf (h.1.image _) ?_, fun i ↦ csSup_le (h.1.image _) ?_⟩ <;>
        · rintro _ ⟨z, hz, rfl⟩; first | exact (h.2 hz).1 i | exact (h.2 hz).2 i
    · exact bot_le
    · exact le_rfl

/-- Tightest-box universal property of `obbtContractor`: whenever `R s ⊆ (s : Set (ι → ℝ))`,
`obbtContractor R s ≤ B'` holds if and only if `R s ⊆ (B' : Set (ι → ℝ))`. -/
theorem obbtContractor_coe_le_iff {R : NonemptyInterval (ι → ℝ) → Set (ι → ℝ)}
    {s : NonemptyInterval (ι → ℝ)} {B' : Interval (ι → ℝ)} (hsub : R s ⊆ (s : Set (ι → ℝ))) :
    obbtContractor R s ≤ B' ↔ R s ⊆ (B' : Set (ι → ℝ)) := by
  rcases (R s).eq_empty_or_nonempty with hemp | hne
  · rw [obbtContractor_of_eq_empty hemp, hemp]; simp
  · classical
    have hcond : (R s).Nonempty ∧ R s ⊆ (s : Set (ι → ℝ)) := ⟨hne, hsub⟩
    rw [obbtContractor_def]; split_ifs
    cases B' with
    | bot =>
      exact iff_of_false (fun h ↦ Interval.coe_ne_bot _ (le_bot_iff.1 h))
        (fun h ↦ hne.ne_empty (subset_empty_iff.1 h))
    | coe _ =>
      rw [Interval.coe_le_coe]
      refine ⟨fun ⟨hl, hu⟩ z hz ↦ ⟨fun i ↦ (hl i).trans
          (csInf_le (obbt_bddBelow hsub i) ⟨z, hz, rfl⟩),
        fun i ↦ (le_csSup (obbt_bddAbove hsub i) ⟨z, hz, rfl⟩).trans (hu i)⟩, fun hRB ↦ ?_⟩
      refine ⟨fun i ↦ le_csInf (hne.image _) ?_, fun i ↦ csSup_le (hne.image _) ?_⟩ <;>
        · rintro _ ⟨z, hz, rfl⟩; first | exact (hRB hz).1 i | exact (hRB hz).2 i

/-- Whenever `R s` sandwiches `(s : Set (ι → ℝ)) ∩ S` inside `(s : Set (ι → ℝ))` on every nonempty
box `s`, `obbtContractor R` is a Chabert--Jaulin contractor for `S`. -/
theorem isContractor_obbtContractor {S : Set (ι → ℝ)}
    {R : NonemptyInterval (ι → ℝ) → Set (ι → ℝ)}
    (hR : ∀ s : NonemptyInterval (ι → ℝ),
      (s : Set (ι → ℝ)) ∩ S ⊆ R s ∧ R s ⊆ (s : Set (ι → ℝ))) :
    IsContractor S (obbtContractor R) := by
  refine ⟨obbtContractor_le R, fun B ↦ ?_⟩
  cases B with
  | bot => simp
  | coe s => exact (hR s).1.trans ((obbtContractor_coe_le_iff (hR s).2).1 le_rfl)

end OBBT

/-! ### Optimal finite-set box-hull contractor, imperative fold, and 3-case trichotomy -/

section FinsetHullContractor

variable {α : Type*} [Lattice α]

/-- Optimal finite-set box-hull contractor sending `B` to `Interval.boxHull (F.filter (· ∈ B))`. -/
noncomputable def finsetHullContractor (F : Finset α) (B : Interval α) : Interval α := by
  classical exact Interval.boxHull (F.filter (· ∈ B))

/-- Unfolded representation of `finsetHullContractor` for any `DecidablePred (· ∈ B)` instance. -/
theorem finsetHullContractor_def (F : Finset α) (B : Interval α) [DecidablePred (· ∈ B)] :
    finsetHullContractor F B = Interval.boxHull (F.filter (· ∈ B)) := by
  unfold finsetHullContractor; congr 1; exact Finset.filter_congr_decidable F (· ∈ B) _

@[simp] theorem finsetHullContractor_empty (B : Interval α) :
    finsetHullContractor (∅ : Finset α) B = ⊥ := by
  classical rw [finsetHullContractor_def, Finset.filter_empty, Interval.boxHull_empty]

@[simp] theorem finsetHullContractor_bot (F : Finset α) : finsetHullContractor F ⊥ = ⊥ := by
  classical
  have hemp : F.filter (· ∈ (⊥ : Interval α)) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun _ _ hx ↦ hx
  rw [finsetHullContractor_def, hemp, Interval.boxHull_empty]

/-- Completeness of `finsetHullContractor`: `(B : Set α) ∩ (F : Set α)` lies in
`finsetHullContractor F B`. -/
theorem coe_inter_subset_finsetHullContractor (F : Finset α) (B : Interval α) :
    (B : Set α) ∩ (F : Set α) ⊆ (finsetHullContractor F B : Set α) := by
  classical
  rw [finsetHullContractor_def]
  exact fun _ hx ↦ Interval.mem_boxHull_of_mem (Finset.mem_filter.2 ⟨hx.2, hx.1⟩)

/-- Contractiveness of `finsetHullContractor`: `finsetHullContractor F B ≤ B`. -/
theorem finsetHullContractor_le (F : Finset α) (B : Interval α) :
    finsetHullContractor F B ≤ B := by
  classical
  rw [finsetHullContractor_def, ← Interval.subset_coe_iff_boxHull_le]
  exact fun _ hx ↦ (Finset.mem_filter.1 hx).2

/-- `finsetHullContractor F` is a Chabert--Jaulin contractor for `(F : Set α)`. -/
theorem isContractor_finsetHullContractor (F : Finset α) :
    IsContractor (F : Set α) (finsetHullContractor F) :=
  ⟨finsetHullContractor_le F, coe_inter_subset_finsetHullContractor F⟩

/-- `finsetHullContractor F` is monotone in the input box `B`. -/
theorem finsetHullContractor_mono (F : Finset α) : Monotone (finsetHullContractor F) := by
  intro B₁ B₂ hB
  classical
  rw [finsetHullContractor_def, finsetHullContractor_def]
  exact Interval.boxHull_mono fun _ hx ↦ Finset.mem_filter.2
    ⟨(Finset.mem_filter.1 hx).1, Interval.coe_subset_coe.2 hB (Finset.mem_filter.1 hx).2⟩

@[simp] theorem finsetHullContractor_idem (F : Finset α) (B : Interval α) :
    finsetHullContractor F (finsetHullContractor F B) = finsetHullContractor F B := by
  classical
  have hfilt : F.filter (· ∈ finsetHullContractor F B) = F.filter (· ∈ B) := by
    ext x; simp only [Finset.mem_filter, and_congr_right_iff]; intro hxF
    exact ⟨fun hx ↦ Interval.coe_subset_coe.2 (finsetHullContractor_le F B) hx,
      fun hxB ↦ coe_inter_subset_finsetHullContractor F B ⟨hxB, hxF⟩⟩
  rw [finsetHullContractor_def F (finsetHullContractor F B), hfilt, ← finsetHullContractor_def]

/-- Universal optimality of `finsetHullContractor`: if `(B : Set α) ∩ (F : Set α) ⊆ (B' : Set α)`,
then `finsetHullContractor F B ≤ B'`. -/
theorem finsetHullContractor_le_of_inter_subset {F : Finset α} {B B' : Interval α}
    (h : (B : Set α) ∩ (F : Set α) ⊆ (B' : Set α)) : finsetHullContractor F B ≤ B' := by
  classical
  rw [finsetHullContractor_def, ← Interval.subset_coe_iff_boxHull_le]
  exact fun _ hx ↦ h ⟨(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hx).1⟩

/-- Pointwise optimality of `finsetHullContractor F` among all contractors for `(F : Set α)`. -/
theorem finsetHullContractor_le_of_isContractor {F : Finset α} {C : Interval α → Interval α}
    (hC : IsContractor (F : Set α) C) (B : Interval α) : finsetHullContractor F B ≤ C B :=
  finsetHullContractor_le_of_inter_subset (hC.inter_subset B)

/-- Single-step accumulator update for imperative enumeration of `finsetHullContractor`. -/
def finsetHullStep (B : Interval α) [DecidablePred (· ∈ B)] (acc : Interval α) (y : α) :
    Interval α := if y ∈ B then acc ⊔ Interval.pure y else acc

/-- Unfolded conditional definition of `Optimization.finsetHullStep`. -/
theorem finsetHullStep_def (B : Interval α) [DecidablePred (· ∈ B)] (acc : Interval α) (y : α) :
    finsetHullStep B acc y = if y ∈ B then acc ⊔ Interval.pure y else acc := rfl

/-- `finsetHullStep` joins `Interval.pure y` when `y ∈ B`. -/
theorem finsetHullStep_of_mem (B : Interval α) [DecidablePred (· ∈ B)] (acc : Interval α)
    {y : α} (hy : y ∈ B) : finsetHullStep B acc y = acc ⊔ Interval.pure y := by
  unfold finsetHullStep; split_ifs; rfl

/-- `finsetHullStep` preserves `acc` when `y ∉ B`. -/
theorem finsetHullStep_of_notMem (B : Interval α) [DecidablePred (· ∈ B)] (acc : Interval α)
    {y : α} (hy : y ∉ B) : finsetHullStep B acc y = acc := by
  unfold finsetHullStep; split_ifs; rfl

/-- General-accumulator invariant for `List.foldl (finsetHullStep B)`. -/
theorem foldl_finsetHullStep [DecidableEq α] (B : Interval α) [DecidablePred (· ∈ B)]
    (L : List α) (acc : Interval α) :
    L.foldl (finsetHullStep B) acc = acc ⊔ finsetHullContractor L.toFinset B := by
  induction L generalizing acc with
  | nil => simp [finsetHullContractor_empty]
  | cons y tl ih =>
    rw [List.foldl_cons, ih, List.toFinset_cons, finsetHullContractor_def,
      finsetHullContractor_def, Finset.filter_insert]
    split_ifs with hy
    · rw [finsetHullStep_of_mem B acc hy, Interval.boxHull_insert, sup_assoc]
    · rw [finsetHullStep_of_notMem B acc hy]

/-- Imperative fold characterization: folding `finsetHullStep B` over `L` from `⊥` computes
`finsetHullContractor L.toFinset B`. -/
theorem foldl_finsetHullStep_eq_finsetHullContractor [DecidableEq α] (B : Interval α)
    [DecidablePred (· ∈ B)] (L : List α) :
    L.foldl (finsetHullStep B) ⊥ = finsetHullContractor L.toFinset B := by
  rw [foldl_finsetHullStep, bot_sup_eq]

@[simp] theorem finsetHullContractor_eq_bot_iff {F : Finset α} {B : Interval α} :
    finsetHullContractor F B = ⊥ ↔ (B : Set α) ∩ (F : Set α) = ∅ := by
  classical
  rw [finsetHullContractor_def, Interval.boxHull_eq_bot_iff, Finset.filter_eq_empty_iff,
    eq_empty_iff_forall_notMem]
  exact ⟨fun h x ⟨hxB, hxF⟩ ↦ h hxF hxB, fun h x hxF hxB ↦ h x ⟨hxB, hxF⟩⟩

/-- Singleton-identification case of the finite-set contractor trichotomy:
`finsetHullContractor F B = Interval.pure y₀` if and only if `(B : Set α) ∩ (F : Set α) = {y₀}`. -/
theorem finsetHullContractor_eq_pure_iff {F : Finset α} {B : Interval α} {y₀ : α} :
    finsetHullContractor F B = Interval.pure y₀ ↔ (B : Set α) ∩ (F : Set α) = {y₀} := by
  classical
  rw [finsetHullContractor_def, Interval.boxHull_eq_pure_iff, ← Finset.coe_inj]
  have hcoe : ((F.filter (· ∈ B) : Finset α) : Set α) = (B : Set α) ∩ (F : Set α) := by
    ext x; simp [and_comm]
  rw [hcoe, Finset.coe_singleton]

end FinsetHullContractor

section FinsetHullReal

variable {ι : Type*}

/-- Whenever `2 ≤ (F.filter (· ∈ B)).card`, `(finsetHullContractor F B : Set (ι → ℝ))` is
infinite. -/
theorem infinite_coe_finsetHullContractor_of_two_le_card (F : Finset (ι → ℝ))
    (B : Interval (ι → ℝ)) [DecidablePred (· ∈ B)] (hcard : 2 ≤ (F.filter (· ∈ B)).card) :
    (finsetHullContractor F B : Set (ι → ℝ)).Infinite := by
  rw [finsetHullContractor_def]; exact Interval.infinite_coe_boxHull_of_one_lt_card hcard

/-- Strict-relaxation case of the finite-set contractor trichotomy over `ι → ℝ`:
`((B : Set (ι → ℝ)) ∩ (F : Set (ι → ℝ))) ⊂ (finsetHullContractor F B : Set (ι → ℝ))` holds if and
only if `2 ≤ (F.filter (· ∈ B)).card`. -/
theorem ssubset_coe_finsetHullContractor_iff (F : Finset (ι → ℝ)) (B : Interval (ι → ℝ))
    [DecidablePred (· ∈ B)] :
    ((B : Set (ι → ℝ)) ∩ (F : Set (ι → ℝ))) ⊂ (finsetHullContractor F B : Set (ι → ℝ)) ↔
      2 ≤ (F.filter (· ∈ B)).card := by
  have hcoe : ((F.filter (· ∈ B) : Finset (ι → ℝ)) : Set (ι → ℝ)) =
      (B : Set (ι → ℝ)) ∩ (F : Set (ι → ℝ)) := by ext x; simp [and_comm]
  rw [finsetHullContractor_def, ← hcoe, Interval.ssubset_coe_boxHull_iff]; omega

/-- Exact-recovery characterization over `ι → ℝ`: `(finsetHullContractor F B : Set (ι → ℝ))`
equals `(B : Set (ι → ℝ)) ∩ (F : Set (ι → ℝ))` if and only if `(F.filter (· ∈ B)).card ≤ 1`. -/
theorem coe_finsetHullContractor_eq_inter_iff (F : Finset (ι → ℝ)) (B : Interval (ι → ℝ))
    [DecidablePred (· ∈ B)] :
    (finsetHullContractor F B : Set (ι → ℝ)) = (B : Set (ι → ℝ)) ∩ (F : Set (ι → ℝ)) ↔
      (F.filter (· ∈ B)).card ≤ 1 := by
  refine ⟨fun heq ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hgt
    exact ((ssubset_coe_finsetHullContractor_iff F B).2 (by omega)).ne heq.symm
  · by_contra hne
    have hge := (ssubset_coe_finsetHullContractor_iff F B).1
      (ssubset_iff_subset_ne.2 ⟨coe_inter_subset_finsetHullContractor F B, Ne.symm hne⟩)
    omega

/-! ### Concrete `Fin 2 → ℝ` non-vacuity benchmarks -/

private def benchPt₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2

private def benchPt₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 0

private def benchPt₂ : Fin 2 → ℝ := fun _ ↦ 10

private def benchMid : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1

private noncomputable def benchFinset : Finset (Fin 2 → ℝ) := by
  classical exact {benchPt₀, benchPt₁, benchPt₂}

private def benchBoxDisjoint : NonemptyInterval (Fin 2 → ℝ) :=
  ⟨⟨fun _ ↦ -2, fun _ ↦ -1⟩, fun _ ↦ by norm_num⟩

private def benchBoxSingle : NonemptyInterval (Fin 2 → ℝ) :=
  ⟨⟨fun _ ↦ 0, fun i ↦ if i = 0 then 2 else 4⟩, fun i ↦ by fin_cases i <;> norm_num⟩

private def benchBoxTwo : NonemptyInterval (Fin 2 → ℝ) :=
  ⟨⟨fun _ ↦ 0, fun _ ↦ 4⟩, fun _ ↦ by norm_num⟩

private lemma benchPt₀_mem_two : benchPt₀ ∈ benchBoxTwo :=
  ⟨fun i ↦ by fin_cases i <;> norm_num [benchBoxTwo, benchPt₀],
   fun i ↦ by fin_cases i <;> norm_num [benchBoxTwo, benchPt₀]⟩

private lemma benchPt₁_mem_two : benchPt₁ ∈ benchBoxTwo :=
  ⟨fun i ↦ by fin_cases i <;> norm_num [benchBoxTwo, benchPt₁],
   fun i ↦ by fin_cases i <;> norm_num [benchBoxTwo, benchPt₁]⟩

private lemma benchPt₀_ne_benchPt₁ : benchPt₀ ≠ benchPt₁ := fun h ↦ by
  have h0 := congr_fun h 0; norm_num [benchPt₀, benchPt₁] at h0

private lemma benchFinset_eq_pure_of_mem {B : NonemptyInterval (Fin 2 → ℝ)} {y : Fin 2 → ℝ}
    (hyF : y ∈ (benchFinset : Set (Fin 2 → ℝ))) (hyB : y ∈ B)
    (h₀ : benchPt₀ ∈ B → benchPt₀ = y) (h₁ : benchPt₁ ∈ B → benchPt₁ = y)
    (h₂ : benchPt₂ ∈ B → benchPt₂ = y) :
    finsetHullContractor benchFinset B = Interval.pure y := by
  rw [finsetHullContractor_eq_pure_iff]; ext x
  simp only [benchFinset, Finset.coe_insert, Finset.coe_singleton, mem_inter_iff,
    mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, fun hx ↦ hx ▸ ⟨hyB, by simpa [benchFinset] using hyF⟩⟩
  rintro ⟨hxB, rfl | rfl | rfl⟩
  · exact h₀ hxB
  · exact h₁ hxB
  · exact h₂ hxB

/-- Concrete `Fin 2 → ℝ` witness exercising all three regimes of `finsetHullContractor` on
`F = {(1, 2), (3, 0), (10, 10)}`: pruning `[-2, -1]²` to `⊥`, contracting `[0, 2] × [0, 4]` to
`Interval.pure (1, 2)`, and strictly contracting `[0, 4]²` with gap witness `(2, 1) ∉ F`. -/
theorem fin2_finsetHullContractor_trichotomy_witness :
    ∃ (F : Finset (Fin 2 → ℝ)) (B₀ B₁ B₂ : NonemptyInterval (Fin 2 → ℝ)) (p₀ q : Fin 2 → ℝ),
      finsetHullContractor F B₀ = ⊥ ∧
      finsetHullContractor F B₁ = Interval.pure p₀ ∧
      finsetHullContractor F B₂ < (B₂ : Interval (Fin 2 → ℝ)) ∧
      q ∈ finsetHullContractor F B₂ ∧ q ∉ F ∧
      (((B₂ : Interval (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) ∩ (F : Set (Fin 2 → ℝ))) ⊂
        (finsetHullContractor F B₂ : Set (Fin 2 → ℝ)) := by
  classical
  refine ⟨benchFinset, benchBoxDisjoint, benchBoxSingle, benchBoxTwo, benchPt₀, benchMid,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [finsetHullContractor_eq_bot_iff, eq_empty_iff_forall_notMem]
    rintro x ⟨hxB, hxF⟩; have hx0 := hxB.2 0
    simp only [benchFinset, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hxF
    rcases hxF with rfl | rfl | rfl <;>
      norm_num [benchBoxDisjoint, benchPt₀, benchPt₁, benchPt₂] at hx0
  · refine benchFinset_eq_pure_of_mem (by simp [benchFinset])
      ⟨fun i ↦ by fin_cases i <;> norm_num [benchBoxSingle, benchPt₀],
       fun i ↦ by fin_cases i <;> norm_num [benchBoxSingle, benchPt₀]⟩
      (fun _ ↦ rfl) (fun h ↦ by have h0 := h.2 0; norm_num [benchBoxSingle, benchPt₁] at h0)
      (fun h ↦ by have h0 := h.2 0; norm_num [benchBoxSingle, benchPt₂] at h0)
  · rw [← Interval.coe_sSubset_coe, ssubset_iff_subset_ne]
    refine ⟨Interval.coe_subset_coe.2 (finsetHullContractor_le benchFinset benchBoxTwo),
      fun heq ↦ ?_⟩
    have hzero_hull : (0 : Fin 2 → ℝ) ∈ finsetHullContractor benchFinset benchBoxTwo := by
      change (0 : Fin 2 → ℝ) ∈ (finsetHullContractor benchFinset benchBoxTwo : Set (Fin 2 → ℝ))
      rw [heq]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num [benchBoxTwo]⟩
    have hle : finsetHullContractor benchFinset benchBoxTwo ≤
        ((⟨⟨fun i ↦ if i = 0 then 1 else 0, fun _ ↦ 4⟩,
          fun i ↦ by fin_cases i <;> norm_num⟩ : NonemptyInterval (Fin 2 → ℝ)) :
          Interval (Fin 2 → ℝ)) := by
      refine finsetHullContractor_le_of_inter_subset fun x ⟨hxB, hxF⟩ ↦ ?_
      simp only [benchFinset, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hxF
      rcases hxF with rfl | rfl | rfl
      · exact ⟨fun i ↦ by fin_cases i <;> norm_num [benchPt₀], hxB.2⟩
      · exact ⟨fun i ↦ by fin_cases i <;> norm_num [benchPt₁], hxB.2⟩
      · have hx0 := hxB.2 0; norm_num [benchBoxTwo, benchPt₂] at hx0
    have h01 := (Interval.coe_subset_coe.2 hle hzero_hull).1 0; norm_num at h01
  · have hp₀ : benchPt₀ ∈ finsetHullContractor benchFinset benchBoxTwo :=
      coe_inter_subset_finsetHullContractor _ _ ⟨benchPt₀_mem_two, by simp [benchFinset]⟩
    have hp₁ : benchPt₁ ∈ finsetHullContractor benchFinset benchBoxTwo :=
      coe_inter_subset_finsetHullContractor _ _ ⟨benchPt₁_mem_two, by simp [benchFinset]⟩
    have hconv : ((1 / 2 : ℝ) • benchPt₀ + (1 / 2 : ℝ) • benchPt₁) ∈
        (finsetHullContractor benchFinset benchBoxTwo : Set (Fin 2 → ℝ)) :=
      (Interval.convex_coe _) hp₀ hp₁ (by norm_num) (by norm_num) (by norm_num)
    have hmid_eq : (1 / 2 : ℝ) • benchPt₀ + (1 / 2 : ℝ) • benchPt₁ = benchMid := by
      ext i; fin_cases i <;> norm_num [benchPt₀, benchPt₁, benchMid]
    rwa [hmid_eq] at hconv
  · simp only [benchFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      · have h0 := congr_fun h 0; norm_num [benchMid, benchPt₀, benchPt₁, benchPt₂] at h0
  · rw [ssubset_coe_finsetHullContractor_iff benchFinset benchBoxTwo]
    exact Finset.one_lt_card.2 ⟨benchPt₀,
      Finset.mem_filter.2 ⟨by simp [benchFinset], benchPt₀_mem_two⟩, benchPt₁,
      Finset.mem_filter.2 ⟨by simp [benchFinset], benchPt₁_mem_two⟩, benchPt₀_ne_benchPt₁⟩

/-- Concrete `Fin 2 → ℝ` branch-and-contract and OBBT witness: bisecting `[0, 4]²` along
coordinate `0` halves its width from `4` to `2` and resolves the two-point relaxation gap of
`F = {(1, 2), (3, 0), (10, 10)}` into `Interval.pure (1, 2)` and `Interval.pure (3, 0)`, while the
convex-hull outer relaxation yields a genuine OBBT contractor for `(F : Set (Fin 2 → ℝ))`. -/
theorem fin2_bisect_and_obbt_witness :
    ∃ (F : Finset (Fin 2 → ℝ)) (B : NonemptyInterval (Fin 2 → ℝ)) (p₀ p₁ : Fin 2 → ℝ),
      p₀ ≠ p₁ ∧ (B.bisectCoord 0).1.coordWidth 0 = 2 ∧ (B.bisectCoord 0).2.coordWidth 0 = 2 ∧
      finsetHullContractor F (B.bisectCoord 0).1 = Interval.pure p₀ ∧
      finsetHullContractor F (B.bisectCoord 0).2 = Interval.pure p₁ ∧
      IsContractor (F : Set (Fin 2 → ℝ))
        (obbtContractor fun s ↦ (s : Set (Fin 2 → ℝ)) ∩ convexHull ℝ (F : Set (Fin 2 → ℝ))) := by
  classical
  refine ⟨benchFinset, benchBoxTwo, benchPt₀, benchPt₁, benchPt₀_ne_benchPt₁, ?_, ?_, ?_, ?_, ?_⟩
  · rw [NonemptyInterval.coordWidth_bisectCoord_fst_self, NonemptyInterval.coordWidth_apply]
    norm_num [benchBoxTwo]
  · rw [NonemptyInterval.coordWidth_bisectCoord_snd_self, NonemptyInterval.coordWidth_apply]
    norm_num [benchBoxTwo]
  · refine benchFinset_eq_pure_of_mem (by simp [benchFinset])
      ⟨benchPt₀_mem_two.1,
       fun i ↦ by fin_cases i <;>
         norm_num [NonemptyInterval.bisectCoord, NonemptyInterval.boxMidpoint_apply,
           benchBoxTwo, benchPt₀]⟩
      (fun _ ↦ rfl)
      (fun h ↦ by
        have h0 := h.2 0
        norm_num [NonemptyInterval.bisectCoord, NonemptyInterval.boxMidpoint_apply,
          benchBoxTwo, benchPt₁] at h0)
      (fun h ↦ by
        have h0 := h.2 0
        norm_num [NonemptyInterval.bisectCoord, NonemptyInterval.boxMidpoint_apply,
          benchBoxTwo, benchPt₂] at h0)
  · refine benchFinset_eq_pure_of_mem (by simp [benchFinset])
      ⟨fun i ↦ by fin_cases i <;>
         norm_num [NonemptyInterval.bisectCoord, NonemptyInterval.boxMidpoint_apply,
           benchBoxTwo, benchPt₁],
       benchPt₁_mem_two.2⟩
      (fun h ↦ by
        have h0 := h.1 0
        norm_num [NonemptyInterval.bisectCoord, NonemptyInterval.boxMidpoint_apply,
          benchBoxTwo, benchPt₀] at h0)
      (fun _ ↦ rfl)
      (fun h ↦ by have h0 := h.2 0; norm_num [benchBoxTwo, benchPt₂] at h0)
  · exact isContractor_obbtContractor fun s ↦
      ⟨inter_subset_inter_right (s : Set (Fin 2 → ℝ)) (subset_convexHull ℝ _), inter_subset_left⟩

end FinsetHullReal
end Optimization
