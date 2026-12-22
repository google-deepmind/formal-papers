module

public import PaperLib.Order.Lattice.PrimeCongruence
public import PaperLib.Order.Semilattice.Subfit
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Order.Category.Semilat

/-!
# Admissible Subsets, Distributive Filters, and the Bruns--Lakser Injective Hull

This module develops MacNeille's admissible subsets, weakly distributive join-semilattices, the
frame `Order.DFilter A` of distributive filters, and the Bruns--Lakser coframe
`Order.SupInjectiveHull A = (Order.DFilter A)ᵒᵈ` of a join-semilattice `A`. We establish the
categorical characterization of monomorphisms, injectivity of coframes, essentiality of the
principal embedding `Order.SupInjectiveHull.eta`, and uniqueness of injective hulls in
`SemilatSupCat`, followed by bounded sublattice closures, subfitness invariance along extensions
preserving finite admissible infima, and the join-subfitness equivalence between a bounded
join-semilattice `A` and its distributive lattice envelope `Order.DistribEnvelope A`.

## Main declarations

- `Order.IsAdmissibleInf`, `Order.IsAdmissibleSubset`, `Order.IsWeaklyDistribSup`: admissible
  subsets with distributive infima, translation invariance along `(· ⊔ y)`, and weakly distributive
  join-semilattices (`Order.instIsWeaklyDistribSupOfDistribLattice`,
  `Order.isWeaklyDistribSup_iff_sup_inf_right`, `Order.not_isWeaklyDistribSup_setoid_fin_three`).
- `Order.DFilter`, `Order.DFilter.principal`, `Order.SupInjectiveHull`,
  `Order.SupInjectiveHull.eta`: the complete Heyting frame of distributive filters, its dual
  Bruns--Lakser coframe, admissible-infimum preservation
  `Order.SupInjectiveHull.isGLB_image_eta_of_isAdmissibleInf`, meet-density
  `Order.SupInjectiveHull.eq_sInf_eta_ge`, and order-theoretic essentiality
  `Order.SupInjectiveHull.injective_of_comp_etaSupHom_injective`.
- `SupHom.map_le_map_iff_of_injective`, `SupBotHom.map_le_map_iff_of_injective`,
  `Order.Coframe.extendSupBotHom`, `Order.Coframe.exists_supBotHom_comp_eq`,
  `CategoryTheory.IsEssentialMono`, `SemilatSupCat.mono_iff_injective`,
  `SemilatSupCat.instInjectiveOfCoframe`, `SemilatSupCat.isEssentialMono_eta`,
  `SemilatSupCat.exists_orderIso_of_isEssentialMono`: order-reflection of injective join
  homomorphisms, categorical injectivity of coframes, essentiality of the Bruns--Lakser hull
  embedding, and uniqueness of injective hulls in `SemilatSupCat`.
- `BoundedSublattice.closure`, `BoundedSublattice.exists_finset_subset_inf_eq_of_mem_closure`,
  `Order.isJoinSubfit_iff_of_orderEmbedding`, `Order.distribEnvelopeSublattice`,
  `Order.DistribEnvelope`, `Order.isJoinSubfit_distribEnvelope_iff`: bounded sublattice generation
  by finite meets in bounded distributive lattices, subfitness invariance along extensions, and
  equivalence of `PaperLib.Order.IsJoinSubfit` between `A` and `Order.DistribEnvelope A`.

## References

* Guram Bezhanishvili, James Madden, M. Andrew Moshier, Marcus Tressl, Joanne Walters-Wayland,
  *Subfitness in distributive (semi)lattices*, arXiv:2404.06071 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

universe u v

/-! ### Admissible subsets and weakly distributive join-semilattices -/

namespace Order

section AdmissibleSubsets
variable {A : Type*} [SemilatticeSup A]

/-- A subset `S : Set A` of a join-semilattice `A` has *admissible (distributive) infimum* `a : A`
if `a` is the greatest lower bound of `S` in `A` and `a ⊔ b` is the greatest lower bound of
`(· ⊔ b) '' S` in `A` for every `b : A`. -/
def IsAdmissibleInf (S : Set A) (a : A) : Prop :=
  IsGLB S a ∧ ∀ b : A, IsGLB ((· ⊔ b) '' S) (a ⊔ b)

/-- Unfolding equation for `Order.IsAdmissibleInf`. -/
theorem isAdmissibleInf_def (S : Set A) (a : A) :
    IsAdmissibleInf S a = (IsGLB S a ∧ ∀ b : A, IsGLB ((· ⊔ b) '' S) (a ⊔ b)) := rfl

@[grind =] theorem isAdmissibleInf_iff {S : Set A} {a : A} :
    IsAdmissibleInf S a ↔ IsGLB S a ∧ ∀ b : A, IsGLB ((· ⊔ b) '' S) (a ⊔ b) := Iff.rfl

/-- An admissible infimum of `S` is in particular a greatest lower bound of `S`. -/
theorem IsAdmissibleInf.isGLB {S : Set A} {a : A} (h : IsAdmissibleInf S a) : IsGLB S a := h.1

/-- Joining an admissible infimum of `S` with `b` yields the greatest lower bound of
`(· ⊔ b) '' S`. -/
theorem IsAdmissibleInf.isGLB_sup {S : Set A} {a : A} (h : IsAdmissibleInf S a) (b : A) :
    IsGLB ((· ⊔ b) '' S) (a ⊔ b) := h.2 b

/-- Admissible infima in a join-semilattice are unique. -/
theorem IsAdmissibleInf.unique {S : Set A} {a₁ a₂ : A}
    (h₁ : IsAdmissibleInf S a₁) (h₂ : IsAdmissibleInf S a₂) : a₁ = a₂ :=
  h₁.isGLB.unique h₂.isGLB

/-- Every singleton `{a}` has admissible infimum `a`. -/
theorem isAdmissibleInf_singleton (a : A) : IsAdmissibleInf ({a} : Set A) a :=
  ⟨isGLB_singleton, fun b ↦ by simpa only [Set.image_singleton] using isGLB_singleton (a := a ⊔ b)⟩

/-- Translating an admissible subset `S` by `(· ⊔ y)` preserves admissibility with infimum
`a ⊔ y`. -/
theorem IsAdmissibleInf.image_sup {S : Set A} {a : A} (h : IsAdmissibleInf S a) (y : A) :
    IsAdmissibleInf ((· ⊔ y) '' S) (a ⊔ y) := by
  refine ⟨h.isGLB_sup y, fun c ↦ ?_⟩
  have himg : (· ⊔ c) '' ((· ⊔ y) '' S) = (· ⊔ (y ⊔ c)) '' S := by
    rw [Set.image_image]; simp_rw [sup_assoc]
  rw [himg, sup_assoc]
  exact h.isGLB_sup (y ⊔ c)

/-- The empty subset of `A` has admissible infimum `a` if and only if `a` is a top element. -/
theorem isAdmissibleInf_empty_iff {a : A} : IsAdmissibleInf (∅ : Set A) a ↔ IsTop a := by
  refine ⟨fun h x ↦ h.isGLB.2 (by simp), fun ha ↦ ⟨⟨by simp, fun x _ ↦ ha x⟩, fun b ↦ ?_⟩⟩
  rw [Set.image_empty, sup_eq_left.mpr (ha b)]
  exact ⟨by simp, fun x _ ↦ ha x⟩

/-- A subset `S : Set A` of a join-semilattice `A` is *admissible* if it admits an admissible
infimum in `A`. -/
def IsAdmissibleSubset (S : Set A) : Prop := ∃ a : A, IsAdmissibleInf S a

/-- Unfolding equation for `Order.IsAdmissibleSubset`. -/
theorem isAdmissibleSubset_def (S : Set A) :
    IsAdmissibleSubset S = ∃ a : A, IsAdmissibleInf S a := rfl

@[grind =] theorem isAdmissibleSubset_iff {S : Set A} :
    IsAdmissibleSubset S ↔ ∃ a : A, IsAdmissibleInf S a := Iff.rfl

/-- Introduction rule for `Order.IsAdmissibleSubset` from `Order.IsAdmissibleInf`. -/
theorem IsAdmissibleInf.isAdmissibleSubset {S : Set A} {a : A} (h : IsAdmissibleInf S a) :
    IsAdmissibleSubset S := ⟨a, h⟩

/-- Every singleton subset `{a}` is admissible. -/
theorem isAdmissibleSubset_singleton (a : A) : IsAdmissibleSubset ({a} : Set A) :=
  ⟨a, isAdmissibleInf_singleton a⟩

/-- Translating an admissible subset by `(· ⊔ y)` yields an admissible subset. -/
theorem IsAdmissibleSubset.image_sup {S : Set A} (h : IsAdmissibleSubset S) (y : A) :
    IsAdmissibleSubset ((· ⊔ y) '' S) :=
  let ⟨a, ha⟩ := h; ⟨a ⊔ y, ha.image_sup y⟩
end AdmissibleSubsets

section AdmissibleBotTop
/-- In a join-semilattice with bottom, `IsAdmissibleInf S a` follows solely from the family of
shifted greatest-lower-bound conditions `∀ b, IsGLB ((· ⊔ b) '' S) (a ⊔ b)`. -/
theorem isAdmissibleInf_of_forall_isGLB_sup {A : Type*} [SemilatticeSup A] [OrderBot A]
    {S : Set A} {a : A} (h : ∀ b : A, IsGLB ((· ⊔ b) '' S) (a ⊔ b)) : IsAdmissibleInf S a :=
  ⟨by simpa only [sup_bot_eq, Set.image_id'] using h ⊥, h⟩

/-- In a join-semilattice with top, the empty subset `∅` has admissible infimum `⊤`. -/
theorem isAdmissibleInf_empty_top {A : Type*} [SemilatticeSup A] [OrderTop A] :
    IsAdmissibleInf (∅ : Set A) (⊤ : A) := isAdmissibleInf_empty_iff.mpr isTop_top

/-- In a join-semilattice with top, the empty subset `∅` is admissible. -/
theorem isAdmissibleSubset_empty {A : Type*} [SemilatticeSup A] [OrderTop A] :
    IsAdmissibleSubset (∅ : Set A) := ⟨⊤, isAdmissibleInf_empty_top⟩

private lemma orderIso_isGLB_image_iff {A B : Type*} [Preorder A] [Preorder B]
    (e : A ≃o B) {S : Set A} {a : A} : IsGLB (e '' S) (e a) ↔ IsGLB S a := by
  refine ⟨fun ⟨hlb, hglb⟩ ↦ ⟨fun s hs ↦ e.le_iff_le.mp (hlb ⟨s, hs, rfl⟩), fun b hb ↦ ?_⟩,
    fun ⟨hlb, hglb⟩ ↦ ⟨?_, fun d hd ↦ ?_⟩⟩
  · exact e.le_iff_le.mp (hglb (by rintro _ ⟨s, hs, rfl⟩; exact e.le_iff_le.mpr (hb hs)))
  · rintro _ ⟨s, hs, rfl⟩; exact e.le_iff_le.mpr (hlb hs)
  · exact e.symm_apply_le.mp (hglb fun s hs ↦ e.symm_apply_le.mpr (hd ⟨s, hs, rfl⟩))

/-- Order isomorphisms preserve `Order.IsAdmissibleInf`. -/
@[grind =] theorem _root_.OrderIso.isAdmissibleInf_iff {A B : Type*}
    [SemilatticeSup A] [SemilatticeSup B] (e : A ≃o B) {S : Set A} {a : A} :
    IsAdmissibleInf (e '' S) (e a) ↔ IsAdmissibleInf S a := by
  rw [Order.isAdmissibleInf_iff, Order.isAdmissibleInf_iff]
  refine ⟨fun ⟨hglb, hsup⟩ ↦ ⟨(orderIso_isGLB_image_iff e).mp hglb, fun b ↦ ?_⟩,
    fun ⟨hglb, hsup⟩ ↦ ⟨(orderIso_isGLB_image_iff e).mpr hglb, fun d ↦ ?_⟩⟩
  · refine (orderIso_isGLB_image_iff e).mp ?_
    have himg : e '' ((· ⊔ b) '' S) = (· ⊔ e b) '' (e '' S) := by
      ext y; simp only [Set.mem_image, exists_exists_and_eq_and, map_sup]
    rw [himg, map_sup]; exact hsup (e b)
  · obtain ⟨b, rfl⟩ := e.surjective d
    have himg : (· ⊔ e b) '' (e '' S) = e '' ((· ⊔ b) '' S) := by
      ext y; simp only [Set.mem_image, exists_exists_and_eq_and, map_sup]
    rw [himg, ← map_sup]; exact (orderIso_isGLB_image_iff e).mpr (hsup b)
end AdmissibleBotTop

section WeaklyDistribSup
/-- A join-semilattice `A` is *weakly distributive* if every finite subset of `A` admitting a
greatest lower bound in `A` is admissible. -/
class IsWeaklyDistribSup (A : Type*) [SemilatticeSup A] : Prop where
  /-- Every finite subset with a greatest lower bound has an admissible infimum. -/
  isAdmissibleInf_of_finite_isGLB :
    ∀ ⦃S : Set A⦄ ⦃a : A⦄, S.Finite → IsGLB S a → IsAdmissibleInf S a

@[grind =] theorem isWeaklyDistribSup_iff {A : Type*} [SemilatticeSup A] :
    IsWeaklyDistribSup A ↔ ∀ ⦃S : Set A⦄ ⦃a : A⦄, S.Finite → IsGLB S a → IsAdmissibleInf S a :=
  ⟨fun h ↦ h.isAdmissibleInf_of_finite_isGLB, fun h ↦ ⟨h⟩⟩

private lemma exists_mem_lowerBounds_le_sup_of_finite {L : Type*} [DistribLattice L]
    {S : Set L} (hS : S.Finite) {b c : L} :
    (∀ s ∈ S, c ≤ s ⊔ b) → ∃ d ∈ lowerBounds S, c ≤ d ⊔ b := by
  refine Set.Finite.induction_on S hS (fun _ ↦ ⟨c, by simp, le_sup_left⟩)
    fun {s} {T} _ _ ih hc ↦ ?_
  obtain ⟨d₀, hd₀, hcd₀⟩ := ih fun t ht ↦ hc t (Set.mem_insert_of_mem s ht)
  refine ⟨s ⊓ d₀, fun x hx ↦ ?_, sup_inf_right s d₀ b ▸ le_inf (hc s (Set.mem_insert s T)) hcd₀⟩
  rcases Set.mem_insert_iff.mp hx with rfl | hxT
  exacts [inf_le_left, inf_le_right.trans (hd₀ hxT)]

/-- Every distributive lattice is a weakly distributive join-semilattice. -/
instance instIsWeaklyDistribSupOfDistribLattice {L : Type*} [DistribLattice L] :
    IsWeaklyDistribSup L where
  isAdmissibleInf_of_finite_isGLB _ _ hS ha :=
    ⟨ha, fun b ↦ ⟨by rintro _ ⟨s, hs, rfl⟩; exact sup_le_sup_right (ha.1 hs) b, fun _ hc ↦ by
      obtain ⟨d, hd, hcd⟩ :=
        exists_mem_lowerBounds_le_sup_of_finite hS fun s hs ↦ hc ⟨s, hs, rfl⟩
      exact hcd.trans (sup_le_sup_right (ha.2 hd) b)⟩⟩

/-- On a lattice `L`, weak join-distributivity is equivalent to lattice distributivity
`(x ⊓ y) ⊔ z = (x ⊔ z) ⊓ (y ⊔ z)`. -/
theorem isWeaklyDistribSup_iff_sup_inf_right {L : Type*} [Lattice L] :
    IsWeaklyDistribSup L ↔ ∀ x y z : L, (x ⊓ y) ⊔ z = (x ⊔ z) ⊓ (y ⊔ z) := by
  refine ⟨fun _ x y z ↦ ?_, fun h ↦ ?_⟩
  · have hadm : IsAdmissibleInf ({x, y} : Set L) (x ⊓ y) :=
      IsWeaklyDistribSup.isAdmissibleInf_of_finite_isGLB (by simp) isGLB_pair
    have hpair : (· ⊔ z) '' ({x, y} : Set L) = {x ⊔ z, y ⊔ z} := by simp
    exact (hpair ▸ hadm.isGLB_sup z).unique isGLB_pair
  · let _ : DistribLattice L :=
      DistribLattice.ofInfSupLe fun x y z ↦
        le_of_eq <| calc
          x ⊓ (y ⊔ z) = (x ⊓ (x ⊔ y)) ⊓ (z ⊔ y) := by rw [inf_sup_self, sup_comm z y]
          _ = x ⊓ ((x ⊔ y) ⊓ (z ⊔ y)) := inf_assoc x (x ⊔ y) (z ⊔ y)
          _ = x ⊓ ((x ⊓ z) ⊔ y) := by rw [← h x z y]
          _ = (x ⊔ (x ⊓ z)) ⊓ (y ⊔ (x ⊓ z)) := by rw [sup_inf_self, sup_comm (x ⊓ z) y]
          _ = (x ⊓ y) ⊔ (x ⊓ z) := (h x y (x ⊓ z)).symm
    infer_instance

private lemma setoid_eq_top_of_rel_zero_one_two {r : Setoid (Fin 3)}
    (h01 : r 0 1) (h12 : r 1 2) : r = ⊤ := by
  rw [eq_top_iff]
  intro i j _
  have h02 : r 0 2 := r.trans h01 h12
  fin_cases i <;> fin_cases j
  exacts [r.refl 0, h01, h02, r.symm h01, r.refl 1, h12, r.symm h02, r.symm h12, r.refl 2]

/-- The partition lattice `Setoid (Fin 3)` (isomorphic to the diamond lattice $M_3$) is not
weakly join-distributive. -/
theorem not_isWeaklyDistribSup_setoid_fin_three : ¬ IsWeaklyDistribSup (Setoid (Fin 3)) := by
  rw [isWeaklyDistribSup_iff_sup_inf_right]
  intro h
  let f₀₁ : Fin 3 → Fin 2 := fun i ↦ if i = 2 then 1 else 0
  let f₀₂ : Fin 3 → Fin 2 := fun i ↦ if i = 1 then 1 else 0
  let f₁₂ : Fin 3 → Fin 2 := fun i ↦ if i = 0 then 1 else 0
  let r₀₁ : Setoid (Fin 3) := Setoid.ker f₀₁
  let r₀₂ : Setoid (Fin 3) := Setoid.ker f₀₂
  let r₁₂ : Setoid (Fin 3) := Setoid.ker f₁₂
  have hinf : r₀₁ ⊓ r₀₂ = ⊥ :=
    le_bot_iff.mp fun i j ⟨h₁, h₂⟩ ↦ by
      change f₀₁ i = f₀₁ j at h₁; change f₀₂ i = f₀₂ j at h₂
      fin_cases i <;> fin_cases j <;> simp_all [f₀₁, f₀₂]
  have hsup₁ : r₀₁ ⊔ r₁₂ = ⊤ :=
    setoid_eq_top_of_rel_zero_one_two
      (le_sup_left (a := r₀₁) (b := r₁₂) (rfl : f₀₁ 0 = f₀₁ 1))
      (le_sup_right (a := r₀₁) (b := r₁₂) (rfl : f₁₂ 1 = f₁₂ 2))
  have hsup₂ : r₀₂ ⊔ r₁₂ = ⊤ := by
    have h02 : (r₀₂ ⊔ r₁₂) 0 2 := le_sup_left (a := r₀₂) (b := r₁₂) (rfl : f₀₂ 0 = f₀₂ 2)
    have h21 : (r₀₂ ⊔ r₁₂) 2 1 := le_sup_right (a := r₀₂) (b := r₁₂) (rfl : f₁₂ 2 = f₁₂ 1)
    exact setoid_eq_top_of_rel_zero_one_two ((r₀₂ ⊔ r₁₂).trans h02 h21) ((r₀₂ ⊔ r₁₂).symm h21)
  have heq := h r₀₁ r₀₂ r₁₂
  rw [hinf, bot_sup_eq, hsup₁, hsup₂, top_inf_eq] at heq
  exact Fin.zero_ne_one ((heq ▸ trivial : r₁₂ 0 1) : f₁₂ 0 = f₁₂ 1).symm
end WeaklyDistribSup

/-! ### Distributive filters and the Bruns--Lakser coframe -/

/-- A *distributive filter* (or *D-filter*) of a join-semilattice `A` is an upward-closed subset of
`A` closed under all admissible infima in `A`. -/
structure DFilter (A : Type*) [SemilatticeSup A] where
  /-- Underlying subset of `A`. -/
  carrier : Set A
  /-- Upward closure of `carrier`. -/
  upper' : IsUpperSet carrier
  /-- Closure under admissible infima in `A`. -/
  admissible_mem' : ∀ ⦃S : Set A⦄ ⦃a : A⦄, S ⊆ carrier → IsAdmissibleInf S a → a ∈ carrier

namespace DFilter
section Basic
variable {A : Type*} [SemilatticeSup A]

/-- `SetLike` coercion of an `Order.DFilter A` to its underlying subset of `A`. -/
instance instSetLike : SetLike (DFilter A) A where
  coe F := F.carrier
  coe_injective F G h := by cases F; cases G; congr

/-- Distributive filters are partially ordered by set inclusion. -/
instance instPartialOrder : PartialOrder (DFilter A) := .ofSetLike (DFilter A)

/-- Two distributive filters are equal if they contain the same elements. -/
@[ext] theorem ext {F G : DFilter A} (h : ∀ x : A, x ∈ F ↔ x ∈ G) : F = G := SetLike.ext h

@[simp, grind =] theorem mem_mk (s : Set A) (hup hadm) (x : A) :
    x ∈ mk s hup hadm ↔ x ∈ s := Iff.rfl

@[simp, norm_cast] theorem coe_mk (s : Set A) (hup hadm) :
    ((mk s hup hadm : DFilter A) : Set A) = s := rfl

/-- The carrier of a distributive filter is an upper set. -/
@[simp] theorem isUpperSet (F : DFilter A) : IsUpperSet (F : Set A) := F.upper'

/-- Upward-closure rule for membership in `Order.DFilter`. -/
theorem mem_of_le {F : DFilter A} {x y : A} (hxy : x ≤ y) (hx : x ∈ F) : y ∈ F := F.upper' hxy hx

/-- Closure of a distributive filter under admissible infima. -/
theorem admissible_mem (F : DFilter A) {S : Set A} {a : A}
    (hS : S ⊆ F) (ha : IsAdmissibleInf S a) : a ∈ F := F.admissible_mem' hS ha

/-- Left join-absorption into a distributive filter. -/
theorem sup_mem_left {F : DFilter A} {x : A} (hx : x ∈ F) (y : A) : x ⊔ y ∈ F :=
  F.mem_of_le le_sup_left hx

/-- Right join-absorption into a distributive filter. -/
theorem sup_mem_right {F : DFilter A} {y : A} (hy : y ∈ F) (x : A) : x ⊔ y ∈ F :=
  F.mem_of_le le_sup_right hy

/-- When `A` has a top element `⊤`, every distributive filter contains `⊤` (as the admissible
infimum of `∅`). -/
@[simp] theorem top_mem [OrderTop A] (F : DFilter A) : (⊤ : A) ∈ F :=
  F.admissible_mem (Set.empty_subset _) isAdmissibleInf_empty_top

/-- The greatest distributive filter `Set.univ`. -/
instance instTop : Top (DFilter A) where
  top := ⟨Set.univ, isUpperSet_univ, fun _ _ _ _ ↦ trivial⟩

@[simp, norm_cast] theorem coe_top : ((⊤ : DFilter A) : Set A) = Set.univ := rfl

@[simp] theorem mem_top (x : A) : x ∈ (⊤ : DFilter A) := trivial

/-- Binary intersection of distributive filters. -/
instance instInf : Min (DFilter A) where
  min F G :=
    { carrier := F ∩ G
      upper' := F.isUpperSet.inter G.isUpperSet
      admissible_mem' := fun _ _ hS ha ↦
        ⟨F.admissible_mem (hS.trans Set.inter_subset_left) ha,
          G.admissible_mem (hS.trans Set.inter_subset_right) ha⟩ }

@[simp, norm_cast] theorem coe_inf (F G : DFilter A) :
    ((F ⊓ G : DFilter A) : Set A) = (F : Set A) ∩ G := rfl

@[simp, grind =] theorem mem_inf {F G : DFilter A} {x : A} : x ∈ F ⊓ G ↔ x ∈ F ∧ x ∈ G := Iff.rfl

/-- Arbitrary intersection of distributive filters. -/
instance instInfSet : InfSet (DFilter A) where
  sInf S :=
    { carrier := ⋂ F ∈ S, (F : Set A)
      upper' := isUpperSet_iInter₂ fun F _ ↦ F.isUpperSet
      admissible_mem' := fun _ _ hT ha ↦
        Set.mem_iInter₂.mpr fun F hF ↦
          F.admissible_mem (hT.trans (Set.iInter₂_subset F hF)) ha }

@[simp, norm_cast] theorem coe_sInf (S : Set (DFilter A)) :
    ((sInf S : DFilter A) : Set A) = ⋂ F ∈ S, (F : Set A) := rfl

@[simp, grind =] theorem mem_sInf {S : Set (DFilter A)} {x : A} :
    x ∈ sInf S ↔ ∀ F ∈ S, x ∈ F := Set.mem_iInter₂

@[simp, norm_cast] theorem coe_iInf {ι : Sort*} (f : ι → DFilter A) :
    ((⨅ i, f i : DFilter A) : Set A) = ⋂ i, (f i : Set A) := by simp [iInf]

@[simp, grind =] theorem mem_iInf {ι : Sort*} {f : ι → DFilter A} {x : A} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl

/-- Complete lattice structure on `Order.DFilter A` ordered by set inclusion. -/
instance instCompleteLattice : CompleteLattice (DFilter A) where
  top := ⊤
  le_top _ _ _ := trivial
  inf := (· ⊓ ·)
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf (DFilter A)
      fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

/-- Default inhabited instance on `Order.DFilter A` given by `⊤`. -/
instance instInhabited : Inhabited (DFilter A) := ⟨⊤⟩

/-- When `A` has no top element, the empty set `∅` is a distributive filter (and is `⊥`). -/
def empty (h : ¬ ∃ t : A, IsTop t) : DFilter A where
  carrier := ∅
  upper' := isUpperSet_empty
  admissible_mem' _ a hS ha := by
    obtain rfl := Set.eq_empty_of_subset hS rfl
    exact False.elim (h ⟨a, isAdmissibleInf_empty_iff.mp ha⟩)

/-- Unfolding equation for the carrier of `Order.DFilter.empty`. -/
theorem empty_def (h : ¬ ∃ t : A, IsTop t) : ((empty h : DFilter A) : Set A) = ∅ := rfl

@[simp] theorem empty_eq_bot (h : ¬ ∃ t : A, IsTop t) : empty h = ⊥ :=
  le_bot_iff.mp fun _ hx ↦ False.elim hx

/-- Heyting implication `U ⇨ V = {x : A | ∀ y ∈ U, x ⊔ y ∈ V}` on `Order.DFilter A`. -/
instance instHImp : HImp (DFilter A) where
  himp U V :=
    { carrier := {x : A | ∀ y ∈ U, x ⊔ y ∈ V}
      upper' := fun _ _ hxx' hx y hy ↦ V.mem_of_le (sup_le_sup_right hxx' y) (hx y hy)
      admissible_mem' := fun _ _ hS ha y hy ↦
        V.admissible_mem (by rintro _ ⟨s, hs, rfl⟩; exact hS hs y hy) (ha.image_sup y) }

/-- Unfolding equation for the carrier of `U ⇨ V` in `Order.DFilter A`. -/
theorem himp_def (U V : DFilter A) :
    ((U ⇨ V : DFilter A) : Set A) = {x : A | ∀ y ∈ U, x ⊔ y ∈ V} := rfl

@[grind =] theorem mem_himp_iff {U V : DFilter A} {x : A} :
    x ∈ U ⇨ V ↔ ∀ y ∈ U, x ⊔ y ∈ V := Iff.rfl

/-- Pseudocomplement `Uᶜ = U ⇨ ⊥` on `Order.DFilter A`. -/
instance instCompl : Compl (DFilter A) where compl U := U ⇨ ⊥

/-- Unfolding equation for `Uᶜ` in `Order.DFilter A`. -/
theorem compl_def (U : DFilter A) : Uᶜ = U ⇨ ⊥ := rfl

/-- Distributive filters of any join-semilattice `A` form a frame (`Order.Frame`). -/
instance instFrame : Order.Frame (DFilter A) where
  __ := instCompleteLattice
  himp U V := U ⇨ V
  compl U := Uᶜ
  le_himp_iff W U _ :=
    ⟨fun h z hz ↦ by simpa only [sup_idem] using h hz.1 z hz.2,
      fun h _ hx _ hy ↦ h ⟨W.mem_of_le le_sup_left hx, U.mem_of_le le_sup_right hy⟩⟩
  himp_bot _ := rfl

/-- The principal distributive filter `Set.Ici x = {y : A | x ≤ y}` generated by `x : A`. -/
def principal (x : A) : DFilter A where
  carrier := Set.Ici x
  upper' := IsUpperSet.Ici x
  admissible_mem' _ _ hS ha := ha.isGLB.2 hS

/-- Unfolding equation for `Order.DFilter.principal`. -/
theorem principal_def (x : A) : (principal x : Set A) = Set.Ici x := rfl

@[simp, norm_cast] theorem coe_principal (x : A) : (principal x : Set A) = Set.Ici x := rfl

@[simp, grind =] theorem mem_principal_iff {x y : A} : y ∈ principal x ↔ x ≤ y := Iff.rfl

/-- Every element `x : A` belongs to its principal distributive filter `principal x`. -/
theorem mem_principal_self (x : A) : x ∈ principal x := le_rfl

@[simp, grind =] theorem principal_le_iff {x : A} {F : DFilter A} :
    principal x ≤ F ↔ x ∈ F := ⟨fun h ↦ h le_rfl, fun hx _ hxy ↦ F.mem_of_le hxy hx⟩

/-- Order-reversal law for principal distributive filters. -/
@[grind =] theorem principal_le_principal_iff {x y : A} :
    principal x ≤ principal y ↔ y ≤ x := by rw [principal_le_iff, mem_principal_iff]

/-- The principal filter map `Order.DFilter.principal` is injective. -/
theorem principal_injective : Function.Injective (principal (A := A)) :=
  fun _ _ h ↦ le_antisymm (principal_le_principal_iff.mp h.ge) (principal_le_principal_iff.mp h.le)

/-- Principal distributive filters map binary joins in `A` to binary intersections. -/
@[simp, grind =] theorem principal_inf_principal (x y : A) :
    principal (x ⊔ y) = principal x ⊓ principal y := ext fun _ ↦ sup_le_iff

/-- When `A` has a bottom element `⊥`, `principal ⊥` is `⊤`. -/
@[simp, grind =] theorem principal_bot [OrderBot A] : principal (⊥ : A) = ⊤ :=
  ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ bot_le⟩

/-- When `A` has a top element `⊤`, `principal ⊤` is `⊥`. -/
@[simp, grind =] theorem principal_top [OrderTop A] : principal (⊤ : A) = ⊥ :=
  le_antisymm (le_sInf fun F _ ↦ principal_le_iff.mpr F.top_mem) bot_le

/-- Principal distributive filters turn admissible infima in `A` into suprema in
`Order.DFilter A`. -/
theorem isLUB_image_principal_of_isAdmissibleInf {S : Set A} {a : A}
    (h : IsAdmissibleInf S a) : IsLUB (principal '' S) (principal a) := by
  refine ⟨?_, fun F hF ↦ principal_le_iff.mpr ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact principal_le_principal_iff.mpr (h.isGLB.1 hs)
  · exact F.admissible_mem (fun s hs ↦ principal_le_iff.mp (hF ⟨s, hs, rfl⟩)) h

/-- Supremum form of `Order.DFilter.isLUB_image_principal_of_isAdmissibleInf`. -/
theorem sSup_image_principal_of_isAdmissibleInf {S : Set A} {a : A}
    (h : IsAdmissibleInf S a) : sSup (principal '' S) = principal a :=
  (isLUB_image_principal_of_isAdmissibleInf h).sSup_eq

/-- Every distributive filter `F` is the supremum in `Order.DFilter A` of the principal filters of
its elements. -/
theorem eq_iSup_principal (F : DFilter A) : F = ⨆ x ∈ F, principal x := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup₂_le fun _ hx ↦ principal_le_iff.mpr hx)
  exact (le_iSup₂ (f := fun x (_ : x ∈ F) ↦ principal x) x hx) (mem_principal_self x)

/-- `Order.DFilter A` is nontrivial whenever `A` is nontrivial. -/
instance instNontrivial [Nontrivial A] : Nontrivial (DFilter A) := principal_injective.nontrivial
end Basic
end DFilter

/-- The *Bruns--Lakser coframe* `E(A) = (Order.DFilter A)ᵒᵈ` of a join-semilattice `A`. -/
abbrev SupInjectiveHull (A : Type*) [SemilatticeSup A] : Type _ := (DFilter A)ᵒᵈ

/-- Unfolding equation for `Order.SupInjectiveHull`. -/
theorem supInjectiveHull_def (A : Type*) [SemilatticeSup A] :
    SupInjectiveHull A = (DFilter A)ᵒᵈ := rfl

namespace SupInjectiveHull
section Basic
variable {A : Type*} [SemilatticeSup A]

variable (A) in
/-- Canonical order-embedding `η_A : A ↪o Order.SupInjectiveHull A` sending `x` to the principal
distributive filter `OrderDual.toDual (Order.DFilter.principal x)`. -/
def eta : A ↪o SupInjectiveHull A where
  toFun x := OrderDual.toDual (DFilter.principal x)
  inj' _ _ h := DFilter.principal_injective (OrderDual.toDual.injective h)
  map_rel_iff' := DFilter.principal_le_principal_iff

/-- Unfolding equation for `Order.SupInjectiveHull.eta`. -/
theorem eta_def (x : A) : eta A x = OrderDual.toDual (DFilter.principal x) := rfl

@[simp, grind =] theorem ofDual_eta_apply (x : A) :
    OrderDual.ofDual (eta A x) = DFilter.principal x := rfl

@[simp, grind =] theorem le_eta_iff {u : SupInjectiveHull A} {x : A} :
    u ≤ eta A x ↔ x ∈ OrderDual.ofDual u := DFilter.principal_le_iff

@[grind =] theorem eta_le_eta_iff {x y : A} : eta A x ≤ eta A y ↔ x ≤ y := (eta A).le_iff_le

/-- `Order.SupInjectiveHull.eta A` is injective. -/
theorem eta_injective : Function.Injective (eta A) := (eta A).injective

/-- `Order.SupInjectiveHull.eta A` preserves binary joins. -/
@[simp, grind =] theorem eta_sup (x y : A) : eta A (x ⊔ y) = eta A x ⊔ eta A y :=
  OrderDual.ofDual.injective (DFilter.principal_inf_principal x y)

/-- `Order.SupInjectiveHull.eta A` preserves `⊥` when `A` has a bottom element. -/
@[simp, grind =] theorem eta_bot [OrderBot A] : eta A (⊥ : A) = ⊥ :=
  OrderDual.ofDual.injective DFilter.principal_bot

/-- `Order.SupInjectiveHull.eta A` preserves `⊤` when `A` has a top element. -/
@[simp, grind =] theorem eta_top [OrderTop A] : eta A (⊤ : A) = ⊤ :=
  OrderDual.ofDual.injective DFilter.principal_top

variable (A) in
/-- `Order.SupInjectiveHull.eta A` bundled as a `SupHom A (SupInjectiveHull A)`. -/
def etaSupHom : SupHom A (SupInjectiveHull A) where
  toFun := eta A
  map_sup' := eta_sup

/-- Unfolding equation for `Order.SupInjectiveHull.etaSupHom`. -/
theorem etaSupHom_def : (etaSupHom A : A → SupInjectiveHull A) = eta A := rfl

@[simp, grind =] theorem etaSupHom_apply (x : A) : etaSupHom A x = eta A x := rfl

variable (A) in
/-- `Order.SupInjectiveHull.eta A` bundled as a `SupBotHom A (SupInjectiveHull A)`. -/
def etaSupBotHom [OrderBot A] : SupBotHom A (SupInjectiveHull A) where
  toSupHom := etaSupHom A
  map_bot' := eta_bot

/-- Unfolding equation for `Order.SupInjectiveHull.etaSupBotHom`. -/
theorem etaSupBotHom_def [OrderBot A] : (etaSupBotHom A : A → SupInjectiveHull A) = eta A := rfl

@[simp, grind =] theorem etaSupBotHom_apply [OrderBot A] (x : A) : etaSupBotHom A x = eta A x := rfl

@[simp] theorem etaSupBotHom_toSupHom [OrderBot A] : (etaSupBotHom A).toSupHom = etaSupHom A := rfl

/-- `Order.SupInjectiveHull.eta A` preserves every admissible infimum in `A`. -/
theorem isGLB_image_eta_of_isAdmissibleInf {S : Set A} {a : A}
    (h : IsAdmissibleInf S a) : IsGLB (eta A '' S) (eta A a) := by
  refine ⟨?_, fun u hu ↦ le_eta_iff.mpr ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact (eta A).monotone (h.isGLB.1 hs)
  · exact (OrderDual.ofDual u).admissible_mem (fun s hs ↦ le_eta_iff.mp (hu ⟨s, hs, rfl⟩)) h

/-- `sInf` form of `Order.SupInjectiveHull.isGLB_image_eta_of_isAdmissibleInf`. -/
theorem sInf_image_eta_of_isAdmissibleInf {S : Set A} {a : A}
    (h : IsAdmissibleInf S a) : sInf (eta A '' S) = eta A a :=
  (isGLB_image_eta_of_isAdmissibleInf h).sInf_eq

/-- Meet-density of `eta A`: every `u : SupInjectiveHull A` is the infimum of `eta A x` over
`x ∈ OrderDual.ofDual u`. -/
theorem eq_biInf_eta (u : SupInjectiveHull A) : u = ⨅ x ∈ OrderDual.ofDual u, eta A x :=
  OrderDual.ofDual.injective (DFilter.eq_iSup_principal (OrderDual.ofDual u))

/-- Meet-density of `eta A` in `sInf` form over `{eta A x | u ≤ eta A x}`. -/
theorem eq_sInf_eta_ge (u : SupInjectiveHull A) :
    u = sInf {eta A x | (x : A) (_ : u ≤ eta A x)} := by
  refine le_antisymm (le_sInf ?_) fun x hx ↦ le_eta_iff.mp (sInf_le ⟨x, le_eta_iff.mpr hx, rfl⟩)
  rintro _ ⟨_, hux, rfl⟩; exact hux
end Basic
end SupInjectiveHull
end Order

/-! ### Order-reflection of injective join-homomorphisms and coframe extensions -/

namespace SupHom
section OrderEmbedding
variable {A B : Type*} [SemilatticeSup A] [SemilatticeSup B]

/-- Every injective `SupHom` is order-reflecting (`f x ≤ f y ↔ x ≤ y`). -/
theorem map_le_map_iff_of_injective (f : SupHom A B) (hf : Function.Injective f) {x y : A} :
    f x ≤ f y ↔ x ≤ y := by rw [← sup_eq_right, ← map_sup, hf.eq_iff, sup_eq_right]

/-- Bundle an injective `SupHom` as an `OrderEmbedding`. -/
def orderEmbeddingOfInjective (f : SupHom A B) (hf : Function.Injective f) : A ↪o B where
  toFun := f
  inj' := hf
  map_rel_iff' := f.map_le_map_iff_of_injective hf

/-- Unfolding equation for `SupHom.orderEmbeddingOfInjective`. -/
theorem orderEmbeddingOfInjective_def (f : SupHom A B) (hf : Function.Injective f) :
    (f.orderEmbeddingOfInjective hf : A → B) = f := rfl

@[simp, grind =] theorem orderEmbeddingOfInjective_apply
    (f : SupHom A B) (hf : Function.Injective f) (x : A) :
    f.orderEmbeddingOfInjective hf x = f x := rfl
end OrderEmbedding
end SupHom

namespace SupBotHom
section OrderEmbedding
variable {A B : Type*} [SemilatticeSup A] [OrderBot A] [SemilatticeSup B] [OrderBot B]

/-- Every injective `SupBotHom` is order-reflecting (`f x ≤ f y ↔ x ≤ y`). -/
theorem map_le_map_iff_of_injective (f : SupBotHom A B) (hf : Function.Injective f) {x y : A} :
    f x ≤ f y ↔ x ≤ y := f.toSupHom.map_le_map_iff_of_injective hf

/-- Bundle an injective `SupBotHom` as an `OrderEmbedding`. -/
def orderEmbeddingOfInjective (f : SupBotHom A B) (hf : Function.Injective f) : A ↪o B :=
  f.toSupHom.orderEmbeddingOfInjective hf

/-- Unfolding equation for `SupBotHom.orderEmbeddingOfInjective`. -/
theorem orderEmbeddingOfInjective_def (f : SupBotHom A B) (hf : Function.Injective f) :
    (f.orderEmbeddingOfInjective hf : A → B) = f := rfl

@[simp, grind =] theorem orderEmbeddingOfInjective_apply
    (f : SupBotHom A B) (hf : Function.Injective f) (x : A) :
    f.orderEmbeddingOfInjective hf x = f x := rfl
end OrderEmbedding
end SupBotHom

namespace Order.SupInjectiveHull

/-- Bruns--Lakser order-theoretic essentiality: if `g : SupHom (SupInjectiveHull A) C` is injective
on the image of `etaSupHom A`, then `g` is injective on all of `SupInjectiveHull A`. -/
theorem injective_of_comp_etaSupHom_injective {A C : Type*} [SemilatticeSup A] [SemilatticeSup C]
    (g : SupHom (SupInjectiveHull A) C) (hg : Function.Injective (g.comp (etaSupHom A))) :
    Function.Injective g := by
  have hle_iff : ∀ {x y : A}, g (eta A x) ≤ g (eta A y) ↔ x ≤ y :=
    (g.comp (etaSupHom A)).map_le_map_iff_of_injective hg
  have hsub : ∀ {U V : SupInjectiveHull A},
      g U = g V → OrderDual.ofDual U ≤ OrderDual.ofDual V := by
    intro U V hUV a haU
    let VF : DFilter A := OrderDual.ofDual V
    let W : SupInjectiveHull A := eta A a ⊔ V
    let WF : DFilter A := OrderDual.ofDual W
    let S : Set A := (WF : Set A)
    have haU_eq : eta A a ⊔ U = eta A a := sup_eq_left.mpr (le_eta_iff.mpr haU)
    have hgW : g W = g (eta A a) := by
      calc g W = g (eta A a) ⊔ g V := map_sup g (eta A a) V
        _ = g (eta A a) ⊔ g U := by rw [hUV]
        _ = g (eta A a ⊔ U) := (map_sup g (eta A a) U).symm
        _ = g (eta A a) := by rw [haU_eq]
    have hglb_S : IsGLB S a :=
      ⟨fun _ hs ↦ hs.1, fun z hz ↦ hle_iff.mp
        (hgW ▸ OrderHomClass.mono g (show WF ≤ DFilter.principal z from fun _ hs ↦ hz hs))⟩
    have hglb_sup : ∀ b : A, IsGLB ((· ⊔ b) '' S) (a ⊔ b) := fun b ↦
      ⟨by rintro _ ⟨s, hs, rfl⟩; exact sup_le_sup_right hs.1 b, fun z hz ↦ by
        have hWzb : eta A z ≤ W ⊔ eta A b :=
          show WF ⊓ DFilter.principal b ≤ DFilter.principal z from
            fun t ⟨htS, hbt⟩ ↦ (hz ⟨t, htS, rfl⟩).trans_eq (sup_eq_left.mpr hbt)
        have hgz : g (eta A z) ≤ g (eta A (a ⊔ b)) := by
          calc g (eta A z) ≤ g (W ⊔ eta A b) := OrderHomClass.mono g hWzb
            _ = g W ⊔ g (eta A b) := map_sup g W (eta A b)
            _ = g (eta A a) ⊔ g (eta A b) := by rw [hgW]
            _ = g (eta A (a ⊔ b)) := by rw [eta_sup, map_sup]
        exact hle_iff.mp hgz⟩
    exact VF.admissible_mem Set.inter_subset_right ⟨hglb_S, hglb_sup⟩
  exact fun _ _ hUV ↦ OrderDual.ofDual.injective (le_antisymm (hsub hUV) (hsub hUV.symm))

/-- `SupBotHom` specialization of `Order.SupInjectiveHull.injective_of_comp_etaSupHom_injective`. -/
theorem injective_of_comp_etaSupBotHom_injective {A C : Type*}
    [SemilatticeSup A] [OrderBot A] [SemilatticeSup C] [OrderBot C]
    (g : SupBotHom (SupInjectiveHull A) C)
    (hg : Function.Injective (g.comp (etaSupBotHom A))) : Function.Injective g :=
  injective_of_comp_etaSupHom_injective g.toSupHom hg
end Order.SupInjectiveHull

namespace Order.Coframe
section Extension
variable {B₀ B₁ M : Type*} [SemilatticeSup B₀] [OrderBot B₀]
  [SemilatticeSup B₁] [OrderBot B₁] [Order.Coframe M]

/-- Canonical right Kan extension of `f : SupBotHom B₀ M` along `i : SupBotHom B₀ B₁` into a
coframe `M`, sending `y : B₁` to `⨅ x : {x : B₀ // y ≤ i x}, f x`. -/
def extendSupBotHom (i : SupBotHom B₀ B₁) (f : SupBotHom B₀ M) : SupBotHom B₁ M where
  toFun y := ⨅ x : {x : B₀ // y ≤ i x}, f x.val
  map_sup' y₁ y₂ := by
    refine le_antisymm ?_ ?_
    · rw [iInf_sup_eq]; refine le_iInf fun x₁ ↦ ?_
      rw [sup_iInf_eq]; refine le_iInf fun x₂ ↦ ?_
      rw [← map_sup]
      exact iInf_le (fun x : {x : B₀ // y₁ ⊔ y₂ ≤ i x} ↦ f x.val)
        ⟨x₁.val ⊔ x₂.val, (sup_le_sup x₁.property x₂.property).trans_eq
            (map_sup i x₁.val x₂.val).symm⟩
    · exact sup_le
        (le_iInf fun x ↦
          iInf_le (fun u : {u : B₀ // y₁ ≤ i u} ↦ f u.val) ⟨x.val, le_sup_left.trans x.property⟩)
        (le_iInf fun x ↦
          iInf_le (fun u : {u : B₀ // y₂ ≤ i u} ↦ f u.val) ⟨x.val, le_sup_right.trans x.property⟩)
  map_bot' :=
    le_bot_iff.mp <|
      (iInf_le (fun x : {x : B₀ // (⊥ : B₁) ≤ i x} ↦ f x.val) ⟨⊥, bot_le⟩).trans_eq (map_bot f)

/-- Unfolding equation for `Order.Coframe.extendSupBotHom`. -/
theorem extendSupBotHom_def (i : SupBotHom B₀ B₁) (f : SupBotHom B₀ M) (y : B₁) :
    extendSupBotHom i f y = ⨅ x : {x : B₀ // y ≤ i x}, f x.val := rfl

@[simp, grind =] theorem extendSupBotHom_apply (i : SupBotHom B₀ B₁) (f : SupBotHom B₀ M)
    (y : B₁) : extendSupBotHom i f y = ⨅ (x : B₀) (_ : y ≤ i x), f x := iInf_subtype

/-- When `i : SupBotHom B₀ B₁` is injective, `Order.Coframe.extendSupBotHom i f` extends `f`. -/
theorem extendSupBotHom_apply_of_injective {i : SupBotHom B₀ B₁}
    (hi : Function.Injective i) (f : SupBotHom B₀ M) (x₀ : B₀) :
    extendSupBotHom i f (i x₀) = f x₀ := by
  rw [extendSupBotHom_def]
  refine le_antisymm (iInf_le (fun x : {x : B₀ // i x₀ ≤ i x} ↦ f x.val) ⟨x₀, le_rfl⟩) ?_
  exact le_iInf fun x ↦ OrderHomClass.mono f ((i.map_le_map_iff_of_injective hi).mp x.property)

/-- Composition identity `(extendSupBotHom i f).comp i = f` for injective `i`. -/
@[simp] theorem extendSupBotHom_comp_of_injective {i : SupBotHom B₀ B₁}
    (hi : Function.Injective i) (f : SupBotHom B₀ M) : (extendSupBotHom i f).comp i = f :=
  SupBotHom.ext (extendSupBotHom_apply_of_injective hi f)

/-- If `B₀` and `B₁` have top elements preserved by injective `i` and by `f`, then
`Order.Coframe.extendSupBotHom i f` also preserves `⊤`. -/
theorem extendSupBotHom_map_top [OrderTop B₀] [OrderTop B₁] {i : SupBotHom B₀ B₁}
    (hi : Function.Injective i) (f : SupBotHom B₀ M) (hi_top : i ⊤ = ⊤) (hf_top : f ⊤ = ⊤) :
    extendSupBotHom i f ⊤ = ⊤ := by
  rw [← hi_top, extendSupBotHom_apply_of_injective hi, hf_top]

/-- Every `SupBotHom` from `B₀` into a coframe `M` extends along any injective
`i : SupBotHom B₀ B₁`. -/
theorem exists_supBotHom_comp_eq {i : SupBotHom B₀ B₁}
    (hi : Function.Injective i) (f : SupBotHom B₀ M) : ∃ g : SupBotHom B₁ M, g.comp i = f :=
  ⟨extendSupBotHom i f, extendSupBotHom_comp_of_injective hi f⟩
end Extension
end Order.Coframe

/-! ### Essential monomorphisms and categorical injective hulls in `SemilatSupCat` -/

namespace CategoryTheory
section EssentialMono
variable {C : Type*} [Category C]

/-- A morphism `i : X ⟶ Y` in a category `C` is an *essential monomorphism* if `i` is a
monomorphism and every morphism `g : Y ⟶ Z` whose composite `i ≫ g` is a monomorphism is itself a
monomorphism. -/
def IsEssentialMono {X Y : C} (i : X ⟶ Y) : Prop :=
  Mono i ∧ ∀ ⦃Z : C⦄ (g : Y ⟶ Z), Mono (i ≫ g) → Mono g

/-- Unfolding equation for `CategoryTheory.IsEssentialMono`. -/
theorem isEssentialMono_def {X Y : C} (i : X ⟶ Y) :
    IsEssentialMono i = (Mono i ∧ ∀ ⦃Z : C⦄ (g : Y ⟶ Z), Mono (i ≫ g) → Mono g) := rfl

@[grind =] theorem isEssentialMono_iff {X Y : C} {i : X ⟶ Y} :
    IsEssentialMono i ↔ Mono i ∧ ∀ ⦃Z : C⦄ (g : Y ⟶ Z), Mono (i ≫ g) → Mono g := Iff.rfl

/-- An essential monomorphism is a monomorphism. -/
theorem IsEssentialMono.mono {X Y : C} {i : X ⟶ Y} (hi : IsEssentialMono i) : Mono i := hi.1

/-- Elimination rule for `CategoryTheory.IsEssentialMono` on post-composites. -/
theorem IsEssentialMono.mono_of_mono_comp {X Y Z : C} {i : X ⟶ Y}
    (hi : IsEssentialMono i) (g : Y ⟶ Z) (hg : Mono (i ≫ g)) : Mono g := hi.2 g hg

/-- Every isomorphism is an essential monomorphism. -/
theorem isEssentialMono_of_isIso {X Y : C} (i : X ⟶ Y) [IsIso i] : IsEssentialMono i :=
  ⟨inferInstance, fun _ g hg ↦ (mono_comp_iff_of_isIso i g).mp hg⟩

/-- Essential monomorphisms are closed under composition. -/
theorem IsEssentialMono.comp {X Y Z : C} {i : X ⟶ Y} {j : Y ⟶ Z}
    (hi : IsEssentialMono i) (hj : IsEssentialMono j) : IsEssentialMono (i ≫ j) :=
  ⟨mono_comp' hi.mono hj.mono,
    fun _ g hg ↦ hj.mono_of_mono_comp g (hi.mono_of_mono_comp (j ≫ g) (by rwa [← Category.assoc]))⟩

/-- Uniqueness of injective hulls in an arbitrary category: any two injective objects `E₁, E₂`
equipped with essential monomorphisms `i₁ : A ⟶ E₁` and `i₂ : A ⟶ E₂` are isomorphic under `A`. -/
theorem IsEssentialMono.exists_iso {A E₁ E₂ : C} [Injective E₁] [Injective E₂]
    {i₁ : A ⟶ E₁} {i₂ : A ⟶ E₂} (hi₁ : IsEssentialMono i₁) (hi₂ : IsEssentialMono i₂) :
    ∃ φ : E₁ ≅ E₂, i₁ ≫ φ.hom = i₂ := by
  have _ : Mono i₁ := hi₁.mono
  let f : E₁ ⟶ E₂ := Injective.factorThru i₂ i₁
  have hf_eq : i₁ ≫ f = i₂ := Injective.comp_factorThru i₂ i₁
  have _ : Mono f := hi₁.mono_of_mono_comp f (hf_eq ▸ hi₂.mono)
  let g : E₂ ⟶ E₁ := Injective.factorThru (𝟙 E₁) f
  have hfg : f ≫ g = 𝟙 E₁ := Injective.comp_factorThru (𝟙 E₁) f
  have hi₂g : i₂ ≫ g = i₁ := by rw [← hf_eq, Category.assoc, hfg, Category.comp_id]
  have _ : Mono g := hi₂.mono_of_mono_comp g (hi₂g ▸ hi₁.mono)
  have hgf : g ≫ f = 𝟙 E₂ :=
    (cancel_mono g).mp (by rw [Category.assoc, hfg, Category.comp_id, Category.id_comp])
  exact ⟨{ hom := f, inv := g, hom_inv_id := hfg, inv_hom_id := hgf }, hf_eq⟩
end EssentialMono
end CategoryTheory

namespace SemilatSupCat
open CategoryTheory

/-- Typecheck a `SupBotHom` as a morphism in `SemilatSupCat`. -/
abbrev ofHom {X Y : Type u} [SemilatticeSup X] [OrderBot X] [SemilatticeSup Y] [OrderBot Y]
    (f : SupBotHom X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := SemilatSupCat.{u}) f

/-- Project a morphism in `SemilatSupCat` to its underlying `SupBotHom`. -/
abbrev Hom.hom {X Y : SemilatSupCat.{u}} (f : X ⟶ Y) : SupBotHom X Y :=
  ConcreteCategory.hom (C := SemilatSupCat.{u}) f

/-- Convert an isomorphism in `SemilatSupCat` into an `OrderIso`. -/
def orderIsoOfIso {X Y : SemilatSupCat.{u}} (e : X ≅ Y) : X ≃o Y where
  toFun := Hom.hom e.hom
  invFun := Hom.hom e.inv
  left_inv x := ConcreteCategory.congr_hom e.hom_inv_id x
  right_inv y := ConcreteCategory.congr_hom e.inv_hom_id y
  map_rel_iff' {x₁ x₂} :=
    ⟨fun h ↦ by
      change Hom.hom e.hom x₁ ≤ Hom.hom e.hom x₂ at h
      have hinv := OrderHomClass.mono (Hom.hom e.inv) h
      have h₁ : Hom.hom e.inv (Hom.hom e.hom x₁) = x₁ :=
        ConcreteCategory.congr_hom e.hom_inv_id x₁
      have h₂ : Hom.hom e.inv (Hom.hom e.hom x₂) = x₂ :=
        ConcreteCategory.congr_hom e.hom_inv_id x₂
      rwa [h₁, h₂] at hinv,
      fun h ↦ OrderHomClass.mono (Hom.hom e.hom) h⟩

/-- Unfolding equation for `SemilatSupCat.orderIsoOfIso`. -/
theorem orderIsoOfIso_def {X Y : SemilatSupCat.{u}} (e : X ≅ Y) (x : X) :
    orderIsoOfIso e x = e.hom x := rfl

@[simp, grind =] theorem orderIsoOfIso_apply {X Y : SemilatSupCat.{u}} (e : X ≅ Y) (x : X) :
    orderIsoOfIso e x = e.hom x := rfl

@[simp, grind =] theorem orderIsoOfIso_symm_apply {X Y : SemilatSupCat.{u}} (e : X ≅ Y) (y : Y) :
    (orderIsoOfIso e).symm y = e.inv y := rfl

private def pointSupBotHom {X : Type u} [SemilatticeSup X] [OrderBot X] (x : X) :
    SupBotHom (WithBot PUnit.{u + 1}) X where
  toFun u := WithBot.recBotCoe ⊥ (fun _ ↦ x) u
  map_sup' u v := by cases u using WithBot.recBotCoe <;> cases v using WithBot.recBotCoe <;> simp
  map_bot' := rfl

/-- A morphism `f : X ⟶ Y` in `SemilatSupCat` is a monomorphism if and only if its underlying map
is injective. -/
theorem mono_iff_injective {X Y : SemilatSupCat.{u}} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f := by
  refine ⟨fun hf x₁ x₂ hx ↦ ?_, fun hf ↦ ⟨fun g₁ g₂ hg ↦ ?_⟩⟩
  · let P : SemilatSupCat.{u} := of (WithBot PUnit.{u + 1})
    let g₁ : P ⟶ X := ofHom (pointSupBotHom x₁)
    let g₂ : P ⟶ X := ofHom (pointSupBotHom x₂)
    have hcomp : g₁ ≫ f = g₂ ≫ f := by
      ext u; cases u using WithBot.recBotCoe
      · exact (map_bot (Hom.hom (g₁ ≫ f))).trans (map_bot (Hom.hom (g₂ ≫ f))).symm
      · exact hx
    exact ConcreteCategory.congr_hom ((cancel_mono f).mp hcomp) (WithBot.some PUnit.unit)
  · ext z; exact hf (ConcreteCategory.congr_hom hg z)

/-- Every coframe `M` is an injective object of `SemilatSupCat`. -/
instance instInjectiveOfCoframe (M : Type u) [Order.Coframe M] : Injective (of M) where
  factors g f hf := by
    obtain ⟨h, hh⟩ := Order.Coframe.exists_supBotHom_comp_eq ((mono_iff_injective f).mp hf)
      (Hom.hom g)
    exact ⟨ofHom h, hh⟩

/-- The canonical Bruns--Lakser embedding `etaSupBotHom A` is a monomorphism in `SemilatSupCat`. -/
instance instMonoEta (A : Type u) [SemilatticeSup A] [OrderBot A] :
    Mono (ofHom (Order.SupInjectiveHull.etaSupBotHom A)) :=
  (mono_iff_injective _).mpr Order.SupInjectiveHull.eta_injective

/-- `SemilatSupCat` has enough injectives via the Bruns--Lakser coframe `Order.SupInjectiveHull`. -/
instance instEnoughInjectives : EnoughInjectives SemilatSupCat.{u} where
  presentation X :=
    ⟨{ J := of (Order.SupInjectiveHull X), f := ofHom (Order.SupInjectiveHull.etaSupBotHom X) }⟩

/-- The canonical Bruns--Lakser embedding `etaSupBotHom A` is an essential monomorphism in
`SemilatSupCat`. -/
theorem isEssentialMono_eta (A : Type u) [SemilatticeSup A] [OrderBot A] :
    IsEssentialMono (ofHom (Order.SupInjectiveHull.etaSupBotHom A)) :=
  ⟨inferInstance, fun _ g hg ↦ (mono_iff_injective g).mpr <|
    Order.SupInjectiveHull.injective_of_comp_etaSupBotHom_injective (Hom.hom g)
      ((mono_iff_injective _).mp hg)⟩

/-- Categorical uniqueness of injective hulls in `SemilatSupCat`: any two injective hulls
`(E₁, i₁)` and `(E₂, i₂)` of `A` are isomorphic under `A`. -/
theorem exists_iso_of_isEssentialMono {A E₁ E₂ : SemilatSupCat.{u}}
    [Injective E₁] [Injective E₂] {i₁ : A ⟶ E₁} {i₂ : A ⟶ E₂}
    (hi₁ : IsEssentialMono i₁) (hi₂ : IsEssentialMono i₂) :
    ∃ φ : E₁ ≅ E₂, i₁ ≫ φ.hom = i₂ := hi₁.exists_iso hi₂

/-- Order-theoretic uniqueness of injective hulls in `SemilatSupCat`: any two injective hulls
`(E₁, i₁)` and `(E₂, i₂)` of `A` admit an `OrderIso` `e : E₁ ≃o E₂` commuting with `i₁` and `i₂`. -/
theorem exists_orderIso_of_isEssentialMono {A E₁ E₂ : SemilatSupCat.{u}}
    [Injective E₁] [Injective E₂] {i₁ : A ⟶ E₁} {i₂ : A ⟶ E₂}
    (hi₁ : IsEssentialMono i₁) (hi₂ : IsEssentialMono i₂) :
    ∃ e : E₁ ≃o E₂, ∀ a : A, e (i₁ a) = i₂ a :=
  let ⟨φ, hφ⟩ := exists_iso_of_isEssentialMono hi₁ hi₂
  ⟨orderIsoOfIso φ, fun a ↦ ConcreteCategory.congr_hom hφ a⟩
end SemilatSupCat

/-! ### Bounded sublattice closure and finite-infimum generation -/

namespace BoundedSublattice
section CompleteLattice
variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Bounded sublattices of `L` are partially ordered by set inclusion. -/
instance instPartialOrder : PartialOrder (BoundedSublattice L) := .ofSetLike (BoundedSublattice L)

/-- The least bounded sublattice `{⊥, ⊤}` of `L`. -/
instance instBot : Bot (BoundedSublattice L) where
  bot :=
    { carrier := {⊥, ⊤}
      supClosed' := by rintro a (rfl | rfl) b (rfl | rfl) <;> simp
      infClosed' := by rintro a (rfl | rfl) b (rfl | rfl) <;> simp
      bot_mem' := Set.mem_insert ⊥ {⊤}
      top_mem' := Set.mem_insert_of_mem ⊥ rfl }

@[simp, norm_cast] theorem coe_bot : ((⊥ : BoundedSublattice L) : Set L) = {⊥, ⊤} := rfl

@[simp, grind =] theorem mem_bot_iff {x : L} : x ∈ (⊥ : BoundedSublattice L) ↔ x = ⊥ ∨ x = ⊤ :=
  Iff.rfl

/-- Binary intersection of bounded sublattices. -/
instance instInf : Min (BoundedSublattice L) where
  min S T := ⟨S.toSublattice ⊓ T.toSublattice, ⟨S.bot_mem, T.bot_mem⟩, ⟨S.top_mem, T.top_mem⟩⟩

@[simp, norm_cast] theorem coe_inf (S T : BoundedSublattice L) :
    ((S ⊓ T : BoundedSublattice L) : Set L) = (S : Set L) ∩ T := rfl

@[simp, grind =] theorem mem_inf {S T : BoundedSublattice L} {x : L} :
    x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := Iff.rfl

/-- Arbitrary intersection of bounded sublattices. -/
instance instInfSet : InfSet (BoundedSublattice L) where
  sInf S :=
    { carrier := ⋂ T ∈ S, (T : Set L)
      supClosed' := supClosed_sInter <| Set.forall_mem_range.2 fun T ↦
        supClosed_sInter <| Set.forall_mem_range.2 fun _ ↦ T.toSublattice.supClosed
      infClosed' := infClosed_sInter <| Set.forall_mem_range.2 fun T ↦
        infClosed_sInter <| Set.forall_mem_range.2 fun _ ↦ T.toSublattice.infClosed
      bot_mem' := Set.mem_iInter₂.mpr fun T _ ↦ T.bot_mem
      top_mem' := Set.mem_iInter₂.mpr fun T _ ↦ T.top_mem }

@[simp, norm_cast] theorem coe_sInf (S : Set (BoundedSublattice L)) :
    ((sInf S : BoundedSublattice L) : Set L) = ⋂ T ∈ S, (T : Set L) := rfl

@[simp, grind =] theorem mem_sInf {S : Set (BoundedSublattice L)} {x : L} :
    x ∈ sInf S ↔ ∀ T ∈ S, x ∈ T := Set.mem_iInter₂

@[simp, norm_cast] theorem coe_iInf {ι : Sort*} (f : ι → BoundedSublattice L) :
    ((⨅ i, f i : BoundedSublattice L) : Set L) = ⋂ i, (f i : Set L) := by simp [iInf]

@[simp, grind =] theorem mem_iInf {ι : Sort*} {f : ι → BoundedSublattice L} {x : L} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl

/-- Complete lattice structure on `BoundedSublattice L` ordered by set inclusion. -/
instance instCompleteLattice : CompleteLattice (BoundedSublattice L) where
  bot := ⊥
  bot_le S := by rintro x (rfl | rfl); exacts [S.bot_mem, S.top_mem]
  top := ⊤
  le_top _ _ _ := trivial
  inf := (· ⊓ ·)
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf (BoundedSublattice L)
      fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

/-- Default inhabited instance on `BoundedSublattice L` given by `⊥`. -/
instance instInhabited : Inhabited (BoundedSublattice L) := ⟨⊥⟩

/-- Every `BoundedSublattice` is closed under `Finset.inf`. -/
theorem finset_inf_mem {ι : Type*} (S : BoundedSublattice L) (t : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ t, f i ∈ S) : t.inf f ∈ S := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.inf_empty] using S.top_mem
  | insert a s _ ih =>
    rw [Finset.inf_insert]
    exact S.inf_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every `BoundedSublattice` is closed under `Finset.sup`. -/
theorem finset_sup_mem {ι : Type*} (S : BoundedSublattice L) (t : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ t, f i ∈ S) : t.sup f ∈ S := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using S.bot_mem
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    exact S.sup_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The smallest `BoundedSublattice L` containing a subset `s : Set L`. -/
def closure (s : Set L) : BoundedSublattice L := sInf {S : BoundedSublattice L | s ⊆ S}

/-- Unfolding equation for `BoundedSublattice.closure`. -/
theorem closure_def (s : Set L) : closure s = sInf {S : BoundedSublattice L | s ⊆ S} := rfl

@[simp, grind =] theorem mem_closure_iff {s : Set L} {x : L} :
    x ∈ closure s ↔ ∀ S : BoundedSublattice L, s ⊆ S → x ∈ S := mem_sInf

/-- Every subset `s` is contained in `BoundedSublattice.closure s`. -/
theorem subset_closure (s : Set L) : s ⊆ closure s :=
  fun _ hx ↦ mem_closure_iff.mpr fun _ hS ↦ hS hx

/-- `BoundedSublattice.closure s` is the least bounded sublattice containing `s`. -/
@[simp, grind =] theorem closure_le {s : Set L} {S : BoundedSublattice L} :
    closure s ≤ S ↔ s ⊆ S := ⟨(subset_closure s).trans, fun h ↦ sInf_le h⟩

/-- Monotonicity of `BoundedSublattice.closure`. -/
@[gcongr] theorem closure_mono ⦃s t : Set L⦄ (h : s ⊆ t) : closure s ≤ closure t :=
  closure_le.mpr (h.trans (subset_closure t))

@[simp] theorem closure_coe (S : BoundedSublattice L) : closure (S : Set L) = S :=
  le_antisymm (closure_le.mpr Set.Subset.rfl) fun _ hx ↦ subset_closure (S : Set L) hx

@[simp] theorem closure_empty : closure (∅ : Set L) = ⊥ :=
  le_antisymm (closure_le.mpr (Set.empty_subset _)) bot_le

/-- Galois insertion between `BoundedSublattice.closure` and coercion to `Set L`. -/
def gi : GaloisInsertion (closure (L := L)) (↑) :=
  GaloisInsertion.monotoneIntro (fun _ _ h ↦ h) closure_mono subset_closure closure_coe
end CompleteLattice

section DistribClosure
variable {D : Type*} [DistribLattice D] [BoundedOrder D]

private lemma sup_finset_inf {ι : Type*} (a : D) (t : Finset ι) (f : ι → D) :
    a ⊔ t.inf f = t.inf fun i ↦ a ⊔ f i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.inf_insert, Finset.inf_insert, sup_inf_left, ih]

private lemma finset_inf_sup {ι : Type*} (t : Finset ι) (f : ι → D) (b : D) :
    t.inf f ⊔ b = t.inf fun i ↦ f i ⊔ b := by
  simpa only [sup_comm _ b] using sup_finset_inf b t f

/-- In a bounded distributive lattice `D`, if `s : Set D` contains `⊥` and is closed under binary
joins (`SupClosed s`), then `BoundedSublattice.closure s` consists precisely of finite infima of
elements of `s`. -/
theorem mem_closure_iff_exists_finset_inf {s : Set D}
    (hbot : (⊥ : D) ∈ s) (hsup : SupClosed s) {x : D} :
    x ∈ closure s ↔ ∃ F : Finset D, (F : Set D) ⊆ s ∧ F.inf id = x := by
  classical
  let M : BoundedSublattice D :=
    { carrier := {y : D | ∃ F : Finset D, (F : Set D) ⊆ s ∧ F.inf id = y}
      supClosed' := by
        rintro y₁ ⟨F₁, hF₁, rfl⟩ y₂ ⟨F₂, hF₂, rfl⟩
        refine ⟨F₁.biUnion fun a ↦ F₂.image (a ⊔ ·), ?_, ?_⟩
        · intro z hz
          rcases Finset.mem_biUnion.mp hz with ⟨a, ha, hza⟩
          rcases Finset.mem_image.mp hza with ⟨b, hb, rfl⟩
          exact hsup (hF₁ ha) (hF₂ hb)
        · rw [Finset.inf_biUnion, finset_inf_sup]
          refine Finset.inf_congr rfl fun a _ ↦ ?_
          rw [Finset.inf_image, sup_finset_inf]; rfl
      infClosed' := by
        rintro y₁ ⟨F₁, hF₁, rfl⟩ y₂ ⟨F₂, hF₂, rfl⟩
        refine ⟨F₁ ∪ F₂, ?_, Finset.inf_union⟩
        rw [Finset.coe_union]; exact Set.union_subset hF₁ hF₂
      bot_mem' := ⟨{⊥}, by simpa using hbot, Finset.inf_singleton⟩
      top_mem' := ⟨∅, by simp, Finset.inf_empty⟩ }
  have hsM : s ⊆ M := fun a ha ↦ ⟨{a}, by simpa using ha, Finset.inf_singleton⟩
  refine ⟨fun hx ↦ (closure_le.mpr hsM) hx, ?_⟩
  rintro ⟨F, hF, rfl⟩
  exact (closure s).finset_inf_mem F id fun a ha ↦ subset_closure s (hF ha)

/-- Elimination form of `BoundedSublattice.mem_closure_iff_exists_finset_inf`: every element of
`BoundedSublattice.closure s` for a `⊥`-containing join-closed subset `s` of a bounded distributive
lattice is the `Finset.inf` of a finite subset of `s`. -/
theorem exists_finset_subset_inf_eq_of_mem_closure {s : Set D}
    (hbot : (⊥ : D) ∈ s) (hsup : SupClosed s) {x : D} (hx : x ∈ closure s) :
    ∃ F : Finset D, (F : Set D) ⊆ s ∧ F.inf id = x :=
  (mem_closure_iff_exists_finset_inf hbot hsup).mp hx
end DistribClosure
end BoundedSublattice

/-! ### Subfit-preserving extensions and the distributive lattice envelope -/

namespace Order

open PaperLib.Order (IsJoinSubfit isJoinSubfit_iff_exists_sup_eq_top_and_lt_top)

section SubfitExtension
/-- Join-subfitness invariance along a `(⊔, ⊥, ⊤)`-preserving order-embedding `e : A ↪o B` of
bounded join-semilattices satisfying:
- `(ha)` every `b : B` has a finite subset `F : Finset A` with
  `e a ⊔ b = ⨅ x ∈ F, e (a ⊔ x)` for all `a : A`;
- `(hb)` `e` preserves greatest lower bounds of finite admissible subsets of `A`. -/
theorem isJoinSubfit_iff_of_orderEmbedding
    {A B : Type*} [SemilatticeSup A] [BoundedOrder A] [SemilatticeSup B] [BoundedOrder B]
    (e : A ↪o B) (hbot : e ⊥ = ⊥) (htop : e ⊤ = ⊤)
    (hsup : ∀ x y : A, e (x ⊔ y) = e x ⊔ e y)
    (ha : ∀ b : B, ∃ F : Finset A, ∀ a : A,
      IsGLB ((fun x ↦ e (a ⊔ x)) '' (F : Set A)) (e a ⊔ b))
    (hb : ∀ (F : Finset A) (a : A),
      IsAdmissibleInf (F : Set A) a → IsGLB (e '' (F : Set A)) (e a)) :
    IsJoinSubfit A ↔ IsJoinSubfit B := by
  classical
  rw [isJoinSubfit_iff_exists_sup_eq_top_and_lt_top, isJoinSubfit_iff_exists_sup_eq_top_and_lt_top]
  refine ⟨fun hA u v huv ↦ ?_, fun hB u v huv ↦ ?_⟩
  · obtain ⟨F₀, hF₀⟩ := ha v
    have hF₀_bot : IsGLB (e '' (F₀ : Set A)) v := by
      have h0 := hF₀ ⊥; simp_rw [bot_sup_eq, hbot, bot_sup_eq] at h0; exact h0
    have hex_y₀ : ∃ y₀ ∈ F₀, ¬ u ≤ e y₀ := by
      by_contra! hall
      exact huv (hF₀_bot.2 (by rintro _ ⟨y, hy, rfl⟩; exact hall y hy))
    obtain ⟨y₀, hy₀F₀, huy₀⟩ := hex_y₀
    have hvy₀ : v ≤ e y₀ := hF₀_bot.1 ⟨y₀, hy₀F₀, rfl⟩
    obtain ⟨F, hF⟩ := ha u
    let F' : Finset A := F.image (· ⊔ y₀)
    have hnot_adm : ¬ ∀ c : A, IsGLB ((· ⊔ c) '' (F' : Set A)) (y₀ ⊔ c) := fun hall_c ↦ by
      have hglb₁ : IsGLB (e '' (F' : Set A)) (e y₀) :=
        hb F' y₀ (isAdmissibleInf_of_forall_isGLB_sup hall_c)
      have himg : e '' (F' : Set A) = (fun x ↦ e (y₀ ⊔ x)) '' (F : Set A) := by
        rw [Finset.coe_image, Set.image_image]; simp_rw [sup_comm _ y₀]
      rw [himg] at hglb₁
      exact huy₀ (sup_eq_left.mp ((hF y₀).unique hglb₁))
    push Not at hnot_adm
    obtain ⟨c, hc_not_glb⟩ := hnot_adm
    have hc_lb : y₀ ⊔ c ∈ lowerBounds ((· ⊔ c) '' (F' : Set A)) := by
      rintro _ ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨_, _, rfl⟩
      exact sup_le_sup_right le_sup_right c
    have hex_w₀ : ∃ w₀ ∈ lowerBounds ((· ⊔ c) '' (F' : Set A)), ¬ w₀ ≤ y₀ ⊔ c := by
      by_contra! hall_w; exact hc_not_glb ⟨hc_lb, hall_w⟩
    obtain ⟨w₀, hw₀_lb, hw₀_nle⟩ := hex_w₀
    obtain ⟨w₁, hw₀w₁, hcy₀w₁⟩ := hA hw₀_nle
    let a₁ : A := (y₀ ⊔ c) ⊔ w₁
    refine ⟨e a₁, ?_, ?_⟩
    · have ha₁_top : ∀ x ∈ F, e (a₁ ⊔ x) = ⊤ := fun x hx ↦ by
        have hw₀x : w₀ ≤ (x ⊔ y₀) ⊔ c :=
          hw₀_lb ⟨x ⊔ y₀, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx), rfl⟩
        have htop_le : (⊤ : A) ≤ a₁ ⊔ x := by
          calc (⊤ : A) = w₀ ⊔ w₁ := hw₀w₁.symm
            _ ≤ ((x ⊔ y₀) ⊔ c) ⊔ w₁ := sup_le_sup_right hw₀x w₁
            _ = ((y₀ ⊔ c) ⊔ w₁) ⊔ x := by ac_rfl
        rw [top_unique htop_le, htop]
      have htop_le : (⊤ : B) ≤ e a₁ ⊔ u :=
        (hF a₁).2 (by rintro _ ⟨x, hx, rfl⟩; exact (ha₁_top x hx).ge)
      exact sup_comm (e a₁) u ▸ top_unique htop_le
    · have hv_le : v ≤ e a₁ := hvy₀.trans (e.monotone (le_sup_left.trans le_sup_left))
      rw [sup_eq_right.mpr hv_le, ← htop, e.lt_iff_lt]; exact hcy₀w₁
  · obtain ⟨b, hub, hvb⟩ := hB fun hle ↦ huv (e.le_iff_le.mp hle)
    obtain ⟨F, hF⟩ := ha b
    have hex_x₀ : ∃ x₀ ∈ F, e (v ⊔ x₀) ≠ ⊤ := by
      by_contra! hall
      exact hvb.not_ge ((hF v).2 (by rintro _ ⟨x, hx, rfl⟩; exact (hall x hx).ge))
    obtain ⟨x₀, hx₀F, hvx₀⟩ := hex_x₀
    refine ⟨x₀, ?_, lt_top_iff_ne_top.mpr fun htop_eq ↦ hvx₀ (htop_eq ▸ htop)⟩
    have hb_le : b ≤ e x₀ := by
      have h0 : e ⊥ ⊔ b ≤ e (⊥ ⊔ x₀) := (hF ⊥).1 ⟨x₀, hx₀F, rfl⟩
      rwa [hbot, bot_sup_eq, bot_sup_eq] at h0
    have htop_le : (⊤ : B) ≤ e (u ⊔ x₀) := by
      calc (⊤ : B) = e u ⊔ b := hub.symm
        _ ≤ e u ⊔ e x₀ := sup_le_sup_left hb_le (e u)
        _ = e (u ⊔ x₀) := (hsup u x₀).symm
    exact e.injective ((top_unique htop_le).trans htop.symm)
end SubfitExtension

/-- The bounded sublattice `L(A) = ⟨η_A(A)⟩_{0,1}` of `Order.SupInjectiveHull A` generated by the
principal image of a join-semilattice `A`. -/
def distribEnvelopeSublattice (A : Type*) [SemilatticeSup A] :
    BoundedSublattice (SupInjectiveHull A) :=
  BoundedSublattice.closure (Set.range (SupInjectiveHull.eta A))

/-- Unfolding equation for `Order.distribEnvelopeSublattice`. -/
theorem distribEnvelopeSublattice_def (A : Type*) [SemilatticeSup A] :
    distribEnvelopeSublattice A =
      BoundedSublattice.closure (Set.range (SupInjectiveHull.eta A)) := rfl

/-- `Order.SupInjectiveHull.eta A x` belongs to `Order.distribEnvelopeSublattice A` for every
`x : A`. -/
@[simp] theorem eta_mem_distribEnvelopeSublattice {A : Type*} [SemilatticeSup A] (x : A) :
    SupInjectiveHull.eta A x ∈ distribEnvelopeSublattice A :=
  BoundedSublattice.subset_closure _ ⟨x, rfl⟩

/-- The *distributive lattice envelope* `L(A)` of a bounded join-semilattice `A`, realized as the
bounded sublattice of `Order.SupInjectiveHull A` generated by `Order.SupInjectiveHull.eta A`. -/
@[ext]
structure DistribEnvelope (A : Type*) [SemilatticeSup A] [BoundedOrder A] where
  /-- Underlying element of `Order.SupInjectiveHull A`. -/
  val : SupInjectiveHull A
  /-- Membership of `val` in `Order.distribEnvelopeSublattice A`. -/
  property : val ∈ distribEnvelopeSublattice A

section DistribEnvelopeAPI
variable {A : Type*} [SemilatticeSup A] [BoundedOrder A]

/-- Elements of `Order.distribEnvelopeSublattice A` are precisely finite infima in
`Order.SupInjectiveHull A` of images under `Order.SupInjectiveHull.eta A`. -/
theorem mem_distribEnvelopeSublattice_iff_exists_finset_inf {u : SupInjectiveHull A} :
    u ∈ distribEnvelopeSublattice A ↔
      ∃ F : Finset A, F.inf (SupInjectiveHull.eta A) = u := by
  classical
  have hbot : (⊥ : SupInjectiveHull A) ∈ Set.range (SupInjectiveHull.eta A) :=
    ⟨⊥, SupInjectiveHull.eta_bot⟩
  have hsup : SupClosed (Set.range (SupInjectiveHull.eta A)) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊔ y, SupInjectiveHull.eta_sup x y⟩
  rw [distribEnvelopeSublattice_def,
    BoundedSublattice.mem_closure_iff_exists_finset_inf hbot hsup]
  refine ⟨?_, ?_⟩
  · rintro ⟨G, hG, rfl⟩
    choose g hg using fun y : G ↦ hG y.property
    refine ⟨G.attach.image g, ?_⟩
    rw [Finset.inf_image]
    exact (Finset.inf_congr rfl fun y _ ↦ hg y).trans (Finset.inf_attach G id)
  · rintro ⟨F, rfl⟩
    refine ⟨F.image (SupInjectiveHull.eta A), ?_, ?_⟩
    · rw [Finset.coe_image]; exact Set.image_subset_range _ _
    · rw [Finset.inf_image]; rfl

namespace DistribEnvelope

/-- Bounded distributive lattice structure on `Order.DistribEnvelope A`. -/
instance instDistribLattice : DistribLattice (DistribEnvelope A) where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := DistribEnvelope.ext (le_antisymm h₁ h₂)
  sup a b := ⟨a.val ⊔ b.val, (distribEnvelopeSublattice A).sup_mem a.property b.property⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf a b := ⟨a.val ⊓ b.val, (distribEnvelopeSublattice A).inf_mem a.property b.property⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf a b c := le_sup_inf (x := a.val) (y := b.val) (z := c.val)

/-- Bounded order structure on `Order.DistribEnvelope A`. -/
instance instBoundedOrder : BoundedOrder (DistribEnvelope A) where
  bot := ⟨⊥, (distribEnvelopeSublattice A).bot_mem⟩
  bot_le _ := bot_le (α := SupInjectiveHull A)
  top := ⟨⊤, (distribEnvelopeSublattice A).top_mem⟩
  le_top _ := le_top (α := SupInjectiveHull A)

/-- Default inhabited instance on `Order.DistribEnvelope A` given by `⊥`. -/
instance instInhabited : Inhabited (DistribEnvelope A) := ⟨⊥⟩

@[simp, grind =] theorem val_le_val {a b : DistribEnvelope A} : a.val ≤ b.val ↔ a ≤ b := Iff.rfl

@[simp, grind =] theorem val_sup (a b : DistribEnvelope A) : (a ⊔ b).val = a.val ⊔ b.val := rfl

@[simp, grind =] theorem val_inf (a b : DistribEnvelope A) : (a ⊓ b).val = a.val ⊓ b.val := rfl

@[simp, grind =] theorem val_bot : (⊥ : DistribEnvelope A).val = ⊥ := rfl

@[simp, grind =] theorem val_top : (⊤ : DistribEnvelope A).val = ⊤ := rfl

variable (A) in
/-- Canonical order isomorphism between `Order.DistribEnvelope A` and
`↥(Order.distribEnvelopeSublattice A)`. -/
def subtypeOrderIso : DistribEnvelope A ≃o ↥(distribEnvelopeSublattice A) where
  toFun b := ⟨b.val, b.property⟩
  invFun b := ⟨b.val, b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Unfolding equation for `Order.DistribEnvelope.subtypeOrderIso`. -/
theorem subtypeOrderIso_def (b : DistribEnvelope A) :
    subtypeOrderIso A b = ⟨b.val, b.property⟩ := rfl

@[simp, grind =] theorem subtypeOrderIso_apply (b : DistribEnvelope A) :
    (subtypeOrderIso A b : SupInjectiveHull A) = b.val := rfl

@[simp, grind =] theorem subtypeOrderIso_symm_apply (b : ↥(distribEnvelopeSublattice A)) :
    ((subtypeOrderIso A).symm b).val = b.val := rfl

variable (A) in
/-- Canonical bounded-lattice inclusion of `Order.DistribEnvelope A` into
`Order.SupInjectiveHull A`. -/
def subtypeBoundedHom : BoundedLatticeHom (DistribEnvelope A) (SupInjectiveHull A) where
  toFun := val
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

/-- Unfolding equation for `Order.DistribEnvelope.subtypeBoundedHom`. -/
theorem subtypeBoundedHom_def (b : DistribEnvelope A) : subtypeBoundedHom A b = b.val := rfl

@[simp, grind =] theorem subtypeBoundedHom_apply (b : DistribEnvelope A) :
    subtypeBoundedHom A b = b.val := rfl

variable (A) in
/-- Canonical order-embedding `η_A : A ↪o Order.DistribEnvelope A`. -/
def eta : A ↪o DistribEnvelope A where
  toFun x := ⟨SupInjectiveHull.eta A x, eta_mem_distribEnvelopeSublattice x⟩
  inj' _ _ h := SupInjectiveHull.eta_injective (congr_arg val h)
  map_rel_iff' := SupInjectiveHull.eta_le_eta_iff

/-- Unfolding equation for `Order.DistribEnvelope.eta`. -/
theorem eta_def (x : A) :
    eta A x = ⟨SupInjectiveHull.eta A x, eta_mem_distribEnvelopeSublattice x⟩ := rfl

@[simp, grind =] theorem val_eta_apply (x : A) : (eta A x).val = SupInjectiveHull.eta A x := rfl

@[grind =] theorem eta_le_eta_iff {x y : A} : eta A x ≤ eta A y ↔ x ≤ y := (eta A).le_iff_le

/-- `Order.DistribEnvelope.eta A` is injective. -/
theorem eta_injective : Function.Injective (eta A) := (eta A).injective

/-- `Order.DistribEnvelope.eta A` preserves binary joins. -/
@[simp, grind =] theorem eta_sup (x y : A) : eta A (x ⊔ y) = eta A x ⊔ eta A y :=
  DistribEnvelope.ext (SupInjectiveHull.eta_sup x y)

/-- `Order.DistribEnvelope.eta A` preserves `⊥`. -/
@[simp, grind =] theorem eta_bot : eta A (⊥ : A) = ⊥ :=
  DistribEnvelope.ext SupInjectiveHull.eta_bot

/-- `Order.DistribEnvelope.eta A` preserves `⊤`. -/
@[simp, grind =] theorem eta_top : eta A (⊤ : A) = ⊤ :=
  DistribEnvelope.ext SupInjectiveHull.eta_top

/-- `Order.DistribEnvelope A` is nontrivial whenever `A` is nontrivial. -/
instance instNontrivial [Nontrivial A] : Nontrivial (DistribEnvelope A) :=
  eta_injective.nontrivial

variable (A) in
/-- `Order.DistribEnvelope.eta A` bundled as a `SupBotHom`. -/
def etaSupBotHom : SupBotHom A (DistribEnvelope A) where
  toFun := eta A
  map_sup' := eta_sup
  map_bot' := eta_bot

/-- Unfolding equation for `Order.DistribEnvelope.etaSupBotHom`. -/
theorem etaSupBotHom_def : (etaSupBotHom A : A → DistribEnvelope A) = eta A := rfl

@[simp, grind =] theorem etaSupBotHom_apply (x : A) : etaSupBotHom A x = eta A x := rfl

private lemma val_finset_inf {ι : Type*} (t : Finset ι) (f : ι → DistribEnvelope A) :
    (t.inf f).val = t.inf (fun i ↦ (f i).val) := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert _ _ _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact congr_arg₂ (· ⊓ ·) rfl ih

private lemma isGLB_image_finset_inf {L ι : Type*} [SemilatticeInf L] [OrderTop L]
    (t : Finset ι) (f : ι → L) : IsGLB (f '' (t : Set ι)) (t.inf f) :=
  ⟨by rintro _ ⟨_, hi, rfl⟩; exact Finset.inf_le hi,
    fun _ hz ↦ Finset.le_inf fun i hi ↦ hz ⟨i, hi, rfl⟩⟩

/-- Every element of `Order.DistribEnvelope A` is the `Finset.inf` of `eta A` over a finite subset
of `A`. -/
theorem exists_finset_inf_eta_eq (b : DistribEnvelope A) :
    ∃ F : Finset A, F.inf (eta A) = b := by
  obtain ⟨F, hF⟩ := mem_distribEnvelopeSublattice_iff_exists_finset_inf.mp b.property
  exact ⟨F, DistribEnvelope.ext ((val_finset_inf F (eta A)).trans hF)⟩

/-- Property (a) of subfit-preserving extensions for `Order.DistribEnvelope.eta A`: for every
`b : DistribEnvelope A` there exists `F : Finset A` such that `eta A a ⊔ b` is the greatest lower
bound of `(fun x ↦ eta A (a ⊔ x)) '' F` for all `a : A`. -/
theorem exists_finset_isGLB_eta_sup (b : DistribEnvelope A) :
    ∃ F : Finset A, ∀ a : A,
      IsGLB ((fun x ↦ eta A (a ⊔ x)) '' (F : Set A)) (eta A a ⊔ b) := by
  classical
  obtain ⟨F, rfl⟩ := exists_finset_inf_eta_eq b
  refine ⟨F, fun a ↦ ?_⟩
  have hdist : eta A a ⊔ F.inf (eta A) = F.inf (fun x ↦ eta A (a ⊔ x)) := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert _ _ _ ih => rw [Finset.inf_insert, Finset.inf_insert, sup_inf_left, ih, eta_sup]
  rw [hdist]
  exact isGLB_image_finset_inf F fun x ↦ eta A (a ⊔ x)

/-- Property (b) of subfit-preserving extensions for `Order.DistribEnvelope.eta A`: `eta A`
preserves every admissible infimum in `A`. -/
theorem isGLB_image_eta_of_isAdmissibleInf {S : Set A} {a : A}
    (h : IsAdmissibleInf S a) : IsGLB (eta A '' S) (eta A a) := by
  refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact (eta A).monotone (h.isGLB.1 hs), fun b hb ↦ ?_⟩
  rw [← val_le_val, val_eta_apply]
  refine (SupInjectiveHull.isGLB_image_eta_of_isAdmissibleInf h).2 ?_
  rintro _ ⟨s, hs, rfl⟩
  exact val_le_val.mpr (hb ⟨s, hs, rfl⟩)
end DistribEnvelope

/-- When `D` is already a bounded distributive lattice, `Order.DistribEnvelope.eta D` is surjective
and defines an `OrderIso` `D ≃o Order.DistribEnvelope D`. -/
noncomputable def DistribEnvelope.orderIsoOfDistribLattice
    (D : Type*) [DistribLattice D] [BoundedOrder D] : D ≃o DistribEnvelope D :=
  OrderIso.ofSurjective (DistribEnvelope.eta D) fun b ↦ by
    obtain ⟨F, rfl⟩ := DistribEnvelope.exists_finset_inf_eta_eq b
    refine ⟨F.inf id, ?_⟩
    have hglb_D : IsGLB (F : Set D) (F.inf id) := by
      simpa only [Set.image_id] using DistribEnvelope.isGLB_image_finset_inf F (id : D → D)
    have hadm : IsAdmissibleInf (F : Set D) (F.inf id) :=
      IsWeaklyDistribSup.isAdmissibleInf_of_finite_isGLB F.finite_toSet hglb_D
    exact (DistribEnvelope.isGLB_image_eta_of_isAdmissibleInf hadm).unique
      (DistribEnvelope.isGLB_image_finset_inf F (DistribEnvelope.eta D))

/-- A bounded join-semilattice `A` has a join-subfit distributive envelope
`Order.DistribEnvelope A` if and only if `A` is join-subfit. -/
@[simp, grind =] theorem isJoinSubfit_distribEnvelope_iff :
    IsJoinSubfit (DistribEnvelope A) ↔ IsJoinSubfit A :=
  (isJoinSubfit_iff_of_orderEmbedding (DistribEnvelope.eta A)
    DistribEnvelope.eta_bot DistribEnvelope.eta_top DistribEnvelope.eta_sup
    DistribEnvelope.exists_finset_isGLB_eta_sup
    fun _ _ h ↦ DistribEnvelope.isGLB_image_eta_of_isAdmissibleInf h).symm
end DistribEnvelopeAPI
end Order
