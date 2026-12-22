/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.SetTheory.Cardinal.Arithmetic
import PaperLib.Order.Domain.ChainComplete

/-!
# Continuous Well-Ordered Filtrations of Infinite Directed Preorders

This module proves that every infinite directed preorder `I` of cardinality `λ = #I` (`ℵ₀ ≤ #I`,
whether regular or singular) admits a continuous well-ordered filtration by nonempty directed
subsets of cardinalities strictly smaller than `#I`, indexed by the initial ordinal
`(#I).ord.ToType`, together with the finite directed greatest-element companion and finite
obstruction characterizing existence of such filtrations. All results are proved under standard
Lean axioms.

For `#I = ℵ₀`, stages are constructed inductively along a `ℕ`-enumeration so that every stage is
finite and possesses a greatest element, while limit continuity on `(#I).ord.ToType` (`ω`) holds
vacuously because no finite ordinal is a successor limit. For `ℵ₀ < #I`, we fix a global binary
upper-bound operation on `I`, close initial-ordinal segments of a bijection `(#I).ord.ToType ≃ I`
under `ω`-iterated pairwise upper bounds, and establish chain continuity and cardinality bounds
`#(I_k) ≤ max ℵ₀ #(Set.Iio k) < #I` uniformly for both regular and singular uncountable cardinals.

## Main definitions

- `PaperLib.Order.DirectedFiltration`: bundled continuous well-ordered filtration of a preorder `I`
  by nonempty directed subsets of cardinality `< #I`, with instances on `Idx` and `carrier k` and
  `OrderIso` pushforward (`PaperLib.Order.DirectedFiltration.mapOrderIso`).
- `PaperLib.Order.directedFiltration`, `PaperLib.Order.directedFiltrationIdxIso`: canonical
  initial-ordinal filtration of an infinite directed preorder `I` indexed by `(#I).ord.ToType`.
- `PaperLib.Order.natProdDirectedFiltration`, `PaperLib.Order.setNatDirectedFiltration`: canonical
  filtrations on `ℕ × ℕ` and `Set ℕ`.

## Main results

- `PaperLib.Order.exists_greatest_of_finite_directed`,
  `PaperLib.Order.exists_mem_le_of_finite_directedOn`: every finite nonempty directed preorder (or
  finite nonempty directed subset) admits a greatest element.
- `PaperLib.Order.DirectedFiltration.continuous_biUnion`,
  `PaperLib.Order.DirectedFiltration.exists_subset_of_finite`,
  `PaperLib.Order.DirectedFiltration.exists_finset_subset`,
  `PaperLib.Order.DirectedFiltration.infinite`,
  `PaperLib.Order.isEmpty_directedFiltration_of_finite`:
  bounded-union continuity, finite-subset absorption, and infinitude obstruction for directed
  filtrations.
- `PaperLib.Order.directedFiltration_stage_spec`, `PaperLib.Order.exists_directedFiltration`,
  `PaperLib.Order.nonempty_directedFiltration_iff`, `PaperLib.Order.exists_directed_filtration_ord`:
  stage specification and existence equivalence for continuous well-ordered directed filtrations
  across all infinite directed preorders.
- `PaperLib.Order.finite_carrier_natProdDirectedFiltration`,
  `PaperLib.Order.exists_directedFiltration_aleph_omega_prod_nat`,
  `PaperLib.Order.exists_greatest_fin3_prod`: countable, singular-cardinal (`ℵ_ω`), and finite
  sharpness results.

## References

- J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, London Mathematical
  Society Lecture Note Series, vol. 189, Cambridge University Press, Cambridge, 1994, §1.A,
  Lemma 1.6. ISBN 0-521-42261-2, doi:10.1017/cbo9780511600579, MR1294136.
- T. Jech, *Set Theory*, 3rd millennium ed., Springer Monographs in Mathematics, Springer-Verlag,
  Berlin, 2003. ISBN 978-3-540-44085-7, doi:10.1007/3-540-44761-x.
* Jiri Adamek, Miroslav Husek, Jiri Rosicky, Walter Tholen, *Smallness in Topology*,
  arXiv:2302.00050 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u

open Set Cardinal
open Order (IsSuccLimit)

namespace PaperLib.Order

/-! ### Finite Directed Preorders and Subsets -/

/-- Every finite nonempty directed preorder possesses a greatest element. -/
theorem exists_greatest_of_finite_directed {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    [Nonempty I] [Finite I] : ∃ m : I, ∀ i : I, i ≤ m := by
  cases nonempty_fintype I
  obtain ⟨m, hm⟩ := Finset.exists_le (Finset.univ : Finset I)
  exact ⟨m, fun i ↦ hm i (Finset.mem_univ i)⟩

/-- Every finite nonempty directed subset of a preorder contains an element above all its
members. -/
theorem exists_mem_le_of_finite_directedOn {I : Type u} [Preorder I] {S : Set I}
    (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) (hfin : S.Finite) :
    ∃ m ∈ S, ∀ x ∈ S, x ≤ m := by
  have : Nonempty S := hne.to_subtype
  have : IsDirected S (· ≤ ·) := directedOn_iff_isDirectedOrder.mp hdir
  have : Finite S := hfin.to_subtype
  obtain ⟨⟨m, hmS⟩, hm⟩ := exists_greatest_of_finite_directed (I := S)
  exact ⟨m, hmS, fun x hx ↦ hm ⟨x, hx⟩⟩

/-! ### Bundled Continuous Well-Ordered Directed Filtrations -/

/-- A continuous well-ordered filtration of a preorder `I` by nonempty directed subsets of
cardinalities strictly smaller than `#I`. -/
structure DirectedFiltration (I : Type u) [Preorder I] where
  /-- Well-ordered index type of the filtration. -/
  Idx : Type u
  /-- Linear order structure on `Idx`. -/
  instLinearOrder : LinearOrder Idx := by infer_instance
  /-- Well-foundedness of `<` on `Idx`. -/
  instWellFoundedLT : WellFoundedLT Idx := by infer_instance
  /-- Nonemptiness of `Idx`. -/
  instNonempty : Nonempty Idx := by infer_instance
  /-- Absence of a greatest element in `Idx`. -/
  instNoMaxOrder : NoMaxOrder Idx := by infer_instance
  /-- Family of stage subsets indexed by `Idx`. -/
  carrier : Idx → Set I
  /-- Every stage of the filtration is nonempty. -/
  nonempty : ∀ k, (carrier k).Nonempty
  /-- Every stage of the filtration is directed under `(· ≤ ·)`. -/
  directedOn : ∀ k, DirectedOn (· ≤ ·) (carrier k)
  /-- Stage subsets grow monotonically along `Idx`. -/
  monotone : Monotone carrier
  /-- Chain continuity at successor limits: when `k` is a successor limit in `Idx`, `carrier k`
  equals the union of all strictly earlier stages. -/
  continuous : ∀ k, IsSuccLimit k → carrier k = ⋃ j : {j : Idx // j < k}, carrier j.val
  /-- The union of all stages exhausts `I`. -/
  iUnion_eq_univ : (⋃ k, carrier k) = Set.univ
  /-- Every stage has cardinality strictly less than `#I`. -/
  card_lt : ∀ k, #(carrier k) < #I

attribute [instance] DirectedFiltration.instLinearOrder DirectedFiltration.instWellFoundedLT
  DirectedFiltration.instNonempty DirectedFiltration.instNoMaxOrder
attribute [simp] DirectedFiltration.iUnion_eq_univ

section DirectedFiltrationAPI

variable {I : Type u} [Preorder I]

/-- The index type of a `DirectedFiltration` is infinite because it is nonempty and has no maximum
element. -/
instance DirectedFiltration.instInfiniteIdx (F : DirectedFiltration I) : Infinite F.Idx :=
  Set.infinite_univ_iff.mp <| Set.infinite_of_forall_exists_gt fun a ↦
    let ⟨b, hab⟩ := exists_gt a; ⟨b, Set.mem_univ b, hab⟩

/-- Every stage `F.carrier k` of a `DirectedFiltration` is nonempty as a subtype. -/
instance DirectedFiltration.instNonemptyCarrier (F : DirectedFiltration I) (k : F.Idx) :
    Nonempty (F.carrier k) :=
  (F.nonempty k).to_subtype

/-- Every stage `F.carrier k` of a `DirectedFiltration` is directed under `(· ≤ ·)`. -/
instance DirectedFiltration.instIsDirectedCarrier (F : DirectedFiltration I) (k : F.Idx) :
    IsDirected (F.carrier k) (· ≤ ·) :=
  directedOn_iff_isDirectedOrder.mp (F.directedOn k)

/-- Monotonicity of `F.carrier` at a pair of comparable indices. -/
@[gcongr]
theorem DirectedFiltration.subset_of_le (F : DirectedFiltration I) {j k : F.Idx} (hjk : j ≤ k) :
    F.carrier j ⊆ F.carrier k :=
  F.monotone hjk

/-- Membership persistence along `j ≤ k` in a `DirectedFiltration`. -/
theorem DirectedFiltration.mem_of_le (F : DirectedFiltration I) {j k : F.Idx} (hjk : j ≤ k)
    {x : I} (hx : x ∈ F.carrier j) : x ∈ F.carrier k :=
  F.monotone hjk hx

/-- Every element of `I` belongs to `⋃ k, F.carrier k`. -/
theorem DirectedFiltration.mem_iUnion (F : DirectedFiltration I) (x : I) :
    x ∈ ⋃ k, F.carrier k := by
  rw [F.iUnion_eq_univ]; exact Set.mem_univ x

/-- Every element of `I` belongs to some stage `F.carrier k` of `F`. -/
@[simp]
theorem DirectedFiltration.exists_mem_carrier (F : DirectedFiltration I) (x : I) :
    ∃ k : F.Idx, x ∈ F.carrier k :=
  Set.mem_iUnion.mp (F.mem_iUnion x)

/-- Bounded-union formulation of limit continuity for a `DirectedFiltration`. -/
theorem DirectedFiltration.continuous_biUnion (F : DirectedFiltration I) {k : F.Idx}
    (hk : IsSuccLimit k) : F.carrier k = ⋃ j < k, F.carrier j := by
  rw [F.continuous k hk]; ext x; simp

/-- At any successor-limit index `k`, membership in `F.carrier k` is equivalent to membership in
an earlier stage `F.carrier j` with `j < k`. -/
theorem DirectedFiltration.mem_carrier_iff_of_isSuccLimit (F : DirectedFiltration I) {k : F.Idx}
    (hk : IsSuccLimit k) {x : I} : x ∈ F.carrier k ↔ ∃ j < k, x ∈ F.carrier j := by
  rw [F.continuous_biUnion hk]; simp

/-- Every finite subset of `I` is contained in a single stage `F.carrier k` of `F`. -/
theorem DirectedFiltration.exists_subset_of_finite (F : DirectedFiltration I) {s : Set I}
    (hs : s.Finite) : ∃ k : F.Idx, s ⊆ F.carrier k := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨F.instNonempty.some, Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨k₁, ha⟩ := F.exists_mem_carrier a
    obtain ⟨k₂, hs⟩ := ih
    exact ⟨max k₁ k₂, Set.insert_subset (F.mem_of_le (le_max_left k₁ k₂) ha)
      (hs.trans (F.subset_of_le (le_max_right k₁ k₂)))⟩

/-- Every `Finset` in `I` is contained in a single stage `F.carrier k` of `F`. -/
theorem DirectedFiltration.exists_finset_subset (F : DirectedFiltration I) (s : Finset I) :
    ∃ k : F.Idx, (↑s : Set I) ⊆ F.carrier k :=
  F.exists_subset_of_finite s.finite_toSet

/-- Any preorder admitting a `DirectedFiltration` is necessarily infinite. -/
theorem DirectedFiltration.infinite (F : DirectedFiltration I) : Infinite I := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  obtain ⟨k, hk⟩ := F.exists_subset_of_finite Set.finite_univ
  have hcard : #(F.carrier k) = #I := by simp [Set.eq_univ_of_univ_subset hk]
  exact (F.card_lt k).ne hcard

variable (I) in
/-- No finite preorder admits a `DirectedFiltration`. -/
theorem isEmpty_directedFiltration_of_finite [Finite I] : IsEmpty (DirectedFiltration I) :=
  ⟨fun F ↦ by have := F.infinite; exact not_finite I⟩

/-- Push forward a `DirectedFiltration` along an order isomorphism `I ≃o J`. -/
@[expose]
def DirectedFiltration.mapOrderIso (F : DirectedFiltration I) {J : Type u} [Preorder J]
    (e : I ≃o J) : DirectedFiltration J where
  Idx := F.Idx
  carrier k := e '' F.carrier k
  nonempty k := (F.nonempty k).image e
  directedOn k := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hxz, hyz⟩ := F.directedOn k x hx y hy
    exact ⟨e z, ⟨z, hz, rfl⟩, e.monotone hxz, e.monotone hyz⟩
  monotone _ _ hjk := Set.image_mono (F.monotone hjk)
  continuous k hk := by rw [F.continuous k hk, Set.image_iUnion]
  iUnion_eq_univ := by
    rw [← Set.image_iUnion, F.iUnion_eq_univ]
    exact Set.image_univ_of_surjective e.surjective
  card_lt k := by
    rw [Cardinal.mk_image_eq_of_injOn e (F.carrier k) e.injective.injOn,
      ← Cardinal.mk_congr e.toEquiv]
    exact F.card_lt k

/-- Pushing a `DirectedFiltration` along an order isomorphism preserves its index type. -/
@[simp]
theorem DirectedFiltration.mapOrderIso_idx (F : DirectedFiltration I) {J : Type u} [Preorder J]
    (e : I ≃o J) : (F.mapOrderIso e).Idx = F.Idx := rfl

/-- Stage carrier of `F.mapOrderIso e` at index `k`. -/
@[simp]
theorem DirectedFiltration.mapOrderIso_carrier (F : DirectedFiltration I) {J : Type u}
    [Preorder J] (e : I ≃o J) (k : F.Idx) : (F.mapOrderIso e).carrier k = e '' F.carrier k := rfl

end DirectedFiltrationAPI

/-! ### Internal Construction Helpers -/

section Construction

private lemma orderIso_isSuccLimit {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {a : α} (ha : IsSuccLimit a) : IsSuccLimit (e a) where
  not_isMin hmin := ha.not_isMin fun x hx ↦ e.le_iff_le.mp (hmin (e.monotone hx))
  isSuccPrelimit b hcov := ha.isSuccPrelimit (e.symm b)
    ⟨e.lt_iff_lt.mp (by simpa using hcov.lt),
      fun c hcb hca ↦ hcov.2 (by simpa using e.lt_iff_lt.mpr hcb) (e.lt_iff_lt.mpr hca)⟩

private lemma isSuccLimit_ordVal_of_isSuccLimit {o : Ordinal.{u}} {k : o.ToType}
    (hk : IsSuccLimit k) : IsSuccLimit (Ordinal.ToType.mk.symm k).val :=
  (orderIso_isSuccLimit Ordinal.ToType.mk.symm hk).subtypeVal (IsLowerSet.Iio _)

private noncomputable def ordZero {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : κ.ord.ToType :=
  Ordinal.ToType.mk ⟨0, by
    rw [Set.mem_Iio, Cardinal.lt_ord, Ordinal.card_zero]
    exact Cardinal.aleph0_pos.trans_le hκ⟩

private lemma ordZero_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (x : κ.ord.ToType) :
    ordZero hκ ≤ x := by
  rw [← Ordinal.ToType.mk.symm.le_iff_le, ← Subtype.coe_le_coe]; simp [ordZero]

private lemma nonempty_ord_toType_of_aleph0_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    Nonempty κ.ord.ToType := ⟨ordZero hκ⟩

/-! #### Case 1: Countable Infinite Preorders (`#I = ℵ₀`) -/

private def natChainTop {I : Type u} (e : ℕ → I) (ub : I → I → I) : ℕ → I
  | 0 => e 0
  | n + 1 => ub (natChainTop e ub n) (e (n + 1))

private def natChainSet {I : Type u} (e : ℕ → I) (ub : I → I → I) : ℕ → Set I
  | 0 => {e 0}
  | n + 1 => insert (natChainTop e ub (n + 1)) (insert (e (n + 1)) (natChainSet e ub n))

private lemma natChainTop_mem {I : Type u} (e : ℕ → I) (ub : I → I → I) :
    ∀ n, natChainTop e ub n ∈ natChainSet e ub n
  | 0 => Set.mem_singleton _
  | _ + 1 => Set.mem_insert _ _

private lemma natChainSet_apply_mem {I : Type u} (e : ℕ → I) (ub : I → I → I) :
    ∀ n, e n ∈ natChainSet e ub n
  | 0 => Set.mem_singleton _
  | _ + 1 => Set.mem_insert_of_mem _ (Set.mem_insert _ _)

private lemma natChainSet_le_top {I : Type u} [Preorder I] (e : ℕ → I) (ub : I → I → I)
    (hub₁ : ∀ x y, x ≤ ub x y) (hub₂ : ∀ x y, y ≤ ub x y) :
    ∀ n, ∀ x ∈ natChainSet e ub n, x ≤ natChainTop e ub n
  | 0, _, hx => (Set.mem_singleton_iff.mp hx).le
  | n + 1, x, hx => by
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact le_rfl
    · rcases Set.mem_insert_iff.mp hx' with rfl | hxn
      · exact hub₂ (natChainTop e ub n) (e (n + 1))
      · exact (natChainSet_le_top e ub hub₁ hub₂ n x hxn).trans
          (hub₁ (natChainTop e ub n) (e (n + 1)))

private lemma natChainSet_finite {I : Type u} (e : ℕ → I) (ub : I → I → I) :
    ∀ n, (natChainSet e ub n).Finite
  | 0 => Set.finite_singleton _
  | n + 1 => ((natChainSet_finite e ub n).insert _).insert _

private lemma ordVal_lt_omega0 {I : Type u} (hcard : #I = ℵ₀) (k : (#I).ord.ToType) :
    (Ordinal.ToType.mk.symm k).val < Ordinal.omega0 :=
  ((Ordinal.ToType.mk.symm k).property : (Ordinal.ToType.mk.symm k).val < (#I).ord).trans_eq
    (by rw [hcard, Cardinal.ord_aleph0])

private noncomputable def ordIdxToNat {I : Type u} (hcard : #I = ℵ₀) (k : (#I).ord.ToType) : ℕ :=
  (Ordinal.lt_omega0.mp (ordVal_lt_omega0 hcard k)).choose

private lemma natCast_ordIdxToNat {I : Type u} (hcard : #I = ℵ₀) (k : (#I).ord.ToType) :
    (ordIdxToNat hcard k : Ordinal.{u}) = (Ordinal.ToType.mk.symm k).val :=
  (Ordinal.lt_omega0.mp (ordVal_lt_omega0 hcard k)).choose_spec.symm

private lemma monotone_ordIdxToNat {I : Type u} (hcard : #I = ℵ₀) :
    Monotone (ordIdxToNat hcard) := fun j k hjk ↦ by
  have hle : (Ordinal.ToType.mk.symm j).val ≤ (Ordinal.ToType.mk.symm k).val :=
    Ordinal.ToType.mk.symm.monotone hjk
  rwa [← natCast_ordIdxToNat hcard j, ← natCast_ordIdxToNat hcard k, Nat.cast_le] at hle

private lemma surjective_ordIdxToNat {I : Type u} (hcard : #I = ℵ₀) :
    Function.Surjective (ordIdxToNat hcard) := fun n ↦ by
  have hn : (n : Ordinal.{u}) < (#I).ord := by
    rw [hcard, Cardinal.ord_aleph0]; exact Ordinal.natCast_lt_omega0 n
  refine ⟨Ordinal.ToType.mk ⟨n, hn⟩, Nat.cast_injective (R := Ordinal.{u}) ?_⟩
  rw [natCast_ordIdxToNat hcard]; simp

private noncomputable def countableCarrier {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    [Infinite I] (hcard : #I = ℵ₀) : (#I).ord.ToType → Set I :=
  have : Countable I := Cardinal.mk_le_aleph0_iff.mp hcard.le
  fun k ↦ natChainSet (exists_surjective_nat I).choose
    (fun x y ↦ (exists_ge_ge x y).choose) (ordIdxToNat hcard k)

private lemma countableCarrier_props {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    [Infinite I] (hcard : #I = ℵ₀) :
    (∀ k, (countableCarrier hcard k).Nonempty) ∧
    (∀ k, DirectedOn (· ≤ ·) (countableCarrier hcard k)) ∧
    Monotone (countableCarrier hcard) ∧
    (∀ k, IsSuccLimit k → countableCarrier hcard k =
      ⋃ j : {j : (#I).ord.ToType // j < k}, countableCarrier hcard j.val) ∧
    (⋃ k, countableCarrier hcard k) = Set.univ ∧
    (∀ k, #(countableCarrier hcard k) < #I) := by
  have : Countable I := Cardinal.mk_le_aleph0_iff.mp hcard.le
  let e : ℕ → I := (exists_surjective_nat I).choose
  have he : Function.Surjective e := (exists_surjective_nat I).choose_spec
  let ub : I → I → I := fun x y ↦ (exists_ge_ge x y).choose
  have hub₁ : ∀ x y, x ≤ ub x y := fun x y ↦ (exists_ge_ge x y).choose_spec.1
  have hub₂ : ∀ x y, y ≤ ub x y := fun x y ↦ (exists_ge_ge x y).choose_spec.2
  have hc : ∀ k, countableCarrier hcard k = natChainSet e ub (ordIdxToNat hcard k) := fun _ ↦ rfl
  refine ⟨fun k ↦ ⟨_, natChainTop_mem e ub _⟩, fun k x hx y hy ↦ ?_, fun j k hjk ↦ ?_,
    fun k hk ↦ ?_, ?_, fun k ↦ ?_⟩
  · exact ⟨natChainTop e ub _, natChainTop_mem e ub _,
      natChainSet_le_top e ub hub₁ hub₂ _ x hx, natChainSet_le_top e ub hub₁ hub₂ _ y hy⟩
  · exact monotone_nat_of_le_succ (fun _ _ hx ↦ Or.inr (Or.inr hx))
      (monotone_ordIdxToNat hcard hjk)
  · have hlim := isSuccLimit_ordVal_of_isSuccLimit hk
    exact False.elim <| (ordVal_lt_omega0 hcard k).not_ge <|
      Ordinal.omega0_le.mpr fun n ↦ (Ordinal.natCast_lt_of_isSuccLimit hlim n).le
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, rfl⟩ := he x
    obtain ⟨k, hk⟩ := surjective_ordIdxToNat hcard n
    exact ⟨k, by rw [hc, hk]; exact natChainSet_apply_mem e ub n⟩
  · rw [hc, hcard, mk_set_lt_aleph0_iff]; exact natChainSet_finite e ub _

/-! #### Case 2: Uncountable Directed Preorders (`ℵ₀ < #I`) -/

private def closureStage {I : Type u} (u : I × I → I) (A : Set I) : ℕ → Set I
  | 0 => A
  | n + 1 => closureStage u A n ∪ u '' (closureStage u A n ×ˢ closureStage u A n)

private def directedClosure {I : Type u} (u : I × I → I) (A : Set I) : Set I :=
  ⋃ n : ℕ, closureStage u A n

private lemma subset_directedClosure {I : Type u} (u : I × I → I) (A : Set I) :
    A ⊆ directedClosure u A := fun _ hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩

private lemma closureStage_mono_set {I : Type u} (u : I × I → I) {A₁ A₂ : Set I}
    (h : A₁ ⊆ A₂) : ∀ n, closureStage u A₁ n ⊆ closureStage u A₂ n
  | 0 => h
  | n + 1 =>
    have ih := closureStage_mono_set u h n
    Set.union_subset_union ih (Set.image_mono (Set.prod_mono ih ih))

private lemma directedOn_directedClosure {I : Type u} [Preorder I] (u : I × I → I)
    (hu₁ : ∀ p : I × I, p.1 ≤ u p) (hu₂ : ∀ p : I × I, p.2 ≤ u p) (A : Set I) :
    DirectedOn (· ≤ ·) (directedClosure u A) := by
  have hmono : Monotone (closureStage u A) := monotone_nat_of_le_succ fun _ _ hx ↦ Or.inl hx
  intro x hx y hy
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
  refine ⟨u (x, y), Set.mem_iUnion.mpr ⟨max m n + 1, Or.inr ⟨(x, y),
    ⟨hmono (le_max_left m n) hm, hmono (le_max_right m n) hn⟩, rfl⟩⟩, hu₁ (x, y), hu₂ (x, y)⟩

private lemma card_directedClosure_le {I : Type u} (u : I × I → I) (A : Set I) :
    #(directedClosure u A) ≤ max ℵ₀ #A := by
  let μ : Cardinal.{u} := max ℵ₀ #A
  have hμ_inf : ℵ₀ ≤ μ := le_max_left _ _
  have hstage : ∀ n, #(closureStage u A n) ≤ μ := fun n ↦ by
    induction n with
    | zero => exact le_max_right _ _
    | succ n ih =>
      have hprod : #(closureStage u A n ×ˢ closureStage u A n) =
          #(closureStage u A n) * #(closureStage u A n) := by
        rw [Cardinal.mk_congr (Equiv.Set.prod _ _), Cardinal.mk_prod, Cardinal.lift_id]
      calc #(closureStage u A (n + 1))
          ≤ #(closureStage u A n) + #(u '' (closureStage u A n ×ˢ closureStage u A n)) :=
            Cardinal.mk_union_le _ _
        _ ≤ #(closureStage u A n) + #(closureStage u A n ×ˢ closureStage u A n) :=
            add_le_add le_rfl Cardinal.mk_image_le
        _ = #(closureStage u A n) + #(closureStage u A n) * #(closureStage u A n) := by rw [hprod]
        _ ≤ μ + μ * μ := add_le_add ih (mul_le_mul' ih ih)
        _ = μ := by rw [Cardinal.mul_eq_self hμ_inf, Cardinal.add_eq_self hμ_inf]
  calc #(directedClosure u A)
      ≤ Cardinal.sum (fun n : ℕ ↦ #(closureStage u A n)) := by
        simpa [directedClosure] using Cardinal.mk_iUnion_le_sum_mk_lift (f := closureStage u A)
    _ ≤ Cardinal.sum (fun _ : ℕ ↦ μ) := Cardinal.sum_le_sum _ _ hstage
    _ = Cardinal.lift.{u, 0} #ℕ * Cardinal.lift.{0, u} μ := Cardinal.sum_const ℕ μ
    _ = ℵ₀ * μ := by simp
    _ = μ := Cardinal.mul_eq_right hμ_inf hμ_inf Cardinal.aleph0_ne_zero

private lemma closureStage_iUnion_of_monotone {I : Type u} {J : Type u} [LinearOrder J]
    [Nonempty J] (u : I × I → I) {B : J → Set I} (hB : Monotone B) :
    ∀ n, closureStage u (⋃ j : J, B j) n = ⋃ j : J, closureStage u (B j) n
  | 0 => rfl
  | n + 1 => by
    refine Subset.antisymm ?_ (Set.iUnion_subset fun j ↦
      closureStage_mono_set u (Set.subset_iUnion B j) (n + 1))
    intro z hz
    change z ∈ closureStage u (⋃ j : J, B j) n ∪
      u '' (closureStage u (⋃ j : J, B j) n ×ˢ closureStage u (⋃ j : J, B j) n) at hz
    rw [closureStage_iUnion_of_monotone u hB n] at hz
    rcases hz with hz | ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
      exact Set.mem_iUnion.mpr ⟨j, Or.inl hj⟩
    · obtain ⟨j₁, hj₁⟩ := Set.mem_iUnion.mp hx
      obtain ⟨j₂, hj₂⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨max j₁ j₂, Or.inr ⟨(x, y),
        ⟨closureStage_mono_set u (hB (le_max_left j₁ j₂)) n hj₁,
          closureStage_mono_set u (hB (le_max_right j₁ j₂)) n hj₂⟩, rfl⟩⟩

private noncomputable def baseIdxSet {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (k : κ.ord.ToType) : Set κ.ord.ToType :=
  insert (ordZero hκ) (Set.Iio k)

private lemma baseIdxSet_continuous {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {k : κ.ord.ToType}
    (hk : IsSuccLimit k) :
    baseIdxSet hκ k = ⋃ j : {j : κ.ord.ToType // j < k}, baseIdxSet hκ j.val := by
  refine Subset.antisymm ?_ (Set.iUnion_subset fun j ↦
    Set.insert_subset_insert (Set.Iio_subset_Iio j.property.le))
  have hz₀_min : IsMin (ordZero hκ) := fun x _ ↦ ordZero_le hκ x
  have hz₀_lt : ordZero hκ < k :=
    lt_of_le_of_ne (ordZero_le hκ k) (fun h ↦ hk.not_isMin (h ▸ hz₀_min))
  rw [show baseIdxSet hκ k = Set.Iio k from Set.insert_eq_of_mem hz₀_lt]
  intro i hik
  obtain ⟨j, hij, hjk⟩ := hk.isSuccPrelimit.nonempty_Ioo_of_lt hik
  exact Set.mem_iUnion.mpr ⟨⟨j, hjk⟩, Set.mem_insert_of_mem _ hij⟩

private lemma card_baseIdxSet_lt {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (k : κ.ord.ToType) :
    #(baseIdxSet hκ.le k) < κ := by
  have hlt : #(Set.Iio k) < κ := Cardinal.card_Iio_ord_toType_lt k
  have hins : #(baseIdxSet hκ.le k) ≤ #(Set.Iio k) + 1 := Cardinal.mk_insert_le
  by_cases hfin : #(Set.Iio k) < ℵ₀
  · exact (hins.trans_lt (Cardinal.add_lt_aleph0_iff.mpr ⟨hfin, Cardinal.one_lt_aleph0⟩)).trans hκ
  · push Not at hfin
    rw [Cardinal.add_one_of_aleph0_le hfin] at hins
    exact hins.trans_lt hlt

private noncomputable def uncountableCarrier {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (hcard : ℵ₀ < #I) : (#I).ord.ToType → Set I :=
  have heq : #((#I).ord.ToType) = #I := by rw [Cardinal.mk_toType, Cardinal.card_ord]
  let e : (#I).ord.ToType ≃ I := (Cardinal.eq.mp heq).some
  fun k ↦ directedClosure (fun p ↦ (exists_ge_ge p.1 p.2).choose) (e '' baseIdxSet hcard.le k)

private lemma uncountableCarrier_props {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (hcard : ℵ₀ < #I) :
    (∀ k, (uncountableCarrier hcard k).Nonempty) ∧
    (∀ k, DirectedOn (· ≤ ·) (uncountableCarrier hcard k)) ∧
    Monotone (uncountableCarrier hcard) ∧
    (∀ k, IsSuccLimit k → uncountableCarrier hcard k =
      ⋃ j : {j : (#I).ord.ToType // j < k}, uncountableCarrier hcard j.val) ∧
    (⋃ k, uncountableCarrier hcard k) = Set.univ ∧
    (∀ k, #(uncountableCarrier hcard k) < #I) := by
  have heq : #((#I).ord.ToType) = #I := by rw [Cardinal.mk_toType, Cardinal.card_ord]
  let e : (#I).ord.ToType ≃ I := (Cardinal.eq.mp heq).some
  let u : I × I → I := fun p ↦ (exists_ge_ge p.1 p.2).choose
  have hu₁ : ∀ p : I × I, p.1 ≤ u p := fun p ↦ (exists_ge_ge p.1 p.2).choose_spec.1
  have hu₂ : ∀ p : I × I, p.2 ≤ u p := fun p ↦ (exists_ge_ge p.1 p.2).choose_spec.2
  have hc : ∀ k, uncountableCarrier hcard k =
      directedClosure u (e '' baseIdxSet hcard.le k) := fun _ ↦ rfl
  have : NoMaxOrder (#I).ord.ToType := Cardinal.noMaxOrder hcard.le
  refine ⟨fun k ↦ ((Set.insert_nonempty _ _).image e).mono (subset_directedClosure u _),
    fun k ↦ directedOn_directedClosure u hu₁ hu₂ _, fun j k hjk ↦
      Set.iUnion_mono fun n ↦ closureStage_mono_set u
        (Set.image_mono (Set.insert_subset_insert (Set.Iio_subset_Iio hjk))) n,
    fun k hk ↦ ?_, ?_, fun k ↦ ?_⟩
  · have : Nonempty {j : (#I).ord.ToType // j < k} := hk.nonempty_Iio.to_subtype
    have hmonoB : Monotone (fun j : {j : (#I).ord.ToType // j < k} ↦
        e '' baseIdxSet hcard.le j.val) :=
      fun _ _ h ↦ Set.image_mono (Set.insert_subset_insert (Set.Iio_subset_Iio h))
    simp only [hc, baseIdxSet_continuous hcard.le hk, Set.image_iUnion, directedClosure,
      closureStage_iUnion_of_monotone u hmonoB]
    exact Set.iUnion_comm _
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, hik⟩ := exists_gt (e.symm x)
    exact ⟨k, subset_directedClosure u _ ⟨e.symm x, Set.mem_insert_of_mem _ hik,
      e.apply_symm_apply x⟩⟩
  · exact (card_directedClosure_le u _).trans_lt
      (max_lt hcard (Cardinal.mk_image_le.trans_lt (card_baseIdxSet_lt hcard k)))

private noncomputable def filtrationCarrier (I : Type u) [Preorder I] [IsDirected I (· ≤ ·)]
    [Infinite I] : (#I).ord.ToType → Set I := by
  classical
  exact if h : #I = ℵ₀ then countableCarrier h
    else uncountableCarrier (lt_of_le_of_ne (Cardinal.aleph0_le_mk I) (Ne.symm h))

private lemma filtrationCarrier_props (I : Type u) [Preorder I] [IsDirected I (· ≤ ·)]
    [Infinite I] :
    (∀ k, (filtrationCarrier I k).Nonempty) ∧
    (∀ k, DirectedOn (· ≤ ·) (filtrationCarrier I k)) ∧
    Monotone (filtrationCarrier I) ∧
    (∀ k, IsSuccLimit k → filtrationCarrier I k =
      ⋃ j : {j : (#I).ord.ToType // j < k}, filtrationCarrier I j.val) ∧
    (⋃ k, filtrationCarrier I k) = Set.univ ∧
    (∀ k, #(filtrationCarrier I k) < #I) := by
  classical
  dsimp only [filtrationCarrier]
  split_ifs with h
  · exact countableCarrier_props h
  · exact uncountableCarrier_props (lt_of_le_of_ne (Cardinal.aleph0_le_mk I) (Ne.symm h))

end Construction

/-! ### Existence and Initial-Ordinal Realization -/

/-- Canonical continuous well-ordered filtration of an infinite directed preorder `I` by nonempty
directed subsets of cardinalities strictly smaller than `#I`, indexed by `(#I).ord.ToType`. -/
noncomputable def directedFiltration (I : Type u) [Preorder I] [IsDirected I (· ≤ ·)]
    [Infinite I] : DirectedFiltration I where
  Idx := (#I).ord.ToType
  instNonempty := nonempty_ord_toType_of_aleph0_le (Cardinal.aleph0_le_mk I)
  instNoMaxOrder := Cardinal.noMaxOrder (Cardinal.aleph0_le_mk I)
  carrier := filtrationCarrier I
  nonempty := (filtrationCarrier_props I).1
  directedOn := (filtrationCarrier_props I).2.1
  monotone := (filtrationCarrier_props I).2.2.1
  continuous := (filtrationCarrier_props I).2.2.2.1
  iUnion_eq_univ := (filtrationCarrier_props I).2.2.2.2.1
  card_lt := (filtrationCarrier_props I).2.2.2.2.2

/-- Canonical order isomorphism identifying `(PaperLib.Order.directedFiltration I).Idx` with the
initial ordinal `(#I).ord.ToType`. -/
noncomputable def directedFiltrationIdxIso (I : Type u) [Preorder I] [IsDirected I (· ≤ ·)]
    [Infinite I] : (directedFiltration I).Idx ≃o (#I).ord.ToType :=
  OrderIso.refl _

/-- Every stage of `PaperLib.Order.directedFiltration I` is nonempty, directed, and strictly smaller
than `#I` in cardinality. -/
theorem directedFiltration_stage_spec (I : Type u) [Preorder I] [IsDirected I (· ≤ ·)]
    [Infinite I] (k : (directedFiltration I).Idx) :
    ((directedFiltration I).carrier k).Nonempty ∧
      DirectedOn (· ≤ ·) ((directedFiltration I).carrier k) ∧
      #((directedFiltration I).carrier k) < #I :=
  ⟨(directedFiltration I).nonempty k, (directedFiltration I).directedOn k,
    (directedFiltration I).card_lt k⟩

/-- Every infinite directed preorder admits a continuous well-ordered filtration by nonempty
directed subsets of strictly smaller cardinalities. -/
theorem exists_directedFiltration {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] [Infinite I] :
    Nonempty (DirectedFiltration I) :=
  ⟨directedFiltration I⟩

/-- A directed preorder `I` admits a `DirectedFiltration` if and only if `I` is infinite. -/
theorem nonempty_directedFiltration_iff (I : Type u) [Preorder I] [IsDirected I (· ≤ ·)] :
    Nonempty (DirectedFiltration I) ↔ Infinite I :=
  ⟨fun ⟨F⟩ ↦ F.infinite, fun _ ↦ exists_directedFiltration⟩

/-- Initial-ordinal form of continuous directed filtration: every infinite directed preorder `I`
is the union of a monotone, limit-continuous `(#I).ord.ToType`-indexed chain of nonempty directed
subsets of cardinalities strictly smaller than `#I`. -/
theorem exists_directed_filtration_ord {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    [Infinite I] :
    ∃ S : (#I).ord.ToType → Set I,
      (∀ k, (S k).Nonempty) ∧
      (∀ k, DirectedOn (· ≤ ·) (S k)) ∧
      Monotone S ∧
      (∀ k, IsSuccLimit k → S k = ⋃ j : {j : (#I).ord.ToType // j < k}, S j.val) ∧
      (⋃ k, S k) = Set.univ ∧
      (∀ k, #(S k) < #I) :=
  ⟨filtrationCarrier I, filtrationCarrier_props I⟩

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Canonical continuous directed filtration of the countable non-linearly-ordered product poset
`ℕ × ℕ`. -/
noncomputable def natProdDirectedFiltration : DirectedFiltration (ℕ × ℕ) :=
  directedFiltration (ℕ × ℕ)

/-- On `ℕ × ℕ`, the product partial order is genuinely non-linear (`(0, 1)` and `(1, 0)` are
incomparable) and every stage of `PaperLib.Order.natProdDirectedFiltration` is finite. -/
theorem finite_carrier_natProdDirectedFiltration :
    (¬ ((0, 1) : ℕ × ℕ) ≤ (1, 0) ∧ ¬ ((1, 0) : ℕ × ℕ) ≤ (0, 1)) ∧
      ∀ k : natProdDirectedFiltration.Idx, (natProdDirectedFiltration.carrier k).Finite := by
  refine ⟨by simp, fun k ↦ ?_⟩
  have hlt := natProdDirectedFiltration.card_lt k
  have hcard : #(ℕ × ℕ) = ℵ₀ := by simp
  rwa [hcard, mk_set_lt_aleph0_iff] at hlt

/-- Canonical continuous directed filtration of the uncountable power-set lattice `Set ℕ`. -/
noncomputable def setNatDirectedFiltration : DirectedFiltration (Set ℕ) :=
  directedFiltration (Set ℕ)

/-- Concrete non-vacuity witness at the singular uncountable cardinal `ℵ_ω`: the non-linearly
ordered product poset `(Cardinal.aleph Ordinal.omega0.{u}).ord.ToType × ULift.{u} ℕ` has
cardinality `ℵ_ω` and admits a `DirectedFiltration`. -/
theorem exists_directedFiltration_aleph_omega_prod_nat :
    #((Cardinal.aleph Ordinal.omega0.{u}).ord.ToType × ULift.{u} ℕ) =
        Cardinal.aleph Ordinal.omega0.{u} ∧
      (∃ p q : (Cardinal.aleph Ordinal.omega0.{u}).ord.ToType × ULift.{u} ℕ,
        ¬ p ≤ q ∧ ¬ q ≤ p) ∧
      Nonempty
        (DirectedFiltration ((Cardinal.aleph Ordinal.omega0.{u}).ord.ToType × ULift.{u} ℕ)) := by
  have hinf : ℵ₀ ≤ Cardinal.aleph Ordinal.omega0.{u} := Cardinal.aleph0_le_aleph _
  have hcardP : #((Cardinal.aleph Ordinal.omega0.{u}).ord.ToType × ULift.{u} ℕ) =
      Cardinal.aleph Ordinal.omega0.{u} := by
    simp only [Cardinal.mk_prod, Cardinal.mk_toType, Cardinal.card_ord, Cardinal.mk_uLift,
      Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id]
    exact Cardinal.mul_eq_left hinf hinf Cardinal.aleph0_ne_zero
  have : Nonempty (Cardinal.aleph Ordinal.omega0.{u}).ord.ToType := ⟨ordZero hinf⟩
  have : NoMaxOrder (Cardinal.aleph Ordinal.omega0.{u}).ord.ToType :=
    Cardinal.noMaxOrder hinf
  let a₀ : (Cardinal.aleph Ordinal.omega0.{u}).ord.ToType := ordZero hinf
  obtain ⟨a₁, ha⟩ := exists_gt a₀
  refine ⟨hcardP, ⟨(a₀, ULift.up 1), (a₁, ULift.up 0), ?_, ?_⟩, exists_directedFiltration⟩
  · exact fun h ↦ Nat.not_succ_le_zero 0 h.2
  · exact fun h ↦ ha.not_ge h.1

/-- On the finite non-linearly-ordered directed poset `Fin 3 × Fin 3`, a greatest element exists,
whereas `DirectedFiltration (Fin 3 × Fin 3)` is empty. -/
theorem exists_greatest_fin3_prod :
    (∃ m : Fin 3 × Fin 3, ∀ x : Fin 3 × Fin 3, x ≤ m) ∧
      IsEmpty (DirectedFiltration (Fin 3 × Fin 3)) :=
  ⟨exists_greatest_of_finite_directed, isEmpty_directedFiltration_of_finite (Fin 3 × Fin 3)⟩

end PaperLib.Order
