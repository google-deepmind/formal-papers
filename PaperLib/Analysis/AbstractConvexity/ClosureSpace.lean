module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.Closure

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Axiomatic Closure Spaces, Convexity Structures, and van de Vel's Carathéodory Theorem

This module develops the axiomatic theory of closure spaces, convexity structures, algebraicity
(domain-finiteness), and van de Vel's abstract Carathéodory theorem:

1. **Closure spaces (`Convex.ClosureSpace`)**: closed-set families containing `∅` and `Set.univ`
   and closed under arbitrary intersections, with hull operator `Convex.ClosureSpace.hull`,
   Kolmogorov separation `Convex.ClosureSpace.IsT0`, and `Convex.ClosureSpace.equivClosureOperator`
   identifying `Convex.ClosureSpace X` with `{cl : ClosureOperator (Set X) // cl ∅ = ∅}`.
2. **Convexity structures (`Convex.ConvexStructure`)**: closure spaces closed under chain unions,
   satisfying Iwamura's chain-to-directed union theorem
   (`Convex.ConvexStructure.sUnion_directed_mem`), domain-finiteness
   (`Convex.ConvexStructure.hull_eq_iUnion_finset`), and `Convex.ConvexStructure.IsPolyhedron`.
3. **Carathéodory number and van de Vel's theorem**:
   `Convex.ConvexStructure.IsCaratheodoryDependent`,
   `Convex.ConvexStructure.IsCaratheodoryIndependent`, `Convex.ConvexStructure.caratheodoryNumber`,
   `Convex.ConvexStructure.exists_finset_card_le_caratheodoryNumber`,
   `Convex.ConvexStructure.exists_finset_subset_mem_hull_of_mem`,
   `Convex.ConvexStructure.mem_sets_iff_forall_finset_card_le`, sharpness
   `Convex.ConvexStructure.exists_notMem_hull_lt_of_caratheodoryNumber_eq_coe`, plus `discrete` and
   `unboundedCaratheodory` witnesses.
4. **Module and Euclidean instantiation**: `Convex.ConvexStructure.ofModule`, the
   finite-dimensional bound `Convex.ConvexStructure.caratheodoryNumber_ofModule_le`, and exact
   equality `Convex.ConvexStructure.caratheodoryNumber_ofModule_euclideanSpace`.

## Main declarations

- `Convex.ClosureSpace`, `Convex.ClosureSpace.mem_iff`, `Convex.ClosureSpace.hull`,
  `Convex.ClosureSpace.hull_def`, `Convex.ClosureSpace.IsT0`, `Convex.ClosureSpace.isT0_def`,
  `Convex.ClosureSpace.isT0_iff`, `Convex.ClosureSpace.toClosureOperator`,
  `Convex.ClosureSpace.equivClosureOperator`.
- `Convex.ConvexStructure`, `Convex.ConvexStructure.mem_iff`,
  `Convex.ConvexStructure.sUnion_directed_mem`, `Convex.ConvexStructure.hull_eq_iUnion_finset`,
  `Convex.ConvexStructure.IsPolyhedron`, `Convex.ConvexStructure.isPolyhedron_def`,
  `Convex.ConvexStructure.isPolyhedron_iff`.
- `Convex.ConvexStructure.IsCaratheodoryDependent`,
  `Convex.ConvexStructure.IsCaratheodoryIndependent`, `Convex.ConvexStructure.caratheodoryNumber`,
  `Convex.ConvexStructure.exists_finset_card_le_caratheodoryNumber`,
  `Convex.ConvexStructure.exists_finset_subset_mem_hull_of_mem`,
  `Convex.ConvexStructure.exists_notMem_hull_lt_of_caratheodoryNumber_eq_coe`,
  `Convex.ConvexStructure.discrete`, `Convex.ConvexStructure.unboundedCaratheodory`.
- `Convex.ConvexStructure.ofModule`, `Convex.ConvexStructure.ofModule_hull`,
  `Convex.ConvexStructure.caratheodoryNumber_ofModule_le`,
  `Convex.ConvexStructure.caratheodoryNumber_ofModule_euclideanSpace`.

## References

* Reinier Díaz Millán, Nadezda Sukhorukova, Julien Ugon, *Application and issues in abstract
  convexity*, arXiv:2202.09959 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

open Set

namespace Convex

/-! ### Closure Spaces and Closure Operators -/

/-- An axiomatic *closure space* on a type `X`: a family `sets` of subsets of `X` containing
`∅` and `Set.univ` and closed under arbitrary intersections. -/
@[ext]
structure ClosureSpace (X : Type*) where
  /-- The family of closed subsets of `X`. -/
  sets : Set (Set X)
  /-- The empty set is closed. -/
  empty_mem : ∅ ∈ sets
  /-- The whole space is closed. -/
  univ_mem : Set.univ ∈ sets
  /-- Arbitrary intersections of closed sets are closed. -/
  sInter_mem : ∀ ⦃D : Set (Set X)⦄, D ⊆ sets → ⋂₀ D ∈ sets

namespace ClosureSpace

section Basic

variable {X : Type*}

/-- Membership in a closure space `C` means membership in `C.sets`. -/
instance instMembership : Membership (Set X) (ClosureSpace X) where
  mem C s := s ∈ C.sets

@[simp, grind =]
theorem mem_iff (C : ClosureSpace X) (s : Set X) : s ∈ C ↔ s ∈ C.sets := Iff.rfl

variable (C : ClosureSpace X)

/-- Binary intersections of closed sets in `C` are closed. -/
theorem inter_mem {A B : Set X} (hA : A ∈ C.sets) (hB : B ∈ C.sets) : A ∩ B ∈ C.sets :=
  Set.sInter_pair A B ▸ C.sInter_mem (Set.pair_subset hA hB)

/-- Indexed intersections of closed sets in `C` are closed. -/
theorem iInter_mem {ι : Sort*} {f : ι → Set X} (hf : ∀ i, f i ∈ C.sets) :
    (⋂ i, f i) ∈ C.sets :=
  Set.sInter_range f ▸ C.sInter_mem (Set.range_subset_iff.mpr hf)

/-- The *hull* of a subset `S ⊆ X` in a closure space `C`: the intersection of all closed sets
in `C.sets` containing `S`. -/
def hull (S : Set X) : Set X := ⋂₀ {A ∈ C.sets | S ⊆ A}

/-- Definitional unfolding of `ClosureSpace.hull`. -/
theorem hull_def (S : Set X) : C.hull S = ⋂₀ {A ∈ C.sets | S ⊆ A} := rfl

/-- Membership characterization for `ClosureSpace.hull`. -/
theorem mem_hull_iff {S : Set X} {x : X} :
    x ∈ C.hull S ↔ ∀ A ∈ C.sets, S ⊆ A → x ∈ A := by simp [hull_def]

/-- The hull of any subset `S` belongs to `C.sets`. -/
theorem hull_mem (S : Set X) : C.hull S ∈ C.sets := C.sInter_mem fun _ hA ↦ hA.1

/-- Every subset `S` is contained in its hull `C.hull S`. -/
theorem subset_hull (S : Set X) : S ⊆ C.hull S := fun _ hx _ hA ↦ hA.2 hx

/-- Minimality of `C.hull S` among closed sets containing `S`. -/
theorem hull_min {S A : Set X} (hSA : S ⊆ A) (hA : A ∈ C.sets) : C.hull S ⊆ A :=
  Set.sInter_subset_of_mem ⟨hA, hSA⟩

/-- For a closed set `A ∈ C.sets`, `C.hull S ⊆ A` holds if and only if `S ⊆ A`. -/
theorem hull_subset_iff {S A : Set X} (hA : A ∈ C.sets) : C.hull S ⊆ A ↔ S ⊆ A :=
  ⟨fun h ↦ (C.subset_hull S).trans h, fun h ↦ C.hull_min h hA⟩

/-- Monotonicity of `ClosureSpace.hull`. -/
@[mono, gcongr]
theorem hull_mono {S T : Set X} (hST : S ⊆ T) : C.hull S ⊆ C.hull T :=
  C.hull_min (hST.trans (C.subset_hull T)) (C.hull_mem T)

/-- Idempotence of `ClosureSpace.hull`. -/
@[simp]
theorem hull_idem (S : Set X) : C.hull (C.hull S) = C.hull S :=
  (C.hull_min Subset.rfl (C.hull_mem S)).antisymm (C.subset_hull _)

/-- The hull of the empty set is empty. -/
@[simp]
theorem hull_empty : C.hull ∅ = ∅ :=
  (C.hull_min (Set.empty_subset _) C.empty_mem).antisymm (Set.empty_subset _)

/-- The hull of `Set.univ` is `Set.univ`. -/
@[simp]
theorem hull_univ : C.hull Set.univ = Set.univ :=
  Set.univ_subset_iff.mp (C.subset_hull Set.univ)

/-- A subset has empty hull if and only if it is empty. -/
@[simp]
theorem hull_eq_empty_iff {S : Set X} : C.hull S = ∅ ↔ S = ∅ :=
  ⟨fun h ↦ Set.subset_empty_iff.mp (h ▸ C.subset_hull S), fun h ↦ h ▸ C.hull_empty⟩

/-- A subset equals its own hull if and only if it is closed in `C`. -/
theorem hull_eq_self_iff {A : Set X} : C.hull A = A ↔ A ∈ C.sets :=
  ⟨fun h ↦ h ▸ C.hull_mem A, fun h ↦ (C.hull_min Subset.rfl h).antisymm (C.subset_hull A)⟩

/-- A closure space `C` satisfies the $T_0$ separation axiom if points sharing all closed
sets coincide. -/
def IsT0 : Prop := ∀ ⦃x y : X⦄, (∀ A ∈ C.sets, x ∈ A ↔ y ∈ A) → x = y

/-- Definitional unfolding of `ClosureSpace.IsT0`. -/
theorem isT0_def : C.IsT0 = ∀ ⦃x y : X⦄, (∀ A ∈ C.sets, x ∈ A ↔ y ∈ A) → x = y := rfl

/-- Characterization of `ClosureSpace.IsT0`. -/
@[simp, grind =]
theorem isT0_iff : C.IsT0 ↔ ∀ ⦃x y : X⦄, (∀ A ∈ C.sets, x ∈ A ↔ y ∈ A) → x = y := Iff.rfl

/-- A closure space is $T_0$ if and only if `x ↦ C.hull {x}` is injective. -/
theorem isT0_iff_hull_singleton_injective :
    C.IsT0 ↔ Function.Injective (fun x : X ↦ C.hull {x}) := by
  refine ⟨fun hT0 x y hxy ↦ hT0 fun A hA ↦ ?_, fun hinj x y hxy ↦ hinj ?_⟩
  · have hmem : ∀ z w : X, C.hull {z} = C.hull {w} → z ∈ A → w ∈ A := fun z w hzw hz ↦
      (C.hull_subset_iff hA).mp (hzw ▸ C.hull_min (Set.singleton_subset_iff.mpr hz) hA) rfl
    exact ⟨hmem x y hxy, hmem y x hxy.symm⟩
  · ext z
    simp only [C.mem_hull_iff, Set.singleton_subset_iff]
    exact forall₂_congr fun A hA ↦ imp_congr_left (hxy A hA)

end Basic

section Equivalence

variable {X : Type*}

/-- The `ClosureOperator (Set X)` induced by a closure space `C`. -/
def toClosureOperator (C : ClosureSpace X) : ClosureOperator (Set X) :=
  ClosureOperator.ofPred C.hull (· ∈ C.sets) C.subset_hull C.hull_mem fun _ _ ↦ C.hull_min

@[simp]
theorem toClosureOperator_apply (C : ClosureSpace X) (S : Set X) :
    C.toClosureOperator S = C.hull S := rfl

/-- Evaluation characterization of closedness in `C.toClosureOperator`. -/
theorem toClosureOperator_isClosed (C : ClosureSpace X) (A : Set X) :
    C.toClosureOperator.IsClosed A ↔ A ∈ C.sets := Iff.rfl

variable (X)

/-- Canonical equivalence between closure spaces on `X` and closure operators on `Set X` sending
`∅` to `∅`. -/
def equivClosureOperator : ClosureSpace X ≃ {cl : ClosureOperator (Set X) // cl ∅ = ∅} where
  toFun C := ⟨C.toClosureOperator, C.hull_empty⟩
  invFun cl :=
    { sets := {A : Set X | cl.val.IsClosed A}
      empty_mem := cl.val.isClosed_iff.mpr cl.property
      univ_mem := cl.val.isClosed_top
      sInter_mem := fun _ hD ↦ cl.val.sInf_isClosed hD }
  left_inv _ := ClosureSpace.ext rfl
  right_inv _ := Subtype.ext <| ClosureOperator.ext_isClosed _ _ fun _ ↦ Iff.rfl

@[simp]
theorem equivClosureOperator_apply (C : ClosureSpace X) :
    (equivClosureOperator X C).val = C.toClosureOperator := rfl

@[simp]
theorem equivClosureOperator_symm_apply_sets
    (cl : {cl : ClosureOperator (Set X) // cl ∅ = ∅}) :
    ((equivClosureOperator X).symm cl).sets = {A : Set X | cl.val.IsClosed A} := rfl

end Equivalence

end ClosureSpace

/-! ### Convexity Structures, Iwamura's Theorem, and Domain-Finiteness -/

/-- A *convexity structure* on a type `X` is a closure space whose family `sets` of convex sets is
additionally closed under unions of inclusion chains. -/
@[ext]
structure ConvexStructure (X : Type*) extends ClosureSpace X where
  /-- Unions of chains of convex sets are convex. -/
  sUnion_chain_mem : ∀ ⦃D : Set (Set X)⦄, D ⊆ sets → IsChain (· ⊆ ·) D → ⋃₀ D ∈ sets

namespace ConvexStructure

section Basic

variable {X : Type*}

/-- Membership in a convexity structure `C` means membership in `C.sets`. -/
instance instMembership : Membership (Set X) (ConvexStructure X) where
  mem C s := s ∈ C.sets

@[simp, grind =]
theorem mem_iff (C : ConvexStructure X) (s : Set X) : s ∈ C ↔ s ∈ C.sets := Iff.rfl

end Basic

section DirectedAndDomainFinite

open Cardinal

private lemma exists_monotone_cofinal_of_countable_directed {X : Type*} {D : Set (Set X)}
    (hne : D.Nonempty) (hdir : DirectedOn (· ⊆ ·) D) (hcnt : D.Countable) :
    ∃ c : ℕ → Set X, Monotone c ∧ (∀ n, c n ∈ D) ∧ ∀ A ∈ D, ∃ n, A ⊆ c n := by
  classical
  have : Nonempty D := hne.to_subtype
  have : Countable D := hcnt.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat D
  have hstep : ∀ x y : D, ∃ z : D, (x : Set X) ⊆ z ∧ (y : Set X) ⊆ z := fun x y ↦ by
    obtain ⟨z, hzD, hxz, hyz⟩ := hdir x.val x.property y.val y.property
    exact ⟨⟨z, hzD⟩, hxz, hyz⟩
  choose ub hub₁ hub₂ using hstep
  let seq : ℕ → D := fun n ↦ Nat.rec (e 0) (fun k prev ↦ ub prev (e (k + 1))) n
  refine ⟨fun n ↦ (seq n).val, monotone_nat_of_le_succ fun k ↦ hub₁ (seq k) (e (k + 1)),
    fun n ↦ (seq n).property, fun A hAD ↦ ?_⟩
  obtain ⟨n, hn⟩ := he ⟨A, hAD⟩
  cases n with
  | zero => exact ⟨0, (congrArg Subtype.val hn).ge⟩
  | succ k =>
    have hle : (e (k + 1) : Set X) ⊆ (seq (k + 1) : Set X) := hub₂ (seq k) (e (k + 1))
    rw [hn] at hle
    exact ⟨k + 1, hle⟩

private lemma exists_directedOn_closure_card_le {X : Type u} {D S : Set (Set X)}
    (hSD : S ⊆ D) (hSne : S.Nonempty) (hdir : DirectedOn (· ⊆ ·) D) :
    ∃ T : Set (Set X), S ⊆ T ∧ T ⊆ D ∧ T.Nonempty ∧ DirectedOn (· ⊆ ·) T ∧ #T ≤ max ℵ₀ #S := by
  classical
  have hpair : ∀ x y : D, ∃ z : D, (x : Set X) ⊆ z ∧ (y : Set X) ⊆ z := fun x y ↦ by
    obtain ⟨z, hzD, hxz, hyz⟩ := hdir x.val x.property y.val y.property
    exact ⟨⟨z, hzD⟩, hxz, hyz⟩
  choose ub hub₁ hub₂ using hpair
  let step : Set D → Set D := fun A ↦ A ∪ (fun p : A × A ↦ ub p.1.val p.2.val) '' Set.univ
  let F : ℕ → Set D := fun n ↦ Nat.rec ((↑) ⁻¹' S) (fun _ prev ↦ step prev) n
  have hF_le : ∀ {m n}, m ≤ n → F m ⊆ F n := fun hmn ↦ by
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans fun _ hx ↦ Or.inl hx
  let T : Set (Set X) := (↑) '' (⋃ n, F n)
  have hST : S ⊆ T := fun x hxS ↦ ⟨⟨x, hSD hxS⟩, Set.mem_iUnion.mpr ⟨0, hxS⟩, rfl⟩
  have hTdir : DirectedOn (· ⊆ ·) T := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    refine ⟨(ub x y : Set X), ⟨ub x y, Set.mem_iUnion.mpr ⟨max m n + 1, Or.inr ?_⟩, rfl⟩,
      hub₁ x y, hub₂ x y⟩
    exact ⟨(⟨x, hF_le (le_max_left m n) hm⟩, ⟨y, hF_le (le_max_right m n) hn⟩),
      Set.mem_univ _, rfl⟩
  let μ : Cardinal.{u} := max ℵ₀ #S
  have hμ_inf : ℵ₀ ≤ μ := le_max_left _ _
  have hF_card : ∀ n, #↥(F n) ≤ μ := fun n ↦ by
    induction n with
    | zero =>
      have hA₀ : #↥(F 0) = #S := Cardinal.mk_congr
        { toFun := fun x ↦ ⟨x.val.val, x.property⟩, invFun :=
          fun x ↦ ⟨⟨x.val, hSD x.property⟩, x.property⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      exact hA₀.le.trans (le_max_right _ _)
    | succ n ihn =>
      have hstep : #↥(step (F n)) ≤ #↥(F n) + #↥(F n) * #↥(F n) := by
        refine (Cardinal.mk_union_le (F n) _).trans (add_le_add le_rfl ?_)
        let g : ↥(F n) × ↥(F n) → D := fun p ↦ ub p.1.val p.2.val
        calc #↥(g '' Set.univ) ≤ #(↥(F n) × ↥(F n)) := by
              simpa using Cardinal.mk_image_le (f := g) (s := Set.univ)
          _ = #↥(F n) * #↥(F n) := by simp [Cardinal.mk_prod]
      exact hstep.trans ((add_le_add ihn (mul_le_mul' ihn ihn)).trans_eq
        (by rw [Cardinal.mul_eq_self hμ_inf, Cardinal.add_eq_self hμ_inf]))
  have hU_card : #↥(⋃ n, F n) ≤ μ := by
    calc #↥(⋃ n, F n) ≤ Cardinal.sum (fun n : ℕ ↦ #↥(F n)) := by
          simpa using Cardinal.mk_iUnion_le_sum_mk_lift (f := F)
      _ ≤ Cardinal.sum (fun _ : ℕ ↦ μ) := Cardinal.sum_le_sum _ _ hF_card
      _ = ℵ₀ * μ := by simp [Cardinal.sum_const]
      _ = μ := Cardinal.mul_eq_right hμ_inf hμ_inf Cardinal.aleph0_ne_zero
  exact ⟨T, hST, by rintro _ ⟨x, _, rfl⟩; exact x.property, hSne.mono hST, hTdir,
    (Cardinal.mk_image_le (f := (Subtype.val : D → Set X)) (s := ⋃ n, F n)).trans hU_card⟩

private lemma sUnion_directed_mem_aux {X : Type u} (C : ConvexStructure X) :
    ∀ (κ : Cardinal.{u}) (D : Set (Set X)),
      #D = κ → D ⊆ C.sets → DirectedOn (· ⊆ ·) D → ⋃₀ D ∈ C.sets := by
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro D hcard hD hdir
    classical
    rcases D.eq_empty_or_nonempty with rfl | hne
    · simpa using C.empty_mem
    by_cases hcnt : D.Countable
    · obtain ⟨c, hmono, hcD, hcof⟩ := exists_monotone_cofinal_of_countable_directed hne hdir hcnt
      have hU_eq : ⋃₀ D = ⋃₀ Set.range c := by
        ext x
        simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and]
        exact ⟨fun ⟨A, hAD, hxA⟩ ↦ let ⟨n, hAn⟩ := hcof A hAD; ⟨n, hAn hxA⟩,
          fun ⟨n, hxn⟩ ↦ ⟨c n, hcD n, hxn⟩⟩
      rw [hU_eq]
      exact C.sUnion_chain_mem (Set.range_subset_iff.mpr fun n ↦ hD (hcD n)) hmono.isChain_range
    · have hκ_gt : ℵ₀ < κ := hcard ▸ Cardinal.aleph0_lt_mk_iff.mpr
        (not_countable_iff.mp fun hc ↦ hcnt (Set.countable_coe_iff.mp hc))
      obtain ⟨e⟩ := Cardinal.eq.mp (by rw [Cardinal.mk_toType, Cardinal.card_ord, hcard] :
        #κ.ord.ToType = #D)
      have hIic_lt : ∀ α : κ.ord.ToType, #(Set.Iic α) < κ := fun α ↦ by
        have hIio : #(Set.Iio α) < κ := by
          have h := Cardinal.mk_Iio_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
          rwa [Cardinal.mk_ord_toType] at h
        have hsub : Set.Iic α = insert α (Set.Iio α) := by ext β; simp [le_iff_eq_or_lt]
        rw [hsub]
        exact Cardinal.mk_insert_le.trans_lt
          (Cardinal.add_lt_of_lt hκ_gt.le hIio (one_lt_aleph0.trans hκ_gt))
      let Good (α : κ.ord.ToType) (A : Set (Set X)) : Prop :=
        A ⊆ D ∧ A.Nonempty ∧ DirectedOn (· ⊆ ·) A ∧ (e α : Set X) ∈ A ∧ #A ≤ max ℵ₀ #(Set.Iic α)
      have hrec_step :
          ∀ (α : κ.ord.ToType) (f : ∀ β < α, {A : Set (Set X) // Good β A}),
            {A : Set (Set X) // Good α A ∧ ∀ β (h : β < α), (f β h).val ⊆ A} := fun α f ↦ by
        let S : Set (Set X) := {(e α : Set X)} ∪ ⋃ (β : {β // β < α}), (f β.val β.property).val
        have hSD : S ⊆ D := by
          rintro A (rfl | hU)
          · exact (e α).property
          · obtain ⟨β, hAβ⟩ := Set.mem_iUnion.mp hU; exact (f β.val β.property).property.1 hAβ
        let μ : Cardinal.{u} := max ℵ₀ #(Set.Iic α)
        have hμ_inf : ℵ₀ ≤ μ := le_max_left _ _
        have hS_le : #S ≤ μ := by
          refine (Cardinal.mk_union_le _ _).trans ?_
          have hsing : #({(e α : Set X)} : Set (Set X)) ≤ μ := by
            simpa using one_le_aleph0.trans hμ_inf
          have hU_le : #(⋃ (β : {β // β < α}), (f β.val β.property).val) ≤ μ := by
            have hbound : ∀ β : {β // β < α}, #((f β.val β.property).val) ≤ μ := fun β ↦
              (f β.val β.property).property.2.2.2.2.trans <|
                max_le_max_left _ (Cardinal.mk_le_mk_of_subset
                  (Set.Iic_subset_Iic.mpr β.property.le))
            have hidx : #{β : κ.ord.ToType // β < α} ≤ μ :=
              (Cardinal.mk_le_mk_of_subset (s := Set.Iio α) (t := Set.Iic α)
                Set.Iio_subset_Iic_self).trans (le_max_right _ _)
            calc #(⋃ (β : {β // β < α}), (f β.val β.property).val)
                ≤ Cardinal.sum (fun β : {β // β < α} ↦ #((f β.val β.property).val)) :=
                  Cardinal.mk_iUnion_le_sum_mk
              _ ≤ Cardinal.sum (fun _ : {β // β < α} ↦ μ) := Cardinal.sum_le_sum _ _ hbound
              _ = #{β : κ.ord.ToType // β < α} * μ := by simp [Cardinal.sum_const]
              _ ≤ μ * μ := mul_le_mul' hidx le_rfl
              _ = μ := Cardinal.mul_eq_self hμ_inf
          exact (add_le_add hsing hU_le).trans_eq (Cardinal.add_eq_self hμ_inf)
        have hcl := exists_directedOn_closure_card_le hSD ⟨(e α : Set X), Or.inl rfl⟩ hdir
        let T := hcl.choose
        have hT := hcl.choose_spec
        exact ⟨T, ⟨hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.1 (Or.inl rfl),
          hT.2.2.2.2.trans (max_le hμ_inf hS_le)⟩,
          fun β hβα _ hA ↦ hT.1 (Or.inr (Set.mem_iUnion.mpr ⟨⟨β, hβα⟩, hA⟩))⟩
      let B : κ.ord.ToType → Set (Set X) :=
        WellFounded.fix wellFounded_lt fun α f ↦
          if h : ∀ (β : κ.ord.ToType) (hβ : β < α), Good β (f β hβ) then
            (hrec_step α fun β hβ ↦ ⟨f β hβ, h β hβ⟩).val
          else D
      have hB_good : ∀ α, Good α (B α) ∧ ∀ β < α, B β ⊆ B α := fun α ↦ by
        induction α using WellFoundedLT.induction with
        | ind α ihα =>
          have hprev : ∀ (β : κ.ord.ToType) (hβ : β < α), Good β (B β) :=
            fun β hβ ↦ (ihα β hβ).1
          have hBeq : B α = (hrec_step α fun β hβ ↦ ⟨B β, hprev β hβ⟩).val := by
            have hfix : B α =
                (if h : ∀ (β : κ.ord.ToType) (hβ : β < α), Good β (B β) then
                  (hrec_step α fun β hβ ↦ ⟨B β, h β hβ⟩).val
                else D) := WellFounded.fix_eq _ _ α
            rw [hfix]
            split_ifs
            rfl
          rw [hBeq]
          exact (hrec_step α fun β hβ ↦ ⟨B β, hprev β hβ⟩).property
      let u : κ.ord.ToType → Set X := fun α ↦ ⋃₀ (B α)
      have hu_mem : ∀ α, u α ∈ C.sets := fun α ↦
        ih #(B α) ((hB_good α).1.2.2.2.2.trans_lt (max_lt hκ_gt (hIic_lt α)))
          (B α) rfl ((hB_good α).1.1.trans hD) (hB_good α).1.2.2.1
      have hu_mono : Monotone u := fun α β hαβ _ ⟨A, hA, hxA⟩ ↦ by
        rcases hαβ.eq_or_lt with rfl | hlt
        · exact ⟨A, hA, hxA⟩
        · exact ⟨A, (hB_good β).2 α hlt hA, hxA⟩
      have hUD_eq : ⋃₀ D = ⋃₀ Set.range u := by
        ext x
        simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and]
        refine ⟨fun ⟨A, hAD, hxA⟩ ↦ ?_, fun ⟨α, A, hA, hxA⟩ ↦ ⟨A, (hB_good α).1.1 hA, hxA⟩⟩
        exact ⟨e.symm ⟨A, hAD⟩, A, by simpa using (hB_good (e.symm ⟨A, hAD⟩)).1.2.2.2.1, hxA⟩
      rw [hUD_eq]
      exact C.sUnion_chain_mem (Set.range_subset_iff.mpr hu_mem) hu_mono.isChain_range

/-- **Iwamura's chain-to-directed union theorem**: every convexity structure is closed under
unions of inclusion-directed families of convex sets. -/
theorem sUnion_directed_mem {X : Type*} (C : ConvexStructure X) {D : Set (Set X)}
    (hD : D ⊆ C.sets) (hdir : DirectedOn (· ⊆ ·) D) : ⋃₀ D ∈ C.sets :=
  sUnion_directed_mem_aux C #D D rfl hD hdir

/-- **Domain-finiteness (algebraicity)** of a convexity structure: the convex hull of any subset
`S` equals the union of the convex hulls of all finite subsets of `S`. -/
theorem hull_eq_iUnion_finset {X : Type*} (C : ConvexStructure X) (S : Set X) :
    C.hull S = ⋃ (F : Finset X) (_ : (F : Set X) ⊆ S), C.hull (F : Set X) := by
  refine Subset.antisymm ?_ (Set.iUnion₂_subset fun _ hFS ↦ C.hull_mono hFS)
  let 𝒟 : Set (Set X) := {A : Set X | ∃ F : Finset X, (F : Set X) ⊆ S ∧ A = C.hull (F : Set X)}
  have h𝒟_dir : DirectedOn (· ⊆ ·) 𝒟 := by
    classical
    rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
    exact ⟨C.hull ((F₁ ∪ F₂ : Finset X) : Set X),
      ⟨F₁ ∪ F₂, by rw [Finset.coe_union]; exact Set.union_subset hF₁ hF₂, rfl⟩,
      C.hull_mono (Finset.coe_subset.mpr Finset.subset_union_left),
      C.hull_mono (Finset.coe_subset.mpr Finset.subset_union_right)⟩
  have hU_mem : ⋃₀ 𝒟 ∈ C.sets :=
    C.sUnion_directed_mem (by rintro _ ⟨F, _, rfl⟩; exact C.hull_mem _) h𝒟_dir
  have hU_eq : ⋃₀ 𝒟 = ⋃ (F : Finset X) (_ : (F : Set X) ⊆ S), C.hull (F : Set X) := by
    ext x; simp [𝒟]
  rw [← hU_eq]
  exact C.hull_min (fun x hxS ↦ ⟨C.hull (({x} : Finset X) : Set X),
    ⟨{x}, by simpa using hxS, rfl⟩, C.subset_hull _ (by simp)⟩) hU_mem

/-- A point belongs to `C.hull S` if and only if it belongs to `C.hull (F : Set X)` for some
finite subset `F` of `S`. -/
theorem mem_hull_iff_exists_finset {X : Type*} (C : ConvexStructure X) {S : Set X} {x : X} :
    x ∈ C.hull S ↔ ∃ F : Finset X, (F : Set X) ⊆ S ∧ x ∈ C.hull (F : Set X) := by
  rw [C.hull_eq_iUnion_finset S]; simp

end DirectedAndDomainFinite

section Polyhedron

variable {X : Type*} (C : ConvexStructure X)

/-- A subset `P` of a convexity structure `C` is a *polyhedron* if `P` is the convex hull of a
finite set of points. -/
def IsPolyhedron (P : Set X) : Prop := ∃ F : Finset X, C.hull (F : Set X) = P

/-- Definitional unfolding of `ConvexStructure.IsPolyhedron`. -/
theorem isPolyhedron_def (P : Set X) :
    C.IsPolyhedron P = ∃ F : Finset X, C.hull (F : Set X) = P := rfl

/-- Characterization of `ConvexStructure.IsPolyhedron`. -/
@[simp, grind =]
theorem isPolyhedron_iff {P : Set X} :
    C.IsPolyhedron P ↔ ∃ F : Finset X, C.hull (F : Set X) = P := Iff.rfl

/-- Every polyhedron in `C` is a convex set in `C.sets`. -/
theorem IsPolyhedron.mem {P : Set X} (hP : C.IsPolyhedron P) : P ∈ C.sets := by
  obtain ⟨F, rfl⟩ := hP; exact C.hull_mem _

/-- The empty set is a polyhedron in any convexity structure. -/
theorem isPolyhedron_empty : C.IsPolyhedron ∅ := ⟨∅, by simp⟩

/-- The hull of any finite set is a polyhedron. -/
theorem isPolyhedron_hull_finset (F : Finset X) : C.IsPolyhedron (C.hull (F : Set X)) := ⟨F, rfl⟩

end Polyhedron

/-! ### Carathéodory Dependence, Carathéodory Number, and van de Vel's Theorem -/

section Caratheodory

variable {X : Type*} (C : ConvexStructure X)

/-- A subset `F ⊆ X` is *Carathéodory dependent* in `C` if its hull is covered by the hulls of
its single-point deletions `F \ {a}` for `a ∈ F`. -/
def IsCaratheodoryDependent (F : Set X) : Prop := C.hull F ⊆ ⋃ a ∈ F, C.hull (F \ {a})

/-- Definitional unfolding of `ConvexStructure.IsCaratheodoryDependent`. -/
theorem isCaratheodoryDependent_def (F : Set X) :
    C.IsCaratheodoryDependent F = (C.hull F ⊆ ⋃ a ∈ F, C.hull (F \ {a})) := rfl

/-- Characterization of `ConvexStructure.IsCaratheodoryDependent`. -/
@[simp, grind =]
theorem isCaratheodoryDependent_iff {F : Set X} :
    C.IsCaratheodoryDependent F ↔ C.hull F ⊆ ⋃ a ∈ F, C.hull (F \ {a}) := Iff.rfl

/-- A subset `F ⊆ X` is *Carathéodory independent* in `C` if it is not Carathéodory
dependent. -/
def IsCaratheodoryIndependent (F : Set X) : Prop := ¬ C.IsCaratheodoryDependent F

/-- Definitional unfolding of `ConvexStructure.IsCaratheodoryIndependent`. -/
theorem isCaratheodoryIndependent_def (F : Set X) :
    C.IsCaratheodoryIndependent F = ¬ C.IsCaratheodoryDependent F := rfl

/-- Characterization of `ConvexStructure.IsCaratheodoryIndependent`. -/
@[simp, grind =]
theorem isCaratheodoryIndependent_iff {F : Set X} :
    C.IsCaratheodoryIndependent F ↔ ¬ C.IsCaratheodoryDependent F := Iff.rfl

/-- Existential characterization of Carathéodory independence: `F` is independent iff some
element of `C.hull F` avoids `C.hull (F \ {a})` for every `a ∈ F`. -/
theorem isCaratheodoryIndependent_iff_exists {F : Set X} :
    C.IsCaratheodoryIndependent F ↔ ∃ x ∈ C.hull F, ∀ a ∈ F, x ∉ C.hull (F \ {a}) := by
  simp [IsCaratheodoryIndependent, IsCaratheodoryDependent, Set.subset_def]

/-- The empty set is Carathéodory dependent. -/
@[grind .]
theorem isCaratheodoryDependent_empty : C.IsCaratheodoryDependent ∅ := by
  simp [IsCaratheodoryDependent]

/-- The empty set is not Carathéodory independent. -/
@[grind .]
theorem not_isCaratheodoryIndependent_empty : ¬ C.IsCaratheodoryIndependent ∅ := by simp

/-- Every singleton `{x}` is Carathéodory independent. -/
@[grind .]
theorem isCaratheodoryIndependent_singleton (x : X) : C.IsCaratheodoryIndependent {x} := by
  rw [isCaratheodoryIndependent_iff_exists]
  exact ⟨x, C.subset_hull _ rfl, fun a ha ↦ by simp [Set.mem_singleton_iff.mp ha]⟩

/-- Every infinite subset `F ⊆ X` is Carathéodory dependent. -/
theorem isCaratheodoryDependent_of_infinite {F : Set X} (hF : F.Infinite) :
    C.IsCaratheodoryDependent F := by
  intro x hx
  obtain ⟨G, hGF, hxG⟩ := (C.mem_hull_iff_exists_finset).mp hx
  obtain ⟨a, haF, haG⟩ := (hF.sdiff G.finite_toSet).nonempty
  exact Set.mem_iUnion₂.mpr ⟨a, haF,
    C.hull_mono (T := F \ {a}) (fun y hyG ↦ ⟨hGF hyG, fun hya ↦ haG (hya ▸ hyG)⟩) hxG⟩

/-- The *Carathéodory number* of a convexity structure `C` in `WithTop ℕ`: the supremum of
cardinalities of Carathéodory-independent finite subsets of `X`. -/
noncomputable def caratheodoryNumber : WithTop ℕ :=
  sSup {(F.card : WithTop ℕ) | (F : Finset X) (_ : C.IsCaratheodoryIndependent (F : Set X))}

/-- Definitional unfolding of `ConvexStructure.caratheodoryNumber`. -/
theorem caratheodoryNumber_def :
    C.caratheodoryNumber =
      sSup {(F.card : WithTop ℕ) |
        (F : Finset X) (_ : C.IsCaratheodoryIndependent (F : Set X))} := rfl

/-- The Carathéodory number of `C` is at most `k` if and only if every finite subset of
cardinality strictly greater than `k` is Carathéodory dependent. -/
theorem caratheodoryNumber_le_iff {k : ℕ} :
    C.caratheodoryNumber ≤ (k : WithTop ℕ) ↔
      ∀ F : Finset X, k < F.card → C.IsCaratheodoryDependent (F : Set X) := by
  refine ⟨fun h F hF ↦ by_contra fun hInd ↦ ?_, fun h ↦ sSup_le ?_⟩
  · have hle : (F.card : WithTop ℕ) ≤ C.caratheodoryNumber := le_sSup ⟨F, hInd, rfl⟩
    exact (Nat.cast_le.mp (hle.trans h)).not_gt hF
  · rintro _ ⟨F, hInd, rfl⟩
    by_contra hlt
    exact hInd (h F (Nat.cast_lt.mp (lt_of_not_ge hlt)))

/-- `k < C.caratheodoryNumber` holds if and only if some Carathéodory-independent finite set has
cardinality strictly greater than `k`. -/
theorem lt_caratheodoryNumber_iff {k : ℕ} :
    (k : WithTop ℕ) < C.caratheodoryNumber ↔
      ∃ F : Finset X, C.IsCaratheodoryIndependent (F : Set X) ∧ k < F.card := by
  rw [← not_le, C.caratheodoryNumber_le_iff]
  push Not
  simp only [IsCaratheodoryIndependent]
  exact exists_congr fun F ↦ and_comm

/-- The Carathéodory number of `C` is `⊤` if and only if there exist arbitrarily large
Carathéodory-independent finite sets. -/
theorem caratheodoryNumber_eq_top_iff :
    C.caratheodoryNumber = ⊤ ↔
      ∀ k : ℕ, ∃ F : Finset X, C.IsCaratheodoryIndependent (F : Set X) ∧ k < F.card := by
  simp only [← C.lt_caratheodoryNumber_iff, eq_top_iff]
  refine ⟨fun h k ↦ lt_of_lt_of_le (WithTop.coe_lt_top k) h, fun h ↦ le_of_forall_lt fun a ha ↦ ?_⟩
  obtain ⟨k, rfl⟩ := WithTop.ne_top_iff_exists.mp ha.ne
  exact h k

/-- On any nonempty space `X`, the Carathéodory number of `C` is at least `1`. -/
theorem one_le_caratheodoryNumber [Nonempty X] : 1 ≤ C.caratheodoryNumber := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 : (({x} : Finset X).card : WithTop ℕ) ≤ C.caratheodoryNumber :=
    le_sSup ⟨{x}, by simp, rfl⟩
  simpa using h1

/-- The Carathéodory number of `C` equals `0` if and only if `X` is empty. -/
@[simp]
theorem caratheodoryNumber_eq_zero_iff : C.caratheodoryNumber = 0 ↔ IsEmpty X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · by_contra hne
    obtain ⟨x⟩ := not_isEmpty_iff.mp hne
    have h1 : (1 : WithTop ℕ) ≤ C.caratheodoryNumber := @one_le_caratheodoryNumber _ C ⟨x⟩
    exact absurd (h ▸ h1) (by decide)
  · rw [caratheodoryNumber_def, ← bot_eq_zero, sSup_eq_bot]
    rintro _ ⟨F, hInd, rfl⟩
    rw [Finset.eq_empty_of_isEmpty F] at hInd
    simp at hInd

/-- The Carathéodory number of `C` is strictly positive if and only if `X` is nonempty. -/
theorem caratheodoryNumber_pos_iff : 0 < C.caratheodoryNumber ↔ Nonempty X := by
  rw [pos_iff_ne_zero, ne_eq, C.caratheodoryNumber_eq_zero_iff, not_isEmpty_iff]

/-- **van de Vel's abstract Carathéodory theorem**: for any subset `S ⊆ X` and `x ∈ C.hull S`,
there exists a finite `F ⊆ S` with `(F.card : WithTop ℕ) ≤ C.caratheodoryNumber` and
`x ∈ C.hull (F : Set X)`. -/
theorem exists_finset_card_le_caratheodoryNumber (S : Set X) {x : X} (hx : x ∈ C.hull S) :
    ∃ F : Finset X, (F : Set X) ⊆ S ∧ (F.card : WithTop ℕ) ≤ C.caratheodoryNumber ∧
      x ∈ C.hull (F : Set X) := by
  classical
  obtain ⟨G, hGS, hxG⟩ := (C.mem_hull_iff_exists_finset).mp hx
  suffices h : ∀ (n : ℕ) (F : Finset X), F.card = n → (F : Set X) ⊆ S → x ∈ C.hull (F : Set X) →
      ∃ F' : Finset X, (F' : Set X) ⊆ S ∧ (F'.card : WithTop ℕ) ≤ C.caratheodoryNumber ∧
        x ∈ C.hull (F' : Set X) from h G.card G rfl hGS hxG
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hcard hFS hxF
    by_cases hInd : C.IsCaratheodoryIndependent (F : Set X)
    · exact ⟨F, hFS, le_sSup ⟨F, hInd, rfl⟩, hxF⟩
    · rw [isCaratheodoryIndependent_iff, not_not, isCaratheodoryDependent_iff] at hInd
      obtain ⟨a, haF, hx_a⟩ := Set.mem_iUnion₂.mp (hInd hxF)
      exact ih (F.erase a).card (hcard ▸ Finset.card_erase_lt_of_mem haF) (F.erase a) rfl
        ((Finset.coe_subset.mpr (Finset.erase_subset a F)).trans hFS)
        (by simpa [Finset.coe_erase] using hx_a)

/-- Hull representation via finite subsets bounded by `C.caratheodoryNumber`. -/
theorem hull_eq_iUnion_finset_card_le (S : Set X) :
    C.hull S = ⋃ (F : Finset X) (_ : (F : Set X) ⊆ S)
      (_ : (F.card : WithTop ℕ) ≤ C.caratheodoryNumber), C.hull (F : Set X) := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (Set.iUnion₂_subset fun _ hFS ↦ Set.iUnion_subset fun _ ↦ C.hull_mono hFS)
  obtain ⟨F, hFS, hcard, hxF⟩ := C.exists_finset_card_le_caratheodoryNumber S hx
  exact Set.mem_iUnion₂.mpr ⟨F, hFS, Set.mem_iUnion.mpr ⟨hcard, hxF⟩⟩

/-- Closed-set Carathéodory representation: every point `x` of a convex set `A ∈ C.sets` lies
in the hull of a finite subset `F ⊆ A` of cardinality at most `C.caratheodoryNumber`. -/
theorem exists_finset_subset_mem_hull_of_mem {A : Set X} (hA : A ∈ C.sets) {x : X} (hx : x ∈ A) :
    ∃ F : Finset X, (F : Set X) ⊆ A ∧ (F.card : WithTop ℕ) ≤ C.caratheodoryNumber ∧
      x ∈ C.hull (F : Set X) :=
  C.exists_finset_card_le_caratheodoryNumber A ((C.hull_eq_self_iff.mpr hA).symm ▸ hx)

/-- Characterization of closed sets via bounded finite subsets: `A ∈ C.sets` holds if and only
if `C.hull F ⊆ A` for every finite subset `F ⊆ A` with `F.card ≤ C.caratheodoryNumber`. -/
theorem mem_sets_iff_forall_finset_card_le {A : Set X} :
    A ∈ C.sets ↔
      ∀ F : Finset X, (F : Set X) ⊆ A → (F.card : WithTop ℕ) ≤ C.caratheodoryNumber →
        C.hull (F : Set X) ⊆ A := by
  refine ⟨fun hA F hFA _ ↦ C.hull_min hFA hA, fun h ↦ C.hull_eq_self_iff.mp ?_⟩
  refine Subset.antisymm (fun x hx ↦ ?_) (C.subset_hull A)
  obtain ⟨F, hFA, hcard, hxF⟩ := C.exists_finset_card_le_caratheodoryNumber A hx
  exact h F hFA hcard hxF

/-- **Sharpness of the Carathéodory number**: if `C.caratheodoryNumber = k` with `0 < k`, then
there exists a finite set `S` of cardinality `k` and a point `x ∈ C.hull S` belonging to the
hull of no proper subset `F ⊆ S` of cardinality `< k`. -/
theorem exists_notMem_hull_lt_of_caratheodoryNumber_eq_coe {k : ℕ}
    (hC : C.caratheodoryNumber = (k : WithTop ℕ)) (hk : 0 < k) :
    ∃ S : Finset X, S.card = k ∧ ∃ x ∈ C.hull (S : Set X),
      ∀ F : Finset X, (F : Set X) ⊆ (S : Set X) → F.card < k → x ∉ C.hull (F : Set X) := by
  have hlt : ((k - 1 : ℕ) : WithTop ℕ) < C.caratheodoryNumber := by rw [hC, Nat.cast_lt]; omega
  obtain ⟨S, hInd, hgt⟩ := C.lt_caratheodoryNumber_iff.mp hlt
  have hle : S.card ≤ k := by
    by_contra hklt
    exact hInd ((C.caratheodoryNumber_le_iff.mp hC.le) S (Nat.lt_of_not_ge hklt))
  obtain ⟨x, hxS, hx_not⟩ := C.isCaratheodoryIndependent_iff_exists.mp hInd
  refine ⟨S, by omega, x, hxS, fun F hFS hFcard hxF ↦ ?_⟩
  obtain ⟨a, haS, haF⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.coe_subset.mp hFS, fun hEq ↦ by subst hEq; omega⟩)
  exact hx_not a haS
    (C.hull_mono (T := (S : Set X) \ {a}) (fun y hyF ↦ ⟨hFS hyF, fun hya ↦ haF (hya ▸ hyF)⟩) hxF)

end Caratheodory

/-! ### Discrete and Unbounded Carathéodory Witnesses -/

section Witnesses

/-- The discrete convexity structure on a type `X`, in which every subset is convex. -/
def discrete (X : Type*) : ConvexStructure X where
  sets := Set.univ
  empty_mem := Set.mem_univ _
  univ_mem := Set.mem_univ _
  sInter_mem _ _ := Set.mem_univ _
  sUnion_chain_mem _ _ _ := Set.mem_univ _

@[simp]
theorem discrete_sets (X : Type*) : (discrete X).sets = Set.univ := rfl

@[simp]
theorem discrete_hull (X : Type*) (S : Set X) : (discrete X).hull S = S :=
  (discrete X).hull_eq_self_iff.mpr (Set.mem_univ S)

/-- The discrete convexity structure on any type `X` satisfies the $T_0$ separation axiom. -/
theorem isT0_discrete (X : Type*) : (discrete X).IsT0 :=
  fun x _ h ↦ ((h {x} (Set.mem_univ _)).mp rfl).symm

/-- On any nonempty type `X`, discrete convexity has Carathéodory number `1`. -/
theorem caratheodoryNumber_discrete_of_nonempty (X : Type*) [Nonempty X] :
    (discrete X).caratheodoryNumber = 1 := by
  classical
  refine le_antisymm ?_ (discrete X).one_le_caratheodoryNumber
  rw [show (1 : WithTop ℕ) = ((1 : ℕ) : WithTop ℕ) from rfl, caratheodoryNumber_le_iff]
  intro F hF x hx
  rw [discrete_hull] at hx
  obtain ⟨a, ha⟩ : (F.erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx]; omega
  exact Set.mem_iUnion₂.mpr ⟨a, Finset.erase_subset _ _ ha,
    by rw [discrete_hull]; exact ⟨hx, (Finset.ne_of_mem_erase ha).symm⟩⟩

private lemma exists_max_subset_of_chain_fin {X : Type*} {D : Set (Set X)}
    (hchain : IsChain (· ⊆ ·) D) :
    ∀ {m : ℕ} (f : Fin (m + 1) → Set X), (∀ i, f i ∈ D) → ∃ j, ∀ i, f i ⊆ f j
  | 0, _, _ => ⟨0, fun i ↦ by fin_cases i; exact Subset.rfl⟩
  | m + 1, f, hf => by
    obtain ⟨j, hj⟩ := exists_max_subset_of_chain_fin hchain (fun i : Fin (m + 1) ↦ f i.castSucc)
      fun i ↦ hf i.castSucc
    rcases hchain.total (hf j.castSucc) (hf (Fin.last (m + 1))) with hle | hle
    · exact ⟨Fin.last (m + 1), Fin.lastCases Subset.rfl fun i ↦ (hj i).trans hle⟩
    · exact ⟨j.castSucc, Fin.lastCases hle hj⟩

/-- A convexity structure on `ℕ` in which closing the first `n + 1` odd integers produces `2 * n`,
giving arbitrarily large Carathéodory-independent finite sets. -/
def unboundedCaratheodory : ConvexStructure ℕ where
  sets := {A : Set ℕ | ∀ n : ℕ, (∀ i : Fin (n + 1), 2 * i.val + 1 ∈ A) → 2 * n ∈ A}
  empty_mem := fun n h ↦ h ⟨0, Nat.succ_pos n⟩
  univ_mem _ _ := Set.mem_univ _
  sInter_mem := fun _ hD n h A hAD ↦ hD hAD n fun j ↦ h j A hAD
  sUnion_chain_mem := fun _ hD hchain n h ↦ by
    choose g hgD hg using fun i : Fin (n + 1) ↦ Set.mem_sUnion.mp (h i)
    obtain ⟨j, hj⟩ := exists_max_subset_of_chain_fin hchain g hgD
    exact Set.mem_sUnion.mpr ⟨g j, hgD j, hD (hgD j) n fun i ↦ hj i (hg i)⟩

/-- The convexity structure `unboundedCaratheodory` on `ℕ` has infinite Carathéodory number
(`⊤`). -/
theorem caratheodoryNumber_unboundedCaratheodory :
    unboundedCaratheodory.caratheodoryNumber = ⊤ := by
  rw [caratheodoryNumber_eq_top_iff]
  intro k
  let S : Finset ℕ := Finset.image (fun i : Fin (k + 1) ↦ 2 * i.val + 1) Finset.univ
  have hinj : Function.Injective (fun i : Fin (k + 1) ↦ 2 * i.val + 1) := fun i j hij ↦ by
    dsimp only at hij; exact Fin.ext (by omega)
  have hScard : S.card = k + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  refine ⟨S, ?_, by omega⟩
  rw [isCaratheodoryIndependent_iff_exists]
  refine ⟨2 * k, ?_, fun a ha hmem ↦ ?_⟩
  · rw [ClosureSpace.mem_hull_iff]
    intro A hA hSA
    rw [Set.mem_ofPred_eq] at hA
    exact hA k fun i ↦ hSA (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · let B : Set ℕ := ((S : Set ℕ) \ {a}) ∪ {m : ℕ | ∃ r : ℕ, r ≠ k ∧ m = 2 * r}
    have hB_mem : B ∈ unboundedCaratheodory.sets := by
      intro m hm
      by_cases hmk : m = k
      · subst hmk
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
        rcases hm i with ⟨_, hne⟩ | ⟨r, -, heq⟩
        · exact (hne rfl).elim
        · omega
      · exact Or.inr ⟨m, hmk, rfl⟩
    rcases (unboundedCaratheodory.hull_min Set.subset_union_left hB_mem) hmem with
      ⟨hmS, _⟩ | ⟨r, hrk, heq⟩
    · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, S] at hmS
      obtain ⟨i, hi⟩ := hmS
      omega
    · exact hrk (by omega)

end Witnesses

/-! ### Real Vector Space and Euclidean Convexity Structures -/

section ModuleAndEuclidean

/-- The standard convexity structure on a real vector space `E`, whose convex sets are those
satisfying `Convex ℝ`. -/
def ofModule (E : Type*) [AddCommGroup E] [Module ℝ E] : ConvexStructure E where
  sets := {s : Set E | Convex ℝ s}
  empty_mem := convex_empty
  univ_mem := convex_univ
  sInter_mem _ hD := convex_sInter fun _ hs ↦ hD hs
  sUnion_chain_mem _ hD hchain := hchain.directedOn.convex_sUnion fun _ hs ↦ hD hs

@[simp]
theorem mem_ofModule_sets (E : Type*) [AddCommGroup E] [Module ℝ E] (s : Set E) :
    s ∈ (ofModule E).sets ↔ Convex ℝ s := Iff.rfl

/-- In `ConvexStructure.ofModule E`, the abstract hull coincides with Mathlib's `convexHull ℝ`. -/
@[simp]
theorem ofModule_hull (E : Type*) [AddCommGroup E] [Module ℝ E] (S : Set E) :
    (ofModule E).hull S = convexHull ℝ S :=
  ((ofModule E).hull_min (subset_convexHull ℝ S) (convex_convexHull ℝ S)).antisymm
    (convexHull_min ((ofModule E).subset_hull S) ((ofModule E).hull_mem S))

/-- The standard convexity structure on any real vector space `E` is $T_0$. -/
theorem isT0_ofModule (E : Type*) [AddCommGroup E] [Module ℝ E] : (ofModule E).IsT0 :=
  fun x _ h ↦ ((h {x} (convex_singleton x)).mp rfl).symm

/-- In any finite-dimensional real vector space `E`, the Carathéodory number of
`ConvexStructure.ofModule E` is at most `Module.finrank ℝ E + 1`. -/
theorem caratheodoryNumber_ofModule_le (E : Type*) [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] :
    (ofModule E).caratheodoryNumber ≤ (Module.finrank ℝ E + 1 : ℕ) := by
  classical
  rw [caratheodoryNumber_le_iff]
  intro F hcard x hx
  rw [ofModule_hull] at hx
  have hnot : ¬ AffineIndependent ℝ ((↑) : F → E) := fun hind ↦ by
    have hle : F.card ≤ Module.finrank ℝ E + 1 := by
      simpa using hind.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    omega
  obtain ⟨y, hy⟩ := Caratheodory.mem_convexHull_erase hnot hx
  exact Set.mem_iUnion₂.mpr ⟨y.val, y.property, by rw [ofModule_hull, ← Finset.coe_erase]; exact hy⟩

/-- In `EuclideanSpace ℝ (Fin d)`, the Carathéodory number of `ConvexStructure.ofModule` equals
`d + 1` exactly, witnessed by `{0, e₀, …, e_{d-1}}` and its barycenter. -/
theorem caratheodoryNumber_ofModule_euclideanSpace (d : ℕ) :
    (ofModule (EuclideanSpace ℝ (Fin d))).caratheodoryNumber = (d + 1 : ℕ) := by
  refine le_antisymm ?_ ?_
  · simpa [finrank_euclideanSpace_fin] using
      caratheodoryNumber_ofModule_le (EuclideanSpace ℝ (Fin d))
  · let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let S : Finset (EuclideanSpace ℝ (Fin d)) :=
      insert (0 : EuclideanSpace ℝ (Fin d)) (Finset.image e Finset.univ)
    have he_inj : Function.Injective e := fun i j hij ↦ by
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hij
      by_contra hne
      simp [e, hne] at hi
    have h0_notMem : (0 : EuclideanSpace ℝ (Fin d)) ∉ Finset.image e Finset.univ := by
      rintro hmem
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hi
      simp [e] at h0
    have hScard : S.card = d + 1 := by
      rw [Finset.card_insert_of_notMem h0_notMem,
        Finset.card_image_of_injective _ he_inj, Finset.card_fin]
    have hInd : (ofModule (EuclideanSpace ℝ (Fin d))).IsCaratheodoryIndependent (S : Set _) := by
      rw [isCaratheodoryIndependent_iff_exists]
      let b : EuclideanSpace ℝ (Fin d) := ((d + 1 : ℝ)⁻¹) • ∑ i : Fin d, e i
      have hb_coord : ∀ j : Fin d, b j = (d + 1 : ℝ)⁻¹ := fun j ↦ by
        change EuclideanSpace.proj j b = _
        simp [b, e, map_smul, map_sum]
      have hb_mem : b ∈ (ofModule (EuclideanSpace ℝ (Fin d))).hull (S : Set _) := by
        rw [ofModule_hull]
        refine mem_convexHull_of_exists_fintype (fun _ : Fin (d + 1) ↦ (d + 1 : ℝ)⁻¹)
          (Fin.cases 0 e) (fun _ ↦ by positivity) ?_ (fun j ↦ ?_)
          (by simp [Fin.sum_univ_succ, b, Finset.smul_sum])
        · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
            mul_inv_cancel₀ (Nat.cast_add_one_pos d).ne']
        · exact Fin.cases (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
            (fun i ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) j
      refine ⟨b, hb_mem, fun a ha hmem ↦ ?_⟩
      rw [ofModule_hull, ← Finset.coe_erase, Finset.mem_convexHull'] at hmem
      obtain ⟨w, -, hw1, hwb⟩ := hmem
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha_img
      · have hsum_coord : ∑ j : Fin d, b j = 1 := by
          have h1 : ∀ y ∈ S.erase 0, ∑ j : Fin d, y j = 1 := fun y hy ↦ by
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp
              ((Finset.mem_insert.mp (Finset.erase_subset _ _ hy)).resolve_left
                (Finset.ne_of_mem_erase hy))
            simp [e]
          calc ∑ j : Fin d, b j
              = ∑ j : Fin d, EuclideanSpace.proj j (∑ y ∈ S.erase 0, w y • y) := by
                  rw [hwb]; rfl
            _ = ∑ j : Fin d, ∑ y ∈ S.erase 0, w y * y j := by
                  simp [map_sum, map_smul, smul_eq_mul]
            _ = ∑ y ∈ S.erase 0, w y * ∑ j : Fin d, y j := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum ..).symm
            _ = ∑ y ∈ S.erase 0, w y :=
                  Finset.sum_congr rfl fun y hy ↦ by rw [h1 y hy, mul_one]
            _ = 1 := hw1
        have hd : (d : ℝ) * (d + 1 : ℝ)⁻¹ = 1 := by simpa [hb_coord] using hsum_coord
        rw [mul_inv_eq_one₀ (Nat.cast_add_one_pos d).ne'] at hd
        linarith
      · obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp ha_img
        have hzero : ∀ y ∈ S.erase (e i₀), y i₀ = 0 := fun y hy ↦ by
          rcases Finset.mem_insert.mp (Finset.erase_subset _ _ hy) with rfl | hy_img
          · simp
          · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy_img
            have hne : j ≠ i₀ := fun h ↦ Finset.ne_of_mem_erase hy (h ▸ rfl)
            simp [e, hne]
        have hbi₀ : b i₀ = 0 := by
          calc b i₀ = EuclideanSpace.proj i₀ (∑ y ∈ S.erase (e i₀), w y • y) := by
                  rw [hwb]; rfl
            _ = ∑ y ∈ S.erase (e i₀), w y * y i₀ := by simp [map_sum, map_smul]
            _ = 0 := Finset.sum_eq_zero fun y hy ↦ by rw [hzero y hy, mul_zero]
        rw [hb_coord i₀] at hbi₀
        exact (inv_pos.mpr (Nat.cast_add_one_pos d)).ne' hbi₀
    have hle : (S.card : WithTop ℕ) ≤ (ofModule (EuclideanSpace ℝ (Fin d))).caratheodoryNumber :=
      le_sSup ⟨S, hInd, rfl⟩
    simpa [hScard] using hle

end ModuleAndEuclidean

end ConvexStructure

end Convex
