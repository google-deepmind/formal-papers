module

public import Mathlib.Order.Heyting.Regular
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Sets.Closeds

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Regular Closed Subsets and Their Complete Boolean Algebra

This module develops regular closed subsets of an arbitrary topological space $X$
(`TopologicalSpace.IsRegularClosed`) and the bundled complete Boolean algebra of regular closed
subsets (`TopologicalSpace.RegularCloseds X`), complementing `Mathlib.Topology.Sets.Closeds`,
`Mathlib.Topology.Sets.Opens`, and `Mathlib.Order.Heyting.Regular`:

1. **Regular closed subsets**: `TopologicalSpace.IsRegularClosed s` ($\overline{\mathrm{int}(s)}
   = s$), closedness, stability under $\emptyset$, $X$, clopen subsets, discrete spaces, finite
   unions, closures of open sets, closures of interiors, closures of complements of closed sets,
   closures of arbitrary unions of regular closed sets, homeomorphism invariance, and Heyting
   regularity of `TopologicalSpace.Opens.interior s`.
2. **Bundled regular closed sets and regularization**: `TopologicalSpace.RegularCloseds X` with
   `SetLike`, `PartialOrder`, `CanLift`, `toCloseds`, and the regularization map
   `TopologicalSpace.RegularCloseds.ofClosureInterior`.
3. **Complete Boolean algebra and regular-open isomorphism**: explicit definitional
   `CompleteBooleanAlgebra (TopologicalSpace.RegularCloseds X)` with `⊥ = ∅`, `⊤ = Set.univ`,
   `U ⊔ V = U ∪ V`, `U ⊓ V = closure (interior (U ∩ V))`, `Uᶜ = closure Uᶜ`,
   `U \ V = U ⊓ Vᶜ`, `U ⇨ V = V ⊔ Uᶜ`, `sSup S = closure (⋃₀ ((↑) '' S))`,
   `sInf S = closure (interior (⋂₀ ((↑) '' S)))`, complete coercion lemmas, and the order
   isomorphism `TopologicalSpace.RegularCloseds.orderIsoRegularOpens` onto
   `Heyting.Regular (TopologicalSpace.Opens X)`.
4. **Non-vacuity and non-tautology witnesses**: Euclidean witnesses on `ℝ` (`[0, 1]` is regular
   closed, `{0}` is closed but not regular closed, `[0, 1] ∩ [1, 2] = {1}` whereas
   `[0, 1] ⊓ [1, 2] = ⊥` in `RegularCloseds ℝ`) and finite discrete witnesses on `Bool`.

## Main declarations

- `TopologicalSpace.IsRegularClosed`: predicate `closure (interior s) = s` on `Set X`.
- `TopologicalSpace.isRegularClosed_iff`, `TopologicalSpace.IsRegularClosed.isClosed`,
  `TopologicalSpace.isRegularClosed_empty`, `TopologicalSpace.isRegularClosed_univ`,
  `TopologicalSpace.IsRegularClosed.union`, `TopologicalSpace.isRegularClosed_closure_of_isOpen`,
  `TopologicalSpace.isRegularClosed_closure_interior`,
  `TopologicalSpace.isRegularClosed_closure_compl`,
  `TopologicalSpace.isRegularClosed_closure_sUnion`,
  `TopologicalSpace.IsRegularClosed.isRegular_interior`.
- `TopologicalSpace.RegularCloseds`: bundled type of regular closed subsets of `X`, with
  `SetLike`, `PartialOrder`, `CanLift`, `TopologicalSpace.RegularCloseds.toCloseds`, and
  `TopologicalSpace.RegularCloseds.ofClosureInterior`.
- `TopologicalSpace.RegularCloseds.instCompleteBooleanAlgebra`: complete Boolean algebra structure
  on `RegularCloseds X` with explicit definitional lattice, complement, and infinitary operations.
- `TopologicalSpace.RegularCloseds.orderIsoRegularOpens`: order isomorphism
  `RegularCloseds X ≃o Heyting.Regular (Opens X)` sending `U ↦ interior U` and `V ↦ closure V`.
- `TopologicalSpace.isRegularClosed_Icc`, `TopologicalSpace.isRegularClosed_Icc_zero_one`,
  `TopologicalSpace.isClosed_singleton_not_isRegularClosed`,
  `TopologicalSpace.RegularCloseds.inf_Icc_zero_one_Icc_one_two`,
  `TopologicalSpace.isRegularClosed_bool`,
  `TopologicalSpace.RegularCloseds.exists_strict_bool`: `[Nontrivial]` witnesses on `ℝ` and `Bool`.

## References

* Layth M. Alabdulsada, *On the class of weakly almost contra-T*-continuous functions*,
  arXiv:1901.09204 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace TopologicalSpace

/-! ### Regular closed subsets -/

section IsRegularClosed

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset $s \subseteq X$ of a topological space is **regular closed** if it equals the closure
of its interior: $\overline{\mathrm{int}(s)} = s$. -/
def IsRegularClosed (s : Set X) : Prop :=
  closure (interior s) = s

/-- Definitional unfolding of `TopologicalSpace.IsRegularClosed`. -/
lemma isRegularClosed_def (s : Set X) :
    IsRegularClosed s = (closure (interior s) = s) := rfl

/-- Characterization of `TopologicalSpace.IsRegularClosed` as $\overline{\mathrm{int}(s)} = s$. -/
@[simp, grind =]
lemma isRegularClosed_iff {s : Set X} :
    IsRegularClosed s ↔ closure (interior s) = s := Iff.rfl

/-- Every regular closed subset of a topological space is closed. -/
lemma IsRegularClosed.isClosed {s : Set X} (hs : IsRegularClosed s) : IsClosed s :=
  hs ▸ isClosed_closure

/-- A closed subset $s \subseteq X$ is regular closed if and only if
$s \subseteq \overline{\mathrm{int}(s)}$. -/
lemma isRegularClosed_iff_subset_closure_interior {s : Set X} (hs : IsClosed s) :
    IsRegularClosed s ↔ s ⊆ closure (interior s) :=
  ⟨fun h ↦ h.symm.subset, fun h ↦ (closure_minimal interior_subset hs).antisymm h⟩

/-- The empty set is regular closed in any topological space. -/
lemma isRegularClosed_empty : IsRegularClosed (∅ : Set X) := by
  simp [IsRegularClosed]

/-- The whole space `Set.univ` is regular closed in any topological space. -/
lemma isRegularClosed_univ : IsRegularClosed (Set.univ : Set X) := by
  simp [IsRegularClosed]

/-- Every clopen subset of a topological space is regular closed. -/
lemma IsClopen.isRegularClosed {s : Set X} (hs : IsClopen s) : IsRegularClosed s := by
  rw [isRegularClosed_iff, hs.isOpen.interior_eq, hs.isClosed.closure_eq]

/-- In a discrete topological space, every subset is regular closed. -/
lemma isRegularClosed_of_discreteTopology [DiscreteTopology X] (s : Set X) :
    IsRegularClosed s :=
  IsClopen.isRegularClosed (isClopen_discrete s)

/-- The binary union of two regular closed subsets is regular closed. -/
lemma IsRegularClosed.union {s t : Set X} (hs : IsRegularClosed s) (ht : IsRegularClosed t) :
    IsRegularClosed (s ∪ t) := by
  rw [isRegularClosed_iff_subset_closure_interior (hs.isClosed.union ht.isClosed)]
  calc
    s ∪ t = closure (interior s) ∪ closure (interior t) := by rw [hs, ht]
    _ = closure (interior s ∪ interior t) := closure_union.symm
    _ ⊆ closure (interior (s ∪ t)) :=
      closure_mono <| union_subset (interior_mono subset_union_left)
        (interior_mono subset_union_right)

/-- A finite union of regular closed subsets is regular closed. -/
lemma isRegularClosed_biUnion_finset {ι : Type*} {s : Finset ι} {f : ι → Set X}
    (hf : ∀ i ∈ s, IsRegularClosed (f i)) :
    IsRegularClosed (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a t)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The closure of any open subset of a topological space is regular closed. -/
lemma isRegularClosed_closure_of_isOpen {U : Set X} (hU : IsOpen U) :
    IsRegularClosed (closure U) := by
  rw [isRegularClosed_iff_subset_closure_interior isClosed_closure]
  exact closure_mono (interior_maximal subset_closure hU)

/-- For any subset $s \subseteq X$, the set $\overline{\mathrm{int}(s)}$ is regular closed. -/
lemma isRegularClosed_closure_interior (s : Set X) :
    IsRegularClosed (closure (interior s)) :=
  isRegularClosed_closure_of_isOpen isOpen_interior

/-- For any closed subset $s \subseteq X$, the closure $\overline{s^c}$ of its complement is
regular closed. -/
lemma isRegularClosed_closure_compl {s : Set X} (hs : IsClosed s) :
    IsRegularClosed (closure sᶜ) :=
  isRegularClosed_closure_of_isOpen hs.isOpen_compl

/-- The closure of the union of any family of regular closed subsets is regular closed. -/
lemma isRegularClosed_closure_sUnion {S : Set (Set X)}
    (hS : ∀ s ∈ S, IsRegularClosed s) :
    IsRegularClosed (closure (⋃₀ S)) := by
  rw [isRegularClosed_iff_subset_closure_interior isClosed_closure]
  refine closure_minimal (sUnion_subset fun s hs ↦ ?_) isClosed_closure
  rw [← hS s hs]
  exact closure_mono (interior_mono ((subset_sUnion_of_mem hs).trans subset_closure))

private lemma isRegular_opens_iff {U : Opens X} :
    Heyting.IsRegular U ↔ interior (closure (U : Set X)) = U := by
  rw [Heyting.IsRegular, ← SetLike.coe_set_eq, Opens.coe_compl_eq_interior_compl,
    Opens.coe_compl_eq_interior_compl, interior_compl (s := (U : Set X)), compl_compl]

/-- The interior of a regular closed subset $s \subseteq X$ is a Heyting-regular element of the
frame `TopologicalSpace.Opens X`. -/
lemma IsRegularClosed.isRegular_interior {s : Set X} (hs : IsRegularClosed s) :
    Heyting.IsRegular (Opens.interior s) := by
  rw [isRegular_opens_iff, Opens.coe_interior, hs]

/-- Preimages along a homeomorphism preserve and reflect regular closedness. -/
lemma isRegularClosed_preimage_iff (e : X ≃ₜ Y) {s : Set Y} :
    IsRegularClosed (e ⁻¹' s) ↔ IsRegularClosed s := by
  rw [isRegularClosed_iff, isRegularClosed_iff, ← e.preimage_interior, ← e.preimage_closure]
  exact e.surjective.preimage_injective.eq_iff

/-- Images along a homeomorphism preserve and reflect regular closedness. -/
lemma isRegularClosed_image_iff (e : X ≃ₜ Y) {s : Set X} :
    IsRegularClosed (e '' s) ↔ IsRegularClosed s := by
  rw [e.image_eq_preimage_symm]
  exact isRegularClosed_preimage_iff e.symm

end IsRegularClosed

/-! ### Bundled regular closed subsets -/

/-- The type of regular closed subsets of a topological space $X$, i.e. subsets $s \subseteq X$
satisfying $\overline{\mathrm{int}(s)} = s$. -/
structure RegularCloseds (X : Type*) [TopologicalSpace X] where
  /-- The underlying carrier set of a regular closed subset. -/
  carrier : Set X
  /-- Proof that the carrier set is regular closed. -/
  isRegularClosed' : IsRegularClosed carrier

namespace RegularCloseds

section Basic

variable {X : Type*} [TopologicalSpace X]

/-- `SetLike` instance viewing a `RegularCloseds X` as a subset of `X`. -/
instance instSetLike : SetLike (RegularCloseds X) X where
  coe := RegularCloseds.carrier
  coe_injective s t h := by cases s; cases t; congr

/-- Partial order on `RegularCloseds X` given by inclusion of underlying carrier sets. -/
instance instPartialOrder : PartialOrder (RegularCloseds X) :=
  fast_instance% .ofSetLike (RegularCloseds X)

/-- `CanLift` instance lifting regular closed subsets of `X` into `RegularCloseds X`. -/
instance instCanLift : CanLift (Set X) (RegularCloseds X) (↑) IsRegularClosed where
  prf s hs := ⟨⟨s, hs⟩, rfl⟩

/-- The underlying set of a `RegularCloseds X` is regular closed. -/
lemma isRegularClosed (U : RegularCloseds X) : IsRegularClosed (U : Set X) :=
  U.isRegularClosed'

/-- The underlying set of a `RegularCloseds X` is closed. -/
lemma isClosed (U : RegularCloseds X) : IsClosed (U : Set X) :=
  U.isRegularClosed.isClosed

/-- Custom simps projection coercing `RegularCloseds X` to `Set X`. -/
def Simps.coe (U : RegularCloseds X) : Set X := U

initialize_simps_projections RegularCloseds (carrier → coe, as_prefix coe)

@[simp]
lemma carrier_eq_coe (U : RegularCloseds X) : U.carrier = (U : Set X) := rfl

@[ext]
protected theorem ext {U V : RegularCloseds X} (h : (U : Set X) = V) : U = V :=
  SetLike.ext' h

@[simp]
lemma coe_mk (s : Set X) (hs : IsRegularClosed s) : (mk s hs : Set X) = s := rfl

@[simp]
lemma mem_mk {s : Set X} {hs : IsRegularClosed s} {x : X} : x ∈ mk s hs ↔ x ∈ s := Iff.rfl

@[simp]
lemma mk_coe (U : RegularCloseds X) : mk (U : Set X) U.isRegularClosed = U := rfl

/-- View a regular closed subset as a bundled closed subset in `TopologicalSpace.Closeds X`. -/
def toCloseds (U : RegularCloseds X) : Closeds X :=
  ⟨U, U.isClosed⟩

/-- Definitional unfolding of `TopologicalSpace.RegularCloseds.toCloseds`. -/
lemma toCloseds_def (U : RegularCloseds X) :
    U.toCloseds = ⟨U, U.isClosed⟩ := rfl

@[simp, grind =]
lemma coe_toCloseds (U : RegularCloseds X) : (U.toCloseds : Set X) = U := rfl

/-- The inclusion `RegularCloseds.toCloseds` into `Closeds X` is injective. -/
lemma toCloseds_injective : Function.Injective (toCloseds (X := X)) :=
  fun _ _ h ↦ RegularCloseds.ext <| congrArg (SetLike.coe : Closeds X → Set X) h

@[simp]
lemma toCloseds_le_iff {U V : RegularCloseds X} : U.toCloseds ≤ V.toCloseds ↔ U ≤ V :=
  Iff.rfl

/-- Regularization map sending any subset $s \subseteq X$ to the regular closed subset
$\overline{\mathrm{int}(s)}$. -/
def ofClosureInterior (s : Set X) : RegularCloseds X :=
  ⟨closure (interior s), isRegularClosed_closure_interior s⟩

/-- Definitional unfolding of `TopologicalSpace.RegularCloseds.ofClosureInterior`. -/
lemma ofClosureInterior_def (s : Set X) :
    ofClosureInterior s = ⟨closure (interior s), isRegularClosed_closure_interior s⟩ := rfl

@[simp, grind =]
lemma coe_ofClosureInterior (s : Set X) :
    (ofClosureInterior s : Set X) = closure (interior s) := rfl

@[simp]
lemma ofClosureInterior_coe (U : RegularCloseds X) :
    ofClosureInterior (U : Set X) = U :=
  RegularCloseds.ext U.isRegularClosed

/-- Regularization `ofClosureInterior` is monotone under set inclusion. -/
lemma ofClosureInterior_mono : Monotone (ofClosureInterior (X := X)) :=
  fun _ _ h ↦ closure_mono (interior_mono h)

end Basic

/-! ### Complete Boolean algebra structure on `RegularCloseds X` -/

section CompleteBooleanAlgebra

variable {X : Type*} [TopologicalSpace X]

/-- Complete Boolean algebra structure on `RegularCloseds X`, with explicit definitional
operations:
- $\bot = \emptyset$, $\top = X$;
- $U \sqcup V = U \cup V$, $U \sqcap V = \overline{\mathrm{int}(U \cap V)}$;
- $U^c = \overline{U^c}$, $U \setminus V = U \sqcap V^c$, $U \Rightarrow V = V \sqcup U^c$;
- $\bigvee \mathcal{S} = \overline{\bigcup \mathcal{S}}$,
  $\bigwedge \mathcal{S} = \overline{\mathrm{int}(\bigcap \mathcal{S})}$. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (RegularCloseds X) where
  __ := instPartialOrder
  bot := ⟨∅, isRegularClosed_empty⟩
  top := ⟨Set.univ, isRegularClosed_univ⟩
  sup U V := ⟨(U : Set X) ∪ V, U.isRegularClosed.union V.isRegularClosed⟩
  inf U V := ⟨closure (interior ((U : Set X) ∩ V)), isRegularClosed_closure_interior _⟩
  compl U := ⟨closure (U : Set X)ᶜ, isRegularClosed_closure_compl U.isClosed⟩
  sdiff U V :=
    ⟨closure (interior ((U : Set X) ∩ closure (V : Set X)ᶜ)), isRegularClosed_closure_interior _⟩
  himp U V :=
    ⟨(V : Set X) ∪ closure (U : Set X)ᶜ,
      V.isRegularClosed.union (isRegularClosed_closure_compl U.isClosed)⟩
  sSup S :=
    ⟨closure (⋃₀ ((↑) '' S)),
      isRegularClosed_closure_sUnion fun _ ⟨U, _, hU⟩ ↦ hU ▸ U.isRegularClosed⟩
  sInf S := ⟨closure (interior (⋂₀ ((↑) '' S))), isRegularClosed_closure_interior _⟩
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ hU hV := union_subset hU hV
  inf_le_left U _ := closure_minimal (interior_subset.trans inter_subset_left) U.isClosed
  inf_le_right _ V := closure_minimal (interior_subset.trans inter_subset_right) V.isClosed
  le_inf W U V hW₁ hW₂ := by
    change (W : Set X) ⊆ closure (interior ((U : Set X) ∩ V))
    rw [← W.isRegularClosed]
    exact closure_mono (interior_mono (subset_inter hW₁ hW₂))
  le_sup_inf U V W := by
    change closure (interior (((U : Set X) ∪ V) ∩ ((U : Set X) ∪ W))) ⊆
      (U : Set X) ∪ closure (interior ((V : Set X) ∩ W))
    refine closure_minimal (fun x hx ↦ ?_) (U.isClosed.union isClosed_closure)
    by_cases hxU : x ∈ (U : Set X)
    · exact Or.inl hxU
    · refine Or.inr (subset_closure (mem_interior.mpr ?_))
      refine ⟨interior (((U : Set X) ∪ V) ∩ ((U : Set X) ∪ W)) ∩ (U : Set X)ᶜ, ?_,
        isOpen_interior.inter U.isClosed.isOpen_compl, hx, hxU⟩
      rintro y ⟨hy, hyU⟩
      have hy' : y ∈ ((U : Set X) ∪ V) ∩ ((U : Set X) ∪ W) := interior_subset hy
      exact ⟨hy'.1.resolve_left hyU, hy'.2.resolve_left hyU⟩
  le_top _ := subset_univ _
  bot_le _ := empty_subset _
  inf_compl_le_bot U := by
    change closure (interior ((U : Set X) ∩ closure (U : Set X)ᶜ)) ⊆ ∅
    have hempty : interior ((U : Set X) ∩ closure (U : Set X)ᶜ) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      have hdisj : Disjoint (interior ((U : Set X) ∩ closure (U : Set X)ᶜ)) (U : Set X)ᶜ :=
        Set.disjoint_left.mpr fun y hy ↦ not_not.mpr (interior_subset hy).1
      have hdisj_cl := hdisj.closure_right isOpen_interior
      exact Set.disjoint_left.mp hdisj_cl hx (interior_subset hx).2
    rw [hempty, closure_empty]
  top_le_sup_compl U := by
    change Set.univ ⊆ (U : Set X) ∪ closure (U : Set X)ᶜ
    intro x _
    by_cases hx : x ∈ (U : Set X)
    · exact Or.inl hx
    · exact Or.inr (subset_closure hx)
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl
  isLUB_sSup S :=
    ⟨fun U hU ↦ (subset_sUnion_of_mem (mem_image_of_mem _ hU)).trans subset_closure,
      fun W hW ↦ closure_minimal (sUnion_subset fun _ ⟨U, hU, h⟩ ↦ h ▸ hW hU) W.isClosed⟩
  isGLB_sInf S :=
    ⟨fun U hU ↦
        closure_minimal (interior_subset.trans (sInter_subset_of_mem (mem_image_of_mem _ hU)))
          U.isClosed,
      fun W hW ↦ by
        change (W : Set X) ⊆ closure (interior (⋂₀ ((↑) '' S)))
        rw [← W.isRegularClosed]
        exact closure_mono (interior_mono (subset_sInter fun _ ⟨U, hU, h⟩ ↦ h ▸ hW hU))⟩

/-- `RegularCloseds X` is inhabited with default element `⊥` (the empty set). -/
instance instInhabited : Inhabited (RegularCloseds X) := ⟨⊥⟩

/-- On an empty space, `RegularCloseds X` has a unique element. -/
instance instUnique [IsEmpty X] : Unique (RegularCloseds X) where
  uniq _ := RegularCloseds.ext <| Subsingleton.elim _ _

/-- On any nonempty topological space, `RegularCloseds X` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial [Nonempty X] : Nontrivial (RegularCloseds X) where
  exists_pair_ne := ⟨⊥, ⊤, fun h ↦ empty_ne_univ (congrArg SetLike.coe h)⟩

@[simp, norm_cast, grind =]
lemma coe_bot : ((⊥ : RegularCloseds X) : Set X) = ∅ := rfl

@[simp, norm_cast, grind =]
lemma coe_top : ((⊤ : RegularCloseds X) : Set X) = Set.univ := rfl

@[simp, norm_cast, grind =]
lemma coe_sup (U V : RegularCloseds X) :
    ((U ⊔ V : RegularCloseds X) : Set X) = (U : Set X) ∪ V := rfl

@[simp, norm_cast, grind =]
lemma coe_inf (U V : RegularCloseds X) :
    ((U ⊓ V : RegularCloseds X) : Set X) = closure (interior ((U : Set X) ∩ V)) := rfl

@[simp, norm_cast, grind =]
lemma coe_compl (U : RegularCloseds X) :
    ((Uᶜ : RegularCloseds X) : Set X) = closure (U : Set X)ᶜ := rfl

@[simp, norm_cast, grind =]
lemma coe_sdiff (U V : RegularCloseds X) :
    ((U \ V : RegularCloseds X) : Set X) =
      closure (interior ((U : Set X) ∩ closure (V : Set X)ᶜ)) := rfl

@[simp, norm_cast, grind =]
lemma coe_himp (U V : RegularCloseds X) :
    ((U ⇨ V : RegularCloseds X) : Set X) = (V : Set X) ∪ closure (U : Set X)ᶜ := rfl

@[simp, norm_cast, grind =]
lemma coe_sSup (S : Set (RegularCloseds X)) :
    ((sSup S : RegularCloseds X) : Set X) = closure (⋃₀ ((↑) '' S)) := rfl

@[simp, norm_cast, grind =]
lemma coe_sInf (S : Set (RegularCloseds X)) :
    ((sInf S : RegularCloseds X) : Set X) = closure (interior (⋂₀ ((↑) '' S))) := rfl

@[simp, norm_cast, grind =]
lemma coe_iSup {ι : Sort*} (f : ι → RegularCloseds X) :
    ((⨆ i, f i : RegularCloseds X) : Set X) = closure (⋃ i, (f i : Set X)) := by
  change closure (⋃₀ ((↑) '' Set.range f)) = closure (⋃ i, (f i : Set X))
  rw [← Set.range_comp, Set.sUnion_range]
  rfl

@[simp, norm_cast, grind =]
lemma coe_iInf {ι : Sort*} (f : ι → RegularCloseds X) :
    ((⨅ i, f i : RegularCloseds X) : Set X) = closure (interior (⋂ i, (f i : Set X))) := by
  change closure (interior (⋂₀ ((↑) '' Set.range f))) = closure (interior (⋂ i, (f i : Set X)))
  rw [← Set.range_comp, Set.sInter_range]
  rfl

@[simp, norm_cast, grind =]
lemma coe_finset_sup {ι : Type*} (f : ι → RegularCloseds X) (s : Finset ι) :
    ((s.sup f : RegularCloseds X) : Set X) = s.sup ((↑) ∘ f) :=
  map_finset_sup (⟨⟨(↑), coe_sup⟩, coe_bot⟩ : SupBotHom (RegularCloseds X) (Set X)) _ _

@[simp, norm_cast]
lemma coe_eq_empty {U : RegularCloseds X} : (U : Set X) = ∅ ↔ U = ⊥ :=
  SetLike.coe_injective.eq_iff' rfl

@[simp, norm_cast]
lemma coe_eq_univ {U : RegularCloseds X} : (U : Set X) = Set.univ ↔ U = ⊤ :=
  SetLike.coe_injective.eq_iff' rfl

/-- The carrier of a regular closed subset is nonempty if and only if the element is nonzero. -/
lemma coe_nonempty {U : RegularCloseds X} : (U : Set X).Nonempty ↔ U ≠ ⊥ :=
  ne_empty_iff_nonempty.symm.trans coe_eq_empty.not

end CompleteBooleanAlgebra

/-! ### Order isomorphism with Heyting-regular opens -/

section OrderIsoRegularOpens

variable (X : Type*) [TopologicalSpace X]

/-- Order isomorphism (and hence Boolean algebra isomorphism) between the regular closed subsets
`RegularCloseds X` and the Heyting-regular open subsets `Heyting.Regular (Opens X)`, sending
$U \mapsto \mathrm{int}(U)$ and inversely $V \mapsto \overline{V}$. -/
def orderIsoRegularOpens : RegularCloseds X ≃o Heyting.Regular (Opens X) where
  toFun U := ⟨Opens.interior (U : Set X), U.isRegularClosed.isRegular_interior⟩
  invFun V := ⟨closure ((V : Opens X) : Set X),
    isRegularClosed_closure_of_isOpen (V : Opens X).is_open'⟩
  left_inv U := RegularCloseds.ext U.isRegularClosed
  right_inv V := by
    refine Subtype.ext <| Opens.ext ?_
    have hV : (((V : Opens X)ᶜᶜ : Opens X) : Set X) = ((V : Opens X) : Set X) :=
      congrArg SetLike.coe V.prop
    rw [Opens.coe_compl_eq_interior_compl, Opens.coe_compl_eq_interior_compl,
      interior_compl (s := ((V : Opens X) : Set X)), compl_compl] at hV
    exact hV
  map_rel_iff' {U₁ U₂} := by
    constructor
    · intro h
      change (U₁ : Set X) ⊆ U₂
      rw [← U₁.isRegularClosed, ← U₂.isRegularClosed]
      exact closure_mono h
    · intro h
      exact interior_mono h

/-- Definitional unfolding of `TopologicalSpace.RegularCloseds.orderIsoRegularOpens`. -/
lemma orderIsoRegularOpens_def :
    (orderIsoRegularOpens X : RegularCloseds X → Heyting.Regular (Opens X)) =
      fun U ↦ ⟨Opens.interior (U : Set X), U.isRegularClosed.isRegular_interior⟩ := rfl

@[simp, grind =]
lemma orderIsoRegularOpens_apply (U : RegularCloseds X) :
    orderIsoRegularOpens X U =
      ⟨Opens.interior (U : Set X), U.isRegularClosed.isRegular_interior⟩ := rfl

@[simp, grind =]
lemma orderIsoRegularOpens_symm_apply (V : Heyting.Regular (Opens X)) :
    (orderIsoRegularOpens X).symm V =
      ⟨closure ((V : Opens X) : Set X), isRegularClosed_closure_of_isOpen (V : Opens X).isOpen⟩ :=
  rfl

end OrderIsoRegularOpens

end RegularCloseds

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Every nondegenerate closed interval $[a, b] \subseteq \mathbb{R}$ ($a < b$) is regular
closed. -/
theorem isRegularClosed_Icc {a b : ℝ} (hab : a < b) :
    IsRegularClosed (Set.Icc a b) := by
  rw [isRegularClosed_iff, interior_Icc, closure_Ioo hab.ne]

/-- The unit interval $[0, 1] \subseteq \mathbb{R}$ is regular closed. -/
theorem isRegularClosed_Icc_zero_one : IsRegularClosed (Set.Icc (0 : ℝ) 1) :=
  isRegularClosed_Icc zero_lt_one

private lemma interior_singleton_real (a : ℝ) : interior ({a} : Set ℝ) = ∅ := by
  rw [← Set.Icc_self, interior_Icc, Set.Ioo_self]

/-- On $\mathbb{R}$, the singleton $\{0\}$ is closed but not regular closed. -/
theorem isClosed_singleton_not_isRegularClosed :
    IsClosed ({0} : Set ℝ) ∧ ¬ IsRegularClosed ({0} : Set ℝ) := by
  refine ⟨isClosed_singleton, fun h ↦ ?_⟩
  rw [isRegularClosed_iff, interior_singleton_real, closure_empty] at h
  exact (Set.singleton_nonempty (0 : ℝ)).ne_empty h.symm

/-- On $\mathbb{R}$, binary meet in `RegularCloseds ℝ` strictly differs from set intersection:
$[0, 1] \cap [1, 2] = \{1\}$, whereas $[0, 1] \sqcap [1, 2] = \bot$ in `RegularCloseds ℝ`. -/
theorem RegularCloseds.inf_Icc_zero_one_Icc_one_two :
    ((⟨Set.Icc (0 : ℝ) 1, isRegularClosed_Icc_zero_one⟩ : RegularCloseds ℝ) : Set ℝ) ∩
      (⟨Set.Icc (1 : ℝ) 2, isRegularClosed_Icc one_lt_two⟩ : RegularCloseds ℝ) = {1} ∧
    (⟨Set.Icc (0 : ℝ) 1, isRegularClosed_Icc_zero_one⟩ : RegularCloseds ℝ) ⊓
      ⟨Set.Icc (1 : ℝ) 2, isRegularClosed_Icc one_lt_two⟩ = ⊥ := by
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Icc (1 : ℝ) 2 = {1} := by
    rw [Set.Icc_inter_Icc, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
      min_eq_left (by norm_num : (1 : ℝ) ≤ 2), Set.Icc_self]
  refine ⟨hinter, ?_⟩
  ext
  simp [hinter]

/-- On the discrete two-point space `Bool`, every subset is regular closed. -/
theorem isRegularClosed_bool (s : Set Bool) : IsRegularClosed s :=
  isRegularClosed_of_discreteTopology s

/-- On the discrete two-point space `Bool`, `RegularCloseds Bool` admits a proper nonempty element
strictly between `⊥` and `⊤`. -/
theorem RegularCloseds.exists_strict_bool :
    ∃ U : RegularCloseds Bool, U ≠ ⊥ ∧ U ≠ ⊤ := by
  refine ⟨⟨{true}, isRegularClosed_bool {true}⟩, ?_, ?_⟩
  · intro h
    have h' := congrArg SetLike.coe h
    simp at h'
  · intro h
    have h' : false ∈ ({true} : Set Bool) := by
      have hc : ({true} : Set Bool) = Set.univ := congrArg SetLike.coe h
      rw [hc]
      trivial
    exact Bool.false_ne_true h'

end Witnesses

end TopologicalSpace
