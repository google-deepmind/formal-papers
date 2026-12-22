module

public import PaperLib.Topology.Sets.CechClosure
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

import Mathlib.Analysis.Real.Cardinality

/-!
# Primal Structures and Primal Topologies

This module develops primal structures on a type $X$, their lattice structure and exact duality
with `Filter X`, canonical cardinality-based primal instances, the primal local function
$A^\diamond$ on a topological space, the induced Kuratowski closure operator and primal topology
$\tau^\diamond$, and `[Nontrivial]` separation witnesses on $\mathbb{R}$.

## Main declarations

- `Primal`: bundled primal collection on $X$ (`Set.univ ∉ P`, downward closure under `⊆`, and
  binary-intersection splitting `A ∩ B ∈ P → A ∈ P ∨ B ∈ P`), with `SetLike`, `PartialOrder`,
  `BoundedOrder` (`⊥ := empty X`, `⊤ := proper X`), `SemilatticeSup` (`P₁ ⊔ P₂ = P₁ ∪ P₂`),
  `Primal.ofNotMem`, and `Primal.iff_notMem`.
- `Primal.ofFilter`, `Primal.toFilter`, `Primal.orderIsoFilter`: complementation duality between
  `Primal X` and `Filter X` (note that Mathlib orders `Filter X` by reverse inclusion, so
  complementation is an order isomorphism `Primal X ≃o Filter X`).
- `Primal.proper`, `Primal.infiniteCompl`, `Primal.uncountableCompl`: proper-subset,
  infinite-complement, and uncountable-complement primals with cardinal characterizations.
- `Primal.localFun`, `Primal.closure`, `Primal.isKuratowskiClosureOp_closure`, `Primal.topology`:
  the primal local function $A^\diamond = \{x \in X \mid \forall U \ni x \text{ open},
  (U \cap A)^c \in P\}$, the Kuratowski closure $A \cup A^\diamond$, and the induced topology
  $\tau^\diamond \le \tau$ recovering $\tau$ at `Primal.proper X` (and at `Primal.infiniteCompl X`
  whenever $X$ is $T_1$).
- `Primal.infiniteCompl_ne_proper_real`, `Primal.infiniteCompl_ne_bot_real`,
  `Primal.uncountableCompl_ne_bot_real`, `Primal.uncountableCompl_ne_infiniteCompl_real`,
  `Primal.topology_infiniteCompl_eq_of_t1Space`, `Primal.topology_uncountableCompl_lt_real`:
  separation and strict-refinement witnesses on $\mathbb{R}$.

## References

* Ahmad Al-Omari, Murad Ozcog, Santanu Acharjee, *Primal-Proximity Spaces*, arXiv:2306.07977
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

open Set

/-- A **primal** on a type $X$ is a family $\mathcal{P} \subseteq \mathcal{P}(X)$ that omits the
whole space $X$, is downward closed under inclusion, and splits binary intersections
($A \cap B \in \mathcal{P} \implies A \in \mathcal{P} \lor B \in \mathcal{P}$). -/
@[ext]
structure Primal (X : Type u) where
  /-- The underlying collection of subsets of $X$ belonging to the primal. -/
  carrier : Set (Set X)
  /-- The whole carrier `Set.univ` never belongs to a primal. -/
  univ_notMem' : Set.univ ∉ carrier
  /-- Downward closure: any subset of a member of the primal belongs to the primal. -/
  mem_of_subset' : ∀ ⦃A B : Set X⦄, A ∈ carrier → B ⊆ A → B ∈ carrier
  /-- Intersection splitting: if $A \cap B \in \mathcal{P}$, then $A \in \mathcal{P}$ or
  $B \in \mathcal{P}$. -/
  mem_or_mem_of_inter' : ∀ ⦃A B : Set X⦄, A ∩ B ∈ carrier → A ∈ carrier ∨ B ∈ carrier

namespace Primal

/-! ### Order, lattice operations, and dual characterization -/

section Basic

variable {X : Type*}

/-- `SetLike` instance viewing a `Primal X` as a subset of `Set X`. -/
instance instSetLike : SetLike (Primal X) (Set X) where
  coe P := P.carrier
  coe_injective P Q h := by cases P; cases Q; congr

/-- Partial order on `Primal X` given by inclusion of underlying carrier families. -/
instance instPartialOrder : PartialOrder (Primal X) :=
  fast_instance% .ofSetLike (Primal X)

/-- The empty primal on $X$, containing no subsets of $X$. -/
def empty (X : Type*) : Primal X where
  carrier := ∅
  univ_notMem' := notMem_empty _
  mem_of_subset' _ _ h := False.elim h
  mem_or_mem_of_inter' _ _ h := False.elim h

/-- The **proper-subset primal** on $X$, consisting of all proper subsets
$\{A \subseteq X \mid A \neq X\}$. -/
def proper (X : Type*) : Primal X where
  carrier := {A : Set X | A ≠ Set.univ}
  univ_notMem' h := h rfl
  mem_of_subset' _ _ hA hBA hB := hA (univ_subset_iff.mp (hB ▸ hBA))
  mem_or_mem_of_inter' A B hAB := by
    by_contra h
    simp only [not_or, mem_ofPred_eq, not_not] at h
    exact hAB (by rw [h.1, h.2, inter_univ])

/-- `BoundedOrder` structure on `Primal X` with bottom `Primal.empty X` and top
`Primal.proper X`. -/
instance instBoundedOrder : BoundedOrder (Primal X) where
  bot := empty X
  top := proper X
  bot_le _ _ h := False.elim h
  le_top P _ hA huniv := P.univ_notMem' (huniv ▸ hA)

/-- Default inhabited instance on `Primal X`, given by the empty primal `⊥`. -/
instance instInhabited : Inhabited (Primal X) := ⟨⊥⟩

/-- Join-semilattice structure on `Primal X` with binary join given by set-family union
$P_1 \sqcup P_2 = P_1 \cup P_2$. -/
instance instSemilatticeSup : SemilatticeSup (Primal X) where
  sup P₁ P₂ :=
    { carrier := (P₁ : Set (Set X)) ∪ P₂
      univ_notMem' := fun h ↦ h.elim P₁.univ_notMem' P₂.univ_notMem'
      mem_of_subset' := fun _ _ hA hBA ↦
        hA.elim (fun h₁ ↦ Or.inl (P₁.mem_of_subset' h₁ hBA))
          (fun h₂ ↦ Or.inr (P₂.mem_of_subset' h₂ hBA))
      mem_or_mem_of_inter' := fun _ _ hAB ↦
        hAB.elim (fun h₁ ↦ (P₁.mem_or_mem_of_inter' h₁).elim
          (fun hA ↦ Or.inl (Or.inl hA)) (fun hB ↦ Or.inr (Or.inl hB)))
          (fun h₂ ↦ (P₂.mem_or_mem_of_inter' h₂).elim
            (fun hA ↦ Or.inl (Or.inr hA)) (fun hB ↦ Or.inr (Or.inr hB))) }
  le_sup_left _ _ _ := Or.inl
  le_sup_right _ _ _ := Or.inr
  sup_le _ _ _ h₁ h₂ _ h := h.elim (fun hA ↦ h₁ hA) (fun hB ↦ h₂ hB)

/-- Membership in a constructed primal `Primal.mk S h₁ h₂ h₃`. -/
@[simp]
lemma mem_mk {S : Set (Set X)} {h₁ h₂ h₃} {A : Set X} :
    A ∈ mk S h₁ h₂ h₃ ↔ A ∈ S := Iff.rfl

/-- Coercion of a constructed primal `Primal.mk S h₁ h₂ h₃` recovers `S`. -/
@[simp]
lemma coe_mk (S : Set (Set X)) (h₁ h₂ h₃) :
    ((mk S h₁ h₂ h₃ : Primal X) : Set (Set X)) = S := rfl

/-- The `carrier` field of a primal coincides with its coercion to `Set (Set X)`. -/
@[simp]
lemma carrier_eq_coe (P : Primal X) : P.carrier = (P : Set (Set X)) := rfl

/-- Membership in the coerced collection `(P : Set (Set X))` coincides with membership in `P`. -/
lemma mem_coe {P : Primal X} {A : Set X} : A ∈ (P : Set (Set X)) ↔ A ∈ P := Iff.rfl

/-- `Set.univ` does not belong to any primal `P`. -/
@[simp]
lemma univ_notMem (P : Primal X) : Set.univ ∉ P := P.univ_notMem'

/-- No subset of $X$ belongs to the bottom primal `⊥`. -/
@[simp]
lemma notMem_bot (A : Set X) : A ∉ (⊥ : Primal X) := id

/-- A subset belongs to the top primal `⊤` if and only if it is not `Set.univ`. -/
@[simp]
lemma mem_top {A : Set X} : A ∈ (⊤ : Primal X) ↔ A ≠ Set.univ := Iff.rfl

/-- Membership in the binary join `P₁ ⊔ P₂` is membership in `P₁` or `P₂`. -/
@[simp]
lemma mem_sup {P₁ P₂ : Primal X} {A : Set X} : A ∈ P₁ ⊔ P₂ ↔ A ∈ P₁ ∨ A ∈ P₂ := Iff.rfl

/-- Downward closure of a primal: if $A \in P$ and $B \subseteq A$, then $B \in P$. -/
lemma mem_of_subset {P : Primal X} {A B : Set X} (hA : A ∈ P) (hBA : B ⊆ A) : B ∈ P :=
  P.mem_of_subset' hA hBA

/-- Binary intersection splitting in a primal: if $A \cap B \in P$, then $A \in P$ or
$B \in P$. -/
lemma mem_or_mem_of_inter {P : Primal X} {A B : Set X} (h : A ∩ B ∈ P) : A ∈ P ∨ B ∈ P :=
  P.mem_or_mem_of_inter' h

/-- Upward closure of the complement of a primal: if $B \notin P$ and $B \subseteq A$, then
$A \notin P$. -/
lemma notMem_of_subset {P : Primal X} {A B : Set X} (hB : B ∉ P) (hBA : B ⊆ A) : A ∉ P :=
  fun hA ↦ hB (P.mem_of_subset hA hBA)

/-- Stability of the complement of a primal under binary intersections: if $A \notin P$ and
$B \notin P$, then $A \cap B \notin P$. -/
lemma inter_notMem {P : Primal X} {A B : Set X} (hA : A ∉ P) (hB : B ∉ P) : A ∩ B ∉ P :=
  fun h ↦ (P.mem_or_mem_of_inter h).elim hA hB

/-- An intersection $A \cap B$ lies outside a primal $P$ if and only if both $A$ and $B$ lie
outside $P$. -/
lemma inter_notMem_iff {P : Primal X} {A B : Set X} : A ∩ B ∉ P ↔ A ∉ P ∧ B ∉ P :=
  ⟨fun h ↦ ⟨fun hA ↦ h (P.mem_of_subset hA inter_subset_left),
    fun hB ↦ h (P.mem_of_subset hB inter_subset_right)⟩, fun ⟨hA, hB⟩ ↦ P.inter_notMem hA hB⟩

/-- Constructs a `Primal X` from the dual non-membership axioms on a collection `S`. -/
def ofNotMem (S : Set (Set X)) (huniv : Set.univ ∉ S)
    (hup : ∀ ⦃A B : Set X⦄, B ∉ S → B ⊆ A → A ∉ S)
    (hinter : ∀ ⦃A B : Set X⦄, A ∉ S → B ∉ S → A ∩ B ∉ S) : Primal X where
  carrier := S
  univ_notMem' := huniv
  mem_of_subset' _ _ hA hBA := by_contra fun hB ↦ hup hB hBA hA
  mem_or_mem_of_inter' _ _ hAB := by
    by_contra h
    push Not at h
    exact hinter h.1 h.2 hAB

/-- Membership in `Primal.ofNotMem S huniv hup hinter` coincides with membership in `S`. -/
@[simp]
lemma mem_ofNotMem_iff {S : Set (Set X)} {huniv hup hinter} {A : Set X} :
    A ∈ ofNotMem S huniv hup hinter ↔ A ∈ S := Iff.rfl

/-- Dual characterization: a family $S \subseteq \mathcal{P}(X)$ is the carrier of a primal on
$X$ if and only if $X \notin S$, non-membership is upward closed, and non-membership is stable
under binary intersections. -/
theorem iff_notMem {S : Set (Set X)} :
    (∃ P : Primal X, (P : Set (Set X)) = S) ↔
      Set.univ ∉ S ∧ (∀ A B : Set X, B ∉ S → B ⊆ A → A ∉ S) ∧
        (∀ A B : Set X, A ∉ S → B ∉ S → A ∩ B ∉ S) := by
  refine ⟨?_, fun ⟨huniv, hup, hinter⟩ ↦
    ⟨ofNotMem S huniv (fun _ _ ↦ hup _ _) (fun _ _ ↦ hinter _ _), rfl⟩⟩
  rintro ⟨P, rfl⟩
  exact ⟨P.univ_notMem, fun _ _ ↦ P.notMem_of_subset, fun _ _ ↦ P.inter_notMem⟩

end Basic

/-! ### Filter duality -/

section FilterDuality

variable {X : Type*}

/-- The primal on $X$ dual to a filter `F : Filter X`, consisting of all subsets of $X$ that do
not belong to `F`. -/
def ofFilter (F : Filter X) : Primal X where
  carrier := {A : Set X | A ∉ F}
  univ_notMem' h := h F.univ_sets
  mem_of_subset' _ _ hA hBA hB := hA (F.mem_of_superset hB hBA)
  mem_or_mem_of_inter' _ _ hAB := by
    by_contra h
    simp only [not_or, mem_ofPred_eq, not_not] at h
    exact hAB (F.inter_mem h.1 h.2)

/-- The filter on $X$ dual to a primal `P : Primal X`, consisting of all subsets of $X$ that do
not belong to `P`. -/
def toFilter (P : Primal X) : Filter X where
  sets := {A : Set X | A ∉ P}
  univ_sets := P.univ_notMem
  sets_of_superset hB hBA := P.notMem_of_subset hB hBA
  inter_sets hA hB := P.inter_notMem hA hB

/-- Membership in `Primal.ofFilter F` means non-membership in `F`. -/
@[simp, grind =]
lemma mem_ofFilter_iff {F : Filter X} {A : Set X} : A ∈ ofFilter F ↔ A ∉ F := Iff.rfl

/-- Membership in `P.toFilter` means non-membership in `P`. -/
@[simp, grind =]
lemma mem_toFilter_iff {P : Primal X} {A : Set X} : A ∈ P.toFilter ↔ A ∉ P := Iff.rfl

/-- Composing `Primal.ofFilter` followed by `Primal.toFilter` recovers the original filter. -/
@[simp]
lemma toFilter_ofFilter (F : Filter X) : (ofFilter F).toFilter = F := by
  ext A
  simp

/-- Composing `Primal.toFilter` followed by `Primal.ofFilter` recovers the original primal. -/
@[simp]
lemma ofFilter_toFilter (P : Primal X) : ofFilter P.toFilter = P := by
  ext A
  simp

variable (X) in
/-- Canonical order isomorphism `Primal X ≃o Filter X` sending a primal `P` to its complement
filter `{A : Set X | A ∉ P}`. Because Mathlib orders `Filter X` by reverse inclusion
(`F ≤ G ↔ ∀ s ∈ G, s ∈ F`), set complementation preserves the partial order (`P₁ ≤ P₂ ↔
P₁.toFilter ≤ P₂.toFilter`), corresponding to an order anti-isomorphism with filter collections
ordered by forward inclusion. -/
def orderIsoFilter : Primal X ≃o Filter X where
  toFun := toFilter
  invFun := ofFilter
  left_inv := ofFilter_toFilter
  right_inv := toFilter_ofFilter
  map_rel_iff' {P₁ P₂} := by
    refine ⟨fun h A hA ↦ ?_, fun h A hA hP₁ ↦ hA (h hP₁)⟩
    by_contra hA₂
    exact (h hA₂) hA

/-- Forward evaluation of `Primal.orderIsoFilter`. -/
@[simp]
lemma orderIsoFilter_apply (P : Primal X) : orderIsoFilter X P = P.toFilter := rfl

/-- Inverse evaluation of `Primal.orderIsoFilter`. -/
@[simp]
lemma orderIsoFilter_symm_apply (F : Filter X) :
    (orderIsoFilter X).symm F = ofFilter F := rfl

end FilterDuality

/-! ### Canonical instances -/

section Instances

variable {X : Type*}

/-- The proper-subset primal `Primal.proper X` coincides with `⊤ : Primal X`. -/
lemma proper_eq_top (X : Type*) : proper X = ⊤ := rfl

/-- A subset belongs to `Primal.proper X` if and only if it is not `Set.univ`. -/
@[simp, grind =]
lemma mem_proper_iff {A : Set X} : A ∈ proper X ↔ A ≠ Set.univ := Iff.rfl

/-- The **infinite-complement primal** on $X$, consisting of all subsets $A \subseteq X$ whose
complement $A^c$ is infinite. -/
def infiniteCompl (X : Type*) : Primal X where
  carrier := {A : Set X | Aᶜ.Infinite}
  univ_notMem' := by simp
  mem_of_subset' _ _ hA hBA := hA.mono (compl_subset_compl.mpr hBA)
  mem_or_mem_of_inter' _ _ hAB := by
    rw [mem_ofPred_eq, compl_inter, infinite_union] at hAB
    exact hAB

/-- Membership in `Primal.infiniteCompl X` means having an infinite complement. -/
@[simp, grind =]
lemma mem_infiniteCompl_iff {A : Set X} : A ∈ infiniteCompl X ↔ Aᶜ.Infinite := Iff.rfl

/-- Cardinal characterization of `Primal.infiniteCompl X`: $A$ has infinite complement if and
only if $\aleph_0 \le |A^c|$. -/
lemma mem_infiniteCompl_iff_cardinal {A : Set X} :
    A ∈ infiniteCompl X ↔ Cardinal.aleph0 ≤ Cardinal.mk ↥Aᶜ :=
  Cardinal.aleph0_le_mk_set.symm

/-- The **uncountable-complement primal** on $X$, consisting of all subsets $A \subseteq X$ whose
complement $A^c$ is uncountable. -/
def uncountableCompl (X : Type*) : Primal X where
  carrier := {A : Set X | ¬ Aᶜ.Countable}
  univ_notMem' := by simp
  mem_of_subset' _ _ hA hBA hB := hA (hB.mono (compl_subset_compl.mpr hBA))
  mem_or_mem_of_inter' _ _ hAB := by
    by_contra h
    simp only [not_or, mem_ofPred_eq, not_not] at h
    exact hAB (by rw [compl_inter]; exact h.1.union h.2)

/-- Membership in `Primal.uncountableCompl X` means having an uncountable complement. -/
@[simp, grind =]
lemma mem_uncountableCompl_iff {A : Set X} : A ∈ uncountableCompl X ↔ ¬ Aᶜ.Countable := Iff.rfl

/-- Cardinal characterization of `Primal.uncountableCompl X`: $A$ has uncountable complement if
and only if $\aleph_0 < |A^c|$. -/
lemma mem_uncountableCompl_iff_cardinal {A : Set X} :
    A ∈ uncountableCompl X ↔ Cardinal.aleph0 < Cardinal.mk ↥Aᶜ := by
  rw [mem_uncountableCompl_iff, Cardinal.aleph0_lt_mk_iff, ← Set.countable_coe_iff,
    not_countable_iff]

/-- Every subset with uncountable complement has infinite complement, so
`Primal.uncountableCompl X ≤ Primal.infiniteCompl X`. -/
lemma uncountableCompl_le_infiniteCompl (X : Type*) :
    uncountableCompl X ≤ infiniteCompl X :=
  fun _ hA hfin ↦ hA hfin.countable

end Instances

/-! ### Primal local function and induced primal topology -/

section PrimalTopology

variable {X : Type*} [TopologicalSpace X]

/-- The **primal local function** $A^\diamond(P)$ of a subset $A \subseteq X$ with respect to a
primal `P : Primal X` and the ambient topology on $X$: $x \in A^\diamond(P)$ iff for every open
neighborhood $U$ of $x$, $(U \cap A)^c \in P$. -/
def localFun (P : Primal X) (A : Set X) : Set X :=
  {x : X | ∀ U : Set X, IsOpen U → x ∈ U → (U ∩ A)ᶜ ∈ P}

/-- Definitional unfolding of `Primal.localFun`. -/
lemma localFun_def (P : Primal X) (A : Set X) :
    P.localFun A = {x : X | ∀ U : Set X, IsOpen U → x ∈ U → (U ∩ A)ᶜ ∈ P} := rfl

/-- Membership characterization of `Primal.localFun`. -/
@[simp, grind =]
lemma mem_localFun_iff {P : Primal X} {A : Set X} {x : X} :
    x ∈ P.localFun A ↔ ∀ U : Set X, IsOpen U → x ∈ U → (U ∩ A)ᶜ ∈ P := Iff.rfl

/-- The primal local function of the empty set is always empty: $\emptyset^\diamond(P) =
\emptyset$. -/
@[simp]
lemma localFun_empty (P : Primal X) : P.localFun ∅ = ∅ := by
  ext x
  simp only [mem_localFun_iff, mem_empty_iff_false, iff_false]
  intro h
  have hmem := h Set.univ isOpen_univ (mem_univ x)
  rw [inter_empty, compl_empty] at hmem
  exact P.univ_notMem hmem

/-- Monotonicity of the primal local function: if $A \subseteq B$, then
$A^\diamond(P) \subseteq B^\diamond(P)$. -/
lemma localFun_mono (P : Primal X) : Monotone P.localFun := by
  intro A B hAB x hx U hU hxU
  exact P.mem_of_subset (hx U hU hxU) (compl_subset_compl.mpr (inter_subset_inter_right U hAB))

/-- Binary intersection inclusion for the primal local function:
$(A \cap B)^\diamond(P) \subseteq A^\diamond(P) \cap B^\diamond(P)$. -/
lemma localFun_inter_subset (P : Primal X) (A B : Set X) :
    P.localFun (A ∩ B) ⊆ P.localFun A ∩ P.localFun B :=
  subset_inter (P.localFun_mono inter_subset_left) (P.localFun_mono inter_subset_right)

/-- Finite-union additivity of the primal local function:
$(A \cup B)^\diamond(P) = A^\diamond(P) \cup B^\diamond(P)$. -/
@[simp]
lemma localFun_union (P : Primal X) (A B : Set X) :
    P.localFun (A ∪ B) = P.localFun A ∪ P.localFun B := by
  refine Subset.antisymm ?_
    (union_subset (P.localFun_mono subset_union_left) (P.localFun_mono subset_union_right))
  intro x hx
  by_contra hnot
  rw [mem_union, not_or] at hnot
  simp only [mem_localFun_iff, not_forall] at hnot
  obtain ⟨⟨U, hU, hxU, hUA⟩, ⟨V, hV, hxV, hVB⟩⟩ := hnot
  have hUV : ((U ∩ V) ∩ (A ∪ B))ᶜ ∈ P := hx (U ∩ V) (hU.inter hV) ⟨hxU, hxV⟩
  have hsplit : ((U ∩ V) ∩ (A ∪ B))ᶜ = ((U ∩ V) ∩ A)ᶜ ∩ ((U ∩ V) ∩ B)ᶜ := by
    rw [inter_union_distrib_left, compl_union]
  rw [hsplit] at hUV
  have hA' : ((U ∩ V) ∩ A)ᶜ ∉ P :=
    P.notMem_of_subset hUA (compl_subset_compl.mpr (inter_subset_inter_left A inter_subset_left))
  have hB' : ((U ∩ V) ∩ B)ᶜ ∉ P :=
    P.notMem_of_subset hVB (compl_subset_compl.mpr (inter_subset_inter_left B inter_subset_right))
  exact P.inter_notMem hA' hB' hUV

/-- Sub-idempotence of the primal local function: $(A^\diamond(P))^\diamond(P) \subseteq
A^\diamond(P)$. -/
lemma localFun_localFun_subset (P : Primal X) (A : Set X) :
    P.localFun (P.localFun A) ⊆ P.localFun A := by
  intro x hx U hU hxU
  by_contra hUA
  have hdisj : U ∩ P.localFun A = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y ⟨hyU, hyLoc⟩ ↦ ?_
    exact hUA (hyLoc U hU hyU)
  have hmem := hx U hU hxU
  rw [hdisj, compl_empty] at hmem
  exact P.univ_notMem hmem

/-- If $A^c \notin P$, then the primal local function $A^\diamond(P)$ is empty. -/
lemma localFun_eq_empty_of_compl_notMem {P : Primal X} {A : Set X} (hA : Aᶜ ∉ P) :
    P.localFun A = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hmem := hx Set.univ isOpen_univ (mem_univ x)
  rw [univ_inter] at hmem
  exact hA hmem

/-- For the proper-subset primal `Primal.proper X`, the local function coincides with the ambient
topological closure: $A^\diamond(\mathrm{proper}) = \overline{A}$. -/
lemma localFun_proper_eq_closure (A : Set X) :
    (proper X).localFun A = _root_.closure A := by
  ext x
  simp only [mem_localFun_iff, mem_proper_iff, ne_eq, compl_univ_iff, ← Set.ne_empty_iff_nonempty,
    _root_.mem_closure_iff]

/-- The **primal closure operator** $\mathrm{cl}^*(A) = A \cup A^\diamond(P)$ induced by a primal
`P : Primal X` on a topological space $X$. -/
def closure (P : Primal X) (A : Set X) : Set X :=
  A ∪ P.localFun A

/-- Definitional unfolding of `Primal.closure`. -/
lemma closure_def (P : Primal X) (A : Set X) : P.closure A = A ∪ P.localFun A := rfl

/-- Membership characterization of `Primal.closure`. -/
@[simp, grind =]
lemma mem_closure_iff {P : Primal X} {A : Set X} {x : X} :
    x ∈ P.closure A ↔ x ∈ A ∨ x ∈ P.localFun A := Iff.rfl

/-- Extensivity of the primal closure: $A \subseteq \mathrm{cl}^*(A)$. -/
lemma subset_closure (P : Primal X) (A : Set X) : A ⊆ P.closure A := subset_union_left

/-- For every primal `P : Primal X` on a topological space $X$, `P.closure` is a Kuratowski
closure operator on $X$. -/
theorem isKuratowskiClosureOp_closure (P : Primal X) :
    TopologicalSpace.IsKuratowskiClosureOp P.closure := by
  refine ⟨⟨?_, fun A ↦ P.subset_closure A, fun A B ↦ ?_⟩, fun A ↦ ?_⟩
  · simp [closure_def]
  · simp only [closure_def, localFun_union]
    ext x
    simp only [mem_union]
    tauto
  · simp only [closure_def, localFun_union]
    refine Subset.antisymm (union_subset Subset.rfl ?_) subset_union_left
    exact union_subset subset_union_right
      ((P.localFun_localFun_subset A).trans subset_union_right)

/-- The **primal topology** $\tau^\diamond(P)$ on $X$ induced by the Kuratowski closure operator
`P.closure`. -/
@[instance_reducible]
def topology (P : Primal X) : TopologicalSpace X :=
  TopologicalSpace.cechClosureTopology P.closure
    P.isKuratowskiClosureOp_closure.isCechClosureOp

/-- Definitional unfolding of `Primal.topology`. -/
lemma topology_def (P : Primal X) :
    P.topology =
      TopologicalSpace.cechClosureTopology P.closure
        P.isKuratowskiClosureOp_closure.isCechClosureOp := rfl

/-- A subset $s \subseteq X$ is open in `P.topology` if and only if $P.\mathrm{closure}(s^c) =
s^c$. -/
lemma isOpen_topology_iff (P : Primal X) (s : Set X) :
    @IsOpen X P.topology s ↔ P.closure sᶜ = sᶜ :=
  TopologicalSpace.isOpen_cechClosureTopology_iff _ s

/-- A subset $s \subseteq X$ is closed in `P.topology` if and only if $P.\mathrm{closure}(s) =
s$. -/
lemma isClosed_topology_iff (P : Primal X) (s : Set X) :
    @IsClosed X P.topology s ↔ P.closure s = s :=
  TopologicalSpace.isClosed_cechClosureTopology_iff _ s

/-- A subset $s \subseteq X$ is closed in `P.topology` if and only if
$P.\mathrm{closure}(s) \subseteq s$. -/
lemma isClosed_topology_iff_subset (P : Primal X) (s : Set X) :
    @IsClosed X P.topology s ↔ P.closure s ⊆ s :=
  TopologicalSpace.isClosed_cechClosureTopology_iff_subset _ s

/-- A subset $s \subseteq X$ is closed in `P.topology` if and only if
$P.\mathrm{localFun}(s) \subseteq s$. -/
lemma isClosed_topology_iff_localFun_subset (P : Primal X) (s : Set X) :
    @IsClosed X P.topology s ↔ P.localFun s ⊆ s := by
  rw [isClosed_topology_iff_subset, closure_def, union_subset_iff]
  exact and_iff_right Subset.rfl

/-- Topological closure in `P.topology` coincides with `P.closure`. -/
theorem closure_topology_eq (P : Primal X) (A : Set X) :
    @_root_.closure X P.topology A = P.closure A :=
  TopologicalSpace.closure_cechClosureTopology_eq P.isKuratowskiClosureOp_closure A

/-- Monotonicity of `Primal.topology`: if `P₁ ≤ P₂`, then `P₁.topology ≤ P₂.topology`. -/
lemma topology_mono : Monotone (topology (X := X)) := by
  intro P₁ P₂ hle
  refine TopologicalSpace.cechClosureTopology_mono _ _ fun A ↦ ?_
  exact union_subset subset_union_left fun x hx ↦
    Or.inr fun U hU hxU ↦ hle (hx U hU hxU)

/-- The primal topology `P.topology` is finer than the ambient topology on $X$
(`P.topology ≤ ‹TopologicalSpace X›`, i.e. every ambient open set is open in `P.topology`). -/
theorem topology_le (P : Primal X) : P.topology ≤ ‹TopologicalSpace X› := by
  intro U hU
  rw [isOpen_topology_iff, closure_def, union_eq_left]
  intro x hx
  by_contra hxUc
  rw [notMem_compl_iff] at hxUc
  have hmem := hx U hU hxUc
  rw [inter_compl_self, compl_empty] at hmem
  exact P.univ_notMem hmem

/-- Every subset open in the ambient topology on $X$ is open in `P.topology`. -/
lemma isOpen_topology_of_isOpen (P : Primal X) {U : Set X} (hU : IsOpen U) :
    @IsOpen X P.topology U :=
  P.topology_le U hU

/-- Every subset closed in the ambient topology on $X$ is closed in `P.topology`. -/
lemma isClosed_topology_of_isClosed (P : Primal X) {F : Set X} (hF : IsClosed F) :
    @IsClosed X P.topology F := by
  have hopen : @IsOpen X P.topology Fᶜ := P.isOpen_topology_of_isOpen hF.isOpen_compl
  let _ : TopologicalSpace X := P.topology
  exact isOpen_compl_iff.mp hopen

/-- On a $T_1$ topological space $X$, every singleton `{x}` is closed in `P.topology`. -/
lemma isClosed_singleton_topology_of_t1Space [T1Space X] (P : Primal X) (x : X) :
    @IsClosed X P.topology {x} :=
  P.isClosed_topology_of_isClosed isClosed_singleton

/-- For `Primal.proper X`, `Primal.closure` agrees with ambient topological closure. -/
theorem closure_proper_eq (A : Set X) : (proper X).closure A = _root_.closure A := by
  rw [closure_def, localFun_proper_eq_closure, union_eq_right]
  exact _root_.subset_closure

/-- For `Primal.proper X`, the induced primal topology `Primal.topology` coincides with the ambient
topology on $X$. -/
theorem topology_proper_eq : (proper X).topology = ‹TopologicalSpace X› := by
  rw [TopologicalSpace.ext_iff]
  intro s
  rw [isOpen_topology_iff, closure_proper_eq, closure_eq_iff_isClosed, isClosed_compl_iff]

/-- On any $T_1$ topological space $X$, `(Primal.infiniteCompl X).closure` coincides with ambient
topological closure. -/
theorem closure_infiniteCompl_eq_of_t1Space [T1Space X] (A : Set X) :
    (infiniteCompl X).closure A = _root_.closure A := by
  refine Subset.antisymm ?_ ?_
  · rw [← closure_proper_eq]
    exact union_subset subset_union_left fun x hx ↦
      Or.inr fun U hU hxU huniv ↦ (infiniteCompl X).univ_notMem (huniv ▸ hx U hU hxU)
  · intro x hx
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · refine Or.inr fun U hU hxU ↦ ?_
      rw [mem_infiniteCompl_iff, compl_compl]
      by_contra hfin
      have hfin' : (U ∩ A).Finite := not_infinite.mp hfin
      let V : Set X := U ∩ (U ∩ A)ᶜ
      have hV : IsOpen V := hU.inter hfin'.isClosed.isOpen_compl
      have hxV : x ∈ V := ⟨hxU, fun h ↦ hxA h.2⟩
      obtain ⟨y, hyV, hyA⟩ := _root_.mem_closure_iff.mp hx V hV hxV
      exact hyV.2 ⟨hyV.1, hyA⟩

/-- On any $T_1$ topological space $X$, `(Primal.infiniteCompl X).topology` coincides with the
ambient topology on $X$. -/
theorem topology_infiniteCompl_eq_of_t1Space [T1Space X] :
    (infiniteCompl X).topology = ‹TopologicalSpace X› := by
  rw [TopologicalSpace.ext_iff]
  intro s
  rw [isOpen_topology_iff, closure_infiniteCompl_eq_of_t1Space, closure_eq_iff_isClosed,
    isClosed_compl_iff]

end PrimalTopology

/-! ### Non-vacuity and separation witnesses on `ℝ` -/

section Witnesses

/-- On $\mathbb{R}$, the infinite-complement primal is distinct from `Primal.proper ℝ`,
witnessed by `{0}ᶜ` having finite complement `{0}`. -/
theorem infiniteCompl_ne_proper_real : infiniteCompl ℝ ≠ proper ℝ := by
  intro h
  have hmem : ({0} : Set ℝ)ᶜ ∈ proper ℝ := by
    rw [mem_proper_iff, ne_eq, compl_univ_iff]
    exact (singleton_nonempty 0).ne_empty
  rw [← h, mem_infiniteCompl_iff, compl_compl] at hmem
  exact hmem (finite_singleton 0)

/-- On $\mathbb{R}$, the infinite-complement primal is distinct from the bottom primal `⊥`,
witnessed by `∅ ∈ infiniteCompl ℝ`. -/
theorem infiniteCompl_ne_bot_real : infiniteCompl ℝ ≠ ⊥ := by
  intro h
  have hmem : (∅ : Set ℝ) ∈ infiniteCompl ℝ := by
    rw [mem_infiniteCompl_iff, compl_empty]
    exact infinite_univ
  rw [h] at hmem
  exact notMem_bot ∅ hmem

/-- On $\mathbb{R}$, the uncountable-complement primal is distinct from the bottom primal `⊥`,
witnessed by `∅ ∈ uncountableCompl ℝ`. -/
theorem uncountableCompl_ne_bot_real : uncountableCompl ℝ ≠ ⊥ := by
  intro h
  have hmem : (∅ : Set ℝ) ∈ uncountableCompl ℝ := by
    rw [mem_uncountableCompl_iff, compl_empty]
    exact not_countable_univ
  rw [h] at hmem
  exact notMem_bot ∅ hmem

/-- On $\mathbb{R}$, the uncountable-complement primal is distinct from the infinite-complement
primal, witnessed by `(Set.range ((↑) : ℕ → ℝ))ᶜ`. -/
theorem uncountableCompl_ne_infiniteCompl_real :
    uncountableCompl ℝ ≠ infiniteCompl ℝ := by
  intro h
  let A : Set ℝ := (Set.range ((↑) : ℕ → ℝ))ᶜ
  have hinf : A ∈ infiniteCompl ℝ := by
    rw [mem_infiniteCompl_iff]
    change (Set.range ((↑) : ℕ → ℝ))ᶜᶜ.Infinite
    rw [compl_compl]
    exact infinite_range_of_injective Nat.cast_injective
  have hcnt : A ∉ uncountableCompl ℝ := by
    rw [mem_uncountableCompl_iff, not_not]
    change (Set.range ((↑) : ℕ → ℝ))ᶜᶜ.Countable
    rw [compl_compl]
    exact countable_range ((↑) : ℕ → ℝ)
  exact hcnt (h ▸ hinf)

/-- On $\mathbb{R}$, the primal topology `(Primal.uncountableCompl ℝ).topology` is strictly
finer than the Euclidean topology (`<`): the countable set `Set.range (fun n : ℕ ↦ (1 : ℝ) /
(n + 1))` has empty primal local function and is therefore closed in
`(Primal.uncountableCompl ℝ).topology`, whereas $0$ lies in its Euclidean closure but not in
the set itself. -/
theorem topology_uncountableCompl_lt_real :
    (uncountableCompl ℝ).topology < (inferInstance : TopologicalSpace ℝ) := by
  refine lt_of_le_of_ne (topology_le (uncountableCompl ℝ)) fun heq ↦ ?_
  let A : Set ℝ := Set.range (fun n : ℕ ↦ (1 : ℝ) / (n + 1))
  have hclosed_primal : @IsClosed ℝ (uncountableCompl ℝ).topology A := by
    rw [isClosed_topology_iff_localFun_subset]
    have hnot : Aᶜ ∉ uncountableCompl ℝ := by
      rw [mem_uncountableCompl_iff, compl_compl, not_not]
      exact countable_range _
    rw [localFun_eq_empty_of_compl_notMem hnot]
    exact empty_subset A
  have hopen_primal : @IsOpen ℝ (uncountableCompl ℝ).topology Aᶜ :=
    @IsClosed.isOpen_compl _ (uncountableCompl ℝ).topology _ hclosed_primal
  have hopen_eucl : IsOpen Aᶜ := by
    rw [TopologicalSpace.ext_iff] at heq
    exact (heq Aᶜ).mp hopen_primal
  have hclosed_eucl : IsClosed A := isOpen_compl_iff.mp hopen_eucl
  have hmem_cl : (0 : ℝ) ∈ _root_.closure A := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨(1 : ℝ) / (n + 1), ⟨n, rfl⟩, ?_⟩
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]
    exact hn
  have hmem_A : (0 : ℝ) ∈ A := hclosed_eucl.closure_eq ▸ hmem_cl
  obtain ⟨n, hn⟩ := hmem_A
  have hpos : (0 : ℝ) < (1 : ℝ) / (n + 1) := by positivity
  linarith

end Witnesses

end Primal
