module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Covering.Quotient
public import TauCeti.Topology.Covering.IsFiniteCover
public import TauCeti.Topology.Sym.Basic

import PaperLib.Topology.Constructions.Sym.Basic
import PaperLib.Topology.Constructions.Sym.Incidence
import Mathlib.GroupTheory.Perm.Fin

/-!
# Collision Strata, Distinct-Point Count, and Configuration Space Coverings

This module filters the `n`-th symmetric power `Sym α n` by the cardinality of the underlying
support set of each unordered tuple, characterizes collision-free tuples and the ordered/unordered
configuration loci, establishes Hausdorff lower semicontinuity and converse Hausdorff criteria,
and constructs the regular `Equiv.Perm (Fin n)`-covering of the unordered configuration space.

1. **Ordered/unordered configuration spaces and distinct-point count
   (`PaperLib.Sym.orderedConfigSet`, `PaperLib.Sym.distinctCard`, `PaperLib.Sym.IsCollisionFree`,
   `PaperLib.Sym.configSet`, `PaperLib.Sym.configOfFn`)**: defined without decidability hypotheses
   via `Function.Injective` and `Nat.card {a : α // a ∈ s}`, with bounds `1 ≤ distinctCard s ≤ n`
   (for positive degree), equivalence with `(s : Multiset α).Nodup`, identification of
   `{s | distinctCard s = 1}` with `Set.range (Sym.replicate (n + 1))`, and complete saturation
   `(Sym.ofFn) ⁻¹' configSet α n = orderedConfigSet α n`.
2. **Lower semicontinuity and Hausdorff characterizations**: over `[T2Space α]`, superlevel sets
   `{s : Sym α n | k ≤ distinctCard s}` are open, sublevel sets `{s : Sym α n | distinctCard s ≤ k}`
   are closed, `configSet α n` and `orderedConfigSet α n` are open, and the fat diagonal
   `(configSet α n)ᶜ` is closed; conversely, openness of `{s : Sym α (n + 2) | 2 ≤ distinctCard s}`
   (and in particular of `configSet α 2`) is equivalent to `T2Space α`.
3. **Regular `Equiv.Perm (Fin n)`-covering of `configSet α n`**: unconditionally (without
   separation hypotheses), the restricted projection `PaperLib.Sym.configOfFn` is an open quotient
   map, a closed map, and a Bourbaki-proper map, and `Equiv.Perm (Fin n)` acts freely by
   homeomorphisms on `↥(orderedConfigSet α n)` so that every fibre is a single
   `Equiv.Perm (Fin n)`-torsor of cardinality `n!`; over `[T2Space α]`, `PaperLib.Sym.configOfFn` is
   a regular quotient covering map, covering map, local homeomorphism, and `TauCeti.IsFiniteCover`,
   and the ambient projection `Sym.ofFn` is evenly covered on `configSet α n`.

## Main declarations

- `PaperLib.Sym.orderedConfigSet`, `PaperLib.Sym.orderedConfigSet_def`,
  `PaperLib.Sym.mem_orderedConfigSet`: ordered configuration locus
  `{f : Fin n → α | Function.Injective f}`.
- `PaperLib.Sym.distinctCard`, `PaperLib.Sym.distinctCard_def`,
  `PaperLib.Sym.distinctCard_eq_card_toFinset`, `PaperLib.Sym.distinctCard_ofFn`,
  `PaperLib.Sym.distinctCard_nil`, `PaperLib.Sym.distinctCard_replicate_succ`,
  `PaperLib.Sym.distinctCard_le`, `PaperLib.Sym.one_le_distinctCard`: decidability-free
  distinct-point count and its combinatorial bounds.
- `PaperLib.Sym.IsCollisionFree`, `PaperLib.Sym.isCollisionFree_def`,
  `PaperLib.Sym.isCollisionFree_iff_distinctCard_eq`, `PaperLib.Sym.isCollisionFree_iff_nodup`,
  `PaperLib.Sym.isCollisionFree_ofFn`, `PaperLib.Sym.isCollisionFree_nil`,
  `PaperLib.Sym.isCollisionFree_one`, `PaperLib.Sym.not_isCollisionFree_replicate`: collision-free
  unordered tuples.
- `PaperLib.Sym.configSet`, `PaperLib.Sym.configSet_def`, `PaperLib.Sym.mem_configSet`,
  `PaperLib.Sym.distinctCard_eq_iff_mem_configSet`, `PaperLib.Sym.distinctCard_eq_one_iff`,
  `PaperLib.Sym.preimage_ofFn_configSet`, `PaperLib.Sym.image_ofFn_orderedConfigSet`,
  `PaperLib.Sym.configOfFn`, `PaperLib.Sym.configOfFn_def`, `PaperLib.Sym.coe_configOfFn`,
  `PaperLib.Sym.configOfFn_surjective`: unordered configuration locus, saturation under `Sym.ofFn`,
  and restricted projection.
- `PaperLib.Sym.isOpen_setOf_le_distinctCard`, `PaperLib.Sym.isClosed_setOf_distinctCard_le`,
  `PaperLib.Sym.isOpen_configSet`, `PaperLib.Sym.isOpen_orderedConfigSet`,
  `PaperLib.Sym.isClosed_compl_configSet`,
  `PaperLib.Sym.isOpen_setOf_two_le_distinctCard_succ_succ_iff`,
  `PaperLib.Sym.isOpen_configSet_two_iff`: lower semicontinuity of `PaperLib.Sym.distinctCard` and
  sharp Hausdorff equivalences.
- `PaperLib.Sym.continuous_configOfFn`, `PaperLib.Sym.isOpenMap_configOfFn`,
  `PaperLib.Sym.isOpenQuotientMap_configOfFn`, `PaperLib.Sym.isClosedMap_configOfFn`,
  `PaperLib.Sym.isProperMap_configOfFn`, `PaperLib.Sym.instMulActionPermOrderedConfigSet`,
  `PaperLib.Sym.coe_smul_orderedConfigSet`,
  `PaperLib.Sym.instContinuousConstSMulPermOrderedConfigSet`,
  `PaperLib.Sym.instIsCancelSMulPermOrderedConfigSet`,
  `PaperLib.Sym.configOfFn_eq_iff_mem_orbit`, `PaperLib.Sym.configOfFnFiberEquiv`,
  `PaperLib.Sym.configOfFnFiberEquiv_def`, `PaperLib.Sym.coe_configOfFnFiberEquiv_apply`,
  `PaperLib.Sym.natCard_configOfFn_fiber`: unconditional quotient, properness, free symmetric-group
  action, and `n!`-torsor fibres of `PaperLib.Sym.configOfFn`.
- `PaperLib.Sym.isQuotientCoveringMap_configOfFn`, `PaperLib.Sym.isCoveringMap_configOfFn`,
  `PaperLib.Sym.isLocalHomeomorph_configOfFn`, `PaperLib.Sym.isFiniteCover_configOfFn`,
  `PaperLib.Sym.isCoveringMapOn_ofFn_configSet`: Hausdorff regular covering properties.
- `PaperLib.Sym.exists_configSet_three_int`: domain-authentic positive and negative witness on `ℤ`
  in degree `3` with fibre cardinality `6`.
-/

public section

open Topology

namespace PaperLib.Sym

open _root_.Sym

/-! ### Ordered configuration space, distinct-point count, and collision-free locus -/

section Combinatorial

variable {α : Type*} {n : ℕ}

/-- The ordered configuration space `F_n(α)` of injective `n`-tuples `f : Fin n → α`. -/
def orderedConfigSet (α : Type*) (n : ℕ) : Set (Fin n → α) :=
  {f : Fin n → α | Function.Injective f}

/-- Definitional unfolding of `PaperLib.Sym.orderedConfigSet`. -/
theorem orderedConfigSet_def (α : Type*) (n : ℕ) :
    orderedConfigSet α n = {f : Fin n → α | Function.Injective f} := by
  rfl

/-- Membership in `PaperLib.Sym.orderedConfigSet α n` holds if and only if the tuple `f` is
injective. -/
@[simp, grind =]
theorem mem_orderedConfigSet {f : Fin n → α} :
    f ∈ orderedConfigSet α n ↔ Function.Injective f := by
  rfl

/-- The number of distinct elements in the underlying support set `{a : α // a ∈ s}` of an
unordered `n`-tuple `s : Sym α n`, defined without decidability assumptions on `α`. -/
noncomputable def distinctCard (s : Sym α n) : ℕ :=
  Nat.card {a : α // a ∈ s}

/-- Definitional unfolding of `PaperLib.Sym.distinctCard`. -/
theorem distinctCard_def (s : Sym α n) :
    distinctCard s = Nat.card {a : α // a ∈ s} := by
  rfl

private lemma finite_subtype_mem (s : Sym α n) : Finite {a : α // a ∈ s} := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  exact Finite.of_equiv ↥(Set.range f) (Equiv.subtypeEquivRight fun _ ↦ mem_ofFn).symm

/-- Under `[DecidableEq α]`, `PaperLib.Sym.distinctCard s` coincides with the cardinality of the
deduplicated support finset `(s : Multiset α).toFinset`. -/
@[simp, grind =]
theorem distinctCard_eq_card_toFinset [DecidableEq α] (s : Sym α n) :
    distinctCard s = (s : Multiset α).toFinset.card := by
  rw [distinctCard_def]
  exact Nat.subtype_card (s : Multiset α).toFinset fun _ ↦ by simp

/-- On an ordered presentation `Sym.ofFn f`, `PaperLib.Sym.distinctCard` equals
`Nat.card (Set.range f)`. -/
@[simp high, grind =]
theorem distinctCard_ofFn (f : Fin n → α) :
    distinctCard (ofFn f) = Nat.card (Set.range f) := by
  rw [distinctCard_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_ofFn)

/-- The empty unordered tuple `Sym.nil` has `0` distinct points. -/
@[simp high]
theorem distinctCard_nil : distinctCard (Sym.nil : Sym α 0) = 0 := by
  rw [distinctCard_def]
  exact @Nat.card_of_isEmpty {a : α // a ∈ (Sym.nil : Sym α 0)} ⟨fun ⟨_, h⟩ ↦ by simp at h⟩

/-- Any positive-degree diagonal tuple `Sym.replicate (n + 1) a` has `1` distinct point. -/
@[simp high]
theorem distinctCard_replicate_succ (n : ℕ) (a : α) :
    distinctCard (Sym.replicate (n + 1) a) = 1 := by
  rw [replicate_eq_ofFn, distinctCard_ofFn, Set.range_const, Nat.card_unique]

/-- Every unordered `n`-tuple has at most `n` distinct points. -/
theorem distinctCard_le (s : Sym α n) : distinctCard s ≤ n := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  rw [distinctCard_ofFn]
  exact (Nat.card_le_card_of_surjective (Set.rangeFactorization f)
    Set.rangeFactorization_surjective).trans_eq (Nat.card_fin n)

/-- Every positive-degree unordered tuple `s : Sym α (n + 1)` has at least `1` distinct point. -/
theorem one_le_distinctCard (s : Sym α (n + 1)) : 1 ≤ distinctCard s := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  rw [distinctCard_ofFn]
  have : Nonempty (Set.range f) := ⟨⟨f 0, 0, rfl⟩⟩
  exact Nat.succ_le_of_lt Nat.card_pos

/-- An unordered `n`-tuple `s : Sym α n` is collision-free if its distinct-point count equals `n`.
-/
def IsCollisionFree (s : Sym α n) : Prop :=
  distinctCard s = n

/-- Definitional unfolding of `PaperLib.Sym.IsCollisionFree`. -/
theorem isCollisionFree_def (s : Sym α n) :
    IsCollisionFree s = (distinctCard s = n) := by
  rfl

/-- An unordered `n`-tuple is collision-free if and only if its distinct-point count equals `n`. -/
theorem isCollisionFree_iff_distinctCard_eq {s : Sym α n} :
    IsCollisionFree s ↔ distinctCard s = n := by
  rfl

/-- An ordered presentation `Sym.ofFn f` is collision-free if and only if `f` is injective. -/
@[simp high, grind =]
theorem isCollisionFree_ofFn {f : Fin n → α} :
    IsCollisionFree (ofFn f) ↔ Function.Injective f := by
  rw [isCollisionFree_iff_distinctCard_eq, distinctCard_ofFn]
  refine ⟨fun h ↦ ?_, fun hf ↦ by rw [Nat.card_range_of_injective hf, Nat.card_fin]⟩
  have hbij : Function.Bijective (Set.rangeFactorization f) :=
    Set.rangeFactorization_surjective.bijective_of_nat_card_le (by rw [Nat.card_fin, h])
  exact Subtype.val_injective.comp hbij.injective

/-- An unordered `n`-tuple is collision-free if and only if its underlying multiset has no duplicate
entries. -/
@[simp low, grind =]
theorem isCollisionFree_iff_nodup {s : Sym α n} :
    IsCollisionFree s ↔ (s : Multiset α).Nodup := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  rw [isCollisionFree_ofFn, coe_ofFn, Multiset.coe_nodup, List.nodup_ofFn]

/-- The empty unordered tuple `Sym.nil` is collision-free. -/
@[simp high]
theorem isCollisionFree_nil : IsCollisionFree (Sym.nil : Sym α 0) := by
  rw [isCollisionFree_iff_distinctCard_eq, distinctCard_nil]

/-- Every unordered `1`-tuple `s : Sym α 1` is collision-free. -/
@[simp high]
theorem isCollisionFree_one (s : Sym α 1) : IsCollisionFree s := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  rw [isCollisionFree_ofFn]
  exact Function.injective_of_subsingleton f

/-- In degree `n + 2`, no diagonal tuple `Sym.replicate (n + 2) a` is collision-free. -/
theorem not_isCollisionFree_replicate (n : ℕ) (a : α) :
    ¬ IsCollisionFree (Sym.replicate (n + 2) a) := by
  rw [isCollisionFree_iff_distinctCard_eq, distinctCard_replicate_succ]
  omega

/-- The unordered configuration space `C_n(α)` of collision-free unordered `n`-tuples in `α`. -/
def configSet (α : Type*) (n : ℕ) : Set (Sym α n) :=
  {s : Sym α n | IsCollisionFree s}

/-- Definitional unfolding of `PaperLib.Sym.configSet`. -/
theorem configSet_def (α : Type*) (n : ℕ) :
    configSet α n = {s : Sym α n | IsCollisionFree s} := by
  rfl

/-- Membership in `PaperLib.Sym.configSet α n` holds if and only if the tuple `s` is
collision-free. -/
@[simp, grind =]
theorem mem_configSet {s : Sym α n} :
    s ∈ configSet α n ↔ IsCollisionFree s := by
  rfl

/-- An unordered `n`-tuple has `n` distinct points if and only if it belongs to
`PaperLib.Sym.configSet α n`. -/
theorem distinctCard_eq_iff_mem_configSet {s : Sym α n} :
    distinctCard s = n ↔ s ∈ configSet α n := by
  rfl

/-- A positive-degree unordered tuple `s : Sym α (n + 1)` has distinct-point count `1` if and only
if it lies in the diagonal image `Set.range (Sym.replicate (n + 1))`. -/
theorem distinctCard_eq_one_iff {s : Sym α (n + 1)} :
    distinctCard s = 1 ↔ s ∈ Set.range (Sym.replicate (n + 1)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨f, rfl⟩ := ofFn_surjective s
    rw [distinctCard_ofFn, Nat.card_eq_one_iff_exists] at h
    obtain ⟨x₀, hx₀⟩ := h
    refine ⟨x₀.val, ?_⟩
    rw [replicate_eq_ofFn]
    exact congrArg ofFn (funext fun i ↦ (congrArg Subtype.val (hx₀ ⟨f i, i, rfl⟩)).symm)
  · rintro ⟨a, rfl⟩
    exact distinctCard_replicate_succ n a

/-- Complete saturation of `PaperLib.Sym.orderedConfigSet α n` over `PaperLib.Sym.configSet α n`
along `Sym.ofFn`. -/
@[simp]
theorem preimage_ofFn_configSet :
    (ofFn : (Fin n → α) → Sym α n) ⁻¹' configSet α n = orderedConfigSet α n := by
  ext f
  simp

/-- The image of `PaperLib.Sym.orderedConfigSet α n` under `Sym.ofFn` is
`PaperLib.Sym.configSet α n`. -/
@[simp]
theorem image_ofFn_orderedConfigSet :
    (ofFn : (Fin n → α) → Sym α n) '' orderedConfigSet α n = configSet α n := by
  rw [← preimage_ofFn_configSet, ofFn_surjective.image_preimage]

/-- The restricted projection `q_n : F_n(α) → C_n(α)` sending an injective `n`-tuple to its
underlying collision-free unordered `n`-tuple. -/
def configOfFn (p : ↥(orderedConfigSet α n)) : ↥(configSet α n) :=
  ⟨ofFn p.val, mem_configSet.mpr (isCollisionFree_ofFn.mpr (mem_orderedConfigSet.mp p.property))⟩

/-- Definitional unfolding of `PaperLib.Sym.configOfFn`. -/
theorem configOfFn_def (p : ↥(orderedConfigSet α n)) :
    configOfFn p =
      ⟨ofFn p.val, mem_configSet.mpr (isCollisionFree_ofFn.mpr
          (mem_orderedConfigSet.mp p.property))⟩ := by
  rfl

/-- Coercing `PaperLib.Sym.configOfFn p` to `Sym α n` recovers `Sym.ofFn p.1`. -/
@[simp, grind =]
theorem coe_configOfFn (p : ↥(orderedConfigSet α n)) :
    (configOfFn p : Sym α n) = ofFn p.val := by
  rfl

/-- The restricted projection `PaperLib.Sym.configOfFn` is surjective onto
`PaperLib.Sym.configSet α n`. -/
theorem configOfFn_surjective :
    Function.Surjective (configOfFn (α := α) (n := n)) := by
  rintro ⟨s, hs⟩
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  exact ⟨⟨f, mem_orderedConfigSet.mpr (isCollisionFree_ofFn.mp (mem_configSet.mp hs))⟩, rfl⟩

end Combinatorial

/-! ### Lower semicontinuity of `PaperLib.Sym.distinctCard` and Hausdorff criteria -/

section Semicontinuity

variable {α : Type*} [TopologicalSpace α] {n : ℕ}

/-- Lower semicontinuity of `PaperLib.Sym.distinctCard`: over a Hausdorff space `α`, the superlevel
locus `{s : Sym α n | k ≤ distinctCard s}` is open in `Sym α n` for every `k : ℕ`. -/
theorem isOpen_setOf_le_distinctCard [T2Space α] (k : ℕ) :
    IsOpen {s : Sym α n | k ≤ distinctCard s} := by
  cases k with
  | zero =>
    convert isOpen_univ using 1
    exact Set.eq_univ_of_forall fun _ ↦ Nat.zero_le _
  | succ k' =>
    rw [isOpen_iff_forall_mem_open]
    intro s hs
    rw [Set.mem_ofPred_eq] at hs
    have hcard_ne : Nat.card {a : α // a ∈ s} ≠ 0 := by
      rw [← distinctCard_def]
      omega
    let e := (Nat.equivFinOfCardPos hcard_ne).symm
    let x : Fin (k' + 1) → {a : α // a ∈ s} :=
      fun i ↦ e (Fin.castLE (by rwa [← distinctCard_def]) i)
    have hx_inj : Function.Injective (fun i ↦ (x i : α)) :=
      Subtype.val_injective.comp (e.injective.comp (Fin.castLE_injective _))
    obtain ⟨U, hU_open, hU_disj⟩ := (Set.finite_range (fun i ↦ (x i : α))).t2_separation
    refine ⟨⋂ i : Fin (k' + 1), {w : Sym α n | ∃ a ∈ w, a ∈ U (x i)}, ?_, ?_, ?_⟩
    · intro w hw
      rw [Set.mem_iInter] at hw
      choose y hyw hyU using hw
      have := finite_subtype_mem w
      rw [Set.mem_ofPred_eq, distinctCard_def]
      have hinj :
          Function.Injective (fun i : Fin (k' + 1) ↦ (⟨y i, hyw i⟩ : {a : α // a ∈ w})) := by
        intro i j hij
        have hyij : y i = y j := congrArg Subtype.val hij
        by_contra hne
        have hdisj : Disjoint (U (x i)) (U (x j)) :=
          hU_disj ⟨i, rfl⟩ ⟨j, rfl⟩ (hx_inj.ne hne)
        exact Set.disjoint_left.mp hdisj (hyU i) (hyij ▸ hyU j)
      simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ hinj
    · exact isOpen_iInter_of_finite fun i ↦ isOpen_setOf_exists_mem (hU_open (x i)).2
    · exact Set.mem_iInter.mpr fun i ↦ ⟨(x i : α), (x i).property, (hU_open (x i)).1⟩

/-- Over a Hausdorff space `α`, the sublevel collision stratum
`{s : Sym α n | distinctCard s ≤ k}` is closed in `Sym α n` for every `k : ℕ`. -/
theorem isClosed_setOf_distinctCard_le [T2Space α] (k : ℕ) :
    IsClosed {s : Sym α n | distinctCard s ≤ k} := by
  have hcompl :
      {s : Sym α n | distinctCard s ≤ k} = {s : Sym α n | k + 1 ≤ distinctCard s}ᶜ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    omega
  rw [hcompl]
  exact (isOpen_setOf_le_distinctCard (k + 1)).isClosed_compl

/-- Over a Hausdorff space `α`, the unordered configuration locus `PaperLib.Sym.configSet α n` is
open in `Sym α n`. -/
theorem isOpen_configSet [T2Space α] : IsOpen (configSet α n) := by
  have heq : configSet α n = {s : Sym α n | n ≤ distinctCard s} := by
    ext s
    simp only [mem_configSet, isCollisionFree_iff_distinctCard_eq, Set.mem_ofPred_eq]
    have hle := distinctCard_le s
    omega
  rw [heq]
  exact isOpen_setOf_le_distinctCard n

/-- Over a Hausdorff space `α`, the ordered configuration locus `PaperLib.Sym.orderedConfigSet α n`
is open in `Fin n → α`. -/
theorem isOpen_orderedConfigSet [T2Space α] : IsOpen (orderedConfigSet α n) := by
  rw [← preimage_ofFn_configSet]
  exact isOpen_configSet.preimage continuous_ofFn

/-- Over a Hausdorff space `α`, the fat diagonal `(PaperLib.Sym.configSet α n)ᶜ` is closed in
`Sym α n`. -/
theorem isClosed_compl_configSet [T2Space α] : IsClosed (configSet α n)ᶜ :=
  isOpen_configSet.isClosed_compl

/-- In degree `n + 2`, the locus `{s : Sym α (n + 2) | 2 ≤ distinctCard s}` of non-diagonal tuples
is open in `Sym α (n + 2)` if and only if `α` is Hausdorff. -/
theorem isOpen_setOf_two_le_distinctCard_succ_succ_iff :
    IsOpen {s : Sym α (n + 2) | 2 ≤ distinctCard s} ↔ T2Space α := by
  rw [← isClosed_compl_iff, ← isClosed_range_replicate_succ_succ_iff (α := α) (n := n)]
  suffices {s : Sym α (n + 2) | 2 ≤ distinctCard s}ᶜ = Set.range (Sym.replicate (n + 2)) by
    rw [this]
  ext s
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq, ← distinctCard_eq_one_iff]
  have h1 := one_le_distinctCard s
  omega

/-- The unordered two-point configuration space `PaperLib.Sym.configSet α 2` is open in `Sym α 2`
if and only if `α` is Hausdorff. -/
theorem isOpen_configSet_two_iff : IsOpen (configSet α 2) ↔ T2Space α := by
  have heq : configSet α 2 = {s : Sym α 2 | 2 ≤ distinctCard s} := by
    ext s
    simp only [mem_configSet, isCollisionFree_iff_distinctCard_eq, Set.mem_ofPred_eq]
    have hle := distinctCard_le s
    omega
  rw [heq]
  exact isOpen_setOf_two_le_distinctCard_succ_succ_iff (n := 0)

end Semicontinuity

/-! ### Regular symmetric-group covering of unordered configuration space -/

section PermAction

variable {α : Type*} {n : ℕ}

/-- Left action of the symmetric group `Equiv.Perm (Fin n)` on `↥(orderedConfigSet α n)` by
reindexing `σ • p = ⟨p.1 ∘ ⇑(σ⁻¹), ...⟩`. -/
instance instMulActionPermOrderedConfigSet :
    MulAction (Equiv.Perm (Fin n)) ↥(orderedConfigSet α n) where
  smul σ p :=
    ⟨p.val ∘ ⇑(σ⁻¹), mem_orderedConfigSet.mpr ((mem_orderedConfigSet.mp p.property).comp
        (σ⁻¹).injective)⟩
  one_smul p := Subtype.ext <| funext fun _ ↦ rfl
  mul_smul σ τ p := Subtype.ext <| funext fun i ↦ by
    change p.val ((σ * τ)⁻¹ i) = p.val (τ⁻¹ (σ⁻¹ i))
    rw [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]

/-- Coercing the reindexing action `σ • p` to `Fin n → α` yields `p.1 ∘ ⇑(σ⁻¹)`. -/
@[simp, grind =]
theorem coe_smul_orderedConfigSet (σ : Equiv.Perm (Fin n)) (p : ↥(orderedConfigSet α n)) :
    ((σ • p : ↥(orderedConfigSet α n)) : Fin n → α) = p.val ∘ ⇑(σ⁻¹) := by
  rfl

/-- The reindexing action of `Equiv.Perm (Fin n)` on `↥(orderedConfigSet α n)` is free. -/
instance instIsCancelSMulPermOrderedConfigSet :
    IsCancelSMul (Equiv.Perm (Fin n)) ↥(orderedConfigSet α n) where
  right_cancel' σ τ p h := by
    have hcoe : p.val ∘ ⇑(σ⁻¹) = p.val ∘ ⇑(τ⁻¹) := congrArg Subtype.val h
    have hinv : σ⁻¹ = τ⁻¹ := by
      ext i
      exact congrArg Fin.val ((mem_orderedConfigSet.mp p.property) (congrFun hcoe i))
    exact inv_injective hinv

/-- Two ordered configurations map to the same unordered configuration under
`PaperLib.Sym.configOfFn` if and only if they lie in the same `Equiv.Perm (Fin n)`-orbit. -/
theorem configOfFn_eq_iff_mem_orbit {p q : ↥(orderedConfigSet α n)} :
    configOfFn p = configOfFn q ↔ p ∈ MulAction.orbit (Equiv.Perm (Fin n)) q := by
  rw [Subtype.ext_iff, coe_configOfFn, coe_configOfFn, eq_comm, ofFn_eq_ofFn_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ⁻¹, Subtype.ext (by simpa only [coe_smul_orderedConfigSet, inv_inv] using hσ)⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨σ⁻¹, rfl⟩

/-- Explicit `Equiv.Perm (Fin n)`-torsor bijection onto the point-fibre of `PaperLib.Sym.configOfFn`
over `PaperLib.Sym.configOfFn p`. -/
noncomputable def configOfFnFiberEquiv (p : ↥(orderedConfigSet α n)) :
    Equiv.Perm (Fin n) ≃ (configOfFn ⁻¹' {configOfFn p}) :=
  Equiv.ofBijective
    (fun σ ↦ ⟨σ • p, configOfFn_eq_iff_mem_orbit.mpr (MulAction.mem_orbit p σ)⟩)
    ⟨fun σ τ h ↦ IsCancelSMul.right_cancel σ τ p (congrArg Subtype.val h),
      fun ⟨q, hq⟩ ↦ by
        obtain ⟨σ, rfl⟩ := configOfFn_eq_iff_mem_orbit.mp hq
        exact ⟨σ, rfl⟩⟩

/-- Definitional unfolding of `PaperLib.Sym.configOfFnFiberEquiv`. -/
theorem configOfFnFiberEquiv_def (p : ↥(orderedConfigSet α n)) :
    configOfFnFiberEquiv p = Equiv.ofBijective
      (fun σ ↦ ⟨σ • p, configOfFn_eq_iff_mem_orbit.mpr (MulAction.mem_orbit p σ)⟩)
      ⟨fun σ τ h ↦ IsCancelSMul.right_cancel σ τ p (congrArg Subtype.val h),
        fun ⟨q, hq⟩ ↦ by
          obtain ⟨σ, rfl⟩ := configOfFn_eq_iff_mem_orbit.mp hq
          exact ⟨σ, rfl⟩⟩ := by
  rfl

/-- Coercing `PaperLib.Sym.configOfFnFiberEquiv p σ` into `↥(orderedConfigSet α n)` yields
`σ • p`. -/
@[simp, grind =]
theorem coe_configOfFnFiberEquiv_apply (p : ↥(orderedConfigSet α n)) (σ : Equiv.Perm (Fin n)) :
    ((configOfFnFiberEquiv p σ : ↥(configOfFn ⁻¹' {configOfFn p})) : ↥(orderedConfigSet α n)) =
      σ • p := by
  exact congrArg Subtype.val (Equiv.ofBijective_apply _ _ σ)

/-- Every point-fibre of `PaperLib.Sym.configOfFn` has exact cardinality `n!`. -/
theorem natCard_configOfFn_fiber (s : ↥(configSet α n)) :
    Nat.card (configOfFn ⁻¹' {s}) = n.factorial := by
  obtain ⟨p, rfl⟩ := configOfFn_surjective s
  rw [← Nat.card_congr (configOfFnFiberEquiv p), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

end PermAction

section UnconditionalQuotient

variable {α : Type*} [TopologicalSpace α] {n : ℕ}

/-- The restricted projection `PaperLib.Sym.configOfFn` is continuous without separation hypotheses
on `α`. -/
@[continuity, fun_prop]
theorem continuous_configOfFn : Continuous (configOfFn (α := α) (n := n)) :=
  (continuous_ofFn.comp continuous_subtypeVal).subtype_mk _

/-- Unconditionally (without separation hypotheses on `α`), `PaperLib.Sym.configOfFn` is an open
map. -/
theorem isOpenMap_configOfFn : IsOpenMap (configOfFn (α := α) (n := n)) := by
  rintro U ⟨V, hV_open, rfl⟩
  refine ⟨ofFn '' V, isOpenMap_ofFn V hV_open, ?_⟩
  ext ⟨s, hs⟩
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨f, hfV, rfl⟩
    exact ⟨⟨f, mem_orderedConfigSet.mpr (isCollisionFree_ofFn.mp (mem_configSet.mp hs))⟩, hfV, rfl⟩
  · rintro ⟨p, hpV, hp_eq⟩
    exact ⟨p.val, hpV, congrArg Subtype.val hp_eq⟩

/-- Unconditionally (without separation hypotheses on `α`), `PaperLib.Sym.configOfFn` is an open
quotient map. -/
theorem isOpenQuotientMap_configOfFn : IsOpenQuotientMap (configOfFn (α := α) (n := n)) :=
  ⟨configOfFn_surjective, continuous_configOfFn, isOpenMap_configOfFn⟩

/-- Unconditionally (without separation hypotheses on `α`), `PaperLib.Sym.configOfFn` is a closed
map. -/
theorem isClosedMap_configOfFn : IsClosedMap (configOfFn (α := α) (n := n)) := by
  intro K hK
  obtain ⟨F, hF_closed, rfl⟩ := isClosed_induced_iff.mp hK
  refine isClosed_induced_iff.mpr ⟨ofFn '' F, isClosedMap_ofFn F hF_closed, ?_⟩
  ext ⟨s, hs⟩
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨f, hfF, rfl⟩
    exact ⟨⟨f, mem_orderedConfigSet.mpr (isCollisionFree_ofFn.mp (mem_configSet.mp hs))⟩, hfF, rfl⟩
  · rintro ⟨p, hpF, hp_eq⟩
    exact ⟨p.val, hpF, congrArg Subtype.val hp_eq⟩

/-- Unconditionally (without separation hypotheses on `α`), `PaperLib.Sym.configOfFn` is a
Bourbaki-proper map. -/
theorem isProperMap_configOfFn : IsProperMap (configOfFn (α := α) (n := n)) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_configOfFn, isClosedMap_configOfFn, fun s ↦ ?_⟩
  obtain ⟨p, rfl⟩ := configOfFn_surjective s
  have hfin : (configOfFn ⁻¹' {configOfFn p}).Finite :=
    Set.finite_coe_iff.mpr (Finite.of_equiv _ (configOfFnFiberEquiv p))
  exact hfin.isCompact

/-- The reindexing action of `Equiv.Perm (Fin n)` on `↥(orderedConfigSet α n)` acts by continuous
maps (hence by homeomorphisms). -/
instance instContinuousConstSMulPermOrderedConfigSet :
    ContinuousConstSMul (Equiv.Perm (Fin n)) ↥(orderedConfigSet α n) where
  continuous_const_smul σ :=
    ((Pi.continuous_precomp ⇑(σ⁻¹)).comp continuous_subtypeVal).subtype_mk _

end UnconditionalQuotient

section HausdorffCovering

variable {α : Type*} [TopologicalSpace α] [T2Space α] {n : ℕ}

/-- Over a Hausdorff space `α`, `PaperLib.Sym.configOfFn` is a regular
`Equiv.Perm (Fin n)`-quotient covering map. -/
theorem isQuotientCoveringMap_configOfFn :
    IsQuotientCoveringMap (configOfFn (α := α) (n := n)) (Equiv.Perm (Fin n)) where
  __ := isOpenQuotientMap_configOfFn.isQuotientMap
  apply_eq_iff_mem_orbit := configOfFn_eq_iff_mem_orbit
  disjoint p := by
    obtain ⟨V, hV_open, hV_disj⟩ := (Set.finite_range p.val).t2_separation
    let U : Set ↥(orderedConfigSet α n) := {q | ∀ i : Fin n, q.val i ∈ V (p.val i)}
    have hU_open : IsOpen U := by
      have hU_eq : U = ⋂ i : Fin n, ((fun f : Fin n → α ↦ f i) ∘ Subtype.val) ⁻¹' V (p.val i) := by
        ext q
        simp [U]
      rw [hU_eq]
      exact isOpen_iInter_of_finite fun i ↦
        (hV_open (p.val i)).2.preimage ((continuous_apply i).comp continuous_subtypeVal)
    have hpU : p ∈ U := fun i ↦ (hV_open (p.val i)).1
    refine ⟨U, hU_open.mem_nhds hpU, fun σ hσ ↦ ?_⟩
    obtain ⟨_, ⟨q, hqU, rfl⟩, hσqU⟩ := hσ
    apply Equiv.ext
    intro i
    simp only [Equiv.Perm.one_apply]
    by_contra hne
    have hne_inv : σ⁻¹ i ≠ i := fun h ↦ hne ((σ.apply_symm_apply i).symm.trans (congrArg σ h)).symm
    have hdisj : Disjoint (V (p.val i)) (V (p.val (σ⁻¹ i))) :=
      hV_disj ⟨i, rfl⟩ ⟨σ⁻¹ i, rfl⟩ ((mem_orderedConfigSet.mp p.property).ne hne_inv.symm)
    exact Set.disjoint_left.mp hdisj (hσqU i) (hqU (σ⁻¹ i))

/-- Over a Hausdorff space `α`, `PaperLib.Sym.configOfFn` is a covering map. -/
theorem isCoveringMap_configOfFn : IsCoveringMap (configOfFn (α := α) (n := n)) :=
  isQuotientCoveringMap_configOfFn.isCoveringMap

/-- Over a Hausdorff space `α`, `PaperLib.Sym.configOfFn` is a local homeomorphism. -/
theorem isLocalHomeomorph_configOfFn : IsLocalHomeomorph (configOfFn (α := α) (n := n)) :=
  isQuotientCoveringMap_configOfFn.isLocalHomeomorph

/-- Over a Hausdorff space `α`, `PaperLib.Sym.configOfFn` is a surjective finite cover of degree
`n!`. -/
theorem isFiniteCover_configOfFn : TauCeti.IsFiniteCover (configOfFn (α := α) (n := n)) where
  isCoveringMap := isCoveringMap_configOfFn
  surjective := configOfFn_surjective
  finite_fiber s := by
    obtain ⟨p, rfl⟩ := configOfFn_surjective s
    exact Finite.of_equiv _ (configOfFnFiberEquiv p)

/-- Over a Hausdorff space `α`, the ambient quotient projection `Sym.ofFn` is evenly covered at
every point of `PaperLib.Sym.configSet α n` (`IsCoveringMapOn`). -/
theorem isCoveringMapOn_ofFn_configSet :
    IsCoveringMapOn (ofFn : (Fin n → α) → Sym α n) (configSet α n) := by
  refine IsCoveringMapOn.of_isCoveringMap_restrictPreimage (configSet α n) isOpen_configSet
    (isOpen_configSet.preimage continuous_ofFn) ?_
  have heq : (configSet α n).restrictPreimage (ofFn : (Fin n → α) → Sym α n) =
      configOfFn ∘ ⇑(Homeomorph.setCongr preimage_ofFn_configSet) := by
    ext ⟨f, hf⟩
    rfl
  rw [heq]
  exact isCoveringMap_configOfFn.comp_homeomorph (Homeomorph.setCongr preimage_ofFn_configSet)

end HausdorffCovering

/-! ### Domain-authentic non-vacuity and non-tautology witness -/

/-- Non-vacuity and non-tautology witness on `ℤ` in degree `3`: `![0, 1, 2]` belongs to
`PaperLib.Sym.orderedConfigSet ℤ 3`, its unordered image belongs to `PaperLib.Sym.configSet ℤ 3`
with `PaperLib.Sym.configOfFn` fibre of exact cardinality `3! = 6`, whereas `![0, 0, 1]` has a
collision and belongs to neither `PaperLib.Sym.orderedConfigSet ℤ 3` nor (under `Sym.ofFn`)
`PaperLib.Sym.configSet ℤ 3`. -/
theorem exists_configSet_three_int :
    let f : Fin 3 → ℤ := ![0, 1, 2]
    let g : Fin 3 → ℤ := ![0, 0, 1]
    ∃ hf : f ∈ orderedConfigSet ℤ 3,
      ofFn f ∈ configSet ℤ 3 ∧
      Nat.card (configOfFn ⁻¹' {configOfFn ⟨f, hf⟩}) = 6 ∧
      g ∉ orderedConfigSet ℤ 3 ∧
      ofFn g ∉ configSet ℤ 3 := by
  dsimp only
  have hf : (![0, 1, 2] : Fin 3 → ℤ) ∈ orderedConfigSet ℤ 3 := by
    rw [mem_orderedConfigSet]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨hf, ?_, ?_, ?_, ?_⟩
  · rwa [mem_configSet, isCollisionFree_ofFn, ← mem_orderedConfigSet]
  · rw [natCard_configOfFn_fiber]
    rfl
  · rw [mem_orderedConfigSet]
    intro hg
    have h01 : (0 : Fin 3) = 1 := hg (rfl : (![0, 0, 1] : Fin 3 → ℤ) 0 = ![0, 0, 1] 1)
    omega
  · rw [mem_configSet, isCollisionFree_ofFn]
    intro hg
    have h01 : (0 : Fin 3) = 1 := hg (rfl : (![0, 0, 1] : Fin 3 → ℤ) 0 = ![0, 0, 1] 1)
    omega

end PaperLib.Sym
