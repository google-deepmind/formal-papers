module

public import Mathlib.Data.Fintype.Order
public import Mathlib.Topology.Bases

/-!
# Neighborhood Presentations and Join-Axiomatized Suplattices

This module develops two foundational constructions of formal topology in the predicative framework
of Sambin and Battilotti--Sambin:

1. **Concrete neighborhood presentations**: a family `N : S → Set X` (or equivalently a forcing
   relation `R : X → S → Prop` via `FormalTopology.nbhdEquivRel`) satisfies covering `(B₁)` and
   intersection refinement `(B₂)` (`IsNeighborhoodPresentation N`) if and only if `Set.range N` is
   a topological basis for `neighborhoodTopology N`.
2. **Join-axiomatized suplattices**: an infinitary join `join : Set L → L` satisfying the singleton
   law `join {x} = x` and arbitrary associativity `join (join '' ℱ) = join (⋃₀ ℱ)`
   (`IsJoinSuplatticeOp join`) uniquely determines a `CompleteLattice L`, yielding
   `completeLatticeEquivJoinSuplatticeOp`.

## Main declarations

- `ForcesSet`, `extOfRel`, `extSetOfRel`, `relOfNbhd`, `nbhdEquivRel`, `nbhdDown`: forcing,
  extensions, equivalence `(S → Set X) ≃ (X → S → Prop)`, and downward refinement $a \downarrow b$.
- `IsNeighborhoodPresentation`, `isNeighborhoodPresentation_iff_sUnion`,
  `isNeighborhoodPresentation_iff_nbhdDown`, `isNeighborhoodPresentation_extOfRel_iff`:
  neighborhood presentation predicate and its union/relational reformulations.
- `neighborhoodTopology`, `IsNeighborhoodPresentation.isTopologicalBasis_range`,
  `isNeighborhoodPresentation_iff_isTopologicalBasis_range`, `isOpen_nbhd`, `isOpen_extSetOfRel`,
  `isOpen_iff_exists_extSetOfRel`: generated topology, basis equivalence, and open sets.
- `IsJoinSuplatticeOp`, `isJoinSuplatticeOp_iff_indexed`, `JoinLe`, `JoinSubsetLe`,
  `JoinElemCovers`: Battilotti--Sambin join axioms and induced orders and cover relation.
- `IsJoinSuplatticeOp.toPartialOrder`, `IsJoinSuplatticeOp.isLUB_join`,
  `IsJoinSuplatticeOp.toCompleteLattice`, `isJoinSuplatticeOp_sSup`,
  `completeLatticeEquivJoinSuplatticeOp`: equivalence with `CompleteLattice L`.
- Nontrivial witnesses: `isNeighborhoodPresentation_ici_int`,
  `not_isNeighborhoodPresentation_missing_point`, `covering_two_intervals_fin_three`,
  `not_isNeighborhoodPresentation_two_intervals_fin_three`, `isJoinSuplatticeOp_sSup_fin_two`,
  `isJoinSuplatticeOp_sSup_set_int`, `sUnion_const_fin_two`,
  `not_isJoinSuplatticeOp_const_fin_two`, `exists_singleton_not_isJoinSuplatticeOp_fin_three`.
-/

@[expose] public section

namespace FormalTopology

/-! ## Concrete neighborhood presentations -/

section NeighborhoodPresentation

variable {X S : Type*}

/-- Point-to-subset forcing relation: `x : X` forces `U : Set S` under `R : X → S → Prop`
if `x` forces some observable `b ∈ U`. -/
def ForcesSet (R : X → S → Prop) (x : X) (U : Set S) : Prop := ∃ b ∈ U, R x b

/-- Definitional characterization of `ForcesSet`. -/
lemma forcesSet_def (R : X → S → Prop) (x : X) (U : Set S) :
    ForcesSet R x U ↔ ∃ b ∈ U, R x b := Iff.rfl

/-- Unfolding characterization of `ForcesSet`. -/
@[simp, grind =] lemma forcesSet_iff (R : X → S → Prop) (x : X) (U : Set S) :
    ForcesSet R x U ↔ ∃ b ∈ U, R x b := Iff.rfl

/-- Forcing a subset is monotone in the subset argument. -/
lemma ForcesSet.mono {R : X → S → Prop} {x : X} {U V : Set S}
    (hx : ForcesSet R x U) (hUV : U ⊆ V) : ForcesSet R x V :=
  let ⟨b, hbU, hxb⟩ := hx; ⟨b, hUV hbU, hxb⟩

/-- Extension of an observable `a : S` under `R : X → S → Prop`: `{x | R x a}`. -/
def extOfRel (R : X → S → Prop) (a : S) : Set X := {x | R x a}

/-- Definitional formula for `extOfRel`. -/
lemma extOfRel_def (R : X → S → Prop) (a : S) : extOfRel R a = {x | R x a} := rfl

/-- Membership characterization of `extOfRel`. -/
@[simp, grind =] lemma mem_extOfRel_iff (R : X → S → Prop) (a : S) (x : X) :
    x ∈ extOfRel R a ↔ R x a := Iff.rfl

/-- Extension of a subset `U : Set S` under `R : X → S → Prop`: `⋃ a ∈ U, extOfRel R a`. -/
def extSetOfRel (R : X → S → Prop) (U : Set S) : Set X := ⋃ a ∈ U, extOfRel R a

/-- Definitional formula for `extSetOfRel`. -/
lemma extSetOfRel_def (R : X → S → Prop) (U : Set S) :
    extSetOfRel R U = ⋃ a ∈ U, extOfRel R a := rfl

/-- Membership characterization of `extSetOfRel`. -/
@[simp, grind =] lemma mem_extSetOfRel_iff (R : X → S → Prop) (U : Set S) (x : X) :
    x ∈ extSetOfRel R U ↔ ∃ a ∈ U, R x a := by
  simp only [extSetOfRel_def, Set.mem_iUnion, mem_extOfRel_iff, exists_prop]

/-- A point forces `U : Set S` if and only if it belongs to `extSetOfRel R U`. -/
lemma forcesSet_iff_mem_extSetOfRel (R : X → S → Prop) (x : X) (U : Set S) :
    ForcesSet R x U ↔ x ∈ extSetOfRel R U := by
  simp only [forcesSet_iff, mem_extSetOfRel_iff]

/-- The extension of the empty set of observables is empty. -/
@[simp] lemma extSetOfRel_empty (R : X → S → Prop) : extSetOfRel R ∅ = ∅ := by
  ext x; simp only [mem_extSetOfRel_iff, Set.mem_empty_iff_false, false_and, exists_false]

/-- The extension of a singleton `{a}` equals `extOfRel R a`. -/
@[simp] lemma extSetOfRel_singleton (R : X → S → Prop) (a : S) :
    extSetOfRel R {a} = extOfRel R a := by
  ext x; simp only [mem_extSetOfRel_iff, Set.mem_singleton_iff, exists_eq_left, mem_extOfRel_iff]

/-- `extSetOfRel R` distributes over binary unions. -/
@[simp] lemma extSetOfRel_union (R : X → S → Prop) (U V : Set S) :
    extSetOfRel R (U ∪ V) = extSetOfRel R U ∪ extSetOfRel R V := by
  ext x; simp only [mem_extSetOfRel_iff, Set.mem_union, or_and_right, exists_or]

/-- `extSetOfRel R` preserves arbitrary unions `⋃₀ ℱ`. -/
lemma extSetOfRel_sUnion (R : X → S → Prop) (ℱ : Set (Set S)) :
    extSetOfRel R (⋃₀ ℱ) = ⋃ U ∈ ℱ, extSetOfRel R U := by
  ext x; simp only [mem_extSetOfRel_iff, Set.mem_sUnion, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨a, ⟨U, hU, haU⟩, hxa⟩ ↦ ⟨U, hU, a, haU, hxa⟩,
    fun ⟨U, hU, a, haU, hxa⟩ ↦ ⟨a, ⟨U, hU, haU⟩, hxa⟩⟩

/-- `extSetOfRel R` preserves arbitrary indexed unions over any `ι : Sort*`. -/
lemma extSetOfRel_iUnion {ι : Sort*} (R : X → S → Prop) (U : ι → Set S) :
    extSetOfRel R (⋃ i, U i) = ⋃ i, extSetOfRel R (U i) := by
  ext x; simp only [mem_extSetOfRel_iff, Set.mem_iUnion]
  exact ⟨fun ⟨a, ⟨i, hai⟩, hxa⟩ ↦ ⟨i, a, hai, hxa⟩, fun ⟨i, a, hai, hxa⟩ ↦ ⟨a, ⟨i, hai⟩, hxa⟩⟩

/-- `extSetOfRel R` is monotone with respect to set inclusion. -/
lemma extSetOfRel_mono (R : X → S → Prop) : Monotone (extSetOfRel R) := fun U V hUV x hx ↦
  let ⟨a, haU, hxa⟩ := (mem_extSetOfRel_iff R U x).mp hx
  (mem_extSetOfRel_iff R V x).mpr ⟨a, hUV haU, hxa⟩

/-- Forcing relation `X → S → Prop` associated to a neighborhood map `N : S → Set X`. -/
def relOfNbhd (N : S → Set X) : X → S → Prop := fun x a ↦ x ∈ N a

/-- Definitional formula for `relOfNbhd`. -/
lemma relOfNbhd_def (N : S → Set X) : relOfNbhd N = fun x a ↦ x ∈ N a := rfl

/-- Application characterization of `relOfNbhd`. -/
@[simp, grind =] lemma relOfNbhd_apply (N : S → Set X) (x : X) (a : S) :
    relOfNbhd N x a ↔ x ∈ N a := Iff.rfl

/-- Applying `extOfRel` to `relOfNbhd N` recovers `N`. -/
@[simp, grind =] lemma extOfRel_relOfNbhd (N : S → Set X) : extOfRel (relOfNbhd N) = N := by
  funext a; ext x; rfl

/-- Applying `relOfNbhd` to `extOfRel R` recovers `R`. -/
@[simp, grind =] lemma relOfNbhd_extOfRel (R : X → S → Prop) : relOfNbhd (extOfRel R) = R := rfl

/-- Extension of `U : Set S` under `relOfNbhd N` equals `⋃ a ∈ U, N a`. -/
lemma extSetOfRel_relOfNbhd (N : S → Set X) (U : Set S) :
    extSetOfRel (relOfNbhd N) U = ⋃ a ∈ U, N a := by
  ext x; simp only [mem_extSetOfRel_iff, relOfNbhd_apply, Set.mem_iUnion, exists_prop]

/-- Canonical equivalence between neighborhood maps `S → Set X` and forcing relations
`X → S → Prop`. -/
def nbhdEquivRel : (S → Set X) ≃ (X → S → Prop) where
  toFun := relOfNbhd
  invFun := extOfRel
  left_inv := extOfRel_relOfNbhd
  right_inv := relOfNbhd_extOfRel

/-- Forward application formula for `nbhdEquivRel`. -/
@[simp, grind =] lemma nbhdEquivRel_apply (N : S → Set X) : nbhdEquivRel N = relOfNbhd N := rfl

/-- Inverse application formula for `nbhdEquivRel`. -/
@[simp, grind =] lemma nbhdEquivRel_symm_apply (R : X → S → Prop) :
    nbhdEquivRel.symm R = extOfRel R := rfl

/-- Downward common-refinement set $a \downarrow b = \{c \in S \mid N(c) \subseteq N(a) \land
N(c) \subseteq N(b)\}$. -/
def nbhdDown (N : S → Set X) (a b : S) : Set S := {c | N c ⊆ N a ∧ N c ⊆ N b}

/-- Definitional formula for `nbhdDown`. -/
lemma nbhdDown_def (N : S → Set X) (a b : S) :
    nbhdDown N a b = {c | N c ⊆ N a ∧ N c ⊆ N b} := rfl

/-- Membership characterization of `nbhdDown`. -/
@[simp, grind =] lemma mem_nbhdDown_iff (N : S → Set X) (a b c : S) :
    c ∈ nbhdDown N a b ↔ N c ⊆ N a ∧ N c ⊆ N b := Iff.rfl

/-- Symmetry of common refinement: $a \downarrow b = b \downarrow a$. -/
lemma nbhdDown_comm (N : S → Set X) (a b : S) : nbhdDown N a b = nbhdDown N b a := by
  ext c; exact and_comm

/-- Self common refinement: $a \downarrow a = \{c \in S \mid N(c) \subseteq N(a)\}$. -/
lemma nbhdDown_self (N : S → Set X) (a : S) : nbhdDown N a a = {c | N c ⊆ N a} := by
  ext c; exact and_self_iff

/-- Every observable `a : S` belongs to $a \downarrow a$. -/
lemma mem_nbhdDown_self (N : S → Set X) (a : S) : a ∈ nbhdDown N a a :=
  ⟨Set.Subset.rfl, Set.Subset.rfl⟩

/-- A neighborhood map `N : S → Set X` is a concrete neighborhood presentation if:
- `(B₁)` every point `x : X` lies in some basic neighborhood `N a`, and
- `(B₂)` whenever `x ∈ N a ∩ N b`, there exists `c : S` with `x ∈ N c` and `N c ⊆ N a ∩ N b`. -/
def IsNeighborhoodPresentation (N : S → Set X) : Prop :=
  (∀ x : X, ∃ a : S, x ∈ N a) ∧
    ∀ a b : S, ∀ x : X, x ∈ N a ∩ N b → ∃ c : S, x ∈ N c ∧ N c ⊆ N a ∩ N b

/-- Definitional characterization of `IsNeighborhoodPresentation`. -/
lemma isNeighborhoodPresentation_def (N : S → Set X) :
    IsNeighborhoodPresentation N ↔
      (∀ x : X, ∃ a : S, x ∈ N a) ∧
        ∀ a b : S, ∀ x : X, x ∈ N a ∩ N b → ∃ c : S, x ∈ N c ∧ N c ⊆ N a ∩ N b := Iff.rfl

/-- Covering property `(B₁)` of a neighborhood presentation. -/
lemma IsNeighborhoodPresentation.exists_mem {N : S → Set X}
    (hN : IsNeighborhoodPresentation N) (x : X) : ∃ a : S, x ∈ N a := hN.1 x

/-- Intersection-refinement property `(B₂)` of a neighborhood presentation. -/
lemma IsNeighborhoodPresentation.exists_subset_inter {N : S → Set X}
    (hN : IsNeighborhoodPresentation N) {a b : S} {x : X} (hx : x ∈ N a ∩ N b) :
    ∃ c : S, x ∈ N c ∧ N c ⊆ N a ∩ N b := hN.2 a b x hx

/-- Equivalence expressing `(B₁)` as the global union identity `Set.univ = ⋃ a, N a`. -/
theorem isNeighborhoodPresentation_iff_sUnion (N : S → Set X) :
    IsNeighborhoodPresentation N ↔
      (Set.univ = ⋃ a : S, N a) ∧
        ∀ a b : S, ∀ x : X, x ∈ N a ∩ N b → ∃ c : S, x ∈ N c ∧ N c ⊆ N a ∩ N b := by
  refine and_congr ⟨fun h ↦ ?_, fun h x ↦ Set.mem_iUnion.mp (h ▸ Set.mem_univ x)⟩ Iff.rfl
  ext x; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]; exact h x

/-- Equivalence expressing `(B₂)` using the common-refinement set `nbhdDown N a b`. -/
theorem isNeighborhoodPresentation_iff_nbhdDown (N : S → Set X) :
    IsNeighborhoodPresentation N ↔
      (∀ x : X, ∃ a : S, x ∈ N a) ∧
        ∀ a b : S, N a ∩ N b ⊆ ⋃ c ∈ nbhdDown N a b, N c := by
  refine and_congr Iff.rfl ⟨fun h a b x hx ↦ ?_, fun h a b x hx ↦ ?_⟩
  · obtain ⟨c, hxc, hcab⟩ := h a b x hx
    exact Set.mem_biUnion (Set.subset_inter_iff.mp hcab) hxc
  · obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (h a b hx)
    exact ⟨c, hxc, Set.subset_inter_iff.mpr hc⟩

/-- Relational characterization of `IsNeighborhoodPresentation (extOfRel R)` in terms of
`ForcesSet` and `extSetOfRel`, matching `(B₁)` and `(B₂)` for forcing relations. -/
theorem isNeighborhoodPresentation_extOfRel_iff (R : X → S → Prop) :
    IsNeighborhoodPresentation (extOfRel R) ↔
      (∀ x : X, ForcesSet R x Set.univ) ∧
        ∀ a b : S, extOfRel R a ∩ extOfRel R b ⊆ extSetOfRel R (nbhdDown (extOfRel R) a b) := by
  rw [isNeighborhoodPresentation_iff_nbhdDown]
  exact and_congr
    ⟨fun h x ↦ let ⟨a, ha⟩ := h x; ⟨a, Set.mem_univ a, ha⟩,
     fun h x ↦ let ⟨a, _, ha⟩ := h x; ⟨a, ha⟩⟩ Iff.rfl

/-- The topology on `X` generated by the range of a neighborhood map `N : S → Set X`. -/
@[instance_reducible]
def neighborhoodTopology (N : S → Set X) : TopologicalSpace X :=
  TopologicalSpace.generateFrom (Set.range N)

/-- Definitional formula for `neighborhoodTopology`. -/
lemma neighborhoodTopology_def (N : S → Set X) :
    neighborhoodTopology N = TopologicalSpace.generateFrom (Set.range N) := rfl

/-- For any neighborhood presentation `N : S → Set X`, `Set.range N` is a topological basis for
`neighborhoodTopology N`. -/
theorem IsNeighborhoodPresentation.isTopologicalBasis_range {N : S → Set X}
    (hN : IsNeighborhoodPresentation N) :
    @TopologicalSpace.IsTopologicalBasis X (neighborhoodTopology N) (Set.range N) := by
  let _ : TopologicalSpace X := neighborhoodTopology N
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ x hx
    obtain ⟨c, hxc, hc⟩ := hN.2 a b x hx
    exact ⟨N c, ⟨c, rfl⟩, hxc, hc⟩
  · rw [Set.sUnion_range]
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact hN.1 x

/-- A neighborhood map `N : S → Set X` is a neighborhood presentation if and only if
`Set.range N` is a topological basis for `neighborhoodTopology N`. -/
theorem isNeighborhoodPresentation_iff_isTopologicalBasis_range (N : S → Set X) :
    IsNeighborhoodPresentation N ↔
      @TopologicalSpace.IsTopologicalBasis X (neighborhoodTopology N) (Set.range N) := by
  let _ : TopologicalSpace X := neighborhoodTopology N
  refine ⟨IsNeighborhoodPresentation.isTopologicalBasis_range, fun hb ↦ ⟨fun x ↦ ?_, ?_⟩⟩
  · have hx : x ∈ ⋃₀ Set.range N := hb.sUnion_eq.symm ▸ Set.mem_univ x
    exact Set.mem_iUnion.mp (Set.sUnion_range N ▸ hx)
  · intro a b x hx
    obtain ⟨_, ⟨c, rfl⟩, hxc, hct⟩ := hb.exists_subset_inter (N a) ⟨a, rfl⟩ (N b) ⟨b, rfl⟩ x hx
    exact ⟨c, hxc, hct⟩

/-- Every basic neighborhood `N a` is open in `neighborhoodTopology N` when `N` is a
neighborhood presentation. -/
theorem IsNeighborhoodPresentation.isOpen_nbhd {N : S → Set X}
    (hN : IsNeighborhoodPresentation N) (a : S) :
    @IsOpen X (neighborhoodTopology N) (N a) := by
  let _ : TopologicalSpace X := neighborhoodTopology N
  exact hN.isTopologicalBasis_range.isOpen ⟨a, rfl⟩

/-- Every extension `extSetOfRel (relOfNbhd N) U` is open in `neighborhoodTopology N`. -/
theorem IsNeighborhoodPresentation.isOpen_extSetOfRel {N : S → Set X}
    (hN : IsNeighborhoodPresentation N) (U : Set S) :
    @IsOpen X (neighborhoodTopology N) (extSetOfRel (relOfNbhd N) U) := by
  let _ : TopologicalSpace X := neighborhoodTopology N
  rw [extSetOfRel_relOfNbhd]
  exact isOpen_biUnion fun a _ ↦ hN.isOpen_nbhd a

/-- A subset `V : Set X` is open in `neighborhoodTopology N` for a neighborhood presentation `N`
if and only if `V = extSetOfRel (relOfNbhd N) U` for some `U : Set S`. -/
theorem IsNeighborhoodPresentation.isOpen_iff_exists_extSetOfRel {N : S → Set X}
    (hN : IsNeighborhoodPresentation N) {V : Set X} :
    @IsOpen X (neighborhoodTopology N) V ↔ ∃ U : Set S, V = extSetOfRel (relOfNbhd N) U := by
  let _ : TopologicalSpace X := neighborhoodTopology N
  rw [hN.isTopologicalBasis_range.open_iff_eq_sUnion]
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨N ⁻¹' T, Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_sUnion, mem_extSetOfRel_iff, relOfNbhd_apply, Set.mem_preimage]
    exact ⟨fun ⟨s, hsT, hxs⟩ ↦ let ⟨a, ha⟩ := hT hsT; ⟨a, ha.symm ▸ hsT, ha.symm ▸ hxs⟩,
      fun ⟨a, ha, hxa⟩ ↦ ⟨N a, ha, hxa⟩⟩
  · rintro ⟨U, rfl⟩
    refine ⟨N '' U, Set.image_subset_range N U, Set.ext fun x ↦ ?_⟩
    simp only [mem_extSetOfRel_iff, relOfNbhd_apply, Set.mem_sUnion, Set.mem_image]
    exact ⟨fun ⟨a, haU, hxa⟩ ↦ ⟨N a, ⟨a, haU, rfl⟩, hxa⟩,
      fun ⟨_, ⟨a, haU, rfl⟩, hxs⟩ ↦ ⟨a, haU, hxs⟩⟩

/-- Relational specialization of `IsNeighborhoodPresentation.isOpen_iff_exists_extSetOfRel`. -/
theorem IsNeighborhoodPresentation.isOpen_iff_exists_extSetOfRel_of_rel {R : X → S → Prop}
    (hR : IsNeighborhoodPresentation (extOfRel R)) {V : Set X} :
    @IsOpen X (neighborhoodTopology (extOfRel R)) V ↔ ∃ U : Set S, V = extSetOfRel R U := by
  simpa only [relOfNbhd_extOfRel] using hR.isOpen_iff_exists_extSetOfRel

end NeighborhoodPresentation

/-! ### Nontrivial witnesses for neighborhood presentations -/

section NeighborhoodWitnesses

/-- Positive witness on `ℤ`: upper rays `Set.Ici a` form a neighborhood presentation on `ℤ`. -/
theorem isNeighborhoodPresentation_ici_int :
    IsNeighborhoodPresentation (fun a : ℤ ↦ Set.Ici a) :=
  ⟨fun x ↦ ⟨x, Set.mem_Ici.mpr le_rfl⟩, fun a b _ hx ↦
    ⟨max a b, Set.mem_Ici.mpr (max_le hx.1 hx.2),
      fun _ hy ↦ ⟨le_trans (le_max_left a b) hy, le_trans (le_max_right a b) hy⟩⟩⟩

/-- Negative witness failing `(B₁)` (covering) on `Fin 2`: a constant family of `{0}` omits `1`. -/
theorem not_isNeighborhoodPresentation_missing_point :
    ¬ IsNeighborhoodPresentation (fun _ : Fin 2 ↦ ({0} : Set (Fin 2))) := fun h ↦
  let ⟨_, ha⟩ := h.1 1; absurd (Set.mem_singleton_iff.mp ha) (by decide)

/-- The family `{0, 1}` and `{1, 2}` covers `Fin 3`, showing `(B₁)` holds independently
of `(B₂)`. -/
theorem covering_two_intervals_fin_three :
    ∀ x : Fin 3, ∃ i : Fin 2, x ∈ (if i = 0 then ({0, 1} : Set (Fin 3)) else {1, 2}) := by
  rintro ⟨_ | _ | _ | n, hn⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · omega

/-- Negative witness satisfying `(B₁)` but failing `(B₂)` on `Fin 3`: `{0, 1}` and `{1, 2}` overlap
at `1` with no basic neighborhood contained in `{1}`. -/
theorem not_isNeighborhoodPresentation_two_intervals_fin_three :
    ¬ IsNeighborhoodPresentation
      (fun i : Fin 2 ↦ if i = 0 then ({0, 1} : Set (Fin 3)) else {1, 2}) := by
  intro h
  have h1 : (1 : Fin 3) ∈
      (if (0 : Fin 2) = 0 then ({0, 1} : Set (Fin 3)) else {1, 2}) ∩
      (if (1 : Fin 2) = 0 then ({0, 1} : Set (Fin 3)) else {1, 2}) := by simp
  obtain ⟨⟨_ | _ | n, hn⟩, _, hc⟩ := h.2 0 1 1 h1
  · have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := (hc (by simp)).2; simp at h0
  · have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := (hc (by simp)).1; simp at h2
  · omega

end NeighborhoodWitnesses

/-! ## Join-axiomatized suplattices (Battilotti--Sambin) -/

section JoinSuplattice

universe u

variable {L : Type*}

/-- Battilotti--Sambin join axiomatization of a suplattice on `L`: an infinitary operation
`join : Set L → L` satisfying `(i)` `join {x} = x` and
`(ii)` `join (join '' ℱ) = join (⋃₀ ℱ)` for every family `ℱ : Set (Set L)`. -/
def IsJoinSuplatticeOp (join : Set L → L) : Prop :=
  (∀ x : L, join {x} = x) ∧ ∀ ℱ : Set (Set L), join (join '' ℱ) = join (⋃₀ ℱ)

/-- Definitional characterization of `IsJoinSuplatticeOp`. -/
lemma isJoinSuplatticeOp_def (join : Set L → L) :
    IsJoinSuplatticeOp join ↔
      (∀ x : L, join {x} = x) ∧ ∀ ℱ : Set (Set L), join (join '' ℱ) = join (⋃₀ ℱ) := Iff.rfl

/-- Singleton law `(i)` of a join-axiomatized suplattice: `join {x} = x`. -/
lemma IsJoinSuplatticeOp.singleton {join : Set L → L} (h : IsJoinSuplatticeOp join) (x : L) :
    join {x} = x := h.1 x

/-- Set-union associativity `(ii)` of a join-axiomatized suplattice. -/
lemma IsJoinSuplatticeOp.sUnion {join : Set L → L} (h : IsJoinSuplatticeOp join)
    (ℱ : Set (Set L)) : join (join '' ℱ) = join (⋃₀ ℱ) := h.2 ℱ

/-- Indexed-family associativity of a join-axiomatized suplattice for any `ι : Sort*`. -/
theorem IsJoinSuplatticeOp.iUnion {join : Set L → L} (h : IsJoinSuplatticeOp join)
    {ι : Sort*} (U : ι → Set L) :
    join (Set.range fun i ↦ join (U i)) = join (⋃ i, U i) := by
  have h1 : join '' Set.range U = Set.range fun i ↦ join (U i) := by rw [← Set.range_comp]; rfl
  rw [← h1, ← Set.sUnion_range]; exact h.sUnion (Set.range U)

/-- Equivalence between `IsJoinSuplatticeOp join` and the indexed-family formulation quantified
over all index types `ι : Type u` in the same universe as `L`. -/
theorem isJoinSuplatticeOp_iff_indexed {L : Type u} (join : Set L → L) :
    IsJoinSuplatticeOp join ↔
      (∀ x : L, join {x} = x) ∧
        ∀ (ι : Type u) (U : ι → Set L),
          join (Set.range fun i ↦ join (U i)) = join (⋃ i, U i) := by
  refine ⟨fun h ↦ ⟨h.singleton, fun _ U ↦ h.iUnion U⟩, fun ⟨hs, hi⟩ ↦ ⟨hs, fun ℱ ↦ ?_⟩⟩
  have hrange : (Set.range fun i : ↥ℱ ↦ join (i : Set L)) = join '' ℱ := by
    ext y; simp only [Set.mem_range, Subtype.exists, Set.mem_image, exists_prop]
  have hunion : (⋃ i : ↥ℱ, (i : Set L)) = ⋃₀ ℱ := by
    ext x; simp only [Set.mem_iUnion, Subtype.exists, Set.mem_sUnion, exists_prop]
  rw [← hrange, ← hunion]; exact hi ↥ℱ Subtype.val

/-- Binary join-associativity helper: `join {join U, join W} = join (U ∪ W)`. -/
lemma IsJoinSuplatticeOp.join_pair_join {join : Set L → L} (h : IsJoinSuplatticeOp join)
    (U W : Set L) : join {join U, join W} = join (U ∪ W) := by
  simpa only [Set.image_pair, Set.sUnion_pair] using h.sUnion {U, W}

/-- Order relation induced by an infinitary join operation: `x ≤ y` iff `join {x, y} = y`. -/
def JoinLe (join : Set L → L) (x y : L) : Prop := join {x, y} = y

/-- Definitional characterization of `JoinLe`. -/
lemma joinLe_def (join : Set L → L) (x y : L) : JoinLe join x y ↔ join {x, y} = y := Iff.rfl

/-- Unfolding characterization of `JoinLe`. -/
@[simp, grind =] lemma joinLe_iff (join : Set L → L) (x y : L) :
    JoinLe join x y ↔ join {x, y} = y := Iff.rfl

/-- Reflexivity of `JoinLe join` for a join-axiomatized suplattice. -/
lemma IsJoinSuplatticeOp.joinLe_refl {join : Set L → L} (h : IsJoinSuplatticeOp join) (x : L) :
    JoinLe join x x := by
  rw [joinLe_iff, Set.pair_eq_singleton]; exact h.singleton x

/-- Antisymmetry of `JoinLe join` directly from set commutativity. -/
lemma joinLe_antisymm {join : Set L → L} {x y : L}
    (hxy : JoinLe join x y) (hyx : JoinLe join y x) : x = y := by
  rw [← hyx, Set.pair_comm]; exact hxy

/-- Transitivity of `JoinLe join` for a join-axiomatized suplattice. -/
lemma IsJoinSuplatticeOp.joinLe_trans {join : Set L → L} (h : IsJoinSuplatticeOp join)
    {x y z : L} (hxy : JoinLe join x y) (hyz : JoinLe join y z) : JoinLe join x z := by
  rw [joinLe_iff] at hxy hyz ⊢
  calc
    join {x, z} = join {join {x}, join {y, z}} := by rw [h.singleton x, hyz]
    _ = join ({x} ∪ {y, z}) := h.join_pair_join {x} {y, z}
    _ = join ({x, y} ∪ {z}) := by
      congr 1; ext w; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff, or_assoc]
    _ = join {join {x, y}, join {z}} := (h.join_pair_join {x, y} {z}).symm
    _ = join {y, z} := by rw [hxy, h.singleton z]
    _ = z := hyz

/-- Subset preorder induced by `join`: `U ≺ W` iff `JoinLe join (join U) (join W)`. -/
def JoinSubsetLe (join : Set L → L) (U W : Set L) : Prop := JoinLe join (join U) (join W)

/-- Definitional characterization of `JoinSubsetLe`. -/
lemma joinSubsetLe_def (join : Set L → L) (U W : Set L) :
    JoinSubsetLe join U W ↔ JoinLe join (join U) (join W) := Iff.rfl

/-- Unfolding characterization of `JoinSubsetLe`. -/
@[simp, grind =] lemma joinSubsetLe_iff (join : Set L → L) (U W : Set L) :
    JoinSubsetLe join U W ↔ join {join U, join W} = join W := Iff.rfl

/-- Element-to-subset cover relation induced by `join`: `a ◁ U` iff `{a} ≺ U`. -/
def JoinElemCovers (join : Set L → L) (a : L) (U : Set L) : Prop := JoinSubsetLe join {a} U

/-- Definitional characterization of `JoinElemCovers`. -/
lemma joinElemCovers_def (join : Set L → L) (a : L) (U : Set L) :
    JoinElemCovers join a U ↔ JoinSubsetLe join {a} U := Iff.rfl

/-- Under `IsJoinSuplatticeOp join`, `a ◁ U` holds iff `JoinLe join a (join U)`. -/
lemma IsJoinSuplatticeOp.joinElemCovers_iff {join : Set L → L} (h : IsJoinSuplatticeOp join)
    (a : L) (U : Set L) : JoinElemCovers join a U ↔ JoinLe join a (join U) := by
  rw [joinElemCovers_def, joinSubsetLe_def, h.singleton a]

/-- Upper-bound property of `join U`: every `a ∈ U` satisfies `JoinLe join a (join U)`. -/
lemma IsJoinSuplatticeOp.joinLe_join_of_mem {join : Set L → L} (h : IsJoinSuplatticeOp join)
    {a : L} {U : Set L} (ha : a ∈ U) : JoinLe join a (join U) := by
  rw [joinLe_iff]
  calc
    join {a, join U} = join {join {a}, join U} := by rw [h.singleton a]
    _ = join ({a} ∪ U) := h.join_pair_join {a} U
    _ = join U := by rw [Set.singleton_union, Set.insert_eq_of_mem ha]

/-- Least-upper-bound property of `join U`: if every `a ∈ U` satisfies `JoinLe join a b`,
then `JoinLe join (join U) b`. -/
lemma IsJoinSuplatticeOp.join_joinLe {join : Set L → L} (h : IsJoinSuplatticeOp join)
    {U : Set L} {b : L} (hb : ∀ a ∈ U, JoinLe join a b) : JoinLe join (join U) b := by
  rw [joinLe_iff]
  let ℱ : Set (Set L) := insert {b} ((fun a ↦ ({a, b} : Set L)) '' U)
  have himg : join '' ℱ = {b} := by
    ext y; simp only [ℱ, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hy ↦ by rw [hy]; exact ⟨{b}, Or.inl rfl, h.singleton b⟩⟩
    rintro ⟨V, rfl | ⟨a, haU, rfl⟩, rfl⟩
    · exact h.singleton b
    · exact hb a haU
  have hunion : ⋃₀ ℱ = U ∪ {b} := by
    ext x
    simp only [ℱ, Set.mem_sUnion, Set.mem_insert_iff, Set.mem_image, Set.mem_union,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨V, rfl | ⟨a, haU, rfl⟩, hxV⟩
      · exact Or.inr hxV
      · exact hxV.elim (fun hx ↦ Or.inl (hx ▸ haU)) (fun hx ↦ Or.inr hx)
    · rintro (hxU | hx)
      · exact ⟨{x, b}, Or.inr ⟨x, hxU, rfl⟩, by simp⟩
      · rw [hx]; exact ⟨{b}, Or.inl rfl, rfl⟩
  calc
    join {join U, b} = join {join U, join {b}} := by rw [h.singleton b]
    _ = join (U ∪ {b}) := h.join_pair_join U {b}
    _ = join (⋃₀ ℱ) := by rw [hunion]
    _ = join (join '' ℱ) := (h.sUnion ℱ).symm
    _ = join {b} := by rw [himg]
    _ = b := h.singleton b

/-- Characterizing property of joins in terms of `JoinSubsetLe`: `U ≺ W` iff `{a} ≺ W` for
every `a ∈ U`. -/
theorem IsJoinSuplatticeOp.joinSubsetLe_iff_forall_singleton {join : Set L → L}
    (h : IsJoinSuplatticeOp join) (U W : Set L) :
    JoinSubsetLe join U W ↔ ∀ a ∈ U, JoinSubsetLe join {a} W := by
  constructor
  · intro hUW a haU
    rw [joinSubsetLe_def, h.singleton a]
    exact h.joinLe_trans (h.joinLe_join_of_mem haU) hUW
  · intro haW
    exact h.join_joinLe fun a haU ↦ by
      have h1 := haW a haU; rwa [joinSubsetLe_def, h.singleton a] at h1

/-- Reflexivity of the induced element-subset cover: `a ∈ U → a ◁ U`. -/
lemma IsJoinSuplatticeOp.joinElemCovers_mem {join : Set L → L} (h : IsJoinSuplatticeOp join)
    {a : L} {U : Set L} (ha : a ∈ U) : JoinElemCovers join a U :=
  (h.joinElemCovers_iff a U).mpr (h.joinLe_join_of_mem ha)

/-- Transitivity of the induced element-subset cover: if `a ◁ U` and `u ◁ V` for all `u ∈ U`,
then `a ◁ V`. -/
lemma IsJoinSuplatticeOp.joinElemCovers_trans {join : Set L → L} (h : IsJoinSuplatticeOp join)
    {a : L} {U V : Set L} (haU : JoinElemCovers join a U)
    (hUV : ∀ u ∈ U, JoinElemCovers join u V) : JoinElemCovers join a V :=
  (h.joinElemCovers_iff a V).mpr <|
    h.joinLe_trans ((h.joinElemCovers_iff a U).mp haU)
      ((h.joinSubsetLe_iff_forall_singleton U V).mpr hUV)

/-- The `PartialOrder` structure on `L` induced by `JoinLe join`. -/
@[instance_reducible]
def IsJoinSuplatticeOp.toPartialOrder {join : Set L → L} (h : IsJoinSuplatticeOp join) :
    PartialOrder L where
  le := JoinLe join
  le_refl := h.joinLe_refl
  le_trans _ _ _ := h.joinLe_trans
  le_antisymm _ _ := joinLe_antisymm

/-- Order characterization of `IsJoinSuplatticeOp.toPartialOrder`. -/
lemma IsJoinSuplatticeOp.le_toPartialOrder_iff {join : Set L → L}
    (h : IsJoinSuplatticeOp join) (x y : L) :
    @LE.le L h.toPartialOrder.toLE x y ↔ JoinLe join x y := Iff.rfl

/-- For every subset `U : Set L`, `join U` is the least upper bound of `U` in
`h.toPartialOrder`. -/
theorem IsJoinSuplatticeOp.isLUB_join {join : Set L → L} (h : IsJoinSuplatticeOp join)
    (U : Set L) : @IsLUB L h.toPartialOrder.toLE U (join U) :=
  ⟨fun _ ha ↦ h.joinLe_join_of_mem ha, fun _ hb ↦ h.join_joinLe hb⟩

/-- The `CompleteLattice` structure on `L` reconstructed from a join-axiomatized suplattice
via `completeLatticeOfSup`. -/
@[instance_reducible]
noncomputable def IsJoinSuplatticeOp.toCompleteLattice {join : Set L → L}
    (h : IsJoinSuplatticeOp join) : CompleteLattice L :=
  @completeLatticeOfSup L h.toPartialOrder ⟨join⟩ h.isLUB_join

/-- Supremum formula for `IsJoinSuplatticeOp.toCompleteLattice`. -/
@[simp] lemma IsJoinSuplatticeOp.sSup_toCompleteLattice {join : Set L → L}
    (h : IsJoinSuplatticeOp join) (U : Set L) :
    @sSup L h.toCompleteLattice.toSupSet U = join U := rfl

/-- Order characterization for `IsJoinSuplatticeOp.toCompleteLattice`. -/
@[simp] lemma IsJoinSuplatticeOp.le_toCompleteLattice_iff {join : Set L → L}
    (h : IsJoinSuplatticeOp join) (x y : L) :
    @LE.le L h.toCompleteLattice.toLE x y ↔ JoinLe join x y := Iff.rfl

/-- Binary join formula for `IsJoinSuplatticeOp.toCompleteLattice`. -/
@[simp] lemma IsJoinSuplatticeOp.sup_toCompleteLattice {join : Set L → L}
    (h : IsJoinSuplatticeOp join) (x y : L) :
    @Max.max L h.toCompleteLattice.toMax x y = join {x, y} := rfl

/-- Bottom element formula for `IsJoinSuplatticeOp.toCompleteLattice`. -/
@[simp] lemma IsJoinSuplatticeOp.bot_toCompleteLattice {join : Set L → L}
    (h : IsJoinSuplatticeOp join) : @Bot.bot L h.toCompleteLattice.toBot = join ∅ := rfl

/-- Top element formula for `IsJoinSuplatticeOp.toCompleteLattice`. -/
@[simp] lemma IsJoinSuplatticeOp.top_toCompleteLattice {join : Set L → L}
    (h : IsJoinSuplatticeOp join) : @Top.top L h.toCompleteLattice.toTop = join Set.univ := rfl

/-- The supremum operation `sSup` of any `CompleteLattice L` satisfies `IsJoinSuplatticeOp`. -/
theorem isJoinSuplatticeOp_sSup [CompleteLattice L] :
    IsJoinSuplatticeOp (sSup : Set L → L) := by
  refine ⟨fun _ ↦ sSup_singleton, fun ℱ ↦ le_antisymm ?_ ?_⟩
  · refine sSup_le ?_; rintro _ ⟨U, hU, rfl⟩; exact sSup_le_sSup (Set.subset_sUnion_of_mem hU)
  · refine sSup_le ?_; rintro x ⟨U, hU, hxU⟩; exact le_trans (le_sSup hxU) (le_sSup ⟨U, hU, rfl⟩)

/-- In any `CompleteLattice L`, the order `JoinLe sSup` coincides with `≤`. -/
lemma joinLe_sSup_iff [CompleteLattice L] (x y : L) :
    JoinLe (sSup : Set L → L) x y ↔ x ≤ y := by
  rw [joinLe_iff, sSup_pair, sup_eq_right]

private lemma completeLattice_ext {A B : CompleteLattice L}
    (H : ∀ x y : L, @LE.le L A.toLE x y ↔ @LE.le L B.toLE x y) : A = B := by
  rcases A with @⟨latA, sSupA, isLUBA, sInfA, isGLBA, bddA⟩
  rcases B with @⟨latB, sSupB, isLUBB, sInfB, isGLBB, bddB⟩
  have hlat : latA = latB := Lattice.ext H
  subst hlat
  let _ : Lattice L := latA
  have hsSup : sSupA = sSupB := by
    rcases sSupA with ⟨fA⟩; rcases sSupB with ⟨fB⟩
    congr 1; funext s; exact (isLUBA s).unique (isLUBB s)
  have hsInf : sInfA = sInfB := by
    rcases sInfA with ⟨gA⟩; rcases sInfB with ⟨gB⟩
    congr 1; funext s; exact (isGLBA s).unique (isGLBB s)
  have hbdd : bddA = bddB := by
    rcases bddA with @⟨@⟨⟨tA⟩, leTopA⟩, @⟨⟨bA⟩, botLeA⟩⟩
    rcases bddB with @⟨@⟨⟨tB⟩, leTopB⟩, @⟨⟨bB⟩, botLeB⟩⟩
    have ht : tA = tB := le_antisymm (leTopB tA) (leTopA tB)
    have hb : bA = bB := le_antisymm (botLeA bB) (botLeB bA)
    subst ht hb; rfl
  subst hsSup hsInf hbdd; rfl

/-- Canonical equivalence between `CompleteLattice` structures on `L` and infinitary join
operations `join : Set L → L` satisfying the Battilotti--Sambin suplattice axioms. -/
noncomputable def completeLatticeEquivJoinSuplatticeOp (L : Type*) :
    CompleteLattice L ≃ {join : Set L → L // IsJoinSuplatticeOp join} where
  toFun c := ⟨@sSup L c.toSupSet, @isJoinSuplatticeOp_sSup L c⟩
  invFun j := j.property.toCompleteLattice
  left_inv c := by
    let _ : CompleteLattice L := c
    exact completeLattice_ext fun x y ↦ joinLe_sSup_iff x y
  right_inv _ := Subtype.ext rfl

/-- Underlying join operation extracted by `completeLatticeEquivJoinSuplatticeOp`. -/
@[simp, grind =] lemma completeLatticeEquivJoinSuplatticeOp_apply_val (L : Type*)
    (c : CompleteLattice L) :
    (completeLatticeEquivJoinSuplatticeOp L c).val = @sSup L c.toSupSet := rfl

/-- Inverse application formula for `completeLatticeEquivJoinSuplatticeOp`. -/
@[simp, grind =] lemma completeLatticeEquivJoinSuplatticeOp_symm_apply (L : Type*)
    (j : {join : Set L → L // IsJoinSuplatticeOp join}) :
    (completeLatticeEquivJoinSuplatticeOp L).symm j = j.property.toCompleteLattice := rfl

end JoinSuplattice

/-! ### Nontrivial witnesses for join-axiomatized suplattices -/

section JoinSuplatticeWitnesses

/-- Positive witness on `Fin 2`: `sSup` satisfies `IsJoinSuplatticeOp`. -/
theorem isJoinSuplatticeOp_sSup_fin_two :
    IsJoinSuplatticeOp (sSup : Set (Fin 2) → Fin 2) := isJoinSuplatticeOp_sSup

/-- Positive witness on `Set ℤ`: `sSup` satisfies `IsJoinSuplatticeOp`. -/
theorem isJoinSuplatticeOp_sSup_set_int :
    IsJoinSuplatticeOp (sSup : Set (Set ℤ) → Set ℤ) := isJoinSuplatticeOp_sSup

/-- The constant operation `fun _ ↦ 0` on `Fin 2` satisfies the associativity law `(ii)`,
showing that `(ii)` does not imply the singleton law `(i)`. -/
theorem sUnion_const_fin_two (ℱ : Set (Set (Fin 2))) :
    (fun _ : Set (Fin 2) ↦ (0 : Fin 2))
        ((fun _ : Set (Fin 2) ↦ (0 : Fin 2)) '' ℱ) =
      (fun _ : Set (Fin 2) ↦ (0 : Fin 2)) (⋃₀ ℱ) := rfl

/-- Negative witness failing `(i)` (singleton law) on `Fin 2`: the constant map sending every
subset to `0` violates `join {1} = 1`. -/
theorem not_isJoinSuplatticeOp_const_fin_two :
    ¬ IsJoinSuplatticeOp (fun _ : Set (Fin 2) ↦ (0 : Fin 2)) := fun h ↦
  absurd (h.singleton 1) (by decide)

/-- Negative witness satisfying `(i)` (singleton law) but failing `(ii)` (associativity) on
`Fin 3`: keeping singletons fixed and sending all other subsets to `0` fails associativity on
the family `{{1}, ∅}`. -/
theorem exists_singleton_not_isJoinSuplatticeOp_fin_three :
    ∃ join : Set (Fin 3) → Fin 3,
      (∀ x : Fin 3, join {x} = x) ∧ ¬ IsJoinSuplatticeOp join := by
  classical
  let join : Set (Fin 3) → Fin 3 :=
    fun U ↦ if U = {0} then 0 else if U = {1} then 1 else if U = {2} then 2 else 0
  refine ⟨join, ?_, fun h ↦ ?_⟩
  · rintro ⟨_ | _ | _ | n, hn⟩
    · simp [join]
    · simp [join, Set.singleton_eq_singleton_iff]
    · simp [join, Set.singleton_eq_singleton_iff]
    · omega
  · have hne : ∀ {a : Fin 3}, ({0, 1} : Set (Fin 3)) ≠ {a} := by
      intro a heq
      have h0 : (0 : Fin 3) = a := Set.mem_singleton_iff.mp (heq ▸ Set.mem_insert 0 _)
      have h1 : (1 : Fin 3) = a := Set.mem_singleton_iff.mp (heq ▸ Set.mem_insert_of_mem 0 rfl)
      exact absurd (h0.trans h1.symm) (by decide)
    have hempty : join ∅ = 0 := by
      simp [join, (Set.singleton_nonempty (0 : Fin 3)).ne_empty.symm,
        (Set.singleton_nonempty (1 : Fin 3)).ne_empty.symm,
        (Set.singleton_nonempty (2 : Fin 3)).ne_empty.symm]
    have hsing1 : join {1} = 1 := by simp [join, Set.singleton_eq_singleton_iff]
    have hassoc := h.sUnion {({1} : Set (Fin 3)), ∅}
    rw [Set.image_pair, hsing1, hempty, Set.pair_comm, Set.sUnion_pair, Set.union_empty,
      hsing1] at hassoc
    have hpair : join {0, 1} = 0 := by simp [join, hne]
    rw [hpair] at hassoc
    exact absurd hassoc (by decide)

end JoinSuplatticeWitnesses

end FormalTopology
