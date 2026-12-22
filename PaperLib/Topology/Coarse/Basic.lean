module

public import PaperLib.Topology.Bornology.Order
public import Mathlib.Order.Ideal
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

import Mathlib.Topology.Bornology.Real

/-!
# Coarse Spaces, the Complete Lattice of Entourage Ideals, and Canonical Coarse Structures

This module develops the foundational theory of coarse spaces in the sense of Roe: a `CoarseSpace X`
equips `X` with an order ideal `entourages : Order.Ideal (SetRel X X)` of controlled relations
containing `SetRel.id` and closed under relational inversion `SetRel.inv` and composition
`SetRel.comp`. We establish the closure calculus for `CoarseSpace.IsControlled` and relational
powers `CoarseSpace.relPow`, coarse connectivity (`CoarseSpace.CoarselyConnectedRel`,
`CoarseSpace.componentSetoid`, `CoarseSpace.IsConnected`), coarsely small (`CoarseSpace.IsSmall`)
and finitely coarsely bounded (`CoarseSpace.IsBounded`) sets, the induced covering bornology
`CoarseSpace.toBornology`, cobounded filter `CoarseSpace.cobounded`, and coarsely dense subsets
`CoarseSpace.IsCoarselyDense`. We then construct the complete lattice on `CoarseSpace X`, the
minimal connected structure `CoarseSpace.minConnected`, generated structures
`CoarseSpace.generateFrom` (`CoarseSpace.giGenerateFrom`), `CoarseSpace.comap` and
`CoarseSpace.map` (`CoarseSpace.gc_map_comap`), `Subtype`/`Prod`/`Pi` instances, and canonical
extended-metric, metric, and bornological coarse structures with strict separation chains on `ℝ`.

## Main declarations

- `CoarseSpace`, `CoarseSpace.IsControlled`, `CoarseSpace.relPow`, `CoarseSpace.ofIsControlled`.
- `CoarseSpace.CoarselyConnectedRel`, `CoarseSpace.componentSetoid`, `CoarseSpace.IsConnected`,
  `CoarseSpace.isConnected_iff_coarselyConnectedRel`,
  `CoarseSpace.isConnected_iff_subsingleton_quotient`, `CoarseSpace.IsSmall`,
  `CoarseSpace.IsBounded`, `CoarseSpace.toBornology`, `CoarseSpace.cobounded`,
  `CoarseSpace.IsCoarselyDense`.
- `CoarseSpace.instCompleteLattice`, `CoarseSpace.minConnected`, `CoarseSpace.generateFrom`,
  `CoarseSpace.giGenerateFrom`, `CoarseSpace.comap`, `CoarseSpace.map`,
  `CoarseSpace.gc_map_comap`, `Subtype.instCoarseSpace`, `Prod.instCoarseSpace`,
  `Pi.instCoarseSpace`.
- `CoarseSpace.ofPseudoEMetricSpace`, `CoarseSpace.ofPseudoMetricSpace`,
  `CoarseSpace.ofBornology`.

## References

* Najmeh Khajoei, *Unified dynamical systems on coarse spaces*, arXiv:2105.02729 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter
open scoped SetRel NNReal ENNReal

universe u

/-- A **coarse space** in the sense of Roe is a type `X` equipped with an order ideal `entourages`
of binary relations (`SetRel X X`) containing `SetRel.id` and closed under `SetRel.inv` and
`SetRel.comp`. -/
class CoarseSpace (X : Type u) : Type u where
  /-- The order ideal of controlled sets (coarse entourages) on `X`. -/
  entourages : Order.Ideal (SetRel X X)
  /-- Diagonal containment: `SetRel.id` is controlled. -/
  id_mem : SetRel.id ∈ entourages
  /-- Symmetry closure: the relational inverse of a controlled set is controlled. -/
  inv_mem : ∀ {E : SetRel X X}, E ∈ entourages → E.inv ∈ entourages
  /-- Composition closure: the relational composite of two controlled sets is controlled. -/
  comp_mem : ∀ {E F : SetRel X X}, E ∈ entourages → F ∈ entourages → E ○ F ∈ entourages

namespace CoarseSpace

section Foundations

variable {X : Type*}

/-- Predicate asserting that `E : SetRel X X` is controlled in `CoarseSpace X`. -/
def IsControlled [CoarseSpace X] (E : SetRel X X) : Prop := E ∈ CoarseSpace.entourages

theorem isControlled_def [CoarseSpace X] (E : SetRel X X) : IsControlled E ↔ E ∈ entourages := .rfl

/- `isControlled_iff` stays untagged so `IsControlled E` is the `simp`-normal head. -/
theorem isControlled_iff [CoarseSpace X] {E : SetRel X X} : IsControlled E ↔ E ∈ entourages := .rfl

@[simp, grind =] theorem mem_entourages_iff [CoarseSpace X] {E : SetRel X X} :
    E ∈ entourages ↔ IsControlled E := .rfl

/-- Two `CoarseSpace` structures on `X` are equal iff they have the same controlled sets. -/
@[ext] theorem ext {c₁ c₂ : CoarseSpace X}
    (h : ∀ E : SetRel X X, @IsControlled X c₁ E ↔ @IsControlled X c₂ E) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; ext E; exact h E

section Closure

variable [CoarseSpace X] {E F : SetRel X X}

/-- The diagonal relation `SetRel.id` is controlled. -/
@[simp, grind .] theorem isControlled_id : IsControlled (SetRel.id : SetRel X X) := id_mem

/-- The empty relation is controlled. -/
@[simp, grind .] theorem isControlled_empty : IsControlled (∅ : SetRel X X) := entourages.bot_mem

/-- Controlled sets are downward closed under subset inclusion. -/
theorem IsControlled.mono (hE : IsControlled E) (hFE : F ⊆ E) : IsControlled F :=
  entourages.lower hFE hE

/-- Controlled sets are closed under binary union. -/
theorem IsControlled.union (hE : IsControlled E) (hF : IsControlled F) : IsControlled (E ∪ F) :=
  entourages.sup_mem hE hF

@[simp, grind =] theorem isControlled_union :
    IsControlled (E ∪ F) ↔ IsControlled E ∧ IsControlled F :=
  ⟨fun h ↦ ⟨h.mono subset_union_left, h.mono subset_union_right⟩, fun h ↦ h.1.union h.2⟩

/-- Controlled sets are closed under relational inversion. -/
theorem IsControlled.inv (hE : IsControlled E) : IsControlled E.inv := inv_mem hE

@[simp, grind =] theorem isControlled_inv : IsControlled E.inv ↔ IsControlled E :=
  ⟨fun h ↦ SetRel.inv_inv (R := E) ▸ h.inv, IsControlled.inv⟩

/-- Controlled sets are closed under relational composition. -/
theorem IsControlled.comp (hE : IsControlled E) (hF : IsControlled F) : IsControlled (E ○ F) :=
  comp_mem hE hF

/-- Bounded unions of controlled sets over a `Finset` are controlled. -/
theorem IsControlled.biUnion_finset {ι : Type*} (s : Finset ι) {f : ι → SetRel X X}
    (h : ∀ i ∈ s, IsControlled (f i)) : IsControlled (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

@[simp] theorem isControlled_biUnion_finset {ι : Type*} (s : Finset ι) {f : ι → SetRel X X} :
    IsControlled (⋃ i ∈ s, f i) ↔ ∀ i ∈ s, IsControlled (f i) :=
  ⟨fun h _ hi ↦ h.mono (subset_biUnion_of_mem hi), IsControlled.biUnion_finset s⟩

/-- Bounded unions of controlled sets over finite index sets are controlled. -/
theorem IsControlled.biUnion {ι : Type*} {s : Set ι} {f : ι → SetRel X X} (hs : s.Finite)
    (h : ∀ i ∈ s, IsControlled (f i)) : IsControlled (⋃ i ∈ s, f i) := by
  simpa only [Finite.mem_toFinset] using
    IsControlled.biUnion_finset hs.toFinset (f := f) (by simpa only [Finite.mem_toFinset] using h)

/-- Finite set unions of controlled sets are controlled. -/
theorem IsControlled.sUnion_finite {S : Set (SetRel X X)} (hS : S.Finite)
    (h : ∀ E ∈ S, IsControlled E) : IsControlled (⋃₀ S) :=
  sUnion_eq_biUnion ▸ IsControlled.biUnion hS h

/-- Indexed unions of controlled sets over a finite type are controlled. -/
theorem IsControlled.iUnion_finite {ι : Sort*} [Finite ι] {f : ι → SetRel X X}
    (h : ∀ i, IsControlled (f i)) : IsControlled (⋃ i, f i) :=
  sUnion_range (f := f) ▸ IsControlled.sUnion_finite (finite_range f)
    (by rintro _ ⟨i, rfl⟩; exact h i)

@[simp] theorem isControlled_iUnion_finite {ι : Sort*} [Finite ι] {f : ι → SetRel X X} :
    IsControlled (⋃ i, f i) ↔ ∀ i, IsControlled (f i) :=
  ⟨fun h i ↦ h.mono (subset_iUnion f i), IsControlled.iUnion_finite⟩

end Closure
/-- For any relation `E`, `SetRel.id ∪ E ∪ E.inv` is reflexive. -/
theorem isRefl_id_union_inv (E : SetRel X X) : SetRel.IsRefl (SetRel.id ∪ E ∪ E.inv) :=
  ⟨fun _ ↦ Or.inl (Or.inl rfl)⟩

/-- For any relation `E`, `SetRel.id ∪ E ∪ E.inv` is symmetric. -/
theorem isSymm_id_union_inv (E : SetRel X X) : SetRel.IsSymm (SetRel.id ∪ E ∪ E.inv) where
  symm _ _ h := h.elim (fun h' ↦ h'.elim (fun hid ↦ Or.inl (Or.inl hid.symm)) Or.inr)
    (Or.inl ∘ Or.inr)

/-- The symmetric reflexive hull `SetRel.id ∪ E ∪ E.inv` of a controlled relation is controlled. -/
theorem IsControlled.symm_refl_superset [CoarseSpace X] {E : SetRel X X} (hE : IsControlled E) :
    IsControlled (SetRel.id ∪ E ∪ E.inv) := (isControlled_id.union hE).union hE.inv

/-- The `k`-fold relational power `V^k` (`relPow V 0 = SetRel.id`, `relPow V (k + 1) = V^k ○ V`). -/
def relPow (V : SetRel X X) : ℕ → SetRel X X
  | 0 => SetRel.id
  | k + 1 => relPow V k ○ V

@[simp, grind =] theorem relPow_zero (V : SetRel X X) : relPow V 0 = SetRel.id := rfl

@[simp, grind =] theorem relPow_succ (V : SetRel X X) (k : ℕ) :
    relPow V (k + 1) = relPow V k ○ V := rfl

/-- The first relational power `relPow V 1` equals `V`. -/
@[grind =] theorem relPow_one (V : SetRel X X) : relPow V 1 = V := SetRel.id_comp V

/-- Addition law for iterated relational powers: `V^(m + n) = V^m ○ V^n`. -/
theorem relPow_add (V : SetRel X X) (m n : ℕ) : relPow V (m + n) = relPow V m ○ relPow V n := by
  induction n with
  | zero => simp
  | succ _ ih => rw [Nat.add_succ, relPow_succ, ih, relPow_succ, SetRel.comp_assoc]

/-- Monotonicity of `CoarseSpace.relPow` in the relation argument. -/
@[gcongr] theorem relPow_mono {U V : SetRel X X} (h : U ⊆ V) (k : ℕ) : relPow U k ⊆ relPow V k := by
  induction k with
  | zero => exact Subset.rfl
  | succ _ ih => exact SetRel.comp_subset_comp ih h

/-- Inversion commutes with `CoarseSpace.relPow`: `(V^k).inv = (V.inv)^k`. -/
theorem relPow_inv (V : SetRel X X) (k : ℕ) : (relPow V k).inv = relPow V.inv k := by
  induction k with
  | zero => exact SetRel.inv_id
  | succ k ih =>
    have hcomm : V.inv ○ relPow V.inv k = relPow V.inv (k + 1) := by
      simpa only [relPow_one, Nat.add_comm 1 k] using (relPow_add V.inv 1 k).symm
    rw [relPow_succ, SetRel.inv_comp, ih, hcomm]

/-- Relational powers of a symmetric relation are invariant under inversion. -/
theorem relPow_inv_of_isSymm (V : SetRel X X) [V.IsSymm] (k : ℕ) :
    (relPow V k).inv = relPow V k := by rw [relPow_inv, SetRel.inv_eq_self]

/-- Relational powers of a reflexive relation remain reflexive. -/
theorem isRefl_relPow (V : SetRel X X) [V.IsRefl] (k : ℕ) : (relPow V k).IsRefl := by
  induction k with
  | zero => exact ⟨fun _ ↦ rfl⟩
  | succ _ ih => exact @SetRel.IsRefl.comp _ _ _ ih ‹_›

/-- Relational powers of a symmetric relation remain symmetric. -/
theorem isSymm_relPow (V : SetRel X X) [V.IsSymm] (k : ℕ) : (relPow V k).IsSymm :=
  SetRel.inv_eq_self_iff.mp (relPow_inv_of_isSymm V k)

/-- Iterated relational powers of a controlled set are controlled. -/
theorem IsControlled.relPow [CoarseSpace X] {V : SetRel X X} (hV : IsControlled V) (k : ℕ) :
    IsControlled (CoarseSpace.relPow V k) := by
  induction k with
  | zero => exact isControlled_id
  | succ _ ih => exact ih.comp hV

/-- Construct a `CoarseSpace X` from a family `P : Set (SetRel X X)` containing `SetRel.id` and
closed under subsets, binary unions, relational inversion, and relational composition. -/
@[instance_reducible] def ofIsControlled (P : Set (SetRel X X)) (id_mem : SetRel.id ∈ P)
    (subset_mem : ∀ ⦃E F : SetRel X X⦄, E ∈ P → F ⊆ E → F ∈ P)
    (union_mem : ∀ ⦃E F : SetRel X X⦄, E ∈ P → F ∈ P → E ∪ F ∈ P)
    (inv_mem : ∀ ⦃E : SetRel X X⦄, E ∈ P → E.inv ∈ P)
    (comp_mem : ∀ ⦃E F : SetRel X X⦄, E ∈ P → F ∈ P → E ○ F ∈ P) : CoarseSpace X where
  entourages :=
    { carrier := P
      lower' := fun _ _ hFE hE ↦ subset_mem hE hFE
      nonempty' := ⟨SetRel.id, id_mem⟩
      directed' := fun E hE F hF ↦ ⟨E ∪ F, union_mem hE hF, subset_union_left, subset_union_right⟩ }
  id_mem := id_mem
  inv_mem := fun hE ↦ inv_mem hE
  comp_mem := fun hE hF ↦ comp_mem hE hF

@[grind norm] theorem isControlled_ofIsControlled_iff {P : Set (SetRel X X)}
    {h_id h_sub h_un h_inv h_comp} {E : SetRel X X} :
    @IsControlled X (ofIsControlled P h_id h_sub h_un h_inv h_comp) E ↔ E ∈ P := .rfl

end Foundations

section ConnectednessAndBornologies

variable {X : Type*} [CoarseSpace X]

/-- The **coarse connectivity relation** `x ~_ℰ y`, holding when `{(x, y)}` is controlled. -/
def CoarselyConnectedRel (x y : X) : Prop := IsControlled {(x, y)}

theorem coarselyConnectedRel_def (x y : X) :
    CoarselyConnectedRel x y ↔ IsControlled {(x, y)} := .rfl

/-- Reflexivity of `CoarseSpace.CoarselyConnectedRel`. -/
@[refl] theorem coarselyConnectedRel_refl (x : X) : CoarselyConnectedRel x x :=
  isControlled_id.mono (singleton_subset_iff.mpr rfl)

/-- Symmetry of `CoarseSpace.CoarselyConnectedRel`. -/
@[symm] theorem coarselyConnectedRel_symm {x y : X} (h : CoarselyConnectedRel x y) :
    CoarselyConnectedRel y x := h.inv.mono (singleton_subset_iff.mpr (mem_singleton (x, y)))

/-- Transitivity of `CoarseSpace.CoarselyConnectedRel`. -/
@[trans] theorem coarselyConnectedRel_trans {x y z : X} (hxy : CoarselyConnectedRel x y)
    (hyz : CoarselyConnectedRel y z) : CoarselyConnectedRel x z :=
  (hxy.comp hyz).mono (singleton_subset_iff.mpr ⟨y, mem_singleton _, mem_singleton _⟩)

variable (X) in
/-- The `Setoid` of coarse connected components on a coarse space `X`. -/
def componentSetoid : Setoid X :=
  ⟨CoarselyConnectedRel, coarselyConnectedRel_refl, coarselyConnectedRel_symm,
    coarselyConnectedRel_trans⟩

@[simp, grind =] theorem componentSetoid_rel {x y : X} :
    (componentSetoid X) x y ↔ CoarselyConnectedRel x y := Iff.rfl

variable (X) in
/-- A coarse space `X` is **coarsely connected** if every pair `{(x, y)}` is controlled. -/
class IsConnected : Prop where
  /-- Every singleton pair `{(x, y)}` belongs to `CoarseSpace.entourages`. -/
  isControlled_pair : ∀ x y : X, IsControlled {(x, y)}

theorem isConnected_iff : IsConnected X ↔ ∀ x y : X, IsControlled {(x, y)} :=
  ⟨fun h ↦ h.isControlled_pair, fun h ↦ ⟨h⟩⟩

/-- In a connected coarse space, every singleton pair `{p}` in `X × X` is controlled. -/
@[simp, grind .] theorem isControlled_singleton [IsConnected X] (p : X × X) : IsControlled {p} :=
  IsConnected.isControlled_pair p.1 p.2

/-- Every subsingleton coarse space is coarsely connected. -/
instance instIsConnectedOfSubsingleton [Subsingleton X] : IsConnected X where
  isControlled_pair x y := Subsingleton.elim x y ▸ coarselyConnectedRel_refl x

/-- In a coarsely connected space, every finite binary relation on `X` is controlled. -/
theorem _root_.Set.Finite.isControlled [IsConnected X] {E : SetRel X X} (hE : E.Finite) :
    IsControlled E :=
  biUnion_of_singleton E ▸ IsControlled.biUnion hE fun p _ ↦ isControlled_singleton p

/-- A coarse space is coarsely connected iff every finite subset of `X × X` is controlled. -/
theorem isConnected_iff_finite_isControlled :
    IsConnected X ↔ ∀ E : SetRel X X, E.Finite → IsControlled E :=
  ⟨fun h E hE ↦ @Set.Finite.isControlled X _ h E hE,
    fun h ↦ ⟨fun x y ↦ h {(x, y)} (finite_singleton _)⟩⟩

/-- A coarse space is coarsely connected iff every pair of points lies in the same coarse
connected component (`CoarseSpace.CoarselyConnectedRel`). -/
theorem isConnected_iff_coarselyConnectedRel :
    IsConnected X ↔ ∀ x y : X, CoarselyConnectedRel x y :=
  isConnected_iff

/-- A coarse space is coarsely connected iff the quotient by `CoarseSpace.componentSetoid` is a
subsingleton. -/
theorem isConnected_iff_subsingleton_quotient :
    IsConnected X ↔ Subsingleton (Quotient (componentSetoid X)) := by
  rw [isConnected_iff_coarselyConnectedRel]
  refine ⟨fun h ↦ ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun x y ↦ Quotient.sound (h x y)⟩,
    fun h x y ↦ Quotient.exact (h.elim (Quotient.mk (componentSetoid X) x)
      (Quotient.mk (componentSetoid X) y))⟩

/-- A subset `B ⊆ X` is **coarsely bounded** ($\mathcal{E}$-small, in $\mathcal{B}_{\mathcal{E}}$)
if `B ×ˢ B` is controlled. -/
def IsSmall (B : Set X) : Prop := IsControlled (B ×ˢ B)

theorem isSmall_def (B : Set X) : IsSmall B ↔ IsControlled (B ×ˢ B) := Iff.rfl

@[simp, grind .] theorem isSmall_empty : IsSmall (∅ : Set X) := by
  rw [isSmall_def, empty_prod]; exact isControlled_empty

@[simp, grind .] theorem IsSmall.singleton (x : X) : IsSmall ({x} : Set X) := by
  rw [isSmall_def, singleton_prod_singleton]; exact coarselyConnectedRel_refl x

/-- Subsets of coarsely small sets are coarsely small. -/
theorem IsSmall.mono {A B : Set X} (hB : IsSmall B) (hAB : A ⊆ B) : IsSmall A :=
  IsControlled.mono hB (prod_mono hAB hAB)

/-- A subset `B ⊆ X` is **finitely coarsely bounded** (in $\widetilde{\mathcal{B}}_{\mathcal{E}}$)
if `B ⊆ E.image F` for some finite `F ⊆ X` and controlled `E`. -/
def IsBounded (B : Set X) : Prop :=
  ∃ F : Set X, F.Finite ∧ ∃ E : SetRel X X, IsControlled E ∧ B ⊆ E.image F

theorem isBounded_def (B : Set X) :
    IsBounded B ↔ ∃ F : Set X, F.Finite ∧ ∃ E : SetRel X X, IsControlled E ∧ B ⊆ E.image F := .rfl

@[simp, grind .] theorem isBounded_empty : IsBounded (∅ : Set X) :=
  ⟨∅, finite_empty, SetRel.id, isControlled_id, empty_subset _⟩

@[simp, grind .] theorem isBounded_singleton (x : X) : IsBounded ({x} : Set X) :=
  ⟨{x}, finite_singleton x, SetRel.id, isControlled_id, by simp⟩

/-- Subsets of finitely coarsely bounded sets are finitely coarsely bounded. -/
theorem IsBounded.mono {A B : Set X} (hB : IsBounded B) (hAB : A ⊆ B) : IsBounded A :=
  let ⟨F, hF, E, hE, hsub⟩ := hB; ⟨F, hF, E, hE, hAB.trans hsub⟩

/-- Binary unions of finitely coarsely bounded sets are finitely coarsely bounded. -/
theorem IsBounded.union {A B : Set X} (hA : IsBounded A) (hB : IsBounded B) :
    IsBounded (A ∪ B) := by
  rcases hA with ⟨F₁, hF₁, E₁, hE₁, hsub₁⟩; rcases hB with ⟨F₂, hF₂, E₂, hE₂, hsub₂⟩
  refine ⟨F₁ ∪ F₂, hF₁.union hF₂, E₁ ∪ E₂, hE₁.union hE₂, union_subset ?_ ?_⟩
  · exact hsub₁.trans ((SetRel.image_subset_image subset_union_left).trans
      (SetRel.image_subset_image_left subset_union_left))
  · exact hsub₂.trans ((SetRel.image_subset_image subset_union_right).trans
      (SetRel.image_subset_image_left subset_union_right))

@[simp, grind =] theorem isBounded_union {A B : Set X} :
    IsBounded (A ∪ B) ↔ IsBounded A ∧ IsBounded B :=
  ⟨fun h ↦ ⟨h.mono subset_union_left, h.mono subset_union_right⟩, fun h ↦ h.1.union h.2⟩

/-- Every finite subset of a coarse space is finitely coarsely bounded. -/
theorem IsBounded.of_finite {F : Set X} (hF : F.Finite) : IsBounded F :=
  ⟨F, hF, SetRel.id, isControlled_id, by simp⟩

/-- Relational thickening of a finitely coarsely bounded set by a controlled set is bounded. -/
theorem IsBounded.image_isControlled {B : Set X} {E : SetRel X X} (hB : IsBounded B)
    (hE : IsControlled E) : IsBounded (E.image B) :=
  let ⟨F, hF, E₀, hE₀, hsub⟩ := hB
  ⟨F, hF, E₀ ○ E, hE₀.comp hE, SetRel.image_comp E₀ E F ▸ SetRel.image_subset_image hsub⟩

variable (X) in
/-- The **induced covering bornology** $\widetilde{\mathcal{B}}_{\mathcal{E}}$ of `CoarseSpace X`
(defined explicitly rather than as a global instance to avoid diamonds on metric spaces). -/
@[instance_reducible] def toBornology : Bornology X :=
  Bornology.ofBounded {B : Set X | IsBounded B} isBounded_empty (fun _ hB _ hsub ↦ hB.mono hsub)
    (fun _ hA _ hB ↦ hA.union hB) isBounded_singleton

@[simp, grind norm] theorem isBounded_toBornology_iff {B : Set X} :
    @Bornology.IsBounded X (toBornology X) B ↔ IsBounded B := Bornology.isBounded_ofBounded_iff _

/-- Every coarsely small set ($\mathcal{B}_{\mathcal{E}}$) is finitely coarsely bounded. -/
theorem IsSmall.isBounded {B : Set X} (hB : IsSmall B) : IsBounded B := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact isBounded_empty
  · exact ⟨{x₀}, finite_singleton x₀, B ×ˢ B, hB, fun b hb ↦ ⟨x₀, mem_singleton x₀, hx₀, hb⟩⟩

/-- In a coarsely connected space, `IsBounded` and `IsSmall` coincide. -/
theorem isBounded_iff_isSmall [IsConnected X] {B : Set X} : IsBounded B ↔ IsSmall B := by
  refine ⟨fun ⟨F, hF, E, hE, hsub⟩ ↦ ?_, IsSmall.isBounded⟩
  refine ((hE.inv.comp (hF.prod hF).isControlled).comp hE).mono fun ⟨b₁, b₂⟩ ⟨hb₁, hb₂⟩ ↦ ?_
  rcases hsub hb₁ with ⟨u₁, hu₁, hub₁⟩; rcases hsub hb₂ with ⟨u₂, hu₂, hub₂⟩
  exact ⟨u₂, ⟨u₁, hub₁, hu₁, hu₂⟩, hub₂⟩

variable (X) in
/-- The cobounded filter at infinity of `CoarseSpace X`. -/
def cobounded : Filter X := @Bornology.cobounded X (toBornology X)

theorem cobounded_def : cobounded X = @Bornology.cobounded X (toBornology X) := rfl

@[simp, grind =] theorem mem_cobounded_iff {s : Set X} : s ∈ cobounded X ↔ IsBounded sᶜ := by
  rw [cobounded_def, ← @Bornology.isCobounded_def X (toBornology X),
    ← @Bornology.isBounded_compl_iff X (toBornology X), isBounded_toBornology_iff]

/-- `C ⊆ X` is **coarsely dense** ($\mathcal{E}$-cobounded) if `V.image C = univ` for some
controlled `V`. -/
def IsCoarselyDense (C : Set X) : Prop := ∃ V : SetRel X X, IsControlled V ∧ V.image C = Set.univ

theorem isCoarselyDense_def (C : Set X) :
    IsCoarselyDense C ↔ ∃ V : SetRel X X, IsControlled V ∧ V.image C = Set.univ := Iff.rfl

@[simp, grind .] theorem isCoarselyDense_univ : IsCoarselyDense (Set.univ : Set X) :=
  ⟨SetRel.id, isControlled_id, SetRel.image_id Set.univ⟩

/-- Supersets of coarsely dense sets are coarsely dense. -/
theorem IsCoarselyDense.mono {C D : Set X} (hC : IsCoarselyDense C) (hCD : C ⊆ D) :
    IsCoarselyDense D :=
  let ⟨V, hV, hcov⟩ := hC
  ⟨V, hV, univ_subset_iff.mp (hcov.symm.subset.trans (SetRel.image_subset_image hCD))⟩

@[simp, grind =] theorem isCoarselyDense_empty_iff : IsCoarselyDense (∅ : Set X) ↔ IsEmpty X := by
  rw [isCoarselyDense_def]
  simp only [SetRel.image_empty_right, eq_comm (a := (∅ : Set X)), univ_eq_empty_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨SetRel.id, isControlled_id, h⟩⟩

end ConnectednessAndBornologies

section CompleteLatticeAndFunctors

variable {X Y Z : Type*}

/-- Coarse structures on `X` form a complete lattice under refinement (`c₁ ≤ c₂` iff every
`c₁`-controlled relation is `c₂`-controlled), with `⊥ = {E | E ⊆ SetRel.id}` and `⊤ = Set.univ`. -/
instance instCompleteLattice : CompleteLattice (CoarseSpace X) :=
  let sInfAux (S : Set (CoarseSpace X)) : CoarseSpace X :=
    ofIsControlled {E | ∀ c ∈ S, @IsControlled X c E} (fun c _ ↦ @isControlled_id X c)
      (fun _ _ hE hFE c hc ↦ @IsControlled.mono X c _ _ (hE c hc) hFE)
      (fun _ _ hE hF c hc ↦ @IsControlled.union X c _ _ (hE c hc) (hF c hc))
      (fun _ hE c hc ↦ @IsControlled.inv X c _ (hE c hc))
      (fun _ _ hE hF c hc ↦ @IsControlled.comp X c _ _ (hE c hc) (hF c hc))
  { le c₁ c₂ := ∀ ⦃E : SetRel X X⦄, @IsControlled X c₁ E → @IsControlled X c₂ E
    le_refl _ _ h := h
    le_trans _ _ _ h₁₂ h₂₃ _ h := h₂₃ (h₁₂ h)
    le_antisymm _ _ h₁₂ h₂₁ := ext fun _ ↦ ⟨fun h ↦ h₁₂ h, fun h ↦ h₂₁ h⟩
    inf c₁ c₂ := ofIsControlled {E | @IsControlled X c₁ E ∧ @IsControlled X c₂ E}
      ⟨@isControlled_id X c₁, @isControlled_id X c₂⟩
      (fun _ _ hE hFE ↦ ⟨@IsControlled.mono X c₁ _ _ hE.1 hFE,
        @IsControlled.mono X c₂ _ _ hE.2 hFE⟩)
      (fun _ _ hE hF ↦ ⟨@IsControlled.union X c₁ _ _ hE.1 hF.1,
        @IsControlled.union X c₂ _ _ hE.2 hF.2⟩)
      (fun _ hE ↦ ⟨@IsControlled.inv X c₁ _ hE.1, @IsControlled.inv X c₂ _ hE.2⟩)
      (fun _ _ hE hF ↦ ⟨@IsControlled.comp X c₁ _ _ hE.1 hF.1,
        @IsControlled.comp X c₂ _ _ hE.2 hF.2⟩)
    inf_le_left _ _ _ h := h.1
    inf_le_right _ _ _ h := h.2
    le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
    sInf := sInfAux
    isGLB_sInf _ := ⟨fun c hc _ h ↦ h c hc, fun _ hc _ h c hcS ↦ hc hcS h⟩
    sup c₁ c₂ := sInfAux {c | (∀ ⦃F⦄, @IsControlled X c₁ F → @IsControlled X c F) ∧
      (∀ ⦃F⦄, @IsControlled X c₂ F → @IsControlled X c F)}
    le_sup_left _ _ _ h _ hc := hc.1 h
    le_sup_right _ _ _ h _ hc := hc.2 h
    sup_le _ _ c h₁ h₂ _ h := h c ⟨h₁, h₂⟩
    sSup S := sInfAux {c | ∀ c' ∈ S, ∀ ⦃F⦄, @IsControlled X c' F → @IsControlled X c F}
    isLUB_sSup _ := ⟨fun c' hc' _ h c hc ↦ hc c' hc' h, fun c hc _ h ↦ h c fun _ hc' ↦ hc hc'⟩
    top := ofIsControlled Set.univ (mem_univ _) (fun _ _ _ _ ↦ mem_univ _)
      (fun _ _ _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (fun _ _ _ _ ↦ mem_univ _)
    le_top _ _ _ := mem_univ _
    bot := ofIsControlled {E | E ⊆ SetRel.id} Subset.rfl (fun _ _ hE hFE ↦ hFE.trans hE)
      (fun _ _ hE hF ↦ union_subset hE hF) (fun _ hE _ hp ↦ (hE hp).symm)
      (fun _ _ hE hF _ ⟨_, hpz, hzq⟩ ↦ (hE hpz).trans (hF hzq))
    bot_le c _ hE := @IsControlled.mono X c _ _ (@isControlled_id X c) hE }

/-- `CoarseSpace X` is inhabited by the discrete coarse structure `⊥`. -/
instance instInhabited : Inhabited (CoarseSpace X) := ⟨⊥⟩

theorem le_def {c₁ c₂ : CoarseSpace X} :
    c₁ ≤ c₂ ↔ ∀ ⦃E : SetRel X X⦄, @IsControlled X c₁ E → @IsControlled X c₂ E := Iff.rfl

/-- In the discrete coarse structure `⊥`, `E` is controlled iff `E ⊆ SetRel.id`. -/
@[simp, grind norm] theorem isControlled_bot_iff {E : SetRel X X} :
    @IsControlled X ⊥ E ↔ E ⊆ SetRel.id := Iff.rfl

/-- Every relation is controlled in the indiscrete coarse structure `⊤`. -/
@[simp, grind norm] theorem isControlled_top (E : SetRel X X) : @IsControlled X ⊤ E := trivial

/-- Discrete and indiscrete coarse structures coincide iff `X` is a subsingleton. -/
theorem bot_eq_top_iff_subsingleton : (⊥ : CoarseSpace X) = ⊤ ↔ Subsingleton X := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩,
    fun _ ↦ ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ p _ ↦ Subsingleton.elim p.1 p.2⟩⟩
  exact isControlled_bot_iff.mp (h.symm ▸ isControlled_top {(x, y)}) (mem_singleton (x, y))

@[grind norm] theorem isControlled_inf_iff {c₁ c₂ : CoarseSpace X} {E : SetRel X X} :
    @IsControlled X (c₁ ⊓ c₂) E ↔ @IsControlled X c₁ E ∧ @IsControlled X c₂ E := Iff.rfl

@[simp, grind norm] theorem isControlled_sInf_iff {S : Set (CoarseSpace X)} {E : SetRel X X} :
    @IsControlled X (sInf S) E ↔ ∀ c ∈ S, @IsControlled X c E := Iff.rfl

@[simp, grind norm] theorem isControlled_iInf_iff {ι : Sort*} {f : ι → CoarseSpace X}
    {E : SetRel X X} : @IsControlled X (⨅ i, f i) E ↔ ∀ i, @IsControlled X (f i) E := by
  rw [iInf, isControlled_sInf_iff, forall_mem_range]

/-- The **minimal connected coarse structure** $\mathcal{E}_{\mathrm{min}}(X)$, in which `E` is
controlled iff `E \ SetRel.id` is finite. -/
@[instance_reducible] def minConnected (X : Type*) : CoarseSpace X :=
  ofIsControlled {E : SetRel X X | (E \ SetRel.id).Finite} (by simp)
    (fun _ _ hE hFE ↦ hE.subset fun _ hp ↦ ⟨hFE hp.1, hp.2⟩)
    (fun E F hE hF ↦ by
      change ((E ∪ F) \ SetRel.id).Finite; rw [union_sdiff_distrib]; exact hE.union hF)
    (fun _ hE ↦ (hE.image Prod.swap).subset fun ⟨x, y⟩ ⟨hxy, hne⟩ ↦
      ⟨(y, x), ⟨hxy, fun h ↦ hne h.symm⟩, rfl⟩)
    (fun E₁ E₂ h₁ h₂ ↦ by
      have hcomp : ((E₁ \ SetRel.id) ○ (E₂ \ SetRel.id)).Finite :=
        ((h₁.prod h₂).image (fun q : (X × X) × (X × X) ↦ (q.1.1, q.2.2))).subset
          fun ⟨x, z⟩ ⟨y, hxy, hyz⟩ ↦ ⟨((x, y), (y, z)), ⟨hxy, hyz⟩, rfl⟩
      refine ((h₁.union h₂).union hcomp).subset fun ⟨x, z⟩ ⟨⟨y, hxy, hyz⟩, hxz⟩ ↦ ?_
      classical
      by_cases hxy_eq : x = y
      · subst hxy_eq; exact Or.inl (Or.inr ⟨hyz, hxz⟩)
      · by_cases hyz_eq : y = z
        · subst hyz_eq; exact Or.inl (Or.inl ⟨hxy, hxz⟩)
        · exact Or.inr ⟨y, ⟨hxy, hxy_eq⟩, ⟨hyz, hyz_eq⟩⟩)

@[simp, grind norm] theorem isControlled_minConnected_iff {E : SetRel X X} :
    @IsControlled X (minConnected X) E ↔ (E \ SetRel.id).Finite := Iff.rfl

/-- `CoarseSpace.minConnected X` is coarsely connected. -/
theorem isConnected_minConnected (X : Type*) : @IsConnected X (minConnected X) :=
  @IsConnected.mk X (minConnected X) fun x y ↦ (finite_singleton (x, y)).sdiff

/-- `CoarseSpace.minConnected X` is the finest coarsely connected coarse structure on `X`. -/
theorem minConnected_le_iff_isConnected {c : CoarseSpace X} :
    minConnected X ≤ c ↔ @IsConnected X c := by
  refine ⟨fun h ↦ @IsConnected.mk X c fun x y ↦
    h ((isConnected_minConnected X).isControlled_pair x y), fun h E hE ↦ ?_⟩
  have hfin : @IsControlled X c (E \ SetRel.id) :=
    (@isConnected_iff_finite_isControlled X c).mp h _ hE
  refine (@IsControlled.union X c _ _ (@isControlled_id X c) hfin).mono fun p hp ↦ ?_
  classical exact if hid : p ∈ SetRel.id then Or.inl hid else Or.inr ⟨hp, hid⟩

/-- The coarse structure on `X` generated by `G : Set (SetRel X X)`. -/
@[instance_reducible] def generateFrom (G : Set (SetRel X X)) : CoarseSpace X :=
  sInf {c : CoarseSpace X | ∀ E ∈ G, @IsControlled X c E}

theorem generateFrom_def (G : Set (SetRel X X)) :
    generateFrom G = sInf {c : CoarseSpace X | ∀ E ∈ G, @IsControlled X c E} := rfl

/-- Every generator `E ∈ G` is controlled in `CoarseSpace.generateFrom G`. -/
theorem isControlled_generateFrom_of_mem {G : Set (SetRel X X)} {E : SetRel X X} (hE : E ∈ G) :
    @IsControlled X (generateFrom G) E := fun _ hc ↦ hc E hE

theorem generateFrom_le_iff {G : Set (SetRel X X)} {c : CoarseSpace X} :
    generateFrom G ≤ c ↔ G ⊆ {E | @IsControlled X c E} :=
  ⟨fun h _ hE ↦ h (isControlled_generateFrom_of_mem hE), fun h _ hE ↦ hE c fun _ hF ↦ h hF⟩

/-- Monotonicity of `CoarseSpace.generateFrom` with respect to generator inclusion. -/
@[mono, gcongr] theorem generateFrom_mono {G₁ G₂ : Set (SetRel X X)} (h : G₁ ⊆ G₂) :
    generateFrom G₁ ≤ generateFrom G₂ :=
  generateFrom_le_iff.mpr fun _ hE ↦ isControlled_generateFrom_of_mem (h hE)

/-- Monotone Galois insertion between `Set (SetRel X X)` and `CoarseSpace X`. -/
def giGenerateFrom (X : Type*) :
    GaloisInsertion (generateFrom : Set (SetRel X X) → CoarseSpace X)
      (fun c ↦ {E | @IsControlled X c E}) :=
  ⟨fun G _ ↦ generateFrom G, fun _ _ ↦ generateFrom_le_iff,
    fun _ _ hE ↦ isControlled_generateFrom_of_mem hE, fun _ _ ↦ rfl⟩

@[simp] theorem generateFrom_setOf_isControlled (c : CoarseSpace X) :
    generateFrom {E | @IsControlled X c E} = c := (giGenerateFrom X).l_u_eq c

@[simp] theorem generateFrom_empty : generateFrom (∅ : Set (SetRel X X)) = ⊥ :=
  (giGenerateFrom X).gc.l_bot

private lemma foldr_comp_append (l₁ l₂ : List (SetRel X X)) :
    (l₁ ++ l₂).foldr SetRel.comp SetRel.id =
      l₁.foldr SetRel.comp SetRel.id ○ l₂.foldr SetRel.comp SetRel.id := by
  induction l₁ with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append, List.foldr_cons, ih, SetRel.comp_assoc]

private lemma foldr_comp_inv (l : List (SetRel X X)) :
    (l.foldr SetRel.comp SetRel.id).inv =
      (l.reverse.map SetRel.inv).foldr SetRel.comp SetRel.id := by
  induction l with
  | nil => exact SetRel.inv_id
  | cons _ _ ih =>
    rw [List.foldr_cons, SetRel.inv_comp, ih, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, foldr_comp_append, List.foldr_cons, List.foldr_nil, SetRel.comp_id]

private lemma isControlled_foldr_comp (c : CoarseSpace X) {G : Set (SetRel X X)}
    (hG : G ⊆ {E | @IsControlled X c E}) {l : List (SetRel X X)}
    (hl : ∀ A ∈ l, A ∈ insert SetRel.id (G ∪ SetRel.inv '' G)) :
    @IsControlled X c (l.foldr SetRel.comp SetRel.id) := by
  induction l with
  | nil => exact @isControlled_id X c
  | cons A l ih =>
    have hA : @IsControlled X c A := by
      rcases hl A List.mem_cons_self with rfl | hAG | ⟨B, hBG, rfl⟩
      · exact @isControlled_id X c
      · exact hG hAG
      · exact @IsControlled.inv X c _ (hG hBG)
    exact @IsControlled.comp X c _ _ hA (ih fun B hB ↦ hl B (List.mem_cons_of_mem A hB))

/-- Explicit relational-word characterization of `CoarseSpace.generateFrom G`: `E` is controlled
in `generateFrom G` iff `E` is contained in a finite union of non-empty relational products
`G₁ ○ ⋯ ○ Gₖ` (`k ≥ 1`) with each factor in `{SetRel.id} ∪ G ∪ {A.inv | A ∈ G}`. -/
theorem isControlled_generateFrom_iff {G : Set (SetRel X X)} {E : SetRel X X} :
    @IsControlled X (generateFrom G) E ↔
      ∃ T : Set (List (SetRel X X)), T.Finite ∧
        (∀ l ∈ T, l ≠ [] ∧ ∀ A ∈ l, A ∈ insert SetRel.id (G ∪ SetRel.inv '' G)) ∧
        E ⊆ ⋃ l ∈ T, l.foldr SetRel.comp SetRel.id := by
  let W : Set (SetRel X X) := {E | ∃ T : Set (List (SetRel X X)), T.Finite ∧
    (∀ l ∈ T, l ≠ [] ∧ ∀ A ∈ l, A ∈ insert SetRel.id (G ∪ SetRel.inv '' G)) ∧
    E ⊆ ⋃ l ∈ T, l.foldr SetRel.comp SetRel.id}
  have hid : SetRel.id ∈ W := ⟨{[SetRel.id]}, finite_singleton _, fun l hl ↦ by
    rw [mem_singleton_iff.mp hl]
    exact ⟨List.cons_ne_nil _ _, fun A hA ↦ List.mem_singleton.mp hA ▸ mem_insert _ _⟩, by simp⟩
  have hsub : ∀ ⦃E F : SetRel X X⦄, E ∈ W → F ⊆ E → F ∈ W :=
    fun _ _ ⟨T, hT, hTl, hE⟩ hFE ↦ ⟨T, hT, hTl, hFE.trans hE⟩
  have hunion : ∀ ⦃E F : SetRel X X⦄, E ∈ W → F ∈ W → E ∪ F ∈ W :=
    fun _ _ ⟨T₁, hT₁, hT₁l, hE₁⟩ ⟨T₂, hT₂, hT₂l, hE₂⟩ ↦
      ⟨T₁ ∪ T₂, hT₁.union hT₂, fun l hl ↦ hl.elim (hT₁l l) (hT₂l l),
        biUnion_union T₁ T₂ (fun l : List (SetRel X X) ↦ l.foldr SetRel.comp SetRel.id) ▸
          union_subset_union hE₁ hE₂⟩
  have hinv : ∀ ⦃E : SetRel X X⦄, E ∈ W → E.inv ∈ W := by
    rintro E₀ ⟨T, hT, hTl, hE₀⟩
    refine ⟨(fun l : List (SetRel X X) ↦ l.reverse.map SetRel.inv) '' T, hT.image _, ?_, ?_⟩
    · rintro _ ⟨l, hlT, rfl⟩; refine ⟨by simp [(hTl l hlT).1], fun B hB ↦ ?_⟩
      rcases List.mem_map.mp hB with ⟨A, hA, rfl⟩
      rcases (hTl l hlT).2 A (List.mem_reverse.mp hA) with rfl | hAG | ⟨C, hCG, rfl⟩
      · rw [SetRel.inv_id]; exact mem_insert _ _
      · exact Or.inr (Or.inr ⟨A, hAG, rfl⟩)
      · exact Or.inr (Or.inl (SetRel.inv_inv (R := C) ▸ hCG))
    · intro p hp; rcases mem_iUnion₂.mp (hE₀ hp) with ⟨l, hlT, hpl⟩
      have hpinv : p ∈ (l.foldr SetRel.comp SetRel.id).inv := hpl
      rw [foldr_comp_inv] at hpinv; exact mem_iUnion₂.mpr ⟨_, ⟨l, hlT, rfl⟩, hpinv⟩
  have hcomp : ∀ ⦃E F : SetRel X X⦄, E ∈ W → F ∈ W → E ○ F ∈ W := by
    rintro E₁ E₂ ⟨T₁, hT₁, hT₁l, hE₁⟩ ⟨T₂, hT₂, hT₂l, hE₂⟩
    refine ⟨(fun q : List (SetRel X X) × List (SetRel X X) ↦ q.1 ++ q.2) '' (T₁ ×ˢ T₂),
      (hT₁.prod hT₂).image _, ?_, ?_⟩
    · rintro _ ⟨⟨l₁, l₂⟩, ⟨hl₁, hl₂⟩, rfl⟩
      exact ⟨List.append_ne_nil_of_left_ne_nil (hT₁l l₁ hl₁).1 l₂,
        fun A hA ↦ (List.mem_append.mp hA).elim ((hT₁l l₁ hl₁).2 A) ((hT₂l l₂ hl₂).2 A)⟩
    · rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
      rcases mem_iUnion₂.mp (hE₁ hxy) with ⟨l₁, hl₁, hxyl₁⟩
      rcases mem_iUnion₂.mp (hE₂ hyz) with ⟨l₂, hl₂, hyzl₂⟩
      refine mem_iUnion₂.mpr ⟨l₁ ++ l₂, ⟨(l₁, l₂), ⟨hl₁, hl₂⟩, rfl⟩, ?_⟩
      rw [foldr_comp_append]; exact ⟨y, hxyl₁, hyzl₂⟩
  let cW : CoarseSpace X := ofIsControlled W hid hsub hunion hinv hcomp
  refine ⟨fun hE ↦ (generateFrom_le_iff.mpr fun A hA ↦ ⟨{[A]}, finite_singleton _, fun l hl ↦ by
    rw [mem_singleton_iff.mp hl]
    exact ⟨List.cons_ne_nil _ _,
      fun B hB ↦ List.mem_singleton.mp hB ▸ Or.inr (Or.inl hA)⟩, by simp⟩ : _ ≤ cW) hE, ?_⟩
  rintro ⟨T, hT, hTl, hE⟩ c hc
  exact @IsControlled.mono X c _ _
    (@IsControlled.biUnion X c _ T _ hT fun l hl ↦
      isControlled_foldr_comp c (fun _ hA ↦ hc _ hA) (hTl l hl).2) hE

/-- The **pullback** (initial) coarse structure on `X` along `f : X → Y`. -/
@[instance_reducible] def comap (f : X → Y) (cY : CoarseSpace Y) : CoarseSpace X :=
  ofIsControlled {E : SetRel X X | @IsControlled Y cY (Prod.map f f '' E)}
    (@IsControlled.mono Y cY _ _ (@isControlled_id Y cY) <| by
      rintro _ ⟨⟨x, y⟩, hxy, rfl⟩; exact congrArg f (SetRel.mem_id.mp hxy))
    (fun _ _ hE hFE ↦ @IsControlled.mono Y cY _ _ hE (image_mono hFE))
    (fun E F hE hF ↦ by
      change @IsControlled Y cY (Prod.map f f '' (E ∪ F))
      rw [image_union]; exact @IsControlled.union Y cY _ _ hE hF)
    (fun _ hE ↦ @IsControlled.mono Y cY _ _ (@IsControlled.inv Y cY _ hE) <| by
      rintro _ ⟨⟨x, y⟩, hxy, rfl⟩; exact ⟨(y, x), hxy, rfl⟩)
    (fun _ _ hE hF ↦ @IsControlled.mono Y cY _ _ (@IsControlled.comp Y cY _ _ hE hF) <| by
      rintro _ ⟨⟨x, z⟩, ⟨y, hxy, hyz⟩, rfl⟩
      exact ⟨f y, ⟨(x, y), hxy, rfl⟩, ⟨(y, z), hyz, rfl⟩⟩)

@[simp, grind norm] theorem isControlled_comap_iff {f : X → Y} {cY : CoarseSpace Y}
    {E : SetRel X X} :
    @IsControlled X (comap f cY) E ↔ @IsControlled Y cY (Prod.map f f '' E) := Iff.rfl

/-- Preimages `(f × f)⁻¹(F)` of `cY`-controlled relations are controlled in `comap f cY`. -/
theorem isControlled_comap_preimage {f : X → Y} {cY : CoarseSpace Y} {F : SetRel Y Y}
    (hF : @IsControlled Y cY F) : @IsControlled X (comap f cY) (Prod.map f f ⁻¹' F) :=
  isControlled_comap_iff.mpr (@IsControlled.mono Y cY _ _ hF (image_preimage_subset _ _))

@[simp] theorem comap_id (c : CoarseSpace X) : comap id c = c := ext fun _ ↦ by simp

/-- Contravariant functoriality of `CoarseSpace.comap` under map composition. -/
theorem comap_comp {f : X → Y} {g : Y → Z} (cZ : CoarseSpace Z) :
    comap f (comap g cZ) = comap (g ∘ f) cZ := by
  ext E; rw [isControlled_comap_iff, isControlled_comap_iff, isControlled_comap_iff, ← image_comp]
  rfl

/-- Monotonicity of `CoarseSpace.comap f` in the codomain coarse structure. -/
@[gcongr] theorem comap_mono {f : X → Y} {c₁ c₂ : CoarseSpace Y} (h : c₁ ≤ c₂) :
    comap f c₁ ≤ comap f c₂ := fun _ hE ↦ h hE

theorem le_comap_iff {f : X → Y} {cX : CoarseSpace X} {cY : CoarseSpace Y} :
    cX ≤ comap f cY ↔
      ∀ ⦃E : SetRel X X⦄, @IsControlled X cX E → @IsControlled Y cY (Prod.map f f '' E) := Iff.rfl

/-- The **pushforward** (final) coarse structure on `Y` along `f : X → Y`. -/
@[instance_reducible] def map (f : X → Y) (cX : CoarseSpace X) : CoarseSpace Y :=
  generateFrom ((fun E : SetRel X X ↦ Prod.map f f '' E) '' {E | @IsControlled X cX E})

theorem map_def (f : X → Y) (cX : CoarseSpace X) :
    map f cX =
      generateFrom ((fun E : SetRel X X ↦ Prod.map f f '' E) '' {E | @IsControlled X cX E}) := rfl

/-- Images `(f × f)(E)` of `cX`-controlled relations are controlled in `map f cX`. -/
theorem isControlled_map_image {f : X → Y} {cX : CoarseSpace X} {E : SetRel X X}
    (hE : @IsControlled X cX E) : @IsControlled Y (map f cX) (Prod.map f f '' E) :=
  isControlled_generateFrom_of_mem ⟨E, hE, rfl⟩

theorem map_le_iff {f : X → Y} {cX : CoarseSpace X} {cY : CoarseSpace Y} :
    map f cX ≤ cY ↔ cX ≤ comap f cY := by rw [map_def, generateFrom_le_iff, image_subset_iff]; rfl

/-- `CoarseSpace.map f` and `CoarseSpace.comap f` form a monotone Galois connection. -/
theorem gc_map_comap (f : X → Y) : GaloisConnection (map f) (comap f) := fun _ _ ↦ map_le_iff

@[simp] theorem map_id (c : CoarseSpace X) : map id c = c :=
  le_antisymm (map_le_iff.mpr (by rw [comap_id])) fun _ hE ↦ by
    simpa using isControlled_map_image (f := id) hE

/-- Covariant functoriality of `CoarseSpace.map` under map composition. -/
theorem map_comp {f : X → Y} {g : Y → Z} (cX : CoarseSpace X) :
    map g (map f cX) = map (g ∘ f) cX :=
  eq_of_forall_ge_iff fun _ ↦ by rw [map_le_iff, map_le_iff, comap_comp, map_le_iff]

/-- Monotonicity of `CoarseSpace.map f` in the domain coarse structure. -/
@[gcongr] theorem map_mono {f : X → Y} {c₁ c₂ : CoarseSpace X} (h : c₁ ≤ c₂) :
    map f c₁ ≤ map f c₂ := (gc_map_comap f).monotone_l h

@[simp] theorem map_bot (f : X → Y) : map f (⊥ : CoarseSpace X) = ⊥ := (gc_map_comap f).l_bot

end CompleteLatticeAndFunctors

end CoarseSpace

/-- Canonical subspace `CoarseSpace` instance on `{x // p x}`, pulled back along `Subtype.val`. -/
instance Subtype.instCoarseSpace {X : Type*} [c : CoarseSpace X] {p : X → Prop} :
    CoarseSpace (Subtype p) := CoarseSpace.comap Subtype.val c

/-- Canonical binary product `CoarseSpace` instance on `X × Y`. -/
instance Prod.instCoarseSpace {X Y : Type*} [cX : CoarseSpace X] [cY : CoarseSpace Y] :
    CoarseSpace (X × Y) := CoarseSpace.comap Prod.fst cX ⊓ CoarseSpace.comap Prod.snd cY

/-- Canonical indexed product `CoarseSpace` instance on `∀ i, X i`. -/
instance Pi.instCoarseSpace {ι : Type*} {X : ι → Type*} [c : ∀ i, CoarseSpace (X i)] :
    CoarseSpace (∀ i, X i) := ⨅ i, CoarseSpace.comap (Function.eval i) (c i)

namespace CoarseSpace

section Constructions

@[simp high, grind =] theorem isControlled_subtype_iff {X : Type*} [CoarseSpace X] {p : X → Prop}
    {E : SetRel (Subtype p) (Subtype p)} :
    IsControlled E ↔ IsControlled (Prod.map (Subtype.val : Subtype p → X) Subtype.val '' E) := .rfl

@[simp, grind =] theorem isControlled_prod_iff {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    {E : SetRel (X × Y) (X × Y)} :
    IsControlled E ↔
      IsControlled (Prod.map Prod.fst Prod.fst '' E) ∧
        IsControlled (Prod.map Prod.snd Prod.snd '' E) := Iff.rfl

@[simp high] theorem isControlled_pi_iff {ι : Type*} {X : ι → Type*} [∀ i, CoarseSpace (X i)]
    {E : SetRel (∀ i, X i) (∀ i, X i)} :
    IsControlled E ↔ ∀ i, IsControlled (Prod.map (Function.eval i) (Function.eval i) '' E) := by
  change @IsControlled (∀ i, X i) (⨅ i, comap (Function.eval i) inferInstance) E ↔ _; simp

end Constructions

section CanonicalStructures

/-- The **extended-metric coarse structure** $\mathcal{E}_{d_e}$ on a `PseudoEMetricSpace X`. -/
@[instance_reducible] def ofPseudoEMetricSpace (X : Type*) [PseudoEMetricSpace X] :
    CoarseSpace X :=
  ofIsControlled {E : SetRel X X | ∃ R : ℝ≥0, ∀ p ∈ E, edist p.1 p.2 ≤ R}
    ⟨0, fun p hp ↦ by rw [SetRel.mem_id.mp hp, edist_self]; exact le_rfl⟩
    (fun _ _ ⟨R, hR⟩ hFE ↦ ⟨R, fun p hp ↦ hR p (hFE hp)⟩)
    (fun _ _ ⟨R₁, hR₁⟩ ⟨R₂, hR₂⟩ ↦ ⟨max R₁ R₂, fun p hp ↦ hp.elim
      (fun h ↦ (hR₁ p h).trans (ENNReal.coe_le_coe.mpr (le_max_left _ _)))
      (fun h ↦ (hR₂ p h).trans (ENNReal.coe_le_coe.mpr (le_max_right _ _)))⟩)
    (fun _ ⟨R, hR⟩ ↦ ⟨R, fun p hp ↦ edist_comm p.1 p.2 ▸ hR (p.2, p.1) hp⟩)
    (fun _ _ ⟨R₁, hR₁⟩ ⟨R₂, hR₂⟩ ↦ ⟨R₁ + R₂, fun p ⟨y, h₁, h₂⟩ ↦
      (edist_triangle p.1 y p.2).trans
        (ENNReal.coe_add R₁ R₂ ▸ add_le_add (hR₁ (p.1, y) h₁) (hR₂ (y, p.2) h₂))⟩)

@[simp, grind norm] theorem isControlled_ofPseudoEMetricSpace_iff {X : Type*}
    [PseudoEMetricSpace X] {E : SetRel X X} :
    @IsControlled X (ofPseudoEMetricSpace X) E ↔ ∃ R : ℝ≥0, ∀ p ∈ E, edist p.1 p.2 ≤ R := Iff.rfl

/-- Two points lie in the same coarse connected component of `ofPseudoEMetricSpace X` iff
`edist x y < ⊤`. -/
theorem coarselyConnectedRel_ofPseudoEMetricSpace_iff {X : Type*} [PseudoEMetricSpace X]
    {x y : X} : @CoarselyConnectedRel X (ofPseudoEMetricSpace X) x y ↔ edist x y < ⊤ := by
  rw [@coarselyConnectedRel_def X (ofPseudoEMetricSpace X), isControlled_ofPseudoEMetricSpace_iff]
  refine ⟨fun ⟨R, hR⟩ ↦ (hR (x, y) (mem_singleton _)).trans_lt ENNReal.coe_lt_top, fun h ↦
    ⟨(edist x y).toNNReal, fun p hp ↦ by rw [mem_singleton_iff.mp hp, ENNReal.coe_toNNReal h.ne]⟩⟩

/-- `ofPseudoEMetricSpace X` is coarsely connected iff `edist x y < ⊤` for all `x, y : X`. -/
theorem isConnected_ofPseudoEMetricSpace_iff {X : Type*} [PseudoEMetricSpace X] :
    @IsConnected X (ofPseudoEMetricSpace X) ↔ ∀ x y : X, edist x y < ⊤ := by
  simp_rw [@isConnected_iff X (ofPseudoEMetricSpace X), ← coarselyConnectedRel_def,
    coarselyConnectedRel_ofPseudoEMetricSpace_iff]

/-- The **bounded metric coarse structure** $\mathcal{E}_d$ on a `PseudoMetricSpace X`. -/
@[instance_reducible] def ofPseudoMetricSpace (X : Type*) [PseudoMetricSpace X] : CoarseSpace X :=
  ofIsControlled {E : SetRel X X | ∃ R ≥ 0, ∀ p ∈ E, dist p.1 p.2 ≤ R}
    ⟨0, le_rfl, fun p hp ↦ by rw [SetRel.mem_id.mp hp, dist_self]⟩
    (fun _ _ ⟨R, hR₀, hR⟩ hFE ↦ ⟨R, hR₀, fun p hp ↦ hR p (hFE hp)⟩)
    (fun _ _ ⟨R₁, hR₁₀, hR₁⟩ ⟨R₂, _, hR₂⟩ ↦ ⟨max R₁ R₂, hR₁₀.trans (le_max_left _ _),
      fun p hp ↦ hp.elim (fun h ↦ (hR₁ p h).trans (le_max_left _ _))
        (fun h ↦ (hR₂ p h).trans (le_max_right _ _))⟩)
    (fun _ ⟨R, hR₀, hR⟩ ↦ ⟨R, hR₀, fun p hp ↦ dist_comm p.1 p.2 ▸ hR (p.2, p.1) hp⟩)
    (fun _ _ ⟨R₁, hR₁₀, hR₁⟩ ⟨R₂, hR₂₀, hR₂⟩ ↦ ⟨R₁ + R₂, add_nonneg hR₁₀ hR₂₀,
      fun p ⟨y, h₁, h₂⟩ ↦
        (dist_triangle p.1 y p.2).trans (add_le_add (hR₁ (p.1, y) h₁) (hR₂ (y, p.2) h₂))⟩)

@[simp, grind norm] theorem isControlled_ofPseudoMetricSpace_iff {X : Type*} [PseudoMetricSpace X]
    {E : SetRel X X} :
    @IsControlled X (ofPseudoMetricSpace X) E ↔ ∃ R ≥ 0, ∀ p ∈ E, dist p.1 p.2 ≤ R := Iff.rfl

/-- On a pseudometric space, `ofPseudoMetricSpace X` coincides with `ofPseudoEMetricSpace X`. -/
theorem ofPseudoMetricSpace_eq_ofPseudoEMetricSpace (X : Type*) [PseudoMetricSpace X] :
    ofPseudoMetricSpace X = ofPseudoEMetricSpace X := by
  ext E; rw [isControlled_ofPseudoMetricSpace_iff, isControlled_ofPseudoEMetricSpace_iff]
  refine ⟨fun ⟨R, _, hR⟩ ↦ ⟨Real.toNNReal R, fun p hp ↦ by
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hR p hp)⟩, fun ⟨R, hR⟩ ↦
    ⟨R, R.coe_nonneg, fun p hp ↦ ?_⟩⟩
  have hp' := hR p hp; rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hp'
  exact (ENNReal.ofReal_le_ofReal_iff R.coe_nonneg).mp hp'

/-- Every pseudometric space is coarsely connected in its bounded metric coarse structure. -/
theorem isConnected_ofPseudoMetricSpace (X : Type*) [PseudoMetricSpace X] :
    @IsConnected X (ofPseudoMetricSpace X) :=
  @IsConnected.mk X (ofPseudoMetricSpace X) fun x y ↦
    ⟨dist x y, dist_nonneg, fun p hp ↦ by rw [mem_singleton_iff.mp hp]⟩

theorem isSmall_ofPseudoMetricSpace_iff {X : Type*} [PseudoMetricSpace X] {B : Set X} :
    @IsSmall X (ofPseudoMetricSpace X) B ↔ Bornology.IsBounded B := by
  rw [@isSmall_def X (ofPseudoMetricSpace X), isControlled_ofPseudoMetricSpace_iff,
    Metric.isBounded_iff_exists_ge 0]
  exact ⟨fun ⟨R, hR₀, hR⟩ ↦ ⟨R, hR₀, fun x hx y hy ↦ hR (x, y) ⟨hx, hy⟩⟩,
    fun ⟨R, hR₀, hR⟩ ↦ ⟨R, hR₀, fun p hp ↦ hR hp.1 hp.2⟩⟩

/-- `B ⊆ X` is finitely coarsely bounded in `ofPseudoMetricSpace X` iff it is metric-bounded. -/
theorem isBounded_ofPseudoMetricSpace_iff {X : Type*} [PseudoMetricSpace X] {B : Set X} :
    @IsBounded X (ofPseudoMetricSpace X) B ↔ Bornology.IsBounded B :=
  (@isBounded_iff_isSmall X (ofPseudoMetricSpace X) (isConnected_ofPseudoMetricSpace X) B).trans
    isSmall_ofPseudoMetricSpace_iff

/-- The induced covering bornology of `ofPseudoMetricSpace X` equals the metric bornology of `X`. -/
theorem toBornology_ofPseudoMetricSpace_eq (X : Type*) [PseudoMetricSpace X] :
    @toBornology X (ofPseudoMetricSpace X) = ‹PseudoMetricSpace X›.toBornology :=
  Bornology.ext_iff_isBounded.mpr fun _ ↦
    (@isBounded_toBornology_iff X (ofPseudoMetricSpace X)).trans isBounded_ofPseudoMetricSpace_iff

/-- Subspace pullback of `ofPseudoMetricSpace X` to `Subtype p` equals
`ofPseudoMetricSpace (Subtype p)`. -/
theorem comap_subtype_ofPseudoMetricSpace_eq {X : Type*} [PseudoMetricSpace X] (p : X → Prop) :
    comap (Subtype.val : Subtype p → X) (ofPseudoMetricSpace X) =
      ofPseudoMetricSpace (Subtype p) := by
  ext E; rw [isControlled_comap_iff, isControlled_ofPseudoMetricSpace_iff,
    isControlled_ofPseudoMetricSpace_iff]
  refine ⟨fun ⟨R, hR₀, hR⟩ ↦ ⟨R, hR₀, fun q hq ↦ hR (q.1.val, q.2.val) ⟨q, hq, rfl⟩⟩,
    fun ⟨R, hR₀, hR⟩ ↦ ⟨R, hR₀, ?_⟩⟩
  rintro _ ⟨q, hq, rfl⟩; exact hR q hq

/-- Product coarse structure of two metric coarse structures equals the metric coarse structure on
`X × Y`. -/
theorem prod_ofPseudoMetricSpace_eq (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    @Prod.instCoarseSpace X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) =
      ofPseudoMetricSpace (X × Y) := by
  ext E
  rw [@isControlled_prod_iff X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y),
    isControlled_ofPseudoMetricSpace_iff, isControlled_ofPseudoMetricSpace_iff,
    isControlled_ofPseudoMetricSpace_iff]
  simp_rw [Prod.dist_eq, max_le_iff]
  refine ⟨fun ⟨⟨R₁, hR₁₀, hR₁⟩, ⟨R₂, _, hR₂⟩⟩ ↦ ⟨max R₁ R₂, hR₁₀.trans (le_max_left _ _),
    fun p hp ↦ ⟨(hR₁ (p.1.1, p.2.1) ⟨p, hp, rfl⟩).trans (le_max_left _ _),
      (hR₂ (p.1.2, p.2.2) ⟨p, hp, rfl⟩).trans (le_max_right _ _)⟩⟩,
    fun ⟨R, hR₀, hR⟩ ↦ ⟨⟨R, hR₀, ?_⟩, ⟨R, hR₀, ?_⟩⟩⟩
  · rintro _ ⟨p, hp, rfl⟩; exact (hR p hp).1
  · rintro _ ⟨p, hp, rfl⟩; exact (hR p hp).2

/-- The **bornological coarse structure** $\mathcal{E}_{\mathcal{B}}$ of `Bornology X`. -/
@[instance_reducible] def ofBornology (X : Type*) [Bornology X] : CoarseSpace X :=
  ofIsControlled {E : SetRel X X | ∃ B : Set X, Bornology.IsBounded B ∧ E ⊆ SetRel.id ∪ B ×ˢ B}
    ⟨∅, Bornology.isBounded_empty, subset_union_left⟩
    (fun _ _ ⟨B, hB, hsub⟩ hFE ↦ ⟨B, hB, hFE.trans hsub⟩)
    (fun _ _ ⟨B₁, hB₁, hsub₁⟩ ⟨B₂, hB₂, hsub₂⟩ ↦ ⟨B₁ ∪ B₂, hB₁.union hB₂,
      (union_subset_union hsub₁ hsub₂).trans <| union_subset
        (union_subset subset_union_left
          ((prod_mono subset_union_left subset_union_left).trans subset_union_right))
        (union_subset subset_union_left
          ((prod_mono subset_union_right subset_union_right).trans subset_union_right))⟩)
    (fun _ ⟨B, hB, hsub⟩ ↦ ⟨B, hB, fun ⟨_, _⟩ hxy ↦
      (hsub hxy).elim (fun hyx ↦ Or.inl (SetRel.mem_id.mp hyx).symm)
        fun ⟨hy, hx⟩ ↦ Or.inr ⟨hx, hy⟩⟩)
    (fun _ _ ⟨B₁, hB₁, hsub₁⟩ ⟨B₂, hB₂, hsub₂⟩ ↦
      ⟨B₁ ∪ B₂, hB₁.union hB₂, fun ⟨x, z⟩ ⟨y, hxy, hyz⟩ ↦ by
        rcases hsub₁ hxy with hxy_id | ⟨hxB₁, hyB₁⟩ <;>
          rcases hsub₂ hyz with hyz_id | ⟨hyB₂, hzB₂⟩
        · exact Or.inl ((SetRel.mem_id.mp hxy_id).trans (SetRel.mem_id.mp hyz_id))
        · rw [SetRel.mem_id.mp hxy_id]; exact Or.inr ⟨Or.inr hyB₂, Or.inr hzB₂⟩
        · rw [← SetRel.mem_id.mp hyz_id]; exact Or.inr ⟨Or.inl hxB₁, Or.inl hyB₁⟩
        · exact Or.inr ⟨Or.inl hxB₁, Or.inr hzB₂⟩⟩)

@[simp, grind norm] theorem isControlled_ofBornology_iff {X : Type*} [Bornology X]
    {E : SetRel X X} :
    @IsControlled X (ofBornology X) E ↔
      ∃ B : Set X, Bornology.IsBounded B ∧ E ⊆ SetRel.id ∪ B ×ˢ B := Iff.rfl

/-- Every bornological coarse structure `ofBornology X` is coarsely connected. -/
theorem isConnected_ofBornology (X : Type*) [Bornology X] : @IsConnected X (ofBornology X) :=
  @IsConnected.mk X (ofBornology X) fun x y ↦
    ⟨{x, y}, (Bornology.isBounded_singleton (x := y)).insert x,
      singleton_subset_iff.mpr (Or.inr ⟨mem_insert x {y}, mem_insert_of_mem x (mem_singleton y)⟩)⟩

theorem isSmall_ofBornology_iff {X : Type*} [Bornology X] {A : Set X} :
    @IsSmall X (ofBornology X) A ↔ Bornology.IsBounded A := by
  rw [@isSmall_def X (ofBornology X), isControlled_ofBornology_iff]
  refine ⟨fun ⟨B, hB, hsub⟩ ↦ ?_, fun hA ↦ ⟨A, hA, subset_union_right⟩⟩
  rcases A.subsingleton_or_nontrivial with hsubA | hntA
  · exact hsubA.finite.isBounded
  · refine hB.subset fun a ha ↦ ?_
    obtain ⟨a', ha', hne⟩ := hntA.exists_ne a
    exact ((hsub (mk_mem_prod ha ha')).resolve_left fun hid ↦ hne (SetRel.mem_id.mp hid).symm).1

theorem isBounded_ofBornology_iff {X : Type*} [Bornology X] {A : Set X} :
    @IsBounded X (ofBornology X) A ↔ Bornology.IsBounded A :=
  (@isBounded_iff_isSmall X (ofBornology X) (isConnected_ofBornology X) A).trans
    isSmall_ofBornology_iff

/-- The induced covering bornology of `ofBornology X` recovers `‹Bornology X›`. -/
theorem toBornology_ofBornology_eq (X : Type*) [Bornology X] :
    @toBornology X (ofBornology X) = ‹Bornology X› :=
  Bornology.ext_iff_isBounded.mpr fun _ ↦
    (@isBounded_toBornology_iff X (ofBornology X)).trans isBounded_ofBornology_iff

/-- The bornological coarse structure of the cofinite bornology `⊥` equals `minConnected X`. -/
theorem ofBornology_bot_eq_minConnected (X : Type*) : @ofBornology X ⊥ = minConnected X := by
  ext E; rw [@isControlled_ofBornology_iff X ⊥, isControlled_minConnected_iff]
  simp only [Bornology.isBounded_bot_iff]
  refine ⟨fun ⟨B, hB, hsub⟩ ↦ (hB.prod hB).subset fun p ⟨hpE, hpne⟩ ↦
    (hsub hpE).resolve_left hpne, fun hfin ↦ ?_⟩
  refine ⟨Prod.fst '' (E \ SetRel.id) ∪ Prod.snd '' (E \ SetRel.id),
    (hfin.image Prod.fst).union (hfin.image Prod.snd), fun p hp ↦ ?_⟩
  classical
  exact if hp_eq : p.1 = p.2 then Or.inl hp_eq
    else Or.inr ⟨Or.inl ⟨p, ⟨hp, hp_eq⟩, rfl⟩, Or.inr ⟨p, ⟨hp, hp_eq⟩, rfl⟩⟩

/-- On any pseudometric space, `ofBornology X` is at least as fine as `ofPseudoMetricSpace X`. -/
theorem ofBornology_le_ofPseudoMetricSpace (X : Type*) [PseudoMetricSpace X] :
    ofBornology X ≤ ofPseudoMetricSpace X := by
  rintro E ⟨B, hB, hsub⟩; rcases (Metric.isBounded_iff_exists_ge 0).mp hB with ⟨R, hR₀, hR⟩
  refine ⟨R, hR₀, fun p hp ↦ ?_⟩
  rcases hsub hp with hid | ⟨hp₁, hp₂⟩
  · rw [SetRel.mem_id.mp hid, dist_self]; exact hR₀
  · exact hR hp₁ hp₂

/-- On `ℝ`, the discrete coarse structure `⊥` is strictly finer than `minConnected ℝ`. -/
theorem bot_lt_minConnected_real : (⊥ : CoarseSpace ℝ) < minConnected ℝ :=
  lt_of_le_not_ge bot_le fun h ↦ zero_ne_one <| isControlled_bot_iff.mp
    (h ((isConnected_minConnected ℝ).isControlled_pair (0 : ℝ) 1)) (mem_singleton _)

/-- On `ℝ`, `minConnected ℝ < ofPseudoMetricSpace ℝ`, separated by `{(n, n + 1) | n : ℕ}`. -/
theorem minConnected_lt_ofPseudoMetricSpace_real :
    minConnected ℝ < ofPseudoMetricSpace ℝ := by
  refine lt_of_le_not_ge
    (minConnected_le_iff_isConnected.mpr (isConnected_ofPseudoMetricSpace ℝ)) fun h ↦ ?_
  let f : ℕ → ℝ × ℝ := fun n ↦ ((n : ℝ), (n : ℝ) + 1)
  have hmet : @IsControlled ℝ (ofPseudoMetricSpace ℝ) (range f) :=
    ⟨1, zero_le_one, by rintro _ ⟨n, rfl⟩; simp [f, Real.dist_eq]⟩
  have hfin : (range f \ SetRel.id).Finite := isControlled_minConnected_iff.mp (h hmet)
  have hsub : range f ⊆ range f \ SetRel.id := by
    rintro _ ⟨n, rfl⟩; exact ⟨⟨n, rfl⟩, (lt_add_one (n : ℝ)).ne⟩
  exact infinite_range_of_injective (f := f)
    (fun _ _ hEq ↦ Nat.cast_injective (Prod.mk.inj hEq).1) (hfin.subset hsub)

/-- On `ℝ`, `ofPseudoMetricSpace ℝ < ⊤`, separated by `{(0, n) | n : ℕ}`. -/
theorem ofPseudoMetricSpace_lt_top_real : ofPseudoMetricSpace ℝ < (⊤ : CoarseSpace ℝ) := by
  refine lt_of_le_not_ge le_top fun h ↦ ?_
  let E : SetRel ℝ ℝ := range fun n : ℕ ↦ ((0 : ℝ), (n : ℝ))
  rcases isControlled_ofPseudoMetricSpace_iff.mp (h (isControlled_top E)) with ⟨R, _, hR⟩
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hle : dist (0 : ℝ) (n : ℝ) ≤ R := hR (0, n) ⟨n, rfl⟩
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)] at hle
  exact hn.not_ge hle

/-- On `ℝ`, `ofBornology ℝ < ofPseudoMetricSpace ℝ`, separated by `{(x, x + 1) | x : ℝ}`. -/
theorem ofBornology_lt_ofPseudoMetricSpace_real :
    ofBornology ℝ < ofPseudoMetricSpace ℝ := by
  refine lt_of_le_not_ge (ofBornology_le_ofPseudoMetricSpace ℝ) fun h ↦ ?_
  let S : SetRel ℝ ℝ := range fun x : ℝ ↦ (x, x + 1)
  have hmet : @IsControlled ℝ (ofPseudoMetricSpace ℝ) S :=
    ⟨1, zero_le_one, by rintro _ ⟨x, rfl⟩; simp [Real.dist_eq]⟩
  rcases isControlled_ofBornology_iff.mp (h hmet) with ⟨B, hB, hsub⟩
  have hB_univ : B = Set.univ := eq_univ_of_forall fun x ↦
    ((hsub ⟨x, rfl⟩).resolve_left (lt_add_one x).ne).1
  exact Bornology.not_boundedSpace_real ⟨hB_univ ▸ hB⟩

/-- On any `[Nontrivial X]`, the discrete coarse structure `⊥` is not coarsely connected. -/
theorem not_isConnected_bot {X : Type*} [Nontrivial X] : ¬ @IsConnected X ⊥ := fun h ↦ by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (isControlled_bot_iff.mp (h.isControlled_pair x y) (mem_singleton _))

/-- Positive witness: `ℝ` admits a coarsely connected `CoarseSpace` structure. -/
theorem exists_isConnected_real : ∃ c : CoarseSpace ℝ, @IsConnected ℝ c :=
  ⟨ofPseudoMetricSpace ℝ, isConnected_ofPseudoMetricSpace ℝ⟩

/-- Negative witness: `ℝ` admits a `CoarseSpace` structure that is not coarsely connected. -/
theorem exists_not_isConnected_real : ∃ c : CoarseSpace ℝ, ¬ @IsConnected ℝ c :=
  ⟨⊥, not_isConnected_bot⟩

/-- Positive witness: `ℤ` is coarsely dense in `ℝ` under `ofPseudoMetricSpace ℝ`. -/
theorem isCoarselyDense_range_int_real :
    @IsCoarselyDense ℝ (ofPseudoMetricSpace ℝ) (range ((↑) : ℤ → ℝ)) := by
  refine ⟨{p : ℝ × ℝ | dist p.1 p.2 ≤ 1}, ⟨1, zero_le_one, fun _ hp ↦ hp⟩, ?_⟩
  refine eq_univ_of_forall fun x ↦ ⟨⌊x⌋, ⟨⌊x⌋, rfl⟩, ?_⟩
  change dist (⌊x⌋ : ℝ) x ≤ 1
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
  exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)).le

/-- Negative witness: `Set.Icc (0 : ℝ) 1` is not coarsely dense in `ℝ` under
`ofPseudoMetricSpace ℝ`. -/
theorem not_isCoarselyDense_Icc_real :
    ¬ @IsCoarselyDense ℝ (ofPseudoMetricSpace ℝ) (Icc 0 1) := by
  rintro ⟨V, hV, hcov⟩
  have hIcc : @IsBounded ℝ (ofPseudoMetricSpace ℝ) (Icc 0 1) :=
    isBounded_ofPseudoMetricSpace_iff.mpr (Metric.isBounded_Icc 0 1)
  have huniv : Bornology.IsBounded (Set.univ : Set ℝ) :=
    isBounded_ofPseudoMetricSpace_iff.mp
      (hcov ▸ @IsBounded.image_isControlled ℝ (ofPseudoMetricSpace ℝ) _ _ hIcc hV)
  exact Bornology.not_boundedSpace_real (Bornology.isBounded_univ.mp huniv)

end CanonicalStructures

end CoarseSpace
