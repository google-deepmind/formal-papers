module

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import PaperLib.Combinatorics.Configuration.BlockDesign
public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.Hypergraph.BaranyaiPartition
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Resolvable Designs, Complete Uniform Designs, Orbit Resolutions, and Round-Robin Schedules

Resolvable and `α`-resolvable incidence configurations (`Configuration.IsResolutionClass`,
`Configuration.IsResolution`, `Configuration.IsAlphaResolution`, `Configuration.IsAlphaResolvable`,
`Configuration.IsResolvable`, `Configuration.HasResolution`) on `(P, L)` with `[Membership P L]`,
parameter divisibility and `k / gcd(v, k)` lower bounds on `α`, complete uniform `(v, k)`-block
designs on `(Finset.univ : Finset V).powersetCard k` and their binary Hamming-weight vector model
`Configuration.HammingWeightVec`, orbit resolutions under transitive group actions via
`MulAction.orbitRel`, round-robin resolvable `(v, 2, λ)`-block designs from
`SimpleGraph.roundRobinFactor`, and concrete witnesses on `Fin 4` and `Fin 5`.

## Main declarations

- `Configuration.IsResolutionClass`, `Configuration.IsResolution`,
  `Configuration.IsAlphaResolution`, `Configuration.IsAlphaResolvable`,
  `Configuration.IsResolvable`, `Configuration.HasResolution`, `Configuration.Iso.mapFinpartition`.
- `Configuration.IsResolution.exists_isPointRegular`,
  `Configuration.IsResolutionClass.card_mul_eq_card_mul_alpha`,
  `Configuration.IsResolutionClass.div_gcd_dvd_alpha`,
  `Configuration.IsResolutionClass.div_gcd_le_alpha`, `Configuration.IsResolvable.dvd_card_points`.
- `Finset.isBlockDesign_powersetCard`, `Finset.exists_alphaResolution_powersetCard`,
  `Finset.isAlphaResolvable_powersetCard`, `Finset.isResolvable_powersetCard_iff_dvd`,
  `Configuration.HammingWeightVec`, `Configuration.hammingWeightVecIso`,
  `Configuration.isAlphaResolvable_hammingWeightVec`.
- `Configuration.orbitResolution`, `Configuration.orbitResolution_isResolution`,
  `Configuration.card_orbit_mul_card_stabilizer`, `Configuration.card_orbit_eq_card_div_stabilizer`.
- `Configuration.roundRobinResolutionOptionZMod`, `Configuration.roundRobinResolution`,
  `Configuration.isTactical_replicatedPair`, `Configuration.isBlockDesign_replicatedPair`,
  `Configuration.isResolvable_roundRobin`, `Configuration.roundRobin_strict_ineq`.
- `Configuration.isResolvable_powersetCard_two_fin_four`,
  `Configuration.isResolvable_roundRobin_fin_four_two`,
  `Configuration.not_isResolvable_powersetCard_two_fin_five`,
  `Configuration.isAlphaResolvable_powersetCard_two_fin_five`.

## References

* Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon Lee, *Achieving the Exactly Optimal Privacy-Utility
  Trade-Off With Low Communication Cost via Shared Randomness*, arXiv:2307.03962 (2023) (source
  licensed under CC BY 4.0).
-/

public section
namespace Configuration

section ResolutionDefs

private lemma natCard_subtype_finset_eq_card_filter {α : Type*} (C : Finset α) (q : α → Prop)
    [DecidablePred q] : Nat.card {x : C // q x.val} = (C.filter q).card := by
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_congr ⟨fun x ↦
      ⟨x.val.val, Finset.mem_filter.mpr ⟨x.val.property, x.property⟩⟩,
    fun y ↦ ⟨⟨y.val, (Finset.mem_filter.mp y.property).1⟩, (Finset.mem_filter.mp y.property).2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (Fintype.card_coe _)

/-- A nonempty block set `C : Finset L` is an *`α`-resolution class* if `0 < α` and every point
`p : P` lies on `α` blocks in `C`. -/
def IsResolutionClass (P : Type*) {L : Type*} [Membership P L] (C : Finset L) (α : ℕ) : Prop :=
  C.Nonempty ∧ 0 < α ∧ ∀ p : P, Nat.card {l : C // p ∈ l.val} = α

/-- Definitional expansion of `Configuration.IsResolutionClass`. -/
lemma isResolutionClass_def (P : Type*) {L : Type*} [Membership P L] (C : Finset L) (α : ℕ) :
    IsResolutionClass P C α = (C.Nonempty ∧ 0 < α ∧ ∀ p : P, Nat.card {l : C // p ∈ l.val} = α) :=
  by rfl

/-- A partition `R` of `Finset.univ : Finset L` is a *resolution* if every part `C ∈ R.parts` is
an `α`-resolution class for some `α : ℕ`. -/
def IsResolution (P : Type*) {L : Type*} [Fintype L] [DecidableEq L] [Membership P L]
    (R : Finpartition (Finset.univ : Finset L)) : Prop :=
  ∀ C ∈ R.parts, ∃ α : ℕ, IsResolutionClass P C α

/-- Definitional expansion of `Configuration.IsResolution`. -/
lemma isResolution_def (P : Type*) {L : Type*} [Fintype L] [DecidableEq L] [Membership P L]
    (R : Finpartition (Finset.univ : Finset L)) :
    IsResolution P R = ∀ C ∈ R.parts, ∃ α : ℕ, IsResolutionClass P C α := by rfl

/-- A partition `R` of `Finset.univ : Finset L` is an *`α`-resolution* if every part `C ∈ R.parts`
is an `α`-resolution class. -/
def IsAlphaResolution (P : Type*) {L : Type*} [Fintype L] [DecidableEq L] [Membership P L]
    (R : Finpartition (Finset.univ : Finset L)) (α : ℕ) : Prop :=
  ∀ C ∈ R.parts, IsResolutionClass P C α

/-- Definitional expansion of `Configuration.IsAlphaResolution`. -/
lemma isAlphaResolution_def (P : Type*) {L : Type*} [Fintype L] [DecidableEq L] [Membership P L]
    (R : Finpartition (Finset.univ : Finset L)) (α : ℕ) :
    IsAlphaResolution P R α = ∀ C ∈ R.parts, IsResolutionClass P C α := by rfl

/-- A configuration `(P, L)` is *`α`-resolvable* if it admits an `α`-resolution. -/
def IsAlphaResolvable (P L : Type*) [Fintype L] [DecidableEq L] [Membership P L] (α : ℕ) :
    Prop := ∃ R : Finpartition (Finset.univ : Finset L), IsAlphaResolution P R α

/-- Definitional expansion of `Configuration.IsAlphaResolvable`. -/
lemma isAlphaResolvable_def (P L : Type*) [Fintype L] [DecidableEq L] [Membership P L] (α : ℕ) :
    IsAlphaResolvable P L α =
      ∃ R : Finpartition (Finset.univ : Finset L), IsAlphaResolution P R α := by rfl

/-- Logical characterization of `Configuration.IsAlphaResolvable`. -/
lemma isAlphaResolvable_iff (P L : Type*) [Fintype L] [DecidableEq L] [Membership P L] (α : ℕ) :
    IsAlphaResolvable P L α ↔
      ∃ R : Finpartition (Finset.univ : Finset L), IsAlphaResolution P R α := by exact Iff.rfl

/-- A configuration `(P, L)` is *resolvable* if it is `1`-resolvable. -/
def IsResolvable (P L : Type*) [Fintype L] [DecidableEq L] [Membership P L] : Prop :=
  IsAlphaResolvable P L 1

/-- Definitional expansion of `Configuration.IsResolvable`. -/
lemma isResolvable_def (P L : Type*) [Fintype L] [DecidableEq L] [Membership P L] :
    IsResolvable P L = IsAlphaResolvable P L 1 := by rfl

/-- Logical characterization of `Configuration.IsResolvable`. -/
lemma isResolvable_iff (P L : Type*) [Fintype L] [DecidableEq L] [Membership P L] :
    IsResolvable P L ↔ IsAlphaResolvable P L 1 := by exact Iff.rfl

/-- A configuration `(P, L)` *has a resolution* if it admits some resolution. -/
def HasResolution (P L : Type*) [Fintype L] [DecidableEq L] [Membership P L] : Prop :=
  ∃ R : Finpartition (Finset.univ : Finset L), IsResolution P R

/-- Definitional expansion of `Configuration.HasResolution`. -/
lemma hasResolution_def (P L : Type*) [Fintype L] [DecidableEq L] [Membership P L] :
    HasResolution P L = ∃ R : Finpartition (Finset.univ : Finset L), IsResolution P R := by rfl

/-- Logical characterization of `Configuration.HasResolution`. -/
lemma hasResolution_iff (P L : Type*) [Fintype L] [DecidableEq L] [Membership P L] :
    HasResolution P L ↔ ∃ R : Finpartition (Finset.univ : Finset L), IsResolution P R :=
  by exact Iff.rfl

section ResolutionAPI
variable {P L : Type*} [Membership P L]

/-- Logical characterization of `Configuration.IsResolutionClass`. -/
@[simp, grind =] lemma isResolutionClass_iff {C : Finset L} {α : ℕ} :
    IsResolutionClass P C α ↔ C.Nonempty ∧ 0 < α ∧ ∀ p : P, Nat.card {l : C // p ∈ l.val} = α :=
  by exact Iff.rfl

/-- Filter-cardinality characterization of `Configuration.IsResolutionClass`. -/
lemma isResolutionClass_iff_filter [∀ p : P, DecidablePred (p ∈ · : L → Prop)]
    {C : Finset L} {α : ℕ} :
    IsResolutionClass P C α ↔ C.Nonempty ∧ 0 < α ∧ ∀ p : P, (C.filter (p ∈ ·)).card = α := by
  rw [isResolutionClass_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun p ↦ ?_
  rw [← natCard_subtype_finset_eq_card_filter C (p ∈ ·)]

/-- Every `α`-resolution class is nonempty. -/
lemma IsResolutionClass.nonempty {C : Finset L} {α : ℕ} (hC : IsResolutionClass P C α) :
    C.Nonempty := hC.1

/-- The replication index `α` of a resolution class is positive. -/
lemma IsResolutionClass.alpha_pos {C : Finset L} {α : ℕ} (hC : IsResolutionClass P C α) :
    0 < α := hC.2.1

/-- Every point lies on `α` blocks of an `α`-resolution class `C`. -/
lemma IsResolutionClass.card_eq {C : Finset L} {α : ℕ} (hC : IsResolutionClass P C α) (p : P) :
    Nat.card {l : C // p ∈ l.val} = α := hC.2.2 p

/-- Filter-cardinality form of `IsResolutionClass.card_eq`. -/
lemma IsResolutionClass.card_filter_eq {C : Finset L} {α : ℕ} (hC : IsResolutionClass P C α)
    (p : P) [DecidablePred (p ∈ · : L → Prop)] : (C.filter (p ∈ ·)).card = α := by
  rw [← natCard_subtype_finset_eq_card_filter, hC.card_eq p]

variable [Fintype L] [DecidableEq L]

/-- Logical characterization of `Configuration.IsResolution`. -/
lemma isResolution_iff {R : Finpartition (Finset.univ : Finset L)} :
    IsResolution P R ↔ ∀ C ∈ R.parts, ∃ α : ℕ, IsResolutionClass P C α := by exact Iff.rfl

/-- Every part `C ∈ R.parts` of a resolution admits an index `α` with `IsResolutionClass P C α`. -/
lemma IsResolution.exists_isResolutionClass {R : Finpartition (Finset.univ : Finset L)}
    (hR : IsResolution P R) {C : Finset L} (hC : C ∈ R.parts) :
    ∃ α : ℕ, IsResolutionClass P C α := hR C hC

/-- Logical characterization of `Configuration.IsAlphaResolution`. -/
lemma isAlphaResolution_iff {R : Finpartition (Finset.univ : Finset L)} {α : ℕ} :
    IsAlphaResolution P R α ↔ ∀ C ∈ R.parts, IsResolutionClass P C α := by exact Iff.rfl

/-- Every part of an `α`-resolution is an `α`-resolution class. -/
lemma IsAlphaResolution.isResolutionClass {R : Finpartition (Finset.univ : Finset L)} {α : ℕ}
    (hR : IsAlphaResolution P R α) {C : Finset L} (hC : C ∈ R.parts) :
    IsResolutionClass P C α := hR C hC

/-- Every `α`-resolution is a resolution. -/
lemma IsAlphaResolution.isResolution {R : Finpartition (Finset.univ : Finset L)} {α : ℕ}
    (hR : IsAlphaResolution P R α) : IsResolution P R := fun C hC ↦ ⟨α, hR C hC⟩

/-- If `Nonempty L` and `R` is an `α`-resolution, then `0 < α`. -/
lemma IsAlphaResolution.alpha_pos [Nonempty L] {R : Finpartition (Finset.univ : Finset L)}
    {α : ℕ} (hR : IsAlphaResolution P R α) : 0 < α :=
  let ⟨C, hC⟩ := R.parts_nonempty Finset.univ_nonempty.ne_empty; (hR C hC).alpha_pos

/-- Every `α`-resolvable configuration has a resolution. -/
lemma IsAlphaResolvable.hasResolution {α : ℕ} (h : IsAlphaResolvable P L α) : HasResolution P L :=
  let ⟨R, hR⟩ := h; ⟨R, hR.isResolution⟩

/-- Every resolvable configuration has a resolution. -/
lemma IsResolvable.hasResolution (h : IsResolvable P L) : HasResolution P L :=
  IsAlphaResolvable.hasResolution h

/-- If `Nonempty L` and `(P, L)` is `α`-resolvable, then `0 < α`. -/
lemma IsAlphaResolvable.alpha_pos [Nonempty L] {α : ℕ} (h : IsAlphaResolvable P L α) : 0 < α :=
  let ⟨_, hR⟩ := h; hR.alpha_pos
end ResolutionAPI
end ResolutionDefs

namespace Iso
variable {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]

/-- Order isomorphism `Finset L₁ ≃o Finset L₂` induced by `e.lineEquiv`. -/
def lineFinsetOrderIso (e : Iso P₁ L₁ P₂ L₂) : Finset L₁ ≃o Finset L₂ where
  toFun C := C.map e.lineEquiv.toEmbedding
  invFun D := D.map e.lineEquiv.symm.toEmbedding
  left_inv C := by ext l; simp
  right_inv D := by ext l; simp
  map_rel_iff' := Finset.map_subset_map

/-- Evaluation of `Configuration.Iso.lineFinsetOrderIso` on `C : Finset L₁`. -/
@[simp, grind =] lemma lineFinsetOrderIso_apply (e : Iso P₁ L₁ P₂ L₂) (C : Finset L₁) :
    e.lineFinsetOrderIso C = C.map e.lineEquiv.toEmbedding := by rfl

/-- Evaluation of `Configuration.Iso.lineFinsetOrderIso.symm` on `D : Finset L₂`. -/
@[simp, grind =] lemma lineFinsetOrderIso_symm_apply (e : Iso P₁ L₁ P₂ L₂) (D : Finset L₂) :
    e.lineFinsetOrderIso.symm D = D.map e.lineEquiv.symm.toEmbedding := by rfl

/-- Incidence isomorphisms preserve and reflect `IsResolutionClass`. -/
lemma isResolutionClass_map_iff (e : Iso P₁ L₁ P₂ L₂) {C : Finset L₁} {α : ℕ} :
    IsResolutionClass P₂ (C.map e.lineEquiv.toEmbedding) α ↔ IsResolutionClass P₁ C α := by
  rw [isResolutionClass_iff, isResolutionClass_iff, Finset.map_nonempty]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have heq : ∀ p₁ : P₁, Nat.card {l : ↥(C.map e.lineEquiv.toEmbedding) // e.pointEquiv p₁ ∈ l.val} =
      Nat.card {l : C // p₁ ∈ l.val} := fun p₁ ↦ Nat.card_congr
    ⟨fun l ↦ ⟨⟨e.lineEquiv.symm l.val.val, by
        obtain ⟨a, ha, hfa⟩ := Finset.mem_map.mp l.val.property
        have : e.lineEquiv.symm l.val.val = a := by simp [← hfa]
        simpa [this] using ha⟩, e.pointEquiv_mem_iff.mp l.property⟩,
      fun l ↦ ⟨⟨e.lineEquiv l.val.val, Finset.mem_map_of_mem _ l.val.property⟩,
        e.mem_iff.mpr l.property⟩,
      fun l ↦ Subtype.ext (Subtype.ext (e.lineEquiv.apply_symm_apply l.val.val)),
      fun l ↦ Subtype.ext (Subtype.ext (e.lineEquiv.symm_apply_apply l.val.val))⟩
  refine ⟨fun h p₁ ↦ (heq p₁).symm.trans (h (e.pointEquiv p₁)), fun h p₂ ↦ ?_⟩
  obtain ⟨p₁, rfl⟩ := e.pointEquiv.surjective p₂; exact (heq p₁).trans (h p₁)

/-- Forward-direction alias for `Configuration.Iso.isResolutionClass_map_iff`. -/
lemma isResolutionClass_iff (e : Iso P₁ L₁ P₂ L₂) {C : Finset L₁} {α : ℕ} :
    IsResolutionClass P₁ C α ↔ IsResolutionClass P₂ (C.map e.lineEquiv.toEmbedding) α :=
  (e.isResolutionClass_map_iff).symm

section FinpartitionTransport
variable [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]

/-- Transport a finite partition of `Finset.univ : Finset L₁` along an incidence isomorphism. -/
def mapFinpartition (e : Iso P₁ L₁ P₂ L₂) (R : Finpartition (Finset.univ : Finset L₁)) :
    Finpartition (Finset.univ : Finset L₂) :=
  (R.map e.lineFinsetOrderIso).copy <| by
    ext l
    simp only [lineFinsetOrderIso_apply, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and, iff_true]
    exact ⟨e.lineEquiv.symm l, e.lineEquiv.apply_symm_apply l⟩

/-- Parts of `e.mapFinpartition R` are images under `e.lineFinsetOrderIso.toOrderEmbedding`. -/
@[simp, grind =]
lemma parts_mapFinpartition (e : Iso P₁ L₁ P₂ L₂) (R : Finpartition (Finset.univ : Finset L₁)) :
    (e.mapFinpartition R).parts =
      R.parts.map e.lineFinsetOrderIso.toOrderEmbedding.toEmbedding := by
  have hmem : ∀ D : Finset L₂, D ∈ (e.mapFinpartition R).parts ↔
      Finset.map e.lineEquiv.symm.toEmbedding D ∈ R.parts := fun D ↦ by
    have heq : (e.lineFinsetOrderIso : Finset L₁ ≃ Finset L₂).symm D =
        Finset.map e.lineEquiv.symm.toEmbedding D := rfl
    rw [← heq]
    simp [mapFinpartition]
  ext D
  rw [hmem D, Finset.mem_map]
  constructor
  · intro h
    refine ⟨Finset.map e.lineEquiv.symm.toEmbedding D, h, ?_⟩
    change Finset.map e.lineEquiv.toEmbedding (Finset.map e.lineEquiv.symm.toEmbedding D) = D
    ext l
    simp
  · rintro ⟨a, ha, rfl⟩
    have heq : Finset.map e.lineEquiv.symm.toEmbedding
        (e.lineFinsetOrderIso.toOrderEmbedding.toEmbedding a) = a := by
      change Finset.map e.lineEquiv.symm.toEmbedding (e.lineFinsetOrderIso a) = a
      rw [lineFinsetOrderIso_apply]
      ext l
      simp
    rwa [heq]

private lemma mem_parts_mapFinpartition_iff (e : Iso P₁ L₁ P₂ L₂)
    (R : Finpartition (Finset.univ : Finset L₁)) {D : Finset L₂} :
    D ∈ (e.mapFinpartition R).parts ↔ ∃ C ∈ R.parts, C.map e.lineEquiv.toEmbedding = D := by
  rw [parts_mapFinpartition, Finset.mem_map]
  exact exists_congr fun C ↦ and_congr_right fun _ ↦ by
    change e.lineFinsetOrderIso C = D ↔ _; rw [lineFinsetOrderIso_apply]

/-- Resolutions are preserved and reflected under `Configuration.Iso.mapFinpartition`. -/
lemma isResolution_iff (e : Iso P₁ L₁ P₂ L₂) (R : Finpartition (Finset.univ : Finset L₁)) :
    IsResolution P₁ R ↔ IsResolution P₂ (e.mapFinpartition R) := by
  simp only [Configuration.isResolution_iff, mem_parts_mapFinpartition_iff,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun C _ ↦ exists_congr fun α ↦ e.isResolutionClass_iff

/-- `α`-resolutions are preserved and reflected under `Configuration.Iso.mapFinpartition`. -/
lemma isAlphaResolution_iff (e : Iso P₁ L₁ P₂ L₂) (R : Finpartition (Finset.univ : Finset L₁))
    (α : ℕ) : IsAlphaResolution P₁ R α ↔ IsAlphaResolution P₂ (e.mapFinpartition R) α := by
  simp only [Configuration.isAlphaResolution_iff, mem_parts_mapFinpartition_iff,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun C _ ↦ e.isResolutionClass_iff

/-- `α`-resolvability is invariant under incidence isomorphism. -/
lemma isAlphaResolvable_iff (e : Iso P₁ L₁ P₂ L₂) (α : ℕ) :
    IsAlphaResolvable P₁ L₁ α ↔ IsAlphaResolvable P₂ L₂ α :=
  ⟨fun ⟨R, hR⟩ ↦ ⟨e.mapFinpartition R, (e.isAlphaResolution_iff R α).mp hR⟩,
   fun ⟨R, hR⟩ ↦ ⟨e.symm.mapFinpartition R, (e.symm.isAlphaResolution_iff R α).mp hR⟩⟩

/-- Resolvability is invariant under incidence isomorphism. -/
lemma isResolvable_iff (e : Iso P₁ L₁ P₂ L₂) : IsResolvable P₁ L₁ ↔ IsResolvable P₂ L₂ :=
  e.isAlphaResolvable_iff 1

/-- Existence of a resolution is invariant under incidence isomorphism. -/
lemma hasResolution_iff (e : Iso P₁ L₁ P₂ L₂) : HasResolution P₁ L₁ ↔ HasResolution P₂ L₂ :=
  ⟨fun ⟨R, hR⟩ ↦ ⟨e.mapFinpartition R, (e.isResolution_iff R).mp hR⟩,
   fun ⟨R, hR⟩ ↦ ⟨e.symm.mapFinpartition R, (e.symm.isResolution_iff R).mp hR⟩⟩
end FinpartitionTransport
end Iso

section ResolutionParameters
variable {P L : Type*} [Membership P L]

/-- Summing `Nat.card {l : C // p ∈ l.1}` over `C ∈ R.parts` yields `lineCount L p`. -/
lemma sum_natCard_parts_eq_lineCount [Fintype L] [DecidableEq L]
    (R : Finpartition (Finset.univ : Finset L)) (p : P) :
    ∑ C ∈ R.parts, Nat.card {l : C // p ∈ l.val} = lineCount L p := by
  classical
  let e : {l : L // p ∈ l} ≃ Σ C : R.parts, {l : C.val // p ∈ l.val} :=
    ⟨fun l ↦ ⟨⟨R.part l.val, R.part_mem.mpr (Finset.mem_univ l.val)⟩,
        ⟨⟨l.val, R.mem_part (Finset.mem_univ l.val)⟩, l.property⟩⟩,
      fun x ↦ ⟨x.2.val.val, x.2.property⟩, fun _ ↦ rfl,
      fun ⟨⟨_, hC⟩, ⟨⟨l, hlC⟩, _⟩⟩ ↦ by have hp := R.part_eq_of_mem hC hlC; subst hp; rfl⟩
  rw [lineCount, Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [Nat.card_eq_fintype_card]
  exact (Finset.sum_coe_sort R.parts (fun C ↦ Fintype.card {l : C // p ∈ l.val})).symm

/-- Total line count across the parts of a resolution equals `Fintype.card L`. -/
theorem IsResolution.sum_card_parts_eq [Fintype L] [DecidableEq L]
    {R : Finpartition (Finset.univ : Finset L)} (_hR : IsResolution P R) :
    ∑ C ∈ R.parts, C.card = Fintype.card L := R.sum_card_parts.trans Finset.card_univ

/-- For any resolution `R` with class indices `αFn`, `∑ C ∈ R.parts, αFn C = lineCount L p`. -/
theorem IsResolution.sum_alpha_eq_lineCount [Fintype L] [DecidableEq L]
    {R : Finpartition (Finset.univ : Finset L)} {αFn : Finset L → ℕ}
    (hR : ∀ C ∈ R.parts, IsResolutionClass P C (αFn C)) (p : P) :
    ∑ C ∈ R.parts, αFn C = lineCount L p := by
  rw [← sum_natCard_parts_eq_lineCount R p]
  exact Finset.sum_congr rfl fun C hC ↦ ((hR C hC).card_eq p).symm

/-- For an `r`-point-regular configuration with resolution `R` and indices `αFn`,
`∑ C ∈ R.parts, αFn C = r`. -/
theorem IsResolution.sum_alpha_eq_of_isPointRegular [Fintype L] [DecidableEq L] {r : ℕ}
    [IsPointRegular P L r] [Nonempty P] {R : Finpartition (Finset.univ : Finset L)}
    {αFn : Finset L → ℕ} (hR : ∀ C ∈ R.parts, IsResolutionClass P C (αFn C)) :
    ∑ C ∈ R.parts, αFn C = r :=
  let ⟨p⟩ := ‹Nonempty P›
  (IsResolution.sum_alpha_eq_lineCount hR p).trans (IsPointRegular.lineCount_eq p)

/-- Every configuration admitting a resolution is `r`-point-regular. -/
theorem IsResolution.exists_isPointRegular [Fintype L] [DecidableEq L]
    {R : Finpartition (Finset.univ : Finset L)} (hR : IsResolution P R) :
    ∃ r : ℕ, IsPointRegular P L r := by
  classical
  let αFn : Finset L → ℕ := fun C ↦ if h : C ∈ R.parts then (hR C h).choose else 0
  have hα : ∀ C ∈ R.parts, IsResolutionClass P C (αFn C) := fun C hC ↦ by
    simpa [αFn, hC] using (hR C hC).choose_spec
  exact ⟨∑ C ∈ R.parts, αFn C, ⟨fun _ ↦ inferInstance, fun p ↦
    (IsResolution.sum_alpha_eq_lineCount hα p).symm⟩⟩

/-- In an `α`-resolution `R`, every point `p : P` has `lineCount L p = R.parts.card * α`. -/
theorem IsAlphaResolution.lineCount_eq [Fintype L] [DecidableEq L]
    {R : Finpartition (Finset.univ : Finset L)} {α : ℕ} (hR : IsAlphaResolution P R α) (p : P) :
    lineCount L p = R.parts.card * α := by
  rw [← IsResolution.sum_alpha_eq_lineCount (αFn := fun _ ↦ α) hR p,
    Finset.sum_const, smul_eq_mul]

/-- Every configuration with an `α`-resolution `R` is `(R.parts.card * α)`-point-regular. -/
theorem IsAlphaResolution.isPointRegular [Fintype L] [DecidableEq L]
    {R : Finpartition (Finset.univ : Finset L)} {α : ℕ} (hR : IsAlphaResolution P R α) :
    IsPointRegular P L (R.parts.card * α) where
  finite_linesThrough _ := inferInstance; lineCount_eq p := hR.lineCount_eq p

/-- In an `r`-point-regular configuration on `[Nonempty P]` with an `α`-resolution `R`,
`R.parts.card * α = r`. -/
theorem IsAlphaResolution.card_parts_mul_alpha_eq [Fintype L] [DecidableEq L] {r α : ℕ}
    [IsPointRegular P L r] [Nonempty P] {R : Finpartition (Finset.univ : Finset L)}
    (hR : IsAlphaResolution P R α) : R.parts.card * α = r :=
  let ⟨p⟩ := ‹Nonempty P›; (hR.lineCount_eq p).symm.trans (IsPointRegular.lineCount_eq p)

/-- Flag double counting on an `α`-resolution class `C` in a `k`-line-regular configuration:
`k * C.card = Fintype.card P * α`. -/
theorem IsResolutionClass.card_mul_eq_card_mul_alpha [Fintype P] {k α : ℕ} [IsLineRegular P L k]
    {C : Finset L} (hC : IsResolutionClass P C α) : k * C.card = Fintype.card P * α := by
  classical
  have hcard := Fintype.card_congr (α := Σ l : C, {p : P // p ∈ l.val})
    (β := Σ p : P, {l : C // p ∈ l.val})
    ⟨fun x ↦ ⟨x.2.val, ⟨x.1, x.2.property⟩⟩, fun y ↦ ⟨y.2.val, ⟨y.1, y.2.property⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_sigma, Fintype.card_sigma] at hcard
  have hleft : ∑ l : C, Fintype.card {p : P // p ∈ l.val} = k * C.card := by
    have hfib : ∀ l : C, Fintype.card {p : P // p ∈ l.val} = k := fun l ↦ by
      rw [← Nat.card_eq_fintype_card, ← pointCount, IsLineRegular.pointCount_eq (P := P) (k := k)]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
  have hright : ∑ p : P, Fintype.card {l : C // p ∈ l.val} = Fintype.card P * α := by
    have hfib : ∀ p : P, Fintype.card {l : C // p ∈ l.val} = α := fun p ↦ by
      rw [← Nat.card_eq_fintype_card, hC.card_eq p]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact hleft.symm.trans (hcard.trans hright)

private lemma div_gcd_coprime_mul_eq {v k c α : ℕ} (hk : 0 < k) (hmul : k * c = v * α) :
    (k / Nat.gcd v k) ∣ α ∧ (v / Nat.gcd v k) ∣ c := by
  let g := Nat.gcd v k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right v hk
  have hcop : (v / g).Coprime (k / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hred : (k / g) * c = (v / g) * α := Nat.mul_left_cancel hg_pos <| by
    calc g * ((k / g) * c) = (g * (k / g)) * c := by ring
      _ = k * c := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right v k)]
      _ = v * α := hmul
      _ = (g * (v / g)) * α := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left v k)]
      _ = g * ((v / g) * α) := by ring
  exact ⟨hcop.symm.dvd_of_dvd_mul_left ⟨c, hred.symm⟩, hcop.dvd_of_dvd_mul_left ⟨α, hred⟩⟩

/-- Every `α`-resolution class `C` satisfies `k / Nat.gcd (Fintype.card P) k ∣ α`. -/
theorem IsResolutionClass.div_gcd_dvd_alpha [Fintype P] {k α : ℕ}
    [IsLineRegular P L k] (hk : 0 < k) {C : Finset L} (hC : IsResolutionClass P C α) :
    k / Nat.gcd (Fintype.card P) k ∣ α :=
  (div_gcd_coprime_mul_eq hk hC.card_mul_eq_card_mul_alpha).1

/-- Lower bound `k / Nat.gcd (Fintype.card P) k ≤ α` for every `α`-resolution class `C`. -/
theorem IsResolutionClass.div_gcd_le_alpha [Fintype P] {k α : ℕ}
    [IsLineRegular P L k] (hk : 0 < k) {C : Finset L} (hC : IsResolutionClass P C α) :
    k / Nat.gcd (Fintype.card P) k ≤ α :=
  Nat.le_of_dvd hC.alpha_pos (hC.div_gcd_dvd_alpha hk)

/-- Every `α`-resolution class `C` satisfies `Fintype.card P / Nat.gcd (Fintype.card P) k ∣ C.card`.
-/
theorem IsResolutionClass.card_div_gcd_dvd_card [Fintype P] {k α : ℕ}
    [IsLineRegular P L k] (hk : 0 < k) {C : Finset L} (hC : IsResolutionClass P C α) :
    Fintype.card P / Nat.gcd (Fintype.card P) k ∣ C.card :=
  (div_gcd_coprime_mul_eq hk hC.card_mul_eq_card_mul_alpha).2

/-- Lower bound `Fintype.card P / Nat.gcd (Fintype.card P) k ≤ C.card` on resolution classes. -/
theorem IsResolutionClass.card_div_gcd_le_card [Fintype P] {k α : ℕ}
    [IsLineRegular P L k] (hk : 0 < k) {C : Finset L} (hC : IsResolutionClass P C α) :
    Fintype.card P / Nat.gcd (Fintype.card P) k ≤ C.card :=
  Nat.le_of_dvd hC.nonempty.card_pos (hC.card_div_gcd_dvd_card hk)

/-- Necessary divisibility condition for resolvability: `k ∣ Fintype.card P`. -/
theorem IsResolvable.dvd_card_points [Fintype P] [Fintype L] [DecidableEq L] [Nonempty L] {k : ℕ}
    [IsLineRegular P L k] (_hk : 0 < k) (hres : IsResolvable P L) : k ∣ Fintype.card P := by
  obtain ⟨R, hR⟩ := hres; obtain ⟨C, hC⟩ := R.parts_nonempty Finset.univ_nonempty.ne_empty
  have hmul := (hR C hC).card_mul_eq_card_mul_alpha (k := k)
  rw [mul_one] at hmul; exact ⟨C.card, hmul.symm⟩

/-- In a finite `(k, m)`-block design on `[Nonempty P]` with `2 ≤ k`,
`replicationNumber P k m * (k - 1) = (Fintype.card P - 1) * m`. -/
theorem IsBlockDesign.replicationNumber_mul_pred_eq_fintypeCard [Fintype P] [Finite L]
    [Nonempty P] {k m : ℕ} [IsBlockDesign P L k m] (hk : 2 ≤ k) :
    replicationNumber P k m * (k - 1) = (Fintype.card P - 1) * m := by
  simpa only [Nat.card_eq_fintype_card] using
    IsBlockDesign.replicationNumber_mul_pred_eq (P := P) (L := L) (k := k) (m := m) hk

/-- A finite `(k, m)`-block design with `2 ≤ Fintype.card P` and `1 ≤ m` has
`0 < Fintype.card L`. -/
theorem IsBlockDesign.fintypeCard_lines_pos [Fintype P] [Fintype L] {k m : ℕ}
    [IsBlockDesign P L k m] (hP : 2 ≤ Fintype.card P) (hm : 1 ≤ m) : 0 < Fintype.card L := by
  classical
  have : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp hP
  obtain ⟨p₁, p₂, hne⟩ := exists_pair_ne P
  have hpos : 0 < Fintype.card {l : L // p₁ ∈ l ∧ p₂ ∈ l} := by
    rw [← Nat.card_eq_fintype_card, ← pairLineCount_def,
      IsPairwiseBalanced.pairLineCount_eq (m := m) hne]; exact hm
  obtain ⟨⟨l, -⟩⟩ := Fintype.card_pos_iff.mp hpos; exact Fintype.card_pos_iff.mpr ⟨l⟩

/-- In a finite `(k, m)`-block design with `2 ≤ Fintype.card P`, `k ≤ Fintype.card P`, and
`1 ≤ m`, `replicationNumber P k m ≤ Fintype.card L`. -/
theorem IsBlockDesign.replicationNumber_le_fintypeCard_lines [Fintype P] [Fintype L] {k m : ℕ}
    [IsBlockDesign P L k m] (hP : 2 ≤ Fintype.card P) (hk₂ : k ≤ Fintype.card P)
    (hm : 1 ≤ m) : replicationNumber P k m ≤ Fintype.card L := by
  have hk2 := IsBlockDesign.two_le_of_two_le_card (P := P) (L := L) (k := k) (m := m)
    (by rwa [Nat.card_eq_fintype_card]) hm
  have hmul := IsBlockDesign.fintypeCard_points_mul_replicationNumber_eq
    (P := P) (L := L) (k := k) (m := m) hk2
  have hle : Fintype.card P * replicationNumber P k m ≤ Fintype.card P * Fintype.card L := by
    rw [hmul, mul_comm]; exact Nat.mul_le_mul_right _ hk₂
  exact Nat.le_of_mul_le_mul_left hle (by omega)
end ResolutionParameters
end Configuration

namespace Finset
section CompleteUniformDesign
variable {V : Type*} [Fintype V]

/-- For every `k : ℕ`, `(V, ↥((Finset.univ : Finset V).powersetCard k))` is `k`-line-regular. -/
theorem isLineRegular_powersetCard (k : ℕ) :
    Configuration.IsLineRegular V ↥((Finset.univ : Finset V).powersetCard k) k where
  finite_pointsOn _ := inferInstance
  pointCount_eq s :=
    (Finset.pointCount_blockSubtype _ s).trans (Finset.mem_powersetCard.mp s.property).2

/-- For `1 ≤ k`, `(V, ↥((Finset.univ : Finset V).powersetCard k))` is point-regular of degree
`(Fintype.card V - 1).choose (k - 1)`. -/
theorem isPointRegular_powersetCard {k : ℕ} (hk₁ : 1 ≤ k) :
    Configuration.IsPointRegular V ↥((Finset.univ : Finset V).powersetCard k)
      ((Fintype.card V - 1).choose (k - 1)) where
  finite_linesThrough _ := inferInstance
  lineCount_eq p := by
    classical
    rw [Finset.lineCount_blockSubtype_eq_card_filter]
    have hfilt : ((Finset.univ : Finset V).powersetCard k).filter (p ∈ ·) =
        ((Finset.univ : Finset V).powersetCard k).filter ({p} ⊆ ·) := by ext s; simp
    rw [hfilt, Finset.card_filter_powersetCard_subset {p} Finset.univ k (Finset.subset_univ _)
      (by simpa using hk₁), Finset.card_univ, Finset.card_singleton]

/-- For `1 ≤ k`, `(V, ↥((Finset.univ : Finset V).powersetCard k))` is tactical. -/
theorem isTactical_powersetCard {k : ℕ} (hk₁ : 1 ≤ k) :
    Configuration.IsTactical V ↥((Finset.univ : Finset V).powersetCard k)
      ((Fintype.card V - 1).choose (k - 1)) k :=
  { toIsPointRegular := isPointRegular_powersetCard hk₁
    toIsLineRegular := isLineRegular_powersetCard k }

/-- For `1 ≤ k ≤ Fintype.card V`, `(V, ↥((Finset.univ : Finset V).powersetCard k))` is a
`(k, if 2 ≤ k then (Fintype.card V - 2).choose (k - 2) else 0)`-block design. -/
theorem isBlockDesign_powersetCard {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card V) :
    Configuration.IsBlockDesign V ↥((Finset.univ : Finset V).powersetCard k) k
      (if 2 ≤ k then (Fintype.card V - 2).choose (k - 2) else 0) := by
  classical
  by_cases hk2 : 2 ≤ k
  · simp only [hk2, ↓reduceIte]
    exact (Finset.isBIBD_powersetCard_univ (V := V) hk2 hk₂).configurationIsBlockDesign
  · have hk_eq : k = 1 := by omega
    subst hk_eq; simp only [Nat.not_ofNat_le_one, ↓reduceIte]
    refine { toIsLineRegular := isLineRegular_powersetCard 1
             finite_pairLines := fun _ ↦ inferInstance
             pairLineCount_eq := fun {p₁ p₂} hne ↦ ?_ }
    rw [Finset.pairLineCount_blockSubtype_eq_card_filter, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro s hs hsub
    have hs1 : s.card = 1 := (Finset.mem_powersetCard.mp hs).2
    have h2 : 2 ≤ s.card := by simpa [Finset.card_pair hne] using Finset.card_le_card hsub
    omega

/-- Lifting Baranyai's regular factorization of `(Finset.univ : Finset V).powersetCard k` to a
`(k / Nat.gcd (Fintype.card V) k)`-resolution of
`(V, ↥((Finset.univ : Finset V).powersetCard k))`. -/
theorem exists_alphaResolution_powersetCard [DecidableEq V] {k : ℕ} (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ Fintype.card V) :
    let v := Fintype.card V; let g := Nat.gcd v k
    ∃ R : Finpartition (Finset.univ : Finset ↥((Finset.univ : Finset V).powersetCard k)),
      Configuration.IsAlphaResolution V R (k / g) ∧
      R.parts.card = v.choose k / (v / g) ∧ ∀ C ∈ R.parts, C.card = v / g := by
  intro v g
  let B : Finset (Finset V) := (Finset.univ : Finset V).powersetCard k
  obtain ⟨P, hparts_card, hpart_spec⟩ :=
    Finset.exists_finpartition_powersetCard_regular (V := V) hk₁ hk₂
  let lift : Finset (Finset V) → Finset ↥B :=
    fun C ↦ C.preimage Subtype.val Subtype.val_injective.injOn
  let R : Finpartition (Finset.univ : Finset ↥B) :=
    Finpartition.ofExistsUnique (P.parts.image lift) (fun _ _ ↦ Finset.subset_univ _)
      (fun s _ ↦ by
        obtain ⟨C, ⟨hC, hsC⟩, hCuniq⟩ := P.existsUnique_mem s.property
        refine ⟨lift C, ⟨Finset.mem_image_of_mem lift hC, Finset.mem_preimage.mpr hsC⟩, ?_⟩
        rintro D ⟨hD, hsD⟩; obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hD
        rw [hCuniq C' ⟨hC', Finset.mem_preimage.mp hsD⟩])
      (fun hmem ↦ by
        obtain ⟨C, hC, hCE⟩ := Finset.mem_image.mp hmem
        obtain ⟨s, hs⟩ := P.nonempty_of_mem_parts hC
        have hs' : (⟨s, P.le hC hs⟩ : ↥B) ∈ lift C := Finset.mem_preimage.mpr hs
        rw [hCE] at hs'; exact Finset.notMem_empty _ hs')
  have hlift_inj : Set.InjOn lift P.parts := fun C₁ hC₁ C₂ hC₂ hEq ↦ by
    ext s; refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · have h1 : (⟨s, P.le hC₁ hs⟩ : ↥B) ∈ lift C₁ := Finset.mem_preimage.mpr hs
      rw [hEq] at h1; exact Finset.mem_preimage.mp h1
    · have h2 : (⟨s, P.le hC₂ hs⟩ : ↥B) ∈ lift C₂ := Finset.mem_preimage.mpr hs
      rw [← hEq] at h2; exact Finset.mem_preimage.mp h2
  refine ⟨R, ?_, ?_, ?_⟩
  · intro D hD
    simp only [R, Finpartition.ofExistsUnique_parts, Finset.mem_image] at hD
    obtain ⟨C, hC, rfl⟩ := hD
    refine ⟨R.nonempty_of_mem_parts (Finset.mem_image_of_mem lift hC),
      Nat.div_pos (Nat.gcd_le_right v hk₁) (Nat.gcd_pos_of_pos_right v hk₁), fun p ↦ ?_⟩
    have e : {l : ↥(lift C) // p ∈ l.val} ≃ ↥(C.filter fun s ↦ p ∈ s) :=
      ⟨fun l ↦ ⟨l.val.val.val,
          Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp l.val.property, l.property⟩⟩,
        fun s ↦ ⟨⟨⟨s.val, P.le hC (Finset.mem_filter.mp s.property).1⟩,
          Finset.mem_preimage.mpr (Finset.mem_filter.mp s.property).1⟩,
          (Finset.mem_filter.mp s.property).2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_coe]
    exact (hpart_spec C hC).2 p
  · simp only [R, Finpartition.ofExistsUnique_parts, Finset.card_image_of_injOn hlift_inj]
    exact hparts_card
  · intro D hD
    simp only [R, Finpartition.ofExistsUnique_parts, Finset.mem_image] at hD
    obtain ⟨C, hC, rfl⟩ := hD
    have hcard : (lift C).card = C.card := Finset.card_bij (fun s _ ↦ s.val)
      (fun _ hs ↦ Finset.mem_preimage.mp hs) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun s hs ↦ ⟨⟨s, P.le hC hs⟩, Finset.mem_preimage.mpr hs, rfl⟩)
    exact hcard.trans (hpart_spec C hC).1

/-- For `1 ≤ k ≤ Fintype.card V`, `(V, ↥((Finset.univ : Finset V).powersetCard k))` is
`(k / Nat.gcd (Fintype.card V) k)`-resolvable. -/
theorem isAlphaResolvable_powersetCard [DecidableEq V] {k : ℕ} (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ Fintype.card V) :
    Configuration.IsAlphaResolvable V ↥((Finset.univ : Finset V).powersetCard k)
      (k / Nat.gcd (Fintype.card V) k) := by
  obtain ⟨R, hR, -, -⟩ := exists_alphaResolution_powersetCard hk₁ hk₂; exact ⟨R, hR⟩

/-- If `1 ≤ k ≤ Fintype.card V` and `k ∣ Fintype.card V`, `(V, powersetCard k)` is
resolvable. -/
theorem isResolvable_powersetCard_of_dvd [DecidableEq V] {k : ℕ} (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ Fintype.card V) (hdvd : k ∣ Fintype.card V) :
    Configuration.IsResolvable V ↥((Finset.univ : Finset V).powersetCard k) := by
  have hdiv : k / Nat.gcd (Fintype.card V) k = 1 := by
    rw [Nat.gcd_eq_right hdvd, Nat.div_self hk₁]
  simpa [Configuration.IsResolvable, hdiv] using isAlphaResolvable_powersetCard hk₁ hk₂

/-- For `1 ≤ k ≤ Fintype.card V`, `(V, ↥((Finset.univ : Finset V).powersetCard k))` is
resolvable iff `k ∣ Fintype.card V`. -/
theorem isResolvable_powersetCard_iff_dvd [DecidableEq V] {k : ℕ} (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ Fintype.card V) :
    Configuration.IsResolvable V ↥((Finset.univ : Finset V).powersetCard k) ↔
      k ∣ Fintype.card V := by
  refine ⟨fun hres ↦ ?_, isResolvable_powersetCard_of_dvd hk₁ hk₂⟩
  have : Configuration.IsLineRegular V ↥((Finset.univ : Finset V).powersetCard k) k :=
    isLineRegular_powersetCard k
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using hk₂)
  have : Nonempty ↥((Finset.univ : Finset V).powersetCard k) :=
    ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩⟩⟩
  exact hres.dvd_card_points hk₁
end CompleteUniformDesign
end Finset

namespace Configuration

section HammingWeightModel

/-- Binary indicator vectors on a finite type `V` of Hamming weight `k`. -/
structure HammingWeightVec (V : Type*) [Fintype V] (k : ℕ) where
  /-- Underlying `Bool`-valued indicator vector on `V`. -/
  vec : V → Bool
  /-- Number of `true` coordinates equals `k`. -/
  card_eq : (Finset.univ.filter fun x ↦ vec x = true).card = k

/-- Two `HammingWeightVec` values are equal if their `vec` maps agree pointwise. -/
@[ext (iff := false)]
theorem HammingWeightVec.ext {V : Type*} [Fintype V] {k : ℕ} {z₁ z₂ : HammingWeightVec V k}
    (h : ∀ x : V, z₁.vec x = z₂.vec x) : z₁ = z₂ := by
  cases z₁; cases z₂; congr 1; exact funext h

/-- Extensionality characterization of `HammingWeightVec`. -/
theorem HammingWeightVec.ext_iff {V : Type*} [Fintype V] {k : ℕ} {z₁ z₂ : HammingWeightVec V k} :
    z₁ = z₂ ↔ ∀ x : V, z₁.vec x = z₂.vec x :=
  ⟨fun h x ↦ congrArg (·.vec x) h, HammingWeightVec.ext⟩

/-- Decidable equality on `HammingWeightVec V k`. -/
instance instDecidableEqHammingWeightVec (V : Type*) [Fintype V] (k : ℕ) :
    DecidableEq (HammingWeightVec V k) := fun z₁ z₂ ↦
  decidable_of_iff (∀ x : V, z₁.vec x = z₂.vec x) HammingWeightVec.ext_iff.symm

/-- Point-block incidence on `HammingWeightVec V k`: `x ∈ z` iff `z.vec x = true`. -/
instance instMembershipHammingWeightVec (V : Type*) [Fintype V] (k : ℕ) :
    Membership V (HammingWeightVec V k) := ⟨fun z x ↦ z.vec x = true⟩

/-- Characterization of point-block incidence on `HammingWeightVec V k`. -/
@[simp, grind =] lemma mem_hammingWeightVec_iff {V : Type*} [Fintype V] {k : ℕ} {x : V}
    {z : HammingWeightVec V k} : x ∈ z ↔ z.vec x = true := by exact Iff.rfl

/-- Decidable point-block incidence on `HammingWeightVec V k`. -/
instance instDecidableMemHammingWeightVec (V : Type*) [Fintype V] (k : ℕ)
    (x : V) (z : HammingWeightVec V k) : Decidable (x ∈ z) :=
  inferInstanceAs (Decidable (z.vec x = true))

/-- Equivalence between `HammingWeightVec V k` and `↥((Finset.univ : Finset V).powersetCard k)`. -/
def hammingWeightVecEquivPowersetCard (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    HammingWeightVec V k ≃ ↥((Finset.univ : Finset V).powersetCard k) where
  toFun z := ⟨Finset.univ.filter fun x ↦ z.vec x = true,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, z.card_eq⟩⟩
  invFun s := ⟨fun x ↦ decide (x ∈ s.val), by
    have hfilt : (Finset.univ.filter fun x : V ↦ decide (x ∈ s.val) = true) = s.val := by
      ext x; simp
    rw [hfilt]; exact (Finset.mem_powersetCard.mp s.property).2⟩
  left_inv z := by ext x; cases h : z.vec x <;> simp [h]
  right_inv s := by apply Subtype.ext; ext x; simp

/-- Support set of `hammingWeightVecEquivPowersetCard V k z`. -/
@[simp, grind =]
lemma hammingWeightVecEquivPowersetCard_apply_val {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (z : HammingWeightVec V k) :
    (hammingWeightVecEquivPowersetCard V k z).val = Finset.univ.filter (fun x ↦ z.vec x = true) :=
  by rfl

/-- Coordinate evaluation of `(hammingWeightVecEquivPowersetCard V k).symm`. -/
@[simp, grind =]
lemma hammingWeightVecEquivPowersetCard_symm_vec {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (s : ↥((Finset.univ : Finset V).powersetCard k)) (x : V) :
    ((hammingWeightVecEquivPowersetCard V k).symm s).vec x = decide (x ∈ s.val) := by rfl

/-- `Fintype` instance on `HammingWeightVec V k`. -/
instance instFintypeHammingWeightVec (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype (HammingWeightVec V k) :=
  Fintype.ofEquiv _ (hammingWeightVecEquivPowersetCard V k).symm

/-- Number of Hamming-weight-`k` binary vectors on `V` equals `(Fintype.card V).choose k`. -/
theorem card_hammingWeightVec (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (HammingWeightVec V k) = (Fintype.card V).choose k := by
  rw [Fintype.card_congr (hammingWeightVecEquivPowersetCard V k), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ]

/-- Incidence isomorphism between `(V, powersetCard k)` and `(V, HammingWeightVec V k)`. -/
def hammingWeightVecIso (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Iso V ↥((Finset.univ : Finset V).powersetCard k) V (HammingWeightVec V k) where
  pointEquiv := Equiv.refl V
  lineEquiv := (hammingWeightVecEquivPowersetCard V k).symm
  mem_iff' {p s} := by
    change p ∈ (hammingWeightVecEquivPowersetCard V k).symm s ↔ p ∈ s
    simp [mem_hammingWeightVec_iff, Finset.mem_blockSubtype_iff]

/-- Point equivalence of `hammingWeightVecIso V k` is `Equiv.refl V`. -/
@[simp, grind =]
lemma hammingWeightVecIso_pointEquiv (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    (hammingWeightVecIso V k).pointEquiv = Equiv.refl V := by rfl

/-- Line equivalence of `hammingWeightVecIso V k` is
`(hammingWeightVecEquivPowersetCard V k).symm`. -/
@[simp, grind =]
lemma hammingWeightVecIso_lineEquiv (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    (hammingWeightVecIso V k).lineEquiv = (hammingWeightVecEquivPowersetCard V k).symm := by rfl

/-- `(V, HammingWeightVec V k)` is `k`-line-regular for every `k : ℕ`. -/
theorem isLineRegular_hammingWeightVec (V : Type*) [Fintype V] (k : ℕ) :
    IsLineRegular V (HammingWeightVec V k) k := by
  classical
  have := Finset.isLineRegular_powersetCard (V := V) k
  exact ((hammingWeightVecIso V k).isLineRegular_iff).mp this

/-- For `1 ≤ k`, `(V, HammingWeightVec V k)` is point-regular of degree
`(Fintype.card V - 1).choose (k - 1)`. -/
theorem isPointRegular_hammingWeightVec (V : Type*) [Fintype V] {k : ℕ} (hk₁ : 1 ≤ k) :
    IsPointRegular V (HammingWeightVec V k) ((Fintype.card V - 1).choose (k - 1)) := by
  classical
  have := Finset.isPointRegular_powersetCard (V := V) hk₁
  exact ((hammingWeightVecIso V k).isPointRegular_iff).mp this

/-- For `1 ≤ k`, `(V, HammingWeightVec V k)` is tactical of bidegree
`((Fintype.card V - 1).choose (k - 1), k)`. -/
theorem isTactical_hammingWeightVec (V : Type*) [Fintype V] {k : ℕ} (hk₁ : 1 ≤ k) :
    IsTactical V (HammingWeightVec V k) ((Fintype.card V - 1).choose (k - 1)) k := by
  classical
  have := Finset.isTactical_powersetCard (V := V) hk₁
  exact ((hammingWeightVecIso V k).isTactical_iff).mp this

/-- For `1 ≤ k ≤ Fintype.card V`, `(V, HammingWeightVec V k)` is a
`(k, if 2 ≤ k then (Fintype.card V - 2).choose (k - 2) else 0)`-block design. -/
theorem isBlockDesign_hammingWeightVec (V : Type*) [Fintype V] {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card V) :
    IsBlockDesign V (HammingWeightVec V k) k
      (if 2 ≤ k then (Fintype.card V - 2).choose (k - 2) else 0) := by
  classical
  have := Finset.isBlockDesign_powersetCard (V := V) hk₁ hk₂
  exact ((hammingWeightVecIso V k).isBlockDesign_iff).mp this

/-- For `1 ≤ k ≤ Fintype.card V`, `(V, HammingWeightVec V k)` is
`(k / Nat.gcd (Fintype.card V) k)`-resolvable. -/
theorem isAlphaResolvable_hammingWeightVec (V : Type*) [Fintype V] [DecidableEq V] {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card V) :
    IsAlphaResolvable V (HammingWeightVec V k) (k / Nat.gcd (Fintype.card V) k) :=
  ((hammingWeightVecIso V k).isAlphaResolvable_iff _).mp
    (Finset.isAlphaResolvable_powersetCard hk₁ hk₂)

/-- For `1 ≤ k ≤ Fintype.card V`, `(V, HammingWeightVec V k)` is resolvable iff
`k ∣ Fintype.card V`. -/
theorem isResolvable_hammingWeightVec_iff_dvd (V : Type*) [Fintype V] [DecidableEq V] {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card V) :
    IsResolvable V (HammingWeightVec V k) ↔ k ∣ Fintype.card V :=
  ((hammingWeightVecIso V k).isResolvable_iff).symm.trans
    (Finset.isResolvable_powersetCard_iff_dvd hk₁ hk₂)
end HammingWeightModel

section OrbitResolution

/-- Induced `MulAction G` on `↥((Finset.univ : Finset V).powersetCard k)`. -/
scoped instance instMulActionPowersetCard {G V : Type*} [Group G] [MulAction G V]
    [Fintype V] [DecidableEq V] (k : ℕ) :
    MulAction G ↥((Finset.univ : Finset V).powersetCard k) where
  smul g s := ⟨s.val.image (g • ·), Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_image_of_injective _ (MulAction.injective g),
      (Finset.mem_powersetCard.mp s.property).2]⟩⟩
  one_smul s := by
    apply Subtype.ext; ext x; change x ∈ s.val.image ((1 : G) • ·) ↔ x ∈ s.val; simp
  mul_smul g₁ g₂ s := by
    apply Subtype.ext; ext x
    change x ∈ s.val.image ((g₁ * g₂) • ·) ↔ x ∈ (s.val.image (g₂ • ·)).image (g₁ • ·)
    simp [mul_smul]

private lemma val_smul_powersetCard {G V : Type*} [Group G] [MulAction G V] [Fintype V]
    [DecidableEq V] {k : ℕ} (g : G) (s : ↥((Finset.univ : Finset V).powersetCard k)) :
    (g • s).val = s.val.image (g • ·) := by rfl

/-- Incidence preservation under `instMulActionPowersetCard`: `g • x ∈ g • s ↔ x ∈ s`. -/
lemma smul_mem_smul_powersetCard_iff {G V : Type*} [Group G] [MulAction G V] [Fintype V]
    [DecidableEq V] {k : ℕ} (g : G) (x : V)
    (s : ↥((Finset.univ : Finset V).powersetCard k)) : g • x ∈ g • s ↔ x ∈ s := by
  simp only [Finset.mem_blockSubtype_iff, val_smul_powersetCard, Finset.mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ (MulAction.injective g hyx) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Induced `MulAction G` on `HammingWeightVec V k` via `(g • z).vec x = z.vec (g⁻¹ • x)`. -/
instance instMulActionHammingWeightVec {G V : Type*} [Group G] [MulAction G V] [Fintype V]
    (k : ℕ) : MulAction G (HammingWeightVec V k) where
  smul g z := ⟨fun x ↦ z.vec (g⁻¹ • x),
    (Finset.card_bij (t := Finset.univ.filter fun x ↦ z.vec x = true) (fun x _ ↦ g⁻¹ • x)
      (fun x hx ↦ by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx)
      (fun x₁ _ x₂ _ h ↦ (MulAction.injective g⁻¹) h)
      (fun y hy ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact ⟨g • y, by simpa [inv_smul_smul] using hy, inv_smul_smul g y⟩)).trans z.card_eq⟩
  one_smul z := by ext x; change z.vec ((1 : G)⁻¹ • x) = z.vec x; simp
  mul_smul g₁ g₂ z := by
    ext x; change z.vec ((g₁ * g₂)⁻¹ • x) = z.vec (g₂⁻¹ • (g₁⁻¹ • x)); rw [mul_inv_rev, mul_smul]

/-- Coordinate formula `(g • z).vec x = z.vec (g⁻¹ • x)` on `HammingWeightVec V k`. -/
@[simp, grind =]
lemma smul_hammingWeightVec_vec {G V : Type*} [Group G] [MulAction G V] [Fintype V] {k : ℕ}
    (g : G) (z : HammingWeightVec V k) (x : V) : (g • z).vec x = z.vec (g⁻¹ • x) := by rfl

/-- Incidence equivariance on `HammingWeightVec V k`: `g • x ∈ g • z ↔ x ∈ z`. -/
lemma smul_mem_smul_hammingWeightVec_iff {G V : Type*} [Group G] [MulAction G V] [Fintype V]
    {k : ℕ} (g : G) (x : V) (z : HammingWeightVec V k) : g • x ∈ g • z ↔ x ∈ z := by
  simp [mem_hammingWeightVec_iff, inv_smul_smul]

/-- `hammingWeightVecEquivPowersetCard V k` commutes with the group action of `G`. -/
lemma hammingWeightVecEquivPowersetCard_smul {G V : Type*} [Group G] [MulAction G V]
    [Fintype V] [DecidableEq V] {k : ℕ} (g : G) (z : HammingWeightVec V k) :
    hammingWeightVecEquivPowersetCard V k (g • z) =
      g • hammingWeightVecEquivPowersetCard V k z := by
  apply Subtype.ext; ext x
  simp only [hammingWeightVecEquivPowersetCard_apply_val, smul_hammingWeightVec_vec,
    val_smul_powersetCard, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨g⁻¹ • x, h, smul_inv_smul g x⟩,
    fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx, inv_smul_smul] using hy⟩

/-- Finite partition of `Finset.univ : Finset L` into `G`-orbits under `MulAction G L`. -/
noncomputable def orbitResolution (G : Type*) {L : Type*} [Group G] [MulAction G L]
    [Fintype L] [DecidableEq L] : Finpartition (Finset.univ : Finset L) := by
  classical exact Finpartition.ofSetoid (MulAction.orbitRel G L)

/-- Definitional unfolding of `Configuration.orbitResolution`. -/
lemma orbitResolution_def (G : Type*) {L : Type*} [Group G] [MulAction G L]
    [Fintype L] [DecidableEq L] :
    orbitResolution G (L := L) =
      @Finpartition.ofSetoid L _ _ (MulAction.orbitRel G L) (Classical.decRel _) := by rfl

/-- Membership in the `orbitResolution G` part of `s` coincides with `MulAction.orbit G s`. -/
@[simp, grind =]
lemma mem_part_orbitResolution_iff {G L : Type*} [Group G] [MulAction G L]
    [Fintype L] [DecidableEq L] {s l : L} :
    l ∈ (orbitResolution G (L := L)).part s ↔ l ∈ MulAction.orbit G s := by
  classical
  rw [orbitResolution_def, Finpartition.mem_part_ofSetoid_iff_rel, MulAction.orbitRel_apply,
    MulAction.mem_orbit_symm]

/-- Any part `C ∈ (orbitResolution G).parts` containing `s` equals `(orbitResolution G).part s`. -/
lemma part_orbitResolution_eq_of_mem {G L : Type*} [Group G] [MulAction G L]
    [Fintype L] [DecidableEq L] {C : Finset L} (hC : C ∈ (orbitResolution G (L := L)).parts)
    {s : L} (hs : s ∈ C) : (orbitResolution G (L := L)).part s = C :=
  (orbitResolution G).part_eq_of_mem hC hs

private def orbitPartEquivOrbit {G L : Type*} [Group G] [MulAction G L] [Fintype L] [DecidableEq L]
    {C : Finset L} (hC : C ∈ (orbitResolution G (L := L)).parts) {s : L} (hs : s ∈ C) :
    ↥C ≃ MulAction.orbit G s :=
  ⟨fun l ↦ ⟨l.val, mem_part_orbitResolution_iff.mp
      ((part_orbitResolution_eq_of_mem hC hs).symm ▸ l.property)⟩,
    fun l ↦ ⟨l.val,
      (part_orbitResolution_eq_of_mem hC hs) ▸ mem_part_orbitResolution_iff.mpr l.property⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Orbit-stabilizer product formula for an orbit part `C` containing `s`. -/
theorem card_orbit_mul_card_stabilizer {G L : Type*} [Group G] [Fintype G] [MulAction G L]
    [Fintype L] [DecidableEq L] {C : Finset L} (hC : C ∈ (orbitResolution G (L := L)).parts)
    {s : L} (hs : s ∈ C) :
    C.card * Nat.card (MulAction.stabilizer G s) = Fintype.card G := by
  classical
  have h1 : C.card = Fintype.card (MulAction.orbit G s) := by
    rw [← Fintype.card_coe C, Fintype.card_congr (orbitPartEquivOrbit hC hs)]
  rw [h1, Nat.card_eq_fintype_card]
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group G s

/-- Division form of the orbit-stabilizer formula for any orbit part `C` containing `s`. -/
theorem card_orbit_eq_card_div_stabilizer {G L : Type*} [Group G] [Fintype G] [MulAction G L]
    [Fintype L] [DecidableEq L] {C : Finset L} (hC : C ∈ (orbitResolution G (L := L)).parts)
    {s : L} (hs : s ∈ C) :
    C.card = Fintype.card G / Nat.card (MulAction.stabilizer G s) := by
  have : Finite (MulAction.stabilizer G s) := Subtype.finite
  rw [← card_orbit_mul_card_stabilizer hC hs, Nat.mul_div_cancel _ Nat.card_pos]

/-- **Transitive orbit resolution theorem**: if `G` acts transitively on `V` and acts on `L`
preserving incidence (`g • x ∈ g • l ↔ x ∈ l`) with nonempty lines, then `orbitResolution G` is
a resolution of `(V, L)`. -/
theorem orbitResolution_isResolution (G : Type*) {V L : Type*} [Group G] [MulAction G V]
    [MulAction G L] [MulAction.IsPretransitive G V] [Fintype L] [DecidableEq L] [Membership V L]
    (hsmul : ∀ (g : G) (x : V) (l : L), g • x ∈ g • l ↔ x ∈ l)
    (hne : ∀ l : L, ∃ x : V, x ∈ l) : IsResolution V (orbitResolution G (L := L)) := by
  intro C hC
  obtain ⟨l₀, hl₀⟩ := (orbitResolution G).nonempty_of_mem_parts hC
  obtain ⟨x₀, hx₀⟩ := hne l₀
  have hC_eq : (orbitResolution G).part l₀ = C := part_orbitResolution_eq_of_mem hC hl₀
  have hsmul_mem : ∀ (g : G) {l : L}, l ∈ C → g • l ∈ C := fun g {l} hl ↦ by
    rw [← hC_eq, mem_part_orbitResolution_iff] at hl ⊢
    obtain ⟨h, rfl⟩ := hl; exact ⟨g * h, mul_smul g h l₀⟩
  have hcard_eq : ∀ g : G, ∀ x : V,
      Nat.card {l : C // x ∈ l.val} = Nat.card {l : C // g • x ∈ l.val} := fun g x ↦ Nat.card_congr
    ⟨fun l ↦ ⟨⟨g • l.val.val, hsmul_mem g l.val.property⟩, (hsmul g x l.val.val).mpr l.property⟩,
      fun l ↦ ⟨⟨g⁻¹ • l.val.val, hsmul_mem g⁻¹ l.val.property⟩, by
        simpa [inv_smul_smul] using (hsmul g⁻¹ (g • x) l.val.val).mpr l.property⟩,
      fun l ↦ Subtype.ext (Subtype.ext (inv_smul_smul g l.val.val)),
      fun l ↦ Subtype.ext (Subtype.ext (smul_inv_smul g l.val.val))⟩
  refine ⟨Nat.card {l : C // x₀ ∈ l.val}, (orbitResolution G).nonempty_of_mem_parts hC, ?_, ?_⟩
  · classical
    rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff]; exact ⟨⟨⟨l₀, hl₀⟩, hx₀⟩⟩
  · intro p; obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ p; exact (hcard_eq g x₀).symm

/-- Transitive actions on `V` induce an orbit resolution on `(V, powersetCard k)` (`1 ≤ k`). -/
theorem orbitResolution_isResolution_powersetCard (G V : Type*) [Group G] [MulAction G V]
    [MulAction.IsPretransitive G V] [Fintype V] [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) :
    IsResolution V (orbitResolution G (L := ↥((Finset.univ : Finset V).powersetCard k))) :=
  orbitResolution_isResolution G smul_mem_smul_powersetCard_iff fun s ↦
    Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp s.property).2]; exact hk)

/-- Transitive actions on `V` witness `HasResolution` for `(V, powersetCard k)` (`1 ≤ k`). -/
theorem orbitResolution_hasResolution_powersetCard (G V : Type*) [Group G] [MulAction G V]
    [MulAction.IsPretransitive G V] [Fintype V] [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) :
    HasResolution V ↥((Finset.univ : Finset V).powersetCard k) :=
  ⟨orbitResolution G, orbitResolution_isResolution_powersetCard G V hk⟩

/-- Transitive actions on `V` induce an orbit resolution on `HammingWeightVec V k` (`1 ≤ k`). -/
theorem orbitResolution_isResolution_hammingWeightVec (G V : Type*) [Group G] [MulAction G V]
    [MulAction.IsPretransitive G V] [Fintype V] [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) :
    IsResolution V (orbitResolution G (L := HammingWeightVec V k)) := by
  refine orbitResolution_isResolution G (fun g x z ↦ smul_mem_smul_hammingWeightVec_iff g x z)
    fun z ↦ ?_
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [z.card_eq]; exact hk)
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- Transitive actions on `V` witness `HasResolution` for `HammingWeightVec V k` (`1 ≤ k`). -/
theorem orbitResolution_hasResolution_hammingWeightVec (G V : Type*) [Group G] [MulAction G V]
    [MulAction.IsPretransitive G V] [Fintype V] [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) :
    HasResolution V (HammingWeightVec V k) :=
  ⟨orbitResolution G, orbitResolution_isResolution_hammingWeightVec G V hk⟩

/-- Orbit-class parameter relation:
`Fintype.card V * α = k * (Fintype.card G / Nat.card (MulAction.stabilizer G s))`. -/
theorem orbitPart_card_points_mul_alpha_eq {G V L : Type*} [Group G] [Fintype G] [MulAction G L]
    [Fintype V] [Fintype L] [DecidableEq L] [Membership V L] {k α : ℕ} [IsLineRegular V L k]
    {C : Finset L} (hC_mem : C ∈ (orbitResolution G (L := L)).parts) {s : L} (hs : s ∈ C)
    (hC : IsResolutionClass V C α) :
    Fintype.card V * α = k * (Fintype.card G / Nat.card (MulAction.stabilizer G s)) := by
  rw [← hC.card_mul_eq_card_mul_alpha (k := k), card_orbit_eq_card_div_stabilizer hC_mem hs]
end OrbitResolution

section RoundRobinDesign

/-- Point-block incidence on replicated block families `ι × B`: `p ∈ (j, b) ↔ p ∈ b`. -/
scoped instance instMembershipProdRight {P ι B : Type*} [Membership P B] :
    Membership P (ι × B) := ⟨fun l p ↦ p ∈ l.2⟩

/-- Characterization of incidence on replicated block families `ι × B`. -/
@[scoped simp, scoped grind =]
lemma mem_prodRight_iff {P ι B : Type*} [Membership P B] {p : P} {j : ι}
    {b : B} : p ∈ (j, b) ↔ p ∈ b := by exact Iff.rfl

/-- Decidable point-block incidence on `ι × B`. -/
scoped instance instDecidableMemProdRight {P ι B : Type*} [Membership P B]
    [∀ (p : P) (b : B), Decidable (p ∈ b)] (p : P) (l : ι × B) : Decidable (p ∈ l) :=
  inferInstanceAs (Decidable (p ∈ l.2))

/-- `(V, Fin lam × ↥((Finset.univ : Finset V).powersetCard 2))` is tactical of bidegree
`(lam * (Fintype.card V - 1), 2)`. -/
theorem isTactical_replicatedPair (V : Type*) [Fintype V] (lam : ℕ) :
    IsTactical V (Fin lam × ↥((Finset.univ : Finset V).powersetCard 2))
      (lam * (Fintype.card V - 1)) 2 where
  finite_linesThrough _ := inferInstance
  lineCount_eq p := by
    classical
    let e : {l : Fin lam × ↥((Finset.univ : Finset V).powersetCard 2) // p ∈ l} ≃
        Fin lam × {s : ↥((Finset.univ : Finset V).powersetCard 2) // p ∈ s} :=
      ⟨fun l ↦ ⟨l.val.1, ⟨l.val.2, l.property⟩⟩, fun x ↦ ⟨(x.1, x.2.val), x.2.property⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [lineCount, Nat.card_congr e, Nat.card_prod, Nat.card_fin]
    have := Finset.isPointRegular_powersetCard (V := V) (k := 2) (by decide)
    rw [← lineCount, IsPointRegular.lineCount_eq
      (L := ↥((Finset.univ : Finset V).powersetCard 2))
      (r := (Fintype.card V - 1).choose (2 - 1)) p, Nat.choose_one_right]
  finite_pointsOn _ := inferInstance
  pointCount_eq l := by
    have := Finset.isLineRegular_powersetCard (V := V) 2
    exact IsLineRegular.pointCount_eq (P := V) (k := 2) l.2

/-- `(V, Fin lam × ↥((Finset.univ : Finset V).powersetCard 2))` is a `(2, lam)`-block design. -/
theorem isBlockDesign_replicatedPair (V : Type*) [Fintype V] (lam : ℕ) :
    IsBlockDesign V (Fin lam × ↥((Finset.univ : Finset V).powersetCard 2)) 2 lam where
  toIsLineRegular := (isTactical_replicatedPair V lam).toIsLineRegular
  finite_pairLines _ := inferInstance
  pairLineCount_eq {p₁ p₂} hne := by
    classical
    let pblock : ↥((Finset.univ : Finset V).powersetCard 2) :=
      ⟨{p₁, p₂}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩⟩
    let e : {l : Fin lam × ↥((Finset.univ : Finset V).powersetCard 2) // p₁ ∈ l ∧ p₂ ∈ l} ≃
        Fin lam :=
      ⟨fun l ↦ l.val.1, fun j ↦ ⟨(j, pblock), by simp [pblock]⟩, fun l ↦ by
        apply Subtype.ext; refine Prod.ext rfl (Subtype.ext ?_)
        have hsub : {p₁, p₂} ⊆ l.val.2.val := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact l.property.1
          · rcases Finset.mem_singleton.mp hx' with rfl; exact l.property.2
        exact Finset.eq_of_subset_of_card_le hsub
          (by rw [(Finset.mem_powersetCard.mp l.val.2.property).2, Finset.card_pair hne]),
        fun _ ↦ rfl⟩
    rw [pairLineCount_def, Nat.card_congr e, Nat.card_fin]

/-- Total block count `b = lam * v * (v - 1) / 2` in the replicated pair-block configuration. -/
theorem card_replicatedPair (V : Type*) [Fintype V] (lam : ℕ) :
    Fintype.card (Fin lam × ↥((Finset.univ : Finset V).powersetCard 2)) =
      lam * Fintype.card V * (Fintype.card V - 1) / 2 := by
  classical
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Nat.choose_two_right, mul_assoc]
  exact (Nat.mul_div_assoc lam (Nat.even_mul_pred_self (Fintype.card V)).two_dvd).symm

/-- Set of `2`-element subsets of `V` realized as edges of a simple graph `H : SimpleGraph V`. -/
noncomputable def factorClass {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) :
    Finset ↥((Finset.univ : Finset V).powersetCard 2) := by
  classical exact Finset.univ.filter fun s ↦ ∃ a b : V, s.val = {a, b} ∧ H.Adj a b

/-- Membership characterization for `Configuration.factorClass H`. -/
@[simp, grind =]
lemma mem_factorClass_iff {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {s : ↥((Finset.univ : Finset V).powersetCard 2)} :
    s ∈ factorClass H ↔ ∃ a b : V, s.val = {a, b} ∧ H.Adj a b := by
  classical
  simp [factorClass]

private lemma factorClass_isResolutionClass {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {H : SimpleGraph V} (hH : (⊤ : SimpleGraph V).IsKFactor H 1) :
    IsResolutionClass V (factorClass H) 1 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hex : ∀ v : V, ∃ w : V, H.neighborSet v = {w} :=
    fun v ↦ Set.encard_eq_one.mp (hH.encard_neighborSet v)
  obtain ⟨w₀, hw₀⟩ := hex v₀
  have hadj₀ : H.Adj v₀ w₀ := by rw [← SimpleGraph.mem_neighborSet, hw₀]; exact Set.mem_singleton _
  refine ⟨⟨⟨{v₀, w₀},
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hadj₀.ne⟩⟩,
    mem_factorClass_iff.mpr ⟨v₀, w₀, rfl, hadj₀⟩⟩, Nat.one_pos, fun p ↦ ?_⟩
  obtain ⟨q, hq⟩ := hex p
  have hadjp : H.Adj p q := by rw [← SimpleGraph.mem_neighborSet, hq]; exact Set.mem_singleton _
  let sp : ↥((Finset.univ : Finset V).powersetCard 2) :=
    ⟨{p, q}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hadjp.ne⟩⟩
  have hsp : sp ∈ factorClass H := mem_factorClass_iff.mpr ⟨p, q, rfl, hadjp⟩
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨⟨sp, hsp⟩, Finset.mem_insert_self p {q}⟩, ?_⟩
  rintro ⟨⟨s, hs⟩, hps⟩; obtain ⟨a, b, hsab, hab⟩ := mem_factorClass_iff.mp hs
  have hpab : p = a ∨ p = b := by simpa [Finset.mem_blockSubtype_iff, hsab] using hps
  have hseq : s.val = {p, q} := by
    rcases hpab with rfl | rfl
    · have hbq : b ∈ H.neighborSet p := hab
      rw [hq, Set.mem_singleton_iff] at hbq; rw [hsab, hbq]
    · have haq : a ∈ H.neighborSet p := hab.symm
      rw [hq, Set.mem_singleton_iff] at haq; rw [hsab, haq, Finset.pair_comm]
  exact Subtype.ext (Subtype.ext (Subtype.ext hseq))

/-- `Finpartition` of `Finset.univ : Finset ↥((Finset.univ : Finset V).powersetCard 2)` built
from a `1`-factorization `H : ι → SimpleGraph V` of `⊤`. -/
noncomputable def finpartitionOfOneFactorization {V ι : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype ι] [DecidableEq ι] {H : ι → SimpleGraph V}
    (hH : (⊤ : SimpleGraph V).IsKFactorization 1 H) :
    Finpartition (Finset.univ : Finset ↥((Finset.univ : Finset V).powersetCard 2)) :=
  Finpartition.ofExistsUnique (Finset.univ.image fun i ↦ factorClass (H i))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun s _ ↦ by
      obtain ⟨a, b, hne, hsab⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp s.property).2
      have htop : (⊤ : SimpleGraph V).Adj a b := hne
      rw [← hH.iSup_eq, SimpleGraph.iSup_adj] at htop; obtain ⟨i, hi⟩ := htop
      refine ⟨factorClass (H i), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
        mem_factorClass_iff.mpr ⟨a, b, hsab, hi⟩⟩, ?_⟩
      rintro C ⟨hC, hsC⟩; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨a', b', hsab', hj⟩ := mem_factorClass_iff.mp hsC
      by_cases hij : j = i
      · rw [hij]
      · exfalso
        have hdisj := SimpleGraph.disjoint_left.mp (hH.pairwise_disjoint hij)
        have ha' : a' ∈ ({a, b} : Finset V) := by
          rw [← hsab, hsab']; exact Finset.mem_insert_self _ _
        have hb' : b' ∈ ({a, b} : Finset V) := by
          rw [← hsab, hsab']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp ha' with rfl | ha''
        · have : b' = b := (Finset.mem_insert.mp hb').elim (fun h ↦ absurd h hj.ne.symm)
            Finset.mem_singleton.mp
          subst this; exact hdisj _ _ hj hi
        · have ha_eq : a' = b := Finset.mem_singleton.mp ha''; subst ha_eq
          have : b' = a := (Finset.mem_insert.mp hb').elim id
            fun h ↦ absurd (Finset.mem_singleton.mp h) hj.ne.symm
          subst this; exact hdisj _ _ hj.symm hi)
    (fun hmem ↦ by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
      obtain ⟨s, hs⟩ := (factorClass_isResolutionClass (hH.isKFactor i)).nonempty
      rw [hi] at hs; exact Finset.notMem_empty s hs)

/-- Parts of `finpartitionOfOneFactorization hH` are the classes `factorClass (H i)`. -/
@[simp, grind =]
lemma parts_finpartitionOfOneFactorization {V ι : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype ι] [DecidableEq ι] {H : ι → SimpleGraph V}
    (hH : (⊤ : SimpleGraph V).IsKFactorization 1 H) :
    (finpartitionOfOneFactorization hH).parts = Finset.univ.image fun i ↦ factorClass (H i) := by
  rw [finpartitionOfOneFactorization, Finpartition.ofExistsUnique_parts]

/-- Any `1`-factorization of `⊤ : SimpleGraph V` induces a `1`-resolution. -/
theorem finpartitionOfOneFactorization_isAlphaResolution {V ι : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype ι] [DecidableEq ι] {H : ι → SimpleGraph V}
    (hH : (⊤ : SimpleGraph V).IsKFactorization 1 H) :
    IsAlphaResolution V (finpartitionOfOneFactorization hH) 1 := by
  intro C hC; simp only [parts_finpartitionOfOneFactorization, Finset.mem_image] at hC
  obtain ⟨i, -, rfl⟩ := hC; exact factorClass_isResolutionClass (hH.isKFactor i)

/-- Every `1`-factorization of `⊤ : SimpleGraph V` witnesses resolvability of
`(V, ↥((Finset.univ : Finset V).powersetCard 2))`. -/
theorem isResolvable_of_isKFactorization_top {V ι : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Finite ι] {H : ι → SimpleGraph V}
    (hH : (⊤ : SimpleGraph V).IsKFactorization 1 H) :
    IsResolvable V ↥((Finset.univ : Finset V).powersetCard 2) := by
  classical
  let := Fintype.ofFinite ι
  exact ⟨finpartitionOfOneFactorization hH, finpartitionOfOneFactorization_isAlphaResolution hH⟩

/-- Replicate a `Finpartition` of `Finset.univ : Finset B` across `Fin lam` copies. -/
def replicateFinpartition {B : Type*} [Fintype B] [DecidableEq B]
    (R₀ : Finpartition (Finset.univ : Finset B)) (lam : ℕ) :
    Finpartition (Finset.univ : Finset (Fin lam × B)) :=
  Finpartition.ofExistsUnique
    ((Finset.univ : Finset (Fin lam)).biUnion fun j ↦
      R₀.parts.image fun C ↦ C.map ⟨(j, ·), Prod.mk_right_injective j⟩)
    (fun _ _ ↦ Finset.subset_univ _)
    (fun ⟨j, b⟩ _ ↦ by
      obtain ⟨C, ⟨hC, hbC⟩, hCuniq⟩ := R₀.existsUnique_mem (Finset.mem_univ b)
      refine ⟨C.map ⟨(j, ·), Prod.mk_right_injective j⟩,
        ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hC⟩,
          Finset.mem_map.mpr ⟨b, hbC, rfl⟩⟩, ?_⟩
      rintro D ⟨hD, hbD⟩; obtain ⟨j', -, hDj'⟩ := Finset.mem_biUnion.mp hD
      obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hDj'
      obtain ⟨b', hb'C', hpair⟩ := Finset.mem_map.mp hbD
      obtain ⟨hj, hb'⟩ := Prod.mk.inj hpair; subst hj hb'; rw [hCuniq C' ⟨hC', hb'C'⟩])
    (fun hmem ↦ by
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨C, hC, hCE⟩ := Finset.mem_image.mp hj
      obtain ⟨b, hb⟩ := R₀.nonempty_of_mem_parts hC
      have hmem' : (j, b) ∈ C.map ⟨(j, ·), Prod.mk_right_injective j⟩ :=
        Finset.mem_map.mpr ⟨b, hb, rfl⟩
      rw [hCE] at hmem'; exact Finset.notMem_empty _ hmem')

/-- Parts of `Configuration.replicateFinpartition R₀ lam`. -/
@[simp, grind =]
lemma parts_replicateFinpartition {B : Type*} [Fintype B] [DecidableEq B]
    (R₀ : Finpartition (Finset.univ : Finset B)) (lam : ℕ) :
    (replicateFinpartition R₀ lam).parts = (Finset.univ : Finset (Fin lam)).biUnion fun j ↦
      R₀.parts.image fun C ↦ C.map ⟨(j, ·), Prod.mk_right_injective j⟩ := by
  rw [replicateFinpartition, Finpartition.ofExistsUnique_parts]

/-- Replicating an `α`-resolution `R₀` on `(P, B)` across `Fin lam` yields an `α`-resolution
on `(P, Fin lam × B)`. -/
theorem IsAlphaResolution.replicate {P B : Type*} [Membership P B] [Fintype B] [DecidableEq B]
    {R₀ : Finpartition (Finset.univ : Finset B)} {α : ℕ} (hR₀ : IsAlphaResolution P R₀ α)
    (lam : ℕ) : IsAlphaResolution P (replicateFinpartition R₀ lam) α := by
  intro D hD
  simp only [parts_replicateFinpartition, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image] at hD
  obtain ⟨j, C, hC, rfl⟩ := hD; have hCR₀ := hR₀ C hC
  refine ⟨Finset.map_nonempty.mpr hCR₀.nonempty, hCR₀.alpha_pos, fun p ↦ ?_⟩
  have e : {l : ↥(C.map ⟨(j, ·), Prod.mk_right_injective j⟩) // p ∈ l.val} ≃ {b : C // p ∈ b.val} :=
    ⟨fun l ↦ ⟨⟨l.val.val.2, by
        obtain ⟨b, hb, hjb⟩ := Finset.mem_map.mp l.val.property
        have : b = l.val.val.2 := congrArg Prod.snd hjb; rwa [← this]⟩, l.property⟩,
      fun b ↦ ⟨⟨(j, b.val.val), Finset.mem_map.mpr ⟨b.val.val, b.val.property, rfl⟩⟩, b.property⟩,
      fun ⟨⟨⟨_, _⟩, hjb⟩, _⟩ ↦ by
        obtain ⟨_, -, hb'⟩ := Finset.mem_map.mp hjb
        have hj := (congrArg Prod.fst hb').symm; subst hj; rfl,
      fun _ ↦ rfl⟩
  rw [Nat.card_congr e, hCR₀.card_eq p]

/-- If `(P, B)` is `α`-resolvable, then `(P, Fin lam × B)` is `α`-resolvable. -/
theorem IsAlphaResolvable.replicate {P B : Type*} [Membership P B] [Fintype B] [DecidableEq B]
    {α : ℕ} (h : IsAlphaResolvable P B α) (lam : ℕ) : IsAlphaResolvable P (Fin lam × B) α :=
  let ⟨R₀, hR₀⟩ := h; ⟨replicateFinpartition R₀ lam, hR₀.replicate lam⟩

/-- Explicit round-robin `1`-resolution of `Fin lam × powersetCard 2` on
`Option (ZMod (2 * m + 1))` built from `SimpleGraph.roundRobinFactor m`. -/
noncomputable def roundRobinResolutionOptionZMod (m lam : ℕ) :
    Finpartition (Finset.univ : Finset
      (Fin lam × ↥((Finset.univ : Finset (Option (ZMod (2 * m + 1)))).powersetCard 2))) :=
  replicateFinpartition
    (finpartitionOfOneFactorization (SimpleGraph.isKFactorization_top_option_zmod m)) lam

/-- `roundRobinResolutionOptionZMod m lam` is a `1`-resolution on `Option (ZMod (2 * m + 1))`. -/
theorem isAlphaResolution_roundRobinResolutionOptionZMod (m lam : ℕ) :
    IsAlphaResolution (Option (ZMod (2 * m + 1))) (roundRobinResolutionOptionZMod m lam) 1 :=
  (finpartitionOfOneFactorization_isAlphaResolution
    (SimpleGraph.isKFactorization_top_option_zmod m)).replicate lam

/-- For every `m lam : ℕ`, `(Option (ZMod (2 * m + 1)), Fin lam × powersetCard 2)` is
resolvable. -/
theorem isResolvable_roundRobin_optionZMod (m lam : ℕ) :
    IsResolvable (Option (ZMod (2 * m + 1)))
      (Fin lam × ↥((Finset.univ : Finset (Option (ZMod (2 * m + 1)))).powersetCard 2)) :=
  ⟨roundRobinResolutionOptionZMod m lam, isAlphaResolution_roundRobinResolutionOptionZMod m lam⟩

private def replicatedPairIsoOfEquiv {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (lam : ℕ) :
    Iso V (Fin lam × ↥((Finset.univ : Finset V).powersetCard 2))
      W (Fin lam × ↥((Finset.univ : Finset W).powersetCard 2)) where
  pointEquiv := e
  lineEquiv := Equiv.prodCongr (Equiv.refl (Fin lam))
    ⟨fun s ↦ ⟨s.val.map e.toEmbedding, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp s.property).2]⟩⟩,
      fun s ↦ ⟨s.val.map e.symm.toEmbedding, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp s.property).2]⟩⟩,
      fun s ↦ Subtype.ext (by ext x; simp), fun s ↦ Subtype.ext (by ext x; simp)⟩
  mem_iff' {p l} := by change e p ∈ (l.2.val.map e.toEmbedding) ↔ p ∈ l.2.val; simp

/-- Round-robin `1`-resolution of `(V, Fin lam × ↥((Finset.univ : Finset V).powersetCard 2))`
for any finite `V` of even cardinality `2 ≤ Fintype.card V`. -/
noncomputable def roundRobinResolution {V : Type*} [Fintype V] [DecidableEq V]
    (heven : Even (Fintype.card V)) (hv : 2 ≤ Fintype.card V) (lam : ℕ) :
    Finpartition (Finset.univ : Finset (Fin lam × ↥((Finset.univ : Finset V).powersetCard 2))) :=
  let m := (Fintype.card V - 2) / 2
  have hcard : Fintype.card (Option (ZMod (2 * m + 1))) = Fintype.card V := by
    rw [Fintype.card_option, ZMod.card]; obtain ⟨t, ht⟩ := heven; omega
  (replicatedPairIsoOfEquiv (Fintype.equivOfCardEq hcard) lam).mapFinpartition
    (roundRobinResolutionOptionZMod m lam)

/-- `roundRobinResolution` is a `1`-resolution of
`(V, Fin lam × ↥((Finset.univ : Finset V).powersetCard 2))`. -/
theorem isAlphaResolution_roundRobinResolution {V : Type*} [Fintype V] [DecidableEq V]
    (heven : Even (Fintype.card V)) (hv : 2 ≤ Fintype.card V) (lam : ℕ) :
    IsAlphaResolution V (roundRobinResolution heven hv lam) 1 := by
  dsimp only [roundRobinResolution]
  exact ((replicatedPairIsoOfEquiv _ lam).isAlphaResolution_iff _ 1).mp
    (isAlphaResolution_roundRobinResolutionOptionZMod ((Fintype.card V - 2) / 2) lam)

/-- **Round-robin resolvability theorem**: for finite `V` with `Even (Fintype.card V)`,
`2 ≤ Fintype.card V`, and `1 ≤ lam`, `(V, Fin lam × ↥((Finset.univ : Finset V).powersetCard 2))`
is a resolvable `(2, lam)`-block design. -/
theorem isResolvable_roundRobin {V : Type*} [Fintype V] [DecidableEq V]
    (heven : Even (Fintype.card V)) (hv : 2 ≤ Fintype.card V) {lam : ℕ} (_hlam : 1 ≤ lam) :
    IsResolvable V (Fin lam × ↥((Finset.univ : Finset V).powersetCard 2)) :=
  ⟨roundRobinResolution heven hv lam, isAlphaResolution_roundRobinResolution heven hv lam⟩

/-- Strict design parameter inequalities for the round-robin block design when
`4 ≤ Fintype.card V` and `1 ≤ lam`: `0 < 2 < v` and `b > r > lam ≥ 1`. -/
theorem roundRobin_strict_ineq {V : Type*} [Fintype V] (hv : 4 ≤ Fintype.card V) {lam : ℕ}
    (hlam : 1 ≤ lam) :
    0 < 2 ∧ 2 < Fintype.card V ∧ 1 ≤ lam ∧ lam < lam * (Fintype.card V - 1) ∧
      lam * (Fintype.card V - 1) <
        Fintype.card (Fin lam × ↥((Finset.univ : Finset V).powersetCard 2)) := by
  rw [card_replicatedPair]; refine ⟨by decide, by omega, hlam, ?_, ?_⟩
  · have h1 : 1 < Fintype.card V - 1 := by omega
    nlinarith
  · have hdvd : 2 ∣ Fintype.card V * (Fintype.card V - 1) :=
      (Nat.even_mul_pred_self (Fintype.card V)).two_dvd
    have hmul_lt :
        2 * (lam * (Fintype.card V - 1)) < lam * Fintype.card V * (Fintype.card V - 1) := by
      have hpos : 0 < lam * (Fintype.card V - 1) := Nat.mul_pos hlam (by omega)
      calc 2 * (lam * (Fintype.card V - 1)) < Fintype.card V * (lam * (Fintype.card V - 1)) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hpos
        _ = lam * Fintype.card V * (Fintype.card V - 1) := by ring
    have hdvd' : 2 ∣ lam * Fintype.card V * (Fintype.card V - 1) := by
      rw [mul_assoc]; exact dvd_mul_of_dvd_right hdvd lam
    omega
end RoundRobinDesign

section Witnesses
/-- Positive resolvability witness on `Fin 4`: `(Fin 4, powersetCard 2)` is resolvable. -/
theorem isResolvable_powersetCard_two_fin_four :
    IsResolvable (Fin 4) ↥((Finset.univ : Finset (Fin 4)).powersetCard 2) :=
  Finset.isResolvable_powersetCard_of_dvd (by decide) (by decide) (by decide)

/-- Positive resolvability witness on `Fin 4` in the Hamming-weight vector model. -/
theorem isResolvable_hammingWeightVec_two_fin_four :
    IsResolvable (Fin 4) (HammingWeightVec (Fin 4) 2) :=
  (isResolvable_hammingWeightVec_iff_dvd (Fin 4) (by decide) (by decide)).mpr (by decide)

/-- Positive round-robin witness on `Fin 4` with `λ = 2`. -/
theorem isResolvable_roundRobin_fin_four_two :
    IsResolvable (Fin 4) (Fin 2 × ↥((Finset.univ : Finset (Fin 4)).powersetCard 2)) ∧
      IsBlockDesign (Fin 4) (Fin 2 × ↥((Finset.univ : Finset (Fin 4)).powersetCard 2)) 2 2 ∧
      IsTactical (Fin 4) (Fin 2 × ↥((Finset.univ : Finset (Fin 4)).powersetCard 2)) 6 2 ∧
      Fintype.card (Fin 2 × ↥((Finset.univ : Finset (Fin 4)).powersetCard 2)) = 12 :=
  ⟨isResolvable_roundRobin ⟨2, rfl⟩ (by decide) (by decide),
    isBlockDesign_replicatedPair (Fin 4) 2,
    by simpa using isTactical_replicatedPair (Fin 4) 2,
    by rw [card_replicatedPair]; decide⟩

/-- Divisibility lower bound on `Fin 5` (`k = 2`): `2 ≤ α` and `5 ≤ C.card`. -/
theorem two_le_alpha_of_isResolutionClass_fin_five
    {C : Finset ↥((Finset.univ : Finset (Fin 5)).powersetCard 2)} {α : ℕ}
    (hC : IsResolutionClass (Fin 5) C α) : 2 ≤ α ∧ 5 ≤ C.card := by
  have := Finset.isLineRegular_powersetCard (V := Fin 5) 2
  have h1 := hC.div_gcd_le_alpha (k := 2) (by decide)
  have h2 := hC.card_div_gcd_le_card (k := 2) (by decide)
  norm_num at h1 h2; exact ⟨h1, h2⟩

/-- Negative witness on `Fin 5`: `(Fin 5, powersetCard 2)` is not resolvable (`2 ∤ 5`). -/
theorem not_isResolvable_powersetCard_two_fin_five :
    ¬ IsResolvable (Fin 5) ↥((Finset.univ : Finset (Fin 5)).powersetCard 2) := by
  rw [Finset.isResolvable_powersetCard_iff_dvd (by decide) (by decide)]; decide

/-- Positive `2`-resolvability witness on `Fin 5`: `2 / gcd(5, 2) = 2`-resolvable. -/
theorem isAlphaResolvable_powersetCard_two_fin_five :
    IsAlphaResolvable (Fin 5) ↥((Finset.univ : Finset (Fin 5)).powersetCard 2) 2 := by
  simpa using Finset.isAlphaResolvable_powersetCard (V := Fin 5) (k := 2) (by decide) (by decide)

/-- Negative witness on `Fin 5` in the Hamming-weight vector model. -/
theorem not_isResolvable_hammingWeightVec_two_fin_five :
    ¬ IsResolvable (Fin 5) (HammingWeightVec (Fin 5) 2) := by
  rw [isResolvable_hammingWeightVec_iff_dvd (Fin 5) (by decide) (by decide)]; decide

/-- Positive `2`-resolvability witness on `Fin 5` in the Hamming-weight vector model. -/
theorem isAlphaResolvable_hammingWeightVec_two_fin_five :
    IsAlphaResolvable (Fin 5) (HammingWeightVec (Fin 5) 2) 2 := by
  simpa using isAlphaResolvable_hammingWeightVec (Fin 5) (k := 2) (by decide) (by decide)
end Witnesses

end Configuration
