module

public import PaperLib.Topology.Connected.TopologicalArc
public import PaperLib.Topology.Dimension.InductiveDimension
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import PaperLib.Topology.Connected.Unicoherent
import PaperLib.Topology.Dimension.SeparableCoincidence
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Topology.Circle.Metric

/-!
# Hereditarily Unicoherent Continua, Dendroids, Fans, Brooms, and Carolyn Pans

This module develops core definitions and structural results in one-dimensional continuum theory:
metric continua (`TopologicalSpace.IsMetricContinuum`), hereditary unicoherence
(`TopologicalSpace.IsHereditarilyUnicoherent`), simple triods (`TopologicalSpace.IsSimpleTriodAt`,
`TopologicalSpace.IsSimpleTriod`), triod branch points (`TopologicalSpace.IsTriodBranchPoint`),
dendroids (`TopologicalSpace.IsDendroid`), fans (`TopologicalSpace.IsFan`), Borsuk brooms
(`TopologicalSpace.IsBroomWith`, `TopologicalSpace.IsBroom`), and Carolyn pans
(`TopologicalSpace.IsCarolynPanWith`, `TopologicalSpace.IsCarolynPan`).

## Main declarations

- `TopologicalSpace.IsMetricContinuum`, `TopologicalSpace.IsHereditarilyUnicoherent`,
  `TopologicalSpace.IsSimpleTriodAt`, `TopologicalSpace.IsSimpleTriod`,
  `TopologicalSpace.IsTriodBranchPoint`, `TopologicalSpace.IsDendroid`, `TopologicalSpace.IsFan`,
  `TopologicalSpace.IsBroomWith`, `TopologicalSpace.IsBroom`,
  `TopologicalSpace.IsCarolynPanWith`, `TopologicalSpace.IsCarolynPan`.
- `TopologicalSpace.isBroom_of_without_endPoint`, `TopologicalSpace.isBroom_iff_without_endPoint`:
  equivalence of Borsuk's broom condition with and without requiring the center point to be an
  endpoint of every arc in the family.
- `TopologicalSpace.not_isHereditarilyUnicoherent_circle`,
  `TopologicalSpace.not_isHereditarilyUnicoherent_of_contains_circle`,
  `TopologicalSpace.not_isDendroid_of_contains_circle`,
  `TopologicalSpace.not_isFan_of_contains_circle`: any continuum containing a simple closed curve
  fails hereditary unicoherence and hence cannot be a dendroid or a fan.
- `TopologicalSpace.not_isCarolynPan_of_contains_circle`: no metric continuum containing a simple
  closed curve is a Carolyn pan.
- `TopologicalSpace.isDendroid_unitInterval`, `TopologicalSpace.not_isBroom_unitInterval`,
  `TopologicalSpace.not_isFan_circle`, `TopologicalSpace.not_isCarolynPan_circle`: benchmark
  examples on `[0, 1]` and `Circle`.

## References

* Benjamin Vejnar, *The converse to Borsuk's result on fans fails*, arXiv:2604.12517 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

open Set Filter Topology

section Definitions

variable (X : Type*) [TopologicalSpace X]

/-- A topological space `X` is a *metric continuum* if it is compact, connected (hence nonempty),
and metrizable. -/
def IsMetricContinuum : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧ MetrizableSpace X

lemma isMetricContinuum_def :
    IsMetricContinuum X = (CompactSpace X ∧ ConnectedSpace X ∧ MetrizableSpace X) := rfl

@[simp, grind =]
lemma isMetricContinuum_iff :
    IsMetricContinuum X ↔ CompactSpace X ∧ ConnectedSpace X ∧ MetrizableSpace X := Iff.rfl

/-- A topological space `X` is *hereditarily unicoherent* if the intersection of any two continua
in `X` is either empty or a continuum. -/
def IsHereditarilyUnicoherent : Prop :=
  ∀ A B : Set X, IsContinuum A → IsContinuum B → A ∩ B = ∅ ∨ IsContinuum (A ∩ B)

lemma isHereditarilyUnicoherent_def :
    IsHereditarilyUnicoherent X =
      (∀ A B : Set X, IsContinuum A → IsContinuum B → A ∩ B = ∅ ∨ IsContinuum (A ∩ B)) := rfl

@[simp, grind =]
lemma isHereditarilyUnicoherent_iff :
    IsHereditarilyUnicoherent X ↔
      ∀ A B : Set X, IsContinuum A → IsContinuum B → A ∩ B = ∅ ∨ IsContinuum (A ∩ B) := Iff.rfl

variable {X} in
/-- A subset `S ⊆ X` is a *simple triod with top point `t`* if `S = A₁ ∪ A₂ ∪ A₃` for three arc
subsets `A₁, A₂, A₃` meeting pairwise only in `{t}` with `t` as an endpoint of each `Aᵢ`. -/
def IsSimpleTriodAt (S : Set X) (t : X) : Prop :=
  ∃ A₁ A₂ A₃ : Set X,
    IsArcSubset A₁ ∧ IsArcSubset A₂ ∧ IsArcSubset A₃ ∧
    S = A₁ ∪ A₂ ∪ A₃ ∧
    A₁ ∩ A₂ = {t} ∧ A₁ ∩ A₃ = {t} ∧ A₂ ∩ A₃ = {t} ∧
    t ∈ subEndPoints A₁ ∧ t ∈ subEndPoints A₂ ∧ t ∈ subEndPoints A₃

variable {X} in
lemma isSimpleTriodAt_def (S : Set X) (t : X) :
    IsSimpleTriodAt S t =
      (∃ A₁ A₂ A₃ : Set X,
        IsArcSubset A₁ ∧ IsArcSubset A₂ ∧ IsArcSubset A₃ ∧
        S = A₁ ∪ A₂ ∪ A₃ ∧
        A₁ ∩ A₂ = {t} ∧ A₁ ∩ A₃ = {t} ∧ A₂ ∩ A₃ = {t} ∧
        t ∈ subEndPoints A₁ ∧ t ∈ subEndPoints A₂ ∧ t ∈ subEndPoints A₃) := rfl

variable {X} in
@[simp, grind =]
lemma isSimpleTriodAt_iff {S : Set X} {t : X} :
    IsSimpleTriodAt S t ↔
      ∃ A₁ A₂ A₃ : Set X,
        IsArcSubset A₁ ∧ IsArcSubset A₂ ∧ IsArcSubset A₃ ∧
        S = A₁ ∪ A₂ ∪ A₃ ∧
        A₁ ∩ A₂ = {t} ∧ A₁ ∩ A₃ = {t} ∧ A₂ ∩ A₃ = {t} ∧
        t ∈ subEndPoints A₁ ∧ t ∈ subEndPoints A₂ ∧ t ∈ subEndPoints A₃ := Iff.rfl

variable {X} in
/-- A subset `S ⊆ X` is a *simple triod* if there exists `t ∈ X` with `IsSimpleTriodAt S t`. -/
def IsSimpleTriod (S : Set X) : Prop :=
  ∃ t : X, IsSimpleTriodAt S t

variable {X} in
lemma isSimpleTriod_def (S : Set X) :
    IsSimpleTriod S = ∃ t : X, IsSimpleTriodAt S t := rfl

variable {X} in
@[simp, grind =]
lemma isSimpleTriod_iff {S : Set X} :
    IsSimpleTriod S ↔ ∃ t : X, IsSimpleTriodAt S t := Iff.rfl

/-- A point `t : X` is a *triod branching point* of `X` if it is the top point of a simple triod
contained in `X`. -/
def IsTriodBranchPoint (t : X) : Prop :=
  ∃ S : Set X, IsSimpleTriodAt S t

lemma isTriodBranchPoint_def (t : X) :
    IsTriodBranchPoint X t = ∃ S : Set X, IsSimpleTriodAt S t := rfl

@[simp, grind =]
lemma isTriodBranchPoint_iff {t : X} :
    IsTriodBranchPoint X t ↔ ∃ S : Set X, IsSimpleTriodAt S t := Iff.rfl

/-- A topological space `X` is a *dendroid* if it is a path-connected (hence arcwise-connected in
Hausdorff spaces), hereditarily unicoherent metric continuum. -/
def IsDendroid : Prop :=
  IsMetricContinuum X ∧ PathConnectedSpace X ∧ IsHereditarilyUnicoherent X

lemma isDendroid_def :
    IsDendroid X = (IsMetricContinuum X ∧ PathConnectedSpace X ∧ IsHereditarilyUnicoherent X) := rfl

@[simp, grind =]
lemma isDendroid_iff :
    IsDendroid X ↔ IsMetricContinuum X ∧ PathConnectedSpace X ∧ IsHereditarilyUnicoherent X :=
  Iff.rfl

/-- A topological space `X` is a *fan* if it is a dendroid with a unique triod branching point. -/
def IsFan : Prop :=
  IsDendroid X ∧ ∃! t : X, IsTriodBranchPoint X t

lemma isFan_def :
    IsFan X = (IsDendroid X ∧ ∃! t : X, IsTriodBranchPoint X t) := rfl

@[simp, grind =]
lemma isFan_iff :
    IsFan X ↔ IsDendroid X ∧ ∃! t : X, IsTriodBranchPoint X t := Iff.rfl

/-- `(t, ℒ)` witnesses that `X` is a *Borsuk broom*: `X` is a one-dimensional metric continuum
(`smallInductiveDimension X = 1`), `ℒ` is a family of at least three arc subsets covering `X`,
distinct arcs in `ℒ` meet only at `t`, and `t` is an endpoint of every arc in `ℒ`. -/
def IsBroomWith (t : X) (L : Set (Set X)) : Prop :=
  IsMetricContinuum X ∧ smallInductiveDimension X = 1 ∧
    3 ≤ L.encard ∧ (∀ A ∈ L, IsArcSubset A) ∧ ⋃₀ L = univ ∧
    (∀ K ∈ L, ∀ M ∈ L, K ≠ M → K ∩ M = {t}) ∧
    ∀ A ∈ L, t ∈ subEndPoints A

lemma isBroomWith_def (t : X) (L : Set (Set X)) :
    IsBroomWith X t L =
      (IsMetricContinuum X ∧ smallInductiveDimension X = 1 ∧
        3 ≤ L.encard ∧ (∀ A ∈ L, IsArcSubset A) ∧ ⋃₀ L = univ ∧
        (∀ K ∈ L, ∀ M ∈ L, K ≠ M → K ∩ M = {t}) ∧
        ∀ A ∈ L, t ∈ subEndPoints A) := rfl

@[simp, grind =]
lemma isBroomWith_iff {t : X} {L : Set (Set X)} :
    IsBroomWith X t L ↔
      IsMetricContinuum X ∧ smallInductiveDimension X = 1 ∧
        3 ≤ L.encard ∧ (∀ A ∈ L, IsArcSubset A) ∧ ⋃₀ L = univ ∧
        (∀ K ∈ L, ∀ M ∈ L, K ≠ M → K ∩ M = {t}) ∧
        ∀ A ∈ L, t ∈ subEndPoints A := Iff.rfl

/-- A topological space `X` is a *broom* if there exist `t : X` and `L : Set (Set X)` with
`IsBroomWith X t L`. -/
def IsBroom : Prop :=
  ∃ (t : X) (L : Set (Set X)), IsBroomWith X t L

lemma isBroom_def :
    IsBroom X = ∃ (t : X) (L : Set (Set X)), IsBroomWith X t L := rfl

@[simp, grind =]
lemma isBroom_iff :
    IsBroom X ↔ ∃ (t : X) (L : Set (Set X)), IsBroomWith X t L := Iff.rfl

/-- `(t, ℒ)` witnesses that `X` is a *Carolyn pan*: `X` is a metric continuum covered by a family
`ℒ` of arc subsets meeting pairwise only at `t` such that every continuum in `X \ {t}` is
contained in some member of `ℒ`. -/
def IsCarolynPanWith (t : X) (L : Set (Set X)) : Prop :=
  IsMetricContinuum X ∧
    (∀ A ∈ L, IsArcSubset A) ∧ ⋃₀ L = univ ∧
    (∀ K ∈ L, ∀ M ∈ L, K ≠ M → K ∩ M = {t}) ∧
    ∀ C : Set X, IsContinuum C → C ⊆ ({t} : Set X)ᶜ → ∃ A ∈ L, C ⊆ A

lemma isCarolynPanWith_def (t : X) (L : Set (Set X)) :
    IsCarolynPanWith X t L =
      (IsMetricContinuum X ∧
        (∀ A ∈ L, IsArcSubset A) ∧ ⋃₀ L = univ ∧
        (∀ K ∈ L, ∀ M ∈ L, K ≠ M → K ∩ M = {t}) ∧
        ∀ C : Set X, IsContinuum C → C ⊆ ({t} : Set X)ᶜ → ∃ A ∈ L, C ⊆ A) := rfl

@[simp, grind =]
lemma isCarolynPanWith_iff {t : X} {L : Set (Set X)} :
    IsCarolynPanWith X t L ↔
      IsMetricContinuum X ∧
        (∀ A ∈ L, IsArcSubset A) ∧ ⋃₀ L = univ ∧
        (∀ K ∈ L, ∀ M ∈ L, K ≠ M → K ∩ M = {t}) ∧
        ∀ C : Set X, IsContinuum C → C ⊆ ({t} : Set X)ᶜ → ∃ A ∈ L, C ⊆ A := Iff.rfl

/-- A topological space `X` is a *Carolyn pan* if there exist `t : X` and `L : Set (Set X)` with
`IsCarolynPanWith X t L`. -/
def IsCarolynPan : Prop :=
  ∃ (t : X) (L : Set (Set X)), IsCarolynPanWith X t L

lemma isCarolynPan_def :
    IsCarolynPan X = ∃ (t : X) (L : Set (Set X)), IsCarolynPanWith X t L := rfl

@[simp, grind =]
lemma isCarolynPan_iff :
    IsCarolynPan X ↔ ∃ (t : X) (L : Set (Set X)), IsCarolynPanWith X t L := Iff.rfl

end Definitions

section HomeomorphTransfer

universe u v

private theorem isHereditarilyUnicoherent_of_homeomorph {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] (φ : A ≃ₜ B) (hA : IsHereditarilyUnicoherent A) :
    IsHereditarilyUnicoherent B := by
  intro K M hK hM
  have hK' : IsContinuum (φ.symm '' K) := hK.image φ.symm.continuous.continuousOn
  have hM' : IsContinuum (φ.symm '' M) := hM.image φ.symm.continuous.continuousOn
  rcases hA (φ.symm '' K) (φ.symm '' M) hK' hM' with hemp | hconn
  · left
    ext y
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hyK hyM
    have hmem : φ.symm y ∈ φ.symm '' K ∩ φ.symm '' M := ⟨⟨y, hyK, rfl⟩, ⟨y, hyM, rfl⟩⟩
    rw [hemp] at hmem
    exact hmem
  · right
    have himg : φ '' (φ.symm '' K ∩ φ.symm '' M) = K ∩ M := by
      ext y
      simp only [mem_image, mem_inter_iff]
      constructor
      · rintro ⟨x, ⟨⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩, rfl⟩
        subst hax
        have hba : b = a := φ.symm.injective hbx
        subst hba
        rw [φ.apply_symm_apply]
        exact ⟨ha, hb⟩
      · rintro ⟨hyK, hyM⟩
        exact ⟨φ.symm y, ⟨⟨y, hyK, rfl⟩, ⟨y, hyM, rfl⟩⟩, φ.apply_symm_apply y⟩
    rw [← himg]
    exact hconn.image φ.continuous.continuousOn

/-- Transfer of `IsHereditarilyUnicoherent` along homeomorphisms. -/
theorem _root_.Homeomorph.isHereditarilyUnicoherent_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsHereditarilyUnicoherent X ↔ IsHereditarilyUnicoherent Y :=
  ⟨isHereditarilyUnicoherent_of_homeomorph e, isHereditarilyUnicoherent_of_homeomorph e.symm⟩

end HomeomorphTransfer

section StructuralLemmas

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Basic projections for `IsMetricContinuum`. -/
lemma IsMetricContinuum.compactSpace (hX : IsMetricContinuum X) : CompactSpace X := hX.1

lemma IsMetricContinuum.connectedSpace (hX : IsMetricContinuum X) : ConnectedSpace X := hX.2.1

lemma IsMetricContinuum.metrizableSpace (hX : IsMetricContinuum X) : MetrizableSpace X := hX.2.2

/-- Any subset of a hereditarily unicoherent space is hereditarily unicoherent. -/
theorem IsHereditarilyUnicoherent.subtype (hX : IsHereditarilyUnicoherent X) (S : Set X) :
    IsHereditarilyUnicoherent S := by
  intro A B hA hB
  have hA' : IsContinuum ((Subtype.val : S → X) '' A) :=
    hA.image continuous_subtypeVal.continuousOn
  have hB' : IsContinuum ((Subtype.val : S → X) '' B) :=
    hB.image continuous_subtypeVal.continuousOn
  rcases hX _ _ hA' hB' with hemp | hconn
  · left
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hxA hxB
    have hmem : (x : X) ∈ (Subtype.val : S → X) '' A ∩ (Subtype.val : S → X) '' B :=
      ⟨⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩
    rw [hemp] at hmem
    exact hmem
  · right
    have himg : (Subtype.val : S → X) '' (A ∩ B) =
        (Subtype.val : S → X) '' A ∩ (Subtype.val : S → X) '' B :=
      image_inter Subtype.val_injective
    have hne_AB : (A ∩ B).Nonempty := by
      obtain ⟨y, hy⟩ := hconn.nonempty
      rw [← himg] at hy
      obtain ⟨x, hx, _⟩ := hy
      exact ⟨x, hx⟩
    refine ⟨hne_AB, ?_, hne_AB, ?_⟩
    · rw [Topology.IsInducing.subtypeVal.isCompact_iff, himg]
      exact hconn.isCompact
    · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
      exact hconn.isPreconnected

/-- If a one-dimensional metric continuum `X` is covered by at least three arcs meeting pairwise
only at `t`, then `X` is a broom (even without assuming `t` is an endpoint of every arc in the
initial family). -/
theorem isBroom_of_without_endPoint (hX : IsMetricContinuum X)
    (hdim : smallInductiveDimension X = 1) {t : X} {L : Set (Set X)}
    (hcard : 3 ≤ L.encard) (harc : ∀ A ∈ L, IsArcSubset A) (hunion : ⋃₀ L = univ)
    (hdisj : ∀ K ∈ L, ∀ M ∈ L, K ≠ M → K ∩ M = {t}) : IsBroom X := by
  have : MetrizableSpace X := hX.metrizableSpace
  have hmem_t : ∀ A ∈ L, t ∈ A := by
    intro A hA
    have hcard_sdiff : (2 : ℕ∞) ≤ (L \ {A}).encard := by
      have hle : L.encard ≤ (L \ {A}).encard + 1 := by
        calc L.encard ≤ ((L \ {A}) ∪ {A}).encard := encard_le_encard (by simp)
          _ ≤ (L \ {A}).encard + ({A} : Set (Set X)).encard := encard_union_le _ _
          _ = (L \ {A}).encard + 1 := by rw [encard_singleton]
      have h3 : (2 : ℕ∞) + 1 ≤ (L \ {A}).encard + 1 :=
        (show (2 : ℕ∞) + 1 = 3 by decide) ▸ hcard.trans hle
      exact (WithTop.add_le_add_iff_right (ENat.natCast_ne_top 1)).mp h3
    obtain ⟨B, hB_sdiff⟩ := nonempty_of_encard_ne_zero
      (by intro h0; rw [h0] at hcard_sdiff; simp at hcard_sdiff)
    have hBL : B ∈ L := hB_sdiff.1
    have hBA' : B ≠ A := hB_sdiff.2
    have ht_in : t ∈ B ∩ A := by rw [hdisj B hBL A hA hBA']; exact mem_singleton t
    exact ht_in.2
  classical
  have hsplit_aux : ∀ A ∈ L,
      ∃ Pset : Set (Set X),
        (∀ P ∈ Pset, IsArcSubset P ∧ t ∈ subEndPoints P ∧ P ⊆ A) ∧
        ⋃₀ Pset = A ∧ Pset.Nonempty ∧
        ∀ P ∈ Pset, ∀ Q ∈ Pset, P ≠ Q → P ∩ Q = {t} := by
    intro A hA
    by_cases ht : t ∈ subEndPoints A
    · refine ⟨{A}, ?_, sUnion_singleton A, singleton_nonempty A, fun P hP Q hQ hne ↦ ?_⟩
      · intro P hP
        rw [mem_singleton_iff.mp hP]
        exact ⟨harc A hA, ht, Subset.rfl⟩
      · rw [mem_singleton_iff.mp hP, mem_singleton_iff.mp hQ] at hne
        exact (hne rfl).elim
    · obtain ⟨x, y, _, hArcBt, hsub_end⟩ := (harc A hA).exists_isArcBetween
      have htx : t ≠ x := fun h ↦ ht (hsub_end ▸ h ▸ mem_insert x {y})
      have hty : t ≠ y := fun h ↦ ht (hsub_end ▸ h ▸ mem_insert_of_mem x (mem_singleton t))
      obtain ⟨A₁, A₂, hA₁, hA₂, hA_eq, hA_inter⟩ := hArcBt.exists_split (hmem_t A hA) htx hty
      have hA₁_sub : A₁ ⊆ A := hA_eq ▸ subset_union_left
      have hA₂_sub : A₂ ⊆ A := hA_eq ▸ subset_union_right
      have hA₁_end : t ∈ subEndPoints A₁ := by
        rw [hA₁.subEndPoints_eq]; exact Or.inr rfl
      have hA₂_end : t ∈ subEndPoints A₂ := by
        rw [hA₂.subEndPoints_eq]; exact Or.inl rfl
      refine ⟨{A₁, A₂}, ?_, ?_, insert_nonempty A₁ {A₂}, ?_⟩
      · intro P hP
        rcases mem_insert_iff.mp hP with rfl | hP2
        · exact ⟨hA₁.isArcSubset, hA₁_end, hA₁_sub⟩
        · rw [mem_singleton_iff.mp hP2]
          exact ⟨hA₂.isArcSubset, hA₂_end, hA₂_sub⟩
      · rw [sUnion_insert, sUnion_singleton, ← hA_eq]
      · intro P hP Q hQ hne
        rcases mem_insert_iff.mp hP with rfl | hP2 <;>
          rcases mem_insert_iff.mp hQ with rfl | hQ2
        · exact (hne rfl).elim
        · rw [mem_singleton_iff.mp hQ2]; exact hA_inter
        · rw [mem_singleton_iff.mp hP2, inter_comm]; exact hA_inter
        · rw [mem_singleton_iff.mp hP2, mem_singleton_iff.mp hQ2] at hne
          exact (hne rfl).elim
  choose! pieces hpieces_spec using hsplit_aux
  let L' : Set (Set X) := ⋃ A ∈ L, pieces A
  refine ⟨t, L', hX, hdim, ?_, ?_, ?_, ?_, ?_⟩
  · choose! f hf using fun A (hA : A ∈ L) ↦ (hpieces_spec A hA).2.2.1
    have hf_inj : InjOn f L := by
      intro A₁ hA₁ A₂ hA₂ hfeq
      by_contra hne
      have hP1 := (hpieces_spec A₁ hA₁).1 (f A₁) (hf A₁ hA₁)
      have hP2 := (hpieces_spec A₂ hA₂).1 (f A₂) (hf A₂ hA₂)
      have hsub : f A₁ ⊆ A₁ ∩ A₂ := subset_inter hP1.2.2 (hfeq ▸ hP2.2.2)
      rw [hdisj A₁ hA₁ A₂ hA₂ hne] at hsub
      exact hP1.1.nontrivial.not_subsingleton (subsingleton_singleton.anti hsub)
    have hf_sub : f '' L ⊆ L' := by
      rintro _ ⟨A, hA, rfl⟩
      exact mem_biUnion hA (hf A hA)
    calc (3 : ℕ∞) ≤ L.encard := hcard
      _ = (f '' L).encard := (hf_inj.encard_image).symm
      _ ≤ L'.encard := encard_le_encard hf_sub
  · intro P hP
    obtain ⟨A, hA, hPA⟩ := mem_iUnion₂.mp hP
    exact ((hpieces_spec A hA).1 P hPA).1
  · ext x
    simp only [mem_sUnion, mem_univ, iff_true, L', mem_iUnion, exists_prop]
    have hx : x ∈ ⋃₀ L := hunion.symm ▸ mem_univ x
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    rw [← (hpieces_spec A hA).2.1] at hxA
    obtain ⟨P, hPA, hxP⟩ := mem_sUnion.mp hxA
    exact ⟨P, ⟨A, hA, hPA⟩, hxP⟩
  · intro P hP Q hQ hne
    obtain ⟨A, hA, hPA⟩ := mem_iUnion₂.mp hP
    obtain ⟨B, hB, hQB⟩ := mem_iUnion₂.mp hQ
    by_cases hAB : A = B
    · subst hAB
      exact (hpieces_spec A hA).2.2.2 P hPA Q hQB hne
    · have hP_spec := (hpieces_spec A hA).1 P hPA
      have hQ_spec := (hpieces_spec B hB).1 Q hQB
      have ht_mem : t ∈ P ∩ Q := by
        obtain ⟨u, v, _, hArcP, hEndP⟩ := hP_spec.1.exists_isArcBetween
        obtain ⟨w, z, _, hArcQ, hEndQ⟩ := hQ_spec.1.exists_isArcBetween
        have htP : t ∈ P := by
          rw [hEndP] at hP_spec
          rcases hP_spec.2.1 with rfl | h
          · exact hArcP.fst_mem
          · rw [mem_singleton_iff.mp h]; exact hArcP.snd_mem
        have htQ : t ∈ Q := by
          rw [hEndQ] at hQ_spec
          rcases hQ_spec.2.1 with rfl | h
          · exact hArcQ.fst_mem
          · rw [mem_singleton_iff.mp h]; exact hArcQ.snd_mem
        exact ⟨htP, htQ⟩
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr ht_mem)
      calc P ∩ Q ⊆ A ∩ B := inter_subset_inter hP_spec.2.2 hQ_spec.2.2
        _ = {t} := hdisj A hA B hB hAB
  · intro P hP
    obtain ⟨A, hA, hPA⟩ := mem_iUnion₂.mp hP
    exact ((hpieces_spec A hA).1 P hPA).2.1

/-- Characterization of `IsBroom` with or without the endpoint requirement on `t`. -/
theorem isBroom_iff_without_endPoint :
    IsBroom X ↔ IsMetricContinuum X ∧ smallInductiveDimension X = 1 ∧
      ∃ (t : X) (L : Set (Set X)),
        3 ≤ L.encard ∧ (∀ A ∈ L, IsArcSubset A) ∧ ⋃₀ L = univ ∧
        ∀ K ∈ L, ∀ M ∈ L, K ≠ M → K ∩ M = {t} := by
  constructor
  · rintro ⟨t, L, hX, hdim, hcard, harc, hunion, hdisj, _⟩
    exact ⟨hX, hdim, t, L, hcard, harc, hunion, hdisj⟩
  · rintro ⟨hX, hdim, t, L, hcard, harc, hunion, hdisj⟩
    exact isBroom_of_without_endPoint hX hdim hcard harc hunion hdisj

/-- `unitInterval` is hereditarily unicoherent: any two continua in `[0, 1]` are closed intervals,
so their intersection is either empty or a closed interval. -/
theorem isHereditarilyUnicoherent_unitInterval : IsHereditarilyUnicoherent unitInterval := by
  intro A B hA hB
  obtain ⟨a₁, b₁, _, rfl⟩ := hA.exists_eq_Icc
  obtain ⟨a₂, b₂, _, rfl⟩ := hB.exists_eq_Icc
  rw [Icc_inter_Icc]
  by_cases hle : max a₁ a₂ ≤ min b₁ b₂
  · right
    refine ⟨⟨max a₁ a₂, left_mem_Icc.mpr hle⟩, isCompact_Icc, isConnected_Icc hle⟩
  · left
    exact Icc_eq_empty hle

/-- `unitInterval` is a metric continuum. -/
theorem isMetricContinuum_unitInterval : IsMetricContinuum unitInterval :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- `unitInterval` is a dendroid. -/
theorem isDendroid_unitInterval : IsDendroid unitInterval :=
  ⟨isMetricContinuum_unitInterval,
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, left_mem_Icc.mpr zero_le_one⟩),
    isHereditarilyUnicoherent_unitInterval⟩

private lemma subEndPoints_Icc_unitInterval {a b : unitInterval} (hab : a < b) :
    subEndPoints (Icc a b) = {a, b} := by
  let φ : Icc (a : ℝ) (b : ℝ) ≃ₜ unitInterval := iccHomeomorphUnitInterval hab
  let ψ : unitInterval ≃ₜ Icc a b :=
    { toFun := fun u ↦
        ⟨⟨(φ.symm u : ℝ),
          le_trans a.property.1 (φ.symm u).property.1,
          le_trans (φ.symm u).property.2 b.property.2⟩,
          (φ.symm u).property.1, (φ.symm u).property.2⟩
      invFun := fun x ↦ φ ⟨(x.val : ℝ), x.property.1, x.property.2⟩
      left_inv := fun u ↦ by
        have h :
            (⟨(φ.symm u : ℝ), (φ.symm u).property.1, (φ.symm u).property.2⟩ :
              Icc (a : ℝ) (b : ℝ)) =
            φ.symm u := Subtype.ext rfl
        simp [h]
      right_inv := fun x ↦ by
        ext; simp
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_subtypeVal.comp φ.symm.continuous
      continuous_invFun :=
        φ.continuous.comp
          (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _) }
  have harc : IsArcBetween (Icc a b) a b := by
    refine ⟨Subtype.val ∘ ψ, Topology.IsEmbedding.subtypeVal.comp ψ.isEmbedding, ?_, ?_, ?_⟩
    · rw [range_comp, ψ.surjective.range_eq, image_univ, Subtype.range_coe]
    · ext; simp [ψ, φ]
    · ext; simp [ψ, φ]
  exact harc.subEndPoints_eq

/-- `unitInterval` is not a broom: at most two arcs in `[0, 1]` can share an endpoint `t` with
pairwise intersection `{t}`. -/
theorem not_isBroom_unitInterval : ¬ IsBroom unitInterval := by
  rintro ⟨t, L, _, _, hcard, harc, _, hdisj, hend⟩
  let L_right : Set (Set unitInterval) := {A ∈ L | ∃ b : unitInterval, t < b ∧ A = Icc t b}
  let L_left : Set (Set unitInterval) := {A ∈ L | ∃ a : unitInterval, a < t ∧ A = Icc a t}
  have hsub : L ⊆ L_right ∪ L_left := by
    intro A hA
    obtain ⟨a, b, hab, hA_eq⟩ :=
      (harc A hA).isContinuum.exists_lt_and_eq_Icc (harc A hA).nontrivial
    have ht_end : t ∈ ({a, b} : Set unitInterval) := by
      have h := hend A hA
      rw [hA_eq, subEndPoints_Icc_unitInterval hab] at h
      exact h
    rcases mem_insert_iff.mp ht_end with rfl | htb
    · exact Or.inl ⟨hA, b, hab, hA_eq⟩
    · have htb_eq : t = b := mem_singleton_iff.mp htb
      exact Or.inr ⟨hA, a, htb_eq ▸ hab, htb_eq ▸ hA_eq⟩
  have hright_ss : L_right.Subsingleton := by
    rintro A₁ ⟨hA₁, b₁, hb₁, rfl⟩ A₂ ⟨hA₂, b₂, hb₂, rfl⟩
    by_contra hne
    have hmem : min b₁ b₂ ∈ Icc t b₁ ∩ Icc t b₂ :=
      ⟨⟨le_min hb₁.le hb₂.le, min_le_left b₁ b₂⟩, ⟨le_min hb₁.le hb₂.le, min_le_right b₁ b₂⟩⟩
    rw [hdisj _ hA₁ _ hA₂ hne, mem_singleton_iff] at hmem
    exact (lt_min hb₁ hb₂).ne' hmem
  have hleft_ss : L_left.Subsingleton := by
    rintro A₁ ⟨hA₁, a₁, ha₁, rfl⟩ A₂ ⟨hA₂, a₂, ha₂, rfl⟩
    by_contra hne
    have hmem : max a₁ a₂ ∈ Icc a₁ t ∩ Icc a₂ t :=
      ⟨⟨le_max_left a₁ a₂, max_le ha₁.le ha₂.le⟩, ⟨le_max_right a₁ a₂, max_le ha₁.le ha₂.le⟩⟩
    rw [hdisj _ hA₁ _ hA₂ hne, mem_singleton_iff] at hmem
    exact (max_lt ha₁ ha₂).ne hmem
  have hle2 : L.encard ≤ 2 := by
    calc L.encard ≤ (L_right ∪ L_left).encard := encard_le_encard hsub
      _ ≤ L_right.encard + L_left.encard := encard_union_le _ _
      _ ≤ 1 + 1 := add_le_add (encard_le_one_iff_subsingleton.mpr hright_ss)
          (encard_le_one_iff_subsingleton.mpr hleft_ss)
      _ = 2 := by norm_num
  exact absurd (hcard.trans hle2) (by decide)

/-- `Circle` is a metric continuum. -/
theorem isMetricContinuum_circle : IsMetricContinuum Circle :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- `Circle` is not hereditarily unicoherent, as witnessed by the two closed semicircular arcs
between `1` and `-1`. -/
theorem not_isHereditarilyUnicoherent_circle : ¬ IsHereditarilyUnicoherent Circle := by
  intro hhu
  have hne : (1 : Circle) ≠ -1 := (Circle.neg_ne_self 1).symm
  let A : Set Circle := range (Circle.path 1 (-1))
  let B : Set Circle := range (Circle.path (-1) 1)
  have hA : IsContinuum A :=
    ⟨⟨1, (Circle.path 1 (-1)).source_mem_range⟩,
      isCompact_range (Circle.path 1 (-1)).continuous,
      isConnected_range (Circle.path 1 (-1)).continuous⟩
  have hB : IsContinuum B :=
    ⟨⟨-1, (Circle.path (-1) 1).source_mem_range⟩,
      isCompact_range (Circle.path (-1) 1).continuous,
      isConnected_range (Circle.path (-1) 1).continuous⟩
  rcases hhu A B hA hB with hemp | hconn
  · rw [Circle.range_path_inter_range_path hne] at hemp
    exact absurd (mem_insert 1 {-1}) (hemp ▸ notMem_empty 1)
  · rw [Circle.range_path_inter_range_path hne] at hconn
    have hcov : ({1, -1} : Set Circle) ⊆ {1}ᶜ ∪ {-1}ᶜ := fun z hz ↦ by
      rcases hz with rfl | h
      · exact Or.inr hne
      · rw [mem_singleton_iff.mp h]; exact Or.inl hne.symm
    have hdisj : ({1, -1} : Set Circle) ∩ ({1}ᶜ ∩ {-1}ᶜ) = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_compl_iff,
        mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl) h1 hm1
      · exact h1 rfl
      · exact hm1 rfl
    rcases isPreconnected_iff_subset_of_disjoint.mp hconn.isConnected.isPreconnected
      {1}ᶜ {-1}ᶜ isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl hcov hdisj with
      hsub1 | hsub2
    · exact hsub1 (mem_insert 1 {-1}) rfl
    · exact hsub2 (mem_insert_of_mem 1 (mem_singleton (-1))) rfl

/-- Any space containing a subspace homeomorphic to `Circle` fails `IsHereditarilyUnicoherent`. -/
theorem not_isHereditarilyUnicoherent_of_contains_circle {S : Set X} (e : Circle ≃ₜ S) :
    ¬ IsHereditarilyUnicoherent X := by
  intro hhu
  have hS : IsHereditarilyUnicoherent S := hhu.subtype S
  exact not_isHereditarilyUnicoherent_circle (e.isHereditarilyUnicoherent_iff.mpr hS)

/-- Any space containing a subspace homeomorphic to `Circle` is not a dendroid. -/
theorem not_isDendroid_of_contains_circle {S : Set X} (e : Circle ≃ₜ S) :
    ¬ IsDendroid X :=
  fun hd ↦ not_isHereditarilyUnicoherent_of_contains_circle e hd.2.2

/-- Any space containing a subspace homeomorphic to `Circle` is not a fan. -/
theorem not_isFan_of_contains_circle {S : Set X} (e : Circle ≃ₜ S) :
    ¬ IsFan X :=
  fun hf ↦ not_isDendroid_of_contains_circle e hf.1

/-- `Circle` is not a fan. -/
theorem not_isFan_circle : ¬ IsFan Circle :=
  not_isFan_of_contains_circle (Homeomorph.Set.univ Circle).symm

/-- No metric continuum containing a simple closed curve is a Carolyn pan. -/
theorem not_isCarolynPan_of_contains_circle (hX : IsMetricContinuum X) {S : Set X}
    (e : Circle ≃ₜ S) : ¬ IsCarolynPan X := by
  have : CompactSpace X := hX.compactSpace
  have : MetrizableSpace X := hX.metrizableSpace
  rintro ⟨t₀, L, _, harc, _, hdisj, hpan⟩
  by_cases ht₀S : t₀ ∈ S
  · let z₀ : Circle := e.symm ⟨t₀, ht₀S⟩
    let rot : Circle ≃ₜ Circle := Homeomorph.mulLeft z₀⁻¹
    let φ : Circle ≃ₜ S := rot.symm.trans e
    have hφ1 : (φ 1 : X) = t₀ := by
      have hrot1 : rot.symm 1 = z₀ := by
        apply rot.injective
        simp [rot]
      simp [φ, hrot1, z₀]
    let a : ℕ → ℝ := fun n ↦ Real.pi / (n + 2 : ℝ)
    let b : ℕ → ℝ := fun n ↦ 2 * Real.pi - Real.pi / (n + 2 : ℝ)
    have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ div_pos Real.pi_pos (by positivity)
    have hab : ∀ n : ℕ, a n < b n := by
      intro n
      have h2 : (2 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
      have hpi : Real.pi / (n + 2 : ℝ) ≤ Real.pi / 2 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2
      dsimp [a, b]
      linarith [Real.pi_pos]
    have hb_lt : ∀ n : ℕ, b n < 2 * Real.pi := by
      intro n
      dsimp [b]
      linarith [ha_pos n]
    let K : ℕ → Set Circle := fun n ↦ Circle.exp '' Icc (a n) (b n)
    have hK_cont : ∀ n : ℕ, IsContinuum (K n) := by
      intro n
      have hIcc : IsContinuum (Icc (a n) (b n)) :=
        ⟨⟨a n, left_mem_Icc.mpr (hab n).le⟩, isCompact_Icc, isConnected_Icc (hab n).le⟩
      exact hIcc.image Circle.exp.continuous.continuousOn
    have hK_not1 : ∀ n : ℕ, (1 : Circle) ∉ K n := by
      rintro n ⟨θ, hθ, h1⟩
      rw [← Circle.exp_zero, Circle.exp_eq_exp] at h1
      rcases h1 with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hk0
        rcases lt_trichotomy k 0 with hlt | rfl | hgt
        · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          have : θ ≤ 0 := by nlinarith [Real.pi_pos]
          linarith [ha_pos n, hθ.1]
        · exact hk0 rfl
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
          have : 2 * Real.pi ≤ θ := by nlinarith [Real.pi_pos]
          linarith [hb_lt n, hθ.2]
      subst hk0
      simp only [Int.cast_zero, zero_mul, add_zero] at hk
      linarith [ha_pos n, hθ.1]
    let C : ℕ → Set X := fun n ↦ Subtype.val '' (φ '' K n)
    have hC_cont : ∀ n : ℕ, IsContinuum (C n) := fun n ↦
      ((hK_cont n).image φ.continuous.continuousOn).image continuous_subtypeVal.continuousOn
    have hC_compl : ∀ n : ℕ, C n ⊆ ({t₀} : Set X)ᶜ := by
      rintro n _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ht_eq
      rw [mem_singleton_iff] at ht_eq
      have hz1 : z = 1 := φ.injective (Subtype.ext (ht_eq.trans hφ1.symm))
      exact hK_not1 n (hz1 ▸ hz)
    obtain ⟨L₀, hL₀, hC0_L₀⟩ := hpan (C 0) (hC_cont 0) (hC_compl 0)
    have hC_sub_L₀ : ∀ n : ℕ, C n ⊆ L₀ := by
      intro n
      obtain ⟨Ln, hLn, hCn_Ln⟩ := hpan (C n) (hC_cont n) (hC_compl n)
      have hC0_sub_Cn : C 0 ⊆ C n := by
        refine image_mono (image_mono (image_mono (Icc_subset_Icc ?_ ?_)))
        · dsimp [a]
          exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by norm_num)
        · dsimp [b]
          have hle : Real.pi / (n + 2 : ℝ) ≤ Real.pi / 2 :=
            div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by norm_num)
          linarith
      obtain ⟨y, hy0⟩ := (hC_cont 0).nonempty
      have hy_inter : y ∈ L₀ ∩ Ln := ⟨hC0_L₀ hy0, hCn_Ln (hC0_sub_Cn hy0)⟩
      have hLn_eq : Ln = L₀ := by
        by_contra hne
        rw [hdisj L₀ hL₀ Ln hLn (Ne.symm hne), mem_singleton_iff] at hy_inter
        exact hC_compl 0 hy0 hy_inter
      rwa [hLn_eq] at hCn_Ln
    have hS_sdiff_sub : S \ {t₀} ⊆ L₀ := by
      rintro x ⟨hxS, hxt₀⟩
      let z : Circle := φ.symm ⟨x, hxS⟩
      have hz1 : z ≠ 1 := by
        intro h1
        apply hxt₀
        have : φ z = ⟨x, hxS⟩ := φ.apply_symm_apply ⟨x, hxS⟩
        rw [h1] at this
        exact (congrArg Subtype.val this).symm.trans hφ1
      obtain ⟨θ, hθ_pos, hθ_lt, hθ_exp⟩ :
          ∃ θ : ℝ, 0 < θ ∧ θ < 2 * Real.pi ∧ Circle.exp θ = z := by
        obtain ⟨r, hr_mem, hr_exp⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ z)
        by_cases hr_pos : 0 < r
        · refine ⟨r, hr_pos, ?_, hr_exp⟩
          linarith [hr_mem.2, Real.pi_pos]
        · have hr_ne : r ≠ 0 := fun h0 ↦ hz1 (hr_exp.symm.trans (h0 ▸ Circle.exp_zero))
          have hr_lt : r < 0 := lt_of_le_of_ne (not_lt.mp hr_pos) hr_ne
          refine ⟨r + 2 * Real.pi, ?_, by linarith, ?_⟩
          · linarith [hr_mem.1, Real.pi_pos]
          · rw [Circle.exp_add_two_pi, hr_exp]
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt (Real.pi / θ)
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt (Real.pi / (2 * Real.pi - θ))
      let n : ℕ := max n₁ n₂
      have hθ_mem : θ ∈ Icc (a n) (b n) := by
        constructor
        · dsimp [a]
          rw [div_le_iff₀ (by positivity)]
          have h1 : Real.pi / θ < (n + 2 : ℝ) := by
            have : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left n₁ n₂
            linarith
          have h2 := (div_lt_iff₀ hθ_pos).mp h1
          linarith
        · dsimp [b]
          have hpos2 : 0 < 2 * Real.pi - θ := sub_pos.mpr hθ_lt
          have h1 : Real.pi / (2 * Real.pi - θ) < (n + 2 : ℝ) := by
            have : (n₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right n₁ n₂
            linarith
          have h2 := (div_lt_iff₀ hpos2).mp h1
          have h3 : Real.pi / (n + 2 : ℝ) ≤ 2 * Real.pi - θ := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          linarith
      have hx_mem : x ∈ C n := by
        refine ⟨φ z, ⟨z, ⟨θ, hθ_mem, hθ_exp⟩, rfl⟩, ?_⟩
        simp [z]
      exact hC_sub_L₀ n hx_mem
    have ht₀_L₀ : t₀ ∈ L₀ := by
      have hL₀_cl : IsClosed L₀ := (harc L₀ hL₀).isContinuum.isClosed
      have htend_a : Tendsto a atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have htend_seq : Tendsto (fun n ↦ (φ (Circle.exp (a n)) : X)) atTop (𝓝 t₀) := by
        rw [← hφ1]
        have hcont : Continuous (fun r : ℝ ↦ (φ (Circle.exp r) : X)) :=
          continuous_subtypeVal.comp (φ.continuous.comp Circle.exp.continuous)
        have hcomp : Tendsto ((fun r : ℝ ↦ (φ (Circle.exp r) : X)) ∘ a) atTop (𝓝 (φ 1 : X)) := by
          simpa [Circle.exp_zero] using (hcont.tendsto 0).comp htend_a
        exact hcomp
      refine hL₀_cl.mem_of_tendsto htend_seq (Eventually.of_forall fun n ↦ ?_)
      exact hC_sub_L₀ n ⟨φ (Circle.exp (a n)),
        ⟨Circle.exp (a n), ⟨a n, left_mem_Icc.mpr (hab n).le, rfl⟩, rfl⟩, rfl⟩
    have hS_sub_L₀ : S ⊆ L₀ := by
      intro x hxS
      by_cases hxt₀ : x = t₀
      · exact hxt₀ ▸ ht₀_L₀
      · exact hS_sdiff_sub ⟨hxS, hxt₀⟩
    obtain ⟨f⟩ := harc L₀ hL₀
    have hL₀_hu : IsHereditarilyUnicoherent L₀ :=
      isHereditarilyUnicoherent_of_homeomorph f.symm isHereditarilyUnicoherent_unitInterval
    let S' : Set L₀ := (Subtype.val : L₀ → X) ⁻¹' S
    let e' : Circle ≃ₜ S' :=
      { toFun := fun z ↦ ⟨⟨(e z : X), hS_sub_L₀ (e z).property⟩, (e z).property⟩
        invFun := fun w ↦ e.symm ⟨(w.val : X), w.property⟩
        left_inv := fun z ↦ by simp
        right_inv := fun w ↦ by ext; simp
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          exact continuous_subtypeVal.comp e.continuous
        continuous_invFun :=
          e.symm.continuous.comp
            (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _) }
    exact not_isHereditarilyUnicoherent_of_contains_circle e' hL₀_hu
  · have hS_cont : IsContinuum S := by
      have himg : Subtype.val '' (range e) = S := by
        ext x
        simp only [mem_image, mem_range]
        exact ⟨fun ⟨y, _, hyx⟩ ↦ hyx ▸ y.property,
          fun hx ↦ ⟨⟨x, hx⟩, ⟨e.symm ⟨x, hx⟩, e.apply_symm_apply _⟩, rfl⟩⟩
      rw [← himg, ← image_univ]
      exact (isContinuum_univ.image e.continuous.continuousOn).image
        continuous_subtypeVal.continuousOn
    have hS_compl : S ⊆ ({t₀} : Set X)ᶜ := fun x hxS hxt ↦ ht₀S (mem_singleton_iff.mp hxt ▸ hxS)
    obtain ⟨L₀, hL₀, hS_L₀⟩ := hpan S hS_cont hS_compl
    obtain ⟨f⟩ := harc L₀ hL₀
    have hL₀_hu : IsHereditarilyUnicoherent L₀ :=
      isHereditarilyUnicoherent_of_homeomorph f.symm isHereditarilyUnicoherent_unitInterval
    let S' : Set L₀ := (Subtype.val : L₀ → X) ⁻¹' S
    let e' : Circle ≃ₜ S' :=
      { toFun := fun z ↦ ⟨⟨(e z : X), hS_L₀ (e z).property⟩, (e z).property⟩
        invFun := fun w ↦ e.symm ⟨(w.val : X), w.property⟩
        left_inv := fun z ↦ by simp
        right_inv := fun w ↦ by ext; simp
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          exact continuous_subtypeVal.comp e.continuous
        continuous_invFun :=
          e.symm.continuous.comp
            (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _) }
    exact not_isHereditarilyUnicoherent_of_contains_circle e' hL₀_hu

/-- `Circle` is not a Carolyn pan. -/
theorem not_isCarolynPan_circle : ¬ IsCarolynPan Circle :=
  not_isCarolynPan_of_contains_circle isMetricContinuum_circle (Homeomorph.Set.univ Circle).symm

end StructuralLemmas

end TopologicalSpace
