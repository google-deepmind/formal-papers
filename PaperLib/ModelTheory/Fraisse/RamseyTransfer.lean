module

public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Order
public import Mathlib.SetTheory.Cardinal.Finite
public import PaperLib.ModelTheory.Fraisse.NesetrilRodl
public import PaperLib.ModelTheory.Fraisse.SetValued

import Mathlib.Data.Rat.Encodable

/-!
# Ramsey Transfer, Set-Valued Amalgamation, and Locally Finite Subclasses

Erdős–Rado partition arrows and Ramsey classes for set-valued and ordinary structures,
Nešetřil's amalgamation criterion (`JEP + Ramsey → AP`), completion transfer along
homomorphism-embeddings, locally finite subclasses, and KPT-free Ramsey transfer across languages
sharing the same automorphism group (including expansions by `∅`-definable symbols).

## Main declarations

- `PaperLib.FirstOrder.Language.SVPartitionArrow`, `PaperLib.FirstOrder.Language.PartitionArrow`,
  `PaperLib.FirstOrder.Language.IsSVRamseyClass`, `PaperLib.FirstOrder.Language.IsRamseyClass`:
  Erdős–Rado partition arrows and Ramsey classes for set-valued and ordinary structures.
- `PaperLib.FirstOrder.Language.SVHereditary`, `PaperLib.FirstOrder.Language.SVJointEmbedding`,
  `PaperLib.FirstOrder.Language.SVAmalgamation`,
  `PaperLib.FirstOrder.Language.IsSVRamseyClass.svAmalgamation_of_svJointEmbedding`,
  `PaperLib.FirstOrder.Language.IsRamseyClass.amalgamation_of_jointEmbedding`,
  `PaperLib.FirstOrder.Language.IsRamseyClass.isFraisse`: set-valued Fraïssé properties and
  Nešetřil's amalgamation theorem (`JEP + Ramsey → AP`).
- `PaperLib.FirstOrder.Language.SVHom.IsHomEmbedding.compSVEmbedding`,
  `PaperLib.FirstOrder.Language.SVPartitionArrow.of_isCompletion`,
  `PaperLib.FirstOrder.Language.IsLocallyFiniteSubclass`: homomorphism-embedding composition,
  completion transfer of partition arrows, and locally finite subclasses.
- `PaperLib.FirstOrder.Language.IsEmptyDefinableFun`,
  `PaperLib.FirstOrder.Language.IsLocallyFiniteStructure`,
  `PaperLib.FirstOrder.Language.autMulEquivOfDefinable`,
  `PaperLib.FirstOrder.Language.ramsey_witness_transfer`,
  `PaperLib.FirstOrder.Language.isRamseyClass_age_iff_of_aut_eq`,
  `PaperLib.FirstOrder.Language.isRamseyClass_age_iff_of_definable`: `∅`-definable functions,
  local finiteness, automorphism group preservation, and KPT-free hull-based Ramsey witness
  transfer.
- `PaperLib.FirstOrder.Language.not_partitionArrow_empty_fin2`,
  `PaperLib.FirstOrder.Language.not_isRamseyClass_empty_finite`,
  `PaperLib.FirstOrder.Language.isRamseyClass_age_rat_order`,
  `PaperLib.FirstOrder.Language.exists_definable_order_expansion_ramsey`: nontrivial positive
  and negative structural Ramsey and definability transfer witnesses on `Fin 2` and `ℚ`.
-/

public section

universe u v u' v' w w₁ w₂ w₃ w₄ w₅ w₆

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Language.Structure
  _root_.CategoryTheory
open scoped PaperLib.FirstOrder

/-- Canonical `SetValuedStructure` instance on a bundled set-valued structure. -/
instance instSetValuedStructureBundled {L : _root_.FirstOrder.Language.{u, v}}
    (M : Bundled.{w} (SetValuedStructure L)) : SetValuedStructure L M := M.str

/-! ### 1. Erdős–Rado Partition Arrows and Ramsey Classes -/

/-- Structural Erdős–Rado partition arrow `C → (B)^A_r` for set-valued `L`-structures. -/
@[expose] def SVPartitionArrow (L : Language.{u, v}) (A : Type w₁) (B : Type w₂) (C : Type w₃)
    [SetValuedStructure L A] [SetValuedStructure L B] [SetValuedStructure L C] (r : ℕ) : Prop :=
  ∀ χ : (A ↪ˢᵛ[L] C) → Fin r, ∃ β : B ↪ˢᵛ[L] C,
    ∀ α₁ α₂ : A ↪ˢᵛ[L] B, χ (β.comp α₁) = χ (β.comp α₂)

theorem svPartitionArrow_def (L : Language.{u, v}) (A : Type w₁) (B : Type w₂) (C : Type w₃)
    [SetValuedStructure L A] [SetValuedStructure L B] [SetValuedStructure L C] (r : ℕ) :
    SVPartitionArrow L A B C r = ∀ χ : (A ↪ˢᵛ[L] C) → Fin r, ∃ β : B ↪ˢᵛ[L] C,
      ∀ α₁ α₂ : A ↪ˢᵛ[L] B, χ (β.comp α₁) = χ (β.comp α₂) := rfl

section SVPartitionArrows
variable {L : Language.{u, v}} {A : Type w₁} {B : Type w₂} {C : Type w₃} {D : Type w₄}
  [SetValuedStructure L A] [SetValuedStructure L B]
  [SetValuedStructure L C] [SetValuedStructure L D]

@[grind =] theorem svPartitionArrow_iff {r : ℕ} :
    SVPartitionArrow L A B C r ↔ ∀ χ : (A ↪ˢᵛ[L] C) → Fin r, ∃ β : B ↪ˢᵛ[L] C,
      ∀ α₁ α₂ : A ↪ˢᵛ[L] B, χ (β.comp α₁) = χ (β.comp α₂) := Iff.rfl

/-- Triviality of `SVPartitionArrow` for `r ≤ 1` colors whenever `B` embeds into `C`. -/
theorem SVPartitionArrow.of_le_one {r : ℕ} (hr : r ≤ 1) (hBC : Nonempty (B ↪ˢᵛ[L] C)) :
    SVPartitionArrow L A B C r := by
  obtain ⟨β⟩ := hBC; have := Fin.subsingleton_iff_le_one.mpr hr
  exact fun _ ↦ ⟨β, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Color monotonicity of `SVPartitionArrow`. -/
theorem SVPartitionArrow.mono_colors {r' r : ℕ} (hr : r' ≤ r) (h : SVPartitionArrow L A B C r) :
    SVPartitionArrow L A B C r' := fun χ ↦
  let ⟨β, hβ⟩ := h (fun γ ↦ Fin.castLE hr (χ γ))
  ⟨β, fun α₁ α₂ ↦ Fin.castLE_injective hr (hβ α₁ α₂)⟩

/-- Upward functoriality of `SVPartitionArrow` in the host structure `C`. -/
theorem SVPartitionArrow.of_embedding_right {r : ℕ} (e : C ↪ˢᵛ[L] D)
    (h : SVPartitionArrow L A B C r) : SVPartitionArrow L A B D r := fun χ ↦
  let ⟨β, hβ⟩ := h (fun γ ↦ χ (e.comp γ))
  ⟨e.comp β, fun α₁ α₂ ↦ by simpa [SVEmbedding.comp_assoc] using hβ α₁ α₂⟩

/-- Downward functoriality of `SVPartitionArrow` in the target structure `B`. -/
theorem SVPartitionArrow.of_embedding_left {B' : Type w₅} [SetValuedStructure L B'] {r : ℕ}
    (e : B' ↪ˢᵛ[L] B) (h : SVPartitionArrow L A B C r) : SVPartitionArrow L A B' C r :=
  fun χ ↦ let ⟨β, hβ⟩ := h χ
    ⟨β.comp e, fun α₁ α₂ ↦ by
      simpa [SVEmbedding.comp_assoc] using hβ (e.comp α₁) (e.comp α₂)⟩

/-- Composition of `SVPartitionArrow`: `C → (B)^A_r` and `D → (C)^A_r` imply `D → (B)^A_r`. -/
theorem SVPartitionArrow.trans_target {r : ℕ} (hBC : SVPartitionArrow L A B C r)
    (hCD : SVPartitionArrow L A C D r) : SVPartitionArrow L A B D r := fun χ ↦ by
  obtain ⟨γ, _⟩ := hCD χ; obtain ⟨β, hβ⟩ := hBC (fun δ ↦ χ (γ.comp δ))
  exact ⟨γ.comp β, fun α₁ α₂ ↦ by
    simpa [SVEmbedding.comp_assoc] using hβ α₁ α₂⟩

/-- Transport of `SVPartitionArrow` across set-valued equivalences on all three structures. -/
theorem SVPartitionArrow.of_equiv {A' : Type w₄} {B' : Type w₅} {C' : Type w₆}
    [SetValuedStructure L A'] [SetValuedStructure L B'] [SetValuedStructure L C'] {r : ℕ}
    (eA : A ≃ˢᵛ[L] A') (eB : B ≃ˢᵛ[L] B') (eC : C ≃ˢᵛ[L] C')
    (h : SVPartitionArrow L A B C r) : SVPartitionArrow L A' B' C' r := fun χ ↦ by
  obtain ⟨β, hβ⟩ := h (fun γ ↦ χ ((eC.toSVEmbedding.comp γ).comp eA.symm.toSVEmbedding))
  refine ⟨(eC.toSVEmbedding.comp β).comp eB.symm.toSVEmbedding, fun α₁ α₂ ↦ ?_⟩
  have hrew (α : A' ↪ˢᵛ[L] B') :
      ((eC.toSVEmbedding.comp β).comp eB.symm.toSVEmbedding).comp α =
        (eC.toSVEmbedding.comp (β.comp ((eB.symm.toSVEmbedding.comp α).comp
          eA.toSVEmbedding))).comp eA.symm.toSVEmbedding := by ext x; simp
  rw [hrew α₁, hrew α₂]; exact hβ _ _

/-- Invariance of `SVPartitionArrow` under set-valued equivalences. -/
theorem SVPartitionArrow.congr {A' : Type w₄} {B' : Type w₅} {C' : Type w₆}
    [SetValuedStructure L A'] [SetValuedStructure L B'] [SetValuedStructure L C'] {r : ℕ}
    (eA : A ≃ˢᵛ[L] A') (eB : B ≃ˢᵛ[L] B') (eC : C ≃ˢᵛ[L] C') :
    SVPartitionArrow L A B C r ↔ SVPartitionArrow L A' B' C' r :=
  ⟨SVPartitionArrow.of_equiv eA eB eC, SVPartitionArrow.of_equiv eA.symm eB.symm eC.symm⟩
end SVPartitionArrows

/-- Structural Erdős–Rado partition arrow `C → (B)^A_r` for ordinary `L`-structures. -/
@[expose] def PartitionArrow (L : Language.{u, v}) (A : Type w₁) (B : Type w₂) (C : Type w₃)
    [L.Structure A] [L.Structure B] [L.Structure C] (r : ℕ) : Prop :=
  ∀ χ : (A ↪[L] C) → Fin r, ∃ β : B ↪[L] C,
    ∀ α₁ α₂ : A ↪[L] B, χ (β.comp α₁) = χ (β.comp α₂)

theorem partitionArrow_def (L : Language.{u, v}) (A : Type w₁) (B : Type w₂) (C : Type w₃)
    [L.Structure A] [L.Structure B] [L.Structure C] (r : ℕ) :
    PartitionArrow L A B C r = ∀ χ : (A ↪[L] C) → Fin r, ∃ β : B ↪[L] C,
      ∀ α₁ α₂ : A ↪[L] B, χ (β.comp α₁) = χ (β.comp α₂) := rfl

section OrdinaryPartitionArrows
variable {L : Language.{u, v}} {A : Type w₁} {B : Type w₂} {C : Type w₃} {D : Type w₄}
  [L.Structure A] [L.Structure B] [L.Structure C] [L.Structure D]

@[grind =] theorem partitionArrow_iff {r : ℕ} :
    PartitionArrow L A B C r ↔ ∀ χ : (A ↪[L] C) → Fin r, ∃ β : B ↪[L] C,
      ∀ α₁ α₂ : A ↪[L] B, χ (β.comp α₁) = χ (β.comp α₂) := Iff.rfl

/-- Bridge between `PartitionArrow` and `RelPartitionArrow` on ordinary `L`-structures. -/
theorem partitionArrow_iff_relPartitionArrow {r : ℕ} :
    PartitionArrow L A B C r ↔ RelPartitionArrow L A B C r := Iff.rfl

theorem svPartitionArrow_toSetValuedStructure_iff {r : ℕ} :
    @SVPartitionArrow L A B C (Structure.toSetValuedStructure L A)
      (Structure.toSetValuedStructure L B) (Structure.toSetValuedStructure L C) r ↔
      PartitionArrow L A B C r := by
  let _ := Structure.toSetValuedStructure L A
  let _ := Structure.toSetValuedStructure L B
  let _ := Structure.toSetValuedStructure L C
  refine ⟨fun h χ ↦ ?_, fun h χ ↦ ?_⟩
  · obtain ⟨β, hβ⟩ := h (fun γ ↦ χ (svEmbeddingEquivEmbedding γ))
    refine ⟨svEmbeddingEquivEmbedding β, fun α₁ α₂ ↦ ?_⟩
    have hc (α : A ↪[L] B) :
        svEmbeddingEquivEmbedding (β.comp (Embedding.toSVEmbedding α)) =
          (svEmbeddingEquivEmbedding β).comp α := Embedding.ext fun _ ↦ rfl
    rw [← hc α₁, ← hc α₂]
    exact hβ (Embedding.toSVEmbedding α₁) (Embedding.toSVEmbedding α₂)
  · obtain ⟨β, hβ⟩ := h (fun γ ↦ χ (Embedding.toSVEmbedding γ))
    refine ⟨Embedding.toSVEmbedding β, fun α₁ α₂ ↦ ?_⟩
    have hc (α : A ↪ˢᵛ[L] B) :
        Embedding.toSVEmbedding (β.comp (svEmbeddingEquivEmbedding α)) =
          (Embedding.toSVEmbedding β).comp α := SVEmbedding.ext fun _ ↦ rfl
    rw [← hc α₁, ← hc α₂]
    exact hβ (svEmbeddingEquivEmbedding α₁) (svEmbeddingEquivEmbedding α₂)

/-- Triviality of `PartitionArrow` for `r ≤ 1` colors whenever `B` embeds into `C`. -/
theorem PartitionArrow.of_le_one {r : ℕ} (hr : r ≤ 1) (hBC : Nonempty (B ↪[L] C)) :
    PartitionArrow L A B C r := by
  obtain ⟨β⟩ := hBC; have := Fin.subsingleton_iff_le_one.mpr hr
  exact fun _ ↦ ⟨β, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Color monotonicity of `PartitionArrow`. -/
theorem PartitionArrow.mono_colors {r' r : ℕ} (hr : r' ≤ r) (h : PartitionArrow L A B C r) :
    PartitionArrow L A B C r' := fun χ ↦
  let ⟨β, hβ⟩ := h (fun γ ↦ Fin.castLE hr (χ γ))
  ⟨β, fun α₁ α₂ ↦ Fin.castLE_injective hr (hβ α₁ α₂)⟩

/-- Upward functoriality of `PartitionArrow` in the host structure `C`. -/
theorem PartitionArrow.of_embedding_right {r : ℕ} (e : C ↪[L] D)
    (h : PartitionArrow L A B C r) : PartitionArrow L A B D r :=
  RelPartitionArrow.of_embedding_right e h

/-- Downward functoriality of `PartitionArrow` in the target structure `B`. -/
theorem PartitionArrow.of_embedding_left {B' : Type w₅} [L.Structure B'] {r : ℕ}
    (e : B' ↪[L] B) (h : PartitionArrow L A B C r) : PartitionArrow L A B' C r :=
  RelPartitionArrow.of_embedding_left e h

/-- Composition of `PartitionArrow`: `C → (B)^A_r` and `D → (C)^A_r` imply `D → (B)^A_r`. -/
theorem PartitionArrow.trans_target {r : ℕ} (hBC : PartitionArrow L A B C r)
    (hCD : PartitionArrow L A C D r) : PartitionArrow L A B D r := fun χ ↦ by
  obtain ⟨γ, _⟩ := hCD χ; obtain ⟨β, hβ⟩ := hBC (fun δ ↦ χ (γ.comp δ))
  exact ⟨γ.comp β, fun α₁ α₂ ↦ by simpa [Embedding.comp_assoc] using hβ α₁ α₂⟩

/-- Transport of `PartitionArrow` across ordinary `L`-equivalences on all three structures. -/
theorem PartitionArrow.of_equiv {A' : Type w₄} {B' : Type w₅} {C' : Type w₆}
    [L.Structure A'] [L.Structure B'] [L.Structure C'] {r : ℕ}
    (eA : A ≃[L] A') (eB : B ≃[L] B') (eC : C ≃[L] C')
    (h : PartitionArrow L A B C r) : PartitionArrow L A' B' C' r :=
  RelPartitionArrow.of_equiv eA eB eC h

/-- Invariance of `PartitionArrow` under ordinary `L`-equivalences. -/
theorem PartitionArrow.congr {A' : Type w₄} {B' : Type w₅} {C' : Type w₆}
    [L.Structure A'] [L.Structure B'] [L.Structure C'] {r : ℕ}
    (eA : A ≃[L] A') (eB : B ≃[L] B') (eC : C ≃[L] C') :
    PartitionArrow L A B C r ↔ PartitionArrow L A' B' C' r :=
  relPartitionArrow_congr eA eB eC
end OrdinaryPartitionArrows

section RamseyClasses
variable {L : Language.{u, v}}

/-- A class `K` of bundled set-valued `L`-structures is a Ramsey class if for every `r ≥ 2` and
all `A, B ∈ K`, there exists `C ∈ K` witnessing `SVPartitionArrow L A B C r`. -/
@[expose] def IsSVRamseyClass (K : Set (Bundled.{w} (SetValuedStructure L))) : Prop :=
  ∀ ⦃r : ℕ⦄, 2 ≤ r → ∀ ⦃A : Bundled.{w} (SetValuedStructure L)⦄, A ∈ K →
    ∀ ⦃B : Bundled.{w} (SetValuedStructure L)⦄, B ∈ K →
      ∃ C ∈ K, SVPartitionArrow L A B C r

theorem isSVRamseyClass_def (K : Set (Bundled.{w} (SetValuedStructure L))) :
    IsSVRamseyClass K = ∀ ⦃r : ℕ⦄, 2 ≤ r →
      ∀ ⦃A : Bundled.{w} (SetValuedStructure L)⦄, A ∈ K →
        ∀ ⦃B : Bundled.{w} (SetValuedStructure L)⦄, B ∈ K →
          ∃ C ∈ K, SVPartitionArrow L A B C r := rfl

@[grind =] theorem isSVRamseyClass_iff {K : Set (Bundled.{w} (SetValuedStructure L))} :
    IsSVRamseyClass K ↔ ∀ ⦃r : ℕ⦄, 2 ≤ r →
      ∀ ⦃A : Bundled.{w} (SetValuedStructure L)⦄, A ∈ K →
        ∀ ⦃B : Bundled.{w} (SetValuedStructure L)⦄, B ∈ K →
          ∃ C ∈ K, SVPartitionArrow L A B C r := Iff.rfl

/-- A class `K` of bundled ordinary `L`-structures is a Ramsey class if for every `r ≥ 2` and all
`A, B ∈ K`, there exists `C ∈ K` witnessing `PartitionArrow L A B C r`. -/
@[expose] def IsRamseyClass (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ ⦃r : ℕ⦄, 2 ≤ r → ∀ ⦃A : Bundled.{w} L.Structure⦄, A ∈ K →
    ∀ ⦃B : Bundled.{w} L.Structure⦄, B ∈ K → ∃ C ∈ K, PartitionArrow L A B C r

theorem isRamseyClass_def (K : Set (Bundled.{w} L.Structure)) :
    IsRamseyClass K = ∀ ⦃r : ℕ⦄, 2 ≤ r →
      ∀ ⦃A : Bundled.{w} L.Structure⦄, A ∈ K →
        ∀ ⦃B : Bundled.{w} L.Structure⦄, B ∈ K →
          ∃ C ∈ K, PartitionArrow L A B C r := rfl

@[grind =] theorem isRamseyClass_iff {K : Set (Bundled.{w} L.Structure)} :
    IsRamseyClass K ↔ ∀ ⦃r : ℕ⦄, 2 ≤ r →
      ∀ ⦃A : Bundled.{w} L.Structure⦄, A ∈ K →
        ∀ ⦃B : Bundled.{w} L.Structure⦄, B ∈ K →
          ∃ C ∈ K, PartitionArrow L A B C r := Iff.rfl

/-- Canonical embedding of bundled ordinary `L`-structures into bundled set-valued `L`-structures
via singleton function interpretations. -/
@[expose] def toSetValuedBundled (M : Bundled.{w} L.Structure) :
    Bundled.{w} (SetValuedStructure L) :=
  ⟨M, Structure.toSetValuedStructure L M⟩

@[simp] theorem coe_toSetValuedBundled (M : Bundled.{w} L.Structure) :
    (toSetValuedBundled M : Type w) = M := rfl

/-- `toSetValuedBundled` is injective on bundled `L`-structures. -/
theorem toSetValuedBundled_injective :
    Function.Injective (toSetValuedBundled.{u, v, w} (L := L)) := by
  rintro ⟨M, inst₁⟩ ⟨N, inst₂⟩ h; obtain rfl : M = N := congrArg Bundled.α h
  have hs : @Structure.toSetValuedStructure L M inst₁ =
      @Structure.toSetValuedStructure L M inst₂ := eq_of_heq (Bundled.mk.inj h).2
  congr; ext n f x
  · exact Set.singleton_eq_singleton_iff.mp
      (congrFun (congrFun (congrArg (@SetValuedStructure.svFunMap L M · n) hs) f) x)
  · exact iff_of_eq
      (congrFun (congrFun (congrArg (@SetValuedStructure.svRelMap L M · n) hs) f) x)

theorem svPartitionArrow_toSetValuedBundled_iff
    {A B C : Bundled.{w} L.Structure} {r : ℕ} :
    SVPartitionArrow L (toSetValuedBundled A) (toSetValuedBundled B) (toSetValuedBundled C) r ↔
      PartitionArrow L A B C r :=
  @svPartitionArrow_toSetValuedStructure_iff L A B C A.str B.str C.str r

theorem isSVRamseyClass_image_toSetValuedBundled_iff {K : Set (Bundled.{w} L.Structure)} :
    IsSVRamseyClass (toSetValuedBundled '' K) ↔ IsRamseyClass K := by
  refine ⟨fun h r hr A hA B hB ↦ ?_, ?_⟩
  · obtain ⟨_, ⟨C, hC, rfl⟩, harrow⟩ := h hr ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨C, hC, svPartitionArrow_toSetValuedBundled_iff.mp harrow⟩
  · rintro h r hr _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩; obtain ⟨C, hC, harrow⟩ := h hr hA hB
    exact ⟨toSetValuedBundled C, ⟨C, hC, rfl⟩,
      svPartitionArrow_toSetValuedBundled_iff.mpr harrow⟩
end RamseyClasses

/-! ### 2. Set-Valued Amalgamation Properties and Nešetřil's Theorem -/

section Amalgamation
variable {L : Language.{u, v}}

/-- A class `K` of bundled set-valued `L`-structures is hereditary if every finitely generated
set-valued `L`-structure embedding into a member of `K` also belongs to `K`. -/
@[expose] def SVHereditary (K : Set (Bundled.{w} (SetValuedStructure L))) : Prop :=
  ∀ M : Bundled.{w} (SetValuedStructure L), M ∈ K →
    ∀ N : Bundled.{w} (SetValuedStructure L), IsSVFinitelyGenerated L N →
      Nonempty (N ↪ˢᵛ[L] M) → N ∈ K

theorem svHereditary_def (K : Set (Bundled.{w} (SetValuedStructure L))) :
    SVHereditary K = ∀ M : Bundled.{w} (SetValuedStructure L), M ∈ K →
      ∀ N : Bundled.{w} (SetValuedStructure L), IsSVFinitelyGenerated L N →
        Nonempty (N ↪ˢᵛ[L] M) → N ∈ K := rfl

@[grind =] theorem svHereditary_iff {K : Set (Bundled.{w} (SetValuedStructure L))} :
    SVHereditary K ↔ ∀ M : Bundled.{w} (SetValuedStructure L), M ∈ K →
      ∀ N : Bundled.{w} (SetValuedStructure L), IsSVFinitelyGenerated L N →
        Nonempty (N ↪ˢᵛ[L] M) → N ∈ K := Iff.rfl

/-- A class `K` of bundled set-valued `L`-structures has the joint embedding property if any two
members of `K` embed into a common member of `K`. -/
@[expose] def SVJointEmbedding (K : Set (Bundled.{w} (SetValuedStructure L))) : Prop :=
  DirectedOn (fun M N : Bundled.{w} (SetValuedStructure L) ↦ Nonempty (M ↪ˢᵛ[L] N)) K

theorem svJointEmbedding_def (K : Set (Bundled.{w} (SetValuedStructure L))) :
    SVJointEmbedding K = DirectedOn
      (fun M N : Bundled.{w} (SetValuedStructure L) ↦ Nonempty (M ↪ˢᵛ[L] N)) K := rfl

@[grind =] theorem svJointEmbedding_iff {K : Set (Bundled.{w} (SetValuedStructure L))} :
    SVJointEmbedding K ↔ ∀ M ∈ K, ∀ N ∈ K,
      ∃ P ∈ K, Nonempty (M ↪ˢᵛ[L] P) ∧ Nonempty (N ↪ˢᵛ[L] P) := Iff.rfl

/-- A class `K` of bundled set-valued `L`-structures has the amalgamation property if any span of
embeddings in `K` completes to a commuting square in `K`. -/
@[expose] def SVAmalgamation (K : Set (Bundled.{w} (SetValuedStructure L))) : Prop :=
  ∀ (A B₁ B₂ : Bundled.{w} (SetValuedStructure L))
    (α₁ : A ↪ˢᵛ[L] B₁) (α₂ : A ↪ˢᵛ[L] B₂),
    A ∈ K → B₁ ∈ K → B₂ ∈ K →
    ∃ (C : Bundled.{w} (SetValuedStructure L))
      (η₁ : B₁ ↪ˢᵛ[L] C) (η₂ : B₂ ↪ˢᵛ[L] C), C ∈ K ∧ η₁.comp α₁ = η₂.comp α₂

theorem svAmalgamation_def (K : Set (Bundled.{w} (SetValuedStructure L))) :
    SVAmalgamation K = ∀ (A B₁ B₂ : Bundled.{w} (SetValuedStructure L))
      (α₁ : A ↪ˢᵛ[L] B₁) (α₂ : A ↪ˢᵛ[L] B₂),
      A ∈ K → B₁ ∈ K → B₂ ∈ K →
      ∃ (C : Bundled.{w} (SetValuedStructure L))
        (η₁ : B₁ ↪ˢᵛ[L] C) (η₂ : B₂ ↪ˢᵛ[L] C), C ∈ K ∧ η₁.comp α₁ = η₂.comp α₂ := rfl

@[grind =] theorem svAmalgamation_iff {K : Set (Bundled.{w} (SetValuedStructure L))} :
    SVAmalgamation K ↔ ∀ (A B₁ B₂ : Bundled.{w} (SetValuedStructure L))
      (α₁ : A ↪ˢᵛ[L] B₁) (α₂ : A ↪ˢᵛ[L] B₂),
      A ∈ K → B₁ ∈ K → B₂ ∈ K →
      ∃ (C : Bundled.{w} (SetValuedStructure L))
        (η₁ : B₁ ↪ˢᵛ[L] C) (η₂ : B₂ ↪ˢᵛ[L] C), C ∈ K ∧ η₁.comp α₁ = η₂.comp α₂ := Iff.rfl

/-- **Nešetřil's amalgamation theorem (set-valued structures)**: every set-valued Ramsey class
with the joint embedding property satisfies the amalgamation property (without finiteness). -/
theorem IsSVRamseyClass.svAmalgamation_of_svJointEmbedding
    {K : Set (Bundled.{w} (SetValuedStructure L))} (hjep : SVJointEmbedding K)
    (hram : IsSVRamseyClass K) : SVAmalgamation K := by
  classical
  intro A B₁ B₂ α₁ α₂ hA hB₁ hB₂
  obtain ⟨B, hBK, ⟨γ₁⟩, ⟨γ₂⟩⟩ := hjep B₁ hB₁ B₂ hB₂
  obtain ⟨C, hCK, harrow⟩ := hram (le_refl 2) hA hBK
  let χ : (A ↪ˢᵛ[L] C) → Fin 2 :=
    fun δ ↦ if ∃ η₁ : B₁ ↪ˢᵛ[L] C, η₁.comp α₁ = δ then 0 else 1
  obtain ⟨β, hβ⟩ := harrow χ
  have hcol₁ : χ (β.comp (γ₁.comp α₁)) = 0 := by
    have hex : ∃ η₁ : B₁ ↪ˢᵛ[L] C, η₁.comp α₁ = β.comp (γ₁.comp α₁) :=
      ⟨β.comp γ₁, rfl⟩
    simp [χ, hex]
  have hcol₂ : χ (β.comp (γ₂.comp α₂)) = 0 :=
    (hβ (γ₂.comp α₂) (γ₁.comp α₁)).trans hcol₁
  have hex₂ : ∃ η₁ : B₁ ↪ˢᵛ[L] C, η₁.comp α₁ = β.comp (γ₂.comp α₂) := by
    by_contra hne; have h1 : χ (β.comp (γ₂.comp α₂)) = 1 := by simp [χ, hne]
    exact absurd (hcol₂.symm.trans h1) (by decide)
  obtain ⟨η₁, hη₁⟩ := hex₂; exact ⟨C, η₁, β.comp γ₂, hCK, hη₁⟩

/-- **Nešetřil's amalgamation theorem (ordinary structures)**: every Ramsey class of ordinary
`L`-structures with the joint embedding property satisfies the amalgamation property. -/
theorem IsRamseyClass.amalgamation_of_jointEmbedding {K : Set (Bundled.{w} L.Structure)}
    (hjep : JointEmbedding K) (hram : IsRamseyClass K) : Amalgamation K := by
  have hjep' : SVJointEmbedding (toSetValuedBundled '' K) := by
    rintro _ ⟨M, hM, rfl⟩ _ ⟨N, hN, rfl⟩
    obtain ⟨P, hP, ⟨eM⟩, ⟨eN⟩⟩ := hjep M hM N hN
    exact ⟨toSetValuedBundled P, ⟨P, hP, rfl⟩,
      ⟨Embedding.toSVEmbedding (M := M) (N := P) eM⟩,
      ⟨Embedding.toSVEmbedding (M := N) (N := P) eN⟩⟩
  have hamalg :=
    (isSVRamseyClass_image_toSetValuedBundled_iff.mpr hram).svAmalgamation_of_svJointEmbedding hjep'
  intro A B₁ B₂ α₁ α₂ hA hB₁ hB₂
  obtain ⟨_, η₁, η₂, ⟨C, hCK, rfl⟩, hcomm⟩ :=
    hamalg (toSetValuedBundled A) (toSetValuedBundled B₁) (toSetValuedBundled B₂)
      (Embedding.toSVEmbedding (M := A) (N := B₁) α₁)
      (Embedding.toSVEmbedding (M := A) (N := B₂) α₂)
      ⟨A, hA, rfl⟩ ⟨B₁, hB₁, rfl⟩ ⟨B₂, hB₂, rfl⟩
  exact ⟨C, svEmbeddingEquivEmbedding η₁, svEmbeddingEquivEmbedding η₂, hCK,
    Embedding.ext fun x ↦ DFunLike.congr_fun hcomm x⟩

/-- Every nonempty, essentially countable, finitely generated, hereditary Ramsey class with the
joint embedding property is a Fraïssé class. -/
theorem IsRamseyClass.isFraisse {K : Set (Bundled.{w} L.Structure)} (hne : K.Nonempty)
    (hfg : ∀ M : Bundled.{w} L.Structure, M ∈ K → Structure.FG L M)
    (hcnt : (Quotient.mk' '' K).Countable) (hher : Hereditary K)
    (hjep : JointEmbedding K) (hram : IsRamseyClass K) : IsFraisse K :=
  ⟨hne, hfg, hcnt, hher, hjep, hram.amalgamation_of_jointEmbedding hjep⟩
end Amalgamation

/-! ### 3. Homomorphism-Embedding Completion Transfer and Locally Finite Subclasses -/

section CompletionTransfer
variable {L : Language.{u, v}} {A : Type w₁} {B : Type w₂} {C : Type w₃} {C' : Type w₄}
  [SetValuedStructure L A] [SetValuedStructure L B]
  [SetValuedStructure L C] [SetValuedStructure L C']

/-- Composing a homomorphism-embedding `f : C →ˢᵛ[L] C'` with `α : A ↪ˢᵛ[L] C` from an
irreducible set-valued structure `A` yields a set-valued embedding `A ↪ˢᵛ[L] C'`. -/
@[expose] def SVHom.IsHomEmbedding.compSVEmbedding {f : C →ˢᵛ[L] C'} (hf : f.IsHomEmbedding)
    (hA : SetValuedStructure.IsIrreducible L A) (α : A ↪ˢᵛ[L] C) : A ↪ˢᵛ[L] C' :=
  have hx := (SVHom.isHomEmbedding_iff f).mp hf α.range
    ((SVEmbedding.isIrreducible_range_iff α).mpr hA)
  { toFun := f ∘ α
    inj' := fun x y hxy ↦
      α.injective (Subtype.ext_iff.mp (hx.1 (α.equivRange x) (α.equivRange y) hxy))
    map_rel_iff' := fun R x ↦
      ⟨fun hr ↦ (α.map_rel_iff R x).mp (hx.2.1 R (α.equivRange ∘ x) hr),
       fun hr ↦ f.map_rel R ((α.map_rel_iff R x).mpr hr)⟩
    map_fun_image' := fun F x ↦ by
      change (f ∘ α) '' SetValuedStructure.svFunMap F x =
        SetValuedStructure.svFunMap F (f ∘ α ∘ x)
      rw [Set.image_comp, α.map_fun_image F x]; exact hx.2.2 F (α.equivRange ∘ x) }

@[simp, grind =] theorem SVHom.IsHomEmbedding.compSVEmbedding_apply {f : C →ˢᵛ[L] C'}
    (hf : f.IsHomEmbedding) (hA : SetValuedStructure.IsIrreducible L A)
    (α : A ↪ˢᵛ[L] C) (x : A) : hf.compSVEmbedding hA α x = f (α x) := rfl

@[simp] theorem SVHom.IsHomEmbedding.coe_compSVEmbedding {f : C →ˢᵛ[L] C'}
    (hf : f.IsHomEmbedding) (hA : SetValuedStructure.IsIrreducible L A) (α : A ↪ˢᵛ[L] C) :
    (hf.compSVEmbedding hA α : A → C') = f ∘ α := rfl

theorem SVHom.IsHomEmbedding.compSVEmbedding_comp {f : C →ˢᵛ[L] C'}
    (hf : f.IsHomEmbedding) (hA : SetValuedStructure.IsIrreducible L A)
    (hB : SetValuedStructure.IsIrreducible L B) (β : B ↪ˢᵛ[L] C) (α : A ↪ˢᵛ[L] B) :
    hf.compSVEmbedding hA (β.comp α) = (hf.compSVEmbedding hB β).comp α := by ext x; rfl

/-- **Completion transfer of partition arrows**: if `A` and `B` are irreducible set-valued
`L`-structures, `C → (B)^A_r`, and `C'` is a completion of `C`, then `C' → (B)^A_r` for every
`r : ℕ`. -/
theorem SVPartitionArrow.of_isCompletion {r : ℕ}
    (hA : SetValuedStructure.IsIrreducible L A) (hB : SetValuedStructure.IsIrreducible L B)
    (harrow : SVPartitionArrow L A B C r) (hcomp : IsCompletion L C C') :
    SVPartitionArrow L A B C' r := by
  obtain ⟨f, hf⟩ := hcomp; intro χ'
  obtain ⟨β, hβ⟩ := harrow (fun α ↦ χ' (hf.compSVEmbedding hA α))
  exact ⟨hf.compSVEmbedding hB β, fun α₁ α₂ ↦ by
    simpa only [← hf.compSVEmbedding_comp hA hB β] using hβ α₁ α₂⟩
end CompletionTransfer

section LocallyFiniteSubclass

/-- `K` is a **locally finite subclass** of `R` (`IsLocallyFiniteSubclass L K R`) if `K ⊆ R` and
for every `B ∈ K` and `C₀ ∈ R` there exists `n : ℕ` such that every finite set-valued
`L`-structure `C` admitting `C₀` as a completion, having every irreducible substructure covered by
an embedded copy of `B`, and having a completion in `K` for every substructure of size `≤ n`,
itself admits a completion in `K`. -/
@[expose] def IsLocallyFiniteSubclass (L : Language.{u, v})
    (K R : Set (Bundled.{w} (SetValuedStructure L))) : Prop :=
  K ⊆ R ∧ ∀ B ∈ K, ∀ C₀ ∈ R, ∃ n : ℕ,
    ∀ C : Bundled.{w} (SetValuedStructure L), Finite C → IsCompletion L C C₀ →
      (∀ S : SVSubstructure L C, S.IsIrreducible →
        ∃ f : B ↪ˢᵛ[L] C, (S : Set C) ⊆ Set.range f) →
      (∀ S : SVSubstructure L C, Nat.card S ≤ n → ∃ D ∈ K, IsCompletion L S D) →
      ∃ C' ∈ K, IsCompletion L C C'

theorem isLocallyFiniteSubclass_def (L : Language.{u, v})
    (K R : Set (Bundled.{w} (SetValuedStructure L))) :
    IsLocallyFiniteSubclass L K R =
      (K ⊆ R ∧ ∀ B ∈ K, ∀ C₀ ∈ R, ∃ n : ℕ,
        ∀ C : Bundled.{w} (SetValuedStructure L), Finite C → IsCompletion L C C₀ →
          (∀ S : SVSubstructure L C, S.IsIrreducible →
            ∃ f : B ↪ˢᵛ[L] C, (S : Set C) ⊆ Set.range f) →
          (∀ S : SVSubstructure L C, Nat.card S ≤ n → ∃ D ∈ K, IsCompletion L S D) →
          ∃ C' ∈ K, IsCompletion L C C') := rfl

@[grind =] theorem isLocallyFiniteSubclass_iff {L : Language.{u, v}}
    {K R : Set (Bundled.{w} (SetValuedStructure L))} :
    IsLocallyFiniteSubclass L K R ↔
      K ⊆ R ∧ ∀ B ∈ K, ∀ C₀ ∈ R, ∃ n : ℕ,
        ∀ C : Bundled.{w} (SetValuedStructure L), Finite C → IsCompletion L C C₀ →
          (∀ S : SVSubstructure L C, S.IsIrreducible →
            ∃ f : B ↪ˢᵛ[L] C, (S : Set C) ⊆ Set.range f) →
          (∀ S : SVSubstructure L C, Nat.card S ≤ n → ∃ D ∈ K, IsCompletion L S D) →
          ∃ C' ∈ K, IsCompletion L C C' := Iff.rfl

/-- Every class `R` of bundled set-valued structures is trivially a locally finite subclass of
itself (witnessed by `n = 0`, using `C₀ ∈ R` directly). -/
theorem IsLocallyFiniteSubclass.refl (L : Language.{u, v})
    (R : Set (Bundled.{w} (SetValuedStructure L))) : IsLocallyFiniteSubclass L R R :=
  ⟨Set.Subset.rfl, fun _ _ C₀ hC₀ ↦
    ⟨0, fun _ _ hcomp _ _ ↦ ⟨C₀, hC₀, hcomp⟩⟩⟩

/-- Downward monotonicity in the ambient class: if `K` is a locally finite subclass of `R` and
`K ⊆ R' ⊆ R`, then `K` is a locally finite subclass of `R'`. -/
theorem IsLocallyFiniteSubclass.mono_ambient {L : Language.{u, v}}
    {K R' R : Set (Bundled.{w} (SetValuedStructure L))}
    (hKR : IsLocallyFiniteSubclass L K R) (hKR' : K ⊆ R') (hR'R : R' ⊆ R) :
    IsLocallyFiniteSubclass L K R' :=
  ⟨hKR', fun B hB C₀ hC₀ ↦ hKR.2 B hB C₀ (hR'R hC₀)⟩
end LocallyFiniteSubclass

/-! ### 4. Definability and KPT-Free Automorphism-Group Ramsey Transfer -/

/-- An `n`-ary function `F : (Fin n → M) → M` is `∅`-definable in `(M, L)` if its graph
`{(a, b) | F a = b} ⊆ (Fin n ⊕ Unit → M)` is `∅`-definable (`Set.Definable ∅ L`). -/
@[expose] def IsEmptyDefinableFun (L : Language.{u, v}) {M : Type w} [L.Structure M] {n : ℕ}
    (F : (Fin n → M) → M) : Prop :=
  (∅ : Set M).Definable L {v : Fin n ⊕ Unit → M | F (v ∘ Sum.inl) = v (Sum.inr ())}

theorem isEmptyDefinableFun_def (L : Language.{u, v}) {M : Type w} [L.Structure M] {n : ℕ}
    (F : (Fin n → M) → M) : IsEmptyDefinableFun L F =
      (∅ : Set M).Definable L
        {v : Fin n ⊕ Unit → M | F (v ∘ Sum.inl) = v (Sum.inr ())} := rfl

/-- An ordinary `L`-structure `M` is locally finite (`IsLocallyFiniteStructure L M`) if the
substructure closure of every finite subset of `M` is finite. -/
@[expose] def IsLocallyFiniteStructure (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ s : Finset M, (Substructure.closure L (s : Set M) : Set M).Finite

theorem isLocallyFiniteStructure_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsLocallyFiniteStructure L M =
      ∀ s : Finset M, (Substructure.closure L (s : Set M) : Set M).Finite := rfl

/-- Over any relational language, every structure is locally finite. -/
theorem IsLocallyFiniteStructure.of_isRelational (L : Language.{u, v}) [L.IsRelational] (M : Type w)
    [L.Structure M] : IsLocallyFiniteStructure L M := fun s ↦ by
  rw [Substructure.closure_eq_of_isRelational L (s : Set M)]; exact s.finite_toSet

section AutomorphismSingleLang
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Scoped group structure on the first-order automorphism group `M ≃[L] M` by composition.
Activate via `open scoped PaperLib.FirstOrder.Language.AutGroup`. -/
@[expose, instance_reducible]
def Equiv.instGroup : Group (M ≃[L] M) where
  mul g h := g.comp h; one := Language.Equiv.refl L M; inv g := g.symm
  mul_assoc _ _ _ := Language.Equiv.ext fun _ ↦ rfl
  one_mul _ := Language.Equiv.ext fun _ ↦ rfl
  mul_one _ := Language.Equiv.ext fun _ ↦ rfl
  inv_mul_cancel g := Language.Equiv.ext fun x ↦ g.symm_apply_apply x

namespace AutGroup
attribute [scoped instance] PaperLib.FirstOrder.Language.Equiv.instGroup
end AutGroup

open scoped PaperLib.FirstOrder.Language.AutGroup in
@[simp] theorem Equiv.mul_apply (g h : M ≃[L] M) (x : M) : (g * h) x = g (h x) := rfl

open scoped PaperLib.FirstOrder.Language.AutGroup in
@[simp] theorem Equiv.one_apply (x : M) : (1 : M ≃[L] M) x = x := rfl

open scoped PaperLib.FirstOrder.Language.AutGroup in
@[simp] theorem Equiv.inv_apply (g : M ≃[L] M) (x : M) : g⁻¹ x = g.symm x := rfl

@[grind =] theorem isEmptyDefinableFun_iff {n : ℕ} {F : (Fin n → M) → M} :
    IsEmptyDefinableFun L F ↔ ∃ φ : L.Formula (Fin n ⊕ Unit),
      ∀ (a : Fin n → M) (b : M), F a = b ↔ φ.Realize (Sum.elim a (fun _ ↦ b)) := by
  rw [isEmptyDefinableFun_def, Set.empty_definable_iff]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, fun a b ↦ ?_⟩, fun ⟨φ, hφ⟩ ↦ ⟨φ, ?_⟩⟩
  · simpa [Set.mem_ofPred_eq] using Set.ext_iff.mp hφ (Sum.elim a (fun _ ↦ b))
  · ext v; have hv : Sum.elim (v ∘ Sum.inl) (fun _ : Unit ↦ v (Sum.inr ())) = v := by
      funext i; rcases i with i | ⟨⟩ <;> rfl
    simpa [Set.mem_ofPred_eq, hv] using hφ (v ∘ Sum.inl) (v (Sum.inr ()))

/-- Every `L`-automorphism `g : M ≃[L] M` preserves any `∅`-definable relation `s`. -/
theorem Equiv.mem_of_empty_definable {α : Type*} {s : Set (α → M)}
    (hs : (∅ : Set M).Definable L s) (g : M ≃[L] M) (v : α → M) :
    g ∘ v ∈ s ↔ v ∈ s := by
  obtain ⟨φ, rfl⟩ := Set.empty_definable_iff.mp hs; simp [Set.mem_ofPred_eq]

/-- Every `L`-automorphism `g : M ≃[L] M` commutes with any `∅`-definable function `F`. -/
theorem Equiv.map_empty_definableFun {n : ℕ} {F : (Fin n → M) → M}
    (hF : IsEmptyDefinableFun L F) (g : M ≃[L] M) (a : Fin n → M) : F (g ∘ a) = g (F a) := by
  obtain ⟨φ, hφ⟩ := isEmptyDefinableFun_iff.mp hF; rw [hφ (g ∘ a) (g (F a))]
  have hcomp : Sum.elim (g ∘ a) (fun _ : Unit ↦ g (F a)) =
      g ∘ Sum.elim a (fun _ : Unit ↦ F a) := by funext i; rcases i with i | ⟨⟩ <;> rfl
  rw [hcomp, StrongHomClass.realize_formula g φ]; exact (hφ a (F a)).mp rfl

@[grind =] theorem isLocallyFiniteStructure_iff :
    IsLocallyFiniteStructure L M ↔
      ∀ s : Finset M, (Substructure.closure L (s : Set M) : Set M).Finite := Iff.rfl

/-- Every finitely generated substructure of a locally finite `L`-structure is finite. -/
theorem IsLocallyFiniteStructure.finite_of_fg (hlf : IsLocallyFiniteStructure L M)
    {S : L.Substructure M} (hfg : S.FG) : Finite S := by obtain ⟨s, rfl⟩ := hfg; exact hlf s

/-- Every member of `L.age M` for a locally finite structure `M` has a finite carrier. -/
theorem IsLocallyFiniteStructure.finite_of_mem_age (hlf : IsLocallyFiniteStructure L M)
    {A : Bundled.{w} L.Structure} (hA : A ∈ L.age M) : Finite A := by
  obtain ⟨hfg, ⟨e⟩⟩ := hA; have := hlf.finite_of_fg (hfg.range e.toHom)
  exact Finite.of_equiv e.toHom.range e.equivRange.toEquiv.symm
end AutomorphismSingleLang

section AutomorphismDefinable
open scoped PaperLib.FirstOrder.Language.AutGroup
variable {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}} {M : Type w}
  [Language.Structure L₁ M] [Language.Structure L₂ M]

/-- Restrict an `L₂`-automorphism along an expansion `φ : L₁ →ᴸ L₂`. -/
@[expose] def LHom.reductAut (φ : L₁ →ᴸ L₂) [φ.IsExpansionOn M]
    (g : M ≃[L₂] M) : M ≃[L₁] M where
  toEquiv := g.toEquiv
  map_fun' f x := by
    change g (Structure.funMap f x) = Structure.funMap f (g ∘ x)
    rw [← φ.map_onFunction f x, ← φ.map_onFunction f (g ∘ x)]
    exact g.map_fun (φ.onFunction f) x
  map_rel' R x := by
    change Structure.RelMap R (g ∘ x) ↔ Structure.RelMap R x
    rw [← φ.map_onRelation R x, ← φ.map_onRelation R (g ∘ x)]
    exact g.map_rel (φ.onRelation R) x

@[simp] theorem LHom.reductAut_toEquiv (φ : L₁ →ᴸ L₂) [φ.IsExpansionOn M]
    (g : M ≃[L₂] M) : (LHom.reductAut φ g).toEquiv = g.toEquiv := rfl

@[simp] theorem LHom.reductAut_apply (φ : L₁ →ᴸ L₂) [φ.IsExpansionOn M]
    (g : M ≃[L₂] M) (x : M) : LHom.reductAut φ g x = g x := rfl

/-- Lift an `L₁`-automorphism to `L₂` when all `L₂`-symbols are `∅`-definable in `(M, L₁)`. -/
@[expose] def Equiv.liftOfDefinable
    (hfun : ∀ {n : ℕ} (F : L₂.Functions n),
      IsEmptyDefinableFun L₁ (@Structure.funMap L₂ M _ n F))
    (hrel : ∀ {n : ℕ} (R : L₂.Relations n),
      (∅ : Set M).Definable L₁ {x : Fin n → M | @Structure.RelMap L₂ M _ n R x})
    (g : M ≃[L₁] M) : M ≃[L₂] M where
  toEquiv := g.toEquiv
  map_fun' F x := (Equiv.map_empty_definableFun (hfun F) g x).symm
  map_rel' R x := Equiv.mem_of_empty_definable (hrel R) g x

@[simp] theorem Equiv.liftOfDefinable_toEquiv
    (hfun : ∀ {n : ℕ} (F : L₂.Functions n),
      IsEmptyDefinableFun L₁ (@Structure.funMap L₂ M _ n F))
    (hrel : ∀ {n : ℕ} (R : L₂.Relations n),
      (∅ : Set M).Definable L₁ {x : Fin n → M | @Structure.RelMap L₂ M _ n R x})
    (g : M ≃[L₁] M) : (Equiv.liftOfDefinable hfun hrel g).toEquiv = g.toEquiv := rfl

@[simp] theorem Equiv.liftOfDefinable_apply
    (hfun : ∀ {n : ℕ} (F : L₂.Functions n),
      IsEmptyDefinableFun L₁ (@Structure.funMap L₂ M _ n F))
    (hrel : ∀ {n : ℕ} (R : L₂.Relations n),
      (∅ : Set M).Definable L₁ {x : Fin n → M | @Structure.RelMap L₂ M _ n R x})
    (g : M ≃[L₁] M) (x : M) : Equiv.liftOfDefinable hfun hrel g x = g x := rfl

/-- **Equality of permutation automorphism groups for definable expansions**: if `M` expands
`(M, L₁)` along `φ : L₁ →ᴸ L₂` by `∅`-definable symbols, then `e : M ≃ M` underlies an
`L₁`-automorphism iff it underlies an `L₂`-automorphism. -/
theorem aut_eq_of_definable (φ : L₁ →ᴸ L₂) [φ.IsExpansionOn M]
    (hfun : ∀ {n : ℕ} (F : L₂.Functions n),
      IsEmptyDefinableFun L₁ (@Structure.funMap L₂ M _ n F))
    (hrel : ∀ {n : ℕ} (R : L₂.Relations n),
      (∅ : Set M).Definable L₁ {x : Fin n → M | @Structure.RelMap L₂ M _ n R x})
    (e : M ≃ M) :
    (∃ g₁ : M ≃[L₁] M, g₁.toEquiv = e) ↔ (∃ g₂ : M ≃[L₂] M, g₂.toEquiv = e) :=
  ⟨fun ⟨g₁, hg₁⟩ ↦ ⟨Equiv.liftOfDefinable hfun hrel g₁, hg₁⟩,
   fun ⟨g₂, hg₂⟩ ↦ ⟨LHom.reductAut φ g₂, hg₂⟩⟩

/-- Group isomorphism `(M ≃[L₁] M) ≃* (M ≃[L₂] M)` over `M ≃ M` for `∅`-definable expansions
along `φ : L₁ →ᴸ L₂`. -/
@[expose] def autMulEquivOfDefinable (φ : L₁ →ᴸ L₂) [φ.IsExpansionOn M]
    (hfun : ∀ {n : ℕ} (F : L₂.Functions n),
      IsEmptyDefinableFun L₁ (@Structure.funMap L₂ M _ n F))
    (hrel : ∀ {n : ℕ} (R : L₂.Relations n),
      (∅ : Set M).Definable L₁ {x : Fin n → M | @Structure.RelMap L₂ M _ n R x}) :
    (M ≃[L₁] M) ≃* (M ≃[L₂] M) where
  toFun := Equiv.liftOfDefinable hfun hrel; invFun := LHom.reductAut φ
  left_inv _ := Language.Equiv.ext fun _ ↦ rfl
  right_inv _ := Language.Equiv.ext fun _ ↦ rfl
  map_mul' _ _ := Language.Equiv.ext fun _ ↦ rfl

@[simp, grind =] theorem autMulEquivOfDefinable_apply (φ : L₁ →ᴸ L₂) [φ.IsExpansionOn M]
    (hfun : ∀ {n : ℕ} (F : L₂.Functions n),
      IsEmptyDefinableFun L₁ (@Structure.funMap L₂ M _ n F))
    (hrel : ∀ {n : ℕ} (R : L₂.Relations n),
      (∅ : Set M).Definable L₁ {x : Fin n → M | @Structure.RelMap L₂ M _ n R x})
    (g : M ≃[L₁] M) (x : M) : autMulEquivOfDefinable φ hfun hrel g x = g x := rfl

@[simp, grind =] theorem autMulEquivOfDefinable_symm_apply (φ : L₁ →ᴸ L₂)
    [φ.IsExpansionOn M]
    (hfun : ∀ {n : ℕ} (F : L₂.Functions n),
      IsEmptyDefinableFun L₁ (@Structure.funMap L₂ M _ n F))
    (hrel : ∀ {n : ℕ} (R : L₂.Relations n),
      (∅ : Set M).Definable L₁ {x : Fin n → M | @Structure.RelMap L₂ M _ n R x})
    (g : M ≃[L₂] M) (x : M) : (autMulEquivOfDefinable φ hfun hrel).symm g x = g x := rfl

private noncomputable def restrictAutToSubstructures (hUH₁ : L₁.IsUltrahomogeneous M)
    (haut : ∀ e : M ≃ M, (∃ g₁ : M ≃[L₁] M, g₁.toEquiv = e) →
      ∃ g₂ : M ≃[L₂] M, g₂.toEquiv = e)
    {A₂ : L₂.Substructure M} {A₁ C₁ : L₁.Substructure M} {C₂ : L₂.Substructure M}
    (hA₁_fg : A₁.FG) (hAA : (A₂ : Set M) ⊆ A₁) (hCC : (C₁ : Set M) ⊆ C₂)
    (α₁ : A₁ ↪[L₁] C₁) : A₂ ↪[L₂] C₂ :=
  have hex : ∃ g₂ : M ≃[L₂] M, ∀ x : A₂, g₂ x = (α₁ ⟨x.val, hAA x.property⟩ : M) := by
    obtain ⟨g₁, hg₁⟩ := hUH₁ A₁ hA₁_fg (C₁.subtype.comp α₁)
    obtain ⟨g₂, hg₂⟩ := haut g₁.toEquiv ⟨g₁, rfl⟩
    exact ⟨g₂, fun x ↦ (DFunLike.congr_fun hg₂ x.val).trans
      (DFunLike.congr_fun hg₁ ⟨x.val, hAA x.property⟩).symm⟩
  ((Classical.choose hex).toEmbedding.comp A₂.subtype).codRestrict C₂ fun x ↦ by
    change Classical.choose hex x ∈ C₂
    rw [Classical.choose_spec hex x]; exact hCC (α₁ ⟨x.val, hAA x.property⟩).property

private theorem restrictAutToSubstructures_apply (hUH₁ : L₁.IsUltrahomogeneous M)
    (haut : ∀ e : M ≃ M, (∃ g₁ : M ≃[L₁] M, g₁.toEquiv = e) →
      ∃ g₂ : M ≃[L₂] M, g₂.toEquiv = e)
    {A₂ : L₂.Substructure M} {A₁ C₁ : L₁.Substructure M} {C₂ : L₂.Substructure M}
    (hA₁_fg : A₁.FG) (hAA : (A₂ : Set M) ⊆ A₁) (hCC : (C₁ : Set M) ⊆ C₂)
    (α₁ : A₁ ↪[L₁] C₁) (x : A₂) :
    (restrictAutToSubstructures hUH₁ haut hA₁_fg hAA hCC α₁ x : M) =
      α₁ ⟨x.val, hAA x.property⟩ := by
  have hex : ∃ g₂ : M ≃[L₂] M, ∀ y : A₂, g₂ y = (α₁ ⟨y.val, hAA y.property⟩ : M) := by
    obtain ⟨g₁, hg₁⟩ := hUH₁ A₁ hA₁_fg (C₁.subtype.comp α₁)
    obtain ⟨g₂, hg₂⟩ := haut g₁.toEquiv ⟨g₁, rfl⟩
    exact ⟨g₂, fun y ↦ (DFunLike.congr_fun hg₂ y.val).trans
      (DFunLike.congr_fun hg₁ ⟨y.val, hAA y.property⟩).symm⟩
  exact Classical.choose_spec hex x

/-- **KPT-free hull-based Ramsey witness transfer**: if `M` is ultrahomogeneous in `L₁` and `L₂`
with the same permutation automorphism group, `A₂, B₂` are `L₂`-finitely generated with
`L₁`-finitely generated `L₁`-closures `A₁, B₁`, and `C₁` satisfies
`PartitionArrow L₁ A₁ B₁ C₁ r`, then `closure L₂ C₁` satisfies
`PartitionArrow L₂ A₂ B₂ (closure L₂ C₁) r`. -/
theorem ramsey_witness_transfer (hUH₁ : L₁.IsUltrahomogeneous M)
    (hUH₂ : L₂.IsUltrahomogeneous M)
    (haut : ∀ e : M ≃ M, (∃ g₁ : M ≃[L₁] M, g₁.toEquiv = e) ↔
      ∃ g₂ : M ≃[L₂] M, g₂.toEquiv = e)
    {A₂ B₂ : L₂.Substructure M} (hA₂_fg : A₂.FG)
    (hA₁_fg : (Substructure.closure L₁ (A₂ : Set M)).FG)
    (hB₁_fg : (Substructure.closure L₁ (B₂ : Set M)).FG)
    {C₁ : L₁.Substructure M} {r : ℕ}
    (harrow : PartitionArrow L₁ (Substructure.closure L₁ (A₂ : Set M))
      (Substructure.closure L₁ (B₂ : Set M)) C₁ r) :
    PartitionArrow L₂ A₂ B₂ (Substructure.closure L₂ (C₁ : Set M)) r := by
  classical
  let A₁ := Substructure.closure L₁ (A₂ : Set M)
  let B₁ := Substructure.closure L₁ (B₂ : Set M)
  let C₂ := Substructure.closure L₂ (C₁ : Set M)
  have hAA : (A₂ : Set M) ⊆ A₁ := Substructure.subset_closure
  have hBB : (B₂ : Set M) ⊆ B₁ := Substructure.subset_closure
  have hCC : (C₁ : Set M) ⊆ C₂ := Substructure.subset_closure
  intro χ₂
  obtain ⟨β₁, hβ₁⟩ := harrow fun α₁ ↦
    χ₂ (restrictAutToSubstructures hUH₁ (fun e h ↦ (haut e).mp h) hA₁_fg hAA hCC α₁)
  let β₂ := restrictAutToSubstructures hUH₁ (fun e h ↦ (haut e).mp h) hB₁_fg hBB hCC β₁
  refine ⟨β₂, fun α₂ α₂' ↦ ?_⟩
  have hlift (α : A₂ ↪[L₂] B₂) : ∃ α_ext : A₁ ↪[L₁] B₁,
      β₂.comp α = restrictAutToSubstructures hUH₁ (fun e h ↦ (haut e).mp h)
        hA₁_fg hAA hCC (β₁.comp α_ext) := by
    obtain ⟨g₂, hg₂⟩ := hUH₂ A₂ hA₂_fg (B₂.subtype.comp α)
    obtain ⟨g₁, hg₁⟩ := (haut g₂.toEquiv).mpr ⟨g₂, rfl⟩
    have hagree (x : A₂) : g₁ x = (α x : M) :=
      (DFunLike.congr_fun hg₁ x.val).trans (DFunLike.congr_fun hg₂ x).symm
    have hle : A₁ ≤ B₁.comap g₁.toHom := Substructure.closure_le.mpr fun x hx ↦ by
      change g₁ x ∈ B₁; rw [hagree ⟨x, hx⟩]; exact hBB (α ⟨x, hx⟩).property
    refine ⟨(g₁.toEmbedding.comp A₁.subtype).codRestrict B₁
      (fun y ↦ by change g₁ y ∈ B₁; exact hle y.property), ?_⟩
    ext x
    rw [Embedding.comp_apply, restrictAutToSubstructures_apply, restrictAutToSubstructures_apply,
      Embedding.comp_apply]
    exact congrArg Subtype.val (congrArg β₁ (Subtype.ext (hagree x).symm))
  obtain ⟨α_ext, hα⟩ := hlift α₂; obtain ⟨α_ext', hα'⟩ := hlift α₂'
  rw [hα, hα']; exact hβ₁ α_ext α_ext'

/-- Asymmetric class-level Ramsey transfer from `L₁.age M` to `L₂.age M` when `M` is locally
finite and ultrahomogeneous in both languages and shares the same permutation automorphism group. -/
theorem IsRamseyClass.age_of_aut_eq (hUH₁ : L₁.IsUltrahomogeneous M)
    (hUH₂ : L₂.IsUltrahomogeneous M) (hlf₁ : IsLocallyFiniteStructure L₁ M)
    (hlf₂ : IsLocallyFiniteStructure L₂ M)
    (haut : ∀ e : M ≃ M, (∃ g₁ : M ≃[L₁] M, g₁.toEquiv = e) ↔
      ∃ g₂ : M ≃[L₂] M, g₂.toEquiv = e)
    (hram : IsRamseyClass (L₁.age M)) : IsRamseyClass (L₂.age M) := by
  intro r hr A ⟨hA_fg, ⟨iA⟩⟩ B ⟨hB_fg, ⟨iB⟩⟩
  have hSA₁_fg : (Substructure.closure L₁ (iA.toHom.range : Set M)).FG :=
    Substructure.fg_closure (by
      have := hlf₂.finite_of_fg (hA_fg.range iA.toHom); exact Set.toFinite _)
  have hSB₁_fg : (Substructure.closure L₁ (iB.toHom.range : Set M)).FG :=
    Substructure.fg_closure (by
      have := hlf₂.finite_of_fg (hB_fg.range iB.toHom); exact Set.toFinite _)
  obtain ⟨_, ⟨hC₁_fg, ⟨iC₁⟩⟩, harrow₁⟩ :=
    hram hr (age.fg_substructure hSA₁_fg) (age.fg_substructure hSB₁_fg)
  have hSC₂_fg : (Substructure.closure L₂ (iC₁.toHom.range : Set M)).FG :=
    Substructure.fg_closure (by
      have := hlf₁.finite_of_fg (hC₁_fg.range iC₁.toHom); exact Set.toFinite _)
  have harrow₂ :=
    ramsey_witness_transfer hUH₁ hUH₂ haut (hA_fg.range iA.toHom) hSA₁_fg hSB₁_fg
      (harrow₁.of_equiv (Language.Equiv.refl L₁ _) (Language.Equiv.refl L₁ _) iC₁.equivRange)
  exact ⟨Bundled.mk (Substructure.closure L₂ (iC₁.toHom.range : Set M)),
    age.fg_substructure hSC₂_fg,
    harrow₂.of_equiv iA.equivRange.symm iB.equivRange.symm (Language.Equiv.refl L₂ _)⟩

/-- **Symmetric KPT-free Ramsey class transfer via automorphism groups**: if `M` is locally finite
and ultrahomogeneous in `L₁` and `L₂` (of arbitrary cardinality) and the underlying permutation
automorphism groups coincide, then `L₁.age M` is a Ramsey class iff `L₂.age M` is. -/
theorem isRamseyClass_age_iff_of_aut_eq (hUH₁ : L₁.IsUltrahomogeneous M)
    (hUH₂ : L₂.IsUltrahomogeneous M) (hlf₁ : IsLocallyFiniteStructure L₁ M)
    (hlf₂ : IsLocallyFiniteStructure L₂ M)
    (haut : ∀ e : M ≃ M, (∃ g₁ : M ≃[L₁] M, g₁.toEquiv = e) ↔
      ∃ g₂ : M ≃[L₂] M, g₂.toEquiv = e) :
    IsRamseyClass (L₁.age M) ↔ IsRamseyClass (L₂.age M) :=
  ⟨fun h ↦ h.age_of_aut_eq hUH₁ hUH₂ hlf₁ hlf₂ haut,
   fun h ↦ h.age_of_aut_eq hUH₂ hUH₁ hlf₂ hlf₁ fun e ↦ (haut e).symm⟩

/-- **Ramsey class equivalence for `∅`-definable expansions**: if `M` is locally finite and
ultrahomogeneous in `L₁` and `L₂` and expands `(M, L₁)` along `φ : L₁ →ᴸ L₂` by
`∅`-definable symbols, then `L₁.age M` is a Ramsey class iff `L₂.age M` is. -/
theorem isRamseyClass_age_iff_of_definable (φ : L₁ →ᴸ L₂) [φ.IsExpansionOn M]
    (hUH₁ : L₁.IsUltrahomogeneous M) (hUH₂ : L₂.IsUltrahomogeneous M)
    (hlf₁ : IsLocallyFiniteStructure L₁ M) (hlf₂ : IsLocallyFiniteStructure L₂ M)
    (hfun : ∀ {n : ℕ} (F : L₂.Functions n),
      IsEmptyDefinableFun L₁ (@Structure.funMap L₂ M _ n F))
    (hrel : ∀ {n : ℕ} (R : L₂.Relations n),
      (∅ : Set M).Definable L₁ {x : Fin n → M | @Structure.RelMap L₂ M _ n R x}) :
    IsRamseyClass (L₁.age M) ↔ IsRamseyClass (L₂.age M) :=
  isRamseyClass_age_iff_of_aut_eq hUH₁ hUH₂ hlf₁ hlf₂ (aut_eq_of_definable φ hfun hrel)
end AutomorphismDefinable

/-! ### 5. Nontrivial Positive and Negative Structural Ramsey Witnesses -/

section Witnesses

/-- **Rigidity obstruction in the empty language**: on any linear order `C`, `PartitionArrow` fails
for `A = B = Fin 2` with `2` colors in `Language.empty` because the swap automorphism of `Fin 2`
reverses the relative order of the two embedded elements. -/
theorem not_partitionArrow_empty_fin2 (C : Type w) [LinearOrder C] [Language.empty.Structure C] :
    ¬ @PartitionArrow Language.empty (Fin 2) (Fin 2) C
      Language.emptyStructure Language.emptyStructure _ 2 := by
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  intro harrow; classical
  let χ : (Fin 2 ↪[Language.empty] C) → Fin 2 := fun f ↦ if f 0 < f 1 then 0 else 1
  obtain ⟨β, hβ⟩ := harrow χ
  let σ : Fin 2 ↪[Language.empty] Fin 2 :=
    ⟨⟨_root_.Equiv.swap 0 1, (_root_.Equiv.swap 0 1).injective⟩,
      fun f ↦ Empty.elim f, fun r ↦ Empty.elim r⟩
  have hcol := hβ (Embedding.refl Language.empty (Fin 2)) σ
  have hne : β 0 ≠ β 1 := fun h ↦ absurd (β.injective h) (by decide)
  have hσ0 : σ 0 = 1 := by decide
  have hσ1 : σ 1 = 0 := by decide
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [χ, Embedding.comp_apply, hσ0, hσ1, hlt, lt_asymm hlt] at hcol
  · simp [χ, Embedding.comp_apply, hσ0, hσ1, hgt, lt_asymm hgt] at hcol

/-- The Fraïssé class of all finite structures in `Language.empty` is **not** a Ramsey class. -/
theorem not_isRamseyClass_empty_finite :
    ¬ IsRamseyClass {A : Bundled.{0} Language.empty.Structure | Finite A} := by
  intro hram
  let B2 : Bundled.{0} Language.empty.Structure := ⟨Fin 2, Language.emptyStructure⟩
  have hB2 : B2 ∈ {A : Bundled.{0} Language.empty.Structure | Finite A} :=
    show Finite (Fin 2) from inferInstance
  obtain ⟨C, hCfin, harrow⟩ := hram (le_refl 2) hB2 hB2
  have hfin : Finite C := hCfin; have : Fintype C := Fintype.ofFinite C
  let instFin : Language.empty.Structure (Fin (Fintype.card C)) := Language.emptyStructure
  let isoC : @Language.Equiv Language.empty C (Fin (Fintype.card C)) C.str instFin :=
    ⟨Fintype.equivFin C, fun f ↦ Empty.elim f, fun r ↦ Empty.elim r⟩
  exact not_partitionArrow_empty_fin2 (Fin (Fintype.card C))
    (@PartitionArrow.of_equiv Language.empty B2 B2 C B2.str B2.str C.str
      B2 B2 (Fin (Fintype.card C)) B2.str B2.str instFin 2
      (@Language.Equiv.refl Language.empty B2 B2.str)
      (@Language.Equiv.refl Language.empty B2 B2.str) isoC harrow)

@[instance_reducible]
private noncomputable def strictOrderStructure (M : Type*) [LT M] : Language.order.Structure M where
  funMap f := Empty.elim f
  RelMap {k} r x := match k, r, x with | 2, _, x => x 0 < x 1

private noncomputable def strictToWeakOrderEquiv (M N : Type*) [LinearOrder M] [LinearOrder N]
    [Language.order.Structure M] [Language.order.Structure N]
    [Language.order.OrderedStructure M] [Language.order.OrderedStructure N] :
    (@Embedding Language.order M N (strictOrderStructure M) (strictOrderStructure N)) ≃
      (M ↪[Language.order] N) where
  toFun f :=
    { toFun := f.toFun, inj' := f.inj', map_fun' := fun fn ↦ Empty.elim fn
      map_rel' := fun {n} r x ↦ by
        obtain rfl : n = 2 := by cases r; rfl
        obtain rfl : r = leSymb := order.relation_eq_leSymb r
        have hmono : StrictMono f.toFun := fun a b hab ↦
          (@Embedding.map_rel Language.order M N (strictOrderStructure M) (strictOrderStructure N)
            f 2 leSymb ![a, b]).mpr hab
        rw [relMap_leSymb, relMap_leSymb]; exact hmono.le_iff_le }
  invFun f := @Embedding.mk Language.order M N (strictOrderStructure M) (strictOrderStructure N)
    f.toEmbedding (fun fn ↦ Empty.elim fn) fun {n} r x ↦ match n, r, x with
      | 2, _, x => (HomClass.strictMono (L := Language.order) f).lt_iff_lt
  left_inv _ := @Embedding.ext Language.order M N (strictOrderStructure M) (strictOrderStructure N)
    _ _ fun _ ↦ rfl
  right_inv _ := Embedding.ext fun _ ↦ rfl

/-- **Positive Ramsey class witness**: the age of `(ℚ, ≤)` in `FirstOrder.Language.order` (the
class of finite linear orders) is a Ramsey class, derived from the relational Nešetřil–Rödl
theorem. -/
theorem isRamseyClass_age_rat_order :
    @IsRamseyClass Language.order (@age Language.order ℚ (Language.orderStructure ℚ)) := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  have : Language.order.OrderedStructure ℚ := ⟨fun _ ↦ Iff.rfl⟩
  rw [dlo_age ℚ]; intro r _ A ⟨hAfin, hAlin⟩ B ⟨hBfin, hBlin⟩; classical
  let linA : LinearOrder A := Language.order.linearOrderOfModels A
  let linB : LinearOrder B := Language.order.linearOrderOfModels B
  have hOrdA : @OrderedStructure Language.order A _ linA.toLE A.str := inferInstance
  have hOrdB : @OrderedStructure Language.order B _ linB.toLE B.str := inferInstance
  have hlinS (X : Type) (linX : LinearOrder X) :
      @IsLinearlyOrderedRel Language.order leSymb X (@strictOrderStructure X linX.toLT) :=
    @isLinearlyOrderedRel_iff Language.order leSymb X (@strictOrderStructure X linX.toLT) |>.mpr
      ⟨lt_irrefl, fun _ _ _ ↦ lt_trans, fun _ _ ↦ lt_or_gt_of_ne⟩
  obtain ⟨C, _, instSC, hlinSC, harrowS⟩ :=
    @nesetrilRodl_relational Language.order _ leSymb A B hAfin hBfin
      (@strictOrderStructure A linA.toLT) (@strictOrderStructure B linB.toLT)
      (hlinS A linA) (hlinS B linB) r
  let relC : C → C → Prop :=
    fun x y ↦ @Structure.RelMap Language.order C instSC 2 leSymb ![x, y]
  let linC : LinearOrder C := @linearOrderOfSTO C relC hlinSC (Classical.decRel relC)
  let instOC : Language.order.Structure C := @orderStructure C linC.toLE
  have hOrdC : @OrderedStructure Language.order C _ linC.toLE instOC := ⟨fun _ ↦ Iff.rfl⟩
  have heqSC : instSC = @strictOrderStructure C linC.toLT := by
    refine @Structure.ext Language.order C instSC (@strictOrderStructure C linC.toLT)
      (funext fun _ ↦ funext fun f ↦ Empty.elim f)
      (funext fun n ↦ funext fun f ↦ funext fun x ↦ ?_)
    obtain rfl : n = 2 := by cases f; rfl
    obtain rfl : f = leSymb := order.relation_eq_leSymb f
    have hp : x = ![x 0, x 1] := funext (Fin.cases rfl fun i ↦ Subsingleton.elim i 0 ▸ rfl)
    apply propext; change @Structure.RelMap Language.order C instSC 2 leSymb x ↔ relC (x 0) (x 1)
    dsimp [relC]; rw [← hp]
  have hmodC := @model_linearOrder Language.order C _ instOC linC hOrdC
  refine ⟨⟨C, instOC⟩, ⟨inferInstance, hmodC⟩, fun χ ↦ ?_⟩
  let eAC := @strictToWeakOrderEquiv A C linA linC A.str instOC hOrdA hOrdC
  let eBC := @strictToWeakOrderEquiv B C linB linC B.str instOC hOrdB hOrdC
  let eAB := @strictToWeakOrderEquiv A B linA linB A.str B.str hOrdA hOrdB
  have harrowS' : @RelPartitionArrow Language.order A B C
      (@strictOrderStructure A linA.toLT) (@strictOrderStructure B linB.toLT)
      (@strictOrderStructure C linC.toLT) r := heqSC ▸ harrowS
  obtain ⟨β, hβ⟩ := harrowS' (fun γ ↦ χ (eAC γ))
  refine ⟨eBC β, fun α₁ α₂ ↦ ?_⟩
  have hc (α : A ↪[Language.order] B) :
      (eBC β).comp α = eAC (@Embedding.comp Language.order A B
        (@strictOrderStructure A linA.toLT) (@strictOrderStructure B linB.toLT) C
        (@strictOrderStructure C linC.toLT) β (eAB.symm α)) :=
    @Embedding.ext Language.order A C A.str instOC _ _ fun _ ↦ rfl
  rw [hc α₁, hc α₂]; exact hβ (eAB.symm α₁) (eAB.symm α₂)

/-- **Active definable-expansion Ramsey transfer witness on `ℚ`**: expanding `(ℚ, ≤)` along
`LHom.sumInl : Language.order →ᴸ Language.order.sum Language.order` by adjoining the
`∅`-definable complement relation `>` yields a nontrivial ultrahomogeneous locally finite
expansion whose age is a Ramsey class via `isRamseyClass_age_iff_of_definable`. -/
theorem exists_definable_order_expansion_ramsey :
    ∃ (L₁ L₂ : Language.{0, 0}) (M : Type) (_ : Nontrivial M)
      (_ : L₁.Structure M) (_ : L₂.Structure M)
      (φ : L₁ →ᴸ L₂) (_ : φ.IsExpansionOn M),
      L₁.IsUltrahomogeneous M ∧ L₂.IsUltrahomogeneous M ∧
      IsLocallyFiniteStructure L₁ M ∧ IsLocallyFiniteStructure L₂ M ∧
      (∀ {n : ℕ} (F : L₂.Functions n),
        IsEmptyDefinableFun L₁ (@Structure.funMap L₂ M _ n F)) ∧
      (∀ {n : ℕ} (R : L₂.Relations n),
        (∅ : Set M).Definable L₁ {x : Fin n → M | @Structure.RelMap L₂ M _ n R x}) ∧
      IsRamseyClass (L₁.age M) ∧ IsRamseyClass (L₂.age M) := by
  let L₁ : Language.{0, 0} := Language.order
  let L₂ : Language.{0, 0} := Language.order.sum Language.order
  let inst₁ : L₁.Structure ℚ := Language.orderStructure ℚ
  let _ := inst₁
  have : Language.order.OrderedStructure ℚ := ⟨fun _ ↦ Iff.rfl⟩
  let φ : L₁ →ᴸ L₂ := LHom.sumInl
  let inst₂ : L₂.Structure ℚ :=
    { funMap := fun f ↦ Sum.rec Empty.elim Empty.elim f
      RelMap := fun {n} r x ↦ Sum.rec (fun r₁ ↦ @Structure.RelMap L₁ ℚ inst₁ n r₁ x)
        (fun r₂ ↦ ¬ @Structure.RelMap L₁ ℚ inst₁ n r₂ x) r }
  let _ := inst₂
  have hExp : φ.IsExpansionOn ℚ := ⟨fun f _ ↦ Empty.elim f, fun _ _ ↦ rfl⟩
  have hUH₁ : L₁.IsUltrahomogeneous ℚ :=
    (isUltrahomogeneous_iff_IsExtensionPair Structure.cg_of_countable).2
      (dlo_isExtensionPair ℚ ℚ)
  have hdef_rel {n : ℕ} (R : L₂.Relations n) :
      (∅ : Set ℚ).Definable L₁
        {x : Fin n → ℚ | @Structure.RelMap L₂ ℚ inst₂ n R x} := by
    rcases R with R₁ | R₂ <;> cases ‹_› <;> rw [Set.empty_definable_iff]
    · exact ⟨Relations.boundedFormula (L := L₁) leSymb (fun i ↦ Term.var (Sum.inl i)),
        by ext x; rfl⟩
    · exact ⟨(Relations.boundedFormula (L := L₁) leSymb (fun i ↦ Term.var (Sum.inl i))).not,
        by ext x; rfl⟩
  have hdef_fun {n : ℕ} (F : L₂.Functions n) :
      IsEmptyDefinableFun L₁ (@Structure.funMap L₂ ℚ inst₂ n F) := by
    rcases F with f | f <;> exact Empty.elim f
  have hUH₂ : L₂.IsUltrahomogeneous ℚ := by
    intro S hS_fg f
    let S₁ : L₁.Substructure ℚ := { carrier := S, fun_mem := fun fn ↦ Empty.elim fn }
    have hS₁_fg : S₁.FG := by
      have : Finite S := (IsLocallyFiniteStructure.of_isRelational L₂ ℚ).finite_of_fg hS_fg
      have : Finite S₁ := ‹Finite S›; exact Substructure.FG.of_finite
    let f₁ : S₁ ↪[L₁] ℚ :=
      { toFun := fun x ↦ f ⟨x.val, x.property⟩
        inj' := fun _ _ h ↦ Subtype.ext (congrArg Subtype.val (f.injective h))
        map_fun' := fun fn ↦ Empty.elim fn
        map_rel' := fun R x ↦ f.map_rel (Sum.inl R) (fun i ↦ ⟨(x i).val, (x i).property⟩) }
    obtain ⟨g₁, hg₁⟩ := hUH₁ S₁ hS₁_fg f₁
    exact ⟨Equiv.liftOfDefinable hdef_fun hdef_rel g₁,
      Embedding.ext fun x ↦ DFunLike.congr_fun hg₁ ⟨x.val, x.property⟩⟩
  have hlf₁ : IsLocallyFiniteStructure L₁ ℚ := IsLocallyFiniteStructure.of_isRelational L₁ ℚ
  have hlf₂ : IsLocallyFiniteStructure L₂ ℚ := IsLocallyFiniteStructure.of_isRelational L₂ ℚ
  have hram₁ : IsRamseyClass (L₁.age ℚ) := isRamseyClass_age_rat_order
  have hram₂ : IsRamseyClass (L₂.age ℚ) :=
    (isRamseyClass_age_iff_of_definable φ hUH₁ hUH₂ hlf₁ hlf₂ hdef_fun hdef_rel).mp hram₁
  exact ⟨L₁, L₂, ℚ, inferInstance, inst₁, inst₂, φ, hExp,
    hUH₁, hUH₂, hlf₁, hlf₂, hdef_fun, hdef_rel, hram₁, hram₂⟩
end Witnesses
end PaperLib.FirstOrder.Language
