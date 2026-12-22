module

public import PaperLib.Combinatorics.Matroid.CovectorComplex.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Covector Complex Minors, Shattering Rank, Circuit Rigidity, and Kirchberger's Theorem

This module develops minors, shattering rank, sharp circuit rigidity, and abstract Kirchberger
theorems for covector complexes (COMs) and oriented matroids (OMs) over a ground type `E`.

## Main declarations

- **Minors**: `CovectorComplex.restrict`, `CovectorComplex.delete`, `CovectorComplex.contract`,
  closure of oriented matroids under minors (`CovectorComplex.isOrientedMatroid_restrict`,
  `CovectorComplex.isOrientedMatroid_delete`, `CovectorComplex.isOrientedMatroid_contract`),
  reorientation compatibility (`CovectorComplex.restrict_reorient`), separability transport
  (`CovectorComplex.isSeparable_restrict_iff`), and the nonempty-COM empty-contraction witness
  `CovectorComplex.posTwoComplex`.
- **Shattering and rank**: `CovectorComplex.Shatters`, `CovectorComplex.rank`, bounds and
  attainment (`CovectorComplex.rank_le_natCard`, `CovectorComplex.rank_le_card`,
  `CovectorComplex.exists_shatters_card_eq_rank`,
  `CovectorComplex.covectors_eq_univ_of_rank_eq_natCard`), reorientation invariance
  (`CovectorComplex.rank_reorient`), minor monotonicity (`CovectorComplex.rank_restrict_le`,
  `CovectorComplex.rank_delete_le`, `CovectorComplex.rank_contract_le_delete`,
  `CovectorComplex.rank_contract_le`), and benchmark rank evaluations
  (`rank_eq_zero_of_covectors_eq_empty`, `rank_emptyComplex`, `rank_univComplex`,
  `rank_minusComplex`, `rank_directedCircuit`).
- **Sharp circuit rigidity**: `CovectorComplex.not_mem_of_nonneg_of_ne_zero_of_forall_singleNeg`,
  `CovectorComplex.directedCircuit_sdiff_zero_subset_of_forall_singleNeg`,
  `CovectorComplex.rank_eq_natCard_sub_one_of_forall_singleNeg`,
  `CovectorComplex.rank_eq_card_sub_one_of_forall_singleNeg`,
  `CovectorComplex.eq_directedCircuit_of_isOrientedMatroid_of_forall_singleNeg`, and
  `CovectorComplex.minusComplex_circuitRigidity_sharpness`.
- **Abstract Kirchberger theorems**: `CovectorComplex.allPos_mem_topes_of_restrict`,
  `CovectorComplex.allPos_mem_topes_of_contract`,
  `CovectorComplex.isSeparable_of_finset_card_eq_of_union_eq_univ`,
  `CovectorComplex.isSeparable_of_finset_card_eq_of_union_eq_univ_contract`,
  `CovectorComplex.isSeparable_of_finset_card_eq_rank_restrict`,
  `CovectorComplex.isSeparable_of_finset_card_le_rank_restrict`,
  `CovectorComplex.isSeparable_of_finset_card_le`,
  `CovectorComplex.isSeparable_of_finset_card_le_contract`, the oriented-matroid and
  simple-complex corollaries (`CovectorComplex.IsOrientedMatroid.*`,
  `CovectorComplex.IsSimple.covectors_nonempty`,
  `CovectorComplex.IsSimple.allPos_mem_topes_of_restrict`,
  `CovectorComplex.IsSimple.allPos_mem_topes_of_contract`), and the empty-complex counterexample
  `CovectorComplex.emptyComplex_empty_kirchberger_counterexample`.

## References

* Winfried Hochstättler, Sophia Keip, Kolja Knauer, *Kirchberger's Theorem for Complexes of
  Oriented Matroids*, arXiv:2112.03589 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace CovectorComplex

/-! ### 1. Minors: Restriction, Deletion, and Contraction -/

section Minors

variable {E : Type*}

/-- The **restriction** `M.restrict A` of a covector complex `M` to a subset `A : Set E`,
consisting of the coordinate restrictions `X|_{A}` of covectors `X ∈ M`. -/
@[expose]
def restrict (M : CovectorComplex E) (A : Set E) : CovectorComplex A where
  covectors := {Y : A → SignType | ∃ X ∈ M, ∀ a : A, Y a = X a}
  faceSymmetry := by
    rintro Y₁ ⟨X₁, hX₁, hY₁⟩ Y₂ ⟨X₂, hX₂, hY₂⟩
    refine ⟨comp X₁ (-X₂), M.faceSymmetry X₁ hX₁ X₂ hX₂, fun a ↦ ?_⟩
    simp [hY₁ a, hY₂ a]
  strongElimination := by
    rintro Y₁ ⟨X₁, hX₁, hY₁⟩ Y₂ ⟨X₂, hX₂, hY₂⟩ e he
    have he' : e.val ∈ separator X₁ X₂ := by
      refine ⟨?_, ?_⟩
      · simpa [hY₁ e, hY₂ e] using he.1
      · simpa [hY₁ e] using he.2
    obtain ⟨Z, hZ, hZe, hZout⟩ := M.strongElimination X₁ hX₁ X₂ hX₂ e.val he'
    refine ⟨fun a : A ↦ Z a.val, ⟨Z, hZ, fun _ ↦ rfl⟩, hZe, fun f hf ↦ ?_⟩
    have hf' : f.val ∉ separator X₁ X₂ := fun hf_in ↦ hf <| by
      refine ⟨?_, ?_⟩
      · simpa [hY₁ f, hY₂ f] using hf_in.1
      · simpa [hY₁ f] using hf_in.2
    dsimp only
    rw [hZout f.val hf']
    simp [hY₁ f, hY₂ f]

/-- Definitional unfolding of `CovectorComplex.restrict`. -/
theorem restrict_def (M : CovectorComplex E) (A : Set E) :
    (M.restrict A).covectors = {Y : A → SignType | ∃ X ∈ M, ∀ a : A, Y a = X a} := rfl

/-- Membership characterization for `CovectorComplex.restrict`. -/
@[grind =]
theorem mem_restrict_iff (M : CovectorComplex E) (A : Set E) (Y : A → SignType) :
    Y ∈ M.restrict A ↔ ∃ X ∈ M, ∀ a : A, Y a = X a := Iff.rfl

/-- Characterization of `allPos A` being a tope of `M.restrict A`. -/
theorem allPos_mem_topes_restrict_iff (M : CovectorComplex E) (A : Set E) :
    allPos A ∈ (M.restrict A).topes ↔ ∃ X ∈ M, ∀ a ∈ A, X a = 1 := by
  rw [mem_topes_iff, mem_restrict_iff]
  constructor
  · rintro ⟨⟨X, hX, hXa⟩, -⟩
    exact ⟨X, hX, fun a ha ↦ (hXa ⟨a, ha⟩).symm⟩
  · rintro ⟨X, hX, hXa⟩
    exact ⟨⟨X, hX, fun a ↦ (hXa a.val a.property).symm⟩, isFullSupport_allPos A⟩

/-- Restriction preserves the oriented matroid property (`0 ∈ covectors`). -/
theorem isOrientedMatroid_restrict {M : CovectorComplex E} (hM : M.IsOrientedMatroid)
    (A : Set E) : (M.restrict A).IsOrientedMatroid :=
  ⟨0, hM, fun _ ↦ rfl⟩

/-- Restriction commutes with reorientation by a full-support sign vector. -/
theorem restrict_reorient (M : CovectorComplex E) {ε : E → SignType} (hε : IsFullSupport ε)
    (A : Set E) :
    (M.reorient ε hε).restrict A =
      (M.restrict A).reorient (fun a : A ↦ ε a.val) (fun a ↦ hε a.val) := by
  ext Y
  simp only [mem_covectors_iff, mem_restrict_iff, mem_reorient_iff]
  constructor
  · rintro ⟨X, hX, hYX⟩
    refine ⟨fun e ↦ ε e * X e, hX, fun a ↦ ?_⟩
    dsimp only
    rw [hYX a]
  · rintro ⟨Z, hZ, hYZ⟩
    refine ⟨fun e ↦ ε e * Z e, ?_, fun a ↦ ?_⟩
    · simpa [hε.mul_mul_self Z] using hZ
    · dsimp only
      rw [← hYZ a, ← mul_assoc, hε.mul_self_apply a.val, one_mul]

/-- A restriction `M.restrict A` is nonempty if and only if `M` is nonempty. -/
theorem covectors_restrict_nonempty_iff (M : CovectorComplex E) (A : Set E) :
    (M.restrict A).covectors.Nonempty ↔ M.covectors.Nonempty := by
  constructor
  · rintro ⟨_, X, hX, -⟩
    exact ⟨X, hX⟩
  · rintro ⟨X, hX⟩
    exact ⟨fun a ↦ X a.val, X, hX, fun _ ↦ rfl⟩

/-- Separability in `M.restrict A` is equivalent to separability of the embedded subsets in `M`. -/
theorem isSeparable_restrict_iff (M : CovectorComplex E) (A : Set E) (V W : Set A) :
    (M.restrict A).IsSeparable V W ↔
      M.IsSeparable (Subtype.val '' V) (Subtype.val '' W) := by
  simp only [isSeparable_iff, mem_restrict_iff]
  constructor
  · rintro ⟨Y, ⟨X, hX, hYX⟩, hV, hW⟩
    refine ⟨X, hX, ?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      rw [← hYX v, hV v hv]
    · rintro _ ⟨w, hw, rfl⟩
      rw [← hYX w, hW w hw]
  · rintro ⟨X, hX, hV, hW⟩
    refine ⟨fun a ↦ X a.val, ⟨X, hX, fun _ ↦ rfl⟩, ?_, ?_⟩
    · intro v hv
      exact hV v.val ⟨v, hv, rfl⟩
    · intro w hw
      exact hW w.val ⟨w, hw, rfl⟩

/-- Separability of preimages in `M.restrict A` is equivalent to separability of intersections
with `A` in `M`. -/
theorem isSeparable_restrict_preimage_iff (M : CovectorComplex E) (A V W : Set E) :
    (M.restrict A).IsSeparable (Subtype.val ⁻¹' V) (Subtype.val ⁻¹' W) ↔
      M.IsSeparable (V ∩ A) (W ∩ A) := by
  rw [isSeparable_restrict_iff, Subtype.image_preimage_coe, Subtype.image_preimage_coe,
    Set.inter_comm A V, Set.inter_comm A W]

/-- The **deletion** `M.delete F` of a subset `F : Set E` from `M`, defined as restriction to
`Fᶜ`. -/
@[expose]
def delete (M : CovectorComplex E) (F : Set E) : CovectorComplex ↥(Fᶜ) :=
  M.restrict Fᶜ

/-- Definitional unfolding of `CovectorComplex.delete`. -/
theorem delete_def (M : CovectorComplex E) (F : Set E) :
    (M.delete F).covectors = {Y : ↥(Fᶜ) → SignType | ∃ X ∈ M, ∀ e : ↥(Fᶜ), Y e = X e} := rfl

/-- Deletion `M.delete F` equals restriction to the complement `Fᶜ`. -/
theorem delete_eq_restrict (M : CovectorComplex E) (F : Set E) :
    M.delete F = M.restrict Fᶜ := rfl

/-- Membership characterization for `CovectorComplex.delete`. -/
@[grind =]
theorem mem_delete_iff (M : CovectorComplex E) (F : Set E) (Y : ↥(Fᶜ) → SignType) :
    Y ∈ M.delete F ↔ ∃ X ∈ M, ∀ e : ↥(Fᶜ), Y e = X e := Iff.rfl

/-- Characterization of `allPos ↥(Fᶜ)` being a tope of `M.delete F`. -/
theorem allPos_mem_topes_delete_iff (M : CovectorComplex E) (F : Set E) :
    allPos ↥(Fᶜ) ∈ (M.delete F).topes ↔ ∃ X ∈ M, ∀ e ∉ F, X e = 1 :=
  allPos_mem_topes_restrict_iff M Fᶜ

/-- Deletion preserves the oriented matroid property (`0 ∈ covectors`). -/
theorem isOrientedMatroid_delete {M : CovectorComplex E} (hM : M.IsOrientedMatroid)
    (F : Set E) : (M.delete F).IsOrientedMatroid :=
  isOrientedMatroid_restrict hM Fᶜ

/-- The **contraction** `M.contract F` of a subset `F : Set E` from `M`, keeping restrictions to
`Fᶜ` of covectors in `M` that vanish identically on `F`. -/
@[expose]
def contract (M : CovectorComplex E) (F : Set E) : CovectorComplex ↥(Fᶜ) where
  covectors :=
    {Y : ↥(Fᶜ) → SignType | ∃ X ∈ M, (∀ f ∈ F, X f = 0) ∧ ∀ e : ↥(Fᶜ), Y e = X e}
  faceSymmetry := by
    rintro Y₁ ⟨X₁, hX₁, hF₁, hY₁⟩ Y₂ ⟨X₂, hX₂, hF₂, hY₂⟩
    refine ⟨comp X₁ (-X₂), M.faceSymmetry X₁ hX₁ X₂ hX₂, ?_, fun e ↦ ?_⟩
    · intro f hf
      simp [hF₁ f hf, hF₂ f hf]
    · simp [hY₁ e, hY₂ e]
  strongElimination := by
    rintro Y₁ ⟨X₁, hX₁, hF₁, hY₁⟩ Y₂ ⟨X₂, hX₂, hF₂, hY₂⟩ e he
    have he' : e.val ∈ separator X₁ X₂ := by
      refine ⟨?_, ?_⟩
      · simpa [hY₁ e, hY₂ e] using he.1
      · simpa [hY₁ e] using he.2
    obtain ⟨Z, hZ, hZe, hZout⟩ := M.strongElimination X₁ hX₁ X₂ hX₂ e.val he'
    refine ⟨fun g : ↥(Fᶜ) ↦ Z g.val, ⟨Z, hZ, fun f hfF ↦ ?_, fun _ ↦ rfl⟩, hZe, fun g hg ↦ ?_⟩
    · have hfS : f ∉ separator X₁ X₂ := fun hf_in ↦ hf_in.2 (hF₁ f hfF)
      rw [hZout f hfS]
      simp [hF₁ f hfF, hF₂ f hfF]
    · have hgS : g.val ∉ separator X₁ X₂ := fun hg_in ↦ hg <| by
        refine ⟨?_, ?_⟩
        · simpa [hY₁ g, hY₂ g] using hg_in.1
        · simpa [hY₁ g] using hg_in.2
      dsimp only
      rw [hZout g.val hgS]
      simp [hY₁ g, hY₂ g]

/-- Definitional unfolding of `CovectorComplex.contract`. -/
theorem contract_def (M : CovectorComplex E) (F : Set E) :
    (M.contract F).covectors =
      {Y : ↥(Fᶜ) → SignType | ∃ X ∈ M, (∀ f ∈ F, X f = 0) ∧ ∀ e : ↥(Fᶜ), Y e = X e} := rfl

/-- Membership characterization for `CovectorComplex.contract`. -/
@[grind =]
theorem mem_contract_iff (M : CovectorComplex E) (F : Set E) (Y : ↥(Fᶜ) → SignType) :
    Y ∈ M.contract F ↔ ∃ X ∈ M, (∀ f ∈ F, X f = 0) ∧ ∀ e : ↥(Fᶜ), Y e = X e := Iff.rfl

/-- Characterization of `allPos ↥(Fᶜ)` being a tope of `M.contract F`. -/
theorem allPos_mem_topes_contract_iff (M : CovectorComplex E) (F : Set E) :
    allPos ↥(Fᶜ) ∈ (M.contract F).topes ↔
      ∃ X ∈ M, (∀ f ∈ F, X f = 0) ∧ ∀ e ∉ F, X e = 1 := by
  rw [mem_topes_iff, mem_contract_iff]
  constructor
  · rintro ⟨⟨X, hX, hF, hY⟩, -⟩
    exact ⟨X, hX, hF, fun e he ↦ (hY ⟨e, he⟩).symm⟩
  · rintro ⟨X, hX, hF, hY⟩
    exact ⟨⟨X, hX, hF, fun e ↦ (hY e.val e.property).symm⟩, isFullSupport_allPos ↥(Fᶜ)⟩

/-- Every covector of `M.contract F` is a covector of `M.delete F`. -/
theorem contract_covectors_subset_delete (M : CovectorComplex E) (F : Set E) :
    (M.contract F).covectors ⊆ (M.delete F).covectors := by
  rintro Y ⟨X, hX, -, hY⟩
  exact ⟨X, hX, hY⟩

/-- Every tope of `M.contract F` is a tope of `M.delete F`. -/
theorem topes_contract_subset_delete (M : CovectorComplex E) (F : Set E) :
    (M.contract F).topes ⊆ (M.delete F).topes :=
  fun _ ⟨hY, hfull⟩ ↦ ⟨M.contract_covectors_subset_delete F hY, hfull⟩

/-- Contraction preserves the oriented matroid property (`0 ∈ covectors`). -/
theorem isOrientedMatroid_contract {M : CovectorComplex E} (hM : M.IsOrientedMatroid)
    (F : Set E) : (M.contract F).IsOrientedMatroid :=
  ⟨0, hM, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- Nonempty three-vector covector complex `posTwoComplex` on `Fin 2` whose contraction by
`{0}` is empty. -/
@[expose]
def posTwoComplex : CovectorComplex (Fin 2) where
  covectors := {allPos (Fin 2), singleNeg 1, (fun i ↦ if i = 0 then 1 else 0)}
  faceSymmetry := by
    have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rintro X (rfl | rfl | rfl) Y hY
    · left; ext i; rcases h01 i with rfl | rfl <;> simp
    · right; left; ext i; rcases h01 i with rfl | rfl <;> simp
    · rcases hY with rfl | rfl | rfl
      · right; left; ext i; rcases h01 i with rfl | rfl <;> simp
      · left; ext i; rcases h01 i with rfl | rfl <;> simp
      · right; right; ext i; rcases h01 i with rfl | rfl <;> simp
  strongElimination := by
    have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    intro X hX Y hY e he
    rcases h01 e with rfl | rfl
    · exfalso
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;> simp at he
    · refine ⟨fun i ↦ if i = 0 then 1 else 0, Or.inr (Or.inr rfl), by simp, fun f hf ↦ ?_⟩
      rcases h01 f with rfl | rfl
      · rcases hX with rfl | rfl | rfl <;> simp
      · exact False.elim (hf he)

/-- `posTwoComplex` has a nonempty covector set. -/
theorem posTwoComplex_covectors_nonempty : posTwoComplex.covectors.Nonempty :=
  ⟨allPos (Fin 2), Or.inl rfl⟩

/-- Contracting `{0}` in `posTwoComplex` yields the empty covector set, even though
`{0} ⊂ Set.univ`. -/
theorem contract_posTwoComplex_empty :
    (posTwoComplex.contract ({0} : Set (Fin 2))).covectors = ∅ := by
  ext Y
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨X, hX, h0, -⟩
  have hX0 := h0 0 (Set.mem_singleton 0)
  rcases hX with rfl | rfl | rfl <;> simp at hX0

end Minors

/-! ### 2. Shattering and Rank -/

section ShatteringAndRank

variable {E : Type*}

/-- A subset `A : Set E` is **shattered** by `M` if every sign vector `A → SignType` belongs to
`M.restrict A`. -/
@[expose]
def Shatters (M : CovectorComplex E) (A : Set E) : Prop :=
  (M.restrict A).covectors = Set.univ

/-- Definitional unfolding of `CovectorComplex.Shatters`. -/
theorem shatters_def (M : CovectorComplex E) (A : Set E) :
    M.Shatters A = ((M.restrict A).covectors = Set.univ) := rfl

/-- Characterization of `CovectorComplex.Shatters` in terms of realizing arbitrary sign
assignments on `A`. -/
theorem shatters_iff (M : CovectorComplex E) (A : Set E) :
    M.Shatters A ↔ ∀ Y : A → SignType, ∃ X ∈ M, ∀ a : A, X a = Y a := by
  rw [shatters_def, Set.eq_univ_iff_forall]
  constructor
  · intro h Y
    obtain ⟨X, hX, hYX⟩ := h Y
    exact ⟨X, hX, fun a ↦ (hYX a).symm⟩
  · intro h Y
    obtain ⟨X, hX, hXY⟩ := h Y
    exact ⟨X, hX, fun a ↦ (hXY a).symm⟩

/-- Shattering is downward closed under subset inclusion. -/
theorem shatters_mono {M : CovectorComplex E} {A B : Set E} (hA : M.Shatters A) (hBA : B ⊆ A) :
    M.Shatters B := by
  classical
  rw [shatters_iff] at hA ⊢
  intro Y
  obtain ⟨X, hX, hXY⟩ := hA (fun a : A ↦ if h : a.val ∈ B then Y ⟨a.val, h⟩ else 0)
  refine ⟨X, hX, fun b ↦ ?_⟩
  have hbA : b.val ∈ A := hBA b.property
  simpa [b.property] using hXY ⟨b.val, hbA⟩

/-- The empty subset is shattered if and only if `M.covectors` is nonempty. -/
theorem shatters_empty_iff (M : CovectorComplex E) :
    M.Shatters ∅ ↔ M.covectors.Nonempty := by
  rw [shatters_iff]
  constructor
  · intro h
    obtain ⟨X, hX, -⟩ := h (fun a ↦ False.elim a.property)
    exact ⟨X, hX⟩
  · rintro ⟨X, hX⟩ Y
    exact ⟨X, hX, fun a ↦ False.elim a.property⟩

/-- Reorientation preserves shattering of every subset. -/
@[simp, grind =]
theorem shatters_reorient_iff (M : CovectorComplex E) {ε : E → SignType} (hε : IsFullSupport ε)
    (A : Set E) :
    (M.reorient ε hε).Shatters A ↔ M.Shatters A := by
  simp only [shatters_iff, mem_reorient_iff]
  constructor
  · intro h Y
    obtain ⟨X, hX, hXY⟩ := h (fun a : A ↦ ε a.val * Y a)
    refine ⟨fun e ↦ ε e * X e, hX, fun a ↦ ?_⟩
    dsimp only
    rw [hXY a, ← mul_assoc, hε.mul_self_apply a.val, one_mul]
  · intro h Y
    obtain ⟨X, hX, hXY⟩ := h (fun a : A ↦ ε a.val * Y a)
    refine ⟨fun e ↦ ε e * X e, ?_, fun a ↦ ?_⟩
    · simpa [hε.mul_mul_self X] using hX
    · dsimp only
      rw [hXY a, ← mul_assoc, hε.mul_self_apply a.val, one_mul]

/-- A subset `B` of `A` is shattered by `M.restrict A` iff its image in `E` is shattered by `M`.
-/
theorem shatters_restrict_iff (M : CovectorComplex E) (A : Set E) (B : Set A) :
    (M.restrict A).Shatters B ↔ M.Shatters (Subtype.val '' B) := by
  rw [shatters_iff, shatters_iff]
  constructor
  · intro h Y
    obtain ⟨Z, ⟨X, hX, hZX⟩, hZY⟩ := h (fun b : B ↦ Y ⟨b.val.val, ⟨b.val, b.property, rfl⟩⟩)
    refine ⟨X, hX, ?_⟩
    rintro ⟨_, b, hb, rfl⟩
    rw [← hZX b, hZY ⟨b, hb⟩]
  · intro h Y
    obtain ⟨X, hX, hXY⟩ :=
      h (fun c : (Subtype.val '' B) ↦ Y ⟨c.property.choose, c.property.choose_spec.1⟩)
    refine ⟨fun a ↦ X a.val, ⟨X, hX, fun _ ↦ rfl⟩, fun b ↦ ?_⟩
    let c : Subtype.val '' B := ⟨b.val.val, b.val, b.property, rfl⟩
    have hc : ⟨c.property.choose, c.property.choose_spec.1⟩ = b :=
      Subtype.ext (Subtype.val_injective c.property.choose_spec.2)
    simpa [c, hc] using hXY c

/-- Every subset shattered by `M.contract F` is also shattered by `M.delete F`. -/
theorem shatters_delete_of_contract {M : CovectorComplex E} {F : Set E} {B : Set ↥(Fᶜ)}
    (hB : (M.contract F).Shatters B) : (M.delete F).Shatters B := by
  rw [shatters_iff] at hB ⊢
  intro Y
  obtain ⟨Z, hZ, hZY⟩ := hB Y
  exact ⟨Z, M.contract_covectors_subset_delete F hZ, hZY⟩

/-- Every subset shattered by `M.contract F` has its image in `E` shattered by `M`. -/
theorem shatters_of_contract {M : CovectorComplex E} {F : Set E} {B : Set ↥(Fᶜ)}
    (hB : (M.contract F).Shatters B) : M.Shatters (Subtype.val '' B) := by
  rw [← shatters_restrict_iff, ← delete_eq_restrict]
  exact shatters_delete_of_contract hB

/-- The **shattering rank** (VC-dimension) of a covector complex `M` on a finite ground type `E`:
the maximum cardinality of a finite subset shattered by `M` (and `0` when `M` is empty). -/
@[expose] noncomputable def rank [Finite E] (M : CovectorComplex E) : ℕ :=
  let _ : Fintype E := Fintype.ofFinite E
  let _ : DecidablePred (fun A : Finset E ↦ M.Shatters (A : Set E)) := Classical.decPred _
  (Finset.univ.filter fun A : Finset E ↦ M.Shatters (A : Set E)).sup Finset.card

/-- Definitional unfolding of `CovectorComplex.rank`. -/
theorem rank_def [Finite E] (M : CovectorComplex E) :
    M.rank =
      (let _ : Fintype E := Fintype.ofFinite E
       let _ : DecidablePred (fun A : Finset E ↦ M.Shatters (A : Set E)) := Classical.decPred _
       (Finset.univ.filter fun A : Finset E ↦ M.Shatters (A : Set E)).sup Finset.card) := rfl

private theorem rank_set_bddAbove [Finite E] (M : CovectorComplex E) :
    BddAbove {n : ℕ | ∃ A : Finset E, A.card = n ∧ M.Shatters (A : Set E)} := by
  refine ⟨Nat.card E, ?_⟩
  rintro _ ⟨A, rfl, -⟩
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Shattering rank equals the supremum of cardinalities of shattered finite subsets. -/
theorem rank_eq_sSup [Finite E] (M : CovectorComplex E) :
    M.rank = sSup {n : ℕ | ∃ A : Finset E, A.card = n ∧ M.Shatters (A : Set E)} := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  refine le_antisymm ?_ (csSup_le' ?_)
  · refine Finset.sup_le fun A hA ↦ ?_
    exact le_csSup (rank_set_bddAbove M) ⟨A, rfl, (Finset.mem_filter.mp hA).2⟩
  · rintro _ ⟨A, rfl, hAshat⟩
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hAshat⟩)

/-- Shattering rank is bounded above by `Nat.card E`. -/
theorem rank_le_natCard [Finite E] (M : CovectorComplex E) : M.rank ≤ Nat.card E := by
  rw [rank_eq_sSup]
  refine csSup_le' ?_
  rintro _ ⟨A, rfl, -⟩
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Shattering rank is bounded above by `Fintype.card E`. -/
theorem rank_le_card [Fintype E] (M : CovectorComplex E) : M.rank ≤ Fintype.card E := by
  simpa only [Nat.card_eq_fintype_card] using M.rank_le_natCard

/-- Any shattered finite subset has cardinality at most `M.rank`. -/
theorem card_le_rank_of_shatters [Finite E] {M : CovectorComplex E} {A : Finset E}
    (hA : M.Shatters (A : Set E)) : A.card ≤ M.rank := by
  rw [rank_eq_sSup]
  exact le_csSup (rank_set_bddAbove M) ⟨A, rfl, hA⟩

/-- When `M` is nonempty, `M.rank` is attained by a shattered finite subset. -/
theorem exists_shatters_card_eq_rank [Finite E] {M : CovectorComplex E}
    (hne : M.covectors.Nonempty) :
    ∃ A : Finset E, A.card = M.rank ∧ M.Shatters (A : Set E) := by
  have hne_set : {n : ℕ | ∃ A : Finset E, A.card = n ∧ M.Shatters (A : Set E)}.Nonempty :=
    ⟨0, ∅, Finset.card_empty, by simpa using (shatters_empty_iff M).mpr hne⟩
  rw [rank_eq_sSup]
  exact Nat.sSup_mem hne_set (rank_set_bddAbove M)

/-- No subset of cardinality strictly exceeding `M.rank` is shattered by `M`. -/
theorem not_shatters_of_rank_lt_card [Finite E] {M : CovectorComplex E} {A : Finset E}
    (hlt : M.rank < A.card) : ¬ M.Shatters (A : Set E) :=
  fun hA ↦ absurd (card_le_rank_of_shatters hA) hlt.not_ge

/-- A nonempty covector complex whose shattering rank equals `Nat.card E` contains every sign
vector on `E`. -/
theorem covectors_eq_univ_of_rank_eq_natCard [Finite E] {M : CovectorComplex E}
    (hne : M.covectors.Nonempty) (hr : M.rank = Nat.card E) :
    M.covectors = Set.univ := by
  obtain ⟨A, hAcard, hAshat⟩ := exists_shatters_card_eq_rank hne
  have hcard_le : Nat.card E ≤ Nat.card A := by
    rw [Nat.card_eq_finsetCard, hAcard, hr]
  have hbij : Function.Bijective (Subtype.val : A → E) :=
    Subtype.val_injective.bijective_of_nat_card_le hcard_le
  rw [shatters_iff] at hAshat
  rw [Set.eq_univ_iff_forall]
  intro Y
  obtain ⟨X, hX, hXY⟩ := hAshat (fun a : A ↦ Y a.val)
  have hXY_eq : X = Y := funext fun e ↦ by
    obtain ⟨a, rfl⟩ := hbij.2 e
    exact hXY a
  exact hXY_eq ▸ hX

/-- A covector complex whose covector set is empty has shattering rank `0`. -/
theorem rank_eq_zero_of_covectors_eq_empty [Finite E] {M : CovectorComplex E}
    (hempty : M.covectors = ∅) : M.rank = 0 := by
  have hset :
      {n : ℕ | ∃ A : Finset E, A.card = n ∧ M.Shatters (A : Set E)} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro A _ hA
    rw [shatters_iff] at hA
    obtain ⟨X, hX, -⟩ := hA (fun _ ↦ 0)
    have hmem : X ∈ M.covectors := hX
    rw [hempty] at hmem
    exact hmem
  rw [rank_eq_sSup, hset, sSup_empty, bot_eq_zero]

/-- The empty covector complex has shattering rank `0`. -/
theorem rank_emptyComplex (E : Type*) [Finite E] : (emptyComplex E).rank = 0 :=
  rank_eq_zero_of_covectors_eq_empty rfl

/-- The full cube complex `univComplex E` has shattering rank `Fintype.card E`. -/
theorem rank_univComplex [Fintype E] : (univComplex E).rank = Fintype.card E := by
  refine le_antisymm (univComplex E).rank_le_card ?_
  have hshat : (univComplex E).Shatters ((Finset.univ : Finset E) : Set E) := by
    rw [shatters_iff]
    intro Y
    classical
    refine ⟨fun e ↦ Y ⟨e, Finset.mem_univ e⟩, mem_univComplex _, fun a ↦ rfl⟩
  simpa using card_le_rank_of_shatters hshat

/-- Reorientation preserves shattering rank. -/
@[simp, grind =]
theorem rank_reorient [Finite E] (M : CovectorComplex E) {ε : E → SignType}
    (hε : IsFullSupport ε) :
    (M.reorient ε hε).rank = M.rank := by
  simp only [rank_eq_sSup, shatters_reorient_iff]

/-- Restriction does not increase shattering rank. -/
theorem rank_restrict_le [Finite E] (M : CovectorComplex E) (A : Set E) :
    (M.restrict A).rank ≤ M.rank := by
  classical
  by_cases hne : (M.restrict A).covectors.Nonempty
  · obtain ⟨B, hBcard, hBshat⟩ := exists_shatters_card_eq_rank hne
    rw [shatters_restrict_iff] at hBshat
    let B' : Finset E := B.image Subtype.val
    have hB'shat : M.Shatters (B' : Set E) := by
      simpa [B', Finset.coe_image] using hBshat
    calc
      (M.restrict A).rank = B.card := hBcard.symm
      _ = B'.card := (Finset.card_image_of_injective B Subtype.val_injective).symm
      _ ≤ M.rank := card_le_rank_of_shatters hB'shat
  · rw [rank_eq_zero_of_covectors_eq_empty (Set.not_nonempty_iff_eq_empty.mp hne)]
    exact Nat.zero_le M.rank

/-- Deletion does not increase shattering rank. -/
theorem rank_delete_le [Finite E] (M : CovectorComplex E) (F : Set E) :
    (M.delete F).rank ≤ M.rank :=
  M.rank_restrict_le Fᶜ

/-- Contraction has shattering rank at most that of deletion. -/
theorem rank_contract_le_delete [Finite E] (M : CovectorComplex E) (F : Set E) :
    (M.contract F).rank ≤ (M.delete F).rank := by
  by_cases hne : (M.contract F).covectors.Nonempty
  · obtain ⟨B, hBcard, hBshat⟩ := exists_shatters_card_eq_rank hne
    exact hBcard ▸ card_le_rank_of_shatters (shatters_delete_of_contract hBshat)
  · rw [rank_eq_zero_of_covectors_eq_empty (Set.not_nonempty_iff_eq_empty.mp hne)]
    exact Nat.zero_le _

/-- Contraction does not increase shattering rank. -/
theorem rank_contract_le [Finite E] (M : CovectorComplex E) (F : Set E) :
    (M.contract F).rank ≤ M.rank :=
  (M.rank_contract_le_delete F).trans (M.rank_delete_le F)

/-- On any nonempty finite ground type `E`, `minusComplex E` has shattering rank
`Fintype.card E - 1`. -/
theorem rank_minusComplex [Fintype E] [Nonempty E] :
    (minusComplex E).rank = Fintype.card E - 1 := by
  classical
  have hne : (minusComplex E).covectors.Nonempty :=
    ⟨allNeg E, Classical.arbitrary E, allNeg_apply _⟩
  have hlt : (minusComplex E).rank < Fintype.card E := by
    refine lt_of_le_of_ne (minusComplex E).rank_le_card fun heq ↦ ?_
    have huniv : (minusComplex E).covectors = Set.univ :=
      covectors_eq_univ_of_rank_eq_natCard hne (by simpa [Nat.card_eq_fintype_card] using heq)
    have hall : allPos E ∈ (minusComplex E).covectors := huniv ▸ Set.mem_univ _
    exact allPos_notMem_minusComplex E hall
  have hge : Fintype.card E - 1 ≤ (minusComplex E).rank := by
    obtain ⟨e₀⟩ := ‹Nonempty E›
    let A : Finset E := Finset.univ.erase e₀
    have hAcard : A.card = Fintype.card E - 1 := by
      simp [A, Finset.card_erase_of_mem (Finset.mem_univ e₀)]
    have hAshat : (minusComplex E).Shatters (A : Set E) := by
      rw [shatters_iff]
      intro Y
      refine ⟨fun e ↦ if h : e ∈ A then Y ⟨e, h⟩ else -1, ⟨e₀, ?_⟩, fun a ↦ ?_⟩
      · have he0 : e₀ ∉ A := Finset.notMem_erase e₀ Finset.univ
        simp [he0]
      · simp
    exact hAcard ▸ card_le_rank_of_shatters hAshat
  omega

/-- On any nonempty finite ground type `E`, `directedCircuit E` has shattering rank
`Fintype.card E - 1`. -/
theorem rank_directedCircuit [Fintype E] [Nonempty E] :
    (directedCircuit E).rank = Fintype.card E - 1 := by
  classical
  have hne : (directedCircuit E).covectors.Nonempty := ⟨0, Or.inl rfl⟩
  have hlt : (directedCircuit E).rank < Fintype.card E := by
    refine lt_of_le_of_ne (directedCircuit E).rank_le_card fun heq ↦ ?_
    have huniv : (directedCircuit E).covectors = Set.univ :=
      covectors_eq_univ_of_rank_eq_natCard hne (by simpa [Nat.card_eq_fintype_card] using heq)
    have hall : allPos E ∈ (directedCircuit E).covectors := huniv ▸ Set.mem_univ _
    exact allPos_notMem_directedCircuit E hall
  have hge : Fintype.card E - 1 ≤ (directedCircuit E).rank := by
    by_cases h1 : Fintype.card E ≤ 1
    · omega
    · obtain ⟨e₀⟩ := ‹Nonempty E›
      let A : Finset E := Finset.univ.erase e₀
      have hAcard : A.card = Fintype.card E - 1 := by
        simp [A, Finset.card_erase_of_mem (Finset.mem_univ e₀)]
      have hAshat : (directedCircuit E).Shatters (A : Set E) := by
        rw [shatters_iff]
        intro Y
        by_cases hpos : ∃ a : A, Y a = 1
        · obtain ⟨a, ha⟩ := hpos
          refine ⟨fun e ↦ if h : e ∈ A then Y ⟨e, h⟩ else -1, Or.inr ⟨⟨a.val, ?_⟩, ⟨e₀, ?_⟩⟩, ?_⟩
          · simp [a.property, ha]
          · simp [A]
          · intro b
            simp
        · by_cases hneg : ∃ a : A, Y a = -1
          · obtain ⟨a, ha⟩ := hneg
            refine ⟨fun e ↦ if h : e ∈ A then Y ⟨e, h⟩ else 1, Or.inr ⟨⟨e₀, ?_⟩, ⟨a.val, ?_⟩⟩, ?_⟩
            · simp [A]
            · simp [a.property, ha]
            · intro b
              simp
          · refine ⟨0, Or.inl rfl, fun a ↦ ?_⟩
            rcases SignType.trichotomy (Y a) with h | h | h
            · exact False.elim (hneg ⟨a, h⟩)
            · exact h.symm
            · exact False.elim (hpos ⟨a, h⟩)
      exact hAcard ▸ card_le_rank_of_shatters hAshat
  omega

end ShatteringAndRank

/-! ### 3. Sharp Circuit Rigidity -/

section CircuitRigidity

variable {E : Type*}

/-- Under `[DecidableEq E]`, realizing a single-negative tope at `f` is equivalent to
`singleNeg f ∈ M.topes`. -/
theorem exists_tope_singleNeg_iff [DecidableEq E] (M : CovectorComplex E) (f : E) :
    (∃ T ∈ M.topes, T f = -1 ∧ ∀ g, g ≠ f → T g = 1) ↔ singleNeg f ∈ M.topes := by
  constructor
  · rintro ⟨T, hT, hTf, hTne⟩
    have hTeq : T = singleNeg f := funext fun g ↦ by
      by_cases hgf : g = f
      · subst hgf; simp [hTf]
      · simp [hgf, hTne g hgf]
    exact hTeq ▸ hT
  · intro hmem
    exact ⟨singleNeg f, hmem, singleNeg_self f, fun _ hgf ↦ singleNeg_of_ne hgf⟩

/-- If every single-negative vector `T^f` is a tope of `M` while `allPos E ∉ M.topes`, then no
nonzero nonnegative sign vector belongs to `M`. -/
theorem not_mem_of_nonneg_of_ne_zero_of_forall_singleNeg {M : CovectorComplex E}
    (hT : ∀ f : E, ∃ T ∈ M.topes, T f = -1 ∧ ∀ g, g ≠ f → T g = 1)
    (hR : allPos E ∉ M.topes)
    {X : E → SignType} (hnn : ∀ e, X e ≠ -1) (hne : X ≠ 0) :
    X ∉ M := by
  intro hX
  have hne' : ∃ e₀, X e₀ ≠ 0 := by
    by_contra! hzero
    exact hne (funext hzero)
  obtain ⟨e₀, he0⟩ := hne'
  obtain ⟨T, hTmem, -, hTne⟩ := hT e₀
  have hcomp : comp X T = allPos E := funext fun e ↦ by
    by_cases hXe : X e = 0
    · have hee0 : e ≠ e₀ := fun h ↦ he0 (h ▸ hXe)
      rw [comp_apply_of_zero T hXe, hTne e hee0, allPos_apply]
    · rcases SignType.trichotomy (X e) with h | h | h
      · exact False.elim (hnn e h)
      · exact False.elim (hXe h)
      · rw [comp_apply_of_ne_zero T hXe, h, allPos_apply]
  have hall : allPos E ∈ M := hcomp ▸ M.comp_mem hX hTmem.1
  exact hR ⟨hall, isFullSupport_allPos E⟩

private def compList {E : Type*} (L : List (E → SignType)) : E → SignType :=
  L.foldr comp 0

private theorem compList_mem {E : Type*} {M : CovectorComplex E} :
    ∀ {L : List (E → SignType)}, L ≠ [] → (∀ U ∈ L, U ∈ M) → compList L ∈ M
  | [], hne, _ => False.elim (hne rfl)
  | [U], _, hU => by
    simpa [compList] using hU U List.mem_cons_self
  | U :: V :: rest, _, hU => by
    have hrest : compList (V :: rest) ∈ M :=
      compList_mem (List.cons_ne_nil V rest) (fun W hW ↦ hU W (List.mem_cons_of_mem U hW))
    exact M.comp_mem (hU U List.mem_cons_self) hrest

private theorem compList_apply_eq_zero {E : Type*} {L : List (E → SignType)} {e : E}
    (h0 : ∀ U ∈ L, U e = 0) : compList L e = 0 := by
  induction L with
  | nil => rfl
  | cons U rest ih =>
    have hU : U e = 0 := h0 U List.mem_cons_self
    have hrest : compList rest e = 0 := ih (fun V hV ↦ h0 V (List.mem_cons_of_mem U hV))
    rw [compList, List.foldr_cons, comp_apply_of_zero _ hU]
    exact hrest

private theorem compList_apply_eq_of_mem {E : Type*} {L : List (E → SignType)} {e : E}
    {s : SignType} (hs : s ≠ 0) (hsub : ∀ U ∈ L, U e = 0 ∨ U e = s)
    (hex : ∃ U ∈ L, U e = s) : compList L e = s := by
  induction L with
  | nil =>
    obtain ⟨_, hmem, -⟩ := hex
    cases hmem
  | cons U rest ih =>
    have hrest_sub : ∀ V ∈ rest, V e = 0 ∨ V e = s :=
      fun V hV ↦ hsub V (List.mem_cons_of_mem U hV)
    rcases hsub U List.mem_cons_self with hU0 | hUs
    · obtain ⟨V, hV, hVs⟩ := hex
      rcases List.mem_cons.mp hV with rfl | hVrest
      · rw [hU0] at hVs
        exact False.elim (hs hVs.symm)
      · have hrest : compList rest e = s := ih hrest_sub ⟨V, hVrest, hVs⟩
        rw [compList, List.foldr_cons, comp_apply_of_zero _ hU0]
        exact hrest
    · rw [compList, List.foldr_cons, comp_apply_of_ne_zero _ (hUs ▸ hs), hUs]

private theorem exists_zero_on_finset_singleNeg_mem {M : CovectorComplex E}
    (hT : ∀ f : E, ∃ T ∈ M.topes, T f = -1 ∧ ∀ g, g ≠ f → T g = 1)
    (hR : allPos E ∉ M.topes)
    (Z : Finset E) :
    ∀ {p q : E}, p ≠ q → p ∉ Z → q ∉ Z →
      ∃ U ∈ M, U q = -1 ∧ (∀ z ∈ Z, U z = 0) ∧ (∀ e, e ∉ Z → e ≠ q → U e = 1) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro p q _ _ _
    obtain ⟨T, hTmem, hTq, hTne⟩ := hT q
    exact ⟨T, hTmem.1, hTq, fun _ hz ↦ False.elim (Finset.notMem_empty _ hz),
      fun e _ heq ↦ hTne e heq⟩
  | @insert r Z hrZ ih =>
    intro p q hpq hpZ' hqZ'
    have hpZ : p ∉ Z := fun h ↦ hpZ' (Finset.mem_insert_of_mem h)
    have hqZ : q ∉ Z := fun h ↦ hqZ' (Finset.mem_insert_of_mem h)
    have hpr : p ≠ r := fun h ↦ hpZ' (h ▸ Finset.mem_insert_self r Z)
    have hqr : q ≠ r := fun h ↦ hqZ' (h ▸ Finset.mem_insert_self r Z)
    obtain ⟨U₁, hU₁, hU₁q, hU₁Z, hU₁out⟩ := ih hpq hpZ hqZ
    obtain ⟨U₂, hU₂, hU₂r, hU₂Z, hU₂out⟩ := ih hpr hpZ hrZ
    have hU₁r : U₁ r = 1 := hU₁out r hrZ hqr.symm
    have hU₂q : U₂ q = 1 := hU₂out q hqZ hqr
    have hrS : r ∈ separator U₁ U₂ := ⟨by simp [hU₁r, hU₂r], by simp [hU₁r]⟩
    have hS : ∀ e, e ∈ separator U₁ U₂ ↔ e = q ∨ e = r := by
      intro e
      constructor
      · intro he
        by_contra hne
        push Not at hne
        by_cases heZ : e ∈ Z
        · exact he.2 (hU₁Z e heZ)
        · have h1 := hU₁out e heZ hne.1
          have h2 := hU₂out e heZ hne.2
          have hopp := he.1
          rw [h1, h2] at hopp
          cases hopp
      · rintro (rfl | rfl)
        · exact ⟨by simp [hU₁q, hU₂q], by simp [hU₁q]⟩
        · exact hrS
    obtain ⟨V, hV, hVr, hVout⟩ := M.strongElimination U₁ hU₁ U₂ hU₂ r hrS
    have hVZ' : ∀ z ∈ insert r Z, V z = 0 := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzZ
      · exact hVr
      · have hzS : z ∉ separator U₁ U₂ := fun hz_in ↦ by
          rcases (hS z).mp hz_in with rfl | rfl
          · exact hqZ hzZ
          · exact hrZ hzZ
        rw [hVout z hzS, comp_apply_of_zero U₂ (hU₁Z z hzZ), hU₂Z z hzZ]
    have hVout' : ∀ e, e ∉ insert r Z → e ≠ q → V e = 1 := by
      intro e heZ' heq
      have heZ : e ∉ Z := fun h ↦ heZ' (Finset.mem_insert_of_mem h)
      have her : e ≠ r := fun h ↦ heZ' (h ▸ Finset.mem_insert_self r Z)
      have heS : e ∉ separator U₁ U₂ := fun he_in ↦ by
        rcases (hS e).mp he_in with h | h <;> contradiction
      rw [hVout e heS, comp_apply_of_ne_zero U₂ (by simp [hU₁out e heZ heq]), hU₁out e heZ heq]
    have hVq : V q = -1 := by
      by_contra hVq_ne
      have hVnn : ∀ e, V e ≠ -1 := by
        intro e
        by_cases heq : e = q
        · exact heq ▸ hVq_ne
        · by_cases heZ' : e ∈ insert r Z
          · rw [hVZ' e heZ']; decide
          · rw [hVout' e heZ' heq]; decide
      have hVp : V p = 1 := hVout' p hpZ' hpq
      have hVne : V ≠ 0 := fun h0 ↦ by
        have hp0 := congr_fun h0 p
        rw [hVp] at hp0
        cases hp0
      exact not_mem_of_nonneg_of_ne_zero_of_forall_singleNeg hT hR hVnn hVne hV
    exact ⟨V, hV, hVq, hVZ', hVout'⟩

private theorem twoElem_mem_of_forall_singleNeg [Finite E] [DecidableEq E] {M : CovectorComplex E}
    (hT : ∀ f : E, ∃ T ∈ M.topes, T f = -1 ∧ ∀ g, g ≠ f → T g = 1)
    (hR : allPos E ∉ M.topes)
    {p q : E} (hpq : p ≠ q) :
    (fun e ↦ if e = p then (1 : SignType) else if e = q then -1 else 0) ∈ M := by
  have := Fintype.ofFinite E
  let Z : Finset E := (Finset.univ.erase p).erase q
  have hpZ : p ∉ Z := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hqZ : q ∉ Z := Finset.notMem_erase q _
  obtain ⟨U, hU, hUq, hUZ, hUout⟩ :=
    exists_zero_on_finset_singleNeg_mem hT hR Z hpq hpZ hqZ
  have hUeq : U = fun e ↦ if e = p then 1 else if e = q then -1 else 0 := funext fun e ↦ by
    by_cases hep : e = p
    · subst hep; simp [hUout e hpZ hpq]
    · by_cases heq : e = q
      · subst heq; simp [hep, hUq]
      · have heZ : e ∈ Z := by
          simp [Z, heq, hep]
        simp [hep, heq, hUZ e heZ]
  exact hUeq ▸ hU

/-- Sharp circuit rigidity (part 2): on a finite ground type `E`, if every single-negative vector
`T^f` is a tope of `M` and `allPos E ∉ M.topes`, then every nonzero covector of
`directedCircuit E` belongs to `M`. -/
theorem directedCircuit_sdiff_zero_subset_of_forall_singleNeg [Finite E] {M : CovectorComplex E}
    (hT : ∀ f : E, ∃ T ∈ M.topes, T f = -1 ∧ ∀ g, g ≠ f → T g = 1)
    (hR : allPos E ∉ M.topes)
    {X : E → SignType} (hX : X ∈ directedCircuit E) (hne : X ≠ 0) :
    X ∈ M := by
  classical
  rcases hX with rfl | ⟨⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩⟩
  · exact False.elim (hne rfl)
  have := Fintype.ofFinite E
  let Evec : E → E → E → SignType :=
    fun p q e ↦ if e = p then 1 else if e = q then -1 else 0
  let Pfin : Finset E := Finset.univ.filter (fun e ↦ X e = 1)
  let Nfin : Finset E := Finset.univ.filter (fun e ↦ X e = -1)
  let L : List (E → SignType) :=
    Pfin.toList.map (fun p ↦ Evec p q₀) ++ Nfin.toList.map (fun q ↦ Evec p₀ q)
  have hp₀P : p₀ ∈ Pfin := Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀⟩
  have hq₀N : q₀ ∈ Nfin := Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀⟩
  have hLne : L ≠ [] := by
    intro hL
    have hmem : Evec p₀ q₀ ∈ L := List.mem_append_left _
      (List.mem_map.mpr ⟨p₀, Finset.mem_toList.mpr hp₀P, rfl⟩)
    rw [hL] at hmem
    cases hmem
  have hLmem : ∀ U ∈ L, U ∈ M := by
    intro U hU
    rcases List.mem_append.mp hU with hP | hN
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hP
      have hp1 : X p = 1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
      have hpq : p ≠ q₀ := fun h ↦ by rw [h, hq₀] at hp1; cases hp1
      exact twoElem_mem_of_forall_singleNeg hT hR hpq
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hN
      have hqn : X q = -1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
      have hpq : p₀ ≠ q := fun h ↦ by rw [h, hqn] at hp₀; cases hp₀
      exact twoElem_mem_of_forall_singleNeg hT hR hpq
  have hcomp_eq : compList L = X := funext fun e ↦ by
    rcases SignType.trichotomy (X e) with hXe | hXe | hXe
    · have heN : e ∈ Nfin := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hXe⟩
      have hsub : ∀ U ∈ L, U e = 0 ∨ U e = -1 := by
        intro U hU
        rcases List.mem_append.mp hU with hP | hN
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hP
          have hp1 : X p = 1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
          have hep : e ≠ p := fun h ↦ by rw [h, hp1] at hXe; cases hXe
          by_cases heq : e = q₀
          · subst heq; simp [Evec, hep]
          · simp [Evec, hep, heq]
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hN
          have hep₀ : e ≠ p₀ := fun h ↦ by rw [h, hp₀] at hXe; cases hXe
          by_cases heq : e = q
          · subst heq; simp [Evec, hep₀]
          · simp [Evec, hep₀, heq]
      have hex : ∃ U ∈ L, U e = -1 := by
        refine ⟨Evec p₀ e, List.mem_append_right _
          (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heN, rfl⟩), ?_⟩
        have hep₀ : e ≠ p₀ := fun h ↦ by rw [h, hp₀] at hXe; cases hXe
        simp [Evec, hep₀]
      rw [compList_apply_eq_of_mem (by decide) hsub hex, hXe]
    · have h0 : ∀ U ∈ L, U e = 0 := by
        intro U hU
        rcases List.mem_append.mp hU with hP | hN
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hP
          have hp1 : X p = 1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
          have hep : e ≠ p := fun h ↦ by rw [h, hp1] at hXe; cases hXe
          have heq₀ : e ≠ q₀ := fun h ↦ by rw [h, hq₀] at hXe; cases hXe
          simp [Evec, hep, heq₀]
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hN
          have hqn : X q = -1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
          have hep₀ : e ≠ p₀ := fun h ↦ by rw [h, hp₀] at hXe; cases hXe
          have heq : e ≠ q := fun h ↦ by rw [h, hqn] at hXe; cases hXe
          simp [Evec, hep₀, heq]
      rw [compList_apply_eq_zero h0, hXe]
    · have heP : e ∈ Pfin := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hXe⟩
      have hsub : ∀ U ∈ L, U e = 0 ∨ U e = 1 := by
        intro U hU
        rcases List.mem_append.mp hU with hP | hN
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hP
          have heq₀ : e ≠ q₀ := fun h ↦ by rw [h, hq₀] at hXe; cases hXe
          by_cases hep : e = p <;> simp [Evec, hep, heq₀]
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hN
          have hqn : X q = -1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
          have heq : e ≠ q := fun h ↦ by rw [h, hqn] at hXe; cases hXe
          by_cases hep₀ : e = p₀ <;> simp [Evec, hep₀, heq]
      have hex : ∃ U ∈ L, U e = 1 := by
        refine ⟨Evec e q₀, List.mem_append_left _
          (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heP, rfl⟩), ?_⟩
        simp [Evec]
      rw [compList_apply_eq_of_mem (by decide) hsub hex, hXe]
  exact hcomp_eq ▸ compList_mem hLne hLmem

/-- Sharp circuit rigidity (part 3, `Nat.card` form): on any nonempty finite ground type `E`, if
every single-negative vector `T^f` is a tope of `M` and `allPos E ∉ M.topes`, then
`M.rank = Nat.card E - 1`. -/
theorem rank_eq_natCard_sub_one_of_forall_singleNeg [Finite E] [Nonempty E]
    {M : CovectorComplex E}
    (hT : ∀ f : E, ∃ T ∈ M.topes, T f = -1 ∧ ∀ g, g ≠ f → T g = 1)
    (hR : allPos E ∉ M.topes) :
    M.rank = Nat.card E - 1 := by
  classical
  have hne : M.covectors.Nonempty := by
    obtain ⟨T, hTmem, -⟩ := hT (Classical.arbitrary E)
    exact ⟨T, hTmem.1⟩
  have hlt : M.rank < Nat.card E := by
    refine lt_of_le_of_ne M.rank_le_natCard fun heq ↦ ?_
    have huniv : M.covectors = Set.univ := covectors_eq_univ_of_rank_eq_natCard hne heq
    exact hR ⟨huniv ▸ Set.mem_univ _, isFullSupport_allPos E⟩
  have hge : Nat.card E - 1 ≤ M.rank := by
    by_cases hcard : Nat.card E < 2
    · omega
    · have := Fintype.ofFinite E
      obtain ⟨e₀⟩ := ‹Nonempty E›
      let A : Finset E := Finset.univ.erase e₀
      have hAcard : A.card = Nat.card E - 1 := by
        simp [A, Finset.card_erase_of_mem (Finset.mem_univ e₀), Nat.card_eq_fintype_card]
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hAshat : M.Shatters (A : Set E) := by
        rw [shatters_iff]
        intro Y
        by_cases hneg : ∃ a : A, Y a = -1
        · obtain ⟨a, ha⟩ := hneg
          let X : E → SignType := fun e ↦ if h : e ∈ A then Y ⟨e, h⟩ else 1
          have hXdir : X ∈ directedCircuit E :=
            Or.inr ⟨⟨e₀, by simp [X, A]⟩, ⟨a.val, by simp [X, ha]⟩⟩
          have hXne : X ≠ 0 := fun h0 ↦ by
            have := congr_fun h0 e₀
            simp [X, A] at this
          refine ⟨X, directedCircuit_sdiff_zero_subset_of_forall_singleNeg hT hR hXdir hXne,
            fun b ↦ ?_⟩
          simp [X]
        · by_cases hpos : ∃ a : A, Y a = 1
          · obtain ⟨a, ha⟩ := hpos
            let X : E → SignType := fun e ↦ if h : e ∈ A then Y ⟨e, h⟩ else -1
            have hXdir : X ∈ directedCircuit E :=
              Or.inr ⟨⟨a.val, by simp [X, ha]⟩, ⟨e₀, by simp [X, A]⟩⟩
            have hXne : X ≠ 0 := fun h0 ↦ by
              have := congr_fun h0 e₀
              simp [X, A] at this
            refine ⟨X, directedCircuit_sdiff_zero_subset_of_forall_singleNeg hT hR hXdir hXne,
              fun b ↦ ?_⟩
            simp [X]
          · obtain ⟨p, hpA⟩ := hAne
            have hpe0 : p ≠ e₀ := Finset.ne_of_mem_erase hpA
            let Ep : E → SignType := fun e ↦ if e = p then 1 else if e = e₀ then -1 else 0
            let Eq : E → SignType := fun e ↦ if e = e₀ then 1 else if e = p then -1 else 0
            have hEp_mem : Ep ∈ M := by
              refine directedCircuit_sdiff_zero_subset_of_forall_singleNeg hT hR ?_ ?_
              · exact Or.inr ⟨⟨p, by simp [Ep]⟩, ⟨e₀, by simp [Ep, hpe0.symm]⟩⟩
              · intro h0
                have := congr_fun h0 p
                simp [Ep] at this
            have hEq_mem : Eq ∈ M := by
              refine directedCircuit_sdiff_zero_subset_of_forall_singleNeg hT hR ?_ ?_
              · exact Or.inr ⟨⟨e₀, by simp [Eq]⟩, ⟨p, by simp [Eq, hpe0]⟩⟩
              · intro h0
                have := congr_fun h0 e₀
                simp [Eq] at this
            have hpS : p ∈ separator Ep Eq :=
              ⟨by simp [Ep, Eq, hpe0], by simp [Ep]⟩
            obtain ⟨Z, hZ, hZp, hZout⟩ := M.strongElimination Ep hEp_mem Eq hEq_mem p hpS
            refine ⟨Z, hZ, fun b ↦ ?_⟩
            have hYb0 : Y b = 0 := by
              rcases SignType.trichotomy (Y b) with h | h | h
              · exact False.elim (hneg ⟨b, h⟩)
              · exact h
              · exact False.elim (hpos ⟨b, h⟩)
            rw [hYb0]
            by_cases hbp : b.val = p
            · exact hbp ▸ hZp
            · have hbe0 : b.val ≠ e₀ := Finset.ne_of_mem_erase b.property
              have hbS : b.val ∉ separator Ep Eq := fun hb_in ↦ by
                have := hb_in.2
                simp [Ep, hbp, hbe0] at this
              rw [hZout b.val hbS]
              simp [Ep, Eq, hbp, hbe0]
      exact hAcard ▸ card_le_rank_of_shatters hAshat
  omega

/-- Sharp circuit rigidity (part 3, `Fintype.card` form). -/
theorem rank_eq_card_sub_one_of_forall_singleNeg [Fintype E] [Nonempty E]
    {M : CovectorComplex E}
    (hT : ∀ f : E, ∃ T ∈ M.topes, T f = -1 ∧ ∀ g, g ≠ f → T g = 1)
    (hR : allPos E ∉ M.topes) :
    M.rank = Fintype.card E - 1 := by
  simpa only [Nat.card_eq_fintype_card] using rank_eq_natCard_sub_one_of_forall_singleNeg hT hR

/-- Sharp circuit rigidity (part 4): an oriented matroid on a finite ground type `E` containing
every single-negative tope `T^f` and omitting `allPos E` must equal `directedCircuit E`. -/
theorem eq_directedCircuit_of_isOrientedMatroid_of_forall_singleNeg [Finite E]
    {M : CovectorComplex E} (hM : M.IsOrientedMatroid)
    (hT : ∀ f : E, ∃ T ∈ M.topes, T f = -1 ∧ ∀ g, g ≠ f → T g = 1)
    (hR : allPos E ∉ M.topes) :
    M = directedCircuit E := by
  ext X
  simp only [mem_covectors_iff]
  constructor
  · intro hX
    by_cases hX0 : X = 0
    · exact hX0 ▸ isOrientedMatroid_directedCircuit E
    · have hneg : ∃ j : E, X j = -1 := by
        by_contra! hnn
        exact not_mem_of_nonneg_of_ne_zero_of_forall_singleNeg hT hR hnn hX0 hX
      obtain ⟨j, hj⟩ := hneg
      have hnegX : -X ∈ M := hM.neg_mem hX
      have hnegX_ne : -X ≠ 0 := fun h0 ↦ by
        have := congr_fun h0 j
        simp [hj] at this
      have hpos : ∃ i : E, X i = 1 := by
        by_contra! hnp
        have hnn' : ∀ e, (-X) e ≠ -1 := fun e he ↦ hnp e (by simpa using congrArg Neg.neg he)
        exact not_mem_of_nonneg_of_ne_zero_of_forall_singleNeg hT hR hnn' hnegX_ne hnegX
      exact Or.inr ⟨hpos, ⟨j, hj⟩⟩
  · intro hX
    by_cases hX0 : X = 0
    · exact hX0 ▸ hM.zero_mem
    · exact directedCircuit_sdiff_zero_subset_of_forall_singleNeg hT hR hX hX0

/-- Sharpness witness for circuit rigidity: on any nontrivial finite ground type `E`,
`minusComplex E` satisfies all single-negative tope hypotheses, omits `allPos E`, is simple, has
shattering rank `Nat.card E - 1`, yet is not an oriented matroid, strictly contains
`(directedCircuit E).covectors \ {0}`, and differs from `directedCircuit E`. -/
theorem minusComplex_circuitRigidity_sharpness (E : Type*) [Finite E] [Nontrivial E] :
    (∀ f : E, ∃ T ∈ (minusComplex E).topes, T f = -1 ∧ ∀ g, g ≠ f → T g = 1) ∧
      allPos E ∉ (minusComplex E).topes ∧
      (minusComplex E).IsSimple ∧
      (minusComplex E).rank = Nat.card E - 1 ∧
      ¬ (minusComplex E).IsOrientedMatroid ∧
      ((directedCircuit E).covectors \ {0}) ⊂ (minusComplex E).covectors ∧
      minusComplex E ≠ directedCircuit E := by
  classical
  have hT : ∀ f : E, ∃ T ∈ (minusComplex E).topes, T f = -1 ∧ ∀ g, g ≠ f → T g = 1 :=
    fun f ↦ (exists_tope_singleNeg_iff (minusComplex E) f).mpr (singleNeg_mem_topes_minusComplex f)
  have hR : allPos E ∉ (minusComplex E).topes :=
    fun h ↦ allPos_notMem_minusComplex E h.1
  have hssub : ((directedCircuit E).covectors \ {0}) ⊂ (minusComplex E).covectors := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun hEq ↦ ?_⟩
    · rintro X ⟨hXdc, hX0⟩
      rcases hXdc with rfl | ⟨-, ⟨j, hj⟩⟩
      · exact False.elim (hX0 rfl)
      · exact ⟨j, hj⟩
    · let e : E := Classical.arbitrary E
      have hallNeg_mem : allNeg E ∈ (minusComplex E).covectors := ⟨e, allNeg_apply e⟩
      rw [← hEq] at hallNeg_mem
      rcases hallNeg_mem.1 with h0 | ⟨⟨i, hi⟩, -⟩
      · have := congr_fun h0 e
        simp [allNeg_apply] at this
      · simp [allNeg_apply] at hi
  have hne : minusComplex E ≠ directedCircuit E := fun h ↦
    not_isOrientedMatroid_minusComplex E (h ▸ isOrientedMatroid_directedCircuit E)
  exact ⟨hT, hR, isSimple_minusComplex,
    rank_eq_natCard_sub_one_of_forall_singleNeg hT hR,
    not_isOrientedMatroid_minusComplex E, hssub, hne⟩

end CircuitRigidity

/-! ### 4. Abstract Kirchberger Theorems for COMs and OMs -/

section Kirchberger

variable {E : Type*}

/-- Abstract Kirchberger theorem (deletion / restriction form): in a nonempty covector complex `M`
on a finite ground type `E`, if `allPos C ∈ (M.restrict C).topes` for every `C : Finset E` of
cardinality `M.rank + 1`, then `allPos E ∈ M.topes`. -/
theorem allPos_mem_topes_of_restrict [Finite E] {M : CovectorComplex E}
    (hne : M.covectors.Nonempty)
    (hC : ∀ C : Finset E, C.card = M.rank + 1 → allPos C ∈ (M.restrict (C : Set E)).topes) :
    allPos E ∈ M.topes := by
  classical
  by_contra hnot
  have hr_lt : M.rank < Nat.card E := by
    refine lt_of_le_of_ne M.rank_le_natCard fun hr_eq ↦ ?_
    have huniv : M.covectors = Set.univ := covectors_eq_univ_of_rank_eq_natCard hne hr_eq
    exact hnot ⟨huniv ▸ Set.mem_univ _, isFullSupport_allPos E⟩
  have := Fintype.ofFinite E
  have huniv_not :
      allPos (Finset.univ : Finset E) ∉
        (M.restrict ((Finset.univ : Finset E) : Set E)).topes := by
    intro hmem
    obtain ⟨X, hX, hX1⟩ :=
      (allPos_mem_topes_restrict_iff M ((Finset.univ : Finset E) : Set E)).mp hmem
    have hXeq : X = allPos E := funext fun e ↦ hX1 e (Finset.mem_coe.mpr (Finset.mem_univ e))
    exact hnot ⟨hXeq ▸ hX, isFullSupport_allPos E⟩
  let P : ℕ → Prop := fun n ↦
    ∃ A : Finset E, A.card = n ∧ allPos A ∉ (M.restrict (A : Set E)).topes
  have hexP : ∃ n, P n := ⟨(Finset.univ : Finset E).card, Finset.univ, rfl, huniv_not⟩
  obtain ⟨A, hAcard, hA⟩ := Nat.find_spec hexP
  have hAmin : ∀ B : Finset E, B.card < A.card →
      allPos B ∈ (M.restrict (B : Set E)).topes := by
    intro B hB
    by_contra hBnot
    exact Nat.find_min hexP (hAcard ▸ hB) ⟨B, rfl, hBnot⟩
  have hArank : M.rank + 2 ≤ A.card := by
    by_contra hAle
    have hAle' : A.card ≤ M.rank + 1 := Nat.lt_succ_iff.mp (lt_of_not_ge hAle)
    have hmr1_le : M.rank + 1 ≤ (Finset.univ : Finset E).card := by
      simpa [Nat.card_eq_fintype_card] using hr_lt
    obtain ⟨C, hAC, -, hCcard⟩ :=
      Finset.exists_subsuperset_card_eq (Finset.subset_univ A) hAle' hmr1_le
    obtain ⟨X, hX, hX1⟩ := (allPos_mem_topes_restrict_iff M (C : Set E)).mp (hC C hCcard)
    exact hA ((allPos_mem_topes_restrict_iff M (A : Set E)).mpr
      ⟨X, hX, fun a ha ↦ hX1 a (Finset.mem_coe.mpr (hAC (Finset.mem_coe.mp ha)))⟩)
  let M_A : CovectorComplex ↥(A : Set E) := M.restrict (A : Set E)
  have hT_A : ∀ f : ↥(A : Set E),
      ∃ T ∈ M_A.topes, T f = -1 ∧ ∀ g, g ≠ f → T g = 1 := by
    intro f
    let B : Finset E := A.erase f.val
    have hBf_card : B.card < A.card := Finset.card_erase_lt_of_mem (Finset.mem_coe.mp f.property)
    obtain ⟨X₀, hX₀, hX₀1⟩ :=
      (allPos_mem_topes_restrict_iff M (B : Set E)).mp (hAmin B hBf_card)
    let X : ↥(A : Set E) → SignType := fun a ↦ X₀ a.val
    have hX_mem : X ∈ M_A := ⟨X₀, hX₀, fun _ ↦ rfl⟩
    have hX_ne : ∀ g : ↥(A : Set E), g ≠ f → X g = 1 := by
      intro g hgf
      have hgB : g.val ∈ B := Finset.mem_erase.mpr
        ⟨fun h ↦ hgf (Subtype.ext h), Finset.mem_coe.mp g.property⟩
      exact hX₀1 g.val (Finset.mem_coe.mpr hgB)
    have hXf_neg : X f = -1 := by
      rcases SignType.trichotomy (X f) with h | h | h
      · exact h
      · have hBcard_ge : M.rank ≤ B.card := by
          have := Finset.card_erase_add_one (Finset.mem_coe.mp f.property)
          change B.card + 1 = A.card at this
          omega
        obtain ⟨C₀, hC₀B, hC₀card⟩ := Finset.exists_subset_card_eq hBcard_ge
        let C : Finset E := insert f.val C₀
        have hfC₀ : f.val ∉ C₀ := fun hf_in ↦
          Finset.notMem_erase f.val A (hC₀B hf_in)
        have hCcard : C.card = M.rank + 1 := by
          rw [Finset.card_insert_of_notMem hfC₀, hC₀card]
        obtain ⟨Y₀, hY₀, hY₀1⟩ :=
          (allPos_mem_topes_restrict_iff M (C : Set E)).mp (hC C hCcard)
        let Y : ↥(A : Set E) → SignType := fun a ↦ Y₀ a.val
        have hY_mem : Y ∈ M_A := ⟨Y₀, hY₀, fun _ ↦ rfl⟩
        have hYf : Y f = 1 := hY₀1 f.val (Finset.mem_coe.mpr (Finset.mem_insert_self f.val C₀))
        have hcomp_all : comp X Y = allPos ↥(A : Set E) := funext fun g ↦ by
          by_cases hgf : g = f
          · subst hgf; rw [comp_apply_of_zero Y h, hYf, allPos_apply]
          · rw [comp_apply_of_ne_zero Y (by simp [hX_ne g hgf]), hX_ne g hgf, allPos_apply]
        have hcomp_mem : allPos ↥(A : Set E) ∈ M_A := hcomp_all ▸ M_A.comp_mem hX_mem hY_mem
        exact False.elim (hA ⟨hcomp_mem, isFullSupport_allPos _⟩)
      · have hX_all : X = allPos ↥(A : Set E) := funext fun g ↦ by
          by_cases hgf : g = f
          · subst hgf; exact h
          · exact hX_ne g hgf
        exact False.elim (hA ⟨hX_all ▸ hX_mem, isFullSupport_allPos _⟩)
    refine ⟨X, ⟨hX_mem, fun g ↦ ?_⟩, hXf_neg, hX_ne⟩
    by_cases hgf : g = f
    · subst hgf; simp [hXf_neg]
    · simp [hX_ne g hgf]
  have hAne : Nonempty ↥(A : Set E) := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    exact ⟨⟨a, Finset.mem_coe.mpr ha⟩⟩
  have hrank_A : M_A.rank = A.card - 1 := by
    simpa [Nat.card_eq_finsetCard] using
      rank_eq_natCard_sub_one_of_forall_singleNeg (M := M_A) hT_A hA
  have hle : M_A.rank ≤ M.rank := M.rank_restrict_le (A : Set E)
  omega

/-- Abstract Kirchberger theorem (contraction form): in a nonempty covector complex `M` on a
finite ground type `E`, if `allPos ↥(((C : Set E)ᶜ)ᶜ) ∈ (M.contract (C : Set E)ᶜ).topes` for
every `C : Finset E` of cardinality `M.rank + 1`, then `allPos E ∈ M.topes`. -/
theorem allPos_mem_topes_of_contract [Finite E] {M : CovectorComplex E}
    (hne : M.covectors.Nonempty)
    (hC : ∀ C : Finset E, C.card = M.rank + 1 →
      allPos ↥(((C : Set E)ᶜ)ᶜ) ∈ (M.contract (C : Set E)ᶜ).topes) :
    allPos E ∈ M.topes := by
  refine allPos_mem_topes_of_restrict hne fun C hCcard ↦ ?_
  obtain ⟨X, hX, -, hX1⟩ := (allPos_mem_topes_contract_iff M (C : Set E)ᶜ).mp (hC C hCcard)
  exact (allPos_mem_topes_restrict_iff M (C : Set E)).mpr
    ⟨X, hX, fun c hc ↦ hX1 c (fun hc' ↦ hc' hc)⟩

/-- Abstract Kirchberger separation theorem for complementary subsets (`V ∪ W = Set.univ`): in a
nonempty covector complex `M` on a finite ground type `E`, a disjoint partition `(V, W)` of `E` is
separable in `M` whenever `(V ∩ C, W ∩ C)` is separable for every `C : Finset E` of cardinality
`M.rank + 1`. -/
theorem isSeparable_of_finset_card_eq_of_union_eq_univ [Finite E] {M : CovectorComplex E}
    (hne : M.covectors.Nonempty) {V W : Set E} (hdisj : Disjoint V W)
    (hcov : V ∪ W = Set.univ)
    (hC : ∀ C : Finset E, C.card = M.rank + 1 → M.IsSeparable (V ∩ C) (W ∩ C)) :
    M.IsSeparable V W := by
  classical
  let ε : E → SignType := fun e ↦ if e ∈ W then -1 else 1
  have hε : IsFullSupport ε := fun e ↦ by by_cases hw : e ∈ W <;> simp [ε, hw]
  let M' : CovectorComplex E := M.reorient ε hε
  have hne' : M'.covectors.Nonempty := by
    obtain ⟨X, hX⟩ := hne
    refine ⟨fun e ↦ ε e * X e, ?_⟩
    simpa [M', hε.mul_mul_self X] using hX
  have hall : allPos E ∈ M'.topes := by
    refine allPos_mem_topes_of_restrict hne' fun C hCcard ↦ ?_
    have hCcard' : C.card = M.rank + 1 := by
      simpa [M', rank_reorient] using hCcard
    obtain ⟨X, hX, hXV, hXW⟩ := hC C hCcard'
    have hX' : (fun e ↦ ε e * X e) ∈ M' := by
      simpa [M', hε.mul_mul_self X] using hX
    refine (allPos_mem_topes_restrict_iff M' (C : Set E)).mpr ⟨fun e ↦ ε e * X e, hX', ?_⟩
    intro c hc
    by_cases hcW : c ∈ W
    · have hcWC : c ∈ W ∩ (C : Set E) := ⟨hcW, hc⟩
      simp [ε, hcW, hXW c hcWC]
    · have hcV : c ∈ V := (hcov ▸ Set.mem_univ c).resolve_right hcW
      have hcVC : c ∈ V ∩ (C : Set E) := ⟨hcV, hc⟩
      simp [ε, hcW, hXV c hcVC]
  have hε_mem : ε ∈ M := by
    have hmem := (mem_reorient_iff M hε (allPos E)).mp hall.1
    simpa using hmem
  refine ⟨ε, hε_mem, fun v hv ↦ ?_, fun w hw ↦ ?_⟩
  · simp [ε, Set.disjoint_left.mp hdisj hv]
  · simp [ε, hw]

private theorem isSeparable_inter_of_contract {M : CovectorComplex E} {V W : Set E}
    {C : Finset E}
    (hsep : (M.contract (C : Set E)ᶜ).IsSeparable (Subtype.val ⁻¹' V) (Subtype.val ⁻¹' W)) :
    M.IsSeparable (V ∩ C) (W ∩ C) := by
  obtain ⟨Y, hY, hYV, hYW⟩ := hsep
  obtain ⟨X, hX, -, hXY⟩ := (mem_contract_iff M (C : Set E)ᶜ Y).mp hY
  refine ⟨X, hX, ?_, ?_⟩
  · rintro v ⟨hvV, hvC⟩
    have hc : v ∈ ((C : Set E)ᶜ)ᶜ := not_not.mpr hvC
    rw [← hXY ⟨v, hc⟩, hYV ⟨v, hc⟩ hvV]
  · rintro w ⟨hwW, hwC⟩
    have hc : w ∈ ((C : Set E)ᶜ)ᶜ := not_not.mpr hwC
    rw [← hXY ⟨w, hc⟩, hYW ⟨w, hc⟩ hwW]

/-- Abstract Kirchberger separation theorem (contraction form) for complementary subsets
(`V ∪ W = Set.univ`): in a nonempty covector complex `M` on a finite ground type `E`, a disjoint
partition `(V, W)` of `E` is separable in `M` whenever
`(Subtype.val ⁻¹' V, Subtype.val ⁻¹' W)` is separable in `M.contract (C : Set E)ᶜ` for every
`C : Finset E` of cardinality `M.rank + 1`. -/
theorem isSeparable_of_finset_card_eq_of_union_eq_univ_contract [Finite E]
    {M : CovectorComplex E} (hne : M.covectors.Nonempty) {V W : Set E} (hdisj : Disjoint V W)
    (hcov : V ∪ W = Set.univ)
    (hC : ∀ C : Finset E, C.card = M.rank + 1 →
      (M.contract (C : Set E)ᶜ).IsSeparable (Subtype.val ⁻¹' V) (Subtype.val ⁻¹' W)) :
    M.IsSeparable V W :=
  isSeparable_of_finset_card_eq_of_union_eq_univ hne hdisj hcov fun C hCcard ↦
    isSeparable_inter_of_contract (hC C hCcard)

/-- Sharp abstract Kirchberger separation theorem using the restriction rank
`(M.restrict (V ∪ W)).rank + 1`. -/
theorem isSeparable_of_finset_card_eq_rank_restrict [Finite E] {M : CovectorComplex E}
    (hne : M.covectors.Nonempty) {V W : Set E} (hdisj : Disjoint V W)
    (hC : ∀ C : Finset E, (C : Set E) ⊆ V ∪ W → C.card = (M.restrict (V ∪ W)).rank + 1 →
      M.IsSeparable (V ∩ C) (W ∩ C)) :
    M.IsSeparable V W := by
  classical
  let M' : CovectorComplex ↥(V ∪ W) := M.restrict (V ∪ W)
  let V' : Set ↥(V ∪ W) := Subtype.val ⁻¹' V
  let W' : Set ↥(V ∪ W) := Subtype.val ⁻¹' W
  have hne' : M'.covectors.Nonempty := (covectors_restrict_nonempty_iff M (V ∪ W)).mpr hne
  have hdisj' : Disjoint V' W' := hdisj.preimage Subtype.val
  have hcov' : V' ∪ W' = Set.univ := by
    ext ⟨x, hx⟩
    simpa [V', W'] using hx
  have hsep' : M'.IsSeparable V' W' := by
    refine isSeparable_of_finset_card_eq_of_union_eq_univ hne' hdisj' hcov' fun C' hC'card ↦ ?_
    let C : Finset E := C'.image Subtype.val
    have hCsub : (C : Set E) ⊆ V ∪ W := by
      intro x hx
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact a.property
    have hCcard : C.card = M'.rank + 1 := by
      simpa [C, Finset.card_image_of_injective C' Subtype.val_injective] using hC'card
    obtain ⟨X, hX, hXV, hXW⟩ := hC C hCsub hCcard
    refine ⟨fun a ↦ X a.val, ⟨X, hX, fun _ ↦ rfl⟩, ?_, ?_⟩
    · rintro a ⟨haV, haC'⟩
      exact hXV a.val ⟨haV, Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val haC')⟩
    · rintro a ⟨haW, haC'⟩
      exact hXW a.val ⟨haW, Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val haC')⟩
  rw [isSeparable_restrict_preimage_iff,
    Set.inter_eq_left.mpr Set.subset_union_left,
    Set.inter_eq_left.mpr Set.subset_union_right] at hsep'
  exact hsep'

/-- Abstract Kirchberger separation theorem using subsets of `V ∪ W` of cardinality at most
`(M.restrict (V ∪ W)).rank + 1`. -/
theorem isSeparable_of_finset_card_le_rank_restrict [Finite E] {M : CovectorComplex E}
    (hne : M.covectors.Nonempty) {V W : Set E} (hdisj : Disjoint V W)
    (hC : ∀ C : Finset E, (C : Set E) ⊆ V ∪ W → C.card ≤ (M.restrict (V ∪ W)).rank + 1 →
      M.IsSeparable (V ∩ C) (W ∩ C)) :
    M.IsSeparable V W :=
  isSeparable_of_finset_card_eq_rank_restrict hne hdisj fun C hCsub hCeq ↦
    hC C hCsub hCeq.le

/-- Abstract Kirchberger separation theorem using subsets of `V ∪ W` of cardinality at most
`M.rank + 1`. -/
theorem isSeparable_of_finset_card_le [Finite E] {M : CovectorComplex E}
    (hne : M.covectors.Nonempty) {V W : Set E} (hdisj : Disjoint V W)
    (hC : ∀ C : Finset E, (C : Set E) ⊆ V ∪ W → C.card ≤ M.rank + 1 →
      M.IsSeparable (V ∩ C) (W ∩ C)) :
    M.IsSeparable V W :=
  isSeparable_of_finset_card_le_rank_restrict hne hdisj fun C hCsub hCle ↦
    hC C hCsub (hCle.trans (Nat.add_le_add_right (M.rank_restrict_le (V ∪ W)) 1))

/-- Abstract Kirchberger separation theorem (contraction form) using subsets of `V ∪ W` of
cardinality at most `M.rank + 1`. -/
theorem isSeparable_of_finset_card_le_contract [Finite E] {M : CovectorComplex E}
    (hne : M.covectors.Nonempty) {V W : Set E} (hdisj : Disjoint V W)
    (hC : ∀ C : Finset E, (C : Set E) ⊆ V ∪ W → C.card ≤ M.rank + 1 →
      (M.contract (C : Set E)ᶜ).IsSeparable (Subtype.val ⁻¹' V) (Subtype.val ⁻¹' W)) :
    M.IsSeparable V W :=
  isSeparable_of_finset_card_le hne hdisj fun C hCsub hCcard ↦
    isSeparable_inter_of_contract (hC C hCsub hCcard)

/-- Oriented-matroid Kirchberger theorem (deletion / restriction form). -/
theorem IsOrientedMatroid.allPos_mem_topes_of_restrict [Finite E] {M : CovectorComplex E}
    (hM : M.IsOrientedMatroid)
    (hC : ∀ C : Finset E, C.card = M.rank + 1 → allPos C ∈ (M.restrict (C : Set E)).topes) :
    allPos E ∈ M.topes :=
  CovectorComplex.allPos_mem_topes_of_restrict ⟨0, hM⟩ hC

/-- Oriented-matroid Kirchberger theorem (contraction form). -/
theorem IsOrientedMatroid.allPos_mem_topes_of_contract [Finite E] {M : CovectorComplex E}
    (hM : M.IsOrientedMatroid)
    (hC : ∀ C : Finset E, C.card = M.rank + 1 →
      allPos ↥(((C : Set E)ᶜ)ᶜ) ∈ (M.contract (C : Set E)ᶜ).topes) :
    allPos E ∈ M.topes :=
  CovectorComplex.allPos_mem_topes_of_contract ⟨0, hM⟩ hC

/-- Oriented-matroid Kirchberger separation theorem using `C.card = (M.restrict (V ∪ W)).rank + 1`.
-/
theorem IsOrientedMatroid.isSeparable_of_finset_card_eq_rank_restrict [Finite E]
    {M : CovectorComplex E} (hM : M.IsOrientedMatroid) {V W : Set E} (hdisj : Disjoint V W)
    (hC : ∀ C : Finset E, (C : Set E) ⊆ V ∪ W → C.card = (M.restrict (V ∪ W)).rank + 1 →
      M.IsSeparable (V ∩ C) (W ∩ C)) :
    M.IsSeparable V W :=
  CovectorComplex.isSeparable_of_finset_card_eq_rank_restrict ⟨0, hM⟩ hdisj hC

/-- Oriented-matroid Kirchberger separation theorem using `C.card ≤ (M.restrict (V ∪ W)).rank + 1`.
-/
theorem IsOrientedMatroid.isSeparable_of_finset_card_le_rank_restrict [Finite E]
    {M : CovectorComplex E} (hM : M.IsOrientedMatroid) {V W : Set E} (hdisj : Disjoint V W)
    (hC : ∀ C : Finset E, (C : Set E) ⊆ V ∪ W → C.card ≤ (M.restrict (V ∪ W)).rank + 1 →
      M.IsSeparable (V ∩ C) (W ∩ C)) :
    M.IsSeparable V W :=
  CovectorComplex.isSeparable_of_finset_card_le_rank_restrict ⟨0, hM⟩ hdisj hC

/-- Oriented-matroid Kirchberger separation theorem using `C.card ≤ M.rank + 1`. -/
theorem IsOrientedMatroid.isSeparable_of_finset_card_le [Finite E]
    {M : CovectorComplex E} (hM : M.IsOrientedMatroid) {V W : Set E} (hdisj : Disjoint V W)
    (hC : ∀ C : Finset E, (C : Set E) ⊆ V ∪ W → C.card ≤ M.rank + 1 →
      M.IsSeparable (V ∩ C) (W ∩ C)) :
    M.IsSeparable V W :=
  CovectorComplex.isSeparable_of_finset_card_le ⟨0, hM⟩ hdisj hC

/-- Oriented-matroid Kirchberger separation theorem (contraction form) using `C.card ≤ M.rank + 1`.
-/
theorem IsOrientedMatroid.isSeparable_of_finset_card_le_contract [Finite E]
    {M : CovectorComplex E} (hM : M.IsOrientedMatroid) {V W : Set E} (hdisj : Disjoint V W)
    (hC : ∀ C : Finset E, (C : Set E) ⊆ V ∪ W → C.card ≤ M.rank + 1 →
      (M.contract (C : Set E)ᶜ).IsSeparable (Subtype.val ⁻¹' V) (Subtype.val ⁻¹' W)) :
    M.IsSeparable V W :=
  CovectorComplex.isSeparable_of_finset_card_le_contract ⟨0, hM⟩ hdisj hC

/-- Oriented-matroid Kirchberger separation theorem when `V ∪ W = Set.univ`. -/
theorem IsOrientedMatroid.isSeparable_of_finset_card_eq_of_union_eq_univ [Finite E]
    {M : CovectorComplex E} (hM : M.IsOrientedMatroid) {V W : Set E} (hdisj : Disjoint V W)
    (hcov : V ∪ W = Set.univ)
    (hC : ∀ C : Finset E, C.card = M.rank + 1 → M.IsSeparable (V ∩ C) (W ∩ C)) :
    M.IsSeparable V W :=
  CovectorComplex.isSeparable_of_finset_card_eq_of_union_eq_univ ⟨0, hM⟩ hdisj hcov hC

/-- Oriented-matroid Kirchberger separation theorem (contraction form) when `V ∪ W = Set.univ`.
-/
theorem IsOrientedMatroid.isSeparable_of_finset_card_eq_of_union_eq_univ_contract [Finite E]
    {M : CovectorComplex E} (hM : M.IsOrientedMatroid) {V W : Set E} (hdisj : Disjoint V W)
    (hcov : V ∪ W = Set.univ)
    (hC : ∀ C : Finset E, C.card = M.rank + 1 →
      (M.contract (C : Set E)ᶜ).IsSeparable (Subtype.val ⁻¹' V) (Subtype.val ⁻¹' W)) :
    M.IsSeparable V W :=
  CovectorComplex.isSeparable_of_finset_card_eq_of_union_eq_univ_contract ⟨0, hM⟩ hdisj hcov hC

/-- A simple covector complex on a nonempty ground type has a nonempty set of covectors. -/
theorem IsSimple.covectors_nonempty [Nonempty E] {M : CovectorComplex E} (hM : M.IsSimple) :
    M.covectors.Nonempty := by
  obtain ⟨X, hX, -⟩ := hM.1 (Classical.arbitrary E) 0
  exact ⟨X, hX⟩

/-- Kirchberger theorem (deletion / restriction form) for simple covector complexes on a nonempty
finite ground type. -/
theorem IsSimple.allPos_mem_topes_of_restrict [Finite E] [Nonempty E] {M : CovectorComplex E}
    (hM : M.IsSimple)
    (hC : ∀ C : Finset E, C.card = M.rank + 1 → allPos C ∈ (M.restrict (C : Set E)).topes) :
    allPos E ∈ M.topes :=
  CovectorComplex.allPos_mem_topes_of_restrict hM.covectors_nonempty hC

/-- Kirchberger theorem (contraction form) for simple covector complexes on a nonempty finite
ground type. -/
theorem IsSimple.allPos_mem_topes_of_contract [Finite E] [Nonempty E] {M : CovectorComplex E}
    (hM : M.IsSimple)
    (hC : ∀ C : Finset E, C.card = M.rank + 1 →
      allPos ↥(((C : Set E)ᶜ)ᶜ) ∈ (M.contract (C : Set E)ᶜ).topes) :
    allPos E ∈ M.topes :=
  CovectorComplex.allPos_mem_topes_of_contract hM.covectors_nonempty hC

/-- Sharpness counterexample showing the nonemptiness hypothesis in Kirchberger's theorem is
essential: on `Empty`, `emptyComplex Empty` satisfies the restriction hypothesis on all subsets of
size `rank + 1 = 1` vacuously, yet `allPos Empty ∉ (emptyComplex Empty).topes`. -/
theorem emptyComplex_empty_kirchberger_counterexample :
    allPos Empty ∉ (emptyComplex Empty).topes ∧
      ∀ C : Finset Empty, C.card = (emptyComplex Empty).rank + 1 →
        allPos C ∈ ((emptyComplex Empty).restrict (C : Set Empty)).topes := by
  constructor
  · intro h
    exact notMem_emptyComplex (allPos Empty) h.1
  · intro C hC
    rw [rank_emptyComplex] at hC
    have hCempty : C = ∅ := Finset.eq_empty_of_forall_notMem fun x ↦ Empty.elim x
    rw [hCempty, Finset.card_empty] at hC
    cases hC

end Kirchberger

end CovectorComplex

end PaperLib
