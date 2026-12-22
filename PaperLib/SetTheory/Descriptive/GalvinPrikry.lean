module

public import PaperLib.SetTheory.Descriptive.EllentuckTopology
public import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Ellentuck's Theorem, the Galvin–Prikry Theorem, and Automatic Continuity

This module develops infinite-dimensional Ramsey theory on `Descriptive.InfSubNat` (`[ℕ]^∞`),
culminating in Ellentuck's topological Ramsey theorem, the Galvin–Prikry theorem, Ramsey cube
homeomorphisms, and Mathias–Simpson automatic continuity:
1. Combinatorial acceptance (`Descriptive.Accepts`), rejection (`Descriptive.Rejects`), decision
   (`Descriptive.Decides`), completely Ramsey sets (`Descriptive.IsCompletelyRamsey`), Ramsey-null
   sets (`Descriptive.IsRamseyNull`), and Ramsey sets (`Descriptive.IsRamseySet`), together with a
   non-Ramsey parity-coloring witness.
2. The Galvin–Prikry combinatorial diagonalization lemma
   (`Descriptive.exists_infSubNat_forall_subset_dropFinset`), pure rejection diagonalization
   (`Descriptive.Rejects.exists_forall_dropFinset_rejects`), complete Ramseyness of
   `ellentuckTopology`-open sets, and `σ`-algebra closure of `IsCompletelyRamsey`.
3. **Ellentuck's theorem** (`Descriptive.isRamseyNull_iff_isNowhereDense_ellentuckTopology`,
   `Descriptive.isRamseyNull_iff_isMeagre_ellentuckTopology`,
   `Descriptive.InfSubNat.baireSpace_ellentuckTopology`,
   `Descriptive.isCompletelyRamsey_iff_baireMeasurableSet_ellentuckTopology`) and **the
   Galvin–Prikry theorem** (`MeasurableSet.isCompletelyRamsey`, `MeasurableSet.isRamseySet`).
4. Canonical shift-equivariant Ramsey cube homeomorphisms `Descriptive.infSubCubeHomeomorph`
   (`InfSubNat ≃ₜ infSubCube Y`) and **Mathias–Simpson automatic continuity**
   (`Measurable.exists_infSubCube_continuousOn`,
   `Measurable.exists_continuous_comp_infSubCubeHomeomorph`).

## Main declarations

- `Descriptive.Accepts`, `Descriptive.Rejects`, `Descriptive.Decides`,
  `Descriptive.IsCompletelyRamsey`, `Descriptive.IsRamseyNull`, `Descriptive.IsRamseySet`
- `Descriptive.exists_infSubNat_forall_subset_dropFinset`,
  `Descriptive.Rejects.exists_forall_dropFinset_rejects`,
  `Descriptive.isCompletelyRamsey_of_isOpen_ellentuckTopology`, `IsOpen.isCompletelyRamsey`
- `Descriptive.isRamseyNull_iff_isNowhereDense_ellentuckTopology`,
  `Descriptive.isRamseyNull_iff_isMeagre_ellentuckTopology`,
  `Descriptive.InfSubNat.baireSpace_ellentuckTopology`,
  `Descriptive.isCompletelyRamsey_iff_baireMeasurableSet_ellentuckTopology`
- `MeasurableSet.isCompletelyRamsey`, `MeasurableSet.isRamseySet`,
  `MeasurableSet.exists_infSubCube_subset_or_subset_compl`
- `Descriptive.infSubCubeMap`, `Descriptive.infSubCubeInvMap`, `Descriptive.infSubCubeHomeomorph`,
  `Measurable.exists_infSubCube_continuousOn`,
  `Measurable.exists_continuous_comp_infSubCubeHomeomorph`

## References

* Łukasz Mazurkiewicz, Szymon Żeberski, *Ideal Analytic sets*, arXiv:2310.07693 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Descriptive

section AcceptanceRejectionAndRamseySets

open Set

lemma enum_card_mem_of_mem_ellentuckSet {s : Finset ℕ} {Y X : InfSubNat}
    (hX : X ∈ ellentuckSet s Y) : X.enum s.card ∈ Y := by
  have hs_eq : (s : Set ℕ) = {n : ℕ | n ∈ X ∧ n < X.enum s.card} :=
    isNatInitialSegment_coe_iff_eq_setOf_lt_enum_card.mp (mem_ellentuckSet_iff.mp hX).1
  have hnot_s : X.enum s.card ∉ (s : Set ℕ) := by
    rw [hs_eq]
    exact fun h ↦ h.2.false
  exact (mem_ellentuckSet_iff.mp hX).2 ⟨X.enum_mem s.card, hnot_s⟩

lemma mem_ellentuckSet_insert_enum_card_dropUpTo {s : Finset ℕ} {Y X : InfSubNat}
    (hX : X ∈ ellentuckSet s Y) :
    X ∈ ellentuckSet (insert (X.enum s.card) s) (Y.dropUpTo (X.enum s.card)) := by
  rcases mem_ellentuckSet_iff.mp hX with ⟨hX₁, hX₂⟩
  have hs_eq : (s : Set ℕ) = {n : ℕ | n ∈ X ∧ n < X.enum s.card} :=
    isNatInitialSegment_coe_iff_eq_setOf_lt_enum_card.mp hX₁
  have hinit : insert (X.enum s.card) s = X.initialFinset (s.card + 1) := by
    ext n
    simp only [Finset.mem_insert, InfSubNat.mem_initialFinset]
    rw [← Finset.mem_coe, hs_eq, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨hnX, hlt⟩)
      · exact ⟨X.enum_mem s.card, X.enum_lt_enum.mpr (Nat.lt_succ_self s.card)⟩
      · exact ⟨hnX, hlt.trans (X.enum_lt_enum.mpr (Nat.lt_succ_self s.card))⟩
    · rintro ⟨hnX, hlt⟩
      rcases (X.le_enum_of_lt_enum_succ hlt hnX).eq_or_lt with hEq | hlt'
      · exact Or.inl hEq
      · exact Or.inr ⟨hnX, hlt'⟩
  rw [hinit, mem_ellentuckSet_iff]
  refine ⟨X.isNatInitialSegment_initialFinset (s.card + 1), ?_⟩
  intro n ⟨hnX, hnt⟩
  rw [← hinit, Finset.coe_insert, Set.mem_insert_iff, not_or] at hnt
  rw [SetLike.mem_coe, InfSubNat.mem_dropUpTo_iff]
  refine ⟨hX₂ ⟨hnX, hnt.2⟩, ?_⟩
  by_contra! hle
  rcases hle.eq_or_lt with hEq | hlt
  · exact hnt.1 hEq
  · exact hnt.2 (hs_eq.symm ▸ ⟨hnX, hlt⟩)

/-- `Y : InfSubNat` **accepts** `s : Finset ℕ` for `A : Set InfSubNat` if `ellentuckSet s Y ⊆ A`. -/
def Accepts (A : Set InfSubNat) (s : Finset ℕ) (Y : InfSubNat) : Prop :=
  ellentuckSet s Y ⊆ A

lemma accepts_def (A : Set InfSubNat) (s : Finset ℕ) (Y : InfSubNat) :
    Accepts A s Y = (ellentuckSet s Y ⊆ A) := rfl

@[simp, grind =] lemma accepts_iff {A : Set InfSubNat} {s : Finset ℕ} {Y : InfSubNat} :
    Accepts A s Y ↔ ellentuckSet s Y ⊆ A := Iff.rfl

lemma Accepts.mono_right {A : Set InfSubNat} {s : Finset ℕ} {Y Z : InfSubNat}
    (h : Accepts A s Y) (hZ : (Z : Set ℕ) ⊆ (Y : Set ℕ)) : Accepts A s Z :=
  (ellentuckSet_mono_right s hZ).trans h

lemma accepts_univ (s : Finset ℕ) (Y : InfSubNat) : Accepts Set.univ s Y := Set.subset_univ _

lemma not_accepts_empty_of_finsetLtInfSub {s : Finset ℕ} {Y : InfSubNat}
    (h : FinsetLtInfSub s Y) : ¬ Accepts ∅ s Y := fun hAcc ↦
  let ⟨_, hX⟩ := ellentuckSet_nonempty_of_finsetLtInfSub h; hAcc hX

/-- `Y : InfSubNat` **rejects** `s : Finset ℕ` for `A : Set InfSubNat` if no `Z ⊆ Y` accepts `s` for
`A`. -/
def Rejects (A : Set InfSubNat) (s : Finset ℕ) (Y : InfSubNat) : Prop :=
  ∀ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) → ¬ Accepts A s Z

lemma rejects_def (A : Set InfSubNat) (s : Finset ℕ) (Y : InfSubNat) :
    Rejects A s Y = ∀ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) → ¬ Accepts A s Z := rfl

@[simp, grind =] lemma rejects_iff {A : Set InfSubNat} {s : Finset ℕ} {Y : InfSubNat} :
    Rejects A s Y ↔ ∀ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) → ¬ Accepts A s Z := Iff.rfl

lemma Rejects.mono_right {A : Set InfSubNat} {s : Finset ℕ} {Y Z : InfSubNat}
    (h : Rejects A s Y) (hZ : (Z : Set ℕ) ⊆ (Y : Set ℕ)) : Rejects A s Z :=
  fun W hW ↦ h W (hW.trans hZ)

lemma Rejects.not_accepts {A : Set InfSubNat} {s : Finset ℕ} {Y : InfSubNat}
    (h : Rejects A s Y) : ¬ Accepts A s Y := h Y Set.Subset.rfl

lemma rejects_empty_of_finsetLtInfSub {s : Finset ℕ} {Y : InfSubNat}
    (h : FinsetLtInfSub s Y) : Rejects ∅ s Y :=
  fun _ hZ ↦ not_accepts_empty_of_finsetLtInfSub (h.mono_right hZ)

lemma not_rejects_univ (s : Finset ℕ) (Y : InfSubNat) : ¬ Rejects Set.univ s Y :=
  fun h ↦ h Y Set.Subset.rfl (accepts_univ s Y)

/-- `Y : InfSubNat` **decides** `s : Finset ℕ` for `A` if `Y` accepts or rejects `s` for `A`. -/
def Decides (A : Set InfSubNat) (s : Finset ℕ) (Y : InfSubNat) : Prop :=
  Accepts A s Y ∨ Rejects A s Y

lemma decides_def (A : Set InfSubNat) (s : Finset ℕ) (Y : InfSubNat) :
    Decides A s Y = (Accepts A s Y ∨ Rejects A s Y) := rfl

@[simp, grind =] lemma decides_iff {A : Set InfSubNat} {s : Finset ℕ} {Y : InfSubNat} :
    Decides A s Y ↔ Accepts A s Y ∨ Rejects A s Y := Iff.rfl

lemma Decides.mono_right {A : Set InfSubNat} {s : Finset ℕ} {Y Z : InfSubNat}
    (h : Decides A s Y) (hZ : (Z : Set ℕ) ⊆ (Y : Set ℕ)) : Decides A s Z :=
  h.elim (fun hA ↦ Or.inl (hA.mono_right hZ)) (fun hR ↦ Or.inr (hR.mono_right hZ))

lemma exists_subset_decides (A : Set InfSubNat) (s : Finset ℕ) (Y : InfSubNat) :
    ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧ Decides A s Z := by
  by_cases h : ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧ Accepts A s Z
  · obtain ⟨Z, hZY, hAcc⟩ := h
    exact ⟨Z, hZY, Or.inl hAcc⟩
  · push Not at h
    exact ⟨Y, Set.Subset.rfl, Or.inr h⟩

lemma decides_univ (s : Finset ℕ) (Y : InfSubNat) : Decides Set.univ s Y :=
  Or.inl (accepts_univ s Y)

lemma not_decides_infSubCube_Ici_one_empty_univ :
    ¬ Decides (infSubCube (InfSubNat.Ici 1)) ∅ InfSubNat.univ := by
  rintro (hAcc | hRej)
  · have hmem : InfSubNat.univ ∈ ellentuckSet ∅ InfSubNat.univ := by
      rw [ellentuckSet_empty, mem_infSubCube_iff]
    have h0 : (0 : ℕ) ∈ InfSubNat.Ici 1 :=
      mem_infSubCube_iff.mp (hAcc hmem) (InfSubNat.mem_univ 0)
    rw [InfSubNat.mem_Ici] at h0
    exact Nat.not_succ_le_zero 0 h0
  · refine hRej (InfSubNat.Ici 1) (by simp) ?_
    rw [accepts_iff, ellentuckSet_empty]

/-- `A : Set InfSubNat` is **completely Ramsey** if every `s < Y` admits `Z ⊆ Y` with
`ellentuckSet s Z ⊆ A` or `Disjoint (ellentuckSet s Z) A`. -/
def IsCompletelyRamsey (A : Set InfSubNat) : Prop :=
  ∀ s : Finset ℕ, ∀ Y : InfSubNat, FinsetLtInfSub s Y →
    ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧
      (ellentuckSet s Z ⊆ A ∨ Disjoint (ellentuckSet s Z) A)

lemma isCompletelyRamsey_def (A : Set InfSubNat) :
    IsCompletelyRamsey A =
      (∀ s : Finset ℕ, ∀ Y : InfSubNat, FinsetLtInfSub s Y →
        ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧
          (ellentuckSet s Z ⊆ A ∨ Disjoint (ellentuckSet s Z) A)) := rfl

@[simp, grind =] lemma isCompletelyRamsey_iff {A : Set InfSubNat} :
    IsCompletelyRamsey A ↔
      ∀ s : Finset ℕ, ∀ Y : InfSubNat, FinsetLtInfSub s Y →
        ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧
          (ellentuckSet s Z ⊆ A ∨ Disjoint (ellentuckSet s Z) A) := Iff.rfl

lemma isCompletelyRamsey_univ : IsCompletelyRamsey Set.univ :=
  fun _ Y _ ↦ ⟨Y, Set.Subset.rfl, Or.inl (Set.subset_univ _)⟩

lemma isCompletelyRamsey_empty : IsCompletelyRamsey ∅ :=
  fun _ Y _ ↦ ⟨Y, Set.Subset.rfl, Or.inr disjoint_bot_right⟩

/-- `A : Set InfSubNat` is **Ramsey-null** if every `s < Y` admits `Z ⊆ Y` with
`Disjoint (ellentuckSet s Z) A`. -/
def IsRamseyNull (A : Set InfSubNat) : Prop :=
  ∀ s : Finset ℕ, ∀ Y : InfSubNat, FinsetLtInfSub s Y →
    ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧ Disjoint (ellentuckSet s Z) A

lemma isRamseyNull_def (A : Set InfSubNat) :
    IsRamseyNull A =
      (∀ s : Finset ℕ, ∀ Y : InfSubNat, FinsetLtInfSub s Y →
        ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧ Disjoint (ellentuckSet s Z) A) := rfl

@[simp, grind =] lemma isRamseyNull_iff {A : Set InfSubNat} :
    IsRamseyNull A ↔
      ∀ s : Finset ℕ, ∀ Y : InfSubNat, FinsetLtInfSub s Y →
        ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧ Disjoint (ellentuckSet s Z) A := Iff.rfl

lemma isRamseyNull_empty : IsRamseyNull ∅ :=
  fun _ Y _ ↦ ⟨Y, Set.Subset.rfl, disjoint_bot_right⟩

/-- Every singleton `{X₀}` in `InfSubNat` is Ramsey-null. -/
theorem isRamseyNull_singleton (X₀ : InfSubNat) : IsRamseyNull ({X₀} : Set InfSubNat) := by
  intro s Y _
  refine ⟨Y.dropUpTo (X₀.enum s.card), Y.dropUpTo_subset (X₀.enum s.card), ?_⟩
  refine Set.disjoint_left.mpr fun X hX hEq ↦ ?_
  rw [Set.mem_singleton_iff] at hEq
  subst hEq
  have hmem := enum_card_mem_of_mem_ellentuckSet hX
  rw [InfSubNat.mem_dropUpTo_iff] at hmem
  exact hmem.2.false

lemma not_isRamseyNull_univ : ¬ IsRamseyNull Set.univ := by
  intro h
  obtain ⟨Z, -, hdisj⟩ := h ∅ InfSubNat.univ (finsetLtInfSub_empty InfSubNat.univ)
  rw [ellentuckSet_empty] at hdisj
  exact Set.disjoint_left.mp hdisj (self_mem_infSubCube Z) (Set.mem_univ Z)

lemma IsRamseyNull.mono {A B : Set InfSubNat} (hB : IsRamseyNull B) (hAB : A ⊆ B) :
    IsRamseyNull A := by
  intro s Y hsY
  obtain ⟨Z, hZY, hdisj⟩ := hB s Y hsY
  exact ⟨Z, hZY, hdisj.mono_right hAB⟩

/-- Every Ramsey-null subset of `InfSubNat` is completely Ramsey. -/
theorem IsRamseyNull.isCompletelyRamsey {A : Set InfSubNat} (hA : IsRamseyNull A) :
    IsCompletelyRamsey A := by
  intro s Y hsY
  obtain ⟨Z, hZY, hdisj⟩ := hA s Y hsY
  exact ⟨Z, hZY, Or.inr hdisj⟩

/-- `A : Set InfSubNat` is a **Ramsey set** if every `Y : InfSubNat` admits `Z ⊆ Y` with
`infSubCube Z ⊆ A` or `Disjoint (infSubCube Z) A`. -/
def IsRamseySet (A : Set InfSubNat) : Prop :=
  ∀ Y : InfSubNat, ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧
    (infSubCube Z ⊆ A ∨ Disjoint (infSubCube Z) A)

lemma isRamseySet_def (A : Set InfSubNat) :
    IsRamseySet A =
      (∀ Y : InfSubNat, ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧
        (infSubCube Z ⊆ A ∨ Disjoint (infSubCube Z) A)) := rfl

@[simp, grind =] lemma isRamseySet_iff {A : Set InfSubNat} :
    IsRamseySet A ↔
      ∀ Y : InfSubNat, ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧
        (infSubCube Z ⊆ A ∨ Disjoint (infSubCube Z) A) := Iff.rfl

/-- Every completely Ramsey subset of `InfSubNat` is a Ramsey set. -/
theorem IsCompletelyRamsey.isRamseySet {A : Set InfSubNat} (hA : IsCompletelyRamsey A) :
    IsRamseySet A := by
  intro Y
  obtain ⟨Z, hZY, hZ⟩ := hA ∅ Y (finsetLtInfSub_empty Y)
  rw [ellentuckSet_empty] at hZ
  exact ⟨Z, hZY, hZ⟩

lemma isRamseySet_univ : IsRamseySet Set.univ := isCompletelyRamsey_univ.isRamseySet

lemma isRamseySet_empty : IsRamseySet ∅ := isCompletelyRamsey_empty.isRamseySet

/-- `IsRamseySet` is closed under complementation. -/
theorem IsRamseySet.compl {A : Set InfSubNat} (hA : IsRamseySet A) : IsRamseySet Aᶜ := by
  intro Y
  obtain ⟨Z, hZY, hZ⟩ := hA Y
  refine ⟨Z, hZY, ?_⟩
  rcases hZ with hsub | hdisj
  · exact Or.inr (disjoint_compl_right_iff_subset.mpr hsub)
  · exact Or.inl (Set.subset_compl_iff_disjoint_right.mpr hdisj)

@[grind =] lemma isRamseySet_compl_iff {A : Set InfSubNat} : IsRamseySet Aᶜ ↔ IsRamseySet A :=
  ⟨fun h ↦ compl_compl A ▸ h.compl, IsRamseySet.compl⟩

/-- Negative witness on `[Nontrivial] InfSubNat`: `{X | shiftTailParityColor X = true}` is not a
Ramsey set. -/
theorem exists_not_isRamseySet : ∃ A : Set InfSubNat, ¬ IsRamseySet A := by
  refine ⟨{X : InfSubNat | shiftTailParityColor X = true}, fun hRamsey ↦ ?_⟩
  obtain ⟨Z, -, hZ⟩ := hRamsey InfSubNat.univ
  have hZ_cube : Z ∈ infSubCube Z := self_mem_infSubCube Z
  have hSZ_cube : shiftMap Z ∈ infSubCube Z := by
    rw [mem_infSubCube_iff, coe_shiftMap]
    exact Set.sdiff_subset
  rcases hZ with hsub | hdisj
  · have h1 : shiftTailParityColor Z = true := hsub hZ_cube
    have h2 : shiftTailParityColor (shiftMap Z) = true := hsub hSZ_cube
    rw [shiftTailParityColor_shiftMap, h1] at h2
    exact Bool.false_ne_true h2
  · have h1 : shiftTailParityColor Z ≠ true := Set.disjoint_left.mp hdisj hZ_cube
    have h2 : shiftTailParityColor (shiftMap Z) ≠ true := Set.disjoint_left.mp hdisj hSZ_cube
    rw [shiftTailParityColor_shiftMap, Bool.eq_false_iff.mpr h1] at h2
    exact h2 rfl

/-- Negative witness on `[Nontrivial] InfSubNat`: there exists a subset of `InfSubNat` that is not
completely Ramsey. -/
theorem exists_not_isCompletelyRamsey : ∃ A : Set InfSubNat, ¬ IsCompletelyRamsey A := by
  obtain ⟨A, hA⟩ := exists_not_isRamseySet
  exact ⟨A, fun hCR ↦ hA hCR.isRamseySet⟩

end AcceptanceRejectionAndRamseySets

section CombinatorialDiagonalizationAndOpenRamsey

open TopologicalSpace

lemma exists_infSubNat_forall_mem_list_of_hereditary_dense
    {P : Finset ℕ → InfSubNat → Prop}
    (hP_mono : ∀ t {Y Z : InfSubNat}, (Z : Set ℕ) ⊆ (Y : Set ℕ) → P t Y → P t Z)
    (hP_dense : ∀ t (Y : InfSubNat), FinsetLtInfSub t Y →
      ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧ P t Z)
    (L : List (Finset ℕ)) (Y : InfSubNat) :
    ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧ ∀ t ∈ L, FinsetLtInfSub t Y → P t Z := by
  induction L generalizing Y with
  | nil => exact ⟨Y, Set.Subset.rfl, fun _ ht ↦ False.elim (List.not_mem_nil ht)⟩
  | cons t L ih =>
    obtain ⟨Z₁, hZ₁Y, hZ₁⟩ := ih Y
    by_cases ht : FinsetLtInfSub t Y
    · obtain ⟨Z₂, hZ₂Z₁, hP₂⟩ := hP_dense t Z₁ (ht.mono_right hZ₁Y)
      refine ⟨Z₂, hZ₂Z₁.trans hZ₁Y, fun u hu huY ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | huL
      · exact hP₂
      · exact hP_mono u hZ₂Z₁ (hZ₁ u huL huY)
    · refine ⟨Z₁, hZ₁Y, fun u hu huY ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | huL
      · exact False.elim (ht huY)
      · exact hZ₁ u huL huY

/-- **Combinatorial diagonalization lemma**: if `P : Finset ℕ → InfSubNat → Prop` is hereditary in
its second argument and dense on `t < Y`, then for every `s₀ < Y₀` there exists `Z ⊆ Y₀` such that
`P t (Z.dropFinset t)` holds for all `s₀ ⊆ t ⊆ s₀ ∪ Z`. -/
theorem exists_infSubNat_forall_subset_dropFinset
    {P : Finset ℕ → InfSubNat → Prop}
    (hP_mono : ∀ t {Y Z : InfSubNat}, (Z : Set ℕ) ⊆ (Y : Set ℕ) → P t Y → P t Z)
    (hP_dense : ∀ t (Y : InfSubNat), FinsetLtInfSub t Y →
      ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧ P t Z)
    (s₀ : Finset ℕ) (Y₀ : InfSubNat) (hs₀ : FinsetLtInfSub s₀ Y₀) :
    ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y₀ : Set ℕ) ∧
      ∀ t : Finset ℕ, s₀ ⊆ t → (t : Set ℕ) ⊆ (s₀ : Set ℕ) ∪ (Z : Set ℕ) →
        P t (Z.dropFinset t) := by
  classical
  obtain ⟨A₀, hA₀Y₀, hPA₀⟩ := hP_dense s₀ Y₀ hs₀
  have hstep : ∀ (u : Finset ℕ) (A : InfSubNat),
      ∃ A' : InfSubNat, (A' : Set ℕ) ⊆ ((A.dropUpTo A.min : InfSubNat) : Set ℕ) ∧
        ∀ v ∈ (insert A.min u).powerset,
          FinsetLtInfSub (s₀ ∪ v) (A.dropUpTo A.min) → P (s₀ ∪ v) A' := by
    intro u A
    let L : List (Finset ℕ) := ((insert A.min u).powerset.image fun v ↦ s₀ ∪ v).toList
    obtain ⟨A', hA', hLA'⟩ :=
      exists_infSubNat_forall_mem_list_of_hereditary_dense hP_mono hP_dense L (A.dropUpTo A.min)
    refine ⟨A', hA', fun v hv hlt ↦ hLA' (s₀ ∪ v) ?_ hlt⟩
    rw [Finset.mem_toList, Finset.mem_image]
    exact ⟨v, hv, rfl⟩
  choose nextA hnextA_sub hnextA_P using hstep
  let state : ℕ → Finset ℕ × InfSubNat :=
    Nat.rec (∅, A₀) fun _ p ↦ (insert p.2.min p.1, nextA p.1 p.2)
  let u : ℕ → Finset ℕ := fun n ↦ (state n).1
  let A : ℕ → InfSubNat := fun n ↦ (state n).2
  let a : ℕ → ℕ := fun n ↦ (A n).min
  have hu_zero : u 0 = ∅ := rfl
  have hu_succ : ∀ n, u (n + 1) = insert (a n) (u n) := fun _ ↦ rfl
  have hA_sub_drop : ∀ n, ((A (n + 1) : InfSubNat) : Set ℕ) ⊆
      (((A n).dropUpTo (a n) : InfSubNat) : Set ℕ) := fun n ↦ hnextA_sub (u n) (A n)
  have hA_sub : ∀ n, ((A (n + 1) : InfSubNat) : Set ℕ) ⊆ ((A n : InfSubNat) : Set ℕ) :=
    fun n ↦ (hA_sub_drop n).trans ((A n).dropUpTo_subset (a n))
  have hA_anti : Antitone (fun n ↦ ((A n : InfSubNat) : Set ℕ)) := antitone_nat_of_succ_le hA_sub
  have ha_mem_A : ∀ n, a n ∈ A n := fun n ↦ (A n).min_mem
  have ha_lt_next : ∀ n, ∀ b ∈ A (n + 1), a n < b :=
    fun n b hb ↦ (InfSubNat.mem_dropUpTo_iff.mp (hA_sub_drop n hb)).2
  have ha_strictMono : StrictMono a :=
    strictMono_nat_of_lt_succ fun n ↦ ha_lt_next n (a (n + 1)) (ha_mem_A (n + 1))
  have hu_eq_image : ∀ n, u n = (Finset.range n).image a := by
    intro n
    induction n with
    | zero => simp [hu_zero]
    | succ n ih => rw [hu_succ, ih, Finset.range_add_one, Finset.image_insert]
  have hu_le_a : ∀ n, ∀ x ∈ u (n + 1), x ≤ a n := by
    intro n x hx
    rw [hu_eq_image (n + 1), Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact ha_strictMono.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hs₀_lt_A : ∀ n, FinsetLtInfSub s₀ (A n) :=
    fun n ↦ (hs₀.mono_right hA₀Y₀).mono_right (hA_anti (Nat.zero_le n))
  have hP_step : ∀ n, ∀ v : Finset ℕ, v ⊆ u (n + 1) → P (s₀ ∪ v) (A (n + 1)) := by
    intro n v hv
    apply hnextA_P (u n) (A n) v (Finset.mem_powerset.mpr hv)
    rw [FinsetLtInfSub.union_iff]
    refine ⟨(hs₀_lt_A n).mono_right ((A n).dropUpTo_subset (a n)), ?_⟩
    rw [finsetLtInfSub_iff]
    intro x hx b hb
    exact (hu_le_a n x (hv hx)).trans_lt (InfSubNat.mem_dropUpTo_iff.mp hb).2
  let Z : InfSubNat := InfSubNat.ofStrictMono a ha_strictMono
  have hZ_sub_A₀ : (Z : Set ℕ) ⊆ (A₀ : Set ℕ) := by
    intro x hx
    rw [SetLike.mem_coe, InfSubNat.mem_ofStrictMono] at hx
    obtain ⟨n, rfl⟩ := hx
    exact hA_anti (Nat.zero_le n) (ha_mem_A n)
  refine ⟨Z, hZ_sub_A₀.trans hA₀Y₀, ?_⟩
  intro t hst htZ
  by_cases hEq : t = s₀
  · rw [hEq]
    exact hP_mono s₀ ((Z.dropFinset_subset s₀).trans hZ_sub_A₀) hPA₀
  · have hne : (t \ s₀).Nonempty :=
      Finset.sdiff_nonempty.mpr fun h ↦ hEq (Finset.Subset.antisymm h hst)
    let m : ℕ := (t \ s₀).max' hne
    have hm_sdiff : m ∈ t \ s₀ := Finset.max'_mem (t \ s₀) hne
    have hm_t : m ∈ t := (Finset.mem_sdiff.mp hm_sdiff).1
    have hm_not_s₀ : m ∉ s₀ := (Finset.mem_sdiff.mp hm_sdiff).2
    have hm_Z : m ∈ (Z : Set ℕ) := (htZ hm_t).resolve_left hm_not_s₀
    rw [SetLike.mem_coe, InfSubNat.mem_ofStrictMono] at hm_Z
    obtain ⟨n, hn⟩ : ∃ n, a n = m := hm_Z
    have hv_sub : t \ s₀ ⊆ u (n + 1) := by
      intro x hx
      have hx_Z : x ∈ (Z : Set ℕ) :=
        (htZ (Finset.mem_sdiff.mp hx).1).resolve_left (Finset.mem_sdiff.mp hx).2
      rw [SetLike.mem_coe, InfSubNat.mem_ofStrictMono] at hx_Z
      obtain ⟨i, rfl⟩ := hx_Z
      have hle : a i ≤ a n := hn.symm ▸ Finset.le_max' (t \ s₀) (a i) hx
      rw [hu_eq_image (n + 1), Finset.mem_image]
      exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le (ha_strictMono.le_iff_le.mp hle)), rfl⟩
    have ht_eq : s₀ ∪ (t \ s₀) = t := Finset.union_sdiff_of_subset hst
    have hP_An : P t (A (n + 1)) := ht_eq ▸ hP_step n (t \ s₀) hv_sub
    have hZdrop_sub :
        ((Z.dropFinset t : InfSubNat) : Set ℕ) ⊆ ((A (n + 1) : InfSubNat) : Set ℕ) := by
      intro x hx
      rw [SetLike.mem_coe, InfSubNat.mem_dropFinset_iff, InfSubNat.mem_ofStrictMono] at hx
      rcases hx with ⟨⟨k, rfl⟩, hxt⟩
      have hn_lt_k : n < k := ha_strictMono.lt_iff_lt.mp (hn.symm ▸ hxt m hm_t)
      exact hA_anti (Nat.succ_le_of_lt hn_lt_k) (ha_mem_A k)
    exact hP_mono t hZdrop_sub hP_An

lemma accepts_of_forall_mem_accepts_insert {A : Set InfSubNat} {s : Finset ℕ} {Y : InfSubNat}
    (hsY : FinsetLtInfSub s Y)
    (h : ∀ b ∈ Y, Accepts A (insert b s) (Y.dropFinset (insert b s))) :
    Accepts A s Y := by
  intro X hX
  have hbY : X.enum s.card ∈ Y := enum_card_mem_of_mem_ellentuckSet hX
  have hX_ins : X ∈ ellentuckSet (insert (X.enum s.card) s) (Y.dropUpTo (X.enum s.card)) :=
    mem_ellentuckSet_insert_enum_card_dropUpTo hX
  rw [← Y.dropFinset_insert_eq_dropUpTo_of_finsetLtInfSub hsY hbY] at hX_ins
  exact h (X.enum s.card) hbY hX_ins

/-- **Pure rejection diagonalization**: if `Y₀` rejects `s₀` for `A` with `s₀ < Y₀`, then some
`Z ⊆ Y₀` has `Z.dropFinset t` rejecting `t` for `A` across all `s₀ ⊆ t ⊆ s₀ ∪ Z`. -/
theorem Rejects.exists_forall_dropFinset_rejects {A : Set InfSubNat} {s₀ : Finset ℕ}
    {Y₀ : InfSubNat} (hs₀ : FinsetLtInfSub s₀ Y₀) (hRej : Rejects A s₀ Y₀) :
    ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y₀ : Set ℕ) ∧
      ∀ t : Finset ℕ, s₀ ⊆ t → (t : Set ℕ) ⊆ (s₀ : Set ℕ) ∪ (Z : Set ℕ) →
        Rejects A t (Z.dropFinset t) := by
  obtain ⟨Z₁, hZ₁Y₀, hDec₁⟩ :=
    exists_infSubNat_forall_subset_dropFinset
      (P := Decides A) (fun _ _ _ h hD ↦ hD.mono_right h)
      (fun t Y _ ↦ exists_subset_decides A t Y) s₀ Y₀ hs₀
  let Q : Finset ℕ → InfSubNat → Prop := fun t W ↦
    (∀ b ∈ W, Accepts A (insert b t) (Z₁.dropFinset (insert b t))) ∨
      (∀ b ∈ W, ¬ Accepts A (insert b t) (Z₁.dropFinset (insert b t)))
  have hQ_mono : ∀ t {Y Z : InfSubNat}, (Z : Set ℕ) ⊆ (Y : Set ℕ) → Q t Y → Q t Z :=
    fun _ _ _ hZY hQ ↦ hQ.elim (fun h₁ ↦ Or.inl fun b hb ↦ h₁ b (hZY hb))
      (fun h₂ ↦ Or.inr fun b hb ↦ h₂ b (hZY hb))
  have hQ_dense : ∀ t (Y : InfSubNat), FinsetLtInfSub t Y →
      ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧ Q t Z := by
    intro t Y _
    let S₁ : Set ℕ := {b ∈ (Y : Set ℕ) | Accepts A (insert b t) (Z₁.dropFinset (insert b t))}
    let S₂ : Set ℕ := {b ∈ (Y : Set ℕ) | ¬ Accepts A (insert b t) (Z₁.dropFinset (insert b t))}
    have hUnion : (Y : Set ℕ) = S₁ ∪ S₂ := by
      ext b
      simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq, SetLike.mem_coe]
      exact ⟨fun hb ↦ (em _).elim (fun h ↦ Or.inl ⟨hb, h⟩) (fun h ↦ Or.inr ⟨hb, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hInf : S₁.Infinite ∨ S₂.Infinite := by
      rw [← Set.infinite_union, ← hUnion]
      exact Y.infinite
    rcases hInf with hS₁ | hS₂
    · exact ⟨⟨S₁, hS₁⟩, fun _ hb ↦ hb.1, Or.inl fun _ hb ↦ hb.2⟩
    · exact ⟨⟨S₂, hS₂⟩, fun _ hb ↦ hb.1, Or.inr fun _ hb ↦ hb.2⟩
  obtain ⟨Z, hZZ₁, hQZ⟩ :=
    exists_infSubNat_forall_subset_dropFinset hQ_mono hQ_dense s₀ Z₁ (hs₀.mono_right hZ₁Y₀)
  refine ⟨Z, hZZ₁.trans hZ₁Y₀, ?_⟩
  have hstep : ∀ t : Finset ℕ, s₀ ⊆ t → (t : Set ℕ) ⊆ (s₀ : Set ℕ) ∪ (Z : Set ℕ) →
      Rejects A t (Z.dropFinset t) →
      ∀ b ∈ Z.dropFinset t, Rejects A (insert b t) (Z.dropFinset (insert b t)) := by
    intro t hst htZ hRej_t b hb
    have h_not_all_acc : ¬ ∀ c ∈ Z.dropFinset t,
        Accepts A (insert c t) (Z₁.dropFinset (insert c t)) := by
      intro hall
      apply hRej_t.not_accepts
      apply accepts_of_forall_mem_accepts_insert (Z.finsetLtInfSub_dropFinset t)
      intro c hc
      rw [InfSubNat.dropFinset_dropFinset, Finset.union_insert,
        Finset.union_eq_left.mpr (Finset.Subset.refl t)]
      exact (hall c hc).mono_right (InfSubNat.dropFinset_mono_left hZZ₁ (insert c t))
    have h_none_acc : ∀ c ∈ Z.dropFinset t,
        ¬ Accepts A (insert c t) (Z₁.dropFinset (insert c t)) :=
      (hQZ t hst htZ).resolve_left h_not_all_acc
    have hbZ : b ∈ (Z : Set ℕ) := (InfSubNat.mem_dropFinset_iff.mp hb).1
    have h_ins_sub : ((insert b t : Finset ℕ) : Set ℕ) ⊆ (s₀ : Set ℕ) ∪ (Z₁ : Set ℕ) := by
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨Or.inr (hZZ₁ hbZ), htZ.trans (Set.union_subset_union_right _ hZZ₁)⟩
    rcases hDec₁ (insert b t) (hst.trans (Finset.subset_insert b t)) h_ins_sub with
      hAcc_ins | hRej_ins
    · exact False.elim (h_none_acc b hb hAcc_ins)
    · exact hRej_ins.mono_right (InfSubNat.dropFinset_mono_left hZZ₁ (insert b t))
  have hmain : ∀ k : ℕ, ∀ t : Finset ℕ, (t \ s₀).card = k →
      s₀ ⊆ t → (t : Set ℕ) ⊆ (s₀ : Set ℕ) ∪ (Z : Set ℕ) → Rejects A t (Z.dropFinset t) := by
    intro k
    induction k with
    | zero =>
      intro t hcard hst _
      have hEq : t = s₀ := Finset.Subset.antisymm
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)) hst
      rw [hEq]
      exact hRej.mono_right ((Z.dropFinset_subset s₀).trans (hZZ₁.trans hZ₁Y₀))
    | succ k ih =>
      intro t hcard hst htZ
      have hne : (t \ s₀).Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos k)
      let b : ℕ := (t \ s₀).max' hne
      have hb_sdiff : b ∈ t \ s₀ := Finset.max'_mem (t \ s₀) hne
      have hb_t : b ∈ t := (Finset.mem_sdiff.mp hb_sdiff).1
      have hb_not_s₀ : b ∉ s₀ := (Finset.mem_sdiff.mp hb_sdiff).2
      let t' : Finset ℕ := t.erase b
      have hst' : s₀ ⊆ t' := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxb ↦ hb_not_s₀ (hxb ▸ hx), hst hx⟩
      have ht'Z : (t' : Set ℕ) ⊆ (s₀ : Set ℕ) ∪ (Z : Set ℕ) :=
        (Finset.coe_subset.mpr (Finset.erase_subset b t)).trans htZ
      have hsdiff_eq : t' \ s₀ = (t \ s₀).erase b := by
        ext x; simp only [t', Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hcard' : (t' \ s₀).card = k := by
        rw [hsdiff_eq, Finset.card_erase_of_mem hb_sdiff, hcard, Nat.add_sub_cancel]
      have hRej_t' : Rejects A t' (Z.dropFinset t') := ih t' hcard' hst' ht'Z
      have hb_Z : b ∈ (Z : Set ℕ) := (htZ hb_t).resolve_left hb_not_s₀
      have hb_drop : b ∈ Z.dropFinset t' := by
        rw [InfSubNat.mem_dropFinset_iff]
        refine ⟨hb_Z, fun a ha ↦ ?_⟩
        have ha_ne_b : a ≠ b := (Finset.mem_erase.mp ha).1
        have ha_t : a ∈ t := (Finset.mem_erase.mp ha).2
        by_cases ha_s₀ : a ∈ s₀
        · exact finsetLtInfSub_iff.mp hs₀ a ha_s₀ b (hZ₁Y₀ (hZZ₁ hb_Z))
        · exact lt_of_le_of_ne (Finset.le_max' (t \ s₀) a (Finset.mem_sdiff.mpr ⟨ha_t, ha_s₀⟩))
            ha_ne_b
      have hRej_ins := hstep t' hst' ht'Z hRej_t' b hb_drop
      rwa [Finset.insert_erase hb_t] at hRej_ins
  exact fun t hst htZ ↦ hmain (t \ s₀).card t rfl hst htZ

private lemma initialFinset_ellentuckSet_props {s₀ : Finset ℕ} {Z X : InfSubNat}
    (hX : X ∈ ellentuckSet s₀ Z) {m : ℕ} (hm : s₀.card ≤ m) :
    s₀ ⊆ X.initialFinset m ∧
      ((X.initialFinset m : Finset ℕ) : Set ℕ) ⊆ (s₀ : Set ℕ) ∪ (Z : Set ℕ) ∧
      X ∈ ellentuckSet (X.initialFinset m) (Z.dropFinset (X.initialFinset m)) ∧
      (X.initialFinset m).card = m :=
  ⟨subset_initialFinset_of_mem_ellentuckSet hX hm,
    coe_initialFinset_subset_union_of_mem_ellentuckSet hX m,
    mem_ellentuckSet_initialFinset_dropFinset hX hm,
    X.card_initialFinset m⟩

/-- Every `ellentuckTopology`-open subset of `InfSubNat` is completely Ramsey. -/
theorem isCompletelyRamsey_of_isOpen_ellentuckTopology {U : Set InfSubNat}
    (hU : @IsOpen InfSubNat InfSubNat.ellentuckTopology U) :
    IsCompletelyRamsey U := by
  let : TopologicalSpace InfSubNat := InfSubNat.ellentuckTopology
  intro s₀ Y₀ hs₀
  obtain ⟨Z₁, hZ₁Y₀, hDec⟩ := exists_subset_decides U s₀ Y₀
  rcases hDec with hAcc | hRej
  · exact ⟨Z₁, hZ₁Y₀, Or.inl hAcc⟩
  · obtain ⟨Z, hZZ₁, hRejZ⟩ := hRej.exists_forall_dropFinset_rejects (hs₀.mono_right hZ₁Y₀)
    refine ⟨Z, hZZ₁.trans hZ₁Y₀, Or.inr (Set.disjoint_left.mpr fun X hX hXU ↦ ?_)⟩
    obtain ⟨_, hrW_mem, hXrW, hrWU⟩ :=
      (IsTopologicalBasis.mem_nhds_iff InfSubNat.isTopologicalBasis_ellentuckBasis).mp
        (hU.mem_nhds hXU)
    obtain ⟨r, W, _, rfl⟩ := InfSubNat.mem_ellentuckBasis_iff.mp hrW_mem
    let m : ℕ := max s₀.card r.card
    let t : Finset ℕ := X.initialFinset m
    obtain ⟨hst, htZ, -, -⟩ := initialFinset_ellentuckSet_props hX (le_max_left _ _)
    have hV_sub_Z : ((X.dropFinset t : InfSubNat) : Set ℕ) ⊆
        ((Z.dropFinset t : InfSubNat) : Set ℕ) :=
      dropFinset_initialFinset_subset_dropFinset hX (le_max_left _ _)
    have hV_acc : Accepts U t (X.dropFinset t) :=
      ((ellentuckSet_mono_right t
        (dropFinset_initialFinset_subset_dropFinset hXrW (le_max_right _ _))).trans
        (ellentuckSet_initialFinset_dropFinset_subset hXrW (le_max_right _ _))).trans hrWU
    exact hRejZ t hst htZ (X.dropFinset t) hV_sub_Z hV_acc

/-- Every open subset of `InfSubNat` (in its Polish topology) is completely Ramsey. -/
theorem _root_.IsOpen.isCompletelyRamsey {U : Set InfSubNat} (hU : IsOpen U) :
    IsCompletelyRamsey U :=
  isCompletelyRamsey_of_isOpen_ellentuckTopology
    (hU.mono InfSubNat.ellentuckTopology_le_instTopologicalSpace)

end CombinatorialDiagonalizationAndOpenRamsey

section CompletelyRamseySigmaAlgebra

open Set

/-- `IsCompletelyRamsey` is closed under complementation. -/
theorem IsCompletelyRamsey.compl {A : Set InfSubNat} (hA : IsCompletelyRamsey A) :
    IsCompletelyRamsey Aᶜ := by
  intro s Y hsY
  obtain ⟨Z, hZY, hZ⟩ := hA s Y hsY
  refine ⟨Z, hZY, ?_⟩
  rcases hZ with hsub | hdisj
  · exact Or.inr (disjoint_compl_right_iff_subset.mpr hsub)
  · exact Or.inl (Set.subset_compl_iff_disjoint_right.mpr hdisj)

@[grind =] lemma isCompletelyRamsey_compl_iff {A : Set InfSubNat} :
    IsCompletelyRamsey Aᶜ ↔ IsCompletelyRamsey A :=
  ⟨fun h ↦ compl_compl A ▸ h.compl, IsCompletelyRamsey.compl⟩

/-- Every closed subset of `InfSubNat` is completely Ramsey. -/
theorem _root_.IsClosed.isCompletelyRamsey {F : Set InfSubNat} (hF : IsClosed F) :
    IsCompletelyRamsey F :=
  isCompletelyRamsey_compl_iff.mp hF.isOpen_compl.isCompletelyRamsey

private lemma exists_infSubNat_forall_lt_of_hereditary_dense
    {Q : ℕ → InfSubNat → Prop} {t : Finset ℕ}
    (hQ_mono : ∀ k {Y Z : InfSubNat}, (Z : Set ℕ) ⊆ (Y : Set ℕ) → Q k Y → Q k Z)
    (hQ_dense : ∀ k (Y : InfSubNat), FinsetLtInfSub t Y →
      ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧ Q k Z)
    (n : ℕ) (Y : InfSubNat) (htY : FinsetLtInfSub t Y) :
    ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧ ∀ k < n, Q k Z := by
  induction n generalizing Y with
  | zero => exact ⟨Y, Set.Subset.rfl, fun _ hk ↦ False.elim (Nat.not_lt_zero _ hk)⟩
  | succ n ih =>
    obtain ⟨Z₁, hZ₁Y, hZ₁⟩ := ih Y htY
    obtain ⟨Z₂, hZ₂Z₁, hZ₂⟩ := hQ_dense n Z₁ (htY.mono_right hZ₁Y)
    refine ⟨Z₂, hZ₂Z₁.trans hZ₁Y, fun k hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact hQ_mono k hZ₂Z₁ (hZ₁ k hlt)
    · exact hZ₂

lemma exists_infSubNat_forall_lt_completelyRamsey {A : ℕ → Set InfSubNat}
    (hA : ∀ k, IsCompletelyRamsey (A k)) (t : Finset ℕ) (n : ℕ) :
    ∀ Y : InfSubNat, FinsetLtInfSub t Y →
      ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧
        ∀ k < n, ellentuckSet t Z ⊆ A k ∨ Disjoint (ellentuckSet t Z) (A k) :=
  exists_infSubNat_forall_lt_of_hereditary_dense
    (fun _ _ _ hZY h ↦ h.imp ((ellentuckSet_mono_right t hZY).trans ·)
      (·.mono_left (ellentuckSet_mono_right t hZY)))
    (fun k Y htY ↦ hA k t Y htY) n

private lemma exists_infSubNat_forall_subset_dropFinset_completelyRamsey {A : ℕ → Set InfSubNat}
    (hA : ∀ k, IsCompletelyRamsey (A k)) {s₀ : Finset ℕ} {Y₀ : InfSubNat}
    (hs₀ : FinsetLtInfSub s₀ Y₀) :
    ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y₀ : Set ℕ) ∧
      ∀ t : Finset ℕ, s₀ ⊆ t → (t : Set ℕ) ⊆ (s₀ : Set ℕ) ∪ (Z : Set ℕ) →
        ∀ k ≤ t.card, ellentuckSet t (Z.dropFinset t) ⊆ A k ∨
          Disjoint (ellentuckSet t (Z.dropFinset t)) (A k) := by
  refine exists_infSubNat_forall_subset_dropFinset
    (P := fun t W ↦ ∀ k ≤ t.card, ellentuckSet t W ⊆ A k ∨ Disjoint (ellentuckSet t W) (A k))
    (fun t _ _ hZY hPY k hk ↦ (hPY k hk).imp ((ellentuckSet_mono_right t hZY).trans ·)
      (·.mono_left (ellentuckSet_mono_right t hZY)))
    (fun t Y htY ↦ ?_) s₀ Y₀ hs₀
  obtain ⟨Z, hZY, hZ⟩ := exists_infSubNat_forall_lt_completelyRamsey hA t (t.card + 1) Y htY
  exact ⟨Z, hZY, fun k hk ↦ hZ k (Nat.lt_succ_of_le hk)⟩

/-- `IsCompletelyRamsey` is closed under countable unions. -/
theorem IsCompletelyRamsey.iUnion {A : ℕ → Set InfSubNat}
    (hA : ∀ n, IsCompletelyRamsey (A n)) :
    IsCompletelyRamsey (⋃ n, A n) := by
  intro s₀ Y₀ hs₀
  obtain ⟨Z₁, hZ₁Y₀, hPZ₁⟩ := exists_infSubNat_forall_subset_dropFinset_completelyRamsey hA hs₀
  obtain ⟨Z₂, hZ₂Z₁, hDec⟩ := exists_subset_decides (⋃ n, A n) s₀ Z₁
  rcases hDec with hAcc | hRej
  · exact ⟨Z₂, hZ₂Z₁.trans hZ₁Y₀, Or.inl hAcc⟩
  · obtain ⟨Z, hZZ₂, hRejZ⟩ :=
      hRej.exists_forall_dropFinset_rejects ((hs₀.mono_right hZ₁Y₀).mono_right hZ₂Z₁)
    have hZZ₁ : (Z : Set ℕ) ⊆ (Z₁ : Set ℕ) := hZZ₂.trans hZ₂Z₁
    refine ⟨Z, hZZ₁.trans hZ₁Y₀, Or.inr (Set.disjoint_left.mpr fun X hX hXUnion ↦ ?_)⟩
    obtain ⟨k, hXk⟩ := Set.mem_iUnion.mp hXUnion
    let t : Finset ℕ := X.initialFinset (max s₀.card k)
    obtain ⟨hst, htZ, hXt, hcard⟩ := initialFinset_ellentuckSet_props hX (le_max_left s₀.card k)
    have htZ₁ : (t : Set ℕ) ⊆ (s₀ : Set ℕ) ∪ (Z₁ : Set ℕ) :=
      htZ.trans (Set.union_subset_union_right _ hZZ₁)
    have hsub_drop := ellentuckSet_mono_right t (InfSubNat.dropFinset_mono_left hZZ₁ t)
    rcases hPZ₁ t hst htZ₁ k (hcard.symm ▸ le_max_right s₀.card k) with hsub | hdisj
    · exact (hRejZ t hst htZ).not_accepts
        (accepts_iff.mpr ((hsub_drop.trans hsub).trans (Set.subset_iUnion A k)))
    · exact Set.disjoint_left.mp (hdisj.mono_left hsub_drop) hXt hXk

/-- `IsCompletelyRamsey` is closed under countable intersections. -/
theorem IsCompletelyRamsey.iInter {A : ℕ → Set InfSubNat}
    (hA : ∀ n, IsCompletelyRamsey (A n)) :
    IsCompletelyRamsey (⋂ n, A n) := by
  rw [← isCompletelyRamsey_compl_iff, Set.compl_iInter]
  exact IsCompletelyRamsey.iUnion fun n ↦ (hA n).compl

/-- `IsCompletelyRamsey` is closed under binary unions. -/
theorem IsCompletelyRamsey.union {A B : Set InfSubNat}
    (hA : IsCompletelyRamsey A) (hB : IsCompletelyRamsey B) :
    IsCompletelyRamsey (A ∪ B) := by
  have hEq : A ∪ B = ⋃ n : ℕ, if n = 0 then A else B := by
    ext X
    simp only [Set.mem_union, Set.mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun hX ↦ ⟨0, by simp [hX]⟩) (fun hX ↦ ⟨1, by simp [hX]⟩),
      fun ⟨n, hn⟩ ↦ by split_ifs at hn with h0 <;> [exact Or.inl hn; exact Or.inr hn]⟩
  rw [hEq]
  refine IsCompletelyRamsey.iUnion fun n ↦ ?_
  split_ifs <;> assumption

/-- `IsCompletelyRamsey` is closed under binary intersections. -/
theorem IsCompletelyRamsey.inter {A B : Set InfSubNat}
    (hA : IsCompletelyRamsey A) (hB : IsCompletelyRamsey B) :
    IsCompletelyRamsey (A ∩ B) := by
  rw [← isCompletelyRamsey_compl_iff, Set.compl_inter]
  exact hA.compl.union hB.compl

/-- `IsCompletelyRamsey` is closed under set differences. -/
theorem IsCompletelyRamsey.sdiff {A B : Set InfSubNat}
    (hA : IsCompletelyRamsey A) (hB : IsCompletelyRamsey B) :
    IsCompletelyRamsey (A \ B) :=
  hA.inter hB.compl

end CompletelyRamseySigmaAlgebra

section EllentuckTheorem

open TopologicalSpace

lemma exists_infSubNat_forall_lt_disjoint_of_isRamseyNull {A : ℕ → Set InfSubNat}
    (hA : ∀ k, IsRamseyNull (A k)) (t : Finset ℕ) (n : ℕ) :
    ∀ Y : InfSubNat, FinsetLtInfSub t Y →
      ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧
        ∀ k < n, Disjoint (ellentuckSet t Z) (A k) :=
  exists_infSubNat_forall_lt_of_hereditary_dense
    (fun _ _ _ hZY h ↦ h.mono_left (ellentuckSet_mono_right t hZY))
    (fun k Y htY ↦ hA k t Y htY) n

/-- `IsRamseyNull` is closed under countable unions. -/
theorem IsRamseyNull.iUnion {A : ℕ → Set InfSubNat} (hA : ∀ n, IsRamseyNull (A n)) :
    IsRamseyNull (⋃ n, A n) := by
  intro s₀ Y₀ hs₀
  let P : Finset ℕ → InfSubNat → Prop := fun t W ↦
    ∀ k ≤ t.card, Disjoint (ellentuckSet t W) (A k)
  have hP_mono : ∀ t {Y Z : InfSubNat}, (Z : Set ℕ) ⊆ (Y : Set ℕ) → P t Y → P t Z :=
    fun t _ _ hZY hPY k hk ↦ (hPY k hk).mono_left (ellentuckSet_mono_right t hZY)
  have hP_dense : ∀ t (Y : InfSubNat), FinsetLtInfSub t Y →
      ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧ P t Z := by
    intro t Y htY
    obtain ⟨Z, hZY, hZ⟩ :=
      exists_infSubNat_forall_lt_disjoint_of_isRamseyNull hA t (t.card + 1) Y htY
    exact ⟨Z, hZY, fun k hk ↦ hZ k (Nat.lt_succ_of_le hk)⟩
  obtain ⟨Z, hZY₀, hPZ⟩ :=
    exists_infSubNat_forall_subset_dropFinset hP_mono hP_dense s₀ Y₀ hs₀
  refine ⟨Z, hZY₀, Set.disjoint_left.mpr fun X hX hXUnion ↦ ?_⟩
  obtain ⟨k, hXk⟩ := Set.mem_iUnion.mp hXUnion
  obtain ⟨hst, htZ, hXt, hcard⟩ := initialFinset_ellentuckSet_props hX (le_max_left s₀.card k)
  exact Set.disjoint_left.mp
    (hPZ (X.initialFinset (max s₀.card k)) hst htZ k (hcard.symm ▸ le_max_right s₀.card k)) hXt hXk

/-- **Ellentuck's nowhere-dense characterization**: `A : Set InfSubNat` is Ramsey-null if and only
if `A` is nowhere dense in `InfSubNat.ellentuckTopology`. -/
theorem isRamseyNull_iff_isNowhereDense_ellentuckTopology {A : Set InfSubNat} :
    IsRamseyNull A ↔ @IsNowhereDense InfSubNat InfSubNat.ellentuckTopology A := by
  let : TopologicalSpace InfSubNat := InfSubNat.ellentuckTopology
  constructor
  · intro hA
    rw [IsNowhereDense, Set.eq_empty_iff_forall_notMem]
    intro X hX
    obtain ⟨_, hmem, -, hsub⟩ :=
      (IsTopologicalBasis.mem_nhds_iff InfSubNat.isTopologicalBasis_ellentuckBasis).mp
        (mem_interior_iff_mem_nhds.mp hX)
    obtain ⟨s, Y, hsY, rfl⟩ := InfSubNat.mem_ellentuckBasis_iff.mp hmem
    obtain ⟨Z, hZY, hdisj⟩ := hA s Y hsY
    obtain ⟨W, hW⟩ := ellentuckSet_nonempty_of_finsetLtInfSub (hsY.mono_right hZY)
    have hW_cl : W ∈ closure A := hsub (ellentuckSet_mono_right s hZY hW)
    obtain ⟨V, hVZ, hVA⟩ := (mem_closure_iff.mp hW_cl) (ellentuckSet s Z)
      (InfSubNat.isOpen_ellentuckTopology_ellentuckSet s Z) hW
    exact Set.disjoint_left.mp hdisj hVZ hVA
  · intro hnd s Y hsY
    have hU_open : IsOpen (closure A)ᶜ := isClosed_closure.isOpen_compl
    have hU_dense : Dense (closure A)ᶜ := interior_eq_empty_iff_dense_compl.mp hnd
    obtain ⟨Z, hZY, hZ⟩ :=
      isCompletelyRamsey_of_isOpen_ellentuckTopology hU_open s Y hsY
    rcases hZ with hsub | hdisj
    · exact ⟨Z, hZY, Set.subset_compl_iff_disjoint_right.mp
        (hsub.trans (Set.compl_subset_compl.mpr subset_closure))⟩
    · exfalso
      obtain ⟨W, hWZ, hWU⟩ := hU_dense.inter_open_nonempty (ellentuckSet s Z)
        (InfSubNat.isOpen_ellentuckTopology_ellentuckSet s Z)
        (ellentuckSet_nonempty_of_finsetLtInfSub (hsY.mono_right hZY))
      exact Set.disjoint_left.mp hdisj hWZ hWU

/-- **Ellentuck's meager-collapse theorem**: `A : Set InfSubNat` is Ramsey-null if and only if `A`
is meager in `InfSubNat.ellentuckTopology`. -/
theorem isRamseyNull_iff_isMeagre_ellentuckTopology {A : Set InfSubNat} :
    IsRamseyNull A ↔ @IsMeagre InfSubNat InfSubNat.ellentuckTopology A := by
  let : TopologicalSpace InfSubNat := InfSubNat.ellentuckTopology
  constructor
  · exact fun h ↦ (isRamseyNull_iff_isNowhereDense_ellentuckTopology.mp h).isMeagre
  · intro h
    obtain ⟨S, hS_nd, hS_cnt, hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp h
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · rw [Set.sUnion_empty] at hsub
      exact isRamseyNull_empty.mono hsub
    · obtain ⟨f, rfl⟩ := hS_cnt.exists_eq_range hSne
      rw [Set.sUnion_range] at hsub
      exact (IsRamseyNull.iUnion fun n ↦
        isRamseyNull_iff_isNowhereDense_ellentuckTopology.mpr
          (hS_nd (f n) (Set.mem_range_self n))).mono hsub

/-- `(InfSubNat, InfSubNat.ellentuckTopology)` is a Baire space. -/
theorem InfSubNat.baireSpace_ellentuckTopology :
    @BaireSpace InfSubNat InfSubNat.ellentuckTopology := by
  let : TopologicalSpace InfSubNat := InfSubNat.ellentuckTopology
  refine ⟨fun f hf_open hf_dense ↦ ?_⟩
  have hnull : ∀ n, IsRamseyNull (f n)ᶜ := fun n ↦
    isRamseyNull_iff_isNowhereDense_ellentuckTopology.mpr
      ((isClosed_isNowhereDense_iff_compl.mpr
        ⟨by simpa using hf_open n, by simpa using hf_dense n⟩).2)
  have hnd_union : IsNowhereDense (⋃ n, (f n)ᶜ) :=
    isRamseyNull_iff_isNowhereDense_ellentuckTopology.mp (IsRamseyNull.iUnion hnull)
  have hd_cl : Dense (closure (⋃ n, (f n)ᶜ))ᶜ := interior_eq_empty_iff_dense_compl.mp hnd_union
  refine hd_cl.mono fun X hX ↦ Set.mem_iInter.mpr fun n ↦ ?_
  by_contra hfn
  exact hX (subset_closure (Set.mem_iUnion.mpr ⟨n, hfn⟩))

/-- **Ellentuck's theorem** (1974): a subset `A : Set InfSubNat` is completely Ramsey if and only
if `A` has the property of Baire (`BaireMeasurableSet`) in `InfSubNat.ellentuckTopology`. -/
theorem isCompletelyRamsey_iff_baireMeasurableSet_ellentuckTopology {A : Set InfSubNat} :
    IsCompletelyRamsey A ↔ @BaireMeasurableSet InfSubNat InfSubNat.ellentuckTopology A := by
  let : TopologicalSpace InfSubNat := InfSubNat.ellentuckTopology
  constructor
  · intro hA
    have hnull : IsRamseyNull (A \ interior A) := by
      intro s Y hsY
      obtain ⟨Z, hZY, hZ⟩ := hA s Y hsY
      refine ⟨Z, hZY, ?_⟩
      rcases hZ with hsub | hdisj
      · have hint : ellentuckSet s Z ⊆ interior A :=
          interior_maximal hsub (InfSubNat.isOpen_ellentuckTopology_ellentuckSet s Z)
        exact Set.disjoint_left.mpr fun X hX hXdiff ↦ hXdiff.2 (hint hX)
      · exact hdisj.mono_right Set.sdiff_subset
    have hmeagre : IsMeagre (A \ interior A) :=
      isRamseyNull_iff_isMeagre_ellentuckTopology.mp hnull
    rw [← Set.union_sdiff_cancel (interior_subset : interior A ⊆ A)]
    exact isOpen_interior.baireMeasurableSet.union hmeagre.baireMeasurableSet
  · intro hA
    obtain ⟨U, hU_open, hEq⟩ := BaireMeasurableSet.iff_residualEq_isOpen.mp hA
    have hmem : ∀ᶠ X in residual InfSubNat, X ∈ A ↔ X ∈ U := Filter.eventuallyEqSet_iff.mp hEq
    have hAU_m : IsMeagre (A \ U) :=
      Filter.mem_of_superset hmem fun _ hX hdiff ↦ hdiff.2 (hX.mp hdiff.1)
    have hUA_m : IsMeagre (U \ A) :=
      Filter.mem_of_superset hmem fun _ hX hdiff ↦ hdiff.2 (hX.mpr hdiff.1)
    have hAU : IsCompletelyRamsey (A \ U) :=
      (isRamseyNull_iff_isMeagre_ellentuckTopology.mpr hAU_m).isCompletelyRamsey
    have hUA : IsCompletelyRamsey (U \ A) :=
      (isRamseyNull_iff_isMeagre_ellentuckTopology.mpr hUA_m).isCompletelyRamsey
    have hU_cr : IsCompletelyRamsey U := isCompletelyRamsey_of_isOpen_ellentuckTopology hU_open
    have hdecomp : A = (U \ (U \ A)) ∪ (A \ U) := by
      ext X; simp only [Set.mem_union, Set.mem_sdiff]; tauto
    rw [hdecomp]
    exact (hU_cr.sdiff hUA).union hAU

end EllentuckTheorem

end Descriptive

section GalvinPrikryAndAutomaticContinuity

open Descriptive MeasureTheory

/-- **The Galvin–Prikry theorem**: every Borel subset `B : Set InfSubNat` is completely Ramsey. -/
theorem MeasurableSet.isCompletelyRamsey {B : Set InfSubNat} (hB : MeasurableSet B) :
    IsCompletelyRamsey B := by
  have hB' : MeasurableSet[MeasurableSpace.generateFrom (Set.range infSubCylinder)] B := by
    rw [← borel_infSubNat_eq_generateFrom_range_infSubCylinder]
    exact hB
  refine @MeasurableSpace.generateFrom_induction InfSubNat (Set.range infSubCylinder)
    (fun S _ ↦ IsCompletelyRamsey S) ?_ ?_ ?_ ?_ B hB'
  · rintro _ ⟨s, rfl⟩ _
    exact (isOpen_infSubCylinder s).isCompletelyRamsey
  · exact isCompletelyRamsey_empty
  · exact fun _ _ hS ↦ hS.compl
  · exact fun _ _ hf ↦ IsCompletelyRamsey.iUnion hf

/-- **The Galvin–Prikry theorem** (Ramsey-cube form): every Borel subset `B : Set InfSubNat` is a
Ramsey set. -/
theorem MeasurableSet.isRamseySet {B : Set InfSubNat} (hB : MeasurableSet B) :
    IsRamseySet B :=
  hB.isCompletelyRamsey.isRamseySet

/-- For every Borel subset `B : Set InfSubNat` and `Y : InfSubNat`, some `Z ⊆ Y` satisfies
`infSubCube Z ⊆ B` or `infSubCube Z ⊆ Bᶜ`. -/
theorem MeasurableSet.exists_infSubCube_subset_or_subset_compl {B : Set InfSubNat}
    (hB : MeasurableSet B) (Y : InfSubNat) :
    ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧
      (infSubCube Z ⊆ B ∨ infSubCube Z ⊆ Bᶜ) := by
  obtain ⟨Z, hZY, hZ⟩ := hB.isRamseySet Y
  refine ⟨Z, hZY, ?_⟩
  rcases hZ with hsub | hdisj
  · exact Or.inl hsub
  · exact Or.inr (Set.subset_compl_iff_disjoint_right.mpr hdisj)

namespace Descriptive

/-- Order-lifting map `InfSubNat → InfSubNat` sending `X` to `Y.enum '' X`. -/
noncomputable def infSubCubeMap (Y X : InfSubNat) : InfSubNat :=
  InfSubNat.ofStrictMono (Y.enum ∘ X.enum) (Y.strictMono_enum.comp X.strictMono_enum)

lemma infSubCubeMap_def (Y X : InfSubNat) :
    infSubCubeMap Y X =
      InfSubNat.ofStrictMono (Y.enum ∘ X.enum) (Y.strictMono_enum.comp X.strictMono_enum) := rfl

@[simp, grind =] theorem enum_infSubCubeMap (Y X : InfSubNat) (i : ℕ) :
    (infSubCubeMap Y X).enum i = Y.enum (X.enum i) := by
  simp [infSubCubeMap]

@[simp, grind =] theorem coe_infSubCubeMap (Y X : InfSubNat) :
    ((infSubCubeMap Y X : InfSubNat) : Set ℕ) = Y.enum '' (X : Set ℕ) := by
  rw [infSubCubeMap, InfSubNat.coe_ofStrictMono, Set.range_comp, X.range_enum]

@[simp, grind =] lemma mem_infSubCubeMap_iff {Y X : InfSubNat} {n : ℕ} :
    n ∈ infSubCubeMap Y X ↔ n ∈ Y.enum '' (X : Set ℕ) := by
  rw [← SetLike.mem_coe, coe_infSubCubeMap]

lemma enum_mem_infSubCubeMap_iff (Y X : InfSubNat) (i : ℕ) :
    Y.enum i ∈ infSubCubeMap Y X ↔ i ∈ X := by
  rw [mem_infSubCubeMap_iff, Set.mem_image]
  exact ⟨fun ⟨j, hj, hEq⟩ ↦ Y.enum_injective hEq ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩

lemma infSubCubeMap_mem_infSubCube (Y X : InfSubNat) :
    infSubCubeMap Y X ∈ infSubCube Y := by
  rw [mem_infSubCube_iff, coe_infSubCubeMap, ← Y.range_enum]
  exact Set.image_subset_range _ _

/-- `infSubCubeMap Y` commutes with `shiftMap`. -/
@[simp, grind =] theorem shiftMap_infSubCubeMap (Y X : InfSubNat) :
    shiftMap (infSubCubeMap Y X) = infSubCubeMap Y (shiftMap X) := by
  refine InfSubNat.ext_enum fun i ↦ ?_
  rw [enum_shiftMap, enum_infSubCubeMap, enum_infSubCubeMap, enum_shiftMap]

private lemma toCantor_eq_toCantor_of_iff {X W : InfSubNat} {m i : ℕ}
    (h : m ∈ X ↔ i ∈ W) : X.toCantor m = W.toCantor i := by
  cases hW : W.toCantor i
  · rw [InfSubNat.toCantor_eq_false_iff] at hW ⊢
    exact mt h.mp hW
  · rw [InfSubNat.toCantor_eq_true_iff] at hW ⊢
    exact h.mpr hW

/-- `infSubCubeMap Y` is continuous on `InfSubNat`. -/
@[continuity, fun_prop]
theorem continuous_infSubCubeMap (Y : InfSubNat) : Continuous (infSubCubeMap Y) := by
  rw [InfSubNat.continuous_iff_forall_continuous_toCantor]
  intro n
  by_cases hn : n ∈ Y
  · obtain ⟨i, rfl⟩ := Y.mem_iff_exists_enum_eq.mp hn
    have h : (fun X : InfSubNat ↦ (infSubCubeMap Y X).toCantor (Y.enum i)) =
        fun X : InfSubNat ↦ X.toCantor i :=
      funext fun X ↦ toCantor_eq_toCantor_of_iff (enum_mem_infSubCubeMap_iff Y X i)
    rw [h]
    exact InfSubNat.continuous_toCantor_apply i
  · have h : (fun X : InfSubNat ↦ (infSubCubeMap Y X).toCantor n) = fun _ ↦ false := by
      ext X
      rw [InfSubNat.toCantor_eq_false_iff]
      exact fun hn' ↦ hn (mem_infSubCube_iff.mp (infSubCubeMap_mem_infSubCube Y X) hn')
    rw [h]
    exact continuous_const

lemma infinite_preimage_enum_of_mem_infSubCube {Y : InfSubNat} (Z : infSubCube Y) :
    (Y.enum ⁻¹' (Z.val : Set ℕ)).Infinite := by
  have himg : Y.enum '' (Y.enum ⁻¹' (Z.val : Set ℕ)) = (Z.val : Set ℕ) := by
    rw [Set.image_preimage_eq_inter_range, Y.range_enum,
      Set.inter_eq_self_of_subset_left (mem_infSubCube_iff.mp Z.property)]
  exact (himg.symm ▸ Z.val.infinite).of_image Y.enum

/-- Inverse order-pullback map `infSubCube Y → InfSubNat` sending `Z` to `Y.enum ⁻¹' Z`. -/
noncomputable def infSubCubeInvMap (Y : InfSubNat) (Z : infSubCube Y) : InfSubNat :=
  ⟨Y.enum ⁻¹' (Z.val : Set ℕ), infinite_preimage_enum_of_mem_infSubCube Z⟩

lemma infSubCubeInvMap_def (Y : InfSubNat) (Z : infSubCube Y) :
    infSubCubeInvMap Y Z =
      ⟨Y.enum ⁻¹' (Z.val : Set ℕ), infinite_preimage_enum_of_mem_infSubCube Z⟩ := rfl

@[simp, grind =] lemma coe_infSubCubeInvMap (Y : InfSubNat) (Z : infSubCube Y) :
    ((infSubCubeInvMap Y Z : InfSubNat) : Set ℕ) = Y.enum ⁻¹' (Z.val : Set ℕ) := rfl

@[simp, grind =] lemma mem_infSubCubeInvMap_iff {Y : InfSubNat} {Z : infSubCube Y} {i : ℕ} :
    i ∈ infSubCubeInvMap Y Z ↔ Y.enum i ∈ Z.val := Iff.rfl

@[simp, grind =] lemma infSubCubeInvMap_infSubCubeMap (Y X : InfSubNat) :
    infSubCubeInvMap Y ⟨infSubCubeMap Y X, infSubCubeMap_mem_infSubCube Y X⟩ = X := by
  refine SetLike.ext fun i ↦ ?_
  rw [mem_infSubCubeInvMap_iff, enum_mem_infSubCubeMap_iff]

@[simp, grind =] lemma infSubCubeMap_infSubCubeInvMap (Y : InfSubNat) (Z : infSubCube Y) :
    infSubCubeMap Y (infSubCubeInvMap Y Z) = Z.val := by
  refine SetLike.ext' ?_
  rw [coe_infSubCubeMap, coe_infSubCubeInvMap, Set.image_preimage_eq_inter_range, Y.range_enum,
    Set.inter_eq_self_of_subset_left (mem_infSubCube_iff.mp Z.property)]

@[continuity, fun_prop]
lemma continuous_infSubCubeInvMap (Y : InfSubNat) : Continuous (infSubCubeInvMap Y) := by
  rw [InfSubNat.continuous_iff_forall_continuous_toCantor]
  intro i
  have h : (fun Z : infSubCube Y ↦ (infSubCubeInvMap Y Z).toCantor i) =
      fun Z : infSubCube Y ↦ Z.val.toCantor (Y.enum i) :=
    funext fun Z ↦ toCantor_eq_toCantor_of_iff mem_infSubCubeInvMap_iff
  rw [h]
  exact (InfSubNat.continuous_toCantor_apply (Y.enum i)).comp continuous_subtypeVal

/-- Canonical shift-equivariant homeomorphism `InfSubNat ≃ₜ infSubCube Y` sending `X` to
`Y.enum '' X`. -/
noncomputable def infSubCubeHomeomorph (Y : InfSubNat) : InfSubNat ≃ₜ infSubCube Y where
  toFun X := ⟨infSubCubeMap Y X, infSubCubeMap_mem_infSubCube Y X⟩
  invFun := infSubCubeInvMap Y
  left_inv X := infSubCubeInvMap_infSubCubeMap Y X
  right_inv Z := Subtype.ext (infSubCubeMap_infSubCubeInvMap Y Z)
  continuous_toFun := (continuous_infSubCubeMap Y).subtype_mk (infSubCubeMap_mem_infSubCube Y)
  continuous_invFun := continuous_infSubCubeInvMap Y

@[simp, grind =] lemma coe_infSubCubeHomeomorph_apply (Y X : InfSubNat) :
    ((infSubCubeHomeomorph Y X : infSubCube Y) : InfSubNat) = infSubCubeMap Y X := rfl

@[simp, grind =] lemma infSubCubeHomeomorph_symm_apply (Y : InfSubNat) (Z : infSubCube Y) :
    (infSubCubeHomeomorph Y).symm Z = infSubCubeInvMap Y Z := rfl

/-- Enumeration formula for `infSubCubeHomeomorph Y X`. -/
theorem enum_coe_infSubCubeHomeomorph (Y X : InfSubNat) (i : ℕ) :
    ((infSubCubeHomeomorph Y X : infSubCube Y) : InfSubNat).enum i = Y.enum (X.enum i) :=
  enum_infSubCubeMap Y X i

/-- `infSubCubeHomeomorph Y` commutes with `shiftMap`. -/
theorem shiftMap_coe_infSubCubeHomeomorph (Y X : InfSubNat) :
    shiftMap ((infSubCubeHomeomorph Y X : infSubCube Y) : InfSubNat) =
      ((infSubCubeHomeomorph Y (shiftMap X) : infSubCube Y) : InfSubNat) :=
  shiftMap_infSubCubeMap Y X

end Descriptive

/-- **Mathias–Simpson automatic continuity**: for any Borel measurable map `Φ : InfSubNat → Z` into
a second-countable space `Z` with `OpensMeasurableSpace Z` and any `Y : InfSubNat`, there exists
`W ⊆ Y` such that `ContinuousOn Φ (infSubCube W)`. -/
theorem Measurable.exists_infSubCube_continuousOn {Z : Type*} [TopologicalSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {Φ : InfSubNat → Z} (hΦ : Measurable Φ) (Y : InfSubNat) :
    ∃ W : InfSubNat, (W : Set ℕ) ⊆ (Y : Set ℕ) ∧ ContinuousOn Φ (infSubCube W) := by
  obtain ⟨b, hb_count, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis Z
  by_cases hb_ne : b.Nonempty
  · obtain ⟨U, rfl⟩ := hb_count.exists_eq_range hb_ne
    have hU_ramsey : ∀ k : ℕ, IsCompletelyRamsey (Φ ⁻¹' U k) := fun k ↦
      (hΦ (hb_basis.isOpen (Set.mem_range_self k)).measurableSet).isCompletelyRamsey
    obtain ⟨W, hWY, hPW⟩ :=
      exists_infSubNat_forall_subset_dropFinset_completelyRamsey hU_ramsey (finsetLtInfSub_empty Y)
    refine ⟨W, hWY, ?_⟩
    rw [continuousOn_iff_continuous_domRestrict, hb_basis.continuous_iff]
    rintro _ ⟨k, rfl⟩
    rw [isOpen_iff_forall_mem_open]
    intro X hX
    let t : Finset ℕ := X.val.initialFinset k
    refine ⟨(Subtype.val : infSubCube W → InfSubNat) ⁻¹' infSubCylinder t, ?_,
      (isOpen_infSubCylinder t).preimage continuous_subtypeVal,
      mem_infSubCylinder_iff.mpr (X.val.isNatInitialSegment_initialFinset k)⟩
    intro X' hX'
    have hX_ell : X.val ∈ ellentuckSet ∅ W := by
      rw [ellentuckSet_empty]
      exact X.property
    obtain ⟨hst, htW, hXt, hcard⟩ := initialFinset_ellentuckSet_props hX_ell (Nat.zero_le k)
    rcases hPW t hst htW k hcard.ge with hsub | hdisj
    · exact hsub (mem_ellentuckSet_dropFinset_of_mem_infSubCube_of_mem_infSubCylinder X'.property
        hX')
    · exact False.elim (Set.disjoint_left.mp hdisj hXt hX)
  · have hb_empty : b = ∅ := Set.not_nonempty_iff_eq_empty.mp hb_ne
    refine ⟨Y, Set.Subset.rfl, ?_⟩
    rw [continuousOn_iff_continuous_domRestrict, hb_basis.continuous_iff]
    intro V hV
    rw [hb_empty] at hV
    exact False.elim hV

/-- For any Borel measurable map `Φ : InfSubNat → Z` into a second-countable space `Z` with
`OpensMeasurableSpace Z` and any `Y : InfSubNat`, there exists `W ⊆ Y` such that
`Φ ∘ infSubCubeHomeomorph W` is continuous. -/
theorem Measurable.exists_continuous_comp_infSubCubeHomeomorph {Z : Type*} [TopologicalSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {Φ : InfSubNat → Z} (hΦ : Measurable Φ) (Y : InfSubNat) :
    ∃ W : InfSubNat, (W : Set ℕ) ⊆ (Y : Set ℕ) ∧
      Continuous (fun X : InfSubNat ↦ Φ (infSubCubeHomeomorph W X)) := by
  obtain ⟨W, hWY, hContOn⟩ := hΦ.exists_infSubCube_continuousOn Y
  refine ⟨W, hWY, ?_⟩
  rw [continuousOn_iff_continuous_domRestrict] at hContOn
  exact hContOn.comp (infSubCubeHomeomorph W).continuous

end GalvinPrikryAndAutomaticContinuity
