module

public import PaperLib.Combinatorics.Matroid.Greedoid.Basic

/-!
# Strong Greedoids (Gauss Greedoids)

This module develops the theory of finite *strong greedoids* (also called *Gauss greedoids*)
following Bryant–Sharpe (1999) and Korte–Lovász–Schrader (1991), directly on `Set (Finset α)` on
top of `PaperLib.Greedoid.IsGreedoid`.

A family `ℱ : Set (Finset α)` on a finite ground set `E : Finset α` is a *strong greedoid*
(`PaperLib.Greedoid.IsStrongGreedoid E ℱ`) when `(E, ℱ)` is a finite greedoid and satisfies the
strong exchange property: whenever `A, B ∈ ℱ` satisfy `#A = #B + 1`, there exists `a ∈ A \ B`
such that both `insert a B ∈ ℱ` and `A.erase a ∈ ℱ`.

## Main declarations

- `PaperLib.Greedoid.IsStrongGreedoid`, `PaperLib.Greedoid.isStrongGreedoid_def`,
  `PaperLib.Greedoid.isStrongGreedoid_iff`, `PaperLib.Greedoid.IsStrongGreedoid.toIsGreedoid`,
  `PaperLib.Greedoid.IsStrongGreedoid.subset_ground`,
  `PaperLib.Greedoid.IsStrongGreedoid.empty_mem`, `PaperLib.Greedoid.IsStrongGreedoid.augment`,
  `PaperLib.Greedoid.IsStrongGreedoid.strong_augment`,
  `PaperLib.Greedoid.IsStrongGreedoid.card_le_ground`,
  `PaperLib.Greedoid.IsStrongGreedoid.exists_erase_mem`,
  `PaperLib.Greedoid.IsStrongGreedoid.mono_ground`,
  `PaperLib.Greedoid.IsStrongGreedoid.map_equiv`: strong greedoid predicate and basic API.
- `PaperLib.Greedoid.isStrongGreedoid_iff_kls_axioms`,
  `PaperLib.Greedoid.isStrongGreedoid_iff_axioms`,
  `PaperLib.Greedoid.isStrongGreedoid_of_forall_card_exists`,
  `PaperLib.Greedoid.isStrongGreedoid_of_forall_le_card_exists`: equivalence with the
  Korte–Lovász–Schrader / Bryant–Sharpe axiom systems and cardinal-completeness accessibility
  criteria.
- `PaperLib.Greedoid.isStrongGreedoid_of_isGreedoid_of_hereditary`,
  `PaperLib.Matroid.isStrongGreedoid_finset_indep`,
  `PaperLib.Matroid.isStrongGreedoid_finset_indep_of_finite`,
  `PaperLib.Greedoid.isStrongGreedoid_iff_matroid_of_hereditary`,
  `PaperLib.Greedoid.isStrongGreedoid_and_hereditary_iff_exists_matroid`: bidirectional bridge
  between finite `Matroid α` and hereditary strong greedoids.
- `PaperLib.Greedoid.isStrongGreedoid_chainGreedoidFin2`,
  `PaperLib.Greedoid.nonStrongGreedoidFin3`, `PaperLib.Greedoid.nonStrongGreedoidFin3_def`,
  `PaperLib.Greedoid.mem_nonStrongGreedoidFin3_iff`,
  `PaperLib.Greedoid.isGreedoid_nonStrongGreedoidFin3`,
  `PaperLib.Greedoid.not_isStrongGreedoid_nonStrongGreedoidFin3`,
  `PaperLib.Greedoid.not_isStrongGreedoid_nonGreedoidFin2`,
  `PaperLib.Greedoid.vacuous_strong_exchange_nonGreedoidFin2`,
  `PaperLib.Greedoid.not_accessible_nonGreedoidFin2`: strict separation witnesses
  (`Matroids ⊊ Strong Greedoids ⊊ Greedoids`) and sharpness of accessibility.

## References

* Dmitrii Krachun, Rozalina Mirgalimova, *Strong greedoid structure of $r$-removed
  $P$-orderings*, arXiv:2309.10104 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

variable {α β : Type*}

namespace Greedoid

/-! ### Definition and Basic API -/

section Basic

/-- A family `ℱ : Set (Finset α)` on a finite ground set `E : Finset α` is a *strong greedoid*
(or *Gauss greedoid*) if `(E, ℱ)` is a finite greedoid and satisfies the strong exchange property:
whenever `A, B ∈ ℱ` satisfy `#A = #B + 1`, there exists `a ∈ A \ B` such that `insert a B ∈ ℱ`
and `A.erase a ∈ ℱ`. -/
@[expose]
def IsStrongGreedoid [DecidableEq α] (E : Finset α) (ℱ : Set (Finset α)) : Prop :=
  IsGreedoid E ℱ ∧
    ∀ ⦃A B : Finset α⦄, A ∈ ℱ → B ∈ ℱ → A.card = B.card + 1 →
      ∃ a ∈ A \ B, insert a B ∈ ℱ ∧ A.erase a ∈ ℱ

/-- Definitional equality for `PaperLib.Greedoid.IsStrongGreedoid`. -/
theorem isStrongGreedoid_def [DecidableEq α] (E : Finset α) (ℱ : Set (Finset α)) :
    IsStrongGreedoid E ℱ =
      (IsGreedoid E ℱ ∧
        ∀ ⦃A B : Finset α⦄, A ∈ ℱ → B ∈ ℱ → A.card = B.card + 1 →
          ∃ a ∈ A \ B, insert a B ∈ ℱ ∧ A.erase a ∈ ℱ) :=
  rfl

/-- Logical characterization of `PaperLib.Greedoid.IsStrongGreedoid`. -/
@[grind =]
theorem isStrongGreedoid_iff [DecidableEq α] (E : Finset α) (ℱ : Set (Finset α)) :
    IsStrongGreedoid E ℱ ↔
      IsGreedoid E ℱ ∧
        ∀ ⦃A B : Finset α⦄, A ∈ ℱ → B ∈ ℱ → A.card = B.card + 1 →
          ∃ a ∈ A \ B, insert a B ∈ ℱ ∧ A.erase a ∈ ℱ :=
  Iff.rfl

/-- Every strong greedoid is in particular a greedoid. -/
theorem IsStrongGreedoid.toIsGreedoid [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hSG : IsStrongGreedoid E ℱ) : IsGreedoid E ℱ :=
  hSG.1

/-- Every feasible set of a strong greedoid is a subset of the ground set. -/
theorem IsStrongGreedoid.subset_ground [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hSG : IsStrongGreedoid E ℱ) {X : Finset α} (hX : X ∈ ℱ) : X ⊆ E :=
  hSG.toIsGreedoid.subset_ground hX

/-- The empty set is feasible in every strong greedoid. -/
theorem IsStrongGreedoid.empty_mem [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hSG : IsStrongGreedoid E ℱ) : ∅ ∈ ℱ :=
  hSG.toIsGreedoid.empty_mem

/-- Single-element augmentation in a strong greedoid: if `X, Y ∈ ℱ` and `#X < #Y`, then there
exists `y ∈ Y \ X` such that `insert y X ∈ ℱ`. -/
theorem IsStrongGreedoid.augment [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hSG : IsStrongGreedoid E ℱ) {X Y : Finset α} (hX : X ∈ ℱ) (hY : Y ∈ ℱ)
    (hcard : X.card < Y.card) : ∃ y ∈ Y \ X, insert y X ∈ ℱ :=
  hSG.toIsGreedoid.augment hX hY hcard

/-- Strong exchange in a strong greedoid: if `A, B ∈ ℱ` and `#A = #B + 1`, then there exists
`a ∈ A \ B` such that `insert a B ∈ ℱ` and `A.erase a ∈ ℱ`. -/
theorem IsStrongGreedoid.strong_augment [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hSG : IsStrongGreedoid E ℱ) {A B : Finset α} (hA : A ∈ ℱ) (hB : B ∈ ℱ)
    (hcard : A.card = B.card + 1) :
    ∃ a ∈ A \ B, insert a B ∈ ℱ ∧ A.erase a ∈ ℱ :=
  hSG.2 hA hB hcard

/-- Every feasible set of a strong greedoid on `E` has cardinality at most `#E`. -/
theorem IsStrongGreedoid.card_le_ground [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hSG : IsStrongGreedoid E ℱ) {X : Finset α} (hX : X ∈ ℱ) : X.card ≤ E.card :=
  hSG.toIsGreedoid.card_le_ground hX

/-- **Accessibility**: every nonempty feasible set `X ∈ ℱ` in a strong greedoid contains an
element `x ∈ X` such that `X.erase x ∈ ℱ`. -/
theorem IsStrongGreedoid.exists_erase_mem [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hSG : IsStrongGreedoid E ℱ) {X : Finset α} (hX : X ∈ ℱ) (hne : X.Nonempty) :
    ∃ x ∈ X, X.erase x ∈ ℱ :=
  hSG.toIsGreedoid.exists_erase_mem hX hne

/-- Enlarging the ground set preserves the strong greedoid property. -/
theorem IsStrongGreedoid.mono_ground [DecidableEq α] {E E' : Finset α} {ℱ : Set (Finset α)}
    (hSG : IsStrongGreedoid E ℱ) (hEE' : E ⊆ E') : IsStrongGreedoid E' ℱ :=
  ⟨hSG.toIsGreedoid.mono_ground hEE', hSG.2⟩

/-- Transport of a strong greedoid along an equivalence `e : α ≃ β`. -/
theorem IsStrongGreedoid.map_equiv [DecidableEq α] [DecidableEq β] {E : Finset α}
    {ℱ : Set (Finset α)} (hSG : IsStrongGreedoid E ℱ) (e : α ≃ β) :
    IsStrongGreedoid (E.map e.toEmbedding) ((fun X : Finset α ↦ X.map e.toEmbedding) '' ℱ) := by
  refine ⟨hSG.toIsGreedoid.map_equiv e, ?_⟩
  rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩ hcard
  rw [Finset.card_map, Finset.card_map] at hcard
  obtain ⟨a, ha, hins, herase⟩ := hSG.strong_augment hA hB hcard
  rw [Finset.mem_sdiff] at ha
  refine ⟨e a, Finset.mem_sdiff.mpr ⟨Finset.mem_map_of_mem _ ha.1, ?_⟩,
    ⟨insert a B, hins, Finset.map_insert _ _ _⟩, ⟨A.erase a, herase, ?_⟩⟩
  · intro hmem
    rw [Finset.mem_map_equiv] at hmem
    exact ha.2 (by simpa using hmem)
  · ext x
    simp [Finset.mem_erase, Finset.mem_map_equiv]

end Basic

/-! ### Korte–Lovász–Schrader and Bryant–Sharpe Axiom Characterizations -/

section Axioms

private lemma augment_of_accessible_of_strong [DecidableEq α] {ℱ : Set (Finset α)}
    (hacc : ∀ ⦃X : Finset α⦄, X ∈ ℱ → X.Nonempty → ∃ x ∈ X, X.erase x ∈ ℱ)
    (hstrong : ∀ ⦃A B : Finset α⦄, A ∈ ℱ → B ∈ ℱ → A.card = B.card + 1 →
      ∃ a ∈ A \ B, insert a B ∈ ℱ ∧ A.erase a ∈ ℱ) :
    ∀ (d : ℕ) {X Y : Finset α}, X ∈ ℱ → Y ∈ ℱ → Y.card - X.card = d + 1 →
      ∃ y ∈ Y \ X, insert y X ∈ ℱ
  | 0, X, Y, hX, hY, hdiff => by
      have hcard : Y.card = X.card + 1 := by omega
      obtain ⟨a, ha, hins, -⟩ := hstrong hY hX hcard
      exact ⟨a, ha, hins⟩
  | d + 1, X, Y, hX, hY, hdiff => by
      have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨z, hz, herase⟩ := hacc hY hYne
      have hcard_erase : (Y.erase z).card = Y.card - 1 := Finset.card_erase_of_mem hz
      have hdiff' : (Y.erase z).card - X.card = d + 1 := by omega
      obtain ⟨y, hy, hins⟩ :=
        augment_of_accessible_of_strong hacc hstrong d hX herase hdiff'
      exact ⟨y, Finset.sdiff_subset_sdiff (Finset.erase_subset z Y) Finset.Subset.rfl hy, hins⟩

/-- **Korte–Lovász–Schrader / Bryant–Sharpe Equivalence**: a family `ℱ` on `E` is a strong
greedoid if and only if it satisfies ground containment, `∅ ∈ ℱ`, accessibility, and strong
exchange. -/
theorem isStrongGreedoid_iff_kls_axioms [DecidableEq α] (E : Finset α) (ℱ : Set (Finset α)) :
    IsStrongGreedoid E ℱ ↔
      (∀ ⦃X : Finset α⦄, X ∈ ℱ → X ⊆ E) ∧
        ∅ ∈ ℱ ∧
        (∀ ⦃X : Finset α⦄, X ∈ ℱ → X.Nonempty → ∃ x ∈ X, X.erase x ∈ ℱ) ∧
        (∀ ⦃A B : Finset α⦄, A ∈ ℱ → B ∈ ℱ → A.card = B.card + 1 →
          ∃ a ∈ A \ B, insert a B ∈ ℱ ∧ A.erase a ∈ ℱ) := by
  constructor
  · intro hSG
    exact ⟨fun _ hX ↦ hSG.subset_ground hX, hSG.empty_mem,
      fun _ hX hne ↦ hSG.exists_erase_mem hX hne, fun _ _ ↦ hSG.strong_augment⟩
  · rintro ⟨hsub, hempty, hacc, hstrong⟩
    refine ⟨(isGreedoid_iff E ℱ).mpr ⟨hsub, hempty, ?_⟩, hstrong⟩
    intro X Y hX hY hcard
    exact augment_of_accessible_of_strong hacc hstrong (Y.card - X.card - 1) hX hY (by omega)

/-- Five-axiom characterization of strong greedoids including explicit unit-step augmentation
`#A = #B + 1 → ∃ a ∈ A \ B, insert a B ∈ ℱ` alongside accessibility and strong exchange. -/
theorem isStrongGreedoid_iff_axioms [DecidableEq α] (E : Finset α) (ℱ : Set (Finset α)) :
    IsStrongGreedoid E ℱ ↔
      (∀ ⦃X : Finset α⦄, X ∈ ℱ → X ⊆ E) ∧
        ∅ ∈ ℱ ∧
        (∀ ⦃X : Finset α⦄, X ∈ ℱ → X.Nonempty → ∃ x ∈ X, X.erase x ∈ ℱ) ∧
        (∀ ⦃A B : Finset α⦄, A ∈ ℱ → B ∈ ℱ → A.card = B.card + 1 →
          ∃ a ∈ A \ B, insert a B ∈ ℱ) ∧
        (∀ ⦃A B : Finset α⦄, A ∈ ℱ → B ∈ ℱ → A.card = B.card + 1 →
          ∃ a ∈ A \ B, insert a B ∈ ℱ ∧ A.erase a ∈ ℱ) := by
  rw [isStrongGreedoid_iff_kls_axioms]
  refine ⟨fun ⟨hsub, hempty, hacc, hstrong⟩ ↦ ?_,
    fun ⟨hsub, hempty, hacc, _, hstrong⟩ ↦ ⟨hsub, hempty, hacc, hstrong⟩⟩
  refine ⟨hsub, hempty, hacc, fun A B hA hB hcard ↦ ?_, hstrong⟩
  obtain ⟨a, ha, hins, -⟩ := hstrong hA hB hcard
  exact ⟨a, ha, hins⟩

/-- **Cardinal-Completeness Accessibility Criterion**: ground containment, `∅ ∈ ℱ`, predecessor
cardinality existence (`∀ A ∈ ℱ, A.Nonempty → ∃ B ∈ ℱ, #B + 1 = #A`), and strong exchange imply
that `(E, ℱ)` is a strong greedoid. -/
theorem isStrongGreedoid_of_forall_card_exists [DecidableEq α] {E : Finset α}
    {ℱ : Set (Finset α)} (hsub : ∀ ⦃X : Finset α⦄, X ∈ ℱ → X ⊆ E) (hempty : ∅ ∈ ℱ)
    (hpred : ∀ ⦃A : Finset α⦄, A ∈ ℱ → A.Nonempty → ∃ B ∈ ℱ, B.card + 1 = A.card)
    (hstrong : ∀ ⦃A B : Finset α⦄, A ∈ ℱ → B ∈ ℱ → A.card = B.card + 1 →
      ∃ a ∈ A \ B, insert a B ∈ ℱ ∧ A.erase a ∈ ℱ) :
    IsStrongGreedoid E ℱ := by
  refine (isStrongGreedoid_iff_kls_axioms E ℱ).mpr ⟨hsub, hempty, ?_, hstrong⟩
  intro A hA hAne
  obtain ⟨B, hB, hcard⟩ := hpred hA hAne
  obtain ⟨a, ha, -, herase⟩ := hstrong hA hB hcard.symm
  exact ⟨a, (Finset.mem_sdiff.mp ha).1, herase⟩

/-- Cardinal-completeness criterion specialized to families containing a feasible set of every
cardinality `s ≤ #E`: together with ground containment, `∅ ∈ ℱ`, and strong exchange, this
yields `IsStrongGreedoid E ℱ`. -/
theorem isStrongGreedoid_of_forall_le_card_exists [DecidableEq α] {E : Finset α}
    {ℱ : Set (Finset α)} (hsub : ∀ ⦃X : Finset α⦄, X ∈ ℱ → X ⊆ E) (hempty : ∅ ∈ ℱ)
    (hcards : ∀ s ≤ E.card, ∃ B ∈ ℱ, B.card = s)
    (hstrong : ∀ ⦃A B : Finset α⦄, A ∈ ℱ → B ∈ ℱ → A.card = B.card + 1 →
      ∃ a ∈ A \ B, insert a B ∈ ℱ ∧ A.erase a ∈ ℱ) :
    IsStrongGreedoid E ℱ := by
  refine isStrongGreedoid_of_forall_card_exists hsub hempty ?_ hstrong
  intro A hA hAne
  have hpos : 0 < A.card := Finset.card_pos.mpr hAne
  have hle : A.card ≤ E.card := Finset.card_le_card (hsub hA)
  obtain ⟨B, hB, hBcard⟩ := hcards (A.card - 1) (by omega)
  exact ⟨B, hB, by omega⟩

end Axioms

/-! ### Bridge to Mathlib `Matroid` -/

/-- Every hereditary greedoid is automatically a strong greedoid. -/
theorem isStrongGreedoid_of_isGreedoid_of_hereditary [DecidableEq α] {E : Finset α}
    {ℱ : Set (Finset α)} (hG : IsGreedoid E ℱ)
    (hhered : ∀ ⦃A B : Finset α⦄, A ⊆ B → B ∈ ℱ → A ∈ ℱ) :
    IsStrongGreedoid E ℱ :=
  ⟨hG, fun _ _ hA hB hcard ↦ by
    obtain ⟨a, ha, hins⟩ := hG.augment hB hA (by omega)
    exact ⟨a, ha, hins, hhered (Finset.erase_subset _ _) hA⟩⟩

end Greedoid

namespace Matroid

/-- The finite independent sets of a `Matroid α` whose ground set equals `(E : Set α)` form a
strong greedoid on `E`. -/
theorem isStrongGreedoid_finset_indep [DecidableEq α] (M : _root_.Matroid α)
    (E : Finset α) (hE : M.E = (E : Set α)) :
    Greedoid.IsStrongGreedoid E {S : Finset α | M.Indep (S : Set α)} :=
  Greedoid.isStrongGreedoid_of_isGreedoid_of_hereditary
    (PaperLib.Matroid.isGreedoid_finset_indep M E hE)
    (fun _ _ hAB hB ↦ hB.subset (Finset.coe_subset.mpr hAB))

/-- Specialization of `PaperLib.Matroid.isStrongGreedoid_finset_indep` to any `[M.Finite]` matroid
with ground set `M.ground_finite.toFinset`. -/
theorem isStrongGreedoid_finset_indep_of_finite [DecidableEq α] (M : _root_.Matroid α)
    [M.Finite] :
    Greedoid.IsStrongGreedoid M.ground_finite.toFinset {S : Finset α | M.Indep (S : Set α)} :=
  isStrongGreedoid_finset_indep M M.ground_finite.toFinset (by simp)

end Matroid

namespace Greedoid

section MatroidBridge

/-- A hereditary family `ℱ` on `E` is a strong greedoid if and only if `ℱ` is the collection of
finite independent sets of a finite `Matroid α` with ground set `(E : Set α)`. -/
theorem isStrongGreedoid_iff_matroid_of_hereditary [DecidableEq α] {E : Finset α}
    {ℱ : Set (Finset α)} (hhered : ∀ ⦃A B : Finset α⦄, A ⊆ B → B ∈ ℱ → A ∈ ℱ) :
    IsStrongGreedoid E ℱ ↔
      ∃ M : _root_.Matroid α, M.E = (E : Set α) ∧
        ∀ S : Finset α, S ∈ ℱ ↔ M.Indep (S : Set α) := by
  rw [← isGreedoid_iff_matroid_of_hereditary hhered]
  exact ⟨fun hSG ↦ hSG.toIsGreedoid,
    fun hG ↦ isStrongGreedoid_of_isGreedoid_of_hereditary hG hhered⟩

/-- Unconditional characterization of hereditary strong greedoids as finite matroids: a family `ℱ`
on `E` is both a strong greedoid and hereditary if and only if it is the collection of finite
independent sets of a finite `Matroid α` with ground set `(E : Set α)`. -/
theorem isStrongGreedoid_and_hereditary_iff_exists_matroid [DecidableEq α] {E : Finset α}
    {ℱ : Set (Finset α)} :
    (IsStrongGreedoid E ℱ ∧ ∀ ⦃A B : Finset α⦄, A ⊆ B → B ∈ ℱ → A ∈ ℱ) ↔
      ∃ M : _root_.Matroid α, M.E = (E : Set α) ∧
        ∀ S : Finset α, S ∈ ℱ ↔ M.Indep (S : Set α) := by
  rw [← isGreedoid_and_hereditary_iff_exists_matroid]
  exact ⟨fun ⟨hSG, hhered⟩ ↦ ⟨hSG.toIsGreedoid, hhered⟩,
    fun ⟨hG, hhered⟩ ↦ ⟨isStrongGreedoid_of_isGreedoid_of_hereditary hG hhered, hhered⟩⟩

end MatroidBridge

/-! ### Separation and Non-Vacuity Witnesses -/

section Witnesses

/-- `chainGreedoidFin2` (`{∅, {0}, {0, 1}}` on `Fin 2`) is a strong greedoid (and, by
`not_hereditary_chainGreedoidFin2`, not a matroid). Thus strong greedoids strictly generalize
finite matroids. -/
theorem isStrongGreedoid_chainGreedoidFin2 :
    IsStrongGreedoid (Finset.univ : Finset (Fin 2)) chainGreedoidFin2 := by
  refine ⟨isGreedoid_chainGreedoidFin2, ?_⟩
  intro A B hA hB hcard
  simp only [mem_chainGreedoidFin2_iff] at hA hB
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
  · simp at hcard
  · simp at hcard
  · simp at hcard
  · exact ⟨0, by decide, by simp, by simp⟩
  · simp at hcard
  · simp at hcard
  · simp at hcard
  · exact ⟨1, by decide, by simp [Finset.pair_comm], Or.inr (Or.inl (by decide))⟩
  · simp at hcard

/-- The five-set greedoid `{∅, {0}, {1}, {0, 1}, {0, 2}}` on `Fin 3`, witnessing a genuine finite
greedoid that fails strong exchange (at `A = {0, 2}` and `B = {1}`). -/
@[expose]
def nonStrongGreedoidFin3 : Set (Finset (Fin 3)) :=
  {∅, ({0} : Finset (Fin 3)), ({1} : Finset (Fin 3)),
    ({0, 1} : Finset (Fin 3)), ({0, 2} : Finset (Fin 3))}

/-- Definitional equality for `PaperLib.Greedoid.nonStrongGreedoidFin3`. -/
theorem nonStrongGreedoidFin3_def :
    nonStrongGreedoidFin3 =
      {∅, ({0} : Finset (Fin 3)), ({1} : Finset (Fin 3)),
        ({0, 1} : Finset (Fin 3)), ({0, 2} : Finset (Fin 3))} :=
  rfl

/-- Membership characterization for `PaperLib.Greedoid.nonStrongGreedoidFin3`. -/
@[simp, grind =]
theorem mem_nonStrongGreedoidFin3_iff (X : Finset (Fin 3)) :
    X ∈ nonStrongGreedoidFin3 ↔
      X = ∅ ∨ X = {0} ∨ X = {1} ∨ X = {0, 1} ∨ X = {0, 2} :=
  Iff.rfl

/-- `nonStrongGreedoidFin3` is a greedoid on `Finset.univ : Finset (Fin 3)`. -/
theorem isGreedoid_nonStrongGreedoidFin3 :
    IsGreedoid (Finset.univ : Finset (Fin 3)) nonStrongGreedoidFin3 := by
  refine (isGreedoid_iff _ _).mpr ⟨fun X _ ↦ Finset.subset_univ X, Or.inl rfl, ?_⟩
  intro X Y hX hY hcard
  simp only [mem_nonStrongGreedoidFin3_iff] at hX hY
  rcases hX with rfl | rfl | rfl | rfl | rfl <;>
    rcases hY with rfl | rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; revert hcard; decide)
    | exact ⟨0, by decide, by simp [Finset.pair_comm]⟩
    | exact ⟨1, by decide, by simp [Finset.pair_comm]⟩
    | exact ⟨2, by decide, by simp [Finset.pair_comm]⟩

/-- `nonStrongGreedoidFin3` is not a strong greedoid on `Finset.univ : Finset (Fin 3)`: strong
exchange fails at `A = {0, 2}` and `B = {1}`. Thus greedoids strictly generalize strong
greedoids. -/
theorem not_isStrongGreedoid_nonStrongGreedoidFin3 :
    ¬ IsStrongGreedoid (Finset.univ : Finset (Fin 3)) nonStrongGreedoidFin3 := by
  intro hSG
  have hA : ({0, 2} : Finset (Fin 3)) ∈ nonStrongGreedoidFin3 := by simp
  have hB : ({1} : Finset (Fin 3)) ∈ nonStrongGreedoidFin3 := by simp
  have hcard : ({0, 2} : Finset (Fin 3)).card = ({1} : Finset (Fin 3)).card + 1 := by decide
  obtain ⟨a, ha, hins, herase⟩ := hSG.strong_augment hA hB hcard
  have ha_mem : a ∈ ({0, 2} : Finset (Fin 3)) := (Finset.mem_sdiff.mp ha).1
  rcases Finset.mem_insert.mp ha_mem with rfl | ha2
  · simp only [mem_nonStrongGreedoidFin3_iff] at herase
    rcases herase with h | h | h | h | h <;> exact absurd h (by decide)
  · rw [Finset.mem_singleton] at ha2
    subst ha2
    simp only [mem_nonStrongGreedoidFin3_iff] at hins
    rcases hins with h | h | h | h | h <;> exact absurd h (by decide)

/-- `nonGreedoidFin2` (`{∅, {0, 1}}` on `Fin 2`) is not a strong greedoid on
`Finset.univ : Finset (Fin 2)`. -/
theorem not_isStrongGreedoid_nonGreedoidFin2 :
    ¬ IsStrongGreedoid (Finset.univ : Finset (Fin 2)) nonGreedoidFin2 :=
  fun hSG ↦ not_isGreedoid_nonGreedoidFin2 hSG.toIsGreedoid

/-- `nonGreedoidFin2` vacuously satisfies the strong exchange condition because all its members
have cardinality `0` or `2`. -/
theorem vacuous_strong_exchange_nonGreedoidFin2 :
    ∀ ⦃A B : Finset (Fin 2)⦄, A ∈ nonGreedoidFin2 → B ∈ nonGreedoidFin2 →
      A.card = B.card + 1 →
      ∃ a ∈ A \ B, insert a B ∈ nonGreedoidFin2 ∧ A.erase a ∈ nonGreedoidFin2 := by
  intro A B hA hB hcard
  simp only [mem_nonGreedoidFin2_iff] at hA hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
    exact absurd hcard (by decide)

/-- `nonGreedoidFin2` fails accessibility: `{0, 1} ∈ nonGreedoidFin2` is nonempty, yet erasing
either element leaves `nonGreedoidFin2`. Together with `vacuous_strong_exchange_nonGreedoidFin2`,
this shows accessibility cannot be dropped from `isStrongGreedoid_iff_kls_axioms`. -/
theorem not_accessible_nonGreedoidFin2 :
    ¬ ∀ ⦃X : Finset (Fin 2)⦄, X ∈ nonGreedoidFin2 → X.Nonempty →
      ∃ x ∈ X, X.erase x ∈ nonGreedoidFin2 := by
  intro hacc
  obtain ⟨x, hx, herase⟩ := hacc (Or.inr rfl) (by decide)
  rcases Finset.mem_insert.mp hx with rfl | hx1
  · simp only [mem_nonGreedoidFin2_iff] at herase
    rcases herase with h | h <;> exact absurd h (by decide)
  · rw [Finset.mem_singleton] at hx1
    subst hx1
    simp only [mem_nonGreedoidFin2_iff] at herase
    rcases herase with h | h <;> exact absurd h (by decide)

end Witnesses

end Greedoid

end PaperLib
