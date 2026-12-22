module

public import PaperLib.Combinatorics.InfiniteMatroid.CountableIntersection
public import PaperLib.Combinatorics.InfiniteMatroid.WaveReduction

/-!
# Matroidal Hall's Condition and the Aharoni–Ziv Conjecture

This module develops the matroidal Hall's condition (`Matroid.HasMatroidalHallCondition`) and
the open Aharoni–Ziv conjecture (`Matroid.AharoniZivHallConjectureFor`) for finitary matroids,
together with their equivalence to Aharoni's wave condition and Nash-Williams' finitary matroid
intersection conjecture:

1. **Matroidal Hall's condition**: `M.HasMatroidalHallCondition N` asserts that `M.E = N.E` and
   that for every `X ⊆ M.E`, if `M ↾ X` admits a base independent in `N.contractTo X`, then
   `N.contractTo X` admits an `(M ↾ X)`-independent base. We establish its identity with
   `Matroid.HasWaveCondition`, duality, minor hereditariness under `＼ X` and `／ X`, and
   positive/negative witnesses on `[Nontrivial α]` and `ℕ`.
2. **Aharoni–Ziv conjecture**: `Matroid.AharoniZivHallConjectureFor α` states that every pair of
   finitary matroids `M, N : Matroid α` satisfying `M.HasMatroidalHallCondition N` admits an
   `M`-independent base of `N`. We prove equivalence with the obstruction form of Aharoni–Ziv
   (Conjecture 3.3), equivalence with `Matroid.NashWilliamsFinitaryIntersectionConjectureFor α`,
   ground-equivalence invariance, and unconditional validity on countable and finite carriers in
   standard Lean axioms.

## Main declarations

- `Matroid.HasMatroidalHallCondition`, `Matroid.hasMatroidalHallCondition_iff_hasWaveCondition`,
  `Matroid.HasWaveCondition.delete_contract`, `Matroid.HasMatroidalHallCondition.delete_contract`,
  `Matroid.hasMatroidalHallCondition_dual_iff`: matroidal Hall's condition, wave equivalence,
  contraction–deletion hereditariness, and matroid duality.
- `Matroid.AharoniZivHallConjectureFor`, `Matroid.aharoniZivHallConjectureFor_iff`,
  `Matroid.aharoniZivHallConjectureFor_iff_not_exists_isBase_iff`,
  `Matroid.aharoniZivHallConjectureFor_iff_nashWilliamsFinitaryIntersectionConjectureFor`,
  `Matroid.aharoniZivHallConjectureFor_congr`, `Matroid.aharoniZivHallConjectureFor_of_countable`,
  `Matroid.aharoniZivHallConjectureFor_of_finite`: the Aharoni–Ziv conjecture predicate,
  equivalence with Nash-Williams' finitary matroid intersection conjecture, and unconditional
  verification on countable and finite carriers.

## References

* Attila Joó, *Finite matchability under the matroidal Hall's condition*, arXiv:2305.12803
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Matroid

universe u v

/-! ### 1. Matroidal Hall's Condition -/

section HallCondition

variable {α : Type u} {M N : Matroid α} {X : Set α}

/-- The *matroidal Hall's condition* `HasMatroidalHallCondition M N`: `M` and `N` share the same
ground set `M.E = N.E`, and for every `X ⊆ M.E`, whenever `M ↾ X` admits a base independent in
`N.contractTo X`, the contraction `N.contractTo X` admits a base independent in `M ↾ X`. -/
def HasMatroidalHallCondition (M N : Matroid α) : Prop :=
  M.E = N.E ∧
    ∀ X ⊆ M.E,
      (∃ B, (M ↾ X).IsBase B ∧ (N.contractTo X).Indep B) →
        ∃ B, (N.contractTo X).IsBase B ∧ (M ↾ X).Indep B

/-- Definitional expansion of `Matroid.HasMatroidalHallCondition`. -/
lemma hasMatroidalHallCondition_def (M N : Matroid α) :
    M.HasMatroidalHallCondition N ↔
      M.E = N.E ∧
        ∀ X ⊆ M.E,
          (∃ B, (M ↾ X).IsBase B ∧ (N.contractTo X).Indep B) →
            ∃ B, (N.contractTo X).IsBase B ∧ (M ↾ X).Indep B :=
  Iff.rfl

/-- `M.HasMatroidalHallCondition N` implies `M.E = N.E`. -/
lemma HasMatroidalHallCondition.ground_eq (h : M.HasMatroidalHallCondition N) : M.E = N.E := h.1

/-- Equivalence between `Matroid.HasMatroidalHallCondition` and `Matroid.HasWaveCondition`. -/
@[simp, grind =]
theorem hasMatroidalHallCondition_iff_hasWaveCondition :
    M.HasMatroidalHallCondition N ↔ M.HasWaveCondition N := by
  rw [hasMatroidalHallCondition_def, hasWaveCondition_def]
  refine and_congr_right fun hE ↦ ⟨fun h W hW ↦ ?_, fun h X hXM hwave ↦ ?_⟩
  · exact h W hW.subset_ground_left hW.exists_isBase_indep
  · exact h ⟨hXM, hE ▸ hXM, hwave⟩

/-- If `M.E = N.E` and `N` admits an `M`-independent base, then `M.HasMatroidalHallCondition N`
holds. -/
theorem HasMatroidalHallCondition.of_exists_isBase_indep (hE : M.E = N.E)
    (h : ∃ B, N.IsBase B ∧ M.Indep B) : M.HasMatroidalHallCondition N :=
  hasMatroidalHallCondition_iff_hasWaveCondition.mpr
    (hasWaveCondition_of_exists_isBase_indep hE h)

/-- Every matroid satisfies `HasMatroidalHallCondition` with itself. -/
lemma hasMatroidalHallCondition_refl (M : Matroid α) : M.HasMatroidalHallCondition M :=
  hasMatroidalHallCondition_iff_hasWaveCondition.mpr (hasWaveCondition_refl M)

/-- `emptyOn α` satisfies `HasMatroidalHallCondition` with itself. -/
@[grind .]
lemma hasMatroidalHallCondition_emptyOn (α : Type u) :
    (emptyOn α).HasMatroidalHallCondition (emptyOn α) :=
  hasMatroidalHallCondition_iff_hasWaveCondition.mpr (hasWaveCondition_emptyOn α)

/-- Matroid duality reverses `Matroid.HasMatroidalHallCondition`:
`M✶.HasMatroidalHallCondition N✶ ↔ N.HasMatroidalHallCondition M`. -/
@[grind =]
theorem hasMatroidalHallCondition_dual_iff :
    M✶.HasMatroidalHallCondition N✶ ↔ N.HasMatroidalHallCondition M := by
  rw [hasMatroidalHallCondition_iff_hasWaveCondition,
    hasMatroidalHallCondition_iff_hasWaveCondition, hasWaveCondition_dual_iff]

/-- Hereditariness of `Matroid.HasWaveCondition`: if `M.HasWaveCondition N` holds, then
`(M ＼ X).HasWaveCondition (N ／ X)` holds for every `X : Set α`. -/
theorem HasWaveCondition.delete_contract (h : M.HasWaveCondition N) (X : Set α) :
    (M ＼ X).HasWaveCondition (N ／ X) := by
  have hE : (M ＼ X).E = (N ／ X).E := by rw [delete_ground, contract_ground, h.ground_eq]
  refine ⟨hE, fun W hW ↦ ?_⟩
  have hWM_sdiff : W ⊆ M.E \ X := by simpa [delete_ground] using hW.subset_ground_left
  have hWN_sdiff : W ⊆ N.E \ X := by simpa [contract_ground] using hW.subset_ground_right
  have hres : (M ＼ X) ↾ W = M ↾ W := by
    rw [delete_eq_restrict, M.restrict_restrict_eq hWM_sdiff]
  have hcon : (N ／ X).contractTo W = N.contractTo W := contract_contractTo_of_subset hWN_sdiff
  have hW_MN : M.IsWave N W := by
    refine ⟨hWM_sdiff.trans sdiff_subset, hWN_sdiff.trans sdiff_subset, ?_⟩
    obtain ⟨B, hBM, hBN⟩ := hW.exists_isBase_indep
    rw [hres] at hBM
    rw [hcon] at hBN
    exact ⟨B, hBM, hBN⟩
  obtain ⟨B, hBN, hBM⟩ := h.exists_isBase_indep hW_MN
  rw [← hcon] at hBN
  rw [← hres] at hBM
  exact ⟨B, hBN, hBM⟩

/-- Hereditariness of `Matroid.HasMatroidalHallCondition`: if `M.HasMatroidalHallCondition N` holds,
then `(M ＼ X).HasMatroidalHallCondition (N ／ X)` holds for every `X : Set α`. -/
theorem HasMatroidalHallCondition.delete_contract (h : M.HasMatroidalHallCondition N) (X : Set α) :
    (M ＼ X).HasMatroidalHallCondition (N ／ X) :=
  hasMatroidalHallCondition_iff_hasWaveCondition.mpr
    ((hasMatroidalHallCondition_iff_hasWaveCondition.mp h).delete_contract X)

end HallCondition

/-! ### 2. The Aharoni–Ziv Conjecture and Equivalences -/

section AharoniZivConjecture

variable {α : Type u} {β : Type v}

/-- **Aharoni–Ziv conjecture** (1998, Conjecture 3.3) on ground carrier `α`: every pair of
finitary matroids `M, N : Matroid α` satisfying `M.HasMatroidalHallCondition N` admits an
`M`-independent base of `N`. -/
def AharoniZivHallConjectureFor (α : Type u) : Prop :=
  ∀ ⦃M N : Matroid α⦄ [M.Finitary] [N.Finitary],
    M.HasMatroidalHallCondition N → ∃ B, N.IsBase B ∧ M.Indep B

/-- Explicit propositional definition of `Matroid.AharoniZivHallConjectureFor`. -/
lemma aharoniZivHallConjectureFor_def (α : Type u) :
    AharoniZivHallConjectureFor α =
      ∀ ⦃M N : Matroid α⦄ [M.Finitary] [N.Finitary],
        M.HasMatroidalHallCondition N → ∃ B, N.IsBase B ∧ M.Indep B :=
  rfl

/-- Logical characterization of `Matroid.AharoniZivHallConjectureFor`. -/
@[grind =]
lemma aharoniZivHallConjectureFor_iff (α : Type u) :
    AharoniZivHallConjectureFor α ↔
      ∀ ⦃M N : Matroid α⦄ [M.Finitary] [N.Finitary],
        M.HasMatroidalHallCondition N → ∃ B, N.IsBase B ∧ M.Indep B :=
  Iff.rfl

/-- Equivalent wave-condition formulation of `Matroid.AharoniZivHallConjectureFor`. -/
theorem aharoniZivHallConjectureFor_iff_hasWaveCondition :
    AharoniZivHallConjectureFor α ↔
      ∀ ⦃M N : Matroid α⦄ [M.Finitary] [N.Finitary],
        M.HasWaveCondition N → ∃ B, N.IsBase B ∧ M.Indep B := by
  simp only [aharoniZivHallConjectureFor_iff, hasMatroidalHallCondition_iff_hasWaveCondition]

/-- Equivalence between `Matroid.AharoniZivHallConjectureFor` and the bi-implicational obstruction
formulation of Aharoni and Ziv (Conjecture 3.3). -/
theorem aharoniZivHallConjectureFor_iff_not_exists_isBase_iff :
    AharoniZivHallConjectureFor α ↔
      ∀ ⦃M N : Matroid α⦄ [M.Finitary] [N.Finitary], M.E = N.E →
        ((¬ ∃ B, N.IsBase B ∧ M.Indep B) ↔
          ∃ X ⊆ M.E,
            (∃ B, (M ↾ X).IsBase B ∧ (N.contractTo X).Indep B) ∧
              ¬ ∃ B, (N.contractTo X).IsBase B ∧ (M ↾ X).Indep B) := by
  rw [aharoniZivHallConjectureFor_iff]
  refine ⟨fun h M N _ _ hE ↦ ?_, fun h M N _ _ hHall ↦ ?_⟩
  · refine ⟨fun hno ↦ ?_, fun ⟨X, hXM, hwave, hnoX⟩ hex ↦ ?_⟩
    · by_contra! hhall
      exact hno (h ⟨hE, hhall⟩)
    · have hHall : M.HasMatroidalHallCondition N :=
        HasMatroidalHallCondition.of_exists_isBase_indep hE hex
      exact hnoX (hHall.2 X hXM hwave)
  · by_contra hno
    obtain ⟨X, hXM, hwave, hnoX⟩ := (h hHall.ground_eq).mp hno
    exact hnoX (hHall.2 X hXM hwave)

/-- Equivalence between `Matroid.AharoniZivHallConjectureFor` and
`Matroid.NashWilliamsFinitaryIntersectionConjectureFor` on every carrier `α`. -/
theorem aharoniZivHallConjectureFor_iff_nashWilliamsFinitaryIntersectionConjectureFor :
    AharoniZivHallConjectureFor α ↔ NashWilliamsFinitaryIntersectionConjectureFor α := by
  rw [aharoniZivHallConjectureFor_iff_hasWaveCondition,
    nashWilliamsFinitaryIntersectionConjectureFor_iff]
  have hP : ∀ ⦃M : Matroid α⦄ (C : Set α), M.Finitary → (M ／ C).Finitary :=
    fun M C _ ↦ inferInstance
  have hQ : ∀ ⦃N : Matroid α⦄ (D : Set α), N.Finitary → (N ＼ D).Finitary :=
    fun N D _ ↦ inferInstance
  have heq := forall_hasIntersectionProperty_iff_forall_exists_isBase_indep (α := α) hP hQ
  exact ⟨fun h M N hMF hNF hE ↦ heq.mpr (fun _ _ _ _ hcond ↦ h hcond) hMF hNF hE,
    fun h M N _ _ hcond ↦ heq.mp (fun _ _ hMF hNF hE ↦ h hE) inferInstance inferInstance hcond⟩

/-- Equivalence invariance of `Matroid.AharoniZivHallConjectureFor` along `α ≃ β`. -/
theorem aharoniZivHallConjectureFor_congr (f : α ≃ β) :
    AharoniZivHallConjectureFor α ↔ AharoniZivHallConjectureFor β := by
  rw [aharoniZivHallConjectureFor_iff_nashWilliamsFinitaryIntersectionConjectureFor,
    aharoniZivHallConjectureFor_iff_nashWilliamsFinitaryIntersectionConjectureFor]
  exact nashWilliamsFinitaryIntersectionConjectureFor_congr f

/-- Unconditional verification of `Matroid.AharoniZivHallConjectureFor` on every countable
carrier. -/
theorem aharoniZivHallConjectureFor_of_countable [Countable α] :
    AharoniZivHallConjectureFor α :=
  aharoniZivHallConjectureFor_iff_nashWilliamsFinitaryIntersectionConjectureFor.mpr
    nashWilliamsFinitaryIntersectionConjectureFor_of_countable

/-- Unconditional verification of `Matroid.AharoniZivHallConjectureFor` on every finite carrier. -/
theorem aharoniZivHallConjectureFor_of_finite [Finite α] :
    AharoniZivHallConjectureFor α :=
  aharoniZivHallConjectureFor_iff_nashWilliamsFinitaryIntersectionConjectureFor.mpr
    nashWilliamsFinitaryIntersectionConjectureFor_of_finite

end AharoniZivConjecture

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on any nontrivial carrier `α`: there exist distinct finitary matroids `M ≠ N`
on a nonempty common ground set satisfying `M.HasMatroidalHallCondition N`. -/
theorem exists_hasMatroidalHallCondition_nonempty (α : Type u) [Nontrivial α] :
    ∃ M N : Matroid α,
      M.Finitary ∧ N.Finitary ∧ M.E.Nonempty ∧ M ≠ N ∧ M.HasMatroidalHallCondition N := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  let M : Matroid α := freeOn E
  let N : Matroid α := unifOn E 1
  have h2 : E.encard = ((2 : ℕ) : ℕ∞) := by simpa [E] using encard_pair hab
  have hne : M ≠ N := by
    intro heq
    have hEind : M.Indep E := freeOn_indep Subset.rfl
    rw [heq, unifOn_indep_iff, h2] at hEind
    exact absurd (Nat.cast_le (α := ℕ∞).mp hEind.2) (by decide)
  have haE : ({a} : Set α) ⊆ E := singleton_subset_iff.mpr (mem_insert a {b})
  have h1E : ((1 : ℕ) : ℕ∞) ≤ E.encard := h2 ▸ Nat.cast_le.mpr (by decide)
  have hBaseN : N.IsBase {a} := (unifOn_isBase_iff_of_le h1E).mpr ⟨haE, encard_singleton a⟩
  exact ⟨M, N, inferInstance, inferInstance, ⟨a, mem_insert a {b}⟩, hne,
    HasMatroidalHallCondition.of_exists_isBase_indep rfl ⟨{a}, hBaseN, freeOn_indep haE⟩⟩

/-- Negative witness on any nontrivial carrier `α`: there exist finitary matroids `M, N` on a
nonempty common ground set failing `M.HasMatroidalHallCondition N` (with witness `X = M.E`). -/
theorem exists_ground_eq_not_hasMatroidalHallCondition (α : Type u) [Nontrivial α] :
    ∃ M N : Matroid α,
      M.Finitary ∧ N.Finitary ∧ M.E.Nonempty ∧ M.E = N.E ∧ ¬ M.HasMatroidalHallCondition N := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  let M : Matroid α := unifOn E 1
  let N : Matroid α := freeOn E
  have h2 : E.encard = ((2 : ℕ) : ℕ∞) := by simpa [E] using encard_pair hab
  refine ⟨M, N, inferInstance, inferInstance, ⟨a, mem_insert a {b}⟩, rfl, fun hHall ↦ ?_⟩
  have h1E : ((1 : ℕ) : ℕ∞) ≤ E.encard := h2 ▸ Nat.cast_le.mpr (by decide)
  have haE : ({a} : Set α) ⊆ E := singleton_subset_iff.mpr (mem_insert a {b})
  have hBaseM : (M ↾ E).IsBase {a} := by
    change ((unifOn E 1) ↾ (unifOn E 1).E).IsBase {a}
    rw [restrict_ground_eq_self]
    exact (unifOn_isBase_iff_of_le h1E).mpr ⟨haE, encard_singleton a⟩
  have hIndN : (N.contractTo E).Indep {a} := by
    change ((freeOn E).contractTo (freeOn E).E).Indep {a}
    rw [contractTo_ground_self]
    exact freeOn_indep haE
  obtain ⟨B, hBN, hBM⟩ := hHall.2 E (by simp [M]) ⟨{a}, hBaseM, hIndN⟩
  have hBE : B = E := by
    change ((freeOn E).contractTo (freeOn E).E).IsBase B at hBN
    rw [contractTo_ground_self, freeOn_isBase_iff] at hBN
    exact hBN
  rw [hBE, restrict_indep_iff, unifOn_indep_iff, h2] at hBM
  exact absurd (Nat.cast_le (α := ℕ∞).mp hBM.1.2) (by decide)

/-- Intended-domain infinite finitary witness on `ℕ`: `unifOn Set.univ 1` satisfies
`Matroid.HasMatroidalHallCondition` with itself and is finitary. -/
theorem hasMatroidalHallCondition_unifOn_univ_nat_one :
    (unifOn (univ : Set ℕ) 1).Finitary ∧
      (unifOn (univ : Set ℕ) 1).HasMatroidalHallCondition (unifOn (univ : Set ℕ) 1) :=
  ⟨inferInstance, hasMatroidalHallCondition_refl _⟩

end Witnesses

end Matroid
