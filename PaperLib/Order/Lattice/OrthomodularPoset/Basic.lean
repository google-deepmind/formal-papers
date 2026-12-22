module

public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Order.UpperLower.CompactPoset

/-!
# Orthomodular Posets, Extremal Cones, and Subset Quasiorders

This module develops minimal and maximal elements of subsets of a partial order, the four subset
comparison relations used in Chajda--L\"anger operator residuation (strong subset order
`PaperLib.Order.SetStrongLe`, cofinal quasiorder `IsCofinalFor`, coinitial quasiorder
`IsCoinitialFor`, and existential compatibility `PaperLib.Order.SetWeakLe`, together with
`PaperLib.Order.CofinalEquiv` and `PaperLib.Order.CoinitialEquiv`), element-subset partial binary
joins and meets (`PaperLib.Order.elemSupSet`, `PaperLib.Order.setSupElem`,
`PaperLib.Order.elemInfSet`, `PaperLib.Order.setInfElem`), and the axiomatic theory of
orthoposets (`PaperLib.Orthoposet`) and orthomodular posets (`PaperLib.OrthomodularPoset`).

## Main declarations

- `PaperLib.Order.minimalElements`, `PaperLib.Order.minimalElements_subset`,
  `PaperLib.Order.maximalElements_subset`, `PaperLib.Order.isAntichain_minimalElements`,
  `PaperLib.Order.mem_minimalElements_iff_minimal`: minimal elements of subsets in a partial order,
  order-dual bridges with `Order.maximalElements`, chain-condition and finiteness existence
  (`PaperLib.Order.exists_mem_minimalElements_le_of_wellFoundedLT`,
  `PaperLib.Order.exists_mem_minimalElements_le_of_finite`,
  `PaperLib.Order.minimalElements_nonempty_of_finite`), and evaluations on empty sets, singletons,
  and unique bounds.
- `PaperLib.Order.SetStrongLe`, `PaperLib.Order.SetWeakLe`, `PaperLib.Order.CofinalEquiv`,
  `PaperLib.Order.CoinitialEquiv`: subset comparison relations, quasiorder/equivalence laws,
  singleton/empty normal forms, and well-founded extremal dominance
  (`PaperLib.Order.isCofinalFor_maximalElements_of_subset`,
  `PaperLib.Order.isCoinitialFor_minimalElements_of_subset`).
- `PaperLib.Order.elemSupSet`, `PaperLib.Order.setSupElem`, `PaperLib.Order.elemInfSet`,
  `PaperLib.Order.setInfElem`: element-subset partial joins and meets with empty, singleton, and
  indexed-union distributivity laws.
- `PaperLib.Orthoposet`, `PaperLib.OrthomodularPoset`, `PaperLib.Ortholattice.toOrthoposet`,
  `PaperLib.ComplOrthomodularLattice.toOrthomodularPoset`: bounded posets with order-reversing
  involutive complementation, orthogonality (`PaperLib.Orthoposet.Orthogonal`), De Morgan
  cone/extremal laws, equivalence of dual orthomodular laws
  (`PaperLib.Orthoposet.orthomodular_iff_dual`), sharpness witnesses on `BenzeneO6`
  (`PaperLib.Orthoposet.not_orthomodular_benzeneO6`,
  `PaperLib.Orthoposet.not_orthomodularPoset_benzeneO6`), orthogonal meets, and setwise
  orthomodular decompositions
  (`PaperLib.OrthomodularPoset.elemSupSet_setInfElem_compl_eq_of_setStrongLe`,
  `PaperLib.OrthomodularPoset.elemInfSet_setSupElem_compl_eq_of_setStrongLe`).

## References

* Ivan Chajda, Helmut Länger, *Tense logic based on finite orthomodular posets*,
  arXiv:2208.09946 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Order

open _root_.Order (maximalElements mem_maximalElements_iff
  exists_le_mem_maximalElements_of_wellFoundedGT)

section MinimalElements

variable {P : Type*} [PartialOrder P]

/-- The set of minimal elements of a subset `s : Set P` of a partial order `P`. -/
@[expose] def minimalElements (s : Set P) : Set P :=
  {q ∈ s | ∀ q' ∈ s, q' ≤ q → q' = q}

/-- Definitional unfolding of `PaperLib.Order.minimalElements`. -/
theorem minimalElements_def (s : Set P) :
    minimalElements s = {q ∈ s | ∀ q' ∈ s, q' ≤ q → q' = q} :=
  rfl

@[grind =]
lemma mem_minimalElements_iff {s : Set P} {q : P} :
    q ∈ minimalElements s ↔ q ∈ s ∧ ∀ q' ∈ s, q' ≤ q → q' = q :=
  Iff.rfl

/-- Every minimal element of `s` belongs to `s`. -/
theorem minimalElements_subset (s : Set P) : minimalElements s ⊆ s :=
  fun _ h ↦ h.1

/-- Every maximal element of `s` belongs to `s`. -/
theorem maximalElements_subset (s : Set P) : maximalElements s ⊆ s :=
  fun _ h ↦ h.1

/-- The set of minimal elements of any subset `s : Set P` is an antichain. -/
theorem isAntichain_minimalElements (s : Set P) :
    IsAntichain (· ≤ ·) (minimalElements s) :=
  fun _ ha _ hb hne hle ↦ hne (hb.2 _ ha.1 hle)

/-- Membership in `Order.minimalElements s` coincides with Mathlib's `Minimal (· ∈ s)`. -/
theorem mem_minimalElements_iff_minimal {s : Set P} {q : P} :
    q ∈ minimalElements s ↔ Minimal (· ∈ s) q :=
  ⟨fun ⟨hq, hmin⟩ ↦ ⟨hq, fun _ hq' hle ↦ (hmin _ hq' hle).ge⟩,
    fun ⟨hq, hmin⟩ ↦ ⟨hq, fun _ hq' hle ↦ le_antisymm hle (hmin hq' hle)⟩⟩

/-- Minimal elements in `Pᵒᵈ` correspond to maximal elements in `P`. -/
theorem minimalElements_preimage_ofDual (s : Set P) :
    minimalElements (OrderDual.ofDual ⁻¹' s) = OrderDual.ofDual ⁻¹' maximalElements s := by
  ext q
  simp only [Set.mem_preimage, mem_minimalElements_iff, mem_maximalElements_iff,
    OrderDual.forall]
  rfl

/-- Maximal elements in `Pᵒᵈ` correspond to minimal elements in `P`. -/
theorem maximalElements_preimage_ofDual (s : Set P) :
    maximalElements (OrderDual.ofDual ⁻¹' s) = OrderDual.ofDual ⁻¹' minimalElements s := by
  ext q
  simp only [Set.mem_preimage, mem_maximalElements_iff, mem_minimalElements_iff,
    OrderDual.forall]
  rfl

/-- Elementwise dual equivalence between `minimalElements` in `Pᵒᵈ` and `maximalElements` in `P`. -/
theorem mem_minimalElements_ofDual_iff {s : Set P} {q : Pᵒᵈ} :
    q ∈ minimalElements (OrderDual.ofDual ⁻¹' s) ↔ OrderDual.ofDual q ∈ maximalElements s := by
  rw [minimalElements_preimage_ofDual, Set.mem_preimage]

/-- Elementwise dual equivalence between `maximalElements` in `Pᵒᵈ` and `minimalElements` in `P`. -/
theorem mem_maximalElements_ofDual_iff {s : Set P} {q : Pᵒᵈ} :
    q ∈ maximalElements (OrderDual.ofDual ⁻¹' s) ↔ OrderDual.ofDual q ∈ minimalElements s := by
  rw [maximalElements_preimage_ofDual, Set.mem_preimage]

/-- Under `[WellFoundedLT P]`, every element of `s` lies above a minimal element of `s`. -/
theorem exists_mem_minimalElements_le_of_wellFoundedLT [WellFoundedLT P]
    {s : Set P} {x : P} (hx : x ∈ s) :
    ∃ m ∈ minimalElements s, m ≤ x := by
  obtain ⟨m, hm, hmin⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ s) x hx
  exact ⟨m, mem_minimalElements_iff_minimal.mpr hmin, hm⟩

/-- On any finite subset `s : Set P`, every element lies above a minimal element of `s`. -/
theorem exists_mem_minimalElements_le_of_finite {s : Set P} (hs : s.Finite)
    {x : P} (hx : x ∈ s) :
    ∃ m ∈ minimalElements s, m ≤ x := by
  have : Finite s := hs.to_subtype
  obtain ⟨⟨m, hm⟩, hle, hmin⟩ :=
    exists_minimal_le_of_wellFoundedLT (fun _ : s ↦ True) ⟨x, hx⟩ trivial
  refine ⟨m, ⟨hm, fun q' hq' hq'm ↦ ?_⟩, hle⟩
  have hle' : (⟨q', hq'⟩ : s) ≤ ⟨m, hm⟩ := hq'm
  exact congrArg Subtype.val (le_antisymm hle' (hmin.2 trivial hle'))

/-- Every nonempty finite subset of a partial order possesses at least one minimal element. -/
theorem minimalElements_nonempty_of_finite {s : Set P} (hs : s.Finite) (hne : s.Nonempty) :
    (minimalElements s).Nonempty :=
  let ⟨_, hx⟩ := hne
  let ⟨m, hm, _⟩ := exists_mem_minimalElements_le_of_finite hs hx
  ⟨m, hm⟩

@[simp, grind =]
theorem minimalElements_singleton (a : P) : minimalElements ({a} : Set P) = {a} := by
  ext q
  simp only [mem_minimalElements_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hq, _⟩ ↦ hq, fun hq ↦ ⟨hq, fun _ hq' _ ↦ hq'.trans hq.symm⟩⟩

@[simp, grind =]
theorem maximalElements_singleton (a : P) : maximalElements ({a} : Set P) = {a} := by
  ext q
  simp only [mem_maximalElements_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hq, _⟩ ↦ hq, fun hq ↦ ⟨hq, fun _ hq' _ ↦ hq'.trans hq.symm⟩⟩

@[simp, grind =]
theorem minimalElements_empty : minimalElements (∅ : Set P) = ∅ := by
  ext q; simp [mem_minimalElements_iff]

@[simp, grind =]
theorem maximalElements_empty : maximalElements (∅ : Set P) = ∅ := by ext q; simp

/-- Whenever `s` has a least upper bound `a`, the minimal elements of `upperBounds s` are `{a}`. -/
theorem minimalElements_upperBounds_eq_singleton_of_isLUB {s : Set P} {a : P}
    (h : IsLUB s a) :
    minimalElements (upperBounds s) = {a} := by
  ext u
  simp only [mem_minimalElements_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hu, hmin⟩ ↦ (hmin a h.1 (h.2 hu)).symm, fun hu ↦ ?_⟩
  subst hu
  exact ⟨h.1, fun q hq hqa ↦ le_antisymm hqa (h.2 hq)⟩

/-- Whenever `s` has a greatest lower bound `a`, the maximal elements of `lowerBounds s` are
`{a}`. -/
theorem maximalElements_lowerBounds_eq_singleton_of_isGLB {s : Set P} {a : P}
    (h : IsGLB s a) :
    maximalElements (lowerBounds s) = {a} := by
  ext u
  simp only [mem_maximalElements_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hu, hmax⟩ ↦ (hmax a h.1 (h.2 hu)).symm, fun hu ↦ ?_⟩
  subst hu
  exact ⟨h.1, fun q hq haq ↦ le_antisymm (h.2 hq) haq⟩

/-- The minimal upper bounds of `{a}` form the singleton `{a}`. -/
theorem minimalElements_upperBounds_singleton (a : P) :
    minimalElements (upperBounds ({a} : Set P)) = {a} :=
  minimalElements_upperBounds_eq_singleton_of_isLUB isLUB_singleton

/-- The maximal lower bounds of `{a}` form the singleton `{a}`. -/
theorem maximalElements_lowerBounds_singleton (a : P) :
    maximalElements (lowerBounds ({a} : Set P)) = {a} :=
  maximalElements_lowerBounds_eq_singleton_of_isGLB isGLB_singleton

/-- In a poset with bottom element, the minimal elements of `upperBounds ∅` are `{⊥}`. -/
theorem minimalElements_upperBounds_empty [OrderBot P] :
    minimalElements (upperBounds (∅ : Set P)) = {⊥} :=
  minimalElements_upperBounds_eq_singleton_of_isLUB isLUB_empty

/-- In a poset with top element, the maximal elements of `lowerBounds ∅` are `{⊤}`. -/
theorem maximalElements_lowerBounds_empty [OrderTop P] :
    maximalElements (lowerBounds (∅ : Set P)) = {⊤} :=
  maximalElements_lowerBounds_eq_singleton_of_isGLB isGLB_empty

end MinimalElements

section SetComparison

section LE

variable {P : Type*} [LE P] {B C : Set P} {a b : P}

/-- Strong subset comparison `B ≤ C`: every element of `B` is below every element of `C`. -/
@[expose] def SetStrongLe (B C : Set P) : Prop := ∀ ⦃b⦄, b ∈ B → ∀ ⦃c⦄, c ∈ C → b ≤ c

/-- Definitional unfolding of `PaperLib.Order.SetStrongLe`. -/
theorem setStrongLe_def (B C : Set P) :
    SetStrongLe B C = ∀ ⦃b⦄, b ∈ B → ∀ ⦃c⦄, c ∈ C → b ≤ c := rfl

@[grind =] lemma setStrongLe_iff (B C : Set P) :
    SetStrongLe B C ↔ ∀ ⦃b⦄, b ∈ B → ∀ ⦃c⦄, c ∈ C → b ≤ c := Iff.rfl

/-- Existential subset compatibility `B ⊑ C`: some element of `B` lies below some element of
`C`. -/
@[expose] def SetWeakLe (B C : Set P) : Prop := ∃ b ∈ B, ∃ c ∈ C, b ≤ c

/-- Definitional unfolding of `PaperLib.Order.SetWeakLe`. -/
theorem setWeakLe_def (B C : Set P) : SetWeakLe B C = ∃ b ∈ B, ∃ c ∈ C, b ≤ c := rfl

@[grind =] lemma setWeakLe_iff (B C : Set P) : SetWeakLe B C ↔ ∃ b ∈ B, ∃ c ∈ C, b ≤ c := Iff.rfl

/-- Equivalence relation induced by the cofinal quasiorder `IsCofinalFor` (`≈₁`). -/
@[expose] def CofinalEquiv (B C : Set P) : Prop := IsCofinalFor B C ∧ IsCofinalFor C B

/-- Definitional unfolding of `PaperLib.Order.CofinalEquiv`. -/
theorem cofinalEquiv_def (B C : Set P) :
    CofinalEquiv B C = (IsCofinalFor B C ∧ IsCofinalFor C B) := rfl

@[grind =] lemma cofinalEquiv_iff (B C : Set P) :
    CofinalEquiv B C ↔ IsCofinalFor B C ∧ IsCofinalFor C B := Iff.rfl

/-- Equivalence relation induced by the coinitial quasiorder `IsCoinitialFor` (`≈₂`). -/
@[expose] def CoinitialEquiv (B C : Set P) : Prop := IsCoinitialFor B C ∧ IsCoinitialFor C B

/-- Definitional unfolding of `PaperLib.Order.CoinitialEquiv`. -/
theorem coinitialEquiv_def (B C : Set P) :
    CoinitialEquiv B C = (IsCoinitialFor B C ∧ IsCoinitialFor C B) := rfl

@[grind =] lemma coinitialEquiv_iff (B C : Set P) :
    CoinitialEquiv B C ↔ IsCoinitialFor B C ∧ IsCoinitialFor C B := Iff.rfl

@[simp, grind =]
lemma setStrongLe_singleton : SetStrongLe ({a} : Set P) {b} ↔ a ≤ b := by simp [setStrongLe_iff]

@[simp]
lemma setStrongLe_empty_left (C : Set P) : SetStrongLe (∅ : Set P) C := by simp [setStrongLe_iff]

@[simp]
lemma setStrongLe_empty_right (B : Set P) : SetStrongLe B (∅ : Set P) := by simp [setStrongLe_iff]

@[simp, grind =]
lemma setWeakLe_singleton : SetWeakLe ({a} : Set P) {b} ↔ a ≤ b := by simp [setWeakLe_iff]

@[simp]
lemma setWeakLe_empty_left (C : Set P) : ¬ SetWeakLe (∅ : Set P) C := by simp [setWeakLe_iff]

@[simp]
lemma setWeakLe_empty_right (B : Set P) : ¬ SetWeakLe B (∅ : Set P) := by simp [setWeakLe_iff]

@[simp, grind =]
lemma isCofinalFor_singleton : IsCofinalFor ({a} : Set P) {b} ↔ a ≤ b := by simp [IsCofinalFor]

@[simp, grind =]
lemma isCoinitialFor_singleton : IsCoinitialFor ({b} : Set P) {a} ↔ a ≤ b := by
  simp [IsCoinitialFor]

/-- On singletons, `SetStrongLe {a} C` expresses that `a` is a lower bound of `C`. -/
theorem setStrongLe_singleton_left : SetStrongLe ({a} : Set P) C ↔ a ∈ lowerBounds C := by
  simp [setStrongLe_iff, lowerBounds]

/-- On singletons, `SetStrongLe B {a}` expresses that `a` is an upper bound of `B`. -/
theorem setStrongLe_singleton_right : SetStrongLe B ({a} : Set P) ↔ a ∈ upperBounds B := by
  simp [setStrongLe_iff, upperBounds]

/-- Strong subset order implies the cofinal quasiorder whenever the right set is nonempty. -/
theorem SetStrongLe.isCofinalFor (h : SetStrongLe B C) (hC : C.Nonempty) :
    IsCofinalFor B C :=
  let ⟨c, hc⟩ := hC
  fun _ hb ↦ ⟨c, hc, h hb hc⟩

/-- Strong subset order `B ≤ C` implies `IsCoinitialFor C B` (`B ≤₂ C`) when `B` is nonempty. -/
theorem SetStrongLe.isCoinitialFor (h : SetStrongLe B C) (hB : B.Nonempty) :
    IsCoinitialFor C B :=
  let ⟨b, hb⟩ := hB
  fun _ hc ↦ ⟨b, hb, h hb hc⟩

/-- Cofinal comparison implies weak subset compatibility when the left set is nonempty. -/
theorem IsCofinalFor.setWeakLe (h : IsCofinalFor B C) (hB : B.Nonempty) :
    SetWeakLe B C :=
  let ⟨b, hb⟩ := hB
  let ⟨c, hc, hbc⟩ := h hb
  ⟨b, hb, c, hc, hbc⟩

/-- Coinitial comparison `IsCoinitialFor C B` (`B ≤₂ C`) implies `SetWeakLe B C` when `C` is
nonempty. -/
theorem IsCoinitialFor.setWeakLe (h : IsCoinitialFor C B) (hC : C.Nonempty) :
    SetWeakLe B C :=
  let ⟨c, hc⟩ := hC
  let ⟨b, hb, hbc⟩ := h hc
  ⟨b, hb, c, hc, hbc⟩

/-- Strong subset order implies weak compatibility whenever both sets are nonempty. -/
theorem SetStrongLe.setWeakLe (h : SetStrongLe B C) (hB : B.Nonempty) (hC : C.Nonempty) :
    SetWeakLe B C :=
  IsCofinalFor.setWeakLe (h.isCofinalFor hC) hB

@[symm] theorem CofinalEquiv.symm (h : CofinalEquiv B C) : CofinalEquiv C B := ⟨h.2, h.1⟩

@[symm] theorem CoinitialEquiv.symm (h : CoinitialEquiv B C) : CoinitialEquiv C B := ⟨h.2, h.1⟩

end LE

section Preorder

variable {P : Type*} [Preorder P] {B C D : Set P}

/-- Strong subset order is transitive whenever the intermediate set `C` is nonempty. -/
theorem SetStrongLe.trans_of_nonempty (hBC : SetStrongLe B C) (hCD : SetStrongLe C D)
    (hC : C.Nonempty) :
    SetStrongLe B D :=
  let ⟨_, hc⟩ := hC
  fun _ hb _ hd ↦ (hBC hb hc).trans (hCD hc hd)

@[refl]
theorem CofinalEquiv.refl (B : Set P) : CofinalEquiv B B :=
  ⟨IsCofinalFor.rfl, IsCofinalFor.rfl⟩

/-- Transitivity of `Order.CofinalEquiv`. -/
theorem CofinalEquiv.trans (hBC : CofinalEquiv B C) (hCD : CofinalEquiv C D) :
    CofinalEquiv B D :=
  ⟨hBC.1.trans hCD.1, hCD.2.trans hBC.2⟩

/-- `Order.CofinalEquiv` is an equivalence relation on `Set P`. -/
theorem equivalence_cofinalEquiv : Equivalence (CofinalEquiv (P := P)) :=
  ⟨CofinalEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[refl]
theorem CoinitialEquiv.refl (B : Set P) : CoinitialEquiv B B :=
  ⟨IsCoinitialFor.rfl, IsCoinitialFor.rfl⟩

/-- Transitivity of `Order.CoinitialEquiv`. -/
theorem CoinitialEquiv.trans (hBC : CoinitialEquiv B C) (hCD : CoinitialEquiv C D) :
    CoinitialEquiv B D :=
  ⟨hBC.1.trans hCD.1, hCD.2.trans hBC.2⟩

/-- `Order.CoinitialEquiv` is an equivalence relation on `Set P`. -/
theorem equivalence_coinitialEquiv : Equivalence (CoinitialEquiv (P := P)) :=
  ⟨CoinitialEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

end Preorder

section PartialOrder

variable {P : Type*} [PartialOrder P] {a b : P}

@[simp, grind =]
lemma cofinalEquiv_singleton : CofinalEquiv ({a} : Set P) {b} ↔ a = b := by
  simp [cofinalEquiv_iff, le_antisymm_iff]

@[simp, grind =]
lemma coinitialEquiv_singleton : CoinitialEquiv ({a} : Set P) {b} ↔ a = b := by
  simp [coinitialEquiv_iff, le_antisymm_iff, and_comm]

/-- Under `[WellFoundedGT P]`, any subset `B ⊆ C` satisfies `B ≤₁ maximalElements C`. -/
theorem isCofinalFor_maximalElements_of_subset [WellFoundedGT P]
    {B C : Set P} (h : B ⊆ C) :
    IsCofinalFor B (maximalElements C) :=
  fun _ hb ↦ exists_le_mem_maximalElements_of_wellFoundedGT (h hb)

/-- Under `[WellFoundedLT P]`, any subset `B ⊆ C` satisfies `minimalElements C ≤₂ B`. -/
theorem isCoinitialFor_minimalElements_of_subset [WellFoundedLT P]
    {B C : Set P} (h : B ⊆ C) :
    IsCoinitialFor B (minimalElements C) :=
  fun _ hb ↦ exists_mem_minimalElements_le_of_wellFoundedLT (h hb)

end PartialOrder

end SetComparison

section ElementSubsetPartialOps

variable {P : Type*} [PartialOrder P]

/-- The set of existing binary suprema `a ∨ b` as `b` ranges over `B`. -/
@[expose] def elemSupSet (a : P) (B : Set P) : Set P := {z : P | ∃ b ∈ B, IsLUB {a, b} z}

/-- Definitional unfolding of `PaperLib.Order.elemSupSet`. -/
theorem elemSupSet_def (a : P) (B : Set P) :
    elemSupSet a B = {z : P | ∃ b ∈ B, IsLUB {a, b} z} := rfl

@[grind =] lemma mem_elemSupSet_iff {a z : P} {B : Set P} :
    z ∈ elemSupSet a B ↔ ∃ b ∈ B, IsLUB {a, b} z := Iff.rfl

/-- The set of existing binary suprema `b ∨ a` as `b` ranges over `B`. -/
@[expose] def setSupElem (B : Set P) (a : P) : Set P := {z : P | ∃ b ∈ B, IsLUB {b, a} z}

/-- Definitional unfolding of `PaperLib.Order.setSupElem`. -/
theorem setSupElem_def (B : Set P) (a : P) :
    setSupElem B a = {z : P | ∃ b ∈ B, IsLUB {b, a} z} := rfl

@[grind =] lemma mem_setSupElem_iff {a z : P} {B : Set P} :
    z ∈ setSupElem B a ↔ ∃ b ∈ B, IsLUB {b, a} z := Iff.rfl

/-- Commutativity of element-subset partial joins: `B ∨ a = a ∨ B`. -/
theorem setSupElem_eq_elemSupSet (B : Set P) (a : P) : setSupElem B a = elemSupSet a B := by
  ext z; simp only [mem_setSupElem_iff, mem_elemSupSet_iff, Set.pair_comm]

/-- The set of existing binary infima `a ∧ b` as `b` ranges over `B`. -/
@[expose] def elemInfSet (a : P) (B : Set P) : Set P := {z : P | ∃ b ∈ B, IsGLB {a, b} z}

/-- Definitional unfolding of `PaperLib.Order.elemInfSet`. -/
theorem elemInfSet_def (a : P) (B : Set P) :
    elemInfSet a B = {z : P | ∃ b ∈ B, IsGLB {a, b} z} := rfl

@[grind =] lemma mem_elemInfSet_iff {a z : P} {B : Set P} :
    z ∈ elemInfSet a B ↔ ∃ b ∈ B, IsGLB {a, b} z := Iff.rfl

/-- The set of existing binary infima `b ∧ a` as `b` ranges over `B`. -/
@[expose] def setInfElem (B : Set P) (a : P) : Set P := {z : P | ∃ b ∈ B, IsGLB {b, a} z}

/-- Definitional unfolding of `PaperLib.Order.setInfElem`. -/
theorem setInfElem_def (B : Set P) (a : P) :
    setInfElem B a = {z : P | ∃ b ∈ B, IsGLB {b, a} z} := rfl

@[grind =] lemma mem_setInfElem_iff {a z : P} {B : Set P} :
    z ∈ setInfElem B a ↔ ∃ b ∈ B, IsGLB {b, a} z := Iff.rfl

/-- Commutativity of element-subset partial meets: `B ∧ a = a ∧ B`. -/
theorem setInfElem_eq_elemInfSet (B : Set P) (a : P) : setInfElem B a = elemInfSet a B := by
  ext z; simp only [mem_setInfElem_iff, mem_elemInfSet_iff, Set.pair_comm]

@[simp, grind =] lemma elemSupSet_empty (a : P) : elemSupSet a (∅ : Set P) = ∅ := by
  ext z; simp [mem_elemSupSet_iff]

@[simp, grind =] lemma setSupElem_empty (a : P) : setSupElem (∅ : Set P) a = ∅ := by
  ext z; simp [mem_setSupElem_iff]

@[simp, grind =] lemma elemInfSet_empty (a : P) : elemInfSet a (∅ : Set P) = ∅ := by
  ext z; simp [mem_elemInfSet_iff]

@[simp, grind =] lemma setInfElem_empty (a : P) : setInfElem (∅ : Set P) a = ∅ := by
  ext z; simp [mem_setInfElem_iff]

/-- When `IsLUB {a, b} z`, the element-singleton join `a ∨ {b}` equals `{z}`. -/
theorem elemSupSet_singleton_of_isLUB {a b z : P} (h : IsLUB {a, b} z) :
    elemSupSet a ({b} : Set P) = {z} := by
  ext w
  simp only [mem_elemSupSet_iff, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun hw ↦ hw.unique h, fun hw ↦ hw ▸ h⟩

/-- When `IsGLB {a, b} z`, the element-singleton meet `a ∧ {b}` equals `{z}`. -/
theorem elemInfSet_singleton_of_isGLB {a b z : P} (h : IsGLB {a, b} z) :
    elemInfSet a ({b} : Set P) = {z} := by
  ext w
  simp only [mem_elemInfSet_iff, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun hw ↦ hw.unique h, fun hw ↦ hw ▸ h⟩

/-- Element-subset join distributes over arbitrary indexed unions. -/
theorem elemSupSet_iUnion {ι : Sort*} (a : P) (f : ι → Set P) :
    elemSupSet a (⋃ i, f i) = ⋃ i, elemSupSet a (f i) := by
  ext z
  simp only [mem_elemSupSet_iff, Set.mem_iUnion]
  exact ⟨fun ⟨b, ⟨i, hi⟩, h⟩ ↦ ⟨i, b, hi, h⟩, fun ⟨i, b, hi, h⟩ ↦ ⟨b, ⟨i, hi⟩, h⟩⟩

/-- Element-subset join distributes over doubly indexed unions. -/
theorem elemSupSet_iUnion₂ {ι : Sort*} {κ : ι → Sort*} (a : P) (f : ∀ i, κ i → Set P) :
    elemSupSet a (⋃ (i) (j), f i j) = ⋃ (i) (j), elemSupSet a (f i j) := by
  simp_rw [elemSupSet_iUnion]

/-- Element-subset join distributes over bounded unions. -/
theorem elemSupSet_biUnion {ι : Type*} (a : P) (s : Set ι) (f : ι → Set P) :
    elemSupSet a (⋃ i ∈ s, f i) = ⋃ i ∈ s, elemSupSet a (f i) :=
  elemSupSet_iUnion₂ a (fun i _ ↦ f i)

/-- Subset-element join distributes over arbitrary indexed unions. -/
theorem setSupElem_iUnion {ι : Sort*} (f : ι → Set P) (a : P) :
    setSupElem (⋃ i, f i) a = ⋃ i, setSupElem (f i) a := by
  simp_rw [setSupElem_eq_elemSupSet, elemSupSet_iUnion]

/-- Subset-element join distributes over doubly indexed unions. -/
theorem setSupElem_iUnion₂ {ι : Sort*} {κ : ι → Sort*} (f : ∀ i, κ i → Set P) (a : P) :
    setSupElem (⋃ (i) (j), f i j) a = ⋃ (i) (j), setSupElem (f i j) a := by
  simp_rw [setSupElem_iUnion]

/-- Subset-element join distributes over bounded unions. -/
theorem setSupElem_biUnion {ι : Type*} (s : Set ι) (f : ι → Set P) (a : P) :
    setSupElem (⋃ i ∈ s, f i) a = ⋃ i ∈ s, setSupElem (f i) a :=
  setSupElem_iUnion₂ (fun i _ ↦ f i) a

/-- Element-subset meet distributes over arbitrary indexed unions. -/
theorem elemInfSet_iUnion {ι : Sort*} (a : P) (f : ι → Set P) :
    elemInfSet a (⋃ i, f i) = ⋃ i, elemInfSet a (f i) := by
  ext z
  simp only [mem_elemInfSet_iff, Set.mem_iUnion]
  exact ⟨fun ⟨b, ⟨i, hi⟩, h⟩ ↦ ⟨i, b, hi, h⟩, fun ⟨i, b, hi, h⟩ ↦ ⟨b, ⟨i, hi⟩, h⟩⟩

/-- Element-subset meet distributes over doubly indexed unions. -/
theorem elemInfSet_iUnion₂ {ι : Sort*} {κ : ι → Sort*} (a : P) (f : ∀ i, κ i → Set P) :
    elemInfSet a (⋃ (i) (j), f i j) = ⋃ (i) (j), elemInfSet a (f i j) := by
  simp_rw [elemInfSet_iUnion]

/-- Element-subset meet distributes over bounded unions. -/
theorem elemInfSet_biUnion {ι : Type*} (a : P) (s : Set ι) (f : ι → Set P) :
    elemInfSet a (⋃ i ∈ s, f i) = ⋃ i ∈ s, elemInfSet a (f i) :=
  elemInfSet_iUnion₂ a (fun i _ ↦ f i)

/-- Subset-element meet distributes over arbitrary indexed unions. -/
theorem setInfElem_iUnion {ι : Sort*} (f : ι → Set P) (a : P) :
    setInfElem (⋃ i, f i) a = ⋃ i, setInfElem (f i) a := by
  simp_rw [setInfElem_eq_elemInfSet, elemInfSet_iUnion]

/-- Subset-element meet distributes over doubly indexed unions. -/
theorem setInfElem_iUnion₂ {ι : Sort*} {κ : ι → Sort*} (f : ∀ i, κ i → Set P) (a : P) :
    setInfElem (⋃ (i) (j), f i j) a = ⋃ (i) (j), setInfElem (f i j) a := by
  simp_rw [setInfElem_iUnion]

/-- Subset-element meet distributes over bounded unions. -/
theorem setInfElem_biUnion {ι : Type*} (s : Set ι) (f : ι → Set P) (a : P) :
    setInfElem (⋃ i ∈ s, f i) a = ⋃ i ∈ s, setInfElem (f i) a :=
  setInfElem_iUnion₂ (fun i _ ↦ f i) a

end ElementSubsetPartialOps

end Order

/-- An *orthoposet* is a bounded partial order equipped with an order-reversing involutive
complementation `ᶜ` such that `⊤` is the least upper bound and `⊥` is the greatest lower bound of
`{x, xᶜ}` for every `x`. -/
class Orthoposet (P : Type*) extends PartialOrder P, BoundedOrder P, Compl P where
  /-- Orthocomplementation is an involution. -/
  compl_compl (x : P) : xᶜᶜ = x
  /-- Orthocomplementation reverses the partial order. -/
  compl_anti {x y : P} : x ≤ y → yᶜ ≤ xᶜ
  /-- `⊤` is the supremum of `{x, xᶜ}`. -/
  isLUB_compl (x : P) : IsLUB {x, xᶜ} ⊤
  /-- `⊥` is the infimum of `{x, xᶜ}`. -/
  isGLB_compl (x : P) : IsGLB {x, xᶜ} ⊥

/-- An *orthomodular poset* is an orthoposet in which orthogonal pairs admit suprema and Husimi's
orthomodular decomposition law holds. -/
class OrthomodularPoset (P : Type*) extends Orthoposet P where
  /-- Orthogonal pairs (`x ≤ yᶜ`) possess a supremum. -/
  exists_sup_of_le_compl {x y : P} : x ≤ yᶜ → ∃ z : P, IsLUB {x, y} z
  /-- Husimi's orthomodular law: if `x ≤ y`, then `y = x ∨ (y ∧ xᶜ)`. -/
  orthomodular {x y : P} : x ≤ y → ∃ z : P, IsGLB {y, xᶜ} z ∧ IsLUB {x, z} y

/-- Every ortholattice forms an orthoposet. -/
instance (priority := 100) Ortholattice.toOrthoposet {L : Type*} [Ortholattice L] :
    Orthoposet L where
  compl_compl := Ortholattice.compl_compl
  compl_anti := Ortholattice.compl_anti
  isLUB_compl x := by
    simpa only [Ortholattice.sup_compl_eq_top] using (isLUB_pair : IsLUB {x, xᶜ} (x ⊔ xᶜ))
  isGLB_compl x := by
    simpa only [Ortholattice.inf_compl_eq_bot] using (isGLB_pair : IsGLB {x, xᶜ} (x ⊓ xᶜ))

/-- Every orthomodular lattice forms an orthomodular poset, extending `Ortholattice.toOrthoposet`
without typeclass diamonds. -/
instance (priority := 100) ComplOrthomodularLattice.toOrthomodularPoset {L : Type*}
    [ComplOrthomodularLattice L] : OrthomodularPoset L where
  toOrthoposet := Ortholattice.toOrthoposet (L := L)
  exists_sup_of_le_compl {x y} _ := ⟨x ⊔ y, isLUB_pair⟩
  orthomodular {x y} h := ⟨y ⊓ xᶜ, isGLB_pair, by
    have hlub : IsLUB {x, y ⊓ xᶜ} (x ⊔ (y ⊓ xᶜ)) := isLUB_pair
    rwa [← ComplOrthomodularLattice.orthomodular h] at hlub⟩

namespace Orthoposet

attribute [simp] Orthoposet.compl_compl

section BasicCalculus

variable {P : Type*} [Orthoposet P] {x y z : P} {s : Set P}

/-- Orthocomplementation is an involutive function on `P`. -/
theorem compl_involutive : Function.Involutive (Compl.compl : P → P) :=
  Orthoposet.compl_compl

/-- Orthocomplementation is injective. -/
theorem compl_injective : Function.Injective (Compl.compl : P → P) :=
  compl_involutive.injective

/-- Orthocomplementation is surjective. -/
theorem compl_surjective : Function.Surjective (Compl.compl : P → P) := compl_involutive.surjective

@[simp] theorem compl_inj : xᶜ = yᶜ ↔ x = y := compl_injective.eq_iff

@[simp] theorem compl_bot : (⊥ : P)ᶜ = ⊤ :=
  top_le_iff.mp <| by simpa using Orthoposet.compl_anti (bot_le : ⊥ ≤ (⊤ : P)ᶜ)

@[simp] theorem compl_top : (⊤ : P)ᶜ = ⊥ := by rw [← compl_bot, Orthoposet.compl_compl]

@[simp] theorem compl_eq_top : xᶜ = ⊤ ↔ x = ⊥ := by
  rw [← compl_inj, compl_top, Orthoposet.compl_compl]

@[simp] theorem compl_eq_bot : xᶜ = ⊥ ↔ x = ⊤ := by
  rw [← compl_inj, compl_bot, Orthoposet.compl_compl]

@[simp] theorem compl_le_compl_iff : xᶜ ≤ yᶜ ↔ y ≤ x :=
  ⟨fun h ↦ by simpa using Orthoposet.compl_anti h, Orthoposet.compl_anti⟩

/-- Ordering with a complement on the right is symmetric: `x ≤ yᶜ ↔ y ≤ xᶜ`. -/
theorem le_compl_iff_le_compl : x ≤ yᶜ ↔ y ≤ xᶜ := by
  rw [← compl_le_compl_iff, Orthoposet.compl_compl]

/-- Ordering with a complement on the left is symmetric: `xᶜ ≤ y ↔ yᶜ ≤ x`. -/
theorem compl_le_iff_compl_le : xᶜ ≤ y ↔ yᶜ ≤ x := by
  rw [← compl_le_compl_iff, Orthoposet.compl_compl]

/-- Two elements `x` and `y` in an orthoposet are *orthogonal* if `x ≤ yᶜ`. -/
@[expose] def Orthogonal (x y : P) : Prop := x ≤ yᶜ

/-- Definitional unfolding of `PaperLib.Orthoposet.Orthogonal`. -/
theorem orthogonal_def (x y : P) : Orthogonal x y = (x ≤ yᶜ) := rfl

@[simp, grind =] lemma orthogonal_iff (x y : P) : Orthogonal x y ↔ x ≤ yᶜ := Iff.rfl

/-- Orthogonality in an orthoposet is symmetric. -/
theorem Orthogonal.symm (h : Orthogonal x y) : Orthogonal y x := le_compl_iff_le_compl.mp h

/-- Symmetry equivalence for orthogonality in an orthoposet. -/
theorem orthogonal_comm (x y : P) : Orthogonal x y ↔ Orthogonal y x :=
  ⟨Orthogonal.symm, Orthogonal.symm⟩

/-- `aᶜ` is a lower bound of `Compl.compl '' s` iff `a` is an upper bound of `s`. -/
theorem mem_lowerBounds_image_compl_iff {a : P} :
    aᶜ ∈ lowerBounds (Compl.compl '' s) ↔ a ∈ upperBounds s := by
  simp only [mem_lowerBounds, mem_upperBounds, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, compl_le_compl_iff]

/-- `aᶜ` is an upper bound of `Compl.compl '' s` iff `a` is a lower bound of `s`. -/
theorem mem_upperBounds_image_compl_iff {a : P} :
    aᶜ ∈ upperBounds (Compl.compl '' s) ↔ a ∈ lowerBounds s := by
  simp only [mem_upperBounds, mem_lowerBounds, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, compl_le_compl_iff]

/-- De Morgan duality for greatest lower bounds of complement images. -/
theorem isGLB_image_compl_iff {a : P} :
    IsGLB (Compl.compl '' s) aᶜ ↔ IsLUB s a := by
  refine ⟨fun ⟨hlo, hmax⟩ ↦ ⟨mem_lowerBounds_image_compl_iff.mp hlo, fun b hb ↦ ?_⟩,
    fun ⟨hup, hmin⟩ ↦ ⟨mem_lowerBounds_image_compl_iff.mpr hup, fun b hb ↦ ?_⟩⟩
  · exact compl_le_compl_iff.mp (hmax (mem_lowerBounds_image_compl_iff.mpr hb))
  · obtain ⟨c, rfl⟩ := compl_surjective b
    exact compl_le_compl_iff.mpr (hmin (mem_lowerBounds_image_compl_iff.mp hb))

/-- De Morgan duality for least upper bounds of complement images. -/
theorem isLUB_image_compl_iff {a : P} :
    IsLUB (Compl.compl '' s) aᶜ ↔ IsGLB s a := by
  refine ⟨fun ⟨hup, hmin⟩ ↦ ⟨mem_upperBounds_image_compl_iff.mp hup, fun b hb ↦ ?_⟩,
    fun ⟨hlo, hmax⟩ ↦ ⟨mem_upperBounds_image_compl_iff.mpr hlo, fun b hb ↦ ?_⟩⟩
  · exact compl_le_compl_iff.mp (hmin (mem_upperBounds_image_compl_iff.mpr hb))
  · obtain ⟨c, rfl⟩ := compl_surjective b
    exact compl_le_compl_iff.mpr (hmax (mem_upperBounds_image_compl_iff.mp hb))

/-- Binary De Morgan duality relating `IsGLB {xᶜ, yᶜ} zᶜ` and `IsLUB {x, y} z`. -/
theorem isGLB_compl_pair_iff : IsGLB {xᶜ, yᶜ} zᶜ ↔ IsLUB {x, y} z := by
  simpa only [Set.image_pair] using (isGLB_image_compl_iff (s := {x, y}) (a := z))

/-- Binary De Morgan duality relating `IsLUB {xᶜ, yᶜ} zᶜ` and `IsGLB {x, y} z`. -/
theorem isLUB_compl_pair_iff : IsLUB {xᶜ, yᶜ} zᶜ ↔ IsGLB {x, y} z := by
  simpa only [Set.image_pair] using (isLUB_image_compl_iff (s := {x, y}) (a := z))

/-- De Morgan duality for minimal upper bounds: `Min U(sᶜ) = (Max L(s))ᶜ`. -/
theorem minimalElements_upperBounds_image_compl (s : Set P) :
    Order.minimalElements (upperBounds (Compl.compl '' s)) =
      Compl.compl '' _root_.Order.maximalElements (lowerBounds s) := by
  ext u
  obtain ⟨v, rfl⟩ := compl_surjective u
  rw [compl_injective.mem_set_image]
  simp only [Order.mem_minimalElements_iff, _root_.Order.mem_maximalElements_iff,
    mem_upperBounds_image_compl_iff]
  refine ⟨fun ⟨hv, hmin⟩ ↦ ⟨hv, fun w hw hvw ↦ compl_injective (hmin wᶜ
    (mem_upperBounds_image_compl_iff.mpr hw) (compl_le_compl_iff.mpr hvw))⟩,
    fun ⟨hv, hmax⟩ ↦ ⟨hv, fun w hw hwv ↦ ?_⟩⟩
  obtain ⟨z, rfl⟩ := compl_surjective w
  rw [compl_inj]
  exact hmax z (mem_upperBounds_image_compl_iff.mp hw) (compl_le_compl_iff.mp hwv)

/-- De Morgan duality for maximal lower bounds: `Max L(sᶜ) = (Min U(s))ᶜ`. -/
theorem maximalElements_lowerBounds_image_compl (s : Set P) :
    _root_.Order.maximalElements (lowerBounds (Compl.compl '' s)) =
      Compl.compl '' Order.minimalElements (upperBounds s) := by
  ext u
  obtain ⟨v, rfl⟩ := compl_surjective u
  rw [compl_injective.mem_set_image]
  simp only [_root_.Order.mem_maximalElements_iff, Order.mem_minimalElements_iff,
    mem_lowerBounds_image_compl_iff]
  refine ⟨fun ⟨hv, hmax⟩ ↦ ⟨hv, fun w hw hwv ↦ compl_injective (hmax wᶜ
    (mem_lowerBounds_image_compl_iff.mpr hw) (compl_le_compl_iff.mpr hwv))⟩,
    fun ⟨hv, hmin⟩ ↦ ⟨hv, fun w hw hvw ↦ ?_⟩⟩
  obtain ⟨z, rfl⟩ := compl_surjective w
  rw [compl_inj]
  exact hmin z (mem_lowerBounds_image_compl_iff.mp hw) (compl_le_compl_iff.mp hvw)

/-- De Morgan duality for element-subset partial joins: `(a ∨ B)ᶜ = aᶜ ∧ Bᶜ`. -/
theorem compl_image_elemSupSet (a : P) (B : Set P) :
    Compl.compl '' Order.elemSupSet a B = Order.elemInfSet aᶜ (Compl.compl '' B) := by
  ext w
  obtain ⟨v, rfl⟩ := compl_surjective w
  rw [compl_injective.mem_set_image]
  simp only [Order.mem_elemSupSet_iff, Order.mem_elemInfSet_iff, Set.mem_image]
  refine ⟨fun ⟨b, hb, h⟩ ↦ ⟨bᶜ, ⟨b, hb, rfl⟩, isGLB_compl_pair_iff.mpr h⟩,
    fun ⟨_, ⟨b, hb, rfl⟩, h⟩ ↦ ⟨b, hb, isGLB_compl_pair_iff.mp h⟩⟩

/-- De Morgan duality for element-subset partial meets: `(a ∧ B)ᶜ = aᶜ ∨ Bᶜ`. -/
theorem compl_image_elemInfSet (a : P) (B : Set P) :
    Compl.compl '' Order.elemInfSet a B = Order.elemSupSet aᶜ (Compl.compl '' B) := by
  ext w
  obtain ⟨v, rfl⟩ := compl_surjective w
  rw [compl_injective.mem_set_image]
  simp only [Order.mem_elemInfSet_iff, Order.mem_elemSupSet_iff, Set.mem_image]
  refine ⟨fun ⟨b, hb, h⟩ ↦ ⟨bᶜ, ⟨b, hb, rfl⟩, isLUB_compl_pair_iff.mpr h⟩,
    fun ⟨_, ⟨b, hb, rfl⟩, h⟩ ↦ ⟨b, hb, isLUB_compl_pair_iff.mp h⟩⟩

/-- On any orthoposet, Husimi's orthomodular law is equivalent to its order dual. -/
theorem orthomodular_iff_dual :
    (∀ ⦃x y : P⦄, x ≤ y → ∃ z : P, IsGLB {y, xᶜ} z ∧ IsLUB {x, z} y) ↔
      (∀ ⦃x y : P⦄, x ≤ y → ∃ z : P, IsLUB {x, yᶜ} z ∧ IsGLB {y, z} x) := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨w, hw1, hw2⟩ := h (compl_le_compl_iff.mpr hxy)
    rw [Orthoposet.compl_compl] at hw1
    refine ⟨wᶜ, ?_, ?_⟩
    · simpa [Set.pair_comm] using isLUB_compl_pair_iff.mpr hw1
    · simpa using isGLB_compl_pair_iff.mpr hw2
  · obtain ⟨w, hw1, hw2⟩ := h (compl_le_compl_iff.mpr hxy)
    rw [Orthoposet.compl_compl] at hw1
    refine ⟨wᶜ, ?_, ?_⟩
    · simpa [Set.pair_comm] using isGLB_compl_pair_iff.mpr hw1
    · simpa using isLUB_compl_pair_iff.mpr hw2

end BasicCalculus

section BenzeneSharpness

/-- The six-element benzene ortholattice `BenzeneO6` violates the orthoposet orthomodular law
(witnessed by `a ≤ bCompl`, where `IsGLB {bCompl, aᶜ} ⊥` while `IsLUB {a, ⊥} a` and `a ≠ bCompl`).
-/
theorem not_orthomodular_benzeneO6 :
    ¬ ∀ ⦃x y : BenzeneO6⦄, x ≤ y →
      ∃ z : BenzeneO6, IsGLB {y, xᶜ} z ∧ IsLUB {x, z} y := by
  intro hom
  have hab : BenzeneO6.a ≤ BenzeneO6.bCompl := rfl
  obtain ⟨z, hglb, hlub⟩ := hom hab
  have hglb' : IsGLB {BenzeneO6.bCompl, BenzeneO6.aᶜ} (BenzeneO6.bCompl ⊓ BenzeneO6.aᶜ) :=
    isGLB_pair
  have hz : z = BenzeneO6.bCompl ⊓ BenzeneO6.aᶜ := hglb.unique hglb'
  have hlub' : IsLUB {BenzeneO6.a, z} (BenzeneO6.a ⊔ z) := isLUB_pair
  have heq : BenzeneO6.bCompl = BenzeneO6.a ⊔ (BenzeneO6.bCompl ⊓ BenzeneO6.aᶜ) := by
    rw [← hz]
    exact hlub.unique hlub'
  nomatch heq

/-- `BenzeneO6` equipped with its canonical `Orthoposet` structure does not extend to an
`OrthomodularPoset`. -/
theorem not_orthomodularPoset_benzeneO6 :
    ¬ ∃ inst : OrthomodularPoset BenzeneO6,
      inst.toOrthoposet = Ortholattice.toOrthoposet := by
  rintro ⟨inst, hinst⟩
  apply not_orthomodular_benzeneO6
  intro x y hxy
  have hxy' : @LE.le BenzeneO6 inst.toPartialOrder.toLE x y := by
    rw [hinst]
    exact hxy
  obtain ⟨z, hglb, hlub⟩ := @OrthomodularPoset.orthomodular BenzeneO6 inst x y hxy'
  refine ⟨z, ?_, ?_⟩
  · change @IsGLB BenzeneO6 inst.toOrthoposet.toPartialOrder.toPreorder.toLE
      {y, @Compl.compl BenzeneO6 inst.toOrthoposet.toCompl x} z at hglb
    rw [hinst] at hglb
    exact hglb
  · change @IsLUB BenzeneO6 inst.toOrthoposet.toPartialOrder.toPreorder.toLE {x, z} y at hlub
    rw [hinst] at hlub
    exact hlub

end BenzeneSharpness

end Orthoposet

namespace OrthomodularPoset

section Calculus

variable {P : Type*} [OrthomodularPoset P]

/-- Orthogonal dual pairs (`yᶜ ≤ x`) possess a greatest lower bound in every orthomodular poset. -/
theorem exists_inf_of_compl_le {x y : P} (h : yᶜ ≤ x) : ∃ z : P, IsGLB {x, y} z := by
  have hx : xᶜ ≤ yᶜᶜ := by simpa using Orthoposet.compl_le_iff_compl_le.mpr h
  obtain ⟨w, hw⟩ := OrthomodularPoset.exists_sup_of_le_compl hx
  exact ⟨wᶜ, Orthoposet.isLUB_compl_pair_iff.mp (by simpa using hw)⟩

/-- Whenever `x ≤ y` in an orthomodular poset, the meet `y ∧ xᶜ` exists. -/
theorem exists_inf_compl_of_le {x y : P} (h : x ≤ y) : ∃ z : P, IsGLB {y, xᶜ} z :=
  exists_inf_of_compl_le (by simpa using h)

/-- Whenever `x ≤ y` in an orthomodular poset, the join `x ∨ yᶜ` exists. -/
theorem exists_sup_compl_of_le {x y : P} (h : x ≤ y) : ∃ z : P, IsLUB {x, yᶜ} z :=
  OrthomodularPoset.exists_sup_of_le_compl (by simpa using h)

/-- If `x ≤ y`, any greatest lower bound `z` of `{y, xᶜ}` satisfies `IsLUB {x, z} y`. -/
theorem isLUB_of_le_of_isGLB {x y z : P} (hxy : x ≤ y) (hz : IsGLB {y, xᶜ} z) :
    IsLUB {x, z} y := by
  obtain ⟨z', hz', hy⟩ := OrthomodularPoset.orthomodular hxy
  rwa [hz.unique hz']

/-- Dual orthomodular law: if `x ≤ y`, then there exists `z = x ∨ yᶜ` with `x = y ∧ z`. -/
theorem orthomodular_dual {x y : P} (hxy : x ≤ y) :
    ∃ z : P, IsLUB {x, yᶜ} z ∧ IsGLB {y, z} x :=
  Orthoposet.orthomodular_iff_dual.mp (fun _ _ h ↦ OrthomodularPoset.orthomodular h) hxy

/-- If `x ≤ y`, any least upper bound `z` of `{x, yᶜ}` satisfies `IsGLB {y, z} x`. -/
theorem isGLB_of_le_of_isLUB {x y z : P} (hxy : x ≤ y) (hz : IsLUB {x, yᶜ} z) :
    IsGLB {y, z} x := by
  obtain ⟨z', hz', hx⟩ := orthomodular_dual hxy
  rwa [hz.unique hz']

/-- When `a ≤ B`, the meet `b ∧ aᶜ` exists for every `b ∈ B`. -/
theorem forall_exists_isGLB_compl_of_setStrongLe {a : P} {B : Set P}
    (h : Order.SetStrongLe {a} B) :
    ∀ b ∈ B, ∃ z : P, IsGLB {b, aᶜ} z :=
  fun _ hb ↦ exists_inf_compl_of_le (h (Set.mem_singleton a) hb)

/-- Every element `z ∈ B ∧ aᶜ` admits a join `a ∨ z`. -/
theorem forall_exists_isLUB_of_mem_setInfElem_compl {a : P} {B : Set P} :
    ∀ z ∈ Order.setInfElem B aᶜ, ∃ w : P, IsLUB {a, z} w := by
  rintro z hz
  obtain ⟨b, _, hglb⟩ := hz
  exact OrthomodularPoset.exists_sup_of_le_compl
    (Orthoposet.le_compl_iff_le_compl.mp (hglb.1 (Set.mem_insert_of_mem b rfl)))

/-- Setwise orthomodular decomposition: if `a ≤ B`, then `a ∨ (B ∧ aᶜ) = B`. -/
theorem elemSupSet_setInfElem_compl_eq_of_setStrongLe {a : P} {B : Set P}
    (h : Order.SetStrongLe {a} B) :
    Order.elemSupSet a (Order.setInfElem B aᶜ) = B := by
  ext w
  simp only [Order.mem_elemSupSet_iff, Order.mem_setInfElem_iff]
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨z, ⟨b, hb, hglb⟩, hlub⟩
    have hab : a ≤ b := h (Set.mem_singleton a) hb
    have hbw : IsLUB {a, z} b := isLUB_of_le_of_isGLB hab hglb
    rwa [hlub.unique hbw]
  · obtain ⟨z, hglb, hlub⟩ := OrthomodularPoset.orthomodular (h (Set.mem_singleton a) hw)
    exact ⟨z, ⟨w, hw, hglb⟩, hlub⟩

/-- When `C ≤ a`, the join `c ∨ aᶜ` exists for every `c ∈ C`. -/
theorem forall_exists_isLUB_compl_of_setStrongLe {a : P} {C : Set P}
    (h : Order.SetStrongLe C {a}) :
    ∀ c ∈ C, ∃ z : P, IsLUB {c, aᶜ} z :=
  fun _ hc ↦ exists_sup_compl_of_le (h hc (Set.mem_singleton a))

/-- Every element `z ∈ C ∨ aᶜ` admits a meet `a ∧ z`. -/
theorem forall_exists_isGLB_of_mem_setSupElem_compl {a : P} {C : Set P} :
    ∀ z ∈ Order.setSupElem C aᶜ, ∃ w : P, IsGLB {a, z} w := by
  rintro z hz
  obtain ⟨c, _, hlub⟩ := hz
  exact exists_inf_of_compl_le (Orthoposet.compl_le_iff_compl_le.mp (hlub.1 (by simp)))

/-- Dual setwise orthomodular decomposition: if `C ≤ a`, then `a ∧ (C ∨ aᶜ) = C`. -/
theorem elemInfSet_setSupElem_compl_eq_of_setStrongLe {a : P} {C : Set P}
    (h : Order.SetStrongLe C {a}) :
    Order.elemInfSet a (Order.setSupElem C aᶜ) = C := by
  ext w
  simp only [Order.mem_elemInfSet_iff, Order.mem_setSupElem_iff]
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨z, ⟨c, hc, hlub⟩, hglb⟩
    have hca : c ≤ a := h hc (Set.mem_singleton a)
    have hcw : IsGLB {a, z} c := isGLB_of_le_of_isLUB hca hlub
    rwa [hglb.unique hcw]
  · obtain ⟨z, hlub, hglb⟩ := orthomodular_dual (h hw (Set.mem_singleton a))
    exact ⟨z, ⟨w, hw, hlub⟩, hglb⟩

/-- Every upper bound `u` of `{a, bᶜ}` admits a greatest lower bound with `b`. -/
theorem exists_isGLB_of_mem_upperBounds_compl {a b u : P} (hu : u ∈ upperBounds {a, bᶜ}) :
    ∃ z : P, IsGLB {u, b} z :=
  exists_inf_of_compl_le (hu (by simp))

/-- Every minimal upper bound `u ∈ Min U(a, bᶜ)` admits a greatest lower bound with `b`. -/
theorem exists_isGLB_of_mem_minimalElements_upperBounds_compl {a b u : P}
    (hu : u ∈ Order.minimalElements (upperBounds {a, bᶜ})) :
    ∃ z : P, IsGLB {u, b} z :=
  exists_isGLB_of_mem_upperBounds_compl hu.1

/-- Every lower bound `l` of `{a, b}` admits a least upper bound with `aᶜ`. -/
theorem exists_isLUB_of_mem_lowerBounds {a b l : P} (hl : l ∈ lowerBounds {a, b}) :
    ∃ z : P, IsLUB {aᶜ, l} z := by
  have hla : l ≤ aᶜᶜ := by simpa using hl (Set.mem_insert a {b})
  obtain ⟨z, hz⟩ := OrthomodularPoset.exists_sup_of_le_compl hla
  exact ⟨z, by simpa only [Set.pair_comm] using hz⟩

/-- Every maximal lower bound `l ∈ Max L(a, b)` admits a least upper bound with `aᶜ`. -/
theorem exists_isLUB_of_mem_maximalElements_lowerBounds {a b l : P}
    (hl : l ∈ _root_.Order.maximalElements (lowerBounds {a, b})) :
    ∃ z : P, IsLUB {aᶜ, l} z :=
  exists_isLUB_of_mem_lowerBounds hl.1

end Calculus

section NonVacuityWitnesses

/-- Booleans form an `OrthomodularPoset` via their Boolean algebra structure. -/
private theorem bool_orthomodularPoset_nontrivial :
    ∃ (_ : OrthomodularPoset Bool), (⊥ : Bool) ≠ ⊤ :=
  ⟨inferInstance, by decide⟩

/-- Power sets form an `OrthomodularPoset` via their complete Boolean algebra structure. -/
private theorem set_orthomodularPoset_nontrivial (α : Type*) [Nonempty α] :
    ∃ (_ : OrthomodularPoset (Set α)), (⊥ : Set α) ≠ ⊤ :=
  ⟨inferInstance, Set.empty_ne_univ⟩

end NonVacuityWitnesses

end OrthomodularPoset

end PaperLib
