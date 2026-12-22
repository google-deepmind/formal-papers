module

public import PaperLib.Combinatorics.HypergraphRegularity.LoebProductSpace
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.SetSemiring
public import Mathlib.Order.Filter.Ultrafilter.Basic

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Compactness.Compact

/-!
# Ultraproduct Loeb Measure and Coordinate Sub-$\sigma$-Algebras

This module constructs the Loeb probability measure on the `k`-fold Cartesian power of an
ultraproduct of finite vertex sets `Fin (N n)` along the nonprincipal hyperfilter
`Filter.hyperfilter ℕ`, together with coordinate-dependent internal Boolean algebras,
countable saturation, coordinate sub-$\sigma$-algebras, and lower-order sub-$\sigma$-algebras.

## Main declarations

* `HypergraphRegularity.Loeb.UltraVertex`, `HypergraphRegularity.Loeb.UltraSpace`:
  ultraproduct vertex set and `k`-tuple product space.
* `HypergraphRegularity.Loeb.internalSet`, `HypergraphRegularity.Loeb.IsDep`,
  `HypergraphRegularity.Loeb.internalAlgebra`: internal sets and coordinate-dependent
  internal Boolean algebras.
* `HypergraphRegularity.Loeb.loebMeasure`: the Loeb probability measure on `UltraSpace k N`.
* `HypergraphRegularity.Loeb.coordSigma`, `HypergraphRegularity.Loeb.lowerSigma`:
  coordinate and strict-lower-order sub-$\sigma$-algebras.
-/

open Set Finset Filter MeasureTheory
open scoped ENNReal Topology symmDiff

namespace HypergraphRegularity.Loeb

/-! ### Section 1: Ultraproduct, Internal Sets, and Coordinate Dependency -/

public section

/-- The fixed nonprincipal ultrafilter on `ℕ` used for ultraproduct limits. -/
noncomputable abbrev ultraFilter : Ultrafilter ℕ := Filter.hyperfilter ℕ

/-- Equivalence relation of eventual equality along `ultraFilter` on sequences in `Fin (N n)`. -/
@[expose] def ultraSetoid (N : ℕ → ℕ) : Setoid (∀ n, Fin (N n)) where
  r u v := ∀ᶠ n in (ultraFilter : Filter ℕ), u n = v n
  iseqv :=
    ⟨fun _ ↦ Eventually.of_forall fun _ ↦ rfl,
     fun h ↦ h.mono fun _ h' ↦ h'.symm,
     fun h₁ h₂ ↦ (h₁.and h₂).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2⟩

/-- The ultraproduct of the finite vertex sets `Fin (N n)` along `ultraFilter`. -/
@[expose] def UltraVertex (N : ℕ → ℕ) : Type := Quotient (ultraSetoid N)

/-- The `k`-fold product space `(UltraVertex N)^k`. -/
abbrev UltraSpace (k : ℕ) (N : ℕ → ℕ) : Type := Fin k → UltraVertex N

/-- Coordinatewise chosen representative sequence of a point in `UltraSpace k N`. -/
@[expose] noncomputable def ultraProj {k : ℕ} {N : ℕ → ℕ} (x : UltraSpace k N) (n : ℕ) :
    Fin k → Fin (N n) :=
  fun i ↦ (x i).out n

/-- Construct a point in `UltraSpace k N` from a sequence of finite `k`-tuples. -/
@[expose] def ultraMk {k : ℕ} {N : ℕ → ℕ} (y : ∀ n, Fin k → Fin (N n)) : UltraSpace k N :=
  fun i ↦ Quotient.mk (ultraSetoid N) (fun n ↦ y n i)

/-- The internal subset of `UltraSpace k N` represented by a sequence of finite subsets. -/
@[expose] def internalSet {k : ℕ} {N : ℕ → ℕ} (A : ∀ n, Set (Fin k → Fin (N n))) :
    Set (UltraSpace k N) :=
  {x | ∀ᶠ n in (ultraFilter : Filter ℕ), ultraProj x n ∈ A n}

/-- A set `P` of `k`-tuples depends only on the coordinates in `S`. -/
@[expose] def IsDep {k : ℕ} {α : Type*} (S : Finset (Fin k)) (P : Set (Fin k → α)) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → (x ∈ P ↔ y ∈ P)

/-- The Boolean algebra of internal sets depending only on the coordinates in `S`. -/
@[expose] def internalAlgebra {k : ℕ} {N : ℕ → ℕ} (S : Finset (Fin k)) :
    Set (Set (UltraSpace k N)) :=
  {E | ∃ A : ∀ n, Set (Fin k → Fin (N n)), (∀ n, IsDep S (A n)) ∧ E = internalSet A}

/-- Normalized finite probability of a subset of `Fin k → Fin n`. -/
@[expose] noncomputable def finProb {k n : ℕ} (A : Set (Fin k → Fin n)) : ℝ :=
  (A.ncard : ℝ) / ((n : ℝ) ^ k)

theorem finProb_def {k n : ℕ} (A : Set (Fin k → Fin n)) :
    finProb A = (A.ncard : ℝ) / ((n : ℝ) ^ k) := rfl

@[simp]
theorem mem_internalSet {k : ℕ} {N : ℕ → ℕ} {A : ∀ n, Set (Fin k → Fin (N n))}
    {x : UltraSpace k N} :
    x ∈ internalSet A ↔ ∀ᶠ n in (ultraFilter : Filter ℕ), ultraProj x n ∈ A n :=
  Iff.rfl

theorem ultraProj_ultraMk_eventually {k : ℕ} {N : ℕ → ℕ} (y : ∀ n, Fin k → Fin (N n)) :
    ∀ᶠ n in (ultraFilter : Filter ℕ), ultraProj (ultraMk y) n = y n := by
  have hcoord : ∀ i : Fin k, ∀ᶠ n in (ultraFilter : Filter ℕ),
      (ultraMk y i).out n = y n i := fun i ↦
    Quotient.exact (Quotient.out_eq (ultraMk y i))
  have hall : ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ i : Fin k, (ultraMk y i).out n = y n i :=
    Filter.eventually_all.mpr hcoord
  exact hall.mono fun n hn ↦ funext hn

theorem ultraMk_mem_internalSet {k : ℕ} {N : ℕ → ℕ} {A : ∀ n, Set (Fin k → Fin (N n))}
    {y : ∀ n, Fin k → Fin (N n)} :
    ultraMk y ∈ internalSet A ↔ ∀ᶠ n in (ultraFilter : Filter ℕ), y n ∈ A n := by
  rw [mem_internalSet]
  exact eventually_congr ((ultraProj_ultraMk_eventually y).mono fun n hn ↦ by rw [hn])

private abbrev StageType (N : ℕ → ℕ) (k : ℕ) : ℕ → Fin k → Type :=
  fun n _ ↦ Fin (N n)

private noncomputable def toFull {k : ℕ} {N : ℕ → ℕ} (x : UltraSpace k N) :
    LoebProduct.FullSpace (StageType N k) ultraFilter :=
  ⟨fun n i ↦ ultraProj x n i.val⟩

private def ofFull {k : ℕ} {N : ℕ → ℕ}
    (z : LoebProduct.FullSpace (StageType N k) ultraFilter) : UltraSpace k N :=
  ultraMk fun n i ↦ z.atStage n ⟨i, Finset.mem_univ i⟩

private def toCoordSet {k : ℕ} {N : ℕ → ℕ} (A : ∀ n, Set (Fin k → Fin (N n))) (n : ℕ) :
    Set (LoebProduct.Coord (StageType N k) Finset.univ n) :=
  {u | (fun i ↦ u ⟨i, Finset.mem_univ i⟩) ∈ A n}

private lemma ofFull_toFull {k : ℕ} {N : ℕ → ℕ} (x : UltraSpace k N) :
    ofFull (toFull x) = x := by
  funext i
  exact Quotient.out_eq (x i)

private lemma toFull_preimage_intSet {k : ℕ} {N : ℕ → ℕ}
    (A : ∀ n, Set (Fin k → Fin (N n))) :
    toFull ⁻¹' LoebProduct.intSet (StageType N k) ultraFilter Finset.univ (toCoordSet A) =
      internalSet A := by
  ext x
  rfl

private lemma ofFull_preimage_internalSet {k : ℕ} {N : ℕ → ℕ}
    (A : ∀ n, Set (Fin k → Fin (N n))) :
    ofFull ⁻¹' internalSet A =
      LoebProduct.intSet (StageType N k) ultraFilter Finset.univ (toCoordSet A) := by
  ext z
  exact ultraMk_mem_internalSet

private lemma toCoordSet_empty_iff {k : ℕ} {N : ℕ → ℕ}
    (A : ∀ n, Set (Fin k → Fin (N n))) (n : ℕ) :
    toCoordSet A n = ∅ ↔ A n = ∅ := by
  constructor
  · intro h
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    have hmem : (fun i : (Finset.univ : Finset (Fin k)) ↦ y i.val) ∈ toCoordSet A n := hy
    rw [h] at hmem
    exact hmem
  · intro h
    ext u
    simp [toCoordSet, h]

@[simp]
theorem internalSet_empty {k : ℕ} {N : ℕ → ℕ} :
    internalSet (k := k) (N := N) (fun _ ↦ ∅) = ∅ := by
  ext x
  simp only [mem_internalSet, mem_empty_iff_false, Filter.eventually_false_iff_eq_bot]
  exact ⟨Filter.NeBot.ne (inferInstance : Filter.NeBot (ultraFilter : Filter ℕ)), False.elim⟩

@[simp]
theorem internalSet_univ {k : ℕ} {N : ℕ → ℕ} :
    internalSet (k := k) (N := N) (fun _ ↦ Set.univ) = Set.univ := by
  ext x
  simp [internalSet]

@[simp]
theorem internalSet_inter {k : ℕ} {N : ℕ → ℕ} (A B : ∀ n, Set (Fin k → Fin (N n))) :
    internalSet A ∩ internalSet B = internalSet (fun n ↦ A n ∩ B n) := by
  ext x
  simp [internalSet, Filter.eventually_and]

@[simp]
theorem internalSet_union {k : ℕ} {N : ℕ → ℕ} (A B : ∀ n, Set (Fin k → Fin (N n))) :
    internalSet A ∪ internalSet B = internalSet (fun n ↦ A n ∪ B n) := by
  ext x
  simp [internalSet, Ultrafilter.eventually_or]

@[simp]
theorem internalSet_compl {k : ℕ} {N : ℕ → ℕ} (A : ∀ n, Set (Fin k → Fin (N n))) :
    (internalSet A)ᶜ = internalSet (fun n ↦ (A n)ᶜ) := by
  ext x
  rw [Set.mem_compl_iff, mem_internalSet, mem_internalSet]
  exact (Ultrafilter.eventually_not (f := ultraFilter)).symm

@[simp]
theorem internalSet_sdiff {k : ℕ} {N : ℕ → ℕ} (A B : ∀ n, Set (Fin k → Fin (N n))) :
    internalSet A \ internalSet B = internalSet (fun n ↦ A n \ B n) := by
  rw [Set.sdiff_eq, internalSet_compl, internalSet_inter]
  rfl

theorem internalSet_biInter {k : ℕ} {N : ℕ → ℕ} {ι : Type*} (I : Finset ι)
    (A : ι → ∀ n, Set (Fin k → Fin (N n))) :
    (⋂ i ∈ I, internalSet (A i)) = internalSet (fun n ↦ ⋂ i ∈ I, A i n) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left, ih, internalSet_inter]

theorem internalSet_biUnion {k : ℕ} {N : ℕ → ℕ} {ι : Type*} (I : Finset ι)
    (A : ι → ∀ n, Set (Fin k → Fin (N n))) :
    (⋃ i ∈ I, internalSet (A i)) = internalSet (fun n ↦ ⋃ i ∈ I, A i n) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, ih, internalSet_union]

theorem internalSet_eq_empty_iff {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (A : ∀ n, Set (Fin k → Fin (N n))) :
    internalSet A = ∅ ↔ ∀ᶠ n in (ultraFilter : Filter ℕ), A n = ∅ := by
  have : ∀ n (t : Fin k), Nonempty (StageType N k n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
  have hiff : internalSet A = ∅ ↔
      LoebProduct.intSet (StageType N k) ultraFilter Finset.univ (toCoordSet A) = ∅ := by
    constructor
    · intro h
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hz
      have hmem : ofFull z ∈ internalSet A := by
        rw [← Set.mem_preimage, ofFull_preimage_internalSet]
        exact hz
      rw [h] at hmem
      exact hmem
    · intro h
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hmem : toFull x ∈
          LoebProduct.intSet (StageType N k) ultraFilter Finset.univ (toCoordSet A) := by
        rw [← Set.mem_preimage, toFull_preimage_intSet]
        exact hx
      rw [h] at hmem
      exact hmem
  rw [hiff, LoebProduct.intSet_eq_empty_iff]
  exact eventually_congr (Eventually.of_forall fun n ↦ toCoordSet_empty_iff A n)

theorem internalSet_eq_iff {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (A B : ∀ n, Set (Fin k → Fin (N n))) :
    internalSet A = internalSet B ↔ ∀ᶠ n in (ultraFilter : Filter ℕ), A n = B n := by
  have hsd : internalSet A ∆ internalSet B = internalSet (fun n ↦ A n ∆ B n) := by
    simp only [Set.symmDiff_def, internalSet_sdiff, internalSet_union]
  rw [← symmDiff_eq_bot, Set.bot_eq_empty, hsd, internalSet_eq_empty_iff hN]
  exact eventually_congr (Eventually.of_forall fun n ↦ by rw [← Set.bot_eq_empty, symmDiff_eq_bot])

theorem internalSet_subset_iff {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (A B : ∀ n, Set (Fin k → Fin (N n))) :
    internalSet A ⊆ internalSet B ↔ ∀ᶠ n in (ultraFilter : Filter ℕ), A n ⊆ B n := by
  rw [← Set.sdiff_eq_empty, internalSet_sdiff, internalSet_eq_empty_iff hN]
  exact eventually_congr (Eventually.of_forall fun n ↦ Set.sdiff_eq_empty)

theorem disjoint_internalSet_iff {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (A B : ∀ n, Set (Fin k → Fin (N n))) :
    Disjoint (internalSet A) (internalSet B) ↔
      ∀ᶠ n in (ultraFilter : Filter ℕ), Disjoint (A n) (B n) := by
  rw [Set.disjoint_iff_inter_eq_empty, internalSet_inter, internalSet_eq_empty_iff hN]
  exact eventually_congr (Eventually.of_forall fun n ↦ Set.disjoint_iff_inter_eq_empty.symm)

theorem isDep_empty {k : ℕ} {α : Type*} (S : Finset (Fin k)) :
    IsDep S (∅ : Set (Fin k → α)) :=
  fun _ _ _ ↦ Iff.rfl

theorem isDep_univ {k : ℕ} {α : Type*} (S : Finset (Fin k)) :
    IsDep S (Set.univ : Set (Fin k → α)) :=
  fun _ _ _ ↦ Iff.rfl

theorem isDep_of_univ {k : ℕ} {α : Type*} (P : Set (Fin k → α)) :
    IsDep Finset.univ P := by
  intro x y h
  have hxy : x = y := funext fun i ↦ h i (Finset.mem_univ i)
  rw [hxy]

theorem IsDep.mono {k : ℕ} {α : Type*} {S T : Finset (Fin k)} {P : Set (Fin k → α)}
    (hST : S ⊆ T) (hP : IsDep S P) : IsDep T P :=
  fun x y h ↦ hP x y fun i hi ↦ h i (hST hi)

theorem IsDep.inter {k : ℕ} {α : Type*} {S : Finset (Fin k)} {P Q : Set (Fin k → α)}
    (hP : IsDep S P) (hQ : IsDep S Q) : IsDep S (P ∩ Q) :=
  fun x y h ↦ and_congr (hP x y h) (hQ x y h)

theorem IsDep.union {k : ℕ} {α : Type*} {S : Finset (Fin k)} {P Q : Set (Fin k → α)}
    (hP : IsDep S P) (hQ : IsDep S Q) : IsDep S (P ∪ Q) :=
  fun x y h ↦ or_congr (hP x y h) (hQ x y h)

theorem IsDep.compl {k : ℕ} {α : Type*} {S : Finset (Fin k)} {P : Set (Fin k → α)}
    (hP : IsDep S P) : IsDep S Pᶜ :=
  fun x y h ↦ not_congr (hP x y h)

theorem IsDep.sdiff {k : ℕ} {α : Type*} {S : Finset (Fin k)} {P Q : Set (Fin k → α)}
    (hP : IsDep S P) (hQ : IsDep S Q) : IsDep S (P \ Q) :=
  hP.inter hQ.compl

theorem isDep_biInter {k : ℕ} {α : Type*} {ι : Type*} {S : Finset (Fin k)}
    {I : Finset ι} {P : ι → Set (Fin k → α)} (hP : ∀ i ∈ I, IsDep S (P i)) :
    IsDep S (⋂ i ∈ I, P i) := by
  intro x y h
  simp only [Set.mem_iInter]
  exact forall₂_congr fun i hi ↦ hP i hi x y h

theorem isDep_biUnion {k : ℕ} {α : Type*} {ι : Type*} {S : Finset (Fin k)}
    {I : Finset ι} {P : ι → Set (Fin k → α)} (hP : ∀ i ∈ I, IsDep S (P i)) :
    IsDep S (⋃ i ∈ I, P i) := by
  intro x y h
  simp only [Set.mem_iUnion]
  exact exists₂_congr fun i hi ↦ hP i hi x y h

theorem empty_mem_internalAlgebra {k : ℕ} {N : ℕ → ℕ} (S : Finset (Fin k)) :
    ∅ ∈ internalAlgebra (N := N) S :=
  ⟨fun _ ↦ ∅, fun _ ↦ isDep_empty S, internalSet_empty.symm⟩

theorem univ_mem_internalAlgebra {k : ℕ} {N : ℕ → ℕ} (S : Finset (Fin k)) :
    Set.univ ∈ internalAlgebra (N := N) S :=
  ⟨fun _ ↦ Set.univ, fun _ ↦ isDep_univ S, internalSet_univ.symm⟩

theorem internalAlgebra_mono {k : ℕ} {N : ℕ → ℕ} {S T : Finset (Fin k)} (hST : S ⊆ T) :
    internalAlgebra (N := N) S ⊆ internalAlgebra (N := N) T := by
  rintro E ⟨A, hA, rfl⟩
  exact ⟨A, fun n ↦ (hA n).mono hST, rfl⟩

theorem mem_internalAlgebra_univ {k : ℕ} {N : ℕ → ℕ} (A : ∀ n, Set (Fin k → Fin (N n))) :
    internalSet A ∈ internalAlgebra (N := N) Finset.univ :=
  ⟨A, fun n ↦ isDep_of_univ (A n), rfl⟩

theorem isSetRing_internalAlgebra {k : ℕ} {N : ℕ → ℕ} (S : Finset (Fin k)) :
    IsSetRing (internalAlgebra (N := N) S) where
  empty_mem := empty_mem_internalAlgebra S
  union_mem := by
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨fun n ↦ A n ∪ B n, fun n ↦ (hA n).union (hB n), internalSet_union A B⟩
  sdiff_mem := by
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨fun n ↦ A n \ B n, fun n ↦ (hA n).sdiff (hB n), internalSet_sdiff A B⟩

theorem compl_mem_internalAlgebra {k : ℕ} {N : ℕ → ℕ} {S : Finset (Fin k)}
    {E : Set (UltraSpace k N)} (hE : E ∈ internalAlgebra S) : Eᶜ ∈ internalAlgebra S := by
  rcases hE with ⟨A, hA, rfl⟩
  exact ⟨fun n ↦ (A n)ᶜ, fun n ↦ (hA n).compl, internalSet_compl A⟩

theorem inter_mem_internalAlgebra {k : ℕ} {N : ℕ → ℕ} {S : Finset (Fin k)}
    {E F : Set (UltraSpace k N)} (hE : E ∈ internalAlgebra S) (hF : F ∈ internalAlgebra S) :
    E ∩ F ∈ internalAlgebra S :=
  (isSetRing_internalAlgebra S).inter_mem hE hF

/-- Countable saturation: any antitone sequence of internal sets with empty intersection
must already contain the empty set at some finite stage. -/
theorem exists_eq_empty_of_antitone_iInter_eq_empty {k : ℕ} {N : ℕ → ℕ}
    (hN : ∀ n, 0 < N n) {s : ℕ → Set (UltraSpace k N)}
    (hs_mem : ∀ j, s j ∈ internalAlgebra Finset.univ)
    (hs_anti : Antitone s) (hs_inter : (⋂ j, s j) = ∅) :
    ∃ j, s j = ∅ := by
  have : ∀ n (t : Fin k), Nonempty (StageType N k n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
  by_contra hne
  have hne' : ∀ j, s j ≠ ∅ := fun j hj ↦ hne ⟨j, hj⟩
  choose A _ hA_eq using hs_mem
  let E : ℕ → Set (LoebProduct.FullSpace (StageType N k) ultraFilter) :=
    fun j ↦ LoebProduct.intSet (StageType N k) ultraFilter Finset.univ (toCoordSet (A j))
  have hE_eq : ∀ j, E j = ofFull ⁻¹' s j := fun j ↦ by
    rw [hA_eq j, ofFull_preimage_internalSet]
  have hInt : ∀ j, LoebProduct.IsInternal (StageType N k) ultraFilter Finset.univ (E j) :=
    fun j ↦ LoebProduct.isInternal_intSet _ _ _ _
  have hFin : ∀ M : ℕ, (⋂ j ≤ M, E j).Nonempty := by
    intro M
    have hsM : (s M).Nonempty := Set.ne_empty_iff_nonempty.mp (hne' M)
    obtain ⟨x, hx⟩ := hsM
    refine ⟨toFull x, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
    rw [hE_eq j, Set.mem_preimage, ofFull_toFull]
    exact hs_anti hj hx
  obtain ⟨z, hz⟩ := LoebProduct.loeb_saturation (StageType N k) ultraFilter
    Nat.hyperfilter_le_atTop Finset.univ E hInt hFin
  have hmem : ofFull z ∈ ⋂ j, s j := by
    refine Set.mem_iInter.mpr fun j ↦ ?_
    have hzj : z ∈ E j := Set.mem_iInter.mp hz j
    rwa [hE_eq j] at hzj
  rw [hs_inter] at hmem
  exact hmem

end

/-! ### Section 2: Finite Probability, Ultralimits, and the Loeb Measure -/

public section

theorem finProb_nonneg {k n : ℕ} (A : Set (Fin k → Fin n)) : 0 ≤ finProb A := by
  unfold finProb
  positivity

theorem finProb_le_one {k n : ℕ} (hn : 0 < n) (A : Set (Fin k → Fin n)) : finProb A ≤ 1 := by
  unfold finProb
  have hpos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hn) k
  rw [div_le_one hpos]
  have hcard : A.ncard ≤ n ^ k := by
    calc A.ncard ≤ (Set.univ : Set (Fin k → Fin n)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ A) (Set.toFinite _)
      _ = Fintype.card (Fin k → Fin n) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      _ = n ^ k := by simp
  exact_mod_cast hcard

theorem finProb_mem_Icc {k n : ℕ} (hn : 0 < n) (A : Set (Fin k → Fin n)) :
    finProb A ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨finProb_nonneg A, finProb_le_one hn A⟩

@[simp]
theorem finProb_empty {k n : ℕ} : finProb (∅ : Set (Fin k → Fin n)) = 0 := by
  simp [finProb]

@[simp]
theorem finProb_univ {k n : ℕ} (hn : 0 < n) :
    finProb (Set.univ : Set (Fin k → Fin n)) = 1 := by
  unfold finProb
  have hpos : ((n : ℝ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hn.ne')
  have hcard : (Set.univ : Set (Fin k → Fin n)).ncard = n ^ k := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    simp
  rw [hcard, Nat.cast_pow, div_self hpos]

theorem finProb_union_of_disjoint {k n : ℕ} {A B : Set (Fin k → Fin n)} (h : Disjoint A B) :
    finProb (A ∪ B) = finProb A + finProb B := by
  unfold finProb
  rw [Set.ncard_union_eq h (Set.toFinite A) (Set.toFinite B), Nat.cast_add, add_div]

/-- Finite product independence for disjoint coordinate sets. -/
theorem finProb_inter_of_disjoint_dep {k n : ℕ} (hn : 0 < n) {S T : Finset (Fin k)}
    (hST : Disjoint S T) {A B : Set (Fin k → Fin n)} (hA : IsDep S A) (hB : IsDep T B) :
    finProb (A ∩ B) = finProb A * finProb B := by
  classical
  have hpos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hn) k
  let R : Finset (Fin k) := Finset.univ \ (S ∪ T)
  let eSplit : (Fin k → Fin n) ≃ (S → Fin n) × (T → Fin n) × (R → Fin n) :=
    { toFun := fun x ↦ (fun i ↦ x i.val, fun i ↦ x i.val, fun i ↦ x i.val)
      invFun := fun ⟨u, v, w⟩ i ↦
        if hiS : i ∈ S then u ⟨i, hiS⟩
        else if hiT : i ∈ T then v ⟨i, hiT⟩
        else w ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by simp [hiS, hiT]⟩⟩
      left_inv := fun x ↦ by
        funext i
        by_cases hiS : i ∈ S
        · simp [hiS]
        · by_cases hiT : i ∈ T
          · simp [hiS, hiT]
          · simp [hiS, hiT]
      right_inv := fun ⟨u, v, w⟩ ↦ by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext ⟨i, hi⟩; simp [hi]
        · funext ⟨i, hi⟩
          have hiS : i ∉ S := Finset.disjoint_right.mp hST hi
          simp [hiS, hi]
        · funext ⟨i, hi⟩
          have hnot : i ∉ S ∪ T := (Finset.mem_sdiff.mp hi).2
          have hiS : i ∉ S := fun h ↦ hnot (Finset.mem_union_left T h)
          have hiT : i ∉ T := fun h ↦ hnot (Finset.mem_union_right S h)
          simp [hiS, hiT] }
  let A_S : Set (S → Fin n) := {u | eSplit.symm (u, fun _ ↦ ⟨0, hn⟩, fun _ ↦ ⟨0, hn⟩) ∈ A}
  let B_T : Set (T → Fin n) := {v | eSplit.symm (fun _ ↦ ⟨0, hn⟩, v, fun _ ↦ ⟨0, hn⟩) ∈ B}
  have hmemA : ∀ x, x ∈ A ↔ (eSplit x).1 ∈ A_S := by
    intro x
    apply hA
    intro i hi
    change x i = (eSplit.symm ((eSplit x).1, fun _ ↦ ⟨0, hn⟩, fun _ ↦ ⟨0, hn⟩)) i
    simp [eSplit, hi]
  have hmemB : ∀ x, x ∈ B ↔ (eSplit x).2.1 ∈ B_T := by
    intro x
    apply hB
    intro i hi
    have hiS : i ∉ S := Finset.disjoint_right.mp hST hi
    change x i = (eSplit.symm (fun _ ↦ ⟨0, hn⟩, (eSplit x).2.1, fun _ ↦ ⟨0, hn⟩)) i
    simp [eSplit, hiS, hi]
  have hcard_eq : ∀ (P : Set (Fin k → Fin n))
      (Q : Set ((S → Fin n) × (T → Fin n) × (R → Fin n))),
      (∀ x, x ∈ P ↔ eSplit x ∈ Q) → P.ncard = Q.ncard := by
    intro P Q hPQ
    have hpre : P = eSplit ⁻¹' Q := Set.ext hPQ
    rw [hpre]
    have himg : eSplit '' (eSplit ⁻¹' Q) = Q := Set.image_preimage_eq Q eSplit.surjective
    rw [← Set.ncard_image_of_injective (eSplit ⁻¹' Q) eSplit.injective, himg]
  let U_R : Set (R → Fin n) := Set.univ
  have hcardA : A.ncard = A_S.ncard * (n ^ T.card * n ^ R.card) := by
    rw [hcard_eq A (A_S ×ˢ (Set.univ ×ˢ U_R)) (fun x ↦ by simp [hmemA x, U_R]),
      Set.ncard_prod, Set.ncard_prod]
    simp [U_R, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hcardB : B.ncard = n ^ S.card * (B_T.ncard * n ^ R.card) := by
    rw [hcard_eq B (Set.univ ×ˢ (B_T ×ˢ U_R)) (fun x ↦ by simp [hmemB x, U_R]),
      Set.ncard_prod, Set.ncard_prod]
    simp [U_R, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hcardAB : (A ∩ B).ncard = A_S.ncard * (B_T.ncard * n ^ R.card) := by
    rw [hcard_eq (A ∩ B) (A_S ×ˢ (B_T ×ˢ U_R))
        (fun x ↦ by simp [hmemA x, hmemB x, U_R]),
      Set.ncard_prod, Set.ncard_prod]
    simp [U_R, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hsum : S.card + T.card + R.card = k := by
    have hsub : S ∪ T ⊆ Finset.univ := Finset.subset_univ _
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hST] at h1
    change R.card + (S.card + T.card) = k at h1
    omega
  have hpow : (n : ℝ) ^ k = (n : ℝ) ^ S.card * (n : ℝ) ^ T.card * (n : ℝ) ^ R.card := by
    rw [← pow_add, ← pow_add, hsum]
  unfold finProb
  rw [hcardAB, hcardA, hcardB]
  push_cast
  have hne : (n : ℝ) ^ S.card * (n : ℝ) ^ T.card * (n : ℝ) ^ R.card ≠ 0 := by
    rw [← hpow]; exact hpos.ne'
  rw [hpow]
  field_simp [hne]

/-- Any sequence in a compact interval `[a, b]` converges along `ultraFilter` to its `limUnder`. -/
theorem tendsto_limUnder_ultraFilter {a b : ℝ} {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc a b) :
    Tendsto f (ultraFilter : Filter ℕ) (𝓝 (limUnder (ultraFilter : Filter ℕ) f)) ∧
      limUnder (ultraFilter : Filter ℕ) f ∈ Set.Icc a b := by
  have hle : ↑(ultraFilter.map f) ≤ 𝓟 (Set.Icc a b) := by
    rw [Filter.le_principal_iff]
    change ∀ᶠ n in (ultraFilter : Filter ℕ), f n ∈ Set.Icc a b
    exact Eventually.of_forall hf
  obtain ⟨l, hl_mem, hl_tend⟩ := isCompact_Icc.ultrafilter_le_nhds (ultraFilter.map f) hle
  have ht : Tendsto f (ultraFilter : Filter ℕ) (𝓝 l) := hl_tend
  have heq : limUnder (ultraFilter : Filter ℕ) f = l := ht.limUnder_eq
  rw [heq]
  exact ⟨ht, hl_mem⟩

private lemma finProb_toCoordSet {k : ℕ} {N : ℕ → ℕ}
    (A : ∀ n, Set (Fin k → Fin (N n))) (n : ℕ) :
    LoebProduct.finProb (StageType N k) Finset.univ n (toCoordSet A n) = finProb (A n) := by
  let e : LoebProduct.Coord (StageType N k) Finset.univ n ≃ (Fin k → Fin (N n)) :=
    { toFun := fun u i ↦ u ⟨i, Finset.mem_univ i⟩
      invFun := fun f i ↦ f i.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hpre : toCoordSet A n = e ⁻¹' A n := rfl
  have hncard : (toCoordSet A n).ncard = (A n).ncard := by
    rw [hpre, ← e.image_symm_eq_preimage]
    exact Set.ncard_image_of_injective _ e.symm.injective
  have hcard : Fintype.card (LoebProduct.Coord (StageType N k) Finset.univ n) = (N n) ^ k := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [LoebProduct.finProb_eq_div, hncard, hcard, Nat.cast_pow, finProb_def]

private lemma ofFull_surjective {k : ℕ} {N : ℕ → ℕ} :
    Function.Surjective (ofFull (k := k) (N := N)) :=
  fun x ↦ ⟨toFull x, ofFull_toFull x⟩

private lemma ofFull_measurable {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) :
    @Measurable (LoebProduct.FullSpace (StageType N k) ultraFilter) (UltraSpace k N)
      (@LoebProduct.instMeasurableSpaceSpace k (StageType N k) inferInstance
        (fun n _ ↦ ⟨⟨0, hN n⟩⟩) ultraFilter Finset.univ)
      (MeasurableSpace.generateFrom (internalAlgebra Finset.univ))
      ofFull := by
  have : ∀ n (t : Fin k), Nonempty (StageType N k n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
  refine @measurable_generateFrom _ _
    (@LoebProduct.instMeasurableSpaceSpace k (StageType N k) inferInstance
      this ultraFilter Finset.univ) _ _ ?_
  rintro _ ⟨A, _, rfl⟩
  rw [ofFull_preimage_internalSet]
  exact @LoebProduct.measurableSet_of_isInternal k (StageType N k) inferInstance this
    ultraFilter Finset.univ _ (LoebProduct.isInternal_intSet _ _ _ _)

/-- The `ℝ≥0∞`-valued Loeb premeasure on internal sets. -/
noncomputable def loebPremeasure {k : ℕ} {N : ℕ → ℕ}
    (E : Set (UltraSpace k N)) : ℝ≥0∞ := by
  classical
  exact if h : E ∈ internalAlgebra (N := N) Finset.univ then
    if hN : ∀ n, 0 < N n then
      letI : ∀ n (t : Fin k), Nonempty (StageType N k n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
      LoebProduct.loebPreVal (StageType N k) ultraFilter Finset.univ
        (LoebProduct.intSet (StageType N k) ultraFilter Finset.univ (toCoordSet h.choose))
    else 0
  else 0

theorem loebPremeasure_internalSet {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (A : ∀ n, Set (Fin k → Fin (N n))) :
    loebPremeasure (internalSet A) =
      ENNReal.ofReal (limUnder (ultraFilter : Filter ℕ) (fun n ↦ finProb (A n))) := by
  have : ∀ n (t : Fin k), Nonempty (StageType N k n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
  have hmem : internalSet A ∈ internalAlgebra (N := N) Finset.univ :=
    mem_internalAlgebra_univ A
  have hEq : internalSet hmem.choose = internalSet A := hmem.choose_spec.2.symm
  have hIntEq : LoebProduct.intSet (StageType N k) ultraFilter Finset.univ
      (toCoordSet hmem.choose) =
      LoebProduct.intSet (StageType N k) ultraFilter Finset.univ (toCoordSet A) := by
    rw [← ofFull_preimage_internalSet, ← ofFull_preimage_internalSet, hEq]
  have hval : loebPremeasure (internalSet A) =
      LoebProduct.loebPreVal (StageType N k) ultraFilter Finset.univ
        (LoebProduct.intSet (StageType N k) ultraFilter Finset.univ (toCoordSet A)) := by
    unfold loebPremeasure
    simp [hmem, hN, hIntEq]
  rw [hval, LoebProduct.loebPreVal_intSet]
  congr 1
  simp only [LoebProduct.ultralimIcc]
  exact congrArg (limUnder (ultraFilter : Filter ℕ)) (funext fun n ↦ finProb_toCoordSet A n)

/-- The Loeb premeasure packaged as an `AddContent` on `internalAlgebra Finset.univ`. -/
noncomputable def loebContent {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) :
    AddContent ℝ≥0∞ (internalAlgebra (k := k) (N := N) Finset.univ) :=
  let inst : ∀ n (t : Fin k), Nonempty (StageType N k n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
  { toFun := fun E ↦
      @LoebProduct.loebContent k (StageType N k) inferInstance inst ultraFilter Finset.univ
        (ofFull ⁻¹' E)
    empty' := by
      rw [Set.preimage_empty]
      exact addContent_empty
    sUnion' := by
      classical
      intro I hI hdisj hU
      let g : Set (UltraSpace k N) → Set (LoebProduct.FullSpace (StageType N k) ultraFilter) :=
        fun s ↦ ofFull ⁻¹' s
      have hI' : (↑(I.image g) :
          Set (Set (LoebProduct.FullSpace (StageType N k) ultraFilter))) ⊆
          {E | LoebProduct.IsInternal (StageType N k) ultraFilter Finset.univ E} := by
        intro E hE
        rw [Finset.mem_coe, Finset.mem_image] at hE
        rcases hE with ⟨s, hs, rfl⟩
        rcases hI hs with ⟨A, _, rfl⟩
        dsimp only [g]
        rw [ofFull_preimage_internalSet]
        exact LoebProduct.isInternal_intSet _ _ _ _
      have hdisj' : (↑(I.image g) :
          Set (Set (LoebProduct.FullSpace (StageType N k) ultraFilter))).PairwiseDisjoint id := by
        intro E₁ hE₁ E₂ hE₂ hne
        rw [Finset.mem_coe, Finset.mem_image] at hE₁ hE₂
        rcases hE₁ with ⟨s₁, hs₁, rfl⟩
        rcases hE₂ with ⟨s₂, hs₂, rfl⟩
        have hsne : s₁ ≠ s₂ := fun h ↦ hne (congrArg g h)
        exact (hdisj hs₁ hs₂ hsne).preimage ofFull
      have hpre : g (⋃₀ ↑I) = ⋃₀ (↑(I.image g) :
          Set (Set (LoebProduct.FullSpace (StageType N k) ultraFilter))) := by
        dsimp only [g]
        rw [Finset.coe_image, Set.sUnion_image, Set.preimage_sUnion]
      have hU' : ⋃₀ (↑(I.image g) :
          Set (Set (LoebProduct.FullSpace (StageType N k) ultraFilter))) ∈
          {E | LoebProduct.IsInternal (StageType N k) ultraFilter Finset.univ E} := by
        rw [← hpre]
        rcases hU with ⟨B, _, hB⟩
        dsimp only [g]
        rw [hB, ofFull_preimage_internalSet]
        exact LoebProduct.isInternal_intSet _ _ _ _
      have hsum := (@LoebProduct.loebContent k (StageType N k) inferInstance inst
        ultraFilter Finset.univ).sUnion' (I.image g) hI' hdisj' hU'
      have hinj : ∀ s₁ ∈ I, ∀ s₂ ∈ I, g s₁ = g s₂ → s₁ = s₂ :=
        fun _ _ _ _ h ↦ Set.preimage_injective.mpr ofFull_surjective h
      change (@LoebProduct.loebContent k (StageType N k) inferInstance inst
        ultraFilter Finset.univ) (g (⋃₀ ↑I)) = _
      rw [hpre]
      exact hsum.trans (Finset.sum_image hinj) }

theorem loebContent_internalSet {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (A : ∀ n, Set (Fin k → Fin (N n))) :
    loebContent hN (internalSet A) =
      ENNReal.ofReal (limUnder (ultraFilter : Filter ℕ) (fun n ↦ finProb (A n))) := by
  have : ∀ n (t : Fin k), Nonempty (StageType N k n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
  change @LoebProduct.loebContent k (StageType N k) inferInstance this ultraFilter Finset.univ
      (ofFull ⁻¹' internalSet A) = _
  rw [ofFull_preimage_internalSet, LoebProduct.loebContent_apply, LoebProduct.loebPreVal_intSet]
  congr 1
  simp only [LoebProduct.ultralimIcc]
  exact congrArg (limUnder (ultraFilter : Filter ℕ)) (funext fun n ↦ finProb_toCoordSet A n)

theorem loebContent_isSigmaSubadditive {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) :
    (loebContent (k := k) hN).IsSigmaSubadditive := by
  have : ∀ n (t : Fin k), Nonempty (StageType N k n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
  intro f hf hfU
  have hf' : ∀ i, LoebProduct.IsInternal (StageType N k) ultraFilter Finset.univ
      (ofFull ⁻¹' f i) := by
    intro i
    rcases hf i with ⟨A, _, hA⟩
    rw [hA, ofFull_preimage_internalSet]
    exact LoebProduct.isInternal_intSet _ _ _ _
  have hfU' : LoebProduct.IsInternal (StageType N k) ultraFilter Finset.univ
      (⋃ i, ofFull ⁻¹' f i) := by
    rcases hfU with ⟨B, _, hB⟩
    rw [← Set.preimage_iUnion, hB, ofFull_preimage_internalSet]
    exact LoebProduct.isInternal_intSet _ _ _ _
  have hsub := @LoebProduct.loebContent_isSigmaSubadditive k (StageType N k) inferInstance this
    ultraFilter Nat.hyperfilter_le_atTop Finset.univ (fun i ↦ ofFull ⁻¹' f i) hf' hfU'
  change @LoebProduct.loebContent k (StageType N k) inferInstance this ultraFilter Finset.univ
      (ofFull ⁻¹' (⋃ i, f i)) ≤
    ∑' i, @LoebProduct.loebContent k (StageType N k) inferInstance this ultraFilter Finset.univ
      (ofFull ⁻¹' f i)
  rw [Set.preimage_iUnion]
  exact hsub

/-- The Loeb $\sigma$-algebra on `UltraSpace k N`, generated by all internal sets. -/
@[expose, instance_reducible]
def loebMeasurableSpace (k : ℕ) (N : ℕ → ℕ) : MeasurableSpace (UltraSpace k N) :=
  MeasurableSpace.generateFrom (internalAlgebra Finset.univ)

instance instMeasurableSpaceUltraSpace {k : ℕ} {N : ℕ → ℕ} :
    MeasurableSpace (UltraSpace k N) :=
  loebMeasurableSpace k N

/-- The Loeb probability measure on `UltraSpace k N`, pushed forward from
`LoebProduct.loebFullMeasure`. -/
noncomputable def loebMeasure {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) :
    Measure (UltraSpace k N) :=
  let inst : ∀ n (t : Fin k), Nonempty (StageType N k n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
  @Measure.map _ _
    (@LoebProduct.instMeasurableSpaceSpace k (StageType N k) inferInstance inst
      ultraFilter Finset.univ)
    (loebMeasurableSpace k N)
    ofFull
    (@LoebProduct.loebFullMeasure k (StageType N k) inferInstance inst
      ultraFilter Nat.hyperfilter_le_atTop)

theorem loebMeasure_internalSet {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (A : ∀ n, Set (Fin k → Fin (N n))) :
    loebMeasure hN (internalSet A) =
      ENNReal.ofReal (limUnder (ultraFilter : Filter ℕ) (fun n ↦ finProb (A n))) := by
  have : ∀ n (t : Fin k), Nonempty (StageType N k n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
  have hmeas : MeasurableSet[loebMeasurableSpace k N] (internalSet A) :=
    MeasurableSpace.measurableSet_generateFrom (mem_internalAlgebra_univ A)
  rw [loebMeasure, Measure.map_apply (ofFull_measurable hN) hmeas, ofFull_preimage_internalSet]
  rw [@LoebProduct.loebMeasure_intSet k (StageType N k) inferInstance this
    ultraFilter Nat.hyperfilter_le_atTop Finset.univ]
  congr 1
  simp only [LoebProduct.ultralimIcc]
  exact congrArg (limUnder (ultraFilter : Filter ℕ)) (funext fun n ↦ finProb_toCoordSet A n)

theorem loebMeasure_internalSet_toReal {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (A : ∀ n, Set (Fin k → Fin (N n))) :
    (loebMeasure hN (internalSet A)).toReal =
      limUnder (ultraFilter : Filter ℕ) (fun n ↦ finProb (A n)) := by
  rw [loebMeasure_internalSet hN,
    ENNReal.toReal_ofReal (tendsto_limUnder_ultraFilter fun n ↦ finProb_mem_Icc (hN n) (A n)).2.1]

instance instIsProbabilityMeasureLoebMeasure {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) :
    IsProbabilityMeasure (loebMeasure (k := k) hN) := by
  constructor
  rw [← internalSet_univ, loebMeasure_internalSet hN]
  have h1 : (fun n ↦ finProb (Set.univ : Set (Fin k → Fin (N n)))) = fun _ ↦ (1 : ℝ) :=
    funext fun n ↦ finProb_univ (hN n)
  rw [h1, tendsto_const_nhds.limUnder_eq, ENNReal.ofReal_one]

/-- The coordinate sub-$\sigma$-algebra generated by `S`-dependent internal sets. -/
@[expose, instance_reducible]
def coordSigma {k : ℕ} {N : ℕ → ℕ} (S : Finset (Fin k)) :
    MeasurableSpace (UltraSpace k N) :=
  MeasurableSpace.generateFrom (internalAlgebra S)

/-- The lower-order sub-$\sigma$-algebra generated by internal sets depending on proper subsets
of `e`. -/
@[expose, instance_reducible]
def lowerSigma {k : ℕ} {N : ℕ → ℕ} (e : Finset (Fin k)) :
    MeasurableSpace (UltraSpace k N) :=
  MeasurableSpace.generateFrom (⋃ s ∈ e.ssubsets, internalAlgebra s)

theorem coordSigma_eq_generateFrom {k : ℕ} {N : ℕ → ℕ} (S : Finset (Fin k)) :
    coordSigma (N := N) S = MeasurableSpace.generateFrom (internalAlgebra S) := by
  rfl

theorem lowerSigma_eq_generateFrom {k : ℕ} {N : ℕ → ℕ} (e : Finset (Fin k)) :
    lowerSigma (N := N) e =
      MeasurableSpace.generateFrom (⋃ s ∈ e.ssubsets, internalAlgebra s) := by
  rfl

theorem coordSigma_mono {k : ℕ} {N : ℕ → ℕ} {S T : Finset (Fin k)} (hST : S ⊆ T) :
    coordSigma (N := N) S ≤ coordSigma (N := N) T :=
  MeasurableSpace.generateFrom_mono (internalAlgebra_mono hST)

theorem coordSigma_univ {k : ℕ} {N : ℕ → ℕ} :
    coordSigma (k := k) (N := N) Finset.univ = instMeasurableSpaceUltraSpace := by
  rfl

theorem coordSigma_le_ambient {k : ℕ} {N : ℕ → ℕ} (S : Finset (Fin k)) :
    coordSigma (N := N) S ≤ instMeasurableSpaceUltraSpace :=
  coordSigma_mono (Finset.subset_univ S)

theorem lowerSigma_le_coordSigma {k : ℕ} {N : ℕ → ℕ} (e : Finset (Fin k)) :
    lowerSigma (N := N) e ≤ coordSigma (N := N) e := by
  apply MeasurableSpace.generateFrom_le
  rintro E hE
  rw [Set.mem_iUnion₂] at hE
  rcases hE with ⟨s, hs, hEs⟩
  exact MeasurableSpace.measurableSet_generateFrom
    (internalAlgebra_mono (Finset.mem_ssubsets.mp hs).1 hEs)

theorem lowerSigma_le_ambient {k : ℕ} {N : ℕ → ℕ} (e : Finset (Fin k)) :
    lowerSigma (N := N) e ≤ instMeasurableSpaceUltraSpace :=
  (lowerSigma_le_coordSigma e).trans (coordSigma_le_ambient e)

theorem coordSigma_le_lowerSigma {k : ℕ} {N : ℕ → ℕ} {s e : Finset (Fin k)} (hse : s ⊂ e) :
    coordSigma (N := N) s ≤ lowerSigma (N := N) e := by
  apply MeasurableSpace.generateFrom_le
  intro E hE
  exact MeasurableSpace.measurableSet_generateFrom
    (Set.mem_iUnion₂.mpr ⟨s, Finset.mem_ssubsets.mpr hse, hE⟩)

theorem measurableSet_coordSigma_of_mem_internalAlgebra {k : ℕ} {N : ℕ → ℕ}
    {S : Finset (Fin k)} {E : Set (UltraSpace k N)} (hE : E ∈ internalAlgebra S) :
    MeasurableSet[coordSigma S] E :=
  MeasurableSpace.measurableSet_generateFrom hE

theorem measurableSet_of_mem_internalAlgebra {k : ℕ} {N : ℕ → ℕ}
    {S : Finset (Fin k)} {E : Set (UltraSpace k N)} (hE : E ∈ internalAlgebra S) :
    MeasurableSet E :=
  coordSigma_le_ambient S E (measurableSet_coordSigma_of_mem_internalAlgebra hE)

/-- Loeb measure factorizes on internal sets depending on disjoint coordinate sets. -/
theorem loebMeasure_inter_of_disjoint_internalAlgebra {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    {S T : Finset (Fin k)} (hST : Disjoint S T) {E F : Set (UltraSpace k N)}
    (hE : E ∈ internalAlgebra S) (hF : F ∈ internalAlgebra T) :
    (loebMeasure hN (E ∩ F)).toReal = (loebMeasure hN E).toReal * (loebMeasure hN F).toReal := by
  rcases hE with ⟨A, hA, rfl⟩
  rcases hF with ⟨B, hB, rfl⟩
  rw [internalSet_inter, loebMeasure_internalSet_toReal hN, loebMeasure_internalSet_toReal hN,
    loebMeasure_internalSet_toReal hN]
  have htA := (tendsto_limUnder_ultraFilter fun n ↦ finProb_mem_Icc (hN n) (A n)).1
  have htB := (tendsto_limUnder_ultraFilter fun n ↦ finProb_mem_Icc (hN n) (B n)).1
  have hprod : (fun n ↦ finProb (A n ∩ B n)) = fun n ↦ finProb (A n) * finProb (B n) :=
    funext fun n ↦ finProb_inter_of_disjoint_dep (hN n) hST (hA n) (hB n)
  rw [hprod]
  exact (htA.mul htB).limUnder_eq

end

end HypergraphRegularity.Loeb
