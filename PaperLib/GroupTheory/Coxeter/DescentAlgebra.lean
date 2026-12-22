module

public import PaperLib.GroupTheory.Coxeter.DoubleCoset
public import PaperLib.RepresentationTheory.HeckeAlgebra.ZeroHecke.NortonBasis

import Mathlib.Data.Finset.Powerset
import TauCeti.GroupTheory.Coxeter.Geometric.Sign

/-!
# Solomon's Descent Algebra of a Finite Coxeter System

For a finite Coxeter system `cs : CoxeterSystem M W` (`[Finite W]`) on a group `W` with simple
reflections indexed by `B` and any commutative semiring or ring `R`, this module develops:

* right ascent sets `cs.rightAscentSet w = {i : B | ¬ cs.IsRightDescent w i}` and right ascent
  classes `cs.rightAscentClass I = {w : W | cs.rightAscentSet w = I}`, complementary to
  `PaperLib.CoxeterSystem.rightDescentSet` and `PaperLib.CoxeterSystem.rightDescentClass`;
* minimal left coset sums `cs.minimalCosetSum R J = ∑_{w ∈ X_J} w` and right ascent class sums
  `cs.rightAscentSum R I = ∑_{w ∈ Y_I} w` in `MonoidAlgebra R W`, together with the inclusion
  formula `x_I = ∑_{I ⊆ J} y_J`, Möbius inversion `y_I = ∑_{I ⊆ J} (-1)^{|J \ I|} x_J`,
  longest-element specialization `y_∅ = w_0`, and linear independence of `{y_I}` (over any
  `CommSemiring R`) and `{x_J}` (over any `CommRing R`);
* Solomon's Mackey product bijection
  `X_I × X_J ≃ Σ d ∈ X_{J,I}, X_{K(J, I, d)}` and **Solomon's Mackey formula**
  `x_I * x_J = ∑_{d ∈ X_{J,I}} x_{K(J, I, d)}`, proving that the `R`-linear span of `{x_J}` is a
  unital subalgebra `cs.descentAlgebra R ≤ MonoidAlgebra R W` with canonical `R`-bases
  `cs.basisMinimalCosetSum R` and `cs.basisRightAscentSum R` over any `CommRing R`;
* a concrete non-vacuity and non-commutativity witness on `TauCeti.permCoxeterSystem 3`.

## Main declarations

* `CoxeterSystem.rightAscentSet`, `CoxeterSystem.rightAscentClass`: right ascent sets and classes.
* `CoxeterSystem.minimalCosetRepFinset`, `CoxeterSystem.rightAscentFinset`,
  `CoxeterSystem.minimalDoubleCosetRepFinset`, `CoxeterSystem.supersetFinset`: finite `Finset`
  carriers filtered from `[Finite W]`.
* `CoxeterSystem.minimalCosetSum`, `CoxeterSystem.rightAscentSum`: basis elements `x_J` and `y_I`.
* `CoxeterSystem.minimalCosetSum_eq_sum_rightAscentSum`,
  `CoxeterSystem.rightAscentSum_eq_sum_minimalCosetSum`,
  `CoxeterSystem.rightAscentSum_empty_eq_longestElement`,
  `CoxeterSystem.longestElement_eq_sum_minimalCosetSum`: triangular transitions and `w_0` formula.
* `CoxeterSystem.linearIndependent_rightAscentSum`,
  `CoxeterSystem.linearIndependent_minimalCosetSum`: `R`-linear independence of `{y_I}` and
  `{x_J}`.
* `CoxeterSystem.minimalCosetRepProdEquiv`, `CoxeterSystem.minimalCosetSum_mul_minimalCosetSum`:
  constructive Mackey bijection and Solomon's Mackey product formula.
* `CoxeterSystem.descentAlgebra`, `CoxeterSystem.basisMinimalCosetSum`,
  `CoxeterSystem.basisRightAscentSum`: Solomon's descent subalgebra and its two standard bases.

## References

* Hasan Arslan, *A New Approach to a Theorem of Eng*, arXiv:2001.04022 (2020) (source licensed
  under CC BY 4.0).
-/

public section

namespace CoxeterSystem

/-! ### Right ascent sets, right ascent classes, and finset carriers -/

section RightAscent

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **right ascent set** `ℛ(w) = {i : B | ¬ cs.IsRightDescent w i}` of `w : W`. -/
def rightAscentSet (w : W) : Set B := {i : B | ¬ cs.IsRightDescent w i}

/-- Definitional unfolding of `cs.rightAscentSet`. -/
theorem rightAscentSet_def (w : W) :
    cs.rightAscentSet w = {i : B | ¬ cs.IsRightDescent w i} := (rfl)

/-- Membership in `cs.rightAscentSet w` is the absence of a right descent at `i`. -/
@[simp, grind =]
theorem mem_rightAscentSet {w : W} {i : B} :
    i ∈ cs.rightAscentSet w ↔ ¬ cs.IsRightDescent w i := Iff.rfl

/-- The right ascent set of `w` is the complement of
`PaperLib.CoxeterSystem.rightDescentSet cs w`. -/
theorem rightAscentSet_eq_compl_rightDescentSet (w : W) :
    cs.rightAscentSet w = (PaperLib.CoxeterSystem.rightDescentSet cs w)ᶜ := by
  ext i
  rw [mem_rightAscentSet, Set.mem_compl_iff, PaperLib.CoxeterSystem.mem_rightDescentSet cs]

/-- The right ascent set of the identity element `1 : W` is `Set.univ`. -/
@[simp, grind =]
theorem rightAscentSet_one : cs.rightAscentSet 1 = Set.univ := by
  ext i
  simp [cs.isRightDescent_iff]

/-- The right ascent set of `cs.longestElement` in a finite Coxeter system is `∅`. -/
@[simp, grind =]
theorem rightAscentSet_longestElement [Finite W] :
    cs.rightAscentSet cs.longestElement = ∅ := by
  ext i
  have hdes : cs.IsRightDescent cs.longestElement i := by
    rw [← PaperLib.CoxeterSystem.mem_rightDescentSet cs,
      ← PaperLib.CoxeterSystem.parabolicLongestElement_univ cs,
      PaperLib.CoxeterSystem.rightDescentSet_parabolicLongestElement cs Set.univ]
    exact Set.mem_univ i
  simp [hdes]

/-- The **right-ascent class** `Y_I = {w : W | cs.rightAscentSet w = I}` attached to `I : Set B`. -/
def rightAscentClass (I : Set B) : Set W := {w : W | cs.rightAscentSet w = I}

/-- Definitional unfolding of `cs.rightAscentClass`. -/
theorem rightAscentClass_def (I : Set B) :
    cs.rightAscentClass I = {w : W | cs.rightAscentSet w = I} := (rfl)

/-- Membership in `cs.rightAscentClass I` is `cs.rightAscentSet w = I`. -/
@[simp, grind =]
theorem mem_rightAscentClass {I : Set B} {w : W} :
    w ∈ cs.rightAscentClass I ↔ cs.rightAscentSet w = I := Iff.rfl

/-- `cs.rightAscentClass I` coincides with `PaperLib.CoxeterSystem.rightDescentClass cs Iᶜ`. -/
theorem rightAscentClass_eq_rightDescentClass_compl (I : Set B) :
    cs.rightAscentClass I = PaperLib.CoxeterSystem.rightDescentClass cs Iᶜ := by
  ext w
  rw [mem_rightAscentClass, PaperLib.CoxeterSystem.mem_rightDescentClass cs,
    rightAscentSet_eq_compl_rightDescentSet, ← compl_inj_iff, compl_compl]

/-- Every right-ascent class in a finite Coxeter system is nonempty. -/
theorem rightAscentClass_nonempty [Finite W] (I : Set B) :
    (cs.rightAscentClass I).Nonempty := by
  rw [cs.rightAscentClass_eq_rightDescentClass_compl]
  exact PaperLib.CoxeterSystem.rightDescentClass_nonempty cs Iᶜ

/-- Distinct subsets of `B` have disjoint right-ascent classes. -/
theorem pairwise_disjoint_rightAscentClass :
    Pairwise (Function.onFun Disjoint cs.rightAscentClass) := by
  intro I J hIJ
  refine Set.disjoint_left.mpr fun w hwI hwJ ↦ hIJ (hwI.symm.trans hwJ)

/-- The right-ascent classes cover `W`. -/
theorem iUnion_rightAscentClass : (⋃ I : Set B, cs.rightAscentClass I) = Set.univ :=
  Set.eq_univ_of_forall fun w ↦ Set.mem_iUnion.mpr ⟨cs.rightAscentSet w, rfl⟩

/-- In a finite Coxeter system, `cs.rightAscentClass` is injective. -/
theorem rightAscentClass_injective [Finite W] : Function.Injective cs.rightAscentClass := by
  intro I J hIJ
  have h1 := cs.rightAscentClass_eq_rightDescentClass_compl I
  have h2 := cs.rightAscentClass_eq_rightDescentClass_compl J
  exact compl_injective
    (PaperLib.CoxeterSystem.rightDescentClass_injective cs (h1.symm.trans (hIJ.trans h2)))

/-- An element `w : W` is a minimal left coset representative of `cs.parabolic J` iff
`J ⊆ cs.rightAscentSet w`. -/
theorem isMinimalCosetRep_iff_subset_rightAscentSet {J : Set B} {w : W} :
    cs.IsMinimalCosetRep J w ↔ J ⊆ cs.rightAscentSet w := by
  rw [cs.isMinimalCosetRep_iff]
  rfl

/-- In a finite Coxeter system, `cs.rightAscentClass ∅` is `{cs.longestElement}`. -/
@[simp]
theorem rightAscentClass_empty [Finite W] :
    cs.rightAscentClass ∅ = {cs.longestElement} := by
  ext w
  rw [mem_rightAscentClass, Set.mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ cs.rightAscentSet_longestElement⟩
  have hdes : w ∈ PaperLib.CoxeterSystem.rightDescentClass cs Set.univ :=
    (PaperLib.CoxeterSystem.mem_rightDescentClass cs).mpr (by
      rw [← compl_compl (PaperLib.CoxeterSystem.rightDescentSet cs w),
        ← rightAscentSet_eq_compl_rightDescentSet, hw, Set.compl_empty])
  have hle : cs.LeftWeakLE (PaperLib.CoxeterSystem.descentMin cs Set.univ) w :=
    ((PaperLib.CoxeterSystem.mem_rightDescentClass_iff_leftWeakLE cs).mp hdes).1
  rw [PaperLib.CoxeterSystem.descentMin_def cs,
    PaperLib.CoxeterSystem.parabolicLongestElement_univ cs] at hle
  exact cs.longestElement_leftWeakLE_iff.mp hle

/-- In a Coxeter system, `cs.rightAscentClass Set.univ` is `{1}`. -/
@[simp]
theorem rightAscentClass_univ :
    cs.rightAscentClass Set.univ = {1} := by
  ext w
  rw [mem_rightAscentClass, Set.mem_singleton_iff]
  refine ⟨fun hw ↦ by_contra fun hw1 ↦ ?_, fun h ↦ h ▸ cs.rightAscentSet_one⟩
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw1
  have : i ∈ cs.rightAscentSet w := hw ▸ Set.mem_univ i
  exact this hi

end RightAscent

section FinsetCarriers

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Finite W]

include cs in
private lemma finite_index_local : Finite B :=
  Finite.of_injective cs.simple cs.simple_injective

/-- The finite set `X_J` of minimal left coset representatives of `cs.parabolic J`. -/
noncomputable def minimalCosetRepFinset (J : Set B) : Finset W := by
  classical
  let _ := Fintype.ofFinite W
  exact Finset.univ.filter (fun w ↦ cs.IsMinimalCosetRep J w)

/-- Definitional unfolding of `cs.minimalCosetRepFinset`. -/
theorem minimalCosetRepFinset_def (J : Set B) :
    cs.minimalCosetRepFinset J =
      let _ := Classical.decPred (cs.IsMinimalCosetRep J)
      let _ := Fintype.ofFinite W
      Finset.univ.filter (fun w ↦ cs.IsMinimalCosetRep J w) := by
  classical
  simp only [minimalCosetRepFinset]

/-- Membership in `cs.minimalCosetRepFinset J` is `cs.IsMinimalCosetRep J w`. -/
@[simp, grind =]
theorem mem_minimalCosetRepFinset {J : Set B} {w : W} :
    w ∈ cs.minimalCosetRepFinset J ↔ cs.IsMinimalCosetRep J w := by
  classical
  let _ := Fintype.ofFinite W
  simp [minimalCosetRepFinset]

/-- `1 : W` belongs to `cs.minimalCosetRepFinset J` for every `J : Set B`. -/
theorem one_mem_minimalCosetRepFinset (J : Set B) : 1 ∈ cs.minimalCosetRepFinset J :=
  cs.mem_minimalCosetRepFinset.mpr (cs.isMinimalCosetRep_one J)

/-- `cs.minimalCosetRepFinset Set.univ` is `{1}`. -/
@[simp]
theorem minimalCosetRepFinset_univ : cs.minimalCosetRepFinset Set.univ = {1} := by
  ext w
  rw [mem_minimalCosetRepFinset, Finset.mem_singleton,
    cs.isMinimalCosetRep_iff_subset_rightAscentSet, Set.univ_subset_iff]
  have hw := Set.ext_iff.mp cs.rightAscentClass_univ w
  simpa only [mem_rightAscentClass, Set.mem_singleton_iff] using hw

/-- `cs.minimalCosetRepFinset ∅` contains every element of `W`. -/
theorem mem_minimalCosetRepFinset_empty (w : W) : w ∈ cs.minimalCosetRepFinset ∅ := by
  simp

/-- The index formula `|X_J| * |W_J| = |W|`. -/
theorem card_minimalCosetRepFinset_mul_card_parabolic (J : Set B) :
    (cs.minimalCosetRepFinset J).card * Nat.card (cs.parabolic J) = Nat.card W := by
  classical
  let _ := Fintype.ofFinite W
  have h1 : (cs.minimalCosetRepFinset J).card = Nat.card {u : W // cs.IsMinimalCosetRep J u} := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype (cs.minimalCosetRepFinset J)
      fun _ ↦ cs.mem_minimalCosetRepFinset).symm
  rw [h1, ← Nat.card_prod]
  exact Nat.card_congr (cs.minimalCosetRepProdParabolicEquiv J)

/-- The finite set `Y_I` of elements of `W` with right ascent set `I`. -/
noncomputable def rightAscentFinset (I : Set B) : Finset W := by
  classical
  let _ := Fintype.ofFinite W
  exact Finset.univ.filter (fun w ↦ cs.rightAscentSet w = I)

/-- Definitional unfolding of `cs.rightAscentFinset`. -/
theorem rightAscentFinset_def (I : Set B) :
    cs.rightAscentFinset I =
      let _ := Classical.decPred (· ∈ cs.rightAscentClass I)
      let _ := Fintype.ofFinite W
      Finset.univ.filter (fun w ↦ cs.rightAscentSet w = I) := by
  classical
  simp only [rightAscentFinset]

/-- Membership in `cs.rightAscentFinset I` is `cs.rightAscentSet w = I`. -/
@[simp, grind =]
theorem mem_rightAscentFinset {I : Set B} {w : W} :
    w ∈ cs.rightAscentFinset I ↔ cs.rightAscentSet w = I := by
  classical
  let _ := Fintype.ofFinite W
  simp [rightAscentFinset]

/-- Every right-ascent finset `cs.rightAscentFinset I` is nonempty. -/
theorem rightAscentFinset_nonempty (I : Set B) : (cs.rightAscentFinset I).Nonempty := by
  obtain ⟨w, hw⟩ := cs.rightAscentClass_nonempty I
  exact ⟨w, cs.mem_rightAscentFinset.mpr hw⟩

/-- Distinct subsets of `B` have disjoint `rightAscentFinset`s. -/
theorem pairwise_disjoint_rightAscentFinset :
    Pairwise (Function.onFun Disjoint cs.rightAscentFinset) := by
  intro I J hIJ
  refine Finset.disjoint_left.mpr fun w hwI hwJ ↦ hIJ ?_
  rw [mem_rightAscentFinset] at hwI hwJ
  exact hwI.symm.trans hwJ

/-- `cs.rightAscentFinset ∅` is `{cs.longestElement}`. -/
@[simp]
theorem rightAscentFinset_empty : cs.rightAscentFinset ∅ = {cs.longestElement} := by
  ext w
  rw [mem_rightAscentFinset, Finset.mem_singleton]
  have hw := Set.ext_iff.mp cs.rightAscentClass_empty w
  simpa only [mem_rightAscentClass, Set.mem_singleton_iff] using hw

/-- `cs.rightAscentFinset Set.univ` is `{1}`. -/
@[simp]
theorem rightAscentFinset_univ : cs.rightAscentFinset Set.univ = {1} := by
  ext w
  rw [mem_rightAscentFinset, Finset.mem_singleton]
  have hw := Set.ext_iff.mp cs.rightAscentClass_univ w
  simpa only [mem_rightAscentClass, Set.mem_singleton_iff] using hw

/-- The finite set `X_{I, J}` of `(I, J)`-minimal double-coset representatives. -/
noncomputable def minimalDoubleCosetRepFinset (I J : Set B) : Finset W := by
  classical
  let _ := Fintype.ofFinite W
  exact Finset.univ.filter (fun w ↦ cs.IsMinimalDoubleCosetRep I J w)

/-- Definitional unfolding of `cs.minimalDoubleCosetRepFinset`. -/
theorem minimalDoubleCosetRepFinset_def (I J : Set B) :
    cs.minimalDoubleCosetRepFinset I J =
      let _ := Classical.decPred (cs.IsMinimalDoubleCosetRep I J)
      let _ := Fintype.ofFinite W
      Finset.univ.filter (fun w ↦ cs.IsMinimalDoubleCosetRep I J w) := by
  classical
  simp only [minimalDoubleCosetRepFinset]

/-- Membership in `cs.minimalDoubleCosetRepFinset I J` is `cs.IsMinimalDoubleCosetRep I J w`. -/
@[simp, grind =]
theorem mem_minimalDoubleCosetRepFinset {I J : Set B} {w : W} :
    w ∈ cs.minimalDoubleCosetRepFinset I J ↔ cs.IsMinimalDoubleCosetRep I J w := by
  classical
  let _ := Fintype.ofFinite W
  simp [minimalDoubleCosetRepFinset]

/-- `1 : W` belongs to `cs.minimalDoubleCosetRepFinset I J`. -/
theorem one_mem_minimalDoubleCosetRepFinset (I J : Set B) :
    1 ∈ cs.minimalDoubleCosetRepFinset I J :=
  cs.mem_minimalDoubleCosetRepFinset.mpr (cs.isMinimalDoubleCosetRep_one I J)

/-- The cardinality of `cs.minimalDoubleCosetRepFinset I J` equals `Nat.card (W_I \ W / W_J)`. -/
theorem card_minimalDoubleCosetRepFinset (I J : Set B) :
    (cs.minimalDoubleCosetRepFinset I J).card =
      Nat.card (DoubleCoset.Quotient (cs.parabolic I : Set W) (cs.parabolic J)) := by
  classical
  let _ := Fintype.ofFinite W
  rw [← Nat.card_congr (cs.doubleCosetQuotientEquiv I J), Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype (cs.minimalDoubleCosetRepFinset I J)
    fun _ ↦ cs.mem_minimalDoubleCosetRepFinset).symm

include cs in
/-- The finite set of all subsets `J : Set B` containing `I`. -/
noncomputable def supersetFinset (I : Set B) : Finset (Set B) := by
  classical
  have := Finite.of_injective cs.simple cs.simple_injective
  let _ := Fintype.ofFinite (Set B)
  exact Finset.univ.filter (fun J : Set B ↦ I ⊆ J)

/-- Definitional unfolding of `cs.supersetFinset`. -/
theorem supersetFinset_def (I : Set B) :
    cs.supersetFinset I =
      let _ := Finite.of_injective cs.simple cs.simple_injective
      let _ := Fintype.ofFinite (Set B)
      let _ := Classical.decPred (fun J : Set B ↦ I ⊆ J)
      Finset.univ.filter (fun J : Set B ↦ I ⊆ J) := by
  classical
  simp only [supersetFinset]

/-- Membership in `cs.supersetFinset I` is `I ⊆ J`. -/
@[simp, grind =]
theorem mem_supersetFinset {I J : Set B} : J ∈ cs.supersetFinset I ↔ I ⊆ J := by
  classical
  have := Finite.of_injective cs.simple cs.simple_injective
  let _ := Fintype.ofFinite (Set B)
  simp [supersetFinset]

/-- Every set `I : Set B` belongs to `cs.supersetFinset I`. -/
theorem self_mem_supersetFinset (I : Set B) : I ∈ cs.supersetFinset I :=
  cs.mem_supersetFinset.mpr Set.Subset.rfl

/-- `cs.minimalCosetRepFinset I` decomposes as the disjoint union of `cs.rightAscentFinset J`
over all `J ⊇ I`. -/
theorem minimalCosetRepFinset_eq_biUnion_rightAscentFinset (I : Set B) :
    cs.minimalCosetRepFinset I =
      let _ := Classical.decEq W
      (cs.supersetFinset I).biUnion cs.rightAscentFinset := by
  classical
  ext w
  rw [mem_minimalCosetRepFinset, cs.isMinimalCosetRep_iff_subset_rightAscentSet,
    Finset.mem_biUnion]
  simp only [mem_supersetFinset, mem_rightAscentFinset]
  exact ⟨fun h ↦ ⟨cs.rightAscentSet w, h, rfl⟩, fun ⟨J, hIJ, hwJ⟩ ↦ hwJ ▸ hIJ⟩

end FinsetCarriers

/-! ### Minimal coset sums, right ascent sums, Möbius inversion, and independence -/

section DescentBasisElements

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **minimal coset sum** `x_J = ∑_{w ∈ X_J} w` in the group algebra `MonoidAlgebra R W`. -/
noncomputable def minimalCosetSum (R : Type*) [CommSemiring R] [Finite W] (J : Set B) :
    MonoidAlgebra R W :=
  ∑ w ∈ cs.minimalCosetRepFinset J, MonoidAlgebra.single w (1 : R)

/-- Definitional unfolding of `cs.minimalCosetSum`. -/
theorem minimalCosetSum_def (R : Type*) [CommSemiring R] [Finite W] (J : Set B) :
    cs.minimalCosetSum R J =
      ∑ w ∈ cs.minimalCosetRepFinset J, MonoidAlgebra.single w (1 : R) := (rfl)

/-- The coefficient of `w : W` in `cs.minimalCosetSum R J` is `1` if `cs.IsMinimalCosetRep J w`
and `0` otherwise. -/
theorem minimalCosetSum_coeff (R : Type*) [CommSemiring R] [Finite W] (J : Set B) (w : W) :
    let _ := Classical.decPred (cs.IsMinimalCosetRep J)
    (cs.minimalCosetSum R J).coeff w = if cs.IsMinimalCosetRep J w then (1 : R) else 0 := by
  classical
  rw [minimalCosetSum_def, MonoidAlgebra.coeff_sum]
  simp only [MonoidAlgebra.coeff_single, sum_apply, Finsupp.single_apply]
  simp [cs.mem_minimalCosetRepFinset]

/-- `cs.minimalCosetSum R Set.univ` is the multiplicative identity `1` in `MonoidAlgebra R W`. -/
@[simp]
theorem minimalCosetSum_univ (R : Type*) [CommSemiring R] [Finite W] :
    cs.minimalCosetSum R Set.univ = 1 := by
  rw [minimalCosetSum_def, cs.minimalCosetRepFinset_univ, Finset.sum_singleton]
  rfl

/-- The **right ascent class sum** `y_I = ∑_{w ∈ Y_I} w` in `MonoidAlgebra R W`. -/
noncomputable def rightAscentSum (R : Type*) [CommSemiring R] [Finite W] (I : Set B) :
    MonoidAlgebra R W :=
  ∑ w ∈ cs.rightAscentFinset I, MonoidAlgebra.single w (1 : R)

/-- Definitional unfolding of `cs.rightAscentSum`. -/
theorem rightAscentSum_def (R : Type*) [CommSemiring R] [Finite W] (I : Set B) :
    cs.rightAscentSum R I =
      ∑ w ∈ cs.rightAscentFinset I, MonoidAlgebra.single w (1 : R) := (rfl)

/-- The coefficient of `w : W` in `cs.rightAscentSum R I` is `1` if `cs.rightAscentSet w = I`
and `0` otherwise. -/
theorem rightAscentSum_coeff (R : Type*) [CommSemiring R] [Finite W] (I : Set B) (w : W) :
    let _ := Classical.dec (cs.rightAscentSet w = I)
    (cs.rightAscentSum R I).coeff w = if cs.rightAscentSet w = I then (1 : R) else 0 := by
  classical
  rw [rightAscentSum_def, MonoidAlgebra.coeff_sum]
  simp only [MonoidAlgebra.coeff_single, sum_apply, Finsupp.single_apply]
  simp [cs.mem_rightAscentFinset]

/-- `cs.rightAscentSum R Set.univ` is the multiplicative identity `1`. -/
@[simp]
theorem rightAscentSum_univ (R : Type*) [CommSemiring R] [Finite W] :
    cs.rightAscentSum R Set.univ = 1 := by
  rw [rightAscentSum_def, cs.rightAscentFinset_univ, Finset.sum_singleton]
  rfl

/-- `cs.rightAscentSum R ∅` is `MonoidAlgebra.single cs.longestElement 1`. -/
@[simp]
theorem rightAscentSum_empty_eq_longestElement (R : Type*) [CommSemiring R] [Finite W] :
    cs.rightAscentSum R ∅ = MonoidAlgebra.single cs.longestElement 1 := by
  rw [rightAscentSum_def, cs.rightAscentFinset_empty, Finset.sum_singleton]

/-- Inclusion identity `x_I = ∑_{I ⊆ J} y_J`. -/
theorem minimalCosetSum_eq_sum_rightAscentSum (R : Type*) [CommSemiring R] [Finite W]
    (I : Set B) :
    cs.minimalCosetSum R I = ∑ J ∈ cs.supersetFinset I, cs.rightAscentSum R J := by
  classical
  rw [minimalCosetSum_def, cs.minimalCosetRepFinset_eq_biUnion_rightAscentFinset]
  rw [Finset.sum_biUnion]
  · rfl
  · intro J _ K _ hJK
    exact cs.pairwise_disjoint_rightAscentFinset hJK

private lemma sum_powerset_neg_one_pow {α R : Type*} [CommRing R] [DecidableEq α]
    (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : R) ^ t.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg :
          ∑ t ∈ s.powerset.image (insert a), (-1 : R) ^ t.card =
            ∑ t ∈ s.powerset, -((-1 : R) ^ t.card) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hat : a ∉ t := fun h ↦ has (Finset.mem_powerset.mp ht h)
          rw [Finset.card_insert_of_notMem hat, pow_succ', neg_one_mul]
        · intro x hx y hy hxy
          have hax : a ∉ x := fun h ↦ has (Finset.mem_powerset.mp hx h)
          have hay : a ∉ y := fun h ↦ has (Finset.mem_powerset.mp hy h)
          have h1 := congrArg (fun u ↦ Finset.erase u a) hxy
          simpa [Finset.erase_insert hax, Finset.erase_insert hay] using h1
      rw [himg, Finset.sum_neg_distrib, add_neg_cancel,
        ite_eq_right (Finset.insert_nonempty a s).ne_empty]
    · refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
      rw [Finset.mem_image] at ht₂
      obtain ⟨u, _, rfl⟩ := ht₂
      exact has (Finset.mem_powerset.mp ht₁ (Finset.mem_insert_self a u))

/-- **Möbius inversion on the Boolean lattice of subsets of `B`**:
`y_I = ∑_{I ⊆ J} (-1)^{|J \ I|} • x_J`. -/
theorem rightAscentSum_eq_sum_minimalCosetSum (R : Type*) [CommRing R] [Finite W]
    (I : Set B) :
    cs.rightAscentSum R I =
      ∑ J ∈ cs.supersetFinset I, ((-1 : R) ^ (J \ I).ncard) • cs.minimalCosetSum R J := by
  classical
  have := finite_index_local cs
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite (Set B)
  have hexp :
      ∑ J ∈ cs.supersetFinset I, ((-1 : R) ^ (J \ I).ncard) • cs.minimalCosetSum R J =
        ∑ J ∈ cs.supersetFinset I,
          ∑ K ∈ cs.supersetFinset J, ((-1 : R) ^ (J \ I).ncard) • cs.rightAscentSum R K := by
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [cs.minimalCosetSum_eq_sum_rightAscentSum R J, Finset.smul_sum]
  rw [hexp]
  have hswap :
      ∑ J ∈ cs.supersetFinset I,
          ∑ K ∈ cs.supersetFinset J, ((-1 : R) ^ (J \ I).ncard) • cs.rightAscentSum R K =
        ∑ K ∈ cs.supersetFinset I,
          (∑ J ∈ (cs.supersetFinset I).filter (fun J ↦ J ⊆ K), (-1 : R) ^ (J \ I).ncard) •
            cs.rightAscentSum R K := by
    have hs1 (J : Set B) (hIJ : J ∈ cs.supersetFinset I) :
        ∑ K ∈ cs.supersetFinset J, ((-1 : R) ^ (J \ I).ncard) • cs.rightAscentSum R K =
          ∑ K ∈ cs.supersetFinset I,
            if J ⊆ K then ((-1 : R) ^ (J \ I).ncard) • cs.rightAscentSum R K else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext K
      simp only [mem_supersetFinset, Finset.mem_filter]
      exact ⟨fun hJK ↦ ⟨(cs.mem_supersetFinset.mp hIJ).trans hJK, hJK⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl hs1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_smul]
  rw [hswap]
  have hinner : ∀ K ∈ cs.supersetFinset I,
      (∑ J ∈ (cs.supersetFinset I).filter (fun J ↦ J ⊆ K), (-1 : R) ^ (J \ I).ncard) •
          cs.rightAscentSum R K =
        if K = I then cs.rightAscentSum R K else 0 := by
    intro K hIK
    have hIK' : I ⊆ K := cs.mem_supersetFinset.mp hIK
    let T : Finset B := (K \ I).toFinset
    have hbij :
        ∑ J ∈ (cs.supersetFinset I).filter (fun J ↦ J ⊆ K), (-1 : R) ^ (J \ I).ncard =
          ∑ t ∈ T.powerset, (-1 : R) ^ t.card := by
      refine Finset.sum_bij (fun J _ ↦ (J \ I).toFinset) ?_ ?_ ?_ ?_
      · intro J hJ
        simp only [Finset.mem_filter, mem_supersetFinset] at hJ
        rw [Finset.mem_powerset]
        intro b hb
        simp only [T, Set.mem_toFinset, Set.mem_sdiff] at hb ⊢
        exact ⟨hJ.2 hb.1, hb.2⟩
      · intro J₁ hJ₁ J₂ hJ₂ hEq
        simp only [Finset.mem_filter, mem_supersetFinset] at hJ₁ hJ₂
        have hEqSet : J₁ \ I = J₂ \ I := by
          ext x
          have hx := Finset.ext_iff.mp hEq x
          simpa only [Set.mem_toFinset] using hx
        have hd₁ := Set.sdiff_union_of_subset hJ₁.1
        have hd₂ := Set.sdiff_union_of_subset hJ₂.1
        rw [← hd₁, ← hd₂, hEqSet]
      · intro t ht
        rw [Finset.mem_powerset] at ht
        refine ⟨I ∪ (t : Set B), ?_, ?_⟩
        · simp only [Finset.mem_filter, mem_supersetFinset, Set.union_subset_iff]
          refine ⟨Set.subset_union_left, hIK', fun b hb ↦ ?_⟩
          have hbT := ht hb
          simp only [T, Set.mem_toFinset, Set.mem_sdiff] at hbT
          exact hbT.1
        · ext b
          simp only [Set.mem_toFinset, Set.mem_sdiff, Set.mem_union, Finset.mem_coe]
          constructor
          · rintro ⟨hb | hb, hnbI⟩
            · exact absurd hb hnbI
            · exact hb
          · intro hb
            have hbT := ht hb
            simp only [T, Set.mem_toFinset, Set.mem_sdiff] at hbT
            exact ⟨Or.inr hb, hbT.2⟩
      · intro J _
        rw [Set.ncard_eq_toFinset_card']
    rw [hbij, sum_powerset_neg_one_pow]
    have hTEq : T = ∅ ↔ K = I := by
      rw [← Finset.coe_eq_empty, Set.coe_toFinset, Set.sdiff_eq_empty]
      exact ⟨fun hKI ↦ hKI.antisymm hIK', fun hEq ↦ hEq.le⟩
    split_ifs with hT hK₁ hK₂
    · rw [one_smul]
    · exact absurd (hTEq.mp hT) hK₁
    · exact absurd (hTEq.mpr hK₂) hT
    · rw [zero_smul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h ↦ absurd (cs.self_mem_supersetFinset I) h)]

/-- Alternating sum formula for the longest element `w_0` in `MonoidAlgebra R W`:
`w_0 = ∑_{J ⊆ B} (-1)^{|J|} • x_J`. -/
theorem longestElement_eq_sum_minimalCosetSum (R : Type*) [CommRing R] [Finite W] :
    MonoidAlgebra.single cs.longestElement (1 : R) =
      ∑ J ∈ cs.supersetFinset ∅, ((-1 : R) ^ J.ncard) • cs.minimalCosetSum R J := by
  have h := cs.rightAscentSum_eq_sum_minimalCosetSum R ∅
  rw [cs.rightAscentSum_empty_eq_longestElement] at h
  simpa [Set.sdiff_empty] using h

/-- Over any commutative semiring `R`, the right-ascent class sums `cs.rightAscentSum R` are
`R`-linearly independent in `MonoidAlgebra R W`. -/
theorem linearIndependent_rightAscentSum (R : Type*) [CommSemiring R] [Finite W] :
    LinearIndependent R (cs.rightAscentSum R) := by
  classical
  rw [linearIndependent_iffₛ]
  intro l₁ l₂ hEq
  ext I
  obtain ⟨w, hw⟩ := cs.rightAscentClass_nonempty I
  have hev := congrArg (fun f : MonoidAlgebra R W ↦ f.coeff w) hEq
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, MonoidAlgebra.coeff_sum,
    sum_apply, MonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul] at hev
  have hterm (l : Set B →₀ R) :
      (∑ J ∈ l.support, l J * (cs.rightAscentSum R J).coeff w) = l I := by
    have hpt : ∀ J ∈ l.support,
        l J * (cs.rightAscentSum R J).coeff w = if J = I then l J else 0 := by
      intro J _
      rw [cs.rightAscentSum_coeff R J w]
      rw [cs.mem_rightAscentClass.mp hw]
      by_cases hJI : J = I
      · subst hJI; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
      · rw [ite_eq_right (Ne.symm hJI), ite_eq_right hJI, mul_zero]
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hI).symm
  rwa [hterm l₁, hterm l₂] at hev

/-- Over any commutative ring `R`, the minimal coset sums `cs.minimalCosetSum R` are
`R`-linearly independent in `MonoidAlgebra R W`. -/
theorem linearIndependent_minimalCosetSum (R : Type*) [CommRing R] [Finite W] :
    LinearIndependent R (cs.minimalCosetSum R) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc
  by_contra hne
  push Not at hne
  have hne' : (s.filter fun J ↦ c J ≠ 0).Nonempty := by
    obtain ⟨I, hIs, hcI⟩ := hne
    exact ⟨I, Finset.mem_filter.mpr ⟨hIs, hcI⟩⟩
  obtain ⟨I, hIf, hmin⟩ := (s.filter fun J ↦ c J ≠ 0).exists_min_image Set.ncard hne'
  obtain ⟨hIs, hcI⟩ := Finset.mem_filter.mp hIf
  obtain ⟨w, hw⟩ := cs.rightAscentClass_nonempty I
  have hw_eval := congrArg (fun f : MonoidAlgebra R W ↦ f.coeff w) hc
  simp only [MonoidAlgebra.coeff_zero, MonoidAlgebra.coeff_sum, sum_apply,
    MonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hw_eval
  have hterm : ∀ J ∈ s, c J * (cs.minimalCosetSum R J).coeff w = if J = I then c I else 0 := by
    intro J hJs
    by_cases hJI : J = I
    · subst hJI
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), cs.minimalCosetSum_coeff]
      have hminw : cs.IsMinimalCosetRep J w :=
        cs.isMinimalCosetRep_iff_subset_rightAscentSet.mpr (cs.mem_rightAscentClass.mp hw).ge
      rw [ite_eq_left hminw, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hJI)]
      by_cases hcJ : c J = 0
      · rw [hcJ, zero_mul]
      · rw [cs.minimalCosetSum_coeff]
        have hnot : ¬ cs.IsMinimalCosetRep J w := by
          intro hminw
          have hsub : J ⊆ I := by
            rw [cs.isMinimalCosetRep_iff_subset_rightAscentSet, cs.mem_rightAscentClass.mp hw]
              at hminw
            exact hminw
          have hcard := hmin J (Finset.mem_filter.mpr ⟨hJs, hcJ⟩)
          have hfin : I.Finite := by
            have := finite_index_local cs
            exact Set.toFinite I
          exact hJI (Set.eq_of_subset_of_ncard_le hsub hcard hfin)
        rw [ite_eq_right hnot, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h ↦ absurd hIs h)] at hw_eval
  exact hcI hw_eval

end DescentBasisElements

/-! ### Constructive Mackey bijection and Solomon's Mackey formula -/

section MackeyFormula

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- If `d` is `(J, I)`-minimal, then `z * d⁻¹` is `cs.kilmoyerSet J I d`-minimal if and only if
`z` is `cs.kilmoyerSet I J d⁻¹`-minimal. -/
theorem isMinimalCosetRep_mul_inv_iff_of_isMinimalDoubleCosetRep {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep J I d) (z : W) :
    cs.IsMinimalCosetRep (cs.kilmoyerSet J I d) (z * d⁻¹) ↔
      cs.IsMinimalCosetRep (cs.kilmoyerSet I J d⁻¹) z := by
  have hroot : ∀ j : cs.kilmoyerSet J I d,
      cs.geometricRepresentation d⁻¹ (Finsupp.single j.val 1) =
        Finsupp.single (cs.kilmoyerEquiv hd j).val 1 := by
    intro j
    set i := (cs.kilmoyerEquiv hd j).val
    have hsi : cs.simple i = d⁻¹ * cs.simple j.val * d :=
      cs.simple_kilmoyerEquiv_apply hd j
    set v : B →₀ ℝ := cs.geometricRepresentation d⁻¹ (Finsupp.single j.val 1)
    have hv_root : v ∈ cs.geometricRoots :=
      cs.mem_geometricRoots.mpr ⟨d⁻¹, j.val, rfl⟩
    have hv_neg : M.geometricReflection i v = -v := by
      rw [← cs.geometricRepresentation_simple, ← mul_apply_eq_comp, ← map_mul, hsi]
      simp only [v, mul_assoc, mul_inv_cancel, mul_one, map_mul, mul_apply_eq_comp,
        cs.geometricRepresentation_simple, M.geometricReflection_apply_single_self, map_neg]
    have hv_supp : ∀ k, k ≠ i → v k = 0 := by
      intro k hk
      have h0 := congrArg (fun f : B →₀ ℝ ↦ f k) hv_neg
      rw [M.geometricReflection_apply_apply_of_ne hk, FunLike.coe_neg, Pi.neg_apply] at h0
      linarith
    have hd_inv : cs.IsMinimalDoubleCosetRep I J d⁻¹ :=
      cs.isMinimalDoubleCosetRep_inv_iff.mpr hd
    have hnot_dj : ¬ cs.IsRightDescent d⁻¹ j.val :=
      (cs.isMinimalDoubleCosetRep_iff.mp hd_inv).2 j.val
          (cs.kilmoyerSet_subset_left J I d j.property)
    have hv_pos : 0 < v :=
      (cs.geometricRepresentation_single_pos_iff d⁻¹ j.val).mpr hnot_dj
    rcases cs.eq_single_or_eq_neg_single_of_mem_geometricRoots hv_root hv_supp with h | h
    · exact h
    · exfalso
      rw [h, neg_pos] at hv_pos
      exact (Finsupp.single_nonneg.mpr zero_le_one).not_gt hv_pos
  have hdes : ∀ j : cs.kilmoyerSet J I d,
      cs.IsRightDescent (z * d⁻¹) j.val ↔ cs.IsRightDescent z (cs.kilmoyerEquiv hd j).val := by
    intro j
    rw [← not_iff_not, ← cs.geometricRepresentation_single_pos_iff,
      ← cs.geometricRepresentation_single_pos_iff, map_mul, mul_apply_eq_comp, hroot j]
  rw [cs.isMinimalCosetRep_iff, cs.isMinimalCosetRep_iff]
  refine ⟨fun h i hi ↦ ?_, fun h j hj ↦ ?_⟩
  · have h_eq := (cs.kilmoyerEquiv hd).apply_symm_apply ⟨i, hi⟩
    have := h ((cs.kilmoyerEquiv hd).symm ⟨i, hi⟩).val
      ((cs.kilmoyerEquiv hd).symm ⟨i, hi⟩).property
    rw [hdes, h_eq] at this
    exact this
  · rw [hdes ⟨j, hj⟩]
    exact h _ (cs.kilmoyerEquiv hd ⟨j, hj⟩).property

private lemma isMinimalCosetRep_mul_iff_of_mem_parabolic {I K : Set B} (hKI : K ⊆ I)
    {u y : W} (hu : cs.IsMinimalCosetRep I u) (hyI : y ∈ cs.parabolic I) :
    cs.IsMinimalCosetRep K (u * y) ↔ cs.IsMinimalCosetRep K y := by
  rw [cs.isMinimalCosetRep_iff, cs.isMinimalCosetRep_iff]
  refine forall₂_congr fun i hiK ↦ ?_
  have hiI : i ∈ I := hKI hiK
  have h1 := cs.length_mul_of_isMinimalCosetRep hu hyI
  have h2 := cs.length_mul_of_isMinimalCosetRep hu (mul_mem hyI (cs.simple_mem_parabolic hiI))
  rw [cs.isRightDescent_iff, cs.isRightDescent_iff, mul_assoc, h1, h2]
  omega

private lemma isMinimalCosetRep_mul_inv_iff_of_mem_parabolic {I J : Set B} {d y : W}
    (hd : cs.IsMinimalDoubleCosetRep J I d) (hyI : y ∈ cs.parabolic I) :
    cs.IsMinimalCosetRep J (y * d⁻¹) ↔ cs.IsMinimalCosetRep (cs.kilmoyerSet I J d⁻¹) y := by
  have hd_inv : cs.IsMinimalDoubleCosetRep I J d⁻¹ :=
    cs.isMinimalDoubleCosetRep_inv_iff.mpr hd
  refine ⟨fun hyJ ↦ cs.isMinimalCosetRep_iff.mpr fun i hiK ↦ ?_,
    fun hyK ↦ cs.isMinimalCosetRep_mul_of_isMinimalDoubleCosetRep hd_inv hyI hyK⟩
  obtain ⟨-, j, hjJ, heq⟩ := (cs.mem_kilmoyerSet_iff_exists_simple_eq hd_inv).mp hiK
  have hlen_y : cs.length (y * d⁻¹) = cs.length y + cs.length d⁻¹ :=
    cs.length_mul_of_isMinimalDoubleCosetRep hd_inv hyI
  have hlen_ys : cs.length (y * cs.simple i * d⁻¹) =
      cs.length (y * cs.simple i) + cs.length d⁻¹ :=
    cs.length_mul_of_isMinimalDoubleCosetRep hd_inv
      (mul_mem hyI (cs.simple_mem_parabolic (cs.kilmoyerSet_subset_left I J d⁻¹ hiK)))
  have hmul : y * d⁻¹ * cs.simple j = y * cs.simple i * d⁻¹ := by
    rw [mul_assoc y d⁻¹ (cs.simple j), ← heq, ← mul_assoc]
  have hdesc := cs.not_isRightDescent_iff.mp (cs.isMinimalCosetRep_iff.mp hyJ j hjJ)
  rw [hmul, hlen_ys, hlen_y] at hdesc
  exact cs.not_isRightDescent_iff.mpr (by omega)

private lemma existsUnique_doubleCoset_factor_of_isMinimalCosetRep {I J : Set B} {v : W}
    (hv : cs.IsMinimalCosetRep J v) :
    let d := cs.minimalDoubleCosetRep J I v⁻¹
    ∃! y : W, y ∈ cs.parabolic I ∧
      cs.IsMinimalCosetRep (cs.kilmoyerSet I J d⁻¹) y ∧ v = y * d⁻¹ := by
  intro d
  have hd : cs.IsMinimalDoubleCosetRep J I d :=
    cs.isMinimalDoubleCosetRep_minimalDoubleCosetRep J I v⁻¹
  have hv_mem : v⁻¹ ∈ DoubleCoset.doubleCoset d (cs.parabolic J) (cs.parabolic I) := by
    rw [DoubleCoset.doubleCoset_eq_of_mem (cs.minimalDoubleCosetRep_mem_doubleCoset J I v⁻¹)]
    exact DoubleCoset.mem_doubleCoset_self _ _ v⁻¹
  obtain ⟨⟨a, b⟩, ⟨haJ, haK, hbI, hv_eq⟩, _⟩ :=
    cs.existsUnique_mem_parabolic_isMinimalCosetRep_mul hd hv_mem
  have ha1 : a = 1 := by
    by_contra hne
    obtain ⟨j, hjJ, hj_left⟩ := cs.exists_rightDescent_mem_of_mem_parabolic_of_ne_one
      (inv_mem haJ) (inv_ne_one.mpr hne)
    have hja : cs.IsLeftDescent a j := cs.isRightDescent_inv_iff.mp hj_left
    have hlen_a : cs.length (cs.simple j * a) + 1 = cs.length a :=
      cs.isLeftDescent_iff.mp hja
    have hlen_v : cs.length v⁻¹ = cs.length a + cs.length d + cs.length b := by
      rw [hv_eq, cs.length_mul_mul_of_isMinimalDoubleCosetRep hd haJ haK hbI]
    have hlen_sv : cs.length (cs.simple j * v⁻¹) ≤
        cs.length (cs.simple j * a) + cs.length d + cs.length b := by
      rw [hv_eq, ← mul_assoc, ← mul_assoc]
      calc cs.length (cs.simple j * a * d * b)
          ≤ cs.length (cs.simple j * a * d) + cs.length b := cs.length_mul_le _ _
        _ ≤ cs.length (cs.simple j * a) + cs.length d + cs.length b := by
            gcongr; exact cs.length_mul_le _ _
    have hnot_j : ¬ cs.IsLeftDescent v⁻¹ j := by
      rw [cs.isLeftDescent_inv_iff]
      exact cs.isMinimalCosetRep_iff.mp hv j hjJ
    have hlen_sv' := cs.not_isLeftDescent_iff.mp hnot_j
    omega
  rw [ha1, one_mul] at hv_eq
  have hv_eq' : v = b⁻¹ * d⁻¹ := by
    simpa [mul_inv_rev] using congrArg Inv.inv hv_eq
  have hyI : b⁻¹ ∈ cs.parabolic I := inv_mem hbI
  have hyK : cs.IsMinimalCosetRep (cs.kilmoyerSet I J d⁻¹) b⁻¹ :=
    (cs.isMinimalCosetRep_mul_inv_iff_of_mem_parabolic hd hyI).mp (hv_eq' ▸ hv)
  refine ⟨b⁻¹, ⟨hyI, hyK, hv_eq'⟩, fun y' ⟨_, _, hy'⟩ ↦ ?_⟩
  exact mul_right_cancel (hy'.symm.trans hv_eq')

private noncomputable def mackeyForward (I J : Set B)
    (p : {u : W // cs.IsMinimalCosetRep I u} × {v : W // cs.IsMinimalCosetRep J v}) :
    Σ d : {d : W // cs.IsMinimalDoubleCosetRep J I d},
      {w : W // cs.IsMinimalCosetRep (cs.kilmoyerSet J I d.val) w} :=
  let d := cs.minimalDoubleCosetRep J I p.2.val⁻¹
  have hd := cs.isMinimalDoubleCosetRep_minimalDoubleCosetRep J I p.2.val⁻¹
  have hy_ex := cs.existsUnique_doubleCoset_factor_of_isMinimalCosetRep (I := I) p.2.property
  let y := hy_ex.choose
  have hy := hy_ex.choose_spec.1
  have huz : cs.IsMinimalCosetRep (cs.kilmoyerSet I J d⁻¹) (p.1.val * y) :=
    (cs.isMinimalCosetRep_mul_iff_of_mem_parabolic
      (cs.kilmoyerSet_subset_left I J d⁻¹) p.1.property hy.1).mpr hy.2.1
  have hwK : cs.IsMinimalCosetRep (cs.kilmoyerSet J I d) (p.1.val * p.2.val) := by
    have hprod : p.1.val * p.2.val = (p.1.val * y) * d⁻¹ := by rw [hy.2.2, mul_assoc]
    rw [hprod]
    exact (cs.isMinimalCosetRep_mul_inv_iff_of_isMinimalDoubleCosetRep hd _).mpr huz
  ⟨⟨d, hd⟩, ⟨p.1.val * p.2.val, hwK⟩⟩

private noncomputable def mackeyBackward (I J : Set B)
    (q : Σ d : {d : W // cs.IsMinimalDoubleCosetRep J I d},
      {w : W // cs.IsMinimalCosetRep (cs.kilmoyerSet J I d.val) w}) :
    {u : W // cs.IsMinimalCosetRep I u} × {v : W // cs.IsMinimalCosetRep J v} :=
  let d := q.1.val
  let hd := q.1.property
  let z := q.2.val * d
  have hzK : cs.IsMinimalCosetRep (cs.kilmoyerSet I J d⁻¹) z :=
    (cs.isMinimalCosetRep_mul_inv_iff_of_isMinimalDoubleCosetRep hd z).mp (by
      change cs.IsMinimalCosetRep (cs.kilmoyerSet J I d) (q.2.val * d * d⁻¹)
      rw [mul_inv_cancel_right]
      exact q.2.property)
  let p := (cs.minimalCosetRepProdParabolicEquiv I).symm z
  have hp_eq : p.1.val * p.2.val = z := by
    have := (cs.minimalCosetRepProdParabolicEquiv I).apply_symm_apply z
    rwa [cs.minimalCosetRepProdParabolicEquiv_apply] at this
  have hyK : cs.IsMinimalCosetRep (cs.kilmoyerSet I J d⁻¹) p.2.val :=
    (cs.isMinimalCosetRep_mul_iff_of_mem_parabolic
      (cs.kilmoyerSet_subset_left I J d⁻¹) p.1.property p.2.property).mp (hp_eq.symm ▸ hzK)
  have hvJ : cs.IsMinimalCosetRep J (p.2.val * d⁻¹) :=
    (cs.isMinimalCosetRep_mul_inv_iff_of_mem_parabolic hd p.2.property).mpr hyK
  (p.1, ⟨p.2.val * d⁻¹, hvJ⟩)

/-- **Solomon's Mackey product bijection**:
`X_I × X_J ≃ Σ d : X_{J,I}, X_{K(J, I, d)}`, sending `(u, v)` to `(d, u * v)` where `d` is the
`(J, I)`-minimal double-coset representative of `v⁻¹`. -/
noncomputable def minimalCosetRepProdEquiv (I J : Set B) :
    {u : W // cs.IsMinimalCosetRep I u} × {v : W // cs.IsMinimalCosetRep J v} ≃
      Σ d : {d : W // cs.IsMinimalDoubleCosetRep J I d},
        {w : W // cs.IsMinimalCosetRep (cs.kilmoyerSet J I d.val) w} where
  toFun := mackeyForward cs I J
  invFun := mackeyBackward cs I J
  left_inv p := by
    dsimp only [mackeyForward, mackeyBackward]
    set d := cs.minimalDoubleCosetRep J I p.2.val⁻¹
    have hy_ex := cs.existsUnique_doubleCoset_factor_of_isMinimalCosetRep (I := I) p.2.property
    let y := hy_ex.choose
    have hy := hy_ex.choose_spec.1
    have hz : p.1.val * p.2.val * d = p.1.val * y := by
      have hy_eq : p.2.val = y * d⁻¹ := hy.2.2
      rw [hy_eq, mul_assoc (p.1.val) (y * d⁻¹) d, mul_assoc y d⁻¹ d, inv_mul_cancel, mul_one]
    set q := (cs.minimalCosetRepProdParabolicEquiv I).symm (p.1.val * p.2.val * d)
    have hq : q.1.val * q.2.val = p.1.val * y := by
      rw [← hz]
      have := (cs.minimalCosetRepProdParabolicEquiv I).apply_symm_apply (p.1.val * p.2.val * d)
      rwa [cs.minimalCosetRepProdParabolicEquiv_apply] at this
    obtain ⟨_, _, huniq⟩ := cs.existsUnique_isMinimalCosetRep_mul I (p.1.val * y)
    have hq_eq : (q.1.val, q.2.val) = (p.1.val, y) :=
      (huniq (q.1.val, q.2.val) ⟨q.1.property, q.2.property, hq.symm⟩).trans
        (huniq (p.1.val, y) ⟨p.1.property, hy.1, rfl⟩).symm
    have hq2' : q.2.val = y := congrArg Prod.snd hq_eq
    refine Prod.ext (Subtype.ext (congrArg Prod.fst hq_eq)) (Subtype.ext ?_)
    dsimp only
    rw [hq2', ← hy.2.2]
  right_inv q := by
    dsimp only [mackeyForward, mackeyBackward]
    set d := q.1.val
    have hd := q.1.property
    set p := (cs.minimalCosetRepProdParabolicEquiv I).symm (q.2.val * d)
    have hp : p.1.val * p.2.val = q.2.val * d := by
      have := (cs.minimalCosetRepProdParabolicEquiv I).apply_symm_apply (q.2.val * d)
      rwa [cs.minimalCosetRepProdParabolicEquiv_apply] at this
    have hmin_d : cs.minimalDoubleCosetRep J I (p.2.val * d⁻¹)⁻¹ = d := by
      symm
      refine cs.eq_minimalDoubleCosetRep_iff.mpr ⟨hd, ?_⟩
      rw [mul_inv_rev, inv_inv]
      exact DoubleCoset.mem_doubleCoset.mpr
        ⟨1, one_mem _, p.2.val, p.2.property, by rw [one_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
    have hmul : p.1.val * (p.2.val * d⁻¹) = q.2.val := by
      rw [← mul_assoc, hp, mul_inv_cancel_right]
    refine Sigma.ext (Subtype.ext hmin_d) ?_
    exact (Subtype.heq_iff_coe_eq (fun w ↦ by dsimp only; rw [hmin_d])).mpr hmul

/-- Evaluating the second component of `cs.minimalCosetRepProdEquiv I J (u, v)` in `W` yields
`u.1 * v.1`. -/
@[simp, grind =]
theorem minimalCosetRepProdEquiv_apply_snd_coe (I J : Set B)
    (p : {u : W // cs.IsMinimalCosetRep I u} × {v : W // cs.IsMinimalCosetRep J v}) :
    ((cs.minimalCosetRepProdEquiv I J p).2 : W) = p.1.val * p.2.val := (rfl)

/-- **Solomon's Mackey formula**: for any `I, J : Set B`,
`x_I * x_J = ∑_{d ∈ X_{J,I}} x_{K(J, I, d)}`. -/
theorem minimalCosetSum_mul_minimalCosetSum (R : Type*) [CommSemiring R] [Finite W]
    (I J : Set B) :
    cs.minimalCosetSum R I * cs.minimalCosetSum R J =
      ∑ d ∈ cs.minimalDoubleCosetRepFinset J I,
        cs.minimalCosetSum R (cs.kilmoyerSet J I d) := by
  classical
  let _ := Fintype.ofFinite W
  rw [minimalCosetSum_def, minimalCosetSum_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  have h1 :
      (∑ u ∈ cs.minimalCosetRepFinset I, ∑ v ∈ cs.minimalCosetRepFinset J,
          MonoidAlgebra.single (u * v) (1 : R)) =
        ∑ p : {u : W // cs.IsMinimalCosetRep I u} × {v : W // cs.IsMinimalCosetRep J v},
          MonoidAlgebra.single (p.1.val * p.2.val) (1 : R) := by
    rw [Fintype.sum_prod_type]
    symm
    have hsu : ∀ u : {u : W // cs.IsMinimalCosetRep I u},
        (∑ v : {v : W // cs.IsMinimalCosetRep J v},
          MonoidAlgebra.single (u.val * v.val) (1 : R)) =
        ∑ v ∈ cs.minimalCosetRepFinset J, MonoidAlgebra.single (u.val * v) (1 : R) := by
      intro u
      exact (Finset.sum_subtype (cs.minimalCosetRepFinset J)
        (fun _ ↦ cs.mem_minimalCosetRepFinset)
        fun v ↦ MonoidAlgebra.single (u.val * v) (1 : R)).symm
    simp_rw [hsu]
    exact (Finset.sum_subtype (cs.minimalCosetRepFinset I)
      (fun _ ↦ cs.mem_minimalCosetRepFinset)
      fun u ↦ ∑ v ∈ cs.minimalCosetRepFinset J, MonoidAlgebra.single (u * v) (1 : R)).symm
  have h2 :
      (∑ p : {u : W // cs.IsMinimalCosetRep I u} × {v : W // cs.IsMinimalCosetRep J v},
          MonoidAlgebra.single (p.1.val * p.2.val) (1 : R)) =
        ∑ q : Σ d : {d : W // cs.IsMinimalDoubleCosetRep J I d},
            {w : W // cs.IsMinimalCosetRep (cs.kilmoyerSet J I d.val) w},
          MonoidAlgebra.single q.2.val (1 : R) :=
    Fintype.sum_equiv (cs.minimalCosetRepProdEquiv I J) _ _ fun p ↦ rfl
  have h3 :
      (∑ q : Σ d : {d : W // cs.IsMinimalDoubleCosetRep J I d},
            {w : W // cs.IsMinimalCosetRep (cs.kilmoyerSet J I d.val) w},
          MonoidAlgebra.single q.2.val (1 : R)) =
        ∑ d ∈ cs.minimalDoubleCosetRepFinset J I,
          cs.minimalCosetSum R (cs.kilmoyerSet J I d) := by
    rw [Fintype.sum_sigma]
    have hsd : ∀ d : {d : W // cs.IsMinimalDoubleCosetRep J I d},
        (∑ w : {w : W // cs.IsMinimalCosetRep (cs.kilmoyerSet J I d.val) w},
          MonoidAlgebra.single w.val (1 : R)) =
        cs.minimalCosetSum R (cs.kilmoyerSet J I d.val) := by
      intro d
      rw [minimalCosetSum_def]
      exact (Finset.sum_subtype (cs.minimalCosetRepFinset (cs.kilmoyerSet J I d.val))
        (fun _ ↦ cs.mem_minimalCosetRepFinset) fun w ↦ MonoidAlgebra.single w (1 : R)).symm
    simp_rw [hsd]
    exact (Finset.sum_subtype (cs.minimalDoubleCosetRepFinset J I)
      (fun _ ↦ cs.mem_minimalDoubleCosetRepFinset)
      fun d ↦ cs.minimalCosetSum R (cs.kilmoyerSet J I d)).symm
  exact h1.trans (h2.trans h3)

end MackeyFormula

/-! ### Solomon's descent subalgebra and its two canonical bases -/

section DescentSubalgebra

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **Solomon's descent algebra** `Σ(W) ≤ MonoidAlgebra R W` of a finite Coxeter system, spanned
over `R` by `{cs.minimalCosetSum R J | J : Set B}`. -/
noncomputable def descentAlgebra (R : Type*) [CommSemiring R] [Finite W] :
    Subalgebra R (MonoidAlgebra R W) where
  carrier := Submodule.span R (Set.range (cs.minimalCosetSum R))
  add_mem' ha hb := Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  one_mem' := by
    rw [← cs.minimalCosetSum_univ R]
    exact Submodule.subset_span ⟨Set.univ, rfl⟩
  mul_mem' {a b} ha hb := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨I, rfl⟩ := hx
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨J, rfl⟩ := hy
        rw [cs.minimalCosetSum_mul_minimalCosetSum]
        exact Submodule.sum_mem _ fun d _ ↦
          Submodule.subset_span ⟨cs.kilmoyerSet J I d, rfl⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul r y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r x _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih
  algebraMap_mem' r := by
    change algebraMap R (MonoidAlgebra R W) r ∈
      Submodule.span R (Set.range (cs.minimalCosetSum R))
    rw [Algebra.algebraMap_eq_smul_one, ← cs.minimalCosetSum_univ R]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨Set.univ, rfl⟩)

/-- The underlying `R`-submodule of `cs.descentAlgebra R` is the span of `cs.minimalCosetSum R`.
-/
theorem descentAlgebra_toSubmodule (R : Type*) [CommSemiring R] [Finite W] :
    (cs.descentAlgebra R).toSubmodule = Submodule.span R (Set.range (cs.minimalCosetSum R)) := by
  ext x
  rfl

/-- Membership in `cs.descentAlgebra R` is membership in `span R (range (cs.minimalCosetSum R))`.
-/
@[simp]
theorem mem_descentAlgebra_iff (R : Type*) [CommSemiring R] [Finite W]
    {x : MonoidAlgebra R W} :
    x ∈ cs.descentAlgebra R ↔ x ∈ Submodule.span R (Set.range (cs.minimalCosetSum R)) :=
  Iff.rfl

/-- Every minimal coset sum `cs.minimalCosetSum R J` belongs to `cs.descentAlgebra R`. -/
theorem minimalCosetSum_mem_descentAlgebra (R : Type*) [CommSemiring R] [Finite W] (J : Set B) :
    cs.minimalCosetSum R J ∈ cs.descentAlgebra R :=
  Submodule.subset_span ⟨J, rfl⟩

/-- Every right-ascent sum `cs.rightAscentSum R I` belongs to `cs.descentAlgebra R`. -/
theorem rightAscentSum_mem_descentAlgebra (R : Type*) [CommRing R] [Finite W] (I : Set B) :
    cs.rightAscentSum R I ∈ cs.descentAlgebra R := by
  rw [cs.mem_descentAlgebra_iff, cs.rightAscentSum_eq_sum_minimalCosetSum R I]
  exact Submodule.sum_mem _ fun J _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨J, rfl⟩)

/-- The longest element `MonoidAlgebra.single cs.longestElement 1` belongs to `cs.descentAlgebra R`.
-/
theorem longestElement_mem_descentAlgebra (R : Type*) [CommRing R] [Finite W] :
    MonoidAlgebra.single cs.longestElement (1 : R) ∈ cs.descentAlgebra R := by
  rw [← cs.rightAscentSum_empty_eq_longestElement R]
  exact cs.rightAscentSum_mem_descentAlgebra R ∅

/-- `span R (range (cs.rightAscentSum R))` equals `(cs.descentAlgebra R).toSubmodule`. -/
theorem span_rightAscentSum_eq_descentAlgebra (R : Type*) [CommRing R] [Finite W] :
    Submodule.span R (Set.range (cs.rightAscentSum R)) = (cs.descentAlgebra R).toSubmodule := by
  rw [cs.descentAlgebra_toSubmodule R]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨I, rfl⟩
    exact cs.rightAscentSum_mem_descentAlgebra R I
  · rintro _ ⟨I, rfl⟩
    rw [cs.minimalCosetSum_eq_sum_rightAscentSum R I]
    exact Submodule.sum_mem _ fun J _ ↦ Submodule.subset_span ⟨J, rfl⟩

private noncomputable def spanMinimalEquivDescentAlgebra (R : Type*) [CommRing R] [Finite W] :
    Submodule.span R (Set.range (cs.minimalCosetSum R)) ≃ₗ[R] cs.descentAlgebra R :=
  LinearEquiv.ofEq _ (cs.descentAlgebra R).toSubmodule (cs.descentAlgebra_toSubmodule R).symm

/-- The canonical `R`-basis `{x_J | J ⊆ B}` of `cs.descentAlgebra R`. -/
noncomputable def basisMinimalCosetSum (R : Type*) [CommRing R] [Finite W] :
    Module.Basis (Set B) R (cs.descentAlgebra R) :=
  (Module.Basis.span (cs.linearIndependent_minimalCosetSum R)).map
    (spanMinimalEquivDescentAlgebra cs R)

/-- Coercing `cs.basisMinimalCosetSum R J` into `MonoidAlgebra R W` gives `cs.minimalCosetSum R J`.
-/
@[simp, grind =]
theorem coe_basisMinimalCosetSum_apply (R : Type*) [CommRing R] [Finite W] (J : Set B) :
    ((cs.basisMinimalCosetSum R J : cs.descentAlgebra R) : MonoidAlgebra R W) =
      cs.minimalCosetSum R J := by
  rw [basisMinimalCosetSum, Module.Basis.map_apply]
  change ((Module.Basis.span (cs.linearIndependent_minimalCosetSum R) J :
    Submodule.span R (Set.range (cs.minimalCosetSum R))) : MonoidAlgebra R W) =
    cs.minimalCosetSum R J
  exact Module.Basis.coe_span_apply (cs.linearIndependent_minimalCosetSum R) J

private noncomputable def spanRightAscentEquivDescentAlgebra (R : Type*) [CommRing R] [Finite W] :
    Submodule.span R (Set.range (cs.rightAscentSum R)) ≃ₗ[R] cs.descentAlgebra R :=
  LinearEquiv.ofEq _ (cs.descentAlgebra R).toSubmodule (cs.span_rightAscentSum_eq_descentAlgebra R)

/-- The canonical `R`-basis `{y_I | I ⊆ B}` of `cs.descentAlgebra R`. -/
noncomputable def basisRightAscentSum (R : Type*) [CommRing R] [Finite W] :
    Module.Basis (Set B) R (cs.descentAlgebra R) :=
  (Module.Basis.span (cs.linearIndependent_rightAscentSum R)).map
    (spanRightAscentEquivDescentAlgebra cs R)

/-- Coercing `cs.basisRightAscentSum R I` into `MonoidAlgebra R W` gives `cs.rightAscentSum R I`.
-/
@[simp, grind =]
theorem coe_basisRightAscentSum_apply (R : Type*) [CommRing R] [Finite W] (I : Set B) :
    ((cs.basisRightAscentSum R I : cs.descentAlgebra R) : MonoidAlgebra R W) =
      cs.rightAscentSum R I := by
  rw [basisRightAscentSum, Module.Basis.map_apply]
  change ((Module.Basis.span (cs.linearIndependent_rightAscentSum R) I :
    Submodule.span R (Set.range (cs.rightAscentSum R))) : MonoidAlgebra R W) =
    cs.rightAscentSum R I
  exact Module.Basis.coe_span_apply (cs.linearIndependent_rightAscentSum R) I

end DescentSubalgebra

/-! ### Non-vacuity and Mackey multiplication witness on `Equiv.Perm (Fin 3)` -/

section NonVacuity

private lemma permThree_simple_zero :
    (TauCeti.permCoxeterSystem 3).simple 0 = Equiv.swap (0 : Fin 3) 1 := by
  rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]
  rfl

private lemma permThree_simple_one :
    (TauCeti.permCoxeterSystem 3).simple 1 = Equiv.swap (1 : Fin 3) 2 := by
  rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]
  rfl

private lemma forall_fin_three (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma permThree_eq_cases (w : Equiv.Perm (Fin 3)) :
    w = 1 ∨ w = Equiv.swap 0 1 ∨ w = Equiv.swap 1 2 ∨
      w = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ w = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
      w = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by
  obtain ⟨x0, h0⟩ : ∃ x, w 0 = x := ⟨_, rfl⟩
  obtain ⟨x1, h1⟩ : ∃ x, w 1 = x := ⟨_, rfl⟩
  obtain ⟨x2, h2⟩ : ∃ x, w 2 = x := ⟨_, rfl⟩
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;>
    (try exact absurd (w.injective (h0.trans h1.symm)) (by decide)) <;>
    (try exact absurd (w.injective (h0.trans h2.symm)) (by decide)) <;>
    (try exact absurd (w.injective (h1.trans h2.symm)) (by decide)) <;>
    first
    | (left; rw [Equiv.Perm.ext_iff, forall_fin_three, h0, h1, h2]; decide)
    | (right; left; rw [Equiv.Perm.ext_iff, forall_fin_three, h0, h1, h2]; decide)
    | (right; right; left; rw [Equiv.Perm.ext_iff, forall_fin_three, h0, h1, h2]; decide)
    | (right; right; right; left;
        rw [Equiv.Perm.ext_iff, forall_fin_three, h0, h1, h2]; decide)
    | (right; right; right; right; left;
        rw [Equiv.Perm.ext_iff, forall_fin_three, h0, h1, h2]; decide)
    | (right; right; right; right; right;
        rw [Equiv.Perm.ext_iff, forall_fin_three, h0, h1, h2]; decide)

private lemma permThree_minimalCosetRepFinset_zero :
    let cs := TauCeti.permCoxeterSystem 3
    cs.minimalCosetRepFinset {0} = {1, cs.simple 1, cs.simple 0 * cs.simple 1} := by
  let cs := TauCeti.permCoxeterSystem 3
  have hs0 : TauCeti.BraidGroup.strand (n := 3) 0 = 0 :=
    Fin.ext (TauCeti.BraidGroup.val_strand 0)
  have hss0 : TauCeti.BraidGroup.strandSucc (n := 3) 0 = 1 :=
    Fin.ext (TauCeti.BraidGroup.val_strandSucc 0)
  ext w
  simp only [cs.mem_minimalCosetRepFinset, cs.isMinimalCosetRep_iff, Set.mem_singleton_iff,
    forall_eq, Finset.mem_insert, Finset.mem_singleton, cs,
    TauCeti.isRightDescent_permCoxeterSystem_iff, permThree_simple_zero, permThree_simple_one,
    hs0, hss0]
  rcases permThree_eq_cases w with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma permThree_minimalCosetRepFinset_one :
    let cs := TauCeti.permCoxeterSystem 3
    cs.minimalCosetRepFinset {1} = {1, cs.simple 0, cs.simple 1 * cs.simple 0} := by
  let cs := TauCeti.permCoxeterSystem 3
  have hs1 : TauCeti.BraidGroup.strand (n := 3) 1 = 1 :=
    Fin.ext (TauCeti.BraidGroup.val_strand 1)
  have hss1 : TauCeti.BraidGroup.strandSucc (n := 3) 1 = 2 :=
    Fin.ext (TauCeti.BraidGroup.val_strandSucc 1)
  ext w
  simp only [cs.mem_minimalCosetRepFinset, cs.isMinimalCosetRep_iff, Set.mem_singleton_iff,
    forall_eq, Finset.mem_insert, Finset.mem_singleton, cs,
    TauCeti.isRightDescent_permCoxeterSystem_iff, permThree_simple_zero, permThree_simple_one,
    hs1, hss1]
  rcases permThree_eq_cases w with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Concrete non-vacuity, non-commutativity, and Mackey witness on `Equiv.Perm (Fin 3)` equipped
with `TauCeti.permCoxeterSystem 3` (type `A₂`):
* `x_{0} * x_{1} ≠ x_{1} * x_{0}` inside `cs.descentAlgebra ℚ` (non-commutativity);
* `MonoidAlgebra.single cs.longestElement 1 ∈ cs.descentAlgebra ℚ` via the alternating sum;
* `cs.descentAlgebra ℚ` has rank `4` over `ℚ`. -/
theorem permThree_descentAlgebra_witness :
    let cs := TauCeti.permCoxeterSystem 3
    cs.minimalCosetSum ℚ {0} * cs.minimalCosetSum ℚ {1} ≠
        cs.minimalCosetSum ℚ {1} * cs.minimalCosetSum ℚ {0} ∧
      MonoidAlgebra.single cs.longestElement (1 : ℚ) ∈ cs.descentAlgebra ℚ ∧
      Module.finrank ℚ (cs.descentAlgebra ℚ) = 4 := by
  let cs := TauCeti.permCoxeterSystem 3
  have hneq :
      cs.minimalCosetSum ℚ {0} * cs.minimalCosetSum ℚ {1} ≠
        cs.minimalCosetSum ℚ {1} * cs.minimalCosetSum ℚ {0} := by
    intro heq
    have hcoeff := congrArg
      (fun f : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ↦ f.coeff (Equiv.swap (0 : Fin 3) 1)) heq
    have hx0 : cs.minimalCosetSum ℚ {0} =
        MonoidAlgebra.single 1 1 + MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) 1 +
          MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 1 := by
      rw [minimalCosetSum_def, permThree_minimalCosetRepFinset_zero]
      rw [permThree_simple_zero, permThree_simple_one]
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]
    have hx1 : cs.minimalCosetSum ℚ {1} =
        MonoidAlgebra.single 1 1 + MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) 1 +
          MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 1 := by
      rw [minimalCosetSum_def, permThree_minimalCosetRepFinset_one]
      rw [permThree_simple_zero, permThree_simple_one]
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]
    rw [hx0, hx1] at hcoeff
    simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, FunLike.coe_add, Pi.add_apply,
      Finsupp.single_apply] at hcoeff
    norm_num [show Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 1 2 by decide,
      show Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ 1 by decide,
      show Equiv.swap (0 : Fin 3) 1 ≠
        Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 1 2 * Equiv.swap 0 1) by decide,
      show Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2 by decide,
      show Equiv.swap (0 : Fin 3) 1 ≠
        Equiv.swap 1 2 * Equiv.swap 0 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) by decide] at hcoeff
  refine ⟨hneq, cs.longestElement_mem_descentAlgebra ℚ, ?_⟩
  rw [Module.finrank_eq_card_basis (cs.basisMinimalCosetSum ℚ),
    Fintype.card_set, Fintype.card_fin]
  norm_num

end NonVacuity

end CoxeterSystem
