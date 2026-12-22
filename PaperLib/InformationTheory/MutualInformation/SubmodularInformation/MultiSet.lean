module

public import PaperLib.InformationTheory.MutualInformation.SubmodularInformation.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Set Submodular Independence and Total Correlation

Multi-set submodular total correlation, mutual and pairwise independence of finite set families,
nonnegativity and the implication from mutual independence to pairwise independence, multi-set
submodular mutual information via alternating inclusion–exclusion, exact evaluation on weighted
set-cover functions, and finite polymatroid counterexamples.

## Main declarations

* `PaperLib.InformationTheory.submodTotalCorr`,
  `PaperLib.InformationTheory.SubmodMutuallyIndep`,
  `PaperLib.InformationTheory.SubmodPairwiseSetIndep`: multi-set submodular total correlation,
  mutual independence, and pairwise independence for finite indexed set families.
* `PaperLib.InformationTheory.submodTotalCorr_nonneg_of_pairwiseDisjoint`,
  `PaperLib.InformationTheory.submodTotalCorr_nonneg`,
  `PaperLib.InformationTheory.SubmodMutuallyIndep.pairwiseSetIndep_of_pairwiseDisjoint`,
  `PaperLib.InformationTheory.SubmodMutuallyIndep.pairwiseSetIndep`: nonnegativity of total
  correlation and implication from mutual independence to pairwise independence for pairwise
  disjoint or monotone submodular families.
* `PaperLib.InformationTheory.exists_polymatroid_pairwiseSetIndep_not_mutuallyIndep`: concrete
  `Fin 3` separation witness showing pairwise independence does not imply mutual independence.
* `PaperLib.InformationTheory.submodMultiMutualInfo`,
  `PaperLib.InformationTheory.submodMultiMutualInfo_pair`,
  `PaperLib.InformationTheory.submodMultiMutualInfo_setCoverFn`,
  `PaperLib.InformationTheory.submodMultiMutualInfo_setCoverFn_eq_zero_iff`,
  `PaperLib.InformationTheory.submodMultiMutualInfo_setCoverFn_eq_zero_of_pair_zero`,
  `PaperLib.InformationTheory.exists_cardSetCoverFn_multiMutualInfo_zero_not_pairwiseSetIndep`:
  multi-set submodular mutual information, binary reduction, weighted set-cover evaluation, and
  concrete `Fin 3` counterexample showing vanishing multi-set mutual information does not imply
  pairwise or mutual independence.

## References

* S. Watanabe, *Information theoretical analysis of multivariate correlation*, IBM J. Res.
  Develop. **4** (1960), 66–82, doi:10.1147/rd.41.0066.
* T. S. Han, *Nonnegative entropy measures of multivariate symmetric correlations*, Inform. and
  Control **36** (1978), 133–156, doi:10.1016/s0019-9958(78)90275-9.
* S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Elsevier, 2005,
  doi:10.1016/s0167-5060(05)x8001-3.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* Himanshu Asnani, Jeff Bilmes, Rishabh Iyer, *Independence Properties of Generalized Submodular
  Information Measures*, arXiv:2108.03154 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.InformationTheory

/-! ### Multi-set submodular total correlation and independence -/

section TotalCorrDefs

variable {ι E K : Type*} [DecidableEq E] [AddCommGroup K]

/-- The *multi-set submodular total correlation* of a finite indexed family `A : ι → Finset E`
over `s : Finset ι` with respect to `f : Finset E → K`, defined as
`(∑ i ∈ s, f (A i)) - f (s.biUnion A)`. -/
@[expose] def submodTotalCorr (f : Finset E → K) (s : Finset ι) (A : ι → Finset E) : K :=
  (∑ i ∈ s, f (A i)) - f (s.biUnion A)

/-- Definitional formula for `submodTotalCorr`. -/
theorem submodTotalCorr_def (f : Finset E → K) (s : Finset ι) (A : ι → Finset E) :
    submodTotalCorr f s A = (∑ i ∈ s, f (A i)) - f (s.biUnion A) := rfl

/-- Multi-set total correlation over `∅` vanishes when `f ∅ = 0`. -/
@[simp, grind =] theorem submodTotalCorr_empty {f : Finset E → K} (hf : f ∅ = 0)
    (A : ι → Finset E) :
    submodTotalCorr f ∅ A = 0 := by
  rw [submodTotalCorr_def, Finset.sum_empty, Finset.biUnion_empty, hf, sub_zero]

/-- Multi-set total correlation over a singleton index set `{i}` vanishes. -/
@[simp, grind =] theorem submodTotalCorr_singleton (f : Finset E → K) (i : ι)
    (A : ι → Finset E) :
    submodTotalCorr f {i} A = 0 := by
  rw [submodTotalCorr_def, Finset.sum_singleton, Finset.singleton_biUnion, sub_self]

/-- A finite indexed family `A : ι → Finset E` over `s : Finset ι` is *mutually independent* with
respect to `f` if its multi-set total correlation `submodTotalCorr f s A` vanishes. -/
@[expose] def SubmodMutuallyIndep (f : Finset E → K) (s : Finset ι) (A : ι → Finset E) : Prop :=
  submodTotalCorr f s A = 0

/-- Definitional formula for `SubmodMutuallyIndep`. -/
theorem submodMutuallyIndep_def (f : Finset E → K) (s : Finset ι) (A : ι → Finset E) :
    SubmodMutuallyIndep f s A = (submodTotalCorr f s A = 0) := rfl

/-- A finite indexed family `A` over `s` is mutually independent with respect to `f` if and only
if `f (s.biUnion A) = ∑ i ∈ s, f (A i)`. -/
@[simp, grind =] theorem submodMutuallyIndep_iff {f : Finset E → K} {s : Finset ι}
    {A : ι → Finset E} :
    SubmodMutuallyIndep f s A ↔ f (s.biUnion A) = ∑ i ∈ s, f (A i) := by
  rw [submodMutuallyIndep_def, submodTotalCorr_def, sub_eq_zero, eq_comm]

/-- The empty family over `∅` is mutually independent when `f ∅ = 0`. -/
theorem submodMutuallyIndep_empty {f : Finset E → K} (hf : f ∅ = 0)
    (A : ι → Finset E) :
    SubmodMutuallyIndep f ∅ A := by
  rw [submodMutuallyIndep_def, submodTotalCorr_empty hf]

/-- Every singleton family over `{i}` is mutually independent. -/
theorem submodMutuallyIndep_singleton (f : Finset E → K) (i : ι) (A : ι → Finset E) :
    SubmodMutuallyIndep f {i} A := by
  rw [submodMutuallyIndep_def, submodTotalCorr_singleton]

/-- A finite indexed family `A : ι → Finset E` over `s : Finset ι` is *pairwise independent* with
respect to `f` if `submodMutualInfo f (A i) (A j) = 0` for all distinct `i, j ∈ s`. -/
@[expose] def SubmodPairwiseSetIndep (f : Finset E → K) (s : Finset ι) (A : ι → Finset E) : Prop :=
  (s : Set ι).Pairwise (fun i j ↦ submodMutualInfo f (A i) (A j) = 0)

/-- Definitional formula for `SubmodPairwiseSetIndep`. -/
theorem submodPairwiseSetIndep_def (f : Finset E → K) (s : Finset ι) (A : ι → Finset E) :
    SubmodPairwiseSetIndep f s A =
      ((s : Set ι).Pairwise (fun i j ↦ submodMutualInfo f (A i) (A j) = 0)) := rfl

/-- Characterization of `SubmodPairwiseSetIndep` in terms of explicit distinct indices in `s`. -/
@[grind =] theorem submodPairwiseSetIndep_iff {f : Finset E → K} {s : Finset ι}
    {A : ι → Finset E} :
    SubmodPairwiseSetIndep f s A ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → submodMutualInfo f (A i) (A j) = 0 := by
  rw [submodPairwiseSetIndep_def]
  exact ⟨fun h i hi j hj hij ↦ h hi hj hij, fun h _ hi _ hj hij ↦ h _ hi _ hj hij⟩

/-- The empty family over `∅` is vacuously pairwise independent. -/
theorem submodPairwiseSetIndep_empty (f : Finset E → K) (A : ι → Finset E) :
    SubmodPairwiseSetIndep f ∅ A := by
  rw [submodPairwiseSetIndep_def, Finset.coe_empty]
  exact Set.pairwise_empty _

/-- Every singleton family over `{i}` is vacuously pairwise independent. -/
theorem submodPairwiseSetIndep_singleton (f : Finset E → K) (i : ι) (A : ι → Finset E) :
    SubmodPairwiseSetIndep f {i} A := by
  rw [submodPairwiseSetIndep_def, Finset.coe_singleton]
  exact Set.pairwise_singleton _ _

end TotalCorrDefs

/-! ### Nonnegativity and mutual vs. pairwise independence -/

section TotalCorrOrder

variable {ι E K : Type*} [DecidableEq E] [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]

/-- For a normalized submodular function (`f ∅ = 0`) and a pairwise disjoint family `A` on `s`,
multi-set total correlation is nonnegative: `0 ≤ submodTotalCorr f s A`. -/
theorem submodTotalCorr_nonneg_of_pairwiseDisjoint {f : Finset E → K}
    (hf : TauCeti.IsSubmodular f) (h0 : f ∅ = 0) {s : Finset ι} {A : ι → Finset E}
    (hdisj : (s : Set ι).PairwiseDisjoint A) :
    0 ≤ submodTotalCorr f s A := by
  classical
  rw [submodTotalCorr_def, sub_nonneg]
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert i s' hi ih =>
    have hdisj' : (s' : Set ι).PairwiseDisjoint A :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert i s'))
    have hdisj_union : Disjoint (A i) (s'.biUnion A) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj (Finset.mem_insert_self i s') (Finset.mem_insert_of_mem hj)
        (ne_of_mem_of_not_mem hj hi).symm
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (submodular_union_le_add_of_disjoint h0 hf hdisj_union).trans
      (add_le_add le_rfl (ih hdisj'))

/-- For a normalized monotone submodular function (`f ∅ = 0`), multi-set total correlation is
nonnegative for every finite family: `0 ≤ submodTotalCorr f s A`. -/
theorem submodTotalCorr_nonneg {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    (hmono : Monotone f) (h0 : f ∅ = 0) (s : Finset ι) (A : ι → Finset E) :
    0 ≤ submodTotalCorr f s A := by
  classical
  rw [submodTotalCorr_def, sub_nonneg]
  have hpoly : IsPolymatroidFn f := isPolymatroidFn_iff.mpr ⟨h0, hmono, hf⟩
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert i s' hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (hpoly.union_le_add (A i) (s'.biUnion A)).trans (add_le_add le_rfl ih)

private lemma submodMutualInfo_eq_zero_of_pair_step {f : Finset E → K} (h0 : f ∅ = 0)
    {s : Finset ι} {A : ι → Finset E} {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (h : SubmodMutuallyIndep f s A)
    (hpair_le : f (A i ∪ A j) ≤ f (A i) + f (A j))
    (hrest_le : ∀ s' : Finset ι, i ∉ s' → j ∉ s' → (s' : Set ι) ⊆ s →
      f ((A i ∪ A j) ∪ s'.biUnion A) ≤ f (A i ∪ A j) + f (s'.biUnion A) ∧
        f (s'.biUnion A) ≤ ∑ m ∈ s', f (A m)) :
    submodMutualInfo f (A i) (A j) = 0 := by
  classical
  have htot : f (s.biUnion A) = ∑ m ∈ s, f (A m) := submodMutuallyIndep_iff.mp h
  let s' : Finset ι := (s.erase i).erase j
  have hjs' : j ∉ s' := Finset.notMem_erase j _
  have his' : i ∉ s' := fun hmem ↦ Finset.notMem_erase i s (Finset.mem_of_mem_erase hmem)
  have hj_er : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hsum_eq : ∑ m ∈ s, f (A m) = f (A i) + f (A j) + ∑ m ∈ s', f (A m) := by
    rw [← Finset.add_sum_erase s (fun m ↦ f (A m)) hi,
      ← Finset.add_sum_erase (s.erase i) (fun m ↦ f (A m)) hj_er, add_assoc]
  have hunion_eq : s.biUnion A = (A i ∪ A j) ∪ s'.biUnion A := by
    rw [← Finset.insert_erase hi, Finset.biUnion_insert, ← Finset.insert_erase hj_er,
      Finset.biUnion_insert, Finset.union_assoc]
  have hs'_sub : (s' : Set ι) ⊆ s :=
    Finset.coe_subset.mpr ((Finset.erase_subset j _).trans (Finset.erase_subset i s))
  obtain ⟨hsplit_le, hs'_le⟩ := hrest_le s' his' hjs' hs'_sub
  have hchain : f (A i) + f (A j) + ∑ m ∈ s', f (A m) ≤
      f (A i ∪ A j) + ∑ m ∈ s', f (A m) := by
    calc
      f (A i) + f (A j) + ∑ m ∈ s', f (A m) = f (s.biUnion A) := (htot.trans hsum_eq).symm
      _ = f ((A i ∪ A j) ∪ s'.biUnion A) := by rw [hunion_eq]
      _ ≤ f (A i ∪ A j) + f (s'.biUnion A) := hsplit_le
      _ ≤ f (A i ∪ A j) + ∑ m ∈ s', f (A m) := add_le_add le_rfl hs'_le
  rw [submodMutualInfo_eq_of_map_empty h0, le_antisymm hpair_le (le_of_add_le_add_right hchain),
    sub_self]

/-- For a normalized submodular function (`f ∅ = 0`) and a pairwise disjoint family `A` on `s`,
mutual independence implies pairwise independence. -/
theorem SubmodMutuallyIndep.pairwiseSetIndep_of_pairwiseDisjoint {f : Finset E → K}
    (hf : TauCeti.IsSubmodular f) (h0 : f ∅ = 0) {s : Finset ι} {A : ι → Finset E}
    (hdisj : (s : Set ι).PairwiseDisjoint A) (h : SubmodMutuallyIndep f s A) :
    SubmodPairwiseSetIndep f s A := by
  classical
  rw [submodPairwiseSetIndep_iff]
  intro i hi j hj hij
  refine submodMutualInfo_eq_zero_of_pair_step h0 hi hj hij h
    (submodular_union_le_add_of_disjoint h0 hf (hdisj hi hj hij))
    fun s' his' hjs' hs'_sub ↦ ?_
  have hdisj_s' : (s' : Set ι).PairwiseDisjoint A := hdisj.subset hs'_sub
  have hdisj_pair_s' : Disjoint (A i ∪ A j) (s'.biUnion A) := by
    rw [Finset.disjoint_biUnion_right]
    intro m hm
    have hms : m ∈ s := hs'_sub hm
    have hmi : m ≠ i := fun hmeq ↦ his' (hmeq ▸ hm)
    have hmj : m ≠ j := fun hmeq ↦ hjs' (hmeq ▸ hm)
    exact Finset.disjoint_union_left.mpr ⟨hdisj hi hms hmi.symm, hdisj hj hms hmj.symm⟩
  exact ⟨submodular_union_le_add_of_disjoint h0 hf hdisj_pair_s',
    sub_nonneg.mp (submodTotalCorr_def f s' A ▸
      submodTotalCorr_nonneg_of_pairwiseDisjoint hf h0 hdisj_s')⟩

/-- For a normalized monotone submodular function (`f ∅ = 0`), mutual independence implies
pairwise independence for every finite family. -/
theorem SubmodMutuallyIndep.pairwiseSetIndep {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    (hmono : Monotone f) (h0 : f ∅ = 0) {s : Finset ι} {A : ι → Finset E}
    (h : SubmodMutuallyIndep f s A) :
    SubmodPairwiseSetIndep f s A := by
  rw [submodPairwiseSetIndep_iff]
  intro i hi j hj hij
  have hpoly : IsPolymatroidFn f := isPolymatroidFn_iff.mpr ⟨h0, hmono, hf⟩
  exact submodMutualInfo_eq_zero_of_pair_step h0 hi hj hij h (hpoly.union_le_add (A i) (A j))
    fun s' _ _ _ ↦ ⟨hpoly.union_le_add (A i ∪ A j) (s'.biUnion A),
      sub_nonneg.mp (submodTotalCorr_def f s' A ▸ submodTotalCorr_nonneg hf hmono h0 s' A)⟩

/-- Separation witness on `Fin 3`: the rank-2 capped cardinality polymatroid `cappedCardFn 2` on
three pairwise disjoint singletons satisfies `SubmodPairwiseSetIndep` yet fails
`SubmodMutuallyIndep`. -/
theorem exists_polymatroid_pairwiseSetIndep_not_mutuallyIndep :
    ∃ (f : Finset (Fin 3) → ℝ) (s : Finset (Fin 3)) (A : Fin 3 → Finset (Fin 3)),
      IsPolymatroidFn f ∧ (s : Set (Fin 3)).PairwiseDisjoint A ∧
        SubmodPairwiseSetIndep f s A ∧ ¬ SubmodMutuallyIndep f s A := by
  let f : Finset (Fin 3) → ℝ := cappedCardFn 2
  let s : Finset (Fin 3) := Finset.univ
  let A : Fin 3 → Finset (Fin 3) := fun i ↦ {i}
  refine ⟨f, s, A, isPolymatroidFn_cappedCardFn 2, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    exact Finset.disjoint_singleton.mpr hij
  · rw [submodPairwiseSetIndep_iff]
    intro i _ j _ hij
    rw [submodMutualInfo_eq_of_map_empty (cappedCardFn_empty 2)]
    simp only [A, cappedCardFn_def, Finset.card_singleton, ← Finset.insert_eq,
      Finset.card_pair hij]
    norm_num
  · rw [submodMutuallyIndep_iff]
    have hunion : s.biUnion A = Finset.univ := by
      ext x
      simp [s, A]
    simp only [f, s, A, hunion, Finset.card_univ, Fintype.card_fin, cappedCardFn_def,
      Finset.card_singleton, Finset.sum_const, nsmul_eq_mul]
    norm_num

end TotalCorrOrder

/-! ### Multi-set submodular mutual information and weighted set-cover evaluation -/

section MultiMutualInfo

/-- The *multi-set submodular mutual information* of a finite indexed family `A : ι → Finset E`
over `s : Finset ι` with respect to `f : Finset E → K`, defined by alternating inclusion–exclusion:
`-∑ T ∈ s.powerset, (-1 : K) ^ T.card * f (T.biUnion A)`. -/
@[expose] def submodMultiMutualInfo {ι E K : Type*} [DecidableEq E] [CommRing K]
    (f : Finset E → K) (s : Finset ι) (A : ι → Finset E) : K :=
  -∑ T ∈ s.powerset, (-1 : K) ^ T.card * f (T.biUnion A)

/-- Definitional formula for `submodMultiMutualInfo`. -/
theorem submodMultiMutualInfo_def {ι E K : Type*} [DecidableEq E] [CommRing K]
    (f : Finset E → K) (s : Finset ι) (A : ι → Finset E) :
    submodMultiMutualInfo f s A =
      -∑ T ∈ s.powerset, (-1 : K) ^ T.card * f (T.biUnion A) := rfl

/-- On a two-element index set `{i, j}` with `i ≠ j` and `f ∅ = 0`, multi-set submodular mutual
information reduces to binary submodular mutual information `submodMutualInfo f (A i) (A j)`. -/
theorem submodMultiMutualInfo_pair {ι E K : Type*} [DecidableEq ι] [DecidableEq E] [CommRing K]
    {f : Finset E → K} {i j : ι} (hij : i ≠ j) (hf : f ∅ = 0) (A : ι → Finset E) :
    submodMultiMutualInfo f {i, j} A = submodMutualInfo f (A i) (A j) := by
  have hi : i ∉ ({j} : Finset ι) := Finset.notMem_singleton.mpr hij
  have hp1 : ({j} : Finset ι).powerset = {∅, {j}} := by
    ext t
    rw [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
  rw [submodMultiMutualInfo_def, Finset.sum_powerset_insert hi, hp1]
  simp_rw [Finset.sum_pair (Finset.singleton_nonempty j).ne_empty.symm]
  simp only [Finset.card_empty, pow_zero, Finset.biUnion_empty, hf, mul_zero, zero_add,
    Finset.card_singleton, pow_one, Finset.singleton_biUnion, Finset.biUnion_insert,
    Finset.union_empty, Finset.card_insert_of_notMem (Finset.notMem_empty i),
    Finset.card_pair hij]
  rw [submodMutualInfo_eq_of_map_empty hf]
  ring

private lemma sum_powerset_neg_one_pow_card {ι K : Type*} [CommRing K] {t : Finset ι}
    (ht : t.Nonempty) :
    ∑ T ∈ t.powerset, (-1 : K) ^ T.card = 0 := by
  classical
  obtain ⟨a, ha⟩ := ht
  rw [← Finset.insert_erase ha, Finset.sum_powerset_insert (Finset.notMem_erase a t)]
  refine add_eq_zero_iff_eq_neg.mpr ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have haT : a ∉ T := fun h ↦ Finset.notMem_erase a t ((Finset.mem_powerset.mp hT) h)
  rw [Finset.card_insert_of_notMem haT, pow_succ, mul_neg_one, neg_neg]

/-- Exact inclusion–exclusion evaluation of multi-set submodular mutual information for a weighted
set-cover function `setCoverFn γ w` over a nonempty index set `s`:
`submodMultiMutualInfo (setCoverFn γ w) s A = ∑ u ∈ ⋂ i ∈ s, γ(A i), w u`. -/
theorem submodMultiMutualInfo_setCoverFn {ι E U K : Type*} [DecidableEq E] [DecidableEq U]
    [CommRing K] (γ : E → Finset U) (w : U → K) {s : Finset ι} (hs : s.Nonempty)
    (A : ι → Finset E) :
    submodMultiMutualInfo (setCoverFn γ w) s A =
      ∑ u ∈ (s.biUnion fun i ↦ (A i).biUnion γ).filter
        (fun u ↦ ∀ i ∈ s, u ∈ (A i).biUnion γ), w u := by
  classical
  let U₀ : Finset U := s.biUnion fun i ↦ (A i).biUnion γ
  have hterm : ∀ T ∈ s.powerset,
      (-1 : K) ^ T.card * setCoverFn γ w (T.biUnion A) =
        ∑ u ∈ U₀, if ∃ i ∈ T, u ∈ (A i).biUnion γ then (-1 : K) ^ T.card * w u else 0 := by
    intro T hT
    have hTs : T ⊆ s := Finset.mem_powerset.mp hT
    rw [setCoverFn_def, Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : U₀.filter (fun u ↦ ∃ i ∈ T, u ∈ (A i).biUnion γ) = (T.biUnion A).biUnion γ := by
      rw [Finset.biUnion_biUnion]
      ext u
      simp only [Finset.mem_filter, Finset.mem_biUnion, U₀]
      exact ⟨fun ⟨_, i, hi, hu⟩ ↦ ⟨i, hi, hu⟩,
        fun ⟨i, hi, hu⟩ ↦ ⟨⟨i, hTs hi, hu⟩, i, hi, hu⟩⟩
    rw [hfilt]
  rw [submodMultiMutualInfo_def, Finset.sum_congr rfl hterm, Finset.sum_comm,
    ← Finset.sum_neg_distrib]
  have hu_eval : ∀ u ∈ U₀,
      -(∑ T ∈ s.powerset, if ∃ i ∈ T, u ∈ (A i).biUnion γ then (-1 : K) ^ T.card * w u else 0) =
        if ∀ i ∈ s, u ∈ (A i).biUnion γ then w u else 0 := by
    intro u _
    let Su : Finset ι := s.filter fun i ↦ u ∈ (A i).biUnion γ
    have hsplit := Finset.sum_filter_add_sum_filter_not s.powerset
      (fun T ↦ ∃ i ∈ T, u ∈ (A i).biUnion γ) (fun T ↦ (-1 : K) ^ T.card)
    rw [sum_powerset_neg_one_pow_card hs] at hsplit
    have hcomp : s.powerset.filter (fun T ↦ ¬ ∃ i ∈ T, u ∈ (A i).biUnion γ) =
        (s \ Su).powerset := by
      ext T
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset, Finset.subset_sdiff,
        Finset.disjoint_left]
      exact ⟨fun ⟨hTs, hno⟩ ↦ ⟨hTs, fun i hiT hiSu ↦ hno ⟨i, hiT, (Finset.mem_filter.mp hiSu).2⟩⟩,
        fun ⟨hTs, hno⟩ ↦ ⟨hTs, fun ⟨i, hiT, hu⟩ ↦ hno hiT (Finset.mem_filter.mpr ⟨hTs hiT, hu⟩)⟩⟩
    have hneg_sum :
        -(∑ T ∈ s.powerset, if ∃ i ∈ T, u ∈ (A i).biUnion γ then (-1 : K) ^ T.card else 0) =
          ∑ T ∈ (s \ Su).powerset, (-1 : K) ^ T.card := by
      rw [← Finset.sum_filter, ← hcomp]
      exact neg_eq_of_add_eq_zero_right hsplit
    have hsum_eq :
        -(∑ T ∈ s.powerset,
            if ∃ i ∈ T, u ∈ (A i).biUnion γ then (-1 : K) ^ T.card * w u else 0) =
          (-(∑ T ∈ s.powerset,
            if ∃ i ∈ T, u ∈ (A i).biUnion γ then (-1 : K) ^ T.card else 0)) * w u := by
      symm
      rw [neg_mul, Finset.sum_mul]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun T _ ↦ ?_)
      split_ifs <;> simp
    rw [hsum_eq, hneg_sum]
    rcases (s \ Su).eq_empty_or_nonempty with hemp | hne
    · have hall : ∀ i ∈ s, u ∈ (A i).biUnion γ := by
        intro i his
        have him : i ∈ Su := by
          by_contra hni
          exact Finset.notMem_empty i (hemp ▸ Finset.mem_sdiff.mpr ⟨his, hni⟩)
        exact (Finset.mem_filter.mp him).2
      rw [hemp, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
        one_mul, ite_eq_left_iff.mpr fun h ↦ False.elim (h hall)]
    · have hnall : ¬ ∀ i ∈ s, u ∈ (A i).biUnion γ := by
        obtain ⟨i, hi⟩ := hne
        obtain ⟨his, hni⟩ := Finset.mem_sdiff.mp hi
        exact fun hall ↦ hni (Finset.mem_filter.mpr ⟨his, hall i his⟩)
      rw [sum_powerset_neg_one_pow_card hne, zero_mul,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hnall h)]
  rw [Finset.sum_congr rfl hu_eval, ← Finset.sum_filter]

/-- For a nonnegative weighted set-cover function over a nonempty index set `s`, multi-set
submodular mutual information vanishes if and only if every element covered by all `A i` (`i ∈ s`)
has weight zero. -/
theorem submodMultiMutualInfo_setCoverFn_eq_zero_iff {ι E U K : Type*} [DecidableEq E]
    [DecidableEq U] [CommRing K] [PartialOrder K] [IsOrderedAddMonoid K]
    (γ : E → Finset U) (w : U → K) {s : Finset ι} (hs : s.Nonempty) (hw : ∀ u, 0 ≤ w u)
    (A : ι → Finset E) :
    submodMultiMutualInfo (setCoverFn γ w) s A = 0 ↔
      ∀ u, (∀ i ∈ s, u ∈ (A i).biUnion γ) → w u = 0 := by
  rw [submodMultiMutualInfo_setCoverFn γ w hs A,
    Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hw u]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ h u (Finset.mem_filter.mp hu).2⟩
  obtain ⟨i₀, hi₀⟩ := hs
  exact h u (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i₀, hi₀, hu i₀ hi₀⟩, hu⟩)

/-- For a nonnegative weighted set-cover function, if some pair of distinct indices `i, j ∈ s` has
zero binary mutual information `submodMutualInfo (setCoverFn γ w) (A i) (A j) = 0`, then the
multi-set submodular mutual information over `s` vanishes. -/
theorem submodMultiMutualInfo_setCoverFn_eq_zero_of_pair_zero {ι E U K : Type*} [DecidableEq E]
    [DecidableEq U] [CommRing K] [PartialOrder K] [IsOrderedAddMonoid K]
    (γ : E → Finset U) (w : U → K) {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) (hw : ∀ u, 0 ≤ w u) (A : ι → Finset E)
    (hpair : submodMutualInfo (setCoverFn γ w) (A i) (A j) = 0) :
    submodMultiMutualInfo (setCoverFn γ w) s A = 0 := by
  classical
  have hj_er : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hs_ne : s.Nonempty := ⟨j, Finset.mem_of_mem_erase hj_er⟩
  rw [submodMultiMutualInfo_setCoverFn_eq_zero_iff γ w hs_ne hw A]
  intro u hu
  rw [submodMutualInfo_setCoverFn,
    Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hw v] at hpair
  exact hpair u (Finset.mem_inter.mpr ⟨hu i hi, hu j (Finset.mem_of_mem_erase hj_er)⟩)

/-- Exact inclusion–exclusion evaluation of multi-set submodular mutual information for an
unweighted set-cover rank function `cardSetCoverFn γ` over a nonempty index set `s`. -/
theorem submodMultiMutualInfo_cardSetCoverFn {ι E U : Type*} [DecidableEq E] [DecidableEq U]
    (γ : E → Finset U) {s : Finset ι} (hs : s.Nonempty) (A : ι → Finset E) :
    submodMultiMutualInfo (cardSetCoverFn γ) s A =
      (((s.biUnion fun i ↦ (A i).biUnion γ).filter
        (fun u ↦ ∀ i ∈ s, u ∈ (A i).biUnion γ)).card : ℝ) := by
  rw [funext (cardSetCoverFn_eq_setCoverFn γ), submodMultiMutualInfo_setCoverFn γ _ hs A,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Separation witness on `Fin 3`: for an unweighted set-cover rank function `cardSetCoverFn γ`,
vanishing multi-set submodular mutual information (`submodMultiMutualInfo = 0`) does not imply
`SubmodPairwiseSetIndep` or `SubmodMutuallyIndep`. -/
theorem exists_cardSetCoverFn_multiMutualInfo_zero_not_pairwiseSetIndep :
    ∃ (γ : Fin 3 → Finset (Fin 3)) (s : Finset (Fin 3)) (A : Fin 3 → Finset (Fin 3)),
      s.Nonempty ∧ submodMultiMutualInfo (cardSetCoverFn γ) s A = 0 ∧
        ¬ SubmodPairwiseSetIndep (cardSetCoverFn γ) s A ∧
          ¬ SubmodMutuallyIndep (cardSetCoverFn γ) s A := by
  let γ : Fin 3 → Finset (Fin 3) := fun i ↦ if i = 2 then {1} else {0}
  let s : Finset (Fin 3) := Finset.univ
  let A : Fin 3 → Finset (Fin 3) := fun i ↦ {i}
  have hfun : cardSetCoverFn γ = setCoverFn γ (fun _ ↦ (1 : ℝ)) :=
    funext (cardSetCoverFn_eq_setCoverFn γ)
  have hpair02 : submodMutualInfo (cardSetCoverFn γ) (A 0) (A 2) = 0 := by
    rw [submodMutualInfo_cardSetCoverFn]
    have hinter : (A 0).biUnion γ ∩ (A 2).biUnion γ = ∅ := by
      simp [A, γ]
    rw [hinter, Finset.card_empty, Nat.cast_zero]
  have hmulti : submodMultiMutualInfo (cardSetCoverFn γ) s A = 0 := by
    rw [hfun]
    refine submodMultiMutualInfo_setCoverFn_eq_zero_of_pair_zero γ (fun _ ↦ (1 : ℝ))
      (Finset.mem_univ (0 : Fin 3)) (Finset.mem_univ (2 : Fin 3)) (by decide)
      (fun _ ↦ zero_le_one) A ?_
    rwa [← hfun]
  have hnot_pair : ¬ SubmodPairwiseSetIndep (cardSetCoverFn γ) s A := by
    rw [submodPairwiseSetIndep_iff]
    intro h
    have h01 := h (0 : Fin 3) (Finset.mem_univ _) (1 : Fin 3) (Finset.mem_univ _) (by decide)
    rw [submodMutualInfo_cardSetCoverFn] at h01
    have hinter : (A 0).biUnion γ ∩ (A 1).biUnion γ = {0} := by
      simp [A, γ]
    rw [hinter, Finset.card_singleton, Nat.cast_one] at h01
    exact one_ne_zero h01
  have hnot_mut : ¬ SubmodMutuallyIndep (cardSetCoverFn γ) s A := by
    have hpoly := isPolymatroidFn_cardSetCoverFn γ
    exact fun h ↦ hnot_pair (h.pairwiseSetIndep hpoly.submodular hpoly.monotone hpoly.map_empty)
  exact ⟨γ, s, A, Finset.univ_nonempty, hmulti, hnot_pair, hnot_mut⟩

end MultiMutualInfo

end PaperLib.InformationTheory
