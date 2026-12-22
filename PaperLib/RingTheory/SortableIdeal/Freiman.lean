module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.RingTheory.SortableIdeal.FreimanInequality
public import PaperLib.RingTheory.SortableIdeal.PrincipalBorel
public import PaperLib.RingTheory.SortableIdeal.Sorting

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import PaperLib.RingTheory.SortableIdeal.AnalyticSpread
import PaperLib.RingTheory.SortableIdeal.CliqueBasis
import PaperLib.RingTheory.SortableIdeal.Shelling

/-!
# Sortability of `t`-Spread Principal Borel Ideals and Herzog–Zhu's Sortable Freiman Theorem

Combining Sturmfels's sorting calculus (`PaperLib.RingTheory.SortableIdeal.Sorting`), the
explicit generator theory of `t`-spread principal Borel ideals
(`PaperLib.RingTheory.SortableIdeal.TSpread` and
`PaperLib.RingTheory.SortableIdeal.PrincipalBorel`), graded fiber-cone rank formulas and
Freiman's inequality (`PaperLib.RingTheory.SortableIdeal.FreimanInequality`), maximal clique
bases (`PaperLib.RingTheory.SortableIdeal.CliqueBasis`), and Brugesser–Mani lower-hull shelling
(`PaperLib.RingTheory.SortableIdeal.Shelling`), this module establishes:

1. **Ene–Herzog–Qureshi sortability of `t`-spread principal Borel ideals**: Sturmfels's sorting
   operator preserves `t`-spreadness on exponent vectors, every `t`-spread Borel generator finset
   `Fin.tSpreadBorelFinset t idx` is `d`-sortable, and every positive-degree `t`-spread principal
   Borel ideal `B_t(u)` is a sortable monomial ideal.
2. **Herzog–Zhu's chordality characterization of sortable Freiman ideals**: over any field `K`,
   every sortable monomial ideal `I` in `MvPolynomial (Fin n) K` satisfies
   `gradedAnalyticSpread I = (sortedGraph I).cliqueNum`, and `I` is a Freiman ideal if and only if
   `sortedGraph I` is chordal (in particular, any induced cycle of length `4 ≤ m` in
   `sortedGraph I` obstructs the Freiman property), together with concrete `Fin 4` squarefree Borel
   witnesses separating Freiman from non-Freiman ideals.

## Main declarations

- `Finsupp.IsTSpreadExp.sortExpPair_fst`, `Finsupp.IsTSpreadExp.sortExpPair_snd`,
  `Fin.isSortableExpFinset_tSpreadBorelFinset`,
  `MvPolynomial.isSortableIdeal_tSpreadBorel_tupleMonomial`,
  `MvPolynomial.isSortableIdeal_tSpreadBorel_monomial`: preservation of `t`-spreadness under
  sorting and sortability of `t`-spread principal Borel ideals.
- `MvPolynomial.IsSortableIdeal.isEquigenerated`,
  `MvPolynomial.IsSortableIdeal.gradedAnalyticSpread_eq_cliqueNum`,
  `MvPolynomial.IsSortableIdeal.isFreimanIdeal_iff_isChordal_sortedGraph`,
  `MvPolynomial.IsSortableIdeal.not_isFreimanIdeal_of_cycleGraph_embedding`: ideal-level analytic
  spread formula, Herzog–Zhu chordality equivalence, and induced-cycle obstruction.
- `MvPolynomial.isChordal_sortedGraph_tSpreadBorel_fin_four`,
  `MvPolynomial.not_isChordal_sortedGraph_tSpreadBorel_fin_four`,
  `MvPolynomial.isFreimanIdeal_tSpreadBorel_fin_four`,
  `MvPolynomial.not_isFreimanIdeal_tSpreadBorel_fin_four`: concrete `Fin 4` positive and negative
  witnesses.

## References

* Guangjun Zhu, Yakun Zhao, Yijun Cui, *Freiman $t$-spread principal Borel ideals*,
  arXiv:2107.05435 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Ene–Herzog–Qureshi sortability of `t`-spread principal Borel ideals -/

namespace Finsupp
section TSpreadSorting
variable {n t : ℕ}

private lemma sum_Icc_add_sum_Iio_eq_prefixExpSum (δ : Fin n →₀ ℕ) {a b : Fin n} (hab : a ≤ b) :
    (∑ x ∈ Finset.Iio a, δ x) + (∑ x ∈ Finset.Icc a b, δ x) = prefixExpSum δ b := by
  rw [prefixExpSum_def, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; have := Fin.le_def.mp hab
    simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Icc, Finset.mem_Iic, Fin.lt_def,
      Fin.le_def]; omega
  · rw [Finset.disjoint_left]; intro x hxa hxb
    simp only [Finset.mem_Iio, Finset.mem_Icc, Fin.lt_def, Fin.le_def] at hxa hxb; omega

private lemma sum_Iio_sortExpPair (α β : Fin n →₀ ℕ) (a : Fin n) :
    (∑ x ∈ Finset.Iio a, (sortExpPair α β).1 x) =
      ((∑ x ∈ Finset.Iio a, (α x + β x)) + 1) / 2 ∧
    (∑ x ∈ Finset.Iio a, (sortExpPair α β).2 x) =
      (∑ x ∈ Finset.Iio a, (α x + β x)) / 2 := by
  have ha_lt := a.isLt
  rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
  · have hIio : Finset.Iio a = ∅ := by
      ext x; simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, Fin.lt_def, ha0]; omega
    simp [hIio]
  · let a' : Fin n := ⟨a.val - 1, by omega⟩
    have hIio : Finset.Iio a = Finset.Iic a' := by
      ext x; have := x.isLt
      simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, a']; omega
    have hsum_ab : ∑ x ∈ Finset.Iic a', (α x + β x) = prefixExpSum α a' + prefixExpSum β a' := by
      rw [Finset.sum_add_distrib, ← prefixExpSum_def, ← prefixExpSum_def]
    rw [hIio, ← prefixExpSum_def, ← prefixExpSum_def, hsum_ab, prefixExpSum_sortExpPair_fst,
      prefixExpSum_sortExpPair_snd]
    exact ⟨rfl, rfl⟩

private lemma sum_Icc_le_one_of_isTSpreadExp (ht : 1 ≤ t) {γ : Fin n →₀ ℕ}
    (hγ : γ.IsTSpreadExp t) {a b : Fin n} (hab : b.val < a.val + t) :
    ∑ x ∈ Finset.Icc a b, γ x ≤ 1 := by
  classical
  obtain ⟨hsqf, hgap⟩ := (isTSpreadExp_iff_of_one_le ht).mp hγ
  let S := (Finset.Icc a b).filter fun x ↦ x ∈ γ.support
  have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ by
    by_contra hne; simp only [S, Finset.mem_filter, Finset.mem_Icc, Fin.le_def] at hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hgap x₁ hx₁.2 x₂ hx₂.2 hlt; omega
    · have := hgap x₂ hx₂.2 x₁ hx₁.2 hgt; omega
  have hle_sum : ∑ x ∈ Finset.Icc a b, γ x ≤ S.card := by
    have h1 : ∑ x ∈ Finset.Icc a b, γ x ≤ ∑ x ∈ S, 1 := by
      rw [Finset.sum_filter]; refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hx : x ∈ γ.support
      · simp only [hx, ↓reduceIte]; exact hsqf x
      · simp [hx, Finsupp.notMem_support_iff.mp hx]
    simpa using h1
  exact hle_sum.trans hcard

private lemma sum_Icc_sortExpPair_le_one (ht : 1 ≤ t) {α β : Fin n →₀ ℕ}
    (hα : α.IsTSpreadExp t) (hβ : β.IsTSpreadExp t) {a b : Fin n} (hle : a ≤ b)
    (hab : b.val < a.val + t) :
    ∑ x ∈ Finset.Icc a b, (sortExpPair α β).1 x ≤ 1 ∧
      ∑ x ∈ Finset.Icc a b, (sortExpPair α β).2 x ≤ 1 := by
  have hM : ∑ x ∈ Finset.Icc a b, (α x + β x) ≤ 2 := by
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add (sum_Icc_le_one_of_isTSpreadExp ht hα hab)
      (sum_Icc_le_one_of_isTSpreadExp ht hβ hab)
  obtain ⟨hIio₁, hIio₂⟩ := sum_Iio_sortExpPair α β a
  have hp₁ := sum_Icc_add_sum_Iio_eq_prefixExpSum (sortExpPair α β).1 hle
  have hp₂ := sum_Icc_add_sum_Iio_eq_prefixExpSum (sortExpPair α β).2 hle
  have hp_ab : (∑ x ∈ Finset.Iio a, (α x + β x)) + (∑ x ∈ Finset.Icc a b, (α x + β x)) =
      prefixExpSum α b + prefixExpSum β b := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← prefixExpSum_add,
      ← sum_Icc_add_sum_Iio_eq_prefixExpSum (α + β) hle]
    simp [Finset.sum_add_distrib]
  rw [prefixExpSum_sortExpPair_fst, ← hp_ab, hIio₁] at hp₁
  rw [prefixExpSum_sortExpPair_snd, ← hp_ab, hIio₂] at hp₂; omega

private lemma isTSpreadExp_of_forall_sum_Icc_le_one (ht : 1 ≤ t) {γ : Fin n →₀ ℕ}
    (h : ∀ a b : Fin n, a ≤ b → b.val < a.val + t → ∑ x ∈ Finset.Icc a b, γ x ≤ 1) :
    γ.IsTSpreadExp t := by
  refine (isTSpreadExp_iff_of_one_le ht).mpr ⟨fun i ↦ ?_, fun i hi j hj hij ↦ ?_⟩
  · simpa using h i i le_rfl (by omega)
  · by_contra! hlt; have h1 := h i j hij.le hlt
    have hpair : ({i, j} : Finset (Fin n)) ⊆ Finset.Icc i j := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hxj
      · exact Finset.mem_Icc.mpr ⟨le_rfl, hij.le⟩
      · rw [Finset.mem_singleton.mp hxj]; exact Finset.mem_Icc.mpr ⟨hij.le, le_rfl⟩
    have hi1 : 1 ≤ γ i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    have hj1 : 1 ≤ γ j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
    have hsub := Finset.sum_le_sum_of_subset (f := fun x ↦ γ x) hpair
    rw [Finset.sum_pair hij.ne] at hsub; omega

/-- Sturmfels's sorting operator preserves `t`-spreadness in its first output. -/
theorem IsTSpreadExp.sortExpPair_fst {α β : Fin n →₀ ℕ}
    (hα : α.IsTSpreadExp t) (hβ : β.IsTSpreadExp t) : (sortExpPair α β).1.IsTSpreadExp t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact isTSpreadExp_zero _
  · exact isTSpreadExp_of_forall_sum_Icc_le_one ht fun a b hle hab ↦
      (sum_Icc_sortExpPair_le_one ht hα hβ hle hab).1

/-- Sturmfels's sorting operator preserves `t`-spreadness in its second output. -/
theorem IsTSpreadExp.sortExpPair_snd {α β : Fin n →₀ ℕ}
    (hα : α.IsTSpreadExp t) (hβ : β.IsTSpreadExp t) : (sortExpPair α β).2.IsTSpreadExp t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact isTSpreadExp_zero _
  · exact isTSpreadExp_of_forall_sum_Icc_le_one ht fun a b hle hab ↦
      (sum_Icc_sortExpPair_le_one ht hα hβ hle hab).2

end TSpreadSorting
end Finsupp

namespace Fin

/-- **Ene–Herzog–Qureshi sortability of `t`-spread Borel generator sets.** For every spread
parameter `t : ℕ` and bound tuple `idx : Fin d → Fin n`, `Fin.tSpreadBorelFinset t idx` is
`d`-sortable. -/
theorem isSortableExpFinset_tSpreadBorelFinset {d n t : ℕ} (idx : Fin d → Fin n) :
    Finsupp.IsSortableExpFinset d (tSpreadBorelFinset t idx) := by
  rw [Finsupp.isSortableExpFinset_iff]
  refine ⟨fun α hα ↦ degree_eq_of_mem_tSpreadBorelFinset hα, fun α₀ hα β₀ hβ ↦ ?_⟩
  obtain ⟨w₁, hw₁, hle₁, rfl⟩ := mem_tSpreadBorelFinset_iff.mp hα
  obtain ⟨w₂, hw₂, hle₂, rfl⟩ := mem_tSpreadBorelFinset_iff.mp hβ
  have hdeg₁ : (Finsupp.tupleToExp w₁).degree = d := Finsupp.degree_tupleToExp w₁
  have hdeg₂ : (Finsupp.tupleToExp w₂).degree = d := Finsupp.degree_tupleToExp w₂
  have hdom (k : Fin d) : k.val < Finsupp.prefixExpSum (Finsupp.tupleToExp w₁) (idx k) ∧
      k.val < Finsupp.prefixExpSum (Finsupp.tupleToExp w₂) (idx k) := by
    have heq₁ := Finsupp.sortedVarTuple_cast_eq_of_monotone hw₁.monotone
      (Finsupp.tupleToExp_def w₁).symm hdeg₁.symm k
    have heq₂ := Finsupp.sortedVarTuple_cast_eq_of_monotone hw₂.monotone
      (Finsupp.tupleToExp_def w₂).symm hdeg₂.symm k
    have h₁ : (k.cast hdeg₁.symm).val <
        Finsupp.prefixExpSum (Finsupp.tupleToExp w₁) (idx k) := by
      rw [← Finsupp.sortedVarTuple_le_iff, heq₁]; exact hle₁ k
    have h₂ : (k.cast hdeg₂.symm).val <
        Finsupp.prefixExpSum (Finsupp.tupleToExp w₂) (idx k) := by
      rw [← Finsupp.sortedVarTuple_le_iff, heq₂]; exact hle₂ k
    exact ⟨by simpa using h₁, by simpa using h₂⟩
  have mem_comp (γ : Fin n →₀ ℕ) (hdeg : γ.degree = d) (hsp : γ.IsTSpreadExp t)
      (hp : ∀ k : Fin d, k.val < Finsupp.prefixExpSum γ (idx k)) :
      γ ∈ tSpreadBorelFinset t idx := by
    let u : Fin d → Fin n := fun k ↦ Finsupp.sortedVarTuple γ (k.cast hdeg.symm)
    have hu_mono : Monotone u := fun _ _ hjk ↦ Finsupp.sortedVarTuple_mono γ (Fin.le_def.mpr hjk)
    have hu_eq : Finsupp.tupleToExp u = γ := by
      rw [Finsupp.tupleToExp_def]; conv_rhs => rw [← Finsupp.sum_single_sortedVarTuple γ]
      exact Equiv.sum_comp (finCongr hdeg.symm) fun j ↦
        Finsupp.single (Finsupp.sortedVarTuple γ j) 1
    exact mem_tSpreadBorelFinset_iff.mpr ⟨u, (Finsupp.isTSpreadExp_tupleToExp hu_mono).mp
      (hu_eq.symm ▸ hsp), fun k ↦ Finsupp.sortedVarTuple_le_iff.mpr (by simpa using hp k), hu_eq⟩
  refine ⟨mem_comp (Finsupp.sortExpPair (Finsupp.tupleToExp w₁) (Finsupp.tupleToExp w₂)).1
      (Finsupp.degree_sortExpPair_fst_of_degree_eq hdeg₁ hdeg₂)
      (hw₁.isTSpreadExp_tupleToExp.sortExpPair_fst hw₂.isTSpreadExp_tupleToExp) (fun k ↦ ?_),
    mem_comp (Finsupp.sortExpPair (Finsupp.tupleToExp w₁) (Finsupp.tupleToExp w₂)).2
      (Finsupp.degree_sortExpPair_snd_of_degree_eq hdeg₁ hdeg₂)
      (hw₁.isTSpreadExp_tupleToExp.sortExpPair_snd hw₂.isTSpreadExp_tupleToExp) (fun k ↦ ?_)⟩
  · have := hdom k; rw [Finsupp.prefixExpSum_sortExpPair_fst]; omega
  · have := hdom k; rw [Finsupp.prefixExpSum_sortExpPair_snd]; omega

end Fin

namespace MvPolynomial
section TSpreadSortable
variable {d n t : ℕ} {R : Type*} [CommSemiring R]

/-- **Ene–Herzog–Qureshi sortability of `B_t(u)` for tuple monomials.** Over a nontrivial
commutative semiring `R`, for `1 ≤ d` and any `t`-spread tuple `idx : Fin d → Fin n`, the
`t`-spread principal Borel ideal `tSpreadBorel t (tupleMonomial R idx)` is a sortable ideal. -/
theorem isSortableIdeal_tSpreadBorel_tupleMonomial [Nontrivial R] (hd : 1 ≤ d)
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx) :
    IsSortableIdeal (tSpreadBorel t (tupleMonomial R idx)) := by
  rw [isSortableIdeal_iff]
  refine ⟨(isTSpreadStronglyStable_tSpreadBorel_tupleMonomial hidx).isMonomialIdeal, d, hd, ?_⟩
  rw [minimalMonomialFinset_tSpreadBorel_tupleMonomial hidx]
  exact Fin.isSortableExpFinset_tSpreadBorelFinset idx

/-- **Ene–Herzog–Qureshi sortability of `B_t(x^α)`.** Over a nontrivial commutative semiring `R`,
for any `t`-spread exponent `α : Fin n →₀ ℕ` of positive degree `1 ≤ α.degree`, the `t`-spread
principal Borel ideal `tSpreadBorel t (monomial α 1)` is a sortable ideal. -/
theorem isSortableIdeal_tSpreadBorel_monomial [Nontrivial R] {α : Fin n →₀ ℕ}
    (hd : 1 ≤ α.degree) (hα : α.IsTSpreadExp t) :
    IsSortableIdeal (tSpreadBorel t (monomial α (1 : R))) := by
  obtain ⟨idx, hidx, heq⟩ := Finsupp.isTSpreadExp_iff.mp hα
  rw [← heq, ← tupleMonomial_eq_monomial]
  exact isSortableIdeal_tSpreadBorel_tupleMonomial hd hidx

end TSpreadSortable
end MvPolynomial


/-! ### 2. Herzog–Zhu ideal-level Freiman characterization -/

namespace MvPolynomial
section SortableFreiman

/-- Every sortable monomial ideal is equigenerated. -/
theorem IsSortableIdeal.isEquigenerated {n : ℕ} {R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial (Fin n) R)} (hI : IsSortableIdeal I) : IsEquigenerated I := by
  obtain ⟨hmon, d, _, hdB⟩ := isSortableIdeal_iff.mp hI
  exact isEquigenerated_iff.mpr
    ⟨hmon, d, fun α hα ↦ hdB.degree_eq (mem_minimalMonomialFinset_iff.mpr hα)⟩

/-- **Analytic Spread Equals Sorted Clique Number.** Over any field `K`, every sortable monomial
ideal `I` in `MvPolynomial (Fin n) K` satisfies
`gradedAnalyticSpread I = (sortedGraph I).cliqueNum`. -/
theorem IsSortableIdeal.gradedAnalyticSpread_eq_cliqueNum {n : ℕ} {K : Type*} [Field K]
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsSortableIdeal I) :
    gradedAnalyticSpread I = (sortedGraph I).cliqueNum := by
  obtain ⟨hmon, d, hd, hdB⟩ := isSortableIdeal_iff.mp hI
  have hId : IsEquigeneratedOfDeg d I := isEquigeneratedOfDeg_iff.mpr
    ⟨hmon, fun α hα ↦ hdB.degree_eq (mem_minimalMonomialFinset_iff.mpr hα)⟩
  rw [gradedAnalyticSpread_eq_finrank_span_rat hd hId, ← coe_minimalMonomialFinset I,
    sortedGraph_def, hdB.cliqueNum_sortedExpGraph_eq_finrank hd]

/-- **Herzog–Zhu's Sortable Freiman Theorem.** Over any field `K`, a sortable monomial ideal `I` in
`MvPolynomial (Fin n) K` is a Freiman ideal if and only if its sorted graph `sortedGraph I` is
chordal. -/
theorem IsSortableIdeal.isFreimanIdeal_iff_isChordal_sortedGraph {n : ℕ} {K : Type*} [Field K]
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsSortableIdeal I) :
    IsFreimanIdeal I ↔ (sortedGraph I).IsChordal := by
  obtain ⟨hmon, d, hd, hdB⟩ := isSortableIdeal_iff.mp hI
  have hId : IsEquigeneratedOfDeg d I := isEquigeneratedOfDeg_iff.mpr
    ⟨hmon, fun α hα ↦ hdB.degree_eq (mem_minimalMonomialFinset_iff.mpr hα)⟩
  rw [isFreimanIdeal_iff, and_iff_right hI.isEquigenerated, hId.monomialGenCount_sq,
    monomialGenCount_def, hI.gradedAnalyticSpread_eq_cliqueNum, sortedGraph_def]
  refine (Eq.to_iff (congrArg (· = _) (congrArg Finset.card (Finset.ext fun γ ↦ ?_)))).trans
    (hdB.card_add_eq_iff_isChordal hd)
  rw [@Finset.mem_image₂ _ _ _, @Finset.mem_add _ _]

/-- **Induced-Cycle Obstruction for Sortable Freiman Ideals.** Over any field `K`, if `I` is a
sortable monomial ideal in `MvPolynomial (Fin n) K` and `sortedGraph I` admits an induced graph
embedding of `SimpleGraph.cycleGraph m` for some `4 ≤ m`, then `I` is not a Freiman ideal. -/
theorem IsSortableIdeal.not_isFreimanIdeal_of_cycleGraph_embedding {n m : ℕ} {K : Type*}
    [Field K] {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsSortableIdeal I) (hm : 4 ≤ m)
    (hemb : Nonempty (SimpleGraph.cycleGraph m ↪g sortedGraph I)) : ¬ IsFreimanIdeal I := by
  rw [hI.isFreimanIdeal_iff_isChordal_sortedGraph,
    SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro hch; obtain ⟨f⟩ := hemb; exact (hch m hm).false f

end SortableFreiman

/-! ### 3. Concrete `Fin 4` squarefree Borel witnesses -/

section FinFourWitnesses

private lemma isTSpreadTuple_one_pair {a b : Fin 4} (hab : a < b) :
    Fin.IsTSpreadTuple 1 (![a, b] : Fin 2 → Fin 4) := by
  rw [Fin.isTSpreadTuple_iff_forall_succ]; intro j₁ j₂ hj
  fin_cases j₁ <;> fin_cases j₂
  · simp at hj
  · exact Fin.lt_def.mp hab
  · simp at hj
  · simp at hj

private lemma monotone_pair {a b : Fin 4} (hab : a ≤ b) : Monotone (![a, b] : Fin 2 → Fin 4) := by
  intro i j hij; fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact hab
  · exact absurd hij (by decide)
  · exact le_rfl

private lemma isSortedExpPair_tupleToExp_pair_iff {a₁ b₁ a₂ b₂ : Fin 4}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    Finsupp.IsSortedExpPair (Finsupp.tupleToExp (![a₁, b₁] : Fin 2 → Fin 4))
      (Finsupp.tupleToExp (![a₂, b₂] : Fin 2 → Fin 4)) ↔
      (a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ a₂ ≤ b₁) ∨ (a₂ ≤ a₁ ∧ b₂ ≤ b₁ ∧ a₁ ≤ b₂) := by
  rw [Finsupp.isSortedExpPair_iff_interleaving (monotone_pair h₁) (monotone_pair h₂)
    (Finsupp.tupleToExp_def _) (Finsupp.tupleToExp_def _)]
  have hsucc (u v : Fin 2 → Fin 4) :
      (∀ j₁ j₂ : Fin 2, j₁.val + 1 = j₂.val → v j₁ ≤ u j₂) ↔ v 0 ≤ u 1 :=
    ⟨fun h ↦ h 0 1 rfl, fun h j₁ j₂ hj ↦ by
      obtain rfl : j₁ = 0 := Fin.ext (by omega); obtain rfl : j₂ = 1 := Fin.ext (by omega); exact h⟩
  rw [hsucc, hsucc]; simp [Fin.forall_fin_two, and_assoc]

private def witnessPairs13 : Fin 5 → Fin 4 × Fin 4 := ![(0, 3), (1, 2), (0, 1), (0, 2), (1, 3)]

private def witnessCycle23 : Fin 4 → Fin 4 × Fin 4 := ![(0, 1), (0, 3), (2, 3), (1, 2)]

/-- **Positive chordal witness on `Fin 4`.** Over any nontrivial commutative semiring `R`, the
sorted graph of `B_1(X 1 * X 3)` in `MvPolynomial (Fin 4) R` is chordal (`K_5` minus a single
edge). -/
theorem isChordal_sortedGraph_tSpreadBorel_fin_four {R : Type*} [CommSemiring R] [Nontrivial R] :
    SimpleGraph.IsChordal
      (sortedGraph (tSpreadBorel 1 (X (1 : Fin 4) * X (3 : Fin 4) : MvPolynomial (Fin 4) R))) := by
  let idx : Fin 2 → Fin 4 := ![1, 3]
  have hidx : Fin.IsTSpreadTuple 1 idx := isTSpreadTuple_one_pair (by decide)
  have hu : tupleMonomial R idx = X (1 : Fin 4) * X (3 : Fin 4) := by
    rw [tupleMonomial_def, Fin.prod_univ_two]; rfl
  have hmin : minimalMonomialFinset
      (tSpreadBorel 1 (X (1 : Fin 4) * X (3 : Fin 4) : MvPolynomial (Fin 4) R)) =
      Fin.tSpreadBorelFinset 1 idx := by
    rw [← hu, minimalMonomialFinset_tSpreadBorel_tupleMonomial hidx]
  set B := minimalMonomialFinset
    (tSpreadBorel 1 (X (1 : Fin 4) * X (3 : Fin 4) : MvPolynomial (Fin 4) R))
  let tup : Fin 5 → (Fin 2 → Fin 4) := fun i ↦ ![(witnessPairs13 i).1, (witnessPairs13 i).2]
  have htup_lt (i : Fin 5) : (witnessPairs13 i).1 < (witnessPairs13 i).2 := by
    fin_cases i <;> decide
  have htup_mem (i : Fin 5) : Finsupp.tupleToExp (tup i) ∈ B := by
    rw [hmin, Fin.mem_tSpreadBorelFinset_iff]
    refine ⟨tup i, isTSpreadTuple_one_pair (htup_lt i), ?_, rfl⟩; fin_cases i <;> decide
  let toB : Fin 5 → ↥B := fun i ↦ ⟨Finsupp.tupleToExp (tup i), htup_mem i⟩
  have htoB_inj : Function.Injective toB := fun i j h ↦ by
    have heq := (Finsupp.tupleToExp_eq_iff_of_monotone (monotone_pair (htup_lt i).le)
      (monotone_pair (htup_lt j).le)).mp (congrArg Subtype.val h)
    have h0 := congrFun heq 0; have h1 := congrFun heq 1
    fin_cases i <;> fin_cases j <;> simp [witnessPairs13] at h0 h1 <;> rfl
  have htoB_surj : Function.Surjective toB := fun ⟨α, hα⟩ ↦ by
    rw [hmin, Fin.mem_tSpreadBorelFinset_iff] at hα
    obtain ⟨w, hw_sp, hw_le, rfl⟩ := hα
    have hw_lt : w 0 < w 1 := hw_sp.strictMono le_rfl (by decide : (0 : Fin 2) < 1)
    have hw0 := hw_le 0
    have hex : ∃ i : Fin 5, witnessPairs13 i = (w 0, w 1) := by
      have ha : (w 0).val ≤ 1 := Fin.le_def.mp hw0
      have hb_le : (w 1).val ≤ 3 := Fin.le_def.mp (hw_le 1)
      have hlt : (w 0).val < (w 1).val := Fin.lt_def.mp hw_lt
      rcases Nat.eq_zero_or_pos (w 0).val with ha0 | ha1
      · rcases (by omega : (w 1).val = 1 ∨ (w 1).val = 2 ∨ (w 1).val = 3) with hb1 | hb2 | hb3
        · exact ⟨2, Prod.ext (Fin.ext ha0.symm) (Fin.ext hb1.symm)⟩
        · exact ⟨3, Prod.ext (Fin.ext ha0.symm) (Fin.ext hb2.symm)⟩
        · exact ⟨0, Prod.ext (Fin.ext ha0.symm) (Fin.ext hb3.symm)⟩
      · have ha_eq : (w 0).val = 1 := by omega
        rcases (by omega : (w 1).val = 2 ∨ (w 1).val = 3) with hb2 | hb3
        · exact ⟨1, Prod.ext (Fin.ext ha_eq.symm) (Fin.ext hb2.symm)⟩
        · exact ⟨4, Prod.ext (Fin.ext ha_eq.symm) (Fin.ext hb3.symm)⟩
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, Subtype.ext (congrArg Finsupp.tupleToExp ?_)⟩
    funext r; fin_cases r
    · exact congrArg Prod.fst hi
    · exact congrArg Prod.snd hi
  let σ₀ : Fin 5 ≃ ↥B := Equiv.ofBijective toB ⟨htoB_inj, htoB_surj⟩
  have hcard : Fintype.card ↥B = 5 := by rw [← Fintype.card_fin 5]; exact Fintype.card_congr σ₀.symm
  let σ : Fin (Fintype.card ↥B) ≃ ↥B := (finCongr hcard).trans σ₀
  rw [SimpleGraph.isChordal_iff_exists_isPerfectElimination]
  refine ⟨σ, SimpleGraph.isPerfectElimination_iff.mpr fun i j k hij hik hjk hadj_j hadj_k ↦ ?_⟩
  let i' : Fin 5 := finCongr hcard i
  let j' : Fin 5 := finCongr hcard j
  let k' : Fin 5 := finCongr hcard k
  have hij' : i' < j' := hij; have hik' : i' < k' := hik
  have hjk' : j' ≠ k' := fun h ↦ hjk ((finCongr hcard).injective h)
  have hσ (x : Fin (Fintype.card ↥B)) : σ x = toB (finCongr hcard x) := rfl
  rw [hσ, hσ, sortedGraph_adj] at hadj_j hadj_k ⊢
  refine ⟨htoB_inj.ne hjk', ?_⟩
  have hs_ij := (isSortedExpPair_tupleToExp_pair_iff (htup_lt i').le (htup_lt j').le).mp hadj_j.2
  have hs_ik := (isSortedExpPair_tupleToExp_pair_iff (htup_lt i').le (htup_lt k').le).mp hadj_k.2
  rw [isSortedExpPair_tupleToExp_pair_iff (htup_lt j').le (htup_lt k').le]
  have hj1 : j' ≠ 1 := fun h ↦ by
    have hi0 : i' = 0 := Fin.ext (by have := Fin.lt_def.mp hij'; rw [h] at this; omega)
    rw [hi0, h] at hs_ij; exact absurd hs_ij (by decide)
  have hk1 : k' ≠ 1 := fun h ↦ by
    have hi0 : i' = 0 := Fin.ext (by have := Fin.lt_def.mp hik'; rw [h] at this; omega)
    rw [hi0, h] at hs_ik; exact absurd hs_ik (by decide)
  have hj2 : 2 ≤ j'.val := by
    have := Fin.lt_def.mp hij'; have := Fin.val_ne_of_ne hj1; omega
  have hk2 : 2 ≤ k'.val := by
    have := Fin.lt_def.mp hik'; have := Fin.val_ne_of_ne hk1; omega
  have hcases (x : Fin 5) (hx : 2 ≤ x.val) : x = 2 ∨ x = 3 ∨ x = 4 := by
    fin_cases x <;> simp at hx ⊢
  rcases hcases j' hj2 with hj_eq | hj_eq | hj_eq <;>
    rcases hcases k' hk2 with hk_eq | hk_eq | hk_eq <;>
    (rw [hj_eq, hk_eq] at hjk' ⊢; first | exact absurd rfl hjk' | decide)

private noncomputable def cycleFourEmbTSpreadBorel {R : Type*} [CommSemiring R] [Nontrivial R] :
    SimpleGraph.cycleGraph 4 ↪g
      sortedGraph (tSpreadBorel 1 (X (2 : Fin 4) * X (3 : Fin 4) : MvPolynomial (Fin 4) R)) := by
  let idx : Fin 2 → Fin 4 := ![2, 3]
  have hidx : Fin.IsTSpreadTuple 1 idx := isTSpreadTuple_one_pair (by decide)
  have hu : tupleMonomial R idx = X (2 : Fin 4) * X (3 : Fin 4) := by
    rw [tupleMonomial_def, Fin.prod_univ_two]; rfl
  have hmin : minimalMonomialFinset
      (tSpreadBorel 1 (X (2 : Fin 4) * X (3 : Fin 4) : MvPolynomial (Fin 4) R)) =
      Fin.tSpreadBorelFinset 1 idx := by
    rw [← hu, minimalMonomialFinset_tSpreadBorel_tupleMonomial hidx]
  let tup : Fin 4 → (Fin 2 → Fin 4) := fun i ↦ ![(witnessCycle23 i).1, (witnessCycle23 i).2]
  have htup_lt (i : Fin 4) : (witnessCycle23 i).1 < (witnessCycle23 i).2 := by
    fin_cases i <;> decide
  have htup_mem (i : Fin 4) : Finsupp.tupleToExp (tup i) ∈ minimalMonomialFinset
      (tSpreadBorel 1 (X (2 : Fin 4) * X (3 : Fin 4) : MvPolynomial (Fin 4) R)) := by
    rw [hmin, Fin.mem_tSpreadBorelFinset_iff]
    refine ⟨tup i, isTSpreadTuple_one_pair (htup_lt i), ?_, rfl⟩; fin_cases i <;> decide
  let f : Fin 4 → ↥(minimalMonomialFinset
      (tSpreadBorel 1 (X (2 : Fin 4) * X (3 : Fin 4) : MvPolynomial (Fin 4) R))) :=
    fun i ↦ ⟨Finsupp.tupleToExp (tup i), htup_mem i⟩
  have hf_inj : Function.Injective f := fun i j h ↦ by
    have heq := (Finsupp.tupleToExp_eq_iff_of_monotone (monotone_pair (htup_lt i).le)
      (monotone_pair (htup_lt j).le)).mp (congrArg Subtype.val h)
    have h0 := congrFun heq 0; have h1 := congrFun heq 1
    fin_cases i <;> fin_cases j <;> simp [witnessCycle23] at h0 h1 <;> rfl
  refine ⟨⟨f, hf_inj⟩, fun {i j} ↦ ?_⟩
  change (sortedGraph _).Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph 4).Adj i j
  rw [sortedGraph_adj, hf_inj.ne_iff]
  change (i ≠ j ∧ Finsupp.IsSortedExpPair (Finsupp.tupleToExp (tup i))
      (Finsupp.tupleToExp (tup j))) ↔ (SimpleGraph.cycleGraph 4).Adj i j
  rw [isSortedExpPair_tupleToExp_pair_iff (htup_lt i).le (htup_lt j).le,
    SimpleGraph.cycleGraph_adj']
  fin_cases i <;> fin_cases j <;> decide

/-- **Negative chordal witness on `Fin 4`.** Over any nontrivial commutative semiring `R`, the
sorted graph of `B_1(X 2 * X 3)` in `MvPolynomial (Fin 4) R` contains an induced `4`-cycle and is
therefore not chordal. -/
theorem not_isChordal_sortedGraph_tSpreadBorel_fin_four {R : Type*} [CommSemiring R]
    [Nontrivial R] :
    ¬ SimpleGraph.IsChordal
      (sortedGraph (tSpreadBorel 1 (X (2 : Fin 4) * X (3 : Fin 4) : MvPolynomial (Fin 4) R))) := by
  rw [SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro h; exact (h 4 le_rfl).false cycleFourEmbTSpreadBorel

/-- **Positive squarefree Borel Freiman witness on `Fin 4`.** In `MvPolynomial (Fin 4) ℚ`, the
`1`-spread principal Borel ideal `B_1(X 1 * X 3)` is a Freiman ideal. -/
theorem isFreimanIdeal_tSpreadBorel_fin_four :
    IsFreimanIdeal (tSpreadBorel 1 (X (1 : Fin 4) * X (3 : Fin 4) : MvPolynomial (Fin 4) ℚ)) := by
  let idx : Fin 2 → Fin 4 := ![1, 3]
  have hidx : Fin.IsTSpreadTuple 1 idx := isTSpreadTuple_one_pair (by decide)
  have hu : tupleMonomial ℚ idx = X (1 : Fin 4) * X (3 : Fin 4) := by
    rw [tupleMonomial_def, Fin.prod_univ_two]; rfl
  have hsort : IsSortableIdeal
      (tSpreadBorel 1 (X (1 : Fin 4) * X (3 : Fin 4) : MvPolynomial (Fin 4) ℚ)) := by
    rw [← hu]; exact isSortableIdeal_tSpreadBorel_tupleMonomial (by omega) hidx
  exact hsort.isFreimanIdeal_iff_isChordal_sortedGraph.mpr
    (isChordal_sortedGraph_tSpreadBorel_fin_four (R := ℚ))

/-- **Negative squarefree Borel non-Freiman witness on `Fin 4`.** In `MvPolynomial (Fin 4) ℚ`, the
`1`-spread principal Borel ideal `B_1(X 2 * X 3)` is sortable of degree `2` (`6` generators) yet is
not a Freiman ideal. -/
theorem not_isFreimanIdeal_tSpreadBorel_fin_four :
    ¬ IsFreimanIdeal
      (tSpreadBorel 1 (X (2 : Fin 4) * X (3 : Fin 4) : MvPolynomial (Fin 4) ℚ)) := by
  let idx : Fin 2 → Fin 4 := ![2, 3]
  have hidx : Fin.IsTSpreadTuple 1 idx := isTSpreadTuple_one_pair (by decide)
  have hu : tupleMonomial ℚ idx = X (2 : Fin 4) * X (3 : Fin 4) := by
    rw [tupleMonomial_def, Fin.prod_univ_two]; rfl
  have hsort : IsSortableIdeal
      (tSpreadBorel 1 (X (2 : Fin 4) * X (3 : Fin 4) : MvPolynomial (Fin 4) ℚ)) := by
    rw [← hu]; exact isSortableIdeal_tSpreadBorel_tupleMonomial (by omega) hidx
  exact hsort.not_isFreimanIdeal_of_cycleGraph_embedding (m := 4) le_rfl ⟨cycleFourEmbTSpreadBorel⟩

end FinFourWitnesses
end MvPolynomial
