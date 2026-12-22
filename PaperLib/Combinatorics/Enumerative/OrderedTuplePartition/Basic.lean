module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Data.Fintype.Powerset

/-!
# Ordered Tuple Partitions: Basic Theory, Color Words, Enumeration, and Permutations

This module develops the foundational combinatorics of ordered $N$-tuple partitions
$I = (I_0, \dots, I_{N-1})$ of $\mathrm{Fin}\,n$ with prescribed part cardinalities
$w : \mathrm{Fin}\,N \to \mathbb{N}$. Such partitions parametrize $n$-point operator
weight spaces and coordinate partial flags of type $A_{N-1}$.

## Main definitions

- `PaperLib.OrderedTuplePartition`: ordered $N$-tuple of pairwise disjoint finsets covering
  `Fin n` with prescribed part cardinalities `w l`, with `@[ext]`, `DecidableEq`, and `Fintype`
  instances.
- `PaperLib.OrderedTuplePartition.colorOf`, `PaperLib.OrderedTuplePartition.ofColorWord`,
  `PaperLib.OrderedTuplePartition.equivColorWord`: canonical bijection with color words
  `μ : Fin n → Fin N` whose color fibers have cardinalities `w l`.
- `PaperLib.OrderedTuplePartition.prefixSize`, `PaperLib.OrderedTuplePartition.strictPrefixSize`,
  `PaperLib.OrderedTuplePartition.prefixUnion`, `PaperLib.OrderedTuplePartition.prefixOrderIso`,
  `PaperLib.OrderedTuplePartition.sortedElem`, `PaperLib.OrderedTuplePartition.partOrderIso`,
  `PaperLib.OrderedTuplePartition.sortedPartElem`,
  `PaperLib.OrderedTuplePartition.prefixInclusionEmb`: cumulative prefix sizes and unions,
  strictly increasing enumerations, order isomorphisms, and cross-level rank embeddings.
- `PaperLib.OrderedTuplePartition.permAct`, `PaperLib.OrderedTuplePartition.instMulActionPerm`,
  `PaperLib.OrderedTuplePartition.reversePerm`: left action of `Equiv.Perm (Fin n)` and its
  longest reversal involution `σ₀(j) = n - 1 - j`.

## Main results

- `PaperLib.OrderedTuplePartition.card_orderedTuplePartition`,
  `PaperLib.OrderedTuplePartition.card_orderedTuplePartition_mul_prod_factorial`,
  `PaperLib.OrderedTuplePartition.card_orderedTuplePartition_eq_zero_of_sum_ne`,
  `PaperLib.OrderedTuplePartition.nonempty_iff`: exact multinomial and factorial cardinality
  formulas and nonemptiness criterion.
- `PaperLib.OrderedTuplePartition.card_prefixUnion`,
  `PaperLib.OrderedTuplePartition.prefixUnion_mono`,
  `PaperLib.OrderedTuplePartition.prefixUnion_last`,
  `PaperLib.OrderedTuplePartition.eq_of_prefixUnion_eq`,
  `PaperLib.OrderedTuplePartition.sortedElem_strictMono`,
  `PaperLib.OrderedTuplePartition.sortedElem_eq_of_strictMono`,
  `PaperLib.OrderedTuplePartition.eq_of_sortedElem_eq`: prefix-union and sorted-enumeration theory.
- `PaperLib.OrderedTuplePartition.colorOf_smul`,
  `PaperLib.OrderedTuplePartition.prefixUnion_smul`,
  `PaperLib.OrderedTuplePartition.sortedElem_reversePerm_smul`: equivariance of color words,
  prefix unions, and sorted enumerations under permutations and reversal.

## References

- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  DOI `10.1017/cbo9780511805967`.
- D. Gale, "Optimal assignments in an ordered set: An application of matroid theory,"
  *J. Combin. Theory* **4** (1968), no. 2, 176–180, DOI `10.1016/s0021-9800(68)80039-0`.
- R. Rimányi, V. Tarasov, and A. N. Varchenko, "Partial flag varieties, stable envelopes, and
  weight functions," *Quantum Topol.* **6** (2015), no. 2, 333–364, DOI `10.4171/qt/65`.
* Yuhan Jiang, *The doubly asymmetric simple exclusion process, the colored Boolean process, and
  the restricted random growth model*, arXiv:2312.09427 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped Nat

namespace PaperLib

/-- An ordered $N$-tuple partition $I = (I_0, \dots, I_{N-1})$ of $\mathrm{Fin}\,n$ with prescribed
part cardinalities $w : \mathrm{Fin}\,N \to \mathbb{N}$: a family of pairwise disjoint
finsets `parts l : Finset (Fin n)` whose union is `Finset.univ` and whose cardinalities satisfy
`(parts l).card = w l` for all `l : Fin N`. -/
@[ext]
structure OrderedTuplePartition (n N : ℕ) (w : Fin N → ℕ) where
  /-- The `l`-th part `I_l ⊆ Fin n` of the ordered partition. -/
  parts : Fin N → Finset (Fin n)
  /-- Distinct parts are pairwise disjoint. -/
  pairwiseDisjoint : Pairwise (Function.onFun Disjoint parts)
  /-- The union of all parts covers `Fin n`. -/
  biUnion_eq_univ : Finset.univ.biUnion parts = Finset.univ
  /-- Each part `I_l` has prescribed cardinality `w l`. -/
  card_parts : ∀ l : Fin N, (parts l).card = w l

namespace OrderedTuplePartition

section Basic

variable {n N : ℕ} {w : Fin N → ℕ}

instance instDecidableEq : DecidableEq (OrderedTuplePartition n N w) :=
  fun I J ↦ decidable_of_iff (I.parts = J.parts) OrderedTuplePartition.ext_iff.symm

/-- Distinct parts of an ordered tuple partition are disjoint. -/
lemma parts_disjoint (I : OrderedTuplePartition n N w) {k l : Fin N} (h : k ≠ l) :
    Disjoint (I.parts k) (I.parts l) :=
  I.pairwiseDisjoint h

/-- Every element of `Fin n` belongs to a unique part of an ordered tuple partition. -/
theorem existsUnique_mem_parts (I : OrderedTuplePartition n N w) (j : Fin n) :
    ∃! l : Fin N, j ∈ I.parts l := by
  have hj : j ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j
  rw [← I.biUnion_eq_univ, Finset.mem_biUnion] at hj
  rcases hj with ⟨l, _, hjl⟩
  refine ⟨l, hjl, fun k hjk ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (I.parts_disjoint hne) hjk hjl

/-- If an ordered tuple partition of `Fin n` with part sizes `w` exists, then the part sizes sum
to `n`. -/
theorem sum_card_eq (I : OrderedTuplePartition n N w) : ∑ l : Fin N, w l = n := by
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin N)) : Set (Fin N)) I.parts :=
    fun _ _ _ _ h ↦ I.pairwiseDisjoint h
  have hcard := congr_arg Finset.card I.biUnion_eq_univ
  rw [Finset.card_biUnion hdisj, Finset.card_univ, Fintype.card_fin] at hcard
  simpa [I.card_parts] using hcard

/-- If `∑ l, w l ≠ n`, then there is no ordered tuple partition of `Fin n` with part sizes `w`. -/
theorem isEmpty_of_sum_ne (h : ∑ l : Fin N, w l ≠ n) :
    IsEmpty (OrderedTuplePartition n N w) :=
  ⟨fun I ↦ h I.sum_card_eq⟩

/-- Cast an ordered tuple partition along equalities of ground-set size and part-size vector. -/
def cast {m m' : ℕ} {μ μ' : Fin N → ℕ} (hm : m = m') (hμ : μ = μ')
    (I : OrderedTuplePartition m N μ) : OrderedTuplePartition m' N μ' where
  parts l := (I.parts l).map (Fin.castOrderIso hm).toEmbedding
  pairwiseDisjoint := fun _ _ hkl ↦ (Finset.disjoint_map _).mpr (I.pairwiseDisjoint hkl)
  biUnion_eq_univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      OrderIso.coe_toEquiv, Equiv.coe_toEmbedding, Fin.castOrderIso_apply, iff_true]
    obtain ⟨l, hl, _⟩ := I.existsUnique_mem_parts (j.cast hm.symm)
    exact ⟨l, j.cast hm.symm, hl, by simp⟩
  card_parts l := by rw [Finset.card_map, I.card_parts l, hμ]

lemma cast_def {m m' : ℕ} {μ μ' : Fin N → ℕ} (hm : m = m') (hμ : μ = μ')
    (I : OrderedTuplePartition m N μ) :
    (cast hm hμ I).parts = fun l ↦ (I.parts l).map (Fin.castOrderIso hm).toEmbedding :=
  by rfl

@[simp, grind =]
lemma parts_cast {m m' : ℕ} {μ μ' : Fin N → ℕ} (hm : m = m') (hμ : μ = μ')
    (I : OrderedTuplePartition m N μ) (l : Fin N) :
    (cast hm hμ I).parts l = (I.parts l).map (Fin.castOrderIso hm).toEmbedding :=
  by rfl

@[simp, grind =]
lemma cast_rfl (I : OrderedTuplePartition n N w) : cast rfl rfl I = I := by
  ext l j; simp

@[simp, grind =]
lemma cast_cast {m₁ m₂ m₃ : ℕ} {μ₁ μ₂ μ₃ : Fin N → ℕ} (hm₁ : m₁ = m₂) (hm₂ : m₂ = m₃)
    (hμ₁ : μ₁ = μ₂) (hμ₂ : μ₂ = μ₃) (I : OrderedTuplePartition m₁ N μ₁) :
    cast hm₂ hμ₂ (cast hm₁ hμ₁ I) = cast (hm₁.trans hm₂) (hμ₁.trans hμ₂) I := by
  subst hm₁ hm₂ hμ₁ hμ₂; simp

end Basic

/-! ### Color-word representation and multinomial cardinality -/

section ColorWord

variable {n N : ℕ} {w : Fin N → ℕ}

/-- The color (part index) `μ_I(j) ∈ Fin N` of an element `j ∈ Fin n` in an ordered tuple
partition `I`. -/
def colorOf (I : OrderedTuplePartition n N w) (j : Fin n) : Fin N :=
  (Finset.univ.filter (fun l : Fin N ↦ j ∈ I.parts l)).min' (by
    obtain ⟨l, hl, _⟩ := I.existsUnique_mem_parts j
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩)

lemma colorOf_def (I : OrderedTuplePartition n N w) (j : Fin n) :
    I.colorOf j =
      (Finset.univ.filter (fun l : Fin N ↦ j ∈ I.parts l)).min' (by
        obtain ⟨l, hl, _⟩ := I.existsUnique_mem_parts j
        exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩) :=
  by rfl

/-- Every element `j : Fin n` lies in the part indexed by `I.colorOf j`. -/
lemma mem_parts_colorOf (I : OrderedTuplePartition n N w) (j : Fin n) :
    j ∈ I.parts (I.colorOf j) := by
  have hmem := Finset.min'_mem (Finset.univ.filter (fun l : Fin N ↦ j ∈ I.parts l)) (by
    obtain ⟨l, hl, _⟩ := I.existsUnique_mem_parts j
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

@[simp, grind =]
lemma mem_parts_iff (I : OrderedTuplePartition n N w) {l : Fin N} {j : Fin n} :
    j ∈ I.parts l ↔ I.colorOf j = l := by
  constructor
  · intro hjl
    obtain ⟨_, _, huniq⟩ := I.existsUnique_mem_parts j
    exact (huniq _ (I.mem_parts_colorOf j)).trans (huniq _ hjl).symm
  · rintro rfl
    exact I.mem_parts_colorOf j

lemma colorOf_eq_iff (I : OrderedTuplePartition n N w) {j : Fin n} {l : Fin N} :
    I.colorOf j = l ↔ j ∈ I.parts l :=
  I.mem_parts_iff.symm

@[simp]
lemma filter_colorOf_eq (I : OrderedTuplePartition n N w) (l : Fin N) :
    Finset.univ.filter (fun j : Fin n ↦ I.colorOf j = l) = I.parts l := by
  ext j; simp

lemma card_filter_colorOf (I : OrderedTuplePartition n N w) (l : Fin N) :
    (Finset.univ.filter (fun j : Fin n ↦ I.colorOf j = l)).card = w l := by
  rw [filter_colorOf_eq, I.card_parts l]

/-- An ordered tuple partition is uniquely determined by its color word. -/
theorem colorOf_injective : Function.Injective (colorOf (n := n) (N := N) (w := w)) := by
  intro I J h
  ext l j
  simp [h]

@[simp, grind =]
lemma colorOf_cast {m m' : ℕ} {μ μ' : Fin N → ℕ} (hm : m = m') (hμ : μ = μ')
    (I : OrderedTuplePartition m N μ) (j : Fin m') :
    (cast hm hμ I).colorOf j = I.colorOf (j.cast hm.symm) := by
  rw [colorOf_eq_iff, parts_cast, Finset.mem_map]
  exact ⟨j.cast hm.symm, I.mem_parts_colorOf _, by simp⟩

/-- Construct an ordered tuple partition from a color word `μ : Fin n → Fin N` whose color fibers
have cardinalities `w l`. -/
def ofColorWord (μ : Fin n → Fin N)
    (hμ : ∀ l : Fin N, (Finset.univ.filter (fun j : Fin n ↦ μ j = l)).card = w l) :
    OrderedTuplePartition n N w where
  parts l := Finset.univ.filter (fun j : Fin n ↦ μ j = l)
  pairwiseDisjoint := fun _ _ hkl ↦
    Finset.disjoint_filter.mpr fun _ _ hk hl ↦ hkl (hk.symm.trans hl)
  biUnion_eq_univ := by ext j; simp
  card_parts := hμ

lemma ofColorWord_def (μ : Fin n → Fin N)
    (hμ : ∀ l : Fin N, (Finset.univ.filter (fun j : Fin n ↦ μ j = l)).card = w l) :
    (ofColorWord μ hμ).parts = fun l ↦ Finset.univ.filter (fun j : Fin n ↦ μ j = l) :=
  by rfl

@[simp, grind =]
lemma parts_ofColorWord (μ : Fin n → Fin N)
    (hμ : ∀ l : Fin N, (Finset.univ.filter (fun j : Fin n ↦ μ j = l)).card = w l) (l : Fin N) :
    (ofColorWord μ hμ).parts l = Finset.univ.filter (fun j : Fin n ↦ μ j = l) :=
  by rfl

@[simp, grind =]
lemma colorOf_ofColorWord (μ : Fin n → Fin N)
    (hμ : ∀ l : Fin N, (Finset.univ.filter (fun j : Fin n ↦ μ j = l)).card = w l) (j : Fin n) :
    (ofColorWord μ hμ).colorOf j = μ j := by
  rw [colorOf_eq_iff, parts_ofColorWord]; simp

@[simp, grind =]
lemma ofColorWord_colorOf (I : OrderedTuplePartition n N w) :
    ofColorWord I.colorOf I.card_filter_colorOf = I := by
  ext l j; simp

/-- Canonical equivalence between ordered $N$-tuple partitions of `Fin n` with part sizes `w` and
color words `μ : Fin n → Fin N` with fiber cardinalities `w l`. -/
def equivColorWord (n N : ℕ) (w : Fin N → ℕ) :
    OrderedTuplePartition n N w ≃
      { μ : Fin n → Fin N //
        ∀ l : Fin N, (Finset.univ.filter (fun j : Fin n ↦ μ j = l)).card = w l } where
  toFun I := ⟨I.colorOf, I.card_filter_colorOf⟩
  invFun μ := ofColorWord μ.val μ.property
  left_inv I := ofColorWord_colorOf I
  right_inv μ := Subtype.ext (funext fun j ↦ colorOf_ofColorWord μ.val μ.property j)

lemma equivColorWord_def (n N : ℕ) (w : Fin N → ℕ) (I : OrderedTuplePartition n N w) :
    (equivColorWord n N w I : Fin n → Fin N) = I.colorOf :=
  by rfl

@[simp, grind =]
lemma equivColorWord_apply (n N : ℕ) (w : Fin N → ℕ) (I : OrderedTuplePartition n N w) :
    (equivColorWord n N w I).val = I.colorOf :=
  by rfl

@[simp, grind =]
lemma equivColorWord_symm_apply (n N : ℕ) (w : Fin N → ℕ)
    (μ : { μ : Fin n → Fin N //
      ∀ l : Fin N, (Finset.univ.filter (fun j : Fin n ↦ μ j = l)).card = w l }) :
    (equivColorWord n N w).symm μ = ofColorWord μ.val μ.property :=
  by rfl

instance instFintype (n N : ℕ) (w : Fin N → ℕ) : Fintype (OrderedTuplePartition n N w) :=
  Fintype.ofEquiv _ (equivColorWord n N w).symm

private def splitFirstEquiv {n N : ℕ} {w : Fin (N + 1) → ℕ} :
    OrderedTuplePartition n (N + 1) w ≃
      { S : Finset (Fin n) // S.card = w 0 } ×
        OrderedTuplePartition (n - w 0) N (fun l ↦ w l.succ) where
  toFun I :=
    let S := I.parts 0
    have hcard : Sᶜ.card = n - w 0 := by
      rw [Finset.card_compl, Fintype.card_fin, I.card_parts 0]
    let e := Sᶜ.orderIsoOfFin hcard
    (⟨S, I.card_parts 0⟩,
      { parts := fun l ↦
          Finset.univ.filter (fun a : Fin (n - w 0) ↦ (e a : Fin n) ∈ I.parts l.succ)
        pairwiseDisjoint := fun _ _ hkl ↦
          Finset.disjoint_filter.mpr fun _ _ hk hl ↦
            Finset.disjoint_left.mp (I.parts_disjoint (Fin.succ_injective _ |>.ne hkl)) hk hl
        biUnion_eq_univ := by
          ext a
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true]
          have hne0 : I.colorOf (e a : Fin n) ≠ 0 :=
            fun h0 ↦ Finset.mem_compl.mp (e a).property (I.mem_parts_iff.mpr h0)
          obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr hne0
          exact ⟨l, I.mem_parts_iff.mpr hl.symm⟩
        card_parts := fun l ↦ by
          have hsub : I.parts l.succ ⊆ Sᶜ :=
            Finset.subset_compl_iff_disjoint_left.mpr
              (I.parts_disjoint (Fin.succ_ne_zero l).symm)
          let f : Fin (n - w 0) ↪ Fin n := (Sᶜ.orderEmbOfFin hcard).toEmbedding
          have himg : (Finset.univ.filter
              (fun a : Fin (n - w 0) ↦ (e a : Fin n) ∈ I.parts l.succ)).map f =
              I.parts l.succ := by
            ext j
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, f,
              RelEmbedding.coe_toEmbedding, e]
            exact ⟨fun ⟨_, ha, hEq⟩ ↦ hEq ▸ ha, fun hj ↦
              ⟨(Sᶜ.orderIsoOfFin hcard).symm ⟨j, hsub hj⟩,
                by simpa [Finset.coe_orderIsoOfFin_apply] using hj,
                by simp [← Finset.coe_orderIsoOfFin_apply]⟩⟩
          rw [← Finset.card_map f, himg, I.card_parts l.succ] })
  invFun p :=
    let S := p.1.val
    have hcard : Sᶜ.card = n - w 0 := by
      rw [Finset.card_compl, Fintype.card_fin, p.1.property]
    let e := Sᶜ.orderEmbOfFin hcard
    { parts := Fin.cases S (fun l ↦ (p.2.parts l).map e.toEmbedding)
      pairwiseDisjoint := by
        let P : Fin (N + 1) → Finset (Fin n) :=
          Fin.cases S (fun l ↦ (p.2.parts l).map e.toEmbedding)
        change ∀ ⦃k l : Fin (N + 1)⦄, k ≠ l → Disjoint (P k) (P l)
        intro k
        refine Fin.cases (motive := fun k ↦ ∀ ⦃l : Fin (N + 1)⦄, k ≠ l → Disjoint (P k) (P l))
          ?_ (fun k' ↦ ?_) k
        · intro l
          refine Fin.cases (motive := fun l ↦ (0 : Fin (N + 1)) ≠ l → Disjoint (P 0) (P l))
            (fun h ↦ (h rfl).elim) (fun l' _ ↦ ?_) l
          change Disjoint S ((p.2.parts l').map e.toEmbedding)
          rw [Finset.disjoint_left]
          intro j hjS hjmap
          rcases Finset.mem_map.mp hjmap with ⟨a, _, rfl⟩
          exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hcard a) hjS
        · intro l
          refine Fin.cases (motive := fun l ↦ k'.succ ≠ l → Disjoint (P k'.succ) (P l))
            (fun _ ↦ ?_) (fun l' h' ↦ ?_) l
          · change Disjoint ((p.2.parts k').map e.toEmbedding) S
            rw [Finset.disjoint_right]
            intro j hjS hjmap
            rcases Finset.mem_map.mp hjmap with ⟨a, _, rfl⟩
            exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hcard a) hjS
          · change Disjoint ((p.2.parts k').map e.toEmbedding) ((p.2.parts l').map e.toEmbedding)
            exact (Finset.disjoint_map _).mpr
              (p.2.parts_disjoint fun h ↦ h' (congr_arg Fin.succ h))
      biUnion_eq_univ := by
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        by_cases hj : j ∈ S
        · exact ⟨0, by simpa using hj⟩
        · let a := (Sᶜ.orderIsoOfFin hcard).symm ⟨j, Finset.mem_compl.mpr hj⟩
          obtain ⟨l, hl, _⟩ := p.2.existsUnique_mem_parts a
          exact ⟨l.succ, by
            rw [Fin.cases_succ, Finset.mem_map]
            exact ⟨a, hl, by simp [a, e, ← Finset.coe_orderIsoOfFin_apply]⟩⟩
      card_parts := Fin.cases p.1.property (fun l ↦ by
        rw [Fin.cases_succ, Finset.card_map, p.2.card_parts l]) }
  left_inv I := by
    ext l j
    refine Fin.cases (by simp) (fun l' ↦ ?_) l
    simp only [Fin.cases_succ, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨_, ha, hEq⟩ ↦ hEq ▸ ha, fun hj ↦ ?_⟩
    have hcard : (I.parts 0)ᶜ.card = n - w 0 := by
      rw [Finset.card_compl, Fintype.card_fin, I.card_parts 0]
    have hjc : j ∈ (I.parts 0)ᶜ :=
      Finset.mem_compl.mpr (Finset.disjoint_right.mp
        (I.parts_disjoint (Fin.succ_ne_zero l').symm) hj)
    exact ⟨((I.parts 0)ᶜ.orderIsoOfFin hcard).symm ⟨j, hjc⟩, by simpa using hj,
      by simp [← Finset.coe_orderIsoOfFin_apply]⟩
  right_inv := by
    rintro ⟨⟨S, hS⟩, J⟩
    refine Prod.ext (Subtype.ext (by ext j; simp)) ?_
    ext l a
    have hcard : Sᶜ.card = n - w 0 := by rw [Finset.card_compl, Fintype.card_fin, hS]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.cases_succ, Finset.mem_map,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨a', ha', hEq⟩
      have haEq : a' = a := (Sᶜ.orderEmbOfFin hcard).injective hEq
      exact haEq ▸ ha'
    · intro ha
      exact ⟨a, ha, rfl⟩

/-- Exact multinomial cardinality of the set of ordered $N$-tuple partitions of `Fin n` with
prescribed part sizes `w` summing to `n`. -/
theorem card_orderedTuplePartition {n N : ℕ} {w : Fin N → ℕ} (hsum : ∑ l : Fin N, w l = n) :
    Fintype.card (OrderedTuplePartition n N w) = Nat.multinomial Finset.univ w := by
  induction N generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using hsum.symm
    subst hn
    have : Unique (OrderedTuplePartition 0 0 w) :=
      { default :=
          { parts := Fin.elim0
            pairwiseDisjoint := fun i ↦ Fin.elim0 i
            biUnion_eq_univ := by ext j; exact Fin.elim0 j
            card_parts := fun i ↦ Fin.elim0 i }
        uniq := fun I ↦ by ext i; exact Fin.elim0 i }
    simp
  | succ N ih =>
    have hsum' : w 0 + ∑ l : Fin N, w l.succ = n := by simpa [Fin.sum_univ_succ] using hsum
    have hsub : ∑ l : Fin N, w l.succ = n - w 0 := by omega
    rw [Fintype.card_congr splitFirstEquiv, Fintype.card_prod, ih hsub]
    have hcardSub : Fintype.card { S : Finset (Fin n) // S.card = w 0 } = n.choose (w 0) := by
      let e : { S : Finset (Fin n) // S.card = w 0 } ≃
          Finset.powersetCard (w 0) (Finset.univ : Finset (Fin n)) :=
        { toFun := fun S ↦ ⟨S.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.property⟩⟩
          invFun := fun S ↦ ⟨S.val, (Finset.mem_powersetCard.mp S.property).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
    have huniv : (Finset.univ : Finset (Fin (N + 1))) =
        insert (0 : Fin (N + 1)) (Finset.univ.map (Fin.succEmb N)) := by
      ext l
      refine Fin.cases ?_ (fun l' ↦ ?_) l <;> simp
    have h0 : (0 : Fin (N + 1)) ∉ Finset.univ.map (Fin.succEmb N) := by simp
    have hmapSum : ∑ x ∈ Finset.univ.map (Fin.succEmb N), w x = ∑ l : Fin N, w l.succ := by
      rw [Finset.sum_map]; rfl
    have hmapMult : Nat.multinomial (Finset.univ.map (Fin.succEmb N)) w =
        Nat.multinomial Finset.univ (fun l : Fin N ↦ w l.succ) := by
      simp only [Nat.multinomial, Finset.sum_map, Finset.prod_map]; rfl
    rw [hcardSub, huniv, Nat.multinomial_insert h0 w, hmapSum, hsum', hmapMult]

/-- Factorial form of the multinomial cardinality formula:
`|OrderedTuplePartition n N w| * ∏ l, (w l)! = n!`. -/
theorem card_orderedTuplePartition_mul_prod_factorial {n N : ℕ} {w : Fin N → ℕ}
    (hsum : ∑ l : Fin N, w l = n) :
    Fintype.card (OrderedTuplePartition n N w) * ∏ l : Fin N, (w l)! = n ! := by
  rw [card_orderedTuplePartition hsum, mul_comm, Nat.multinomial_spec, hsum]

/-- When `∑ l, w l ≠ n`, there are zero ordered tuple partitions. -/
theorem card_orderedTuplePartition_eq_zero_of_sum_ne {n N : ℕ} {w : Fin N → ℕ}
    (h : ∑ l : Fin N, w l ≠ n) :
    Fintype.card (OrderedTuplePartition n N w) = 0 := by
  have : IsEmpty (OrderedTuplePartition n N w) := isEmpty_of_sum_ne h
  exact Fintype.card_eq_zero

/-- An ordered tuple partition of `Fin n` with part sizes `w` exists if and only if
`∑ l, w l = n`. -/
theorem nonempty_iff {n N : ℕ} {w : Fin N → ℕ} :
    Nonempty (OrderedTuplePartition n N w) ↔ ∑ l : Fin N, w l = n := by
  refine ⟨fun ⟨I⟩ ↦ I.sum_card_eq, fun hsum ↦ Fintype.card_pos_iff.mp ?_⟩
  rw [card_orderedTuplePartition hsum]
  exact Nat.multinomial_pos Finset.univ w

end ColorWord

/-! ### Prefix unions and sorted enumerations -/

section PrefixAndSorted

variable {n N : ℕ} {w : Fin N → ℕ}

/-- Cumulative prefix size `w^(l) = ∑ k ≤ l, w k` at level `l : Fin N`. -/
def prefixSize (w : Fin N → ℕ) (l : Fin N) : ℕ :=
  ∑ k ∈ Finset.Iic l, w k

lemma prefixSize_def (w : Fin N → ℕ) (l : Fin N) :
    prefixSize w l = ∑ k ∈ Finset.Iic l, w k :=
  by rfl

/-- Strict cumulative prefix size `∑ k < l, w k` strictly below level `l : Fin N`. -/
def strictPrefixSize (w : Fin N → ℕ) (l : Fin N) : ℕ :=
  ∑ k ∈ Finset.Iio l, w k

lemma strictPrefixSize_def (w : Fin N → ℕ) (l : Fin N) :
    strictPrefixSize w l = ∑ k ∈ Finset.Iio l, w k :=
  by rfl

@[simp, grind =]
lemma strictPrefixSize_add_part (w : Fin N → ℕ) (l : Fin N) :
    strictPrefixSize w l + w l = prefixSize w l := by
  rw [strictPrefixSize, prefixSize]
  have hins : insert l (Finset.Iio l) = Finset.Iic l := by
    ext k; simp [le_iff_eq_or_lt]
  rw [← hins, Finset.sum_insert Finset.notMem_Iio_self, add_comm]

lemma prefixSize_mono (w : Fin N → ℕ) : Monotone (prefixSize w) :=
  fun _ _ hkl ↦ Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hkl)

lemma prefixSize_le_sum (w : Fin N → ℕ) (l : Fin N) :
    prefixSize w l ≤ ∑ k : Fin N, w k :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma prefixSize_le (I : OrderedTuplePartition n N w) (l : Fin N) :
    prefixSize w l ≤ n :=
  (prefixSize_le_sum w l).trans_eq I.sum_card_eq

@[simp, grind =]
lemma prefixSize_zero {M : ℕ} (μ : Fin (M + 1) → ℕ) : prefixSize μ 0 = μ 0 := by
  have h : (Finset.Iic (0 : Fin (M + 1))) = {0} := by ext k; simp
  rw [prefixSize, h, Finset.sum_singleton]

@[simp, grind =]
lemma strictPrefixSize_zero {M : ℕ} (μ : Fin (M + 1) → ℕ) : strictPrefixSize μ 0 = 0 := by
  have h : (Finset.Iio (0 : Fin (M + 1))) = ∅ := by ext k; simp
  rw [strictPrefixSize, h, Finset.sum_empty]

@[simp, grind =]
lemma strictPrefixSize_succ {M : ℕ} (μ : Fin (M + 1) → ℕ) (l : Fin M) :
    strictPrefixSize μ l.succ = prefixSize μ l.castSucc := by
  have h : Finset.Iio l.succ = Finset.Iic l.castSucc := by
    ext k; simp [Fin.lt_def, Fin.le_def]
  rw [strictPrefixSize, prefixSize, h]

@[simp, grind =]
lemma prefixSize_succ {M : ℕ} (μ : Fin (M + 1) → ℕ) (l : Fin M) :
    prefixSize μ l.succ = prefixSize μ l.castSucc + μ l.succ := by
  rw [← strictPrefixSize_add_part, strictPrefixSize_succ]

@[simp, grind =]
lemma prefixSize_last {M : ℕ} (μ : Fin (M + 1) → ℕ) :
    prefixSize μ (Fin.last M) = ∑ k : Fin (M + 1), μ k := by
  have h : Finset.Iic (Fin.last M) = Finset.univ := by ext k; simp [Fin.le_last]
  rw [prefixSize, h]

@[simp, grind =]
lemma prefixSize_add (w w' : Fin N → ℕ) (l : Fin N) :
    prefixSize (w + w') l = prefixSize w l + prefixSize w' l := by
  simp [prefixSize, Finset.sum_add_distrib]

/-- Cumulative prefix union `I^(l) = ⋃_{k ≤ l} I_k ⊆ Fin n`. -/
def prefixUnion (I : OrderedTuplePartition n N w) (l : Fin N) : Finset (Fin n) :=
  (Finset.Iic l).biUnion I.parts

lemma prefixUnion_def (I : OrderedTuplePartition n N w) (l : Fin N) :
    I.prefixUnion l = (Finset.Iic l).biUnion I.parts :=
  by rfl

@[simp, grind =]
lemma mem_prefixUnion_iff (I : OrderedTuplePartition n N w) (l : Fin N) (j : Fin n) :
    j ∈ I.prefixUnion l ↔ I.colorOf j ≤ l := by
  simp only [prefixUnion, Finset.mem_biUnion, Finset.mem_Iic, mem_parts_iff]
  exact ⟨fun ⟨_, hkl, hcol⟩ ↦ hcol.symm ▸ hkl, fun h ↦ ⟨I.colorOf j, h, rfl⟩⟩

/-- The cardinality of the `l`-th prefix union equals `prefixSize w l`. -/
@[simp, grind =]
theorem card_prefixUnion (I : OrderedTuplePartition n N w) (l : Fin N) :
    (I.prefixUnion l).card = prefixSize w l := by
  have hdisj : Set.PairwiseDisjoint (Finset.Iic l : Set (Fin N)) I.parts :=
    fun _ _ _ _ h ↦ I.pairwiseDisjoint h
  rw [prefixUnion, Finset.card_biUnion hdisj, prefixSize]
  exact Finset.sum_congr rfl fun k _ ↦ I.card_parts k

/-- Prefix unions are monotone in the level `l : Fin N`. -/
theorem prefixUnion_mono (I : OrderedTuplePartition n N w) : Monotone I.prefixUnion :=
  fun _ _ hkl j hj ↦
    (I.mem_prefixUnion_iff _ j).mpr (((I.mem_prefixUnion_iff _ j).mp hj).trans hkl)

lemma parts_subset_prefixUnion (I : OrderedTuplePartition n N w) (l : Fin N) :
    I.parts l ⊆ I.prefixUnion l :=
  fun j hj ↦ (I.mem_prefixUnion_iff l j).mpr (I.mem_parts_iff.mp hj).le

@[simp, grind =]
lemma prefixUnion_zero {M : ℕ} {μ : Fin (M + 1) → ℕ}
    (I : OrderedTuplePartition n (M + 1) μ) :
    I.prefixUnion 0 = I.parts 0 := by
  ext j; simp

lemma prefixUnion_succ {M : ℕ} {μ : Fin (M + 1) → ℕ}
    (I : OrderedTuplePartition n (M + 1) μ) (l : Fin M) :
    I.prefixUnion l.succ = I.prefixUnion l.castSucc ∪ I.parts l.succ := by
  ext j
  simp only [mem_prefixUnion_iff, Finset.mem_union, mem_parts_iff, Fin.le_def,
    Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
  omega

lemma disjoint_prefixUnion_parts_succ {M : ℕ} {μ : Fin (M + 1) → ℕ}
    (I : OrderedTuplePartition n (M + 1) μ) (l : Fin M) :
    Disjoint (I.prefixUnion l.castSucc) (I.parts l.succ) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  have h1 := (I.mem_prefixUnion_iff l.castSucc j).mp hj1
  rw [I.mem_parts_iff.mp hj2] at h1
  exact not_lt_of_ge h1 l.castSucc_lt_succ

/-- The top prefix union covers all of `Fin n`. -/
@[simp, grind =]
theorem prefixUnion_last {M : ℕ} {μ : Fin (M + 1) → ℕ}
    (I : OrderedTuplePartition n (M + 1) μ) :
    I.prefixUnion (Fin.last M) = Finset.univ := by
  ext j; simp [Fin.le_last]

lemma parts_eq_prefixUnion_sdiff {M : ℕ} {μ : Fin (M + 1) → ℕ}
    (I : OrderedTuplePartition n (M + 1) μ) (l : Fin M) :
    I.parts l.succ = I.prefixUnion l.succ \ I.prefixUnion l.castSucc := by
  rw [prefixUnion_succ, Finset.union_sdiff_cancel_left (I.disjoint_prefixUnion_parts_succ l)]

/-- An ordered tuple partition is uniquely determined by its family of prefix unions. -/
theorem eq_of_prefixUnion_eq {I J : OrderedTuplePartition n N w}
    (h : ∀ l : Fin N, I.prefixUnion l = J.prefixUnion l) : I = J := by
  cases N with
  | zero => ext l; exact Fin.elim0 l
  | succ M =>
    ext l j
    refine Fin.cases ?_ (fun l' ↦ ?_) l
    · rw [← prefixUnion_zero, ← prefixUnion_zero, h 0]
    · rw [parts_eq_prefixUnion_sdiff, parts_eq_prefixUnion_sdiff, h l'.succ, h l'.castSucc]

@[simp, grind =]
lemma prefixUnion_cast {m m' : ℕ} {μ μ' : Fin N → ℕ} (hm : m = m') (hμ : μ = μ')
    (I : OrderedTuplePartition m N μ) (l : Fin N) :
    (cast hm hμ I).prefixUnion l = (I.prefixUnion l).map (Fin.castOrderIso hm).toEmbedding := by
  ext j
  simp only [mem_prefixUnion_iff, colorOf_cast, Finset.mem_map, OrderIso.coe_toEquiv,
    Equiv.coe_toEmbedding, Fin.castOrderIso_apply]
  exact ⟨fun hj ↦ ⟨j.cast hm.symm, hj, by simp⟩, fun ⟨i, hi, hEq⟩ ↦ by subst hEq; simpa using hi⟩

/-- Increasing order isomorphism between `Fin (prefixSize w l)` and `I.prefixUnion l`. -/
def prefixOrderIso (I : OrderedTuplePartition n N w) (l : Fin N) :
    Fin (prefixSize w l) ≃o I.prefixUnion l :=
  (I.prefixUnion l).orderIsoOfFin (I.card_prefixUnion l)

lemma prefixOrderIso_def (I : OrderedTuplePartition n N w) (l : Fin N) :
    I.prefixOrderIso l = (I.prefixUnion l).orderIsoOfFin (I.card_prefixUnion l) :=
  by rfl

/-- The `a`-th smallest element `i^(l)_a ∈ Fin n` from `I.prefixUnion l`. -/
def sortedElem (I : OrderedTuplePartition n N w) (l : Fin N)
    (a : Fin (prefixSize w l)) : Fin n :=
  (I.prefixUnion l).orderEmbOfFin (I.card_prefixUnion l) a

lemma sortedElem_def (I : OrderedTuplePartition n N w) (l : Fin N)
    (a : Fin (prefixSize w l)) :
    I.sortedElem l a = (I.prefixUnion l).orderEmbOfFin (I.card_prefixUnion l) a :=
  by rfl

@[simp, grind =]
lemma coe_prefixOrderIso (I : OrderedTuplePartition n N w) (l : Fin N)
    (a : Fin (prefixSize w l)) :
    (I.prefixOrderIso l a : Fin n) = I.sortedElem l a :=
  by rfl

/-- The sorted prefix enumeration `I.sortedElem l` is strictly increasing. -/
theorem sortedElem_strictMono (I : OrderedTuplePartition n N w) (l : Fin N) :
    StrictMono (I.sortedElem l) :=
  ((I.prefixUnion l).orderEmbOfFin (I.card_prefixUnion l)).strictMono

lemma sortedElem_injective (I : OrderedTuplePartition n N w) (l : Fin N) :
    Function.Injective (I.sortedElem l) :=
  (I.sortedElem_strictMono l).injective

@[simp, grind =]
lemma sortedElem_le_iff (I : OrderedTuplePartition n N w) (l : Fin N)
    {a b : Fin (prefixSize w l)} :
    I.sortedElem l a ≤ I.sortedElem l b ↔ a ≤ b :=
  (I.sortedElem_strictMono l).le_iff_le

@[simp, grind =]
lemma sortedElem_lt_iff (I : OrderedTuplePartition n N w) (l : Fin N)
    {a b : Fin (prefixSize w l)} :
    I.sortedElem l a < I.sortedElem l b ↔ a < b :=
  (I.sortedElem_strictMono l).lt_iff_lt

lemma sortedElem_mem_prefixUnion (I : OrderedTuplePartition n N w) (l : Fin N)
    (a : Fin (prefixSize w l)) :
    I.sortedElem l a ∈ I.prefixUnion l :=
  Finset.orderEmbOfFin_mem (I.prefixUnion l) (I.card_prefixUnion l) a

lemma colorOf_sortedElem_le (I : OrderedTuplePartition n N w) (l : Fin N)
    (a : Fin (prefixSize w l)) :
    I.colorOf (I.sortedElem l a) ≤ l :=
  (I.mem_prefixUnion_iff l _).mp (I.sortedElem_mem_prefixUnion l a)

@[simp, grind =]
lemma image_sortedElem_univ (I : OrderedTuplePartition n N w) (l : Fin N) :
    Finset.univ.image (I.sortedElem l) = I.prefixUnion l :=
  Finset.image_orderEmbOfFin_univ (I.prefixUnion l) (I.card_prefixUnion l)

/-- Any strictly monotone map `f : Fin (prefixSize w l) → Fin n` landing in `I.prefixUnion l`
coincides with `I.sortedElem l`. -/
theorem sortedElem_eq_of_strictMono (I : OrderedTuplePartition n N w) (l : Fin N)
    {f : Fin (prefixSize w l) → Fin n} (hmem : ∀ a, f a ∈ I.prefixUnion l)
    (hmono : StrictMono f) :
    f = I.sortedElem l :=
  Finset.orderEmbOfFin_unique (I.card_prefixUnion l) hmem hmono

/-- Lower bound `a ≤ (I.sortedElem l a : ℕ)` for any strictly increasing enumeration of `Fin n`. -/
lemma le_val_sortedElem (I : OrderedTuplePartition n N w) (l : Fin N)
    (a : Fin (prefixSize w l)) :
    a.val ≤ (I.sortedElem l a : ℕ) := by
  rcases a with ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt := I.sortedElem_strictMono l
      (show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (prefixSize w l)) < ⟨k + 1, hk⟩ from
        Nat.lt_succ_self k)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk)) hlt)

/-- At the top level `Fin.last M`, the sorted enumeration is the identity on indices. -/
@[simp, grind =]
lemma val_sortedElem_last {M : ℕ} {μ : Fin (M + 1) → ℕ}
    (I : OrderedTuplePartition n (M + 1) μ) (a : Fin (prefixSize μ (Fin.last M))) :
    (I.sortedElem (Fin.last M) a : ℕ) = a.val := by
  have hEq : prefixSize μ (Fin.last M) = n := by rw [prefixSize_last, I.sum_card_eq]
  have hfun : (fun b : Fin (prefixSize μ (Fin.last M)) ↦ b.cast hEq) =
      I.sortedElem (Fin.last M) :=
    I.sortedElem_eq_of_strictMono (Fin.last M)
      (fun _ ↦ by rw [prefixUnion_last]; exact Finset.mem_univ _)
      (Fin.cast_strictMono hEq)
  simpa using congr_arg Fin.val (congr_fun hfun.symm a)

/-- An ordered tuple partition is uniquely determined by its sorted prefix enumerations. -/
theorem eq_of_sortedElem_eq {I J : OrderedTuplePartition n N w}
    (h : ∀ (l : Fin N) (a : Fin (prefixSize w l)), I.sortedElem l a = J.sortedElem l a) :
    I = J :=
  eq_of_prefixUnion_eq fun l ↦ by
    rw [← I.image_sortedElem_univ l, ← J.image_sortedElem_univ l]
    exact Finset.image_congr fun a _ ↦ h l a

/-- Order-preserving cross-level rank embedding `Fin (prefixSize w k) ↪o Fin (prefixSize w l)`
for `k ≤ l`, mapping the rank of an element in `I.prefixUnion k` to its rank in
`I.prefixUnion l`. -/
def prefixInclusionEmb (I : OrderedTuplePartition n N w) {k l : Fin N} (hkl : k ≤ l) :
    Fin (prefixSize w k) ↪o Fin (prefixSize w l) :=
  OrderEmbedding.ofStrictMono
    (fun a ↦ (I.prefixOrderIso l).symm
      ⟨I.sortedElem k a, I.prefixUnion_mono hkl (I.sortedElem_mem_prefixUnion k a)⟩)
    (fun _ _ hab ↦ by
      rw [(I.prefixOrderIso l).symm.lt_iff_lt]
      exact I.sortedElem_strictMono k hab)

lemma prefixInclusionEmb_def (I : OrderedTuplePartition n N w) {k l : Fin N} (hkl : k ≤ l)
    (a : Fin (prefixSize w k)) :
    I.prefixInclusionEmb hkl a =
      (I.prefixOrderIso l).symm
        ⟨I.sortedElem k a, I.prefixUnion_mono hkl (I.sortedElem_mem_prefixUnion k a)⟩ :=
  by rfl

@[simp, grind =]
lemma sortedElem_prefixInclusionEmb (I : OrderedTuplePartition n N w) {k l : Fin N} (hkl : k ≤ l)
    (a : Fin (prefixSize w k)) :
    I.sortedElem l (I.prefixInclusionEmb hkl a) = I.sortedElem k a :=
  congr_arg Subtype.val ((I.prefixOrderIso l).apply_symm_apply
    ⟨I.sortedElem k a, I.prefixUnion_mono hkl (I.sortedElem_mem_prefixUnion k a)⟩)

/-- Increasing order isomorphism between `Fin (w l)` and the `l`-th part `I.parts l`. -/
def partOrderIso (I : OrderedTuplePartition n N w) (l : Fin N) :
    Fin (w l) ≃o I.parts l :=
  (I.parts l).orderIsoOfFin (I.card_parts l)

lemma partOrderIso_def (I : OrderedTuplePartition n N w) (l : Fin N) :
    I.partOrderIso l = (I.parts l).orderIsoOfFin (I.card_parts l) :=
  by rfl

/-- The `a`-th smallest element `i_{l, a} ∈ Fin n` of the `l`-th part `I.parts l`. -/
def sortedPartElem (I : OrderedTuplePartition n N w) (l : Fin N) (a : Fin (w l)) : Fin n :=
  (I.parts l).orderEmbOfFin (I.card_parts l) a

lemma sortedPartElem_def (I : OrderedTuplePartition n N w) (l : Fin N) (a : Fin (w l)) :
    I.sortedPartElem l a = (I.parts l).orderEmbOfFin (I.card_parts l) a :=
  by rfl

@[simp, grind =]
lemma coe_partOrderIso (I : OrderedTuplePartition n N w) (l : Fin N) (a : Fin (w l)) :
    (I.partOrderIso l a : Fin n) = I.sortedPartElem l a :=
  by rfl

/-- The sorted part enumeration `I.sortedPartElem l` is strictly increasing. -/
theorem sortedPartElem_strictMono (I : OrderedTuplePartition n N w) (l : Fin N) :
    StrictMono (I.sortedPartElem l) :=
  ((I.parts l).orderEmbOfFin (I.card_parts l)).strictMono

lemma sortedPartElem_injective (I : OrderedTuplePartition n N w) (l : Fin N) :
    Function.Injective (I.sortedPartElem l) :=
  (I.sortedPartElem_strictMono l).injective

@[simp, grind =]
lemma sortedPartElem_le_iff (I : OrderedTuplePartition n N w) (l : Fin N)
    {a b : Fin (w l)} :
    I.sortedPartElem l a ≤ I.sortedPartElem l b ↔ a ≤ b :=
  (I.sortedPartElem_strictMono l).le_iff_le

@[simp, grind =]
lemma sortedPartElem_lt_iff (I : OrderedTuplePartition n N w) (l : Fin N)
    {a b : Fin (w l)} :
    I.sortedPartElem l a < I.sortedPartElem l b ↔ a < b :=
  (I.sortedPartElem_strictMono l).lt_iff_lt

lemma sortedPartElem_mem_parts (I : OrderedTuplePartition n N w) (l : Fin N) (a : Fin (w l)) :
    I.sortedPartElem l a ∈ I.parts l :=
  Finset.orderEmbOfFin_mem (I.parts l) (I.card_parts l) a

@[simp, grind =]
lemma colorOf_sortedPartElem (I : OrderedTuplePartition n N w) (l : Fin N) (a : Fin (w l)) :
    I.colorOf (I.sortedPartElem l a) = l :=
  I.mem_parts_iff.mp (I.sortedPartElem_mem_parts l a)

@[simp, grind =]
lemma image_sortedPartElem_univ (I : OrderedTuplePartition n N w) (l : Fin N) :
    Finset.univ.image (I.sortedPartElem l) = I.parts l :=
  Finset.image_orderEmbOfFin_univ (I.parts l) (I.card_parts l)

end PrefixAndSorted

/-! ### Symmetric group action and longest reversal involution -/

section PermAction

variable {n N : ℕ} {w : Fin N → ℕ}

/-- Left action of a permutation `σ : Equiv.Perm (Fin n)` on an ordered tuple partition, mapping
each part `I_l` to its image `σ(I_l)`. -/
def permAct (σ : Equiv.Perm (Fin n)) (I : OrderedTuplePartition n N w) :
    OrderedTuplePartition n N w where
  parts l := (I.parts l).map σ.toEmbedding
  pairwiseDisjoint := fun _ _ hkl ↦ (Finset.disjoint_map _).mpr (I.pairwiseDisjoint hkl)
  biUnion_eq_univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, iff_true]
    obtain ⟨l, hl, _⟩ := I.existsUnique_mem_parts (σ⁻¹ j)
    exact ⟨l, σ⁻¹ j, hl, σ.apply_symm_apply j⟩
  card_parts l := by rw [Finset.card_map, I.card_parts l]

instance instSMulPerm : SMul (Equiv.Perm (Fin n)) (OrderedTuplePartition n N w) where
  smul := permAct

/-- Left `MulAction` of `Equiv.Perm (Fin n)` on `OrderedTuplePartition n N w`. -/
instance instMulActionPerm : MulAction (Equiv.Perm (Fin n)) (OrderedTuplePartition n N w) where
  one_smul I := by
    ext l j
    change j ∈ (I.parts l).map (1 : Equiv.Perm (Fin n)).toEmbedding ↔ j ∈ I.parts l
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_one, id_eq, exists_eq_right]
  mul_smul σ τ I := by
    ext l j
    change j ∈ (I.parts l).map (σ * τ).toEmbedding ↔
      j ∈ ((I.parts l).map τ.toEmbedding).map σ.toEmbedding
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
    exact ⟨fun ⟨a, ha, hEq⟩ ↦ ⟨τ a, ⟨a, ha, rfl⟩, hEq⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, hEq⟩ ↦ ⟨a, ha, hEq⟩⟩

lemma smul_def (σ : Equiv.Perm (Fin n)) (I : OrderedTuplePartition n N w) :
    σ • I = permAct σ I :=
  by rfl

@[simp, grind =]
lemma parts_smul (σ : Equiv.Perm (Fin n)) (I : OrderedTuplePartition n N w) (l : Fin N) :
    (σ • I).parts l = (I.parts l).map σ.toEmbedding :=
  by rfl

lemma mem_parts_smul_iff (σ : Equiv.Perm (Fin n)) (I : OrderedTuplePartition n N w)
    (l : Fin N) (j : Fin n) :
    j ∈ (σ • I).parts l ↔ σ⁻¹ j ∈ I.parts l := by
  simp only [parts_smul, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨_, hi, hEq⟩ ↦ by subst hEq; simpa using hi,
    fun h ↦ ⟨σ⁻¹ j, h, σ.apply_symm_apply j⟩⟩

/-- The color word of `σ • I` is `I.colorOf ∘ σ⁻¹` (so `σ⁻¹ • I` has color word `I.colorOf ∘ σ`). -/
@[simp, grind =]
theorem colorOf_smul (σ : Equiv.Perm (Fin n)) (I : OrderedTuplePartition n N w) (j : Fin n) :
    (σ • I).colorOf j = I.colorOf (σ⁻¹ j) := by
  rw [colorOf_eq_iff, mem_parts_smul_iff, mem_parts_iff]

/-- The permutation action commutes with taking cumulative prefix unions. -/
@[simp, grind =]
theorem prefixUnion_smul (σ : Equiv.Perm (Fin n)) (I : OrderedTuplePartition n N w) (l : Fin N) :
    (σ • I).prefixUnion l = (I.prefixUnion l).map σ.toEmbedding := by
  ext j
  simp only [mem_prefixUnion_iff, colorOf_smul, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun hj ↦ ⟨σ⁻¹ j, hj, σ.apply_symm_apply j⟩,
    fun ⟨i, hi, hEq⟩ ↦ by subst hEq; simpa using hi⟩

/-- The longest element `σ₀ ∈ Equiv.Perm (Fin n)` reversing order: `σ₀(j) = n - 1 - j`. -/
def reversePerm (n : ℕ) : Equiv.Perm (Fin n) :=
  Fin.revPerm

lemma reversePerm_def (n : ℕ) : reversePerm n = Fin.revPerm :=
  by rfl

@[simp, grind =]
lemma reversePerm_apply (n : ℕ) (j : Fin n) : reversePerm n j = j.rev :=
  by rfl

lemma val_reversePerm (n : ℕ) (j : Fin n) : (reversePerm n j : ℕ) = n - 1 - j.val := by
  rw [reversePerm_apply, Fin.val_rev]
  omega

@[simp, grind =]
lemma reversePerm_symm (n : ℕ) : (reversePerm n).symm = reversePerm n :=
  by rfl

@[simp, grind =]
lemma reversePerm_inv (n : ℕ) : (reversePerm n)⁻¹ = reversePerm n :=
  by rfl

@[simp, grind =]
lemma reversePerm_mul_self (n : ℕ) : reversePerm n * reversePerm n = 1 := by
  ext j; simp

@[simp, grind =]
lemma reversePerm_smul_smul (I : OrderedTuplePartition n N w) :
    reversePerm n • reversePerm n • I = I := by
  rw [← mul_smul, reversePerm_mul_self, one_smul]

/-- Reversing `Fin n` reverses the order of every sorted prefix enumeration:
`((σ₀ • I).sortedElem l a) = (I.sortedElem l a.rev).rev`. -/
@[simp, grind =]
theorem sortedElem_reversePerm_smul (I : OrderedTuplePartition n N w) (l : Fin N)
    (a : Fin (prefixSize w l)) :
    (reversePerm n • I).sortedElem l a = (I.sortedElem l a.rev).rev := by
  have hfun : (fun b : Fin (prefixSize w l) ↦ (I.sortedElem l b.rev).rev) =
      (reversePerm n • I).sortedElem l := by
    refine (reversePerm n • I).sortedElem_eq_of_strictMono l (fun b ↦ ?_) (fun _ _ hbc ↦ ?_)
    · rw [prefixUnion_smul, Finset.mem_map]
      exact ⟨I.sortedElem l b.rev, I.sortedElem_mem_prefixUnion l b.rev, rfl⟩
    · exact Fin.rev_lt_rev.mpr (I.sortedElem_strictMono l (Fin.rev_lt_rev.mpr hbc))
  exact (congr_fun hfun a).symm

end PermAction

/-! ### Nontrivial positive and unsatisfiable examples -/

section Examples

private def witnessPartition122A : OrderedTuplePartition 5 3 ![1, 2, 2] :=
  ofColorWord ![0, 1, 1, 2, 2] (by decide)

private def witnessPartition122B : OrderedTuplePartition 5 3 ![1, 2, 2] :=
  ofColorWord ![1, 0, 2, 1, 2] (by decide)

example : Nontrivial (OrderedTuplePartition 5 3 ![1, 2, 2]) := by
  refine ⟨⟨witnessPartition122A, witnessPartition122B, fun h ↦ ?_⟩⟩
  have h0 : witnessPartition122A.colorOf 0 = witnessPartition122B.colorOf 0 :=
    congr_arg (fun I ↦ I.colorOf 0) h
  simp [witnessPartition122A, witnessPartition122B] at h0

example : Fintype.card (OrderedTuplePartition 5 3 ![1, 2, 2]) = 30 := by
  have hsum : ∑ l : Fin 3, (![1, 2, 2] : Fin 3 → ℕ) l = 5 := by decide
  rw [card_orderedTuplePartition hsum, Nat.multinomial_univ_three]
  decide

example : IsEmpty (OrderedTuplePartition 5 3 ![2, 2, 2]) :=
  isEmpty_of_sum_ne (by decide)

end Examples

end OrderedTuplePartition

end PaperLib
