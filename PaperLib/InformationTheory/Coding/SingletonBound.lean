module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.InformationSet
public import TauCeti.InformationTheory.Coding.Matrix

import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Parity-Check Column Criterion, the Singleton Bound, and Maximum Distance Separable Codes

This module develops the parity-check column criterion for the minimum Hamming distance of a linear
code, coordinate-restriction injectivity on general product word spaces, the nonlinear and linear
Singleton bounds, and the theory of Maximum Distance Separable (`IsMDS`) linear codes over
arbitrary fields.

## Main declarations

* `TauCeti.LinearCode.exists_ne_zero_mem_and_hammingNorm_le_iff`,
  `TauCeti.LinearCode.exists_ne_zero_mem_and_hammingNorm_le_iff_finset`: parity-check column
  linear-dependence characterization of low-weight nonzero codewords.
* `TauCeti.LinearCode.le_hammingMinDist_iff_linearIndepOn_col`,
  `TauCeti.LinearCode.le_hammingMinDist_iff_linearIndependent_col_finset`,
  `TauCeti.LinearCode.two_le_hammingMinDist_iff_col_ne_zero`,
  `TauCeti.LinearCode.three_le_hammingMinDist_iff_col_ne_zero_and_not_smul`,
  `TauCeti.LinearCode.three_le_hammingMinDist_iff_projectivization_injective`: parity-check column
  criterion for minimum distance and its `d ≥ 2` and `d ≥ 3` projective-line specializations.
* `Set.injective_restrict_of_ncard_compl_lt_hammingMinDist`,
  `Set.natCard_le_pow_card_sub_hammingMinDist_add_one`: coordinate-restriction injectivity and the
  nonlinear Singleton bound.
* `TauCeti.finrank_add_hammingMinDist_le_card_add_one`: the linear Singleton bound over an
  arbitrary field.
* `TauCeti.IsMDS`: Maximum Distance Separable linear codes (`C ≠ ⊥` attaining
  `Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι + 1`).
* `TauCeti.isMDS_tfae`, `TauCeti.isMDS_iff_forall_isInformationSet`,
  `TauCeti.isMDS_iff_forall_shorten_eq_bot`, `TauCeti.isMDS_iff_forall_ncard_support_gt`,
  `TauCeti.isMDS_iff_forall_isGeneratorMatrix_linearIndepOn_col`,
  `TauCeti.isMDS_iff_exists_isGeneratorMatrix_linearIndepOn_col`,
  `TauCeti.isMDS_iff_forall_isParityCheckMatrix_linearIndepOn_col`,
  `TauCeti.isMDS_iff_exists_isParityCheckMatrix_linearIndepOn_col`: equivalent matroidal,
  information-set, shortening, generator-column, and parity-check-column characterizations of MDS
  codes.
* `TauCeti.isMDS_iff_isMDS_euclideanDual`: Euclidean duality invariance of proper nonzero MDS
  codes.
* `Set.hammingMinDist_univ`, `TauCeti.hammingMinDist_top`, `TauCeti.isMDS_top`,
  `TauCeti.isMDS_repetitionCode`,
  `TauCeti.hammingMinDist_singleParityCheckCode`, `TauCeti.isMDS_singleParityCheckCode`,
  `TauCeti.exists_isMDS_fin_three`, `TauCeti.exists_ne_bot_and_not_isMDS_fin_three`: concrete MDS
  families and non-vacuity / non-tautology witnesses over every field.

## References

* Mwawi M. Nyirenda, Siaw-Lynn Ng, Keith M. Martin, *A Combinatorial Model of Interference in
  Frequency Hopping Schemes*, arXiv:1508.02570 (2015) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

/-! ### Parity-check column criterion for minimum distance -/

namespace TauCeti
namespace LinearCode

private lemma linearIndepOn_pair_of_ne_zero_of_not_smul
    {F ι ρ : Type*} [Field F] {H : Matrix ρ ι F}
    {i j : ι} (hij : i ≠ j) (hi : H.col i ≠ 0) (hj : H.col j ≠ 0)
    (hnp : ∀ a : F, a • H.col i ≠ H.col j) :
    LinearIndepOn F H.col {i, j} := by
  rw [linearIndepOn_iff']
  intro t g hts hsum k hkt
  by_contra hgk
  classical
  let g' : ι → F := fun x ↦ if x ∈ t then g x else 0
  have hsub : t ⊆ ({i, j} : Finset ι) := fun x hx ↦ by simpa using hts hx
  have hsum' : ∑ x ∈ ({i, j} : Finset ι), g' x • H.col x = 0 := by
    have heq1 : ∑ x ∈ t, g' x • H.col x = ∑ x ∈ t, g x • H.col x :=
      Finset.sum_congr rfl fun x hx ↦ by simp [g', hx]
    have heq2 : ∑ x ∈ t, g' x • H.col x = ∑ x ∈ ({i, j} : Finset ι), g' x • H.col x :=
      Finset.sum_subset hsub fun x _ hxt ↦ by simp [g', hxt]
    rw [← heq2, heq1, hsum]
  rw [Finset.sum_pair hij] at hsum'
  have hk_mem : k ∈ ({i, j} : Set ι) := hts hkt
  rcases hk_mem with rfl | rfl
  · by_cases hjt : j ∈ t
    · by_cases hgj : g j = 0
      · simp [g', hkt, hjt, hgj, hgk, hi] at hsum'
      · refine hnp (-(g j)⁻¹ * g k) ?_
        have h1 : g k • H.col k + g j • H.col j = 0 := by simpa [g', hkt, hjt] using hsum'
        have h2 : -(g k • H.col k) = g j • H.col j := (eq_neg_of_add_eq_zero_right h1).symm
        calc (-(g j)⁻¹ * g k) • H.col k
            = (g j)⁻¹ • -(g k • H.col k) := by rw [neg_mul, neg_smul, mul_smul, smul_neg]
          _ = (g j)⁻¹ • (g j • H.col j) := by rw [h2]
          _ = H.col j := inv_smul_smul₀ hgj _
    · simp [g', hkt, hjt, hgk, hi] at hsum'
  · by_cases hit : i ∈ t
    · by_cases hgi : g i = 0
      · simp [g', hit, hkt, hgi, hgk, hj] at hsum'
      · refine hnp (-(g k)⁻¹ * g i) ?_
        have h1 : g i • H.col i + g k • H.col k = 0 := by simpa [g', hit, hkt] using hsum'
        have h2 : -(g i • H.col i) = g k • H.col k := (eq_neg_of_add_eq_zero_right h1).symm
        calc (-(g k)⁻¹ * g i) • H.col i
            = (g k)⁻¹ • -(g i • H.col i) := by rw [neg_mul, neg_smul, mul_smul, smul_neg]
          _ = (g k)⁻¹ • (g k • H.col k) := by rw [h2]
          _ = H.col k := inv_smul_smul₀ hgk _
    · simp [g', hit, hkt, hgk, hj] at hsum'

section ParityCheckColumn

variable {F ι ρ : Type*} [Field F] [Fintype ι] {C : LinearCode F ι} {H : Matrix ρ ι F}

private lemma mulVec_eq_sum_col (A : Matrix ρ ι F) (x : ι → F) :
    A *ᵥ x = ∑ i, x i • A.col i := by
  ext r
  simp [Matrix.mulVec_apply, dotProduct, Finset.sum_apply, mul_comm]

private lemma le_hammingMinDist_iff_hammingNorm_linear [DecidableEq F]
    (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ (C : Set (ι → F)).hammingMinDist ↔ ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x := by
  have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  simpa only [Submodule.coe_toAddSubgroup, Submodule.mem_toAddSubgroup] using
    Set.le_hammingMinDist_iff_hammingNorm (E := C.toAddSubgroup) hC' (d := d)

private lemma exists_hammingNorm_eq_hammingMinDist_linear [DecidableEq F] (hC : C ≠ ⊥) :
    ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x = (C : Set (ι → F)).hammingMinDist := by
  have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  simpa only [Submodule.coe_toAddSubgroup, Submodule.mem_toAddSubgroup] using
    Set.exists_hammingNorm_eq_hammingMinDist (E := C.toAddSubgroup) hC'

/-- For a parity-check matrix `H` of a linear code `C`, there exists a nonzero codeword in `C` of
Hamming weight at most `m` if and only if some subset `s` of at most `m` coordinates indexes
linearly dependent columns of `H`. -/
theorem exists_ne_zero_mem_and_hammingNorm_le_iff [DecidableEq F]
    (hH : C.IsParityCheckMatrix H) (m : ℕ) :
    (∃ x ∈ C, x ≠ 0 ∧ hammingNorm x ≤ m) ↔
      ∃ s : Set ι, s.ncard ≤ m ∧ ¬ LinearIndepOn F H.col s := by
  rw [isParityCheckMatrix_def] at hH
  subst hH
  constructor
  · rintro ⟨x, hx, hx0, hwt⟩
    rw [Matrix.mem_checkedBy_iff, mulVec_eq_sum_col] at hx
    refine ⟨Function.support x, ?_, ?_⟩
    · rwa [← hammingNorm_eq_ncard_support]
    · intro hli
      rw [linearIndepOn_iff'] at hli
      classical
      let t := (Function.support x).toFinset
      have ht : (t : Set ι) ⊆ Function.support x := by simp [t]
      have hsum : ∑ i ∈ t, x i • H.col i = 0 := by
        rw [← hx]
        refine Finset.sum_subset (Finset.subset_univ t) fun i _ hi ↦ ?_
        have hxi : x i = 0 := by
          simp only [t, Set.mem_toFinset, Function.mem_support, not_not] at hi
          exact hi
        simp [hxi]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
      exact hi (hli t x ht hsum i (by simpa [t] using hi))
  · rintro ⟨s, hs, hdep⟩
    rw [linearIndepOn_iff'] at hdep
    push Not at hdep
    obtain ⟨t, g, hts, hsum, i₀, hi₀t, hgi₀⟩ := hdep
    classical
    let x : ι → F := fun i ↦ if i ∈ t then g i else 0
    refine ⟨x, ?_, ?_, ?_⟩
    · rw [Matrix.mem_checkedBy_iff, mulVec_eq_sum_col]
      have hsum_eq : (∑ i, x i • H.col i) = ∑ i ∈ t, g i • H.col i := by
        simp [x, ite_smul, Finset.sum_ite_mem]
      rw [hsum_eq, hsum]
    · intro hx0
      exact hgi₀ (by simpa [x, hi₀t] using congrFun hx0 i₀)
    · rw [hammingNorm_eq_ncard_support]
      have hsupp : Function.support x ⊆ s := by
        intro i hi
        rw [Function.mem_support] at hi
        by_cases hit : i ∈ t
        · exact hts hit
        · simp [x, hit] at hi
      exact (Set.ncard_le_ncard hsupp).trans hs

/-- Finset formulation of `exists_ne_zero_mem_and_hammingNorm_le_iff`: `C` contains a nonzero
codeword of Hamming weight at most `m` if and only if some `s : Finset ι` of cardinality at most
`m` indexes linearly dependent columns of its parity-check matrix `H`. -/
theorem exists_ne_zero_mem_and_hammingNorm_le_iff_finset [DecidableEq F]
    (hH : C.IsParityCheckMatrix H) (m : ℕ) :
    (∃ x ∈ C, x ≠ 0 ∧ hammingNorm x ≤ m) ↔
      ∃ s : Finset ι, s.card ≤ m ∧ ¬ LinearIndependent F (fun i : s ↦ H.col i) := by
  rw [exists_ne_zero_mem_and_hammingNorm_le_iff hH m]
  constructor
  · rintro ⟨s, hs, hdep⟩
    classical
    refine ⟨s.toFinset, ?_, ?_⟩
    · rwa [← Set.ncard_eq_toFinset_card']
    · intro hli
      have hli' : LinearIndepOn F H.col (s.toFinset : Set ι) := hli
      rw [Set.coe_toFinset] at hli'
      exact hdep hli'
  · rintro ⟨s, hs, hdep⟩
    exact ⟨(s : Set ι), by rwa [Set.ncard_coe_finset], hdep⟩

/-- **Parity-check column criterion for minimum distance**: for a nonzero linear code `C` with
parity-check matrix `H` and any `1 ≤ d`, the minimum distance of `C` is at least `d` if and only if
every subset of strictly fewer than `d` columns of `H` is linearly independent over `F`. -/
theorem le_hammingMinDist_iff_linearIndepOn_col [DecidableEq F]
    (hC : C ≠ ⊥) (hH : C.IsParityCheckMatrix H) {d : ℕ} (hd : 1 ≤ d) :
    d ≤ (C : Set (ι → F)).hammingMinDist ↔
      ∀ s : Set ι, s.ncard < d → LinearIndepOn F H.col s := by
  rw [le_hammingMinDist_iff_hammingNorm_linear hC]
  have hneg := not_congr (exists_ne_zero_mem_and_hammingNorm_le_iff hH (d - 1))
  push Not at hneg
  refine Iff.trans ?_ (Iff.trans hneg ?_)
  · refine forall₂_congr fun x _ ↦ forall_congr' fun _ ↦ ?_
    omega
  · refine forall_congr' fun s ↦ ?_
    have : (s.ncard ≤ d - 1) ↔ (s.ncard < d) := by omega
    rw [this]

/-- Finset formulation of `le_hammingMinDist_iff_linearIndepOn_col`: for `C ≠ ⊥` and `1 ≤ d`,
`d ≤ (C : Set (ι → F)).hammingMinDist` holds if and only if every `s : Finset ι` with `s.card < d`
indexes linearly independent columns of `H`. -/
theorem le_hammingMinDist_iff_linearIndependent_col_finset [DecidableEq F]
    (hC : C ≠ ⊥) (hH : C.IsParityCheckMatrix H) {d : ℕ} (hd : 1 ≤ d) :
    d ≤ (C : Set (ι → F)).hammingMinDist ↔
      ∀ s : Finset ι, s.card < d → LinearIndependent F (fun i : s ↦ H.col i) := by
  rw [le_hammingMinDist_iff_linearIndepOn_col hC hH hd]
  constructor
  · intro h s hs
    exact h (s : Set ι) (by rwa [Set.ncard_coe_finset])
  · intro h s hs
    classical
    have hli : LinearIndepOn F H.col (s.toFinset : Set ι) :=
      h s.toFinset (by rwa [← Set.ncard_eq_toFinset_card'])
    rwa [Set.coe_toFinset] at hli

/-- A nonzero linear code `C` with parity-check matrix `H` has minimum distance at least `2` if and
only if no column of `H` vanishes. -/
theorem two_le_hammingMinDist_iff_col_ne_zero [DecidableEq F]
    (hC : C ≠ ⊥) (hH : C.IsParityCheckMatrix H) :
    2 ≤ (C : Set (ι → F)).hammingMinDist ↔ ∀ i : ι, H.col i ≠ 0 := by
  rw [le_hammingMinDist_iff_linearIndepOn_col hC hH (by omega)]
  constructor
  · intro h i
    exact (linearIndepOn_singleton_iff F).mp (h {i} (by simp))
  · intro h s hs
    by_cases h0 : s.ncard = 0
    · rw [(Set.ncard_eq_zero (s := s)).mp h0]
      exact linearIndepOn_empty F H.col
    · have h1 : s.ncard = 1 := by omega
      obtain ⟨i, rfl⟩ := Set.ncard_eq_one.mp h1
      exact (linearIndepOn_singleton_iff F).mpr (h i)

/-- A nonzero linear code `C` with parity-check matrix `H` has minimum distance at least `3` if and
only if no column of `H` vanishes and no two distinct columns of `H` are scalar multiples of one
another. -/
theorem three_le_hammingMinDist_iff_col_ne_zero_and_not_smul [DecidableEq F]
    (hC : C ≠ ⊥) (hH : C.IsParityCheckMatrix H) :
    3 ≤ (C : Set (ι → F)).hammingMinDist ↔
      (∀ i : ι, H.col i ≠ 0) ∧ ∀ i j : ι, i ≠ j → ¬ ∃ a : F, a • H.col i = H.col j := by
  rw [le_hammingMinDist_iff_linearIndepOn_col hC hH (by omega)]
  constructor
  · intro h
    refine ⟨fun i ↦ (linearIndepOn_singleton_iff F).mp (h {i} (by simp)), fun i j hij ⟨a, ha⟩ ↦ ?_⟩
    have h2 : LinearIndepOn F H.col {i, j} := h {i, j} (by
      have hle := Set.ncard_insert_le i {j}
      rw [Set.ncard_singleton] at hle
      omega)
    rw [linearIndepOn_iff'] at h2
    classical
    let t : Finset ι := {i, j}
    let g : ι → F := fun k ↦ if k = i then a else if k = j then -1 else 0
    have ht : (t : Set ι) ⊆ {i, j} := by simp [t]
    have hsum : ∑ k ∈ t, g k • H.col k = 0 := by
      rw [Finset.sum_pair hij]
      simp [g, hij.symm, ha]
    have hj0 := h2 t g ht hsum j (by simp [t])
    simp [g, hij.symm] at hj0
  · rintro ⟨hnz, hnp⟩ s hs
    by_cases h0 : s.ncard = 0
    · rw [(Set.ncard_eq_zero (s := s)).mp h0]
      exact linearIndepOn_empty F H.col
    · by_cases h1 : s.ncard = 1
      · obtain ⟨i, rfl⟩ := Set.ncard_eq_one.mp h1
        exact (linearIndepOn_singleton_iff F).mpr (hnz i)
      · have h2 : s.ncard = 2 := by omega
        obtain ⟨i, j, hij, rfl⟩ := Set.ncard_eq_two.mp h2
        exact linearIndepOn_pair_of_ne_zero_of_not_smul hij (hnz i) (hnz j)
          (fun a ha ↦ hnp i j hij ⟨a, ha⟩)

/-- Projective-space characterization of minimum distance at least `3`: a nonzero linear code `C`
with parity-check matrix `H` satisfies `3 ≤ (C : Set (ι → F)).hammingMinDist` if and only if every
column of `H` is nonzero and sending each coordinate `i` to the projective point `[H.col i]` in
`Projectivization F (ρ → F)` is injective. -/
theorem three_le_hammingMinDist_iff_projectivization_injective [DecidableEq F]
    (hC : C ≠ ⊥) (hH : C.IsParityCheckMatrix H) :
    3 ≤ (C : Set (ι → F)).hammingMinDist ↔
      ∃ hcol : ∀ i : ι, H.col i ≠ 0,
        Function.Injective fun i : ι ↦ Projectivization.mk F (H.col i) (hcol i) := by
  rw [three_le_hammingMinDist_iff_col_ne_zero_and_not_smul hC hH]
  constructor
  · rintro ⟨hcol, hnp⟩
    refine ⟨hcol, fun i j hij ↦ ?_⟩
    by_contra hne
    rw [Projectivization.mk_eq_mk_iff'] at hij
    obtain ⟨a, ha⟩ := hij
    exact hnp j i (Ne.symm hne) ⟨a, ha⟩
  · rintro ⟨hcol, hinj⟩
    refine ⟨hcol, fun i j hij ⟨a, ha⟩ ↦ hij ?_⟩
    exact hinj ((Projectivization.mk_eq_mk_iff' F (H.col j) (H.col i) (hcol j) (hcol i)).mpr
      ⟨a, ha⟩).symm

end ParityCheckColumn

end LinearCode
end TauCeti

/-! ### Coordinate-restriction injectivity and the nonlinear Singleton bound -/

namespace Set

/-- **Coordinate-restriction injectivity**: if a code `C` on dependent alphabets `(β i)_{i ∈ ι}`
deletes strictly fewer than `C.hammingMinDist` coordinates (`sᶜ.ncard < C.hammingMinDist`), then
coordinate restriction `x ↦ x|_s` is injective on `C`. -/
theorem injective_restrict_of_ncard_compl_lt_hammingMinDist
    {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)]
    {C : Set (∀ i, β i)} {s : Set ι} (hs : sᶜ.ncard < C.hammingMinDist) :
    Function.Injective (fun x : C ↦ fun i : s ↦ x.val i) := by
  intro x y hxy
  by_contra hne
  have hval : x.val ≠ y.val := fun h ↦ hne (Subtype.ext h)
  have hsub : {i | x.val i ≠ y.val i} ⊆ sᶜ := fun i hi his ↦ hi (congrFun hxy ⟨i, his⟩)
  have hd : hammingDist x.val y.val ≤ sᶜ.ncard := by
    rw [TauCeti.hammingDist_eq_ncard_setOf_ne]
    exact Set.ncard_le_ncard hsub
  exact not_le_of_gt hs ((Set.hammingMinDist_le x.property y.property hval).trans hd)

/-- **Nonlinear Singleton bound**: every code `C ⊆ ι → α` with at least two distinct codewords over
a finite alphabet `α` satisfies
`Nat.card C ≤ Fintype.card α ^ (Fintype.card ι - C.hammingMinDist + 1)`. -/
theorem natCard_le_pow_card_sub_hammingMinDist_add_one
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {C : Set (ι → α)} (hC : C.Nontrivial) :
    Nat.card C ≤ Fintype.card α ^ (Fintype.card ι - C.hammingMinDist + 1) := by
  classical
  have hd_pos : 0 < C.hammingMinDist := Set.hammingMinDist_pos_iff.mpr hC
  have hd_le : C.hammingMinDist ≤ Fintype.card ι := Set.hammingMinDist_le_card
  have hk : Fintype.card ι - C.hammingMinDist + 1 ≤ (Set.univ : Set ι).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  obtain ⟨s, -, hs_card⟩ := Set.exists_subset_card_eq hk
  have hsc : sᶜ.ncard < C.hammingMinDist := by
    have hsum := Set.ncard_add_ncard_compl s
    rw [Nat.card_eq_fintype_card, hs_card] at hsum
    omega
  have hinj := injective_restrict_of_ncard_compl_lt_hammingMinDist hsc
  let _ := Fintype.ofFinite s
  calc Nat.card C ≤ Nat.card (s → α) := Nat.card_le_card_of_injective _ hinj
    _ = Fintype.card α ^ Fintype.card s := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun]
    _ = Fintype.card α ^ (Fintype.card ι - C.hammingMinDist + 1) := by
        rw [Set.fintypeCard_eq_ncard, hs_card]

/-- Over a nonempty finite coordinate set and nontrivial alphabet, the ambient word space
`Set.univ` has minimum Hamming distance `1`. -/
@[simp]
theorem hammingMinDist_univ {ι α : Type*} [Fintype ι] [Nonempty ι] [Nontrivial α] [DecidableEq α] :
    (Set.univ : Set (ι → α)).hammingMinDist = 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let x : ι → α := Function.const ι a
  let y : ι → α := Function.update x i₀ b
  have hxy : x ≠ y := fun h ↦ hab (by simpa [x, y] using congrFun h i₀)
  have hpos : 0 < (Set.univ : Set (ι → α)).hammingMinDist :=
    Set.hammingMinDist_pos_iff.mpr ⟨x, Set.mem_univ x, y, Set.mem_univ y, hxy⟩
  have hdist : hammingDist x y = 1 := by
    rw [hammingDist]
    have hflt : (Finset.univ.filter fun j ↦ x j ≠ y j) = {i₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hj : j = i₀
      · subst hj
        simp [x, y, hab]
      · simp [x, y, hj]
    rw [hflt, Finset.card_singleton]
  have hle : (Set.univ : Set (ι → α)).hammingMinDist ≤ 1 :=
    hdist ▸ Set.hammingMinDist_le (Set.mem_univ x) (Set.mem_univ y) hxy
  omega

end Set

/-! ### Linear Singleton bound and Maximum Distance Separable (`IsMDS`) codes -/

namespace TauCeti

section LinearSingletonAndMDS

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- **Linear Singleton bound**: over any field `F` (not necessarily finite), every nonzero linear
code `C ≤ ι → F` satisfies
`Module.finrank F C + (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι + 1`. -/
theorem finrank_add_hammingMinDist_le_card_add_one
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    Module.finrank F C + (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι + 1 := by
  obtain ⟨s, -, hs⟩ := exists_isInformationSet C
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hpos : 0 < Module.finrank F C := Module.finrank_pos
  have hscard : s.ncard = Module.finrank F C := hs.ncard_eq_finrank
  have hsne : s.Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite s), hscard]
    exact hpos
  obtain ⟨i₀, hi₀⟩ := hsne
  classical
  let y : s → F := Pi.single ⟨i₀, hi₀⟩ 1
  let x := hs.equiv.symm y
  have hx0 : (x : ι → F) ≠ 0 := by
    intro h0
    have h1 : (x : ι → F) i₀ = 1 := by
      simpa [x, y] using hs.equiv_symm_apply y ⟨i₀, hi₀⟩
    rw [h0, Pi.zero_apply] at h1
    exact zero_ne_one h1
  have hsupp : Function.support (x : ι → F) ⊆ insert i₀ sᶜ := by
    intro i hi
    rw [Function.mem_support] at hi
    by_cases his : i ∈ s
    · by_cases hii₀ : i = i₀
      · exact Or.inl hii₀
      · exfalso
        have hxi : (x : ι → F) i = 0 := by
          have := hs.equiv_symm_apply y ⟨i, his⟩
          have hne : (⟨i, his⟩ : s) ≠ ⟨i₀, hi₀⟩ := fun h ↦ hii₀ (congrArg Subtype.val h)
          simpa [x, y, Pi.single_eq_of_ne hne] using this
        exact hi hxi
    · exact Or.inr his
  have hwt : hammingNorm (x : ι → F) ≤ 1 + sᶜ.ncard := by
    rw [hammingNorm_eq_ncard_support]
    exact (Set.ncard_le_ncard hsupp).trans ((Set.ncard_insert_le _ _).trans (by omega))
  have hd : (C : Set (ι → F)).hammingMinDist ≤ hammingNorm (x : ι → F) :=
    Set.hammingMinDist_le_hammingNorm C.zero_mem x.property hx0
  have hsum := Set.ncard_add_ncard_compl s
  rw [Nat.card_eq_fintype_card, hscard] at hsum
  omega

/-- A linear code `C ≤ ι → F` is **Maximum Distance Separable** (`IsMDS`) if it is nonzero (`C ≠ ⊥`)
and attains equality in the linear Singleton bound:
`Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι + 1`. -/
def IsMDS (C : LinearCode F ι) : Prop :=
  C ≠ ⊥ ∧ Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι + 1

/-- Defining conjunction for `IsMDS`. -/
theorem isMDS_def (C : LinearCode F ι) :
    IsMDS C ↔
      C ≠ ⊥ ∧ Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι + 1 :=
  Iff.rfl

/-- For a nonzero linear code `C`, `IsMDS C` holds if and only if
`Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι + 1`. -/
@[simp, grind =]
theorem isMDS_iff_of_ne_bot {C : LinearCode F ι} (hC : C ≠ ⊥) :
    IsMDS C ↔ Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι + 1 :=
  and_iff_right hC

/-- The zero code is never Maximum Distance Separable. -/
@[simp]
theorem not_isMDS_bot : ¬ IsMDS (⊥ : LinearCode F ι) :=
  fun h ↦ h.1 rfl

/-- Every MDS code is nonzero. -/
theorem IsMDS.ne_bot {C : LinearCode F ι} (h : IsMDS C) : C ≠ ⊥ := h.1

/-- Every MDS code attains equality in the linear Singleton bound. -/
theorem IsMDS.finrank_add_hammingMinDist {C : LinearCode F ι} (h : IsMDS C) :
    Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι + 1 := h.2

/-- Exact minimum distance formula `n - k + 1` for an MDS code. -/
theorem IsMDS.hammingMinDist_eq {C : LinearCode F ι} (h : IsMDS C) :
    (C : Set (ι → F)).hammingMinDist = Fintype.card ι - Module.finrank F C + 1 := by
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hsum := h.finrank_add_hammingMinDist
  omega

/-- Monomial equivalence preserves the `IsMDS` property. -/
theorem IsMonomialEquivalent.isMDS_iff {κ : Type*} [Fintype κ]
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsMonomialEquivalent C D) :
    IsMDS C ↔ IsMDS D := by
  have hcard : Fintype.card ι = Fintype.card κ := by
    obtain ⟨_, e, _⟩ := isMonomialEquivalent_iff.mp h
    exact Fintype.card_congr e
  have hbot : C ≠ ⊥ ↔ D ≠ ⊥ := by
    obtain ⟨u, e, rfl⟩ := isMonomialEquivalent_iff.mp h
    simp [Submodule.map_eq_bot_iff]
  rw [isMDS_def, isMDS_def, hbot, h.finrank_eq, h.hammingMinDist_eq, hcard]

/-- Reindexing coordinates preserves `IsMDS`. -/
@[simp]
theorem isMDS_reindex_iff {κ : Type*} [Fintype κ] (C : LinearCode F ι) (e : κ ≃ ι) :
    IsMDS (reindex C e) ↔ IsMDS C :=
  (isPermutationEquivalent_reindex C e).isMonomialEquivalent.isMDS_iff

end LinearSingletonAndMDS

/-! ### Equivalent characterizations and Euclidean duality of MDS codes -/

section GeneratorColumnInformationSet

variable {F ι κ : Type*} [Field F] [Finite ι] [Fintype κ]

/-- For a generator matrix `G` of `C` with linearly independent rows and a subset `s` of
cardinality `Module.finrank F C`, `s` is an information set for `C` if and only if the columns of
`G` indexed by `s` are linearly independent over `F`. -/
theorem LinearCode.isInformationSet_iff_linearIndepOn_col
    {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    {s : Set ι} (hs : s.ncard = Module.finrank F C) :
    IsInformationSet C s ↔ LinearIndepOn F G.col s := by
  classical
  let _ := Fintype.ofFinite s
  have hκ : Fintype.card κ = Module.finrank F C :=
    LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
  have hscard : Fintype.card s = Fintype.card κ := by
    rw [Set.fintypeCard_eq_ncard, hs, hκ]
  let enc : (κ → F) ≃ₗ[F] C := hG.encodingEquiv hli
  let M : Matrix κ s F := G.submatrix id Subtype.val
  have hcomp : ((fun x : C ↦ fun i : s ↦ (x : ι → F) i) ∘ enc) = M.vecMulLinear := by
    ext a i
    simp [enc, M, Matrix.vecMul_apply, dotProduct]
  have hbij_eq : IsInformationSet C s ↔ Function.Bijective M.vecMulLinear := by
    rw [isInformationSet_def, ← Function.Bijective.of_comp_iff _ enc.bijective, hcomp]
  rw [hbij_eq]
  have hfin : Module.finrank F (κ → F) = Module.finrank F (s → F) := by
    simp [hscard]
  have hbij_range : Function.Bijective M.vecMulLinear ↔ LinearMap.range M.vecMulLinear = ⊤ := by
    constructor
    · exact fun hb ↦ LinearMap.range_eq_top.mpr hb.2
    · intro hr
      have hsurj : Function.Surjective M.vecMulLinear := LinearMap.range_eq_top.mp hr
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩
  rw [hbij_range]
  have hrk : LinearMap.range M.vecMulLinear = ⊤ ↔ M.rank = Fintype.card s := by
    constructor
    · intro hr
      rw [← Matrix.finrank_span_range_row, ← Matrix.generatedBy_eq_span_rows,
        Matrix.generatedBy_def, hr, finrank_top, Module.finrank_fintype_fun_eq_card]
    · intro hr
      apply Submodule.eq_top_of_finrank_eq
      rw [← Matrix.generatedBy_def, Matrix.generatedBy_eq_span_rows,
        Matrix.finrank_span_range_row, hr, Module.finrank_fintype_fun_eq_card]
  rw [hrk, ← Matrix.rank_transpose, ← Matrix.finrank_span_range_row]
  have hcol : Mᵀ.row = fun i : s ↦ G.col i := rfl
  rw [hcol]
  change (Module.finrank F (Submodule.span F (Set.range fun i : s ↦ G.col i)) = Fintype.card s) ↔
    LinearIndependent F (fun i : s ↦ G.col i)
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, eq_comm]

end GeneratorColumnInformationSet

section Characterizations

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- Information-set characterization of MDS codes: a nonzero linear code `C` is MDS if and only if
every coordinate subset `s` of cardinality `Module.finrank F C` is an information set for `C`. -/
theorem isMDS_iff_forall_isInformationSet {C : LinearCode F ι} (hC : C ≠ ⊥) :
    IsMDS C ↔ ∀ s : Set ι, s.ncard = Module.finrank F C → IsInformationSet C s := by
  rw [isMDS_iff_of_ne_bot hC]
  constructor
  · intro hmds s hs
    have hsc : sᶜ.ncard < (C : Set (ι → F)).hammingMinDist := by
      have hsum := Set.ncard_add_ncard_compl s
      rw [Nat.card_eq_fintype_card, hs] at hsum
      omega
    have hinj := Set.injective_restrict_of_ncard_compl_lt_hammingMinDist hsc
    classical
    let _ := Fintype.ofFinite s
    let f : C →ₗ[F] (s → F) := (LinearMap.funLeft F F (Subtype.val : s → ι)).domRestrict C
    have hf_inj : Function.Injective f := hinj
    have hfin : Module.finrank F C = Module.finrank F (s → F) := by
      rw [Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard, hs]
    exact (isInformationSet_def C s).mpr
      ⟨hf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hf_inj⟩
  · intro hinfo
    have hupper := finrank_add_hammingMinDist_le_card_add_one hC
    by_contra hne
    have hlt : Module.finrank F C + (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι := by omega
    obtain ⟨x, hxC, hx0, hxd⟩ := LinearCode.exists_hammingNorm_eq_hammingMinDist_linear hC
    rw [hammingNorm_eq_ncard_support] at hxd
    have hk_le : Module.finrank F C ≤ (Function.support x)ᶜ.ncard := by
      have hsum := Set.ncard_add_ncard_compl (Function.support x)
      rw [Nat.card_eq_fintype_card, hxd] at hsum
      omega
    obtain ⟨s, hs_sub, hs_card⟩ := Set.exists_subset_card_eq hk_le
    have hs_info := hinfo s hs_card
    have hxeq0 : (⟨x, hxC⟩ : C) = 0 := hs_info.ext fun i ↦ by
      have hi : i.val ∉ Function.support x := hs_sub i.property
      exact Function.notMem_support.mp hi
    exact hx0 (congrArg Subtype.val hxeq0)

/-- Shortening characterization of MDS codes: a nonzero linear code `C` is MDS if and only if
shortening `C` to any coordinate subset `t` of cardinality `Fintype.card ι - Module.finrank F C`
yields the zero code `⊥`. -/
theorem isMDS_iff_forall_shorten_eq_bot {C : LinearCode F ι} (hC : C ≠ ⊥) :
    IsMDS C ↔
      ∀ t : Set ι, t.ncard = Fintype.card ι - Module.finrank F C → shorten C t = ⊥ := by
  rw [isMDS_iff_forall_isInformationSet hC]
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  constructor
  · intro h t ht
    have htc : tᶜ.ncard = Module.finrank F C := by
      have hsum := Set.ncard_add_ncard_compl t
      rw [Nat.card_eq_fintype_card, ht] at hsum
      omega
    have hbot := (h tᶜ htc).shorten_compl_eq_bot
    rwa [compl_compl] at hbot
  · intro h s hs
    have hsc : sᶜ.ncard = Fintype.card ι - Module.finrank F C := by
      have hsum := Set.ncard_add_ncard_compl s
      rw [Nat.card_eq_fintype_card, hs] at hsum
      omega
    have hsh : shorten C sᶜ = ⊥ := h sᶜ hsc
    rw [isInformationSet_iff_puncture_eq_top_and_shorten_compl_eq_bot]
    refine ⟨?_, hsh⟩
    have hdim := finrank_puncture_add_finrank_shorten_compl C s
    rw [hsh, finrank_bot, add_zero] at hdim
    classical
    let _ := Fintype.ofFinite s
    apply Submodule.eq_top_of_finrank_eq
    rw [hdim, Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard, hs]

/-- Codeword-support characterization of MDS codes: a nonzero linear code `C` is MDS if and only if
every nonzero codeword in `C` has support size strictly exceeding
`Fintype.card ι - Module.finrank F C`. -/
theorem isMDS_iff_forall_ncard_support_gt {C : LinearCode F ι} (hC : C ≠ ⊥) :
    IsMDS C ↔
      ∀ x ∈ C, x ≠ 0 → Fintype.card ι - Module.finrank F C < (Function.support x).ncard := by
  rw [isMDS_iff_of_ne_bot hC]
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hub := finrank_add_hammingMinDist_le_card_add_one hC
  have heq : (Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι + 1) ↔
      Fintype.card ι - Module.finrank F C + 1 ≤ (C : Set (ι → F)).hammingMinDist := by omega
  rw [heq, LinearCode.le_hammingMinDist_iff_hammingNorm_linear hC]
  refine forall₂_congr fun x _ ↦ forall_congr' fun _ ↦ ?_
  rw [hammingNorm_eq_ncard_support]
  omega

/-- Universal generator-matrix column characterization of MDS codes: for `C ≠ ⊥`, `C` is MDS if and
only if for every full-row-rank generator matrix `G` of `C`, every `k`-element subset of columns of
`G` is linearly independent. -/
theorem isMDS_iff_forall_isGeneratorMatrix_linearIndepOn_col
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    IsMDS C ↔
      ∀ (κ : Type) [Fintype κ] (G : Matrix κ ι F),
        C.IsGeneratorMatrix G → LinearIndependent F G.row →
          ∀ s : Set ι, s.ncard = Module.finrank F C → LinearIndepOn F G.col s := by
  rw [isMDS_iff_forall_isInformationSet hC]
  constructor
  · intro h κ _ G hG hli s hs
    exact (LinearCode.isInformationSet_iff_linearIndepOn_col hG hli hs).mp (h s hs)
  · intro h s hs
    obtain ⟨G, hG, hli⟩ := LinearCode.exists_isGeneratorMatrix C
    exact (LinearCode.isInformationSet_iff_linearIndepOn_col hG hli hs).mpr
      (h (Fin (Module.finrank F C)) G hG hli s hs)

/-- Existential generator-matrix column characterization of MDS codes: for `C ≠ ⊥`, `C` is MDS if
and only if there exists a full-row-rank generator matrix `G` of `C` whose every `k`-element subset
of columns is linearly independent. -/
theorem isMDS_iff_exists_isGeneratorMatrix_linearIndepOn_col
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    IsMDS C ↔
      ∃ (κ : Type) (_ : Fintype κ) (G : Matrix κ ι F),
        C.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧
          ∀ s : Set ι, s.ncard = Module.finrank F C → LinearIndepOn F G.col s := by
  rw [isMDS_iff_forall_isInformationSet hC]
  constructor
  · intro h
    obtain ⟨G, hG, hli⟩ := LinearCode.exists_isGeneratorMatrix C
    exact ⟨Fin (Module.finrank F C), inferInstance, G, hG, hli, fun s hs ↦
      (LinearCode.isInformationSet_iff_linearIndepOn_col hG hli hs).mp (h s hs)⟩
  · rintro ⟨κ, hκ, G, hG, hli, hcols⟩ s hs
    exact (LinearCode.isInformationSet_iff_linearIndepOn_col hG hli hs).mpr (hcols s hs)

/-- Fixed generator-matrix column characterization of MDS codes: given any fixed full-row-rank
generator matrix `G` of a nonzero code `C`, `C` is MDS if and only if every `k`-element subset of
columns of `G` is linearly independent. -/
theorem LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
    {κ : Type*} [Fintype κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    (hC : C ≠ ⊥) (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    IsMDS C ↔ ∀ s : Set ι, s.ncard = Module.finrank F C → LinearIndepOn F G.col s := by
  rw [isMDS_iff_forall_isInformationSet hC]
  exact forall₂_congr fun s hs ↦ LinearCode.isInformationSet_iff_linearIndepOn_col hG hli hs

/-- Fixed parity-check-matrix column characterization of MDS codes: given any parity-check matrix
`H` of a nonzero code `C` (not even requiring linearly independent rows), `C` is MDS if and only if
every `(n - k)`-element subset of columns of `H` is linearly independent. -/
theorem LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix
    {ρ : Type*} {C : LinearCode F ι} {H : Matrix ρ ι F}
    (hC : C ≠ ⊥) (hH : C.IsParityCheckMatrix H) :
    IsMDS C ↔
      ∀ t : Set ι, t.ncard = Fintype.card ι - Module.finrank F C → LinearIndepOn F H.col t := by
  rw [isMDS_iff_of_ne_bot hC]
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hub := finrank_add_hammingMinDist_le_card_add_one hC
  have heq : (Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι + 1) ↔
      Fintype.card ι - Module.finrank F C + 1 ≤ (C : Set (ι → F)).hammingMinDist := by omega
  rw [heq, LinearCode.le_hammingMinDist_iff_linearIndepOn_col hC hH (by omega)]
  constructor
  · intro h t ht
    exact h t (by omega)
  · intro h u hu
    classical
    have hu_le : u.toFinset.card ≤ Fintype.card ι - Module.finrank F C := by
      rw [← Set.ncard_eq_toFinset_card']
      omega
    obtain ⟨t, htu, ht_card⟩ := Finset.exists_superset_card_eq hu_le (by omega)
    have hli : LinearIndepOn F H.col (t : Set ι) := h (t : Set ι) (by rwa [Set.ncard_coe_finset])
    refine hli.mono fun x hx ↦ ?_
    exact Finset.mem_coe.mpr (htu (Set.mem_toFinset.mpr hx))

/-- Universal full-row-rank parity-check-matrix column characterization of MDS codes. -/
theorem isMDS_iff_forall_isParityCheckMatrix_linearIndepOn_col
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    IsMDS C ↔
      ∀ (ρ : Type) [Fintype ρ] (H : Matrix ρ ι F),
        C.IsParityCheckMatrix H → LinearIndependent F H.row →
          ∀ t : Set ι, t.ncard = Fintype.card ι - Module.finrank F C →
            LinearIndepOn F H.col t := by
  constructor
  · intro hmds ρ _ H hH _
    exact (LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hC hH).mp hmds
  · intro h
    obtain ⟨H, hH, hli⟩ := LinearCode.exists_isParityCheckMatrix C
    exact (LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hC hH).mpr
      (h (Fin (Fintype.card ι - Module.finrank F C)) H hH hli)

/-- Existential full-row-rank parity-check-matrix column characterization of MDS codes. -/
theorem isMDS_iff_exists_isParityCheckMatrix_linearIndepOn_col
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    IsMDS C ↔
      ∃ (ρ : Type) (_ : Fintype ρ) (H : Matrix ρ ι F),
        C.IsParityCheckMatrix H ∧ LinearIndependent F H.row ∧
          ∀ t : Set ι, t.ncard = Fintype.card ι - Module.finrank F C →
            LinearIndepOn F H.col t := by
  constructor
  · intro hmds
    obtain ⟨H, hH, hli⟩ := LinearCode.exists_isParityCheckMatrix C
    exact ⟨Fin (Fintype.card ι - Module.finrank F C), inferInstance, H, hH, hli,
      (LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hC hH).mp hmds⟩
  · rintro ⟨ρ, _, H, hH, -, hcols⟩
    exact (LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hC hH).mpr hcols

/-- **Equivalent characterizations of Maximum Distance Separable linear codes (`List.TFAE`)**: for
every nonzero linear code `C ≤ ι → F`, the Singleton-bound equality `IsMDS C`, universal
information-set property, triviality of all `(n - k)`-coordinate shortenings, universal generator
column independence, and universal parity-check column independence are all equivalent. -/
theorem isMDS_tfae {C : LinearCode F ι} (hC : C ≠ ⊥) :
    [ IsMDS C,
      ∀ s : Set ι, s.ncard = Module.finrank F C → IsInformationSet C s,
      ∀ t : Set ι, t.ncard = Fintype.card ι - Module.finrank F C → shorten C t = ⊥,
      ∀ (κ : Type) [Fintype κ] (G : Matrix κ ι F),
        C.IsGeneratorMatrix G → LinearIndependent F G.row →
          ∀ s : Set ι, s.ncard = Module.finrank F C → LinearIndepOn F G.col s,
      ∀ (ρ : Type) [Fintype ρ] (H : Matrix ρ ι F),
        C.IsParityCheckMatrix H → LinearIndependent F H.row →
          ∀ t : Set ι, t.ncard = Fintype.card ι - Module.finrank F C →
            LinearIndepOn F H.col t ].TFAE := by
  tfae_have 1 ↔ 2 := isMDS_iff_forall_isInformationSet hC
  tfae_have 1 ↔ 3 := isMDS_iff_forall_shorten_eq_bot hC
  tfae_have 1 ↔ 4 := isMDS_iff_forall_isGeneratorMatrix_linearIndepOn_col hC
  tfae_have 1 ↔ 5 := isMDS_iff_forall_isParityCheckMatrix_linearIndepOn_col hC
  tfae_finish

/-- **Euclidean duality of MDS codes**: a proper nonzero linear code (`C ≠ ⊥` and `C ≠ ⊤`) is
Maximum Distance Separable if and only if its Euclidean dual `C.euclideanDual` is Maximum Distance
Separable. -/
theorem isMDS_iff_isMDS_euclideanDual {C : LinearCode F ι} (hbot : C ≠ ⊥) (htop : C ≠ ⊤) :
    IsMDS C ↔ IsMDS C.euclideanDual := by
  have hdual_bot : C.euclideanDual ≠ ⊥ := by
    intro h
    apply htop
    simpa only [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_bot_eq_top] using
      congrArg Submodule.euclideanDual h
  have hdim_sum := Submodule.finrank_add_finrank_euclideanDual C
  have hdual_dim : Module.finrank F C.euclideanDual = Fintype.card ι - Module.finrank F C := by
    omega
  rw [isMDS_iff_forall_shorten_eq_bot hbot, isMDS_iff_forall_isInformationSet hdual_bot]
  refine forall_congr' fun t ↦ ?_
  rw [hdual_dim]
  refine imp_congr_right fun ht ↦ ?_
  classical
  let _ := Fintype.ofFinite t
  rw [isInformationSet_iff_puncture_eq_top_and_shorten_compl_eq_bot]
  constructor
  · intro hsh
    have hpunc : puncture C.euclideanDual t = ⊤ := by
      rw [← euclideanDual_shorten t C, hsh, Submodule.euclideanDual_bot_eq_top]
    refine ⟨hpunc, ?_⟩
    have hrn := finrank_puncture_add_finrank_shorten_compl C.euclideanDual t
    rw [hpunc, finrank_top, Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard, ht,
      hdual_dim] at hrn
    have h0 : Module.finrank F (shorten C.euclideanDual tᶜ) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp h0
  · rintro ⟨hpunc, -⟩
    apply Submodule.euclideanDual_injective
    rw [euclideanDual_shorten, hpunc, Submodule.euclideanDual_bot_eq_top]

/-- Forward implication of `isMDS_iff_isMDS_euclideanDual`: the Euclidean dual of a proper MDS code
is MDS. -/
theorem IsMDS.euclideanDual {C : LinearCode F ι} (h : IsMDS C) (htop : C ≠ ⊤) :
    IsMDS C.euclideanDual :=
  (isMDS_iff_isMDS_euclideanDual h.ne_bot htop).mp h

end Characterizations

/-! ### Concrete MDS families and non-vacuity / non-tautology witnesses -/

section RepetitionDimension

variable {F ι : Type*} [Field F] [Nonempty ι]

/-- Over a nonempty coordinate set, the repetition code has dimension `1`. -/
@[simp]
theorem finrank_repetitionCode : Module.finrank F (repetitionCode F ι) = 1 := by
  have heq : repetitionCode F ι = Submodule.span F {Function.const ι (1 : F)} := by
    ext x
    rw [mem_repetitionCode, Submodule.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, by ext i; simpa using congrFun ha i⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, by ext i; simpa using congrFun ha i⟩⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne : Function.const ι (1 : F) ≠ 0 := fun h ↦ one_ne_zero (congrFun h i₀)
  rw [heq, finrank_span_singleton hne]

end RepetitionDimension

section ConcreteMDS

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- Over a nonempty coordinate set, the whole word space `⊤` has minimum Hamming distance `1`. -/
theorem hammingMinDist_top [Nonempty ι] :
    Set.hammingMinDist ((⊤ : LinearCode F ι) : Set (ι → F)) = 1 := by
  rw [Submodule.top_coe, Set.hammingMinDist_univ]

/-- Over a nonempty finite coordinate set, the whole word space `⊤ : LinearCode F ι` is MDS. -/
theorem isMDS_top [Nonempty ι] : IsMDS (⊤ : LinearCode F ι) := by
  refine ⟨top_ne_bot, ?_⟩
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, hammingMinDist_top]

/-- Over a nonempty finite coordinate set, the repetition code `repetitionCode F ι` is MDS. -/
theorem isMDS_repetitionCode [Nonempty ι] : IsMDS (repetitionCode F ι) := by
  have hne : repetitionCode F ι ≠ ⊥ := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    intro h
    have h1 : Function.const ι (1 : F) ∈ repetitionCode F ι :=
      (mem_repetitionCode F ι).mpr ⟨1, rfl⟩
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero (congrFun h1 i₀)
  refine ⟨hne, ?_⟩
  rw [finrank_repetitionCode, hammingMinDist_repetitionCode, add_comm]

/-- Over a coordinate set with at least `2` elements, the single-parity-check code has minimum
Hamming distance `2`. -/
@[simp]
theorem hammingMinDist_singleParityCheckCode (hcard : 2 ≤ Fintype.card ι) :
    Set.hammingMinDist (singleParityCheckCode F ι : Set (ι → F)) = 2 := by
  classical
  have h1lt : 1 < Fintype.card ι := by omega
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card h1lt
  let w : ι → F := Pi.single i (1 : F) - Pi.single j (1 : F)
  have hw_mem : w ∈ singleParityCheckCode F ι := by
    rw [mem_singleParityCheckCode]
    simp [w]
  have hw_ne : w ≠ 0 := by
    intro h
    have hi : w i = 1 := by simp [w, hij]
    rw [h, Pi.zero_apply] at hi
    exact zero_ne_one hi
  have hw_wt : hammingNorm w = 2 := by
    rw [hammingNorm]
    have hflt : (Finset.univ.filter fun k ↦ w k ≠ 0) = {i, j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hki : k = i
      · subst hki; simp [w, hij]
      · by_cases hkj : k = j
        · subst hkj; simp [w, hki]
        · simp [w, hki, hkj]
    rw [hflt, Finset.card_pair hij]
  have hSPC_ne : singleParityCheckCode F ι ≠ ⊥ := fun h ↦ hw_ne (by simpa [h] using hw_mem)
  apply le_antisymm
  · exact hw_wt ▸ Set.hammingMinDist_le_hammingNorm
      (singleParityCheckCode F ι).zero_mem hw_mem hw_ne
  · rw [LinearCode.le_hammingMinDist_iff_hammingNorm_linear hSPC_ne]
    intro x hx hx0
    by_contra hlt
    have hpos : 0 < hammingNorm x := hammingNorm_pos_iff.mpr hx0
    have heq1 : hammingNorm x = 1 := by omega
    rw [hammingNorm, Finset.card_eq_one] at heq1
    obtain ⟨k, hk⟩ := heq1
    have hxk : x k ≠ 0 := by
      have hmem : k ∈ Finset.univ.filter (fun m ↦ x m ≠ 0) := hk ▸ Finset.mem_singleton_self k
      simpa using hmem
    have hsum : ∑ m, x m = x k := by
      refine Finset.sum_eq_single k (fun m _ hmk ↦ ?_) (by simp)
      by_contra hxm
      have hm : m ∈ Finset.univ.filter (fun l ↦ x l ≠ 0) := by simp [hxm]
      rw [hk, Finset.mem_singleton] at hm
      exact hmk hm
    rw [mem_singleParityCheckCode, hsum] at hx
    exact hxk hx

/-- Over a coordinate set of cardinality at least `2`, the single-parity-check code
`singleParityCheckCode F ι` is MDS. -/
theorem isMDS_singleParityCheckCode (hcard : 2 ≤ Fintype.card ι) :
    IsMDS (singleParityCheckCode F ι) := by
  have hdim := finrank_singleParityCheckCode F ι
  have hne : singleParityCheckCode F ι ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdim
    omega
  refine ⟨hne, ?_⟩
  rw [hdim, hammingMinDist_singleParityCheckCode hcard]
  omega

end ConcreteMDS

section Witnesses

variable {F : Type*} [Field F] [DecidableEq F]

/-- Non-vacuity witness: over every field `F`, there exists a proper nonzero MDS linear code of
block length `3` (namely `singleParityCheckCode F (Fin 3)`). -/
theorem exists_isMDS_fin_three : ∃ C : LinearCode F (Fin 3), IsMDS C :=
  ⟨singleParityCheckCode F (Fin 3), isMDS_singleParityCheckCode (by simp)⟩

/-- Non-tautology witness: over every field `F`, there exists a nonzero linear code of block length
`3` that is **not** MDS (the `1`-dimensional subcode spanned by a single coordinate vector). -/
theorem exists_ne_bot_and_not_isMDS_fin_three :
    ∃ C : LinearCode F (Fin 3), C ≠ ⊥ ∧ ¬ IsMDS C := by
  let x₀ : Fin 3 → F := Pi.single (0 : Fin 3) (1 : F)
  let C : LinearCode F (Fin 3) := Submodule.span F {x₀}
  have hx₀ : x₀ ≠ 0 := by
    intro h
    have h1 : (1 : F) = 0 := by simpa [x₀] using congrFun h 0
    exact one_ne_zero h1
  have hC : C ≠ ⊥ := by
    intro h
    have hmem : x₀ ∈ C := Submodule.subset_span (Set.mem_singleton x₀)
    rw [h, Submodule.mem_bot] at hmem
    exact hx₀ hmem
  have hfin : Module.finrank F C = 1 := finrank_span_singleton hx₀
  have hwt : hammingNorm x₀ = 1 := by
    rw [hammingNorm]
    have hflt : (Finset.univ.filter fun j : Fin 3 ↦ x₀ j ≠ 0) = {0} := by
      ext j
      simp [x₀, Pi.single_apply]
    rw [hflt, Finset.card_singleton]
  have hd_le : (C : Set (Fin 3 → F)).hammingMinDist ≤ 1 :=
    hwt ▸ Set.hammingMinDist_le_hammingNorm C.zero_mem
      (Submodule.subset_span (Set.mem_singleton x₀)) hx₀
  refine ⟨C, hC, ?_⟩
  rw [isMDS_iff_of_ne_bot hC, hfin, Fintype.card_fin]
  omega

end Witnesses

end TauCeti
