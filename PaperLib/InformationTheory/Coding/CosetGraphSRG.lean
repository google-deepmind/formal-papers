module

public import PaperLib.InformationTheory.Coding.CompletelyRegular
public import PaperLib.InformationTheory.Coding.TernaryGolay
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

/-!
# Strongly Regular Coset Graphs and the Berlekamp–van Lint–Seidel Graph

This module develops the general strongly regular coset-graph theorem for linear codes of minimum
distance at least `5` and covering radius `2`, constructs the Berlekamp–van Lint–Seidel strongly
regular graph `SRG(243, 22, 1, 2)` and its complement `SRG(243, 220, 199, 200)` from the
`[11, 6, 5]_3` punctured ternary Golay code (`TauCeti.punctureAt TauCeti.TernaryGolay.code i`),
and records nontrivial positive and sharpness witnesses on binary repetition codes:

1. **Unique weight-`≤ 2` coset cancellation and strongly regular coset graphs**:
   `TauCeti.LinearCode.eq_of_sub_mem_of_hammingNorm_lt_hammingMinDist`,
   `TauCeti.LinearCode.cosetWeight_mk_eq_hammingNorm_of_two_mul_lt_hammingMinDist`,
   `TauCeti.LinearCode.single_sub_single_mem_iff`,
   `TauCeti.LinearCode.single_add_single_sub_mem_iff`,
   `TauCeti.LinearCode.natCard_mul_natCard_quotient`,
   `TauCeti.LinearCode.natCard_quotient_of_isPerfectCode`,
   `TauCeti.LinearCode.card_quotient_of_isPerfectCode_two`,
   `TauCeti.LinearCode.cosetGraph_isSRGWith_of_coveringRadius_two`, and
   `TauCeti.LinearCode.cosetGraph_isSRGWith_of_isPerfectCode_two`.
2. **The Berlekamp–van Lint–Seidel graph `SRG(243, 22, 1, 2)` and its complement**:
   `SimpleGraph.berlekampVanLintSeidelGraph`,
   `SimpleGraph.berlekampVanLintSeidelGraph_def`,
   `SimpleGraph.berlekampVanLintSeidelGraph_adj_iff`,
   `SimpleGraph.berlekampVanLintSeidelGraph_adj_iff_exists_single`,
   `SimpleGraph.natCard_berlekampVanLintSeidelGraph_verts`,
   `SimpleGraph.card_berlekampVanLintSeidelGraph_verts`,
   `SimpleGraph.berlekampVanLintSeidelGraph_connected`,
   `SimpleGraph.berlekampVanLintSeidelGraph_diam`,
   `SimpleGraph.berlekampVanLintSeidelGraph_isSRGWith`, and
   `SimpleGraph.berlekampVanLintSeidelGraph_compl_isSRGWith`.
3. **Nontrivial positive and sharpness witnesses**:
   the `2`-perfect binary `[5, 1, 5]_2` repetition code `repetitionCode (ZMod 2) (Fin 5)` whose
   coset graph (the folded $5$-cube / Clebsch graph) satisfies `IsSRGWith 16 5 0 2`, and the
   binary `[4, 1, 4]_2` repetition code `repetitionCode (ZMod 2) (Fin 4)` with `d = 4 < 5` and
   covering radius `2` whose coset graph on `8` vertices is not `IsSRGWith 8 4 0 2`.

## Main declarations

- `TauCeti.LinearCode.eq_of_sub_mem_of_hammingNorm_lt_hammingMinDist`,
  `TauCeti.LinearCode.cosetWeight_mk_eq_hammingNorm_of_two_mul_lt_hammingMinDist`,
  `TauCeti.LinearCode.single_sub_single_mem_iff`,
  `TauCeti.LinearCode.single_add_single_sub_mem_iff`,
  `TauCeti.LinearCode.natCard_mul_natCard_quotient`,
  `TauCeti.LinearCode.natCard_quotient_of_isPerfectCode`,
  `TauCeti.LinearCode.card_quotient_of_isPerfectCode_two`,
  `TauCeti.LinearCode.cosetGraph_isSRGWith_of_coveringRadius_two`,
  `TauCeti.LinearCode.cosetGraph_isSRGWith_of_isPerfectCode_two`
- `SimpleGraph.berlekampVanLintSeidelGraph`,
  `SimpleGraph.berlekampVanLintSeidelGraph_def`,
  `SimpleGraph.berlekampVanLintSeidelGraph_adj_iff`,
  `SimpleGraph.berlekampVanLintSeidelGraph_adj_iff_exists_single`,
  `SimpleGraph.natCard_berlekampVanLintSeidelGraph_verts`,
  `SimpleGraph.card_berlekampVanLintSeidelGraph_verts`,
  `SimpleGraph.berlekampVanLintSeidelGraph_connected`,
  `SimpleGraph.berlekampVanLintSeidelGraph_diam`,
  `SimpleGraph.berlekampVanLintSeidelGraph_isSRGWith`,
  `SimpleGraph.berlekampVanLintSeidelGraph_compl_isSRGWith`
- `InformationTheory.isPerfectCode_repetitionCode_fin_five_zmod_two`,
  `InformationTheory.coveringRadius_repetitionCode_fin_five_zmod_two`,
  `InformationTheory.cosetGraph_isSRGWith_repetitionCode_fin_five`,
  `InformationTheory.hammingMinDist_repetitionCode_fin_four_zmod_two`,
  `InformationTheory.coveringRadius_repetitionCode_fin_four_zmod_two`,
  `InformationTheory.card_quotient_repetitionCode_fin_four_zmod_two`,
  `InformationTheory.four_le_card_commonNeighbors_repetitionCode_fin_four`,
  `InformationTheory.not_cosetGraph_isSRGWith_repetitionCode_fin_four`

## References

* Tom Adamczewski, William F. Klostermeyer, *A Counterexample to an Eternal Domination
  Conjecture*, arXiv:2609.11500 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Matrix PaperLib.InformationTheory.Coding SimpleGraph TauCeti

/-! ### 1. Coset Cancellation, Quotient Cardinality, and Strongly Regular Coset Graphs -/

section CosetGraphSRG

namespace InformationTheory

private lemma hammingNorm_single_eq_one {A ι : Type*} [Zero A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] {i : ι} {a : A} (ha : a ≠ 0) :
    hammingNorm (Pi.single (M := fun _ ↦ A) i a) = 1 := by
  rw [hammingNorm, Finset.card_eq_one]
  refine ⟨i, Finset.ext fun j ↦ ?_⟩
  by_cases hij : j = i
  · subst hij; simp [ha]
  · simp [hij]

private lemma hammingNorm_single_le_one {A ι : Type*} [Zero A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] (i : ι) (a : A) :
    hammingNorm (Pi.single (M := fun _ ↦ A) i a) ≤ 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact (hammingNorm_single_eq_one ha).le

private lemma hammingNorm_single_add_single_eq_two {A ι : Type*} [AddCommMonoid A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] {i₁ i₂ : ι} (h12 : i₁ ≠ i₂) {a₁ a₂ : A}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    hammingNorm (Pi.single (M := fun _ ↦ A) i₁ a₁ + Pi.single (M := fun _ ↦ A) i₂ a₂) = 2 := by
  rw [hammingNorm, Finset.card_eq_two]
  refine ⟨i₁, i₂, h12, Finset.ext fun j ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Pi.add_apply]
  by_cases hj1 : j = i₁
  · subst hj1; simp [h12, ha₁]
  · by_cases hj2 : j = i₂
    · subst hj2; simp [hj1, ha₂]
    · simp [hj1, hj2]

private lemma exists_single_of_hammingNorm_eq_one {A ι : Type*} [Zero A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] {u : ι → A} (hu : hammingNorm u = 1) :
    ∃ (i : ι) (a : A), a ≠ 0 ∧ u = Pi.single (M := fun _ ↦ A) i a := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hu
  have hi_mem : i ∈ Finset.univ.filter fun k : ι ↦ u k ≠ 0 := by rw [hi]; simp
  have hua : u i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
  refine ⟨i, u i, hua, funext fun j ↦ ?_⟩
  by_cases hij : j = i
  · subst hij; simp
  · by_contra hne
    have hmem : j ∈ Finset.univ.filter fun k : ι ↦ u k ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simpa [hij] using hne⟩
    rw [hi, Finset.mem_singleton] at hmem
    exact hij hmem

private lemma exists_single_add_single_of_hammingNorm_eq_two {A ι : Type*} [AddCommMonoid A]
    [DecidableEq A] [Fintype ι] [DecidableEq ι] {u : ι → A} (hu : hammingNorm u = 2) :
    ∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ ∃ a₁ a₂ : A, a₁ ≠ 0 ∧ a₂ ≠ 0 ∧
      u = Pi.single (M := fun _ ↦ A) i₁ a₁ + Pi.single (M := fun _ ↦ A) i₂ a₂ := by
  obtain ⟨i₁, i₂, h12, hfilt⟩ := Finset.card_eq_two.mp hu
  have h1_mem : i₁ ∈ Finset.univ.filter fun k : ι ↦ u k ≠ 0 := by rw [hfilt]; simp
  have h2_mem : i₂ ∈ Finset.univ.filter fun k : ι ↦ u k ≠ 0 := by rw [hfilt]; simp
  refine ⟨i₁, i₂, h12, u i₁, u i₂, (Finset.mem_filter.mp h1_mem).2,
    (Finset.mem_filter.mp h2_mem).2, funext fun j ↦ ?_⟩
  by_cases hj1 : j = i₁
  · subst hj1; simp [h12]
  · by_cases hj2 : j = i₂
    · subst hj2; simp [hj1]
    · by_contra hne
      have hmem : j ∈ Finset.univ.filter fun k : ι ↦ u k ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simpa [hj1, hj2] using hne⟩
      rw [hfilt, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> contradiction

private lemma single_add_single_eq_single_add_single_iff {A ι : Type*} [AddCommMonoid A]
    [DecidableEq ι] {i₁ i₂ j₁ j₂ : ι} (h12 : i₁ ≠ i₂) {a₁ a₂ b₁ b₂ : A}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    Pi.single (M := fun _ ↦ A) i₁ a₁ + Pi.single (M := fun _ ↦ A) i₂ a₂ =
        Pi.single (M := fun _ ↦ A) j₁ b₁ + Pi.single (M := fun _ ↦ A) j₂ b₂ ↔
      (j₁ = i₁ ∧ j₂ = i₂ ∧ b₁ = a₁ ∧ b₂ = a₂) ∨
        (j₁ = i₂ ∧ j₂ = i₁ ∧ b₁ = a₂ ∧ b₂ = a₁) := by
  constructor
  · intro heq
    have hv1 := congrFun heq i₁
    have hv2 := congrFun heq i₂
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h12,
      Pi.single_eq_of_ne h12.symm, add_zero, zero_add] at hv1 hv2
    have hi1 : i₁ = j₁ ∨ i₁ = j₂ := by
      by_contra hnot
      push Not at hnot
      simp only [Pi.single_eq_of_ne hnot.1, Pi.single_eq_of_ne hnot.2, add_zero] at hv1
      exact ha₁ hv1
    have hi2 : i₂ = j₁ ∨ i₂ = j₂ := by
      by_contra hnot
      push Not at hnot
      simp only [Pi.single_eq_of_ne hnot.1, Pi.single_eq_of_ne hnot.2, add_zero] at hv2
      exact ha₂ hv2
    rcases hi1 with rfl | rfl <;> rcases hi2 with h | h
    · exact (h12 h.symm).elim
    · subst h
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h12.symm,
        add_zero, zero_add] at hv1 hv2
      exact Or.inl ⟨rfl, rfl, hv1.symm, hv2.symm⟩
    · subst h
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h12.symm,
        add_zero, zero_add] at hv1 hv2
      exact Or.inr ⟨rfl, rfl, hv2.symm, hv1.symm⟩
    · exact (h12 h.symm).elim
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

private lemma single_eq_single_iff {A ι : Type*} [Zero A] [DecidableEq ι]
    {i j : ι} {a b : A} (ha : a ≠ 0) :
    Pi.single (M := fun _ ↦ A) i a = Pi.single (M := fun _ ↦ A) j b ↔ i = j ∧ a = b := by
  constructor
  · intro h
    have hi : j = i := by
      by_contra hne
      have hv := congrFun h i
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at hv
      exact ha hv
    subst hi
    have hv := congrFun h j
    simp only [Pi.single_eq_same] at hv
    exact ⟨rfl, hv⟩
  · rintro ⟨rfl, rfl⟩; rfl

end InformationTheory

namespace TauCeti.LinearCode

open InformationTheory


/-- **Unique coset difference below minimum distance**: if `x - y ∈ C` and
`hammingNorm (x - y) < (C : Set (ι → F)).hammingMinDist`, then `x = y`. -/
theorem eq_of_sub_mem_of_hammingNorm_lt_hammingMinDist
    {F ι : Type*} [Ring F] [DecidableEq F] [Fintype ι] {C : LinearCode F ι}
    {x y : ι → F} (hxy : x - y ∈ C)
    (hnorm : hammingNorm (x - y) < (C : Set (ι → F)).hammingMinDist) : x = y := by
  by_contra hne
  have hle := Set.hammingMinDist_le_hammingNorm C.zero_mem hxy (sub_ne_zero.mpr hne)
  omega

/-- Every word `e` satisfying `2 * hammingNorm e < (C : Set (ι → F)).hammingMinDist` is a coset
leader, so its coset weight equals `hammingNorm e`. -/
theorem cosetWeight_mk_eq_hammingNorm_of_two_mul_lt_hammingMinDist
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] {C : LinearCode F ι}
    {e : ι → F} (h : 2 * hammingNorm e < (C : Set (ι → F)).hammingMinDist) :
    C.cosetWeight (Submodule.Quotient.mk e) = hammingNorm e :=
  (isCosetLeader_iff_cosetWeight.mp
    (isCosetLeader_of_hammingNorm_le (t := hammingNorm e) (by omega) le_rfl)).symm

/-- **Weight-`1` coset uniqueness**: when `3 ≤ (C : Set (ι → F)).hammingMinDist` and `a ≠ 0`, two
unit words `Pi.single i a` and `Pi.single j b` lie in the same coset of `C` if and only if
`i = j ∧ a = b`. -/
theorem single_sub_single_mem_iff {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] {C : LinearCode F ι}
    (hd : 3 ≤ (C : Set (ι → F)).hammingMinDist)
    {i j : ι} {a b : F} (ha : a ≠ 0) :
    Pi.single (M := fun _ ↦ F) i a - Pi.single (M := fun _ ↦ F) j b ∈ C ↔
      i = j ∧ a = b := by
  constructor
  · intro hmem
    have hnorm : hammingNorm
        (Pi.single (M := fun _ ↦ F) i a - Pi.single (M := fun _ ↦ F) j b) <
        (C : Set (ι → F)).hammingMinDist := by
      have hsub : hammingNorm
          (Pi.single (M := fun _ ↦ F) i a - Pi.single (M := fun _ ↦ F) j b) ≤
          hammingNorm (Pi.single (M := fun _ ↦ F) i a) +
            hammingNorm (Pi.single (M := fun _ ↦ F) j b) := by
        simpa [sub_eq_add_neg, hammingNorm_neg] using
          hammingNorm_add_le (Pi.single (M := fun _ ↦ F) i a)
            (-(Pi.single (M := fun _ ↦ F) j b))
      have h1 := hammingNorm_single_le_one (A := F) i a
      have h2 := hammingNorm_single_le_one (A := F) j b
      omega
    exact (single_eq_single_iff ha).mp
      (eq_of_sub_mem_of_hammingNorm_lt_hammingMinDist hmem hnorm)
  · rintro ⟨rfl, rfl⟩
    rw [sub_self]
    exact C.zero_mem

/-- **Weight-`2` coset sum cancellation**: when `5 ≤ (C : Set (ι → F)).hammingMinDist`,
`i₁ ≠ i₂`, `a₁ ≠ 0`, and `a₂ ≠ 0`, a weight-`2` sum `Pi.single i₁ a₁ + Pi.single i₂ a₂` is
congruent modulo `C` to `Pi.single j₁ b₁ + Pi.single j₂ b₂` if and only if the two summands match
up to order. -/
theorem single_add_single_sub_mem_iff {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] {C : LinearCode F ι}
    (hd : 5 ≤ (C : Set (ι → F)).hammingMinDist)
    {i₁ i₂ j₁ j₂ : ι} (h12 : i₁ ≠ i₂) {a₁ a₂ b₁ b₂ : F} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    (Pi.single (M := fun _ ↦ F) i₁ a₁ + Pi.single (M := fun _ ↦ F) i₂ a₂) -
        (Pi.single (M := fun _ ↦ F) j₁ b₁ + Pi.single (M := fun _ ↦ F) j₂ b₂) ∈ C ↔
      (j₁ = i₁ ∧ j₂ = i₂ ∧ b₁ = a₁ ∧ b₂ = a₂) ∨
        (j₁ = i₂ ∧ j₂ = i₁ ∧ b₁ = a₂ ∧ b₂ = a₁) := by
  constructor
  · intro hmem
    have hnorm : hammingNorm
        ((Pi.single (M := fun _ ↦ F) i₁ a₁ + Pi.single (M := fun _ ↦ F) i₂ a₂) -
          (Pi.single (M := fun _ ↦ F) j₁ b₁ + Pi.single (M := fun _ ↦ F) j₂ b₂)) <
        (C : Set (ι → F)).hammingMinDist := by
      have hle : hammingNorm
          ((Pi.single (M := fun _ ↦ F) i₁ a₁ + Pi.single (M := fun _ ↦ F) i₂ a₂) -
            (Pi.single (M := fun _ ↦ F) j₁ b₁ + Pi.single (M := fun _ ↦ F) j₂ b₂)) ≤
          hammingNorm (Pi.single (M := fun _ ↦ F) i₁ a₁ + Pi.single (M := fun _ ↦ F) i₂ a₂) +
            hammingNorm
              (Pi.single (M := fun _ ↦ F) j₁ b₁ + Pi.single (M := fun _ ↦ F) j₂ b₂) := by
        simpa [sub_eq_add_neg] using
          (hammingNorm_add_le
            (Pi.single (M := fun _ ↦ F) i₁ a₁ + Pi.single (M := fun _ ↦ F) i₂ a₂)
            (-(Pi.single (M := fun _ ↦ F) j₁ b₁ + Pi.single (M := fun _ ↦ F) j₂ b₂))).trans
            (by rw [hammingNorm_neg])
      have hleft : hammingNorm
          (Pi.single (M := fun _ ↦ F) i₁ a₁ + Pi.single (M := fun _ ↦ F) i₂ a₂) ≤ 2 :=
        (hammingNorm_add_le _ _).trans
          (Nat.add_le_add (hammingNorm_single_le_one _ _) (hammingNorm_single_le_one _ _))
      have hright : hammingNorm
          (Pi.single (M := fun _ ↦ F) j₁ b₁ + Pi.single (M := fun _ ↦ F) j₂ b₂) ≤ 2 :=
        (hammingNorm_add_le _ _).trans
          (Nat.add_le_add (hammingNorm_single_le_one _ _) (hammingNorm_single_le_one _ _))
      omega
    exact (single_add_single_eq_single_add_single_iff h12 ha₁ ha₂).mp
      (eq_of_sub_mem_of_hammingNorm_lt_hammingMinDist hmem hnorm)
  · intro hcases
    rw [sub_eq_zero.mpr ((single_add_single_eq_single_add_single_iff h12 ha₁ ha₂).mpr hcases)]
    exact C.zero_mem

/-- Product formula `Nat.card C * Nat.card ((ι → F) ⧸ C) = |F| ^ |ι|` for any linear code over a
finite field `F`. -/
theorem natCard_mul_natCard_quotient {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) :
    Nat.card C * Nat.card ((ι → F) ⧸ C) = Fintype.card F ^ Fintype.card ι := by
  have hfin : Module.finrank F ((ι → F) ⧸ C) + Module.finrank F C = Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_quotient_add_finrank C
  rw [Module.natCard_eq_pow_finrank (K := F) (V := C),
    Module.natCard_eq_pow_finrank (K := F) (V := (ι → F) ⧸ C),
    Nat.card_eq_fintype_card, ← pow_add, add_comm, hfin]

/-- For any `t`-perfect linear code `C ≤ ι → F`, the number of cosets equals the Hamming ball
volume `hammingBallVolume (Fintype.card F) (Fintype.card ι) t`. -/
theorem natCard_quotient_of_isPerfectCode {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} {t : ℕ} (hperf : IsPerfectCode (C : Set (ι → F)) t) :
    Nat.card ((ι → F) ⧸ C) = hammingBallVolume (Fintype.card F) (Fintype.card ι) t := by
  have hmul : Nat.card C * hammingBallVolume (Fintype.card F) (Fintype.card ι) t =
      Fintype.card F ^ Fintype.card ι := by
    simpa [SetLike.coe_sort_coe] using
      (isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq.mp hperf).2
  have hprod := natCard_mul_natCard_quotient C
  have hpos : 0 < Nat.card C := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
    exact pow_pos Fintype.card_pos _
  exact Nat.eq_of_mul_eq_mul_left hpos (hprod.trans hmul.symm)

/-- For any `2`-perfect linear code `C ≤ ι → F`, the coset count equals
`hammingBallVolume (Fintype.card F) (Fintype.card ι) 2`. -/
theorem card_quotient_of_isPerfectCode_two {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} [Fintype ((ι → F) ⧸ C)]
    (hperf : IsPerfectCode (C : Set (ι → F)) 2) :
    Fintype.card ((ι → F) ⧸ C) = hammingBallVolume (Fintype.card F) (Fintype.card ι) 2 := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_quotient_of_isPerfectCode hperf

private lemma cosetWeight_neg {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) (D : (ι → F) ⧸ C) :
    C.cosetWeight (-D) = C.cosetWeight D := by
  have h := LinearCode.cosetGraph_dist_eq_cosetWeight_sub C 0 D
  have h' := LinearCode.cosetGraph_dist_eq_cosetWeight_sub C D 0
  rw [SimpleGraph.dist_comm] at h
  rw [zero_sub] at h
  rw [sub_zero] at h'
  exact h.symm.trans h'

private lemma card_commonNeighbors_cosetGraph_of_adj {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (C : LinearCode F ι) [Fintype ((ι → F) ⧸ C)]
    [DecidableRel (LinearCode.cosetGraph C).Adj]
    (hd : 5 ≤ (C : Set (ι → F)).hammingMinDist)
    {i₀ : ι} {a₀ : F} (ha₀ : a₀ ≠ 0) :
    Fintype.card ((LinearCode.cosetGraph C).commonNeighbors 0
      (Submodule.Quotient.mk (Pi.single i₀ a₀))) = Fintype.card F - 2 := by
  let f : {a : F // a ≠ 0 ∧ a ≠ a₀} →
      (LinearCode.cosetGraph C).commonNeighbors 0 (Submodule.Quotient.mk (Pi.single i₀ a₀)) :=
    fun ⟨a, ha0, ha⟩ ↦ ⟨Submodule.Quotient.mk (Pi.single i₀ a), by
      rw [SimpleGraph.mem_commonNeighbors, LinearCode.cosetGraph_adj_iff,
        LinearCode.cosetGraph_adj_iff, zero_sub, cosetWeight_neg,
        ← Submodule.Quotient.mk_sub,
        cosetWeight_mk_eq_hammingNorm_of_two_mul_lt_hammingMinDist
          (by rw [hammingNorm_single_eq_one ha0]; omega)]
      refine ⟨hammingNorm_single_eq_one ha0, ?_⟩
      have hdiff : Pi.single (M := fun _ ↦ F) i₀ a₀ - Pi.single (M := fun _ ↦ F) i₀ a =
          Pi.single (M := fun _ ↦ F) i₀ (a₀ - a) := by
        ext j; by_cases hj : j = i₀ <;> simp [hj]
      rw [hdiff, cosetWeight_mk_eq_hammingNorm_of_two_mul_lt_hammingMinDist
        (by rw [hammingNorm_single_eq_one (sub_ne_zero.mpr ha.symm)]; omega)]
      exact hammingNorm_single_eq_one (sub_ne_zero.mpr ha.symm)⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨a₁, ha1, _⟩ ⟨a₂, _, _⟩ h ↦ ?_, fun ⟨E, hE⟩ ↦ ?_⟩
    · have hmk : (Submodule.Quotient.mk (Pi.single (M := fun _ ↦ F) i₀ a₁) : (ι → F) ⧸ C) =
          Submodule.Quotient.mk (Pi.single i₀ a₂) := congrArg Subtype.val h
      have hmem := (Submodule.Quotient.eq C).mp hmk
      exact Subtype.ext ((single_sub_single_mem_iff (by omega) ha1).mp hmem).2
    · have hadj0 : C.cosetWeight E = 1 := by
        rw [SimpleGraph.mem_commonNeighbors] at hE
        have h0 := hE.1
        rw [LinearCode.cosetGraph_adj_iff, zero_sub, cosetWeight_neg] at h0
        exact h0
      obtain ⟨w, hw_mk, hw_leader⟩ := C.exists_isCosetLeader_mk_eq E
      have hw_norm : hammingNorm w = 1 := by
        rw [isCosetLeader_iff_cosetWeight.mp hw_leader, hw_mk, hadj0]
      obtain ⟨i, a, ha0, hw_eq⟩ := exists_single_of_hammingNorm_eq_one hw_norm
      rw [SimpleGraph.mem_commonNeighbors] at hE
      have hadjD := hE.2
      rw [LinearCode.cosetGraph_adj_iff, ← hw_mk, hw_eq, ← Submodule.Quotient.mk_sub] at hadjD
      have hle : 2 * hammingNorm
          (Pi.single (M := fun _ ↦ F) i₀ a₀ - Pi.single (M := fun _ ↦ F) i a) <
          (C : Set (ι → F)).hammingMinDist := by
        have htri : hammingNorm
            (Pi.single (M := fun _ ↦ F) i₀ a₀ - Pi.single (M := fun _ ↦ F) i a) ≤
            hammingNorm (Pi.single (M := fun _ ↦ F) i₀ a₀) +
              hammingNorm (Pi.single (M := fun _ ↦ F) i a) := by
          simpa [sub_eq_add_neg, hammingNorm_neg] using
            hammingNorm_add_le (Pi.single (M := fun _ ↦ F) i₀ a₀)
              (-(Pi.single (M := fun _ ↦ F) i a))
        rw [hammingNorm_single_eq_one ha₀, hammingNorm_single_eq_one ha0] at htri
        omega
      have hD_norm : hammingNorm
          (Pi.single (M := fun _ ↦ F) i₀ a₀ - Pi.single (M := fun _ ↦ F) i a) = 1 := by
        rw [← cosetWeight_mk_eq_hammingNorm_of_two_mul_lt_hammingMinDist hle, hadjD]
      have hi : i = i₀ := by
        by_contra hne
        have hadd : Pi.single (M := fun _ ↦ F) i₀ a₀ - Pi.single (M := fun _ ↦ F) i a =
            Pi.single (M := fun _ ↦ F) i₀ a₀ + Pi.single (M := fun _ ↦ F) i (-a) := by
          rw [sub_eq_add_neg, Pi.single_neg]
        have h2 : hammingNorm
            (Pi.single (M := fun _ ↦ F) i₀ a₀ - Pi.single (M := fun _ ↦ F) i a) = 2 := by
          rw [hadd, hammingNorm_single_add_single_eq_two (Ne.symm hne) ha₀ (neg_ne_zero.mpr ha0)]
        omega
      have ha_ne : a ≠ a₀ := by
        intro ha_eq
        rw [ha_eq, hi, sub_self, hammingNorm_zero] at hD_norm
        omega
      refine ⟨⟨a, ha0, ha_ne⟩, Subtype.ext ?_⟩
      dsimp only [f]
      rw [← hi, ← hw_eq, hw_mk]
  rw [← Fintype.card_of_bijective hbij]
  have hset : {a : F // a ≠ 0 ∧ a ≠ a₀} ≃ ↥((Finset.univ.erase (0 : F)).erase a₀) :=
    { toFun := fun ⟨a, ha0, ha⟩ ↦
        ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩⟩⟩
      invFun := fun ⟨a, ha⟩ ↦
        ⟨a, (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1, (Finset.mem_erase.mp ha).1⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr hset, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha₀, Finset.mem_univ a₀⟩),
    Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, Nat.sub_sub]

private lemma card_commonNeighbors_cosetGraph_of_not_adj {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] (C : LinearCode F ι) [Fintype ((ι → F) ⧸ C)]
    [DecidableRel (LinearCode.cosetGraph C).Adj]
    (hd : 5 ≤ (C : Set (ι → F)).hammingMinDist)
    (hρ : coveringRadius (C : Set (ι → F)) = 2)
    {D : (ι → F) ⧸ C} (hD_ne0 : D ≠ 0) (hD_not_adj : ¬ (LinearCode.cosetGraph C).Adj 0 D) :
    Fintype.card ((LinearCode.cosetGraph C).commonNeighbors 0 D) = 2 := by
  classical
  have hcw_le2 : C.cosetWeight D ≤ 2 := by
    rw [← hρ, coveringRadius_eq_sSup_cosetWeight]
    exact le_csSup ⟨Fintype.card ι, by
      rintro _ ⟨E, rfl⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective C E
      rw [LinearCode.cosetWeight_mk_eq_hammingDistInf]
      exact hammingDistInf_le_card x _⟩ ⟨D, rfl⟩
  obtain ⟨e, he_mk, he_leader⟩ := C.exists_isCosetLeader_mk_eq D
  have hcw_ne0 : C.cosetWeight D ≠ 0 := by
    intro h0
    have he0 : hammingNorm e = 0 := by
      rw [LinearCode.isCosetLeader_iff_cosetWeight.mp he_leader, he_mk, h0]
    rw [hammingNorm_eq_zero] at he0
    apply hD_ne0
    rw [← he_mk, he0, Submodule.Quotient.mk_zero]
  have hcw_ne1 : C.cosetWeight D ≠ 1 := by
    intro h1
    apply hD_not_adj
    rw [LinearCode.cosetGraph_adj_iff, zero_sub, LinearCode.cosetWeight_neg, h1]
  have hcw_eq2 : C.cosetWeight D = 2 := by omega
  have he_norm : hammingNorm e = 2 := by
    rw [LinearCode.isCosetLeader_iff_cosetWeight.mp he_leader, he_mk, hcw_eq2]
  obtain ⟨i₁, i₂, h12, a₁, a₂, ha₁, ha₂, he_eq⟩ :=
    exists_single_add_single_of_hammingNorm_eq_two he_norm
  let E₁ : (ι → F) ⧸ C := Submodule.Quotient.mk (Pi.single i₁ a₁)
  let E₂ : (ι → F) ⧸ C := Submodule.Quotient.mk (Pi.single i₂ a₂)
  have hE12_ne : E₁ ≠ E₂ := by
    intro h
    have hmem : Pi.single (M := fun _ ↦ F) i₁ a₁ - Pi.single (M := fun _ ↦ F) i₂ a₂ ∈ C :=
      (Submodule.Quotient.eq C).mp h
    exact h12 ((LinearCode.single_sub_single_mem_iff (by omega) ha₁).mp hmem).1
  have hcommon_eq : (LinearCode.cosetGraph C).commonNeighbors 0 D = ({E₁, E₂} : Set _) := by
    ext E
    simp only [SimpleGraph.mem_commonNeighbors, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0E, hDE⟩
      rw [LinearCode.cosetGraph_adj_iff, zero_sub, LinearCode.cosetWeight_neg] at h0E
      rw [LinearCode.cosetGraph_adj_iff] at hDE
      obtain ⟨u₁, hu₁_mk, hu₁_leader⟩ := C.exists_isCosetLeader_mk_eq E
      have hu₁_norm : hammingNorm u₁ = 1 := by
        rw [LinearCode.isCosetLeader_iff_cosetWeight.mp hu₁_leader, hu₁_mk, h0E]
      obtain ⟨j, b, hb, hu₁_eq⟩ := exists_single_of_hammingNorm_eq_one hu₁_norm
      obtain ⟨u₂, hu₂_mk, hu₂_leader⟩ := C.exists_isCosetLeader_mk_eq (D - E)
      have hu₂_norm : hammingNorm u₂ = 1 := by
        rw [LinearCode.isCosetLeader_iff_cosetWeight.mp hu₂_leader, hu₂_mk, hDE]
      obtain ⟨k, c, hc, hu₂_eq⟩ := exists_single_of_hammingNorm_eq_one hu₂_norm
      have hsum_mk : (Submodule.Quotient.mk
          (Pi.single (M := fun _ ↦ F) i₁ a₁ + Pi.single (M := fun _ ↦ F) i₂ a₂) :
          (ι → F) ⧸ C) =
          Submodule.Quotient.mk (Pi.single j b + Pi.single k c) := by
        rw [← he_eq, he_mk, Submodule.Quotient.mk_add, ← hu₁_eq, ← hu₂_eq, hu₁_mk, hu₂_mk,
          add_sub_cancel]
      have hmem := (Submodule.Quotient.eq C).mp hsum_mk
      rcases (LinearCode.single_add_single_sub_mem_iff hd h12 ha₁ ha₂).mp hmem with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inl (by rw [← hu₁_mk, hu₁_eq])
      · exact Or.inr (by rw [← hu₁_mk, hu₁_eq])
    · rintro (rfl | rfl)
      · refine ⟨?_, ?_⟩
        · rw [LinearCode.cosetGraph_adj_iff, zero_sub, LinearCode.cosetWeight_neg,
            LinearCode.cosetWeight_mk_eq_hammingNorm_of_two_mul_lt_hammingMinDist
              (by rw [hammingNorm_single_eq_one ha₁]; omega)]
          exact hammingNorm_single_eq_one ha₁
        · rw [LinearCode.cosetGraph_adj_iff, ← he_mk, he_eq, ← Submodule.Quotient.mk_sub,
            add_sub_cancel_left,
            LinearCode.cosetWeight_mk_eq_hammingNorm_of_two_mul_lt_hammingMinDist
              (by rw [hammingNorm_single_eq_one ha₂]; omega)]
          exact hammingNorm_single_eq_one ha₂
      · refine ⟨?_, ?_⟩
        · rw [LinearCode.cosetGraph_adj_iff, zero_sub, LinearCode.cosetWeight_neg,
            LinearCode.cosetWeight_mk_eq_hammingNorm_of_two_mul_lt_hammingMinDist
              (by rw [hammingNorm_single_eq_one ha₂]; omega)]
          exact hammingNorm_single_eq_one ha₂
        · rw [LinearCode.cosetGraph_adj_iff, ← he_mk, he_eq, ← Submodule.Quotient.mk_sub,
            add_sub_cancel_right,
            LinearCode.cosetWeight_mk_eq_hammingNorm_of_two_mul_lt_hammingMinDist
              (by rw [hammingNorm_single_eq_one ha₁]; omega)]
          exact hammingNorm_single_eq_one ha₁
  rw [← Set.toFinset_card]
  have hfinset : ((LinearCode.cosetGraph C).commonNeighbors 0 D).toFinset = {E₁, E₂} := by
    ext E; simp [hcommon_eq]
  rw [hfinset, Finset.card_pair hE12_ne]

/-- **Strongly regular coset graphs**: if a linear code `C ≤ ι → F` over a finite field `F` has
minimum distance at least `5` and covering radius `2`, then its coset graph
`LinearCode.cosetGraph C` is strongly regular with parameters
`(|(ι → F) ⧸ C|, |ι| * (|F| - 1), |F| - 2, 2)`. -/
theorem cosetGraph_isSRGWith_of_coveringRadius_two
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) [Fintype ((ι → F) ⧸ C)]
    [DecidableRel (LinearCode.cosetGraph C).Adj]
    (hd : 5 ≤ (C : Set (ι → F)).hammingMinDist)
    (hρ : coveringRadius (C : Set (ι → F)) = 2) :
    (LinearCode.cosetGraph C).IsSRGWith (Fintype.card ((ι → F) ⧸ C))
      (Fintype.card ι * (Fintype.card F - 1)) (Fintype.card F - 2) 2 := by
  classical
  have hdeg0 : (LinearCode.cosetGraph C).degree 0 = Fintype.card ι * (Fintype.card F - 1) := by
    let f : ι × {a : F // a ≠ 0} → (LinearCode.cosetGraph C).neighborSet 0 :=
      fun ⟨i, ⟨a, ha⟩⟩ ↦ ⟨Submodule.Quotient.mk (Pi.single i a), by
        rw [SimpleGraph.mem_neighborSet, LinearCode.cosetGraph_adj_iff, zero_sub,
          cosetWeight_neg, cosetWeight_mk_eq_hammingNorm_of_two_mul_lt_hammingMinDist
            (by rw [hammingNorm_single_eq_one ha]; omega)]
        exact hammingNorm_single_eq_one ha⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun ⟨i₁, ⟨a₁, ha1⟩⟩ ⟨i₂, ⟨a₂, _⟩⟩ h ↦ ?_, fun ⟨E, hE⟩ ↦ ?_⟩
      · have hmk : (Submodule.Quotient.mk (Pi.single (M := fun _ ↦ F) i₁ a₁) : (ι → F) ⧸ C) =
            Submodule.Quotient.mk (Pi.single i₂ a₂) := congrArg Subtype.val h
        have hmem := (Submodule.Quotient.eq C).mp hmk
        obtain ⟨hi, ha_eq⟩ := (single_sub_single_mem_iff (by omega) ha1).mp hmem
        subst hi; subst ha_eq; rfl
      · have hadj0 : C.cosetWeight E = 1 := by
          rw [SimpleGraph.mem_neighborSet, LinearCode.cosetGraph_adj_iff, zero_sub,
            cosetWeight_neg] at hE
          exact hE
        obtain ⟨w, hw_mk, hw_leader⟩ := C.exists_isCosetLeader_mk_eq E
        have hw_norm : hammingNorm w = 1 := by
          rw [isCosetLeader_iff_cosetWeight.mp hw_leader, hw_mk, hadj0]
        obtain ⟨i, a, ha0, hw_eq⟩ := exists_single_of_hammingNorm_eq_one hw_norm
        refine ⟨⟨i, ⟨a, ha0⟩⟩, Subtype.ext ?_⟩
        dsimp only [f]
        rw [← hw_eq, hw_mk]
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_of_bijective hbij,
      Fintype.card_prod]
    congr 1
    have hne0 : {a : F // a ≠ 0} ≃ ↥(Finset.univ.erase (0 : F)) :=
      { toFun := fun ⟨a, ha⟩ ↦ ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩⟩
        invFun := fun ⟨a, ha⟩ ↦ ⟨a, (Finset.mem_erase.mp ha).1⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr hne0, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
  have hreg : (LinearCode.cosetGraph C).IsRegularOfDegree
      (Fintype.card ι * (Fintype.card F - 1)) := fun D ↦ by
    let φ := LinearCode.cosetGraphIsoOfAdd C (-D)
    have hdeg_eq : (LinearCode.cosetGraph C).degree D = (LinearCode.cosetGraph C).degree 0 := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      refine Fintype.card_congr (Equiv.subtypeEquiv φ.toEquiv fun E ↦ ?_)
      have h0 : φ D = 0 := add_neg_cancel D
      simp only [SimpleGraph.mem_neighborSet, RelIso.coe_fn_toEquiv]
      rw [← h0, φ.map_rel_iff]
    rw [hdeg_eq, hdeg0]
  have hcard_trans : ∀ u v : (ι → F) ⧸ C,
      Fintype.card ((LinearCode.cosetGraph C).commonNeighbors u v) =
        Fintype.card ((LinearCode.cosetGraph C).commonNeighbors 0 (v - u)) := fun u v ↦ by
    let φ := LinearCode.cosetGraphIsoOfAdd C (-u)
    refine Fintype.card_congr (Equiv.subtypeEquiv φ.toEquiv fun E ↦ ?_)
    have hu0 : φ u = 0 := add_neg_cancel u
    have hv0 : φ v = v - u := (sub_eq_add_neg v u).symm
    simp only [SimpleGraph.mem_commonNeighbors, RelIso.coe_fn_toEquiv]
    rw [← hu0, ← hv0, φ.map_rel_iff, φ.map_rel_iff]
  refine ⟨rfl, hreg, fun u v huv ↦ ?_, fun u v hne hnadj ↦ ?_⟩
  · rw [hcard_trans u v]
    have hadj0 : (LinearCode.cosetGraph C).Adj 0 (v - u) := by
      rw [LinearCode.cosetGraph_adj_iff, zero_sub, cosetWeight_neg]
      rw [LinearCode.cosetGraph_adj_iff] at huv
      have hsymm : C.cosetWeight (v - u) = C.cosetWeight (u - v) := by
        rw [← neg_sub u v, cosetWeight_neg]
      exact hsymm.trans huv
    rw [LinearCode.cosetGraph_adj_iff, zero_sub, cosetWeight_neg] at hadj0
    obtain ⟨w, hw_mk, hw_leader⟩ := C.exists_isCosetLeader_mk_eq (v - u)
    have hw_norm : hammingNorm w = 1 := by
      rw [isCosetLeader_iff_cosetWeight.mp hw_leader, hw_mk, hadj0]
    obtain ⟨i₀, a₀, ha₀, hw_eq⟩ := exists_single_of_hammingNorm_eq_one hw_norm
    rw [← hw_mk, hw_eq]
    exact card_commonNeighbors_cosetGraph_of_adj C hd ha₀
  · rw [hcard_trans u v]
    have hD_ne0 : v - u ≠ 0 := sub_ne_zero.mpr hne.symm
    have hD_not_adj : ¬ (LinearCode.cosetGraph C).Adj 0 (v - u) := fun h ↦ by
      rw [LinearCode.cosetGraph_adj_iff, zero_sub, cosetWeight_neg] at h
      apply hnadj
      rw [LinearCode.cosetGraph_adj_iff]
      have hsymm : C.cosetWeight (u - v) = C.cosetWeight (v - u) := by
        rw [← neg_sub v u, cosetWeight_neg]
      exact hsymm.trans h
    exact card_commonNeighbors_cosetGraph_of_not_adj C hd hρ hD_ne0 hD_not_adj

/-- **Coset graph of a `2`-perfect linear code**: every nontrivial `2`-perfect linear code
`C ≤ ι → F` of length `2 < |ι|` has a strongly regular coset graph with parameters
`(V_{|F|}(|ι|, 2), |ι| * (|F| - 1), |F| - 2, 2)`. -/
theorem cosetGraph_isSRGWith_of_isPerfectCode_two
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) [Fintype ((ι → F) ⧸ C)]
    [DecidableRel (LinearCode.cosetGraph C).Adj]
    (hC : (C : Set (ι → F)).Nontrivial) (ht : 2 < Fintype.card ι)
    (hperf : IsPerfectCode (C : Set (ι → F)) 2) :
    (LinearCode.cosetGraph C).IsSRGWith
      (hammingBallVolume (Fintype.card F) (Fintype.card ι) 2)
      (Fintype.card ι * (Fintype.card F - 1)) (Fintype.card F - 2) 2 := by
  have hcard := card_quotient_of_isPerfectCode_two hperf
  have hd : 5 ≤ (C : Set (ι → F)).hammingMinDist := by
    rw [hperf.hammingMinDist_eq hC ht]
  have hρ : coveringRadius (C : Set (ι → F)) = 2 := hperf.coveringRadius_eq hC ht
  rw [← hcard]
  exact cosetGraph_isSRGWith_of_coveringRadius_two C hd hρ

end TauCeti.LinearCode

end CosetGraphSRG

/-! ### 2. The Berlekamp–van Lint–Seidel Graph `SRG(243, 22, 1, 2)` -/

namespace SimpleGraph

/-- **The Berlekamp–van Lint–Seidel graph**: the coset graph `LinearCode.cosetGraph` of the
`[11, 6, 5]_3` punctured ternary Golay code `TauCeti.punctureAt TernaryGolay.code i` on `243`
cosets in `𝔽₃¹¹ / G₁₁`. -/
noncomputable def berlekampVanLintSeidelGraph (i : Fin 12) :
    SimpleGraph ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i) :=
  LinearCode.cosetGraph (punctureAt TernaryGolay.code i)

/-- Definitional expansion of `SimpleGraph.berlekampVanLintSeidelGraph`. -/
theorem berlekampVanLintSeidelGraph_def (i : Fin 12) :
    berlekampVanLintSeidelGraph i = LinearCode.cosetGraph (punctureAt TernaryGolay.code i) := rfl

/-- Adjacency in `berlekampVanLintSeidelGraph i` via coset weight `1`. -/
@[simp]
theorem berlekampVanLintSeidelGraph_adj_iff (i : Fin 12)
    (D₁ D₂ : (({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i) :
    (berlekampVanLintSeidelGraph i).Adj D₁ D₂ ↔
      (punctureAt TernaryGolay.code i).cosetWeight (D₁ - D₂) = 1 := by
  rw [berlekampVanLintSeidelGraph_def, LinearCode.cosetGraph_adj_iff]

/-- Adjacency in `berlekampVanLintSeidelGraph i` in terms of a weight-`1` difference
`Pi.single j a` (`a ≠ 0`). -/
theorem berlekampVanLintSeidelGraph_adj_iff_exists_single (i : Fin 12)
    (D₁ D₂ : (({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i) :
    (berlekampVanLintSeidelGraph i).Adj D₁ D₂ ↔
      ∃ (j : ({i}ᶜ : Set (Fin 12))) (a : ZMod 3),
        a ≠ 0 ∧ D₁ - D₂ = Submodule.Quotient.mk (Pi.single (M := fun _ ↦ ZMod 3) j a) := by
  rw [berlekampVanLintSeidelGraph_adj_iff]
  constructor
  · intro h
    obtain ⟨w, hw_mk, hw_leader⟩ :=
      (punctureAt TernaryGolay.code i).exists_isCosetLeader_mk_eq (D₁ - D₂)
    have hw_norm : hammingNorm w = 1 := by
      rw [LinearCode.isCosetLeader_iff_cosetWeight.mp hw_leader, hw_mk, h]
    obtain ⟨j, a, ha, hw_eq⟩ := InformationTheory.exists_single_of_hammingNorm_eq_one hw_norm
    exact ⟨j, a, ha, by rw [← hw_mk, hw_eq]⟩
  · rintro ⟨j, a, ha, hdiff⟩
    rw [hdiff, LinearCode.cosetWeight_mk_eq_hammingNorm_of_two_mul_lt_hammingMinDist
      (by
        rw [InformationTheory.hammingNorm_single_eq_one ha,
          TernaryGolay.hammingMinDist_punctureAt_code]
        omega)]
    exact InformationTheory.hammingNorm_single_eq_one ha

/-- The vertex set of `berlekampVanLintSeidelGraph i` has natural cardinality `243`. -/
theorem natCard_berlekampVanLintSeidelGraph_verts (i : Fin 12) :
    Nat.card ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i) = 243 := by
  rw [LinearCode.natCard_quotient_of_isPerfectCode (TernaryGolay.isPerfectCode_punctureAt_code i)]
  have hn : Fintype.card ({i}ᶜ : Set (Fin 12)) = 11 := by
    rw [Fintype.card_compl_set]; simp
  rw [hn, ZMod.card, hammingBallVolume_def]
  decide

/-- The vertex set of `berlekampVanLintSeidelGraph i` has cardinality `243`. -/
theorem card_berlekampVanLintSeidelGraph_verts (i : Fin 12) :
    Fintype.card ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i) = 243 := by
  rw [← Nat.card_eq_fintype_card, natCard_berlekampVanLintSeidelGraph_verts]

/-- `berlekampVanLintSeidelGraph i` is connected. -/
theorem berlekampVanLintSeidelGraph_connected (i : Fin 12) :
    (berlekampVanLintSeidelGraph i).Connected := by
  rw [berlekampVanLintSeidelGraph_def]
  exact LinearCode.cosetGraph_connected (punctureAt TernaryGolay.code i)

/-- `berlekampVanLintSeidelGraph i` has diameter `2`. -/
theorem berlekampVanLintSeidelGraph_diam (i : Fin 12) :
    (berlekampVanLintSeidelGraph i).diam = 2 := by
  rw [berlekampVanLintSeidelGraph_def, LinearCode.cosetGraph_diam,
    TernaryGolay.coveringRadius_punctureAt_code]

/-- **Berlekamp–van Lint–Seidel strongly regular graph**: `berlekampVanLintSeidelGraph i` is
strongly regular with parameters `SRG(243, 22, 1, 2)`. -/
theorem berlekampVanLintSeidelGraph_isSRGWith (i : Fin 12)
    [instR : DecidableRel (berlekampVanLintSeidelGraph i).Adj] :
    (berlekampVanLintSeidelGraph i).IsSRGWith 243 22 1 2 := by
  let _ : DecidableRel (LinearCode.cosetGraph (punctureAt TernaryGolay.code i)).Adj := instR
  have hsrg := LinearCode.cosetGraph_isSRGWith_of_coveringRadius_two
    (C := punctureAt TernaryGolay.code i)
    (by rw [TernaryGolay.hammingMinDist_punctureAt_code])
    (TernaryGolay.coveringRadius_punctureAt_code i)
  have hn : Fintype.card ({i}ᶜ : Set (Fin 12)) = 11 := by
    rw [Fintype.card_compl_set]; simp
  have hv :
      Fintype.card ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i) = 243 :=
    card_berlekampVanLintSeidelGraph_verts i
  rw [hv, hn, ZMod.card] at hsrg
  simpa [berlekampVanLintSeidelGraph_def] using hsrg

/-- **Complement of the Berlekamp–van Lint–Seidel graph**: `(berlekampVanLintSeidelGraph i)ᶜ` is
strongly regular with parameters `SRG(243, 220, 199, 200)`. -/
theorem berlekampVanLintSeidelGraph_compl_isSRGWith (i : Fin 12)
    [instD : DecidableEq ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)]
    [instR : DecidableRel (berlekampVanLintSeidelGraph i).Adj] :
    (berlekampVanLintSeidelGraph i)ᶜ.IsSRGWith 243 220 199 200 := by
  simpa using (berlekampVanLintSeidelGraph_isSRGWith i).compl

end SimpleGraph

/-! ### 3. Positive and Sharpness Witnesses on Binary Repetition Codes -/

namespace InformationTheory

section Witnesses

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem hammingDist_compl_word {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    hammingDist x (Function.const ι (1 : ZMod 2)) + hammingNorm x = Fintype.card ι := by
  rw [hammingDist, hammingNorm]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (fun i : ι ↦ x i ≠ (1 : ZMod 2))
  have h1 : (Finset.univ.filter fun i : ι ↦ ¬ x i ≠ (1 : ZMod 2)) =
      Finset.univ.filter fun i : ι ↦ x i ≠ (0 : ZMod 2) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    rcases zmod2_eq_zero_or_one (x i) with h | h <;> simp [h]
  rw [h1, Finset.card_univ] at hpart
  exact hpart

/-- **Positive witness (`2`-perfection)**: the binary `[5, 1, 5]_2` repetition code
`repetitionCode (ZMod 2) (Fin 5)` is `2`-perfect. -/
theorem isPerfectCode_repetitionCode_fin_five_zmod_two :
    IsPerfectCode (repetitionCode (ZMod 2) (Fin 5) : Set (Fin 5 → ZMod 2)) 2 := by
  rw [isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]
  have hd : 2 * 2 + 1 ≤
      Set.hammingMinDist (repetitionCode (ZMod 2) (Fin 5) : Set (Fin 5 → ZMod 2)) := by
    simp [hammingMinDist_repetitionCode]
  have hcard : Nat.card (repetitionCode (ZMod 2) (Fin 5) : Set (Fin 5 → ZMod 2)) = 2 := by
    change Nat.card (repetitionCode (ZMod 2) (Fin 5)) = 2
    rw [natCard_repetitionCode, Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨pairwiseDisjoint_hammingBall_of_two_mul_add_one_le_hammingMinDist hd, ?_⟩
  rw [hcard, Fintype.card_fin, ZMod.card, hammingBallVolume_def]
  decide

/-- The binary `[5, 1, 5]_2` repetition code has exact covering radius `2`. -/
theorem coveringRadius_repetitionCode_fin_five_zmod_two :
    coveringRadius (repetitionCode (ZMod 2) (Fin 5) : Set (Fin 5 → ZMod 2)) = 2 := by
  have hC : (repetitionCode (ZMod 2) (Fin 5) : Set (Fin 5 → ZMod 2)).Nontrivial := by
    rw [← Set.hammingMinDist_pos_iff, hammingMinDist_repetitionCode]
    simp
  exact isPerfectCode_repetitionCode_fin_five_zmod_two.coveringRadius_eq hC (by simp)

/-- **Positive witness (folded $5$-cube / Clebsch graph)**: the coset graph of
`repetitionCode (ZMod 2) (Fin 5)` is strongly regular with parameters `SRG(16, 5, 0, 2)`. -/
theorem cosetGraph_isSRGWith_repetitionCode_fin_five
    {G : SimpleGraph ((Fin 5 → ZMod 2) ⧸ repetitionCode (ZMod 2) (Fin 5))}
    [DecidableRel G.Adj]
    (hG : G = LinearCode.cosetGraph (repetitionCode (ZMod 2) (Fin 5))) :
    G.IsSRGWith 16 5 0 2 := by
  subst hG
  have hC : (repetitionCode (ZMod 2) (Fin 5) : Set (Fin 5 → ZMod 2)).Nontrivial := by
    rw [← Set.hammingMinDist_pos_iff, hammingMinDist_repetitionCode]
    simp
  have hsrg := LinearCode.cosetGraph_isSRGWith_of_isPerfectCode_two
    (repetitionCode (ZMod 2) (Fin 5)) hC (by simp)
    isPerfectCode_repetitionCode_fin_five_zmod_two
  rw [Fintype.card_fin, ZMod.card, hammingBallVolume_def] at hsrg
  have h16 : (∑ j ∈ Finset.range (2 + 1), Nat.choose 5 j * (2 - 1) ^ j) = 16 := by decide
  rw [h16] at hsrg
  exact hsrg

/-- The binary `[4, 1, 4]_2` repetition code has minimum distance `4`. -/
theorem hammingMinDist_repetitionCode_fin_four_zmod_two :
    Set.hammingMinDist (repetitionCode (ZMod 2) (Fin 4) : Set (Fin 4 → ZMod 2)) = 4 := by
  simp [hammingMinDist_repetitionCode]

/-- The binary `[4, 1, 4]_2` repetition code has covering radius `2`. -/
theorem coveringRadius_repetitionCode_fin_four_zmod_two :
    coveringRadius (repetitionCode (ZMod 2) (Fin 4) : Set (Fin 4 → ZMod 2)) = 2 := by
  have hC : (repetitionCode (ZMod 2) (Fin 4) : Set (Fin 4 → ZMod 2)).Nonempty :=
    ⟨0, (repetitionCode (ZMod 2) (Fin 4)).zero_mem⟩
  refine le_antisymm ?_ ?_
  · rw [coveringRadius_le_iff hC]
    intro y
    have hsum := hammingDist_compl_word y
    rw [Fintype.card_fin] at hsum
    by_cases hy : hammingNorm y ≤ 2
    · exact ⟨0, (repetitionCode (ZMod 2) (Fin 4)).zero_mem,
        mem_hammingBall.mpr (by rw [hammingDist_zero_left]; exact hy)⟩
    · refine ⟨Function.const (Fin 4) 1, (mem_repetitionCode (ZMod 2) (Fin 4)).mpr ⟨1, rfl⟩,
        mem_hammingBall.mpr ?_⟩
      rw [hammingDist_comm]
      omega
  · let e : Fin 4 → ZMod 2 := ![1, 1, 0, 0]
    have he_inf : 2 ≤
        hammingDistInf e (repetitionCode (ZMod 2) (Fin 4) : Set (Fin 4 → ZMod 2)) := by
      obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf e hC
      rw [← hdist]
      obtain ⟨a, rfl⟩ := (mem_repetitionCode (ZMod 2) (Fin 4)).mp hc
      fin_cases a <;> decide
    exact he_inf.trans (hammingDistInf_le_coveringRadius hC e)

/-- The coset space of `repetitionCode (ZMod 2) (Fin 4)` has `8` vertices. -/
theorem card_quotient_repetitionCode_fin_four_zmod_two :
    Fintype.card ((Fin 4 → ZMod 2) ⧸ repetitionCode (ZMod 2) (Fin 4)) = 8 := by
  have hprod := LinearCode.natCard_mul_natCard_quotient (repetitionCode (ZMod 2) (Fin 4))
  have hcard : Nat.card (repetitionCode (ZMod 2) (Fin 4)) = 2 := by
    rw [natCard_repetitionCode, Nat.card_eq_fintype_card, ZMod.card]
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin, ZMod.card] at hprod
  omega

/-- In the coset graph of `repetitionCode (ZMod 2) (Fin 4)`, the distinct nonadjacent cosets `0`
and `Submodule.Quotient.mk ![1, 1, 0, 0]` share at least `4` common neighbors (exceeding
`μ = 2`). -/
theorem four_le_card_commonNeighbors_repetitionCode_fin_four :
    0 ≠ (Submodule.Quotient.mk ![1, 1, 0, 0] :
      (Fin 4 → ZMod 2) ⧸ repetitionCode (ZMod 2) (Fin 4)) ∧
      ¬ (LinearCode.cosetGraph (repetitionCode (ZMod 2) (Fin 4))).Adj 0
        (Submodule.Quotient.mk ![1, 1, 0, 0]) ∧
      4 ≤ ((LinearCode.cosetGraph (repetitionCode (ZMod 2) (Fin 4))).commonNeighbors 0
        (Submodule.Quotient.mk ![1, 1, 0, 0])).ncard := by
  let C := repetitionCode (ZMod 2) (Fin 4)
  let D : (Fin 4 → ZMod 2) ⧸ C := Submodule.Quotient.mk ![1, 1, 0, 0]
  have hne : (0 : (Fin 4 → ZMod 2) ⧸ C) ≠ D := by
    intro h
    rw [eq_comm, ← Submodule.Quotient.mk_zero C, Submodule.Quotient.eq, sub_zero,
      mem_repetitionCode] at h
    obtain ⟨a, ha⟩ := h
    fin_cases a
    · exact absurd (congrFun ha 0) (by decide)
    · exact absurd (congrFun ha 2) (by decide)
  have hnadj : ¬ (LinearCode.cosetGraph C).Adj 0 D := by
    intro h
    have hsymm : (LinearCode.cosetGraph C).Adj D 0 := h.symm
    rw [LinearCode.cosetGraph_adj_iff, sub_zero] at hsymm
    obtain ⟨e, he_mk, he_leader⟩ := LinearCode.exists_isCosetLeader_mk_eq C D
    have he_norm : hammingNorm e = 1 := by
      rw [LinearCode.isCosetLeader_iff_cosetWeight.mp he_leader, he_mk, hsymm]
    have hmem : ![1, 1, 0, 0] - e ∈ C := (Submodule.Quotient.eq C).mp he_mk.symm
    obtain ⟨a, ha⟩ := (mem_repetitionCode (ZMod 2) (Fin 4)).mp hmem
    have hdist : hammingDist (![1, 1, 0, 0] : Fin 4 → ZMod 2) (Function.const (Fin 4) a) = 1 := by
      rw [hammingDist_eq_hammingNorm, ha]
      have hneg : -(![1, 1, 0, 0] : Fin 4 → ZMod 2) + (![1, 1, 0, 0] - e) = -e := by abel
      rw [hneg, hammingNorm_neg, he_norm]
    fin_cases a <;> exact absurd hdist (by decide)
  refine ⟨hne, hnadj, ?_⟩
  let g : Fin 4 → (Fin 4 → ZMod 2) ⧸ C := fun j ↦ Submodule.Quotient.mk (Pi.single j 1)
  have hgmem : ∀ j : Fin 4, g j ∈ (LinearCode.cosetGraph C).commonNeighbors 0 D := fun j ↦ by
    rw [SimpleGraph.mem_commonNeighbors]
    refine ⟨?_, ?_⟩
    · rw [LinearCode.cosetGraph_adj_iff, zero_sub, LinearCode.cosetWeight_neg,
        LinearCode.cosetWeight_mk_eq_hammingNorm_of_two_mul_lt_hammingMinDist
          (by rw [hammingNorm_single_eq_one one_ne_zero, hammingMinDist_repetitionCode]; simp)]
      exact hammingNorm_single_eq_one one_ne_zero
    · rw [LinearCode.cosetGraph_adj_iff, ← Submodule.Quotient.mk_sub]
      have hmk : (Submodule.Quotient.mk (![1, 1, 0, 0] - Pi.single j (1 : ZMod 2)) :
          (Fin 4 → ZMod 2) ⧸ C) =
          Submodule.Quotient.mk (if j.val < 2 then ![1, 1, 0, 0] - Pi.single j 1
            else ![1, 1, 0, 0] - Pi.single j 1 - Function.const (Fin 4) 1) := by
        split_ifs
        · rfl
        · rw [Submodule.Quotient.eq]
          have hdiff : ![1, 1, 0, 0] - Pi.single j (1 : ZMod 2) -
              (![1, 1, 0, 0] - Pi.single j 1 - Function.const (Fin 4) 1) =
              Function.const (Fin 4) (1 : ZMod 2) := by abel
          rw [hdiff]
          exact (mem_repetitionCode (ZMod 2) (Fin 4)).mpr ⟨1, rfl⟩
      rw [hmk, LinearCode.cosetWeight_mk_eq_hammingNorm_of_two_mul_lt_hammingMinDist]
      · fin_cases j <;> decide
      · rw [hammingMinDist_repetitionCode, Fintype.card_fin]
        fin_cases j <;> decide
  have hginj : Function.Injective g := by
    intro j₁ j₂ h
    have hmem := (Submodule.Quotient.eq C).mp h
    exact ((LinearCode.single_sub_single_mem_iff
      (by simp only [C, hammingMinDist_repetitionCode, Fintype.card_fin]; norm_num)
      (one_ne_zero : (1 : ZMod 2) ≠ 0)).mp hmem).1
  calc
    4 = (Set.range g).ncard := by
      rw [Set.ncard_range_of_injective hginj, Nat.card_eq_fintype_card, Fintype.card_fin]
    _ ≤ ((LinearCode.cosetGraph C).commonNeighbors 0 D).ncard :=
      Set.ncard_le_ncard (Set.range_subset_iff.mpr hgmem)

/-- **Sharpness witness (`d = 4 < 5`)**: `repetitionCode (ZMod 2) (Fin 4)` has covering radius `2`
and `8` cosets, yet fails `5 ≤ hammingMinDist` (`d = 4`), and its coset graph is not
`IsSRGWith 8 4 0 2`. -/
theorem not_cosetGraph_isSRGWith_repetitionCode_fin_four
    {G : SimpleGraph ((Fin 4 → ZMod 2) ⧸ repetitionCode (ZMod 2) (Fin 4))}
    [DecidableRel G.Adj]
    (hG : G = LinearCode.cosetGraph (repetitionCode (ZMod 2) (Fin 4))) :
    ¬ G.IsSRGWith 8 4 0 2 := by
  subst hG
  intro hsrg
  obtain ⟨hne, hnadj, hge⟩ := four_le_card_commonNeighbors_repetitionCode_fin_four
  have heq := hsrg.of_not_adj hne hnadj
  have hncard :
      ((LinearCode.cosetGraph (repetitionCode (ZMod 2) (Fin 4))).commonNeighbors 0
        (Submodule.Quotient.mk ![1, 1, 0, 0])).ncard = 2 := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact heq
  omega

end Witnesses
end InformationTheory
