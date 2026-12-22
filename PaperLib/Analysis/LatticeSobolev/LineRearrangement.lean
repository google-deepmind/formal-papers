/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# One-Dimensional Discrete Schwarz Rearrangement on `ℤ`

Complete one-dimensional discrete Schwarz rearrangement theory on the integer lattice `ℤ`,
organized around the canonical spiral bijection `0, 1, -1, 2, -2, ...`
(`LatticeSobolev.spiralEquiv`).
Initial segments of the spiral order are contiguous intervals `Finset.Icc`, which maximize
pairwise intersections and nearest-neighbor incidences among nested finite subsets of `ℤ`. Passing
through the superlevel layer-cake representation yields discrete equimeasurability, positive-support
value-preserving bijections, Cavalieri summation and `ℓ^p` norm preservation, the one-dimensional
discrete Hardy–Littlewood rearrangement inequality, `ℓ²` nonexpansiveness, and the one-dimensional
discrete Pólya–Szegő Dirichlet-energy inequality.

## Main declarations

* `LatticeSobolev.spiralOfNat`, `LatticeSobolev.spiralRank`, `LatticeSobolev.spiralEquiv`,
  `LatticeSobolev.two_mul_add_one_le_spiralEquiv_symm`: canonical spiral bijection `ℕ ≃ ℤ`
  enumerating `0, 1, -1, 2, -2, ...` and radial rank lower bound.
* `LatticeSobolev.spiralInitialFinset`, `LatticeSobolev.spiralInitialFinset_eq_Icc`: initial
  segments of the spiral order and contiguous-interval identity.
* `LatticeSobolev.card_inter_le_spiralInitialFinset`, `LatticeSobolev.adjPairCount`,
  `LatticeSobolev.adjPairCount_comm`, `LatticeSobolev.adjPairCount_le_spiralInitialFinset`:
  finite-set intersection and nested nearest-neighbor edge rearrangement inequalities on `ℤ`.
* `LatticeSobolev.IsLineVanishingAtInfty`, `LatticeSobolev.IsLineAdmissible`,
  `LatticeSobolev.IsLineAdmissible.exists_upper_bound`,
  `LatticeSobolev.IsLineAdmissible.bddAbove_range`,
  `Memℓp.isLineVanishingAtInfty`: admissibility and vanishing-at-infinity predicates on `ℤ → ℝ`.
* `LatticeSobolev.lineSchwarzRearr`, `LatticeSobolev.lt_lineSchwarzRearr_iff`,
  `LatticeSobolev.encard_lt_lineSchwarzRearr`, `LatticeSobolev.IsLineAdmissible.lineSchwarzRearr`,
  `LatticeSobolev.lineSchwarzRearr_antitone_spiral`, `LatticeSobolev.lineSchwarzRearr_mono`,
  `LatticeSobolev.IsLineSchwarzSymmetric`, `LatticeSobolev.isLineSchwarzSymmetric_iff`,
  `LatticeSobolev.isLineSchwarzSymmetric_lineSchwarzRearr`, `LatticeSobolev.lineSchwarzRearr_idem`:
  one-dimensional discrete Schwarz rearrangement, superlevel equimeasurability, monotonicity,
  characterization of Schwarz-symmetric profiles, and idempotence.
* `LatticeSobolev.encard_eq_lineSchwarzRearr`,
  `LatticeSobolev.exists_posSupport_equiv_lineSchwarzRearr`,
  `LatticeSobolev.tsum_ennreal_comp_lineSchwarzRearr`,
  `LatticeSobolev.summable_comp_lineSchwarzRearr_iff`,
  `LatticeSobolev.tsum_comp_lineSchwarzRearr`, `LatticeSobolev.memℓp_lineSchwarzRearr_iff`,
  `LatticeSobolev.norm_lp_lineSchwarzRearr_eq`: positive-level equimeasurability, value-preserving
  positive-support bijection, Cavalieri identities, and `ℓ^p` norm preservation.
* `LatticeSobolev.tsum_ofReal_mul_le_tsum_lineSchwarzRearr_mul`,
  `LatticeSobolev.tsum_ofReal_mul_ofReal_le_tsum_lineSchwarzRearr_mul`,
  `LatticeSobolev.tsum_mul_le_tsum_lineSchwarzRearr_mul`,
  `LatticeSobolev.tsum_sq_sub_lineSchwarzRearr_le`,
  `LatticeSobolev.tsum_sq_diff_lineSchwarzRearr_le`,
  `LatticeSobolev.tsum_sq_diff_lineSchwarzRearr_pairIndicator_lt`: extended-nonnegative and `ℓ²`
  one-dimensional discrete Hardy–Littlewood inequalities, `ℓ²` contraction, discrete Pólya–Szegő
  Dirichlet-energy inequality, and strict inequality benchmark (`2 < 4`) on the indicator of
  `{0, 2}`.

## References

* Zhentao He, Chao Ji, Yifan Tao, *Existence of normalized solutions to nonlinear Schrödinger
  equations on lattice graphs*, arXiv:2507.01591 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LatticeSobolev

/-! ### 1. One-Dimensional Spiral Ordering on `ℤ` -/

/-- Forward map of the one-dimensional spiral enumeration `0, 1, -1, 2, -2, ...` of `ℤ`. -/
@[expose]
def spiralOfNat (n : ℕ) : ℤ :=
  if n % 2 = 1 then (((n + 1) / 2 : ℕ) : ℤ) else -((n / 2 : ℕ) : ℤ)

theorem spiralOfNat_def (n : ℕ) :
    spiralOfNat n = if n % 2 = 1 then (((n + 1) / 2 : ℕ) : ℤ) else -((n / 2 : ℕ) : ℤ) := rfl

@[simp, grind =]
theorem spiralOfNat_zero : spiralOfNat 0 = 0 := by decide

@[simp, grind =]
theorem spiralOfNat_one : spiralOfNat 1 = 1 := by decide

@[simp, grind =]
theorem spiralOfNat_two : spiralOfNat 2 = -1 := by decide

/-- Inverse rank map of the one-dimensional spiral enumeration of `ℤ`. -/
@[expose]
def spiralRank (z : ℤ) : ℕ :=
  if 0 < z then 2 * z.natAbs - 1 else 2 * z.natAbs

theorem spiralRank_def (z : ℤ) :
    spiralRank z = if 0 < z then 2 * z.natAbs - 1 else 2 * z.natAbs := rfl

@[simp, grind =]
theorem spiralRank_zero : spiralRank 0 = 0 := by decide

@[simp, grind =]
theorem spiralRank_one : spiralRank 1 = 1 := by decide

@[simp, grind =]
theorem spiralRank_neg_one : spiralRank (-1) = 2 := by decide

@[simp, grind =]
theorem spiralRank_spiralOfNat (n : ℕ) : spiralRank (spiralOfNat n) = n := by
  rw [spiralOfNat_def, spiralRank_def]
  split_ifs <;> omega

@[simp, grind =]
theorem spiralOfNat_spiralRank (z : ℤ) : spiralOfNat (spiralRank z) = z := by
  rw [spiralRank_def, spiralOfNat_def]
  split_ifs <;> omega

/-- Canonical one-dimensional spiral equivalence `ℕ ≃ ℤ` enumerating `0, 1, -1, 2, -2, ...`. -/
@[expose]
def spiralEquiv : ℕ ≃ ℤ where
  toFun := spiralOfNat
  invFun := spiralRank
  left_inv := spiralRank_spiralOfNat
  right_inv := spiralOfNat_spiralRank

theorem spiralEquiv_apply (n : ℕ) : spiralEquiv n = spiralOfNat n := rfl

theorem spiralEquiv_symm_apply (z : ℤ) : spiralEquiv.symm z = spiralRank z := rfl

@[simp, grind =]
theorem spiralEquiv_zero : spiralEquiv 0 = 0 := rfl

@[simp, grind =]
theorem spiralEquiv_one : spiralEquiv 1 = 1 := rfl

@[simp, grind =]
theorem spiralEquiv_two : spiralEquiv 2 = -1 := rfl

@[simp, grind =]
theorem spiralEquiv_symm_zero : spiralEquiv.symm 0 = 0 := rfl

@[simp, grind =]
theorem spiralEquiv_symm_one : spiralEquiv.symm 1 = 1 := rfl

@[simp, grind =]
theorem spiralEquiv_symm_neg_one : spiralEquiv.symm (-1) = 2 := rfl

@[simp, grind =]
theorem natAbs_spiralEquiv (n : ℕ) : (spiralEquiv n).natAbs = (n + 1) / 2 := by
  rw [spiralEquiv_apply, spiralOfNat_def]
  split_ifs <;> omega

/-- Every integer `z` with `K < |z|` has spiral rank at least `2 * K + 1`. -/
theorem two_mul_add_one_le_spiralEquiv_symm {K : ℕ} {z : ℤ} (hK : K < z.natAbs) :
    2 * K + 1 ≤ spiralEquiv.symm z := by
  rw [spiralEquiv_symm_apply, spiralRank_def]
  split_ifs <;> omega

/-- Initial segment of length `k` in the spiral ordering of `ℤ`. -/
@[expose]
def spiralInitialFinset (k : ℕ) : Finset ℤ :=
  (Finset.range k).map spiralEquiv.toEmbedding

theorem spiralInitialFinset_def (k : ℕ) :
    spiralInitialFinset k = (Finset.range k).map spiralEquiv.toEmbedding := rfl

@[simp, grind =]
theorem spiralInitialFinset_zero : spiralInitialFinset 0 = ∅ := rfl

@[simp, grind =]
theorem card_spiralInitialFinset (k : ℕ) : (spiralInitialFinset k).card = k := by
  simp [spiralInitialFinset_def]

@[simp, grind =]
theorem mem_spiralInitialFinset {k : ℕ} {z : ℤ} :
    z ∈ spiralInitialFinset k ↔ spiralEquiv.symm z < k := by
  rw [spiralInitialFinset_def, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨n, hn, rfl⟩
    simpa using hn
  · intro hz
    exact ⟨spiralEquiv.symm z, Finset.mem_range.mpr hz, spiralEquiv.apply_symm_apply z⟩

/-- Monotonicity of spiral initial segments with respect to length. -/
theorem spiralInitialFinset_mono : Monotone spiralInitialFinset := by
  intro a b hab z hz
  rw [mem_spiralInitialFinset] at hz ⊢
  exact hz.trans_le hab

@[simp, grind =]
theorem spiralInitialFinset_subset_iff {a b : ℕ} :
    spiralInitialFinset a ⊆ spiralInitialFinset b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ spiralInitialFinset_mono h⟩
  simpa using Finset.card_le_card h

@[simp, grind =]
theorem spiralInitialFinset_inter (a b : ℕ) :
    spiralInitialFinset a ∩ spiralInitialFinset b = spiralInitialFinset (min a b) := by
  ext z
  simp [mem_spiralInitialFinset]

/-- Every nonempty initial segment of the spiral ordering on `ℤ` is a contiguous closed interval
`[-⌊(k - 1) / 2⌋, ⌊k / 2⌋]`. -/
theorem spiralInitialFinset_eq_Icc {k : ℕ} (hk : 1 ≤ k) :
    spiralInitialFinset k =
      Finset.Icc (-(((k - 1) / 2 : ℕ) : ℤ)) ((k / 2 : ℕ) : ℤ) := by
  ext z
  rw [mem_spiralInitialFinset, Finset.mem_Icc, spiralEquiv_symm_apply, spiralRank_def]
  split_ifs <;> omega

/-! ### 2. Combinatorial Intersection and Nearest-Neighbor Inequalities on `Finset ℤ` -/

/-- Rearranging two finite subsets of `ℤ` to spiral initial segments never decreases the
cardinality of their intersection. -/
theorem card_inter_le_spiralInitialFinset (A B : Finset ℤ) :
    (A ∩ B).card ≤ (spiralInitialFinset A.card ∩ spiralInitialFinset B.card).card := by
  rw [spiralInitialFinset_inter, card_spiralInitialFinset]
  exact le_min (Finset.card_le_card Finset.inter_subset_left)
    (Finset.card_le_card Finset.inter_subset_right)

/-- Directed count of nearest-neighbor pairs `(z, w) ∈ A × B` on `ℤ` with `|z - w| = 1`. -/
@[expose]
def adjPairCount (A B : Finset ℤ) : ℕ :=
  ∑ z ∈ A, ((if z + 1 ∈ B then 1 else 0) + (if z - 1 ∈ B then 1 else 0))

theorem adjPairCount_def (A B : Finset ℤ) :
    adjPairCount A B =
      ∑ z ∈ A, ((if z + 1 ∈ B then 1 else 0) + (if z - 1 ∈ B then 1 else 0)) := rfl

@[simp, grind =]
theorem adjPairCount_empty_left (B : Finset ℤ) : adjPairCount ∅ B = 0 := by
  simp [adjPairCount_def]

@[simp, grind =]
theorem adjPairCount_empty_right (A : Finset ℤ) : adjPairCount A ∅ = 0 := by
  simp [adjPairCount_def]

private lemma sum_ite_add_shift_eq {A B : Finset ℤ} (d : ℤ) :
    (∑ z ∈ A, if z + d ∈ B then (1 : ℕ) else 0) =
      ∑ w ∈ B, if w - d ∈ A then (1 : ℕ) else 0 := by
  classical
  rw [← Finset.card_filter, ← Finset.card_filter]
  refine Finset.card_bij (fun z _ ↦ z + d) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.2, by simpa using hz.1⟩
  · intro z₁ _ z₂ _ h
    omega
  · intro w hw
    simp only [Finset.mem_filter] at hw
    exact ⟨w - d, Finset.mem_filter.mpr ⟨hw.2, by ring_nf; exact hw.1⟩, by omega⟩

/-- Symmetry of the nearest-neighbor pair count on `Finset ℤ`. -/
theorem adjPairCount_comm (A B : Finset ℤ) : adjPairCount A B = adjPairCount B A := by
  rw [adjPairCount_def, adjPairCount_def, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 := sum_ite_add_shift_eq (A := A) (B := B) 1
  have h2 : (∑ z ∈ A, if z - 1 ∈ B then (1 : ℕ) else 0) =
      ∑ w ∈ B, if w + 1 ∈ A then (1 : ℕ) else 0 := by
    simpa [sub_eq_add_neg] using sum_ite_add_shift_eq (A := A) (B := B) (-1)
  omega

/-- Every element of `A` has at most two nearest neighbors in `B`. -/
theorem adjPairCount_le_two_mul_card (A B : Finset ℤ) : adjPairCount A B ≤ 2 * A.card := by
  rw [adjPairCount_def]
  calc
    (∑ z ∈ A, ((if z + 1 ∈ B then 1 else 0) + (if z - 1 ∈ B then 1 else 0))) ≤
        ∑ _z ∈ A, 2 := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      split_ifs <;> omega
    _ = 2 * A.card := by simp [mul_comm]

private lemma sum_ite_mem_le_card {A : Finset ℤ} (P : ℤ → Prop) [DecidablePred P] :
    (∑ z ∈ A, if P z then (1 : ℕ) else 0) ≤ A.card := by
  calc
    (∑ z ∈ A, if P z then (1 : ℕ) else 0) ≤ ∑ _z ∈ A, 1 := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      split_ifs <;> omega
    _ = A.card := by simp

private lemma sum_ite_add_one_le_pred {A B : Finset ℤ} (hB : B.Nonempty)
    (hmax : B.max' hB ∈ A) :
    (∑ z ∈ A, if z + 1 ∈ B then (1 : ℕ) else 0) ≤ A.card - 1 := by
  classical
  have hnot : B.max' hB + 1 ∉ B := fun hm ↦ by
    have := Finset.le_max' B (B.max' hB + 1) hm
    omega
  rw [← Finset.add_sum_erase _ _ hmax, ite_eq_right hnot, zero_add]
  exact (sum_ite_mem_le_card _).trans (by rw [Finset.card_erase_of_mem hmax])

private lemma sum_ite_sub_one_le_pred {A B : Finset ℤ} (hB : B.Nonempty)
    (hmin : B.min' hB ∈ A) :
    (∑ z ∈ A, if z - 1 ∈ B then (1 : ℕ) else 0) ≤ A.card - 1 := by
  classical
  have hnot : B.min' hB - 1 ∉ B := fun hm ↦ by
    have := Finset.min'_le B (B.min' hB - 1) hm
    omega
  rw [← Finset.add_sum_erase _ _ hmin, ite_eq_right hnot, zero_add]
  exact (sum_ite_mem_le_card _).trans (by rw [Finset.card_erase_of_mem hmin])

private lemma adjPairCount_Icc_of_subset {l r l' r' : ℤ} (hlr : l ≤ r) (hl : l' ≤ l)
    (hr : r ≤ r') :
    adjPairCount (Finset.Icc l r) (Finset.Icc l' r') =
      (if r < r' then (Finset.Icc l r).card else (Finset.Icc l r).card - 1) +
        (if l' < l then (Finset.Icc l r).card else (Finset.Icc l r).card - 1) := by
  classical
  rw [adjPairCount_def, Finset.sum_add_distrib]
  congr 1
  · by_cases hrr : r < r'
    · rw [ite_eq_left hrr]
      trans (∑ _z ∈ Finset.Icc l r, (1 : ℕ))
      · refine Finset.sum_congr rfl fun z hz ↦ ?_
        rw [Finset.mem_Icc] at hz
        exact ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · simp
    · have heq : r = r' := by omega
      subst r'
      rw [ite_eq_right (lt_irrefl r)]
      have hr_mem : r ∈ Finset.Icc l r := Finset.mem_Icc.mpr ⟨hlr, le_rfl⟩
      rw [← Finset.add_sum_erase _ _ hr_mem,
        ite_eq_right (by simp only [Finset.mem_Icc]; omega), zero_add]
      trans (∑ _z ∈ (Finset.Icc l r).erase r, (1 : ℕ))
      · refine Finset.sum_congr rfl fun z hz ↦ ?_
        rcases Finset.mem_erase.mp hz with ⟨hzne, hzI⟩
        rw [Finset.mem_Icc] at hzI
        exact ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hr_mem]
  · by_cases hll : l' < l
    · rw [ite_eq_left hll]
      trans (∑ _z ∈ Finset.Icc l r, (1 : ℕ))
      · refine Finset.sum_congr rfl fun z hz ↦ ?_
        rw [Finset.mem_Icc] at hz
        exact ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · simp
    · have heq : l = l' := by omega
      subst l'
      rw [ite_eq_right (lt_irrefl l)]
      have hl_mem : l ∈ Finset.Icc l r := Finset.mem_Icc.mpr ⟨le_rfl, hlr⟩
      rw [← Finset.add_sum_erase _ _ hl_mem,
        ite_eq_right (by simp only [Finset.mem_Icc]; omega), zero_add]
      trans (∑ _z ∈ (Finset.Icc l r).erase l, (1 : ℕ))
      · refine Finset.sum_congr rfl fun z hz ↦ ?_
        rcases Finset.mem_erase.mp hz with ⟨hzne, hzI⟩
        rw [Finset.mem_Icc] at hzI
        exact ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hl_mem]

/-- For nested finite subsets `A ⊆ B` of `ℤ`, replacing `A` and `B` by spiral initial segments of
the same cardinalities never decreases the nearest-neighbor pair count. -/
theorem adjPairCount_le_spiralInitialFinset {A B : Finset ℤ} (hAB : A ⊆ B) :
    adjPairCount A B ≤ adjPairCount (spiralInitialFinset A.card) (spiralInitialFinset B.card) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have ha : 1 ≤ A.card := Finset.card_pos.mpr hA
  have hab : A.card ≤ B.card := Finset.card_le_card hAB
  have hb : 1 ≤ B.card := ha.trans hab
  have hB : B.Nonempty := hA.mono hAB
  set a := A.card
  set b := B.card
  set la : ℤ := -(((a - 1) / 2 : ℕ) : ℤ)
  set ra : ℤ := ((a / 2 : ℕ) : ℤ)
  set lb : ℤ := -(((b - 1) / 2 : ℕ) : ℤ)
  set rb : ℤ := ((b / 2 : ℕ) : ℤ)
  have hIa : spiralInitialFinset a = Finset.Icc la ra := spiralInitialFinset_eq_Icc ha
  have hIb : spiralInitialFinset b = Finset.Icc lb rb := spiralInitialFinset_eq_Icc hb
  have hcard_a : (Finset.Icc la ra).card = a := by rw [← hIa, card_spiralInitialFinset]
  have hlra : la ≤ ra := by omega
  have hlba : lb ≤ la := by omega
  have hrab : ra ≤ rb := by omega
  rw [hIa, hIb, adjPairCount_Icc_of_subset hlra hlba hrab, hcard_a]
  rcases lt_trichotomy b (a + 1) with hlt | heq | hgt
  · have hEqAB : A = B := Finset.eq_of_subset_of_card_le hAB (by omega)
    subst hEqAB
    have hl_eq : ¬ lb < la := by omega
    have hr_eq : ¬ ra < rb := by omega
    rw [ite_eq_right hr_eq, ite_eq_right hl_eq]
    rw [adjPairCount_def, Finset.sum_add_distrib]
    exact Nat.add_le_add (sum_ite_add_one_le_pred hA (Finset.max'_mem A hA))
      (sum_ite_sub_one_le_pred hA (Finset.min'_mem A hA))
  · have hlen_a : ra + 1 - la = (a : ℤ) := by omega
    have hlen_b : rb + 1 - lb = (b : ℤ) := by omega
    have hrhs :
        (if ra < rb then a else a - 1) + (if lb < la then a else a - 1) = 2 * a - 1 := by
      split_ifs <;> omega
    rw [hrhs]
    have hextr : B.min' hB ∈ A ∨ B.max' hB ∈ A := by
      by_contra! hnot
      have hne_mm : B.min' hB ≠ B.max' hB := by
        intro hmm
        have hsub : B ⊆ {B.min' hB} := fun x hx ↦ Finset.mem_singleton.mpr (by
          have h1 := Finset.min'_le B x hx
          have h2 := Finset.le_max' B x hx
          omega)
        have hle1 : b ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        omega
      have hsub_sdiff : ({B.min' hB, B.max' hB} : Finset ℤ) ⊆ B \ A := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_sdiff.mpr ⟨Finset.min'_mem B hB, hnot.1⟩
        · rw [Finset.mem_singleton.mp hx]
          exact Finset.mem_sdiff.mpr ⟨Finset.max'_mem B hB, hnot.2⟩
      have h2le : 2 ≤ (B \ A).card := by
        simpa [Finset.card_pair hne_mm] using Finset.card_le_card hsub_sdiff
      have hsdiff : (B \ A).card = b - a := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAB]
      omega
    rw [adjPairCount_def, Finset.sum_add_distrib]
    rcases hextr with hmin | hmax
    · have h1 := sum_ite_mem_le_card (A := A) (fun z ↦ z + 1 ∈ B)
      have h2 := sum_ite_sub_one_le_pred hB hmin
      omega
    · have h1 := sum_ite_add_one_le_pred hB hmax
      have h2 := sum_ite_mem_le_card (A := A) (fun z ↦ z - 1 ∈ B)
      omega
  · have hr_lt : ra < rb := by omega
    have hl_lt : lb < la := by omega
    rw [ite_eq_left hr_lt, ite_eq_left hl_lt]
    simpa [two_mul] using adjPairCount_le_two_mul_card A B

/-! ### 3. Admissibility and One-Dimensional Discrete Schwarz Rearrangement -/

/-- A function `v : ℤ → ℝ` vanishes at infinity if every strict positive superlevel set of `|v|` is
finite. -/
@[expose]
def IsLineVanishingAtInfty (v : ℤ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → {z : ℤ | t < |v z|}.Finite

theorem isLineVanishingAtInfty_def (v : ℤ → ℝ) :
    IsLineVanishingAtInfty v ↔ ∀ t : ℝ, 0 < t → {z : ℤ | t < |v z|}.Finite := Iff.rfl

@[simp]
theorem isLineVanishingAtInfty_zero : IsLineVanishingAtInfty 0 := by
  intro t ht
  have hempty : {z : ℤ | t < |(0 : ℤ → ℝ) z|} = ∅ := by
    ext z
    simp [ht.not_gt]
  rw [hempty]
  exact Set.finite_empty

/-- A profile `v : ℤ → ℝ` is admissible for one-dimensional Schwarz rearrangement if it is
nonnegative and vanishes at infinity. -/
@[expose]
def IsLineAdmissible (v : ℤ → ℝ) : Prop :=
  (∀ z : ℤ, 0 ≤ v z) ∧ IsLineVanishingAtInfty v

theorem isLineAdmissible_def (v : ℤ → ℝ) :
    IsLineAdmissible v ↔ (∀ z : ℤ, 0 ≤ v z) ∧ IsLineVanishingAtInfty v := Iff.rfl

@[simp]
theorem isLineAdmissible_zero : IsLineAdmissible 0 :=
  ⟨fun _ ↦ le_rfl, isLineVanishingAtInfty_zero⟩

/-- Pointwise nonnegativity of an admissible profile on `ℤ`. -/
theorem IsLineAdmissible.nonneg {v : ℤ → ℝ} (hv : IsLineAdmissible v) (z : ℤ) : 0 ≤ v z :=
  hv.1 z

/-- Vanishing at infinity of an admissible profile on `ℤ`. -/
theorem IsLineAdmissible.vanishingAtInfty {v : ℤ → ℝ} (hv : IsLineAdmissible v) :
    IsLineVanishingAtInfty v := hv.2

/-- Every strict positive superlevel set `{z : ℤ | t < v z}` of an admissible profile is finite. -/
theorem IsLineAdmissible.finite_superlevel {v : ℤ → ℝ} (hv : IsLineAdmissible v) {t : ℝ}
    (ht : 0 < t) : {z : ℤ | t < v z}.Finite :=
  (hv.2 t ht).subset fun z hz ↦ by
    simpa [abs_of_nonneg (hv.1 z)] using hz

/-- Every admissible profile on `ℤ` admits a nonnegative uniform upper bound. -/
theorem IsLineAdmissible.exists_upper_bound {v : ℤ → ℝ} (hv : IsLineAdmissible v) :
    ∃ M ≥ 0, ∀ z : ℤ, v z ≤ M := by
  classical
  let F := (hv.finite_superlevel zero_lt_one).toFinset
  have hsum_nonneg : 0 ≤ ∑ w ∈ F, v w := Finset.sum_nonneg fun w _ ↦ hv.nonneg w
  refine ⟨1 + ∑ w ∈ F, v w, by linarith, fun z ↦ ?_⟩
  by_cases hz : v z ≤ 1
  · linarith
  · push Not at hz
    have hzF : z ∈ F := (Set.Finite.mem_toFinset _).mpr hz
    have hle : v z ≤ ∑ w ∈ F, v w := Finset.single_le_sum (fun w _ ↦ hv.nonneg w) hzF
    linarith

/-- Every admissible profile on `ℤ` has bounded-above range. -/
theorem IsLineAdmissible.bddAbove_range {v : ℤ → ℝ} (hv : IsLineAdmissible v) :
    BddAbove (Set.range v) := by
  obtain ⟨M, _, hM⟩ := hv.exists_upper_bound
  exact ⟨M, by rintro _ ⟨z, rfl⟩; exact hM z⟩

/-- Every sequence `v ∈ ℓ^p(ℤ)` with `0 < p < ∞` vanishes at infinity. -/
theorem _root_.Memℓp.isLineVanishingAtInfty {v : ℤ → ℝ} {p : ℝ≥0∞} (hp₀ : 0 < p) (hp : p ≠ ⊤)
    (hv : Memℓp v p) : IsLineVanishingAtInfty v := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀.ne' hp
  have hsum : Summable fun z : ℤ ↦ ‖v z‖ ^ p.toReal := hv.summable hp_pos
  intro t ht
  have ht_pos : 0 < t ^ p.toReal := Real.rpow_pos_of_pos ht p.toReal
  have hfin : {z : ℤ | t ^ p.toReal ≤ ‖v z‖ ^ p.toReal}.Finite := by
    have hev := hsum.tendsto_cofinite_zero.eventually (Iio_mem_nhds ht_pos)
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset fun z hz ↦ not_lt.mpr hz
  refine hfin.subset fun z hz ↦ ?_
  rw [Set.mem_ofPred_eq, ← Real.norm_eq_abs] at hz
  exact (Real.rpow_lt_rpow ht.le hz hp_pos).le

/-- One-dimensional discrete Schwarz rearrangement `v* : ℤ → ℝ` with respect to the spiral ordering
`spiralEquiv`. -/
@[expose]
def lineSchwarzRearr (v : ℤ → ℝ) (z : ℤ) : ℝ :=
  sSup (insert (0 : ℝ)
    {t : ℝ | 0 < t ∧ (spiralEquiv.symm z : ℕ∞) < Set.encard {w : ℤ | t < v w}})

theorem lineSchwarzRearr_def (v : ℤ → ℝ) (z : ℤ) :
    lineSchwarzRearr v z =
      sSup (insert (0 : ℝ)
        {t : ℝ | 0 < t ∧ (spiralEquiv.symm z : ℕ∞) < Set.encard {w : ℤ | t < v w}}) := rfl

private def lineRearrSet (v : ℤ → ℝ) (z : ℤ) : Set ℝ :=
  insert (0 : ℝ) {t : ℝ | 0 < t ∧ (spiralEquiv.symm z : ℕ∞) < Set.encard {w : ℤ | t < v w}}

private lemma lineRearrSet_nonempty (v : ℤ → ℝ) (z : ℤ) : (lineRearrSet v z).Nonempty :=
  ⟨0, Set.mem_insert 0 _⟩

private lemma bddAbove_lineRearrSet {v : ℤ → ℝ} (hv : IsLineAdmissible v) (z : ℤ) :
    BddAbove (lineRearrSet v z) := by
  obtain ⟨M, hM0, hM⟩ := hv.exists_upper_bound
  refine ⟨M, ?_⟩
  rintro t (rfl | ⟨_, hcard⟩)
  · exact hM0
  · have hne : {w : ℤ | t < v w}.Nonempty :=
      Set.encard_pos.mp (pos_of_gt hcard)
    obtain ⟨w, hw⟩ := hne
    exact hw.le.trans (hM w)

@[simp, grind =]
theorem lineSchwarzRearr_zero : lineSchwarzRearr 0 = 0 := by
  ext z
  have hset : lineRearrSet 0 z = {0} := by
    ext t
    simp only [lineRearrSet, mem_insert_iff, Set.mem_ofPred_eq, Pi.zero_apply, mem_singleton_iff,
      or_iff_left_iff_imp]
    rintro ⟨ht, hcard⟩
    have hempty : {w : ℤ | t < 0} = ∅ := by ext w; simp [ht.not_gt]
    simp [hempty] at hcard
  change sSup (lineRearrSet 0 z) = 0
  simp [hset]

/-- The discrete Schwarz rearrangement of an admissible profile is nonnegative. -/
theorem lineSchwarzRearr_nonneg {v : ℤ → ℝ} (hv : IsLineAdmissible v) (z : ℤ) :
    0 ≤ lineSchwarzRearr v z :=
  le_csSup (bddAbove_lineRearrSet hv z) (Set.mem_insert 0 _)

/-- Superlevel threshold characterization of `lineSchwarzRearr`: for `t ≥ 0`, `t < v*(z)` holds if
and only if strictly more than `spiralEquiv.symm z` lattice points satisfy `t < v(w)`. -/
theorem lt_lineSchwarzRearr_iff {v : ℤ → ℝ} (hv : IsLineAdmissible v) {t : ℝ} (ht : 0 ≤ t)
    (z : ℤ) :
    t < lineSchwarzRearr v z ↔
      (spiralEquiv.symm z : ℕ∞) < Set.encard {w : ℤ | t < v w} := by
  change t < sSup (lineRearrSet v z) ↔ _
  rw [lt_csSup_iff (bddAbove_lineRearrSet hv z) (lineRearrSet_nonempty v z)]
  constructor
  · rintro ⟨s, rfl | ⟨hs0, hscard⟩, hts⟩
    · linarith
    · exact hscard.trans_le (Set.encard_le_encard fun w hw ↦ hts.trans hw)
  · intro hcard
    set k := spiralEquiv.symm z
    have hk1 : ((k + 1 : ℕ) : ℕ∞) ≤ Set.encard {w : ℤ | t < v w} := by
      generalize Set.encard {w : ℤ | t < v w} = N at hcard
      cases N with
      | top => simp
      | coe m => exact Nat.cast_le.mpr (Nat.lt_iff_add_one_le.mp (Nat.cast_lt.mp hcard))
    obtain ⟨S, hS_sub, hS_card⟩ := Set.exists_subset_encard_eq hk1
    have hS_fin : S.Finite := Set.finite_of_encard_eq_coe hS_card
    let F := hS_fin.toFinset
    have hF_card : F.card = k + 1 := by
      have hcast : (F.card : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := by
        rw [← hS_fin.encard_eq_coe_toFinset_card, hS_card]
      exact Nat.cast_injective hcast
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
    let m := F.inf' hF_ne v
    have htm : t < m := (Finset.lt_inf'_iff hF_ne).mpr fun w hw ↦
      hS_sub ((hS_fin.mem_toFinset).mp hw)
    refine ⟨(t + m) / 2, Or.inr ⟨by linarith, ?_⟩, by linarith⟩
    have hF_sub : (F : Set ℤ) ⊆ {w : ℤ | (t + m) / 2 < v w} := by
      intro w hw
      have hwF : w ∈ F := Finset.mem_coe.mp hw
      have hmw : m ≤ v w := Finset.inf'_le v hwF
      simp only [Set.mem_ofPred_eq]
      linarith
    have hle : ((k + 1 : ℕ) : ℕ∞) ≤ Set.encard {w : ℤ | (t + m) / 2 < v w} := by
      calc
        ((k + 1 : ℕ) : ℕ∞) = (F.card : ℕ∞) := by rw [hF_card]
        _ = (F : Set ℤ).encard := (Set.encard_coe_eq_coe_finsetCard F).symm
        _ ≤ Set.encard {w : ℤ | (t + m) / 2 < v w} := Set.encard_le_encard hF_sub
    exact (Nat.cast_lt.mpr (Nat.lt_succ_self k)).trans_le hle

private lemma encard_natCast_lt (N : ℕ∞) : ({n : ℕ | (n : ℕ∞) < N}).encard = N := by
  cases N with
  | top => simp
  | coe m =>
    have hset : {n : ℕ | (n : ℕ∞) < (m : ℕ)} = (Finset.range m : Set ℕ) := by
      ext n
      simp
    rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- Superlevel equimeasurability: for every `t ≥ 0`, `lineSchwarzRearr v` and `v` have superlevel
sets of equal extended cardinality. -/
theorem encard_lt_lineSchwarzRearr {v : ℤ → ℝ} (hv : IsLineAdmissible v) {t : ℝ} (ht : 0 ≤ t) :
    Set.encard {z : ℤ | t < lineSchwarzRearr v z} = Set.encard {w : ℤ | t < v w} := by
  set N := Set.encard {w : ℤ | t < v w}
  have hpre : {z : ℤ | t < lineSchwarzRearr v z} =
      spiralEquiv.symm ⁻¹' {n : ℕ | (n : ℕ∞) < N} := by
    ext z
    simp [lt_lineSchwarzRearr_iff hv ht z, N]
  rw [hpre, Set.encard_preimage_of_bijective spiralEquiv.symm.bijective, encard_natCast_lt]

private lemma superlevel_lineSchwarzRearr_eq_spiralInitialFinset {v : ℤ → ℝ}
    (hv : IsLineAdmissible v) {t : ℝ} (ht : 0 < t) :
    {z : ℤ | t < lineSchwarzRearr v z} =
      (spiralInitialFinset (hv.finite_superlevel ht).toFinset.card : Set ℤ) := by
  ext z
  rw [Set.mem_ofPred_eq, lt_lineSchwarzRearr_iff hv ht.le z,
    (hv.finite_superlevel ht).encard_eq_coe_toFinset_card, Nat.cast_lt, Finset.mem_coe,
    mem_spiralInitialFinset]

/-- Discrete Schwarz rearrangement preserves admissibility. -/
theorem IsLineAdmissible.lineSchwarzRearr {v : ℤ → ℝ} (hv : IsLineAdmissible v) :
    IsLineAdmissible (LatticeSobolev.lineSchwarzRearr v) := by
  refine ⟨fun z ↦ lineSchwarzRearr_nonneg hv z, fun t ht ↦ ?_⟩
  have hset : {z : ℤ | t < |LatticeSobolev.lineSchwarzRearr v z|} =
      {z : ℤ | t < LatticeSobolev.lineSchwarzRearr v z} := by
    ext z
    simp [abs_of_nonneg (lineSchwarzRearr_nonneg hv z)]
  rw [hset, ← Set.encard_lt_top_iff, encard_lt_lineSchwarzRearr hv ht.le]
  exact (hv.finite_superlevel ht).encard_lt_top

/-- `lineSchwarzRearr v` is antitone along the spiral rank `spiralEquiv.symm`. -/
theorem lineSchwarzRearr_antitone_spiral {v : ℤ → ℝ} (hv : IsLineAdmissible v) {z₁ z₂ : ℤ}
    (hz : spiralEquiv.symm z₁ ≤ spiralEquiv.symm z₂) :
    lineSchwarzRearr v z₂ ≤ lineSchwarzRearr v z₁ := by
  by_contra! hlt
  have ht0 : 0 ≤ lineSchwarzRearr v z₁ := lineSchwarzRearr_nonneg hv z₁
  have hcard := (lt_lineSchwarzRearr_iff hv ht0 z₂).mp hlt
  have hcard₁ : (spiralEquiv.symm z₁ : ℕ∞) < Set.encard {w : ℤ | lineSchwarzRearr v z₁ < v w} :=
    (Nat.cast_le.mpr hz).trans_lt hcard
  exact lt_irrefl _ ((lt_lineSchwarzRearr_iff hv ht0 z₁).mpr hcard₁)

/-- Order monotonicity of one-dimensional discrete Schwarz rearrangement on admissible profiles. -/
theorem lineSchwarzRearr_mono {v w : ℤ → ℝ} (hv : IsLineAdmissible v) (hw : IsLineAdmissible w)
    (hvw : ∀ z : ℤ, v z ≤ w z) (z : ℤ) :
    lineSchwarzRearr v z ≤ lineSchwarzRearr w z := by
  by_contra! hlt
  have ht0 : 0 ≤ lineSchwarzRearr w z := lineSchwarzRearr_nonneg hw z
  have hcard := (lt_lineSchwarzRearr_iff hv ht0 z).mp hlt
  have hcard_w : (spiralEquiv.symm z : ℕ∞) < Set.encard {u : ℤ | lineSchwarzRearr w z < w u} :=
    hcard.trans_le (Set.encard_le_encard fun u hu ↦ hu.trans_le (hvw u))
  exact lt_irrefl _ ((lt_lineSchwarzRearr_iff hw ht0 z).mpr hcard_w)

/-- A profile `v : ℤ → ℝ` is Schwarz-symmetric on `ℤ` if it is admissible and fixed by
`lineSchwarzRearr`. -/
@[expose]
def IsLineSchwarzSymmetric (v : ℤ → ℝ) : Prop :=
  IsLineAdmissible v ∧ lineSchwarzRearr v = v

theorem isLineSchwarzSymmetric_def (v : ℤ → ℝ) :
    IsLineSchwarzSymmetric v ↔ IsLineAdmissible v ∧ lineSchwarzRearr v = v := Iff.rfl

/-- A profile `v : ℤ → ℝ` is Schwarz-symmetric on `ℤ` if and only if it is admissible and antitone
along the spiral rank `spiralEquiv.symm`. -/
theorem isLineSchwarzSymmetric_iff (v : ℤ → ℝ) :
    IsLineSchwarzSymmetric v ↔
      IsLineAdmissible v ∧
        ∀ z₁ z₂ : ℤ, spiralEquiv.symm z₁ ≤ spiralEquiv.symm z₂ → v z₂ ≤ v z₁ := by
  constructor
  · rintro ⟨hv, heq⟩
    refine ⟨hv, fun z₁ z₂ hz ↦ ?_⟩
    simpa [heq] using lineSchwarzRearr_antitone_spiral hv hz
  · rintro ⟨hv, hanti⟩
    refine ⟨hv, funext fun z ↦ le_antisymm ?_ ?_⟩
    · by_contra! hlt
      have hvz0 : 0 ≤ v z := hv.nonneg z
      have hcard := (lt_lineSchwarzRearr_iff hv hvz0 z).mp hlt
      have hnot_sub : ¬ {w : ℤ | v z < v w} ⊆ spiralInitialFinset (spiralEquiv.symm z) := by
        intro hsub
        have hle := (Set.encard_le_encard hsub).trans_eq
          ((Set.encard_coe_eq_coe_finsetCard _).trans
            (congrArg Nat.cast (card_spiralInitialFinset _)))
        exact not_le_of_gt hcard hle
      obtain ⟨w, hw_gt, hw_not⟩ := Set.not_subset.mp hnot_sub
      rw [Finset.mem_coe, mem_spiralInitialFinset, not_lt] at hw_not
      exact not_le_of_gt hw_gt (hanti z w hw_not)
    · by_contra! hlt
      have hr0 : 0 ≤ lineSchwarzRearr v z := lineSchwarzRearr_nonneg hv z
      set k := spiralEquiv.symm z
      have hsub : (spiralInitialFinset (k + 1) : Set ℤ) ⊆
          {w : ℤ | lineSchwarzRearr v z < v w} := by
        intro w hw
        rw [Finset.mem_coe, mem_spiralInitialFinset] at hw
        have hle : spiralEquiv.symm w ≤ k := Nat.lt_succ_iff.mp hw
        exact hlt.trans_le (hanti w z hle)
      have hcard : (k : ℕ∞) < Set.encard {w : ℤ | lineSchwarzRearr v z < v w} := by
        have hle := Set.encard_le_encard hsub
        rw [Set.encard_coe_eq_coe_finsetCard, card_spiralInitialFinset] at hle
        exact (Nat.cast_lt.mpr (Nat.lt_succ_self k)).trans_le hle
      exact lt_irrefl _ ((lt_lineSchwarzRearr_iff hv hr0 z).mpr hcard)

/-- The discrete Schwarz rearrangement of any admissible profile is Schwarz-symmetric. -/
theorem isLineSchwarzSymmetric_lineSchwarzRearr {v : ℤ → ℝ} (hv : IsLineAdmissible v) :
    IsLineSchwarzSymmetric (lineSchwarzRearr v) :=
  (isLineSchwarzSymmetric_iff _).mpr
    ⟨hv.lineSchwarzRearr, fun _ _ hz ↦ lineSchwarzRearr_antitone_spiral hv hz⟩

/-- Idempotence of one-dimensional discrete Schwarz rearrangement on admissible profiles. -/
@[simp, grind =]
theorem lineSchwarzRearr_idem {v : ℤ → ℝ} (hv : IsLineAdmissible v) :
    lineSchwarzRearr (lineSchwarzRearr v) = lineSchwarzRearr v :=
  (isLineSchwarzSymmetric_lineSchwarzRearr hv).2

/-! ### 4. Positive-Support Bijection and Cavalieri Identities -/

/-- Positive-level equimeasurability: for every `t > 0`, `lineSchwarzRearr v` and `v` attain the
exact value `t` the same number of times. -/
theorem encard_eq_lineSchwarzRearr {v : ℤ → ℝ} (hv : IsLineAdmissible v) {t : ℝ} (ht : 0 < t) :
    Set.encard {z : ℤ | lineSchwarzRearr v z = t} = Set.encard {w : ℤ | v w = t} := by
  classical
  have ht2 : 0 < t / 2 := half_pos ht
  have hvr : IsLineAdmissible (lineSchwarzRearr v) := hv.lineSchwarzRearr
  let F₁ := (hvr.finite_superlevel ht2).toFinset
  let F₂ := (hv.finite_superlevel ht2).toFinset
  let V := (F₁.image (lineSchwarzRearr v) ∪ F₂.image v).filter (· < t)
  let s : ℝ := if hV : V.Nonempty then max (t / 2) ((V.max' hV + t) / 2) else t / 2
  have hs_ge : t / 2 ≤ s := by
    dsimp [s]
    split_ifs with hV
    · exact le_max_left _ _
    · exact le_rfl
  have hs_pos : 0 < s := ht2.trans_le hs_ge
  have hs_lt : s < t := by
    dsimp [s]
    split_ifs with hV
    · have hmax_lt : V.max' hV < t := (Finset.mem_filter.mp (Finset.max'_mem V hV)).2
      exact max_lt (by linarith) (by linarith)
    · linarith
  have hgap₁ : {z : ℤ | s < lineSchwarzRearr v z} = {z : ℤ | t ≤ lineSchwarzRearr v z} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hsz ↦ ?_, fun htz ↦ hs_lt.trans_le htz⟩
    by_contra! hlt
    have hzF₁ : z ∈ F₁ := (Set.Finite.mem_toFinset _).mpr (hs_ge.trans_lt hsz)
    have hmemV : lineSchwarzRearr v z ∈ V :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hzF₁), hlt⟩
    have hV : V.Nonempty := ⟨_, hmemV⟩
    have hle_max : lineSchwarzRearr v z ≤ V.max' hV := Finset.le_max' V _ hmemV
    have hs_def : max (t / 2) ((V.max' hV + t) / 2) = s := by simp [s, hV]
    have hmid_le : (V.max' hV + t) / 2 ≤ s := hs_def ▸ le_max_right _ _
    linarith
  have hgap₂ : {w : ℤ | s < v w} = {w : ℤ | t ≤ v w} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hsw ↦ ?_, fun htw ↦ hs_lt.trans_le htw⟩
    by_contra! hlt
    have hwF₂ : w ∈ F₂ := (Set.Finite.mem_toFinset _).mpr (hs_ge.trans_lt hsw)
    have hmemV : v w ∈ V :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hwF₂), hlt⟩
    have hV : V.Nonempty := ⟨_, hmemV⟩
    have hle_max : v w ≤ V.max' hV := Finset.le_max' V _ hmemV
    have hs_def : max (t / 2) ((V.max' hV + t) / 2) = s := by simp [s, hV]
    have hmid_le : (V.max' hV + t) / 2 ≤ s := hs_def ▸ le_max_right _ _
    linarith
  have hge_eq : Set.encard {z : ℤ | t ≤ lineSchwarzRearr v z} = Set.encard {w : ℤ | t ≤ v w} := by
    rw [← hgap₁, ← hgap₂]
    exact encard_lt_lineSchwarzRearr hv hs_pos.le
  have hdecomp : ∀ f : ℤ → ℝ, {u : ℤ | t ≤ f u} = {u : ℤ | f u = t} ∪ {u : ℤ | t < f u} := by
    intro f
    ext u
    simp [le_iff_eq_or_lt, eq_comm]
  have hdisj : ∀ f : ℤ → ℝ, Disjoint {u : ℤ | f u = t} {u : ℤ | t < f u} := by
    intro f
    refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
    simp only [Set.mem_ofPred_eq] at hu1 hu2
    linarith
  rw [hdecomp (lineSchwarzRearr v), hdecomp v, Set.encard_union_eq (hdisj _),
    Set.encard_union_eq (hdisj _), encard_lt_lineSchwarzRearr hv ht.le] at hge_eq
  exact ENat.add_left_injective_of_ne_top (hv.finite_superlevel ht).encard_lt_top.ne hge_eq

/-- Existence of a bijection between the strict positive supports of `v` and `lineSchwarzRearr v`
preserving pointwise values. -/
theorem exists_posSupport_equiv_lineSchwarzRearr {v : ℤ → ℝ} (hv : IsLineAdmissible v) :
    ∃ e : {w : ℤ // 0 < v w} ≃ {z : ℤ // 0 < lineSchwarzRearr v z},
      ∀ w, lineSchwarzRearr v (e w) = v w := by
  classical
  let A := {w : ℤ // 0 < v w}
  let B := {z : ℤ // 0 < lineSchwarzRearr v z}
  let p : A → ℝ := fun w ↦ v w.val
  let q : B → ℝ := fun z ↦ lineSchwarzRearr v z.val
  have hvr : IsLineAdmissible (lineSchwarzRearr v) := hv.lineSchwarzRearr
  have hfiber : ∀ t : ℝ, Nonempty ({w : A // p w = t} ≃ {z : B // q z = t}) := by
    intro t
    by_cases ht : 0 < t
    · have hfin_v : {w : ℤ | v w = t}.Finite :=
        (hv.finite_superlevel (half_pos ht)).subset fun w hw ↦ by
          simp only [Set.mem_ofPred_eq] at hw ⊢
          linarith
      have hfin_r : {z : ℤ | lineSchwarzRearr v z = t}.Finite :=
        (hvr.finite_superlevel (half_pos ht)).subset fun z hz ↦ by
          simp only [Set.mem_ofPred_eq] at hz ⊢
          linarith
      have hcard_eq : hfin_v.toFinset.card = hfin_r.toFinset.card := by
        have hcast : (hfin_v.toFinset.card : ℕ∞) = (hfin_r.toFinset.card : ℕ∞) := by
          rw [← hfin_v.encard_eq_coe_toFinset_card, ← hfin_r.encard_eq_coe_toFinset_card,
            encard_eq_lineSchwarzRearr hv ht]
        exact Nat.cast_injective hcast
      let eA : {w : A // p w = t} ≃ {w : ℤ // w ∈ hfin_v.toFinset} :=
        { toFun := fun x ↦ ⟨x.val.val, hfin_v.mem_toFinset.mpr x.property⟩
          invFun := fun y ↦
            have hy : v y.val = t := hfin_v.mem_toFinset.mp y.property
            ⟨⟨y.val, lt_of_lt_of_eq ht hy.symm⟩, hy⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      let eB : {z : B // q z = t} ≃ {z : ℤ // z ∈ hfin_r.toFinset} :=
        { toFun := fun x ↦ ⟨x.val.val, hfin_r.mem_toFinset.mpr x.property⟩
          invFun := fun y ↦
            have hy : lineSchwarzRearr v y.val = t := hfin_r.mem_toFinset.mp y.property
            ⟨⟨y.val, lt_of_lt_of_eq ht hy.symm⟩, hy⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      exact ⟨eA.trans ((Finset.equivOfCardEq hcard_eq).trans eB.symm)⟩
    · have hemptyA : IsEmpty {w : A // p w = t} :=
        ⟨fun x ↦ ht (lt_of_lt_of_eq x.val.property x.property)⟩
      have hemptyB : IsEmpty {z : B // q z = t} :=
        ⟨fun x ↦ ht (lt_of_lt_of_eq x.val.property x.property)⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
  let ef : ∀ t : ℝ, {w : A // p w = t} ≃ {z : B // q z = t} := fun t ↦ (hfiber t).some
  let e : A ≃ B :=
    (Equiv.sigmaFiberEquiv p).symm.trans
      ((Equiv.sigmaCongrRight ef).trans (Equiv.sigmaFiberEquiv q))
  refine ⟨e, fun w ↦ ?_⟩
  exact (ef (p w) ⟨w, rfl⟩).property

private lemma support_comp_lineSchwarzRearr_subset {α : Type*} [Zero α] {v : ℤ → ℝ}
    (hv : IsLineAdmissible v) {g : ℝ → α} (hg0 : g 0 = 0) :
    Function.support (fun z : ℤ ↦ g (lineSchwarzRearr v z)) ⊆
      {z : ℤ | 0 < lineSchwarzRearr v z} := by
  intro z hz
  rw [Function.mem_support] at hz
  exact lt_of_le_of_ne (lineSchwarzRearr_nonneg hv z) fun h0 ↦ hz (h0 ▸ hg0)

private lemma support_comp_subset {α : Type*} [Zero α] {v : ℤ → ℝ} (hv : IsLineAdmissible v)
    {g : ℝ → α} (hg0 : g 0 = 0) :
    Function.support (fun w : ℤ ↦ g (v w)) ⊆ {w : ℤ | 0 < v w} := by
  intro w hw
  rw [Function.mem_support] at hw
  exact lt_of_le_of_ne (hv.nonneg w) fun h0 ↦ hw (h0 ▸ hg0)

/-- Extended-nonnegative Cavalieri identity: composing an admissible profile with any function
`g : ℝ → ℝ≥0∞` satisfying `g 0 = 0` preserves the lattice sum over `ℤ`. -/
theorem tsum_ennreal_comp_lineSchwarzRearr {v : ℤ → ℝ} (hv : IsLineAdmissible v)
    (g : ℝ → ℝ≥0∞) (hg0 : g 0 = 0) :
    ∑' z : ℤ, g (lineSchwarzRearr v z) = ∑' z : ℤ, g (v z) := by
  obtain ⟨e, he⟩ := exists_posSupport_equiv_lineSchwarzRearr hv
  rw [← tsum_subtype_eq_of_support_subset (support_comp_lineSchwarzRearr_subset hv hg0),
    ← tsum_subtype_eq_of_support_subset (support_comp_subset hv hg0)]
  refine (e.tsum_eq
    fun z : {z : ℤ // 0 < lineSchwarzRearr v z} ↦ g (lineSchwarzRearr v z.val)).symm.trans ?_
  exact tsum_congr fun w ↦ congrArg g (he w)

/-- Summability equivalence under discrete Schwarz rearrangement for any real-valued function `g`
with `g 0 = 0`. -/
theorem summable_comp_lineSchwarzRearr_iff {v : ℤ → ℝ} (hv : IsLineAdmissible v) {g : ℝ → ℝ}
    (hg0 : g 0 = 0) :
    Summable (fun z : ℤ ↦ g (lineSchwarzRearr v z)) ↔ Summable (fun z : ℤ ↦ g (v z)) := by
  obtain ⟨e, he⟩ := exists_posSupport_equiv_lineSchwarzRearr hv
  have hr_iff : Summable (fun z : ℤ ↦ g (lineSchwarzRearr v z)) ↔
      Summable (fun z : {z : ℤ // 0 < lineSchwarzRearr v z} ↦ g (lineSchwarzRearr v z.val)) :=
    (Subtype.val_injective.summable_iff (by
      intro z hz
      by_contra hne
      exact hz ⟨⟨z, support_comp_lineSchwarzRearr_subset hv hg0 hne⟩, rfl⟩)).symm
  have hv_iff : Summable (fun w : ℤ ↦ g (v w)) ↔
      Summable (fun w : {w : ℤ // 0 < v w} ↦ g (v w.val)) :=
    (Subtype.val_injective.summable_iff (by
      intro w hw
      by_contra hne
      exact hw ⟨⟨w, support_comp_subset hv hg0 hne⟩, rfl⟩)).symm
  rw [hr_iff, hv_iff, ← e.summable_iff]
  exact summable_congr fun w ↦ congrArg g (he w)

/-- Real-valued Cavalieri identity: composing an admissible profile with any `g : ℝ → ℝ` satisfying
`g 0 = 0` preserves the unconditionally summed lattice series `∑' z : ℤ, ...`. -/
theorem tsum_comp_lineSchwarzRearr {v : ℤ → ℝ} (hv : IsLineAdmissible v) {g : ℝ → ℝ}
    (hg0 : g 0 = 0) :
    ∑' z : ℤ, g (lineSchwarzRearr v z) = ∑' z : ℤ, g (v z) := by
  obtain ⟨e, he⟩ := exists_posSupport_equiv_lineSchwarzRearr hv
  rw [← tsum_subtype_eq_of_support_subset (support_comp_lineSchwarzRearr_subset hv hg0),
    ← tsum_subtype_eq_of_support_subset (support_comp_subset hv hg0)]
  refine (e.tsum_eq
    fun z : {z : ℤ // 0 < lineSchwarzRearr v z} ↦ g (lineSchwarzRearr v z.val)).symm.trans ?_
  exact tsum_congr fun w ↦ congrArg g (he w)

/-- Discrete Schwarz rearrangement preserves `ℓ^p(ℤ)` membership for all `0 < p ≤ ∞`. -/
theorem memℓp_lineSchwarzRearr_iff {v : ℤ → ℝ} (hv : IsLineAdmissible v) {p : ℝ≥0∞}
    (hp : 0 < p) :
    Memℓp (lineSchwarzRearr v) p ↔ Memℓp v p := by
  by_cases htop : p = ⊤
  · subst htop
    rw [memℓp_infty_iff, memℓp_infty_iff]
    have hb_r : BddAbove (Set.range fun z : ℤ ↦ ‖lineSchwarzRearr v z‖) := by
      obtain ⟨M, _, hM⟩ := hv.lineSchwarzRearr.exists_upper_bound
      exact ⟨M, by
        rintro _ ⟨z, rfl⟩
        simpa [abs_of_nonneg (lineSchwarzRearr_nonneg hv z)] using hM z⟩
    have hb_v : BddAbove (Set.range fun z : ℤ ↦ ‖v z‖) := by
      obtain ⟨M, _, hM⟩ := hv.exists_upper_bound
      exact ⟨M, by
        rintro _ ⟨z, rfl⟩
        simpa [abs_of_nonneg (hv.nonneg z)] using hM z⟩
    exact iff_of_true hb_r hb_v
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' htop
    rw [memℓp_gen_iff hp_pos, memℓp_gen_iff hp_pos]
    exact summable_comp_lineSchwarzRearr_iff hv
      (g := fun x : ℝ ↦ ‖x‖ ^ p.toReal) (by simp [Real.zero_rpow hp_pos.ne'])

/-- Discrete Schwarz rearrangement preserves the `ℓ^p(ℤ)` norm for all `0 < p ≤ ∞`. -/
theorem norm_lp_lineSchwarzRearr_eq {v : ℤ → ℝ} (hv : IsLineAdmissible v) {p : ℝ≥0∞}
    (hp : 0 < p) (hvp : Memℓp v p) :
    ‖(⟨lineSchwarzRearr v, (memℓp_lineSchwarzRearr_iff hv hp).mpr hvp⟩ :
        lp (fun _ : ℤ ↦ ℝ) p)‖ =
      ‖(⟨v, hvp⟩ : lp (fun _ : ℤ ↦ ℝ) p)‖ := by
  by_cases htop : p = ⊤
  · subst htop
    rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup]
    simp only [lp.coe_mk, Real.norm_eq_abs]
    have hcongr_r : (fun z : ℤ ↦ |lineSchwarzRearr v z|) = lineSchwarzRearr v :=
      funext fun z ↦ abs_of_nonneg (lineSchwarzRearr_nonneg hv z)
    have hcongr_v : (fun z : ℤ ↦ |v z|) = v :=
      funext fun z ↦ abs_of_nonneg (hv.nonneg z)
    rw [hcongr_r, hcongr_v]
    apply le_antisymm
    · refine ciSup_le fun z ↦ ?_
      have hM0 : 0 ≤ ⨆ w : ℤ, v w :=
        (hv.nonneg 0).trans (le_ciSup hv.bddAbove_range (0 : ℤ))
      by_contra! hlt
      have hcard := (lt_lineSchwarzRearr_iff hv hM0 z).mp hlt
      have hempty : {w : ℤ | (⨆ u : ℤ, v u) < v w} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact le_ciSup hv.bddAbove_range w
      simp [hempty] at hcard
    · refine ciSup_le fun w ↦ ?_
      have hle0 : v w ≤ lineSchwarzRearr v 0 := by
        by_contra! hlt
        have hr0 : 0 ≤ lineSchwarzRearr v 0 := lineSchwarzRearr_nonneg hv 0
        have hpos : (0 : ℕ∞) < Set.encard {u : ℤ | lineSchwarzRearr v 0 < v u} :=
          Set.encard_pos.mpr ⟨w, hlt⟩
        have hcard : (spiralEquiv.symm (0 : ℤ) : ℕ∞) <
            Set.encard {u : ℤ | lineSchwarzRearr v 0 < v u} := by
          simpa using hpos
        exact lt_irrefl _ ((lt_lineSchwarzRearr_iff hv hr0 0).mpr hcard)
      exact hle0.trans (le_ciSup hv.lineSchwarzRearr.bddAbove_range (0 : ℤ))
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' htop
    rw [lp.norm_eq_tsum_rpow hp_pos, lp.norm_eq_tsum_rpow hp_pos]
    congr 1
    exact tsum_comp_lineSchwarzRearr hv
      (g := fun x : ℝ ↦ ‖x‖ ^ p.toReal) (by simp [Real.zero_rpow hp_pos.ne'])

/-! ### 5. One-Dimensional Hardy–Littlewood and Discrete Pólya–Szegő Inequalities -/

private def indGt (a t : ℝ) : ℝ≥0∞ :=
  (Set.Iio a).indicator (fun _ ↦ (1 : ℝ≥0∞)) t

private lemma measurable_indGt (a : ℝ) : Measurable (indGt a) :=
  measurable_const.indicator measurableSet_Iio

private lemma setLIntegral_indGt (a : ℝ) :
    ∫⁻ t in Set.Ioi (0 : ℝ), indGt a t = ENNReal.ofReal a := by
  unfold indGt
  rw [lintegral_indicator measurableSet_Iio, setLIntegral_const, one_mul,
    Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo, sub_zero]

private lemma tsum_ofReal_mul_eq_setLIntegral {u w : ℤ → ℝ} (hu : ∀ z : ℤ, 0 ≤ u z) :
    ∑' z : ℤ, ENNReal.ofReal (u z * w z) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ),
        ∑' z : ℤ, indGt (u z) s * indGt (w z) t := by
  have hterm : ∀ z : ℤ,
      ENNReal.ofReal (u z * w z) =
        ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), indGt (u z) s * indGt (w z) t := by
    intro z
    rw [ENNReal.ofReal_mul (hu z), ← setLIntegral_indGt (u z), ← setLIntegral_indGt (w z),
      ← lintegral_mul_const _ (measurable_indGt (u z))]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun s _ ↦ ?_)
    rw [lintegral_const_mul _ (measurable_indGt (w z))]
  simp_rw [hterm]
  rw [← lintegral_tsum]
  · refine setLIntegral_congr_fun measurableSet_Ioi (fun s _ ↦ ?_)
    rw [← lintegral_tsum]
    intro z
    exact ((measurable_indGt (w z)).const_mul _).aemeasurable
  · intro z
    have h_inner : (fun s : ℝ ↦ ∫⁻ t in Set.Ioi (0 : ℝ), indGt (u z) s * indGt (w z) t) =
        fun s : ℝ ↦ indGt (u z) s * ENNReal.ofReal (w z) := by
      ext s
      rw [lintegral_const_mul _ (measurable_indGt (w z)), setLIntegral_indGt]
    rw [h_inner]
    exact ((measurable_indGt (u z)).mul_const _).aemeasurable

private lemma tsum_indGt_mul_eq_card_inter {u w : ℤ → ℝ} {s t : ℝ}
    {A B : Finset ℤ} (hA : ∀ z : ℤ, z ∈ A ↔ s < u z) (hB : ∀ z : ℤ, z ∈ B ↔ t < w z) :
    (∑' z : ℤ, indGt (u z) s * indGt (w z) t) = ((A ∩ B).card : ℝ≥0∞) := by
  classical
  have hval : ∀ z : ℤ,
      indGt (u z) s * indGt (w z) t = if z ∈ A ∩ B then (1 : ℝ≥0∞) else 0 := by
    intro z
    unfold indGt
    by_cases hzA : s < u z <;> by_cases hzB : t < w z
    · have hz : z ∈ A ∩ B := Finset.mem_inter.mpr ⟨(hA z).mpr hzA, (hB z).mpr hzB⟩
      simp [Set.indicator_of_mem, hzA, hzB, hz]
    · have hz : z ∉ A ∩ B := fun hm ↦ hzB ((hB z).mp (Finset.mem_inter.mp hm).2)
      simp [Set.indicator_of_notMem, hzB, hz]
    · have hz : z ∉ A ∩ B := fun hm ↦ hzA ((hA z).mp (Finset.mem_inter.mp hm).1)
      simp [Set.indicator_of_notMem, hzA, hz]
    · have hz : z ∉ A ∩ B := fun hm ↦ hzA ((hA z).mp (Finset.mem_inter.mp hm).1)
      simp [Set.indicator_of_notMem, hzA, hz]
  simp_rw [hval]
  rw [tsum_eq_sum (s := A ∩ B) (fun z hz ↦ ite_eq_right hz)]
  rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_one]

/-- Extended-nonnegative one-dimensional discrete Hardy–Littlewood rearrangement inequality on `ℤ`:
for admissible profiles `v, w : ℤ → ℝ` (nonnegative and vanishing at infinity), discrete Schwarz
rearrangement never decreases the `[0, ∞]`-valued inner product
`∑' z : ℤ, ENNReal.ofReal (v z * w z)`. -/
theorem tsum_ofReal_mul_le_tsum_lineSchwarzRearr_mul {v w : ℤ → ℝ}
    (hv : IsLineAdmissible v) (hw : IsLineAdmissible w) :
    (∑' z : ℤ, ENNReal.ofReal (v z * w z)) ≤
      ∑' z : ℤ, ENNReal.ofReal (lineSchwarzRearr v z * lineSchwarzRearr w z) := by
  rw [tsum_ofReal_mul_eq_setLIntegral hv.nonneg,
    tsum_ofReal_mul_eq_setLIntegral (fun z ↦ lineSchwarzRearr_nonneg hv z)]
  refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
  refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
  let A := (hv.finite_superlevel hs).toFinset
  let B := (hw.finite_superlevel ht).toFinset
  have hA : ∀ z : ℤ, z ∈ A ↔ s < v z := fun z ↦ Set.Finite.mem_toFinset _
  have hB : ∀ z : ℤ, z ∈ B ↔ t < w z := fun z ↦ Set.Finite.mem_toFinset _
  have hAr : ∀ z : ℤ, z ∈ spiralInitialFinset A.card ↔ s < lineSchwarzRearr v z := by
    intro z
    have hsup := superlevel_lineSchwarzRearr_eq_spiralInitialFinset hv hs
    have hmem := Set.ext_iff.mp hsup z
    simpa [A] using hmem.symm
  have hBr : ∀ z : ℤ, z ∈ spiralInitialFinset B.card ↔ t < lineSchwarzRearr w z := by
    intro z
    have hsup := superlevel_lineSchwarzRearr_eq_spiralInitialFinset hw ht
    have hmem := Set.ext_iff.mp hsup z
    simpa [B] using hmem.symm
  rw [tsum_indGt_mul_eq_card_inter hA hB, tsum_indGt_mul_eq_card_inter hAr hBr]
  exact Nat.cast_le.mpr (card_inter_le_spiralInitialFinset A B)

/-- Factored `[0, ∞]` form of the one-dimensional discrete Hardy–Littlewood rearrangement
inequality on `ℤ` for admissible profiles `v, w : ℤ → ℝ`. -/
theorem tsum_ofReal_mul_ofReal_le_tsum_lineSchwarzRearr_mul {v w : ℤ → ℝ}
    (hv : IsLineAdmissible v) (hw : IsLineAdmissible w) :
    (∑' z : ℤ, ENNReal.ofReal (v z) * ENNReal.ofReal (w z)) ≤
      ∑' z : ℤ, ENNReal.ofReal (lineSchwarzRearr v z) * ENNReal.ofReal (lineSchwarzRearr w z) := by
  simpa only [← ENNReal.ofReal_mul (hv.nonneg _),
    ← ENNReal.ofReal_mul (lineSchwarzRearr_nonneg hv _)] using
    tsum_ofReal_mul_le_tsum_lineSchwarzRearr_mul hv hw

private lemma summable_sq_of_memℓp_two {v : ℤ → ℝ} (hv2 : Memℓp v 2) :
    Summable (fun z : ℤ ↦ (v z) ^ 2) := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hs := hv2.summable h2
  have hcongr : (fun z : ℤ ↦ ‖v z‖ ^ (2 : ℝ≥0∞).toReal) = fun z : ℤ ↦ (v z) ^ 2 := by
    ext z
    have htr : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [htr, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rwa [hcongr] at hs

private lemma summable_mul_of_memℓp_two {v w : ℤ → ℝ} (hv2 : Memℓp v 2) (hw2 : Memℓp w 2) :
    Summable (fun z : ℤ ↦ v z * w z) := by
  have hsv := summable_sq_of_memℓp_two hv2
  have hsw := summable_sq_of_memℓp_two hw2
  refine Summable.of_norm_bounded ((hsv.add hsw).mul_left (1 / 2 : ℝ)) fun z ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  have hsq : 0 ≤ (|v z| - |w z|) ^ 2 := sq_nonneg _
  have hv_abs : |v z| ^ 2 = (v z) ^ 2 := sq_abs _
  have hw_abs : |w z| ^ 2 = (w z) ^ 2 := sq_abs _
  nlinarith

/-- One-dimensional discrete Hardy–Littlewood rearrangement inequality on `ℤ`: for nonnegative
square-summable sequences `v, w ∈ ℓ²(ℤ)`, discrete Schwarz rearrangement never decreases their
inner product `∑' z : ℤ, v z * w z`. -/
theorem tsum_mul_le_tsum_lineSchwarzRearr_mul {v w : ℤ → ℝ}
    (hv0 : ∀ z : ℤ, 0 ≤ v z) (hw0 : ∀ z : ℤ, 0 ≤ w z)
    (hv2 : Memℓp v 2) (hw2 : Memℓp w 2) :
    ∑' z : ℤ, v z * w z ≤ ∑' z : ℤ, lineSchwarzRearr v z * lineSchwarzRearr w z := by
  have hp0 : (0 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hv : IsLineAdmissible v := ⟨hv0, hv2.isLineVanishingAtInfty hp0 hp_top⟩
  have hw : IsLineAdmissible w := ⟨hw0, hw2.isLineVanishingAtInfty hp0 hp_top⟩
  have hvr2 : Memℓp (lineSchwarzRearr v) 2 := (memℓp_lineSchwarzRearr_iff hv hp0).mpr hv2
  have hwr2 : Memℓp (lineSchwarzRearr w) 2 := (memℓp_lineSchwarzRearr_iff hw hp0).mpr hw2
  have hsum_vw : Summable (fun z : ℤ ↦ v z * w z) := summable_mul_of_memℓp_two hv2 hw2
  have hsum_rw : Summable (fun z : ℤ ↦ lineSchwarzRearr v z * lineSchwarzRearr w z) :=
    summable_mul_of_memℓp_two hvr2 hwr2
  have henn := tsum_ofReal_mul_le_tsum_lineSchwarzRearr_mul hv hw
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z ↦ mul_nonneg (hv0 z) (hw0 z)) hsum_vw,
    ← ENNReal.ofReal_tsum_of_nonneg
      (fun z ↦ mul_nonneg (lineSchwarzRearr_nonneg hv z) (lineSchwarzRearr_nonneg hw z))
      hsum_rw] at henn
  exact ENNReal.ofReal_le_ofReal_iff
    (tsum_nonneg fun z ↦ mul_nonneg (lineSchwarzRearr_nonneg hv z) (lineSchwarzRearr_nonneg hw z))
    |>.mp henn

end LatticeSobolev

end

end

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LatticeSobolev

/-- `ℓ²(ℤ)` nonexpansiveness of one-dimensional discrete Schwarz rearrangement on nonnegative
square-summable profiles `v, w ∈ ℓ²(ℤ)`. -/
theorem tsum_sq_sub_lineSchwarzRearr_le {v w : ℤ → ℝ}
    (hv0 : ∀ z : ℤ, 0 ≤ v z) (hw0 : ∀ z : ℤ, 0 ≤ w z)
    (hv2 : Memℓp v 2) (hw2 : Memℓp w 2) :
    ∑' z : ℤ, (lineSchwarzRearr v z - lineSchwarzRearr w z) ^ 2 ≤
      ∑' z : ℤ, (v z - w z) ^ 2 := by
  have hp0 : (0 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hv : IsLineAdmissible v := ⟨hv0, hv2.isLineVanishingAtInfty hp0 hp_top⟩
  have hw : IsLineAdmissible w := ⟨hw0, hw2.isLineVanishingAtInfty hp0 hp_top⟩
  have hvr2 : Memℓp (lineSchwarzRearr v) 2 := (memℓp_lineSchwarzRearr_iff hv hp0).mpr hv2
  have hwr2 : Memℓp (lineSchwarzRearr w) 2 := (memℓp_lineSchwarzRearr_iff hw hp0).mpr hw2
  have hsv := summable_sq_of_memℓp_two hv2
  have hsw := summable_sq_of_memℓp_two hw2
  have hsvr := summable_sq_of_memℓp_two hvr2
  have hswr := summable_sq_of_memℓp_two hwr2
  have hsmul := summable_mul_of_memℓp_two hv2 hw2
  have hsmulr := summable_mul_of_memℓp_two hvr2 hwr2
  have hexpand : ∀ f g : ℤ → ℝ,
      Summable (fun z ↦ (f z) ^ 2) → Summable (fun z ↦ (g z) ^ 2) →
      Summable (fun z ↦ f z * g z) →
      (∑' z : ℤ, (f z - g z) ^ 2) =
        (∑' z : ℤ, (f z) ^ 2) + (∑' z : ℤ, (g z) ^ 2) - 2 * ∑' z : ℤ, f z * g z := by
    intro f g hsf hsg hsfg
    have hpt : (fun z : ℤ ↦ (f z - g z) ^ 2) =
        fun z : ℤ ↦ ((f z) ^ 2 + (g z) ^ 2) - 2 * (f z * g z) := by
      ext z; ring
    rw [hpt, ((hsf.add hsg).tsum_sub (hsfg.mul_left 2)), hsf.tsum_add hsg, tsum_mul_left]
  rw [hexpand _ _ hsvr hswr hsmulr, hexpand _ _ hsv hsw hsmul,
    tsum_comp_lineSchwarzRearr hv (g := fun x : ℝ ↦ x ^ 2) (by norm_num),
    tsum_comp_lineSchwarzRearr hw (g := fun x : ℝ ↦ x ^ 2) (by norm_num)]
  have hhl := tsum_mul_le_tsum_lineSchwarzRearr_mul hv0 hw0 hv2 hw2
  linarith

private lemma tsum_indGt_neighbors_eq_adjPairCount {u : ℤ → ℝ} {s t : ℝ} {A B : Finset ℤ}
    (hA : ∀ z : ℤ, z ∈ A ↔ s < u z) (hB : ∀ z : ℤ, z ∈ B ↔ t < u z) :
    (∑' z : ℤ, indGt (u z) s * indGt (u (z + 1)) t) +
        (∑' z : ℤ, indGt (u z) s * indGt (u (z - 1)) t) =
      (adjPairCount A B : ℝ≥0∞) := by
  classical
  have hterm : ∀ (d : ℤ) (z : ℤ),
      indGt (u z) s * indGt (u (z + d)) t =
        if z ∈ A.filter (fun w ↦ w + d ∈ B) then (1 : ℝ≥0∞) else 0 := by
    intro d z
    unfold indGt
    by_cases hzA : s < u z <;> by_cases hzB : t < u (z + d)
    · have hz : z ∈ A.filter (fun w ↦ w + d ∈ B) :=
        Finset.mem_filter.mpr ⟨(hA z).mpr hzA, (hB (z + d)).mpr hzB⟩
      simp [Set.indicator_of_mem, hzA, hzB, hz]
    · have hz : z ∉ A.filter (fun w ↦ w + d ∈ B) :=
        fun hm ↦ hzB ((hB (z + d)).mp (Finset.mem_filter.mp hm).2)
      simp [Set.indicator_of_notMem, hzB, hz]
    · have hz : z ∉ A.filter (fun w ↦ w + d ∈ B) :=
        fun hm ↦ hzA ((hA z).mp (Finset.mem_filter.mp hm).1)
      simp [Set.indicator_of_notMem, hzA, hz]
    · have hz : z ∉ A.filter (fun w ↦ w + d ∈ B) :=
        fun hm ↦ hzA ((hA z).mp (Finset.mem_filter.mp hm).1)
      simp [Set.indicator_of_notMem, hzA, hz]
  have hsum1 :
      (∑' z : ℤ, indGt (u z) s * indGt (u (z + 1)) t) =
        ((∑ z ∈ A, if z + 1 ∈ B then (1 : ℕ) else 0 : ℕ) : ℝ≥0∞) := by
    simp_rw [hterm 1]
    rw [tsum_eq_sum (s := A.filter fun w ↦ w + 1 ∈ B) (fun z hz ↦ ite_eq_right hz),
      Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_one, Finset.card_filter]
  have hsum2 :
      (∑' z : ℤ, indGt (u z) s * indGt (u (z - 1)) t) =
        ((∑ z ∈ A, if z - 1 ∈ B then (1 : ℕ) else 0 : ℕ) : ℝ≥0∞) := by
    have hpt : ∀ z : ℤ, indGt (u z) s * indGt (u (z - 1)) t =
        if z ∈ A.filter (fun w ↦ w - 1 ∈ B) then (1 : ℝ≥0∞) else 0 := by
      intro z
      simpa [sub_eq_add_neg] using hterm (-1) z
    simp_rw [hpt]
    rw [tsum_eq_sum (s := A.filter fun w ↦ w - 1 ∈ B) (fun z hz ↦ ite_eq_right hz),
      Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_one, Finset.card_filter]
  rw [hsum1, hsum2, adjPairCount_def, Finset.sum_add_distrib, Nat.cast_add]

/-- One-dimensional discrete Pólya–Szegő inequality on `ℤ`: for every nonnegative `v ∈ ℓ²(ℤ)`,
discrete Schwarz rearrangement never increases the Dirichlet energy
`∑' z : ℤ, (v (z + 1) - v z) ^ 2`. -/
theorem tsum_sq_diff_lineSchwarzRearr_le {v : ℤ → ℝ}
    (hv0 : ∀ z : ℤ, 0 ≤ v z) (hv2 : Memℓp v 2) :
    ∑' z : ℤ, (lineSchwarzRearr v (z + 1) - lineSchwarzRearr v z) ^ 2 ≤
      ∑' z : ℤ, (v (z + 1) - v z) ^ 2 := by
  have hp0 : (0 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hv : IsLineAdmissible v := ⟨hv0, hv2.isLineVanishingAtInfty hp0 hp_top⟩
  have hvr2 : Memℓp (lineSchwarzRearr v) 2 := (memℓp_lineSchwarzRearr_iff hv hp0).mpr hv2
  have hshift_mem : ∀ f : ℤ → ℝ, Memℓp f 2 → ∀ d : ℤ, Memℓp (fun z : ℤ ↦ f (z + d)) 2 := by
    intro f hf2 d
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff h2] at hf2 ⊢
    exact (Equiv.addRight d).summable_iff.mpr hf2
  have hdirichlet : ∀ f : ℤ → ℝ, Memℓp f 2 →
      (∑' z : ℤ, (f (z + 1) - f z) ^ 2) =
        2 * (∑' z : ℤ, (f z) ^ 2) -
          ((∑' z : ℤ, f z * f (z + 1)) + ∑' z : ℤ, f z * f (z - 1)) := by
    intro f hf2
    have hsf := summable_sq_of_memℓp_two hf2
    have hsf1 := summable_sq_of_memℓp_two (hshift_mem f hf2 1)
    have hsm1 := summable_mul_of_memℓp_two hf2 (hshift_mem f hf2 1)
    have hpt : (fun z : ℤ ↦ (f (z + 1) - f z) ^ 2) =
        fun z : ℤ ↦ ((f (z + 1)) ^ 2 + (f z) ^ 2) - 2 * (f z * f (z + 1)) := by
      ext z; ring
    have hshift_sq : (∑' z : ℤ, (f (z + 1)) ^ 2) = ∑' z : ℤ, (f z) ^ 2 :=
      (Equiv.addRight (1 : ℤ)).tsum_eq fun z ↦ (f z) ^ 2
    have hshift_mul : (∑' z : ℤ, f z * f (z - 1)) = ∑' z : ℤ, f z * f (z + 1) := by
      calc
        (∑' z : ℤ, f z * f (z - 1)) = ∑' z : ℤ, f (z + 1) * f ((z + 1) - 1) :=
          ((Equiv.addRight (1 : ℤ)).tsum_eq fun z ↦ f z * f (z - 1)).symm
        _ = ∑' z : ℤ, f z * f (z + 1) := by
          refine tsum_congr fun z ↦ ?_
          have hz : z + 1 - 1 = z := by omega
          rw [hz, mul_comm]
    rw [hpt, (hsf1.add hsf).tsum_sub (hsm1.mul_left 2), hsf1.tsum_add hsf, hshift_sq,
      tsum_mul_left, hshift_mul]
    ring
  rw [hdirichlet _ hvr2, hdirichlet _ hv2,
    tsum_comp_lineSchwarzRearr hv (g := fun x : ℝ ↦ x ^ 2) (by norm_num)]
  suffices hcorr :
      (∑' z : ℤ, v z * v (z + 1)) + (∑' z : ℤ, v z * v (z - 1)) ≤
        (∑' z : ℤ, lineSchwarzRearr v z * lineSchwarzRearr v (z + 1)) +
          ∑' z : ℤ, lineSchwarzRearr v z * lineSchwarzRearr v (z - 1) by
    linarith
  have hsv1 := summable_mul_of_memℓp_two hv2 (hshift_mem v hv2 1)
  have hsv2 : Summable (fun z : ℤ ↦ v z * v (z - 1)) := by
    simpa [sub_eq_add_neg] using summable_mul_of_memℓp_two hv2 (hshift_mem v hv2 (-1))
  have hsr1 := summable_mul_of_memℓp_two hvr2 (hshift_mem _ hvr2 1)
  have hsr2 : Summable (fun z : ℤ ↦ lineSchwarzRearr v z * lineSchwarzRearr v (z - 1)) := by
    simpa [sub_eq_add_neg] using summable_mul_of_memℓp_two hvr2 (hshift_mem _ hvr2 (-1))
  have henn :
      (∑' z : ℤ, ENNReal.ofReal (v z * v (z + 1))) +
          (∑' z : ℤ, ENNReal.ofReal (v z * v (z - 1))) ≤
        (∑' z : ℤ, ENNReal.ofReal (lineSchwarzRearr v z * lineSchwarzRearr v (z + 1))) +
          ∑' z : ℤ, ENNReal.ofReal (lineSchwarzRearr v z * lineSchwarzRearr v (z - 1)) := by
    have hmeas_inner : ∀ (u w : ℤ → ℝ),
        Measurable fun s : ℝ ↦
          ∫⁻ t in Set.Ioi (0 : ℝ), ∑' z : ℤ, indGt (u z) s * indGt (w z) t := by
      intro u w
      have h_eq : (fun s : ℝ ↦
          ∫⁻ t in Set.Ioi (0 : ℝ), ∑' z : ℤ, indGt (u z) s * indGt (w z) t) =
          fun s : ℝ ↦ ∑' z : ℤ, indGt (u z) s * ENNReal.ofReal (w z) := by
        ext s
        rw [lintegral_tsum (fun z ↦ ((measurable_indGt (w z)).const_mul _).aemeasurable)]
        refine tsum_congr fun z ↦ ?_
        rw [lintegral_const_mul _ (measurable_indGt (w z)), setLIntegral_indGt]
      rw [h_eq]
      exact Measurable.tsum fun z ↦ (measurable_indGt (u z)).mul_const _
    rw [tsum_ofReal_mul_eq_setLIntegral hv0, tsum_ofReal_mul_eq_setLIntegral hv0,
      tsum_ofReal_mul_eq_setLIntegral (fun z ↦ lineSchwarzRearr_nonneg hv z),
      tsum_ofReal_mul_eq_setLIntegral (fun z ↦ lineSchwarzRearr_nonneg hv z),
      ← lintegral_add_left (hmeas_inner v fun z ↦ v (z + 1)),
      ← lintegral_add_left (hmeas_inner (lineSchwarzRearr v) fun z ↦ lineSchwarzRearr v (z + 1))]
    refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
    have hmeas_sum : ∀ (u w : ℤ → ℝ) (s₀ : ℝ),
        Measurable fun t : ℝ ↦ ∑' z : ℤ, indGt (u z) s₀ * indGt (w z) t := fun u w s₀ ↦
      Measurable.tsum fun z ↦ (measurable_indGt (w z)).const_mul _
    rw [← lintegral_add_left (hmeas_sum v (fun z ↦ v (z + 1)) s),
      ← lintegral_add_left
        (hmeas_sum (lineSchwarzRearr v) (fun z ↦ lineSchwarzRearr v (z + 1)) s)]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
    let As := (hv.finite_superlevel hs).toFinset
    let At := (hv.finite_superlevel ht).toFinset
    have hAs : ∀ z : ℤ, z ∈ As ↔ s < v z := fun z ↦ Set.Finite.mem_toFinset _
    have hAt : ∀ z : ℤ, z ∈ At ↔ t < v z := fun z ↦ Set.Finite.mem_toFinset _
    have hAsr : ∀ z : ℤ, z ∈ spiralInitialFinset As.card ↔ s < lineSchwarzRearr v z := by
      intro z
      have hmem := Set.ext_iff.mp (superlevel_lineSchwarzRearr_eq_spiralInitialFinset hv hs) z
      simpa [As] using hmem.symm
    have hAtr : ∀ z : ℤ, z ∈ spiralInitialFinset At.card ↔ t < lineSchwarzRearr v z := by
      intro z
      have hmem := Set.ext_iff.mp (superlevel_lineSchwarzRearr_eq_spiralInitialFinset hv ht) z
      simpa [At] using hmem.symm
    rw [tsum_indGt_neighbors_eq_adjPairCount hAs hAt,
      tsum_indGt_neighbors_eq_adjPairCount hAsr hAtr]
    norm_cast
    rcases le_total s t with hst | hts
    · have hsub : At ⊆ As := fun z hz ↦ (hAs z).mpr (hst.trans_lt ((hAt z).mp hz))
      rw [adjPairCount_comm As At,
        adjPairCount_comm (spiralInitialFinset As.card) (spiralInitialFinset At.card)]
      exact adjPairCount_le_spiralInitialFinset hsub
    · have hsub : As ⊆ At := fun z hz ↦ (hAt z).mpr (hts.trans_lt ((hAs z).mp hz))
      exact adjPairCount_le_spiralInitialFinset hsub
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z ↦ mul_nonneg (hv0 z) (hv0 (z + 1))) hsv1,
    ← ENNReal.ofReal_tsum_of_nonneg (fun z ↦ mul_nonneg (hv0 z) (hv0 (z - 1))) hsv2,
    ← ENNReal.ofReal_tsum_of_nonneg
      (fun z ↦ mul_nonneg (lineSchwarzRearr_nonneg hv z) (lineSchwarzRearr_nonneg hv (z + 1)))
      hsr1,
    ← ENNReal.ofReal_tsum_of_nonneg
      (fun z ↦ mul_nonneg (lineSchwarzRearr_nonneg hv z) (lineSchwarzRearr_nonneg hv (z - 1)))
      hsr2,
    ← ENNReal.ofReal_add (tsum_nonneg fun z ↦ mul_nonneg (hv0 z) (hv0 (z + 1)))
      (tsum_nonneg fun z ↦ mul_nonneg (hv0 z) (hv0 (z - 1))),
    ← ENNReal.ofReal_add
      (tsum_nonneg fun z ↦
        mul_nonneg (lineSchwarzRearr_nonneg hv z) (lineSchwarzRearr_nonneg hv (z + 1)))
      (tsum_nonneg fun z ↦
        mul_nonneg (lineSchwarzRearr_nonneg hv z) (lineSchwarzRearr_nonneg hv (z - 1)))] at henn
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg
      (tsum_nonneg fun z ↦
        mul_nonneg (lineSchwarzRearr_nonneg hv z) (lineSchwarzRearr_nonneg hv (z + 1)))
      (tsum_nonneg fun z ↦
        mul_nonneg (lineSchwarzRearr_nonneg hv z) (lineSchwarzRearr_nonneg hv (z - 1))))).mp henn

/-- Indicator of the separated two-point set `{0, 2} ⊂ ℤ`, serving as a strict-inequality benchmark
for the one-dimensional discrete Pólya–Szegő inequality. -/
def pairIndicator (z : ℤ) : ℝ :=
  if z = 0 ∨ z = 2 then 1 else 0

theorem pairIndicator_def (z : ℤ) :
    pairIndicator z = if z = 0 ∨ z = 2 then 1 else 0 := rfl

private lemma isLineAdmissible_pairIndicator : IsLineAdmissible pairIndicator := by
  refine ⟨fun z ↦ by rw [pairIndicator_def]; split_ifs <;> norm_num, fun t ht ↦ ?_⟩
  refine (({0, 2} : Finset ℤ).finite_toSet).subset fun z hz ↦ ?_
  rw [Set.mem_ofPred_eq, pairIndicator_def] at hz
  by_contra hnot
  have hne : ¬ (z = 0 ∨ z = 2) := by simpa using hnot
  rw [ite_eq_right hne, abs_zero] at hz
  linarith

@[simp, grind =]
theorem lineSchwarzRearr_pairIndicator (z : ℤ) :
    lineSchwarzRearr pairIndicator z = if z = 0 ∨ z = 1 then 1 else 0 := by
  have hv := isLineAdmissible_pairIndicator
  have hsup_lt1 : ∀ {t : ℝ}, 0 ≤ t → t < 1 →
      Set.encard {w : ℤ | t < pairIndicator w} = 2 := by
    intro t ht0 ht1
    have hset : {w : ℤ | t < pairIndicator w} = (({0, 2} : Finset ℤ) : Set ℤ) := by
      ext w
      rw [Set.mem_ofPred_eq, pairIndicator_def]
      by_cases hw : w = 0 ∨ w = 2
      · rw [ite_eq_left hw]
        simp [ht1, hw]
      · rw [ite_eq_right hw]
        simp [hw, not_lt_of_ge ht0]
    rw [hset, Set.encard_coe_eq_coe_finsetCard]
    decide
  have hsup_ge1 : ∀ {t : ℝ}, 1 ≤ t → {w : ℤ | t < pairIndicator w} = ∅ := by
    intro t ht1
    ext w
    rw [Set.mem_ofPred_eq, pairIndicator_def]
    by_cases hw : w = 0 ∨ w = 2
    · rw [ite_eq_left hw]
      simp [not_lt_of_ge ht1]
    · rw [ite_eq_right hw]
      simp [not_lt_of_ge (le_trans zero_le_one ht1)]
  have hmem2 : spiralEquiv.symm z < 2 ↔ z = 0 ∨ z = 1 := by
    have hI := spiralInitialFinset_eq_Icc (k := 2) (by decide)
    have hm := @mem_spiralInitialFinset 2 z
    rw [hI] at hm
    rw [← hm, Finset.mem_Icc]
    omega
  by_cases hz : z = 0 ∨ z = 1
  · rw [ite_eq_left hz]
    apply le_antisymm
    · by_contra! hgt
      have hcard := (lt_lineSchwarzRearr_iff hv zero_le_one z).mp hgt
      rw [hsup_ge1 le_rfl] at hcard
      simp at hcard
    · by_contra! hlt
      have hr0 : 0 ≤ lineSchwarzRearr pairIndicator z := lineSchwarzRearr_nonneg hv z
      have hcard : (spiralEquiv.symm z : ℕ∞) <
          Set.encard {w : ℤ | lineSchwarzRearr pairIndicator z < pairIndicator w} := by
        rw [hsup_lt1 hr0 hlt]
        exact Nat.cast_lt.mpr (hmem2.mpr hz)
      exact lt_irrefl _ ((lt_lineSchwarzRearr_iff hv hr0 z).mpr hcard)
  · rw [ite_eq_right hz]
    apply le_antisymm
    · by_contra! hpos
      have hcard := (lt_lineSchwarzRearr_iff hv le_rfl z).mp hpos
      rw [hsup_lt1 le_rfl zero_lt_one] at hcard
      exact hz (hmem2.mp (Nat.cast_lt.mp hcard))
    · exact lineSchwarzRearr_nonneg hv z

/-- On the separated two-point indicator `1_{{0, 2}}`, discrete Schwarz rearrangement strictly
decreases the one-dimensional Dirichlet energy from `4` to `2`. -/
theorem tsum_sq_diff_lineSchwarzRearr_pairIndicator_lt :
    (∑' z : ℤ, (lineSchwarzRearr pairIndicator (z + 1) - lineSchwarzRearr pairIndicator z) ^ 2) =
        2 ∧
      (∑' z : ℤ, (pairIndicator (z + 1) - pairIndicator z) ^ 2) = 4 ∧
      (∑' z : ℤ, (lineSchwarzRearr pairIndicator (z + 1) -
          lineSchwarzRearr pairIndicator z) ^ 2) <
        ∑' z : ℤ, (pairIndicator (z + 1) - pairIndicator z) ^ 2 := by
  have h1 : (∑' z : ℤ,
      (lineSchwarzRearr pairIndicator (z + 1) - lineSchwarzRearr pairIndicator z) ^ 2) = 2 := by
    rw [tsum_eq_sum (s := Finset.Icc (-1 : ℤ) 1)]
    · have hI : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
      rw [hI]
      simp [lineSchwarzRearr_pairIndicator]
      norm_num
    · intro z hz
      rw [Finset.mem_Icc] at hz
      simp only [lineSchwarzRearr_pairIndicator]
      have hz1 : ¬ (z + 1 = 0 ∨ z + 1 = 1) := by omega
      have hz0 : ¬ (z = 0 ∨ z = 1) := by omega
      rw [ite_eq_right hz1, ite_eq_right hz0]
      norm_num
  have h2 : (∑' z : ℤ, (pairIndicator (z + 1) - pairIndicator z) ^ 2) = 4 := by
    rw [tsum_eq_sum (s := Finset.Icc (-1 : ℤ) 2)]
    · have hI : Finset.Icc (-1 : ℤ) 2 = {-1, 0, 1, 2} := by decide
      rw [hI]
      simp [pairIndicator_def]
      norm_num
    · intro z hz
      rw [Finset.mem_Icc] at hz
      simp only [pairIndicator_def]
      have hz1 : ¬ (z + 1 = 0 ∨ z + 1 = 2) := by omega
      have hz0 : ¬ (z = 0 ∨ z = 2) := by omega
      rw [ite_eq_right hz1, ite_eq_right hz0]
      norm_num
  exact ⟨h1, h2, by linarith⟩

end LatticeSobolev
