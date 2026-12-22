module

public import PaperLib.RingTheory.EuclideanDomain.GaussianOctagon

import Mathlib.Algebra.BigOperators.Fin

/-!
# Base-$(1 + i)$ Digit-Ball Sets and Graves' Decompositions in the Gaussian Integers

This module defines the finite base-$(1 + i)$ digit-ball sets $B_n$ of Lenstra
(`GaussianInt.baseOnePlusISet`) on `GaussianInt` and proves Graves' two disjoint octagonal
decompositions using `PaperLib.RingTheory.EuclideanDomain.GaussianOctagon`:

- **Digit sets and symmetry**: allowed digit set $\{0, \pm 1, \pm i\}$ (`GaussianInt.baseDigits`),
  membership characterization of `GaussianInt.baseOnePlusISet`, monotonicity, invariance under unit
  multiplication and complex conjugation, and multiplication/division by $(1 + i)$ and $2^j$.
- **Snowflake decomposition (`GaussianInt.baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet`)**:
  $B_n \setminus \{0\} = \bigsqcup_{j=0}^{\lfloor n/2 \rfloor} 2^j S_{n - 2j}$.
- **Doily decomposition (`GaussianInt.baseOnePlusISet_sdiff_zero_eq_biUnion_doilySet`)**:
  $B_n \setminus \{0\} = \bigsqcup_{j=0}^n (1 + i)^j D_{n - j}$.

## Main declarations

- `GaussianInt.baseDigits`: allowed $(1 + i)$-ary digits $\{0, \pm 1, \pm i\}$.
- `GaussianInt.baseOnePlusISet`: finite base-$(1 + i)$ set $B_n$ of sums
  $\sum_{j=0}^n v_j (1 + i)^j$ with $v_j \in \{0, \pm 1, \pm i\}$.
- `GaussianInt.baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet`,
  `GaussianInt.pairwiseDisjoint_two_pow_mul_snowflakeSet`: Graves' snowflake decomposition of
  $B_n \setminus \{0\}$.
- `GaussianInt.baseOnePlusISet_sdiff_zero_eq_biUnion_doilySet`,
  `GaussianInt.pairwiseDisjoint_one_add_i_pow_mul_doilySet`: Graves' doily decomposition of
  $B_n \setminus \{0\}$.

## References

* Hester Graves, *The Minimal Euclidean Function on the Gaussian Integers*, arXiv:2110.13112
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace GaussianInt

open Zsqrtd

private lemma one_add_i_sq_eq_two_i : (⟨1, 1⟩ : GaussianInt) ^ 2 = ⟨0, 1⟩ * 2 := by decide

private lemma two_pow_mul_re (j : ℕ) (s : GaussianInt) :
    ((2 : GaussianInt) ^ j * s).re = (2 : ℤ) ^ j * s.re := by
  rw [show (2 : GaussianInt) ^ j = (((2 : ℤ) ^ j : ℤ) : GaussianInt) by push_cast; rfl,
    Zsqrtd.re_smul]

private lemma two_pow_mul_im (j : ℕ) (s : GaussianInt) :
    ((2 : GaussianInt) ^ j * s).im = (2 : ℤ) ^ j * s.im := by
  rw [show (2 : GaussianInt) ^ j = (((2 : ℤ) ^ j : ℤ) : GaussianInt) by push_cast; rfl,
    Zsqrtd.im_smul]

private lemma two_pow_re (k : ℕ) : ((2 : GaussianInt) ^ k).re = (2 : ℤ) ^ k := by
  simpa using two_pow_mul_re k 1

private lemma two_pow_im (k : ℕ) : ((2 : GaussianInt) ^ k).im = 0 := by
  simpa using two_pow_mul_im k 1

private lemma onePlusIVal_one_add_i_pow (k : ℕ) :
    onePlusIVal ((⟨1, 1⟩ : GaussianInt) ^ k) = k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', onePlusIVal_one_add_i_mul (pow_ne_zero k (by decide)), ih]

/-! ### Base-$(1 + i)$ digit-ball sets `baseOnePlusISet` -/

/-- The allowed digit set $\{0, \pm 1, \pm i\}$ for $(1 + i)$-ary expansions. -/
def baseDigits : Set GaussianInt := {0, 1, -1, ⟨0, 1⟩, ⟨0, -1⟩}

@[simp]
theorem mem_baseDigits_iff (v : GaussianInt) :
    v ∈ baseDigits ↔ v = 0 ∨ IsUnit v := by
  simp only [baseDigits, Set.mem_insert_iff, Set.mem_singleton_iff, isUnit_iff_eq]

/-- The $n$-th Lenstra digit-ball set $B_n$ of Gaussian integers expressible as
$\sum_{j=0}^n v_j (1 + i)^j$ with digits $v_j \in \{0, \pm 1, \pm i\}$. -/
def baseOnePlusISet (n : ℕ) : Set GaussianInt :=
  {z : GaussianInt |
    ∃ v : Fin (n + 1) → GaussianInt,
      (∀ j, v j ∈ baseDigits) ∧ z = ∑ j : Fin (n + 1), v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ)}

/-- Characterization of `GaussianInt.baseOnePlusISet`. -/
theorem mem_baseOnePlusISet_def (n : ℕ) (z : GaussianInt) :
    z ∈ baseOnePlusISet n ↔
      ∃ v : Fin (n + 1) → GaussianInt,
        (∀ j, v j ∈ baseDigits) ∧ z = ∑ j : Fin (n + 1), v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) :=
  Iff.rfl

@[simp]
theorem zero_mem_baseOnePlusISet (n : ℕ) : (0 : GaussianInt) ∈ baseOnePlusISet n :=
  ⟨fun _ ↦ 0, fun _ ↦ by simp, by simp⟩

@[simp]
theorem mem_baseOnePlusISet_zero_iff (z : GaussianInt) :
    z ∈ baseOnePlusISet 0 ↔ z ∈ baseDigits := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa using hv 0
  · intro hz
    refine ⟨fun _ ↦ z, fun _ ↦ hz, ?_⟩
    simp

theorem mem_baseOnePlusISet_succ_iff (n : ℕ) (z : GaussianInt) :
    z ∈ baseOnePlusISet (n + 1) ↔
      ∃ b ∈ baseOnePlusISet n, ∃ v ∈ baseDigits, z = b + v * (⟨1, 1⟩ : GaussianInt) ^ (n + 1) := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨∑ j : Fin (n + 1), v j.castSucc * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ),
      ⟨fun j ↦ v j.castSucc, fun j ↦ hv j.castSucc, rfl⟩,
      v (Fin.last (n + 1)), hv _, ?_⟩
    simp [Fin.sum_univ_castSucc]
  · rintro ⟨b, ⟨v, hv, rfl⟩, w, hw, rfl⟩
    refine ⟨Fin.snoc v w, fun j ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa using hw
      · simpa using hv j'
    · conv_rhs => rw [Fin.sum_univ_castSucc]
      simp

/-- Nestedness of `GaussianInt.baseOnePlusISet`: $m \le n \implies B_m \subseteq B_n$. -/
theorem baseOnePlusISet_mono {m n : ℕ} (hmn : m ≤ n) :
    baseOnePlusISet m ⊆ baseOnePlusISet n := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | @step k _ ih =>
    intro z hz
    rw [mem_baseOnePlusISet_succ_iff]
    exact ⟨z, ih hz, 0, by simp, by simp⟩

theorem baseDigits_neg_mem_iff (v : GaussianInt) : -v ∈ baseDigits ↔ v ∈ baseDigits := by
  simp only [mem_baseDigits_iff, neg_eq_zero, IsUnit.neg_iff]

theorem baseDigits_star_mem_iff (v : GaussianInt) : star v ∈ baseDigits ↔ v ∈ baseDigits := by
  have h1 : ∀ w, w ∈ baseDigits → star w ∈ baseDigits := by
    intro w hw
    simp only [baseDigits, Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨fun h ↦ star_star v ▸ h1 (star v) h, h1 v⟩

theorem unit_mul_mem_baseDigits_iff {u : GaussianInt} (hu : IsUnit u) (v : GaussianInt) :
    u * v ∈ baseDigits ↔ v ∈ baseDigits := by
  simp only [mem_baseDigits_iff, mul_eq_zero, hu.ne_zero, false_or, IsUnit.mul_iff, hu, true_and]

@[simp]
theorem neg_mem_baseOnePlusISet_iff (n : ℕ) (z : GaussianInt) :
    -z ∈ baseOnePlusISet n ↔ z ∈ baseOnePlusISet n := by
  suffices h : ∀ w, w ∈ baseOnePlusISet n → -w ∈ baseOnePlusISet n from
    ⟨fun hm ↦ by simpa using h (-z) hm, h z⟩
  rintro w ⟨v, hv, rfl⟩
  refine ⟨fun j ↦ -v j, fun j ↦ (baseDigits_neg_mem_iff _).mpr (hv j), ?_⟩
  simp [Finset.sum_neg_distrib, neg_mul]

theorem unit_mul_mem_baseOnePlusISet_iff {u : GaussianInt} (hu : IsUnit u) (n : ℕ)
    (z : GaussianInt) : u * z ∈ baseOnePlusISet n ↔ z ∈ baseOnePlusISet n := by
  suffices h : ∀ (u0 : GaussianInt), IsUnit u0 →
      ∀ w, w ∈ baseOnePlusISet n → u0 * w ∈ baseOnePlusISet n from
    ⟨fun hm ↦ by
      rcases hu with ⟨u0, rfl⟩
      simpa [← mul_assoc] using h (↑u0⁻¹ : GaussianInt) (Units.isUnit u0⁻¹) _ hm,
      h u hu z⟩
  rintro u0 hu0 w ⟨v, hv, rfl⟩
  refine ⟨fun j ↦ u0 * v j, fun j ↦ (unit_mul_mem_baseDigits_iff hu0 _).mpr (hv j), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

@[simp]
theorem star_mem_baseOnePlusISet_iff (n : ℕ) (z : GaussianInt) :
    star z ∈ baseOnePlusISet n ↔ z ∈ baseOnePlusISet n := by
  suffices h : ∀ w, w ∈ baseOnePlusISet n → star w ∈ baseOnePlusISet n from
    ⟨fun hm ↦ by simpa using h (star z) hm, h z⟩
  rintro w ⟨v, hv, rfl⟩
  have hpi : star (⟨1, 1⟩ : GaussianInt) = ⟨0, -1⟩ * ⟨1, 1⟩ := by decide +kernel
  have hpow : ∀ j : ℕ, star ((⟨1, 1⟩ : GaussianInt) ^ j) =
      (⟨0, -1⟩ : GaussianInt) ^ j * (⟨1, 1⟩ : GaussianInt) ^ j := by
    intro j
    rw [star_pow, hpi, mul_pow]
  have hu_pow : ∀ j : ℕ, IsUnit ((⟨0, -1⟩ : GaussianInt) ^ j) := fun j ↦
    (isUnit_iff_eq.mpr (by decide)).pow j
  refine ⟨fun j ↦ star (v j) * (⟨0, -1⟩ : GaussianInt) ^ (j : ℕ), fun j ↦ ?_, ?_⟩
  · dsimp only
    rw [mul_comm]
    exact (unit_mul_mem_baseDigits_iff (hu_pow j) _).mpr ((baseDigits_star_mem_iff _).mpr (hv j))
  · have hstar_sum : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → GaussianInt),
        star (∑ j ∈ s, f j) = ∑ j ∈ s, star (f j) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, star_add, ih]
    rw [hstar_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [star_mul, hpow]; ring

/-- Multiplying an element of `baseOnePlusISet n` by $(1 + i)^k$ lands in
`baseOnePlusISet (n + k)`. -/
theorem one_add_i_pow_mul_mem_baseOnePlusISet {n k : ℕ} {z : GaussianInt}
    (hz : z ∈ baseOnePlusISet n) : (⟨1, 1⟩ : GaussianInt) ^ k * z ∈ baseOnePlusISet (n + k) := by
  induction k generalizing z with
  | zero => simpa using hz
  | succ k ih =>
    have hprev := ih hz
    rw [mem_baseOnePlusISet_def] at hprev
    rcases hprev with ⟨v, hv, hv_eq⟩
    let v' : Fin (n + (k + 1) + 1) → GaussianInt :=
      Fin.cons 0 (fun j ↦ v j)
    refine ⟨v', ?_, ?_⟩
    · intro j
      refine Fin.cases (by simp [v']) (fun j' ↦ by simpa [v'] using hv j') j
    · conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, v',
        Fin.cons_zero, zero_add, Fin.cons_succ]
      calc (⟨1, 1⟩ : GaussianInt) ^ (k + 1) * z
          = ⟨1, 1⟩ * ((⟨1, 1⟩ : GaussianInt) ^ k * z) := by rw [pow_succ', mul_assoc]
        _ = ∑ j : Fin (n + k + 1), ⟨1, 1⟩ * (v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ)) := by
            rw [hv_eq, Finset.mul_sum]
        _ = ∑ j : Fin (n + k + 1), v j * ((⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) * ⟨1, 1⟩) := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Multiplying an element of `baseOnePlusISet n` by $(1 + i)$ lands in
`baseOnePlusISet (n + 1)`. -/
theorem one_add_i_mul_mem_baseOnePlusISet {n : ℕ} {z : GaussianInt}
    (hz : z ∈ baseOnePlusISet n) : (⟨1, 1⟩ : GaussianInt) * z ∈ baseOnePlusISet (n + 1) := by
  simpa using one_add_i_pow_mul_mem_baseOnePlusISet (k := 1) hz

/-- Multiplying an element of `baseOnePlusISet n` by $2^j$ lands in
`baseOnePlusISet (n + 2 * j)`. -/
theorem two_pow_mul_mem_baseOnePlusISet {n j : ℕ} {z : GaussianInt}
    (hz : z ∈ baseOnePlusISet n) : (2 : GaussianInt) ^ j * z ∈ baseOnePlusISet (n + 2 * j) := by
  have h2 : (2 : GaussianInt) = ⟨0, -1⟩ * (⟨1, 1⟩ : GaussianInt) ^ 2 := by decide +kernel
  rw [h2, mul_pow, mul_assoc, ← pow_mul]
  have hu : IsUnit ((⟨0, -1⟩ : GaussianInt) ^ j) := (isUnit_iff_eq.mpr (by decide)).pow j
  exact (unit_mul_mem_baseOnePlusISet_iff hu _ _).mpr
    (one_add_i_pow_mul_mem_baseOnePlusISet hz)

/-- Appending a top $(1 + i)^{n + 1}$-digit from `baseDigits` to an element of
`baseOnePlusISet n` stays in `baseOnePlusISet (n + 1)`. -/
theorem mem_baseOnePlusISet_succ_of_add {n : ℕ} {b : GaussianInt} (hb : b ∈ baseOnePlusISet n)
    {v : GaussianInt} (hv : v ∈ baseDigits) :
    b + v * (⟨1, 1⟩ : GaussianInt) ^ (n + 1) ∈ baseOnePlusISet (n + 1) :=
  (mem_baseOnePlusISet_succ_iff n _).mpr ⟨b, hb, v, hv, rfl⟩

/-- Prepending a constant `baseDigits` digit and shifting an element of `baseOnePlusISet n` by
$(1 + i)$ stays in `baseOnePlusISet (n + 1)`. -/
theorem mem_baseOnePlusISet_succ_of_add_mul_one_add_i {n : ℕ} {v₀ r' : GaussianInt}
    (hv₀ : v₀ ∈ baseDigits) (hr' : r' ∈ baseOnePlusISet n) :
    v₀ + ⟨1, 1⟩ * r' ∈ baseOnePlusISet (n + 1) := by
  rcases (mem_baseOnePlusISet_def n r').mp hr' with ⟨v, hv, rfl⟩
  refine ⟨Fin.cons v₀ v, fun j ↦ Fin.cases hv₀ hv j, ?_⟩
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Fin.cons_zero, Fin.cons_succ,
    pow_succ']
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Disjoint decompositions of `baseOnePlusISet n \ {0}` -/

private lemma exists_shift_mem_baseOnePlusISet_of_succ {n : ℕ} {z : GaussianInt}
    (hz : z ∈ baseOnePlusISet (n + 1)) (hnz : z ∉ baseOnePlusISet n) :
    ∃ u : GaussianInt, IsUnit u ∧
      z - u * (⟨1, 1⟩ : GaussianInt) ^ (n + 1) ∈ baseOnePlusISet n := by
  rcases (mem_baseOnePlusISet_succ_iff n z).mp hz with ⟨b, hb, v, hv, rfl⟩
  rcases (mem_baseDigits_iff v).mp hv with rfl | hu
  · exact absurd (by simpa using hb) hnz
  · exact ⟨v, hu, by simpa using hb⟩

private lemma mem_baseOnePlusISet_of_aligned_snowflakeSet {m n : ℕ} {s : GaussianInt}
    (hs : s ∈ snowflakeSet m) (hs_not : s ∉ snowflakeSet n)
    (haligned : ∀ t ∈ snowflakeSet m, t ∉ snowflakeSet n → t.re ≥ t.im ∧ t.im ≥ 0 →
      t ∈ baseOnePlusISet m) : s ∈ baseOnePlusISet m := by
  let s1 := s.alignUnit * s
  have hs1_mem : s1 ∈ snowflakeSet m :=
    (unit_mul_mem_snowflakeSet_iff s.isUnit_alignUnit m s).mpr hs
  let s2 := if 0 ≤ s1.im then s1 else star s1
  have hs2_mem : s2 ∈ snowflakeSet m := by
    dsimp only [s2]; split_ifs
    · exact hs1_mem
    · exact (star_mem_snowflakeSet_iff m s1).mpr hs1_mem
  have hs2_not : s2 ∉ snowflakeSet n := fun h ↦ by
    dsimp only [s2] at h
    have hs1_n : s1 ∈ snowflakeSet n := by
      split_ifs at h
      · exact h
      · exact (star_mem_snowflakeSet_iff n s1).mp h
    exact hs_not ((unit_mul_mem_snowflakeSet_iff s.isUnit_alignUnit n s).mp hs1_n)
  have hs2_ord : s2.re ≥ s2.im ∧ s2.im ≥ 0 := by
    have hre1 : s1.re = s.linfNorm := re_alignUnit_mul s
    have him1 : |s1.im| = s.minAbsCoord := abs_im_alignUnit_mul s
    have hle := minAbsCoord_le_linfNorm s
    dsimp only [s2]; split_ifs with hpos
    · rw [hre1]; refine ⟨?_, hpos⟩; rw [← abs_of_nonneg hpos, him1]; exact hle
    · rw [Zsqrtd.re_star, Zsqrtd.im_star, hre1]
      have hneg : 0 ≤ -s1.im := by omega
      refine ⟨?_, hneg⟩; rw [← abs_of_nonneg hneg, abs_neg, him1]; exact hle
  have hres := haligned s2 hs2_mem hs2_not hs2_ord
  dsimp only [s2] at hres
  split_ifs at hres with hpos
  · exact (unit_mul_mem_baseOnePlusISet_iff s.isUnit_alignUnit m s).mp hres
  · rw [star_mem_baseOnePlusISet_iff] at hres
    exact (unit_mul_mem_baseOnePlusISet_iff s.isUnit_alignUnit m s).mp hres

/-- **Snowflake Decomposition**: for every $n \in \mathbb{N}$,
$B_n \setminus \{0\} = \bigsqcup_{j=0}^{\lfloor n/2 \rfloor} 2^j S_{n - 2j}$. -/
theorem baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet (n : ℕ) :
    baseOnePlusISet n \ {0} =
      ⋃ j ∈ Finset.range (n / 2 + 1),
        (fun z : GaussianInt ↦ (2 : GaussianInt) ^ j * z) '' snowflakeSet (n - 2 * j) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    ext z
    constructor
    · rintro ⟨hz, hz0⟩
      rw [Set.mem_singleton_iff] at hz0
      match n with
      | 0 =>
        have hzB := (mem_baseOnePlusISet_zero_iff z).mp hz
        simp only [mem_baseDigits_iff, hz0, false_or] at hzB
        rw [Set.mem_iUnion₂]
        refine ⟨0, Finset.mem_range.mpr (by omega), z, ?_, by simp⟩
        rw [Nat.sub_zero, snowflakeSet_zero_eq]
        simpa [isUnit_iff_eq] using hzB
      | 1 =>
        by_cases hz0_mem : z ∈ baseOnePlusISet 0
        · have hzU := (ih 0 (by omega)).subset ⟨hz0_mem, hz0⟩
          rw [Set.mem_iUnion₂] at hzU ⊢
          rcases hzU with ⟨j, hj, s, hs, rfl⟩
          have hj0 : j = 0 := by simp only [Finset.mem_range] at hj; omega
          subst hj0
          refine ⟨0, Finset.mem_range.mpr (by omega), s, snowflakeSet_mono (by omega) hs, rfl⟩
        · obtain ⟨u, hu, hsub⟩ := exists_shift_mem_baseOnePlusISet_of_succ hz hz0_mem
          wlog hu1 : u = 1 generalizing z u
          · rcases hu with ⟨u', rfl⟩
            have hinv := Units.isUnit u'⁻¹
            have hz' := (unit_mul_mem_baseOnePlusISet_iff hinv 1 z).mpr hz
            have hz0' : (↑u'⁻¹ : GaussianInt) * z ≠ 0 := mul_ne_zero (Units.ne_zero _) hz0
            have hsub' : (↑u'⁻¹ : GaussianInt) * z - 1 * (⟨1, 1⟩ : GaussianInt) ^ 1 ∈
                baseOnePlusISet 0 := by
              have h1 : (↑u'⁻¹ : GaussianInt) * z - 1 * (⟨1, 1⟩ : GaussianInt) ^ 1 =
                  (↑u'⁻¹ : GaussianInt) *
                    (z - (u' : GaussianInt) * (⟨1, 1⟩ : GaussianInt) ^ 1) := by
                simp only [one_mul, pow_one, mul_sub, ← mul_assoc, Units.inv_mul]
              rw [h1]
              exact (unit_mul_mem_baseOnePlusISet_iff hinv 0 _).mpr hsub
            have hnz' : (↑u'⁻¹ : GaussianInt) * z ∉ baseOnePlusISet 0 := fun h ↦
              hz0_mem (by simpa [← mul_assoc] using (unit_mul_mem_baseOnePlusISet_iff
                (Units.isUnit u') 0 _).mpr h)
            have hres := this _ hz0' hz' hnz' 1 isUnit_one hsub' rfl
            rw [Set.mem_iUnion₂] at hres ⊢
            rcases hres with ⟨j, hj, s, hs, hs_eq⟩
            dsimp only at hs_eq
            refine ⟨j, hj, (u' : GaussianInt) * s,
              (unit_mul_mem_snowflakeSet_iff (Units.isUnit u') _ s).mpr hs, ?_⟩
            calc (2 : GaussianInt) ^ j * ((u' : GaussianInt) * s)
                = (u' : GaussianInt) * ((2 : GaussianInt) ^ j * s) := by ring
              _ = (u' : GaussianInt) * ((↑u'⁻¹ : GaussianInt) * z) := by rw [hs_eq]
              _ = z := by simp [← mul_assoc]
          subst hu1
          rw [one_mul, pow_one] at hsub
          have hsub_d := (mem_baseOnePlusISet_zero_iff _).mp hsub
          rw [Set.mem_iUnion₂]
          refine ⟨0, Finset.mem_range.mpr (by omega), z, ?_, by simp⟩
          rw [mem_snowflakeSet_def]
          have hcoords : (z.re = 1 ∧ z.im = 1) ∨ (z.re = 2 ∧ z.im = 1) ∨
              (z.re = 0 ∧ z.im = 1) ∨ (z.re = 1 ∧ z.im = 2) ∨ (z.re = 1 ∧ z.im = 0) := by
            simp only [baseDigits, Set.mem_insert_iff, Set.mem_singleton_iff] at hsub_d
            rcases hsub_d with h | h | h | h | h <;>
              (have hre := congrArg Zsqrtd.re h; have him := congrArg Zsqrtd.im h;
               simp only [re_sub, im_sub, re_zero, im_zero, re_one, im_one, re_neg, im_neg]
                 at hre him;
               omega)
          have hndvd : ¬ (2 ∣ Int.gcd z.re z.im) := by
            rcases hcoords with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ <;>
              (rw [hr, hi]; decide)
          have hw1 : (wSeq (1 - 2 * 0) : ℤ) = 4 := rfl
          have hw2 : (wSeq (1 - 2 * 0 + 1) : ℤ) = 6 := rfl
          rcases hcoords with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ <;>
            exact ⟨hz0, hndvd, by rw [hr, hw1]; norm_num, by rw [hi, hw1]; norm_num,
              by rw [hr, hi, hw2]; norm_num⟩
      | m + 2 =>
        rcases Nat.even_or_odd' (m + 2) with ⟨k, hk_eq | hk_eq⟩
        · have hk1 : 1 ≤ k := by omega
          by_cases hz_prev : z ∈ baseOnePlusISet (2 * k - 1)
          · have hzU := (ih (2 * k - 1) (by omega)).subset ⟨hz_prev, hz0⟩
            rw [Set.mem_iUnion₂] at hzU ⊢
            rcases hzU with ⟨j, hj, s, hs, rfl⟩
            have hj_le : j ≤ (2 * k - 1) / 2 := by simp only [Finset.mem_range] at hj; omega
            refine ⟨j, Finset.mem_range.mpr (by rw [hk_eq]; omega), s, ?_, rfl⟩
            exact snowflakeSet_mono (by rw [hk_eq]; omega) hs
          · have hz_2k : z ∈ baseOnePlusISet (2 * k) := by rw [← hk_eq]; exact hz
            have hpow_2k : (⟨1, 1⟩ : GaussianInt) ^ (2 * k) =
                (⟨0, 1⟩ : GaussianInt) ^ k * (2 : GaussianInt) ^ k := by
              rw [pow_mul, one_add_i_sq_eq_two_i, mul_pow]
            obtain ⟨u, hu, hsub⟩ := exists_shift_mem_baseOnePlusISet_of_succ
              (n := 2 * k - 1) (by rwa [Nat.sub_add_cancel (by omega)]) hz_prev
            wlog hshift_eq : u = (⟨0, -1⟩ : GaussianInt) ^ k generalizing z u
            · have hu_inv : IsUnit ((⟨0, -1⟩ : GaussianInt) ^ k) :=
                (isUnit_iff_eq.mpr (by decide)).pow k
              let v : GaussianInt := (⟨0, -1⟩ : GaussianInt) ^ k * (↑hu.unit⁻¹ : GaussianInt)
              have hv : IsUnit v := hu_inv.mul (Units.isUnit _)
              have hz' := (unit_mul_mem_baseOnePlusISet_iff hv (2 * k) z).mpr hz_2k
              have hz0' : v * z ≠ 0 := mul_ne_zero hv.ne_zero hz0
              have hnz' : v * z ∉ baseOnePlusISet (2 * k - 1) := fun h ↦
                hz_prev ((unit_mul_mem_baseOnePlusISet_iff hv (2 * k - 1) z).mp h)
              have hsub' : v * z - (⟨0, -1⟩ : GaussianInt) ^ k *
                  (⟨1, 1⟩ : GaussianInt) ^ (2 * k - 1 + 1) ∈ baseOnePlusISet (2 * k - 1) := by
                have hvu : v * u = (⟨0, -1⟩ : GaussianInt) ^ k := by
                  simp [v, mul_assoc]
                have heq : v * z - (⟨0, -1⟩ : GaussianInt) ^ k *
                    (⟨1, 1⟩ : GaussianInt) ^ (2 * k - 1 + 1) =
                    v * (z - u * (⟨1, 1⟩ : GaussianInt) ^ (2 * k - 1 + 1)) := by
                  rw [← hvu]; ring
                rw [heq]
                exact (unit_mul_mem_baseOnePlusISet_iff hv _ _).mpr hsub
              have hres := this (v * z) hz0' (by rw [hk_eq]; exact hz') hnz' hz' _ hu_inv hsub' rfl
              rw [Set.mem_iUnion₂] at hres ⊢
              rcases hres with ⟨j, hj, s, hs, hs_eq⟩
              dsimp only at hs_eq
              rcases hv with ⟨v', hv'_eq⟩
              refine ⟨j, hj, (↑v'⁻¹ : GaussianInt) * s,
                (unit_mul_mem_snowflakeSet_iff (Units.isUnit _) _ s).mpr hs, ?_⟩
              calc (2 : GaussianInt) ^ j * ((↑v'⁻¹ : GaussianInt) * s)
                  = (↑v'⁻¹ : GaussianInt) * ((2 : GaussianInt) ^ j * s) := by ring
                _ = (↑v'⁻¹ : GaussianInt) * (v * z) := by rw [hs_eq]
                _ = (↑v'⁻¹ : GaussianInt) * ((v' : GaussianInt) * z) := by rw [hv'_eq]
                _ = z := by simp [← mul_assoc]
            subst hshift_eq
            have hterm : (⟨0, -1⟩ : GaussianInt) ^ k * (⟨1, 1⟩ : GaussianInt) ^ (2 * k - 1 + 1) =
                (2 : GaussianInt) ^ k := by
              rw [Nat.sub_add_cancel (by omega), hpow_2k, ← mul_assoc, ← mul_pow,
                show (⟨0, -1⟩ : GaussianInt) * ⟨0, 1⟩ = 1 by decide +kernel, one_pow, one_mul]
            rw [hterm] at hsub
            rcases eq_or_ne (z - (2 : GaussianInt) ^ k) 0 with hsub0 | hsub_ne
            · have hz_pow : z = (2 : GaussianInt) ^ k := sub_eq_zero.mp hsub0
              rw [Set.mem_iUnion₂]
              refine ⟨k, Finset.mem_range.mpr (by rw [hk_eq]; omega), 1, ?_, by simp [hz_pow]⟩
              rw [hk_eq, Nat.sub_self, snowflakeSet_zero_eq]; simp
            · have hIH := (ih (2 * k - 1) (by omega)).subset ⟨hsub, hsub_ne⟩
              rw [Set.mem_iUnion₂] at hIH
              rcases hIH with ⟨j, hj, s, hs, hs_eq⟩
              dsimp only at hs_eq
              have hj_lt : j < k := by simp only [Finset.mem_range] at hj; omega
              rw [mem_snowflakeSet_iff] at hs
              have hre_sub : |(z - (2 : GaussianInt) ^ k).re| ≤
                  (2 : ℤ) ^ j * ((wSeq (2 * k - 1 - 2 * j) : ℤ) - 2) ∧
                |(z - (2 : GaussianInt) ^ k).im| ≤
                  (2 : ℤ) ^ j * ((wSeq (2 * k - 1 - 2 * j) : ℤ) - 2) ∧
                |(z - (2 : GaussianInt) ^ k).re| + |(z - (2 : GaussianInt) ^ k).im| ≤
                  (2 : ℤ) ^ j * ((wSeq (2 * k - 1 - 2 * j + 1) : ℤ) - 3) := by
                have hbo := (mem_octagonalBound_iff _ _).mp hs.2.2
                have h2re : ((2 : GaussianInt) ^ j * s).re = (2 : ℤ) ^ j * s.re :=
                  two_pow_mul_re j s
                have h2im : ((2 : GaussianInt) ^ j * s).im = (2 : ℤ) ^ j * s.im :=
                  two_pow_mul_im j s
                rw [← hs_eq, h2re, h2im]
                have hlinf := hbo.1
                have hl1 := hbo.2
                rw [linfNorm_def] at hlinf
                rw [l1Norm_def] at hl1
                have hp0 : (0 : ℤ) ≤ (2 : ℤ) ^ j := pow_nonneg (by decide) j
                rw [abs_mul, abs_mul, abs_of_nonneg hp0]
                have hmax1 : |s.re| ≤ (wSeq (2 * k - 1 - 2 * j) : ℤ) - 2 :=
                  (le_max_left _ _).trans hlinf
                have hmax2 : |s.im| ≤ (wSeq (2 * k - 1 - 2 * j) : ℤ) - 2 :=
                  (le_max_right _ _).trans hlinf
                exact ⟨mul_le_mul_of_nonneg_left hmax1 hp0,
                  mul_le_mul_of_nonneg_left hmax2 hp0,
                  by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hl1 hp0⟩
              have hw1_scale : (2 : ℤ) ^ j * (wSeq (2 * k - 1 - 2 * j) : ℤ) =
                  wSeq (2 * k - 1) := by
                have heq : 2 * k - 1 = (2 * k - 1 - 2 * j) + 2 * j := by omega
                have h := wSeq_add_two_mul (2 * k - 1 - 2 * j) j
                rw [← heq] at h
                exact_mod_cast h.symm
              have hw2_scale : (2 : ℤ) ^ j * (wSeq (2 * k - 1 - 2 * j + 1) : ℤ) =
                  wSeq (2 * k) := by
                have heq : 2 * k = (2 * k - 1 - 2 * j + 1) + 2 * j := by omega
                have h := wSeq_add_two_mul (2 * k - 1 - 2 * j + 1) j
                rw [← heq] at h
                exact_mod_cast h.symm
              have hstep1 := wSeq_pred_two_mul_add_pow hk1
              have hstep2 := wSeq_two_mul_add_pow k
              have hz_re_sub : (z - (2 : GaussianInt) ^ k).re = z.re - (2 : ℤ) ^ k := by
                rw [re_sub, two_pow_re]
              have hz_im_sub : (z - (2 : GaussianInt) ^ k).im = z.im := by
                rw [im_sub, two_pow_im, sub_zero]
              rw [hz_re_sub, hz_im_sub] at hre_sub
              have hlinf_z : |z.re| ≤ (wSeq (2 * k) : ℤ) - 2 * (2 : ℤ) ^ j ∧
                  |z.im| ≤ (wSeq (2 * k) : ℤ) - 2 * (2 : ℤ) ^ j := by
                have h1 : (2 : ℤ) ^ j * ((wSeq (2 * k - 1 - 2 * j) : ℤ) - 2) =
                    (wSeq (2 * k - 1) : ℤ) - 2 * (2 : ℤ) ^ j := by
                  linarith [hw1_scale]
                have h2 : (wSeq (2 * k - 1) : ℤ) + (2 : ℤ) ^ k = (wSeq (2 * k) : ℤ) := by
                  exact_mod_cast hstep1
                have hp : (0 : ℤ) ≤ (2 : ℤ) ^ k := pow_nonneg (by decide) k
                refine ⟨?_, ?_⟩
                · have ha := hre_sub.1
                  rw [h1] at ha
                  have htri : |z.re| ≤ |z.re - (2 : ℤ) ^ k| + |(2 : ℤ) ^ k| := by
                    simpa [sub_add_cancel] using abs_add_le (z.re - (2 : ℤ) ^ k) ((2 : ℤ) ^ k)
                  rw [abs_of_nonneg hp] at htri
                  omega
                · have ha := hre_sub.2.1
                  rw [h1] at ha
                  omega
              have hl1_z : |z.re| + |z.im| ≤ (wSeq (2 * k + 1) : ℤ) - 3 * (2 : ℤ) ^ j := by
                have h1 : (2 : ℤ) ^ j * ((wSeq (2 * k - 1 - 2 * j + 1) : ℤ) - 3) =
                    (wSeq (2 * k) : ℤ) - 3 * (2 : ℤ) ^ j := by
                  linarith [hw2_scale]
                have h2 : (wSeq (2 * k) : ℤ) + (2 : ℤ) ^ k = (wSeq (2 * k + 1) : ℤ) := by
                  exact_mod_cast hstep2
                have hp : (0 : ℤ) ≤ (2 : ℤ) ^ k := pow_nonneg (by decide) k
                have ha := hre_sub.2.2
                rw [h1] at ha
                have htri : |z.re| ≤ |z.re - (2 : ℤ) ^ k| + (2 : ℤ) ^ k := by
                  simpa [sub_add_cancel, abs_of_nonneg hp] using
                    abs_add_le (z.re - (2 : ℤ) ^ k) ((2 : ℤ) ^ k)
                omega
              have htv_z : z.twoVal = j := by
                have hlt_tv : (z - (2 : GaussianInt) ^ k).twoVal <
                    ((2 : GaussianInt) ^ k).twoVal := by
                  have h1 : (z - (2 : GaussianInt) ^ k).twoVal = j := by
                    rw [← hs_eq, twoVal_eq_iff (hs_eq.symm ▸ hsub_ne) j]
                    have hp2 : (2 : GaussianInt) ^ j ∣ (2 : GaussianInt) ^ j * s :=
                      dvd_mul_right _ _
                    have hnd2 : ¬ (2 : GaussianInt) ^ (j + 1) ∣ (2 : GaussianInt) ^ j * s := by
                      rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero j (by decide))]
                      simpa using ((twoVal_eq_iff hs.1 0).mp hs.2.1).2
                    exact ⟨hp2, hnd2⟩
                  have h2 : ((2 : GaussianInt) ^ k).twoVal = k := by
                    rw [twoVal_eq_iff (pow_ne_zero k (by decide)) k]
                    refine ⟨dvd_rfl, ?_⟩
                    rw [two_pow_dvd_iff, pow_succ, two_pow_re]
                    rintro ⟨hdiv, _⟩
                    have hkpos : (0 : ℤ) < (2 : ℤ) ^ k := pow_pos (by decide) k
                    have hle := Int.le_of_dvd hkpos hdiv
                    omega
                  omega
                have hz_add : z = (z - (2 : GaussianInt) ^ k) + (2 : GaussianInt) ^ k := by ring
                rw [hz_add, twoVal_add_of_lt hsub_ne hlt_tv, ← hs_eq,
                  twoVal_eq_iff (hs_eq.symm ▸ hsub_ne) j]
                refine ⟨dvd_mul_right _ _, ?_⟩
                rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero j (by decide))]
                simpa using ((twoVal_eq_iff hs.1 0).mp hs.2.1).2
              obtain ⟨s', hs'_eq⟩ := two_pow_twoVal_dvd z
              rw [htv_z] at hs'_eq
              rw [Set.mem_iUnion₂]
              refine ⟨j, Finset.mem_range.mpr (by rw [hk_eq]; omega), s', ?_, hs'_eq.symm⟩
              have hs'_ne : s' ≠ 0 := by rintro rfl; exact hz0 (by simp [hs'_eq])
              have hs'_tv : s'.twoVal = 0 := by
                rw [twoVal_eq_iff hs'_ne 0, pow_zero, pow_one]
                refine ⟨one_dvd _, fun h ↦ not_two_pow_twoVal_add_one_dvd hz0 ?_⟩
                rw [htv_z, hs'_eq, pow_succ]
                exact mul_dvd_mul_left _ h
              rw [mem_snowflakeSet_iff]
              refine ⟨hs'_ne, hs'_tv, ?_⟩
              rw [mem_octagonalBound_iff]
              have hre_s' : z.re = (2 : ℤ) ^ j * s'.re := by
                rw [hs'_eq]; exact two_pow_mul_re j s'
              have him_s' : z.im = (2 : ℤ) ^ j * s'.im := by
                rw [hs'_eq]; exact two_pow_mul_im j s'
              have hpj : (0 : ℤ) < (2 : ℤ) ^ j := pow_pos (by decide) j
              have hsc_n : (wSeq (2 * k) : ℤ) = (2 : ℤ) ^ j * wSeq (2 * k - 2 * j) := by
                have heq : 2 * k = 2 * k - 2 * j + 2 * j := by omega
                have h := wSeq_add_two_mul (2 * k - 2 * j) j
                rw [← heq] at h; exact_mod_cast h
              have hsc_n1 : (wSeq (2 * k + 1) : ℤ) =
                  (2 : ℤ) ^ j * wSeq (2 * k - 2 * j + 1) := by
                have heq : 2 * k + 1 = (2 * k - 2 * j + 1) + 2 * j := by omega
                have h := wSeq_add_two_mul (2 * k - 2 * j + 1) j
                rw [← heq] at h; exact_mod_cast h
              rw [hk_eq]
              have hlinf_s' : s'.linfNorm ≤ (wSeq (2 * k - 2 * j) : ℤ) - 2 := by
                rw [linfNorm_def]
                have hm1 : |s'.re| ≤ (wSeq (2 * k - 2 * j) : ℤ) - 2 := by
                  apply Int.le_of_mul_le_mul_left _ hpj
                  rw [mul_sub, ← hsc_n]
                  conv_lhs => rw [← abs_of_pos hpj, ← abs_mul, ← hre_s']
                  linarith [hlinf_z.1]
                have hm2 : |s'.im| ≤ (wSeq (2 * k - 2 * j) : ℤ) - 2 := by
                  apply Int.le_of_mul_le_mul_left _ hpj
                  rw [mul_sub, ← hsc_n]
                  conv_lhs => rw [← abs_of_pos hpj, ← abs_mul, ← him_s']
                  linarith [hlinf_z.2]
                exact max_le hm1 hm2
              have hl1_s' : s'.l1Norm ≤ (wSeq (2 * k - 2 * j + 1) : ℤ) - 3 := by
                apply Int.le_of_mul_le_mul_left _ hpj
                rw [mul_sub, ← hsc_n1, l1Norm_def, mul_add]
                have hmr : (2 : ℤ) ^ j * |s'.re| = |z.re| := by
                  rw [← abs_of_pos hpj, ← abs_mul, ← hre_s']
                have hmi : (2 : ℤ) ^ j * |s'.im| = |z.im| := by
                  rw [← abs_of_pos hpj, ← abs_mul, ← him_s']
                rw [hmr, hmi]
                linarith [hl1_z]
              exact ⟨hlinf_s', hl1_s'⟩
        · have hk1 : 1 ≤ k := by omega
          by_cases hz_prev : z ∈ baseOnePlusISet (2 * k)
          · have hzU := (ih (2 * k) (by omega)).subset ⟨hz_prev, hz0⟩
            rw [Set.mem_iUnion₂] at hzU ⊢
            rcases hzU with ⟨j, hj, s, hs, rfl⟩
            have hj_le : j ≤ k := by simp only [Finset.mem_range] at hj; omega
            refine ⟨j, Finset.mem_range.mpr (by rw [hk_eq]; omega), s, ?_, rfl⟩
            exact snowflakeSet_mono (by rw [hk_eq]; omega) hs
          · have hz_2k1 : z ∈ baseOnePlusISet (2 * k + 1) := by rw [← hk_eq]; exact hz
            obtain ⟨u, hu, hsub⟩ := exists_shift_mem_baseOnePlusISet_of_succ
              (n := 2 * k) hz_2k1 hz_prev
            wlog hshift_eq : u = (⟨0, -1⟩ : GaussianInt) ^ k generalizing z u
            · have hu_inv : IsUnit ((⟨0, -1⟩ : GaussianInt) ^ k) :=
                (isUnit_iff_eq.mpr (by decide)).pow k
              let v : GaussianInt := (⟨0, -1⟩ : GaussianInt) ^ k * (↑hu.unit⁻¹ : GaussianInt)
              have hv : IsUnit v := hu_inv.mul (Units.isUnit _)
              have hz' := (unit_mul_mem_baseOnePlusISet_iff hv (2 * k + 1) z).mpr hz_2k1
              have hz0' : v * z ≠ 0 := mul_ne_zero hv.ne_zero hz0
              have hnz' : v * z ∉ baseOnePlusISet (2 * k) := fun h ↦
                hz_prev ((unit_mul_mem_baseOnePlusISet_iff hv (2 * k) z).mp h)
              have hsub' : v * z - (⟨0, -1⟩ : GaussianInt) ^ k *
                  (⟨1, 1⟩ : GaussianInt) ^ (2 * k + 1) ∈ baseOnePlusISet (2 * k) := by
                have hvu : v * u = (⟨0, -1⟩ : GaussianInt) ^ k := by
                  simp [v, mul_assoc]
                have heq : v * z - (⟨0, -1⟩ : GaussianInt) ^ k *
                    (⟨1, 1⟩ : GaussianInt) ^ (2 * k + 1) =
                    v * (z - u * (⟨1, 1⟩ : GaussianInt) ^ (2 * k + 1)) := by
                  rw [← hvu]; ring
                rw [heq]
                exact (unit_mul_mem_baseOnePlusISet_iff hv _ _).mpr hsub
              have hres := this (v * z) hz0' (by rw [hk_eq]; exact hz') hnz' hz' _ hu_inv hsub' rfl
              rw [Set.mem_iUnion₂] at hres ⊢
              rcases hres with ⟨j, hj, s, hs, hs_eq⟩
              dsimp only at hs_eq
              rcases hv with ⟨v', hv'_eq⟩
              refine ⟨j, hj, (↑v'⁻¹ : GaussianInt) * s,
                (unit_mul_mem_snowflakeSet_iff (Units.isUnit _) _ s).mpr hs, ?_⟩
              calc (2 : GaussianInt) ^ j * ((↑v'⁻¹ : GaussianInt) * s)
                  = (↑v'⁻¹ : GaussianInt) * ((2 : GaussianInt) ^ j * s) := by ring
                _ = (↑v'⁻¹ : GaussianInt) * (v * z) := by rw [hs_eq]
                _ = (↑v'⁻¹ : GaussianInt) * ((v' : GaussianInt) * z) := by rw [hv'_eq]
                _ = z := by simp [← mul_assoc]
            subst hshift_eq
            have hpow_2k1 : (⟨0, -1⟩ : GaussianInt) ^ k * (⟨1, 1⟩ : GaussianInt) ^ (2 * k + 1) =
                (2 : GaussianInt) ^ k * ⟨1, 1⟩ := by
              rw [pow_succ, ← mul_assoc, pow_mul, one_add_i_sq_eq_two_i, mul_pow, ← mul_assoc,
                ← mul_pow, show (⟨0, -1⟩ : GaussianInt) * ⟨0, 1⟩ = 1 by decide +kernel,
                one_pow, one_mul]
            rw [hpow_2k1] at hsub
            rcases eq_or_ne (z - (2 : GaussianInt) ^ k * ⟨1, 1⟩) 0 with hsub0 | hsub_ne'
            · have hz_eq : z = (2 : GaussianInt) ^ k * ⟨1, 1⟩ := sub_eq_zero.mp hsub0
              rw [Set.mem_iUnion₂]
              refine ⟨k, Finset.mem_range.mpr (by rw [hk_eq]; omega), ⟨1, 1⟩, ?_, hz_eq.symm⟩
              rw [hk_eq, show 2 * k + 1 - 2 * k = 1 by omega, mem_snowflakeSet_def]
              simp only [wSeq_one, Nat.cast_ofNat]
              refine ⟨by decide, by decide, by decide, by decide, by decide⟩
            · have hIH := (ih (2 * k) (by omega)).subset ⟨hsub, hsub_ne'⟩
              rw [Set.mem_iUnion₂] at hIH
              rcases hIH with ⟨j, hj, s, hs, hs_eq⟩
              dsimp only at hs_eq
              have hj_le : j ≤ k := by simp only [Finset.mem_range] at hj; omega
              have hs_mem := hs
              rw [mem_snowflakeSet_iff] at hs
              have hre_sub : |(z - (2 : GaussianInt) ^ k * ⟨1, 1⟩).re| ≤
                  (2 : ℤ) ^ j * ((wSeq (2 * k - 2 * j) : ℤ) - 2) ∧
                |(z - (2 : GaussianInt) ^ k * ⟨1, 1⟩).im| ≤
                  (2 : ℤ) ^ j * ((wSeq (2 * k - 2 * j) : ℤ) - 2) ∧
                |(z - (2 : GaussianInt) ^ k * ⟨1, 1⟩).re| +
                    |(z - (2 : GaussianInt) ^ k * ⟨1, 1⟩).im| ≤
                  (2 : ℤ) ^ j * ((wSeq (2 * k - 2 * j + 1) : ℤ) - 3) := by
                have hbo := (mem_octagonalBound_iff _ _).mp hs.2.2
                have h2re : ((2 : GaussianInt) ^ j * s).re = (2 : ℤ) ^ j * s.re :=
                  two_pow_mul_re j s
                have h2im : ((2 : GaussianInt) ^ j * s).im = (2 : ℤ) ^ j * s.im :=
                  two_pow_mul_im j s
                rw [← hs_eq, h2re, h2im]
                have hlinf := hbo.1
                have hl1 := hbo.2
                rw [linfNorm_def] at hlinf
                rw [l1Norm_def] at hl1
                have hp0 : (0 : ℤ) ≤ (2 : ℤ) ^ j := pow_nonneg (by decide) j
                rw [abs_mul, abs_mul, abs_of_nonneg hp0]
                exact ⟨mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hlinf) hp0,
                  mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hlinf) hp0,
                  by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hl1 hp0⟩
              have hw1_scale : (2 : ℤ) ^ j * (wSeq (2 * k - 2 * j) : ℤ) = wSeq (2 * k) := by
                have heq : 2 * k = 2 * k - 2 * j + 2 * j := by omega
                have h := wSeq_add_two_mul (2 * k - 2 * j) j
                rw [← heq] at h; exact_mod_cast h.symm
              have hw2_scale : (2 : ℤ) ^ j * (wSeq (2 * k - 2 * j + 1) : ℤ) =
                  wSeq (2 * k + 1) := by
                have heq : 2 * k + 1 = (2 * k - 2 * j + 1) + 2 * j := by omega
                have h := wSeq_add_two_mul (2 * k - 2 * j + 1) j
                rw [← heq] at h; exact_mod_cast h.symm
              have hstep1 := wSeq_two_mul_add_pow k
              have hstep2 := wSeq_pred_two_mul_add_pow (k := k + 1) (by omega)
              rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
                show 2 * (k + 1) = 2 * k + 2 by omega] at hstep2
              have hshift_re : ((2 : GaussianInt) ^ k * ⟨1, 1⟩).re = (2 : ℤ) ^ k := by
                simpa using two_pow_mul_re k ⟨1, 1⟩
              have hshift_im : ((2 : GaussianInt) ^ k * ⟨1, 1⟩).im = (2 : ℤ) ^ k := by
                simpa using two_pow_mul_im k ⟨1, 1⟩
              rw [re_sub, im_sub, hshift_re, hshift_im] at hre_sub
              have hp : (0 : ℤ) ≤ (2 : ℤ) ^ k := pow_nonneg (by decide) k
              have hlinf_z : |z.re| ≤ (wSeq (2 * k + 1) : ℤ) - 2 * (2 : ℤ) ^ j ∧
                  |z.im| ≤ (wSeq (2 * k + 1) : ℤ) - 2 * (2 : ℤ) ^ j := by
                have h1 : (2 : ℤ) ^ j * ((wSeq (2 * k - 2 * j) : ℤ) - 2) =
                    (wSeq (2 * k) : ℤ) - 2 * (2 : ℤ) ^ j := by linarith [hw1_scale]
                have h2 : (wSeq (2 * k) : ℤ) + (2 : ℤ) ^ k = (wSeq (2 * k + 1) : ℤ) := by
                  exact_mod_cast hstep1
                have htr1 : |z.re| ≤ |z.re - (2 : ℤ) ^ k| + (2 : ℤ) ^ k := by
                  simpa [sub_add_cancel, abs_of_nonneg hp] using
                    abs_add_le (z.re - (2 : ℤ) ^ k) ((2 : ℤ) ^ k)
                have htr2 : |z.im| ≤ |z.im - (2 : ℤ) ^ k| + (2 : ℤ) ^ k := by
                  simpa [sub_add_cancel, abs_of_nonneg hp] using
                    abs_add_le (z.im - (2 : ℤ) ^ k) ((2 : ℤ) ^ k)
                omega
              have hl1_z : |z.re| + |z.im| ≤ (wSeq (2 * k + 2) : ℤ) - 3 * (2 : ℤ) ^ j := by
                have h1 : (2 : ℤ) ^ j * ((wSeq (2 * k - 2 * j + 1) : ℤ) - 3) =
                    (wSeq (2 * k + 1) : ℤ) - 3 * (2 : ℤ) ^ j := by linarith [hw2_scale]
                have h2 : (wSeq (2 * k + 1) : ℤ) + (2 : ℤ) ^ (k + 1) = (wSeq (2 * k + 2) : ℤ) := by
                  exact_mod_cast hstep2
                have hp1 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
                have htr1 : |z.re| ≤ |z.re - (2 : ℤ) ^ k| + (2 : ℤ) ^ k := by
                  simpa [sub_add_cancel, abs_of_nonneg hp] using
                    abs_add_le (z.re - (2 : ℤ) ^ k) ((2 : ℤ) ^ k)
                have htr2 : |z.im| ≤ |z.im - (2 : ℤ) ^ k| + (2 : ℤ) ^ k := by
                  simpa [sub_add_cancel, abs_of_nonneg hp] using
                    abs_add_le (z.im - (2 : ℤ) ^ k) ((2 : ℤ) ^ k)
                omega
              have htv_z : z.twoVal = j := by
                rcases eq_or_lt_of_le hj_le with rfl | hlt_jk
                · rw [Nat.sub_self, snowflakeSet_zero_eq] at hs_mem
                  have hsub_s : z - (2 : GaussianInt) ^ j * ⟨1, 1⟩ = (2 : GaussianInt) ^ j * s :=
                    hs_eq.symm
                  have hz_val : z = (2 : GaussianInt) ^ j * (s + ⟨1, 1⟩) := by
                    calc z = (z - (2 : GaussianInt) ^ j * ⟨1, 1⟩) +
                          (2 : GaussianInt) ^ j * ⟨1, 1⟩ := by ring
                      _ = (2 : GaussianInt) ^ j * (s + ⟨1, 1⟩) := by rw [hsub_s]; ring
                  have hsp_ne : s + ⟨1, 1⟩ ≠ 0 := by
                    intro h; rw [h, mul_zero] at hz_val; exact hz0 hz_val
                  have hsp_tv : (s + ⟨1, 1⟩).twoVal = 0 := by
                    have hsum_unit : ¬ (2 : GaussianInt) ∣ (s + ⟨1, 1⟩) := by
                      rw [← pow_one (2 : GaussianInt), two_pow_dvd_iff, pow_one]
                      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs_mem
                      rcases hs_mem with rfl | rfl | rfl | rfl <;> decide
                    rw [twoVal_eq_iff hsp_ne 0, pow_zero, pow_one]
                    exact ⟨one_dvd _, hsum_unit⟩
                  rw [hz_val, twoVal_eq_iff (hz_val ▸ hz0) j]
                  refine ⟨dvd_mul_right _ _, ?_⟩
                  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero j (by decide))]
                  simpa using ((twoVal_eq_iff hsp_ne 0).mp hsp_tv).2
                · have hlt_tv : (z - (2 : GaussianInt) ^ k * ⟨1, 1⟩).twoVal <
                      ((2 : GaussianInt) ^ k * ⟨1, 1⟩).twoVal := by
                    have h1 : (z - (2 : GaussianInt) ^ k * ⟨1, 1⟩).twoVal = j := by
                      rw [← hs_eq, twoVal_eq_iff (hs_eq.symm ▸ hsub_ne') j]
                      refine ⟨dvd_mul_right _ _, ?_⟩
                      rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero j (by decide))]
                      simpa using ((twoVal_eq_iff hs.1 0).mp hs.2.1).2
                    have h2 : ((2 : GaussianInt) ^ k * ⟨1, 1⟩).twoVal = k := by
                      rw [twoVal_eq_iff (mul_ne_zero (pow_ne_zero k (by decide)) (by decide)) k]
                      refine ⟨dvd_mul_right _ _, ?_⟩
                      rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero k (by decide)),
                        ← pow_one (2 : GaussianInt), two_pow_dvd_iff, pow_one]
                      decide
                    omega
                  have hz_add : z =
                      (z - (2 : GaussianInt) ^ k * ⟨1, 1⟩) + (2 : GaussianInt) ^ k * ⟨1, 1⟩ := by
                    ring
                  rw [hz_add, twoVal_add_of_lt hsub_ne' hlt_tv, ← hs_eq,
                    twoVal_eq_iff (hs_eq.symm ▸ hsub_ne') j]
                  refine ⟨dvd_mul_right _ _, ?_⟩
                  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero j (by decide))]
                  simpa using ((twoVal_eq_iff hs.1 0).mp hs.2.1).2
              obtain ⟨s', hs'_eq⟩ := two_pow_twoVal_dvd z
              rw [htv_z] at hs'_eq
              rw [Set.mem_iUnion₂]
              refine ⟨j, Finset.mem_range.mpr (by rw [hk_eq]; omega), s', ?_, hs'_eq.symm⟩
              have hs'_ne : s' ≠ 0 := by rintro rfl; exact hz0 (by simp [hs'_eq])
              have hs'_tv : s'.twoVal = 0 := by
                rw [twoVal_eq_iff hs'_ne 0, pow_zero, pow_one]
                refine ⟨one_dvd _, fun h ↦ not_two_pow_twoVal_add_one_dvd hz0 ?_⟩
                rw [htv_z, hs'_eq, pow_succ]
                exact mul_dvd_mul_left _ h
              rw [mem_snowflakeSet_iff]
              refine ⟨hs'_ne, hs'_tv, ?_⟩
              rw [mem_octagonalBound_iff]
              have hre_s' : z.re = (2 : ℤ) ^ j * s'.re := by
                rw [hs'_eq]; exact two_pow_mul_re j s'
              have him_s' : z.im = (2 : ℤ) ^ j * s'.im := by
                rw [hs'_eq]; exact two_pow_mul_im j s'
              have hpj : (0 : ℤ) < (2 : ℤ) ^ j := pow_pos (by decide) j
              have hsc_n : (wSeq (2 * k + 1) : ℤ) =
                  (2 : ℤ) ^ j * wSeq (2 * k + 1 - 2 * j) := by
                have heq : 2 * k + 1 = 2 * k + 1 - 2 * j + 2 * j := by omega
                have h := wSeq_add_two_mul (2 * k + 1 - 2 * j) j
                rw [← heq] at h; exact_mod_cast h
              have hsc_n1 : (wSeq (2 * k + 2) : ℤ) =
                  (2 : ℤ) ^ j * wSeq (2 * k + 1 - 2 * j + 1) := by
                have heq : 2 * k + 2 = (2 * k + 1 - 2 * j + 1) + 2 * j := by omega
                have h := wSeq_add_two_mul (2 * k + 1 - 2 * j + 1) j
                rw [← heq] at h; exact_mod_cast h
              rw [hk_eq]
              have hlinf_s' : s'.linfNorm ≤ (wSeq (2 * k + 1 - 2 * j) : ℤ) - 2 := by
                rw [linfNorm_def]
                have hm1 : |s'.re| ≤ (wSeq (2 * k + 1 - 2 * j) : ℤ) - 2 := by
                  apply Int.le_of_mul_le_mul_left _ hpj
                  rw [mul_sub, ← hsc_n]
                  conv_lhs => rw [← abs_of_pos hpj, ← abs_mul, ← hre_s']
                  linarith [hlinf_z.1]
                have hm2 : |s'.im| ≤ (wSeq (2 * k + 1 - 2 * j) : ℤ) - 2 := by
                  apply Int.le_of_mul_le_mul_left _ hpj
                  rw [mul_sub, ← hsc_n]
                  conv_lhs => rw [← abs_of_pos hpj, ← abs_mul, ← him_s']
                  linarith [hlinf_z.2]
                exact max_le hm1 hm2
              have hl1_s' : s'.l1Norm ≤ (wSeq (2 * k + 1 - 2 * j + 1) : ℤ) - 3 := by
                apply Int.le_of_mul_le_mul_left _ hpj
                rw [mul_sub, ← hsc_n1, l1Norm_def, mul_add]
                have hmr : (2 : ℤ) ^ j * |s'.re| = |z.re| := by
                  rw [← abs_of_pos hpj, ← abs_mul, ← hre_s']
                have hmi : (2 : ℤ) ^ j * |s'.im| = |z.im| := by
                  rw [← abs_of_pos hpj, ← abs_mul, ← him_s']
                rw [hmr, hmi]
                linarith [hl1_z]
              exact ⟨hlinf_s', hl1_s'⟩
    · intro hzU
      rw [Set.mem_iUnion₂] at hzU
      rcases hzU with ⟨j, hj, s, hs, rfl⟩
      have hj_le : 2 * j ≤ n := by simp only [Finset.mem_range] at hj; omega
      have hs_ne := (mem_snowflakeSet_iff _ _).mp hs |>.1
      have hz_ne : (2 : GaussianInt) ^ j * s ≠ 0 := mul_ne_zero (pow_ne_zero j (by decide)) hs_ne
      refine ⟨?_, by simpa using hz_ne⟩
      rcases j with _ | j
      · change (2 : GaussianInt) ^ 0 * s ∈ baseOnePlusISet n
        rw [pow_zero, one_mul]
        rw [Nat.sub_zero] at hs
        match n with
        | 0 =>
          rw [snowflakeSet_zero_eq] at hs
          rw [mem_baseOnePlusISet_zero_iff, mem_baseDigits_iff]
          rcases hs with rfl | rfl | rfl | rfl <;> simp [isUnit_iff_eq]
        | 1 =>
          by_cases hs0 : s ∈ snowflakeSet 0
          · exact baseOnePlusISet_mono (by omega)
              (((ih 0 (by omega)).symm.subset (Set.mem_iUnion₂.mpr
                ⟨0, Finset.mem_range.mpr (by omega), s, hs0, by simp⟩)).1)
          · refine mem_baseOnePlusISet_of_aligned_snowflakeSet hs hs0 fun t ht ht0 ht_ord ↦ ?_
            have hmem1 := (mem_snowflakeSet_def 1 t).mp ht
            simp only [wSeq_one, Nat.cast_ofNat] at hmem1
            have hnot0 : t.re > 1 ∨ t.re + t.im > 1 := by
              by_contra hcon
              apply ht0
              rw [mem_snowflakeSet_def]
              simp only [wSeq_zero, zero_add, wSeq_one, Nat.cast_ofNat]
              have htre : |t.re| = t.re := abs_of_nonneg (by omega)
              have htim : |t.im| = t.im := abs_of_nonneg (by omega)
              refine ⟨hmem1.1, hmem1.2.1, by omega, by omega, by omega⟩
            have hsub_s : t - ⟨1, 1⟩ ∈ baseOnePlusISet 0 := by
              rw [mem_baseOnePlusISet_zero_iff]
              have hw2 : (wSeq (1 + 1) : ℤ) = 6 := rfl
              have htre : |t.re| = t.re := abs_of_nonneg (by omega)
              have htim : |t.im| = t.im := abs_of_nonneg (by omega)
              have hd_cases : (t.re = 1 ∧ t.im = 1) ∨ (t.re = 2 ∧ t.im = 1) ∨
                  (t.re = 2 ∧ t.im = 0) := by omega
              rcases hd_cases with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩
              · have : t - ⟨1, 1⟩ = 0 := by ext <;> simp [hr, hi]
                rw [this]; simp
              · have : t - ⟨1, 1⟩ = 1 := by ext <;> simp [hr, hi]
                rw [this]; simp
              · exfalso
                apply hmem1.2.1
                rw [hr, hi]; decide
            have hs_eq : t = (t - ⟨1, 1⟩) + 1 * (⟨1, 1⟩ : GaussianInt) ^ 1 := by ring
            rw [hs_eq]
            exact mem_baseOnePlusISet_succ_of_add hsub_s (by simp)
        | m + 2 =>
          rcases Nat.even_or_odd' (m + 2) with ⟨k, hk_eq | hk_eq⟩
          · have hk1 : 1 ≤ k := by omega
            by_cases hs_prev : s ∈ snowflakeSet (2 * k - 1)
            · exact baseOnePlusISet_mono (by rw [hk_eq]; omega)
                (((ih (2 * k - 1) (by omega)).symm.subset (Set.mem_iUnion₂.mpr
                  ⟨0, Finset.mem_range.mpr (by omega), s, hs_prev, by simp⟩)).1)
            · refine mem_baseOnePlusISet_of_aligned_snowflakeSet hs hs_prev
                fun s hs hsp hre_ge ↦ ?_
              have hs_def := (mem_snowflakeSet_def (m + 2) s).mp hs
              rw [hk_eq] at hs_def
              have hnot_prev : s.re > (wSeq (2 * k - 1) : ℤ) - 2 ∨
                  s.re + s.im > (wSeq (2 * k) : ℤ) - 3 := by
                by_contra hcon
                apply hsp
                rw [mem_snowflakeSet_def]
                rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)]
                have hre_abs : |s.re| = s.re := abs_of_nonneg (by omega)
                have him_abs : |s.im| = s.im := abs_of_nonneg (by omega)
                refine ⟨hs_def.1, hs_def.2.1, ?_, ?_, ?_⟩ <;> omega
              have h2k_le_w : (2 : ℤ) ^ k ≤ (wSeq (2 * k - 1) : ℤ) - 2 := by
                rcases Nat.exists_eq_add_of_le' hk1 with ⟨r, rfl⟩
                rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, wSeq_two_mul_add_one]
                push_cast
                have hp : (1 : ℤ) ≤ 2 ^ r := pow_pos (by decide : (0 : ℤ) < 2) r
                have h2 : (2 : ℤ) ^ (r + 2) = 4 * 2 ^ r := by ring
                have h3 : (2 : ℤ) ^ (r + 1) = 2 * 2 ^ r := by ring
                omega
              have h2k_le_sre : (2 : ℤ) ^ k ≤ s.re := by
                rcases hnot_prev with hr | hsum
                · omega
                · have hw_2k : (wSeq (2 * k) : ℤ) = 3 * (2 : ℤ) ^ k := by
                    rw [wSeq_two_mul]; push_cast; ring
                  omega
              have hs_sub_mem : s - (2 : GaussianInt) ^ k ∈ baseOnePlusISet (2 * k - 1) := by
                rcases eq_or_ne (s - (2 : GaussianInt) ^ k) 0 with h0 | hne
                · rw [h0]; exact zero_mem_baseOnePlusISet _
                · have hs_sub_sn : s - (2 : GaussianInt) ^ k ∈ snowflakeSet (2 * k - 1) := by
                    rw [mem_snowflakeSet_def, Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)]
                    have hre_sub : (s - (2 : GaussianInt) ^ k).re = s.re - (2 : ℤ) ^ k := by
                      rw [re_sub, two_pow_re]
                    have him_sub : (s - (2 : GaussianInt) ^ k).im = s.im := by
                      rw [im_sub, two_pow_im, sub_zero]
                    have hstep1 : (wSeq (2 * k - 1) : ℤ) + (2 : ℤ) ^ k = wSeq (2 * k) := by
                      exact_mod_cast wSeq_pred_two_mul_add_pow hk1
                    have hstep2 : (wSeq (2 * k) : ℤ) + (2 : ℤ) ^ k = wSeq (2 * k + 1) := by
                      exact_mod_cast wSeq_two_mul_add_pow k
                    have h_no2 : ¬ (2 ∣ Int.gcd (s.re - (2 : ℤ) ^ k) s.im) := by
                      intro h2g
                      apply hs_def.2.1
                      rw [Int.gcd_eq_natAbs_gcd_natAbs, Nat.dvd_gcd_iff] at h2g ⊢
                      have h2r : (2 : ℤ) ∣ s.re - (2 : ℤ) ^ k :=
                        Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h2g.1)
                      have h2p : (2 : ℤ) ∣ (2 : ℤ) ^ k := dvd_pow_self 2 (by omega)
                      have h2sre : (2 : ℤ) ∣ s.re := by
                        simpa using dvd_add h2r h2p
                      exact ⟨Int.ofNat_dvd_left.mp h2sre, h2g.2⟩
                    have hbound_im : s.im ≤ (wSeq (2 * k - 1) : ℤ) - 2 := by
                      have hre_abs : |s.re| = s.re := abs_of_nonneg (by omega)
                      have him_abs : |s.im| = s.im := abs_of_nonneg (by omega)
                      have h1 : 2 * s.im ≤ (wSeq (2 * k + 1) : ℤ) - 3 := by omega
                      have hw21 : (wSeq (2 * k + 1) : ℤ) = 2 * (wSeq (2 * k - 1) : ℤ) := by
                        rcases Nat.exists_eq_add_of_le' hk1 with ⟨r, rfl⟩
                        rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 2 by ring,
                          show 2 * (r + 1) - 1 = 2 * r + 1 by omega, wSeq_add_two]
                        push_cast; ring
                      omega
                    have hre_abs : |s.re| = s.re := abs_of_nonneg (by omega)
                    have him_abs : |s.im| = s.im := abs_of_nonneg (by omega)
                    have hsub_abs : |s.re - (2 : ℤ) ^ k| = s.re - (2 : ℤ) ^ k :=
                      abs_of_nonneg (by omega)
                    refine ⟨hne, ?_, ?_, ?_, ?_⟩
                    · rw [hre_sub, him_sub]; exact h_no2
                    · rw [hre_sub, hsub_abs]; omega
                    · rw [him_sub, him_abs]; exact hbound_im
                    · rw [hre_sub, him_sub, hsub_abs, him_abs]; omega
                  exact ((ih (2 * k - 1) (by omega)).symm.subset (Set.mem_iUnion₂.mpr
                    ⟨0, Finset.mem_range.mpr (by omega), _, hs_sub_sn, by simp⟩)).1
              have hshift_u : (2 : GaussianInt) ^ k =
                  (⟨0, -1⟩ : GaussianInt) ^ k * (⟨1, 1⟩ : GaussianInt) ^ (2 * k) := by
                rw [pow_mul, one_add_i_sq_eq_two_i, mul_pow, ← mul_assoc, ← mul_pow,
                  show (⟨0, -1⟩ : GaussianInt) * ⟨0, 1⟩ = 1 by decide +kernel, one_pow, one_mul]
              have hs_decomp : s = (s - (2 : GaussianInt) ^ k) +
                  (⟨0, -1⟩ : GaussianInt) ^ k * (⟨1, 1⟩ : GaussianInt) ^ (2 * k - 1 + 1) := by
                rw [Nat.sub_add_cancel (by omega), ← hshift_u]; ring
              rw [hk_eq, hs_decomp, show 2 * k = 2 * k - 1 + 1 by omega]
              exact mem_baseOnePlusISet_succ_of_add hs_sub_mem
                ((mem_baseDigits_iff _).mpr (Or.inr ((isUnit_iff_eq.mpr (by decide)).pow k)))
          · have hk1 : 1 ≤ k := by omega
            by_cases hs_prev : s ∈ snowflakeSet (2 * k)
            · exact baseOnePlusISet_mono (by rw [hk_eq]; omega)
                (((ih (2 * k) (by omega)).symm.subset (Set.mem_iUnion₂.mpr
                  ⟨0, Finset.mem_range.mpr (by omega), s, hs_prev, by simp⟩)).1)
            · refine mem_baseOnePlusISet_of_aligned_snowflakeSet hs hs_prev
                fun s hs hsp hre_ge ↦ ?_
              have hs_def := (mem_snowflakeSet_def (m + 2) s).mp hs
              rw [hk_eq] at hs_def
              have hre_abs : |s.re| = s.re := abs_of_nonneg (by omega)
              have him_abs : |s.im| = s.im := abs_of_nonneg (by omega)
              have hnot_prev : s.re > (wSeq (2 * k) : ℤ) - 2 ∨
                  s.re + s.im > (wSeq (2 * k + 1) : ℤ) - 3 := by
                by_contra hcon
                apply hsp
                rw [mem_snowflakeSet_def]
                refine ⟨hs_def.1, hs_def.2.1, ?_, ?_, ?_⟩ <;> omega
              have h2k1_le_sre : 2 * (2 : ℤ) ^ k - 1 ≤ s.re := by
                have hw2k : (wSeq (2 * k) : ℤ) = 3 * (2 : ℤ) ^ k := by
                  rw [wSeq_two_mul]; push_cast; ring
                have hw2k1 : (wSeq (2 * k + 1) : ℤ) = 4 * (2 : ℤ) ^ k := by
                  rw [wSeq_two_mul_add_one]; push_cast; ring
                have hp : (1 : ℤ) ≤ (2 : ℤ) ^ k := pow_pos (by decide : (0 : ℤ) < 2) k
                rcases hnot_prev with hr | hsum <;> omega
              have hs_sub_mem : s - (2 : GaussianInt) ^ k * ⟨1, 1⟩ ∈ baseOnePlusISet (2 * k) := by
                rcases eq_or_ne (s - (2 : GaussianInt) ^ k * ⟨1, 1⟩) 0 with h0 | hne
                · rw [h0]; exact zero_mem_baseOnePlusISet _
                · have hre_sh : ((2 : GaussianInt) ^ k * ⟨1, 1⟩).re = (2 : ℤ) ^ k := by
                    simpa using two_pow_mul_re k ⟨1, 1⟩
                  have him_sh : ((2 : GaussianInt) ^ k * ⟨1, 1⟩).im = (2 : ℤ) ^ k := by
                    simpa using two_pow_mul_im k ⟨1, 1⟩
                  have hs_sub_sn : s - (2 : GaussianInt) ^ k * ⟨1, 1⟩ ∈ snowflakeSet (2 * k) := by
                    rw [mem_snowflakeSet_def]
                    have h_no2 : ¬ (2 ∣ Int.gcd (s.re - (2 : ℤ) ^ k) (s.im - (2 : ℤ) ^ k)) := by
                      intro h2g
                      apply hs_def.2.1
                      rw [Int.gcd_eq_natAbs_gcd_natAbs, Nat.dvd_gcd_iff] at h2g ⊢
                      have h2r : (2 : ℤ) ∣ s.re - (2 : ℤ) ^ k :=
                        Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h2g.1)
                      have h2i : (2 : ℤ) ∣ s.im - (2 : ℤ) ^ k :=
                        Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h2g.2)
                      have h2p : (2 : ℤ) ∣ (2 : ℤ) ^ k := dvd_pow_self 2 (by omega)
                      have h2sre : (2 : ℤ) ∣ s.re := by simpa using dvd_add h2r h2p
                      have h2sim : (2 : ℤ) ∣ s.im := by simpa using dvd_add h2i h2p
                      exact ⟨Int.ofNat_dvd_left.mp h2sre, Int.ofNat_dvd_left.mp h2sim⟩
                    have hstep1 : (wSeq (2 * k) : ℤ) + (2 : ℤ) ^ k = wSeq (2 * k + 1) := by
                      exact_mod_cast wSeq_two_mul_add_pow k
                    have hstep2 :
                        (wSeq (2 * k + 1) : ℤ) + (2 : ℤ) ^ (k + 1) = wSeq (2 * k + 2) := by
                      have h := wSeq_pred_two_mul_add_pow (k := k + 1) (by omega)
                      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
                        show 2 * (k + 1) = 2 * k + 2 by omega] at h
                      exact_mod_cast h
                    have hw2k : (wSeq (2 * k) : ℤ) = 3 * (2 : ℤ) ^ k := by
                      rw [wSeq_two_mul]; push_cast; ring
                    have hw2k1 : (wSeq (2 * k + 1) : ℤ) = 4 * (2 : ℤ) ^ k := by
                      rw [wSeq_two_mul_add_one]; push_cast; ring
                    have hw2k2 : (wSeq (2 * k + 1 + 1) : ℤ) = 6 * (2 : ℤ) ^ k := by
                      rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, wSeq_add_two]
                      push_cast; rw [hw2k]; ring
                    have h_im_le : s.im ≤ (wSeq (2 * k) : ℤ) - 2 := by omega
                    have h_re_sub_nn : 0 ≤ s.re - (2 : ℤ) ^ k := by
                      have hp : (1 : ℤ) ≤ (2 : ℤ) ^ k := pow_pos (by decide : (0 : ℤ) < 2) k
                      omega
                    have h_sum_le : |s.re - (2 : ℤ) ^ k| + |s.im - (2 : ℤ) ^ k| ≤
                        (wSeq (2 * k + 1) : ℤ) - 3 := by
                      have hp : (1 : ℤ) ≤ (2 : ℤ) ^ k := pow_pos (by decide : (0 : ℤ) < 2) k
                      rcases lt_trichotomy s.im ((2 : ℤ) ^ k) with him_lt | him_eq | him_gt
                      · by_cases him0 : s.im = 0
                        · have hsre_odd : ¬ (2 : ℤ) ∣ s.re := by
                            intro h2r; apply hs_def.2.1
                            rw [Int.gcd_eq_natAbs_gcd_natAbs, Nat.dvd_gcd_iff]
                            exact ⟨Int.ofNat_dvd_left.mp h2r, by simp [him0]⟩
                          have hsre_le : s.re ≤ 4 * (2 : ℤ) ^ k - 3 := by
                            have hle : s.re ≤ 4 * (2 : ℤ) ^ k - 2 := by omega
                            have hmod : s.re % 2 ≠ 0 :=
                              fun hm ↦ hsre_odd (Int.dvd_of_emod_eq_zero hm)
                            have hpow_even : (4 * (2 : ℤ) ^ k - 2) % 2 = 0 := by omega
                            omega
                          rw [him0, zero_sub, abs_neg,
                            abs_of_nonneg (pow_nonneg (by decide : (0 : ℤ) ≤ 2) k),
                            abs_of_nonneg h_re_sub_nn]
                          omega
                        · rw [abs_of_nonneg h_re_sub_nn, abs_of_neg (by omega)]; omega
                      · rw [him_eq, sub_self, abs_zero, abs_of_nonneg h_re_sub_nn]
                        omega
                      · have h2p1 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
                        rw [abs_of_nonneg h_re_sub_nn, abs_of_nonneg (by omega)]
                        omega
                    refine ⟨hne, ?_, ?_, ?_, ?_⟩
                    · rw [re_sub, im_sub, hre_sh, him_sh]; exact h_no2
                    · rw [re_sub, hre_sh, abs_of_nonneg h_re_sub_nn]; omega
                    · rw [im_sub, him_sh]
                      have hp : (0 : ℤ) ≤ (2 : ℤ) ^ k := pow_nonneg (by decide) k
                      rw [abs_le]; omega
                    · rw [re_sub, im_sub, hre_sh, him_sh]; exact h_sum_le
                  exact ((ih (2 * k) (by omega)).symm.subset (Set.mem_iUnion₂.mpr
                    ⟨0, Finset.mem_range.mpr (by omega), _, hs_sub_sn, by simp⟩)).1
              have hshift_u : (2 : GaussianInt) ^ k * ⟨1, 1⟩ =
                  (⟨0, -1⟩ : GaussianInt) ^ k * (⟨1, 1⟩ : GaussianInt) ^ (2 * k + 1) := by
                rw [pow_succ, ← mul_assoc, pow_mul, one_add_i_sq_eq_two_i, mul_pow, ← mul_assoc,
                  ← mul_pow, show (⟨0, -1⟩ : GaussianInt) * ⟨0, 1⟩ = 1 by decide +kernel,
                  one_pow, one_mul]
              have hs_decomp : s = (s - (2 : GaussianInt) ^ k * ⟨1, 1⟩) +
                  (⟨0, -1⟩ : GaussianInt) ^ k * (⟨1, 1⟩ : GaussianInt) ^ (2 * k + 1) := by
                rw [← hshift_u]; ring
              rw [hk_eq, hs_decomp]
              exact mem_baseOnePlusISet_succ_of_add hs_sub_mem
                ((mem_baseDigits_iff _).mpr (Or.inr ((isUnit_iff_eq.mpr (by decide)).pow k)))
      · change (2 : GaussianInt) ^ (j + 1) * s ∈ baseOnePlusISet n
        have hprev : (2 : GaussianInt) ^ j * s ∈ baseOnePlusISet (n - 2) :=
          ((ih (n - 2) (by omega)).symm.subset (Set.mem_iUnion₂.mpr
            ⟨j, Finset.mem_range.mpr (by omega), s,
              by rwa [show n - 2 - 2 * j = n - 2 * (j + 1) by omega], rfl⟩)).1
        have hstep : (⟨1, 1⟩ : GaussianInt) ^ 2 * ((2 : GaussianInt) ^ j * s) ∈
            baseOnePlusISet n := by
          have hmem := one_add_i_pow_mul_mem_baseOnePlusISet (k := 2) hprev
          rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at hmem
        have hpow : (2 : GaussianInt) = ⟨0, -1⟩ * (⟨1, 1⟩ : GaussianInt) ^ 2 := by decide +kernel
        have heq : (2 : GaussianInt) ^ (j + 1) * s =
            ⟨0, -1⟩ * ((⟨1, 1⟩ : GaussianInt) ^ 2 * ((2 : GaussianInt) ^ j * s)) := by
          rw [pow_succ', hpow]; ring
        rw [heq]
        exact (unit_mul_mem_baseOnePlusISet_iff (isUnit_iff_eq.mpr (by decide)) _ _).mpr hstep

/-- Pairwise disjointness of the snowflake strata $\{2^j S_{n - 2j}\}_{j=0}^{\lfloor n/2 \rfloor}$.
-/
theorem pairwiseDisjoint_two_pow_mul_snowflakeSet (n : ℕ) :
    (Finset.range (n / 2 + 1) : Set ℕ).PairwiseDisjoint
      (fun j ↦ (fun z : GaussianInt ↦ (2 : GaussianInt) ^ j * z) '' snowflakeSet (n - 2 * j)) := by
  intro i _ j _ hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  rintro z ⟨s1, hs1, rfl⟩ ⟨s2, hs2, heq⟩
  dsimp only at heq
  have h1 := (mem_snowflakeSet_iff _ _).mp hs1
  have h2 := (mem_snowflakeSet_iff _ _).mp hs2
  have hne : (2 : GaussianInt) ^ i * s1 ≠ 0 := mul_ne_zero (pow_ne_zero i (by decide)) h1.1
  have htv1 : ((2 : GaussianInt) ^ i * s1).twoVal = i := by
    rw [twoVal_eq_iff hne i]
    refine ⟨dvd_mul_right _ _, ?_⟩
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero i (by decide))]
    simpa using ((twoVal_eq_iff h1.1 0).mp h1.2.1).2
  have htv2 : ((2 : GaussianInt) ^ j * s2).twoVal = j := by
    have hne2 : (2 : GaussianInt) ^ j * s2 ≠ 0 := mul_ne_zero (pow_ne_zero j (by decide)) h2.1
    rw [twoVal_eq_iff hne2 j]
    refine ⟨dvd_mul_right _ _, ?_⟩
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero j (by decide))]
    simpa using ((twoVal_eq_iff h2.1 0).mp h2.2.1).2
  rw [heq, htv1] at htv2
  exact hij htv2

/-- **Doily Decomposition**: for every $n \in \mathbb{N}$,
$B_n \setminus \{0\} = \bigsqcup_{j=0}^n (1 + i)^j D_{n - j}$. -/
theorem baseOnePlusISet_sdiff_zero_eq_biUnion_doilySet (n : ℕ) :
    baseOnePlusISet n \ {0} =
      ⋃ j ∈ Finset.range (n + 1),
        (fun z : GaussianInt ↦ (⟨1, 1⟩ : GaussianInt) ^ j * z) '' doilySet (n - j) := by
  rw [baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet]
  ext z
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_image, exists_prop]
  have h2_eq : ∀ j : ℕ, (2 : GaussianInt) ^ j =
      (⟨0, -1⟩ : GaussianInt) ^ j * (⟨1, 1⟩ : GaussianInt) ^ (2 * j) := by
    intro j
    rw [pow_mul, one_add_i_sq_eq_two_i, mul_pow, ← mul_assoc, ← mul_pow,
      show (⟨0, -1⟩ : GaussianInt) * ⟨0, 1⟩ = 1 by decide +kernel, one_pow, one_mul]
  constructor
  · rintro ⟨j, hj, s, hs, rfl⟩
    by_cases h0 : n - 2 * j = 0
    · rw [h0, snowflakeSet_zero_eq, ← doilySet_zero_eq] at hs
      refine ⟨2 * j, by omega, (⟨0, -1⟩ : GaussianInt) ^ j * s,
        (unit_mul_mem_doilySet_iff ((isUnit_iff_eq.mpr (by decide)).pow j) _ s).mpr
          (by simpa [show n - 2 * j = 0 by omega] using hs), ?_⟩
      rw [h2_eq]; ring
    · have hpos : 1 ≤ n - 2 * j := by omega
      have hs' := hs
      rw [snowflakeSet_eq_doilySet_union hpos] at hs'
      rcases hs' with hD | ⟨d, hd, rfl⟩
      · refine ⟨2 * j, by omega, (⟨0, -1⟩ : GaussianInt) ^ j * s,
          (unit_mul_mem_doilySet_iff ((isUnit_iff_eq.mpr (by decide)).pow j) _ s).mpr hD, ?_⟩
        rw [h2_eq]; ring
      · refine ⟨2 * j + 1, by omega, (⟨0, -1⟩ : GaussianInt) ^ j * d,
          (unit_mul_mem_doilySet_iff ((isUnit_iff_eq.mpr (by decide)).pow j) _ d).mpr
            (by simpa [show n - (2 * j + 1) = n - 2 * j - 1 by omega] using hd), ?_⟩
        rw [h2_eq, pow_succ']; ring
  · rintro ⟨k, hk, d, hd, rfl⟩
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · refine ⟨j, by omega, (⟨0, 1⟩ : GaussianInt) ^ j * d, ?_, ?_⟩
      · have hd' : (⟨0, 1⟩ : GaussianInt) ^ j * d ∈ doilySet (n - 2 * j) :=
          (unit_mul_mem_doilySet_iff ((isUnit_iff_eq.mpr (by decide)).pow j) _ d).mpr hd
        exact (mem_doilySet_iff_mem_snowflakeSet _ _).mp hd' |>.1
      · rw [pow_mul, one_add_i_sq_eq_two_i, mul_pow]; ring
    · have hpos : 1 ≤ n - 2 * j := by omega
      have hd' : (⟨0, 1⟩ : GaussianInt) ^ j * d ∈ doilySet (n - 2 * j - 1) :=
        (unit_mul_mem_doilySet_iff ((isUnit_iff_eq.mpr (by decide)).pow j) _ d).mpr
          (by simpa [show n - (2 * j + 1) = n - 2 * j - 1 by omega] using hd)
      refine ⟨j, by omega, ⟨1, 1⟩ * ((⟨0, 1⟩ : GaussianInt) ^ j * d), ?_, ?_⟩
      · rw [snowflakeSet_eq_doilySet_union hpos]
        exact Or.inr ⟨_, hd', rfl⟩
      · rw [pow_succ', pow_mul, one_add_i_sq_eq_two_i, mul_pow]; ring

/-- Pairwise disjointness of the doily strata $\{(1+i)^j D_{n - j}\}_{j=0}^n$. -/
theorem pairwiseDisjoint_one_add_i_pow_mul_doilySet (n : ℕ) :
    (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint
      (fun j ↦ (fun z : GaussianInt ↦ (⟨1, 1⟩ : GaussianInt) ^ j * z) '' doilySet (n - j)) := by
  intro i _ j _ hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  rintro z ⟨d1, hd1, rfl⟩ ⟨d2, hd2, heq⟩
  dsimp only at heq
  have h1 := (mem_doilySet_iff _ _).mp hd1
  have h2 := (mem_doilySet_iff _ _).mp hd2
  have hd1_ne : d1 ≠ 0 := ne_zero_of_mem_doilySet hd1
  have hd2_ne : d2 ≠ 0 := ne_zero_of_mem_doilySet hd2
  have hv1 : onePlusIVal ((⟨1, 1⟩ : GaussianInt) ^ i * d1) = i := by
    rw [onePlusIVal_mul (pow_ne_zero i (by decide)) hd1_ne, onePlusIVal_one_add_i_pow i,
      (onePlusIVal_eq_zero_iff_not_one_add_i_dvd hd1_ne).mpr h1.1, add_zero]
  have hv2 : onePlusIVal ((⟨1, 1⟩ : GaussianInt) ^ j * d2) = j := by
    rw [onePlusIVal_mul (pow_ne_zero j (by decide)) hd2_ne, onePlusIVal_one_add_i_pow j,
      (onePlusIVal_eq_zero_iff_not_one_add_i_dvd hd2_ne).mpr h2.1, add_zero]
  rw [heq, hv1] at hv2
  exact hij hv2

/-! ### Key structural consequences of the decompositions -/

/-- Every element of `baseOnePlusISet n` lies inside `octagonalBound n`. -/
theorem mem_octagonalBound_of_mem_baseOnePlusISet {n : ℕ} {z : GaussianInt}
    (hz : z ∈ baseOnePlusISet n) : z ∈ octagonalBound n := by
  rcases eq_or_ne z 0 with rfl | hz0
  · exact zero_mem_octagonalBound n
  · have hU := (baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet n).subset ⟨hz, hz0⟩
    rw [Set.mem_iUnion₂] at hU
    rcases hU with ⟨j, hj, s, hs, rfl⟩
    have hj_le : 2 * j ≤ n := by simp only [Finset.mem_range] at hj; omega
    have hbo := (mem_octagonalBound_iff _ _).mp ((mem_snowflakeSet_iff _ _).mp hs).2.2
    rw [mem_octagonalBound_iff]
    have hlinf : ((2 : GaussianInt) ^ j * s).linfNorm = (2 : ℤ) ^ j * s.linfNorm := by
      have hp : (0 : ℤ) ≤ (2 : ℤ) ^ j := pow_nonneg (by decide) j
      simpa [abs_of_nonneg hp] using linfNorm_intCast_mul ((2 : ℤ) ^ j) s
    have hl1 : ((2 : GaussianInt) ^ j * s).l1Norm = (2 : ℤ) ^ j * s.l1Norm := by
      have hp : (0 : ℤ) ≤ (2 : ℤ) ^ j := pow_nonneg (by decide) j
      simpa [abs_of_nonneg hp] using l1Norm_intCast_mul ((2 : ℤ) ^ j) s
    have hsc1 : (2 : ℤ) ^ j * (wSeq (n - 2 * j) : ℤ) = wSeq n := by
      have h := wSeq_add_two_mul (n - 2 * j) j
      rw [Nat.sub_add_cancel hj_le] at h; exact_mod_cast h.symm
    have hsc2 : (2 : ℤ) ^ j * (wSeq (n - 2 * j + 1) : ℤ) = wSeq (n + 1) := by
      have h := wSeq_add_two_mul (n - 2 * j + 1) j
      rw [show n - 2 * j + 1 + 2 * j = n + 1 by omega] at h; exact_mod_cast h.symm
    have hp : (0 : ℤ) ≤ (2 : ℤ) ^ j := pow_nonneg (by decide) j
    have hp1 : (1 : ℤ) ≤ (2 : ℤ) ^ j := pow_pos (by decide : (0 : ℤ) < 2) j
    refine ⟨?_, ?_⟩
    · rw [hlinf]
      have hm := mul_le_mul_of_nonneg_left hbo.1 hp
      rw [mul_sub, hsc1] at hm; omega
    · rw [hl1]
      have hm := mul_le_mul_of_nonneg_left hbo.2 hp
      rw [mul_sub, hsc2] at hm; omega

/-- Every element $z \in B_n$ satisfies `z.onePlusIVal ≤ n`. -/
theorem onePlusIVal_le_of_mem_baseOnePlusISet {n : ℕ} {z : GaussianInt}
    (hz : z ∈ baseOnePlusISet n) : z.onePlusIVal ≤ n := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · have hU := (baseOnePlusISet_sdiff_zero_eq_biUnion_doilySet n).subset ⟨hz, hz0⟩
    rw [Set.mem_iUnion₂] at hU
    rcases hU with ⟨j, hj, d, hd, rfl⟩
    have hj_le : j ≤ n := by simp only [Finset.mem_range] at hj; omega
    have hd_ne := ne_zero_of_mem_doilySet hd
    have hd_ndvd := (mem_doilySet_iff _ _).mp hd |>.1
    have hvd : d.onePlusIVal = 0 := (onePlusIVal_eq_zero_iff_not_one_add_i_dvd hd_ne).mpr hd_ndvd
    rw [onePlusIVal_mul (pow_ne_zero j (by decide)) hd_ne, onePlusIVal_one_add_i_pow j,
      hvd, add_zero]
    exact hj_le

/-- Every element $z \in B_n$ satisfies `2 * z.twoVal ≤ n`. -/
theorem two_mul_twoVal_le_of_mem_baseOnePlusISet {n : ℕ} {z : GaussianInt}
    (hz : z ∈ baseOnePlusISet n) : 2 * z.twoVal ≤ n := by
  rw [twoVal_eq_onePlusIVal_div_two]
  have h := onePlusIVal_le_of_mem_baseOnePlusISet hz
  omega

/-- Dividing a multiple $(1 + i) z \in B_{n + 1}$ by $(1 + i)$ lands in $B_n$. -/
theorem div_one_add_i_mem_baseOnePlusISet {n : ℕ} {z : GaussianInt}
    (hz : ⟨1, 1⟩ * z ∈ baseOnePlusISet (n + 1)) : z ∈ baseOnePlusISet n := by
  rcases eq_or_ne z 0 with rfl | hz0
  · exact zero_mem_baseOnePlusISet n
  · have hU := (baseOnePlusISet_sdiff_zero_eq_biUnion_doilySet (n + 1)).subset
      ⟨hz, mul_ne_zero (by decide) hz0⟩
    rw [Set.mem_iUnion₂] at hU
    rcases hU with ⟨j, hj, d, hd, heq⟩
    dsimp only at heq
    have hj_le : j ≤ n + 1 := by simp only [Finset.mem_range] at hj; omega
    have hpi_ne : (⟨1, 1⟩ : GaussianInt) ≠ 0 := by decide
    rcases j with _ | j
    · exfalso
      exact (mem_doilySet_iff _ _).mp hd |>.1 ⟨z, by simpa using heq⟩
    · have hz_eq : z = (⟨1, 1⟩ : GaussianInt) ^ j * d := by
        apply mul_left_cancel₀ hpi_ne
        rw [← heq, pow_succ']
        ring
      have hsub : z ∈ baseOnePlusISet n \ {0} := by
        rw [baseOnePlusISet_sdiff_zero_eq_biUnion_doilySet n, Set.mem_iUnion₂]
        refine ⟨j, Finset.mem_range.mpr (by omega), d, ?_, hz_eq.symm⟩
        rwa [show n - j = n + 1 - (j + 1) by omega]
      exact hsub.1

/-- Dividing a multiple $(1 + i)^k z \in B_n$ ($k \le n$) by $(1 + i)^k$ lands in $B_{n - k}$. -/
theorem div_one_add_i_pow_mem_baseOnePlusISet {n k : ℕ} {z : GaussianInt}
    (hz : (⟨1, 1⟩ : GaussianInt) ^ k * z ∈ baseOnePlusISet n) (hk : k ≤ n) :
    z ∈ baseOnePlusISet (n - k) := by
  induction k generalizing n z with
  | zero => simpa using hz
  | succ k ih =>
    have hk1 : 1 ≤ n - k := by omega
    have hstep : (⟨1, 1⟩ : GaussianInt) ^ k * (⟨1, 1⟩ * z) ∈ baseOnePlusISet n := by
      have hpow : (⟨1, 1⟩ : GaussianInt) ^ (k + 1) * z =
          (⟨1, 1⟩ : GaussianInt) ^ k * (⟨1, 1⟩ * z) := by
        rw [pow_succ']
        ring
      rwa [← hpow]
    have hprev := ih hstep (by omega)
    have heq : n - k = (n - (k + 1)) + 1 := by omega
    rw [heq] at hprev
    exact div_one_add_i_mem_baseOnePlusISet hprev

/-- Dividing a multiple $2^j z \in B_n$ ($2j \le n$) by $2^j$ lands in $B_{n - 2j}$. -/
theorem div_two_pow_mem_baseOnePlusISet {n j : ℕ} {z : GaussianInt}
    (hz : (2 : GaussianInt) ^ j * z ∈ baseOnePlusISet n) (hj : 2 * j ≤ n) :
    z ∈ baseOnePlusISet (n - 2 * j) := by
  have h2 : (2 : GaussianInt) = ⟨0, -1⟩ * (⟨1, 1⟩ : GaussianInt) ^ 2 := by decide +kernel
  rw [h2, mul_pow, mul_assoc, ← pow_mul] at hz
  have hu : IsUnit ((⟨0, -1⟩ : GaussianInt) ^ j) := (isUnit_iff_eq.mpr (by decide)).pow j
  have hz' := (unit_mul_mem_baseOnePlusISet_iff hu _ _).mp hz
  exact div_one_add_i_pow_mem_baseOnePlusISet hz' hj

/-- For $m \ge 1$ and $r \in B_{m - 1}$, $(1 + i)^m - r \in B_m$. -/
theorem one_add_i_pow_sub_mem_baseOnePlusISet {m : ℕ} (hm : 1 ≤ m) {r : GaussianInt}
    (hr : r ∈ baseOnePlusISet (m - 1)) :
    (⟨1, 1⟩ : GaussianInt) ^ m - r ∈ baseOnePlusISet m := by
  rw [← Nat.sub_add_cancel hm] at hr ⊢
  have hsub : -r ∈ baseOnePlusISet (m - 1) := (neg_mem_baseOnePlusISet_iff _ _).mpr hr
  have h1 : (⟨1, 1⟩ : GaussianInt) ^ (m - 1 + 1) - r =
      -r + 1 * (⟨1, 1⟩ : GaussianInt) ^ (m - 1 + 1) := by ring
  rw [h1]
  exact mem_baseOnePlusISet_succ_of_add hsub (by simp)

end GaussianInt
