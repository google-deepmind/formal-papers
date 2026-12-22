module

public import PaperLib.Combinatorics.Additive.SumsetSizes
public import PaperLib.Combinatorics.Additive.IntegerSumset.Affine

import PaperLib.Combinatorics.Additive.FreimanLevSumset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer Set Diameter and Sumset-Size Range Conjectures

This module introduces the arithmetic-progression diameter `Finset.intDiam` for finite sets of
integers together with its invariance and normalization API, and records the two canonical open
conjectures of Rajagopal (2025) on iterated integer sumset cardinality ranges:

1. `Finset.RajagopalFullRangeConjecture`: for every `h : ℕ+` and `k > h`,
   `sumsetSizeSet ℤ h k = Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
     (rajagopalMissingSet h k : Set ℕ)`.
2. `Finset.RajagopalDiameterLowerBoundConjecture`: for every `h : ℕ+`, `k ≥ 3`, and `A : Finset ℤ`
   with `#A = k`, `#((h : ℕ) • A)` is bounded below by the `h`-fold sumset cardinality of
   `Icc 0 (k - 2 : ℤ) ∪ {intDiam A}`.

It also establishes unconditional base-case results (`h = 1` and `h = 2`) under standard Lean
axioms.

## Main declarations

* `Finset.intDiam`, `Finset.intDiam_def`: arithmetic-progression diameter of a finite set `A ⊆ ℤ`.
* `Finset.intDiam_empty`, `Finset.intDiam_singleton`, `Finset.intDiam_Icc`,
  `Finset.card_sub_one_le_intDiam`, `Finset.intDiam_eq_zero_iff`: elementary diameter API.
* `Finset.IsNormalized.intDiam_eq_max'`, `Finset.IsAffineEquiv.intDiam_eq`: diameter under
  normalization and rational affine equivalence.
* `Finset.RajagopalFullRangeConjecture`, `Finset.rajagopalFullRangeConjecture_def`,
  `Finset.rajagopalFullRangeConjecture_iff`: full sumset-size range conjecture for `k > h`.
* `Finset.RajagopalDiameterLowerBoundConjecture`,
  `Finset.rajagopalDiameterLowerBoundConjecture_def`,
  `Finset.rajagopalDiameterLowerBoundConjecture_iff`: extremal diameter lower-bound conjecture.
* `Finset.rajagopalFullRange_one`, `Finset.rajagopalFullRange_two`,
  `Finset.rajagopalDiameterLowerBound_one`, `Finset.rajagopalDiameterLowerBound_two`,
  `Finset.intDiam_witness`: unconditional base cases and witnesses.

## References

* Isaac Rajagopal, *Possible Sizes of Sumsets*, arXiv:2510.23022 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Finset

/-! ### 1. Arithmetic-Progression Diameter of Finite Integer Sets -/

section IntDiameter

private lemma exists_isAPCover (A : Finset ℤ) :
    ∃ L : ℕ, ∃ a d : ℤ, 0 < d ∧ A ⊆ (range L).image fun i : ℕ ↦ a + (i : ℤ) * d := by
  by_cases hA : A.Nonempty
  · refine ⟨(A.max' hA - A.min' hA).toNat + 1, A.min' hA, 1, one_pos, fun x hx ↦ ?_⟩
    have hle1 : A.min' hA ≤ x := min'_le A x hx
    have hle2 : x ≤ A.max' hA := le_max' A x hx
    refine mem_image.mpr ⟨(x - A.min' hA).toNat, mem_range.mpr ?_, ?_⟩ <;> omega
  · exact ⟨0, 0, 1, one_pos, fun x hx ↦ absurd ⟨x, hx⟩ hA⟩

/-- The arithmetic-progression diameter `Finset.intDiam A` of a finite subset `A ⊆ ℤ`, defined as
one less than the minimum length of an arithmetic progression `{a + i * d | 0 ≤ i < L}` (`0 < d`)
containing `A` (with `intDiam ∅ = 0`). -/
@[expose] noncomputable def intDiam (A : Finset ℤ) : ℕ :=
  sInf {L : ℕ | ∃ a d : ℤ, 0 < d ∧ A ⊆ (range L).image fun i : ℕ ↦ a + (i : ℤ) * d} - 1

/-- Definitional unfolding of `Finset.intDiam`. -/
theorem intDiam_def (A : Finset ℤ) :
    intDiam A =
      sInf {L : ℕ | ∃ a d : ℤ, 0 < d ∧ A ⊆ (range L).image fun i : ℕ ↦ a + (i : ℤ) * d} - 1 :=
  rfl

private lemma sInf_isAPCover_mem (A : Finset ℤ) :
    sInf {L : ℕ | ∃ a d : ℤ, 0 < d ∧ A ⊆ (range L).image fun i : ℕ ↦ a + (i : ℤ) * d} ∈
      {L : ℕ | ∃ a d : ℤ, 0 < d ∧ A ⊆ (range L).image fun i : ℕ ↦ a + (i : ℤ) * d} :=
  Nat.sInf_mem (exists_isAPCover A)

/-- The diameter of the empty set is `0`. -/
@[simp, grind =]
theorem intDiam_empty : intDiam ∅ = 0 := by
  have h0 : sInf {L : ℕ | ∃ a d : ℤ, 0 < d ∧
      (∅ : Finset ℤ) ⊆ (range L).image fun i : ℕ ↦ a + (i : ℤ) * d} = 0 :=
    le_antisymm (Nat.sInf_le (show 0 ∈ {L : ℕ | ∃ a d : ℤ, 0 < d ∧
      (∅ : Finset ℤ) ⊆ (range L).image fun i : ℕ ↦ a + (i : ℤ) * d} from ⟨0, 1, one_pos, by simp⟩))
      (Nat.zero_le _)
  rw [intDiam_def, h0]

/-- Upper bound on `Finset.intDiam A` from any covering arithmetic progression of length `L`. -/
theorem intDiam_le_of_isAPCover {A : Finset ℤ} {L : ℕ} {a d : ℤ} (hd : 0 < d)
    (hsub : A ⊆ (range L).image fun i : ℕ ↦ a + (i : ℤ) * d) :
    intDiam A ≤ L - 1 := by
  have hmem : L ∈ {L : ℕ | ∃ a d : ℤ, 0 < d ∧
      A ⊆ (range L).image fun i : ℕ ↦ a + (i : ℤ) * d} := ⟨a, d, hd, hsub⟩
  exact Nat.sub_le_sub_right (Nat.sInf_le hmem) 1

/-- Any nonempty finite set `A : Finset ℤ` is contained in an arithmetic progression of length
`intDiam A + 1` with positive common difference. -/
theorem exists_isAPCover_intDiam {A : Finset ℤ} (hA : A.Nonempty) :
    ∃ a d : ℤ, 0 < d ∧ A ⊆ (range (intDiam A + 1)).image fun i : ℕ ↦ a + (i : ℤ) * d := by
  have hspec := sInf_isAPCover_mem A
  set L := sInf {L : ℕ | ∃ a d : ℤ, 0 < d ∧ A ⊆ (range L).image fun i : ℕ ↦ a + (i : ℤ) * d}
  have hpos : 1 ≤ L := by
    by_contra hlt
    have hL0 : L = 0 := by omega
    rw [hL0] at hspec
    obtain ⟨a, d, _, hsub⟩ := hspec
    obtain ⟨x, hx⟩ := hA
    have hxmem := hsub hx
    simp only [range_zero, image_empty, notMem_empty] at hxmem
  have heq : intDiam A + 1 = L := by
    rw [intDiam_def]
    exact Nat.sub_add_cancel hpos
  rwa [heq]

/-- Lower bound `#A - 1 ≤ intDiam A` for every finite set `A : Finset ℤ`. -/
theorem card_sub_one_le_intDiam (A : Finset ℤ) : #A - 1 ≤ intDiam A := by
  by_cases hA : A.Nonempty
  · obtain ⟨a, d, _, hsub⟩ := exists_isAPCover_intDiam hA
    have hle := card_le_card hsub
    have hle2 : #((range (intDiam A + 1)).image fun i : ℕ ↦ a + (i : ℤ) * d) ≤
        intDiam A + 1 :=
      le_trans card_image_le (by rw [card_range])
    omega
  · rw [not_nonempty_iff_eq_empty.mp hA, card_empty]
    omega

/-- The diameter of any singleton is `0`. -/
@[simp, grind =]
theorem intDiam_singleton (x : ℤ) : intDiam {x} = 0 := by
  have hle := intDiam_le_of_isAPCover (A := {x}) (L := 1) (a := x) (d := 1) one_pos (by simp)
  omega

/-- Characterization of sets with diameter `0`: `intDiam A = 0 ↔ #A ≤ 1`. -/
theorem intDiam_eq_zero_iff {A : Finset ℤ} : intDiam A = 0 ↔ #A ≤ 1 := by
  constructor
  · intro h0
    have hle := card_sub_one_le_intDiam A
    omega
  · intro hcard
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · rw [card_eq_zero.mp h0, intDiam_empty]
    · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
      exact intDiam_singleton x

private lemma dvd_of_isAPCover {A : Finset ℤ} {L : ℕ} {a d : ℤ}
    (hsub : A ⊆ (range L).image fun i : ℕ ↦ a + (i : ℤ) * d)
    {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) : d ∣ x - y := by
  obtain ⟨ix, _, rfl⟩ := mem_image.mp (hsub hx)
  obtain ⟨iy, _, rfl⟩ := mem_image.mp (hsub hy)
  exact ⟨(ix : ℤ) - (iy : ℤ), by ring⟩

private lemma intDiam_eq_max'_of_isNormalized_isAffineEquiv {A B : Finset ℤ}
    (hA : PaperLib.Finset.IsNormalized A) (hAB : PaperLib.Finset.IsAffineEquiv A B) :
    intDiam B = (A.max' hA.nonempty).toNat := by
  obtain ⟨l, μ, hl, hBA⟩ := hAB
  have hμ_int : ∃ μz : ℤ, μ = (μz : ℚ) := by
    have hmem : l * ((0 : ℤ) : ℚ) + μ ∈ B.image (Int.cast : ℤ → ℚ) := by
      rw [hBA]
      exact mem_image_of_mem _ hA.zero_mem
    obtain ⟨b0, _, hb0⟩ := mem_image.mp hmem
    refine ⟨b0, ?_⟩
    simpa using hb0.symm
  obtain ⟨μz, rfl⟩ := hμ_int
  have hlx_int : ∀ x ∈ A, ∃ zx : ℤ, l * (x : ℚ) = (zx : ℚ) := by
    intro x hx
    have hmem : l * (x : ℚ) + (μz : ℚ) ∈ B.image (Int.cast : ℤ → ℚ) := by
      rw [hBA]
      exact mem_image_of_mem _ hx
    obtain ⟨bx, _, hbx⟩ := mem_image.mp hmem
    refine ⟨bx - μz, ?_⟩
    push_cast
    linarith
  have hl_int : ∃ lz : ℤ, l = (lz : ℚ) := by
    have hden_dvd : l.den ∣ A.gcd Int.natAbs := by
      refine dvd_gcd fun x hx ↦ ?_
      obtain ⟨zx, hzx⟩ := hlx_int x hx
      have hden_ne : (l.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr l.den_nz
      have hmul : (l.den : ℚ) * l = (l.num : ℚ) := by
        conv_lhs => rhs; rw [← l.num_div_den]
        exact mul_div_cancel₀ _ hden_ne
      have hrat : (l.den : ℚ) * (zx : ℚ) = (l.num : ℚ) * (x : ℚ) := by
        calc (l.den : ℚ) * (zx : ℚ) = (l.den : ℚ) * (l * (x : ℚ)) := by rw [hzx]
          _ = ((l.den : ℚ) * l) * (x : ℚ) := by ring
          _ = (l.num : ℚ) * (x : ℚ) := by rw [hmul]
      have hint : (l.den : ℤ) * zx = l.num * x := by exact_mod_cast hrat
      have hdvd : (l.den : ℤ) ∣ l.num * x := ⟨zx, hint.symm⟩
      have hdvd_nat : l.den ∣ l.num.natAbs * x.natAbs := by
        have h1 : (l.den : ℤ) ∣ ((l.num.natAbs * x.natAbs : ℕ) : ℤ) := by
          simpa [Int.natAbs_mul] using Int.dvd_natAbs.mpr hdvd
        exact Int.natCast_dvd_natCast.mp h1
      exact l.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
    rw [hA.gcd_eq_one] at hden_dvd
    have hden1 : l.den = 1 := Nat.dvd_one.mp hden_dvd
    refine ⟨l.num, ?_⟩
    calc l = (l.num : ℚ) / (l.den : ℚ) := l.num_div_den.symm
      _ = (l.num : ℚ) := by rw [hden1, Nat.cast_one, div_one]
  obtain ⟨lz, rfl⟩ := hl_int
  have hlz_ne : lz ≠ 0 := fun h ↦ hl (by simp [h])
  have hB_eq : B = A.image (fun x : ℤ ↦ lz * x + μz) := by
    ext y
    have hy_iff : (y : ℚ) ∈ B.image (Int.cast : ℤ → ℚ) ↔ y ∈ B := by
      simp [Int.cast_inj]
    rw [← hy_iff, hBA, mem_image, mem_image]
    constructor
    · rintro ⟨x, hx, hxy⟩
      refine ⟨x, hx, ?_⟩
      exact_mod_cast hxy
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by push_cast; ring⟩
  set M : ℤ := A.max' hA.nonempty
  have hM_pos : 0 < M := hA.max'_pos
  have hB_ne : B.Nonempty := by
    rw [hB_eq]
    exact hA.nonempty.image _
  have hupper : intDiam B ≤ M.toNat := by
    rcases lt_trichotomy lz 0 with hlz_neg | rfl | hlz_pos
    · refine intDiam_le_of_isAPCover (A := B) (L := M.toNat + 1)
        (a := lz * M + μz) (d := -lz) (by omega) ?_
      rw [hB_eq]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have hx0 : 0 ≤ x := hA.nonneg hx
      have hxM : x ≤ M := le_max' A x hx
      refine mem_image.mpr ⟨(M - x).toNat, mem_range.mpr ?_, ?_⟩
      · omega
      · have hcast : ((M - x).toNat : ℤ) = M - x := Int.toNat_of_nonneg (by omega)
        rw [hcast]
        ring
    · exact absurd rfl hlz_ne
    · refine intDiam_le_of_isAPCover (A := B) (L := M.toNat + 1)
        (a := μz) (d := lz) hlz_pos ?_
      rw [hB_eq]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have hx0 : 0 ≤ x := hA.nonneg hx
      have hxM : x ≤ M := le_max' A x hx
      refine mem_image.mpr ⟨x.toNat, mem_range.mpr ?_, ?_⟩
      · omega
      · have hcast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
        rw [hcast]
        ring
  have hlower : M.toNat ≤ intDiam B := by
    obtain ⟨a, d, hd, hsub⟩ := exists_isAPCover_intDiam hB_ne
    have h0B : μz ∈ B := by
      rw [hB_eq]
      exact mem_image.mpr ⟨0, hA.zero_mem, by ring⟩
    have hMB : lz * M + μz ∈ B := by
      rw [hB_eq]
      exact mem_image.mpr ⟨M, max'_mem A hA.nonempty, rfl⟩
    have hd_dvd_lz : d ∣ lz := by
      have hd_dvd_lx : ∀ x ∈ A, d ∣ lz * x := by
        intro x hx
        have hxB : lz * x + μz ∈ B := by
          rw [hB_eq]
          exact mem_image.mpr ⟨x, hx, rfl⟩
        simpa [add_sub_cancel_right] using dvd_of_isAPCover hsub hxB h0B
      have hdn_dvd_abs : d.natAbs ∣ (lz.natAbs * A.gcd Int.natAbs) := by
        have hg : d.natAbs ∣ A.gcd (fun x : ℤ ↦ (lz * x).natAbs) := by
          refine dvd_gcd fun x hx ↦ ?_
          exact Int.natAbs_dvd_natAbs.mpr (hd_dvd_lx x hx)
        have hmul : A.gcd (fun x : ℤ ↦ (lz * x).natAbs) = lz.natAbs * A.gcd Int.natAbs := by
          simpa [Int.natAbs_mul] using
            (gcd_mul_left (s := A) (f := Int.natAbs) (a := lz.natAbs))
        rwa [hmul] at hg
      rw [hA.gcd_eq_one, mul_one] at hdn_dvd_abs
      exact Int.natAbs_dvd_natAbs.mp hdn_dvd_abs
    have hd_le_abs : d ≤ |lz| := by
      obtain ⟨q, hq⟩ := hd_dvd_lz
      have hq_ne : q ≠ 0 := fun hq0 ↦ hlz_ne (by rw [hq, hq0, mul_zero])
      have hq_abs : 1 ≤ |q| := Int.one_le_abs hq_ne
      rw [hq, abs_mul, abs_of_pos hd]
      nlinarith
    obtain ⟨i0, hi0, h0eq⟩ := mem_image.mp (hsub h0B)
    obtain ⟨iM, hiM, hMeq⟩ := mem_image.mp (hsub hMB)
    rw [mem_range] at hi0 hiM
    have hdiff : ((iM : ℤ) - (i0 : ℤ)) * d = lz * M := by linarith
    have hdiff_abs : |(iM : ℤ) - (i0 : ℤ)| * d = |lz| * M := by
      have := congrArg abs hdiff
      rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_pos hM_pos] at this
      exact this
    have hi_le : |(iM : ℤ) - (i0 : ℤ)| ≤ (intDiam B : ℤ) := by
      rw [abs_le]
      constructor <;> omega
    have hmul_le : |lz| * M ≤ (intDiam B : ℤ) * d := by
      rw [← hdiff_abs]
      exact mul_le_mul_of_nonneg_right hi_le hd.le
    have hd_mul_le : d * M ≤ |lz| * M := mul_le_mul_of_nonneg_right hd_le_abs hM_pos.le
    have hd_pos_mul : d * M ≤ d * (intDiam B : ℤ) := by linarith
    have hM_le_diam : M ≤ (intDiam B : ℤ) := le_of_mul_le_mul_left hd_pos_mul hd
    omega
  omega

/-- For a normalized finite set `A : Finset ℤ`, `intDiam A` equals `(A.max' hA.nonempty).toNat`. -/
theorem IsNormalized.intDiam_eq_max' {A : Finset ℤ} (hA : PaperLib.Finset.IsNormalized A) :
    intDiam A = (A.max' hA.nonempty).toNat :=
  intDiam_eq_max'_of_isNormalized_isAffineEquiv hA (PaperLib.Finset.IsAffineEquiv.refl A)

/-- Rational affine equivalence preserves `Finset.intDiam`. -/
theorem IsAffineEquiv.intDiam_eq {A B : Finset ℤ} (hAB : PaperLib.Finset.IsAffineEquiv A B) :
    intDiam A = intDiam B := by
  by_cases hcard : 2 ≤ #A
  · obtain ⟨N, hN, hAN⟩ := PaperLib.Finset.exists_isNormalized_isAffineEquiv hcard
    have hNB : PaperLib.Finset.IsAffineEquiv N B := hAN.symm.trans hAB
    rw [intDiam_eq_max'_of_isNormalized_isAffineEquiv hN hAN.symm,
      intDiam_eq_max'_of_isNormalized_isAffineEquiv hN hNB]
  · have hA1 : #A ≤ 1 := by omega
    have hB1 : #B ≤ 1 := by rw [← hAB.card_eq]; exact hA1
    rw [intDiam_eq_zero_iff.mpr hA1, intDiam_eq_zero_iff.mpr hB1]

/-- Diameter of a discrete integer interval `Finset.Icc a b` (`a ≤ b`). -/
theorem intDiam_Icc {a b : ℤ} (hab : a ≤ b) : intDiam (Icc a b) = (b - a).toNat := by
  have hle : intDiam (Icc a b) ≤ (b - a).toNat := by
    refine intDiam_le_of_isAPCover (A := Icc a b) (L := (b - a).toNat + 1)
      (a := a) (d := 1) one_pos fun x hx ↦ ?_
    rw [mem_Icc] at hx
    refine mem_image.mpr ⟨(x - a).toNat, mem_range.mpr ?_, ?_⟩ <;> omega
  have hcard : #(Icc a b) - 1 = (b - a).toNat := by
    rw [Int.card_Icc]
    omega
  have hge := card_sub_one_le_intDiam (Icc a b)
  omega

end IntDiameter

/-! ### 2. Open Conjectures on Iterated Sumset Cardinality Ranges -/

section SumsetRangeConjectures

/-- **Rajagopal full sumset-size range conjecture** (Rajagopal, 2025):
for every `h : ℕ+` and every `k > (h : ℕ)`,
`sumsetSizeSet ℤ h k = Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
  (rajagopalMissingSet h k : Set ℕ)`. -/
@[expose] def RajagopalFullRangeConjecture : Prop :=
  ∀ (h : ℕ+) (k : ℕ), (h : ℕ) < k →
    sumsetSizeSet ℤ h k =
      Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
        (rajagopalMissingSet h k : Set ℕ)

/-- Definitional unfolding of `Finset.RajagopalFullRangeConjecture`. -/
theorem rajagopalFullRangeConjecture_def :
    RajagopalFullRangeConjecture =
      (∀ (h : ℕ+) (k : ℕ), (h : ℕ) < k →
        sumsetSizeSet ℤ h k =
          Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
            (rajagopalMissingSet h k : Set ℕ)) :=
  rfl

/-- Equivalence characterization of `Finset.RajagopalFullRangeConjecture`. -/
@[simp, grind =]
theorem rajagopalFullRangeConjecture_iff :
    RajagopalFullRangeConjecture ↔
      ∀ (h : ℕ+) (k : ℕ), (h : ℕ) < k →
        sumsetSizeSet ℤ h k =
          Set.Icc ((h : ℕ) * (k - 1) + 1) (Nat.choose ((h : ℕ) + k - 1) h) \
            (rajagopalMissingSet h k : Set ℕ) :=
  Iff.rfl

/-- **Rajagopal diameter lower-bound conjecture** (Rajagopal, 2025):
for every `h : ℕ+`, every `k ≥ 3`, and every finite set `A : Finset ℤ` with `#A = k`,
`#((h : ℕ) • A)` is at least `#((h : ℕ) • (Icc (0 : ℤ) ((k : ℤ) - 2) ∪ {(intDiam A : ℤ)}))`. -/
@[expose] def RajagopalDiameterLowerBoundConjecture : Prop :=
  ∀ (h : ℕ+) (k : ℕ), 3 ≤ k → ∀ A : Finset ℤ, #A = k →
    #((h : ℕ) • (Icc (0 : ℤ) ((k : ℤ) - 2) ∪ {(intDiam A : ℤ)})) ≤ #((h : ℕ) • A)

/-- Definitional unfolding of `Finset.RajagopalDiameterLowerBoundConjecture`. -/
theorem rajagopalDiameterLowerBoundConjecture_def :
    RajagopalDiameterLowerBoundConjecture =
      (∀ (h : ℕ+) (k : ℕ), 3 ≤ k → ∀ A : Finset ℤ, #A = k →
        #((h : ℕ) • (Icc (0 : ℤ) ((k : ℤ) - 2) ∪ {(intDiam A : ℤ)})) ≤ #((h : ℕ) • A)) :=
  rfl

/-- Equivalence characterization of `Finset.RajagopalDiameterLowerBoundConjecture`. -/
@[simp, grind =]
theorem rajagopalDiameterLowerBoundConjecture_iff :
    RajagopalDiameterLowerBoundConjecture ↔
      ∀ (h : ℕ+) (k : ℕ), 3 ≤ k → ∀ A : Finset ℤ, #A = k →
        #((h : ℕ) • (Icc (0 : ℤ) ((k : ℤ) - 2) ∪ {(intDiam A : ℤ)})) ≤ #((h : ℕ) • A) :=
  Iff.rfl

end SumsetRangeConjectures

/-! ### 3. Unconditional Base Cases and Benchmarks -/

section BaseCasesAndWitnesses

/-- Unconditional verification of the full-range formula at `h = 1` for every `k > 1`. -/
theorem rajagopalFullRange_one {k : ℕ} (hk : 1 < k) :
    sumsetSizeSet ℤ 1 k =
      Set.Icc (1 * (k - 1) + 1) (Nat.choose (1 + k - 1) 1) \
        (rajagopalMissingSet 1 k : Set ℕ) := by
  have hmin : min 1 k - 2 = 0 := by omega
  have hmiss : rajagopalMissingSet 1 k = ∅ := by
    rw [rajagopalMissingSet_def, hmin, range_zero, biUnion_empty]
  rw [hmiss, coe_empty, Set.sdiff_empty]
  have hcho : Nat.choose (1 + k - 1) 1 = k := by
    rw [show 1 + k - 1 = k by omega, Nat.choose_one_right]
  rw [hcho, show 1 * (k - 1) + 1 = k by omega, Set.Icc_self]
  ext t
  simp only [mem_sumsetSizeSet_iff, pnatSumset_one, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, rfl, rfl⟩
    rfl
  · intro ht
    subst ht
    exact ⟨Icc 0 ((t : ℤ) - 1), by rw [Int.card_Icc]; omega, by rw [Int.card_Icc]; omega⟩

/-- Unconditional verification of the full-range formula at `h = 2` for every `k > 2`. -/
theorem rajagopalFullRange_two {k : ℕ} (hk : 2 < k) :
    sumsetSizeSet ℤ 2 k =
      Set.Icc (2 * (k - 1) + 1) (Nat.choose (2 + k - 1) 2) \
        (rajagopalMissingSet 2 k : Set ℕ) := by
  have hmin : min 2 k - 2 = 0 := by omega
  have hmiss : rajagopalMissingSet 2 k = ∅ := by
    rw [rajagopalMissingSet_def, hmin, range_zero, biUnion_empty]
  rw [hmiss, coe_empty, Set.sdiff_empty, two_sumsetSizeSet_int_eq (by omega)]
  have hcho : Nat.choose (2 + k - 1) 2 = k * (k + 1) / 2 := by
    rw [show 2 + k - 1 = k + 1 by omega, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
  rw [hcho, show 2 * (k - 1) + 1 = 2 * k - 1 by omega]

/-- Unconditional verification of the diameter lower bound at `h = 1` for every `k ≥ 3`. -/
theorem rajagopalDiameterLowerBound_one {k : ℕ} (hk : 3 ≤ k) {A : Finset ℤ} (hA : #A = k) :
    #(1 • (Icc (0 : ℤ) ((k : ℤ) - 2) ∪ {(intDiam A : ℤ)})) ≤ #(1 • A) := by
  have hdiam : k - 1 ≤ intDiam A := by
    have := card_sub_one_le_intDiam A
    omega
  have hnot : (intDiam A : ℤ) ∉ Icc (0 : ℤ) ((k : ℤ) - 2) := by
    rw [mem_Icc]
    omega
  rw [one_nsmul, one_nsmul, hA, union_comm, ← insert_eq, card_insert_of_notMem hnot,
    Int.card_Icc]
  omega

private lemma card_two_nsmul_insert_Icc_le {k d : ℕ} (hk : 3 ≤ k) (hd : k - 1 ≤ d) :
    #(2 • (Icc (0 : ℤ) ((k : ℤ) - 2) ∪ {(d : ℤ)})) ≤ min (k + d) (3 * k - 3) := by
  set S : Finset ℤ := Icc (0 : ℤ) ((k : ℤ) - 2)
  have hSS : S + S = Icc (0 : ℤ) (2 * (k : ℤ) - 4) := by
    rw [PaperLib.Finset.Icc_add_Icc_int (by omega) (by omega), zero_add]
    congr 1
    ring
  have hdecomp : 2 • (S ∪ {(d : ℤ)}) =
      insert (2 * (d : ℤ)) (Icc (0 : ℤ) (2 * (k : ℤ) - 4) ∪
        Icc (d : ℤ) ((d : ℤ) + (k : ℤ) - 2)) := by
    rw [two_nsmul]
    ext z
    simp only [mem_add, mem_union, mem_singleton, mem_insert, mem_Icc, S]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      rcases hx with hxS | rfl <;> rcases hy with hyS | rfl
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inl (by ring)
    · rintro (rfl | ⟨hz0, hz1⟩ | ⟨hz0, hz1⟩)
      · exact ⟨d, Or.inr rfl, d, Or.inr rfl, by ring⟩
      · have hzS : z ∈ S + S := by rw [hSS, mem_Icc]; omega
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hzS
        exact ⟨x, Or.inl (mem_Icc.mp hx), y, Or.inl (mem_Icc.mp hy), rfl⟩
      · exact ⟨z - d, Or.inl ⟨by omega, by omega⟩, d, Or.inr rfl, by ring⟩
  rw [hdecomp]
  have h2d_not : 2 * (d : ℤ) ∉
      Icc (0 : ℤ) (2 * (k : ℤ) - 4) ∪ Icc (d : ℤ) ((d : ℤ) + (k : ℤ) - 2) := by
    simp only [mem_union, mem_Icc]
    omega
  rw [card_insert_of_notMem h2d_not]
  by_cases hle : d ≤ 2 * k - 3
  · have hunion : Icc (0 : ℤ) (2 * (k : ℤ) - 4) ∪ Icc (d : ℤ) ((d : ℤ) + (k : ℤ) - 2) =
        Icc (0 : ℤ) ((d : ℤ) + (k : ℤ) - 2) := by
      ext z
      simp only [mem_union, mem_Icc]
      omega
    rw [hunion, Int.card_Icc]
    omega
  · have hdisj : Disjoint (Icc (0 : ℤ) (2 * (k : ℤ) - 4))
        (Icc (d : ℤ) ((d : ℤ) + (k : ℤ) - 2)) := by
      rw [disjoint_left]
      intro z hz1 hz2
      simp only [mem_Icc] at hz1 hz2
      omega
    rw [card_union_of_disjoint hdisj, Int.card_Icc, Int.card_Icc]
    omega

private lemma two_sumset_card_ge_add_diam {A : Finset ℤ} (hA : PaperLib.Finset.IsNormalized A)
    (hk : 3 ≤ #A) :
    intDiam A ≤ 2 * #A - 3 → #A + intDiam A ≤ #(2 • A) := by
  intro _
  set d := (A.max' hA.nonempty).toNat
  have hd_eq : intDiam A = d := IsNormalized.intDiam_eq_max' hA
  have hd_pos : 0 < d := by have := hA.max'_pos; omega
  have hd_cast : (d : ℤ) = A.max' hA.nonempty := by
    have := hA.max'_pos
    omega
  have hd_mem : (d : ℤ) ∈ A := hd_cast ▸ max'_mem A hA.nonempty
  have hsub : A ⊆ Icc 0 (d : ℤ) := fun x hx ↦ mem_Icc.mpr ⟨hA.nonneg hx, hd_cast ▸ le_max' A x hx⟩
  set R := Icc (1 : ℤ) (d : ℤ) \ A
  have hR_card : #R = d + 1 - #A := by
    have hA_eq : A = insert (0 : ℤ) (A ∩ Icc (1 : ℤ) (d : ℤ)) := by
      ext x
      simp only [mem_insert, mem_inter, mem_Icc]
      constructor
      · intro hx
        have := mem_Icc.mp (hsub hx)
        rcases eq_or_lt_of_le this.1 with rfl | hpos
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, by omega, this.2⟩
      · rintro (rfl | ⟨hx, _⟩)
        · exact hA.zero_mem
        · exact hx
    have h0_not : (0 : ℤ) ∉ A ∩ Icc (1 : ℤ) (d : ℤ) := by simp [mem_Icc]
    have hAI_sub : A ∩ Icc (1 : ℤ) (d : ℤ) ⊆ Icc (1 : ℤ) (d : ℤ) := inter_subset_right
    have hR_eq : R = Icc (1 : ℤ) (d : ℤ) \ (A ∩ Icc (1 : ℤ) (d : ℤ)) := by
      ext x
      simp [R, mem_sdiff]
    rw [hR_eq, card_sdiff_of_subset hAI_sub, Int.card_Icc]
    have hcard_AI : #(A ∩ Icc (1 : ℤ) (d : ℤ)) = #A - 1 := by
      have := card_insert_of_notMem h0_not
      rw [← hA_eq] at this
      omega
    omega
  have hpig : ∀ w ∈ R, w ∈ 2 • A ∨ w + (d : ℤ) ∈ 2 • A := by
    intro w hw
    obtain ⟨hwI, hw_not⟩ := mem_sdiff.mp hw
    obtain ⟨hw1, hwd⟩ := mem_Icc.mp hwI
    have hw_lt : w < (d : ℤ) := lt_of_le_of_ne hwd (fun h ↦ hw_not (h ▸ hd_mem))
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hw2A, hwd2A⟩
    set A1 := A.filter fun a ↦ 0 < a ∧ a < w
    set A2 := A.filter fun a ↦ w < a ∧ a < (d : ℤ)
    set T1 := A1.image fun a ↦ w - a
    set T2 := A2.image fun a ↦ w + (d : ℤ) - a
    have hA1_T1 : Disjoint A1 T1 := disjoint_left.mpr fun z hz1 hz2 ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz2
      exact hw2A (two_nsmul A ▸ mem_add.mpr ⟨w - a, (mem_filter.mp hz1).1,
        a, (mem_filter.mp ha).1, by ring⟩)
    have hA2_T2 : Disjoint A2 T2 := disjoint_left.mpr fun z hz1 hz2 ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz2
      exact hwd2A (two_nsmul A ▸ mem_add.mpr ⟨w + (d : ℤ) - a, (mem_filter.mp hz1).1,
        a, (mem_filter.mp ha).1, by ring⟩)
    have hT1_sub : T1 ⊆ Icc 1 (w - 1) := fun z hz ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      have := (mem_filter.mp ha).2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hT2_sub : T2 ⊆ Icc (w + 1) ((d : ℤ) - 1) := fun z hz ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      have := (mem_filter.mp ha).2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hA1_sub : A1 ⊆ Icc 1 (w - 1) := fun a ha ↦ by
      have := (mem_filter.mp ha).2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hA2_sub : A2 ⊆ Icc (w + 1) ((d : ℤ) - 1) := fun a ha ↦ by
      have := (mem_filter.mp ha).2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hU_sub : (A1 ∪ T1) ∪ (A2 ∪ T2) ∪ {w} ⊆ Icc 1 ((d : ℤ) - 1) := by
      intro z hz
      rcases mem_union.mp hz with h | h
      · rcases mem_union.mp h with h1 | h2
        · rcases mem_union.mp h1 with hA1 | hT1
          · have := mem_Icc.mp (hA1_sub hA1); exact mem_Icc.mpr ⟨this.1, by omega⟩
          · have := mem_Icc.mp (hT1_sub hT1); exact mem_Icc.mpr ⟨this.1, by omega⟩
        · rcases mem_union.mp h2 with hA2 | hT2
          · have := mem_Icc.mp (hA2_sub hA2); exact mem_Icc.mpr ⟨by omega, this.2⟩
          · have := mem_Icc.mp (hT2_sub hT2); exact mem_Icc.mpr ⟨by omega, this.2⟩
      · rw [mem_singleton.mp h]
        exact mem_Icc.mpr ⟨hw1, by omega⟩
    have hd12 : Disjoint (A1 ∪ T1) (A2 ∪ T2) := disjoint_left.mpr fun z h1 h2 ↦ by
      have hz1 : z ≤ w - 1 := by
        rcases mem_union.mp h1 with hA1 | hT1
        · exact (mem_Icc.mp (hA1_sub hA1)).2
        · exact (mem_Icc.mp (hT1_sub hT1)).2
      have hz2 : w + 1 ≤ z := by
        rcases mem_union.mp h2 with hA2 | hT2
        · exact (mem_Icc.mp (hA2_sub hA2)).1
        · exact (mem_Icc.mp (hT2_sub hT2)).1
      omega
    have hdw : Disjoint ((A1 ∪ T1) ∪ (A2 ∪ T2)) {w} := disjoint_singleton_right.mpr fun hm ↦ by
      rcases mem_union.mp hm with h1 | h2
      · rcases mem_union.mp h1 with hA1 | hT1
        · have := (mem_Icc.mp (hA1_sub hA1)).2; omega
        · have := (mem_Icc.mp (hT1_sub hT1)).2; omega
      · rcases mem_union.mp h2 with hA2 | hT2
        · have := (mem_Icc.mp (hA2_sub hA2)).1; omega
        · have := (mem_Icc.mp (hT2_sub hT2)).1; omega
    have hA_part : #A = #A1 + #A2 + 2 := by
      have hA_split : A = (A1 ∪ A2) ∪ {0, (d : ℤ)} := by
        ext a
        simp only [mem_union, mem_filter, mem_insert, mem_singleton, A1, A2]
        constructor
        · intro ha
          have haI := mem_Icc.mp (hsub ha)
          rcases eq_or_lt_of_le haI.1 with rfl | ha_pos
          · exact Or.inr (Or.inl rfl)
          · rcases eq_or_lt_of_le haI.2 with rfl | ha_lt
            · exact Or.inr (Or.inr rfl)
            · have ha_ne_w : a ≠ w := fun h ↦ hw_not (h ▸ ha)
              rcases lt_or_gt_of_ne ha_ne_w with h1 | h2
              · exact Or.inl (Or.inl ⟨ha, ha_pos, h1⟩)
              · exact Or.inl (Or.inr ⟨ha, h2, ha_lt⟩)
        · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | (rfl | rfl))
          · exact ha
          · exact ha
          · exact hA.zero_mem
          · exact hd_mem
      have hd_A12 : Disjoint A1 A2 := disjoint_left.mpr fun a ha1 ha2 ↦ by
        have := (mem_filter.mp ha1).2; have := (mem_filter.mp ha2).2; omega
      have hd_A0d : Disjoint (A1 ∪ A2) {0, (d : ℤ)} := disjoint_left.mpr fun a h1 h2 ↦ by
        simp only [mem_union, mem_insert, mem_singleton] at h1 h2
        rcases h1 with hA1 | hA2
        · have := (mem_filter.mp hA1).2
          rcases h2 with rfl | rfl <;> omega
        · have := (mem_filter.mp hA2).2
          rcases h2 with rfl | rfl <;> omega
      rw [hA_split, card_union_of_disjoint hd_A0d, card_union_of_disjoint hd_A12,
        card_pair (by omega : (0 : ℤ) ≠ d)]
    have hT1_card : #T1 = #A1 := card_image_of_injective A1 (fun _ _ h ↦ by omega)
    have hT2_card : #T2 = #A2 := card_image_of_injective A2 (fun _ _ h ↦ by omega)
    have hcard_le := card_le_card hU_sub
    rw [card_union_of_disjoint hdw, card_union_of_disjoint hd12, card_union_of_disjoint hA1_T1,
      card_union_of_disjoint hA2_T2, card_singleton, hT1_card, hT2_card, Int.card_Icc] at hcard_le
    omega
  set S : Finset ℤ := A ∪ A.image (· + (d : ℤ))
  set T : Finset ℤ := R.image fun w ↦ if w ∈ 2 • A then w else w + (d : ℤ)
  have hST_sub : S ∪ T ⊆ 2 • A := union_subset
    (fun z hz ↦ by
      rcases mem_union.mp hz with hzA | hzAd
      · exact two_nsmul A ▸ mem_add.mpr ⟨0, hA.zero_mem, z, hzA, zero_add z⟩
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hzAd
        exact two_nsmul A ▸ mem_add.mpr ⟨a, ha, d, hd_mem, rfl⟩)
    (fun z hz ↦ by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      split_ifs with hw2
      · exact hw2
      · exact (hpig w hw).resolve_left hw2)
  have hST_disj : Disjoint S T := disjoint_left.mpr fun z hzS hzT ↦ by
    obtain ⟨w, hw, hwz⟩ := mem_image.mp hzT
    obtain ⟨hwI, hw_not⟩ := mem_sdiff.mp hw
    obtain ⟨hw1, hwd⟩ := mem_Icc.mp hwI
    have hw_lt : w < (d : ℤ) := lt_of_le_of_ne hwd (fun h ↦ hw_not (h ▸ hd_mem))
    rcases mem_union.mp hzS with hzA | hzAd
    · have hz_le : z ≤ (d : ℤ) := hd_cast ▸ le_max' A z hzA
      split_ifs at hwz
      · rw [← hwz] at hzA; exact hw_not hzA
      · omega
    · obtain ⟨a, ha, ha_eq⟩ := mem_image.mp hzAd
      have ha_nn : 0 ≤ a := hA.nonneg ha
      have ha_le : a ≤ (d : ℤ) := hd_cast ▸ le_max' A a ha
      split_ifs at hwz
      · have : a = 0 := by omega
        omega
      · have haw : a = w := by omega
        rw [← haw] at hw_not
        exact hw_not ha
  have hS_card : #S = 2 * #A - 1 := by
    have hA_inter : A ∩ A.image (· + (d : ℤ)) = {(d : ℤ)} := by
      ext z
      simp only [mem_inter, mem_image, mem_singleton]
      constructor
      · rintro ⟨hzA, a, ha, rfl⟩
        have := hA.nonneg ha
        have hle : a + (d : ℤ) ≤ A.max' hA.nonempty := le_max' A (a + d) hzA
        omega
      · rintro rfl
        exact ⟨hd_mem, 0, hA.zero_mem, zero_add _⟩
    have hcard_img : #(A.image (· + (d : ℤ))) = #A :=
      card_image_of_injective A (fun _ _ h ↦ by omega)
    have hcard_un := card_union_add_card_inter A (A.image (· + (d : ℤ)))
    change #S + #(A ∩ A.image (· + (d : ℤ))) = #A + #(A.image (· + (d : ℤ))) at hcard_un
    rw [hA_inter, card_singleton, hcard_img] at hcard_un
    omega
  have hT_card : #T = #R := card_image_of_injOn fun w1 hw1 w2 hw2 h12 ↦ by
    have h1 := mem_Icc.mp (mem_sdiff.mp hw1).1
    have h2 := mem_Icc.mp (mem_sdiff.mp hw2).1
    have hlt1 : w1 < (d : ℤ) := lt_of_le_of_ne h1.2 (fun h ↦ (mem_sdiff.mp hw1).2 (h ▸ hd_mem))
    have hlt2 : w2 < (d : ℤ) := lt_of_le_of_ne h2.2 (fun h ↦ (mem_sdiff.mp hw2).2 (h ▸ hd_mem))
    split_ifs at h12 <;> omega
  have hcard_le := card_le_card hST_sub
  rw [card_union_of_disjoint hST_disj, hS_card, hT_card, hR_card] at hcard_le
  have hdk : #A - 1 ≤ d := by
    have := card_sub_one_le_intDiam A
    omega
  rw [hd_eq]
  omega

/-- Unconditional verification of the diameter lower bound at `h = 2` for every `k ≥ 3`. -/
theorem rajagopalDiameterLowerBound_two {k : ℕ} (hk : 3 ≤ k) {A : Finset ℤ} (hA : #A = k) :
    #(2 • (Icc (0 : ℤ) ((k : ℤ) - 2) ∪ {(intDiam A : ℤ)})) ≤ #(2 • A) := by
  obtain ⟨N, hN, hAN⟩ := PaperLib.Finset.exists_isNormalized_isAffineEquiv (A := A) (by omega)
  have hN_card : #N = k := by rw [← hAN.card_eq, hA]
  have hN_diam : intDiam N = intDiam A := IsAffineEquiv.intDiam_eq hAN.symm
  have hN_sum : #(2 • N) = #(2 • A) := hAN.symm.card_nsmul_eq 2
  have hd_ge : k - 1 ≤ intDiam A := by
    have := card_sub_one_le_intDiam A
    omega
  have hle_min := card_two_nsmul_insert_Icc_le hk hd_ge
  rw [← hN_sum]
  by_cases hsmall : intDiam A ≤ 2 * k - 3
  · have hbound :=
      two_sumset_card_ge_add_diam hN (by omega) (by rw [hN_diam, hN_card]; exact hsmall)
    rw [hN_card, hN_diam] at hbound
    exact le_trans hle_min (le_trans (min_le_left _ _) hbound)
  · have hgcd_id : N.gcd id = 1 := by
      have hg_nn : 0 ≤ N.gcd id := Int.nonneg_of_normalize_eq_self normalize_gcd
      have hdvd_nat : (N.gcd id).natAbs ∣ N.gcd Int.natAbs :=
        dvd_gcd fun x hx ↦ Int.natAbs_dvd_natAbs.mpr (gcd_dvd hx)
      rw [hN.gcd_eq_one, Nat.dvd_one] at hdvd_nat
      omega
    have hfreiman := freiman_three_n_sub_three hN.nonempty (by omega) hN.min'_eq_zero hgcd_id
    have hmax_ge : 2 * k - 3 ≤ (N.max' hN.nonempty).toNat := by
      have := IsNormalized.intDiam_eq_max' hN
      omega
    rw [hN_card] at hfreiman
    have h3k3 : 3 * k - 3 ≤ #(2 • N) := by
      rw [min_eq_right hmax_ge] at hfreiman
      omega
    exact le_trans hle_min (le_trans (min_le_right _ _) h3k3)

/-- Concrete benchmark witness for `Finset.intDiam` on sparse and arithmetic sets. -/
theorem intDiam_witness :
    intDiam ({0, 2, 6} : Finset ℤ) = 3 ∧ intDiam ({0, 2, 4} : Finset ℤ) = 2 := by
  have h1 : intDiam ({0, 2, 6} : Finset ℤ) = 3 := by
    have heq : PaperLib.Finset.IsAffineEquiv ({0, 1, 3} : Finset ℤ) ({0, 2, 6} : Finset ℤ) := by
      refine ⟨2, 0, two_ne_zero, ?_⟩
      ext q
      simp only [mem_image, mem_insert, mem_singleton]
      constructor
      · rintro ⟨x, rfl | rfl | rfl, rfl⟩
        · exact ⟨0, Or.inl rfl, by norm_num⟩
        · exact ⟨1, Or.inr (Or.inl rfl), by norm_num⟩
        · exact ⟨3, Or.inr (Or.inr rfl), by norm_num⟩
      · rintro ⟨x, rfl | rfl | rfl, rfl⟩
        · exact ⟨0, Or.inl rfl, by norm_num⟩
        · exact ⟨2, Or.inr (Or.inl rfl), by norm_num⟩
        · exact ⟨6, Or.inr (Or.inr rfl), by norm_num⟩
    have hnorm : PaperLib.Finset.IsNormalized ({0, 1, 3} : Finset ℤ) := by
      refine ⟨by simp, fun x hx ↦ ?_, ?_⟩
      · simp only [mem_insert, mem_singleton] at hx
        omega
      · decide
    have hmax : ({0, 1, 3} : Finset ℤ).max' hnorm.nonempty = 3 :=
      le_antisymm (max'_le _ _ _ fun x hx ↦ by simp only [mem_insert, mem_singleton] at hx; omega)
        (le_max' _ _ (by simp))
    rw [← IsAffineEquiv.intDiam_eq heq, IsNormalized.intDiam_eq_max' hnorm, hmax]
    norm_num
  have h2 : intDiam ({0, 2, 4} : Finset ℤ) = 2 := by
    have heq : PaperLib.Finset.IsAffineEquiv (Icc (0 : ℤ) 2) ({0, 2, 4} : Finset ℤ) := by
      refine ⟨2, 0, two_ne_zero, ?_⟩
      ext q
      simp only [mem_image, mem_Icc, mem_insert, mem_singleton]
      constructor
      · rintro ⟨x, rfl | rfl | rfl, rfl⟩
        · exact ⟨0, by omega, by norm_num⟩
        · exact ⟨1, by omega, by norm_num⟩
        · exact ⟨2, by omega, by norm_num⟩
      · rintro ⟨x, hx, rfl⟩
        rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
        · exact ⟨0, Or.inl rfl, by norm_num⟩
        · exact ⟨2, Or.inr (Or.inl rfl), by norm_num⟩
        · exact ⟨4, Or.inr (Or.inr rfl), by norm_num⟩
    rw [← IsAffineEquiv.intDiam_eq heq, intDiam_Icc (by omega)]
    decide
  exact ⟨h1, h2⟩

end BaseCasesAndWitnesses

end Finset
