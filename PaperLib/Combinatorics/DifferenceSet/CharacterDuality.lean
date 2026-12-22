module

public import PaperLib.Combinatorics.Additive.Bohr
public import PaperLib.Combinatorics.DifferenceSet.Defs
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Character-Sum Characterization and Delsarte Duality for Partial Difference Sets

This module develops discrete Fourier analysis for regular partial difference sets (PDSs) in
finite abelian groups over `ℂ`, following Ma (1994) and Delsarte (1973):

1. **Discriminant positivity and nonnegativity**: `Finset.IsRegularPDS.four_le_pdsDiscriminant`,
   `pdsDiscriminant_pos`, `pdsDiscriminant_eq_sq_of_card_eq`, `pdsDiscriminant_nonneg`, and
   `pdsDiscriminant_nonneg_of_one_lt`.
2. **Ma's character-sum characterization (`Finset.isRegularPDS_iff_charSum_mem`)**: Fourier square
   formula `charSum_sq_eq_sum_addDiffCount`, quadratic equation `IsRegularPDS.charSum_sq_eq`,
   `Complex.sqrt` and `Real.sqrt` eigenvalue formulas, and the `↔` characterization via Fourier
   inversion.
3. **Delsarte dual partial difference sets (`Finset.dualPDSPos`, `Finset.dualPDSNeg`)**:
   partition of `AddChar G ℂ \ {0}`, negation closure, exact cardinalities and `0 < #S < v - 1`,
   character evaluations on `G \ {0}`, Delsarte's Dual PDS Theorems, algebraic and unconditional
   Type II duality, and biduality via `AddChar.doubleDualEquiv`.
4. **Concrete witnesses**: `ZMod 4` (`{1, 3}`), `ZMod 5` (`{1, 4}` Paley non-Type-II), `ZMod 6`
   (`{2, 4}` with `m = 0`), and `ZMod 3` (`{1, 2}` boundary `k = v - 1`).

## Main declarations

- `Finset.IsRegularPDS.four_le_pdsDiscriminant`, `Finset.IsRegularPDS.pdsDiscriminant_pos`,
  `Finset.IsRegularPDS.pdsDiscriminant_nonneg`,
  `Finset.IsRegularPDS.pdsDiscriminant_nonneg_of_one_lt`
- `Finset.charSum_sq_eq_sum_addDiffCount`, `Finset.IsRegularPDS.charSum_sq_eq`,
  `Finset.IsRegularPDS.two_mul_charSum_sub_sq_eq`, `Finset.IsRegularPDS.charSum_eq_complex_sqrt`,
  `Finset.IsRegularPDS.charSum_eq_real_sqrt`, `Finset.isRegularPDS_iff_charSum_mem`
- `Finset.dualPDSPos`, `Finset.dualPDSNeg`, `Finset.IsRegularPDS.card_dualPDSPos_eq`,
  `Finset.IsRegularPDS.card_dualPDSNeg_eq`, `Finset.IsRegularPDS.sum_dualPDSPos_apply`,
  `Finset.IsRegularPDS.sum_dualPDSNeg_apply`,
  `Finset.IsRegularPDS.exists_isRegularPDS_dualPDSPos`,
  `Finset.IsRegularPDS.exists_isRegularPDS_dualPDSNeg`, `Finset.isTypeIIPDS_dualPDSPos_of_eq`,
  `Finset.isTypeIIPDS_dualPDSNeg_of_eq`, `Finset.IsTypeIIPDS.exists_isTypeIIPDS_dualPDSPos`,
  `Finset.IsTypeIIPDS.exists_isTypeIIPDS_dualPDSNeg`,
  `Finset.IsRegularPDS.dualPDSPos_dualPDSPos_map_doubleDualEquiv_symm`,
  `Finset.IsRegularPDS.dualPDSNeg_dualPDSNeg_map_doubleDualEquiv_symm`

## References

* James A. Davis, Sophie Huczynska, Laura Johnson, John Polhill, *Denniston partial difference
  sets exist in the odd prime case*, arXiv:2311.00512 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Finset

/-! ### 1. Discriminant Positivity and Nonnegativity -/

section Discriminant

private lemma four_le_pdsDiscriminant_of_counting {v k l m : ℕ} (hk : 0 < k) (hkv : k < v - 1)
    (hcount : k * (k - 1) = k * l + (v - 1 - k) * m) :
    (4 : ℤ) ≤ pdsDiscriminant k l m := by
  have hsub1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hsub2 : ((v - 1 - k : ℕ) : ℤ) = (v : ℤ) - 1 - k := by omega
  have hcntZ : (k : ℤ) * ((k : ℤ) - l - 1) = (m : ℤ) * ((v : ℤ) - 1 - k) := by
    have hnatZ := congrArg (Nat.cast (R := ℤ)) hcount
    push_cast at hnatZ
    rw [hsub1, hsub2] at hnatZ
    linarith
  have hvk : (0 : ℤ) < (v : ℤ) - 1 - k := by omega
  have hkl_nn : (0 : ℤ) ≤ (k : ℤ) - l - 1 := by
    by_contra hneg
    have hlhs : (k : ℤ) * ((k : ℤ) - l - 1) < 0 := mul_neg_of_pos_of_neg (by omega) (by omega)
    have hrhs : (0 : ℤ) ≤ (m : ℤ) * ((v : ℤ) - 1 - k) := mul_nonneg (Nat.cast_nonneg m) hvk.le
    linarith
  have hsq_id : pdsDiscriminant k l m = ((l : ℤ) - m + 2) ^ 2 + 4 * ((k : ℤ) - l - 1) := by
    rw [pdsDiscriminant_def]; ring
  rcases eq_or_lt_of_le hkl_nn with hkl0 | hklpos
  · have hm0 : m = 0 := by
      have hmul : (m : ℤ) * ((v : ℤ) - 1 - k) = 0 := by rw [← hcntZ, ← hkl0, mul_zero]
      exact Int.ofNat.inj ((mul_eq_zero.mp hmul).resolve_right hvk.ne')
    have hge2 : (2 : ℤ) ≤ (l : ℤ) - m + 2 := by omega
    have hsq4 : (4 : ℤ) ≤ ((l : ℤ) - m + 2) ^ 2 := by nlinarith
    linarith
  · have h4 : (4 : ℤ) ≤ 4 * ((k : ℤ) - l - 1) := by omega
    linarith [sq_nonneg ((l : ℤ) - m + 2)]

private lemma pdsDiscriminant_eq_sq_of_counting_card_eq {v k l m : ℕ} (hk : 0 < k)
    (hkv : k = v - 1) (hcount : k * (k - 1) = k * l + (v - 1 - k) * m) :
    pdsDiscriminant k l m = ((k : ℤ) - m + 1) ^ 2 := by
  have hvsub : v - 1 - k = 0 := by omega
  rw [hvsub, zero_mul, add_zero] at hcount
  have hl : k - 1 = l := Nat.eq_of_mul_eq_mul_left hk hcount
  have hlZ : (l : ℤ) = (k : ℤ) - 1 := by rw [← hl, Nat.cast_sub hk, Nat.cast_one]
  rw [pdsDiscriminant_def, hlZ]; ring

private lemma pdsDiscriminant_nonneg_of_counting {v k l m : ℕ} (hk : 0 < k) (hle : k ≤ v - 1)
    (hcount : k * (k - 1) = k * l + (v - 1 - k) * m) :
    (0 : ℤ) ≤ pdsDiscriminant k l m := by
  rcases eq_or_lt_of_le hle with hkv | hkv
  · rw [pdsDiscriminant_eq_sq_of_counting_card_eq hk hkv hcount]; exact sq_nonneg _
  · exact le_trans (by norm_num) (four_le_pdsDiscriminant_of_counting hk hkv hcount)

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

/-- For a regular `(v, k, l, m)`-PDS with `0 < k < v - 1`, `4 ≤ pdsDiscriminant k l m`. -/
theorem IsRegularPDS.four_le_pdsDiscriminant {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) (hkv : k < v - 1) :
    (4 : ℤ) ≤ pdsDiscriminant k l m :=
  four_le_pdsDiscriminant_of_counting hk hkv hD.counting_eq

/-- For a regular `(v, k, l, m)`-PDS with `0 < k < v - 1`, `0 < pdsDiscriminant k l m`. -/
theorem IsRegularPDS.pdsDiscriminant_pos {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) (hkv : k < v - 1) :
    (0 : ℤ) < pdsDiscriminant k l m :=
  lt_of_lt_of_le (by norm_num) (hD.four_le_pdsDiscriminant hk hkv)

/-- In the boundary case `k = v - 1` (`0 < k`), the discriminant of a regular `(v, k, l, m)`-PDS
is `((k : ℤ) - m + 1) ^ 2`. -/
theorem IsRegularPDS.pdsDiscriminant_eq_sq_of_card_eq {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) (hkv : k = v - 1) :
    pdsDiscriminant k l m = ((k : ℤ) - m + 1) ^ 2 :=
  pdsDiscriminant_eq_sq_of_counting_card_eq hk hkv hD.counting_eq

/-- For every regular `(v, k, l, m)`-PDS with `0 < k`, `0 ≤ pdsDiscriminant k l m`. -/
theorem IsRegularPDS.pdsDiscriminant_nonneg {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) :
    (0 : ℤ) ≤ pdsDiscriminant k l m :=
  pdsDiscriminant_nonneg_of_counting hk (Nat.le_sub_one_of_lt hD.card_lt) hD.counting_eq

/-- For every regular `(v, k, l, m)`-PDS in a nontrivial group (`1 < v`),
`0 ≤ pdsDiscriminant k l m`. -/
theorem IsRegularPDS.pdsDiscriminant_nonneg_of_one_lt {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hv : 1 < v) :
    (0 : ℤ) ≤ pdsDiscriminant k l m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hcnt := hD.counting_eq
    simp only [zero_mul, zero_add, Nat.sub_zero] at hcnt
    have hm0 : m = 0 := (mul_eq_zero.mp hcnt.symm).resolve_left (by omega)
    rw [pdsDiscriminant_def, hm0]
    simp only [CharP.cast_eq_zero, sub_zero, mul_zero, add_zero]
    exact sq_nonneg _
  · exact hD.pdsDiscriminant_nonneg hk

end Discriminant

/-! ### 2. Fourier Relation and Ma's Character-Sum Characterization -/

private lemma charSum_eq_branches_of_sq {c b z r : ℂ}
    (hsq : (2 * c - b) ^ 2 = z) (hr : r ^ 2 = z) :
    c = (b + r) / 2 ∨ c = (b - r) / 2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans hr.symm) with h | h
  · left; linear_combination h / 2
  · right; linear_combination h / 2

section MaCharBasic

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- For a negation-closed subset `D ⊆ G`, `star (ψ.charSum D) = ψ.charSum D`. -/
theorem charSum_conj_eq_of_isNegClosed {D : Finset G} (hD : D.IsNegClosed) (ψ : AddChar G ℂ) :
    star (ψ.charSum D) = ψ.charSum D := by
  classical
  rw [← AddChar.charSum_neg, (isNegClosed_iff_neg_eq D).mp hD]

/-- For a negation-closed subset `D ⊆ G`, every complex additive character sum `ψ.charSum D`
is real (`(ψ.charSum D).im = 0`). -/
theorem charSum_im_eq_zero_of_isNegClosed {D : Finset G} (hD : D.IsNegClosed) (ψ : AddChar G ℂ) :
    (ψ.charSum D).im = 0 :=
  Complex.conj_eq_iff_im.mp (charSum_conj_eq_of_isNegClosed hD ψ)

end MaCharBasic

section MaCharacterization

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- For a negation-closed subset `D ⊆ G`, `(ψ.charSum D) ^ 2` equals the Fourier transform of
`addDiffCount D D`. -/
theorem charSum_sq_eq_sum_addDiffCount {D : Finset G} (hD : D.IsNegClosed) (ψ : AddChar G ℂ) :
    (ψ.charSum D) ^ 2 = ∑ g : G, (addDiffCount D D g : ℂ) * ψ g := by
  have hprod : (ψ.charSum D) ^ 2 = ∑ p ∈ D ×ˢ D, ψ (p.1 - p.2) := by
    rw [sq]; nth_rw 2 [← charSum_conj_eq_of_isNegClosed hD ψ]
    rw [AddChar.charSum_def, star_sum, sum_mul_sum, ← sum_product']
    exact sum_congr rfl fun p _ ↦ by
      rw [sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_neg_eq_conj, Complex.star_def]
  rw [hprod, ← sum_fiberwise_of_maps_to (s := D ×ˢ D) (t := (univ : Finset G))
    (g := fun p : G × G ↦ p.1 - p.2) (f := fun p : G × G ↦ ψ (p.1 - p.2))
    (fun _ _ ↦ mem_univ _)]
  refine sum_congr rfl fun g _ ↦ ?_
  have hconst : ∑ p ∈ (D ×ˢ D).filter (fun p ↦ p.1 - p.2 = g), ψ (p.1 - p.2) =
      ∑ _p ∈ (D ×ˢ D).filter (fun p ↦ p.1 - p.2 = g), ψ g :=
    sum_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2]
  rw [hconst, sum_const, nsmul_eq_mul, addDiffCount_eq_card_filter_sub]

private lemma sum_char_erase_zero {D : Finset G} (h0 : (0 : G) ∉ D) {ψ : AddChar G ℂ}
    (hψ : ψ ≠ 0) :
    ∑ g ∈ (univ : Finset G).erase 0 \ D, ψ g = -1 - ψ.charSum D := by
  have hsub : D ⊆ (univ : Finset G).erase 0 :=
    fun x hx ↦ mem_erase.mpr ⟨fun h ↦ h0 (h ▸ hx), mem_univ x⟩
  have herase : ∑ g ∈ (univ : Finset G).erase 0, ψ g = -1 := by
    have h := add_sum_erase (univ : Finset G) (fun g ↦ ψ g) (mem_univ (0 : G))
    rw [ψ.map_zero_eq_one, AddChar.sum_eq_zero_iff_ne_zero.mpr hψ] at h
    exact eq_neg_of_add_eq_zero_right h
  have hsplit := sum_sdiff hsub (f := fun g ↦ ψ g)
  rw [herase, ← AddChar.charSum_def ψ D] at hsplit
  linear_combination hsplit

/-- Quadratic character-sum equation for a regular `(v, k, l, m)`-PDS against nontrivial
complex additive characters `ψ ≠ 0`. -/
theorem IsRegularPDS.charSum_sq_eq {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularPDS v k l m)
    {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) :
    (ψ.charSum D) ^ 2 = ((l : ℂ) - m) * ψ.charSum D + ((k : ℂ) - m) := by
  rw [charSum_sq_eq_sum_addDiffCount hD.2.2 ψ]
  have hsub : D ⊆ (univ : Finset G).erase 0 :=
    fun x hx ↦ mem_erase.mpr ⟨fun h ↦ hD.2.1 (h ▸ hx), mem_univ x⟩
  have hDpart : ∑ g ∈ D, (addDiffCount D D g : ℂ) * ψ g = (l : ℂ) * ψ.charSum D := by
    rw [AddChar.charSum_def, mul_sum]
    exact sum_congr rfl fun g hg ↦ by
      rw [IsPartialDifferenceSet.addDiffCount_eq_of_mem hD.1 (mem_erase.mp (hsub hg)).1 hg]
  have hCpart : ∑ g ∈ (univ : Finset G).erase 0 \ D, (addDiffCount D D g : ℂ) * ψ g =
      (m : ℂ) * (-1 - ψ.charSum D) := by
    rw [← sum_char_erase_zero hD.2.1 hψ, mul_sum]
    exact sum_congr rfl fun g hg ↦ by
      rw [mem_sdiff, mem_erase] at hg
      rw [IsPartialDifferenceSet.addDiffCount_eq_of_notMem hD.1 hg.1.1 hg.2]
  rw [← add_sum_erase (univ : Finset G) (fun g ↦ (addDiffCount D D g : ℂ) * ψ g)
      (mem_univ (0 : G)), addDiffCount_self_zero, hD.1.2.1, ψ.map_zero_eq_one, mul_one,
    ← sum_sdiff hsub (f := fun g ↦ (addDiffCount D D g : ℂ) * ψ g), hDpart, hCpart]
  ring

/-- Completed-square form `(2 * ψ.charSum D - (l - m)) ^ 2 = pdsDiscriminant k l m`. -/
theorem IsRegularPDS.two_mul_charSum_sub_sq_eq {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) :
    (2 * ψ.charSum D - ((l : ℂ) - m)) ^ 2 = (pdsDiscriminant k l m : ℂ) := by
  have hsq := hD.charSum_sq_eq hψ
  rw [pdsDiscriminant_def]; push_cast; linear_combination 4 * hsq

/-- Unconditional complex square-root formula for nontrivial character sums of a regular PDS. -/
theorem IsRegularPDS.charSum_eq_complex_sqrt {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) :
    ψ.charSum D = (((l : ℂ) - m) + Complex.sqrt (pdsDiscriminant k l m : ℂ)) / 2 ∨
      ψ.charSum D = (((l : ℂ) - m) - Complex.sqrt (pdsDiscriminant k l m : ℂ)) / 2 :=
  charSum_eq_branches_of_sq (hD.two_mul_charSum_sub_sq_eq hψ) (by rw [Complex.sqrt]; simp)

/-- Real square-root formula for nontrivial character sums when `0 ≤ pdsDiscriminant k l m`. -/
theorem IsRegularPDS.charSum_eq_real_sqrt_of_nonneg {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hΔ : 0 ≤ pdsDiscriminant k l m)
    {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) :
    ψ.charSum D = (((l : ℂ) - m) + (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) / 2 ∨
      ψ.charSum D = (((l : ℂ) - m) - (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) / 2 := by
  refine charSum_eq_branches_of_sq (hD.two_mul_charSum_sub_sq_eq hψ) ?_
  exact_mod_cast Real.sq_sqrt (by exact_mod_cast hΔ : (0 : ℝ) ≤ _)

/-- Real square-root formula for nontrivial character sums when `0 < k`. -/
theorem IsRegularPDS.charSum_eq_real_sqrt {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) :
    ψ.charSum D = (((l : ℂ) - m) + (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) / 2 ∨
      ψ.charSum D = (((l : ℂ) - m) - (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) / 2 :=
  hD.charSum_eq_real_sqrt_of_nonneg (hD.pdsDiscriminant_nonneg hk) hψ

/-- Real square-root formula for nontrivial character sums when `1 < v`. -/
theorem IsRegularPDS.charSum_eq_real_sqrt_of_one_lt {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hv : 1 < v) {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) :
    ψ.charSum D = (((l : ℂ) - m) + (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) / 2 ∨
      ψ.charSum D = (((l : ℂ) - m) - (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) / 2 :=
  hD.charSum_eq_real_sqrt_of_nonneg (hD.pdsDiscriminant_nonneg_of_one_lt hv) hψ

private lemma fourier_eval_eq_of_addChar_sum {H : Type*} [AddCommGroup H] [Fintype H]
    {f : H → ℂ} (g : H) :
    ∑ ψ : AddChar H ℂ, (∑ x : H, f x * ψ x) * ψ (-g) = (Fintype.card H : ℂ) * f g := by
  classical
  calc
    ∑ ψ : AddChar H ℂ, (∑ x : H, f x * ψ x) * ψ (-g)
      = ∑ ψ : AddChar H ℂ, ∑ x : H, f x * (ψ x * ψ (-g)) :=
          sum_congr rfl fun ψ _ ↦ by rw [sum_mul]; exact sum_congr rfl fun x _ ↦ mul_assoc _ _ _
    _ = ∑ x : H, f x * ∑ ψ : AddChar H ℂ, ψ (x - g) := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [mul_sum]
          exact sum_congr rfl fun ψ _ ↦ by rw [sub_eq_add_neg, ψ.map_add_eq_mul]
    _ = ∑ x : H, f x * (if x = g then (Fintype.card H : ℂ) else 0) :=
          sum_congr rfl fun x _ ↦ by simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
    _ = (Fintype.card H : ℂ) * f g := by simp [mul_comm]

/-- **Ma's Character-Sum Characterization of Regular Partial Difference Sets**: given `|G| = v`,
`#D = k` with `0 < k`, `0 ∉ D`, `-D = D`, and `k * k = k + l * k + m * (v - k - 1)`, `D` is a
regular `(v, k, l, m)`-PDS iff every nontrivial `ψ.charSum D` lies in `{((l - m) ± √Δ) / 2}`. -/
theorem isRegularPDS_iff_charSum_mem {v k l m : ℕ} {D : Finset G}
    (hv : Fintype.card G = v) (hk : #D = k) (hkpos : 0 < k) (h0 : (0 : G) ∉ D)
    (hneg : D.IsNegClosed) (hcount : k * k = k + l * k + m * (v - k - 1)) :
    D.IsRegularPDS v k l m ↔
      ∀ ψ : AddChar G ℂ, ψ ≠ 0 →
        ψ.charSum D = (((l : ℂ) - m) + (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) / 2 ∨
          ψ.charSum D = (((l : ℂ) - m) - (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) / 2 := by
  refine ⟨fun hD _ hψ ↦ hD.charSum_eq_real_sqrt hkpos hψ, fun hchar ↦ ?_⟩
  have hsub : D ⊆ (univ : Finset G).erase 0 :=
    fun x hx ↦ mem_erase.mpr ⟨fun h ↦ h0 (h ▸ hx), mem_univ x⟩
  have hle : k ≤ v - 1 := by
    have hcard := card_le_card hsub
    rwa [card_erase_of_mem (mem_univ (0 : G)), card_univ, hv, hk] at hcard
  have hk_eq : k * (k - 1) + k = k * k := by
    cases k with
    | zero => exact absurd hkpos (Nat.lt_irrefl 0)
    | succ n => simp [Nat.mul_add, add_comm]
  have hcount' : k * (k - 1) = k * l + (v - 1 - k) * m := by
    have h1 : k * (k - 1) + k = k + l * k + m * (v - 1 - k) := by
      rw [show v - 1 - k = v - k - 1 by omega]; exact hk_eq.trans hcount
    nlinarith
  have hΔ : (0 : ℤ) ≤ pdsDiscriminant k l m :=
    pdsDiscriminant_nonneg_of_counting hkpos hle hcount'
  have hsqrt_sq : (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ) ^ 2 =
      (pdsDiscriminant k l m : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by exact_mod_cast hΔ : (0 : ℝ) ≤ _)
  let target : G → ℂ := fun g ↦ if g = 0 then (k : ℂ) else if g ∈ D then (l : ℂ) else (m : ℂ)
  have hsum_eq : ∀ ψ : AddChar G ℂ,
      ∑ g : G, (addDiffCount D D g : ℂ) * ψ g = ∑ g : G, target g * ψ g := by
    intro ψ
    rw [← charSum_sq_eq_sum_addDiffCount hneg ψ]
    have hsplit : ∑ g : G, target g * ψ g =
        (k : ℂ) + (l : ℂ) * ψ.charSum D +
          (m : ℂ) * ∑ g ∈ (univ : Finset G).erase 0 \ D, ψ g := by
      rw [← add_sum_erase (univ : Finset G) (fun g ↦ target g * ψ g) (mem_univ (0 : G)),
        show target 0 * ψ 0 = (k : ℂ) by simp [target],
        ← sum_sdiff hsub (f := fun g ↦ target g * ψ g)]
      have hDsum : ∑ g ∈ D, target g * ψ g = (l : ℂ) * ψ.charSum D := by
        rw [AddChar.charSum_def, mul_sum]
        exact sum_congr rfl fun g hg ↦ by simp [target, (mem_erase.mp (hsub hg)).1, hg]
      have hCsum : ∑ g ∈ (univ : Finset G).erase 0 \ D, target g * ψ g =
          (m : ℂ) * ∑ g ∈ (univ : Finset G).erase 0 \ D, ψ g := by
        rw [mul_sum]
        exact sum_congr rfl fun g hg ↦ by
          rw [mem_sdiff, mem_erase] at hg; simp [target, hg.1.1, hg.2]
      rw [hDsum, hCsum]; ring
    by_cases hψ : ψ = 0
    · subst hψ
      have hCcard : #((univ : Finset G).erase 0 \ D) = v - 1 - k := by
        rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ (0 : G)), card_univ, hv, hk]
      have hC0 : ∑ g ∈ (univ : Finset G).erase 0 \ D, (0 : AddChar G ℂ) g =
          ((v - 1 - k : ℕ) : ℂ) := by simp [hCcard]
      rw [AddChar.zero_charSum, hk, hsplit, AddChar.zero_charSum, hk, hC0]
      have hkk : (k : ℂ) * k = (k : ℂ) + (k : ℂ) * l + ((v - 1 - k : ℕ) : ℂ) * m := by
        exact_mod_cast (show k * k = k + k * l + (v - 1 - k) * m by
          rw [← hk_eq, hcount']; ring)
      linear_combination hkk
    · rw [hsplit, sum_char_erase_zero h0 hψ]
      have hquad : (ψ.charSum D) ^ 2 = ((l : ℂ) - m) * ψ.charSum D + ((k : ℂ) - m) := by
        rcases hchar ψ hψ with hbr | hbr <;>
        · have h2 : (2 * ψ.charSum D - ((l : ℂ) - m)) ^ 2 =
              (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ) ^ 2 := by rw [hbr]; ring
          rw [hsqrt_sq, pdsDiscriminant_def] at h2; push_cast at h2; linear_combination h2 / 4
      rw [hquad]; ring
  have hdiff_eq : ∀ g : G, (addDiffCount D D g : ℂ) = target g := fun g ↦ by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := G)))
    rw [← fourier_eval_eq_of_addChar_sum (f := fun x ↦ (addDiffCount D D x : ℂ)) g,
      ← fourier_eval_eq_of_addChar_sum (f := target) g]
    exact sum_congr rfl fun ψ _ ↦ by rw [hsum_eq ψ]
  refine ⟨⟨hv, hk, fun g hg ↦ ⟨fun hgD ↦ ?_, fun hgD ↦ ?_⟩⟩, h0, hneg⟩
  · exact Nat.cast_injective (by simpa [target, hg, hgD] using hdiff_eq g :
      (addDiffCount D D g : ℂ) = (l : ℂ))
  · exact Nat.cast_injective (by simpa [target, hg, hgD] using hdiff_eq g :
      (addDiffCount D D g : ℂ) = (m : ℂ))

end MaCharacterization

/-! ### 3. Delsarte Dual Partial Difference Sets -/

section DualPDSDefs

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The positive-eigenvalue Delsarte dual subset `S⁺(D)` in `AddChar G ℂ`, consisting of
nontrivial characters `ψ ≠ 0` whose character sum equals `((l - m) + √Δ) / 2`. -/
noncomputable def dualPDSPos (D : Finset G) (k l m : ℕ) : Finset (AddChar G ℂ) :=
  Finset.univ.filter fun ψ : AddChar G ℂ ↦
    ψ ≠ 0 ∧ ψ.charSum D = ((l : ℂ) - m + (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) / 2

/-- The negative-eigenvalue Delsarte dual subset `S⁻(D)` in `AddChar G ℂ`, consisting of
nontrivial characters `ψ ≠ 0` whose character sum equals `((l - m) - √Δ) / 2`. -/
noncomputable def dualPDSNeg (D : Finset G) (k l m : ℕ) : Finset (AddChar G ℂ) :=
  Finset.univ.filter fun ψ : AddChar G ℂ ↦
    ψ ≠ 0 ∧ ψ.charSum D = ((l : ℂ) - m - (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) / 2

/-- Definitional unfolding of `Finset.dualPDSPos`. -/
lemma dualPDSPos_def (D : Finset G) (k l m : ℕ) :
    dualPDSPos D k l m = Finset.univ.filter fun ψ : AddChar G ℂ ↦
      ψ ≠ 0 ∧
        ψ.charSum D = ((l : ℂ) - m + (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) / 2 := by
  rfl

/-- Definitional unfolding of `Finset.dualPDSNeg`. -/
lemma dualPDSNeg_def (D : Finset G) (k l m : ℕ) :
    dualPDSNeg D k l m = Finset.univ.filter fun ψ : AddChar G ℂ ↦
      ψ ≠ 0 ∧
        ψ.charSum D = ((l : ℂ) - m - (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) / 2 := by
  rfl

/-- Membership characterization for `Finset.dualPDSPos`. -/
@[simp, grind =]
lemma mem_dualPDSPos_iff {D : Finset G} {k l m : ℕ} {ψ : AddChar G ℂ} :
    ψ ∈ dualPDSPos D k l m ↔
      ψ ≠ 0 ∧
        ψ.charSum D = ((l : ℂ) - m + (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) / 2 := by
  simp [dualPDSPos]

/-- Membership characterization for `Finset.dualPDSNeg`. -/
@[simp, grind =]
lemma mem_dualPDSNeg_iff {D : Finset G} {k l m : ℕ} {ψ : AddChar G ℂ} :
    ψ ∈ dualPDSNeg D k l m ↔
      ψ ≠ 0 ∧
        ψ.charSum D = ((l : ℂ) - m - (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) / 2 := by
  simp [dualPDSNeg]

/-- The trivial character `0` does not lie in `Finset.dualPDSPos`. -/
lemma zero_notMem_dualPDSPos (D : Finset G) (k l m : ℕ) :
    (0 : AddChar G ℂ) ∉ dualPDSPos D k l m := by simp

/-- The trivial character `0` does not lie in `Finset.dualPDSNeg`. -/
lemma zero_notMem_dualPDSNeg (D : Finset G) (k l m : ℕ) :
    (0 : AddChar G ℂ) ∉ dualPDSNeg D k l m := by simp

private lemma charSum_neg_char {H : Type*} [AddCommGroup H] [Finite H] {D : Finset H}
    (ψ : AddChar H ℂ) : (-ψ).charSum D = star (ψ.charSum D) := by
  rw [AddChar.charSum_def, AddChar.charSum_def, star_sum]
  exact sum_congr rfl fun d _ ↦ by rw [AddChar.neg_apply, ψ.map_neg_eq_conj, Complex.star_def]

/-- `Finset.dualPDSPos` is negation-closed in `AddChar G ℂ`. -/
theorem isNegClosed_dualPDSPos (D : Finset G) (k l m : ℕ) :
    (dualPDSPos D k l m).IsNegClosed := by
  intro ψ hψ
  rw [mem_dualPDSPos_iff] at hψ ⊢
  exact ⟨neg_ne_zero.mpr hψ.1, by rw [charSum_neg_char, hψ.2]; simp⟩

/-- `Finset.dualPDSNeg` is negation-closed in `AddChar G ℂ`. -/
theorem isNegClosed_dualPDSNeg (D : Finset G) (k l m : ℕ) :
    (dualPDSNeg D k l m).IsNegClosed := by
  intro ψ hψ
  rw [mem_dualPDSNeg_iff] at hψ ⊢
  exact ⟨neg_ne_zero.mpr hψ.1, by rw [charSum_neg_char, hψ.2]; simp⟩

/-- Whenever `0 < pdsDiscriminant k l m`, `dualPDSPos D k l m` and `dualPDSNeg D k l m` are
disjoint. -/
theorem disjoint_dualPDSPos_dualPDSNeg (D : Finset G) {k l m : ℕ}
    (hΔ : 0 < pdsDiscriminant k l m) :
    Disjoint (dualPDSPos D k l m) (dualPDSNeg D k l m) := by
  rw [disjoint_left]
  intro ψ hpos hneg
  rw [mem_dualPDSPos_iff] at hpos; rw [mem_dualPDSNeg_iff] at hneg
  have heq : (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ) = 0 := by
    linear_combination hpos.2.symm.trans hneg.2
  have hrpos : 0 < Real.sqrt (pdsDiscriminant k l m : ℝ) :=
    Real.sqrt_pos.mpr (Int.cast_pos.mpr hΔ)
  linarith [Complex.ofReal_eq_zero.mp heq]

variable [DecidableEq G]

/-- For a regular `(v, k, l, m)`-PDS with `0 < k < v - 1`, `dualPDSPos D k l m` and
`dualPDSNeg D k l m` are disjoint. -/
theorem IsRegularPDS.disjoint_dualPDSPos_dualPDSNeg {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) (hkv : k < v - 1) :
    Disjoint (dualPDSPos D k l m) (dualPDSNeg D k l m) :=
  Finset.disjoint_dualPDSPos_dualPDSNeg D (hD.pdsDiscriminant_pos hk hkv)

/-- For a regular `(v, k, l, m)`-PDS with `0 < k`, `dualPDSPos D k l m` and
`dualPDSNeg D k l m` cover `Finset.univ.erase 0`. -/
theorem IsRegularPDS.dualPDSPos_union_dualPDSNeg {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) :
    dualPDSPos D k l m ∪ dualPDSNeg D k l m = Finset.univ.erase 0 := by
  ext ψ
  simp only [mem_union, mem_dualPDSPos_iff, mem_dualPDSNeg_iff, mem_erase, mem_univ, and_true]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hψ ↦ ?_⟩
  rcases hD.charSum_eq_real_sqrt hk hψ with h | h <;> [left; right] <;> exact ⟨hψ, h⟩

/-- For a regular `(v, k, l, m)`-PDS with `0 < k < v - 1`, the dual eigenset cardinalities sum
to `v - 1`. -/
theorem IsRegularPDS.card_dualPDSPos_add_card_dualPDSNeg {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) (hkv : k < v - 1) :
    #(dualPDSPos D k l m) + #(dualPDSNeg D k l m) = v - 1 := by
  rw [← card_union_of_disjoint (hD.disjoint_dualPDSPos_dualPDSNeg hk hkv),
    hD.dualPDSPos_union_dualPDSNeg hk, card_erase_of_mem (mem_univ (0 : AddChar G ℂ)),
    card_univ, AddChar.card_eq, hD.1.1]

end DualPDSDefs

section SignedDualityEngine

variable {G : Type*} [AddCommGroup G] [Fintype G]

private noncomputable def dualPDSSigned (D : Finset G) (β s : ℝ) : Finset (AddChar G ℂ) :=
  Finset.univ.filter fun ψ : AddChar G ℂ ↦ ψ ≠ 0 ∧ ψ.charSum D = ((β : ℂ) + (s : ℂ)) / 2

private lemma dualPDSPos_eq_signed (D : Finset G) (k l m : ℕ) :
    dualPDSPos D k l m =
      dualPDSSigned D ((l : ℝ) - m) (Real.sqrt (pdsDiscriminant k l m : ℝ)) := by
  ext ψ; simp [dualPDSSigned]

private lemma dualPDSNeg_eq_signed (D : Finset G) (k l m : ℕ) :
    dualPDSNeg D k l m =
      dualPDSSigned D ((l : ℝ) - m) (-Real.sqrt (pdsDiscriminant k l m : ℝ)) := by
  ext ψ; simp [dualPDSSigned, ← sub_eq_add_neg]

@[simp]
private lemma mem_dualPDSSigned_iff {D : Finset G} {β s : ℝ} {ψ : AddChar G ℂ} :
    ψ ∈ dualPDSSigned D β s ↔ ψ ≠ 0 ∧ ψ.charSum D = ((β : ℂ) + (s : ℂ)) / 2 := by
  simp [dualPDSSigned]

private lemma isNegClosed_dualPDSSigned (D : Finset G) (β s : ℝ) :
    (dualPDSSigned D β s).IsNegClosed := fun ψ hψ ↦ by
  rw [mem_dualPDSSigned_iff] at hψ ⊢
  exact ⟨neg_ne_zero.mpr hψ.1, by rw [charSum_neg_char, hψ.2]; simp⟩

private lemma zero_notMem_dualPDSSigned (D : Finset G) (β s : ℝ) :
    (0 : AddChar G ℂ) ∉ dualPDSSigned D β s := by simp

private lemma disjoint_dualPDSSigned (D : Finset G) (β : ℝ) {s : ℝ} (hs : s ≠ 0) :
    Disjoint (dualPDSSigned D β s) (dualPDSSigned D β (-s)) := by
  rw [disjoint_left]
  intro ψ h1 h2
  rw [mem_dualPDSSigned_iff] at h1 h2
  have heq : (s : ℂ) = 0 := by
    have := h1.2.symm.trans h2.2; push_cast at this; linear_combination this
  exact hs (Complex.ofReal_eq_zero.mp heq)

private lemma sum_univ_charSum_eq_zero {H : Type*} [AddCommGroup H] [Finite H] {D : Finset H}
    (h0 : (0 : H) ∉ D) : ∑ ψ : AddChar H ℂ, ψ.charSum D = 0 := by
  simp_rw [AddChar.charSum_def]; rw [sum_comm]
  exact sum_eq_zero fun d hd ↦ AddChar.sum_apply_eq_zero_iff_ne_zero.mpr fun h ↦ h0 (h ▸ hd)

private lemma sum_conj_eq_of_isNegClosed {H : Type*} [AddCommGroup H] [Finite H]
    {S : Finset (AddChar H ℂ)} (hS : S.IsNegClosed) (x : H) :
    ∑ ψ ∈ S, star (ψ x) = ∑ ψ ∈ S, ψ x :=
  sum_bij (fun ψ _ ↦ -ψ) (fun ψ hψ ↦ hS hψ) (fun _ _ _ _ h ↦ neg_injective h)
    (fun ψ hψ ↦ ⟨-ψ, hS hψ, neg_neg ψ⟩) fun ψ _ ↦ by
      rw [AddChar.neg_apply, ψ.map_neg_eq_conj, Complex.star_def]

variable [DecidableEq G]

private lemma union_dualPDSSigned {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularPDS v k l m)
    {s : ℝ} (hs : s ^ 2 = (pdsDiscriminant k l m : ℝ)) :
    dualPDSSigned D ((l : ℝ) - m) s ∪ dualPDSSigned D ((l : ℝ) - m) (-s) =
      Finset.univ.erase 0 := by
  ext ψ
  simp only [mem_union, mem_dualPDSSigned_iff, mem_erase, mem_univ, and_true]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hψ ↦ ?_⟩
  have hsqC : (s : ℂ) ^ 2 = (pdsDiscriminant k l m : ℂ) := by exact_mod_cast hs
  rcases charSum_eq_branches_of_sq (hD.two_mul_charSum_sub_sq_eq hψ) hsqC with h1 | h2
  · left; exact ⟨hψ, by push_cast; exact h1⟩
  · right; exact ⟨hψ, by push_cast; rw [← sub_eq_add_neg]; exact h2⟩

private lemma card_dualPDSSigned_eq {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularPDS v k l m)
    {s : ℝ} (hs : s ^ 2 = (pdsDiscriminant k l m : ℝ)) (hsne : s ≠ 0) :
    (#(dualPDSSigned D ((l : ℝ) - m) s) : ℝ) =
      ((s - ((l : ℝ) - m)) * ((v : ℝ) - 1) - 2 * k) / (2 * s) := by
  set S₁ := dualPDSSigned D ((l : ℝ) - m) s
  set S₂ := dualPDSSigned D ((l : ℝ) - m) (-s)
  have hdisj := disjoint_dualPDSSigned D ((l : ℝ) - m) hsne
  have hunion := union_dualPDSSigned hD hs
  have hcards : (#S₁ : ℝ) + (#S₂ : ℝ) = (v : ℝ) - 1 := by
    have hnat : #S₁ + #S₂ = v - 1 := by
      rw [← card_union_of_disjoint hdisj, hunion, card_erase_of_mem (mem_univ (0 : AddChar G ℂ)),
        card_univ, AddChar.card_eq, hD.1.1]
    have hv1 : 1 ≤ v := hD.1.1 ▸ Fintype.card_pos
    exact_mod_cast (by omega : (#S₁ : ℤ) + #S₂ = (v : ℤ) - 1)
  have hsplit : ∑ ψ : AddChar G ℂ, ψ.charSum D =
      (k : ℂ) + (#S₁ : ℂ) * (((l : ℂ) - m + (s : ℂ)) / 2) +
        (#S₂ : ℂ) * (((l : ℂ) - m - (s : ℂ)) / 2) := by
    rw [← add_sum_erase (univ : Finset (AddChar G ℂ)) (fun ψ ↦ ψ.charSum D) (mem_univ 0),
      AddChar.zero_charSum, hD.1.2.1, ← hunion, sum_union hdisj]
    have h1 : ∑ ψ ∈ S₁, ψ.charSum D = (#S₁ : ℂ) * (((l : ℂ) - m + (s : ℂ)) / 2) := by
      rw [sum_congr rfl fun ψ hψ ↦ by
        have hh := (mem_dualPDSSigned_iff.mp hψ).2; push_cast at hh; exact hh,
        sum_const, nsmul_eq_mul]
    have h2_term : ∀ ψ ∈ S₂, ψ.charSum D = ((l : ℂ) - m - (s : ℂ)) / 2 := fun ψ hψ ↦ by
      have hh := (mem_dualPDSSigned_iff.mp hψ).2; push_cast at hh; rw [← sub_eq_add_neg] at hh
      exact hh
    have h2 : ∑ ψ ∈ S₂, ψ.charSum D = (#S₂ : ℂ) * (((l : ℂ) - m - (s : ℂ)) / 2) := by
      rw [sum_congr rfl h2_term, sum_const, nsmul_eq_mul]
    rw [h1, h2, add_assoc]
  rw [sum_univ_charSum_eq_zero hD.2.1] at hsplit
  have hre : (k : ℝ) + (#S₁ : ℝ) * (((l : ℝ) - m + s) / 2) +
      (#S₂ : ℝ) * (((l : ℝ) - m - s) / 2) = 0 := by
    simpa using (congrArg Complex.re hsplit).symm
  rw [eq_div_iff (mul_ne_zero two_ne_zero hsne)]
  linear_combination 2 * hre - ((l : ℝ) - m - s) * hcards

private lemma card_dualPDSSigned_pos {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularPDS v k l m)
    (hk : 0 < k) (hkv : k < v - 1) {s : ℝ} (hs : s ^ 2 = (pdsDiscriminant k l m : ℝ)) :
    0 < #(dualPDSSigned D ((l : ℝ) - m) s) := by
  by_contra hzero
  have hS0 : dualPDSSigned D ((l : ℝ) - m) s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_not_pos hzero)
  have hunion := union_dualPDSSigned hD hs
  rw [hS0, empty_union] at hunion
  set θ : ℝ := ((l : ℝ) - m - s) / 2
  have hval : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ψ.charSum D = (θ : ℂ) := fun ψ hψ ↦ by
    have hh := (mem_dualPDSSigned_iff.mp (hunion ▸ mem_erase.mpr ⟨hψ, mem_univ ψ⟩)).2
    rw [hh]; dsimp only [θ]; push_cast; ring
  have hv1 : 1 ≤ v := hD.1.1 ▸ Fintype.card_pos
  have hlin : (k : ℝ) + ((v : ℝ) - 1) * θ = 0 := by
    have hsum := sum_univ_charSum_eq_zero hD.2.1
    rw [← add_sum_erase (univ : Finset (AddChar G ℂ)) (fun ψ ↦ ψ.charSum D) (mem_univ 0),
      AddChar.zero_charSum, hD.1.2.1] at hsum
    have hconst : ∑ ψ ∈ (univ : Finset (AddChar G ℂ)).erase 0, ψ.charSum D =
        ((v - 1 : ℕ) : ℂ) * (θ : ℂ) := by
      rw [sum_congr rfl fun ψ hψ ↦ hval ψ (mem_erase.mp hψ).1, sum_const,
        card_erase_of_mem (mem_univ (0 : AddChar G ℂ)), card_univ, AddChar.card_eq, hD.1.1,
        nsmul_eq_mul]
    rw [hconst] at hsum
    have hre := congrArg Complex.re hsum
    simp only [Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    rwa [Nat.cast_sub hv1, Nat.cast_one] at hre
  have hparseval : (k : ℝ) ^ 2 + ((v : ℝ) - 1) * θ ^ 2 = (v : ℝ) * k := by
    have hp := AddChar.sum_norm_charSum_sq D
    rw [hD.1.1, hD.1.2.1, ← add_sum_erase (univ : Finset (AddChar G ℂ))
      (fun ψ ↦ ‖ψ.charSum D‖ ^ 2) (mem_univ 0), AddChar.zero_charSum, hD.1.2.1,
      Complex.norm_natCast] at hp
    have hconst : ∑ ψ ∈ (univ : Finset (AddChar G ℂ)).erase 0, ‖ψ.charSum D‖ ^ 2 =
        ((v - 1 : ℕ) : ℝ) * θ ^ 2 := by
      rw [sum_congr rfl fun ψ hψ ↦ by
          rw [hval ψ (mem_erase.mp hψ).1, Complex.norm_real, Real.norm_eq_abs, sq_abs],
        sum_const, card_erase_of_mem (mem_univ (0 : AddChar G ℂ)), card_univ,
        AddChar.card_eq, hD.1.1, nsmul_eq_mul]
    rwa [hconst, Nat.cast_sub hv1, Nat.cast_one] at hp
  have hth : ((v : ℝ) - 1) * θ = -(k : ℝ) := by linarith
  have hvk : (v : ℝ) * (k : ℝ) ^ 2 = (v : ℝ) * ((v : ℝ) - 1) * k := by
    calc (v : ℝ) * (k : ℝ) ^ 2 = ((v : ℝ) - 1) * (k : ℝ) ^ 2 + (-(k : ℝ)) ^ 2 := by ring
      _ = ((v : ℝ) - 1) * ((k : ℝ) ^ 2 + ((v : ℝ) - 1) * θ ^ 2) := by rw [← hth]; ring
      _ = (v : ℝ) * ((v : ℝ) - 1) * k := by rw [hparseval]; ring
  have heq : (k : ℝ) = (v : ℝ) - 1 :=
    mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr hk.ne'))
      (by linarith : ((v : ℝ) * k) * k = ((v : ℝ) * k) * ((v : ℝ) - 1))
  have hk_lt : (k : ℝ) < (v : ℝ) - 1 := by exact_mod_cast (by omega : (k : ℤ) < (v : ℤ) - 1)
  linarith

private lemma card_dualPDSSigned_pos_and_lt {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) (hkv : k < v - 1) {s : ℝ}
    (hs : s ^ 2 = (pdsDiscriminant k l m : ℝ)) (hsne : s ≠ 0) :
    0 < #(dualPDSSigned D ((l : ℝ) - m) s) ∧ #(dualPDSSigned D ((l : ℝ) - m) s) < v - 1 := by
  have hpos1 := card_dualPDSSigned_pos hD hk hkv hs
  have hpos2 := card_dualPDSSigned_pos hD hk hkv (by rw [neg_sq]; exact hs)
  have hsum : #(dualPDSSigned D ((l : ℝ) - m) s) +
      #(dualPDSSigned D ((l : ℝ) - m) (-s)) = v - 1 := by
    rw [← card_union_of_disjoint (disjoint_dualPDSSigned D ((l : ℝ) - m) hsne),
      union_dualPDSSigned hD hs, card_erase_of_mem (mem_univ (0 : AddChar G ℂ)),
      card_univ, AddChar.card_eq, hD.1.1]
  omega

private lemma sum_dualPDSSigned_apply {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularPDS v k l m)
    {s : ℝ} (hs : s ^ 2 = (pdsDiscriminant k l m : ℝ)) (hsne : s ≠ 0) {x : G} (hx : x ≠ 0) :
    ∑ ψ ∈ dualPDSSigned D ((l : ℝ) - m) s, ψ x =
      if x ∈ D then ((2 * (v : ℂ) - 2 * k + ((l : ℂ) - m) - (s : ℂ)) / (2 * (s : ℂ)))
      else ((-2 * (k : ℂ) + ((l : ℂ) - m) - (s : ℂ)) / (2 * (s : ℂ))) := by
  set S₁ := dualPDSSigned D ((l : ℝ) - m) s
  set S₂ := dualPDSSigned D ((l : ℝ) - m) (-s)
  have hdisj := disjoint_dualPDSSigned D ((l : ℝ) - m) hsne
  have hunion := union_dualPDSSigned hD hs
  set A : ℂ := ∑ ψ ∈ S₁, ψ x
  set B : ℂ := ∑ ψ ∈ S₂, ψ x
  have hsum0 : 1 + A + B = 0 := by
    have h0 := AddChar.sum_apply_eq_zero_iff_ne_zero.mpr hx
    rw [← add_sum_erase (univ : Finset (AddChar G ℂ)) (fun ψ ↦ ψ x) (mem_univ 0),
      AddChar.zero_apply, ← hunion, sum_union hdisj] at h0
    linear_combination h0
  have hAconj : ∑ ψ ∈ S₁, star (ψ x) = A :=
    sum_conj_eq_of_isNegClosed (isNegClosed_dualPDSSigned _ _ _) x
  have hBconj : ∑ ψ ∈ S₂, star (ψ x) = B :=
    sum_conj_eq_of_isNegClosed (isNegClosed_dualPDSSigned _ _ _) x
  have hinv : ∑ ψ : AddChar G ℂ, ψ.charSum D * star (ψ x) = if x ∈ D then (v : ℂ) else 0 := by
    calc ∑ ψ : AddChar G ℂ, ψ.charSum D * star (ψ x)
        = ∑ ψ : AddChar G ℂ, ∑ d ∈ D, ψ (d - x) := sum_congr rfl fun ψ _ ↦ by
            rw [AddChar.charSum_def, sum_mul]
            exact sum_congr rfl fun d _ ↦ by
              rw [sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_neg_eq_conj, Complex.star_def]
      _ = ∑ d ∈ D, ∑ ψ : AddChar G ℂ, ψ (d - x) := sum_comm
      _ = ∑ d ∈ D, (if d = x then (v : ℂ) else 0) := sum_congr rfl fun d _ ↦ by
            simp only [AddChar.sum_apply_eq_ite, sub_eq_zero, hD.1.1]
      _ = if x ∈ D then (v : ℂ) else 0 := sum_ite_eq' D x _
  have hsplit : ∑ ψ : AddChar G ℂ, ψ.charSum D * star (ψ x) =
      (k : ℂ) + (((l : ℂ) - m + (s : ℂ)) / 2) * A + (((l : ℂ) - m - (s : ℂ)) / 2) * B := by
    rw [← add_sum_erase (univ : Finset (AddChar G ℂ)) (fun ψ ↦ ψ.charSum D * star (ψ x))
      (mem_univ 0), AddChar.zero_charSum, hD.1.2.1, AddChar.zero_apply, star_one, mul_one,
      ← hunion, sum_union hdisj]
    have h1 : ∑ ψ ∈ S₁, ψ.charSum D * star (ψ x) = (((l : ℂ) - m + (s : ℂ)) / 2) * A := by
      rw [sum_congr rfl fun ψ hψ ↦ by
        have hh := (mem_dualPDSSigned_iff.mp hψ).2; push_cast at hh; rw [hh], ← mul_sum, hAconj]
    have h2 : ∑ ψ ∈ S₂, ψ.charSum D * star (ψ x) = (((l : ℂ) - m - (s : ℂ)) / 2) * B := by
      rw [sum_congr rfl fun ψ hψ ↦ by
        have hh := (mem_dualPDSSigned_iff.mp hψ).2; push_cast at hh; rw [hh, ← sub_eq_add_neg],
        ← mul_sum, hBconj]
    rw [h1, h2, add_assoc]
  rw [hsplit] at hinv
  have h2sC : (2 : ℂ) * (s : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hsne)
  split_ifs with hxD
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxD h] at hinv
    rw [eq_div_iff h2sC]; linear_combination 2 * hinv - ((l : ℂ) - m - (s : ℂ)) * hsum0
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxD] at hinv
    rw [eq_div_iff h2sC]; linear_combination 2 * hinv - ((l : ℂ) - m - (s : ℂ)) * hsum0

private lemma dual_fourier_inversion {H : Type*} [AddCommGroup H] [Fintype H]
    (S : Finset (AddChar H ℂ)) (hS : S.IsNegClosed) (φ : AddChar H ℂ) :
    (Fintype.card H : ℂ) * (addDiffCount S S φ : ℂ) =
      ∑ x : H, (∑ ψ ∈ S, ψ x) ^ 2 * φ (-x) := by
  classical
  have hneg_sum : ∀ x : H, ∑ χ ∈ S, χ (-x) = ∑ χ ∈ S, χ x := fun x ↦
    sum_bij (fun χ _ ↦ -χ) (fun χ hχ ↦ hS hχ)
      (fun _ _ _ _ h ↦ neg_injective h) (fun χ hχ ↦ ⟨-χ, hS hχ, neg_neg χ⟩) fun _ _ ↦ rfl
  symm
  calc ∑ x : H, (∑ ψ ∈ S, ψ x) ^ 2 * φ (-x)
      = ∑ x : H, (∑ ψ ∈ S, ψ x) * (∑ χ ∈ S, χ (-x)) * φ (-x) :=
          sum_congr rfl fun x _ ↦ by rw [sq, hneg_sum x]
    _ = ∑ x : H, ∑ p ∈ S ×ˢ S, (p.1 - p.2 - φ) x := sum_congr rfl fun x _ ↦ by
          rw [sum_mul_sum]; simp_rw [sum_mul]; rw [← sum_product']
          exact sum_congr rfl fun p _ ↦ by rw [AddChar.sub_apply, AddChar.sub_apply]
    _ = ∑ p ∈ S ×ˢ S, ∑ x : H, (p.1 - p.2 - φ) x := sum_comm
    _ = ∑ p ∈ S ×ˢ S, if p.1 - p.2 - φ = 0 then (Fintype.card H : ℂ) else 0 :=
          sum_congr rfl fun p _ ↦ AddChar.sum_eq_ite (p.1 - p.2 - φ)
    _ = (Fintype.card H : ℂ) * (addDiffCount S S φ : ℂ) := by
          simp_rw [sub_eq_zero]
          rw [sum_ite, sum_const, nsmul_eq_mul, sum_const_zero, add_zero,
            addDiffCount_eq_card_filter_sub, mul_comm]

private lemma dual_regular_pds_of_signed {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) (hkv : k < v - 1) {s : ℝ}
    (hs : s ^ 2 = (pdsDiscriminant k l m : ℝ)) (hsne : s ≠ 0) :
    ∃ k' l' m' : ℕ, (dualPDSSigned D ((l : ℝ) - m) s).IsRegularPDS v k' l' m' ∧
      0 < k' ∧ k' < v - 1 ∧
      let β : ℝ := (l : ℝ) - m
      let β' : ℝ := (l' : ℝ) - m'
      β' = ((v : ℝ) - 2 * k + β - s) / s ∧
      (k' : ℝ) = ((s - β) * ((v : ℝ) - 1) - 2 * k) / (2 * s) ∧
      (m' : ℝ) = (4 * k' - (v : ℝ) ^ 2 / (pdsDiscriminant k l m : ℝ) + β' ^ 2) / 4 ∧
      (l' : ℝ) = β' + m' := by
  set S := dualPDSSigned D ((l : ℝ) - m) s
  set S_opp := dualPDSSigned D ((l : ℝ) - m) (-s)
  have hS_neg := isNegClosed_dualPDSSigned D ((l : ℝ) - m) s
  have hS_zero := zero_notMem_dualPDSSigned D ((l : ℝ) - m) s
  have hS_card := card_dualPDSSigned_pos_and_lt hD hk hkv hs hsne
  have hS_opp_pos : 0 < #S_opp := card_dualPDSSigned_pos hD hk hkv (by rw [neg_sq]; exact hs)
  obtain ⟨φ₁, hφ₁⟩ := card_pos.mp hS_card.1
  obtain ⟨φ₂, hφ₂⟩ := card_pos.mp hS_opp_pos
  let k' : ℕ := #S; let l' : ℕ := addDiffCount S S φ₁; let m' : ℕ := addDiffCount S S φ₂
  let β : ℝ := (l : ℝ) - m; let a₀ : ℝ := (k' : ℝ)
  let a_in : ℝ := (2 * (v : ℝ) - 2 * k + β - s) / (2 * s)
  let a_out : ℝ := (-2 * (k : ℝ) + β - s) / (2 * s)
  have hdiff_eval : ∀ φ : AddChar G ℂ, φ ≠ 0 →
      (v : ℝ) * (addDiffCount S S φ : ℝ) =
        (a₀ ^ 2 - a_out ^ 2) + (a_in ^ 2 - a_out ^ 2) * (φ.charSum D).re := by
    intro φ hφ
    have hinv := dual_fourier_inversion S hS_neg φ; rw [hD.1.1] at hinv
    have hsub : D ⊆ (univ : Finset G).erase 0 :=
      fun x hx ↦ mem_erase.mpr ⟨fun h ↦ hD.2.1 (h ▸ hx), mem_univ x⟩
    have hneg_φ : ∑ x ∈ D, φ (-x) = φ.charSum D := by
      rw [AddChar.charSum_def]
      exact sum_bij (fun x _ ↦ -x) (fun x hx ↦ hD.2.2 hx) (fun _ _ _ _ h ↦ neg_injective h)
        (fun x hx ↦ ⟨-x, hD.2.2 hx, neg_neg x⟩) fun _ _ ↦ rfl
    have hcomp : ∑ x ∈ (univ : Finset G).erase 0 \ D, φ (-x) = -1 - φ.charSum D := by
      have htot : ∑ x : G, φ (-x) = 0 := by
        simpa [AddChar.neg_apply] using AddChar.sum_eq_zero_iff_ne_zero.mpr (neg_ne_zero.mpr hφ)
      rw [← add_sum_erase (univ : Finset G) (fun x ↦ φ (-x)) (mem_univ 0), neg_zero,
        φ.map_zero_eq_one, ← sum_sdiff hsub (f := fun x ↦ φ (-x)), hneg_φ] at htot
      linear_combination htot
    have hsplit : ∑ x : G, (∑ ψ ∈ S, ψ x) ^ 2 * φ (-x) =
        (a₀ : ℂ) ^ 2 + (a_in : ℂ) ^ 2 * φ.charSum D + (a_out : ℂ) ^ 2 * (-1 - φ.charSum D) := by
      rw [← add_sum_erase (univ : Finset G) (fun x ↦ (∑ ψ ∈ S, ψ x) ^ 2 * φ (-x)) (mem_univ 0),
        show (∑ ψ ∈ S, ψ 0) ^ 2 * φ (-0) = (a₀ : ℂ) ^ 2 by simp [a₀, k'],
        ← sum_sdiff hsub (f := fun x ↦ (∑ ψ ∈ S, ψ x) ^ 2 * φ (-x))]
      have hDsum : ∑ x ∈ D, (∑ ψ ∈ S, ψ x) ^ 2 * φ (-x) = (a_in : ℂ) ^ 2 * φ.charSum D := by
        rw [← hneg_φ, mul_sum]
        exact sum_congr rfl fun x hx ↦ by
          have hsx := sum_dualPDSSigned_apply hD hs hsne (mem_erase.mp (hsub hx)).1
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h] at hsx
          rw [show (∑ ψ ∈ S, ψ x) = (a_in : ℂ) by rw [hsx]; simp only [a_in, β]; push_cast; ring]
      have hCsum : ∑ x ∈ (univ : Finset G).erase 0 \ D, (∑ ψ ∈ S, ψ x) ^ 2 * φ (-x) =
          (a_out : ℂ) ^ 2 * (-1 - φ.charSum D) := by
        rw [← hcomp, mul_sum]
        exact sum_congr rfl fun x hx ↦ by
          rw [mem_sdiff, mem_erase] at hx
          have hsx := sum_dualPDSSigned_apply hD hs hsne hx.1.1
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.2] at hsx
          rw [show (∑ ψ ∈ S, ψ x) = (a_out : ℂ) by
            rw [hsx]; simp only [a_out, β]; push_cast; ring]
      rw [hDsum, hCsum]; ring
    rw [hsplit] at hinv
    have hre := congrArg Complex.re hinv
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, Complex.neg_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, sq] at hre
    linarith
  have ha₀ : a₀ = ((s - β) * ((v : ℝ) - 1) - 2 * k) / (2 * s) := card_dualPDSSigned_eq hD hs hsne
  have hL_val : ∀ φ ∈ S, (v : ℝ) * (addDiffCount S S φ : ℝ) =
      (a₀ ^ 2 - a_out ^ 2) + (a_in ^ 2 - a_out ^ 2) * ((β + s) / 2) := fun φ hφ ↦ by
    have hmem := mem_dualPDSSigned_iff.mp hφ
    rw [hdiff_eval φ hmem.1, show (φ.charSum D).re = (β + s) / 2 by
      simpa [β] using congrArg Complex.re hmem.2]
  have hM_val : ∀ φ : AddChar G ℂ, φ ≠ 0 → φ ∉ S → (v : ℝ) * (addDiffCount S S φ : ℝ) =
      (a₀ ^ 2 - a_out ^ 2) + (a_in ^ 2 - a_out ^ 2) * ((β - s) / 2) := fun φ hφ hnot ↦ by
    have hmem : φ ∈ S_opp := ((mem_union.mp ((union_dualPDSSigned hD hs).symm ▸
      mem_erase.mpr ⟨hφ, mem_univ φ⟩))).resolve_left hnot
    rw [hdiff_eval φ hφ, show (φ.charSum D).re = (β - s) / 2 by
      simpa [β, sub_eq_add_neg] using congrArg Complex.re (mem_dualPDSSigned_iff.mp hmem).2]
  have hvne : (v : ℝ) ≠ 0 := (by exact_mod_cast (by omega : 0 < v) : (0 : ℝ) < v).ne'
  have hl'_eq := hL_val φ₁ hφ₁
  have hm'_eq := hM_val φ₂ (mem_dualPDSSigned_iff.mp hφ₂).1
    (disjoint_right.mp (disjoint_dualPDSSigned D ((l : ℝ) - m) hsne) hφ₂)
  have hS_pds : S.IsRegularPDS v k' l' m' := by
    refine ⟨⟨by rw [AddChar.card_eq, hD.1.1], rfl, fun φ hφ ↦ ⟨fun hmem ↦ ?_, fun hnot ↦ ?_⟩⟩,
      hS_zero, hS_neg⟩
    · exact Nat.cast_injective (mul_left_cancel₀ hvne ((hL_val φ hmem).trans hl'_eq.symm))
    · exact Nat.cast_injective (mul_left_cancel₀ hvne ((hM_val φ hφ hnot).trans hm'_eq.symm))
  have hβ' : ((l' : ℝ) - m') = ((v : ℝ) - 2 * k + β - s) / s := by
    have hdiff : (v : ℝ) * ((l' : ℝ) - m') = (a_in ^ 2 - a_out ^ 2) * s := by
      linear_combination hl'_eq - hm'_eq
    have hain_out : a_in ^ 2 - a_out ^ 2 = (v : ℝ) * ((v : ℝ) - 2 * k + β - s) / s ^ 2 := by
      dsimp only [a_in, a_out]; field_simp; ring
    rw [hain_out] at hdiff
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hsne
    exact mul_left_cancel₀ (mul_ne_zero hvne hsne) (by field_simp at hdiff ⊢; linarith)
  have hcntR : 4 * (k : ℝ) * ((v : ℝ) + β - k) = (s ^ 2 - β ^ 2) * ((v : ℝ) - 1) := by
    have hnatR := congrArg (Nat.cast (R := ℝ)) hD.counting_add_eq
    push_cast [Nat.cast_sub hk, Nat.cast_sub (by omega : 1 ≤ v)] at hnatR
    have hdisc : s ^ 2 = ((l : ℝ) - m) ^ 2 + 4 * ((k : ℝ) - m) := by
      rw [hs, pdsDiscriminant_def]; push_cast; ring
    dsimp only [β]
    linear_combination -4 * hnatR - ((v : ℝ) - 1) * hdisc
  have hm'_formula : (m' : ℝ) =
      (4 * a₀ - (v : ℝ) ^ 2 / (pdsDiscriminant k l m : ℝ) + ((l' : ℝ) - m') ^ 2) / 4 := by
    rw [show (pdsDiscriminant k l m : ℝ) = s ^ 2 from hs.symm, hβ']
    have hlhs_clear : 4 * s ^ 2 * (v : ℝ) * (m' : ℝ) = (s - β) * (s - β - 2) * (v : ℝ) ^ 2 := by
      have hm'_scaled : 4 * s ^ 2 * (v : ℝ) * (m' : ℝ) = 4 * s ^ 2 * (a₀ ^ 2 - a_out ^ 2) +
          4 * s ^ 2 * (a_in ^ 2 - a_out ^ 2) * ((β - s) / 2) := by
        linear_combination 4 * s ^ 2 * hm'_eq
      rw [hm'_scaled]; dsimp only [a₀, a_in, a_out, β] at ha₀ ⊢; rw [ha₀]; field_simp; ring
    have hrhs_clear : 4 * s ^ 2 *
        ((4 * a₀ - (v : ℝ) ^ 2 / s ^ 2 + (((v : ℝ) - 2 * k + β - s) / s) ^ 2) / 4) =
        (s - β) * (s - β - 2) * (v : ℝ) := by
      have h4 : 4 * s ^ 2 *
          ((4 * a₀ - (v : ℝ) ^ 2 / s ^ 2 + (((v : ℝ) - 2 * k + β - s) / s) ^ 2) / 4) =
          2 * s * ((s - β) * ((v : ℝ) - 1) - 2 * k) - (v : ℝ) ^ 2 +
            ((v : ℝ) - 2 * k + β - s) ^ 2 := by
        rw [ha₀]; field_simp [hsne]; ring
      rw [h4]; dsimp only [β] at hcntR ⊢; linear_combination -hcntR
    have h4ne : (4 : ℝ) ≠ 0 := by norm_num
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h4ne (pow_ne_zero 2 hsne)) hvne) ?_
    calc 4 * s ^ 2 * (v : ℝ) * (m' : ℝ) = (v : ℝ) * ((s - β) * (s - β - 2) * (v : ℝ)) := by
          rw [hlhs_clear]; ring
      _ = 4 * s ^ 2 * (v : ℝ) *
            ((4 * a₀ - (v : ℝ) ^ 2 / s ^ 2 + (((v : ℝ) - 2 * k + β - s) / s) ^ 2) / 4) := by
          rw [← hrhs_clear]; ring
  exact ⟨k', l', m', hS_pds, hS_card.1, hS_card.2, hβ', ha₀, hm'_formula, by linarith⟩

end SignedDualityEngine

section DualPDSAPI

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Cardinality formula for `Finset.dualPDSPos` when `D.IsRegularPDS v k l m` and
`0 < k < v - 1`. -/
theorem IsRegularPDS.card_dualPDSPos_eq {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) (hkv : k < v - 1) :
    (#(dualPDSPos D k l m) : ℝ) =
      ((Real.sqrt (pdsDiscriminant k l m : ℝ) - ((l : ℝ) - m)) * ((v : ℝ) - 1) - 2 * k) /
        (2 * Real.sqrt (pdsDiscriminant k l m : ℝ)) := by
  have hΔ : (0 : ℝ) < (pdsDiscriminant k l m : ℝ) :=
    Int.cast_pos.mpr (hD.pdsDiscriminant_pos hk hkv)
  rw [dualPDSPos_eq_signed]
  exact card_dualPDSSigned_eq hD (Real.sq_sqrt hΔ.le) (Real.sqrt_pos.mpr hΔ).ne'

/-- Cardinality formula for `Finset.dualPDSNeg` when `D.IsRegularPDS v k l m` and
`0 < k < v - 1`. -/
theorem IsRegularPDS.card_dualPDSNeg_eq {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) (hkv : k < v - 1) :
    (#(dualPDSNeg D k l m) : ℝ) =
      ((Real.sqrt (pdsDiscriminant k l m : ℝ) + ((l : ℝ) - m)) * ((v : ℝ) - 1) + 2 * k) /
        (2 * Real.sqrt (pdsDiscriminant k l m : ℝ)) := by
  have hΔ : (0 : ℝ) < (pdsDiscriminant k l m : ℝ) :=
    Int.cast_pos.mpr (hD.pdsDiscriminant_pos hk hkv)
  have hsq : (-Real.sqrt (pdsDiscriminant k l m : ℝ)) ^ 2 = (pdsDiscriminant k l m : ℝ) := by
    rw [neg_sq]; exact Real.sq_sqrt hΔ.le
  rw [dualPDSNeg_eq_signed, card_dualPDSSigned_eq hD hsq
    (neg_ne_zero.mpr (Real.sqrt_pos.mpr hΔ).ne')]
  field_simp; ring

/-- Non-degeneracy bounds `0 < #(dualPDSPos D k l m) < v - 1` when `0 < k < v - 1`. -/
theorem IsRegularPDS.card_dualPDSPos_pos_and_lt {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) (hkv : k < v - 1) :
    0 < #(dualPDSPos D k l m) ∧ #(dualPDSPos D k l m) < v - 1 := by
  have hΔ : (0 : ℝ) < (pdsDiscriminant k l m : ℝ) :=
    Int.cast_pos.mpr (hD.pdsDiscriminant_pos hk hkv)
  rw [dualPDSPos_eq_signed]
  exact card_dualPDSSigned_pos_and_lt hD hk hkv (Real.sq_sqrt hΔ.le) (Real.sqrt_pos.mpr hΔ).ne'

/-- Non-degeneracy bounds `0 < #(dualPDSNeg D k l m) < v - 1` when `0 < k < v - 1`. -/
theorem IsRegularPDS.card_dualPDSNeg_pos_and_lt {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) (hkv : k < v - 1) :
    0 < #(dualPDSNeg D k l m) ∧ #(dualPDSNeg D k l m) < v - 1 := by
  have hΔ : (0 : ℝ) < (pdsDiscriminant k l m : ℝ) :=
    Int.cast_pos.mpr (hD.pdsDiscriminant_pos hk hkv)
  rw [dualPDSNeg_eq_signed]
  exact card_dualPDSSigned_pos_and_lt hD hk hkv (by rw [neg_sq]; exact Real.sq_sqrt hΔ.le)
    (neg_ne_zero.mpr (Real.sqrt_pos.mpr hΔ).ne')

/-- Exact character sum of `dualPDSPos D k l m` at any nonzero `x : G`. -/
theorem IsRegularPDS.sum_dualPDSPos_apply {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) (hkv : k < v - 1) {x : G} (hx : x ≠ 0) :
    ∑ ψ ∈ dualPDSPos D k l m, ψ x =
      if x ∈ D then
        (2 * (v : ℂ) - 2 * k + ((l : ℂ) - m) - (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) /
          (2 * (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ))
      else
        (-2 * (k : ℂ) + ((l : ℂ) - m) - (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) /
          (2 * (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) := by
  have hΔ : (0 : ℝ) < (pdsDiscriminant k l m : ℝ) :=
    Int.cast_pos.mpr (hD.pdsDiscriminant_pos hk hkv)
  rw [dualPDSPos_eq_signed]
  exact sum_dualPDSSigned_apply hD (Real.sq_sqrt hΔ.le) (Real.sqrt_pos.mpr hΔ).ne' hx

/-- Exact character sum of `dualPDSNeg D k l m` at any nonzero `x : G`. -/
theorem IsRegularPDS.sum_dualPDSNeg_apply {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) (hkv : k < v - 1) {x : G} (hx : x ≠ 0) :
    ∑ ψ ∈ dualPDSNeg D k l m, ψ x =
      if x ∈ D then
        (-2 * (v : ℂ) + 2 * k - ((l : ℂ) - m) - (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) /
          (2 * (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ))
      else
        (2 * (k : ℂ) - ((l : ℂ) - m) - (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) /
          (2 * (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) := by
  have hΔ : (0 : ℝ) < (pdsDiscriminant k l m : ℝ) :=
    Int.cast_pos.mpr (hD.pdsDiscriminant_pos hk hkv)
  have hrC : (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hΔ).ne'
  rw [dualPDSNeg_eq_signed, sum_dualPDSSigned_apply hD (by rw [neg_sq]; exact Real.sq_sqrt hΔ.le)
    (neg_ne_zero.mpr (Real.sqrt_pos.mpr hΔ).ne') hx]
  split_ifs <;> · push_cast; field_simp; ring

/-- **Delsarte's Dual PDS Theorem (positive eigenset)**: for a regular `(v, k, l, m)`-PDS
`D ⊆ G` with `0 < k < v - 1`, `dualPDSPos D k l m` is a regular `(v, k*, l*, m*)`-PDS in
`AddChar G ℂ` satisfying Delsarte's parameter equations. -/
theorem IsRegularPDS.exists_isRegularPDS_dualPDSPos {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) (hkv : k < v - 1) :
    ∃ k' l' m' : ℕ, (dualPDSPos D k l m).IsRegularPDS v k' l' m' ∧ 0 < k' ∧ k' < v - 1 ∧
      let β : ℝ := (l : ℝ) - m; let r : ℝ := Real.sqrt (pdsDiscriminant k l m : ℝ)
      let β' : ℝ := (l' : ℝ) - m'
      β' = ((v : ℝ) - 2 * k + β - r) / r ∧
      (k' : ℝ) = ((r - β) * ((v : ℝ) - 1) - 2 * k) / (2 * r) ∧
      (m' : ℝ) = (4 * k' - (v : ℝ) ^ 2 / (pdsDiscriminant k l m : ℝ) + β' ^ 2) / 4 ∧
      (l' : ℝ) = β' + m' := by
  have hΔ : (0 : ℝ) < (pdsDiscriminant k l m : ℝ) :=
    Int.cast_pos.mpr (hD.pdsDiscriminant_pos hk hkv)
  rw [dualPDSPos_eq_signed]
  exact dual_regular_pds_of_signed hD hk hkv (Real.sq_sqrt hΔ.le) (Real.sqrt_pos.mpr hΔ).ne'

/-- **Delsarte's Dual PDS Theorem (negative eigenset)**: for a regular `(v, k, l, m)`-PDS
`D ⊆ G` with `0 < k < v - 1`, `dualPDSNeg D k l m` is a regular `(v, k*_, l*_, m*_)`-PDS in
`AddChar G ℂ` satisfying Delsarte's parameter equations. -/
theorem IsRegularPDS.exists_isRegularPDS_dualPDSNeg {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) (hkv : k < v - 1) :
    ∃ k' l' m' : ℕ, (dualPDSNeg D k l m).IsRegularPDS v k' l' m' ∧ 0 < k' ∧ k' < v - 1 ∧
      let β : ℝ := (l : ℝ) - m; let r : ℝ := Real.sqrt (pdsDiscriminant k l m : ℝ)
      let β' : ℝ := (l' : ℝ) - m'
      β' = (-(v : ℝ) + 2 * k - β - r) / r ∧
      (k' : ℝ) = ((r + β) * ((v : ℝ) - 1) + 2 * k) / (2 * r) ∧
      (m' : ℝ) = (4 * k' - (v : ℝ) ^ 2 / (pdsDiscriminant k l m : ℝ) + β' ^ 2) / 4 ∧
      (l' : ℝ) = β' + m' := by
  have hΔ : (0 : ℝ) < (pdsDiscriminant k l m : ℝ) :=
    Int.cast_pos.mpr (hD.pdsDiscriminant_pos hk hkv)
  have hr : Real.sqrt (pdsDiscriminant k l m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  obtain ⟨k', l', m', hpds, hk', hk'lt, hβ', hk'eq, hm'eq, hl'eq⟩ := dual_regular_pds_of_signed hD
    hk hkv (by rw [neg_sq]; exact Real.sq_sqrt hΔ.le) (neg_ne_zero.mpr hr)
  rw [← dualPDSNeg_eq_signed] at hpds
  refine ⟨k', l', m', hpds, hk', hk'lt, ?_, ?_, hm'eq, hl'eq⟩
  · change ((l' : ℝ) - m') = _ at hβ' ⊢; rw [hβ']; field_simp; ring
  · change (k' : ℝ) = _ at hk'eq ⊢; rw [hk'eq]; field_simp; ring

private lemma isSquare_pdsDiscriminant_of_scaled {v r k' l' m' : ℕ} (hrpos : 0 < r)
    (hscaled : (r : ℤ) ^ 2 * pdsDiscriminant k' l' m' = (v : ℤ) ^ 2) :
    IsSquare (pdsDiscriminant k' l' m') := by
  have hnn : 0 ≤ pdsDiscriminant k' l' m' := by
    by_contra hlt
    have : (r : ℤ) ^ 2 * pdsDiscriminant k' l' m' < 0 :=
      mul_neg_of_pos_of_neg (pow_pos (Int.natCast_pos.mpr hrpos) 2) (by omega)
    linarith [sq_nonneg (v : ℤ)]
  lift pdsDiscriminant k' l' m' to ℕ using hnn with d hd
  have hdvd : r ^ 2 ∣ v ^ 2 := ⟨d, by exact_mod_cast hscaled.symm⟩
  rcases (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hdvd with ⟨q, hq⟩
  have hsq : (r : ℤ) ^ 2 * (d : ℤ) = (r : ℤ) ^ 2 * ((q : ℤ) * (q : ℤ)) := by
    rw [hscaled, show (v : ℤ) = (r : ℤ) * (q : ℤ) by exact_mod_cast hq]; ring
  exact ⟨(q : ℤ), mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hrpos.ne')) hsq⟩

private lemma isTypeIIPDS_dualPDSSigned_of_eq {v k l m k' l' m' : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) (hkv : k < v - 1)
    {s : ℤ} (hsne : s ≠ 0) (hs : s ^ 2 = pdsDiscriminant k l m)
    (hk' : 2 * s * k' = (s - ((l : ℤ) - m)) * ((v : ℤ) - 1) - 2 * k)
    (hlm' : s * ((l' : ℤ) - m') = (v : ℤ) - 2 * k + ((l : ℤ) - m) - s)
    (hm' : 4 * s ^ 2 * m' =
      4 * s ^ 2 * k' - (v : ℤ) ^ 2 + ((v : ℤ) - 2 * k + ((l : ℤ) - m) - s) ^ 2) :
    (dualPDSSigned D ((l : ℝ) - m) (s : ℝ)).IsTypeIIPDS v k' l' m' := by
  have hsR : (s : ℝ) ^ 2 = (pdsDiscriminant k l m : ℝ) := by exact_mod_cast hs
  have hsRne : (s : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hsne
  obtain ⟨k₀, l₀, m₀, hpds, -, -, hβ₀, hk₀, hm₀, _⟩ :=
    dual_regular_pds_of_signed hD hk hkv hsR hsRne
  change ((l₀ : ℝ) - m₀) = _ at hβ₀; change (k₀ : ℝ) = _ at hk₀; change (m₀ : ℝ) = _ at hm₀
  have hk'_R : 2 * (s : ℝ) * k' = ((s : ℝ) - ((l : ℝ) - m)) * ((v : ℝ) - 1) - 2 * k := by
    have h := congrArg (Int.cast (R := ℝ)) hk'; push_cast at h; exact h
  have hm'_R : 4 * (s : ℝ) ^ 2 * m' =
      4 * (s : ℝ) ^ 2 * k' - (v : ℝ) ^ 2 + ((v : ℝ) - 2 * k + ((l : ℝ) - m) - s) ^ 2 := by
    have h := congrArg (Int.cast (R := ℝ)) hm'; push_cast at h; exact h
  have hk_eq : k' = k₀ := Nat.cast_injective <| mul_left_cancel₀ (mul_ne_zero two_ne_zero hsRne)
    (hk'_R.trans (by rw [hk₀]; field_simp [hsRne]))
  have hm_eq : m' = m₀ := Nat.cast_injective <|
    mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hsRne))
      (hm'_R.trans (by rw [hm₀, ← hsR, hβ₀, hk_eq]; field_simp [hsRne]))
  have hl_eq : l' = l₀ := by
    have h1 : (l' : ℝ) - m' = ((v : ℝ) - 2 * k + ((l : ℝ) - m) - s) / s :=
      (eq_div_iff hsRne).mpr (by rw [mul_comm]; exact_mod_cast hlm')
    have hmR : (m' : ℝ) = (m₀ : ℝ) := by exact_mod_cast hm_eq
    exact Nat.cast_injective (by linarith : (l' : ℝ) = (l₀ : ℝ))
  have hscaled : (s.natAbs : ℤ) ^ 2 * pdsDiscriminant k' l' m' = (v : ℤ) ^ 2 := by
    rw [show (s.natAbs : ℤ) ^ 2 = s ^ 2 by simp [sq], pdsDiscriminant_def]
    have hsq1 : s ^ 2 * ((l' : ℤ) - m') ^ 2 = ((v : ℤ) - 2 * k + ((l : ℤ) - m) - s) ^ 2 := by
      linear_combination (s * ((l' : ℤ) - m') + ((v : ℤ) - 2 * k + ((l : ℤ) - m) - s)) * hlm'
    linear_combination hsq1 - hm'
  exact ⟨hk_eq ▸ hl_eq ▸ hm_eq ▸ hpds,
    isSquare_pdsDiscriminant_of_scaled (Int.natAbs_pos.mpr hsne) hscaled⟩

/-- **Algebraic Type II Duality (`dualPDSPos`)**: when `r > 0` satisfies `r^2 = Δ(k, l, m)` and
`k', l', m' : ℕ` satisfy the `ℤ`-cleared Delsarte equations, `dualPDSPos D k l m` is a Type II
regular `(v, k', l', m')`-PDS. -/
theorem isTypeIIPDS_dualPDSPos_of_eq {v k l m r k' l' m' : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) (hkv : k < v - 1)
    (hrpos : 0 < r) (hr : (r : ℤ) ^ 2 = pdsDiscriminant k l m)
    (hk' : 2 * (r : ℤ) * k' = ((r : ℤ) - ((l : ℤ) - m)) * ((v : ℤ) - 1) - 2 * k)
    (hlm' : (r : ℤ) * ((l' : ℤ) - m') = (v : ℤ) - 2 * k + ((l : ℤ) - m) - r)
    (hm' : 4 * (r : ℤ) ^ 2 * m' =
      4 * (r : ℤ) ^ 2 * k' - (v : ℤ) ^ 2 + ((v : ℤ) - 2 * k + ((l : ℤ) - m) - r) ^ 2) :
    (dualPDSPos D k l m).IsTypeIIPDS v k' l' m' := by
  have hsqrt : Real.sqrt (pdsDiscriminant k l m : ℝ) = (r : ℝ) := by
    rw [show (pdsDiscriminant k l m : ℝ) = (r : ℝ) ^ 2 by exact_mod_cast hr.symm,
      Real.sqrt_sq (Nat.cast_nonneg r)]
  rw [dualPDSPos_eq_signed, hsqrt]
  exact isTypeIIPDS_dualPDSSigned_of_eq hD hk hkv (Int.natCast_ne_zero.mpr hrpos.ne') hr
    hk' hlm' hm'

/-- **Algebraic Type II Duality (`dualPDSNeg`)**: when `r > 0` satisfies `r^2 = Δ(k, l, m)` and
`k', l', m' : ℕ` satisfy the `ℤ`-cleared Delsarte equations, `dualPDSNeg D k l m` is a Type II
regular `(v, k', l', m')`-PDS. -/
theorem isTypeIIPDS_dualPDSNeg_of_eq {v k l m r k' l' m' : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hk : 0 < k) (hkv : k < v - 1)
    (hrpos : 0 < r) (hr : (r : ℤ) ^ 2 = pdsDiscriminant k l m)
    (hk' : 2 * (r : ℤ) * k' = ((r : ℤ) + ((l : ℤ) - m)) * ((v : ℤ) - 1) + 2 * k)
    (hlm' : (r : ℤ) * ((l' : ℤ) - m') = -(v : ℤ) + 2 * k - ((l : ℤ) - m) - r)
    (hm' : 4 * (r : ℤ) ^ 2 * m' =
      4 * (r : ℤ) ^ 2 * k' - (v : ℤ) ^ 2 + (-(v : ℤ) + 2 * k - ((l : ℤ) - m) - r) ^ 2) :
    (dualPDSNeg D k l m).IsTypeIIPDS v k' l' m' := by
  have hsqrt : Real.sqrt (pdsDiscriminant k l m : ℝ) = (r : ℝ) := by
    rw [show (pdsDiscriminant k l m : ℝ) = (r : ℝ) ^ 2 by exact_mod_cast hr.symm,
      Real.sqrt_sq (Nat.cast_nonneg r)]
  rw [dualPDSNeg_eq_signed, hsqrt, show -(r : ℝ) = ((-(r : ℤ) : ℤ) : ℝ) by push_cast; rfl]
  exact isTypeIIPDS_dualPDSSigned_of_eq hD hk hkv
    (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hrpos.ne')) (by rw [neg_sq]; exact hr)
    (by linarith) (by linarith) (by rw [neg_sq]; linear_combination hm')

private lemma exists_isTypeIIPDS_dualPDSSigned {v k l m : ℕ} {D : Finset G}
    (hD : D.IsTypeIIPDS v k l m) (hk : 0 < k) (hkv : k < v - 1)
    {s : ℝ} (hs : s ^ 2 = (pdsDiscriminant k l m : ℝ)) (hsne : s ≠ 0) :
    ∃ k' l' m' : ℕ, (dualPDSSigned D ((l : ℝ) - m) s).IsTypeIIPDS v k' l' m' := by
  rcases hD.2 with ⟨t, ht⟩
  let r : ℕ := t.natAbs
  have hr_sq : (r : ℤ) ^ 2 = pdsDiscriminant k l m := by
    rw [show (r : ℤ) ^ 2 = t * t by simp [r, sq], ← ht]
  have hrpos : 0 < r := by
    have hΔ := hD.1.pdsDiscriminant_pos hk hkv
    rw [← hr_sq] at hΔ
    exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hΔ
  obtain ⟨k', l', m', hpds, -, -, -, -, hm', _⟩ :=
    dual_regular_pds_of_signed hD.1 hk hkv hs hsne
  change (m' : ℝ) = _ at hm'
  rw [show (pdsDiscriminant k l m : ℝ) = (r : ℝ) ^ 2 by exact_mod_cast hr_sq.symm] at hm'
  have hscaledR : (r : ℝ) ^ 2 * (pdsDiscriminant k' l' m' : ℝ) = (v : ℝ) ^ 2 := by
    rw [pdsDiscriminant_def]; push_cast
    rw [show ((l' : ℝ) - m') ^ 2 + 4 * ((k' : ℝ) - m') = (v : ℝ) ^ 2 / (r : ℝ) ^ 2 by linarith]
    field_simp [Nat.cast_ne_zero.mpr hrpos.ne']
  exact ⟨k', l', m', hpds, isSquare_pdsDiscriminant_of_scaled hrpos (by exact_mod_cast hscaledR)⟩

/-- Every Type II regular PDS `D` with `0 < k < v - 1` has a Type II positive dual PDS. -/
theorem IsTypeIIPDS.exists_isTypeIIPDS_dualPDSPos {v k l m : ℕ} {D : Finset G}
    (hD : D.IsTypeIIPDS v k l m) (hk : 0 < k) (hkv : k < v - 1) :
    ∃ k' l' m' : ℕ, (dualPDSPos D k l m).IsTypeIIPDS v k' l' m' := by
  have hΔ : (0 : ℝ) < (pdsDiscriminant k l m : ℝ) :=
    Int.cast_pos.mpr (hD.1.pdsDiscriminant_pos hk hkv)
  rw [dualPDSPos_eq_signed]
  exact exists_isTypeIIPDS_dualPDSSigned hD hk hkv (Real.sq_sqrt hΔ.le) (Real.sqrt_pos.mpr hΔ).ne'

/-- Every Type II regular PDS `D` with `0 < k < v - 1` has a Type II negative dual PDS. -/
theorem IsTypeIIPDS.exists_isTypeIIPDS_dualPDSNeg {v k l m : ℕ} {D : Finset G}
    (hD : D.IsTypeIIPDS v k l m) (hk : 0 < k) (hkv : k < v - 1) :
    ∃ k' l' m' : ℕ, (dualPDSNeg D k l m).IsTypeIIPDS v k' l' m' := by
  have hΔ : (0 : ℝ) < (pdsDiscriminant k l m : ℝ) :=
    Int.cast_pos.mpr (hD.1.pdsDiscriminant_pos hk hkv)
  rw [dualPDSNeg_eq_signed]
  exact exists_isTypeIIPDS_dualPDSSigned hD hk hkv
    (by rw [neg_sq]; exact Real.sq_sqrt hΔ.le) (neg_ne_zero.mpr (Real.sqrt_pos.mpr hΔ).ne')

/-- Transporting a subset `S ⊆ AddChar (AddChar G ℂ) ℂ` back to `G` along
`AddChar.doubleDualEquiv.symm` preserves and reflects `Finset.IsRegularPDS`. -/
theorem isRegularPDS_map_doubleDualEquiv_symm_iff
    (S : Finset (AddChar (AddChar G ℂ) ℂ)) {v k l m : ℕ} :
    (S.map (AddChar.doubleDualEquiv (α := G)).symm.toEmbedding).IsRegularPDS v k l m ↔
      S.IsRegularPDS v k l m :=
  (AddChar.doubleDualEquiv (α := G)).symm.isRegularPDS_map_iff

/-- Transporting a subset `S ⊆ AddChar (AddChar G ℂ) ℂ` back to `G` along
`AddChar.doubleDualEquiv.symm` preserves and reflects `Finset.IsTypeIIPDS`. -/
theorem isTypeIIPDS_map_doubleDualEquiv_symm_iff
    (S : Finset (AddChar (AddChar G ℂ) ℂ)) {v k l m : ℕ} :
    (S.map (AddChar.doubleDualEquiv (α := G)).symm.toEmbedding).IsTypeIIPDS v k l m ↔
      S.IsTypeIIPDS v k l m :=
  (AddChar.doubleDualEquiv (α := G)).symm.isTypeIIPDS_map_iff

private lemma sqrt_pdsDiscriminant_dual {v k l m k' l' m' : ℕ} {s : ℝ} (hs : s ^ 2 =
    (pdsDiscriminant k l m : ℝ)) (hm' : (m' : ℝ) =
      (4 * k' - (v : ℝ) ^ 2 / (pdsDiscriminant k l m : ℝ) + ((l' : ℝ) - m') ^ 2) / 4) :
    Real.sqrt (pdsDiscriminant k' l' m' : ℝ) = (v : ℝ) / |s| := by
  have hsq : (pdsDiscriminant k' l' m' : ℝ) = ((v : ℝ) / |s|) ^ 2 := by
    rw [pdsDiscriminant_def]; push_cast; rw [div_pow, sq_abs, hs]; linarith
  rw [hsq, Real.sqrt_sq (div_nonneg (Nat.cast_nonneg v) (abs_nonneg _))]

private lemma bidual_signed_map_doubleDualEquiv_symm {v k l m l' m' : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) {s : ℝ} (hs : s ^ 2 = (pdsDiscriminant k l m : ℝ))
    (hsne : s ≠ 0) (hβ' : ((l' : ℝ) - m') = ((v : ℝ) - 2 * k + ((l : ℝ) - m) - s) / s) :
    (dualPDSSigned (dualPDSSigned D ((l : ℝ) - m) s) ((l' : ℝ) - m') ((v : ℝ) / |s|)).map
      (AddChar.doubleDualEquiv (α := G)).symm.toEmbedding =
      if 0 < s then D else (univ : Finset G).erase 0 \ D := by
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (hD.1.1 ▸ Fintype.card_pos : 0 < v)
  have hsum_dd : ∀ x : G,
      (AddChar.doubleDualEquiv x).charSum (dualPDSSigned D ((l : ℝ) - m) s) =
        ∑ ψ ∈ dualPDSSigned D ((l : ℝ) - m) s, ψ x := fun x ↦ by
    rw [AddChar.charSum_def]
    exact sum_congr rfl fun ψ _ ↦ by rw [AddChar.coe_doubleDualEquiv, AddChar.doubleDualEmb_apply]
  ext x; rw [mem_map]; constructor
  · rintro ⟨ψ', hψ', hxe⟩
    subst hxe
    have hψ'_eq : ψ' = AddChar.doubleDualEquiv ((AddChar.doubleDualEquiv (α := G)).symm ψ') :=
      (AddChar.doubleDualEquiv.apply_symm_apply ψ').symm
    rw [hψ'_eq, mem_dualPDSSigned_iff] at hψ'
    set y := (AddChar.doubleDualEquiv (α := G)).symm ψ'
    have hy0 : y ≠ 0 := fun h ↦ hψ'.1 (by rw [h, map_zero])
    have hchar := hψ'.2; rw [hsum_dd y, sum_dualPDSSigned_apply hD hs hsne hy0] at hchar
    split_ifs with hspos
    · rw [abs_of_pos hspos] at hchar
      by_cases hyD : y ∈ D
      · exact hyD
      · exfalso
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyD] at hchar
        have hre : (((l' : ℝ) - m') + (v : ℝ) / s) / 2 =
            (-2 * (k : ℝ) + ((l : ℝ) - m) - s) / (2 * s) :=
          Complex.ofReal_inj.mp (by push_cast at hchar ⊢; exact hchar.symm)
        rw [hβ'] at hre
        exact (div_ne_zero hvpos.ne' hsne) (by field_simp [hsne] at hre ⊢; linarith)
    · have hsneg : s < 0 := lt_of_le_of_ne (not_lt.mp hspos) hsne
      rw [abs_of_neg hsneg] at hchar; simp only [mem_sdiff, mem_erase, mem_univ, and_true]
      by_cases hyD : y ∈ D
      · exfalso
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hyD h] at hchar
        have hre : (((l' : ℝ) - m') + (v : ℝ) / (-s)) / 2 =
            (2 * (v : ℝ) - 2 * k + ((l : ℝ) - m) - s) / (2 * s) :=
          Complex.ofReal_inj.mp (by push_cast at hchar ⊢; exact hchar.symm)
        rw [hβ'] at hre
        exact (div_ne_zero hvpos.ne' hsne) (by field_simp [hsne] at hre ⊢; linarith)
      · exact ⟨hy0, hyD⟩
  · intro hx
    refine ⟨AddChar.doubleDualEquiv x, ?_, AddChar.doubleDualEquiv.symm_apply_apply x⟩
    rw [mem_dualPDSSigned_iff]
    split_ifs at hx with hspos
    · have hx0 : x ≠ 0 := fun h ↦ hD.2.1 (h ▸ hx)
      refine ⟨fun h ↦ hx0 (AddChar.doubleDualEquiv.injective (by simpa using h)), ?_⟩
      rw [hsum_dd x, sum_dualPDSSigned_apply hD hs hsne hx0,
        ite_eq_left_iff.mpr fun h ↦ absurd hx h, abs_of_pos hspos]
      have hC := congrArg Complex.ofReal
        (show (2 * (v : ℝ) - 2 * k + ((l : ℝ) - m) - s) / (2 * s) =
          (((l' : ℝ) - m') + (v : ℝ) / s) / 2 by rw [hβ']; field_simp [hsne]; ring)
      push_cast at hC ⊢; exact hC
    · have hsneg : s < 0 := lt_of_le_of_ne (not_lt.mp hspos) hsne
      simp only [mem_sdiff, mem_erase, mem_univ, and_true] at hx
      refine ⟨fun h ↦ hx.1 (AddChar.doubleDualEquiv.injective (by simpa using h)), ?_⟩
      rw [hsum_dd x, sum_dualPDSSigned_apply hD hs hsne hx.1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hx.2, abs_of_neg hsneg]
      have hC := congrArg Complex.ofReal
        (show (-2 * (k : ℝ) + ((l : ℝ) - m) - s) / (2 * s) =
          (((l' : ℝ) - m') + (v : ℝ) / (-s)) / 2 by rw [hβ']; field_simp [hsne]; ring)
      push_cast at hC ⊢; exact hC

/-- **Biduality for `dualPDSPos`**: applying `dualPDSPos` twice with the dual parameters
recovers `D` under `AddChar.doubleDualEquiv.symm`. -/
theorem IsRegularPDS.dualPDSPos_dualPDSPos_map_doubleDualEquiv_symm
    {v k l m k' l' m' : ℕ} {D : Finset G} (hD : D.IsRegularPDS v k l m) (hk : 0 < k)
    (hkv : k < v - 1)
    (hβ' : ((l' : ℝ) - m') =
      ((v : ℝ) - 2 * k + ((l : ℝ) - m) - Real.sqrt (pdsDiscriminant k l m : ℝ)) /
        Real.sqrt (pdsDiscriminant k l m : ℝ))
    (hm' : (m' : ℝ) =
      (4 * k' - (v : ℝ) ^ 2 / (pdsDiscriminant k l m : ℝ) + ((l' : ℝ) - m') ^ 2) / 4) :
    (dualPDSPos (dualPDSPos D k l m) k' l' m').map
      (AddChar.doubleDualEquiv (α := G)).symm.toEmbedding = D := by
  have hΔ : (0 : ℝ) < (pdsDiscriminant k l m : ℝ) :=
    Int.cast_pos.mpr (hD.pdsDiscriminant_pos hk hkv)
  have hrpos : 0 < Real.sqrt (pdsDiscriminant k l m : ℝ) := Real.sqrt_pos.mpr hΔ
  have hΔ' := sqrt_pdsDiscriminant_dual (Real.sq_sqrt hΔ.le) hm'
  have hb := bidual_signed_map_doubleDualEquiv_symm hD (Real.sq_sqrt hΔ.le) hrpos.ne' hβ'
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hrpos h] at hb
  rwa [dualPDSPos_eq_signed (dualPDSPos D k l m), hΔ', dualPDSPos_eq_signed D]

/-- **Biduality for `dualPDSNeg`**: applying `dualPDSNeg` twice with the dual parameters
recovers `D` under `AddChar.doubleDualEquiv.symm`. -/
theorem IsRegularPDS.dualPDSNeg_dualPDSNeg_map_doubleDualEquiv_symm
    {v k l m k' l' m' : ℕ} {D : Finset G} (hD : D.IsRegularPDS v k l m) (hk : 0 < k)
    (hkv : k < v - 1)
    (hβ' : ((l' : ℝ) - m') =
      (-(v : ℝ) + 2 * k - ((l : ℝ) - m) - Real.sqrt (pdsDiscriminant k l m : ℝ)) /
        Real.sqrt (pdsDiscriminant k l m : ℝ))
    (hm' : (m' : ℝ) =
      (4 * k' - (v : ℝ) ^ 2 / (pdsDiscriminant k l m : ℝ) + ((l' : ℝ) - m') ^ 2) / 4) :
    (dualPDSNeg (dualPDSNeg D k l m) k' l' m').map
      (AddChar.doubleDualEquiv (α := G)).symm.toEmbedding = D := by
  have hΔ : (0 : ℝ) < (pdsDiscriminant k l m : ℝ) :=
    Int.cast_pos.mpr (hD.pdsDiscriminant_pos hk hkv)
  have hrpos : 0 < Real.sqrt (pdsDiscriminant k l m : ℝ) := Real.sqrt_pos.mpr hΔ
  have hsq : (-Real.sqrt (pdsDiscriminant k l m : ℝ)) ^ 2 = (pdsDiscriminant k l m : ℝ) := by
    rw [neg_sq]; exact Real.sq_sqrt hΔ.le
  obtain ⟨k₀, l₀, m₀, hpds, hk₀pos, hk₀lt, hβ₀, -, hm₀, _⟩ :=
    hD.exists_isRegularPDS_dualPDSNeg hk hkv
  change ((l₀ : ℝ) - m₀) = _ at hβ₀; change (m₀ : ℝ) = _ at hm₀
  have hβ_eq : ((l' : ℂ) - m') = ((l₀ : ℂ) - m₀) := by exact_mod_cast hβ'.trans hβ₀.symm
  have hΔ_eq : pdsDiscriminant k' l' m' = pdsDiscriminant k₀ l₀ m₀ := by
    apply Int.cast_injective (α := ℝ)
    rw [pdsDiscriminant_def, pdsDiscriminant_def]; push_cast
    have h1 : ((l' : ℝ) - m') ^ 2 + 4 * ((k' : ℝ) - m') =
        (v : ℝ) ^ 2 / (pdsDiscriminant k l m : ℝ) := by linarith
    have h2 : ((l₀ : ℝ) - m₀) ^ 2 + 4 * ((k₀ : ℝ) - m₀) =
        (v : ℝ) ^ 2 / (pdsDiscriminant k l m : ℝ) := by linarith
    exact h1.trans h2.symm
  have hneg_eq : dualPDSNeg (dualPDSNeg D k l m) k' l' m' =
      dualPDSNeg (dualPDSNeg D k l m) k₀ l₀ m₀ := by
    ext ψ; simp only [mem_dualPDSNeg_iff, hβ_eq, hΔ_eq]
  have hsdiff : dualPDSNeg (dualPDSNeg D k l m) k₀ l₀ m₀ =
      (univ : Finset (AddChar (AddChar G ℂ) ℂ)).erase 0 \
        dualPDSPos (dualPDSNeg D k l m) k₀ l₀ m₀ := by
    rw [← hpds.dualPDSPos_union_dualPDSNeg hk₀pos,
      union_sdiff_cancel_left (hpds.disjoint_dualPDSPos_dualPDSNeg hk₀pos hk₀lt)]
  have hβ₀_signed : ((l₀ : ℝ) - m₀) =
      ((v : ℝ) - 2 * k + ((l : ℝ) - m) - (-Real.sqrt (pdsDiscriminant k l m : ℝ))) /
        (-Real.sqrt (pdsDiscriminant k l m : ℝ)) := by
    rw [hβ₀]; field_simp [hrpos.ne']; ring
  have hpart : (dualPDSPos (dualPDSNeg D k l m) k₀ l₀ m₀).map
      (AddChar.doubleDualEquiv (α := G)).symm.toEmbedding = (univ : Finset G).erase 0 \ D := by
    have hb := bidual_signed_map_doubleDualEquiv_symm hD hsq
      (neg_ne_zero.mpr hrpos.ne') hβ₀_signed
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (by linarith : -Real.sqrt _ < 0) (not_lt.mpr h.le)]
      at hb
    rwa [dualPDSPos_eq_signed (dualPDSNeg D k l m),
      sqrt_pdsDiscriminant_dual hsq hm₀, dualPDSNeg_eq_signed D]
  have hmap_erase : ((univ : Finset (AddChar (AddChar G ℂ) ℂ)).erase 0).map
      (AddChar.doubleDualEquiv (α := G)).symm.toEmbedding = (univ : Finset G).erase 0 := by
    ext y; simp only [mem_map, mem_erase, mem_univ, and_true, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨ψ', hψ', hy⟩ ↦ hy ▸ fun h ↦ hψ' (AddChar.doubleDualEquiv.symm.injective
        (by simpa using h)),
      fun hy ↦ ⟨AddChar.doubleDualEquiv y,
        fun h ↦ hy (AddChar.doubleDualEquiv.injective (by simpa using h)),
        AddChar.doubleDualEquiv.symm_apply_apply y⟩⟩
  rw [hneg_eq, hsdiff, map_sdiff, hmap_erase, hpart]
  ext x; by_cases hx0 : x = 0 <;> simp [hx0, hD.2.1]

end DualPDSAPI

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma not_isSquare_five : ¬ IsSquare (5 : ℤ) := by
  rintro ⟨r, hr⟩
  have hle : r.natAbs * r.natAbs = 5 := by
    simpa [Int.natAbs_mul] using (congrArg Int.natAbs hr).symm
  have hlt : r.natAbs ≤ 2 := by nlinarith
  interval_cases r.natAbs <;> simp at hle

/-- Positive Type II dual witness on `ZMod 4`: `dualPDSPos {1, 3} 2 0 2` is Type II
`(4, 2, 0, 2)`. -/
theorem dualPDSPos_isTypeIIPDS_zmod_four :
    (dualPDSPos ({1, 3} : Finset (ZMod 4)) 2 0 2).IsTypeIIPDS 4 2 0 2 :=
  isTypeIIPDS_dualPDSPos_of_eq isTypeIIPDS_zmod_four.1 (by norm_num) (by norm_num) (r := 2)
    (by norm_num) (by decide) (by norm_num [pdsDiscriminant_def]) (by norm_num) (by norm_num)

/-- Negative-eigenset Type II dual witness on `ZMod 4`: `dualPDSNeg {1, 3} 2 0 2` is Type II
`(4, 1, 0, 0)`. -/
theorem dualPDSNeg_isTypeIIPDS_zmod_four :
    (dualPDSNeg ({1, 3} : Finset (ZMod 4)) 2 0 2).IsTypeIIPDS 4 1 0 0 :=
  isTypeIIPDS_dualPDSNeg_of_eq isTypeIIPDS_zmod_four.1 (by norm_num) (by norm_num) (r := 2)
    (by norm_num) (by decide) (by norm_num [pdsDiscriminant_def]) (by norm_num) (by norm_num)

private lemma paleyFive_dual_params {S : Finset (AddChar (ZMod 5) ℂ)} {k' l' m' : ℕ}
    (hpds : S.IsRegularPDS 5 k' l' m')
    (hβ' : ((l' : ℝ) - m') = (5 - 2 * 2 + (0 - 1) - Real.sqrt (pdsDiscriminant 2 0 1 : ℝ)) /
      Real.sqrt (pdsDiscriminant 2 0 1 : ℝ))
    (hk' : (k' : ℝ) = ((Real.sqrt (pdsDiscriminant 2 0 1 : ℝ) - (0 - 1)) * (5 - 1) - 2 * 2) /
      (2 * Real.sqrt (pdsDiscriminant 2 0 1 : ℝ)))
    (hm' : (m' : ℝ) = (4 * k' - 5 ^ 2 / (pdsDiscriminant 2 0 1 : ℝ) + ((l' : ℝ) - m') ^ 2) / 4) :
    S.IsRegularPDS 5 2 0 1 ∧ ¬ S.IsTypeIIPDS 5 2 0 1 := by
  have hdisc5 : pdsDiscriminant 2 0 1 = 5 := by decide
  have hrne : Real.sqrt (pdsDiscriminant 2 0 1 : ℝ) ≠ 0 := by rw [hdisc5]; positivity
  have hk2 : k' = 2 := Nat.cast_injective (by rw [hk']; field_simp [hrne]; ring)
  have hβ1 : (l' : ℝ) - m' = -1 := by rw [hβ']; field_simp [hrne]; ring
  have hm1R : (m' : ℝ) = 1 := by rw [hm', hβ1, hk2, hdisc5]; norm_num
  have hm1 : m' = 1 := Nat.cast_injective (by simpa using hm1R : (m' : ℝ) = ((1 : ℕ) : ℝ))
  have hl0R : (l' : ℝ) = 0 := by linarith
  have hl0 : l' = 0 := Nat.cast_injective (by simpa using hl0R : (l' : ℝ) = ((0 : ℕ) : ℝ))
  exact ⟨hk2 ▸ hl0 ▸ hm1 ▸ hpds, fun hty ↦ not_isSquare_five (hdisc5 ▸ hty.2)⟩

/-- Non-Type-II Paley sharpness witness on `ZMod 5`: `dualPDSPos {1, 4} 2 0 1` is a regular
`(5, 2, 0, 1)`-PDS that is not of Type II (`Δ = 5`). -/
theorem dualPDSPos_isRegularPDS_paleyFive :
    (dualPDSPos ({1, 4} : Finset (ZMod 5)) 2 0 1).IsRegularPDS 5 2 0 1 ∧
      ¬ (dualPDSPos ({1, 4} : Finset (ZMod 5)) 2 0 1).IsTypeIIPDS 5 2 0 1 := by
  obtain ⟨k', l', m', hpds, -, -, hβ', hk', hm', _⟩ :=
    isRegularPDS_paleyFive.exists_isRegularPDS_dualPDSPos (by norm_num) (by norm_num)
  exact paleyFive_dual_params hpds (by simpa using hβ') (by simpa using hk') (by simpa using hm')

/-- Negative-eigenset Paley sharpness witness on `ZMod 5`: `dualPDSNeg {1, 4} 2 0 1` is also a
regular `(5, 2, 0, 1)`-PDS that is not of Type II (`Δ = 5`). -/
theorem dualPDSNeg_isRegularPDS_paleyFive :
    (dualPDSNeg ({1, 4} : Finset (ZMod 5)) 2 0 1).IsRegularPDS 5 2 0 1 ∧
      ¬ (dualPDSNeg ({1, 4} : Finset (ZMod 5)) 2 0 1).IsTypeIIPDS 5 2 0 1 := by
  obtain ⟨k', l', m', hpds, -, -, hβ', hk', hm', _⟩ :=
    isRegularPDS_paleyFive.exists_isRegularPDS_dualPDSNeg (by norm_num) (by norm_num)
  have hdisc5 : pdsDiscriminant 2 0 1 = 5 := by decide
  have hrne : Real.sqrt (pdsDiscriminant 2 0 1 : ℝ) ≠ 0 := by rw [hdisc5]; positivity
  change ((l' : ℝ) - m') = _ at hβ'; change (k' : ℝ) = _ at hk'; change (m' : ℝ) = _ at hm'
  exact paleyFive_dual_params hpds (by rw [hβ']; field_simp [hrne]; ring)
    (by rw [hk']; field_simp [hrne]; ring) (by simpa using hm')

/-- Positive `m = 0` witness on `ZMod 6`: `{2, 4}` is a Type II regular `(6, 2, 1, 0)`-PDS,
hitting the `k - l - 1 = 0, m = 0` boundary of `pdsDiscriminant_pos`. -/
theorem isTypeIIPDS_two_four_zmod_six : ({2, 4} : Finset (ZMod 6)).IsTypeIIPDS 6 2 1 0 :=
  ⟨⟨by rw [isPartialDifferenceSet_iff, ZMod.card 6]; decide, by decide,
    by rw [isNegClosed_iff]; decide⟩, 3, by decide⟩

/-- Dual PDS witnesses for `{2, 4} ⊆ ZMod 6`: `dualPDSPos {2, 4} 2 1 0` is Type II `(6, 1, 0, 0)`
and `dualPDSNeg {2, 4} 2 1 0` is Type II `(6, 4, 2, 4)`. -/
theorem dualPDS_isTypeIIPDS_zmod_six :
    (dualPDSPos ({2, 4} : Finset (ZMod 6)) 2 1 0).IsTypeIIPDS 6 1 0 0 ∧
      (dualPDSNeg ({2, 4} : Finset (ZMod 6)) 2 1 0).IsTypeIIPDS 6 4 2 4 :=
  ⟨isTypeIIPDS_dualPDSPos_of_eq isTypeIIPDS_two_four_zmod_six.1 (by norm_num) (by norm_num)
      (r := 3) (by norm_num) (by decide) (by norm_num [pdsDiscriminant_def])
      (by norm_num) (by norm_num),
    isTypeIIPDS_dualPDSNeg_of_eq isTypeIIPDS_two_four_zmod_six.1 (by norm_num) (by norm_num)
      (r := 3) (by norm_num) (by decide) (by norm_num [pdsDiscriminant_def])
      (by norm_num) (by norm_num)⟩

/-- Boundary `k = v - 1` witness on `ZMod 3`: `{1, 2}` is a regular `(3, 2, 1, m)`-PDS for
every `m : ℕ`. -/
theorem isRegularPDS_zmod_three (m : ℕ) : ({1, 2} : Finset (ZMod 3)).IsRegularPDS 3 2 1 m := by
  refine ⟨⟨ZMod.card 3, by decide, fun g hg ↦ ?_⟩, by decide, by rw [isNegClosed_iff]; decide⟩
  fin_cases g
  · exact absurd rfl hg
  · exact ⟨fun _ ↦ by decide, fun h ↦ absurd (by decide : (1 : ZMod 3) ∈ ({1, 2} : Finset _)) h⟩
  · exact ⟨fun _ ↦ by decide, fun h ↦ absurd (by decide : (2 : ZMod 3) ∈ ({1, 2} : Finset _)) h⟩

/-- Sharpness of the `k < v - 1` hypothesis: for `{1, 2} ⊆ ZMod 3` with `m = 3`,
`pdsDiscriminant 2 1 3 = 0` and both `dualPDSPos` and `dualPDSNeg` equal `univ.erase 0`. -/
theorem dualPDS_boundary_zmod_three :
    pdsDiscriminant 2 1 3 = 0 ∧
      dualPDSPos ({1, 2} : Finset (ZMod 3)) 2 1 3 = (Finset.univ.erase 0) ∧
      dualPDSNeg ({1, 2} : Finset (ZMod 3)) 2 1 3 = (Finset.univ.erase 0) ∧
      dualPDSNeg ({1, 2} : Finset (ZMod 3)) 2 1 4 = ∅ := by
  have hdisc3 : pdsDiscriminant 2 1 3 = 0 := by decide
  have hdisc4 : pdsDiscriminant 2 1 4 = 1 := by decide
  have hchar : ∀ ψ : AddChar (ZMod 3) ℂ, ψ ≠ 0 →
      ψ.charSum ({1, 2} : Finset (ZMod 3)) = -1 := fun ψ hψ ↦ by
    have h0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hψ
    have huniv : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_singleton,
      ψ.map_zero_eq_one] at h0
    have hcs : ψ.charSum ({1, 2} : Finset (ZMod 3)) = ψ 1 + ψ 2 := by
      rw [AddChar.charSum_def]; simp [show (1 : ZMod 3) ≠ 2 by decide]
    rw [hcs]; exact eq_neg_of_add_eq_zero_right h0
  refine ⟨hdisc3, ?_, ?_, ?_⟩
  · ext ψ; simp only [mem_dualPDSPos_iff, mem_erase, mem_univ, and_true, hdisc3]
    exact ⟨fun h ↦ h.1, fun hψ ↦ ⟨hψ, by rw [hchar ψ hψ]; norm_num⟩⟩
  · ext ψ; simp only [mem_dualPDSNeg_iff, mem_erase, mem_univ, and_true, hdisc3]
    exact ⟨fun h ↦ h.1, fun hψ ↦ ⟨hψ, by rw [hchar ψ hψ]; norm_num⟩⟩
  · rw [eq_empty_iff_forall_notMem]; intro ψ hψ
    rw [mem_dualPDSNeg_iff, hdisc4] at hψ
    have hc := hchar ψ hψ.1; rw [hψ.2] at hc; norm_num at hc

end Witnesses

end Finset
