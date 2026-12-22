module

public import PaperLib.Combinatorics.Additive.Sidon
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Moving-Window Variance and Cilleruelo's Interval Equidistribution Theorem

This module develops shifted integer Erdős–Turán bounds, moving-window first and second moments
for additive Sidon subsets of $\{1, \dots, N\}$, Cilleruelo's interval equidistribution theorem
with explicit constant $6 + \sqrt{12}$, its short-interval concentration specialization for
$|I| \le N^{3/4}$, and the prefix non-Sidon sharpness witness $\{1, \dots, \lfloor N^{1/2}
\rfloor\}$.

## Main declarations

* `PaperLib.Finset.card_lt_rpow_half_add_rpow_quarter_add_one_of_subset_Ioc`,
  `PaperLib.Finset.card_le_rpow_half_add_rpow_quarter_add_one_of_subset_Ioc`,
  `PaperLib.Finset.card_lt_rpow_half_add_rpow_quarter_add_one_of_subset_Icc`,
  `PaperLib.Finset.card_le_three_mul_rpow_half_of_subset_Icc`: shifted Erdős–Turán cardinality
  bounds on half-open integer intervals $(n, n + N]$ and closed integer intervals $[1, N]$.
* `PaperLib.Finset.sidonWindowCount`, `PaperLib.Finset.sidonWindowCount_def`,
  `PaperLib.Finset.sidonWindowCount_empty`, `PaperLib.Finset.sidonWindowCount_zero`,
  `PaperLib.Finset.sidonWindowCount_le_card`, `PaperLib.Finset.sidonWindowCount_le`:
  moving-window intersection counts $|S \cap [x, x + M - 1]|$ and basic bounds.
* `PaperLib.Finset.sum_sidonWindowCount_eq`, `PaperLib.Finset.sum_sidonWindowCount_mul_pred_le`,
  `PaperLib.Finset.sum_sidonWindowCount_sub_mean_sq_le`: exact first moment, Sidon second factorial
  moment, and window variance bound over $x \in [2 - M, N]$.
* `PaperLib.Finset.eq_empty_or_eq_Icc_of_ordConnected`, `PaperLib.Finset.ordConnected_Icc`,
  `PaperLib.Finset.abs_card_inter_Icc_sub_le`,
  `PaperLib.Finset.exists_cilleruelo_interval_discrepancy`: order-connected finite integer interval
  characterization and Cilleruelo's interval equidistribution theorem.
* `PaperLib.Finset.exists_cilleruelo_short_interval_bound`,
  `PaperLib.Finset.not_isAddSidon_Icc_one_floor_rpow_half`,
  `PaperLib.Finset.Icc_one_floor_rpow_half_subset`,
  `PaperLib.Finset.card_Icc_one_floor_rpow_half_le_rpow_three_quarters`,
  `PaperLib.Finset.cilleruelo_nonSidon_sharpness`: short-interval concentration bound for
  $|I| \le N^{3/4}$ and non-Sidon sharpness showing that the Sidon hypothesis cannot be omitted.

## References

* Terence Tao and Van H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006.
  DOI: 10.1017/cbo9780511755149.
* Javier Cilleruelo, *Combinatorial problems in finite fields and Sidon sets*,
  Combinatorica 32(5) (2012), 497–511. DOI: 10.1007/s00493-012-2819-4.
* P. Erdős and P. Turán, *On a Problem of Sidon in Additive Number Theory, and on some Related
  Problems*, J. London Math. Soc. s1-16(4) (1941), 212–215. DOI: 10.1112/jlms/s1-16.4.212.
* Kevin O'Bryant, *A Complete Annotated Bibliography of Work Related to Sidon Sequences*,
  Electron. J. Combin. DS11 (2004). DOI: 10.37236/32.
* Miquel Ortega, Sean Prendiville, *Extremal Sidon sets are Fourier uniform, with applications
  to partition regularity*, arXiv:2110.13447 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Finset

open _root_.Finset

section ShiftedErdosTuran

/-- Shifted strict Erdős–Turán bound on any nonempty half-open integer interval `(n, n + N]`:
every additive Sidon set `S ⊆ Finset.Ioc n (n + N)` with `1 ≤ N` satisfies
`(#S : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (1 / 4 : ℝ) + 1`. -/
theorem card_lt_rpow_half_add_rpow_quarter_add_one_of_subset_Ioc {n : ℤ} {N : ℕ}
    {S : Finset ℤ} (hN : 1 ≤ N) (hSN : S ⊆ Finset.Ioc n (n + N))
    (hS : Set.IsAddSidon (S : Set ℤ)) :
    (#S : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (1 / 4 : ℝ) + 1 := by
  let f : ℤ → ℕ := fun s ↦ (s - (n + 1)).toNat
  let A : Finset ℕ := S.image f
  have hS_bounds : ∀ s ∈ S, n + 1 ≤ s ∧ s ≤ n + N := fun s hs ↦ by
    have hs_mem := mem_Ioc.mp (hSN hs)
    omega
  have hf_inj : (S : Set ℤ).InjOn f := fun s₁ hs₁ s₂ hs₂ hfeq ↦ by
    have h₁ := hS_bounds s₁ hs₁
    have h₂ := hS_bounds s₂ hs₂
    have hcast : ((f s₁ : ℕ) : ℤ) = ((f s₂ : ℕ) : ℤ) := congrArg Nat.cast hfeq
    dsimp [f] at hcast
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hcast
    omega
  have hAN : A ⊆ Finset.range N := by
    intro a ha
    rcases mem_image.mp ha with ⟨s, hs, rfl⟩
    have hs_b := hS_bounds s hs
    rw [mem_range]
    dsimp [f]
    omega
  have hA : Set.IsAddSidon (A : Set ℕ) := by
    rw [Set.isAddSidon_iff]
    intro a₁ ha₁ a₂ ha₂ a₃ ha₃ a₄ ha₄ hsum
    rcases mem_image.mp (mem_coe.mp ha₁) with ⟨s₁, hs₁, rfl⟩
    rcases mem_image.mp (mem_coe.mp ha₂) with ⟨s₂, hs₂, rfl⟩
    rcases mem_image.mp (mem_coe.mp ha₃) with ⟨s₃, hs₃, rfl⟩
    rcases mem_image.mp (mem_coe.mp ha₄) with ⟨s₄, hs₄, rfl⟩
    have hb₁ := hS_bounds s₁ hs₁
    have hb₂ := hS_bounds s₂ hs₂
    have hb₃ := hS_bounds s₃ hs₃
    have hb₄ := hS_bounds s₄ hs₄
    have hsumZ : ((f s₁ : ℕ) : ℤ) + ((f s₂ : ℕ) : ℤ) =
        ((f s₃ : ℕ) : ℤ) + ((f s₄ : ℕ) : ℤ) := by exact_mod_cast hsum
    dsimp [f] at hsumZ
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hsumZ
    have hs_sum : s₁ + s₂ = s₃ + s₄ := by omega
    rcases (Set.isAddSidon_iff.mp hS) hs₁ hs₂ hs₃ hs₄ hs_sum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have het := card_lt_sqrt_add_rpow_quarter_add_one hN hAN hA
  rwa [card_image_of_injOn hf_inj, Real.sqrt_eq_rpow] at het

/-- Shifted Erdős–Turán bound on any half-open integer interval `(n, n + N]`: for every `N : ℕ`,
every additive Sidon set `S ⊆ Finset.Ioc n (n + N)` satisfies
`(#S : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (1 / 4 : ℝ) + 1`. -/
theorem card_le_rpow_half_add_rpow_quarter_add_one_of_subset_Ioc {n : ℤ} {N : ℕ}
    {S : Finset ℤ} (hSN : S ⊆ Finset.Ioc n (n + N)) (hS : Set.IsAddSidon (S : Set ℤ)) :
    (#S : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (1 / 4 : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hI : Finset.Ioc n (n + (0 : ℕ)) = ∅ := by simp
    rw [hI, subset_empty] at hSN
    subst hSN
    norm_num
  · exact (card_lt_rpow_half_add_rpow_quarter_add_one_of_subset_Ioc hN hSN hS).le

/-- Strict Erdős–Turán bound on `[1, N]`: for `1 ≤ N`, every additive Sidon set
`S ⊆ Finset.Icc 1 (N : ℤ)` satisfies
`(#S : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (1 / 4 : ℝ) + 1`. -/
theorem card_lt_rpow_half_add_rpow_quarter_add_one_of_subset_Icc {N : ℕ} {S : Finset ℤ}
    (hN : 1 ≤ N) (hSN : S ⊆ Finset.Icc 1 (N : ℤ)) (hS : Set.IsAddSidon (S : Set ℤ)) :
    (#S : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (1 / 4 : ℝ) + 1 := by
  refine card_lt_rpow_half_add_rpow_quarter_add_one_of_subset_Ioc (n := 0) hN (fun s hs ↦ ?_) hS
  have hmem := mem_Icc.mp (hSN hs)
  exact mem_Ioc.mpr ⟨by omega, by omega⟩

/-- Linear-in-`N ^ (1 / 2)` Erdős–Turán bound on `[1, N]`: for `1 ≤ N`, every additive Sidon set
`S ⊆ Finset.Icc 1 (N : ℤ)` satisfies `(#S : ℝ) ≤ 3 * (N : ℝ) ^ (1 / 2 : ℝ)`. -/
theorem card_le_three_mul_rpow_half_of_subset_Icc {N : ℕ} {S : Finset ℤ} (hN : 1 ≤ N)
    (hSN : S ⊆ Finset.Icc 1 (N : ℤ)) (hS : Set.IsAddSidon (S : Set ℤ)) :
    (#S : ℝ) ≤ 3 * (N : ℝ) ^ (1 / 2 : ℝ) := by
  have hlt := card_lt_rpow_half_add_rpow_quarter_add_one_of_subset_Icc hN hSN hS
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hq_le : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hone_le : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  linarith

end ShiftedErdosTuran

section WindowMoments

/-- The moving-window count `sidonWindowCount S M x` of elements of `S : Finset ℤ` lying in the
length-`M` closed integer window `[x, x + M - 1]`. -/
@[expose]
def sidonWindowCount (S : Finset ℤ) (M : ℕ) (x : ℤ) : ℕ :=
  #(S ∩ Finset.Icc x (x + (M : ℤ) - 1))

/-- Definitional equality unfolding `PaperLib.Finset.sidonWindowCount`. -/
theorem sidonWindowCount_def (S : Finset ℤ) (M : ℕ) (x : ℤ) :
    sidonWindowCount S M x = #(S ∩ Finset.Icc x (x + (M : ℤ) - 1)) :=
  rfl

/-- The moving-window count of the empty set is zero. -/
@[simp, grind =]
theorem sidonWindowCount_empty (M : ℕ) (x : ℤ) :
    sidonWindowCount (∅ : Finset ℤ) M x = 0 := by
  simp [sidonWindowCount]

/-- The moving-window count for window length zero is zero. -/
@[simp, grind =]
theorem sidonWindowCount_zero (S : Finset ℤ) (x : ℤ) :
    sidonWindowCount S 0 x = 0 := by
  have hI : Finset.Icc x (x + (0 : ℕ) - 1) = ∅ := by
    ext y
    simp only [mem_Icc, Nat.cast_zero, add_zero, notMem_empty, iff_false, not_and]
    omega
  rw [sidonWindowCount_def, hI, inter_empty, card_empty]

/-- Every moving-window count of `S` is at most `#S`. -/
theorem sidonWindowCount_le_card (S : Finset ℤ) (M : ℕ) (x : ℤ) :
    sidonWindowCount S M x ≤ #S :=
  card_le_card inter_subset_left

/-- Every moving-window count of length `M` is at most `M`. -/
theorem sidonWindowCount_le (S : Finset ℤ) (M : ℕ) (x : ℤ) :
    sidonWindowCount S M x ≤ M := by
  calc
    sidonWindowCount S M x ≤ #(Finset.Icc x (x + (M : ℤ) - 1)) := card_le_card inter_subset_right
    _ = (x + (M : ℤ) - 1 + 1 - x).toNat := Int.card_Icc x (x + (M : ℤ) - 1)
    _ = M := by simp

private lemma card_Icc_sub_add_one (s : ℤ) (M : ℕ) :
    #(Finset.Icc (s - (M : ℤ) + 1) s) = M := by
  rw [Int.card_Icc]
  omega

private lemma card_inter_eq_sum_ite (A W : Finset ℤ) :
    #(A ∩ W) = ∑ s ∈ A, if s ∈ W then 1 else 0 := by
  rw [← filter_mem_eq_inter, card_filter]

/-- **First moment of moving-window counts**: for any `S ⊆ Finset.Icc 1 (N : ℤ)` and any window
length `M : ℕ`, summing `sidonWindowCount S M x` over `x ∈ Finset.Icc (2 - (M : ℤ)) (N : ℤ)`
equals `M * #S`. -/
theorem sum_sidonWindowCount_eq {N M : ℕ} {S : Finset ℤ} (hSN : S ⊆ Finset.Icc 1 (N : ℤ)) :
    ∑ x ∈ Finset.Icc (2 - (M : ℤ)) (N : ℤ), sidonWindowCount S M x = M * #S := by
  let J : Finset ℤ := Finset.Icc (2 - (M : ℤ)) (N : ℤ)
  have h1 :
      ∑ x ∈ J, sidonWindowCount S M x =
        ∑ x ∈ J, ∑ s ∈ S, if x ≤ s ∧ s ≤ x + (M : ℤ) - 1 then 1 else 0 := by
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sidonWindowCount_def, card_inter_eq_sum_ite]
    refine sum_congr rfl fun s _ ↦ ?_
    simp [mem_Icc]
  rw [h1, sum_comm]
  have h2 :
      ∀ s ∈ S, (∑ x ∈ J, if x ≤ s ∧ s ≤ x + (M : ℤ) - 1 then 1 else 0) = M := by
    intro s hs
    have hs_b := mem_Icc.mp (hSN hs)
    have hfilt :
        {x ∈ J | x ≤ s ∧ s ≤ x + (M : ℤ) - 1} = Finset.Icc (s - (M : ℤ) + 1) s := by
      ext x
      simp only [J, mem_filter, mem_Icc]
      omega
    rw [← card_filter, hfilt, card_Icc_sub_add_one]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

private lemma card_inter_offDiag_eq (S W : Finset ℤ) :
    #(S ∩ W) * (#(S ∩ W) - 1) = #{p ∈ S.offDiag | p.1 ∈ W ∧ p.2 ∈ W} := by
  rw [Nat.mul_sub_left_distrib, mul_one, ← offDiag_card]
  congr 1
  ext ⟨a, b⟩
  simp only [mem_offDiag, mem_inter, mem_filter]
  tauto

/-- **Second factorial moment of moving-window counts**: for any additive Sidon subset
`S ⊆ Finset.Icc 1 (N : ℤ)` and any window length `M : ℕ`,
`∑ x ∈ Finset.Icc (2 - (M : ℤ)) (N : ℤ), sidonWindowCount S M x *`
`(sidonWindowCount S M x - 1) ≤ M * (M - 1)`. -/
theorem sum_sidonWindowCount_mul_pred_le {N M : ℕ} {S : Finset ℤ}
    (hSN : S ⊆ Finset.Icc 1 (N : ℤ)) (hS : Set.IsAddSidon (S : Set ℤ)) :
    ∑ x ∈ Finset.Icc (2 - (M : ℤ)) (N : ℤ),
      sidonWindowCount S M x * (sidonWindowCount S M x - 1) ≤ M * (M - 1) := by
  rcases Nat.eq_zero_or_pos M with rfl | _
  · simp
  let J : Finset ℤ := Finset.Icc (2 - (M : ℤ)) (N : ℤ)
  let W (x : ℤ) : Finset ℤ := Finset.Icc x (x + (M : ℤ) - 1)
  have h1 :
      ∑ x ∈ J, sidonWindowCount S M x * (sidonWindowCount S M x - 1) =
        ∑ p ∈ S.offDiag, #{x ∈ J | p.1 ∈ W x ∧ p.2 ∈ W x} := by
    calc
      ∑ x ∈ J, sidonWindowCount S M x * (sidonWindowCount S M x - 1)
        = ∑ x ∈ J, #{p ∈ S.offDiag | p.1 ∈ W x ∧ p.2 ∈ W x} :=
          sum_congr rfl fun x _ ↦ card_inter_offDiag_eq S (W x)
      _ = ∑ x ∈ J, ∑ p ∈ S.offDiag, if p.1 ∈ W x ∧ p.2 ∈ W x then 1 else 0 :=
          sum_congr rfl fun x _ ↦ card_filter _ _
      _ = ∑ p ∈ S.offDiag, ∑ x ∈ J, if p.1 ∈ W x ∧ p.2 ∈ W x then 1 else 0 := sum_comm
      _ = ∑ p ∈ S.offDiag, #{x ∈ J | p.1 ∈ W x ∧ p.2 ∈ W x} :=
          sum_congr rfl fun p _ ↦ (card_filter _ _).symm
  let P₁ : Finset (ℤ × ℤ) := S.offDiag.filter fun p ↦ p.1 < p.2 ∧ p.2 - p.1 < M
  let P₂ : Finset (ℤ × ℤ) := S.offDiag.filter fun p ↦ p.2 < p.1 ∧ p.1 - p.2 < M
  have h_split :
      ∑ p ∈ S.offDiag, #{x ∈ J | p.1 ∈ W x ∧ p.2 ∈ W x} =
        (∑ p ∈ P₁, (M - (p.2 - p.1).toNat)) + (∑ p ∈ P₂, (M - (p.1 - p.2).toNat)) := by
    have hterm :
        ∀ p ∈ S.offDiag, #{x ∈ J | p.1 ∈ W x ∧ p.2 ∈ W x} =
          (if p ∈ P₁ then M - (p.2 - p.1).toNat else 0) +
            (if p ∈ P₂ then M - (p.1 - p.2).toNat else 0) := by
      rintro ⟨a, b⟩ hp
      have hp_mem := mem_offDiag.mp hp
      have ha_b := mem_Icc.mp (hSN hp_mem.1)
      have hb_b := mem_Icc.mp (hSN hp_mem.2.1)
      have hfilt :
          {x ∈ J | a ∈ W x ∧ b ∈ W x} = Finset.Icc (max a b - (M : ℤ) + 1) (min a b) := by
        ext x
        simp only [J, W, mem_filter, mem_Icc]
        omega
      rw [hfilt, Int.card_Icc]
      have hab : a ≠ b := hp_mem.2.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hp2_not : (a, b) ∉ P₂ := by simp only [P₂, mem_filter]; omega
        by_cases hdiff : b - a < (M : ℤ)
        · have hp1 : (a, b) ∈ P₁ := by simp only [P₁, mem_filter]; exact ⟨hp, hlt, hdiff⟩
          simp only [hp1, hp2_not, ite_true, ite_false, add_zero]
          omega
        · have hp1_not : (a, b) ∉ P₁ := by simp only [P₁, mem_filter]; omega
          simp only [hp1_not, hp2_not, ite_false, add_zero]
          omega
      · have hp1_not : (a, b) ∉ P₁ := by simp only [P₁, mem_filter]; omega
        by_cases hdiff : a - b < (M : ℤ)
        · have hp2 : (a, b) ∈ P₂ := by simp only [P₂, mem_filter]; exact ⟨hp, hgt, hdiff⟩
          simp only [hp1_not, hp2, ite_false, ite_true, zero_add]
          omega
        · have hp2_not : (a, b) ∉ P₂ := by simp only [P₂, mem_filter]; omega
          simp only [hp1_not, hp2_not, ite_false, zero_add]
          omega
    rw [sum_congr rfl hterm, sum_add_distrib]
    rw [← sum_filter, ← sum_filter, filter_mem_eq_inter, filter_mem_eq_inter,
      inter_eq_right.mpr (filter_subset _ _), inter_eq_right.mpr (filter_subset _ _)]
  have hP₁_sum : ∑ p ∈ P₁, (M - (p.2 - p.1).toNat) ≤ ∑ k ∈ range M, k := by
    let g : ℤ × ℤ → ℕ := fun p ↦ (p.2 - p.1).toNat
    have hg_inj : (P₁ : Set (ℤ × ℤ)).InjOn g := by
      rintro ⟨a, b⟩ hp ⟨c, d⟩ hq hgeq
      simp only [P₁, mem_coe, mem_filter, mem_offDiag] at hp hq
      have hsub_eq : b - a = d - c := by
        have hcast : ((g (a, b) : ℕ) : ℤ) = ((g (c, d) : ℕ) : ℤ) := congrArg Nat.cast hgeq
        dsimp [g] at hcast
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hcast
        exact hcast
      have hsid := (Set.isAddSidon_iff_sub_eq_sub.mp hS) hp.1.2.1 hp.1.1 hq.1.2.1 hq.1.1
        (ne_of_gt hp.2.1) hsub_eq
      exact Prod.ext hsid.2 hsid.1
    have hg_sub : P₁.image g ⊆ Ico 1 M := by
      intro k hk
      rcases mem_image.mp hk with ⟨⟨a, b⟩, hp, rfl⟩
      simp only [P₁, mem_filter] at hp
      simp only [g, mem_Ico]
      omega
    have h_ico : ∑ k ∈ Ico 1 M, (M - k) = ∑ j ∈ Ico 1 M, j := by
      refine sum_nbij' (fun k ↦ M - k) (fun j ↦ M - j) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_Ico] at hk ⊢; omega
      · intro j hj; simp only [mem_Ico] at hj ⊢; omega
      · intro k hk; simp only [mem_Ico] at hk; omega
      · intro j hj; simp only [mem_Ico] at hj; omega
      · intro _ _; rfl
    have h_sub_rng : Ico 1 M ⊆ range M := fun k hk ↦ by
      simp only [mem_Ico, mem_range] at hk ⊢; omega
    calc
      ∑ p ∈ P₁, (M - g p) = ∑ k ∈ P₁.image g, (M - k) :=
        (sum_image (f := fun k ↦ M - k) hg_inj).symm
      _ ≤ ∑ k ∈ Ico 1 M, (M - k) := sum_le_sum_of_subset hg_sub
      _ = ∑ j ∈ Ico 1 M, j := h_ico
      _ ≤ ∑ j ∈ range M, j := sum_le_sum_of_subset h_sub_rng
  have hP₂_sum : ∑ p ∈ P₂, (M - (p.1 - p.2).toNat) = ∑ p ∈ P₁, (M - (p.2 - p.1).toNat) := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [P₂, P₁, mem_filter, mem_offDiag, Prod.swap] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2.1, hp.2.2⟩
    · rintro ⟨a, b⟩ hp
      simp only [P₁, P₂, mem_filter, mem_offDiag, Prod.swap] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2.1, hp.2.2⟩
    · intro ⟨_, _⟩ _; rfl
    · intro ⟨_, _⟩ _; rfl
    · intro ⟨_, _⟩ _; rfl
  rw [h1, h_split, hP₂_sum]
  have htwo := sum_range_id_mul_two M
  omega

/-- **Window variance bound**: for `1 ≤ N`, `1 ≤ M`, and any additive Sidon set
`S ⊆ Finset.Icc 1 (N : ℤ)`, the variance sum of moving-window counts around their mean
`(M * #S : ℝ) / (N + M - 1 : ℝ)` is bounded by
`(M : ℝ) ^ 2 + (M : ℝ) * (#S : ℝ) - (M : ℝ) ^ 2 * (#S : ℝ) ^ 2 / (N + M - 1 : ℝ)`. -/
theorem sum_sidonWindowCount_sub_mean_sq_le {N M : ℕ} {S : Finset ℤ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (hSN : S ⊆ Finset.Icc 1 (N : ℤ)) (hS : Set.IsAddSidon (S : Set ℤ)) :
    ∑ x ∈ Finset.Icc (2 - (M : ℤ)) (N : ℤ),
      ((sidonWindowCount S M x : ℝ) - (M * #S : ℝ) / (N + M - 1 : ℝ)) ^ 2 ≤
      (M : ℝ) ^ 2 + (M : ℝ) * (#S : ℝ) -
        (M : ℝ) ^ 2 * (#S : ℝ) ^ 2 / (N + M - 1 : ℝ) := by
  let J : Finset ℤ := Finset.Icc (2 - (M : ℤ)) (N : ℤ)
  let D : ℝ := (N : ℝ) + (M : ℝ) - 1
  let μ : ℝ := (M : ℝ) * (#S : ℝ) / D
  have hD_pos : 0 < D := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    dsimp [D]
    linarith
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hJ_card : (#J : ℝ) = D := by
    have hZ : (#J : ℤ) = (N : ℤ) + 1 - (2 - (M : ℤ)) :=
      Int.card_Icc_of_le (2 - (M : ℤ)) (N : ℤ) (by omega)
    have hR : ((#J : ℤ) : ℝ) = (((N : ℤ) + 1 - (2 - (M : ℤ)) : ℤ) : ℝ) := by exact_mod_cast hZ
    push_cast at hR
    dsimp [D]
    linarith
  have h_sum1 : ∑ x ∈ J, (sidonWindowCount S M x : ℝ) = (M : ℝ) * (#S : ℝ) := by
    have hnat := sum_sidonWindowCount_eq (M := M) hSN
    have hR : ((∑ x ∈ J, sidonWindowCount S M x : ℕ) : ℝ) = ((M * #S : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    push_cast at hR
    exact hR
  have h_sum_sq :
      ∑ x ∈ J, (sidonWindowCount S M x : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 + (M : ℝ) * (#S : ℝ) := by
    have h_id_nat :
        ∀ x : ℤ, sidonWindowCount S M x ^ 2 =
          sidonWindowCount S M x * (sidonWindowCount S M x - 1) + sidonWindowCount S M x := by
      intro x
      cases sidonWindowCount S M x with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    have h_le_nat : ∑ x ∈ J, sidonWindowCount S M x ^ 2 ≤ M ^ 2 + M * #S := by
      simp_rw [h_id_nat, sum_add_distrib]
      have h1 : ∑ x ∈ J, sidonWindowCount S M x = M * #S := sum_sidonWindowCount_eq (M := M) hSN
      have h2 : ∑ x ∈ J, sidonWindowCount S M x * (sidonWindowCount S M x - 1) ≤ M * (M - 1) :=
        sum_sidonWindowCount_mul_pred_le (M := M) hSN hS
      have hM_sq : M * (M - 1) ≤ M ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_left M (Nat.sub_le M 1)
      omega
    have h_le_real :
        ((∑ x ∈ J, sidonWindowCount S M x ^ 2 : ℕ) : ℝ) ≤ ((M ^ 2 + M * #S : ℕ) : ℝ) := by
      exact_mod_cast h_le_nat
    push_cast at h_le_real
    exact h_le_real
  have h_expand :
      ∑ x ∈ J, ((sidonWindowCount S M x : ℝ) - μ) ^ 2 =
        (∑ x ∈ J, (sidonWindowCount S M x : ℝ) ^ 2) -
          (M : ℝ) ^ 2 * (#S : ℝ) ^ 2 / D := by
    calc
      ∑ x ∈ J, ((sidonWindowCount S M x : ℝ) - μ) ^ 2
        = ∑ x ∈ J, ((sidonWindowCount S M x : ℝ) ^ 2 -
            2 * μ * (sidonWindowCount S M x : ℝ) + μ ^ 2) :=
          sum_congr rfl fun x _ ↦ by ring
      _ = (∑ x ∈ J, (sidonWindowCount S M x : ℝ) ^ 2) -
            2 * μ * (∑ x ∈ J, (sidonWindowCount S M x : ℝ)) + (#J : ℝ) * μ ^ 2 := by
          simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      _ = (∑ x ∈ J, (sidonWindowCount S M x : ℝ) ^ 2) -
            (M : ℝ) ^ 2 * (#S : ℝ) ^ 2 / D := by
          rw [h_sum1, hJ_card]
          dsimp [μ]
          field_simp [hD_ne]
          ring
  change ∑ x ∈ J, ((sidonWindowCount S M x : ℝ) - μ) ^ 2 ≤
    (M : ℝ) ^ 2 + (M : ℝ) * (#S : ℝ) - (M : ℝ) ^ 2 * (#S : ℝ) ^ 2 / D
  linarith

end WindowMoments

section CillerueloTheorem

/-- Every order-connected finite subset `I : Finset ℤ` is either empty or of the form
`Finset.Icc a b` for some integers `a ≤ b`. -/
theorem eq_empty_or_eq_Icc_of_ordConnected {I : Finset ℤ} (hI : (I : Set ℤ).OrdConnected) :
    I = ∅ ∨ ∃ a b : ℤ, a ≤ b ∧ I = Finset.Icc a b := by
  by_cases hne : I.Nonempty
  · refine Or.inr ⟨I.min' hne, I.max' hne, min'_le I _ (max'_mem I hne), ?_⟩
    ext x
    simp only [mem_Icc]
    exact ⟨fun hx ↦ ⟨min'_le I x hx, le_max' I x hx⟩,
      fun ⟨hmin, hmax⟩ ↦ hI.out (min'_mem I hne) (max'_mem I hne) ⟨hmin, hmax⟩⟩
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)

/-- Every closed integer interval `Finset.Icc a b` is order-connected as a subset of `ℤ`. -/
theorem ordConnected_Icc (a b : ℤ) : (Finset.Icc a b : Set ℤ).OrdConnected := by
  rw [Finset.coe_Icc]
  exact Set.ordConnected_Icc

private lemma card_Icc_eq_sub_add_one {a b : ℤ} (hab : a ≤ b + 1) :
    (#(Finset.Icc a b) : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
  have hZ : (#(Finset.Icc a b) : ℤ) = b + 1 - a := Int.card_Icc_of_le a b hab
  have hR : ((#(Finset.Icc a b) : ℤ) : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by exact_mod_cast hZ
  push_cast at hR
  linarith

private lemma sqrt_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  rw [Real.sqrt_le_left (by positivity)]
  have h_sq : (Real.sqrt u + Real.sqrt v) ^ 2 =
      u + v + 2 * (Real.sqrt u * Real.sqrt v) := by
    rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    ring
  rw [h_sq]
  linarith [mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]

private lemma phi_nonneg {N L : ℕ} {S : Finset ℤ} :
    0 ≤ ((N : ℝ) ^ (1 / 4 : ℝ) + (L : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ)) *
      (1 + (max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) *
        (N : ℝ) ^ (1 / 8 : ℝ)) := by
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  refine mul_nonneg ?_ ?_
  · exact add_nonneg (Real.rpow_nonneg hN_nn _)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hN_nn _))
  · exact add_nonneg zero_le_one
      (mul_nonneg (Real.rpow_nonneg (le_max_left _ _) _) (Real.rpow_nonneg hN_nn _))

private lemma ceil_rpow_three_quarters_bounds {N : ℕ} (hN : 1 ≤ N) :
    let M : ℕ := ⌈(N : ℝ) ^ (3 / 4 : ℝ)⌉₊
    1 ≤ M ∧ (N : ℝ) ^ (3 / 4 : ℝ) ≤ (M : ℝ) ∧ (M : ℝ) < 2 * (N : ℝ) ^ (3 / 4 : ℝ) ∧
      (M : ℝ) - 1 < (N : ℝ) ^ (3 / 4 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hr1 : (1 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hM_pos : 1 ≤ ⌈(N : ℝ) ^ (3 / 4 : ℝ)⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have h_le : (N : ℝ) ^ (3 / 4 : ℝ) ≤ (⌈(N : ℝ) ^ (3 / 4 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have h_lt : (⌈(N : ℝ) ^ (3 / 4 : ℝ)⌉₊ : ℝ) < (N : ℝ) ^ (3 / 4 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  exact ⟨hM_pos, h_le, by linarith, by linarith⟩

private lemma sqrt_sidonWindowVariance_le {N : ℕ} (hN : 1 ≤ N) {S : Finset ℤ}
    (hSN : S ⊆ Finset.Icc 1 (N : ℤ)) (hS : Set.IsAddSidon (S : Set ℤ)) :
    let M : ℕ := ⌈(N : ℝ) ^ (3 / 4 : ℝ)⌉₊
    let μ : ℝ := (M * #S : ℝ) / (N + M - 1 : ℝ)
    let δ : ℝ := max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))
    let V : ℝ := (∑ x ∈ Finset.Icc (2 - (M : ℤ)) (N : ℤ),
      ((sidonWindowCount S M x : ℝ) - μ) ^ 2) / (M : ℝ) ^ 2
    0 ≤ V ∧
      Real.sqrt V ≤ Real.sqrt 12 * (N : ℝ) ^ (-1 / 8 : ℝ) *
        (1 + δ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) := by
  intro M μ δ V
  obtain ⟨hM_pos, hM_ge, _, hM_sub⟩ := ceil_rpow_three_quarters_bounds hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := hN_pos.le
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hD_pos : (0 : ℝ) < (N : ℝ) + (M : ℝ) - 1 := by linarith
  have hV_nonneg : 0 ≤ V := div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  have hS_et := card_le_three_mul_rpow_half_of_subset_Icc hN hSN hS
  have hrpow_half_sq : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_nn]
    norm_num
  have hS_sq : (#S : ℝ) ^ 2 ≤ 9 * (N : ℝ) := by
    calc
      (#S : ℝ) ^ 2 ≤ (3 * (N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (#S), Real.rpow_nonneg hN_nn (1 / 2 : ℝ)]
      _ = 9 * ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by ring
      _ = 9 * (N : ℝ) := by rw [hrpow_half_sq]
  have hvar := sum_sidonWindowCount_sub_mean_sq_le hN hM_pos hSN hS
  have hV_div : V ≤ 1 + (#S : ℝ) / (M : ℝ) - (#S : ℝ) ^ 2 / ((N : ℝ) + (M : ℝ) - 1) := by
    dsimp [V, μ]
    rw [div_le_iff₀ (sq_pos_of_pos hM_pos_r)]
    have h_rhs :
        (1 + (#S : ℝ) / (M : ℝ) - (#S : ℝ) ^ 2 / ((N : ℝ) + (M : ℝ) - 1)) * (M : ℝ) ^ 2 =
          (M : ℝ) ^ 2 + (M : ℝ) * (#S : ℝ) -
            (M : ℝ) ^ 2 * (#S : ℝ) ^ 2 / (N + M - 1 : ℝ) := by
      field_simp [hM_pos_r.ne']
    rw [h_rhs]
    exact hvar
  have hV_split :
      1 + (#S : ℝ) / (M : ℝ) - (#S : ℝ) ^ 2 / ((N : ℝ) + (M : ℝ) - 1) =
        (1 - (#S : ℝ) ^ 2 / (N : ℝ)) + (#S : ℝ) / (M : ℝ) +
          (#S : ℝ) ^ 2 * ((M : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) + (M : ℝ) - 1)) := by
    field_simp [hN_pos.ne', hD_pos.ne']
    ring
  have h_term1 : 1 - (#S : ℝ) ^ 2 / (N : ℝ) ≤ 2 * δ := by
    let r : ℝ := (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)
    have h_eq : 1 - (#S : ℝ) ^ 2 / (N : ℝ) = (1 - r) * (1 + r) := by
      have h_id : (1 - r) * (1 + r) = 1 - r ^ 2 := by ring
      rw [h_id]
      dsimp [r]
      rw [div_pow, hrpow_half_sq]
    rw [h_eq]
    by_cases hr1 : 1 ≤ r
    · have h_np : (1 - r) * (1 + r) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith [le_max_left (0 : ℝ) (1 - r)]
    · push Not at hr1
      have hδ_eq : δ = 1 - r := max_eq_right (sub_nonneg.mpr hr1.le)
      nlinarith
  have h_term2 : (#S : ℝ) / (M : ℝ) ≤ 3 * (N : ℝ) ^ (-1 / 4 : ℝ) := by
    have h34_pos : (0 : ℝ) < (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hN_pos _
    calc
      (#S : ℝ) / (M : ℝ) ≤ (3 * (N : ℝ) ^ (1 / 2 : ℝ)) / (N : ℝ) ^ (3 / 4 : ℝ) :=
        div_le_div₀ (by positivity) hS_et h34_pos hM_ge
      _ = 3 * ((N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ (3 / 4 : ℝ)) := by ring
      _ = 3 * (N : ℝ) ^ (-1 / 4 : ℝ) := by rw [← Real.rpow_sub hN_pos]; norm_num
  have h_term3 :
      (#S : ℝ) ^ 2 * ((M : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) + (M : ℝ) - 1)) ≤
        9 * (N : ℝ) ^ (-1 / 4 : ℝ) := by
    have hden_ge : (N : ℝ) ^ 2 ≤ (N : ℝ) * ((N : ℝ) + (M : ℝ) - 1) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith) hN_nn
    have hnum_le : (#S : ℝ) ^ 2 * ((M : ℝ) - 1) ≤ (9 * (N : ℝ)) * (N : ℝ) ^ (3 / 4 : ℝ) :=
      mul_le_mul hS_sq hM_sub.le (by linarith) (by positivity)
    calc
      (#S : ℝ) ^ 2 * ((M : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) + (M : ℝ) - 1))
        ≤ ((9 * (N : ℝ)) * (N : ℝ) ^ (3 / 4 : ℝ)) / (N : ℝ) ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hN_pos) hden_ge
      _ = 9 * ((N : ℝ) ^ (3 / 4 : ℝ) / (N : ℝ) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]
          field_simp [hN_pos.ne']
      _ = 9 * (N : ℝ) ^ (-1 / 4 : ℝ) := by rw [← Real.rpow_sub hN_pos]; norm_num
  have hV_bound : V ≤ 12 * (N : ℝ) ^ (-1 / 4 : ℝ) + 2 * δ := by linarith
  have h_sqrt_main :
      Real.sqrt V ≤ Real.sqrt (12 * (N : ℝ) ^ (-1 / 4 : ℝ)) + Real.sqrt (2 * δ) :=
    (Real.sqrt_le_sqrt hV_bound).trans (sqrt_add_le (by positivity) (by positivity))
  have h_sqrt_12 :
      Real.sqrt (12 * (N : ℝ) ^ (-1 / 4 : ℝ)) = Real.sqrt 12 * (N : ℝ) ^ (-1 / 8 : ℝ) := by
    have h_N : Real.sqrt ((N : ℝ) ^ (-1 / 4 : ℝ)) = (N : ℝ) ^ (-1 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_nn]
      norm_num
    rw [Real.sqrt_mul (by norm_num), h_N]
  have h_sqrt_2d : Real.sqrt (2 * δ) = Real.sqrt 2 * δ ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow δ]
  have h_sqrt2_le : Real.sqrt 2 ≤ Real.sqrt 12 := Real.sqrt_le_sqrt (by norm_num)
  have h_pow_cancel : (N : ℝ) ^ (-1 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) = 1 := by
    rw [← Real.rpow_add hN_pos]
    norm_num
  refine ⟨hV_nonneg, ?_⟩
  calc
    Real.sqrt V ≤ Real.sqrt 12 * (N : ℝ) ^ (-1 / 8 : ℝ) + Real.sqrt 2 * δ ^ (1 / 2 : ℝ) := by
      linarith
    _ ≤ Real.sqrt 12 * (N : ℝ) ^ (-1 / 8 : ℝ) + Real.sqrt 12 * δ ^ (1 / 2 : ℝ) := by gcongr
    _ = Real.sqrt 12 * (N : ℝ) ^ (-1 / 8 : ℝ) *
          (1 + δ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) := by
      calc
        Real.sqrt 12 * (N : ℝ) ^ (-1 / 8 : ℝ) + Real.sqrt 12 * δ ^ (1 / 2 : ℝ)
          = Real.sqrt 12 * (N : ℝ) ^ (-1 / 8 : ℝ) +
              Real.sqrt 12 * ((N : ℝ) ^ (-1 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) *
                δ ^ (1 / 2 : ℝ) := by rw [h_pow_cancel, mul_one]
        _ = Real.sqrt 12 * (N : ℝ) ^ (-1 / 8 : ℝ) *
              (1 + δ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) := by ring

private lemma sum_abs_sidonWindowCount_sub_le {M : ℕ} {S J J' : Finset ℤ}
    (hJ' : J' ⊆ J) (μ V : ℝ)
    (hV : ∑ x ∈ J, ((sidonWindowCount S M x : ℝ) - μ) ^ 2 ≤ (M : ℝ) ^ 2 * V) :
    ∑ x ∈ J', |(sidonWindowCount S M x : ℝ) - μ| ≤
      Real.sqrt (#J' : ℝ) * (M : ℝ) * Real.sqrt V := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq J' (fun _ ↦ (1 : ℝ))
    (fun x ↦ |(sidonWindowCount S M x : ℝ) - μ|)
  have h1 : (∑ x ∈ J', |(sidonWindowCount S M x : ℝ) - μ|) ^ 2 ≤
      (#J' : ℝ) * ((M : ℝ) ^ 2 * V) := by
    calc
      (∑ x ∈ J', |(sidonWindowCount S M x : ℝ) - μ|) ^ 2
        = (∑ x ∈ J', (1 : ℝ) * |(sidonWindowCount S M x : ℝ) - μ|) ^ 2 := by
          simp only [one_mul]
      _ ≤ (∑ _ ∈ J', (1 : ℝ) ^ 2) *
            ∑ x ∈ J', |(sidonWindowCount S M x : ℝ) - μ| ^ 2 := hcs
      _ = (#J' : ℝ) * ∑ x ∈ J', ((sidonWindowCount S M x : ℝ) - μ) ^ 2 := by
          simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs]
      _ ≤ (#J' : ℝ) * ∑ x ∈ J, ((sidonWindowCount S M x : ℝ) - μ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact sum_le_sum_of_subset_of_nonneg hJ' fun _ _ _ ↦ sq_nonneg _
      _ ≤ (#J' : ℝ) * ((M : ℝ) ^ 2 * V) := mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _)
  have h_sqrt := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (sum_nonneg fun _ _ ↦ abs_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg M)] at h_sqrt
  linarith

private lemma card_Icc_le_N {N : ℕ} {a b : ℤ} (ha : 1 ≤ a) (hb : b ≤ (N : ℤ)) :
    #(Finset.Icc a b) ≤ N := by
  have hsub : Finset.Icc a b ⊆ Finset.Icc 1 (N : ℤ) := fun x hx ↦ by
    rw [mem_Icc] at hx ⊢
    omega
  calc
    #(Finset.Icc a b) ≤ #(Finset.Icc (1 : ℤ) (N : ℤ)) := card_le_card hsub
    _ = N := by rw [Int.card_Icc]; omega

private lemma rpow_quarter_le_phi {N L : ℕ} {S : Finset ℤ} :
    (N : ℝ) ^ (1 / 4 : ℝ) ≤
      ((N : ℝ) ^ (1 / 4 : ℝ) + (L : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ)) *
        (1 + (max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) *
          (N : ℝ) ^ (1 / 8 : ℝ)) := by
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h1 : (N : ℝ) ^ (1 / 4 : ℝ) ≤
      (N : ℝ) ^ (1 / 4 : ℝ) + (L : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ) := by
    have h_nn : 0 ≤ (L : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hN_nn _)
    linarith
  have h2 : 1 ≤ 1 + (max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) *
      (N : ℝ) ^ (1 / 8 : ℝ) := by
    have h_nn : 0 ≤ (max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) *
        (N : ℝ) ^ (1 / 8 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (le_max_left _ _) _) (Real.rpow_nonneg hN_nn _)
    linarith
  calc
    (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul h1 h2 zero_le_one (add_nonneg (Real.rpow_nonneg hN_nn _)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hN_nn _)))

private lemma card_inter_Icc_sub_le_of_nonempty {N : ℕ} (hN : 1 ≤ N) {S : Finset ℤ}
    (hSN : S ⊆ Finset.Icc 1 (N : ℤ)) (hS : Set.IsAddSidon (S : Set ℤ)) {a b : ℤ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ (N : ℤ)) :
    let L : ℕ := #(Finset.Icc a b)
    let δ : ℝ := max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))
    let Φ : ℝ := ((N : ℝ) ^ (1 / 4 : ℝ) + (L : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ)) *
      (1 + δ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ))
    (#(S ∩ Finset.Icc a b) : ℝ) - (L : ℝ) * (#S : ℝ) / (N : ℝ) ≤ (6 + Real.sqrt 12) * Φ := by
  intro L δ Φ
  let M : ℕ := ⌈(N : ℝ) ^ (3 / 4 : ℝ)⌉₊
  let μ : ℝ := (M * #S : ℝ) / (N + M - 1 : ℝ)
  let J : Finset ℤ := Finset.Icc (2 - (M : ℤ)) (N : ℤ)
  let Jp : Finset ℤ := Finset.Icc (a - (M : ℤ) + 1) b
  let V : ℝ := (∑ x ∈ J, ((sidonWindowCount S M x : ℝ) - μ) ^ 2) / (M : ℝ) ^ 2
  obtain ⟨hM_pos, _, _, hM_sub⟩ := ceil_rpow_three_quarters_bounds hN
  obtain ⟨_, hV_sqrt⟩ := sqrt_sidonWindowVariance_le hN hSN hS
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := hN_pos.le
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hS_et := card_le_three_mul_rpow_half_of_subset_Icc hN hSN hS
  have hL_real : (L : ℝ) = (b : ℝ) - (a : ℝ) + 1 := card_Icc_eq_sub_add_one (by omega)
  have hL_le_N : L ≤ N := card_Icc_le_N ha hb
  have hJp_sub : Jp ⊆ J := fun x hx ↦ by simp only [Jp, J, mem_Icc] at hx ⊢; omega
  have hJp_card : (#Jp : ℝ) = (L : ℝ) + (M : ℝ) - 1 := by
    have h1 := card_Icc_eq_sub_add_one (a := a - (M : ℤ) + 1) (b := b) (by omega)
    rw [hL_real]
    push_cast at h1 ⊢
    linarith
  have h_double : M * #(S ∩ Finset.Icc a b) ≤ ∑ x ∈ Jp, sidonWindowCount S M x := by
    have h_step :
        ∑ x ∈ Jp, #((S ∩ Finset.Icc a b) ∩ Finset.Icc x (x + (M : ℤ) - 1)) ≤
          ∑ x ∈ Jp, sidonWindowCount S M x :=
      sum_le_sum fun x _ ↦ card_le_card fun s hs ↦ by
        simp only [mem_inter] at hs ⊢; exact ⟨hs.1.1, hs.2⟩
    have h_rw :
        ∑ x ∈ Jp, #((S ∩ Finset.Icc a b) ∩ Finset.Icc x (x + (M : ℤ) - 1)) =
          ∑ x ∈ Jp, ∑ s ∈ S ∩ Finset.Icc a b,
            if x ≤ s ∧ s ≤ x + (M : ℤ) - 1 then 1 else 0 := by
      refine sum_congr rfl fun x _ ↦ ?_
      rw [card_inter_eq_sum_ite]
      refine sum_congr rfl fun s _ ↦ by simp [mem_Icc]
    rw [h_rw, sum_comm] at h_step
    have h_inner :
        ∀ s ∈ S ∩ Finset.Icc a b,
          (∑ x ∈ Jp, if x ≤ s ∧ s ≤ x + (M : ℤ) - 1 then 1 else 0) = M := by
      intro s hs
      have hsI := mem_Icc.mp (mem_inter.mp hs).2
      have hfilt : {x ∈ Jp | x ≤ s ∧ s ≤ x + (M : ℤ) - 1} = Finset.Icc (s - (M : ℤ) + 1) s := by
        ext x; simp only [Jp, mem_filter, mem_Icc]; omega
      rw [← card_filter, hfilt, card_Icc_sub_add_one]
    rw [sum_congr rfl h_inner, sum_const, smul_eq_mul, mul_comm] at h_step
    exact h_step
  have h_double_r :
      (M : ℝ) * (#(S ∩ Finset.Icc a b) : ℝ) ≤ ∑ x ∈ Jp, (sidonWindowCount S M x : ℝ) := by
    have hcast : ((M * #(S ∩ Finset.Icc a b) : ℕ) : ℝ) ≤
        ((∑ x ∈ Jp, sidonWindowCount S M x : ℕ) : ℝ) := by exact_mod_cast h_double
    push_cast at hcast
    exact hcast
  have hV_eq : ∑ x ∈ J, ((sidonWindowCount S M x : ℝ) - μ) ^ 2 ≤ (M : ℝ) ^ 2 * V := by
    dsimp [V]
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hM_pos_r.ne')]
  have h_cs := sum_abs_sidonWindowCount_sub_le hJp_sub μ V hV_eq
  have h_sum_split :
      ∑ x ∈ Jp, (sidonWindowCount S M x : ℝ) ≤
        (#Jp : ℝ) * μ + Real.sqrt (#Jp : ℝ) * (M : ℝ) * Real.sqrt V := by
    calc
      ∑ x ∈ Jp, (sidonWindowCount S M x : ℝ)
        = ∑ x ∈ Jp, (μ + ((sidonWindowCount S M x : ℝ) - μ)) := sum_congr rfl fun _ _ ↦ by ring
      _ = (#Jp : ℝ) * μ + ∑ x ∈ Jp, ((sidonWindowCount S M x : ℝ) - μ) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ (#Jp : ℝ) * μ + ∑ x ∈ Jp, |(sidonWindowCount S M x : ℝ) - μ| := by
          gcongr; exact le_abs_self _
      _ ≤ (#Jp : ℝ) * μ + Real.sqrt (#Jp : ℝ) * (M : ℝ) * Real.sqrt V := by linarith
  have h_div_M :
      (#(S ∩ Finset.Icc a b) : ℝ) - (L : ℝ) * (#S : ℝ) / (N : ℝ) ≤
        (((#Jp : ℝ) / ((N : ℝ) + (M : ℝ) - 1) - (L : ℝ) / (N : ℝ)) * (#S : ℝ)) +
          Real.sqrt (#Jp : ℝ) * Real.sqrt V := by
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos_r.ne'
    have h1 := (div_le_div_iff_of_pos_right hM_pos_r).mpr (h_double_r.trans h_sum_split)
    have h_lhs : (M : ℝ) * (#(S ∩ Finset.Icc a b) : ℝ) / (M : ℝ) =
        (#(S ∩ Finset.Icc a b) : ℝ) := by field_simp [hM_ne]
    have h_rhs : ((#Jp : ℝ) * μ + Real.sqrt (#Jp : ℝ) * (M : ℝ) * Real.sqrt V) / (M : ℝ) =
        (#Jp : ℝ) * (#S : ℝ) / ((N : ℝ) + (M : ℝ) - 1) + Real.sqrt (#Jp : ℝ) * Real.sqrt V := by
      dsimp [μ]; field_simp [hM_ne]
    rw [h_lhs, h_rhs] at h1
    have h_rearr :
        (#Jp : ℝ) * (#S : ℝ) / ((N : ℝ) + (M : ℝ) - 1) - (L : ℝ) * (#S : ℝ) / (N : ℝ) =
          ((#Jp : ℝ) / ((N : ℝ) + (M : ℝ) - 1) - (L : ℝ) / (N : ℝ)) * (#S : ℝ) := by ring
    linarith
  have h_drift :
      (((#Jp : ℝ) / ((N : ℝ) + (M : ℝ) - 1) - (L : ℝ) / (N : ℝ)) * (#S : ℝ)) ≤
        3 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hD_pos : (0 : ℝ) < (N : ℝ) + (M : ℝ) - 1 := by linarith
    have h_alg :
        ((#Jp : ℝ) / ((N : ℝ) + (M : ℝ) - 1) - (L : ℝ) / (N : ℝ)) * (#S : ℝ) =
          (((M : ℝ) - 1) * ((N : ℝ) - (L : ℝ)) * (#S : ℝ)) /
            ((N : ℝ) * ((N : ℝ) + (M : ℝ) - 1)) := by
      rw [hJp_card]; field_simp [hN_pos.ne', hD_pos.ne']; ring
    rw [h_alg]
    have hNL_nn : 0 ≤ (N : ℝ) - (L : ℝ) := by
      have hLN : (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hL_le_N
      linarith
    have hNL_le : (N : ℝ) - (L : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) L]
    have hden_ge : (N : ℝ) ^ 2 ≤ (N : ℝ) * ((N : ℝ) + (M : ℝ) - 1) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hN_nn
    have hnum_le :
        ((M : ℝ) - 1) * ((N : ℝ) - (L : ℝ)) * (#S : ℝ) ≤
          (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) * (3 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul (mul_le_mul hM_sub.le hNL_le hNL_nn (by positivity)) hS_et
        (Nat.cast_nonneg _) (by positivity)
    calc
      (((M : ℝ) - 1) * ((N : ℝ) - (L : ℝ)) * (#S : ℝ)) / ((N : ℝ) * ((N : ℝ) + (M : ℝ) - 1))
        ≤ ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) * (3 * (N : ℝ) ^ (1 / 2 : ℝ))) / (N : ℝ) ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hN_pos) hden_ge
      _ = 3 * ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; field_simp [hN_pos.ne']
      _ = 3 * (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_sub hN_pos]; norm_num
  have h_fluct : Real.sqrt (#Jp : ℝ) * Real.sqrt V ≤ Real.sqrt 12 * Φ := by
    have hJp_le : (#Jp : ℝ) ≤ (L : ℝ) + (N : ℝ) ^ (3 / 4 : ℝ) := by rw [hJp_card]; linarith
    have h_sqrt_Jp : Real.sqrt (#Jp : ℝ) ≤ (L : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (3 / 8 : ℝ) := by
      have h1 := (Real.sqrt_le_sqrt hJp_le).trans
        (sqrt_add_le (Nat.cast_nonneg _) (Real.rpow_nonneg hN_nn _))
      have h_L : Real.sqrt (L : ℝ) = (L : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      have h_N : Real.sqrt ((N : ℝ) ^ (3 / 4 : ℝ)) = (N : ℝ) ^ (3 / 8 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_nn]; norm_num
      linarith
    have h_pow_comb : (N : ℝ) ^ (3 / 8 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have hδ0 : 0 ≤ δ := le_max_left _ _
    calc
      Real.sqrt (#Jp : ℝ) * Real.sqrt V
        ≤ ((L : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (3 / 8 : ℝ)) *
            (Real.sqrt 12 * (N : ℝ) ^ (-1 / 8 : ℝ) *
              (1 + δ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ))) :=
          mul_le_mul h_sqrt_Jp hV_sqrt (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt 12 * Φ := by dsimp [Φ]; rw [← h_pow_comb]; ring
  have h_N_le_Phi : (N : ℝ) ^ (1 / 4 : ℝ) ≤ Φ := rpow_quarter_le_phi
  have h_Phi_nn : 0 ≤ Φ := phi_nonneg
  have h_expand : (6 + Real.sqrt 12) * Φ = 6 * Φ + Real.sqrt 12 * Φ := by ring
  rw [h_expand]
  linarith

private lemma sum_sidonWindowCount_Icc_le {S : Finset ℤ} {M : ℕ} {a b : ℤ} :
    ∑ x ∈ Finset.Icc a (b - (M : ℤ) + 1), sidonWindowCount S M x ≤ M * #(S ∩ Finset.Icc a b) := by
  let Jm : Finset ℤ := Finset.Icc a (b - (M : ℤ) + 1)
  have h_eq :
      ∑ x ∈ Jm, sidonWindowCount S M x =
        ∑ x ∈ Jm, ∑ s ∈ S ∩ Finset.Icc a b,
          if x ≤ s ∧ s ≤ x + (M : ℤ) - 1 then 1 else 0 := by
    refine sum_congr rfl fun x hx ↦ ?_
    have hx_b := mem_Icc.mp hx
    have hW_sub : Finset.Icc x (x + (M : ℤ) - 1) ⊆ Finset.Icc a b := fun s hs ↦ by
      simp only [mem_Icc] at hs ⊢; omega
    have h_inter_eq :
        S ∩ Finset.Icc x (x + (M : ℤ) - 1) =
          (S ∩ Finset.Icc a b) ∩ Finset.Icc x (x + (M : ℤ) - 1) := by
      ext s; simp only [mem_inter]
      exact ⟨fun ⟨hsS, hsW⟩ ↦ ⟨⟨hsS, hW_sub hsW⟩, hsW⟩, fun ⟨⟨hsS, _⟩, hsW⟩ ↦ ⟨hsS, hsW⟩⟩
    rw [sidonWindowCount_def, h_inter_eq, card_inter_eq_sum_ite]
    refine sum_congr rfl fun s _ ↦ by simp [mem_Icc]
  rw [h_eq, sum_comm]
  have h_inner :
      ∀ s ∈ S ∩ Finset.Icc a b,
        (∑ x ∈ Jm, if x ≤ s ∧ s ≤ x + (M : ℤ) - 1 then 1 else 0) ≤ M := by
    intro s _
    rw [← card_filter]
    have hsub : {x ∈ Jm | x ≤ s ∧ s ≤ x + (M : ℤ) - 1} ⊆ Finset.Icc (s - (M : ℤ) + 1) s :=
      fun x hx ↦ by simp only [mem_filter, mem_Icc] at hx ⊢; omega
    exact (card_le_card hsub).trans_eq (card_Icc_sub_add_one s M)
  calc
    ∑ s ∈ S ∩ Finset.Icc a b, ∑ x ∈ Jm, (if x ≤ s ∧ s ≤ x + (M : ℤ) - 1 then 1 else 0)
      ≤ ∑ _ ∈ S ∩ Finset.Icc a b, M := sum_le_sum h_inner
    _ = M * #(S ∩ Finset.Icc a b) := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma sub_card_inter_Icc_le_of_ge_M {N : ℕ} (hN : 1 ≤ N) {S : Finset ℤ}
    (hSN : S ⊆ Finset.Icc 1 (N : ℤ)) (hS : Set.IsAddSidon (S : Set ℤ)) {a b : ℤ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ (N : ℤ))
    (hLM : ⌈(N : ℝ) ^ (3 / 4 : ℝ)⌉₊ ≤ #(Finset.Icc a b)) :
    let L : ℕ := #(Finset.Icc a b)
    let δ : ℝ := max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))
    let Φ : ℝ := ((N : ℝ) ^ (1 / 4 : ℝ) + (L : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ)) *
      (1 + δ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ))
    (L : ℝ) * (#S : ℝ) / (N : ℝ) - (#(S ∩ Finset.Icc a b) : ℝ) ≤ (6 + Real.sqrt 12) * Φ := by
  intro L δ Φ
  let M : ℕ := ⌈(N : ℝ) ^ (3 / 4 : ℝ)⌉₊
  let μ : ℝ := (M * #S : ℝ) / (N + M - 1 : ℝ)
  let J : Finset ℤ := Finset.Icc (2 - (M : ℤ)) (N : ℤ)
  let Jm : Finset ℤ := Finset.Icc a (b - (M : ℤ) + 1)
  let V : ℝ := (∑ x ∈ J, ((sidonWindowCount S M x : ℝ) - μ) ^ 2) / (M : ℝ) ^ 2
  obtain ⟨hM_pos, _, _, hM_sub⟩ := ceil_rpow_three_quarters_bounds hN
  obtain ⟨_, hV_sqrt⟩ := sqrt_sidonWindowVariance_le hN hSN hS
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := hN_pos.le
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hS_et := card_le_three_mul_rpow_half_of_subset_Icc hN hSN hS
  have hL_real : (L : ℝ) = (b : ℝ) - (a : ℝ) + 1 := card_Icc_eq_sub_add_one (by omega)
  have hL_le_N : L ≤ N := card_Icc_le_N ha hb
  have hL_ge_M_z : (M : ℤ) ≤ b - a + 1 := by
    have hZ := Int.card_Icc_of_le a b (by omega)
    have hLM_z : (M : ℤ) ≤ (L : ℤ) := by exact_mod_cast hLM
    dsimp [L] at hLM_z; omega
  have hJm_sub : Jm ⊆ J := fun x hx ↦ by simp only [Jm, J, mem_Icc] at hx ⊢; omega
  have hJm_card : (#Jm : ℝ) = (L : ℝ) - (M : ℝ) + 1 := by
    have h1 := card_Icc_eq_sub_add_one (a := a) (b := b - (M : ℤ) + 1) (by omega)
    rw [hL_real]; push_cast at h1 ⊢; linarith
  have h_double_r :
      ∑ x ∈ Jm, (sidonWindowCount S M x : ℝ) ≤ (M : ℝ) * (#(S ∩ Finset.Icc a b) : ℝ) := by
    have hcast : ((∑ x ∈ Jm, sidonWindowCount S M x : ℕ) : ℝ) ≤
        ((M * #(S ∩ Finset.Icc a b) : ℕ) : ℝ) := by
      exact_mod_cast sum_sidonWindowCount_Icc_le (S := S) (M := M) (a := a) (b := b)
    push_cast at hcast; exact hcast
  have hV_eq : ∑ x ∈ J, ((sidonWindowCount S M x : ℝ) - μ) ^ 2 ≤ (M : ℝ) ^ 2 * V := by
    dsimp [V]; rw [mul_div_cancel₀ _ (pow_ne_zero 2 hM_pos_r.ne')]
  have h_cs := sum_abs_sidonWindowCount_sub_le hJm_sub μ V hV_eq
  have h_sum_split :
      (#Jm : ℝ) * μ - Real.sqrt (#Jm : ℝ) * (M : ℝ) * Real.sqrt V ≤
        ∑ x ∈ Jm, (sidonWindowCount S M x : ℝ) := by
    have h_abs_sum :
        ∑ x ∈ Jm, (μ - (sidonWindowCount S M x : ℝ)) ≤
          Real.sqrt (#Jm : ℝ) * (M : ℝ) * Real.sqrt V := by
      calc ∑ x ∈ Jm, (μ - (sidonWindowCount S M x : ℝ))
          ≤ ∑ x ∈ Jm, |μ - (sidonWindowCount S M x : ℝ)| := sum_le_sum fun _ _ ↦ le_abs_self _
        _ = ∑ x ∈ Jm, |(sidonWindowCount S M x : ℝ) - μ| :=
            sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
        _ ≤ Real.sqrt (#Jm : ℝ) * (M : ℝ) * Real.sqrt V := h_cs
    have h_id : ∑ x ∈ Jm, (μ - (sidonWindowCount S M x : ℝ)) =
        (#Jm : ℝ) * μ - ∑ x ∈ Jm, (sidonWindowCount S M x : ℝ) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith
  have h_div_M :
      (L : ℝ) * (#S : ℝ) / (N : ℝ) - (#(S ∩ Finset.Icc a b) : ℝ) ≤
        ((L : ℝ) / (N : ℝ) - (#Jm : ℝ) / ((N : ℝ) + (M : ℝ) - 1)) * (#S : ℝ) +
          Real.sqrt (#Jm : ℝ) * Real.sqrt V := by
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos_r.ne'
    have h1 := (div_le_div_iff_of_pos_right hM_pos_r).mpr (h_sum_split.trans h_double_r)
    have h_lhs : ((#Jm : ℝ) * μ - Real.sqrt (#Jm : ℝ) * (M : ℝ) * Real.sqrt V) / (M : ℝ) =
        (#Jm : ℝ) * (#S : ℝ) / ((N : ℝ) + (M : ℝ) - 1) - Real.sqrt (#Jm : ℝ) * Real.sqrt V := by
      dsimp [μ]; field_simp [hM_ne]
    have h_rhs : (M : ℝ) * (#(S ∩ Finset.Icc a b) : ℝ) / (M : ℝ) =
        (#(S ∩ Finset.Icc a b) : ℝ) := by field_simp [hM_ne]
    rw [h_lhs, h_rhs] at h1
    have h_rearr :
        (L : ℝ) * (#S : ℝ) / (N : ℝ) - (#Jm : ℝ) * (#S : ℝ) / ((N : ℝ) + (M : ℝ) - 1) =
          ((L : ℝ) / (N : ℝ) - (#Jm : ℝ) / ((N : ℝ) + (M : ℝ) - 1)) * (#S : ℝ) := by ring
    linarith
  have h_drift :
      ((L : ℝ) / (N : ℝ) - (#Jm : ℝ) / ((N : ℝ) + (M : ℝ) - 1)) * (#S : ℝ) ≤
        6 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hD_pos : (0 : ℝ) < (N : ℝ) + (M : ℝ) - 1 := by linarith
    have h_alg :
        ((L : ℝ) / (N : ℝ) - (#Jm : ℝ) / ((N : ℝ) + (M : ℝ) - 1)) * (#S : ℝ) =
          (((M : ℝ) - 1) * ((N : ℝ) + (L : ℝ)) * (#S : ℝ)) /
            ((N : ℝ) * ((N : ℝ) + (M : ℝ) - 1)) := by
      rw [hJm_card]; field_simp [hN_pos.ne', hD_pos.ne']; ring
    rw [h_alg]
    have hNL_le : (N : ℝ) + (L : ℝ) ≤ 2 * (N : ℝ) := by
      have hLN : (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hL_le_N
      linarith
    have hden_ge : (N : ℝ) ^ 2 ≤ (N : ℝ) * ((N : ℝ) + (M : ℝ) - 1) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hN_nn
    have hnum_le :
        ((M : ℝ) - 1) * ((N : ℝ) + (L : ℝ)) * (#S : ℝ) ≤
          (N : ℝ) ^ (3 / 4 : ℝ) * (2 * (N : ℝ)) * (3 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul (mul_le_mul hM_sub.le hNL_le (by positivity) (by positivity)) hS_et
        (Nat.cast_nonneg _) (by positivity)
    calc (((M : ℝ) - 1) * ((N : ℝ) + (L : ℝ)) * (#S : ℝ)) / ((N : ℝ) * ((N : ℝ) + (M : ℝ) - 1))
        ≤ ((N : ℝ) ^ (3 / 4 : ℝ) * (2 * (N : ℝ)) * (3 * (N : ℝ) ^ (1 / 2 : ℝ))) / (N : ℝ) ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hN_pos) hden_ge
      _ = 6 * ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; field_simp [hN_pos.ne']; ring
      _ = 6 * (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_sub hN_pos]; norm_num
  have h_fluct : Real.sqrt (#Jm : ℝ) * Real.sqrt V ≤ Real.sqrt 12 * Φ := by
    have hJm_le : (#Jm : ℝ) ≤ (L : ℝ) := by rw [hJm_card]; linarith
    have h_sqrt_Jm : Real.sqrt (#Jm : ℝ) ≤ (L : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hJm_le
    have h_term1 : (L : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ) ≤
        (N : ℝ) ^ (1 / 4 : ℝ) + (L : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ) := by
      linarith [Real.rpow_nonneg hN_nn (1 / 4 : ℝ)]
    have hδ0 : 0 ≤ δ := le_max_left _ _
    have h_fac_pos : 0 ≤ 1 + δ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by positivity
    calc Real.sqrt (#Jm : ℝ) * Real.sqrt V
        ≤ (L : ℝ) ^ (1 / 2 : ℝ) * (Real.sqrt 12 * (N : ℝ) ^ (-1 / 8 : ℝ) *
            (1 + δ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ))) :=
          mul_le_mul h_sqrt_Jm hV_sqrt (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt 12 * (((L : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ)) *
            (1 + δ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ))) := by ring
      _ ≤ Real.sqrt 12 * Φ := by
          dsimp [Φ]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h_term1 h_fac_pos) (Real.sqrt_nonneg _)
  have h_N_le_Phi : (N : ℝ) ^ (1 / 4 : ℝ) ≤ Φ := rpow_quarter_le_phi
  have h_expand : (6 + Real.sqrt 12) * Φ = 6 * Φ + Real.sqrt 12 * Φ := by ring
  rw [h_expand]
  linarith

private lemma sub_card_inter_Icc_le_of_nonempty {N : ℕ} (hN : 1 ≤ N) {S : Finset ℤ}
    (hSN : S ⊆ Finset.Icc 1 (N : ℤ)) (hS : Set.IsAddSidon (S : Set ℤ)) {a b : ℤ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ (N : ℤ)) :
    let L : ℕ := #(Finset.Icc a b)
    let δ : ℝ := max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))
    let Φ : ℝ := ((N : ℝ) ^ (1 / 4 : ℝ) + (L : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ)) *
      (1 + δ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ))
    (L : ℝ) * (#S : ℝ) / (N : ℝ) - (#(S ∩ Finset.Icc a b) : ℝ) ≤ (6 + Real.sqrt 12) * Φ := by
  intro L δ Φ
  let M : ℕ := ⌈(N : ℝ) ^ (3 / 4 : ℝ)⌉₊
  obtain ⟨_, _, hM_lt2, _⟩ := ceil_rpow_three_quarters_bounds hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := hN_pos.le
  have hS_et := card_le_three_mul_rpow_half_of_subset_Icc hN hSN hS
  have h_N_le_Phi : (N : ℝ) ^ (1 / 4 : ℝ) ≤ Φ := rpow_quarter_le_phi
  have h_Phi_nn : 0 ≤ Φ := phi_nonneg
  have h_expand : (6 + Real.sqrt 12) * Φ = 6 * Φ + Real.sqrt 12 * Φ := by ring
  by_cases hLM : L < M
  · have hLM_r : (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast hLM.le
    calc
      (L : ℝ) * (#S : ℝ) / (N : ℝ) - (#(S ∩ Finset.Icc a b) : ℝ)
        ≤ (L : ℝ) * (#S : ℝ) / (N : ℝ) := by linarith
      _ ≤ (2 * (N : ℝ) ^ (3 / 4 : ℝ)) * (3 * (N : ℝ) ^ (1 / 2 : ℝ)) / (N : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hN_nn
          exact mul_le_mul (hLM_r.trans hM_lt2.le) hS_et (Nat.cast_nonneg _) (by positivity)
      _ = 6 * ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 6 * (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_sub hN_pos]; norm_num
      _ ≤ (6 + Real.sqrt 12) * Φ := by
          rw [h_expand]
          linarith [mul_nonneg (Real.sqrt_nonneg 12) h_Phi_nn]
  · exact sub_card_inter_Icc_le_of_ge_M hN hSN hS ha hab hb (not_lt.mp hLM)

/-- **Cilleruelo's interval equidistribution theorem on closed intervals `Finset.Icc a b`**:
for `1 ≤ N`, any additive Sidon set `S ⊆ Finset.Icc 1 (N : ℤ)`, and any closed integer interval
`Finset.Icc a b ⊆ Finset.Icc 1 (N : ℤ)`, the discrepancy between `#(S ∩ Finset.Icc a b)` and
`#(Finset.Icc a b) * #S / N` is bounded with explicit constant `6 + Real.sqrt 12`. -/
theorem abs_card_inter_Icc_sub_le {N : ℕ} (hN : 1 ≤ N) {S : Finset ℤ}
    (hSN : S ⊆ Finset.Icc 1 (N : ℤ)) (hS : Set.IsAddSidon (S : Set ℤ)) {a b : ℤ}
    (hI : Finset.Icc a b ⊆ Finset.Icc 1 (N : ℤ)) :
    |(#(S ∩ Finset.Icc a b) : ℝ) - (#(Finset.Icc a b) : ℝ) * (#S : ℝ) / (N : ℝ)| ≤
      (6 + Real.sqrt 12) *
        ((N : ℝ) ^ (1 / 4 : ℝ) +
          (#(Finset.Icc a b) : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ)) *
        (1 + (max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) *
          (N : ℝ) ^ (1 / 8 : ℝ)) := by
  by_cases hab : a ≤ b
  · have ha : 1 ≤ a := (mem_Icc.mp (hI (mem_Icc.mpr ⟨le_rfl, hab⟩))).1
    have hb : b ≤ (N : ℤ) := (mem_Icc.mp (hI (mem_Icc.mpr ⟨hab, le_rfl⟩))).2
    have h_up := card_inter_Icc_sub_le_of_nonempty hN hSN hS ha hab hb
    have h_lo := sub_card_inter_Icc_le_of_nonempty hN hSN hS ha hab hb
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · have h_empty : Finset.Icc a b = ∅ := Icc_eq_empty hab
    rw [h_empty, inter_empty, card_empty]
    simp only [CharP.cast_eq_zero, zero_mul, zero_div, sub_zero, abs_zero]
    rw [mul_assoc]
    exact mul_nonneg (by positivity) (by simpa using phi_nonneg (N := N) (L := 0) (S := S))

/-- **Cilleruelo's interval equidistribution theorem**: there exists an absolute constant `C > 0`
such that for every `1 ≤ N`, every additive Sidon set `S ⊆ Finset.Icc 1 (N : ℤ)`, and every
order-connected subinterval `I ⊆ Finset.Icc 1 (N : ℤ)`, the discrepancy
`|( #(S ∩ I) : ℝ) - (#I : ℝ) * (#S : ℝ) / (N : ℝ)|` is at most `C` times
`((N : ℝ) ^ (1 / 4 : ℝ) + (#I : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ))` times
`(1 + (max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) *`
`(N : ℝ) ^ (1 / 8 : ℝ))`. -/
theorem exists_cilleruelo_interval_discrepancy :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ {S I : Finset ℤ},
      S ⊆ Finset.Icc 1 (N : ℤ) → Set.IsAddSidon (S : Set ℤ) →
      I ⊆ Finset.Icc 1 (N : ℤ) → (I : Set ℤ).OrdConnected →
      |(#(S ∩ I) : ℝ) - (#I : ℝ) * (#S : ℝ) / (N : ℝ)| ≤
        C * ((N : ℝ) ^ (1 / 4 : ℝ) + (#I : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ)) *
          (1 + (max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) *
            (N : ℝ) ^ (1 / 8 : ℝ)) := by
  refine ⟨6 + Real.sqrt 12, by positivity, ?_⟩
  intro N hN S I hSN hS hIN hIord
  rcases eq_empty_or_eq_Icc_of_ordConnected hIord with rfl | ⟨a, b, _, rfl⟩
  · simp only [inter_empty, card_empty, CharP.cast_eq_zero, zero_mul, zero_div, sub_zero,
      abs_zero]
    rw [mul_assoc]
    exact mul_nonneg (by positivity) (by simpa using phi_nonneg (N := N) (L := 0) (S := S))
  · exact abs_card_inter_Icc_sub_le hN hSN hS hIN

end CillerueloTheorem

section ShortIntervalAndSharpness

/-- **Short-interval bound**: there exists an absolute constant `C > 0` such that for every
`1 ≤ N`, every additive Sidon set `S ⊆ Finset.Icc 1 (N : ℤ)`, and every order-connected interval
`I ⊆ Finset.Icc 1 (N : ℤ)` with `(#I : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ)`, `(#(S ∩ I) : ℝ)` is at most
`C * ((N : ℝ) ^ (1 / 4 : ℝ) + |1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)| ^ (1 / 2 : ℝ) *`
`(N : ℝ) ^ (3 / 8 : ℝ))`. -/
theorem exists_cilleruelo_short_interval_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ {S I : Finset ℤ},
      S ⊆ Finset.Icc 1 (N : ℤ) → Set.IsAddSidon (S : Set ℤ) →
      I ⊆ Finset.Icc 1 (N : ℤ) → (I : Set ℤ).OrdConnected →
      (#I : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) →
      (#(S ∩ I) : ℝ) ≤
        C * ((N : ℝ) ^ (1 / 4 : ℝ) +
          |1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)| ^ (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_cilleruelo_interval_discrepancy
  refine ⟨2 * C₀ + 3, by linarith, ?_⟩
  intro N hN S I hSN hS hIN hIord hIL
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := hN_pos.le
  have hS_et := card_le_three_mul_rpow_half_of_subset_Icc hN hSN hS
  have hI_term : (#I : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (#I : ℝ) ^ (1 / 2 : ℝ) ≤ ((N : ℝ) ^ (3 / 4 : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hIL (by norm_num)
    have h2 : ((N : ℝ) ^ (3 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ) =
        (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul hN_nn, ← Real.rpow_add hN_pos]; norm_num
    calc
      (#I : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ)
        ≤ ((N : ℝ) ^ (3 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN_nn _)
      _ = (N : ℝ) ^ (1 / 4 : ℝ) := h2
  have h_mean : (#I : ℝ) * (#S : ℝ) / (N : ℝ) ≤ 3 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      (#I : ℝ) * (#S : ℝ) / (N : ℝ)
        ≤ ((N : ℝ) ^ (3 / 4 : ℝ) * (3 * (N : ℝ) ^ (1 / 2 : ℝ))) / (N : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hN_nn
          exact mul_le_mul hIL hS_et (Nat.cast_nonneg _) (Real.rpow_nonneg hN_nn _)
      _ = 3 * ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 3 * (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_sub hN_pos]; norm_num
  have h_max_le :
      (max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) ≤
        |1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)| ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (le_max_left _ _) (max_le (abs_nonneg _) (le_abs_self _)) (by norm_num)
  have h_disc := hC₀ hN hSN hS hIN hIord
  have h_main :
      (#(S ∩ I) : ℝ) ≤
        (#I : ℝ) * (#S : ℝ) / (N : ℝ) + |(#(S ∩ I) : ℝ) - (#I : ℝ) * (#S : ℝ) / (N : ℝ)| := by
    linarith [le_abs_self ((#(S ∩ I) : ℝ) - (#I : ℝ) * (#S : ℝ) / (N : ℝ))]
  have h_disc_bound :
      |(#(S ∩ I) : ℝ) - (#I : ℝ) * (#S : ℝ) / (N : ℝ)| ≤
        2 * C₀ * (N : ℝ) ^ (1 / 4 : ℝ) +
          2 * C₀ * |1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)| ^ (1 / 2 : ℝ) *
            (N : ℝ) ^ (3 / 8 : ℝ) := by
    have h_mul1 :
        (N : ℝ) ^ (1 / 4 : ℝ) + (#I : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ) ≤
          2 * (N : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have h_mul2 :
        1 + (max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) *
            (N : ℝ) ^ (1 / 8 : ℝ) ≤
          1 + |1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)| ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by
      gcongr
    have h_prod :
        C₀ * ((N : ℝ) ^ (1 / 4 : ℝ) + (#I : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ)) *
            (1 + (max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) *
              (N : ℝ) ^ (1 / 8 : ℝ)) ≤
          C₀ * (2 * (N : ℝ) ^ (1 / 4 : ℝ)) *
            (1 + |1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)| ^ (1 / 2 : ℝ) *
              (N : ℝ) ^ (1 / 8 : ℝ)) := by gcongr
    have h_pow_38 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) = (N : ℝ) ^ (3 / 8 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    calc
      |(#(S ∩ I) : ℝ) - (#I : ℝ) * (#S : ℝ) / (N : ℝ)|
        ≤ C₀ * (2 * (N : ℝ) ^ (1 / 4 : ℝ)) *
            (1 + |1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)| ^ (1 / 2 : ℝ) *
              (N : ℝ) ^ (1 / 8 : ℝ)) := h_disc.trans h_prod
      _ = 2 * C₀ * (N : ℝ) ^ (1 / 4 : ℝ) +
            2 * C₀ * |1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)| ^ (1 / 2 : ℝ) *
              ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ = 2 * C₀ * (N : ℝ) ^ (1 / 4 : ℝ) +
            2 * C₀ * |1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)| ^ (1 / 2 : ℝ) *
              (N : ℝ) ^ (3 / 8 : ℝ) := by rw [h_pow_38]
  have h_nn :
      0 ≤ |1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)| ^ (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ) := by
    positivity
  nlinarith

/-- For `9 ≤ N`, the prefix interval `Finset.Icc (1 : ℤ) (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℤ)` is not
an additive Sidon set in `ℤ`. -/
theorem not_isAddSidon_Icc_one_floor_rpow_half {N : ℕ} (hN : 9 ≤ N) :
    ¬ Set.IsAddSidon (Finset.Icc (1 : ℤ) (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℤ) : Set ℤ) := by
  have h9 : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h3_le : (3 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h9_eq : (3 : ℝ) = (9 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9_eq]
    exact Real.rpow_le_rpow (by norm_num) h9 (by norm_num)
  have hk3 : 3 ≤ ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ := Nat.le_floor h3_le
  intro hS
  have h1 : (1 : ℤ) ∈ (Finset.Icc (1 : ℤ) (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℤ) : Set ℤ) := by
    simp only [mem_coe, mem_Icc]; omega
  have h2 : (2 : ℤ) ∈ (Finset.Icc (1 : ℤ) (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℤ) : Set ℤ) := by
    simp only [mem_coe, mem_Icc]; omega
  have h3 : (3 : ℤ) ∈ (Finset.Icc (1 : ℤ) (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℤ) : Set ℤ) := by
    simp only [mem_coe, mem_Icc]; omega
  rcases (Set.isAddSidon_iff.mp hS) h1 h3 h2 h2 (by norm_num : (1 : ℤ) + 3 = 2 + 2) with
    ⟨h12, _⟩ | ⟨h12, _⟩ <;> omega

/-- For `1 ≤ N`, the prefix interval `Finset.Icc (1 : ℤ) (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℤ)` is
contained in `Finset.Icc 1 (N : ℤ)`. -/
theorem Icc_one_floor_rpow_half_subset {N : ℕ} (hN : 1 ≤ N) :
    Finset.Icc (1 : ℤ) (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℤ) ⊆ Finset.Icc 1 (N : ℤ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h_le : (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans
      ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _))
  have hk_le : ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ ≤ N := by exact_mod_cast h_le
  intro x hx
  simp only [mem_Icc] at hx ⊢
  omega

/-- For `1 ≤ N`, the prefix interval `Finset.Icc (1 : ℤ) (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℤ)` has
cardinality at most `(N : ℝ) ^ (3 / 4 : ℝ)`. -/
theorem card_Icc_one_floor_rpow_half_le_rpow_three_quarters {N : ℕ} (hN : 1 ≤ N) :
    (#(Finset.Icc (1 : ℤ) (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℤ)) : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcard :
      #(Finset.Icc (1 : ℤ) (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℤ)) = ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ := by
    rw [Int.card_Icc]; omega
  rw [hcard]
  exact (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))

/-- **Non-Sidon sharpness**: for every `C > 0` and every `N : ℕ` with
`max 9 ((16 * C) ^ 4) < (N : ℝ)`, the prefix interval
`S := Finset.Icc (1 : ℤ) (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℤ)` is an order-connected subset of
`Finset.Icc 1 (N : ℤ)` of cardinality at most `(N : ℝ) ^ (3 / 4 : ℝ)` that is not an additive
Sidon set and strictly violates both Cilleruelo's interval discrepancy bound and the
short-interval bound for the pair `(S, S)`. -/
theorem cilleruelo_nonSidon_sharpness {C : ℝ} (hC : 0 < C) {N : ℕ}
    (hN : max 9 ((16 * C) ^ 4) < (N : ℝ)) :
    let S : Finset ℤ := Finset.Icc 1 (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℤ)
    ¬ Set.IsAddSidon (S : Set ℤ) ∧
      S ⊆ Finset.Icc 1 (N : ℤ) ∧
      (S : Set ℤ).OrdConnected ∧
      (#S : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) ∧
      C * ((N : ℝ) ^ (1 / 4 : ℝ) + (#S : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ)) *
        (1 + (max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) *
          (N : ℝ) ^ (1 / 8 : ℝ)) <
        |(#(S ∩ S) : ℝ) - (#S : ℝ) * (#S : ℝ) / (N : ℝ)| ∧
      C * ((N : ℝ) ^ (1 / 4 : ℝ) +
        |1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)| ^ (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ)) <
        (#(S ∩ S) : ℝ) := by
  intro S
  have h9_lt : (9 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have h16C_lt : (16 * C) ^ 4 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hN9 : 9 ≤ N := by exact_mod_cast h9_lt.le
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := hN_pos.le
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  refine ⟨not_isAddSidon_Icc_one_floor_rpow_half hN9, Icc_one_floor_rpow_half_subset hN1,
    ordConnected_Icc _ _, card_Icc_one_floor_rpow_half_le_rpow_three_quarters hN1, ?_⟩
  let k : ℕ := ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊
  have hk_card : #S = k := by dsimp [S, k]; rw [Int.card_Icc]; omega
  have hk_le : (k : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Nat.floor_le (Real.rpow_nonneg hN_nn _)
  have hk_gt : (N : ℝ) ^ (1 / 2 : ℝ) - 1 < (k : ℝ) := by
    linarith [Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 2 : ℝ))]
  have h3_le : (3 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h9_eq : (3 : ℝ) = (9 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9_eq]
    exact Real.rpow_le_rpow (by norm_num) h9_lt.le (by norm_num)
  have hk_half : 1 / 2 * (N : ℝ) ^ (1 / 2 : ℝ) < (k : ℝ) := by linarith
  have hk_div_N : (k : ℝ) / (N : ℝ) ≤ 1 / 3 := by
    have h_sq : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_nn]; norm_num
    have h3_mul : 3 * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by nlinarith
    rw [div_le_iff₀ hN_pos]
    linarith
  have h_one_sub : 1 / 2 < 1 - (k : ℝ) / (N : ℝ) := by linarith
  have h_lhs1 : 1 / 4 * (N : ℝ) ^ (1 / 2 : ℝ) <
      |(#(S ∩ S) : ℝ) - (#S : ℝ) * (#S : ℝ) / (N : ℝ)| := by
    rw [inter_self, hk_card]
    have h_alg : (k : ℝ) - (k : ℝ) * (k : ℝ) / (N : ℝ) = (k : ℝ) * (1 - (k : ℝ) / (N : ℝ)) := by
      ring
    have h_prod : 1 / 4 * (N : ℝ) ^ (1 / 2 : ℝ) < (k : ℝ) * (1 - (k : ℝ) / (N : ℝ)) := by
      calc
        1 / 4 * (N : ℝ) ^ (1 / 2 : ℝ) = (1 / 2 * (N : ℝ) ^ (1 / 2 : ℝ)) * (1 / 2) := by ring
        _ < (k : ℝ) * (1 - (k : ℝ) / (N : ℝ)) :=
            mul_lt_mul' hk_half.le h_one_sub (by norm_num) (by linarith)
    exact h_prod.trans_le (h_alg ▸ le_abs_self _)
  have h_lhs2 : 1 / 4 * (N : ℝ) ^ (1 / 2 : ℝ) < (#(S ∩ S) : ℝ) := by
    rw [inter_self, hk_card]; linarith
  have h_diff_nn : 0 ≤ 1 - (k : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h_pos_half : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := by linarith
    rw [sub_nonneg, div_le_one h_pos_half]
    exact hk_le
  have h_diff_le : 1 - (k : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (-1 / 2 : ℝ) := by
    have h_pos_half : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := by linarith
    have h_eq : 1 - (k : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ) =
        ((N : ℝ) ^ (1 / 2 : ℝ) - (k : ℝ)) / (N : ℝ) ^ (1 / 2 : ℝ) := by
      field_simp [h_pos_half.ne']
    have h_inv : 1 / (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [one_div, ← Real.rpow_neg hN_nn]
      norm_num
    rw [h_eq, ← h_inv]
    exact div_le_div_of_nonneg_right (by linarith) h_pos_half.le
  have h_max_pow :
      (max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) ≤
        (N : ℝ) ^ (-1 / 4 : ℝ) := by
    rw [hk_card, max_eq_right h_diff_nn]
    calc
      (1 - (k : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ ((N : ℝ) ^ (-1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow h_diff_nn h_diff_le (by norm_num)
      _ = (N : ℝ) ^ (-1 / 4 : ℝ) := by rw [← Real.rpow_mul hN_nn]; norm_num
  have h_abs_pow :
      |1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)| ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (-1 / 4 : ℝ) := by
    rw [hk_card, abs_of_nonneg h_diff_nn]
    rw [hk_card, max_eq_right h_diff_nn] at h_max_pow
    exact h_max_pow
  have hS_half : (#S : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hk_card]
    calc
      (k : ℝ) ^ (1 / 2 : ℝ) ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hk_le (by norm_num)
      _ = (N : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hN_nn]; norm_num
  have h18_le : (N : ℝ) ^ (1 / 8 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num)
  have hm18_le : (N : ℝ) ^ (-1 / 8 : ℝ) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num : (-1 / 8 : ℝ) ≤ 0)
  have h16C_rpow : 16 * C < (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h_eq : 16 * C = ((16 * C) ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h_eq]
    exact Real.rpow_lt_rpow (by positivity) h16C_lt (by norm_num)
  have h4C_lt : 4 * C * (N : ℝ) ^ (1 / 4 : ℝ) < 1 / 4 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h_sq : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    calc
      4 * C * (N : ℝ) ^ (1 / 4 : ℝ) = (1 / 4 * (16 * C)) * (N : ℝ) ^ (1 / 4 : ℝ) := by ring
      _ < (1 / 4 * (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) := by nlinarith
      _ = 1 / 4 * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [mul_assoc, h_sq]
  have h_rhs1 :
      C * ((N : ℝ) ^ (1 / 4 : ℝ) + (#S : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ)) *
          (1 + (max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) *
            (N : ℝ) ^ (1 / 8 : ℝ)) ≤
        4 * C * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h_f1 : (#S : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      calc
        (#S : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ)
          ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right hS_half (Real.rpow_nonneg hN_nn _)
        _ = (N : ℝ) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    have h_f2 :
        (max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) *
            (N : ℝ) ^ (1 / 8 : ℝ) ≤
          (N : ℝ) ^ (-1 / 8 : ℝ) := by
      calc
        (max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) *
            (N : ℝ) ^ (1 / 8 : ℝ)
          ≤ (N : ℝ) ^ (-1 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right h_max_pow (Real.rpow_nonneg hN_nn _)
        _ = (N : ℝ) ^ (-1 / 8 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    have h_b1 : (N : ℝ) ^ (1 / 4 : ℝ) + (#S : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ) ≤
        2 * (N : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have h_b2 :
        1 + (max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) *
            (N : ℝ) ^ (1 / 8 : ℝ) ≤
          2 := by linarith
    calc
      C * ((N : ℝ) ^ (1 / 4 : ℝ) + (#S : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ)) *
          (1 + (max (0 : ℝ) (1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) *
            (N : ℝ) ^ (1 / 8 : ℝ))
        ≤ C * (2 * (N : ℝ) ^ (1 / 4 : ℝ)) * 2 := by gcongr
      _ = 4 * C * (N : ℝ) ^ (1 / 4 : ℝ) := by ring
  have h_rhs2 :
      C * ((N : ℝ) ^ (1 / 4 : ℝ) +
          |1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)| ^ (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ)) ≤
        4 * C * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h_f3 :
        |1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)| ^ (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ) ≤
          (N : ℝ) ^ (1 / 8 : ℝ) := by
      calc
        |1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)| ^ (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ)
          ≤ (N : ℝ) ^ (-1 / 4 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right h_abs_pow (Real.rpow_nonneg hN_nn _)
        _ = (N : ℝ) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    calc
      C * ((N : ℝ) ^ (1 / 4 : ℝ) +
          |1 - (#S : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)| ^ (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ))
        ≤ C * (2 * (N : ℝ) ^ (1 / 4 : ℝ)) := by gcongr; linarith
      _ ≤ 4 * C * (N : ℝ) ^ (1 / 4 : ℝ) := by nlinarith
  exact ⟨lt_of_le_of_lt h_rhs1 (lt_trans h4C_lt h_lhs1),
    lt_of_le_of_lt h_rhs2 (lt_trans h4C_lt h_lhs2)⟩

end ShortIntervalAndSharpness

end PaperLib.Finset
