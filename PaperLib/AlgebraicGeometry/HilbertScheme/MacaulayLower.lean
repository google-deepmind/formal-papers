/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayBound.LexSegment
public import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayCascade

import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayBound.Compression

/-!
# Lower Green and Dual-Lower Macaulay Operators and Strongly Stable Sets

This module develops the combinatorial lower Macaulay operators and the strongly stable monomial
compression estimate underlying Green's hyperplane restriction theorem under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Green's lower operator and dual-lower Macaulay operator (`PaperLib.Nat`)**:
   the lower Green operator $c_{\langle d \rangle} = \sum_{i = 1}^d \binom{a_i - 1}{i}$
   (`PaperLib.Nat.macaulayLowerGreen`) and the dual-lower operator
   $A^{-\langle n \rangle} = \sum_{i = 2}^n \binom{b_i - 1}{i - 1}$
   (`PaperLib.Nat.macaulayLowerDual`), with `@[simp, grind =]`, cascade-evaluation, monotonicity,
   and Pascal-decomposition APIs, the Gao--Ng complementary binomial identity
   (`PaperLib.Nat.macaulayLowerDual_add_macaulayLowerGreen`), the Faran-type inverse identity
   (`PaperLib.Nat.macaulayLowerDual_macaulayUpper`), unit-step growth
   (`PaperLib.Nat.macaulayLowerGreen_succ_le`), the Green--Macaulay shift identities
   (`PaperLib.Nat.add_macaulayUpper_macaulayLowerGreen`), the sliced sum inequality
   (`PaperLib.Nat.macaulaySumBound`), the upper-to-lower step identities
   (`PaperLib.Nat.macaulayLowerGreen_macaulayUpper_add`,
   `PaperLib.Nat.macaulayLowerGreen_macaulayUpper_succ`), and the Green--Macaulay inductive
   numerical inequality (`PaperLib.Nat.le_macaulayLowerGreen_add`).
2. **Strongly stable monomial sets and combinatorial Green bound (`PaperLib.MvPolynomial`)**:
   the strongly stable (characteristic-zero Borel-fixed) degree-`d` exponent-finset predicate
   `PaperLib.MvPolynomial.IsStronglyStableExpFinset`, positive and negative non-vacuity examples
   (`PaperLib.MvPolynomial.isStronglyStableExpFinset_monomialExpFinset`,
   `PaperLib.MvPolynomial.isStronglyStableExpFinset_singleton_zero`,
   `PaperLib.MvPolynomial.not_isStronglyStableExpFinset_singleton_last`), and the combinatorial
   Green bound `PaperLib.MvPolynomial.card_sdiff_last_zero_le_macaulayLowerGreen`.

## Main definitions

* `PaperLib.Nat.macaulayLowerGreen`
* `PaperLib.Nat.macaulayLowerDual`
* `PaperLib.MvPolynomial.IsStronglyStableExpFinset`

## Main results

* `PaperLib.Nat.macaulayLowerGreen_macaulayBinomVal`,
  `PaperLib.Nat.macaulayLowerGreen_choose_add`, `PaperLib.Nat.macaulayLowerGreen_choose`,
  `PaperLib.Nat.macaulayLowerGreen_mono`, `PaperLib.Nat.macaulayLowerGreen_eq_zero_of_le`,
  `PaperLib.Nat.macaulayLowerGreen_succ_le`, `PaperLib.Nat.add_macaulayUpper_macaulayLowerGreen`,
  `PaperLib.Nat.macaulaySumBound`, `PaperLib.Nat.macaulayLowerGreen_macaulayUpper_add`,
  `PaperLib.Nat.macaulayLowerGreen_macaulayUpper_succ`, `PaperLib.Nat.le_macaulayLowerGreen_add`
* `PaperLib.Nat.macaulayLowerDual_macaulayBinomVal`,
  `PaperLib.Nat.macaulayLowerDual_choose_add`, `PaperLib.Nat.macaulayLowerDual_choose`,
  `PaperLib.Nat.macaulayLowerDual_mono`, `PaperLib.Nat.macaulayLowerDual_add_macaulayLowerGreen`,
  `PaperLib.Nat.macaulayLowerDual_macaulayUpper`
* `PaperLib.MvPolynomial.isStronglyStableExpFinset_empty`,
  `PaperLib.MvPolynomial.isStronglyStableExpFinset_monomialExpFinset`,
  `PaperLib.MvPolynomial.isStronglyStableExpFinset_singleton_zero`,
  `PaperLib.MvPolynomial.not_isStronglyStableExpFinset_singleton_last`,
  `PaperLib.MvPolynomial.card_sdiff_last_zero_le_macaulayLowerGreen`

## References

* F. S. Macaulay, *Some properties of enumeration in the theory of modular systems*, Proc. London
  Math. Soc. (2) 26 (1927), 531–555, doi:10.1112/plms/s2-26.1.531.
* M. Green, *Restrictions of linear series to hyperplanes, and some results of Macaulay and
  Gotzmann*, Lecture Notes in Math. 1389, Springer, 1989, pp. 76–86, doi:10.1007/bfb0085925.
* M. L. Green, *Generic initial ideals*, in *Six Lectures on Commutative Algebra*, Progr. Math.
  166, Birkhäuser, 1998, pp. 119–186, doi:10.1007/978-3-0346-0329-4_2.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, 2nd ed., Cambridge University Press, 1998,
  doi:10.1017/cbo9780511608681.
* J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics 260, Springer, 2010,
  doi:10.1007/978-0-85729-106-6.
* Yun Gao, Sui-Chung Ng, *A hyperplane restriction theorem for holomorphic mappings and its
  application for the gap conjecture*, arXiv:2110.07673 (2021) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### 1. Green's lower operator and the dual-lower Macaulay operator -/

private lemma strictMono_le_sub_local {d : ℕ} {a : Fin d → ℕ} (ha : StrictMono a)
    {i r : Fin d} (hir : i ≤ r) : a i + (r.val - i.val) ≤ a r := by
  induction h : r.val - i.val generalizing i with
  | zero =>
    have heq : i = r := by ext; omega
    simp [heq]
  | succ k ih =>
    let i' : Fin d := ⟨i.val + 1, by omega⟩
    have hi' : a i + 1 ≤ a i' := ha (show i < i' by simp [Fin.lt_def, i'])
    have := ih (show i' ≤ r by simp [Fin.le_def, i']; omega) (by simp [i']; omega)
    omega

private lemma sum_choose_lt_succ_local (r m : ℕ) :
    ∑ i ∈ Finset.range (r + 1), (m + i).choose (i + 1) < (m + r + 1).choose (r + 1) := by
  induction r with
  | zero => simp [Nat.choose_one_right]
  | succ r ih =>
    rw [Finset.sum_range_succ, show m + (r + 1) + 1 = (m + r + 1) + 1 by omega,
      Nat.choose_succ_succ]
    exact Nat.add_lt_add_right ih _

private lemma sum_Iic_eq_range_local {d : ℕ} (r : Fin d) (f : ℕ → ℕ) :
    ∑ i ∈ ({i : Fin d | i ≤ r} : Finset (Fin d)), f i.val =
      ∑ k ∈ Finset.range (r.val + 1), f k :=
  Finset.sum_bij (fun i _ ↦ i.val)
    (fun _ hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi
      rw [Finset.mem_range]; omega)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.le_def.mpr (show k ≤ r.val by rw [Finset.mem_range] at hk; omega)⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma card_filter_ge_fin (m t : ℕ) :
    ({x : Fin m | t ≤ x.val} : Finset (Fin m)).card = m - t := by
  have hbij : ({x : Fin m | t ≤ x.val} : Finset (Fin m)).card = (Finset.Ico t m).card :=
    Finset.card_bij (fun x _ ↦ x.val)
      (fun x hx ↦ Finset.mem_Ico.mpr
        ⟨by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx, x.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
  rw [hbij, Nat.card_Ico]

/-- **Green's lower Macaulay operator**: $c_{\langle d \rangle} = \sum_{i = 0}^{d - 1}
\binom{a_i - 1}{i + 1}$ where $a$ is `macaulayCascade d c`. -/
def macaulayLowerGreen (d c : ℕ) : ℕ :=
  ∑ i : Fin d, (macaulayCascade d c i - 1).choose (i.val + 1)

/-- Evaluation of `macaulayLowerGreen` on a strictly increasing Macaulay `d`-cascade. -/
theorem macaulayLowerGreen_macaulayBinomVal {d : ℕ} {a : Fin d → ℕ} (ha : StrictMono a) :
    macaulayLowerGreen d (macaulayBinomVal d a) =
      ∑ i : Fin d, (a i - 1).choose (i.val + 1) := by
  rw [macaulayLowerGreen, eq_macaulayCascade_of_strictMono ha]

/-- The degree-`0` Green lower operator of any `c` is `0`. -/
@[simp, grind =] theorem macaulayLowerGreen_zero_left (c : ℕ) : macaulayLowerGreen 0 c = 0 := by
  simp [macaulayLowerGreen]

/-- The degree-`d` Green lower operator of `0` is `0`. -/
@[simp, grind =] theorem macaulayLowerGreen_zero_right (d : ℕ) : macaulayLowerGreen d 0 = 0 := by
  simp only [macaulayLowerGreen, macaulayCascade_zero_right]
  exact Finset.sum_eq_zero fun i _ ↦ Nat.choose_eq_zero_of_lt (by omega)

/-- The degree-`1` Green lower operator of `c` is `c - 1`. -/
@[simp, grind =] theorem macaulayLowerGreen_one (c : ℕ) : macaulayLowerGreen 1 c = c - 1 := by
  simp [macaulayLowerGreen]

/-- Top-term Pascal decomposition for `macaulayLowerGreen`: when `1 ≤ d`, `d + 1 ≤ m`, and
`r < m.choose d`, `macaulayLowerGreen (d + 1) (m.choose (d + 1) + r) = (m - 1).choose (d + 1) +
macaulayLowerGreen d r`. -/
theorem macaulayLowerGreen_choose_add {d m r : ℕ} (hd : 1 ≤ d) (hm : d + 1 ≤ m)
    (hr : r < m.choose d) :
    macaulayLowerGreen (d + 1) (m.choose (d + 1) + r) =
      (m - 1).choose (d + 1) + macaulayLowerGreen d r := by
  rw [macaulayLowerGreen, macaulayCascade_choose_add hd hm hr, Fin.sum_univ_castSucc]
  simp [macaulayLowerGreen, add_comm]

/-- For `1 ≤ d` and `d ≤ m`, `(m.choose d)_{<d>} = (m - 1).choose d`. -/
@[grind =] theorem macaulayLowerGreen_choose {d m : ℕ} (hd : 1 ≤ d) (hm : d ≤ m) :
    macaulayLowerGreen d (m.choose d) = (m - 1).choose d := by
  rcases d with _ | _ | d''
  · omega
  · simp
  · simpa using macaulayLowerGreen_choose_add (d := d'' + 1) (m := m) (r := 0) (by omega) hm
      (Nat.choose_pos (by omega))

/-- **Monotonicity of Green's lower Macaulay operator**: `Monotone (macaulayLowerGreen d)`. -/
theorem macaulayLowerGreen_mono (d : ℕ) : Monotone (macaulayLowerGreen d) := by
  intro c₁ c₂ hc
  rcases eq_or_lt_of_le hc with rfl | hlt
  · exact le_rfl
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  set a := macaulayCascade d c₁
  set b := macaulayCascade d c₂
  have ha : StrictMono a := strictMono_macaulayCascade d c₁
  rcases (macaulayCascadeOrderIso hd).symm.strictMono hlt with ⟨r, hgt, hrlt⟩
  change a r < b r at hrlt
  let S_le : Finset (Fin d) := {i | i ≤ r}
  let S_gt : Finset (Fin d) := {i | r < i}
  have hunion : S_le ∪ S_gt = Finset.univ := by ext i; simp [S_le, S_gt, le_or_gt]
  have hdisj : Disjoint S_le S_gt :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp [S_le, S_gt] at h1 h2; omega
  rw [macaulayLowerGreen, ← hunion, Finset.sum_union hdisj,
    macaulayLowerGreen, ← hunion, Finset.sum_union hdisj]
  have htail : ∑ i ∈ S_gt, (a i - 1).choose (i.val + 1) =
      ∑ i ∈ S_gt, (b i - 1).choose (i.val + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hij : a i = b i := hgt i (by simpa [S_gt] using hi)
      rw [hij]
  rw [htail, add_le_add_iff_right]
  by_cases hbr : b r ≤ r.val + 1
  · rw [Finset.sum_eq_zero fun i hi ↦
        Nat.choose_eq_zero_of_lt (show a i - 1 < i.val + 1 from ?_)]
    · exact Nat.zero_le _
    · have hir : i ≤ r := by simpa [S_le] using hi
      have hsub := strictMono_le_sub_local ha hir
      have hir_val : i.val ≤ r.val := hir
      omega
  · push Not at hbr
    have hle_sum : ∑ i ∈ S_le, (a i - 1).choose (i.val + 1) ≤
        ∑ k ∈ Finset.range (r.val + 1), (b r - 2 - r.val + k).choose (k + 1) := by
      rw [← sum_Iic_eq_range_local r (fun k ↦ (b r - 2 - r.val + k).choose (k + 1))]
      refine Finset.sum_le_sum fun i hi ↦ Nat.choose_le_choose _ ?_
      have hir : i ≤ r := by simpa [S_le] using hi
      have hsub := strictMono_le_sub_local ha hir
      have hir_val : i.val ≤ r.val := hir
      omega
    have hlt1 : ∑ k ∈ Finset.range (r.val + 1), (b r - 2 - r.val + k).choose (k + 1) <
        (b r - 1).choose (r.val + 1) := by
      have h1 := sum_choose_lt_succ_local r.val (b r - 2 - r.val)
      rwa [show b r - 2 - r.val + r.val + 1 = b r - 1 by omega] at h1
    have hle2 : (b r - 1).choose (r.val + 1) ≤ ∑ i ∈ S_le, (b i - 1).choose (i.val + 1) :=
      Finset.single_le_sum (f := fun i : Fin d ↦ (b i - 1).choose (i.val + 1))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
    exact (hle_sum.trans hlt1.le).trans hle2

/-- When `B ≤ k`, `macaulayLowerGreen k B = 0`. -/
theorem macaulayLowerGreen_eq_zero_of_le {k B : ℕ} (hB : B ≤ k) :
    macaulayLowerGreen k B = 0 := by
  let f : Fin k → ℕ := fun i ↦ i.val + 1
  have hf_mono : StrictMono f := fun _ _ h ↦ Nat.add_lt_add_right h 1
  have hf_val : macaulayBinomVal k f = k := by
    rw [macaulayBinomVal_def]
    have hsum : ∑ i : Fin k, (f i).choose (i.val + 1) = ∑ _ : Fin k, 1 :=
      Finset.sum_congr rfl fun i _ ↦ Nat.choose_self _
    simp [hsum]
  have hcas_k : macaulayCascade k k = f := by
    have h := eq_macaulayCascade_of_strictMono hf_mono
    rwa [hf_val] at h
  have hzero_k : macaulayLowerGreen k k = 0 := by
    rw [macaulayLowerGreen, hcas_k]
    exact Finset.sum_eq_zero fun i _ ↦ Nat.choose_eq_zero_of_lt (by dsimp [f]; omega)
  exact Nat.eq_zero_of_le_zero ((macaulayLowerGreen_mono k hB).trans_eq hzero_k)

/-- **Dual-lower Macaulay operator**: $A^{-\langle n \rangle} = \sum_{i = 1}^{n - 1}
\binom{a_i - 1}{i}$ where $a$ is `macaulayCascade n A`. -/
def macaulayLowerDual (n A : ℕ) : ℕ :=
  ∑ i : Fin n, if i.val = 0 then 0 else (macaulayCascade n A i - 1).choose i.val

/-- Evaluation of `macaulayLowerDual` on a strictly increasing Macaulay `n`-cascade. -/
theorem macaulayLowerDual_macaulayBinomVal {n : ℕ} {a : Fin n → ℕ} (ha : StrictMono a) :
    macaulayLowerDual n (macaulayBinomVal n a) =
      ∑ i : Fin n, if i.val = 0 then 0 else (a i - 1).choose i.val := by
  rw [macaulayLowerDual, eq_macaulayCascade_of_strictMono ha]

/-- The `0`-dual-lower Macaulay operator of any `A` is `0`. -/
@[simp, grind =] theorem macaulayLowerDual_zero_left (A : ℕ) : macaulayLowerDual 0 A = 0 := by
  simp [macaulayLowerDual]

/-- The `n`-dual-lower Macaulay operator of `0` is `0`. -/
@[simp, grind =] theorem macaulayLowerDual_zero_right (n : ℕ) : macaulayLowerDual n 0 = 0 := by
  simp only [macaulayLowerDual, macaulayCascade_zero_right]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with hi
  · rfl
  · exact Nat.choose_eq_zero_of_lt (by omega)

/-- The `1`-dual-lower Macaulay operator of any `A` is `0`. -/
@[simp, grind =] theorem macaulayLowerDual_one (A : ℕ) : macaulayLowerDual 1 A = 0 := by
  simp [macaulayLowerDual]

/-- Top-term Pascal decomposition for `macaulayLowerDual`: when `1 ≤ n`, `n + 1 ≤ m`, and
`r < m.choose n`, `macaulayLowerDual (n + 1) (m.choose (n + 1) + r) = (m - 1).choose n +
macaulayLowerDual n r`. -/
theorem macaulayLowerDual_choose_add {n m r : ℕ} (hn : 1 ≤ n) (hm : n + 1 ≤ m)
    (hr : r < m.choose n) :
    macaulayLowerDual (n + 1) (m.choose (n + 1) + r) =
      (m - 1).choose n + macaulayLowerDual n r := by
  rw [macaulayLowerDual, macaulayCascade_choose_add hn hm hr, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
  have hne : n ≠ 0 := by omega
  simp [hne, macaulayLowerDual, add_comm]

/-- For `2 ≤ n` and `n ≤ m`, `(m.choose n)^{-<n>} = (m - 1).choose (n - 1)`. -/
@[grind =] theorem macaulayLowerDual_choose {n m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) :
    macaulayLowerDual n (m.choose n) = (m - 1).choose (n - 1) := by
  rcases n with _ | n'
  · omega
  · simpa using macaulayLowerDual_choose_add (n := n') (m := m) (r := 0) (by omega) hm
      (Nat.choose_pos (by omega))

/-- **Monotonicity of the dual-lower Macaulay operator**: `Monotone (macaulayLowerDual n)`. -/
theorem macaulayLowerDual_mono (n : ℕ) : Monotone (macaulayLowerDual n) := by
  intro A₁ A₂ hA
  rcases eq_or_lt_of_le hA with rfl | hlt
  · exact le_rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set a := macaulayCascade n A₁
  set b := macaulayCascade n A₂
  have ha : StrictMono a := strictMono_macaulayCascade n A₁
  rcases (macaulayCascadeOrderIso hn).symm.strictMono hlt with ⟨r, hgt, hrlt⟩
  change a r < b r at hrlt
  let S_le : Finset (Fin n) := {i | i ≤ r}
  let S_gt : Finset (Fin n) := {i | r < i}
  have hunion : S_le ∪ S_gt = Finset.univ := by ext i; simp [S_le, S_gt, le_or_gt]
  have hdisj : Disjoint S_le S_gt :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp [S_le, S_gt] at h1 h2; omega
  rw [macaulayLowerDual, ← hunion, Finset.sum_union hdisj,
    macaulayLowerDual, ← hunion, Finset.sum_union hdisj]
  have htail : ∑ i ∈ S_gt, (if i.val = 0 then 0 else (a i - 1).choose i.val) =
      ∑ i ∈ S_gt, (if i.val = 0 then 0 else (b i - 1).choose i.val) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hij : a i = b i := hgt i (by simpa [S_gt] using hi)
      rw [hij]
  rw [htail, add_le_add_iff_right]
  rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
  · have hS_le : ∀ i ∈ S_le, i.val = 0 := fun i hi ↦ by
      have hir : i.val ≤ r.val := by simpa [S_le] using hi
      omega
    have h0a : ∑ i ∈ S_le, (if i.val = 0 then 0 else (a i - 1).choose i.val) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hS_le i hi]
    rw [h0a]
    exact Nat.zero_le _
  · by_cases hbr : b r ≤ r.val + 1
    · have h0a : ∑ i ∈ S_le, (if i.val = 0 then 0 else (a i - 1).choose i.val) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        split_ifs with hi0
        · rfl
        · have hir : i ≤ r := by simpa [S_le] using hi
          have hsub : a i + (r.val - i.val) ≤ a r := strictMono_le_sub_local ha hir
          have hir_val : i.val ≤ r.val := hir
          have hlt_ai : a i < b r := by omega
          exact Nat.choose_eq_zero_of_lt (by omega)
      rw [h0a]
      exact Nat.zero_le _
    · push Not at hbr
      have hle_sum : ∑ i ∈ S_le, (if i.val = 0 then 0 else (a i - 1).choose i.val) ≤
          ∑ k ∈ Finset.range r.val, (b r - 1 - r.val + k).choose (k + 1) := by
        have hstep : ∑ i ∈ S_le, (if i.val = 0 then 0 else (a i - 1).choose i.val) ≤
            ∑ i ∈ S_le, (if i.val = 0 then 0 else (b r - 2 - r.val + i.val).choose i.val) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          split_ifs with hi0
          · exact le_rfl
          · refine Nat.choose_le_choose _ ?_
            have hir : i ≤ r := by simpa [S_le] using hi
            have hsub : a i + (r.val - i.val) ≤ a r := strictMono_le_sub_local ha hir
            have hir_val : i.val ≤ r.val := hir
            have ha_lt : a i ≤ b r - 1 := by omega
            omega
        refine hstep.trans_eq ?_
        rw [sum_Iic_eq_range_local r
          (fun k ↦ if k = 0 then 0 else (b r - 2 - r.val + k).choose k)]
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
        simp only [hk0, ↓reduceIte]
        congr 1
        omega
      have hlt1 : ∑ k ∈ Finset.range r.val, (b r - 1 - r.val + k).choose (k + 1) <
          (b r - 1).choose r.val := by
        obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
        rw [hr']
        have h1 := sum_choose_lt_succ_local r' (b r - 1 - (r' + 1))
        rwa [show b r - 1 - (r' + 1) + r' + 1 = b r - 1 by omega] at h1
      have hle2 : (b r - 1).choose r.val ≤
          ∑ i ∈ S_le, (if i.val = 0 then 0 else (b i - 1).choose i.val) := by
        have hmem : r ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
        have hterm := Finset.single_le_sum
          (f := fun i : Fin n ↦ if i.val = 0 then 0 else (b i - 1).choose i.val)
          (fun _ _ ↦ Nat.zero_le _) hmem
        simpa [hr_pos.ne'] using hterm
      exact (hle_sum.trans hlt1.le).trans hle2

private lemma macaulayLowerDual_add_macaulayLowerGreen_one_right {m A B : ℕ} (hm : 1 ≤ m)
    (hAB : A + B = m) :
    macaulayLowerDual m A + macaulayLowerGreen 1 B = m - 1 := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · rw [zero_add] at hAB
    subst hAB
    simp
  · have hAm : A ≤ m := by omega
    let f : Fin m → ℕ := fun i ↦ if i.val < m - A then i.val else i.val + 1
    have hf_mono : StrictMono f := fun i j hij ↦ by
      have hiv : i.val < j.val := hij
      dsimp [f]
      split_ifs <;> omega
    have hf_val : macaulayBinomVal m f = A := by
      rw [macaulayBinomVal_def]
      have hterm : ∀ i : Fin m, (f i).choose (i.val + 1) = if i.val < m - A then 0 else 1 :=
        fun i ↦ by
        dsimp [f]
        split_ifs with hi
        · exact Nat.choose_eq_zero_of_lt (by omega)
        · exact Nat.choose_self _
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite, Finset.sum_const_zero,
        zero_add, Finset.sum_const, smul_eq_mul, mul_one]
      have hcard : ({x : Fin m | ¬ x.val < m - A} : Finset (Fin m)).card =
          ({x : Fin m | m - A ≤ x.val} : Finset (Fin m)).card := by
        congr 1; ext x; simp
      rw [hcard, card_filter_ge_fin]
      omega
    have hcas : macaulayCascade m A = f := by
      rw [← hf_val]
      exact eq_macaulayCascade_of_strictMono hf_mono
    have hdual : macaulayLowerDual m A = if A = m then m - 1 else A := by
      rw [macaulayLowerDual, hcas]
      have hterm : ∀ i : Fin m,
          (if i.val = 0 then 0 else (f i - 1).choose i.val) =
            if i.val = 0 then 0 else if i.val < m - A then 0 else 1 := fun i ↦ by
        split_ifs with hi0 hi1
        · rfl
        · exact Nat.choose_eq_zero_of_lt (by dsimp [f]; split_ifs; omega)
        · have hfi : f i - 1 = i.val := by dsimp [f]; split_ifs; omega
          rw [hfi, Nat.choose_self]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      by_cases hAm_eq : A = m
      · simp only [hAm_eq, ↓reduceIte]
        have hsub0 : ∀ i : Fin m,
            (if i.val = 0 then 0 else if i.val < m - m then 0 else 1) =
              if i.val = 0 then 0 else 1 := fun i ↦ by
          split_ifs with hi0 hi1
          · rfl
          · omega
          · rfl
        rw [Finset.sum_congr rfl fun i _ ↦ hsub0 i, Finset.sum_ite, Finset.sum_const_zero,
          zero_add, Finset.sum_const, smul_eq_mul, mul_one]
        have hcard : ({x : Fin m | ¬ x.val = 0} : Finset (Fin m)).card =
            ({x : Fin m | 1 ≤ x.val} : Finset (Fin m)).card := by
          congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hcard, card_filter_ge_fin]
      · simp only [hAm_eq, ↓reduceIte]
        have hmA_pos : 1 ≤ m - A := by omega
        have hsub0 : ∀ i : Fin m,
            (if i.val = 0 then 0 else if i.val < m - A then 0 else 1) =
              if i.val < m - A then 0 else 1 := fun i ↦ by
          split_ifs with hi0 hi1 <;> omega
        rw [Finset.sum_congr rfl fun i _ ↦ hsub0 i, Finset.sum_ite, Finset.sum_const_zero,
          zero_add, Finset.sum_const, smul_eq_mul, mul_one]
        have hcard : ({x : Fin m | ¬ x.val < m - A} : Finset (Fin m)).card =
            ({x : Fin m | m - A ≤ x.val} : Finset (Fin m)).card := by
          congr 1; ext x; simp
        rw [hcard, card_filter_ge_fin]
        omega
    rw [hdual, macaulayLowerGreen_one]
    split_ifs <;> omega

/-- **Gao--Ng complementary binomial identity**: for `1 ≤ m`, `1 ≤ k`, and
`A + B = (m + k).choose k - 1`, one has
`macaulayLowerDual m A + macaulayLowerGreen k B = (m + k - 1).choose k - 1`. -/
theorem macaulayLowerDual_add_macaulayLowerGreen {m k A B : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hAB : A + B = (m + k).choose k - 1) :
    macaulayLowerDual m A + macaulayLowerGreen k B = (m + k - 1).choose k - 1 := by
  induction hs : m + k using Nat.strong_induction_on generalizing m k A B with
  | ind s ih =>
    subst hs
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [macaulayLowerDual_one, zero_add]
      have hBk : B ≤ k := by
        have hch : (1 + k).choose k = k + 1 := by
          rw [add_comm 1 k, Nat.choose_succ_self_right]
        omega
      rw [macaulayLowerGreen_eq_zero_of_le hBk, add_comm 1 k, Nat.add_sub_cancel, Nat.choose_self]
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · rw [Nat.choose_one_right, Nat.add_sub_cancel] at hAB
        simpa [Nat.choose_one_right] using
          macaulayLowerDual_add_macaulayLowerGreen_one_right hm hAB
      · obtain ⟨m', hm_eq⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        obtain ⟨k', hk_eq⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        subst hm_eq hk_eq
        have hm' : 1 ≤ m' := by omega
        have hk' : 1 ≤ k' := by omega
        have hpas : (m' + 1 + (k' + 1)).choose (k' + 1) =
            (m' + k' + 1).choose (k' + 1) + (m' + k' + 1).choose k' := by
          rw [show m' + 1 + (k' + 1) = (m' + k' + 1) + 1 by omega, Nat.choose_succ_succ,
            add_comm]
        have hsymm : (m' + k' + 1).choose k' = (m' + k' + 1).choose (m' + 1) :=
          Nat.choose_symm_of_eq_add (by omega)
        have hsymm2 : (m' + k' + 1).choose (k' + 1) = (m' + k' + 1).choose m' :=
          Nat.choose_symm_of_eq_add (by omega)
        have hpas_prev : (m' + k' + 1).choose (k' + 1) =
            (m' + k').choose (k' + 1) + (m' + k').choose k' := by
          rw [Nat.choose_succ_succ, add_comm]
        have hpos_k1 : 1 ≤ (m' + k').choose k' := Nat.choose_pos (by omega)
        have hpos_k : 1 ≤ (m' + k').choose (k' + 1) := Nat.choose_pos (by omega)
        by_cases hA : A < (m' + k' + 1).choose (m' + 1)
        · let r := (m' + k' + 1).choose k' - 1 - A
          have hr_lt : r < (m' + k' + 1).choose k' := by omega
          have hB_eq : B = (m' + k' + 1).choose (k' + 1) + r := by omega
          rw [hB_eq, macaulayLowerGreen_choose_add hk' (by omega) hr_lt]
          have hih := ih (m' + 1 + k') (by omega) hm hk'
            (show A + r = (m' + 1 + k').choose k' - 1 by
              rw [show m' + 1 + k' = m' + k' + 1 by omega]; omega) rfl
          rw [show m' + 1 + k' - 1 = m' + k' by omega] at hih
          rw [show m' + k' + 1 - 1 = m' + k' by omega,
            show m' + 1 + (k' + 1) - 1 = m' + k' + 1 by omega, hpas_prev]
          omega
        · push Not at hA
          let r := A - (m' + k' + 1).choose (m' + 1)
          have hr_lt : r < (m' + k' + 1).choose m' := by omega
          have hA_eq : A = (m' + k' + 1).choose (m' + 1) + r := by omega
          rw [hA_eq, macaulayLowerDual_choose_add hm' (by omega) hr_lt]
          have hsymm_prev : (m' + k').choose m' = (m' + k').choose k' :=
            Nat.choose_symm_of_eq_add (by omega)
          have hih := ih (m' + (k' + 1)) (by omega) hm' hk
            (show r + B = (m' + (k' + 1)).choose (k' + 1) - 1 by
              rw [show m' + (k' + 1) = m' + k' + 1 by omega]; omega) rfl
          rw [show m' + (k' + 1) - 1 = m' + k' by omega] at hih
          rw [show m' + k' + 1 - 1 = m' + k' by omega,
            show m' + 1 + (k' + 1) - 1 = m' + k' + 1 by omega, hsymm_prev, hpas_prev]
          omega

/-- **Faran-type inverse identity**: for `1 ≤ n` and every `A : ℕ`,
`macaulayLowerDual (n + 1) (macaulayUpper n A) = A`. -/
theorem macaulayLowerDual_macaulayUpper {n : ℕ} (hn : 1 ≤ n) (A : ℕ) :
    macaulayLowerDual (n + 1) (macaulayUpper n A) = A := by
  let a := macaulayCascade n A
  let b : Fin (n + 1) → ℕ := Fin.cons 0 (fun i ↦ a i + 1)
  have hb_mono : StrictMono b := by
    intro i j hij
    refine Fin.cases (fun hj ↦ ?_) (fun i' hi' ↦ ?_) i hij
    · refine Fin.cases (fun h ↦ False.elim (lt_irrefl _ h)) (fun j' _ ↦ ?_) j hj
      simp [b]
    · refine Fin.cases (fun h ↦ False.elim ((Fin.zero_le _).not_gt h)) (fun j' hj ↦ ?_) j hi'
      simp only [b, Fin.cons_succ]
      exact Nat.add_lt_add_right (strictMono_macaulayCascade n A (Fin.succ_lt_succ_iff.mp hj)) 1
  have hb_val : macaulayBinomVal (n + 1) b = macaulayUpper n A := by
    rw [macaulayBinomVal_def, Fin.sum_univ_succ, macaulayUpper_def]
    simp [b, a]
  have hcas : macaulayCascade (n + 1) (macaulayUpper n A) = b := by
    rw [← hb_val]
    exact eq_macaulayCascade_of_strictMono hb_mono
  rw [macaulayLowerDual, hcas, Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, zero_add, b, Fin.cons_succ,
    Nat.add_sub_cancel]
  exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (macaulayBinomVal_macaulayCascade hn A)

/-! ### 2. Unit-step growth, shift identities, and the Macaulay sum bound -/

private lemma macaulayLowerGreen_choose_pred {e k : ℕ} (he : 1 ≤ e) (hek : e + 1 ≤ k) :
    macaulayLowerGreen e (k.choose e - 1) = (k - 1).choose e - 1 := by
  induction e generalizing k with
  | zero => omega
  | succ e' ih =>
    rcases Nat.eq_zero_or_pos e' with rfl | he'
    · simp
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hpas : (k' + 1).choose (e' + 1) = k'.choose (e' + 1) + k'.choose e' := by
      rw [Nat.choose_succ_succ, add_comm]
    have hpos1 : 1 ≤ k'.choose e' := Nat.choose_pos (by omega)
    rw [show (k' + 1).choose (e' + 1) - 1 = k'.choose (e' + 1) + (k'.choose e' - 1) by omega,
      macaulayLowerGreen_choose_add he' (by omega) (by omega), ih he' (by omega)]
    have hpas' : k'.choose (e' + 1) = (k' - 1).choose (e' + 1) + (k' - 1).choose e' := by
      have h := Nat.choose_succ_succ (k' - 1) e'
      rw [show (k' - 1).succ = k' by omega, add_comm] at h
      exact h
    have hpos2 : 1 ≤ (k' - 1).choose e' := Nat.choose_pos (by omega)
    rw [Nat.succ_sub_one, hpas']
    omega

/-- **Unit-step growth bound for `macaulayLowerGreen`**: for `1 ≤ d`, increasing the argument
by `1` increases `macaulayLowerGreen d` by at most `1`. -/
theorem macaulayLowerGreen_succ_le {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    macaulayLowerGreen d (m + 1) ≤ macaulayLowerGreen d m + 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨d', rfl⟩
  induction d' generalizing m with
  | zero => simp; omega
  | succ d'' ih =>
    by_cases hm : m = 0
    · subst hm
      simp [macaulayLowerGreen_eq_zero_of_le (by omega : 1 ≤ d'' + 2)]
    · obtain ⟨hk_ge, hk_le, hk_lt⟩ := Nat.findGreatest_choose_spec d'' hm
      set k := Nat.findGreatest (fun k ↦ k.choose (d'' + 2) ≤ m) (m + d'' + 2)
      set r := m - k.choose (d'' + 2)
      have hpas : (k + 1).choose (d'' + 2) = k.choose (d'' + 1) + k.choose (d'' + 2) :=
        Nat.choose_succ_succ k (d'' + 1)
      have hr_lt : r < k.choose (d'' + 1) := by omega
      have hm_eq : m = k.choose (d'' + 2) + r := by omega
      rw [hm_eq, macaulayLowerGreen_choose_add (by omega) hk_ge hr_lt]
      by_cases hr1 : r + 1 < k.choose (d'' + 1)
      · rw [show k.choose (d'' + 2) + r + 1 = k.choose (d'' + 2) + (r + 1) by omega,
          macaulayLowerGreen_choose_add (by omega) hk_ge hr1]
        exact Nat.add_le_add_left (ih r (by omega)) _
      · have hm1_eq : k.choose (d'' + 2) + r + 1 = (k + 1).choose (d'' + 2) := by
          have := Nat.choose_succ_succ k (d'' + 1); omega
        rw [hm1_eq, macaulayLowerGreen_choose (by omega) (by omega), show k + 1 - 1 = k by omega]
        have hpas_k : k.choose (d'' + 2) =
            (k - 1).choose (d'' + 2) + (k - 1).choose (d'' + 1) := by
          have h := Nat.choose_succ_succ (k - 1) (d'' + 1)
          rw [show (k - 1).succ = k by omega] at h
          change k.choose (d'' + 2) = (k - 1).choose (d'' + 1) + (k - 1).choose (d'' + 2) at h
          omega
        have hpred : macaulayLowerGreen (d'' + 1) r = (k - 1).choose (d'' + 1) - 1 := by
          rw [show r = k.choose (d'' + 1) - 1 by omega]
          exact macaulayLowerGreen_choose_pred (by omega) hk_ge
        have hpos : 1 ≤ (k - 1).choose (d'' + 1) := Nat.choose_pos (by omega)
        change k.choose (d'' + 2) ≤ (k - 1).choose (d'' + 2) + macaulayLowerGreen (d'' + 1) r + 1
        rw [hpas_k, hpred]
        omega

/-- **Green--Macaulay shift identities**: for `1 ≤ d` and any `a : ℕ`,
`a + (a_{<d>})^{<d>} = a^{<d>}` and `(a^{<d>})_{<d+1>} = (a_{<d>})^{<d>}`. -/
theorem add_macaulayUpper_macaulayLowerGreen :
    ∀ {d : ℕ}, 1 ≤ d → ∀ a : ℕ,
      a + macaulayUpper d (macaulayLowerGreen d a) = macaulayUpper d a ∧
        macaulayLowerGreen (d + 1) (macaulayUpper d a) =
          macaulayUpper d (macaulayLowerGreen d a)
  | 0, hd, _ => by omega
  | 1, _, a => by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    have h1 : a + a.choose 2 = (a + 1).choose 2 := by
      calc a + a.choose 2 = a.choose 1 + a.choose 2 := by rw [Nat.choose_one_right]
        _ = (a + 1).choose 2 := by rw [Nat.choose_succ_succ a 1, add_comm]
    refine ⟨?_, ?_⟩
    · simpa [macaulayLowerGreen_one, macaulayUpper_one, Nat.sub_add_cancel ha] using h1
    · simpa [macaulayLowerGreen_one, macaulayUpper_one, Nat.sub_add_cancel ha] using
        macaulayLowerGreen_choose (d := 2) (m := a + 1) (by omega) (by omega)
  | d'' + 2, _, a => by
    by_cases ha : a = 0
    · subst ha; simp
    have ih := fun r ↦ add_macaulayUpper_macaulayLowerGreen (d := d'' + 1) (by omega) r
    obtain ⟨hm_ge, hm_le, hm_lt⟩ := Nat.findGreatest_choose_spec d'' ha
    set m := Nat.findGreatest (fun k ↦ k.choose (d'' + 2) ≤ a) (a + d'' + 2)
    set r := a - m.choose (d'' + 2)
    have hpas : (m + 1).choose (d'' + 2) = m.choose (d'' + 1) + m.choose (d'' + 2) :=
      Nat.choose_succ_succ m (d'' + 1)
    have hr_lt : r < m.choose (d'' + 1) := by omega
    have ha_eq : a = m.choose (d'' + 2) + r := by omega
    by_cases hm_eq : m = d'' + 2
    · have hch1 : m.choose (d'' + 2) = 1 := by rw [hm_eq, Nat.choose_self]
      have hch2 : m.choose (d'' + 1) = d'' + 2 := by rw [hm_eq, Nat.choose_succ_self_right]
      have hlg_a : macaulayLowerGreen (d'' + 2) a = 0 := macaulayLowerGreen_eq_zero_of_le (by omega)
      have hlg_r : macaulayLowerGreen (d'' + 1) r = 0 := macaulayLowerGreen_eq_zero_of_le (by omega)
      have hur : macaulayUpper (d'' + 1) r = r := by
        have := (ih r).1.symm; rwa [hlg_r, macaulayUpper_zero_right, add_zero] at this
      have hua : macaulayUpper (d'' + 2) a = a := by
        rw [ha_eq, macaulayUpper_choose_add (by omega) hm_ge hr_lt, hur, hm_eq,
          Nat.choose_self, Nat.choose_self]
      rw [hlg_a, macaulayUpper_zero_right, add_zero, hua]
      exact ⟨rfl, macaulayLowerGreen_eq_zero_of_le (by omega)⟩
    · have hm_ge2 : d'' + 3 ≤ m := by omega
      have hpred_lt : macaulayLowerGreen (d'' + 1) r < (m - 1).choose (d'' + 1) := by
        have h1 := macaulayLowerGreen_mono (d'' + 1) (show r ≤ m.choose (d'' + 1) - 1 by omega)
        have h2 := macaulayLowerGreen_choose_pred (e := d'' + 1) (k := m) (by omega) hm_ge
        have hpos : 1 ≤ (m - 1).choose (d'' + 1) := Nat.choose_pos (by omega)
        omega
      have hlg_a : macaulayLowerGreen (d'' + 2) a =
          (m - 1).choose (d'' + 2) + macaulayLowerGreen (d'' + 1) r := by
        rw [ha_eq, macaulayLowerGreen_choose_add (by omega) hm_ge hr_lt]
      have hul_a : macaulayUpper (d'' + 2) (macaulayLowerGreen (d'' + 2) a) =
          m.choose (d'' + 3) + macaulayUpper (d'' + 1) (macaulayLowerGreen (d'' + 1) r) := by
        rw [hlg_a, macaulayUpper_choose_add (by omega) (by omega) hpred_lt,
          show m - 1 + 1 = m by omega]
      have hu_a : macaulayUpper (d'' + 2) a =
          (m + 1).choose (d'' + 3) + macaulayUpper (d'' + 1) r := by
        rw [ha_eq, macaulayUpper_choose_add (by omega) hm_ge hr_lt]
      have hpas2 : (m + 1).choose (d'' + 3) = m.choose (d'' + 2) + m.choose (d'' + 3) := by
        rw [Nat.choose_succ_succ, add_comm]
      have hur_lt : macaulayUpper (d'' + 1) r < (m + 1).choose (d'' + 2) := by
        have hle_u : macaulayUpper (d'' + 1) (macaulayLowerGreen (d'' + 1) r) ≤
            m.choose (d'' + 2) := by
          have := macaulayUpper_mono (d'' + 1) hpred_lt.le
          rwa [macaulayUpper_choose (by omega) (by omega), show m - 1 + 1 = m by omega] at this
        have := (ih r).1.symm; omega
      refine ⟨?_, ?_⟩
      · rw [hul_a, hu_a, hpas2, ← (ih r).1]; omega
      · rw [hu_a, macaulayLowerGreen_choose_add (by omega) (by omega) hur_lt,
          show m + 1 - 1 = m by omega, (ih r).2, hul_a]

/-- **Macaulay sum bound**: if `b : Fin (d + 1) → ℕ` (`1 ≤ d`) satisfies `1 ≤ b (Fin.last d) →
1 ≤ b 0` and `b e.succ ≤ Nat.macaulayUpper e.val (b e.castSucc)` for all `e : Fin d` with
`1 ≤ e.val`, then `b (Fin.last d) ≤ PaperLib.Nat.macaulayLowerGreen d (∑ e, b e)`. -/
theorem macaulaySumBound {d : ℕ} (hd : 1 ≤ d) (b : Fin (d + 1) → ℕ)
    (h0 : 1 ≤ b (Fin.last d) → 1 ≤ b 0)
    (hstep : ∀ e : Fin d, 1 ≤ e.val → b e.succ ≤ macaulayUpper e.val (b e.castSucc)) :
    b (Fin.last d) ≤ macaulayLowerGreen d (∑ e, b e) := by
  induction d with
  | zero => omega
  | succ d' ih =>
    rcases d' with _ | d''
    · rw [Fin.sum_univ_two, macaulayLowerGreen_one]
      by_cases hlast : b (Fin.last 1) = 0
      · rw [hlast]; exact Nat.zero_le _
      · have hb0 := h0 (Nat.pos_of_ne_zero hlast); change b 1 ≤ b 0 + b 1 - 1; omega
    · by_cases hlast : b (Fin.last (d'' + 2)) = 0
      · rw [hlast]; exact Nat.zero_le _
      · have hb0 : 1 ≤ b 0 := h0 (Nat.pos_of_ne_zero hlast)
        let b' : Fin (d'' + 2) → ℕ := fun i ↦ b i.castSucc
        have hih := ih (by omega) b' (fun _ ↦ hb0) fun e he ↦ hstep e.castSucc he
        set S := ∑ i, b' i
        set x := b (Fin.last (d'' + 2))
        have hsum : ∑ e : Fin (d'' + 3), b e = S + x := Fin.sum_univ_castSucc b
        have hstep_top : x ≤ macaulayUpper (d'' + 1) (b' (Fin.last (d'' + 1))) := by
          simpa [b', x] using hstep (Fin.last (d'' + 1)) (by simp)
        set M := macaulayUpper (d'' + 1) (macaulayLowerGreen (d'' + 1) S)
        have hxM : x ≤ M := hstep_top.trans (macaulayUpper_mono (d'' + 1) hih)
        have hadd_le : ∀ m k : ℕ,
            macaulayLowerGreen (d'' + 2) (m + k) ≤ macaulayLowerGreen (d'' + 2) m + k := by
          intro m k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [← add_assoc]
            exact (macaulayLowerGreen_succ_le (by omega) _).trans (by omega)
        obtain ⟨hS_add, hS_lg⟩ := add_macaulayUpper_macaulayLowerGreen (d := d'' + 1) (by omega) S
        have hdiff := hadd_le (S + x) (M - x)
        rw [show S + x + (M - x) = S + M by omega, hS_add, hS_lg] at hdiff
        rw [hsum]
        change x ≤ macaulayLowerGreen (d'' + 2) (S + x)
        omega

private lemma macaulayCascade_macaulayUpper (e y : ℕ) :
    macaulayCascade (e + 1) (macaulayUpper e y) =
      Fin.cons 0 (fun j : Fin e ↦ macaulayCascade e y j + 1) := by
  let v : Fin (e + 1) → ℕ := Fin.cons 0 (fun j ↦ macaulayCascade e y j + 1)
  have hv_mono : StrictMono v := by
    intro i j hij
    refine Fin.cases (fun hj ↦ ?_) (fun i' hi' ↦ ?_) i hij
    · refine Fin.cases (fun h ↦ False.elim (lt_irrefl _ h)) (fun j' _ ↦ ?_) j hj
      simp [v]
    · refine Fin.cases (fun h ↦ False.elim ((Fin.zero_le _).not_gt h)) (fun j' hj ↦ ?_) j hi'
      simp only [v, Fin.cons_succ]
      exact Nat.add_lt_add_right (strictMono_macaulayCascade e y (Fin.succ_lt_succ_iff.mp hj)) 1
  have hv_val : macaulayBinomVal (e + 1) v = macaulayUpper e y := by
    rw [macaulayBinomVal_def, Fin.sum_univ_succ, macaulayUpper_def]
    simp [v]
  rw [← hv_val]
  exact eq_macaulayCascade_of_strictMono hv_mono

/-- For `1 ≤ e` and `y : ℕ`, `(y^{\langle e \rangle})_{\langle e + 1 \rangle} + y =
y^{\langle e \rangle}`. -/
theorem macaulayLowerGreen_macaulayUpper_add {e : ℕ} (he : 1 ≤ e) (y : ℕ) :
    macaulayLowerGreen (e + 1) (macaulayUpper e y) + y = macaulayUpper e y := by
  rw [macaulayLowerGreen, macaulayCascade_macaulayUpper, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Nat.zero_sub, Fin.val_zero, Nat.choose_zero_succ, zero_add,
    Fin.cons_succ, Nat.add_sub_cancel, Fin.val_succ]
  conv_lhs => rhs; rw [← macaulayBinomVal_macaulayCascade he y, macaulayBinomVal_def]
  rw [← Finset.sum_add_distrib, macaulayUpper_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.choose_succ_succ, add_comm]

/-- For all `e, y : ℕ`, incrementing `y^{\langle e \rangle}` by `1` leaves its
`(e + 1)`-st Green lower operator unchanged:
`(y^{\langle e \rangle} + 1)_{\langle e + 1 \rangle} =
(y^{\langle e \rangle})_{\langle e + 1 \rangle}`. -/
theorem macaulayLowerGreen_macaulayUpper_succ (e y : ℕ) :
    macaulayLowerGreen (e + 1) (macaulayUpper e y + 1) =
      macaulayLowerGreen (e + 1) (macaulayUpper e y) := by
  classical
  set M := macaulayUpper e y
  set v : Fin (e + 1) → ℕ := macaulayCascade (e + 1) M
  have hv_mono : StrictMono v := strictMono_macaulayCascade (e + 1) M
  have hv0 : v 0 = 0 := by simp [v, M, macaulayCascade_macaulayUpper]
  have hv_ge : ∀ i : Fin (e + 1), i.val ≤ v i := fun i ↦ by
    have h0 := strictMono_le_sub_local hv_mono (Fin.zero_le i)
    simp only [Fin.val_zero, Nat.sub_zero] at h0
    omega
  have hv_val : macaulayBinomVal (e + 1) v = M := macaulayBinomVal_macaulayCascade (by omega) M
  set S : Finset (Fin (e + 1)) := Finset.univ.filter (fun i ↦ i.val + 1 ≤ v i)
  have h0_not_mem : (0 : Fin (e + 1)) ∉ S := by
    simp [S, hv0]
  let j₀ : Fin (e + 1) :=
    if hS : S.Nonempty then ⟨(S.min' hS).val - 1, by omega⟩ else Fin.last e
  have hj₀_eq : ∀ i : Fin (e + 1), i ≤ j₀ → v i = i.val := by
    intro i hi
    have hi_not_mem : i ∉ S := by
      by_cases hS : S.Nonempty
      · intro hiS
        have hmin : S.min' hS ≤ i := Finset.min'_le S i hiS
        have hmin_pos : 1 ≤ (S.min' hS).val := by
          by_contra h0
          have h0eq : S.min' hS = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          exact h0_not_mem (h0eq ▸ Finset.min'_mem S hS)
        have hle : i.val ≤ (S.min' hS).val - 1 := by simpa [j₀, hS, Fin.le_def] using hi
        have hge : (S.min' hS).val ≤ i.val := hmin
        omega
      · intro hiS; exact hS ⟨i, hiS⟩
    have hlt : v i < i.val + 1 := by simpa [S] using hi_not_mem
    have hge := hv_ge i
    omega
  have hv_j₀ : v j₀ = j₀.val := hj₀_eq j₀ le_rfl
  have hv_after : ∀ i : Fin e, i.castSucc = j₀ → i.succ.val + 1 ≤ v i.succ := by
    intro i hi
    by_cases hS : S.Nonempty
    · have hmin_pos : 1 ≤ (S.min' hS).val := by
        by_contra h0
        have h0eq : S.min' hS = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        exact h0_not_mem (h0eq ▸ Finset.min'_mem S hS)
      have hsucc_eq : i.succ = S.min' hS := by
        ext
        have hval : i.val = (S.min' hS).val - 1 := by
          simpa [j₀, hS] using congrArg Fin.val hi
        simp [hval]; omega
      have hmem : i.succ ∈ S := hsucc_eq ▸ Finset.min'_mem S hS
      simpa [S] using hmem
    · have hval : i.val = e := by simpa [j₀, hS] using congrArg Fin.val hi
      omega
  let w : Fin (e + 1) → ℕ := Function.update v j₀ (j₀.val + 1)
  have hw_mono : StrictMono w := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    by_cases h1 : i.succ = j₀
    · have hne : i.castSucc ≠ j₀ := by
        intro heq; have := congrArg Fin.val (heq.trans h1.symm); simp at this
      have hle : i.castSucc ≤ j₀ := by rw [← h1]; exact Fin.castSucc_lt_succ.le
      rw [show w i.castSucc = v i.castSucc from Function.update_of_ne hne _ _,
        show w i.succ = j₀.val + 1 by rw [h1]; exact Function.update_self _ _ _,
        hj₀_eq i.castSucc hle]
      have hval : j₀.val = i.val + 1 := by simpa using congrArg Fin.val h1.symm
      simp [hval]
    · by_cases h2 : i.castSucc = j₀
      · rw [show w i.castSucc = j₀.val + 1 by rw [h2]; exact Function.update_self _ _ _,
          show w i.succ = v i.succ from Function.update_of_ne h1 _ _]
        have hge := hv_after i h2
        have hval : j₀.val = i.val := by simpa using congrArg Fin.val h2.symm
        simp [hval] at hge ⊢
        omega
      · rw [show w i.castSucc = v i.castSucc from Function.update_of_ne h2 _ _,
          show w i.succ = v i.succ from Function.update_of_ne h1 _ _]
        exact hv_mono Fin.castSucc_lt_succ
  have hw_val : macaulayBinomVal (e + 1) w = M + 1 := by
    rw [macaulayBinomVal_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), ← hv_val,
      macaulayBinomVal_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hrest :
        ∑ x ∈ Finset.univ.erase j₀, (w x).choose (x.val + 1) =
          ∑ x ∈ Finset.univ.erase j₀, (v x).choose (x.val + 1) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [show w x = v x from Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _]
    rw [hrest, show w j₀ = j₀.val + 1 from Function.update_self _ _ _, hv_j₀,
      Nat.choose_self, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _), zero_add, add_comm]
  have hcas_w : macaulayCascade (e + 1) (M + 1) = w := by
    rw [← hw_val]
    exact eq_macaulayCascade_of_strictMono hw_mono
  rw [macaulayLowerGreen, macaulayLowerGreen, hcas_w,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hrest :
      ∑ x ∈ Finset.univ.erase j₀, (w x - 1).choose (x.val + 1) =
        ∑ x ∈ Finset.univ.erase j₀, (v x - 1).choose (x.val + 1) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [show w x = v x from Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _]
  rw [hrest, show w j₀ = j₀.val + 1 from Function.update_self _ _ _, Nat.add_sub_cancel,
    show macaulayCascade (e + 1) M j₀ = j₀.val from hv_j₀,
    Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _),
    Nat.choose_eq_zero_of_lt (by omega : j₀.val - 1 < j₀.val + 1)]

/-- **Green--Macaulay inductive numerical inequality**: for `2 ≤ d` and `a, b : ℕ`, if
`a ≤ a_{\langle d \rangle} + b_{\langle d - 1 \rangle}`, then `a ≤ (a + b)_{\langle d \rangle}`. -/
theorem le_macaulayLowerGreen_add {d a b : ℕ} (hd : 2 ≤ d)
    (h : a ≤ macaulayLowerGreen d a + macaulayLowerGreen (d - 1) b) :
    a ≤ macaulayLowerGreen d (a + b) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have he : 1 ≤ e := by omega
  simp only [Nat.add_sub_cancel] at h
  set y := macaulayLowerGreen e b
  set M := macaulayUpper e y
  have hadd_le : ∀ m k : ℕ,
      macaulayLowerGreen (e + 1) (m + k) ≤ macaulayLowerGreen (e + 1) m + k := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc]
      exact (macaulayLowerGreen_succ_le (by omega) _).trans (by omega)
  have hle_self : ∀ k : ℕ, macaulayLowerGreen (e + 1) k ≤ k := fun k ↦ by
    simpa using hadd_le 0 k
  have ha_le_M : a ≤ M := by
    by_contra hlt
    have hM1 : M + 1 ≤ a := by omega
    have hsub := hadd_le (M + 1) (a - (M + 1))
    rw [Nat.add_sub_cancel' hM1, macaulayLowerGreen_macaulayUpper_succ e y] at hsub
    have hMy := macaulayLowerGreen_macaulayUpper_add he y
    have ha_self := hle_self a
    omega
  obtain ⟨hb_add, hb_lg⟩ := add_macaulayUpper_macaulayLowerGreen he b
  change b + M = macaulayUpper e b at hb_add
  change macaulayLowerGreen (e + 1) (macaulayUpper e b) = M at hb_lg
  have hdiff := hadd_le (a + b) (M - a)
  rw [show a + b + (M - a) = b + M by omega, hb_add, hb_lg] at hdiff
  omega

end PaperLib.Nat

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial Finset

/-! ### 3. Strongly stable monomial sets and combinatorial Green bound -/

/-- A degree-`d` monomial exponent set `M ⊆ monomialExpFinset n d` is **strongly stable**
(Borel-fixed in characteristic zero) if whenever `u ∈ M` and `i < j` with `1 ≤ u j`, the
shifted exponent `u - Finsupp.single j 1 + Finsupp.single i 1` also belongs to `M`. -/
structure IsStronglyStableExpFinset (n d : ℕ) (M : Finset (Fin (n + 1) →₀ ℕ)) : Prop where
  /-- Every exponent vector in `M` has total degree `d`. -/
  subset : M ⊆ monomialExpFinset n d
  /-- Shifting a unit of degree from a larger index `j` to a smaller index `i` stays in `M`. -/
  shift_mem : ∀ u ∈ M, ∀ i j : Fin (n + 1), i < j → 1 ≤ u j →
    u - Finsupp.single j 1 + Finsupp.single i 1 ∈ M

/-- The empty exponent set is strongly stable. -/
theorem isStronglyStableExpFinset_empty (n d : ℕ) : IsStronglyStableExpFinset n d ∅ :=
  ⟨empty_subset _, fun _ hu ↦ (notMem_empty _ hu).elim⟩

/-- The full degree-`d` exponent set `monomialExpFinset n d` is strongly stable. -/
theorem isStronglyStableExpFinset_monomialExpFinset (n d : ℕ) :
    IsStronglyStableExpFinset n d (monomialExpFinset n d) := by
  refine ⟨Subset.rfl, fun u hu i j _ huj ↦ ?_⟩
  rw [mem_monomialExpFinset] at hu ⊢
  have hsub : u - Finsupp.single j 1 + Finsupp.single j 1 = u := by
    ext s; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h <;> subst_vars <;> omega
  have hdeg := congrArg Finsupp.degree hsub
  rw [map_add, Finsupp.degree_single] at hdeg
  rw [map_add, Finsupp.degree_single]; omega

/-- **Positive non-vacuity example for `IsStronglyStableExpFinset`**: the singleton `{X_0^d}` is a
nonempty strongly stable set of degree-`d` exponents (and proper whenever `1 ≤ n` and `1 ≤ d`). -/
theorem isStronglyStableExpFinset_singleton_zero (n d : ℕ) :
    IsStronglyStableExpFinset n d {Finsupp.single (0 : Fin (n + 1)) d} := by
  refine ⟨singleton_subset_iff.mpr (mem_monomialExpFinset.mpr (Finsupp.degree_single 0 d)),
    fun u hu i j hij huj ↦ ?_⟩
  rw [mem_singleton] at hu
  subst hu
  have hj0 : (0 : Fin (n + 1)) ≠ j := (lt_of_le_of_lt (Fin.zero_le i) hij).ne
  simp [hj0] at huj

/-- **Negative non-vacuity example for `IsStronglyStableExpFinset`**: for `1 ≤ n` and `1 ≤ d`, the
singleton `{X_n^d}` is not strongly stable because shifting `X_n` to `X_0` leaves the set. -/
theorem not_isStronglyStableExpFinset_singleton_last {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ¬ IsStronglyStableExpFinset n d {Finsupp.single (Fin.last n) d} := by
  intro hss
  have hlt : (0 : Fin (n + 1)) < Fin.last n := Fin.lt_def.mpr (by simp; omega)
  have hlast : 1 ≤ (Finsupp.single (Fin.last n) d) (Fin.last n) := by simp; omega
  have hmem := hss.shift_mem _ (mem_singleton_self _) 0 (Fin.last n) hlt hlast
  rw [mem_singleton] at hmem
  have h0 := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f 0) hmem
  simp [hlt.ne] at h0

private lemma finsuppSnoc_sub_add_eq {n' : ℕ} {v : Fin (n' + 1) →₀ ℕ} {i : Fin (n' + 1)} {m : ℕ}
    (hvi : 1 ≤ v i) :
    finsuppSnoc (v - Finsupp.single i 1) m - Finsupp.single (Fin.last (n' + 1)) 1 +
      Finsupp.single i.castSucc 1 = finsuppSnoc v (m - 1) := by
  ext k
  refine Fin.lastCases (by simp [Fin.castSucc_ne_last]) (fun r ↦ ?_) k
  simp only [add_apply, Finsupp.tsub_apply, finsuppSnoc_castSucc, Finsupp.single_apply,
    Fin.castSucc_inj]
  by_cases h : r = i
  · subst h; simp; omega
  · simp [h]

private lemma degree_eq_sum_univ_local {N : ℕ} (e : Fin N →₀ ℕ) :
    e.degree = ∑ i : Fin N, e i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) fun _ _ hi ↦ by simpa using hi

private lemma mem_of_finsuppSnoc_zero_mem_of_isStronglyStable {n' d : ℕ}
    {M : Finset (Fin (n' + 2) →₀ ℕ)} (hM : IsStronglyStableExpFinset (n' + 1) d M)
    (h0 : finsuppSnoc (0 : Fin (n' + 1) →₀ ℕ) d ∈ M) :
    M = monomialExpFinset (n' + 1) d := by
  refine Subset.antisymm hM.subset fun u hu ↦ ?_
  suffices ∀ k, ∀ w ∈ monomialExpFinset (n' + 1) d,
      (∑ i : Fin (n' + 1), w i.castSucc) = k → w ∈ M from this _ u hu rfl
  intro k
  induction k with
  | zero =>
    intro w hw hsum
    have hw_zero : ∀ i : Fin (n' + 1), w i.castSucc = 0 := fun i ↦ by
      have := Finset.single_le_sum (f := fun r : Fin (n' + 1) ↦ w r.castSucc)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
    have hw_last : w (Fin.last (n' + 1)) = d := by
      have hd := mem_monomialExpFinset.mp hw
      rw [degree_eq_sum_univ_local, Fin.sum_univ_castSucc, hsum, zero_add] at hd; exact hd
    exact (show w = finsuppSnoc 0 d from
      Finsupp.ext (Fin.lastCases (by simpa using hw_last) (fun i ↦ by simpa using hw_zero i))) ▸ h0
  | succ k ih =>
    intro w hw hsum
    have hex : ∃ i : Fin (n' + 1), 1 ≤ w i.castSucc := by
      by_contra! hall
      have hsum0 : ∑ i : Fin (n' + 1), w i.castSucc = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by have := hall i; omega
      omega
    obtain ⟨i, hi⟩ := hex
    let w' := w - Finsupp.single i.castSucc 1 + Finsupp.single (Fin.last (n' + 1)) 1
    have hsum' : ∑ r : Fin (n' + 1), w' r.castSucc = k := by
      have hdeg_w' : w'.degree = d := by
        have hw'0 : w'.degree + 1 = w.degree + 1 := by
          have := congrArg Finsupp.degree (show w - Finsupp.single i.castSucc 1 +
              Finsupp.single i.castSucc 1 = w by
            ext r; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with h <;> subst_vars <;> omega)
          rw [map_add, Finsupp.degree_single] at this
          rw [map_add, Finsupp.degree_single]; omega
        rw [mem_monomialExpFinset.mp hw] at hw'0; omega
      have hlast' : w' (Fin.last (n' + 1)) = w (Fin.last (n' + 1)) + 1 := by
        simp [w', Fin.castSucc_ne_last i]
      have hd := mem_monomialExpFinset.mp hw
      rw [degree_eq_sum_univ_local, Fin.sum_univ_castSucc] at hd
      rw [degree_eq_sum_univ_local, Fin.sum_univ_castSucc, hlast'] at hdeg_w'
      omega
    have hw'_mem : w' ∈ monomialExpFinset (n' + 1) d := by
      rw [mem_monomialExpFinset, degree_eq_sum_univ_local, Fin.sum_univ_castSucc, hsum']
      have hd := mem_monomialExpFinset.mp hw
      rw [degree_eq_sum_univ_local, Fin.sum_univ_castSucc, hsum] at hd
      have hlast' : w' (Fin.last (n' + 1)) = w (Fin.last (n' + 1)) + 1 := by
        simp [w', Fin.castSucc_ne_last i]
      omega
    have hw_eq : w' - Finsupp.single (Fin.last (n' + 1)) 1 + Finsupp.single i.castSucc 1 = w := by
      ext r
      refine Fin.lastCases (by simp [w', Fin.castSucc_ne_last i]) (fun s ↦ ?_) r
      simp only [w', add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.castSucc_inj]
      by_cases h : s = i
      · subst h; simp; omega
      · simp [h]
    have hw'_last_pos : 1 ≤ w' (Fin.last (n' + 1)) := by simp [w', Fin.castSucc_ne_last i]
    exact hw_eq ▸ hM.shift_mem w' (ih w' hw'_mem hsum') i.castSucc (Fin.last (n' + 1))
      (Fin.castSucc_lt_last i) hw'_last_pos

/-- **Combinatorial Green bound for strongly stable sets**: for `1 ≤ n`, `1 ≤ d`, and any
strongly stable set `M` of degree-`d` exponents in `n + 1` variables,
`#{u ∈ monomialExpFinset n d \ M | u (Fin.last n) = 0} ≤
PaperLib.Nat.macaulayLowerGreen d #(monomialExpFinset n d \ M)`. -/
theorem card_sdiff_last_zero_le_macaulayLowerGreen {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {M : Finset (Fin (n + 1) →₀ ℕ)} (hM : IsStronglyStableExpFinset n d M) :
    #{u ∈ monomialExpFinset n d \ M | u (Fin.last n) = 0} ≤
      PaperLib.Nat.macaulayLowerGreen d #(monomialExpFinset n d \ M) := by
  classical
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let C : Fin (d + 1) → Finset (Fin (n' + 1) →₀ ℕ) := fun e ↦
    {v ∈ monomialExpFinset n' e.val | finsuppSnoc v (d - e.val) ∉ M}
  let b : Fin (d + 1) → ℕ := fun e ↦ #(C e)
  have hsum : ∑ e : Fin (d + 1), b e = #(monomialExpFinset (n' + 1) d \ M) := by
    have hpart : monomialExpFinset (n' + 1) d \ M =
        (Finset.univ : Finset (Fin (d + 1))).biUnion fun e ↦
          (C e).map ⟨fun v ↦ finsuppSnoc v (d - e.val), finsuppSnoc_injective _⟩ := by
      ext u
      simp only [mem_sdiff, mem_monomialExpFinset, mem_biUnion, mem_univ, true_and, mem_map,
        Function.Embedding.coeFn_mk, mem_filter, C]
      constructor
      · rintro ⟨hdeg, huM⟩
        have hlast_le : u (Fin.last (n' + 1)) ≤ d := by
          rw [← hdeg, degree_eq_sum_univ_local]
          exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ _)
        let e : Fin (d + 1) := ⟨d - u (Fin.last (n' + 1)), by omega⟩
        have heq : d - e.val = u (Fin.last (n' + 1)) := by simp [e]; omega
        refine ⟨e, finsuppInit u, ⟨⟨?_, ?_⟩, ?_⟩⟩
        · have hdeg' := congrArg Finsupp.degree (finsuppSnoc_init_last u)
          rw [degree_snoc, hdeg] at hdeg'; simp only [e]; omega
        · rwa [heq, finsuppSnoc_init_last]
        · rw [heq, finsuppSnoc_init_last]
      · rintro ⟨e, v, ⟨hv_deg, hvM⟩, rfl⟩
        exact ⟨by rw [degree_snoc, hv_deg]; have := e.isLt; omega, hvM⟩
    have hdisj : (Set.univ : Set (Fin (d + 1))).PairwiseDisjoint
        (fun e ↦ (C e).map ⟨fun v ↦ finsuppSnoc v (d - e.val), finsuppSnoc_injective _⟩) := by
      intro e₁ _ e₂ _ hne; rw [Function.onFun, disjoint_left]; intro u hu₁ hu₂
      obtain ⟨v₁, _, rfl⟩ := mem_map.mp hu₁; obtain ⟨v₂, _, heq⟩ := mem_map.mp hu₂
      have hlast := congrArg (fun f : Fin (n' + 2) →₀ ℕ ↦ f (Fin.last (n' + 1))) heq
      simp only [Function.Embedding.coeFn_mk, finsuppSnoc_last] at hlast
      exact hne (Fin.ext (by have := e₁.isLt; have := e₂.isLt; omega))
    rw [hpart, card_biUnion (by simpa using hdisj)]
    exact sum_congr rfl fun e _ ↦ by simp [b]
  have hlast_eq : b (Fin.last d) =
      #{u ∈ monomialExpFinset (n' + 1) d \ M | u (Fin.last (n' + 1)) = 0} := by
    have hbij : {u ∈ monomialExpFinset (n' + 1) d \ M | u (Fin.last (n' + 1)) = 0} =
        (C (Fin.last d)).map ⟨fun v ↦ finsuppSnoc v 0, finsuppSnoc_injective 0⟩ := by
      ext u
      simp only [mem_filter, mem_sdiff, mem_monomialExpFinset, mem_map,
        Function.Embedding.coeFn_mk, C, Fin.val_last, Nat.sub_self]
      constructor
      · rintro ⟨⟨hdeg, huM⟩, hu0⟩
        refine ⟨finsuppInit u, ⟨?_, ?_⟩, ?_⟩
        · have hdeg' := congrArg Finsupp.degree (finsuppSnoc_init_last u)
          rw [degree_snoc, hu0, zero_add, hdeg] at hdeg'; exact hdeg'
        · rwa [← hu0, finsuppSnoc_init_last]
        · rw [← hu0, finsuppSnoc_init_last]
      · rintro ⟨v, ⟨hv_deg, hvM⟩, rfl⟩
        exact ⟨⟨by rw [degree_snoc, zero_add, hv_deg], hvM⟩, finsuppSnoc_last v 0⟩
    rw [hbij, card_map]
  have h0 : 1 ≤ b (Fin.last d) → 1 ≤ b 0 := fun hpos ↦ by
    by_contra! hb0
    have hC0 : C 0 = ∅ := card_eq_zero.mp (by dsimp only [b] at hb0; omega)
    have h0_mem : finsuppSnoc (0 : Fin (n' + 1) →₀ ℕ) d ∈ M := by
      by_contra hnot
      have hmem : (0 : Fin (n' + 1) →₀ ℕ) ∈ C 0 := by simp [C, mem_monomialExpFinset, hnot]
      rw [hC0] at hmem; exact notMem_empty _ hmem
    have hsdiff := sdiff_eq_empty_iff_subset.mpr
      (mem_of_finsuppSnoc_zero_mem_of_isStronglyStable hM h0_mem).ge
    rw [hsdiff, filter_empty, card_empty] at hlast_eq; omega
  have hstep : ∀ e : Fin d, 1 ≤ e.val →
      b e.succ ≤ _root_.Nat.macaulayUpper e.val (b e.castSucc) := by
    intro e he
    have hsub : C e.succ ⊆ expDownExt n' e.val (C e.castSucc) := by
      intro v hv; simp only [C, Fin.val_succ, mem_filter] at hv
      refine mem_expDownExt.mpr ⟨hv.1, fun i hi ↦ ?_⟩
      simp only [C, Fin.val_castSucc, mem_filter, mem_monomialExpFinset]
      refine ⟨?_, fun hmem ↦ hv.2 ?_⟩
      · have hdeg := congrArg Finsupp.degree
          (show v - Finsupp.single i 1 + Finsupp.single i 1 = v by
            ext k; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with h <;> subst_vars <;> omega)
        rw [map_add, Finsupp.degree_single, mem_monomialExpFinset.mp hv.1] at hdeg; omega
      · have hlast_pos : 1 ≤ (finsuppSnoc (v - Finsupp.single i 1) (d - e.val))
            (Fin.last (n' + 1)) := by rw [finsuppSnoc_last]; have := e.isLt; omega
        have hstep_M := hM.shift_mem _ hmem i.castSucc (Fin.last (n' + 1))
          (Fin.castSucc_lt_last i) hlast_pos
        rwa [finsuppSnoc_sub_add_eq hi, show d - e.val - 1 = d - (e.val + 1) by omega] at hstep_M
    exact (card_le_card hsub).trans
      (card_expDownExt_le_macaulayUpper n' e.val he _ (filter_subset _ _))
  rw [← hlast_eq, ← hsum]
  exact PaperLib.Nat.macaulaySumBound hd b h0 hstep

end PaperLib.MvPolynomial
