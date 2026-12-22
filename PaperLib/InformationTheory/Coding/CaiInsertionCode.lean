/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Words.BoundedPeriodFree
public import PaperLib.Combinatorics.Words.InversionCount
public import PaperLib.InformationTheory.Coding.InsertionReconstruction

/-!
# Cai–Kiah–Nguyen–Yaakobi Single-Insertion Reconstruction Codes

This module formalizes the binary $2$-read single-insertion reconstruction code
`Set.caiInsertionReconstructionCode` of Cai, Kiah, Nguyen, and Yaakobi, proves that it is a
$(1, 2)$-insertion reconstruction code over any binary ordered alphabet
(`Set.isInsertionReconstructionCode_caiInsertionReconstructionCode`), establishes the pigeonhole
cardinality lower bound $|C| \ge 2^n / (4 (\lceil \log_2 n \rceil + 4))$
(`Set.exists_caiInsertionReconstructionCode_card_ge`), proves the $2$-read cardinality upper bound
$|C| \le 2 \cdot 2^n / \max(1, \lfloor \log_2 n / 4 \rfloor)$ for $n \ge 16$
(`Set.card_le_of_isInsertionReconstructionCode_two`), and deduces the double-logarithmic
asymptotic redundancy bounds
$\log_2 \max(1, \lfloor \log_2 n / 4 \rfloor) - 1 \le r^+(n, 1, 2) \le
\log_2(\log_2 \max(n, 2) + 5) + 2$. All results are proved unconditionally under standard Lean
axioms.

## Main definitions

* `Set.caiInsertionReconstructionCode`: the Cai–Kiah–Nguyen–Yaakobi code $\mathcal{C}(n, P, c, d)$
  combining $(2, 2P)$-bounded-period-freeness, inversion-count congruence modulo $1 + P$, and
  parity of non-minimal symbols.

## Main results

* `Set.caiInsertionReconstructionCode_def`, `Set.mem_caiInsertionReconstructionCode_iff`:
  definitional and membership characterizations of `Set.caiInsertionReconstructionCode`.
* `Set.isInsertionReconstructionCode_caiInsertionReconstructionCode`: $(1, 2)$-insertion
  reconstruction validity over any binary ordered alphabet.
* `Set.exists_caiInsertionReconstructionCode_card_ge`: pigeonhole cardinality lower bound
  $|C| \ge 2^n / (4 (\lceil \log_2 n \rceil + 4))$.
* `Set.card_le_of_isInsertionReconstructionCode_two`: $2$-read cardinality upper bound via binary
  block decomposition and Type-A clique avoidance.
* `Set.optimalInsertionRedundancy_two_upper_clog`, `Set.optimalInsertionRedundancy_two_upper`,
  `Set.optimalInsertionRedundancy_two_lower`: upper and lower bounds for $r^+(n, 1, 2)$.
* `Set.caiInsertionReconstructionCode_bool_witness`: concrete positive membership, negative
  membership, and reconstruction witnesses over `Bool`.

## References

* K. Cai, H. M. Kiah, T. T. Nguyen, and E. Yaakobi, *Coding for Sequence Reconstruction for Single
  Edits*, IEEE Trans. Inform. Theory (2021), `doi:10.1109/tit.2021.3122798`.
* V. I. Levenshtein, *Efficient Reconstruction of Sequences from Their Subsequences or
  Supersequences*, J. Combin. Theory Ser. A (2001), `doi:10.1006/jcta.2000.3081`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, ISBN 0-444-85193-3.
* R. M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
  `doi:10.1017/cbo9780511808968`, ISBN 0-521-84504-1.
* Zuo Ye, Xin Liu, Xiande Zhang, Gennian Ge, *Reconstruction of Sequences Distorted by Two
  Insertions*, arXiv:2302.09798 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Set

/-! ### 1. Cai–Kiah–Nguyen–Yaakobi code construction and correctness -/

/-- The **Cai–Kiah–Nguyen–Yaakobi $(1, 2)$-insertion reconstruction code** $\mathcal{C}(n, P, c, d)$
consisting of length-$n$ words in $R_\alpha(n, 2, 2P)$ with fixed inversion residue modulo $1 + P$
and fixed parity of non-minimal symbols. -/
def caiInsertionReconstructionCode (α : Type*) [LinearOrder α] [Fintype α] (n P : ℕ)
    (c : ZMod (1 + P)) (d : ZMod 2) : Set (Fin n → α) :=
  {x | (List.ofFn x).IsBoundedPeriodFree 2 (2 * P) ∧
    ((List.ofFn x).inversionCount : ZMod (1 + P)) = c ∧
    ((Finset.univ.filter fun i ↦ ∃ u : α, u < x i).card : ZMod 2) = d}

/-- Definitional expansion of `Set.caiInsertionReconstructionCode`. -/
theorem caiInsertionReconstructionCode_def (α : Type*) [LinearOrder α] [Fintype α] (n P : ℕ)
    (c : ZMod (1 + P)) (d : ZMod 2) :
    caiInsertionReconstructionCode α n P c d =
      {x | (List.ofFn x).IsBoundedPeriodFree 2 (2 * P) ∧
        ((List.ofFn x).inversionCount : ZMod (1 + P)) = c ∧
        ((Finset.univ.filter fun i ↦ ∃ u : α, u < x i).card : ZMod 2) = d} := by rfl

/-- Membership characterization for `Set.caiInsertionReconstructionCode`. -/
@[simp, grind =]
theorem mem_caiInsertionReconstructionCode_iff {α : Type*} [LinearOrder α] [Fintype α]
    {n P : ℕ} {c : ZMod (1 + P)} {d : ZMod 2} {x : Fin n → α} :
    x ∈ caiInsertionReconstructionCode α n P c d ↔
      (List.ofFn x).IsBoundedPeriodFree 2 (2 * P) ∧
        ((List.ofFn x).inversionCount : ZMod (1 + P)) = c ∧
        ((Finset.univ.filter fun i ↦ ∃ u : α, u < x i).card : ZMod 2) = d := by rfl

private lemma hasBoundedPeriod_altWord_two {α : Type*} {a b : α} (m : ℕ) (hm : 1 ≤ m) :
    (List.altWord a b (2 * m)).HasBoundedPeriod 2 := by
  rw [List.hasBoundedPeriod_iff_getElem]
  simp only [List.length_altWord]
  refine ⟨by decide, by omega, fun i hi ↦ ?_⟩
  have hi0 : i < (List.altWord a b (2 * m)).length := by rw [List.length_altWord]; omega
  have hi2 : i + 2 < (List.altWord a b (2 * m)).length := by rw [List.length_altWord]; exact hi
  rw [List.getElem_altWord _ _ _ i hi0, List.getElem_altWord _ _ _ (i + 2) hi2,
    Nat.add_mod, show 2 % 2 = 0 by decide, add_zero, Nat.mod_mod]

private lemma count_altWord_odd {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ m : ℕ, (List.altWord a b (2 * m + 1)).count a = m + 1 ∧
      (List.altWord a b (2 * m + 1)).count b = m
  | 0 => by simp [hab]
  | m + 1 => by
    have ih := count_altWord_odd hab m
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, List.altWord_succ, List.altWord_succ,
      List.count_cons_self, List.count_cons_of_ne hab, List.count_cons_of_ne hab.symm,
      List.count_cons_self, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

private lemma card_filter_eq_count {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) (b₀ : α) :
    (Finset.univ.filter fun i : Fin n ↦ x i = b₀).card = (List.ofFn x).count b₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter, ih (fun j ↦ x j.succ),
      List.ofFn_succ, List.count_cons]
    by_cases h : x 0 = b₀ <;> simp [h, Nat.add_comm]

private lemma exists_two_lt_of_card_eq_two {α : Type*} [LinearOrder α] [Fintype α]
    (hα : Fintype.card α = 2) : ∃ a₀ b₀ : α, a₀ < b₀ ∧ ∀ z : α, z = a₀ ∨ z = b₀ := by
  obtain ⟨u, v, huv, huniv⟩ := Finset.card_eq_two.mp (Finset.card_univ (α := α) ▸ hα)
  have hcov (z : α) : z = u ∨ z = v := by
    simpa [huniv] using Finset.mem_univ z
  rcases huv.lt_or_gt with hlt | hgt
  · exact ⟨u, v, hlt, hcov⟩
  · exact ⟨v, u, hgt, fun z ↦ (hcov z).symm⟩

/-- **Cai–Kiah–Nguyen–Yaakobi reconstruction theorem**: over any binary ordered alphabet
(`|α| = 2`), for every `n P : ℕ`, `c : ZMod (1 + P)`, and `d : ZMod 2`,
`caiInsertionReconstructionCode α n P c d` is a `(1, 2)`-insertion reconstruction code. -/
theorem isInsertionReconstructionCode_caiInsertionReconstructionCode {α : Type*} [LinearOrder α]
    [Fintype α] (hα : Fintype.card α = 2) {n P : ℕ} (c : ZMod (1 + P))
    (d : ZMod 2) :
    IsInsertionReconstructionCode (caiInsertionReconstructionCode α n P c d) 1 2 := by
  -- Step 1: Reduce intersection size ≥ 2 for distinct codewords to Type-A confusability.
  rw [isInsertionReconstructionCode_iff_forall]
  refine ⟨by decide, fun x hx y hy hne ↦ ?_⟩
  rw [mem_caiInsertionReconstructionCode_iff] at hx hy
  have hle := List.card_inter_insertionBall_one_le_two
    (List.length_ofFn.trans List.length_ofFn.symm) (fun h ↦ hne (List.ofFn_inj.mp h))
  by_contra hlt
  have htype := (List.card_inter_insertionBall_eq_two_iff_typeAConfusable
    (List.length_ofFn.trans List.length_ofFn.symm)
    (fun h ↦ hne (List.ofFn_inj.mp h))).mp (by omega)
  rw [List.typeAConfusable_iff] at htype
  rcases htype with ⟨u, v, a, b, k, hab, hk, hfx, hfy⟩
  -- Step 2: Rule out even and odd alternating-factor lengths using inversion residue and parity.
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul] at hk hfx hfy
    have hm1 : 1 ≤ m := by omega
    have hlen_le : 2 * m ≤ 2 * P := by
      simpa only [List.length_altWord] using (List.isBoundedPeriodFree_iff _ _ _).mp hx.1
        (List.altWord a b (2 * m)) ⟨u, v, hfx.symm⟩ 2 (by decide) (by decide)
        (hasBoundedPeriod_altWord_two m hm1)
    have hdvd : 1 + P ∣ Int.natAbs (((List.ofFn x).inversionCount : ℤ) -
        ((List.ofFn y).inversionCount : ℤ)) :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (by push_cast; rw [hx.2.1, hy.2.1, sub_self]))
    rw [hfx, hfy, List.inversionCount_typeA_diff u v hab m] at hdvd
    have := Nat.le_of_dvd hm1 hdvd
    omega
  · obtain ⟨a₀, b₀, hab₀, hcov⟩ := exists_two_lt_of_card_eq_two hα
    have hiff (z : α) : (∃ w : α, w < z) ↔ z = b₀ := by
      rcases hcov z with rfl | rfl
      · refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun h ↦ absurd h hab₀.ne⟩
        rcases hcov w with hwa | hwb
        · rw [hwa] at hw; exact absurd hw (lt_irrefl _)
        · rw [hwb] at hw; exact absurd hw hab₀.asymm
      · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨a₀, hab₀⟩⟩
    have hcnt (z : Fin n → α) : (Finset.univ.filter fun i ↦ ∃ w : α, w < z i).card =
        (List.ofFn z).count b₀ := by
      simp_rw [hiff]
      exact card_filter_eq_count z b₀
    obtain ⟨hm1, hm2⟩ := count_altWord_odd hab m
    obtain ⟨hn1, hn2⟩ := count_altWord_odd hab.symm m
    have hmem_b0 : b₀ = a ∨ b₀ = b := by
      rcases hcov a with rfl | rfl <;> rcases hcov b with rfl | rfl <;>
        first | exact absurd rfl hab | exact Or.inl rfl | exact Or.inr rfl
    have hdiff : Int.natAbs (((List.ofFn x).count b₀ : ℤ) - ((List.ofFn y).count b₀ : ℤ)) = 1 := by
      rw [hfx, hfy, List.count_append, List.count_append, List.count_append, List.count_append]
      rcases hmem_b0 with rfl | rfl <;> [rw [hm1, hn2]; rw [hm2, hn1]] <;> (push_cast; simp)
    have hdvd2 : 2 ∣ Int.natAbs (((List.ofFn x).count b₀ : ℤ) - ((List.ofFn y).count b₀ : ℤ)) :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (by push_cast; rw [← hcnt x, ← hcnt y, hx.2.2, hy.2.2, sub_self]))
    rw [hdiff] at hdvd2
    omega

/-- **Cai–Kiah–Nguyen–Yaakobi cardinality lower bound**: for every block length `n : ℕ` and binary
ordered alphabet (`|α| = 2`), choosing `P = Nat.clog 2 n + 3` yields a parameter pair `(c, d)`
such that `caiInsertionReconstructionCode α n P c d` is a `(1, 2)`-insertion reconstruction code
of cardinality at least `2 ^ n / (4 * (Nat.clog 2 n + 4))`. -/
theorem exists_caiInsertionReconstructionCode_card_ge {α : Type*} [LinearOrder α] [Fintype α]
    (hα : Fintype.card α = 2) (n : ℕ) :
    ∃ P c d, ∃ C : Finset (Fin n → α),
      P = Nat.clog 2 n + 3 ∧ (C : Set (Fin n → α)) = caiInsertionReconstructionCode α n P c d ∧
      IsInsertionReconstructionCode (C : Set (Fin n → α)) 1 2 ∧
      (2 : ℝ) ^ n / (4 * ((Nat.clog 2 n + 4 : ℕ) : ℝ)) ≤ (C.card : ℝ) := by
  classical
  -- Step 1: Lower-bound the `(2, 2P)`-bounded-period-free set `R` by `2 ^ (n - 1)`.
  let P : ℕ := Nat.clog 2 n + 3
  have : NeZero (1 + P) := ⟨by omega⟩
  let R := Finset.univ.filter fun x : Fin n → α ↦ x ∈ boundedPeriodFreeSet α n 2 (2 * P)
  have hR_coe : (R : Set (Fin n → α)) = boundedPeriodFreeSet α n 2 (2 * P) := by
    ext x; simp [R]
  have hR_card : 2 ^ (n - 1) ≤ R.card := by
    rw [← Set.ncard_coe_finset, hR_coe]
    exact ncard_boundedPeriodFreeSet_ge hα (by omega)
  -- Step 2: Partition `R` into `2 * (1 + P)` syndrome fibers and apply averaging.
  let g : (Fin n → α) → ZMod (1 + P) × ZMod 2 := fun x ↦
    (((List.ofFn x).inversionCount : ZMod (1 + P)),
      ((Finset.univ.filter fun i ↦ ∃ u : α, u < x i).card : ZMod 2))
  let fib (p : ZMod (1 + P) × ZMod 2) : Finset (Fin n → α) := R.filter fun x ↦ g x = p
  have hsum : (∑ p : ZMod (1 + P) × ZMod 2, (fib p).card) = R.card := by
    simpa [fib] using Finset.sum_card_fiberwise_eq_card_filter
      (s := R) (t := (Finset.univ : Finset (ZMod (1 + P) × ZMod 2))) (g := g)
  have hex : ∃ p : ZMod (1 + P) × ZMod 2,
      (2 : ℝ) ^ n / (4 * ((Nat.clog 2 n + 4 : ℕ) : ℝ)) ≤ ((fib p).card : ℝ) := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ ↦ hlt p
    have hsum_lhs : (∑ p : ZMod (1 + P) × ZMod 2, ((fib p).card : ℝ)) = (R.card : ℝ) := by
      exact_mod_cast hsum
    have hcard_prod : (Fintype.card (ZMod (1 + P) × ZMod 2) : ℝ) =
        2 * ((Nat.clog 2 n + 4 : ℕ) : ℝ) := by
      rw [Fintype.card_prod, ZMod.card, ZMod.card, show 1 + P = Nat.clog 2 n + 4 by omega]
      push_cast; ring
    have hpos : ((Nat.clog 2 n + 4 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsum_rhs : (∑ _p : ZMod (1 + P) × ZMod 2,
        (2 : ℝ) ^ n / (4 * ((Nat.clog 2 n + 4 : ℕ) : ℝ))) = (2 : ℝ) ^ n / 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_prod]; field_simp; norm_num
    rw [hsum_lhs, hsum_rhs] at hsum_lt
    have hR_real : ((2 ^ (n - 1) : ℕ) : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR_card
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.zero_sub, pow_zero, Nat.cast_one] at hR_real hsum_lt; linarith
    · rw [show (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) by
        rw [← pow_succ', show n - 1 + 1 = n by omega]] at hsum_lt
      push_cast at hR_real; linarith
  -- Step 3: Identify the heavy fiber with `caiInsertionReconstructionCode α n P c d`.
  rcases hex with ⟨⟨c, d⟩, hcard⟩
  have hcoe : (fib (c, d) : Set (Fin n → α)) = caiInsertionReconstructionCode α n P c d := by
    ext x
    simp only [fib, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter,
      Finset.mem_univ, true_and, R, mem_boundedPeriodFreeSet_iff,
      mem_caiInsertionReconstructionCode_iff, g, Prod.mk.injEq]
  refine ⟨P, c, d, fib (c, d), rfl, hcoe, ?_, hcard⟩
  rw [hcoe]
  exact isInsertionReconstructionCode_caiInsertionReconstructionCode hα c d

/-! ### 2. $(1, 2)$-insertion reconstruction upper bound and redundancy bounds -/

private lemma altWord_cons_true_false_even (a b : Bool) :
    ∀ d : ℕ, [a] ++ List.altWord b a (2 * d) = List.altWord a b (2 * d) ++ [a]
  | 0 => by simp [List.altWord_zero]
  | d + 1 => by
    rw [show 2 * (d + 1) = 2 * d + 1 + 1 by omega, List.altWord_succ, List.altWord_succ,
      List.altWord_succ, List.altWord_succ]
    have ih := altWord_cons_true_false_even a b d
    simp only [List.singleton_append] at ih
    change a :: b :: a :: List.altWord b a (2 * d) = a :: b :: (List.altWord a b (2 * d) ++ [a])
    rw [ih]

private def cliqueWord (L : ℕ) (j : Fin L) : List Bool :=
  List.altWord false true (2 * j.val) ++ [true] ++ List.altWord false true (2 * (L - 1 - j.val))

private lemma length_cliqueWord {L : ℕ} (j : Fin L) : (cliqueWord L j).length = 2 * L - 1 := by
  have := j.isLt
  simp only [cliqueWord, List.length_append, List.length_altWord, List.length_singleton]
  omega

private lemma typeAConfusable_cliqueWord {L : ℕ} {j₁ j₂ : Fin L} (hne : j₁ ≠ j₂) :
    List.TypeAConfusable (cliqueWord L j₁) (cliqueWord L j₂) := by
  have hlt_impl : ∀ {i₁ i₂ : Fin L}, i₁.val < i₂.val →
      List.TypeAConfusable (cliqueWord L i₁) (cliqueWord L i₂) := fun {i₁ i₂} hlt ↦ by
    let d := i₂.val - i₁.val
    have hw1 : cliqueWord L i₁ = List.altWord false true (2 * i₁.val) ++
        List.altWord true false (2 * d) ++
        ([true] ++ List.altWord false true (2 * (L - 1 - i₂.val))) := by
      rw [cliqueWord, show L - 1 - i₁.val = d + (L - 1 - i₂.val) by omega, Nat.mul_add,
        List.altWord_add]
      simp only [Nat.mul_mod_right, ↓reduceIte]
      rw [← List.append_assoc, List.append_assoc (List.altWord false true (2 * i₁.val)) [true],
        altWord_cons_true_false_even true false d, List.append_assoc, List.append_assoc,
        List.append_assoc]
    have hw2 : cliqueWord L i₂ = List.altWord false true (2 * i₁.val) ++
        List.altWord false true (2 * d) ++
        ([true] ++ List.altWord false true (2 * (L - 1 - i₂.val))) := by
      rw [cliqueWord, show i₂.val = i₁.val + d by omega, Nat.mul_add, List.altWord_add]
      simp only [Nat.mul_mod_right, ↓reduceIte, List.append_assoc]
    rw [List.typeAConfusable_iff]
    exact ⟨_, _, true, false, 2 * d, by decide, by omega, hw1, hw2⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  exacts [hlt_impl hlt, (hlt_impl hgt).symm]

private lemma cliqueWord_injective (L : ℕ) : Function.Injective (cliqueWord L) :=
  fun _ _ heq ↦ by_contra fun hne ↦ (typeAConfusable_cliqueWord hne).ne heq

private def cliqueWordFn (L : ℕ) (j : Fin L) : Fin (2 * L - 1) → Bool := fun i ↦
  (cliqueWord L j)[i.val]'(by rw [length_cliqueWord j]; exact i.isLt)

private lemma ofFn_cliqueWordFn {L : ℕ} (j : Fin L) :
    List.ofFn (cliqueWordFn L j) = cliqueWord L j :=
  List.ext_getElem (by simp [length_cliqueWord j]) fun i _ _ ↦ by simp [cliqueWordFn]

private def blockOf {n : ℕ} (M : ℕ) (x : Fin n → Bool) (b : Fin (n / M)) : Fin M → Bool :=
  fun i ↦ x ⟨b.val * M + i.val, by
    have := Nat.div_mul_le_self n M
    have := Nat.mul_le_mul_right M b.isLt
    rw [Nat.succ_mul] at this
    omega⟩

private lemma blockOf_get_div_mod {n M : ℕ} (hM : 0 < M) (x : Fin n → Bool) {m : Fin n}
    (hm : m.val < n / M * M) :
    blockOf M x ⟨m.val / M, (Nat.div_lt_iff_lt_mul hM).mpr hm⟩ ⟨m.val % M, Nat.mod_lt _ hM⟩ =
        x m := by
  have hm_val : (m.val / M) * M + m.val % M = m.val := by
    rw [Nat.mul_comm (m.val / M) M, Nat.div_add_mod]
  exact congrArg x (Fin.ext hm_val)

private def replaceBlock {n M : ℕ} (hM : 0 < M) (x : Fin n → Bool) (b₀ : Fin (n / M))
    (u : Fin M → Bool) : Fin n → Bool :=
  fun m ↦ if m.val / M = b₀.val ∧ m.val < n / M * M then u ⟨m.val % M, Nat.mod_lt _ hM⟩ else x m

private lemma blockOf_replaceBlock_self {n M : ℕ} (hM : 0 < M) (x : Fin n → Bool)
    (b₀ : Fin (n / M)) (u : Fin M → Bool) :
    blockOf M (replaceBlock hM x b₀ u) b₀ = u := by
  ext i
  have hdiv : (b₀.val * M + i.val) / M = b₀.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt i.isLt, zero_add]
  have hmod : (b₀.val * M + i.val) % M = i.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hlt : b₀.val * M + i.val < n / M * M := by
    have := Nat.mul_le_mul_right M b₀.isLt
    rw [Nat.succ_mul] at this
    omega
  simp [blockOf, replaceBlock, hdiv, hlt, hmod]

private lemma blockOf_replaceBlock_ne {n M : ℕ} (hM : 0 < M) (x : Fin n → Bool)
    {b b₀ : Fin (n / M)} (hne : b ≠ b₀) (u : Fin M → Bool) :
    blockOf M (replaceBlock hM x b₀ u) b = blockOf M x b := by
  ext i
  have hdiv : (b.val * M + i.val) / M = b.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt i.isLt, zero_add]
  simp [blockOf, replaceBlock, hdiv, Fin.val_ne_of_ne hne]

private lemma ofFn_split_block {n M b₀ : ℕ} (hb : (b₀ + 1) * M ≤ n) (x : Fin n → Bool) :
    List.ofFn x = List.ofFn (fun i : Fin (b₀ * M) ↦ x ⟨i.val, by have := i.isLt; nlinarith⟩) ++
      List.ofFn (fun i : Fin M ↦ x ⟨b₀ * M + i.val, by have := i.isLt; nlinarith⟩) ++
      List.ofFn (fun i : Fin (n - (b₀ * M + M)) ↦
        x ⟨b₀ * M + M + i.val, by have := i.isLt; omega⟩) := by
  have hb' : b₀ * M + M ≤ n := by nlinarith
  refine List.ext_getElem
    (by simp only [List.length_append, List.length_ofFn]; omega) fun i _ _ ↦ ?_
  simp only [List.getElem_append, List.length_append, List.length_ofFn, List.getElem_ofFn]
  split_ifs <;> first | rfl | exact congrArg x (Fin.ext (by dsimp; omega))

private lemma pow_one_sub_mul_one_add_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ k : ℕ, (1 - p) ^ k * (1 + (k : ℝ) * p) ≤ 1
  | 0 => by simp
  | k + 1 => by
    have hstep : (1 - p) * (1 + ((k + 1 : ℕ) : ℝ) * p) ≤ 1 + (k : ℝ) * p := by
      push_cast; nlinarith [sq_nonneg p]
    calc (1 - p) ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * p)
        = (1 - p) ^ k * ((1 - p) * (1 + ((k + 1 : ℕ) : ℝ) * p)) := by rw [pow_succ]; ring
      _ ≤ (1 - p) ^ k * (1 + (k : ℝ) * p) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg (by linarith) k)
      _ ≤ 1 := pow_one_sub_mul_one_add_le_one hp0 hp1 k

private lemma card_goodBlocks_le {n L : ℕ} (hL : 1 ≤ L)
    {C : Finset (Fin n → Bool)} (hC : IsInsertionReconstructionCode (C : Set (Fin n → Bool)) 1 2) :
    ((C.filter fun x ↦ ∃ b : Fin (n / (2 * L - 1)), ∃ j : Fin L,
      blockOf (2 * L - 1) x b = cliqueWordFn L j).card : ℝ) ≤ (2 : ℝ) ^ n / (L : ℝ) := by
  -- Step 1: Map each good codeword and `j' : Fin L` by overwriting its first clique block.
  let M := 2 * L - 1
  let k := n / M
  have hM_pos : 0 < M := by omega
  have hk_mul : k * M ≤ n := Nat.div_mul_le_self n M
  let C_good := C.filter fun x ↦ ∃ b : Fin k, ∃ j : Fin L, blockOf M x b = cliqueWordFn L j
  let hasB (x : Fin n → Bool) := Finset.univ.filter
    fun b : Fin k ↦ ∃ j : Fin L, blockOf M x b = cliqueWordFn L j
  have hneB {x} (hx : x ∈ C_good) : (hasB x).Nonempty :=
    let ⟨b, j, hb⟩ := (Finset.mem_filter.mp hx).2
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hb⟩⟩
  let firstIdx x (hx : x ∈ C_good) : Fin k := (hasB x).min' (hneB hx)
  let φ : {p : Fin n → Bool // p ∈ C_good} × Fin L → Fin n → Bool :=
    fun p ↦ replaceBlock hM_pos p.1.val (firstIdx p.1.val p.1.property) (cliqueWordFn L p.2)
  -- Step 2: Show `φ` is injective via Type-A clique avoidance inside `C`.
  have hφ_inj : Function.Injective φ := fun ⟨⟨x₁, hx₁⟩, j₁'⟩ ⟨⟨x₂, hx₂⟩, j₂'⟩ hφ ↦ by
    obtain ⟨j₁, hj₁⟩ := (Finset.mem_filter.mp (Finset.min'_mem _ (hneB hx₁))).2
    obtain ⟨j₂, hj₂⟩ := (Finset.mem_filter.mp (Finset.min'_mem _ (hneB hx₂))).2
    let b₁ := firstIdx x₁ hx₁
    let b₂ := firstIdx x₂ hx₂
    have hno_lt {xa xb} (hxa : xa ∈ C_good) (hxb : xb ∈ C_good) {ja jb}
        (heq : φ ⟨⟨xa, hxa⟩, ja⟩ = φ ⟨⟨xb, hxb⟩, jb⟩) :
        ¬ (firstIdx xa hxa).val < (firstIdx xb hxb).val := fun hlt ↦ by
      have h1 : blockOf M (φ ⟨⟨xa, hxa⟩, ja⟩) (firstIdx xa hxa) = cliqueWordFn L ja :=
        blockOf_replaceBlock_self hM_pos xa (firstIdx xa hxa) (cliqueWordFn L ja)
      rw [heq] at h1
      change blockOf M (replaceBlock hM_pos xb (firstIdx xb hxb) (cliqueWordFn L jb))
        (firstIdx xa hxa) = _ at h1
      rw [blockOf_replaceBlock_ne hM_pos xb (Fin.ne_of_lt hlt) (cliqueWordFn L jb)] at h1
      exact absurd (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ja, h1⟩))
        (not_le_of_gt (Fin.lt_def.mpr hlt))
    have hb_eq : b₁ = b₂ := Fin.ext (le_antisymm
      (le_of_not_gt (hno_lt hx₂ hx₁ hφ.symm)) (le_of_not_gt (hno_lt hx₁ hx₂ hφ)))
    have hj'_eq : j₁' = j₂' := cliqueWord_injective L <| by
      have h1 : blockOf M (φ ⟨⟨x₁, hx₁⟩, j₁'⟩) b₁ = cliqueWordFn L j₁' :=
        blockOf_replaceBlock_self hM_pos x₁ b₁ _
      rw [hφ] at h1
      have h2 : blockOf M (φ ⟨⟨x₂, hx₂⟩, j₂'⟩) b₂ = cliqueWordFn L j₂' :=
        blockOf_replaceBlock_self hM_pos x₂ b₂ _
      rw [← hb_eq] at h2
      rw [h1] at h2
      rw [← ofFn_cliqueWordFn j₁', ← ofFn_cliqueWordFn j₂', h2]
    have hout (m : Fin n) (hm : ¬ (m.val / M = b₁.val ∧ m.val < k * M)) : x₁ m = x₂ m := by
      have h1 : φ ⟨⟨x₁, hx₁⟩, j₁'⟩ m = x₁ m := by dsimp only [φ, replaceBlock]; split_ifs <;> tauto
      have hm2 : ¬ (m.val / M = b₂.val ∧ m.val < k * M) := by simpa only [← hb_eq] using hm
      have h2 : φ ⟨⟨x₂, hx₂⟩, j₂'⟩ m = x₂ m := by dsimp only [φ, replaceBlock]; split_ifs <;> tauto
      rw [← h1, ← h2, hφ]
    have hx_eq : x₁ = x₂ := by_contra fun hne_x ↦ by
      have hjj : j₁ ≠ j₂ := by
        rintro rfl
        apply hne_x
        ext m
        by_cases hm : m.val / M = b₁.val ∧ m.val < k * M
        · have hbm : (⟨m.val / M, (Nat.div_lt_iff_lt_mul hM_pos).mpr hm.2⟩ : Fin k) = b₁ :=
            Fin.ext hm.1
          rw [← blockOf_get_div_mod hM_pos x₁ hm.2, ← blockOf_get_div_mod hM_pos x₂ hm.2, hbm,
            hj₁, hb_eq, hj₂]
        · exact hout m hm
      have hb_le : (b₁.val + 1) * M ≤ n := (Nat.mul_le_mul_right M b₁.isLt).trans hk_mul
      have hb_le' : b₁.val * M + M ≤ n := by nlinarith
      have hseg {m : ℕ} (f : Fin m → Fin n)
          (hf : ∀ i : Fin m, ¬ ((f i).val / M = b₁.val ∧ (f i).val < k * M)) :
          List.ofFn (fun i ↦ x₁ (f i)) = List.ofFn (fun i ↦ x₂ (f i)) :=
        List.ext_getElem (by simp) fun i hi _ ↦ by
          simp only [List.getElem_ofFn]
          exact hout _ (hf ⟨i, by simp only [List.length_ofFn] at hi; exact hi⟩)
      have hpref := hseg (fun i : Fin (b₁.val * M) ↦ ⟨i.val, by omega⟩) fun i ⟨hdiv, _⟩ ↦ by
        have := (Nat.div_lt_iff_lt_mul hM_pos).mpr i.isLt
        dsimp only at hdiv
        omega
      have hsuff := hseg (fun i : Fin (n - (b₁.val * M + M)) ↦ ⟨b₁.val * M + M + i.val, by omega⟩)
        fun i ⟨hdiv, _⟩ ↦ by
          have := (Nat.le_div_iff_mul_le hM_pos).mpr
            (by rw [Nat.succ_mul]; omega : (b₁.val + 1) * M ≤ b₁.val * M + M + i.val)
          dsimp only at hdiv
          omega
      have hcw := typeAConfusable_cliqueWord hjj
      rw [List.typeAConfusable_iff] at hcw
      rcases hcw with ⟨u', v', a', b', k', hab', hk', hu1, hu2⟩
      have hmid₁ :
          List.ofFn (fun i : Fin M ↦ x₁ ⟨b₁.val * M + i.val, by have := i.isLt; nlinarith⟩) =
            cliqueWord L j₁ := by
        change List.ofFn (blockOf M x₁ b₁) = _
        rw [hj₁, ofFn_cliqueWordFn]
      have hmid₂ :
          List.ofFn (fun i : Fin M ↦ x₂ ⟨b₁.val * M + i.val, by have := i.isLt; nlinarith⟩) =
            cliqueWord L j₂ := by
        change List.ofFn (blockOf M x₂ b₁) = _
        rw [hb_eq, hj₂, ofFn_cliqueWordFn]
      have hconf : List.TypeAConfusable (List.ofFn x₁) (List.ofFn x₂) := by
        rw [ofFn_split_block hb_le x₁, ofFn_split_block hb_le x₂, hpref, hsuff, hmid₁, hmid₂,
          List.typeAConfusable_iff]
        exact ⟨(List.ofFn fun i : Fin (b₁.val * M) ↦ x₂ ⟨i.val, by
            have := i.isLt; nlinarith⟩) ++ u',
          v' ++ (List.ofFn fun i : Fin (n - (b₁.val * M + M)) ↦
            x₂ ⟨b₁.val * M + M + i.val, by have := i.isLt; omega⟩),
          a', b', k', hab', hk',
          by rw [hu1]; simp [List.append_assoc], by rw [hu2]; simp [List.append_assoc]⟩
      have hcard2 := (List.card_inter_insertionBall_eq_two_iff_typeAConfusable
        (List.length_ofFn.trans List.length_ofFn.symm)
        (fun h ↦ hne_x (List.ofFn_inj.mp h))).mpr hconf
      have hlt2 := (isInsertionReconstructionCode_iff_forall.mp hC).2
        x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1 hne_x
      omega
    subst hx_eq
    exact Prod.ext (Subtype.ext rfl) hj'_eq
  -- Step 3: Conclude `|C_good| * L ≤ 2 ^ n`.
  have hcard_le : C_good.card * L ≤ 2 ^ n := by
    simpa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool] using Fintype.card_le_of_injective φ hφ_inj
  rw [le_div_iff₀ (by exact_mod_cast hL)]
  exact_mod_cast hcard_le

private lemma card_badBlocks_le {n : ℕ} (hn : 16 ≤ n) (C : Finset (Fin n → Bool)) :
    let L := max 1 (Nat.log 2 n / 4)
    ((C.filter fun x ↦ ¬ ∃ b : Fin (n / (2 * L - 1)), ∃ j : Fin L,
      blockOf (2 * L - 1) x b = cliqueWordFn L j).card : ℝ) ≤ (2 : ℝ) ^ n / (L : ℝ) := by
  -- Step 1: Count clique-avoiding `M`-bit blocks and embed `C_bad` into block tuples × remainder.
  intro L
  let M := 2 * L - 1
  let k := n / M
  have hL_pos : 1 ≤ L := le_max_left _ _
  have hM_pos : 0 < M := by omega
  have hlog_ge : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
  have h4L : 4 * L ≤ Nat.log 2 n := by
    rw [show L = Nat.log 2 n / 4 from max_eq_right (by omega)]
    exact Nat.mul_div_le _ 4
  have hpow4L_le_n : 2 ^ (4 * L) ≤ n :=
    (Nat.pow_le_pow_right (by decide) h4L).trans (Nat.pow_log_le_self 2 (by omega))
  let GoodBlocks := Finset.univ.filter fun u : Fin M → Bool ↦ ∀ j : Fin L, u ≠ cliqueWordFn L j
  have hgood_card : GoodBlocks.card = 2 ^ M - L := by
    have hinj_w : Function.Injective (cliqueWordFn L) := fun j₁ j₂ h ↦
      cliqueWord_injective L (by rw [← ofFn_cliqueWordFn j₁, ← ofFn_cliqueWordFn j₂, h])
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M → Bool)))
      (p := fun u ↦ ∀ j : Fin L, u ≠ cliqueWordFn L j)
    rw [show (Finset.univ.filter fun u : Fin M → Bool ↦ ¬ ∀ j : Fin L, u ≠ cliqueWordFn L j) =
      Finset.univ.image (cliqueWordFn L) by ext u; simp [eq_comm],
      Finset.card_image_of_injective _ hinj_w] at hsum
    simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hsum
    change GoodBlocks.card + L = 2 ^ M at hsum
    omega
  let C_bad := C.filter fun x ↦ ¬ ∃ b : Fin k, ∃ j : Fin L, blockOf M x b = cliqueWordFn L j
  let badEmb : {x : Fin n → Bool // x ∈ C_bad} →
      (Fin k → GoodBlocks) × (Fin (n - k * M) → Bool) := fun x ↦
    (fun b ↦ ⟨blockOf M x.val b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j heq ↦
      (Finset.mem_filter.mp x.property).2 ⟨b, j, heq⟩⟩⟩, fun r ↦ x.val ⟨k * M + r.val, by omega⟩)
  have hbad_inj : Function.Injective badEmb :=
    fun ⟨x₁, _⟩ ⟨x₂, _⟩ h ↦ Subtype.ext <| funext fun m ↦ by
    by_cases hm : m.val < k * M
    · have h1 := congrFun (congrArg Subtype.val
        (congrFun (congrArg Prod.fst h) ⟨m.val / M, (Nat.div_lt_iff_lt_mul hM_pos).mpr hm⟩))
        ⟨m.val % M, Nat.mod_lt _ hM_pos⟩
      dsimp only [badEmb] at h1
      rwa [blockOf_get_div_mod hM_pos x₁ hm, blockOf_get_div_mod hM_pos x₂ hm] at h1
    · have hm_eq : (⟨k * M + (m.val - k * M), by omega⟩ : Fin n) = m := Fin.ext (by dsimp; omega)
      have h2 := congrFun (congrArg Prod.snd h) ⟨m.val - k * M, by omega⟩
      dsimp only [badEmb] at h2
      rwa [hm_eq] at h2
  have hbad_nat : C_bad.card ≤ (2 ^ M - L) ^ k * 2 ^ (n - k * M) := by
    simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, hgood_card] using Fintype.card_le_of_injective badEmb hbad_inj
  -- Step 2: Estimate `(1 - L / 2 ^ M) ^ k ≤ 1 / L` from `2 ^ M ≤ k`.
  have h2L_le_pow : 2 * L ≤ 2 ^ (2 * L) := (Nat.lt_two_pow_self (n := 2 * L)).le
  have hL_le_2M : L ≤ 2 ^ M := by
    have := h2L_le_pow
    rw [show 2 * L = M + 1 by omega, pow_succ] at this
    omega
  have hM_le_pow : M ≤ 2 ^ (2 * L) := (by omega : M ≤ 2 * L).trans h2L_le_pow
  have hM_pow_le_n : M * 2 ^ M ≤ n := calc
    M * 2 ^ M ≤ 2 ^ (2 * L) * 2 ^ (2 * L - 1) := Nat.mul_le_mul_right (2 ^ M) hM_le_pow
    _ = 2 ^ (2 * L + (2 * L - 1)) := (pow_add 2 (2 * L) (2 * L - 1)).symm
    _ ≤ 2 ^ (4 * L) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ n := hpow4L_le_n
  have h2M_le_k : 2 ^ M ≤ k :=
    (Nat.le_div_iff_mul_le hM_pos).mpr (by simpa [mul_comm] using hM_pow_le_n)
  let p : ℝ := (L : ℝ) / (2 : ℝ) ^ M
  have hp1 : p ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hL_le_2M
  have h1kp_ge_L : (L : ℝ) ≤ 1 + (k : ℝ) * p := by
    have hk_real : (2 : ℝ) ^ M ≤ (k : ℝ) := by exact_mod_cast h2M_le_k
    have : (L : ℝ) ≤ (k : ℝ) * p := by
      dsimp [p]
      rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm (k : ℝ) (L : ℝ)]
      exact mul_le_mul_of_nonneg_left hk_real (Nat.cast_nonneg L)
    linarith
  have h1mp_le : (1 - p) ^ k ≤ 1 / (L : ℝ) :=
    ((le_div_iff₀ (by positivity)).mpr (pow_one_sub_mul_one_add_le_one (by positivity) hp1 k)).trans
      (one_div_le_one_div_of_le (by exact_mod_cast hL_pos) h1kp_ge_L)
  have hk_mul : k * M ≤ n := Nat.div_mul_le_self n M
  calc
    (C_bad.card : ℝ) ≤ ((2 ^ M - L : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (n - k * M) := by
      exact_mod_cast hbad_nat
    _ = ((2 : ℝ) ^ M * (1 - p)) ^ k * (2 : ℝ) ^ (n - k * M) := by
      congr 2; rw [Nat.cast_sub hL_le_2M]; push_cast; dsimp [p]; field_simp
    _ = (2 : ℝ) ^ n * (1 - p) ^ k := by
      rw [mul_pow, ← pow_mul, mul_right_comm, ← pow_add,
        show M * k + (n - k * M) = n by rw [mul_comm]; omega]
    _ ≤ (2 : ℝ) ^ n * (1 / (L : ℝ)) := by gcongr
    _ = (2 : ℝ) ^ n / (L : ℝ) := by ring

/-- **Cai–Kiah–Nguyen–Yaakobi $2$-read cardinality upper bound**: for `16 ≤ n` and a binary
alphabet (`|α| = 2`), every `(1, 2)`-insertion reconstruction code `C ⊆ α^n` satisfies
`C.card ≤ 2 * 2 ^ n / max 1 (Nat.log 2 n / 4)`. -/
theorem card_le_of_isInsertionReconstructionCode_two {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {n : ℕ} (hn : 16 ≤ n) {C : Finset (Fin n → α)}
    (hC : IsInsertionReconstructionCode (C : Set (Fin n → α)) 1 2) :
    (C.card : ℝ) ≤ 2 * (2 : ℝ) ^ n / ((max 1 (Nat.log 2 n / 4) : ℕ) : ℝ) := by
  let e : α ≃ Bool := Fintype.equivOfCardEq (by rw [hα, Fintype.card_bool])
  let emb : (Fin n → α) ↪ (Fin n → Bool) :=
    ⟨fun x ↦ e ∘ x, fun _ _ h ↦ funext fun i ↦ e.injective (congrFun h i)⟩
  let C' := C.map emb
  let L := max 1 (Nat.log 2 n / 4)
  have hcoe : (C' : Set (Fin n → Bool)) = (fun x : Fin n → α ↦ e ∘ x) '' (C : Set (Fin n → α)) := by
    ext y; simp only [C', Finset.coe_map, Set.mem_image, Finset.mem_coe]; rfl
  have hC' : IsInsertionReconstructionCode (C' : Set (Fin n → Bool)) 1 2 := by
    rw [hcoe, isInsertionReconstructionCode_map_equiv e]
    exact hC
  have hsplit := (Finset.card_filter_add_card_filter_not (s := C')
    (p := fun x ↦ ∃ b : Fin (n / (2 * L - 1)), ∃ j : Fin L,
      blockOf (2 * L - 1) x b = cliqueWordFn L j)).symm
  have hgood := card_goodBlocks_le (le_max_left 1 (Nat.log 2 n / 4)) hC'
  have hbad := card_badBlocks_le hn C'
  rw [← Finset.card_map emb]
  change (C'.card : ℝ) ≤ _
  rw [hsplit, Nat.cast_add]
  linarith [hgood, hbad, show (2 : ℝ) ^ n / (L : ℝ) + (2 : ℝ) ^ n / (L : ℝ) =
    2 * (2 : ℝ) ^ n / (L : ℝ) by ring]

private lemma logb2_mul_pow_div' {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    Real.logb 2 (c * (2 : ℝ) ^ n / d) = (n : ℝ) + Real.logb 2 c - Real.logb 2 d := by
  rw [Real.logb_div (by positivity) hd.ne', Real.logb_mul hc.ne' (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]
  ring

private lemma optimalInsertionRedundancy_le_logb2_of_card_ge {α : Type*} [Fintype α]
    [DecidableEq α] (hα : Fintype.card α = 2) {n t N : ℕ} {d : ℝ} (hd : 0 < d)
    {C : Finset (Fin n → Bool)} (hC : IsInsertionReconstructionCode (C : Set (Fin n → Bool)) t N)
    (hcard : (2 : ℝ) ^ n / d ≤ (C.card : ℝ)) :
    optimalInsertionRedundancy α n t N ≤ Real.logb 2 d := by
  let e : α ≃ Bool := Fintype.equivOfCardEq (by rw [hα, Fintype.card_bool])
  rw [optimalInsertionRedundancy_congr e]
  have hle := optimalInsertionRedundancy_le_of_code hC
  rw [Fintype.card_bool, Nat.cast_ofNat] at hle
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hcard
  have hev := logb2_mul_pow_div' one_pos hd n
  rw [one_mul, Real.logb_one, add_zero] at hev
  linarith

/-- Upper bound on the binary `(1, 2)`-insertion reconstruction redundancy in terms of
`Nat.clog 2 n`: `optimalInsertionRedundancy α n 1 2 ≤ Real.logb 2 (Nat.clog 2 n + 4) + 2`. -/
theorem optimalInsertionRedundancy_two_upper_clog {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) (n : ℕ) :
    optimalInsertionRedundancy α n 1 2 ≤ Real.logb 2 ((Nat.clog 2 n + 4 : ℕ) : ℝ) + 2 := by
  obtain ⟨_, _, _, _, _, _, hC, hcard⟩ :=
    exists_caiInsertionReconstructionCode_card_ge (α := Bool) Fintype.card_bool n
  have hle := optimalInsertionRedundancy_le_logb2_of_card_ge hα (by positivity) hC hcard
  have h4 : Real.logb 2 (4 * ((Nat.clog 2 n + 4 : ℕ) : ℝ)) =
      2 + Real.logb 2 ((Nat.clog 2 n + 4 : ℕ) : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    push_cast; ring
  linarith

/-- Upper bound on the binary `(1, 2)`-insertion reconstruction redundancy:
`optimalInsertionRedundancy α n 1 2 ≤ Real.logb 2 (Real.logb 2 (max n 2) + 5) + 2`. -/
theorem optimalInsertionRedundancy_two_upper {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) (n : ℕ) :
    optimalInsertionRedundancy α n 1 2 ≤ Real.logb 2 (Real.logb 2 (max n 2) + 5) + 2 := by
  refine (optimalInsertionRedundancy_two_upper_clog hα n).trans ?_
  have hclog_le : ((Nat.clog 2 n + 4 : ℕ) : ℝ) ≤ Real.logb 2 ((max n 2 : ℕ) : ℝ) + 5 := by
    rcases le_or_gt n 2 with hn2 | h2n
    · have : Nat.clog 2 n ≤ 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
      rw [max_eq_right hn2, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
      have : ((Nat.clog 2 n + 4 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : Nat.clog 2 n + 4 ≤ 5)
      linarith
    · have hlog_lt : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast (by omega : 0 < n))]
        exact_mod_cast (by simpa [Nat.pred_eq_sub_one] using
          Nat.pow_pred_clog_lt_self 2 (by omega) : 2 ^ (Nat.clog 2 n - 1) < n)
      have hsub : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.clog_pos (by decide) (by omega)), Nat.cast_one]
      rw [max_eq_left h2n.le]
      push_cast
      linarith
  have hlog_mono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hclog_le
  rw [Nat.cast_max, Nat.cast_ofNat] at hlog_mono
  linarith

/-- Lower bound on the binary `(1, 2)`-insertion reconstruction redundancy for `16 ≤ n`:
`Real.logb 2 (max 1 (Nat.log 2 n / 4)) - 1 ≤ optimalInsertionRedundancy α n 1 2`. -/
theorem optimalInsertionRedundancy_two_lower {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {n : ℕ} (hn : 16 ≤ n) :
    Real.logb 2 ((max 1 (Nat.log 2 n / 4) : ℕ) : ℝ) - 1 ≤ optimalInsertionRedundancy α n 1 2 := by
  let L : ℕ := max 1 (Nat.log 2 n / 4)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (le_max_left 1 (Nat.log 2 n / 4))
  have hbound := le_optimalInsertionRedundancy_of_forall_card_le (by omega : 1 < Fintype.card α)
    (by decide : 1 ≤ 2) (U := 2 * (2 : ℝ) ^ n / (L : ℝ))
    fun _ hC ↦ card_le_of_isInsertionReconstructionCode_two hα hn hC
  rw [hα, Nat.cast_ofNat, logb2_mul_pow_div' (by norm_num) hL_pos n,
    Real.logb_self_eq_one (by norm_num)] at hbound
  linarith

/-! ### 3. Concrete `Bool` witnesses -/

/-- Concrete positive, negative, and reconstruction `Bool` witnesses for
`Set.caiInsertionReconstructionCode`: `![false, true, true, false]` belongs to
`caiInsertionReconstructionCode Bool 4 1 0 0` (which is a `(1, 2)`-insertion reconstruction code),
whereas `![false, true, false, true]` does not. -/
theorem caiInsertionReconstructionCode_bool_witness :
    (![false, true, true, false] : Fin 4 → Bool) ∈ caiInsertionReconstructionCode Bool 4 1 0 0 ∧
      (![false, true, false, true] : Fin 4 → Bool) ∉
        caiInsertionReconstructionCode Bool 4 1 0 0 ∧
      IsInsertionReconstructionCode (caiInsertionReconstructionCode Bool 4 1 0 0) 1 2 := by
  have hof₁ : List.ofFn (![false, true, true, false] : Fin 4 → Bool) =
      [false, true, true, false] := by decide
  have hof₂ : List.ofFn (![false, true, false, true] : Fin 4 → Bool) =
      [false, true, false, true] := by decide
  have hinv : ([false, true, true, false] : List Bool).inversionCount = 2 := by
    rw [List.inversionCount_cons, List.inversionCount_cons, List.inversionCount_cons,
      List.inversionCount_singleton]
    decide
  refine ⟨⟨hof₁ ▸ List.isBoundedPeriodFree_bool_witness.1,
      by rw [hof₁, hinv]; decide, by decide⟩,
    fun h ↦ List.isBoundedPeriodFree_bool_witness.2 (hof₂ ▸ h.1),
    isInsertionReconstructionCode_caiInsertionReconstructionCode Fintype.card_bool 0 0⟩

end Set
