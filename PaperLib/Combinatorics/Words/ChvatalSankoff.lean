module

public import PaperLib.Combinatorics.Words.EditDistance
public import Mathlib.Analysis.Subadditive

import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Superadditivity of Longest Common Subsequences and the Chvátal–Sankoff Constant

This module develops the reversal symmetry, suffix dynamic-programming recurrence, one-step
increment bounds, and concatenation superadditivity of `List.lcsLength` over an arbitrary alphabet
with decidable equality, followed by the uniform expected longest common subsequence length
`List.expectedLcsLength` over a finite alphabet and the existence and variational characterization
of the Chvátal–Sankoff asymptotic constant `List.chvatalSankoffConstant` via Fekete's subadditive
limit lemma (V. Chvátal and D. Sankoff, *J. Appl. Probab.* 12(2), 306–315, 1975; J. M. Steele,
*Probability Theory and Combinatorial Optimization*, SIAM, 1997, Chapter 1).

## Main declarations

* `List.lcsLength_mono`, `List.lcsLength_le_cons_left`, `List.lcsLength_le_cons_right`,
  `List.lcsLength_cons_left_le_succ`, `List.lcsLength_cons_right_le_succ`: subsequence monotonicity
  and head-extension bounds for `List.lcsLength`.
* `List.lcsLength_reverse`, `List.lcsLength_append_singleton`, `List.lcsLength_le_append_left`,
  `List.lcsLength_le_append_right`, `List.lcsLength_append_singleton_left_le_succ`,
  `List.lcsLength_append_singleton_right_le_succ`, `List.lcsLength_append_left_le_add_length`,
  `List.lcsLength_append_right_le_add_length`: reversal invariance, suffix dynamic-programming
  recurrence, and suffix-extension Lipschitz bounds for `List.lcsLength`.
* `List.lcsLength_add_lcsLength_le_append`: concatenation superadditivity
  $\mathrm{LCS}(u_1, v_1) + \mathrm{LCS}(u_2, v_2) \le \mathrm{LCS}(u_1 ++ u_2, v_1 ++ v_2)$.
* `List.expectedLcsLength`, `List.expectedLcsLength_def`, `List.expectedLcsLength_zero`,
  `List.expectedLcsLength_nonneg`, `List.expectedLcsLength_le`, `List.expectedLcsLength_one`,
  `List.expectedLcsLength_add_le`, `List.subadditive_neg_expectedLcsLength`: uniform expected LCS
  length of two independent length-$n$ words over a finite alphabet, exact value $1 / |\alpha|$ at
  $n = 1$, and superadditivity in word length.
* `List.chvatalSankoffConstant`, `List.chvatalSankoffConstant_def`,
  `List.tendsto_expectedLcsLength_div_atTop`,
  `List.expectedLcsLength_div_le_chvatalSankoffConstant`,
  `List.chvatalSankoffConstant_eq_iSup`, `List.one_div_card_le_chvatalSankoffConstant`,
  `List.chvatalSankoffConstant_nonneg`, `List.chvatalSankoffConstant_le_one`: the Chvátal–Sankoff
  constant $\gamma(\alpha)$, convergence of $\mathbb{E}[\mathrm{LCS}(U, V)] / n \to \gamma(\alpha)$,
  supremum representation $\gamma(\alpha) = \sup_{n \ge 1} \mathbb{E}[\mathrm{LCS}_n] / n$, and
  alphabet-size bounds $1 / |\alpha| \le \gamma(\alpha) \le 1$.
* `List.chvatalSankoffConstant_of_subsingleton`, `List.expectedLcsLength_bool_one`,
  `List.half_le_chvatalSankoffConstant_bool`, `List.expectedLcsLength_bool_two`,
  `List.nine_sixteenths_le_chvatalSankoffConstant_bool`,
  `List.half_lt_chvatalSankoffConstant_bool`: exact evaluation $\gamma(\alpha) = 1$ on unary
  alphabets and strict superadditivity benchmarks over `Bool` ($\gamma(\mathrm{Bool}) \ge 9 / 16
  > 1 / 2$).

## References

* Alexander Tiskin, *The Chv\'atal-Sankoff problem: Understanding random string comparison
  through stochastic processes*, arXiv:2212.01582 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped List

namespace List

/-! ### Reversal, suffix recurrence, and increment bounds for `List.lcsLength` -/

section LcsLengthApi

variable {α : Type*} [DecidableEq α]

/-- `List.lcsLength` is monotone in both arguments with respect to the subsequence order
`List.Sublist`. -/
theorem lcsLength_mono {u₁ u₂ v₁ v₂ : List α} (hu : u₁ <+ u₂) (hv : v₁ <+ v₂) :
    lcsLength u₁ v₁ ≤ lcsLength u₂ v₂ := by
  rw [← length_lcs]
  exact length_le_lcsLength_of_sublist ((lcs_sublist_left u₁ v₁).trans hu)
    ((lcs_sublist_right u₁ v₁).trans hv)

/-- Prepending a symbol `a` to the first word does not decrease `List.lcsLength`. -/
theorem lcsLength_le_cons_left (a : α) (u v : List α) :
    lcsLength u v ≤ lcsLength (a :: u) v :=
  lcsLength_mono (List.sublist_cons_self a u) (List.Sublist.refl v)

/-- Prepending a symbol `b` to the second word does not decrease `List.lcsLength`. -/
theorem lcsLength_le_cons_right (u : List α) (b : α) (v : List α) :
    lcsLength u v ≤ lcsLength u (b :: v) :=
  lcsLength_mono (List.Sublist.refl u) (List.sublist_cons_self b v)

/-- Prepending a single symbol `a` to the first word increases `List.lcsLength` by at most `1`. -/
theorem lcsLength_cons_left_le_succ (a : α) (u v : List α) :
    lcsLength (a :: u) v ≤ lcsLength u v + 1 := by
  obtain ⟨w, hwu, hwv, hlen⟩ := exists_sublist_length_eq_lcsLength (a :: u) v
  rw [← hlen]
  rcases List.sublist_cons_iff.mp hwu with hwu' | ⟨r, rfl, hru⟩
  · exact Nat.le_succ_of_le (length_le_lcsLength_of_sublist hwu' hwv)
  · exact Nat.succ_le_succ
      (length_le_lcsLength_of_sublist hru ((List.sublist_cons_self a r).trans hwv))

/-- Prepending a single symbol `b` to the second word increases `List.lcsLength` by at most `1`. -/
theorem lcsLength_cons_right_le_succ (u : List α) (b : α) (v : List α) :
    lcsLength u (b :: v) ≤ lcsLength u v + 1 := by
  rw [lcsLength_comm u (b :: v), lcsLength_comm u v]
  exact lcsLength_cons_left_le_succ b v u

private lemma lcsLength_le_reverse (u v : List α) :
    lcsLength u v ≤ lcsLength u.reverse v.reverse := by
  have h1 : (lcs u v).reverse <+ u.reverse := List.reverse_sublist.mpr (lcs_sublist_left u v)
  have h2 : (lcs u v).reverse <+ v.reverse := List.reverse_sublist.mpr (lcs_sublist_right u v)
  simpa [length_lcs] using length_le_lcsLength_of_sublist h1 h2

/-- Reversing both words preserves longest common subsequence length. -/
@[simp, grind =]
theorem lcsLength_reverse (u v : List α) :
    lcsLength u.reverse v.reverse = lcsLength u v :=
  Nat.le_antisymm
    (by simpa using lcsLength_le_reverse u.reverse v.reverse)
    (lcsLength_le_reverse u v)

/-- Suffix dynamic-programming recurrence for `List.lcsLength` when appending singletons `a` and
`b` at the right ends of `u` and `v`. -/
@[simp, grind =]
theorem lcsLength_append_singleton (u v : List α) (a b : α) :
    lcsLength (u ++ [a]) (v ++ [b]) =
      if a = b then lcsLength u v + 1
      else max (lcsLength (u ++ [a]) v) (lcsLength u (v ++ [b])) := by
  rw [← lcsLength_reverse (u ++ [a]) (v ++ [b])]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    lcsLength_cons_cons]
  rw [← lcsLength_reverse (u ++ [a]) v, ← lcsLength_reverse u (v ++ [b]),
    ← lcsLength_reverse u v]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, Nat.max_comm]

/-- Appending a suffix `u₂` to the first word does not decrease `List.lcsLength`. -/
theorem lcsLength_le_append_left (u₁ u₂ v : List α) :
    lcsLength u₁ v ≤ lcsLength (u₁ ++ u₂) v :=
  lcsLength_mono (List.sublist_append_left u₁ u₂) (List.Sublist.refl v)

/-- Appending a suffix `v₂` to the second word does not decrease `List.lcsLength`. -/
theorem lcsLength_le_append_right (u v₁ v₂ : List α) :
    lcsLength u v₁ ≤ lcsLength u (v₁ ++ v₂) :=
  lcsLength_mono (List.Sublist.refl u) (List.sublist_append_left v₁ v₂)

/-- Appending a single symbol `a` to the first word increases `List.lcsLength` by at most `1`. -/
theorem lcsLength_append_singleton_left_le_succ (u : List α) (a : α) (v : List α) :
    lcsLength (u ++ [a]) v ≤ lcsLength u v + 1 := by
  rw [← lcsLength_reverse (u ++ [a]) v, ← lcsLength_reverse u v, List.reverse_append,
    List.reverse_singleton, List.singleton_append]
  exact lcsLength_cons_left_le_succ a u.reverse v.reverse

/-- Appending a single symbol `b` to the second word increases `List.lcsLength` by at most `1`. -/
theorem lcsLength_append_singleton_right_le_succ (u v : List α) (b : α) :
    lcsLength u (v ++ [b]) ≤ lcsLength u v + 1 := by
  rw [lcsLength_comm u (v ++ [b]), lcsLength_comm u v]
  exact lcsLength_append_singleton_left_le_succ v b u

/-- Appending a word `u₂` to the first word increases `List.lcsLength` by at most `u₂.length`. -/
theorem lcsLength_append_left_le_add_length (u₁ u₂ v : List α) :
    lcsLength (u₁ ++ u₂) v ≤ lcsLength u₁ v + u₂.length := by
  induction u₂ generalizing u₁ with
  | nil => simp
  | cons a u₂ ih =>
    have h1 : lcsLength ((u₁ ++ [a]) ++ u₂) v ≤ lcsLength (u₁ ++ [a]) v + u₂.length :=
      ih (u₁ ++ [a])
    have h2 := lcsLength_append_singleton_left_le_succ u₁ a v
    simp only [List.append_assoc, List.singleton_append, List.length_cons] at h1 ⊢
    omega

/-- Appending a word `v₂` to the second word increases `List.lcsLength` by at most `v₂.length`. -/
theorem lcsLength_append_right_le_add_length (u v₁ v₂ : List α) :
    lcsLength u (v₁ ++ v₂) ≤ lcsLength u v₁ + v₂.length := by
  rw [lcsLength_comm u (v₁ ++ v₂), lcsLength_comm u v₁]
  exact lcsLength_append_left_le_add_length v₁ v₂ u

/-! ### Concatenation superadditivity of `List.lcsLength` -/

/-- Concatenation superadditivity of `List.lcsLength`: for any four words `u₁, u₂, v₁, v₂`,
$\mathrm{LCS}(u_1, v_1) + \mathrm{LCS}(u_2, v_2) \le \mathrm{LCS}(u_1 ++ u_2, v_1 ++ v_2)$. -/
theorem lcsLength_add_lcsLength_le_append (u₁ u₂ v₁ v₂ : List α) :
    lcsLength u₁ v₁ + lcsLength u₂ v₂ ≤ lcsLength (u₁ ++ u₂) (v₁ ++ v₂) := by
  have h1 : lcs u₁ v₁ ++ lcs u₂ v₂ <+ u₁ ++ u₂ :=
    (lcs_sublist_left u₁ v₁).append (lcs_sublist_left u₂ v₂)
  have h2 : lcs u₁ v₁ ++ lcs u₂ v₂ <+ v₁ ++ v₂ :=
    (lcs_sublist_right u₁ v₁).append (lcs_sublist_right u₂ v₂)
  simpa [List.length_append, length_lcs] using length_le_lcsLength_of_sublist h1 h2

end LcsLengthApi

/-! ### Expected LCS length and the Chvátal–Sankoff constant -/

section ExpectedLcsBase

/-- Expected longest common subsequence length $\mathbb{E}[\mathrm{LCS}(U, V)]$ of two independent
uniformly random words $U, V \in \alpha^n$ of length $n$ over a finite alphabet $\alpha$. -/
noncomputable def expectedLcsLength (α : Type*) [DecidableEq α] [Fintype α] (n : ℕ) : ℝ :=
  (∑ p : (Fin n → α) × (Fin n → α), (lcsLength (ofFn p.1) (ofFn p.2) : ℝ)) /
    ((Fintype.card α : ℝ) ^ (2 * n))

/-- Definitional formula for `List.expectedLcsLength` as the uniform average of `List.lcsLength`
over `(Fin n → α) × (Fin n → α)`. -/
theorem expectedLcsLength_def (α : Type*) [DecidableEq α] [Fintype α] (n : ℕ) :
    expectedLcsLength α n =
      (∑ p : (Fin n → α) × (Fin n → α), (lcsLength (ofFn p.1) (ofFn p.2) : ℝ)) /
        ((Fintype.card α : ℝ) ^ (2 * n)) := by
  rfl

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- At word length `0`, the expected longest common subsequence length vanishes. -/
@[simp, grind =]
theorem expectedLcsLength_zero : expectedLcsLength α 0 = 0 := by
  simp [expectedLcsLength]

/-- For every word length `n`, `List.expectedLcsLength α n` is nonnegative. -/
theorem expectedLcsLength_nonneg (n : ℕ) : 0 ≤ expectedLcsLength α n :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (pow_nonneg (Nat.cast_nonneg _) _)

end ExpectedLcsBase

section ChvatalSankoff

private lemma card_prod_fin_fun (α : Type*) [Fintype α] (n : ℕ) :
    (Fintype.card ((Fin n → α) × (Fin n → α)) : ℝ) = (Fintype.card α : ℝ) ^ (2 * n) := by
  simp [Fintype.card_prod, Fintype.card_fin, two_mul, pow_add]

private lemma pow_two_mul_card_pos (α : Type*) [Fintype α] [Nonempty α] (n : ℕ) :
    0 < (Fintype.card α : ℝ) ^ (2 * n) :=
  pow_pos (Nat.cast_pos.mpr Fintype.card_pos) (2 * n)

variable {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]

/-- Over any nonempty finite alphabet `α`, the expected LCS length of two random length-`n` words
is at most `n`. -/
theorem expectedLcsLength_le (n : ℕ) : expectedLcsLength α n ≤ n := by
  rw [expectedLcsLength, div_le_iff₀ (pow_two_mul_card_pos α n)]
  calc
    (∑ p : (Fin n → α) × (Fin n → α), (lcsLength (ofFn p.1) (ofFn p.2) : ℝ))
      ≤ ∑ _p : (Fin n → α) × (Fin n → α), (n : ℝ) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        exact_mod_cast (lcsLength_le_length_left (ofFn p.1) (ofFn p.2)).trans_eq length_ofFn
    _ = (Fintype.card ((Fin n → α) × (Fin n → α)) : ℝ) * (n : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (n : ℝ) * (Fintype.card α : ℝ) ^ (2 * n) := by
        rw [card_prod_fin_fun, mul_comm]

/-- Over any nonempty finite alphabet `α`, two independent random length-`1` words match with
probability `1 / |α|`, so `expectedLcsLength α 1 = 1 / |α|`. -/
theorem expectedLcsLength_one :
    expectedLcsLength α 1 = 1 / (Fintype.card α : ℝ) := by
  rw [expectedLcsLength]
  let e1 : α ≃ (Fin 1 → α) :=
    ⟨fun a _ ↦ a, fun f ↦ f 0, fun _ ↦ rfl, fun f ↦ funext (Fin.forall_fin_one.mpr rfl)⟩
  let e : α × α ≃ (Fin 1 → α) × (Fin 1 → α) := e1.prodCongr e1
  have hsum :
      (∑ p : (Fin 1 → α) × (Fin 1 → α), (lcsLength (ofFn p.1) (ofFn p.2) : ℝ)) =
        (Fintype.card α : ℝ) := by
    rw [← e.sum_comp]
    have hterm : ∀ ab : α × α,
        (lcsLength (ofFn (e ab).1) (ofFn (e ab).2) : ℝ) = if ab.1 = ab.2 then 1 else 0 := by
      rintro ⟨a, b⟩
      have he1 : (e (a, b)).1 = fun _ ↦ a := rfl
      have he2 : (e (a, b)).2 = fun _ ↦ b := rfl
      rw [he1, he2, ofFn_succ, ofFn_zero, ofFn_succ, ofFn_zero, lcsLength_cons_cons,
        lcsLength_nil_left, lcsLength_nil_right]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    simp
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsum, show 2 * 1 = 2 from rfl, sq, div_mul_eq_div_div, div_self hc]

/-- Superadditivity of `List.expectedLcsLength` in word length over a nonempty finite alphabet:
`expectedLcsLength α m + expectedLcsLength α n ≤ expectedLcsLength α (m + n)`. -/
theorem expectedLcsLength_add_le (m n : ℕ) :
    expectedLcsLength α m + expectedLcsLength α n ≤ expectedLcsLength α (m + n) := by
  let f : (Fin m → α) × (Fin m → α) → ℝ := fun p ↦ (lcsLength (ofFn p.1) (ofFn p.2) : ℝ)
  let g : (Fin n → α) × (Fin n → α) → ℝ := fun q ↦ (lcsLength (ofFn q.1) (ofFn q.2) : ℝ)
  let E : ((Fin m → α) × (Fin m → α)) × ((Fin n → α) × (Fin n → α)) ≃
      (Fin (m + n) → α) × (Fin (m + n) → α) :=
    (Equiv.prodProdProdComm (Fin m → α) (Fin m → α) (Fin n → α) (Fin n → α)).trans
      ((Fin.appendEquiv m n).prodCongr (Fin.appendEquiv m n))
  have hsum_split :
      (∑ pq : ((Fin m → α) × (Fin m → α)) × ((Fin n → α) × (Fin n → α)), (f pq.1 + g pq.2)) =
        (∑ p : (Fin m → α) × (Fin m → α), f p) * (Fintype.card α : ℝ) ^ (2 * n) +
          (Fintype.card α : ℝ) ^ (2 * m) * (∑ q : (Fin n → α) × (Fin n → α), g q) := by
    rw [Finset.sum_add_distrib,
      Fintype.sum_prod_type (α₁ := (Fin m → α) × (Fin m → α)) (α₂ := (Fin n → α) × (Fin n → α)),
      Fintype.sum_prod_type (α₁ := (Fin m → α) × (Fin m → α)) (α₂ := (Fin n → α) × (Fin n → α))]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, card_prod_fin_fun α m, card_prod_fin_fun α n,
      mul_comm ((_ : ℝ) ^ (2 * n))]
  have hsum_le :
      (∑ pq : ((Fin m → α) × (Fin m → α)) × ((Fin n → α) × (Fin n → α)), (f pq.1 + g pq.2)) ≤
        ∑ r : (Fin (m + n) → α) × (Fin (m + n) → α), (lcsLength (ofFn r.1) (ofFn r.2) : ℝ) := by
    rw [← E.sum_comp]
    refine Finset.sum_le_sum fun pq _ ↦ ?_
    rcases pq with ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩
    have hE1 : (E ((u₁, v₁), (u₂, v₂))).1 = Fin.append u₁ u₂ := rfl
    have hE2 : (E ((u₁, v₁), (u₂, v₂))).2 = Fin.append v₁ v₂ := rfl
    dsimp only [f, g]
    rw [hE1, hE2, ofFn_fin_append, ofFn_fin_append]
    exact_mod_cast lcsLength_add_lcsLength_le_append (ofFn u₁) (ofFn u₂) (ofFn v₁) (ofFn v₂)
  have hm_ne : (Fintype.card α : ℝ) ^ (2 * m) ≠ 0 := (pow_two_mul_card_pos α m).ne'
  have hn_ne : (Fintype.card α : ℝ) ^ (2 * n) ≠ 0 := (pow_two_mul_card_pos α n).ne'
  have hmn_pos : 0 < (Fintype.card α : ℝ) ^ (2 * (m + n)) := pow_two_mul_card_pos α (m + n)
  have hpow :
      (Fintype.card α : ℝ) ^ (2 * (m + n)) =
        (Fintype.card α : ℝ) ^ (2 * m) * (Fintype.card α : ℝ) ^ (2 * n) := by
    rw [mul_add, pow_add]
  rw [expectedLcsLength, expectedLcsLength, expectedLcsLength, div_add_div _ _ hm_ne hn_ne,
    ← hpow]
  exact div_le_div_of_nonneg_right (hsum_split ▸ hsum_le) hmn_pos.le

/-- Over any nonempty finite alphabet `α`, the negated expected LCS length sequence
`n ↦ -expectedLcsLength α n` is subadditive on `ℕ`. -/
theorem subadditive_neg_expectedLcsLength :
    Subadditive (fun n : ℕ ↦ -expectedLcsLength α n) := fun m n ↦ by
  have h := expectedLcsLength_add_le (α := α) m n
  linarith

end ChvatalSankoff

section ChvatalSankoffConstantDef

/-- The Chvátal–Sankoff constant $\gamma(\alpha) = \lim_{n \to \infty}
\mathbb{E}[\mathrm{LCS}_n] / n$ of a nonempty finite alphabet $\alpha$, defined via Fekete's
subadditive limit of `n ↦ -expectedLcsLength α n`. -/
noncomputable def chvatalSankoffConstant (α : Type*) [DecidableEq α] [Fintype α] [Nonempty α] :
    ℝ :=
  -(subadditive_neg_expectedLcsLength (α := α)).lim

/-- Definitional formula for `List.chvatalSankoffConstant` as the negated Fekete limit of
`n ↦ -expectedLcsLength α n`. -/
theorem chvatalSankoffConstant_def (α : Type*) [DecidableEq α] [Fintype α] [Nonempty α] :
    chvatalSankoffConstant α = -(subadditive_neg_expectedLcsLength (α := α)).lim := by
  rfl

end ChvatalSankoffConstantDef

section ChvatalSankoffLimit

variable {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]

private lemma expectedLcsLength_div_le_one (n : ℕ) :
    expectedLcsLength α n / (n : ℝ) ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [div_le_one hn_pos]
    exact expectedLcsLength_le n

private lemma bddBelow_neg_expectedLcsLength_div :
    BddBelow (Set.range fun n : ℕ ↦ -expectedLcsLength α n / (n : ℝ)) := by
  refine ⟨-1, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [neg_div, neg_le_neg_iff]
  exact expectedLcsLength_div_le_one n

/-- Chvátal–Sankoff limit theorem: over any nonempty finite alphabet `α`, the normalized expected
longest common subsequence length `expectedLcsLength α n / n` converges as `n → ∞` to
`chvatalSankoffConstant α`. -/
theorem tendsto_expectedLcsLength_div_atTop :
    Filter.Tendsto (fun n : ℕ ↦ expectedLcsLength α n / (n : ℝ))
      Filter.atTop (nhds (chvatalSankoffConstant α)) := by
  have h := (subadditive_neg_expectedLcsLength (α := α)).tendsto_lim
    bddBelow_neg_expectedLcsLength_div
  simpa [chvatalSankoffConstant, neg_div] using h.neg

/-- For every nonzero word length `n ≠ 0`, the normalized expected LCS length
`expectedLcsLength α n / n` is bounded above by `chvatalSankoffConstant α`. -/
theorem expectedLcsLength_div_le_chvatalSankoffConstant {n : ℕ} (hn : n ≠ 0) :
    expectedLcsLength α n / (n : ℝ) ≤ chvatalSankoffConstant α := by
  have h := (subadditive_neg_expectedLcsLength (α := α)).lim_le_div
    bddBelow_neg_expectedLcsLength_div hn
  rw [neg_div] at h
  rw [chvatalSankoffConstant_def]
  linarith

/-- Variational characterization of the Chvátal–Sankoff constant as the supremum of normalized
expected LCS lengths over all positive word lengths `n ≠ 0`. -/
theorem chvatalSankoffConstant_eq_iSup :
    chvatalSankoffConstant α =
      ⨆ n : {n : ℕ // n ≠ 0}, expectedLcsLength α n.val / (n.val : ℝ) := by
  have : Nonempty {n : ℕ // n ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  have hbdd : BddAbove (Set.range fun n : {n : ℕ // n ≠ 0} ↦
      expectedLcsLength α n.val / (n.val : ℝ)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact expectedLcsLength_div_le_one n.val
  refine le_antisymm ?_
    (ciSup_le fun n ↦ expectedLcsLength_div_le_chvatalSankoffConstant n.property)
  refine le_of_tendsto tendsto_expectedLcsLength_div_atTop ?_
  filter_upwards [Filter.eventually_ne_atTop 0] with n hn
  exact le_ciSup hbdd ⟨n, hn⟩

/-- Over any nonempty finite alphabet `α`, the Chvátal–Sankoff constant satisfies
`1 / |α| ≤ chvatalSankoffConstant α`. -/
theorem one_div_card_le_chvatalSankoffConstant :
    1 / (Fintype.card α : ℝ) ≤ chvatalSankoffConstant α := by
  have h := expectedLcsLength_div_le_chvatalSankoffConstant (α := α) one_ne_zero
  simpa [expectedLcsLength_one] using h

/-- Over any nonempty finite alphabet `α`, the Chvátal–Sankoff constant is nonnegative. -/
theorem chvatalSankoffConstant_nonneg : 0 ≤ chvatalSankoffConstant α :=
  (one_div_nonneg.mpr (Nat.cast_nonneg _)).trans one_div_card_le_chvatalSankoffConstant

/-- Over any nonempty finite alphabet `α`, the Chvátal–Sankoff constant is at most `1`. -/
theorem chvatalSankoffConstant_le_one : chvatalSankoffConstant α ≤ 1 :=
  le_of_tendsto' tendsto_expectedLcsLength_div_atTop expectedLcsLength_div_le_one

/-- Over a unary (`Subsingleton`) nonempty alphabet `α`, every pair of length-`n` words is
identical, so `chvatalSankoffConstant α = 1`. -/
theorem chvatalSankoffConstant_of_subsingleton [Subsingleton α] :
    chvatalSankoffConstant α = 1 := by
  let u : Unique α := uniqueOfSubsingleton (Classical.arbitrary α)
  have hcard : Fintype.card α = 1 := @Fintype.card_unique α u _
  refine le_antisymm chvatalSankoffConstant_le_one ?_
  have h := one_div_card_le_chvatalSankoffConstant (α := α)
  simpa [hcard] using h

end ChvatalSankoffLimit

/-! ### Binary-alphabet (`Bool`) benchmarks and strict superadditivity -/

section BoolBenchmarks

/-- Over the binary alphabet `Bool`, the expected LCS length of two random length-`1` words is
`1 / 2`. -/
theorem expectedLcsLength_bool_one : expectedLcsLength Bool 1 = 1 / 2 := by
  simp [expectedLcsLength_one]

/-- Over the binary alphabet `Bool`, the Chvátal–Sankoff constant is at least `1 / 2`. -/
theorem half_le_chvatalSankoffConstant_bool : (1 / 2 : ℝ) ≤ chvatalSankoffConstant Bool := by
  simpa using one_div_card_le_chvatalSankoffConstant (α := Bool)

/-- Over the binary alphabet `Bool`, the expected LCS length of two independent uniform length-`2`
words equals `9 / 8` (strictly exceeding `2 * expectedLcsLength Bool 1 = 1`). -/
theorem expectedLcsLength_bool_two : expectedLcsLength Bool 2 = 9 / 8 := by
  rw [expectedLcsLength_def]
  let b2 : Bool × Bool ≃ (Fin 2 → Bool) :=
    ⟨fun ab i ↦ if i.val = 0 then ab.1 else ab.2,
     fun f ↦ (f 0, f 1),
     fun ⟨_, _⟩ ↦ rfl,
     fun f ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
  let e : (Bool × Bool) × (Bool × Bool) ≃ (Fin 2 → Bool) × (Fin 2 → Bool) := b2.prodCongr b2
  have hsum_nat :
      (∑ p : (Fin 2 → Bool) × (Fin 2 → Bool), lcsLength (ofFn p.1) (ofFn p.2)) = 18 := by
    rw [← e.sum_comp]
    have hterm : ∀ q : (Bool × Bool) × (Bool × Bool),
        ofFn (e q).1 = [q.1.1, q.1.2] ∧ ofFn (e q).2 = [q.2.1, q.2.2] := by
      rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
      exact ⟨rfl, rfl⟩
    simp_rw [fun q ↦ (hterm q).1, fun q ↦ (hterm q).2]
    simp [Fintype.sum_prod_type]
  have hsum :
      (∑ p : (Fin 2 → Bool) × (Fin 2 → Bool), (lcsLength (ofFn p.1) (ofFn p.2) : ℝ)) = 18 := by
    exact_mod_cast hsum_nat
  rw [hsum, Fintype.card_bool]
  norm_num

/-- Evaluating at word length `n = 2` yields the rational lower bound
`9 / 16 ≤ chvatalSankoffConstant Bool`. -/
theorem nine_sixteenths_le_chvatalSankoffConstant_bool :
    (9 / 16 : ℝ) ≤ chvatalSankoffConstant Bool := by
  have h := expectedLcsLength_div_le_chvatalSankoffConstant (α := Bool) (n := 2) (by decide)
  rw [expectedLcsLength_bool_two] at h
  linarith

/-- Over `Bool`, strict superadditivity at `n = 2` pushes `chvatalSankoffConstant Bool` strictly
above the single-letter collision probability `1 / 2`. -/
theorem half_lt_chvatalSankoffConstant_bool : (1 / 2 : ℝ) < chvatalSankoffConstant Bool :=
  lt_of_lt_of_le (by norm_num) nine_sixteenths_le_chvatalSankoffConstant_bool

end BoolBenchmarks

end List
