module

public import PaperLib.Combinatorics.Words.Antipower.Basic
public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Combinatorics.Words.RunLength
public import PaperLib.Computability.AutomaticSequence.ThueMorse

import PaperLib.Combinatorics.Words.Antipower.ThueMorseOverlap
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Block Substitutions, Arithmetic Subsequences, Symmetries, and Critical Exponents

This module develops the general theory of `p`-`q`-block substitutions over an arbitrary (possibly
infinite) alphabet `α`, their truncated finite-word expansions, infinite-sequence actions, fixed
points, equivalence at `p = 1` with `TauCeti.UniformMorphism`, letterwise intertwinings, `r`-fold
block inflation and `r`-block decimation, and Dekking's theorem that arithmetic subsequences
`n ↦ x (r * n)` of fixed points of `p`-`q`-block substitutions are letter-to-letter codings of
fixed points of `p`-`q`-block substitutions.

We also formalize factor symmetries (`IsReversalInvariant`, `IsMapInvariant`,
`IsBitComplInvariant`), limiting factor frequencies (`HasWordFrequency`) with window-count
normalization, binary right-extension additivity, and strict positivity on uniformly recurrent
words, together with finite-word periods (`HasWordPeriod`) and the `ENNReal`-valued critical
exponent (`criticalExponent`), culminating in power bounds, greatest integer power
characterizations, `criticalExponent (fun _ ↦ a) = ⊤`, and `criticalExponent TauCeti.thueMorse = 2`.

## Main declarations

- `PaperLib.InfiniteWord.infSlice_eq_list_infSlice`,
  `PaperLib.InfiniteWord.mem_oneSidedWordFactors_iff_isFactorOfInf`:
  bridge lemmas identifying `InfiniteWord.infSlice` and `InfiniteWord.oneSidedWordFactors` with
  `List.infSlice` and `List.IsFactorOfInf`.
- `PaperLib.InfiniteWord.BlockSubst`:
  `p`-`q`-block substitutions over an alphabet `α`, with `wordRule`, truncated word expansion
  `expandTrunc`, infinite-sequence action `applySeq`, fixed-point predicate `IsFixedPoint`, and
  equivalence `oneEquivUniformMorphism` with `TauCeti.UniformMorphism`.
- `PaperLib.InfiniteWord.BlockSubst.Intertwines`, `PaperLib.InfiniteWord.BlockSubst.inflate`,
  `PaperLib.InfiniteWord.BlockSubst.decimate`, `PaperLib.InfiniteWord.IsBlockSubstCoding`:
  semiconjugacies, `r`-fold inflation, `r`-block decimation, Dekking's arithmetic subsequence
  theorem `PaperLib.InfiniteWord.BlockSubst.IsFixedPoint.isBlockSubstCoding_mul`, `p * q`-prefix
  uniqueness `PaperLib.InfiniteWord.BlockSubst.IsFixedPoint.eq_of_lt_of_infPrefix_eq`, countability
  `PaperLib.InfiniteWord.countable_setOf_isBlockSubstCoding`, and Cantor non-existence
  `PaperLib.InfiniteWord.exists_not_isBlockSubstCoding_bool`.
- `PaperLib.InfiniteWord.IsReversalInvariant`, `PaperLib.InfiniteWord.IsMapInvariant`,
  `PaperLib.InfiniteWord.IsBitComplInvariant`, `PaperLib.InfiniteWord.HasWordFrequency`:
  infinite-word factor symmetries and limiting factor frequencies, window normalization
  `PaperLib.InfiniteWord.hasWordFrequency_iff_tendsto_window`, binary right-extension additivity
  `PaperLib.InfiniteWord.HasWordFrequency.bool_append_add`, and positivity under uniform recurrence
  `PaperLib.InfiniteWord.HasWordFrequency.pos_of_isUniformlyRecurrentOneSided`.
- `PaperLib.InfiniteWord.HasWordPeriod`, `PaperLib.InfiniteWord.criticalExponent`:
  finite-word periods and infinite-word critical exponent in `ENNReal`, integer-power bounds,
  `PaperLib.InfiniteWord.criticalExponent_const`, and
  `PaperLib.InfiniteWord.criticalExponent_thueMorse`.

## References

- J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  DOI `10.1017/cbo9780511546563`.
- V. Berthé, S. Ferenczi, C. Mauduit, and A. Siegel,
  *Substitutions in Dynamics, Arithmetics and Combinatorics*, Springer, 2002,
  DOI `10.1007/b13861`.
- M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002,
  DOI `10.1017/cbo9781107326019`.
- F. M. Dekking, *Recurrent sets*, Advances in Mathematics **44** (1982), no. 1, 78–104,
  DOI `10.1016/0001-8708(82)90066-4`.
- S. Akiyama, C. Frougny, and J. Sakarovitch,
  *Powers of rationals modulo 1 and rational base number systems*,
  Israel Journal of Mathematics **168** (2008), no. 1, 53–91,
  DOI `10.1007/s11856-008-1056-4`.
* Michel Dekking, *The Thue-Morse sequence in base 3/2*, arXiv:2301.13563 (2023) (source
  licensed under CC BY 4.0).
-/

public section

universe u v

namespace PaperLib.InfiniteWord

open _root_.InfiniteWord

/-! ### 1. Bridge Lemmas Between `InfiniteWord` and `List` Factor APIs -/

section Bridges
variable {α : Type u}
/-- `InfiniteWord.infSlice` coincides with `List.infSlice` on every one-sided infinite word. -/
theorem infSlice_eq_list_infSlice (w : ℕ → α) (i n : ℕ) :
    infSlice w i n = List.infSlice w i n := by
  rw [infSlice_def, List.infSlice_eq_ofFn]

/-- Membership in `InfiniteWord.oneSidedWordFactors w` is equivalent to `List.IsFactorOfInf u w`. -/
theorem mem_oneSidedWordFactors_iff_isFactorOfInf {w : ℕ → α} {u : List α} :
    u ∈ oneSidedWordFactors w ↔ List.IsFactorOfInf u w := by
  simp only [mem_oneSidedWordFactors_iff, infSlice_eq_list_infSlice, List.isFactorOfInf_iff]
end Bridges

/-! ### 2. `p`-`q`-Block Substitutions, Truncated Expansion, and Fixed Points -/
/-- A `p`-`q`-block substitution over an alphabet `α`, assigning to each length-`p` input block
`w : Fin p → α` a length-`q` output block `rule w : Fin q → α`. -/
@[ext]
structure BlockSubst (p q : ℕ) (α : Type u) where
  /-- The `j`-th output letter assigned to the length-`p` input block `w : Fin p → α`. -/
  rule : (Fin p → α) → Fin q → α

namespace BlockSubst

section BasicAction
variable {p q : ℕ} {α : Type u}
/-- The length-`q` output word `List.ofFn (κ.rule w)` assigned to an input block `w : Fin p → α`. -/
@[expose] def wordRule (κ : BlockSubst p q α) (w : Fin p → α) : List α := List.ofFn (κ.rule w)

/-- Definitional unfolding of `BlockSubst.wordRule`. -/
theorem wordRule_def (κ : BlockSubst p q α) (w : Fin p → α) :
    κ.wordRule w = List.ofFn (κ.rule w) := rfl

/-- Every block output word `κ.wordRule w` has length `q`. -/
@[simp, grind =] theorem length_wordRule (κ : BlockSubst p q α) (w : Fin p → α) :
    (κ.wordRule w).length = q := by simp only [wordRule_def, List.length_ofFn]

/-- Indexing into `κ.wordRule w` recovers `κ.rule w`. -/
@[simp, grind =] theorem getElem_wordRule (κ : BlockSubst p q α) (w : Fin p → α) (j : ℕ)
    (hj : j < (κ.wordRule w).length) :
    (κ.wordRule w)[j] = κ.rule w ⟨j, κ.length_wordRule w ▸ hj⟩ := by
  simp only [wordRule_def, List.getElem_ofFn]

/-- Truncated finite-word expansion under a `p`-`q`-block substitution, applying `κ.wordRule` to
each of the `w.length / p` complete consecutive length-`p` blocks of `w` and discarding any
trailing remainder of length `w.length % p` (returning `[]` when `p = 0`). -/
@[expose] def expandTrunc (κ : BlockSubst p q α) (w : List α) : List α :=
  (List.ofFn fun b : Fin (w.length / p) ↦
    κ.wordRule fun i : Fin p ↦
      w[p * b.val + i.val]'(((Nat.add_lt_add_left i.isLt (p * b.val)).trans_eq
        (Nat.mul_add_one p b.val).symm).trans_le
          ((Nat.mul_le_mul_left p b.isLt).trans (Nat.mul_div_le w.length p)))).flatten

/-- Definitional unfolding of `BlockSubst.expandTrunc`. -/
theorem expandTrunc_def (κ : BlockSubst p q α) (w : List α) :
    κ.expandTrunc w =
      (List.ofFn fun b : Fin (w.length / p) ↦
        κ.wordRule fun i : Fin p ↦
          w[p * b.val + i.val]'(((Nat.add_lt_add_left i.isLt (p * b.val)).trans_eq
            (Nat.mul_add_one p b.val).symm).trans_le
              ((Nat.mul_le_mul_left p b.isLt).trans (Nat.mul_div_le w.length p)))).flatten := rfl

/-- The truncated expansion `κ.expandTrunc w` has length `(w.length / p) * q`. -/
@[simp, grind =] theorem length_expandTrunc (κ : BlockSubst p q α) (w : List α) :
    (κ.expandTrunc w).length = (w.length / p) * q :=
  PaperLib.List.length_flatten_ofFn_of_length_eq fun _ ↦ κ.length_wordRule _

/-- Truncated expansion of the empty word is empty. -/
@[simp] theorem expandTrunc_nil (κ : BlockSubst p q α) : κ.expandTrunc [] = [] := by
  simp only [expandTrunc_def, List.length_nil, Nat.zero_div, List.ofFn_zero, List.flatten_nil]

/-- Indexing into `κ.expandTrunc w` at `n < (κ.expandTrunc w).length` evaluates `κ.rule` on the
`(n / q)`-th complete length-`p` block of `w` at output offset `n % q`. -/
theorem getElem_expandTrunc (κ : BlockSubst p q α) (w : List α) (n : ℕ)
    (hn : n < (κ.expandTrunc w).length) :
    (κ.expandTrunc w)[n] =
      κ.rule
        (fun i : Fin p ↦ w[p * (n / q) + i.val]'(by
          have hnq := κ.length_expandTrunc w ▸ hn
          have hb := (Nat.div_lt_iff_lt_mul
            (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hnq))).mpr hnq
          exact ((Nat.add_lt_add_left i.isLt _).trans_eq (Nat.mul_add_one p _).symm).trans_le
            ((Nat.mul_le_mul_left p hb).trans (Nat.mul_div_le w.length p))))
        ⟨n % q, Nat.mod_lt n (Nat.pos_of_mul_pos_left
          (Nat.zero_lt_of_lt (κ.length_expandTrunc w ▸ hn)))⟩ := by
  have hnq : n < (w.length / p) * q := κ.length_expandTrunc w ▸ hn
  have hq : 0 < q := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hnq)
  have hb : n / q < w.length / p := (Nat.div_lt_iff_lt_mul hq).mpr hnq
  let F : Fin (w.length / p) → List α := fun b ↦
    κ.wordRule fun i : Fin p ↦ w[p * b.val + i.val]'(((Nat.add_lt_add_left i.isLt _).trans_eq
      (Nat.mul_add_one p b.val).symm).trans_le
        ((Nat.mul_le_mul_left p b.isLt).trans (Nat.mul_div_le w.length p)))
  have hF : ∀ b, (F b).length = q := fun _ ↦ κ.length_wordRule _
  have hwb : PaperLib.List.wordBlock (κ.expandTrunc w) q (n / q) = F ⟨n / q, hb⟩ :=
    PaperLib.List.wordBlock_flatten_ofFn hF ⟨n / q, hb⟩
  have hmod : n % q < (PaperLib.List.wordBlock (κ.expandTrunc w) q (n / q)).length := by
    rw [hwb, hF]; exact Nat.mod_lt n hq
  have hidx : (n / q) * q + n % q = n := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hlhs : (PaperLib.List.wordBlock (κ.expandTrunc w) q (n / q))[n % q] =
      (κ.expandTrunc w)[n] := by
    rw [PaperLib.List.getElem_wordBlock hmod]; congr 1
  have hrhs : (PaperLib.List.wordBlock (κ.expandTrunc w) q (n / q))[n % q] =
      (F ⟨n / q, hb⟩)[n % q]'(by rw [hF]; exact Nat.mod_lt n hq) := by simp only [hwb]
  rw [← hlhs, hrhs]; simp only [F, getElem_wordRule]

/-- For `p ≥ 1`, `κ.expandTrunc w` depends only on the prefix of `w` of length `(w.length / p) * p`.
-/
theorem expandTrunc_eq_take [NeZero p] (κ : BlockSubst p q α) (w : List α) :
    κ.expandTrunc w = κ.expandTrunc (w.take ((w.length / p) * p)) := by
  have hle : (w.length / p) * p ≤ w.length := Nat.div_mul_le_self w.length p
  refine List.ext_getElem ?_ fun n hn₁ hn₂ ↦ ?_
  · rw [κ.length_expandTrunc, κ.length_expandTrunc, List.length_take_of_le hle,
      Nat.mul_div_cancel _ (NeZero.pos p)]
  · rw [κ.getElem_expandTrunc w n hn₁, κ.getElem_expandTrunc _ n hn₂]
    congr 1; funext i; exact List.getElem_take.symm

/-- For `p ≥ 1`, when `p` divides `u.length`, `κ.expandTrunc` distributes over concatenation
`u ++ v`. -/
theorem expandTrunc_append_of_dvd [NeZero p] (κ : BlockSubst p q α) {u : List α}
    (hu : p ∣ u.length) (v : List α) :
    κ.expandTrunc (u ++ v) = κ.expandTrunc u ++ κ.expandTrunc v := by
  obtain ⟨r, hr⟩ := hu
  have hp : 0 < p := NeZero.pos p
  have hdiv_u : u.length / p = r := by rw [hr, Nat.mul_div_right r hp]
  have hdiv_uv : (u ++ v).length / p = r + v.length / p := by
    rw [List.length_append, hr, Nat.mul_add_div hp]
  refine List.ext_getElem ?_ fun n hn₁ hn₂ ↦ ?_
  · rw [List.length_append, κ.length_expandTrunc, κ.length_expandTrunc, κ.length_expandTrunc,
      hdiv_uv, hdiv_u, Nat.add_mul]
  · have hnq : n < (r + v.length / p) * q := by rwa [κ.length_expandTrunc, hdiv_uv] at hn₁
    have hq : 0 < q := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hnq)
    rw [κ.getElem_expandTrunc (u ++ v) n hn₁, List.getElem_append]
    by_cases hlt : n < (κ.expandTrunc u).length
    · simp only [hlt, ↓reduceDIte]; rw [κ.getElem_expandTrunc u n hlt]
      have hb_lt : n / q < r :=
        (Nat.div_lt_iff_lt_mul hq).mpr (by rwa [κ.length_expandTrunc, hdiv_u] at hlt)
      congr 1; funext i
      exact List.getElem_append_left (hr ▸
        ((Nat.add_lt_add_left i.isLt _).trans_eq (Nat.mul_add_one p _).symm).trans_le
          (Nat.mul_le_mul_left p hb_lt))
    · simp only [hlt, ↓reduceDIte]
      have hge : r * q ≤ n := by rw [κ.length_expandTrunc, hdiv_u] at hlt; omega
      have hn_sub : n - (κ.expandTrunc u).length < (κ.expandTrunc v).length := by
        rw [List.length_append] at hn₂; omega
      rw [κ.getElem_expandTrunc v _ hn_sub]
      have hlen_u_exp : (κ.expandTrunc u).length = q * r := by
        rw [κ.length_expandTrunc, hdiv_u, Nat.mul_comm]
      have hn_eq : n = q * r + (n - q * r) := by omega
      have hdiv_sub : (n - q * r) / q = n / q - r := by
        conv_rhs => rw [hn_eq, Nat.mul_add_div hq, Nat.add_sub_cancel_left]
      have hmod_sub : (n - q * r) % q = n % q := by conv_rhs => rw [hn_eq, Nat.mul_add_mod]
      have hb_ge : r ≤ n / q := by rw [hn_eq, Nat.mul_add_div hq]; omega
      congr 1
      · funext i
        have hi_ge : u.length ≤ p * (n / q) + i.val :=
          hr ▸ (Nat.mul_le_mul_left p hb_ge).trans (Nat.le_add_right _ _)
        rw [List.getElem_append_right hi_ge]; congr 1
        simp only [hlen_u_exp, hdiv_sub, hr]; rw [Nat.mul_sub_left_distrib]
        have := Nat.mul_le_mul_left p hb_ge; omega
      · ext; simp only [hlen_u_exp, hmod_sub]

/-- For `2`-`q`-block substitutions, appending a single trailing letter to an even-length word does
not change `expandTrunc`. -/
theorem expandTrunc_append_singleton_of_even (κ : BlockSubst 2 q α) {w : List α}
    (hw : Even w.length) (a : α) :
    κ.expandTrunc (w ++ [a]) = κ.expandTrunc w := by
  rw [κ.expandTrunc_append_of_dvd (even_iff_two_dvd.mp hw) [a]]
  have hsingle : κ.expandTrunc [a] = [] := by
    rw [← List.length_eq_zero_iff, κ.length_expandTrunc]
    simp only [List.length_singleton, Nat.reduceDiv, Nat.zero_mul]
  rw [hsingle, List.append_nil]

/-- Action of a `p`-`q`-block substitution (`q ≥ 1`) on right-infinite words `x : ℕ → α`. -/
def applySeq [NeZero q] (κ : BlockSubst p q α) (x : ℕ → α) (n : ℕ) : α :=
  κ.rule (fun i : Fin p ↦ x (p * (n / q) + i.val)) ⟨n % q, Nat.mod_lt n (NeZero.pos q)⟩

/-- Definitional unfolding of `BlockSubst.applySeq`. -/
theorem applySeq_def [NeZero q] (κ : BlockSubst p q α) (x : ℕ → α) (n : ℕ) :
    κ.applySeq x n =
      κ.rule (fun i : Fin p ↦ x (p * (n / q) + i.val)) ⟨n % q, Nat.mod_lt n (NeZero.pos q)⟩ := by
  rfl

/-- Evaluation of `κ.applySeq x` at `q * k + j` (`j : Fin q`) selects the `j`-th output coordinate
of the `k`-th length-`p` block of `x`. -/
theorem applySeq_mul_add [NeZero q] (κ : BlockSubst p q α) (x : ℕ → α) (k : ℕ) (j : Fin q) :
    κ.applySeq x (q * k + j.val) = κ.rule (fun i : Fin p ↦ x (p * k + i.val)) j := by
  have hdiv : (q * k + j.val) / q = k := by
    rw [Nat.mul_add_div (NeZero.pos q), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (q * k + j.val) % q = j.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [applySeq_def]; congr 1
  · funext i; rw [hdiv]
  · exact Fin.ext hmod

/-- A right-infinite word `x : ℕ → α` is a fixed point of `κ : BlockSubst p q α` if every `k`-th
length-`q` block of `x` equals the `κ.rule`-image of the `k`-th length-`p` block of `x`. -/
def IsFixedPoint (κ : BlockSubst p q α) (x : ℕ → α) : Prop :=
  ∀ (k : ℕ) (j : Fin q), x (q * k + j.val) = κ.rule (fun i : Fin p ↦ x (p * k + i.val)) j

/-- Definitional unfolding of `BlockSubst.IsFixedPoint`. -/
theorem isFixedPoint_def (κ : BlockSubst p q α) (x : ℕ → α) :
    κ.IsFixedPoint x =
      ∀ (k : ℕ) (j : Fin q), x (q * k + j.val) = κ.rule (fun i : Fin p ↦ x (p * k + i.val)) j := by
  rfl

/-- Logical unfolding equivalence for `BlockSubst.IsFixedPoint`. -/
@[grind =] theorem isFixedPoint_iff {κ : BlockSubst p q α} {x : ℕ → α} :
    κ.IsFixedPoint x ↔
      ∀ (k : ℕ) (j : Fin q), x (q * k + j.val) = κ.rule (fun i : Fin p ↦ x (p * k + i.val)) j := by
  exact Iff.rfl

/-- For `q ≥ 1`, `x` is a fixed point of `κ` if and only if `κ.applySeq x = x`. -/
theorem isFixedPoint_iff_applySeq_eq [NeZero q] {κ : BlockSubst p q α} {x : ℕ → α} :
    κ.IsFixedPoint x ↔ κ.applySeq x = x := by
  refine ⟨fun hx ↦ funext fun n ↦ ?_, fun heq k j ↦ ?_⟩
  · let j : Fin q := ⟨n % q, Nat.mod_lt n (NeZero.pos q)⟩
    have hn : q * (n / q) + j.val = n := Nat.div_add_mod n q
    rw [← hn, κ.applySeq_mul_add, hx (n / q) j]
  · exact (congrFun heq _).symm.trans (κ.applySeq_mul_add x k j)

/-- On a fixed point `x` of `κ` (`p ≥ 1`), expanding the slice `List.infSlice x (p * k) (p * m)`
via `κ.expandTrunc` produces `List.infSlice x (q * k) (q * m)`. -/
theorem IsFixedPoint.infSlice_mul_eq_expandTrunc [NeZero p] {κ : BlockSubst p q α} {x : ℕ → α}
    (hx : κ.IsFixedPoint x) (k m : ℕ) :
    List.infSlice x (q * k) (q * m) = κ.expandTrunc (List.infSlice x (p * k) (p * m)) := by
  refine List.ext_getElem ?_ fun n hn₁ hn₂ ↦ ?_
  · rw [List.length_infSlice, κ.length_expandTrunc, List.length_infSlice,
      Nat.mul_div_right m (NeZero.pos p), Nat.mul_comm]
  · rw [List.length_infSlice] at hn₁
    have hq : 0 < q := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hn₁)
    let j : Fin q := ⟨n % q, Nat.mod_lt n hq⟩
    have hn_eq : q * k + n = q * (k + n / q) + j.val := by
      rw [Nat.mul_add, Nat.add_assoc, Nat.div_add_mod n q]
    rw [List.getElem_infSlice, hn_eq, hx (k + n / q) j, κ.getElem_expandTrunc _ n hn₂]
    congr 1; funext i; rw [List.getElem_infSlice, Nat.mul_add, Nat.add_assoc]

/-- On a fixed point `x` of `κ` (`p ≥ 1`), expanding the prefix `List.infPrefix x (p * m)` via
`κ.expandTrunc` produces `List.infPrefix x (q * m)`. -/
theorem IsFixedPoint.infPrefix_mul_eq_expandTrunc [NeZero p] {κ : BlockSubst p q α} {x : ℕ → α}
    (hx : κ.IsFixedPoint x) (m : ℕ) :
    List.infPrefix x (q * m) = κ.expandTrunc (List.infPrefix x (p * m)) := by
  simpa only [Nat.mul_zero, List.infSlice_zero_left] using hx.infSlice_mul_eq_expandTrunc 0 m
end BasicAction

/-! ### 3. Equivalence Between `1`-`k`-Block Substitutions and `k`-Uniform Morphisms -/

section UniformMorphismEquiv
/-- Canonical equivalence between `1`-`k`-block substitutions over `α` and `k`-uniform morphisms
`TauCeti.UniformMorphism k α`. -/
def oneEquivUniformMorphism (k : ℕ) (α : Type u) :
    BlockSubst 1 k α ≃ TauCeti.UniformMorphism k α where
  toFun κ := ⟨fun a d ↦ κ.rule (fun _ ↦ a) d⟩
  invFun φ := ⟨fun w d ↦ φ.block (w 0) d⟩
  left_inv κ := by
    cases κ with
    | mk rule =>
      dsimp only; congr; funext w d; congr 1; funext i; rw [Subsingleton.elim i 0]
  right_inv _ := rfl

/-- Forward block evaluation of `oneEquivUniformMorphism`. -/
@[simp] theorem oneEquivUniformMorphism_apply {k : ℕ} {α : Type u} (κ : BlockSubst 1 k α) (a : α)
    (d : Fin k) :
    (oneEquivUniformMorphism k α κ).block a d = κ.rule (fun _ ↦ a) d := by rfl

/-- Inverse rule evaluation of `(oneEquivUniformMorphism k α).symm`. -/
@[simp] theorem oneEquivUniformMorphism_symm_apply {k : ℕ} {α : Type u}
    (φ : TauCeti.UniformMorphism k α) (w : Fin 1 → α) (d : Fin k) :
    ((oneEquivUniformMorphism k α).symm φ).rule w d = φ.block (w 0) d := by rfl

/-- For `2 ≤ k`, the morphic fixed point `φ.fixedPoint a₀` of a `k`-uniform morphism `φ`
prolongable at `a₀` is a fixed point of the corresponding `1`-`k`-block substitution. -/
theorem isFixedPoint_oneEquivUniformMorphism_symm_fixedPoint {k : ℕ} [NeZero k] {α : Type u}
    {φ : TauCeti.UniformMorphism k α} {a₀ : α} (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀) :
    ((oneEquivUniformMorphism k α).symm φ).IsFixedPoint (φ.fixedPoint a₀) := by
  rw [isFixedPoint_iff]
  intro n d
  simp only [oneEquivUniformMorphism_symm_apply, Fin.val_zero, Nat.one_mul, Nat.add_zero]
  exact hφ.fixedPoint_mul_add hk d n
end UniformMorphismEquiv

/-! ### 4. Intertwinings, Block Inflation, and Block Decimation -/

section IntertwinesInflateDecimate
variable {p q : ℕ} {α : Type u} {β : Type v}
/-- Letterwise intertwining (semiconjugacy) `τ : α → β` from `κ₁ : BlockSubst p q α` to
`κ₂ : BlockSubst p q β`. -/
def Intertwines (κ₁ : BlockSubst p q α) (κ₂ : BlockSubst p q β) (τ : α → β) : Prop :=
  ∀ (w : Fin p → α) (j : Fin q), τ (κ₁.rule w j) = κ₂.rule (τ ∘ w) j

/-- Definitional unfolding of `BlockSubst.Intertwines`. -/
theorem intertwines_def (κ₁ : BlockSubst p q α) (κ₂ : BlockSubst p q β) (τ : α → β) :
    κ₁.Intertwines κ₂ τ = ∀ (w : Fin p → α) (j : Fin q), τ (κ₁.rule w j) = κ₂.rule (τ ∘ w) j := by
  rfl

/-- Logical unfolding equivalence for `BlockSubst.Intertwines`. -/
@[grind =] theorem intertwines_iff {κ₁ : BlockSubst p q α} {κ₂ : BlockSubst p q β}
    {τ : α → β} :
    κ₁.Intertwines κ₂ τ ↔ ∀ (w : Fin p → α) (j : Fin q), τ (κ₁.rule w j) = κ₂.rule (τ ∘ w) j := by
  exact Iff.rfl

/-- An intertwining map `τ : α → β` sends fixed points of `κ₁` to fixed points of `κ₂`. -/
theorem Intertwines.isFixedPoint_comp {κ₁ : BlockSubst p q α} {κ₂ : BlockSubst p q β} {τ : α → β}
    (hτ : κ₁.Intertwines κ₂ τ) {x : ℕ → α} (hx : κ₁.IsFixedPoint x) :
    κ₂.IsFixedPoint (τ ∘ x) := by
  rw [isFixedPoint_iff]
  exact fun k j ↦ (congrArg τ (hx k j)).trans (hτ (fun i : Fin p ↦ x (p * k + i.val)) j)

/-- An intertwining map `τ : α → β` commutes with truncated finite-word expansion. -/
theorem Intertwines.expandTrunc_map {κ₁ : BlockSubst p q α} {κ₂ : BlockSubst p q β}
    {τ : α → β} (hτ : κ₁.Intertwines κ₂ τ) (w : List α) :
    (κ₁.expandTrunc w).map τ = κ₂.expandTrunc (w.map τ) := by
  refine List.ext_getElem ?_ fun n hn₁ hn₂ ↦ ?_
  · rw [List.length_map, κ₁.length_expandTrunc, κ₂.length_expandTrunc, List.length_map]
  · rw [List.length_map] at hn₁
    rw [List.getElem_map, κ₁.getElem_expandTrunc w n hn₁, κ₂.getElem_expandTrunc (w.map τ) n hn₂,
      hτ]
    congr 1; funext i; simp only [Function.comp_apply, List.getElem_map]

/-- The `r`-fold block inflation of `κ : BlockSubst p q α`, acting independently via `κ` on `r`
consecutive sub-blocks to form a `(p * r)`-`(q * r)`-block substitution on `α`. -/
def inflate (κ : BlockSubst p q α) (r : ℕ) : BlockSubst (p * r) (q * r) α where
  rule W j :=
    κ.rule
      (fun i : Fin p ↦ W ⟨p * (j.val / q) + i.val,
        ((Nat.add_lt_add_left i.isLt _).trans_eq (Nat.mul_add_one p _).symm).trans_le
          (Nat.mul_le_mul_left p ((Nat.div_lt_iff_lt_mul
            (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt j.isLt))).mpr
              (Nat.mul_comm q r ▸ j.isLt)))⟩)
      ⟨j.val % q, Nat.mod_lt j.val (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt j.isLt))⟩

/-- Definitional unfolding of `BlockSubst.inflate`. -/
theorem inflate_def (κ : BlockSubst p q α) (r : ℕ) :
    κ.inflate r =
      ⟨fun W j ↦ κ.rule
        (fun i : Fin p ↦ W ⟨p * (j.val / q) + i.val,
          ((Nat.add_lt_add_left i.isLt _).trans_eq (Nat.mul_add_one p _).symm).trans_le
            (Nat.mul_le_mul_left p ((Nat.div_lt_iff_lt_mul
              (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt j.isLt))).mpr
                (Nat.mul_comm q r ▸ j.isLt)))⟩)
        ⟨j.val % q, Nat.mod_lt j.val (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt j.isLt))⟩⟩ := by
  rfl

/-- Rule evaluation of `(κ.inflate r).rule` on a length-`(p * r)` block `W` at index `j`. -/
@[simp] theorem inflate_rule (κ : BlockSubst p q α) (r : ℕ) (W : Fin (p * r) → α)
    (j : Fin (q * r)) :
    (κ.inflate r).rule W j =
      κ.rule
        (fun i : Fin p ↦ W ⟨p * (j.val / q) + i.val,
          ((Nat.add_lt_add_left i.isLt _).trans_eq (Nat.mul_add_one p _).symm).trans_le
            (Nat.mul_le_mul_left p ((Nat.div_lt_iff_lt_mul
              (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt j.isLt))).mpr
                (Nat.mul_comm q r ▸ j.isLt)))⟩)
        ⟨j.val % q, Nat.mod_lt j.val (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt j.isLt))⟩ := by
  rfl

/-- Every fixed point of `κ` is also a fixed point of its `r`-fold inflation `κ.inflate r`. -/
theorem IsFixedPoint.inflate {κ : BlockSubst p q α} {x : ℕ → α} (hx : κ.IsFixedPoint x) (r : ℕ) :
    (κ.inflate r).IsFixedPoint x := by
  rw [isFixedPoint_iff]
  intro k j
  have hq : 0 < q := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt j.isLt)
  let t : Fin q := ⟨j.val % q, Nat.mod_lt j.val hq⟩
  have hj_eq : (q * r) * k + j.val = q * (r * k + j.val / q) + t.val := by
    calc
      (q * r) * k + j.val = q * (r * k) + (q * (j.val / q) + t.val) := by
        rw [Nat.mul_assoc, Nat.div_add_mod j.val q]
      _ = q * (r * k + j.val / q) + t.val := by rw [← Nat.add_assoc, ← Nat.mul_add]
  rw [hj_eq, hx (r * k + j.val / q) t, inflate_rule]
  congr 1; funext i; dsimp only; congr 1
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

/-- The `r`-block decimation of `κ : BlockSubst p q α` (`r ≥ 1`), inducing a `p`-`q`-block
substitution on the `r`-tuple alphabet `Fin r → α` by flattening `p` consecutive `r`-blocks into
`Fin (p * r) → α`, applying `κ.inflate r`, and regrouping into `q` consecutive `r`-blocks. -/
def decimate (κ : BlockSubst p q α) (r : ℕ) [NeZero r] : BlockSubst p q (Fin r → α) where
  rule B j u :=
    (κ.inflate r).rule
      (fun idx : Fin (p * r) ↦
        B ⟨idx.val / r, (Nat.div_lt_iff_lt_mul (NeZero.pos r)).mpr idx.isLt⟩
          ⟨idx.val % r, Nat.mod_lt idx.val (NeZero.pos r)⟩)
      ⟨r * j.val + u.val, ((Nat.add_lt_add_left u.isLt (r * j.val)).trans_eq
        (Nat.mul_add_one r j.val).symm).trans_le
          ((Nat.mul_le_mul_left r j.isLt).trans_eq (Nat.mul_comm r q))⟩

/-- Definitional unfolding of `BlockSubst.decimate`. -/
theorem decimate_def (κ : BlockSubst p q α) (r : ℕ) [NeZero r] :
    κ.decimate r =
      ⟨fun B j u ↦
        (κ.inflate r).rule
          (fun idx : Fin (p * r) ↦
            B ⟨idx.val / r, (Nat.div_lt_iff_lt_mul (NeZero.pos r)).mpr idx.isLt⟩
              ⟨idx.val % r, Nat.mod_lt idx.val (NeZero.pos r)⟩)
          ⟨r * j.val + u.val, ((Nat.add_lt_add_left u.isLt (r * j.val)).trans_eq
            (Nat.mul_add_one r j.val).symm).trans_le
              ((Nat.mul_le_mul_left r j.isLt).trans_eq (Nat.mul_comm r q))⟩⟩ := by rfl

/-- If `x` is a fixed point of `κ`, then the `r`-block sequence `N ↦ (i ↦ x (r * N + i))` is a
fixed point of `κ.decimate r`. -/
theorem IsFixedPoint.decimate {κ : BlockSubst p q α} {x : ℕ → α} (hx : κ.IsFixedPoint x)
    (r : ℕ) [NeZero r] :
    (κ.decimate r).IsFixedPoint (fun N (i : Fin r) ↦ x (r * N + i.val)) := by
  rw [isFixedPoint_iff]
  intro k j; funext u
  let out : Fin (q * r) := ⟨r * j.val + u.val, ((Nat.add_lt_add_left u.isLt (r * j.val)).trans_eq
    (Nat.mul_add_one r j.val).symm).trans_le
      ((Nat.mul_le_mul_left r j.isLt).trans_eq (Nat.mul_comm r q))⟩
  have hlhs : r * (q * k + j.val) + u.val = (q * r) * k + out.val := by
    dsimp only [out]
    rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm r q]
  rw [hlhs, (hx.inflate r) k out, decimate_def]
  dsimp only; congr 1; funext idx; congr 1
  have hdiv : r * (idx.val / r) + idx.val % r = idx.val := Nat.div_add_mod idx.val r
  have hmul : (p * r) * k = r * (p * k) := by rw [Nat.mul_comm p r, Nat.mul_assoc]
  conv_lhs => rw [hmul, ← hdiv, ← Nat.add_assoc, ← Nat.mul_add]

/-- When `p < q`, any two fixed points of `κ : BlockSubst p q α` that agree on their length-`p * q`
prefixes are equal everywhere. -/
theorem IsFixedPoint.eq_of_lt_of_infPrefix_eq {κ : BlockSubst p q α} {z₁ z₂ : ℕ → α}
    (hpq : p < q) (hz₁ : κ.IsFixedPoint z₁) (hz₂ : κ.IsFixedPoint z₂)
    (hpref : List.infPrefix z₁ (p * q) = List.infPrefix z₂ (p * q)) :
    z₁ = z₂ := by
  rw [isFixedPoint_iff] at hz₁ hz₂
  have hq : 0 < q := Nat.zero_lt_of_lt hpq
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < p * q
    · have h1 := congrArg (·[n]?) hpref
      simp only [List.getElem?_infPrefix, hlt, ↓reduceIte, Option.some.injEq] at h1
      exact h1
    · let k := n / q
      let j : Fin q := ⟨n % q, Nat.mod_lt n hq⟩
      have hdiv : q * k + j.val = n := Nat.div_add_mod n q
      have hp_le_k : p ≤ k := by
        rw [← Nat.mul_div_cancel p hq]
        exact Nat.div_le_div_right (Nat.le_of_not_lt hlt)
      rw [← hdiv, hz₁ k j, hz₂ k j]
      congr 1; funext i
      refine ih (p * k + i.val) ?_
      calc
        p * k + i.val < p * k + p := Nat.add_lt_add_left i.isLt (p * k)
        _ ≤ p * k + k := Nat.add_le_add_left hp_le_k (p * k)
        _ = (p + 1) * k := (Nat.add_one_mul p k).symm
        _ ≤ q * k := Nat.mul_le_mul_right k hpq
        _ ≤ q * k + j.val := Nat.le_add_right _ _
        _ = n := hdiv
end IntertwinesInflateDecimate
end BlockSubst

/-! ### 5. Block-Substitution Codings and Dekking's Arithmetic Subsequence Theorem -/

section BlockSubstCoding
/-- Predicate asserting that `y : ℕ → α` is a letter-to-letter coding of a fixed point of a
`p`-`q`-block substitution over a canonical finite alphabet `Fin m`. -/
def IsBlockSubstCoding (p q : ℕ) {α : Type u} (y : ℕ → α) : Prop :=
  ∃ (m : ℕ) (κ : BlockSubst p q (Fin m)) (z : ℕ → Fin m) (τ : Fin m → α),
    κ.IsFixedPoint z ∧ ∀ n, y n = τ (z n)

/-- Definitional unfolding of `IsBlockSubstCoding`. -/
theorem isBlockSubstCoding_def (p q : ℕ) {α : Type u} (y : ℕ → α) :
    IsBlockSubstCoding p q y =
      ∃ (m : ℕ) (κ : BlockSubst p q (Fin m)) (z : ℕ → Fin m) (τ : Fin m → α),
        κ.IsFixedPoint z ∧ ∀ n, y n = τ (z n) := by rfl

/-- Logical unfolding equivalence for `IsBlockSubstCoding`. -/
@[grind =] theorem isBlockSubstCoding_iff {p q : ℕ} {α : Type u} {y : ℕ → α} :
    IsBlockSubstCoding p q y ↔
      ∃ (m : ℕ) (κ : BlockSubst p q (Fin m)) (z : ℕ → Fin m) (τ : Fin m → α),
        κ.IsFixedPoint z ∧ ∀ n, y n = τ (z n) := by exact Iff.rfl

/-- Construct `IsBlockSubstCoding p q y` from a fixed point `z : ℕ → β` of a `p`-`q`-block
substitution over any finite alphabet `[Finite β]`. -/
theorem IsBlockSubstCoding.of_isFixedPoint_finite {p q : ℕ} {α : Type u} {β : Type v}
    [Finite β] {κ : BlockSubst p q β} {z : ℕ → β} (hz : κ.IsFixedPoint z) (τ : β → α)
    {y : ℕ → α} (hy : ∀ n, y n = τ (z n)) :
    IsBlockSubstCoding p q y := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  let κ' : BlockSubst p q (Fin m) := ⟨fun w j ↦ e (κ.rule (e.symm ∘ w) j)⟩
  have hint : κ.Intertwines κ' e := fun w j ↦ by
    dsimp only [κ']; congr 2; funext i; exact (e.symm_apply_apply (w i)).symm
  exact ⟨m, κ', e ∘ z, τ ∘ e.symm, hint.isFixedPoint_comp hz,
    fun n ↦ by simp only [Function.comp_apply, Equiv.symm_apply_apply, hy n]⟩

/-- Equivalence between `IsBlockSubstCoding p q y` (on canonical `Fin m` alphabets) and existence of
a finite coding alphabet `β : Type u` with `[Finite β]`. -/
theorem isBlockSubstCoding_iff_exists_finite {p q : ℕ} {α : Type u} {y : ℕ → α} :
    IsBlockSubstCoding p q y ↔
      ∃ (β : Type u) (_ : Finite β) (κ : BlockSubst p q β) (z : ℕ → β) (τ : β → α),
        κ.IsFixedPoint z ∧ ∀ n, y n = τ (z n) := by
  refine ⟨fun ⟨m, κ, z, τ, hz, hy⟩ ↦ ?_,
    fun ⟨_, _, _, _, τ, hz, hy⟩ ↦ IsBlockSubstCoding.of_isFixedPoint_finite hz τ hy⟩
  let κ' : BlockSubst p q (ULift.{u} (Fin m)) :=
    ⟨fun w j ↦ ULift.up (κ.rule (fun i ↦ (w i).down) j)⟩
  have hint : κ.Intertwines κ' ULift.up := fun _ _ ↦ rfl
  exact ⟨ULift.{u} (Fin m), inferInstance, κ', ULift.up ∘ z, fun b ↦ τ b.down,
    hint.isFixedPoint_comp hz, fun n ↦ hy n⟩

/-- Post-composing a `p`-`q`-block-substitution coding `y : ℕ → α` with any map `σ : α → γ`
preserves `IsBlockSubstCoding p q`. -/
theorem IsBlockSubstCoding.comp {p q : ℕ} {α : Type u} {γ : Type v} {y : ℕ → α}
    (hy : IsBlockSubstCoding p q y) (σ : α → γ) :
    IsBlockSubstCoding p q (σ ∘ y) := by
  obtain ⟨m, κ, z, τ, hz, hyz⟩ := hy
  exact ⟨m, κ, z, σ ∘ τ, hz, fun n ↦ by simp only [Function.comp_apply, hyz n]⟩

/-- **Dekking's arithmetic subsequence theorem**: over any finite alphabet `[Finite α]`, if
`x : ℕ → α` is a fixed point of a `p`-`q`-block substitution `κ` and `0 < r`, then the arithmetic
subsequence `n ↦ x (r * n)` is a letter-to-letter coding of a fixed point of a `p`-`q`-block
substitution. -/
theorem BlockSubst.IsFixedPoint.isBlockSubstCoding_mul {p q : ℕ} {α : Type u} [Finite α]
    {κ : BlockSubst p q α} {x : ℕ → α} (hx : κ.IsFixedPoint x) {r : ℕ} (hr : 0 < r) :
    IsBlockSubstCoding p q (fun n ↦ x (r * n)) := by
  have : NeZero r := ⟨hr.ne'⟩
  exact IsBlockSubstCoding.of_isFixedPoint_finite (hx.decimate r) (fun b ↦ b ⟨0, hr⟩)
    fun _ ↦ by simp only [Nat.add_zero]

/-- Explicit `Fintype`-witness form of Dekking's arithmetic subsequence theorem over a finite
alphabet `[Finite α]`, using the `r`-tuple alphabet `Fin r → α`. -/
theorem BlockSubst.IsFixedPoint.exists_fintype_blockSubst_coding_mul {p q : ℕ} {α : Type u}
    [Finite α] {κ : BlockSubst p q α} {x : ℕ → α} (hx : κ.IsFixedPoint x) {r : ℕ} (hr : 0 < r) :
    ∃ (β : Type u) (_ : Fintype β) (κ' : BlockSubst p q β) (z : ℕ → β) (τ : β → α),
      κ'.IsFixedPoint z ∧ ∀ n, x (r * n) = τ (z n) := by
  have := Fintype.ofFinite α
  have : NeZero r := ⟨hr.ne'⟩
  exact ⟨Fin r → α, inferInstance, κ.decimate r, fun N i ↦ x (r * N + i.val), fun b ↦ b ⟨0, hr⟩,
    hx.decimate r, fun _ ↦ by simp only [Nat.add_zero]⟩

/-- For `p < q` and any countable alphabet `α`, the set of sequences `y : ℕ → α` satisfying
`IsBlockSubstCoding p q y` is countable. -/
theorem countable_setOf_isBlockSubstCoding {p q : ℕ} {α : Type u} [Countable α] (hpq : p < q) :
    { y : ℕ → α | IsBlockSubstCoding p q y }.Countable := by
  let S (m : ℕ) : Set (ℕ → α) := { y | ∃ (κ : BlockSubst p q (Fin m)) (z : ℕ → Fin m)
    (τ : Fin m → α), κ.IsFixedPoint z ∧ ∀ n, y n = τ (z n) }
  have hS : { y : ℕ → α | IsBlockSubstCoding p q y } = ⋃ m : ℕ, S m := by
    ext y; simp only [Set.mem_ofPred_eq, isBlockSubstCoding_iff, Set.mem_iUnion, S]
  rw [hS]; refine Set.countable_iUnion fun m ↦ ?_; classical
  let φ : S m → ((Fin p → Fin m) → Fin q → Fin m) × (Fin (p * q) → Fin m) × (Fin m → α) :=
    fun s ↦ (s.property.choose.rule, fun idx ↦ s.property.choose_spec.choose idx.val,
      s.property.choose_spec.choose_spec.choose)
  refine Function.Injective.countable (f := φ) fun s₁ s₂ heq ↦ ?_
  have h₁ := s₁.property.choose_spec.choose_spec.choose_spec
  have h₂ := s₂.property.choose_spec.choose_spec.choose_spec
  have hκ : s₁.property.choose = s₂.property.choose := BlockSubst.ext (congrArg Prod.fst heq)
  have hpref : List.infPrefix s₁.property.choose_spec.choose (p * q) =
      List.infPrefix s₂.property.choose_spec.choose (p * q) := by
    refine List.ext_getElem (by simp only [List.length_infPrefix]) fun i hi₁ _ ↦ ?_
    rw [List.length_infPrefix] at hi₁; simp only [List.getElem_infPrefix]
    exact congrFun (congrArg (Prod.fst ∘ Prod.snd) heq) ⟨i, hi₁⟩
  have hz := BlockSubst.IsFixedPoint.eq_of_lt_of_infPrefix_eq hpq (hκ ▸ h₁.1) h₂.1 hpref
  have hτ : s₁.property.choose_spec.choose_spec.choose =
      s₂.property.choose_spec.choose_spec.choose :=
    congrArg (Prod.snd ∘ Prod.snd) heq
  exact Subtype.ext (funext fun n ↦ by rw [h₁.2 n, h₂.2 n, hτ, hz])

/-- For `p < q`, there exists a binary sequence `y : ℕ → Bool` that is not a coding of a fixed point
of any `p`-`q`-block substitution. -/
theorem exists_not_isBlockSubstCoding_bool {p q : ℕ} (hpq : p < q) :
    ∃ y : ℕ → Bool, ¬ IsBlockSubstCoding p q y := by
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp
    (countable_setOf_isBlockSubstCoding (α := Bool) hpq)
  refine ⟨fun n ↦ !(f n n), fun hy ↦ ?_⟩
  obtain ⟨k, hk⟩ := hf hy; have hkk := congrFun hk k
  cases hval : f k k <;> simp [hval] at hkk
end BlockSubstCoding

/-! ### 6. Infinite-Word Symmetries and Limiting Factor Frequencies -/

section Symmetries
variable {α : Type u}
/-- A right-infinite word `x : ℕ → α` is reversal invariant if the reversal `w.reverse` of every
finite factor `w` of `x` also occurs as a factor of `x`. -/
def IsReversalInvariant (x : ℕ → α) : Prop :=
  ∀ w : List α, List.IsFactorOfInf w x → List.IsFactorOfInf w.reverse x

/-- Definitional unfolding of `IsReversalInvariant`. -/
theorem isReversalInvariant_def (x : ℕ → α) :
    IsReversalInvariant x =
      ∀ w : List α, List.IsFactorOfInf w x → List.IsFactorOfInf w.reverse x := by rfl

/-- Logical unfolding equivalence for `IsReversalInvariant`. -/
@[grind =] theorem isReversalInvariant_iff {x : ℕ → α} :
    IsReversalInvariant x ↔
      ∀ w : List α, List.IsFactorOfInf w x → List.IsFactorOfInf w.reverse x := by exact Iff.rfl

/-- `x` is reversal invariant iff every factor of `x` satisfies `List.IsReversibleFactorOfInf`. -/
theorem isReversalInvariant_iff_isReversibleFactorOfInf {x : ℕ → α} :
    IsReversalInvariant x ↔
      ∀ w : List α, List.IsFactorOfInf w x → List.IsReversibleFactorOfInf w x := by
  exact ⟨fun h w hw ↦ List.isReversibleFactorOfInf_iff.mpr ⟨hw, h w hw⟩,
    fun h w hw ↦ (List.isReversibleFactorOfInf_iff.mp (h w hw)).2⟩

/-- A right-infinite word `x : ℕ → α` is invariant under `f : α → α` if `w.map f` occurs in `x`
whenever `w` occurs in `x`. -/
def IsMapInvariant (f : α → α) (x : ℕ → α) : Prop :=
  ∀ w : List α, List.IsFactorOfInf w x → List.IsFactorOfInf (w.map f) x

/-- Definitional unfolding of `IsMapInvariant`. -/
theorem isMapInvariant_def (f : α → α) (x : ℕ → α) :
    IsMapInvariant f x =
      ∀ w : List α, List.IsFactorOfInf w x → List.IsFactorOfInf (w.map f) x := by rfl

/-- Logical unfolding equivalence for `IsMapInvariant`. -/
@[grind =] theorem isMapInvariant_iff {f : α → α} {x : ℕ → α} :
    IsMapInvariant f x ↔
      ∀ w : List α, List.IsFactorOfInf w x → List.IsFactorOfInf (w.map f) x := by exact Iff.rfl

/-- A binary sequence `x : ℕ → Bool` is mirror invariant (bitwise-complement invariant) if
`w.bitCompl` occurs in `x` whenever `w` occurs in `x`. -/
def IsBitComplInvariant (x : ℕ → Bool) : Prop :=
  ∀ w : List Bool, List.IsFactorOfInf w x → List.IsFactorOfInf w.bitCompl x

/-- Definitional unfolding of `IsBitComplInvariant`. -/
theorem isBitComplInvariant_def (x : ℕ → Bool) :
    IsBitComplInvariant x =
      ∀ w : List Bool, List.IsFactorOfInf w x → List.IsFactorOfInf w.bitCompl x := by rfl

/-- Logical unfolding equivalence for `IsBitComplInvariant`. -/
@[grind =] theorem isBitComplInvariant_iff {x : ℕ → Bool} :
    IsBitComplInvariant x ↔
      ∀ w : List Bool, List.IsFactorOfInf w x → List.IsFactorOfInf w.bitCompl x := by exact Iff.rfl

/-- Bitwise-complement invariance on `ℕ → Bool` is equivalent to `IsMapInvariant (!·)`. -/
theorem isBitComplInvariant_iff_isMapInvariant {x : ℕ → Bool} :
    IsBitComplInvariant x ↔ IsMapInvariant (!·) x := by
  simp only [isBitComplInvariant_iff, isMapInvariant_iff, List.bitCompl_def]
end Symmetries

section Frequencies
variable {α : Type u} [DecidableEq α]
/-- Predicate asserting that the finite factor `w : List α` has limiting factor frequency `μ : ℝ`
in `x : ℕ → α`, defined as convergence of `wordFrequency w (List.infPrefix x n)` to `μ`. -/
def HasWordFrequency (x : ℕ → α) (w : List α) (μ : ℝ) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ wordFrequency w (List.infPrefix x n)) Filter.atTop (nhds μ)

/-- Definitional unfolding of `HasWordFrequency`. -/
theorem hasWordFrequency_def (x : ℕ → α) (w : List α) (μ : ℝ) :
    HasWordFrequency x w μ =
      Filter.Tendsto (fun n : ℕ ↦ wordFrequency w (List.infPrefix x n)) Filter.atTop (nhds μ) := by
  rfl

/-- Logical unfolding equivalence for `HasWordFrequency`. -/
@[simp, grind =] theorem hasWordFrequency_iff {x : ℕ → α} {w : List α} {μ : ℝ} :
    HasWordFrequency x w μ ↔
      Filter.Tendsto (fun n : ℕ ↦ wordFrequency w (List.infPrefix x n)) Filter.atTop (nhds μ) := by
  exact Iff.rfl

/-- Uniqueness of limiting factor frequencies in `ℝ`. -/
theorem HasWordFrequency.unique {x : ℕ → α} {w : List α} {μ₁ μ₂ : ℝ}
    (h₁ : HasWordFrequency x w μ₁) (h₂ : HasWordFrequency x w μ₂) : μ₁ = μ₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Every limiting factor frequency is nonnegative (`0 ≤ μ`). -/
theorem HasWordFrequency.nonneg {x : ℕ → α} {w : List α} {μ : ℝ}
    (h : HasWordFrequency x w μ) : 0 ≤ μ :=
  ge_of_tendsto' h fun n ↦ wordFrequency_nonneg w (List.infPrefix x n)

/-- Every limiting factor frequency is at most `1` (`μ ≤ 1`). -/
theorem HasWordFrequency.le_one {x : ℕ → α} {w : List α} {μ : ℝ}
    (h : HasWordFrequency x w μ) : μ ≤ 1 :=
  le_of_tendsto' h fun n ↦ wordFrequency_le_one w (List.infPrefix x n)

/-- The empty word `[]` has limiting factor frequency `1` in every infinite word `x`. -/
theorem hasWordFrequency_nil (x : ℕ → α) : HasWordFrequency x [] 1 := by
  rw [hasWordFrequency_iff]
  refine (tendsto_const_nhds (x := (1 : ℝ))).congr'
    ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [wordFrequency_def, wordOccurrenceCount_nil, List.length_infPrefix, div_self hn0]

private lemma wordOccurrenceCount_infPrefix_eq_card (x : ℕ → α) (u : List α) (m : ℕ) :
    wordOccurrenceCount u (List.infPrefix x m) =
      ((Finset.range m).filter
        fun i ↦ i + u.length ≤ m ∧ List.infSlice x i u.length = u).card := by
  rw [wordOccurrenceCount_def, List.length_infPrefix]
  congr 1
  refine Finset.filter_congr fun i _ ↦ and_congr_right fun hfit ↦ ?_
  rw [List.infPrefix_drop, List.infSlice_take, Nat.min_eq_left (by omega)]

/-- Any finite word `w` that does not occur as a factor of `x` has limiting frequency `0` in `x`. -/
theorem hasWordFrequency_zero_of_not_isFactorOfInf {x : ℕ → α} {w : List α}
    (hw : ¬ List.IsFactorOfInf w x) : HasWordFrequency x w 0 := by
  rw [hasWordFrequency_iff]
  have hzero : ∀ n : ℕ, wordFrequency w (List.infPrefix x n) = 0 := fun n ↦ by
    have hocc : wordOccurrenceCount w (List.infPrefix x n) = 0 := by
      rw [wordOccurrenceCount_infPrefix_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun i _ h ↦ hw ⟨i, h.2⟩
    rw [wordFrequency_def, hocc, Nat.cast_zero, zero_div]
  simpa only [hzero] using tendsto_const_nhds

private lemma tendsto_sub_const_div_nat (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - c) / (n : ℝ)) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 - c / (n : ℝ)) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat c)
  rw [sub_zero] at h0
  refine h0.congr' ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only
  rw [sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]

/-- Equivalence between `HasWordFrequency x w μ` and convergence of the window-normalized ratio
`wordOccurrenceCount w (List.infPrefix x n) / (n + 1 - w.length)` as `n → ∞`. -/
theorem hasWordFrequency_iff_tendsto_window {x : ℕ → α} {w : List α} {μ : ℝ} :
    HasWordFrequency x w μ ↔
      Filter.Tendsto
        (fun n : ℕ ↦ (wordOccurrenceCount w (List.infPrefix x n) : ℝ) / (n + 1 - w.length : ℝ))
        Filter.atTop (nhds μ) := by
  have hratio : Filter.Tendsto (fun n : ℕ ↦ (n + 1 - w.length : ℝ) / (n : ℝ))
      Filter.atTop (nhds 1) :=
    (tendsto_sub_const_div_nat ((w.length : ℝ) - 1)).congr fun _ ↦ by ring
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (n + 1 - w.length : ℝ))
      Filter.atTop (nhds 1) := by
    have h1 := hratio.inv₀ one_ne_zero
    rw [inv_one] at h1
    exact h1.congr fun n ↦ inv_div (n + 1 - w.length : ℝ) (n : ℝ)
  rw [hasWordFrequency_iff]
  have heq : ∀ᶠ n : ℕ in Filter.atTop,
      (wordOccurrenceCount w (List.infPrefix x n) : ℝ) / (n + 1 - w.length : ℝ) *
        ((n + 1 - w.length : ℝ) / (n : ℝ)) = wordFrequency w (List.infPrefix x n) :=
    (Filter.eventually_ge_atTop (w.length + 1)).mono fun n hn ↦ by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlen : (w.length : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : w.length ≤ n)
      have hden : (n + 1 - w.length : ℝ) ≠ 0 := by linarith
      rw [wordFrequency_def, List.length_infPrefix]; field_simp [hn0, hden]
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa only [mul_one] using (h.mul hratio).congr' heq⟩
  have hmul := h.mul hinv; rw [mul_one] at hmul
  refine hmul.congr' ((Filter.eventually_ge_atTop (w.length + 1)).mono fun n hn ↦ ?_)
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlen : (w.length : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : w.length ≤ n)
  have hden : (n + 1 - w.length : ℝ) ≠ 0 := by linarith
  rw [wordFrequency_def, List.length_infPrefix]; field_simp [hn0, hden]

/-- In a uniformly recurrent one-sided word `x`, every factor `w` of `x` that admits a limiting
frequency `μ` satisfies `0 < μ`. -/
theorem HasWordFrequency.pos_of_isUniformlyRecurrentOneSided {x : ℕ → α} {w : List α} {μ : ℝ}
    (hμ : HasWordFrequency x w μ) (hx : IsUniformlyRecurrentOneSided x)
    (hw : List.IsFactorOfInf w x) : 0 < μ := by
  by_cases hnil : w = []
  · subst hnil; rw [hμ.unique (hasWordFrequency_nil x)]; exact zero_lt_one
  · have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hnil
    obtain ⟨R, hR⟩ := hx w (mem_oneSidedWordFactors_iff_isFactorOfInf.mpr hw)
    obtain ⟨i₀, _, hi₀R, _⟩ := hR 0
    have hR_pos : 0 < R := by omega
    have hblk : ∀ k : ℕ, 1 ≤ wordOccurrenceCount w (List.infSlice x (k * R) R) := fun k ↦ by
      obtain ⟨i, hlo, hhi, hslice⟩ := hR (k * R)
      rw [infSlice_eq_list_infSlice] at hslice
      rw [wordOccurrenceCount_def, List.length_infSlice]
      refine Finset.card_pos.mpr ⟨i - k * R, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩⟩
      rw [List.infSlice_drop, List.infSlice_take, Nat.min_eq_left (by omega),
        show k * R + (i - k * R) = i by omega, hslice]
    have hpref : ∀ m : ℕ, m ≤ wordOccurrenceCount w (List.infPrefix x (m * R)) := fun m ↦ by
      induction m with
      | zero => simp only [Nat.zero_le]
      | succ m ih =>
        rw [Nat.succ_mul, List.infPrefix_add]
        exact (Nat.add_le_add ih (hblk m)).trans (wordOccurrenceCount_append_ge _ _ _)
    have hsub := hμ.comp (Filter.tendsto_atTop_atTop_of_monotone
      (fun a b hab ↦ Nat.mul_le_mul_right R hab) fun B ↦ ⟨B, Nat.le_mul_of_pos_right B hR_pos⟩)
    have hle : (1 : ℝ) / (R : ℝ) ≤ μ :=
      ge_of_tendsto hsub ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ by
        dsimp only [Function.comp_apply]
        rw [wordFrequency_def, List.length_infPrefix, div_le_div_iff₀ (Nat.cast_pos.mpr hR_pos)
          (Nat.cast_pos.mpr (Nat.mul_pos (by omega) hR_pos)), one_mul, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hpref m)) (Nat.cast_nonneg R))
    exact lt_of_lt_of_le (by positivity) hle

/-- If `x` is uniformly recurrent, every factor of `x` admits a limiting frequency, and limiting
frequencies are invariant under word reversal, then `x` is reversal invariant. -/
theorem isReversalInvariant_of_isUniformlyRecurrentOneSided {x : ℕ → α}
    (hx : IsUniformlyRecurrentOneSided x)
    (hex : ∀ w : List α, List.IsFactorOfInf w x → ∃ μ : ℝ, HasWordFrequency x w μ)
    (hrev : ∀ (w : List α) (μ : ℝ), HasWordFrequency x w μ → HasWordFrequency x w.reverse μ) :
    IsReversalInvariant x := by
  rw [isReversalInvariant_iff]; intro w hw
  obtain ⟨μ, hμ⟩ := hex w hw; have hpos := hμ.pos_of_isUniformlyRecurrentOneSided hx hw
  by_contra hnot
  linarith [(hrev w μ hμ).unique (hasWordFrequency_zero_of_not_isFactorOfInf hnot)]
end Frequencies

section BinaryFrequencies
/-- For every nonempty binary word `w ≠ []` and every `n : ℕ`, each occurrence of `w` in
`List.infPrefix x n` extends uniquely to an occurrence of either `w ++ [false]` or `w ++ [true]` in
`List.infPrefix x (n + 1)`. -/
theorem wordOccurrenceCount_infPrefix_eq_add_bool_append (x : ℕ → Bool) {w : List Bool}
    (hw : w ≠ []) (n : ℕ) :
    wordOccurrenceCount w (List.infPrefix x n) =
      wordOccurrenceCount (w ++ [false]) (List.infPrefix x (n + 1)) +
        wordOccurrenceCount (w ++ [true]) (List.infPrefix x (n + 1)) := by
  have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw
  rw [wordOccurrenceCount_infPrefix_eq_card, wordOccurrenceCount_infPrefix_eq_card,
    wordOccurrenceCount_infPrefix_eq_card]
  let S₀ := (Finset.range (n + 1)).filter fun i ↦
    i + (w ++ [false]).length ≤ n + 1 ∧ List.infSlice x i (w ++ [false]).length = w ++ [false]
  let S₁ := (Finset.range (n + 1)).filter fun i ↦
    i + (w ++ [true]).length ≤ n + 1 ∧ List.infSlice x i (w ++ [true]).length = w ++ [true]
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun i hi₀ hi₁ ↦ by
    simp only [S₀, S₁, Finset.mem_filter, List.length_append, List.length_singleton] at hi₀ hi₁
    have hlast := List.append_inj_right' (hi₀.2.2.symm.trans hi₁.2.2) rfl
    simp only [List.cons.injEq, Bool.false_eq_true, and_true] at hlast
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext i
  simp only [S₀, S₁, Finset.mem_filter, Finset.mem_union, Finset.mem_range, List.length_append,
    List.length_singleton, List.infSlice_succ]
  refine ⟨fun ⟨_, _, hi_eq⟩ ↦ ?_, ?_⟩
  · cases x (i + w.length) with
    | false => exact Or.inl ⟨by omega, by omega, by rw [hi_eq]⟩
    | true => exact Or.inr ⟨by omega, by omega, by rw [hi_eq]⟩
  · rintro (⟨_, _, hi_eq⟩ | ⟨_, _, hi_eq⟩) <;>
      exact ⟨by omega, by omega,
        (List.append_inj hi_eq (by simp only [List.length_infSlice])).1⟩

/-- In any binary prefix `List.infPrefix x n`, the single-letter counts of `[false]` and `[true]`
sum to `n`. -/
theorem wordOccurrenceCount_singleton_false_add_true (x : ℕ → Bool) (n : ℕ) :
    wordOccurrenceCount [false] (List.infPrefix x n) +
      wordOccurrenceCount [true] (List.infPrefix x n) = n := by
  rw [wordOccurrenceCount_infPrefix_eq_card, wordOccurrenceCount_infPrefix_eq_card]
  let S₀ := (Finset.range n).filter fun i ↦
    i + ([false] : List Bool).length ≤ n ∧
      List.infSlice x i ([false] : List Bool).length = [false]
  let S₁ := (Finset.range n).filter fun i ↦
    i + ([true] : List Bool).length ≤ n ∧
      List.infSlice x i ([true] : List Bool).length = [true]
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun i hi₀ hi₁ ↦ by
    simp only [S₀, S₁, Finset.mem_filter, List.length_singleton, List.infSlice_one,
      List.cons.injEq, and_true] at hi₀ hi₁
    exact Bool.false_ne_true (hi₀.2.2.symm.trans hi₁.2.2)
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : S₀ ∪ S₁ = Finset.range n := by
    ext i
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      List.length_singleton, List.infSlice_one, List.cons.injEq, and_true]
    refine ⟨fun h ↦ by rcases h with ⟨hi, _, _⟩ | ⟨hi, _, _⟩ <;> exact hi, fun hi ↦ ?_⟩
    cases x i with
    | false => exact Or.inl ⟨hi, by omega, rfl⟩
    | true => exact Or.inr ⟨hi, by omega, rfl⟩
  rw [hunion, Finset.card_range]

/-- **Binary right-extension additivity of limiting factor frequencies**: for *every* binary word
`w : List Bool` (including `w = []`), if `w ++ [false]` has limiting frequency `μ₀` in `x` and
`w ++ [true]` has limiting frequency `μ₁` in `x`, then `w` has limiting frequency `μ₀ + μ₁` in `x`.
-/
theorem HasWordFrequency.bool_append_add {x : ℕ → Bool} {w : List Bool} {μ₀ μ₁ : ℝ}
    (h₀ : HasWordFrequency x (w ++ [false]) μ₀) (h₁ : HasWordFrequency x (w ++ [true]) μ₁) :
    HasWordFrequency x w (μ₀ + μ₁) := by
  by_cases hw : w = []
  · subst hw
    simp only [List.nil_append] at h₀ h₁
    have h1 : Filter.Tendsto
        (fun n : ℕ ↦ wordFrequency [false] (List.infPrefix x n) +
          wordFrequency [true] (List.infPrefix x n))
        Filter.atTop (nhds 1) := by
      refine (tendsto_const_nhds (x := (1 : ℝ))).congr'
        ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      dsimp only
      rw [wordFrequency_def, wordFrequency_def, List.length_infPrefix, ← add_div,
        ← Nat.cast_add, wordOccurrenceCount_singleton_false_add_true,
        div_self (Nat.cast_ne_zero.mpr (by omega))]
    rw [tendsto_nhds_unique (h₀.add h₁) h1]
    exact hasWordFrequency_nil x
  · rw [hasWordFrequency_iff] at h₀ h₁ ⊢
    have h₀' := (Filter.tendsto_add_atTop_iff_nat 1).mpr h₀
    have h₁' := (Filter.tendsto_add_atTop_iff_nat 1).mpr h₁
    have hscale : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds 1) :=
      (tendsto_sub_const_div_nat (-1)).congr fun _ ↦ by ring
    have hprod := hscale.mul (h₀'.add h₁')
    rw [one_mul] at hprod
    refine hprod.congr' ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    dsimp only
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [wordFrequency_def, wordFrequency_def, wordFrequency_def, List.length_infPrefix,
      List.length_infPrefix, wordOccurrenceCount_infPrefix_eq_add_bool_append x hw n,
      Nat.cast_add, ← add_div, Nat.cast_add, Nat.cast_one]
    field_simp [hn0, hn1]
end BinaryFrequencies

/-! ### 7. Finite-Word Periods and Infinite-Word Critical Exponent -/

section CriticalExponent
variable {α : Type u}
/-- A positive integer `p > 0` is a period of a finite word `v : List α` if `v[i] = v[i + p]` for
every `i` with `i + p < v.length`. -/
def HasWordPeriod (v : List α) (p : ℕ) : Prop :=
  0 < p ∧ ∀ i (hi : i + p < v.length), v[i]'(by omega) = v[i + p]'hi

/-- Definitional unfolding of `HasWordPeriod`. -/
theorem hasWordPeriod_def (v : List α) (p : ℕ) :
    HasWordPeriod v p =
      (0 < p ∧ ∀ i (hi : i + p < v.length), v[i]'(by omega) = v[i + p]'hi) := by rfl

/-- Logical unfolding equivalence for `HasWordPeriod`. -/
@[grind =] theorem hasWordPeriod_iff {v : List α} {p : ℕ} :
    HasWordPeriod v p ↔
      0 < p ∧ ∀ i (hi : i + p < v.length), v[i]'(by omega) = v[i + p]'hi := by exact Iff.rfl

private lemma getElem_replicate_flatten {u : List α} (hu : u ≠ []) (k m : ℕ)
    (hm : m < (List.replicate k u).flatten.length) :
    (List.replicate k u).flatten[m] =
      u[m % u.length]'(Nat.mod_lt m (List.length_pos_of_ne_nil hu)) := by
  induction k generalizing m with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil, List.length_nil, Nat.not_lt_zero] at hm
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons] at hm ⊢
    by_cases hlt : m < u.length
    · rw [List.getElem_append_left hlt]
      exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt hlt).symm)
    · have hge : u.length ≤ m := Nat.le_of_not_lt hlt
      have hsub : m - u.length < (List.replicate k u).flatten.length := by
        rw [List.length_append] at hm; omega
      rw [List.getElem_append_right hge, ih (m - u.length) hsub]
      congr 1; conv_rhs => rw [← Nat.sub_add_cancel hge, Nat.add_mod_right]

/-- For every nonempty word `u ≠ []` and every `k : ℕ`, `(List.replicate k u).flatten` has period
`u.length`. -/
theorem hasWordPeriod_replicate_flatten {u : List α} (hu : u ≠ []) (k : ℕ) :
    HasWordPeriod (List.replicate k u).flatten u.length := by
  refine ⟨List.length_pos_of_ne_nil hu, fun i hi ↦ ?_⟩
  rw [getElem_replicate_flatten hu k i (by omega),
    getElem_replicate_flatten hu k (i + u.length) hi]
  exact congrArg _ (Fin.ext (Nat.add_mod_right i u.length).symm)

/-- The critical exponent `E(x) ∈ ENNReal` (`[0, ∞]`) of a right-infinite word `x : ℕ → α`, defined
as the supremum of `v.length / p` over all nonempty factors `v` of `x` and periods `p` of `v`. -/
noncomputable def criticalExponent (x : ℕ → α) : ENNReal :=
  sSup { r : ENNReal | ∃ (v : List α) (p : ℕ),
    v ≠ [] ∧ List.IsFactorOfInf v x ∧ HasWordPeriod v p ∧ r = (v.length : ENNReal) / (p : ENNReal) }

/-- Definitional unfolding of `criticalExponent`. -/
theorem criticalExponent_def (x : ℕ → α) :
    criticalExponent x = sSup { r : ENNReal | ∃ (v : List α) (p : ℕ), v ≠ [] ∧
      List.IsFactorOfInf v x ∧ HasWordPeriod v p ∧ r = (v.length : ENNReal) / (p : ENNReal) } := by
  rfl

/-- Every nonempty factor `v` of `x` with period `p` gives a lower bound `v.length / p ≤ E(x)`. -/
theorem le_criticalExponent_of_isFactorOfInf_hasWordPeriod {x : ℕ → α} {v : List α} {p : ℕ}
    (hv : v ≠ []) (hfac : List.IsFactorOfInf v x) (hper : HasWordPeriod v p) :
    (v.length : ENNReal) / (p : ENNReal) ≤ criticalExponent x := by
  exact le_sSup ⟨v, p, hv, hfac, hper, rfl⟩

/-- If `(List.replicate k u).flatten` (`u ≠ []`) occurs in `x`, then `k ≤ criticalExponent x`. -/
theorem le_criticalExponent_of_replicate_flatten {x : ℕ → α} {u : List α} (hu : u ≠ []) {k : ℕ}
    (hfac : List.IsFactorOfInf (List.replicate k u).flatten x) :
    (k : ENNReal) ≤ criticalExponent x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, zero_le]
  · have hp : 0 < u.length := List.length_pos_of_ne_nil hu
    have hlen : (List.replicate k u).flatten.length = k * u.length := by
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    have hv : (List.replicate k u).flatten ≠ [] :=
      List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.mul_pos hk hp)
    have hbound := le_criticalExponent_of_isFactorOfInf_hasWordPeriod hv hfac
      (hasWordPeriod_replicate_flatten hu k)
    rw [hlen, Nat.cast_mul, ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr hp.ne')
      (ENNReal.natCast_ne_top u.length)] at hbound
    exact hbound

/-- If a nonempty `k`-power `w` (`PaperLib.List.IsWordPower k w`, `w ≠ []`) occurs as a factor of
`x`, then `k ≤ criticalExponent x`. -/
theorem le_criticalExponent_of_isWordPower {x : ℕ → α} {k : ℕ} {w : List α}
    (hw : w ≠ []) (hpow : PaperLib.List.IsWordPower k w) (hfac : List.IsFactorOfInf w x) :
    (k : ENNReal) ≤ criticalExponent x := by
  obtain ⟨u, rfl⟩ := PaperLib.List.isWordPower_iff.mp hpow
  exact le_criticalExponent_of_replicate_flatten
    (fun hnil ↦ hw (by simp only [hnil, List.flatten_replicate_nil])) hfac

/-- When `criticalExponent x = K` (`K : ℕ`) and `x` contains a nonempty `K`-power, `K` is the
greatest integer `k : ℕ` for which `x` contains a nonempty `k`-power. -/
theorem isGreatest_wordPower_of_criticalExponent_eq {x : ℕ → α} {K : ℕ}
    (hE : criticalExponent x = (K : ENNReal))
    (hK : ∃ w : List α, w ≠ [] ∧ PaperLib.List.IsWordPower K w ∧ List.IsFactorOfInf w x) :
    IsGreatest
      { k : ℕ | ∃ w : List α, w ≠ [] ∧ PaperLib.List.IsWordPower k w ∧ List.IsFactorOfInf w x }
      K :=
  ⟨hK, fun _ ⟨_, hw, hpow, hfac⟩ ↦ by
    have hle := le_criticalExponent_of_isWordPower hw hpow hfac; rwa [hE, Nat.cast_le] at hle⟩

/-- Every constant right-infinite word `fun _ ↦ a` has infinite critical exponent `⊤`. -/
theorem criticalExponent_const (a : α) : criticalExponent (fun _ : ℕ ↦ a) = ⊤ := by
  have hrep : ∀ m : ℕ, (List.replicate m [a]).flatten = List.replicate m a := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, List.singleton_append, ← List.replicate_succ]
  rw [eq_top_iff]; by_contra hlt_top
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (fun heq ↦ hlt_top (heq ▸ le_rfl))
  have hfac : List.IsFactorOfInf (List.replicate n [a]).flatten (fun _ : ℕ ↦ a) := by
    rw [hrep n]
    exact ⟨0, List.ext_getElem (by simp only [List.length_infSlice, List.length_replicate])
      fun _ _ _ ↦ by simp only [List.getElem_infSlice, List.getElem_replicate]⟩
  exact hn.not_ge (le_criticalExponent_of_replicate_flatten (List.cons_ne_nil a []) hfac)

/-- **Critical exponent of the Thue–Morse word**: `criticalExponent TauCeti.thueMorse = 2`. -/
theorem criticalExponent_thueMorse : criticalExponent TauCeti.thueMorse = 2 := by
  refine le_antisymm (by
    rw [criticalExponent_def]; refine sSup_le ?_
    rintro _ ⟨v, p, _, ⟨s, hs⟩, ⟨hp, hper⟩, rfl⟩
    have hv_le : v.length ≤ 2 * p := by
      by_contra hgt
      have hget : ∀ (k : ℕ) (hk : k < v.length), TauCeti.thueMorse (s + k) = v[k] := fun k hk ↦ by
        have h1 := congrArg (·[k]?) hs
        simp only [List.getElem?_infSlice, hk, ↓reduceIte, List.getElem?_eq_getElem hk,
          Option.some.injEq] at h1
        exact h1
      refine PaperLib.ThueMorse.not_thueMorse_overlap hp s fun j hj ↦ ?_
      rw [hget j (by omega), show s + p + j = s + (j + p) by omega, hget (j + p) (by omega)]
      exact hper j (by omega)
    rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hp.ne') (ENNReal.natCast_ne_top p)]
    exact_mod_cast hv_le)
    (le_criticalExponent_of_isWordPower (List.cons_ne_nil _ _)
      (PaperLib.List.isWordPower_iff.mpr ⟨[false], rfl⟩)
      PaperLib.ThueMorse.isFactorOfInf_zero_zero_thueMorse)
end CriticalExponent
end PaperLib.InfiniteWord
