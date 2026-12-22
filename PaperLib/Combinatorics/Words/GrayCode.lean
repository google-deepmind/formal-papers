/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Words.RunLength
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hamming Steps, Gray Codes, and the Binary Reflected Gray Code

This module unifies the word-level and vector-level theory of Hamming steps, linear and cyclic
Gray codes, and the binary reflected Gray code (`PaperLib.List.brgc` on `List Bool` and
`PaperLib.Coding.binaryReflectedGrayCode` on `Fin (2 ^ n) → (Fin n → ZMod 2)`), together with the
canonical coordinate-wise bridge identifying the two constructions and cyclic triangle-inequality
Hamming distance bounds for arbitrary binary Gray codes. All results are proved under standard
Lean axioms.

## Main definitions

* `PaperLib.List.IsHammingStep`, `PaperLib.List.IsGrayCode`, `PaperLib.List.IsCyclicGrayCode`:
  single-coordinate Hamming transitions on `List α`, duplicate-free Hamming-step chains, and
  cyclic Hamming-step chains, with decidability instances when `[DecidableEq α]`.
* `PaperLib.List.brgc`:
  the recursive $n$-bit binary reflected Gray code on `List Bool`.
* `PaperLib.Coding.IsGrayCode`, `PaperLib.Coding.binaryReflectedGrayCode`:
  indexed `n`-bit cyclic Gray codes `Fin (2 ^ n) → (Fin n → ZMod 2)` and the recursive binary
  reflected Gray code in `ZMod 2` coordinates.
* `PaperLib.Coding.boolEquivZModTwo`:
  the canonical equivalence `Bool ≃ ZMod 2` (`false ↔ 0`, `true ↔ 1`).

## Main results

* `PaperLib.List.isHammingStep_iff_fin`, `PaperLib.List.isHammingStep_iff_exists_split`,
  `PaperLib.List.IsHammingStep.bitCompl`, `PaperLib.List.IsHammingStep.neg_one_pow_bitSum_add`:
  structural, splitting, complement, and parity-flip laws for Hamming steps.
* `PaperLib.List.IsGrayCode.reverse`, `PaperLib.List.IsGrayCode.map_of_injective`,
  `PaperLib.List.IsGrayCode.append`, `PaperLib.List.IsGrayCode.flatten`,
  `PaperLib.List.IsGrayCode.flatMap`, `PaperLib.List.IsGrayCode.infix`,
  `PaperLib.List.IsCyclicGrayCode.reverse`, `PaperLib.List.IsCyclicGrayCode.map_of_injective`:
  closure operations and subfactor inheritance for linear and cyclic Gray codes.
* `PaperLib.List.brgc_perm_wordsOfLength`, `PaperLib.List.brgc_head?`,
  `PaperLib.List.brgc_getLast?`, `PaperLib.List.brgc_isGrayCode`,
  `PaperLib.List.brgc_isCyclicGrayCode`, `PaperLib.List.brgc_eq_blocks`:
  completeness over `wordsOfLength Bool n`, endpoints, cyclicity for `n ≥ 1`, and prefix-block
  decomposition of `PaperLib.List.brgc`.
* `PaperLib.Coding.binaryReflectedGrayCode_zero_eq_zero`,
  `PaperLib.Coding.binaryReflectedGrayCode_last`,
  `PaperLib.Coding.binaryReflectedGrayCode_last_eq_single`,
  `PaperLib.Coding.binaryReflectedGrayCode_bijective`,
  `PaperLib.Coding.isGrayCode_binaryReflectedGrayCode`, `PaperLib.Coding.exists_isGrayCode`:
  boundary formulas, bijectivity for all `n`, and Gray-code verification for `n ≥ 1`.
* `PaperLib.Coding.brgc_getElem_eq_binaryReflectedGrayCode`,
  `PaperLib.Coding.binaryReflectedGrayCode_eq_brgc_getElem`:
  exact bridge identifying `PaperLib.Coding.binaryReflectedGrayCode n i` with the `i`-th entry
  of `PaperLib.List.brgc n` under `boolEquivZModTwo`.
* `PaperLib.Coding.IsGrayCode.hammingDist_le_mod_sub`,
  `PaperLib.Coding.IsGrayCode.hammingDist_le_cyclic`,
  `PaperLib.Coding.IsGrayCode.hammingDist_le_of_le`:
  cyclic Hamming distance upper bounds for arbitrary `n`-bit Gray codes.
* `PaperLib.List.brgc_three_isCyclicGrayCode`, `PaperLib.List.not_isCyclicGrayCode_brgc_zero`,
  `PaperLib.Coding.isGrayCode_binaryReflectedGrayCode_three`, `PaperLib.Coding.not_isGrayCode_zero`,
  `PaperLib.Coding.not_isGrayCode_stdTwo`:
  positive (`n = 3`) and negative (`n = 0` cyclicity obstruction, `n = 2` non-Gray bijection)
  witnesses.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library, Vol. 16, North-Holland, 1977, ISBN 0-444-85193-3,
  doi:10.1016/s0924-6509(08)x7030-8.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed.,
  Springer-Verlag, 1999, ISBN 978-0-387-98585-5, doi:10.1007/978-1-4757-6568-7.
* C. D. Savage, *A Survey of Combinatorial Gray Codes*, SIAM Review, Vol. 39, No. 4 (1997),
  pp. 605–629, doi:10.1137/s0036144595295272.
* J. R. Bitner, G. Ehrlich, and E. M. Reingold, *Efficient generation of the binary reflected gray
  code and its applications*, Commun. ACM 19 (1976), 517–521, doi:10.1145/360336.360343.
* M. C. Er, *On Generating the N-ary Reflected Gray Codes*, IEEE Trans. Comput. C-33 (1984),
  739–741, doi:10.1109/tc.1984.5009360.
* L. Goddyn and P. Gvozdjak, *Binary Gray Codes with Long Bit Runs*, Electron. J. Combin. 10
  (2003), Research Paper 27, doi:10.37236/1720.
* G. Navarro, *Compact Data Structures*, Cambridge University Press, 2016,
  doi:10.1017/cbo9781316588284.
* J. H. van Lint and R. M. Wilson, *A Course in Combinatorics*, Cambridge University Press, 2001,
  doi:10.1017/cbo9780511987045.
* Kira Adaricheva, Heather Smith Blake, Chassidy Bozeman, Nancy E. Clarke, Ruth Haas, et al.,
  *Hamilton Paths in Dominating Graphs of Trees and Cycles*, arXiv:2112.04448 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.List

open _root_.List

section HammingStep

variable {α : Type*}

/-- Two words `u v : List α` differ by a single Hamming step if they have the same length and
agree at every index except for a single position `i < u.length`. -/
@[expose] def IsHammingStep (u v : List α) : Prop :=
  u.length = v.length ∧ ∃ i : ℕ, i < u.length ∧ u[i]? ≠ v[i]? ∧ ∀ j : ℕ, j ≠ i → u[j]? = v[j]?

lemma isHammingStep_def (u v : List α) :
    IsHammingStep u v =
      (u.length = v.length ∧
        ∃ i : ℕ, i < u.length ∧ u[i]? ≠ v[i]? ∧ ∀ j : ℕ, j ≠ i → u[j]? = v[j]?) :=
  rfl

/-- Logical characterization of `PaperLib.List.IsHammingStep`. -/
@[grind =] lemma isHammingStep_iff {u v : List α} :
    IsHammingStep u v ↔
      u.length = v.length ∧
        ∃ i : ℕ, i < u.length ∧ u[i]? ≠ v[i]? ∧ ∀ j : ℕ, j ≠ i → u[j]? = v[j]? :=
  Iff.rfl

/-- Words related by a Hamming step have equal length. -/
lemma IsHammingStep.length_eq {u v : List α} (h : IsHammingStep u v) : u.length = v.length :=
  h.1

/-- Symmetry of `PaperLib.List.IsHammingStep`. -/
lemma IsHammingStep.symm {u v : List α} (h : IsHammingStep u v) : IsHammingStep v u := by
  rcases h with ⟨hlen, i, hi, hne, heq⟩
  exact ⟨hlen.symm, i, hlen ▸ hi, hne.symm, fun j hj ↦ (heq j hj).symm⟩

/-- Symmetry equivalence for `PaperLib.List.IsHammingStep`. -/
lemma isHammingStep_comm {u v : List α} : IsHammingStep u v ↔ IsHammingStep v u :=
  ⟨IsHammingStep.symm, IsHammingStep.symm⟩

/-- Irreflexivity of `PaperLib.List.IsHammingStep`. -/
lemma IsHammingStep.irrefl (u : List α) : ¬ IsHammingStep u u := by
  rintro ⟨_, _, _, hne, _⟩
  exact hne rfl

/-- Words related by a Hamming step are distinct. -/
lemma IsHammingStep.ne {u v : List α} (h : IsHammingStep u v) : u ≠ v := by
  rintro rfl
  exact IsHammingStep.irrefl u h

/-- Bounded-index characterization of `PaperLib.List.IsHammingStep` using `Fin u.length`. -/
lemma isHammingStep_iff_fin {u v : List α} :
    IsHammingStep u v ↔
      if hlen : u.length = v.length then
        ∃ i : Fin u.length,
          u[i.val] ≠ v[i.val]'(hlen ▸ i.isLt) ∧
          ∀ j : Fin u.length, j ≠ i → u[j.val] = v[j.val]'(hlen ▸ j.isLt)
      else False := by
  constructor
  · rintro ⟨hlen, i, hi, hne, heq⟩
    simp only [hlen, ↓reduceDIte]
    refine ⟨⟨i, hi⟩, ?_, fun j hj ↦ ?_⟩
    · intro hval
      apply hne
      rw [getElem?_eq_getElem hi, getElem?_eq_getElem (hlen ▸ hi), hval]
    · have hjne : j.val ≠ i := fun h ↦ hj (Fin.ext h)
      have hopt := heq j.val hjne
      rw [getElem?_eq_getElem j.isLt, getElem?_eq_getElem (hlen ▸ j.isLt)] at hopt
      exact Option.some.inj hopt
  · intro h
    by_cases hlen : u.length = v.length
    · simp only [hlen, ↓reduceDIte] at h
      rcases h with ⟨i, hne, heq⟩
      refine ⟨hlen, i.val, i.isLt, ?_, fun j hj ↦ ?_⟩
      · rw [getElem?_eq_getElem i.isLt, getElem?_eq_getElem (hlen ▸ i.isLt)]
        intro hsome
        exact hne (Option.some.inj hsome)
      · by_cases hjl : j < u.length
        · have hjne : (⟨j, hjl⟩ : Fin u.length) ≠ i := fun hfin ↦
            hj (congrArg Fin.val hfin)
          rw [getElem?_eq_getElem hjl, getElem?_eq_getElem (hlen ▸ hjl)]
          exact congrArg some (heq ⟨j, hjl⟩ hjne)
        · rw [getElem?_eq_none (Nat.le_of_not_lt hjl),
            getElem?_eq_none (hlen ▸ Nat.le_of_not_lt hjl)]
    · simp only [hlen, ↓reduceDIte] at h

/-- Decidability of `PaperLib.List.IsHammingStep` over an alphabet with decidable equality. -/
instance instDecidableIsHammingStep [DecidableEq α] (u v : List α) :
    Decidable (IsHammingStep u v) :=
  decidable_of_iff _ isHammingStep_iff_fin.symm

/-- Splitting characterization of `PaperLib.List.IsHammingStep`: words differ by a step iff
`u = p ++ a :: s` and `v = p ++ b :: s` for some prefix `p`, suffix `s`, and distinct letters
`a ≠ b`. -/
lemma isHammingStep_iff_exists_split {u v : List α} :
    IsHammingStep u v ↔
      ∃ (p s : List α) (a b : α), a ≠ b ∧ u = p ++ a :: s ∧ v = p ++ b :: s := by
  constructor
  · rintro ⟨hlen, i, hi, hne, heq⟩
    let p := u.take i
    let s := u.drop (i + 1)
    let a := u[i]
    let b := v[i]'(hlen ▸ hi)
    have hplen : p.length = i := length_take_of_le hi.le
    have hu_eq : u = p ++ a :: s := by
      simp only [p, a, s]
      conv_lhs => rw [← take_append_drop i u, drop_eq_getElem_cons hi]
    have hne_ab : a ≠ b := by
      intro hab
      apply hne
      rw [getElem?_eq_getElem hi, getElem?_eq_getElem (hlen ▸ hi)]
      exact congrArg some hab
    have hv_eq : v = p ++ b :: s := by
      refine ext_getElem ?_ fun k hk₁ hk₂ ↦ ?_
      · have hslen : s.length = u.length - (i + 1) := length_drop
        simp only [length_append, length_cons, hplen, hslen]; omega
      · by_cases hki : k < i
        · have hopt := heq k hki.ne
          rw [getElem?_eq_getElem (hlen ▸ hk₁), getElem?_eq_getElem hk₁] at hopt
          have h1 : v[k] = u[k] := (Option.some.inj hopt).symm
          have h2 : (p ++ b :: s)[k] = u[k] := by
            rw [getElem_append_left (by rw [hplen]; exact hki)]
            exact getElem_take
          exact h1.trans h2.symm
        · by_cases heqi : k = i
          · subst heqi
            have hk_ge : p.length ≤ k := by rw [hplen]
            have h0 : k - p.length = 0 := by omega
            have h2 : (p ++ b :: s)[k] = b := by
              rw [getElem_append_right hk_ge]
              simp only [h0, getElem_cons_zero]
            exact h2.symm
          · have hgt : i < k := by omega
            have hopt := heq k hgt.ne'
            rw [getElem?_eq_getElem (hlen ▸ hk₁), getElem?_eq_getElem hk₁] at hopt
            have h1 : v[k] = u[k] := (Option.some.inj hopt).symm
            have hk_ge : p.length ≤ k := by rw [hplen]; omega
            have hsub : k - p.length = (k - (i + 1)) + 1 := by rw [hplen]; omega
            have h2 : (p ++ b :: s)[k] = u[k] := by
              rw [getElem_append_right hk_ge]
              simp only [hsub, getElem_cons_succ, s, getElem_drop]
              congr 1; omega
            exact h1.trans h2.symm
    exact ⟨p, s, a, b, hne_ab, hu_eq, hv_eq⟩
  · rintro ⟨p, s, a, b, hne, rfl, rfl⟩
    refine ⟨by simp only [length_append, length_cons], p.length,
      by simp only [length_append, length_cons]; omega, ?_, fun j hj ↦ ?_⟩
    · simp only [getElem?_append_right le_rfl, Nat.sub_self, getElem?_cons_zero, ne_eq,
        Option.some.injEq]
      exact hne
    · by_cases hjl : j < p.length
      · simp only [getElem?_append_left hjl]
      · have hgt : p.length < j := by omega
        have hj1 : j - p.length = (j - (p.length + 1)) + 1 := by omega
        simp only [getElem?_append_right (Nat.le_of_not_lt hjl), hj1, getElem?_cons_succ]

/-- Prepending the same letter preserves `PaperLib.List.IsHammingStep`. -/
lemma IsHammingStep.cons_same {u v : List α} (h : IsHammingStep u v) (a : α) :
    IsHammingStep (a :: u) (a :: v) := by
  rcases isHammingStep_iff_exists_split.mp h with ⟨p, s, x, y, hxy, rfl, rfl⟩
  exact isHammingStep_iff_exists_split.mpr ⟨a :: p, s, x, y, hxy, rfl, rfl⟩

/-- Words differing only in their head letter form a Hamming step. -/
lemma IsHammingStep.cons_diff {a b : α} (hab : a ≠ b) (u : List α) :
    IsHammingStep (a :: u) (b :: u) :=
  isHammingStep_iff_exists_split.mpr ⟨[], u, a, b, hab, rfl, rfl⟩

/-- Characterization of `PaperLib.List.IsHammingStep` on cons cells. -/
lemma isHammingStep_cons_cons {a b : α} {u v : List α} :
    IsHammingStep (a :: u) (b :: v) ↔ (a = b ∧ IsHammingStep u v) ∨ (a ≠ b ∧ u = v) := by
  constructor
  · intro h
    rcases isHammingStep_iff_exists_split.mp h with ⟨p, s, x, y, hxy, hu, hv⟩
    cases p with
    | nil =>
      simp only [nil_append, cons.injEq] at hu hv
      exact Or.inr ⟨hu.1.symm ▸ hv.1.symm ▸ hxy, hu.2.trans hv.2.symm⟩
    | cons c p' =>
      simp only [cons_append, cons.injEq] at hu hv
      exact Or.inl ⟨hu.1.trans hv.1.symm,
        isHammingStep_iff_exists_split.mpr ⟨p', s, x, y, hxy, hu.2, hv.2⟩⟩
  · rintro (⟨rfl, h⟩ | ⟨hab, rfl⟩)
    · exact h.cons_same a
    · exact IsHammingStep.cons_diff hab u

lemma not_isHammingStep_nil_left (v : List α) : ¬ IsHammingStep [] v := by
  rintro ⟨_, i, hi, _⟩
  exact Nat.not_lt_zero i hi

lemma not_isHammingStep_nil_right (u : List α) : ¬ IsHammingStep u [] :=
  fun h ↦ not_isHammingStep_nil_left u h.symm

lemma isHammingStep_singleton {a b : α} : IsHammingStep [a] [b] ↔ a ≠ b := by
  rw [isHammingStep_cons_cons]
  simp [isHammingStep_iff]

/-- Left concatenation preserves `PaperLib.List.IsHammingStep`. -/
lemma IsHammingStep.append_left {u v : List α} (h : IsHammingStep u v) (w : List α) :
    IsHammingStep (w ++ u) (w ++ v) := by
  rcases isHammingStep_iff_exists_split.mp h with ⟨p, s, a, b, hab, rfl, rfl⟩
  exact isHammingStep_iff_exists_split.mpr
    ⟨w ++ p, s, a, b, hab, (append_assoc w p _).symm, (append_assoc w p _).symm⟩

/-- Right concatenation preserves `PaperLib.List.IsHammingStep`. -/
lemma IsHammingStep.append_right {u v : List α} (h : IsHammingStep u v) (w : List α) :
    IsHammingStep (u ++ w) (v ++ w) := by
  rcases isHammingStep_iff_exists_split.mp h with ⟨p, s, a, b, hab, rfl, rfl⟩
  exact isHammingStep_iff_exists_split.mpr
    ⟨p, s ++ w, a, b, hab, by simp only [append_assoc, cons_append],
      by simp only [append_assoc, cons_append]⟩

/-- An injective letterwise map preserves `PaperLib.List.IsHammingStep`. -/
lemma IsHammingStep.map_of_injective {β : Type*} {f : α → β} (hf : Function.Injective f)
    {u v : List α} (h : IsHammingStep u v) :
    IsHammingStep (u.map f) (v.map f) := by
  rcases isHammingStep_iff_exists_split.mp h with ⟨p, s, a, b, hab, rfl, rfl⟩
  exact isHammingStep_iff_exists_split.mpr
    ⟨p.map f, s.map f, f a, f b, hf.ne hab,
      by simp only [map_append, map_cons], by simp only [map_append, map_cons]⟩

/-- Bitwise complementation preserves `PaperLib.List.IsHammingStep`. -/
lemma IsHammingStep.bitCompl {u v : List Bool} (h : IsHammingStep u v) :
    IsHammingStep (bitCompl u) (bitCompl v) := by
  rw [bitCompl_def, bitCompl_def]
  exact h.map_of_injective (Function.Involutive.injective Bool.not_not)

/-- Bitwise complementation preserves and reflects `PaperLib.List.IsHammingStep`. -/
lemma isHammingStep_bitCompl {u v : List Bool} :
    IsHammingStep (bitCompl u) (bitCompl v) ↔ IsHammingStep u v :=
  ⟨fun h ↦ by simpa only [bitCompl_bitCompl] using h.bitCompl, IsHammingStep.bitCompl⟩

/-- Binary words differing by a Hamming step have opposite `true`-count parities. -/
lemma IsHammingStep.neg_one_pow_bitSum_add {u v : List Bool} (h : IsHammingStep u v) :
    (-1 : ℤ) ^ u.bitSum + (-1 : ℤ) ^ v.bitSum = 0 := by
  rcases isHammingStep_iff_exists_split.mp h with ⟨p, s, a, b, hab, rfl, rfl⟩
  cases a <;> cases b
  · exact absurd rfl hab
  · simp only [bitSum_append, bitSum_cons_false, bitSum_cons_true]
    rw [show p.bitSum + (s.bitSum + 1) = (p.bitSum + s.bitSum) + 1 by omega, pow_succ]
    ring
  · simp only [bitSum_append, bitSum_cons_true, bitSum_cons_false]
    rw [show p.bitSum + (s.bitSum + 1) = (p.bitSum + s.bitSum) + 1 by omega, pow_succ]
    ring
  · exact absurd rfl hab

end HammingStep

section GrayCode

variable {α : Type*}

/-- A list `L : List (List α)` is a Gray code if it has no duplicates and every pair of adjacent
words differs by a single Hamming step. -/
@[expose] def IsGrayCode (L : List (List α)) : Prop :=
  L.Nodup ∧ L.IsChain IsHammingStep

lemma isGrayCode_def (L : List (List α)) :
    IsGrayCode L = (L.Nodup ∧ L.IsChain IsHammingStep) :=
  rfl

/-- Logical characterization of `PaperLib.List.IsGrayCode`. -/
@[grind =] lemma isGrayCode_iff {L : List (List α)} :
    IsGrayCode L ↔ L.Nodup ∧ L.IsChain IsHammingStep :=
  Iff.rfl

lemma isGrayCode_nil : IsGrayCode ([] : List (List α)) := ⟨nodup_nil, IsChain.nil⟩

lemma isGrayCode_singleton (w : List α) : IsGrayCode [w] :=
  ⟨nodup_singleton w, _root_.List.IsChain.singleton w⟩

lemma IsGrayCode.nodup {L : List (List α)} (h : IsGrayCode L) : L.Nodup := h.1

lemma IsGrayCode.isChain {L : List (List α)} (h : IsGrayCode L) : L.IsChain IsHammingStep := h.2

/-- Decidability of `PaperLib.List.IsGrayCode` when `[DecidableEq α]`. -/
instance instDecidableIsGrayCode [DecidableEq α] (L : List (List α)) :
    Decidable (IsGrayCode L) :=
  decidable_of_iff _ isGrayCode_iff.symm

/-- Reversing a Gray code yields a Gray code. -/
lemma IsGrayCode.reverse {L : List (List α)} (h : IsGrayCode L) : IsGrayCode L.reverse := by
  refine ⟨nodup_reverse.mpr h.nodup, isChain_reverse.mpr ?_⟩
  exact h.isChain.imp fun _ _ hstep ↦ hstep.symm

lemma isGrayCode_reverse {L : List (List α)} : IsGrayCode L.reverse ↔ IsGrayCode L :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using h.reverse, IsGrayCode.reverse⟩

/-- Mapping an injective, Hamming-step-preserving word transformation over a Gray code produces a
Gray code. -/
lemma IsGrayCode.map_of_injective {β : Type*} {f : List α → List β} (hf : Function.Injective f)
    (hstep : ∀ u v : List α, IsHammingStep u v → IsHammingStep (f u) (f v))
    {L : List (List α)} (h : IsGrayCode L) :
    IsGrayCode (L.map f) :=
  ⟨h.nodup.map hf, isChain_map_of_isChain f (fun _ _ hr ↦ hstep _ _ hr) h.isChain⟩

/-- Prepending a fixed letter to every word in a Gray code preserves `PaperLib.List.IsGrayCode`. -/
lemma IsGrayCode.map_cons (a : α) {L : List (List α)} (h : IsGrayCode L) :
    IsGrayCode (L.map (a :: ·)) :=
  h.map_of_injective (cons_injective (a := a)) fun _ _ hstep ↦ hstep.cons_same a

/-- Prepending a fixed word to every word in a Gray code preserves `PaperLib.List.IsGrayCode`. -/
lemma IsGrayCode.map_append_left (w : List α) {L : List (List α)} (h : IsGrayCode L) :
    IsGrayCode (L.map (w ++ ·)) :=
  h.map_of_injective (append_right_injective w) fun _ _ hstep ↦ hstep.append_left w

/-- Bitwise complementation preserves `PaperLib.List.IsGrayCode` for binary Gray codes. -/
lemma IsGrayCode.map_bitCompl {L : List (List Bool)} (h : IsGrayCode L) :
    IsGrayCode (L.map bitCompl) :=
  h.map_of_injective bitCompl_involutive.injective fun _ _ hstep ↦ hstep.bitCompl

/-- Concatenating two disjoint Gray codes whose boundary words differ by a Hamming step yields a
Gray code. -/
lemma IsGrayCode.append {L₁ L₂ : List (List α)} (h₁ : IsGrayCode L₁) (h₂ : IsGrayCode L₂)
    (hdisj : L₁.Disjoint L₂)
    (hlink : ∀ a ∈ L₁.getLast?, ∀ b ∈ L₂.head?, IsHammingStep a b) :
    IsGrayCode (L₁ ++ L₂) :=
  ⟨nodup_append.mpr ⟨h₁.nodup, h₂.nodup, fun _ ha _ hb heq ↦ hdisj ha (heq ▸ hb)⟩,
    h₁.isChain.append h₂.isChain hlink⟩

/-- Flattening a list of nonempty, pairwise-disjoint Gray codes whose adjacent block boundaries
differ by a Hamming step yields a Gray code. -/
lemma IsGrayCode.flatten {B : List (List (List α))} (hne : [] ∉ B)
    (hgray : ∀ b ∈ B, IsGrayCode b)
    (hdisj : B.Pairwise _root_.List.Disjoint)
    (hlink : B.IsChain (fun b₁ b₂ ↦ ∀ x ∈ b₁.getLast?, ∀ y ∈ b₂.head?, IsHammingStep x y)) :
    IsGrayCode B.flatten :=
  ⟨nodup_flatten.mpr ⟨fun b hb ↦ (hgray b hb).nodup, hdisj⟩,
    (isChain_flatten hne).mpr ⟨fun b hb ↦ (hgray b hb).isChain, hlink⟩⟩

/-- Block concatenation (`List.flatMap`) of nonempty, pairwise-disjoint Gray-code blocks linked by
Hamming steps yields a Gray code. -/
lemma IsGrayCode.flatMap {β : Type*} {L : List β} {f : β → List (List α)}
    (hne : ∀ b ∈ L, f b ≠ [])
    (hgray : ∀ b ∈ L, IsGrayCode (f b))
    (hdisj : L.Pairwise (fun b₁ b₂ ↦ (f b₁).Disjoint (f b₂)))
    (hlink : L.IsChain (fun b₁ b₂ ↦ ∀ x ∈ (f b₁).getLast?, ∀ y ∈ (f b₂).head?, IsHammingStep x y)) :
    IsGrayCode (L.flatMap f) := by
  change IsGrayCode (L.map f).flatten
  refine IsGrayCode.flatten ?_ ?_ (pairwise_map.mpr hdisj)
    (isChain_map_of_isChain f (fun _ _ h ↦ h) hlink)
  · intro hmem
    rcases mem_map.mp hmem with ⟨b, hb, hfb⟩
    exact hne b hb hfb
  · intro b hb
    rcases mem_map.mp hb with ⟨x, hx, rfl⟩
    exact hgray x hx

lemma IsGrayCode.infix {L₁ L₂ : List (List α)} (h : IsGrayCode L₂) (hinf : L₁ <:+: L₂) :
    IsGrayCode L₁ :=
  ⟨h.nodup.sublist hinf.sublist, h.isChain.infix hinf⟩

lemma IsGrayCode.prefix {L₁ L₂ : List (List α)} (h : IsGrayCode L₂) (hpref : L₁ <+: L₂) :
    IsGrayCode L₁ :=
  h.infix hpref.isInfix

lemma IsGrayCode.suffix {L₁ L₂ : List (List α)} (h : IsGrayCode L₂) (hsuff : L₁ <:+ L₂) :
    IsGrayCode L₁ :=
  h.infix hsuff.isInfix

lemma IsGrayCode.take {L : List (List α)} (h : IsGrayCode L) (n : ℕ) :
    IsGrayCode (L.take n) :=
  h.prefix (take_prefix n L)

lemma IsGrayCode.drop {L : List (List α)} (h : IsGrayCode L) (n : ℕ) :
    IsGrayCode (L.drop n) :=
  h.suffix (drop_suffix n L)

lemma IsGrayCode.tail {L : List (List α)} (h : IsGrayCode L) : IsGrayCode L.tail :=
  h.suffix (tail_suffix L)

/-- A list `L : List (List α)` is a cyclic Gray code if it is a Gray code and its first and last
words (when `L` is nonempty) differ by a single Hamming step. -/
@[expose] def IsCyclicGrayCode (L : List (List α)) : Prop :=
  IsGrayCode L ∧ ∀ a ∈ L.head?, ∀ b ∈ L.getLast?, IsHammingStep a b

lemma isCyclicGrayCode_def (L : List (List α)) :
    IsCyclicGrayCode L =
      (IsGrayCode L ∧ ∀ a ∈ L.head?, ∀ b ∈ L.getLast?, IsHammingStep a b) :=
  rfl

/-- Logical characterization of `PaperLib.List.IsCyclicGrayCode`. -/
@[grind =] lemma isCyclicGrayCode_iff {L : List (List α)} :
    IsCyclicGrayCode L ↔ IsGrayCode L ∧ ∀ a ∈ L.head?, ∀ b ∈ L.getLast?, IsHammingStep a b :=
  Iff.rfl

lemma IsCyclicGrayCode.isGrayCode {L : List (List α)} (h : IsCyclicGrayCode L) : IsGrayCode L :=
  h.1

lemma IsCyclicGrayCode.head_getLast {L : List (List α)} (h : IsCyclicGrayCode L)
    {a b : List α} (ha : a ∈ L.head?) (hb : b ∈ L.getLast?) :
    IsHammingStep a b :=
  h.2 a ha b hb

/-- Decidability of `PaperLib.List.IsCyclicGrayCode` when `[DecidableEq α]`. -/
instance instDecidableIsCyclicGrayCode [DecidableEq α] (L : List (List α)) :
    Decidable (IsCyclicGrayCode L) :=
  decidable_of_iff _ isCyclicGrayCode_iff.symm

/-- Reversing a cyclic Gray code yields a cyclic Gray code. -/
lemma IsCyclicGrayCode.reverse {L : List (List α)} (h : IsCyclicGrayCode L) :
    IsCyclicGrayCode L.reverse := by
  refine ⟨h.isGrayCode.reverse, fun a ha b hb ↦ ?_⟩
  rw [head?_reverse] at ha
  rw [getLast?_reverse] at hb
  exact (h.head_getLast hb ha).symm

lemma isCyclicGrayCode_reverse {L : List (List α)} :
    IsCyclicGrayCode L.reverse ↔ IsCyclicGrayCode L :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using h.reverse, IsCyclicGrayCode.reverse⟩

/-- Mapping an injective, Hamming-step-preserving word transformation over a cyclic Gray code
preserves `PaperLib.List.IsCyclicGrayCode`. -/
lemma IsCyclicGrayCode.map_of_injective {β : Type*} {f : List α → List β}
    (hf : Function.Injective f)
    (hstep : ∀ u v : List α, IsHammingStep u v → IsHammingStep (f u) (f v))
    {L : List (List α)} (h : IsCyclicGrayCode L) :
    IsCyclicGrayCode (L.map f) := by
  refine ⟨h.isGrayCode.map_of_injective hf hstep, fun a ha b hb ↦ ?_⟩
  rw [head?_map] at ha
  rw [getLast?_map] at hb
  rcases Option.mem_map.mp ha with ⟨a', ha', rfl⟩
  rcases Option.mem_map.mp hb with ⟨b', hb', rfl⟩
  exact hstep a' b' (h.head_getLast ha' hb')

/-- Prepending a fixed letter preserves `PaperLib.List.IsCyclicGrayCode`. -/
lemma IsCyclicGrayCode.map_cons (a : α) {L : List (List α)} (h : IsCyclicGrayCode L) :
    IsCyclicGrayCode (L.map (a :: ·)) :=
  h.map_of_injective (cons_injective (a := a)) fun _ _ hstep ↦ hstep.cons_same a

/-- Prepending a fixed word preserves `PaperLib.List.IsCyclicGrayCode`. -/
lemma IsCyclicGrayCode.map_append_left (w : List α) {L : List (List α)}
    (h : IsCyclicGrayCode L) :
    IsCyclicGrayCode (L.map (w ++ ·)) :=
  h.map_of_injective (append_right_injective w) fun _ _ hstep ↦ hstep.append_left w

/-- Bitwise complementation preserves `PaperLib.List.IsCyclicGrayCode`. -/
lemma IsCyclicGrayCode.map_bitCompl {L : List (List Bool)} (h : IsCyclicGrayCode L) :
    IsCyclicGrayCode (L.map bitCompl) :=
  h.map_of_injective bitCompl_involutive.injective fun _ _ hstep ↦ hstep.bitCompl

end GrayCode

section BRGC

/-- The $n$-bit binary reflected Gray code `brgc n : List (List Bool)`, defined recursively by
`brgc 0 = [[]]` and `brgc (n + 1) = (brgc n).map (false :: ·) ++ (brgc n).reverse.map (true :: ·)`.
-/
@[expose] def brgc : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (brgc n).map (false :: ·) ++ (brgc n).reverse.map (true :: ·)

lemma brgc_def (n : ℕ) :
    brgc n = match n with
      | 0 => [[]]
      | m + 1 => (brgc m).map (false :: ·) ++ (brgc m).reverse.map (true :: ·) := by
  cases n <;> rfl

@[simp, grind =] lemma brgc_zero : brgc 0 = [[]] := rfl

@[simp, grind =] lemma brgc_succ (n : ℕ) :
    brgc (n + 1) = (brgc n).map (false :: ·) ++ (brgc n).reverse.map (true :: ·) :=
  rfl

/-- Every binary reflected Gray code list `brgc n` is nonempty. -/
lemma brgc_ne_nil (n : ℕ) : brgc n ≠ [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [brgc_succ]
    exact append_ne_nil_of_left_ne_nil (mt map_eq_nil_iff.mp ih) _

/-- The length of `brgc n` is `2 ^ n`. -/
@[simp, grind =] lemma length_brgc (n : ℕ) : (brgc n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [brgc_succ, length_append, length_map, length_reverse, ih, pow_succ]
    omega

/-- Every word in `brgc n` has length `n`. -/
lemma length_mem_brgc {n : ℕ} {ω : List Bool} (h : ω ∈ brgc n) : ω.length = n := by
  induction n generalizing ω with
  | zero =>
    rw [brgc_zero, mem_singleton] at h
    subst h
    rfl
  | succ n ih =>
    rw [brgc_succ, mem_append] at h
    rcases h with h | h
    · rcases mem_map.mp h with ⟨u, hu, rfl⟩
      simp only [length_cons, ih hu]
    · rcases mem_map.mp h with ⟨u, hu, rfl⟩
      rw [mem_reverse] at hu
      simp only [length_cons, ih hu]

/-- The binary reflected Gray code `brgc n` contains no duplicate words. -/
lemma brgc_nodup (n : ℕ) : (brgc n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [brgc_succ]
    refine nodup_append.mpr ⟨ih.map cons_injective, (nodup_reverse.mpr ih).map cons_injective, ?_⟩
    intro a ha b hb heq
    rcases mem_map.mp ha with ⟨u, _, rfl⟩
    rcases mem_map.mp hb with ⟨v, _, rfl⟩
    cases heq

/-- Membership characterization for `PaperLib.List.brgc`: `ω ∈ brgc n` iff `ω.length = n`. -/
@[simp, grind =] lemma mem_brgc_iff {n : ℕ} {ω : List Bool} : ω ∈ brgc n ↔ ω.length = n := by
  refine ⟨length_mem_brgc, fun hlen ↦ ?_⟩
  induction n generalizing ω with
  | zero =>
    rw [length_eq_zero_iff.mp hlen, brgc_zero]
    exact mem_singleton_self []
  | succ n ih =>
    cases ω with
    | nil => simp at hlen
    | cons b u =>
      have hu : u.length = n := by simpa only [length_cons, Nat.add_right_cancel_iff] using hlen
      rw [brgc_succ, mem_append]
      cases b with
      | false => exact Or.inl (mem_map.mpr ⟨u, ih hu, rfl⟩)
      | true => exact Or.inr (mem_map.mpr ⟨u, mem_reverse.mpr (ih hu), rfl⟩)

/-- The binary reflected Gray code `brgc n` is a permutation of `(wordsOfLength Bool n).toList`. -/
theorem brgc_perm_wordsOfLength (n : ℕ) :
    (brgc n).Perm (wordsOfLength Bool n).toList := by
  rw [perm_ext_iff_of_nodup (brgc_nodup n) (Finset.nodup_toList _)]
  intro ω
  simp only [mem_brgc_iff, Finset.mem_toList, mem_wordsOfLength]

/-- The first word of `brgc n` is `replicate n false`. -/
lemma brgc_head? (n : ℕ) : (brgc n).head? = some (replicate n false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [brgc_succ, head?_append, head?_map, ih]
    rfl

/-- For `1 ≤ n`, the last word of `brgc n` is `true :: replicate (n - 1) false`. -/
lemma brgc_getLast? {n : ℕ} (hn : 1 ≤ n) :
    (brgc n).getLast? = some (true :: replicate (n - 1) false) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [brgc_succ, getLast?_append_of_ne_nil _ (by simp [brgc_ne_nil m]),
    getLast?_map, getLast?_reverse, brgc_head?]
  simp

/-- For every `n : ℕ`, `brgc n` is a Gray code. -/
theorem brgc_isGrayCode (n : ℕ) : IsGrayCode (brgc n) := by
  induction n with
  | zero =>
    rw [brgc_zero]
    exact isGrayCode_singleton []
  | succ n ih =>
    rw [brgc_succ]
    refine IsGrayCode.append (ih.map_cons false) (ih.reverse.map_cons true) ?_ ?_
    · intro ω h₁ h₂
      rcases mem_map.mp h₁ with ⟨u, _, rfl⟩
      rcases mem_map.mp h₂ with ⟨v, _, h⟩
      cases h
    · intro a ha b hb
      rw [getLast?_map, getLast?_eq_some_getLast (brgc_ne_nil n)] at ha
      rw [head?_map, head?_reverse, getLast?_eq_some_getLast (brgc_ne_nil n)] at hb
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at ha hb
      subst ha; subst hb
      exact IsHammingStep.cons_diff Bool.false_ne_true _

/-- For every `n ≥ 1`, `brgc n` is a cyclic Gray code. -/
theorem brgc_isCyclicGrayCode (n : ℕ) (hn : 1 ≤ n) : IsCyclicGrayCode (brgc n) := by
  refine ⟨brgc_isGrayCode n, fun a ha b hb ↦ ?_⟩
  rw [brgc_head?] at ha
  rw [brgc_getLast? hn] at hb
  simp only [Option.mem_def, Option.some.injEq] at ha hb
  subst ha; subst hb
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  simp only [replicate_succ]
  exact IsHammingStep.cons_diff Bool.false_ne_true _

/-- Prefix-block decomposition of `brgc n` at prefix width `p ≤ n`: `brgc n` splits into the
all-`false` prefix block `(brgc (n - p)).map (replicate p false ++ ·)` followed by the reversed
blocks `(brgc (n - j - 1)).reverse.map (replicate j false ++ [true] ++ ·)` for `j = p - 1, ..., 0`.
-/
theorem brgc_eq_blocks (p n : ℕ) (hp : p ≤ n) :
    brgc n =
      (brgc (n - p)).map (replicate p false ++ ·) ++
        (range p).reverse.flatMap
          (fun j ↦ (brgc (n - j - 1)).reverse.map (replicate j false ++ [true] ++ ·)) := by
  induction p with
  | zero =>
    simp only [Nat.sub_zero, replicate_zero, nil_append, map_id', range_zero, reverse_nil,
      flatMap_nil, append_nil]
  | succ p ih =>
    have ihp := ih (Nat.le_of_succ_le hp)
    have hnp : n - p = (n - (p + 1)) + 1 := by omega
    rw [ihp, hnp, brgc_succ, map_append, map_map, map_map, range_succ, reverse_append,
      reverse_cons, reverse_nil, nil_append, singleton_append, flatMap_cons, append_assoc]
    congr 1
    · refine map_congr_left fun u _ ↦ ?_
      simp only [Function.comp_apply, replicate_succ', append_assoc, singleton_append]
    · congr 1
      have hidx : n - (p + 1) = n - p - 1 := by omega
      rw [hidx]
      refine map_congr_left fun u _ ↦ ?_
      simp only [Function.comp_apply, append_assoc, singleton_append]

end BRGC

section Witnesses

/-- Concrete cyclic Gray-code witness: `brgc 3` is a cyclic Gray code. -/
lemma brgc_three_isCyclicGrayCode : IsCyclicGrayCode (brgc 3) :=
  brgc_isCyclicGrayCode 3 (by omega)

/-- Sharpness witness for `brgc_isCyclicGrayCode`: `brgc 0 = [[]]` is a linear Gray code but not
a cyclic Gray code. -/
lemma not_isCyclicGrayCode_brgc_zero : ¬ IsCyclicGrayCode (brgc 0) := by
  intro h
  have hstep := h.head_getLast (a := []) (b := []) rfl rfl
  exact IsHammingStep.irrefl [] hstep

/-- Positive `IsHammingStep` witness on binary words of length 3. -/
private lemma isHammingStep_witness : IsHammingStep [false, true, false] [false, false, false] := by
  decide

/-- Negative `IsHammingStep` witness: words differing at two indices do not form a Hamming step. -/
private lemma not_isHammingStep_witness :
    ¬ IsHammingStep [false, false, true] [true, true, true] := by
  decide

end Witnesses

end PaperLib.List

namespace PaperLib.Coding

/-! ### Gray code predicate -/

section IsGrayCode

/-- An `n`-bit Gray code is a bijection `L : Fin (2 ^ n) → (Fin n → ZMod 2)` such that every
cyclic pair of consecutive codewords `L i` and `L ((i + 1) % 2 ^ n)` has Hamming distance `1`. -/
@[expose] def IsGrayCode {n : ℕ} (L : Fin (2 ^ n) → (Fin n → ZMod 2)) : Prop :=
  Function.Bijective L ∧
    ∀ i : Fin (2 ^ n),
      hammingDist (L i)
        (L ⟨(i.val + 1) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) = 1

/-- Definitional expansion of `PaperLib.Coding.IsGrayCode`. -/
theorem isGrayCode_def {n : ℕ} (L : Fin (2 ^ n) → (Fin n → ZMod 2)) :
    IsGrayCode L =
      (Function.Bijective L ∧
        ∀ i : Fin (2 ^ n),
          hammingDist (L i)
            (L ⟨(i.val + 1) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) = 1) := by
  rfl

/-- Equivalence characterization of `PaperLib.Coding.IsGrayCode`. -/
theorem isGrayCode_iff {n : ℕ} {L : Fin (2 ^ n) → (Fin n → ZMod 2)} :
    IsGrayCode L ↔
      Function.Bijective L ∧
        ∀ i : Fin (2 ^ n),
          hammingDist (L i)
            (L ⟨(i.val + 1) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) = 1 := by
  rfl

/-- Every Gray code is a bijection `Fin (2 ^ n) → (Fin n → ZMod 2)`. -/
theorem IsGrayCode.bijective {n : ℕ} {L : Fin (2 ^ n) → (Fin n → ZMod 2)}
    (hL : IsGrayCode L) : Function.Bijective L :=
  hL.1

/-- Every cyclic pair of consecutive codewords in a Gray code has Hamming distance `1`. -/
theorem IsGrayCode.hammingDist_succ_mod {n : ℕ} {L : Fin (2 ^ n) → (Fin n → ZMod 2)}
    (hL : IsGrayCode L) (i : Fin (2 ^ n)) :
    hammingDist (L i)
      (L ⟨(i.val + 1) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) = 1 :=
  hL.2 i

/-- Non-wrapping adjacent codewords `L ⟨i, _⟩` and `L ⟨i + 1, _⟩` in a Gray code have Hamming
distance `1`. -/
theorem IsGrayCode.hammingDist_succ {n : ℕ} {L : Fin (2 ^ n) → (Fin n → ZMod 2)}
    (hL : IsGrayCode L) {i : ℕ} (hi : i + 1 < 2 ^ n) :
    hammingDist (L ⟨i, Nat.lt_of_succ_lt hi⟩) (L ⟨i + 1, hi⟩) = 1 := by
  have hmod : (⟨(i + 1) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ : Fin (2 ^ n)) =
      ⟨i + 1, hi⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hi)
  simpa [hmod] using hL.hammingDist_succ_mod ⟨i, Nat.lt_of_succ_lt hi⟩

end IsGrayCode

/-! ### Binary reflected Gray code -/

section BinaryReflectedGrayCode

private lemma reflect_lt {n i : ℕ} (hi : 2 ^ n ≤ i) : 2 ^ (n + 1) - 1 - i < 2 ^ n := by
  have hlt : 2 ^ (n + 1) - 1 - 2 ^ n < 2 ^ n := by
    rw [Nat.pow_succ, Nat.mul_two, Nat.sub_right_comm, Nat.add_sub_cancel]
    exact Nat.sub_lt (pow_pos (a := 2) (by decide) n) Nat.one_pos
  exact Nat.lt_of_le_of_lt (Nat.sub_le_sub_left hi _) hlt

/-- The binary reflected Gray code `L_n : Fin (2 ^ n) → (Fin n → ZMod 2)`, defined recursively by
sending the unique index at `n = 0` to `Fin.elim0` and, at `n + 1`, prepending `0` to
`binaryReflectedGrayCode n` on the first half `i < 2 ^ n` and `1` to the reversed list on the
second half `2 ^ n ≤ i < 2 ^ (n + 1)`. -/
@[expose] def binaryReflectedGrayCode : (n : ℕ) → Fin (2 ^ n) → (Fin n → ZMod 2)
  | 0 => fun _ ↦ Fin.elim0
  | n + 1 => fun i ↦
      if h : i.val < 2 ^ n then
        Fin.cons 0 (binaryReflectedGrayCode n ⟨i.val, h⟩)
      else
        Fin.cons 1 (binaryReflectedGrayCode n
          ⟨2 ^ (n + 1) - 1 - i.val, Nat.lt_of_le_of_lt (Nat.sub_le_sub_left (Nat.not_lt.mp h) _) (by
            rw [Nat.pow_succ, Nat.mul_two, Nat.sub_right_comm, Nat.add_sub_cancel]
            exact Nat.sub_lt (pow_pos (a := 2) (by decide) n) Nat.one_pos)⟩)

/-- Base case of `PaperLib.Coding.binaryReflectedGrayCode` at length `0`. -/
theorem binaryReflectedGrayCode_zero :
    binaryReflectedGrayCode 0 = fun _ ↦ Fin.elim0 := by
  rfl

/-- Evaluation of `PaperLib.Coding.binaryReflectedGrayCode 0` at any index. -/
theorem binaryReflectedGrayCode_zero_apply (i : Fin (2 ^ 0)) :
    binaryReflectedGrayCode 0 i = Fin.elim0 := by
  rfl

/-- First half of `PaperLib.Coding.binaryReflectedGrayCode (n + 1)`: indices `i.1 < 2 ^ n` prepend
`0` to `binaryReflectedGrayCode n`. -/
theorem binaryReflectedGrayCode_succ_lt {n : ℕ} {i : Fin (2 ^ (n + 1))} (hi : i.val < 2 ^ n) :
    binaryReflectedGrayCode (n + 1) i =
      Fin.cons 0 (binaryReflectedGrayCode n ⟨i.val, hi⟩) := by
  rw [binaryReflectedGrayCode]
  exact dite_eq_left hi

/-- Second half of `PaperLib.Coding.binaryReflectedGrayCode (n + 1)`: indices `2 ^ n ≤ i.1` prepend
`1` to the reflected codeword of `binaryReflectedGrayCode n`. -/
theorem binaryReflectedGrayCode_succ_ge {n : ℕ} {i : Fin (2 ^ (n + 1))} (hi : 2 ^ n ≤ i.val) :
    binaryReflectedGrayCode (n + 1) i =
      Fin.cons 1 (binaryReflectedGrayCode n
        ⟨2 ^ (n + 1) - 1 - i.val, Nat.lt_of_le_of_lt (Nat.sub_le_sub_left hi _) (by
          rw [Nat.pow_succ, Nat.mul_two, Nat.sub_right_comm, Nat.add_sub_cancel]
          exact Nat.sub_lt (pow_pos (a := 2) (by decide) n) Nat.one_pos)⟩) := by
  rw [binaryReflectedGrayCode]
  exact dite_eq_right (Nat.not_lt.mpr hi)

/-- The initial codeword (`i = 0`) of `PaperLib.Coding.binaryReflectedGrayCode n` is the zero
vector. -/
@[simp]
theorem binaryReflectedGrayCode_zero_eq_zero (n : ℕ) :
    binaryReflectedGrayCode n 0 = 0 := by
  induction n with
  | zero =>
    ext j
    exact j.elim0
  | succ n ih =>
    rw [binaryReflectedGrayCode_succ_lt (pow_pos (a := 2) (by decide) n)]
    change (Fin.cons (0 : ZMod 2) (binaryReflectedGrayCode n 0) : Fin (n + 1) → ZMod 2) = 0
    rw [ih]
    ext j
    cases j using Fin.cases <;> simp

/-- The last codeword (`i = 2 ^ (n + 1) - 1`) of `PaperLib.Coding.binaryReflectedGrayCode (n + 1)`
is `Fin.cons 1 0`. -/
theorem binaryReflectedGrayCode_last (n : ℕ) :
    binaryReflectedGrayCode (n + 1)
        ⟨2 ^ (n + 1) - 1, Nat.sub_lt (pow_pos (a := 2) (by decide) (n + 1)) Nat.one_pos⟩ =
      Fin.cons 1 0 := by
  have hge : 2 ^ n ≤ 2 ^ (n + 1) - 1 := by
    have hpos : 1 ≤ 2 ^ n := pow_pos (a := 2) (by decide) n
    rw [Nat.pow_succ]
    omega
  rw [binaryReflectedGrayCode_succ_ge hge]
  have hidx : (⟨2 ^ (n + 1) - 1 - (2 ^ (n + 1) - 1), reflect_lt hge⟩ : Fin (2 ^ n)) = 0 := by
    ext
    simp
  rw [hidx, binaryReflectedGrayCode_zero_eq_zero]

/-- For `1 ≤ n`, the last codeword (`i = 2 ^ n - 1`) of
`PaperLib.Coding.binaryReflectedGrayCode n` is the first standard basis vector
`Pi.single ⟨0, hn⟩ 1`. -/
theorem binaryReflectedGrayCode_last_eq_single {n : ℕ} (hn : 1 ≤ n) :
    binaryReflectedGrayCode n
        ⟨2 ^ n - 1, Nat.sub_lt (pow_pos (a := 2) (by decide) n) Nat.one_pos⟩ =
      Pi.single ⟨0, hn⟩ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [binaryReflectedGrayCode_last m]
  ext j
  cases j using Fin.cases <;> simp

private lemma hammingDist_cons {n : ℕ} {α : Type*} [DecidableEq α]
    (a b : α) (u v : Fin n → α) :
    hammingDist (Fin.cons a u : Fin (n + 1) → α) (Fin.cons b v : Fin (n + 1) → α) =
      (if a ≠ b then 1 else 0) + hammingDist u v := by
  simp only [hammingDist, Finset.card_filter, Fin.sum_univ_succ]
  rfl

/-- For every `n : ℕ`, `PaperLib.Coding.binaryReflectedGrayCode n` is a bijection from
`Fin (2 ^ n)` onto `Fin n → ZMod 2`. -/
theorem binaryReflectedGrayCode_bijective (n : ℕ) :
    Function.Bijective (binaryReflectedGrayCode n) := by
  induction n with
  | zero =>
    refine ⟨fun a b _ ↦ Fin.ext (by omega), fun _ ↦ ⟨0, funext fun j ↦ j.elim0⟩⟩
  | succ n ih =>
    constructor
    · -- Step 1: Injectivity splits on whether indices lie in the lower or upper half.
      intro i j hij
      by_cases hi : i.val < 2 ^ n <;> by_cases hj : j.val < 2 ^ n
      · rw [binaryReflectedGrayCode_succ_lt hi, binaryReflectedGrayCode_succ_lt hj,
          Fin.cons_inj] at hij
        exact Fin.ext (Fin.mk.inj (ih.1 hij.2))
      · rw [binaryReflectedGrayCode_succ_lt hi,
          binaryReflectedGrayCode_succ_ge (Nat.not_lt.mp hj)] at hij
        exact absurd (by simpa [Fin.cons_zero] using congrFun hij 0 : (0 : ZMod 2) = 1) (by decide)
      · rw [binaryReflectedGrayCode_succ_ge (Nat.not_lt.mp hi),
          binaryReflectedGrayCode_succ_lt hj] at hij
        exact absurd (by simpa [Fin.cons_zero] using congrFun hij 0 : (1 : ZMod 2) = 0) (by decide)
      · rw [binaryReflectedGrayCode_succ_ge (Nat.not_lt.mp hi),
          binaryReflectedGrayCode_succ_ge (Nat.not_lt.mp hj), Fin.cons_inj] at hij
        have hidx := congrArg Fin.val (ih.1 hij.2)
        ext
        simp only at hidx
        omega
    · -- Step 2: Surjectivity chooses the lower or reflected upper preimage by `y 0`.
      intro y
      have h01 : y 0 = 0 ∨ y 0 = 1 := by
        generalize y 0 = b
        revert b
        decide
      obtain ⟨k, hk⟩ := ih.2 (Fin.tail y)
      have hpow : 2 ^ n ≤ 2 ^ (n + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
      rcases h01 with hy0 | hy0
      · refine ⟨⟨k.val, k.isLt.trans_le hpow⟩, ?_⟩
        rw [binaryReflectedGrayCode_succ_lt k.isLt]
        change Fin.cons 0 (binaryReflectedGrayCode n k) = y
        rw [hk, ← hy0, Fin.cons_self_tail]
      · have hge : 2 ^ n ≤ 2 ^ (n + 1) - 1 - k.val := by
          rw [Nat.pow_succ]
          omega
        have hlt : 2 ^ (n + 1) - 1 - k.val < 2 ^ (n + 1) := by
          rw [Nat.pow_succ]
          omega
        refine ⟨⟨2 ^ (n + 1) - 1 - k.val, hlt⟩, ?_⟩
        rw [binaryReflectedGrayCode_succ_ge hge]
        have hidx : (⟨2 ^ (n + 1) - 1 - (2 ^ (n + 1) - 1 - k.val), reflect_lt hge⟩ :
            Fin (2 ^ n)) = k := by
          ext
          simp only
          omega
        rw [hidx, hk, ← hy0, Fin.cons_self_tail]

private lemma mod_succ_fin_eq {M i : ℕ} (hi : i < M) :
    (⟨i % M, Nat.mod_lt i (Nat.zero_lt_of_lt hi)⟩ : Fin M) = ⟨i, hi⟩ :=
  Fin.ext (Nat.mod_eq_of_lt hi)

private lemma hammingDist_binaryReflectedGrayCode_succ_mod (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    hammingDist (binaryReflectedGrayCode (n + 1) i)
      (binaryReflectedGrayCode (n + 1)
        ⟨(i.val + 1) % 2 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) = 1 := by
  induction n with
  | zero =>
    fin_cases i
    · rw [mod_succ_fin_eq (by decide : 0 + 1 < 2 ^ (0 + 1)),
        binaryReflectedGrayCode_succ_lt (by decide),
        binaryReflectedGrayCode_succ_ge (by decide), hammingDist_cons]
      simp
    · have hwrap : (⟨(1 + 1) % 2 ^ (0 + 1),
          Nat.mod_lt _ (pow_pos (a := 2) (by decide) 1)⟩ : Fin (2 ^ 1)) = 0 := by
        ext; decide
      rw [hwrap, binaryReflectedGrayCode_succ_ge (by decide),
        binaryReflectedGrayCode_succ_lt (by decide), hammingDist_cons]
      simp
  | succ m ih =>
    have hpow2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := Nat.pow_succ'
    by_cases h1 : i.val + 1 < 2 ^ (m + 1)
    · -- Step 1: Both `i` and `i + 1` lie in the lower half.
      have hi1 : i.val < 2 ^ (m + 1) := by omega
      rw [mod_succ_fin_eq (by omega : i.val + 1 < 2 ^ (m + 2)),
        binaryReflectedGrayCode_succ_lt hi1,
        binaryReflectedGrayCode_succ_lt (i := ⟨i.val + 1, by omega⟩) h1, hammingDist_cons]
      have hih := ih ⟨i.val, hi1⟩
      rw [mod_succ_fin_eq h1] at hih
      simp [hih]
    · by_cases h2 : i.val + 1 = 2 ^ (m + 1)
      · -- Step 2: Midpoint transition from `2 ^ (m + 1) - 1` to `2 ^ (m + 1)`.
        have hi1 : i.val < 2 ^ (m + 1) := by omega
        have hlt2 : 2 ^ (m + 1) < 2 ^ (m + 2) := by omega
        have hmod : (⟨(i.val + 1) % 2 ^ (m + 2),
            Nat.mod_lt _ (pow_pos (a := 2) (by decide) (m + 2))⟩ : Fin (2 ^ (m + 2))) =
            ⟨2 ^ (m + 1), hlt2⟩ := by
          ext; simp [h2, Nat.mod_eq_of_lt hlt2]
        rw [hmod, binaryReflectedGrayCode_succ_lt hi1,
          binaryReflectedGrayCode_succ_ge (i := ⟨2 ^ (m + 1), hlt2⟩) le_rfl, hammingDist_cons]
        have hidx : (⟨2 ^ (m + 2) - 1 - 2 ^ (m + 1), reflect_lt le_rfl⟩ :
            Fin (2 ^ (m + 1))) = ⟨i.val, hi1⟩ := by
          ext; simp only; omega
        rw [hidx, hammingDist_self]
        simp
      · have hge : 2 ^ (m + 1) ≤ i.val := by omega
        by_cases h3 : i.val + 1 < 2 ^ (m + 2)
        · -- Step 3: Both `i` and `i + 1` lie in the reflected upper half.
          rw [mod_succ_fin_eq h3, binaryReflectedGrayCode_succ_ge hge,
            binaryReflectedGrayCode_succ_ge (i :=
                ⟨i.val + 1, h3⟩) (by omega : 2 ^ (m + 1) ≤ i.val + 1),
            hammingDist_cons]
          let k : Fin (2 ^ (m + 1)) :=
            ⟨2 ^ (m + 2) - 1 - (i.val + 1), reflect_lt (by omega : 2 ^ (m + 1) ≤ i.val + 1)⟩
          have hk_succ : k.val + 1 < 2 ^ (m + 1) := by simp [k]; omega
          have hidx1 : (⟨2 ^ (m + 2) - 1 - i.val, reflect_lt hge⟩ : Fin (2 ^ (m + 1))) =
              ⟨k.val + 1, hk_succ⟩ := by
            ext; simp [k]; omega
          rw [hidx1]
          change (if (1 : ZMod 2) ≠ 1 then 1 else 0) +
              hammingDist (binaryReflectedGrayCode (m + 1) ⟨k.val + 1, hk_succ⟩)
                (binaryReflectedGrayCode (m + 1) k) = 1
          rw [hammingDist_comm]
          have hih := ih k
          rw [mod_succ_fin_eq hk_succ] at hih
          simp [hih]
        · -- Step 4: Wrap-around transition from `2 ^ (m + 2) - 1` to `0`.
          have hlast : i.val + 1 = 2 ^ (m + 2) := by omega
          have hmod : (⟨(i.val + 1) % 2 ^ (m + 2),
              Nat.mod_lt _ (pow_pos (a := 2) (by decide) (m + 2))⟩ : Fin (2 ^ (m + 2))) =
              ⟨0, pow_pos (a := 2) (by decide) (m + 2)⟩ := by
            ext; simp [hlast]
          rw [hmod, binaryReflectedGrayCode_succ_ge hge,
            binaryReflectedGrayCode_succ_lt (i := ⟨0, pow_pos (a := 2) (by decide) (m + 2)⟩)
              (pow_pos (a := 2) (by decide) (m + 1)),
            hammingDist_cons]
          have hidx : (⟨2 ^ (m + 2) - 1 - i.val, reflect_lt hge⟩ : Fin (2 ^ (m + 1))) =
              ⟨0, pow_pos (a := 2) (by decide) (m + 1)⟩ := by
            ext; simp only; omega
          rw [hidx, hammingDist_self]
          simp

/-- For every `n ≥ 1`, `PaperLib.Coding.binaryReflectedGrayCode n` is an `n`-bit Gray code. -/
theorem isGrayCode_binaryReflectedGrayCode {n : ℕ} (hn : 1 ≤ n) :
    IsGrayCode (binaryReflectedGrayCode n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact isGrayCode_iff.mpr
    ⟨binaryReflectedGrayCode_bijective (m + 1), hammingDist_binaryReflectedGrayCode_succ_mod m⟩

/-- For every `n ≥ 1`, an `n`-bit binary Gray code exists. -/
theorem exists_isGrayCode {n : ℕ} (hn : 1 ≤ n) :
    ∃ L : Fin (2 ^ n) → (Fin n → ZMod 2), IsGrayCode L :=
  ⟨binaryReflectedGrayCode n, isGrayCode_binaryReflectedGrayCode hn⟩

end BinaryReflectedGrayCode

/-! ### Bridge between word-level `PaperLib.List.brgc` and `binaryReflectedGrayCode` -/

section Bridge

/-- Canonical equivalence identifying `Bool` with `ZMod 2` (`false ↔ 0`, `true ↔ 1`). -/
@[expose] def boolEquivZModTwo : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> rfl
  right_inv z := by fin_cases z <;> rfl

/-- Forward evaluation of `PaperLib.Coding.boolEquivZModTwo`. -/
@[simp, grind =]
theorem boolEquivZModTwo_false : boolEquivZModTwo false = 0 := rfl

/-- Forward evaluation of `PaperLib.Coding.boolEquivZModTwo` on `true`. -/
@[simp, grind =]
theorem boolEquivZModTwo_true : boolEquivZModTwo true = 1 := rfl

/-- Coordinatewise bridge identifying the `i`-th binary word of `PaperLib.List.brgc n` (mapped
through `boolEquivZModTwo`) with `PaperLib.Coding.binaryReflectedGrayCode n i`. -/
theorem brgc_getElem_eq_binaryReflectedGrayCode (n : ℕ) (i : Fin (2 ^ n)) (j : Fin n) :
    boolEquivZModTwo
        (((PaperLib.List.brgc n)[i.val]'(by rw [PaperLib.List.length_brgc]; exact
            i.isLt))[j.val]'(by
          rw [PaperLib.List.length_mem_brgc
            (_root_.List.getElem_mem (by rw [PaperLib.List.length_brgc]; exact i.isLt))]
          exact j.isLt)) =
      binaryReflectedGrayCode n i j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    have hbrgc_len : (PaperLib.List.brgc n).length = 2 ^ n := PaperLib.List.length_brgc n
    have hsucc : PaperLib.List.brgc (n + 1) =
        (PaperLib.List.brgc n).map (false :: ·) ++
          (PaperLib.List.brgc n).reverse.map (true :: ·) := PaperLib.List.brgc_succ n
    have hlen_left : ((PaperLib.List.brgc n).map (false :: ·)).length = 2 ^ n := by
      simp [hbrgc_len]
    have h_getElem_word (w : List Bool) (hw : w = (PaperLib.List.brgc (n + 1))[i.val]'(by
        rw [PaperLib.List.length_brgc]; exact i.isLt)) (hj_w : j.val < w.length) :
        ((PaperLib.List.brgc (n +
            1))[i.val]'(by rw [PaperLib.List.length_brgc]; exact i.isLt))[j.val]'(by
          rw [PaperLib.List.length_mem_brgc
            (_root_.List.getElem_mem (by rw [PaperLib.List.length_brgc]; exact i.isLt))]
          exact j.isLt) = w[j.val]'hj_w := by
      subst hw
      rfl
    by_cases hi : i.val < 2 ^ n
    · rw [binaryReflectedGrayCode_succ_lt hi]
      have hword : (PaperLib.List.brgc (n + 1))[i.val]'(by
            rw [PaperLib.List.length_brgc]; exact i.isLt) =
          false :: (PaperLib.List.brgc n)[i.val]'(by rw [hbrgc_len]; exact hi) := by
        have hopt : (PaperLib.List.brgc (n + 1))[i.val]? =
            some (false :: (PaperLib.List.brgc n)[i.val]'(by rw [hbrgc_len]; exact hi)) := by
          rw [hsucc, _root_.List.getElem?_append_left (by rw [hlen_left]; exact hi),
            _root_.List.getElem?_map, _root_.List.getElem?_eq_getElem (by rw [hbrgc_len]; exact hi)]
          rfl
        rw [_root_.List.getElem?_eq_getElem
            (by rw [PaperLib.List.length_brgc]; exact i.isLt)] at hopt
        exact Option.some.inj hopt
      have hlen_tail : ((PaperLib.List.brgc n)[i.val]'(by rw [hbrgc_len]; exact hi)).length = n :=
        PaperLib.List.length_mem_brgc (_root_.List.getElem_mem (by rw [hbrgc_len]; exact hi))
      rw [h_getElem_word _ hword.symm (by simp [hlen_tail, j.isLt])]
      cases j using Fin.cases with
      | zero => simp
      | succ j' =>
        simp only [Fin.cons_succ]
        exact ih ⟨i.val, hi⟩ j'
    · have hge : 2 ^ n ≤ i.val := Nat.not_lt.mp hi
      rw [binaryReflectedGrayCode_succ_ge hge]
      have _hpow_succ : 2 ^ (n + 1) = 2 * 2 ^ n := Nat.pow_succ'
      have _hi_lt := i.isLt
      have hrev_idx : 2 ^ (n + 1) - 1 - i.val < 2 ^ n := by omega
      have hidx_sub : i.val - 2 ^ n < (PaperLib.List.brgc n).length := by omega
      have hrev_len : (PaperLib.List.brgc n).length - 1 - (i.val - 2 ^ n) =
          2 ^ (n + 1) - 1 - i.val := by omega
      have hword : (PaperLib.List.brgc (n + 1))[i.val]'(by
            rw [PaperLib.List.length_brgc]; exact i.isLt) =
          true :: (PaperLib.List.brgc n)[2 ^ (n + 1) - 1 - i.val]'(by
            rw [hbrgc_len]; exact hrev_idx) := by
        have hopt : (PaperLib.List.brgc (n + 1))[i.val]? =
            some (true :: (PaperLib.List.brgc n)[2 ^ (n + 1) - 1 - i.val]'(by
              rw [hbrgc_len]; exact hrev_idx)) := by
          rw [hsucc, _root_.List.getElem?_append_right (by rw [hlen_left]; exact hge),
            hlen_left, _root_.List.getElem?_map,
            _root_.List.getElem?_reverse (by simpa using hidx_sub)]
          have hsub_lt : (PaperLib.List.brgc n).length - 1 - (i.val - 2 ^ n) <
              (PaperLib.List.brgc n).length := by omega
          rw [_root_.List.getElem?_eq_getElem hsub_lt, Option.map_some]
          simp only [hrev_len]
        rw [_root_.List.getElem?_eq_getElem
            (by rw [PaperLib.List.length_brgc]; exact i.isLt)] at hopt
        exact Option.some.inj hopt
      have hlen_tail : ((PaperLib.List.brgc n)[2 ^ (n + 1) - 1 - i.val]'(by
            rw [hbrgc_len]; exact hrev_idx)).length = n :=
        PaperLib.List.length_mem_brgc
          (_root_.List.getElem_mem (by rw [hbrgc_len]; exact hrev_idx))
      rw [h_getElem_word _ hword.symm (by simp [hlen_tail, j.isLt])]
      cases j using Fin.cases with
      | zero => simp
      | succ j' =>
        simp only [Fin.cons_succ]
        exact ih ⟨2 ^ (n + 1) - 1 - i.val, hrev_idx⟩ j'

/-- Vector form of `PaperLib.Coding.brgc_getElem_eq_binaryReflectedGrayCode`:
`binaryReflectedGrayCode n i` equals `boolEquivZModTwo` applied coordinatewise to the `i`-th
entry of `PaperLib.List.brgc n`. -/
theorem binaryReflectedGrayCode_eq_brgc_getElem (n : ℕ) (i : Fin (2 ^ n)) :
    binaryReflectedGrayCode n i =
      fun j ↦ boolEquivZModTwo
        (((PaperLib.List.brgc n)[i.val]'(by rw [PaperLib.List.length_brgc]; exact
            i.isLt))[j.val]'(by
          rw [PaperLib.List.length_mem_brgc
            (_root_.List.getElem_mem (by rw [PaperLib.List.length_brgc]; exact i.isLt))]
          exact j.isLt)) :=
  funext fun j ↦ (brgc_getElem_eq_binaryReflectedGrayCode n i j).symm

end Bridge

/-! ### Cyclic triangle inequality for arbitrary Gray codes -/

section CyclicDistance

private lemma IsGrayCode.hammingDist_add_mod_le {n : ℕ} {L : Fin (2 ^ n) → (Fin n → ZMod 2)}
    (hL : IsGrayCode L) (i : Fin (2 ^ n)) (s : ℕ) :
    hammingDist (L i)
        (L ⟨(i.val + s) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ≤ s := by
  induction s with
  | zero =>
    have hidx : (⟨(i.val + 0) % 2 ^ n, Nat.mod_lt _ (pow_pos (a := 2) (by decide) n)⟩ :
        Fin (2 ^ n)) = i := by
      ext
      simp [Nat.mod_eq_of_lt i.isLt]
    rw [hidx, hammingDist_self]
  | succ s ih =>
    let k : Fin (2 ^ n) := ⟨(i.val + s) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩
    have hstep : (⟨(k.val + 1) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ : Fin (2 ^ n)) =
        ⟨(i.val + (s + 1)) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ := by
      ext
      simp [k, Nat.mod_add_mod, add_assoc]
    have hik : hammingDist (L i) (L k) ≤ s := ih
    have htri := hammingDist_triangle (L i) (L k)
      (L ⟨(k.val + 1) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩)
    have hsucc := hL.hammingDist_succ_mod k
    rw [hstep] at htri hsucc
    omega

/-- Cyclic forward distance bound: in any Gray code `L`, `hammingDist (L i) (L j)` is at most the
forward cyclic step count `(j - i) mod 2 ^ n`. -/
theorem IsGrayCode.hammingDist_le_mod_sub {n : ℕ} {L : Fin (2 ^ n) → (Fin n → ZMod 2)}
    (hL : IsGrayCode L) (i j : Fin (2 ^ n)) :
    hammingDist (L i) (L j) ≤ (j.val + 2 ^ n - i.val) % 2 ^ n := by
  let s := (j.val + 2 ^ n - i.val) % 2 ^ n
  have hs : (⟨(i.val + s) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ : Fin (2 ^ n)) = j := by
    ext
    have hcancel : i.val + (j.val + 2 ^ n - i.val) = j.val + 2 ^ n := by omega
    change (i.val + s) % 2 ^ n = j.val
    rw [show (i.val + s) % 2 ^ n =
        (i.val + (j.val + 2 ^ n - i.val)) % 2 ^ n from Nat.add_mod_mod _ _ _,
      hcancel, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  simpa [hs] using hL.hammingDist_add_mod_le i s

/-- Cyclic triangle inequality for arbitrary Gray codes: `hammingDist (L i) (L j)` is at most
`min ((j - i) mod 2 ^ n) ((i - j) mod 2 ^ n)`. -/
theorem IsGrayCode.hammingDist_le_cyclic {n : ℕ} {L : Fin (2 ^ n) → (Fin n → ZMod 2)}
    (hL : IsGrayCode L) (i j : Fin (2 ^ n)) :
    hammingDist (L i) (L j) ≤
      min ((j.val + 2 ^ n - i.val) % 2 ^ n) ((i.val + 2 ^ n - j.val) % 2 ^ n) := by
  refine le_min (hL.hammingDist_le_mod_sub i j) ?_
  rw [hammingDist_comm]
  exact hL.hammingDist_le_mod_sub j i

/-- Ordered cyclic distance bound: if `i ≤ j`, then `hammingDist (L i) (L j)` is at most
`min (j - i) (i + 2 ^ n - j)`. -/
theorem IsGrayCode.hammingDist_le_of_le {n : ℕ} {L : Fin (2 ^ n) → (Fin n → ZMod 2)}
    (hL : IsGrayCode L) {i j : Fin (2 ^ n)} (hij : i ≤ j) :
    hammingDist (L i) (L j) ≤ min (j.val - i.val) (i.val + 2 ^ n - j.val) := by
  refine (hL.hammingDist_le_cyclic i j).trans (min_le_min ?_ (Nat.mod_le _ _))
  have hsub : j.val + 2 ^ n - i.val = (j.val - i.val) + 2 ^ n := by
    have : i.val ≤ j.val := hij
    omega
  have hlt : j.val - i.val < 2 ^ n := by
    have : j.val < 2 ^ n := j.isLt
    omega
  rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

end CyclicDistance

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- Positive witness: `PaperLib.Coding.binaryReflectedGrayCode 3` is a `3`-bit Gray code. -/
theorem isGrayCode_binaryReflectedGrayCode_three :
    IsGrayCode (binaryReflectedGrayCode 3) :=
  isGrayCode_binaryReflectedGrayCode (by decide)

/-- Negative witness (`n = 0` sharpness): no `0`-bit Gray code exists because `2 ^ 0 = 1` forces
consecutive cyclic indices to coincide at Hamming distance `0 ≠ 1`. -/
theorem not_isGrayCode_zero :
    ¬ ∃ L : Fin (2 ^ 0) → (Fin 0 → ZMod 2), IsGrayCode L := by
  rintro ⟨L, hL⟩
  have hdist := hL.hammingDist_succ_mod ⟨0, by decide⟩
  have hzero : (⟨(0 + 1) % 2 ^ 0, Nat.mod_lt _ (pow_pos (by decide) 0)⟩ : Fin (2 ^ 0)) =
      ⟨0, by decide⟩ := by
    ext
    decide
  rw [hzero, hammingDist_self] at hdist
  exact absurd hdist (by decide)

/-- Negative witness (`n = 2` non-Gray bijection): standard `2`-bit binary ordering is a bijection
`Fin (2 ^ 2) → (Fin 2 → ZMod 2)` that fails to be a Gray code (adjacent words `01` and `10` have
Hamming distance `2 ≠ 1`). -/
theorem not_isGrayCode_stdTwo :
    ∃ L : Fin (2 ^ 2) → (Fin 2 → ZMod 2), Function.Bijective L ∧ ¬ IsGrayCode L := by
  let L : Fin (2 ^ 2) → (Fin 2 → ZMod 2) :=
    fun i ↦ Fin.cons ((i.val / 2 : ℕ) : ZMod 2) (Fin.cons ((i.val % 2 : ℕ) : ZMod 2) Fin.elim0)
  let invL : (Fin 2 → ZMod 2) → Fin (2 ^ 2) :=
    fun v ↦ ⟨2 * (v 0).val + (v 1).val, by
      have h0 : (v 0).val < 2 := ZMod.val_lt (v 0)
      have h1 : (v 1).val < 2 := ZMod.val_lt (v 1)
      omega⟩
  refine ⟨L, Function.bijective_iff_has_inverse.mpr ⟨invL, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro v
    ext j
    have hv1 : (v 1).val < 2 := ZMod.val_lt (v 1)
    fin_cases j
    · simp only [L, invL]
      have hdiv : (2 * (v 0).val + (v 1).val) / 2 = (v 0).val := by omega
      simp [hdiv]
    · simp only [L, invL]
      have hmod : (2 * (v 0).val + (v 1).val) % 2 = (v 1).val := by omega
      simp [hmod]
  · intro hL
    have hdist := hL.hammingDist_succ (i := 1) (by decide)
    have hval : hammingDist (L ⟨1, by decide⟩) (L ⟨1 + 1, by decide⟩) = 2 := by
      simp only [L, hammingDist_cons]
      simp
    rw [hval] at hdist
    exact absurd hdist (by decide)

end Witnesses

end PaperLib.Coding
