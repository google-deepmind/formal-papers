/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Combinatorics.Words.Morphic
public import PaperLib.Combinatorics.Words.RightSpecial
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import TauCeti.Computability.AutomaticSequence

import PaperLib.Combinatorics.Words.Period
import PaperLib.Computability.AutomaticSequence.SubwordComplexity
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded Subword-Complexity First Differences of Automatic Sequences

This module proves, under standard Lean axioms, the Cobham–Cassaigne theorem that for every
nonzero radix `k` and every `k`-automatic sequence `a : ℕ → Δ`, the first difference of its
factor complexity `n ↦ InfiniteWord.oneSidedComplexity a (n + 1) - InfiniteWord.oneSidedComplexity
a n` is uniformly bounded across all `n : ℕ`:

1. **Local branching bound via Fine–Wilf periodicity (`card_branching_cell_le_three`)**: given
   any two finite words `W₁, W₂ : List Δ` and cell parameters `I₀, J₀, L, n : ℕ` with `1 ≤ L`
   and `7 * L ≤ n`, at most `3` distinct length-`n` words `u` can occur at positions
   `i ∈ [I₀, I₀ + L)` in `W₁` and `j ∈ [J₀, J₀ + L)` in `W₂` with disagreeing next symbols
   `W₁[i + n] ≠ W₂[j + n]`.
2. **Uniform right-special bound under prolongable uniform morphisms
   (`rightSpecialCount_bdd_of_uniformMorphism`)**: for `2 ≤ k`, a prolongable `k`-uniform
   morphism `φ : TauCeti.UniformMorphism k α` over `[Finite α]`, and any coding `τ : α → Δ`,
   the coded fixed point `i ↦ τ (φ.fixedPoint x₀ i)` has uniformly bounded
   `InfiniteWord.rightSpecialCount`.
3. **Bounded complexity step for `k`-automatic sequences
   (`oneSidedComplexity_sub_bdd_of_isAutomatic`)**: for every `k ≥ 1` and every `k`-automatic
   sequence `a : ℕ → Δ`, there exists `B : ℕ` such that
   `InfiniteWord.oneSidedComplexity a (n + 1) - InfiniteWord.oneSidedComplexity a n ≤ B` for all
   `n : ℕ`.
4. **Non-vacuity and sharpness witnesses**: `TauCeti.thueMorse` has uniformly bounded complexity
   first difference, whereas `InfiniteWord.binaryUniversalWord` has unbounded first difference
   `2 ^ n`.

## Main definitions

* `Computability.AutomaticSequence.IsBranchPair`,
  `Computability.AutomaticSequence.isBranchPair_def`: length-`n` branching-pair predicate for
  two finite words.

## Main results

* `Computability.AutomaticSequence.card_branching_cell_le_three`: Fine–Wilf branching cell bound.
* `Computability.AutomaticSequence.rightSpecialCount_bdd_of_uniformMorphism`: uniform
  right-special bound for coded prolongable uniform-morphism fixed points.
* `Computability.AutomaticSequence.oneSidedComplexity_sub_bdd_of_isAutomatic`,
  `Computability.AutomaticSequence.discreteDeriv_oneSidedComplexity_bdd_of_isAutomatic`:
  Cobham–Cassaigne uniform bound on subword-complexity first differences of `k`-automatic
  sequences.
* `Computability.AutomaticSequence.exists_complexity_diff_bdd_thueMorse`,
  `Computability.AutomaticSequence.not_bdd_complexity_diff_binaryUniversalWord`:
  Thue–Morse non-vacuity and binary universal word sharpness witnesses.

## References

* A. Cobham, *Uniform tag sequences*, Math. Systems Theory **6** (1972), 164–192,
  `doi:10.1007/bf01706087`, `Zbl 0253.02029`.
* J. Cassaigne, *Special factors of sequences with linear subword complexity*, Developments in
  Language Theory II, World Scientific, 1996, 25–34, `doi:10.1142/9789812830388_0003`,
  `Zbl 1096.68690`.
* J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, 2003, Chapter 10, `ISBN 978-0-521-82332-6`,
  `doi:10.1017/cbo9780511546563`.
* M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002,
  `ISBN 978-0-521-81220-7`, `doi:10.1017/cbo9781107326019`.
* Shuo Li, *A note on the Lie complexity and beyond*, arXiv:2207.05859 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace Computability.AutomaticSequence

open InfiniteWord TauCeti

/-! ### 1. Local Branching Pairs and Fine–Wilf Cell Bound -/

section BranchingCell

variable {Δ : Type*}

/-- `(i, j)` is a length-`n` branching pair between `W₁` and `W₂` if `W₁` at `i` and `W₂` at `j`
share the same length-`n` factor while disagreeing at offset `n`. -/
@[expose] def IsBranchPair (W₁ W₂ : List Δ) (n i j : ℕ) : Prop :=
  ∃ (h₁ : i + n < W₁.length) (h₂ : j + n < W₂.length),
    (W₁.drop i).take n = (W₂.drop j).take n ∧ W₁[i + n]'h₁ ≠ W₂[j + n]'h₂

/-- Definitional unfolding of `IsBranchPair`. -/
theorem isBranchPair_def (W₁ W₂ : List Δ) (n i j : ℕ) :
    IsBranchPair W₁ W₂ n i j =
      ∃ (h₁ : i + n < W₁.length) (h₂ : j + n < W₂.length),
        (W₁.drop i).take n = (W₂.drop j).take n ∧ W₁[i + n]'h₁ ≠ W₂[j + n]'h₂ :=
  rfl

private lemma branchPair_getElem_eq {W₁ W₂ : List Δ} {n i j : ℕ}
    (h : IsBranchPair W₁ W₂ n i j) {t : ℕ} (ht : t < n) :
    W₁[i + t]'(by obtain ⟨h₁, _⟩ := h; omega) =
      W₂[j + t]'(by obtain ⟨_, h₂, _⟩ := h; omega) := by
  obtain ⟨h₁, h₂, htake, _⟩ := h
  have hl₁ : t < ((W₁.drop i).take n).length := by simp; omega
  have hl₂ : t < ((W₂.drop j).take n).length := by simp; omega
  have hc := congrArg (fun l : List Δ ↦ l[t]?) htake
  rw [List.getElem?_eq_getElem hl₁, List.getElem?_eq_getElem hl₂, Option.some.injEq] at hc
  simpa [List.getElem_take, List.getElem_drop] using hc

private lemma branchPair_shift_ne {W₁ W₂ : List Δ} {n i₁ j₁ i₂ j₂ : ℕ}
    (hb₁ : IsBranchPair W₁ W₂ n i₁ j₁) (hb₂ : IsBranchPair W₁ W₂ n i₂ j₂)
    (hne : (W₁.drop i₁).take n ≠ (W₁.drop i₂).take n)
    (hdist : i₁ < i₂ + n ∧ i₂ < i₁ + n) :
    (j₁ : ℤ) - (i₁ : ℤ) ≠ (j₂ : ℤ) - (i₂ : ℤ) := by
  intro hshift
  have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (h ▸ rfl)
  rcases lt_or_gt_of_ne hi_ne with hlt | hgt
  · let t : ℕ := i₁ + n - i₂
    have ht : t < n := by omega
    have h1 := branchPair_getElem_eq hb₂ ht
    have hidx1 : i₂ + t = i₁ + n := by omega
    have hidx2 : j₂ + t = j₁ + n := by omega
    obtain ⟨_, _, _, hneq⟩ := hb₁
    exact hneq (by simpa [hidx1, hidx2] using h1)
  · let t : ℕ := i₂ + n - i₁
    have ht : t < n := by omega
    have h1 := branchPair_getElem_eq hb₁ ht
    have hidx1 : i₁ + t = i₂ + n := by omega
    have hidx2 : j₁ + t = j₂ + n := by omega
    obtain ⟨_, _, _, hneq⟩ := hb₂
    exact hneq (by simpa [hidx1, hidx2] using h1)

private lemma branchCell_hasBoundedPeriod_left {W₁ W₂ : List Δ} {I₀ L n : ℕ}
    {p₀ p₁ : ℕ × ℕ} (hL : 1 ≤ L) (hn : 7 * L ≤ n)
    (hI₀ : I₀ ≤ p₀.1 ∧ p₀.1 < I₀ + L) (hI₁ : I₀ ≤ p₁.1 ∧ p₁.1 < I₀ + L)
    (hb₀ : IsBranchPair W₁ W₂ n p₀.1 p₀.2) (hb₁ : IsBranchPair W₁ W₂ n p₁.1 p₁.2)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d < 2 * L)
    (hdz : (d : ℤ) = (p₁.2 : ℤ) - (p₁.1 : ℤ) - ((p₀.2 : ℤ) - (p₀.1 : ℤ))) :
    List.HasBoundedPeriod ((W₁.drop (I₀ + L)).take (n - L)) d := by
  have hW₁_len : I₀ + n < W₁.length := by obtain ⟨h₁, _⟩ := hb₀; omega
  have hlen : ((W₁.drop (I₀ + L)).take (n - L)).length = n - L := by simp; omega
  refine List.hasBoundedPeriod_iff_getElem.mpr ⟨hd1, by omega, fun k hk ↦ ?_⟩
  rw [hlen] at hk
  simp only [List.getElem_take, List.getElem_drop]
  have ht₁ : I₀ + L + k - p₁.1 < n := by omega
  have ht₀ : I₀ + L + (k + d) - p₀.1 < n := by omega
  have heq₁ := branchPair_getElem_eq hb₁ ht₁
  have heq₀ := branchPair_getElem_eq hb₀ ht₀
  have h1 : p₁.1 + (I₀ + L + k - p₁.1) = I₀ + L + k := by omega
  have h2 : p₀.1 + (I₀ + L + (k + d) - p₀.1) = I₀ + L + (k + d) := by omega
  have h3 : p₁.2 + (I₀ + L + k - p₁.1) = p₀.2 + (I₀ + L + (k + d) - p₀.1) := by omega
  have hbnd₁ : p₁.2 + (I₀ + L + k - p₁.1) < W₂.length := by obtain ⟨_, h₂, _⟩ := hb₁; omega
  have hbnd₀ : p₀.2 + (I₀ + L + (k + d) - p₀.1) < W₂.length := by obtain ⟨_, h₂, _⟩ := hb₀; omega
  calc W₁[I₀ + L + k]'(by omega)
      = W₂[p₁.2 + (I₀ + L + k - p₁.1)]'hbnd₁ := by simpa [h1] using heq₁
    _ = W₂[p₀.2 + (I₀ + L + (k + d) - p₀.1)]'hbnd₀ := by simp only [h3]
    _ = W₁[I₀ + L + (k + d)]'(by omega) := by simpa [h2] using heq₀.symm

private lemma branchCell_hasBoundedPeriod_right {W₁ W₂ : List Δ} {J₀ L n : ℕ}
    {p₀ p₁ : ℕ × ℕ} (hL : 1 ≤ L) (hn : 7 * L ≤ n)
    (hJ₀ : J₀ ≤ p₀.2 ∧ p₀.2 < J₀ + L) (hJ₁ : J₀ ≤ p₁.2 ∧ p₁.2 < J₀ + L)
    (hb₀ : IsBranchPair W₁ W₂ n p₀.1 p₀.2) (hb₁ : IsBranchPair W₁ W₂ n p₁.1 p₁.2)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d < 2 * L)
    (hdz : (d : ℤ) = (p₁.2 : ℤ) - (p₁.1 : ℤ) - ((p₀.2 : ℤ) - (p₀.1 : ℤ))) :
    List.HasBoundedPeriod ((W₂.drop (J₀ + L)).take (n - L)) d := by
  have hW₂_len : J₀ + n < W₂.length := by obtain ⟨_, h₂, _⟩ := hb₀; omega
  have hlen : ((W₂.drop (J₀ + L)).take (n - L)).length = n - L := by simp; omega
  refine List.hasBoundedPeriod_iff_getElem.mpr ⟨hd1, by omega, fun k hk ↦ ?_⟩
  rw [hlen] at hk
  simp only [List.getElem_take, List.getElem_drop]
  have ht₀ : J₀ + L + k - p₀.2 < n := by omega
  have ht₁ : J₀ + L + (k + d) - p₁.2 < n := by omega
  have heq₀ := branchPair_getElem_eq hb₀ ht₀
  have heq₁ := branchPair_getElem_eq hb₁ ht₁
  have h1 : p₀.2 + (J₀ + L + k - p₀.2) = J₀ + L + k := by omega
  have h2 : p₁.2 + (J₀ + L + (k + d) - p₁.2) = J₀ + L + (k + d) := by omega
  have h3 : p₀.1 + (J₀ + L + k - p₀.2) = p₁.1 + (J₀ + L + (k + d) - p₁.2) := by omega
  have hbnd₀ : p₀.1 + (J₀ + L + k - p₀.2) < W₁.length := by obtain ⟨h₁, _⟩ := hb₀; omega
  have hbnd₁ : p₁.1 + (J₀ + L + (k + d) - p₁.2) < W₁.length := by obtain ⟨h₁, _⟩ := hb₁; omega
  calc W₂[J₀ + L + k]'(by omega)
      = W₁[p₀.1 + (J₀ + L + k - p₀.2)]'hbnd₀ := by simpa [h1] using heq₀.symm
    _ = W₁[p₁.1 + (J₀ + L + (k + d) - p₁.2)]'hbnd₁ := by simp only [h3]
    _ = W₂[J₀ + L + (k + d)]'(by omega) := by simpa [h2] using heq₁

private lemma not_four_branchPairs_in_cell {W₁ W₂ : List Δ} {I₀ J₀ L n : ℕ}
    (hL : 1 ≤ L) (hn : 7 * L ≤ n) (p : Fin 4 → ℕ × ℕ)
    (hI : ∀ a, I₀ ≤ (p a).1 ∧ (p a).1 < I₀ + L)
    (hJ : ∀ a, J₀ ≤ (p a).2 ∧ (p a).2 < J₀ + L)
    (hbp : ∀ a, IsBranchPair W₁ W₂ n (p a).1 (p a).2)
    (hdist : Pairwise fun a b ↦ (W₁.drop (p a).1).take n ≠ (W₁.drop (p b).1).take n) :
    False := by
  classical
  -- Step 1: Establish injectivity of coordinates and shifts `s a = (p a).2 - (p a).1`.
  have hi_inj : Function.Injective fun a : Fin 4 ↦ (p a).1 := fun a b hab ↦
    by_contra fun hne ↦ hdist hne (by dsimp only at hab; rw [hab])
  have hj_inj : Function.Injective fun a : Fin 4 ↦ (p a).2 := fun a b hab ↦ by
    by_contra hne
    obtain ⟨_, _, ht₁, _⟩ := hbp a
    obtain ⟨_, _, ht₂, _⟩ := hbp b
    dsimp only at hab
    exact hdist hne (ht₁.trans (by rw [hab]; exact ht₂.symm))
  let s : Fin 4 → ℤ := fun a ↦ ((p a).2 : ℤ) - ((p a).1 : ℤ)
  have hs_inj : Function.Injective s := fun a b hab ↦ by
    by_contra hne
    have h1 := hI a; have h2 := hI b
    exact branchPair_shift_ne (hbp a) (hbp b) (hdist hne) ⟨by omega, by omega⟩ hab
  obtain ⟨a₀, -, ha₀_min⟩ := Finset.exists_min_image Finset.univ s ⟨0, Finset.mem_univ 0⟩
  have hcard3 : Fintype.card {a : Fin 4 // a ≠ a₀} = 3 := by
    have h1 : Fintype.card {x : Fin 4 // x = a₀} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨a₀, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
    rw [Fintype.card_subtype_compl, Fintype.card_fin, h1]
  let e : Fin 3 ≃ {a : Fin 4 // a ≠ a₀} := (Fintype.equivFinOfCardEq hcard3).symm
  let d : Fin 3 → ℕ := fun r ↦ (s (e r).val - s a₀).toNat
  have hd_spec : ∀ r : Fin 3, 1 ≤ d r ∧ d r < 2 * L ∧ (d r : ℤ) = s (e r).val - s a₀ := by
    intro r
    have hle : s a₀ ≤ s (e r).val := ha₀_min (e r).val (Finset.mem_univ _)
    have hne_s : s (e r).val ≠ s a₀ := fun h ↦ (e r).property (hs_inj h)
    have hlt_s : s a₀ < s (e r).val := lt_of_le_of_ne hle hne_s.symm
    have hIa := hI (e r).val; have hJa := hJ (e r).val
    have hI0 := hI a₀; have hJ0 := hJ a₀
    have hub : s (e r).val - s a₀ < 2 * (L : ℤ) := by dsimp only [s]; omega
    have hdz : (d r : ℤ) = s (e r).val - s a₀ := Int.toNat_of_nonneg (by omega)
    exact ⟨by omega, by omega, hdz⟩
  -- Step 2: Apply Fine–Wilf twice to obtain common period `g = gcd (d 0, d 1, d 2)` on `U₁, U₂`.
  have hW₁_len : I₀ + n < W₁.length := by
    obtain ⟨h₁, _⟩ := hbp 0; have := hI 0; omega
  have hW₂_len : J₀ + n < W₂.length := by
    obtain ⟨_, h₂, _⟩ := hbp 0; have := hJ 0; omega
  let U₁ : List Δ := (W₁.drop (I₀ + L)).take (n - L)
  let U₂ : List Δ := (W₂.drop (J₀ + L)).take (n - L)
  have hU₁_len : U₁.length = n - L := by simp [U₁]; omega
  have hU₂_len : U₂.length = n - L := by simp [U₂]; omega
  have hU₁_get : ∀ r (hr : r < U₁.length), U₁[r]'hr = W₁[I₀ + L + r]'(by omega) := fun r _ ↦ by
    simp [U₁, List.getElem_take, List.getElem_drop]
  have hU₂_get : ∀ r (hr : r < U₂.length), U₂[r]'hr = W₂[J₀ + L + r]'(by omega) := fun r _ ↦ by
    simp [U₂, List.getElem_take, List.getElem_drop]
  have hper₁ : ∀ r : Fin 3, List.HasBoundedPeriod U₁ (d r) := fun r ↦ by
    obtain ⟨hd1, hd2, hdz⟩ := hd_spec r
    exact branchCell_hasBoundedPeriod_left hL hn (hI a₀) (hI (e r).val) (hbp a₀) (hbp (e r).val)
      hd1 hd2 hdz
  have hper₂ : ∀ r : Fin 3, List.HasBoundedPeriod U₂ (d r) := fun r ↦ by
    obtain ⟨hd1, hd2, hdz⟩ := hd_spec r
    exact branchCell_hasBoundedPeriod_right hL hn (hJ a₀) (hJ (e r).val) (hbp a₀) (hbp (e r).val)
      hd1 hd2 hdz
  let g₁₂ : ℕ := Nat.gcd (d 0) (d 1)
  let g : ℕ := Nat.gcd g₁₂ (d 2)
  have hd0 := hd_spec 0; have hd1 := hd_spec 1; have hd2 := hd_spec 2
  have hg₁₂_le : g₁₂ ≤ d 0 := Nat.gcd_le_left (d 1) hd0.1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right g₁₂ hd2.1
  have hg_lt : g < 2 * L := (Nat.gcd_le_right g₁₂ hd2.1).trans_lt hd2.2.1
  have hU₁_g : List.HasBoundedPeriod U₁ g :=
    ((hper₁ 0).gcd (hper₁ 1) (by omega)).gcd (hper₁ 2) (by omega)
  have hU₂_g : List.HasBoundedPeriod U₂ g :=
    ((hper₂ 0).gcd (hper₂ 1) (by omega)).gcd (hper₂ 2) (by omega)
  have hg_dvd_d : ∀ r : Fin 3, g ∣ d r := fun r ↦ by
    fin_cases r
    · exact (Nat.gcd_dvd_left g₁₂ (d 2)).trans (Nat.gcd_dvd_left (d 0) (d 1))
    · exact (Nat.gcd_dvd_left g₁₂ (d 2)).trans (Nat.gcd_dvd_right (d 0) (d 1))
    · exact Nat.gcd_dvd_right g₁₂ (d 2)
  have hg_dvd : ∀ a : Fin 4, (g : ℤ) ∣ (s a - s a₀) := fun a ↦ by
    by_cases ha : a = a₀
    · rw [ha, sub_self]; exact dvd_zero _
    · let r : Fin 3 := e.symm ⟨a, ha⟩
      have her : (e r).val = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
      rw [← her, ← (hd_spec r).2.2]
      exact Int.natCast_dvd_natCast.mpr (hg_dvd_d r)
  -- Step 3: Extend `U₁, U₂` periodically to `T₁, T₂` and propagate agreement across `[0, n)`.
  let T₁ : ℕ → Δ := fun x ↦
    U₁[(x - (I₀ + L)) % g]'((Nat.mod_lt _ hg_pos).trans_le (by omega))
  let T₂ : ℕ → Δ := fun y ↦ T₁ (y + (p a₀).1 - (p a₀).2)
  have hW₁_eq_T₁ : ∀ x, I₀ + L ≤ x → ∀ (hxhi : x < I₀ + n),
      W₁[x]'(by omega) = T₁ x := fun x hxlo hxhi ↦ by
    have hr : x - (I₀ + L) < U₁.length := by omega
    have hget := hU₁_get (x - (I₀ + L)) hr
    simp only [show I₀ + L + (x - (I₀ + L)) = x by omega] at hget
    rw [← hget]
    exact hU₁_g.getElem_eq_mod (x - (I₀ + L)) hr
  have hT₂_shift : ∀ (a : Fin 4) {x : ℕ}, I₀ + 3 * L ≤ x →
      T₂ (x + (p a).2 - (p a).1) = T₁ x := fun a x hx ↦ by
    dsimp only [T₂, T₁]
    congr 1
    have hIa := hI a; have hJa := hJ a
    have hI0 := hI a₀; have hJ0 := hJ a₀
    set u : ℕ := x + (p a).2 - (p a).1 + (p a₀).1 - (p a₀).2 - (I₀ + L)
    set v : ℕ := x - (I₀ + L)
    have huv : (u : ℤ) - (v : ℤ) = s a - s a₀ := by
      dsimp only [u, v, s]; omega
    obtain ⟨c, hc⟩ := hg_dvd a
    have hmod : (u : ℤ) % (g : ℤ) = (v : ℤ) % (g : ℤ) := by
      have hu_eq : (u : ℤ) = (v : ℤ) + c * (g : ℤ) := by linarith
      rw [hu_eq, Int.add_mul_emod_self_right]
    exact Int.ofNat.inj (by simpa [Int.natCast_emod] using hmod)
  have hW₂_eq_T₂_mid : ∀ y, J₀ + 2 * L ≤ y → ∀ (hyhi : y < J₀ + 4 * L),
      W₂[y]'(by omega) = T₂ y := fun y hylo hyhi ↦ by
    have hI0 := hI a₀; have hJ0 := hJ a₀
    set x := y + (p a₀).1 - (p a₀).2
    have hxlo : I₀ + L ≤ x := by omega
    have hxhi : x < I₀ + n := by omega
    have ht : y - (p a₀).2 < n := by omega
    have heq := branchPair_getElem_eq (hbp a₀) ht
    have h1 : (p a₀).1 + (y - (p a₀).2) = x := by omega
    have h2 : (p a₀).2 + (y - (p a₀).2) = y := by omega
    rw [show W₂[y]'(by omega) = W₁[x]'(by omega) by simpa [h1, h2] using heq.symm,
      hW₁_eq_T₁ x hxlo hxhi]
  have hW₂_eq_T₂ : ∀ y, J₀ + 2 * L ≤ y → ∀ (hyhi : y < J₀ + n),
      W₂[y]'(by omega) = T₂ y := fun y hylo hyhi ↦ by
    let y' : ℕ := J₀ + 2 * L + (y - (J₀ + 2 * L)) % g
    have hlt_mod : (y - (J₀ + 2 * L)) % g < 2 * L := (Nat.mod_lt _ hg_pos).trans hg_lt
    have hy'lo : J₀ + 2 * L ≤ y' := Nat.le_add_right _ _
    have hy'hi : y' < J₀ + 4 * L := by omega
    have hdiv := Nat.div_add_mod (y - (J₀ + 2 * L)) g
    have hy_eq : y = y' + g * ((y - (J₀ + 2 * L)) / g) := by dsimp only [y']; omega
    have hmod_U₂ : (y - (J₀ + L)) % g = (y' - (J₀ + L)) % g := by
      have : y - (J₀ + L) = (y' - (J₀ + L)) + ((y - (J₀ + 2 * L)) / g) * g := by
        rw [mul_comm]; omega
      rw [this, Nat.add_mul_mod_self_right]
    have hU₂_eq : W₂[y]'(by omega) = W₂[y']'(by omega) := by
      have hget₁ := hU₂_get (y - (J₀ + L)) (by omega)
      have hget₂ := hU₂_get (y' - (J₀ + L)) (by omega)
      simp only [show J₀ + L + (y - (J₀ + L)) = y by omega] at hget₁
      simp only [show J₀ + L + (y' - (J₀ + L)) = y' by omega] at hget₂
      rw [← hget₁, ← hget₂]
      exact hU₂_g.getElem_eq_of_mod_eq (by omega) (by omega) hmod_U₂
    have hI0 := hI a₀; have hJ0 := hJ a₀
    have hmod_T₂ : (y + (p a₀).1 - (p a₀).2 - (I₀ + L)) % g =
        (y' + (p a₀).1 - (p a₀).2 - (I₀ + L)) % g := by
      have : y + (p a₀).1 - (p a₀).2 - (I₀ + L) =
          (y' + (p a₀).1 - (p a₀).2 - (I₀ + L)) + ((y - (J₀ + 2 * L)) / g) * g := by
        rw [mul_comm]; omega
      rw [this, Nat.add_mul_mod_self_right]
    rw [hU₂_eq, hW₂_eq_T₂_mid y' hy'lo hy'hi]
    dsimp only [T₂, T₁]
    simp only [hmod_T₂]
  -- Step 4: Analyze earliest deviations `X, Y` from `T₁, T₂`.
  let P₁ : ℕ → Prop := fun x ↦
    I₀ + 3 * L ≤ x ∧ ∃ hx : x < W₁.length, W₁[x]'hx ≠ T₁ x
  let P₂ : ℕ → Prop := fun y ↦
    J₀ + 2 * L ≤ y ∧ ∃ hy : y < W₂.length, W₂[y]'hy ≠ T₂ y
  have hP₁_ge : ∀ {x}, P₁ x → I₀ + n ≤ x := fun {x} ⟨_, _, hne⟩ ↦ by
    by_contra hlt; exact hne (hW₁_eq_T₁ x (by omega) (by omega))
  have hP₂_ge : ∀ {y}, P₂ y → J₀ + n ≤ y := fun {y} ⟨hylo, _, hne⟩ ↦ by
    by_contra hlt; exact hne (hW₂_eq_T₂ y hylo (by omega))
  have hP_or : ∀ a : Fin 4, P₁ ((p a).1 + n) ∨ P₂ ((p a).2 + n) := fun a ↦ by
    obtain ⟨h₁, h₂, _, hneq⟩ := hbp a
    have hIa := hI a; have hJa := hJ a
    have hT_eq : T₂ ((p a).2 + n) = T₁ ((p a).1 + n) := by
      simpa [show (p a).1 + n + (p a).2 - (p a).1 = (p a).2 + n by omega] using
        hT₂_shift a (x := (p a).1 + n) (by omega)
    by_cases hA : W₁[(p a).1 + n]'h₁ = T₁ ((p a).1 + n)
    · right
      exact ⟨by omega, h₂, fun hB ↦ hneq (hA.trans (hT_eq.symm.trans hB.symm))⟩
    · left
      exact ⟨by omega, h₁, hA⟩
  have hP₁_to_P₂ : ∀ (a : Fin 4) {x : ℕ}, P₁ x → x < (p a).1 + n →
      P₂ (x + (p a).2 - (p a).1) := fun a {x} hxP hlt ↦ by
    have hx_ge := hP₁_ge hxP
    obtain ⟨_, _, hne⟩ := hxP
    obtain ⟨_, h₂, _, _⟩ := hbp a
    have hIa := hI a; have hJa := hJ a
    have ht : x - (p a).1 < n := by omega
    have heq := branchPair_getElem_eq (hbp a) ht
    have h1 : (p a).1 + (x - (p a).1) = x := by omega
    have h2 : (p a).2 + (x - (p a).1) = x + (p a).2 - (p a).1 := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [show W₂[x + (p a).2 - (p a).1]'(by omega) = W₁[x]'(by omega) by
          simpa [h1, h2] using heq.symm,
      hT₂_shift a (by omega)]
    exact hne
  have hP₂_to_P₁ : ∀ (a : Fin 4) {y : ℕ}, P₂ y → y < (p a).2 + n →
      P₁ (y + (p a).1 - (p a).2) := fun a {y} hyP hlt ↦ by
    have hy_ge := hP₂_ge hyP
    obtain ⟨_, _, hne⟩ := hyP
    obtain ⟨h₁, _, _, _⟩ := hbp a
    have hIa := hI a; have hJa := hJ a
    have ht : y - (p a).2 < n := by omega
    have heq := branchPair_getElem_eq (hbp a) ht
    have h1 : (p a).1 + (y - (p a).2) = y + (p a).1 - (p a).2 := by omega
    have h2 : (p a).2 + (y - (p a).2) = y := by omega
    refine ⟨by omega, by omega, ?_⟩
    have hshift_back : T₁ (y + (p a).1 - (p a).2) = T₂ y := by
      have hs' := hT₂_shift a (x := y + (p a).1 - (p a).2) (by omega)
      rw [show y + (p a).1 - (p a).2 + (p a).2 - (p a).1 = y by omega] at hs'
      exact hs'.symm
    rw [show W₁[y + (p a).1 - (p a).2]'(by omega) = W₂[y]'(by omega) by
          simpa [h1, h2] using heq,
      hshift_back]
    exact hne
  -- Step 5: Derive a pigeonhole contradiction from 4 branching pairs into 3 options.
  by_cases hex₁ : ∃ x, P₁ x
  · by_cases hex₂ : ∃ y, P₂ y
    · let X : ℕ := Nat.find hex₁
      let Y : ℕ := Nat.find hex₂
      have hX_spec : P₁ X := Nat.find_spec hex₁
      have hY_spec : P₂ Y := Nat.find_spec hex₂
      have hX_ge : I₀ + n ≤ X := hP₁_ge hX_spec
      have hY_ge : J₀ + n ≤ Y := hP₂_ge hY_spec
      have htri : ∀ a : Fin 4,
          (Y : ℤ) - (X : ℤ) = s a ∨ X = (p a).1 + n ∨ Y = (p a).2 + n := fun a ↦ by
        have hIa := hI a; have hJa := hJ a
        by_cases hXlt : X < (p a).1 + n
        · have hYle : Y ≤ X + (p a).2 - (p a).1 :=
            Nat.find_min' hex₂ (hP₁_to_P₂ a hX_spec hXlt)
          have hYlt : Y < (p a).2 + n := by omega
          have hXle : X ≤ Y + (p a).1 - (p a).2 :=
            Nat.find_min' hex₁ (hP₂_to_P₁ a hY_spec hYlt)
          left; dsimp only [s]; omega
        · by_cases hYlt : Y < (p a).2 + n
          · have hXle : X ≤ Y + (p a).1 - (p a).2 :=
              Nat.find_min' hex₁ (hP₂_to_P₁ a hY_spec hYlt)
            omega
          · rcases hP_or a with hPa | hPa
            · have hle : X ≤ (p a).1 + n := Nat.find_min' hex₁ hPa
              exact Or.inr (Or.inl (by omega))
            · have hle : Y ≤ (p a).2 + n := Nat.find_min' hex₂ hPa
              exact Or.inr (Or.inr (by omega))
      let tag : Fin 4 → Fin 3 := fun a ↦
        if (Y : ℤ) - (X : ℤ) = s a then 0 else if X = (p a).1 + n then 1 else 2
      obtain ⟨a, b, hab, htag⟩ := Fintype.exists_ne_map_eq_of_card_lt tag (by decide)
      let tagVal : Fin 4 → Fin 3 := tag
      have htag_eq : tagVal a = tagVal b := htag
      by_cases hs_a : (Y : ℤ) - (X : ℤ) = s a
      · have hta : tagVal a = 0 := by dsimp only [tagVal, tag]; rw [ite_eq_left hs_a]
        by_cases hs_b : (Y : ℤ) - (X : ℤ) = s b
        · exact hab (hs_inj (hs_a.symm.trans hs_b))
        · have htb : tagVal b ≠ 0 := by
            dsimp only [tagVal, tag]; rw [ite_eq_right hs_b]; split_ifs <;> decide
          exact htb (htag_eq.symm.trans hta)
      · by_cases hs_b : (Y : ℤ) - (X : ℤ) = s b
        · have htb : tagVal b = 0 := by dsimp only [tagVal, tag]; rw [ite_eq_left hs_b]
          have hta : tagVal a ≠ 0 := by
            dsimp only [tagVal, tag]; rw [ite_eq_right hs_a]; split_ifs <;> decide
          exact hta (htag_eq.trans htb)
        · by_cases hx_a : X = (p a).1 + n
          · have hta : tagVal a = 1 := by
              dsimp only [tagVal, tag]; rw [ite_eq_right hs_a, ite_eq_left hx_a]
            by_cases hx_b : X = (p b).1 + n
            · have hpab : (p a).1 = (p b).1 := by omega
              exact hab (hi_inj hpab)
            · have htb : tagVal b = 2 := by
                dsimp only [tagVal, tag]; rw [ite_eq_right hs_b, ite_eq_right hx_b]
              exact absurd (hta.symm.trans (htag_eq.trans htb)) (by decide)
          · have hta : tagVal a = 2 := by
              dsimp only [tagVal, tag]; rw [ite_eq_right hs_a, ite_eq_right hx_a]
            by_cases hx_b : X = (p b).1 + n
            · have htb : tagVal b = 1 := by
                dsimp only [tagVal, tag]; rw [ite_eq_right hs_b, ite_eq_left hx_b]
              exact absurd (hta.symm.trans (htag_eq.trans htb)) (by decide)
            · have hy_a : Y = (p a).2 + n :=
                ((htri a).resolve_left hs_a).resolve_left hx_a
              have hy_b : Y = (p b).2 + n :=
                ((htri b).resolve_left hs_b).resolve_left hx_b
              have hpab : (p a).2 = (p b).2 := by omega
              exact hab (hj_inj hpab)
    · push Not at hex₂
      have hmin0 : P₁ ((p 0).1 + n) := (hP_or 0).resolve_right (hex₂ _)
      have hmin1 : P₁ ((p 1).1 + n) := (hP_or 1).resolve_right (hex₂ _)
      let X : ℕ := Nat.find hex₁
      have hX0 : X = (p 0).1 + n := by
        have hle := Nat.find_min' hex₁ hmin0
        by_contra hne
        exact hex₂ _ (hP₁_to_P₂ 0 (Nat.find_spec hex₁) (by omega))
      have hX1 : X = (p 1).1 + n := by
        have hle := Nat.find_min' hex₁ hmin1
        by_contra hne
        exact hex₂ _ (hP₁_to_P₂ 1 (Nat.find_spec hex₁) (by omega))
      exact absurd (hi_inj (by omega : (p 0).1 = (p 1).1)) (by decide)
  · push Not at hex₁
    have hex₂ : ∃ y, P₂ y := ⟨(p 0).2 + n, (hP_or 0).resolve_left (hex₁ _)⟩
    let Y : ℕ := Nat.find hex₂
    have hY0 : Y = (p 0).2 + n := by
      have hle := Nat.find_min' hex₂ ((hP_or 0).resolve_left (hex₁ _))
      by_contra hne
      exact hex₁ _ (hP₂_to_P₁ 0 (Nat.find_spec hex₂) (by omega))
    have hY1 : Y = (p 1).2 + n := by
      have hle := Nat.find_min' hex₂ ((hP_or 1).resolve_left (hex₁ _))
      by_contra hne
      exact hex₁ _ (hP₂_to_P₁ 1 (Nat.find_spec hex₂) (by omega))
    exact absurd (hj_inj (by omega : (p 0).2 = (p 1).2)) (by decide)

/-- **Local Fine–Wilf branching cell bound**: in any two words `W₁, W₂ : List Δ` and any cell
`[I₀, I₀ + L) × [J₀, J₀ + L)` with `1 ≤ L` and `7 * L ≤ n`, at most `3` distinct length-`n` words
`u` admit indices `(i, j)` in that cell forming a branching pair `IsBranchPair W₁ W₂ n i j` with
`(W₁.drop i).take n = u`. -/
theorem card_branching_cell_le_three (W₁ W₂ : List Δ) {I₀ J₀ L n : ℕ}
    (hL : 1 ≤ L) (hn : 7 * L ≤ n) (S : Finset (List Δ))
    (hS : ∀ u ∈ S, ∃ i j : ℕ, I₀ ≤ i ∧ i < I₀ + L ∧ J₀ ≤ j ∧ j < J₀ + L ∧
      IsBranchPair W₁ W₂ n i j ∧ (W₁.drop i).take n = u) :
    S.card ≤ 3 := by
  classical
  by_contra hgt
  have h4 : 4 ≤ S.card := by omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.le_card_iff_exists_subset_card.mp h4
  let eqv : Fin 4 ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  choose fi fj hfi_lo hfi_hi hfj_lo hfj_hi hfbp hfu using fun a : Fin 4 ↦
    hS (eqv a).val (hTS (eqv a).property)
  refine not_four_branchPairs_in_cell hL hn (fun a ↦ (fi a, fj a))
    (fun a ↦ ⟨hfi_lo a, hfi_hi a⟩) (fun a ↦ ⟨hfj_lo a, hfj_hi a⟩) hfbp ?_
  intro a b hab heq
  rw [hfu a, hfu b] at heq
  exact hab (eqv.injective (Subtype.ext heq))

end BranchingCell

/-! ### 2. Bounded Complexity First Differences for Uniform Morphisms and Automatic Sequences -/

section ComplexityBounds

private lemma exists_pow_between_local {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∃ m : ℕ, n ≤ k ^ m ∧ k ^ m ≤ k * n := by
  classical
  have hex : ∃ m : ℕ, n ≤ k ^ m :=
    ⟨n, Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hk n)⟩
  let m : ℕ := Nat.find hex
  have hm : n ≤ k ^ m := Nat.find_spec hex
  refine ⟨m, hm, ?_⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · rw [hm0, pow_zero]; nlinarith
  · have hlt : ¬ n ≤ k ^ (m - 1) := Nat.find_min hex (Nat.sub_lt hmpos zero_lt_one)
    have hm' : k ^ (m - 1) ≤ n := by omega
    rw [show m = (m - 1) + 1 by omega, pow_succ']
    exact Nat.mul_le_mul_left k hm'

private lemma getElem_coded_block_pair {k : ℕ} [NeZero k] {α Δ : Type*}
    {φ : UniformMorphism k α} {x₀ : α} (hk : 2 ≤ k) (hφ : φ.IsProlongable x₀)
    (τ : α → Δ) (m q t : ℕ) (ht : t < 2 * k ^ m) :
    (((φ.pow m).wordBlock (φ.fixedPoint x₀ q) ++
      (φ.pow m).wordBlock (φ.fixedPoint x₀ (q + 1))).map τ)[t]'(by simp; omega) =
      τ (φ.fixedPoint x₀ (k ^ m * q + t)) := by
  rw [List.getElem_map]
  congr 1
  have hlen : ((φ.pow m).wordBlock (φ.fixedPoint x₀ q)).length = k ^ m :=
    (φ.pow m).length_wordBlock _
  by_cases htk : t < k ^ m
  · rw [List.getElem_append_left (hlen.symm ▸ htk), (φ.pow m).getElem_wordBlock]
    exact (hφ.fixedPoint_pow_mul_add hk m q ⟨t, htk⟩).symm
  · have hle : ((φ.pow m).wordBlock (φ.fixedPoint x₀ q)).length ≤ t := by omega
    rw [List.getElem_append_right hle]
    simp only [hlen, (φ.pow m).getElem_wordBlock,
      ← hφ.fixedPoint_pow_mul_add hk m (q + 1) ⟨t - k ^ m, by omega⟩]
    exact congrArg (φ.fixedPoint x₀) (by
      have : k ^ m * (q + 1) = k ^ m * q + k ^ m := by ring
      omega)

/-- **Uniform right-special bound for coded uniform-morphism fixed points**: for `2 ≤ k`, any
prolongable `k`-uniform morphism `φ : TauCeti.UniformMorphism k α` over `[Finite α]`, and any
coding `τ : α → Δ`, the sequence `i ↦ τ (φ.fixedPoint x₀ i)` has uniformly bounded
`InfiniteWord.rightSpecialCount`. -/
theorem rightSpecialCount_bdd_of_uniformMorphism {k : ℕ} [NeZero k] {α Δ : Type*} [Finite α]
    (hk : 2 ≤ k) {φ : UniformMorphism k α} {x₀ : α} (hφ : φ.IsProlongable x₀) (τ : α → Δ) :
    ∃ B : ℕ, ∀ n : ℕ, rightSpecialCount (fun i ↦ τ (φ.fixedPoint x₀ i)) n ≤ B := by
  classical
  have := Fintype.ofFinite α
  let w : ℕ → Δ := fun i ↦ τ (φ.fixedPoint x₀ i)
  let B₀ : ℕ := max ((Fintype.card α) ^ 2 * k * 6 + 1) (588 * k ^ 2 * (Fintype.card α) ^ 4)
  refine ⟨B₀, fun n ↦ ?_⟩
  have hfin_lang : ∀ l : ℕ, (oneSidedLanguageOfLength w l).Finite := fun l ↦ by
    have himg : oneSidedLanguageOfLength w l =
        List.map τ '' oneSidedLanguageOfLength (φ.fixedPoint x₀) l :=
      oneSidedLanguageOfLength_comp (φ.fixedPoint x₀) τ l
    rw [himg]
    exact (oneSidedLanguageOfLength_finite (φ.fixedPoint x₀) l).image _
  have hfin_rs : (rightSpecialFactorsOfLength w n).Finite :=
    (hfin_lang n).subset (rightSpecialFactorsOfLength_subset w n)
  -- Step 1: Small lengths `n < 7` are bounded directly by linear subword complexity.
  by_cases hn7 : n < 7
  · have hsub : rightSpecialCount w n ≤ oneSidedComplexity w n :=
      Set.ncard_le_ncard (rightSpecialFactorsOfLength_subset w n) (hfin_lang n)
    have hmap : oneSidedComplexity w n ≤ oneSidedComplexity (φ.fixedPoint x₀) n :=
      oneSidedComplexity_map_le τ (φ.fixedPoint x₀) n
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [oneSidedComplexity_zero] at hsub
      have h1 : 1 ≤ (Fintype.card α) ^ 2 * k * 6 + 1 := Nat.le_add_left 1 _
      exact (hsub.trans h1).trans (le_max_left _ _)
    · have hlin := oneSidedComplexity_fixedPoint_le_mul hk hφ (Nat.pos_of_ne_zero hn0)
      have h6 : (Fintype.card α) ^ 2 * k * n ≤ (Fintype.card α) ^ 2 * k * 6 :=
        Nat.mul_le_mul_left _ (by omega)
      exact (hsub.trans (hmap.trans (hlin.trans (h6.trans (Nat.le_succ _))))).trans
        (le_max_left _ _)
  · -- Step 2: For `7 ≤ n`, bucket right-special factors into `L × L` cells inside block pairs.
    let L : ℕ := n / 7
    have hL1 : 1 ≤ L := by omega
    have h7L : 7 * L ≤ n := Nat.mul_div_le n 7
    have hn1_le : n + 1 ≤ 14 * L := by omega
    obtain ⟨m, hnm, hmk⟩ := exists_pow_between_local hk (by omega : 1 ≤ n + 1)
    have hkm_pos : 0 < k ^ m := pow_pos (by omega) m
    have hkm_bound : k ^ m ≤ (14 * k) * L := by
      calc k ^ m ≤ k * (n + 1) := hmk
        _ ≤ k * (14 * L) := Nat.mul_le_mul_left k hn1_le
        _ = (14 * k) * L := by ring
    let W : α × α → List Δ := fun π ↦
      ((φ.pow m).wordBlock π.1 ++ (φ.pow m).wordBlock π.2).map τ
    have hW_len : ∀ π : α × α, (W π).length = 2 * k ^ m := fun π ↦ by simp [W, two_mul]
    have hslice_W : ∀ (i : ℕ),
        let q := i / k ^ m
        let r := i % k ^ m
        let π : α × α := (φ.fixedPoint x₀ q, φ.fixedPoint x₀ (q + 1))
        r < k ^ m ∧ r + n < (W π).length ∧
          ((W π).drop r).take n = infSlice w i n ∧
          (W π)[r + n]'(by rw [hW_len]; have := Nat.mod_lt i hkm_pos; omega) = w (i + n) := by
      intro i
      dsimp only
      set q := i / k ^ m
      set r := i % k ^ m
      have hr_lt : r < k ^ m := Nat.mod_lt i hkm_pos
      have hrn_lt : r + n < 2 * k ^ m := by omega
      have hdm : k ^ m * q + r = i := Nat.div_add_mod i (k ^ m)
      refine ⟨hr_lt, by rw [hW_len]; exact hrn_lt, ?_, ?_⟩
      · refine List.ext_getElem (by simp [hW_len]; omega) fun t ht _ ↦ ?_
        have htn : t < n := by simp [hW_len] at ht; omega
        rw [List.getElem_take, List.getElem_drop, getElem_infSlice,
          getElem_coded_block_pair hk hφ τ m q (r + t) (by omega)]
        exact congrArg w (by omega)
      · rw [getElem_coded_block_pair hk hφ τ m q (r + n) hrn_lt]
        exact congrArg w (by omega)
    let S : Finset (List Δ) := hfin_rs.toFinset
    let Bucket := (α × α) × (α × α) × Fin (14 * k) × Fin (14 * k)
    have hex_witness : ∀ u ∈ S, ∃ (b : Bucket) (i₁ i₂ : ℕ),
        b.2.2.1.val * L ≤ i₁ ∧ i₁ < b.2.2.1.val * L + L ∧
        b.2.2.2.val * L ≤ i₂ ∧ i₂ < b.2.2.2.val * L + L ∧
        IsBranchPair (W b.1) (W b.2.1) n i₁ i₂ ∧
        ((W b.1).drop i₁).take n = u := by
      intro u huS
      obtain ⟨hu_len, a, c, hac, hua, huc⟩ :=
        mem_rightSpecialFactorsOfLength_iff_length.mp (hfin_rs.mem_toFinset.mp huS)
      obtain ⟨idx₁, hidx₁⟩ := mem_oneSidedWordFactors_iff.mp hua
      obtain ⟨idx₂, hidx₂⟩ := mem_oneSidedWordFactors_iff.mp huc
      rw [List.length_append, hu_len, List.length_singleton, infSlice_add w _ n 1,
        infSlice_one] at hidx₁ hidx₂
      obtain ⟨hslice₁, hlast₁⟩ := List.append_inj hidx₁ (by simp [hu_len])
      obtain ⟨hslice₂, hlast₂⟩ := List.append_inj hidx₂ (by simp [hu_len])
      simp only [List.cons.injEq, and_true] at hlast₁ hlast₂
      obtain ⟨hr₁, hlen₁, htake₁, hget₁⟩ := hslice_W idx₁
      obtain ⟨hr₂, hlen₂, htake₂, hget₂⟩ := hslice_W idx₂
      set r₁ := idx₁ % k ^ m
      set r₂ := idx₂ % k ^ m
      set π₁ : α × α := (φ.fixedPoint x₀ (idx₁ / k ^ m), φ.fixedPoint x₀ (idx₁ / k ^ m + 1))
      set π₂ : α × α := (φ.fixedPoint x₀ (idx₂ / k ^ m), φ.fixedPoint x₀ (idx₂ / k ^ m + 1))
      have hdiv₁ : r₁ / L < 14 * k :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (hr₁.trans_le hkm_bound)
      have hdiv₂ : r₂ / L < 14 * k :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (hr₂.trans_le hkm_bound)
      have hbp : IsBranchPair (W π₁) (W π₂) n r₁ r₂ :=
        ⟨hlen₁, hlen₂, (htake₁.trans hslice₁).trans (htake₂.trans hslice₂).symm,
          by rw [hget₁, hlast₁, hget₂, hlast₂]; exact hac⟩
      have hdm₁ := Nat.div_add_mod r₁ L
      have hmod₁ := Nat.mod_lt r₁ (by omega : 0 < L)
      have hdm₂ := Nat.div_add_mod r₂ L
      have hmod₂ := Nat.mod_lt r₂ (by omega : 0 < L)
      refine ⟨(π₁, π₂, ⟨r₁ / L, hdiv₁⟩, ⟨r₂ / L, hdiv₂⟩), r₁, r₂, ?_, ?_, ?_, ?_, hbp,
        htake₁.trans hslice₁⟩
      · dsimp only; rw [Nat.mul_comm] at hdm₁; omega
      · dsimp only; rw [Nat.mul_comm] at hdm₁; omega
      · dsimp only; rw [Nat.mul_comm] at hdm₂; omega
      · dsimp only; rw [Nat.mul_comm] at hdm₂; omega
    choose bucketOf i₁Of i₂Of hi₁_lo hi₁_hi hi₂_lo hi₂_hi hbpOf huOf using
      fun u : S ↦ hex_witness u.val u.property
    let f : List Δ → Bucket := fun u ↦
      if h : u ∈ S then bucketOf ⟨u, h⟩
      else ((x₀, x₀), (x₀, x₀), ⟨0, by omega⟩, ⟨0, by omega⟩)
    have hcard_eq := Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ)
      (f := f) (fun _ _ ↦ Finset.mem_univ _)
    have hfib_le : ∀ b : Bucket, (S.filter fun u ↦ f u = b).card ≤ 3 := fun b ↦ by
      refine card_branching_cell_le_three (W b.1) (W b.2.1)
        (I₀ := b.2.2.1.val * L) (J₀ := b.2.2.2.val * L) hL1 h7L _ ?_
      intro u hu_filt
      obtain ⟨huS, hfb⟩ := Finset.mem_filter.mp hu_filt
      have hfb' : bucketOf ⟨u, huS⟩ = b := by simpa [f, huS] using hfb
      subst hfb'
      exact ⟨i₁Of ⟨u, huS⟩, i₂Of ⟨u, huS⟩, hi₁_lo ⟨u, huS⟩, hi₁_hi ⟨u, huS⟩,
        hi₂_lo ⟨u, huS⟩, hi₂_hi ⟨u, huS⟩, hbpOf ⟨u, huS⟩, huOf ⟨u, huS⟩⟩
    have hsum_le : S.card ≤ ∑ _b : Bucket, 3 := by
      rw [hcard_eq]
      exact Finset.sum_le_sum fun b _ ↦ hfib_le b
    have hB_card : (∑ _b : Bucket, 3) = 588 * k ^ 2 * (Fintype.card α) ^ 4 := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Bucket, Fintype.card_prod,
        Fintype.card_fin]
      ring
    rw [rightSpecialCount_def, Set.ncard_eq_toFinset_card _ hfin_rs]
    exact (hsum_le.trans_eq hB_card).trans (le_max_right _ _)

private lemma isEventuallyPeriodicOneSided_of_isAutomatic_one_local {Δ : Type*} {a : ℕ → Δ}
    (ha : IsAutomatic 1 a) : IsEventuallyPeriodicOneSided a := by
  obtain ⟨σ, _, M, hM⟩ := isAutomatic_iff.mp ha
  let step0 : σ → σ := fun s ↦ M.step s 0
  have heval : ∀ t : ℕ, a t = M.output (step0^[t] M.start) := fun t ↦ by
    have hdig : (Nat.digits 1 t).map (Fin.ofNat 1) = List.replicate t (0 : Fin 1) := by
      simp [Nat.digits_one]
    rw [hM t, hdig, DFAO.eval_eq_evalFrom]
    congr 1
    suffices h : ∀ (q : σ) (n : ℕ), M.evalFrom q (List.replicate n (0 : Fin 1)) = step0^[n] q from
      h M.start t
    intro q n; induction n generalizing q with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, DFAO.evalFrom_cons, ih, Function.iterate_succ_apply]
  have hnotinj : ¬ Function.Injective (fun t : ℕ ↦ step0^[t] M.start) := fun hinj ↦ by
    have : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  rw [Function.Injective] at hnotinj; push Not at hnotinj
  obtain ⟨t₁, t₂, heq, hne⟩ := hnotinj
  obtain ⟨u, v, huv, heq'⟩ : ∃ u v : ℕ, u < v ∧ step0^[u] M.start = step0^[v] M.start := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨t₁, t₂, hlt, heq⟩
    · exact ⟨t₂, t₁, hgt, heq.symm⟩
  refine ⟨v - u, by omega, u, fun i hi ↦ ?_⟩
  rw [heval (i + (v - u)), heval i]; congr 1
  rw [show i + (v - u) = (i - u) + v by omega, Function.iterate_add_apply, ← heq',
    ← Function.iterate_add_apply, show (i - u) + u = i by omega]

/-- **Cobham–Cassaigne theorem for automatic sequences**: for every nonzero base `k` and every
`k`-automatic sequence `a : ℕ → Δ`, the first difference of its factor complexity
`oneSidedComplexity a (n + 1) - oneSidedComplexity a n` is uniformly bounded across all `n : ℕ`. -/
theorem oneSidedComplexity_sub_bdd_of_isAutomatic {k : ℕ} [NeZero k] {Δ : Type*} {a : ℕ → Δ}
    (ha : IsAutomatic k a) :
    ∃ B : ℕ, ∀ n : ℕ, oneSidedComplexity a (n + 1) - oneSidedComplexity a n ≤ B := by
  classical
  have hfin_range : (Set.range a).Finite := ha.finite_range
  obtain rfl | hk : k = 1 ∨ 2 ≤ k := by have := NeZero.ne k; omega
  · -- Step 1: When `k = 1`, `a` is eventually periodic, so `oneSidedComplexity a` is bounded.
    obtain ⟨p, hp, N, hper⟩ := isEventuallyPeriodicOneSided_of_isAutomatic_one_local ha
    refine ⟨N + p, fun n ↦ ?_⟩
    have hstep : ∀ i ≥ N, ∀ q m : ℕ, infSlice a (i + q * p) m = infSlice a i m := by
      intro i hi q m; induction q with
      | zero => simp
      | succ q ih =>
        refine (List.ext_getElem (by simp) fun j _ _ ↦ ?_).trans ih
        simp only [getElem_infSlice]
        rw [show i + (q + 1) * p + j = (i + q * p + j) + p by ring, hper _ (by omega)]
    have hsub : oneSidedLanguageOfLength a (n + 1) ⊆
        Set.range (fun j : Fin (N + p) ↦ infSlice a j (n + 1)) := by
      rintro _ ⟨i, rfl⟩
      by_cases hi : i < N
      · exact ⟨⟨i, by omega⟩, rfl⟩
      · let r : ℕ := N + (i - N) % p
        have hr : r < N + p := by have := Nat.mod_lt (i - N) hp; omega
        have hdm := Nat.div_add_mod (i - N) p
        have hdec : i = r + ((i - N) / p) * p := by
          rw [Nat.mul_comm] at hdm; dsimp only [r]; omega
        exact ⟨⟨r, hr⟩, by
          dsimp only
          conv_rhs => rw [hdec]
          exact (hstep r (by omega) ((i - N) / p) (n + 1)).symm⟩
    have hcard : oneSidedComplexity a (n + 1) ≤ N + p := by
      rw [oneSidedComplexity_def]
      exact (Set.ncard_le_ncard hsub (Set.finite_range _)).trans
        (by rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans_eq (by simp))
    omega
  · -- Step 2: For `2 ≤ k`, apply Cobham's theorem on `Set.range a` and Cassaigne's bound.
    obtain ⟨α, hfinα, φ, x₀, τ, hφ, hτ⟩ := ha.exists_uniformMorphism hk
    let aSub : ℕ → Set.range a := fun i ↦ ⟨a i, i, rfl⟩
    have hcomp : ∀ m : ℕ, oneSidedComplexity a m = oneSidedComplexity aSub m :=
      oneSidedComplexity_comp_of_injective aSub Subtype.val_injective
    let τSub : α → Set.range a := fun x ↦
      if hx : τ x ∈ Set.range a then ⟨τ x, hx⟩ else ⟨a 0, 0, rfl⟩
    have haSub_eq : aSub = fun i ↦ τSub (φ.fixedPoint x₀ i) := by
      funext i
      apply Subtype.ext
      have hmem : τ (φ.fixedPoint x₀ i) ∈ Set.range a := ⟨i, hτ i⟩
      simp only [aSub, τSub, hmem, ↓reduceDIte, hτ i]
    have hFiniteα : Finite α := @Finite.of_fintype α hfinα
    obtain ⟨B_rs, hB_rs⟩ := @rightSpecialCount_bdd_of_uniformMorphism k _ α (Set.range a)
      hFiniteα hk φ x₀ hφ τSub
    have hFintypeRange : Fintype (Set.range a) := hfin_range.fintype
    refine ⟨(@Fintype.card (Set.range a) hFintypeRange - 1) * B_rs, fun n ↦ ?_⟩
    rw [hcomp (n + 1), hcomp n]
    have hle := @oneSidedComplexity_succ_le_add_mul_rightSpecialCount (Set.range a)
      hFintypeRange aSub n
    have hrs : rightSpecialCount aSub n ≤ B_rs := by rw [haSub_eq]; exact hB_rs n
    have hmul : (@Fintype.card (Set.range a) hFintypeRange - 1) * rightSpecialCount aSub n ≤
        (@Fintype.card (Set.range a) hFintypeRange - 1) * B_rs :=
      Nat.mul_le_mul_left _ hrs
    omega

/-- Discrete-derivative formulation of `oneSidedComplexity_sub_bdd_of_isAutomatic`. -/
theorem discreteDeriv_oneSidedComplexity_bdd_of_isAutomatic {k : ℕ} [NeZero k] {Δ : Type*}
    {a : ℕ → Δ} (ha : IsAutomatic k a) :
    ∃ B : ℕ, ∀ n : ℕ, discreteDeriv (oneSidedComplexity a) n ≤ B := by
  obtain ⟨B, hB⟩ := oneSidedComplexity_sub_bdd_of_isAutomatic ha
  exact ⟨B, fun n ↦ by rw [discreteDeriv_apply]; exact hB n⟩

end ComplexityBounds

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The Thue–Morse word has uniformly bounded subword-complexity first differences. -/
theorem exists_complexity_diff_bdd_thueMorse :
    ∃ B : ℕ, ∀ n : ℕ,
      oneSidedComplexity thueMorse (n + 1) - oneSidedComplexity thueMorse n ≤ B :=
  oneSidedComplexity_sub_bdd_of_isAutomatic isAutomatic_thueMorse

/-- Sharpness witness: the non-automatic binary universal word has unbounded complexity first
differences `oneSidedComplexity binaryUniversalWord (n + 1) -
oneSidedComplexity binaryUniversalWord n = 2 ^ n`. -/
theorem not_bdd_complexity_diff_binaryUniversalWord :
    ¬ ∃ B : ℕ, ∀ n : ℕ,
      oneSidedComplexity binaryUniversalWord (n + 1) -
        oneSidedComplexity binaryUniversalWord n ≤ B := by
  rintro ⟨B, hB⟩
  have hspec := hB (B + 1)
  rw [oneSidedComplexity_binaryUniversalWord, oneSidedComplexity_binaryUniversalWord,
    pow_succ, show 2 ^ (B + 1) * 2 - 2 ^ (B + 1) = 2 ^ (B + 1) by omega] at hspec
  have hlt : B + 1 < 2 ^ (B + 1) := Nat.lt_two_pow_self
  omega

end Witnesses

end Computability.AutomaticSequence
