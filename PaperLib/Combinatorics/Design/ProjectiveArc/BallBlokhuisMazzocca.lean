module

public import PaperLib.Combinatorics.Design.ProjectiveArc.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import PaperLib.Combinatorics.Design.ProjectiveArc.Barlotti
import PaperLib.Combinatorics.Design.ProjectiveArc.Denniston
import PaperLib.Combinatorics.Design.ProjectiveArc.MaximalArcPoly
import PaperLib.Combinatorics.Design.ProjectiveArc.PlanarIncidence
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# The Ball–Blokhuis–Mazzocca Theorem and Planar Maximal-Arc Classification

This module proves the **Ball–Blokhuis–Mazzocca theorem** (1997) ruling out nontrivial maximal arcs
in Desarguesian projective planes `PG(2, q) = ℙ F (Fin 3 → F)` of odd order under standard Lean
axioms, establishes its elementary base cases and hypothesis-sharpness witnesses, and combines it
with Barlotti's (1956) and Denniston's (1969) theorems to obtain the complete classification of
nontrivial maximal planar arcs and the non-power-of-two upper bound on `maxProjectiveArcSize F 3 s`:

1. **Elementary special cases and boundary arcs under standard Lean axioms**:
   * *Bose's hyperoval theorem (`s = 0`)*: `not_isMaximalProjectiveArc_fin_three_of_odd_zero` and
     the full characteristic-`2` characterization `exists_isMaximalProjectiveArc_fin_three_zero_iff`
     (`(∃ K, IsMaximalProjectiveArc F K 0) ↔ ringChar F = 2`).
   * *Prime-order planes*: `not_isMaximalProjectiveArc_fin_three_of_prime_card` proves via point
     deletion and Barlotti's divisibility theorem that no nontrivial maximal arc (`0 < s` and
     `s + 2 < Nat.card F`) exists when `(Nat.card F).Prime`.
   * *Upper-boundary trivial maximal arcs and overflow*:
     `isMaximalProjectiveArc_compl_of_isProjectiveHyperplane_fin_three` (`s = q - 2`, affine plane
     complement), `isMaximalProjectiveArc_univ_fin_three` (`s = q - 1`, whole plane), and
     `maxProjectiveArcSize_fin_three_eq_zero_of_le` (`s ≥ q`).
   * *Hypothesis-sharpness witnesses*: `exists_isMaximalProjectiveArc_zmod_three_one` (sharpness of
     `s + 2 < Nat.card F` at `F = ZMod 3, s = 1`) and
     `exists_isMaximalProjectiveArc_char_two_sharpness` (sharpness of `ringChar F ≠ 2` at
     `F = GaloisField 2 3, s = 2`).
2. **Ball–Blokhuis–Mazzocca theorem and classification corollaries under standard Lean axioms**:
   * `not_isMaximalProjectiveArc_fin_three_of_ringChar_ne_two`: nonexistence of nontrivial maximal
     arcs in `ℙ F (Fin 3 → F)` whenever `ringChar F ≠ 2`, `0 < s`, and `s + 2 < Nat.card F` (Ball,
     Blokhuis, and Mazzocca, *Combinatorica* 17(1), 31–41, 1997; Ball and Blokhuis, *Proc. Amer.
     Math. Soc.* 126(11), 3377–3380, 1998).
   * `not_isMaximalProjectiveArc_fin_three_of_odd_of_lt`: nonexistence for all `s + 2 < q` when
     `Odd q`.
   * `maxProjectiveArcSize_le_of_not_exists_pow_two`: whenever `0 < s < q - 2` and `(s + 2, q)` is
     not of the form `(2 ^ e, 2 ^ h)`, `maxProjectiveArcSize F 3 s ≤ (s + 1) * (q + 1) - 1`.
   * `exists_isMaximalProjectiveArc_fin_three_iff_exists_pow_two`: complete classification of
     nontrivial maximal arcs (`0 < s < q - 2`) in `PG(2, q)`.
   * `mult_le_one_of_isProjectiveMultiArc_fin_three`,
     `isProjectiveArc_of_isProjectiveMultiArc_fin_three`,
     `card_le_of_isProjectiveMultiArc_fin_three_of_not_exists_pow_two`: multiplicity-one reduction
     and Barlotti–Ball–Blokhuis–Mazzocca upper bound for planar `(n, r)`-multi-arcs.

## Main results

* `PaperLib.Projectivization.not_isMaximalProjectiveArc_fin_three_of_odd_zero`,
  `PaperLib.Projectivization.exists_isMaximalProjectiveArc_fin_three_zero_iff`: Bose's theorem
  (`s = 0`) and hyperoval existence equivalence under standard Lean axioms.
* `PaperLib.Projectivization.not_isMaximalProjectiveArc_fin_three_of_prime_card`: nonexistence of
  nontrivial maximal arcs over prime fields under standard Lean axioms.
* `PaperLib.Projectivization.isMaximalProjectiveArc_compl_of_isProjectiveHyperplane_fin_three`,
  `PaperLib.Projectivization.isMaximalProjectiveArc_univ_fin_three`,
  `PaperLib.Projectivization.maxProjectiveArcSize_fin_three_eq_zero_of_le`: boundary maximal arcs
  at `s = q - 2`, `s = q - 1`, and vanishing above `q - 1` under standard Lean axioms.
* `PaperLib.Projectivization.exists_isMaximalProjectiveArc_zmod_three_one`,
  `PaperLib.Projectivization.exists_isMaximalProjectiveArc_char_two_sharpness`:
  hypothesis-sharpness witnesses under standard Lean axioms.
* `PaperLib.Projectivization.not_isMaximalProjectiveArc_fin_three_of_ringChar_ne_two`: the
  Ball–Blokhuis–Mazzocca (1997) nonexistence theorem under standard Lean axioms.
* `PaperLib.Projectivization.not_isMaximalProjectiveArc_fin_three_of_odd_of_lt`,
  `PaperLib.Projectivization.maxProjectiveArcSize_le_of_not_exists_pow_two`,
  `PaperLib.Projectivization.exists_isMaximalProjectiveArc_fin_three_iff_exists_pow_two`:
  odd-order nonexistence, extremal size bound, and complete power-of-two classification under
  standard Lean axioms.
* `PaperLib.Projectivization.mult_le_one_of_isProjectiveMultiArc_fin_three`,
  `PaperLib.Projectivization.isProjectiveArc_of_isProjectiveMultiArc_fin_three`,
  `PaperLib.Projectivization.card_le_of_isProjectiveMultiArc_fin_three_of_not_exists_pow_two`:
  multiplicity-one reduction and Barlotti–Ball–Blokhuis–Mazzocca bound for planar
  `(n, r)`-multi-arcs under standard Lean axioms.

## References

* S. Ball, A. Blokhuis, and F. Mazzocca, *Maximal arcs in Desarguesian planes of odd order do not
  exist*, Combinatorica **17** (1997), no. 1, 31–41, `doi:10.1007/bf01196129`.
* S. Ball and A. Blokhuis, *An easier proof of the maximal arcs conjecture*, Proc. Amer. Math.
  Soc. **126** (1998), no. 11, 3377–3380, `doi:10.1090/s0002-9939-98-04653-x`.
* J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed., Oxford University
  Press, 1998, `doi:10.1093/oso/9780198502951.001.0001`.
* S. Ball, *Finite Geometry and Combinatorial Applications*, Cambridge University Press, 2015,
  `doi:10.1017/cbo9781316257449`.
* Tim L. Alderson, *When Arcs Extend Uniquely: A Higher-Dimensional Generalization of Barlotti's
  Result*, arXiv:2511.06193 (2025) (source licensed under CC BY 4.0).
-/

public section

open Projectivization
open scoped LinearAlgebra.Projectivization

namespace PaperLib.Projectivization

private theorem finite_subspace_fin_three (F : Type*) [Field F] [Finite F] :
    Finite (Projectivization.Subspace F (Fin 3 → F)) := by
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  exact Finite.of_injective
    (SetLike.coe : Projectivization.Subspace F (Fin 3 → F) → Set (ℙ F (Fin 3 → F)))
    SetLike.coe_injective

private theorem ringChar_ne_two_of_odd_card {F : Type*} [Field F] [Finite F]
    (hodd : Odd (Nat.card F)) : ringChar F ≠ 2 := by
  intro h2
  let instFin : Fintype F := Fintype.ofFinite F
  obtain ⟨n, -, hcard⟩ := FiniteField.card F (ringChar F)
  have hq : Nat.card F = 2 ^ (n : ℕ) := by
    rw [Nat.card_eq_fintype_card, hcard, h2]
  have heven : Even (Nat.card F) := by
    rw [hq]
    exact (Even.pow_of_ne_zero even_two n.ne_zero)
  exact (Nat.not_even_iff_odd.mpr hodd) heven

private theorem odd_card_of_ringChar_ne_two {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) : Odd (Nat.card F) := by
  let instFin : Fintype F := Fintype.ofFinite F
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hp_odd : Odd (ringChar F) := hp.odd_of_ne_two hchar
  rw [Nat.card_eq_fintype_card, hcard]
  exact hp_odd.pow

section StandardAxiomBaseCasesAndSharpness

/-- **Bose's theorem (1947)**: in `ℙ F (Fin 3 → F)` over a finite field `F` of odd order
(`Odd (Nat.card F)`), no hyperoval (maximal arc of defect `s = 0`, i.e., `(q + 2, 2)`-arc) exists.
Proved under standard Lean axioms by partitioning `K` along lines through an off-arc point. -/
theorem not_isMaximalProjectiveArc_fin_three_of_odd_zero {F : Type*} [Field F] [Finite F]
    (hodd : Odd (Nat.card F)) (K : Set (ℙ F (Fin 3 → F))) :
    ¬ IsMaximalProjectiveArc F K 0 := by
  classical
  intro hK
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  have hfin_sub : Finite (Projectivization.Subspace F (Fin 3 → F)) := finite_subspace_fin_three F
  let instSub : Fintype (Projectivization.Subspace F (Fin 3 → F)) := Fintype.ofFinite _
  have hK_iff := isProjectiveArc_iff.mp (isMaximalProjectiveArc_iff.mp hK)
  have hK_card : K.ncard = Nat.card F + 2 := by
    have := hK_iff.2.2.1
    omega
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have huniv : (Set.univ : Set (ℙ F (Fin 3 → F))).ncard = Nat.card F ^ 2 + Nat.card F + 1 :=
    ncard_univ_fin_three
  have hne_univ : K ≠ Set.univ := by
    intro heq
    rw [heq, huniv] at hK_card
    nlinarith
  obtain ⟨Q, hQK⟩ : ∃ Q : ℙ F (Fin 3 → F), Q ∉ K := by
    by_contra hall
    push Not at hall
    exact hne_univ (Set.eq_univ_of_forall hall)
  let hypsQ := Finset.univ.filter fun H : Projectivization.Subspace F (Fin 3 → F) ↦
    IsProjectiveHyperplane H ∧ Q ∈ H
  have hsum := sum_hyperplanes_through_inter_fin_three K hQK hypsQ (fun H ↦ by simp [hypsQ])
  have hdvd_sum : 2 ∣ ∑ H ∈ hypsQ, (K ∩ (H : Set (ℙ F (Fin 3 → F)))).ncard := by
    refine Finset.dvd_sum fun H hH ↦ ?_
    have hH' : IsProjectiveHyperplane H := (Finset.mem_filter.mp hH).2.1
    rcases ncard_inter_mem_zero_or_secant_of_isMaximalProjectiveArc_fin_three hK hH' with h0 | hs
    · rw [h0]
      exact dvd_zero 2
    · rw [hs]
  rw [hsum, hK_card] at hdvd_sum
  have hdvd_q : 2 ∣ Nat.card F := (Nat.dvd_add_self_right.mp hdvd_sum)
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd_q)

/-- **Bose–Denniston hyperoval existence equivalence**: in `ℙ F (Fin 3 → F)` over a finite field
`F`, a hyperoval (maximal arc of defect `s = 0`) exists if and only if `ringChar F = 2`. -/
theorem exists_isMaximalProjectiveArc_fin_three_zero_iff {F : Type*} [Field F] [Finite F] :
    (∃ K : Set (ℙ F (Fin 3 → F)), IsMaximalProjectiveArc F K 0) ↔ ringChar F = 2 := by
  constructor
  · rintro ⟨K, hK⟩
    by_contra hne
    exact not_isMaximalProjectiveArc_fin_three_of_odd_zero (odd_card_of_ringChar_ne_two hne) K hK
  · intro hchar2
    have hchar : CharP F 2 := ringChar.of_eq hchar2
    let instAlg : Algebra (ZMod 2) F := ZMod.algebra F 2
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    have hdim_pos : 1 ≤ Module.finrank (ZMod 2) F := by
      have hmod := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)
      rw [Nat.card_zmod] at hmod
      by_contra h0
      have hfr0 : Module.finrank (ZMod 2) F = 0 := by omega
      rw [hfr0, pow_zero] at hmod
      omega
    obtain ⟨θ, hθ⟩ := FiniteFieldIncidence.exists_trace_eq_one_zmod_two F
    obtain ⟨A, -, hA⟩ := FiniteFieldIncidence.exists_zmod_two_submodule_finrank (F := F) hdim_pos
    exact ⟨dennistonProjectiveArc θ A,
      isMaximalProjectiveArc_dennistonProjectiveArc hθ (by simpa using hA)⟩

/-- Over a finite field `F` of prime order (`(Nat.card F).Prime`), no nontrivial maximal arc
(`0 < s` and `s + 2 < Nat.card F`) exists in `ℙ F (Fin 3 → F)`. Proved under standard Lean axioms
via point deletion and Barlotti's divisibility theorem. -/
theorem not_isMaximalProjectiveArc_fin_three_of_prime_card {F : Type*} [Field F] [Finite F]
    {s : ℕ} (hprime : (Nat.card F).Prime) (hs_pos : 0 < s) (hs_lt : s + 2 < Nat.card F)
    (K : Set (ℙ F (Fin 3 → F))) :
    ¬ IsMaximalProjectiveArc F K s := by
  intro hK
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  have hK_iff := isProjectiveArc_iff.mp (isMaximalProjectiveArc_iff.mp hK)
  have hK_pos : 0 < K.ncard := by
    rw [hK_iff.2.2.1]
    omega
  obtain ⟨P, hPK⟩ := (Set.ncard_pos (Set.toFinite K)).mp hK_pos
  have hsdiff := isProjectiveArc_sdiff_singleton_of_isMaximalProjectiveArc_fin_three hK hPK
  have hdvd := dvd_of_isProjectiveArc_fin_three hs_pos (by omega : s < Nat.card F - 2) hsdiff
  rcases hprime.eq_one_or_self_of_dvd (s + 2) hdvd with h1 | hq
  · omega
  · omega

/-- In `ℙ F (Fin 3 → F)` over any finite field `F`, the affine-plane complement `(H₀ : Set _)ᶜ` of
any hyperplane `H₀` is a maximal `(q ^ 2, q)`-arc of defect `s = Nat.card F - 2`. -/
theorem isMaximalProjectiveArc_compl_of_isProjectiveHyperplane_fin_three
    {F : Type*} [Field F] [Finite F] {H₀ : Projectivization.Subspace F (Fin 3 → F)}
    (hH₀ : IsProjectiveHyperplane H₀) :
    IsMaximalProjectiveArc F (H₀ : Set (ℙ F (Fin 3 → F)))ᶜ (Nat.card F - 2) := by
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have huniv := ncard_univ_fin_three (F := F)
  have hH₀_card := ncard_hyperplane_fin_three hH₀
  have hcompl_card : ((H₀ : Set (ℙ F (Fin 3 → F)))ᶜ).ncard = Nat.card F ^ 2 := by
    rw [Set.compl_eq_univ_sdiff, Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), huniv,
      hH₀_card]
    omega
  have hinter_ne : ∀ {H : Projectivization.Subspace F (Fin 3 → F)}, IsProjectiveHyperplane H →
    H ≠ H₀ →
      (((H₀ : Set (ℙ F (Fin 3 → F)))ᶜ) ∩ (H : Set (ℙ F (Fin 3 → F)))).ncard = Nat.card F := by
    intro H hH hne
    obtain ⟨Q, ⟨hQH, hQH₀⟩, hQuniq⟩ :=
      exists_unique_inter_of_isProjectiveHyperplane_ne_fin_three hH hH₀ hne
    have hset : ((H₀ : Set (ℙ F (Fin 3 → F)))ᶜ) ∩ (H : Set (ℙ F (Fin 3 → F))) =
        (H : Set (ℙ F (Fin 3 → F))) \ {Q} := by
      ext P
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, SetLike.mem_coe, Set.mem_sdiff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨hnotH₀, hPH⟩ ↦ ⟨hPH, fun hPQ ↦ hnotH₀ (hPQ ▸ hQH₀)⟩,
        fun ⟨hPH, hPQ⟩ ↦ ⟨fun hPH₀ ↦ hPQ (hQuniq P ⟨hPH, hPH₀⟩), hPH⟩⟩
    rw [hset, Set.ncard_sdiff (Set.singleton_subset_iff.mpr hQH) (Set.toFinite _),
      ncard_hyperplane_fin_three hH, Set.ncard_singleton, Nat.add_sub_cancel]
  have hex_ne : ∃ H : Projectivization.Subspace F (Fin 3 →
    F), IsProjectiveHyperplane H ∧ H ≠ H₀ := by
    by_contra hnone
    push Not at hnone
    have hsub : {H : Projectivization.Subspace F (Fin 3 → F) | IsProjectiveHyperplane H} ⊆ {H₀} :=
      fun H hH ↦ Set.mem_singleton_iff.mpr (hnone H hH)
    have hle := Set.ncard_le_ncard hsub (Set.finite_singleton H₀)
    rw [ncard_hyperplanes_fin_three, Set.ncard_singleton] at hle
    nlinarith
  obtain ⟨H₁, hH₁, hH₁_ne⟩ := hex_ne
  rw [isMaximalProjectiveArc_iff, isProjectiveArc_iff,
    show (Nat.card F - 2 + 1) * (Nat.card F + 1) + 3 - 2 = Nat.card F ^ 2 by
      obtain ⟨d, hd⟩ : ∃ d, Nat.card F = d + 2 := ⟨Nat.card F - 2, by omega⟩
      rw [Nat.add_sub_assoc (by omega : 2 ≤ 3), hd, show d + 2 - 2 = d by omega,
        show 3 - 2 = 1 by omega]
      ring,
    show 3 + (Nat.card F - 2) - 1 = Nat.card F by omega]
  have hdim_le : Module.finrank F (Fin 3 → F) - 1 ≤ Nat.card F := by
    rw [Module.finrank_fin_fun]
    omega
  refine ⟨hdim_le, by nlinarith, hcompl_card, ?_, ⟨H₁, hH₁, hinter_ne hH₁ hH₁_ne⟩⟩
  intro H hH
  by_cases hHH₀ : H = H₀
  · rw [hHH₀, Set.compl_inter_self, Set.ncard_empty]
    omega
  · rw [hinter_ne hH hHH₀]

/-- In `ℙ F (Fin 3 → F)` over any finite field `F`, the full plane `Set.univ` is a maximal
`(q ^ 2 + q + 1, q + 1)`-arc of defect `s = Nat.card F - 1`. -/
theorem isMaximalProjectiveArc_univ_fin_three {F : Type*} [Field F] [Finite F] :
    IsMaximalProjectiveArc F (Set.univ : Set (ℙ F (Fin 3 → F))) (Nat.card F - 1) := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hlt : Module.finrank F (⊥ : Projectivization.Subspace F (Fin 3 → F)).submodule <
      Module.finrank F (Fin 3 → F) := by
    rw [Subspace.submodule.map_bot, finrank_bot, Module.finrank_fin_fun]
    omega
  obtain ⟨H₀, -, hH₀⟩ := exists_hyperplane_le_of_finrank_lt hlt
  rw [isMaximalProjectiveArc_iff, isProjectiveArc_iff,
    show (Nat.card F - 1 + 1) * (Nat.card F + 1) + 3 - 2 =
      Nat.card F ^ 2 + Nat.card F + 1 by
      obtain ⟨d, hd⟩ : ∃ d, Nat.card F = d + 2 := ⟨Nat.card F - 2, by omega⟩
      rw [Nat.add_sub_assoc (by omega : 2 ≤ 3), hd, show d + 2 - 1 = d + 1 by omega,
        show 3 - 2 = 1 by omega]
      ring,
    show 3 + (Nat.card F - 1) - 1 = Nat.card F + 1 by omega]
  have hdim_le : Module.finrank F (Fin 3 → F) - 1 ≤ Nat.card F + 1 := by
    rw [Module.finrank_fin_fun]
    omega
  refine ⟨hdim_le, by nlinarith, ncard_univ_fin_three, ?_,
    ⟨H₀, hH₀, by rw [Set.univ_inter, ncard_hyperplane_fin_three hH₀]⟩⟩
  intro H hH
  rw [Set.univ_inter, ncard_hyperplane_fin_three hH]

/-- When `Nat.card F ≤ s`, no `(n, s + 2)`-arc exists in `ℙ F (Fin 3 → F)` because every line has
only `Nat.card F + 1 < s + 2` points, so `maxProjectiveArcSize F 3 s = 0`. -/
theorem maxProjectiveArcSize_fin_three_eq_zero_of_le {F : Type*} [Field F] [Finite F] {s : ℕ}
    (hs : Nat.card F ≤ s) :
    maxProjectiveArcSize F 3 s = 0 := by
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  rw [maxProjectiveArcSize_def]
  have hempty : {n : ℕ | ∃ K : Set (ℙ F (Fin 3 → F)),
      IsProjectiveArc K n (3 + s - 1) ∧ IsCompleteProjectiveArc K (3 + s - 1)} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro K hK _
    obtain ⟨H, hH, hsec⟩ := (isProjectiveArc_iff.mp hK).2.2.2.2
    have hle := Set.ncard_le_ncard
      (Set.inter_subset_right : K ∩ (H : Set (ℙ F (Fin 3 → F))) ⊆ (H : Set (ℙ F (Fin 3 → F))))
      (Set.toFinite (H : Set (ℙ F (Fin 3 → F))))
    rw [hsec, ncard_hyperplane_fin_three hH] at hle
    omega
  rw [hempty, sSup_empty, Nat.bot_eq_zero]

/-- **Sharpness of `s + 2 < Nat.card F` in the Ball–Blokhuis–Mazzocca theorem**: over `ZMod 3`
(`ringChar (ZMod 3) = 3 ≠ 2`), at the boundary `s = 1` where `s + 2 = 3 = Nat.card (ZMod 3)`, an
affine-plane complement forms a maximal `(9, 3)`-arc in `ℙ (ZMod 3) (Fin 3 → ZMod 3)`. -/
theorem exists_isMaximalProjectiveArc_zmod_three_one :
    ringChar (ZMod 3) ≠ 2 ∧ 0 < 1 ∧ 1 + 2 = Nat.card (ZMod 3) ∧
      ∃ K : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3)), IsMaximalProjectiveArc (ZMod 3) K 1 := by
  have hchar : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
  have hcard : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  have hlt :
      Module.finrank (ZMod 3) (⊥ : Projectivization.Subspace (ZMod 3) (Fin 3 → ZMod 3)).submodule <
        Module.finrank (ZMod 3) (Fin 3 → ZMod 3) := by
    rw [Subspace.submodule.map_bot, finrank_bot, Module.finrank_fin_fun]
    omega
  obtain ⟨H₀, -, hH₀⟩ := exists_hyperplane_le_of_finrank_lt hlt
  have hmax := isMaximalProjectiveArc_compl_of_isProjectiveHyperplane_fin_three hH₀
  rw [hcard] at hmax
  exact ⟨by omega, by omega, hcard.symm, ⟨(H₀ : Set _)ᶜ, hmax⟩⟩

/-- **Sharpness of `ringChar F ≠ 2` in the Ball–Blokhuis–Mazzocca theorem**: over `GaloisField 2 3`
(`ringChar = 2`, `Nat.card = 8`), at `s = 2` (`0 < 2` and `2 + 2 = 4 < 8`), Denniston's
construction yields a nontrivial maximal `(28, 4)`-arc. -/
theorem exists_isMaximalProjectiveArc_char_two_sharpness :
    ringChar (GaloisField 2 3) = 2 ∧ 0 < 2 ∧ 2 + 2 < Nat.card (GaloisField 2 3) ∧
      ∃ K : Set (ℙ (GaloisField 2 3) (Fin 3 → GaloisField 2 3)),
        IsMaximalProjectiveArc (GaloisField 2 3) K 2 := by
  have hchar : ringChar (GaloisField 2 3) = 2 := by
    have : CharP (GaloisField 2 3) 2 :=
      charP_of_injective_algebraMap' (ZMod 2) 2
    exact ringChar.eq (GaloisField 2 3) 2
  have hcard : Nat.card (GaloisField 2 3) = 8 := GaloisField.card 2 3 (by omega : 3 ≠ 0)
  exact ⟨hchar, by omega, by omega, exists_isMaximalProjectiveArc_galoisField_two_three⟩

end StandardAxiomBaseCasesAndSharpness

section BallBlokhuisMazzoccaProof

private noncomputable def evalInner {E : Type*} [CommRing E] (x : E) :
    Polynomial (Polynomial E) →+* Polynomial E :=
  Polynomial.mapRingHom (Polynomial.evalRingHom x)

private theorem evalInner_C {E : Type*} [CommRing E] (x : E) (g : Polynomial E) :
    evalInner x (Polynomial.C g) = Polynomial.C (g.eval x) :=
  Polynomial.map_C _

private theorem evalInner_X {E : Type*} [CommRing E] (x : E) :
    evalInner x Polynomial.X = Polynomial.X :=
  Polynomial.map_X _

private theorem coeff_evalInner {E : Type*} [CommRing E] (x : E)
    (Q : Polynomial (Polynomial E)) (k : ℕ) :
    (evalInner x Q).coeff k = (Q.coeff k).eval x :=
  Polynomial.coeff_map _ k

private noncomputable def derivInner {E : Type*} [CommRing E]
    (Q : Polynomial (Polynomial E)) : Polynomial (Polynomial E) :=
  Q.sum fun k c ↦ Polynomial.monomial k (Polynomial.derivative c)

private theorem coeff_derivInner {E : Type*} [CommRing E]
    (Q : Polynomial (Polynomial E)) (k : ℕ) :
    (derivInner Q).coeff k = Polynomial.derivative (Q.coeff k) := by
  dsimp only [derivInner]
  rw [Polynomial.coeff_sum, Polynomial.sum_def]
  have hterm : ∀ b : ℕ, ∀ c : Polynomial E,
      (Polynomial.monomial b (Polynomial.derivative c)).coeff k =
        if b = k then Polynomial.derivative c else 0 := fun b c ↦ by
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  simp_rw [hterm]
  by_cases hk : k ∈ Q.support
  · rw [Finset.sum_eq_single k (fun b _ hbk ↦ ite_eq_right hbk) (fun h' ↦ absurd hk h'),
      ite_eq_left rfl]
  · rw [Finset.sum_eq_zero (fun b hb ↦ ite_eq_right fun hbk : b = k ↦ hk (hbk ▸ hb)),
      Polynomial.notMem_support_iff.mp hk, map_zero]

private theorem derivInner_sub {E : Type*} [CommRing E]
    (Q₁ Q₂ : Polynomial (Polynomial E)) :
    derivInner (Q₁ - Q₂) = derivInner Q₁ - derivInner Q₂ := by
  ext k : 2
  rw [coeff_derivInner, Polynomial.coeff_sub, Polynomial.coeff_sub, coeff_derivInner,
    coeff_derivInner, map_sub]

private theorem derivInner_C {E : Type*} [CommRing E] (g : Polynomial E) :
    derivInner (Polynomial.C g) = Polynomial.C (Polynomial.derivative g) := by
  ext k : 2
  rw [coeff_derivInner, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs
  · rfl
  · exact map_zero Polynomial.derivative

private theorem derivInner_X {E : Type*} [CommRing E] :
    derivInner (Polynomial.X : Polynomial (Polynomial E)) = 0 := by
  ext k : 2
  rw [coeff_derivInner, Polynomial.coeff_zero, Polynomial.coeff_X]
  split_ifs
  · exact Polynomial.derivative_one
  · exact map_zero Polynomial.derivative

private theorem derivInner_mul {E : Type*} [CommRing E]
    (Q₁ Q₂ : Polynomial (Polynomial E)) :
    derivInner (Q₁ * Q₂) = derivInner Q₁ * Q₂ + Q₁ * derivInner Q₂ := by
  ext k : 2
  rw [coeff_derivInner, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Polynomial.derivative_mul, coeff_derivInner, coeff_derivInner]

private theorem derivInner_prod_eq_sum_erase {E : Type*} [CommRing E] [DecidableEq E]
    (A : Finset E) (g : E → Polynomial (Polynomial E))
    (hg : ∀ a ∈ A, derivInner (g a) = 1) :
    derivInner (∏ a ∈ A, g a) = ∑ a ∈ A, ∏ b ∈ A.erase a, g b := by
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    ext k : 2
    rw [coeff_derivInner, Polynomial.coeff_zero, Polynomial.coeff_one]
    split_ifs
    · exact Polynomial.derivative_one
    · exact map_zero Polynomial.derivative
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, derivInner_mul,
      hg a (Finset.mem_insert_self a s), one_mul,
      ih (fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)),
      Finset.sum_insert ha, Finset.erase_insert ha]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
    have herase : (insert a s).erase b = insert a (s.erase b) := by
      ext c
      simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hcb, hca⟩ ↦ hca.elim (fun h1 ↦ Or.inl h1) (fun h2 ↦ Or.inr ⟨hcb, h2⟩),
        fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hba.symm, Or.inl h1⟩)
          (fun ⟨hcb, hcs⟩ ↦ ⟨hcb, Or.inr hcs⟩)⟩
    rw [herase, Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]

private theorem poly_eval_sum {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private noncomputable def arcLoc {E : Type*} [CommRing E] (A : Finset E) : Polynomial E :=
  ∏ a ∈ A, (Polynomial.X - Polynomial.C a)

private noncomputable def arcP {E : Type*} [CommRing E] (A : Finset E) (q : ℕ) :
    Polynomial (Polynomial E) :=
  ∏ a ∈ A, (1 - Polynomial.C ((Polynomial.X - Polynomial.C a) ^ (q - 1)) * Polynomial.X)

private noncomputable def arcLam {E : Type*} [CommRing E] (q : ℕ) (a : E) :
    Polynomial (Polynomial E) :=
  Polynomial.C (Polynomial.X - Polynomial.C a) -
    Polynomial.C (Polynomial.X ^ q - Polynomial.C (a ^ q)) * Polynomial.X

private noncomputable def arcPsi {E : Type*} [CommRing E] (A : Finset E) (q : ℕ) :
    Polynomial (Polynomial E) :=
  ∏ a ∈ A, arcLam q a

private def secDirs {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (A : Finset E) (q : ℕ) (x : E) : Finset E :=
  (Finset.univ.filter fun u : E ↦ u ^ (q + 1) = 1).filter
    fun u ↦ (A.filter fun a : E ↦ (a - x) ^ (q - 1) = u).Nonempty

private theorem arcPsi_eq_and_arcP_coeff_zero {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p h e q n : ℕ} (hp : p.Prime) [CharP E p]
    (hq_pow : q = p ^ h) (hq2 : 2 ≤ q) (heven_q1 : Even (q - 1)) (hn_pow : n = p ^ e)
    (hcardE : Fintype.card E = q ^ 2) {A : Finset E}
    (hdir_in : ∀ x ∈ A, ∀ u ∈ Finset.univ.filter (fun u : E ↦ u ^ (q + 1) = 1),
      ((A.erase x).filter fun a : E ↦ (a - x) ^ (q - 1) = u).card = n - 1)
    (hdir_out : ∀ x : E, x ∉ A → ∀ u ∈ Finset.univ.filter (fun u : E ↦ u ^ (q + 1) = 1),
      (A.filter fun a : E ↦ (a - x) ^ (q - 1) = u).card = 0 ∨
      (A.filter fun a : E ↦ (a - x) ^ (q - 1) = u).card = n) :
    arcPsi A q = Polynomial.C (arcLoc A) * arcP A q ∧
      (∀ x ∈ A, evalInner x (arcP A q) = (1 - Polynomial.X ^ (q + 1)) ^ (n - 1)) ∧
      (∀ x : E, x ∉ A →
        evalInner x (arcP A q) =
          (∏ u ∈ secDirs A q x, (1 - Polynomial.C u * Polynomial.X)) ^ n) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ q → ¬ n ∣ k → (arcP A q).coeff k = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  let U : Finset E := Finset.univ.filter fun u : E ↦ u ^ (q + 1) = 1
  have hU_prod : (∏ u ∈ U, (1 - Polynomial.C u * Polynomial.X) : Polynomial E) =
      1 - Polynomial.X ^ (q + 1) := (card_unitCircle_and_prod hq2 hcardE).2
  have hsymm_pow : ∀ x a : E, (x - a) ^ (q - 1) = (a - x) ^ (q - 1) := fun x a ↦ by
    rw [← neg_sub a x, heven_q1.neg_pow]
  have hu_in_U : ∀ {x a : E}, a ≠ x → (a - x) ^ (q - 1) ∈ U := fun {x a} hne ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← pow_mul, show (q - 1) * (q + 1) = Fintype.card E - 1 by
      rw [hcardE]
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
      ring]
    exact FiniteField.pow_card_sub_one_eq_one (a - x) (sub_ne_zero.mpr hne)
  have hΛ_eq : ∀ a : E, arcLam q a =
      Polynomial.C (Polynomial.X - Polynomial.C a) *
        (1 - Polynomial.C ((Polynomial.X - Polynomial.C a) ^ (q - 1)) * Polynomial.X) := by
    intro a
    dsimp only [arcLam]
    rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, ← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ q)]
    have hfrob : ((Polynomial.X - Polynomial.C a : Polynomial E) ^ q) =
        Polynomial.X ^ q - Polynomial.C (a ^ q) := by
      rw [hq_pow, ← iterateFrobenius_def, map_sub, iterateFrobenius_def, iterateFrobenius_def,
        ← map_pow]
    rw [hfrob]
  have hΨ_eq : arcPsi A q = Polynomial.C (arcLoc A) * arcP A q := by
    dsimp only [arcPsi, arcLoc, arcP]
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ hΛ_eq a
  have heval_fac : ∀ (x a : E),
      evalInner x (1 - Polynomial.C ((Polynomial.X - Polynomial.C a) ^ (q - 1)) * Polynomial.X) =
        1 - Polynomial.C ((a - x) ^ (q - 1)) * Polynomial.X := by
    intro x a
    rw [map_sub, map_one, map_mul, evalInner_C, evalInner_X, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hsymm_pow]
  have heval_P_in : ∀ x ∈ A,
      evalInner x (arcP A q) = (1 - Polynomial.X ^ (q + 1)) ^ (n - 1) := by
    intro x hxA
    dsimp only [arcP]
    rw [map_prod, ← Finset.insert_erase hxA, Finset.prod_insert (Finset.notMem_erase x A),
      heval_fac, sub_self, zero_pow (by omega : q - 1 ≠ 0), map_zero, zero_mul, sub_zero,
      one_mul]
    have hprod_erase :
        ∏ a ∈ A.erase x,
          evalInner x
            (1 - Polynomial.C ((Polynomial.X - Polynomial.C a) ^ (q - 1)) * Polynomial.X) =
          ∏ a ∈ A.erase x, (1 - Polynomial.C ((a - x) ^ (q - 1)) * Polynomial.X) :=
      Finset.prod_congr rfl fun a _ ↦ heval_fac x a
    rw [hprod_erase]
    have hmaps : Set.MapsTo (fun a : E ↦ (a - x) ^ (q - 1)) (A.erase x) U :=
      fun a ha ↦ hu_in_U (Finset.mem_erase.mp ha).1
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    have hfib : ∀ u ∈ U,
        (∏ a ∈ (A.erase x).filter (fun a ↦ (a - x) ^ (q - 1) = u),
          (1 - Polynomial.C ((a - x) ^ (q - 1)) * Polynomial.X)) =
          (1 - Polynomial.C u * Polynomial.X) ^ (n - 1) := by
      intro u huU
      have hcongr :
          ∏ a ∈ (A.erase x).filter (fun a ↦ (a - x) ^ (q - 1) = u),
            (1 - Polynomial.C ((a - x) ^ (q - 1)) * Polynomial.X) =
          ∏ _a ∈ (A.erase x).filter (fun a ↦ (a - x) ^ (q - 1) = u),
            (1 - Polynomial.C u * Polynomial.X) :=
        Finset.prod_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
      rw [hcongr, Finset.prod_const, hdir_in x hxA u huU]
    rw [Finset.prod_congr rfl hfib, Finset.prod_pow, hU_prod]
  have heval_P_out : ∀ x : E, x ∉ A →
      evalInner x (arcP A q) =
        (∏ u ∈ secDirs A q x, (1 - Polynomial.C u * Polynomial.X)) ^ n := by
    intro x hxnotA
    dsimp only [arcP]
    rw [map_prod]
    have hcongr0 :
        ∏ a ∈ A,
          evalInner x
            (1 - Polynomial.C ((Polynomial.X - Polynomial.C a) ^ (q - 1)) * Polynomial.X) =
          ∏ a ∈ A, (1 - Polynomial.C ((a - x) ^ (q - 1)) * Polynomial.X) :=
      Finset.prod_congr rfl fun a _ ↦ heval_fac x a
    rw [hcongr0]
    have hmaps : Set.MapsTo (fun a : E ↦ (a - x) ^ (q - 1)) A U :=
      fun a ha ↦ hu_in_U (fun h0 ↦ hxnotA (h0 ▸ ha))
    rw [← Finset.prod_fiberwise_of_maps_to hmaps, ← Finset.prod_pow]
    have hsub : secDirs A q x ⊆ U := Finset.filter_subset _ _
    rw [← Finset.prod_sdiff hsub]
    have hsdiff1 : ∏ u ∈ U \ secDirs A q x,
        ∏ a ∈ A.filter (fun a ↦ (a - x) ^ (q - 1) = u),
          (1 - Polynomial.C ((a - x) ^ (q - 1)) * Polynomial.X) = 1 := by
      refine Finset.prod_eq_one fun u hu ↦ ?_
      have hnot_sec : u ∉ secDirs A q x := (Finset.mem_sdiff.mp hu).2
      have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
      have hnot_ne : ¬ (A.filter fun a ↦ (a - x) ^ (q - 1) = u).Nonempty :=
        fun hne ↦ hnot_sec (Finset.mem_filter.mpr ⟨huU, hne⟩)
      rw [Finset.not_nonempty_iff_eq_empty.mp hnot_ne, Finset.prod_empty]
    rw [hsdiff1, one_mul]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    have huU : u ∈ U := (Finset.mem_filter.mp hu).1
    have hne : (A.filter fun a ↦ (a - x) ^ (q - 1) = u).Nonempty :=
      (Finset.mem_filter.mp hu).2
    have hpos : 0 < (A.filter fun a ↦ (a - x) ^ (q - 1) = u).card := Finset.card_pos.mpr hne
    have hcard_n : (A.filter fun a ↦ (a - x) ^ (q - 1) = u).card = n :=
      (hdir_out x hxnotA u huU).resolve_left (by omega)
    have hcongr :
        ∏ a ∈ A.filter (fun a ↦ (a - x) ^ (q - 1) = u),
          (1 - Polynomial.C ((a - x) ^ (q - 1)) * Polynomial.X) =
        ∏ _a ∈ A.filter (fun a ↦ (a - x) ^ (q - 1) = u),
          (1 - Polynomial.C u * Polynomial.X) :=
      Finset.prod_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
    rw [hcongr, Finset.prod_const, hcard_n]
  refine ⟨hΨ_eq, heval_P_in, heval_P_out, fun k hk1 hkq hnk ↦ ?_⟩
  have hdeg_le : ((arcP A q).coeff k).natDegree ≤ k * (q - 1) := by
    dsimp only [arcP]
    refine natDegree_coeff_prod_one_sub_le A _ (q - 1) ?_ k
    intro a _
    refine Polynomial.natDegree_pow_le.trans ?_
    rw [Polynomial.natDegree_X_sub_C, mul_one]
  have hdeg_lt : ((arcP A q).coeff k).natDegree < Fintype.card E := by
    rw [hcardE]
    have h1 : k * (q - 1) ≤ q * (q - 1) := Nat.mul_le_mul_right (q - 1) hkq
    have h2 : q * (q - 1) < q ^ 2 := by
      zify [show 1 ≤ q by omega]
      nlinarith
    omega
  refine poly_eq_zero_of_natDegree_lt_card hdeg_lt fun x ↦ ?_
  rw [← coeff_evalInner]
  by_cases hxA : x ∈ A
  · rw [heval_P_in x hxA]
    exact coeff_one_sub_X_pow_pow_eq_zero hk1 hkq
  · rw [heval_P_out x hxA, hn_pow]
    exact coeff_pow_char_pow_eq_zero_of_not_dvd hp e _ (hn_pow ▸ hnk)

private theorem evalInner_derivInner_arcPsi {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p h e q n m : ℕ} (hp : p.Prime) [CharP E p]
    (hq_pow : q = p ^ h) (hh_pos : 1 ≤ h) (hq2 : 2 ≤ q) (heven_q1 : Even (q - 1))
    (hn_pow : n = p ^ e) (hn_pos : 1 ≤ n) (hmn : m * n = q) (hmq : m ≤ q)
    (hcardE : Fintype.card E = q ^ 2) {A : Finset E}
    (hA_mul : A.card = (q - m + 1) * n)
    (hdir_in : ∀ x ∈ A, ∀ u ∈ Finset.univ.filter (fun u : E ↦ u ^ (q + 1) = 1),
      ((A.erase x).filter fun a : E ↦ (a - x) ^ (q - 1) = u).card = n - 1)
    (hdir_out : ∀ x : E, x ∉ A → ∀ u ∈ Finset.univ.filter (fun u : E ↦ u ^ (q + 1) = 1),
      (A.filter fun a : E ↦ (a - x) ^ (q - 1) = u).card = 0 ∨
      (A.filter fun a : E ↦ (a - x) ^ (q - 1) = u).card = n) :
    ∀ x : E,
      evalInner x (derivInner (arcPsi A q)) =
        Polynomial.C ((Polynomial.derivative (arcLoc A)).eval x) *
          (1 - Polynomial.X ^ (q + 1)) ^ (n - 1) := by
  obtain ⟨hΨ_eq, _, heval_P_out, hP_coeff_zero⟩ :=
    arcPsi_eq_and_arcP_coeff_zero hp hq_pow hq2 heven_q1 hn_pow hcardE hdir_in hdir_out
  let U : Finset E := Finset.univ.filter fun u : E ↦ u ^ (q + 1) = 1
  obtain ⟨hU_card, hU_prod⟩ := card_unitCircle_and_prod hq2 hcardE
  change U.card = q + 1 at hU_card
  change (∏ u ∈ U, (1 - Polynomial.C u * Polynomial.X) : Polynomial E) =
    1 - Polynomial.X ^ (q + 1) at hU_prod
  have hsymm_pow : ∀ x a : E, (x - a) ^ (q - 1) = (a - x) ^ (q - 1) := fun x a ↦ by
    rw [← neg_sub a x, heven_q1.neg_pow]
  have hu_in_U : ∀ {x a : E}, a ≠ x → (a - x) ^ (q - 1) ∈ U := fun {x a} hne ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← pow_mul, show (q - 1) * (q + 1) = Fintype.card E - 1 by
      rw [hcardE]
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
      ring]
    exact FiniteField.pow_card_sub_one_eq_one (a - x) (sub_ne_zero.mpr hne)
  have heval_Λ : ∀ (x a : E),
      evalInner x (arcLam q a) =
        Polynomial.C (x - a) * (1 - Polynomial.C ((a - x) ^ (q - 1)) * Polynomial.X) := by
    intro x a
    have : Fact p.Prime := ⟨hp⟩
    have hfrob : ((Polynomial.X - Polynomial.C a : Polynomial E) ^ q) =
        Polynomial.X ^ q - Polynomial.C (a ^ q) := by
      rw [hq_pow, ← iterateFrobenius_def, map_sub, iterateFrobenius_def, iterateFrobenius_def,
        ← map_pow]
    have hΛ_fac : arcLam q a =
        Polynomial.C (Polynomial.X - Polynomial.C a) *
          (1 - Polynomial.C ((Polynomial.X - Polynomial.C a) ^ (q - 1)) * Polynomial.X) := by
      dsimp only [arcLam]
      rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, ← pow_succ',
        Nat.sub_add_cancel (by omega : 1 ≤ q), hfrob]
    rw [hΛ_fac, map_mul, evalInner_C, map_sub, map_one, map_mul, evalInner_C, evalInner_X,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hsymm_pow]
  have hderiv_Λ : ∀ a ∈ A, derivInner (arcLam q a) = 1 := by
    intro a _
    dsimp only [arcLam]
    rw [derivInner_sub, derivInner_C, derivInner_mul, derivInner_C, derivInner_X, mul_zero,
      add_zero, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, map_one, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_C, sub_zero]
    have hq_zero : (q : E) = 0 := by
      rw [CharP.cast_eq_zero_iff E p, hq_pow]
      exact dvd_pow_self p (by omega)
    rw [hq_zero, map_zero, zero_mul, map_zero, zero_mul, sub_zero]
  have hderiv_Ψ_sum : derivInner (arcPsi A q) = ∑ a ∈ A, ∏ b ∈ A.erase a, arcLam q b :=
    derivInner_prod_eq_sum_erase A (arcLam q) hderiv_Λ
  have hderiv_Ψ_coeff_zero :
      ∀ k : ℕ, 1 ≤ k → k ≤ q → ¬ n ∣ k → (derivInner (arcPsi A q)).coeff k = 0 := by
    intro k hk1 hkq hnk
    rw [hΨ_eq, derivInner_mul, derivInner_C, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, coeff_derivInner, hP_coeff_zero k hk1 hkq hnk, map_zero,
      mul_zero, mul_zero, add_zero]
  intro x
  by_cases hxA : x ∈ A
  · rw [hderiv_Ψ_sum, map_sum]
    have hsingle : ∑ a ∈ A, evalInner x (∏ b ∈ A.erase a, arcLam q b) =
        evalInner x (∏ b ∈ A.erase x, arcLam q b) := by
      refine Finset.sum_eq_single x (fun a _ hax ↦ ?_) (fun h' ↦ absurd hxA h')
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hax.symm, hxA⟩) ?_
      rw [heval_Λ, sub_self, map_zero, zero_mul]
    rw [hsingle, map_prod]
    have hsplit : ∏ b ∈ A.erase x, evalInner x (arcLam q b) =
        (∏ b ∈ A.erase x, Polynomial.C (x - b)) *
          ∏ b ∈ A.erase x, (1 - Polynomial.C ((b - x) ^ (q - 1)) * Polynomial.X) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun b _ ↦ heval_Λ x b
    rw [hsplit, ← map_prod]
    have hf'_x : (Polynomial.derivative (arcLoc A)).eval x = ∏ b ∈ A.erase x, (x - b) := by
      dsimp only [arcLoc]
      rw [eval_derivative_prod_X_sub_C]
      refine Finset.sum_eq_single x (fun a _ hax ↦ ?_) (fun h' ↦ absurd hxA h')
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hax.symm, hxA⟩) (sub_self x)
    rw [hf'_x]
    congr 1
    have hmaps : Set.MapsTo (fun b : E ↦ (b - x) ^ (q - 1)) (A.erase x) U :=
      fun b hb ↦ hu_in_U (Finset.mem_erase.mp hb).1
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    have hfib : ∀ u ∈ U,
        (∏ b ∈ (A.erase x).filter (fun b ↦ (b - x) ^ (q - 1) = u),
          (1 - Polynomial.C ((b - x) ^ (q - 1)) * Polynomial.X)) =
          (1 - Polynomial.C u * Polynomial.X) ^ (n - 1) := by
      intro u huU
      have hcongr :
          ∏ b ∈ (A.erase x).filter (fun b ↦ (b - x) ^ (q - 1) = u),
            (1 - Polynomial.C ((b - x) ^ (q - 1)) * Polynomial.X) =
          ∏ _b ∈ (A.erase x).filter (fun b ↦ (b - x) ^ (q - 1) = u),
            (1 - Polynomial.C u * Polynomial.X) :=
        Finset.prod_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2]
      rw [hcongr, Finset.prod_const, hdir_in x hxA u huU]
    rw [Finset.prod_congr rfl hfib, Finset.prod_pow, hU_prod]
  · have hxnotA : x ∉ A := hxA
    let F₁ : Polynomial E :=
      ∑ a ∈ A, Polynomial.C (x - a)⁻¹ *
        ∑ j ∈ Finset.range (q + 1), (Polynomial.C ((a - x) ^ (q - 1)) * Polynomial.X) ^ j
    have hf_eval_x : (arcLoc A).eval x = ∏ a ∈ A, (x - a) := by
      dsimp only [arcLoc]
      rw [Polynomial.eval_prod]
      exact Finset.prod_congr rfl fun a _ ↦ by simp
    have hfx_ne : (arcLoc A).eval x ≠ 0 := by
      rw [hf_eval_x]
      exact Finset.prod_ne_zero_iff.mpr fun a ha ↦ sub_ne_zero.mpr fun h0 ↦ hxnotA (h0 ▸ ha)
    have heval_Ψ_x :
        evalInner x (arcPsi A q) = Polynomial.C ((arcLoc A).eval x) * evalInner x (arcP A q) := by
      rw [hΨ_eq, map_mul, evalInner_C]
    have hrel : (1 - Polynomial.X ^ (q + 1)) * evalInner x (derivInner (arcPsi A q)) =
        Polynomial.C ((arcLoc A).eval x) * evalInner x (arcP A q) * F₁ := by
      rw [hderiv_Ψ_sum, map_sum, Finset.mul_sum]
      dsimp only [F₁]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hxa_ne : x - a ≠ 0 := sub_ne_zero.mpr fun h0 ↦ hxnotA (h0 ▸ ha)
      have hua_U : (a - x) ^ (q - 1) ∈ U := hu_in_U (fun h0 ↦ hxnotA (h0 ▸ ha))
      have hua_pow : ((a - x) ^ (q - 1)) ^ (q + 1) = 1 := (Finset.mem_filter.mp hua_U).2
      let y : Polynomial E := Polynomial.C ((a - x) ^ (q - 1)) * Polynomial.X
      have hy_pow : y ^ (q + 1) = Polynomial.X ^ (q + 1) := by
        dsimp only [y]
        rw [mul_pow, ← map_pow, hua_pow, map_one, one_mul]
      have hgeom_y : 1 - Polynomial.X ^ (q + 1) =
          (1 - y) * ∑ j ∈ Finset.range (q + 1), y ^ j := by
        have hg := geom_sum_mul y (q + 1)
        rw [hy_pow] at hg
        calc 1 - Polynomial.X ^ (q + 1) = -(Polynomial.X ^ (q + 1) - 1) := by ring
          _ = -((∑ j ∈ Finset.range (q + 1), y ^ j) * (y - 1)) := by rw [← hg]
          _ = (1 - y) * ∑ j ∈ Finset.range (q + 1), y ^ j := by ring
      have hprod_a : Polynomial.C (x - a) * (1 - y) *
          evalInner x (∏ b ∈ A.erase a, arcLam q b) =
          Polynomial.C ((arcLoc A).eval x) * evalInner x (arcP A q) := by
        rw [← heval_Λ, map_prod,
          Finset.mul_prod_erase A (fun b ↦ evalInner x (arcLam q b)) ha, ← map_prod]
        exact heval_Ψ_x
      have hinv_c : Polynomial.C (x - a)⁻¹ * Polynomial.C (x - a) = 1 := by
        rw [← Polynomial.C_mul, inv_mul_cancel₀ hxa_ne, Polynomial.C_1]
      calc (1 - Polynomial.X ^ (q + 1)) * evalInner x (∏ b ∈ A.erase a, arcLam q b)
          = (∑ j ∈ Finset.range (q + 1), y ^ j) *
              (Polynomial.C (x - a)⁻¹ * Polynomial.C (x - a)) *
              ((1 - y) * evalInner x (∏ b ∈ A.erase a, arcLam q b)) := by
            rw [hinv_c, mul_one, hgeom_y]
            ring
        _ = Polynomial.C (x - a)⁻¹ * (∑ j ∈ Finset.range (q + 1), y ^ j) *
              (Polynomial.C (x - a) * (1 - y) *
                evalInner x (∏ b ∈ A.erase a, arcLam q b)) := by ring
        _ = Polynomial.C ((arcLoc A).eval x) * evalInner x (arcP A q) *
              (Polynomial.C (x - a)⁻¹ * ∑ j ∈ Finset.range (q + 1), y ^ j) := by
            rw [hprod_a]
            ring
    have hF₁_deg : F₁.natDegree ≤ q := by
      dsimp only [F₁]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun a _ ↦ ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
      rw [Finset.mem_range] at hj
      change ((Polynomial.C ((a - x) ^ (q - 1)) * Polynomial.X) ^ j).natDegree ≤ q
      refine Polynomial.natDegree_pow_le.trans ?_
      have h1 : (Polynomial.C ((a - x) ^ (q - 1)) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      calc j * (Polynomial.C ((a - x) ^ (q - 1)) * Polynomial.X).natDegree
          ≤ j * 1 := Nat.mul_le_mul_left j h1
        _ ≤ q := by omega
    have hP₀_0 : (evalInner x (arcP A q)).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, heval_P_out x hxnotA, Polynomial.eval_pow,
        Polynomial.eval_prod]
      have h1 : ∏ u ∈ secDirs A q x, (1 - Polynomial.C u * Polynomial.X).eval 0 = 1 :=
        Finset.prod_eq_one fun u _ ↦ by simp
      rw [h1, one_pow]
    have hP₀_van :
        ∀ j : ℕ, 1 ≤ j → j ≤ q → ¬ n ∣ j → (evalInner x (arcP A q)).coeff j = 0 := by
      intro j _ _ hnj
      rw [heval_P_out x hxnotA, hn_pow]
      exact coeff_pow_char_pow_eq_zero_of_not_dvd hp e _ (hn_pow ▸ hnj)
    have hmul_van : ∀ k : ℕ, 1 ≤ k → k ≤ q → ¬ n ∣ k →
        (evalInner x (arcP A q) * F₁).coeff k = 0 := by
      intro k hk1 hkq hnk
      have hck := congrArg (fun R : Polynomial E ↦ R.coeff k) hrel
      rw [mul_assoc, Polynomial.coeff_C_mul, sub_mul, one_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow_mul', ite_eq_right (by omega : ¬ q + 1 ≤ k), sub_zero,
        coeff_evalInner, hderiv_Ψ_coeff_zero k hk1 hkq hnk, Polynomial.eval_zero] at hck
      exact (mul_eq_zero.mp hck.symm).resolve_left hfx_ne
    have hF₁_van := coeff_eq_zero_of_mul_coeff_eq_zero hF₁_deg hP₀_0 hP₀_van hmul_van
    obtain ⟨H_x, hH_x⟩ := exists_pow_of_coeff_eq_zero hp e F₁ fun k hk ↦
      hF₁_van k (hn_pow ▸ hk)
    rw [← hn_pow] at hH_x
    let U_ext : Finset E := U \ secDirs A q x
    have hU_sec_sub : secDirs A q x ⊆ U := Finset.filter_subset _ _
    have hU_ext_nz : ∀ v ∈ U_ext, v ≠ 0 := by
      intro v hv h0
      have hv1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
      rw [h0, zero_pow (by omega)] at hv1
      exact zero_ne_one hv1
    have hHx_root : ∀ v ∈ U_ext, H_x.eval v⁻¹ = 0 := by
      intro v hv
      have hv_nz : v ≠ 0 := hU_ext_nz v hv
      have hv_pow : v ^ (q + 1) = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
      have hv_not_sec : v ∉ secDirs A q x := (Finset.mem_sdiff.mp hv).2
      have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1
      have hF₁_v : F₁.eval v⁻¹ = 0 := by
        dsimp only [F₁]
        rw [poly_eval_sum]
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, poly_eval_sum]
        have hua_ne_v : (a - x) ^ (q - 1) ≠ v := fun heq ↦
          hv_not_sec (Finset.mem_filter.mpr ⟨hvU, ⟨a, Finset.mem_filter.mpr ⟨ha, heq⟩⟩⟩)
        have hua_pow : ((a - x) ^ (q - 1)) ^ (q + 1) = 1 :=
          (Finset.mem_filter.mp (hu_in_U (fun (h0 : a = x) ↦ hxnotA (h0 ▸ ha)))).2
        set r : E := (a - x) ^ (q - 1) * v⁻¹
        have hr_ne1 : r - 1 ≠ 0 := by
          intro h0
          have hr1 : (a - x) ^ (q - 1) * v⁻¹ = 1 := sub_eq_zero.mp h0
          have heq : (a - x) ^ (q - 1) = v := by
            calc (a - x) ^ (q - 1) = ((a - x) ^ (q - 1) * v⁻¹) * v :=
                  (inv_mul_cancel_right₀ hv_nz _).symm
              _ = v := by rw [hr1, one_mul]
          exact hua_ne_v heq
        have hr_pow : r ^ (q + 1) - 1 = 0 := by
          dsimp only [r]
          rw [mul_pow, inv_pow, hua_pow, hv_pow, inv_one, mul_one, sub_self]
        have hsum_r : (∑ j ∈ Finset.range (q + 1),
            ((Polynomial.C ((a - x) ^ (q - 1)) * Polynomial.X) ^ j).eval v⁻¹) =
            ∑ j ∈ Finset.range (q + 1), r ^ j :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        rw [hsum_r]
        have hgeom_r := geom_sum_mul r (q + 1)
        rw [hr_pow] at hgeom_r
        rw [(mul_eq_zero.mp hgeom_r).resolve_right hr_ne1, mul_zero]
      rw [hH_x, Polynomial.eval_pow] at hF₁_v
      exact (pow_eq_zero_iff (by omega : n ≠ 0)).mp hF₁_v
    let G_x : Polynomial E := ∏ v ∈ U_ext, (1 - Polynomial.C v * Polynomial.X)
    have hGx_dvd_Hx : G_x ∣ H_x := prod_one_sub_C_mul_X_dvd U_ext hU_ext_nz hHx_root
    have hGxn_dvd : G_x ^ n ∣ F₁ := hH_x ▸ pow_dvd_pow_of_dvd hGx_dvd_Hx n
    obtain ⟨hGx_deg, hGx_0⟩ := natDegree_prod_one_sub_C_mul_X U_ext hU_ext_nz
    have hU_ext_card : U_ext.card = m := by
      have hmaps : Set.MapsTo (fun a : E ↦ (a - x) ^ (q - 1)) A U :=
        fun a ha ↦ hu_in_U (fun h0 ↦ hxnotA (h0 ▸ ha))
      have hpart : A.card = ∑ u ∈ U, (A.filter fun a ↦ (a - x) ^ (q - 1) = u).card := by
        rw [← Finset.card_biUnion (fun u₁ _ u₂ _ hne ↦ Finset.disjoint_left.mpr fun a h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        congr 1
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ha ↦ ⟨(a - x) ^ (q - 1), hmaps ha, ha, rfl⟩,
          fun ⟨_, _, ha, _⟩ ↦ ha⟩
      rw [← Finset.sum_sdiff hU_sec_sub] at hpart
      have hs0 : ∑ u ∈ U \ secDirs A q x, (A.filter fun a ↦ (a - x) ^ (q - 1) = u).card = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
        have hnot : u ∉ secDirs A q x := (Finset.mem_sdiff.mp hu).2
        have hempty : ¬ (A.filter fun a ↦ (a - x) ^ (q - 1) = u).Nonempty :=
          fun hne ↦ hnot (Finset.mem_filter.mpr ⟨huU, hne⟩)
        rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.card_empty]
      have hsn : ∑ u ∈ secDirs A q x, (A.filter fun a ↦ (a - x) ^ (q - 1) = u).card =
          (secDirs A q x).card * n := by
        have h1 : ∀ u ∈ secDirs A q x, (A.filter fun a ↦ (a - x) ^ (q - 1) = u).card = n := by
          intro u hu
          have huU : u ∈ U := (Finset.mem_filter.mp hu).1
          have hpos := Finset.card_pos.mpr (Finset.mem_filter.mp hu).2
          exact (hdir_out x hxnotA u huU).resolve_left (by omega)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
      rw [hs0, zero_add, hsn, hA_mul] at hpart
      have hsec_card : (secDirs A q x).card = q - m + 1 :=
        Nat.eq_of_mul_eq_mul_right hn_pos hpart.symm
      dsimp only [U_ext]
      have htot := Finset.card_sdiff_add_card_eq_card hU_sec_sub
      rw [hsec_card, hU_card] at htot
      omega
    have hGxn_0 : (G_x ^ n).eval 0 = 1 := by rw [Polynomial.eval_pow, hGx_0, one_pow]
    have hGxn_deg : (G_x ^ n).natDegree = q := by
      rw [Polynomial.natDegree_pow, hGx_deg, hU_ext_card, mul_comm, hmn]
    have hF₁_eq : F₁ = Polynomial.C (F₁.eval 0) * G_x ^ n :=
      eq_C_eval_zero_mul_of_dvd_of_natDegree_le hGxn_0 hGxn_dvd (hGxn_deg ▸ hF₁_deg)
    have hPG_eq : evalInner x (arcP A q) * G_x ^ n = (1 - Polynomial.X ^ (q + 1)) ^ n := by
      rw [heval_P_out x hxnotA]
      dsimp only [G_x, U_ext]
      rw [← mul_pow, mul_comm, Finset.prod_sdiff hU_sec_sub, hU_prod]
    have hfF₁_0 : (arcLoc A).eval x * F₁.eval 0 = (Polynomial.derivative (arcLoc A)).eval x := by
      dsimp only [arcLoc, F₁]
      rw [eval_derivative_prod_X_sub_C, poly_eval_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hxa_ne : x - a ≠ 0 := sub_ne_zero.mpr fun h0 ↦ hxnotA (h0 ▸ ha)
      rw [Polynomial.eval_mul, Polynomial.eval_C, poly_eval_sum]
      have hsum0 : ∑ j ∈ Finset.range (q + 1),
          ((Polynomial.C ((a - x) ^ (q - 1)) * Polynomial.X) ^ j).eval 0 = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj0
          rw [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, mul_zero,
            zero_pow hj0]
        · intro h'
          exact absurd (Finset.mem_range.mpr (by omega : 0 < q + 1)) h'
      rw [hsum0, mul_one, Polynomial.eval_prod]
      have hcongr_ev : ∏ b ∈ A, (Polynomial.X - Polynomial.C b).eval x = ∏ b ∈ A, (x - b) :=
        Finset.prod_congr rfl fun b _ ↦ by simp
      rw [hcongr_ev, ← Finset.mul_prod_erase A _ ha, mul_right_comm, mul_inv_cancel₀ hxa_ne,
        one_mul]
    have h1X_ne : (1 - Polynomial.X ^ (q + 1) : Polynomial E) ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval 0) h0
      rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (by omega), sub_zero, Polynomial.eval_zero] at hev
      exact one_ne_zero hev
    refine mul_left_cancel₀ h1X_ne ?_
    rw [hrel, hF₁_eq]
    calc Polynomial.C ((arcLoc A).eval x) * evalInner x (arcP A q) *
            (Polynomial.C (F₁.eval 0) * G_x ^ n)
        = (Polynomial.C ((arcLoc A).eval x) * Polynomial.C (F₁.eval 0)) *
            (evalInner x (arcP A q) * G_x ^ n) := by ring
      _ = Polynomial.C ((Polynomial.derivative (arcLoc A)).eval x) *
            (1 - Polynomial.X ^ (q + 1)) ^ n := by
          rw [← Polynomial.C_mul, hfF₁_0, hPG_eq]
      _ = (1 - Polynomial.X ^ (q + 1)) *
            (Polynomial.C ((Polynomial.derivative (arcLoc A)).eval x) *
              (1 - Polynomial.X ^ (q + 1)) ^ (n - 1)) := by
          conv_lhs =>
            rw [show n = (n - 1) + 1 by omega, pow_succ']
          ring

private theorem natDegree_arcPsi_coeff {E : Type*} [Field E]
    {p q n N : ℕ} [CharP E p]
    (hq_pos : 1 ≤ q) (hn_pos : 1 ≤ n) (hN_eq : N = n * q - q + n)
    (hchoose_not_dvd : ¬ p ∣ N.choose n)
    {A : Finset E} (hA_card : A.card = N) :
    (arcPsi A q).coeff n ≠ 0 ∧ ((arcPsi A q).coeff n).natDegree = 2 * n * q - q := by
  classical
  let Φ : Polynomial (Polynomial E) :=
    ∏ a ∈ A, (Polynomial.C (Polynomial.X - Polynomial.C a) +
      Polynomial.C (Polynomial.C (a ^ q)) * Polynomial.X)
  let W : Polynomial (Polynomial E) :=
    Polynomial.C (Polynomial.X : Polynomial E) -
      Polynomial.C ((Polynomial.X : Polynomial E) ^ q) * Polynomial.X
  let σ : Polynomial E →+* Polynomial (Polynomial E) :=
    Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) W
  let σ₂ : Polynomial (Polynomial E) →+* Polynomial (Polynomial E) :=
    Polynomial.eval₂RingHom σ Polynomial.X
  have hσ_C : ∀ c : E, σ (Polynomial.C c) = Polynomial.C (Polynomial.C c) :=
    fun _ ↦ Polynomial.eval₂_C _ _
  have hσ_X : σ Polynomial.X = W := Polynomial.eval₂_X _ _
  have hσ₂_C : ∀ g : Polynomial E, σ₂ (Polynomial.C g) = σ g :=
    fun _ ↦ Polynomial.eval₂_C _ _
  have hσ₂_X : σ₂ Polynomial.X = Polynomial.X := Polynomial.eval₂_X _ _
  have hf_monic : (arcLoc A).Monic :=
    Polynomial.monic_prod_of_monic A _ fun a _ ↦ Polynomial.monic_X_sub_C a
  have hf_deg : (arcLoc A).natDegree = N := by
    dsimp only [arcLoc]
    rw [Polynomial.natDegree_prod_of_monic A _ (fun a _ ↦ Polynomial.monic_X_sub_C a)]
    simp [hA_card]
  have hΨ_Φ : arcPsi A q = σ₂ Φ := by
    dsimp only [arcPsi, Φ]
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [map_add, map_mul, hσ₂_C, hσ₂_C, hσ₂_X, map_sub, hσ_X, hσ_C, hσ_C]
    dsimp only [arcLam, W]
    rw [Polynomial.C_sub, Polynomial.C_sub]
    ring
  have hΦ_0 : Φ.coeff 0 = arcLoc A := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [Φ, arcLoc]
    rw [Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun a _ ↦ by simp
  have hM_coeff_ge : ∀ d : ℕ, 2 * n * q - q ≤ d →
      ((arcPsi A q).coeff n).coeff d =
        if d = 2 * n * q - q then (-1 : E) ^ n * (N.choose n : E) else 0 := by
    intro d hd_ge
    rw [hΨ_Φ, eq_sum_range_C_mul_X_pow Φ, map_sum, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff]
    have hterm_k : ∀ k : ℕ,
        ((σ₂ (Polynomial.C (Φ.coeff k) * Polynomial.X ^ k)).coeff n).coeff d =
          if k = 0 ∧ d = 2 * n * q - q then (-1 : E) ^ n * (N.choose n : E) else 0 := by
      intro k
      rw [map_mul, hσ₂_C, map_pow, hσ₂_X, Polynomial.coeff_mul_X_pow']
      by_cases hkn : k ≤ n
      · rw [ite_eq_left hkn, eq_sum_range_C_mul_X_pow (Φ.coeff k), map_sum,
          Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        have hterm_i : ∀ i : ℕ,
            (((σ (Polynomial.C ((Φ.coeff k).coeff i) * Polynomial.X ^ i)).coeff (n - k)).coeff d) =
              if k = 0 ∧ i = N ∧ d = 2 * n * q - q then
                (-1 : E) ^ n * (N.choose n : E)
              else 0 := by
          intro i
          rw [map_mul, hσ_C, map_pow, hσ_X, Polynomial.coeff_C_mul]
          dsimp only [W]
          rw [coeff_sub_X_pow_mul_X_pow, ← mul_assoc, ← Polynomial.C_mul,
            Polynomial.coeff_C_mul_X_pow]
          have hnq_ge : q ≤ n * q := by nlinarith
          have h2nq : 2 * n * q = n * q + n * q := by ring
          by_cases hki : N < k + i
          · have h0 := coeff_coeff_prod_linear_eq_zero A q k i (hA_card ▸ hki)
            change ((Φ.coeff k).coeff i) = 0 at h0
            rw [h0, zero_mul, ite_self, ite_eq_right]
            rintro ⟨rfl, hiN, -⟩
            omega
          · by_cases hin : i < n - k
            · rw [Nat.choose_eq_zero_of_lt hin, Nat.cast_zero, mul_zero, mul_zero, ite_self,
                ite_eq_right]
              rintro ⟨rfl, hiN, -⟩
              omega
            · push Not at hki hin
              have hqk : q * (n - k) + q * k = n * q := by
                rw [← mul_add, Nat.sub_add_cancel hkn, mul_comm]
              by_cases hk0_iN : k = 0 ∧ i = N ∧ d = 2 * n * q - q
              · rcases hk0_iN with ⟨rfl, hiN, rfl⟩
                rw [hiN]
                have hd_eq : N - (n - 0) + q * (n - 0) = 2 * n * q - q := by
                  rw [Nat.sub_zero, hN_eq, mul_comm q n]
                  omega
                rw [ite_eq_left hd_eq.symm, ite_eq_left ⟨rfl, rfl, rfl⟩, Nat.sub_zero, hΦ_0]
                have hlead : (arcLoc A).coeff N = 1 := by
                  rw [← hf_deg]
                  exact hf_monic.leadingCoeff
                rw [hlead, one_mul]
              · have hd_ne : d ≠ i - (n - k) + q * (n - k) := by
                  intro heq
                  apply hk0_iN
                  have hqk_pos : k = 0 ∨ q ≤ q * k := by
                    rcases Nat.eq_zero_or_pos k with rfl | hpos
                    · exact Or.inl rfl
                    · exact Or.inr (Nat.le_mul_of_pos_right q hpos)
                  omega
                rw [ite_eq_right hd_ne, ite_eq_right hk0_iN]
        simp_rw [hterm_i]
        by_cases hk0_d : k = 0 ∧ d = 2 * n * q - q
        · rcases hk0_d with ⟨rfl, rfl⟩
          rw [ite_eq_left ⟨rfl, rfl⟩]
          have hN_mem : N ∈ Finset.range ((Φ.coeff 0).natDegree + 1) := by
            rw [hΦ_0, hf_deg, Finset.mem_range]
            omega
          rw [Finset.sum_eq_single N
            (fun i _ hiN ↦ ite_eq_right fun ⟨_, h2, _⟩ ↦ hiN h2)
            (fun h' ↦ absurd hN_mem h'), ite_eq_left ⟨rfl, rfl, rfl⟩]
        · rw [ite_eq_right hk0_d]
          exact Finset.sum_eq_zero fun i _ ↦
            ite_eq_right fun ⟨h1, _, h3⟩ ↦ hk0_d ⟨h1, h3⟩
      · rw [ite_eq_right hkn, Polynomial.coeff_zero, ite_eq_right]
        rintro ⟨rfl, -⟩
        exact hkn (Nat.zero_le n)
    simp_rw [hterm_k]
    have h0_mem : 0 ∈ Finset.range (Φ.natDegree + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
    rw [Finset.sum_eq_single 0
      (fun k _ hk0 ↦ ite_eq_right fun ⟨h1, _⟩ ↦ hk0 h1)
      (fun h' ↦ absurd h0_mem h')]
    by_cases hd_eq : d = 2 * n * q - q
    · rw [ite_eq_left ⟨rfl, hd_eq⟩, ite_eq_left hd_eq]
    · rw [ite_eq_right (fun ⟨_, h2⟩ ↦ hd_eq h2), ite_eq_right hd_eq]
  have hM_lead_ne : ((arcPsi A q).coeff n).coeff (2 * n * q - q) ≠ 0 := by
    rw [hM_coeff_ge _ le_rfl, ite_eq_left rfl]
    refine mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) ?_
    intro h0
    exact hchoose_not_dvd ((CharP.cast_eq_zero_iff E p (N.choose n)).mp h0)
  have hM_ne : (arcPsi A q).coeff n ≠ 0 := fun h0 ↦ hM_lead_ne (by simp [h0])
  refine ⟨hM_ne, le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hM_lead_ne)⟩
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
  rw [hM_coeff_ge d hd.le, ite_eq_right (by omega)]

private theorem not_exists_affine_arc_odd_char {E : Type*}
    [Field E] [Fintype E] [DecidableEq E]
    {p h e q n m N : ℕ} (hp : p.Prime) [CharP E p]
    (hp3 : 3 ≤ p) (hq_pow : q = p ^ h) (hh_pos : 1 ≤ h) (hq2 : 2 ≤ q)
    (heven_q1 : Even (q - 1)) (hn_pow : n = p ^ e) (hp_le_n : p ≤ n)
    (hmn : m * n = q) (h3n_le_q : 3 * n ≤ q) (hmq : m ≤ q)
    (hN_eq : N = n * q - q + n) (hN_mul : N = (q - m + 1) * n)
    (hchoose_not_dvd : ¬ p ∣ N.choose n)
    (hcardE : Fintype.card E = q ^ 2) {A : Finset E} (hA_card : A.card = N)
    (hdir_in : ∀ x ∈ A, ∀ u ∈ Finset.univ.filter (fun u : E ↦ u ^ (q + 1) = 1),
      ((A.erase x).filter fun a : E ↦ (a - x) ^ (q - 1) = u).card = n - 1)
    (hdir_out : ∀ x : E, x ∉ A → ∀ u ∈ Finset.univ.filter (fun u : E ↦ u ^ (q + 1) = 1),
      (A.filter fun a : E ↦ (a - x) ^ (q - 1) = u).card = 0 ∨
      (A.filter fun a : E ↦ (a - x) ^ (q - 1) = u).card = n) :
    False := by
  have hn_pos : 1 ≤ n := by omega
  have hq_pos : 1 ≤ q := by omega
  have hn_le_q : n ≤ q := by omega
  obtain ⟨hΨ_eq, _, _, _⟩ :=
    arcPsi_eq_and_arcP_coeff_zero hp hq_pow hq2 heven_q1 hn_pow hcardE hdir_in hdir_out
  have heval_deriv := evalInner_derivInner_arcPsi hp hq_pow hh_pos hq2 heven_q1 hn_pow hn_pos
    hmn hmq hcardE (hA_card.trans hN_mul) hdir_in hdir_out
  obtain ⟨hM_ne, hM_deg⟩ := natDegree_arcPsi_coeff hq_pos hn_pos hN_eq hchoose_not_dvd hA_card
  set M : Polynomial E := (arcPsi A q).coeff n
  have hderiv_M_zero : Polynomial.derivative M = 0 := by
    have hdeg_lt : (Polynomial.derivative M).natDegree < Fintype.card E := by
      rw [hcardE]
      have h1 : (Polynomial.derivative M).natDegree ≤ 2 * n * q - q - 1 :=
        (Polynomial.natDegree_derivative_le M).trans (by rw [hM_deg])
      have h2 : 2 * n * q - q < q ^ 2 := by
        zify [show q ≤ 2 * n * q by nlinarith]
        nlinarith
      omega
    refine poly_eq_zero_of_natDegree_lt_card hdeg_lt fun x ↦ ?_
    have hev : (Polynomial.derivative M).eval x =
        (evalInner x (derivInner (arcPsi A q))).coeff n := by
      dsimp only [M]
      rw [← coeff_derivInner, coeff_evalInner]
    rw [hev, heval_deriv x, Polynomial.coeff_C_mul,
      coeff_one_sub_X_pow_pow_eq_zero hn_pos hn_le_q, mul_zero]
  have hM_coeff_p : ∀ j : ℕ, ¬ p ^ 1 ∣ j → M.coeff j = 0 := by
    rw [pow_one]
    intro j hpj
    rcases j with _ | j'
    · exact absurd (dvd_zero p) hpj
    · have hc := congrArg (fun Q : Polynomial E ↦ Q.coeff j') hderiv_M_zero
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, ← Nat.cast_succ] at hc
      have hj_ne : ((j' + 1 : ℕ) : E) ≠ 0 :=
        fun h0 ↦ hpj ((CharP.cast_eq_zero_iff E p (j' + 1)).mp h0)
      exact (mul_eq_zero.mp hc).resolve_right hj_ne
  obtain ⟨R, hR⟩ := exists_pow_of_coeff_eq_zero hp 1 M hM_coeff_p
  rw [pow_one] at hR
  have hf_dvd_Rp : arcLoc A ∣ R ^ p := by
    rw [← hR]
    refine ⟨(arcP A q).coeff n, ?_⟩
    dsimp only [M]
    rw [hΨ_eq, Polynomial.coeff_C_mul]
  have hfp_dvd_M : (arcLoc A) ^ p ∣ M := by
    dsimp only [arcLoc] at hf_dvd_Rp ⊢
    exact hR.symm ▸ prod_X_sub_C_pow_dvd_of_dvd_pow A hp.ne_zero hf_dvd_Rp
  have hf_deg : (arcLoc A).natDegree = N := by
    dsimp only [arcLoc]
    rw [Polynomial.natDegree_prod_of_monic A _ (fun a _ ↦ Polynomial.monic_X_sub_C a)]
    simp [hA_card]
  have hdeg_le_M : ((arcLoc A) ^ p).natDegree ≤ M.natDegree :=
    Polynomial.natDegree_le_of_dvd hfp_dvd_M hM_ne
  rw [Polynomial.natDegree_pow, hf_deg, hM_deg, hN_eq] at hdeg_le_M
  have hp2n : p + 2 * n ≤ p * n := by
    have hmul : 2 ≤ (p - 2) * (n - 1) :=
      Nat.mul_le_mul (by omega : 1 ≤ p - 2) (by omega : 2 ≤ n - 1)
    zify [show 2 ≤ p by omega, show 1 ≤ n by omega] at hmul
    nlinarith
  have hp2nq : (p + 2 * n) * q ≤ (p * n) * q := Nat.mul_le_mul_right q hp2n
  have hcontra : 2 * n * q - q < p * (n * q - q + n) := by
    zify [show q ≤ n * q by nlinarith, show q ≤ 2 * n * q by nlinarith] at hp2nq ⊢
    nlinarith
  omega

end BallBlokhuisMazzoccaProof

section BallBlokhuisMazzoccaPillar

/-- **Ball–Blokhuis–Mazzocca theorem (1997)**: in the Desarguesian projective plane
`ℙ F (Fin 3 → F)` over a finite field `F` of odd characteristic (`ringChar F ≠ 2`), no nontrivial
maximal arc (`0 < s` and `s + 2 < Nat.card F`) exists.

Published in: S. Ball, A. Blokhuis, and F. Mazzocca, "Maximal arcs in Desarguesian planes of odd
order do not exist", *Combinatorica* 17(1), 31–41 (1997); S. Ball and A. Blokhuis, "An easier
proof of the maximal arcs conjecture", *Proc. Amer. Math. Soc.* 126(11), 3377–3380 (1998). -/
theorem not_isMaximalProjectiveArc_fin_three_of_ringChar_ne_two
    {F : Type*} [Field F] [Finite F] {s : ℕ}
    (hchar : ringChar F ≠ 2) (hs_pos : 0 < s) (hs_lt : s + 2 < Nat.card F)
    (K : Set (ℙ F (Fin 3 → F))) :
    ¬ IsMaximalProjectiveArc F K s := by
  classical
  intro hK
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  set p := ringChar F
  set q := Nat.card F
  set n := s + 2
  let instFinF : Fintype F := Fintype.ofFinite F
  obtain ⟨h_pnat, hp, hcardF⟩ := FiniteField.card F p
  set h : ℕ := (h_pnat : ℕ)
  have hh_pos : 1 ≤ h := h_pnat.pos
  have hq_pow : q = p ^ h := by
    dsimp only [q]
    rw [Nat.card_eq_fintype_card, hcardF]
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le
    omega
  have hodd_q : Odd q := odd_card_of_ringChar_ne_two hchar
  have heven_q1 : Even (q - 1) := by
    rcases hodd_q with ⟨k₀, hk₀⟩
    refine ⟨k₀, ?_⟩
    omega
  have hK_iff := isProjectiveArc_iff.mp (isMaximalProjectiveArc_iff.mp hK)
  have hK_pos : 0 < K.ncard := by
    rw [hK_iff.2.2.1]
    omega
  obtain ⟨P₀, hP₀K⟩ := (Set.ncard_pos (Set.toFinite K)).mp hK_pos
  have hsdiff := isProjectiveArc_sdiff_singleton_of_isMaximalProjectiveArc_fin_three hK hP₀K
  have hn_dvd_q : n ∣ q := dvd_of_isProjectiveArc_fin_three hs_pos (by omega) hsdiff
  obtain ⟨e, he_le_h, hn_pow⟩ := (Nat.dvd_prime_pow hp).mp (hq_pow ▸ hn_dvd_q)
  have he_pos : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · rw [pow_zero] at hn_pow
      omega
    · exact hpos
  have he_lt_h : e < h := by
    by_contra hge
    have heh : e = h := by omega
    rw [heh, ← hq_pow] at hn_pow
    omega
  set m := p ^ (h - e)
  have hmn : m * n = q := by
    dsimp only [m]
    rw [hn_pow, ← pow_add, Nat.sub_add_cancel he_le_h, ← hq_pow]
  have hm_ge_p : p ≤ m := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (h - e) := Nat.pow_le_pow_right hp.pos (by omega)
  have h3n_le_q : 3 * n ≤ q := by
    calc 3 * n ≤ m * n := Nat.mul_le_mul_right n (by omega)
      _ = q := hmn
  have hp_le_n : p ≤ n := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_pos
      _ = n := hn_pow.symm
  have hmq : m ≤ q := by nlinarith
  set N := (s + 1) * (q + 1) + 1
  have hN_eq : N = n * q - q + n := by
    dsimp only [N, n]
    zify [show q ≤ (s + 2) * q by nlinarith]
    ring
  have hN_mul : N = (q - m + 1) * n := by
    rw [hN_eq]
    zify [hmq, show q ≤ n * q by nlinarith]
    nlinarith
  have hnot_p_dvd : ¬ p ∣ (q - m + 1) := by
    intro hdvd
    have hp_dvd_q : p ∣ q := by
      rw [hq_pow]
      exact dvd_pow_self p (by omega)
    have hp_dvd_m : p ∣ m := dvd_pow_self p (by omega)
    have hp_dvd_qm : p ∣ (q - m) := Nat.dvd_sub hp_dvd_q hp_dvd_m
    have hp_dvd_1 : p ∣ 1 := by
      have hsub := Nat.dvd_sub hdvd hp_dvd_qm
      rwa [Nat.add_sub_cancel_left] at hsub
    exact hp.not_dvd_one hp_dvd_1
  have hchoose_not_dvd : ¬ p ∣ N.choose n := by
    rw [hN_mul, hn_pow]
    exact not_dvd_choose_mul_prime_pow hp hnot_p_dvd
  obtain ⟨E, instFieldE, instFinE, instAlgFE, hfinrank, hcardE_nat⟩ :=
    exists_quad_ext_of_ringChar_ne_two hchar
  let _ : Field E := instFieldE
  let _ : Finite E := instFinE
  let _ : Algebra F E := instAlgFE
  let _ : Fintype E := Fintype.ofFinite E
  let _ : DecidableEq E := Classical.decEq E
  have : CharP E p := charP_of_injective_algebraMap' F p
  have hcardE : Fintype.card E = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hcardE_nat
  obtain ⟨A, hA_card, hlines⟩ := exists_affine_arc_in_quad_ext hfinrank hs_lt hK
  obtain ⟨hdir_in, hdir_out⟩ := unitCircle_direction_counts hcardE (n := n) hlines
  exact not_exists_affine_arc_odd_char (E := E) hp hp3 hq_pow hh_pos (by omega)
    heven_q1 hn_pow hp_le_n hmn h3n_le_q hmq hN_eq hN_mul hchoose_not_dvd hcardE hA_card
    hdir_in hdir_out

/-- Combining Bose's `s = 0` theorem with the Ball–Blokhuis–Mazzocca theorem: over a finite field
`F` of odd order (`Odd (Nat.card F)`), no maximal arc of defect `s` with `s + 2 < Nat.card F`
exists in `ℙ F (Fin 3 → F)`. -/
theorem not_isMaximalProjectiveArc_fin_three_of_odd_of_lt {F : Type*} [Field F] [Finite F]
    {s : ℕ} (hodd : Odd (Nat.card F)) (hs_lt : s + 2 < Nat.card F)
    (K : Set (ℙ F (Fin 3 → F))) :
    ¬ IsMaximalProjectiveArc F K s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · exact not_isMaximalProjectiveArc_fin_three_of_odd_zero hodd K
  · exact not_isMaximalProjectiveArc_fin_three_of_ringChar_ne_two
      (ringChar_ne_two_of_odd_card hodd) hs_pos hs_lt K

/-- **Planar non-power-of-two upper bound on `m^s(3, q)`** (Barlotti 1956 +
Ball–Blokhuis–Mazzocca 1997): in `ℙ F (Fin 3 → F)` over a finite field `F`, if
`0 < s < Nat.card F - 2` and `(s + 2, Nat.card F)` is not of the form `(2 ^ e, 2 ^ h)`, then
`maxProjectiveArcSize F 3 s ≤ (s + 1) * (Nat.card F + 1) - 1`. -/
theorem maxProjectiveArcSize_le_of_not_exists_pow_two {F : Type*} [Field F] [Finite F] {s : ℕ}
    (hs_pos : 0 < s) (hs_lt : s < Nat.card F - 2)
    (hnot : ¬ ∃ e h : ℕ, s + 2 = 2 ^ e ∧ Nat.card F = 2 ^ h) :
    maxProjectiveArcSize F 3 s ≤ (s + 1) * (Nat.card F + 1) - 1 := by
  by_cases hdvd : (s + 2) ∣ Nat.card F
  · by_contra hgt
    have hge : (s + 1) * (Nat.card F + 1) ≤ maxProjectiveArcSize F 3 s := by omega
    have heq := maxProjectiveArcSize_eq_of_dvd_of_le hdvd hge
    obtain ⟨K, hK, _⟩ :=
      exists_complete_isProjectiveArc_of_le_maxProjectiveArcSize (F := F) (k := 3) (s := s)
        (by omega) (by positivity) hge
    have hmax : IsMaximalProjectiveArc F K s := by
      rw [isMaximalProjectiveArc_iff,
        show (s + 1) * (Nat.card F + 1) + 3 - 2 = (s + 1) * (Nat.card F + 1) + 1 by omega, ← heq]
      exact hK
    let instFin : Fintype F := Fintype.ofFinite F
    obtain ⟨h, hp, hcard⟩ := FiniteField.card F (ringChar F)
    have hq_pow : Nat.card F = (ringChar F) ^ (h : ℕ) := by
      rw [Nat.card_eq_fintype_card, hcard]
    have hdvd_pow : (s + 2) ∣ (ringChar F) ^ (h : ℕ) := hq_pow ▸ hdvd
    obtain ⟨e, -, hs_pow⟩ := (Nat.dvd_prime_pow hp).mp hdvd_pow
    by_cases hchar2 : ringChar F = 2
    · rw [hchar2] at hs_pow hq_pow
      exact hnot ⟨e, (h : ℕ), hs_pow, hq_pow⟩
    · exact not_isMaximalProjectiveArc_fin_three_of_ringChar_ne_two hchar2 hs_pos (by omega) K hmax
  · exact maxProjectiveArcSize_le_of_not_dvd hs_pos hs_lt hdvd

/-- **Complete classification of nontrivial planar maximal arcs** (Barlotti 1956, Denniston 1969,
and Ball–Blokhuis–Mazzocca 1997): for `0 < s < Nat.card F - 2`, the Desarguesian plane
`ℙ F (Fin 3 → F)` contains a maximal arc of defect `s` if and only if `s + 2` and `Nat.card F` are
both powers of `2`. -/
theorem exists_isMaximalProjectiveArc_fin_three_iff_exists_pow_two
    {F : Type*} [Field F] [Finite F] {s : ℕ}
    (hs_pos : 0 < s) (hs_lt : s < Nat.card F - 2) :
    (∃ K : Set (ℙ F (Fin 3 → F)), IsMaximalProjectiveArc F K s) ↔
      ∃ e h : ℕ, s + 2 = 2 ^ e ∧ Nat.card F = 2 ^ h := by
  constructor
  · rintro ⟨K, hK⟩
    by_contra hnot
    have hle := maxProjectiveArcSize_le_of_not_exists_pow_two hs_pos hs_lt hnot
    have heq := hK.maxProjectiveArcSize_eq (by omega : 2 ≤ 3)
    omega
  · rintro ⟨e, h, hs_pow, hq_pow⟩
    exact exists_isMaximalProjectiveArc_fin_three_of_pow_two hs_pos hs_lt.le hs_pow hq_pow

end BallBlokhuisMazzoccaPillar

section MultiArcExtension

/-- **Multiplicity-one reduction for large planar multi-arcs**: if `M` is an `(n, r)`-multi-arc in
`ℙ F (Fin 3 → F)` over a finite field `F` of cardinality `q = Nat.card F` with `2 ≤ r` and
`(r - 1) * (q + 1) ≤ n`, then `M P ≤ 1` for every point `P`. -/
theorem mult_le_one_of_isProjectiveMultiArc_fin_three
    {F : Type*} [Field F] [Finite F] [Fintype (ℙ F (Fin 3 → F))]
    {M : TauCeti.PointMultiset F (Fin 3 → F)} {n r : ℕ}
    (hr : 2 ≤ r) (hM : IsProjectiveMultiArc M n r)
    (hn : (r - 1) * (Nat.card F + 1) ≤ n) (P : ℙ F (Fin 3 → F)) :
    M P ≤ 1 := by
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hW : Module.finrank F P.submodule + 2 = Module.finrank F (Fin 3 → F) := by
    rw [P.finrank_submodule, Module.finrank_fin_fun]
  have heval : M.evalSubspace P.submodule = M P := by
    classical
    rw [TauCeti.PointMultiset.evalSubspace_def, Finset.sum_eq_single P]
    · simp
    · intro Q _ hne
      have hnot : ¬ Q.submodule ≤ P.submodule := fun hle ↦ hne <| submodule_injective <|
        Submodule.eq_of_le_of_finrank_eq hle
          (Q.finrank_submodule.trans P.finrank_submodule.symm)
      simp [hnot]
    · intro hmem
      exact absurd (Finset.mem_univ P) hmem
  have hM' := isProjectiveMultiArc_iff.mp hM
  have hcount := card_add_card_mul_evalSubspace_le_of_forall_hyperplane_le M hM'.2.2.2.1 hW
  rw [hM'.2.2.1, heval] at hcount
  have hmul : (r - 1) * (Nat.card F + 1) + Nat.card F * M P ≤
      (r - 1) * (Nat.card F + 1) + (Nat.card F + 1) := by
    have hr1 : (r - 1 + 1) * (Nat.card F + 1) = (r - 1) * (Nat.card F + 1) + (Nat.card F + 1) := by
      ring
    rw [show r = r - 1 + 1 by omega] at hcount
    rw [← hr1]
    nlinarith
  have hle : Nat.card F * M P ≤ Nat.card F + 1 := by omega
  nlinarith

/-- Every `(n, r)`-multi-arc `M` in `ℙ F (Fin 3 → F)` satisfying `2 ≤ r` and
`(r - 1) * (Nat.card F + 1) ≤ n` is the indicator multiset `pointMultisetOfSet K` of the simple
`(n, r)`-arc `K = {P | M P = 1}`. -/
theorem isProjectiveArc_of_isProjectiveMultiArc_fin_three
    {F : Type*} [Field F] [Finite F] [Fintype (ℙ F (Fin 3 → F))]
    {M : TauCeti.PointMultiset F (Fin 3 → F)} {n r : ℕ}
    (hr : 2 ≤ r) (hM : IsProjectiveMultiArc M n r)
    (hn : (r - 1) * (Nat.card F + 1) ≤ n) :
    IsProjectiveArc {P : ℙ F (Fin 3 → F) | M P = 1} n r ∧
      M = pointMultisetOfSet {P : ℙ F (Fin 3 → F) | M P = 1} := by
  have hle : ∀ P : ℙ F (Fin 3 → F), M P ≤ 1 :=
    mult_le_one_of_isProjectiveMultiArc_fin_three hr hM hn
  have hMeq : M = pointMultisetOfSet {P : ℙ F (Fin 3 → F) | M P = 1} := by
    ext P
    classical
    rw [pointMultisetOfSet_apply]
    have hP := hle P
    simp only [Set.mem_ofPred_eq]
    split_ifs with h <;> omega
  refine ⟨isProjectiveMultiArc_pointMultisetOfSet_iff.mp ?_, hMeq⟩
  rwa [← hMeq]

/-- **Barlotti–Ball–Blokhuis–Mazzocca bound for planar `(n, r)`-multi-arcs**: over a finite
field `F` of cardinality `q = Nat.card F`, if `2 < r < q` and `(r, q)` is not of the form
`(2 ^ e, 2 ^ h)`, then every `(n, r)`-multi-arc in `ℙ F (Fin 3 → F)` satisfies
`n ≤ (r - 1) * (q + 1) - 1`. -/
theorem card_le_of_isProjectiveMultiArc_fin_three_of_not_exists_pow_two
    {F : Type*} [Field F] [Finite F] [Fintype (ℙ F (Fin 3 → F))]
    {M : TauCeti.PointMultiset F (Fin 3 → F)} {n r : ℕ}
    (hr_gt : 2 < r) (hr_lt : r < Nat.card F)
    (hnot : ¬ ∃ e h : ℕ, r = 2 ^ e ∧ Nat.card F = 2 ^ h)
    (hM : IsProjectiveMultiArc M n r) :
    n ≤ (r - 1) * (Nat.card F + 1) - 1 := by
  by_contra hgt
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hpos : 1 ≤ (r - 1) * (Nat.card F + 1) := Nat.mul_pos (by omega) (by omega)
  have hn : (r - 1) * (Nat.card F + 1) ≤ n := by omega
  have harc := (isProjectiveArc_of_isProjectiveMultiArc_fin_three (by omega) hM hn).1
  set s := r - 2
  have hs_pos : 0 < s := by omega
  have hs_lt : s < Nat.card F - 2 := by omega
  have hr_eq : 3 + s - 1 = r := by omega
  have hs_eq : s + 2 = r := by omega
  have hnot' : ¬ ∃ e h : ℕ, s + 2 = 2 ^ e ∧ Nat.card F = 2 ^ h := by
    rwa [hs_eq]
  have hle_m := le_maxProjectiveArcSize_of_isProjectiveArc (by omega : 2 ≤ 3) (hr_eq.symm ▸ harc)
  have hm_le := maxProjectiveArcSize_le_of_not_exists_pow_two hs_pos hs_lt hnot'
  have hbound : (s + 1) * (Nat.card F + 1) - 1 = (r - 1) * (Nat.card F + 1) - 1 := by
    rw [show s + 1 = r - 1 by omega]
  omega

end MultiArcExtension

end PaperLib.Projectivization
