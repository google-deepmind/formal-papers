module

public import PaperLib.Combinatorics.ImpartialGame.ChocolateBar
public import PaperLib.Combinatorics.ImpartialGame.Misere
public import PaperLib.Combinatorics.ImpartialGame.MisereQuotient
public import Mathlib.Data.Set.Card

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq

/-!
# Subtraction Games, Guy–Smith Ultimate Periodicity, and Contiguous Subtraction Quotients

This module develops the combinatorial normal-play and misère-play theory of subtraction games on
directed graphs (`Digraph`) under standard Lean axioms, building on
`PaperLib.Combinatorics.ImpartialGame.Misere`,
`PaperLib.Combinatorics.ImpartialGame.MisereQuotient`, and
`PaperLib.Combinatorics.ImpartialGame.ChocolateBar`:

1. **Subtraction, bounded subtraction, and state-dependent subtraction game digraphs**:
   `Digraph.subtractionGame` on `ℕ` and `Digraph.boundedSubtractionGame` on `Fin (N + 1)` for an
   arbitrary step set `S : Set ℕ`, together with `Digraph.stateSubtractionGame` and
   `Digraph.boundedStateSubtractionGame` for a state-dependent step rule `S : ℕ → Set ℕ`;
   reverse-move well-foundedness, out-local finiteness, sink characterizations, forward-closure of
   `Set.Iic N`, explicit digraph isomorphisms `Digraph.boundedSubtractionGameIsoInduce` and
   `Digraph.boundedStateSubtractionGameIsoInduce` onto the induced subdigraphs on `Set.Iic N`, and
   exact transfer of `Digraph.grundy`, `Digraph.IsPPosition`, `Digraph.IsNPosition`,
   `Digraph.IsMiserePPosition`, `Digraph.IsMisereNPosition`, and `Digraph.IsMisereTame`.
2. **Guy–Smith ultimate periodicity of bounded subtraction games**:
   cardinality and upper-bound estimates `Digraph.subtractionGame_grundy_le_ncard_inter_Icc`,
   `Digraph.subtractionGame_grundy_le_of_bdd`, and
   `Digraph.subtractionGame_grundy_le_card_erase_zero`, and Guy–Smith ultimate periodicity of both
   normal-play Grundy values (`Digraph.exists_grundy_periodic_subtractionGame_of_bdd`) and misère
   P-positions (`Digraph.exists_isMiserePPosition_periodic_subtractionGame_of_bdd`), their common
   period (`Digraph.exists_grundy_and_isMiserePPosition_periodic_subtractionGame_of_bdd`), and
   `Finset ℕ` specializations via pigeonhole arguments on sliding `M`-windows.
3. **Contiguous subtraction games $S_m = \{1, \dots, m\}$ and non-contiguous misère benchmarks**:
   exact Grundy formula `r % (m + 1)` (`Digraph.subtractionGame_Icc_grundy`,
   `Digraph.boundedSubtractionGame_Icc_grundy`), move non-preservation and lower-residue
   reachability, normal-play P-position periodicity `r ≡ 0 [MOD m + 1]`, misère P-position
   periodicity `r ≡ 1 [MOD m + 1]` for `1 ≤ m`, misère-tameness
   (`Digraph.subtractionGame_Icc_isMisereTame`, `Digraph.boundedSubtractionGame_Icc_isMisereTame`),
   finiteness of Plambeck–Siegel misère quotients
   (`Digraph.finite_misereQuotient_subtractionGame_Icc`,
   `Digraph.finite_misereQuotient_boundedSubtractionGame_Icc`), and the non-contiguous `{1, 4}`
   misère P-position characterization `r % 5 = 1 ∨ r % 5 = 3` witnessing two losing residue classes
   per period.

## Main declarations

- `Digraph.subtractionGame`, `Digraph.boundedSubtractionGame`,
  `Digraph.boundedSubtractionGameIsoInduce`, `Digraph.boundedSubtractionGame_grundy_eq`,
  `Digraph.boundedSubtractionGame_isPPosition_iff`,
  `Digraph.boundedSubtractionGame_isMiserePPosition_iff`,
  `Digraph.boundedSubtractionGame_isMisereTame_iff`
- `Digraph.stateSubtractionGame`, `Digraph.boundedStateSubtractionGame`,
  `Digraph.boundedStateSubtractionGameIsoInduce`, `Digraph.boundedStateSubtractionGame_grundy_eq`,
  `Digraph.boundedStateSubtractionGame_isPPosition_iff`,
  `Digraph.boundedStateSubtractionGame_isMiserePPosition_iff`
- `Digraph.subtractionGame_grundy_le_ncard_inter_Icc`,
  `Digraph.subtractionGame_grundy_le_of_bdd`,
  `Digraph.subtractionGame_grundy_le_card_erase_zero`,
  `Digraph.exists_grundy_periodic_subtractionGame_of_bdd`,
  `Digraph.exists_isMiserePPosition_periodic_subtractionGame_of_bdd`,
  `Digraph.exists_grundy_and_isMiserePPosition_periodic_subtractionGame_of_bdd`,
  `Digraph.exists_grundy_periodic_subtractionGame_finset`,
  `Digraph.exists_isMiserePPosition_periodic_subtractionGame_finset`
- `Digraph.subtractionGame_Icc_grundy`, `Digraph.boundedSubtractionGame_Icc_grundy`,
  `Digraph.subtractionGame_Icc_isPPosition_iff`,
    `Digraph.subtractionGame_Icc_isSink_iff`,
  `Digraph.boundedSubtractionGame_Icc_isPPosition_iff`,
  `Digraph.subtractionGame_Icc_isMiserePPosition_iff`,
  `Digraph.boundedSubtractionGame_Icc_isMiserePPosition_iff`,
  `Digraph.subtractionGame_Icc_isMisereTame`, `Digraph.boundedSubtractionGame_Icc_isMisereTame`,
  `Digraph.finite_misereQuotient_subtractionGame_Icc`,
  `Digraph.finite_misereQuotient_boundedSubtractionGame_Icc`,
  `Digraph.subtractionGame_pair_one_four_isMiserePPosition_iff`

## References

* Arnav Garg, *Impartial Combinatorial Games and the Nuclear Escalation Ladder*,
  arXiv:2606.29015 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Relation Set

namespace Digraph

/-! ### 1. Subtraction, Bounded Subtraction, and State-Dependent Subtraction Digraphs -/

section SubtractionDigraphs

/-- The **subtraction game digraph** $G_{\mathrm{sub}}(S)$ on `ℕ` for a step set `S : Set ℕ`, in
which a legal move `r → r'` removes `d ∈ S` tokens (`1 ≤ d ≤ r`) from a heap of size `r`. -/
def subtractionGame (S : Set ℕ) : Digraph ℕ where
  Adj r r' := ∃ d ∈ S, 1 ≤ d ∧ d ≤ r ∧ r' = r - d

/-- Definitional unfolding of `Digraph.subtractionGame`. -/
lemma subtractionGame_def (S : Set ℕ) :
    subtractionGame S = ⟨fun r r' ↦ ∃ d ∈ S, 1 ≤ d ∧ d ≤ r ∧ r' = r - d⟩ := rfl

/-- Adjacency characterization in `Digraph.subtractionGame`. -/
@[simp, grind =]
theorem subtractionGame_adj_iff {S : Set ℕ} {r r' : ℕ} :
    (subtractionGame S).Adj r r' ↔ ∃ d ∈ S, 1 ≤ d ∧ d ≤ r ∧ r' = r - d := .rfl

/-- When `0 ∉ S`, every element of `S` satisfies `1 ≤ d`, simplifying adjacency in
`Digraph.subtractionGame`. -/
theorem subtractionGame_adj_iff_of_zero_notMem {S : Set ℕ} (h0 : 0 ∉ S) {r r' : ℕ} :
    (subtractionGame S).Adj r r' ↔ ∃ d ∈ S, d ≤ r ∧ r' = r - d := by
  rw [subtractionGame_adj_iff]
  refine exists_congr fun d ↦ and_congr_right fun hdS ↦ ?_
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun hd0 ↦ h0 (hd0 ▸ hdS)
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hd1, h⟩⟩

/-- Every move in `subtractionGame S` strictly decreases the heap size. -/
theorem subtractionGame_lt_of_adj {S : Set ℕ} {r r' : ℕ}
    (h : (subtractionGame S).Adj r r') : r' < r := by
  obtain ⟨d, _, hd1, hdr, rfl⟩ := subtractionGame_adj_iff.mp h
  omega

/-- `subtractionGame S` has well-founded reverse move relation. -/
theorem subtractionGame_wellFounded_flip {S : Set ℕ} :
    WellFounded (flip (subtractionGame S).Adj) :=
  wellFounded_flip_of_measure (f := id) fun h ↦ subtractionGame_lt_of_adj h

/-- `subtractionGame S` is out-locally finite. -/
theorem subtractionGame_isOutLocallyFinite {S : Set ℕ} :
    (subtractionGame S).IsOutLocallyFinite :=
  fun r ↦ (Set.finite_lt_nat r).subset fun _ h ↦ subtractionGame_lt_of_adj h

/-- Heap size `0` is a sink in `subtractionGame S`. -/
@[simp]
theorem subtractionGame_isSink_zero {S : Set ℕ} :
    (subtractionGame S).IsSink 0 := by
  intro r' hr'
  have := subtractionGame_lt_of_adj hr'
  omega

/-- Characterization of sinks in `subtractionGame S`: `r` is a sink if and only if no `d ∈ S`
satisfies `1 ≤ d ≤ r`. -/
theorem subtractionGame_isSink_iff {S : Set ℕ} {r : ℕ} :
    (subtractionGame S).IsSink r ↔ ∀ d ∈ S, 1 ≤ d → r < d := by
  rw [isSink_iff]
  constructor
  · intro hs d hdS hd1
    by_contra hle
    exact hs (r - d) ⟨d, hdS, hd1, Nat.le_of_not_lt hle, rfl⟩
  · intro h r' ⟨d, hdS, hd1, hdr, _⟩
    exact (h d hdS hd1).not_ge hdr

/-- Every initial interval `Set.Iic N` is forward-closed in `subtractionGame S`. -/
theorem subtractionGame_mem_Iic_of_adj {S : Set ℕ} {N r r' : ℕ}
    (hr : r ∈ Set.Iic N) (hadj : (subtractionGame S).Adj r r') : r' ∈ Set.Iic N :=
  le_trans (le_of_lt (subtractionGame_lt_of_adj hadj)) hr

/-- The **bounded subtraction game digraph** $G_{\mathrm{sub}}^{\le N}(S)$ on `Fin (N + 1)` for a
step set `S : Set ℕ`, where `r → r'` holds iff `r'.1 = r.1 - d` for some `d ∈ S` with
`1 ≤ d ≤ r.1`. -/
def boundedSubtractionGame (S : Set ℕ) (N : ℕ) : Digraph (Fin (N + 1)) where
  Adj r r' := ∃ d ∈ S, 1 ≤ d ∧ d ≤ r.val ∧ r'.val = r.val - d

/-- Definitional unfolding of `Digraph.boundedSubtractionGame`. -/
lemma boundedSubtractionGame_def (S : Set ℕ) (N : ℕ) :
    boundedSubtractionGame S N =
      ⟨fun r r' ↦ ∃ d ∈ S, 1 ≤ d ∧ d ≤ r.val ∧ r'.val = r.val - d⟩ := rfl

/-- Adjacency characterization in `Digraph.boundedSubtractionGame`. -/
@[simp, grind =]
theorem boundedSubtractionGame_adj_iff {S : Set ℕ} {N : ℕ} {r r' : Fin (N + 1)} :
    (boundedSubtractionGame S N).Adj r r' ↔
      ∃ d ∈ S, 1 ≤ d ∧ d ≤ r.val ∧ r'.val = r.val - d := .rfl

/-- Every move in `boundedSubtractionGame S N` strictly decreases the underlying heap size. -/
theorem boundedSubtractionGame_lt_of_adj {S : Set ℕ} {N : ℕ} {r r' : Fin (N + 1)}
    (h : (boundedSubtractionGame S N).Adj r r') : r' < r := by
  obtain ⟨d, _, hd1, hdr, heq⟩ := boundedSubtractionGame_adj_iff.mp h
  change r'.val < r.val
  omega

/-- `boundedSubtractionGame S N` has well-founded reverse move relation. -/
theorem boundedSubtractionGame_wellFounded_flip {S : Set ℕ} {N : ℕ} :
    WellFounded (flip (boundedSubtractionGame S N).Adj) :=
  wellFounded_flip_of_measure (f := Fin.val) fun h ↦ boundedSubtractionGame_lt_of_adj h

/-- `boundedSubtractionGame S N` is out-locally finite. -/
theorem boundedSubtractionGame_isOutLocallyFinite {S : Set ℕ} {N : ℕ} :
    (boundedSubtractionGame S N).IsOutLocallyFinite :=
  IsOutLocallyFinite.of_finite (boundedSubtractionGame S N)

/-- Heap size `0` is a sink in `boundedSubtractionGame S N`. -/
@[simp]
theorem boundedSubtractionGame_isSink_zero {S : Set ℕ} {N : ℕ} :
    (boundedSubtractionGame S N).IsSink 0 := by
  intro r' hr'
  have hlt : r'.val < (0 : Fin (N + 1)).val := boundedSubtractionGame_lt_of_adj hr'
  exact Nat.not_lt_zero r'.val hlt

/-- Characterization of sinks in `boundedSubtractionGame S N`. -/
theorem boundedSubtractionGame_isSink_iff {S : Set ℕ} {N : ℕ} {r : Fin (N + 1)} :
    (boundedSubtractionGame S N).IsSink r ↔ ∀ d ∈ S, 1 ≤ d → r.val < d := by
  rw [isSink_iff]
  constructor
  · intro hs d hdS hd1
    by_contra hle
    have hdr : d ≤ r.val := Nat.le_of_not_lt hle
    exact hs ⟨r.val - d, by omega⟩ ⟨d, hdS, hd1, hdr, rfl⟩
  · intro h r' ⟨d, hdS, hd1, hdr, _⟩
    exact (h d hdS hd1).not_ge hdr

/-- Canonical digraph isomorphism between `boundedSubtractionGame S N` on `Fin (N + 1)` and the
induced subdigraph `(subtractionGame S).induce (Set.Iic N)`. -/
def boundedSubtractionGameIsoInduce (S : Set ℕ) (N : ℕ) :
    (boundedSubtractionGame S N).Iso ((subtractionGame S).induce (Set.Iic N)) where
  toFun r := ⟨r.val, Nat.le_of_lt_succ r.isLt⟩
  invFun x := ⟨x.val, Nat.lt_succ_of_le x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro r r'
    simp only [Equiv.coe_fn_mk, induce_adj, subtractionGame_adj_iff,
      boundedSubtractionGame_adj_iff]

/-- Forward evaluation of `boundedSubtractionGameIsoInduce`. -/
@[simp]
theorem boundedSubtractionGameIsoInduce_apply (S : Set ℕ) (N : ℕ) (r : Fin (N + 1)) :
    boundedSubtractionGameIsoInduce S N r = ⟨r.val, Nat.le_of_lt_succ r.isLt⟩ := rfl

/-- Inverse evaluation of `boundedSubtractionGameIsoInduce`. -/
@[simp]
theorem boundedSubtractionGameIsoInduce_symm_apply (S : Set ℕ) (N : ℕ) (x : Set.Iic N) :
    (boundedSubtractionGameIsoInduce S N).symm x = ⟨x.val, Nat.lt_succ_of_le x.property⟩ := rfl

/-- The Grundy value of `r : Fin (N + 1)` in `boundedSubtractionGame S N` agrees with the Grundy
value of `r.1` in `subtractionGame S`. -/
@[simp, grind =]
theorem boundedSubtractionGame_grundy_eq {S : Set ℕ} {N : ℕ} (r : Fin (N + 1)) :
    (boundedSubtractionGame S N).grundy boundedSubtractionGame_wellFounded_flip
        boundedSubtractionGame_isOutLocallyFinite r =
      (subtractionGame S).grundy subtractionGame_wellFounded_flip
        subtractionGame_isOutLocallyFinite r.val := by
  let hwfI := Induce.wellFounded_flip (subtractionGame_wellFounded_flip (S := S)) (Set.Iic N)
  let hfinI := Induce.isOutLocallyFinite (subtractionGame_isOutLocallyFinite (S := S)) (Set.Iic N)
  rw [← (boundedSubtractionGameIsoInduce S N).grundy_eq
    boundedSubtractionGame_wellFounded_flip boundedSubtractionGame_isOutLocallyFinite hwfI hfinI r]
  exact Induce.grundy_eq subtractionGame_wellFounded_flip subtractionGame_isOutLocallyFinite
    (fun {_ _} ↦ subtractionGame_mem_Iic_of_adj) hwfI hfinI (boundedSubtractionGameIsoInduce S N r)

/-- Normal-play P-positions in `boundedSubtractionGame S N` agree with those in `subtractionGame S`.
-/
@[simp, grind =]
theorem boundedSubtractionGame_isPPosition_iff {S : Set ℕ} {N : ℕ} (r : Fin (N + 1)) :
    (boundedSubtractionGame S N).IsPPosition boundedSubtractionGame_wellFounded_flip r ↔
      (subtractionGame S).IsPPosition subtractionGame_wellFounded_flip r.val := by
  let hwfI := Induce.wellFounded_flip (subtractionGame_wellFounded_flip (S := S)) (Set.Iic N)
  rw [← (boundedSubtractionGameIsoInduce S N).isPPosition_iff
    boundedSubtractionGame_wellFounded_flip hwfI r]
  exact Induce.isPPosition_iff subtractionGame_wellFounded_flip
    (fun {_ _} ↦ subtractionGame_mem_Iic_of_adj) hwfI (boundedSubtractionGameIsoInduce S N r)

/-- Normal-play N-positions in `boundedSubtractionGame S N` agree with those in `subtractionGame S`.
-/
@[simp, grind =]
theorem boundedSubtractionGame_isNPosition_iff {S : Set ℕ} {N : ℕ} (r : Fin (N + 1)) :
    (boundedSubtractionGame S N).IsNPosition boundedSubtractionGame_wellFounded_flip r ↔
      (subtractionGame S).IsNPosition subtractionGame_wellFounded_flip r.val := by
  rw [isNPosition_iff_not_isPPosition, isNPosition_iff_not_isPPosition,
    boundedSubtractionGame_isPPosition_iff]

/-- Misère P-positions in `boundedSubtractionGame S N` agree with those in `subtractionGame S`. -/
@[simp, grind =]
theorem boundedSubtractionGame_isMiserePPosition_iff {S : Set ℕ} {N : ℕ} (r : Fin (N + 1)) :
    (boundedSubtractionGame S N).IsMiserePPosition boundedSubtractionGame_wellFounded_flip r ↔
      (subtractionGame S).IsMiserePPosition subtractionGame_wellFounded_flip r.val := by
  let hwfI := Induce.wellFounded_flip (subtractionGame_wellFounded_flip (S := S)) (Set.Iic N)
  rw [← (boundedSubtractionGameIsoInduce S N).isMiserePPosition_iff
    boundedSubtractionGame_wellFounded_flip hwfI r]
  exact Induce.isMiserePPosition_iff subtractionGame_wellFounded_flip
    (fun {_ _} ↦ subtractionGame_mem_Iic_of_adj) hwfI (boundedSubtractionGameIsoInduce S N r)

/-- Misère N-positions in `boundedSubtractionGame S N` agree with those in `subtractionGame S`. -/
@[grind =]
theorem boundedSubtractionGame_isMisereNPosition_iff {S : Set ℕ} {N : ℕ} (r : Fin (N + 1)) :
    (boundedSubtractionGame S N).IsMisereNPosition boundedSubtractionGame_wellFounded_flip r ↔
      (subtractionGame S).IsMisereNPosition subtractionGame_wellFounded_flip r.val := by
  rw [isMisereNPosition_iff_not_isMiserePPosition, isMisereNPosition_iff_not_isMiserePPosition,
    boundedSubtractionGame_isMiserePPosition_iff]

/-- Exact characterization of misère-tameness for `boundedSubtractionGame S N` in terms of
positions `r ≤ N` of `subtractionGame S`. -/
theorem boundedSubtractionGame_isMisereTame_iff {S : Set ℕ} {N : ℕ} :
    (boundedSubtractionGame S N).IsMisereTame boundedSubtractionGame_wellFounded_flip
        boundedSubtractionGame_isOutLocallyFinite ↔
      ∀ ⦃r : ℕ⦄, r ≤ N → ¬ (subtractionGame S).IsSink r →
        (subtractionGame S).grundy subtractionGame_wellFounded_flip
          subtractionGame_isOutLocallyFinite r = 0 →
        ∃ r' : ℕ, (subtractionGame S).Adj r r' ∧
          (subtractionGame S).grundy subtractionGame_wellFounded_flip
            subtractionGame_isOutLocallyFinite r' = 1 := by
  let φ := boundedSubtractionGameIsoInduce S N
  have hsink : ∀ r : Fin (N + 1),
      (boundedSubtractionGame S N).IsSink r ↔ (subtractionGame S).IsSink r.val := fun r ↦
    φ.isSink_iff.symm.trans
      (Induce.isSink_iff (fun {_ _} ↦ subtractionGame_mem_Iic_of_adj) (φ r))
  rw [isMisereTame_iff]
  constructor
  · intro htame r hrN hns hg0
    let x : Fin (N + 1) := ⟨r, Nat.lt_succ_of_le hrN⟩
    have hnsx : ¬ (boundedSubtractionGame S N).IsSink x := (hsink x).not.mpr hns
    have hgx0 : (boundedSubtractionGame S N).grundy boundedSubtractionGame_wellFounded_flip
        boundedSubtractionGame_isOutLocallyFinite x = 0 := by
      simpa [x] using hg0
    obtain ⟨t, hxt, hgt⟩ := htame hnsx hgx0
    rw [boundedSubtractionGame_grundy_eq] at hgt
    obtain ⟨d, hdS, hd1, hdr, heq⟩ := boundedSubtractionGame_adj_iff.mp hxt
    exact ⟨t.val, ⟨d, hdS, hd1, hdr, heq⟩, hgt⟩
  · intro h x hns hgx0
    rw [hsink x] at hns
    rw [boundedSubtractionGame_grundy_eq] at hgx0
    obtain ⟨r', hxr', hgr'⟩ := h (Nat.le_of_lt_succ x.isLt) hns hgx0
    have hr'N : r' ≤ N :=
      subtractionGame_mem_Iic_of_adj (Nat.le_of_lt_succ x.isLt) hxr'
    obtain ⟨d, hdS, hd1, hdr, heq⟩ := subtractionGame_adj_iff.mp hxr'
    exact ⟨⟨r', Nat.lt_succ_of_le hr'N⟩, ⟨d, hdS, hd1, hdr, heq⟩,
      by simpa using hgr'⟩

/-- If `subtractionGame S` is misère-tame, then `boundedSubtractionGame S N` is misère-tame for
every `N : ℕ`. -/
theorem IsMisereTame.boundedSubtractionGame {S : Set ℕ}
    (htame : (subtractionGame S).IsMisereTame subtractionGame_wellFounded_flip
      subtractionGame_isOutLocallyFinite) (N : ℕ) :
    (boundedSubtractionGame S N).IsMisereTame boundedSubtractionGame_wellFounded_flip
      boundedSubtractionGame_isOutLocallyFinite :=
  boundedSubtractionGame_isMisereTame_iff.mpr fun _ _ hns hg0 ↦ htame hns hg0

/-- The **state-dependent subtraction game digraph** $G_{\mathrm{sd}}(S)$ on `ℕ` for a
state-dependent step rule `S : ℕ → Set ℕ`, where `r → r'` removes `d ∈ S r` tokens (`1 ≤ d ≤ r`).
-/
def stateSubtractionGame (S : ℕ → Set ℕ) : Digraph ℕ where
  Adj r r' := ∃ d ∈ S r, 1 ≤ d ∧ d ≤ r ∧ r' = r - d

/-- Definitional unfolding of `Digraph.stateSubtractionGame`. -/
lemma stateSubtractionGame_def (S : ℕ → Set ℕ) :
    stateSubtractionGame S = ⟨fun r r' ↦ ∃ d ∈ S r, 1 ≤ d ∧ d ≤ r ∧ r' = r - d⟩ := rfl

/-- Adjacency characterization in `Digraph.stateSubtractionGame`. -/
@[simp, grind =]
theorem stateSubtractionGame_adj_iff {S : ℕ → Set ℕ} {r r' : ℕ} :
    (stateSubtractionGame S).Adj r r' ↔ ∃ d ∈ S r, 1 ≤ d ∧ d ≤ r ∧ r' = r - d := .rfl

/-- Every move in `stateSubtractionGame S` strictly decreases the heap size. -/
theorem stateSubtractionGame_lt_of_adj {S : ℕ → Set ℕ} {r r' : ℕ}
    (h : (stateSubtractionGame S).Adj r r') : r' < r := by
  obtain ⟨d, _, hd1, hdr, rfl⟩ := stateSubtractionGame_adj_iff.mp h
  omega

/-- `stateSubtractionGame S` has well-founded reverse move relation. -/
theorem stateSubtractionGame_wellFounded_flip {S : ℕ → Set ℕ} :
    WellFounded (flip (stateSubtractionGame S).Adj) :=
  wellFounded_flip_of_measure (f := id) fun h ↦ stateSubtractionGame_lt_of_adj h

/-- `stateSubtractionGame S` is out-locally finite. -/
theorem stateSubtractionGame_isOutLocallyFinite {S : ℕ → Set ℕ} :
    (stateSubtractionGame S).IsOutLocallyFinite :=
  fun r ↦ (Set.finite_lt_nat r).subset fun _ h ↦ stateSubtractionGame_lt_of_adj h

/-- Heap size `0` is a sink in `stateSubtractionGame S`. -/
@[simp]
theorem stateSubtractionGame_isSink_zero {S : ℕ → Set ℕ} :
    (stateSubtractionGame S).IsSink 0 := by
  intro r' hr'
  have := stateSubtractionGame_lt_of_adj hr'
  omega

/-- Characterization of sinks in `stateSubtractionGame S`. -/
theorem stateSubtractionGame_isSink_iff {S : ℕ → Set ℕ} {r : ℕ} :
    (stateSubtractionGame S).IsSink r ↔ ∀ d ∈ S r, 1 ≤ d → r < d := by
  rw [isSink_iff]
  constructor
  · intro hs d hdS hd1
    by_contra hle
    exact hs (r - d) ⟨d, hdS, hd1, Nat.le_of_not_lt hle, rfl⟩
  · intro h r' ⟨d, hdS, hd1, hdr, _⟩
    exact (h d hdS hd1).not_ge hdr

/-- Every initial interval `Set.Iic N` is forward-closed in `stateSubtractionGame S`. -/
theorem stateSubtractionGame_mem_Iic_of_adj {S : ℕ → Set ℕ} {N r r' : ℕ}
    (hr : r ∈ Set.Iic N) (hadj : (stateSubtractionGame S).Adj r r') : r' ∈ Set.Iic N :=
  le_trans (le_of_lt (stateSubtractionGame_lt_of_adj hadj)) hr

/-- The **bounded state-dependent subtraction game digraph** $G_{\mathrm{sd}}^{\le N}(S)$ on
`Fin (N + 1)` for a state-dependent step rule `S : ℕ → Set ℕ`. -/
def boundedStateSubtractionGame (S : ℕ → Set ℕ) (N : ℕ) : Digraph (Fin (N + 1)) where
  Adj r r' := ∃ d ∈ S r.val, 1 ≤ d ∧ d ≤ r.val ∧ r'.val = r.val - d

/-- Definitional unfolding of `Digraph.boundedStateSubtractionGame`. -/
lemma boundedStateSubtractionGame_def (S : ℕ → Set ℕ) (N : ℕ) :
    boundedStateSubtractionGame S N =
      ⟨fun r r' ↦ ∃ d ∈ S r.val, 1 ≤ d ∧ d ≤ r.val ∧ r'.val = r.val - d⟩ := rfl

/-- Adjacency characterization in `Digraph.boundedStateSubtractionGame`. -/
@[simp, grind =]
theorem boundedStateSubtractionGame_adj_iff {S : ℕ → Set ℕ} {N : ℕ} {r r' : Fin (N + 1)} :
    (boundedStateSubtractionGame S N).Adj r r' ↔
      ∃ d ∈ S r.val, 1 ≤ d ∧ d ≤ r.val ∧ r'.val = r.val - d := .rfl

/-- Every move in `boundedStateSubtractionGame S N` strictly decreases the underlying heap size. -/
theorem boundedStateSubtractionGame_lt_of_adj {S : ℕ → Set ℕ} {N : ℕ} {r r' : Fin (N + 1)}
    (h : (boundedStateSubtractionGame S N).Adj r r') : r' < r := by
  obtain ⟨d, _, hd1, hdr, heq⟩ := boundedStateSubtractionGame_adj_iff.mp h
  change r'.val < r.val
  omega

/-- `boundedStateSubtractionGame S N` has well-founded reverse move relation. -/
theorem boundedStateSubtractionGame_wellFounded_flip {S : ℕ → Set ℕ} {N : ℕ} :
    WellFounded (flip (boundedStateSubtractionGame S N).Adj) :=
  wellFounded_flip_of_measure (f := Fin.val) fun h ↦ boundedStateSubtractionGame_lt_of_adj h

/-- `boundedStateSubtractionGame S N` is out-locally finite. -/
theorem boundedStateSubtractionGame_isOutLocallyFinite {S : ℕ → Set ℕ} {N : ℕ} :
    (boundedStateSubtractionGame S N).IsOutLocallyFinite :=
  IsOutLocallyFinite.of_finite (boundedStateSubtractionGame S N)

/-- Heap size `0` is a sink in `boundedStateSubtractionGame S N`. -/
@[simp]
theorem boundedStateSubtractionGame_isSink_zero {S : ℕ → Set ℕ} {N : ℕ} :
    (boundedStateSubtractionGame S N).IsSink 0 := by
  intro r' hr'
  have hlt : r'.val < (0 : Fin (N + 1)).val := boundedStateSubtractionGame_lt_of_adj hr'
  exact Nat.not_lt_zero r'.val hlt

/-- Characterization of sinks in `boundedStateSubtractionGame S N`. -/
theorem boundedStateSubtractionGame_isSink_iff {S : ℕ → Set ℕ} {N : ℕ} {r : Fin (N + 1)} :
    (boundedStateSubtractionGame S N).IsSink r ↔ ∀ d ∈ S r.val, 1 ≤ d → r.val < d := by
  rw [isSink_iff]
  constructor
  · intro hs d hdS hd1
    by_contra hle
    have hdr : d ≤ r.val := Nat.le_of_not_lt hle
    exact hs ⟨r.val - d, by omega⟩ ⟨d, hdS, hd1, hdr, rfl⟩
  · intro h r' ⟨d, hdS, hd1, hdr, _⟩
    exact (h d hdS hd1).not_ge hdr

/-- Canonical digraph isomorphism between `boundedStateSubtractionGame S N` on `Fin (N + 1)` and
`(stateSubtractionGame S).induce (Set.Iic N)`. -/
def boundedStateSubtractionGameIsoInduce (S : ℕ → Set ℕ) (N : ℕ) :
    (boundedStateSubtractionGame S N).Iso ((stateSubtractionGame S).induce (Set.Iic N)) where
  toFun r := ⟨r.val, Nat.le_of_lt_succ r.isLt⟩
  invFun x := ⟨x.val, Nat.lt_succ_of_le x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro r r'
    simp only [Equiv.coe_fn_mk, induce_adj, stateSubtractionGame_adj_iff,
      boundedStateSubtractionGame_adj_iff]

/-- Forward evaluation of `boundedStateSubtractionGameIsoInduce`. -/
@[simp]
theorem boundedStateSubtractionGameIsoInduce_apply (S : ℕ → Set ℕ) (N : ℕ) (r : Fin (N + 1)) :
    boundedStateSubtractionGameIsoInduce S N r = ⟨r.val, Nat.le_of_lt_succ r.isLt⟩ := rfl

/-- Inverse evaluation of `boundedStateSubtractionGameIsoInduce`. -/
@[simp]
theorem boundedStateSubtractionGameIsoInduce_symm_apply (S : ℕ → Set ℕ) (N : ℕ) (x : Set.Iic N) :
    (boundedStateSubtractionGameIsoInduce S N).symm x = ⟨x.val, Nat.lt_succ_of_le x.property⟩ := rfl

/-- Grundy values in `boundedStateSubtractionGame S N` agree with those in `stateSubtractionGame S`.
-/
@[simp, grind =]
theorem boundedStateSubtractionGame_grundy_eq {S : ℕ → Set ℕ} {N : ℕ} (r : Fin (N + 1)) :
    (boundedStateSubtractionGame S N).grundy boundedStateSubtractionGame_wellFounded_flip
        boundedStateSubtractionGame_isOutLocallyFinite r =
      (stateSubtractionGame S).grundy stateSubtractionGame_wellFounded_flip
        stateSubtractionGame_isOutLocallyFinite r.val := by
  let hwfI := Induce.wellFounded_flip (stateSubtractionGame_wellFounded_flip (S := S)) (Set.Iic N)
  let hfinI :=
    Induce.isOutLocallyFinite (stateSubtractionGame_isOutLocallyFinite (S := S)) (Set.Iic N)
  rw [← (boundedStateSubtractionGameIsoInduce S N).grundy_eq
    boundedStateSubtractionGame_wellFounded_flip boundedStateSubtractionGame_isOutLocallyFinite
    hwfI hfinI r]
  exact Induce.grundy_eq stateSubtractionGame_wellFounded_flip
    stateSubtractionGame_isOutLocallyFinite (fun {_ _} ↦ stateSubtractionGame_mem_Iic_of_adj)
    hwfI hfinI (boundedStateSubtractionGameIsoInduce S N r)

/-- Normal-play P-positions in `boundedStateSubtractionGame S N` agree with those in
`stateSubtractionGame S`. -/
@[simp, grind =]
theorem boundedStateSubtractionGame_isPPosition_iff {S : ℕ → Set ℕ} {N : ℕ} (r : Fin (N + 1)) :
    (boundedStateSubtractionGame S N).IsPPosition boundedStateSubtractionGame_wellFounded_flip r ↔
      (stateSubtractionGame S).IsPPosition stateSubtractionGame_wellFounded_flip r.val := by
  let hwfI := Induce.wellFounded_flip (stateSubtractionGame_wellFounded_flip (S := S)) (Set.Iic N)
  rw [← (boundedStateSubtractionGameIsoInduce S N).isPPosition_iff
    boundedStateSubtractionGame_wellFounded_flip hwfI r]
  exact Induce.isPPosition_iff stateSubtractionGame_wellFounded_flip
    (fun {_ _} ↦ stateSubtractionGame_mem_Iic_of_adj) hwfI
    (boundedStateSubtractionGameIsoInduce S N r)

/-- Normal-play N-positions in `boundedStateSubtractionGame S N` agree with those in
`stateSubtractionGame S`. -/
@[simp, grind =]
theorem boundedStateSubtractionGame_isNPosition_iff {S : ℕ → Set ℕ} {N : ℕ} (r : Fin (N + 1)) :
    (boundedStateSubtractionGame S N).IsNPosition boundedStateSubtractionGame_wellFounded_flip r ↔
      (stateSubtractionGame S).IsNPosition stateSubtractionGame_wellFounded_flip r.val := by
  rw [isNPosition_iff_not_isPPosition, isNPosition_iff_not_isPPosition,
    boundedStateSubtractionGame_isPPosition_iff]

/-- Misère P-positions in `boundedStateSubtractionGame S N` agree with those in
`stateSubtractionGame S`. -/
@[simp, grind =]
theorem boundedStateSubtractionGame_isMiserePPosition_iff {S : ℕ → Set ℕ} {N : ℕ}
    (r : Fin (N + 1)) :
    (boundedStateSubtractionGame S N).IsMiserePPosition
        boundedStateSubtractionGame_wellFounded_flip r ↔
      (stateSubtractionGame S).IsMiserePPosition stateSubtractionGame_wellFounded_flip r.val := by
  let hwfI := Induce.wellFounded_flip (stateSubtractionGame_wellFounded_flip (S := S)) (Set.Iic N)
  rw [← (boundedStateSubtractionGameIsoInduce S N).isMiserePPosition_iff
    boundedStateSubtractionGame_wellFounded_flip hwfI r]
  exact Induce.isMiserePPosition_iff stateSubtractionGame_wellFounded_flip
    (fun {_ _} ↦ stateSubtractionGame_mem_Iic_of_adj) hwfI
    (boundedStateSubtractionGameIsoInduce S N r)

/-- Misère N-positions in `boundedStateSubtractionGame S N` agree with those in
`stateSubtractionGame S`. -/
@[grind =]
theorem boundedStateSubtractionGame_isMisereNPosition_iff {S : ℕ → Set ℕ} {N : ℕ}
    (r : Fin (N + 1)) :
    (boundedStateSubtractionGame S N).IsMisereNPosition
        boundedStateSubtractionGame_wellFounded_flip r ↔
      (stateSubtractionGame S).IsMisereNPosition stateSubtractionGame_wellFounded_flip r.val := by
  rw [isMisereNPosition_iff_not_isMiserePPosition, isMisereNPosition_iff_not_isMiserePPosition,
    boundedStateSubtractionGame_isMiserePPosition_iff]

end SubtractionDigraphs

/-! ### 2. Guy–Smith Ultimate Periodicity of Bounded Subtraction Games -/

section GuySmithPeriodicity

/-- For any finite step set `S : Finset ℕ`, every heap size `r : ℕ` in `subtractionGame (S : Set ℕ)`
has Grundy value at most `(S.erase 0).card`. -/
theorem subtractionGame_grundy_le_card_erase_zero (S : Finset ℕ) (r : ℕ) :
    (subtractionGame (S : Set ℕ)).grundy subtractionGame_wellFounded_flip
        subtractionGame_isOutLocallyFinite r ≤ (S.erase 0).card := by
  let g := (subtractionGame (S : Set ℕ)).grundy subtractionGame_wellFounded_flip
    subtractionGame_isOutLocallyFinite
  change g r ≤ (S.erase 0).card
  have hsub : Finset.range (g r) ⊆ (S.erase 0).image (fun d ↦ g (r - d)) := by
    intro b hb
    obtain ⟨r', hadj, hgr'⟩ := exists_adj_grundy_eq (Finset.mem_range.mp hb)
    obtain ⟨d, hdS, hd1, _, rfl⟩ := subtractionGame_adj_iff.mp hadj
    exact Finset.mem_image.mpr ⟨d, Finset.mem_erase.mpr ⟨by omega, hdS⟩, hgr'⟩
  simpa only [Finset.card_range] using
    le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-- Whenever all positive elements of `S : Set ℕ` are bounded above by `M : ℕ`, every heap size
`r : ℕ` in `subtractionGame S` satisfies
`grundy r ≤ (S ∩ Set.Icc 1 M).ncard` and `(S ∩ Set.Icc 1 M).ncard ≤ M`. -/
theorem subtractionGame_grundy_le_ncard_inter_Icc {S : Set ℕ} {M : ℕ}
    (hS : ∀ ⦃d : ℕ⦄, d ∈ S → d ≠ 0 → d ≤ M) (r : ℕ) :
    (subtractionGame S).grundy subtractionGame_wellFounded_flip
        subtractionGame_isOutLocallyFinite r ≤ (S ∩ Set.Icc 1 M).ncard ∧
      (S ∩ Set.Icc 1 M).ncard ≤ M := by
  classical
  let T : Finset ℕ := (Finset.Icc 1 M).filter (· ∈ S)
  have hTcoe : (T : Set ℕ) = S ∩ Set.Icc 1 M := by ext d; simp [T]; grind
  have hTcard : (S ∩ Set.Icc 1 M).ncard = T.card := by rw [← hTcoe, Set.ncard_coe_finset]
  let φ : (subtractionGame S).Iso (subtractionGame (T : Set ℕ)) :=
    { toEquiv := Equiv.refl ℕ
      map_rel_iff' := by
        intro u v
        simp only [Equiv.refl_apply, subtractionGame_adj_iff, Finset.mem_coe, T,
          Finset.mem_filter, Finset.mem_Icc]
        exact exists_congr fun d ↦
          ⟨fun ⟨⟨⟨_, _⟩, hdS⟩, hd1, hdu, hv⟩ ↦ ⟨hdS, hd1, hdu, hv⟩,
            fun ⟨hdS, hd1, hdu, hv⟩ ↦ ⟨⟨⟨hd1, hS hdS (by omega)⟩, hdS⟩, hd1, hdu, hv⟩⟩ }
  rw [hTcard, ← φ.grundy_eq subtractionGame_wellFounded_flip subtractionGame_isOutLocallyFinite
    subtractionGame_wellFounded_flip subtractionGame_isOutLocallyFinite r]
  refine ⟨le_trans (subtractionGame_grundy_le_card_erase_zero T r)
    (Finset.card_le_card (Finset.erase_subset 0 T)), ?_⟩
  simpa [Nat.card_Icc] using Finset.card_le_card (Finset.filter_subset (· ∈ S) (Finset.Icc 1 M))

/-- Whenever all positive elements of `S : Set ℕ` are bounded above by `M : ℕ`, every heap size
`r : ℕ` in `subtractionGame S` has Grundy value at most `M`. -/
theorem subtractionGame_grundy_le_of_bdd {S : Set ℕ} {M : ℕ}
    (hS : ∀ ⦃d : ℕ⦄, d ∈ S → d ≠ 0 → d ≤ M) (r : ℕ) :
    (subtractionGame S).grundy subtractionGame_wellFounded_flip
        subtractionGame_isOutLocallyFinite r ≤ M :=
  let ⟨h₁, h₂⟩ := subtractionGame_grundy_le_ncard_inter_Icc hS r
  le_trans h₁ h₂

/-- **Guy–Smith Quantitative Normal-Play Ultimate Periodicity.** If all positive steps in `S` are
bounded above by `M : ℕ`, there exist `n₀ < (M + 1) ^ M` (or `n₀ = 0` when `M = 0`) and
`1 ≤ p ≤ (M + 1) ^ M` such that `grundy (r + p) = grundy r` for all `r ≥ n₀`. -/
theorem exists_grundy_periodic_subtractionGame_of_bdd_le {S : Set ℕ} {M : ℕ}
    (hS : ∀ ⦃d : ℕ⦄, d ∈ S → d ≠ 0 → d ≤ M) :
    ∃ n₀ p : ℕ, 1 ≤ p ∧ n₀ + p ≤ (M + 1) ^ M ∧ ∀ r ≥ n₀,
      (subtractionGame S).grundy subtractionGame_wellFounded_flip
          subtractionGame_isOutLocallyFinite (r + p) =
        (subtractionGame S).grundy subtractionGame_wellFounded_flip
          subtractionGame_isOutLocallyFinite r := by
  let g := (subtractionGame S).grundy subtractionGame_wellFounded_flip
    subtractionGame_isOutLocallyFinite
  by_cases hM : M = 0
  · refine ⟨0, 1, le_rfl, by subst hM; simp, fun r _ ↦ ?_⟩
    have hsink : ∀ u : ℕ, (subtractionGame S).IsSink u := fun u ↦
      subtractionGame_isSink_iff.mpr fun d hdS hd1 ↦ by
        have := hS hdS (by omega); omega
    rw [grundy_eq_zero_of_isSink (hsink (r + 1)), grundy_eq_zero_of_isSink (hsink r)]
  · have hMpos : 1 ≤ M := Nat.pos_of_ne_zero hM
    let W : ℕ → (Fin M → Fin (M + 1)) := fun n i ↦
      ⟨g (n + i.val), Nat.lt_succ_of_le (subtractionGame_grundy_le_of_bdd hS (n + i.val))⟩
    have hcard : Fintype.card (Fin M → Fin (M + 1)) < Fintype.card (Fin ((M + 1) ^ M + 1)) := by
      simp [Fintype.card_pi, Fintype.card_fin]
    obtain ⟨a, b, hab, hWab⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin ((M + 1) ^ M + 1) ↦ W k.val) hcard
    have hex : ∃ n₀ p : ℕ, 1 ≤ p ∧ n₀ + p ≤ (M + 1) ^ M ∧ W (n₀ + p) = W n₀ := by
      have ha : a.val ≤ (M + 1) ^ M := Nat.le_of_lt_succ a.isLt
      have hb : b.val ≤ (M + 1) ^ M := Nat.le_of_lt_succ b.isLt
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact ⟨a.val, b.val - a.val, by omega, by omega,
          by rw [Nat.add_sub_of_le (le_of_lt hlt)]; exact hWab.symm⟩
      · exact ⟨b.val, a.val - b.val, by omega, by omega,
          by rw [Nat.add_sub_of_le (le_of_lt hgt)]; exact hWab⟩
    obtain ⟨n₀, p, hp, hnp, hW0⟩ := hex
    have hstep : ∀ {u v : ℕ}, W u = W v → g (u + M) = g (v + M) := by
      intro u v huv
      have hset : g '' (subtractionGame S).outNeighborSet (u + M) =
          g '' (subtractionGame S).outNeighborSet (v + M) := by
        ext x
        simp only [Set.mem_image, mem_outNeighborSet_iff, subtractionGame_adj_iff]
        constructor
        · rintro ⟨_, ⟨d, hdS, hd1, _, rfl⟩, rfl⟩
          have hdM : d ≤ M := hS hdS (by omega)
          let idx : Fin M := ⟨M - d, by omega⟩
          have hval : g (u + idx.val) = g (v + idx.val) := congrArg (fun f ↦ (f idx).val) huv
          refine ⟨v + M - d, ⟨d, hdS, hd1, by omega, rfl⟩, ?_⟩
          have hu : u + M - d = u + idx.val := by dsimp [idx]; omega
          have hv : v + M - d = v + idx.val := by dsimp [idx]; omega
          rw [hu, hv, hval]
        · rintro ⟨_, ⟨d, hdS, hd1, _, rfl⟩, rfl⟩
          have hdM : d ≤ M := hS hdS (by omega)
          let idx : Fin M := ⟨M - d, by omega⟩
          have hval : g (u + idx.val) = g (v + idx.val) := congrArg (fun f ↦ (f idx).val) huv
          refine ⟨u + M - d, ⟨d, hdS, hd1, by omega, rfl⟩, ?_⟩
          have hu : u + M - d = u + idx.val := by dsimp [idx]; omega
          have hv : v + M - d = v + idx.val := by dsimp [idx]; omega
          rw [hu, hv, hval]
      change (subtractionGame S).grundy _ _ (u + M) = (subtractionGame S).grundy _ _ (v + M)
      rw [grundy_def, grundy_def]
      exact Nat.mex_congr hset
    have hW_shift : ∀ k : ℕ, W (n₀ + k + p) = W (n₀ + k) := by
      intro k
      induction k with
      | zero => simpa using hW0
      | succ k ih =>
        ext i
        by_cases hi : i.val + 1 < M
        · let j : Fin M := ⟨i.val + 1, hi⟩
          have hj := congrArg (fun f ↦ (f j).val) ih
          dsimp only [W, j] at hj ⊢
          have h1 : n₀ + (k + 1) + p + i.val = n₀ + k + p + (i.val + 1) := by omega
          have h2 : n₀ + (k + 1) + i.val = n₀ + k + (i.val + 1) := by omega
          rw [h1, h2, hj]
        · have hiM : i.val + 1 = M := by omega
          have htop := hstep ih
          dsimp only [W]
          have h1 : n₀ + (k + 1) + p + i.val = n₀ + k + p + M := by omega
          have h2 : n₀ + (k + 1) + i.val = n₀ + k + M := by omega
          rw [h1, h2, htop]
    refine ⟨n₀, p, hp, hnp, fun r hr ↦ ?_⟩
    let z : Fin M := ⟨0, hMpos⟩
    have hz := congrArg (fun f ↦ (f z).val) (hW_shift (r - n₀))
    dsimp only [W, z] at hz
    have h1 : n₀ + (r - n₀) + p + 0 = r + p := by omega
    have h2 : n₀ + (r - n₀) + 0 = r := by omega
    rw [h1, h2] at hz
    exact hz

/-- **Guy–Smith Normal-Play Ultimate Periodicity.** If all positive steps in `S : Set ℕ` are
bounded above by `M : ℕ`, then the Grundy sequence of `subtractionGame S` is ultimately periodic:
there exist `n₀ p : ℕ` with `1 ≤ p` such that `grundy (r + p) = grundy r` for all `r ≥ n₀`. -/
theorem exists_grundy_periodic_subtractionGame_of_bdd {S : Set ℕ} {M : ℕ}
    (hS : ∀ ⦃d : ℕ⦄, d ∈ S → d ≠ 0 → d ≤ M) :
    ∃ n₀ p : ℕ, 1 ≤ p ∧ ∀ r ≥ n₀,
      (subtractionGame S).grundy subtractionGame_wellFounded_flip
          subtractionGame_isOutLocallyFinite (r + p) =
        (subtractionGame S).grundy subtractionGame_wellFounded_flip
          subtractionGame_isOutLocallyFinite r := by
  obtain ⟨n₀, p, hp, _, hper⟩ := exists_grundy_periodic_subtractionGame_of_bdd_le hS
  exact ⟨n₀, p, hp, hper⟩

/-- **Guy–Smith Quantitative Misère-Play Ultimate Periodicity.** If all positive steps in `S` are
bounded above by `M : ℕ`, there exist `m₀` and `1 ≤ q` with `m₀ + q ≤ 2 ^ M` such that
`IsMiserePPosition (r + q) ↔ IsMiserePPosition r` for all `r ≥ m₀`. -/
theorem exists_isMiserePPosition_periodic_subtractionGame_of_bdd_le {S : Set ℕ} {M : ℕ}
    (hS : ∀ ⦃d : ℕ⦄, d ∈ S → d ≠ 0 → d ≤ M) :
    ∃ m₀ q : ℕ, 1 ≤ q ∧ m₀ + q ≤ 2 ^ M ∧ ∀ r ≥ m₀,
      ((subtractionGame S).IsMiserePPosition subtractionGame_wellFounded_flip (r + q) ↔
        (subtractionGame S).IsMiserePPosition subtractionGame_wellFounded_flip r) := by
  classical
  let P : ℕ → Prop := (subtractionGame S).IsMiserePPosition subtractionGame_wellFounded_flip
  by_cases hpos : ∃ d ∈ S, 1 ≤ d
  · obtain ⟨d₀, hd₀S, hd₀1⟩ := hpos
    have hd₀M : d₀ ≤ M := hS hd₀S (by omega)
    have hMpos : 1 ≤ M := le_trans hd₀1 hd₀M
    let W : ℕ → (Fin M → Bool) := fun n i ↦ decide (P (n + i.val))
    have hcard : Fintype.card (Fin M → Bool) < Fintype.card (Fin (2 ^ M + 1)) := by
      simp [Fintype.card_pi, Fintype.card_fin]
    obtain ⟨a, b, hab, hWab⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (2 ^ M + 1) ↦ W k.val) hcard
    have hex : ∃ m₀ q : ℕ, 1 ≤ q ∧ m₀ + q ≤ 2 ^ M ∧ W (m₀ + q) = W m₀ := by
      have ha : a.val ≤ 2 ^ M := Nat.le_of_lt_succ a.isLt
      have hb : b.val ≤ 2 ^ M := Nat.le_of_lt_succ b.isLt
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact ⟨a.val, b.val - a.val, by omega, by omega,
          by rw [Nat.add_sub_of_le (le_of_lt hlt)]; exact hWab.symm⟩
      · exact ⟨b.val, a.val - b.val, by omega, by omega,
          by rw [Nat.add_sub_of_le (le_of_lt hgt)]; exact hWab⟩
    obtain ⟨m₀, q, hq, hmq, hW0⟩ := hex
    have hstep : ∀ {u v : ℕ}, W u = W v → (P (u + M) ↔ P (v + M)) := by
      intro u v huv
      change (subtractionGame S).IsMiserePPosition _ (u + M) ↔
        (subtractionGame S).IsMiserePPosition _ (v + M)
      rw [isMiserePPosition_iff_exists_and_forall, isMiserePPosition_iff_exists_and_forall]
      have hex_u : ∃ t : ℕ, (subtractionGame S).Adj (u + M) t :=
        ⟨u + M - d₀, d₀, hd₀S, hd₀1, by omega, rfl⟩
      have hex_v : ∃ t : ℕ, (subtractionGame S).Adj (v + M) t :=
        ⟨v + M - d₀, d₀, hd₀S, hd₀1, by omega, rfl⟩
      refine and_congr (iff_of_true hex_u hex_v) ⟨fun hall t hvt ↦ ?_, fun hall t hut ↦ ?_⟩
      · obtain ⟨d, hdS, hd1, _, rfl⟩ := subtractionGame_adj_iff.mp hvt
        have hdM : d ≤ M := hS hdS (by omega)
        let idx : Fin M := ⟨M - d, by omega⟩
        have hiff : P (u + idx.val) ↔ P (v + idx.val) :=
          decide_eq_decide.mp (congrFun huv idx)
        have hu : u + M - d = u + idx.val := by dsimp [idx]; omega
        have hv : v + M - d = v + idx.val := by dsimp [idx]; omega
        change ¬ P (v + M - d)
        rw [hv, ← hiff, ← hu]
        exact hall (u + M - d) ⟨d, hdS, hd1, by omega, rfl⟩
      · obtain ⟨d, hdS, hd1, _, rfl⟩ := subtractionGame_adj_iff.mp hut
        have hdM : d ≤ M := hS hdS (by omega)
        let idx : Fin M := ⟨M - d, by omega⟩
        have hiff : P (u + idx.val) ↔ P (v + idx.val) :=
          decide_eq_decide.mp (congrFun huv idx)
        have hu : u + M - d = u + idx.val := by dsimp [idx]; omega
        have hv : v + M - d = v + idx.val := by dsimp [idx]; omega
        change ¬ P (u + M - d)
        rw [hu, hiff, ← hv]
        exact hall (v + M - d) ⟨d, hdS, hd1, by omega, rfl⟩
    have hW_shift : ∀ k : ℕ, W (m₀ + k + q) = W (m₀ + k) := by
      intro k
      induction k with
      | zero => simpa using hW0
      | succ k ih =>
        ext i
        by_cases hi : i.val + 1 < M
        · let j : Fin M := ⟨i.val + 1, hi⟩
          have hj := congrFun ih j
          dsimp only [W, j] at hj ⊢
          have h1 : m₀ + (k + 1) + q + i.val = m₀ + k + q + (i.val + 1) := by omega
          have h2 : m₀ + (k + 1) + i.val = m₀ + k + (i.val + 1) := by omega
          rw [h1, h2, hj]
        · have hiM : i.val + 1 = M := by omega
          have htop : decide (P (m₀ + k + q + M)) = decide (P (m₀ + k + M)) :=
            decide_eq_decide.mpr (hstep ih)
          dsimp only [W]
          have h1 : m₀ + (k + 1) + q + i.val = m₀ + k + q + M := by omega
          have h2 : m₀ + (k + 1) + i.val = m₀ + k + M := by omega
          rw [h1, h2, htop]
    refine ⟨m₀, q, hq, hmq, fun r hr ↦ ?_⟩
    let z : Fin M := ⟨0, hMpos⟩
    have hz : P (m₀ + (r - m₀) + q + 0) ↔ P (m₀ + (r - m₀) + 0) :=
      decide_eq_decide.mp (congrFun (hW_shift (r - m₀)) z)
    have h1 : m₀ + (r - m₀) + q + 0 = r + q := by omega
    have h2 : m₀ + (r - m₀) + 0 = r := by omega
    rwa [h1, h2] at hz
  · refine ⟨0, 1, le_rfl, by simpa using Nat.one_le_two_pow, fun r _ ↦ ?_⟩
    push Not at hpos
    have hsink : ∀ u : ℕ, (subtractionGame S).IsSink u := fun u ↦
      subtractionGame_isSink_iff.mpr fun d hdS hd1 ↦ by
        have := hpos d hdS; omega
    exact iff_of_false (not_isMiserePPosition_of_isSink (hsink (r + 1)))
      (not_isMiserePPosition_of_isSink (hsink r))

/-- **Guy–Smith Misère-Play Ultimate Periodicity.** If all positive steps in `S : Set ℕ` are
bounded above by `M : ℕ`, then `IsMiserePPosition` on `subtractionGame S` is ultimately periodic:
there exist `m₀ q : ℕ` with `1 ≤ q` such that `IsMiserePPosition (r + q) ↔ IsMiserePPosition r`
for all `r ≥ m₀`. -/
theorem exists_isMiserePPosition_periodic_subtractionGame_of_bdd {S : Set ℕ} {M : ℕ}
    (hS : ∀ ⦃d : ℕ⦄, d ∈ S → d ≠ 0 → d ≤ M) :
    ∃ m₀ q : ℕ, 1 ≤ q ∧ ∀ r ≥ m₀,
      ((subtractionGame S).IsMiserePPosition subtractionGame_wellFounded_flip (r + q) ↔
        (subtractionGame S).IsMiserePPosition subtractionGame_wellFounded_flip r) := by
  obtain ⟨m₀, q, hq, _, hper⟩ := exists_isMiserePPosition_periodic_subtractionGame_of_bdd_le hS
  exact ⟨m₀, q, hq, hper⟩

private lemma iterate_period_eq {α : Type*} {f : ℕ → α} {n₀ p : ℕ}
    (hp : ∀ r ≥ n₀, f (r + p) = f r) :
    ∀ (k : ℕ) {r : ℕ}, n₀ ≤ r → f (r + p * k) = f r := by
  intro k
  induction k with
  | zero => intro r _; simp
  | succ k ih =>
    intro r hr
    have h1 : r + p * (k + 1) = (r + p * k) + p := by ring
    rw [h1, hp (r + p * k) (Nat.le_add_right_of_le hr), ih hr]

/-- **Simultaneous Guy–Smith Normal and Misère Periodicity.** If all positive steps in `S : Set ℕ`
are bounded above by `M : ℕ`, then there exist a threshold `N₀ : ℕ` and a common positive period
`P ≥ 1` simultaneously governing both `grundy` and `IsMiserePPosition` on `subtractionGame S`. -/
theorem exists_grundy_and_isMiserePPosition_periodic_subtractionGame_of_bdd {S : Set ℕ} {M : ℕ}
    (hS : ∀ ⦃d : ℕ⦄, d ∈ S → d ≠ 0 → d ≤ M) :
    ∃ N₀ P : ℕ, 1 ≤ P ∧
      (∀ r ≥ N₀,
        (subtractionGame S).grundy subtractionGame_wellFounded_flip
            subtractionGame_isOutLocallyFinite (r + P) =
          (subtractionGame S).grundy subtractionGame_wellFounded_flip
            subtractionGame_isOutLocallyFinite r) ∧
      (∀ r ≥ N₀,
        ((subtractionGame S).IsMiserePPosition subtractionGame_wellFounded_flip (r + P) ↔
          (subtractionGame S).IsMiserePPosition subtractionGame_wellFounded_flip r)) := by
  classical
  obtain ⟨n₀, p, hp1, hgp⟩ := exists_grundy_periodic_subtractionGame_of_bdd hS
  obtain ⟨m₀, q, hq1, hmp⟩ := exists_isMiserePPosition_periodic_subtractionGame_of_bdd hS
  refine ⟨max n₀ m₀, p * q, Nat.mul_pos hp1 hq1, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · exact iterate_period_eq hgp q (le_of_max_le_left hr)
  · let f : ℕ → Bool := fun u ↦
      decide ((subtractionGame S).IsMiserePPosition subtractionGame_wellFounded_flip u)
    have hdec : ∀ u ≥ m₀, f (u + q) = f u := fun u hu ↦ decide_eq_decide.mpr (hmp u hu)
    have hmul : p * q = q * p := Nat.mul_comm p q
    rw [hmul]
    exact decide_eq_decide.mp (iterate_period_eq (f := f) hdec p (le_of_max_le_right hr))

/-- **Guy–Smith Normal-Play Periodicity for Finite Step Sets.** Every finite subtraction set
`S : Finset ℕ` has an ultimately periodic Grundy sequence in `subtractionGame (S : Set ℕ)`. -/
theorem exists_grundy_periodic_subtractionGame_finset (S : Finset ℕ) :
    ∃ n₀ p : ℕ, 1 ≤ p ∧ ∀ r ≥ n₀,
      (subtractionGame (S : Set ℕ)).grundy subtractionGame_wellFounded_flip
          subtractionGame_isOutLocallyFinite (r + p) =
        (subtractionGame (S : Set ℕ)).grundy subtractionGame_wellFounded_flip
          subtractionGame_isOutLocallyFinite r :=
  exists_grundy_periodic_subtractionGame_of_bdd (M := S.sup id) fun _ hdS _ ↦
    Finset.le_sup (f := id) (Finset.mem_coe.mp hdS)

/-- **Guy–Smith Misère-Play Periodicity for Finite Step Sets.** Every finite subtraction set
`S : Finset ℕ` has ultimately periodic misère P-positions in `subtractionGame (S : Set ℕ)`. -/
theorem exists_isMiserePPosition_periodic_subtractionGame_finset (S : Finset ℕ) :
    ∃ m₀ q : ℕ, 1 ≤ q ∧ ∀ r ≥ m₀,
      ((subtractionGame (S : Set ℕ)).IsMiserePPosition subtractionGame_wellFounded_flip (r + q) ↔
        (subtractionGame (S : Set ℕ)).IsMiserePPosition subtractionGame_wellFounded_flip r) :=
  exists_isMiserePPosition_periodic_subtractionGame_of_bdd (M := S.sup id) fun _ hdS _ ↦
    Finset.le_sup (f := id) (Finset.mem_coe.mp hdS)

end GuySmithPeriodicity

/-! ### 3. Contiguous Subtraction Games $S_m = \{1, \dots, m\}$ and Non-Contiguous Benchmarks -/

section ContiguousSubtraction

/-- Along any move `r → r'` in the contiguous subtraction game `subtractionGame (Set.Icc 1 m)`, the
residues modulo `m + 1` of `r` and `r'` are distinct. -/
theorem subtractionGame_Icc_grundy_ne_of_adj {m r r' : ℕ}
    (hadj : (subtractionGame (Set.Icc 1 m)).Adj r r') :
    r' % (m + 1) ≠ r % (m + 1) := by
  obtain ⟨d, ⟨hd1, hdm⟩, _, hdr, rfl⟩ := subtractionGame_adj_iff.mp hadj
  intro hmod
  have h1 : (r - d + d) % (m + 1) = (r + d) % (m + 1) := Nat.ModEq.add_right d hmod
  rw [Nat.sub_add_cancel hdr] at h1
  have h2 : (r + 0) % (m + 1) = (r + d) % (m + 1) := by simpa using h1
  have h3 : 0 % (m + 1) = d % (m + 1) := Nat.ModEq.add_left_cancel' r h2
  rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : d < m + 1)] at h3
  omega

/-- Along any move `r → r'` in `boundedSubtractionGame (Set.Icc 1 m) N`, the residues modulo `m + 1`
are distinct. -/
theorem boundedSubtractionGame_Icc_grundy_ne_of_adj {m N : ℕ} {r r' : Fin (N + 1)}
    (hadj : (boundedSubtractionGame (Set.Icc 1 m) N).Adj r r') :
    r'.val % (m + 1) ≠ r.val % (m + 1) := by
  obtain ⟨d, hd, hd1, hdr, heq⟩ := boundedSubtractionGame_adj_iff.mp hadj
  rw [heq]
  exact subtractionGame_Icc_grundy_ne_of_adj ⟨d, hd, hd1, hdr, rfl⟩

/-- Every target residue `b < r % (m + 1)` is reachable in one move of
`subtractionGame (Set.Icc 1 m)`. -/
theorem subtractionGame_Icc_exists_adj_grundy_eq {m r b : ℕ} (hb : b < r % (m + 1)) :
    ∃ r' : ℕ, (subtractionGame (Set.Icc 1 m)).Adj r r' ∧ r' % (m + 1) = b := by
  have hrmod_lt : r % (m + 1) < m + 1 := Nat.mod_lt r (Nat.succ_pos m)
  have hrmod_le : r % (m + 1) ≤ r := Nat.mod_le r (m + 1)
  let d : ℕ := r % (m + 1) - b
  refine ⟨r - d, ⟨d, ⟨by omega, by omega⟩, by omega, by omega, rfl⟩, ?_⟩
  have hdecomp : r - d = (m + 1) * (r / (m + 1)) + b := by
    have hdiv := (Nat.div_add_mod r (m + 1)).symm
    dsimp only [d]
    omega
  rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_trans hb hrmod_lt)]

/-- Every target residue `b < r.1 % (m + 1)` is reachable in one move of
`boundedSubtractionGame (Set.Icc 1 m) N`. -/
theorem boundedSubtractionGame_Icc_exists_adj_grundy_eq {m N : ℕ} {r : Fin (N + 1)} {b : ℕ}
    (hb : b < r.val % (m + 1)) :
    ∃ r' : Fin (N + 1), (boundedSubtractionGame (Set.Icc 1 m) N).Adj r r' ∧
      r'.val % (m + 1) = b := by
  obtain ⟨r', hadj, hmod⟩ := subtractionGame_Icc_exists_adj_grundy_eq hb
  have hlt : r' < r.val := subtractionGame_lt_of_adj hadj
  obtain ⟨d, hd, hd1, hdr, heq⟩ := subtractionGame_adj_iff.mp hadj
  exact ⟨⟨r', lt_trans hlt r.isLt⟩, ⟨d, hd, hd1, hdr, heq⟩, hmod⟩

/-- **Grundy Formula for Contiguous Subtraction Games.** For all `m r : ℕ`, the Grundy value of `r`
in `subtractionGame (Set.Icc 1 m)` equals `r % (m + 1)`. -/
@[simp, grind =]
theorem subtractionGame_Icc_grundy (m r : ℕ) :
    (subtractionGame (Set.Icc 1 m)).grundy subtractionGame_wellFounded_flip
        subtractionGame_isOutLocallyFinite r = r % (m + 1) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    refine grundy_eq_iff.mpr ⟨fun r' hadj ↦ ?_, fun b hb ↦ ?_⟩
    · rw [ih r' (subtractionGame_lt_of_adj hadj)]
      exact subtractionGame_Icc_grundy_ne_of_adj hadj
    · obtain ⟨r', hadj, hmod⟩ := subtractionGame_Icc_exists_adj_grundy_eq hb
      exact ⟨r', hadj, (ih r' (subtractionGame_lt_of_adj hadj)).trans hmod⟩

/-- **Grundy Formula for Bounded Contiguous Subtraction Games.** For all `m N : ℕ` and
`r : Fin (N + 1)`, the Grundy value of `r` in `boundedSubtractionGame (Set.Icc 1 m) N` equals
`r.1 % (m + 1)`. -/
@[grind =]
theorem boundedSubtractionGame_Icc_grundy (m N : ℕ) (r : Fin (N + 1)) :
    (boundedSubtractionGame (Set.Icc 1 m) N).grundy boundedSubtractionGame_wellFounded_flip
        boundedSubtractionGame_isOutLocallyFinite r = r.val % (m + 1) := by
  rw [boundedSubtractionGame_grundy_eq, subtractionGame_Icc_grundy]

/-- **Normal-Play P-Positions of Contiguous Subtraction Games (`ModEq` Form).** A heap size `r : ℕ`
is a normal-play P-position of `subtractionGame (Set.Icc 1 m)` if and only if `r ≡ 0 [MOD m + 1]`.
-/
theorem subtractionGame_Icc_isPPosition_iff (m r : ℕ) :
    (subtractionGame (Set.Icc 1 m)).IsPPosition subtractionGame_wellFounded_flip r ↔
      r ≡ 0 [MOD m + 1] := by
  rw [← grundy_eq_zero_iff_isPPosition (hfin := subtractionGame_isOutLocallyFinite),
    subtractionGame_Icc_grundy, Nat.ModEq, Nat.zero_mod]

/-- Remainder form (`r % (m + 1) = 0`) of `subtractionGame_Icc_isPPosition_iff`. -/
theorem subtractionGame_Icc_isPPosition_iff_mod_eq_zero (m r : ℕ) :
    (subtractionGame (Set.Icc 1 m)).IsPPosition subtractionGame_wellFounded_flip r ↔
      r % (m + 1) = 0 := by
  rw [subtractionGame_Icc_isPPosition_iff, Nat.ModEq, Nat.zero_mod]

/-- **Normal-Play P-Positions of Bounded Contiguous Subtraction Games.** A position
`r : Fin (N + 1)` is a normal-play P-position of `boundedSubtractionGame (Set.Icc 1 m) N` if and
only if `r.1 ≡ 0 [MOD m + 1]`. -/
theorem boundedSubtractionGame_Icc_isPPosition_iff (m N : ℕ) (r : Fin (N + 1)) :
    (boundedSubtractionGame (Set.Icc 1 m) N).IsPPosition boundedSubtractionGame_wellFounded_flip
        r ↔ r.val ≡ 0 [MOD m + 1] := by
  rw [boundedSubtractionGame_isPPosition_iff, subtractionGame_Icc_isPPosition_iff]

/-- For `1 ≤ m`, `0` is the unique sink of `subtractionGame (Set.Icc 1 m)`. -/
theorem subtractionGame_Icc_isSink_iff {m : ℕ} (hm : 1 ≤ m) {r : ℕ} :
    (subtractionGame (Set.Icc 1 m)).IsSink r ↔ r = 0 := by
  refine ⟨fun hs ↦ ?_, fun hr ↦ hr ▸ subtractionGame_isSink_zero⟩
  have hlt := (subtractionGame_isSink_iff.mp hs) 1 ⟨le_rfl, hm⟩ le_rfl
  omega

/-- **Misère P-Positions of Contiguous Subtraction Games (`r % (m + 1) = 1` Form).** For `1 ≤ m`, a
heap size `r : ℕ` is a misère P-position of `subtractionGame (Set.Icc 1 m)` if and only if
`r % (m + 1) = 1`. -/
theorem subtractionGame_Icc_isMiserePPosition_iff_mod_eq_one {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    (subtractionGame (Set.Icc 1 m)).IsMiserePPosition subtractionGame_wellFounded_flip r ↔
      r % (m + 1) = 1 := by
  refine isMiserePPosition_iff_of_kernel subtractionGame_wellFounded_flip
    (K := fun u : ℕ ↦ u % (m + 1) = 1) ?_ ?_ ?_ r
  · intro s hs hmod
    rw [(subtractionGame_Icc_isSink_iff hm).mp hs, Nat.zero_mod] at hmod
    exact Nat.zero_ne_one hmod
  · intro s t hs hst ht
    exact subtractionGame_Icc_grundy_ne_of_adj hst (ht.trans hs.symm)
  · intro s hns hne1
    have hspos : 1 ≤ s := by
      have hs0 : s ≠ 0 := (subtractionGame_Icc_isSink_iff hm).not.mp hns
      omega
    by_cases h0 : s % (m + 1) = 0
    · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
      have hkpos : 1 ≤ k := by
        rcases eq_or_ne k 0 with rfl | hk
        · simp at hspos
        · omega
      have hms : m ≤ (m + 1) * k :=
        le_trans (Nat.le_succ m) (Nat.le_mul_of_pos_right (m + 1) hkpos)
      refine ⟨(m + 1) * k - m, ⟨m, ⟨hm, le_rfl⟩, hm, hms, rfl⟩, ?_⟩
      have hdecomp : (m + 1) * k - m = (m + 1) * (k - 1) + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hkpos]
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
    · have hgt1 : 1 < s % (m + 1) := by omega
      exact subtractionGame_Icc_exists_adj_grundy_eq hgt1

/-- **Misère P-Positions of Contiguous Subtraction Games (`ModEq` Form).** For `1 ≤ m`, a heap size
`r : ℕ` is a misère P-position of `subtractionGame (Set.Icc 1 m)` if and only if
`r ≡ 1 [MOD m + 1]`. -/
theorem subtractionGame_Icc_isMiserePPosition_iff {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    (subtractionGame (Set.Icc 1 m)).IsMiserePPosition subtractionGame_wellFounded_flip r ↔
      r ≡ 1 [MOD m + 1] := by
  rw [subtractionGame_Icc_isMiserePPosition_iff_mod_eq_one hm, Nat.ModEq,
    Nat.mod_eq_of_lt (by omega : 1 < m + 1)]

/-- **Misère P-Positions of Bounded Contiguous Subtraction Games.** For `1 ≤ m`, `r : Fin (N + 1)`
is a misère P-position of `boundedSubtractionGame (Set.Icc 1 m) N` if and only if
`r.1 ≡ 1 [MOD m + 1]`. -/
theorem boundedSubtractionGame_Icc_isMiserePPosition_iff {m N : ℕ} (hm : 1 ≤ m)
    (r : Fin (N + 1)) :
    (boundedSubtractionGame (Set.Icc 1 m) N).IsMiserePPosition
        boundedSubtractionGame_wellFounded_flip r ↔ r.val ≡ 1 [MOD m + 1] := by
  rw [boundedSubtractionGame_isMiserePPosition_iff, subtractionGame_Icc_isMiserePPosition_iff hm]

/-- **Misère-Tameness of Contiguous Subtraction Games.** For every `m : ℕ` (including the empty-step
degenerate case `m = 0`), `subtractionGame (Set.Icc 1 m)` is misère-tame. -/
theorem subtractionGame_Icc_isMisereTame (m : ℕ) :
    (subtractionGame (Set.Icc 1 m)).IsMisereTame subtractionGame_wellFounded_flip
      subtractionGame_isOutLocallyFinite := by
  intro s hns hg0
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exfalso
    refine hns (subtractionGame_isSink_iff.mpr fun d hd _ ↦ ?_)
    have : 1 ≤ 0 := le_trans hd.1 hd.2
    omega
  · rw [subtractionGame_Icc_grundy] at hg0
    have hs0 : s ≠ 0 := (subtractionGame_Icc_isSink_iff hm).not.mp hns
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hg0
    have hkpos : 1 ≤ k := by
      rcases eq_or_ne k 0 with rfl | hk
      · exact (hs0 (Nat.mul_zero (m + 1))).elim
      · omega
    have hms : m ≤ (m + 1) * k :=
      le_trans (Nat.le_succ m) (Nat.le_mul_of_pos_right (m + 1) hkpos)
    refine ⟨(m + 1) * k - m, ⟨m, ⟨hm, le_rfl⟩, hm, hms, rfl⟩, ?_⟩
    rw [subtractionGame_Icc_grundy]
    have hdecomp : (m + 1) * k - m = (m + 1) * (k - 1) + 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel hkpos]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]

/-- **Misère-Tameness of Bounded Contiguous Subtraction Games.** For all `m N : ℕ`,
`boundedSubtractionGame (Set.Icc 1 m) N` is misère-tame. -/
theorem boundedSubtractionGame_Icc_isMisereTame (m N : ℕ) :
    (boundedSubtractionGame (Set.Icc 1 m) N).IsMisereTame boundedSubtractionGame_wellFounded_flip
      boundedSubtractionGame_isOutLocallyFinite :=
  (subtractionGame_Icc_isMisereTame m).boundedSubtractionGame N

/-- **Finiteness of the Plambeck–Siegel Misère Quotient of `subtractionGame (Set.Icc 1 m)`.** -/
theorem finite_misereQuotient_subtractionGame_Icc (m : ℕ) :
    Finite ((subtractionGame (Set.Icc 1 m)).MisereQuotient subtractionGame_wellFounded_flip) :=
  finite_misereQuotient_of_isMisereTame (subtractionGame_Icc_isMisereTame m)
    ⟨m, fun s ↦ by
      rw [subtractionGame_Icc_grundy]
      exact Nat.le_of_lt_succ (Nat.mod_lt s (Nat.succ_pos m))⟩

/-- **Finiteness of the Plambeck–Siegel Misère Quotient of**
`boundedSubtractionGame (Set.Icc 1 m) N`. -/
theorem finite_misereQuotient_boundedSubtractionGame_Icc (m N : ℕ) :
    Finite ((boundedSubtractionGame (Set.Icc 1 m) N).MisereQuotient
      boundedSubtractionGame_wellFounded_flip) :=
  finite_misereQuotient_of_isMisereTame (boundedSubtractionGame_Icc_isMisereTame m N)
    ⟨m, fun s ↦ by
      rw [boundedSubtractionGame_Icc_grundy]
      exact Nat.le_of_lt_succ (Nat.mod_lt s.val (Nat.succ_pos m))⟩

/-- **Non-Contiguous Subtraction Benchmark (`S = {1, 4}`).** In `subtractionGame {1, 4}`, a heap
size `r : ℕ` is a misère P-position if and only if `r % 5 = 1 ∨ r % 5 = 3`, exhibiting exact period
`5` with two losing residue classes per period rather than a single residue class. -/
theorem subtractionGame_pair_one_four_isMiserePPosition_iff (r : ℕ) :
    (subtractionGame ({1, 4} : Set ℕ)).IsMiserePPosition subtractionGame_wellFounded_flip r ↔
      r % 5 = 1 ∨ r % 5 = 3 := by
  refine isMiserePPosition_iff_of_kernel subtractionGame_wellFounded_flip
    (K := fun u : ℕ ↦ u % 5 = 1 ∨ u % 5 = 3) ?_ ?_ ?_ r
  · intro s hs hmod
    have hs0 : s = 0 := by
      have hlt := (subtractionGame_isSink_iff.mp hs) 1 (by simp) le_rfl
      omega
    subst hs0
    omega
  · intro s t hs hst ht
    obtain ⟨d, hd, _, hds, rfl⟩ := subtractionGame_adj_iff.mp hst
    rcases (by simpa using hd : d = 1 ∨ d = 4) with rfl | rfl <;> omega
  · intro s hns hnK
    have hspos : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      subst hs0
      exact hns subtractionGame_isSink_zero
    have hrem : s % 5 = 0 ∨ s % 5 = 2 ∨ s % 5 = 4 := by omega
    rcases hrem with h0 | h2 | h4
    · have hs4 : 4 ≤ s := by omega
      exact ⟨s - 4, ⟨4, by simp, by decide, hs4, rfl⟩, by omega⟩
    · exact ⟨s - 1, ⟨1, by simp, le_rfl, hspos, rfl⟩, by omega⟩
    · exact ⟨s - 1, ⟨1, by simp, le_rfl, hspos, rfl⟩, by omega⟩

end ContiguousSubtraction

end Digraph
