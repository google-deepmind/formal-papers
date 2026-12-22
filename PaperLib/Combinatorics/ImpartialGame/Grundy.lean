module

public import PaperLib.Combinatorics.ImpartialGame.Remoteness
public import PaperLib.SetTheory.Game.Impartial

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise

/-!
# Minimum Excluded Value, Berge Kernels, and the Sprague–Grundy Theory of Game Digraphs

This module develops the combinatorial Sprague–Grundy theory of impartial normal-play games on
directed graphs (`Digraph V`), connecting finite and set-level natural-number minimum excluded
values (`Finset.mex`, `Nat.mex`), Berge's kernel characterization of P-positions, the recursive
Grundy function on well-founded out-locally finite game digraphs, Conway pre-game realization
(`Digraph.toPGame`), disjunctive digraph sums (`Digraph.cartSum`), and the canonical Nim-heap
digraph (`Digraph.nimHeap`):

1. **Minimum excluded value on `ℕ`**:
   - Computable `Finset.mex` via `Finset.min'` on `Finset.range (s.card + 1) \ s`, with `sInf`
     characterization `Finset.mex_def`, exclusion/minimality laws, `@[simp, grind =]` uniqueness
     `Finset.mex_eq_iff`, cardinality bound `Finset.mex_le_card`, and evaluations on `∅`, `{0}`,
     and `Finset.range n`.
   - Set-level `Nat.mex` on finite sets `s : Set ℕ`, with `Nat.mex_def`, congruence, `@[simp]`
     characterizations, evaluation on `Set.Iio n`, and bridge `Nat.cast_mex_eq_ordinalMex` to
     `Ordinal.mex`.
2. **Berge kernel characterization of P-positions**:
   - `Digraph.isPPosition_iff_of_invariant` and `Digraph.isPPosition_iff_of_kernel`, characterizing
     `Digraph.IsPPosition` on forward-invariant subsets and globally as the unique internally
     stable and externally dominating vertex predicate (Berge kernel) on a well-founded digraph.
3. **Grundy function on game digraphs**:
   - `Digraph.grundy` on well-founded out-locally finite digraphs, with `Digraph.grundy_def`,
     option exclusion `Digraph.grundy_ne_of_adj`, option attainment `Digraph.exists_adj_grundy_eq`,
     uniqueness `Digraph.grundy_eq_iff`, P/N-position characterizations
     (`Digraph.grundy_eq_zero_iff_isPPosition`, `Digraph.grundy_ne_zero_iff_isNPosition`,
     `Digraph.grundy_pos_iff_isNPosition`), height bound `Digraph.grundy_le_height`, and
     isomorphism invariance `Digraph.Iso.grundy_eq`.
4. **Pre-game realization, disjunctive digraph sum, and Nim-heap digraph**:
   - `Digraph.toPGame` realizing every position of a well-founded game digraph as a symmetric
     impartial Conway pre-game (`Digraph.instIsImpartialToPGame`, `Digraph.isShort_toPGame`), with
     Grundy compatibility `Digraph.grundy_toPGame` and outcome bridges
     `Digraph.toPGame_equiv_zero_iff_isPPosition` and
     `Digraph.toPGame_fuzzy_zero_iff_isNPosition`.
   - Disjunctive (Cartesian) digraph sum `Digraph.cartSum` on `V × W` across independent universes,
     preserving reverse well-foundedness and out-local finiteness, together with the Sprague–Grundy
     XOR theorem `Digraph.grundy_cartSum`.
   - Canonical Nim-heap digraph `Digraph.nimHeap` on `ℕ` with `Digraph.grundy_nimHeap`, plus
     infinite-carrier non-vacuity witnesses on `nimHeap.cartSum nimHeap`.

## Main declarations

- `Finset.mex`, `Finset.mex_def`, `Finset.mex_eq_iff`, `Finset.mex_le_card`, `Finset.mex_range`
- `Nat.mex`, `Nat.mex_def`, `Nat.mex_eq_iff`, `Nat.mex_Iio`, `Nat.cast_mex_eq_ordinalMex`
- `Digraph.isPPosition_iff_of_invariant`, `Digraph.isPPosition_iff_of_kernel`
- `Digraph.grundy`, `Digraph.grundy_def`, `Digraph.grundy_eq_iff`,
  `Digraph.grundy_eq_zero_iff_isPPosition`, `Digraph.grundy_pos_iff_isNPosition`,
  `Digraph.grundy_le_height`, `Digraph.Iso.grundy_eq`
- `Digraph.toPGame`, `Digraph.instIsImpartialToPGame`, `Digraph.isShort_toPGame`,
  `Digraph.grundy_toPGame`, `Digraph.toPGame_equiv_zero_iff_isPPosition`,
  `Digraph.toPGame_fuzzy_zero_iff_isNPosition`
- `Digraph.cartSum`, `Digraph.cartSum_wellFounded_flip`, `Digraph.IsOutLocallyFinite.cartSum`,
  `Digraph.grundy_cartSum`
- `Digraph.nimHeap`, `Digraph.grundy_nimHeap`

## References

* Ryohei Miyadera, Hikaru Manabe, Shunsuke Nakamura, *Previous Player's Positions of Impartial
  Three-Dimensional Chocolate-Bar Games*, arXiv:2205.11884 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Function Set

/-! ### 1. Minimum excluded value on `ℕ` -/

namespace Finset

/-- The computable *minimum excluded value* (`mex`) of a finite set `s : Finset ℕ` of natural
numbers, defined as the minimum element of `Finset.range (s.card + 1) \ s` (which is nonempty by
the pigeonhole principle). -/
def mex (s : Finset ℕ) : ℕ :=
  (Finset.range (s.card + 1) \ s).min' <| by
    rw [← Finset.ne_empty_iff_nonempty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
    intro hsub
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega

private lemma mex_mem_sdiff (s : Finset ℕ) : s.mex ∈ Finset.range (s.card + 1) \ s :=
  Finset.min'_mem _ _

/-- `Finset.mex s` never belongs to `s`. -/
theorem mex_notMem (s : Finset ℕ) : s.mex ∉ s :=
  (Finset.mem_sdiff.mp (mex_mem_sdiff s)).2

/-- `Finset.mex s` is at most `s.card`. -/
theorem mex_le_card (s : Finset ℕ) : s.mex ≤ s.card := by
  have hmem := (Finset.mem_sdiff.mp (mex_mem_sdiff s)).1
  rw [Finset.mem_range] at hmem
  omega

/-- Every natural number `b ∉ s` is an upper bound for `s.mex`. -/
theorem mex_le_of_notMem {s : Finset ℕ} {b : ℕ} (hb : b ∉ s) : s.mex ≤ b := by
  by_cases hlt : b < s.card + 1
  · exact Finset.min'_le _ b (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt, hb⟩)
  · have hle := s.mex_le_card
    omega

/-- Every natural number strictly smaller than `s.mex` belongs to `s`. -/
theorem of_lt_mex {s : Finset ℕ} {b : ℕ} (h : b < s.mex) : b ∈ s := by
  by_contra hb
  exact (mex_le_of_notMem hb).not_gt h

/-- Set-infimum characterization of `Finset.mex`: `s.mex` equals `sInf (s : Set ℕ)ᶜ`. -/
lemma mex_def (s : Finset ℕ) : s.mex = sInf (s : Set ℕ)ᶜ := by
  have hmem_compl : s.mex ∈ (s : Set ℕ)ᶜ := by
    rw [Set.mem_compl_iff, Finset.mem_coe]
    exact s.mex_notMem
  refine le_antisymm ?_ (Nat.sInf_le hmem_compl)
  have hinf : sInf (s : Set ℕ)ᶜ ∈ (s : Set ℕ)ᶜ := Nat.sInf_mem ⟨s.mex, hmem_compl⟩
  rw [Set.mem_compl_iff, Finset.mem_coe] at hinf
  exact mex_le_of_notMem hinf

/-- Uniqueness characterization of `Finset.mex`: `s.mex = m` holds if and only if `m ∉ s` and every
`b < m` belongs to `s`. -/
@[simp]
theorem mex_eq_iff {s : Finset ℕ} {m : ℕ} : s.mex = m ↔ m ∉ s ∧ ∀ b < m, b ∈ s :=
  ⟨fun h ↦ h ▸ ⟨s.mex_notMem, fun _ hb ↦ of_lt_mex hb⟩,
    fun ⟨hm, hlt⟩ ↦ le_antisymm (mex_le_of_notMem hm)
      (not_lt.mp fun h ↦ s.mex_notMem (hlt s.mex h))⟩

/-- The minimum excluded value of the empty finset is `0`. -/
@[simp, grind =]
theorem mex_empty : (∅ : Finset ℕ).mex = 0 := rfl

/-- The minimum excluded value of `{0}` is `1`. -/
@[simp, grind =]
theorem mex_singleton_zero : ({0} : Finset ℕ).mex = 1 := rfl

/-- The minimum excluded value of `Finset.range n` is `n`. -/
@[simp, grind =]
theorem mex_range (n : ℕ) : (Finset.range n).mex = n := by
  refine mex_eq_iff.mpr ⟨?_, fun b hb ↦ Finset.mem_range.mpr hb⟩
  rw [Finset.mem_range]
  exact Nat.lt_irrefl n

end Finset

namespace Nat

/-- The *minimum excluded value* (`mex`) of a finite set `s : Set ℕ` of natural numbers, defined as
`hs.toFinset.mex`. -/
noncomputable def mex (s : Set ℕ) (hs : s.Finite) : ℕ :=
  hs.toFinset.mex

/-- Set-infimum characterization of `Nat.mex`: `Nat.mex s hs = sInf sᶜ`. -/
lemma mex_def (s : Set ℕ) (hs : s.Finite) : Nat.mex s hs = sInf sᶜ := by
  rw [mex, Finset.mex_def, Set.Finite.coe_toFinset]

/-- `Nat.mex` depends only on the underlying set `s` and is independent of the finiteness proof. -/
theorem mex_congr {s t : Set ℕ} {hs : s.Finite} {ht : t.Finite} (h : s = t) :
    Nat.mex s hs = Nat.mex t ht := by
  subst h
  rfl

/-- `Nat.mex s hs` never belongs to `s`. -/
theorem mex_notMem (s : Set ℕ) (hs : s.Finite) : Nat.mex s hs ∉ s := by
  rw [← hs.mem_toFinset]
  exact hs.toFinset.mex_notMem

/-- Every natural number `b ∉ s` is an upper bound for `Nat.mex s hs`. -/
theorem mex_le_of_notMem {s : Set ℕ} {hs : s.Finite} {b : ℕ} (hb : b ∉ s) :
    Nat.mex s hs ≤ b :=
  Finset.mex_le_of_notMem (by rwa [hs.mem_toFinset])

/-- Every natural number strictly smaller than `Nat.mex s hs` belongs to `s`. -/
theorem of_lt_mex {s : Set ℕ} {hs : s.Finite} {b : ℕ} (h : b < Nat.mex s hs) : b ∈ s :=
  hs.mem_toFinset.mp (Finset.of_lt_mex h)

/-- Uniqueness characterization of `Nat.mex`: `Nat.mex s hs = m` holds if and only if `m ∉ s` and
every `b < m` belongs to `s`. -/
@[simp]
theorem mex_eq_iff {s : Set ℕ} {hs : s.Finite} {m : ℕ} :
    Nat.mex s hs = m ↔ m ∉ s ∧ ∀ b < m, b ∈ s := by
  simp only [mex, Finset.mex_eq_iff, Set.Finite.mem_toFinset]

/-- The minimum excluded value of the empty set of natural numbers is `0`. -/
@[simp, grind =]
theorem mex_empty : Nat.mex ∅ Set.finite_empty = 0 :=
  mex_eq_iff.mpr ⟨Set.notMem_empty 0, fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩

/-- The minimum excluded value of `Set.Iio n` is `n`. -/
@[simp, grind =]
theorem mex_Iio (n : ℕ) : Nat.mex (Set.Iio n) (Set.finite_lt_nat n) = n :=
  mex_eq_iff.mpr ⟨Nat.lt_irrefl n, fun _ hb ↦ hb⟩

/-- Casting `Nat.mex s hs` to `Ordinal.{0}` agrees with `Ordinal.mex` of the cast image of `s`. -/
theorem cast_mex_eq_ordinalMex (s : Set ℕ) (hs : s.Finite) :
    ((Nat.mex s hs : ℕ) : Ordinal.{0}) = Ordinal.mex ((Nat.cast '' s) : Set Ordinal.{0}) := by
  symm
  refine Ordinal.mex_eq_iff.mpr ⟨?_, ?_⟩
  · rintro ⟨k, hk, hkeq⟩
    exact Nat.mex_notMem s hs (Nat.cast_inj.mp hkeq ▸ hk)
  · intro b hb
    obtain ⟨k, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hb.le
    exact ⟨k, Nat.of_lt_mex (Nat.cast_lt.mp hb), rfl⟩

end Nat

/-! ### 2. Berge kernel characterization of P-positions -/

namespace Digraph

section Kernel
variable {V : Type*}

/-- **Relative Berge Kernel Characterization.** On any forward-invariant vertex set `D` of a
digraph `G` with well-founded reverse move relation, if a predicate `K : V → Prop` is internally
stable on `D` (`s ∈ D`, `K s`, and `G.Adj s t` imply `¬ K t`) and externally dominating on `D`
(`s ∈ D` and `¬ K s` imply some option `t` of `s` satisfies `K t`), then `G.IsPPosition hwf`
agrees with `K` at every vertex of `D`. -/
theorem isPPosition_iff_of_invariant {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    {D : Set V} {K : V → Prop} (hD : ∀ ⦃s t : V⦄, s ∈ D → G.Adj s t → t ∈ D)
    (hstab : ∀ ⦃s t : V⦄, s ∈ D → K s → G.Adj s t → ¬ K t)
    (hdom : ∀ ⦃s : V⦄, s ∈ D → ¬ K s → ∃ t : V, G.Adj s t ∧ K t) {s : V} (hs : s ∈ D) :
    G.IsPPosition hwf s ↔ K s := by
  induction s using hwf.induction with
  | h s ih =>
    rw [isPPosition_iff]
    constructor
    · intro hall
      by_contra hns
      obtain ⟨t, hst, hKt⟩ := hdom hs hns
      exact hall t hst ((ih t hst (hD hs hst)).mpr hKt)
    · intro hKs t hst hPt
      exact hstab hs hKs hst ((ih t hst (hD hs hst)).mp hPt)

/-- **Berge Kernel Theorem.** In a digraph `G` with well-founded reverse move relation, if a
predicate `K : V → Prop` is internally stable (`K s` and `G.Adj s t` imply `¬ K t`) and externally
dominating (`¬ K s` implies some option `t` of `s` satisfies `K t`), then `K` coincides everywhere
with `G.IsPPosition hwf`. -/
theorem isPPosition_iff_of_kernel {G : Digraph V} (hwf : WellFounded (flip G.Adj)) {K : V → Prop}
    (hstab : ∀ ⦃s t : V⦄, K s → G.Adj s t → ¬ K t)
    (hdom : ∀ s : V, ¬ K s → ∃ t : V, G.Adj s t ∧ K t) (s : V) :
    G.IsPPosition hwf s ↔ K s :=
  isPPosition_iff_of_invariant hwf (D := Set.univ) (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun _ _ _ ↦ @hstab _ _) (fun u _ ↦ hdom u) (Set.mem_univ s)

end Kernel

/-! ### 3. Grundy function on well-founded out-locally-finite game digraphs -/

section Grundy
variable {V : Type*}

/-- The *Grundy function* (or *Sprague–Grundy value*) `G.grundy hwf hfin : V → ℕ` of a well-founded
out-locally finite impartial game digraph `G`, defined recursively along reverse moves as the
minimum excluded value of the Grundy values of out-neighbors. -/
noncomputable def grundy (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) : V → ℕ :=
  hwf.fix fun s f ↦
    ((hfin s).toFinset.attach.image fun t ↦ f t.val ((hfin s).mem_toFinset.mp t.property)).mex

/-- Recursive unfolding of `Digraph.grundy` via `Nat.mex` over `G.outNeighborSet s`. -/
lemma grundy_def (G : Digraph V) (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    (s : V) :
    G.grundy hwf hfin s =
      Nat.mex (G.grundy hwf hfin '' G.outNeighborSet s)
        ((hfin s).image (G.grundy hwf hfin)) := by
  conv_lhs => rw [grundy, WellFounded.fix_eq]
  change ((hfin s).toFinset.attach.image fun t ↦ G.grundy hwf hfin t.val).mex = _
  rw [Nat.mex]
  congr 1
  ext n
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Set.Finite.mem_toFinset, mem_image, mem_outNeighborSet_iff]
  exact ⟨fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩, fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩⟩

/-- `Digraph.grundy` is independent of the proof witnesses `hwf` and `hfin`. -/
theorem grundy_congr {G : Digraph V} {hwf₁ hwf₂ : WellFounded (flip G.Adj)}
    {hfin₁ hfin₂ : G.IsOutLocallyFinite} (s : V) :
    G.grundy hwf₁ hfin₁ s = G.grundy hwf₂ hfin₂ s := rfl

/-- No option of `s` has the same Grundy value as `s`. -/
theorem grundy_ne_of_adj {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s t : V} (hst : G.Adj s t) :
    G.grundy hwf hfin t ≠ G.grundy hwf hfin s := by
  intro heq
  rw [grundy_def G hwf hfin s] at heq
  exact Nat.mex_notMem _ ((hfin s).image (G.grundy hwf hfin)) ⟨t, hst, heq⟩

/-- Every natural number `b < G.grundy hwf hfin s` is attained as `G.grundy hwf hfin t` for some
option `t` of `s`. -/
theorem exists_adj_grundy_eq {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} {b : ℕ} (hb : b < G.grundy hwf hfin s) :
    ∃ t : V, G.Adj s t ∧ G.grundy hwf hfin t = b := by
  rw [grundy_def] at hb
  exact Nat.of_lt_mex hb

/-- Uniqueness characterization of `Digraph.grundy`: `G.grundy hwf hfin s = m` holds if and only if
no option of `s` has Grundy value `m` and every `b < m` is attained by some option of `s`. -/
theorem grundy_eq_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} {m : ℕ} :
    G.grundy hwf hfin s = m ↔
      (∀ t : V, G.Adj s t → G.grundy hwf hfin t ≠ m) ∧
        ∀ b < m, ∃ t : V, G.Adj s t ∧ G.grundy hwf hfin t = b := by
  rw [grundy_def, Nat.mex_eq_iff]
  simp only [mem_image, mem_outNeighborSet_iff, not_exists, not_and]

/-- Every sink (terminal position) has Grundy value `0`. -/
@[simp, grind =]
theorem grundy_eq_zero_of_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : G.IsSink s) :
    G.grundy hwf hfin s = 0 :=
  grundy_eq_iff.mpr ⟨fun t hst ↦ (hs t hst).elim, fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩

/-- A position has Grundy value `0` if and only if it is a P-position. -/
theorem grundy_eq_zero_iff_isPPosition {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} :
    G.grundy hwf hfin s = 0 ↔ G.IsPPosition hwf s :=
  (isPPosition_iff_of_kernel hwf
    (fun {_ _} hu huv ↦ hu ▸ grundy_ne_of_adj huv)
    (fun _ hu ↦ exists_adj_grundy_eq (Nat.pos_of_ne_zero hu)) s).symm

/-- A position has nonzero Grundy value if and only if it is an N-position. -/
theorem grundy_ne_zero_iff_isNPosition {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} :
    G.grundy hwf hfin s ≠ 0 ↔ G.IsNPosition hwf s := by
  rw [ne_eq, grundy_eq_zero_iff_isPPosition, isNPosition_iff_not_isPPosition]

/-- A position has positive Grundy value if and only if it is an N-position. -/
theorem grundy_pos_iff_isNPosition {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} :
    0 < G.grundy hwf hfin s ↔ G.IsNPosition hwf s := by
  rw [Nat.pos_iff_ne_zero, grundy_ne_zero_iff_isNPosition]

/-- The Grundy value of any position is bounded above by its longest-path height. -/
theorem grundy_le_height {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} (s : V) :
    G.grundy hwf hfin s ≤ G.height hwf hfin s := by
  induction s using hwf.induction with
  | h s ih =>
    by_contra! hlt
    obtain ⟨t, hst, ht⟩ := exists_adj_grundy_eq hlt
    have h1 := ih t hst
    have h2 := height_lt_of_adj (hwf := hwf) (hfin := hfin) hst
    omega

/-- Digraph isomorphisms preserve the Grundy function. -/
theorem Iso.grundy_eq {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (hwfG : WellFounded (flip G.Adj)) (hfinG : G.IsOutLocallyFinite)
    (hwfH : WellFounded (flip H.Adj)) (hfinH : H.IsOutLocallyFinite) (s : V) :
    H.grundy hwfH hfinH (φ s) = G.grundy hwfG hfinG s := by
  induction s using hwfG.induction with
  | h s ih =>
    refine grundy_eq_iff.mpr ⟨fun u hsu ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨t, rfl⟩ := φ.surjective u
      have hst : G.Adj s t := φ.map_rel_iff.mp hsu
      rw [ih t hst]
      exact grundy_ne_of_adj hst
    · obtain ⟨t, hst, ht⟩ := exists_adj_grundy_eq hb
      exact ⟨φ t, φ.map_rel_iff.mpr hst, (ih t hst).trans ht⟩

end Grundy

/-! ### 4. Pre-game realization, disjunctive digraph sum, and Nim-heap digraph -/

section ToPGame
universe u

/-- Canonical realization of a position `s` in a well-founded game digraph `G : Digraph V` as a
symmetric Conway pre-game `G.toPGame hwf s : SetTheory.PGame.{u}` in which both Left and Right move
along outgoing arcs `G.Adj s t`. -/
noncomputable def toPGame {V : Type u} (G : Digraph V) (hwf : WellFounded (flip G.Adj)) :
    V → SetTheory.PGame.{u} :=
  hwf.fix fun s f ↦
    SetTheory.PGame.mk {t : V // G.Adj s t} {t : V // G.Adj s t}
      (fun t ↦ f t.val t.property) (fun t ↦ f t.val t.property)

/-- Recursive unfolding equation for `Digraph.toPGame`. -/
theorem toPGame_def {V : Type u} (G : Digraph V) (hwf : WellFounded (flip G.Adj)) (s : V) :
    G.toPGame hwf s =
      SetTheory.PGame.mk {t : V // G.Adj s t} {t : V // G.Adj s t}
        (fun t ↦ G.toPGame hwf t.val) (fun t ↦ G.toPGame hwf t.val) :=
  hwf.fix_eq _ s

/-- Every pre-game `G.toPGame hwf s` arising from a well-founded game digraph is impartial. -/
instance instIsImpartialToPGame {V : Type u} (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (s : V) : SetTheory.PGame.IsImpartial (G.toPGame hwf s) := by
  induction s using hwf.induction with
  | h s ih =>
    rw [toPGame_def]
    exact @SetTheory.PGame.IsImpartial.of_symm {t : V // G.Adj s t}
      (fun t ↦ G.toPGame hwf t.val) (fun t ↦ ih t.val t.property)

/-- When `G` is out-locally finite, `G.toPGame hwf s` is a short (hereditarily finite) pre-game. -/
theorem isShort_toPGame {V : Type u} {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (s : V) :
    SetTheory.PGame.IsShort (G.toPGame hwf s) := by
  induction s using hwf.induction with
  | h s ih =>
    rw [toPGame_def]
    have : Finite {t : V // G.Adj s t} := (hfin s).to_subtype
    exact SetTheory.PGame.isShort_mk_iff.mpr
      ⟨inferInstance, inferInstance, fun t ↦ ih t.val t.property, fun t ↦ ih t.val t.property⟩

/-- The ordinal pre-game Grundy value of `G.toPGame hwf s` equals the natural-number digraph Grundy
value `G.grundy hwf hfin s` cast into `Ordinal.{u}`. -/
@[simp, grind =]
theorem grundy_toPGame {V : Type u} {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (s : V) :
    (G.toPGame hwf s).grundy = (G.grundy hwf hfin s : Ordinal.{u}) := by
  induction s using hwf.induction with
  | h s ih =>
    rw [toPGame_def, SetTheory.PGame.grundy_mk]
    refine Ordinal.mex_eq_iff.mpr ⟨?_, ?_⟩
    · rintro ⟨⟨t, hst⟩, ht⟩
      dsimp only at ht
      rw [ih t hst, Nat.cast_inj] at ht
      exact grundy_ne_of_adj hst ht
    · intro b hb
      obtain ⟨m, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hb.le
      obtain ⟨t, hst, ht⟩ := exists_adj_grundy_eq (Nat.cast_lt.mp hb)
      exact ⟨⟨t, hst⟩, by dsimp only; rw [ih t hst, ht]⟩

/-- The realized pre-game `G.toPGame hwf s` of a well-founded out-locally finite game digraph is
Conway-equivalent to the Nim heap of size `G.grundy hwf hfin s`. -/
theorem toPGame_equiv_nim_grundy {V : Type u} {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (s : V) :
    (G.toPGame hwf s).Equiv (SetTheory.PGame.nim (G.grundy hwf hfin s : Ordinal.{u})) :=
  SetTheory.PGame.IsImpartial.equiv_nim_iff.mpr (grundy_toPGame hwf hfin s)

/-- The realized pre-game `G.toPGame hwf s` is Conway-equivalent to `0` if and only if `s` is a
P-position of `G`. -/
theorem toPGame_equiv_zero_iff_isPPosition {V : Type u} {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (s : V) :
    (G.toPGame hwf s).Equiv 0 ↔ G.IsPPosition hwf s := by
  induction s using hwf.induction with
  | h s ih =>
    have hImp : SetTheory.PGame.IsImpartial
        (SetTheory.PGame.mk {t : V // G.Adj s t} {t : V // G.Adj s t}
          (fun t ↦ G.toPGame hwf t.val) (fun t ↦ G.toPGame hwf t.val)) :=
      toPGame_def G hwf s ▸ inferInstance
    rw [toPGame_def, @SetTheory.PGame.IsImpartial.equiv_zero_iff_forall_moveLeft_fuzzy_zero _ hImp,
      isPPosition_iff]
    simp only [SetTheory.PGame.leftMoves_mk, SetTheory.PGame.moveLeft_mk, Subtype.forall,
      ← SetTheory.PGame.IsImpartial.not_equiv_zero_iff_fuzzy_zero]
    exact forall₂_congr fun t hst ↦ (ih t hst).not

/-- The realized pre-game `G.toPGame hwf s` is fuzzy with `0` if and only if `s` is an N-position
of `G`. -/
theorem toPGame_fuzzy_zero_iff_isNPosition {V : Type u} {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (s : V) :
    (G.toPGame hwf s).Fuzzy 0 ↔ G.IsNPosition hwf s := by
  rw [← SetTheory.PGame.IsImpartial.not_equiv_zero_iff_fuzzy_zero,
    toPGame_equiv_zero_iff_isPPosition, isNPosition_iff_not_isPPosition]

end ToPGame

section CartSum
variable {V W : Type*}

/-- The *disjunctive sum* (or *Cartesian sum* / *box product*) `G.cartSum H` of two game digraphs
`G : Digraph V` and `H : Digraph W`, in which a move from `(s, t)` advances either the first
component in `G` or the second component in `H` while leaving the other component fixed. -/
def cartSum (G : Digraph V) (H : Digraph W) : Digraph (V × W) where
  Adj p q := (G.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ H.Adj p.2 q.2)

/-- Definitional unfolding of `Digraph.cartSum`. -/
lemma cartSum_def (G : Digraph V) (H : Digraph W) :
    G.cartSum H = ⟨fun p q ↦ (G.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ H.Adj p.2 q.2)⟩ := rfl

/-- Adjacency in `G.cartSum H` steps in `G` with the second coordinate fixed or steps in `H` with
the first coordinate fixed. -/
@[simp, grind =]
theorem cartSum_adj_iff {G : Digraph V} {H : Digraph W} {p q : V × W} :
    (G.cartSum H).Adj p q ↔ (G.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ H.Adj p.2 q.2) := .rfl

/-- If both `flip G.Adj` and `flip H.Adj` are well-founded, then `flip (G.cartSum H).Adj` is
well-founded. -/
theorem cartSum_wellFounded_flip {G : Digraph V} {H : Digraph W}
    (hwfG : WellFounded (flip G.Adj)) (hwfH : WellFounded (flip H.Adj)) :
    WellFounded (flip (G.cartSum H).Adj) := by
  refine ⟨fun ⟨s, t⟩ ↦ ?_⟩
  induction s using hwfG.induction generalizing t with
  | h s ihG =>
    induction t using hwfH.induction with
    | h t ihH =>
      refine Acc.intro (s, t) fun ⟨s', t'⟩ hadj ↦ ?_
      rcases hadj with ⟨hs', rfl⟩ | ⟨rfl, ht'⟩
      · exact ihG s' hs' t
      · exact ihH t' ht'

/-- Disjunctive sum preserves out-local finiteness of digraphs. -/
theorem IsOutLocallyFinite.cartSum {G : Digraph V} {H : Digraph W}
    (hfinG : G.IsOutLocallyFinite) (hfinH : H.IsOutLocallyFinite) :
    (G.cartSum H).IsOutLocallyFinite := by
  rintro ⟨s, t⟩
  have heq : (G.cartSum H).outNeighborSet (s, t) =
      ((fun s' ↦ (s', t)) '' G.outNeighborSet s) ∪
        ((fun t' ↦ (s, t')) '' H.outNeighborSet t) := by
    ext ⟨s', t'⟩
    simp only [mem_outNeighborSet_iff, cartSum_adj_iff, mem_union, mem_image, Prod.mk.injEq]
    constructor
    · rintro (⟨hs, rfl⟩ | ⟨rfl, ht⟩)
      · exact .inl ⟨s', hs, rfl, rfl⟩
      · exact .inr ⟨t', ht, rfl, rfl⟩
    · rintro (⟨u, hu, rfl, rfl⟩ | ⟨v, hv, rfl, rfl⟩)
      · exact .inl ⟨hu, rfl⟩
      · exact .inr ⟨rfl, hv⟩
  rw [heq]
  exact ((hfinG s).image _).union ((hfinH t).image _)

/-- **Sprague–Grundy Theorem for Disjunctive Digraph Sums.** On well-founded out-locally finite
game digraphs `G : Digraph V` and `H : Digraph W` across arbitrary independent universes, the
Grundy value of `(s, t)` in `G.cartSum H` equals the bitwise exclusive-or of the component Grundy
values. -/
@[simp, grind =]
theorem grundy_cartSum {G : Digraph V} {H : Digraph W}
    {hwfG : WellFounded (flip G.Adj)} {hfinG : G.IsOutLocallyFinite}
    {hwfH : WellFounded (flip H.Adj)} {hfinH : H.IsOutLocallyFinite}
    {hwfGH : WellFounded (flip (G.cartSum H).Adj)}
    {hfinGH : (G.cartSum H).IsOutLocallyFinite} (s : V) (t : W) :
    (G.cartSum H).grundy hwfGH hfinGH (s, t) =
      G.grundy hwfG hfinG s ^^^ H.grundy hwfH hfinH t := by
  induction s using hwfG.induction generalizing t with
  | h s ihG =>
    induction t using hwfH.induction with
    | h t ihH =>
      refine grundy_eq_iff.mpr ⟨fun ⟨s', t'⟩ hadj ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hadj with ⟨hs', rfl⟩ | ⟨rfl, ht'⟩
        · rw [ihG s' hs' t]
          intro hxor
          exact grundy_ne_of_adj hs'
            (by simpa only [Nat.xor_xor_cancel_right] using
              congrArg (· ^^^ H.grundy hwfH hfinH t) hxor)
        · rw [ihH t' ht']
          intro hxor
          exact grundy_ne_of_adj ht'
            (by simpa only [Nat.xor_xor_cancel_left] using
              congrArg (G.grundy hwfG hfinG s ^^^ ·) hxor)
      · rcases Nat.lt_xor_cases hb with hbx | hby
        · obtain ⟨s', hs', hgs'⟩ := exists_adj_grundy_eq hbx
          exact ⟨(s', t), .inl ⟨hs', rfl⟩,
            by rw [ihG s' hs' t, hgs', Nat.xor_xor_cancel_right]⟩
        · obtain ⟨t', ht', hgt'⟩ := exists_adj_grundy_eq hby
          exact ⟨(s, t'), .inr ⟨rfl, ht'⟩,
            by rw [ihH t' ht', hgt', Nat.xor_comm b, Nat.xor_xor_cancel_left]⟩

/-- In a disjunctive sum of well-founded out-locally finite game digraphs, `(s, t)` is a P-position
if and only if `s` and `t` have equal Grundy values. -/
theorem isPPosition_cartSum_iff {G : Digraph V} {H : Digraph W}
    {hwfG : WellFounded (flip G.Adj)} {hfinG : G.IsOutLocallyFinite}
    {hwfH : WellFounded (flip H.Adj)} {hfinH : H.IsOutLocallyFinite}
    {hwfGH : WellFounded (flip (G.cartSum H).Adj)} (s : V) (t : W) :
    (G.cartSum H).IsPPosition hwfGH (s, t) ↔
      G.grundy hwfG hfinG s = H.grundy hwfH hfinH t := by
  rw [← grundy_eq_zero_iff_isPPosition (hfin := hfinG.cartSum hfinH),
    grundy_cartSum (hwfG := hwfG) (hfinG := hfinG) (hwfH := hwfH) (hfinH := hfinH)]
  exact ⟨fun h ↦ by
      simpa only [Nat.xor_xor_cancel_right, Nat.zero_xor] using
        congrArg (· ^^^ H.grundy hwfH hfinH t) h,
    fun h ↦ by rw [h, Nat.xor_self]⟩

end CartSum

section NimHeap

/-- The canonical *Nim-heap digraph* on `ℕ`, in which a legal move from a heap of size `n` reduces
it to any strictly smaller heap size `m < n`. -/
def nimHeap : Digraph ℕ where
  Adj n m := m < n

/-- Definitional unfolding of `Digraph.nimHeap`. -/
lemma nimHeap_def : nimHeap = ⟨fun n m ↦ m < n⟩ := rfl

/-- Adjacency `nimHeap.Adj n m` holds if and only if `m < n`. -/
@[simp, grind =]
theorem nimHeap_adj_iff {n m : ℕ} : nimHeap.Adj n m ↔ m < n := .rfl

/-- The reverse move relation of `Digraph.nimHeap` is well-founded. -/
theorem nimHeap_wellFounded_flip : WellFounded (flip nimHeap.Adj) :=
  wellFounded_lt

/-- `Digraph.nimHeap` is out-locally finite (`outNeighborSet n = Set.Iio n`). -/
theorem nimHeap_isOutLocallyFinite : nimHeap.IsOutLocallyFinite :=
  fun n ↦ Set.finite_lt_nat n

/-- Every heap size `n : ℕ` in `Digraph.nimHeap` has Grundy value `n`. -/
@[simp, grind =]
theorem grundy_nimHeap (n : ℕ) :
    nimHeap.grundy nimHeap_wellFounded_flip nimHeap_isOutLocallyFinite n = n := by
  refine Nat.strongRecOn n fun k ih ↦ ?_
  refine grundy_eq_iff.mpr ⟨fun m hmk ↦ ?_, fun b hbk ↦ ⟨b, hbk, ih b hbk⟩⟩
  rw [ih m hmk]
  exact hmk.ne

/-- Non-vacuity witness on the infinite two-heap Nim digraph `nimHeap.cartSum nimHeap` (`ℕ × ℕ`):
`(0, 0)` is a terminal sink of Grundy value `0`; `(3, 3)` is a non-terminal P-position of Grundy
value `0` whose realized pre-game is Conway-equivalent to `0` (showing that `grundy = 0` strictly
generalizes `IsSink`); and `(3, 5)` is an N-position of Grundy value `6` whose realized pre-game is
fuzzy with `0` and admits the winning move `(3, 5) → (3, 3)`. -/
theorem nimHeap_cartSum_nonvacuity_witness :
    let G := nimHeap.cartSum nimHeap
    let hwf := cartSum_wellFounded_flip nimHeap_wellFounded_flip nimHeap_wellFounded_flip
    let hfin := nimHeap_isOutLocallyFinite.cartSum nimHeap_isOutLocallyFinite
    ({0, 1, 3} : Finset ℕ).mex = 2 ∧
      G.IsSink (0, 0) ∧
      ¬ G.IsSink (3, 3) ∧
      G.grundy hwf hfin (3, 3) = 0 ∧
      G.IsPPosition hwf (3, 3) ∧
      (G.toPGame hwf (3, 3)).Equiv 0 ∧
      G.grundy hwf hfin (3, 5) = 6 ∧
      G.IsNPosition hwf (3, 5) ∧
      (G.toPGame hwf (3, 5)).Fuzzy 0 ∧
      G.Adj (3, 5) (3, 3) := by
  dsimp only
  have hwf := cartSum_wellFounded_flip nimHeap_wellFounded_flip nimHeap_wellFounded_flip
  have hfin := nimHeap_isOutLocallyFinite.cartSum nimHeap_isOutLocallyFinite
  have hg33 : (nimHeap.cartSum nimHeap).grundy hwf hfin (3, 3) = 0 := by
    rw [grundy_cartSum (hwfG := nimHeap_wellFounded_flip) (hfinG := nimHeap_isOutLocallyFinite)
      (hwfH := nimHeap_wellFounded_flip) (hfinH := nimHeap_isOutLocallyFinite),
      grundy_nimHeap]
    decide
  have hP33 : (nimHeap.cartSum nimHeap).IsPPosition hwf (3, 3) :=
    grundy_eq_zero_iff_isPPosition.mp hg33
  have hg35 : (nimHeap.cartSum nimHeap).grundy hwf hfin (3, 5) = 6 := by
    rw [grundy_cartSum (hwfG := nimHeap_wellFounded_flip) (hfinG := nimHeap_isOutLocallyFinite)
      (hwfH := nimHeap_wellFounded_flip) (hfinH := nimHeap_isOutLocallyFinite),
      grundy_nimHeap, grundy_nimHeap]
    decide
  have hN35 : (nimHeap.cartSum nimHeap).IsNPosition hwf (3, 5) :=
    grundy_ne_zero_iff_isNPosition.mp (by omega)
  refine ⟨by decide, ?_, ?_, hg33, hP33,
    (toPGame_equiv_zero_iff_isPPosition hwf (3, 3)).mpr hP33,
    hg35, hN35,
    (toPGame_fuzzy_zero_iff_isNPosition hwf (3, 5)).mpr hN35,
    .inr ⟨rfl, nimHeap_adj_iff.mpr (by decide)⟩⟩
  · rintro ⟨a, b⟩ hab
    rcases hab with ⟨ha, -⟩ | ⟨-, hb⟩
    · exact Nat.not_lt_zero a ha
    · exact Nat.not_lt_zero b hb
  · intro hsink
    exact hsink (0, 3) (.inl ⟨nimHeap_adj_iff.mpr (by decide), rfl⟩)

end NimHeap

end Digraph
