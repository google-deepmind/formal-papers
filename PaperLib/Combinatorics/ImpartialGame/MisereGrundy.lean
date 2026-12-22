module

public import PaperLib.Combinatorics.ImpartialGame.Misere

/-!
# Misère Grundy Function, Conway Pairs, and Conway–Gurvich–Ho Classification

This module develops the misère Grundy function, Conway pairs, forward-closed induced subdigraph
transfer, and the Conway–Gurvich–Ho (CGH) classification of impartial game digraphs `G : Digraph V`
with well-founded reverse move relation `WellFounded (flip G.Adj)` and out-local finiteness
`G.IsOutLocallyFinite`, extending `PaperLib.Combinatorics.ImpartialGame.Grundy` and
`PaperLib.Combinatorics.ImpartialGame.Misere` under standard Lean axioms:

1. **Misère Grundy function**:
   - `Digraph.misereGrundy` defined by well-founded recursion along reverse moves (`1` at sinks, and
     `mex` of option values at non-sinks), with `Digraph.misereGrundy_def`,
     `Digraph.misereGrundy_congr`, `Digraph.misereGrundy_eq_one_of_isSink`,
     `Digraph.misereGrundy_eq_mex_of_not_isSink`, `Digraph.misereGrundy_ne_of_adj`,
     `Digraph.exists_adj_misereGrundy_eq`, `Digraph.misereGrundy_eq_iff`, outcome bridges
     `Digraph.misereGrundy_eq_zero_iff_isMiserePPosition`,
     `Digraph.misereGrundy_ne_zero_iff_isMisereNPosition`, and
     `Digraph.misereGrundy_pos_iff_isMisereNPosition`, plus isomorphism invariance
     `Digraph.Iso.misereGrundy_eq`.
2. **Conway pairs and forward-closed induced transfer**:
   - `Digraph.conwayPair s := (G.grundy hwf hfin s, G.misereGrundy hwf hfin s)` with
     `Digraph.conwayPair_def`, `Digraph.conwayPair_congr`, sink evaluation
     `Digraph.conwayPair_eq_of_isSink` (`(0, 1)`), and isomorphism invariance
     `Digraph.Iso.conwayPair_eq`;
   - forward-closed induced subdigraph transfer `Digraph.Induce.grundy_eq`,
     `Digraph.Induce.misereGrundy_eq`, and `Digraph.Induce.conwayPair_eq` (taking the induced
     reverse well-foundedness and out-local finiteness proofs as explicit hypotheses, noting
     `Digraph.IsOutLocallyFinite.induce` from `PaperLib.Combinatorics.Digraph.Boundary`).
3. **Conway–Gurvich–Ho (CGH) classification and canonical examples**:
   - `Digraph.IsForced`, `Digraph.IsMiserable`, `Digraph.IsPet`, and `Digraph.IsTame`, with
     definitional/characterization APIs, isomorphism invariance (`Digraph.Iso.isForced_iff`,
     `Digraph.Iso.isMiserable_iff`, `Digraph.Iso.isPet_iff`, `Digraph.Iso.isTame_iff`), and the
     hierarchy implications `Digraph.IsPet.isMiserable`, `Digraph.IsMiserable.isTame`, and
     `Digraph.IsPet.isTame`;
   - explicit evaluation on the canonical Nim-heap digraph `Digraph.nimHeap`
     (`Digraph.misereGrundy_nimHeap`, `Digraph.conwayPair_nimHeap`, `Digraph.nimHeap_isForced`,
     `Digraph.nimHeap_isMiserable`, `Digraph.nimHeap_isPet`, `Digraph.nimHeap_isTame`) together
     with separating finite digraph witnesses on `Fin 4` and `Fin 5`.

## Main declarations

- `Digraph.misereGrundy`, `Digraph.misereGrundy_def`, `Digraph.misereGrundy_eq_one_of_isSink`,
  `Digraph.misereGrundy_eq_mex_of_not_isSink`, `Digraph.misereGrundy_eq_iff`,
  `Digraph.misereGrundy_eq_zero_iff_isMiserePPosition`,
  `Digraph.misereGrundy_ne_zero_iff_isMisereNPosition`,
  `Digraph.misereGrundy_pos_iff_isMisereNPosition`, `Digraph.Iso.misereGrundy_eq`
- `Digraph.conwayPair`, `Digraph.conwayPair_def`, `Digraph.conwayPair_eq_of_isSink`,
  `Digraph.Iso.conwayPair_eq`
- `Digraph.Induce.grundy_eq`, `Digraph.Induce.misereGrundy_eq`, `Digraph.Induce.conwayPair_eq`
- `Digraph.IsForced`, `Digraph.IsMiserable`, `Digraph.IsPet`, `Digraph.IsTame`,
  `Digraph.IsPet.isMiserable`, `Digraph.IsMiserable.isTame`, `Digraph.IsPet.isTame`,
  `Digraph.Iso.isForced_iff`, `Digraph.Iso.isMiserable_iff`, `Digraph.Iso.isPet_iff`,
  `Digraph.Iso.isTame_iff`
- `Digraph.misereGrundy_nimHeap`, `Digraph.conwayPair_nimHeap`, `Digraph.nimHeap_isForced`,
  `Digraph.nimHeap_isMiserable`, `Digraph.nimHeap_isPet`, `Digraph.nimHeap_isTame`,
  `Digraph.exists_fin_four_isPet_and_not_isForced`, `Digraph.exists_fin_five_not_isTame`

## References

* Eric Gottlieb, Dawood Khatana, Matjaž Krnc, Peter Muršič, Ismael Qureshi, *Row Impartial
  Terminus*, arXiv:2509.03390 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

open Function Relation Set

namespace Digraph

/-! ### 1. Misère Grundy function -/

section MisereGrundy
variable {V : Type*}

private lemma not_nonempty_outNeighborSet_of_isSink {G : Digraph V} {s : V} (hs : G.IsSink s) :
    ¬ (G.outNeighborSet s).Nonempty := by
  rw [Set.not_nonempty_iff_eq_empty]
  exact isSink_iff_outNeighborSet_eq_empty.mp hs

private lemma not_isSink_iff_nonempty_outNeighborSet {G : Digraph V} {s : V} :
    ¬ G.IsSink s ↔ (G.outNeighborSet s).Nonempty := by
  rw [isSink_iff_outNeighborSet_eq_empty, ← ne_eq, Set.ne_empty_iff_nonempty]

/-- The *misère Grundy function* `G.misereGrundy hwf hfin : V → ℕ` of a well-founded out-locally
finite impartial game digraph `G`, defined recursively along reverse moves as `1` at terminal
sinks and the minimum excluded value (`mex`) of the misère Grundy values of out-neighbors at
non-sinks. -/
noncomputable def misereGrundy (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) : V → ℕ :=
  hwf.fix fun s f ↦ by
    classical
    exact if _hs : (G.outNeighborSet s).Nonempty then
      ((hfin s).toFinset.attach.image fun t ↦ f t.val ((hfin s).mem_toFinset.mp t.property)).mex
    else 1

/-- Recursive unfolding of `Digraph.misereGrundy` via `Nat.mex` over `G.outNeighborSet s` at
non-sinks and `1` at sinks. -/
lemma misereGrundy_def (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (s : V) :
    G.misereGrundy hwf hfin s =
      @ite _ (G.outNeighborSet s).Nonempty (Classical.propDecidable _)
        (Nat.mex (G.misereGrundy hwf hfin '' G.outNeighborSet s)
          ((hfin s).image (G.misereGrundy hwf hfin)))
        1 := by
  classical
  conv_lhs => rw [misereGrundy, WellFounded.fix_eq]
  change (if _hs : (G.outNeighborSet s).Nonempty then
      ((hfin s).toFinset.attach.image fun t ↦ G.misereGrundy hwf hfin t.val).mex
    else 1) = _
  by_cases hs : (G.outNeighborSet s).Nonempty
  · rw [dite_eq_left hs, ite_eq_left hs, Finset.mex_def, Nat.mex_def]
    congr 2
    ext n
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Set.Finite.mem_toFinset, mem_image, mem_outNeighborSet_iff]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩, fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩⟩
  · rw [dite_eq_right hs, ite_eq_right hs]

/-- `Digraph.misereGrundy` is independent of the proof witnesses `hwf` and `hfin`. -/
theorem misereGrundy_congr {G : Digraph V} {hwf₁ hwf₂ : WellFounded (flip G.Adj)}
    {hfin₁ hfin₂ : G.IsOutLocallyFinite} (s : V) :
    G.misereGrundy hwf₁ hfin₁ s = G.misereGrundy hwf₂ hfin₂ s := rfl

/-- Every sink (terminal position) has misère Grundy value `1`. -/
@[simp, grind =]
theorem misereGrundy_eq_one_of_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : G.IsSink s) :
    G.misereGrundy hwf hfin s = 1 := by
  rw [misereGrundy_def, ite_eq_right (not_nonempty_outNeighborSet_of_isSink hs)]

/-- At any non-sink `s`, `G.misereGrundy hwf hfin s` equals `Nat.mex` of the misère Grundy values
of its out-neighbors. -/
theorem misereGrundy_eq_mex_of_not_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : ¬ G.IsSink s) :
    G.misereGrundy hwf hfin s =
      Nat.mex (G.misereGrundy hwf hfin '' G.outNeighborSet s)
        ((hfin s).image (G.misereGrundy hwf hfin)) := by
  rw [misereGrundy_def, ite_eq_left (not_isSink_iff_nonempty_outNeighborSet.mp hs)]

/-- No option of `s` has the same misère Grundy value as `s`. -/
theorem misereGrundy_ne_of_adj {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s t : V} (hst : G.Adj s t) :
    G.misereGrundy hwf hfin t ≠ G.misereGrundy hwf hfin s := by
  have hs : ¬ G.IsSink s := fun h ↦ h t hst
  intro heq
  rw [misereGrundy_eq_mex_of_not_isSink hs] at heq
  exact Nat.mex_notMem _ ((hfin s).image (G.misereGrundy hwf hfin)) ⟨t, hst, heq⟩

/-- At any non-sink `s`, every natural number `b < G.misereGrundy hwf hfin s` is attained as
`G.misereGrundy hwf hfin t` for some option `t` of `s`. -/
theorem exists_adj_misereGrundy_eq {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : ¬ G.IsSink s) {b : ℕ}
    (hb : b < G.misereGrundy hwf hfin s) :
    ∃ t : V, G.Adj s t ∧ G.misereGrundy hwf hfin t = b := by
  rw [misereGrundy_eq_mex_of_not_isSink hs] at hb
  exact Nat.of_lt_mex hb

/-- Uniqueness characterization of `Digraph.misereGrundy` at a non-sink `s`:
`G.misereGrundy hwf hfin s = m` holds if and only if no option of `s` has misère Grundy value `m`
and every `b < m` is attained by some option of `s`. -/
theorem misereGrundy_eq_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : ¬ G.IsSink s) {m : ℕ} :
    G.misereGrundy hwf hfin s = m ↔
      (∀ t : V, G.Adj s t → G.misereGrundy hwf hfin t ≠ m) ∧
        ∀ b < m, ∃ t : V, G.Adj s t ∧ G.misereGrundy hwf hfin t = b := by
  rw [misereGrundy_eq_mex_of_not_isSink hs, Nat.mex_eq_iff]
  simp only [mem_image, mem_outNeighborSet_iff, not_exists, not_and]

/-- A position has misère Grundy value `0` if and only if it is a misère P-position. -/
theorem misereGrundy_eq_zero_iff_isMiserePPosition {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} :
    G.misereGrundy hwf hfin s = 0 ↔ G.IsMiserePPosition hwf s := by
  induction s using hwf.induction with
  | h s ih =>
    by_cases hs : G.IsSink s
    · rw [misereGrundy_eq_one_of_isSink hs]
      exact iff_of_false one_ne_zero (not_isMiserePPosition_of_isSink hs)
    · rw [isMiserePPosition_iff]
      have hiff : G.misereGrundy hwf hfin s = 0 ↔
          ∀ t : V, G.Adj s t → ¬ G.IsMiserePPosition hwf t := by
        constructor
        · intro hz t hst hPt
          exact misereGrundy_ne_of_adj (hwf := hwf) (hfin := hfin) hst
            (((ih t hst).mpr hPt).trans hz.symm)
        · intro hall
          refine (misereGrundy_eq_iff hs).mpr
            ⟨fun t hst ↦ ?_, fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩
          exact fun htz ↦ hall t hst ((ih t hst).mp htz)
      exact hiff.trans ⟨fun hall ↦ ⟨hs, hall⟩, fun h ↦ h.2⟩

/-- A position has nonzero misère Grundy value if and only if it is a misère N-position. -/
theorem misereGrundy_ne_zero_iff_isMisereNPosition {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {hfin : G.IsOutLocallyFinite} {s : V} :
    G.misereGrundy hwf hfin s ≠ 0 ↔ G.IsMisereNPosition hwf s := by
  rw [ne_eq, misereGrundy_eq_zero_iff_isMiserePPosition,
    isMisereNPosition_iff_not_isMiserePPosition]

/-- A position has positive misère Grundy value if and only if it is a misère N-position. -/
theorem misereGrundy_pos_iff_isMisereNPosition {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} :
    0 < G.misereGrundy hwf hfin s ↔ G.IsMisereNPosition hwf s := by
  rw [Nat.pos_iff_ne_zero, misereGrundy_ne_zero_iff_isMisereNPosition]

/-- Digraph isomorphisms preserve the misère Grundy function. -/
theorem Iso.misereGrundy_eq {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (hwfG : WellFounded (flip G.Adj)) (hfinG : G.IsOutLocallyFinite)
    (hwfH : WellFounded (flip H.Adj)) (hfinH : H.IsOutLocallyFinite) (s : V) :
    H.misereGrundy hwfH hfinH (φ s) = G.misereGrundy hwfG hfinG s := by
  induction s using hwfG.induction with
  | h s ih =>
    by_cases hs : G.IsSink s
    · rw [misereGrundy_eq_one_of_isSink hs, misereGrundy_eq_one_of_isSink (φ.isSink_iff.mpr hs)]
    · have hsH : ¬ H.IsSink (φ s) := fun h ↦ hs (φ.isSink_iff.mp h)
      refine (misereGrundy_eq_iff hsH).mpr ⟨fun u hsu ↦ ?_, fun b hb ↦ ?_⟩
      · obtain ⟨t, rfl⟩ := φ.surjective u
        have hst : G.Adj s t := φ.map_rel_iff.mp hsu
        rw [ih t hst]
        exact misereGrundy_ne_of_adj hst
      · obtain ⟨t, hst, ht⟩ := exists_adj_misereGrundy_eq hs hb
        exact ⟨φ t, φ.map_rel_iff.mpr hst, (ih t hst).trans ht⟩

end MisereGrundy

/-! ### 2. Conway pair and forward-closed induced transfer -/

section ConwayPairAndInduce
variable {V : Type*}

/-- The *Conway pair* (normal and misère Grundy values) `(g(s), g⁻(s))` of a position `s` in a
well-founded out-locally finite impartial game digraph `G`. -/
noncomputable def conwayPair (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (s : V) : ℕ × ℕ :=
  (G.grundy hwf hfin s, G.misereGrundy hwf hfin s)

/-- Definitional unfolding of `Digraph.conwayPair`. -/
lemma conwayPair_def (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (s : V) :
    G.conwayPair hwf hfin s = (G.grundy hwf hfin s, G.misereGrundy hwf hfin s) := rfl

/-- `Digraph.conwayPair` is independent of the proof witnesses `hwf` and `hfin`. -/
theorem conwayPair_congr {G : Digraph V} {hwf₁ hwf₂ : WellFounded (flip G.Adj)}
    {hfin₁ hfin₂ : G.IsOutLocallyFinite} (s : V) :
    G.conwayPair hwf₁ hfin₁ s = G.conwayPair hwf₂ hfin₂ s := rfl

/-- Every sink (terminal position) has Conway pair `(0, 1)`. -/
@[simp] theorem conwayPair_eq_of_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : G.IsSink s) :
    G.conwayPair hwf hfin s = (0, 1) := by
  rw [conwayPair_def, grundy_eq_zero_of_isSink hs, misereGrundy_eq_one_of_isSink hs]

/-- Digraph isomorphisms preserve Conway pairs. -/
theorem Iso.conwayPair_eq {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (hwfG : WellFounded (flip G.Adj)) (hfinG : G.IsOutLocallyFinite)
    (hwfH : WellFounded (flip H.Adj)) (hfinH : H.IsOutLocallyFinite) (s : V) :
    H.conwayPair hwfH hfinH (φ s) = G.conwayPair hwfG hfinG s := by
  rw [conwayPair_def, conwayPair_def, φ.grundy_eq, φ.misereGrundy_eq]

private lemma Induce.isSink_iff_of_forwardClosed {G : Digraph V} {S : Set V}
    (hS : ∀ ⦃s t : V⦄, s ∈ S → G.Adj s t → t ∈ S) (x : S) :
    (G.induce S).IsSink x ↔ G.IsSink x.val := by
  refine ⟨fun hx t hxt ↦ ?_, fun hx y hxy ↦ hx y.val (induce_adj.mp hxy)⟩
  have htS : t ∈ S := hS x.property hxt
  exact hx ⟨t, htS⟩ (induce_adj.mpr hxt)

/-- On a forward-closed vertex subset `S` (`s ∈ S → G.Adj s t → t ∈ S`), the normal Grundy value
of `x : S` in `G.induce S` equals the normal Grundy value of `x.1` in `G`. -/
theorem Induce.grundy_eq {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {S : Set V} (hS : ∀ ⦃s t : V⦄, s ∈ S → G.Adj s t → t ∈ S)
    (hwfS : WellFounded (flip (G.induce S).Adj)) (hfinS : (G.induce S).IsOutLocallyFinite)
    (x : S) :
    (G.induce S).grundy hwfS hfinS x = G.grundy hwf hfin x.val := by
  induction x using hwfS.induction with
  | h x ih =>
    refine grundy_eq_iff.mpr ⟨fun y hxy ↦ ?_, fun b hb ↦ ?_⟩
    · rw [ih y hxy]
      exact grundy_ne_of_adj (induce_adj.mp hxy)
    · obtain ⟨t, hxt, hgt⟩ := exists_adj_grundy_eq hb
      have htS : t ∈ S := hS x.property hxt
      exact ⟨⟨t, htS⟩, induce_adj.mpr hxt, (ih ⟨t, htS⟩ (induce_adj.mpr hxt)).trans hgt⟩

/-- On a forward-closed vertex subset `S` (`s ∈ S → G.Adj s t → t ∈ S`), the misère Grundy value
of `x : S` in `G.induce S` equals the misère Grundy value of `x.1` in `G`. -/
theorem Induce.misereGrundy_eq {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {S : Set V} (hS : ∀ ⦃s t : V⦄, s ∈ S → G.Adj s t → t ∈ S)
    (hwfS : WellFounded (flip (G.induce S).Adj)) (hfinS : (G.induce S).IsOutLocallyFinite)
    (x : S) :
    (G.induce S).misereGrundy hwfS hfinS x = G.misereGrundy hwf hfin x.val := by
  induction x using hwfS.induction with
  | h x ih =>
    by_cases hx : G.IsSink x.val
    · have hxS : (G.induce S).IsSink x := (Induce.isSink_iff_of_forwardClosed hS x).mpr hx
      rw [misereGrundy_eq_one_of_isSink hxS, misereGrundy_eq_one_of_isSink hx]
    · have hxS : ¬ (G.induce S).IsSink x :=
        fun h ↦ hx ((Induce.isSink_iff_of_forwardClosed hS x).mp h)
      refine (misereGrundy_eq_iff hxS).mpr ⟨fun y hxy ↦ ?_, fun b hb ↦ ?_⟩
      · rw [ih y hxy]
        exact misereGrundy_ne_of_adj (induce_adj.mp hxy)
      · obtain ⟨t, hxt, hgt⟩ := exists_adj_misereGrundy_eq hx hb
        have htS : t ∈ S := hS x.property hxt
        exact ⟨⟨t, htS⟩, induce_adj.mpr hxt, (ih ⟨t, htS⟩ (induce_adj.mpr hxt)).trans hgt⟩

/-- On a forward-closed vertex subset `S` (`s ∈ S → G.Adj s t → t ∈ S`), the Conway pair of
`x : S` in `G.induce S` equals the Conway pair of `x.1` in `G`. -/
theorem Induce.conwayPair_eq {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {S : Set V} (hS : ∀ ⦃s t : V⦄, s ∈ S → G.Adj s t → t ∈ S)
    (hwfS : WellFounded (flip (G.induce S).Adj)) (hfinS : (G.induce S).IsOutLocallyFinite)
    (x : S) :
    (G.induce S).conwayPair hwfS hfinS x = G.conwayPair hwf hfin x.val := by
  rw [conwayPair_def, conwayPair_def, Induce.grundy_eq hwf hfin hS hwfS hfinS x,
    Induce.misereGrundy_eq hwf hfin hS hwfS hfinS x]

end ConwayPairAndInduce

/-! ### 3. Conway–Gurvich–Ho (CGH) classification -/

section CGHClassification
variable {V : Type*}

/-- A well-founded out-locally finite game digraph `G` is **forced** (in the Conway–Gurvich–Ho
sense) if every move from a position with Conway pair `(0, 1)` lands on `(1, 0)` and every move
from `(1, 0)` lands on `(0, 1)`. -/
def IsForced (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) : Prop :=
  ∀ ⦃s t : V⦄, G.Adj s t →
    (G.conwayPair hwf hfin s = (0, 1) → G.conwayPair hwf hfin t = (1, 0)) ∧
      (G.conwayPair hwf hfin s = (1, 0) → G.conwayPair hwf hfin t = (0, 1))

/-- Definitional unfolding of `Digraph.IsForced`. -/
lemma isForced_def (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) :
    G.IsForced hwf hfin =
      ∀ ⦃s t : V⦄, G.Adj s t →
        (G.conwayPair hwf hfin s = (0, 1) → G.conwayPair hwf hfin t = (1, 0)) ∧
          (G.conwayPair hwf hfin s = (1, 0) → G.conwayPair hwf hfin t = (0, 1)) := rfl

/-- Characterization of `Digraph.IsForced`. -/
@[grind =] theorem isForced_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} :
    G.IsForced hwf hfin ↔
      ∀ ⦃s t : V⦄, G.Adj s t →
        (G.conwayPair hwf hfin s = (0, 1) → G.conwayPair hwf hfin t = (1, 0)) ∧
          (G.conwayPair hwf hfin s = (1, 0) → G.conwayPair hwf hfin t = (0, 1)) := .rfl

/-- A well-founded out-locally finite game digraph `G` is **miserable** (in the
Conway–Gurvich–Ho sense) if every position `s` either has Conway pair `(0, 1)` or `(1, 0)`,
has no options with Conway pair `(0, 1)` or `(1, 0)`, or has both a `(0, 1)` option and a
`(1, 0)` option. -/
def IsMiserable (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) : Prop :=
  ∀ s : V,
    (G.conwayPair hwf hfin s = (0, 1) ∨ G.conwayPair hwf hfin s = (1, 0)) ∨
      (∀ t : V, G.Adj s t →
        G.conwayPair hwf hfin t ≠ (0, 1) ∧ G.conwayPair hwf hfin t ≠ (1, 0)) ∨
      ((∃ t₀ : V, G.Adj s t₀ ∧ G.conwayPair hwf hfin t₀ = (0, 1)) ∧
        (∃ t₁ : V, G.Adj s t₁ ∧ G.conwayPair hwf hfin t₁ = (1, 0)))

/-- Definitional unfolding of `Digraph.IsMiserable`. -/
lemma isMiserable_def (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) :
    G.IsMiserable hwf hfin =
      ∀ s : V,
        (G.conwayPair hwf hfin s = (0, 1) ∨ G.conwayPair hwf hfin s = (1, 0)) ∨
          (∀ t : V, G.Adj s t →
            G.conwayPair hwf hfin t ≠ (0, 1) ∧ G.conwayPair hwf hfin t ≠ (1, 0)) ∨
          ((∃ t₀ : V, G.Adj s t₀ ∧ G.conwayPair hwf hfin t₀ = (0, 1)) ∧
            (∃ t₁ : V, G.Adj s t₁ ∧ G.conwayPair hwf hfin t₁ = (1, 0))) := rfl

/-- Characterization of `Digraph.IsMiserable`. -/
@[grind =] theorem isMiserable_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} :
    G.IsMiserable hwf hfin ↔
      ∀ s : V,
        (G.conwayPair hwf hfin s = (0, 1) ∨ G.conwayPair hwf hfin s = (1, 0)) ∨
          (∀ t : V, G.Adj s t →
            G.conwayPair hwf hfin t ≠ (0, 1) ∧ G.conwayPair hwf hfin t ≠ (1, 0)) ∨
          ((∃ t₀ : V, G.Adj s t₀ ∧ G.conwayPair hwf hfin t₀ = (0, 1)) ∧
            (∃ t₁ : V, G.Adj s t₁ ∧ G.conwayPair hwf hfin t₁ = (1, 0))) := .rfl

/-- A well-founded out-locally finite game digraph `G` is **pet** (in the Conway–Gurvich–Ho
sense) if every position has Conway pair `(0, 1)`, `(1, 0)`, or `(k, k)` for some `k ≥ 2`. -/
def IsPet (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) : Prop :=
  ∀ s : V,
    G.conwayPair hwf hfin s = (0, 1) ∨ G.conwayPair hwf hfin s = (1, 0) ∨
      ∃ k ≥ 2, G.conwayPair hwf hfin s = (k, k)

/-- Definitional unfolding of `Digraph.IsPet`. -/
lemma isPet_def (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) :
    G.IsPet hwf hfin =
      ∀ s : V,
        G.conwayPair hwf hfin s = (0, 1) ∨ G.conwayPair hwf hfin s = (1, 0) ∨
          ∃ k ≥ 2, G.conwayPair hwf hfin s = (k, k) := rfl

/-- Characterization of `Digraph.IsPet`. -/
@[grind =] theorem isPet_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} :
    G.IsPet hwf hfin ↔
      ∀ s : V,
        G.conwayPair hwf hfin s = (0, 1) ∨ G.conwayPair hwf hfin s = (1, 0) ∨
          ∃ k ≥ 2, G.conwayPair hwf hfin s = (k, k) := .rfl

/-- A well-founded out-locally finite game digraph `G` is **tame** (in the Conway–Gurvich–Ho
sense) if every position either has Conway pair `(0, 1)` or `(1, 0)`, or satisfies
`g(s) = g⁻(s)`. -/
def IsTame (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) : Prop :=
  ∀ s : V,
    G.conwayPair hwf hfin s = (0, 1) ∨ G.conwayPair hwf hfin s = (1, 0) ∨
      G.grundy hwf hfin s = G.misereGrundy hwf hfin s

/-- Definitional unfolding of `Digraph.IsTame`. -/
lemma isTame_def (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) :
    G.IsTame hwf hfin =
      ∀ s : V,
        G.conwayPair hwf hfin s = (0, 1) ∨ G.conwayPair hwf hfin s = (1, 0) ∨
          G.grundy hwf hfin s = G.misereGrundy hwf hfin s := rfl

/-- Characterization of `Digraph.IsTame`. -/
@[grind =] theorem isTame_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} :
    G.IsTame hwf hfin ↔
      ∀ s : V,
        G.conwayPair hwf hfin s = (0, 1) ∨ G.conwayPair hwf hfin s = (1, 0) ∨
          G.grundy hwf hfin s = G.misereGrundy hwf hfin s := .rfl

/-- Every pet game digraph is miserable. -/
theorem IsPet.isMiserable {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} (hpet : G.IsPet hwf hfin) : G.IsMiserable hwf hfin := by
  intro s
  rcases hpet s with hs | hs | ⟨k, hk, hsk⟩
  · exact .inl (.inl hs)
  · exact .inl (.inr hs)
  · have hg : G.grundy hwf hfin s = k := congrArg Prod.fst hsk
    obtain ⟨t₀, hst₀, ht₀⟩ :=
      exists_adj_grundy_eq (hwf := hwf) (hfin := hfin) (s := s) (b := 0) (by omega)
    obtain ⟨t₁, hst₁, ht₁⟩ :=
      exists_adj_grundy_eq (hwf := hwf) (hfin := hfin) (s := s) (b := 1) (by omega)
    have hpair₀ : G.conwayPair hwf hfin t₀ = (0, 1) := by
      rcases hpet t₀ with h | h | ⟨m, hm, htm⟩
      · exact h
      · have h1 : G.grundy hwf hfin t₀ = 1 := congrArg Prod.fst h
        omega
      · have hm0 : G.grundy hwf hfin t₀ = m := congrArg Prod.fst htm
        omega
    have hpair₁ : G.conwayPair hwf hfin t₁ = (1, 0) := by
      rcases hpet t₁ with h | h | ⟨m, hm, htm⟩
      · have h0 : G.grundy hwf hfin t₁ = 0 := congrArg Prod.fst h
        omega
      · exact h
      · have hm1 : G.grundy hwf hfin t₁ = m := congrArg Prod.fst htm
        omega
    exact .inr (.inr ⟨⟨t₀, hst₀, hpair₀⟩, ⟨t₁, hst₁, hpair₁⟩⟩)

private lemma grundy_eq_misereGrundy_of_isMiserable {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {hfin : G.IsOutLocallyFinite} (hmis : G.IsMiserable hwf hfin)
    (s : V) :
    G.conwayPair hwf hfin s = (0, 1) ∨ G.conwayPair hwf hfin s = (1, 0) ∨
      G.grundy hwf hfin s = G.misereGrundy hwf hfin s := by
  induction s using hwf.induction with
  | h s ih =>
    rcases hmis s with (hs | hs) | hnone | ⟨⟨t₀, hst₀, hpair₀⟩, ⟨t₁, hst₁, hpair₁⟩⟩
    · exact .inl hs
    · exact .inr (.inl hs)
    · by_cases hsink : G.IsSink s
      · exact .inl (conwayPair_eq_of_isSink hsink)
      · have hset : G.grundy hwf hfin '' G.outNeighborSet s =
            G.misereGrundy hwf hfin '' G.outNeighborSet s := by
          ext n
          simp only [mem_image, mem_outNeighborSet_iff]
          constructor
          · rintro ⟨t, hst, rfl⟩
            have hno := hnone t hst
            rcases ih t hst with ht | ht | hteq
            · exact (hno.1 ht).elim
            · exact (hno.2 ht).elim
            · exact ⟨t, hst, hteq.symm⟩
          · rintro ⟨t, hst, rfl⟩
            have hno := hnone t hst
            rcases ih t hst with ht | ht | hteq
            · exact (hno.1 ht).elim
            · exact (hno.2 ht).elim
            · exact ⟨t, hst, hteq⟩
        refine .inr (.inr ?_)
        rw [grundy_def, misereGrundy_eq_mex_of_not_isSink hsink]
        exact Nat.mex_congr hset
    · have hs_nsink : ¬ G.IsSink s := fun h ↦ h t₀ hst₀
      have hset : G.grundy hwf hfin '' G.outNeighborSet s =
          G.misereGrundy hwf hfin '' G.outNeighborSet s := by
        ext n
        simp only [mem_image, mem_outNeighborSet_iff]
        constructor
        · rintro ⟨t, hst, rfl⟩
          rcases ih t hst with ht | ht | hteq
          · have ht0 : G.grundy hwf hfin t = 0 := congrArg Prod.fst ht
            have ht1 : G.misereGrundy hwf hfin t₁ = 0 := congrArg Prod.snd hpair₁
            exact ⟨t₁, hst₁, ht1.trans ht0.symm⟩
          · have ht1 : G.grundy hwf hfin t = 1 := congrArg Prod.fst ht
            have ht0 : G.misereGrundy hwf hfin t₀ = 1 := congrArg Prod.snd hpair₀
            exact ⟨t₀, hst₀, ht0.trans ht1.symm⟩
          · exact ⟨t, hst, hteq.symm⟩
        · rintro ⟨t, hst, rfl⟩
          rcases ih t hst with ht | ht | hteq
          · have ht1 : G.misereGrundy hwf hfin t = 1 := congrArg Prod.snd ht
            have ht0 : G.grundy hwf hfin t₁ = 1 := congrArg Prod.fst hpair₁
            exact ⟨t₁, hst₁, ht0.trans ht1.symm⟩
          · have ht0 : G.misereGrundy hwf hfin t = 0 := congrArg Prod.snd ht
            have ht1 : G.grundy hwf hfin t₀ = 0 := congrArg Prod.fst hpair₀
            exact ⟨t₀, hst₀, ht1.trans ht0.symm⟩
          · exact ⟨t, hst, hteq⟩
      refine .inr (.inr ?_)
      rw [grundy_def, misereGrundy_eq_mex_of_not_isSink hs_nsink]
      exact Nat.mex_congr hset

/-- Every miserable game digraph is tame. -/
theorem IsMiserable.isTame {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} (hmis : G.IsMiserable hwf hfin) : G.IsTame hwf hfin :=
  grundy_eq_misereGrundy_of_isMiserable hmis

/-- Every pet game digraph is tame. -/
theorem IsPet.isTame {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} (hpet : G.IsPet hwf hfin) : G.IsTame hwf hfin :=
  hpet.isMiserable.isTame

/-- In any pet game digraph, every vertex whose Conway pair is neither `(0, 1)` nor `(1, 0)` has
equal normal and misère Grundy values at least `2`. -/
theorem IsPet.grundy_eq_misereGrundy_of_ne {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} (hpet : G.IsPet hwf hfin) {s : V}
    (h01 : G.conwayPair hwf hfin s ≠ (0, 1)) (h10 : G.conwayPair hwf hfin s ≠ (1, 0)) :
    G.grundy hwf hfin s = G.misereGrundy hwf hfin s ∧ 2 ≤ G.grundy hwf hfin s := by
  rcases hpet s with h | h | ⟨k, hk, hsk⟩
  · exact (h01 h).elim
  · exact (h10 h).elim
  · have hg : G.grundy hwf hfin s = k := congrArg Prod.fst hsk
    have hmg : G.misereGrundy hwf hfin s = k := congrArg Prod.snd hsk
    exact ⟨hg.trans hmg.symm, hg ▸ hk⟩

/-- Digraph isomorphisms preserve and reflect `Digraph.IsForced`. -/
theorem Iso.isForced_iff {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (hwfG : WellFounded (flip G.Adj)) (hfinG : G.IsOutLocallyFinite)
    (hwfH : WellFounded (flip H.Adj)) (hfinH : H.IsOutLocallyFinite) :
    H.IsForced hwfH hfinH ↔ G.IsForced hwfG hfinG := by
  constructor
  · intro h s t hst
    have h1 := h (φ.map_rel_iff.mpr hst)
    rwa [φ.conwayPair_eq hwfG hfinG hwfH hfinH s,
      φ.conwayPair_eq hwfG hfinG hwfH hfinH t] at h1
  · intro h u v huv
    obtain ⟨s, rfl⟩ := φ.surjective u
    obtain ⟨t, rfl⟩ := φ.surjective v
    have h1 := h (φ.map_rel_iff.mp huv)
    rwa [φ.conwayPair_eq hwfG hfinG hwfH hfinH s,
      φ.conwayPair_eq hwfG hfinG hwfH hfinH t]

/-- Digraph isomorphisms preserve and reflect `Digraph.IsMiserable`. -/
theorem Iso.isMiserable_iff {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (hwfG : WellFounded (flip G.Adj)) (hfinG : G.IsOutLocallyFinite)
    (hwfH : WellFounded (flip H.Adj)) (hfinH : H.IsOutLocallyFinite) :
    H.IsMiserable hwfH hfinH ↔ G.IsMiserable hwfG hfinG := by
  constructor
  · intro h s
    rcases h (φ s) with (hs | hs) | hnone | ⟨⟨u₀, hsu₀, hu₀⟩, ⟨u₁, hsu₁, hu₁⟩⟩
    · rw [φ.conwayPair_eq hwfG hfinG hwfH hfinH s] at hs
      exact .inl (.inl hs)
    · rw [φ.conwayPair_eq hwfG hfinG hwfH hfinH s] at hs
      exact .inl (.inr hs)
    · refine .inr (.inl fun t hst ↦ ?_)
      have h1 := hnone (φ t) (φ.map_rel_iff.mpr hst)
      rwa [φ.conwayPair_eq hwfG hfinG hwfH hfinH t] at h1
    · obtain ⟨t₀, rfl⟩ := φ.surjective u₀
      obtain ⟨t₁, rfl⟩ := φ.surjective u₁
      rw [φ.conwayPair_eq hwfG hfinG hwfH hfinH t₀] at hu₀
      rw [φ.conwayPair_eq hwfG hfinG hwfH hfinH t₁] at hu₁
      exact .inr (.inr ⟨⟨t₀, φ.map_rel_iff.mp hsu₀, hu₀⟩, ⟨t₁, φ.map_rel_iff.mp hsu₁, hu₁⟩⟩)
  · intro h u
    obtain ⟨s, rfl⟩ := φ.surjective u
    rcases h s with (hs | hs) | hnone | ⟨⟨t₀, hst₀, ht₀⟩, ⟨t₁, hst₁, ht₁⟩⟩
    · exact .inl (.inl (by rwa [φ.conwayPair_eq hwfG hfinG hwfH hfinH s]))
    · exact .inl (.inr (by rwa [φ.conwayPair_eq hwfG hfinG hwfH hfinH s]))
    · refine .inr (.inl fun v huv ↦ ?_)
      obtain ⟨t, rfl⟩ := φ.surjective v
      have h1 := hnone t (φ.map_rel_iff.mp huv)
      rwa [φ.conwayPair_eq hwfG hfinG hwfH hfinH t]
    · refine .inr (.inr ⟨⟨φ t₀, φ.map_rel_iff.mpr hst₀, ?_⟩, ⟨φ t₁, φ.map_rel_iff.mpr hst₁, ?_⟩⟩)
      · rwa [φ.conwayPair_eq hwfG hfinG hwfH hfinH t₀]
      · rwa [φ.conwayPair_eq hwfG hfinG hwfH hfinH t₁]

/-- Digraph isomorphisms preserve and reflect `Digraph.IsPet`. -/
theorem Iso.isPet_iff {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (hwfG : WellFounded (flip G.Adj)) (hfinG : G.IsOutLocallyFinite)
    (hwfH : WellFounded (flip H.Adj)) (hfinH : H.IsOutLocallyFinite) :
    H.IsPet hwfH hfinH ↔ G.IsPet hwfG hfinG := by
  constructor
  · intro h s
    have h1 := h (φ s)
    rwa [φ.conwayPair_eq hwfG hfinG hwfH hfinH s] at h1
  · intro h u
    obtain ⟨s, rfl⟩ := φ.surjective u
    have h1 := h s
    rwa [φ.conwayPair_eq hwfG hfinG hwfH hfinH s]

/-- Digraph isomorphisms preserve and reflect `Digraph.IsTame`. -/
theorem Iso.isTame_iff {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (hwfG : WellFounded (flip G.Adj)) (hfinG : G.IsOutLocallyFinite)
    (hwfH : WellFounded (flip H.Adj)) (hfinH : H.IsOutLocallyFinite) :
    H.IsTame hwfH hfinH ↔ G.IsTame hwfG hfinG := by
  constructor
  · intro h s
    have h1 := h (φ s)
    rwa [φ.conwayPair_eq hwfG hfinG hwfH hfinH s, φ.grundy_eq hwfG hfinG hwfH hfinH s,
      φ.misereGrundy_eq hwfG hfinG hwfH hfinH s] at h1
  · intro h u
    obtain ⟨s, rfl⟩ := φ.surjective u
    have h1 := h s
    rwa [φ.conwayPair_eq hwfG hfinG hwfH hfinH s, φ.grundy_eq hwfG hfinG hwfH hfinH s,
      φ.misereGrundy_eq hwfG hfinG hwfH hfinH s]

end CGHClassification

/-! ### 4. Nim-heap evaluation and finite separating witnesses -/

section NimHeapAndWitnesses

/-- Evaluation of `Digraph.misereGrundy` on the canonical Nim-heap digraph `Digraph.nimHeap`:
`0 ↦ 1`, `1 ↦ 0`, and `n + 2 ↦ n + 2`. -/
@[simp, grind =]
theorem misereGrundy_nimHeap (n : ℕ) :
    nimHeap.misereGrundy nimHeap_wellFounded_flip nimHeap_isOutLocallyFinite n =
      match n with
      | 0 => 1
      | 1 => 0
      | k + 2 => k + 2 := by
  refine Nat.strongRecOn n fun m ih ↦ ?_
  rcases m with _ | _ | k
  · have hsink : nimHeap.IsSink 0 := fun w hw ↦ Nat.not_lt_zero w hw
    exact misereGrundy_eq_one_of_isSink hsink
  · have hnsink : ¬ nimHeap.IsSink 1 := fun h ↦ h 0 (nimHeap_adj_iff.mpr Nat.zero_lt_one)
    refine (misereGrundy_eq_iff hnsink).mpr
      ⟨fun w hw ↦ ?_, fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩
    have hw0 : w = 0 := Nat.lt_one_iff.mp (nimHeap_adj_iff.mp hw)
    subst hw0
    rw [ih 0 Nat.zero_lt_one]
    exact one_ne_zero
  · have hnsink : ¬ nimHeap.IsSink (k + 2) :=
      fun h ↦ h 0 (nimHeap_adj_iff.mpr (Nat.zero_lt_succ _))
    refine (misereGrundy_eq_iff hnsink).mpr ⟨fun w hw ↦ ?_, fun b hb ↦ ?_⟩
    · have hlt : w < k + 2 := nimHeap_adj_iff.mp hw
      rw [ih w hlt]
      rcases w with _ | _ | w'
      · exact ne_of_beq_false rfl
      · exact ne_of_beq_false rfl
      · change w' + 2 ≠ k + 2
        omega
    · rcases eq_or_ne b 0 with rfl | hb0
      · exact ⟨1, nimHeap_adj_iff.mpr (by omega), ih 1 (by omega)⟩
      · rcases eq_or_ne b 1 with rfl | hb1
        · exact ⟨0, nimHeap_adj_iff.mpr (by omega), ih 0 (by omega)⟩
        · obtain ⟨b', rfl⟩ : ∃ j, b = j + 2 := ⟨b - 2, by omega⟩
          exact ⟨b' + 2, nimHeap_adj_iff.mpr hb, ih (b' + 2) hb⟩

/-- Evaluation of `Digraph.conwayPair` on the canonical Nim-heap digraph `Digraph.nimHeap`:
`0 ↦ (0, 1)`, `1 ↦ (1, 0)`, and `n + 2 ↦ (n + 2, n + 2)`. -/
@[simp, grind =]
theorem conwayPair_nimHeap (n : ℕ) :
    nimHeap.conwayPair nimHeap_wellFounded_flip nimHeap_isOutLocallyFinite n =
      match n with
      | 0 => (0, 1)
      | 1 => (1, 0)
      | k + 2 => (k + 2, k + 2) := by
  rw [conwayPair_def, grundy_nimHeap, misereGrundy_nimHeap]
  rcases n with _ | _ | k <;> rfl

/-- The canonical Nim-heap digraph `Digraph.nimHeap` is forced. -/
theorem nimHeap_isForced :
    nimHeap.IsForced nimHeap_wellFounded_flip nimHeap_isOutLocallyFinite := by
  intro s t hst
  have hlt : t < s := nimHeap_adj_iff.mp hst
  rw [conwayPair_nimHeap s, conwayPair_nimHeap t]
  rcases s with _ | _ | k <;> rcases t with _ | _ | j <;> simp at hlt ⊢

/-- The canonical Nim-heap digraph `Digraph.nimHeap` is pet. -/
theorem nimHeap_isPet :
    nimHeap.IsPet nimHeap_wellFounded_flip nimHeap_isOutLocallyFinite := by
  intro s
  rw [conwayPair_nimHeap s]
  rcases s with _ | _ | k
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨k + 2, by omega, rfl⟩)

/-- The canonical Nim-heap digraph `Digraph.nimHeap` is miserable. -/
theorem nimHeap_isMiserable :
    nimHeap.IsMiserable nimHeap_wellFounded_flip nimHeap_isOutLocallyFinite :=
  nimHeap_isPet.isMiserable

/-- The canonical Nim-heap digraph `Digraph.nimHeap` is tame. -/
theorem nimHeap_isTame :
    nimHeap.IsTame nimHeap_wellFounded_flip nimHeap_isOutLocallyFinite :=
  nimHeap_isPet.isTame

/-- Finite separating witness on `Fin 4`: the digraph with arcs `1 → 0`, `2 → 0`, `2 → 1`,
`3 → 0`, and `3 → 2` satisfies `conwayPair 0 = (0, 1)`, `conwayPair 1 = (1, 0)`,
`conwayPair 2 = (2, 2)`, and `conwayPair 3 = (1, 0)`, hence is pet, miserable, and tame, yet not
forced (since the move `3 → 2` goes from `(1, 0)` to `(2, 2)`). -/
theorem exists_fin_four_isPet_and_not_isForced :
    ∃ (G : Digraph (Fin 4)) (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite),
      G.IsPet hwf hfin ∧ G.IsMiserable hwf hfin ∧ G.IsTame hwf hfin ∧ ¬ G.IsForced hwf hfin := by
  let G : Digraph (Fin 4) := ⟨fun u v ↦
    (u = 1 ∧ v = 0) ∨ (u = 2 ∧ (v = 0 ∨ v = 1)) ∨ (u = 3 ∧ (v = 0 ∨ v = 2))⟩
  have hwf : WellFounded (flip G.Adj) :=
    wellFounded_flip_of_measure (f := Fin.val) fun {u v} huv ↦ by
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  have hfin : G.IsOutLocallyFinite := IsOutLocallyFinite.of_finite G
  have h0s : G.IsSink 0 := by
    rintro w (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide)
  have hg0 : G.grundy hwf hfin 0 = 0 := grundy_eq_zero_of_isSink h0s
  have hm0 : G.misereGrundy hwf hfin 0 = 1 := misereGrundy_eq_one_of_isSink h0s
  have hc0 : G.conwayPair hwf hfin 0 = (0, 1) := by rw [conwayPair_def, hg0, hm0]
  have h10 : G.Adj 1 0 := .inl ⟨rfl, rfl⟩
  have h1_only : ∀ w, G.Adj 1 w → w = 0 := by
    rintro w (⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> first | rfl | exact absurd h (by decide)
  have hg1 : G.grundy hwf hfin 1 = 1 := grundy_eq_iff.mpr
    ⟨fun w hw ↦ by rw [h1_only w hw, hg0]; decide,
      fun b hb ↦ (Nat.lt_one_iff.mp hb) ▸ ⟨0, h10, hg0⟩⟩
  have hm1 : G.misereGrundy hwf hfin 1 = 0 := (misereGrundy_eq_iff (fun h ↦ h 0 h10)).mpr
    ⟨fun w hw ↦ by rw [h1_only w hw, hm0]; decide, fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩
  have hc1 : G.conwayPair hwf hfin 1 = (1, 0) := by rw [conwayPair_def, hg1, hm1]
  have h20 : G.Adj 2 0 := .inr (.inl ⟨rfl, .inl rfl⟩)
  have h21 : G.Adj 2 1 := .inr (.inl ⟨rfl, .inr rfl⟩)
  have h2_only : ∀ w, G.Adj 2 w → w = 0 ∨ w = 1 := by
    rintro w (⟨h, -⟩ | ⟨-, hw⟩ | ⟨h, -⟩) <;> first | exact hw | exact absurd h (by decide)
  have hg2 : G.grundy hwf hfin 2 = 2 := by
    refine grundy_eq_iff.mpr ⟨fun w hw ↦ ?_, fun b hb ↦ ?_⟩
    · rcases h2_only w hw with rfl | rfl <;> [rw [hg0]; rw [hg1]] <;> decide
    · rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · exact ⟨0, h20, hg0⟩
      · exact ⟨1, h21, hg1⟩
  have hm2 : G.misereGrundy hwf hfin 2 = 2 := by
    refine (misereGrundy_eq_iff (fun h ↦ h 0 h20)).mpr ⟨fun w hw ↦ ?_, fun b hb ↦ ?_⟩
    · rcases h2_only w hw with rfl | rfl <;> [rw [hm0]; rw [hm1]] <;> decide
    · rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · exact ⟨1, h21, hm1⟩
      · exact ⟨0, h20, hm0⟩
  have hc2 : G.conwayPair hwf hfin 2 = (2, 2) := by rw [conwayPair_def, hg2, hm2]
  have h30 : G.Adj 3 0 := .inr (.inr ⟨rfl, .inl rfl⟩)
  have h32 : G.Adj 3 2 := .inr (.inr ⟨rfl, .inr rfl⟩)
  have h3_only : ∀ w, G.Adj 3 w → w = 0 ∨ w = 2 := by
    rintro w (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hw⟩) <;> first | exact hw | exact absurd h (by decide)
  have hg3 : G.grundy hwf hfin 3 = 1 := by
    refine grundy_eq_iff.mpr ⟨fun w hw ↦ ?_, fun b hb ↦ ?_⟩
    · rcases h3_only w hw with rfl | rfl <;> [rw [hg0]; rw [hg2]] <;> decide
    · obtain rfl : b = 0 := by omega
      exact ⟨0, h30, hg0⟩
  have hm3 : G.misereGrundy hwf hfin 3 = 0 := (misereGrundy_eq_iff (fun h ↦ h 0 h30)).mpr
    ⟨fun w hw ↦ by rcases h3_only w hw with rfl | rfl <;> [rw [hm0]; rw [hm2]] <;> decide,
      fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩
  have hc3 : G.conwayPair hwf hfin 3 = (1, 0) := by rw [conwayPair_def, hg3, hm3]
  have hpet : G.IsPet hwf hfin := fun s ↦ by
    fin_cases s
    · exact .inl hc0
    · exact .inr (.inl hc1)
    · exact .inr (.inr ⟨2, le_rfl, hc2⟩)
    · exact .inr (.inl hc3)
  refine ⟨G, hwf, hfin, hpet, hpet.isMiserable, hpet.isTame, fun hfor ↦ ?_⟩
  have hbad := (hfor h32).2 hc3
  rw [hc2] at hbad
  exact absurd hbad (by decide)

/-- Finite separating witness on `Fin 5`: the digraph with arcs `1 → 0`, `2 → 0`, `2 → 1`,
`3 → 2`, `4 → 1`, and `4 → 3` has `conwayPair 3 = (0, 0)` and `conwayPair 4 = (2, 1)`, hence is
not tame (and in particular neither miserable nor pet). -/
theorem exists_fin_five_not_isTame :
    ∃ (G : Digraph (Fin 5)) (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite),
      ¬ G.IsTame hwf hfin ∧ ¬ G.IsMiserable hwf hfin ∧ ¬ G.IsPet hwf hfin := by
  let G : Digraph (Fin 5) := ⟨fun u v ↦
    (u = 1 ∧ v = 0) ∨ (u = 2 ∧ (v = 0 ∨ v = 1)) ∨ (u = 3 ∧ v = 2) ∨
      (u = 4 ∧ (v = 1 ∨ v = 3))⟩
  have hwf : WellFounded (flip G.Adj) :=
    wellFounded_flip_of_measure (f := Fin.val) fun {u v} huv ↦ by
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  have hfin : G.IsOutLocallyFinite := IsOutLocallyFinite.of_finite G
  have h0s : G.IsSink 0 := by
    rintro w (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide)
  have hg0 : G.grundy hwf hfin 0 = 0 := grundy_eq_zero_of_isSink h0s
  have hm0 : G.misereGrundy hwf hfin 0 = 1 := misereGrundy_eq_one_of_isSink h0s
  have h10 : G.Adj 1 0 := .inl ⟨rfl, rfl⟩
  have h1_only : ∀ w, G.Adj 1 w → w = 0 := by
    rintro w (⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> first | rfl | exact absurd h (by decide)
  have hg1 : G.grundy hwf hfin 1 = 1 := grundy_eq_iff.mpr
    ⟨fun w hw ↦ by rw [h1_only w hw, hg0]; decide,
      fun b hb ↦ (Nat.lt_one_iff.mp hb) ▸ ⟨0, h10, hg0⟩⟩
  have hm1 : G.misereGrundy hwf hfin 1 = 0 := (misereGrundy_eq_iff (fun h ↦ h 0 h10)).mpr
    ⟨fun w hw ↦ by rw [h1_only w hw, hm0]; decide, fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩
  have h20 : G.Adj 2 0 := .inr (.inl ⟨rfl, .inl rfl⟩)
  have h21 : G.Adj 2 1 := .inr (.inl ⟨rfl, .inr rfl⟩)
  have h2_only : ∀ w, G.Adj 2 w → w = 0 ∨ w = 1 := by
    rintro w (⟨h, -⟩ | ⟨-, hw⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> first | exact hw | exact absurd h (by decide)
  have hg2 : G.grundy hwf hfin 2 = 2 := by
    refine grundy_eq_iff.mpr ⟨fun w hw ↦ ?_, fun b hb ↦ ?_⟩
    · rcases h2_only w hw with rfl | rfl <;> [rw [hg0]; rw [hg1]] <;> decide
    · rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · exact ⟨0, h20, hg0⟩
      · exact ⟨1, h21, hg1⟩
  have hm2 : G.misereGrundy hwf hfin 2 = 2 := by
    refine (misereGrundy_eq_iff (fun h ↦ h 0 h20)).mpr ⟨fun w hw ↦ ?_, fun b hb ↦ ?_⟩
    · rcases h2_only w hw with rfl | rfl <;> [rw [hm0]; rw [hm1]] <;> decide
    · rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · exact ⟨1, h21, hm1⟩
      · exact ⟨0, h20, hm0⟩
  have h32 : G.Adj 3 2 := .inr (.inr (.inl ⟨rfl, rfl⟩))
  have h3_only : ∀ w, G.Adj 3 w → w = 2 := by
    rintro w (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩) <;> first | rfl | exact absurd h (by decide)
  have hg3 : G.grundy hwf hfin 3 = 0 := grundy_eq_iff.mpr
    ⟨fun w hw ↦ by rw [h3_only w hw, hg2]; decide, fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩
  have hm3 : G.misereGrundy hwf hfin 3 = 0 := (misereGrundy_eq_iff (fun h ↦ h 2 h32)).mpr
    ⟨fun w hw ↦ by rw [h3_only w hw, hm2]; decide, fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩
  have h41 : G.Adj 4 1 := .inr (.inr (.inr ⟨rfl, .inl rfl⟩))
  have h43 : G.Adj 4 3 := .inr (.inr (.inr ⟨rfl, .inr rfl⟩))
  have h4_only : ∀ w, G.Adj 4 w → w = 1 ∨ w = 3 := by
    rintro w (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hw⟩) <;> first | exact hw | exact absurd h (by decide)
  have hg4 : G.grundy hwf hfin 4 = 2 := by
    refine grundy_eq_iff.mpr ⟨fun w hw ↦ ?_, fun b hb ↦ ?_⟩
    · rcases h4_only w hw with rfl | rfl <;> [rw [hg1]; rw [hg3]] <;> decide
    · rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · exact ⟨3, h43, hg3⟩
      · exact ⟨1, h41, hg1⟩
  have hm4 : G.misereGrundy hwf hfin 4 = 1 := (misereGrundy_eq_iff (fun h ↦ h 1 h41)).mpr
    ⟨fun w hw ↦ by rcases h4_only w hw with rfl | rfl <;> [rw [hm1]; rw [hm3]] <;> decide,
      fun b hb ↦ (Nat.lt_one_iff.mp hb) ▸ ⟨1, h41, hm1⟩⟩
  have hnot_tame : ¬ G.IsTame hwf hfin := by
    intro htame
    rcases htame 4 with h | h | h
    · rw [conwayPair_def, hg4, hm4] at h; exact absurd h (by decide)
    · rw [conwayPair_def, hg4, hm4] at h; exact absurd h (by decide)
    · rw [hg4, hm4] at h; exact absurd h (by decide)
  exact ⟨G, hwf, hfin, hnot_tame, fun hm ↦ hnot_tame hm.isTame, fun hp ↦ hnot_tame hp.isTame⟩

end NimHeapAndWitnesses

end Digraph
