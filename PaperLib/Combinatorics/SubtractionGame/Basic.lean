module

public import PaperLib.Combinatorics.ImpartialGame.Remoteness
public import PaperLib.NumberTheory.Beatty.Basic
public import PaperLib.SetTheory.Game.Impartial

/-!
# Subtraction Games, Outcomes, Sprague–Grundy Values, and Conway Embedding

This module develops the foundational theory of one-heap normal-play subtraction games parameterized
by an arbitrary subtraction set $S \subseteq \mathbb{N}$. A position is a natural-number heap size
$u \in \mathbb{N}$, and a legal move from $u$ transitions to $v < u$ whenever $u - v \in S$.
Building directly on `Digraph` normal-play game theory, the generalized minimum excludant
`Nat.mexGap`, and Conway's impartial pre-game theory (`SetTheory.PGame`), this file provides:

1. **Two-valued outcome carrier (`Combinatorics.ImpartialOutcome`)**:
   finite type with constructors `.P` and `.N`, cardinality `2`, and canonical equivalence
   `ImpartialOutcome.equivBool` sending `.P ↦ true` and `.N ↦ false`.
2. **Subtraction game digraph and move neighborhoods**:
   `Combinatorics.subtractionDigraph`, well-foundedness of reverse moves, out-local finiteness,
   acyclicity, faithfulness on positive subtraction sets (`subtractionDigraph_eq_iff`), set-valued
   options `Combinatorics.subtractionNext` (with guarded `ℕ`-subtraction and `ℤ`-subtraction
   characterizations), and finite option sets `Combinatorics.subtractionNextFinset`.
3. **Normal-play outcomes and Sprague–Grundy function**:
   `Combinatorics.subtractionOutcome` bridged to `Digraph.IsPPosition` and `Digraph.IsNPosition`,
   strong-recursive nimber function `Combinatorics.subtractionSG` via `Nat.mexGap 1`, complement
   infimum identity `subtractionSG_eq_sInf_compl`, mex characterization `subtractionSG_eq_iff`,
   linear upper bound `subtractionSG_le`, prefix congruence `subtractionSG_congr_le` and
   `subtractionOutcome_congr_le`, and the Sprague–Grundy P/N criterion
   (`isPPosition_subtractionDigraph_iff_subtractionSG_eq_zero`,
   `subtractionOutcome_eq_P_iff_subtractionSG_eq_zero`,
   `subtractionOutcome_eq_N_iff_subtractionSG_pos`).
4. **Conway `SetTheory.PGame` realization and concrete witnesses**:
   strong-recursive pre-game embedding `Combinatorics.subtractionPGame` with `IsImpartial` and
   `IsShort` instances, exact Grundy alignment `grundy_subtractionPGame`, zero-equivalence
   characterization `equiv_zero_subtractionPGame_iff`, disjunctive-sum XOR law
   `grundy_subtractionPGame_add`, and concrete evaluations for full Nim ($S = \mathbb{N}_{>0}$),
   the parity game ($S = \{1\}$), and the degenerate $S = \{0\}$ boundary.

## Main declarations

- `Combinatorics.ImpartialOutcome`, `Combinatorics.instFintypeImpartialOutcome`,
  `Combinatorics.card_impartialOutcome`, `Combinatorics.ImpartialOutcome.equivBool`
- `Combinatorics.subtractionDigraph`, `Combinatorics.subtractionDigraph_wellFounded_flip`,
  `Combinatorics.subtractionDigraph_isOutLocallyFinite`,
  `Combinatorics.subtractionDigraph_isAcyclic`, `Combinatorics.subtractionDigraph_eq_iff`
- `Combinatorics.subtractionNext`, `Combinatorics.mem_subtractionNext_iff_sub`,
  `Combinatorics.mem_subtractionNext_iff_int`, `Combinatorics.subtractionNextFinset`,
  `Combinatorics.coe_subtractionNextFinset`
- `Combinatorics.subtractionOutcome`, `Combinatorics.subtractionOutcome_eq_P_iff_isPPosition`,
  `Combinatorics.subtractionOutcome_eq_N_iff_isNPosition`,
  `Combinatorics.subtractionOutcome_eq_P_iff_forall`,
  `Combinatorics.subtractionOutcome_eq_N_iff_exists`
- `Combinatorics.subtractionSG`, `Combinatorics.subtractionSG_def`,
  `Combinatorics.subtractionSG_eq_sInf_compl`, `Combinatorics.subtractionSG_eq_iff`,
  `Combinatorics.subtractionSG_le`, `Combinatorics.subtractionSG_congr_le`,
  `Combinatorics.subtractionOutcome_congr_le`
- `Combinatorics.isPPosition_subtractionDigraph_iff_subtractionSG_eq_zero`,
  `Combinatorics.subtractionOutcome_eq_P_iff_subtractionSG_eq_zero`,
  `Combinatorics.subtractionOutcome_eq_N_iff_subtractionSG_pos`,
  `Combinatorics.subtractionOutcome_eq_iff_subtractionSG_eq_zero`,
  `Combinatorics.subtractionOutcome_eq_N_iff_subtractionSG_ne_zero`
- `Combinatorics.subtractionPGame`, `Combinatorics.instIsImpartialSubtractionPGame`,
  `Combinatorics.instIsShortSubtractionPGame`, `Combinatorics.grundy_subtractionPGame`,
  `Combinatorics.equiv_zero_subtractionPGame_iff`, `Combinatorics.grundy_subtractionPGame_add`
- `Combinatorics.subtractionSG_pos_univ`, `Combinatorics.subtractionPGame_pos_univ_equiv_nim`,
  `Combinatorics.subtractionSG_singleton_one`, `Combinatorics.subtractionDigraph_singleton_zero`

## References

* Kai Liang, *Infinite Subtraction Games with Periodic Outcomes and Aperiodic SG Values*,
  arXiv:2608.17654 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

/-! ### 1. Two-valued impartial outcome type -/

section ImpartialOutcome

/-- Outcome class of a position in an impartial normal-play game: `.P` (previous-player win,
losing for the player to move) or `.N` (next-player win, winning for the player to move). -/
inductive ImpartialOutcome : Type
  /-- Previous-player winning (P) position: every legal move leads to an N-position. -/
  | P : ImpartialOutcome
  /-- Next-player winning (N) position: at least one legal move leads to a P-position. -/
  | N : ImpartialOutcome
  deriving DecidableEq, Inhabited

/-- Finite enumeration `{.P, .N}` of `ImpartialOutcome`. -/
instance instFintypeImpartialOutcome : Fintype ImpartialOutcome where
  elems := {.P, .N}
  complete := fun
    | .P => by simp
    | .N => by simp

/-- The outcome type `ImpartialOutcome` has exactly `2` elements. -/
@[simp, grind =]
theorem card_impartialOutcome : Fintype.card ImpartialOutcome = 2 := rfl

/-- Canonical equivalence between `ImpartialOutcome` and `Bool` sending `.P` to `true` and `.N` to
`false`. -/
def ImpartialOutcome.equivBool : ImpartialOutcome ≃ Bool where
  toFun
    | .P => true
    | .N => false
  invFun b := if b then .P else .N
  left_inv o := by cases o <;> rfl
  right_inv b := by cases b <;> rfl

/-- Evaluation of `ImpartialOutcome.equivBool` as the Boolean test `decide (o = .P)`. -/
@[simp, grind =]
theorem ImpartialOutcome.equivBool_apply (o : ImpartialOutcome) :
    o.equivBool = decide (o = .P) := by
  cases o <;> rfl

/-- Evaluation of `ImpartialOutcome.equivBool.symm` on a Boolean `b`. -/
@[simp, grind =]
theorem ImpartialOutcome.equivBool_symm_apply (b : Bool) :
    ImpartialOutcome.equivBool.symm b = if b then .P else .N := rfl

/-- An impartial outcome differs from `.P` if and only if it equals `.N`. -/
@[simp]
theorem ImpartialOutcome.ne_P_iff_eq_N {o : ImpartialOutcome} : o ≠ .P ↔ o = .N := by
  cases o <;> simp

/-- An impartial outcome differs from `.N` if and only if it equals `.P`. -/
@[simp]
theorem ImpartialOutcome.ne_N_iff_eq_P {o : ImpartialOutcome} : o ≠ .N ↔ o = .P := by
  cases o <;> simp

end ImpartialOutcome

/-! ### 2. Subtraction game digraph and option neighborhoods -/

section DigraphAndMoves

/-- The directed graph on `ℕ` of the one-heap subtraction game with subtraction set `S`: there is
a legal move from heap size `u` to heap size `v` precisely when `v < u` and `u - v ∈ S`. -/
def subtractionDigraph (S : Set ℕ) : Digraph ℕ where
  Adj u v := v < u ∧ u - v ∈ S

/-- Definitional unfolding of `subtractionDigraph`. -/
theorem subtractionDigraph_def (S : Set ℕ) :
    subtractionDigraph S = ⟨fun u v ↦ v < u ∧ u - v ∈ S⟩ := rfl

/-- Adjacency characterization for `subtractionDigraph S`. -/
@[simp, grind =]
theorem subtractionDigraph_adj_iff {S : Set ℕ} {u v : ℕ} :
    (subtractionDigraph S).Adj u v ↔ v < u ∧ u - v ∈ S := .rfl

/-- Reverse adjacency in `subtractionDigraph S` is well-founded, since every legal move strictly
decreases the natural-number heap size. -/
theorem subtractionDigraph_wellFounded_flip (S : Set ℕ) :
    WellFounded (flip (subtractionDigraph S).Adj) :=
  Digraph.wellFounded_flip_of_measure (f := id) fun h ↦ h.1

/-- Every subtraction game digraph is out-locally finite, as all options of `u` lie in `[0, u)`. -/
theorem subtractionDigraph_isOutLocallyFinite (S : Set ℕ) :
    (subtractionDigraph S).IsOutLocallyFinite :=
  Digraph.isOutLocallyFinite_iff.mpr fun u ↦
    (Set.finite_Iio u).subset fun _ hv ↦ (Digraph.mem_outNeighborSet_iff.mp hv).1

/-- Every subtraction game digraph is directed acyclic. -/
theorem subtractionDigraph_isAcyclic (S : Set ℕ) :
    (subtractionDigraph S).IsAcyclic :=
  Digraph.isAcyclic_of_wellFounded_flip (subtractionDigraph_wellFounded_flip S)

/-- Two subtraction sets consisting of positive integers determine the same subtraction digraph if
and only if they are equal. -/
theorem subtractionDigraph_eq_iff {S₁ S₂ : Set ℕ}
    (hS₁ : ∀ s ∈ S₁, 0 < s) (hS₂ : ∀ s ∈ S₂, 0 < s) :
    subtractionDigraph S₁ = subtractionDigraph S₂ ↔ S₁ = S₂ := by
  refine ⟨fun h ↦ Set.ext fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩, fun h ↦ h ▸ rfl⟩
  · have hadj : (subtractionDigraph S₁).Adj s 0 := ⟨hS₁ s hs, by simp [hs]⟩
    rw [h] at hadj
    simpa using hadj.2
  · have hadj : (subtractionDigraph S₂).Adj s 0 := ⟨hS₂ s hs, by simp [hs]⟩
    rw [← h] at hadj
    simpa using hadj.2

/-- Set of legal next heap sizes reachable in one move from `u` under subtraction set `S`. -/
def subtractionNext (S : Set ℕ) (u : ℕ) : Set ℕ :=
  (subtractionDigraph S).outNeighborSet u

/-- Definitional unfolding of `subtractionNext` as the out-neighborhood in `subtractionDigraph S`.
-/
theorem subtractionNext_def (S : Set ℕ) (u : ℕ) :
    subtractionNext S u = (subtractionDigraph S).outNeighborSet u := rfl

/-- Membership characterization for `subtractionNext S u`. -/
@[simp, grind =]
theorem mem_subtractionNext_iff {S : Set ℕ} {u v : ℕ} :
    v ∈ subtractionNext S u ↔ v < u ∧ u - v ∈ S := by
  rw [subtractionNext_def, Digraph.mem_outNeighborSet_iff, subtractionDigraph_adj_iff]

/-- Guarded `ℕ`-subtraction characterization of legal moves: when every element of `S` is positive,
`v ∈ subtractionNext S u` holds if and only if `v = u - s` for some `s ∈ S` with `s ≤ u`. -/
theorem mem_subtractionNext_iff_sub {S : Set ℕ} (hS : ∀ s ∈ S, 0 < s) {u v : ℕ} :
    v ∈ subtractionNext S u ↔ ∃ s ∈ S, s ≤ u ∧ v = u - s := by
  rw [mem_subtractionNext_iff]
  constructor
  · rintro ⟨hvu, hmem⟩
    exact ⟨u - v, hmem, Nat.sub_le u v, (Nat.sub_sub_self hvu.le).symm⟩
  · rintro ⟨s, hs, hsu, rfl⟩
    have hspos : 0 < s := hS s hs
    exact ⟨by omega, by simpa only [Nat.sub_sub_self hsu] using hs⟩

/-- Heap size `0` has no legal moves under any subtraction set `S`. -/
@[simp, grind =]
theorem subtractionNext_zero (S : Set ℕ) : subtractionNext S 0 = ∅ := by
  ext v
  simp

/-- The empty subtraction set `∅` admits no legal moves from any heap size `u`. -/
@[simp, grind =]
theorem subtractionNext_empty (u : ℕ) : subtractionNext ∅ u = ∅ := by
  ext v
  simp

/-- Integer-subtraction characterization of `subtractionNext`: when every element of `S` is
positive, `v ∈ subtractionNext S u` if and only if `(v : ℤ)` belongs to
`{w : ℤ | 0 ≤ w ∧ ∃ s ∈ S, w = (u : ℤ) - (s : ℤ)}`. -/
theorem mem_subtractionNext_iff_int {S : Set ℕ} (hS : ∀ s ∈ S, 0 < s) {u v : ℕ} :
    v ∈ subtractionNext S u ↔
      (v : ℤ) ∈ {w : ℤ | 0 ≤ w ∧ ∃ s ∈ S, w = (u : ℤ) - (s : ℤ)} := by
  rw [mem_subtractionNext_iff_sub hS, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, hsu, rfl⟩
    exact ⟨Int.natCast_nonneg _, s, hs, by omega⟩
  · rintro ⟨_, s, hs, hvz⟩
    exact ⟨s, hs, by omega, by omega⟩

/-- Finite set of legal next heap sizes from `u` under subtraction set `S`, obtained by filtering
`Finset.range u` by `u - v ∈ S`. -/
noncomputable def subtractionNextFinset (S : Set ℕ) (u : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range u).filter fun v ↦ u - v ∈ S

/-- Membership characterization for `subtractionNextFinset S u`. -/
@[simp, grind =]
theorem mem_subtractionNextFinset_iff {S : Set ℕ} {u v : ℕ} :
    v ∈ subtractionNextFinset S u ↔ v < u ∧ u - v ∈ S := by
  classical
  simp [subtractionNextFinset]

/-- Coercing `subtractionNextFinset S u` to `Set ℕ` recovers `subtractionNext S u`. -/
@[simp, grind =]
theorem coe_subtractionNextFinset (S : Set ℕ) (u : ℕ) :
    (subtractionNextFinset S u : Set ℕ) = subtractionNext S u := by
  ext v
  simp

/-- Heap size `0` has empty finite option set under any subtraction set `S`. -/
@[simp, grind =]
theorem subtractionNextFinset_zero (S : Set ℕ) : subtractionNextFinset S 0 = ∅ := by
  ext v
  simp

/-- The empty subtraction set `∅` yields an empty finite option set at every heap size `u`. -/
@[simp, grind =]
theorem subtractionNextFinset_empty (u : ℕ) : subtractionNextFinset ∅ u = ∅ := by
  ext v
  simp

end DigraphAndMoves

/-! ### 3. Normal-play outcome classification -/

section Outcome

/-- Normal-play outcome (`.P` or `.N`) of heap size `u` in the subtraction game with subtraction
set `S`, defined from `Digraph.IsPPosition` on `subtractionDigraph S`. -/
noncomputable def subtractionOutcome (S : Set ℕ) (u : ℕ) : ImpartialOutcome := by
  classical
  exact if (subtractionDigraph S).IsPPosition (subtractionDigraph_wellFounded_flip S) u
    then .P else .N

/-- Definitional unfolding of `subtractionOutcome` via `Digraph.IsPPosition`. -/
theorem subtractionOutcome_def (S : Set ℕ) (u : ℕ) :
    subtractionOutcome S u =
      @ite _ ((subtractionDigraph S).IsPPosition (subtractionDigraph_wellFounded_flip S) u)
        (Classical.propDecidable _) .P .N := by
  classical
  rw [subtractionOutcome]

/-- Heap size `u` has outcome `.P` if and only if `u` is a P-position of `subtractionDigraph S`. -/
theorem subtractionOutcome_eq_P_iff_isPPosition {S : Set ℕ} {u : ℕ} :
    subtractionOutcome S u = .P ↔
      (subtractionDigraph S).IsPPosition (subtractionDigraph_wellFounded_flip S) u := by
  classical
  rw [subtractionOutcome]
  split_ifs with h <;> simp [h]

/-- Heap size `u` has outcome `.N` if and only if `u` is an N-position of `subtractionDigraph S`. -/
theorem subtractionOutcome_eq_N_iff_isNPosition {S : Set ℕ} {u : ℕ} :
    subtractionOutcome S u = .N ↔
      (subtractionDigraph S).IsNPosition (subtractionDigraph_wellFounded_flip S) u := by
  rw [Digraph.isNPosition_iff_not_isPPosition, ← subtractionOutcome_eq_P_iff_isPPosition,
    ← ImpartialOutcome.ne_P_iff_eq_N]

/-- Recursive characterization of `.P`-outcomes: `subtractionOutcome S u = .P` holds if and only if
every legal next position `v ∈ subtractionNext S u` has outcome `.N`. -/
theorem subtractionOutcome_eq_P_iff_forall {S : Set ℕ} {u : ℕ} :
    subtractionOutcome S u = .P ↔
      ∀ v ∈ subtractionNext S u, subtractionOutcome S v = .N := by
  rw [subtractionOutcome_eq_P_iff_isPPosition, Digraph.isPPosition_iff]
  simp only [subtractionDigraph_adj_iff, ← mem_subtractionNext_iff,
    ← subtractionOutcome_eq_P_iff_isPPosition, ← ImpartialOutcome.ne_P_iff_eq_N]

/-- Recursive characterization of `.N`-outcomes: `subtractionOutcome S u = .N` holds if and only if
some legal next position `v ∈ subtractionNext S u` has outcome `.P`. -/
theorem subtractionOutcome_eq_N_iff_exists {S : Set ℕ} {u : ℕ} :
    subtractionOutcome S u = .N ↔
      ∃ v ∈ subtractionNext S u, subtractionOutcome S v = .P := by
  rw [← ImpartialOutcome.ne_P_iff_eq_N, ne_eq, subtractionOutcome_eq_P_iff_forall]
  push Not
  simp only [ImpartialOutcome.ne_N_iff_eq_P]

/-- Heap size `0` is always a `.P`-position. -/
@[simp, grind =]
theorem subtractionOutcome_zero (S : Set ℕ) : subtractionOutcome S 0 = .P := by
  rw [subtractionOutcome_eq_P_iff_forall]
  simp

/-- Under the empty subtraction set `∅`, every heap size `u` is a `.P`-position. -/
@[simp, grind =]
theorem subtractionOutcome_empty (u : ℕ) : subtractionOutcome ∅ u = .P := by
  rw [subtractionOutcome_eq_P_iff_forall]
  simp

end Outcome

/-! ### 4. Sprague–Grundy function and P/N characterization -/

section SpragueGrundy

/-- The Sprague–Grundy (nimber) function of the subtraction game with subtraction set `S`, defined
by strong recursion on heap size `u` via the classical minimum excludant `Nat.mexGap 1`. -/
noncomputable def subtractionSG (S : Set ℕ) : ℕ → ℕ :=
  Nat.lt_wfRel.wf.fix fun u ih ↦
    Nat.mexGap 1 ((subtractionNextFinset S u).attach.image fun v ↦
      ih v.val (mem_subtractionNextFinset_iff.mp v.property).1)

/-- Recursive minimum-excludant unfolding of `subtractionSG`. -/
theorem subtractionSG_def (S : Set ℕ) (u : ℕ) :
    subtractionSG S u = Nat.mexGap 1 ((subtractionNextFinset S u).image (subtractionSG S)) := by
  conv_lhs => rw [subtractionSG, WellFounded.fix_eq]
  congr 1
  ext g
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨v, hv, hg⟩ ↦ ⟨v, hv, hg⟩, fun ⟨v, hv, hg⟩ ↦ ⟨v, hv, hg⟩⟩

/-- Exact mex characterization of `subtractionSG S u = g`: no option `v ∈ subtractionNext S u` has
Sprague–Grundy value `g`, and every `g' < g` is realized by some `v ∈ subtractionNext S u`. -/
theorem subtractionSG_eq_iff {S : Set ℕ} {u g : ℕ} :
    subtractionSG S u = g ↔
      (∀ v ∈ subtractionNext S u, subtractionSG S v ≠ g) ∧
        ∀ g' < g, ∃ v ∈ subtractionNext S u, subtractionSG S v = g' := by
  rw [subtractionSG_def, Nat.mexGap_one_eq_iff]
  simp only [Finset.mem_image, not_exists, not_and]
  simp only [← Finset.mem_coe, coe_subtractionNextFinset]

/-- Every legal move `v ∈ subtractionNext S u` changes the Sprague–Grundy value. -/
theorem subtractionSG_ne_of_mem_subtractionNext {S : Set ℕ} {u v : ℕ}
    (hv : v ∈ subtractionNext S u) : subtractionSG S v ≠ subtractionSG S u :=
  (subtractionSG_eq_iff.mp rfl).1 v hv

/-- Every natural number strictly below `subtractionSG S u` is attained as `subtractionSG S v` at
some legal next position `v ∈ subtractionNext S u`. -/
theorem exists_mem_subtractionNext_subtractionSG_eq {S : Set ℕ} {u g' : ℕ}
    (hg' : g' < subtractionSG S u) :
    ∃ v ∈ subtractionNext S u, subtractionSG S v = g' :=
  (subtractionSG_eq_iff.mp rfl).2 g' hg'

/-- Set-theoretic `sInf` formula for `subtractionSG S u` as the least natural number in the
nonempty complement `(subtractionSG S '' subtractionNext S u)ᶜ`. -/
theorem subtractionSG_eq_sInf_compl (S : Set ℕ) (u : ℕ) :
    subtractionSG S u = sInf (subtractionSG S '' subtractionNext S u)ᶜ := by
  set A : Set ℕ := (subtractionSG S '' subtractionNext S u)ᶜ
  have hmem : subtractionSG S u ∈ A := by
    rintro ⟨v, hv, hvg⟩
    exact subtractionSG_ne_of_mem_subtractionNext hv hvg
  refine le_antisymm ?_ (Nat.sInf_le hmem)
  by_contra hlt
  push Not at hlt
  have hsInf_mem : sInf A ∈ A := Nat.sInf_mem ⟨subtractionSG S u, hmem⟩
  obtain ⟨v, hv, hvg⟩ := exists_mem_subtractionNext_subtractionSG_eq hlt
  exact hsInf_mem ⟨v, hv, hvg⟩

/-- The Sprague–Grundy value at heap size `u` never exceeds `u`. -/
theorem subtractionSG_le (S : Set ℕ) (u : ℕ) : subtractionSG S u ≤ u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_contra hlt
    push Not at hlt
    obtain ⟨v, hv, hvg⟩ := exists_mem_subtractionNext_subtractionSG_eq hlt
    have hvu : v < u := (mem_subtractionNext_iff.mp hv).1
    have hle : subtractionSG S v ≤ v := ih v hvu
    omega

/-- The Sprague–Grundy value at heap size `0` is `0`. -/
@[simp, grind =]
theorem subtractionSG_zero (S : Set ℕ) : subtractionSG S 0 = 0 := by
  rw [subtractionSG_def, subtractionNextFinset_zero, Finset.image_empty, Nat.mexGap_empty]

/-- Under the empty subtraction set `∅`, every heap size `u` has Sprague–Grundy value `0`. -/
@[simp, grind =]
theorem subtractionSG_empty (u : ℕ) : subtractionSG ∅ u = 0 := by
  rw [subtractionSG_def, subtractionNextFinset_empty, Finset.image_empty, Nat.mexGap_empty]

/-- Prefix congruence for `subtractionSG`: `subtractionSG S u` depends only on membership in `S`
of elements `s ≤ u`. -/
theorem subtractionSG_congr_le {S₁ S₂ : Set ℕ} {u : ℕ}
    (h : ∀ s ≤ u, s ∈ S₁ ↔ s ∈ S₂) :
    subtractionSG S₁ u = subtractionSG S₂ u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    rw [subtractionSG_def S₁ u, subtractionSG_def S₂ u]
    congr 1
    have hfin : subtractionNextFinset S₁ u = subtractionNextFinset S₂ u := by
      ext v
      simp only [mem_subtractionNextFinset_iff]
      exact and_congr_right fun _ ↦ h (u - v) (Nat.sub_le u v)
    rw [hfin]
    exact Finset.image_congr fun v hv ↦
      ih v (mem_subtractionNextFinset_iff.mp hv).1
        fun s hs ↦ h s (hs.trans (mem_subtractionNextFinset_iff.mp hv).1.le)

/-- **Sprague–Grundy theorem for subtraction digraphs**: heap size `u` is a P-position of
`subtractionDigraph S` if and only if `subtractionSG S u = 0`. -/
theorem isPPosition_subtractionDigraph_iff_subtractionSG_eq_zero {S : Set ℕ} {u : ℕ} :
    (subtractionDigraph S).IsPPosition (subtractionDigraph_wellFounded_flip S) u ↔
      subtractionSG S u = 0 := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    rw [Digraph.isPPosition_iff, subtractionSG_eq_iff]
    simp only [subtractionDigraph_adj_iff, ← mem_subtractionNext_iff, Nat.not_lt_zero,
      IsEmpty.forall_iff, implies_true, and_true]
    exact forall_congr' fun v ↦ imp_congr_right fun hv ↦
      (ih v (mem_subtractionNext_iff.mp hv).1).not

/-- Heap size `u` has normal-play outcome `.P` if and only if `subtractionSG S u = 0`. -/
theorem subtractionOutcome_eq_P_iff_subtractionSG_eq_zero {S : Set ℕ} {u : ℕ} :
    subtractionOutcome S u = .P ↔ subtractionSG S u = 0 :=
  subtractionOutcome_eq_P_iff_isPPosition.trans
    isPPosition_subtractionDigraph_iff_subtractionSG_eq_zero

/-- Outcome-zero equivalence `subtractionOutcome S u = .P ↔ subtractionSG S u = 0`. -/
theorem subtractionOutcome_eq_iff_subtractionSG_eq_zero {S : Set ℕ} {u : ℕ} :
    subtractionOutcome S u = .P ↔ subtractionSG S u = 0 :=
  subtractionOutcome_eq_P_iff_subtractionSG_eq_zero

/-- Heap size `u` has normal-play outcome `.N` if and only if `0 < subtractionSG S u`. -/
theorem subtractionOutcome_eq_N_iff_subtractionSG_pos {S : Set ℕ} {u : ℕ} :
    subtractionOutcome S u = .N ↔ 0 < subtractionSG S u := by
  rw [← ImpartialOutcome.ne_P_iff_eq_N, ne_eq, subtractionOutcome_eq_P_iff_subtractionSG_eq_zero,
    Nat.pos_iff_ne_zero]

/-- Heap size `u` has normal-play outcome `.N` if and only if `subtractionSG S u ≠ 0`. -/
theorem subtractionOutcome_eq_N_iff_subtractionSG_ne_zero {S : Set ℕ} {u : ℕ} :
    subtractionOutcome S u = .N ↔ subtractionSG S u ≠ 0 := by
  rw [subtractionOutcome_eq_N_iff_subtractionSG_pos, Nat.pos_iff_ne_zero]

/-- Prefix congruence for `subtractionOutcome`: `subtractionOutcome S u` depends only on membership
in `S` of elements `s ≤ u`. -/
theorem subtractionOutcome_congr_le {S₁ S₂ : Set ℕ} {u : ℕ}
    (h : ∀ s ≤ u, s ∈ S₁ ↔ s ∈ S₂) :
    subtractionOutcome S₁ u = subtractionOutcome S₂ u := by
  have heq := subtractionSG_congr_le h
  cases h₁ : subtractionOutcome S₁ u <;> cases h₂ : subtractionOutcome S₂ u
  · rfl
  · exfalso
    have h0 := subtractionOutcome_eq_P_iff_subtractionSG_eq_zero.mp h₁
    have hne := subtractionOutcome_eq_N_iff_subtractionSG_ne_zero.mp h₂
    exact hne (heq ▸ h0)
  · exfalso
    have hne := subtractionOutcome_eq_N_iff_subtractionSG_ne_zero.mp h₁
    have h0 := subtractionOutcome_eq_P_iff_subtractionSG_eq_zero.mp h₂
    exact hne (heq.trans h0)
  · rfl

end SpragueGrundy

/-! ### 5. Conway `SetTheory.PGame` realization -/

section PGameRealization

/-- Conway pre-game realization of heap size `u` in the subtraction game with subtraction set `S`,
defined by strong recursion with symmetric Left and Right move index type
`↥(subtractionNextFinset S u)`. -/
noncomputable def subtractionPGame (S : Set ℕ) : ℕ → SetTheory.PGame.{0} :=
  Nat.lt_wfRel.wf.fix fun u ih ↦
    SetTheory.PGame.mk
      ↥(subtractionNextFinset S u)
      ↥(subtractionNextFinset S u)
      (fun v ↦ ih v.val (mem_subtractionNextFinset_iff.mp v.property).1)
      (fun v ↦ ih v.val (mem_subtractionNextFinset_iff.mp v.property).1)

/-- Recursive constructor equation for `subtractionPGame`. -/
theorem subtractionPGame_def (S : Set ℕ) (u : ℕ) :
    subtractionPGame S u =
      SetTheory.PGame.mk
        ↥(subtractionNextFinset S u)
        ↥(subtractionNextFinset S u)
        (fun v ↦ subtractionPGame S v.val)
        (fun v ↦ subtractionPGame S v.val) := by
  conv_lhs => rw [subtractionPGame, WellFounded.fix_eq]
  rfl

/-- Every subtraction game pre-game `subtractionPGame S u` is impartial. -/
instance instIsImpartialSubtractionPGame (S : Set ℕ) (u : ℕ) :
    SetTheory.PGame.IsImpartial (subtractionPGame S u) := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    rw [subtractionPGame_def]
    have hopt : ∀ v : ↥(subtractionNextFinset S u),
        SetTheory.PGame.IsImpartial (subtractionPGame S v.val) :=
      fun v ↦ ih v.val (mem_subtractionNextFinset_iff.mp v.property).1
    exact @SetTheory.PGame.IsImpartial.of_symm
      ↥(subtractionNextFinset S u) (fun v ↦ subtractionPGame S v.val) hopt

/-- Every subtraction game pre-game `subtractionPGame S u` is short (hereditarily finite). -/
instance instIsShortSubtractionPGame (S : Set ℕ) (u : ℕ) :
    SetTheory.PGame.IsShort (subtractionPGame S u) := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    rw [subtractionPGame_def, SetTheory.PGame.isShort_mk_iff]
    refine ⟨inferInstance, inferInstance, ?_, ?_⟩ <;>
      exact fun v ↦ ih v.val (mem_subtractionNextFinset_iff.mp v.property).1

/-- The ordinal Grundy value of `subtractionPGame S u` equals the natural-number Sprague–Grundy
value `subtractionSG S u` cast to `Ordinal.{0}`. -/
@[simp, grind =]
theorem grundy_subtractionPGame (S : Set ℕ) (u : ℕ) :
    (subtractionPGame S u).grundy = ((subtractionSG S u : ℕ) : Ordinal.{0}) := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    rw [subtractionPGame_def, SetTheory.PGame.grundy_mk, Ordinal.mex_eq_iff]
    constructor
    · rintro ⟨v, hv⟩
      dsimp only at hv
      have hvu : v.val < u := (mem_subtractionNextFinset_iff.mp v.property).1
      rw [ih v.val hvu, Nat.cast_inj] at hv
      have hv_mem : v.val ∈ subtractionNext S u := by
        rw [← coe_subtractionNextFinset]
        exact v.property
      exact subtractionSG_ne_of_mem_subtractionNext hv_mem hv
    · intro b hb
      obtain ⟨g', rfl⟩ := Ordinal.eq_natCast_of_le_natCast hb.le
      obtain ⟨v, hv, hvg⟩ := exists_mem_subtractionNext_subtractionSG_eq (Nat.cast_lt.mp hb)
      have hv_fin : v ∈ subtractionNextFinset S u := by
        rwa [← Finset.mem_coe, coe_subtractionNextFinset]
      refine ⟨⟨v, hv_fin⟩, ?_⟩
      dsimp only
      rw [ih v (mem_subtractionNext_iff.mp hv).1, hvg]

/-- Every `subtractionPGame S u` is Conway-equivalent to the Nim heap of size
`subtractionSG S u`. -/
theorem subtractionPGame_equiv_nim (S : Set ℕ) (u : ℕ) :
    (subtractionPGame S u).Equiv (SetTheory.PGame.nim (subtractionSG S u)) :=
  SetTheory.PGame.IsImpartial.equiv_nim_iff.mpr (grundy_subtractionPGame S u)

/-- The Conway pre-game `subtractionPGame S u` is equivalent to `0` if and only if heap size `u`
has normal-play outcome `.P`. -/
theorem equiv_zero_subtractionPGame_iff (S : Set ℕ) (u : ℕ) :
    (subtractionPGame S u).Equiv 0 ↔ subtractionOutcome S u = .P := by
  rw [SetTheory.PGame.IsImpartial.equiv_zero_iff_grundy_eq_zero, grundy_subtractionPGame,
    Nat.cast_eq_zero, subtractionOutcome_eq_P_iff_subtractionSG_eq_zero]

/-- Disjunctive-sum Bouton formula for two subtraction game heaps: the Grundy value of
`subtractionPGame S₁ u₁ + subtractionPGame S₂ u₂` is the bitwise XOR of their Sprague–Grundy
values. -/
@[simp, grind =]
theorem grundy_subtractionPGame_add (S₁ S₂ : Set ℕ) (u₁ u₂ : ℕ) :
    (subtractionPGame S₁ u₁ + subtractionPGame S₂ u₂).grundy =
      ((subtractionSG S₁ u₁ ^^^ subtractionSG S₂ u₂ : ℕ) : Ordinal.{0}) :=
  SetTheory.PGame.IsImpartial.grundy_add_of_natCast
    (grundy_subtractionPGame S₁ u₁) (grundy_subtractionPGame S₂ u₂)

end PGameRealization

/-! ### 6. Concrete witnesses (under standard Lean axioms) -/

section ConcreteWitnesses

/-- In the unrestricted positive subtraction game $S = \mathbb{N}_{>0}$ (one-heap Nim), the
Sprague–Grundy value of heap size `u` is `u`. -/
@[simp, grind =]
theorem subtractionSG_pos_univ (u : ℕ) : subtractionSG {s : ℕ | 0 < s} u = u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    rw [subtractionSG_eq_iff]
    constructor
    · intro v hv
      have hvu : v < u := (mem_subtractionNext_iff.mp hv).1
      rw [ih v hvu]
      exact hvu.ne
    · intro g' hg'
      have hmem : g' ∈ subtractionNext {s : ℕ | 0 < s} u := by
        rw [mem_subtractionNext_iff, Set.mem_ofPred_eq]
        exact ⟨hg', Nat.sub_pos_of_lt hg'⟩
      exact ⟨g', hmem, ih g' hg'⟩

/-- For $S = \mathbb{N}_{>0}$, `subtractionPGame {s : ℕ | 0 < s} u` is Conway-equivalent to the
canonical Nim heap `SetTheory.PGame.nim u`. -/
theorem subtractionPGame_pos_univ_equiv_nim (u : ℕ) :
    (subtractionPGame {s : ℕ | 0 < s} u).Equiv (SetTheory.PGame.nim u) :=
  SetTheory.PGame.IsImpartial.equiv_nim_iff.mpr
    (by rw [grundy_subtractionPGame, subtractionSG_pos_univ])

/-- In the single-token subtraction game $S = \{1\}$, the Sprague–Grundy value at heap size `u` is
`u % 2`. -/
@[simp, grind =]
theorem subtractionSG_singleton_one (u : ℕ) : subtractionSG {1} u = u % 2 := by
  induction u with
  | zero => exact subtractionSG_zero {1}
  | succ u ih =>
    rw [subtractionSG_eq_iff]
    constructor
    · intro v hv
      rw [mem_subtractionNext_iff, Set.mem_singleton_iff] at hv
      have hvu : v = u := by omega
      rw [hvu, ih]
      omega
    · intro g' hg'
      have hg0 : g' = 0 := by omega
      have hu0 : u % 2 = 0 := by omega
      have hmem : u ∈ subtractionNext {1} (u + 1) := by
        rw [mem_subtractionNext_iff, Set.mem_singleton_iff]
        omega
      exact ⟨u, hmem, by omega⟩

/-- Sharpness witness for the positivity hypothesis `∀ s ∈ S, 0 < s` in `subtractionDigraph_eq_iff`:
`{0}` and `∅` are distinct sets yet induce the same empty subtraction digraph `⊥`. -/
theorem subtractionDigraph_singleton_zero :
    subtractionDigraph {0} = ⊥ ∧ ({0} : Set ℕ) ≠ ∅ := by
  refine ⟨?_, (Set.singleton_nonempty 0).ne_empty⟩
  ext u v
  simp only [subtractionDigraph_adj_iff, Set.mem_singleton_iff, Digraph.bot_adj, iff_false]
  omega

end ConcreteWitnesses

end Combinatorics
