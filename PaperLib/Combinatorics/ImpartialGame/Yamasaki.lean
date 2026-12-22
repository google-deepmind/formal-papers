module

public import PaperLib.Combinatorics.ImpartialGame.Grundy
public import PaperLib.Combinatorics.ImpartialGame.Misere

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise

/-!
# Yamasaki's Phase Theory and Universal Admissibility for Impartial Misère Games

This module develops Yohei Yamasaki's theory of final and normal phases, misère admissibility, and
universal misère admissibility for impartial game digraphs `G : Digraph V` with well-founded
reverse move relation `WellFounded (flip G.Adj)` and out-local finiteness `G.IsOutLocallyFinite`,
proved entirely under standard Lean axioms:

1. **Final and normal phases (`Digraph.IsFinalPhase`, `Digraph.IsNormalPhase`)**:
   - Well-founded recursion splitting positions with Grundy value `0` or `1` into final phase
     (sinks, non-sink `g = 0` positions admitting a final `g = 1` option, and `g = 1` positions
     whose `g = 0` options are all final) versus normal phase (all remaining positions, including
     all `g > 1`).
2. **Misère admissibility and universal misère admissibility**:
   - `Digraph.IsMisereAdmissible`: every `g > 1` position admits either a normal `g = 0` option or
     a final `g = 1` option.
   - `Digraph.IsUniversallyMisereAdmissible`: Yamasaki's three conditions (coherence of normal
     `g = 1` and final `g = 0` transitions, plus matching-phase `{0, 1}` option pairs from every
     `g > 1` position).
   - Every universally misère-admissible digraph is misère-admissible; sufficient criterion from
     every non-sink `g = 0` position admitting a `g = 1` option.
3. **Misère P-position characterization and disjunctive sum preservation**:
   - `Digraph.isMiserePPosition_iff_of_isMisereAdmissible`: in any misère-admissible digraph,
     misère P-positions are exactly normal `g = 0` positions together with final `g = 1` positions.
   - `Digraph.isFinalPhase_cartSum_iff` and `Digraph.IsUniversallyMisereAdmissible.cartSum`: the
     disjunctive sum `G.cartSum H` of universally misère-admissible digraphs is universally
     misère-admissible, with final phase characterized componentwise.
4. **Infinite-carrier Nim-heap instance and finite counterexamples**:
   - `Digraph.isFinalPhase_nimHeap_iff`, `Digraph.isUniversallyMisereAdmissible_nimHeap`, and
     finite separating witnesses `Digraph.exists_fin_five_isMisereAdmissible_not_universal` and
     `Digraph.exists_fin_six_not_isMisereAdmissible`.

## Main declarations

- `Digraph.IsFinalPhase`, `Digraph.IsNormalPhase`, `Digraph.grundy_le_one_of_isFinalPhase`
- `Digraph.IsMisereAdmissible`, `Digraph.IsUniversallyMisereAdmissible`
- `Digraph.IsUniversallyMisereAdmissible.isMisereAdmissible`,
  `Digraph.isFinalPhase_of_forall_grundy_eq_zero`,
  `Digraph.IsMisereAdmissible.isUniversallyMisereAdmissible_of_forall_grundy_eq_zero`
- `Digraph.isMiserePPosition_iff_of_isMisereAdmissible`
- `Digraph.isFinalPhase_cartSum_iff`, `Digraph.IsUniversallyMisereAdmissible.cartSum`
- `Digraph.isFinalPhase_nimHeap_iff`, `Digraph.isUniversallyMisereAdmissible_nimHeap`,
  `Digraph.isMisereAdmissible_nimHeap`
- `Digraph.exists_fin_five_isMisereAdmissible_not_universal`,
  `Digraph.exists_fin_six_not_isMisereAdmissible`

## References

* Shun-ichi Kimura, Takahiro Yamashita, *On variations of Yama Nim and Triangular Nim*,
  arXiv:2310.06610 (2023) (source licensed under CC BY 4.0).
-/

public section

open Function Relation Set

namespace Digraph

/-! ### 1. Final and normal phases -/

section Phase
variable {V : Type*}

/-- A position `s` in a well-founded out-locally finite game digraph `G` is in the **final phase**
(in Yamasaki's misère classification) when either:
- `G.grundy hwf hfin s = 0` and either `s` is a sink or `s` admits an option of Grundy value `1`
  in the final phase; or
- `G.grundy hwf hfin s = 1` and every option of `s` with Grundy value `0` is in the final phase.
Positions with Grundy value greater than `1` are never in the final phase. -/
def IsFinalPhase (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) : V → Prop :=
  hwf.fix fun s f ↦
    (G.grundy hwf hfin s = 0 ∧
      (G.IsSink s ∨ ∃ (t : V) (h : G.Adj s t), G.grundy hwf hfin t = 1 ∧ f t h)) ∨
    (G.grundy hwf hfin s = 1 ∧
      ∀ (t : V) (h : G.Adj s t), G.grundy hwf hfin t = 0 → f t h)

/-- Recursive unfolding of `Digraph.IsFinalPhase`. -/
lemma isFinalPhase_def (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (s : V) :
    G.IsFinalPhase hwf hfin s =
      ((G.grundy hwf hfin s = 0 ∧
        (G.IsSink s ∨
          ∃ t : V, G.Adj s t ∧ G.grundy hwf hfin t = 1 ∧ G.IsFinalPhase hwf hfin t)) ∨
      (G.grundy hwf hfin s = 1 ∧
        ∀ t : V, G.Adj s t → G.grundy hwf hfin t = 0 → G.IsFinalPhase hwf hfin t)) := by
  conv_lhs => rw [IsFinalPhase, WellFounded.fix_eq]
  simp only [exists_prop]
  rfl

/-- `Digraph.IsFinalPhase` is independent of the proof witnesses `hwf` and `hfin`. -/
theorem isFinalPhase_congr {G : Digraph V} {hwf₁ hwf₂ : WellFounded (flip G.Adj)}
    {hfin₁ hfin₂ : G.IsOutLocallyFinite} (s : V) :
    G.IsFinalPhase hwf₁ hfin₁ s ↔ G.IsFinalPhase hwf₂ hfin₂ s := .rfl

/-- A position `s` is in the **normal phase** when it is not in the final phase. -/
def IsNormalPhase (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (s : V) : Prop :=
  ¬ G.IsFinalPhase hwf hfin s

/-- Definitional unfolding of `Digraph.IsNormalPhase`. -/
lemma isNormalPhase_def (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (s : V) :
    G.IsNormalPhase hwf hfin s = ¬ G.IsFinalPhase hwf hfin s := by rfl

/-- Characterization of `Digraph.IsNormalPhase` as the negation of `Digraph.IsFinalPhase`. -/
@[simp, grind =]
theorem isNormalPhase_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} :
    G.IsNormalPhase hwf hfin s ↔ ¬ G.IsFinalPhase hwf hfin s := by
  rw [isNormalPhase_def]

/-- Every sink (terminal position) lies in the final phase. -/
@[simp]
theorem isFinalPhase_of_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : G.IsSink s) :
    G.IsFinalPhase hwf hfin s := by
  rw [isFinalPhase_def]
  exact .inl ⟨G.grundy_eq_zero_of_isSink hs, .inl hs⟩

/-- At a position `s` with Grundy value `0`, `s` is in the final phase if and only if `s` is a
sink or admits an option of Grundy value `1` in the final phase. -/
theorem isFinalPhase_iff_of_grundy_eq_zero {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : G.grundy hwf hfin s = 0) :
    G.IsFinalPhase hwf hfin s ↔
      G.IsSink s ∨ ∃ t : V, G.Adj s t ∧ G.grundy hwf hfin t = 1 ∧ G.IsFinalPhase hwf hfin t := by
  rw [isFinalPhase_def, hs]
  simp

/-- At a non-sink `s` with Grundy value `0`, `s` is in the final phase if and only if it admits an
option of Grundy value `1` in the final phase. -/
theorem isFinalPhase_iff_of_grundy_eq_zero_of_not_isSink {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {hfin : G.IsOutLocallyFinite} {s : V}
    (hns : ¬ G.IsSink s) (hs : G.grundy hwf hfin s = 0) :
    G.IsFinalPhase hwf hfin s ↔
      ∃ t : V, G.Adj s t ∧ G.grundy hwf hfin t = 1 ∧ G.IsFinalPhase hwf hfin t := by
  rw [isFinalPhase_iff_of_grundy_eq_zero hs, or_iff_right hns]

/-- At a position `s` with Grundy value `1`, `s` is in the final phase if and only if every option
of `s` with Grundy value `0` is in the final phase. -/
theorem isFinalPhase_iff_of_grundy_eq_one {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : G.grundy hwf hfin s = 1) :
    G.IsFinalPhase hwf hfin s ↔
      ∀ t : V, G.Adj s t → G.grundy hwf hfin t = 0 → G.IsFinalPhase hwf hfin t := by
  rw [isFinalPhase_def, hs]
  simp

/-- Every position with Grundy value strictly greater than `1` is not in the final phase. -/
theorem not_isFinalPhase_of_one_lt_grundy {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : 1 < G.grundy hwf hfin s) :
    ¬ G.IsFinalPhase hwf hfin s := by
  rw [isFinalPhase_def]
  omega

/-- Every position in the final phase has Grundy value at most `1`. -/
theorem grundy_le_one_of_isFinalPhase {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : G.IsFinalPhase hwf hfin s) :
    G.grundy hwf hfin s ≤ 1 := by
  by_contra hlt
  exact not_isFinalPhase_of_one_lt_grundy (Nat.lt_of_not_le hlt) hs

end Phase

/-! ### 2. Misère admissibility and universal misère admissibility -/

section Admissibility
variable {V : Type*}

/-- A well-founded out-locally finite game digraph `G` is **misère-admissible** (Yamasaki) if
every position `s` with Grundy value greater than `1` admits either a normal-phase option of
Grundy value `0` or a final-phase option of Grundy value `1`. -/
def IsMisereAdmissible (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) : Prop :=
  ∀ s : V, 1 < G.grundy hwf hfin s →
    (∃ t : V, G.Adj s t ∧ G.grundy hwf hfin t = 0 ∧ ¬ G.IsFinalPhase hwf hfin t) ∨
      (∃ t : V, G.Adj s t ∧ G.grundy hwf hfin t = 1 ∧ G.IsFinalPhase hwf hfin t)

/-- Definitional unfolding of `Digraph.IsMisereAdmissible`. -/
lemma isMisereAdmissible_def (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) :
    G.IsMisereAdmissible hwf hfin =
      (∀ s : V, 1 < G.grundy hwf hfin s →
        (∃ t : V, G.Adj s t ∧ G.grundy hwf hfin t = 0 ∧ ¬ G.IsFinalPhase hwf hfin t) ∨
          (∃ t : V, G.Adj s t ∧ G.grundy hwf hfin t = 1 ∧ G.IsFinalPhase hwf hfin t)) := by rfl

/-- Characterization of `Digraph.IsMisereAdmissible`. -/
theorem isMisereAdmissible_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} :
    G.IsMisereAdmissible hwf hfin ↔
      ∀ s : V, 1 < G.grundy hwf hfin s →
        (∃ t : V, G.Adj s t ∧ G.grundy hwf hfin t = 0 ∧ ¬ G.IsFinalPhase hwf hfin t) ∨
          (∃ t : V, G.Adj s t ∧ G.grundy hwf hfin t = 1 ∧ G.IsFinalPhase hwf hfin t) := by
  rw [isMisereAdmissible_def]

/-- A well-founded out-locally finite game digraph `G` is **universally misère-admissible**
(Yamasaki) if:
1. every normal-phase position of Grundy value `1` sends all `g = 0` options to the normal phase;
2. every final-phase position of Grundy value `0` sends all `g = 1` options to the final phase;
3. every position with `g > 1` has options `t₀` (`g = 0`) and `t₁` (`g = 1`) in the same phase. -/
def IsUniversallyMisereAdmissible (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) : Prop :=
  (∀ s : V, G.grundy hwf hfin s = 1 → ¬ G.IsFinalPhase hwf hfin s →
    ∀ t : V, G.Adj s t → G.grundy hwf hfin t = 0 → ¬ G.IsFinalPhase hwf hfin t) ∧
  (∀ s : V, G.grundy hwf hfin s = 0 → G.IsFinalPhase hwf hfin s →
    ∀ t : V, G.Adj s t → G.grundy hwf hfin t = 1 → G.IsFinalPhase hwf hfin t) ∧
  (∀ s : V, 1 < G.grundy hwf hfin s →
    ∃ t₀ t₁ : V, G.Adj s t₀ ∧ G.Adj s t₁ ∧
      G.grundy hwf hfin t₀ = 0 ∧ G.grundy hwf hfin t₁ = 1 ∧
      (G.IsFinalPhase hwf hfin t₀ ↔ G.IsFinalPhase hwf hfin t₁))

/-- Definitional unfolding of `Digraph.IsUniversallyMisereAdmissible`. -/
lemma isUniversallyMisereAdmissible_def (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) :
    G.IsUniversallyMisereAdmissible hwf hfin =
      ((∀ s : V, G.grundy hwf hfin s = 1 → ¬ G.IsFinalPhase hwf hfin s →
        ∀ t : V, G.Adj s t → G.grundy hwf hfin t = 0 → ¬ G.IsFinalPhase hwf hfin t) ∧
      (∀ s : V, G.grundy hwf hfin s = 0 → G.IsFinalPhase hwf hfin s →
        ∀ t : V, G.Adj s t → G.grundy hwf hfin t = 1 → G.IsFinalPhase hwf hfin t) ∧
      (∀ s : V, 1 < G.grundy hwf hfin s →
        ∃ t₀ t₁ : V, G.Adj s t₀ ∧ G.Adj s t₁ ∧
          G.grundy hwf hfin t₀ = 0 ∧ G.grundy hwf hfin t₁ = 1 ∧
          (G.IsFinalPhase hwf hfin t₀ ↔ G.IsFinalPhase hwf hfin t₁))) := by rfl

/-- Characterization of `Digraph.IsUniversallyMisereAdmissible`. -/
theorem isUniversallyMisereAdmissible_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} :
    G.IsUniversallyMisereAdmissible hwf hfin ↔
      (∀ s : V, G.grundy hwf hfin s = 1 → ¬ G.IsFinalPhase hwf hfin s →
        ∀ t : V, G.Adj s t → G.grundy hwf hfin t = 0 → ¬ G.IsFinalPhase hwf hfin t) ∧
      (∀ s : V, G.grundy hwf hfin s = 0 → G.IsFinalPhase hwf hfin s →
        ∀ t : V, G.Adj s t → G.grundy hwf hfin t = 1 → G.IsFinalPhase hwf hfin t) ∧
      (∀ s : V, 1 < G.grundy hwf hfin s →
        ∃ t₀ t₁ : V, G.Adj s t₀ ∧ G.Adj s t₁ ∧
          G.grundy hwf hfin t₀ = 0 ∧ G.grundy hwf hfin t₁ = 1 ∧
          (G.IsFinalPhase hwf hfin t₀ ↔ G.IsFinalPhase hwf hfin t₁)) := by
  rw [isUniversallyMisereAdmissible_def]

/-- Every universally misère-admissible game digraph is misère-admissible. -/
theorem IsUniversallyMisereAdmissible.isMisereAdmissible {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {hfin : G.IsOutLocallyFinite}
    (hu : G.IsUniversallyMisereAdmissible hwf hfin) :
    G.IsMisereAdmissible hwf hfin := by
  intro s hs
  obtain ⟨t₀, t₁, ht₀, ht₁, hg₀, hg₁, heqv⟩ := hu.2.2 s hs
  by_cases hf : G.IsFinalPhase hwf hfin t₀
  · exact .inr ⟨t₁, ht₁, hg₁, heqv.mp hf⟩
  · exact .inl ⟨t₀, ht₀, hg₀, hf⟩

/-- If every non-sink position of Grundy value `0` admits an option of Grundy value `1`, then by
well-founded induction every position of Grundy value at most `1` lies in the final phase. -/
theorem isFinalPhase_of_forall_grundy_eq_zero {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite}
    (hstep : ∀ s : V, ¬ G.IsSink s → G.grundy hwf hfin s = 0 →
      ∃ t : V, G.Adj s t ∧ G.grundy hwf hfin t = 1)
    {s : V} (hs : G.grundy hwf hfin s ≤ 1) :
    G.IsFinalPhase hwf hfin s := by
  induction s using hwf.induction with
  | h s ih =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with hg0 | hg1
    · by_cases hsk : G.IsSink s
      · exact isFinalPhase_of_isSink hsk
      · obtain ⟨t, hst, hgt⟩ := hstep s hsk hg0
        exact (isFinalPhase_iff_of_grundy_eq_zero hg0).mpr
          (.inr ⟨t, hst, hgt, ih t hst (by omega)⟩)
    · refine (isFinalPhase_iff_of_grundy_eq_one hg1).mpr fun t hst hgt ↦ ?_
      exact ih t hst (by omega)

/-- Under the hypothesis that every non-sink `g = 0` position has a `g = 1` option, every
misère-admissible digraph is universally misère-admissible. -/
theorem IsMisereAdmissible.isUniversallyMisereAdmissible_of_forall_grundy_eq_zero {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {hfin : G.IsOutLocallyFinite}
    (hadm : G.IsMisereAdmissible hwf hfin)
    (hstep : ∀ s : V, ¬ G.IsSink s → G.grundy hwf hfin s = 0 →
      ∃ t : V, G.Adj s t ∧ G.grundy hwf hfin t = 1) :
    G.IsUniversallyMisereAdmissible hwf hfin := by
  have hall : ∀ s : V, G.grundy hwf hfin s ≤ 1 → G.IsFinalPhase hwf hfin s :=
    fun _ hs ↦ isFinalPhase_of_forall_grundy_eq_zero hstep hs
  refine ⟨?_, ?_, ?_⟩
  · intro s hgs hnf
    exact (hnf (hall s (by omega))).elim
  · intro s _ _ t _ hgt
    exact hall t (by omega)
  · intro s hgs
    obtain ⟨t₀, ht₀, hg₀⟩ := G.exists_adj_grundy_eq (s := s) (b := 0) (by omega)
    rcases hadm s hgs with ⟨t, _, hgt, hnf⟩ | ⟨t₁, ht₁, hg₁, hf₁⟩
    · exact (hnf (hall t (by omega))).elim
    · exact ⟨t₀, t₁, ht₀, ht₁, hg₀, hg₁, ⟨fun _ ↦ hf₁, fun _ ↦ hall t₀ (by omega)⟩⟩

end Admissibility

/-! ### 3. Misère P-positions of admissible games and disjunctive sum preservation -/

section MisereKernelAndCartSum
variable {V W : Type*}

/-- **Yamasaki's Misère Kernel Theorem.** In any misère-admissible game digraph `G`, a position is
a misère P-position if and only if either it has Grundy value `0` in the normal phase or Grundy
value `1` in the final phase. -/
theorem isMiserePPosition_iff_of_isMisereAdmissible {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {hfin : G.IsOutLocallyFinite}
    (hadm : G.IsMisereAdmissible hwf hfin) (s : V) :
    G.IsMiserePPosition hwf s ↔
      (G.grundy hwf hfin s = 0 ∧ ¬ G.IsFinalPhase hwf hfin s) ∨
        (G.grundy hwf hfin s = 1 ∧ G.IsFinalPhase hwf hfin s) := by
  let K : V → Prop := fun u ↦
    (G.grundy hwf hfin u = 0 ∧ ¬ G.IsFinalPhase hwf hfin u) ∨
      (G.grundy hwf hfin u = 1 ∧ G.IsFinalPhase hwf hfin u)
  refine isMiserePPosition_iff_of_kernel hwf (K := K) ?_ ?_ ?_ s
  · intro u hu hKu
    have hf : G.IsFinalPhase hwf hfin u := isFinalPhase_of_isSink hu
    have hg : G.grundy hwf hfin u = 0 := G.grundy_eq_zero_of_isSink hu
    rcases hKu with ⟨_, hnf⟩ | ⟨hg1, _⟩
    · exact hnf hf
    · omega
  · intro u v hKu huv hKv
    have hne : G.grundy hwf hfin v ≠ G.grundy hwf hfin u := G.grundy_ne_of_adj huv
    rcases hKu with ⟨hg0, hnf⟩ | ⟨hg1, hf⟩ <;> rcases hKv with ⟨hgv0, hvnf⟩ | ⟨hgv1, hvf⟩
    · exact hne (hgv0.trans hg0.symm)
    · exact hnf ((isFinalPhase_iff_of_grundy_eq_zero hg0).mpr (.inr ⟨v, huv, hgv1, hvf⟩))
    · exact hvnf ((isFinalPhase_iff_of_grundy_eq_one hg1).mp hf v huv hgv0)
    · exact hne (hgv1.trans hg1.symm)
  · intro u hns hnK
    by_cases hg0 : G.grundy hwf hfin u = 0
    · have hf : G.IsFinalPhase hwf hfin u := by
        by_contra hnf
        exact hnK (.inl ⟨hg0, hnf⟩)
      obtain ⟨v, huv, hgv1, hvf⟩ :=
        (isFinalPhase_iff_of_grundy_eq_zero_of_not_isSink hns hg0).mp hf
      exact ⟨v, huv, .inr ⟨hgv1, hvf⟩⟩
    · by_cases hg1 : G.grundy hwf hfin u = 1
      · have hnf : ¬ G.IsFinalPhase hwf hfin u := fun hf ↦ hnK (.inr ⟨hg1, hf⟩)
        rw [isFinalPhase_iff_of_grundy_eq_one hg1] at hnf
        push Not at hnf
        obtain ⟨v, huv, hgv0, hvnf⟩ := hnf
        exact ⟨v, huv, .inl ⟨hgv0, hvnf⟩⟩
      · rcases hadm u (by omega) with ⟨v, huv, hgv0, hvnf⟩ | ⟨v, huv, hgv1, hvf⟩
        · exact ⟨v, huv, .inl ⟨hgv0, hvnf⟩⟩
        · exact ⟨v, huv, .inr ⟨hgv1, hvf⟩⟩

private lemma nat_eq_of_xor_eq_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  have hc := congrArg (· ^^^ b) h
  simpa only [Nat.xor_xor_cancel_right, Nat.zero_xor] using hc

private lemma nat_eq_xor_one_of_xor_eq_one {a b : ℕ} (h : a ^^^ b = 1) : b = a ^^^ 1 := by
  have hc := congrArg (a ^^^ ·) h
  simpa only [Nat.xor_xor_cancel_left] using hc

private lemma nat_xor_one_ge_two {n : ℕ} (hn : 2 ≤ n) : 2 ≤ n ^^^ 1 := by
  have h1 : (1 : ℕ) < 2 ^ 1 := by decide
  by_contra hlt
  have hsmall : n ^^^ 1 < 2 ^ 1 := by omega
  have heq : (n ^^^ 1) ^^^ 1 = n := Nat.xor_xor_cancel_right n 1
  have hback := Nat.xor_lt_two_pow hsmall h1
  rw [heq] at hback
  omega

private lemma nat_xor_eq_one_pair {a b : ℕ} (hab : a ^^^ b = 1) (ha : 2 ≤ a) : 2 ≤ b := by
  rw [nat_eq_xor_one_of_xor_eq_one hab]
  exact nat_xor_one_ge_two ha

/-- In the disjunctive sum `G.cartSum H` of two universally misère-admissible game digraphs, a
pair `(a, b)` lies in the final phase if and only if both `a` and `b` lie in the final phase. -/
theorem isFinalPhase_cartSum_iff {G : Digraph V} {H : Digraph W}
    {hwfG : WellFounded (flip G.Adj)} {hfinG : G.IsOutLocallyFinite}
    {hwfH : WellFounded (flip H.Adj)} {hfinH : H.IsOutLocallyFinite}
    (huG : G.IsUniversallyMisereAdmissible hwfG hfinG)
    (huH : H.IsUniversallyMisereAdmissible hwfH hfinH) (p : V × W) :
    (G.cartSum H).IsFinalPhase (G.cartSum_wellFounded_flip hwfG hwfH)
        (hfinG.cartSum hfinH) p ↔
      G.IsFinalPhase hwfG hfinG p.1 ∧ H.IsFinalPhase hwfH hfinH p.2 := by
  let hwfGH := G.cartSum_wellFounded_flip hwfG hwfH
  let hfinGH := hfinG.cartSum hfinH
  have hgc : ∀ u v, (G.cartSum H).grundy hwfGH hfinGH (u, v) =
      G.grundy hwfG hfinG u ^^^ H.grundy hwfH hfinH v := fun u v ↦ G.grundy_cartSum u v
  induction p using hwfGH.induction with
  | h p ih =>
    rcases p with ⟨a, b⟩
    have hg : (G.cartSum H).grundy hwfGH hfinGH (a, b) =
        G.grundy hwfG hfinG a ^^^ H.grundy hwfH hfinH b :=
      hgc a b
    constructor
    · intro hfp
      have hle : G.grundy hwfG hfinG a ^^^ H.grundy hwfH hfinH b ≤ 1 := by
        rw [← hg]
        exact grundy_le_one_of_isFinalPhase hfp
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hxor0 | hxor1
      · have heq : G.grundy hwfG hfinG a = H.grundy hwfH hfinH b :=
          nat_eq_of_xor_eq_zero hxor0
        have hga1 : G.grundy hwfG hfinG a ≤ 1 := by
          by_contra hgt
          have hga2 : 2 ≤ G.grundy hwfG hfinG a := by omega
          have hns : ¬ (G.cartSum H).IsSink (a, b) := by
            obtain ⟨a', ha', _⟩ := G.exists_adj_grundy_eq (s := a) (b := 0) (by omega)
            exact fun hsk ↦ hsk (a', b) (cartSum_adj_iff.mpr (.inl ⟨ha', rfl⟩))
          obtain ⟨q, hq, _, hfq⟩ :=
            (isFinalPhase_iff_of_grundy_eq_zero_of_not_isSink hns (hg.trans hxor0)).mp hfp
          have hcomp := (ih q hq).mp hfq
          rcases cartSum_adj_iff.mp hq with ⟨_, hq2⟩ | ⟨hq1, _⟩
          · dsimp only at hq2
            rw [← hq2] at hcomp
            exact not_isFinalPhase_of_one_lt_grundy (by omega) hcomp.2
          · dsimp only at hq1
            rw [← hq1] at hcomp
            exact not_isFinalPhase_of_one_lt_grundy (by omega) hcomp.1
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hga1 with hg0 | hg1
        · have hgb0 : H.grundy hwfH hfinH b = 0 := by omega
          by_cases hsk : (G.cartSum H).IsSink (a, b)
          · constructor
            · refine isFinalPhase_of_isSink (isSink_iff.mpr fun a' ha' ↦ ?_)
              exact hsk (a', b) (cartSum_adj_iff.mpr (.inl ⟨ha', rfl⟩))
            · refine isFinalPhase_of_isSink (isSink_iff.mpr fun b' hb' ↦ ?_)
              exact hsk (a, b') (cartSum_adj_iff.mpr (.inr ⟨rfl, hb'⟩))
          · obtain ⟨q, hq, hgq1, hfq⟩ :=
              (isFinalPhase_iff_of_grundy_eq_zero_of_not_isSink hsk (hg.trans hxor0)).mp hfp
            have hcomp := (ih q hq).mp hfq
            have hgq : (G.cartSum H).grundy hwfGH hfinGH q =
                G.grundy hwfG hfinG q.1 ^^^ H.grundy hwfH hfinH q.2 :=
              hgc q.1 q.2
            rcases cartSum_adj_iff.mp hq with ⟨ha', hq2⟩ | ⟨hq1, hb'⟩
            · dsimp only at ha' hq2
              rw [← hq2] at hgq hcomp
              have hga' : G.grundy hwfG hfinG q.1 = 1 := by
                rw [hgb0, Nat.xor_zero] at hgq
                omega
              exact ⟨(isFinalPhase_iff_of_grundy_eq_zero hg0).mpr
                (.inr ⟨q.1, ha', hga', hcomp.1⟩), hcomp.2⟩
            · dsimp only at hq1 hb'
              rw [← hq1] at hgq hcomp
              have hgb' : H.grundy hwfH hfinH q.2 = 1 := by
                rw [hg0, Nat.zero_xor] at hgq
                omega
              exact ⟨hcomp.1, (isFinalPhase_iff_of_grundy_eq_zero hgb0).mpr
                (.inr ⟨q.2, hb', hgb', hcomp.2⟩)⟩
        · have hgb1' : H.grundy hwfH hfinH b = 1 := by omega
          have hns : ¬ (G.cartSum H).IsSink (a, b) := by
            obtain ⟨a', ha', _⟩ := G.exists_adj_grundy_eq (s := a) (b := 0) (by omega)
            exact fun hsk ↦ hsk (a', b) (cartSum_adj_iff.mpr (.inl ⟨ha', rfl⟩))
          obtain ⟨q, hq, hgq1, hfq⟩ :=
            (isFinalPhase_iff_of_grundy_eq_zero_of_not_isSink hns (hg.trans hxor0)).mp hfp
          have hcomp := (ih q hq).mp hfq
          have hgq : (G.cartSum H).grundy hwfGH hfinGH q =
              G.grundy hwfG hfinG q.1 ^^^ H.grundy hwfH hfinH q.2 :=
            hgc q.1 q.2
          rcases cartSum_adj_iff.mp hq with ⟨ha', hq2⟩ | ⟨hq1, hb'⟩
          · dsimp only at ha' hq2
            rw [← hq2] at hgq hcomp
            have hga' : G.grundy hwfG hfinG q.1 = 0 := by
              rw [hgb1'] at hgq
              have hx := nat_eq_xor_one_of_xor_eq_one
                (by rw [Nat.xor_comm, ← hgq, hgq1])
              rw [Nat.xor_self] at hx
              exact hx
            have hfa : G.IsFinalPhase hwfG hfinG a := by
              by_contra hnf
              exact (huG.1 a hg1 hnf q.1 ha' hga') hcomp.1
            exact ⟨hfa, hcomp.2⟩
          · dsimp only at hq1 hb'
            rw [← hq1] at hgq hcomp
            have hgb' : H.grundy hwfH hfinH q.2 = 0 := by
              rw [hg1] at hgq
              have hx := nat_eq_xor_one_of_xor_eq_one (by rw [← hgq, hgq1])
              rw [Nat.xor_self] at hx
              exact hx
            have hfb : H.IsFinalPhase hwfH hfinH b := by
              by_contra hnf
              exact (huH.1 b hgb1' hnf q.2 hb' hgb') hcomp.2
            exact ⟨hcomp.1, hfb⟩
      · have hall_le : G.grundy hwfG hfinG a ≤ 1 ∧ H.grundy hwfH hfinH b ≤ 1 := by
          by_contra hnot
          have ha2 : 2 ≤ G.grundy hwfG hfinG a := by
            by_cases ha1 : G.grundy hwfG hfinG a ≤ 1
            · have hb2 : 2 ≤ H.grundy hwfH hfinH b := by omega
              have ha2' := nat_xor_eq_one_pair (by rw [Nat.xor_comm]; exact hxor1) hb2
              omega
            · omega
          have hb2 : 2 ≤ H.grundy hwfH hfinH b := nat_xor_eq_one_pair hxor1 ha2
          have hne : G.grundy hwfG hfinG a ≠ H.grundy hwfH hfinH b := by
            intro heq
            rw [heq, Nat.xor_self] at hxor1
            omega
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · obtain ⟨b', hb', hgb'⟩ := H.exists_adj_grundy_eq hlt
            have hq : (G.cartSum H).Adj (a, b) (a, b') := cartSum_adj_iff.mpr (.inr ⟨rfl, hb'⟩)
            have hgq0 : (G.cartSum H).grundy hwfGH hfinGH (a, b') = 0 := by
              rw [hgc a b', hgb', Nat.xor_self]
            have hfq := (isFinalPhase_iff_of_grundy_eq_one (hg.trans hxor1)).mp hfp (a, b') hq hgq0
            exact not_isFinalPhase_of_one_lt_grundy (by dsimp only; omega)
              ((ih (a, b') hq).mp hfq).1
          · obtain ⟨a', ha', hga'⟩ := G.exists_adj_grundy_eq hgt
            have hq : (G.cartSum H).Adj (a, b) (a', b) := cartSum_adj_iff.mpr (.inl ⟨ha', rfl⟩)
            have hgq0 : (G.cartSum H).grundy hwfGH hfinGH (a', b) = 0 := by
              rw [hgc a' b, hga', Nat.xor_self]
            have hfq := (isFinalPhase_iff_of_grundy_eq_one (hg.trans hxor1)).mp hfp (a', b) hq hgq0
            exact not_isFinalPhase_of_one_lt_grundy (by dsimp only; omega)
              ((ih (a', b) hq).mp hfq).2
        have hxor_cases : (G.grundy hwfG hfinG a = 1 ∧ H.grundy hwfH hfinH b = 0) ∨
            (G.grundy hwfG hfinG a = 0 ∧ H.grundy hwfH hfinH b = 1) := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hall_le.1 with ha | ha <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hall_le.2 with hb | hb <;>
            simp_all
        rcases hxor_cases with ⟨ha1, hb0⟩ | ⟨ha0, hb1⟩
        · obtain ⟨a₀, ha₀, hga₀⟩ := G.exists_adj_grundy_eq (s := a) (b := 0) (by omega)
          have hq₀ : (G.cartSum H).Adj (a, b) (a₀, b) := cartSum_adj_iff.mpr (.inl ⟨ha₀, rfl⟩)
          have hgq₀ : (G.cartSum H).grundy hwfGH hfinGH (a₀, b) = 0 := by
            rw [hgc a₀ b, hga₀, hb0, Nat.xor_zero]
          have hfb : H.IsFinalPhase hwfH hfinH b := ((ih (a₀, b) hq₀).mp
            ((isFinalPhase_iff_of_grundy_eq_one (hg.trans hxor1)).mp hfp (a₀, b) hq₀ hgq₀)).2
          refine ⟨(isFinalPhase_iff_of_grundy_eq_one ha1).mpr fun a' ha' hga' ↦ ?_, hfb⟩
          have hq : (G.cartSum H).Adj (a, b) (a', b) := cartSum_adj_iff.mpr (.inl ⟨ha', rfl⟩)
          have hgq0 : (G.cartSum H).grundy hwfGH hfinGH (a', b) = 0 := by
            rw [hgc a' b, hga', hb0, Nat.xor_zero]
          exact ((ih (a', b) hq).mp
            ((isFinalPhase_iff_of_grundy_eq_one (hg.trans hxor1)).mp hfp (a', b) hq hgq0)).1
        · obtain ⟨b₀, hb₀, hgb₀⟩ := H.exists_adj_grundy_eq (s := b) (b := 0) (by omega)
          have hq₀ : (G.cartSum H).Adj (a, b) (a, b₀) := cartSum_adj_iff.mpr (.inr ⟨rfl, hb₀⟩)
          have hgq₀ : (G.cartSum H).grundy hwfGH hfinGH (a, b₀) = 0 := by
            rw [hgc a b₀, ha0, hgb₀, Nat.zero_xor]
          have hfa : G.IsFinalPhase hwfG hfinG a := ((ih (a, b₀) hq₀).mp
            ((isFinalPhase_iff_of_grundy_eq_one (hg.trans hxor1)).mp hfp (a, b₀) hq₀ hgq₀)).1
          refine ⟨hfa, (isFinalPhase_iff_of_grundy_eq_one hb1).mpr fun b' hb' hgb' ↦ ?_⟩
          have hq : (G.cartSum H).Adj (a, b) (a, b') := cartSum_adj_iff.mpr (.inr ⟨rfl, hb'⟩)
          have hgq0 : (G.cartSum H).grundy hwfGH hfinGH (a, b') = 0 := by
            rw [hgc a b', ha0, hgb', Nat.zero_xor]
          exact ((ih (a, b') hq).mp
            ((isFinalPhase_iff_of_grundy_eq_one (hg.trans hxor1)).mp hfp (a, b') hq hgq0)).2
    · rintro ⟨hfa, hfb⟩
      dsimp only at hfa hfb
      have hga1 : G.grundy hwfG hfinG a ≤ 1 := grundy_le_one_of_isFinalPhase hfa
      have hgb1 : H.grundy hwfH hfinH b ≤ 1 := grundy_le_one_of_isFinalPhase hfb
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hga1 with ha0 | ha1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hgb1 with hb0 | hb1
      · have hg0 : (G.cartSum H).grundy hwfGH hfinGH (a, b) = 0 := by
          rw [hg, ha0, hb0, Nat.xor_zero]
        rw [isFinalPhase_iff_of_grundy_eq_zero hg0]
        by_cases hska : G.IsSink a
        · by_cases hskb : H.IsSink b
          · refine .inl (isSink_iff.mpr fun q hq ↦ ?_)
            rcases cartSum_adj_iff.mp hq with ⟨ha', _⟩ | ⟨_, hb'⟩
            · exact hska q.1 ha'
            · exact hskb q.2 hb'
          · obtain ⟨b', hb', hgb', hfb'⟩ :=
              (isFinalPhase_iff_of_grundy_eq_zero_of_not_isSink hskb hb0).mp hfb
            have hq : (G.cartSum H).Adj (a, b) (a, b') := cartSum_adj_iff.mpr (.inr ⟨rfl, hb'⟩)
            have hgq1 : (G.cartSum H).grundy hwfGH hfinGH (a, b') = 1 := by
              rw [hgc a b', ha0, hgb', Nat.zero_xor]
            exact .inr ⟨(a, b'), hq, hgq1, (ih (a, b') hq).mpr ⟨hfa, hfb'⟩⟩
        · obtain ⟨a', ha', hga', hfa'⟩ :=
            (isFinalPhase_iff_of_grundy_eq_zero_of_not_isSink hska ha0).mp hfa
          have hq : (G.cartSum H).Adj (a, b) (a', b) := cartSum_adj_iff.mpr (.inl ⟨ha', rfl⟩)
          have hgq1 : (G.cartSum H).grundy hwfGH hfinGH (a', b) = 1 := by
            rw [hgc a' b, hga', hb0, Nat.xor_zero]
          exact .inr ⟨(a', b), hq, hgq1, (ih (a', b) hq).mpr ⟨hfa', hfb⟩⟩
      · have hg1 : (G.cartSum H).grundy hwfGH hfinGH (a, b) = 1 := by
          rw [hg, ha0, hb1, Nat.zero_xor]
        refine (isFinalPhase_iff_of_grundy_eq_one hg1).mpr fun q hq hgq0 ↦ ?_
        have hgq : (G.cartSum H).grundy hwfGH hfinGH q =
            G.grundy hwfG hfinG q.1 ^^^ H.grundy hwfH hfinH q.2 :=
          hgc q.1 q.2
        refine (ih q hq).mpr ?_
        rcases cartSum_adj_iff.mp hq with ⟨ha', hq2⟩ | ⟨hq1, hb'⟩
        · dsimp only at ha' hq2
          rw [← hq2] at hgq ⊢
          have hga' : G.grundy hwfG hfinG q.1 = 1 := by
            have heq := nat_eq_of_xor_eq_zero (by rw [← hgq, hgq0])
            omega
          exact ⟨huG.2.1 a ha0 hfa q.1 ha' hga', hfb⟩
        · dsimp only at hq1 hb'
          rw [← hq1] at hgq ⊢
          have hgb' : H.grundy hwfH hfinH q.2 = 0 := by
            have heq := nat_eq_of_xor_eq_zero (by rw [← hgq, hgq0])
            omega
          exact ⟨hfa, (isFinalPhase_iff_of_grundy_eq_one hb1).mp hfb q.2 hb' hgb'⟩
      · have hg1 : (G.cartSum H).grundy hwfGH hfinGH (a, b) = 1 := by
          rw [hg, ha1, hb0, Nat.xor_zero]
        refine (isFinalPhase_iff_of_grundy_eq_one hg1).mpr fun q hq hgq0 ↦ ?_
        have hgq : (G.cartSum H).grundy hwfGH hfinGH q =
            G.grundy hwfG hfinG q.1 ^^^ H.grundy hwfH hfinH q.2 :=
          hgc q.1 q.2
        refine (ih q hq).mpr ?_
        rcases cartSum_adj_iff.mp hq with ⟨ha', hq2⟩ | ⟨hq1, hb'⟩
        · dsimp only at ha' hq2
          rw [← hq2] at hgq ⊢
          have hga' : G.grundy hwfG hfinG q.1 = 0 := by
            have heq := nat_eq_of_xor_eq_zero (by rw [← hgq, hgq0])
            omega
          exact ⟨(isFinalPhase_iff_of_grundy_eq_one ha1).mp hfa q.1 ha' hga', hfb⟩
        · dsimp only at hq1 hb'
          rw [← hq1] at hgq ⊢
          have hgb' : H.grundy hwfH hfinH q.2 = 1 := by
            have heq := nat_eq_of_xor_eq_zero (by rw [← hgq, hgq0])
            omega
          exact ⟨hfa, huH.2.1 b hb0 hfb q.2 hb' hgb'⟩
      · have hg0 : (G.cartSum H).grundy hwfGH hfinGH (a, b) = 0 := by
          rw [hg, ha1, hb1, Nat.xor_self]
        rw [isFinalPhase_iff_of_grundy_eq_zero hg0]
        obtain ⟨a', ha', hga'⟩ := G.exists_adj_grundy_eq (s := a) (b := 0) (by omega)
        have hq : (G.cartSum H).Adj (a, b) (a', b) := cartSum_adj_iff.mpr (.inl ⟨ha', rfl⟩)
        have hgq1 : (G.cartSum H).grundy hwfGH hfinGH (a', b) = 1 := by
          rw [hgc a' b, hga', hb1, Nat.zero_xor]
        have hfa' : G.IsFinalPhase hwfG hfinG a' :=
          (isFinalPhase_iff_of_grundy_eq_one ha1).mp hfa a' ha' hga'
        exact .inr ⟨(a', b), hq, hgq1, (ih (a', b) hq).mpr ⟨hfa', hfb⟩⟩

/-- **Yamasaki's Disjunctive Sum Theorem.** The disjunctive sum `G.cartSum H` of two universally
misère-admissible game digraphs is again universally misère-admissible. -/
theorem IsUniversallyMisereAdmissible.cartSum {G : Digraph V} {H : Digraph W}
    {hwfG : WellFounded (flip G.Adj)} {hfinG : G.IsOutLocallyFinite}
    {hwfH : WellFounded (flip H.Adj)} {hfinH : H.IsOutLocallyFinite}
    (huG : G.IsUniversallyMisereAdmissible hwfG hfinG)
    (huH : H.IsUniversallyMisereAdmissible hwfH hfinH) :
    (G.cartSum H).IsUniversallyMisereAdmissible
      (G.cartSum_wellFounded_flip hwfG hwfH) (hfinG.cartSum hfinH) := by
  let hwfGH := G.cartSum_wellFounded_flip hwfG hwfH
  let hfinGH := hfinG.cartSum hfinH
  have hgc : ∀ u v, (G.cartSum H).grundy hwfGH hfinGH (u, v) =
      G.grundy hwfG hfinG u ^^^ H.grundy hwfH hfinH v := fun u v ↦ G.grundy_cartSum u v
  have hfin_iff := fun p ↦ isFinalPhase_cartSum_iff huG huH p
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ hg1 hnf ⟨a', b'⟩ hadj hgq0 hfq
    have hcomp := (hfin_iff (a', b')).mp hfq
    have hgq : G.grundy hwfG hfinG a' ^^^ H.grundy hwfH hfinH b' = 0 := by
      rw [← hgc a' b']
      exact hgq0
    have hgab : G.grundy hwfG hfinG a ^^^ H.grundy hwfH hfinH b = 1 := by
      rw [← hgc a b]
      exact hg1
    rcases cartSum_adj_iff.mp hadj with ⟨ha', hb_eq⟩ | ⟨ha_eq, hb'⟩
    · dsimp only at ha' hb_eq
      rw [← hb_eq] at hcomp hgq
      have hgb1 : H.grundy hwfH hfinH b ≤ 1 := grundy_le_one_of_isFinalPhase hcomp.2
      have hga'1 : G.grundy hwfG hfinG a' = H.grundy hwfH hfinH b :=
        nat_eq_of_xor_eq_zero hgq
      have hga1 : G.grundy hwfG hfinG a ≤ 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hgb1 with h0 | h1
        · rw [h0, Nat.xor_zero] at hgab; omega
        · rw [h1, Nat.xor_comm] at hgab
          have hx := nat_eq_xor_one_of_xor_eq_one hgab
          rw [hx]; decide
      have hnfa : ¬ G.IsFinalPhase hwfG hfinG a :=
        fun hfa ↦ hnf ((hfin_iff (a, b)).mpr ⟨hfa, hcomp.2⟩)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hga1 with ha0 | ha1
      · have hb1 : H.grundy hwfH hfinH b = 1 := by
          rw [ha0, Nat.zero_xor] at hgab; exact hgab
        have hga'1' : G.grundy hwfG hfinG a' = 1 := hga'1.trans hb1
        exact hnfa ((isFinalPhase_iff_of_grundy_eq_zero ha0).mpr (.inr ⟨a', ha', hga'1', hcomp.1⟩))
      · have hb0 : H.grundy hwfH hfinH b = 0 := by
          rw [ha1] at hgab
          have hx := nat_eq_xor_one_of_xor_eq_one hgab
          rw [Nat.xor_self] at hx
          exact hx
        have hga'0 : G.grundy hwfG hfinG a' = 0 := hga'1.trans hb0
        exact huG.1 a ha1 hnfa a' ha' hga'0 hcomp.1
    · dsimp only at ha_eq hb'
      rw [← ha_eq] at hcomp hgq
      have hga1 : G.grundy hwfG hfinG a ≤ 1 := grundy_le_one_of_isFinalPhase hcomp.1
      have hgb'1 : G.grundy hwfG hfinG a = H.grundy hwfH hfinH b' :=
        nat_eq_of_xor_eq_zero hgq
      have hgb1 : H.grundy hwfH hfinH b ≤ 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hga1 with h0 | h1
        · rw [h0, Nat.zero_xor] at hgab; omega
        · rw [h1] at hgab
          have hx := nat_eq_xor_one_of_xor_eq_one hgab
          rw [hx]; decide
      have hnfb : ¬ H.IsFinalPhase hwfH hfinH b :=
        fun hfb ↦ hnf ((hfin_iff (a, b)).mpr ⟨hcomp.1, hfb⟩)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hgb1 with hb0 | hb1
      · have ha1 : G.grundy hwfG hfinG a = 1 := by
          rw [hb0, Nat.xor_zero] at hgab; exact hgab
        have hgb'1' : H.grundy hwfH hfinH b' = 1 := hgb'1.symm.trans ha1
        exact hnfb ((isFinalPhase_iff_of_grundy_eq_zero hb0).mpr (.inr ⟨b', hb', hgb'1', hcomp.2⟩))
      · have ha0 : G.grundy hwfG hfinG a = 0 := by
          rw [hb1, Nat.xor_comm] at hgab
          have hx := nat_eq_xor_one_of_xor_eq_one hgab
          rw [Nat.xor_self] at hx
          exact hx
        have hgb'0 : H.grundy hwfH hfinH b' = 0 := hgb'1.symm.trans ha0
        exact huH.1 b hb1 hnfb b' hb' hgb'0 hcomp.2
  · rintro ⟨a, b⟩ hg0 hf ⟨a', b'⟩ hadj hgq1
    obtain ⟨hfa, hfb⟩ := (hfin_iff (a, b)).mp hf
    have hga1 : G.grundy hwfG hfinG a ≤ 1 := grundy_le_one_of_isFinalPhase hfa
    have hgb1 : H.grundy hwfH hfinH b ≤ 1 := grundy_le_one_of_isFinalPhase hfb
    have hgab : G.grundy hwfG hfinG a ^^^ H.grundy hwfH hfinH b = 0 := by
      rw [← hgc a b]
      exact hg0
    have heq : G.grundy hwfG hfinG a = H.grundy hwfH hfinH b := nat_eq_of_xor_eq_zero hgab
    have hgq : G.grundy hwfG hfinG a' ^^^ H.grundy hwfH hfinH b' = 1 := by
      rw [← hgc a' b']
      exact hgq1
    refine (hfin_iff (a', b')).mpr ?_
    rcases cartSum_adj_iff.mp hadj with ⟨ha', hb_eq⟩ | ⟨ha_eq, hb'⟩
    · dsimp only at ha' hb_eq
      rw [← hb_eq] at hgq ⊢
      refine ⟨?_, hfb⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hga1 with ha0 | ha1
      · have hb0 : H.grundy hwfH hfinH b = 0 := heq.symm.trans ha0
        have hga'1 : G.grundy hwfG hfinG a' = 1 := by
          rw [hb0, Nat.xor_zero] at hgq; exact hgq
        exact huG.2.1 a ha0 hfa a' ha' hga'1
      · have hb1 : H.grundy hwfH hfinH b = 1 := heq.symm.trans ha1
        have hga'0 : G.grundy hwfG hfinG a' = 0 := by
          rw [hb1, Nat.xor_comm] at hgq
          have hx := nat_eq_xor_one_of_xor_eq_one hgq
          rw [Nat.xor_self] at hx
          exact hx
        exact (isFinalPhase_iff_of_grundy_eq_one ha1).mp hfa a' ha' hga'0
    · dsimp only at ha_eq hb'
      rw [← ha_eq] at hgq ⊢
      refine ⟨hfa, ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hgb1 with hb0 | hb1
      · have ha0 : G.grundy hwfG hfinG a = 0 := heq.trans hb0
        have hgb'1 : H.grundy hwfH hfinH b' = 1 := by
          rw [ha0, Nat.zero_xor] at hgq; exact hgq
        exact huH.2.1 b hb0 hfb b' hb' hgb'1
      · have ha1 : G.grundy hwfG hfinG a = 1 := heq.trans hb1
        have hgb'0 : H.grundy hwfH hfinH b' = 0 := by
          rw [ha1] at hgq
          have hx := nat_eq_xor_one_of_xor_eq_one hgq
          rw [Nat.xor_self] at hx
          exact hx
        exact (isFinalPhase_iff_of_grundy_eq_one hb1).mp hfb b' hb' hgb'0
  · rintro ⟨a, b⟩ hgt_raw
    have hgt : 1 < G.grundy hwfG hfinG a ^^^ H.grundy hwfH hfinH b := by
      rw [← hgc a b]
      exact hgt_raw
    by_cases ha1 : G.grundy hwfG hfinG a ≤ 1
    · have hb1 : 1 < H.grundy hwfH hfinH b := by
        by_contra hble
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha1 with ha | ha <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : H.grundy hwfH hfinH b ≤ 1) with
            hb | hb <;>
          simp_all
      obtain ⟨b₀, b₁, hb₀, hb₁, hgb₀, hgb₁, heqv⟩ := huH.2.2 b hb1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha1 with ha0 | ha1'
      · refine ⟨(a, b₀), (a, b₁), cartSum_adj_iff.mpr (.inr ⟨rfl, hb₀⟩),
          cartSum_adj_iff.mpr (.inr ⟨rfl, hb₁⟩), ?_, ?_, ?_⟩
        · rw [hgc a b₀, ha0, hgb₀, Nat.zero_xor]
        · rw [hgc a b₁, ha0, hgb₁, Nat.zero_xor]
        · rw [hfin_iff (a, b₀), hfin_iff (a, b₁)]
          exact and_congr_right fun _ ↦ heqv
      · refine ⟨(a, b₁), (a, b₀), cartSum_adj_iff.mpr (.inr ⟨rfl, hb₁⟩),
          cartSum_adj_iff.mpr (.inr ⟨rfl, hb₀⟩), ?_, ?_, ?_⟩
        · rw [hgc a b₁, ha1', hgb₁, Nat.xor_self]
        · rw [hgc a b₀, ha1', hgb₀, Nat.xor_zero]
        · rw [hfin_iff (a, b₁), hfin_iff (a, b₀)]
          exact and_congr_right fun _ ↦ heqv.symm
    · by_cases hb1 : H.grundy hwfH hfinH b ≤ 1
      · have ha_gt : 1 < G.grundy hwfG hfinG a := by omega
        obtain ⟨a₀, a₁, ha₀, ha₁, hga₀, hga₁, heqv⟩ := huG.2.2 a ha_gt
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb1 with hb0 | hb1'
        · refine ⟨(a₀, b), (a₁, b), cartSum_adj_iff.mpr (.inl ⟨ha₀, rfl⟩),
            cartSum_adj_iff.mpr (.inl ⟨ha₁, rfl⟩), ?_, ?_, ?_⟩
          · rw [hgc a₀ b, hga₀, hb0, Nat.xor_zero]
          · rw [hgc a₁ b, hga₁, hb0, Nat.xor_zero]
          · rw [hfin_iff (a₀, b), hfin_iff (a₁, b)]
            exact and_congr_left fun _ ↦ heqv
        · refine ⟨(a₁, b), (a₀, b), cartSum_adj_iff.mpr (.inl ⟨ha₁, rfl⟩),
            cartSum_adj_iff.mpr (.inl ⟨ha₀, rfl⟩), ?_, ?_, ?_⟩
          · rw [hgc a₁ b, hga₁, hb1', Nat.xor_self]
          · rw [hgc a₀ b, hga₀, hb1', Nat.zero_xor]
          · rw [hfin_iff (a₁, b), hfin_iff (a₀, b)]
            exact and_congr_left fun _ ↦ heqv.symm
      · obtain ⟨q₀, hq₀, hgq₀⟩ :=
          (G.cartSum H).exists_adj_grundy_eq (s := (a, b)) (b := 0) (hwf := hwfGH)
            (hfin := hfinGH) (by omega)
        obtain ⟨q₁, hq₁, hgq₁⟩ :=
          (G.cartSum H).exists_adj_grundy_eq (s := (a, b)) (b := 1) (hwf := hwfGH)
            (hfin := hfinGH) hgt_raw
        have hnf0 : ¬ (G.cartSum H).IsFinalPhase hwfGH hfinGH q₀ := by
          rw [hfin_iff q₀]
          rintro ⟨hf0, hf1⟩
          rcases cartSum_adj_iff.mp hq₀ with ⟨_, hq₀2⟩ | ⟨hq₀1, _⟩
          · dsimp only at hq₀2
            rw [← hq₀2] at hf1
            exact not_isFinalPhase_of_one_lt_grundy (by omega) hf1
          · dsimp only at hq₀1
            rw [← hq₀1] at hf0
            exact not_isFinalPhase_of_one_lt_grundy (by omega) hf0
        have hnf1 : ¬ (G.cartSum H).IsFinalPhase hwfGH hfinGH q₁ := by
          rw [hfin_iff q₁]
          rintro ⟨hf0, hf1⟩
          rcases cartSum_adj_iff.mp hq₁ with ⟨_, hq₁2⟩ | ⟨hq₁1, _⟩
          · dsimp only at hq₁2
            rw [← hq₁2] at hf1
            exact not_isFinalPhase_of_one_lt_grundy (by omega) hf1
          · dsimp only at hq₁1
            rw [← hq₁1] at hf0
            exact not_isFinalPhase_of_one_lt_grundy (by omega) hf0
        exact ⟨q₀, q₁, hq₀, hq₁, hgq₀, hgq₁, iff_of_false hnf0 hnf1⟩

end MisereKernelAndCartSum

/-! ### 4. Nim-heap instance and finite separating witnesses -/

section Examples

/-- In single-heap Nim (`Digraph.nimHeap`), the final-phase positions are exactly `0` and `1`. -/
@[simp]
theorem isFinalPhase_nimHeap_iff {n : ℕ} :
    nimHeap.IsFinalPhase nimHeap_wellFounded_flip nimHeap_isOutLocallyFinite n ↔ n ≤ 1 := by
  constructor
  · intro hn
    have hle := grundy_le_one_of_isFinalPhase hn
    rwa [grundy_nimHeap] at hle
  · intro hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
    · refine isFinalPhase_of_isSink (isSink_iff.mpr fun m hm ↦ ?_)
      rw [nimHeap_adj_iff] at hm
      omega
    · refine (isFinalPhase_iff_of_grundy_eq_one (by rw [grundy_nimHeap])).mpr fun m hm _ ↦ ?_
      rw [nimHeap_adj_iff] at hm
      have hm0 : m = 0 := by omega
      subst hm0
      exact isFinalPhase_of_isSink (isSink_iff.mpr fun k hk ↦ by rw [nimHeap_adj_iff] at hk; omega)

/-- Single-heap Nim (`Digraph.nimHeap`) is universally misère-admissible. -/
theorem isUniversallyMisereAdmissible_nimHeap :
    nimHeap.IsUniversallyMisereAdmissible nimHeap_wellFounded_flip nimHeap_isOutLocallyFinite := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hgs hnf
    rw [grundy_nimHeap] at hgs
    subst hgs
    exact (hnf (isFinalPhase_nimHeap_iff.mpr (by omega))).elim
  · intro s hgs _ t _ hgt
    rw [grundy_nimHeap] at hgt
    exact isFinalPhase_nimHeap_iff.mpr (by omega)
  · intro s hgs
    rw [grundy_nimHeap] at hgs
    refine ⟨0, 1, nimHeap_adj_iff.mpr (by omega), nimHeap_adj_iff.mpr hgs,
      by rw [grundy_nimHeap], by rw [grundy_nimHeap], ?_⟩
    simp

/-- Single-heap Nim (`Digraph.nimHeap`) is misère-admissible. -/
theorem isMisereAdmissible_nimHeap :
    nimHeap.IsMisereAdmissible nimHeap_wellFounded_flip nimHeap_isOutLocallyFinite :=
  isUniversallyMisereAdmissible_nimHeap.isMisereAdmissible

private def finFiveAdj (i j : Fin 5) : Prop :=
  (i = 1 ∧ j = 0) ∨ (i = 2 ∧ (j = 0 ∨ j = 1)) ∨ (i = 3 ∧ j = 2) ∨ (i = 4 ∧ (j = 1 ∨ j = 3))

private def finFiveDigraph : Digraph (Fin 5) := ⟨finFiveAdj⟩

private lemma finFive_wellFounded_flip : WellFounded (flip finFiveDigraph.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun i : Fin 5 ↦ i.val) fun {i j} hij ↦ by
    change finFiveAdj i j at hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

private lemma finFive_isOutLocallyFinite : finFiveDigraph.IsOutLocallyFinite :=
  fun _ ↦ Set.toFinite _

/-- There exists a finite acyclic game digraph on `Fin 5` that is misère-admissible but not
universally misère-admissible (separating `IsMisereAdmissible` from
`IsUniversallyMisereAdmissible`). -/
theorem exists_fin_five_isMisereAdmissible_not_universal :
    ∃ (G : Digraph (Fin 5)) (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite),
      G.IsMisereAdmissible hwf hfin ∧ ¬ G.IsUniversallyMisereAdmissible hwf hfin := by
  refine ⟨finFiveDigraph, finFive_wellFounded_flip, finFive_isOutLocallyFinite, ?_, ?_⟩
  · have hg0 : finFiveDigraph.grundy finFive_wellFounded_flip finFive_isOutLocallyFinite 0 = 0 :=
      finFiveDigraph.grundy_eq_zero_of_isSink <| isSink_iff.mpr fun j hj ↦ by
        rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
    have hg1 : finFiveDigraph.grundy finFive_wellFounded_flip finFive_isOutLocallyFinite 1 = 1 := by
      refine finFiveDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hj with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · simp [hg0]
        all_goals contradiction
      · have : b = 0 := by omega
        subst this
        exact ⟨0, Or.inl ⟨rfl, rfl⟩, hg0⟩
    have hg2 : finFiveDigraph.grundy finFive_wellFounded_flip finFive_isOutLocallyFinite 2 = 2 := by
      refine finFiveDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hj with ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · contradiction
        · simp [hg0]
        · simp [hg1]
        all_goals contradiction
      · interval_cases b
        · exact ⟨0, Or.inr (.inl ⟨rfl, .inl rfl⟩), hg0⟩
        · exact ⟨1, Or.inr (.inl ⟨rfl, .inr rfl⟩), hg1⟩
    have hg3 : finFiveDigraph.grundy finFive_wellFounded_flip finFive_isOutLocallyFinite 3 = 0 := by
      refine finFiveDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · contradiction
        · contradiction
        · simp [hg2]
        · contradiction
      · omega
    have hg4 : finFiveDigraph.grundy finFive_wellFounded_flip finFive_isOutLocallyFinite 4 = 2 := by
      refine finFiveDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩
        · contradiction
        · contradiction
        · contradiction
        · simp [hg1]
        · simp [hg3]
      · interval_cases b
        · exact ⟨3, Or.inr (.inr (.inr ⟨rfl, .inr rfl⟩)), hg3⟩
        · exact ⟨1, Or.inr (.inr (.inr ⟨rfl, .inl rfl⟩)), hg1⟩
    have hf0 : finFiveDigraph.IsFinalPhase finFive_wellFounded_flip finFive_isOutLocallyFinite 0 :=
      isFinalPhase_of_isSink <| isSink_iff.mpr fun j hj ↦ by
        rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
    have hf1 :
        finFiveDigraph.IsFinalPhase finFive_wellFounded_flip finFive_isOutLocallyFinite 1 := by
      refine (isFinalPhase_iff_of_grundy_eq_one hg1).mpr fun j hj _ ↦ ?_
      rcases hj with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hf0
      all_goals contradiction
    intro s hgs
    fin_cases s
    · rw [show (fun i : Fin 5 ↦ i) ⟨0, by decide⟩ = 0 from rfl, hg0] at hgs; omega
    · rw [show (fun i : Fin 5 ↦ i) ⟨1, by decide⟩ = 1 from rfl, hg1] at hgs; omega
    · exact .inr ⟨1, Or.inr (.inl ⟨rfl, .inr rfl⟩), hg1, hf1⟩
    · rw [show (fun i : Fin 5 ↦ i) ⟨3, by decide⟩ = 3 from rfl, hg3] at hgs; omega
    · exact .inr ⟨1, Or.inr (.inr (.inr ⟨rfl, .inl rfl⟩)), hg1, hf1⟩
  · have hg0 : finFiveDigraph.grundy finFive_wellFounded_flip finFive_isOutLocallyFinite 0 = 0 :=
      finFiveDigraph.grundy_eq_zero_of_isSink <| isSink_iff.mpr fun j hj ↦ by
        rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
    have hg1 : finFiveDigraph.grundy finFive_wellFounded_flip finFive_isOutLocallyFinite 1 = 1 := by
      refine finFiveDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hj with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · simp [hg0]
        all_goals contradiction
      · have : b = 0 := by omega
        subst this
        exact ⟨0, Or.inl ⟨rfl, rfl⟩, hg0⟩
    have hg2 : finFiveDigraph.grundy finFive_wellFounded_flip finFive_isOutLocallyFinite 2 = 2 := by
      refine finFiveDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hj with ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · contradiction
        · simp [hg0]
        · simp [hg1]
        all_goals contradiction
      · interval_cases b
        · exact ⟨0, Or.inr (.inl ⟨rfl, .inl rfl⟩), hg0⟩
        · exact ⟨1, Or.inr (.inl ⟨rfl, .inr rfl⟩), hg1⟩
    have hg3 : finFiveDigraph.grundy finFive_wellFounded_flip finFive_isOutLocallyFinite 3 = 0 := by
      refine finFiveDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · contradiction
        · contradiction
        · simp [hg2]
        · contradiction
      · omega
    have hg4 : finFiveDigraph.grundy finFive_wellFounded_flip finFive_isOutLocallyFinite 4 = 2 := by
      refine finFiveDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩
        · contradiction
        · contradiction
        · contradiction
        · simp [hg1]
        · simp [hg3]
      · interval_cases b
        · exact ⟨3, Or.inr (.inr (.inr ⟨rfl, .inr rfl⟩)), hg3⟩
        · exact ⟨1, Or.inr (.inr (.inr ⟨rfl, .inl rfl⟩)), hg1⟩
    have hf0 : finFiveDigraph.IsFinalPhase finFive_wellFounded_flip finFive_isOutLocallyFinite 0 :=
      isFinalPhase_of_isSink <| isSink_iff.mpr fun j hj ↦ by
        rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
    have hf1 :
        finFiveDigraph.IsFinalPhase finFive_wellFounded_flip finFive_isOutLocallyFinite 1 := by
      refine (isFinalPhase_iff_of_grundy_eq_one hg1).mpr fun j hj _ ↦ ?_
      rcases hj with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hf0
      all_goals contradiction
    have hnf3 :
        ¬ finFiveDigraph.IsFinalPhase finFive_wellFounded_flip finFive_isOutLocallyFinite 3 := by
      rw [isFinalPhase_iff_of_grundy_eq_zero hg3]
      rintro (hsk | ⟨j, hj, hgj, _⟩)
      · exact hsk 2 (Or.inr (.inr (.inl ⟨rfl, rfl⟩)))
      · rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · contradiction
        · contradiction
        · omega
        · contradiction
    intro hu
    obtain ⟨t₀, t₁, ht₀, ht₁, hgt₀, hgt₁, heqv⟩ := hu.2.2 4 (by omega)
    have ht₀_eq : t₀ = 3 := by
      rcases ht₀ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩ <;> simp_all
    have ht₁_eq : t₁ = 1 := by
      rcases ht₁ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩ <;> simp_all
    subst ht₀_eq ht₁_eq
    exact hnf3 (heqv.mpr hf1)

private def finSixAdj (i j : Fin 6) : Prop :=
  (i = 1 ∧ j = 0) ∨ (i = 2 ∧ (j = 0 ∨ j = 1)) ∨ (i = 3 ∧ j = 2) ∨
    (i = 4 ∧ j = 3) ∨ (i = 5 ∧ (j = 0 ∨ j = 4))

private def finSixDigraph : Digraph (Fin 6) := ⟨finSixAdj⟩

private lemma finSix_wellFounded_flip : WellFounded (flip finSixDigraph.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun i : Fin 6 ↦ i.val) fun {i j} hij ↦ by
    change finSixAdj i j at hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      decide

private lemma finSix_isOutLocallyFinite : finSixDigraph.IsOutLocallyFinite :=
  fun _ ↦ Set.toFinite _

/-- There exists a finite acyclic game digraph on `Fin 6` that is not misère-admissible. -/
theorem exists_fin_six_not_isMisereAdmissible :
    ∃ (G : Digraph (Fin 6)) (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite),
      ¬ G.IsMisereAdmissible hwf hfin := by
  refine ⟨finSixDigraph, finSix_wellFounded_flip, finSix_isOutLocallyFinite, fun hadm ↦ ?_⟩
  have hg0 : finSixDigraph.grundy finSix_wellFounded_flip finSix_isOutLocallyFinite 0 = 0 :=
    finSixDigraph.grundy_eq_zero_of_isSink <| isSink_iff.mpr fun j hj ↦ by
      rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
  have hg1 : finSixDigraph.grundy finSix_wellFounded_flip finSix_isOutLocallyFinite 1 = 1 := by
    refine finSixDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
    · rcases hj with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · simp [hg0]
      all_goals contradiction
    · have : b = 0 := by omega
      subst this
      exact ⟨0, Or.inl ⟨rfl, rfl⟩, hg0⟩
  have hg2 : finSixDigraph.grundy finSix_wellFounded_flip finSix_isOutLocallyFinite 2 = 2 := by
    refine finSixDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
    · rcases hj with ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · contradiction
      · simp [hg0]
      · simp [hg1]
      all_goals contradiction
    · interval_cases b
      · exact ⟨0, Or.inr (.inl ⟨rfl, .inl rfl⟩), hg0⟩
      · exact ⟨1, Or.inr (.inl ⟨rfl, .inr rfl⟩), hg1⟩
  have hg3 : finSixDigraph.grundy finSix_wellFounded_flip finSix_isOutLocallyFinite 3 = 0 := by
    refine finSixDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
    · rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · contradiction
      · contradiction
      · simp [hg2]
      all_goals contradiction
    · omega
  have hg4 : finSixDigraph.grundy finSix_wellFounded_flip finSix_isOutLocallyFinite 4 = 1 := by
    refine finSixDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
    · rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
      · contradiction
      · contradiction
      · contradiction
      · simp [hg3]
      · contradiction
    · have : b = 0 := by omega
      subst this
      exact ⟨3, Or.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))), hg3⟩
  have hg5 : finSixDigraph.grundy finSix_wellFounded_flip finSix_isOutLocallyFinite 5 = 2 := by
    refine finSixDigraph.grundy_eq_iff.mpr ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩
    · rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩
      · contradiction
      · contradiction
      · contradiction
      · contradiction
      · simp [hg0]
      · simp [hg4]
    · interval_cases b
      · exact ⟨0, Or.inr (.inr (.inr (.inr ⟨rfl, .inl rfl⟩))), hg0⟩
      · exact ⟨4, Or.inr (.inr (.inr (.inr ⟨rfl, .inr rfl⟩))), hg4⟩
  have hf0 : finSixDigraph.IsFinalPhase finSix_wellFounded_flip finSix_isOutLocallyFinite 0 :=
    isFinalPhase_of_isSink <| isSink_iff.mpr fun j hj ↦ by
      rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
  have hnf3 :
      ¬ finSixDigraph.IsFinalPhase finSix_wellFounded_flip finSix_isOutLocallyFinite 3 := by
    rw [isFinalPhase_iff_of_grundy_eq_zero hg3]
    rintro (hsk | ⟨j, hj, hgj, _⟩)
    · exact hsk 2 (Or.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · contradiction
      · contradiction
      · omega
      all_goals contradiction
  have hnf4 :
      ¬ finSixDigraph.IsFinalPhase finSix_wellFounded_flip finSix_isOutLocallyFinite 4 := by
    rw [isFinalPhase_iff_of_grundy_eq_one hg4]
    intro hf
    exact hnf3 (hf 3 (Or.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))) hg3)
  rcases hadm 5 (by omega) with ⟨t, ht, hgt, htnf⟩ | ⟨t, ht, hgt, htf⟩
  · have ht0 : t = 0 := by
      rcases ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩ <;> simp_all
    subst ht0
    exact htnf hf0
  · have ht4 : t = 4 := by
      rcases ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩ <;> simp_all
    subst ht4
    exact hnf4 htf

end Examples

end Digraph
