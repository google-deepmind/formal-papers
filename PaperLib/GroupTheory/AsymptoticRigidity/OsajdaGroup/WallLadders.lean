module

public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.LadderWalk

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ladder Geodesic Decomposition and Haagerup Property for `Group.OsajdaGroup`

Proves the ladder geodesic decomposition theorem `Group.osajda_ladderGeodesicHyp` by strong
induction on the number of interior faces of a van Kampen `ThetaDiagram` bounding a freely
reduced `LadderWalk` against a Cayley geodesic `p`.

1. `exists_cyclic_reduction_window`: strips maximal common prefix/suffix (and symmetric outer
   cancellation when `p` reduces to `[]`) to obtain a cyclically reduced boundary word
   `W_sub ++ invWord p_sub` while preserving conjugacy under arbitrary replacements of `W_sub`.
2. `ladder_subinterval_small_or_match`: shows any exterior pure arc subinterval along `W_sub`
   either has length at most `2 / 48` of the face perimeter or forces a deck-matched face via
   `osajdaPresentation.smallCanc` (using the segment lower bound `22 * (k + 2)` to rule out
   spanning 3+ segments without a match).
3. `ladder_geodesic_aux` and `osajda_ladderGeodesicHyp`: applies Greendlinger's theorem
   (`greendlinger_exterior_arcs`), rules out the no-match case (`4 * E + 24 + I ≤ 44 < 48`),
   splices the matched face into the `LadderWalk` via `ladderWalk_splice_edge`, deletes the
   exterior edge from the diagram via `deleteExteriorFaceEdge`, freely reduces via
   `ladderWalk_reduce`, and closes the induction.
4. `osajdaGroup_hasHaagerupProperty`: combines `osajda_relatorInjectiveHyp`,
   `osajda_relatorConvexHyp`, and `osajda_ladderGeodesicHyp` with
   `osajdaGroup_hasHaagerupProperty_of_hyp`.

## Main declarations

* `Group.osajda_ladderGeodesicHyp`: minimal cut-ladder geodesic decomposition.
* `Group.osajdaGroup_hasHaagerupProperty`: unconditional Haagerup property for `OsajdaGroup`.
-/

@[expose] public section

namespace Group

section CyclicReductionWindow

private lemma isReducedWord_subword {S : Type*} {w : List (S × Bool)} (hw : IsReducedWord w)
    (a m : ℕ) : IsReducedWord ((w.drop a).take m) := by
  rw [isReducedWord_def] at hw ⊢
  intro i hi
  simp only [List.getElem_take, List.getElem_drop]
  have hi' : a + i + 1 < w.length := by simp at hi; omega
  simpa [add_assoc] using hw (a + i) hi'

private lemma isReducedWord_invWord {S : Type*} {w : List (S × Bool)} (hw : IsReducedWord w) :
    IsReducedWord (invWord w) := by
  rw [isReducedWord_def] at hw ⊢
  intro i hi
  have hi' : i + 1 < w.length := by simpa using hi
  simp only [invWord_def, List.getElem_reverse, List.getElem_map, List.length_map,
    flipLetter_flipLetter]
  intro heq
  have hstep := hw (w.length - 2 - i) (by omega)
  have hget1 : w[w.length - 2 - i + 1]'(by omega) = w[w.length - 1 - i]'(by omega) := by
    congr 1; omega
  have hget2 : w[w.length - 1 - (i + 1)]'(by omega) = w[w.length - 2 - i]'(by omega) := by
    congr 1; omega
  rw [hget1] at hstep
  rw [hget2] at heq
  exact hstep heq.symm

/-- Peel maximal symmetric outer cancellation `w = t ++ w' ++ invWord t` from a freely reduced
word `w` to obtain a cyclically reduced contiguous subword `w' = (w.drop d).take len`. -/
private lemma exists_outer_cyclic_reduce {S : Type*} :
    ∀ (n : ℕ) (w : List (S × Bool)), w.length = n → IsReducedWord w → w ≠ [] →
      ∃ (d len : ℕ), d + len ≤ w.length ∧ 1 ≤ len ∧
        IsCyclicallyReducedWord ((w.drop d).take len) ∧
        ∀ X : List (S × Bool),
          evalWord (w.take d ++ X ++ w.drop (d + len)) =
            evalWord (w.take d) * evalWord X * (evalWord (w.take d))⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hred hne
    have hpos : 0 < w.length := List.length_pos_iff.mpr hne
    by_cases hcr : IsCyclicallyReducedWord w
    · refine ⟨0, w.length, by omega, hpos, by simpa using hcr, fun X ↦ ?_⟩
      simp
    · have hfl : w[0]'hpos = flipLetter (w[w.length - 1]'(by omega)) := by
        by_contra hne_l; exact hcr ⟨hred, fun _ ↦ hne_l⟩
      have hge2 : 2 ≤ w.length := by
        by_contra hlt
        have h1 : w.length = 1 := by omega
        have := hfl; simp only [h1, Nat.sub_self] at this
        exact flipLetter_ne _ this.symm
      have hge3 : 3 ≤ w.length := by
        by_contra hlt
        have h2 : w.length = 2 := by omega
        have hstep := hred 0 (by omega)
        have h1 : w[1]'(by omega) = flipLetter (w[0]'hpos) := by
          have := congrArg flipLetter hfl; simp only [h2, flipLetter_flipLetter] at this
          exact this.symm
        exact hstep h1
      let w' := (w.drop 1).take (w.length - 2)
      have hw'_len : w'.length = w.length - 2 := by simp [w']; omega
      have hw'_ne : w' ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hw'_red : IsReducedWord w' := isReducedWord_subword hred 1 (w.length - 2)
      obtain ⟨d', len', hd', hlen', hcr', hconj'⟩ :=
        ih w'.length (by omega) w' rfl hw'_red hw'_ne
      have hsub_eq : (w'.drop d').take len' = (w.drop (1 + d')).take len' := by
        refine List.ext_getElem (by simp [w']; omega) fun i hi _ ↦ ?_
        simp only [w', List.getElem_take, List.getElem_drop]; congr 1; omega
      refine ⟨1 + d', len', by omega, hlen', hsub_eq ▸ hcr', fun X ↦ ?_⟩
      have htk : w.take (1 + d') = [w[0]'hpos] ++ w'.take d' := by
        refine List.ext_getElem (by simp [w']; omega) fun i hi _ ↦ ?_
        rcases i with _ | i
        · simp
        · simp [w']
      have hdr : w.drop (1 + d' + len') = w'.drop (d' + len') ++ [w[w.length - 1]'(by omega)] := by
        refine List.ext_getElem (by simp [w']; omega) fun i hi _ ↦ ?_
        by_cases hi1 : i < w'.length - (d' + len')
        · simp only [List.getElem_drop,
            List.getElem_append_left (show i < (w'.drop (d' + len')).length by simp; omega),
            w', List.getElem_take]
          congr 1; omega
        · have hi2 : i = w'.length - (d' + len') := by simp at hi; omega
          simp only [List.getElem_drop,
            List.getElem_append_right (show (w'.drop (d' + len')).length ≤ i by simp; omega),
            List.getElem_singleton]
          congr 1; omega
      rw [htk, hdr]
      have hinv_ab : evalLetter (w[w.length - 1]'(by omega)) = (evalLetter (w[0]'hpos))⁻¹ := by
        rw [hfl, evalLetter_flipLetter, inv_inv]
      have h1 := hconj' X
      simp only [evalWord_append, evalWord_singleton, hinv_ab] at h1 ⊢
      have h2 : evalWord (w'.take d') * evalWord X * evalWord (w'.drop (d' + len')) =
          evalWord (w'.take d') * evalWord X * (evalWord (w'.take d'))⁻¹ := by
        simpa [evalWord_append] using h1
      calc evalLetter (w[0]'hpos) * evalWord (w'.take d') * evalWord X *
            (evalWord (w'.drop (d' + len')) * (evalLetter (w[0]'hpos))⁻¹)
          = evalLetter (w[0]'hpos) *
              (evalWord (w'.take d') * evalWord X * evalWord (w'.drop (d' + len'))) *
              (evalLetter (w[0]'hpos))⁻¹ := by group
        _ = evalLetter (w[0]'hpos) *
              (evalWord (w'.take d') * evalWord X * (evalWord (w'.take d'))⁻¹) *
              (evalLetter (w[0]'hpos))⁻¹ := by rw [h2]
        _ = evalLetter (w[0]'hpos) * evalWord (w'.take d') * evalWord X *
              (evalLetter (w[0]'hpos) * evalWord (w'.take d'))⁻¹ := by group

/-- Given freely reduced `W` and geodesic `p` with `evalGroup W = evalGroup p` and
`evalWord (W ++ invWord p) ≠ 1`, produces contiguous subwords `W_sub = (W.drop aW).take lenW`
(`1 ≤ lenW`) and `p_sub = (p.drop aP).take lenP` such that `W_sub ++ invWord p_sub` is cyclically
reduced and any replacement `X` for `W_sub` preserves conjugacy with `X ++ invWord p_sub`. -/
private lemma exists_cyclic_reduction_window {W p : List (OsajdaAlpha × Bool)}
    (hW_red : IsReducedWord W) (hp_geo : osajdaPresentation.IsGeodesicWord p)
    (heval : osajdaPresentation.evalGroup W = osajdaPresentation.evalGroup p)
    (hne1 : evalWord (W ++ invWord p) ≠ 1) :
    ∃ (aW lenW aP lenP : ℕ) (h : FreeGroup OsajdaAlpha),
      aW + lenW ≤ W.length ∧ 1 ≤ lenW ∧ aP + lenP ≤ p.length ∧
      IsCyclicallyReducedWord ((W.drop aW).take lenW ++ invWord ((p.drop aP).take lenP)) ∧
      ∀ X : List (OsajdaAlpha × Bool),
        evalWord ((W.take aW ++ X ++ W.drop (aW + lenW)) ++ invWord p) =
          h * evalWord (X ++ invWord ((p.drop aP).take lenP)) * h⁻¹ := by
  classical
  obtain ⟨pref, hpref_le, hpref_eq, hpref_max⟩ :
      ∃ pref : ℕ, pref ≤ min W.length p.length ∧ W.take pref = p.take pref ∧
        ∀ (hW : pref < W.length) (hp : pref < p.length), W[pref]'hW ≠ p[pref]'hp := by
    let S_pre := (Finset.range (min W.length p.length + 1)).filter fun k ↦ W.take k = p.take k
    have hSpre_ne : S_pre.Nonempty := ⟨0, by simp [S_pre]⟩
    let pref := S_pre.max' hSpre_ne
    have hpref_mem := Finset.mem_filter.mp (S_pre.max'_mem hSpre_ne)
    have hpref_le : pref ≤ min W.length p.length :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hpref_mem.1)
    have hpref_eq : W.take pref = p.take pref := hpref_mem.2
    have hpref_max : ∀ (hW : pref < W.length) (hp : pref < p.length),
        W[pref]'hW ≠ p[pref]'hp := by
      intro hW hp heq
      have hmem : pref + 1 ∈ S_pre := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
        by_cases hi1 : i < pref
        · have hget : (W.take pref)[i]'(by simp; omega) = (p.take pref)[i]'(by simp; omega) := by
            simp [hpref_eq]
          simpa [List.getElem_take] using hget
        · have hi2 : i = pref := by simp at hi; omega
          subst hi2; simpa [List.getElem_take] using heq
      have hle := S_pre.le_max' (pref + 1) hmem; omega
    exact ⟨pref, hpref_le, hpref_eq, hpref_max⟩
  let W₁ := W.drop pref
  let p₁ := p.drop pref
  obtain ⟨suff, hsuf_le, hsuf_eq, hsuf_max⟩ :
      ∃ suff : ℕ, suff ≤ min W₁.length p₁.length ∧
        W₁.drop (W₁.length - suff) = p₁.drop (p₁.length - suff) ∧
        ∀ (hW : 0 < W₁.length - suff) (hp : 0 < p₁.length - suff),
          W₁[W₁.length - suff - 1]'(by omega) ≠ p₁[p₁.length - suff - 1]'(by omega) := by
    let S_suf := (Finset.range (min W₁.length p₁.length + 1)).filter fun k ↦
      W₁.drop (W₁.length - k) = p₁.drop (p₁.length - k)
    have hSsuf_ne : S_suf.Nonempty := ⟨0, by simp [S_suf]⟩
    let suff := S_suf.max' hSsuf_ne
    have hsuf_mem := Finset.mem_filter.mp (S_suf.max'_mem hSsuf_ne)
    have hsuf_le : suff ≤ min W₁.length p₁.length :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hsuf_mem.1)
    have hsuf_eq : W₁.drop (W₁.length - suff) = p₁.drop (p₁.length - suff) := hsuf_mem.2
    have hsuf_max : ∀ (hW : 0 < W₁.length - suff) (hp : 0 < p₁.length - suff),
        W₁[W₁.length - suff - 1]'(by omega) ≠ p₁[p₁.length - suff - 1]'(by omega) := by
      intro hW hp heq
      have hmem : suff + 1 ∈ S_suf := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
        rcases i with _ | i
        · simp only [List.getElem_drop, add_zero]
          simpa [show W₁.length - (suff + 1) = W₁.length - suff - 1 by omega,
            show p₁.length - (suff + 1) = p₁.length - suff - 1 by omega] using heq
        · have hi' : i < suff := by simp at hi; omega
          have hget : (W₁.drop (W₁.length - suff))[i]'(by simp; omega) =
              (p₁.drop (p₁.length - suff))[i]'(by simp; omega) := by simp [hsuf_eq]
          simp only [List.getElem_drop] at hget ⊢
          simpa [show W₁.length - (suff + 1) + (i + 1) = W₁.length - suff + i by omega,
            show p₁.length - (suff + 1) + (i + 1) = p₁.length - suff + i by omega] using hget
      have hle := S_suf.le_max' (suff + 1) hmem; omega
    exact ⟨suff, hsuf_le, hsuf_eq, hsuf_max⟩
  let lenW₁ := W₁.length - suff
  let lenP₁ := p₁.length - suff
  have hW_len : W₁.length = W.length - pref := List.length_drop
  have hp_len : p₁.length = p.length - pref := List.length_drop
  let Wsub := (W.drop pref).take lenW₁
  let Psub := (p.drop pref).take lenP₁
  have hW_drop : W.drop (pref + lenW₁) = p.drop (pref + lenP₁) := by
    rw [← List.drop_drop, ← List.drop_drop]; exact hsuf_eq
  have hp_split : p = p.take pref ++ Psub ++ p.drop (pref + lenP₁) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hW_split : W = W.take pref ++ Wsub ++ W.drop (pref + lenW₁) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hconj_base : ∀ X : List (OsajdaAlpha × Bool),
      evalWord ((W.take pref ++ X ++ W.drop (pref + lenW₁)) ++ invWord p) =
        evalWord (W.take pref) * evalWord (X ++ invWord Psub) * (evalWord (W.take pref))⁻¹ := by
    intro X
    conv_lhs => rw [hp_split, ← hpref_eq, ← hW_drop]
    simp only [evalWord_append, evalWord_invWord, mul_inv_rev]
    group
  have hlenW₁_pos : 1 ≤ lenW₁ := by
    by_contra h0
    have hW0 : Wsub = [] := List.eq_nil_of_length_eq_zero (by simp [Wsub]; omega)
    have hP1 : osajdaPresentation.evalGroup Psub = 1 := by
      have h1 := heval
      rw [hW_split, hp_split, hW0, ← hpref_eq, ← hW_drop] at h1
      simp only [osajdaPresentation.evalGroup_append, osajdaPresentation.evalGroup_nil,
        mul_one] at h1
      have h2 := mul_right_cancel h1
      exact (mul_left_cancel (by rw [mul_one]; exact h2)).symm
    have hP0 : Psub.length = 0 := by
      have hle : Psub.length ≤ ([] : List (OsajdaAlpha × Bool)).length :=
        (hp_geo.subword pref lenP₁) [] (by simpa using hP1.symm)
      exact Nat.eq_zero_of_le_zero hle
    have hPnil : Psub = [] := List.eq_nil_of_length_eq_zero hP0
    have hWp : W = p := by rw [hW_split, hp_split, hW0, hPnil, hpref_eq, hW_drop]
    exact hne1 (by rw [hWp, evalWord_append, evalWord_invWord, mul_inv_cancel])
  by_cases hlenP₁_pos : 1 ≤ lenP₁
  · refine ⟨pref, lenW₁, pref, lenP₁, evalWord (W.take pref), by omega, hlenW₁_pos, by omega,
      ?_, hconj_base⟩
    have hWsub_red : IsReducedWord Wsub := isReducedWord_subword hW_red pref lenW₁
    have hPsub_red : IsReducedWord (invWord Psub) :=
      isReducedWord_invWord (hp_geo.subword pref lenP₁).isReducedWord
    have hWsub_len : Wsub.length = lenW₁ := by simp [Wsub]; omega
    have hPsub_len : Psub.length = lenP₁ := by simp [Psub]; omega
    change IsCyclicallyReducedWord (Wsub ++ invWord Psub)
    constructor
    · rw [isReducedWord_def]; intro i hi
      by_cases h1 : i + 1 < lenW₁
      · simp only [List.getElem_append_left (show i < Wsub.length by omega),
          List.getElem_append_left (show i + 1 < Wsub.length by omega)]
        exact hWsub_red i (by omega)
      · by_cases h2 : i + 1 = lenW₁
        · intro hfl
          have hL : (Wsub ++ invWord Psub)[i + 1]'(by omega) =
              flipLetter (p₁[lenP₁ - 1]'(by omega)) := by
            rw [List.getElem_append_right (show Wsub.length ≤ i + 1 by omega)]
            simp only [invWord_def, List.getElem_reverse, List.getElem_map, List.length_map]
            congr 1
            refine Eq.trans (b := Psub[lenP₁ - 1]'(by omega)) ?_ List.getElem_take
            congr 1; omega
          have hR : (Wsub ++ invWord Psub)[i]'(by omega) = W₁[lenW₁ - 1]'(by omega) := by
            rw [List.getElem_append_left (show i < Wsub.length by omega)]
            refine Eq.trans (b := Wsub[lenW₁ - 1]'(by omega)) ?_ List.getElem_take
            congr 1; omega
          rw [hL, hR] at hfl
          have h3 := congrArg flipLetter hfl
          simp only [flipLetter_flipLetter] at h3
          exact hsuf_max (by omega) (by omega) h3.symm
        · simp only [List.getElem_append_right (show Wsub.length ≤ i by omega),
            List.getElem_append_right (show Wsub.length ≤ i + 1 by omega)]
          have hinv_len : (invWord Psub).length = lenP₁ := by rw [invWord_length, hPsub_len]
          have hi_len : i + 1 < lenW₁ + lenP₁ := by
            rw [List.length_append, hWsub_len, hinv_len] at hi; exact hi
          have hstep := hPsub_red (i - lenW₁) (by omega)
          have hget1 : (invWord Psub)[i - lenW₁ + 1]'(by omega) =
              (invWord Psub)[i + 1 - Wsub.length]'(by omega) := by congr 1; omega
          have hget2 : (invWord Psub)[i - lenW₁]'(by omega) =
              (invWord Psub)[i - Wsub.length]'(by omega) := by congr 1; omega
          rw [hget1, hget2] at hstep
          exact hstep
    · intro hpos
      have h0 : (Wsub ++ invWord Psub)[0]'hpos = W[pref]'(by omega) := by
        rw [List.getElem_append_left (show 0 < Wsub.length by omega)]
        simp only [Wsub, List.getElem_take, List.getElem_drop, add_zero]
      have hlast : (Wsub ++ invWord Psub)[(Wsub ++ invWord Psub).length - 1]'(by omega) =
          flipLetter (p[pref]'(by omega)) := by
        rw [List.getElem_append_right (show Wsub.length ≤ (Wsub ++ invWord Psub).length - 1
          by simp [hWsub_len, hPsub_len]; omega)]
        simp only [invWord_def, List.getElem_reverse, List.getElem_map, List.length_map]
        congr 1
        refine Eq.trans (b := Psub[0]'(by omega)) ?_ (by
          simp only [Psub, List.getElem_take, List.getElem_drop, add_zero])
        congr 1; simp [hWsub_len, hPsub_len]; omega
      rw [h0, hlast, flipLetter_flipLetter]
      exact hpref_max (by omega) (by omega)
  · have hP0 : lenP₁ = 0 := by omega
    have hPnil : Psub = [] := List.eq_nil_of_length_eq_zero (by simp [Psub, hP0])
    have hWsub_ne : Wsub ≠ [] := List.ne_nil_of_length_pos (by simp [Wsub]; omega)
    obtain ⟨d, lenW', hd, hlenW', hcrW', hconjW'⟩ :=
      exists_outer_cyclic_reduce Wsub.length Wsub rfl (isReducedWord_subword hW_red pref lenW₁)
        hWsub_ne
    have hWsub_len : Wsub.length = lenW₁ := by simp [Wsub]; omega
    have hsub_eq : (Wsub.drop d).take lenW' = (W.drop (pref + d)).take lenW' := by
      refine List.ext_getElem (by simp [Wsub]; omega) fun i hi _ ↦ ?_
      simp only [Wsub, List.getElem_take, List.getElem_drop]; congr 1; omega
    refine ⟨pref + d, lenW', 0, 0, evalWord (W.take pref) * evalWord (Wsub.take d),
      by omega, hlenW', by omega, ?_, fun X ↦ ?_⟩
    · simp only [List.take_zero, invWord_def, List.map_nil, List.reverse_nil, List.append_nil]
      rwa [← hsub_eq]
    · have htk_eq : W.take (pref + d) = W.take pref ++ Wsub.take d := by
        rw [List.take_add]; congr 1
        dsimp only [Wsub]
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have hdr_eq : W.drop (pref + d + lenW') =
          Wsub.drop (d + lenW') ++ W.drop (pref + lenW₁) := by
        have h1 : W.drop pref = Wsub ++ W.drop (pref + lenW₁) := by
          rw [← List.drop_drop, List.take_append_drop]
        rw [show pref + d + lenW' = pref + (d + lenW') by omega, ← List.drop_drop, h1,
          List.drop_append_of_le_length (by omega)]
      have hrepl : W.take (pref + d) ++ X ++ W.drop (pref + d + lenW') =
          W.take pref ++ (Wsub.take d ++ X ++ Wsub.drop (d + lenW')) ++ W.drop (pref + lenW₁) := by
        rw [htk_eq, hdr_eq]; simp only [List.append_assoc]
      rw [hrepl, hconj_base, hPnil]
      simp only [List.take_zero, invWord_def, List.map_nil, List.reverse_nil, List.append_nil]
      rw [hconjW' X]; group

end CyclicReductionWindow

section LadderGeodesicProof

private lemma dep_dart_congr {α β : Type*} {p : α → Prop} (F : ∀ x : α, p x → β)
    {x y : α} (hxy : x = y) (hx : p x) (hy : p y) : F x hx = F y hy := by
  cases hxy; rfl

private lemma isReducedWalk_walkRev {V : Type*} {L : ℕ} {p : Fin (L + 1) → V}
    (hp : IsReducedWalk p) : IsReducedWalk (walkRev p) := fun i hi heq ↦ by
  have h1 : walkRev p ⟨i, by omega⟩ = p ⟨L - i, by omega⟩ := walkRev_apply p ⟨i, by omega⟩
  have h2 : walkRev p ⟨i + 2, by omega⟩ = p ⟨L - (i + 2), by omega⟩ :=
    walkRev_apply p ⟨i + 2, by omega⟩
  rw [h1, h2] at heq
  have hlt : L - (i + 2) + 2 ≤ L := by omega
  have ha : (⟨L - i, by omega⟩ : Fin (L + 1)) = ⟨L - (i + 2) + 2, by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [ha] at heq
  exact hp (L - (i + 2)) hlt heq.symm

private lemma cast_rel_walk {k₁ k₂ : ℕ} (hr : k₁ = k₂)
    {n : ℕ} (p : Fin (n + 1) → CoverVert (osajdaBaseGraph k₁))
    (hp : IsGraphWalk (coverAdj (osajdaBaseGraph k₁)) p) :
    IsGraphWalk (coverAdj (osajdaBaseGraph k₂)) (fun i ↦ hr ▸ p i) := by
  subst hr; exact hp

private lemma cast_rel_eq_symm {k₁ k₂ : ℕ} (hr : k₁ = k₂)
    {x : CoverVert (osajdaBaseGraph k₁)} {y : CoverVert (osajdaBaseGraph k₂)}
    (h : hr ▸ y = x) : hr ▸ x = y := by
  subst hr; exact h.symm

private lemma cast_rel_adj {k₁ k₂ : ℕ} (hr : k₁ = k₂)
    {u v : CoverVert (osajdaBaseGraph k₁)} (h : coverAdj (osajdaBaseGraph k₁) u v) :
    coverAdj (osajdaBaseGraph k₂) (hr ▸ u) (hr ▸ v) := by
  subst hr; exact h

private lemma cast_rel_lbl {k₁ : osajdaPresentation.Rel} {k₂ : ℕ} (hr : k₁ = k₂)
    (u v : osajdaPresentation.V k₁) :
    osajdaCoverLbl k₂ (hr ▸ u) (hr ▸ v) = osajdaPresentation.lbl k₁ u v := by
  subst hr; rfl

private lemma cast_rel_walkWord {k₁ : osajdaPresentation.Rel} {k₂ : ℕ} (hr : k₁ = k₂)
    {n : ℕ} (p : Fin (n + 1) → osajdaPresentation.V k₁) :
    walkWord (osajdaCoverLbl k₂) (fun i ↦ hr ▸ p i) =
      walkWord (osajdaPresentation.lbl k₁) p := by
  subst hr; rfl

/-- Helper: given an exterior pure arc of face `f` in `D'` matching a contiguous subinterval
`[c, c + ℓ)` of `[0, lenW)` along `D'.boundaryWord = (W.drop aW).take lenW ++ invWord p_sub`,
either `48 * ℓ ≤ 2 * D'.faceLen f` or some segment `s` has a deck-matched exterior edge `d₀` of
`f` at an index `c' ∈ [c, c + ℓ)`. -/
private lemma ladder_subinterval_small_or_match {m : ℕ} {L : CutLadder m} {x₀ xₘ : OsajdaGroup}
    (LW : LadderWalk L x₀ xₘ) (hx₀ : IsDirEdgeEndpoint (L.f 0) x₀)
    (hxₘ : IsDirEdgeEndpoint (L.f (Fin.last m)) xₘ)
    (hW_red : IsReducedWord (fullWord LW))
    (D' : ThetaDiagram osajdaPresentation) (hred' : D'.IsReduced)
    (aW lenW : ℕ) (haW : aW + lenW ≤ (fullWord LW).length) {p_sub : List (OsajdaAlpha × Bool)}
    (hbd' : D'.boundaryWord = ((fullWord LW).drop aW).take lenW ++ invWord p_sub)
    (f : Quotient (orbitSetoid D'.M.φ)) (hf : f ≠ D'.fExt) (A : PureArc D' f hf)
    (s_arc : ℕ) (hs_dart : ∀ k : ℕ, k < A.len →
      (D'.M.φ ^ ((s_arc + k) % D'.boundaryWord.length)) D'.dStart =
        D'.M.α ((D'.M.φ ^ (A.len - 1 - k)) A.start))
    (k₀ ℓ c : ℕ) (hk₀ : k₀ + ℓ ≤ A.len) (hc : c + ℓ ≤ lenW)
    (hmatch_idx : ∀ j : ℕ, j < ℓ → (s_arc + (k₀ + j)) % D'.boundaryWord.length = c + j) :
    48 * ℓ ≤ 2 * D'.faceLen f ∨
    ∃ (s : Fin m) (c' : ℕ) (d₀ : D'.M.Dart) (hd₀ : faceOf D'.M d₀ = f)
      (hr : D'.rel f hf = (L.R s).k) (τ : CoverDeck (osajdaBaseGraph (D'.rel f hf)))
      (_ : c' < lenW) (hlo : segPos LW s.castSucc ≤ aW + c')
      (hhi : aW + c' < segPos LW s.succ),
      D'.M.α d₀ = (D'.M.φ ^ c') D'.dStart ∧
      hr ▸ LW.q s ⟨aW + c' - segPos LW s.castSucc, by
        have := segPos_succ LW s; omega⟩ =
        osajdaPresentation.act (D'.rel f hf) τ
          (D'.vMap f hf (D'.M.φ d₀) ((faceOf_φ D'.M d₀).trans hd₀)) := by
  have hgirth : osajdaPresentation.girth (D'.rel f hf) ≤ D'.faceLen f :=
    D'.girth_le_faceLen hred'.1 f hf
  have hsingle : ∀ (s : Fin m) (off ℓ₁ : ℕ) (_ : 1 ≤ ℓ₁) (_ : off + ℓ₁ ≤ ℓ)
      (hlo : segPos LW s.castSucc ≤ aW + (c + off))
      (hhi : aW + (c + off) + ℓ₁ ≤ segPos LW s.succ),
      48 * ℓ₁ < min (osajdaPresentation.girth (D'.rel f hf)) (osajdaPresentation.girth (L.R s).k) ∨
      ∃ (d₀ : D'.M.Dart) (hd₀ : faceOf D'.M d₀ = f)
        (hr : D'.rel f hf = (L.R s).k) (τ : CoverDeck (osajdaBaseGraph (D'.rel f hf))),
        D'.M.α d₀ = (D'.M.φ ^ (c + off)) D'.dStart ∧
        hr ▸ LW.q s ⟨aW + (c + off) - segPos LW s.castSucc, by
          have := segPos_succ LW s; omega⟩ =
          osajdaPresentation.act (D'.rel f hf) τ
            (D'.vMap f hf (D'.M.φ d₀) ((faceOf_φ D'.M d₀).trans hd₀)) := by
    intro s off ℓ₁ hℓ₁ hoff hlo hhi
    let aSub := (D'.M.φ ^ (A.len - (k₀ + off + ℓ₁))) A.start
    have haSub : faceOf D'.M aSub = f := (faceOf_pow_φ D'.M _ _).trans A.start_mem
    let q₁ := walkRev (D'.faceWalk f hf aSub haSub ℓ₁)
    let j₀ := aW + (c + off) - segPos LW s.castSucc
    have hj₀ : j₀ + ℓ₁ ≤ LW.len s := by have := segPos_succ LW s; omega
    let q₂ := walkSub (LW.q s) j₀ ℓ₁ hj₀
    have hq₁_w : IsGraphWalk (osajdaPresentation.adj (D'.rel f hf)) q₁ :=
      isGraphWalk_walkRev (osajdaPresentation.symm _) (D'.isGraphWalk_faceWalk f hf aSub haSub ℓ₁)
    have hq₁_r : IsReducedWalk q₁ :=
      isReducedWalk_walkRev (D'.isReducedWalk_faceWalk hred'.1 f hf aSub haSub ℓ₁)
    have hq₂_w : IsGraphWalk (coverAdj (osajdaBaseGraph (L.R s).k)) q₂ :=
      isGraphWalk_walkSub (LW.hq s) j₀ ℓ₁ hj₀
    have hseg_red : IsReducedWord (segWord LW s) := by
      rw [← fullWord_slice_seg LW s]
      exact isReducedWord_subword hW_red _ _
    have hq₂_r : IsReducedWalk q₂ :=
      isReducedWalk_walkSub
        ((osajdaPresentation.isReducedWalk_iff_isReducedWord (r := (L.R s).k) (LW.hq s)).mpr
          hseg_red)
        j₀ ℓ₁ hj₀
    have hword : walkWord (osajdaPresentation.lbl (D'.rel f hf)) q₁ =
        walkWord (osajdaCoverLbl (L.R s).k) q₂ := by
      have hrev := walkWord_walkRev (osajdaPresentation.lbl_symm (D'.rel f hf))
        (D'.isGraphWalk_faceWalk f hf aSub haSub ℓ₁)
      have hfw := D'.walkWord_faceWalk f hf aSub haSub ℓ₁
      refine List.ext_getElem (by rw [walkWord_length, walkWord_length]) fun j hj _ ↦ ?_
      have hj' : j < ℓ₁ := by rw [walkWord_length] at hj; exact hj
      have h1 : (walkWord (osajdaPresentation.lbl (D'.rel f hf)) q₁)[j]'hj =
          flipLetter (D'.lbl ((D'.M.φ ^ (A.len - 1 - (k₀ + off + j))) A.start)) := by
        have hq1_eq : walkWord (osajdaPresentation.lbl (D'.rel f hf)) q₁ =
            invWord ((List.finRange ℓ₁).map fun i ↦ D'.lbl ((D'.M.φ ^ i.val) aSub)) := by
          dsimp only [q₁]; rw [hrev, hfw]
        simp only [hq1_eq, invWord_def, List.getElem_reverse, List.getElem_map,
          List.getElem_finRange, List.length_map, List.length_finRange, Fin.cast_mk, aSub]
        rw [← Equiv.Perm.mul_apply, ← pow_add,
          show ℓ₁ - 1 - j + (A.len - (k₀ + off + ℓ₁)) = A.len - 1 - (k₀ + off + j) by omega]
      have hWsub_len : (((fullWord LW).drop aW).take lenW).length = lenW := by simp; omega
      have h2 : (walkWord (osajdaCoverLbl (L.R s).k) q₂)[j]'(by rw [walkWord_length]; exact hj') =
          D'.boundaryWord[c + off + j]'(by rw [hbd']; simp [hWsub_len]; omega) := by
        simp only [q₂, walkWord_walkSub_eq, List.getElem_take, List.getElem_drop, hbd',
          List.getElem_append_left (show c + off + j < (((fullWord LW).drop aW).take lenW).length
            by omega)]
        have hg := fullWord_getElem_seg LW s (j₀ + j) (by omega)
        have hidx : segPos LW s.castSucc + (j₀ + j) = aW + (c + off + j) := by omega
        simp only [segWord_def] at hg
        simpa [hidx] using hg.symm
      rw [h1, h2, D'.boundaryWord_getElem (by rw [hbd']; simp [hWsub_len]; omega)]
      have hm := hmatch_idx (off + j) (by omega)
      rw [show c + (off + j) = c + off + j by omega] at hm
      rw [← hm, show k₀ + (off + j) = k₀ + off + j by omega, hs_dart (k₀ + off + j) (by omega),
        D'.lbl_α]
    rcases osajdaPresentation.smallCanc (D'.rel f hf) (L.R s).k ℓ₁ q₁ q₂ hq₁_w hq₂_w hq₁_r hq₂_r
        hword with ⟨hr, τ, hmatch⟩ | hlt
    · right
      let d₀ := (D'.M.φ ^ (A.len - 1 - (k₀ + off))) A.start
      have hd₀ : faceOf D'.M d₀ = f := (faceOf_pow_φ D'.M _ _).trans A.start_mem
      have hαd₀ : D'.M.α d₀ = (D'.M.φ ^ (c + off)) D'.dStart := by
        have h0 := hs_dart (k₀ + off) (by omega)
        have hm0 := hmatch_idx off (by omega)
        rw [hm0] at h0; exact h0.symm
      have hq₁0 : q₁ 0 = D'.vMap f hf (D'.M.φ d₀) ((faceOf_φ D'.M d₀).trans hd₀) := by
        dsimp only [q₁]; rw [walkRev_apply]
        change D'.vMap f hf ((D'.M.φ ^ ℓ₁) aSub) _ = _
        exact dep_dart_congr (D'.vMap f hf) (by
          dsimp only [aSub, d₀]
          rw [← Equiv.Perm.mul_apply, ← pow_add, ← Equiv.Perm.mul_apply, ← pow_succ',
            show ℓ₁ + (A.len - (k₀ + off + ℓ₁)) = A.len - 1 - (k₀ + off) + 1 by omega]) _ _
      have hq₂0 : q₂ 0 = LW.q s ⟨j₀, by omega⟩ := by
        dsimp only [q₂]; rw [walkSub_apply]; congr 1
      rw [hq₁0, hq₂0] at hmatch
      exact ⟨d₀, hd₀, hr, τ, hαd₀, hmatch⟩
    · exact Or.inl hlt
  by_cases hℓ0 : ℓ = 0
  · left; rw [hℓ0]; simp
  · obtain ⟨s₁, hs₁_lo, hs₁_hi⟩ := exists_seg_of_lt LW (aW + c) (by omega)
    obtain ⟨s₂, hs₂_lo, hs₂_hi⟩ := exists_seg_of_lt LW (aW + c + ℓ - 1) (by omega)
    have hs₁₂ : s₁.val ≤ s₂.val := by
      by_contra hgt
      have hle := segPos_mono LW (t₁ := s₂.succ) (t₂ := s₁.castSucc) (by simp; omega)
      omega
    by_cases hmid : s₁.val + 1 < s₂.val
    · right
      let sm : Fin m := ⟨s₁.val + 1, by omega⟩
      have hsm_lo : aW + c ≤ segPos LW sm.castSucc := by
        have hEq : sm.castSucc = s₁.succ := Fin.ext (by simp [sm])
        rw [hEq]; omega
      have hsm_hi : segPos LW sm.succ ≤ aW + c + ℓ := by
        have hle := segPos_mono LW (t₁ := sm.succ) (t₂ := s₂.castSucc) (by simp [sm]; omega)
        omega
      let off := segPos LW sm.castSucc - (aW + c)
      have hlen_sm := ladderWalk_seg_len_ge LW hx₀ hxₘ sm
      have hsm_pos : 1 ≤ LW.len sm := by omega
      have hsm_pos_eq := segPos_succ LW sm
      rcases hsingle sm off (LW.len sm) hsm_pos (by omega) (by omega) (by omega) with
        hlt | ⟨d₀, hd₀, hr, τ, hα, hm⟩
      · exfalso
        have hlt2 : 48 * LW.len sm < osajdaPresentation.girth (L.R sm).k :=
          lt_of_lt_of_le hlt (min_le_right _ _)
        have hg2 : osajdaPresentation.girth (L.R sm).k = 2 * (24 * ((L.R sm).k + 2)) + 1 := rfl
        rw [hg2] at hlt2; omega
      · exact ⟨sm, c + off, d₀, hd₀, hr, τ, by omega, by omega, by omega, hα, hm⟩
    · by_cases heq12 : s₁ = s₂
      · subst heq12
        rcases hsingle s₁ 0 ℓ (by omega) (by omega) (by omega) (by omega) with
          hlt | ⟨d₀, hd₀, hr, τ, hα, hm⟩
        · left
          have hlt1 : 48 * ℓ < osajdaPresentation.girth (D'.rel f hf) :=
            lt_of_lt_of_le hlt (min_le_left _ _)
          omega
        · right
          exact ⟨s₁, c + 0, d₀, hd₀, hr, τ, by omega, by omega, by omega, hα, hm⟩
      · have hs₂_eq : s₂.castSucc = s₁.succ := Fin.ext (by
          have hne : s₁.val ≠ s₂.val := fun h ↦ heq12 (Fin.ext h)
          simp; omega)
        let ℓ₁ := segPos LW s₁.succ - (aW + c)
        let ℓ₂ := (aW + c + ℓ) - segPos LW s₁.succ
        have h1_pos : 1 ≤ ℓ₁ := by omega
        have h2_pos : 1 ≤ ℓ₂ := by dsimp only [ℓ₂]; rw [← hs₂_eq]; omega
        rcases hsingle s₁ 0 ℓ₁ h1_pos (by omega) (by omega) (by omega) with
          hlt1 | ⟨d₀, hd₀, hr, τ, hα, hm⟩
        · rcases hsingle s₂ ℓ₁ ℓ₂ h2_pos (by omega) (by rw [hs₂_eq]; omega) (by omega) with
            hlt2 | ⟨d₀, hd₀, hr, τ, hα, hm⟩
          · left
            have ha1 : 48 * ℓ₁ < D'.faceLen f :=
              lt_of_lt_of_le (lt_of_lt_of_le hlt1 (min_le_left _ _)) hgirth
            have ha2 : 48 * ℓ₂ < D'.faceLen f :=
              lt_of_lt_of_le (lt_of_lt_of_le hlt2 (min_le_left _ _)) hgirth
            omega
          · right
            exact ⟨s₂, c + ℓ₁, d₀, hd₀, hr, τ, by omega, by rw [hs₂_eq]; omega, by omega, hα, hm⟩
        · right
          exact ⟨s₁, c + 0, d₀, hd₀, hr, τ, by omega, by omega, by omega, hα, hm⟩

/-- Core induction on `n = D.numInteriorFaces`: any freely reduced `LadderWalk` bounded by a disc
diagram with at most `n` interior faces against a Cayley geodesic `p` can be deformed into a
`LadderWalk` whose full word equals `p`. -/
private lemma ladder_geodesic_aux {m : ℕ} (L : CutLadder m) {x₀ xₘ : OsajdaGroup}
    (hx₀ : IsDirEdgeEndpoint (L.f 0) x₀) (hxₘ : IsDirEdgeEndpoint (L.f (Fin.last m)) xₘ)
    {p : List (OsajdaAlpha × Bool)} (hgeo : IsCayleyGeodesic p)
    (hp_eval : x₀ * osajdaPresentation.evalGroup p = xₘ) :
    ∀ (n : ℕ) (LW : LadderWalk L x₀ xₘ),
      IsReducedWord (fullWord LW) →
      (evalWord (fullWord LW ++ invWord p) = 1 ∨
        ∃ D : ThetaDiagram osajdaPresentation,
          D.numInteriorFaces ≤ n ∧
          ∃ g : FreeGroup OsajdaAlpha,
            evalWord D.boundaryWord = g * evalWord (fullWord LW ++ invWord p) * g⁻¹) →
      ∃ LW_fin : LadderWalk L x₀ xₘ, fullWord LW_fin = p := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro LW hW_red hcase
    have hp_geo' : osajdaPresentation.IsGeodesicWord p := hgeo
    by_cases hev1 : evalWord (fullWord LW ++ invWord p) = 1
    · have heq_fg : evalWord (fullWord LW) = evalWord p := by
        rw [evalWord_append, evalWord_invWord] at hev1
        exact eq_of_mul_inv_eq_one hev1
      exact ⟨LW, eq_of_isReducedWord_evalWord_eq hW_red hgeo.isReducedWord heq_fg⟩
    · obtain ⟨D, hF, hconj⟩ := hcase.resolve_left hev1
      have hWeval : osajdaPresentation.evalGroup (fullWord LW) = osajdaPresentation.evalGroup p :=
        mul_left_cancel ((fullWord_evalGroup LW).trans hp_eval.symm)
      obtain ⟨aW, lenW, aP, lenP, h_conj, haW, hlenW_pos, haP, hcr, hconj_repl⟩ :=
        exists_cyclic_reduction_window hW_red hp_geo' hWeval hev1
      let Wsub := ((fullWord LW).drop aW).take lenW
      let Psub := (p.drop aP).take lenP
      let u := Wsub ++ invWord Psub
      have hu_ne : u ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp [u, Wsub] at this; omega
      have hconj_u :
          ∃ g' : FreeGroup OsajdaAlpha, evalWord D.boundaryWord = g' * evalWord u * g'⁻¹ := by
        rcases hconj with ⟨g, hg⟩
        have hW_full : (fullWord LW).take aW ++ Wsub ++ (fullWord LW).drop (aW + lenW) =
            fullWord LW := by
          rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
        have h1 := hconj_repl Wsub
        rw [hW_full] at h1
        refine ⟨g * h_conj, ?_⟩
        dsimp only [u, Psub]; rw [hg, h1]; group
      obtain ⟨D', hbd', hred', hns', hF'⟩ :=
        exists_reduced_spurFree_of_isConj D hu_ne hcr hconj_u
      obtain ⟨f, hf, m_arcs, arcs, _Eg, hm1, hm5, hsumF, hinj, _, _, _, _, _⟩ :=
        greendlinger_exterior_arcs D' hred' hns' (by decide)
      classical
      let E : Finset (Fin m_arcs) := Finset.univ.filter fun t ↦
        faceOf D'.M (D'.M.α (arcs t).start) = D'.fExt
      let I : Finset (Fin m_arcs) := Finset.univ.filter fun t ↦
        faceOf D'.M (D'.M.α (arcs t).start) ≠ D'.fExt
      have hEI_disj : Disjoint E I := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hEI_union : E ∪ I = Finset.univ := by
        ext t; simp only [E, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em _)
      have hcard_EI : E.card + I.card = m_arcs := by
        rw [← Finset.card_union_of_disjoint hEI_disj, hEI_union, Finset.card_univ, Fintype.card_fin]
      have hgirth : osajdaPresentation.girth (D'.rel f hf) ≤ D'.faceLen f :=
        D'.girth_le_faceLen hred'.1 f hf
      have hI_bound : 48 * ∑ t ∈ I, (arcs t).len ≤ I.card * D'.faceLen f := by
        rw [Finset.mul_sum]
        calc ∑ t ∈ I, 48 * (arcs t).len
            ≤ ∑ _t ∈ I, D'.faceLen f := Finset.sum_le_sum fun t ht ↦
              le_of_lt (lt_of_lt_of_le ((arcs t).int_small (Finset.mem_filter.mp ht).2) hgirth)
          _ = I.card * D'.faceLen f := by rw [Finset.sum_const, smul_eq_mul]
      have hWsub_len : Wsub.length = lenW := by simp [Wsub]; omega
      have hPsub_len : Psub.length = lenP := by simp [Psub]; omega
      have hN_eq : D'.boundaryWord.length = lenW + lenP := by
        rw [hbd']; simp [u, hWsub_len, hPsub_len]
      have hgeo_B : osajdaPresentation.IsGeodesicWord ((D'.boundaryWord.drop lenW).take lenP) := by
        have heq : (D'.boundaryWord.drop lenW).take lenP = invWord Psub := by
          rw [hbd']; simp [u, hWsub_len, hPsub_len]
        rw [heq]; exact (hp_geo'.subword aP lenP).invWord
      have hSB_le := card_face_darts_on_geodesic_le D' f lenW lenP (by omega) hgeo_B
      let SB : Finset D'.M.Dart := Finset.univ.filter fun d : D'.M.Dart ↦
        faceOf D'.M d = f ∧ ∃ j : ℕ, j < lenP ∧ D'.M.α d = (D'.M.φ ^ (lenW + j)) D'.dStart
      have hwalk_ext : ∀ t : Fin m_arcs, t ∈ E →
          ∃ s_arc : ℕ, s_arc < D'.boundaryWord.length ∧
            ∀ k : ℕ, k < (arcs t).len →
              (D'.M.φ ^ ((s_arc + k) % D'.boundaryWord.length)) D'.dStart =
                D'.M.α ((D'.M.φ ^ ((arcs t).len - 1 - k)) (arcs t).start) := fun t ht ↦ by
        obtain ⟨s_arc, _, hs, _, _, hd, _⟩ :=
          pureArc_ext_cyclic_walk D' hred' f hf (arcs t) (Finset.mem_filter.mp ht).2
        exact ⟨s_arc, hs, hd⟩
      have hex_match : ∃ (s : Fin m) (c' : ℕ) (d₀ : D'.M.Dart) (hd₀ : faceOf D'.M d₀ = f)
          (hr : D'.rel f hf = (L.R s).k) (τ : CoverDeck (osajdaBaseGraph (D'.rel f hf)))
          (_ : c' < lenW) (hlo : segPos LW s.castSucc ≤ aW + c')
          (hhi : aW + c' < segPos LW s.succ),
          D'.M.α d₀ = (D'.M.φ ^ c') D'.dStart ∧
          hr ▸ LW.q s ⟨aW + c' - segPos LW s.castSucc, by
            have := segPos_succ LW s; omega⟩ =
            osajdaPresentation.act (D'.rel f hf) τ
              (D'.vMap f hf (D'.M.φ d₀) ((faceOf_φ D'.M d₀).trans hd₀)) := by
        by_contra hno_match; push Not at hno_match
        set N' := D'.boundaryWord.length
        have hN'_pos : 0 < N' := by
          dsimp only [N']; rw [D'.boundaryWord_length]; exact cycleLen_pos D'.M.φ D'.dStart
        let s_fn : Fin m_arcs → ℕ := fun t ↦ if h : t ∈ E then (hwalk_ext t h).choose else 0
        have hs_lt : ∀ t (ht : t ∈ E), s_fn t < N' := fun t ht ↦ by
          simp only [s_fn, ht, ↓reduceDIte]; exact (hwalk_ext t ht).choose_spec.1
        have hs_dart : ∀ t (ht : t ∈ E) k, k < (arcs t).len →
            (D'.M.φ ^ ((s_fn t + k) % N')) D'.dStart =
              D'.M.α ((D'.M.φ ^ ((arcs t).len - 1 - k)) (arcs t).start) := fun t ht ↦ by
          simp only [s_fn, ht, ↓reduceDIte]; exact (hwalk_ext t ht).choose_spec.2
        let lenA1 : Fin m_arcs → ℕ := fun t ↦
          if s_fn t < lenW then min (arcs t).len (lenW - s_fn t) else 0
        let lenA2 : Fin m_arcs → ℕ := fun t ↦
          if N' < s_fn t + (arcs t).len then min (s_fn t + (arcs t).len - N') lenW else 0
        have hlenA1_le : ∀ t ∈ E, 48 * lenA1 t ≤ 2 * D'.faceLen f := fun t ht ↦ by
          dsimp only [lenA1]
          by_cases h1 : s_fn t < lenW
          · simp only [h1, ↓reduceIte]
            rcases ladder_subinterval_small_or_match LW hx₀ hxₘ hW_red D' hred' aW lenW haW hbd'
                f hf (arcs t) (s_fn t) (hs_dart t ht) 0 (min (arcs t).len (lenW - s_fn t))
                (s_fn t) (by omega) (by omega) (fun j hj ↦ by
                  rw [zero_add, Nat.mod_eq_of_lt (by omega)]) with
              hle | ⟨s, c', d₀, hd₀, hr, τ, hc', hlo, hhi, hα, hm⟩
            · exact hle
            · exact False.elim (hno_match s c' d₀ hd₀ hr τ hc' hlo hhi hα hm)
          · simp only [h1, ↓reduceIte, mul_zero]; exact Nat.zero_le _
        have hlenA2_le : ∀ t ∈ E, 48 * lenA2 t ≤ 2 * D'.faceLen f := fun t ht ↦ by
          dsimp only [lenA2]
          by_cases h2 : N' < s_fn t + (arcs t).len
          · simp only [h2, ↓reduceIte]
            have hst := hs_lt t ht
            rcases ladder_subinterval_small_or_match LW hx₀ hxₘ hW_red D' hred' aW lenW haW hbd'
                f hf (arcs t) (s_fn t) (hs_dart t ht) (N' - s_fn t)
                (min (s_fn t + (arcs t).len - N') lenW) 0 (by omega) (by omega) (fun j hj ↦ by
                  rw [zero_add, show s_fn t + (N' - s_fn t + j) = N' + j by omega,
                    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]) with
              hle | ⟨s, c', d₀, hd₀, hr, τ, hc', hlo, hhi, hα, hm⟩
            · exact hle
            · exact False.elim (hno_match s c' d₀ hd₀ hr τ hc' hlo hhi hα hm)
          · simp only [h2, ↓reduceIte, mul_zero]; exact Nat.zero_le _
        have hE_split : ∑ t ∈ E, (arcs t).len ≤
            ∑ t ∈ E, lenA1 t + ∑ t ∈ E, lenA2 t + SB.card := by
          let T := E.sigma fun t ↦ Finset.range (arcs t).len
          let TB := T.filter fun x ↦ lenW ≤ (s_fn x.1 + x.2) % N'
          let TA := T.filter fun x ↦ (s_fn x.1 + x.2) % N' < lenW
          have hT_card : T.card = ∑ t ∈ E, (arcs t).len := by simp [T, Finset.card_sigma]
          have hT_eq : TA.card + TB.card = T.card := by
            have hdisj : Disjoint TA TB := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
            have hun : TA ∪ TB = T := by
              ext x; simp only [TA, TB, Finset.mem_union, Finset.mem_filter]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hx; by_cases h : (s_fn x.1 + x.2) % N' < lenW
                · exact Or.inl ⟨hx, h⟩
                · exact Or.inr ⟨hx, by omega⟩
            rw [← Finset.card_union_of_disjoint hdisj, hun]
          have hTB_le : TB.card ≤ SB.card := by
            refine Finset.card_le_card_of_injOn
              (fun x : Σ _ : Fin m_arcs, ℕ ↦
                (D'.M.φ ^ ((arcs x.1).len - 1 - x.2)) (arcs x.1).start)
              (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
            · simp only [Finset.mem_coe, TB, T, Finset.mem_filter, Finset.mem_sigma,
                Finset.mem_range] at hx
              refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (faceOf_pow_φ D'.M _ _).trans (arcs x.1).start_mem,
                (s_fn x.1 + x.2) % N' - lenW, ?_, ?_⟩)
              · have hltN := Nat.mod_lt (s_fn x.1 + x.2) hN'_pos; omega
              · rw [show lenW + ((s_fn x.1 + x.2) % N' - lenW) = (s_fn x.1 + x.2) % N' by omega,
                  hs_dart x.1 hx.1.1 x.2 hx.1.2]
            · simp only [Finset.mem_coe, TB, T, Finset.mem_filter, Finset.mem_sigma,
                Finset.mem_range] at hx₁ hx₂
              have ⟨hr, hj⟩ := hinj x₁.1 x₂.1 _ _ (by omega) (by omega) heq
              rcases x₁ with ⟨t₁, k₁⟩; rcases x₂ with ⟨t₂, k₂⟩
              dsimp only at hr hj hx₁ hx₂; subst hr
              have hk : k₁ = k₂ := by omega
              subst hk; rfl
          have hTA_le : TA.card ≤ ∑ t ∈ E, lenA1 t + ∑ t ∈ E, lenA2 t := by
            rw [← Finset.sum_add_distrib]
            have hsub : TA ⊆ E.sigma fun t ↦
                (Finset.range (arcs t).len).filter fun k ↦ (s_fn t + k) % N' < lenW := by
              intro x hx
              simp only [TA, T, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx ⊢
              exact ⟨hx.1.1, hx.1.2, hx.2⟩
            refine (Finset.card_le_card hsub).trans ?_
            rw [Finset.card_sigma]
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have hst := hs_lt t ht
            have hlen_le_N' : (arcs t).len ≤ N' := by
              have hinjA : Function.Injective (fun j : Fin (arcs t).len ↦
                  (⟨(s_fn t + j.val) % N', Nat.mod_lt _ hN'_pos⟩ : Fin N')) := fun i j heq ↦ by
                have hval := congrArg Fin.val heq; dsimp only at hval
                have hd : (D'.M.φ ^ ((s_fn t + i.val) % N')) D'.dStart =
                    (D'.M.φ ^ ((s_fn t + j.val) % N')) D'.dStart := by rw [hval]
                rw [hs_dart t ht i.val i.isLt, hs_dart t ht j.val j.isLt] at hd
                have ⟨_, hj⟩ := hinj t t _ _ (by omega) (by omega) (D'.M.α.injective hd)
                exact Fin.ext (by omega)
              simpa using Fintype.card_le_of_injective _ hinjA
            let R₁ := Finset.range (lenA1 t)
            let R₂ := (Finset.range (lenA2 t)).image (fun j ↦ (N' - s_fn t) + j)
            have hcov_t : (Finset.range (arcs t).len).filter
                (fun k ↦ (s_fn t + k) % N' < lenW) ⊆ R₁ ∪ R₂ := fun k hk ↦ by
              simp only [Finset.mem_filter, Finset.mem_range] at hk
              rw [Finset.mem_union]
              by_cases hltN : s_fn t + k < N'
              · left
                rw [Nat.mod_eq_of_lt hltN] at hk
                simp only [R₁, Finset.mem_range, lenA1, show s_fn t < lenW by omega,
                  ↓reduceIte, lt_min_iff]
                exact ⟨hk.1, by omega⟩
              · right
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hk
                simp only [R₂, Finset.mem_image, Finset.mem_range, lenA2,
                  show N' < s_fn t + (arcs t).len by omega, ↓reduceIte, lt_min_iff]
                exact ⟨s_fn t + k - N', ⟨by omega, by omega⟩, by omega⟩
            exact (Finset.card_le_card hcov_t).trans ((Finset.card_union_le R₁ R₂).trans (by
              have hR₂ : R₂.card ≤ lenA2 t := Finset.card_image_le.trans (by simp)
              simp only [R₁, Finset.card_range]; omega))
          omega
        have hsumA1 : 48 * ∑ t ∈ E, lenA1 t ≤ 2 * E.card * D'.faceLen f := by
          rw [Finset.mul_sum]
          calc ∑ t ∈ E, 48 * lenA1 t ≤ ∑ _t ∈ E, (2 * D'.faceLen f) :=
                Finset.sum_le_sum fun t ht ↦ hlenA1_le t ht
            _ = E.card * (2 * D'.faceLen f) := by rw [Finset.sum_const, smul_eq_mul]
            _ = 2 * E.card * D'.faceLen f := by ring
        have hsumA2 : 48 * ∑ t ∈ E, lenA2 t ≤ 2 * E.card * D'.faceLen f := by
          rw [Finset.mul_sum]
          calc ∑ t ∈ E, 48 * lenA2 t ≤ ∑ _t ∈ E, (2 * D'.faceLen f) :=
                Finset.sum_le_sum fun t ht ↦ hlenA2_le t ht
            _ = E.card * (2 * D'.faceLen f) := by rw [Finset.sum_const, smul_eq_mul]
            _ = 2 * E.card * D'.faceLen f := by ring
        have hsum_EI : ∑ t ∈ E, (arcs t).len + ∑ t ∈ I, (arcs t).len = D'.faceLen f := by
          rw [← Finset.sum_union hEI_disj, hEI_union, hsumF]
        have h48SB : 48 * SB.card ≤ 24 * D'.faceLen f := by
          have h2SB : 2 * SB.card ≤ D'.faceLen f := hSB_le; omega
        have htot : 48 * D'.faceLen f ≤ (4 * E.card + 24 + I.card) * D'.faceLen f := by
          have h1 : 48 * D'.faceLen f ≤
              48 * ∑ t ∈ E, lenA1 t + 48 * ∑ t ∈ E, lenA2 t + 48 * SB.card +
              48 * ∑ t ∈ I, (arcs t).len := by
            have := Nat.mul_le_mul_left 48 hE_split
            have heq : 48 * D'.faceLen f =
                48 * ∑ t ∈ E, (arcs t).len + 48 * ∑ t ∈ I, (arcs t).len := by
              rw [← mul_add, hsum_EI]
            rw [heq]; ring_nf at this ⊢; omega
          have h2 : (4 * E.card + 24 + I.card) * D'.faceLen f =
              2 * E.card * D'.faceLen f + 2 * E.card * D'.faceLen f +
              24 * D'.faceLen f + I.card * D'.faceLen f := by ring
          rw [h2]; omega
        have hlt48 : (4 * E.card + 24 + I.card) * D'.faceLen f < 48 * D'.faceLen f :=
          Nat.mul_lt_mul_of_pos_right (by omega) (D'.faceLen_pos f)
        omega
      obtain ⟨s, c', d₀, hd₀, hr, τ, hc', hlo, hhi, hαd₀, hmatch⟩ := hex_match
      obtain ⟨D'', hF_drop, hbd''⟩ := deleteExteriorFaceEdge D' hred' hns' f hf c'
        (by rw [hN_eq]; omega) d₀ hd₀ hαd₀
      set Lf := D'.faceLen f
      have hLf_eq : Lf = cycleLen D'.M.φ d₀ := by
        dsimp only [Lf]; rw [← hd₀, D'.faceLen_eq_cycleLen d₀]
      have hLf_pos : 1 ≤ Lf := D'.faceLen_pos f
      let qRaw := D'.faceWalk f hf (D'.M.φ d₀) ((faceOf_φ D'.M d₀).trans hd₀) (Lf - 1)
      let qRep : Fin ((Lf - 1) + 1) → CoverVert (osajdaBaseGraph (L.R s).k) :=
        fun i ↦ hr ▸ osajdaPresentation.act (D'.rel f hf) τ (qRaw i)
      have hqRep_w : IsGraphWalk (coverAdj (osajdaBaseGraph (L.R s).k)) qRep :=
        cast_rel_walk hr _ fun i ↦ osajdaPresentation.act_adj _ τ _ _
          (D'.isGraphWalk_faceWalk f hf (D'.M.φ d₀) ((faceOf_φ D'.M d₀).trans hd₀) (Lf - 1) i)
      let j_seg := aW + c' - segPos LW s.castSucc
      have hj_seg : j_seg < LW.len s := by have := segPos_succ LW s; omega
      have hqRep_0 : qRep 0 = LW.q s ⟨j_seg, by omega⟩ := by
        dsimp only [qRep, qRaw]
        have h1 : D'.faceWalk f hf (D'.M.φ d₀) ((faceOf_φ D'.M d₀).trans hd₀) (Lf - 1) 0 =
            D'.vMap f hf (D'.M.φ d₀) ((faceOf_φ D'.M d₀).trans hd₀) := by
          change D'.vMap f hf ((D'.M.φ ^ 0) (D'.M.φ d₀)) _ = _
          exact dep_dart_congr (D'.vMap f hf) (by simp) _ _
        rw [h1]; exact cast_rel_eq_symm hr hmatch
      have hqRep_end : qRep (Fin.last (Lf - 1)) = LW.q s ⟨j_seg + 1, by omega⟩ := by
        have hlast_q : qRaw (Fin.last (Lf - 1)) = D'.vMap f hf d₀ hd₀ := by
          change D'.vMap f hf ((D'.M.φ ^ (Lf - 1)) (D'.M.φ d₀)) _ = _
          exact dep_dart_congr (D'.vMap f hf) (by
            rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hLf_pos, hLf_eq]
            exact pow_cycleLen D'.M.φ d₀) _ _
        dsimp only [qRep]; rw [hlast_q]
        have he_lbl : osajdaCoverLbl (L.R s).k (LW.q s ⟨j_seg, by omega⟩)
            (LW.q s ⟨j_seg + 1, by omega⟩) = flipLetter (D'.lbl d₀) := by
          have hget : D'.boundaryWord[c']'(by rw [hN_eq]; omega) =
              osajdaCoverLbl (L.R s).k (LW.q s ⟨j_seg, by omega⟩)
                (LW.q s ⟨j_seg + 1, by omega⟩) := by
            simp only [hbd', u, List.getElem_append_left (show c' < Wsub.length by omega),
              Wsub, List.getElem_take, List.getElem_drop]
            have hg := fullWord_getElem_seg LW s j_seg hj_seg
            have hidx : segPos LW s.castSucc + j_seg = aW + c' := by omega
            simp only [segWord_def, hidx, walkWord_def, List.getElem_map, List.getElem_finRange,
              Fin.cast_mk] at hg
            exact hg
          rw [← hget, D'.boundaryWord_getElem (by rw [hN_eq]; omega), ← hαd₀, D'.lbl_α]
        have hstep_f := D'.vMap_adj f hf d₀ hd₀
        have hlbl_f := D'.vMap_lbl f hf d₀ hd₀
        have hact_adj0 := osajdaPresentation.symm _ _ _ (osajdaPresentation.act_adj _ τ _ _ hstep_f)
        have hact_adj : coverAdj (osajdaBaseGraph (L.R s).k)
            (hr ▸ osajdaPresentation.act (D'.rel f hf) τ
              (D'.vMap f hf (D'.M.φ d₀) ((faceOf_φ D'.M d₀).trans hd₀)))
            (hr ▸ osajdaPresentation.act (D'.rel f hf) τ (D'.vMap f hf d₀ hd₀)) :=
          cast_rel_adj hr hact_adj0
        have hact_lbl : osajdaCoverLbl (L.R s).k
            (hr ▸ osajdaPresentation.act (D'.rel f hf) τ
              (D'.vMap f hf (D'.M.φ d₀) ((faceOf_φ D'.M d₀).trans hd₀)))
            (hr ▸ osajdaPresentation.act (D'.rel f hf) τ (D'.vMap f hf d₀ hd₀)) =
            flipLetter (D'.lbl d₀) := by
          refine (cast_rel_lbl hr _ _).trans ?_
          rw [osajdaPresentation.lbl_symm _ _ _ (osajdaPresentation.act_adj _ τ _ _ hstep_f),
            osajdaPresentation.act_lbl _ τ _ _ hstep_f, hlbl_f]
        have hmatch' : hr ▸ osajdaPresentation.act (D'.rel f hf) τ
            (D'.vMap f hf (D'.M.φ d₀) ((faceOf_φ D'.M d₀).trans hd₀)) =
            LW.q s ⟨j_seg, by omega⟩ :=
          cast_rel_eq_symm hr hmatch
        rw [hmatch'] at hact_adj hact_lbl
        exact osajdaPresentation.folded _ _ _ _ hact_adj (LW.hq s ⟨j_seg, hj_seg⟩)
          (hact_lbl.trans he_lbl.symm)
      have hqRep_wd : walkWord (osajdaCoverLbl (L.R s).k) qRep =
          (List.finRange (Lf - 1)).map fun j ↦ D'.lbl ((D'.M.φ ^ (j.val + 1)) d₀) := by
        refine (cast_rel_walkWord hr _).trans ?_
        have hqRaw_w : IsGraphWalk (osajdaPresentation.adj (D'.rel f hf)) qRaw :=
          D'.isGraphWalk_faceWalk f hf (D'.M.φ d₀) ((faceOf_φ D'.M d₀).trans hd₀) (Lf - 1)
        refine List.ext_getElem (by rw [walkWord_length]; simp) fun j hj _ ↦ ?_
        have hj' : j < Lf - 1 := by rw [walkWord_length] at hj; exact hj
        simp only [walkWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        rw [osajdaPresentation.act_lbl _ τ _ _ (hqRaw_w ⟨j, hj'⟩)]
        have hfw := D'.walkWord_faceWalk f hf (D'.M.φ d₀) ((faceOf_φ D'.M d₀).trans hd₀) (Lf - 1)
        have hget : (walkWord (osajdaPresentation.lbl (D'.rel f hf)) qRaw)[j]'(by
            rw [walkWord_length]; exact hj') =
            ((List.finRange (Lf - 1)).map fun i ↦ D'.lbl ((D'.M.φ ^ i.val) (D'.M.φ d₀)))[j]'(by
              simp only [List.length_map, List.length_finRange]; exact hj') := by
                dsimp only [qRaw]; simp only [hfw]
        simp only [walkWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk] at hget
        rw [hget, ← Equiv.Perm.mul_apply, ← pow_succ]
      obtain ⟨LW_new, hfull_new⟩ :=
        ladderWalk_splice_edge LW s j_seg hj_seg qRep hqRep_w hqRep_0 hqRep_end
      obtain ⟨LW_red, hred_new, hev_red⟩ := ladderWalk_reduce hx₀ hxₘ LW_new
      let X := Wsub.take c' ++ walkWord (osajdaCoverLbl (L.R s).k) qRep ++ Wsub.drop (c' + 1)
      have hfull_X : fullWord LW_new =
          (fullWord LW).take aW ++ X ++ (fullWord LW).drop (aW + lenW) := by
        have hpos_j : segPos LW s.castSucc + j_seg = aW + c' := by omega
        have htk : (fullWord LW).take (aW + c') = (fullWord LW).take aW ++ Wsub.take c' := by
          rw [List.take_add]; congr 1
          dsimp only [Wsub]
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have hdr : (fullWord LW).drop (aW + c' + 1) =
            Wsub.drop (c' + 1) ++ (fullWord LW).drop (aW + lenW) := by
          have h1 : (fullWord LW).drop aW = Wsub ++ (fullWord LW).drop (aW + lenW) := by
            rw [← List.drop_drop, List.take_append_drop]
          rw [show aW + c' + 1 = aW + (c' + 1) by omega, ← List.drop_drop, h1,
            List.drop_append_of_le_length (by omega)]
        rw [hfull_new, hpos_j, htk, hdr]
        simp only [X, List.append_assoc]
      have hbd''_X : D''.boundaryWord = X ++ invWord Psub := by
        rw [hbd'', hbd', ← hqRep_wd]
        dsimp only [u]
        have htk : (Wsub ++ invWord Psub).take c' = Wsub.take c' :=
          List.take_append_of_le_length (by omega)
        have hdr : (Wsub ++ invWord Psub).drop (c' + 1) = Wsub.drop (c' + 1) ++ invWord Psub :=
          List.drop_append_of_le_length (by omega)
        rw [htk, hdr]; simp only [X, List.append_assoc]
      have hconj_new : ∃ g' : FreeGroup OsajdaAlpha,
          evalWord D''.boundaryWord = g' * evalWord (fullWord LW_red ++ invWord p) * g'⁻¹ := by
        refine ⟨h_conj⁻¹, ?_⟩
        have h1 := hconj_repl X
        rw [← hfull_X, ← hbd''_X] at h1
        rw [evalWord_append, hev_red, ← evalWord_append, h1]
        group
      exact ih D''.numInteriorFaces (by omega) LW_red hred_new
        (Or.inr ⟨D'', le_rfl, hconj_new⟩)

/-- **Ladder Geodesic Decomposition**: any Cayley geodesic connecting endpoints of a minimal
`CutLadder m` decomposes into `m` consecutive subwalks of length `≥ 22 * ((L.R s).k + 2)` lifting
into `L.R s`. -/
theorem osajda_ladderGeodesicHyp : LadderGeodesicHyp := by
  intro m L x₀ xₘ hx₀ hxₘ p hgeo hp_eval
  obtain ⟨LW₀⟩ := exists_ladderWalk L hx₀ hxₘ
  obtain ⟨LW₁, hred₁, _⟩ := ladderWalk_reduce hx₀ hxₘ LW₀
  have hnull : osajdaPresentation.evalGroup (fullWord LW₁ ++ invWord p) = 1 := by
    rw [osajdaPresentation.evalGroup_append, osajdaPresentation.evalGroup_invWord]
    have hEq : osajdaPresentation.evalGroup (fullWord LW₁) = osajdaPresentation.evalGroup p :=
      mul_left_cancel ((fullWord_evalGroup LW₁).trans hp_eval.symm)
    rw [hEq, mul_inv_cancel]
  have hmem : evalWord (fullWord LW₁ ++ invWord p) ∈
      Subgroup.normalClosure osajdaPresentation.relatorWords :=
    (QuotientGroup.eq_one_iff _).mp hnull
  have hfin : ∃ LW_fin : LadderWalk L x₀ xₘ, fullWord LW_fin = p := by
    rcases exists_thetaDiagram_of_mem_normalClosure osajdaPresentation hmem with h1 | ⟨D, hD⟩
    · exact ladder_geodesic_aux L hx₀ hxₘ hgeo hp_eval 0 LW₁ hred₁ (Or.inl h1)
    · exact ladder_geodesic_aux L hx₀ hxₘ hgeo hp_eval D.numInteriorFaces LW₁ hred₁
        (Or.inr ⟨D, le_rfl, 1, by rw [hD]; simp⟩)
  obtain ⟨LW, hfull⟩ := hfin
  refine ⟨segPos LW, segPos_zero LW, ?_, ?_, fun s ↦ ?_⟩
  · rw [← fullWord_length LW, hfull]
  · intro s
    rw [segPos_succ LW s]
    have := ladderWalk_seg_len_ge LW hx₀ hxₘ s
    omega
  · have hlen_eq : segPos LW s.succ - segPos LW s.castSucc = LW.len s := by
      rw [segPos_succ LW s]; omega
    refine ⟨fun i ↦ LW.q s ⟨i.val, by omega⟩, fun i ↦ LW.hq s ⟨i.val, by omega⟩, ?_, ?_⟩
    · dsimp only
      simp only [Fin.val_zero]
      have h0 : (⟨0, by omega⟩ : Fin (LW.len s + 1)) = 0 := rfl
      rw [h0]
      by_cases hs0 : s.val = 0
      · have hsEq : s = ⟨0, by have := L.hm; omega⟩ := Fin.ext hs0
        have hcast0 : s.castSucc = 0 := Fin.ext (by simp [hs0])
        rw [hcast0, segPos_zero, List.take_zero, osajdaPresentation.evalGroup_nil, mul_one]
        rw [hsEq]; exact LW.hstart
      · have htk : p.take (segPos LW s.castSucc) = prefixFlat (segWord LW) s.val (by omega) := by
          rw [← hfull]; exact fullWord_take_segPos LW s.val (by omega)
        rw [htk]
        have hprev := fullWord_evalGroup_prefix LW (s.val - 1) (by omega)
        have hEq1 : prefixFlat (segWord LW) (s.val - 1 + 1) (by omega) =
            prefixFlat (segWord LW) s.val (by omega) :=
          prefixFlat_eq_of_eq (segWord LW) (by omega) (by omega) (by omega)
        rw [hEq1] at hprev
        rw [hprev]
        have hj := LW.hjoin (s.val - 1) (by omega)
        have hEq2 : (⟨s.val - 1 + 1, by omega⟩ : Fin m) = s := Fin.ext (by simp; omega)
        rw [hEq2] at hj
        exact hj.symm
    · have hwd : walkWord (osajdaCoverLbl (L.R s).k)
          (fun i : Fin ((segPos LW s.succ - segPos LW s.castSucc) + 1) ↦
            LW.q s ⟨i.val, by omega⟩) =
          segWord LW s := by
        refine List.ext_getElem (by rw [walkWord_length, segWord_length]; exact hlen_eq)
          fun i hi _ ↦ ?_
        simp only [segWord_def, walkWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        rfl
      rw [hwd, ← hfull, hlen_eq]
      exact (fullWord_slice_seg LW s).symm

/-- **Unconditional Haagerup Property** for `Group.OsajdaGroup`. -/
theorem osajdaGroup_hasHaagerupProperty : TauCeti.HasHaagerupProperty OsajdaGroup :=
  osajdaGroup_hasHaagerupProperty_of_hyp osajda_relatorInjectiveHyp
    osajda_relatorConvexHyp osajda_ladderGeodesicHyp

end LadderGeodesicProof

end Group
