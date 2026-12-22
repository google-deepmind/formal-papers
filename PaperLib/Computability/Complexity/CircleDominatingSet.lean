module

public import PaperLib.Computability.Complexity.ChordDiagram
public import PaperLib.Computability.Complexity.ThreeSAT

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryArithmetic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Dominating Set on Circle Graphs is NP-Complete

Textbook NP-completeness of **Dominating Set** restricted to circle graphs (`ChordDominatingSet` and
`CircleDominatingSet`), due to J. M. Keil (1993), formalized under standard Lean axioms.

Given a `3-SAT` instance `Φ` with `m > 0` clauses, we split each of the `n = 3 * m` literal
occurrences into a distinct slot variable `s < n` linked in cyclic implication clauses
`(¬x_s ∨ x_{nextSlot Φ s})` over each original variable's occurrence class. Every slot variable
then occurs exactly `3` times with a `(2, 1)` or `(1, 2)` polarity split, so assembling one
isolated `chordPathCoupledUnit` per slot together with a single global `chordForcedUnit` exiting-
chord dominator opposite `4 * m` pairwise disjoint clause chords yields a valid chord diagram
admitting a dominating set of size at most `9 * m + 1` if and only if `Φ` is satisfiable.

## Main definitions

* `PaperLib.Computability.satToChordDominatingSet`: polynomial-time reduction from canonical
  `3-SAT` (`Computability.threeSATLanguage`) to `ChordDominatingSet`.
* `PaperLib.Computability.chordToCircleDominatingSet`: polynomial-time reduction from
  `ChordDominatingSet` to `CircleDominatingSet`.

## Main results

* `PaperLib.Computability.satToChordDominatingSet_mem_iff`,
  `PaperLib.Computability.computableInPolyTime_satToChordDominatingSet`,
  `PaperLib.Computability.polyTimeReducible_sat_chordDominatingSet`: correctness and polynomial
  running time of `satToChordDominatingSet`.
* `PaperLib.Computability.chordDominatingSet_npHard`,
  `PaperLib.Computability.chordDominatingSet_npComplete`: `ChordDominatingSet` is NP-complete.
* `PaperLib.Computability.circleDominatingSet_npHard`,
  `PaperLib.Computability.circleDominatingSet_npComplete`: **Keil's Theorem (1993)** — Dominating
  Set on circle graphs is NP-complete.

## References

* J. M. Keil, *The complexity of domination problems in circle graphs*, Discrete Appl. Math. 42
  (1993), no. 1, 51–63, doi:10.1016/0166-218X(93)90178-Q.
-/

public section

namespace PaperLib.Computability

open _root_.Computability

/-! ### 1. Slot-cycle splitting for `ThreeSATInstance` -/

private def firstHit (N : ℕ) (P : ℕ → Bool) : ℕ :=
  ((List.range N).filter fun t ↦ !((List.range (t + 1)).any P)).length

private lemma firstHit_spec {N : ℕ} {P : ℕ → Bool} (h : ∃ t < N, P t = true) :
    firstHit N P < N ∧ P (firstHit N P) = true ∧ ∀ u < firstHit N P, P u = false := by
  classical
  let t₀ := Nat.find h
  have ht₀ : t₀ < N ∧ P t₀ = true := Nat.find_spec h
  have hmin : ∀ u < t₀, P u = false := fun u hu ↦
    Bool.eq_false_iff.mpr fun hPu ↦ Nat.find_min h hu ⟨by omega, hPu⟩
  have hflt : ((List.range N).filter fun t ↦ !((List.range (t + 1)).any P)) =
      (List.range N).filter fun t ↦ decide (t < t₀) := by
    refine List.filter_congr fun t _ ↦ ?_
    by_cases hlt : t < t₀
    · have hany : (List.range (t + 1)).any P = false :=
        List.any_eq_false.mpr fun u hu ↦ by
          have := List.mem_range.mp hu; simp [hmin u (by omega)]
      simp [hany, hlt]
    · have hany : (List.range (t + 1)).any P = true :=
        List.any_eq_true.mpr ⟨t₀, List.mem_range.mpr (by omega), ht₀.2⟩
      simp [hany, hlt]
  have hcnt : ((List.range N).filter fun t ↦ decide (t < t₀)).length = t₀ := by
    have hcnt_gen : ∀ K M : ℕ, M ≤ K →
        ((List.range K).filter fun t ↦ decide (t < M)).length = M := by
      intro K
      induction K with
      | zero => intro M hM; simp [Nat.le_zero.mp hM]
      | succ k ih =>
        intro M hM
        rcases eq_or_lt_of_le hM with rfl | hlt
        · rw [List.filter_eq_self.mpr fun t ht ↦ by simp [List.mem_range.mp ht], List.length_range]
        · rw [List.range_succ, List.filter_append, List.length_append]
          have hnot : ¬ (k < M) := by omega
          simp [hnot, ih M (by omega)]
    exact hcnt_gen N t₀ (by omega)
  have heq : firstHit N P = t₀ := by rw [firstHit, hflt, hcnt]
  rw [heq]
  exact ⟨ht₀.1, ht₀.2, hmin⟩

private def slotVar (Φ : ThreeSATInstance) (s : ℕ) : ℕ :=
  if s % 3 = 0 then clauseLit1Var Φ (s / 3)
  else if s % 3 = 1 then clauseLit2Var Φ (s / 3)
  else clauseLit3Var Φ (s / 3)

private def slotPol (Φ : ThreeSATInstance) (s : ℕ) : Bool :=
  if s % 3 = 0 then clauseLit1Pol Φ (s / 3)
  else if s % 3 = 1 then clauseLit2Pol Φ (s / 3)
  else clauseLit3Pol Φ (s / 3)

private lemma slotVar_lt {Φ : ThreeSATInstance} {s : ℕ} (hs : s < 3 * Φ.clauses.length) :
    slotVar Φ s < Φ.numVars := by
  have hj : s / 3 < Φ.clauses.length := by omega
  unfold slotVar
  split_ifs
  · rw [clauseLit1Var_of_lt hj]; exact (Φ.clauses[s / 3]'hj).1.1.isLt
  · rw [clauseLit2Var_of_lt hj]; exact (Φ.clauses[s / 3]'hj).2.1.1.isLt
  · rw [clauseLit3Var_of_lt hj]; exact (Φ.clauses[s / 3]'hj).2.2.1.isLt

private lemma clause_satisfies_iff_slot {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) (τ : Fin Φ.numVars → Bool) :
    (Φ.clauses[j]'hj).Satisfies τ ↔
      ∃ (r : ℕ) (hr : r < 3),
        τ ⟨slotVar Φ (3 * j + r), slotVar_lt (by omega)⟩ = slotPol Φ (3 * j + r) := by
  have h0 : (3 * j + 0) / 3 = j ∧ (3 * j + 0) % 3 = 0 := by omega
  have h1 : (3 * j + 1) / 3 = j ∧ (3 * j + 1) % 3 = 1 := by omega
  have h2 : (3 * j + 2) / 3 = j ∧ (3 * j + 2) % 3 = 2 := by omega
  rw [ThreeSATClause.satisfies_iff]
  constructor
  · rintro (h | h | h)
    · refine ⟨0, by omega, ?_⟩
      simpa [slotVar, slotPol, h0.1, h0.2, clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj] using h
    · refine ⟨1, by omega, ?_⟩
      simpa [slotVar, slotPol, h1.1, h1.2, clauseLit2Var_of_lt hj, clauseLit2Pol_of_lt hj] using h
    · refine ⟨2, by omega, ?_⟩
      simpa [slotVar, slotPol, h2.1, h2.2, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj] using h
  · rintro ⟨r, hr, hsat⟩
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr3 with rfl | rfl | rfl
    · left
      simpa [slotVar, slotPol, h0.1, h0.2, clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj]
        using hsat
    · right; left
      simpa [slotVar, slotPol, h1.1, h1.2, clauseLit2Var_of_lt hj, clauseLit2Pol_of_lt hj]
        using hsat
    · right; right
      simpa [slotVar, slotPol, h2.1, h2.2, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj]
        using hsat

private def nextSlotStep (Φ : ThreeSATInstance) (s : ℕ) : ℕ :=
  let n := 3 * Φ.clauses.length
  firstHit n fun t ↦ decide (slotVar Φ ((s + 1 + t) % n) = slotVar Φ s)

private def nextSlot (Φ : ThreeSATInstance) (s : ℕ) : ℕ :=
  let n := 3 * Φ.clauses.length
  (s + 1 + nextSlotStep Φ s) % n

private def prevSlot (Φ : ThreeSATInstance) (w : ℕ) : ℕ :=
  let n := 3 * Φ.clauses.length
  firstHit n fun s ↦ decide (nextSlot Φ s = w)

private lemma nextSlotStep_spec {Φ : ThreeSATInstance} {s : ℕ}
    (hs : s < 3 * Φ.clauses.length) :
    let n := 3 * Φ.clauses.length
    nextSlotStep Φ s < n ∧
    slotVar Φ (nextSlot Φ s) = slotVar Φ s ∧
    ∀ u < nextSlotStep Φ s, slotVar Φ ((s + 1 + u) % n) ≠ slotVar Φ s := by
  set n := 3 * Φ.clauses.length
  have hn : 0 < n := by omega
  have hex : ∃ t < n, decide (slotVar Φ ((s + 1 + t) % n) = slotVar Φ s) = true := by
    refine ⟨n - 1, by omega, ?_⟩
    have hmod : (s + 1 + (n - 1)) % n = s := by
      rw [show s + 1 + (n - 1) = s + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    simp [hmod]
  obtain ⟨hlt, hhit, hmin⟩ := firstHit_spec hex
  refine ⟨hlt, of_decide_eq_true hhit, fun u hu heq ↦ ?_⟩
  have hfu := hmin u hu
  rw [decide_eq_true heq] at hfu
  exact Bool.noConfusion hfu

private lemma nextSlot_lt {Φ : ThreeSATInstance} {s : ℕ} (hs : s < 3 * Φ.clauses.length) :
    nextSlot Φ s < 3 * Φ.clauses.length :=
  Nat.mod_lt _ (by omega)

private lemma nextSlot_inj {Φ : ThreeSATInstance} {s₁ s₂ : ℕ}
    (hs₁ : s₁ < 3 * Φ.clauses.length) (hs₂ : s₂ < 3 * Φ.clauses.length)
    (heq : nextSlot Φ s₁ = nextSlot Φ s₂) : s₁ = s₂ := by
  set n := 3 * Φ.clauses.length
  by_contra hne
  obtain ⟨ht₁, hv₁, hm₁⟩ := nextSlotStep_spec hs₁
  obtain ⟨ht₂, hv₂, hm₂⟩ := nextSlotStep_spec hs₂
  have hveq : slotVar Φ s₁ = slotVar Φ s₂ := by rw [← hv₁, heq, hv₂]
  have hd_eq (a b d : ℕ) (ha : a < n) (hb : b < n) (hd : d ≤ n)
      (h : (a + d) % n = (b + d) % n) : a = b := by
    by_cases h1 : a + d < n <;> by_cases h2 : b + d < n
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt h2] at h; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  have hstep : ∀ (a b : ℕ), a < n → b < n → a ≠ b →
      nextSlotStep Φ a < nextSlotStep Φ b →
      nextSlot Φ a = nextSlot Φ b → slotVar Φ a = slotVar Φ b →
      (∀ u < nextSlotStep Φ b, slotVar Φ ((b + 1 + u) % n) ≠ slotVar Φ b) → False := by
    intro a b ha hb _ hlt hab hvb hmb
    have hta := (nextSlotStep_spec ha).1
    have htb := (nextSlotStep_spec hb).1
    let u := nextSlotStep Φ b - nextSlotStep Φ a - 1
    have hu : u < nextSlotStep Φ b := by omega
    have hmod_eq : ((b + 1 + u) % n + (1 + nextSlotStep Φ a)) % n =
        (a + (1 + nextSlotStep Φ a)) % n := by
      calc ((b + 1 + u) % n + (1 + nextSlotStep Φ a)) % n
          = (b + 1 + u + (1 + nextSlotStep Φ a)) % n := Nat.mod_add_mod _ _ _
        _ = (b + 1 + nextSlotStep Φ b) % n := by congr 1; omega
        _ = (a + 1 + nextSlotStep Φ a) % n := hab.symm
        _ = (a + (1 + nextSlotStep Φ a)) % n := by congr 1; omega
    have hhit : (b + 1 + u) % n = a :=
      hd_eq _ _ (1 + nextSlotStep Φ a) (Nat.mod_lt _ (by omega)) ha (by omega) hmod_eq
    exact hmb u hu (by rw [hhit, hvb])
  rcases lt_trichotomy (nextSlotStep Φ s₁) (nextSlotStep Φ s₂) with hlt | he | hgt
  · exact hstep s₁ s₂ hs₁ hs₂ hne hlt heq hveq hm₂
  · apply hne
    have hmod : (s₁ + (1 + nextSlotStep Φ s₁)) % n = (s₂ + (1 + nextSlotStep Φ s₁)) % n := by
      have : nextSlot Φ s₁ = nextSlot Φ s₂ := heq
      dsimp [nextSlot] at this
      rw [← he] at this
      simpa [Nat.add_assoc] using this
    exact hd_eq s₁ s₂ (1 + nextSlotStep Φ s₁) hs₁ hs₂ (by omega) hmod
  · exact hstep s₂ s₁ hs₂ hs₁ (Ne.symm hne) hgt heq.symm hveq.symm hm₁

private lemma nextSlot_surj {Φ : ThreeSATInstance} {w : ℕ} (hw : w < 3 * Φ.clauses.length) :
    ∃ s < 3 * Φ.clauses.length, nextSlot Φ s = w := by
  set n := 3 * Φ.clauses.length
  let f : Fin n → Fin n := fun s ↦ ⟨nextSlot Φ s.val, nextSlot_lt s.isLt⟩
  have hinj : Function.Injective f := fun a b h ↦
    Fin.ext (nextSlot_inj a.isLt b.isLt (congrArg Fin.val h))
  obtain ⟨s, hs⟩ := Finite.injective_iff_surjective.mp hinj ⟨w, hw⟩
  exact ⟨s.val, s.isLt, congrArg Fin.val hs⟩

private lemma prevSlot_spec {Φ : ThreeSATInstance} {w : ℕ} (hw : w < 3 * Φ.clauses.length) :
    prevSlot Φ w < 3 * Φ.clauses.length ∧ nextSlot Φ (prevSlot Φ w) = w := by
  obtain ⟨s, hs, hsw⟩ := nextSlot_surj hw
  have hex : ∃ t < 3 * Φ.clauses.length, decide (nextSlot Φ t = w) = true :=
    ⟨s, hs, decide_eq_true hsw⟩
  obtain ⟨hlt, hhit, _⟩ := firstHit_spec hex
  exact ⟨hlt, of_decide_eq_true hhit⟩

private lemma prevSlot_nextSlot {Φ : ThreeSATInstance} {s : ℕ} (hs : s < 3 * Φ.clauses.length) :
    prevSlot Φ (nextSlot Φ s) = s := by
  obtain ⟨hlt, heq⟩ := prevSlot_spec (nextSlot_lt hs)
  exact nextSlot_inj hlt hs heq

private lemma const_of_imp_nextSlot {Φ : ThreeSATInstance} {σ : ℕ → Bool}
    (himp : ∀ s < 3 * Φ.clauses.length, σ s = true → σ (nextSlot Φ s) = true) :
    ∀ s₁ < 3 * Φ.clauses.length, ∀ s₂ < 3 * Φ.clauses.length,
      slotVar Φ s₁ = slotVar Φ s₂ → σ s₁ = σ s₂ := by
  set n := 3 * Φ.clauses.length
  have hreach : ∀ d < n, ∀ s₁ < n, ∀ s₂ < n,
      (s₂ + n - s₁) % n = d → slotVar Φ s₁ = slotVar Φ s₂ → σ s₁ = true → σ s₂ = true := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd s₁ hs₁ s₂ hs₂ hdist hveq hσ₁
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · have heq : s₁ = s₂ := by
          by_cases hle : s₁ ≤ s₂
          · rw [show s₂ + n - s₁ = (s₂ - s₁) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hdist; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hdist; omega
        rwa [← heq]
      · have hne : s₁ ≠ s₂ := by
          rintro rfl
          rw [show s₁ + n - s₁ = n by omega, Nat.mod_self] at hdist; omega
        have hstep_mod : (s₁ + d) % n = s₂ := by
          by_cases hle : s₁ ≤ s₂
          · rw [show s₂ + n - s₁ = (s₂ - s₁) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hdist
            rw [← hdist, show s₁ + (s₂ - s₁) = s₂ by omega, Nat.mod_eq_of_lt hs₂]
          · rw [Nat.mod_eq_of_lt (by omega)] at hdist
            rw [← hdist, show s₁ + (s₂ + n - s₁) = s₂ + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hs₂]
        obtain ⟨ht, hv, hmin⟩ := nextSlotStep_spec hs₁
        have hle_t : nextSlotStep Φ s₁ ≤ d - 1 := by
          by_contra hgt
          have hu : d - 1 < nextSlotStep Φ s₁ := by omega
          have hmod : (s₁ + 1 + (d - 1)) % n = s₂ := by
            rw [show s₁ + 1 + (d - 1) = s₁ + d by omega]; exact hstep_mod
          exact hmin (d - 1) hu (by rw [hmod, hveq])
        let s' := nextSlot Φ s₁
        have hs' : s' < n := nextSlot_lt hs₁
        let d' := (s₂ + n - s') % n
        have hd'_eq : d' = d - (1 + nextSlotStep Φ s₁) := by
          have hadd : (s' + (d - (1 + nextSlotStep Φ s₁))) % n = s₂ := by
            calc (s' + (d - (1 + nextSlotStep Φ s₁))) % n
                = ((s₁ + 1 + nextSlotStep Φ s₁) % n + (d - (1 + nextSlotStep Φ s₁))) % n := rfl
              _ = (s₁ + 1 + nextSlotStep Φ s₁ + (d - (1 + nextSlotStep Φ s₁))) % n :=
                  Nat.mod_add_mod _ _ _
              _ = (s₁ + d) % n := by congr 1; omega
              _ = s₂ := hstep_mod
          set r := d - (1 + nextSlotStep Φ s₁)
          have hr : r < n := by omega
          by_cases hle : s' + r < n
          · rw [Nat.mod_eq_of_lt hle] at hadd
            dsimp [d']
            rw [show s₂ + n - s' = r + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd
            dsimp [d']
            rw [show s₂ + n - s' = r by omega, Nat.mod_eq_of_lt hr]
        exact ih d' (by omega) (by omega) s' hs' s₂ hs₂ rfl (hv.trans hveq) (himp s₁ hs₁ hσ₁)
  intro s₁ hs₁ s₂ hs₂ hveq
  have h12 : σ s₁ = true → σ s₂ = true :=
    hreach _ (Nat.mod_lt _ (by omega)) s₁ hs₁ s₂ hs₂ rfl hveq
  have h21 : σ s₂ = true → σ s₁ = true :=
    hreach _ (Nat.mod_lt _ (by omega)) s₂ hs₂ s₁ hs₁ rfl hveq.symm
  cases h1 : σ s₁ <;> cases h2 : σ s₂
  · rfl
  · exact absurd (h21 h2) (by simp [h1])
  · exact absurd (h12 h1) (by simp [h2])
  · rfl

/-! ### 2. Chord-diagram reduction `satToChordDominatingSet` -/

private def occRight (n j r : ℕ) : ℕ := 100 * n + 20 + 10 * j + 2 * (r + 1)

private def clauseChord (n j : ℕ) : ℕ × ℕ :=
  (100 * n + 20 + 10 * j, 100 * n + 20 + 10 * j + 9)

private def slotChords (Φ : ThreeSATInstance) (s : ℕ) : List (ℕ × ℕ) :=
  let m := Φ.clauses.length
  let n := 3 * m
  let rOrig := occRight n (s / 3) (s % 3)
  let rPos := occRight n (m + prevSlot Φ s) 1
  let rNeg := occRight n (m + s) 0
  if slotPol Φ s then chordPathCoupledUnit (100 * s) rOrig rPos rNeg
  else chordPathCoupledUnit (100 * s) rOrig rNeg rPos

private def threeSATMain (Φ : ThreeSATInstance) : ChordDominatingSetInstance :=
  let m := Φ.clauses.length
  let n := 3 * m
  ⟨⟨((List.range n).flatMap (slotChords Φ)) ++
      chordForcedUnit (100 * n) (100 * n + 20 + 40 * m + 4) ++
      ((List.range (4 * m)).map (clauseChord n))⟩,
    9 * m + 1⟩

/-- Polynomial-time reduction from canonical `3-SAT` (`Computability.ThreeSATInstance`) to
`ChordDominatingSet`. -/
def satToChordDominatingSet (Φ : ThreeSATInstance) : ChordDominatingSetInstance :=
  if Φ.clauses.length = 0 then chordDSYes else threeSATMain Φ

/-! ### 3. Exact correctness of `satToChordDominatingSet` -/

private lemma occRight_inj {n j₁ r₁ j₂ r₂ : ℕ} (hr₁ : r₁ < 3) (hr₂ : r₂ < 3)
    (heq : occRight n j₁ r₁ = occRight n j₂ r₂) : j₁ = j₂ ∧ r₁ = r₂ := by
  dsimp [occRight] at heq; omega

private lemma slotChords_length (Φ : ThreeSATInstance) (s : ℕ) :
    (slotChords Φ s).length = 12 := by
  unfold slotChords; split_ifs <;> rfl

private lemma flatMap_range_12_length {α : Type*} (f : ℕ → List α)
    (h12 : ∀ s, (f s).length = 12) (n : ℕ) :
    ((List.range n).flatMap f).length = 12 * n := by
  rw [List.length_flatMap]; simp [h12, Nat.mul_comm]

private lemma flatMap_range_12_getElem {α : Type*} (f : ℕ → List α)
    (h12 : ∀ s, (f s).length = 12) (n : ℕ) {s t : ℕ} (hs : s < n) (ht : t < 12) :
    ((List.range n).flatMap f)[12 * s + t]'(by
      rw [flatMap_range_12_length f h12]; omega) = (f s)[t]'(by rw [h12]; exact ht) := by
  induction n with
  | zero => omega
  | succ k ih =>
    have hlen : ((List.range k).flatMap f).length = 12 * k := flatMap_range_12_length f h12 k
    conv_lhs =>
      arg 1
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    by_cases hsk : s < k
    · rw [List.getElem_append_left (by omega)]
      exact ih hsk
    · have rfl_s : s = k := by omega
      subst rfl_s
      rw [List.getElem_append_right (by omega)]
      congr 1; omega

private lemma slotChords_props {Φ : ThreeSATInstance} {s : ℕ}
    (hs : s < 3 * Φ.clauses.length) :
    let m := Φ.clauses.length
    let n := 3 * m
    let rOrig := occRight n (s / 3) (s % 3)
    let rPos := occRight n (m + prevSlot Φ s) 1
    let rNeg := occRight n (m + s) 0
    (∀ c ∈ slotChords Φ s, c.1 < c.2 ∧ 100 * s < c.1 ∧ c.1 < 100 * s + 80 ∧
      (c.2 < 100 * s + 80 ∨ c.2 = rOrig ∨ c.2 = rPos ∨ c.2 = rNeg)) ∧
    ((slotChords Φ s).flatMap fun c ↦ [c.1, c.2]).Nodup := by
  set m := Φ.clauses.length; set n := 3 * m
  set rOrig := occRight n (s / 3) (s % 3)
  set rPos := occRight n (m + prevSlot Φ s) 1
  set rNeg := occRight n (m + s) 0
  have hp_lt := (prevSlot_spec hs).1
  have h1 : 100 * s + 80 ≤ rOrig := by dsimp [rOrig, occRight]; omega
  have h2 : 100 * s + 80 ≤ rPos := by dsimp [rPos, occRight]; omega
  have h3 : 100 * s + 80 ≤ rNeg := by dsimp [rNeg, occRight]; omega
  have h12 : rOrig ≠ rPos := fun h ↦ by
    have := (occRight_inj (by omega) (by omega) h).1; omega
  have h13 : rOrig ≠ rNeg := fun h ↦ by
    have := (occRight_inj (by omega) (by omega) h).1; omega
  have h23 : rPos ≠ rNeg := fun h ↦ by
    have := (occRight_inj (by omega) (by omega) h).2; omega
  unfold slotChords
  split_ifs
  · exact chordPathCoupledUnit_props h1 h2 h3 h12 h13 h23
  · obtain ⟨hg, hnd⟩ := chordPathCoupledUnit_props h1 h3 h2 h13 h12 (Ne.symm h23)
    exact ⟨fun c hc ↦ let ⟨a, b, c', d⟩ := hg c hc
      ⟨a, b, c', d.imp_right fun h ↦ h.imp_right Or.symm⟩, hnd⟩

private lemma slotExit_inj {Φ : ThreeSATInstance} {s₁ s₂ : ℕ}
    (hs₁ : s₁ < 3 * Φ.clauses.length) (hs₂ : s₂ < 3 * Φ.clauses.length) {x : ℕ}
    (h1 : x = occRight (3 * Φ.clauses.length) (s₁ / 3) (s₁ % 3) ∨
          x = occRight (3 * Φ.clauses.length) (Φ.clauses.length + prevSlot Φ s₁) 1 ∨
          x = occRight (3 * Φ.clauses.length) (Φ.clauses.length + s₁) 0)
    (h2 : x = occRight (3 * Φ.clauses.length) (s₂ / 3) (s₂ % 3) ∨
          x = occRight (3 * Φ.clauses.length) (Φ.clauses.length + prevSlot Φ s₂) 1 ∨
          x = occRight (3 * Φ.clauses.length) (Φ.clauses.length + s₂) 0) :
    s₁ = s₂ := by
  set m := Φ.clauses.length
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with heq | heq | heq
  · obtain ⟨hq, hr⟩ := occRight_inj (by omega) (by omega) heq; omega
  · have := (occRight_inj (by omega) (by omega) heq).1; omega
  · have := (occRight_inj (by omega) (by omega) heq).1; omega
  · have := (occRight_inj (by omega) (by omega) heq).1; omega
  · have hq := (occRight_inj (by omega) (by omega) heq).1
    have hp : prevSlot Φ s₁ = prevSlot Φ s₂ := by omega
    rw [← (prevSlot_spec hs₁).2, hp, (prevSlot_spec hs₂).2]
  · have := (occRight_inj (by omega) (by omega) heq).2; omega
  · have := (occRight_inj (by omega) (by omega) heq).1; omega
  · have := (occRight_inj (by omega) (by omega) heq).2; omega
  · have := (occRight_inj (by omega) (by omega) heq).1; omega

private lemma threeSATMain_wellFormed {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length) :
    (threeSATMain Φ).diagram.WellFormed := by
  set m := Φ.clauses.length; set n := 3 * m; set rDom := 100 * n + 20 + 40 * m + 4
  let vList := (List.range n).flatMap (slotChords Φ)
  let gList := chordForcedUnit (100 * n) rDom
  let cList := (List.range (4 * m)).map (clauseChord n)
  have hExitInfo {s x : ℕ} (hs : s < n)
      (hx : x = occRight n (s / 3) (s % 3) ∨ x = occRight n (m + prevSlot Φ s) 1 ∨
            x = occRight n (m + s) 0) :
      100 * n + 20 < x ∧ x < 100 * n + 20 + 40 * m ∧
      (x - (100 * n + 20)) % 10 ≠ 0 ∧ (x - (100 * n + 20)) % 10 ≠ 9 := by
    have hp := (prevSlot_spec hs).1
    rcases hx with rfl | rfl | rfl <;> dsimp [occRight] <;> omega
  have hndV : (vList.flatMap fun c ↦ [c.1, c.2]).Nodup := by
    have hfl : (vList.flatMap fun c ↦ [c.1, c.2]) =
        (List.range n).flatMap fun s ↦ (slotChords Φ s).flatMap fun c ↦ [c.1, c.2] := by
      dsimp [vList]
      induction List.range n with
      | nil => rfl
      | cons _ _ ih => simp [List.flatMap_cons, List.flatMap_append, ih]
    rw [hfl]
    refine List.nodup_flatMap.mpr ⟨fun s hs ↦ (slotChords_props (List.mem_range.mp hs)).2,
      List.nodup_range.imp_of_mem fun {s₁ s₂} hs₁ hs₂ hne ↦
        List.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
    obtain ⟨c₁, hc₁, hxc₁⟩ := List.mem_flatMap.mp hx₁
    obtain ⟨c₂, hc₂, hxc₂⟩ := List.mem_flatMap.mp hx₂
    have h1 := List.mem_range.mp hs₁; have h2 := List.mem_range.mp hs₂
    have hg₁ := (slotChords_props h1).1 c₁ hc₁
    have hg₂ := (slotChords_props h2).1 c₂ hc₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxc₁ hxc₂
    rcases hxc₁ with rfl | rfl <;> rcases hxc₂ with he | he
    · omega
    · rcases hg₂.2.2.2 with _ | hE
      · omega
      · have := (hExitInfo h2 hE).1; omega
    · rcases hg₁.2.2.2 with _ | hE
      · omega
      · have := (hExitInfo h1 hE).1; omega
    · rcases hg₁.2.2.2 with _ | hE₁ <;> rcases hg₂.2.2.2 with _ | hE₂
      · omega
      · have := (hExitInfo h2 hE₂).1; omega
      · have := (hExitInfo h1 hE₁).1; omega
      · exact hne (slotExit_inj h1 h2 hE₁ (he ▸ hE₂))
  have hgp := chordForcedUnit_props (b := 100 * n) (R := rDom) (by dsimp [rDom]; omega)
  have hndC : (cList.flatMap fun c ↦ [c.1, c.2]).Nodup := by
    dsimp [cList]; rw [List.flatMap_map]
    refine List.nodup_flatMap.mpr ⟨fun j _ ↦ by simp [clauseChord],
      List.nodup_range.imp fun {j₁ j₂} hne ↦ List.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, clauseChord] at hx₁ hx₂; omega
  have hVvals (x : ℕ) (hx : x ∈ vList.flatMap fun c ↦ [c.1, c.2]) :
      x < 100 * n ∨
        (100 * n + 20 < x ∧ x < 100 * n + 20 + 40 * m ∧
         (x - (100 * n + 20)) % 10 ≠ 0 ∧ (x - (100 * n + 20)) % 10 ≠ 9) := by
    obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp hx
    obtain ⟨s, hs, hcs⟩ := List.mem_flatMap.mp hc
    have hsl := List.mem_range.mp hs; have hg := (slotChords_props hsl).1 c hcs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxc
    rcases hxc with rfl | rfl
    · exact .inl (by omega)
    · exact hg.2.2.2.elim (fun _ ↦ .inl (by omega)) (fun hE ↦ .inr (hExitInfo hsl hE))
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · change c ∈ vList ++ gList ++ cList at hc
    simp only [List.mem_append] at hc
    rcases hc with (hcV | hcG) | hcC
    · obtain ⟨s, hs, hcs⟩ := List.mem_flatMap.mp hcV
      exact ((slotChords_props (List.mem_range.mp hs)).1 c hcs).1
    · exact (hgp.1 c hcG).1
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hcC; dsimp [clauseChord]; omega
  · have hg_eq : chordForcedUnit (100 * n) rDom =
        [(100 * n + 1, 100 * n + 7), (100 * n + 2, 100 * n + 6), (100 * n + 4, rDom)] := rfl
    change ((vList ++ gList ++ cList).flatMap fun c ↦ [c.1, c.2]).Nodup
    rw [List.flatMap_append, List.flatMap_append]
    refine (hndV.append hgp.2 fun x hxV hxG ↦ ?_).append hndC fun x hxVG hxC ↦ ?_
    · rw [hg_eq] at hxG
      simp only [List.flatMap_cons, List.flatMap_nil, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false] at hxG
      rcases hVvals x hxV with _ | ⟨_, _, _, _⟩ <;> (dsimp [rDom] at hxG; omega)
    · obtain ⟨c, hcC, hxc⟩ := List.mem_flatMap.mp hxC
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hcC
      have hjL := List.mem_range.mp hj
      simp only [List.mem_cons, List.not_mem_nil, or_false, clauseChord] at hxc
      rcases List.mem_append.mp hxVG with hxV | hxG
      · rcases hVvals x hxV with _ | ⟨_, _, h0, h9⟩
        · omega
        · rcases hxc with rfl | rfl <;> omega
      · rw [hg_eq] at hxG
        simp only [List.flatMap_cons, List.flatMap_nil, List.mem_cons,
          List.mem_append, List.not_mem_nil, or_false] at hxG
        dsimp [rDom] at hxG; omega

private lemma slotChords_eq_true (Φ : ThreeSATInstance) (s : ℕ) (h : slotPol Φ s = true) :
    slotChords Φ s = chordPathCoupledUnit (100 * s)
      (occRight (3 * Φ.clauses.length) (s / 3) (s % 3))
      (occRight (3 * Φ.clauses.length) (Φ.clauses.length + prevSlot Φ s) 1)
      (occRight (3 * Φ.clauses.length) (Φ.clauses.length + s) 0) := by
  simp [slotChords, h]

private lemma slotChords_eq_false (Φ : ThreeSATInstance) (s : ℕ) (h : slotPol Φ s = false) :
    slotChords Φ s = chordPathCoupledUnit (100 * s)
      (occRight (3 * Φ.clauses.length) (s / 3) (s % 3))
      (occRight (3 * Φ.clauses.length) (Φ.clauses.length + s) 0)
      (occRight (3 * Φ.clauses.length) (Φ.clauses.length + prevSlot Φ s) 1) := by
  simp [slotChords, h]

private lemma chordPathCoupledUnit_snd_of_ge (b R₁ R₂ Rm : ℕ)
    (h1 : b + 80 ≤ R₁) (h2 : b + 80 ≤ R₂) (h3 : b + 80 ≤ Rm) (t : Fin 12)
    (hE : ((chordPathCoupledUnit b R₁ R₂ Rm)[t.val]).2 = R₁ ∨
          ((chordPathCoupledUnit b R₁ R₂ Rm)[t.val]).2 = R₂ ∨
          ((chordPathCoupledUnit b R₁ R₂ Rm)[t.val]).2 = Rm) :
    (t.val = 3 ∧ ((chordPathCoupledUnit b R₁ R₂ Rm)[t.val]).2 = R₁) ∨
    (t.val = 10 ∧ ((chordPathCoupledUnit b R₁ R₂ Rm)[t.val]).2 = R₂) ∨
    (t.val = 11 ∧ ((chordPathCoupledUnit b R₁ R₂ Rm)[t.val]).2 = Rm) := by
  rcases t with ⟨k, hk⟩
  have hpc : chordPathCoupledUnit b R₁ R₂ Rm =
      [(b + 2, b + 26), (b + 4, b + 24), (b + 12, b + 30), (b + 16, R₁),
       (b + 28, b + 36), (b + 34, b + 42), (b + 40, b + 48), (b + 46, b + 58),
       (b + 50, b + 74), (b + 52, b + 72), (b + 56, R₂), (b + 66, Rm)] := rfl
  simp only [hpc] at hE ⊢
  interval_cases k <;>
    first
    | exact .inl ⟨rfl, rfl⟩
    | exact .inr (.inl ⟨rfl, rfl⟩)
    | exact .inr (.inr ⟨rfl, rfl⟩)
    | (rcases hE with h | h | h <;> simp at h <;> omega)

private lemma slotChords_snd_exits {Φ : ThreeSATInstance} {s : ℕ}
    (t : Fin 12) :
    let m := Φ.clauses.length; let n := 3 * m
    let rOrig := occRight n (s / 3) (s % 3)
    let rPos := occRight n (m + prevSlot Φ s) 1
    let rNeg := occRight n (m + s) 0
    (((slotChords Φ s)[t.val]'(by rw [slotChords_length]; exact t.isLt)).2 = rOrig ∨
     ((slotChords Φ s)[t.val]'(by rw [slotChords_length]; exact t.isLt)).2 = rPos ∨
     ((slotChords Φ s)[t.val]'(by rw [slotChords_length]; exact t.isLt)).2 = rNeg) →
    (s < n →
      (t.val = 3 ∧ ((slotChords Φ s)[t.val]'(by rw [slotChords_length]; exact t.isLt)).2 = rOrig) ∨
      (t.val = 10 ∧ ((slotChords Φ s)[t.val]'(by rw [slotChords_length]; exact t.isLt)).2 =
        if slotPol Φ s then rPos else rNeg) ∨
      (t.val = 11 ∧ ((slotChords Φ s)[t.val]'(by rw [slotChords_length]; exact t.isLt)).2 =
        if slotPol Φ s then rNeg else rPos)) := by
  intro m n rOrig rPos rNeg hE hs
  have hp := (prevSlot_spec hs).1
  by_cases hpol : slotPol Φ s = true
  · have hget : (slotChords Φ s)[t.val]'(by rw [slotChords_length]; exact t.isLt) =
        (chordPathCoupledUnit (100 * s) rOrig rPos rNeg)[t.val] := by
      simp [slotChords_eq_true Φ s hpol, rOrig, rPos, rNeg, m, n]
    simp only [hget, hpol, ↓reduceIte] at hE ⊢
    exact chordPathCoupledUnit_snd_of_ge (100 * s) rOrig rPos rNeg
      (by dsimp [rOrig, occRight]; omega) (by dsimp [rPos, occRight]; omega)
      (by dsimp [rNeg, occRight]; omega) t hE
  · have hpf : slotPol Φ s = false := Bool.eq_false_iff.mpr hpol
    have hget : (slotChords Φ s)[t.val]'(by rw [slotChords_length]; exact t.isLt) =
        (chordPathCoupledUnit (100 * s) rOrig rNeg rPos)[t.val] := by
      simp [slotChords_eq_false Φ s hpf, rOrig, rPos, rNeg, m, n]
    simp only [hget, hpf, Bool.false_eq_true, ↓reduceIte] at hE ⊢
    exact chordPathCoupledUnit_snd_of_ge (100 * s) rOrig rNeg rPos
      (by dsimp [rOrig, occRight]; omega) (by dsimp [rNeg, occRight]; omega)
      (by dsimp [rPos, occRight]; omega) t
      (hE.imp_right Or.symm)

/-- Exact correctness of `satToChordDominatingSet`:
`satToChordDominatingSet Φ ∈ ChordDominatingSet ↔ Φ ∈ threeSATLanguage`. -/
theorem satToChordDominatingSet_mem_iff (Φ : ThreeSATInstance) :
    satToChordDominatingSet Φ ∈ ChordDominatingSet ↔ Φ ∈ threeSATLanguage := by
  classical
  by_cases hm0 : Φ.clauses.length = 0
  · have hnil : Φ.clauses = [] := List.eq_nil_of_length_eq_zero hm0
    simp only [satToChordDominatingSet, hm0, ↓reduceIte, chordDSYes_mem,
      mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff, true_iff]
    exact ⟨fun _ ↦ false, fun c hc ↦ by simp [hnil] at hc⟩
  · have hm : 0 < Φ.clauses.length := Nat.pos_of_ne_zero hm0
    set m := Φ.clauses.length; set n := 3 * m; set rDom := 100 * n + 20 + 40 * m + 4
    let vList := (List.range n).flatMap (slotChords Φ)
    let gList := chordForcedUnit (100 * n) rDom
    let cList := (List.range (4 * m)).map (clauseChord n)
    let D : ChordDiagram := ⟨vList ++ gList ++ cList⟩
    have hred : satToChordDominatingSet Φ = ⟨D, 9 * m + 1⟩ := by
      have hm0' : Φ.clauses.length ≠ 0 := hm0
      simp only [satToChordDominatingSet, hm0', ↓reduceIte]; rfl
    rw [hred, mem_chordDominatingSet_iff, mem_threeSATLanguage_iff]
    have hvlen : vList.length = 12 * n :=
      flatMap_range_12_length (slotChords Φ) (slotChords_length Φ) n
    have hglen : gList.length = 3 := rfl
    have hDlen : D.chords.length = 12 * n + 3 + 4 * m := by
      change (vList ++ gList ++ cList).length = _
      simp [hvlen, hglen, cList]; omega
    have hwf : D.WellFormed := threeSATMain_wellFormed hm
    have hbud : 9 * m + 1 ≤ D.chords.length := by omega
    simp only [hwf, hbud, true_and]
    have hV_slice (s : Fin n) (t : Fin 12) :
        D.chords[12 * s.val + t.val]'(by omega) =
          (slotChords Φ s.val)[t.val]'(by rw [slotChords_length]; exact t.isLt) := by
      change ((vList ++ gList) ++ cList)[12 * s.val + t.val]'_ = _
      rw [List.getElem_append_left (by rw [List.length_append]; omega),
        List.getElem_append_left (by omega)]
      exact flatMap_range_12_getElem (slotChords Φ) (slotChords_length Φ) n s.isLt t.isLt
    have hG_slice (t : Fin 3) : D.chords[12 * n + t.val]'(by omega) = gList[t.val] := by
      change ((vList ++ gList) ++ cList)[12 * n + t.val]'_ = _
      rw [List.getElem_append_left (by rw [List.length_append, hvlen, hglen]; omega),
        List.getElem_append_right (by omega)]
      congr 1; omega
    have hC_slice (j : Fin (4 * m)) :
        D.chords[12 * n + 3 + j.val]'(hDlen ▸ Nat.add_lt_add_left j.isLt (12 * n + 3)) =
          clauseChord n j.val := by
      change ((vList ++ gList) ++ cList)[12 * n + 3 + j.val]'_ = _
      have hvl : (vList ++ gList).length = 12 * n + 3 := by simp [hvlen, hglen]
      rw [List.getElem_append_right (by omega)]
      simp [hvl, cList]
    have hclassify (k : Fin D.chords.length) :
        (∃ (s : Fin n) (t : Fin 12), k.val = 12 * s.val + t.val ∧
          D.chords[k.val] =
            (slotChords Φ s.val)[t.val]'(by rw [slotChords_length]; exact t.isLt)) ∨
        (∃ t : Fin 3, k.val = 12 * n + t.val ∧ D.chords[k.val] = gList[t.val]) ∨
        (∃ j : Fin (4 * m), k.val = 12 * n + 3 + j.val ∧
          D.chords[k.val] = clauseChord n j.val) := by
      by_cases h1 : k.val < 12 * n
      · let s : Fin n := ⟨k.val / 12, by omega⟩
        let t : Fin 12 := ⟨k.val % 12, by omega⟩
        have hkeq : k.val = 12 * s.val + t.val := by dsimp [s, t]; omega
        exact .inl ⟨s, t, hkeq, by
          have : D.chords[k.val] = D.chords[12 * s.val + t.val]'(by omega) := by congr 1
          exact this.trans (hV_slice s t)⟩
      · by_cases h2 : k.val < 12 * n + 3
        · let t : Fin 3 := ⟨k.val - 12 * n, by omega⟩
          have hkeq : k.val = 12 * n + t.val := by dsimp [t]; omega
          exact .inr (.inl ⟨t, hkeq, by
            have : D.chords[k.val] = D.chords[12 * n + t.val]'(by omega) := by congr 1
            exact this.trans (hG_slice t)⟩)
        · let j : Fin (4 * m) := ⟨k.val - (12 * n + 3), by omega⟩
          have hkeq : k.val = 12 * n + 3 + j.val := by dsimp [j]; omega
          exact .inr (.inr ⟨j, hkeq, by
            have : D.chords[k.val] = D.chords[12 * n + 3 + j.val]'(by omega) := by congr 1
            exact this.trans (hC_slice j)⟩)
    let gV (s : Fin n) (t : Fin 12) : Fin D.chords.length := ⟨12 * s.val + t.val, by omega⟩
    let blkV (s : Fin n) : Finset (Fin D.chords.length) := Finset.univ.image (gV s)
    let gG (t : Fin 3) : Fin D.chords.length := ⟨12 * n + t.val, by omega⟩
    let blkG : Finset (Fin D.chords.length) := Finset.univ.image gG
    let cVert (j : Fin (4 * m)) : Fin D.chords.length := ⟨12 * n + 3 + j.val, by omega⟩
    have hslot_get (s : Fin n) (t : Fin 12) :=
      (slotChords_props s.isLt).1 _
        (List.getElem_mem (n := t.val) (by rw [slotChords_length]; exact t.isLt))
    have hV_dom (s : Fin n) :
        (∀ S : Finset (Fin D.chords.length), D.toSimpleGraph.IsDominatingSet (S : Set _) →
          3 ≤ (S ∩ blkV s).card ∧
            ((S ∩ blkV s).card = 3 → gV s 11 ∈ S → gV s 3 ∉ S ∧ gV s 10 ∉ S)) ∧
        (∀ t : Fin 12, t.val ≠ 3 ∧ t.val ≠ 10 ∧ t.val ≠ 11 →
          gV s t ∈ ({gV s 3, gV s 5, gV s 10} : Finset _) ∨
            ∃ u ∈ ({gV s 3, gV s 5, gV s 10} : Finset _), D.toSimpleGraph.Adj (gV s t) u) ∧
        (∀ t : Fin 12, t.val ≠ 3 ∧ t.val ≠ 10 ∧ t.val ≠ 11 →
          gV s t ∈ ({gV s 2, gV s 6, gV s 11} : Finset _) ∨
            ∃ u ∈ ({gV s 2, gV s 6, gV s 11} : Finset _), D.toSimpleGraph.Adj (gV s t) u) := by
      have hp := (prevSlot_spec s.isLt).1
      have hiso : ∀ k : Fin D.chords.length, ¬ (12 * s.val ≤ k.val ∧ k.val < 12 * s.val + 12) →
          (D.chords[k.val]).2 ≤ 100 * s.val ∨ 100 * s.val + 80 ≤ (D.chords[k.val]).1 ∨
            ((D.chords[k.val]).1 ≤ 100 * s.val ∧ 100 * s.val + 80 ≤ (D.chords[k.val]).2) := by
        intro k hk
        rcases hclassify k with ⟨s', t', hkeq, hce⟩ | ⟨t', _, hce⟩ | ⟨j', _, hce⟩
        · have hne : s' ≠ s := fun h ↦ by subst h; omega
          have hg' := hslot_get s' t'
          rw [hce]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · rcases hg'.2.2.2 with _ | hE | hE | hE
            · left; omega
            · right; right; rw [hE]; dsimp [occRight]; omega
            · right; right; rw [hE]; dsimp [occRight]; omega
            · right; right; rw [hE]; dsimp [occRight]; omega
          · right; left; omega
        · rw [hce]
          have := (chordForcedUnit_props (b := 100 * n) (R := rDom) (by dsimp [rDom]; omega)).1
            gList[t'.val] (List.getElem_mem t'.isLt)
          right; left; omega
        · rw [hce]; dsimp [clauseChord]; right; left; omega
      have hdom_raw (R₁ R₂ Rm : ℕ) (h1 : 100 * s.val + 80 ≤ R₁) (h2 : 100 * s.val + 80 ≤ R₂)
          (h3 : 100 * s.val + 80 ≤ Rm)
          (hslot : slotChords Φ s.val = chordPathCoupledUnit (100 * s.val) R₁ R₂ Rm) :=
        chordPathCoupledUnit_domination (D := D) (b := 100 * s.val) (R₁ := R₁) (R₂ := R₂)
          (Rm := Rm) (off := 12 * s.val) h1 h2 h3 (by omega)
          (fun t ↦ (hV_slice s t).trans (by simp [hslot])) hiso
      by_cases hpol : slotPol Φ s.val = true
      · exact hdom_raw (occRight n (s.val / 3) (s.val % 3))
          (occRight n (m + prevSlot Φ s.val) 1) (occRight n (m + s.val) 0)
          (by dsimp [occRight]; omega) (by dsimp [occRight]; omega)
          (by dsimp [occRight]; omega) (slotChords_eq_true Φ s.val hpol)
      · exact hdom_raw (occRight n (s.val / 3) (s.val % 3))
          (occRight n (m + s.val) 0) (occRight n (m + prevSlot Φ s.val) 1)
          (by dsimp [occRight]; omega) (by dsimp [occRight]; omega)
          (by dsimp [occRight]; omega) (slotChords_eq_false Φ s.val (Bool.eq_false_iff.mpr hpol))
    have hG_dom := chordForcedUnit_domination (D := D) (b := 100 * n) (R := rDom)
      (off := 12 * n) (by dsimp [rDom]; omega) (by omega) hG_slice fun k hk ↦ by
      rcases hclassify k with ⟨s', t', _, hce⟩ | ⟨t', hkeq, _⟩ | ⟨j', _, hce⟩
      · have hg' := hslot_get s' t'
        rw [hce]
        rcases hg'.2.2.2 with _ | hE | hE | hE
        · left; omega
        · right; right; rw [hE]; dsimp [occRight]; omega
        · right; right; rw [hE]; dsimp [occRight]; omega
        · right; right; rw [hE]; dsimp [occRight]; omega
      · omega
      · rw [hce]; dsimp [clauseChord]; right; left; omega
    have hdisjVV {s₁ s₂ : Fin n} (hne : s₁ ≠ s₂) : Disjoint (blkV s₁) (blkV s₂) :=
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨t₂, _, heq⟩ := Finset.mem_image.mp hx₂
        have hv := congrArg Fin.val heq; dsimp [gV] at hv
        exact hne (Fin.ext (by omega))
    have hdisjVG (s : Fin n) : Disjoint (blkV s) blkG :=
      Finset.disjoint_left.mpr fun x hxV hxG ↦ by
        obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hxV
        obtain ⟨t₂, _, heq⟩ := Finset.mem_image.mp hxG
        have hv := congrArg Fin.val heq; dsimp [gV, gG] at hv; omega
    have hginjV (s : Fin n) : Function.Injective (gV s) := fun a b h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [gV] at this; omega)
    have hadj_clause (j : Fin (4 * m)) (k : Fin D.chords.length) :
        D.toSimpleGraph.Adj (cVert j) k ↔
          ∃ (s : Fin n) (t : Fin 12) (r : ℕ),
            k = gV s t ∧ r < 3 ∧
            ((slotChords Φ s.val)[t.val]'(by rw [slotChords_length]; exact t.isLt)).2 =
              occRight n j.val r := by
      change chordsCross D.chords[(cVert j).val] D.chords[k.val] = true ↔ _
      rw [hC_slice j]
      constructor
      · intro hx
        rcases hclassify k with ⟨s, t, hkeq, hce⟩ | ⟨t, _, hce⟩ | ⟨j', _, hce⟩
        · rw [hce] at hx
          have hg := hslot_get s t
          have hp := (prevSlot_spec s.isLt).1
          rw [chordsCross_eq_true_iff] at hx
          rcases hg.2.2.2 with _ | hE | hE | hE
          · dsimp [clauseChord] at hx; omega
          · rw [hE] at hx; dsimp [clauseChord, occRight] at hx
            exact ⟨s, t, s.val % 3, Fin.ext hkeq, by omega, by rw [hE]; congr 1; omega⟩
          · rw [hE] at hx; dsimp [clauseChord, occRight] at hx
            exact ⟨s, t, 1, Fin.ext hkeq, by omega, by rw [hE]; congr 1; omega⟩
          · rw [hE] at hx; dsimp [clauseChord, occRight] at hx
            exact ⟨s, t, 0, Fin.ext hkeq, by omega, by rw [hE]; congr 1; omega⟩
        · rw [hce, chordsCross_eq_true_iff] at hx
          have hg_eq : gList = [(100 * n + 1, 100 * n + 7), (100 * n + 2, 100 * n + 6),
              (100 * n + 4, rDom)] := rfl
          simp only [hg_eq] at hx
          fin_cases t <;> simp only [clauseChord, rDom, List.getElem_cons_succ,
            List.getElem_cons_zero] at hx <;> omega
        · rw [hce, chordsCross_eq_true_iff] at hx; dsimp [clauseChord] at hx; omega
      · rintro ⟨s, t, r, rfl, hr, h2eq⟩
        rw [hV_slice s t, chordsCross_eq_true_iff, h2eq]
        have hg := hslot_get s t
        exact .inr ⟨by dsimp [clauseChord]; omega, by dsimp [clauseChord, occRight]; omega,
          by dsimp [clauseChord, occRight]; omega⟩
    constructor
    · rintro ⟨S, hSdom, hScard⟩
      let allV := (Finset.univ : Finset (Fin n)).biUnion fun s ↦ S ∩ blkV s
      let allG := S ∩ blkG
      have hdVG : Disjoint allV allG := Finset.disjoint_left.mpr fun x hxV hxG ↦ by
        obtain ⟨s, _, hxs⟩ := Finset.mem_biUnion.mp hxV
        exact Finset.disjoint_left.mp (hdisjVG s)
          (Finset.mem_inter.mp hxs).2 (Finset.mem_inter.mp hxG).2
      have hsubS : allV ∪ allG ⊆ S := Finset.union_subset
        (fun x hx ↦ by
          obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_inter.mp h).1)
        Finset.inter_subset_left
      have hcardAllV : allV.card = ∑ s : Fin n, (S ∩ blkV s).card :=
        Finset.card_biUnion fun a _ b _ h ↦
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisjVV h)
      have hlbG : 1 ≤ allG.card := (hG_dom.1 S hSdom).1
      have hlbV (s : Fin n) : 3 ≤ (S ∩ blkV s).card := ((hV_dom s).1 S hSdom).1
      have hsum3 : 3 * n ≤ ∑ s : Fin n, (S ∩ blkV s).card := by
        calc 3 * n = ∑ _s : Fin n, 3 := by simp [Nat.mul_comm]
          _ ≤ ∑ s : Fin n, (S ∩ blkV s).card := Finset.sum_le_sum fun s _ ↦ hlbV s
      have htot : allV.card + allG.card ≤ 9 * m + 1 := by
        rw [← Finset.card_union_of_disjoint hdVG]
        exact (Finset.card_le_card hsubS).trans hScard
      have hSeq : S = allV ∪ allG := (Finset.eq_of_subset_of_card_le hsubS
        (by rw [Finset.card_union_of_disjoint hdVG]; omega)).symm
      have heqV (s : Fin n) : (S ∩ blkV s).card = 3 := by
        by_contra hne
        have hlt := Finset.sum_lt_sum (fun u _ ↦ hlbV u)
          ⟨s, Finset.mem_univ s, by have := hlbV s; omega⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
        omega
      have hcNotS (j : Fin (4 * m)) : cVert j ∉ (S : Set _) := by
        intro hmem; have hmS := Finset.mem_coe.mp hmem
        rw [hSeq, Finset.mem_union] at hmS
        rcases hmS with hV | hG
        · obtain ⟨s, _, hxs⟩ := Finset.mem_biUnion.mp hV
          obtain ⟨t, _, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hxs).2
          have := congrArg Fin.val heq; dsimp [gV, cVert] at this; omega
        · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hG).2
          have := congrArg Fin.val heq; dsimp [gG, cVert] at this; omega
      let σ (s : ℕ) : Bool :=
        if hs : s < n then
          if slotPol Φ s then !decide (gV ⟨s, hs⟩ 11 ∈ S) else decide (gV ⟨s, hs⟩ 11 ∈ S)
        else false
      have hσ_of_g3 (s : Fin n) (h3 : gV s 3 ∈ S) : σ s.val = slotPol Φ s.val := by
        have hn11 : gV s 11 ∉ S := fun h11 ↦ (((hV_dom s).1 S hSdom).2 (heqV s) h11).1 h3
        simp only [σ, s.isLt, ↓reduceDIte]
        cases hpol : slotPol Φ s.val <;> simp [hn11]
      have hσ_of_rPos (s : Fin n) (t : Fin 12) (htS : gV s t ∈ S)
          (h2 : ((slotChords Φ s.val)[t.val]'(by rw [slotChords_length]; exact t.isLt)).2 =
            occRight n (m + prevSlot Φ s.val) 1) : σ s.val = true := by
        have hcase := slotChords_snd_exits t (.inr (.inl h2)) s.isLt
        have hp := (prevSlot_spec s.isLt).1
        simp only [σ, s.isLt, ↓reduceDIte]
        rcases hcase with ⟨_, hbad⟩ | ⟨ht10, heq10⟩ | ⟨ht11, heq11⟩
        · have := (occRight_inj (by omega) (by omega) (h2.symm.trans hbad)).1; omega
        · cases hpol : slotPol Φ s.val
          · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at heq10
            have := (occRight_inj (by omega) (by omega) (h2.symm.trans heq10)).2; omega
          · have h10S : gV s 10 ∈ S := by convert htS using 2; exact Fin.ext ht10.symm
            have hn11 : gV s 11 ∉ S := fun h11 ↦ (((hV_dom s).1 S hSdom).2 (heqV s) h11).2 h10S
            simp [hn11]
        · cases hpol : slotPol Φ s.val
          · have h11S : gV s 11 ∈ S := by convert htS using 2; exact Fin.ext ht11.symm
            simp [h11S]
          · simp only [hpol, ↓reduceIte] at heq11
            have := (occRight_inj (by omega) (by omega) (h2.symm.trans heq11)).2; omega
      have hσ_of_rNeg (s : Fin n) (t : Fin 12) (htS : gV s t ∈ S)
          (h2 : ((slotChords Φ s.val)[t.val]'(by rw [slotChords_length]; exact t.isLt)).2 =
            occRight n (m + s.val) 0) : σ s.val = false := by
        have hcase := slotChords_snd_exits t (.inr (.inr h2)) s.isLt
        have hp := (prevSlot_spec s.isLt).1
        simp only [σ, s.isLt, ↓reduceDIte]
        rcases hcase with ⟨_, hbad⟩ | ⟨ht10, heq10⟩ | ⟨ht11, heq11⟩
        · have := (occRight_inj (by omega) (by omega) (h2.symm.trans hbad)).1; omega
        · cases hpol : slotPol Φ s.val
          · have h10S : gV s 10 ∈ S := by convert htS using 2; exact Fin.ext ht10.symm
            have hn11 : gV s 11 ∉ S := fun h11 ↦ (((hV_dom s).1 S hSdom).2 (heqV s) h11).2 h10S
            simp [hn11]
          · simp only [hpol, ↓reduceIte] at heq10
            have := (occRight_inj (by omega) (by omega) (h2.symm.trans heq10)).2; omega
        · cases hpol : slotPol Φ s.val
          · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at heq11
            have := (occRight_inj (by omega) (by omega) (h2.symm.trans heq11)).2; omega
          · have h11S : gV s 11 ∈ S := by convert htS using 2; exact Fin.ext ht11.symm
            simp [h11S]
      have himp : ∀ s < n, σ s = true → σ (nextSlot Φ s) = true := by
        intro s hs hσs
        let jF : Fin (4 * m) := ⟨m + s, by omega⟩
        rcases SimpleGraph.isDominatingSet_iff.mp hSdom (cVert jF) with hmem | ⟨k, hkS, hadj⟩
        · exact absurd hmem (hcNotS jF)
        · obtain ⟨s', t', r, rfl, hr, h2eq⟩ := (hadj_clause jF k).mp hadj
          have hg := hslot_get s' t'
          have htS : gV s' t' ∈ S := Finset.mem_coe.mp hkS
          rcases hg.2.2.2 with hloc | hE | hE | hE
          · dsimp [occRight, jF] at h2eq; omega
          · have := (occRight_inj (by omega) hr (hE.symm.trans h2eq)).1
            dsimp [jF] at this; omega
          · have hq := (occRight_inj (by omega) hr (hE.symm.trans h2eq)).1
            have hp_eq : prevSlot Φ s'.val = s := by dsimp [jF] at hq; omega
            have hs'_eq : s'.val = nextSlot Φ s := by
              rw [← (prevSlot_spec s'.isLt).2, hp_eq]
            rw [← hs'_eq]
            exact hσ_of_rPos s' t' htS hE
          · have hq := (occRight_inj (by omega) hr (hE.symm.trans h2eq)).1
            have hs'_eq : s'.val = s := by dsimp [jF] at hq; omega
            have hfalse := hσ_of_rNeg s' t' htS hE
            rw [hs'_eq, hσs] at hfalse; exact Bool.noConfusion hfalse
      have hconst := const_of_imp_nextSlot himp
      let τ (v : Fin Φ.numVars) : Bool :=
        if h : ∃ s < n, slotVar Φ s = v.val then σ (Classical.choose h) else false
      have hτ_eq (s : Fin n) : τ ⟨slotVar Φ s.val, slotVar_lt s.isLt⟩ = σ s.val := by
        have hex : ∃ u < n, slotVar Φ u = slotVar Φ s.val := ⟨s.val, s.isLt, rfl⟩
        simp only [τ, hex, ↓reduceDIte]
        obtain ⟨hu_lt, hu_eq⟩ := Classical.choose_spec hex
        exact hconst _ hu_lt s.val s.isLt hu_eq
      refine ⟨τ, fun cl hcl ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl
      let jF : Fin (4 * m) := ⟨j, by omega⟩
      rcases SimpleGraph.isDominatingSet_iff.mp hSdom (cVert jF) with hmem | ⟨k, hkS, hadj⟩
      · exact absurd hmem (hcNotS jF)
      · obtain ⟨s, t, r, rfl, hr, h2eq⟩ := (hadj_clause jF k).mp hadj
        have hg := hslot_get s t
        have htS : gV s t ∈ S := Finset.mem_coe.mp hkS
        rcases hg.2.2.2 with hloc | hE | hE | hE
        · dsimp [occRight, jF] at h2eq; omega
        · obtain ⟨hq, hrem⟩ := occRight_inj (by omega) hr (hE.symm.trans h2eq)
          have hcase := slotChords_snd_exits t (.inl hE) s.isLt
          have hp := (prevSlot_spec s.isLt).1
          have ht3 : t = 3 := by
            rcases hcase with ⟨ht3, _⟩ | ⟨_, hbad⟩ | ⟨_, hbad⟩
            · exact Fin.ext ht3
            · cases hpol : slotPol Φ s.val <;>
                simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hbad
              · have := (occRight_inj (by omega) (by omega) (hE.symm.trans hbad)).1; omega
              · have := (occRight_inj (by omega) (by omega) (hE.symm.trans hbad)).1; omega
            · cases hpol : slotPol Φ s.val <;>
                simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hbad
              · have := (occRight_inj (by omega) (by omega) (hE.symm.trans hbad)).1; omega
              · have := (occRight_inj (by omega) (by omega) (hE.symm.trans hbad)).1; omega
          have h3S : gV s 3 ∈ S := ht3 ▸ htS
          have hs_eq : s.val = 3 * j + r := by dsimp [jF] at hq; omega
          rw [clause_satisfies_iff_slot hj]
          refine ⟨r, hr, ?_⟩
          have hσ3 := hσ_of_g3 s h3S
          have hτs := hτ_eq s
          simpa [hs_eq] using hτs.trans hσ3
        · have := (occRight_inj (by omega) hr (hE.symm.trans h2eq)).1
          dsimp [jF] at this; omega
        · have := (occRight_inj (by omega) hr (hE.symm.trans h2eq)).1
          dsimp [jF] at this; omega
    · rintro ⟨τ, hτ⟩
      let val (s : Fin n) : Bool := τ ⟨slotVar Φ s.val, slotVar_lt s.isLt⟩
      let W (s : Fin n) : Finset (Fin D.chords.length) :=
        if val s = slotPol Φ s.val then {gV s 3, gV s 5, gV s 10} else {gV s 2, gV s 6, gV s 11}
      have hWsub (s : Fin n) : W s ⊆ blkV s := fun x hx ↦ by
        dsimp [W] at hx
        split_ifs at hx <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx <;>
          rcases hx with rfl | rfl | rfl <;>
          exact Finset.mem_image_of_mem (gV s) (Finset.mem_univ _)
      have hWcard (s : Fin n) : (W s).card = 3 := by
        have h3 (a b c : Fin 12) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
            ({gV s a, gV s b, gV s c} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [(hginjV s).ne hbc]
          · simp [(hginjV s).ne hab, (hginjV s).ne hac]
        dsimp [W]; split_ifs
        · exact h3 3 5 10 (by decide) (by decide) (by decide)
        · exact h3 2 6 11 (by decide) (by decide) (by decide)
      let d0 : Fin D.chords.length := gG 2
      let S : Finset (Fin D.chords.length) := insert d0 (Finset.univ.biUnion W)
      have hdS : d0 ∈ (S : Set _) := Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
      have hmemS (s : Fin n) {x} (hx : x ∈ W s) : x ∈ (S : Set _) :=
        Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hx⟩))
      refine ⟨S, SimpleGraph.isDominatingSet_iff.mpr fun k ↦ ?_,
        (Finset.card_insert_le _ _).trans <| by
          rw [Finset.card_biUnion fun a _ b _ h ↦ Disjoint.mono (hWsub a) (hWsub b) (hdisjVV h),
            Finset.sum_congr rfl fun s _ ↦ hWcard s]
          simp [n]; omega⟩
      rcases hclassify k with ⟨s, t, hkeq, _⟩ | ⟨t, hkeq, _⟩ | ⟨j, hkeq, _⟩
      · have hk_eq : k = gV s t := Fin.ext hkeq
        rw [hk_eq]
        by_cases hloc : t.val ≠ 3 ∧ t.val ≠ 10 ∧ t.val ≠ 11
        · dsimp [W] at hmemS
          by_cases hpol : val s = slotPol Φ s.val
          · rcases (hV_dom s).2.1 t hloc with hm | ⟨u, hu, hadj⟩
            · exact .inl (hmemS s (by simp [hpol, hm]))
            · exact .inr ⟨u, hmemS s (by simp [hpol, hu]), hadj⟩
          · rcases (hV_dom s).2.2 t hloc with hm | ⟨u, hu, hadj⟩
            · exact .inl (hmemS s (by simp [hpol, hm]))
            · exact .inr ⟨u, hmemS s (by simp [hpol, hu]), hadj⟩
        · refine .inr ⟨d0, hdS, ?_⟩
          change chordsCross D.chords[(gV s t).val] D.chords[(gG 2).val] = true
          rw [hV_slice s t, hG_slice 2]
          change chordsCross _ (100 * n + 4, rDom) = true
          rw [chordsCross_eq_true_iff]
          have hg := hslot_get s t
          have hp := (prevSlot_spec s.isLt).1
          have ht3 : t.val = 3 ∨ t.val = 10 ∨ t.val = 11 := by omega
          have h2_big : 100 * n + 20 <
              ((slotChords Φ s.val)[t.val]'(by rw [slotChords_length]; exact t.isLt)).2 ∧
              ((slotChords Φ s.val)[t.val]'(by rw [slotChords_length]; exact t.isLt)).2 < rDom := by
            by_cases hpol : slotPol Φ s.val = true
            · rcases ht3 with h | h | h <;>
                simp [h, slotChords_eq_true Φ s.val hpol, chordPathCoupledUnit, occRight,
                  rDom, n, m] <;> omega
            · rcases ht3 with h | h | h <;>
                simp [h, slotChords_eq_false Φ s.val (Bool.eq_false_iff.mpr hpol),
                  chordPathCoupledUnit, occRight, rDom, n, m] <;> omega
          left; omega
      · rw [show k = gG t from Fin.ext hkeq]; fin_cases t
        exacts [.inr ⟨d0, hdS, hG_dom.2.1⟩, .inr ⟨d0, hdS, hG_dom.2.2⟩, .inl hdS]
      · rw [show k = cVert j from Fin.ext hkeq]
        by_cases hj : j.val < m
        · obtain ⟨r, hr, hsat⟩ := (clause_satisfies_iff_slot hj τ).mp
            (hτ _ (List.getElem_mem hj))
          let s : Fin n := ⟨3 * j.val + r, by omega⟩
          have hval : val s = slotPol Φ s.val := hsat
          have h3W : gV s 3 ∈ W s := by simp [W, hval]
          have h2eq : ((slotChords Φ s.val)[3]'(by rw [slotChords_length]; omega)).2 =
              occRight n j.val r := by
            by_cases hpol : slotPol Φ s.val = true
            · simp [slotChords_eq_true Φ s.val hpol, chordPathCoupledUnit, s, n, m,
                show (3 * j.val + r) / 3 = j.val by omega,
                show (3 * j.val + r) % 3 = r by omega]
            · simp [slotChords_eq_false Φ s.val (Bool.eq_false_iff.mpr hpol),
                chordPathCoupledUnit, s, n, m,
                show (3 * j.val + r) / 3 = j.val by omega,
                show (3 * j.val + r) % 3 = r by omega]
          exact .inr ⟨gV s 3, hmemS s h3W, (hadj_clause j (gV s 3)).mpr ⟨s, 3, r, rfl, hr, h2eq⟩⟩
        · let s : Fin n := ⟨j.val - m, by omega⟩
          have hjm : j.val = m + s.val := by dsimp [s]; omega
          cases hvs : val s
          · cases hpol : slotPol Φ s.val
            · have hW : gV s 10 ∈ W s := by simp [W, hvs, hpol]
              have h2eq : ((slotChords Φ s.val)[10]'(by rw [slotChords_length]; omega)).2 =
                  occRight n j.val 0 := by
                simp [slotChords_eq_false Φ s.val hpol, chordPathCoupledUnit, hjm, n, m]
              exact .inr ⟨gV s 10, hmemS s hW,
                (hadj_clause j (gV s 10)).mpr ⟨s, 10, 0, rfl, by omega, h2eq⟩⟩
            · have hW : gV s 11 ∈ W s := by simp [W, hvs, hpol]
              have h2eq : ((slotChords Φ s.val)[11]'(by rw [slotChords_length]; omega)).2 =
                  occRight n j.val 0 := by
                simp [slotChords_eq_true Φ s.val hpol, chordPathCoupledUnit, hjm, n, m]
              exact .inr ⟨gV s 11, hmemS s hW,
                (hadj_clause j (gV s 11)).mpr ⟨s, 11, 0, rfl, by omega, h2eq⟩⟩
          · let s' : Fin n := ⟨nextSlot Φ s.val, nextSlot_lt s.isLt⟩
            have hvs' : val s' = true := by
              have hveq : slotVar Φ s'.val = slotVar Φ s.val := (nextSlotStep_spec s.isLt).2.1
              have hfin : (⟨slotVar Φ s'.val, slotVar_lt s'.isLt⟩ : Fin Φ.numVars) =
                  ⟨slotVar Φ s.val, slotVar_lt s.isLt⟩ := Fin.ext hveq
              dsimp [val]; rw [hfin]; exact hvs
            have hprev : prevSlot Φ s'.val = s.val := prevSlot_nextSlot s.isLt
            cases hpol : slotPol Φ s'.val
            · have hW : gV s' 11 ∈ W s' := by simp [W, hvs', hpol]
              have h2eq : ((slotChords Φ s'.val)[11]'(by rw [slotChords_length]; omega)).2 =
                  occRight n j.val 1 := by
                simp [slotChords_eq_false Φ s'.val hpol, chordPathCoupledUnit, hprev, hjm, n, m]
              exact .inr ⟨gV s' 11, hmemS s' hW,
                (hadj_clause j (gV s' 11)).mpr ⟨s', 11, 1, rfl, by omega, h2eq⟩⟩
            · have hW : gV s' 10 ∈ W s' := by simp [W, hvs', hpol]
              have h2eq : ((slotChords Φ s'.val)[10]'(by rw [slotChords_length]; omega)).2 =
                  occRight n j.val 1 := by
                simp [slotChords_eq_true Φ s'.val hpol, chordPathCoupledUnit, hprev, hjm, n, m]
              exact .inr ⟨gV s' 10, hmemS s' hW,
                (hadj_clause j (gV s' 10)).mpr ⟨s', 10, 1, rfl, by omega, h2eq⟩⟩

/-! ### 4. Polynomial-time computability and Keil's NP-completeness theorems -/

private lemma computableInPolyTime_firstHit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {N : α → ℕ} {P : α × ℕ → Bool}
    (hN : ComputableInPolyTime ea unaryUnit N)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ firstHit (N x) (fun t ↦ P (x, t))) := by
  let E1 := encodeProdList ea unaryUnit
  let E2 := encodeProdList E1 unaryUnit
  have hb : ComputableInPolyTime E1 unaryUnit (fun p : α × ℕ ↦ p.2 + 1) :=
    polyTime_add (computableInPolyTime_snd ea unaryUnit) (computableInPolyTime_const E1 unaryUnit 1)
  have hP' : ComputableInPolyTime E2 encodeBool (fun q : (α × ℕ) × ℕ ↦ P (q.1.1, q.2)) :=
    (((computableInPolyTime_fst E1 unaryUnit).comp (computableInPolyTime_fst ea unaryUnit)).prodMk
      (computableInPolyTime_snd E1 unaryUnit)).comp hP
  exact hN.count_lt (hb.exists_lt hP').not

private lemma computableInPolyTime_slotVar :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ slotVar p.1 p.2) := by
  let E := encodeProdList encodeThreeSAT unaryUnit
  have hf : ComputableInPolyTime E encodeThreeSAT Prod.fst :=
    computableInPolyTime_fst encodeThreeSAT unaryUnit
  have hs : ComputableInPolyTime E unaryUnit Prod.snd :=
    computableInPolyTime_snd encodeThreeSAT unaryUnit
  have hdiv : ComputableInPolyTime E unaryUnit (fun p : ThreeSATInstance × ℕ ↦ p.2 / 3) :=
    polyTime_div hs (computableInPolyTime_const E unaryUnit 3)
  have hmod : ComputableInPolyTime E unaryUnit (fun p : ThreeSATInstance × ℕ ↦ p.2 % 3) :=
    (hs.prodMk (computableInPolyTime_const E unaryUnit 3)).comp computableInPolyTime_mod_unary
  have harg := hf.prodMk hdiv
  have h1 := harg.comp computableInPolyTime_clauseLit1Var
  have h2 := harg.comp computableInPolyTime_clauseLit2Var
  have h3 := harg.comp computableInPolyTime_clauseLit3Var
  exact (polyTime_eq hmod (computableInPolyTime_const E unaryUnit 0)).ite h1
    ((polyTime_eq hmod (computableInPolyTime_const E unaryUnit 1)).ite h2 h3)
    |>.of_eq fun ⟨Φ, s⟩ ↦ by
      dsimp only [Function.comp_apply, slotVar]
      by_cases h0 : s % 3 = 0
      · simp [h0]
      · by_cases h1 : s % 3 = 1 <;> simp [h0, h1]

private lemma computableInPolyTime_slotPol :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p ↦ slotPol p.1 p.2) := by
  let E := encodeProdList encodeThreeSAT unaryUnit
  have hf : ComputableInPolyTime E encodeThreeSAT Prod.fst :=
    computableInPolyTime_fst encodeThreeSAT unaryUnit
  have hs : ComputableInPolyTime E unaryUnit Prod.snd :=
    computableInPolyTime_snd encodeThreeSAT unaryUnit
  have hdiv : ComputableInPolyTime E unaryUnit (fun p : ThreeSATInstance × ℕ ↦ p.2 / 3) :=
    polyTime_div hs (computableInPolyTime_const E unaryUnit 3)
  have hmod : ComputableInPolyTime E unaryUnit (fun p : ThreeSATInstance × ℕ ↦ p.2 % 3) :=
    (hs.prodMk (computableInPolyTime_const E unaryUnit 3)).comp computableInPolyTime_mod_unary
  have harg := hf.prodMk hdiv
  have h1 := harg.comp computableInPolyTime_clauseLit1Pol
  have h2 := harg.comp computableInPolyTime_clauseLit2Pol
  have h3 := harg.comp computableInPolyTime_clauseLit3Pol
  exact (polyTime_eq hmod (computableInPolyTime_const E unaryUnit 0)).ite h1
    ((polyTime_eq hmod (computableInPolyTime_const E unaryUnit 1)).ite h2 h3)
    |>.of_eq fun ⟨Φ, s⟩ ↦ by
      dsimp only [Function.comp_apply, slotPol]
      by_cases h0 : s % 3 = 0
      · simp [h0]
      · by_cases h1 : s % 3 = 1 <;> simp [h0, h1]

private lemma computableInPolyTime_nextSlot :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ nextSlot p.1 p.2) := by
  let E := encodeProdList encodeThreeSAT unaryUnit
  let E2 := encodeProdList E unaryUnit
  have hf : ComputableInPolyTime E encodeThreeSAT Prod.fst :=
    computableInPolyTime_fst encodeThreeSAT unaryUnit
  have hs : ComputableInPolyTime E unaryUnit Prod.snd :=
    computableInPolyTime_snd encodeThreeSAT unaryUnit
  have hn : ComputableInPolyTime E unaryUnit
      (fun p : ThreeSATInstance × ℕ ↦ 3 * p.1.clauses.length) :=
    polyTime_mul (computableInPolyTime_const E unaryUnit 3)
      (hf.comp computableInPolyTime_numClauses_threeSAT)
  have hStep : ComputableInPolyTime E unaryUnit (fun p ↦ nextSlotStep p.1 p.2) := by
    have hf2 : ComputableInPolyTime E2 encodeThreeSAT
        (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.1) :=
      (computableInPolyTime_fst E unaryUnit).comp hf
    have hs2 : ComputableInPolyTime E2 unaryUnit (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.2) :=
      (computableInPolyTime_fst E unaryUnit).comp hs
    have ht2 : ComputableInPolyTime E2 unaryUnit (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.2) :=
      computableInPolyTime_snd E unaryUnit
    have hn2 : ComputableInPolyTime E2 unaryUnit
        (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ 3 * q.1.1.clauses.length) :=
      (computableInPolyTime_fst E unaryUnit).comp hn
    have hidx : ComputableInPolyTime E2 unaryUnit
        (fun q : (ThreeSATInstance × ℕ) × ℕ ↦
          (q.1.2 + 1 + q.2) % (3 * q.1.1.clauses.length)) :=
      ((polyTime_add (polyTime_add hs2 (computableInPolyTime_const E2 unaryUnit 1)) ht2).prodMk
        hn2).comp computableInPolyTime_mod_unary
    have hP := polyTime_eq ((hf2.prodMk hidx).comp computableInPolyTime_slotVar)
      ((hf2.prodMk hs2).comp computableInPolyTime_slotVar)
    exact (computableInPolyTime_firstHit hn hP).of_eq fun _ ↦ rfl
  exact ((polyTime_add (polyTime_add hs (computableInPolyTime_const E unaryUnit 1)) hStep).prodMk
    hn).comp computableInPolyTime_mod_unary

private lemma computableInPolyTime_prevSlot :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ prevSlot p.1 p.2) := by
  let E := encodeProdList encodeThreeSAT unaryUnit
  let E2 := encodeProdList E unaryUnit
  have hf : ComputableInPolyTime E encodeThreeSAT Prod.fst :=
    computableInPolyTime_fst encodeThreeSAT unaryUnit
  have hw : ComputableInPolyTime E unaryUnit Prod.snd :=
    computableInPolyTime_snd encodeThreeSAT unaryUnit
  have hn : ComputableInPolyTime E unaryUnit
      (fun p : ThreeSATInstance × ℕ ↦ 3 * p.1.clauses.length) :=
    polyTime_mul (computableInPolyTime_const E unaryUnit 3)
      (hf.comp computableInPolyTime_numClauses_threeSAT)
  have hf2 : ComputableInPolyTime E2 encodeThreeSAT
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.1) :=
    (computableInPolyTime_fst E unaryUnit).comp hf
  have hw2 : ComputableInPolyTime E2 unaryUnit (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst E unaryUnit).comp hw
  have hs2 : ComputableInPolyTime E2 unaryUnit (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd E unaryUnit
  have hP := polyTime_eq ((hf2.prodMk hs2).comp computableInPolyTime_nextSlot) hw2
  exact (computableInPolyTime_firstHit hn hP).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_occRight_u {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fj fr : α → ℕ} (hn : ComputableInPolyTime ea unaryUnit fn)
    (hj : ComputableInPolyTime ea unaryUnit fj) (hr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ occRight (fn x) (fj x) (fr x)) := by
  have hu : ComputableInPolyTime ea unaryUnit (fun x ↦ occRight (fn x) (fj x) (fr x)) :=
    polyTime_add
      (polyTime_add
        (polyTime_add (polyTime_mul (computableInPolyTime_const ea unaryUnit 100) hn)
          (computableInPolyTime_const ea unaryUnit 20))
        (polyTime_mul (computableInPolyTime_const ea unaryUnit 10) hj))
      (polyTime_mul (computableInPolyTime_const ea unaryUnit 2)
        (polyTime_add hr (computableInPolyTime_const ea unaryUnit 1)))
  exact hu.comp computableInPolyTime_unary_to_bin

private lemma computableInPolyTime_slotChords_flat :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBinaryNatList
      (fun p ↦ (slotChords p.1 p.2).flatMap fun c ↦ [c.1, c.2]) := by
  let E := encodeProdList encodeThreeSAT unaryUnit
  have hf : ComputableInPolyTime E encodeThreeSAT Prod.fst :=
    computableInPolyTime_fst encodeThreeSAT unaryUnit
  have hs : ComputableInPolyTime E unaryUnit Prod.snd :=
    computableInPolyTime_snd encodeThreeSAT unaryUnit
  have hm : ComputableInPolyTime E unaryUnit (fun p : ThreeSATInstance × ℕ ↦ p.1.clauses.length) :=
    hf.comp computableInPolyTime_numClauses_threeSAT
  have hn : ComputableInPolyTime E unaryUnit
      (fun p : ThreeSATInstance × ℕ ↦ 3 * p.1.clauses.length) :=
    polyTime_mul (computableInPolyTime_const E unaryUnit 3) hm
  have hb : ComputableInPolyTime E encodeBinaryNat (fun p : ThreeSATInstance × ℕ ↦ 100 * p.2) :=
    (polyTime_mul (computableInPolyTime_const E unaryUnit 100) hs).comp
      computableInPolyTime_unary_to_bin
  have hrOrig : ComputableInPolyTime E encodeBinaryNat
      (fun p : ThreeSATInstance × ℕ ↦ occRight (3 * p.1.clauses.length) (p.2 / 3) (p.2 % 3)) :=
    computableInPolyTime_occRight_u hn
      (polyTime_div hs (computableInPolyTime_const E unaryUnit 3))
      ((hs.prodMk (computableInPolyTime_const E unaryUnit 3)).comp computableInPolyTime_mod_unary)
  have hrPos : ComputableInPolyTime E encodeBinaryNat
      (fun p : ThreeSATInstance × ℕ ↦
        occRight (3 * p.1.clauses.length) (p.1.clauses.length + prevSlot p.1 p.2) 1) :=
    computableInPolyTime_occRight_u hn (polyTime_add hm computableInPolyTime_prevSlot)
      (computableInPolyTime_const E unaryUnit 1)
  have hrNeg : ComputableInPolyTime E encodeBinaryNat
      (fun p : ThreeSATInstance × ℕ ↦
        occRight (3 * p.1.clauses.length) (p.1.clauses.length + p.2) 0) :=
    computableInPolyTime_occRight_u hn (polyTime_add hm hs)
      (computableInPolyTime_const E unaryUnit 0)
  have h1 := (((hb.prodMk hrOrig).prodMk hrPos).prodMk hrNeg).comp
    computableInPolyTime_chordPathCoupledUnit
  have h2 := (((hb.prodMk hrOrig).prodMk hrNeg).prodMk hrPos).comp
    computableInPolyTime_chordPathCoupledUnit
  have hch : ComputableInPolyTime E encChordList (fun p ↦ slotChords p.1 p.2) :=
    (computableInPolyTime_slotPol.ite h1 h2).of_eq fun _ ↦ rfl
  exact computableInPolyTime_of_raw (hch.comp (computableInPolyTime_encode_raw encChordList))
    fun _ ↦ rfl

/-- `satToChordDominatingSet` is computable in polynomial time. -/
theorem computableInPolyTime_satToChordDominatingSet :
    ComputableInPolyTime encodeThreeSAT encChordDominatingSet satToChordDominatingSet := by
  have hm : ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ Φ.clauses.length) :=
    computableInPolyTime_numClauses_threeSAT
  have hn : ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ 3 * Φ.clauses.length) :=
    polyTime_mul (computableInPolyTime_const encodeThreeSAT unaryUnit 3) hm
  have h4m : ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ 4 * Φ.clauses.length) :=
    polyTime_mul (computableInPolyTime_const encodeThreeSAT unaryUnit 4) hm
  have hvFlat : ComputableInPolyTime encodeThreeSAT encodeBinaryNatList
      (fun Φ ↦ ((List.range (3 * Φ.clauses.length)).flatMap (slotChords Φ)).flatMap
        fun c ↦ [c.1, c.2]) :=
    (computableInPolyTime_build_flatMap_binNatList hn computableInPolyTime_slotChords_flat).of_eq
      fun _ ↦ List.flatMap_assoc.symm
  have hgB : ComputableInPolyTime encodeThreeSAT encodeBinaryNat
      (fun Φ ↦ 100 * (3 * Φ.clauses.length)) :=
    (polyTime_mul (computableInPolyTime_const encodeThreeSAT unaryUnit 100) hn).comp
      computableInPolyTime_unary_to_bin
  have hrDom : ComputableInPolyTime encodeThreeSAT encodeBinaryNat
      (fun Φ ↦ 100 * (3 * Φ.clauses.length) + 20 + 40 * Φ.clauses.length + 4) :=
    (polyTime_add
      (polyTime_add
        (polyTime_add (polyTime_mul (computableInPolyTime_const encodeThreeSAT unaryUnit 100) hn)
          (computableInPolyTime_const encodeThreeSAT unaryUnit 20))
        (polyTime_mul (computableInPolyTime_const encodeThreeSAT unaryUnit 40) hm))
      (computableInPolyTime_const encodeThreeSAT unaryUnit 4)).comp
      computableInPolyTime_unary_to_bin
  have hgFlat : ComputableInPolyTime encodeThreeSAT encodeBinaryNatList
      (fun Φ ↦ (chordForcedUnit (100 * (3 * Φ.clauses.length))
        (100 * (3 * Φ.clauses.length) + 20 + 40 * Φ.clauses.length + 4)).flatMap
        fun c ↦ [c.1, c.2]) :=
    computableInPolyTime_of_raw
      (((hgB.prodMk hrDom).comp computableInPolyTime_chordForcedUnit).comp
        (computableInPolyTime_encode_raw encChordList)) fun _ ↦ rfl
  have hcElem : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBinaryNatList
      (fun p : ThreeSATInstance × ℕ ↦
        [(clauseChord (3 * p.1.clauses.length) p.2).1,
         (clauseChord (3 * p.1.clauses.length) p.2).2]) := by
    let E := encodeProdList encodeThreeSAT unaryUnit
    have hnE : ComputableInPolyTime E unaryUnit
        (fun p : ThreeSATInstance × ℕ ↦ 3 * p.1.clauses.length) :=
      (computableInPolyTime_fst encodeThreeSAT unaryUnit).comp hn
    have hjE : ComputableInPolyTime E unaryUnit Prod.snd :=
      computableInPolyTime_snd encodeThreeSAT unaryUnit
    have hloU : ComputableInPolyTime E unaryUnit
        (fun p : ThreeSATInstance × ℕ ↦ 100 * (3 * p.1.clauses.length) + 20 + 10 * p.2) :=
      polyTime_add
        (polyTime_add (polyTime_mul (computableInPolyTime_const E unaryUnit 100) hnE)
          (computableInPolyTime_const E unaryUnit 20))
        (polyTime_mul (computableInPolyTime_const E unaryUnit 10) hjE)
    have hlo := hloU.comp computableInPolyTime_unary_to_bin
    have hhi := (polyTime_add hloU (computableInPolyTime_const E unaryUnit 9)).comp
      computableInPolyTime_unary_to_bin
    exact (hlo.prodMk (hhi.comp computableInPolyTime_singleton_binNatList)).comp
      computableInPolyTime_cons_binNatList
  have hcFlat : ComputableInPolyTime encodeThreeSAT encodeBinaryNatList
      (fun Φ ↦ ((List.range (4 * Φ.clauses.length)).map
        (clauseChord (3 * Φ.clauses.length))).flatMap fun c ↦ [c.1, c.2]) :=
    (computableInPolyTime_build_flatMap_binNatList h4m hcElem).of_eq fun Φ ↦ by
      rw [List.flatMap_map]
  have hallFlat : ComputableInPolyTime encodeThreeSAT encodeBinaryNatList
      (fun Φ ↦ (threeSATMain Φ).diagram.chords.flatMap fun c ↦ [c.1, c.2]) :=
    (((hvFlat.prodMk hgFlat).comp computableInPolyTime_append_binNatList).prodMk hcFlat).comp
      computableInPolyTime_append_binNatList |>.of_eq fun Φ ↦ by
        simp only [Function.comp_apply, threeSATMain, List.flatMap_append]
  have hdiag : ComputableInPolyTime encodeThreeSAT encChordDiagram
      (fun Φ ↦ (threeSATMain Φ).diagram) :=
    computableInPolyTime_of_raw
      (hallFlat.comp (computableInPolyTime_encode_raw encodeBinaryNatList)) fun _ ↦ rfl
  have hbud : ComputableInPolyTime encodeThreeSAT encodeBinaryNat
      (fun Φ ↦ (threeSATMain Φ).bound) :=
    (polyTime_add (polyTime_mul (computableInPolyTime_const encodeThreeSAT unaryUnit 9) hm)
      (computableInPolyTime_const encodeThreeSAT unaryUnit 1)).comp
      computableInPolyTime_unary_to_bin
  have hmain : ComputableInPolyTime encodeThreeSAT encChordDominatingSet threeSATMain :=
    computableInPolyTime_of_raw
      ((hdiag.prodMk hbud).comp
        (computableInPolyTime_encode_raw (encodeProdList encChordDiagram encodeBinaryNat)))
      fun _ ↦ rfl
  exact ((polyTime_eq hm (computableInPolyTime_const encodeThreeSAT unaryUnit 0)).ite
    (computableInPolyTime_const encodeThreeSAT encChordDominatingSet chordDSYes) hmain).of_eq
    fun Φ ↦ by
      dsimp only [satToChordDominatingSet]
      by_cases h0 : Φ.clauses.length = 0 <;> simp [h0]

/-- Canonical `3-SAT` is polynomial-time many-one reducible to `ChordDominatingSet`. -/
theorem polyTimeReducible_sat_chordDominatingSet :
    PolyTimeManyOneReducible encodeThreeSAT encChordDominatingSet
      threeSATLanguage ChordDominatingSet :=
  polyTimeManyOneReducible_iff.mpr
    ⟨satToChordDominatingSet, computableInPolyTime_satToChordDominatingSet,
      fun Φ ↦ (satToChordDominatingSet_mem_iff Φ).symm⟩

/-- `ChordDominatingSet` is `NP`-hard. -/
theorem chordDominatingSet_npHard : IsNPHard encChordDominatingSet ChordDominatingSet :=
  IsNPHard.of_threeSAT_reducible polyTimeReducible_sat_chordDominatingSet

/-- `ChordDominatingSet` is `NP`-complete. -/
theorem chordDominatingSet_npComplete : IsNPComplete encChordDominatingSet ChordDominatingSet :=
  IsNPComplete.of_threeSAT_reducible chordDominatingSet_mem_NP
    polyTimeReducible_sat_chordDominatingSet

/-- Polynomial-time projection from `ChordDominatingSetInstance` to
`CircleDominatingSetInstance`. -/
def chordToCircleDominatingSet (I : ChordDominatingSetInstance) : CircleDominatingSetInstance :=
  if h : I.diagram.isValidBool = true then
    ⟨⟨I.diagram.toGraph, I.bound⟩,
      ((ChordDiagram.isValidBool_eq_true_iff _).mp h).isCircleGraph_induced⟩
  else ⟨⟨⟨[0], []⟩, 0⟩, by
    rw [show (⟨[0], []⟩ : Graph).induced = ⊥ by
      ext u v; simp [Graph.induced, Graph.toSimpleGraph_adj]]
    exact isCircleGraph_bot⟩

/-- Exact correctness of `chordToCircleDominatingSet`. -/
theorem chordToCircleDominatingSet_mem_iff (I : ChordDominatingSetInstance) :
    chordToCircleDominatingSet I ∈ CircleDominatingSet ↔ I ∈ ChordDominatingSet := by
  change (chordToCircleDominatingSet I).base ∈ DominatingSet ↔
    (I.diagram.WellFormed ∧ (⟨I.diagram.toGraph, I.bound⟩ : DominatingSetInstance) ∈ DominatingSet)
  unfold chordToCircleDominatingSet
  by_cases h : I.diagram.isValidBool = true
  · simp [h, (ChordDiagram.isValidBool_eq_true_iff I.diagram).mp h]
  · have hnv : ¬ I.diagram.WellFormed := fun v ↦ h ((ChordDiagram.isValidBool_eq_true_iff _).mpr v)
    simp only [h, hnv, false_and, iff_false]
    rintro ⟨_, S, _, hdom, hcard⟩
    have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    rw [h0] at hdom
    simpa [Graph.toSimpleGraph_adj] using hdom 0 (by simp)

/-- `chordToCircleDominatingSet` is computable in polynomial time. -/
theorem computableInPolyTime_chordToCircleDominatingSet :
    ComputableInPolyTime encChordDominatingSet encCircleDominatingSet
      chordToCircleDominatingSet := by
  have hpair : ComputableInPolyTime encChordDominatingSet
      (encodeProdList encChordDiagram encodeBinaryNat) (fun I ↦ (I.diagram, I.bound)) :=
    computableInPolyTime_of_raw (computableInPolyTime_encode_raw encChordDominatingSet) fun _ ↦ rfl
  have hdiag : ComputableInPolyTime encChordDominatingSet encChordDiagram (fun I ↦ I.diagram) :=
    hpair.comp (computableInPolyTime_fst encChordDiagram encodeBinaryNat)
  have hbud : ComputableInPolyTime encChordDominatingSet encodeBinaryNat (fun I ↦ I.bound) :=
    hpair.comp (computableInPolyTime_snd encChordDiagram encodeBinaryNat)
  have hval : ComputableInPolyTime encChordDominatingSet encodeBool
      (fun I ↦ I.diagram.isValidBool) :=
    hdiag.comp ChordDiagram.computableInPolyTime_isValidBool
  have hyes : ComputableInPolyTime encChordDominatingSet encDominatingSet
      (fun I ↦ (⟨I.diagram.toGraph, I.bound⟩ : DominatingSetInstance)) :=
    computableInPolyTime_of_raw
      (((hdiag.comp ChordDiagram.computableInPolyTime_toGraph).prodMk hbud).comp
        (computableInPolyTime_encode_raw (encodeProdList encGraph encodeBinaryNat)))
      fun _ ↦ rfl
  have hbase : ComputableInPolyTime encChordDominatingSet encDominatingSet
      (fun I ↦ (chordToCircleDominatingSet I).base) :=
    (hval.ite hyes
      (computableInPolyTime_const encChordDominatingSet encDominatingSet ⟨⟨[0], []⟩, 0⟩)).of_eq
      fun I ↦ by
        dsimp only [chordToCircleDominatingSet]
        by_cases h : I.diagram.isValidBool = true <;> simp [h]
  exact computableInPolyTime_of_raw
    (hbase.comp (computableInPolyTime_encode_raw encDominatingSet)) fun _ ↦ rfl

/-- `ChordDominatingSet` reduces in polynomial time to `CircleDominatingSet`. -/
theorem polyTimeReducible_chord_circleDominatingSet :
    PolyTimeManyOneReducible encChordDominatingSet encCircleDominatingSet
      ChordDominatingSet CircleDominatingSet :=
  polyTimeManyOneReducible_iff.mpr
    ⟨chordToCircleDominatingSet, computableInPolyTime_chordToCircleDominatingSet,
      fun I ↦ (chordToCircleDominatingSet_mem_iff I).symm⟩

/-- `CircleDominatingSet` is `NP`-hard (Keil 1993). -/
theorem circleDominatingSet_npHard : IsNPHard encCircleDominatingSet CircleDominatingSet :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeReducible_sat_chordDominatingSet.trans polyTimeReducible_chord_circleDominatingSet)

/-- **Keil's Theorem (1993)**: Dominating Set restricted to circle graphs is `NP`-complete. -/
theorem circleDominatingSet_npComplete : IsNPComplete encCircleDominatingSet CircleDominatingSet :=
  IsNPComplete.of_threeSAT_reducible circleDominatingSet_mem_NP
    (polyTimeReducible_sat_chordDominatingSet.trans polyTimeReducible_chord_circleDominatingSet)

end PaperLib.Computability
