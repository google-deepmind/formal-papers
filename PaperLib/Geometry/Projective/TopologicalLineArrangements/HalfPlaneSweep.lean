module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.WiringDiagram

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Half-Plane Sweeps and Exclusion of Adjacent Bad Lines

This module formalizes an abstract combinatorial half-plane sweep
(`PaperLib.LineArrangement.HalfPlaneSweep`) modeling the crossings of a family of pseudolines `D`
together with two bounding lines `topA` and `botC` in one open half-plane bounded by two adjacent
crossing lines $L_1, L_2$ that each carry $t_2 = 2$ ordinary vertices and $a_2 = 0$ ordinary-apex
triangles.

Using vertical reflection and time-reversal symmetries of a single barrier lemma
(`HalfPlaneSweep.no_event_before_botC_cross_d1`), we derive three necessary order constraints
relating the unique singleton positions $y_1, s_1$ to the extremal strands of the boundary groups.
Combining these constraints across the two opposite half-planes (where the asymptotic slope order
reverses) yields a purely combinatorial contradiction
(`PaperLib.LineArrangement.not_both_halfPlaneSweeps`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.LineArrangement.SweepStrand`: strands `topA`, `mid d`, `botC` in a half-plane sweep.
- `PaperLib.LineArrangement.HalfPlaneSweep`: combinatorial half-plane sweep structure with unique
  singleton $y$- and $s$-groups and no ordinary fresh-at-start or fresh-at-end crossings.
- `PaperLib.LineArrangement.HalfPlaneSweep.clause_I`,
  `PaperLib.LineArrangement.HalfPlaneSweep.clause_II`,
  `PaperLib.LineArrangement.HalfPlaneSweep.clause_III`: the three necessary extremal-order clauses.
- `PaperLib.LineArrangement.not_both_halfPlaneSweeps`: impossibility of simultaneous half-plane
  sweeps on opposite sides (for `s` and `G_s + 1 - s`).

## References

- J. Csima and E. T. Sawyer, *There exist $6n/13$ ordinary points*, Discrete Comput. Geom. **9**
  (1993), 187–202, DOI `10.1007/BF02189318`.
- B. Grünbaum, *Arrangements and Spreads*, CBMS Reg. Conf. Ser. Math. **10**, Amer. Math. Soc.,
  Providence, RI, 1972, DOI `10.1090/cbms/010`.
* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open LineArrangement

namespace PaperLib.LineArrangement

section SweepStrandDef

/-- Strands participating in a combinatorial half-plane sweep: the top boundary line `topA`,
the interior strands `mid d` (`d : D`), and the bottom boundary line `botC`. -/
inductive SweepStrand (D : Type*) where
  | topA
  | mid (d : D)
  | botC
  deriving DecidableEq

/-- Equivalence between `SweepStrand D` and `Option (Option D)`. -/
def sweepStrandEquivOption (D : Type*) : SweepStrand D ≃ Option (Option D) where
  toFun
    | .topA => none
    | .mid d => some (some d)
    | .botC => some none
  invFun
    | none => .topA
    | some (some d) => .mid d
    | some none => .botC
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | _) <;> rfl

instance instFintypeSweepStrand (D : Type*) [Fintype D] : Fintype (SweepStrand D) :=
  Fintype.ofEquiv (Option (Option D)) (sweepStrandEquivOption D).symm

/-- Vertical entry rank `Y` of a strand: `topA` has `0`, `mid d` has `y d`, and `botC` has
`G_y + 1`. -/
def strandY {D : Type*} (G_y : ℕ) (y : D → ℕ) : SweepStrand D → ℕ
  | .topA => 0
  | .mid d => y d
  | .botC => G_y + 1

/-- Asymptotic exit rank `Z` of a strand: `botC` has `0`, `mid d` has `s d`, and `topA` has
`G_s + 1`. -/
def strandZ {D : Type*} (G_s : ℕ) (s : D → ℕ) : SweepStrand D → ℕ
  | .botC => 0
  | .mid d => s d
  | .topA => G_s + 1

@[simp] lemma strandY_topA {D : Type*} (G_y : ℕ) (y : D → ℕ) : strandY G_y y .topA = 0 := by rfl

@[simp] lemma strandY_mid {D : Type*} (G_y : ℕ) (y : D → ℕ) (d : D) :
    strandY G_y y (.mid d) = y d := by rfl

@[simp] lemma strandY_botC {D : Type*} (G_y : ℕ) (y : D → ℕ) :
    strandY G_y y .botC = G_y + 1 := by rfl

@[simp] lemma strandZ_botC {D : Type*} (G_s : ℕ) (s : D → ℕ) : strandZ G_s s .botC = 0 := by rfl

@[simp] lemma strandZ_mid {D : Type*} (G_s : ℕ) (s : D → ℕ) (d : D) :
    strandZ G_s s (.mid d) = s d := by rfl

@[simp] lemma strandZ_topA {D : Type*} (G_s : ℕ) (s : D → ℕ) :
    strandZ G_s s .topA = G_s + 1 := by rfl

end SweepStrandDef

section HalfPlaneSweepStructure

/-- A combinatorial half-plane sweep of `SweepStrand D` from `(Y, Z)`-sorted entry order to
`(Z, Y)`-sorted exit order via contiguous interval reversals, where `y` and `s` each have a unique
singleton value (`y1` and `s1`) and at least one repeated value, and no size-`2` crossing involves
two fresh-at-start or two fresh-at-end strands. -/
structure HalfPlaneSweep (D : Type*) [Fintype D] [DecidableEq D]
    (G_y G_s : ℕ) (y s : D → ℕ) (y1 s1 : ℕ) where
  /-- Bounds `1 ≤ y d ≤ G_y` for every interior strand. -/
  hy_bounds : ∀ d : D, 1 ≤ y d ∧ y d ≤ G_y
  /-- Bounds `1 ≤ s d ≤ G_s` for every interior strand. -/
  hs_bounds : ∀ d : D, 1 ≤ s d ∧ s d ≤ G_s
  /-- No two distinct interior strands share both entry and exit group. -/
  hpair_inj : ∀ d₁ d₂ : D, y d₁ = y d₂ → s d₁ = s d₂ → d₁ = d₂
  /-- Any singleton `y`-group equals `y1`. -/
  hy1_uniq : ∀ d : D, (Finset.univ.filter fun d' : D ↦ y d' = y d).card = 1 → y d = y1
  /-- Any singleton `s`-group equals `s1`. -/
  hs1_uniq : ∀ d : D, (Finset.univ.filter fun d' : D ↦ s d' = s d).card = 1 → s d = s1
  /-- At least two distinct interior strands share a `y`-group. -/
  hy_dup : ∃ d₁ d₂ : D, d₁ ≠ d₂ ∧ y d₁ = y d₂
  /-- At least two distinct interior strands share an `s`-group. -/
  hs_dup : ∃ d₁ d₂ : D, d₁ ≠ d₂ ∧ s d₁ = s d₂
  /-- Number of slot positions (equal to `Fintype.card (SweepStrand D)`). -/
  K : ℕ
  /-- Number of crossing events. -/
  T : ℕ
  /-- Lower slot index of event `t`. -/
  lo : Fin T → ℕ
  /-- Upper slot index of event `t`. -/
  hi : Fin T → ℕ
  /-- Every event reverses at least two slots. -/
  lt_idx : ∀ t : Fin T, lo t < hi t
  /-- Every upper slot index is strictly less than `K`. -/
  hi_lt : ∀ t : Fin T, hi t < K
  /-- Strand occupying each slot before event `t` (with `Fin.last T` being the final order). -/
  perm : Fin (T + 1) → (Fin K ≃ SweepStrand D)
  /-- Each event reverses the contiguous slot block `[lo t, hi t]`. -/
  perm_step : ∀ (t : Fin T) (i : Fin K),
    perm t.succ i = perm t.castSucc (reverseIntervalPerm (lo t) (hi t) (hi_lt t) i)
  /-- Initial order at time `0` is strictly lexicographically sorted by `(strandY, strandZ)`. -/
  start_sorted : ∀ {i j : Fin K}, i < j →
    strandY G_y y (perm 0 i) < strandY G_y y (perm 0 j) ∨
      (strandY G_y y (perm 0 i) = strandY G_y y (perm 0 j) ∧
        strandZ G_s s (perm 0 i) < strandZ G_s s (perm 0 j))
  /-- Final order at time `T` is strictly lexicographically sorted by `(strandZ, strandY)`. -/
  end_sorted : ∀ {i j : Fin K}, i < j →
    strandZ G_s s (perm (Fin.last T) i) < strandZ G_s s (perm (Fin.last T) j) ∨
      (strandZ G_s s (perm (Fin.last T) i) = strandZ G_s s (perm (Fin.last T) j) ∧
        strandY G_y y (perm (Fin.last T) i) < strandY G_y y (perm (Fin.last T) j))
  /-- Within every event block, `strandZ` is strictly decreasing from top slot to bottom slot. -/
  event_decreasing : ∀ (t : Fin T) {i j : Fin K},
    lo t ≤ i.val → i < j → j.val ≤ hi t →
      strandZ G_s s (perm t.castSucc j) < strandZ G_s s (perm t.castSucc i)
  /-- No size-`2` event involves two strands that have not participated in any earlier event. -/
  no_fresh_start_pair : ∀ (t : Fin T), hi t = lo t + 1 →
    ¬ ((∀ t' : Fin T, t' < t →
          ¬ (lo t' ≤ ((perm t'.castSucc).symm
                (perm t.castSucc ⟨lo t, lt_trans (lt_idx t) (hi_lt t)⟩)).val ∧
            ((perm t'.castSucc).symm
                (perm t.castSucc ⟨lo t, lt_trans (lt_idx t) (hi_lt t)⟩)).val ≤ hi t')) ∧
      (∀ t' : Fin T, t' < t →
          ¬ (lo t' ≤ ((perm t'.castSucc).symm (perm t.castSucc ⟨hi t, hi_lt t⟩)).val ∧
            ((perm t'.castSucc).symm (perm t.castSucc ⟨hi t, hi_lt t⟩)).val ≤ hi t')))
  /-- No size-`2` event involves two strands that do not participate in any later event. -/
  no_fresh_end_pair : ∀ (t : Fin T), hi t = lo t + 1 →
    ¬ ((∀ t' : Fin T, t < t' →
          ¬ (lo t' ≤ ((perm t'.castSucc).symm
                (perm t.castSucc ⟨lo t, lt_trans (lt_idx t) (hi_lt t)⟩)).val ∧
            ((perm t'.castSucc).symm
                (perm t.castSucc ⟨lo t, lt_trans (lt_idx t) (hi_lt t)⟩)).val ≤ hi t')) ∧
      (∀ t' : Fin T, t < t' →
          ¬ (lo t' ≤ ((perm t'.castSucc).symm (perm t.castSucc ⟨hi t, hi_lt t⟩)).val ∧
            ((perm t'.castSucc).symm (perm t.castSucc ⟨hi t, hi_lt t⟩)).val ≤ hi t')))

namespace HalfPlaneSweep

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {G_y G_s : ℕ} {y s : D → ℕ} {y1 s1 : ℕ}

/-- Slot position of strand `x` at step `k : Fin (T + 1)`. -/
def pos (H : HalfPlaneSweep D G_y G_s y s y1 s1) (k : Fin (H.T + 1))
    (x : SweepStrand D) : Fin H.K :=
  (H.perm k).symm x

/-- Predicate asserting that strand `x` participates in event `t`. -/
def inEvent (H : HalfPlaneSweep D G_y G_s y s y1 s1) (t : Fin H.T)
    (x : SweepStrand D) : Prop :=
  H.lo t ≤ (H.pos t.castSucc x).val ∧ (H.pos t.castSucc x).val ≤ H.hi t

private lemma reverseIntervalPerm_involutive {n : ℕ} {l r : ℕ} (hr : r < n) (p : Fin n) :
    reverseIntervalPerm l r hr (reverseIntervalPerm l r hr p) = p := by
  by_cases h : l ≤ p.val ∧ p.val ≤ r
  · apply Fin.ext
    have h1 := reverseIntervalPerm_apply_of_mem hr h.1 h.2
    have h2 : l ≤ (reverseIntervalPerm l r hr p).val ∧ (reverseIntervalPerm l r hr p).val ≤ r := by
      omega
    rw [reverseIntervalPerm_apply_of_mem hr h2.1 h2.2, h1]; omega
  · rw [reverseIntervalPerm_apply_of_not_mem hr h, reverseIntervalPerm_apply_of_not_mem hr h]

private lemma pos_step (H : HalfPlaneSweep D G_y G_s y s y1 s1) (t : Fin H.T)
    (x : SweepStrand D) :
    H.pos t.succ x = reverseIntervalPerm (H.lo t) (H.hi t) (H.hi_lt t) (H.pos t.castSucc x) := by
  apply (H.perm t.succ).injective
  rw [show H.perm t.succ (H.pos t.succ x) = x from (H.perm t.succ).apply_symm_apply x]
  rw [H.perm_step, reverseIntervalPerm_involutive]
  exact ((H.perm t.castSucc).apply_symm_apply x).symm

private lemma pos_lt_pos_of_start_lt (H : HalfPlaneSweep D G_y G_s y s y1 s1)
    {u v : SweepStrand D}
    (h : strandY G_y y u < strandY G_y y v ∨
      (strandY G_y y u = strandY G_y y v ∧ strandZ G_s s u < strandZ G_s s v)) :
    H.pos 0 u < H.pos 0 v := by
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have huv : u = v := by
      have := congrArg (H.perm 0) heq
      simpa [pos] using this.symm
    subst huv
    omega
  · have hs := H.start_sorted hlt
    simp only [pos, Equiv.apply_symm_apply] at hs
    omega

private lemma pos_lt_pos_of_end_lt (H : HalfPlaneSweep D G_y G_s y s y1 s1)
    {u v : SweepStrand D}
    (h : strandZ G_s s u < strandZ G_s s v ∨
      (strandZ G_s s u = strandZ G_s s v ∧ strandY G_y y u < strandY G_y y v)) :
    H.pos (Fin.last H.T) u < H.pos (Fin.last H.T) v := by
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have huv : u = v := by
      have := congrArg (H.perm (Fin.last H.T)) heq
      simpa [pos] using this.symm
    subst huv
    omega
  · have hs := H.end_sorted hlt
    simp only [pos, Equiv.apply_symm_apply] at hs
    omega

private lemma pos_lt_iff_step (H : HalfPlaneSweep D G_y G_s y s y1 s1) (t : Fin H.T)
    (u v : SweepStrand D) :
    (H.inEvent t u ∧ H.inEvent t v →
      (H.pos t.succ u < H.pos t.succ v ↔ H.pos t.castSucc v < H.pos t.castSucc u)) ∧
    (¬ (H.inEvent t u ∧ H.inEvent t v) →
      (H.pos t.succ u < H.pos t.succ v ↔ H.pos t.castSucc u < H.pos t.castSucc v)) := by
  constructor
  · rintro ⟨hu, hv⟩
    rw [H.pos_step, H.pos_step]
    exact reverseIntervalPerm_lt_iff_of_both (H.hi_lt t) hu hv
  · intro hnot
    rw [H.pos_step, H.pos_step]
    exact reverseIntervalPerm_lt_iff_of_not_both (H.hi_lt t) hnot

private lemma not_both_inEvent_of_strandZ_le (H : HalfPlaneSweep D G_y G_s y s y1 s1)
    (t : Fin H.T) {u v : SweepStrand D}
    (hlt : H.pos t.castSucc u < H.pos t.castSucc v)
    (hz : strandZ G_s s u ≤ strandZ G_s s v) :
    ¬ (H.inEvent t u ∧ H.inEvent t v) := by
  rintro ⟨hu, hv⟩
  have hdec := H.event_decreasing t hu.1 hlt hv.2
  simp only [pos, Equiv.apply_symm_apply] at hdec
  omega

private lemma pos_lt_monotone_of_strandZ_le (H : HalfPlaneSweep D G_y G_s y s y1 s1)
    {u v : SweepStrand D} (hz : strandZ G_s s u ≤ strandZ G_s s v)
    {k₁ k₂ : Fin (H.T + 1)} (hk : k₁ ≤ k₂) (hlt : H.pos k₁ u < H.pos k₁ v) :
    H.pos k₂ u < H.pos k₂ v := by
  rcases k₁ with ⟨a, ha⟩
  rcases k₂ with ⟨b, hb⟩
  change a ≤ b at hk
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact hlt
  | succ b ih =>
    by_cases hab : a = b + 1
    · subst hab; exact hlt
    · have hlt_prev : H.pos ⟨b, by omega⟩ u < H.pos ⟨b, by omega⟩ v :=
        ih (by omega) (by omega)
      let t : Fin H.T := ⟨b, by omega⟩
      have hnb : ¬ (H.inEvent t u ∧ H.inEvent t v) :=
        H.not_both_inEvent_of_strandZ_le t hlt_prev hz
      exact ((H.pos_lt_iff_step t u v).2 hnb).mpr hlt_prev

private lemma pos_lt_of_noncrossing (H : HalfPlaneSweep D G_y G_s y s y1 s1)
    {u v : SweepStrand D} (hy : strandY G_y y u ≤ strandY G_y y v)
    (hz : strandZ G_s s u ≤ strandZ G_s s v) (hne : u ≠ v) (k : Fin (H.T + 1)) :
    H.pos k u < H.pos k v := by
  have h0 : H.pos 0 u < H.pos 0 v := by
    apply H.pos_lt_pos_of_start_lt
    rcases lt_or_eq_of_le hy with hylt | hyeq
    · exact Or.inl hylt
    · refine Or.inr ⟨hyeq, lt_of_le_of_ne hz ?_⟩
      intro hzeq
      cases u with
      | topA => cases v with
        | topA => exact hne rfl
        | mid d => simp only [strandY] at hyeq; have := (H.hy_bounds d).1; omega
        | botC => simp only [strandY] at hyeq; omega
      | mid d₁ => cases v with
        | topA => simp only [strandY] at hyeq; have := (H.hy_bounds d₁).1; omega
        | mid d₂ =>
          simp only [strandY, strandZ] at hyeq hzeq
          exact hne (congrArg SweepStrand.mid (H.hpair_inj d₁ d₂ hyeq hzeq))
        | botC => simp only [strandY] at hyeq; have := (H.hy_bounds d₁).2; omega
      | botC => cases v with
        | topA => simp only [strandY] at hyeq; omega
        | mid d => simp only [strandY] at hyeq; have := (H.hy_bounds d).2; omega
        | botC => exact hne rfl
  exact H.pos_lt_monotone_of_strandZ_le hz (Fin.zero_le k) h0

private lemma existsUnique_cross (H : HalfPlaneSweep D G_y G_s y s y1 s1)
    {u v : SweepStrand D}
    (hy : strandY G_y y u < strandY G_y y v)
    (hz : strandZ G_s s v < strandZ G_s s u) :
    ∃! t : Fin H.T, H.inEvent t u ∧ H.inEvent t v := by
  have h0 : H.pos 0 u < H.pos 0 v := H.pos_lt_pos_of_start_lt (Or.inl hy)
  have hT : H.pos (Fin.last H.T) v < H.pos (Fin.last H.T) u := H.pos_lt_pos_of_end_lt (Or.inl hz)
  have hex : ∃ t : Fin H.T, H.inEvent t u ∧ H.inEvent t v := by
    by_contra hall
    push Not at hall
    have hinv : ∀ k : ℕ, (hk : k ≤ H.T) → H.pos ⟨k, by omega⟩ u < H.pos ⟨k, by omega⟩ v := by
      intro k
      induction k with
      | zero => intro _; exact h0
      | succ k ih =>
        intro hk
        let t : Fin H.T := ⟨k, by omega⟩
        have hstep := ((H.pos_lt_iff_step t u v).2 (fun h ↦ hall t h.1 h.2)).mpr (ih (by omega))
        exact hstep
    have hltT := hinv H.T le_rfl
    exact lt_asymm hltT hT
  obtain ⟨t₀, ht₀⟩ := hex
  refine ⟨t₀, ht₀, fun t₁ ht₁ ↦ ?_⟩
  by_contra hne
  have hord : ∀ (a b : Fin H.T), a < b → H.inEvent a u ∧ H.inEvent a v →
      H.inEvent b u ∧ H.inEvent b v → False := by
    intro a b hab ha hb
    have hlt_a : H.pos a.castSucc u < H.pos a.castSucc v := by
      by_contra hle
      push Not at hle
      have hvu : H.pos a.castSucc v < H.pos a.castSucc u :=
        lt_of_le_of_ne hle fun heq ↦ by
          have := (H.perm a.castSucc).symm.injective heq
          subst this; omega
      exact H.not_both_inEvent_of_strandZ_le a hvu hz.le ⟨ha.2, ha.1⟩
    have hvu_succ : H.pos a.succ v < H.pos a.succ u :=
      ((H.pos_lt_iff_step a v u).1 ⟨ha.2, ha.1⟩).mpr hlt_a
    have hvu_b : H.pos b.castSucc v < H.pos b.castSucc u :=
      H.pos_lt_monotone_of_strandZ_le hz.le (show a.succ ≤ b.castSucc by
        change a.val + 1 ≤ b.val; exact hab) hvu_succ
    exact H.not_both_inEvent_of_strandZ_le b hvu_b hz.le ⟨hb.2, hb.1⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hord t₁ t₀ hlt ht₁ ht₀
  · exact hord t₀ t₁ hgt ht₀ ht₁

private lemma strandY_lt_of_inEvent_pair (H : HalfPlaneSweep D G_y G_s y s y1 s1)
    {t : Fin H.T} {i j : Fin H.K} (hi : H.lo t ≤ i.val) (hij : i < j) (hj : j.val ≤ H.hi t) :
    strandY G_y y (H.perm t.castSucc i) < strandY G_y y (H.perm t.castSucc j) := by
  let u := H.perm t.castSucc i
  let v := H.perm t.castSucc j
  have hz : strandZ G_s s v < strandZ G_s s u := H.event_decreasing t hi hij hj
  by_contra hle
  push Not at hle
  have huv : v ≠ u := fun h ↦ hij.ne ((H.perm t.castSucc).injective h.symm)
  have hlt := H.pos_lt_of_noncrossing hle hz.le huv t.castSucc
  have hpi : H.pos t.castSucc u = i := (H.perm t.castSucc).symm_apply_apply i
  have hpj : H.pos t.castSucc v = j := (H.perm t.castSucc).symm_apply_apply j
  rw [hpi, hpj] at hlt
  exact lt_asymm hij hlt

private lemma perm_zero_eq_of_prefix_untouched (H : HalfPlaneSweep D G_y G_s y s y1 s1)
    {m : ℕ} {t₀ : Fin H.T}
    (hunt : ∀ t : Fin H.T, t < t₀ → ∀ i : Fin H.K, i.val ≤ m → ¬ H.inEvent t (H.perm 0 i)) :
    ∀ (k : ℕ) (hk : k ≤ t₀.val) (i : Fin H.K), i.val ≤ m →
      H.perm ⟨k, by omega⟩ i = H.perm 0 i := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro hk i hi
    let t : Fin H.T := ⟨k, by omega⟩
    have htlt : t < t₀ := by change k < t₀.val; omega
    have hprev : ∀ j : Fin H.K, j.val ≤ m → H.perm t.castSucc j = H.perm 0 j :=
      fun j hj ↦ ih (by omega) j hj
    have hlo_gt : m < H.lo t := by
      by_contra hle
      push Not at hle
      have hlt_K : H.lo t < H.K := lt_trans (H.lt_idx t) (H.hi_lt t)
      let j : Fin H.K := ⟨H.lo t, hlt_K⟩
      have hj_le : j.val ≤ m := hle
      have hpos : H.pos t.castSucc (H.perm 0 j) = j := by
        rw [← hprev j hj_le]; exact (H.perm t.castSucc).symm_apply_apply j
      exact hunt t htlt j hj_le ⟨by rw [hpos], by rw [hpos]; exact (H.lt_idx t).le⟩
    rw [show (⟨k + 1, by omega⟩ : Fin (H.T + 1)) = t.succ from rfl, H.perm_step]
    rw [reverseIntervalPerm_apply_of_not_mem (H.hi_lt t) (by omega)]
    exact hprev i hi

/-- **Core Barrier Lemma (Claim 1a)**: Let `d₁ : D` minimize `y d` among all strands with
`s d = 1`. If `y d₁ ≤ y1` (so the unique `y`-singleton does not lie strictly above `d₁`), then
no event strictly before `botC ∩ mid d₁` involves `topA` or any strand with `y d < y d₁`. -/
theorem no_event_before_botC_cross_d1 (H : HalfPlaneSweep D G_y G_s y s y1 s1)
    (d₁ : D) (hd₁_s : s d₁ = 1) (hy1 : y d₁ ≤ y1)
    {tC : Fin H.T} (htC : H.inEvent tC .botC ∧ H.inEvent tC (.mid d₁)) :
    ∀ (t : Fin H.T), t < tC → ∀ x : SweepStrand D,
      strandY G_y y x < y d₁ → ¬ H.inEvent t x := by
  classical
  by_contra hcont
  push Not at hcont
  let P : Fin H.T → Prop := fun t ↦ t < tC ∧ ∃ x : SweepStrand D,
    strandY G_y y x < y d₁ ∧ H.inEvent t x
  have hP_nonempty : (Finset.univ.filter P).Nonempty := by
    obtain ⟨t, htlt, x, hxy, hxin⟩ := hcont
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, htlt, x, hxy, hxin⟩⟩
  let t₀ : Fin H.T := (Finset.univ.filter P).min' hP_nonempty
  have ht₀_mem : P t₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hP_nonempty)).2
  have ht₀_min : ∀ t : Fin H.T, t < t₀ → ∀ x : SweepStrand D,
      strandY G_y y x < y d₁ → ¬ H.inEvent t x := by
    intro t htt₀ x hxy hxin
    have hmem : t ∈ Finset.univ.filter P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, lt_trans htt₀ ht₀_mem.1, x, hxy, hxin⟩
    exact not_lt_of_ge (Finset.min'_le _ t hmem) htt₀
  have hd₁_untouched : ∀ t : Fin H.T, t < t₀ → ¬ H.inEvent t (.mid d₁) := by
    intro t htt₀ hin
    have hhi_ne : H.lo t < H.hi t := H.lt_idx t
    let p_d₁ := H.pos t.castSucc (.mid d₁)
    have hother : ∃ j : Fin H.K, H.lo t ≤ j.val ∧ j.val ≤ H.hi t ∧ j ≠ p_d₁ := by
      by_cases hlo : p_d₁.val = H.lo t
      · exact ⟨⟨H.hi t, H.hi_lt t⟩, hhi_ne.le, le_rfl, fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨H.lo t, lt_trans hhi_ne (H.hi_lt t)⟩, le_rfl, hhi_ne.le, fun h ↦
          hlo (congrArg Fin.val h).symm⟩
    obtain ⟨j, hjlo, hjhi, hjne⟩ := hother
    let w := H.perm t.castSucc j
    have hwin : H.inEvent t w := by
      refine ⟨?_, ?_⟩ <;> simpa [pos, w] using (by assumption : _)
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · have hylt := H.strandY_lt_of_inEvent_pair hjlo hlt hin.2
      simp only [p_d₁, pos, Equiv.apply_symm_apply, strandY] at hylt
      exact ht₀_min t htt₀ w hylt hwin
    · have hzlt := H.event_decreasing t hin.1 hgt hjhi
      simp only [pos, Equiv.apply_symm_apply] at hzlt
      have hzlt' : strandZ G_s s w < 1 := by simpa [w, strandZ, hd₁_s] using hzlt
      cases hw : w with
      | topA => rw [hw] at hzlt'; simp only [strandZ] at hzlt'; omega
      | mid d =>
        have := (H.hs_bounds d).1
        rw [hw] at hzlt'; simp only [strandZ] at hzlt'; omega
      | botC =>
        have huniq := H.existsUnique_cross (u := .mid d₁) (v := .botC)
          (by simp only [strandY]; exact Nat.lt_succ_of_le (H.hy_bounds d₁).2)
          (by simp only [strandZ, hd₁_s]; omega)
        have ht_eq : t = tC := (huniq.unique ⟨hin, hw ▸ hwin⟩ ⟨htC.2, htC.1⟩)
        exact (lt_trans htt₀ ht₀_mem.1).ne ht_eq
  let m : ℕ := (H.pos 0 (.mid d₁)).val
  have hprefix_char : ∀ i : Fin H.K, i.val ≤ m →
      strandY G_y y (H.perm 0 i) < y d₁ ∨ H.perm 0 i = .mid d₁ := by
    intro i hi
    rcases eq_or_lt_of_le hi with heq | hlt
    · right
      have hi_eq : i = H.pos 0 (.mid d₁) := Fin.ext heq
      rw [hi_eq]; exact (H.perm 0).apply_symm_apply _
    · left
      have hs := H.start_sorted (show i < H.pos 0 (.mid d₁) from hlt)
      simp only [pos, Equiv.apply_symm_apply, strandY, strandZ, hd₁_s] at hs
      rcases hs with hylt | ⟨hyeq, hzlt⟩
      · exact hylt
      · cases hpi : H.perm 0 i with
        | topA => rw [hpi] at hyeq; dsimp only at hyeq; have := (H.hy_bounds d₁).1; omega
        | botC => rw [hpi] at hyeq; dsimp only at hyeq; have := (H.hy_bounds d₁).2; omega
        | mid d =>
          rw [hpi] at hzlt; dsimp only at hzlt
          have := (H.hs_bounds d).1; omega
  have hunt : ∀ t : Fin H.T, t < t₀ → ∀ i : Fin H.K, i.val ≤ m → ¬ H.inEvent t (H.perm 0 i) := by
    intro t htt₀ i hi
    rcases hprefix_char i hi with hylt | heq
    · exact ht₀_min t htt₀ (H.perm 0 i) hylt
    · rw [heq]; exact hd₁_untouched t htt₀
  have hperm_t₀ : ∀ i : Fin H.K, i.val ≤ m → H.perm t₀.castSucc i = H.perm 0 i :=
    fun i hi ↦ H.perm_zero_eq_of_prefix_untouched hunt t₀.val le_rfl i hi
  obtain ⟨ht₀_lt, x₀, hx₀_y, hx₀_in⟩ := ht₀_mem
  have hx₀_pos0 : (H.pos 0 x₀).val < m :=
    H.pos_lt_pos_of_start_lt (Or.inl (by simpa [strandY] using hx₀_y))
  have hx₀_post₀ : H.pos t₀.castSucc x₀ = H.pos 0 x₀ := by
    apply (H.perm t₀.castSucc).injective
    rw [show H.perm t₀.castSucc (H.pos t₀.castSucc x₀) = x₀ from
      (H.perm t₀.castSucc).apply_symm_apply x₀]
    rw [hperm_t₀ (H.pos 0 x₀) hx₀_pos0.le]
    exact ((H.perm 0).apply_symm_apply x₀).symm
  have hlo_lt_m : H.lo t₀ < m := lt_of_le_of_lt (hx₀_post₀ ▸ hx₀_in.1) hx₀_pos0
  have hhi_le_m : H.hi t₀ ≤ m := by
    by_contra hgt
    push Not at hgt
    let im : Fin H.K := H.pos 0 (.mid d₁)
    have him_eq : H.perm t₀.castSucc im = .mid d₁ := by
      rw [hperm_t₀ im le_rfl]; exact (H.perm 0).apply_symm_apply _
    let jhi : Fin H.K := ⟨H.hi t₀, H.hi_lt t₀⟩
    have hzlt := H.event_decreasing t₀ hlo_lt_m.le (show im < jhi by exact hgt) le_rfl
    rw [him_eq] at hzlt
    simp only [strandZ, hd₁_s] at hzlt
    cases hw : H.perm t₀.castSucc jhi with
    | topA => rw [hw] at hzlt; dsimp only at hzlt; omega
    | mid d => have := (H.hs_bounds d).1; rw [hw] at hzlt; dsimp only at hzlt; omega
    | botC =>
      have hin_d₁ : H.inEvent t₀ (.mid d₁) := by
        have hp : H.pos t₀.castSucc (.mid d₁) = im := by
          apply (H.perm t₀.castSucc).injective
          rw [show H.perm t₀.castSucc (H.pos t₀.castSucc (.mid d₁)) = .mid d₁ from
            (H.perm t₀.castSucc).apply_symm_apply _, him_eq]
        exact ⟨by rw [hp]; exact hlo_lt_m.le, by rw [hp]; exact le_of_lt hgt⟩
      have hin_C : H.inEvent t₀ .botC := by
        have hp : H.pos t₀.castSucc .botC = jhi := by
          apply (H.perm t₀.castSucc).injective
          rw [show H.perm t₀.castSucc (H.pos t₀.castSucc .botC) = .botC from
            (H.perm t₀.castSucc).apply_symm_apply _, hw]
        exact ⟨by rw [hp]; exact (H.lt_idx t₀).le, by rw [hp]⟩
      have huniq := H.existsUnique_cross (u := .mid d₁) (v := .botC)
        (by simp only [strandY]; exact Nat.lt_succ_of_le (H.hy_bounds d₁).2)
        (by simp only [strandZ, hd₁_s]; omega)
      exact ht₀_lt.ne (huniq.unique ⟨hin_d₁, hin_C⟩ ⟨htC.2, htC.1⟩)
  have hhi_ge : H.lo t₀ + 2 ≤ H.hi t₀ := by
    by_contra hlt2
    have heq1 : H.hi t₀ = H.lo t₀ + 1 := by have := H.lt_idx t₀; omega
    apply H.no_fresh_start_pair t₀ heq1
    constructor
    · intro t' ht'
      have hle : H.lo t₀ ≤ m := by omega
      rw [hperm_t₀ ⟨H.lo t₀, by omega⟩ hle]
      exact hunt t' ht' ⟨H.lo t₀, by omega⟩ hle
    · intro t' ht'
      rw [hperm_t₀ ⟨H.hi t₀, H.hi_lt t₀⟩ hhi_le_m]
      exact hunt t' ht' ⟨H.hi t₀, H.hi_lt t₀⟩ hhi_le_m
  let i_lo : Fin H.K := ⟨H.lo t₀, by omega⟩
  let i_mid : Fin H.K := ⟨H.lo t₀ + 1, by omega⟩
  let i_hi : Fin H.K := ⟨H.lo t₀ + 2, by omega⟩
  have hy_lt1 : strandY G_y y (H.perm 0 i_lo) < strandY G_y y (H.perm 0 i_mid) := by
    rw [← hperm_t₀ i_lo (show i_lo.val ≤ m by simp only [i_lo]; omega),
      ← hperm_t₀ i_mid (show i_mid.val ≤ m by simp only [i_mid]; omega)]
    exact H.strandY_lt_of_inEvent_pair le_rfl (by simp [i_lo, i_mid]) (by simp [i_mid]; omega)
  have hy_lt2 : strandY G_y y (H.perm 0 i_mid) < strandY G_y y (H.perm 0 i_hi) := by
    rw [← hperm_t₀ i_mid (show i_mid.val ≤ m by simp only [i_mid]; omega),
      ← hperm_t₀ i_hi (show i_hi.val ≤ m by simp only [i_hi]; omega)]
    exact H.strandY_lt_of_inEvent_pair (by simp [i_mid]) (by simp [i_mid, i_hi])
      (by simp [i_hi]; omega)
  have hmid_lt_yd₁ : strandY G_y y (H.perm 0 i_mid) < y d₁ := by
    rcases hprefix_char i_mid (show i_mid.val ≤ m by simp only [i_mid]; omega) with h | heq
    · exact h
    · have : i_mid = H.pos 0 (.mid d₁) := (H.perm 0).injective (heq.trans
        ((H.perm 0).apply_symm_apply _).symm)
      have hm_eq : H.lo t₀ + 1 = m := congrArg Fin.val this
      omega
  cases hmid : H.perm 0 i_mid with
  | topA => simp [hmid, strandY] at hy_lt1
  | botC => simp [hmid, strandY] at hmid_lt_yd₁; have := (H.hy_bounds d₁).2; omega
  | mid d₀ =>
    have hcard1 : (Finset.univ.filter fun d' : D ↦ y d' = y d₀).card = 1 := by
      refine Finset.card_eq_one.mpr ⟨d₀, Finset.ext fun d' ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hy' ↦ ?_, fun h ↦ by rw [h]⟩
      let j' := H.pos 0 (.mid d')
      have hj'_eq : j' = i_mid := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hj'_le : j' ≤ i_lo := by
            change j'.val ≤ H.lo t₀
            have : j'.val < H.lo t₀ + 1 := hlt
            omega
          have hyl : strandY G_y y (H.perm 0 j') ≤ strandY G_y y (H.perm 0 i_lo) := by
            rcases eq_or_lt_of_le hj'_le with heq | hlt'
            · rw [heq]
            · rcases H.start_sorted hlt' with h | ⟨h, _⟩ <;> omega
          simp only [j', pos, Equiv.apply_symm_apply, strandY, hmid] at hyl hy_lt1
          omega
        · have hj'_ge : i_hi ≤ j' := by
            change H.lo t₀ + 2 ≤ j'.val
            have : H.lo t₀ + 1 < j'.val := hgt
            omega
          have hyr : strandY G_y y (H.perm 0 i_hi) ≤ strandY G_y y (H.perm 0 j') := by
            rcases eq_or_lt_of_le hj'_ge with heq | hlt'
            · rw [heq]
            · rcases H.start_sorted hlt' with h | ⟨h, _⟩ <;> omega
          simp only [j', pos, Equiv.apply_symm_apply, strandY, hmid] at hyr hy_lt2
          omega
      have hmeq : SweepStrand.mid d' = SweepStrand.mid d₀ := by
        rw [← hmid, ← hj'_eq]; exact ((H.perm 0).apply_symm_apply _).symm
      exact SweepStrand.mid.inj hmeq
    have hd₀_y1 : y d₀ = y1 := H.hy1_uniq d₀ hcard1
    simp only [hmid, strandY] at hmid_lt_yd₁
    omega

/-- Vertical reflection of a `HalfPlaneSweep` (`topA ↔ botC`, `y ↦ G_y + 1 - y`,
`s ↦ G_s + 1 - s`, slot `i ↦ Fin.rev i`). -/
private def flipVertical (H : HalfPlaneSweep D G_y G_s y s y1 s1) :
    HalfPlaneSweep D G_y G_s (fun d ↦ G_y + 1 - y d) (fun d ↦ G_s + 1 - s d)
      (G_y + 1 - y1) (G_s + 1 - s1) :=
  let flipS : SweepStrand D ≃ SweepStrand D :=
    { toFun := fun x ↦ match x with | .topA => .botC | .mid d => .mid d | .botC => .topA
      invFun := fun x ↦ match x with | .topA => .botC | .mid d => .mid d | .botC => .topA
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  have hY : ∀ x : SweepStrand D,
      strandY G_y (fun d ↦ G_y + 1 - y d) (flipS x) = G_y + 1 - strandY G_y y x := fun x ↦ by
    cases x <;> simp [flipS, strandY]
  have hZ : ∀ x : SweepStrand D,
      strandZ G_s (fun d ↦ G_s + 1 - s d) (flipS x) = G_s + 1 - strandZ G_s s x := fun x ↦ by
    cases x <;> simp [flipS, strandZ]
  have hY_le : ∀ x : SweepStrand D, strandY G_y y x ≤ G_y + 1 := fun x ↦ by
    cases x with
    | topA => simp [strandY]
    | mid d => simp [strandY]; have := (H.hy_bounds d).2; omega
    | botC => simp [strandY]
  have hZ_le : ∀ x : SweepStrand D, strandZ G_s s x ≤ G_s + 1 := fun x ↦ by
    cases x with
    | topA => simp [strandZ]
    | mid d => simp [strandZ]; have := (H.hs_bounds d).2; omega
    | botC => simp [strandZ]
  have hrev_rev : ∀ (t : Fin H.T) (i : Fin H.K),
      (reverseIntervalPerm (H.lo t) (H.hi t) (H.hi_lt t) i.rev).rev =
        reverseIntervalPerm (H.K - 1 - H.hi t) (H.K - 1 - H.lo t)
          (by have := H.hi_lt t; have := H.lt_idx t; omega) i := by
    intro t i
    have hlt := H.lt_idx t
    have hhi := H.hi_lt t
    apply Fin.ext
    by_cases hmem : H.K - 1 - H.hi t ≤ i.val ∧ i.val ≤ H.K - 1 - H.lo t
    · have hmem' : H.lo t ≤ i.rev.val ∧ i.rev.val ≤ H.hi t := by
        simp only [Fin.val_rev]; omega
      rw [Fin.val_rev, reverseIntervalPerm_apply_of_mem hhi hmem'.1 hmem'.2,
        reverseIntervalPerm_apply_of_mem (by omega) hmem.1 hmem.2, Fin.val_rev]
      omega
    · have hnot' : ¬ (H.lo t ≤ i.rev.val ∧ i.rev.val ≤ H.hi t) := by
        simp only [Fin.val_rev]; omega
      rw [reverseIntervalPerm_apply_of_not_mem hhi hnot',
        reverseIntervalPerm_apply_of_not_mem (by omega) hmem, Fin.rev_rev]
  { hy_bounds := fun d ↦ by have := H.hy_bounds d; omega
    hs_bounds := fun d ↦ by have := H.hs_bounds d; omega
    hpair_inj := fun d₁ d₂ hy' hs' ↦ by
      have h1 := H.hy_bounds d₁; have h2 := H.hy_bounds d₂
      have g1 := H.hs_bounds d₁; have g2 := H.hs_bounds d₂
      exact H.hpair_inj d₁ d₂ (by omega) (by omega)
    hy1_uniq := fun d hc ↦ by
      have heq : (Finset.univ.filter fun d' : D ↦ G_y + 1 - y d' = G_y + 1 - y d) =
          (Finset.univ.filter fun d' : D ↦ y d' = y d) := by
        ext d'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := H.hy_bounds d'; have h2 := H.hy_bounds d; omega
      rw [heq] at hc
      rw [H.hy1_uniq d hc]
    hs1_uniq := fun d hc ↦ by
      have heq : (Finset.univ.filter fun d' : D ↦ G_s + 1 - s d' = G_s + 1 - s d) =
          (Finset.univ.filter fun d' : D ↦ s d' = s d) := by
        ext d'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := H.hs_bounds d'; have h2 := H.hs_bounds d; omega
      rw [heq] at hc
      rw [H.hs1_uniq d hc]
    hy_dup := by obtain ⟨d₁, d₂, hne, heq⟩ := H.hy_dup; exact ⟨d₁, d₂, hne, by rw [heq]⟩
    hs_dup := by obtain ⟨d₁, d₂, hne, heq⟩ := H.hs_dup; exact ⟨d₁, d₂, hne, by rw [heq]⟩
    K := H.K
    T := H.T
    lo := fun t ↦ H.K - 1 - H.hi t
    hi := fun t ↦ H.K - 1 - H.lo t
    lt_idx := fun t ↦ by have := H.lt_idx t; have := H.hi_lt t; omega
    hi_lt := fun t ↦ by have := H.lt_idx t; have := H.hi_lt t; omega
    perm := fun k ↦ (Fin.revPerm.trans (H.perm k)).trans flipS
    perm_step := fun t i ↦ by
      simp only [Equiv.trans_apply, Fin.revPerm_apply]
      rw [H.perm_step, ← hrev_rev t i, Fin.rev_rev]
    start_sorted := fun {i j} hij ↦ by
      simp only [Equiv.trans_apply, Fin.revPerm_apply, hY, hZ]
      have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
      have hYi := hY_le (H.perm 0 i.rev); have hYj := hY_le (H.perm 0 j.rev)
      have hZi := hZ_le (H.perm 0 i.rev); have hZj := hZ_le (H.perm 0 j.rev)
      rcases H.start_sorted hrev with hlt | ⟨heq, hlt⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩
    end_sorted := fun {i j} hij ↦ by
      simp only [Equiv.trans_apply, Fin.revPerm_apply, hY, hZ]
      have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
      have hYi := hY_le (H.perm (Fin.last H.T) i.rev)
      have hYj := hY_le (H.perm (Fin.last H.T) j.rev)
      have hZi := hZ_le (H.perm (Fin.last H.T) i.rev)
      have hZj := hZ_le (H.perm (Fin.last H.T) j.rev)
      rcases H.end_sorted hrev with hlt | ⟨heq, hlt⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩
    event_decreasing := fun t {i j} hi hij hj ↦ by
      simp only [Equiv.trans_apply, Fin.revPerm_apply, hZ]
      have hlt := H.lt_idx t; have hhi := H.hi_lt t
      have hdec := H.event_decreasing t (i := j.rev) (j := i.rev)
        (by simp [Fin.val_rev]; omega) (Fin.rev_lt_rev.mpr hij) (by simp [Fin.val_rev]; omega)
      have hZi := hZ_le (H.perm t.castSucc i.rev)
      have hZj := hZ_le (H.perm t.castSucc j.rev)
      omega
    no_fresh_start_pair := fun t h1 ⟨hL, hR⟩ ↦ by
      have hlt := H.lt_idx t; have hhi := H.hi_lt t
      have h1' : H.hi t = H.lo t + 1 := by omega
      apply H.no_fresh_start_pair t h1'
      have hmem_iff : ∀ (t' : Fin H.T) (x : SweepStrand D),
          (H.K - 1 - H.hi t' ≤
              (((Fin.revPerm.trans (H.perm t'.castSucc)).trans flipS).symm (flipS x)).val ∧
            (((Fin.revPerm.trans (H.perm t'.castSucc)).trans flipS).symm (flipS x)).val ≤
              H.K - 1 - H.lo t') ↔
          (H.lo t' ≤ ((H.perm t'.castSucc).symm x).val ∧
            ((H.perm t'.castSucc).symm x).val ≤ H.hi t') := fun t' x ↦ by
        simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply, Fin.revPerm_symm,
          Fin.revPerm_apply, Fin.val_rev]
        have := H.lt_idx t'; have := H.hi_lt t'; have := ((H.perm t'.castSucc).symm x).isLt; omega
      have hrev_lo : (⟨H.K - 1 - H.hi t, by omega⟩ : Fin H.K).rev = ⟨H.hi t, hhi⟩ :=
        Fin.ext (by simp [Fin.val_rev]; omega)
      have hrev_hi : (⟨H.K - 1 - H.lo t, by omega⟩ : Fin H.K).rev = ⟨H.lo t, by omega⟩ :=
        Fin.ext (by simp [Fin.val_rev]; omega)
      refine ⟨fun t' ht' h ↦ hR t' ht' ?_, fun t' ht' h ↦ hL t' ht' ?_⟩
      · simpa only [Equiv.trans_apply, Fin.revPerm_apply, hrev_hi, hmem_iff] using h
      · simpa only [Equiv.trans_apply, Fin.revPerm_apply, hrev_lo, hmem_iff] using h
    no_fresh_end_pair := fun t h1 ⟨hL, hR⟩ ↦ by
      have hlt := H.lt_idx t; have hhi := H.hi_lt t
      have h1' : H.hi t = H.lo t + 1 := by omega
      apply H.no_fresh_end_pair t h1'
      have hmem_iff : ∀ (t' : Fin H.T) (x : SweepStrand D),
          (H.K - 1 - H.hi t' ≤
              (((Fin.revPerm.trans (H.perm t'.castSucc)).trans flipS).symm (flipS x)).val ∧
            (((Fin.revPerm.trans (H.perm t'.castSucc)).trans flipS).symm (flipS x)).val ≤
              H.K - 1 - H.lo t') ↔
          (H.lo t' ≤ ((H.perm t'.castSucc).symm x).val ∧
            ((H.perm t'.castSucc).symm x).val ≤ H.hi t') := fun t' x ↦ by
        simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply, Fin.revPerm_symm,
          Fin.revPerm_apply, Fin.val_rev]
        have := H.lt_idx t'; have := H.hi_lt t'; have := ((H.perm t'.castSucc).symm x).isLt; omega
      have hrev_lo : (⟨H.K - 1 - H.hi t, by omega⟩ : Fin H.K).rev = ⟨H.hi t, hhi⟩ :=
        Fin.ext (by simp [Fin.val_rev]; omega)
      have hrev_hi : (⟨H.K - 1 - H.lo t, by omega⟩ : Fin H.K).rev = ⟨H.lo t, by omega⟩ :=
        Fin.ext (by simp [Fin.val_rev]; omega)
      refine ⟨fun t' ht' h ↦ hR t' ht' ?_, fun t' ht' h ↦ hL t' ht' ?_⟩
      · simpa only [Equiv.trans_apply, Fin.revPerm_apply, hrev_hi, hmem_iff] using h
      · simpa only [Equiv.trans_apply, Fin.revPerm_apply, hrev_lo, hmem_iff] using h }

/-- Time reversal of a `HalfPlaneSweep` (`t ↦ Fin.rev t`, `topA ↔ botC`, `y ↔ s`). -/
private def reverseTime (H : HalfPlaneSweep D G_y G_s y s y1 s1) :
    HalfPlaneSweep D G_s G_y s y s1 y1 :=
  let flipS : SweepStrand D ≃ SweepStrand D :=
    { toFun := fun x ↦ match x with | .topA => .botC | .mid d => .mid d | .botC => .topA
      invFun := fun x ↦ match x with | .topA => .botC | .mid d => .mid d | .botC => .topA
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  have hY : ∀ x : SweepStrand D, strandY G_s s (flipS x) = strandZ G_s s x := fun x ↦ by
    cases x <;> rfl
  have hZ : ∀ x : SweepStrand D, strandZ G_y y (flipS x) = strandY G_y y x := fun x ↦ by
    cases x <;> rfl
  have hrev_cast : ∀ t : Fin H.T, t.castSucc.rev = t.rev.succ := fun t ↦
    Fin.ext (by simp [Fin.val_rev]; omega)
  have hrev_succ : ∀ t : Fin H.T, t.succ.rev = t.rev.castSucc := fun t ↦
    Fin.ext (by simp [Fin.val_rev])
  have hmem_succ_iff : ∀ (t : Fin H.T) (x : SweepStrand D),
      (H.lo t ≤ ((H.perm t.succ).symm x).val ∧ ((H.perm t.succ).symm x).val ≤ H.hi t) ↔
        H.inEvent t x := fun t x ↦ by
    change (H.lo t ≤ (H.pos t.succ x).val ∧ (H.pos t.succ x).val ≤ H.hi t) ↔ _
    rw [H.pos_step]
    by_cases h : H.lo t ≤ (H.pos t.castSucc x).val ∧ (H.pos t.castSucc x).val ≤ H.hi t
    · rw [reverseIntervalPerm_apply_of_mem (H.hi_lt t) h.1 h.2]
      exact ⟨fun _ ↦ h, fun _ ↦ ⟨by omega, by omega⟩⟩
    · rw [reverseIntervalPerm_apply_of_not_mem (H.hi_lt t) h]
      exact ⟨fun h' ↦ False.elim (h h'), fun h' ↦ False.elim (h h')⟩
  { hy_bounds := H.hs_bounds
    hs_bounds := H.hy_bounds
    hpair_inj := fun d₁ d₂ hs' hy' ↦ H.hpair_inj d₁ d₂ hy' hs'
    hy1_uniq := H.hs1_uniq
    hs1_uniq := H.hy1_uniq
    hy_dup := H.hs_dup
    hs_dup := H.hy_dup
    K := H.K
    T := H.T
    lo := fun t ↦ H.lo t.rev
    hi := fun t ↦ H.hi t.rev
    lt_idx := fun t ↦ H.lt_idx t.rev
    hi_lt := fun t ↦ H.hi_lt t.rev
    perm := fun k ↦ (H.perm k.rev).trans flipS
    perm_step := fun t i ↦ by
      simp only [Equiv.trans_apply, hrev_cast, hrev_succ]
      rw [H.perm_step t.rev, reverseIntervalPerm_involutive]
    start_sorted := fun {i j} hij ↦ by
      have h0 : (0 : Fin (H.T + 1)).rev = Fin.last H.T := Fin.ext (by simp)
      simp only [Equiv.trans_apply, h0, hY, hZ]
      exact H.end_sorted hij
    end_sorted := fun {i j} hij ↦ by
      have hL : (Fin.last H.T).rev = (0 : Fin (H.T + 1)) := Fin.ext (by simp)
      simp only [Equiv.trans_apply, hL, hY, hZ]
      exact H.start_sorted hij
    event_decreasing := fun t {i j} hi hij hj ↦ by
      simp only [Equiv.trans_apply, hrev_cast, hZ]
      rw [H.perm_step t.rev, H.perm_step t.rev]
      let i' := reverseIntervalPerm (H.lo t.rev) (H.hi t.rev) (H.hi_lt t.rev) j
      let j' := reverseIntervalPerm (H.lo t.rev) (H.hi t.rev) (H.hi_lt t.rev) i
      have hi' : H.lo t.rev ≤ i'.val := by
        rw [reverseIntervalPerm_apply_of_mem (H.hi_lt t.rev) (le_trans hi hij.le) hj]; omega
      have hj' : j'.val ≤ H.hi t.rev := by
        rw [reverseIntervalPerm_apply_of_mem (H.hi_lt t.rev) hi (le_trans hij.le hj)]; omega
      have hij' : i' < j' :=
        (reverseIntervalPerm_lt_iff_of_both (H.hi_lt t.rev)
          ⟨le_trans hi hij.le, hj⟩ ⟨hi, le_trans hij.le hj⟩).mpr hij
      exact H.strandY_lt_of_inEvent_pair hi' hij' hj'
    no_fresh_start_pair := fun t h1 ⟨hL, hR⟩ ↦ by
      apply H.no_fresh_end_pair t.rev h1
      have hlo_lt : H.lo t.rev < H.K := lt_trans (H.lt_idx t.rev) (H.hi_lt t.rev)
      have hrev_lo : reverseIntervalPerm (H.lo t.rev) (H.hi t.rev) (H.hi_lt t.rev)
          ⟨H.lo t.rev, hlo_lt⟩ = ⟨H.hi t.rev, H.hi_lt t.rev⟩ :=
        Fin.ext (by
          rw [reverseIntervalPerm_apply_of_mem (H.hi_lt t.rev)
            (show H.lo t.rev ≤ (⟨H.lo t.rev, hlo_lt⟩ : Fin H.K).val from le_rfl)
            (show (⟨H.lo t.rev, hlo_lt⟩ : Fin H.K).val ≤ H.hi t.rev from (H.lt_idx t.rev).le)]
          dsimp; omega)
      have hrev_hi : reverseIntervalPerm (H.lo t.rev) (H.hi t.rev) (H.hi_lt t.rev)
          ⟨H.hi t.rev, H.hi_lt t.rev⟩ = ⟨H.lo t.rev, hlo_lt⟩ :=
        Fin.ext (by
          rw [reverseIntervalPerm_apply_of_mem (H.hi_lt t.rev)
            (show H.lo t.rev ≤ (⟨H.hi t.rev, H.hi_lt t.rev⟩ : Fin H.K).val from (H.lt_idx t.rev).le)
            (show (⟨H.hi t.rev, H.hi_lt t.rev⟩ : Fin H.K).val ≤ H.hi t.rev from le_rfl)]
          dsimp; omega)
      refine ⟨fun t' ht' h ↦ hR t'.rev (by simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr ht') ?_,
        fun t' ht' h ↦ hL t'.rev (by simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr ht') ?_⟩
      · simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
          hrev_cast, Fin.rev_rev, H.perm_step t.rev, hrev_hi]
        exact (hmem_succ_iff t' _).mpr h
      · simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
          hrev_cast, Fin.rev_rev, H.perm_step t.rev, hrev_lo]
        exact (hmem_succ_iff t' _).mpr h
    no_fresh_end_pair := fun t h1 ⟨hL, hR⟩ ↦ by
      apply H.no_fresh_start_pair t.rev h1
      have hlo_lt : H.lo t.rev < H.K := lt_trans (H.lt_idx t.rev) (H.hi_lt t.rev)
      have hrev_lo : reverseIntervalPerm (H.lo t.rev) (H.hi t.rev) (H.hi_lt t.rev)
          ⟨H.lo t.rev, hlo_lt⟩ = ⟨H.hi t.rev, H.hi_lt t.rev⟩ :=
        Fin.ext (by
          rw [reverseIntervalPerm_apply_of_mem (H.hi_lt t.rev)
            (show H.lo t.rev ≤ (⟨H.lo t.rev, hlo_lt⟩ : Fin H.K).val from le_rfl)
            (show (⟨H.lo t.rev, hlo_lt⟩ : Fin H.K).val ≤ H.hi t.rev from (H.lt_idx t.rev).le)]
          dsimp; omega)
      have hrev_hi : reverseIntervalPerm (H.lo t.rev) (H.hi t.rev) (H.hi_lt t.rev)
          ⟨H.hi t.rev, H.hi_lt t.rev⟩ = ⟨H.lo t.rev, hlo_lt⟩ :=
        Fin.ext (by
          rw [reverseIntervalPerm_apply_of_mem (H.hi_lt t.rev)
            (show H.lo t.rev ≤ (⟨H.hi t.rev, H.hi_lt t.rev⟩ : Fin H.K).val from (H.lt_idx t.rev).le)
            (show (⟨H.hi t.rev, H.hi_lt t.rev⟩ : Fin H.K).val ≤ H.hi t.rev from le_rfl)]
          dsimp; omega)
      refine ⟨fun t' ht' h ↦ hR t'.rev (by simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr ht') ?_,
        fun t' ht' h ↦ hL t'.rev (by simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr ht') ?_⟩
      · simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
          hrev_cast, Fin.rev_rev, H.perm_step t.rev, hrev_hi]
        exact (hmem_succ_iff t' _).mpr h
      · simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
          hrev_cast, Fin.rev_rev, H.perm_step t.rev, hrev_lo]
        exact (hmem_succ_iff t' _).mpr h }

private lemma not_all_cross_botC_at_single_event (H : HalfPlaneSweep D G_y G_s y s y1 s1)
    (t₀ : Fin H.T) (hall : ∀ d : D, H.inEvent t₀ (.mid d)) : False := by
  obtain ⟨d₁, d₂, hne, hy⟩ := H.hy_dup
  have h1 := hall d₁
  have h2 := hall d₂
  have hpos_ne : H.pos t₀.castSucc (.mid d₁) ≠ H.pos t₀.castSucc (.mid d₂) :=
    fun h ↦ hne (SweepStrand.mid.inj ((H.perm t₀.castSucc).symm.injective h))
  rcases lt_or_gt_of_ne hpos_ne with hlt | hgt
  · have hylt := H.strandY_lt_of_inEvent_pair h1.1 hlt h2.2
    simp only [pos, Equiv.apply_symm_apply, strandY] at hylt
    omega
  · have hylt := H.strandY_lt_of_inEvent_pair h2.1 hgt h1.2
    simp only [pos, Equiv.apply_symm_apply, strandY] at hylt
    omega

private lemma cross_order_of_noncrossing (H : HalfPlaneSweep D G_y G_s y s y1 s1)
    {u v : SweepStrand D} {t₁ t₂ : Fin H.T}
    (hu : u ≠ .topA) (hv : v ≠ .topA)
    (hy : strandY G_y y u ≤ strandY G_y y v) (hz : strandZ G_s s u ≤ strandZ G_s s v)
    (h1 : H.inEvent t₁ .topA ∧ H.inEvent t₁ u) (h2 : H.inEvent t₂ .topA ∧ H.inEvent t₂ v) :
    t₁ ≤ t₂ := by
  have hlt_y_of_ne : ∀ w : SweepStrand D, w ≠ .topA →
      strandY G_y y .topA < strandY G_y y w := fun w hw ↦ by
    cases w with
    | topA => exact False.elim (hw rfl)
    | mid d => simp only [strandY]; exact (H.hy_bounds d).1
    | botC => simp only [strandY]; omega
  have hlt_z_of_ne : ∀ w : SweepStrand D, w ≠ .topA →
      strandZ G_s s w < strandZ G_s s .topA := fun w hw ↦ by
    cases w with
    | topA => exact False.elim (hw rfl)
    | mid d => simp only [strandZ]; exact Nat.lt_succ_of_le (H.hs_bounds d).2
    | botC => simp only [strandZ]; omega
  by_cases huv : u = v
  · subst huv
    exact le_of_eq ((H.existsUnique_cross (hlt_y_of_ne u hu) (hlt_z_of_ne u hu)).unique h1 h2)
  · by_contra hgt
    push Not at hgt
    have hz_uA := hlt_z_of_ne u hu
    have hz_vA := hlt_z_of_ne v hv
    have hAv : H.pos t₂.castSucc .topA < H.pos t₂.castSucc v := by
      by_contra hle
      push Not at hle
      have hvA : H.pos t₂.castSucc v < H.pos t₂.castSucc .topA :=
        lt_of_le_of_ne hle fun heq ↦ hv ((H.perm t₂.castSucc).symm.injective heq)
      exact H.not_both_inEvent_of_strandZ_le t₂ hvA hz_vA.le ⟨h2.2, h2.1⟩
    have hA_after : H.pos t₂.succ v < H.pos t₂.succ .topA :=
      ((H.pos_lt_iff_step t₂ v .topA).1 ⟨h2.2, h2.1⟩).mpr hAv
    have hA_at_t₁ : H.pos t₁.castSucc v < H.pos t₁.castSucc .topA :=
      H.pos_lt_monotone_of_strandZ_le hz_vA.le
        (show t₂.succ ≤ t₁.castSucc by change t₂.val + 1 ≤ t₁.val; exact hgt) hA_after
    have huv_t₁ := H.pos_lt_of_noncrossing hy hz huv t₁.castSucc
    have huA_t₁ : H.pos t₁.castSucc u < H.pos t₁.castSucc .topA := lt_trans huv_t₁ hA_at_t₁
    exact H.not_both_inEvent_of_strandZ_le t₁ huA_t₁ hz_uA.le ⟨h1.2, h1.1⟩

private def flipStrand {D : Type*} : SweepStrand D → SweepStrand D
  | .topA => .botC
  | .mid d => .mid d
  | .botC => .topA

private lemma flipVertical_inEvent (H : HalfPlaneSweep D G_y G_s y s y1 s1)
    (t : Fin H.T) (x : SweepStrand D) (hx : H.inEvent t x) :
    H.flipVertical.inEvent t (flipStrand x) := by
  have hpos : (H.flipVertical.pos t.castSucc (flipStrand x)).val =
      H.K - ((H.pos t.castSucc x).val + 1) := by
    cases x <;>
      exact Fin.val_rev ((H.perm t.castSucc).symm _)
  change H.K - 1 - H.hi t ≤ (H.flipVertical.pos t.castSucc (flipStrand x)).val ∧
    (H.flipVertical.pos t.castSucc (flipStrand x)).val ≤ H.K - 1 - H.lo t
  rw [hpos]
  have := H.lt_idx t; have := H.hi_lt t; have := (H.pos t.castSucc x).isLt
  have h1 := hx.1; have h2 := hx.2
  exact ⟨by omega, by omega⟩

private lemma reverseTime_inEvent (H : HalfPlaneSweep D G_y G_s y s y1 s1)
    (t : Fin H.T) (x : SweepStrand D) (hx : H.inEvent t x) :
    H.reverseTime.inEvent t.rev (flipStrand x) := by
  have hcast : t.rev.castSucc.rev = t.succ := Fin.ext (by simp [Fin.val_rev]; omega)
  have hpos : (H.reverseTime.pos t.rev.castSucc (flipStrand x)).val =
      (H.pos t.succ x).val := by
    cases x <;>
      exact congrArg (fun k ↦ ((H.perm k).symm _).val) hcast
  change H.lo t.rev.rev ≤ (H.reverseTime.pos t.rev.castSucc (flipStrand x)).val ∧
    (H.reverseTime.pos t.rev.castSucc (flipStrand x)).val ≤ H.hi t.rev.rev
  rw [Fin.rev_rev, hpos, H.pos_step, reverseIntervalPerm_apply_of_mem (H.hi_lt t) hx.1 hx.2]
  have := H.lt_idx t; have := H.hi_lt t
  have h1 := hx.1; have h2 := hx.2
  exact ⟨by omega, by omega⟩

/-- **Clause (I)**: `y dm < y1 ∨ s1 < s e1`, where `dm` maximizes `y` among `{s = G_s}` and
`e1` minimizes `s` among `{y = 1}`. -/
theorem clause_I (H : HalfPlaneSweep D G_y G_s y s y1 s1)
    (dm : D) (hdm_s : s dm = G_s) (_hdm_max : ∀ d : D, s d = G_s → y d ≤ y dm)
    (e1 : D) (he1_y : y e1 = 1) (_he1_min : ∀ d : D, y d = 1 → s e1 ≤ s d) :
    y dm < y1 ∨ s1 < s e1 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hy1_le, hs1_ge⟩ := hnot
  obtain ⟨t_Adm, ht_Adm, _⟩ := H.existsUnique_cross (u := .topA) (v := .mid dm)
    (by simp only [strandY]; exact (H.hy_bounds dm).1)
    (by simp only [strandZ]; exact Nat.lt_succ_of_le (H.hs_bounds dm).2)
  obtain ⟨t_Ae1, ht_Ae1, _⟩ := H.existsUnique_cross (u := .topA) (v := .mid e1)
    (by simp only [strandY]; exact (H.hy_bounds e1).1)
    (by simp only [strandZ]; exact Nat.lt_succ_of_le (H.hs_bounds e1).2)
  have hle_Ae1_Adm : t_Ae1 ≤ t_Adm := H.cross_order_of_noncrossing (by simp) (by simp)
    (by simp only [strandY, he1_y]; exact (H.hy_bounds dm).1)
    (by simp only [strandZ, hdm_s]; exact (H.hs_bounds e1).2) ht_Ae1 ht_Adm
  -- Claim 1b via flipVertical: no event `< t_Adm` involves `botC`.
  have hC_ge : ∀ t : Fin H.T, H.inEvent t .botC → t_Adm ≤ t := by
    intro t htC
    by_contra hlt
    push Not at hlt
    exact H.flipVertical.no_event_before_botC_cross_d1 dm
      (by have := (H.hs_bounds dm).1; omega)
      (by have := (H.hy_bounds dm).2; omega)
      (tC := t_Adm)
      ⟨H.flipVertical_inEvent t_Adm .topA ht_Adm.1,
       H.flipVertical_inEvent t_Adm (.mid dm) ht_Adm.2⟩
      t hlt .topA (by simp only [strandY]; have := (H.hy_bounds dm).2; omega)
      (H.flipVertical_inEvent t .botC htC)
  -- Claim 2a via reverseTime: no event `> t_Ae1` involves `botC`.
  have hC_le : ∀ t : Fin H.T, H.inEvent t .botC → t ≤ t_Ae1 := by
    intro t htC
    by_contra hgt
    push Not at hgt
    exact H.reverseTime.no_event_before_botC_cross_d1 e1 he1_y hs1_ge
      (tC := t_Ae1.rev)
      ⟨H.reverseTime_inEvent t_Ae1 .topA ht_Ae1.1,
       H.reverseTime_inEvent t_Ae1 (.mid e1) ht_Ae1.2⟩
      t.rev (Fin.rev_lt_rev.mpr hgt) .topA (by simp only [strandY]; exact (H.hs_bounds e1).1)
      (H.reverseTime_inEvent t .botC htC)
  -- Every `mid d` crosses `botC` at some event `t`, forcing `t = t_Adm = t_Ae1`.
  refine H.not_all_cross_botC_at_single_event t_Adm fun d ↦ ?_
  obtain ⟨td, htd, _⟩ := H.existsUnique_cross (u := .mid d) (v := .botC)
    (by simp only [strandY]; exact Nat.lt_succ_of_le (H.hy_bounds d).2)
    (by simp only [strandZ]; exact (H.hs_bounds d).1)
  have hge := hC_ge td htd.2
  have hle := hC_le td htd.2
  have heq : td = t_Adm := le_antisymm (le_trans hle hle_Ae1_Adm) hge
  exact heq ▸ htd.1

/-- **Clause (II)**: `y1 < y d1 ∨ s em < s1`, where `d1` minimizes `y` among `{s = 1}` and
`em` maximizes `s` among `{y = G_y}`. -/
theorem clause_II (H : HalfPlaneSweep D G_y G_s y s y1 s1)
    (d1 : D) (hd1_s : s d1 = 1) (hd1_min : ∀ d : D, s d = 1 → y d1 ≤ y d)
    (em : D) (hem_y : y em = G_y) (hem_max : ∀ d : D, y d = G_y → s d ≤ s em) :
    y1 < y d1 ∨ s em < s1 := by
  have h := H.flipVertical.clause_I d1
    (by have := (H.hs_bounds d1).1; omega)
    (fun d hd ↦ by
      have h1 := H.hs_bounds d; have h2 := H.hy_bounds d; have h3 := H.hy_bounds d1
      have : s d = 1 := by omega
      have := hd1_min d this; omega)
    em
    (by have := (H.hy_bounds em).1; omega)
    (fun d hd ↦ by
      have h1 := H.hy_bounds d; have h2 := H.hs_bounds d; have h3 := H.hs_bounds em
      have : y d = G_y := by omega
      have := hem_max d this; omega)
  have h1 := H.hy_bounds d1; have h2 := H.hs_bounds em
  rcases h with hlt | hlt
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- **Clause (III)**: `y dm < y1 ∨ y1 < y d1`, where `d1` minimizes `y` among `{s = 1}` and
`dm` maximizes `y` among `{s = G_s}`. -/
theorem clause_III (H : HalfPlaneSweep D G_y G_s y s y1 s1)
    (d1 : D) (hd1_s : s d1 = 1) (_hd1_min : ∀ d : D, s d = 1 → y d1 ≤ y d)
    (dm : D) (hdm_s : s dm = G_s) (_hdm_max : ∀ d : D, s d = G_s → y d ≤ y dm) :
    y dm < y1 ∨ y1 < y d1 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hy1_le, hy1_ge⟩ := hnot
  obtain ⟨t_Cd1, ht_Cd1, _⟩ := H.existsUnique_cross (u := .mid d1) (v := .botC)
    (by simp only [strandY]; exact Nat.lt_succ_of_le (H.hy_bounds d1).2)
    (by simp only [strandZ, hd1_s]; omega)
  obtain ⟨t_Adm, ht_Adm, _⟩ := H.existsUnique_cross (u := .topA) (v := .mid dm)
    (by simp only [strandY]; exact (H.hy_bounds dm).1)
    (by simp only [strandZ]; exact Nat.lt_succ_of_le (H.hs_bounds dm).2)
  -- Claim 1a: no event `< t_Cd1` involves `topA`.
  have hA_ge : ∀ t : Fin H.T, H.inEvent t .topA → t_Cd1 ≤ t := by
    intro t htA
    by_contra hlt
    push Not at hlt
    exact H.no_event_before_botC_cross_d1 d1 hd1_s hy1_ge ⟨ht_Cd1.2, ht_Cd1.1⟩
      t hlt .topA (by simp only [strandY]; exact (H.hy_bounds d1).1) htA
  -- Claim 1b (via flipVertical): no event `< t_Adm` involves `botC`.
  have hC_ge : ∀ t : Fin H.T, H.inEvent t .botC → t_Adm ≤ t := by
    intro t htC
    by_contra hlt
    push Not at hlt
    exact H.flipVertical.no_event_before_botC_cross_d1 dm
      (by have := (H.hs_bounds dm).1; omega)
      (by have := (H.hy_bounds dm).2; omega)
      (tC := t_Adm)
      ⟨H.flipVertical_inEvent t_Adm .topA ht_Adm.1,
       H.flipVertical_inEvent t_Adm (.mid dm) ht_Adm.2⟩
      t hlt .topA (by simp only [strandY]; have := (H.hy_bounds dm).2; omega)
      (H.flipVertical_inEvent t .botC htC)
  have ht_eq : t_Cd1 = t_Adm :=
    le_antisymm (hA_ge t_Adm ht_Adm.1) (hC_ge t_Cd1 ht_Cd1.2)
  have hKpos : 0 < H.K := by have := H.hi_lt t_Adm; omega
  let z0 : Fin H.K := ⟨0, hKpos⟩
  let zL : Fin H.K := ⟨H.K - 1, by omega⟩
  -- Neither `topA` nor `botC` moved before `t_Adm`, so they sit at slots `0` and `K - 1`.
  have hA_zero : H.pos t_Adm.castSucc .topA = z0 := by
    have h0 : H.pos 0 .topA = z0 := by
      apply Fin.ext
      by_contra hne
      have hgt : z0 < H.pos 0 .topA := Nat.pos_of_ne_zero hne
      have hs := H.start_sorted hgt
      simp only [pos, Equiv.apply_symm_apply, strandY] at hs
      rcases hs with hlt | ⟨heq, _⟩
      · omega
      · cases h : H.perm 0 z0 with
        | topA => exact hgt.ne (by rw [← h]; exact ((H.perm 0).symm_apply_apply _).symm)
        | mid d => rw [h] at heq; dsimp only at heq; have := (H.hy_bounds d).1; omega
        | botC => rw [h] at heq; dsimp only at heq; omega
    have hstay : ∀ (k : ℕ) (hk : k ≤ t_Adm.val),
        H.pos ⟨k, by omega⟩ .topA = H.pos 0 .topA := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        let t : Fin H.T := ⟨k, by omega⟩
        have ht_lt : t < t_Cd1 := by rw [ht_eq]; change k < t_Adm.val; omega
        have hnot : ¬ H.inEvent t .topA := fun hin ↦ not_lt_of_ge (hA_ge t hin) ht_lt
        rw [show (⟨k + 1, by omega⟩ : Fin (H.T + 1)) = t.succ from rfl, H.pos_step]
        rw [reverseIntervalPerm_apply_of_not_mem (H.hi_lt t) hnot]
        exact ih (by omega)
    exact (hstay t_Adm.val le_rfl).trans h0
  have hC_last : H.pos t_Adm.castSucc .botC = zL := by
    have h0 : H.pos 0 .botC = zL := by
      apply Fin.ext
      by_contra hne
      have hltK := (H.pos 0 .botC).isLt
      have hlt : H.pos 0 .botC < zL := by
        change (H.pos 0 .botC).val < H.K - 1
        change (H.pos 0 .botC).val ≠ H.K - 1 at hne
        omega
      have hs := H.start_sorted hlt
      simp only [pos, Equiv.apply_symm_apply, strandY] at hs
      cases h : H.perm 0 zL with
      | topA => simp [h] at hs
      | mid d => have := (H.hy_bounds d).2; simp [h] at hs; omega
      | botC => exact hlt.ne (by rw [← h]; exact (H.perm 0).symm_apply_apply _)
    have hstay : ∀ (k : ℕ) (hk : k ≤ t_Adm.val),
        H.pos ⟨k, by omega⟩ .botC = H.pos 0 .botC := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        let t : Fin H.T := ⟨k, by omega⟩
        have ht_lt : t < t_Adm := by change k < t_Adm.val; omega
        have hnot : ¬ H.inEvent t .botC := fun hin ↦ not_lt_of_ge (hC_ge t hin) ht_lt
        rw [show (⟨k + 1, by omega⟩ : Fin (H.T + 1)) = t.succ from rfl, H.pos_step]
        rw [reverseIntervalPerm_apply_of_not_mem (H.hi_lt t) hnot]
        exact ih (by omega)
    exact (hstay t_Adm.val le_rfl).trans h0
  have hlo0 : H.lo t_Adm = 0 := by
    have := ht_Adm.1.1; rw [hA_zero] at this; exact Nat.le_zero.mp this
  have hhiK : H.hi t_Adm = H.K - 1 := by
    have h1 := (ht_eq ▸ ht_Cd1.2).2; rw [hC_last] at h1
    change H.K - 1 ≤ H.hi t_Adm at h1
    have h2 := H.hi_lt t_Adm; omega
  refine H.not_all_cross_botC_at_single_event t_Adm fun d ↦ ?_
  exact ⟨by rw [hlo0]; exact Nat.zero_le _,
    by rw [hhiK]; have := (H.pos t_Adm.castSucc (.mid d)).isLt; omega⟩

end HalfPlaneSweep

/-- **Simultaneous Opposite Half-Plane Sweep Impossibility**:
If the `y`-groups `1` and `G_y` and `s`-groups `1` and `G_s` are all nonempty, there cannot exist
simultaneously a `HalfPlaneSweep` for `(y, s)` and a `HalfPlaneSweep` for the slope-reversed
opposite half-plane `(y, G_s + 1 - s)`. -/
theorem not_both_halfPlaneSweeps {D : Type*} [Fintype D] [DecidableEq D]
    {G_y G_s : ℕ} {y s : D → ℕ} {y1 s1 : ℕ}
    (hs1_ne : ∃ d : D, s d = 1)
    (hsG_ne : ∃ d : D, s d = G_s)
    (hy1_ne : ∃ d : D, y d = 1)
    (hyG_ne : ∃ d : D, y d = G_y)
    (HR : HalfPlaneSweep D G_y G_s y s y1 s1)
    (HL : HalfPlaneSweep D G_y G_s y (fun d ↦ G_s + 1 - s d) y1 (G_s + 1 - s1)) :
    False := by
  have ex_min : ∀ (f g : D → ℕ) (v : ℕ), (∃ d : D, f d = v) →
      ∃ d₀ : D, f d₀ = v ∧ ∀ d : D, f d = v → g d₀ ≤ g d := by
    intro f g v hv
    let S := Finset.univ.filter fun d : D ↦ f d = v
    have hS : S.Nonempty := by
      obtain ⟨d, hd⟩ := hv
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩⟩
    obtain ⟨d₀, hd₀S, hmin⟩ := Finset.exists_min_image S g hS
    exact ⟨d₀, (Finset.mem_filter.mp hd₀S).2,
      fun d hd ↦ hmin d (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩)⟩
  have ex_max : ∀ (f g : D → ℕ) (v : ℕ), (∃ d : D, f d = v) →
      ∃ d₀ : D, f d₀ = v ∧ ∀ d : D, f d = v → g d ≤ g d₀ := by
    intro f g v hv
    let S := Finset.univ.filter fun d : D ↦ f d = v
    have hS : S.Nonempty := by
      obtain ⟨d, hd⟩ := hv
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩⟩
    obtain ⟨d₀, hd₀S, hmax⟩ := Finset.exists_max_image S g hS
    exact ⟨d₀, (Finset.mem_filter.mp hd₀S).2,
      fun d hd ↦ hmax d (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩)⟩
  obtain ⟨d1_min, hd1_min_s, hd1_min⟩ := ex_min s y 1 hs1_ne
  obtain ⟨d1_max, hd1_max_s, hd1_max⟩ := ex_max s y 1 hs1_ne
  obtain ⟨dG_min, hdG_min_s, hdG_min⟩ := ex_min s y G_s hsG_ne
  obtain ⟨dG_max, hdG_max_s, hdG_max⟩ := ex_max s y G_s hsG_ne
  obtain ⟨e1_min, he1_min_y, he1_min⟩ := ex_min y s 1 hy1_ne
  obtain ⟨e1_max, he1_max_y, he1_max⟩ := ex_max y s 1 hy1_ne
  obtain ⟨eG_min, heG_min_y, heG_min⟩ := ex_min y s G_y hyG_ne
  obtain ⟨eG_max, heG_max_y, heG_max⟩ := ex_max y s G_y hyG_ne
  have h1 := HR.clause_I dG_max hdG_max_s hdG_max e1_min he1_min_y he1_min
  have h2 := HR.clause_II d1_min hd1_min_s hd1_min eG_max heG_max_y heG_max
  have h3 := HR.clause_III d1_min hd1_min_s hd1_min dG_max hdG_max_s hdG_max
  have h4 := HL.clause_I d1_max
    (by have := (HR.hs_bounds d1_max).1; omega)
    (fun d hd ↦ by
      have := HR.hs_bounds d; have : s d = 1 := by omega
      exact hd1_max d this)
    e1_max he1_max_y
    (fun d hd ↦ by
      have := HR.hs_bounds d; have := HR.hs_bounds e1_max
      have := he1_max d hd; omega)
  have h5 := HL.clause_II dG_min
    (by have := (HR.hs_bounds dG_min).1; omega)
    (fun d hd ↦ by
      have := HR.hs_bounds d; have : s d = G_s := by omega
      exact hdG_min d this)
    eG_min heG_min_y
    (fun d hd ↦ by
      have := HR.hs_bounds d; have := HR.hs_bounds eG_min
      have := heG_min d hd; omega)
  have h6 := HL.clause_III dG_min
    (by have := (HR.hs_bounds dG_min).1; omega)
    (fun d hd ↦ by
      have := HR.hs_bounds d; have : s d = G_s := by omega
      exact hdG_min d this)
    d1_max
    (by have := (HR.hs_bounds d1_max).1; omega)
    (fun d hd ↦ by
      have := HR.hs_bounds d; have : s d = 1 := by omega
      exact hd1_max d this)
  have hy_1 : y d1_min ≤ y d1_max := hd1_min d1_max hd1_max_s
  have hy_G : y dG_min ≤ y dG_max := hdG_min dG_max hdG_max_s
  have hs_1 : s e1_min ≤ s e1_max := he1_min e1_max he1_max_y
  have hs_G : s eG_min ≤ s eG_max := heG_min eG_max heG_max_y
  have hb_e1_max := HR.hs_bounds e1_max
  have hb_eG_min := HR.hs_bounds eG_min
  omega

end HalfPlaneSweepStructure

end PaperLib.LineArrangement

end
