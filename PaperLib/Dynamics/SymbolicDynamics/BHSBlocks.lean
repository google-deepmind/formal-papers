module

public import PaperLib.Dynamics.SymbolicDynamics.BHSParameters
public import PaperLib.Dynamics.SymbolicDynamics.DoeblinMeasure
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.Intervals

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Berger–Hoffman–Sidoravicius Nested Renewal-Mark Block Hierarchy

Constructs the deterministic nested renewal-mark hierarchy, recursive valid block beginnings and
openings, causal transition rule `(bhsRuleS, bhsRuleXi)`, causal isolation and opening purity
theorems, block decomposition (`bhsO`, `bhsC`, `bhsR`, `bhsNested`), regularity (`IsBHSRule`),
and $\ell^{2+\varepsilon}$ variation summability for the Berger–Hoffman–Sidoravicius (BHS)
hierarchical spin-block system. All definitions and theorems use standard Lean axioms only.
-/

public section

open Filter MeasureTheory Set
open PaperLib.SymbolicDynamics.FullShift
open scoped BigOperators Topology

namespace SymbolicDynamics.FullShift

private lemma mem_Ioc_sub {a b c d x : ℤ} (h1 : c ≤ a) (h2 : b ≤ d) (hx : x ∈ Finset.Ioc a b) :
    x ∈ Finset.Ioc c d := by rw [Finset.mem_Ioc] at hx ⊢; omega
private lemma mem_Icc_of_Ioc {a b c d x : ℤ} (h1 : c ≤ a) (h2 : b ≤ d) (hx : x ∈ Finset.Ioc a b) :
    x ∈ Finset.Icc c d := by rw [Finset.mem_Ioc] at hx; rw [Finset.mem_Icc]; omega
private lemma mem_Icc_sub {a b c d x : ℤ} (h1 : c ≤ a) (h2 : b ≤ d) (hx : x ∈ Finset.Icc a b) :
    x ∈ Finset.Icc c d := by rw [Finset.mem_Icc] at hx ⊢; omega

/-! ### Nested Renewal Marks -/

/-- Nested renewal-mark predicate `T_k`: level `0` holds everywhere; level `k + 1` requires
`y t = false` preceded immediately by `bhsRunLen P (k + 1)` consecutive `true` symbols. -/
def bhsMark (P : ℕ) : ℕ → (ℤ → Bool) → ℤ → Prop
  | 0, _, _ => True
  | k + 1, y, t => y t = false ∧ ∀ i < bhsRunLen P (k + 1), y (t - 1 - (i : ℤ)) = true
@[simp] theorem bhsMark_zero (P : ℕ) (y : ℤ → Bool) (t : ℤ) : bhsMark P 0 y t ↔ True := by rfl
theorem bhsMark_succ (P k : ℕ) (y : ℤ → Bool) (t : ℤ) :
    bhsMark P (k + 1) y t ↔
      y t = false ∧ ∀ i < bhsRunLen P (k + 1), y (t - 1 - (i : ℤ)) = true := by rfl
instance instDecidableBhsMark (P : ℕ) : (k : ℕ) → (y : ℤ → Bool) → (t : ℤ) →
    Decidable (bhsMark P k y t)
  | 0, y, t => decidable_of_iff True (bhsMark_zero P y t).symm
  | k + 1, y, t => decidable_of_iff _ (bhsMark_succ P k y t).symm

/-- Strict right-window renewal-mark predicate after site `s`. -/
def bhsMarkAfter (P : ℕ) : ℕ → ℤ → (ℤ → Bool) → ℤ → Prop
  | 0, s, _, u => s < u
  | k + 1, s, y, u => s + (bhsRunLen P (k + 1) : ℤ) < u ∧ bhsMark P (k + 1) y u
@[simp] theorem bhsMarkAfter_zero (P : ℕ) (s : ℤ) (y : ℤ → Bool) (u : ℤ) :
    bhsMarkAfter P 0 s y u ↔ s < u := by rfl
theorem bhsMarkAfter_succ (P k : ℕ) (s : ℤ) (y : ℤ → Bool) (u : ℤ) :
    bhsMarkAfter P (k + 1) s y u ↔
      s + (bhsRunLen P (k + 1) : ℤ) < u ∧ bhsMark P (k + 1) y u := by rfl
instance instDecidableBhsMarkAfter (P : ℕ) : (k : ℕ) → (s : ℤ) → (y : ℤ → Bool) → (u : ℤ) →
    Decidable (bhsMarkAfter P k s y u)
  | 0, s, y, u => decidable_of_iff (s < u) (bhsMarkAfter_zero P s y u).symm
  | k + 1, s, y, u => decidable_of_iff _ (bhsMarkAfter_succ P k s y u).symm

/-- Every level `k + 1` mark is also a level `k` mark. -/
theorem bhsMark_of_succ {P k : ℕ} {y : ℤ → Bool} {t : ℤ}
    (h : bhsMark P (k + 1) y t) : bhsMark P k y t := by
  cases k with
  | zero => trivial
  | succ _ =>
    exact ⟨h.1, fun i hi ↦ h.2 i (lt_trans hi (bhsRunLen_strictMono P (Nat.lt_succ_self _)))⟩
/-- Marks are nested downward across all levels `r ≤ k`. -/
theorem bhsMark_of_le {P r k : ℕ} {y : ℤ → Bool} {t : ℤ}
    (hrk : r ≤ k) (h : bhsMark P k y t) : bhsMark P r y t := by
  induction hrk with | refl => exact h | @step _ _ ih => exact ih (bhsMark_of_succ h)
/-- Any `bhsMarkAfter` witness is a renewal mark at `u`. -/
theorem bhsMark_of_bhsMarkAfter {P k : ℕ} {s u : ℤ} {y : ℤ → Bool}
    (h : bhsMarkAfter P k s y u) : bhsMark P k y u := by
  cases k with | zero => trivial | succ _ => exact h.2
/-- Any `bhsMarkAfter` witness satisfies `s < u`. -/
theorem lt_of_bhsMarkAfter {P k : ℕ} {s u : ℤ} {y : ℤ → Bool}
    (h : bhsMarkAfter P k s y u) : s < u := by
  cases k with | zero => exact h | succ _ => have := h.1; omega
/-- When `y s = false` and `s < u`, `bhsMarkAfter` coincides with `bhsMark`. -/
theorem bhsMarkAfter_iff_bhsMark {P k : ℕ} {y : ℤ → Bool} {s u : ℤ}
    (hsu : s < u) (hys : y s = false) : bhsMarkAfter P k s y u ↔ bhsMark P k y u := by
  cases k with
  | zero => simp [hsu]
  | succ _ =>
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    by_contra hle; push Not at hle
    have htrue := h.2 (u - 1 - s).toNat (by omega)
    rw [show u - 1 - ((u - 1 - s).toNat : ℤ) = s by omega, hys] at htrue
    exact Bool.false_ne_true htrue
/-- Shift-equivariance of `bhsMark`. -/
theorem bhsMark_shift (P k : ℕ) (y : ℤ → Bool) (m t : ℤ) :
    bhsMark P k (fun x ↦ y (x + m)) t ↔ bhsMark P k y (t + m) := by
  cases k with
  | zero => simp
  | succ _ =>
    simp only [bhsMark_succ]; refine and_congr Iff.rfl (forall₂_congr fun i _ ↦ ?_)
    rw [show t - 1 - (i : ℤ) + m = t + m - 1 - (i : ℤ) by omega]
/-- Shift-equivariance of `bhsMarkAfter`. -/
theorem bhsMarkAfter_shift (P k : ℕ) (s : ℤ) (y : ℤ → Bool) (m u : ℤ) :
    bhsMarkAfter P k s (fun x ↦ y (x + m)) u ↔ bhsMarkAfter P k (s + m) y (u + m) := by
  cases k with
  | zero => simp only [bhsMarkAfter_zero]; omega
  | succ _ => simp only [bhsMarkAfter_succ, bhsMark_shift]; exact and_congr (by omega) Iff.rfl
/-- `bhsMark P k y t` depends only on `y` on `Finset.Icc (t - bhsRunLen P k) t`. -/
theorem bhsMark_congr_Icc (P k : ℕ) {y₁ y₂ : ℤ → Bool} {t : ℤ}
    (hy : ∀ x ∈ Finset.Icc (t - (bhsRunLen P k : ℤ)) t, y₁ x = y₂ x) :
    bhsMark P k y₁ t ↔ bhsMark P k y₂ t := by
  cases k with
  | zero => simp
  | succ _ =>
    simp only [bhsMark_succ, hy t (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
    refine and_congr Iff.rfl (forall₂_congr fun i hi ↦ ?_)
    rw [hy _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
/-- `bhsMarkAfter P k s y u` depends only on `y` on `Finset.Ioc s u`. -/
theorem bhsMarkAfter_congr_Ioc (P k : ℕ) {s u : ℤ} {y₁ y₂ : ℤ → Bool}
    (hy : ∀ x ∈ Finset.Ioc s u, y₁ x = y₂ x) :
    bhsMarkAfter P k s y₁ u ↔ bhsMarkAfter P k s y₂ u := by
  cases k with
  | zero => simp
  | succ r =>
    simp only [bhsMarkAfter_succ]
    refine and_congr_right fun hsu ↦ bhsMark_congr_Icc P (r + 1) fun x hx ↦ ?_
    rw [Finset.mem_Icc] at hx; exact hy x (Finset.mem_Ioc.mpr ⟨by omega, hx.2⟩)

/-! ### Bounded Forward Steps, Valid Beginnings, and Openings -/

/-- Smallest `d ∈ [1, bhsLen P k]` with `bhsMarkAfter P k s y (s + d)`, returning `some (s + d)`,
or `none`. -/
def bhsNextMarkAfter (P k : ℕ) (y : ℤ → Bool) (s : ℤ) : Option ℤ :=
  ((List.Ico 1 (bhsLen P k + 1)).find? fun d : ℕ ↦
    decide (bhsMarkAfter P k s y (s + (d : ℤ)))).map fun d : ℕ ↦ s + (d : ℤ)
private lemma list_find?_Ico_eq_some_iff (L : ℕ) (p : ℕ → Bool) (d : ℕ) :
    (List.Ico 1 (L + 1)).find? p = some d ↔
      1 ≤ d ∧ d ≤ L ∧ p d = true ∧ ∀ d', 1 ≤ d' → d' < d → p d' = false := by
  rw [List.find?_eq_some_iff_append]; constructor
  · rintro ⟨hd, as, bs, hEq, hbefore⟩
    have hmem : d ∈ List.Ico 1 (L + 1) := by rw [hEq]; simp
    rw [List.Ico.mem] at hmem
    refine ⟨hmem.1, by omega, hd, fun d' hd'1 hd'lt ↦ ?_⟩
    have hmem' : d' ∈ List.Ico 1 (L + 1) := List.Ico.mem.mpr ⟨hd'1, by omega⟩
    rw [hEq] at hmem'; simp only [List.mem_append, List.mem_cons] at hmem'
    rcases hmem' with has | rfl | hbs
    · simpa using hbefore d' has
    · omega
    · have hsort := List.Ico.pairwise_lt 1 (L + 1); rw [hEq, List.pairwise_append] at hsort
      have := (List.pairwise_cons.mp hsort.2.1).1 d' hbs; omega
  · rintro ⟨hd1, hdL, hpd, hmin⟩
    have hsplit : List.Ico 1 (L + 1) = List.Ico 1 d ++ d :: List.Ico (d + 1) (L + 1) := by
      rw [← List.Ico.eq_cons (by omega : d < L + 1), List.Ico.append_consecutive hd1 (by omega)]
    exact ⟨hpd, List.Ico 1 d, List.Ico (d + 1) (L + 1), hsplit,
      fun a ha ↦ by rw [List.Ico.mem] at ha; simp [hmin a ha.1 ha.2]⟩
/-- Characterization of `bhsNextMarkAfter P k y s = some u`. -/
theorem bhsNextMarkAfter_eq_some_iff (P k : ℕ) (y : ℤ → Bool) (s u : ℤ) :
    bhsNextMarkAfter P k y s = some u ↔
      s < u ∧ u ≤ s + (bhsLen P k : ℤ) ∧ bhsMarkAfter P k s y u ∧
        ∀ v ∈ Finset.Ioc s (u - 1), ¬ bhsMarkAfter P k s y v := by
  rw [bhsNextMarkAfter, Option.map_eq_some_iff]; constructor
  · rintro ⟨d, hfind, rfl⟩
    obtain ⟨hd1, hdL, hpd, hmin⟩ := (list_find?_Ico_eq_some_iff _ _ _).mp hfind
    refine ⟨by omega, by omega, of_decide_eq_true hpd, fun v hv ↦ ?_⟩
    rw [Finset.mem_Ioc] at hv
    have hf := of_decide_eq_false (hmin (v - s).toNat (by omega) (by omega))
    rwa [show s + ((v - s).toNat : ℤ) = v by omega] at hf
  · rintro ⟨hsu, huL, hmark, hmin⟩
    refine ⟨(u - s).toNat, (list_find?_Ico_eq_some_iff _ _ _).mpr
      ⟨by omega, by omega, by rwa [decide_eq_true_iff, show s + ((u - s).toNat : ℤ) = u by omega],
       fun d' hd'1 hd'lt ↦ decide_eq_false_iff_not.mpr
         (hmin (s + (d' : ℤ)) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩))⟩, by omega⟩
/-- Characterization of `bhsNextMarkAfter P k y s = none`. -/
theorem bhsNextMarkAfter_eq_none_iff (P k : ℕ) (y : ℤ → Bool) (s : ℤ) :
    bhsNextMarkAfter P k y s = none ↔
      ∀ u ∈ Finset.Ioc s (s + (bhsLen P k : ℤ)), ¬ bhsMarkAfter P k s y u := by
  rw [bhsNextMarkAfter, Option.map_eq_none_iff, List.find?_eq_none]; constructor
  · intro h u hu; rw [Finset.mem_Ioc] at hu
    have hf := h (u - s).toNat (List.Ico.mem.mpr ⟨by omega, by omega⟩)
    rwa [decide_eq_true_iff, show s + ((u - s).toNat : ℤ) = u by omega] at hf
  · intro h d hd; rw [List.Ico.mem] at hd; rw [decide_eq_true_iff]
    exact h (s + (d : ℤ)) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
/-- At level `0`, `bhsNextMarkAfter` always advances by `1`. -/
@[simp] theorem bhsNextMarkAfter_zero (P : ℕ) (y : ℤ → Bool) (s : ℤ) :
    bhsNextMarkAfter P 0 y s = some (s + 1) :=
  (bhsNextMarkAfter_eq_some_iff P 0 y s (s + 1)).mpr
    ⟨by omega, by simp, by simp, fun v hv ↦ by rw [Finset.mem_Ioc] at hv; omega⟩
/-- `bhsNextMarkAfter P k y s` depends only on `y` on `Finset.Ioc s (s + bhsLen P k)`. -/
theorem bhsNextMarkAfter_congr_Ioc (P k : ℕ) {y₁ y₂ : ℤ → Bool} {s : ℤ}
    (hy : ∀ x ∈ Finset.Ioc s (s + (bhsLen P k : ℤ)), y₁ x = y₂ x) :
    bhsNextMarkAfter P k y₁ s = bhsNextMarkAfter P k y₂ s := by
  simp only [bhsNextMarkAfter]; congr 1
  refine List.find?_congr rfl fun d hd ↦ ?_; rw [List.Ico.mem] at hd; rw [decide_eq_decide]
  exact bhsMarkAfter_congr_Ioc P k fun x hx ↦ hy x (mem_Ioc_sub le_rfl (by omega) hx)
/-- Stopping-time localization for `bhsNextMarkAfter`. -/
theorem bhsNextMarkAfter_congr_of_some (P k : ℕ) {y₁ y₂ : ℤ → Bool} {s u : ℤ}
    (h1 : bhsNextMarkAfter P k y₁ s = some u) (hy : ∀ x ∈ Finset.Ioc s u, y₁ x = y₂ x) :
    bhsNextMarkAfter P k y₂ s = some u := by
  rw [bhsNextMarkAfter_eq_some_iff] at h1 ⊢
  refine ⟨h1.1, h1.2.1, (bhsMarkAfter_congr_Ioc P k hy).mp h1.2.2.1, fun v hv ↦ ?_⟩
  exact mt (bhsMarkAfter_congr_Ioc P k fun x hx ↦
    hy x (mem_Ioc_sub le_rfl (by have := (Finset.mem_Ioc.mp hv).2; omega) hx)).mpr (h1.2.2.2 v hv)
/-- Shift-equivariance of `bhsNextMarkAfter`. -/
theorem bhsNextMarkAfter_shift (P k : ℕ) (y : ℤ → Bool) (m s : ℤ) :
    bhsNextMarkAfter P k (fun x ↦ y (x + m)) s =
      (bhsNextMarkAfter P k y (s + m)).map (· - m) := by
  cases h : bhsNextMarkAfter P k y (s + m) with
  | none =>
    simp only [Option.map_none]; rw [bhsNextMarkAfter_eq_none_iff] at h ⊢
    intro u hu; rw [bhsMarkAfter_shift]; rw [Finset.mem_Ioc] at hu
    exact h (u + m) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  | some v =>
    simp only [Option.map_some]; rw [bhsNextMarkAfter_eq_some_iff] at h ⊢
    refine ⟨by omega, by omega, by rw [bhsMarkAfter_shift]; simpa [sub_add_cancel] using h.2.2.1,
      fun w hw ↦ ?_⟩
    rw [bhsMarkAfter_shift]; rw [Finset.mem_Ioc] at hw
    exact h.2.2.2 (w + m) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)

/-- Iterated forward renewal-mark sequence starting at `s`. -/
def bhsStepSeq (P k : ℕ) (y : ℤ → Bool) (s : ℤ) : ℕ → Option ℤ
  | 0 => some s
  | i + 1 => (bhsStepSeq P k y s i).bind (bhsNextMarkAfter P k y)
@[simp] theorem bhsStepSeq_zero (P k : ℕ) (y : ℤ → Bool) (s : ℤ) :
    bhsStepSeq P k y s 0 = some s := by rfl
theorem bhsStepSeq_succ (P k : ℕ) (y : ℤ → Bool) (s : ℤ) (i : ℕ) :
    bhsStepSeq P k y s (i + 1) = (bhsStepSeq P k y s i).bind (bhsNextMarkAfter P k y) := by rfl
/-- Position bounds for the `i`-th step of `bhsStepSeq`. -/
theorem bhsStepSeq_bounds {P k i : ℕ} {y : ℤ → Bool} {s u : ℤ}
    (h : bhsStepSeq P k y s i = some u) :
    s + (i : ℤ) ≤ u ∧ u ≤ s + (i : ℤ) * (bhsLen P k : ℤ) := by
  induction i generalizing u with
  | zero => rw [bhsStepSeq_zero, Option.some.injEq] at h; subst h; simp
  | succ i ih =>
    rw [bhsStepSeq_succ, Option.bind_eq_some_iff] at h; obtain ⟨v, hv, hnext⟩ := h
    have hv_b := ih hv; rw [bhsNextMarkAfter_eq_some_iff] at hnext
    push_cast; constructor <;> nlinarith
/-- Monotonicity of `bhsStepSeq` whenever step `j` succeeds. -/
theorem bhsStepSeq_mono_of_some {P k i j : ℕ} {y : ℤ → Bool} {s v : ℤ}
    (hij : i ≤ j) (hj : bhsStepSeq P k y s j = some v) :
    ∃ u : ℤ, bhsStepSeq P k y s i = some u ∧ u + ((j - i : ℕ) : ℤ) ≤ v := by
  induction hij generalizing v with
  | refl => exact ⟨v, hj, by simp⟩
  | @step m hle ih =>
    rw [bhsStepSeq_succ, Option.bind_eq_some_iff] at hj; obtain ⟨w, hw, hnext⟩ := hj
    obtain ⟨u, hu, huw⟩ := ih hw; rw [bhsNextMarkAfter_eq_some_iff] at hnext
    have hle' : i ≤ m := hle
    refine ⟨u, hu, ?_⟩; rw [show m + 1 - i = (m - i) + 1 by omega]; push_cast; omega
/-- Every positive step `i + 1` of `bhsStepSeq P k` lands on a level-`k` mark. -/
theorem bhsStepSeq_mark_of_succ {P k i : ℕ} {y : ℤ → Bool} {s u : ℤ}
    (h : bhsStepSeq P k y s (i + 1) = some u) : bhsMark P k y u := by
  rw [bhsStepSeq_succ, Option.bind_eq_some_iff] at h; obtain ⟨_, _, hnext⟩ := h
  exact bhsMark_of_bhsMarkAfter ((bhsNextMarkAfter_eq_some_iff P k y _ u).mp hnext).2.2.1
/-- `bhsStepSeq P k y s i` depends only on `y` on `Finset.Ioc s (s + i * bhsLen P k)`. -/
theorem bhsStepSeq_congr_Ioc (P k i : ℕ) {y₁ y₂ : ℤ → Bool} {s : ℤ}
    (hy : ∀ x ∈ Finset.Ioc s (s + (i : ℤ) * (bhsLen P k : ℤ)), y₁ x = y₂ x) :
    bhsStepSeq P k y₁ s i = bhsStepSeq P k y₂ s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hL : (0 : ℤ) ≤ (bhsLen P k : ℤ) := Nat.cast_nonneg _
    rw [bhsStepSeq_succ, bhsStepSeq_succ,
      ih fun x hx ↦ hy x (mem_Ioc_sub le_rfl (by push_cast; nlinarith) hx)]
    cases hprev : bhsStepSeq P k y₂ s i with
    | none => rfl
    | some u =>
      simp only [Option.bind_some]; have hu := bhsStepSeq_bounds hprev
      exact bhsNextMarkAfter_congr_Ioc P k fun x hx ↦
        hy x (mem_Ioc_sub (by omega) (by push_cast; nlinarith) hx)
/-- Shift-equivariance of `bhsStepSeq`. -/
theorem bhsStepSeq_shift (P k i : ℕ) (y : ℤ → Bool) (m s : ℤ) :
    bhsStepSeq P k (fun x ↦ y (x + m)) s i = (bhsStepSeq P k y (s + m) i).map (· - m) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [bhsStepSeq_succ, bhsStepSeq_succ, ih]
    cases bhsStepSeq P k y (s + m) i with
    | none => rfl
    | some v =>
      simp only [Option.map_some, Option.bind_some]
      simpa [sub_add_cancel] using bhsNextMarkAfter_shift P k y m (v - m)

/-- Computable Boolean evaluator for `bhsValidTail`. -/
def bhsValidTailDec (P : ℕ) : ℕ → (ℤ → Bool) → ℤ → Bool
  | 0, _, _ => true
  | k + 1, y, s =>
    match bhsStepSeq P k y s (2 * bhsQCount P (k + 1)) with
    | none => false
    | some e =>
      decide (∀ u ∈ Finset.Ioc s e, ¬ bhsMarkAfter P (k + 1) s y u) &&
        decide (bhsQCount P (k + 1) ≤
          ((List.range (2 * bhsQCount P (k + 1))).filter fun i ↦
            match bhsStepSeq P k y s i with
            | some si => bhsValidTailDec P k y si | none => false).length)
/-- Recursive valid-tail predicate for a level-`k` block beginning starting at `s`. -/
def bhsValidTail (P k : ℕ) (y : ℤ → Bool) (s : ℤ) : Prop := bhsValidTailDec P k y s = true
theorem bhsValidTail_eq_decide (P k : ℕ) (y : ℤ → Bool) (s : ℤ) :
    bhsValidTail P k y s ↔ bhsValidTailDec P k y s = true := by rfl
instance instDecidableBhsValidTail (P k : ℕ) (y : ℤ → Bool) (s : ℤ) :
    Decidable (bhsValidTail P k y s) :=
  decidable_of_iff (bhsValidTailDec P k y s = true) (bhsValidTail_eq_decide P k y s).symm
@[simp] theorem bhsValidTail_zero (P : ℕ) (y : ℤ → Bool) (s : ℤ) :
    bhsValidTail P 0 y s ↔ True := by simp [bhsValidTail, bhsValidTailDec]
private lemma list_filter_range_len_eq_card (n : ℕ) (p : ℕ → Bool) (q : ℕ → Prop)
    [DecidablePred q] (hpq : ∀ i < n, p i = true ↔ q i) :
    ((List.range n).filter p).length = ((Finset.range n).filter q).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]; congr 1; ext i
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
    Finset.mem_range]; exact and_congr_right fun hi ↦ hpq i hi
/-- Recursive characterization of `bhsValidTail P (k + 1) y s`. -/
theorem bhsValidTail_succ (P k : ℕ) (y : ℤ → Bool) (s : ℤ) :
    bhsValidTail P (k + 1) y s ↔
      ∃ e : ℤ,
        bhsStepSeq P k y s (2 * bhsQCount P (k + 1)) = some e ∧
        (∀ u ∈ Finset.Ioc s e, ¬ bhsMarkAfter P (k + 1) s y u) ∧
        bhsQCount P (k + 1) ≤
          (@Finset.filter ℕ (fun i ↦
            match bhsStepSeq P k y s i with
            | some si => bhsValidTail P k y si | none => False)
            (Classical.decPred _) (Finset.range (2 * bhsQCount P (k + 1)))).card := by
  classical
  have hlen := list_filter_range_len_eq_card (2 * bhsQCount P (k + 1))
    (fun i ↦ match bhsStepSeq P k y s i with
      | some si => bhsValidTailDec P k y si | none => false)
    (fun i ↦ match bhsStepSeq P k y s i with | some si => bhsValidTail P k y si | none => False)
    fun i _ ↦ by cases bhsStepSeq P k y s i <;> simp [bhsValidTail]
  rw [bhsValidTail]; dsimp only [bhsValidTailDec]
  cases h : bhsStepSeq P k y s (2 * bhsQCount P (k + 1)) with
  | none => simp
  | some e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, exists_eq_left', hlen]; rfl

/-- Right endpoint of the level-`k` block beginning starting at `s`. -/
def bhsBegEnd (P : ℕ) : ℕ → (ℤ → Bool) → ℤ → ℤ
  | 0, _, s => s + 1
  | k + 1, y, s => (bhsStepSeq P k y s (2 * bhsQCount P (k + 1))).getD (s + 1)
@[simp] theorem bhsBegEnd_zero (P : ℕ) (y : ℤ → Bool) (s : ℤ) : bhsBegEnd P 0 y s = s + 1 := by rfl
theorem bhsBegEnd_succ (P k : ℕ) (y : ℤ → Bool) (s : ℤ) :
    bhsBegEnd P (k + 1) y s = (bhsStepSeq P k y s (2 * bhsQCount P (k + 1))).getD (s + 1) := by rfl

/-- Recursive opening set of a level-`k` block beginning starting at `s`. -/
def bhsOpening (P : ℕ) : ℕ → (ℤ → Bool) → ℤ → Finset ℤ
  | 0, _, s => {s + 1}
  | k + 1, y, s =>
    ((((List.range (2 * bhsQCount P (k + 1))).filter fun i ↦
      match bhsStepSeq P k y s i with
      | some si => decide (bhsValidTail P k y si) | none => false).take
        (bhsQCount P (k + 1))).toFinset).biUnion fun i ↦
      match bhsStepSeq P k y s i with | some si => bhsOpening P k y si | none => ∅
@[simp] theorem bhsOpening_zero (P : ℕ) (y : ℤ → Bool) (s : ℤ) :
    bhsOpening P 0 y s = {s + 1} := by rfl
theorem bhsOpening_succ (P k : ℕ) (y : ℤ → Bool) (s : ℤ) :
    bhsOpening P (k + 1) y s =
      ((((List.range (2 * bhsQCount P (k + 1))).filter fun i ↦
        match bhsStepSeq P k y s i with
        | some si => decide (bhsValidTail P k y si) | none => false).take
          (bhsQCount P (k + 1))).toFinset).biUnion fun i ↦
        match bhsStepSeq P k y s i with | some si => bhsOpening P k y si | none => ∅ := by rfl

/-- Valid level-`k` block beginning at site `s`. -/
def bhsHasValidBeginning (P k : ℕ) (y : ℤ → Bool) (s : ℤ) : Prop :=
  bhsMark P k y s ∧ bhsValidTail P k y s
@[simp] theorem bhsHasValidBeginning_iff {P k : ℕ} {y : ℤ → Bool} {s : ℤ} :
    bhsHasValidBeginning P k y s ↔ bhsMark P k y s ∧ bhsValidTail P k y s := by rfl
instance instDecidableBhsHasValidBeginning (P k : ℕ) (y : ℤ → Bool) (s : ℤ) :
    Decidable (bhsHasValidBeginning P k y s) :=
  decidable_of_iff (bhsMark P k y s ∧ bhsValidTail P k y s) bhsHasValidBeginning_iff.symm
private theorem bhsBegCap_le_bhsLen (P k : ℕ) : bhsBegCap P k ≤ bhsLen P k := by
  cases k with | zero => simp | succ m => exact (bhsBegCap_lt_bhsLen P m).le

/-- Any valid beginning tail satisfies `s < bhsBegEnd P k y s ≤ s + bhsBegCap P k`. -/
theorem bhsBegEnd_bounds {P k : ℕ} {y : ℤ → Bool} {s : ℤ} (h : bhsValidTail P k y s) :
    s < bhsBegEnd P k y s ∧ bhsBegEnd P k y s ≤ s + (bhsBegCap P k : ℤ) := by
  cases k with
  | zero => simp
  | succ m =>
    obtain ⟨e, he, _, _⟩ := (bhsValidTail_succ P m y s).mp h
    rw [bhsBegEnd_succ, he, Option.getD_some, bhsBegCap_succ]
    have hb := bhsStepSeq_bounds he; have hq := one_le_bhsQCount P (m + 1)
    push_cast at hb ⊢; exact ⟨by omega, by linarith⟩
/-- A valid beginning endpoint at level `k` cannot exceed the next level-`k` mark after `s`. -/
theorem bhsBegEnd_le_of_nextMarkAfter {P k : ℕ} {y : ℤ → Bool} {s v : ℤ}
    (hv : bhsValidTail P k y s) (hnext : bhsNextMarkAfter P k y s = some v) :
    bhsBegEnd P k y s ≤ v := by
  rw [bhsNextMarkAfter_eq_some_iff] at hnext
  cases k with
  | zero => rw [bhsBegEnd_zero]; omega
  | succ m =>
    obtain ⟨e, he, hnomark, _⟩ := (bhsValidTail_succ P m y s).mp hv
    rw [bhsBegEnd_succ, he, Option.getD_some]
    by_contra hgt; push Not at hgt
    exact hnomark v (Finset.mem_Ioc.mpr ⟨hnext.1, hgt.le⟩) hnext.2.2.1
/-- The endpoint `bhsBegEnd P (k + 1) y s` of a valid level-`(k + 1)` beginning is a level-`k`
mark. -/
theorem bhsMark_bhsBegEnd {P k : ℕ} {y : ℤ → Bool} {s : ℤ}
    (h : bhsHasValidBeginning P (k + 1) y s) : bhsMark P k y (bhsBegEnd P (k + 1) y s) := by
  obtain ⟨e, he, _, _⟩ := (bhsValidTail_succ P k y s).mp h.2
  rw [bhsBegEnd_succ, he, Option.getD_some]; have := one_le_bhsQCount P (k + 1)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * bhsQCount P (k + 1) ≠ 0)
  rw [hm] at he; exact bhsStepSeq_mark_of_succ he
/-- Every opening of a valid beginning tail lies inside `Finset.Ioc s (bhsBegEnd P k y s)`. -/
theorem bhsOpening_subset_Ioc {P k : ℕ} {y : ℤ → Bool} {s : ℤ} (h : bhsValidTail P k y s) :
    bhsOpening P k y s ⊆ Finset.Ioc s (bhsBegEnd P k y s) := by
  induction k generalizing s with
  | zero => intro x hx; simp only [bhsOpening_zero, Finset.mem_singleton] at hx; subst hx; simp
  | succ m ih =>
    obtain ⟨e, he, _, _⟩ := (bhsValidTail_succ P m y s).mp h
    rw [bhsBegEnd_succ, he, Option.getD_some, bhsOpening_succ]
    intro x hx; rw [Finset.mem_biUnion] at hx; obtain ⟨i, hi, hxi⟩ := hx
    have hi' := List.mem_filter.mp (List.mem_of_mem_take (List.mem_toFinset.mp hi))
    rw [List.mem_range] at hi'
    cases hsi : bhsStepSeq P m y s i with
    | none => simp [hsi] at hxi
    | some si =>
      simp only [hsi] at hi' hxi
      have hv_si : bhsValidTail P m y si := of_decide_eq_true hi'.2
      obtain ⟨si1, hsi1, hsi1_le⟩ := bhsStepSeq_mono_of_some (i := i + 1) (by omega) he
      rw [bhsStepSeq_succ, hsi, Option.bind_some] at hsi1
      have := bhsBegEnd_le_of_nextMarkAfter hv_si hsi1; have := (bhsStepSeq_bounds hsi).1
      exact mem_Ioc_sub (by omega) (by omega) (ih hv_si hxi)
/-- Exact cardinality of the opening of a valid beginning tail. -/
theorem card_bhsOpening {P k : ℕ} {y : ℤ → Bool} {s : ℤ} (h : bhsValidTail P k y s) :
    (bhsOpening P k y s).card = bhsOpenCard P k := by
  classical
  induction k generalizing s with
  | zero => simp
  | succ m ih =>
    obtain ⟨e, he, _, hcard⟩ := (bhsValidTail_succ P m y s).mp h
    rw [bhsOpening_succ, bhsOpenCard_succ]; set q := bhsQCount P (m + 1)
    set L := ((List.range (2 * q)).filter fun i ↦
      match bhsStepSeq P m y s i with
      | some si => decide (bhsValidTail P m y si) | none => false).take q
    have hnodup : L.Nodup := (List.nodup_range.filter _).sublist (List.take_sublist _ _)
    have hlen_filt := list_filter_range_len_eq_card (2 * q)
      (fun i ↦ match bhsStepSeq P m y s i with
        | some si => decide (bhsValidTail P m y si) | none => false)
      (fun i ↦ match bhsStepSeq P m y s i with | some si => bhsValidTail P m y si | none => False)
      fun i _ ↦ by cases bhsStepSeq P m y s i <;> simp
    have hL_len : L.length = q := by
      dsimp only [L]; rw [List.length_take, min_eq_left (by rw [hlen_filt]; exact hcard)]
    have hdisj : (L.toFinset : Set ℕ).PairwiseDisjoint (fun i ↦
        match bhsStepSeq P m y s i with | some si => bhsOpening P m y si | none => ∅) := by
      intro i hi j hj hij
      have hi' := List.mem_filter.mp (List.mem_of_mem_take (List.mem_toFinset.mp hi))
      have hj' := List.mem_filter.mp (List.mem_of_mem_take (List.mem_toFinset.mp hj))
      rw [List.mem_range] at hi' hj'
      wlog hlt : i < j generalizing i j
      · exact (this hj hi hij.symm hj' hi' (by omega)).symm
      dsimp only [Function.onFun]
      cases hsi : bhsStepSeq P m y s i with
      | none => simp
      | some si =>
        cases hsj : bhsStepSeq P m y s j with
        | none => simp
        | some sj =>
          simp only [hsi] at hi'; simp only [hsj] at hj'
          have hv_i := of_decide_eq_true hi'.2; have hv_j := of_decide_eq_true hj'.2
          obtain ⟨si1, hsi1, hsi1_le⟩ := bhsStepSeq_mono_of_some (i := i + 1) (by omega) hsj
          rw [bhsStepSeq_succ, hsi, Option.bind_some] at hsi1
          have := bhsBegEnd_le_of_nextMarkAfter hv_i hsi1
          rw [Finset.disjoint_left]; intro x hxi hxj
          have := Finset.mem_Ioc.mp (bhsOpening_subset_Ioc hv_i hxi)
          have := Finset.mem_Ioc.mp (bhsOpening_subset_Ioc hv_j hxj); omega
    change (L.toFinset.biUnion fun i ↦
      match bhsStepSeq P m y s i with | some si => bhsOpening P m y si | none => ∅).card = _
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun i hi ↦ ?_, Finset.sum_const,
      smul_eq_mul, List.toFinset_card_of_nodup hnodup, hL_len]
    have hi' := List.mem_filter.mp (List.mem_of_mem_take (List.mem_toFinset.mp hi))
    cases hsi : bhsStepSeq P m y s i with
    | none => simp [hsi] at hi'
    | some si => simp only [hsi] at hi' ⊢; exact ih (of_decide_eq_true hi'.2)
/-- For `0 < P`, every valid beginning tail has an odd-cardinality opening. -/
theorem odd_card_bhsOpening {P k : ℕ} (hP : 0 < P) {y : ℤ → Bool} {s : ℤ}
    (h : bhsValidTail P k y s) : Odd (bhsOpening P k y s).card := by
  rw [card_bhsOpening h]; exact odd_bhsOpenCard hP k
/-- Stopping-time localization: if `bhsValidTail P k y₁ s` holds, agreement on
`Finset.Ioc s (bhsBegEnd P k y₁ s)` preserves `bhsValidTail`, `bhsBegEnd`, and `bhsOpening`. -/
theorem bhsValidTail_congr_of_begEnd (P k : ℕ) {y₁ y₂ : ℤ → Bool} {s : ℤ}
    (h1 : bhsValidTail P k y₁ s)
    (hy : ∀ x ∈ Finset.Ioc s (bhsBegEnd P k y₁ s), y₁ x = y₂ x) :
    bhsValidTail P k y₂ s ∧
      bhsBegEnd P k y₂ s = bhsBegEnd P k y₁ s ∧
      bhsOpening P k y₂ s = bhsOpening P k y₁ s := by
  induction k generalizing s y₁ y₂ with
  | zero => simp
  | succ m ih =>
    obtain ⟨e, he, hno, hcard⟩ := (bhsValidTail_succ P m y₁ s).mp h1
    rw [bhsBegEnd_succ, he, Option.getD_some] at hy
    have hstep_eq : ∀ i ≤ 2 * bhsQCount P (m + 1),
        bhsStepSeq P m y₂ s i = bhsStepSeq P m y₁ s i := fun i hi ↦ by
      induction i with
      | zero => rfl
      | succ i ihi =>
        obtain ⟨si, hsi, _⟩ := bhsStepSeq_mono_of_some (i := i) (by omega) he
        obtain ⟨si1, hsi1, hsi1_le⟩ := bhsStepSeq_mono_of_some (i := i + 1) hi he
        rw [bhsStepSeq_succ, bhsStepSeq_succ, ihi (by omega), hsi, Option.bind_some]
        rw [bhsStepSeq_succ, hsi, Option.bind_some] at hsi1; have := (bhsStepSeq_bounds hsi).1
        exact (bhsNextMarkAfter_congr_of_some P m hsi1
          fun x hx ↦ hy x (mem_Ioc_sub (by omega) (by omega) hx)).trans hsi1.symm
    have hsub : ∀ i < 2 * bhsQCount P (m + 1), ∀ si : ℤ, bhsStepSeq P m y₁ s i = some si →
        (bhsValidTail P m y₁ si ↔ bhsValidTail P m y₂ si) ∧
          (bhsValidTail P m y₁ si → bhsOpening P m y₂ si = bhsOpening P m y₁ si) := by
      intro i hi si hsi
      obtain ⟨si1, hsi1, hsi1_le⟩ := bhsStepSeq_mono_of_some (i := i + 1) hi he
      have hsi2 : bhsStepSeq P m y₂ s i = some si := (hstep_eq i hi.le).trans hsi
      have hsi1_2 : bhsStepSeq P m y₂ s (i + 1) = some si1 := (hstep_eq (i + 1) hi).trans hsi1
      rw [bhsStepSeq_succ, hsi, Option.bind_some] at hsi1
      rw [bhsStepSeq_succ, hsi2, Option.bind_some] at hsi1_2; have := (bhsStepSeq_bounds hsi).1
      have hfwd : bhsValidTail P m y₁ si →
          bhsValidTail P m y₂ si ∧ bhsOpening P m y₂ si = bhsOpening P m y₁ si := fun hv1 ↦ by
        have := bhsBegEnd_le_of_nextMarkAfter hv1 hsi1
        have hres := ih hv1 fun x hx ↦ hy x (mem_Ioc_sub (by omega) (by omega) hx)
        exact ⟨hres.1, hres.2.2⟩
      have hbwd : bhsValidTail P m y₂ si → bhsValidTail P m y₁ si := fun hv2 ↦ by
        have := bhsBegEnd_le_of_nextMarkAfter hv2 hsi1_2
        exact (ih hv2 fun x hx ↦ (hy x (mem_Ioc_sub (by omega) (by omega) hx)).symm).1
      exact ⟨⟨fun hv1 ↦ (hfwd hv1).1, hbwd⟩, fun hv1 ↦ (hfwd hv1).2⟩
    have he2 := (hstep_eq _ le_rfl).trans he
    refine ⟨(bhsValidTail_succ P m y₂ s).mpr ⟨e, he2, fun u hu ↦ ?_, ?_⟩,
      by rw [bhsBegEnd_succ, bhsBegEnd_succ, he2, he], ?_⟩
    · exact mt (bhsMarkAfter_congr_Ioc P (m + 1) fun x hx ↦
        hy x (mem_Ioc_sub le_rfl (Finset.mem_Ioc.mp hu).2 hx)).mpr (hno u hu)
    · convert hcard using 2; ext i; simp only [Finset.mem_filter, Finset.mem_range]
      refine and_congr_right fun hi ↦ ?_; rw [hstep_eq i hi.le]
      cases hsi : bhsStepSeq P m y₁ s i with
      | none => rfl | some si => exact (hsub i hi si hsi).1.symm
    · rw [bhsOpening_succ, bhsOpening_succ]
      refine Finset.biUnion_congr (congrArg List.toFinset (congrArg (List.take _)
        (List.filter_congr fun i hi ↦ ?_))) fun i hi ↦ ?_
      · rw [List.mem_range] at hi; rw [hstep_eq i hi.le]
        cases hsi : bhsStepSeq P m y₁ s i with
        | none => rfl | some si => rw [decide_eq_decide]; exact (hsub i hi si hsi).1.symm
      · have hi' := List.mem_filter.mp (List.mem_of_mem_take (List.mem_toFinset.mp hi))
        rw [List.mem_range] at hi'; rw [hstep_eq i hi'.1.le]
        cases hsi : bhsStepSeq P m y₁ s i with
        | none => rfl
        | some si =>
          rw [hstep_eq i hi'.1.le, hsi] at hi'
          exact (hsub i hi'.1 si hsi).2 ((hsub i hi'.1 si hsi).1.mpr (of_decide_eq_true hi'.2))
/-- Strict right-window dependence of `bhsValidTail` on `Finset.Ioc s (s + bhsBegCap P k)`. -/
theorem bhsValidTail_congr_Ioc (P k : ℕ) {y₁ y₂ : ℤ → Bool} {s : ℤ}
    (hy : ∀ x ∈ Finset.Ioc s (s + (bhsBegCap P k : ℤ)), y₁ x = y₂ x) :
    bhsValidTail P k y₁ s ↔ bhsValidTail P k y₂ s :=
  ⟨fun h1 ↦ (bhsValidTail_congr_of_begEnd P k h1
      fun x hx ↦ hy x (mem_Ioc_sub le_rfl (bhsBegEnd_bounds h1).2 hx)).1,
   fun h2 ↦ (bhsValidTail_congr_of_begEnd P k h2
      fun x hx ↦ (hy x (mem_Ioc_sub le_rfl (bhsBegEnd_bounds h2).2 hx)).symm).1⟩
/-- Strict right-window dependence of `bhsBegEnd` on `Finset.Ioc s (s + bhsBegCap P k)`. -/
theorem bhsBegEnd_congr_Ioc (P k : ℕ) {y₁ y₂ : ℤ → Bool} {s : ℤ}
    (hy : ∀ x ∈ Finset.Ioc s (s + (bhsBegCap P k : ℤ)), y₁ x = y₂ x) :
    bhsBegEnd P k y₁ s = bhsBegEnd P k y₂ s := by
  cases k with
  | zero => rfl
  | succ m =>
    rw [bhsBegEnd_succ, bhsBegEnd_succ, bhsStepSeq_congr_Ioc P m (2 * bhsQCount P (m + 1))]
    intro x hx; refine hy x (mem_Ioc_sub le_rfl ?_ hx); rw [bhsBegCap_succ]; push_cast; linarith
/-- Strict right-window dependence of `bhsOpening` on `Finset.Ioc s (s + bhsBegCap P k)`. -/
theorem bhsOpening_congr_Ioc (P k : ℕ) {y₁ y₂ : ℤ → Bool} {s : ℤ}
    (hy : ∀ x ∈ Finset.Ioc s (s + (bhsBegCap P k : ℤ)), y₁ x = y₂ x) :
    bhsOpening P k y₁ s = bhsOpening P k y₂ s := by
  induction k generalizing s with
  | zero => rfl
  | succ m ih =>
    have hstep_eq : ∀ i ≤ 2 * bhsQCount P (m + 1),
        bhsStepSeq P m y₁ s i = bhsStepSeq P m y₂ s i := fun i hi ↦
      bhsStepSeq_congr_Ioc P m i fun x hx ↦ hy x (mem_Ioc_sub le_rfl (by
        have h2 : (i : ℤ) * (bhsLen P m : ℤ) ≤ (bhsBegCap P (m + 1) : ℤ) := by
          rw [bhsBegCap_succ]; exact_mod_cast Nat.mul_le_mul_right _ hi
        omega) hx)
    have hy_si : ∀ i < 2 * bhsQCount P (m + 1), ∀ si : ℤ, bhsStepSeq P m y₁ s i = some si →
        ∀ x ∈ Finset.Ioc si (si + (bhsBegCap P m : ℤ)), y₁ x = y₂ x := fun i hi si hsi x hx ↦ by
      have hbd := bhsStepSeq_bounds hsi
      have hcap : (i : ℤ) * (bhsLen P m : ℤ) + (bhsBegCap P m : ℤ) ≤
          (bhsBegCap P (m + 1) : ℤ) := by
        rw [bhsBegCap_succ]
        exact_mod_cast (Nat.add_le_add_left (bhsBegCap_le_bhsLen P m) (i * bhsLen P m)).trans
          (by rw [show i * bhsLen P m + bhsLen P m = (i + 1) * bhsLen P m by ring]
              exact Nat.mul_le_mul_right _ hi)
      exact hy x (mem_Ioc_sub (by omega) (by omega) hx)
    rw [bhsOpening_succ, bhsOpening_succ]
    refine Finset.biUnion_congr (congrArg List.toFinset (congrArg (List.take _)
      (List.filter_congr fun i hi ↦ ?_))) fun i hi ↦ ?_
    · rw [List.mem_range] at hi; rw [← hstep_eq i hi.le]
      cases hsi : bhsStepSeq P m y₁ s i with
      | none => rfl
      | some si => rw [decide_eq_decide]; exact bhsValidTail_congr_Ioc P m (hy_si i hi si hsi)
    · have hi' := List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take
        (List.mem_toFinset.mp hi))).1
      rw [← hstep_eq i hi'.le]
      cases hsi : bhsStepSeq P m y₁ s i with
      | none => rfl | some si => exact ih (hy_si i hi' si hsi)
private lemma bhsValidTail_and_opening_shift (P k : ℕ) (y : ℤ → Bool) (m s : ℤ) :
    (bhsValidTail P k (fun x ↦ y (x + m)) s ↔ bhsValidTail P k y (s + m)) ∧
      bhsBegEnd P k (fun x ↦ y (x + m)) s = bhsBegEnd P k y (s + m) - m ∧
      bhsOpening P k (fun x ↦ y (x + m)) s = (bhsOpening P k y (s + m)).image (· - m) := by
  induction k generalizing s with
  | zero =>
    simp only [bhsValidTail_zero, bhsBegEnd_zero, bhsOpening_zero, Finset.image_singleton]
    exact ⟨trivial, by omega, by congr 1; omega⟩
  | succ r ih =>
    have hstep : ∀ i, bhsStepSeq P r (fun x ↦ y (x + m)) s i =
        (bhsStepSeq P r y (s + m) i).map (· - m) := fun i ↦ bhsStepSeq_shift P r i y m s
    have hpred : ∀ i, (match bhsStepSeq P r (fun x ↦ y (x + m)) s i with
        | some si => bhsValidTail P r (fun x ↦ y (x + m)) si | none => False) ↔
        (match bhsStepSeq P r y (s + m) i with
        | some si => bhsValidTail P r y si | none => False) := fun i ↦ by
      rw [hstep i]; cases bhsStepSeq P r y (s + m) i with
      | none => rfl
      | some v => simp only [Option.map_some]; simpa [sub_add_cancel] using (ih (v - m)).1
    refine ⟨?_, ?_, ?_⟩
    · rw [bhsValidTail_succ, bhsValidTail_succ, hstep]; constructor
      · rintro ⟨e, he, hno, hcard⟩
        rw [Option.map_eq_some_iff] at he; obtain ⟨e', he', rfl⟩ := he
        refine ⟨e', he', fun u hu ↦ ?_, ?_⟩
        · rw [Finset.mem_Ioc] at hu
          have := hno (u - m) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
          rwa [bhsMarkAfter_shift, sub_add_cancel] at this
        · convert hcard using 2; ext i; simp only [Finset.mem_filter, Finset.mem_range]
          exact and_congr_right fun _ ↦ (hpred i).symm
      · rintro ⟨e', he', hno, hcard⟩
        refine ⟨e' - m, by rw [he']; rfl, fun u hu ↦ ?_, ?_⟩
        · rw [bhsMarkAfter_shift]; rw [Finset.mem_Ioc] at hu
          exact hno (u + m) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
        · convert hcard using 2; ext i; simp only [Finset.mem_filter, Finset.mem_range]
          exact and_congr_right fun _ ↦ hpred i
    · rw [bhsBegEnd_succ, bhsBegEnd_succ, hstep]
      cases bhsStepSeq P r y (s + m) (2 * bhsQCount P (r + 1)) with
      | none => simp; omega | some _ => simp
    · rw [bhsOpening_succ, bhsOpening_succ]
      have hbi : ∀ (S : Finset ℕ) (g : ℕ → Finset ℤ),
          (S.biUnion g).image (· - m) = S.biUnion fun i ↦ (g i).image (· - m) := fun S g ↦ by
        ext x; simp only [Finset.mem_image, Finset.mem_biUnion]
        exact ⟨fun ⟨a, ⟨i, hi, hai⟩, hax⟩ ↦ ⟨i, hi, a, hai, hax⟩,
          fun ⟨i, hi, a, hai, hax⟩ ↦ ⟨a, ⟨i, hi, hai⟩, hax⟩⟩
      rw [hbi]
      refine Finset.biUnion_congr (congrArg List.toFinset (congrArg (List.take _)
        (List.filter_congr fun i _ ↦ ?_))) fun i _ ↦ ?_
      · rw [hstep i]; cases bhsStepSeq P r y (s + m) i with
        | none => rfl
        | some v =>
          simp only [Option.map_some, decide_eq_decide]
          simpa [sub_add_cancel] using (ih (v - m)).1
      · rw [hstep i]; cases bhsStepSeq P r y (s + m) i with
        | none => simp
        | some v => simp only [Option.map_some]; simpa [sub_add_cancel] using (ih (v - m)).2.2
/-- Shift-equivariance of `bhsValidTail`. -/
theorem bhsValidTail_shift (P k : ℕ) (y : ℤ → Bool) (m s : ℤ) :
    bhsValidTail P k (fun x ↦ y (x + m)) s ↔ bhsValidTail P k y (s + m) :=
  (bhsValidTail_and_opening_shift P k y m s).1
/-- Shift-equivariance of `bhsHasValidBeginning`. -/
theorem bhsHasValidBeginning_shift (P k : ℕ) (y : ℤ → Bool) (m s : ℤ) :
    bhsHasValidBeginning P k (fun x ↦ y (x + m)) s ↔ bhsHasValidBeginning P k y (s + m) :=
  and_congr (bhsMark_shift P k y m s) (bhsValidTail_shift P k y m s)
/-- Shift-equivariance of `bhsBegEnd`. -/
theorem bhsBegEnd_shift (P k : ℕ) (y : ℤ → Bool) (m s : ℤ) :
    bhsBegEnd P k (fun x ↦ y (x + m)) s = bhsBegEnd P k y (s + m) - m :=
  (bhsValidTail_and_opening_shift P k y m s).2.1
/-- Shift-equivariance of `bhsOpening`. -/
theorem bhsOpening_shift (P k : ℕ) (y : ℤ → Bool) (m s : ℤ) :
    bhsOpening P k (fun x ↦ y (x + m)) s = (bhsOpening P k y (s + m)).image (· - m) :=
  (bhsValidTail_and_opening_shift P k y m s).2.2

/-! ### Last Mark, Block End, Active Body, Causal BHS Rule, Isolation & Purity -/

/-- Largest level-`k` renewal mark in `[j - bhsLen P k, j - 1]`, or `none`. -/
def bhsLastMark (P k : ℕ) (y : ℤ → Bool) (j : ℤ) : Option ℤ :=
  ((List.Ico 1 (bhsLen P k + 1)).find? fun d : ℕ ↦
    decide (bhsMark P k y (j - (d : ℤ)))).map fun d : ℕ ↦ j - (d : ℤ)
/-- Characterization of `bhsLastMark P k y j = some s`. -/
theorem bhsLastMark_eq_some_iff (P k : ℕ) (y : ℤ → Bool) (j s : ℤ) :
    bhsLastMark P k y j = some s ↔
      j - (bhsLen P k : ℤ) ≤ s ∧ s < j ∧ bhsMark P k y s ∧
        ∀ u ∈ Finset.Ioo s j, ¬ bhsMark P k y u := by
  rw [bhsLastMark, Option.map_eq_some_iff]; constructor
  · rintro ⟨d, hfind, rfl⟩
    obtain ⟨hd1, hdL, hpd, hmin⟩ := (list_find?_Ico_eq_some_iff _ _ _).mp hfind
    refine ⟨by omega, by omega, of_decide_eq_true hpd, fun u hu ↦ ?_⟩; rw [Finset.mem_Ioo] at hu
    have hf := of_decide_eq_false (hmin (j - u).toNat (by omega) (by omega))
    rwa [show j - ((j - u).toNat : ℤ) = u by omega] at hf
  · rintro ⟨hsL, hsj, hmark, hmin⟩
    refine ⟨(j - s).toNat, (list_find?_Ico_eq_some_iff _ _ _).mpr
      ⟨by omega, by omega, by rwa [decide_eq_true_iff, show j - ((j - s).toNat : ℤ) = s by omega],
       fun d' hd'1 hd'lt ↦ decide_eq_false_iff_not.mpr
         (hmin (j - (d' : ℤ)) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩))⟩, by omega⟩
/-- `bhsLastMark P k y j` depends only on `y` on `Finset.Icc (j - bhsLookback P k) (j - 1)`. -/
theorem bhsLastMark_congr_Icc (P k : ℕ) {y₁ y₂ : ℤ → Bool} {j : ℤ}
    (hy : ∀ x ∈ Finset.Icc (j - (bhsLookback P k : ℤ)) (j - 1), y₁ x = y₂ x) :
    bhsLastMark P k y₁ j = bhsLastMark P k y₂ j := by
  simp only [bhsLastMark]; congr 1
  refine List.find?_congr rfl fun d hd ↦ ?_; rw [List.Ico.mem] at hd; rw [decide_eq_decide]
  exact bhsMark_congr_Icc P k fun x hx ↦
    hy x (mem_Icc_sub (by rw [bhsLookback_def]; omega) (by omega) hx)
/-- Shift-equivariance of `bhsLastMark`. -/
theorem bhsLastMark_shift (P k : ℕ) (y : ℤ → Bool) (m j : ℤ) :
    bhsLastMark P k (fun x ↦ y (x + m)) j = (bhsLastMark P k y (j + m)).map (· - m) := by
  simp only [bhsLastMark, Option.map_map]
  have hfind : (List.Ico 1 (bhsLen P k + 1)).find? (fun d : ℕ ↦
      decide (bhsMark P k (fun x ↦ y (x + m)) (j - (d : ℤ)))) =
      (List.Ico 1 (bhsLen P k + 1)).find? (fun d : ℕ ↦
        decide (bhsMark P k y (j + m - (d : ℤ)))) :=
    List.find?_congr rfl fun d _ ↦ by
      rw [decide_eq_decide, bhsMark_shift, show j - (d : ℤ) + m = j + m - (d : ℤ) by omega]
  rw [hfind]; cases (List.Ico 1 (bhsLen P k + 1)).find? (fun d : ℕ ↦
      decide (bhsMark P k y (j + m - (d : ℤ)))) with
  | none => rfl | some d => simp only [Option.map_some, Function.comp_apply]; congr 1; omega

/-- Right endpoint of the level-`k` block starting at `s`. -/
def bhsBlockEnd (P k : ℕ) (y : ℤ → Bool) (s : ℤ) : ℤ :=
  (bhsNextMarkAfter P k y s).getD (s + (bhsLen P k : ℤ))
theorem bhsBlockEnd_def (P k : ℕ) (y : ℤ → Bool) (s : ℤ) :
    bhsBlockEnd P k y s = (bhsNextMarkAfter P k y s).getD (s + (bhsLen P k : ℤ)) := by rfl
/-- Upper bound `bhsBlockEnd P k y s ≤ s + bhsLen P k`. -/
theorem bhsBlockEnd_le (P k : ℕ) (y : ℤ → Bool) (s : ℤ) :
    bhsBlockEnd P k y s ≤ s + (bhsLen P k : ℤ) := by
  rw [bhsBlockEnd_def]; cases h : bhsNextMarkAfter P k y s with
  | none => simp | some u => rw [bhsNextMarkAfter_eq_some_iff] at h; simpa using h.2.1
/-- For any valid level-`(k + 1)` beginning tail, `bhsBegEnd < bhsBlockEnd`. -/
theorem bhsBegEnd_lt_bhsBlockEnd {P k : ℕ} {y : ℤ → Bool} {s : ℤ}
    (h : bhsValidTail P (k + 1) y s) : bhsBegEnd P (k + 1) y s < bhsBlockEnd P (k + 1) y s := by
  rw [bhsBlockEnd_def]
  cases hnext : bhsNextMarkAfter P (k + 1) y s with
  | none =>
    simp only [Option.getD_none]; have := (bhsBegEnd_bounds h).2
    have : (bhsBegCap P (k + 1) : ℤ) < (bhsLen P (k + 1) : ℤ) := by
      exact_mod_cast bhsBegCap_lt_bhsLen P k
    omega
  | some v =>
    simp only [Option.getD_some]; obtain ⟨e, he, hno, _⟩ := (bhsValidTail_succ P k y s).mp h
    rw [bhsBegEnd_succ, he, Option.getD_some]; rw [bhsNextMarkAfter_eq_some_iff] at hnext
    by_contra hle; push Not at hle; exact hno v (Finset.mem_Ioc.mpr ⟨hnext.1, hle⟩) hnext.2.2.1
/-- `bhsBlockEnd P k y s` depends only on `y` on `Finset.Ioc s (s + bhsLen P k)`. -/
theorem bhsBlockEnd_congr_Ioc (P k : ℕ) {y₁ y₂ : ℤ → Bool} {s : ℤ}
    (hy : ∀ x ∈ Finset.Ioc s (s + (bhsLen P k : ℤ)), y₁ x = y₂ x) :
    bhsBlockEnd P k y₁ s = bhsBlockEnd P k y₂ s := by
  rw [bhsBlockEnd_def, bhsBlockEnd_def, bhsNextMarkAfter_congr_Ioc P k hy]
/-- Shift-equivariance of `bhsBlockEnd`. -/
theorem bhsBlockEnd_shift (P k : ℕ) (y : ℤ → Bool) (m s : ℤ) :
    bhsBlockEnd P k (fun x ↦ y (x + m)) s = bhsBlockEnd P k y (s + m) - m := by
  rw [bhsBlockEnd_def, bhsBlockEnd_def, bhsNextMarkAfter_shift]
  cases bhsNextMarkAfter P k y (s + m) with | none => simp; omega | some _ => simp
/-- If `s` is a level-`(k + 1)` mark, then `bhsLastMark P (k + 1) y j = some s` iff
`s < j ≤ bhsBlockEnd P (k + 1) y s`. -/
theorem bhsLastMark_eq_some_iff_mem_Ioc_blockEnd {P k : ℕ} {y : ℤ → Bool} {s j : ℤ}
    (hs : bhsMark P (k + 1) y s) :
    bhsLastMark P (k + 1) y j = some s ↔ s < j ∧ j ≤ bhsBlockEnd P (k + 1) y s := by
  rw [bhsLastMark_eq_some_iff, bhsBlockEnd_def]; constructor
  · rintro ⟨hsL, hsj, _, hno⟩; refine ⟨hsj, ?_⟩
    cases hnext : bhsNextMarkAfter P (k + 1) y s with
    | none => simp only [Option.getD_none]; omega
    | some v =>
      simp only [Option.getD_some]; rw [bhsNextMarkAfter_eq_some_iff] at hnext
      by_contra hgt; push Not at hgt
      exact hno v (Finset.mem_Ioo.mpr ⟨hnext.1, hgt⟩) (bhsMark_of_bhsMarkAfter hnext.2.2.1)
  · rintro ⟨hsj, hjR⟩
    have hjL := hjR.trans (bhsBlockEnd_le P (k + 1) y s)
    refine ⟨by omega, hsj, hs, fun u hu humark ↦ ?_⟩; rw [Finset.mem_Ioo] at hu
    have hma := (bhsMarkAfter_iff_bhsMark hu.1 hs.1).mpr humark
    cases hnext : bhsNextMarkAfter P (k + 1) y s with
    | none =>
      rw [hnext, Option.getD_none] at hjR; rw [bhsNextMarkAfter_eq_none_iff] at hnext
      exact hnext u (Finset.mem_Ioc.mpr ⟨hu.1, by omega⟩) hma
    | some v =>
      rw [hnext, Option.getD_some] at hjR; rw [bhsNextMarkAfter_eq_some_iff] at hnext
      exact hnext.2.2.2 u (Finset.mem_Ioc.mpr ⟨hu.1, by omega⟩) hma
/-- If `bhsLastMark P (k + 1) y j = some s`, then `j ≤ bhsBlockEnd P (k + 1) y s`. -/
theorem le_bhsBlockEnd_of_bhsLastMark {P k : ℕ} {y : ℤ → Bool} {s j : ℤ}
    (h : bhsLastMark P (k + 1) y j = some s) : j ≤ bhsBlockEnd P (k + 1) y s :=
  ((bhsLastMark_eq_some_iff_mem_Ioc_blockEnd
    ((bhsLastMark_eq_some_iff P (k + 1) y j s).mp h).2.2.1).mp h).2

/-- Site `j` lies in the active body of a valid level-`k` block (`1 ≤ k`). -/
def bhsInBody (P k : ℕ) (y : ℤ → Bool) (j : ℤ) : Prop :=
  1 ≤ k ∧ ∃ s : ℤ,
    bhsLastMark P k y j = some s ∧ bhsHasValidBeginning P k y s ∧ bhsBegEnd P k y s < j
@[simp] theorem bhsInBody_iff {P k : ℕ} {y : ℤ → Bool} {j : ℤ} :
    bhsInBody P k y j ↔
      1 ≤ k ∧ ∃ s : ℤ,
        bhsLastMark P k y j = some s ∧ bhsHasValidBeginning P k y s ∧ bhsBegEnd P k y s < j := by
  rfl
/-- Bounded lookback congruence for `bhsInBody` and its associated opening. -/
theorem bhsInBody_congr_Icc (P k : ℕ) {y₁ y₂ : ℤ → Bool} {j : ℤ}
    (hy : ∀ x ∈ Finset.Icc (j - (bhsLookback P k : ℤ)) (j - 1), y₁ x = y₂ x) :
    (bhsInBody P k y₁ j ↔ bhsInBody P k y₂ j) ∧
      ∀ s : ℤ, bhsLastMark P k y₁ j = some s → bhsHasValidBeginning P k y₁ s →
        bhsBegEnd P k y₁ s < j →
        bhsLastMark P k y₂ j = some s ∧ bhsHasValidBeginning P k y₂ s ∧
          bhsBegEnd P k y₂ s = bhsBegEnd P k y₁ s ∧ bhsOpening P k y₂ s = bhsOpening P k y₁ s := by
  have hfwd : ∀ (z₁ z₂ : ℤ → Bool),
      (∀ x ∈ Finset.Icc (j - (bhsLookback P k : ℤ)) (j - 1), z₁ x = z₂ x) →
      ∀ s : ℤ, bhsLastMark P k z₁ j = some s → bhsHasValidBeginning P k z₁ s →
        bhsBegEnd P k z₁ s < j →
        bhsLastMark P k z₂ j = some s ∧ bhsHasValidBeginning P k z₂ s ∧
          bhsBegEnd P k z₂ s = bhsBegEnd P k z₁ s ∧ bhsOpening P k z₂ s = bhsOpening P k z₁ s := by
    intro z₁ z₂ hz s hs hbeg hlt
    have hs2 := (bhsLastMark_congr_Icc P k hz).symm.trans hs
    have hsp := (bhsLastMark_eq_some_iff P k z₁ j s).mp hs
    have hmark2 := (bhsMark_congr_Icc P k fun x hx ↦
      hz x (mem_Icc_sub (by rw [bhsLookback_def]; omega) (by omega) hx)).mp hbeg.1
    have hloc := bhsValidTail_congr_of_begEnd P k hbeg.2 fun x hx ↦
      hz x (mem_Icc_of_Ioc (by rw [bhsLookback_def]; omega) (by omega) hx)
    exact ⟨hs2, ⟨hmark2, hloc.1⟩, hloc.2.1, hloc.2.2⟩
  refine ⟨⟨fun ⟨hk, s, hs, hbeg, hlt⟩ ↦ ?_, fun ⟨hk, s, hs, hbeg, hlt⟩ ↦ ?_⟩, hfwd y₁ y₂ hy⟩
  · obtain ⟨hs2, hbeg2, heq, _⟩ := hfwd y₁ y₂ hy s hs hbeg hlt
    exact ⟨hk, s, hs2, hbeg2, heq.symm ▸ hlt⟩
  · obtain ⟨hs1, hbeg1, heq, _⟩ := hfwd y₂ y₁ (fun x hx ↦ (hy x hx).symm) s hs hbeg hlt
    exact ⟨hk, s, hs1, hbeg1, heq.symm ▸ hlt⟩
/-- Shift-equivariance of `bhsInBody`. -/
theorem bhsInBody_shift (P k : ℕ) (y : ℤ → Bool) (m j : ℤ) :
    bhsInBody P k (fun x ↦ y (x + m)) j ↔ bhsInBody P k y (j + m) := by
  simp only [bhsInBody_iff]; refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨s, hs, hbeg, hlt⟩
    rw [bhsLastMark_shift, Option.map_eq_some_iff] at hs; obtain ⟨s', hs', rfl⟩ := hs
    rw [bhsHasValidBeginning_shift, sub_add_cancel] at hbeg
    rw [bhsBegEnd_shift, sub_add_cancel] at hlt; exact ⟨s', hs', hbeg, by omega⟩
  · rintro ⟨s', hs', hbeg', hlt'⟩
    refine ⟨s' - m, by rw [bhsLastMark_shift, hs']; rfl,
      by rwa [bhsHasValidBeginning_shift, sub_add_cancel],
      by rw [bhsBegEnd_shift, sub_add_cancel]; omega⟩

/-- Smallest active hierarchical level `k ≥ 1` whose body contains site `j`, or `none`. -/
noncomputable def bhsActiveLevel (P : ℕ) (y : ℤ → Bool) (j : ℤ) : Option ℕ :=
  @dite (Option ℕ) (∃ k : ℕ, bhsInBody P k y j) (Classical.propDecidable _)
    (fun h ↦ some (@Nat.find _ (Classical.decPred _) h)) (fun _ ↦ none)
theorem bhsActiveLevel_def (P : ℕ) (y : ℤ → Bool) (j : ℤ) :
    bhsActiveLevel P y j =
      @dite (Option ℕ) (∃ k : ℕ, bhsInBody P k y j) (Classical.propDecidable _)
        (fun h ↦ some (@Nat.find _ (Classical.decPred _) h)) (fun _ ↦ none) := by rfl
private lemma bhsActiveLevel_congr {P : ℕ} {y₁ y₂ : ℤ → Bool} {j₁ j₂ : ℤ}
    (hin : ∀ k, bhsInBody P k y₁ j₁ ↔ bhsInBody P k y₂ j₂) :
    bhsActiveLevel P y₁ j₁ = bhsActiveLevel P y₂ j₂ := by
  classical
  simp only [bhsActiveLevel_def]
  by_cases h1 : ∃ k, bhsInBody P k y₁ j₁
  · have h2 := (exists_congr hin).mp h1
    rw [dite_eq_left h1, dite_eq_left h2]; congr 1; exact Nat.find_congr' fun {k} ↦ hin k
  · rw [dite_eq_right h1, dite_eq_right (mt (exists_congr hin).mpr h1)]
/-- Shift-equivariance of `bhsActiveLevel`. -/
theorem bhsActiveLevel_shift (P : ℕ) (y : ℤ → Bool) (m j : ℤ) :
    bhsActiveLevel P (fun x ↦ y (x + m)) j = bhsActiveLevel P y (j + m) :=
  bhsActiveLevel_congr fun k ↦ bhsInBody_shift P k y m j

/-- Absolute `ℤ`-coordinate dependency set at site `j` for the BHS hierarchy. -/
noncomputable def bhsSiteDepSet (P : ℕ) (y : ℤ → Bool) (j : ℤ) : Finset ℤ :=
  match bhsActiveLevel P y j with
  | none => ∅
  | some k => match bhsLastMark P k y j with | some s => bhsOpening P k y s | none => ∅
theorem bhsSiteDepSet_def (P : ℕ) (y : ℤ → Bool) (j : ℤ) :
    bhsSiteDepSet P y j =
      match bhsActiveLevel P y j with
      | none => ∅
      | some k => match bhsLastMark P k y j with | some s => bhsOpening P k y s | none => ∅ := by
  rfl
/-- Site bias `ξ_j` at site `j` for the BHS hierarchy. -/
noncomputable def bhsSiteBias (P : ℕ) (y : ℤ → Bool) (j : ℤ) : ℝ :=
  match bhsActiveLevel P y j with | none => 1 / 2 | some k => 1 / 2 + bhsBias P k
theorem bhsSiteBias_def (P : ℕ) (y : ℤ → Bool) (j : ℤ) :
    bhsSiteBias P y j =
      match bhsActiveLevel P y j with | none => 1 / 2 | some k => 1 / 2 + bhsBias P k := by rfl
/-- Shift-equivariance of `bhsSiteDepSet`. -/
theorem bhsSiteDepSet_shift (P : ℕ) (y : ℤ → Bool) (m j : ℤ) :
    bhsSiteDepSet P (fun x ↦ y (x + m)) j = (bhsSiteDepSet P y (j + m)).image (· - m) := by
  rw [bhsSiteDepSet_def, bhsSiteDepSet_def, bhsActiveLevel_shift]
  cases bhsActiveLevel P y (j + m) with
  | none => simp
  | some k =>
    dsimp only; rw [bhsLastMark_shift]; cases bhsLastMark P k y (j + m) with
    | none => simp
    | some s =>
      simp only [Option.map_some]; simpa [sub_add_cancel] using bhsOpening_shift P k y m (s - m)
/-- Shift-equivariance of `bhsSiteBias`. -/
theorem bhsSiteBias_shift (P : ℕ) (y : ℤ → Bool) (m j : ℤ) :
    bhsSiteBias P (fun x ↦ y (x + m)) j = bhsSiteBias P y (j + m) := by
  rw [bhsSiteBias_def, bhsSiteBias_def, bhsActiveLevel_shift]

/-- Embed a one-sided past `yTail : ℕ → Bool` into `ℤ → Bool` on negative integers. -/
def bhsEmbedPast (yTail : ℕ → Bool) : ℤ → Bool :=
  fun t ↦ if t < 0 then yTail (-t - 1).toNat else false
@[simp] theorem bhsEmbedPast_neg (yTail : ℕ → Bool) {t : ℤ} (ht : t < 0) :
    bhsEmbedPast yTail t = yTail (-t - 1).toNat := by unfold bhsEmbedPast; simp [ht]
/-- One-sided BHS dependency selector `S : (ℕ → Bool) → Finset ℕ`. -/
noncomputable def bhsRuleS (P : ℕ) (yTail : ℕ → Bool) : Finset ℕ :=
  (bhsSiteDepSet P (bhsEmbedPast yTail) 0).image fun t ↦ (-t).toNat
theorem bhsRuleS_def (P : ℕ) (yTail : ℕ → Bool) :
    bhsRuleS P yTail = (bhsSiteDepSet P (bhsEmbedPast yTail) 0).image fun t ↦ (-t).toNat := by rfl
/-- One-sided BHS bias function `ξ : (ℕ → Bool) → ℝ`. -/
noncomputable def bhsRuleXi (P : ℕ) (yTail : ℕ → Bool) : ℝ := bhsSiteBias P (bhsEmbedPast yTail) 0
theorem bhsRuleXi_def (P : ℕ) (yTail : ℕ → Bool) :
    bhsRuleXi P yTail = bhsSiteBias P (bhsEmbedPast yTail) 0 := by rfl

private lemma lt_of_mem_bhsSiteDepSet (P : ℕ) (y : ℤ → Bool) (j t : ℤ)
    (ht : t ∈ bhsSiteDepSet P y j) : t < j := by
  classical
  rw [bhsSiteDepSet_def] at ht
  cases hact : bhsActiveLevel P y j with
  | none => simp [hact] at ht
  | some k =>
    simp only [hact] at ht; rw [bhsActiveLevel_def] at hact; split_ifs at hact with hex
    injection hact with hk; subst hk; obtain ⟨_, s, hs, hbeg, hlt⟩ := Nat.find_spec hex
    rw [hs] at ht; have := Finset.mem_Ioc.mp (bhsOpening_subset_Ioc hbeg.2 ht); omega
private lemma bhsActiveLevel_congr_neg (P : ℕ) {y₁ y₂ : ℤ → Bool}
    (hy : ∀ t : ℤ, t < 0 → y₁ t = y₂ t) :
    bhsActiveLevel P y₁ 0 = bhsActiveLevel P y₂ 0 ∧
      bhsSiteDepSet P y₁ 0 = bhsSiteDepSet P y₂ 0 ∧
      bhsSiteBias P y₁ 0 = bhsSiteBias P y₂ 0 := by
  classical
  have hact : bhsActiveLevel P y₁ 0 = bhsActiveLevel P y₂ 0 := bhsActiveLevel_congr fun k ↦
    (bhsInBody_congr_Icc P k fun x hx ↦ hy x (by have := (Finset.mem_Icc.mp hx).2; omega)).1
  refine ⟨hact, ?_, by rw [bhsSiteBias_def, bhsSiteBias_def, hact]⟩
  rw [bhsSiteDepSet_def, bhsSiteDepSet_def, hact]
  cases h : bhsActiveLevel P y₂ 0 with
  | none => rfl
  | some k =>
    dsimp only; have h1 := hact.trans h; rw [bhsActiveLevel_def] at h1; split_ifs at h1 with hex
    injection h1 with hk; subst hk; obtain ⟨_, s, hs, hbeg, hlt⟩ := Nat.find_spec hex
    have hloc := (bhsInBody_congr_Icc P (Nat.find hex) fun x hx ↦
      hy x (by have := (Finset.mem_Icc.mp hx).2; omega)).2 s hs hbeg hlt
    rw [hs, hloc.1]; dsimp only; exact hloc.2.2.2.symm
/-- Evaluating `bhsDependencySet (bhsRuleS P) y j` recovers `bhsSiteDepSet P y j`. -/
theorem bhsDependencySet_bhsRuleS (P : ℕ) (y : ℤ → Bool) (j : ℤ) :
    bhsDependencySet (bhsRuleS P) y j = bhsSiteDepSet P y j := by
  let y' : ℤ → Bool := fun x ↦ y (x + j)
  let y'' : ℤ → Bool := bhsEmbedPast (fun d ↦ y (j - 1 - (d : ℤ)))
  have hdep := (bhsActiveLevel_congr_neg P (y₁ := y'') (y₂ := y') fun t ht ↦ by
    dsimp only [y'', y']; rw [bhsEmbedPast_neg _ ht]; congr 1; omega).2.1
  have hsh : bhsSiteDepSet P y' 0 = (bhsSiteDepSet P y j).image (· - j) := by
    simpa [y'] using bhsSiteDepSet_shift P y j 0
  ext u; rw [mem_bhsDependencySet_iff, bhsRuleS_def]
  change (∃ d : ℕ, d ∈ (bhsSiteDepSet P y'' 0).image (fun t ↦ (-t).toNat) ∧ j - (d : ℤ) = u) ↔
    u ∈ bhsSiteDepSet P y j
  constructor
  · rintro ⟨d, hd, rfl⟩; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
    have ht_neg := lt_of_mem_bhsSiteDepSet P y'' 0 t ht
    rw [hdep, hsh, Finset.mem_image] at ht; obtain ⟨v, hv, rfl⟩ := ht
    rwa [show j - ((-(v - j)).toNat : ℤ) = v by omega]
  · intro hu; have hu_lt := lt_of_mem_bhsSiteDepSet P y j u hu
    refine ⟨(j - u).toNat, Finset.mem_image.mpr ⟨u - j, ?_, by omega⟩, by omega⟩
    rw [hdep, hsh, Finset.mem_image]; exact ⟨u, hu, rfl⟩
/-- Evaluating `bhsRuleXi P` on the past of `y` before `j` recovers `bhsSiteBias P y j`. -/
theorem bhsRuleXi_eval (P : ℕ) (y : ℤ → Bool) (j : ℤ) :
    bhsRuleXi P (fun d ↦ y (j - 1 - (d : ℤ))) = bhsSiteBias P y j := by
  rw [bhsRuleXi_def]
  exact ((bhsActiveLevel_congr_neg P (y₂ := fun x ↦ y (x + j)) fun t ht ↦ by
    rw [bhsEmbedPast_neg _ ht]; congr 1; omega).2.2).trans
    (by simpa using bhsSiteBias_shift P y j 0)

/-- Deterministic causal isolation inside any active level-`(k + 1)` block body. -/
theorem bhsSiteDepSet_causal_isolation {P k : ℕ} {y : ℤ → Bool} {s j : ℤ}
    (hbeg : bhsHasValidBeginning P (k + 1) y s)
    (hj₀ : bhsBegEnd P (k + 1) y s < j) (hjR : j ≤ bhsBlockEnd P (k + 1) y s) :
    bhsSiteDepSet P y j = bhsOpening P (k + 1) y s ∨
      ∀ t ∈ bhsSiteDepSet P y j, bhsBegEnd P (k + 1) y s + 1 ≤ t ∧ t < j := by
  classical
  have hs_lt := (bhsBegEnd_bounds hbeg.2).1
  have hlast : bhsLastMark P (k + 1) y j = some s :=
    (bhsLastMark_eq_some_iff_mem_Ioc_blockEnd hbeg.1).mpr ⟨by omega, hjR⟩
  have hin : bhsInBody P (k + 1) y j := ⟨by omega, s, hlast, hbeg, hj₀⟩
  have hex : ∃ m, bhsInBody P m y j := ⟨k + 1, hin⟩; set r := Nat.find hex
  have hact : bhsActiveLevel P y j = some r := by rw [bhsActiveLevel_def]; exact dite_eq_left hex
  rcases eq_or_lt_of_le (Nat.find_min' hex hin) with heq | hlt
  · left; have heq' : r = k + 1 := heq; rw [bhsSiteDepSet_def, hact]; dsimp only; rw [heq', hlast]
  · right; obtain ⟨_, s', hs', hbeg', hbeg'_lt⟩ := Nat.find_spec hex
    rw [bhsSiteDepSet_def, hact]; dsimp only; rw [hs']
    have hj₀_mark_r := bhsMark_of_le (by omega : r ≤ k) (bhsMark_bhsBegEnd hbeg)
    have hs'_spec := (bhsLastMark_eq_some_iff P r y j s').mp hs'
    have hj₀_le_s' : bhsBegEnd P (k + 1) y s ≤ s' := by
      by_contra hgt; push Not at hgt
      exact hs'_spec.2.2.2 _ (Finset.mem_Ioo.mpr ⟨hgt, hj₀⟩) hj₀_mark_r
    intro t ht; have := Finset.mem_Ioc.mp (bhsOpening_subset_Ioc hbeg'.2 ht); omega
/-- No site inside the opening of a valid level-`k` beginning lies in any level `1 ≤ r ≤ k`
body. -/
theorem not_bhsInBody_of_mem_bhsOpening {P k : ℕ} {y : ℤ → Bool} {s : ℤ}
    (hbeg : bhsHasValidBeginning P k y s) :
    ∀ j ∈ bhsOpening P k y s, ∀ r : ℕ, 1 ≤ r → r ≤ k → ¬ bhsInBody P r y j := by
  induction k generalizing s with
  | zero => intro _ _ _ hr0 hle; omega
  | succ m ih =>
    intro j hj r hr1 hrle
    rcases eq_or_lt_of_le hrle with rfl | hlt
    · rintro ⟨_, s', hs', _, hlt_j⟩
      have hj_ioc := Finset.mem_Ioc.mp (bhsOpening_subset_Ioc hbeg.2 hj)
      have hlast : bhsLastMark P (m + 1) y j = some s :=
        (bhsLastMark_eq_some_iff_mem_Ioc_blockEnd hbeg.1).mpr
          ⟨hj_ioc.1, hj_ioc.2.trans (bhsBegEnd_lt_bhsBlockEnd hbeg.2).le⟩
      rw [hlast, Option.some.injEq] at hs'; subst hs'; omega
    · rw [bhsOpening_succ, Finset.mem_biUnion] at hj; obtain ⟨i, hi, hji⟩ := hj
      have hi' := List.mem_filter.mp (List.mem_of_mem_take (List.mem_toFinset.mp hi))
      cases hsi : bhsStepSeq P m y s i with
      | none => simp [hsi] at hji
      | some si =>
        simp only [hsi] at hi' hji
        have hmark_si : bhsMark P m y si := by
          cases i with
          | zero =>
            rw [bhsStepSeq_zero, Option.some.injEq] at hsi; subst hsi; exact bhsMark_of_succ hbeg.1
          | succ _ => exact bhsStepSeq_mark_of_succ hsi
        exact ih ⟨hmark_si, of_decide_eq_true hi'.2⟩ j hji r hr1 (by omega)
/-- Deterministic opening purity for nested valid beginnings. -/
theorem bhsSiteDepSet_opening_purity {P k : ℕ} {y : ℤ → Bool} {s₁ s₂ : ℤ}
    (hbeg₂ : bhsHasValidBeginning P (k + 2) y s₂)
    (hbeg₁ : bhsHasValidBeginning P (k + 1) y s₁)
    (hs₁_ge : bhsBegEnd P (k + 2) y s₂ ≤ s₁)
    (he₁_le : bhsBegEnd P (k + 1) y s₁ ≤ bhsBlockEnd P (k + 2) y s₂) :
    ∀ j ∈ bhsOpening P (k + 1) y s₁,
      bhsSiteDepSet P y j = bhsOpening P (k + 2) y s₂ ∧
        bhsSiteBias P y j = 1 / 2 + bhsBias P (k + 2) := by
  classical
  intro j hj
  have hj_ioc := Finset.mem_Ioc.mp (bhsOpening_subset_Ioc hbeg₁.2 hj)
  have hs₂_lt := (bhsBegEnd_bounds hbeg₂.2).1
  have hlast₂ : bhsLastMark P (k + 2) y j = some s₂ :=
    (bhsLastMark_eq_some_iff_mem_Ioc_blockEnd (k := k + 1) hbeg₂.1).mpr
      ⟨by omega, hj_ioc.2.trans he₁_le⟩
  have hin₂ : bhsInBody P (k + 2) y j := ⟨by omega, s₂, hlast₂, hbeg₂, by omega⟩
  have hex : ∃ m, bhsInBody P m y j := ⟨k + 2, hin₂⟩
  have hfind : Nat.find hex = k + 2 := by
    refine le_antisymm (Nat.find_min' hex hin₂) ?_
    by_contra hlt; push Not at hlt; have hr_in := Nat.find_spec hex
    exact not_bhsInBody_of_mem_bhsOpening hbeg₁ j hj (Nat.find hex) hr_in.1 (by omega) hr_in
  have hact : bhsActiveLevel P y j = some (k + 2) := by
    rw [bhsActiveLevel_def, dite_eq_left hex, hfind]
  rw [bhsSiteDepSet_def, bhsSiteBias_def, hact]; dsimp only; rw [hlast₂]; exact ⟨rfl, rfl⟩

/-! ### Block Decomposition, Nesting, `IsBHSRule`, and $\ell^{2+\varepsilon}$ Variation -/

private def bhsBodyStart (P k : ℕ) (y : ℤ → Bool) : Option ℤ :=
  match bhsLastMark P (k + 1) y 0 with
  | some s =>
    if bhsHasValidBeginning P (k + 1) y s ∧ bhsBegEnd P (k + 1) y s < 0 then some s else none
  | none => none
/-- Level-`(k + 1)` block beginning interval `(s, bhsBegEnd]` containing `0` in its body, or `∅`. -/
def bhsO (P k : ℕ) (y : ℤ → Bool) : Finset ℤ :=
  (bhsBodyStart P k y).elim ∅ fun s ↦ Finset.Ioc s (bhsBegEnd P (k + 1) y s)
/-- Level-`(k + 1)` opening set of the block containing `0` in its body, or `∅`. -/
def bhsC (P k : ℕ) (y : ℤ → Bool) : Finset ℤ :=
  (bhsBodyStart P k y).elim ∅ fun s ↦ bhsOpening P (k + 1) y s
/-- Right block endpoint of the level-`(k + 1)` block containing `0` in its body, or `0`. -/
def bhsR (P k : ℕ) (y : ℤ → Bool) : ℤ :=
  (bhsBodyStart P k y).elim 0 fun s ↦ bhsBlockEnd P (k + 1) y s
theorem bhsO_def (P k : ℕ) (y : ℤ → Bool) :
    bhsO P k y = match bhsLastMark P (k + 1) y 0 with
      | some s => if bhsHasValidBeginning P (k + 1) y s ∧ bhsBegEnd P (k + 1) y s < 0 then
          Finset.Ioc s (bhsBegEnd P (k + 1) y s) else ∅
      | none => ∅ := by
  unfold bhsO bhsBodyStart; cases bhsLastMark P (k + 1) y 0 with
  | none => rfl | some _ => dsimp only; split_ifs <;> rfl
theorem bhsC_def (P k : ℕ) (y : ℤ → Bool) :
    bhsC P k y = match bhsLastMark P (k + 1) y 0 with
      | some s => if bhsHasValidBeginning P (k + 1) y s ∧ bhsBegEnd P (k + 1) y s < 0 then
          bhsOpening P (k + 1) y s else ∅
      | none => ∅ := by
  unfold bhsC bhsBodyStart; cases bhsLastMark P (k + 1) y 0 with
  | none => rfl | some _ => dsimp only; split_ifs <;> rfl
theorem bhsR_def (P k : ℕ) (y : ℤ → Bool) :
    bhsR P k y = match bhsLastMark P (k + 1) y 0 with
      | some s => if bhsHasValidBeginning P (k + 1) y s ∧ bhsBegEnd P (k + 1) y s < 0 then
          bhsBlockEnd P (k + 1) y s else 0
      | none => 0 := by
  unfold bhsR bhsBodyStart; cases bhsLastMark P (k + 1) y 0 with
  | none => rfl | some _ => dsimp only; split_ifs <;> rfl

private lemma measurableSet_of_depends_on_finset (F : Finset ℤ) {S : Set (ℤ → Bool)}
    (hS : ∀ y₁ y₂ : ℤ → Bool, (∀ t ∈ F, y₁ t = y₂ t) → (y₁ ∈ S ↔ y₂ ∈ S)) : MeasurableSet S := by
  let π : (ℤ → Bool) → (F → Bool) := fun y t ↦ y t.val
  have hpre : S = π ⁻¹' (π '' S) := by
    ext y; exact ⟨fun hy ↦ ⟨y, hy, rfl⟩,
      fun ⟨y', hy', heq⟩ ↦ (hS y' y fun t ht ↦ congrFun heq ⟨t, ht⟩).mp hy'⟩
  rw [hpre]
  exact (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.val)
    (Set.toFinite (π '' S)).measurableSet
private lemma bhsBodyStart_congr_Icc (P k : ℕ) {y₁ y₂ : ℤ → Bool}
    (hy : ∀ t ∈ Finset.Icc (-(bhsLookback P (k + 1) : ℤ)) (-1), y₁ t = y₂ t) :
    bhsBodyStart P k y₁ = bhsBodyStart P k y₂ ∧
      ∀ s : ℤ, bhsBodyStart P k y₁ = some s →
        bhsLastMark P (k + 1) y₁ 0 = some s ∧
        bhsBegEnd P (k + 1) y₂ s = bhsBegEnd P (k + 1) y₁ s ∧
        bhsOpening P (k + 1) y₂ s = bhsOpening P (k + 1) y₁ s := by
  have hy0 : ∀ x ∈ Finset.Icc (0 - (bhsLookback P (k + 1) : ℤ)) (0 - 1), y₁ x = y₂ x := by
    simpa using hy
  have hlast := bhsLastMark_congr_Icc P (k + 1) hy0
  have heq : bhsBodyStart P k y₁ = bhsBodyStart P k y₂ := by
    unfold bhsBodyStart; rw [← hlast]; cases hs : bhsLastMark P (k + 1) y₁ 0 with
    | none => rfl
    | some s =>
      dsimp only
      have h1 := (bhsInBody_congr_Icc P (k + 1) hy0).2 s hs
      have h2 := (bhsInBody_congr_Icc P (k + 1) (fun x hx ↦ (hy0 x hx).symm)).2 s
        (hlast.symm.trans hs)
      by_cases hc : bhsHasValidBeginning P (k + 1) y₁ s ∧ bhsBegEnd P (k + 1) y₁ s < 0
      · obtain ⟨_, a', e, _⟩ := h1 hc.1 hc.2
        have hc2 : bhsHasValidBeginning P (k + 1) y₂ s ∧ bhsBegEnd P (k + 1) y₂ s < 0 :=
          ⟨a', e.symm ▸ hc.2⟩
        simp only [hc, hc2]
      · have hc2 : ¬ (bhsHasValidBeginning P (k + 1) y₂ s ∧ bhsBegEnd P (k + 1) y₂ s < 0) :=
          fun ⟨a, b⟩ ↦ by obtain ⟨_, a', e, _⟩ := h2 a b; exact hc ⟨a', e.symm ▸ b⟩
        simp only [hc, hc2, ite_false]
  refine ⟨heq, fun s hs ↦ ?_⟩
  unfold bhsBodyStart at hs; cases hl : bhsLastMark P (k + 1) y₁ 0 with
  | none => simp [hl] at hs
  | some s' =>
    simp only [hl] at hs; split_ifs at hs with hc; injection hs with hss'; subst hss'
    obtain ⟨_, _, e, o⟩ := (bhsInBody_congr_Icc P (k + 1) hy0).2 s' hl hc.1 hc.2; exact ⟨rfl, e, o⟩
/-- `bhsO P k y` depends only on `y` on `Finset.Icc (-bhsLookback P (k + 1)) (-1)`. -/
theorem bhsO_congr_Icc (P k : ℕ) {y₁ y₂ : ℤ → Bool}
    (hy : ∀ t ∈ Finset.Icc (-(bhsLookback P (k + 1) : ℤ)) (-1), y₁ t = y₂ t) :
    bhsO P k y₁ = bhsO P k y₂ := by
  obtain ⟨heq, hspec⟩ := bhsBodyStart_congr_Icc P k hy
  unfold bhsO; rw [← heq]; cases hs : bhsBodyStart P k y₁ with
  | none => rfl | some s => simp only [Option.elim_some, (hspec s hs).2.1]
/-- `bhsC P k y` depends only on `y` on `Finset.Icc (-bhsLookback P (k + 1)) (-1)`. -/
theorem bhsC_congr_Icc (P k : ℕ) {y₁ y₂ : ℤ → Bool}
    (hy : ∀ t ∈ Finset.Icc (-(bhsLookback P (k + 1) : ℤ)) (-1), y₁ t = y₂ t) :
    bhsC P k y₁ = bhsC P k y₂ := by
  obtain ⟨heq, hspec⟩ := bhsBodyStart_congr_Icc P k hy
  unfold bhsC; rw [← heq]; cases hs : bhsBodyStart P k y₁ with
  | none => rfl | some s => simp only [Option.elim_some, (hspec s hs).2.2]
/-- `bhsR P k y` depends only on `y` on
`Finset.Icc (-bhsLookback P (k + 1)) (bhsLen P (k + 1))`. -/
theorem bhsR_congr_Icc (P k : ℕ) {y₁ y₂ : ℤ → Bool}
    (hy : ∀ t ∈ Finset.Icc (-(bhsLookback P (k + 1) : ℤ)) (bhsLen P (k + 1) : ℤ), y₁ t = y₂ t) :
    bhsR P k y₁ = bhsR P k y₂ := by
  obtain ⟨heq, hspec⟩ := bhsBodyStart_congr_Icc P k fun t ht ↦
    hy t (mem_Icc_sub le_rfl (by omega) ht)
  unfold bhsR; rw [← heq]; cases hs : bhsBodyStart P k y₁ with
  | none => rfl
  | some s =>
    simp only [Option.elim_some]
    have hsp := (bhsLastMark_eq_some_iff P (k + 1) y₁ 0 s).mp (hspec s hs).1
    exact bhsBlockEnd_congr_Ioc P (k + 1) fun x hx ↦
      hy x (mem_Icc_of_Ioc (by rw [bhsLookback_def]; omega) (by omega) hx)
/-- Clause 1 of `HasBHSBlockDecomposition`: level sets of `bhsO P k` are measurable. -/
theorem measurableSet_bhsO_eq (P k : ℕ) (s : Finset ℤ) :
    MeasurableSet {y : ℤ → Bool | bhsO P k y = s} :=
  measurableSet_of_depends_on_finset (Finset.Icc (-(bhsLookback P (k + 1) : ℤ)) (-1))
    fun _ _ hy ↦ by simp only [Set.mem_ofPred_eq, bhsO_congr_Icc P k hy]
/-- Clause 2 of `HasBHSBlockDecomposition`: level sets of `bhsC P k` are measurable. -/
theorem measurableSet_bhsC_eq (P k : ℕ) (s : Finset ℤ) :
    MeasurableSet {y : ℤ → Bool | bhsC P k y = s} :=
  measurableSet_of_depends_on_finset (Finset.Icc (-(bhsLookback P (k + 1) : ℤ)) (-1))
    fun _ _ hy ↦ by simp only [Set.mem_ofPred_eq, bhsC_congr_Icc P k hy]
/-- Clause 3 of `HasBHSBlockDecomposition`: `bhsR P k` is measurable. -/
theorem measurable_bhsR (P k : ℕ) : Measurable (bhsR P k) := fun _ _ ↦
  measurableSet_of_depends_on_finset
    (Finset.Icc (-(bhsLookback P (k + 1) : ℤ)) (bhsLen P (k + 1) : ℤ))
    fun _ _ hy ↦ by simp only [Set.mem_preimage, bhsR_congr_Icc P k hy]
private lemma bhsO_max_unpack {P k : ℕ} {y : ℤ → Bool} {j₀ : ℤ}
    (hj₀ : j₀ ∈ bhsO P k y) (hmax : ∀ t ∈ bhsO P k y, t ≤ j₀) :
    ∃ s : ℤ, bhsHasValidBeginning P (k + 1) y s ∧ bhsBegEnd P (k + 1) y s = j₀ ∧
      bhsC P k y = bhsOpening P (k + 1) y s ∧ bhsR P k y = bhsBlockEnd P (k + 1) y s := by
  unfold bhsO at hj₀ hmax; unfold bhsC bhsR
  cases hs : bhsBodyStart P k y with
  | none => simp [hs] at hj₀
  | some s =>
    simp only [hs, Option.elim_some] at hj₀ hmax ⊢
    unfold bhsBodyStart at hs; cases hl : bhsLastMark P (k + 1) y 0 with
    | none => simp [hl] at hs
    | some s' =>
      simp only [hl] at hs; split_ifs at hs with hcond; injection hs with hss'; subst hss'
      have hge := hmax _ (Finset.mem_Ioc.mpr ⟨(bhsBegEnd_bounds hcond.1.2).1, le_rfl⟩)
      exact ⟨s', hcond.1, le_antisymm hge (Finset.mem_Ioc.mp hj₀).2, rfl, rfl⟩
/-- Clause 4 of `HasBHSBlockDecomposition`: odd cardinality and bound `C_k ⊆ (-∞, max O_k]`. -/
theorem bhsO_max_spec {P : ℕ} (hP : 0 < P) (k : ℕ) (y : ℤ → Bool) (j₀ : ℤ)
    (hj₀ : j₀ ∈ bhsO P k y) (hmax : ∀ t ∈ bhsO P k y, t ≤ j₀) :
    Odd (bhsC P k y).card ∧ ∀ t ∈ bhsC P k y, t ≤ j₀ := by
  obtain ⟨_, hbeg, heq, hC, _⟩ := bhsO_max_unpack hj₀ hmax
  rw [hC]; exact ⟨odd_card_bhsOpening hP hbeg.2, fun t ht ↦ by
    have := (Finset.mem_Ioc.mp (bhsOpening_subset_Ioc hbeg.2 ht)).2; omega⟩
/-- Clause 5 of `HasBHSBlockDecomposition`: causal isolation inside `(max O_k, R_k]`. -/
theorem bhsO_causal_isolation (P k : ℕ) (y : ℤ → Bool) (j₀ j : ℤ)
    (hj₀ : j₀ ∈ bhsO P k y) (hmax : ∀ t ∈ bhsO P k y, t ≤ j₀)
    (hgt : j₀ < j) (hle : j ≤ bhsR P k y) :
    bhsDependencySet (bhsRuleS P) y j = bhsC P k y ∨
      ∀ t ∈ bhsDependencySet (bhsRuleS P) y j, j₀ + 1 ≤ t ∧ t < j := by
  obtain ⟨_, hbeg, heq, hC, hR⟩ := bhsO_max_unpack hj₀ hmax
  rw [bhsDependencySet_bhsRuleS, hC]; rw [← heq] at hgt ⊢; rw [hR] at hle
  exact bhsSiteDepSet_causal_isolation hbeg hgt hle

/-- Two-level nesting predicate at the origin. -/
def bhsNested (P k : ℕ) (y : ℤ → Bool) : Prop :=
  ∃ s₁ s₂ : ℤ,
    bhsLastMark P (k + 1) y 0 = some s₁ ∧ bhsHasValidBeginning P (k + 1) y s₁ ∧
    bhsBegEnd P (k + 1) y s₁ < 0 ∧ bhsLastMark P (k + 2) y 0 = some s₂ ∧
    bhsHasValidBeginning P (k + 2) y s₂ ∧ bhsBegEnd P (k + 2) y s₂ ≤ s₁
@[simp] theorem bhsNested_iff {P k : ℕ} {y : ℤ → Bool} :
    bhsNested P k y ↔
      ∃ s₁ s₂ : ℤ,
        bhsLastMark P (k + 1) y 0 = some s₁ ∧ bhsHasValidBeginning P (k + 1) y s₁ ∧
        bhsBegEnd P (k + 1) y s₁ < 0 ∧ bhsLastMark P (k + 2) y 0 = some s₂ ∧
        bhsHasValidBeginning P (k + 2) y s₂ ∧ bhsBegEnd P (k + 2) y s₂ ≤ s₁ := by rfl
/-- Opening purity and cardinality consequences of `bhsNested P k y`. -/
theorem bhsNested_imp_opening_purity {P : ℕ} (hP : 0 < P) {k : ℕ} {y : ℤ → Bool}
    (hn : bhsNested P k y) :
    (bhsC P k y).card = bhsOpenCard P (k + 1) ∧ Odd (bhsC P (k + 1) y).card ∧
      (∀ t ∈ bhsC P (k + 1) y, ∀ j ∈ bhsC P k y, t < j) ∧
      ∀ j ∈ bhsC P k y, j < 0 ∧ bhsDependencySet (bhsRuleS P) y j = bhsC P (k + 1) y ∧
        bhsRuleXi P (fun d ↦ y (j - 1 - (d : ℤ))) = 1 / 2 + bhsBias P (k + 2) := by
  obtain ⟨s₁, s₂, hs₁, hbeg₁, he₁_neg, hs₂, hbeg₂, he₂_le⟩ := hn
  have hs₁_lt := (bhsBegEnd_bounds hbeg₁.2).1; have he₂_neg : bhsBegEnd P (k + 2) y s₂ < 0 := by
    omega
  have hC1 : bhsC P k y = bhsOpening P (k + 1) y s₁ := by
    rw [bhsC_def, hs₁]; simp only [hbeg₁, he₁_neg, and_self, ite_true]
  have hC2 : bhsC P (k + 1) y = bhsOpening P (k + 2) y s₂ := by
    rw [bhsC_def, show k + 1 + 1 =
      k + 2 from rfl, hs₂]; simp only [hbeg₂, he₂_neg, and_self, ite_true]
  have h0_le_R2 : 0 ≤ bhsBlockEnd P (k + 2) y s₂ := le_bhsBlockEnd_of_bhsLastMark (k := k + 1) hs₂
  have hpurity := bhsSiteDepSet_opening_purity hbeg₂ hbeg₁ he₂_le (by omega)
  rw [hC1, hC2]
  refine ⟨card_bhsOpening hbeg₁.2, odd_card_bhsOpening hP hbeg₂.2, fun t ht j hj ↦ ?_,
    fun j hj ↦ ?_⟩
  · have := Finset.mem_Ioc.mp (bhsOpening_subset_Ioc hbeg₂.2 ht)
    have := Finset.mem_Ioc.mp (bhsOpening_subset_Ioc hbeg₁.2 hj); omega
  · have := Finset.mem_Ioc.mp (bhsOpening_subset_Ioc hbeg₁.2 hj)
    obtain ⟨hdep, hbias⟩ := hpurity j hj
    exact ⟨by omega, (bhsDependencySet_bhsRuleS P y j).trans hdep,
      (bhsRuleXi_eval P y j).trans hbias⟩
/-- Both `bhsNested P k y` and `bhsC P k y` depend only on `y` on
`Finset.Icc (-bhsLookback P (k + 2)) (-1)`. -/
theorem bhsNested_depends_on_neg (P k : ℕ) {y₁ y₂ : ℤ → Bool}
    (hy : ∀ t ∈ Finset.Icc (-(bhsLookback P (k + 2) : ℤ)) (-1), y₁ t = y₂ t) :
    (bhsNested P k y₁ ↔ bhsNested P k y₂) ∧ bhsC P k y₁ = bhsC P k y₂ := by
  have hlook_lt : bhsLookback P (k + 1) < bhsLookback P (k + 2) :=
    bhsLookback_strictMono P (by omega)
  have hfwd : ∀ (z₁ z₂ : ℤ → Bool),
      (∀ t ∈ Finset.Icc (-(bhsLookback P (k + 2) : ℤ)) (-1), z₁ t = z₂ t) →
      bhsNested P k z₁ → bhsNested P k z₂ := by
    intro z₁ z₂ hz ⟨s₁, s₂, hs₁, hbeg₁, he₁_neg, hs₂, hbeg₂, he₂_le⟩
    have hs₁_lt := (bhsBegEnd_bounds hbeg₁.2).1
    obtain ⟨hs₁', hbeg₁', he₁', _⟩ := (bhsInBody_congr_Icc P (k + 1)
      fun x hx ↦ hz x (mem_Icc_sub (by omega) (by omega) hx)).2 s₁ hs₁ hbeg₁ he₁_neg
    obtain ⟨hs₂', hbeg₂', he₂', _⟩ := (bhsInBody_congr_Icc P (k + 2)
      (by simpa using hz)).2 s₂ hs₂ hbeg₂ (by omega)
    exact ⟨s₁, s₂, hs₁', hbeg₁', by omega, hs₂', hbeg₂', by omega⟩
  exact ⟨⟨hfwd y₁ y₂ hy, hfwd y₂ y₁ fun t ht ↦ (hy t ht).symm⟩,
    bhsC_congr_Icc P k fun t ht ↦ hy t (mem_Icc_sub (by omega) le_rfl ht)⟩
/-- Measurability of the two-level nesting event `{y | bhsNested P k y}`. -/
theorem measurableSet_bhsNested (P k : ℕ) : MeasurableSet {y : ℤ → Bool | bhsNested P k y} :=
  measurableSet_of_depends_on_finset (Finset.Icc (-(bhsLookback P (k + 2) : ℤ)) (-1))
    fun _ _ hy ↦ (bhsNested_depends_on_neg P k hy).1

private lemma bhsTransitionFun_congr_step {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    {z₁ z₂ : ℕ → BHSAlphabet}
    (hS : S (fun m ↦ (z₁ (m + 1)).1) = S (fun m ↦ (z₂ (m + 1)).1))
    (hXi : ξ (fun m ↦ (z₁ (m + 1)).1) = ξ (fun m ↦ (z₂ (m + 1)).1))
    (hspin : spinSum (fun m ↦ (z₁ m).2) (S (fun m ↦ (z₁ (m + 1)).1)) =
      spinSum (fun m ↦ (z₂ m).2) (S (fun m ↦ (z₂ (m + 1)).1)))
    (hz0 : (z₁ 0).2 = (z₂ 0).2) : bhsTransitionFun S ξ z₁ = bhsTransitionFun S ξ z₂ := by
  rw [bhsTransitionFun_def]; dsimp only; rw [hspin, hS, hXi, hz0]
private lemma abs_sub_bhsTransitionFun_le_of_prefix {P : ℕ} (hP : 2 ≤ P) (k n : ℕ)
    (hn : bhsLookback P k < n) {z₁ z₂ : ℕ → BHSAlphabet}
    (hagree : (n : ℕ∞) ≤ agreementLength z₁ z₂) :
    |bhsTransitionFun (bhsRuleS P) (bhsRuleXi P) z₁ -
      bhsTransitionFun (bhsRuleS P) (bhsRuleXi P) z₂| ≤ bhsBias P (k + 1) := by
  have hz_eq : ∀ i < n, z₁ i = z₂ i := fun i hi ↦
    congrFun (coe_le_agreementLength_iff.mp hagree) ⟨i, hi⟩
  let yT₁ : ℕ → Bool := fun m ↦ (z₁ (m + 1)).1; let yT₂ : ℕ → Bool := fun m ↦ (z₂ (m + 1)).1
  let y₁ := bhsEmbedPast yT₁; let y₂ := bhsEmbedPast yT₂
  have hy_eq : ∀ r ≤ k, ∀ x ∈ Finset.Icc (0 - (bhsLookback P r : ℤ)) (0 - 1), y₁ x = y₂ x := by
    intro r hr x hx; rw [Finset.mem_Icc] at hx
    have := (bhsLookback_strictMono P).monotone hr; dsimp only [y₁, y₂, yT₁, yT₂]
    rw [bhsEmbedPast_neg _ (by omega), bhsEmbedPast_neg _ (by omega)]
    exact congrArg Prod.fst (hz_eq _ (by omega))
  have hin_eq : ∀ r ≤ k, bhsInBody P r y₁ 0 ↔ bhsInBody P r y₂ 0 := fun r hr ↦
    (bhsInBody_congr_Icc P r (hy_eq r hr)).1
  by_cases hle : ∃ r ≤ k, bhsInBody P r y₁ 0
  · classical
    obtain ⟨r₀, hr₀_le, hr₀_in⟩ := hle
    have hex₁ : ∃ m, bhsInBody P m y₁ 0 := ⟨r₀, hr₀_in⟩
    have hex₂ : ∃ m, bhsInBody P m y₂ 0 := ⟨r₀, (hin_eq r₀ hr₀_le).mp hr₀_in⟩
    set r := Nat.find hex₁; have hr_le : r ≤ k := (Nat.find_min' hex₁ hr₀_in).trans hr₀_le
    have hfind_eq : Nat.find hex₂ = r := by
      have hle₂ : Nat.find hex₂ ≤ r := Nat.find_min' hex₂ ((hin_eq r hr_le).mp (Nat.find_spec hex₁))
      exact le_antisymm hle₂
        (Nat.find_min' hex₁ ((hin_eq _ (hle₂.trans hr_le)).mpr (Nat.find_spec hex₂)))
    have hact₁ : bhsActiveLevel P y₁ 0 = some r := by
      rw [bhsActiveLevel_def]; exact dite_eq_left hex₁
    have hact₂ : bhsActiveLevel P y₂ 0 = some r := by
      rw [bhsActiveLevel_def, dite_eq_left hex₂, hfind_eq]
    obtain ⟨_, s, hs, hbeg, hlt⟩ := Nat.find_spec hex₁
    have hloc := (bhsInBody_congr_Icc P r (hy_eq r hr_le)).2 s hs hbeg hlt
    have hS_eq : bhsRuleS P yT₁ = bhsRuleS P yT₂ := by
      rw [bhsRuleS_def, bhsRuleS_def]; congr 1
      change bhsSiteDepSet P y₁ 0 = bhsSiteDepSet P y₂ 0
      rw [bhsSiteDepSet_def, bhsSiteDepSet_def, hact₁, hact₂]; dsimp only
      rw [hs, hloc.1]; dsimp only; exact hloc.2.2.2.symm
    have hXi_eq : bhsRuleXi P yT₁ = bhsRuleXi P yT₂ := by
      rw [bhsRuleXi_def, bhsRuleXi_def, bhsSiteBias_def, bhsSiteBias_def]
      change (match bhsActiveLevel P y₁ 0 with | none => _ | some k => _) =
        (match bhsActiveLevel P y₂ 0 with | none => _ | some k => _); rw [hact₁, hact₂]
    have hspin : spinSum (fun m ↦ (z₁ m).2) (bhsRuleS P yT₁) =
        spinSum (fun m ↦ (z₂ m).2) (bhsRuleS P yT₂) := by
      rw [← hS_eq, spinSum_def, spinSum_def]; refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [bhsRuleS_def, Finset.mem_image] at hd; obtain ⟨t, ht, rfl⟩ := hd
      rw [bhsSiteDepSet_def] at ht
      change t ∈ match bhsActiveLevel P y₁ 0 with | none => ∅ | some k => _ at ht
      rw [hact₁] at ht; dsimp only at ht; rw [hs] at ht
      have := Finset.mem_Ioc.mp (bhsOpening_subset_Ioc hbeg.2 ht)
      have := ((bhsLastMark_eq_some_iff P r y₁ 0 s).mp hs).1
      have hlook_le := (bhsLookback_strictMono P).monotone hr_le; rw [bhsLookback_def] at hlook_le
      rw [hz_eq _ (by omega)]
    rw [bhsTransitionFun_congr_step hS_eq hXi_eq hspin (congrArg Prod.snd (hz_eq 0 (by omega))),
      sub_self, abs_zero]; exact (bhsBias_pos P (k + 1)).le
  · push Not at hle
    have hdev : ∀ (z : ℕ → BHSAlphabet),
        (∀ r ≤ k, ¬ bhsInBody P r (bhsEmbedPast fun m ↦ (z (m + 1)).1) 0) →
        |bhsTransitionFun (bhsRuleS P) (bhsRuleXi P) z - 1 / 4| ≤ bhsBias P (k + 1) / 2 := by
      intro z hno; set yT := fun m ↦ (z (m + 1)).1
      have hxi_dev : |bhsRuleXi P yT - 1 / 2| ≤ bhsBias P (k + 1) := by
        classical
        rw [bhsRuleXi_def, bhsSiteBias_def]
        cases hact : bhsActiveLevel P (bhsEmbedPast yT) 0 with
        | none => simp only [sub_self, abs_zero]; exact (bhsBias_pos P (k + 1)).le
        | some r =>
          rw [bhsActiveLevel_def] at hact; split_ifs at hact with hex; injection hact with hr
          subst hr; have hr_gt : k + 1 ≤ Nat.find hex := by
            by_contra hlt; push Not at hlt; exact hno _ (by omega) (Nat.find_spec hex)
          rw [add_sub_cancel_left, abs_of_nonneg (bhsBias_pos P _).le]
          exact bhsBias_antitone hP hr_gt
      rw [bhsTransitionFun_def]; dsimp only; split_ifs
      · simp only [sub_self, abs_zero]; linarith [bhsBias_pos P (k + 1)]
      · rw [show (1 / 2 : ℝ) * bhsRuleXi P yT - 1 / 4 = (1 / 2 : ℝ) * (bhsRuleXi P yT - 1 / 2)
          by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
      · rw [show (1 / 2 : ℝ) * (1 - bhsRuleXi P yT) - 1 / 4 =
          -(1 / 2 : ℝ) * (bhsRuleXi P yT - 1 / 2) by ring, abs_mul, abs_neg,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
      · simp only [sub_self, abs_zero]; linarith [bhsBias_pos P (k + 1)]
    have h1 := hdev z₁ hle
    have h2 := hdev z₂ fun r hr h2 ↦ hle r hr ((hin_eq r hr).mpr h2)
    have htri := abs_sub (bhsTransitionFun (bhsRuleS P) (bhsRuleXi P) z₁ - 1 / 4)
      (bhsTransitionFun (bhsRuleS P) (bhsRuleXi P) z₂ - 1 / 4)
    have hsub : (bhsTransitionFun (bhsRuleS P) (bhsRuleXi P) z₁ - 1 / 4) -
        (bhsTransitionFun (bhsRuleS P) (bhsRuleXi P) z₂ - 1 / 4) =
        bhsTransitionFun (bhsRuleS P) (bhsRuleXi P) z₁ -
          bhsTransitionFun (bhsRuleS P) (bhsRuleXi P) z₂ := by ring
    rw [hsub] at htri; linarith
/-- Explicit variation bound for `bhsTransitionFun (bhsRuleS P) (bhsRuleXi P)` whenever
`bhsLookback P k < n`. -/
theorem variation_bhsTransitionFun_le {P : ℕ} (hP : 2 ≤ P) (k n : ℕ) (hn : bhsLookback P k < n) :
    variation n (bhsTransitionFun (bhsRuleS P) (bhsRuleXi P)) ≤ bhsBias P (k + 1) := by
  rw [variation_def]
  refine csSup_le ⟨0, fun _ ↦ (false, false), fun _ ↦ (false, false), by simp, by simp⟩ ?_
  rintro r ⟨z₁, z₂, hagree, rfl⟩; exact abs_sub_bhsTransitionFun_le_of_prefix hP k n hn hagree
/-- For `3 ≤ P`, the bias schedule `bhsBias P (k + 1)` vanishes as `k → ∞`. -/
theorem tendsto_bhsBias_zero {P : ℕ} (hP : 3 ≤ P) :
    Tendsto (fun k : ℕ ↦ bhsBias P (k + 1)) atTop (𝓝 0) := by
  have hexp : -(1 / 2 : ℝ) + 1 / (P : ℝ) ≤ -(1 / 6 : ℝ) := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hP : (3 : ℝ) ≤
      P)
    linarith
  set r : ℝ := (2 : ℝ) ^ (-(1 / 6 : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine squeeze_zero (fun k ↦ (bhsBias_pos P (k + 1)).le) (fun k ↦ ?_)
    (by simpa only [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
      (tendsto_add_atTop_nat 1)).const_mul (1 / 4 : ℝ))
  rw [bhsBias_succ]
  calc (1 / 4 : ℝ) * (bhsLen P (k + 1) : ℝ) ^ (-(1 / 2 : ℝ) + 1 / (P : ℝ))
      ≤ (1 / 4 : ℝ) * (bhsLen P (k + 1) : ℝ) ^ (-(1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast bhsLen_pos P (k + 1)) hexp) (by norm_num)
    _ ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ (k + 1)) ^ (-(1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast two_pow_le_bhsLen P (k + 1)) (by norm_num)) (by norm_num)
    _ = (1 / 4 : ℝ) * r ^ (k + 1) := by
        dsimp only [r]
        rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm ((k + 1 : ℕ) : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
/-- For every `3 ≤ P`, `(bhsRuleS P, bhsRuleXi P)` is a valid continuous BHS transition rule. -/
theorem isBHSRule_bhsRule {P : ℕ} (hP : 3 ≤ P) : IsBHSRule (bhsRuleS P) (bhsRuleXi P) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro yTail h0; rw [bhsRuleS_def, Finset.mem_image] at h0; obtain ⟨t, ht, ht0⟩ := h0
    have := lt_of_mem_bhsSiteDepSet P (bhsEmbedPast yTail) 0 t ht; omega
  · intro yTail; rw [bhsRuleS_def, bhsSiteDepSet_def]
    cases hact : bhsActiveLevel P (bhsEmbedPast yTail) 0 with
    | none => left; simp
    | some k =>
      dsimp only; rw [bhsActiveLevel_def] at hact; split_ifs at hact with hex
      injection hact with hk; subst hk; obtain ⟨_, s, hs, hbeg, _⟩ := Nat.find_spec hex
      right; rw [hs, Finset.card_image_of_injOn]
      · exact odd_card_bhsOpening (by omega) hbeg.2
      · intro a ha b hb hab; dsimp only at hab
        have := (Finset.mem_Ioc.mp (bhsOpening_subset_Ioc hbeg.2 ha)).2
        have := (Finset.mem_Ioc.mp (bhsOpening_subset_Ioc hbeg.2 hb)).2; omega
  · intro yTail; rw [bhsRuleXi_def, bhsSiteBias_def]
    cases bhsActiveLevel P (bhsEmbedPast yTail) 0 with
    | none => constructor <;> norm_num
    | some k =>
      have := bhsBias_pos P k; have := bhsBias_le_quarter (by omega : 2 ≤ P) k
      constructor <;> linarith
  · rw [continuous_iff_continuousAt]; intro z; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨k, hk⟩ := ((tendsto_bhsBias_zero hP).eventually (gt_mem_nhds hε)).exists
    let n := bhsLookback P k + 1
    let U : Set (ℕ → BHSAlphabet) := ⋂ i ∈ Finset.range n, (fun w ↦ w i) ⁻¹' {z i}
    have hU : IsOpen U := (Finset.finite_toSet _).isOpen_biInter fun i _ ↦
      (isOpen_discrete {z i}).preimage (continuous_apply i)
    filter_upwards [hU.mem_nhds (by simp [U])] with z' hz'
    rw [Real.dist_eq]
    have hagree : (n : ℕ∞) ≤ agreementLength z' z := by
      rw [coe_le_agreementLength_iff]; funext ⟨i, hi⟩
      simp only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
        Finset.mem_range] at hz'; exact hz' i hi
    exact lt_of_le_of_lt
      (abs_sub_bhsTransitionFun_le_of_prefix (by omega) k n (Nat.lt_succ_self _) hagree) hk
/-- For every `ε > 0`, the calibrated BHS transition rule has $\ell^{2+\varepsilon}$-summable
variations. -/
theorem summable_variation_bhsTransitionFun {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ ↦
      variation n (bhsTransitionFun (bhsRuleS (bhsParamOfEps ε))
        (bhsRuleXi (bhsParamOfEps ε))) ^ (2 + ε)) := by
  set P := bhsParamOfEps ε; have hP32 := bhsParamOfEps_ge ε
  set g := bhsTransitionFun (bhsRuleS P) (bhsRuleXi P)
  have hvar0 : ∀ n, 0 ≤ variation n g :=
    fun n ↦ variation_nonneg (isBHSRule_bhsRule (by omega : 3 ≤ P)).2.2.2 n
  set f : ℕ → ℝ := fun n ↦ variation n g ^ (2 + ε)
  have hf0 : ∀ n, 0 ≤ f n := fun n ↦ Real.rpow_nonneg (hvar0 n) _
  set a := bhsLookback P; have ha_mono := bhsLookback_strictMono P
  have hblk_le : ∀ k, ∑ n ∈ Finset.Ioc (a k) (a (k + 1)), f n ≤
      (a (k + 1) : ℝ) * (bhsBias P (k + 1)) ^ (2 + ε) := fun k ↦
    calc ∑ n ∈ Finset.Ioc (a k) (a (k + 1)), f n
        ≤ ∑ _n ∈ Finset.Ioc (a k) (a (k + 1)), (bhsBias P (k + 1)) ^ (2 + ε) :=
          Finset.sum_le_sum fun n hn ↦ Real.rpow_le_rpow (hvar0 n)
            (variation_bhsTransitionFun_le (by omega) k n (Finset.mem_Ioc.mp hn).1) (by linarith)
      _ = ((Finset.Ioc (a k) (a (k + 1))).card : ℝ) * (bhsBias P (k + 1)) ^ (2 + ε) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (a (k + 1) : ℝ) * (bhsBias P (k + 1)) ^ (2 + ε) :=
          mul_le_mul_of_nonneg_right (by rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le _ _)
            (Real.rpow_nonneg (bhsBias_pos P (k + 1)).le _)
  have htele : ∀ K, ∑ n ∈ Finset.range (a K + 1), f n = (∑ n ∈ Finset.range (a 0 + 1), f n) +
      ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ioc (a k) (a (k + 1)), f n := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ (f := fun k ↦ ∑ n ∈ Finset.Ioc (a k) (a (k + 1)), f n),
        ← add_assoc, ← ih]
      have hlt : a K < a (K + 1) := ha_mono (Nat.lt_succ_self K)
      rw [show Finset.range (a (K + 1) + 1) =
          Finset.range (a K + 1) ∪ Finset.Ioc (a K) (a (K + 1)) by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ioc] at h2; omega)]
  refine summable_of_sum_le hf0 (c := (∑ n ∈ Finset.range (a 0 + 1), f n) +
      ∑' k, (a (k + 1) : ℝ) * (bhsBias P (k + 1)) ^ (2 + ε)) fun s ↦ ?_
  set K := s.sup id
  calc ∑ n ∈ s, f n
      ≤ ∑ n ∈ Finset.range (a K + 1), f n := Finset.sum_le_sum_of_subset_of_nonneg
        (fun n hn ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hn).trans (ha_mono.id_le K))))
        fun i _ _ ↦ hf0 i
    _ = (∑ n ∈ Finset.range (a 0 + 1), f n) +
          ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ioc (a k) (a (k + 1)), f n := htele K
    _ ≤ (∑ n ∈ Finset.range (a 0 + 1), f n) +
          ∑ k ∈ Finset.range K, (a (k + 1) : ℝ) * (bhsBias P (k + 1)) ^ (2 + ε) :=
        add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ hblk_le k)
    _ ≤ (∑ n ∈ Finset.range (a 0 + 1), f n) +
          ∑' k, (a (k + 1) : ℝ) * (bhsBias P (k + 1)) ^ (2 + ε) :=
        add_le_add le_rfl ((summable_bhsLookback_mul_bias_pow hε).sum_le_tsum _ fun k _ ↦
          mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (bhsBias_pos P (k + 1)).le _))

end SymbolicDynamics.FullShift
