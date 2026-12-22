module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive Linear Recurrence Relations and Canonical Sequences

This module develops the foundational theory of **Positive Linear Recurrence Relations (PLRR)**,
their canonical 1-indexed **Positive Linear Recurrence Sequences (PLRS)**, sequence evaluation of
finite coefficient tuples, **legal PLRS decomposition lists**, positivity, weak and strict
monotonicity, linear lower growth bounds, and interval bounds.

## Main declarations

* `PaperLib.LinearRecurrence.paperCoeff`, `PaperLib.LinearRecurrence.ofPaperCoeffs`,
  `PaperLib.LinearRecurrence.IsPLRR`:
  1-indexed backward-lag coefficients on `LinearRecurrence ℕ` and the Positive Linear Recurrence
  Relation typeclass.
* `PaperLib.LinearRecurrence.evalSeq`, `PaperLib.LinearRecurrence.evalSeq_prefixCoeffs`,
  `PaperLib.LinearRecurrence.evalSeq_prefixCoeffs_append`:
  evaluation of finite digit tuples against a 1-indexed sequence and prefix-sum formulas.
* `PaperLib.LinearRecurrence.plrsSeq`, `PaperLib.LinearRecurrence.IsPLRS`,
  `PaperLib.LinearRecurrence.IsPLRS.eq_plrsSeq`:
  the canonical 1-indexed Positive Linear Recurrence Sequence and its uniqueness on `n ≥ 1`.
* `PaperLib.LinearRecurrence.IsPLRS.pos`, `PaperLib.LinearRecurrence.IsPLRS.monotoneOn`,
  `PaperLib.LinearRecurrence.IsPLRS.strictMonoOn`, `PaperLib.LinearRecurrence.IsPLRS.self_le`:
  positivity, weak monotonicity, and strict monotonicity / linear growth under
  `2 ≤ E.order ∨ 2 ≤ paperCoeff E 1`.
* `PaperLib.LinearRecurrence.IsPLRSRep`,
  `PaperLib.LinearRecurrence.IsPLRSRep.head_pos_of_ne_nil`,
  `PaperLib.LinearRecurrence.IsPLRSRep.append_zero`,
  `PaperLib.LinearRecurrence.IsPLRSRep.one_cons_replicate_zero`:
  inductive legal PLRS decomposition predicate (`nil`, `cond1`, `cond2`) and structural closures.
* `PaperLib.LinearRecurrence.IsPLRSRep.le_evalSeq`,
  `PaperLib.LinearRecurrence.IsPLRSRep.evalSeq_lt`,
  `PaperLib.LinearRecurrence.IsPLRSRep.length_eq_of_evalSeq_eq`:
  two-sided interval bounds `[H m, H (m + 1))` and equal-length consequence for equal evaluations.

## References

* Thomas C. Martinez, Steven J. Miller, Clayton Mizgerd, Chenyang Sun, *Generalizing
  Zeckendorf's Theorem to Homogeneous Linear Recurrences, I*, arXiv:2001.08455 (2020) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.LinearRecurrence

open _root_.LinearRecurrence

/-! ### Backward-lag coefficients and Positive Linear Recurrence Relations -/

/-- The 1-indexed backward-lag coefficient `c_k` of a linear recurrence `E : LinearRecurrence ℕ`,
returning `E.coeffs ⟨E.order - k, _⟩` for `1 ≤ k ≤ E.order` and `0` otherwise. -/
def paperCoeff (E : LinearRecurrence ℕ) (k : ℕ) : ℕ :=
  if h : 1 ≤ k ∧ k ≤ E.order then E.coeffs ⟨E.order - k, by omega⟩ else 0

/-- Definitional specification of `PaperLib.LinearRecurrence.paperCoeff`. -/
theorem paperCoeff_def (E : LinearRecurrence ℕ) (k : ℕ) :
    paperCoeff E k =
      if h : 1 ≤ k ∧ k ≤ E.order then E.coeffs ⟨E.order - k, by omega⟩ else 0 := by rfl

/-- At index `0`, `paperCoeff E 0 = 0`. -/
@[simp, grind =]
theorem paperCoeff_eq_zero_of_zero (E : LinearRecurrence ℕ) : paperCoeff E 0 = 0 := by
  simp [paperCoeff_def]

/-- Coefficients beyond `E.order` vanish. -/
@[simp]
theorem paperCoeff_eq_zero_of_gt {E : LinearRecurrence ℕ} {k : ℕ} (hk : E.order < k) :
    paperCoeff E k = 0 := by simp [paperCoeff_def, show ¬ (1 ≤ k ∧ k ≤ E.order) by omega]

/-- Expression of `paperCoeff E k` in terms of `E.coeffs` on `1 ≤ k ≤ E.order`. -/
theorem paperCoeff_eq_coeffs {E : LinearRecurrence ℕ} {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ E.order) :
    paperCoeff E k = E.coeffs ⟨E.order - k, by omega⟩ := by simp [paperCoeff_def, hk1, hkL]

/-- Recovery of `E.coeffs i` from `paperCoeff E`. -/
theorem coeffs_eq_paperCoeff (E : LinearRecurrence ℕ) (i : Fin E.order) :
    E.coeffs i = paperCoeff E (E.order - i.val) := by
  have hi : i.val < E.order := i.isLt
  rw [paperCoeff_eq_coeffs (by omega) (by omega)]
  refine congrArg E.coeffs (Fin.ext ?_); dsimp; omega

/-- Construct a `LinearRecurrence ℕ` of order `L` from 1-indexed backward-lag coefficients
`c : ℕ → ℕ`. -/
def ofPaperCoeffs (L : ℕ) (c : ℕ → ℕ) : LinearRecurrence ℕ := ⟨L, fun i ↦ c (L - i.val)⟩

/-- Definitional equation for `PaperLib.LinearRecurrence.ofPaperCoeffs`. -/
theorem ofPaperCoeffs_def (L : ℕ) (c : ℕ → ℕ) :
    ofPaperCoeffs L c = ⟨L, fun i ↦ c (L - i.val)⟩ := by rfl

/-- The order of `ofPaperCoeffs L c` is `L`. -/
@[simp, grind =]
theorem ofPaperCoeffs_order (L : ℕ) (c : ℕ → ℕ) : (ofPaperCoeffs L c).order = L := by rfl

/-- Extracting the `k`-th backward-lag coefficient from `ofPaperCoeffs L c`. -/
@[simp, grind =]
theorem paperCoeff_ofPaperCoeffs (L : ℕ) (c : ℕ → ℕ) (k : ℕ) :
    paperCoeff (ofPaperCoeffs L c) k = if 1 ≤ k ∧ k ≤ L then c k else 0 := by
  by_cases h : 1 ≤ k ∧ k ≤ L
  · simp [paperCoeff_def, ofPaperCoeffs, h, show L - (L - k) = k by omega]
  · simp [paperCoeff_def, ofPaperCoeffs, h]

/-- Extracting `paperCoeff (ofPaperCoeffs L c) k` on `1 ≤ k ≤ L`. -/
theorem paperCoeff_ofPaperCoeffs_of_mem {L k : ℕ} (c : ℕ → ℕ) (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    paperCoeff (ofPaperCoeffs L c) k = c k := by simp [hk1, hkL]

/-- A `LinearRecurrence ℕ` is a **Positive Linear Recurrence Relation (PLRR)** if its order is
positive and both its leading coefficient `c_1` and last coefficient `c_L` are positive. -/
class IsPLRR (E : LinearRecurrence ℕ) : Prop where
  /-- The order `L` of the recurrence is positive. -/
  order_pos : 0 < E.order
  /-- The leading coefficient `c_1` is positive. -/
  lead_pos : 0 < paperCoeff E 1
  /-- The last coefficient `c_L` is positive. -/
  last_pos : 0 < paperCoeff E E.order

/-- Characterization of `IsPLRR E`. -/
theorem isPLRR_iff (E : LinearRecurrence ℕ) :
    IsPLRR E ↔ 0 < E.order ∧ 0 < paperCoeff E 1 ∧ 0 < paperCoeff E E.order :=
  ⟨fun h ↦ ⟨h.order_pos, h.lead_pos, h.last_pos⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Constructor criterion for `IsPLRR (ofPaperCoeffs L c)`. -/
theorem isPLRR_ofPaperCoeffs {L : ℕ} {c : ℕ → ℕ} (hL : 0 < L) (hc1 : 0 < c 1)
    (hcL : 0 < c L) : IsPLRR (ofPaperCoeffs L c) := by
  refine ⟨by simp [hL], ?_, ?_⟩
  · simpa [show 1 ≤ L by omega] using hc1
  · simpa [show 1 ≤ L by omega] using hcL

private theorem sum_coeffs_eq_sum_paperCoeff (E : LinearRecurrence ℕ) (f : ℕ → ℕ) :
    ∑ i : Fin E.order, E.coeffs i * f (i.val + 1) =
      ∑ k ∈ Finset.Icc 1 E.order, paperCoeff E k * f (E.order + 1 - k) := by
  have h : (∑ k ∈ Finset.Icc 1 E.order, paperCoeff E k * f (E.order + 1 - k)) =
      ∑ i : Fin E.order, E.coeffs i * f (i.val + 1) := by
    refine Finset.sum_bij (fun k hk ↦ ⟨E.order - k, by rw [Finset.mem_Icc] at hk; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_Icc] at hk₁ hk₂
      have hv := congrArg Fin.val h; dsimp at hv; omega
    · intro i _
      have hi := i.isLt
      exact ⟨E.order - i.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; dsimp; omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [paperCoeff_eq_coeffs hk.1 hk.2]; congr 2; dsimp; omega
  exact h.symm

/-- Equivalence between `E.IsSolution (fun n ↦ H (n + 1))` and the 1-indexed backward-lag
recurrence expressed using `paperCoeff E`. -/
theorem isSolution_iff_sum_paperCoeff (E : LinearRecurrence ℕ) (H : ℕ → ℕ) :
    E.IsSolution (fun n ↦ H (n + 1)) ↔
      ∀ n, H (n + E.order + 1) =
        ∑ k ∈ Finset.Icc 1 E.order, paperCoeff E k * H (n + E.order + 1 - k) := by
  rw [IsSolution]
  refine forall_congr' fun n ↦ ?_
  have hsum := sum_coeffs_eq_sum_paperCoeff E (fun m ↦ H (n + m))
  have hsum' : ∑ i : Fin E.order, E.coeffs i * H (n + i.val + 1) =
      ∑ k ∈ Finset.Icc 1 E.order, paperCoeff E k * H (n + E.order + 1 - k) := by
    calc
      ∑ i : Fin E.order, E.coeffs i * H (n + i.val + 1)
        = ∑ i : Fin E.order, E.coeffs i * H (n + (i.val + 1)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_assoc]
      _ = ∑ k ∈ Finset.Icc 1 E.order, paperCoeff E k * H (n + (E.order + 1 - k)) := hsum
      _ = ∑ k ∈ Finset.Icc 1 E.order, paperCoeff E k * H (n + E.order + 1 - k) :=
          Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_Icc] at hk; congr 2; omega
  simpa only [Nat.add_assoc] using Iff.intro (fun h ↦ h.trans hsum') (fun h ↦ h.trans hsum'.symm)

/-! ### Sequence evaluation of digit lists -/

/-- Evaluates a finite coefficient list `[a₁, ..., aₘ]` against a 1-indexed sequence `seq`,
computing `∑ i, a_i * seq (m + 1 - i)`. -/
def evalSeq (seq : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x * seq (xs.length + 1) + evalSeq seq xs

/-- Empty list evaluates to `0`. -/
@[simp, grind =]
theorem evalSeq_nil (seq : ℕ → ℕ) : evalSeq seq [] = 0 := by rfl

/-- Cons evaluation step for `evalSeq`. -/
@[simp, grind =]
theorem evalSeq_cons (seq : ℕ → ℕ) (x : ℕ) (xs : List ℕ) :
    evalSeq seq (x :: xs) = x * seq (xs.length + 1) + evalSeq seq xs := by rfl

/-- A list of zeros evaluates to `0`. -/
@[simp, grind =]
theorem evalSeq_replicate_zero (seq : ℕ → ℕ) (k : ℕ) :
    evalSeq seq (List.replicate k 0) = 0 := by
  induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]

/-- Prepending zeros does not change `evalSeq`. -/
@[simp, grind =]
theorem evalSeq_replicate_zero_append (seq : ℕ → ℕ) (k : ℕ) (a : List ℕ) :
    evalSeq seq (List.replicate k 0 ++ a) = evalSeq seq a := by
  induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]

/-- Evaluating `[1] ++ replicate k 0` picks out `seq (k + 1)`. -/
@[grind =]
theorem evalSeq_one_cons_replicate_zero (seq : ℕ → ℕ) (k : ℕ) :
    evalSeq seq (1 :: List.replicate k 0) = seq (k + 1) := by simp

/-- Concatenation formula for `evalSeq`. -/
@[grind =]
theorem evalSeq_append (seq : ℕ → ℕ) (a b : List ℕ) :
    evalSeq seq (a ++ b) = evalSeq (fun n ↦ seq (n + b.length)) a + evalSeq seq b := by
  induction a with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, evalSeq_cons, List.length_append, ih]; ring_nf

/-- Indexed `Fin` sum formula for `evalSeq`. -/
theorem evalSeq_eq_sum_fin (seq : ℕ → ℕ) (a : List ℕ) :
    evalSeq seq a = ∑ i : Fin a.length, a[i] * seq (a.length - i.val) := by
  induction a with | nil => simp | cons x xs ih => simp [evalSeq_cons, ih, Fin.sum_univ_succ]

/-- Congruence for `evalSeq` when two sequences agree on all indices `≥ 1`. -/
theorem evalSeq_congr_pos {f g : ℕ → ℕ} (h : ∀ k, 1 ≤ k → f k = g k) (a : List ℕ) :
    evalSeq f a = evalSeq g a := by
  induction a with
  | nil => simp
  | cons x xs ih => simp only [evalSeq_cons, ih, h (xs.length + 1) (Nat.succ_pos _)]

/-- Evaluating the prefix coefficient list `[c₁, ..., cₚ]` against `q` yields the backward-lag
sum `∑ k ∈ Finset.Icc 1 p, paperCoeff E k * q (p + 1 - k)`. -/
theorem evalSeq_prefixCoeffs (E : LinearRecurrence ℕ) (q : ℕ → ℕ) (p : ℕ) :
    evalSeq q ((List.range p).map fun i ↦ paperCoeff E (i + 1)) =
      ∑ k ∈ Finset.Icc 1 p, paperCoeff E k * q (p + 1 - k) := by
  induction p generalizing q with
  | zero => simp
  | succ p ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, evalSeq_append, ih,
      Finset.sum_Icc_succ_top (Nat.succ_pos p)]
    simp only [List.length_singleton, evalSeq_cons, List.length_nil, Nat.zero_add, evalSeq_nil,
      add_zero]
    rw [show p + 1 + 1 - (p + 1) = 1 by omega]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk; congr 2; omega

/-- Evaluating a prefix coefficient list `[c₁, ..., cₚ]` concatenated with a suffix `v` splits
into the shifted prefix recurrence sum plus `evalSeq H v`. -/
theorem evalSeq_prefixCoeffs_append (E : LinearRecurrence ℕ) (H : ℕ → ℕ) (p : ℕ) (v : List ℕ) :
    evalSeq H ((List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++ v) =
      (∑ k ∈ Finset.Icc 1 p, paperCoeff E k * H (p + v.length + 1 - k)) + evalSeq H v := by
  rw [evalSeq_append, evalSeq_prefixCoeffs]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; congr 2; omega

/-! ### Canonical PLRS sequence and characterization -/

/-- The canonical 1-indexed Positive Linear Recurrence Sequence attached to `E`, returning `0` at
`0`, `1` at `1`, `(∑ i ∈ Finset.Ico 1 n, paperCoeff E i * plrsSeq E (n - i)) + 1` for
`2 ≤ n ≤ E.order`, and `∑ i ∈ Finset.Icc 1 E.order, paperCoeff E i * plrsSeq E (n - i)` for
`E.order < n`. -/
def plrsSeq (E : LinearRecurrence ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if n + 2 ≤ E.order then
      (∑ i ∈ (Finset.Ico 1 (n + 2)).attach,
        paperCoeff E i.val * plrsSeq E (n + 2 - i.val)) + 1
    else
      ∑ i ∈ (Finset.Icc 1 E.order).attach,
        paperCoeff E i.val * plrsSeq E (n + 2 - i.val)
decreasing_by
  · have := (Finset.mem_Ico.mp i.property).1; omega
  · have := (Finset.mem_Icc.mp i.property).1; omega

/-- `plrsSeq E 0 = 0`. -/
@[simp, grind =]
theorem plrsSeq_zero (E : LinearRecurrence ℕ) : plrsSeq E 0 = 0 := by simp [plrsSeq]

/-- `plrsSeq E 1 = 1`. -/
@[simp, grind =]
theorem plrsSeq_one (E : LinearRecurrence ℕ) : plrsSeq E 1 = 1 := by simp [plrsSeq]

/-- Initial-range recurrence for `plrsSeq` when `2 ≤ n ≤ E.order`. -/
theorem plrsSeq_of_two_le_of_le (E : LinearRecurrence ℕ) {n : ℕ} (hn2 : 2 ≤ n)
    (hnL : n ≤ E.order) :
    plrsSeq E n = (∑ i ∈ Finset.Ico 1 n, paperCoeff E i * plrsSeq E (n - i)) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
  rw [plrsSeq]; simp only [hnL, ↓reduceIte]; congr 1
  exact Finset.sum_attach (Finset.Ico 1 (m + 2)) (fun i ↦ paperCoeff E i * plrsSeq E (m + 2 - i))

/-- Main recurrence for `plrsSeq` when `2 ≤ n` and `E.order < n`. -/
theorem plrsSeq_of_order_lt (E : LinearRecurrence ℕ) {n : ℕ} (hn2 : 2 ≤ n)
    (hnL : E.order < n) :
    plrsSeq E n = ∑ i ∈ Finset.Icc 1 E.order, paperCoeff E i * plrsSeq E (n - i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
  rw [plrsSeq]; simp only [not_le.mpr hnL, ↓reduceIte]
  exact Finset.sum_attach (Finset.Icc 1 E.order) (fun i ↦ paperCoeff E i * plrsSeq E (m + 2 - i))

/-- Predicate asserting that a 1-indexed sequence `H : ℕ → ℕ` is a Positive Linear Recurrence
Sequence for `E`: `H 1 = 1`, `H` satisfies the `+1` initial condition on `1 ≤ n < E.order`, and
`fun n ↦ H (n + 1)` solves `E`. -/
class IsPLRS (E : LinearRecurrence ℕ) (H : ℕ → ℕ) : Prop where
  /-- Initial normalization `H 1 = 1`. -/
  one_eq : H 1 = 1
  /-- Initial-range recurrence with `+1` offset on `1 ≤ n < E.order`. -/
  init_rec : ∀ n, 1 ≤ n → n < E.order →
    H (n + 1) = (∑ i ∈ Finset.Icc 1 n, paperCoeff E i * H (n + 1 - i)) + 1
  /-- Shifted sequence solves `E`. -/
  isSolution : E.IsSolution (fun n ↦ H (n + 1))

/-- Characterization of `IsPLRS E H`. -/
theorem isPLRS_iff (E : LinearRecurrence ℕ) (H : ℕ → ℕ) :
    IsPLRS E H ↔ H 1 = 1 ∧
      (∀ n, 1 ≤ n → n < E.order →
        H (n + 1) = (∑ i ∈ Finset.Icc 1 n, paperCoeff E i * H (n + 1 - i)) + 1) ∧
      E.IsSolution (fun n ↦ H (n + 1)) :=
  ⟨fun h ↦ ⟨h.one_eq, h.init_rec, h.isSolution⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Any sequence satisfying `IsPLRS E H` forces `0 < E.order`. -/
theorem IsPLRS.order_pos {E : LinearRecurrence ℕ} {H : ℕ → ℕ} (hH : IsPLRS E H) :
    0 < E.order := by
  by_contra h0
  have hord : E.order = 0 := by omega
  have hsol := hH.isSolution 0
  simp only [hord, Nat.zero_add] at hsol
  rw [Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (hord ▸ i)] at hsol
  have h1 := hH.one_eq; omega

/-- For any `E` with `0 < E.order`, `plrsSeq E` satisfies `IsPLRS E (plrsSeq E)`. -/
theorem plrsSeq_isPLRS {E : LinearRecurrence ℕ} (hord : 0 < E.order) :
    IsPLRS E (plrsSeq E) := by
  refine ⟨plrsSeq_one E, ?_, (isSolution_iff_sum_paperCoeff E _).mpr fun n ↦
    plrsSeq_of_order_lt E (by omega) (by omega)⟩
  intro n hn1 hnL
  rw [plrsSeq_of_two_le_of_le E (by omega) (by omega)]
  have hico : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hico]

/-- Canonical `IsPLRS` instance for `plrsSeq E` whenever `IsPLRR E`. -/
instance instIsPLRS_plrsSeq (E : LinearRecurrence ℕ) [IsPLRR E] : IsPLRS E (plrsSeq E) :=
  plrsSeq_isPLRS IsPLRR.order_pos

/-- Uniqueness of the 1-indexed PLRS: any `H` satisfying `IsPLRS E H` agrees with `plrsSeq E` on
all `n ≥ 1`. -/
theorem IsPLRS.eq_plrsSeq {E : LinearRecurrence ℕ} {H : ℕ → ℕ} (hH : IsPLRS E H) :
    ∀ n, 1 ≤ n → H n = plrsSeq E n := by
  have hord : 0 < E.order := hH.order_pos
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n = 1 ∨ (2 ≤ n ∧ n ≤ E.order) ∨ E.order < n) with rfl | ⟨hn2, hnL⟩ | hnL
    · simp [hH.one_eq]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn2
      subst hm
      rw [hH.init_rec (m + 1) (by omega) (by omega), plrsSeq_of_two_le_of_le E (by omega) hnL]
      have hico : Finset.Ico 1 (m + 2) = Finset.Icc 1 (m + 1) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hico]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi; rw [ih (m + 2 - i) (by omega) (by omega)]
    · obtain ⟨m, hmeq⟩ := Nat.exists_eq_add_of_le' (by omega : E.order + 1 ≤ n)
      have hsol := (isSolution_iff_sum_paperCoeff E H).mp hH.isSolution m
      rw [show m + E.order + 1 = n by omega] at hsol
      rw [hsol, plrsSeq_of_order_lt E (by omega) hnL]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi; rw [ih (n - i) (by omega) (by omega)]

/-- Any two sequences satisfying `IsPLRS E` agree on all `n ≥ 1`. -/
theorem IsPLRS.eq_on {E : LinearRecurrence ℕ} {H₁ H₂ : ℕ → ℕ} (h1 : IsPLRS E H₁)
    (h2 : IsPLRS E H₂) {n : ℕ} (hn : 1 ≤ n) : H₁ n = H₂ n := by
  rw [h1.eq_plrsSeq n hn, h2.eq_plrsSeq n hn]

/-! ### Positivity, monotonicity, and linear growth -/

/-- Positivity of a PLRS: `0 < H n` for every `n ≥ 1`. -/
theorem IsPLRS.pos {E : LinearRecurrence ℕ} {H : ℕ → ℕ} (hH : IsPLRS E H) [IsPLRR E] :
    ∀ n, 1 ≤ n → 0 < H n := by
  have hord : 0 < E.order := IsPLRR.order_pos; have hc1 : 0 < paperCoeff E 1 := IsPLRR.lead_pos
  intro n hn; induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n = 1 ∨ (2 ≤ n ∧ n ≤ E.order) ∨ E.order < n) with rfl | ⟨hn2, hnL⟩ | hnL
    · rw [hH.one_eq]; exact Nat.zero_lt_one
    · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hm, hH.init_rec m (by omega) (by omega)]; exact Nat.succ_pos _
    · have hsol := (isSolution_iff_sum_paperCoeff E H).mp hH.isSolution (n - E.order - 1)
      rw [show n - E.order - 1 + E.order + 1 = n by omega] at hsol; rw [hsol]
      have hle := Finset.single_le_sum (f := fun k ↦ paperCoeff E k * H (n - k))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hord⟩)
      exact lt_of_lt_of_le (Nat.mul_pos hc1 (ih (n - 1) (by omega) (by omega))) hle

/-- Every term `H n` (`1 ≤ n`) is at least `1`. -/
theorem IsPLRS.one_le {E : LinearRecurrence ℕ} {H : ℕ → ℕ} (hH : IsPLRS E H) [IsPLRR E]
    {n : ℕ} (hn : 1 ≤ n) : 1 ≤ H n :=
  hH.pos n hn

/-- One-step strict monotonicity `H n < H (n + 1)` under the non-degeneracy hypothesis
`2 ≤ E.order ∨ 2 ≤ paperCoeff E 1`. -/
theorem IsPLRS.lt_succ {E : LinearRecurrence ℕ} {H : ℕ → ℕ} (hH : IsPLRS E H) [IsPLRR E]
    (hdeg : 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) : ∀ n, 1 ≤ n → H n < H (n + 1) := by
  have hord : 0 < E.order := IsPLRR.order_pos
  have hc1 : 1 ≤ paperCoeff E 1 := IsPLRR.lead_pos
  have hcL : 1 ≤ paperCoeff E E.order := IsPLRR.last_pos
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases lt_trichotomy n E.order with hnL | rfl | hnL
    · rw [hH.init_rec n hn hnL]
      have hsingle : paperCoeff E 1 * H n ≤
          ∑ i ∈ Finset.Icc 1 n, paperCoeff E i * H (n + 1 - i) := by
        simpa using Finset.single_le_sum (f := fun i ↦ paperCoeff E i * H (n + 1 - i))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
      have hmul : H n ≤ paperCoeff E 1 * H n := Nat.le_mul_of_pos_left _ hc1
      omega
    · have hsol := (isSolution_iff_sum_paperCoeff E H).mp hH.isSolution 0
      simp only [Nat.zero_add] at hsol
      rw [hsol]
      rcases hdeg with hL2 | hc2
      · have hsub : {1, E.order} ⊆ Finset.Icc 1 E.order := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hle := Finset.sum_le_sum_of_subset
          (f := fun k ↦ paperCoeff E k * H (E.order + 1 - k)) hsub
        rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ E.order), Nat.add_sub_cancel,
          Nat.add_sub_cancel_left] at hle
        have hmul1 : H E.order ≤ paperCoeff E 1 * H E.order := Nat.le_mul_of_pos_left _ hc1
        have hmulL : 1 ≤ paperCoeff E E.order * H 1 := by rw [hH.one_eq, mul_one]; exact hcL
        omega
      · have hsingle : paperCoeff E 1 * H E.order ≤
            ∑ k ∈ Finset.Icc 1 E.order, paperCoeff E k * H (E.order + 1 - k) := by
          simpa using Finset.single_le_sum
            (f := fun k ↦ paperCoeff E k * H (E.order + 1 - k)) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_Icc.mpr ⟨le_rfl, hord⟩)
        have hpos : 0 < H E.order := hH.pos E.order hord
        have hmul : H E.order < paperCoeff E 1 * H E.order := by nlinarith
        omega
    · have hsol1 := (isSolution_iff_sum_paperCoeff E H).mp hH.isSolution (n - E.order - 1)
      have hsol2 := (isSolution_iff_sum_paperCoeff E H).mp hH.isSolution (n - E.order)
      rw [show n - E.order - 1 + E.order + 1 = n by omega] at hsol1
      rw [show n - E.order + E.order + 1 = n + 1 by omega] at hsol2
      rw [hsol1, hsol2]
      refine Finset.sum_lt_sum ?_ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hord⟩, ?_⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine Nat.mul_le_mul_left _ ?_
        rw [← show n - k + 1 = n + 1 - k by omega]
        exact (ih (n - k) (by omega) (by omega)).le
      · have hlt1 : H (n - 1) < H n := by
          rw [← show n - 1 + 1 = n by omega]
          exact ih (n - 1) (by omega) (by omega)
        exact Nat.mul_lt_mul_of_pos_left hlt1 hc1

/-- One-step monotonicity `H n ≤ H (n + 1)` for any PLRR (`1 ≤ n`). -/
theorem IsPLRS.le_succ {E : LinearRecurrence ℕ} {H : ℕ → ℕ} (hH : IsPLRS E H) [IsPLRR E] :
    ∀ n, 1 ≤ n → H n ≤ H (n + 1) := by
  have hord : 0 < E.order := IsPLRR.order_pos
  have hc1 : 0 < paperCoeff E 1 := IsPLRR.lead_pos
  by_cases hdeg : 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1
  · exact fun n hn ↦ (hH.lt_succ hdeg n hn).le
  · have hL1 : E.order = 1 := by omega
    have hc1_eq : paperCoeff E 1 = 1 := by omega
    have hconst : ∀ n, 1 ≤ n → H n = 1 := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      induction m with
      | zero => simp [hH.one_eq]
      | succ m ih =>
        have hsol := (isSolution_iff_sum_paperCoeff E H).mp hH.isSolution m
        simp only [hL1, Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel,
          hc1_eq, one_mul] at hsol
        rw [show m + 1 + 1 = m + 1 + 1 from rfl, hsol, ih (by omega)]
    intro n hn
    rw [hconst n hn, hconst (n + 1) (by omega)]

/-- Weak monotonicity of a PLRS on `Set.Ici 1` (valid for all PLRRs, including `L = 1, c₁ = 1`). -/
theorem IsPLRS.monotoneOn {E : LinearRecurrence ℕ} {H : ℕ → ℕ} (hH : IsPLRS E H) [IsPLRR E] :
    MonotoneOn H (Set.Ici 1) := by
  intro a ha b hb hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hak : 1 ≤ a + k := by simp only [Set.mem_Ici] at ha; omega
    exact le_trans (ih (by simp [hak]) (by omega)) (hH.le_succ (a + k) hak)

/-- Strict monotonicity of a PLRS on `Set.Ici 1` whenever `2 ≤ E.order ∨ 2 ≤ paperCoeff E 1`. -/
theorem IsPLRS.strictMonoOn {E : LinearRecurrence ℕ} {H : ℕ → ℕ} (hH : IsPLRS E H) [IsPLRR E]
    (hdeg : 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) : StrictMonoOn H (Set.Ici 1) := by
  intro a ha b hb hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction k with
  | zero =>
    simp only [Set.mem_Ici] at ha
    simpa [Nat.add_assoc] using hH.lt_succ hdeg a ha
  | succ k ih =>
    have hak : 1 ≤ a + k + 1 := by simp only [Set.mem_Ici] at ha; omega
    have h1 : H a < H (a + k + 1) := ih (by simp [hak]) (by omega)
    have h2 : H (a + k + 1) < H (a + k + 1 + 1) := hH.lt_succ hdeg (a + k + 1) hak
    simpa [Nat.add_assoc] using lt_trans h1 h2

/-- Linear lower bound `n ≤ H n` for all `n ≥ 1` whenever `2 ≤ E.order ∨ 2 ≤ paperCoeff E 1`. -/
theorem IsPLRS.self_le {E : LinearRecurrence ℕ} {H : ℕ → ℕ} (hH : IsPLRS E H) [IsPLRR E]
    (hdeg : 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) : ∀ n, 1 ≤ n → n ≤ H n := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp [hH.one_eq]
  | succ m ih =>
    have hlt := hH.lt_succ hdeg (m + 1) (by omega)
    have ihm := ih (by omega)
    omega

/-! ### Legal PLRS decompositions and interval bounds -/

/-- Inductive predicate defining **legal PLRS decomposition lists** for `E : LinearRecurrence ℕ`.
A list `a : List ℕ` is legal if either `a = []` (`nil`), or `a` is a nonempty proper prefix
`(c₁, ..., cₘ)` with `1 ≤ m < E.order` (`cond1`), or `a` agrees with `(c₁, ..., cₚ)` for some
`p < E.order`, has `b < c_{p+1}` at position `p` (with `0 < b` when `p = 0`), followed by `l`
zeros and a shorter legal suffix `t` (`cond2`). -/
inductive IsPLRSRep (E : LinearRecurrence ℕ) : List ℕ → Prop where
  /-- Empty decomposition representing `0`. -/
  | nil : IsPLRSRep E []
  /-- Condition 1: proper maximal prefix `[c₁, ..., cₘ]` with `1 ≤ m < E.order` and `0 < c₁`. -/
  | cond1 {m : ℕ} (hm1 : 1 ≤ m) (hmL : m < E.order) (hc1 : 0 < paperCoeff E 1) :
      IsPLRSRep E ((List.range m).map fun i ↦ paperCoeff E (i + 1))
  /-- Condition 2: prefix `[c₁, ..., cₚ] ++ b :: replicate l 0 ++ t` with `p < E.order`,
  `b < c_{p+1}`, positive leading entry, and legal tail `t`. -/
  | cond2 {p b l : ℕ} {t : List ℕ} (hp : p < E.order) (hb : b < paperCoeff E (p + 1))
      (hpos : if p = 0 then 0 < b else 0 < paperCoeff E 1) (ht : IsPLRSRep E t) :
      IsPLRSRep E
        ((List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++ b :: List.replicate l 0 ++ t)

/-- The empty list is always a legal PLRS decomposition. -/
@[simp]
theorem isPLRSRep_nil (E : LinearRecurrence ℕ) : IsPLRSRep E [] :=
  IsPLRSRep.nil

/-- Every nonempty legal PLRS decomposition has strictly positive head entry `0 < a[0]`. -/
theorem IsPLRSRep.head_pos_of_ne_nil {E : LinearRecurrence ℕ} {a : List ℕ}
    (ha : IsPLRSRep E a) (hne : a ≠ []) : 0 < a[0]'(List.length_pos_of_ne_nil hne) := by
  cases ha with
  | nil => exact (hne rfl).elim
  | cond1 hm1 _ hc1 =>
    rename_i m; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    simpa [List.range_succ_eq_map] using hc1
  | cond2 hp hb hpos ht =>
    rename_i p b l t; cases p with
    | zero => simp only [↓reduceIte] at hpos; simpa using hpos
    | succ q =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hpos
      have hget : ((List.range (q + 1)).map (fun i ↦ paperCoeff E (i + 1)) ++
          b :: List.replicate l 0 ++ t)[0]'(by simp) = paperCoeff E 1 := by
        rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp),
          List.getElem_map, List.getElem_range]
      simpa [hget] using hpos

/-- No legal PLRS decomposition can start with `0`. -/
@[simp]
theorem not_isPLRSRep_zero_cons (E : LinearRecurrence ℕ) (a : List ℕ) :
    ¬ IsPLRSRep E (0 :: a) := by
  intro h; have hpos := h.head_pos_of_ne_nil (List.cons_ne_nil 0 a); simp at hpos

/-- Condition 1 constructor under `[IsPLRR E]`. -/
theorem IsPLRSRep.cond1_of_isPLRR {E : LinearRecurrence ℕ} [IsPLRR E] {m : ℕ}
    (hm1 : 1 ≤ m) (hmL : m < E.order) :
    IsPLRSRep E ((List.range m).map fun i ↦ paperCoeff E (i + 1)) :=
  IsPLRSRep.cond1 hm1 hmL IsPLRR.lead_pos

/-- Condition 2 constructor under `[IsPLRR E]`. -/
theorem IsPLRSRep.cond2_of_isPLRR {E : LinearRecurrence ℕ} [IsPLRR E] {p b l : ℕ}
    {t : List ℕ} (hp : p < E.order) (hb : b < paperCoeff E (p + 1))
    (hb_pos : p = 0 → 0 < b) (ht : IsPLRSRep E t) :
    IsPLRSRep E
      ((List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++ b :: List.replicate l 0 ++ t) := by
  refine IsPLRSRep.cond2 hp hb ?_ ht
  split_ifs with hp0
  · exact hb_pos hp0
  · exact IsPLRR.lead_pos

/-- Appending a trailing zero to a nonempty legal list preserves legality under `IsPLRR E`. -/
theorem IsPLRSRep.append_zero {E : LinearRecurrence ℕ} [IsPLRR E] {a : List ℕ}
    (ha : IsPLRSRep E a) (hne : a ≠ []) : IsPLRSRep E (a ++ [0]) := by
  induction ha with
  | nil => exact (hne rfl).elim
  | cond1 hm1 hmL hc1 =>
    rename_i m
    have hcL : 0 < paperCoeff E E.order := IsPLRR.last_pos
    by_cases hzero : paperCoeff E (m + 1) = 0
    · have hm1L : m + 1 < E.order := by
        by_contra hge
        have heq : m + 1 = E.order := by omega
        rw [heq] at hzero; omega
      rw [show (List.range m).map (fun i ↦ paperCoeff E (i + 1)) ++ [0] =
          (List.range (m + 1)).map (fun i ↦ paperCoeff E (i + 1)) by
        rw [List.range_succ, List.map_append, List.map_singleton, hzero]]
      exact IsPLRSRep.cond1 (by omega) hm1L hc1
    · simpa using IsPLRSRep.cond2_of_isPLRR (l := 0) hmL (Nat.pos_of_ne_zero hzero)
        (fun hp0 ↦ by omega) IsPLRSRep.nil
  | cond2 hp hb hpos ht ih =>
    rename_i p b l t
    by_cases ht_nil : t = []
    · subst ht_nil
      have hrep_zero : List.replicate l 0 ++ [0] = List.replicate (l + 1) 0 := by
        induction l with | zero => simp | succ l ihl => simp [List.replicate_succ, ihl]
      have hrep : (List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++
          b :: List.replicate l 0 ++ [] ++ [0] =
          (List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++
            b :: List.replicate (l + 1) 0 ++ [] := by
        simp only [List.append_nil, List.append_assoc, List.cons_append, hrep_zero]
      rw [hrep]; exact IsPLRSRep.cond2 hp hb hpos IsPLRSRep.nil
    · simpa [List.append_assoc] using IsPLRSRep.cond2 hp hb hpos (ih ht_nil)

/-- Under `2 ≤ E.order ∨ 2 ≤ paperCoeff E 1`, the canonical unit-basis list
`1 :: List.replicate k 0` representing `H (k + 1)` is a legal decomposition. -/
theorem IsPLRSRep.one_cons_replicate_zero {E : LinearRecurrence ℕ} [IsPLRR E]
    (hdeg : 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) (k : ℕ) :
    IsPLRSRep E (1 :: List.replicate k 0) := by
  have hc1_pos : 0 < paperCoeff E 1 := IsPLRR.lead_pos
  have hcL_pos : 0 < paperCoeff E E.order := IsPLRR.last_pos
  by_cases hc1_ge2 : 2 ≤ paperCoeff E 1
  · simpa using IsPLRSRep.cond2_of_isPLRR (E := E) IsPLRR.order_pos (b := 1) (l := k)
      (t := []) hc1_ge2 (fun _ ↦ Nat.zero_lt_one) IsPLRSRep.nil
  · have hc1_eq1 : paperCoeff E 1 = 1 := by omega
    have hL2 : 2 ≤ E.order := by omega
    have hex : ∃ r, (2 ≤ r ∧ r ≤ E.order) ∧ 0 < paperCoeff E r :=
      ⟨E.order, ⟨hL2, le_rfl⟩, hcL_pos⟩
    let r := Nat.find hex
    have hr_spec : (2 ≤ r ∧ r ≤ E.order) ∧ 0 < paperCoeff E r := Nat.find_spec hex
    have hr_min : ∀ j < r, 2 ≤ j → paperCoeff E j = 0 := by
      intro j hjr hj2; by_contra hne
      exact Nat.find_min hex hjr ⟨⟨hj2, by omega⟩, Nat.pos_of_ne_zero hne⟩
    have hpref_eq : ∀ m, 1 ≤ m → m < r →
        (List.range m).map (fun i ↦ paperCoeff E (i + 1)) = 1 :: List.replicate (m - 1) 0 := by
      intro m hm1 hmr
      cases m with
      | zero => omega
      | succ m' =>
        rw [Nat.add_sub_cancel]
        refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
        simp only [List.getElem_map, List.getElem_range]
        cases i with
        | zero => simp [hc1_eq1]
        | succ j =>
          simp only [List.length_map, List.length_range] at hi1
          simp only [List.getElem_cons_succ, List.getElem_replicate]
          exact hr_min (j + 2) (by omega) (by omega)
    rcases lt_or_ge (k + 1) r with hk_lt | hk_ge
    · have hpref_k := hpref_eq (k + 1) (Nat.succ_pos k) hk_lt
      simp only [Nat.add_sub_cancel] at hpref_k
      rw [← hpref_k]; exact IsPLRSRep.cond1_of_isPLRR (Nat.succ_pos k) (by omega)
    · have hcond := IsPLRSRep.cond2_of_isPLRR (E := E) (p := r - 1) (b := 0) (l := k + 1 - r)
        (t := []) (by omega) (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using hr_spec.2)
        (fun hp0 ↦ by omega) IsPLRSRep.nil
      have hpref_r := hpref_eq (r - 1) (by omega) (by omega)
      rw [show r - 1 - 1 = r - 2 by omega] at hpref_r; rw [hpref_r] at hcond
      have hlist : 1 :: List.replicate (r - 2) 0 ++ 0 :: List.replicate (k + 1 - r) 0 ++ [] =
          1 :: List.replicate k 0 := by
        simp only [List.append_nil, List.cons_append, List.cons.injEq, true_and]
        have h1 : List.replicate (r - 2) 0 ++ 0 :: List.replicate (k + 1 - r) 0 =
            List.replicate (r - 2) 0 ++ (List.replicate 1 0 ++ List.replicate (k + 1 - r) 0) := by
          simp
        rw [h1, ← List.replicate_add, ← List.replicate_add]; congr 1; omega
      rwa [hlist] at hcond

/-- Lower bound for nonempty legal decompositions: `H a.length ≤ evalSeq H a`. -/
theorem IsPLRSRep.le_evalSeq {E : LinearRecurrence ℕ} (H : ℕ → ℕ)
    {a : List ℕ} (ha : IsPLRSRep E a) (hne : a ≠ []) : H a.length ≤ evalSeq H a := by
  cases a with
  | nil => exact (hne rfl).elim
  | cons x xs =>
    have hx : 0 < x := by
      simpa using ha.head_pos_of_ne_nil (List.cons_ne_nil x xs)
    rw [List.length_cons, evalSeq_cons]
    have hmul : H (xs.length + 1) ≤ x * H (xs.length + 1) := Nat.le_mul_of_pos_left _ hx
    omega

/-- Upper bound for legal decompositions: `evalSeq H a < H (a.length + 1)`. -/
theorem IsPLRSRep.evalSeq_lt {E : LinearRecurrence ℕ} [IsPLRR E] {H : ℕ → ℕ} (hH : IsPLRS E H)
    {a : List ℕ} (ha : IsPLRSRep E a) : evalSeq H a < H (a.length + 1) := by
  induction ha with
  | nil =>
    simp only [evalSeq_nil, List.length_nil, Nat.zero_add, hH.one_eq]
    exact Nat.zero_lt_one
  | @cond1 m hm1 hmL _ =>
    have hlen : ((List.range m).map (fun i ↦ paperCoeff E (i + 1))).length = m := by simp
    have hev := evalSeq_prefixCoeffs_append E H m []
    simp only [List.append_nil, List.length_nil, Nat.add_zero, evalSeq_nil] at hev
    rw [hlen, hev, hH.init_rec m hm1 hmL]
    exact Nat.lt_succ_self _
  | @cond2 p b l t hp hb _ _ ih =>
    have hlen : ((List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++
        b :: List.replicate l 0 ++ t).length = p + 1 + l + t.length := by
      simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
        List.length_replicate]
      omega
    have hev := evalSeq_prefixCoeffs_append E H p (b :: List.replicate l 0 ++ t)
    have hv_len : (b :: List.replicate l 0 ++ t).length = l + t.length + 1 := by
      simp only [List.length_append, List.length_cons, List.length_replicate]; omega
    have hv_eval : evalSeq H (b :: List.replicate l 0 ++ t) =
        b * H (l + t.length + 1) + evalSeq H t := by
      simp [List.cons_append, evalSeq_cons, evalSeq_replicate_zero_append]
    have htail_lt : evalSeq H t < H (l + t.length + 1) :=
      lt_of_lt_of_le ih (hH.monotoneOn (a := t.length + 1) (b := l + t.length + 1)
        (by simp) (by simp) (by omega))
    have hstep : b * H (l + t.length + 1) + evalSeq H t <
        paperCoeff E (p + 1) * H (l + t.length + 1) := by
      have h1 : b * H (l + t.length + 1) + evalSeq H t < (b + 1) * H (l + t.length + 1) := by
        rw [Nat.add_one_mul]; exact Nat.add_lt_add_left htail_lt _
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hb)
    set n := p + 1 + l + t.length
    have hsum_lt : evalSeq H ((List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++
        b :: List.replicate l 0 ++ t) <
        ∑ k ∈ Finset.Icc 1 (p + 1), paperCoeff E k * H (n + 1 - k) := by
      rw [List.append_assoc, hev, hv_len, hv_eval]
      have hsum_split : ∑ k ∈ Finset.Icc 1 (p + 1), paperCoeff E k * H (n + 1 - k) =
          (∑ k ∈ Finset.Icc 1 p, paperCoeff E k * H (p + (l + t.length + 1) + 1 - k)) +
            paperCoeff E (p + 1) * H (l + t.length + 1) := by
        rw [Finset.sum_Icc_succ_top (by omega)]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 2; omega
        · congr 2; omega
      rw [hsum_split, Nat.add_assoc]
      exact Nat.add_lt_add_left hstep _
    rw [hlen]
    rcases lt_or_ge n E.order with hnL | hnL
    · rw [hH.init_rec n (by omega) hnL]
      have hle := Finset.sum_le_sum_of_subset
        (f := fun k ↦ paperCoeff E k * H (n + 1 - k))
        (Finset.Icc_subset_Icc_right (a := 1) (by omega : p + 1 ≤ n))
      exact Nat.lt_succ_of_le (le_trans hsum_lt.le hle)
    · have hsol := (isSolution_iff_sum_paperCoeff E H).mp hH.isSolution (n - E.order)
      rw [show n - E.order + E.order + 1 = n + 1 by omega] at hsol
      rw [hsol]
      have hle := Finset.sum_le_sum_of_subset
        (f := fun k ↦ paperCoeff E k * H (n + 1 - k))
        (Finset.Icc_subset_Icc_right (a := 1) (by omega : p + 1 ≤ E.order))
      exact lt_of_lt_of_le hsum_lt hle

/-- Two legal lists with equal `evalSeq H` values have the same length. -/
theorem IsPLRSRep.length_eq_of_evalSeq_eq {E : LinearRecurrence ℕ} [IsPLRR E] {H : ℕ → ℕ}
    (hH : IsPLRS E H) {a b : List ℕ} (ha : IsPLRSRep E a) (hb : IsPLRSRep E b)
    (heq : evalSeq H a = evalSeq H b) : a.length = b.length := by
  rcases eq_or_ne a [] with rfl | ha_ne
  · rcases eq_or_ne b [] with rfl | hb_ne
    · rfl
    · have := hH.pos b.length (List.length_pos_of_ne_nil hb_ne)
      have := hb.le_evalSeq H hb_ne; simp only [evalSeq_nil] at heq; omega
  · rcases eq_or_ne b [] with rfl | hb_ne
    · have := hH.pos a.length (List.length_pos_of_ne_nil ha_ne)
      have := ha.le_evalSeq H ha_ne; simp only [evalSeq_nil] at heq; omega
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := ha.evalSeq_lt hH; have := hb.le_evalSeq H hb_ne
        have := hH.monotoneOn (a := a.length + 1) (b := b.length) (by simp)
          (by simpa using Nat.succ_le_of_lt (List.length_pos_of_ne_nil hb_ne)) (by omega); omega
      · have := hb.evalSeq_lt hH; have := ha.le_evalSeq H ha_ne
        have := hH.monotoneOn (a := b.length + 1) (b := a.length) (by simp)
          (by simpa using Nat.succ_le_of_lt (List.length_pos_of_ne_nil ha_ne)) (by omega); omega

end PaperLib.LinearRecurrence
