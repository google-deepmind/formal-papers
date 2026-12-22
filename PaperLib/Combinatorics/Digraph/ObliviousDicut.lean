module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feige–Jozeph Oblivious Directed Cut Approximation Theorem

This module proves the Feige–Jozeph oblivious randomized rounding approximation theorem for the
maximum directed cut problem on finite directed multigraphs represented by arc lists
`E : List (V × V)` under standard Lean axioms. Each vertex is independently placed on the source
side of a cut with probability depending solely on its in- and out-degree bias, yielding an explicit
finite threshold scheme with approximation ratio `4831 / 10000 ∈ (0.483, 0.4899)`.

## Main definitions

- `PaperLib.Dicut.outDeg`, `PaperLib.Dicut.inDeg`, `PaperLib.Dicut.totalDeg`,
  `PaperLib.Dicut.bias`, `PaperLib.Dicut.outRatio`: directed vertex degrees, bias, and out-degree
  ratio on finite arc lists.
- `PaperLib.Dicut.cutSize`, `PaperLib.Dicut.maxDicutVal`: directed cut value of a bipartition
  `L : V → Bool` and maximum directed cut value.
- `PaperLib.Dicut.IsBiasThresholds`, `PaperLib.Dicut.biasBucket`,
  `PaperLib.Dicut.densityMatrix`: admissible bias threshold vectors on `[-1, 1]`, canonical bias
  bucketing, and the resulting `ℓ × ℓ` edge density matrix.
- `PaperLib.Dicut.fjProbCont`, `PaperLib.Dicut.fjDual`, `PaperLib.Dicut.fjBuckets`,
  `PaperLib.Dicut.fjAlpha`, `PaperLib.Dicut.fjThresholds`, `PaperLib.Dicut.fjProbs`: continuous
  piecewise-linear rounding function, dual potential, and explicit `4003`-bucket discretization.

## Main results

- `PaperLib.Dicut.oblivious_sum_le_maxDicutVal`,
  `PaperLib.Dicut.length_div_four_le_maxDicutVal`: multilinear coordinate-rounding upper bound and
  the `|E| / 4` lower bound for loopless directed multigraphs.
- `PaperLib.Dicut.fjDual_ineq_one`, `PaperLib.Dicut.fjDual_ineq_two`,
  `PaperLib.Dicut.fjDual_ineq_three`, `PaperLib.Dicut.feigeJozeph_continuous_lower`: quadratic dual
  certificate inequalities and the continuous `4841 / 10000` approximation lower bound.
- `PaperLib.Dicut.feigeJozeph_oblivious_dicut`,
  `PaperLib.Dicut.exists_feigeJozeph_oblivious_dicut`: two-sided `[4831 / 10000, 1]` approximation
  for the discretized density-matrix estimator on all finite loopless directed multigraphs.

## References

- U. Feige and S. Jozeph, *Oblivious Algorithms for the Maximum Directed Cut Problem*,
  Algorithmica 71 (2015), no. 2, 409–428, doi:10.1007/s00453-013-9806-2.
* Raghuvansh R. Saxena, Noah Singer, Madhu Sudan, Santhoshini Velusamy, *Streaming complexity of
  CSPs with randomly ordered constraints*, arXiv:2207.07158 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.Dicut

universe u

section DegreesAndCuts

variable {V : Type u}

section Decidable

variable [DecidableEq V]

/-- The out-degree of vertex `v` in directed edge list `E`. -/
def outDeg (E : List (V × V)) (v : V) : ℕ :=
  (E.filter fun e ↦ decide (e.1 = v)).length

/-- Filtered-length formula for `outDeg E v`. -/
lemma outDeg_eq_length_filter (E : List (V × V)) (v : V) :
    outDeg E v = (E.filter fun e ↦ decide (e.1 = v)).length := by rfl

/-- Out-degree in an empty edge list is zero. -/
@[simp] lemma outDeg_nil (v : V) : outDeg ([] : List (V × V)) v = 0 := by rfl

/-- Out-degree recurrence along list cons. -/
lemma outDeg_cons (e : V × V) (E : List (V × V)) (v : V) :
    outDeg (e :: E) v = outDeg E v + if e.1 = v then 1 else 0 := by
  by_cases h : e.1 = v <;> simp [outDeg, h]

/-- The in-degree of vertex `v` in directed edge list `E`. -/
def inDeg (E : List (V × V)) (v : V) : ℕ :=
  (E.filter fun e ↦ decide (e.2 = v)).length

/-- Filtered-length formula for `inDeg E v`. -/
lemma inDeg_eq_length_filter (E : List (V × V)) (v : V) :
    inDeg E v = (E.filter fun e ↦ decide (e.2 = v)).length := by rfl

/-- In-degree in an empty edge list is zero. -/
@[simp] lemma inDeg_nil (v : V) : inDeg ([] : List (V × V)) v = 0 := by rfl

/-- In-degree recurrence along list cons. -/
lemma inDeg_cons (e : V × V) (E : List (V × V)) (v : V) :
    inDeg (e :: E) v = inDeg E v + if e.2 = v then 1 else 0 := by
  by_cases h : e.2 = v <;> simp [inDeg, h]

/-- The total degree `outDeg + inDeg` of vertex `v` in directed edge list `E`. -/
def totalDeg (E : List (V × V)) (v : V) : ℕ :=
  outDeg E v + inDeg E v

/-- Sum formula `totalDeg E v = outDeg E v + inDeg E v`. -/
lemma totalDeg_eq_add (E : List (V × V)) (v : V) :
    totalDeg E v = outDeg E v + inDeg E v := by rfl

/-- Total degree in an empty edge list is zero. -/
@[simp] lemma totalDeg_nil (v : V) : totalDeg ([] : List (V × V)) v = 0 := by rfl

/-- Any tail vertex of an edge in `E` has positive total degree. -/
lemma totalDeg_pos_of_mem_left {E : List (V × V)} {e : V × V} (he : e ∈ E) :
    0 < totalDeg E e.1 := by
  have hmem : e ∈ E.filter fun x ↦ decide (x.1 = e.1) := by
    simp [he]
  have hpos : 0 < outDeg E e.1 := List.length_pos_of_mem hmem
  rw [totalDeg_eq_add]
  omega

/-- Any head vertex of an edge in `E` has positive total degree. -/
lemma totalDeg_pos_of_mem_right {E : List (V × V)} {e : V × V} (he : e ∈ E) :
    0 < totalDeg E e.2 := by
  have hmem : e ∈ E.filter fun x ↦ decide (x.2 = e.2) := by
    simp [he]
  have hpos : 0 < inDeg E e.2 := List.length_pos_of_mem hmem
  rw [totalDeg_eq_add]
  omega

/-- The bias `(outDeg - inDeg) / (outDeg + inDeg)` of vertex `v` in `E`. -/
noncomputable def bias (E : List (V × V)) (v : V) : ℝ :=
  ((outDeg E v : ℝ) - (inDeg E v : ℝ)) / ((outDeg E v : ℝ) + (inDeg E v : ℝ))

/-- Quotient formula for `bias E v`. -/
lemma bias_eq_div (E : List (V × V)) (v : V) :
    bias E v = ((outDeg E v : ℝ) - (inDeg E v : ℝ)) /
      ((outDeg E v : ℝ) + (inDeg E v : ℝ)) := by rfl

/-- Bias of any vertex in an empty edge list is zero. -/
@[simp] lemma bias_nil (v : V) : bias ([] : List (V × V)) v = 0 := by
  simp [bias]

/-- The out-degree ratio `outDeg / (outDeg + inDeg)` of vertex `v` in `E`. -/
noncomputable def outRatio (E : List (V × V)) (v : V) : ℝ :=
  (outDeg E v : ℝ) / ((outDeg E v : ℝ) + (inDeg E v : ℝ))

private lemma outRatio_def (E : List (V × V)) (v : V) :
    outRatio E v = (outDeg E v : ℝ) / ((outDeg E v : ℝ) + (inDeg E v : ℝ)) := by rfl

/-- Out-degree ratio of any vertex in an empty edge list is zero. -/
@[simp] lemma outRatio_nil (v : V) : outRatio ([] : List (V × V)) v = 0 := by
  simp [outRatio]

/-- For a non-isolated vertex `v`, `outRatio E v = (1 + bias E v) / 2`. -/
theorem outRatio_eq_one_add_bias_div_two {E : List (V × V)} {v : V}
    (hv : 0 < totalDeg E v) : outRatio E v = (1 + bias E v) / 2 := by
  have hne : (outDeg E v : ℝ) + (inDeg E v : ℝ) ≠ 0 := by
    rw [totalDeg_eq_add] at hv
    exact_mod_cast hv.ne'
  rw [outRatio_def, bias_eq_div]
  field_simp
  ring

/-- For a non-isolated vertex `v`, `bias E v = 2 * outRatio E v - 1`. -/
theorem bias_eq_two_mul_outRatio_sub_one {E : List (V × V)} {v : V}
    (hv : 0 < totalDeg E v) : bias E v = 2 * outRatio E v - 1 := by
  have h := outRatio_eq_one_add_bias_div_two hv
  linarith

/-- The bias of every vertex lies in `[-1, 1]`. -/
theorem bias_mem_Icc (E : List (V × V)) (v : V) :
    bias E v ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [bias_eq_div]
  have ho : (0 : ℝ) ≤ outDeg E v := Nat.cast_nonneg _
  have hi : (0 : ℝ) ≤ inDeg E v := Nat.cast_nonneg _
  by_cases h : (outDeg E v : ℝ) + (inDeg E v : ℝ) = 0
  · rw [h, div_zero]
    exact ⟨by norm_num, by norm_num⟩
  · have hpos : 0 < (outDeg E v : ℝ) + (inDeg E v : ℝ) :=
      lt_of_le_of_ne (add_nonneg ho hi) (Ne.symm h)
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hpos]
      linarith
    · rw [div_le_one hpos]
      linarith

/-- The out-degree ratio of every vertex lies in `[0, 1]`. -/
theorem outRatio_mem_Icc (E : List (V × V)) (v : V) :
    outRatio E v ∈ Set.Icc (0 : ℝ) 1 := by
  rw [outRatio_def]
  have ho : (0 : ℝ) ≤ outDeg E v := Nat.cast_nonneg _
  have hi : (0 : ℝ) ≤ inDeg E v := Nat.cast_nonneg _
  by_cases h : (outDeg E v : ℝ) + (inDeg E v : ℝ) = 0
  · rw [h, div_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < (outDeg E v : ℝ) + (inDeg E v : ℝ) :=
      lt_of_le_of_ne (add_nonneg ho hi) (Ne.symm h)
    exact ⟨div_nonneg ho hpos.le, (div_le_one hpos).2 (by linarith)⟩

/-- Exact degree-balance identity `(1 - outRatio E v) * outDeg E v = outRatio E v * inDeg E v`
holding for every vertex `v`, including isolated vertices. -/
theorem one_sub_outRatio_mul_outDeg (E : List (V × V)) (v : V) :
    (1 - outRatio E v) * (outDeg E v : ℝ) = outRatio E v * (inDeg E v : ℝ) := by
  rw [outRatio_def]
  by_cases h : (outDeg E v : ℝ) + (inDeg E v : ℝ) = 0
  · have ho : (outDeg E v : ℝ) = 0 := by
      have h1 : (0 : ℝ) ≤ outDeg E v := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ inDeg E v := Nat.cast_nonneg _
      linarith
    have hi : (inDeg E v : ℝ) = 0 := by linarith
    simp [ho, hi]
  · field_simp
    ring

/-- Out-edge sum of a vertex weight equals the out-degree-weighted vertex sum. -/
lemma sum_map_fst_eq_sum_outDeg [Fintype V] (E : List (V × V)) (g : V → ℝ) :
    (E.map fun e ↦ g e.1).sum = ∑ v : V, (outDeg E v : ℝ) * g v := by
  induction E with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hstep : ∑ v : V, (outDeg (a :: tl) v : ℝ) * g v =
        (∑ v : V, (outDeg tl v : ℝ) * g v) + g a.1 := by
      have hrw : ∀ v : V, (outDeg (a :: tl) v : ℝ) * g v =
          (outDeg tl v : ℝ) * g v + if a.1 = v then g a.1 else 0 := by
        intro v
        rw [outDeg_cons]
        split_ifs with hv
        · subst hv; push_cast; ring
        · push_cast; ring
      simp_rw [hrw, Finset.sum_add_distrib]
      simp
    linarith

/-- In-edge sum of a vertex weight equals the in-degree-weighted vertex sum. -/
lemma sum_map_snd_eq_sum_inDeg [Fintype V] (E : List (V × V)) (g : V → ℝ) :
    (E.map fun e ↦ g e.2).sum = ∑ v : V, (inDeg E v : ℝ) * g v := by
  induction E with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hstep : ∑ v : V, (inDeg (a :: tl) v : ℝ) * g v =
        (∑ v : V, (inDeg tl v : ℝ) * g v) + g a.2 := by
      have hrw : ∀ v : V, (inDeg (a :: tl) v : ℝ) * g v =
          (inDeg tl v : ℝ) * g v + if a.2 = v then g a.2 else 0 := by
        intro v
        rw [inDeg_cons]
        split_ifs with hv
        · subst hv; push_cast; ring
        · push_cast; ring
      simp_rw [hrw, Finset.sum_add_distrib]
      simp
    linarith

end Decidable

/-- The number of edges in `E` directed from `{v | L v = true}` to `{v | L v = false}`. -/
def cutSize (E : List (V × V)) (L : V → Bool) : ℕ :=
  (E.filter fun e ↦ decide (L e.1 = true ∧ L e.2 = false)).length

private lemma cutSize_def (E : List (V × V)) (L : V → Bool) :
    cutSize E L = (E.filter fun e ↦ decide (L e.1 = true ∧ L e.2 = false)).length := by rfl

/-- Directed cut size in an empty edge list is zero. -/
@[simp] lemma cutSize_nil (L : V → Bool) : cutSize ([] : List (V × V)) L = 0 := by rfl

/-- Cut size recurrence along list cons. -/
lemma cutSize_cons (e : V × V) (E : List (V × V)) (L : V → Bool) :
    cutSize (e :: E) L =
      cutSize E L + if (L e.1 = true ∧ L e.2 = false) then 1 else 0 := by
  by_cases h : L e.1 = true ∧ L e.2 = false <;> simp [cutSize, h]

/-- Any directed cut has size at most the edge-list length. -/
lemma cutSize_le_length (E : List (V × V)) (L : V → Bool) : cutSize E L ≤ E.length :=
  List.length_filter_le _ E

/-- Expresses `(cutSize E L : ℝ)` as a multilinear edge sum over `{0, 1}`-valued indicators. -/
lemma cutSize_real_eq_sum (E : List (V × V)) (L : V → Bool) :
    (cutSize E L : ℝ) =
      (E.map fun e ↦
        (if L e.1 then (1 : ℝ) else 0) * (1 - if L e.2 then (1 : ℝ) else 0)).sum := by
  induction E with
  | nil => simp
  | cons a tl ih =>
    rw [cutSize_cons, List.map_cons, List.sum_cons, Nat.cast_add, ih]
    cases h1 : L a.1 <;> cases h2 : L a.2 <;> simp [add_comm]

/-- The maximum directed cut value of edge list `E`. -/
def maxDicutVal [Fintype V] [DecidableEq V] (E : List (V × V)) : ℕ :=
  Finset.univ.sup fun L : V → Bool ↦ cutSize E L

/-- Supremum formula for `maxDicutVal E`. -/
lemma maxDicutVal_eq_sup [Fintype V] [DecidableEq V] (E : List (V × V)) :
    maxDicutVal E = Finset.univ.sup fun L : V → Bool ↦ cutSize E L := by rfl

/-- Maximum directed cut value of an empty edge list is zero. -/
@[simp] lemma maxDicutVal_nil [Fintype V] [DecidableEq V] :
    maxDicutVal ([] : List (V × V)) = 0 := by
  simp [maxDicutVal]

/-- Every cut size is at most `maxDicutVal E`. -/
theorem cutSize_le_maxDicutVal [Fintype V] [DecidableEq V]
    (E : List (V × V)) (L : V → Bool) : cutSize E L ≤ maxDicutVal E :=
  Finset.le_sup (Finset.mem_univ L)

/-- There exists a vertex partition attaining `maxDicutVal E`. -/
theorem exists_cutSize_eq_maxDicutVal [Fintype V] [DecidableEq V] (E : List (V × V)) :
    ∃ L : V → Bool, cutSize E L = maxDicutVal E := by
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty :=
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  obtain ⟨L, _, hL⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun L ↦ cutSize E L)
  exact ⟨L, hL.symm⟩

/-- The maximum directed cut value is at most the number of edges. -/
theorem maxDicutVal_le_length [Fintype V] [DecidableEq V] (E : List (V × V)) :
    maxDicutVal E ≤ E.length :=
  Finset.sup_le fun L _ ↦ cutSize_le_length E L

end DegreesAndCuts

section ThresholdsAndDensity

/-- Admissibility of a bias threshold vector `t : Fin ℓ → ℝ`: `2 ≤ ℓ`, strictly increasing,
with endpoints `t 0 = -1` and `t (ℓ - 1) = 1`. -/
def IsBiasThresholds {ℓ : ℕ} (t : Fin ℓ → ℝ) : Prop :=
  ∃ hℓ : 2 ≤ ℓ, StrictMono t ∧ t ⟨0, by omega⟩ = -1 ∧ t ⟨ℓ - 1, by omega⟩ = 1

/-- Definitional characterization of `IsBiasThresholds`. -/
lemma isBiasThresholds_iff {ℓ : ℕ} (t : Fin ℓ → ℝ) :
    IsBiasThresholds t ↔
      ∃ hℓ : 2 ≤ ℓ, StrictMono t ∧ t ⟨0, by omega⟩ = -1 ∧ t ⟨ℓ - 1, by omega⟩ = 1 := by
  rfl

/-- Number of buckets in an admissible threshold vector is at least `2`. -/
lemma IsBiasThresholds.two_le {ℓ : ℕ} {t : Fin ℓ → ℝ} (ht : IsBiasThresholds t) :
    2 ≤ ℓ := ht.1

/-- An admissible threshold vector is strictly increasing. -/
lemma IsBiasThresholds.strictMono {ℓ : ℕ} {t : Fin ℓ → ℝ} (ht : IsBiasThresholds t) :
    StrictMono t := ht.2.1

/-- The first threshold in an admissible vector equals `-1`. -/
lemma IsBiasThresholds.zero_eq {ℓ : ℕ} {t : Fin ℓ → ℝ} (ht : IsBiasThresholds t) :
    t ⟨0, by have := ht.two_le; omega⟩ = -1 := ht.2.2.1

/-- The last threshold in an admissible vector equals `1`. -/
lemma IsBiasThresholds.last_eq {ℓ : ℕ} {t : Fin ℓ → ℝ} (ht : IsBiasThresholds t) :
    t ⟨ℓ - 1, by have := ht.two_le; omega⟩ = 1 := ht.2.2.2

/-- Canonical bias-bucket index for a real bias `b` relative to thresholds `t`:
returns `0` for `b < -1`, `ℓ - 1` for `b ≥ 1`, and the unique `r < ℓ - 1` with
`t r ≤ b < t (r + 1)` for `b ∈ [-1, 1)`. -/
noncomputable def biasBucket {ℓ : ℕ} (t : Fin ℓ → ℝ) (ht : IsBiasThresholds t)
    (b : ℝ) : Fin ℓ := by
  classical
  let S : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ t i ≤ b
  exact if hS : S.Nonempty then S.max' hS else ⟨0, by have := ht.two_le; omega⟩

/-- When `b < -1`, `biasBucket t ht b` equals `⟨0, _⟩`. -/
lemma biasBucket_lt_neg_one {ℓ : ℕ} {t : Fin ℓ → ℝ} (ht : IsBiasThresholds t)
    {b : ℝ} (hb : b < -1) :
    biasBucket t ht b = ⟨0, by have := ht.two_le; omega⟩ := by
  classical
  have hℓ : 2 ≤ ℓ := ht.two_le
  have hempty : (Finset.univ.filter fun i : Fin ℓ ↦ t i ≤ b) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _
    have h0le : (⟨0, by omega⟩ : Fin ℓ) ≤ i := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
    have h0 : t ⟨0, by omega⟩ ≤ t i := ht.strictMono.monotone h0le
    rw [ht.zero_eq] at h0
    linarith
  simp [biasBucket, hempty]

/-- When `1 ≤ b`, `biasBucket t ht b` equals `⟨ℓ - 1, _⟩`. -/
lemma biasBucket_ge_one {ℓ : ℕ} {t : Fin ℓ → ℝ} (ht : IsBiasThresholds t)
    {b : ℝ} (hb : 1 ≤ b) :
    biasBucket t ht b = ⟨ℓ - 1, by have := ht.two_le; omega⟩ := by
  classical
  have hℓ : 2 ≤ ℓ := ht.two_le
  let last : Fin ℓ := ⟨ℓ - 1, by omega⟩
  let S : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ t i ≤ b
  have hlast_mem : last ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    change t ⟨ℓ - 1, by omega⟩ ≤ b
    linarith [ht.last_eq]
  have hne : S.Nonempty := ⟨last, hlast_mem⟩
  have hmax : S.max' hne = last := by
    apply le_antisymm
    · exact Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt (S.max' hne).isLt)
    · exact Finset.le_max' S last hlast_mem
  simpa [biasBucket, S, hne] using hmax

/-- At `b = 1`, `biasBucket t ht 1` equals `⟨ℓ - 1, _⟩`. -/
@[simp] lemma biasBucket_one {ℓ : ℕ} {t : Fin ℓ → ℝ} (ht : IsBiasThresholds t) :
    biasBucket t ht 1 = ⟨ℓ - 1, by have := ht.two_le; omega⟩ :=
  biasBucket_ge_one ht le_rfl

/-- Sufficient condition characterizing `biasBucket t ht b = r` from `t r ≤ b < t (r + 1)`. -/
lemma biasBucket_eq_of_Ico {ℓ : ℕ} {t : Fin ℓ → ℝ} (ht : IsBiasThresholds t)
    {b : ℝ} {r : Fin ℓ} (hr : r.val + 1 < ℓ)
    (hlo : t r ≤ b) (hhi : b < t ⟨r.val + 1, hr⟩) :
    biasBucket t ht b = r := by
  classical
  let S : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ t i ≤ b
  have hr_mem : r ∈ S := by
    simp [S, hlo]
  have hne : S.Nonempty := ⟨r, hr_mem⟩
  have hmax : S.max' hne = r := by
    apply le_antisymm
    · apply Finset.max'_le
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hlt_val : t j < t ⟨r.val + 1, hr⟩ := lt_of_le_of_lt hj hhi
      have hjlt : j < ⟨r.val + 1, hr⟩ := ht.strictMono.lt_iff_lt.mp hlt_val
      exact Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hjlt)
    · exact Finset.le_max' S r hr_mem
  simpa [biasBucket, S, hne] using hmax

/-- Characterization of `biasBucket t ht b = r` for `b ∈ [-1, 1)` and `r.val + 1 < ℓ`. -/
theorem biasBucket_eq_iff_of_mem_Ico {ℓ : ℕ} {t : Fin ℓ → ℝ} (ht : IsBiasThresholds t)
    {b : ℝ} (hb : b ∈ Set.Ico (-1 : ℝ) 1) {r : Fin ℓ} (hr : r.val + 1 < ℓ) :
    biasBucket t ht b = r ↔ t r ≤ b ∧ b < t ⟨r.val + 1, hr⟩ := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ biasBucket_eq_of_Ico ht hr h1 h2⟩
  intro hEq
  classical
  have hℓ : 2 ≤ ℓ := ht.two_le
  let S : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ t i ≤ b
  have h0_mem : ⟨0, by omega⟩ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ht.zero_eq]
    exact hb.1
  have hne : S.Nonempty := ⟨⟨0, by omega⟩, h0_mem⟩
  have hSmax : S.max' hne = r := by
    simpa [biasBucket, S, hne] using hEq
  have hr_mem : r ∈ S := hSmax ▸ Finset.max'_mem S hne
  have hlo : t r ≤ b := (Finset.mem_filter.mp hr_mem).2
  have hsucc_nmem : ⟨r.val + 1, hr⟩ ∉ S := by
    intro hmem
    have hle : ⟨r.val + 1, hr⟩ ≤ S.max' hne := Finset.le_max' S _ hmem
    rw [hSmax, Fin.le_iff_val_le_val] at hle
    dsimp at hle
    omega
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hsucc_nmem
  exact ⟨hlo, hsucc_nmem⟩

/-- For `b ∈ [-1, 1]`, `biasBucket t ht b = ⟨ℓ - 1, _⟩` if and only if `b = 1`. -/
theorem biasBucket_eq_last_iff_of_mem_Icc {ℓ : ℕ} {t : Fin ℓ → ℝ} (ht : IsBiasThresholds t)
    {b : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    biasBucket t ht b = ⟨ℓ - 1, by have := ht.two_le; omega⟩ ↔ b = 1 := by
  constructor
  · intro hEq
    by_contra hne1
    have hb_lt : b < 1 := lt_of_le_of_ne hb.2 hne1
    have hℓ : 2 ≤ ℓ := ht.two_le
    classical
    let S : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ t i ≤ b
    have h0_mem : ⟨0, by omega⟩ ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ht.zero_eq]
      exact hb.1
    have hne : S.Nonempty := ⟨⟨0, by omega⟩, h0_mem⟩
    have hmax : S.max' hne = ⟨ℓ - 1, by omega⟩ := by
      simpa [biasBucket, S, hne] using hEq
    have hmem : ⟨ℓ - 1, by omega⟩ ∈ S := hmax ▸ Finset.max'_mem S hne
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    linarith [ht.last_eq]
  · intro h1
    subst h1
    exact biasBucket_one ht

/-- Complete specification of `biasBucket t ht b` for every `b ∈ [-1, 1]`. -/
theorem biasBucket_spec {ℓ : ℕ} {t : Fin ℓ → ℝ} (ht : IsBiasThresholds t)
    {b : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    (∃ h : (biasBucket t ht b).val + 1 < ℓ,
      t (biasBucket t ht b) ≤ b ∧ b < t ⟨(biasBucket t ht b).val + 1, h⟩) ∨
      (biasBucket t ht b = ⟨ℓ - 1, by have := ht.two_le; omega⟩ ∧ b = 1) := by
  by_cases h1 : b = 1
  · exact Or.inr ⟨h1 ▸ biasBucket_one ht, h1⟩
  · have hb_ico : b ∈ Set.Ico (-1 : ℝ) 1 := ⟨hb.1, lt_of_le_of_ne hb.2 h1⟩
    have hne_last : biasBucket t ht b ≠ ⟨ℓ - 1, by have := ht.two_le; omega⟩ := by
      intro hEq
      rw [biasBucket_eq_last_iff_of_mem_Icc ht hb] at hEq
      exact h1 hEq
    have hlt : (biasBucket t ht b).val + 1 < ℓ := by
      have his := (biasBucket t ht b).isLt
      have hne_val : (biasBucket t ht b).val ≠ ℓ - 1 := by
        intro hv
        exact hne_last (Fin.ext hv)
      omega
    exact Or.inl ⟨hlt, (biasBucket_eq_iff_of_mem_Ico ht hb_ico hlt).mp rfl⟩

variable {V : Type u} [DecidableEq V]

/-- Density matrix of `E` with respect to bias threshold vector `t`: entry `(i, j)` counts
edges of `E` from bucket `i` to bucket `j`. -/
noncomputable def densityMatrix (E : List (V × V)) {ℓ : ℕ} (t : Fin ℓ → ℝ)
    (ht : IsBiasThresholds t) (i j : Fin ℓ) : ℕ :=
  (E.filter fun e ↦
    decide (biasBucket t ht (bias E e.1) = i ∧ biasBucket t ht (bias E e.2) = j)).length

/-- Filtered-length formula for `densityMatrix E t ht i j`. -/
lemma densityMatrix_eq_length_filter (E : List (V × V)) {ℓ : ℕ} (t : Fin ℓ → ℝ)
    (ht : IsBiasThresholds t) (i j : Fin ℓ) :
    densityMatrix E t ht i j =
      (E.filter fun e ↦
        decide (biasBucket t ht (bias E e.1) = i ∧ biasBucket t ht (bias E e.2) = j)).length := by
  rfl

/-- Density matrix of an empty edge list is identically zero. -/
@[simp] lemma densityMatrix_nil {ℓ : ℕ} (t : Fin ℓ → ℝ) (ht : IsBiasThresholds t)
    (i j : Fin ℓ) : densityMatrix ([] : List (V × V)) t ht i j = 0 := by rfl

private lemma count_bucket_cons (E : List (V × V)) (a : V × V) (H : List (V × V))
    {ℓ : ℕ} (t : Fin ℓ → ℝ) (ht : IsBiasThresholds t) (i j : Fin ℓ) :
    (List.filter (fun e ↦
        decide (biasBucket t ht (bias E e.1) = i ∧ biasBucket t ht (bias E e.2) = j))
      (a :: H)).length =
      (List.filter (fun e ↦
          decide (biasBucket t ht (bias E e.1) = i ∧ biasBucket t ht (bias E e.2) = j))
        H).length +
        if (biasBucket t ht (bias E a.1) = i ∧ biasBucket t ht (bias E a.2) = j)
        then 1 else 0 := by
  by_cases h : biasBucket t ht (bias E a.1) = i ∧ biasBucket t ht (bias E a.2) = j <;>
    simp [h]

private lemma sum_bucket_filter_mul (E H : List (V × V)) {ℓ : ℕ} (t : Fin ℓ → ℝ)
    (ht : IsBiasThresholds t) (w : Fin ℓ → Fin ℓ → ℝ) :
    ∑ i : Fin ℓ, ∑ j : Fin ℓ, w i j *
        ((H.filter fun e ↦
          decide (biasBucket t ht (bias E e.1) = i ∧ biasBucket t ht (bias E e.2) = j)).length :
            ℝ) =
      (H.map fun e ↦
        w (biasBucket t ht (bias E e.1)) (biasBucket t ht (bias E e.2))).sum := by
  induction H with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    have hrw : ∀ i j : Fin ℓ,
        w i j * (((a :: tl).filter fun e ↦
          decide (biasBucket t ht (bias E e.1) = i ∧
            biasBucket t ht (bias E e.2) = j)).length : ℝ) =
          w i j * ((tl.filter fun e ↦
            decide (biasBucket t ht (bias E e.1) = i ∧
              biasBucket t ht (bias E e.2) = j)).length : ℝ) +
            if (biasBucket t ht (bias E a.1) = i ∧ biasBucket t ht (bias E a.2) = j)
            then w i j else 0 := fun i j ↦ by
      rw [count_bucket_cons]
      split_ifs <;> push_cast <;> ring
    simp_rw [hrw, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single (biasBucket t ht (bias E a.1))]
    · rw [Finset.sum_eq_single (biasBucket t ht (bias E a.2))]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Total entry sum of `densityMatrix E t ht` equals `E.length`. -/
theorem sum_densityMatrix (E : List (V × V)) {ℓ : ℕ} (t : Fin ℓ → ℝ)
    (ht : IsBiasThresholds t) :
    ∑ i : Fin ℓ, ∑ j : Fin ℓ, densityMatrix E t ht i j = E.length := by
  have h := sum_bucket_filter_mul E E t ht (fun _ _ ↦ (1 : ℝ))
  simp only [one_mul, ← densityMatrix_eq_length_filter, List.map_const', List.sum_replicate,
    nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- Bilinear expectation sum over `densityMatrix E t ht` equals the edge-by-edge sum. -/
theorem sum_p_densityMatrix (E : List (V × V)) {ℓ : ℕ} (t : Fin ℓ → ℝ)
    (ht : IsBiasThresholds t) (p : Fin ℓ → ℝ) :
    ∑ i : Fin ℓ, ∑ j : Fin ℓ, p i * (1 - p j) * (densityMatrix E t ht i j : ℝ) =
      (E.map fun e ↦
        p (biasBucket t ht (bias E e.1)) * (1 - p (biasBucket t ht (bias E e.2)))).sum :=
  sum_bucket_filter_mul E E t ht (fun i j ↦ p i * (1 - p j))

end ThresholdsAndDensity

section ObliviousUpperBound

variable {V : Type u} [DecidableEq V]

private lemma edge_sum_update_affine (E : List (V × V)) (hE : ∀ e ∈ E, e.1 ≠ e.2)
    (p : V → ℝ) (v₀ : V) (t : ℝ) :
    (E.map fun e ↦
      Function.update p v₀ t e.1 * (1 - Function.update p v₀ t e.2)).sum =
      (1 - t) * (E.map fun e ↦
          Function.update p v₀ 0 e.1 * (1 - Function.update p v₀ 0 e.2)).sum +
        t * (E.map fun e ↦
          Function.update p v₀ 1 e.1 * (1 - Function.update p v₀ 1 e.2)).sum := by
  induction E with
  | nil => simp
  | cons a tl ih =>
    have ha : a.1 ≠ a.2 := hE a List.mem_cons_self
    have htl : ∀ e ∈ tl, e.1 ≠ e.2 := fun e he ↦ hE e (List.mem_cons_of_mem a he)
    simp only [List.map_cons, List.sum_cons, ih htl]
    by_cases h1 : a.1 = v₀ <;> by_cases h2 : a.2 = v₀
    · exact absurd (h1.trans h2.symm) ha
    · simp only [h1, Function.update_self, Function.update_of_ne h2]
      ring
    · simp only [h2, Function.update_self, Function.update_of_ne h1]
      ring
    · simp only [Function.update_of_ne h1, Function.update_of_ne h2]
      ring

variable [Fintype V]

private lemma oblivious_sum_le_maxDicutVal_aux (E : List (V × V))
    (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    ∀ k : ℕ, ∀ p : V → ℝ, (∀ v : V, p v ∈ Set.Icc (0 : ℝ) 1) →
      (Finset.univ.filter fun v : V ↦ p v ≠ 0 ∧ p v ≠ 1).card ≤ k →
      (E.map fun e ↦ p e.1 * (1 - p e.2)).sum ≤ (maxDicutVal E : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro p hp hk
    have hzero : ∀ v : V, p v = 0 ∨ p v = 1 := by
      intro v
      by_contra hne
      push Not at hne
      have hmem : v ∈ Finset.univ.filter fun w : V ↦ p w ≠ 0 ∧ p w ≠ 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
      have hpos : 0 < (Finset.univ.filter fun w : V ↦ p w ≠ 0 ∧ p w ≠ 1).card :=
        Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    let L : V → Bool := fun v ↦ decide (p v = 1)
    have hp_eq : ∀ v : V, p v = if L v then (1 : ℝ) else 0 := by
      intro v
      rcases hzero v with h0 | h1
      · simp [L, h0]
      · simp [L, h1]
    have hsum_eq : (E.map fun e ↦ p e.1 * (1 - p e.2)).sum = (cutSize E L : ℝ) := by
      rw [cutSize_real_eq_sum]
      congr 1
      exact List.map_congr_left fun e _ ↦ by rw [hp_eq e.1, hp_eq e.2]
    rw [hsum_eq]
    exact_mod_cast cutSize_le_maxDicutVal E L
  | succ k ih =>
    intro p hp hk
    let S : Finset V := Finset.univ.filter fun v : V ↦ p v ≠ 0 ∧ p v ≠ 1
    by_cases hS : S.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hS
      let p₀ : V → ℝ := Function.update p v₀ 0
      let p₁ : V → ℝ := Function.update p v₀ 1
      have hp₀ : ∀ v : V, p₀ v ∈ Set.Icc (0 : ℝ) 1 := by
        intro v
        by_cases hv : v = v₀
        · subst hv; simp [p₀]
        · simpa [p₀, hv] using hp v
      have hp₁ : ∀ v : V, p₁ v ∈ Set.Icc (0 : ℝ) 1 := by
        intro v
        by_cases hv : v = v₀
        · subst hv; simp [p₁]
        · simpa [p₁, hv] using hp v
      have hsub₀ : (Finset.univ.filter fun v : V ↦ p₀ v ≠ 0 ∧ p₀ v ≠ 1) ⊆ S.erase v₀ := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        by_cases heq : v = v₀
        · subst heq; simp [p₀] at hv
        · exact Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr
            ⟨Finset.mem_univ v, by simpa [p₀, heq] using hv⟩⟩
      have hsub₁ : (Finset.univ.filter fun v : V ↦ p₁ v ≠ 0 ∧ p₁ v ≠ 1) ⊆ S.erase v₀ := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        by_cases heq : v = v₀
        · subst heq; simp [p₁] at hv
        · exact Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr
            ⟨Finset.mem_univ v, by simpa [p₁, heq] using hv⟩⟩
      have hcard_erase : (S.erase v₀).card ≤ k := by
        have := Finset.card_erase_lt_of_mem hv₀
        change S.card ≤ k + 1 at hk
        omega
      have hle₀ := ih p₀ hp₀ ((Finset.card_le_card hsub₀).trans hcard_erase)
      have hle₁ := ih p₁ hp₁ ((Finset.card_le_card hsub₁).trans hcard_erase)
      have hself : Function.update p v₀ (p v₀) = p := Function.update_eq_self v₀ p
      have haff := edge_sum_update_affine E hE p v₀ (p v₀)
      rw [hself] at haff
      have ht0 : 0 ≤ p v₀ := (hp v₀).1
      have ht1 : 0 ≤ 1 - p v₀ := sub_nonneg.mpr (hp v₀).2
      rw [haff]
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hk0 : S.card ≤ 0 := by simp [hS]
      exact ih p hp (Nat.le_trans hk0 (Nat.zero_le k))

/-- Expectation upper bound: for any loopless edge list `E` and vertex probabilities
`p : V → [0, 1]`, the oblivious multilinear sum `∑ (u, v) ∈ E, p u * (1 - p v)` is at most
`maxDicutVal E`. -/
theorem oblivious_sum_le_maxDicutVal (E : List (V × V)) (hE : ∀ e ∈ E, e.1 ≠ e.2)
    (p : V → ℝ) (hp : ∀ v : V, p v ∈ Set.Icc (0 : ℝ) 1) :
    (E.map fun e ↦ p e.1 * (1 - p e.2)).sum ≤ (maxDicutVal E : ℝ) :=
  oblivious_sum_le_maxDicutVal_aux E hE
    (Finset.univ.filter fun v : V ↦ p v ≠ 0 ∧ p v ≠ 1).card p hp le_rfl

/-- Every loopless directed multigraph has a directed cut of size at least `E.length / 4`. -/
theorem length_div_four_le_maxDicutVal (E : List (V × V)) (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    (E.length : ℝ) / 4 ≤ (maxDicutVal E : ℝ) := by
  have hp : ∀ _ : V, (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have h := oblivious_sum_le_maxDicutVal E hE (fun _ ↦ (1 / 2 : ℝ)) hp
  have hsum : (E.map fun _ : V × V ↦ (1 / 2 : ℝ) * (1 - 1 / 2)).sum = (E.length : ℝ) / 4 := by
    simp only [List.map_const', List.sum_replicate, nsmul_eq_mul]
    ring
  linarith

end ObliviousUpperBound

section ContinuousFeigeJozeph

/-- Continuous Feige–Jozeph vertex rounding probability `max 0 (min 1 (2r - 1/2))`. -/
noncomputable def fjProbCont (r : ℝ) : ℝ :=
  max 0 (min 1 (2 * r - 1 / 2))

private lemma fjProbCont_def (r : ℝ) : fjProbCont r = max 0 (min 1 (2 * r - 1 / 2)) := by rfl

/-- Continuous dual potential function for the `0.4841` lower bound. -/
noncomputable def fjDual (r : ℝ) : ℝ :=
  -61 / 250 + (52 / 25) * (max (1 / 4) (min (3 / 4) r) - 1 / 2)

private lemma fjDual_def (r : ℝ) :
    fjDual r = -61 / 250 + (52 / 25) * (max (1 / 4) (min (3 / 4) r) - 1 / 2) := by rfl

/-- `fjProbCont r` always lies in `[0, 1]`. -/
theorem fjProbCont_mem_Icc (r : ℝ) : fjProbCont r ∈ Set.Icc (0 : ℝ) 1 := by
  rw [fjProbCont_def]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Reflection symmetry `fjProbCont (1 - r) = 1 - fjProbCont r`. -/
theorem fjProbCont_one_sub (r : ℝ) : fjProbCont (1 - r) = 1 - fjProbCont r := by
  rw [fjProbCont_def, fjProbCont_def]
  rcases le_total (2 * r - 1 / 2) 0 with h1 | h1
  · simp [max_def, min_def] at *
    split_ifs <;> linarith
  · rcases le_total (2 * r - 1 / 2) 1 with h2 | h2 <;>
      simp [max_def, min_def] <;> split_ifs <;> linarith

private lemma dicut_region_cases {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    r ≤ 1 / 4 ∨ (1 / 4 ≤ r ∧ r ≤ 3 / 4) ∨ 3 / 4 ≤ r := by
  have _ := hr
  rcases le_total r (1 / 4) with h1 | h1
  · exact Or.inl h1
  · rcases le_total r (3 / 4) with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr h2)

private lemma fjProbCont_of_le_quarter {r : ℝ} (hr : r ≤ 1 / 4) :
    fjProbCont r = 0 := by
  rw [fjProbCont_def, min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma fjProbCont_of_mem {r : ℝ} (h1 : 1 / 4 ≤ r) (h2 : r ≤ 3 / 4) :
    fjProbCont r = 2 * r - 1 / 2 := by
  rw [fjProbCont_def, min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma fjProbCont_of_three_quarters_le {r : ℝ} (hr : 3 / 4 ≤ r) :
    fjProbCont r = 1 := by
  rw [fjProbCont_def, min_eq_left (by linarith), max_eq_right (by norm_num)]

private lemma fjDual_of_le_quarter {r : ℝ} (hr : r ≤ 1 / 4) :
    fjDual r = -191 / 250 := by
  rw [fjDual_def, min_eq_right (by linarith), max_eq_left hr]
  norm_num

private lemma fjDual_of_mem {r : ℝ} (h1 : 1 / 4 ≤ r) (h2 : r ≤ 3 / 4) :
    fjDual r = (52 / 25) * r - 321 / 250 := by
  rw [fjDual_def, min_eq_right h2, max_eq_right h1]
  ring

private lemma fjDual_of_three_quarters_le {r : ℝ} (hr : 3 / 4 ≤ r) :
    fjDual r = 69 / 250 := by
  rw [fjDual_def, min_eq_left hr, max_eq_right (by norm_num)]
  norm_num

private lemma fjDual_one_sub_of_le_quarter {r : ℝ} (hr : r ≤ 1 / 4) :
    fjDual (1 - r) = 69 / 250 :=
  fjDual_of_three_quarters_le (by linarith)

private lemma fjDual_one_sub_of_mem {r : ℝ} (h1 : 1 / 4 ≤ r) (h2 : r ≤ 3 / 4) :
    fjDual (1 - r) = 199 / 250 - (52 / 25) * r := by
  rw [fjDual_of_mem (by linarith) (by linarith)]
  ring

private lemma fjDual_one_sub_of_three_quarters_le {r : ℝ} (hr : 3 / 4 ≤ r) :
    fjDual (1 - r) = -191 / 250 :=
  fjDual_of_le_quarter (by linarith)

/-- Pointwise dual certificate inequality (I) for `x, y ∈ [0, 1]`. -/
theorem fjDual_ineq_one {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    fjDual x * (1 - x) - fjDual y * y ≤ fjProbCont x * (1 - fjProbCont y) := by
  rcases dicut_region_cases hx with hx0 | ⟨hx1, hx2⟩ | hx3 <;>
    rcases dicut_region_cases hy with hy0 | ⟨hy1, hy2⟩ | hy3
  · rw [fjProbCont_of_le_quarter hx0, fjProbCont_of_le_quarter hy0,
      fjDual_of_le_quarter hx0, fjDual_of_le_quarter hy0]
    linarith [hx.1, hy.1]
  · rw [fjProbCont_of_le_quarter hx0, fjProbCont_of_mem hy1 hy2,
      fjDual_of_le_quarter hx0, fjDual_of_mem hy1 hy2]
    nlinarith [sq_nonneg (y - 321 / 1040), hx.1]
  · rw [fjProbCont_of_le_quarter hx0, fjProbCont_of_three_quarters_le hy3,
      fjDual_of_le_quarter hx0, fjDual_of_three_quarters_le hy3]
    linarith [hx.1, hy.2]
  · rw [fjProbCont_of_mem hx1 hx2, fjProbCont_of_le_quarter hy0,
      fjDual_of_mem hx1 hx2, fjDual_of_le_quarter hy0]
    nlinarith [sq_nonneg (x - 341 / 1040), hy.1]
  · rw [fjProbCont_of_mem hx1 hx2, fjProbCont_of_mem hy1 hy2,
      fjDual_of_mem hx1 hx2, fjDual_of_mem hy1 hy2]
    nlinarith [sq_nonneg (x - y), sq_nonneg (x - 1 / 2), sq_nonneg (y - 1 / 2)]
  · rw [fjProbCont_of_mem hx1 hx2, fjProbCont_of_three_quarters_le hy3,
      fjDual_of_mem hx1 hx2, fjDual_of_three_quarters_le hy3]
    nlinarith [sq_nonneg (x - 841 / 1040), hy.2]
  · rw [fjProbCont_of_three_quarters_le hx3, fjProbCont_of_le_quarter hy0,
      fjDual_of_three_quarters_le hx3, fjDual_of_le_quarter hy0]
    linarith [hx.2, hy.1]
  · rw [fjProbCont_of_three_quarters_le hx3, fjProbCont_of_mem hy1 hy2,
      fjDual_of_three_quarters_le hx3, fjDual_of_mem hy1 hy2]
    nlinarith [sq_nonneg (y - 821 / 1040), hx.2]
  · rw [fjProbCont_of_three_quarters_le hx3, fjProbCont_of_three_quarters_le hy3,
      fjDual_of_three_quarters_le hx3, fjDual_of_three_quarters_le hy3]
    linarith [hx.2, hy.2]

/-- Pointwise dual certificate inequality (II) for `x, y ∈ [0, 1]`. -/
theorem fjDual_ineq_two {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    -fjDual (1 - x) * (1 - x) - fjDual y * y ≤ fjProbCont x * (1 - fjProbCont y) := by
  rcases dicut_region_cases hx with hx0 | ⟨hx1, hx2⟩ | hx3 <;>
    rcases dicut_region_cases hy with hy0 | ⟨hy1, hy2⟩ | hy3
  · rw [fjProbCont_of_le_quarter hx0, fjProbCont_of_le_quarter hy0,
      fjDual_one_sub_of_le_quarter hx0, fjDual_of_le_quarter hy0]
    linarith [hx.1, hy.1]
  · rw [fjProbCont_of_le_quarter hx0, fjProbCont_of_mem hy1 hy2,
      fjDual_one_sub_of_le_quarter hx0, fjDual_of_mem hy1 hy2]
    nlinarith [sq_nonneg (y - 321 / 1040), hx.1]
  · rw [fjProbCont_of_le_quarter hx0, fjProbCont_of_three_quarters_le hy3,
      fjDual_one_sub_of_le_quarter hx0, fjDual_of_three_quarters_le hy3]
    linarith [hx.1, hy.2]
  · rw [fjProbCont_of_mem hx1 hx2, fjProbCont_of_le_quarter hy0,
      fjDual_one_sub_of_mem hx1 hx2, fjDual_of_le_quarter hy0]
    nlinarith [sq_nonneg (x - 219 / 1040), hy.1]
  · rw [fjProbCont_of_mem hx1 hx2, fjProbCont_of_mem hy1 hy2,
      fjDual_one_sub_of_mem hx1 hx2, fjDual_of_mem hy1 hy2]
    nlinarith [sq_nonneg (x - y + 1 / 20), sq_nonneg (x - 19 / 40), sq_nonneg (y - 21 / 40)]
  · rw [fjProbCont_of_mem hx1 hx2, fjProbCont_of_three_quarters_le hy3,
      fjDual_one_sub_of_mem hx1 hx2, fjDual_of_three_quarters_le hy3]
    nlinarith [sq_nonneg (x - 719 / 1040), hy.2]
  · rw [fjProbCont_of_three_quarters_le hx3, fjProbCont_of_le_quarter hy0,
      fjDual_one_sub_of_three_quarters_le hx3, fjDual_of_le_quarter hy0]
    linarith [hx.2, hy.1]
  · rw [fjProbCont_of_three_quarters_le hx3, fjProbCont_of_mem hy1 hy2,
      fjDual_one_sub_of_three_quarters_le hx3, fjDual_of_mem hy1 hy2]
    nlinarith [sq_nonneg (y - 821 / 1040), hx.2]
  · rw [fjProbCont_of_three_quarters_le hx3, fjProbCont_of_three_quarters_le hy3,
      fjDual_one_sub_of_three_quarters_le hx3, fjDual_of_three_quarters_le hy3]
    linarith [hx.2, hy.2]

/-- Pointwise dual certificate inequality (III) for `x, y ∈ [0, 1]`. -/
theorem fjDual_ineq_three {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    fjDual x * (1 - x) + fjDual (1 - y) * y + (4841 / 10000 : ℝ) ≤
      fjProbCont x * (1 - fjProbCont y) := by
  rcases dicut_region_cases hx with hx0 | ⟨hx1, hx2⟩ | hx3 <;>
    rcases dicut_region_cases hy with hy0 | ⟨hy1, hy2⟩ | hy3
  · rw [fjProbCont_of_le_quarter hx0, fjProbCont_of_le_quarter hy0,
      fjDual_of_le_quarter hx0, fjDual_one_sub_of_le_quarter hy0]
    linarith [hx.1, hy.1]
  · rw [fjProbCont_of_le_quarter hx0, fjProbCont_of_mem hy1 hy2,
      fjDual_of_le_quarter hx0, fjDual_one_sub_of_mem hy1 hy2]
    nlinarith [sq_nonneg (y - 199 / 1040), hx.1]
  · rw [fjProbCont_of_le_quarter hx0, fjProbCont_of_three_quarters_le hy3,
      fjDual_of_le_quarter hx0, fjDual_one_sub_of_three_quarters_le hy3]
    linarith [hx.1, hy.2]
  · rw [fjProbCont_of_mem hx1 hx2, fjProbCont_of_le_quarter hy0,
      fjDual_of_mem hx1 hx2, fjDual_one_sub_of_le_quarter hy0]
    nlinarith [sq_nonneg (x - 341 / 1040), hy.1]
  · rw [fjProbCont_of_mem hx1 hx2, fjProbCont_of_mem hy1 hy2,
      fjDual_of_mem hx1 hx2, fjDual_one_sub_of_mem hy1 hy2]
    nlinarith [sq_nonneg (x - y - 71 / 1020),
      sq_nonneg (x - 1091 / 2040), sq_nonneg (y - 949 / 2040)]
  · rw [fjProbCont_of_mem hx1 hx2, fjProbCont_of_three_quarters_le hy3,
      fjDual_of_mem hx1 hx2, fjDual_one_sub_of_three_quarters_le hy3]
    nlinarith [sq_nonneg (x - 841 / 1040), hy.2]
  · rw [fjProbCont_of_three_quarters_le hx3, fjProbCont_of_le_quarter hy0,
      fjDual_of_three_quarters_le hx3, fjDual_one_sub_of_le_quarter hy0]
    linarith [hx.2, hy.1]
  · rw [fjProbCont_of_three_quarters_le hx3, fjProbCont_of_mem hy1 hy2,
      fjDual_of_three_quarters_le hx3, fjDual_one_sub_of_mem hy1 hy2]
    nlinarith [sq_nonneg (y - 699 / 1040), hx.2]
  · rw [fjProbCont_of_three_quarters_le hx3, fjProbCont_of_three_quarters_le hy3,
      fjDual_of_three_quarters_le hx3, fjDual_one_sub_of_three_quarters_le hy3]
    linarith [hx.2, hy.2]

private lemma sum_map_le_sum_map {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self)
      (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private lemma sum_map_const_mul {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun x ↦ c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma sum_map_split_three {α : Type*} (l : List α) (f g h : α → ℝ) :
    (l.map fun x ↦ f x - g x + h x).sum =
      (l.map f).sum - (l.map g).sum + (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma sum_cut_indicator {V : Type u} (E : List (V × V)) (L : V → Bool) :
    (E.map fun e ↦ if (L e.1 = true ∧ L e.2 = false) then (1 : ℝ) else 0).sum =
      (cutSize E L : ℝ) := by
  induction E with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons, ih, cutSize_cons, Nat.cast_add]
    split_ifs <;> simp [add_comm]

/-- Continuous Feige–Jozeph approximation lower bound: for every finite vertex type `V` and edge
list `E : List (V × V)`, the continuous rounding objective is at least `0.4841 * maxDicutVal E`. -/
theorem feigeJozeph_continuous_lower {V : Type u} [Fintype V] [DecidableEq V]
    (E : List (V × V)) :
    (4841 / 10000 : ℝ) * (maxDicutVal E : ℝ) ≤
      (E.map fun e ↦ fjProbCont (outRatio E e.1) * (1 - fjProbCont (outRatio E e.2))).sum := by
  obtain ⟨L, hL⟩ := exists_cutSize_eq_maxDicutVal E
  let w : V → ℝ := fun v ↦ if L v then fjDual (outRatio E v) else -fjDual (1 - outRatio E v)
  have hpoint : ∀ e : V × V,
      w e.1 * (1 - outRatio E e.1) - w e.2 * outRatio E e.2 +
          (4841 / 10000 : ℝ) * (if (L e.1 = true ∧ L e.2 = false) then 1 else 0) ≤
        fjProbCont (outRatio E e.1) * (1 - fjProbCont (outRatio E e.2)) := by
    intro e
    have hx := outRatio_mem_Icc E e.1
    have hy := outRatio_mem_Icc E e.2
    cases h1 : L e.1 <;> cases h2 : L e.2
    · have hI := fjDual_ineq_one
        (x := 1 - outRatio E e.2) (y := 1 - outRatio E e.1)
        ⟨sub_nonneg.mpr hy.2, by linarith [hy.1]⟩
        ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩
      rw [fjProbCont_one_sub, fjProbCont_one_sub] at hI
      have hsub : 1 - (1 - outRatio E e.2) = outRatio E e.2 := by ring
      rw [hsub] at hI
      simp only [w, h1, h2, Bool.false_eq_true, ↓reduceIte, false_and, mul_zero, add_zero]
      linarith
    · simpa [w, h1, h2] using fjDual_ineq_two hx hy
    · simpa [w, h1, h2] using fjDual_ineq_three hx hy
    · simpa [w, h1, h2] using fjDual_ineq_one hx hy
  have hsum_le :
      (E.map fun e ↦
        w e.1 * (1 - outRatio E e.1) - w e.2 * outRatio E e.2 +
          (4841 / 10000 : ℝ) * (if (L e.1 = true ∧ L e.2 = false) then 1 else 0)).sum ≤
      (E.map fun e ↦ fjProbCont (outRatio E e.1) * (1 - fjProbCont (outRatio E e.2))).sum :=
    sum_map_le_sum_map E _ _ fun e _ ↦ hpoint e
  have hsplit :
      (E.map fun e ↦
        w e.1 * (1 - outRatio E e.1) - w e.2 * outRatio E e.2 +
          (4841 / 10000 : ℝ) * (if (L e.1 = true ∧ L e.2 = false) then 1 else 0)).sum =
      (E.map fun e ↦ w e.1 * (1 - outRatio E e.1)).sum -
        (E.map fun e ↦ w e.2 * outRatio E e.2).sum +
        (4841 / 10000 : ℝ) * (cutSize E L : ℝ) := by
    rw [sum_map_split_three E, sum_map_const_mul E, sum_cut_indicator E L]
  have hcancel :
      (E.map fun e ↦ w e.1 * (1 - outRatio E e.1)).sum -
        (E.map fun e ↦ w e.2 * outRatio E e.2).sum = 0 := by
    rw [sum_map_fst_eq_sum_outDeg E (fun v ↦ w v * (1 - outRatio E v)),
      sum_map_snd_eq_sum_inDeg E (fun v ↦ w v * outRatio E v), ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro v _
    have hbal := one_sub_outRatio_mul_outDeg E v
    calc (outDeg E v : ℝ) * (w v * (1 - outRatio E v)) -
          (inDeg E v : ℝ) * (w v * outRatio E v)
        = w v * ((1 - outRatio E v) * (outDeg E v : ℝ) -
            outRatio E v * (inDeg E v : ℝ)) := by ring
      _ = 0 := by rw [hbal, sub_self, mul_zero]
  rw [hsplit, hcancel, zero_add, hL] at hsum_le
  exact hsum_le

end ContinuousFeigeJozeph

section DiscretizedFeigeJozeph

/-- Number of bias buckets in the explicit Feige–Jozeph discretization (`4003`). -/
def fjBuckets : ℕ := 4003

/-- Explicit bucket count `fjBuckets = 4003`. -/
lemma fjBuckets_eq : fjBuckets = 4003 := by rfl

/-- Explicit Feige–Jozeph approximation constant `4831 / 10000 = 0.4831`. -/
noncomputable def fjAlpha : ℝ := 4831 / 10000

/-- Explicit `4003`-entry threshold vector partitioning `[-1, 1]` at step `1 / 4000` on
`[-1/2, 1/2]`. -/
noncomputable def fjThresholds (i : Fin fjBuckets) : ℝ :=
  if i.val = 0 then -1
  else if i.val = 4002 then 1
  else -1 / 2 + ((i.val : ℝ) - 1) / 4000

/-- Explicit `4003`-entry rounding probability vector matching `fjThresholds`. -/
noncomputable def fjProbs (i : Fin fjBuckets) : ℝ :=
  if i.val = 0 then 0
  else if i.val ≤ 4000 then (2 * ((i.val : ℝ) - 1) + 1) / 8000
  else 1

/-- The explicit threshold vector `fjThresholds` satisfies `IsBiasThresholds`. -/
theorem fjThresholds_isBiasThresholds : IsBiasThresholds fjThresholds := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro i j hij
    have hi : i.val < j.val := hij
    have hj : j.val < 4003 := j.isLt
    dsimp [fjThresholds]
    by_cases hi0 : i.val = 0
    · have hj0 : j.val ≠ 0 := by omega
      by_cases hj4002 : j.val = 4002
      · simp [hi0, hj4002]
      · have hj1 : (1 : ℝ) ≤ j.val := by exact_mod_cast (by omega : 1 ≤ j.val)
        simp [hi0, hj0, hj4002]
        linarith
    · have hj0 : j.val ≠ 0 := by omega
      have hi4002 : i.val ≠ 4002 := by omega
      by_cases hj4002 : j.val = 4002
      · have hi_le : (i.val : ℝ) ≤ 4001 := by exact_mod_cast (by omega : i.val ≤ 4001)
        simp [hi0, hi4002, hj4002]
        linarith
      · simp only [hi0, hi4002, hj0, hj4002, ↓reduceIte]
        have hij_r : (i.val : ℝ) < j.val := by exact_mod_cast hi
        linarith
  · simp [fjThresholds]
  · simp [fjThresholds, fjBuckets]

/-- Every probability in `fjProbs` lies in `[0, 1]`. -/
theorem fjProbs_mem_Icc (i : Fin fjBuckets) : fjProbs i ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [fjProbs]
  by_cases h0 : i.val = 0
  · simp [h0]
  · by_cases h4000 : i.val ≤ 4000
    · have hi1 : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hi2 : (i.val : ℝ) ≤ 4000 := by exact_mod_cast h4000
      simp only [h0, h4000, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · simp [h0, h4000]

/-- The explicit Feige–Jozeph ratio `fjAlpha` lies strictly in `(0.483, 0.4899)`. -/
theorem fjAlpha_mem_Ioo : fjAlpha ∈ Set.Ioo (483 / 1000 : ℝ) (4899 / 10000 : ℝ) := by
  rw [fjAlpha]
  constructor <;> norm_num

private lemma fjThresholds_mid {i : Fin fjBuckets} (h1 : 1 ≤ i.val) (h2 : i.val ≤ 4001) :
    fjThresholds i = -1 / 2 + ((i.val : ℝ) - 1) / 4000 := by
  have hne0 : i.val ≠ 0 := by omega
  have hne4002 : i.val ≠ 4002 := by omega
  simp [fjThresholds, hne0, hne4002]

private lemma fjProbs_abs_sub_fjProbCont_le {b : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    |fjProbs (biasBucket fjThresholds fjThresholds_isBiasThresholds b) -
        fjProbCont ((1 + b) / 2)| ≤ (1 / 8000 : ℝ) := by
  have ht := fjThresholds_isBiasThresholds
  by_cases h1 : b = 1
  · subst h1
    rw [biasBucket_one ht]
    have hp : fjProbs ⟨fjBuckets - 1, by decide⟩ = 1 := by simp [fjProbs, fjBuckets]
    rw [hp, fjProbCont_of_three_quarters_le (by norm_num)]
    norm_num
  · by_cases hhalf_hi : 1 / 2 ≤ b
    · have hb_lt : b < 1 := lt_of_le_of_ne hb.2 h1
      have hlo : fjThresholds ⟨4001, by decide⟩ ≤ b := by
        rw [fjThresholds_mid (by decide) (by decide)]
        norm_num
        linarith
      have hhi : b < fjThresholds ⟨4002, by decide⟩ := by
        have hval : fjThresholds ⟨4002, by decide⟩ = 1 := by simp [fjThresholds]
        linarith
      rw [biasBucket_eq_of_Ico ht (by decide) hlo hhi]
      have hp : fjProbs ⟨4001, by decide⟩ = 1 := by simp [fjProbs]
      rw [hp, fjProbCont_of_three_quarters_le (by linarith)]
      norm_num
    · by_cases hhalf_lo : b < -1 / 2
      · have hlo : fjThresholds ⟨0, by decide⟩ ≤ b := by
          have hval : fjThresholds ⟨0, by decide⟩ = -1 := by simp [fjThresholds]
          linarith [hb.1]
        have hhi : b < fjThresholds ⟨1, by decide⟩ := by
          rw [fjThresholds_mid (by decide) (by decide)]
          norm_num
          linarith
        rw [biasBucket_eq_of_Ico ht (by decide) hlo hhi]
        have hp : fjProbs ⟨0, by decide⟩ = 0 := by simp [fjProbs]
        rw [hp, fjProbCont_of_le_quarter (by linarith)]
        norm_num
      · push Not at hhalf_hi hhalf_lo
        let idx := biasBucket fjThresholds ht b
        rcases biasBucket_spec ht hb with ⟨hsucc, hlo, hhi⟩ | ⟨_, hb1⟩
        · have hne0 : idx.val ≠ 0 := by
            intro hz
            have hidx1 : (⟨idx.val + 1, hsucc⟩ : Fin fjBuckets) = ⟨1, by decide⟩ :=
              Fin.ext (by dsimp; omega)
            have hlt1 : b < fjThresholds ⟨1, by decide⟩ := hidx1 ▸ hhi
            rw [fjThresholds_mid (by decide) (by decide)] at hlt1
            norm_num at hlt1
            linarith
          have hle4000 : idx.val ≤ 4000 := by
            by_contra hgt
            have hge4001 : 4001 ≤ idx.val := by omega
            have hge4001' : (⟨4001, by decide⟩ : Fin fjBuckets) ≤ idx :=
              Fin.le_iff_val_le_val.mpr hge4001
            have ht4001 : fjThresholds ⟨4001, by decide⟩ ≤ fjThresholds idx :=
              ht.strictMono.monotone hge4001'
            rw [fjThresholds_mid (by decide) (by decide)] at ht4001
            norm_num at ht4001
            linarith
          have hidx_pos : 1 ≤ idx.val := Nat.pos_of_ne_zero hne0
          have hidx_le : idx.val ≤ 4001 := Nat.le_trans hle4000 (by norm_num)
          have hsucc_pos : 1 ≤ (⟨idx.val + 1, hsucc⟩ : Fin fjBuckets).val := by
            dsimp; omega
          have hsucc_le : (⟨idx.val + 1, hsucc⟩ : Fin fjBuckets).val ≤ 4001 := by
            dsimp; omega
          have hidx_mid := fjThresholds_mid hidx_pos hidx_le
          have hsucc_mid := fjThresholds_mid (i := ⟨idx.val + 1, hsucc⟩) hsucc_pos hsucc_le
          change fjThresholds idx ≤ b at hlo
          rw [hidx_mid] at hlo
          rw [hsucc_mid] at hhi
          have hp_mid : fjProbs idx = (2 * ((idx.val : ℝ) - 1) + 1) / 8000 := by
            simp [fjProbs, hne0, hle4000]
          have hcont_mid : fjProbCont ((1 + b) / 2) = 2 * ((1 + b) / 2) - 1 / 2 :=
            fjProbCont_of_mem (by linarith) (by linarith)
          rw [hp_mid, hcont_mid]
          push_cast at hhi
          rw [abs_le]
          constructor <;> linarith
        · exact absurd hb1 h1

private lemma prod_one_sub_diff_ge {a a' c c' : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hc' : c' ∈ Set.Icc (0 : ℝ) 1)
    (hda : |a' - a| ≤ 1 / 8000) (hdc : |c' - c| ≤ 1 / 8000) :
    a * (1 - c) - 1 / 4000 ≤ a' * (1 - c') := by
  have h1 : |a' - a| ≤ 1 / 8000 := hda
  have h2 : |c' - c| ≤ 1 / 8000 := hdc
  rw [abs_le] at h1 h2
  have hc0 : 0 ≤ c' := hc'.1
  have hc1 : 0 ≤ 1 - c' := sub_nonneg.mpr hc'.2
  have ha0 : 0 ≤ a := ha.1
  have ha1 : a ≤ 1 := ha.2
  have hid : a' * (1 - c') - a * (1 - c) = (a' - a) * (1 - c') + a * (c - c') := by ring
  nlinarith

/-- Discretized Feige–Jozeph theorem: the explicit `4003`-bucket density-matrix estimator achieves a
two-sided `[4831 / 10000, 1]`-approximation to `maxDicutVal E` for every finite loopless directed
multigraph `E`. -/
theorem feigeJozeph_oblivious_dicut {V : Type u} [Fintype V] [DecidableEq V]
    (E : List (V × V)) (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    fjAlpha * (maxDicutVal E : ℝ) ≤
      (∑ i : Fin fjBuckets, ∑ j : Fin fjBuckets,
        fjProbs i * (1 - fjProbs j) *
          (densityMatrix E fjThresholds fjThresholds_isBiasThresholds i j : ℝ)) ∧
      (∑ i : Fin fjBuckets, ∑ j : Fin fjBuckets,
        fjProbs i * (1 - fjProbs j) *
          (densityMatrix E fjThresholds fjThresholds_isBiasThresholds i j : ℝ)) ≤
        (maxDicutVal E : ℝ) := by
  let ht := fjThresholds_isBiasThresholds
  let pV : V → ℝ := fun v ↦ fjProbs (biasBucket fjThresholds ht (bias E v))
  have hpV : ∀ v : V, pV v ∈ Set.Icc (0 : ℝ) 1 := fun v ↦ fjProbs_mem_Icc _
  rw [sum_p_densityMatrix E fjThresholds ht fjProbs]
  refine ⟨?_, oblivious_sum_le_maxDicutVal E hE pV hpV⟩
  have hpoint : ∀ e ∈ E,
      fjProbCont (outRatio E e.1) * (1 - fjProbCont (outRatio E e.2)) - 1 / 4000 ≤
        pV e.1 * (1 - pV e.2) := by
    intro e he
    have hdeg1 : 0 < totalDeg E e.1 := totalDeg_pos_of_mem_left he
    have hdeg2 : 0 < totalDeg E e.2 := totalDeg_pos_of_mem_right he
    have hr1 : outRatio E e.1 = (1 + bias E e.1) / 2 := outRatio_eq_one_add_bias_div_two hdeg1
    have hr2 : outRatio E e.2 = (1 + bias E e.2) / 2 := outRatio_eq_one_add_bias_div_two hdeg2
    have hda : |pV e.1 - fjProbCont (outRatio E e.1)| ≤ 1 / 8000 := by
      rw [hr1]
      exact fjProbs_abs_sub_fjProbCont_le (bias_mem_Icc E e.1)
    have hdc : |pV e.2 - fjProbCont (outRatio E e.2)| ≤ 1 / 8000 := by
      rw [hr2]
      exact fjProbs_abs_sub_fjProbCont_le (bias_mem_Icc E e.2)
    exact prod_one_sub_diff_ge (fjProbCont_mem_Icc _) (hpV e.2) hda hdc
  have hsum_err :
      (E.map fun e ↦ fjProbCont (outRatio E e.1) * (1 - fjProbCont (outRatio E e.2))).sum -
        (E.length : ℝ) / 4000 ≤
      (E.map fun e ↦ pV e.1 * (1 - pV e.2)).sum := by
    have hle := sum_map_le_sum_map E
      (fun e ↦ fjProbCont (outRatio E e.1) * (1 - fjProbCont (outRatio E e.2)) - 1 / 4000)
      (fun e ↦ pV e.1 * (1 - pV e.2)) hpoint
    have hsub : ∀ (L : List (V × V)) (f : V × V → ℝ),
        (L.map fun e ↦ f e - 1 / 4000).sum = (L.map f).sum - (L.length : ℝ) / 4000 := by
      intro L f
      induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
        push_cast
        ring
    rw [hsub] at hle
    exact hle
  have hcont := feigeJozeph_continuous_lower E
  have hlen := length_div_four_le_maxDicutVal E hE
  rw [fjAlpha]
  linarith

/-- Existential form of the Feige–Jozeph oblivious directed cut approximation theorem. -/
theorem exists_feigeJozeph_oblivious_dicut :
    ∃ (α : ℝ) (ℓ : ℕ) (t : Fin ℓ → ℝ) (ht : IsBiasThresholds t) (p : Fin ℓ → ℝ),
      α ∈ Set.Ioo (483 / 1000 : ℝ) (4899 / 10000 : ℝ) ∧
        (∀ i : Fin ℓ, p i ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ {V : Type u} [Fintype V] [DecidableEq V] (E : List (V × V)),
          (∀ e ∈ E, e.1 ≠ e.2) →
          α * (maxDicutVal E : ℝ) ≤
            (∑ i : Fin ℓ, ∑ j : Fin ℓ, p i * (1 - p j) * (densityMatrix E t ht i j : ℝ)) ∧
          (∑ i : Fin ℓ, ∑ j : Fin ℓ, p i * (1 - p j) * (densityMatrix E t ht i j : ℝ)) ≤
            (maxDicutVal E : ℝ) :=
  ⟨fjAlpha, fjBuckets, fjThresholds, fjThresholds_isBiasThresholds, fjProbs,
    fjAlpha_mem_Ioo, fjProbs_mem_Icc, fun E hE ↦ feigeJozeph_oblivious_dicut E hE⟩

end DiscretizedFeigeJozeph

section Witnesses

private def directedCycle3Edges : List (Fin 3 × Fin 3) :=
  [(0, 1), (1, 2), (2, 0)]

private theorem directedCycle3Edges_loopless :
    ∀ e ∈ directedCycle3Edges, e.1 ≠ e.2 := by
  decide

private theorem directedCycle3Edges_bias (v : Fin 3) :
    bias directedCycle3Edges v = 0 := by
  have hout : outDeg directedCycle3Edges v = 1 := by
    fin_cases v <;> decide
  have hin : inDeg directedCycle3Edges v = 1 := by
    fin_cases v <;> decide
  rw [bias_eq_div, hout, hin]
  norm_num

private theorem directedCycle3Edges_outRatio (v : Fin 3) :
    outRatio directedCycle3Edges v = 1 / 2 := by
  have hout : outDeg directedCycle3Edges v = 1 := by
    fin_cases v <;> decide
  have hin : inDeg directedCycle3Edges v = 1 := by
    fin_cases v <;> decide
  rw [outRatio_def, hout, hin]
  norm_num

private theorem directedCycle3Edges_maxDicutVal :
    maxDicutVal directedCycle3Edges = 1 := by
  apply le_antisymm
  · rw [maxDicutVal_eq_sup]
    apply Finset.sup_le
    intro L _
    have hL : cutSize directedCycle3Edges L ≤ 1 := by
      revert L
      decide
    exact hL
  · have hcut : cutSize directedCycle3Edges (fun v ↦ v == 0) = 1 := by decide
    simpa [hcut] using cutSize_le_maxDicutVal directedCycle3Edges (fun v ↦ v == 0)

private theorem directedCycle3Edges_continuous_estimate :
    (directedCycle3Edges.map fun e ↦
      fjProbCont (outRatio directedCycle3Edges e.1) *
        (1 - fjProbCont (outRatio directedCycle3Edges e.2))).sum = 3 / 4 := by
  have hr : ∀ v : Fin 3, fjProbCont (outRatio directedCycle3Edges v) = 1 / 2 := by
    intro v
    rw [directedCycle3Edges_outRatio v, fjProbCont_of_mem (by norm_num) (by norm_num)]
    norm_num
  have hsum :
      (directedCycle3Edges.map fun e ↦
        fjProbCont (outRatio directedCycle3Edges e.1) *
          (1 - fjProbCont (outRatio directedCycle3Edges e.2))).sum =
      (directedCycle3Edges.map fun _ ↦ (1 / 2 : ℝ) * (1 - 1 / 2)).sum := by
    congr 1
    exact List.map_congr_left fun e _ ↦ by rw [hr e.1, hr e.2]
  rw [hsum]
  simp only [directedCycle3Edges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

private theorem directedCycle3Edges_discrete_estimate :
    (∑ i : Fin fjBuckets, ∑ j : Fin fjBuckets,
      fjProbs i * (1 - fjProbs j) *
        (densityMatrix directedCycle3Edges fjThresholds
          fjThresholds_isBiasThresholds i j : ℝ)) = 47999997 / 64000000 ∧
      fjAlpha * (maxDicutVal directedCycle3Edges : ℝ) ≤ 47999997 / 64000000 ∧
      (47999997 / 64000000 : ℝ) ≤ (maxDicutVal directedCycle3Edges : ℝ) := by
  have ht := fjThresholds_isBiasThresholds
  have hlo : fjThresholds ⟨2001, by decide⟩ ≤ (0 : ℝ) := by
    rw [fjThresholds_mid (by decide) (by decide)]
    norm_num
  have hhi : (0 : ℝ) < fjThresholds ⟨2002, by decide⟩ := by
    rw [fjThresholds_mid (by decide) (by decide)]
    norm_num
  have hbuck : biasBucket fjThresholds ht 0 = ⟨2001, by decide⟩ :=
    biasBucket_eq_of_Ico ht (by decide) hlo hhi
  have hp2001 : fjProbs ⟨2001, by decide⟩ = 4001 / 8000 := by
    simp only [fjProbs]
    norm_num
  have hsum :
      (∑ i : Fin fjBuckets, ∑ j : Fin fjBuckets,
        fjProbs i * (1 - fjProbs j) *
          (densityMatrix directedCycle3Edges fjThresholds ht i j : ℝ)) =
        47999997 / 64000000 := by
    rw [sum_p_densityMatrix directedCycle3Edges fjThresholds ht fjProbs]
    have hmap :
        (directedCycle3Edges.map fun e ↦
          fjProbs (biasBucket fjThresholds ht (bias directedCycle3Edges e.1)) *
            (1 - fjProbs (biasBucket fjThresholds ht (bias directedCycle3Edges e.2)))).sum =
        (directedCycle3Edges.map fun _ ↦ (4001 / 8000 : ℝ) * (1 - 4001 / 8000)).sum :=
      congrArg List.sum <| List.map_congr_left fun e _ ↦ by
        rw [directedCycle3Edges_bias e.1, directedCycle3Edges_bias e.2, hbuck, hp2001]
    rw [hmap]
    simp only [directedCycle3Edges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
  refine ⟨hsum, ?_, ?_⟩
  · rw [directedCycle3Edges_maxDicutVal, fjAlpha]
    norm_num
  · rw [directedCycle3Edges_maxDicutVal]
    norm_num

private theorem selfLoopEdge_maxDicutVal_zero :
    maxDicutVal ([(0, 0)] : List (Fin 1 × Fin 1)) = 0 := by
  rw [maxDicutVal_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro L _
  have hL : cutSize ([(0, 0)] : List (Fin 1 × Fin 1)) L ≤ 0 := by
    revert L
    decide
  exact hL

private theorem selfLoopEdge_oblivious_sum_gt :
    (maxDicutVal ([(0, 0)] : List (Fin 1 × Fin 1)) : ℝ) <
      (([(0, 0)] : List (Fin 1 × Fin 1)).map fun _ ↦ (1 / 2 : ℝ) * (1 - 1 / 2)).sum := by
  rw [selfLoopEdge_maxDicutVal_zero]
  norm_num

end Witnesses

end PaperLib.Dicut
