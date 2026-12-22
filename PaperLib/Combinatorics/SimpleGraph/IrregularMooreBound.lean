/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Combinatorics.SimpleGraph.MooreBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Irregular Moore Bounds for Average Degree

This module proves the **Alon–Hoory–Linial irregular Moore bound** strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) for finite simple graphs `G : SimpleGraph V`
of average degree `G.averageDegree ≥ 2`, replacing the minimum-degree parameter of the classical
Moore lower bound (`SimpleGraph.mooreBoundOdd_le_card`, `SimpleGraph.mooreBoundEven_le_card`) by
the real average degree `G.averageDegree`, together with the exponential girth lower bound
`2 * (G.averageDegree - 2) ^ ((G.girth : ℝ) / 2 - 2) ≤ Fintype.card V` for `2 < G.averageDegree`.

## Main definitions

* `PaperLib.SimpleGraph.irregularMooreBoundOdd`: real-degree odd Moore function
  $1 + d \sum_{k=0}^{t-1} (d - 1)^k$.
* `PaperLib.SimpleGraph.irregularMooreBoundEven`: real-degree even Moore function
  $2 \sum_{k=0}^{t-1} (d - 1)^k$.

## Main results

* `PaperLib.SimpleGraph.irregularMooreBoundOdd_mono`,
  `PaperLib.SimpleGraph.irregularMooreBoundEven_mono`,
  `PaperLib.SimpleGraph.cast_mooreBoundOdd`, `PaperLib.SimpleGraph.cast_mooreBoundEven`:
  monotonicity on `1 ≤ d` and integer-degree cast compatibility with classical Moore functions.
* `PaperLib.SimpleGraph.irregularMooreBoundOdd_le_card`: for `[Nonempty V]`,
  `2 ≤ G.averageDegree`, and `(2 * t + 1 : ℕ∞) ≤ G.egirth`,
  `irregularMooreBoundOdd G.averageDegree t ≤ Fintype.card V`.
* `PaperLib.SimpleGraph.irregularMooreBoundEven_le_card`: for `[Nonempty V]`, `1 ≤ t`,
  `2 ≤ G.averageDegree`, and `(2 * t : ℕ∞) ≤ G.egirth`,
  `irregularMooreBoundEven G.averageDegree t ≤ Fintype.card V`.
* `PaperLib.SimpleGraph.nonempty_of_two_lt_averageDegree`,
  `PaperLib.SimpleGraph.not_isAcyclic_of_two_le_averageDegree`,
  `PaperLib.SimpleGraph.three_le_girth_of_two_lt_averageDegree`,
  `PaperLib.SimpleGraph.natCast_girth_eq_egirth_of_two_lt_averageDegree`,
  `PaperLib.SimpleGraph.two_mul_averageDegree_sub_two_rpow_le_card`: every finite simple graph
  with `2 < G.averageDegree` is nonempty and non-acyclic, has finite girth `3 ≤ G.girth`, and
  satisfies `2 * (G.averageDegree - 2) ^ ((G.girth : ℝ) / 2 - 2) ≤ Fintype.card V`.

## References

* N. Alon, S. Hoory, and N. Linial, *The Moore bound for irregular graphs* (2002), Combinatorica
  22(1), 73–77, doi:10.1007/s00493-002-0052-8.
* Eldon Chung, Kasper Green Larsen, *Stronger 3SUM-Indexing Lower Bounds*, arXiv:2203.09334
  (2022) (source licensed under CC BY 4.0).

## Tags

Moore bound, irregular graph, average degree, girth, non-backtracking walk
-/

public section

open scoped BigOperators Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Real-Degree Moore Functions and Integer-Degree Bridges -/

section IrregularMooreFunctions

/-- The real-degree odd-girth Moore function
$M_{\mathrm{odd}}^{\mathbb{R}}(d, t) = 1 + d \sum_{k=0}^{t-1} (d - 1)^k$. -/
@[expose] def irregularMooreBoundOdd (d : ℝ) (t : ℕ) : ℝ :=
  1 + d * ∑ k ∈ Finset.range t, (d - 1) ^ k

/-- The real-degree even-girth Moore function
$M_{\mathrm{even}}^{\mathbb{R}}(d, t) = 2 \sum_{k=0}^{t-1} (d - 1)^k$. -/
@[expose] def irregularMooreBoundEven (d : ℝ) (t : ℕ) : ℝ :=
  2 * ∑ k ∈ Finset.range t, (d - 1) ^ k

@[simp, grind =]
theorem irregularMooreBoundOdd_zero_right (d : ℝ) : irregularMooreBoundOdd d 0 = 1 := by
  simp [irregularMooreBoundOdd]

@[simp, grind =]
theorem irregularMooreBoundOdd_zero_left (t : ℕ) : irregularMooreBoundOdd 0 t = 1 := by
  simp [irregularMooreBoundOdd]

/-- Step recurrence for `PaperLib.SimpleGraph.irregularMooreBoundOdd`. -/
theorem irregularMooreBoundOdd_succ (d : ℝ) (t : ℕ) :
    irregularMooreBoundOdd d (t + 1) = irregularMooreBoundOdd d t + d * (d - 1) ^ t := by
  rw [irregularMooreBoundOdd, irregularMooreBoundOdd, Finset.sum_range_succ]
  ring

@[simp, grind =]
theorem irregularMooreBoundOdd_one_right (d : ℝ) : irregularMooreBoundOdd d 1 = 1 + d := by
  simp [irregularMooreBoundOdd]

/-- For `1 ≤ d`, `PaperLib.SimpleGraph.irregularMooreBoundOdd d t` is strictly positive. -/
theorem irregularMooreBoundOdd_pos {d : ℝ} (hd : 1 ≤ d) (t : ℕ) :
    0 < irregularMooreBoundOdd d t := by
  rw [irregularMooreBoundOdd]
  have hsum : 0 ≤ ∑ k ∈ Finset.range t, (d - 1) ^ k :=
    Finset.sum_nonneg fun k _ ↦ pow_nonneg (by linarith) k
  have hmul : 0 ≤ d * ∑ k ∈ Finset.range t, (d - 1) ^ k :=
    mul_nonneg (by linarith) hsum
  linarith

@[simp, grind =]
theorem irregularMooreBoundEven_zero_right (d : ℝ) : irregularMooreBoundEven d 0 = 0 := by
  simp [irregularMooreBoundEven]

/-- Step recurrence for `PaperLib.SimpleGraph.irregularMooreBoundEven`. -/
theorem irregularMooreBoundEven_succ (d : ℝ) (t : ℕ) :
    irregularMooreBoundEven d (t + 1) = irregularMooreBoundEven d t + 2 * (d - 1) ^ t := by
  rw [irregularMooreBoundEven, irregularMooreBoundEven, Finset.sum_range_succ, mul_add]

@[simp, grind =]
theorem irregularMooreBoundEven_one_right (d : ℝ) : irregularMooreBoundEven d 1 = 2 := by
  simp [irregularMooreBoundEven]

/-- For `1 ≤ d`, `PaperLib.SimpleGraph.irregularMooreBoundEven d t` is nonnegative. -/
theorem irregularMooreBoundEven_nonneg {d : ℝ} (hd : 1 ≤ d) (t : ℕ) :
    0 ≤ irregularMooreBoundEven d t := by
  rw [irregularMooreBoundEven]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ pow_nonneg (by linarith) k)

/-- Monotonicity of `PaperLib.SimpleGraph.irregularMooreBoundOdd` on `1 ≤ d₁ ≤ d₂` and
`t₁ ≤ t₂`. -/
theorem irregularMooreBoundOdd_mono {d₁ d₂ : ℝ} {t₁ t₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd : d₁ ≤ d₂)
    (ht : t₁ ≤ t₂) : irregularMooreBoundOdd d₁ t₁ ≤ irregularMooreBoundOdd d₂ t₂ := by
  rw [irregularMooreBoundOdd, irregularMooreBoundOdd]
  have hsub₁ : 0 ≤ d₁ - 1 := by linarith
  have hsub₂ : 0 ≤ d₂ - 1 := by linarith
  have hsum : ∑ k ∈ Finset.range t₁, (d₁ - 1) ^ k ≤ ∑ k ∈ Finset.range t₂, (d₂ - 1) ^ k := by
    calc ∑ k ∈ Finset.range t₁, (d₁ - 1) ^ k
      _ ≤ ∑ k ∈ Finset.range t₁, (d₂ - 1) ^ k :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ hsub₁ (by linarith) k
      _ ≤ ∑ k ∈ Finset.range t₂, (d₂ - 1) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
            fun k _ _ ↦ pow_nonneg hsub₂ k
  have hmul : d₁ * ∑ k ∈ Finset.range t₁, (d₁ - 1) ^ k ≤
      d₂ * ∑ k ∈ Finset.range t₂, (d₂ - 1) ^ k :=
    mul_le_mul hd hsum (Finset.sum_nonneg fun k _ ↦ pow_nonneg hsub₁ k) (by linarith)
  linarith

/-- Monotonicity of `PaperLib.SimpleGraph.irregularMooreBoundEven` on `1 ≤ d₁ ≤ d₂` and
`t₁ ≤ t₂`. -/
theorem irregularMooreBoundEven_mono {d₁ d₂ : ℝ} {t₁ t₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd : d₁ ≤ d₂)
    (ht : t₁ ≤ t₂) : irregularMooreBoundEven d₁ t₁ ≤ irregularMooreBoundEven d₂ t₂ := by
  rw [irregularMooreBoundEven, irregularMooreBoundEven]
  have hsub₁ : 0 ≤ d₁ - 1 := by linarith
  have hsub₂ : 0 ≤ d₂ - 1 := by linarith
  have hsum : ∑ k ∈ Finset.range t₁, (d₁ - 1) ^ k ≤ ∑ k ∈ Finset.range t₂, (d₂ - 1) ^ k := by
    calc ∑ k ∈ Finset.range t₁, (d₁ - 1) ^ k
      _ ≤ ∑ k ∈ Finset.range t₁, (d₂ - 1) ^ k :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ hsub₁ (by linarith) k
      _ ≤ ∑ k ∈ Finset.range t₂, (d₂ - 1) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
            fun k _ _ ↦ pow_nonneg hsub₂ k
  linarith

/-- Algebraic relation between `irregularMooreBoundEven` and `irregularMooreBoundOdd` for
`1 ≤ t`. -/
theorem irregularMooreBoundEven_eq_irregularMooreBoundOdd_add_pow (d : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    irregularMooreBoundEven d t = irregularMooreBoundOdd d (t - 1) + (d - 1) ^ (t - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    rw [irregularMooreBoundEven, Finset.sum_range_one]
    simp only [irregularMooreBoundOdd_zero_right, pow_zero]
    ring
  | succ n ih =>
    rw [irregularMooreBoundEven_succ, ih (Nat.succ_pos n), irregularMooreBoundOdd_succ, pow_succ']
    ring

/-- Integer-degree cast compatibility for `SimpleGraph.mooreBoundOdd`. -/
@[simp, norm_cast, grind =]
theorem cast_mooreBoundOdd (d t : ℕ) :
    (mooreBoundOdd d t : ℝ) = irregularMooreBoundOdd (d : ℝ) t := by
  rcases d with _ | d
  · simp
  · induction t with
    | zero => simp
    | succ t ih =>
      rw [mooreBoundOdd_succ, irregularMooreBoundOdd_succ, Nat.cast_add, ih]
      push_cast
      ring

/-- Integer-degree cast compatibility for `SimpleGraph.mooreBoundEven` when `1 ≤ d` (guarding
truncated subtraction `0 - 1 = 0` in `ℕ`). -/
theorem cast_mooreBoundEven {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    (mooreBoundEven d t : ℝ) = irregularMooreBoundEven (d : ℝ) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [mooreBoundEven_succ, irregularMooreBoundEven_succ, Nat.cast_add, ih]
    push_cast
    rw [Nat.cast_sub hd, Nat.cast_one]

end IrregularMooreFunctions

/-! ### 2. Convexity, Non-Backtracking Random Walks, and the Alon–Hoory–Linial Theorem -/

section AlonHooryLinial

/-- Convexity of $x \mapsto x \log(x - 1)$ on $[2, \infty)$, with second derivative
$(x - 2) / (x - 1)^2 \ge 0$ on $(2, \infty)$. -/
private lemma convexOn_mul_log_sub_one :
    ConvexOn ℝ (Set.Ici 2) (fun x : ℝ ↦ x * Real.log (x - 1)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 2)
    (f' := fun x : ℝ ↦ Real.log (x - 1) + 1 + (x - 1)⁻¹)
    (f'' := fun x : ℝ ↦ (x - 2) / (x - 1) ^ 2) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Set.mem_Ici] at hx
    exact (continuousAt_id.mul
      ((continuousAt_id.sub continuousAt_const).log (by simp; linarith))).continuousWithinAt
  · rw [interior_Ici]
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hx1 : x - 1 ≠ 0 := by linarith
    have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id' x
    have hsub : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := by simpa using hid.sub_const 1
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (y - 1)) (1 / (x - 1)) x := hsub.log hx1
    have hmul : HasDerivAt (fun y : ℝ ↦ y * Real.log (y - 1))
        (Real.log (x - 1) + 1 + (x - 1)⁻¹) x := by
      convert hid.mul hlog using 1
      field_simp [hx1]
      ring
    exact hmul.hasDerivWithinAt
  · rw [interior_Ici]
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hx1 : x - 1 ≠ 0 := by linarith
    have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id' x
    have hsub : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := by simpa using hid.sub_const 1
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (y - 1)) (1 / (x - 1)) x := hsub.log hx1
    have hinv : HasDerivAt (fun y : ℝ ↦ (y - 1)⁻¹) (-1 / (x - 1) ^ 2) x := hsub.inv hx1
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.log (y - 1) + 1 + (y - 1)⁻¹)
        ((x - 2) / (x - 1) ^ 2) x := by
      convert (hlog.add_const (1 : ℝ)).add hinv using 1
      field_simp [hx1]
      ring
    exact hd2.hasDerivWithinAt
  · rw [interior_Ici]
    intro x hx
    simp only [Set.mem_Ioi] at hx
    exact div_nonneg (by linarith) (sq_nonneg _)

section NBWalks

variable {V : Type*}

private abbrev NBWalk (G : SimpleGraph V) (ℓ : ℕ) : Type _ :=
  {f : Fin (ℓ + 1) → G.Dart //
    ∀ i : Fin ℓ, (f i.succ).fst = (f i.castSucc).snd ∧ (f i.succ).snd ≠ (f i.castSucc).fst}

private abbrev nbPrefix {G : SimpleGraph V} {ℓ : ℕ} (f : NBWalk G (ℓ + 1)) : NBWalk G ℓ :=
  ⟨fun i ↦ f.val i.castSucc, fun i ↦ by
    have h := f.property i.castSucc
    rwa [Fin.succ_castSucc] at h⟩

private abbrev nbTail {G : SimpleGraph V} {ℓ : ℕ} (f : NBWalk G (ℓ + 1)) : NBWalk G ℓ :=
  ⟨fun i ↦ f.val i.succ, fun i ↦ by
    have h := f.property i.succ
    rwa [← Fin.succ_castSucc] at h⟩

private def nbSnoc {G : SimpleGraph V} {ℓ : ℕ} (f' : NBWalk G ℓ)
    (b : {b : G.Dart // b.fst = (f'.val (Fin.last ℓ)).snd ∧ b.snd ≠ (f'.val (Fin.last ℓ)).fst}) :
    NBWalk G (ℓ + 1) :=
  ⟨Fin.snoc f'.val b.val, fun i ↦ by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact f'.property k
    · simpa [Fin.snoc_last, Fin.snoc_castSucc] using b.property⟩

private def nbStepEquiv (G : SimpleGraph V) (ℓ : ℕ) :
    NBWalk G (ℓ + 1) ≃
      Σ f' : NBWalk G ℓ,
        {b : G.Dart // b.fst = (f'.val (Fin.last ℓ)).snd ∧ b.snd ≠ (f'.val (Fin.last ℓ)).fst} where
  toFun f := ⟨nbPrefix f, ⟨f.val (Fin.last (ℓ + 1)), f.property (Fin.last ℓ)⟩⟩
  invFun p := nbSnoc p.1 p.2
  left_inv f := Subtype.ext <| funext fun i ↦ by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl <;> simp [nbSnoc]
  right_inv := by
    rintro ⟨f', b⟩
    have hpre : nbPrefix (nbSnoc f' b) = f' :=
      Subtype.ext <| funext fun i ↦ by simp [nbSnoc]
    have hlast : (nbSnoc f' b).val (Fin.last (ℓ + 1)) = b.val := by simp [nbSnoc]
    refine Sigma.ext hpre ?_
    exact (Subtype.heq_iff_coe_eq fun d ↦ by simp [nbSnoc]).mpr hlast

@[simp]
private lemma nbStepEquiv_symm_castSucc {G : SimpleGraph V} {ℓ : ℕ} (f' : NBWalk G ℓ)
    (b : {b : G.Dart // b.fst = (f'.val (Fin.last ℓ)).snd ∧ b.snd ≠ (f'.val (Fin.last ℓ)).fst})
    (k : Fin (ℓ + 1)) :
    ((nbStepEquiv G ℓ).symm ⟨f', b⟩).val k.castSucc = f'.val k := by
  simp [nbStepEquiv, nbSnoc]

@[simp]
private lemma nbStepEquiv_symm_last {G : SimpleGraph V} {ℓ : ℕ} (f' : NBWalk G ℓ)
    (b : {b : G.Dart // b.fst = (f'.val (Fin.last ℓ)).snd ∧ b.snd ≠ (f'.val (Fin.last ℓ)).fst}) :
    ((nbStepEquiv G ℓ).symm ⟨f', b⟩).val (Fin.last (ℓ + 1)) = b.val := by
  simp [nbStepEquiv, nbSnoc]

section WeightedEntropy

private lemma card_dart_fst_snd_ne [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    #(Finset.univ.filter fun b : G.Dart ↦ b.fst = v ∧ b.snd ≠ u) = G.degree v - 1 := by
  have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj.symm
  rw [← G.card_neighborFinset_eq_degree v, ← Finset.card_erase_of_mem hu_mem]
  refine Finset.card_bij (fun b _ ↦ b.snd) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact Finset.mem_erase.mpr ⟨hb.2, (G.mem_neighborFinset v b.snd).mpr (hb.1 ▸ b.adj)⟩
  · intro b₁ hb₁ b₂ hb₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
    exact Dart.ext _ _ (Prod.ext (hb₁.1.trans hb₂.1.symm) h)
  · intro w hw
    obtain ⟨hne, hw_nb⟩ := Finset.mem_erase.mp hw
    exact ⟨⟨(v, w), (G.mem_neighborFinset v w).mp hw_nb⟩, by simp [hne], rfl⟩

private lemma card_dart_snd_fst_ne [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v z : V} (hadj : G.Adj v z) :
    #(Finset.univ.filter fun d : G.Dart ↦ d.snd = v ∧ d.fst ≠ z) = G.degree v - 1 := by
  rw [← card_dart_fst_snd_ne hadj.symm]
  refine Finset.card_bij (fun d _ ↦ d.symm) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact ⟨hd.1, hd.2⟩
  · intro d₁ _ d₂ _ h
    simpa using congrArg Dart.symm h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨b.symm, by simp [hb.1, hb.2], by simp⟩

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private noncomputable def nbWeight {ℓ : ℕ} (f : NBWalk G ℓ) : ℝ :=
  (Fintype.card G.Dart : ℝ)⁻¹ *
    ∏ i : Fin ℓ, (((G.degree (f.val i.castSucc).snd - 1 : ℕ) : ℝ))⁻¹

private lemma nbWeight_step {ℓ : ℕ} (f : NBWalk G (ℓ + 1)) :
    nbWeight f =
      nbWeight (nbPrefix f) *
        (((G.degree ((nbPrefix f).val (Fin.last ℓ)).snd - 1 : ℕ) : ℝ))⁻¹ := by
  simp only [nbWeight, nbPrefix, Fin.prod_univ_castSucc]
  ring

private lemma card_dart_pos_of_two_le_degree [Nonempty V] (hmin : ∀ v : V, 2 ≤ G.degree v) :
    0 < Fintype.card G.Dart := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hv₀ := hmin v₀
  rw [G.dart_card_eq_sum_degrees]
  exact lt_of_lt_of_le (by omega : 0 < G.degree v₀)
    (Finset.single_le_sum (f := fun v : V ↦ G.degree v) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ v₀))

private lemma sum_nbWeight_fiber [DecidableEq V] (hmin : ∀ v : V, 2 ≤ G.degree v) :
    ∀ (ℓ : ℕ) (j : Fin (ℓ + 1)) (a : G.Dart),
      ∑ f ∈ Finset.univ.filter (fun f : NBWalk G ℓ ↦ f.val j = a), nbWeight f =
        (Fintype.card G.Dart : ℝ)⁻¹
  | 0, j, a => by
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    let a₀ : NBWalk G 0 := ⟨fun _ ↦ a, fun i ↦ Fin.elim0 i⟩
    have hfilt : Finset.univ.filter (fun f : NBWalk G 0 ↦ f.val 0 = a) = {a₀} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hf ↦ Subtype.ext <| funext fun i ↦ ?_, fun hf ↦ by subst hf; rfl⟩
      rw [Fin.eq_zero i]
      exact hf
    rw [hfilt, Finset.sum_singleton]
    simp [nbWeight]
  | ℓ + 1, j, a => by
    -- Step 1: Rewrite filtered sum via `nbStepEquiv`.
    rw [Finset.sum_filter]
    let g : NBWalk G (ℓ + 1) → ℝ := fun f ↦ if f.val j = a then nbWeight f else 0
    change ∑ f : NBWalk G (ℓ + 1), g f = (Fintype.card G.Dart : ℝ)⁻¹
    rw [← (nbStepEquiv G ℓ).symm.sum_comp, Fintype.sum_sigma]
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · have hinner : ∀ f' : NBWalk G ℓ,
          (∑ b : {b : G.Dart //
              b.fst = (f'.val (Fin.last ℓ)).snd ∧ b.snd ≠ (f'.val (Fin.last ℓ)).fst},
            g ((nbStepEquiv G ℓ).symm ⟨f', b⟩)) =
            if f'.val j' = a then nbWeight f' else 0 := by
        intro f'
        have hval : ∀ b : {b : G.Dart //
            b.fst = (f'.val (Fin.last ℓ)).snd ∧ b.snd ≠ (f'.val (Fin.last ℓ)).fst},
            g ((nbStepEquiv G ℓ).symm ⟨f', b⟩) =
              if f'.val j' = a then
                nbWeight f' * (((G.degree (f'.val (Fin.last ℓ)).snd - 1 : ℕ) : ℝ))⁻¹
              else 0 := by
          intro b
          have hpre : nbPrefix ((nbStepEquiv G ℓ).symm ⟨f', b⟩) = f' :=
            congrArg Sigma.fst ((nbStepEquiv G ℓ).right_inv ⟨f', b⟩)
          dsimp only [g]
          rw [nbStepEquiv_symm_castSucc, nbWeight_step, hpre]
        simp_rw [hval, Finset.sum_const, Finset.card_univ]
        split_ifs with hfj
        · have hcard : Fintype.card {b : G.Dart //
              b.fst = (f'.val (Fin.last ℓ)).snd ∧ b.snd ≠ (f'.val (Fin.last ℓ)).fst} =
              G.degree (f'.val (Fin.last ℓ)).snd - 1 := by
            rw [Fintype.card_subtype, card_dart_fst_snd_ne (f'.val (Fin.last ℓ)).adj]
          have hdeg_ne : (((G.degree (f'.val (Fin.last ℓ)).snd - 1 : ℕ) : ℝ)) ≠ 0 := by
            have := hmin (f'.val (Fin.last ℓ)).snd
            exact Nat.cast_ne_zero.mpr (by omega)
          rw [hcard, nsmul_eq_mul, mul_comm, mul_assoc, inv_mul_cancel₀ hdeg_ne, mul_one]
        · simp
      simp_rw [hinner]
      have hsum_eq : (∑ f' : NBWalk G ℓ, if f'.val j' = a then nbWeight f' else 0) =
          ∑ f' ∈ Finset.univ.filter (fun f' : NBWalk G ℓ ↦ f'.val j' = a), nbWeight f' := by
        rw [Finset.sum_filter]
      rw [hsum_eq, sum_nbWeight_fiber hmin ℓ j' a]
    · -- Step 2: Case `j = Fin.last (ℓ + 1)` where only `b = a` contributes.
      have hinner : ∀ f' : NBWalk G ℓ,
          (∑ b : {b : G.Dart //
              b.fst = (f'.val (Fin.last ℓ)).snd ∧ b.snd ≠ (f'.val (Fin.last ℓ)).fst},
            g ((nbStepEquiv G ℓ).symm ⟨f', b⟩)) =
            if (f'.val (Fin.last ℓ)).snd = a.fst ∧ (f'.val (Fin.last ℓ)).fst ≠ a.snd then
              nbWeight f' * (((G.degree a.fst - 1 : ℕ) : ℝ))⁻¹
            else 0 := by
        intro f'
        by_cases hcond : (f'.val (Fin.last ℓ)).snd = a.fst ∧ (f'.val (Fin.last ℓ)).fst ≠ a.snd
        · rw [ite_eq_left hcond]
          let b₀ : {b : G.Dart //
              b.fst = (f'.val (Fin.last ℓ)).snd ∧ b.snd ≠ (f'.val (Fin.last ℓ)).fst} :=
            ⟨a, hcond.1.symm, hcond.2.symm⟩
          rw [Fintype.sum_eq_single b₀]
          · have hpre : nbPrefix ((nbStepEquiv G ℓ).symm ⟨f', b₀⟩) = f' :=
              congrArg Sigma.fst ((nbStepEquiv G ℓ).right_inv ⟨f', b₀⟩)
            simp only [g, nbStepEquiv_symm_last, b₀, ↓reduceIte, nbWeight_step, hpre]
            rw [nbStepEquiv_symm_castSucc, hcond.1]
          · intro b hb
            have hb_ne : b.val ≠ a := fun h ↦ hb (Subtype.ext h)
            simp [g, hb_ne]
        · rw [ite_eq_right hcond]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hb_ne : b.val ≠ a := fun h ↦ hcond ⟨(h ▸ b.property.1).symm, (h ▸ b.property.2).symm⟩
          simp [g, hb_ne]
      simp_rw [hinner]
      let S : Finset G.Dart := Finset.univ.filter fun d ↦ d.snd = a.fst ∧ d.fst ≠ a.snd
      have hpart : (∑ f' : NBWalk G ℓ,
            if (f'.val (Fin.last ℓ)).snd = a.fst ∧ (f'.val (Fin.last ℓ)).fst ≠ a.snd then
              nbWeight f' * (((G.degree a.fst - 1 : ℕ) : ℝ))⁻¹
            else 0) =
          ∑ d ∈ S, (∑ f' ∈ Finset.univ.filter (fun f' : NBWalk G ℓ ↦ f'.val (Fin.last ℓ) = d),
            nbWeight f') * (((G.degree a.fst - 1 : ℕ) : ℝ))⁻¹ := by
        rw [← Finset.sum_filter,
          ← Finset.sum_fiberwise_of_maps_to
            (g := fun f' : NBWalk G ℓ ↦ f'.val (Fin.last ℓ)) (t := S)
            (fun f' hf' ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hf' ⊢
              exact hf')]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext f'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hd ⊢
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hd, h⟩⟩
      rw [hpart]
      have hfib : ∀ d ∈ S,
          (∑ f' ∈ Finset.univ.filter (fun f' : NBWalk G ℓ ↦ f'.val (Fin.last ℓ) = d),
            nbWeight f') * (((G.degree a.fst - 1 : ℕ) : ℝ))⁻¹ =
            (Fintype.card G.Dart : ℝ)⁻¹ * (((G.degree a.fst - 1 : ℕ) : ℝ))⁻¹ :=
        fun d _ ↦ by rw [sum_nbWeight_fiber hmin ℓ (Fin.last ℓ) d]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const,
        show #S = G.degree a.fst - 1 from card_dart_snd_fst_ne a.adj, nsmul_eq_mul]
      have hdeg_ne : (((G.degree a.fst - 1 : ℕ) : ℝ)) ≠ 0 := by
        have := hmin a.fst
        exact Nat.cast_ne_zero.mpr (by omega)
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hdeg_ne, mul_one]

private lemma sum_nbWeight_eq_one [Nonempty V] [DecidableEq V] (hmin : ∀ v : V, 2 ≤ G.degree v)
    (ℓ : ℕ) : ∑ f : NBWalk G ℓ, nbWeight f = 1 := by
  have hd_pos := card_dart_pos_of_two_le_degree hmin
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : NBWalk G ℓ ↦ f.val 0)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  simp_rw [sum_nbWeight_fiber hmin ℓ 0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne')

private lemma nbWeight_pos [Nonempty V] (hmin : ∀ v : V, 2 ≤ G.degree v) {ℓ : ℕ}
    (f : NBWalk G ℓ) : 0 < nbWeight f := by
  rw [nbWeight]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (card_dart_pos_of_two_le_degree hmin))) ?_
  refine Finset.prod_pos fun i _ ↦ inv_pos.mpr (Nat.cast_pos.mpr ?_)
  have := hmin (f.val i.castSucc).snd
  omega

private lemma log_inv_nbWeight [Nonempty V] (hmin : ∀ v : V, 2 ≤ G.degree v) {ℓ : ℕ}
    (f : NBWalk G ℓ) :
    Real.log (nbWeight f)⁻¹ =
      Real.log (Fintype.card G.Dart : ℝ) +
        ∑ i : Fin ℓ, Real.log ((G.degree (f.val i.castSucc).snd : ℝ) - 1) := by
  have hd_ne : (Fintype.card G.Dart : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_dart_pos_of_two_le_degree hmin).ne'
  have hprod_ne : (∏ i : Fin ℓ, ((G.degree (f.val i.castSucc).snd - 1 : ℕ) : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr ?_
    have := hmin (f.val i.castSucc).snd
    omega
  have hinv_eq : (nbWeight f)⁻¹ =
      (Fintype.card G.Dart : ℝ) *
        ∏ i : Fin ℓ, ((G.degree (f.val i.castSucc).snd - 1 : ℕ) : ℝ) := by
    rw [nbWeight, mul_inv_rev, inv_inv, Finset.prod_inv_distrib]
    simp only [inv_inv, mul_comm]
  rw [hinv_eq, Real.log_mul hd_ne hprod_ne, Real.log_prod]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : 1 ≤ G.degree (f.val i.castSucc).snd := le_trans (by decide) (hmin _)
    rw [Nat.cast_sub h1, Nat.cast_one]
  · intro i _
    have := hmin (f.val i.castSucc).snd
    exact Nat.cast_ne_zero.mpr (by omega)

private lemma sum_dart_log_snd_eq :
    ∑ a : G.Dart, Real.log ((G.degree a.snd : ℝ) - 1) =
      ∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1) := by
  classical
  let e : G.Dart ≃ G.Dart :=
    { toFun := Dart.symm
      invFun := Dart.symm
      left_inv := Dart.symm_symm
      right_inv := Dart.symm_symm }
  rw [← e.sum_comp]
  change ∑ a : G.Dart, Real.log ((G.degree a.fst : ℝ) - 1) = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hcongr : ∀ a ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
      Real.log ((G.degree a.fst : ℝ) - 1) = Real.log ((G.degree v : ℝ) - 1) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [ha]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, G.dart_fst_fiber_card_eq_degree v,
    nsmul_eq_mul]

private lemma card_mul_averageDegree_mul_pow_le_card_nbWalk [Nonempty V] [DecidableEq V]
    (hmin : ∀ v : V, 2 ≤ G.degree v) (ℓ : ℕ) :
    (Fintype.card V : ℝ) * G.averageDegree * (G.averageDegree - 1) ^ ℓ ≤
      (Fintype.card (NBWalk G ℓ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_ge_two : 2 ≤ G.averageDegree := by
    rw [averageDegree_eq_sum_degrees_div, le_div_iff₀ hn_pos]
    calc 2 * (Fintype.card V : ℝ)
      _ = ∑ _v : V, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ v : V, (G.degree v : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ by exact_mod_cast hmin v
  have hdart_eq : (Fintype.card G.Dart : ℝ) = (Fintype.card V : ℝ) * G.averageDegree := by
    rw [G.dart_card_eq_sum_degrees]
    push_cast
    rw [← G.averageDegree_mul_card_eq_sum_degrees, mul_comm]
  have hdart_pos : (0 : ℝ) < (Fintype.card G.Dart : ℝ) :=
    Nat.cast_pos.mpr (card_dart_pos_of_two_le_degree hmin)
  have : Nonempty (NBWalk G ℓ) := by
    by_contra! hemp
    have : IsEmpty (NBWalk G ℓ) := hemp
    have h0 := sum_nbWeight_eq_one hmin ℓ
    simp at h0
  have hcard_nb_pos : (0 : ℝ) < (Fintype.card (NBWalk G ℓ) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  -- Step 1: Concave Jensen on `Real.log` with weights `nbWeight f` and points `(nbWeight f)⁻¹`.
  have hj_log := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := (Finset.univ : Finset (NBWalk G ℓ)))
    (w := nbWeight)
    (p := fun f ↦ (nbWeight f)⁻¹)
    (fun f _ ↦ (nbWeight_pos hmin f).le)
    (sum_nbWeight_eq_one hmin ℓ)
    (fun f _ ↦ Set.mem_Ioi.mpr (inv_pos.mpr (nbWeight_pos hmin f)))
  have hrhs_log : ∑ f : NBWalk G ℓ, nbWeight f • (nbWeight f)⁻¹ =
      (Fintype.card (NBWalk G ℓ) : ℝ) := by
    have h1 : ∀ f : NBWalk G ℓ, nbWeight f * (nbWeight f)⁻¹ = (1 : ℝ) :=
      fun f ↦ mul_inv_cancel₀ (nbWeight_pos hmin f).ne'
    simp only [smul_eq_mul, h1, Finset.sum_const, Finset.card_univ, nsmul_one]
  rw [hrhs_log] at hj_log
  -- Step 2: Evaluate the entropy sum via uniform step marginals.
  have hlhs_log : ∑ f : NBWalk G ℓ, nbWeight f • Real.log (nbWeight f)⁻¹ =
      Real.log (Fintype.card G.Dart : ℝ) +
        (ℓ : ℝ) * (Fintype.card G.Dart : ℝ)⁻¹ *
          ∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1) := by
    simp_rw [smul_eq_mul, log_inv_nbWeight hmin, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_nbWeight_eq_one hmin ℓ, one_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep_i : ∀ i : Fin ℓ,
        (∑ f : NBWalk G ℓ, nbWeight f * Real.log ((G.degree (f.val i.castSucc).snd : ℝ) - 1)) =
          (Fintype.card G.Dart : ℝ)⁻¹ *
            ∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1) := by
      intro i
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : NBWalk G ℓ ↦ f.val i.castSucc)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      have hfib_i : ∀ a : G.Dart,
          (∑ f ∈ Finset.univ.filter (fun f : NBWalk G ℓ ↦ f.val i.castSucc = a),
            nbWeight f * Real.log ((G.degree (f.val i.castSucc).snd : ℝ) - 1)) =
            (Fintype.card G.Dart : ℝ)⁻¹ * Real.log ((G.degree a.snd : ℝ) - 1) := by
        intro a
        have hcongr : ∀ f ∈ Finset.univ.filter (fun f : NBWalk G ℓ ↦ f.val i.castSucc = a),
            nbWeight f * Real.log ((G.degree (f.val i.castSucc).snd : ℝ) - 1) =
              nbWeight f * Real.log ((G.degree a.snd : ℝ) - 1) := by
          intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
          rw [hf]
        rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul,
          sum_nbWeight_fiber hmin ℓ i.castSucc a]
      simp_rw [hfib_i, ← Finset.mul_sum, sum_dart_log_snd_eq]
    simp_rw [hstep_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc]
    simp only [Finset.mul_sum, mul_assoc]
  rw [hlhs_log] at hj_log
  -- Step 3: Convex Jensen on `x ↦ x * Real.log (x - 1)` over `v : V` with uniform weights `|V|⁻¹`.
  have hj_cvx := convexOn_mul_log_sub_one.map_sum_le
    (t := (Finset.univ : Finset V))
    (w := fun _ ↦ (Fintype.card V : ℝ)⁻¹)
    (p := fun v ↦ (G.degree v : ℝ))
    (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
    (by simp [hn_pos.ne'])
    (fun v _ ↦ Set.mem_Ici.mpr (by exact_mod_cast hmin v))
  have havg_p : ∑ v : V, (Fintype.card V : ℝ)⁻¹ • (G.degree v : ℝ) = G.averageDegree := by
    rw [averageDegree_eq_sum_degrees_div, div_eq_inv_mul, Finset.mul_sum]
    rfl
  have havg_f : ∑ v : V, (Fintype.card V : ℝ)⁻¹ •
        ((G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1)) =
      (Fintype.card V : ℝ)⁻¹ * ∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1) := by
    simp only [smul_eq_mul, ← Finset.mul_sum]
  rw [havg_p, havg_f] at hj_cvx
  have hsum_deg_log :
      (Fintype.card V : ℝ) * G.averageDegree * Real.log (G.averageDegree - 1) ≤
        ∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hj_cvx hn_pos.le
    rw [← mul_assoc (Fintype.card V : ℝ) (Fintype.card V : ℝ)⁻¹,
      mul_inv_cancel₀ hn_pos.ne', one_mul, ← mul_assoc] at hmul
    exact hmul
  -- Step 4: Combine and exponentiate via monotonicity of `Real.log` on `(0, ∞)`.
  have hlog_lhs_le :
      Real.log ((Fintype.card V : ℝ) * G.averageDegree * (G.averageDegree - 1) ^ ℓ) ≤
        Real.log (Fintype.card (NBWalk G ℓ) : ℝ) := by
    have hd1_pos : 0 < G.averageDegree - 1 := by linarith
    have hnd_pos : 0 < (Fintype.card V : ℝ) * G.averageDegree :=
      mul_pos hn_pos (by linarith)
    rw [Real.log_mul hnd_pos.ne' (pow_pos hd1_pos ℓ).ne', Real.log_pow, ← hdart_eq]
    have hscaled :
        (ℓ : ℝ) * Real.log (G.averageDegree - 1) ≤
          (ℓ : ℝ) * (Fintype.card G.Dart : ℝ)⁻¹ *
            ∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1) := by
      have hnonneg : 0 ≤ (ℓ : ℝ) * (Fintype.card G.Dart : ℝ)⁻¹ :=
        mul_nonneg (Nat.cast_nonneg ℓ) (inv_nonneg.mpr hdart_pos.le)
      have hmul := mul_le_mul_of_nonneg_left hsum_deg_log hnonneg
      rwa [← hdart_eq, ← mul_assoc, mul_assoc (ℓ : ℝ), inv_mul_cancel₀ hdart_pos.ne',
        mul_one] at hmul
    linarith
  have hlhs_pos : 0 < (Fintype.card V : ℝ) * G.averageDegree * (G.averageDegree - 1) ^ ℓ :=
    mul_pos (mul_pos hn_pos (by linarith)) (pow_pos (by linarith) ℓ)
  exact (Real.log_le_log_iff hlhs_pos hcard_nb_pos).mp hlog_lhs_le

end WeightedEntropy

/-! #### Conversion of Non-Backtracking Walks to `SimpleGraph.Walk` and Endpoint Injectivity -/

section EndpointInjectivity

variable {G : SimpleGraph V}

private lemma eq_of_isPath_of_length_add_lt_egirth {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (hlen : (p.length + q.length : ℕ∞) < G.egirth) :
    p = q := by
  by_contra hne
  obtain ⟨_, -, -, c, hc, hcl⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have hle : G.egirth ≤ (p.length + q.length : ℕ∞) := by
    calc G.egirth ≤ (c.length : ℕ∞) := hc.egirth_le_length
      _ ≤ ((p.length + q.length : ℕ) : ℕ∞) := Nat.cast_le.mpr hcl
      _ = (p.length : ℕ∞) + q.length := Nat.cast_add _ _
  exact not_lt_of_ge hle hlen

private lemma nbTail_fst_zero {ℓ : ℕ} (f : NBWalk G (ℓ + 1)) :
    ((nbTail f).val 0).fst = (f.val 0).snd :=
  (f.property 0).1

private def nbToWalk : ∀ {ℓ : ℕ} (f : NBWalk G ℓ), G.Walk (f.val 0).fst (f.val (Fin.last ℓ)).snd
  | 0, f => Walk.cons (f.val 0).adj Walk.nil
  | _ + 1, f => Walk.cons (f.val 0).adj ((nbToWalk (nbTail f)).copy (nbTail_fst_zero f) rfl)

private def nbTailWalk : ∀ {ℓ : ℕ} (f : NBWalk G ℓ), G.Walk (f.val 0).snd (f.val (Fin.last ℓ)).snd
  | 0, _ => Walk.nil
  | _ + 1, f => (nbToWalk (nbTail f)).copy (nbTail_fst_zero f) rfl

private lemma nbToWalk_eq_cons_nbTailWalk {ℓ : ℕ} (f : NBWalk G ℓ) :
    nbToWalk f = Walk.cons (f.val 0).adj (nbTailWalk f) := by
  cases ℓ <;> rfl

private lemma darts_nbToWalk : ∀ {ℓ : ℕ} (f : NBWalk G ℓ), (nbToWalk f).darts = List.ofFn f.val
  | 0, f => by simp [nbToWalk]
  | _ + 1, f => by
    rw [nbToWalk, Walk.darts_cons, Walk.darts_copy, darts_nbToWalk (nbTail f),
      List.ofFn_succ (f := f.val)]

private lemma length_nbToWalk {ℓ : ℕ} (f : NBWalk G ℓ) : (nbToWalk f).length = ℓ + 1 := by
  rw [← Walk.length_darts, darts_nbToWalk, List.length_ofFn]

private lemma length_nbTailWalk {ℓ : ℕ} (f : NBWalk G ℓ) : (nbTailWalk f).length = ℓ := by
  have h := length_nbToWalk f
  rw [nbToWalk_eq_cons_nbTailWalk, Walk.length_cons] at h
  omega

private lemma nbWalk_sigma_eq_of_darts_eq {ℓ₁ ℓ₂ : ℕ} {f₁ : NBWalk G ℓ₁} {f₂ : NBWalk G ℓ₂}
    (hd : (nbToWalk f₁).darts = (nbToWalk f₂).darts) :
    (⟨ℓ₁, f₁⟩ : Σ ℓ : ℕ, NBWalk G ℓ) = ⟨ℓ₂, f₂⟩ := by
  rw [darts_nbToWalk, darts_nbToWalk] at hd
  have hlen : ℓ₁ = ℓ₂ := by
    have := congrArg List.length hd
    simp only [List.length_ofFn] at this
    omega
  subst hlen
  exact congrArg (Sigma.mk ℓ₁) (Subtype.ext (List.ofFn_injective hd))

private lemma isPath_nbToWalk : ∀ {ℓ : ℕ} (f : NBWalk G ℓ),
    ((ℓ + 1 : ℕ) : ℕ∞) < G.egirth → (nbToWalk f).IsPath
  | 0, f, _ => by
    simp [nbToWalk, Walk.cons_isPath_iff, (f.val 0).adj.ne]
  | ℓ + 1, f, hg => by
    classical
    rw [nbToWalk]
    have hg_tail : ((ℓ + 1 : ℕ) : ℕ∞) < G.egirth :=
      lt_of_le_of_lt (by exact_mod_cast (by omega : ℓ + 1 ≤ ℓ + 1 + 1)) hg
    set p : G.Walk (f.val 0).snd (f.val (Fin.last (ℓ + 1))).snd :=
      (nbToWalk (nbTail f)).copy (nbTail_fst_zero f) rfl
    have hp : p.IsPath := (Walk.isPath_copy _ _ _).mpr (isPath_nbToWalk (nbTail f) hg_tail)
    refine (Walk.cons_isPath_iff (f.val 0).adj p).mpr ⟨hp, fun hu ↦ ?_⟩
    let r : G.Walk (f.val 0).snd (f.val 0).fst := p.takeUntil (f.val 0).fst hu
    have hr_path : r.IsPath := hp.takeUntil hu
    have hs_not_r : s((f.val 0).fst, (f.val 0).snd) ∉ r.edges := by
      intro he
      obtain ⟨d, hd_mem, hd_edge⟩ := List.mem_map.mp he
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd_mem
      have hrl_darts : r.darts.length = r.length := Walk.length_darts r
      have hk_lt : k < r.length := hrl_darts ▸ hk
      have hfst : (r.darts[k]).fst = r.getVert k :=
        congrArg (fun d : G.Dart ↦ d.fst) (Walk.darts_getElem_eq_getVert k hk)
      have hsnd : (r.darts[k]).snd = r.getVert (k + 1) :=
        congrArg (fun d : G.Dart ↦ d.snd) (Walk.darts_getElem_eq_getVert k hk)
      have h_ends : s(r.getVert k, r.getVert (k + 1)) = s((f.val 0).fst, (f.val 0).snd) := by
        rwa [← hfst, ← hsnd]
      have hr0 : r.getVert 0 = (f.val 0).snd := Walk.getVert_zero r
      have hrL : r.getVert r.length = (f.val 0).fst := Walk.getVert_length r
      rcases Sym2.eq_iff.mp h_ends with ⟨hku, _⟩ | ⟨hkv, hk1u⟩
      · have hk_eq : k = r.length :=
          hr_path.getVert_injOn (Set.mem_ofPred.mpr hk_lt.le)
            (Set.mem_ofPred.mpr (Nat.le_refl r.length)) (hku.trans hrL.symm)
        omega
      · have hk0 : k = 0 :=
          hr_path.getVert_injOn (Set.mem_ofPred.mpr hk_lt.le)
            (Set.mem_ofPred.mpr (Nat.zero_le _)) (hkv.trans hr0.symm)
        subst hk0
        have hp_darts : p.darts = List.ofFn (nbTail f).val := by
          rw [Walk.darts_copy, darts_nbToWalk]
        have hpref : r.darts <+: List.ofFn (nbTail f).val :=
          hp_darts ▸ p.darts_takeUntil_prefix_darts hu
        have hd0 : r.darts[0] = f.val 1 := by
          have := hpref.getElem hk
          simpa [nbTail] using this
        have hsnd1 : (f.val 1).snd = (f.val 0).fst := by
          rw [← hd0, hsnd]
          exact hk1u
        exact (f.property 0).2 hsnd1
    have hc : (Walk.cons (f.val 0).adj r).IsCycle :=
      (Walk.cons_isCycle_iff r (f.val 0).adj).mpr ⟨hr_path, hs_not_r⟩
    have hrl : r.length ≤ ℓ + 1 := by
      calc r.length ≤ p.length := Walk.length_takeUntil_le_length p hu
        _ = (nbToWalk (nbTail f)).length := Walk.length_copy _ _ _
        _ = ℓ + 1 := length_nbToWalk (nbTail f)
    have hcl : ((Walk.cons (f.val 0).adj r).length : ℕ∞) < G.egirth := by
      refine lt_of_le_of_lt ?_ hg
      rw [Walk.length_cons]
      exact_mod_cast (by omega : r.length + 1 ≤ ℓ + 1 + 1)
    exact not_le_of_gt hcl hc.egirth_le_length

private def oddEndpointMap (t : ℕ) :
    V ⊕ (Σ ℓ : Fin t, NBWalk G ℓ.val) → V × V
  | .inl u => (u, u)
  | .inr ⟨ℓ, f⟩ => ((f.val 0).fst, (f.val (Fin.last ℓ.val)).snd)

private lemma oddEndpointMap_injective {t : ℕ} (hg : (2 * t + 1 : ℕ∞) ≤ G.egirth) :
    Function.Injective (oddEndpointMap (G := G) t) := by
  intro x₁ x₂ heq
  rcases x₁ with u₁ | ⟨ℓ₁, f₁⟩ <;> rcases x₂ with u₂ | ⟨ℓ₂, f₂⟩
  · exact congrArg Sum.inl (Prod.mk.inj heq).1
  · exfalso
    obtain ⟨hu, hw⟩ := Prod.mk.inj heq
    have hlt : ((ℓ₂.val + 1 : ℕ) : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      exact_mod_cast (by omega : ℓ₂.val + 1 < 2 * t + 1)
    have hp : ((nbToWalk f₂).copy hu.symm hw.symm).IsPath :=
      (Walk.isPath_copy _ _ _).mpr (isPath_nbToWalk f₂ hlt)
    have hsum : (((nbToWalk f₂).copy hu.symm hw.symm).length +
        (Walk.nil : G.Walk u₁ u₁).length : ℕ∞) < G.egirth := by
      simpa [length_nbToWalk] using hlt
    have hnil := eq_of_isPath_of_length_add_lt_egirth hp Walk.IsPath.nil hsum
    have := congrArg Walk.length hnil
    simp [length_nbToWalk] at this
  · exfalso
    obtain ⟨hu, hw⟩ := Prod.mk.inj heq
    have hlt : ((ℓ₁.val + 1 : ℕ) : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      exact_mod_cast (by omega : ℓ₁.val + 1 < 2 * t + 1)
    have hp : ((nbToWalk f₁).copy hu hw).IsPath :=
      (Walk.isPath_copy _ _ _).mpr (isPath_nbToWalk f₁ hlt)
    have hsum : (((nbToWalk f₁).copy hu hw).length +
        (Walk.nil : G.Walk u₂ u₂).length : ℕ∞) < G.egirth := by
      simpa [length_nbToWalk] using hlt
    have hnil := eq_of_isPath_of_length_add_lt_egirth hp Walk.IsPath.nil hsum
    have := congrArg Walk.length hnil
    simp [length_nbToWalk] at this
  · obtain ⟨hu, hw⟩ := Prod.mk.inj heq
    have hlt₁ : ((ℓ₁.val + 1 : ℕ) : ℕ∞) < G.egirth :=
      lt_of_lt_of_le (by exact_mod_cast (by omega : ℓ₁.val + 1 < 2 * t + 1)) hg
    have hlt₂ : ((ℓ₂.val + 1 : ℕ) : ℕ∞) < G.egirth :=
      lt_of_lt_of_le (by exact_mod_cast (by omega : ℓ₂.val + 1 < 2 * t + 1)) hg
    have hp₁ : (nbToWalk f₁).IsPath := isPath_nbToWalk f₁ hlt₁
    have hp₂ : ((nbToWalk f₂).copy hu.symm hw.symm).IsPath :=
      (Walk.isPath_copy _ _ _).mpr (isPath_nbToWalk f₂ hlt₂)
    have hsum : ((nbToWalk f₁).length +
        ((nbToWalk f₂).copy hu.symm hw.symm).length : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      rw [Walk.length_copy, length_nbToWalk, length_nbToWalk]
      exact_mod_cast (by omega : (ℓ₁.val + 1) + (ℓ₂.val + 1) < 2 * t + 1)
    have hwalk_eq := eq_of_isPath_of_length_add_lt_egirth hp₁ hp₂ hsum
    have hdarts : (nbToWalk f₁).darts = (nbToWalk f₂).darts := by
      simpa using congrArg Walk.darts hwalk_eq
    have hsig := nbWalk_sigma_eq_of_darts_eq hdarts
    have hℓ_val : ℓ₁.val = ℓ₂.val := congrArg Sigma.fst hsig
    have hℓ : ℓ₁ = ℓ₂ := Fin.ext hℓ_val
    cases hℓ
    have hf : f₁ = f₂ := eq_of_heq (Sigma.mk.inj hsig).2
    rw [hf]

private def evenEndpointMap [Fintype V] [DecidableRel G.Adj] (t : ℕ) :
    (Σ ℓ : Fin t, NBWalk G ℓ.val) → G.edgeFinset × V
  | ⟨ℓ, f⟩ => (⟨(f.val 0).edge, G.mem_edgeFinset.mpr (f.val 0).edge_mem⟩, (f.val
      (Fin.last ℓ.val)).snd)

private lemma evenEndpointMap_injective [Fintype V] [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hg : (2 * t : ℕ∞) ≤ G.egirth) :
    Function.Injective (evenEndpointMap (G := G) t) := by
  classical
  rintro ⟨ℓ₁, f₁⟩ ⟨ℓ₂, f₂⟩ heq
  obtain ⟨hedge_sub, hw⟩ := Prod.mk.inj heq
  have hedge : s((f₁.val 0).fst, (f₁.val 0).snd) = s((f₂.val 0).fst, (f₂.val 0).snd) :=
    congrArg Subtype.val hedge_sub
  have hlt₁ : ((ℓ₁.val + 1 : ℕ) : ℕ∞) < G.egirth :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : ℓ₁.val + 1 < 2 * t)) hg
  have hlt₂ : ((ℓ₂.val + 1 : ℕ) : ℕ∞) < G.egirth :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : ℓ₂.val + 1 < 2 * t)) hg
  have hfull₁ : (Walk.cons (f₁.val 0).adj (nbTailWalk f₁)).IsPath :=
    nbToWalk_eq_cons_nbTailWalk f₁ ▸ isPath_nbToWalk f₁ hlt₁
  have hfull₂ : (Walk.cons (f₂.val 0).adj (nbTailWalk f₂)).IsPath :=
    nbToWalk_eq_cons_nbTailWalk f₂ ▸ isPath_nbToWalk f₂ hlt₂
  obtain ⟨hp₁, hu₁_not⟩ := (Walk.cons_isPath_iff _ _).mp hfull₁
  obtain ⟨hp₂, hu₂_not⟩ := (Walk.cons_isPath_iff _ _).mp hfull₂
  rcases Sym2.eq_iff.mp hedge with ⟨hu, hv⟩ | ⟨huv, hvu⟩
  · -- Same oriented initial edge: compare tail paths of sum of lengths `≤ 2t - 2 < 2t`.
    have hp₂' : ((nbTailWalk f₂).copy hv.symm hw.symm).IsPath :=
      (Walk.isPath_copy _ _ _).mpr hp₂
    have hsum : ((nbTailWalk f₁).length +
        ((nbTailWalk f₂).copy hv.symm hw.symm).length : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      rw [Walk.length_copy, length_nbTailWalk, length_nbTailWalk]
      exact_mod_cast (by omega : ℓ₁.val + ℓ₂.val < 2 * t)
    have htail_eq := eq_of_isPath_of_length_add_lt_egirth hp₁ hp₂' hsum
    have hd₀ : f₁.val 0 = f₂.val 0 := Dart.ext _ _ (Prod.ext hu hv)
    have hdarts_tail : (nbTailWalk f₁).darts = (nbTailWalk f₂).darts := by
      simpa using congrArg Walk.darts htail_eq
    have hdarts : (nbToWalk f₁).darts = (nbToWalk f₂).darts := by
      rw [nbToWalk_eq_cons_nbTailWalk, nbToWalk_eq_cons_nbTailWalk, Walk.darts_cons,
        Walk.darts_cons]
      exact List.cons_eq_cons.mpr ⟨hd₀, hdarts_tail⟩
    have hsig := nbWalk_sigma_eq_of_darts_eq hdarts
    have hℓ : ℓ₁ = ℓ₂ := Fin.ext (congrArg Sigma.fst hsig)
    cases hℓ
    rw [eq_of_heq (Sigma.mk.inj hsig).2]
  · -- Opposite orientations of the initial edge: shortcut `p₁.append p₂.reverse` to close a cycle.
    exfalso
    set p₂' : G.Walk (f₁.val 0).fst (f₁.val (Fin.last ℓ₁.val)).snd :=
      (nbTailWalk f₂).copy huv.symm hw.symm
    have hv₁_not_p₂' : (f₁.val 0).snd ∉ p₂'.support := by
      rw [Walk.support_copy]
      exact hvu ▸ hu₂_not
    let q : G.Walk (f₁.val 0).snd (f₁.val 0).fst := (nbTailWalk f₁ |>.append p₂'.reverse).bypass
    have hq_path : q.IsPath := Walk.bypass_isPath _
    have hs_not_q : s((f₁.val 0).fst, (f₁.val 0).snd) ∉ q.edges := by
      intro he
      have he' := Walk.edges_bypass_subset_edges _ he
      rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he'
      rcases he' with he₁ | he₂
      · exact hu₁_not (Walk.fst_mem_support_of_mem_edges _ he₁)
      · exact hv₁_not_p₂' (Walk.snd_mem_support_of_mem_edges _ he₂)
    have hc : (Walk.cons (f₁.val 0).adj q).IsCycle :=
      (Walk.cons_isCycle_iff q (f₁.val 0).adj).mpr ⟨hq_path, hs_not_q⟩
    have hql : q.length ≤ ℓ₁.val + ℓ₂.val := by
      calc q.length ≤ ((nbTailWalk f₁).append p₂'.reverse).length :=
            Walk.length_bypass_le_length _
        _ = (nbTailWalk f₁).length + p₂'.length := by simp
        _ = ℓ₁.val + ℓ₂.val := by simp [p₂', length_nbTailWalk]
    have hcl : ((Walk.cons (f₁.val 0).adj q).length : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      rw [Walk.length_cons]
      exact_mod_cast (by omega : q.length + 1 < 2 * t)
    exact not_le_of_gt hcl hc.egirth_le_length

end EndpointInjectivity

/-! #### Minimum-Degree `≥ 2` Base Case and Pruning Reduction -/

private lemma irregularMooreBoundOdd_le_card_of_minDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hg : (2 * t + 1 : ℕ∞) ≤ G.egirth) :
    irregularMooreBoundOdd G.averageDegree t ≤ (Fintype.card V : ℝ) := by
  classical
  have hinj := oddEndpointMap_injective (G := G) hg
  have hcard_nat := Fintype.card_le_of_injective (oddEndpointMap (G := G) t) hinj
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod] at hcard_nat
  have hcard_real :
      (Fintype.card V : ℝ) + ∑ ℓ : Fin t, (Fintype.card (NBWalk G ℓ.val) : ℝ) ≤
        (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast hcard_nat
  have hsum_ge :
      (Fintype.card V : ℝ) * G.averageDegree *
          ∑ k ∈ Finset.range t, (G.averageDegree - 1) ^ k ≤
        ∑ ℓ : Fin t, (Fintype.card (NBWalk G ℓ.val) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (Fintype.card (NBWalk G k) : ℝ)) t,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ card_mul_averageDegree_mul_pow_le_card_nbWalk hmin k
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul_le :
      (Fintype.card V : ℝ) * irregularMooreBoundOdd G.averageDegree t ≤
        (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
    rw [irregularMooreBoundOdd]
    linarith
  exact le_of_mul_le_mul_left hmul_le hn_pos

private lemma irregularMooreBoundEven_le_card_of_minDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hmin : ∀ v : V, 2 ≤ G.degree v) (hg : (2 * t : ℕ∞) ≤ G.egirth) :
    irregularMooreBoundEven G.averageDegree t ≤ (Fintype.card V : ℝ) := by
  classical
  have hinj := evenEndpointMap_injective (G := G) ht hg
  have hcard_nat := Fintype.card_le_of_injective (evenEndpointMap (G := G) t) hinj
  rw [Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe] at hcard_nat
  have hcard_real :
      ∑ ℓ : Fin t, (Fintype.card (NBWalk G ℓ.val) : ℝ) ≤
        (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast hcard_nat
  have hsum_ge :
      (Fintype.card V : ℝ) * G.averageDegree *
          ∑ k ∈ Finset.range t, (G.averageDegree - 1) ^ k ≤
        ∑ ℓ : Fin t, (Fintype.card (NBWalk G ℓ.val) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (Fintype.card (NBWalk G k) : ℝ)) t,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ card_mul_averageDegree_mul_pow_le_card_nbWalk hmin k
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_ge_two : 2 ≤ G.averageDegree := by
    rw [averageDegree_eq_sum_degrees_div, le_div_iff₀ hn_pos]
    calc 2 * (Fintype.card V : ℝ)
      _ = ∑ _v : V, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ v : V, (G.degree v : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ by exact_mod_cast hmin v
  have h2e := G.averageDegree_mul_card_eq_two_mul_card_edgeFinset
  have hnd_pos : 0 < (Fintype.card V : ℝ) * G.averageDegree :=
    mul_pos hn_pos (by linarith)
  have hmul_le :
      ((Fintype.card V : ℝ) * G.averageDegree) * irregularMooreBoundEven G.averageDegree t ≤
        ((Fintype.card V : ℝ) * G.averageDegree) * (Fintype.card V : ℝ) := by
    rw [irregularMooreBoundEven]
    nlinarith
  exact le_of_mul_le_mul_left hmul_le hnd_pos

private lemma three_le_card_of_card_le_edgeFinset {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm_ge_n : Fintype.card V ≤ #G.edgeFinset) :
    3 ≤ Fintype.card V := by
  classical
  have hchoose := G.card_edgeFinset_le_card_choose_two
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hle := hm_ge_n.trans hchoose
  by_contra! hlt
  rcases (by omega : Fintype.card V = 1 ∨ Fintype.card V = 2) with h1 | h2
  · rw [h1] at hle; norm_num at hle
  · rw [h2] at hle; norm_num at hle

private lemma induce_compl_singleton_pruning {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hd : 2 ≤ G.averageDegree) {v : V}
    (hv : G.degree v ≤ 1) :
    3 ≤ Fintype.card V ∧
      Fintype.card ({v}ᶜ : Set V) = Fintype.card V - 1 ∧
      G.averageDegree ≤ (G.induce ({v}ᶜ : Set V)).averageDegree ∧
      G.egirth ≤ (G.induce ({v}ᶜ : Set V)).egirth := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2e := G.averageDegree_mul_card_eq_two_mul_card_edgeFinset
  have hm_ge_n : Fintype.card V ≤ #G.edgeFinset := by
    have : 2 * (Fintype.card V : ℝ) ≤ 2 * (#G.edgeFinset : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (Fintype.card V : ℝ) ≤ (#G.edgeFinset : ℝ))
  have hn3 : 3 ≤ Fintype.card V := three_le_card_of_card_le_edgeFinset hm_ge_n
  have hcard_compl : Fintype.card ({v}ᶜ : Set V) = Fintype.card V - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase v) (fun x ↦ by simp [and_comm]),
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hedge_compl :
      #(G.induce ({v}ᶜ : Set V)).edgeFinset = #G.edgeFinset - G.degree v := by
    rw [G.card_edgeFinset_induce_compl_singleton v, G.card_edgeFinset_deleteIncidenceSet v]
  refine ⟨hn3, hcard_compl, ?_, IsContained.egirth_le ⟨Copy.induce G ({v}ᶜ : Set V)⟩⟩
  rw [averageDegree_def, averageDegree_def, hcard_compl, hedge_compl]
  have hn1_pos : (0 : ℝ) < ((Fintype.card V - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hn_pos hn1_pos, Nat.cast_sub (by omega : 1 ≤ Fintype.card V),
    Nat.cast_sub (by omega : G.degree v ≤ #G.edgeFinset), Nat.cast_one]
  have hdeg_le : (G.degree v : ℝ) ≤ 1 := by exact_mod_cast hv
  have hm_ge_n_real : (Fintype.card V : ℝ) ≤ (#G.edgeFinset : ℝ) := by exact_mod_cast hm_ge_n
  nlinarith

end NBWalks

/-- **Alon–Hoory–Linial irregular Moore bound (odd girth)**: every nonempty finite simple graph `G`
with `2 ≤ G.averageDegree` and extended girth `(2 * t + 1 : ℕ∞) ≤ G.egirth` satisfies
`irregularMooreBoundOdd G.averageDegree t ≤ Fintype.card V`. -/
theorem irregularMooreBoundOdd_le_card {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} (hd : 2 ≤ G.averageDegree)
    (hg : (2 * t + 1 : ℕ∞) ≤ G.egirth) :
    irregularMooreBoundOdd G.averageDegree t ≤ (Fintype.card V : ℝ) := by
  suffices ∀ (n : ℕ) (W : Type _) [Fintype W] [Nonempty W] (H : SimpleGraph W)
      [DecidableRel H.Adj], Fintype.card W = n → 2 ≤ H.averageDegree →
      (2 * t + 1 : ℕ∞) ≤ H.egirth →
      irregularMooreBoundOdd H.averageDegree t ≤ (Fintype.card W : ℝ) from
    this (Fintype.card V) V G rfl hd hg
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ H _ hcard hdH hgH
    classical
    by_cases hlow : ∃ v : W, H.degree v ≤ 1
    · obtain ⟨v, hv⟩ := hlow
      obtain ⟨hn3, hcard', hd', hg'⟩ := induce_compl_singleton_pruning hdH hv
      have : Nonempty ({v}ᶜ : Set W) := Fintype.card_pos_iff.mp (by omega)
      have hih := ih (n - 1) (by omega) ({v}ᶜ : Set W) (H.induce ({v}ᶜ : Set W))
        (by omega) (hdH.trans hd') (hgH.trans hg')
      calc irregularMooreBoundOdd H.averageDegree t
        _ ≤ irregularMooreBoundOdd (H.induce ({v}ᶜ : Set W)).averageDegree t :=
            irregularMooreBoundOdd_mono (by linarith) hd' le_rfl
        _ ≤ (Fintype.card ({v}ᶜ : Set W) : ℝ) := hih
        _ ≤ (Fintype.card W : ℝ) := by
            exact_mod_cast (by omega : Fintype.card ({v}ᶜ : Set W) ≤ Fintype.card W)
    · push Not at hlow
      exact irregularMooreBoundOdd_le_card_of_minDegree hlow hgH

/-- **Alon–Hoory–Linial irregular Moore bound (even girth)**: every nonempty finite simple graph `G`
with `1 ≤ t`, `2 ≤ G.averageDegree`, and extended girth `(2 * t : ℕ∞) ≤ G.egirth` satisfies
`irregularMooreBoundEven G.averageDegree t ≤ Fintype.card V`. -/
theorem irregularMooreBoundEven_le_card {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (hd : 2 ≤ G.averageDegree)
    (hg : (2 * t : ℕ∞) ≤ G.egirth) :
    irregularMooreBoundEven G.averageDegree t ≤ (Fintype.card V : ℝ) := by
  suffices ∀ (n : ℕ) (W : Type _) [Fintype W] [Nonempty W] (H : SimpleGraph W)
      [DecidableRel H.Adj], Fintype.card W = n → 2 ≤ H.averageDegree →
      (2 * t : ℕ∞) ≤ H.egirth →
      irregularMooreBoundEven H.averageDegree t ≤ (Fintype.card W : ℝ) from
    this (Fintype.card V) V G rfl hd hg
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ H _ hcard hdH hgH
    classical
    by_cases hlow : ∃ v : W, H.degree v ≤ 1
    · obtain ⟨v, hv⟩ := hlow
      obtain ⟨hn3, hcard', hd', hg'⟩ := induce_compl_singleton_pruning hdH hv
      have : Nonempty ({v}ᶜ : Set W) := Fintype.card_pos_iff.mp (by omega)
      have hih := ih (n - 1) (by omega) ({v}ᶜ : Set W) (H.induce ({v}ᶜ : Set W))
        (by omega) (hdH.trans hd') (hgH.trans hg')
      calc irregularMooreBoundEven H.averageDegree t
        _ ≤ irregularMooreBoundEven (H.induce ({v}ᶜ : Set W)).averageDegree t :=
            irregularMooreBoundEven_mono (by linarith) hd' le_rfl
        _ ≤ (Fintype.card ({v}ᶜ : Set W) : ℝ) := hih
        _ ≤ (Fintype.card W : ℝ) := by
            exact_mod_cast (by omega : Fintype.card ({v}ᶜ : Set W) ≤ Fintype.card W)
    · push Not at hlow
      exact irregularMooreBoundEven_le_card_of_minDegree ht hlow hgH

end AlonHooryLinial

/-! ### 3. Exponential Girth Bound for Average Degree Above `2` -/

section ExponentialGirthBound

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Any finite simple graph with `2 < G.averageDegree` has a nonempty vertex type. -/
theorem nonempty_of_two_lt_averageDegree (hd : 2 < G.averageDegree) : Nonempty V := by
  by_contra! hemp
  have : IsEmpty V := hemp
  have h0 := G.averageDegree_eq_zero_of_isEmpty
  linarith

/-- Any nonempty finite simple graph with `2 ≤ G.averageDegree` is not acyclic (`|E(G)| ≥ |V|`). -/
theorem not_isAcyclic_of_two_le_averageDegree [Nonempty V] (hd : 2 ≤ G.averageDegree) :
    ¬ G.IsAcyclic := by
  intro hacyc
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2e := G.averageDegree_mul_card_eq_two_mul_card_edgeFinset
  have hm_ge_n : Fintype.card V ≤ #G.edgeFinset := by
    have : 2 * (Fintype.card V : ℝ) ≤ 2 * (#G.edgeFinset : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (Fintype.card V : ℝ) ≤ (#G.edgeFinset : ℝ))
  have hforest := hacyc.ncard_edgeSet_add_one_le_card
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hforest
  omega

/-- Any finite simple graph with `2 < G.averageDegree` is not acyclic. -/
theorem not_isAcyclic_of_two_lt_averageDegree (hd : 2 < G.averageDegree) : ¬ G.IsAcyclic := by
  have : Nonempty V := nonempty_of_two_lt_averageDegree hd
  exact not_isAcyclic_of_two_le_averageDegree hd.le

/-- Any finite simple graph with `2 < G.averageDegree` has finite girth at least `3`. -/
theorem three_le_girth_of_two_lt_averageDegree (hd : 2 < G.averageDegree) : 3 ≤ G.girth :=
  G.three_le_girth (not_isAcyclic_of_two_lt_averageDegree hd)

/-- For any finite simple graph with `2 < G.averageDegree`, `(G.girth : ℕ∞) = G.egirth`. -/
theorem natCast_girth_eq_egirth_of_two_lt_averageDegree (hd : 2 < G.averageDegree) :
    (G.girth : ℕ∞) = G.egirth :=
  ENat.natCast_toNat (G.egirth_eq_top.not.mpr (not_isAcyclic_of_two_lt_averageDegree hd))

/-- **Exponential girth lower bound for average degree above `2`**: every finite simple graph `G`
with `2 < G.averageDegree` satisfies
`2 * (G.averageDegree - 2) ^ ((G.girth : ℝ) / 2 - 2) ≤ Fintype.card V`. -/
theorem two_mul_averageDegree_sub_two_rpow_le_card (hd : 2 < G.averageDegree) :
    2 * (G.averageDegree - 2) ^ ((G.girth : ℝ) / 2 - 2) ≤ (Fintype.card V : ℝ) := by
  have : Nonempty V := nonempty_of_two_lt_averageDegree hd
  have hr3 : 3 ≤ G.girth := three_le_girth_of_two_lt_averageDegree hd
  have heg : (G.girth : ℕ∞) = G.egirth := natCast_girth_eq_egirth_of_two_lt_averageDegree hd
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2e := G.averageDegree_mul_card_eq_two_mul_card_edgeFinset
  have hm_gt_n : Fintype.card V + 1 ≤ #G.edgeFinset := by
    have : 2 * (Fintype.card V : ℝ) < 2 * (#G.edgeFinset : ℝ) := by nlinarith
    have hlt : Fintype.card V < #G.edgeFinset := by
      exact_mod_cast (by linarith : (Fintype.card V : ℝ) < (#G.edgeFinset : ℝ))
    omega
  have hn4 : 4 ≤ Fintype.card V := by
    classical
    have hchoose := G.card_edgeFinset_le_card_choose_two
    have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
    have hle := hm_gt_n.trans hchoose
    by_contra! hlt
    rcases (by omega : Fintype.card V = 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3) with
      h1 | h2 | h3
    · rw [h1] at hle; norm_num at hle
    · rw [h2] at hle; norm_num at hle
    · rw [h3] at hle; norm_num at hle
  have hn4_real : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn4
  have hd_sub_pos : 0 < G.averageDegree - 2 := by linarith
  rcases eq_or_lt_of_le hr3 with hr_eq3 | hr_gt3
  · -- Case 1: `G.girth = 3`.
    rw [← hr_eq3]
    push_cast
    have hexp : (3 : ℝ) / 2 - 2 = -(1 / 2 : ℝ) := by norm_num
    rw [hexp]
    have hd_lb : 2 / (Fintype.card V : ℝ) ≤ G.averageDegree - 2 := by
      rw [div_le_iff₀ hn_pos]
      have hm_real : (Fintype.card V : ℝ) + 1 ≤ (#G.edgeFinset : ℝ) := by exact_mod_cast hm_gt_n
      nlinarith
    have hlhs_nonneg : 0 ≤ 2 * (G.averageDegree - 2) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hd_sub_pos.le _)
    have hsq_eq : ((G.averageDegree - 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (G.averageDegree - 2)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hd_sub_pos.le,
        show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    have hinv_le : (G.averageDegree - 2)⁻¹ ≤ (Fintype.card V : ℝ) / 2 := by
      have hpos : 0 < 2 / (Fintype.card V : ℝ) := div_pos (by norm_num) hn_pos
      calc (G.averageDegree - 2)⁻¹
        _ ≤ (2 / (Fintype.card V : ℝ))⁻¹ := inv_anti₀ hpos hd_lb
        _ = (Fintype.card V : ℝ) / 2 := inv_div _ _
    have hsq_le :
        (2 * (G.averageDegree - 2) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 := by
      calc (2 * (G.averageDegree - 2) ^ (-(1 / 2 : ℝ))) ^ 2
        _ = 4 * ((G.averageDegree - 2) ^ (-(1 / 2 : ℝ))) ^ 2 := by ring
        _ = 4 * (G.averageDegree - 2)⁻¹ := by rw [hsq_eq]
        _ ≤ 4 * ((Fintype.card V : ℝ) / 2) := by linarith
        _ ≤ (Fintype.card V : ℝ) ^ 2 := by nlinarith
    nlinarith
  · -- Case 2: `4 ≤ G.girth`.
    have hr4 : 4 ≤ G.girth := hr_gt3
    by_cases hd3 : G.averageDegree ≤ 3
    · have hexp_nonneg : 0 ≤ (G.girth : ℝ) / 2 - 2 := by
        have : (4 : ℝ) ≤ (G.girth : ℝ) := by exact_mod_cast hr4
        linarith
      have hrpow_le : (G.averageDegree - 2) ^ ((G.girth : ℝ) / 2 - 2) ≤ 1 :=
        Real.rpow_le_one hd_sub_pos.le (by linarith) hexp_nonneg
      linarith
    · push Not at hd3
      obtain ⟨t, hrt | hrt⟩ : ∃ t : ℕ, G.girth = 2 * t ∨ G.girth = 2 * t + 1 :=
        ⟨G.girth / 2, by omega⟩
      · have ht2 : 2 ≤ t := by omega
        have hg_even : (2 * t : ℕ∞) ≤ G.egirth := by
          rw [← heg, hrt]
          exact_mod_cast le_rfl
        have hmoore := irregularMooreBoundEven_le_card (G := G) (by omega) hd.le hg_even
        have hexp_eq : (G.girth : ℝ) / 2 - 2 = ((t - 2 : ℕ) : ℝ) := by
          rw [hrt, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub ht2, Nat.cast_ofNat]
          ring
        rw [hexp_eq, Real.rpow_natCast]
        have hterm : (G.averageDegree - 2) ^ (t - 2) ≤
            ∑ k ∈ Finset.range t, (G.averageDegree - 1) ^ k := by
          calc (G.averageDegree - 2) ^ (t - 2)
            _ ≤ (G.averageDegree - 1) ^ (t - 2) :=
                pow_le_pow_left₀ hd_sub_pos.le (by linarith) (t - 2)
            _ ≤ ∑ k ∈ Finset.range t, (G.averageDegree - 1) ^ k :=
                Finset.single_le_sum (fun k _ ↦ pow_nonneg (by linarith) k)
                  (Finset.mem_range.mpr (by omega))
        rw [irregularMooreBoundEven] at hmoore
        linarith
      · have ht2 : 2 ≤ t := by omega
        have hg_odd : (2 * t + 1 : ℕ∞) ≤ G.egirth := by
          rw [← heg, hrt]
          exact_mod_cast le_rfl
        have hmoore := irregularMooreBoundOdd_le_card (G := G) hd.le hg_odd
        have hexp_le : (G.girth : ℝ) / 2 - 2 ≤ ((t - 1 : ℕ) : ℝ) := by
          rw [hrt, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
            Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
          linarith
        have hrpow_le : (G.averageDegree - 2) ^ ((G.girth : ℝ) / 2 - 2) ≤
            (G.averageDegree - 2) ^ (t - 1) := by
          calc (G.averageDegree - 2) ^ ((G.girth : ℝ) / 2 - 2)
            _ ≤ (G.averageDegree - 2) ^ (((t - 1 : ℕ) : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
            _ = (G.averageDegree - 2) ^ (t - 1) := Real.rpow_natCast _ _
        have hterm : (G.averageDegree - 2) ^ (t - 1) ≤
            ∑ k ∈ Finset.range t, (G.averageDegree - 1) ^ k := by
          calc (G.averageDegree - 2) ^ (t - 1)
            _ ≤ (G.averageDegree - 1) ^ (t - 1) :=
                pow_le_pow_left₀ hd_sub_pos.le (by linarith) (t - 1)
            _ ≤ ∑ k ∈ Finset.range t, (G.averageDegree - 1) ^ k :=
                Finset.single_le_sum (fun k _ ↦ pow_nonneg (by linarith) k)
                  (Finset.mem_range.mpr (by omega))
        have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range t, (G.averageDegree - 1) ^ k :=
          Finset.sum_nonneg fun k _ ↦ pow_nonneg (by linarith) k
        rw [irregularMooreBoundOdd] at hmoore
        nlinarith

end ExponentialGirthBound

/-! ### 4. Private Irregular Witness $K_{2, 3}$ -/

section IrregularWitness

private theorem degree_completeBipartiteGraph_fin_two_three_inl
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] (i : Fin 2) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).degree (.inl i) = 3 := by
  have h : (completeBipartiteGraph (Fin 2) (Fin 3)).neighborFinset (.inl i) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; cases x <;> simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem degree_completeBipartiteGraph_fin_two_three_inr
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] (j : Fin 3) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).degree (.inr j) = 2 := by
  have h : (completeBipartiteGraph (Fin 2) (Fin 3)).neighborFinset (.inr j) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x; cases x <;> simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem not_exists_isRegularOfDegree_completeBipartiteGraph_fin_two_three
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    ¬ ∃ d : ℕ, (completeBipartiteGraph (Fin 2) (Fin 3)).IsRegularOfDegree d := by
  rintro ⟨d, hreg⟩
  have h3 := (hreg (.inl 0)).symm.trans (degree_completeBipartiteGraph_fin_two_three_inl 0)
  have h2 := (hreg (.inr 0)).symm.trans (degree_completeBipartiteGraph_fin_two_three_inr 0)
  omega

private theorem averageDegree_completeBipartiteGraph_fin_two_three
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 3)).averageDegree = 12 / 5 := by
  rw [averageDegree_eq_sum_degrees_div, Fintype.sum_sum_type]
  simp only [degree_completeBipartiteGraph_fin_two_three_inl,
    degree_completeBipartiteGraph_fin_two_three_inr, Fintype.card_sum, Fintype.card_fin]
  norm_num

private theorem egirth_completeBipartiteGraph_fin_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).egirth = 4 := by
  refine le_antisymm ?_ ?_
  · let w : (completeBipartiteGraph (Fin 2) (Fin 3)).Walk (.inl 0) (.inl 0) :=
      .cons (by simp : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl 0) (.inr 0))
        (.cons (by simp : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inr 0) (.inl 1))
          (.cons (by simp : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl 1) (.inr 1))
            (.cons (by simp : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inr 1) (.inl 0))
              .nil)))
    have hw : w.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · simp [Walk.isPath_def]
      · simp
    exact hw.egirth_le_length
  · rw [le_egirth]
    intro a c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    have hpar : ∀ {u v : Fin 2 ⊕ Fin 3}
        (p : (completeBipartiteGraph (Fin 2) (Fin 3)).Walk u v),
        (u.isLeft == v.isLeft) = decide (p.length % 2 = 0) := by
      intro u v p
      induction p with
      | nil => simp
      | @cons u w v hadj p ih =>
        rw [Walk.length_cons]
        rcases u with u | u <;> rcases w with w | w <;> rcases v with v | v <;>
          simp_all [completeBipartiteGraph_adj] <;> omega
    have heven : c.length % 2 = 0 := by
      have h := hpar c
      simp only [beq_self_eq_true, true_eq_decide_iff] at h
      exact h
    exact_mod_cast (by omega : 4 ≤ c.length)

private theorem girth_completeBipartiteGraph_fin_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).girth = 4 := by
  rw [girth, egirth_completeBipartiteGraph_fin_two_three]
  rfl

private theorem irregularMooreBoundEven_completeBipartiteGraph_fin_two_three
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    (¬ ∃ d : ℕ, (completeBipartiteGraph (Fin 2) (Fin 3)).IsRegularOfDegree d) ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).averageDegree = 12 / 5 ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).girth = 4 ∧
      (mooreBoundEven 2 2 : ℝ) <
        irregularMooreBoundEven (completeBipartiteGraph (Fin 2) (Fin 3)).averageDegree 2 ∧
      irregularMooreBoundEven (completeBipartiteGraph (Fin 2) (Fin 3)).averageDegree 2 <
        (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) := by
  refine ⟨not_exists_isRegularOfDegree_completeBipartiteGraph_fin_two_three,
    averageDegree_completeBipartiteGraph_fin_two_three,
    girth_completeBipartiteGraph_fin_two_three, ?_, ?_⟩
  · rw [cast_mooreBoundEven (by decide), averageDegree_completeBipartiteGraph_fin_two_three,
      irregularMooreBoundEven, irregularMooreBoundEven]
    norm_num [Finset.sum_range_succ]
  · rw [averageDegree_completeBipartiteGraph_fin_two_three, irregularMooreBoundEven,
      Fintype.card_sum, Fintype.card_fin]
    norm_num [Finset.sum_range_succ]

end IrregularWitness

end PaperLib.SimpleGraph
