module

public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.Basic
public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.Sobolev
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Fourier.TorusGaussianWindow
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Hyperbolic Cross Combinatorics, Mixed Sobolev Tails, and Trace Estimates

This module develops combinatorial cardinality bounds for dyadic hyperbolic cross frequency boxes
and octadic hyperbolic shells in `ℤ ^ d`, mixed Sobolev weight lower bounds and tail estimates
outside the hyperbolic cross, and finite-dimensional `L²`-orthonormal trace lower bounds for
trigonometric polynomials on `UnitAddTorus (Fin d)`.

## Main definitions

- `PaperLib.UnitAddTorus.hyperbolicCrossBox`: union of dyadic frequency boxes `mixedFreqBox j`
  with `∑ i, j i ≤ n`.
- `PaperLib.UnitAddTorus.octadicInterval`, `PaperLib.UnitAddTorus.octadicBox`,
  `PaperLib.UnitAddTorus.octadicShellIndices`, `PaperLib.UnitAddTorus.octadicShell`: pairwise
  disjoint octadic intervals `[4 · 8 ^ a, 8 ^ (a + 1))`, their `d`-fold Cartesian boxes, simplex
  shell indices `∑ i, r i = R`, and octadic hyperbolic shells.

## Main results

- `PaperLib.UnitAddTorus.card_hyperbolicCrossBox_le`,
  `PaperLib.UnitAddTorus.exists_hyperbolicCrossBox_param`: cardinality upper bound and parameter
  selection for hyperbolic cross frequency boxes.
- `PaperLib.UnitAddTorus.mixedSobolevWeight_ge_of_prod_canonicalDyadic_ne_zero`,
  `PaperLib.UnitAddTorus.tsum_inv_mixedSobolevWeight_compl_hyperbolicCrossBox_le`: mixed Sobolev
  weight lower bound on canonical dyadic blocks and reciprocal tail sum outside the hyperbolic
  cross.
- `PaperLib.UnitAddTorus.card_octadicShellIndices`, `PaperLib.UnitAddTorus.card_octadicShell`,
  `PaperLib.UnitAddTorus.mixedSobolevWeight_le_on_octadicShell`,
  `PaperLib.UnitAddTorus.exists_octadicShell_param`: exact stars-and-bars shell cardinalities,
  weight upper bounds, and shell parameter selection.
- `PaperLib.UnitAddTorus.exists_block_subspace_eval_ge_sqrt`,
  `PaperLib.UnitAddTorus.exists_subspace_eval_ge_sqrt_finrank`: finite-dimensional
  `L²`-orthonormal trace lower bounds for block-decomposed and global trigonometric polynomial
  subspaces.

## References

* Moritz Moeller, *Gelfand and sampling numbers of weighted Wiener spaces*, arXiv:2611.12558
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ComplexConjugate
open MeasureTheory Filter

namespace PaperLib.UnitAddTorus

open _root_.UnitAddTorus

/-! ### Private combinatorial and analytic helpers -/

private lemma card_sum_eq_finset_aux (m R : ℕ) :
    ((Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.range (R + 1)).filter
      fun r ↦ ∑ i, r i = R).card = Nat.choose (R + m) m := by
  induction m generalizing R with
  | zero =>
    have hEq :
        ((Fintype.piFinset fun _ : Fin 1 ↦ Finset.range (R + 1)).filter
          fun r ↦ ∑ i, r i = R) = {fun _ ↦ R} := by
      ext r
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_one,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ funext fun i ↦ by fin_cases i; exact h,
        fun h ↦ by subst h; exact ⟨fun _ ↦ Nat.lt_succ_self R, rfl⟩⟩
    rw [hEq, Finset.card_singleton, Nat.choose_zero_right]
  | succ m ih =>
    let S : Finset (Fin (m + 2) → ℕ) :=
      (Fintype.piFinset fun _ : Fin (m + 2) ↦ Finset.range (R + 1)).filter
        fun r ↦ ∑ i, r i = R
    let T : ℕ → Finset (Fin (m + 1) → ℕ) := fun b ↦
      (Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.range (b + 1)).filter
        fun r ↦ ∑ i, r i = b
    have hcard : S.card = ∑ b ∈ Finset.range (R + 1), (T b).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun r _ ↦ ⟨R - r (Fin.last (m + 1)), fun i : Fin (m + 1) ↦ r i.castSucc⟩) ?_ ?_ ?_
      · intro r hr
        simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hr
        have hsplit : ∑ i : Fin (m + 1), r i.castSucc + r (Fin.last (m + 1)) = R := by
          simpa [Fin.sum_univ_castSucc] using hr.2
        simp only [Finset.mem_sigma, Finset.mem_range, T, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨by omega, fun i ↦ ?_, by omega⟩
        have hi : r i.castSucc ≤ ∑ j : Fin (m + 1), r j.castSucc :=
          Finset.single_le_sum (f := fun j : Fin (m + 1) ↦ r j.castSucc)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      · intro r₁ hr₁ r₂ hr₂ hEq
        simp only [S, Finset.mem_filter] at hr₁ hr₂
        have hlast_eq : R - r₁ (Fin.last (m + 1)) = R - r₂ (Fin.last (m + 1)) :=
          congrArg Sigma.fst hEq
        have hsplit₁ : ∑ i : Fin (m + 1), r₁ i.castSucc + r₁ (Fin.last (m + 1)) = R := by
          simpa [Fin.sum_univ_castSucc] using hr₁.2
        have hsplit₂ : ∑ i : Fin (m + 1), r₂ i.castSucc + r₂ (Fin.last (m + 1)) = R := by
          simpa [Fin.sum_univ_castSucc] using hr₂.2
        have hlast : r₁ (Fin.last (m + 1)) = r₂ (Fin.last (m + 1)) := by omega
        have hinit : ∀ i : Fin (m + 1), r₁ i.castSucc = r₂ i.castSucc := fun i ↦
          congrFun (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2) i
        ext i
        exact Fin.lastCases hlast hinit i
      · rintro ⟨b, r'⟩ hbr'
        simp only [Finset.mem_sigma, Finset.mem_range, T, Finset.mem_filter,
          Fintype.mem_piFinset] at hbr'
        refine ⟨Fin.snoc r' (R - b), ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
          refine ⟨fun i ↦ Fin.lastCases (by simp only [Fin.snoc_last]; omega)
              (fun j ↦ by simp only [Fin.snoc_castSucc]; have := hbr'.2.1 j; omega) i, ?_⟩
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, hbr'.2.2]
          omega
        · exact Sigma.ext (by simp only [Fin.snoc_last]; omega)
            (heq_of_eq (funext fun i ↦ by simp only [Fin.snoc_castSucc]))
    calc
      S.card = ∑ b ∈ Finset.range (R + 1), (T b).card := hcard
      _ = ∑ b ∈ Finset.range (R + 1), Nat.choose (b + m) m :=
        Finset.sum_congr rfl fun b _ ↦ ih b
      _ = Nat.choose (R + m + 1) (m + 1) := Nat.sum_range_add_choose R m
      _ = Nat.choose (R + (m + 1)) (m + 1) := by ring_nf

private lemma card_sum_eq_finset {d : ℕ} (hd : 1 ≤ d) (R : ℕ) :
    ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (R + 1)).filter
      fun r ↦ ∑ i, r i = R).card = Nat.choose (R + d - 1) (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simpa [Nat.add_sub_cancel] using card_sum_eq_finset_aux m R

private lemma card_sum_eq_finset_le {d : ℕ} (hd : 1 ≤ d) (R : ℕ) :
    ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (R + 1)).filter
      fun r ↦ ∑ i, r i = R).card ≤ (R + 1) ^ (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hcard :
      ((Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.range (R + 1)).filter
        fun r ↦ ∑ i, r i = R).card ≤
        (Fintype.piFinset fun _ : Fin m ↦ Finset.range (R + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun r i ↦ r i.castSucc) ?_ ?_
    · intro r hr
      exact Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i ↦
        Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).1 i.castSucc)
    · intro r₁ hr₁ r₂ hr₂ hEq
      have hinit : ∀ i : Fin m, r₁ i.castSucc = r₂ i.castSucc := fun i ↦ congrFun hEq i
      have hsplit₁ : ∑ i : Fin m, r₁ i.castSucc + r₁ (Fin.last m) = R := by
        simpa [Fin.sum_univ_castSucc] using (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).2
      have hsplit₂ : ∑ i : Fin m, r₂ i.castSucc + r₂ (Fin.last m) = R := by
        simpa [Fin.sum_univ_castSucc] using (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).2
      have hsum_eq : ∑ i : Fin m, r₁ i.castSucc = ∑ i : Fin m, r₂ i.castSucc :=
        Finset.sum_congr rfl fun i _ ↦ hinit i
      ext i
      exact Fin.lastCases (by omega) hinit i
  simpa [Fintype.card_piFinset, Finset.card_range] using hcard

private lemma choose_add_le_pow (R k : ℕ) : Nat.choose (R + k) k ≤ (R + 1) ^ k := by
  have h1 := card_sum_eq_finset_aux k R
  have h2 := card_sum_eq_finset_le (d := k + 1) (Nat.succ_le_succ (Nat.zero_le k)) R
  simpa [h1] using h2

private lemma pow_le_choose_mul_factorial (R k : ℕ) :
    (R + 1) ^ k ≤ Nat.choose (R + k) k * k.factorial := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← add_assoc, Nat.succ_descFactorial_succ, mul_comm (R + k + 1)]
    exact Nat.mul_le_mul ih (by omega)

private lemma card_mixedFreqBox_le {d : ℕ} (j : Fin d → ℕ) :
    (mixedFreqBox j).card ≤ 5 ^ d * 2 ^ (∑ i : Fin d, j i) := by
  rw [mixedFreqBox_def, Fintype.card_piFinset]
  have hcoord : ∀ i : Fin d,
      (Finset.Icc (-(2 ^ (j i + 1) : ℤ)) (2 ^ (j i + 1) : ℤ)).card ≤ 5 * 2 ^ j i := by
    intro i
    have hpow : (1 : ℕ) ≤ 2 ^ j i := Nat.one_le_two_pow
    have hcard_nat :
        (Finset.Icc (-(2 ^ (j i + 1) : ℤ)) (2 ^ (j i + 1) : ℤ)).card = 4 * 2 ^ j i + 1 := by
      have hpos : (0 : ℤ) ≤ 2 ^ (j i + 1) := by positivity
      zify [Int.card_Icc]
      rw [Int.toNat_of_nonneg (by linarith)]
      ring
    omega
  calc
    ∏ i : Fin d, (Finset.Icc (-(2 ^ (j i + 1) : ℤ)) (2 ^ (j i + 1) : ℤ)).card
      ≤ ∏ i : Fin d, (5 * 2 ^ j i) := Finset.prod_le_prod fun i _ ↦ hcoord i
    _ = 5 ^ d * 2 ^ (∑ i : Fin d, j i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum]

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Section 1: Hyperbolic cross frequency box -/

/-- The dyadic hyperbolic cross frequency box of level `n` in dimension `d`, defined as the union
of all dyadic frequency boxes `mixedFreqBox j` with `∑ i, j i ≤ n`. -/
def hyperbolicCrossBox (d n : ℕ) : Finset (Fin d → ℤ) :=
  ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1)).filter
    fun j ↦ ∑ i, j i ≤ n).biUnion mixedFreqBox

/-- Definitional unfolding of `hyperbolicCrossBox`. -/
theorem hyperbolicCrossBox_def (d n : ℕ) :
    hyperbolicCrossBox d n =
      ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1)).filter
        fun j ↦ ∑ i, j i ≤ n).biUnion mixedFreqBox := by
  rfl

/-- Membership characterization for `hyperbolicCrossBox`. -/
theorem mem_hyperbolicCrossBox {d n : ℕ} {k : Fin d → ℤ} :
    k ∈ hyperbolicCrossBox d n ↔ ∃ j : Fin d → ℕ, (∑ i, j i ≤ n) ∧ k ∈ mixedFreqBox j := by
  rw [hyperbolicCrossBox_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hk⟩
    exact ⟨j, (Finset.mem_filter.mp hj).2, hk⟩
  · rintro ⟨j, hj, hk⟩
    refine ⟨j, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, hj⟩, hk⟩
    have hi : j i ≤ ∑ l : Fin d, j l :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact Finset.mem_range.mpr (by omega)

/-- Every dyadic frequency box of total level at most `n` is contained in
`hyperbolicCrossBox d n`. -/
theorem mixedFreqBox_subset_hyperbolicCrossBox {d n : ℕ} {j : Fin d → ℕ} (hj : ∑ i, j i ≤ n) :
    mixedFreqBox j ⊆ hyperbolicCrossBox d n := fun _ hk ↦
  mem_hyperbolicCrossBox.mpr ⟨j, hj, hk⟩

/-- Cardinality upper bound for the hyperbolic cross frequency box. -/
theorem card_hyperbolicCrossBox_le {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ((hyperbolicCrossBox d n).card : ℝ) ≤
      (10 : ℝ) ^ d * (2 : ℝ) ^ n * ((n : ℝ) + 1) ^ (d - 1) := by
  let I : Finset (Fin d → ℕ) :=
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1)).filter fun j ↦ ∑ i, j i ≤ n
  let S : ℕ → Finset (Fin d → ℕ) := fun r ↦
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range (r + 1)).filter fun j ↦ ∑ i, j i = r
  have hpart :
      ∑ j ∈ I, 5 ^ d * 2 ^ (∑ i, j i) =
        ∑ r ∈ Finset.range (n + 1), (S r).card * (5 ^ d * 2 ^ r) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := I) (t := Finset.range (n + 1))
      (g := fun j : Fin d → ℕ ↦ ∑ i, j i)]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hfib : I.filter (fun j ↦ ∑ i, j i = r) = S r := by
        ext j
        simp only [I, S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        constructor
        · rintro ⟨_, hrj⟩
          refine ⟨fun i ↦ ?_, hrj⟩
          have hi : j i ≤ ∑ l, j l :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        · rintro ⟨_, hrj⟩
          have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          refine ⟨⟨fun i ↦ ?_, by omega⟩, hrj⟩
          have hi : j i ≤ ∑ l, j l :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
      rw [hfib]
      calc
        ∑ j ∈ S r, 5 ^ d * 2 ^ (∑ i, j i) = ∑ _ ∈ S r, (5 ^ d * 2 ^ r) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
        _ = (S r).card * (5 ^ d * 2 ^ r) := by rw [Finset.sum_const, smul_eq_mul]
    · intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
  have hgeom : ∀ m : ℕ, ∑ r ∈ Finset.range (m + 1), 2 ^ r ≤ 2 * 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have htwo : 2 * 5 ^ d ≤ 10 ^ d := by
    have h2 : 2 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hd
    exact (Nat.mul_le_mul_right _ h2).trans_eq (by rw [← mul_pow]; norm_num)
  have hnat : (hyperbolicCrossBox d n).card ≤ 10 ^ d * 2 ^ n * (n + 1) ^ (d - 1) := by
    calc
      (hyperbolicCrossBox d n).card
        ≤ ∑ j ∈ I, (mixedFreqBox j).card := by
          rw [hyperbolicCrossBox_def]; exact Finset.card_biUnion_le
      _ ≤ ∑ j ∈ I, 5 ^ d * 2 ^ (∑ i, j i) := Finset.sum_le_sum fun j _ ↦ card_mixedFreqBox_le j
      _ = ∑ r ∈ Finset.range (n + 1), (S r).card * (5 ^ d * 2 ^ r) := hpart
      _ ≤ ∑ r ∈ Finset.range (n + 1), (n + 1) ^ (d - 1) * (5 ^ d * 2 ^ r) := by
        refine Finset.sum_le_sum fun r hr ↦ Nat.mul_le_mul_right _ ?_
        have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        exact (card_sum_eq_finset_le hd r).trans (Nat.pow_le_pow_left (by omega) _)
      _ = (n + 1) ^ (d - 1) * 5 ^ d * ∑ r ∈ Finset.range (n + 1), 2 ^ r := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (n + 1) ^ (d - 1) * 5 ^ d * (2 * 2 ^ n) := Nat.mul_le_mul_left _ (hgeom n)
      _ = (2 * 5 ^ d) * 2 ^ n * (n + 1) ^ (d - 1) := by ring
      _ ≤ 10 ^ d * 2 ^ n * (n + 1) ^ (d - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ htwo)
  exact_mod_cast hnat

/-- Choice of hyperbolic cross level `n` with cardinality at most `m` and sharp dyadic scale
`2 ^ n ≳ m / (log m) ^ (d - 1)`. -/
theorem exists_hyperbolicCrossBox_param {d : ℕ} (hd : 1 ≤ d) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ m : ℕ, m₀ ≤ m → ∃ n : ℕ,
        (hyperbolicCrossBox d n).card ≤ m ∧
        c₁ * (m : ℝ) / (Real.log m) ^ (d - 1) ≤ (2 : ℝ) ^ n ∧
        ((n : ℝ) + 1) ≤ c₂ * Real.log m := by
  let c₂ : ℝ := 2 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₂_pos : 0 < c₂ := div_pos (by norm_num) hlog2_pos
  let c₁ : ℝ := ((20 : ℝ) ^ d * c₂ ^ (d - 1))⁻¹
  refine ⟨max 2 (10 ^ d), le_max_left _ _, c₁, c₂, by positivity, hc₂_pos, fun m hm ↦ ?_⟩
  let f : ℕ → ℕ := fun k ↦ 10 ^ d * 2 ^ k * (k + 1) ^ (d - 1)
  let A : Finset ℕ := (Finset.range (m + 1)).filter fun k ↦ f k ≤ m
  have h0_mem : 0 ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_range, f, pow_zero, mul_one, zero_add, one_pow]
    exact ⟨by omega, (le_max_right 2 (10 ^ d)).trans hm⟩
  let n : ℕ := A.max' ⟨0, h0_mem⟩
  have hfn_le : f n ≤ m := (Finset.mem_filter.mp (Finset.max'_mem A ⟨0, h0_mem⟩)).2
  have hcard_le : (hyperbolicCrossBox d n).card ≤ m := by
    have hcast : ((hyperbolicCrossBox d n).card : ℝ) ≤ (m : ℝ) :=
      (card_hyperbolicCrossBox_le hd n).trans (by exact_mod_cast hfn_le)
    exact_mod_cast hcast
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_left 2 (10 ^ d)).trans hm
  have hlogm_ge : Real.log 2 ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) hm2
  have hlogm_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le hlog2_pos hlogm_ge
  have h2n_le : (2 : ℝ) ^ n ≤ (m : ℝ) := by
    have h1 : 1 ≤ 10 ^ d := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ (n + 1) ^ (d - 1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hnat : 2 ^ n ≤ f n := by
      simpa [f] using Nat.mul_le_mul (Nat.mul_le_mul_right (2 ^ n) h1) h2
    exact_mod_cast hnat.trans hfn_le
  have hn_log : (n : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ n) h2n_le
  have hn1_le : (n : ℝ) + 1 ≤ c₂ * Real.log (m : ℝ) := by
    have h1 : (n : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr hn_log
    have h2 : (1 : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogm_ge
    calc
      (n : ℝ) + 1 ≤ Real.log (m : ℝ) / Real.log 2 + Real.log (m : ℝ) / Real.log 2 :=
        add_le_add h1 h2
      _ = c₂ * Real.log (m : ℝ) := by simp only [c₂]; ring
  have hm_lt : m < f (n + 1) := by
    by_contra hle
    push Not at hle
    have h1 : 1 ≤ 10 ^ d := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ (n + 1 + 1) ^ (d - 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hle_m : n + 1 ≤ m := by
      have hnat : n + 1 ≤ f (n + 1) :=
        (Nat.lt_two_pow_self (n := n + 1)).le.trans
          (by simpa [f] using Nat.mul_le_mul (Nat.mul_le_mul_right (2 ^ (n + 1)) h1) h2)
      exact hnat.trans hle
    have hle_max : n + 1 ≤ n :=
      Finset.le_max' A (n + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
    omega
  have h2n_ge : c₁ * (m : ℝ) / (Real.log (m : ℝ)) ^ (d - 1) ≤ (2 : ℝ) ^ n := by
    have hm_le_real : (m : ℝ) ≤ (f (n + 1) : ℝ) := by exact_mod_cast hm_lt.le
    have hstep1 :
        (f (n + 1) : ℝ) ≤ (20 : ℝ) ^ d * (2 : ℝ) ^ n * ((n : ℝ) + 1) ^ (d - 1) := by
      have hcast :
          (f (n + 1) : ℝ) = (10 : ℝ) ^ d * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 2) ^ (d - 1) := by
        simp [f]; ring
      rw [hcast]
      have hpow_le : ((n : ℝ) + 2) ^ (d - 1) ≤ (2 * ((n : ℝ) + 1)) ^ (d - 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith) (d - 1)
      have hd_eq : (2 : ℝ) * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d := by
        rw [← pow_succ', Nat.sub_add_cancel hd]
      calc
        (10 : ℝ) ^ d * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 2) ^ (d - 1)
          ≤ (10 : ℝ) ^ d * (2 : ℝ) ^ (n + 1) * (2 * ((n : ℝ) + 1)) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (10 : ℝ) ^ d * (2 * (2 : ℝ) ^ (d - 1)) * (2 : ℝ) ^ n * ((n : ℝ) + 1) ^ (d - 1) := by
            rw [mul_pow, pow_succ]; ring
        _ = (20 : ℝ) ^ d * (2 : ℝ) ^ n * ((n : ℝ) + 1) ^ (d - 1) := by
            rw [hd_eq, ← mul_pow]; norm_num
    have hstep2 :
        (m : ℝ) ≤ (20 : ℝ) ^ d * c₂ ^ (d - 1) * (Real.log (m : ℝ)) ^ (d - 1) * (2 : ℝ) ^ n := by
      calc
        (m : ℝ) ≤ (20 : ℝ) ^ d * (2 : ℝ) ^ n * ((n : ℝ) + 1) ^ (d - 1) :=
          hm_le_real.trans hstep1
        _ ≤ (20 : ℝ) ^ d * (2 : ℝ) ^ n * (c₂ * Real.log (m : ℝ)) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn1_le (d - 1))
            (by positivity)
        _ = (20 : ℝ) ^ d * c₂ ^ (d - 1) * (Real.log (m : ℝ)) ^ (d - 1) * (2 : ℝ) ^ n := by
          rw [mul_pow]; ring
    have hdiv := (div_le_iff₀'
      (by positivity : 0 < (20 : ℝ) ^ d * c₂ ^ (d - 1) * (Real.log (m : ℝ)) ^ (d - 1))).mpr hstep2
    convert hdiv using 1
    simp only [c₁]
    field_simp
  exact ⟨n, hcard_le, h2n_ge, hn1_le⟩

/-! ### Section 2: Mixed Sobolev weight lower bound and hyperbolic cross tail sum -/

private lemma one_add_sq_ge_quarter_pow_two {j : ℕ} {k : ℤ}
    (h : 1 ≤ j → (2 : ℝ) ^ ((j : ℤ) - 1) ≤ |(k : ℝ)|) :
    (4 : ℝ)⁻¹ * (2 : ℝ) ^ (2 * (j : ℝ)) ≤ 1 + (k : ℝ) ^ 2 := by
  by_cases hj : j = 0
  · subst hj; norm_num; linarith [sq_nonneg (k : ℝ)]
  · have hsq : ((2 : ℝ) ^ ((j : ℤ) - 1)) ^ 2 ≤ (k : ℝ) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (by positivity) (h (Nat.one_le_iff_ne_zero.mpr hj)) 2
    have heq : ((2 : ℝ) ^ ((j : ℤ) - 1)) ^ 2 = (4 : ℝ)⁻¹ * (2 : ℝ) ^ (2 * (j : ℝ)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      have h4 : (4 : ℝ)⁻¹ = (2 : ℝ) ^ (-(2 : ℝ)) := by norm_num
      rw [h4, ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    linarith

private lemma mixedSobolevWeight_ge_of_dyadic_lower {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {j : Fin d → ℕ} {k : Fin d → ℤ}
    (h : ∀ i : Fin d, 1 ≤ j i → (2 : ℝ) ^ ((j i : ℤ) - 1) ≤ |(k i : ℝ)|) :
    (4 : ℝ) ^ (-(d : ℝ) * s) * (2 : ℝ) ^ (2 * s * (∑ i : Fin d, (j i : ℝ))) ≤
      mixedSobolevWeight s k := by
  rw [mixedSobolevWeight_def]
  have hcoord : ∀ i : Fin d,
      (4 : ℝ) ^ (-s) * (2 : ℝ) ^ (2 * s * (j i : ℝ)) ≤ (1 + (k i : ℝ) ^ 2) ^ s := by
    intro i
    have hrpow := Real.rpow_le_rpow (by positivity) (one_add_sq_ge_quarter_pow_two (h i)) hs
    have hlhs :
        ((4 : ℝ)⁻¹ * (2 : ℝ) ^ (2 * (j i : ℝ))) ^ s =
          (4 : ℝ) ^ (-s) * (2 : ℝ) ^ (2 * s * (j i : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    rwa [hlhs] at hrpow
  calc
    (4 : ℝ) ^ (-(d : ℝ) * s) * (2 : ℝ) ^ (2 * s * (∑ i : Fin d, (j i : ℝ)))
      = (∏ _ : Fin d, (4 : ℝ) ^ (-s)) * ∏ i : Fin d, (2 : ℝ) ^ (2 * s * (j i : ℝ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_natCast ((4 : ℝ) ^ (-s)), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_sum_of_pos (by norm_num), ← Finset.mul_sum]
        congr 2; ring
    _ = ∏ i : Fin d, ((4 : ℝ) ^ (-s) * (2 : ℝ) ^ (2 * s * (j i : ℝ))) :=
      Finset.prod_mul_distrib.symm
    _ ≤ ∏ i : Fin d, (1 + (k i : ℝ) ^ 2) ^ s :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hcoord i

/-- Mixed Sobolev weight lower bound on frequencies where the tensorized canonical dyadic
decomposition of unity does not vanish. -/
theorem mixedSobolevWeight_ge_of_prod_canonicalDyadic_ne_zero {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {j : Fin d → ℕ} {k : Fin d → ℤ}
    (hk : (∏ i : Fin d, canonicalDyadicUnityDecomp (j i) (k i : ℝ)) ≠ 0) :
    (4 : ℝ) ^ (-(d : ℝ) * s) * (2 : ℝ) ^ (2 * s * (∑ i : Fin d, (j i : ℝ))) ≤
      mixedSobolevWeight s k := by
  refine mixedSobolevWeight_ge_of_dyadic_lower hs fun i hi ↦ ?_
  have hne : canonicalDyadicUnityDecomp (j i) (k i : ℝ) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hk) i (Finset.mem_univ i)
  by_contra hlt
  push Not at hlt
  exact hne (isDyadicUnityDecomp_canonical.eq_zero_of_abs_lt hi hlt)

/-- Reciprocal mixed Sobolev weight tail sum outside `hyperbolicCrossBox d n`. -/
theorem tsum_inv_mixedSobolevWeight_compl_hyperbolicCrossBox_le {d : ℕ} (hd : 1 ≤ d)
    {s : ℝ} (hs : 1 / 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∑' k : Fin d → ℤ,
        if k ∈ hyperbolicCrossBox d n then (0 : ℝ) else (mixedSobolevWeight s k)⁻¹) ≤
        C * (2 : ℝ) ^ (-((2 * s - 1) * (n : ℝ))) * ((n : ℝ) + 1) ^ (d - 1) := by
  have hs0 : 0 ≤ s := by linarith
  let q : ℝ := (2 : ℝ) ^ (-(2 * s - 1))
  have hq_pos : 0 < q := by positivity
  have hnorm_q : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq_pos.le]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let g : ℕ → ℝ := fun t ↦ ((t : ℝ) + 1) ^ (d - 1) * q ^ t
  have hg_summable : Summable g := by
    have hshift : Summable fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ) ^ (d - 1) * q ^ (t + 1) :=
      (summable_pow_mul_geometric_of_norm_lt_one (d - 1) hnorm_q).comp_injective Nat.succ_injective
    refine (hshift.mul_right q⁻¹).congr fun t ↦ ?_
    simp only [g, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hq_pos.ne']
  have hg_nonneg : ∀ t : ℕ, 0 ≤ g t := fun t ↦ by positivity
  have hg_tsum_pos : 0 < ∑' t : ℕ, g t :=
    lt_of_lt_of_le (by simp [g]) (hg_summable.le_tsum 0 fun t _ ↦ hg_nonneg t)
  let C : ℝ := (4 : ℝ) ^ ((d : ℝ) * s) * (5 : ℝ) ^ d * ∑' t : ℕ, g t
  refine ⟨C, by positivity, fun n ↦ ?_⟩
  let f : (Fin d → ℤ) → ℝ := fun k ↦
    if k ∈ hyperbolicCrossBox d n then 0 else (mixedSobolevWeight s k)⁻¹
  have hf_nonneg : 0 ≤ f := fun k ↦ by
    dsimp only [f]; split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr (mixedSobolevWeight_nonneg s k)
  refine Real.tsum_le_of_sum_le hf_nonneg fun F ↦ ?_
  let idx : (Fin d → ℤ) → (Fin d → ℕ) := fun k i ↦
    if k i = 0 then 0 else Nat.log 2 (k i).natAbs + 1
  have hmem_box : ∀ k : Fin d → ℤ, k ∈ mixedFreqBox (idx k) := by
    intro k
    rw [mem_mixedFreqBox]
    intro i
    dsimp only [idx]
    split_ifs with h0
    · rw [h0]; norm_num
    · have hlt : (k i).natAbs < 2 ^ (Nat.log 2 (k i).natAbs + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (k i).natAbs
      have hpow : (2 : ℤ) ^ (Nat.log 2 (k i).natAbs + 1) ≤
          2 ^ (Nat.log 2 (k i).natAbs + 1 + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
      have hltz : |k i| < (2 : ℤ) ^ (Nat.log 2 (k i).natAbs + 1) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hlt
      exact abs_le.mp (hltz.le.trans hpow)
  have hwt_bound : ∀ k : Fin d → ℤ,
      (mixedSobolevWeight s k)⁻¹ ≤
        (4 : ℝ) ^ ((d : ℝ) * s) * (2 : ℝ) ^ (-(2 * s * ((∑ i, idx k i : ℕ) : ℝ))) := by
    intro k
    have hlow :
        (4 : ℝ) ^ (-(d : ℝ) * s) * (2 : ℝ) ^ (2 * s * (∑ i : Fin d, (idx k i : ℝ))) ≤
          mixedSobolevWeight s k := by
      refine mixedSobolevWeight_ge_of_dyadic_lower hs0 fun i hi ↦ ?_
      by_cases h0 : k i = 0
      · simp [idx, h0] at hi
      · simp only [idx, h0, ↓reduceIte]
        have hlog : 2 ^ Nat.log 2 (k i).natAbs ≤ (k i).natAbs :=
          Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr h0)
        have hexp : (((Nat.log 2 (k i).natAbs + 1 : ℕ) : ℤ) - 1) =
            (Nat.log 2 (k i).natAbs : ℤ) := by omega
        rw [hexp, zpow_natCast]
        have habs_eq : |(k i : ℝ)| = ((k i).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [habs_eq]
        exact_mod_cast hlog
    have hinv := inv_anti₀ (by positivity) hlow
    have hrew :
        ((4 : ℝ) ^ (-(d : ℝ) * s) * (2 : ℝ) ^ (2 * s * (∑ i : Fin d, (idx k i : ℝ))))⁻¹ =
          (4 : ℝ) ^ ((d : ℝ) * s) * (2 : ℝ) ^ (-(2 * s * ((∑ i, idx k i : ℕ) : ℝ))) := by
      rw [mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by norm_num), neg_mul,
        neg_neg, Nat.cast_sum]
    exact hinv.trans_eq hrew
  let F' : Finset (Fin d → ℤ) := F.filter fun k ↦ k ∉ hyperbolicCrossBox d n
  have hsum_F : ∑ k ∈ F, f k = ∑ k ∈ F', (mixedSobolevWeight s k)⁻¹ := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [f]; split_ifs <;> rfl
  let N : ℕ := max n (F'.sup fun k ↦ ∑ i, idx k i)
  let S : ℕ → Finset (Fin d → ℕ) := fun r ↦
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range (r + 1)).filter fun j ↦ ∑ i, j i = r
  have hstep1 :
      ∑ k ∈ F', (mixedSobolevWeight s k)⁻¹ ≤
        ∑ r ∈ Finset.Icc (n + 1) N,
          ∑ j ∈ S r, ∑ k ∈ F'.filter (fun k ↦ idx k = j), (mixedSobolevWeight s k)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := F') (t := Finset.Icc (n + 1) N)
      (g := fun k ↦ ∑ i, idx k i)]
    · refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [← Finset.sum_fiberwise_of_maps_to (s := F'.filter fun k ↦ ∑ i, idx k i = r) (t := S r)
        (g := idx)]
      · exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1, (Finset.mem_filter.mp hk).2⟩)
          (fun k _ _ ↦ inv_nonneg.mpr (mixedSobolevWeight_nonneg s k))
      · intro k hk
        have hrk : ∑ i, idx k i = r := (Finset.mem_filter.mp hk).2
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_, hrk⟩
        have hi : idx k i ≤ ∑ l, idx k l :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
    · intro k hk
      have hgt : n < ∑ i, idx k i := by
        by_contra hle; push Not at hle
        exact (Finset.mem_filter.mp hk).2 (mixedFreqBox_subset_hyperbolicCrossBox hle (hmem_box k))
      have hleN : ∑ i, idx k i ≤ N :=
        (Finset.le_sup (f := fun k ↦ ∑ i, idx k i) hk).trans (le_max_right _ _)
      exact Finset.mem_Icc.mpr ⟨by omega, hleN⟩
  have hstep2 :
      ∀ r ∈ Finset.Icc (n + 1) N,
        ∑ j ∈ S r, ∑ k ∈ F'.filter (fun k ↦ idx k = j), (mixedSobolevWeight s k)⁻¹ ≤
          (4 : ℝ) ^ ((d : ℝ) * s) * (5 : ℝ) ^ d *
            (((r : ℝ) + 1) ^ (d - 1) * (2 : ℝ) ^ (-((2 * s - 1) * (r : ℝ)))) := by
    intro r _
    have hinner : ∀ j ∈ S r,
        ∑ k ∈ F'.filter (fun k ↦ idx k = j), (mixedSobolevWeight s k)⁻¹ ≤
          (5 : ℝ) ^ d * (2 : ℝ) ^ (r : ℝ) *
            ((4 : ℝ) ^ ((d : ℝ) * s) * (2 : ℝ) ^ (-(2 * s * (r : ℝ)))) := by
      intro j hj
      have hjr : ∑ i, j i = r := (Finset.mem_filter.mp hj).2
      have hsub : F'.filter (fun k ↦ idx k = j) ⊆ mixedFreqBox j := fun k hk ↦ by
        rw [← (Finset.mem_filter.mp hk).2]; exact hmem_box k
      calc
        ∑ k ∈ F'.filter (fun k ↦ idx k = j), (mixedSobolevWeight s k)⁻¹
          ≤ ∑ _ ∈ F'.filter (fun k ↦ idx k = j),
              ((4 : ℝ) ^ ((d : ℝ) * s) * (2 : ℝ) ^ (-(2 * s * (r : ℝ)))) :=
            Finset.sum_le_sum fun k hk ↦ by
              have hkEq : ∑ i, idx k i = r := by rw [(Finset.mem_filter.mp hk).2, hjr]
              simpa [hkEq] using hwt_bound k
        _ = ((F'.filter (fun k ↦ idx k = j)).card : ℝ) *
              ((4 : ℝ) ^ ((d : ℝ) * s) * (2 : ℝ) ^ (-(2 * s * (r : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((mixedFreqBox j).card : ℝ) *
              ((4 : ℝ) ^ ((d : ℝ) * s) * (2 : ℝ) ^ (-(2 * s * (r : ℝ)))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
        _ ≤ ((5 : ℝ) ^ d * (2 : ℝ) ^ (r : ℝ)) *
              ((4 : ℝ) ^ ((d : ℝ) * s) * (2 : ℝ) ^ (-(2 * s * (r : ℝ)))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc : ((mixedFreqBox j).card : ℝ) ≤ (5 : ℝ) ^ d * (2 : ℝ) ^ r := by
              have := card_mixedFreqBox_le j; rw [hjr] at this; exact_mod_cast this
            simpa [Real.rpow_natCast] using hc
    have hexp :
        (2 : ℝ) ^ (r : ℝ) * (2 : ℝ) ^ (-(2 * s * (r : ℝ))) =
          (2 : ℝ) ^ (-((2 * s - 1) * (r : ℝ))) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    calc
      ∑ j ∈ S r, ∑ k ∈ F'.filter (fun k ↦ idx k = j), (mixedSobolevWeight s k)⁻¹
        ≤ ((S r).card : ℝ) * ((5 : ℝ) ^ d * (2 : ℝ) ^ (r : ℝ) *
            ((4 : ℝ) ^ ((d : ℝ) * s) * (2 : ℝ) ^ (-(2 * s * (r : ℝ))))) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hinner
      _ ≤ ((r : ℝ) + 1) ^ (d - 1) * ((5 : ℝ) ^ d * (2 : ℝ) ^ (r : ℝ) *
            ((4 : ℝ) ^ ((d : ℝ) * s) * (2 : ℝ) ^ (-(2 * s * (r : ℝ))))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_sum_eq_finset_le hd r) (by positivity)
      _ = (4 : ℝ) ^ ((d : ℝ) * s) * (5 : ℝ) ^ d *
            (((r : ℝ) + 1) ^ (d - 1) *
              ((2 : ℝ) ^ (r : ℝ) * (2 : ℝ) ^ (-(2 * s * (r : ℝ))))) := by ring
      _ = (4 : ℝ) ^ ((d : ℝ) * s) * (5 : ℝ) ^ d *
            (((r : ℝ) + 1) ^ (d - 1) * (2 : ℝ) ^ (-((2 * s - 1) * (r : ℝ)))) := by rw [hexp]
  have hstep3 :
      ∑ r ∈ Finset.Icc (n + 1) N,
          (((r : ℝ) + 1) ^ (d - 1) * (2 : ℝ) ^ (-((2 * s - 1) * (r : ℝ)))) ≤
        (∑' t : ℕ, g t) * (2 : ℝ) ^ (-((2 * s - 1) * (n : ℝ))) * ((n : ℝ) + 1) ^ (d - 1) := by
    have hterm : ∀ r ∈ Finset.Icc (n + 1) N,
        ((r : ℝ) + 1) ^ (d - 1) * (2 : ℝ) ^ (-((2 * s - 1) * (r : ℝ))) ≤
          g (r - n) * ((2 : ℝ) ^ (-((2 * s - 1) * (n : ℝ))) * ((n : ℝ) + 1) ^ (d - 1)) := by
      intro r hr
      have hnr : n ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
      have hr_eq : (r : ℝ) = (n : ℝ) + ((r - n : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le hnr).symm
      have hpow :
          ((r : ℝ) + 1) ^ (d - 1) ≤
            ((n : ℝ) + 1) ^ (d - 1) * (((r - n : ℕ) : ℝ) + 1) ^ (d - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity)
          (by rw [hr_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (r - n)])
          (d - 1)
      have hexp :
          (2 : ℝ) ^ (-((2 * s - 1) * (r : ℝ))) =
            (2 : ℝ) ^ (-((2 * s - 1) * (n : ℝ))) * q ^ (r - n) := by
        have hqpow : q ^ (r - n) = (2 : ℝ) ^ (-((2 * s - 1) * ((r - n : ℕ) : ℝ))) := by
          simp only [q]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        rw [hr_eq, hqpow, ← Real.rpow_add (by norm_num)]; congr 1; ring
      calc
        ((r : ℝ) + 1) ^ (d - 1) * (2 : ℝ) ^ (-((2 * s - 1) * (r : ℝ)))
          ≤ (((n : ℝ) + 1) ^ (d - 1) * (((r - n : ℕ) : ℝ) + 1) ^ (d - 1)) *
              ((2 : ℝ) ^ (-((2 * s - 1) * (n : ℝ))) * q ^ (r - n)) := by
            rw [hexp]; exact mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = g (r - n) * ((2 : ℝ) ^ (-((2 * s - 1) * (n : ℝ))) * ((n : ℝ) + 1) ^ (d - 1)) := by
            simp only [g]; ring
    calc
      ∑ r ∈ Finset.Icc (n + 1) N,
          (((r : ℝ) + 1) ^ (d - 1) * (2 : ℝ) ^ (-((2 * s - 1) * (r : ℝ))))
        ≤ (∑ r ∈ Finset.Icc (n + 1) N, g (r - n)) *
            ((2 : ℝ) ^ (-((2 * s - 1) * (n : ℝ))) * ((n : ℝ) + 1) ^ (d - 1)) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      _ ≤ (∑' t : ℕ, g t) *
            ((2 : ℝ) ^ (-((2 * s - 1) * (n : ℝ))) * ((n : ℝ) + 1) ^ (d - 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hinj : Set.InjOn (fun r : ℕ ↦ r - n) (Finset.Icc (n + 1) N : Set ℕ) := by
            intro r₁ hr₁ r₂ hr₂ hEq
            simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
            dsimp only at hEq
            omega
          rw [← Finset.sum_image (f := g) (g := fun r ↦ r - n) hinj]
          exact hg_summable.sum_le_tsum _ fun t _ ↦ hg_nonneg t
      _ = (∑' t : ℕ, g t) * (2 : ℝ) ^ (-((2 * s - 1) * (n : ℝ))) * ((n : ℝ) + 1) ^ (d - 1) := by
          ring
  calc
    ∑ k ∈ F, f k
      = ∑ k ∈ F', (mixedSobolevWeight s k)⁻¹ := hsum_F
    _ ≤ ∑ r ∈ Finset.Icc (n + 1) N,
          ((4 : ℝ) ^ ((d : ℝ) * s) * (5 : ℝ) ^ d *
            (((r : ℝ) + 1) ^ (d - 1) * (2 : ℝ) ^ (-((2 * s - 1) * (r : ℝ))))) :=
        hstep1.trans (Finset.sum_le_sum hstep2)
    _ ≤ C * (2 : ℝ) ^ (-((2 * s - 1) * (n : ℝ))) * ((n : ℝ) + 1) ^ (d - 1) := by
        rw [← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left hstep3
          (by positivity : 0 ≤ (4 : ℝ) ^ ((d : ℝ) * s) * (5 : ℝ) ^ d)
        calc
          _ ≤ _ := this
          _ = C * (2 : ℝ) ^ (-((2 * s - 1) * (n : ℝ))) * ((n : ℝ) + 1) ^ (d - 1) := by
              simp only [C]; ring

/-! ### Section 3: Octadic hyperbolic shell -/

/-- The `a`-th octadic integer interval `[4 · 8 ^ a, 8 ^ (a + 1))`. -/
def octadicInterval (a : ℕ) : Finset ℤ :=
  Finset.Ico ((4 : ℤ) * 8 ^ a) (8 ^ (a + 1))

/-- Definitional unfolding of `octadicInterval`. -/
theorem octadicInterval_def (a : ℕ) :
    octadicInterval a = Finset.Ico ((4 : ℤ) * 8 ^ a) (8 ^ (a + 1)) := by
  rfl

/-- Membership characterization for `octadicInterval`. -/
@[simp]
theorem mem_octadicInterval {a : ℕ} {m : ℤ} :
    m ∈ octadicInterval a ↔ (4 : ℤ) * 8 ^ a ≤ m ∧ m < 8 ^ (a + 1) := by
  rw [octadicInterval_def, Finset.mem_Ico]

/-- Exact cardinality of `octadicInterval a`. -/
@[simp]
theorem card_octadicInterval (a : ℕ) : (octadicInterval a).card = 4 * 8 ^ a := by
  have hnonneg : (0 : ℤ) ≤ (8 : ℤ) ^ (a + 1) - 4 * 8 ^ a := by
    have hpos : (0 : ℤ) ≤ 8 ^ a := by positivity
    rw [pow_succ]; linarith
  zify [octadicInterval_def, Int.card_Ico]
  rw [Int.toNat_of_nonneg hnonneg]
  ring

/-- Distinct octadic intervals are pairwise disjoint. -/
theorem pairwiseDisjoint_octadicInterval :
    Pairwise fun a b ↦ Disjoint (octadicInterval a) (octadicInterval b) := by
  intro a b hab
  rw [Finset.disjoint_left]
  intro m hma hmb
  rw [mem_octadicInterval] at hma hmb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hpow : (8 : ℤ) ^ (a + 1) ≤ 8 ^ b := pow_le_pow_right₀ (by norm_num) hlt
    have : (0 : ℤ) ≤ 8 ^ b := by positivity
    linarith
  · have hpow : (8 : ℤ) ^ (b + 1) ≤ 8 ^ a := pow_le_pow_right₀ (by norm_num) hgt
    have : (0 : ℤ) ≤ 8 ^ a := by positivity
    linarith

/-- The `d`-dimensional octadic frequency box indexed by `r : Fin d → ℕ`. -/
def octadicBox {d : ℕ} (r : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ octadicInterval (r i)

/-- Definitional unfolding of `octadicBox`. -/
theorem octadicBox_def {d : ℕ} (r : Fin d → ℕ) :
    octadicBox r = Fintype.piFinset fun i ↦ octadicInterval (r i) := by
  rfl

/-- Membership characterization for `octadicBox`. -/
@[simp]
theorem mem_octadicBox {d : ℕ} {r : Fin d → ℕ} {k : Fin d → ℤ} :
    k ∈ octadicBox r ↔ ∀ i : Fin d, k i ∈ octadicInterval (r i) := by
  rw [octadicBox_def, Fintype.mem_piFinset]

/-- Exact cardinality of `octadicBox r`. -/
theorem card_octadicBox {d : ℕ} (r : Fin d → ℕ) :
    (octadicBox r).card = 4 ^ d * 8 ^ (∑ i, r i) := by
  rw [octadicBox_def, Fintype.card_piFinset]
  simp_rw [card_octadicInterval]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]

/-- Distinct octadic boxes are pairwise disjoint. -/
theorem pairwiseDisjoint_octadicBox {d : ℕ} :
    Pairwise fun r₁ r₂ : Fin d → ℕ ↦ Disjoint (octadicBox r₁) (octadicBox r₂) := by
  intro r₁ r₂ hne
  have hex : ∃ i : Fin d, r₁ i ≠ r₂ i := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  exact Finset.disjoint_left.mp (pairwiseDisjoint_octadicInterval hi)
    (mem_octadicBox.mp hk₁ i) (mem_octadicBox.mp hk₂ i)

/-- The simplex of multi-indices `r : Fin d → ℕ` with `∑ i, r i = R`. -/
def octadicShellIndices (d R : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (R + 1)).filter fun r ↦ ∑ i, r i = R

/-- Definitional unfolding of `octadicShellIndices`. -/
theorem octadicShellIndices_def (d R : ℕ) :
    octadicShellIndices d R =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range (R + 1)).filter fun r ↦ ∑ i, r i = R := by
  rfl

/-- Membership characterization for `octadicShellIndices`. -/
@[simp]
theorem mem_octadicShellIndices {d R : ℕ} {r : Fin d → ℕ} :
    r ∈ octadicShellIndices d R ↔ ∑ i, r i = R := by
  rw [octadicShellIndices_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hi : r i ≤ ∑ l, r l :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Exact stars-and-bars cardinality of `octadicShellIndices d R`. -/
theorem card_octadicShellIndices {d : ℕ} (hd : 1 ≤ d) (R : ℕ) :
    (octadicShellIndices d R).card = Nat.choose (R + d - 1) (d - 1) := by
  rw [octadicShellIndices_def]
  exact card_sum_eq_finset hd R

/-- The octadic hyperbolic shell of total level `R` in dimension `d`. -/
def octadicShell (d R : ℕ) : Finset (Fin d → ℤ) :=
  (octadicShellIndices d R).biUnion octadicBox

/-- Definitional unfolding of `octadicShell`. -/
theorem octadicShell_def (d R : ℕ) :
    octadicShell d R = (octadicShellIndices d R).biUnion octadicBox := by
  rfl

/-- Membership characterization for `octadicShell`. -/
theorem mem_octadicShell {d R : ℕ} {k : Fin d → ℤ} :
    k ∈ octadicShell d R ↔ ∃ r : Fin d → ℕ, ∑ i, r i = R ∧ k ∈ octadicBox r := by
  rw [octadicShell_def, Finset.mem_biUnion]
  simp_rw [mem_octadicShellIndices]

/-- Exact cardinality of `octadicShell d R`. -/
theorem card_octadicShell {d : ℕ} (hd : 1 ≤ d) (R : ℕ) :
    (octadicShell d R).card = Nat.choose (R + d - 1) (d - 1) * 4 ^ d * 8 ^ R := by
  rw [octadicShell_def, Finset.card_biUnion (fun _ _ _ _ hne ↦ pairwiseDisjoint_octadicBox hne)]
  calc
    ∑ r ∈ octadicShellIndices d R, (octadicBox r).card
      = ∑ _ ∈ octadicShellIndices d R, (4 ^ d * 8 ^ R) :=
        Finset.sum_congr rfl fun r hr ↦ by rw [card_octadicBox, mem_octadicShellIndices.mp hr]
    _ = Nat.choose (R + d - 1) (d - 1) * 4 ^ d * 8 ^ R := by
        rw [Finset.sum_const, smul_eq_mul, card_octadicShellIndices hd R, mul_assoc]

/-- Upper bound on the mixed Sobolev weight across the octadic hyperbolic shell of level `R`. -/
theorem mixedSobolevWeight_le_on_octadicShell {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (R : ℕ)
    {k : Fin d → ℤ} (hk : k ∈ octadicShell d R) :
    mixedSobolevWeight s k ≤ ((128 : ℝ) ^ d * (8 : ℝ) ^ (2 * R)) ^ s := by
  obtain ⟨r, hr, hbox⟩ := mem_octadicShell.mp hk
  rw [mixedSobolevWeight_def]
  have hcoord : ∀ i : Fin d,
      (1 + (k i : ℝ) ^ 2) ^ s ≤ (128 * (8 : ℝ) ^ (2 * r i)) ^ s := by
    intro i
    have hki := mem_octadicInterval.mp (mem_octadicBox.mp hbox i)
    have hk_nonneg : (0 : ℝ) ≤ (k i : ℝ) := by
      have hpos : (0 : ℤ) ≤ 4 * 8 ^ r i := by positivity
      exact_mod_cast hpos.trans hki.1
    have hsq : (k i : ℝ) ^ 2 ≤ 64 * (8 : ℝ) ^ (2 * r i) := by
      have hk_le : (k i : ℝ) ≤ (8 : ℝ) ^ (r i + 1) := by exact_mod_cast hki.2.le
      have h1 := pow_le_pow_left₀ hk_nonneg hk_le 2
      have h2 : ((8 : ℝ) ^ (r i + 1)) ^ 2 = 64 * (8 : ℝ) ^ (2 * r i) := by
        rw [pow_succ (8 : ℝ), mul_pow, ← pow_mul, mul_comm (r i) 2]; ring
      exact h1.trans_eq h2
    have h1_le : (1 : ℝ) ≤ 64 * (8 : ℝ) ^ (2 * r i) := by
      have : (1 : ℝ) ≤ (8 : ℝ) ^ (2 * r i) := one_le_pow₀ (by norm_num)
      linarith
    exact Real.rpow_le_rpow (by positivity) (by linarith) hs
  calc
    ∏ i : Fin d, (1 + (k i : ℝ) ^ 2) ^ s
      ≤ ∏ i : Fin d, (128 * (8 : ℝ) ^ (2 * r i)) ^ s :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hcoord i
    _ = (∏ i : Fin d, (128 * (8 : ℝ) ^ (2 * r i))) ^ s :=
        (finset_prod_rpow_eq Finset.univ _ (fun _ _ ↦ by positivity) s).symm
    _ = ((128 : ℝ) ^ d * (8 : ℝ) ^ (2 * R)) ^ s := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hr]

/-- Parameter selection on octadic hyperbolic shells guaranteeing cardinality at least `2 * m`
while keeping the dyadic-octadic scale `8 ^ R ≲ m / (log m) ^ (d - 1)`. -/
theorem exists_octadicShell_param {d : ℕ} (hd : 1 ≤ d) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ m : ℕ, 2 ≤ m → ∃ R : ℕ,
      2 * m ≤ (octadicShell d R).card ∧
      (8 : ℝ) ^ R ≤ c₁ * (m : ℝ) / (Real.log m) ^ (d - 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := (Real.log ((4 : ℝ) ^ d)) ^ (d - 1) / 2
  let B : ℝ :=
    16 * ((d - 1).factorial : ℝ) * (((3 * d + 2 : ℕ) : ℝ) * Real.log 2) ^ (d - 1)
  have hB_pos : 0 < B := by positivity
  let c₁ : ℝ := max A B
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le hB_pos (le_max_right _ _)
  refine ⟨c₁, hc₁_pos, fun m hm ↦ ?_⟩
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_pos : 0 < Real.log (m : ℝ) :=
    lt_of_lt_of_le hlog2_pos (Real.log_le_log (by norm_num) hm_real)
  by_cases hsmall : 2 * m ≤ 4 ^ d
  · refine ⟨0, ?_, ?_⟩
    · rw [card_octadicShell hd 0, zero_add, Nat.choose_self]
      simpa using hsmall
    · have hlog_le : Real.log (m : ℝ) ≤ Real.log ((4 : ℝ) ^ d) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : m ≤ 4 ^ d))
      rw [pow_zero, le_div_iff₀ (pow_pos hlogm_pos (d - 1)), one_mul]
      calc
        (Real.log (m : ℝ)) ^ (d - 1)
          ≤ (Real.log ((4 : ℝ) ^ d)) ^ (d - 1) := pow_le_pow_left₀ hlogm_pos.le hlog_le (d - 1)
        _ = A * 2 := by simp only [A]; ring
        _ ≤ c₁ * (m : ℝ) := mul_le_mul (le_max_left _ _) hm_real (by norm_num) hc₁_pos.le
  · push Not at hsmall
    have hex : ∃ R : ℕ, 2 * m ≤ (octadicShell d R).card := by
      refine ⟨2 * m, ?_⟩
      rw [card_octadicShell hd (2 * m)]
      have h1 : 1 ≤ Nat.choose (2 * m + d - 1) (d - 1) := Nat.choose_pos (by omega)
      have h2 : 1 ≤ 4 ^ d := Nat.one_le_pow _ _ (by norm_num)
      have h3 : 2 * m ≤ 8 ^ (2 * m) :=
        (Nat.lt_two_pow_self (n := 2 * m)).le.trans (Nat.pow_le_pow_left (by norm_num) _)
      simpa using Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    let R : ℕ := Nat.find hex
    have hR_ge : 2 * m ≤ (octadicShell d R).card := Nat.find_spec hex
    have hR_pos : 1 ≤ R := by
      by_contra h0
      have hR0 : R = 0 := by omega
      have hcard0 : (octadicShell d 0).card = 4 ^ d := by
        rw [card_octadicShell hd 0, zero_add, Nat.choose_self]; ring
      rw [hR0, hcard0] at hR_ge
      omega
    have hprev : (octadicShell d (R - 1)).card < 2 * m :=
      lt_of_not_ge (Nat.find_min hex (by omega : R - 1 < R))
    refine ⟨R, hR_ge, ?_⟩
    have hcard_upper : (octadicShell d R).card ≤ 2 ^ ((3 * d + 2) * R) := by
      rw [card_octadicShell hd R]
      have h1 : Nat.choose (R + d - 1) (d - 1) ≤ 2 ^ ((d - 1) * R) := by
        have heq : R + d - 1 = R + (d - 1) := by omega
        rw [heq]
        calc
          Nat.choose (R + (d - 1)) (d - 1) ≤ (R + 1) ^ (d - 1) := choose_add_le_pow R (d - 1)
          _ ≤ (2 ^ R) ^ (d - 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self _
          _ = 2 ^ ((d - 1) * R) := by rw [← pow_mul, mul_comm]
      have h2 : 4 ^ d ≤ 2 ^ (2 * d * R) := by
        have h4eq : 4 ^ d = 2 ^ (2 * d) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        rw [h4eq]
        exact Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right (2 * d) hR_pos)
      have h3 : 8 ^ R = 2 ^ (3 * R) := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
      have hexp : (d - 1) * R + 2 * d * R + 3 * R = (3 * d + 2) * R := by
        have hsub : d - 1 + 2 * d + 3 = 3 * d + 2 := by omega
        calc
          (d - 1) * R + 2 * d * R + 3 * R = (d - 1 + 2 * d + 3) * R := by ring
          _ = (3 * d + 2) * R := by rw [hsub]
      calc
        Nat.choose (R + d - 1) (d - 1) * 4 ^ d * 8 ^ R
          ≤ 2 ^ ((d - 1) * R) * 2 ^ (2 * d * R) * 2 ^ (3 * R) := by
            rw [h3]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
        _ = 2 ^ ((3 * d + 2) * R) := by rw [← pow_add, ← pow_add, hexp]
    have hlog_le_R : Real.log (m : ℝ) ≤ (((3 * d + 2 : ℕ) : ℝ) * Real.log 2) * (R : ℝ) := by
      have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ ((3 * d + 2) * R) := by exact_mod_cast (by omega : m ≤ _)
      have h := Real.log_le_log (by positivity : (0 : ℝ) < (m : ℝ)) hm_le_pow
      rw [Real.log_pow, Nat.cast_mul] at h
      linarith
    have hprev_eq :
        (octadicShell d (R - 1)).card =
          Nat.choose (R - 1 + (d - 1)) (d - 1) * 4 ^ d * 8 ^ (R - 1) := by
      have heq : R - 1 + d - 1 = R - 1 + (d - 1) := by omega
      rw [card_octadicShell hd (R - 1), heq]
    have hRpow_le : R ^ (d - 1) ≤ Nat.choose (R - 1 + (d - 1)) (d - 1) * (d - 1).factorial := by
      have h := pow_le_choose_mul_factorial (R - 1) (d - 1)
      simpa [show R - 1 + 1 = R by omega] using h
    have h8R_le :
        (R : ℝ) ^ (d - 1) * (8 : ℝ) ^ R ≤ 16 * ((d - 1).factorial : ℝ) * (m : ℝ) := by
      have h4_ge : 1 ≤ 4 ^ d := Nat.one_le_pow _ _ (by norm_num)
      have h8eq : 8 ^ R = 8 * 8 ^ (R - 1) := by rw [← pow_succ', Nat.sub_add_cancel hR_pos]
      have hnat : R ^ (d - 1) * 8 ^ R ≤ 16 * (d - 1).factorial * m := by
        calc
          R ^ (d - 1) * 8 ^ R
            = R ^ (d - 1) * (8 * 8 ^ (R - 1)) := by rw [h8eq]
          _ ≤ (Nat.choose (R - 1 + (d - 1)) (d - 1) * (d - 1).factorial) *
                (8 * 8 ^ (R - 1)) := Nat.mul_le_mul_right _ hRpow_le
          _ = 8 * (d - 1).factorial *
                (Nat.choose (R - 1 + (d - 1)) (d - 1) * 1 * 8 ^ (R - 1)) := by ring
          _ ≤ 8 * (d - 1).factorial *
                (Nat.choose (R - 1 + (d - 1)) (d - 1) * 4 ^ d * 8 ^ (R - 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4_ge))
          _ = 8 * (d - 1).factorial * (octadicShell d (R - 1)).card := by rw [hprev_eq]
          _ ≤ 8 * (d - 1).factorial * (2 * m) := Nat.mul_le_mul_left _ hprev.le
          _ = 16 * (d - 1).factorial * m := by ring
      exact_mod_cast hnat
    rw [le_div_iff₀ (pow_pos hlogm_pos (d - 1))]
    calc
      (8 : ℝ) ^ R * (Real.log (m : ℝ)) ^ (d - 1)
        ≤ (8 : ℝ) ^ R * ((((3 * d + 2 : ℕ) : ℝ) * Real.log 2) * (R : ℝ)) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogm_pos.le hlog_le_R (d -
            1)) (by positivity)
      _ = (((3 * d + 2 : ℕ) : ℝ) * Real.log 2) ^ (d - 1) *
            ((R : ℝ) ^ (d - 1) * (8 : ℝ) ^ R) := by rw [mul_pow]; ring
      _ ≤ (((3 * d + 2 : ℕ) : ℝ) * Real.log 2) ^ (d - 1) *
            (16 * ((d - 1).factorial : ℝ) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left h8R_le (by positivity)
      _ = B * (m : ℝ) := by simp only [B]; ring
      _ ≤ c₁ * (m : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### Section 4: Finite-dimensional `L²`-orthonormal trace lemmas -/

/-- Block-decomposed `L²`-orthonormal trace lower bound: for any subspace `W` of complex
coefficients supported on a disjoint union `⋃ i, B i` of frequency blocks, there exist a block
`i₀`, a unit vector `a ∈ W`, and a point `x₀ ∈ 𝕋 ^ d` at which the `i₀`-block trigonometric
polynomial of `a` has magnitude at least `√(dim W / |ι|)`. -/
theorem exists_block_subspace_eval_ge_sqrt {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (B : ι → Finset (Fin d → ℤ)) (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (W : Submodule ℂ (EuclideanSpace ℂ (Finset.univ.biUnion B)))
    (hW : 1 ≤ Module.finrank ℂ W) :
    ∃ (i₀ : ι) (a : EuclideanSpace ℂ (Finset.univ.biUnion B)),
      a ∈ W ∧ ‖a‖ = 1 ∧ ∃ x₀ : UnitAddTorus (Fin d),
        Real.sqrt ((Module.finrank ℂ W : ℝ) / (Fintype.card ι : ℝ)) ≤
          ‖∑ k ∈ (B i₀).attach,
            a ⟨k.val, Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, k.property⟩⟩ *
              mFourier k.val x₀‖ := by
  classical
  let S : Finset (Fin d → ℤ) := Finset.univ.biUnion B
  let r : ℕ := Module.finrank ℂ W
  let u : OrthonormalBasis (Fin r) ℂ W := stdOrthonormalBasis ℂ W
  let coeff : ι → EuclideanSpace ℂ S → (Fin d → ℤ) → ℂ := fun i v k ↦
    if hk : k ∈ B i then v ⟨k, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hk⟩⟩ else 0
  let P : ι → EuclideanSpace ℂ S → UnitAddTorus (Fin d) → ℂ := fun i v x ↦
    ∑ k ∈ (B i).attach,
      v ⟨k.val, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, k.property⟩⟩ * mFourier k.val x
  have hP_eq : ∀ i v x, P i v x = torusTrigPoly (B i) (coeff i v) x := by
    intro i v x
    rw [torusTrigPoly_apply]
    dsimp only [P]
    rw [← Finset.sum_attach (B i) (fun k ↦ coeff i v k * mFourier k x)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [coeff, k.property, ↓reduceDIte]
  have hP_cont : ∀ i v, Continuous (P i v) := by
    intro i v
    have hEq : P i v = torusTrigPoly (B i) (coeff i v) := funext fun x ↦ hP_eq i v x
    rw [hEq]
    exact continuous_torusTrigPoly (B i) (coeff i v)
  have hparseval : ∀ i v,
      ∫ x : UnitAddTorus (Fin d), ‖P i v x‖ ^ 2 =
        ∑ k ∈ (B i).attach,
          ‖v ⟨k.val, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, k.property⟩⟩‖ ^ 2 := by
    intro i v
    have hC := integral_torusTrigPoly_mul_conj (B i) (B i) (coeff i v) (coeff i v)
    rw [Finset.inter_self] at hC
    have hlhs :
        (∫ x : UnitAddTorus (Fin d),
            torusTrigPoly (B i) (coeff i v) x * conj (torusTrigPoly (B i) (coeff i v) x)) =
          ((∫ x : UnitAddTorus (Fin d), ‖P i v x‖ ^ 2 : ℝ) : ℂ) := by
      have h1 :
          (∫ x : UnitAddTorus (Fin d), ((‖P i v x‖ ^ 2 : ℝ) : ℂ)) =
            ((∫ x : UnitAddTorus (Fin d), ‖P i v x‖ ^ 2 : ℝ) : ℂ) :=
        integral_ofReal (𝕜 := ℂ)
      rw [← h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← hP_eq i v x, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hrhs :
        (∑ k ∈ B i, coeff i v k * conj (coeff i v k)) =
          ((∑ k ∈ (B i).attach,
            ‖v ⟨k.val, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, k.property⟩⟩‖ ^ 2 :
              ℝ) : ℂ) := by
      rw [← Finset.sum_attach (B i) (fun k ↦ coeff i v k * conj (coeff i v k)),
        Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [coeff, k.property, ↓reduceDIte, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_injective (hlhs.symm.trans (hC.trans hrhs))
  have hsum_blocks : ∀ v : EuclideanSpace ℂ S,
      ∑ i : ι, ∫ x : UnitAddTorus (Fin d), ‖P i v x‖ ^ 2 = ‖v‖ ^ 2 := by
    intro v
    simp_rw [hparseval]
    have hrew : ∀ i : ι,
        (∑ k ∈ (B i).attach,
          ‖v ⟨k.val, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, k.property⟩⟩‖ ^ 2) =
          ∑ k ∈ B i, if hk : k ∈ S then ‖v ⟨k, hk⟩‖ ^ 2 else 0 := by
      intro i
      rw [← Finset.sum_attach (B i) (fun k ↦ if hk : k ∈ S then ‖v ⟨k, hk⟩‖ ^ 2 else 0)]
      exact Finset.sum_congr rfl fun k _ ↦ by
        have hkS : k.val ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, k.property⟩
        simp only [hkS, ↓reduceDIte]
    simp_rw [hrew]
    rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij),
      ← Finset.sum_attach S (fun k ↦ if hk : k ∈ S then ‖v ⟨k, hk⟩‖ ^ 2 else 0)]
    have hattach :
        (∑ k ∈ S.attach, if hk : k.val ∈ S then ‖v ⟨k.val, hk⟩‖ ^ 2 else 0) =
          ∑ k : S, ‖v k‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by simp only [k.property, ↓reduceDIte]
    rw [hattach, EuclideanSpace.norm_sq_eq]
  have htotal :
      ∑ i : ι, ∑ ℓ : Fin r, ∫ x : UnitAddTorus (Fin d), ‖P i (u ℓ : EuclideanSpace ℂ S) x‖ ^ 2 =
        (r : ℝ) := by
    rw [Finset.sum_comm]
    calc
      ∑ ℓ : Fin r, ∑ i : ι, ∫ x : UnitAddTorus (Fin d), ‖P i (u ℓ : EuclideanSpace ℂ S) x‖ ^ 2
        = ∑ ℓ : Fin r, ‖(u ℓ : EuclideanSpace ℂ S)‖ ^ 2 :=
          Finset.sum_congr rfl fun ℓ _ ↦ hsum_blocks (u ℓ : EuclideanSpace ℂ S)
      _ = ∑ _ : Fin r, (1 : ℝ) := Finset.sum_congr rfl fun ℓ _ ↦ by
          have hnorm : ‖(u ℓ : EuclideanSpace ℂ S)‖ = 1 := u.orthonormal.1 ℓ
          rw [hnorm, one_pow]
      _ = (r : ℝ) := by simp
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hex_i : ∃ i₀ : ι,
      (r : ℝ) / (Fintype.card ι : ℝ) ≤
        ∑ ℓ : Fin r, ∫ x : UnitAddTorus (Fin d), ‖P i₀ (u ℓ : EuclideanSpace ℂ S) x‖ ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt i
    rw [htotal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard_pos.ne'] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨i₀, hi₀⟩ := hex_i
  let F : UnitAddTorus (Fin d) → ℝ := fun x ↦
    ∑ ℓ : Fin r, ‖P i₀ (u ℓ : EuclideanSpace ℂ S) x‖ ^ 2
  have hF_cont : Continuous F := by
    dsimp only [F]
    have hterm : ∀ ℓ : Fin r, Continuous fun x ↦ ‖P i₀ (u ℓ : EuclideanSpace ℂ S) x‖ ^ 2 :=
      fun ℓ ↦ (hP_cont i₀ (u ℓ : EuclideanSpace ℂ S)).norm.pow 2
    fun_prop
  have hint_eq :
      (∑ ℓ : Fin r, ∫ x : UnitAddTorus (Fin d), ‖P i₀ (u ℓ : EuclideanSpace ℂ S) x‖ ^ 2) =
        ∫ x : UnitAddTorus (Fin d), F x := by
    rw [← MeasureTheory.integral_finsetSum]
    intro ℓ _
    exact ((hP_cont i₀ (u ℓ : EuclideanSpace ℂ S)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨x₀, _, hx₀_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hF_cont.continuousOn
  have hF_x₀ : (r : ℝ) / (Fintype.card ι : ℝ) ≤ F x₀ := by
    have hle_int : ∫ x : UnitAddTorus (Fin d), F x ≤ ∫ _ : UnitAddTorus (Fin d), F x₀ :=
      integral_mono (hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const _) fun x ↦ hx₀_max (Set.mem_univ x)
    have hconst : (∫ _ : UnitAddTorus (Fin d), F x₀) = F x₀ := by simp [integral_const]
    linarith [hi₀, hint_eq, hle_int, hconst]
  let b : W := ∑ ℓ : Fin r, (conj (P i₀ (u ℓ : EuclideanSpace ℂ S) x₀)) • u ℓ
  have hb_norm_sq : ‖(b : EuclideanSpace ℂ S)‖ ^ 2 = F x₀ := by
    change ‖b‖ ^ 2 = F x₀
    rw [← u.repr.norm_map b, EuclideanSpace.norm_sq_eq]
    have hrepr : ∀ ℓ : Fin r, u.repr b ℓ = conj (P i₀ (u ℓ : EuclideanSpace ℂ S) x₀) := by
      intro ℓ
      rw [map_sum]
      simp only [map_smul, OrthonormalBasis.repr_self]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [hrepr ℓ, Complex.norm_conj]
  have hFx₀_pos : 0 < F x₀ :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hW) hcard_pos) hF_x₀
  have hb_pos : 0 < ‖(b : EuclideanSpace ℂ S)‖ := by
    have hsq : 0 < ‖(b : EuclideanSpace ℂ S)‖ ^ 2 := by linarith [hb_norm_sq, hFx₀_pos]
    exact lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by rw [← h] at hsq; norm_num at hsq)
  have hP_b : P i₀ (b : EuclideanSpace ℂ S) x₀ = (F x₀ : ℂ) := by
    have hb_coe : (b : EuclideanSpace ℂ S) =
        ∑ ℓ : Fin r, (conj (P i₀ (u ℓ : EuclideanSpace ℂ S) x₀)) • (u ℓ : EuclideanSpace ℂ S) := by
      simp only [b, Submodule.coe_sum, Submodule.coe_smul]
    dsimp only [P]
    rw [hb_coe]
    have hlin :
        (∑ k ∈ (B i₀).attach,
          (∑ ℓ : Fin r, (conj (P i₀ (u ℓ : EuclideanSpace ℂ S) x₀)) •
            (u ℓ : EuclideanSpace ℂ S))
            ⟨k.val, Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, k.property⟩⟩ *
              mFourier k.val x₀) =
        ∑ ℓ : Fin r, conj (P i₀ (u ℓ : EuclideanSpace ℂ S) x₀) *
          P i₀ (u ℓ : EuclideanSpace ℂ S) x₀ := by
      simp_rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ℓ _ ↦ (Finset.mul_sum ..).symm
    rw [hlin, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  let a : EuclideanSpace ℂ S :=
    (((‖(b : EuclideanSpace ℂ S)‖⁻¹ : ℝ) : ℂ)) • (b : EuclideanSpace ℂ S)
  refine ⟨i₀, a, W.smul_mem _ b.property, ?_, x₀, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le),
      inv_mul_cancel₀ hb_pos.ne']
  · have hP_a :
        (∑ k ∈ (B i₀).attach,
          a ⟨k.val, Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, k.property⟩⟩ *
            mFourier k.val x₀) =
          (((‖(b : EuclideanSpace ℂ S)‖⁻¹ : ℝ) : ℂ)) * P i₀ (b : EuclideanSpace ℂ S) x₀ := by
      dsimp only [a, P]
      simp_rw [PiLp.smul_apply, smul_eq_mul, mul_assoc]
      exact (Finset.mul_sum ..).symm
    rw [hP_a, hP_b, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), Real.norm_of_nonneg hFx₀_pos.le,
      ← hb_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ hb_pos.ne', one_mul]
    rw [← Real.sqrt_sq (norm_nonneg (b : EuclideanSpace ℂ S)), hb_norm_sq]
    exact Real.sqrt_le_sqrt hF_x₀

/-- Global `L²`-orthonormal trace lower bound: every `r`-dimensional subspace `W` of complex
coefficients supported on a finite frequency set `S` contains a unit vector whose trigonometric
polynomial achieves supremum norm at least `√r`. -/
theorem exists_subspace_eval_ge_sqrt_finrank {d : ℕ} (S : Finset (Fin d → ℤ))
    (W : Submodule ℂ (EuclideanSpace ℂ S)) (hW : 1 ≤ Module.finrank ℂ W) :
    ∃ a : EuclideanSpace ℂ S, a ∈ W ∧ ‖a‖ = 1 ∧ ∃ x₀ : UnitAddTorus (Fin d),
      Real.sqrt (Module.finrank ℂ W : ℝ) ≤
        ‖∑ k : S, a k * mFourier (k : Fin d → ℤ) x₀‖ := by
  let B : Unit → Finset (Fin d → ℤ) := fun _ ↦ S
  have hSS' : ∀ k, k ∈ S ↔ k ∈ Finset.univ.biUnion B := fun k ↦ by simp [B]
  let e : S ≃ (Finset.univ.biUnion B) := Equiv.subtypeEquivRight hSS'
  let Φ : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Finset.univ.biUnion B) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let W' : Submodule ℂ (EuclideanSpace ℂ (Finset.univ.biUnion B)) :=
    W.map Φ.toLinearEquiv.toLinearMap
  have hfinrank : Module.finrank ℂ W' = Module.finrank ℂ W :=
    LinearEquiv.finrank_map_eq Φ.toLinearEquiv W
  have hdisj : Pairwise fun i j : Unit ↦ Disjoint (B i) (B j) :=
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  obtain ⟨u₀, a', ha'W', ha'norm, x₀, hx₀⟩ :=
    exists_block_subspace_eval_ge_sqrt B hdisj W' (by rw [hfinrank]; exact hW)
  obtain ⟨a, haW, rfl⟩ := Submodule.mem_map.mp ha'W'
  refine ⟨a, haW, by simpa using ha'norm, x₀, ?_⟩
  have hsum_eq :
      (∑ k ∈ (B u₀).attach,
        (Φ a) ⟨k.val, Finset.mem_biUnion.mpr ⟨u₀, Finset.mem_univ _, k.property⟩⟩ *
          mFourier k.val x₀) =
        ∑ k : S, a k * mFourier (k : Fin d → ℤ) x₀ := by
    change ∑ k ∈ S.attach, (Φ a) ⟨k.val, _⟩ * mFourier k.val x₀ =
      ∑ k ∈ S.attach, a k * mFourier (k : Fin d → ℤ) x₀
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hΦ :
        (Φ a) ⟨k.val, Finset.mem_biUnion.mpr ⟨u₀, Finset.mem_univ _, k.property⟩⟩ = a k := rfl
    rw [hΦ]
  rw [hfinrank, Fintype.card_unit, Nat.cast_one, div_one] at hx₀
  exact hx₀.trans_eq (congrArg norm hsum_eq)

end PaperLib.UnitAddTorus
