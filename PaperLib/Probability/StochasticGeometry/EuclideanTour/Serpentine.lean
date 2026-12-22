module

public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Strip-Serpentine Planar TSP Upper Bound, Chernoff Hitting Tails, and General Position

This module develops deterministic and probabilistic planar stochastic-geometry tools on the unit
square $[0, 1]^2 \subset \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$ for shortest
closed Euclidean traveling salesperson tours:

* **Deterministic strip-serpentine $O(\sqrt{n})$ tour upper bound**: partitioning $[0, 1]^2$ into
  $m = \lfloor\sqrt{n - 1}\rfloor + 1$ vertical strips of width $1 / m$ and visiting points in
  boustrophedon (alternating vertical) order yields `euclideanTourLength x ≤ 4 * √n + 5` for all
  `n : ℕ` and `euclideanTourLength x ≤ 9 * √n` for all `n ≥ 1`.
* **Binomial region-hitting lower-tail Chernoff bounds**: multiplicative lower-tail concentration
  for the number of independent uniform points in $[0, 1]^2$ landing in a measurable region `A`.
* **Independent uniform spacing expectation**: exact identity
  `∫ ω, |X ω - Y ω| ∂P = (b - a) / 3` for independent random variables with common law
  `TauCeti.Probability.uniformMeasure a b`.
* **Almost-sure general position and off-grid properties**: under the $n$-fold product of
  `EuclideanSpace.unitCubeMeasure 2`, configurations almost surely have distinct coordinates,
  injective point assignments, nonzero planar cross products and non-collinear triples, and
  coordinates avoiding any prescribed finite set `S : Finset ℝ`.

## Main declarations

* `ProbabilityTheory.euclideanTourLength_le_four_mul_sqrt_add_five`:
  deterministic strip-serpentine upper bound `euclideanTourLength x ≤ 4 * Real.sqrt n + 5` on
  `EuclideanSpace.unitCube 2`.
* `ProbabilityTheory.euclideanTourLength_le_nine_mul_sqrt`:
  linear-in-`√n` upper bound `euclideanTourLength x ≤ 9 * Real.sqrt n` for `1 ≤ n`.
* `ProbabilityTheory.measureReal_card_filter_mem_le_exp_chernoff`,
  `ProbabilityTheory.measureReal_card_filter_mem_le_exp_chernoff_nat`:
  lower-tail multiplicative Chernoff bounds for the number of i.i.d. uniform points hitting a
  measurable region `A`.
* `ProbabilityTheory.integral_abs_sub_of_indepFun_uniformMeasure`:
  exact expected absolute difference `(b - a) / 3` of two independent `uniformMeasure a b`
  variables.
* `ProbabilityTheory.ae_coord_ne_unitCubeMeasure_pi`,
  `ProbabilityTheory.ae_injective_unitCubeMeasure_pi`,
  `ProbabilityTheory.ae_planarCross_ne_zero_unitCubeMeasure_pi`,
  `ProbabilityTheory.ae_not_collinear_unitCubeMeasure_pi`,
  `ProbabilityTheory.ae_coord_not_mem_finset_unitCubeMeasure_pi`:
  almost-sure general-position and off-grid properties on `[0, 1]^2`.
* `ProbabilityTheory.exists_nontrivial_generalPosition_unitSquare`:
  non-vacuity witness for planar configurations in general position inside `[0, 1]^2`.

## References

* Bodo Manthey, Jesse van Rhijn, *Approximation Ineffectiveness of a Tour-Untangling Heuristic*,
  arXiv:2302.11264 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Deterministic strip-serpentine O(√n) Euclidean TSP upper bound -/

section SerpentineBound

private lemma dist_fin2_le_abs_add_abs (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ≤ |p 0 - q 0| + |p 1 - q 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  have h0 : 0 ≤ |p 0 - q 0| := abs_nonneg _
  have h1 : 0 ≤ |p 1 - q 1| := abs_nonneg _
  calc
    Real.sqrt (|p 0 - q 0| ^ 2 + |p 1 - q 1| ^ 2)
        ≤ Real.sqrt ((|p 0 - q 0| + |p 1 - q 1|) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
    _ = |p 0 - q 0| + |p 1 - q 1| := Real.sqrt_sq (by linarith)

private lemma sum_fin_succ_sub {k : ℕ} (g : Fin (k + 1) → ℝ) :
    ∑ i : Fin k, (g i.succ - g i.castSucc) = g (Fin.last k) - g 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin k, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
    simp only [hcast, hlast]
    rw [ih (fun i ↦ g i.castSucc), Fin.castSucc_zero]
    ring

private lemma cycleTourLength_eq_sum_fin_succ {k : ℕ}
    (x : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin (k + 1))) :
    cycleTourLength x σ =
      (∑ i : Fin k, dist (x (σ i.castSucc)) (x (σ i.succ))) +
        dist (x (σ (Fin.last k))) (x (σ 0)) := by
  rw [cycleTourLength_def, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine congr_arg (fun j ↦ dist (x (σ i.castSucc)) (x (σ j))) ?_
    ext
    simp only [Fin.val_castSucc]
    exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
  · refine congr_arg (fun j ↦ dist (x (σ (Fin.last k))) (x (σ j))) ?_
    ext
    simp [Fin.val_last]

private noncomputable def stripIdx (m : ℕ) (t : ℝ) : ℕ :=
  min (Nat.floor ((m : ℝ) * t)) (m - 1)

private lemma stripIdx_le (m : ℕ) (t : ℝ) : stripIdx m t ≤ m - 1 :=
  Nat.min_le_right _ _

private lemma stripIdx_bounds {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (stripIdx m t : ℝ) ≤ (m : ℝ) * t ∧ (m : ℝ) * t ≤ (stripIdx m t : ℝ) + 1 := by
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnn : 0 ≤ (m : ℝ) * t := mul_nonneg hm_nn ht.1
  have hle_m : (m : ℝ) * t ≤ (m : ℝ) := by nlinarith [ht.2]
  by_cases hlt : Nat.floor ((m : ℝ) * t) ≤ m - 1
  · have hsq : stripIdx m t = Nat.floor ((m : ℝ) * t) := min_eq_left hlt
    rw [hsq]
    exact ⟨Nat.floor_le hnn, (Nat.lt_floor_add_one _).le⟩
  · have hsq : stripIdx m t = m - 1 := min_eq_right (Nat.le_of_not_ge hlt)
    have hfl_ge : m - 1 ≤ Nat.floor ((m : ℝ) * t) := by omega
    have hq_cast : (stripIdx m t : ℝ) + 1 = (m : ℝ) := by
      rw [hsq, Nat.cast_sub hm, Nat.cast_one]; ring
    refine ⟨?_, hq_cast.symm ▸ hle_m⟩
    rw [hsq]
    exact (Nat.cast_le.mpr hfl_ge).trans (Nat.floor_le hnn)

private lemma abs_coord0_sub_le_of_stripIdx_le {m : ℕ} (hm : 1 ≤ m)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ EuclideanSpace.unitCube 2)
    (hq : q ∈ EuclideanSpace.unitCube 2) (hs : stripIdx m (p 0) ≤ stripIdx m (q 0)) :
    |p 0 - q 0| ≤ (1 + (stripIdx m (q 0) : ℝ) - (stripIdx m (p 0) : ℝ)) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hp0 := stripIdx_bounds hm (hp 0)
  have hq0 := stripIdx_bounds hm (hq 0)
  have hs_real : (stripIdx m (p 0) : ℝ) ≤ (stripIdx m (q 0) : ℝ) := Nat.cast_le.mpr hs
  have hmul : |(m : ℝ) * (p 0 - q 0)| ≤ 1 + (stripIdx m (q 0) : ℝ) - (stripIdx m (p 0) : ℝ) := by
    rw [mul_sub, abs_le]
    exact ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hm_pos] at hmul
  exact (le_div_iff₀' hm_pos).mpr hmul

private noncomputable def stripPotential (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (-1 : ℝ) ^ stripIdx m (p 0) * p 1 + 3 * (stripIdx m (p 0) : ℝ)

private lemma abs_coord1_sub_le_stripPotential_sub {m : ℕ}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ EuclideanSpace.unitCube 2)
    (hq : q ∈ EuclideanSpace.unitCube 2)
    (hlex : toLex (stripIdx m (p 0), if stripIdx m (p 0) % 2 = 0 then p 1 else -p 1) ≤
      toLex (stripIdx m (q 0), if stripIdx m (q 0) % 2 = 0 then q 1 else -q 1)) :
    |p 1 - q 1| ≤ stripPotential m q - stripPotential m p := by
  rw [Prod.Lex.le_iff] at hlex
  rcases hlex with hslt | ⟨hseq, hy⟩
  · simp only [ofLex_toLex] at hslt
    have hs_succ : (stripIdx m (p 0) : ℝ) + 1 ≤ (stripIdx m (q 0) : ℝ) := by exact_mod_cast hslt
    have hp1 := hp 1
    have hq1 := hq 1
    have habs1 : |p 1 - q 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hp1.1, hq1.2], by linarith [hp1.2, hq1.1]⟩
    have hpow_le : ∀ (k : ℕ) {y : ℝ}, y ∈ Icc (0 : ℝ) 1 → |(-1 : ℝ) ^ k * y| ≤ 1 := by
      intro k y hy
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hy.1]
      exact hy.2
    have hbp := abs_le.mp (hpow_le (stripIdx m (p 0)) hp1)
    have hbq := abs_le.mp (hpow_le (stripIdx m (q 0)) hq1)
    dsimp only [stripPotential]
    linarith
  · simp only [ofLex_toLex] at hseq hy
    rw [hseq] at hy
    dsimp only [stripPotential]
    rw [hseq]
    by_cases hev : stripIdx m (q 0) % 2 = 0
    · simp only [hev, ↓reduceIte] at hy
      have hpow : (-1 : ℝ) ^ stripIdx m (q 0) = 1 := (Nat.even_iff.mpr hev).neg_one_pow
      rw [hpow, one_mul, one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy)]
      linarith
    · have hodd : stripIdx m (q 0) % 2 = 1 := by omega
      simp only [hev, ↓reduceIte] at hy
      have hpow : (-1 : ℝ) ^ stripIdx m (q 0) = -1 := (Nat.odd_iff.mpr hodd).neg_one_pow
      rw [hpow, abs_of_nonneg (by linarith : 0 ≤ p 1 - q 1)]
      linarith

private lemma stripPotential_bounds {m : ℕ} (hm : 1 ≤ m) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ EuclideanSpace.unitCube 2) :
    -1 ≤ stripPotential m p ∧ stripPotential m p ≤ 3 * (m : ℝ) - 2 := by
  have hp1 := hp 1
  have habs : |(-1 : ℝ) ^ stripIdx m (p 0) * p 1| ≤ 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hp1.1]
    exact hp1.2
  have hb := abs_le.mp habs
  have hs_nn : (0 : ℝ) ≤ (stripIdx m (p 0) : ℝ) := Nat.cast_nonneg _
  have hs_le : (stripIdx m (p 0) : ℝ) ≤ (m : ℝ) - 1 := by
    have h1 : (stripIdx m (p 0) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (stripIdx_le m (p 0))
    rwa [Nat.cast_sub hm, Nat.cast_one] at h1
  dsimp only [stripPotential]
  exact ⟨by linarith, by linarith⟩

/-- **Strip-serpentine Euclidean TSP upper bound**: any `n` points in `[0, 1]^2` admit a closed
tour of length at most `4 * √n + 5`. -/
theorem euclideanTourLength_le_four_mul_sqrt_add_five {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} (hx : ∀ i, x i ∈ EuclideanSpace.unitCube 2) :
    euclideanTourLength x ≤ 4 * Real.sqrt n + 5 := by
  cases n with
  | zero =>
    rw [euclideanTourLength_zero]
    positivity
  | succ k =>
    let m : ℕ := Nat.sqrt k + 1
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hk_le_sq : k + 1 ≤ m ^ 2 := by
      have hlt : k < (Nat.sqrt k + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt k
      dsimp only [m]
      omega
    have hsq_lt : (m - 1) ^ 2 < k + 1 := by
      have hle : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
      have hm_sub : m - 1 = Nat.sqrt k := Nat.add_sub_cancel (Nat.sqrt k) 1
      rw [hm_sub, sq]
      exact Nat.lt_succ_of_le hle
    have hsqrt_le_m : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      have hk_cast : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hk_le_sq
      by_contra! hlt
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (k + 1))]
    have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) + 1 := by
      have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
      have hlt_cast : ((m - 1 : ℕ) : ℝ) ^ 2 < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hsq_lt
      rw [hm_sub] at hlt_cast
      by_contra! hgt
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (k + 1)), Real.sqrt_nonneg ((k + 1 : ℕ) : ℝ)]
    let Φ : Fin (k + 1) → ℕ ×ₗ ℝ := fun i ↦
      toLex (stripIdx m (x i 0), if stripIdx m (x i 0) % 2 = 0 then x i 1 else -x i 1)
    let σ : Equiv.Perm (Fin (k + 1)) := Tuple.sort Φ
    have hstep_lex : ∀ i : Fin k, Φ (σ i.castSucc) ≤ Φ (σ i.succ) := fun i ↦
      Tuple.monotone_sort Φ (Fin.castSucc_le_succ i)
    have hstep_s : ∀ i : Fin k, stripIdx m (x (σ i.castSucc) 0) ≤ stripIdx m (x (σ i.succ) 0) :=
      fun i ↦ by
        have h := hstep_lex i
        rw [Prod.Lex.le_iff] at h
        rcases h with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
    have hsum0 :
        ∑ i : Fin k, |x (σ i.castSucc) 0 - x (σ i.succ) 0| ≤
          ((k + 1 : ℕ) : ℝ) / (m : ℝ) + 1 := by
      have hterm : ∀ i : Fin k,
          |x (σ i.castSucc) 0 - x (σ i.succ) 0| ≤
            (1 + (stripIdx m (x (σ i.succ) 0) : ℝ) -
              (stripIdx m (x (σ i.castSucc) 0) : ℝ)) / (m : ℝ) := fun i ↦
        abs_coord0_sub_le_of_stripIdx_le hm1 (hx _) (hx _) (hstep_s i)
      calc
        ∑ i : Fin k, |x (σ i.castSucc) 0 - x (σ i.succ) 0|
            ≤ ∑ i : Fin k,
                (1 + (stripIdx m (x (σ i.succ) 0) : ℝ) -
                  (stripIdx m (x (σ i.castSucc) 0) : ℝ)) / (m : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : Fin k, ((1 : ℝ) + ((stripIdx m (x (σ i.succ) 0) : ℝ) -
              (stripIdx m (x (σ i.castSucc) 0) : ℝ)))) / (m : ℝ) := by
              rw [← Finset.sum_div]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
        _ = ((∑ _i : Fin k, (1 : ℝ)) +
              ∑ i : Fin k, ((stripIdx m (x (σ i.succ) 0) : ℝ) -
                (stripIdx m (x (σ i.castSucc) 0) : ℝ))) / (m : ℝ) := by
              rw [Finset.sum_add_distrib]
        _ = ((k : ℝ) + ((stripIdx m (x (σ (Fin.last k)) 0) : ℝ) -
              (stripIdx m (x (σ 0) 0) : ℝ))) / (m : ℝ) := by
              rw [sum_fin_succ_sub (fun j ↦ (stripIdx m (x (σ j) 0) : ℝ))]
              simp
        _ ≤ (((k + 1 : ℕ) : ℝ) + (m : ℝ)) / (m : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hm_pos.le
              have hs_last : (stripIdx m (x (σ (Fin.last k)) 0) : ℝ) ≤ (m : ℝ) - 1 := by
                have h1 : (stripIdx m (x (σ (Fin.last k)) 0) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) :=
                  Nat.cast_le.mpr (stripIdx_le m _)
                rwa [Nat.cast_sub hm1, Nat.cast_one] at h1
              have hs_zero : (0 : ℝ) ≤ (stripIdx m (x (σ 0) 0) : ℝ) := Nat.cast_nonneg _
              push_cast
              linarith
        _ = ((k + 1 : ℕ) : ℝ) / (m : ℝ) + 1 := by
              rw [add_div, div_self hm_pos.ne']
    have hsum1 :
        ∑ i : Fin k, |x (σ i.castSucc) 1 - x (σ i.succ) 1| ≤ 3 * (m : ℝ) - 1 := by
      calc
        ∑ i : Fin k, |x (σ i.castSucc) 1 - x (σ i.succ) 1|
            ≤ ∑ i : Fin k,
                (stripPotential m (x (σ i.succ)) - stripPotential m (x (σ i.castSucc))) :=
              Finset.sum_le_sum fun i _ ↦
                abs_coord1_sub_le_stripPotential_sub (hx _) (hx _) (hstep_lex i)
        _ = stripPotential m (x (σ (Fin.last k))) - stripPotential m (x (σ 0)) :=
              sum_fin_succ_sub (fun j ↦ stripPotential m (x (σ j)))
        _ ≤ 3 * (m : ℝ) - 1 := by
              linarith [(stripPotential_bounds hm1 (hx (σ (Fin.last k)))).2,
                (stripPotential_bounds hm1 (hx (σ 0))).1]
    have hclose : dist (x (σ (Fin.last k))) (x (σ 0)) ≤ 2 := by
      have hd : dist (x (σ (Fin.last k))) (x (σ 0)) ≤ Real.sqrt (2 : ℕ) :=
        EuclideanSpace.dist_le_sqrt_of_mem_unitCube (hx _) (hx _)
      have hsq2 : Real.sqrt (2 : ℕ) ≤ 2 := by
        rw [Nat.cast_ofNat]
        calc
          Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := Real.sqrt_sq two_pos.le
      exact hd.trans hsq2
    have hdiv_le : ((k + 1 : ℕ) : ℝ) / (m : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hm_pos]
      calc
        ((k + 1 : ℕ) : ℝ) = Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) :=
          (Real.mul_self_sqrt (Nat.cast_nonneg (k + 1))).symm
        _ ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_le_m (Real.sqrt_nonneg _)
    calc
      euclideanTourLength x ≤ cycleTourLength x σ := euclideanTourLength_le_cycleTourLength x σ
      _ = (∑ i : Fin k, dist (x (σ i.castSucc)) (x (σ i.succ))) +
            dist (x (σ (Fin.last k))) (x (σ 0)) := cycleTourLength_eq_sum_fin_succ x σ
      _ ≤ (∑ i : Fin k, (|x (σ i.castSucc) 0 - x (σ i.succ) 0| +
            |x (σ i.castSucc) 1 - x (σ i.succ) 1|)) + 2 :=
            add_le_add (Finset.sum_le_sum fun i _ ↦ dist_fin2_le_abs_add_abs _ _) hclose
      _ = (∑ i : Fin k, |x (σ i.castSucc) 0 - x (σ i.succ) 0|) +
            (∑ i : Fin k, |x (σ i.castSucc) 1 - x (σ i.succ) 1|) + 2 := by
            rw [Finset.sum_add_distrib]
      _ ≤ (((k + 1 : ℕ) : ℝ) / (m : ℝ) + 1) + (3 * (m : ℝ) - 1) + 2 := by linarith
      _ = ((k + 1 : ℕ) : ℝ) / (m : ℝ) + 3 * (m : ℝ) + 2 := by ring
      _ ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) + 3 * (Real.sqrt ((k + 1 : ℕ) : ℝ) + 1) + 2 := by
            linarith
      _ = 4 * Real.sqrt ((k + 1 : ℕ) : ℝ) + 5 := by ring

/-- **Linear-in-`√n` planar TSP upper bound**: any `n ≥ 1` points in `[0, 1]^2` admit a closed
tour of length at most `9 * √n`. -/
theorem euclideanTourLength_le_nine_mul_sqrt {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} (hx : ∀ i, x i ∈ EuclideanSpace.unitCube 2) :
    euclideanTourLength x ≤ 9 * Real.sqrt n := by
  have h1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  linarith [euclideanTourLength_le_four_mul_sqrt_add_five hx]

end SerpentineBound

/-! ### 2. Binomial region-hitting lower-tail Chernoff bounds -/

section RegionChernoff

/-- **Binomial region-hitting lower-tail Chernoff bound**: for `n` independent uniform points
in `[0, 1]^2`, a measurable region `A`, and `0 ≤ k ≤ n * p` where
`p = (EuclideanSpace.unitCubeMeasure 2).real A`, the probability that at most `k` points fall in `A`
is at most `exp(k - k^2 / (2 * n * p) - n * p / 2)`. -/
theorem measureReal_card_filter_mem_le_exp_chernoff
    {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin 2))} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) {k : ℝ} (hk0 : 0 ≤ k)
    (hk : k ≤ (n : ℝ) * (EuclideanSpace.unitCubeMeasure 2).real A) :
    (Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2).real
        {x | ((Finset.univ.filter fun i ↦ x i ∈ A).card : ℝ) ≤ k} ≤
      Real.exp k *
        Real.exp (-(k ^ 2 / (2 * (n : ℝ) * (EuclideanSpace.unitCubeMeasure 2).real A))) *
        Real.exp (-((n : ℝ) * (EuclideanSpace.unitCubeMeasure 2).real A / 2)) := by
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.unitCubeMeasure 2
  let μ : Measure (Fin n → EuclideanSpace ℝ (Fin 2)) := Measure.pi fun _ : Fin n ↦ ν
  let p : ℝ := ν.real A
  let m : ℝ := (n : ℝ) * p
  have hm_nn : 0 ≤ m := mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · have hk_eq : k = 0 := le_antisymm (hk.trans_eq hm0.symm) hk0
    have hm_eq : (n : ℝ) * ν.real A = 0 := hm0.symm
    rw [hk_eq, hm_eq]
    simp only [Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, neg_zero, mul_one]
    exact measureReal_le_one
  · let X : Fin n → (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun i x ↦ A.indicator (fun _ ↦ (1 : ℝ)) (x i)
    have hmeas_ind : Measurable (A.indicator (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))) :=
      measurable_const.indicator hA
    have h_indep : iIndepFun X μ :=
      iIndepFun_pi fun _ ↦ hmeas_ind.aemeasurable
    have hX : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X i) μ := fun i _ ↦
      hmeas_ind.comp_aemeasurable (measurable_pi_apply i).aemeasurable
    have h01 : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ x ∂μ, X i x ∈ Icc (0 : ℝ) 1 := by
      intro i _
      refine ae_of_all μ fun x ↦ ?_
      dsimp only [X]
      by_cases hxi : x i ∈ A
      · simp [hxi]
      · simp [hxi]
    have hsum_X : ∀ x : Fin n → EuclideanSpace ℝ (Fin 2),
        ∑ i ∈ (Finset.univ : Finset (Fin n)), X i x =
          ((Finset.univ.filter fun i ↦ x i ∈ A).card : ℝ) := by
      intro x
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [X]
      by_cases hxi : x i ∈ A <;> simp [hxi]
    have hint_X : ∀ i : Fin n, μ[X i] = p := by
      intro i
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) i
      change ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) (x i) ∂μ = ν.real A
      have hint : ∫ y, A.indicator (fun _ ↦ (1 : ℝ)) y ∂Measure.map (Function.eval i) μ =
          ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) (x i) ∂μ :=
        integral_map hmp.aemeasurable hmeas_ind.aestronglyMeasurable
      rw [hmp.map_eq, integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one] at hint
      exact hint.symm
    have hsum_int : ∑ i ∈ (Finset.univ : Finset (Fin n)), μ[X i] = m := by
      simp_rw [hint_X]
      simp [m]
    let δ : ℝ := 1 - k / m
    have hδ : 0 ≤ δ := sub_nonneg.mpr ((div_le_one hm_pos).mpr hk)
    have hthresh : (1 - δ) * ∑ i ∈ (Finset.univ : Finset (Fin n)), μ[X i] = k := by
      rw [hsum_int]
      dsimp only [δ]
      rw [sub_sub_cancel, div_mul_cancel₀ _ hm_pos.ne']
    have hset : {x : Fin n → EuclideanSpace ℝ (Fin 2) |
          ((Finset.univ.filter fun i ↦ x i ∈ A).card : ℝ) ≤ k} =
        {x : Fin n → EuclideanSpace ℝ (Fin 2) |
          ∑ i ∈ (Finset.univ : Finset (Fin n)), X i x ≤
            (1 - δ) * ∑ i ∈ (Finset.univ : Finset (Fin n)), μ[X i]} := by
      ext x
      simp only [mem_ofPred_eq, hsum_X, hthresh]
    have hchern := h_indep.measureReal_sum_le_one_sub_mul_le_exp
      (s := Finset.univ) hX h01 hδ
    rw [← hset, hsum_int] at hchern
    refine hchern.trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hm_ne : m ≠ 0 := hm_pos.ne'
    have hmul_assoc : 2 * (n : ℝ) * ν.real A = 2 * m := by
      dsimp only [m, p]
      ring
    have hm_eq : (n : ℝ) * ν.real A = m := rfl
    rw [hmul_assoc, hm_eq]
    dsimp only [δ]
    field_simp [hm_ne]
    ring

/-- **Natural-number binomial region-hitting lower-tail Chernoff bound**: corollary of
`ProbabilityTheory.measureReal_card_filter_mem_le_exp_chernoff` for integer thresholds `k : ℕ`. -/
theorem measureReal_card_filter_mem_le_exp_chernoff_nat
    {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin 2))} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) {k : ℕ}
    (hk : (k : ℝ) ≤ (n : ℝ) * (EuclideanSpace.unitCubeMeasure 2).real A) :
    (Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2).real
        {x | (Finset.univ.filter fun i ↦ x i ∈ A).card ≤ k} ≤
      Real.exp (k : ℝ) *
        Real.exp (-((k : ℝ) ^ 2 / (2 * (n : ℝ) * (EuclideanSpace.unitCubeMeasure 2).real A))) *
        Real.exp (-((n : ℝ) * (EuclideanSpace.unitCubeMeasure 2).real A / 2)) := by
  have hset : {x : Fin n → EuclideanSpace ℝ (Fin 2) |
        (Finset.univ.filter fun i ↦ x i ∈ A).card ≤ k} =
      {x : Fin n → EuclideanSpace ℝ (Fin 2) |
        ((Finset.univ.filter fun i ↦ x i ∈ A).card : ℝ) ≤ (k : ℝ)} := by
    ext x
    simp only [mem_ofPred_eq, Nat.cast_le]
  rw [hset]
  exact measureReal_card_filter_mem_le_exp_chernoff hA (Nat.cast_nonneg k) hk

end RegionChernoff

/-! ### 3. Independent uniform spacing expectation -/

section UniformSpacing

private lemma intervalIntegral_abs_sub_unit (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∫ v in (0 : ℝ)..1, |u - v|) = u ^ 2 - u + 1 / 2 := by
  have hint_abs : IntervalIntegrable (fun v ↦ |u - v|) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hu_mem : u ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact ⟨hu0, hu1⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_abs.mono_set (uIcc_subset_uIcc left_mem_uIcc hu_mem))
    (hint_abs.mono_set (uIcc_subset_uIcc hu_mem right_mem_uIcc))
  have hleft : (∫ v in (0 : ℝ)..u, |u - v|) = u ^ 2 / 2 := by
    have hcongr : (∫ v in (0 : ℝ)..u, |u - v|) = ∫ v in (0 : ℝ)..u, (u - v) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le hu0] at hv
      exact abs_of_nonneg (sub_nonneg.mpr hv.2)
    have hint_id : IntervalIntegrable (fun v : ℝ ↦ v) volume 0 u :=
      (by fun_prop : Continuous fun v : ℝ ↦ v).intervalIntegrable 0 u
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hint_id,
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul, sub_zero]
    ring
  have hright : (∫ v in u..1, |u - v|) = (1 - u) ^ 2 / 2 := by
    have hcongr : (∫ v in u..1, |u - v|) = ∫ v in u..1, (v - u) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le hu1] at hv
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hv.1)
    have hint_id : IntervalIntegrable (fun v : ℝ ↦ v) volume u 1 :=
      (by fun_prop : Continuous fun v : ℝ ↦ v).intervalIntegrable u 1
    rw [hcongr, intervalIntegral.integral_sub hint_id intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul, one_pow]
    ring
  rw [← hsplit, hleft, hright]
  ring

private lemma integral_prod_uniformMeasure_zero_one_abs_sub :
    (∫ p : ℝ × ℝ, |p.1 - p.2|
      ∂((TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1))) =
      1 / 3 := by
  have h01 : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioc (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul]
    norm_num
  rw [h01]
  have hint_on : IntegrableOn (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (Ioc (0 : ℝ) 1 ×ˢ Ioc 0 1)
      (volume.prod volume) :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ |p.1 - p.2|).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict (Ioc (0 : ℝ) 1) (Ioc (0 : ℝ) 1)]
    exact hint_on
  rw [MeasureTheory.integral_prod _ hint_prod]
  have hinner : ∀ u : ℝ,
      (∫ v : ℝ, |u - v| ∂(volume.restrict (Ioc (0 : ℝ) 1))) = ∫ v in (0 : ℝ)..1, |u - v| :=
    fun u ↦ (intervalIntegral.integral_of_le zero_le_one).symm
  simp_rw [hinner]
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hcongr : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, |u - v|) =
      ∫ u in (0 : ℝ)..1, (u ^ 2 - u + 1 / 2) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    exact intervalIntegral_abs_sub_unit u hu.1 hu.2
  rw [hcongr]
  have hint0 : IntervalIntegrable (fun u : ℝ ↦ u ^ 2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ u) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_add (hint0.sub hint1) hint2,
    intervalIntegral.integral_sub hint0 hint1,
    integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num

/-- **Independent uniform spacing expectation**: if `X` and `Y` are independent random variables
with common law `TauCeti.Probability.uniformMeasure a b` (`a < b`), then
`∫ ω, |X ω - Y ω| ∂P = (b - a) / 3`. -/
theorem integral_abs_sub_of_indepFun_uniformMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℝ} (hab : a < b) {X Y : Ω → ℝ}
    (hX : HasLaw X (TauCeti.Probability.uniformMeasure a b) P)
    (hY : HasLaw Y (TauCeti.Probability.uniformMeasure a b) P)
    (hindep : IndepFun X Y P) :
    ∫ ω, |X ω - Y ω| ∂P = (b - a) / 3 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hlaw_pair := hindep.hasLaw_prod hX hY
  have hcont_abs : Continuous (fun p : ℝ × ℝ ↦ |p.1 - p.2|) := by fun_prop
  have hstep1 : (∫ ω, |X ω - Y ω| ∂P) =
      ∫ p : ℝ × ℝ, |p.1 - p.2|
        ∂((TauCeti.Probability.uniformMeasure a b).prod
          (TauCeti.Probability.uniformMeasure a b)) :=
    hlaw_pair.integral_comp (f := fun p : ℝ × ℝ ↦ |p.1 - p.2|)
      hcont_abs.aestronglyMeasurable
  let φ : ℝ → ℝ := fun u ↦ a + (b - a) * u
  have hφ : MeasurePreserving φ (TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformMeasure a b) :=
    ⟨by fun_prop, TauCeti.Probability.map_uniformMeasure_affine hab⟩
  have hprod : MeasurePreserving (Prod.map φ φ)
      ((TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1))
      ((TauCeti.Probability.uniformMeasure a b).prod (TauCeti.Probability.uniformMeasure a b)) :=
    hφ.prod hφ
  have hstep2 :
      (∫ p : ℝ × ℝ, |p.1 - p.2|
        ∂((TauCeti.Probability.uniformMeasure a b).prod
          (TauCeti.Probability.uniformMeasure a b))) =
      ∫ p : ℝ × ℝ, |(b - a) * (p.1 - p.2)|
        ∂((TauCeti.Probability.uniformMeasure 0 1).prod
          (TauCeti.Probability.uniformMeasure 0 1)) := by
    rw [← hprod.map_eq, integral_map hprod.aemeasurable hcont_abs.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [Prod.map, φ]
    congr 1
    ring
  rw [hstep1, hstep2]
  have habs_mul : (fun p : ℝ × ℝ ↦ |(b - a) * (p.1 - p.2)|) =
      fun p : ℝ × ℝ ↦ (b - a) * |p.1 - p.2| := by
    ext p
    rw [abs_mul, abs_of_pos hba]
  rw [habs_mul, integral_const_mul, integral_prod_uniformMeasure_zero_one_abs_sub]
  ring

end UniformSpacing

/-! ### 4. Almost-sure general position and off-grid properties on [0, 1]^2 -/

section GeneralPosition

private noncomputable def finTwoEuclideanEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_finTwoEuclideanEquiv :
    MeasurePreserving finTwoEuclideanEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  (measurePreserving_finTwoArrow (volume : Measure ℝ)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma unitCubeMeasure_le_volume (d : ℕ) :
    EuclideanSpace.unitCubeMeasure d ≤ (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [EuclideanSpace.unitCubeMeasure_def]
  exact Measure.restrict_le_self

private lemma unitCubeMeasure_coord_eq_zero (c : Fin 2) (t : ℝ) :
    EuclideanSpace.unitCubeMeasure 2 {p : EuclideanSpace ℝ (Fin 2) | p c = t} = 0 := by
  have hle : EuclideanSpace.unitCubeMeasure 2 {p : EuclideanSpace ℝ (Fin 2) | p c = t} ≤
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) {p : EuclideanSpace ℝ (Fin 2) | p c = t} :=
    unitCubeMeasure_le_volume 2 _
  refine nonpos_iff_eq_zero.mp (hle.trans_eq ?_)
  fin_cases c
  · change (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        {p : EuclideanSpace ℝ (Fin 2) | p 0 = t} = 0
    have hpre : finTwoEuclideanEquiv ⁻¹' (({t} : Set ℝ) ×ˢ univ) =
        {p : EuclideanSpace ℝ (Fin 2) | p 0 = t} := by
      ext p
      simp [finTwoEuclideanEquiv]
    have hm : MeasurableSet (({t} : Set ℝ) ×ˢ (univ : Set ℝ)) :=
      (measurableSet_singleton t).prod MeasurableSet.univ
    rw [← hpre, measurePreserving_finTwoEuclideanEquiv.measure_preimage hm.nullMeasurableSet,
      Measure.prod_prod, Real.volume_singleton, zero_mul]
  · change (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        {p : EuclideanSpace ℝ (Fin 2) | p 1 = t} = 0
    have hpre : finTwoEuclideanEquiv ⁻¹' ((univ : Set ℝ) ×ˢ ({t} : Set ℝ)) =
        {p : EuclideanSpace ℝ (Fin 2) | p 1 = t} := by
      ext p
      simp [finTwoEuclideanEquiv]
    have hm : MeasurableSet ((univ : Set ℝ) ×ˢ ({t} : Set ℝ)) :=
      MeasurableSet.univ.prod (measurableSet_singleton t)
    rw [← hpre, measurePreserving_finTwoEuclideanEquiv.measure_preimage hm.nullMeasurableSet,
      Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma ae_eval_ne_unitCubeMeasure_pi {ι : Type*} [Fintype ι] {a b : ι} (hab : a ≠ b) :
    ∀ᵐ y ∂(Measure.pi fun _ : ι ↦ EuclideanSpace.unitCubeMeasure 2), y a ≠ y b := by
  let ν := EuclideanSpace.unitCubeMeasure 2
  rw [ae_iff]
  have hmp := TauCeti.measurePreserving_eval_pair (fun _ : ι ↦ ν) hab
  let diag : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := {q | q.1 = q.2}
  have hdiag : MeasurableSet diag := measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : (fun y : ι → EuclideanSpace ℝ (Fin 2) ↦ (y a, y b)) ⁻¹' diag =
      {y : ι → EuclideanSpace ℝ (Fin 2) | ¬ y a ≠ y b} := by
    ext y
    simp [diag]
  rw [← hpre, hmp.measure_preimage hdiag.nullMeasurableSet, Measure.prod_apply hdiag]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hdiag)).2
    (ae_of_all _ fun u ↦ ?_)
  have hslice : Prod.mk u ⁻¹' diag = ({u} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext v
    simp [diag, eq_comm]
  simp only [Pi.zero_apply]
  rw [hslice]
  exact EuclideanSpace.unitCubeMeasure_singleton (by decide) u

private lemma unitCubeMeasure_planarCross_eq_zero {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hne : p₁ ≠ p₂) :
    EuclideanSpace.unitCubeMeasure 2
      {p₃ : EuclideanSpace ℝ (Fin 2) |
        EuclideanGeometry.planarCross (p₂ - p₁) (p₃ - p₁) = 0} = 0 := by
  have hle : EuclideanSpace.unitCubeMeasure 2
      {p₃ : EuclideanSpace ℝ (Fin 2) |
        EuclideanGeometry.planarCross (p₂ - p₁) (p₃ - p₁) = 0} ≤
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        {p₃ : EuclideanSpace ℝ (Fin 2) |
          EuclideanGeometry.planarCross (p₂ - p₁) (p₃ - p₁) = 0} :=
    unitCubeMeasure_le_volume 2 _
  refine nonpos_iff_eq_zero.mp (hle.trans_eq ?_)
  let S : Set (ℝ × ℝ) :=
    {q | (p₂ 0 - p₁ 0) * (q.2 - p₁ 1) - (p₂ 1 - p₁ 1) * (q.1 - p₁ 0) = 0}
  have hS : MeasurableSet S := measurableSet_eq_fun (by fun_prop) measurable_const
  have hpre : finTwoEuclideanEquiv ⁻¹' S =
      {p₃ : EuclideanSpace ℝ (Fin 2) |
        EuclideanGeometry.planarCross (p₂ - p₁) (p₃ - p₁) = 0} := by
    ext p₃
    simp [S, finTwoEuclideanEquiv, EuclideanGeometry.planarCross_def]
  rw [← hpre, measurePreserving_finTwoEuclideanEquiv.measure_preimage hS.nullMeasurableSet]
  have hcoord : p₂ 0 - p₁ 0 ≠ 0 ∨ p₂ 1 - p₁ 1 ≠ 0 := by
    by_contra! hboth
    apply hne
    ext c
    fin_cases c
    · exact sub_eq_zero.mp hboth.1 |>.symm
    · exact sub_eq_zero.mp hboth.2 |>.symm
  rcases hcoord with hx0 | hy0
  · rw [Measure.prod_apply hS]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)).2
      (ae_of_all _ fun u ↦ ?_)
    have hslice : Prod.mk u ⁻¹' S =
        {p₁ 1 + (p₂ 1 - p₁ 1) * (u - p₁ 0) / (p₂ 0 - p₁ 0)} := by
      ext v
      simp only [mem_preimage, mem_ofPred_eq, S, mem_singleton_iff]
      constructor
      · intro h
        have hmul : (p₂ 0 - p₁ 0) * (v - p₁ 1) = (p₂ 1 - p₁ 1) * (u - p₁ 0) := sub_eq_zero.mp h
        have hdiv : v - p₁ 1 = (p₂ 1 - p₁ 1) * (u - p₁ 0) / (p₂ 0 - p₁ 0) :=
          eq_div_of_mul_eq hx0 (by linarith)
        linarith
      · intro hv
        have hdiv : v - p₁ 1 = (p₂ 1 - p₁ 1) * (u - p₁ 0) / (p₂ 0 - p₁ 0) := by linarith
        rw [hdiv, mul_div_cancel₀ _ hx0, sub_self]
    simp only [Pi.zero_apply]
    rw [hslice, Real.volume_singleton]
  · rw [Measure.prod_apply_symm hS]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS)).2
      (ae_of_all _ fun v ↦ ?_)
    have hslice : (·, v) ⁻¹' S =
        {p₁ 0 + (p₂ 0 - p₁ 0) * (v - p₁ 1) / (p₂ 1 - p₁ 1)} := by
      ext u
      simp only [mem_preimage, mem_ofPred_eq, S, mem_singleton_iff]
      constructor
      · intro h
        have hmul : (p₂ 1 - p₁ 1) * (u - p₁ 0) = (p₂ 0 - p₁ 0) * (v - p₁ 1) :=
          (sub_eq_zero.mp h).symm
        have hdiv : u - p₁ 0 = (p₂ 0 - p₁ 0) * (v - p₁ 1) / (p₂ 1 - p₁ 1) :=
          eq_div_of_mul_eq hy0 (by linarith)
        linarith
      · intro hu
        have hdiv : u - p₁ 0 = (p₂ 0 - p₁ 0) * (v - p₁ 1) / (p₂ 1 - p₁ 1) := by linarith
        rw [hdiv, mul_div_cancel₀ _ hy0, sub_self]
    simp only [Pi.zero_apply]
    rw [hslice, Real.volume_singleton]

/-- Under the $n$-fold product of `EuclideanSpace.unitCubeMeasure 2`, any two distinct points
`x i` and `x j` almost surely have distinct `c`-th coordinates. -/
theorem ae_coord_ne_unitCubeMeasure_pi {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : Fin 2) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2), x i c ≠ x j c := by
  let ν := EuclideanSpace.unitCubeMeasure 2
  rw [ae_iff]
  have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ ν) hij
  let bad : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := {q | q.1 c = q.2 c}
  have hbad : MeasurableSet bad :=
    measurableSet_eq_fun ((EuclideanSpace.proj c).continuous.measurable.comp measurable_fst)
      ((EuclideanSpace.proj c).continuous.measurable.comp measurable_snd)
  have hpre : (fun x : Fin n → EuclideanSpace ℝ (Fin 2) ↦ (x i, x j)) ⁻¹' bad =
      {x : Fin n → EuclideanSpace ℝ (Fin 2) | ¬ x i c ≠ x j c} := by
    ext x
    simp [bad]
  rw [← hpre, hmp.measure_preimage hbad.nullMeasurableSet, Measure.prod_apply hbad]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hbad)).2
    (ae_of_all _ fun u ↦ ?_)
  have hslice : Prod.mk u ⁻¹' bad = {v : EuclideanSpace ℝ (Fin 2) | v c = u c} := by
    ext v
    simp [bad, eq_comm]
  simp only [Pi.zero_apply]
  rw [hslice]
  exact unitCubeMeasure_coord_eq_zero c (u c)

/-- Under the $n$-fold product of `EuclideanSpace.unitCubeMeasure 2`, the point assignment
`x : Fin n → EuclideanSpace ℝ (Fin 2)` is almost surely injective. -/
theorem ae_injective_unitCubeMeasure_pi (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2),
      Function.Injective x := by
  change ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2),
    ∀ i j : Fin n, x i = x j → i = j
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact ae_of_all _ fun _ _ ↦ hij
  · filter_upwards [ae_coord_ne_unitCubeMeasure_pi hij 0] with x hx hxeq
    exact absurd (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxeq) hx

/-- Under the $n$-fold product of `EuclideanSpace.unitCubeMeasure 2`, any three pairwise distinct
points `x i`, `x j`, `x k` almost surely have nonzero planar cross product
`EuclideanGeometry.planarCross (x j - x i) (x k - x i) ≠ 0`. -/
theorem ae_planarCross_ne_zero_unitCubeMeasure_pi {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2),
      EuclideanGeometry.planarCross (x j - x i) (x k - x i) ≠ 0 := by
  classical
  let ν := EuclideanSpace.unitCubeMeasure 2
  rw [ae_iff]
  let idxI : {r : Fin n // r ≠ k} := ⟨i, hik⟩
  let idxJ : {r : Fin n // r ≠ k} := ⟨j, hjk⟩
  let bad : Set (EuclideanSpace ℝ (Fin 2) × ({r : Fin n // r ≠ k} → EuclideanSpace ℝ (Fin 2))) :=
    {q | EuclideanGeometry.planarCross (q.2 idxJ - q.2 idxI) (q.1 - q.2 idxI) = 0}
  have hcoord : ∀ c : Fin 2, Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v c) := fun c ↦
    (EuclideanSpace.proj c).continuous
  have hcross_meas :
      Measurable fun q :
          EuclideanSpace ℝ (Fin 2) × ({r : Fin n // r ≠ k} → EuclideanSpace ℝ (Fin 2)) ↦
        EuclideanGeometry.planarCross (q.2 idxJ - q.2 idxI) (q.1 - q.2 idxI) := by
    have h0j : Measurable fun q :
        EuclideanSpace ℝ (Fin 2) × ({r : Fin n // r ≠ k} → EuclideanSpace ℝ (Fin 2)) ↦
        (q.2 idxJ - q.2 idxI) 0 :=
      (hcoord 0).measurable.comp
        ((measurable_pi_apply idxJ).comp measurable_snd |>.sub
          ((measurable_pi_apply idxI).comp measurable_snd))
    have h1j : Measurable fun q :
        EuclideanSpace ℝ (Fin 2) × ({r : Fin n // r ≠ k} → EuclideanSpace ℝ (Fin 2)) ↦
        (q.2 idxJ - q.2 idxI) 1 :=
      (hcoord 1).measurable.comp
        ((measurable_pi_apply idxJ).comp measurable_snd |>.sub
          ((measurable_pi_apply idxI).comp measurable_snd))
    have h0k : Measurable fun q :
        EuclideanSpace ℝ (Fin 2) × ({r : Fin n // r ≠ k} → EuclideanSpace ℝ (Fin 2)) ↦
        (q.1 - q.2 idxI) 0 :=
      (hcoord 0).measurable.comp
        (measurable_fst.sub ((measurable_pi_apply idxI).comp measurable_snd))
    have h1k : Measurable fun q :
        EuclideanSpace ℝ (Fin 2) × ({r : Fin n // r ≠ k} → EuclideanSpace ℝ (Fin 2)) ↦
        (q.1 - q.2 idxI) 1 :=
      (hcoord 1).measurable.comp
        (measurable_fst.sub ((measurable_pi_apply idxI).comp measurable_snd))
    simp_rw [EuclideanGeometry.planarCross_def]
    exact (h0j.mul h1k).sub (h1j.mul h0k)
  have hbad : MeasurableSet bad := measurableSet_eq_fun hcross_meas measurable_const
  have hpre : (MeasurableEquiv.piSplitAt k fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) ⁻¹' bad =
      {x : Fin n → EuclideanSpace ℝ (Fin 2) |
        ¬ EuclideanGeometry.planarCross (x j - x i) (x k - x i) ≠ 0} := by
    ext x
    simp [bad, idxI, idxJ, MeasurableEquiv.piSplitAt_apply]
  have hsplit := TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ ν) k
  rw [← hpre, hsplit.measure_preimage hbad.nullMeasurableSet, Measure.prod_apply_symm hbad]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hbad)).2 ?_
  have hij_sub : idxI ≠ idxJ := fun h ↦ hij (congr_arg Subtype.val h)
  filter_upwards [ae_eval_ne_unitCubeMeasure_pi hij_sub] with y hy
  have hslice : (·, y) ⁻¹' bad =
      {p₃ : EuclideanSpace ℝ (Fin 2) |
        EuclideanGeometry.planarCross (y idxJ - y idxI) (p₃ - y idxI) = 0} := by
    ext p₃
    simp [bad]
  rw [hslice]
  exact unitCubeMeasure_planarCross_eq_zero hy

/-- Under the $n$-fold product of `EuclideanSpace.unitCubeMeasure 2`, every triple of distinct
indices `(i, j, k)` almost surely determines three non-collinear points `{x i, x j, x k}`. -/
theorem ae_not_collinear_unitCubeMeasure_pi (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2),
      ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        ¬ Collinear ℝ ({x i, x j, x k} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  rw [ae_all_iff]
  intro k
  by_cases hij : i = j
  · exact ae_of_all _ fun _ h _ _ ↦ absurd hij h
  by_cases hik : i = k
  · exact ae_of_all _ fun _ _ h _ ↦ absurd hik h
  by_cases hjk : j = k
  · exact ae_of_all _ fun _ _ _ h ↦ absurd hjk h
  filter_upwards [ae_planarCross_ne_zero_unitCubeMeasure_pi hij hik hjk] with x hx _ _ _
  exact (EuclideanGeometry.planarCross_ne_zero_iff_not_collinear (x i) (x j) (x k)).mp hx

/-- Under the $n$-fold product of `EuclideanSpace.unitCubeMeasure 2`, every point's coordinates
almost surely avoid any prescribed finite set `S : Finset ℝ`. -/
theorem ae_coord_not_mem_finset_unitCubeMeasure_pi (n : ℕ) (S : Finset ℝ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2),
      ∀ i : Fin n, x i 0 ∉ S ∧ x i 1 ∉ S := by
  let ν := EuclideanSpace.unitCubeMeasure 2
  rw [ae_all_iff]
  intro i
  have hsingle : ∀ c : Fin 2, ∀ᵐ p ∂ν, p c ∉ S := fun c ↦ by
    have hall : ∀ᵐ p ∂ν, ∀ t ∈ (S : Set ℝ), p c ≠ t := by
      rw [ae_ball_iff S.countable_toSet]
      intro t _
      rw [ae_iff]
      simpa using unitCubeMeasure_coord_eq_zero c t
    filter_upwards [hall] with p hp hmem
    exact hp _ hmem rfl
  have hboth : ∀ᵐ p ∂ν, p 0 ∉ S ∧ p 1 ∉ S := (hsingle 0).and (hsingle 1)
  exact (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving.ae hboth

/-- **Non-vacuity witness**: there exists a configuration of three points in
`EuclideanSpace.unitCube 2` that is injective, has all triples non-collinear, and satisfies the
strip-serpentine tour bound `euclideanTourLength x ≤ 9 * √3`. -/
theorem exists_nontrivial_generalPosition_unitSquare :
    ∃ x : Fin 3 → EuclideanSpace ℝ (Fin 2),
      (∀ i, x i ∈ EuclideanSpace.unitCube 2) ∧
        Function.Injective x ∧
        (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
          ¬ Collinear ℝ ({x i, x j, x k} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        euclideanTourLength x ≤ 9 * Real.sqrt 3 := by
  have hev : ∀ᵐ x ∂(Measure.pi fun _ : Fin 3 ↦ EuclideanSpace.unitCubeMeasure 2),
      (∀ i, x i ∈ EuclideanSpace.unitCube 2) ∧
        Function.Injective x ∧
        (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
          ¬ Collinear ℝ ({x i, x j, x k} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        euclideanTourLength x ≤ 9 * Real.sqrt 3 := by
    filter_upwards [EuclideanSpace.ae_mem_unitCube_pi 2 3,
      ae_injective_unitCubeMeasure_pi 3,
      ae_not_collinear_unitCubeMeasure_pi 3] with x hcube hinj hnc
    refine ⟨hcube, hinj, hnc, ?_⟩
    simpa using euclideanTourLength_le_nine_mul_sqrt (by decide : 1 ≤ 3) hcube
  exact hev.exists

end GeneralPosition

end ProbabilityTheory
