module

public import PaperLib.Combinatorics.SimpleGraph.PosaRotation.Basic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Hamiltonian.GoodEventsSmall
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Connectivity
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Hamiltonian.BlockMarginals
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Medium- and Large-Set Good-Event Tail Bounds and Expander Synthesis in `G(n, p)`

Foundational module establishing external `2`-expansion on medium sets
`25 * √(log n) ≤ #X ≤ 9 * n / log n`, non-emptiness of cuts `(X, Y)` with `#X ≥ 9 * n / log n`
and `#Y ≥ n / 4`, and the deterministic deduction of connectivity and `|V| / 4`-bounded
`2`-expansion on the intersection of all five good events.

## Main declarations

* `SimpleGraph.PosaThresholdDetail.binomialRandom_real_mediumSet_nonExpander_le`:
  upper bound on the probability of a medium non-expander `25 * √(log n) ≤ #X ≤ 9 * n / log n`.
* `SimpleGraph.PosaThresholdDetail.binomialRandom_real_largeCut_empty_le`:
  upper bound on the probability of an empty cut `(X, Y)` with `#X ≥ 9 * n / log n`, `#Y ≥ n / 4`.
* `SimpleGraph.PosaThresholdDetail.connected_and_expander_of_good`:
  deterministic deduction of connectivity and `|V| / 4`-bounded `2`-expansion from the five
  good events.

## References

* Guorui Ma, Zhifei Yan, *Sharp threshold for Hamilton cycles in randomly perturbed sparse
  graphs*, arXiv:2605.29553 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph.PosaThresholdDetail

open Filter MeasureTheory ProbabilityTheory Real unitInterval
open PaperLib.Probability.Combinatorics.BinomialRandomGraph.Hamiltonian
open scoped ENNReal Finset ProbabilityTheory

private lemma binomialRandom_real_extNeighbor_le_two_mul {V : Type*} [Fintype V]
    (p₁ : unitInterval) (X : Finset V) (hx1 : 1 ≤ #X)
    (hx_lo : 25 * Real.sqrt (Real.log (Fintype.card V : ℝ)) ≤ (#X : ℝ))
    (hx_hi : (#X : ℝ) ≤ 9 * (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ))
    (hp_hi : (p₁ : ℝ) ≤ 2 * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ))
    (hp_lo : Real.log (Fintype.card V : ℝ) +
        (7 / 4 : ℝ) * Real.log (Real.log (Fintype.card V : ℝ)) ≤
      (Fintype.card V : ℝ) * (p₁ : ℝ))
    (hL_ge : (2 * Real.exp 7 / 25) ^ 4 ≤ Real.log (Fintype.card V : ℝ))
    (hL_3000 : 3000 ≤ Real.log (Fintype.card V : ℝ))
    (hLL_le : Real.log (Real.log (Fintype.card V : ℝ)) ≤
      (1 / 2000 : ℝ) * Real.log (Fintype.card V : ℝ)) :
    ((Fintype.card V).choose #X : ℝ) *
        (G(V, p₁)).real
          {G : SimpleGraph V | #(G.externalNeighborFinset X) ≤ 2 * #X} ≤
      (1 / 2 : ℝ) ^ #X := by
  classical
  set n : ℕ := Fintype.card V
  set L : ℝ := Real.log (n : ℝ)
  set LL : ℝ := Real.log L
  set x : ℕ := #X
  have hp0 : 0 ≤ (p₁ : ℝ) := p₁.property.1
  have h1p0 : 0 ≤ 1 - (p₁ : ℝ) := sub_nonneg.mpr p₁.property.2
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL :=
    lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 3000))
      (Real.log_le_log (by norm_num) hL_3000)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra! h
    have hle0 : n ≤ 0 := by exact_mod_cast h
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hle0
    simp [L, hn0] at hL_pos
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx1
  have hlaw := hasLaw_card_externalNeighborFinset_binomialRandom p₁ X
  let qX : unitInterval :=
    ⟨1 - (1 - (p₁ : ℝ)) ^ x, unitInterval_one_sub_one_sub_pow_mem p₁ x⟩
  have hlaw_eq : (G(V, p₁)).real {G : SimpleGraph V | #(G.externalNeighborFinset X) ≤ 2 * x} =
      Bin(n - x, qX).real {k : ℕ | (k : ℝ) ≤ 2 * (x : ℝ)} := by
    have hset : {k : ℕ | (k : ℝ) ≤ 2 * (x : ℝ)} = Set.Iic (2 * x) := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_Iic]
      exact_mod_cast Iff.rfl
    rw [hset]
    simpa [qX, x, Set.Iic_def] using
      (measureReal_le_eq_sum_of_hasLaw_binomial hlaw (2 * x)).trans
        (binomial_real_Iic_eq_sum (n - x) (2 * x) qX).symm
  rw [hlaw_eq]
  have hxp_le : (x : ℝ) * (p₁ : ℝ) ≤ 18 := by
    calc (x : ℝ) * (p₁ : ℝ)
      _ ≤ (9 * (n : ℝ) / L) * (2 * L / (n : ℝ)) :=
          mul_le_mul hx_hi hp_hi hp0 (by positivity)
      _ = 18 := by
          field_simp [hL_pos.ne', hn_pos.ne']
          ring
  have hchoose := choose_cast_le_exp_mul_div_pow n x hx1
  by_cases hsub_regime : (x : ℝ) ≤ (n : ℝ) / L ^ 2
  · have hxp_small : (x : ℝ) * (p₁ : ℝ) ≤ 2 / L := by
      calc (x : ℝ) * (p₁ : ℝ)
        _ ≤ ((n : ℝ) / L ^ 2) * (2 * L / (n : ℝ)) :=
            mul_le_mul hsub_regime hp_hi hp0 (by positivity)
        _ = 2 / L := by
            field_simp [hL_pos.ne', hn_pos.ne']
    have hqX_ge : (x : ℝ) * (p₁ : ℝ) * (1 - 1 / L) ≤ (qX : ℝ) := by
      have hbon := one_sub_pow_ge_bonferroni (p₁ : ℝ) p₁.property.1 p₁.property.2 x
      have h12 : 1 - 1 / L ≤ 1 - (x : ℝ) * (p₁ : ℝ) / 2 := by
        have hxp2 : (x : ℝ) * (p₁ : ℝ) / 2 ≤ 1 / L := by
          rw [div_le_div_iff₀ (by norm_num) hL_pos]
          rw [le_div_iff₀ hL_pos] at hxp_small
          linarith
        linarith
      have hmul : (x : ℝ) * (p₁ : ℝ) * (1 - 1 / L) ≤
          (x : ℝ) * (p₁ : ℝ) * (1 - (x : ℝ) * (p₁ : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left h12 (mul_nonneg hx_pos.le hp0)
      exact hmul.trans hbon
    have hqX_le : (qX : ℝ) ≤ (x : ℝ) * (p₁ : ℝ) := by
      have hbern := one_add_mul_le_pow (by linarith [p₁.property.2] : -2 ≤ -(p₁ : ℝ)) x
      have h1p : 1 + -(p₁ : ℝ) = 1 - (p₁ : ℝ) := by ring
      rw [h1p] at hbern
      simp only [qX]
      linarith
    set μX : ℝ := (qX : ℝ) * ((n - x : ℕ) : ℝ)
    have hμX_hi : μX ≤ 2 * (x : ℝ) * L := by
      have hnx_le : ((n - x : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n x
      have hp_mul_hi : (n : ℝ) * (p₁ : ℝ) ≤ 2 * L := (le_div_iff₀' hn_pos).mp hp_hi
      calc μX ≤ ((x : ℝ) * (p₁ : ℝ)) * (n : ℝ) :=
          mul_le_mul hqX_le hnx_le (Nat.cast_nonneg _) (mul_nonneg hx_pos.le hp0)
        _ = (x : ℝ) * ((n : ℝ) * (p₁ : ℝ)) := by ring
        _ ≤ (x : ℝ) * (2 * L) := mul_le_mul_of_nonneg_left hp_mul_hi hx_pos.le
        _ = 2 * (x : ℝ) * L := by ring
    have hμX_lo : (x : ℝ) * (L + (7 / 4 : ℝ) * LL - 4) ≤ μX := by
      have h1L : 0 ≤ 1 - 1 / L := by
        rw [sub_nonneg, div_le_one hL_pos]
        linarith
      have h1L2 : 0 ≤ 1 - 1 / L ^ 2 := by
        rw [sub_nonneg, div_le_one (sq_pos_of_pos hL_pos)]
        nlinarith
      have hprod_ge : 1 - 2 / L ≤ (1 - 1 / L) * (1 - 1 / L ^ 2) := by
        have hdiff : (1 - 1 / L) * (1 - 1 / L ^ 2) - (1 - 2 / L) =
            (L - 1) / L ^ 2 + 1 / L ^ 3 := by
          field_simp [hL_pos.ne']
          ring
        have hpos : 0 ≤ (L - 1) / L ^ 2 + 1 / L ^ 3 :=
          add_nonneg (div_nonneg (by linarith) (sq_pos_of_pos hL_pos).le) (by positivity)
        linarith
      have hLL_div : (7 / 2 : ℝ) * (LL / L) ≤ 2 := by
        rw [mul_div_assoc', div_le_iff₀ hL_pos]
        linarith
      have hlin_ge : L + (7 / 4 : ℝ) * LL - 4 ≤ (L + (7 / 4 : ℝ) * LL) * (1 - 2 / L) := by
        have hid : (L + (7 / 4 : ℝ) * LL) * (1 - 2 / L) =
            L + (7 / 4 : ℝ) * LL - 2 - (7 / 2 : ℝ) * (LL / L) := by
          field_simp [hL_pos.ne']
          ring
        linarith
      have hnx_ge : (n : ℝ) * (1 - 1 / L ^ 2) ≤ ((n - x : ℕ) : ℝ) := by
        have hx_le_n : x ≤ n := Finset.card_le_univ X
        push_cast [hx_le_n]
        have hid : (n : ℝ) * (1 - 1 / L ^ 2) = (n : ℝ) - (n : ℝ) / L ^ 2 := by
          field_simp [hL_pos.ne']
        linarith
      calc (x : ℝ) * (L + (7 / 4 : ℝ) * LL - 4)
        _ ≤ (x : ℝ) * ((L + (7 / 4 : ℝ) * LL) * (1 - 2 / L)) :=
            mul_le_mul_of_nonneg_left hlin_ge hx_pos.le
        _ ≤ (x : ℝ) * ((L + (7 / 4 : ℝ) * LL) * ((1 - 1 / L) * (1 - 1 / L ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hprod_ge (by positivity)) hx_pos.le
        _ ≤ (x : ℝ) * (((n : ℝ) * (p₁ : ℝ)) * ((1 - 1 / L) * (1 - 1 / L ^ 2))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hp_lo (mul_nonneg h1L h1L2)) hx_pos.le
        _ = ((x : ℝ) * (p₁ : ℝ) * (1 - 1 / L)) * ((n : ℝ) * (1 - 1 / L ^ 2)) := by ring
        _ ≤ (qX : ℝ) * ((n - x : ℕ) : ℝ) :=
            mul_le_mul hqX_ge hnx_ge (mul_nonneg hn_pos.le h1L2) qX.property.1
    have hμX_gt : 2 * (x : ℝ) < μX := by nlinarith
    have hμX_pos : 0 < μX := by linarith
    let δ : ℝ := 1 - 2 * (x : ℝ) / μX
    have hδ0 : 0 ≤ δ := by
      dsimp [δ]
      rw [sub_nonneg, div_le_one hμX_pos]
      exact hμX_gt.le
    have hδ1 : δ < 1 := by
      dsimp [δ]
      linarith [show 0 < 2 * (x : ℝ) / μX by positivity]
    have h1δ_eq : (1 - δ) * μX = 2 * (x : ℝ) := by
      dsimp [δ]
      field_simp [hμX_pos.ne']
      ring
    have hcher := binomial_real_le_one_sub_mul_le_exp_bennettRate (n - x) qX hδ0 hδ1
    change Bin(n - x, qX).real {k : ℕ | (k : ℝ) ≤ (1 - δ) * μX} ≤
      Real.exp (-μX * bennettRate (-δ)) at hcher
    rw [h1δ_eq] at hcher
    have hrate_eq : -μX * bennettRate (-δ) =
        (2 * (x : ℝ)) * Real.log (μX / (2 * (x : ℝ))) + 2 * (x : ℝ) - μX := by
      rw [bennettRate_def]
      have h1mδ : 1 + -δ = 2 * (x : ℝ) / μX := by
        dsimp [δ]
        ring
      have hμδ : μX * δ = μX - 2 * (x : ℝ) := by
        dsimp [δ]
        field_simp [hμX_pos.ne']
      rw [h1mδ]
      have hlog_inv : Real.log (2 * (x : ℝ) / μX) = -Real.log (μX / (2 * (x : ℝ))) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_inv]
      field_simp [hμX_pos.ne']
      linarith [hμδ]
    have hexp_bennett : Real.exp (-μX * bennettRate (-δ)) ≤
        ((Real.exp 1) ^ 2 * L ^ 2) ^ x * Real.exp (-μX) := by
      rw [hrate_eq]
      have hlog_le : Real.log (μX / (2 * (x : ℝ))) ≤ Real.log L := by
        refine Real.log_le_log (by positivity) ?_
        rw [div_le_iff₀ (by positivity)]
        linarith
      have harg_le : (2 * (x : ℝ)) * Real.log (μX / (2 * (x : ℝ))) + 2 * (x : ℝ) - μX ≤
          (x : ℝ) * (2 + 2 * Real.log L) - μX := by
        have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 2 * (x : ℝ))
        linarith
      calc Real.exp ((2 * (x : ℝ)) * Real.log (μX / (2 * (x : ℝ))) + 2 * (x : ℝ) - μX)
        _ ≤ Real.exp ((x : ℝ) * (2 + 2 * Real.log L) - μX) := Real.exp_le_exp.mpr harg_le
        _ = Real.exp ((x : ℕ) * (2 + 2 * Real.log L)) * Real.exp (-μX) := by
            rw [sub_eq_add_neg, Real.exp_add]
        _ = (Real.exp (2 + 2 * Real.log L)) ^ x * Real.exp (-μX) := by
            rw [Real.exp_natCast_mul]
        _ = ((Real.exp 1) ^ 2 * L ^ 2) ^ x * Real.exp (-μX) := by
            congr 1
            rw [Real.exp_add, show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num,
              Real.exp_natCast_mul,
              show ((2 : ℕ) : ℝ) * 1 * Real.log L = ((2 : ℕ) : ℝ) * Real.log L by ring,
              Real.exp_natCast_mul, Real.exp_log hL_pos]
    have hexp_negμ : Real.exp (-μX) ≤ ((n : ℝ)⁻¹ * L ^ (-(7 / 4 : ℝ)) * Real.exp 4) ^ x := by
      have harg : -μX ≤ (x : ℝ) * (-L + (-(7 / 4 : ℝ)) * LL + 4) := by linarith
      calc Real.exp (-μX)
        _ ≤ Real.exp ((x : ℕ) * (-L + (-(7 / 4 : ℝ)) * LL + 4)) := Real.exp_le_exp.mpr harg
        _ = ((n : ℝ)⁻¹ * L ^ (-(7 / 4 : ℝ)) * Real.exp 4) ^ x := by
            rw [Real.exp_natCast_mul]
            congr 1
            rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hn_pos,
              mul_comm (-(7 / 4 : ℝ)) LL, ← Real.rpow_def_of_pos hL_pos]
    have hbase_half : (Real.exp 1 * (n : ℝ) / (x : ℝ)) * ((Real.exp 1) ^ 2 * L ^ 2) *
        ((n : ℝ)⁻¹ * L ^ (-(7 / 4 : ℝ)) * Real.exp 4) ≤ 1 / 2 := by
      have hcancel : (Real.exp 1 * (n : ℝ) / (x : ℝ)) * ((Real.exp 1) ^ 2 * L ^ 2) *
          ((n : ℝ)⁻¹ * L ^ (-(7 / 4 : ℝ)) * Real.exp 4) =
          Real.exp 7 * L ^ (1 / 4 : ℝ) / (x : ℝ) := by
        have hexp7 : Real.exp 1 * (Real.exp 1) ^ 2 * Real.exp 4 = Real.exp 7 := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
          norm_num
        have hL_pow : L ^ 2 * L ^ (-(7 / 4 : ℝ)) = L ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos]
          norm_num
        calc (Real.exp 1 * (n : ℝ) / (x : ℝ)) * ((Real.exp 1) ^ 2 * L ^ 2) *
            ((n : ℝ)⁻¹ * L ^ (-(7 / 4 : ℝ)) * Real.exp 4)
          _ = (Real.exp 1 * (Real.exp 1) ^ 2 * Real.exp 4) *
                ((n : ℝ) * (n : ℝ)⁻¹) * (L ^ 2 * L ^ (-(7 / 4 : ℝ))) / (x : ℝ) := by ring
          _ = Real.exp 7 * 1 * L ^ (1 / 4 : ℝ) / (x : ℝ) := by
              rw [hexp7, mul_inv_cancel₀ hn_pos.ne', hL_pow]
          _ = Real.exp 7 * L ^ (1 / 4 : ℝ) / (x : ℝ) := by ring
      rw [hcancel]
      have hLq_pos : 0 < L ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hL_pos _
      have hsqrt_eq : Real.sqrt L = L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]
        norm_num
      have hx_ge_q : 25 * (L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)) ≤ (x : ℝ) := by
        rwa [← hsqrt_eq]
      have hstep1 : Real.exp 7 * L ^ (1 / 4 : ℝ) / (x : ℝ) ≤
          Real.exp 7 / (25 * L ^ (1 / 4 : ℝ)) := by
        rw [div_le_div_iff₀ hx_pos (by positivity)]
        calc Real.exp 7 * L ^ (1 / 4 : ℝ) * (25 * L ^ (1 / 4 : ℝ))
          _ = Real.exp 7 * (25 * (L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ))) := by ring
          _ ≤ Real.exp 7 * (x : ℝ) :=
              mul_le_mul_of_nonneg_left hx_ge_q (Real.exp_pos 7).le
      have hLq_ge : 2 * Real.exp 7 / 25 ≤ L ^ (1 / 4 : ℝ) := by
        have h1 : ((2 * Real.exp 7 / 25 : ℝ) ^ 4) ^ (1 / 4 : ℝ) ≤ L ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hL_ge (by norm_num)
        have h2 : ((2 * Real.exp 7 / 25 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 2 * Real.exp 7 / 25 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        linarith
      have hstep2 : Real.exp 7 / (25 * L ^ (1 / 4 : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact hstep1.trans hstep2
    calc ((n.choose x : ℝ)) * Bin(n - x, qX).real {k : ℕ | (k : ℝ) ≤ 2 * (x : ℝ)}
      _ ≤ (Real.exp 1 * (n : ℝ) / (x : ℝ)) ^ x *
            (((Real.exp 1) ^ 2 * L ^ 2) ^ x *
              ((n : ℝ)⁻¹ * L ^ (-(7 / 4 : ℝ)) * Real.exp 4) ^ x) :=
          mul_le_mul hchoose (hcher.trans (hexp_bennett.trans
            (mul_le_mul_of_nonneg_left hexp_negμ (by positivity))))
            measureReal_nonneg (by positivity)
      _ = ((Real.exp 1 * (n : ℝ) / (x : ℝ)) * ((Real.exp 1) ^ 2 * L ^ 2) *
            ((n : ℝ)⁻¹ * L ^ (-(7 / 4 : ℝ)) * Real.exp 4)) ^ x := by
          rw [← mul_pow, ← mul_pow]
          ring_nf
      _ ≤ (1 / 2 : ℝ) ^ x := pow_le_pow_left₀ (by positivity) hbase_half x
  · have hx_gt : (n : ℝ) / L ^ 2 < (x : ℝ) := lt_of_not_ge hsub_regime
    have hqX_ge : (1 / 36 : ℝ) * ((x : ℝ) * (p₁ : ℝ)) ≤ (qX : ℝ) := by
      by_cases hxp1 : (x : ℝ) * (p₁ : ℝ) ≤ 1
      · have hbon := one_sub_pow_ge_bonferroni (p₁ : ℝ) p₁.property.1 p₁.property.2 x
        have hhalf : 1 / 36 ≤ 1 - (x : ℝ) * (p₁ : ℝ) / 2 := by linarith
        have hmul : (x : ℝ) * (p₁ : ℝ) * (1 / 36 : ℝ) ≤
            (x : ℝ) * (p₁ : ℝ) * (1 - (x : ℝ) * (p₁ : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hhalf (mul_nonneg hx_pos.le hp0)
        linarith
      · have hxp_gt1 : 1 < (x : ℝ) * (p₁ : ℝ) := lt_of_not_ge hxp1
        have hpow_le : (1 - (p₁ : ℝ)) ^ x ≤ Real.exp (-1) := by
          calc (1 - (p₁ : ℝ)) ^ x
            _ ≤ (Real.exp (-(p₁ : ℝ))) ^ x :=
                pow_le_pow_left₀ h1p0 (by linarith [Real.add_one_le_exp (-(p₁ : ℝ))]) x
            _ = Real.exp (-(x : ℝ) * (p₁ : ℝ)) := by
                rw [← Real.exp_natCast_mul]
                ring_nf
            _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
          have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          linarith
        have hqX_ge_half : (1 / 2 : ℝ) ≤ (qX : ℝ) := by
          simp only [qX]
          linarith
        linarith
    set μX : ℝ := (qX : ℝ) * ((n - x : ℕ) : ℝ)
    have hnx_ge : (n : ℝ) / 2 ≤ ((n - x : ℕ) : ℝ) := by
      have hx_le_n : x ≤ n := Finset.card_le_univ X
      have h9 : 9 * (n : ℝ) / L ≤ (n : ℝ) / 2 := by
        rw [div_le_div_iff₀ hL_pos (by norm_num)]
        nlinarith
      push_cast [hx_le_n]
      linarith
    have hμX_ge : (1 / 72 : ℝ) * (x : ℝ) * L ≤ μX := by
      have hnp_ge : L ≤ (n : ℝ) * (p₁ : ℝ) := by linarith only [hp_lo, hLL_pos]
      calc (1 / 72 : ℝ) * (x : ℝ) * L
        _ ≤ (1 / 72 : ℝ) * (x : ℝ) * ((n : ℝ) * (p₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left hnp_ge (by positivity)
        _ = ((1 / 36 : ℝ) * ((x : ℝ) * (p₁ : ℝ))) * ((n : ℝ) / 2) := by ring
        _ ≤ (qX : ℝ) * ((n - x : ℕ) : ℝ) :=
            mul_le_mul hqX_ge hnx_ge (by positivity) qX.property.1
    have hμX_ge_4x : 4 * (x : ℝ) ≤ μX := by nlinarith only [hμX_ge, hL_3000, hx_pos]
    have hμX_pos : 0 < μX := by linarith only [hμX_ge_4x, hx_pos]
    let δ : ℝ := 1 - 2 * (x : ℝ) / μX
    have hδ_ge : (1 / 2 : ℝ) ≤ δ := by
      dsimp [δ]
      have hdiv : 2 * (x : ℝ) / μX ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hμX_pos (by norm_num)]
        linarith only [hμX_ge_4x]
      linarith only [hdiv]
    have h1δ_eq : (1 - δ) * μX = 2 * (x : ℝ) := by
      dsimp [δ]
      field_simp [hμX_pos.ne']
      ring
    have hδ0 : 0 ≤ δ := by linarith only [hδ_ge]
    have hcher := binomial_real_le_one_sub_mul_le_exp (n - x) qX hδ0
    rw [h1δ_eq] at hcher
    have hquad_exp : Real.exp (-μX * δ ^ 2 / 2) ≤ Real.exp (-(1 / 576 : ℝ) * (x : ℝ) * L) := by
      have hδ_sq : (1 / 4 : ℝ) ≤ δ ^ 2 := by
        have hmul := mul_le_mul hδ_ge hδ_ge (by norm_num) hδ0
        linarith only [hmul]
      have h1 : (1 / 576 : ℝ) * (x : ℝ) * L ≤ μX / 8 := by linarith only [hμX_ge]
      have h2 : μX / 8 ≤ μX * δ ^ 2 / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hδ_sq hμX_pos.le
        linarith only [hmul]
      exact Real.exp_le_exp.mpr (by linarith only [h1, h2])
    have hchoose_exp : (Real.exp 1 * (n : ℝ) / (x : ℝ)) ^ x ≤
        Real.exp ((x : ℝ) * (1 + 2 * LL)) := by
      have hnx_le : (n : ℝ) / (x : ℝ) ≤ L ^ 2 := by
        rw [div_le_iff₀ hx_pos]
        rw [div_lt_iff₀ (sq_pos_of_pos hL_pos)] at hx_gt
        linarith only [hx_gt]
      have hbase_le : Real.exp 1 * (n : ℝ) / (x : ℝ) ≤ Real.exp (1 + 2 * LL) := by
        calc Real.exp 1 * (n : ℝ) / (x : ℝ)
          _ = Real.exp 1 * ((n : ℝ) / (x : ℝ)) := by ring
          _ ≤ Real.exp 1 * L ^ 2 := mul_le_mul_of_nonneg_left hnx_le (Real.exp_pos 1).le
          _ = Real.exp 1 * Real.exp (2 * LL) := by
              congr 1
              rw [show (2 : ℝ) * LL = ((2 : ℕ) : ℝ) * LL by norm_num,
                Real.exp_natCast_mul, Real.exp_log hL_pos]
          _ = Real.exp (1 + 2 * LL) := (Real.exp_add 1 (2 * LL)).symm
      calc (Real.exp 1 * (n : ℝ) / (x : ℝ)) ^ x
        _ ≤ (Real.exp (1 + 2 * LL)) ^ x :=
            pow_le_pow_left₀ (by positivity) hbase_le x
        _ = Real.exp ((x : ℝ) * (1 + 2 * LL)) := by
            rw [← Real.exp_natCast_mul]
    have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
      have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith only [hexp1]
    have hrate_neg : 1 + 2 * LL - (1 / 576 : ℝ) * L ≤ -1 := by linarith only [hL_3000, hLL_le]
    calc ((n.choose x : ℝ)) * Bin(n - x, qX).real {k : ℕ | (k : ℝ) ≤ 2 * (x : ℝ)}
      _ ≤ Real.exp ((x : ℝ) * (1 + 2 * LL)) * Real.exp (-(1 / 576 : ℝ) * (x : ℝ) * L) :=
          mul_le_mul (hchoose.trans hchoose_exp) (hcher.trans hquad_exp)
            measureReal_nonneg (by positivity)
      _ = Real.exp ((x : ℝ) * (1 + 2 * LL - (1 / 576 : ℝ) * L)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (-(x : ℝ)) :=
          Real.exp_le_exp.mpr (by
            have hmul := mul_le_mul_of_nonneg_left hrate_neg hx_pos.le
            linarith only [hmul])
      _ = (Real.exp (-1)) ^ x := by
          rw [← Real.exp_natCast_mul]
          ring_nf
      _ ≤ (1 / 2 : ℝ) ^ x := pow_le_pow_left₀ (Real.exp_pos _).le hexp_neg1 x

/-- Upper bound on the probability of a medium non-expander `25 * √(log n) ≤ #X ≤ 9 * n / log n`. -/
lemma binomialRandom_real_mediumSet_nonExpander_le {V : Type*} [Fintype V]
    (p₁ : unitInterval)
    (hp_hi : (p₁ : ℝ) ≤ 2 * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ))
    (hp_lo : Real.log (Fintype.card V : ℝ) +
        (7 / 4 : ℝ) * Real.log (Real.log (Fintype.card V : ℝ)) ≤
      (Fintype.card V : ℝ) * (p₁ : ℝ))
    (hL_ge : (2 * Real.exp 7 / 25) ^ 4 ≤ Real.log (Fintype.card V : ℝ))
    (hL_3000 : 3000 ≤ Real.log (Fintype.card V : ℝ))
    (hLL_le : Real.log (Real.log (Fintype.card V : ℝ)) ≤
      (1 / 2000 : ℝ) * Real.log (Fintype.card V : ℝ)) :
    (G(V, p₁)).real
        (⋃ x ∈ Finset.Icc (Nat.ceil (25 * Real.sqrt (Real.log (Fintype.card V : ℝ))))
            (Nat.floor (9 * (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ))),
          ⋃ X ∈ (Finset.univ : Finset V).powersetCard x,
            {G : SimpleGraph V | #(G.externalNeighborFinset X) ≤ 2 * x}) ≤
      2 * (1 / 2 : ℝ) ^ (Nat.ceil (25 * Real.sqrt (Real.log (Fintype.card V : ℝ)))) +
        2 * (1 / 2 : ℝ) ^
          (Nat.floor ((Fintype.card V : ℝ) / (Real.log (Fintype.card V : ℝ)) ^ 2) + 1) := by
  classical
  set n : ℕ := Fintype.card V
  set L : ℝ := Real.log (n : ℝ)
  set xmin : ℕ := Nat.ceil (25 * Real.sqrt L)
  set xmax : ℕ := Nat.floor (9 * (n : ℝ) / L)
  set xmid : ℕ := Nat.floor ((n : ℝ) / L ^ 2)
  have hL_pos : 0 < L := by linarith
  have hxmin_ge1 : 1 ≤ xmin := by
    have hsqrt1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr (by linarith)
    exact Nat.ceil_pos.mpr (by linarith)
  have hterm : ∀ x ∈ Finset.Icc xmin xmax,
      (G(V, p₁)).real
          (⋃ X ∈ (Finset.univ : Finset V).powersetCard x,
            {G : SimpleGraph V | #(G.externalNeighborFinset X) ≤ 2 * x}) ≤
        (1 / 2 : ℝ) ^ x := by
    intro x hx
    by_cases hxn : x ≤ n
    · have hx1 : 1 ≤ x := hxmin_ge1.trans (Finset.mem_Icc.mp hx).1
      have hx_lo : 25 * Real.sqrt L ≤ (x : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hx).1)
      have hx_hi : (x : ℝ) ≤ 9 * (n : ℝ) / L :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hx).2).trans (Nat.floor_le (by positivity))
      have hch_pos : (0 : ℝ) < (n.choose x : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hxn)
      let S_x : Set (SimpleGraph V) :=
        ⋃ X ∈ (Finset.univ : Finset V).powersetCard x,
          {G : SimpleGraph V | #(G.externalNeighborFinset X) ≤ 2 * x}
      calc (G(V, p₁)).real S_x
        _ ≤ ∑ X ∈ (Finset.univ : Finset V).powersetCard x,
              (G(V, p₁)).real {G : SimpleGraph V | #(G.externalNeighborFinset X) ≤ 2 * x} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _X ∈ (Finset.univ : Finset V).powersetCard x,
              ((1 / 2 : ℝ) ^ x / (n.choose x : ℝ)) := by
            refine Finset.sum_le_sum fun X hX ↦ ?_
            have hXcard : #X = x := (Finset.mem_powersetCard.mp hX).2
            rw [le_div_iff₀' hch_pos]
            have hb := binomialRandom_real_extNeighbor_le_two_mul p₁ X (hXcard ▸ hx1)
              (hXcard ▸ hx_lo) (hXcard ▸ hx_hi) hp_hi hp_lo hL_ge hL_3000 hLL_le
            have hch_eq : ((Fintype.card V).choose #X : ℝ) = (n.choose x : ℝ) := by rw [hXcard]
            rw [hch_eq] at hb
            simpa [hXcard] using hb
        _ = (1 / 2 : ℝ) ^ x := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
            change (n.choose x : ℝ) * ((1 / 2 : ℝ) ^ x / (n.choose x : ℝ)) = (1 / 2 : ℝ) ^ x
            field_simp [hch_pos.ne']
    · have hemp : ((Finset.univ : Finset V).powersetCard x) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simpa using Nat.lt_of_not_ge hxn)
      rw [hemp]
      simp
  let I₁ : Finset ℕ := Finset.Icc xmin (min xmax xmid)
  let I₂ : Finset ℕ := Finset.Icc (max xmin (xmid + 1)) xmax
  have hI_sub : Finset.Icc xmin xmax ⊆ I₁ ∪ I₂ := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hx
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    omega
  have hsum1 : ∑ x ∈ I₁, (1 / 2 : ℝ) ^ x ≤ 2 * (1 / 2 : ℝ) ^ xmin :=
    sum_Icc_half_pow_le xmin (min xmax xmid)
  have hsum2 : ∑ x ∈ I₂, (1 / 2 : ℝ) ^ x ≤ 2 * (1 / 2 : ℝ) ^ (xmid + 1) := by
    calc ∑ x ∈ I₂, (1 / 2 : ℝ) ^ x
      _ ≤ 2 * (1 / 2 : ℝ) ^ (max xmin (xmid + 1)) :=
          sum_Icc_half_pow_le (max xmin (xmid + 1)) xmax
      _ ≤ 2 * (1 / 2 : ℝ) ^ (xmid + 1) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right xmin (xmid + 1)))
            (by norm_num)
  let S_all : Set (SimpleGraph V) :=
    ⋃ x ∈ Finset.Icc xmin xmax,
      ⋃ X ∈ (Finset.univ : Finset V).powersetCard x,
        {G : SimpleGraph V | #(G.externalNeighborFinset X) ≤ 2 * x}
  calc (G(V, p₁)).real S_all
    _ ≤ ∑ x ∈ Finset.Icc xmin xmax,
          (G(V, p₁)).real
            (⋃ X ∈ (Finset.univ : Finset V).powersetCard x,
              {G : SimpleGraph V | #(G.externalNeighborFinset X) ≤ 2 * x}) :=
        measureReal_biUnion_finset_le (Finset.Icc xmin xmax) _
    _ ≤ ∑ x ∈ Finset.Icc xmin xmax, (1 / 2 : ℝ) ^ x := Finset.sum_le_sum hterm
    _ ≤ ∑ x ∈ I₁ ∪ I₂, (1 / 2 : ℝ) ^ x :=
        Finset.sum_le_sum_of_subset_of_nonneg hI_sub (fun (_ : ℕ) _ _ ↦ by positivity)
    _ ≤ ∑ x ∈ I₁ ∪ I₂, (1 / 2 : ℝ) ^ x + ∑ x ∈ I₁ ∩ I₂, (1 / 2 : ℝ) ^ x :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun (_ : ℕ) _ ↦ by positivity)
    _ = ∑ x ∈ I₁, (1 / 2 : ℝ) ^ x + ∑ x ∈ I₂, (1 / 2 : ℝ) ^ x :=
        Finset.sum_union_inter
    _ ≤ 2 * (1 / 2 : ℝ) ^ xmin + 2 * (1 / 2 : ℝ) ^ (xmid + 1) := add_le_add hsum1 hsum2

/-- Upper bound on the probability of an empty cut `(X, Y)` with `#X ≥ 9 * n / log n` and
`#Y ≥ n / 4`. -/
lemma binomialRandom_real_largeCut_empty_le {V : Type*} [Fintype V] [DecidableEq V]
    (p₁ : unitInterval) (hn1 : 1 ≤ Fintype.card V)
    (hL_pos : 0 < Real.log (Fintype.card V : ℝ))
    (hp_lo : Real.log (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * (p₁ : ℝ)) :
    (G(V, p₁)).real
        (⋃ X ∈ (Finset.univ : Finset V).powerset.filter
            (fun X ↦ 9 * (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ) ≤ (#X : ℝ)),
          ⋃ Y ∈ (Finset.univ : Finset V).powerset.filter
            (fun Y ↦ Disjoint X Y ∧ (Fintype.card V : ℝ) / 4 ≤ (#Y : ℝ)),
            {G : SimpleGraph V | ∀ a ∈ X, ∀ b ∈ Y, ¬ G.Adj a b}) ≤
      (4 * Real.exp (-(9 / 4 : ℝ))) ^ Fintype.card V := by
  classical
  set n : ℕ := Fintype.card V
  set L : ℝ := Real.log (n : ℝ)
  have h1p0 : 0 ≤ 1 - (p₁ : ℝ) := sub_nonneg.mpr p₁.property.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let PX := (Finset.univ : Finset V).powerset.filter
    (fun X ↦ 9 * (n : ℝ) / L ≤ (#X : ℝ))
  let PY : Finset V → Finset (Finset V) := fun X ↦
    (Finset.univ : Finset V).powerset.filter (fun Y ↦ Disjoint X Y ∧ (n : ℝ) / 4 ≤ (#Y : ℝ))
  have hXY_term : ∀ X ∈ PX, ∀ Y ∈ PY X,
      (G(V, p₁)).real {G : SimpleGraph V | ∀ a ∈ X, ∀ b ∈ Y, ¬ G.Adj a b} ≤
        (Real.exp (-(9 / 4 : ℝ))) ^ n := by
    intro X hX Y hY
    have hX_ge : 9 * (n : ℝ) / L ≤ (#X : ℝ) := (Finset.mem_filter.mp hX).2
    obtain ⟨hdisj, hY_ge⟩ := (Finset.mem_filter.mp hY).2
    rw [binomialRandom_real_forall_not_adj_finset hdisj p₁]
    have hprod_ge : (9 / 4 : ℝ) * (n : ℝ) ≤ ((#X * #Y : ℕ) : ℝ) * (p₁ : ℝ) := by
      have hp_div : L / (n : ℝ) ≤ (p₁ : ℝ) := (div_le_iff₀' hn_pos).mpr hp_lo
      push_cast
      calc (9 / 4 : ℝ) * (n : ℝ)
        _ = (9 * (n : ℝ) / L) * ((n : ℝ) / 4) * (L / (n : ℝ)) := by
            field_simp [hL_pos.ne', hn_pos.ne']
        _ ≤ (#X : ℝ) * (#Y : ℝ) * (p₁ : ℝ) :=
            mul_le_mul (mul_le_mul hX_ge hY_ge (by positivity) (by positivity))
              hp_div (by positivity) (by positivity)
    calc (1 - (p₁ : ℝ)) ^ (#X * #Y)
      _ ≤ (Real.exp (-(p₁ : ℝ))) ^ (#X * #Y) :=
          pow_le_pow_left₀ h1p0 (by linarith [Real.add_one_le_exp (-(p₁ : ℝ))]) _
      _ = Real.exp (-((#X * #Y : ℕ) : ℝ) * (p₁ : ℝ)) := by
          rw [← Real.exp_natCast_mul]
          ring_nf
      _ ≤ Real.exp (-(9 / 4 : ℝ) * (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-(9 / 4 : ℝ))) ^ n := by
          rw [← Real.exp_natCast_mul]
          ring_nf
  have hPX_card : (#PX : ℝ) ≤ (2 : ℝ) ^ n := by
    have h1 : #PX ≤ #(Finset.univ : Finset V).powerset := Finset.card_filter_le _ _
    rw [Finset.card_powerset, Finset.card_univ] at h1
    exact_mod_cast h1
  have hPY_card : ∀ X : Finset V, (#(PY X) : ℝ) ≤ (2 : ℝ) ^ n := by
    intro X
    have h1 : #(PY X) ≤ #(Finset.univ : Finset V).powerset := Finset.card_filter_le _ _
    rw [Finset.card_powerset, Finset.card_univ] at h1
    exact_mod_cast h1
  let S_all : Set (SimpleGraph V) :=
    ⋃ X ∈ PX, ⋃ Y ∈ PY X, {G : SimpleGraph V | ∀ a ∈ X, ∀ b ∈ Y, ¬ G.Adj a b}
  calc (G(V, p₁)).real S_all
    _ ≤ ∑ X ∈ PX, (G(V, p₁)).real
          (⋃ Y ∈ PY X, {G : SimpleGraph V | ∀ a ∈ X, ∀ b ∈ Y, ¬ G.Adj a b}) :=
        measureReal_biUnion_finset_le PX _
    _ ≤ ∑ X ∈ PX, ∑ Y ∈ PY X,
          (G(V, p₁)).real {G : SimpleGraph V | ∀ a ∈ X, ∀ b ∈ Y, ¬ G.Adj a b} :=
        Finset.sum_le_sum fun X _ ↦ measureReal_biUnion_finset_le (PY X) _
    _ ≤ ∑ X ∈ PX, ∑ _Y ∈ PY X, (Real.exp (-(9 / 4 : ℝ))) ^ n :=
        Finset.sum_le_sum fun X hX ↦ Finset.sum_le_sum (hXY_term X hX)
    _ = ∑ X ∈ PX, (#(PY X) : ℝ) * (Real.exp (-(9 / 4 : ℝ))) ^ n := by
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _X ∈ PX, (2 : ℝ) ^ n * (Real.exp (-(9 / 4 : ℝ))) ^ n := by
        refine Finset.sum_le_sum fun X _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hPY_card X) (by positivity)
    _ = (#PX : ℝ) * ((2 : ℝ) ^ n * (Real.exp (-(9 / 4 : ℝ))) ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ n * (Real.exp (-(9 / 4 : ℝ))) ^ n) :=
        mul_le_mul_of_nonneg_right hPX_card (by positivity)
    _ = (4 * Real.exp (-(9 / 4 : ℝ))) ^ n := by
        rw [← mul_pow, ← mul_pow]
        ring_nf

/-- Deterministic deduction of connectivity and `|V| / 4`-bounded `2`-expansion from the five
good structural conditions on `G`. -/
lemma connected_and_expander_of_good {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn3 : 3 ≤ Fintype.card V)
    (hL36 : 36 ≤ Real.log (Fintype.card V : ℝ))
    (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hdist : ∀ u v : V, u ≠ v → G.degree u ≤ 100 → G.degree v ≤ 100 →
      ¬ G.Adj u v ∧ ∀ w : V, ¬ (G.Adj u w ∧ G.Adj v w))
    (hdense : ∀ x ∈ Finset.Icc 1 (Nat.floor (25 * Real.sqrt (Real.log (Fintype.card V : ℝ)))),
      ∀ y ∈ Finset.range (2 * x),
      ∀ X ∈ (Finset.univ : Finset V).powersetCard x,
      ∀ N ∈ ((Finset.univ : Finset V).powersetCard y).filter (Disjoint X),
        G ∉ smallSetBadEvent 50 X N)
    (hmed : ∀ x ∈ Finset.Icc (Nat.ceil (25 * Real.sqrt (Real.log (Fintype.card V : ℝ))))
        (Nat.floor (9 * (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ))),
      ∀ X ∈ (Finset.univ : Finset V).powersetCard x,
        ¬ (#(G.externalNeighborFinset X) ≤ 2 * x))
    (hcut : ∀ X ∈ (Finset.univ : Finset V).powerset.filter
        (fun X ↦ 9 * (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ) ≤ (#X : ℝ)),
      ∀ Y ∈ (Finset.univ : Finset V).powerset.filter
        (fun Y ↦ Disjoint X Y ∧ (Fintype.card V : ℝ) / 4 ≤ (#Y : ℝ)),
        ∃ a ∈ X, ∃ b ∈ Y, G.Adj a b) :
    G.Connected ∧
      ∀ X : Finset V, X.card ≤ Fintype.card V / 4 →
        2 * X.card ≤ #(G.externalNeighborFinset X) := by
  classical
  set n : ℕ := Fintype.card V
  set L : ℝ := Real.log (n : ℝ)
  have hL_pos : 0 < L := by linarith
  have hexp : ∀ X : Finset V, X.card ≤ n / 4 →
      2 * X.card ≤ #(G.externalNeighborFinset X) := by
    intro X hXn
    rcases Nat.eq_zero_or_pos #X with hx0 | hx1
    · rw [hx0]
      simp
    · set x : ℕ := #X
      have hXn_r : (x : ℝ) ≤ (n : ℝ) / 4 := by
        have h1 : x * 4 ≤ n := by omega
        have h2 : (x : ℝ) * 4 ≤ (n : ℝ) := by exact_mod_cast h1
        linarith
      by_cases hsmall : (x : ℝ) ≤ 25 * Real.sqrt L
      · by_cases hall100 : ∀ v ∈ X, G.degree v ≤ 100
        · have hdisj_nbr : (X : Set V).PairwiseDisjoint fun u ↦ G.neighborFinset u := by
            intro u hu v hv huv
            change Disjoint (G.neighborFinset u) (G.neighborFinset v)
            rw [Finset.disjoint_left]
            intro w hwu hwv
            rw [G.mem_neighborFinset] at hwu hwv
            exact (hdist u v huv (hall100 u hu) (hall100 v hv)).2 w ⟨hwu, hwv⟩
          have hsub_ext :
              (X.biUnion fun u ↦ G.neighborFinset u) ⊆ G.externalNeighborFinset X := by
            intro w hw
            obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hw
            rw [G.mem_neighborFinset] at hwu
            refine G.mem_externalNeighborFinset_iff.mpr ⟨fun hwX ↦ ?_, u, hu, hwu⟩
            exact (hdist u w (G.ne_of_adj hwu) (hall100 u hu) (hall100 w hwX)).1 hwu
          calc 2 * x = ∑ _v ∈ X, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ v ∈ X, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg v
            _ = ∑ v ∈ X, #(G.neighborFinset v) := by
                simp_rw [G.card_neighborFinset_eq_degree]
            _ = #(X.biUnion fun u ↦ G.neighborFinset u) := (Finset.card_biUnion hdisj_nbr).symm
            _ ≤ #(G.externalNeighborFinset X) := Finset.card_le_card hsub_ext
        · push Not at hall100
          obtain ⟨v₀, hv₀, hdeg₀⟩ := hall100
          by_contra! hnot
          have hnot' : #(G.externalNeighborFinset X) < 2 * x := by omega
          have hdense_ex := smallSet_dense_of_not_expander G 50
            (by omega : 2 * 50 + 2 ≤ 101 + 1) hdeg hv₀ hdeg₀ hnot'
          have hx_icc : x ∈ Finset.Icc 1 (Nat.floor (25 * Real.sqrt L)) :=
            Finset.mem_Icc.mpr ⟨hx1, Nat.le_floor hsmall⟩
          have hy_rng : #(G.externalNeighborFinset X) ∈ Finset.range (2 * x) :=
            Finset.mem_range.mpr (by omega)
          have hX_pow : X ∈ (Finset.univ : Finset V).powersetCard x :=
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, rfl⟩
          have hdisj_XN : Disjoint X (G.externalNeighborFinset X) :=
            Finset.disjoint_left.mpr fun v hvX hvN ↦
              (G.mem_externalNeighborFinset_iff.mp hvN).1 hvX
          have hN_pow : G.externalNeighborFinset X ∈
              ((Finset.univ : Finset V).powersetCard #(G.externalNeighborFinset X)).filter
                (Disjoint X) :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, hdisj_XN⟩
          exact hdense x hx_icc #(G.externalNeighborFinset X) hy_rng X hX_pow
            (G.externalNeighborFinset X) hN_pow hdense_ex
      · have hgt_small : 25 * Real.sqrt L < (x : ℝ) := lt_of_not_ge hsmall
        by_cases hmedium : (x : ℝ) ≤ 9 * (n : ℝ) / L
        · have hx_icc : x ∈ Finset.Icc (Nat.ceil (25 * Real.sqrt L))
              (Nat.floor (9 * (n : ℝ) / L)) :=
            Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hgt_small.le, Nat.le_floor hmedium⟩
          have hX_pow : X ∈ (Finset.univ : Finset V).powersetCard x :=
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, rfl⟩
          have hnot_le := hmed x hx_icc X hX_pow
          omega
        · have hgt_med : 9 * (n : ℝ) / L < (x : ℝ) := lt_of_not_ge hmedium
          by_contra! hnot
          set N := G.externalNeighborFinset X
          set Y := Finset.univ \ (X ∪ N)
          have hdisj_XY : Disjoint X Y :=
            Finset.disjoint_left.mpr fun a ha hb ↦
              (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left N ha)
          have hdisj_XN : Disjoint X N :=
            Finset.disjoint_left.mpr fun a ha hb ↦ (G.mem_externalNeighborFinset_iff.mp hb).1 ha
          have hY_card_nat : #Y = n - (x + #N) := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Finset.card_union_of_disjoint hdisj_XN]
          have hxN_le_n : x + #N ≤ n := by
            have h := Finset.card_le_univ (X ∪ N)
            rw [Finset.card_union_of_disjoint hdisj_XN] at h
            exact h
          have hY_ge : (n : ℝ) / 4 ≤ (#Y : ℝ) := by
            rw [hY_card_nat, Nat.cast_sub hxN_le_n, Nat.cast_add]
            have hN_r : (#N : ℝ) ≤ 2 * (x : ℝ) - 1 := by
              have : #N + 1 ≤ 2 * x := by omega
              have : (#N : ℝ) + 1 ≤ 2 * (x : ℝ) := by exact_mod_cast this
              linarith
            linarith
          have hX_mem : X ∈ (Finset.univ : Finset V).powerset.filter
              (fun X ↦ 9 * (n : ℝ) / L ≤ (#X : ℝ)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ X), hgt_med.le⟩
          have hY_mem : Y ∈ (Finset.univ : Finset V).powerset.filter
              (fun Y ↦ Disjoint X Y ∧ (n : ℝ) / 4 ≤ (#Y : ℝ)) :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.subset_univ Y), hdisj_XY, hY_ge⟩
          obtain ⟨a, ha, b, hb, hadj⟩ := hcut X hX_mem Y hY_mem
          have hbX : b ∉ X := fun h ↦ (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left N h)
          have hbN : b ∉ N := fun h ↦ (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right X h)
          exact hbN (G.mem_externalNeighborFinset_iff.mpr ⟨hbX, a, ha, hadj⟩)
  refine ⟨?_, hexp⟩
  by_contra hnc
  obtain ⟨S, hS1, hS_half, hS_cut⟩ := exists_cut_finset_of_not_connected (by omega) hnc
  have hS_ext : G.externalNeighborFinset S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro b hb
    obtain ⟨hbS, a, haS, hadj⟩ := G.mem_externalNeighborFinset_iff.mp hb
    exact hS_cut a haS b hbS hadj
  by_cases hSq : #S ≤ n / 4
  · have h2S := hexp S hSq
    rw [hS_ext, Finset.card_empty] at h2S
    omega
  · have hSq_gt : n / 4 < #S := lt_of_not_ge hSq
    have hS_ge_r : (n : ℝ) / 4 ≤ (#S : ℝ) := by
      have h1 : n < 4 * #S := by omega
      have h2 : (n : ℝ) < 4 * (#S : ℝ) := by exact_mod_cast h1
      linarith
    have h9_le : 9 * (n : ℝ) / L ≤ (n : ℝ) / 4 := by
      rw [div_le_div_iff₀ hL_pos (by norm_num)]
      nlinarith
    set Y := Finset.univ \ S
    have hdisj_SY : Disjoint S Y := disjoint_sdiff_self_right
    have hY_ge : (n : ℝ) / 4 ≤ (#Y : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      have hS_le_n : #S ≤ n := Finset.card_le_univ S
      rw [Nat.cast_sub hS_le_n]
      have hS_half_r : (#S : ℝ) ≤ (n : ℝ) / 2 := by
        have h1 : 2 * #S ≤ n := by omega
        have h2 : 2 * (#S : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
        linarith
      linarith
    have hS_mem : S ∈ (Finset.univ : Finset V).powerset.filter
        (fun X ↦ 9 * (n : ℝ) / L ≤ (#X : ℝ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), h9_le.trans hS_ge_r⟩
    have hY_mem : Y ∈ (Finset.univ : Finset V).powerset.filter
        (fun Y ↦ Disjoint S Y ∧ (n : ℝ) / 4 ≤ (#Y : ℝ)) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ Y), hdisj_SY, hY_ge⟩
    obtain ⟨a, ha, b, hb, hadj⟩ := hcut S hS_mem Y hY_mem
    exact hS_cut a ha b (Finset.mem_sdiff.mp hb).2 hadj

end SimpleGraph.PosaThresholdDetail
