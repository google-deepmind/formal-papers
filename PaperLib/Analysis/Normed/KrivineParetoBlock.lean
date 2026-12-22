/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Analysis.Normed.Lp.PiLp
import PaperLib.Analysis.Normed.KrivineParetoProb
import PaperLib.Analysis.Normed.LpSpreadingVariance
import PaperLib.Probability.Concentration.ProductEfronStein

/-!
# Truncated-Pareto Ordered Block Theorem for Spreading Norms

This module proves the truncated-Pareto i.i.d. ordered block theorem for `ℓ_p`-equivalent
`1`-unconditional spreading norms (`1 < p < ∞`) on `ℕ →₀ ℝ`, providing the core finite-dimensional
block extraction step for Krivine's finite `ℓ_p` block nondistortability theorem under standard
Lean axioms.

## Main declarations

- `PaperLib.exists_lp_orderedBlock_of_spreading`: for every `1 < p < ∞`, `K ≥ 1`, `m ≥ 1`, and
  `ε > 0`, every `1`-unconditional spreading norm `μ` on `ℕ →₀ ℝ` satisfying
  `K⁻¹ * ‖a‖_p ≤ μ a ≤ K * ‖a‖_p` admits normalized strictly ordered blocks `w : Fin m → ℕ →₀ ℝ`
  that are `(1 + ε)`-equivalent to `ℓ_p^m`.

## References

- J.-L. Krivine, *Sous-espaces de dimension finie des espaces de Banach réticulés*, Ann. of Math.
  (2) **104** (1976), 1–29, Theorem 0.2 (DOI: `10.2307/1971054`).
- H. P. Rosenthal, *On a theorem of J. L. Krivine concerning block finite representability of `ℓ^p`
  in general Banach spaces*, J. Funct. Anal. **28** (1978), 197–225, Theorem 1
  (DOI: `10.1016/0022-1236(78)90086-1`).
- H. Lemberg, *Nouvelle démonstration d'un théorème de J.-L. Krivine sur la finie représentation
  de `ℓ_p` dans un espace de Banach*, Israel J. Math. **39** (1981), 341–348
  (DOI: `10.1007/BF02761677`).
-/

public section

noncomputable section

namespace PaperLib

open PaperLib.Probability.Concentration PaperLib.NormedSpace PaperLib.KrivinePareto

section ParetoBlock

/-- Block projection `t ↦ t / N` from `Fin (m * N)` to `Fin m`. -/
private def blkIdx {m N : ℕ} (t : Fin (m * N)) : Fin m :=
  ⟨t.val / N, Nat.div_lt_of_lt_mul (mul_comm m N ▸ t.isLt)⟩

/-- Finite `ℓ_p` norm on `Fin m → ℝ` (`0 < p`). -/
private def lpFin {m : ℕ} (p : ℝ) (b : Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, |b j| ^ p) ^ (1 / p)

private lemma lpFin_eq_norm_toLp {m : ℕ} {p : ℝ} (hp : 0 < p) (b : Fin m → ℝ) :
    lpFin p b = ‖WithLp.toLp (ENNReal.ofReal p) b‖ := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [PiLp.norm_eq_sum (ENNReal.toReal_pos hp_ne hp_top), ENNReal.toReal_ofReal hp.le]
  simp [lpFin, Real.norm_eq_abs]

private lemma lpFin_add_le {m : ℕ} {p : ℝ} (hp : 1 ≤ p) (a b : Fin m → ℝ) :
    lpFin p (a + b) ≤ lpFin p a + lpFin p b := by
  have _ : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  have hp_pos : 0 < p := by linarith
  rw [lpFin_eq_norm_toLp hp_pos, lpFin_eq_norm_toLp hp_pos, lpFin_eq_norm_toLp hp_pos]
  exact norm_add_le (WithLp.toLp (ENNReal.ofReal p) a) (WithLp.toLp (ENNReal.ofReal p) b)

/-- Explicit finite positive grid net on the nonnegative `ℓ_p^m` unit sphere. -/
private lemma exists_pos_lp_sphere_net {m : ℕ} (hm : 1 ≤ m) {p δ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ) :
    ∃ (Q : ℕ) (_ : 1 ≤ Q) (netVec : (Fin m → Fin Q) → Fin m → ℝ),
      (∀ g j, 0 < netVec g j ∧ netVec g j ≤ 1) ∧
      (∀ g, ∑ j : Fin m, (netVec g j) ^ p = 1) ∧
      ∀ x : Fin m → ℝ, (∀ j, 0 ≤ x j) → ∑ j : Fin m, (x j) ^ p = 1 →
        ∃ g : Fin m → Fin Q, ∀ j, |netVec g j - x j| ≤ δ := by
  have hp_pos : 0 < p := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt (((m : ℝ) ^ (1 / p) + 1) / δ)
  let Q : ℕ := max 1 Q₀
  have hQ1 : 1 ≤ Q := le_max_left _ _
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.2 hQ1
  have hQ_gt : ((m : ℝ) ^ (1 / p) + 1) / δ < (Q : ℝ) :=
    hQ₀.trans_le (Nat.cast_le.2 (le_max_right _ _))
  let y : (Fin m → Fin Q) → Fin m → ℝ := fun g j ↦ ((g j : ℕ) + 1 : ℝ) / (Q : ℝ)
  have hy_pos : ∀ g j, 0 < y g j := fun g j ↦ div_pos (by positivity) hQ_pos
  have hy_le1 : ∀ g j, y g j ≤ 1 := fun g j ↦ by
    rw [div_le_one hQ_pos]
    exact_mod_cast (Nat.succ_le_of_lt (g j).isLt)
  let r : (Fin m → Fin Q) → ℝ := fun g ↦ (∑ j : Fin m, (y g j) ^ p) ^ (1 / p)
  have hr_pos : ∀ g, 0 < r g := fun g ↦ by
    refine Real.rpow_pos_of_pos ?_ _
    have h0 : Fin m := ⟨0, hm⟩
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (hy_pos g h0) p)
      (Finset.single_le_sum (f := fun j ↦ (y g j) ^ p)
        (fun j _ ↦ Real.rpow_nonneg (hy_pos g j).le p) (Finset.mem_univ h0))
  let netVec : (Fin m → Fin Q) → Fin m → ℝ := fun g j ↦ y g j / r g
  refine ⟨Q, hQ1, netVec, ?_, ?_, ?_⟩
  · intro g j
    refine ⟨div_pos (hy_pos g j) (hr_pos g), ?_⟩
    rw [div_le_one (hr_pos g)]
    have h1 : (y g j) ^ p ≤ ∑ i : Fin m, (y g i) ^ p :=
      Finset.single_le_sum (f := fun i ↦ (y g i) ^ p)
        (fun i _ ↦ Real.rpow_nonneg (hy_pos g i).le p) (Finset.mem_univ j)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (hy_pos g j).le p) h1 (by positivity : 0 ≤ 1 / p)
    rwa [← Real.rpow_mul (hy_pos g j).le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h2
  · intro g
    have hrp : (r g) ^ p = ∑ j : Fin m, (y g j) ^ p := by
      dsimp [r]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hy_pos g i).le p),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hsum_pos : 0 < ∑ j : Fin m, (y g j) ^ p := by
      have h0 : Fin m := ⟨0, hm⟩
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos (hy_pos g h0) p)
        (Finset.single_le_sum (f := fun j ↦ (y g j) ^ p)
          (fun j _ ↦ Real.rpow_nonneg (hy_pos g j).le p) (Finset.mem_univ h0))
    have hterm : ∀ j, (netVec g j) ^ p = (y g j) ^ p / ∑ i : Fin m, (y g i) ^ p := fun j ↦ by
      dsimp [netVec]
      rw [Real.div_rpow (hy_pos g j).le (hr_pos g).le, hrp]
    simp_rw [hterm, ← Finset.sum_div]
    exact div_self hsum_pos.ne'
  · intro x hx0 hxsum
    have hx_le1 : ∀ j, x j ≤ 1 := fun j ↦ by
      have h1 : (x j) ^ p ≤ 1 := by
        rw [← hxsum]
        exact Finset.single_le_sum (f := fun i ↦ (x i) ^ p)
          (fun i _ ↦ Real.rpow_nonneg (hx0 i) p) (Finset.mem_univ j)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (hx0 j) p) h1 (by positivity : 0 ≤ 1 / p)
      rwa [← Real.rpow_mul (hx0 j), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        Real.one_rpow] at h2
    let g : Fin m → Fin Q := fun j ↦ ⟨min (Q - 1) ⌊(Q : ℝ) * x j⌋₊, by omega⟩
    have hxy : ∀ j, x j ≤ y g j ∧ y g j ≤ x j + 1 / (Q : ℝ) := fun j ↦ by
      dsimp [y, g]
      by_cases hlt : ⌊(Q : ℝ) * x j⌋₊ ≤ Q - 1
      · rw [min_eq_right hlt]
        have h1 : (Q : ℝ) * x j < (⌊(Q : ℝ) * x j⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (⌊(Q : ℝ) * x j⌋₊ : ℝ) ≤ (Q : ℝ) * x j :=
          Nat.floor_le (mul_nonneg hQ_pos.le (hx0 j))
        refine ⟨?_, ?_⟩
        · rw [le_div_iff₀ hQ_pos]; linarith
        · rw [div_le_iff₀ hQ_pos]; field_simp [hQ_pos.ne']; linarith
      · push Not at hlt
        rw [min_eq_left (Nat.le_of_lt hlt)]
        have hQ_le : (Q : ℝ) ≤ (⌊(Q : ℝ) * x j⌋₊ : ℝ) := by
          exact_mod_cast (show Q ≤ ⌊(Q : ℝ) * x j⌋₊ by omega)
        have hQx : (Q : ℝ) ≤ (Q : ℝ) * x j :=
          hQ_le.trans (Nat.floor_le (mul_nonneg hQ_pos.le (hx0 j)))
        have hx1 : 1 ≤ x j := by nlinarith
        have hxeq : x j = 1 := le_antisymm (hx_le1 j) hx1
        have hcast : ((Q - 1 : ℕ) : ℝ) + 1 = (Q : ℝ) := by
          rw [Nat.cast_sub hQ1]; push_cast; ring
        rw [hcast, div_self hQ_pos.ne', hxeq]
        exact ⟨le_rfl, by linarith [div_nonneg zero_le_one hQ_pos.le]⟩
    have hr_ge1 : 1 ≤ r g := by
      have hsum_ge : 1 ≤ ∑ j : Fin m, (y g j) ^ p := by
        rw [← hxsum]
        exact Finset.sum_le_sum fun j _ ↦
          Real.rpow_le_rpow (hx0 j) (hxy j).1 hp_pos.le
      have h := Real.rpow_le_rpow zero_le_one hsum_ge (by positivity : 0 ≤ 1 / p)
      rwa [Real.one_rpow] at h
    have hr_le : r g ≤ 1 + (m : ℝ) ^ (1 / p) / (Q : ℝ) := by
      have hrg : r g = lpFin p (y g) := by
        dsimp [r, lpFin]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by rw [abs_of_pos (hy_pos g j)]
      have hxb : lpFin p x = 1 := by
        dsimp [lpFin]
        have : ∑ j : Fin m, |x j| ^ p = 1 := by
          rw [← hxsum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [abs_of_nonneg (hx0 j)]
        rw [this, Real.one_rpow]
      have hdiff : lpFin p (y g - x) ≤ (m : ℝ) ^ (1 / p) / (Q : ℝ) := by
        dsimp [lpFin]
        have hle : ∑ j : Fin m, |y g j - x j| ^ p ≤ (m : ℝ) * (1 / (Q : ℝ)) ^ p := by
          calc ∑ j : Fin m, |y g j - x j| ^ p
              ≤ ∑ _j : Fin m, (1 / (Q : ℝ)) ^ p := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have h0 : 0 ≤ y g j - x j := sub_nonneg.2 (hxy j).1
                rw [abs_of_nonneg h0]
                exact Real.rpow_le_rpow h0 (by linarith [(hxy j).2]) hp_pos.le
            _ = (m : ℝ) * (1 / (Q : ℝ)) ^ p := by simp
        calc (∑ j : Fin m, |y g j - x j| ^ p) ^ (1 / p)
            ≤ ((m : ℝ) * (1 / (Q : ℝ)) ^ p) ^ (1 / p) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
                hle (by positivity)
          _ = (m : ℝ) ^ (1 / p) * ((1 / (Q : ℝ)) ^ p) ^ (1 / p) :=
              Real.mul_rpow hm_pos.le (Real.rpow_nonneg (by positivity) p)
          _ = (m : ℝ) ^ (1 / p) / (Q : ℝ) := by
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne',
                Real.rpow_one, mul_one_div]
      have htri := lpFin_add_le hp x (y g - x)
      rw [add_sub_cancel, ← hrg, hxb] at htri
      linarith
    refine ⟨g, fun j ↦ ?_⟩
    have hsplit : netVec g j - x j = (y g j / r g - y g j) + (y g j - x j) := by ring
    have hterm1 : |y g j / r g - y g j| ≤ r g - 1 := by
      have hle0 : y g j / r g ≤ y g j := div_le_self (hy_pos g j).le hr_ge1
      rw [abs_of_nonpos (sub_nonpos.2 hle0)]
      have h1 : y g j - y g j / r g = (y g j / r g) * (r g - 1) := by
        field_simp [(hr_pos g).ne']
      rw [neg_sub, h1]
      have hdiv_le1 : y g j / r g ≤ 1 :=
        (div_le_one (hr_pos g)).2 ((hy_le1 g j).trans hr_ge1)
      nlinarith [sub_nonneg.2 hr_ge1]
    have hterm2 : |y g j - x j| ≤ 1 / (Q : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.2 (hxy j).1)]
      linarith [(hxy j).2]
    have htot : ((m : ℝ) ^ (1 / p) + 1) / (Q : ℝ) ≤ δ := by
      rw [div_le_iff₀ hQ_pos]
      rw [div_lt_iff₀ hδ] at hQ_gt
      linarith
    calc |netVec g j - x j|
        ≤ |y g j / r g - y g j| + |y g j - x j| := by rw [hsplit]; exact abs_add_le _ _
      _ ≤ (r g - 1) + 1 / (Q : ℝ) := add_le_add hterm1 hterm2
      _ ≤ ((m : ℝ) ^ (1 / p) + 1) / (Q : ℝ) := by
          have : (m : ℝ) ^ (1 / p) / (Q : ℝ) + 1 / (Q : ℝ) =
              ((m : ℝ) ^ (1 / p) + 1) / (Q : ℝ) := by ring
          linarith
      _ ≤ δ := htot

/-- Lower bound on `fInt M0` via Chebyshev on `∑ u, Y_u ^ p`. -/
private lemma fInt_lower_bound {q p K : ℝ} {S H M0 : ℕ}
    (hq : 1 < q) (hp : 1 < p) (hK : 0 < K) (hH : 1 ≤ H) (hM0 : 1 ≤ M0)
    (μ : LpSpreadingNorm p K)
    (hcheb : 64 * (q ^ (S + H)) ^ (2 * p) ≤
      (M0 : ℝ) * ((H : ℝ) * (1 - q ^ (-p)) / (1 - q ^ (-(p * (H : ℝ))))) ^ 2) :
    let E_Yp : ℝ := (H : ℝ) * (1 - q ^ (-p)) / (1 - q ^ (-(p * (H : ℝ))))
    (1 / 2 : ℝ) * K⁻¹ * ((M0 : ℝ) * E_Yp) ^ (1 / p) ≤
      finExpect (M := M0) (fun _ ↦ intW q p H) (fun η ↦ μ (finVec fun u ↦ intVal q H (η u))) := by
  intro E_Yp
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < p := by linarith
  have hw := intW_nonneg hq hp_pos hH
  have hsum := sum_intW hq hp_pos hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.2 hH
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := Nat.cast_pos.2 hM0
  have hE_pos : 0 < E_Yp := by
    have h1 : 0 < 1 - q ^ (-p) :=
      sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))
    have h2 : 0 < 1 - q ^ (-(p * (H : ℝ))) :=
      sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hq (by nlinarith))
    exact div_pos (mul_pos hH_pos h1) h2
  let Z : (Fin M0 → Fin H) → ℝ := fun η ↦ ∑ u : Fin M0, (intVal q H (η u)) ^ p
  have hEZ : finExpect (fun _ ↦ intW q p H) Z = (M0 : ℝ) * E_Yp := by
    dsimp only [Z]
    rw [finExpect_sum]
    have hcoord : ∀ u : Fin M0,
        finExpect (M := M0) (fun _ ↦ intW q p H) (fun η ↦ (intVal q H (η u)) ^ p) = E_Yp :=
      fun u ↦ by
        rw [finExpect_coord (fun _ ↦ hsum) u (fun x ↦ (intVal q H x) ^ p)]
        exact sum_intW_mul_intVal_rpow hq hp_pos hH
    rw [Finset.sum_congr rfl fun u _ ↦ hcoord u]
    simp
  have hVarZ : finVar (fun _ ↦ intW q p H) Z ≤ (M0 : ℝ) * (q ^ (S + H)) ^ (2 * p) := by
    have hbd : ∀ k : Fin H, (intVal q H k) ^ p ≤ (q ^ (S + H)) ^ p := fun k ↦
      Real.rpow_le_rpow (pow_nonneg hq_pos.le _)
        (pow_le_pow_right₀ hq.le (by have := k.isLt; omega)) hp_pos.le
    have hvar1 := finVar_sum_coord_le_mul_sq (M := M0) (fun _ ↦ hw) (fun _ ↦ hsum)
      (fun _ k ↦ (intVal q H k) ^ p) (R := (q ^ (S + H)) ^ p) fun _ k ↦ by
        have hk_nn : 0 ≤ intVal q H k := pow_nonneg hq_pos.le _
        rw [abs_of_nonneg (Real.rpow_nonneg hk_nn p)]
        exact hbd k
    refine hvar1.trans_eq ?_
    congr 1
    rw [← Real.rpow_natCast ((q ^ (S + H)) ^ p) 2, ← Real.rpow_mul (pow_nonneg hq_pos.le _)]
    congr 1; push_cast; ring
  let t : ℝ := (1 / 4 : ℝ) * ((M0 : ℝ) * E_Yp)
  have ht_pos : 0 < t := by positivity
  have hprob_bad : finExpect (fun _ ↦ intW q p H)
      (fun η ↦ if t ≤ |Z η - finExpect (fun _ ↦ intW q p H) Z| then 1 else 0) ≤ 1 / 4 := by
    refine (finProb_abs_sub_ge_le (fun _ ↦ hw) ht_pos Z).trans ?_
    rw [div_le_iff₀ (sq_pos_of_pos ht_pos)]
    refine hVarZ.trans ?_
    dsimp [t]
    nlinarith [hcheb, sq_nonneg ((M0 : ℝ) * E_Yp)]
  have hlow_Z : (1 / 2 : ℝ) * ((M0 : ℝ) * E_Yp) ^ (1 / p) ≤
      finExpect (fun _ ↦ intW q p H) (fun η ↦ (Z η) ^ (1 / p)) := by
    let c : ℝ := ((3 / 4 : ℝ) * ((M0 : ℝ) * E_Yp)) ^ (1 / p)
    have hc_ge : (3 / 4 : ℝ) * ((M0 : ℝ) * E_Yp) ^ (1 / p) ≤ c := by
      dsimp [c]
      conv_rhs => rw [Real.mul_rpow (by norm_num) (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
      have hle1 : 1 / p ≤ 1 := div_le_one_of_le₀ hp.le hp_pos.le
      have hge := Real.rpow_le_rpow_of_exponent_ge' (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (3 / 4 : ℝ) ≤ 1) (by positivity : 0 ≤ 1 / p) hle1
      simpa [Real.rpow_one] using hge
    have hpt : ∀ η : Fin M0 → Fin H,
        c * (1 - if t ≤ |Z η - finExpect (fun _ ↦ intW q p H) Z| then 1 else 0) ≤
          (Z η) ^ (1 / p) := by
      intro η
      split_ifs with hbad
      · rw [sub_self, mul_zero]
        exact Real.rpow_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (pow_nonneg hq_pos.le _) p) _
      · push Not at hbad
        rw [sub_zero, mul_one]
        rw [hEZ, abs_lt] at hbad
        have hZge : (3 / 4 : ℝ) * ((M0 : ℝ) * E_Yp) ≤ Z η := by dsimp [t] at hbad; linarith
        exact Real.rpow_le_rpow (by positivity) hZge (by positivity)
    have hE := finExpect_le_finExpect (fun _ ↦ hw) hpt
    rw [finExpect_mul_left, finExpect_sub, finExpect_const (fun _ ↦ hsum)] at hE
    have h34 : (3 / 4 : ℝ) ≤ 1 - finExpect (fun _ ↦ intW q p H)
        (fun η ↦ if t ≤ |Z η - finExpect (fun _ ↦ intW q p H) Z| then 1 else 0) := by linarith
    have hc_nn : 0 ≤ c := Real.rpow_nonneg (by positivity) _
    calc (1 / 2 : ℝ) * ((M0 : ℝ) * E_Yp) ^ (1 / p)
        ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) * ((M0 : ℝ) * E_Yp) ^ (1 / p)) := by
          nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ (M0 : ℝ) * E_Yp) (1 / p)]
      _ ≤ c * (3 / 4 : ℝ) := by nlinarith
      _ ≤ c * (1 - finExpect (fun _ ↦ intW q p H)
            (fun η ↦ if t ≤ |Z η - finExpect (fun _ ↦ intW q p H) Z| then 1 else 0)) :=
          mul_le_mul_of_nonneg_left h34 hc_nn
      _ ≤ finExpect (fun _ ↦ intW q p H) (fun η ↦ (Z η) ^ (1 / p)) := hE
  calc (1 / 2 : ℝ) * K⁻¹ * ((M0 : ℝ) * E_Yp) ^ (1 / p)
      = K⁻¹ * ((1 / 2 : ℝ) * ((M0 : ℝ) * E_Yp) ^ (1 / p)) := by ring
    _ ≤ K⁻¹ * finExpect (fun _ ↦ intW q p H) (fun η ↦ (Z η) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hlow_Z (inv_nonneg.2 hK.le)
    _ = finExpect (fun _ ↦ intW q p H) (fun η ↦ K⁻¹ * (Z η) ^ (1 / p)) :=
        (finExpect_mul_left _ _ _).symm
    _ ≤ finExpect (fun _ ↦ intW q p H) (fun η ↦ μ (finVec fun u ↦ intVal q H (η u))) := by
        refine finExpect_le_finExpect (fun _ ↦ hw) fun η ↦ ?_
        refine le_trans ?_ (μ.lower _)
        rw [lpNorm_finVec hp_pos]
        refine le_of_eq (congrArg (K⁻¹ * ·) (congrArg (· ^ (1 / p)) ?_))
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hu_nn : 0 ≤ intVal q H (η u) := pow_nonneg hq_pos.le _
        rw [abs_of_nonneg hu_nn]

/-- Fiber cardinality of the block projection `blkIdx` on `Fin (m * N)`. -/
private lemma card_blk_fiber {m N : ℕ} (hN : 1 ≤ N) (j : Fin m) :
    (Finset.univ.filter (fun t : Fin (m * N) ↦ blkIdx t = j)).card = N := by
  refine (Finset.card_bij
    (s := Finset.univ.filter (fun t : Fin (m * N) ↦ blkIdx t = j))
    (t := Finset.range N) (fun t _ ↦ t.val % N) ?_ ?_ ?_).trans (Finset.card_range N)
  · intro t _; exact Finset.mem_range.2 (Nat.mod_lt _ hN)
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : t₁.val / N = j.val := congrArg Fin.val (Finset.mem_filter.1 ht₁).2
    have h2 : t₂.val / N = j.val := congrArg Fin.val (Finset.mem_filter.1 ht₂).2
    exact Fin.ext (by
      rw [← Nat.div_add_mod t₁.val N, ← Nat.div_add_mod t₂.val N, h1, h2, heq])
  · intro r hr
    rw [Finset.mem_range] at hr
    have hlt : j.val * N + r < m * N := by
      have hj : j.val + 1 ≤ m := j.isLt
      calc j.val * N + r < j.val * N + N := Nat.add_lt_add_left hr _
        _ = (j.val + 1) * N := by ring
        _ ≤ m * N := Nat.mul_le_mul_right N hj
    refine ⟨⟨j.val * N + r, hlt⟩, ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext ?_⟩
      dsimp [blkIdx]
      rw [mul_comm j.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt hr, add_zero]
    · simp [Nat.add_mod, Nat.mod_eq_of_lt hr]

/-- Positivity of auxiliary truncated-Pareto parameters. -/
private lemma pareto_params_pos {H N : ℕ} {q p : ℝ}
    (hq : 1 < q) (hp : 1 < p) (hH : 1 ≤ H) (hN : 1 ≤ N) :
    0 < q ∧ 0 < p ∧ (0 : ℝ) < (H : ℝ) ∧ (0 : ℝ) < (N : ℝ) ∧
      0 < 1 - q ^ (-(p * (H : ℝ))) ∧ 0 < 1 - q ^ (-p) := by
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < p := by linarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.2 hH
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  exact ⟨hq_pos, hp_pos, hH_pos, hN_pos,
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hq (by nlinarith)),
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))⟩

/-- Bias bound `|E[μ(goodVec)] - fInt M0| ≤ (η / 4) * fInt M0`. -/
private lemma pareto_good_bias_le {m S H N M0 : ℕ} {q p K η : ℝ}
    (hq : 1 < q) (hp : 1 < p) (hK : 0 < K) (hH : 1 ≤ H) (hN : 1 ≤ N)
    (μ : LpSpreadingNorm p K)
    (sh : Fin m → Option ℕ) (hsh : ∀ j s, sh j = some s → s ≤ S)
    (hcoef_low : q ^ (-p) ≤
      ∑ j : Fin m, (match sh j with | none => (0 : ℝ) | some s => (q ^ s)⁻¹) ^ p)
    (hcoef_up :
      ∑ j : Fin m, (match sh j with | none => (0 : ℝ) | some s => (q ^ s)⁻¹) ^ p ≤ 1)
    (hM0_le : (M0 : ℝ) ≤ (N : ℝ) * (1 - q ^ (-(p * (H : ℝ)))))
    (hM0_gt : (N : ℝ) * (1 - q ^ (-(p * (H : ℝ)))) - 1 < (M0 : ℝ))
    (h1_le : 1 ≤ (1 - q ^ (-p)) * (1 - q ^ (-(p * (H : ℝ)))) * (N : ℝ) / 8)
    (hsqrt_le : Real.sqrt ((m : ℝ) * (N : ℝ)) ≤
      (1 - q ^ (-p)) * (1 - q ^ (-(p * (H : ℝ)))) * (N : ℝ) / 8)
    (hq_err : 2 * K ^ 2 * (2 * (1 - q ^ (-p))) ^ (1 / p) ≤ η / 4)
    (hfInt_low : (1 / 2 : ℝ) * K⁻¹ *
      ((M0 : ℝ) * ((H : ℝ) * (1 - q ^ (-p)) / (1 - q ^ (-(p * (H : ℝ)))))) ^ (1 / p) ≤
      finExpect (M := M0) (fun _ ↦ intW q p H)
        (fun η' ↦ μ (finVec fun u ↦ intVal q H (η' u)))) :
    let L := S + H
    let fInt : ℕ → ℝ := fun k ↦
      finExpect (M := k) (fun _ ↦ intW q p H) (fun η' ↦ μ (finVec fun u ↦ intVal q H (η' u)))
    |finExpect (fun _ ↦ paretoW q p L) (fun ω : Fin (m * N) → Fin (L + 1) ↦
        μ (finVec fun t ↦ goodVal q H L (sh (blkIdx t)) (ω t))) - fInt M0| ≤
      (η / 4) * fInt M0 := by
  intro L fInt
  obtain ⟨hq_pos, hp_pos, hH_pos, hN_pos, hP0_pos, h1mqp_pos⟩ := pareto_params_pos hq hp hH hN
  let P0 : ℝ := 1 - q ^ (-(p * (H : ℝ)))
  let E_Yp : ℝ := (H : ℝ) * (1 - q ^ (-p)) / P0
  have hE_pos : 0 < E_Yp := div_pos (mul_pos hH_pos h1mqp_pos) hP0_pos
  have hwP := paretoW_nonneg hq hp_pos L
  have hsumP := sum_paretoW (p := p) hq L
  have hfac := finExpect_good_eq_fInt_card (M := m * N) (S := S) (H := H) hq hp_pos hH μ
    (fun t ↦ sh (blkIdx t)) (fun t s h ↦ hsh (blkIdx t) s h)
  let Ktot : (Fin (m * N) → Fin (L + 1)) → ℝ := fun ω ↦
    ∑ t : Fin (m * N), if goodVal q H L (sh (blkIdx t)) (ω t) ≠ 0 then (1 : ℝ) else 0
  have hKtot_eq : ∀ ω, ((Finset.univ.filter (fun t : Fin (m * N) ↦
      goodVal q H L (sh (blkIdx t)) (ω t) ≠ 0)).card : ℝ) = Ktot ω := fun ω ↦ by
    dsimp [Ktot]; rw [Finset.sum_boole]
  have hstep1 : |finExpect (fun _ ↦ paretoW q p L) (fun ω : Fin (m * N) → Fin (L + 1) ↦
        μ (finVec fun t ↦ goodVal q H L (sh (blkIdx t)) (ω t))) - fInt M0| ≤
      K * (finExpect (fun _ ↦ paretoW q p L)
        (fun ω ↦ |Ktot ω - (M0 : ℝ)|) * E_Yp) ^ (1 / p) := by
    rw [hfac, ← finExpect_const (fun _ ↦ hsumP) (fInt M0), ← finExpect_sub]
    refine (abs_finExpect_le (fun _ ↦ hwP) _).trans ?_
    have hpt_lip : ∀ ω : Fin (m * N) → Fin (L + 1),
        |fInt (Finset.univ.filter (fun t : Fin (m * N) ↦
            goodVal q H L (sh (blkIdx t)) (ω t) ≠ 0)).card - fInt M0| ≤
          K * (|Ktot ω - (M0 : ℝ)| * E_Yp) ^ (1 / p) := fun ω ↦ by
      have hlip := abs_fInt_sub_le hq hp hH μ
        (Finset.univ.filter (fun t : Fin (m * N) ↦
          goodVal q H L (sh (blkIdx t)) (ω t) ≠ 0)).card M0
      dsimp only at hlip
      rwa [hKtot_eq ω] at hlip
    refine (finExpect_le_finExpect (fun _ ↦ hwP) hpt_lip).trans ?_
    rw [finExpect_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    refine (finExpect_rpow_inv_le (fun _ ↦ hwP) (fun _ ↦ hsumP) hp.le
      (fun ω ↦ by positivity)).trans_eq ?_
    congr 1
    rw [show (fun ω ↦ |Ktot ω - (M0 : ℝ)| * E_Yp) = (fun ω ↦ E_Yp * |Ktot ω - (M0 : ℝ)|) from
      funext fun ω ↦ mul_comm _ _, finExpect_mul_left, mul_comm]
  have hcoord_prob : ∀ (s0 : Option ℕ), (∀ s, s0 = some s → s ≤ S) →
      ∑ x : Fin (L + 1), paretoW q p L x * (if goodVal q H L s0 x ≠ 0 then (1 : ℝ) else 0) =
        (match s0 with | none => 0 | some s => ((q ^ s)⁻¹) ^ p) * P0 := by
    intro s0 hs0
    cases s0 with
    | none => simp [goodVal_none]
    | some s =>
      have hsS : s ≤ S := hs0 s rfl
      rw [Fin.sum_univ_succ]
      simp only [goodVal_some_zero, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero,
        zero_add, goodVal_some_succ]
      have hcond : ∀ r : Fin L,
          ((if s ≤ (r : ℕ) ∧ (r : ℕ) < s + H then q ^ ((r : ℕ) - s) else 0) ≠ 0) ↔
            (s ≤ (r : ℕ) ∧ (r : ℕ) < s + H) := fun r ↦ by
        split_ifs with h
        · exact ⟨fun _ ↦ h, fun _ ↦ (pow_pos hq_pos _).ne'⟩
        · simp [h]
      simp_rw [hcond, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      have hbij : ∑ r ∈ Finset.univ.filter (fun r : Fin L ↦ s ≤ (r : ℕ) ∧ (r : ℕ) < s + H),
          paretoW q p L r.succ =
          ∑ k : Fin H, ((q ^ s)⁻¹) ^ p * ((1 - q ^ (-p)) * q ^ (-(p * (k : ℝ)))) := by
        refine Finset.sum_bij (fun r hr ↦ (⟨(r : ℕ) - s, by
            have := (Finset.mem_filter.1 hr).2; omega⟩ : Fin H)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r₁ hr₁ r₂ hr₂ heq
          have h1 := (Finset.mem_filter.1 hr₁).2
          have h2 := (Finset.mem_filter.1 hr₂).2
          have hv := congrArg Fin.val heq
          simp only at hv
          exact Fin.ext (by omega)
        · intro k _
          refine ⟨⟨s + k.val, by have := k.isLt; omega⟩, ?_, ?_⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp, by simp⟩
          · ext; simp
        · intro r hr
          have h1 := (Finset.mem_filter.1 hr).2
          rw [paretoW_succ]
          have hpow : q ^ (-(p * (r : ℝ))) =
              ((q ^ s)⁻¹) ^ p * q ^ (-(p * (((r : ℕ) - s : ℕ) : ℝ))) := by
            rw [Real.inv_rpow (pow_nonneg hq_pos.le s), ← Real.rpow_neg (pow_nonneg hq_pos.le s),
              ← Real.rpow_natCast q s, ← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]
            congr 1; rw [Nat.cast_sub h1.1]; ring
          rw [hpow]; ring
      rw [hbij, ← Finset.mul_sum, sum_pareto_shells hq H]
  let coef : Fin m → ℝ := fun j ↦ match sh j with | none => 0 | some s => (q ^ s)⁻¹
  have hEKtot : finExpect (fun _ ↦ paretoW q p L) Ktot =
      (N : ℝ) * P0 * ∑ j : Fin m, (coef j) ^ p := by
    dsimp [Ktot]
    rw [finExpect_sum]
    have hterm : ∀ t : Fin (m * N),
        finExpect (M := m * N) (fun _ ↦ paretoW q p L)
          (fun ω ↦ if goodVal q H L (sh (blkIdx t)) (ω t) ≠ 0 then (1 : ℝ) else 0) =
          (coef (blkIdx t)) ^ p * P0 := fun t ↦ by
      rw [finExpect_coord (fun _ ↦ hsumP) t
        (fun x ↦ if goodVal q H L (sh (blkIdx t)) x ≠ 0 then (1 : ℝ) else 0)]
      rw [hcoord_prob (sh (blkIdx t)) (hsh (blkIdx t))]
      congr 1
      dsimp only [coef]
      cases sh (blkIdx t) with
      | none => exact (Real.zero_rpow hp_pos.ne').symm
      | some s => rfl
    simp_rw [hterm, ← Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin m)))
          (g := blkIdx) (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ j : Fin m,
        ∑ t ∈ Finset.univ.filter (fun t : Fin (m * N) ↦ blkIdx t = j),
          (coef (blkIdx t)) ^ p = (N : ℝ) * (coef j) ^ p := fun j ↦ by
      have hcongr : ∑ t ∈ Finset.univ.filter (fun t : Fin (m * N) ↦ blkIdx t = j),
          (coef (blkIdx t)) ^ p =
          ∑ _t ∈ Finset.univ.filter (fun t : Fin (m * N) ↦ blkIdx t = j), (coef j) ^ p :=
        Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.1 ht).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_blk_fiber hN j]
    simp_rw [hfib, ← Finset.mul_sum]
    ring
  have hVarK : finVar (fun _ ↦ paretoW q p L) Ktot ≤ (m : ℝ) * (N : ℝ) := by
    have h1 := finVar_sum_coord_le_mul_sq (M := m * N) (fun _ ↦ hwP) (fun _ ↦ hsumP)
      (fun t x ↦ if goodVal q H L (sh (blkIdx t)) x ≠ 0 then (1 : ℝ) else 0) (R := 1)
      (fun _ _ ↦ by split_ifs <;> norm_num)
    simpa [Ktot, Nat.cast_mul] using h1
  have hEabs : finExpect (fun _ ↦ paretoW q p L) (fun ω ↦ |Ktot ω - (M0 : ℝ)|) ≤
      2 * (1 - q ^ (-p)) * (M0 : ℝ) := by
    have htri_abs : finExpect (fun _ ↦ paretoW q p L) (fun ω ↦ |Ktot ω - (M0 : ℝ)|) ≤
        finExpect (fun _ ↦ paretoW q p L)
            (fun ω ↦ |Ktot ω - finExpect (fun _ ↦ paretoW q p L) Ktot|) +
          |finExpect (fun _ ↦ paretoW q p L) Ktot - (M0 : ℝ)| := by
      rw [← finExpect_const (fun _ ↦ hsumP)
          |finExpect (fun _ ↦ paretoW q p L) Ktot - (M0 : ℝ)|, ← finExpect_add]
      refine finExpect_le_finExpect (fun _ ↦ hwP) fun ω ↦ ?_
      have := abs_add_le (Ktot ω - finExpect (fun _ ↦ paretoW q p L) Ktot)
        (finExpect (fun _ ↦ paretoW q p L) Ktot - (M0 : ℝ))
      simpa [sub_add_sub_cancel] using this
    have hcs : finExpect (fun _ ↦ paretoW q p L)
          (fun ω ↦ |Ktot ω - finExpect (fun _ ↦ paretoW q p L) Ktot|) ≤
        Real.sqrt ((m : ℝ) * (N : ℝ)) := by
      have hsq := sq_sum_weight_le (fun ω ↦ Finset.prod_nonneg fun i _ ↦ hwP (ω i))
        (sum_prod_weight (fun _ ↦ hsumP))
        (fun ω ↦ |Ktot ω - finExpect (fun _ ↦ paretoW q p L) Ktot|)
      have hvar_eq : ∑ ω : Fin (m * N) → Fin (L + 1),
          (∏ i : Fin (m * N), paretoW q p L (ω i)) *
            |Ktot ω - finExpect (fun _ ↦ paretoW q p L) Ktot| ^ 2 =
          finVar (fun _ ↦ paretoW q p L) Ktot := by
        rw [finVar_eq_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ by rw [sq_abs]
      rw [hvar_eq] at hsq
      exact Real.le_sqrt_of_sq_le (hsq.trans hVarK)
    have hmean_diff : |finExpect (fun _ ↦ paretoW q p L) Ktot - (M0 : ℝ)| ≤
        (1 - q ^ (-p)) * ((N : ℝ) * P0) + 1 := by
      rw [hEKtot]
      have hNP_nn : 0 ≤ (N : ℝ) * P0 := mul_nonneg hN_pos.le hP0_pos.le
      have hlowE : q ^ (-p) * ((N : ℝ) * P0) ≤ (N : ℝ) * P0 * ∑ j, (coef j) ^ p := by
        rw [mul_comm (q ^ (-p))]; exact mul_le_mul_of_nonneg_left hcoef_low hNP_nn
      have hupE : (N : ℝ) * P0 * ∑ j, (coef j) ^ p ≤ (N : ℝ) * P0 := by
        simpa using mul_le_mul_of_nonneg_left hcoef_up hNP_nn
      have hsub : (1 - q ^ (-p)) * ((N : ℝ) * P0) = (N : ℝ) * P0 - q ^ (-p) * ((N : ℝ) * P0) := by
        ring
      have hNP_nn2 : 0 ≤ (1 - q ^ (-p)) * ((N : ℝ) * P0) := mul_nonneg h1mqp_pos.le hNP_nn
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h1_le' : 1 ≤ (1 - q ^ (-p)) * ((N : ℝ) * P0) / 8 := by linarith [h1_le]
    have hsqrt_le' : Real.sqrt ((m : ℝ) * (N : ℝ)) ≤ (1 - q ^ (-p)) * ((N : ℝ) * P0) / 8 := by
      linarith [hsqrt_le]
    have h1mqp_le1 : 1 - q ^ (-p) ≤ 1 := by linarith [Real.rpow_pos_of_pos hq_pos (-p)]
    have hNP_ge8 : 8 ≤ (N : ℝ) * P0 := by
      have hprod_le : (1 - q ^ (-p)) * ((N : ℝ) * P0) ≤ 1 * ((N : ℝ) * P0) :=
        mul_le_mul_of_nonneg_right h1mqp_le1 (mul_nonneg hN_pos.le hP0_pos.le)
      linarith
    have hM0_tight : (N : ℝ) * P0 ≤ (3 / 2 : ℝ) * (M0 : ℝ) := by linarith [hM0_gt]
    have hmul_M0 : (1 - q ^ (-p)) * ((N : ℝ) * P0) ≤ (1 - q ^ (-p)) * ((3 / 2 : ℝ) * (M0 : ℝ)) :=
      mul_le_mul_of_nonneg_left hM0_tight h1mqp_pos.le
    have hM0_nn : 0 ≤ (1 - q ^ (-p)) * (M0 : ℝ) :=
      mul_nonneg h1mqp_pos.le (Nat.cast_nonneg M0)
    linarith
  have hEabs_nn : 0 ≤ finExpect (fun _ ↦ paretoW q p L) (fun ω ↦ |Ktot ω - (M0 : ℝ)|) :=
    finExpect_nonneg (fun _ ↦ hwP) fun _ ↦ abs_nonneg _
  have hqerr_nn : 0 ≤ 2 * K ^ 2 * (2 * (1 - q ^ (-p))) ^ (1 / p) := by positivity
  calc |finExpect (fun _ ↦ paretoW q p L) (fun ω : Fin (m * N) → Fin (L + 1) ↦
          μ (finVec fun t ↦ goodVal q H L (sh (blkIdx t)) (ω t))) - fInt M0|
      ≤ K * (finExpect (fun _ ↦ paretoW q p L)
          (fun ω ↦ |Ktot ω - (M0 : ℝ)|) * E_Yp) ^ (1 / p) := hstep1
    _ ≤ K * ((2 * (1 - q ^ (-p)) * (M0 : ℝ)) * E_Yp) ^ (1 / p) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hEabs_nn hE_pos.le)
          (mul_le_mul_of_nonneg_right hEabs hE_pos.le) (by positivity)) hK.le
    _ = 2 * K ^ 2 * (2 * (1 - q ^ (-p))) ^ (1 / p) *
          ((1 / 2 : ℝ) * K⁻¹ * ((M0 : ℝ) * E_Yp) ^ (1 / p)) := by
        rw [mul_assoc (2 * (1 - q ^ (-p))), Real.mul_rpow (by positivity) (by positivity)]
        field_simp [hK.ne']
    _ ≤ (η / 4) * fInt M0 :=
        mul_le_mul hq_err hfInt_low (by positivity) (hqerr_nn.trans hq_err)

/-- Boundary expectation bound `E[μ(badVec)] ≤ (η / (40 * T)) * fInt M0`. -/
private lemma pareto_bad_expect_le {m S H N M0 : ℕ} {q p K η T : ℝ}
    (hq : 1 < q) (hp : 1 < p) (hK : 0 < K) (hH : 1 ≤ H) (hN : 1 ≤ N)
    (μ : LpSpreadingNorm p K)
    (sh : Fin m → Option ℕ) (hsh : ∀ j s, sh j = some s → s ≤ S)
    (hcoef_up :
      ∑ j : Fin m, (match sh j with | none => (0 : ℝ) | some s => (q ^ s)⁻¹) ^ p ≤ 1)
    (hM0_ge : (N : ℝ) * (1 - q ^ (-(p * (H : ℝ)))) / 2 ≤ (M0 : ℝ))
    (hH_bd : 2 * K ^ 2 * (2 * (S : ℝ) / (H : ℝ)) ^ (1 / p) ≤ η / (40 * T))
    (hfInt_low : (1 / 2 : ℝ) * K⁻¹ *
      ((M0 : ℝ) * ((H : ℝ) * (1 - q ^ (-p)) / (1 - q ^ (-(p * (H : ℝ)))))) ^ (1 / p) ≤
      finExpect (M := M0) (fun _ ↦ intW q p H)
        (fun η' ↦ μ (finVec fun u ↦ intVal q H (η' u)))) :
    let L := S + H
    let fInt : ℕ → ℝ := fun k ↦
      finExpect (M := k) (fun _ ↦ intW q p H) (fun η' ↦ μ (finVec fun u ↦ intVal q H (η' u)))
    finExpect (fun _ ↦ paretoW q p L) (fun ω : Fin (m * N) → Fin (L + 1) ↦
        μ (finVec fun t ↦ badVal q H L (sh (blkIdx t)) (ω t))) ≤
      (η / (40 * T)) * fInt M0 := by
  intro L fInt
  obtain ⟨hq_pos, hp_pos, hH_pos, hN_pos, hP0_pos, h1mqp_pos⟩ := pareto_params_pos hq hp hH hN
  let P0 : ℝ := 1 - q ^ (-(p * (H : ℝ)))
  let E_Yp : ℝ := (H : ℝ) * (1 - q ^ (-p)) / P0
  have hwP := paretoW_nonneg hq hp_pos L
  have hsumP := sum_paretoW (p := p) hq L
  have h1 : finExpect (fun _ ↦ paretoW q p L) (fun ω : Fin (m * N) → Fin (L + 1) ↦
        μ (finVec fun t ↦ badVal q H L (sh (blkIdx t)) (ω t))) ≤
      K * (finExpect (fun _ ↦ paretoW q p L) (fun ω : Fin (m * N) → Fin (L + 1) ↦
        ∑ t : Fin (m * N), (badVal q H L (sh (blkIdx t)) (ω t)) ^ p)) ^ (1 / p) := by
    have hle : finExpect (fun _ ↦ paretoW q p L) (fun ω : Fin (m * N) → Fin (L + 1) ↦
          μ (finVec fun t ↦ badVal q H L (sh (blkIdx t)) (ω t))) ≤
        finExpect (fun _ ↦ paretoW q p L) (fun ω : Fin (m * N) → Fin (L + 1) ↦
          K * (∑ t : Fin (m * N), (badVal q H L (sh (blkIdx t)) (ω t)) ^ p) ^ (1 / p)) := by
      refine finExpect_le_finExpect (fun _ ↦ hwP) fun ω ↦ (μ.upper _).trans_eq ?_
      rw [lpNorm_finVec hp_pos]
      refine congrArg (K * ·) (congrArg (· ^ (1 / p)) ?_)
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [abs_of_nonneg (badVal_nonneg hq_pos H L _ _)]
    refine hle.trans ?_
    rw [finExpect_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    exact finExpect_rpow_inv_le (fun _ ↦ hwP) (fun _ ↦ hsumP) hp.le
      fun ω ↦ Finset.sum_nonneg fun t _ ↦
        Real.rpow_nonneg (badVal_nonneg hq_pos H L _ _) p
  let coef : Fin m → ℝ := fun j ↦ match sh j with | none => 0 | some s => (q ^ s)⁻¹
  have hsum_bad : finExpect (fun _ ↦ paretoW q p L) (fun ω : Fin (m * N) → Fin (L + 1) ↦
      ∑ t : Fin (m * N), (badVal q H L (sh (blkIdx t)) (ω t)) ^ p) ≤
      (N : ℝ) * ((S : ℝ) * (1 - q ^ (-p))) := by
    rw [finExpect_sum]
    have hterm : ∀ t : Fin (m * N),
        finExpect (M := m * N) (fun _ ↦ paretoW q p L)
          (fun ω ↦ (badVal q H L (sh (blkIdx t)) (ω t)) ^ p) =
          (coef (blkIdx t)) ^ p * ((S : ℝ) * (1 - q ^ (-p))) := fun t ↦ by
      rw [finExpect_coord (fun _ ↦ hsumP) t (fun x ↦ (badVal q H L (sh (blkIdx t)) x) ^ p)]
      have hopt : ∀ (o : Option ℕ), (∀ s, o = some s → s ≤ S) →
          ∑ x : Fin (L + 1), paretoW q p L x * (badVal q H L o x) ^ p =
            (match o with | none => (0 : ℝ) | some s => (q ^ s)⁻¹) ^ p *
              ((S : ℝ) * (1 - q ^ (-p))) := by
        intro o ho
        rw [sum_paretoW_mul_badVal_rpow (H := H) hq hp_pos o ho]
        cases o with
        | none => simp [Real.zero_rpow hp_pos.ne']
        | some s => rfl
      exact hopt (sh (blkIdx t)) (hsh (blkIdx t))
    simp_rw [hterm, ← Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin m)))
          (g := blkIdx) (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ j : Fin m,
        ∑ t ∈ Finset.univ.filter (fun t : Fin (m * N) ↦ blkIdx t = j),
          (coef (blkIdx t)) ^ p = (N : ℝ) * (coef j) ^ p := fun j ↦ by
      have hcongr : ∑ t ∈ Finset.univ.filter (fun t : Fin (m * N) ↦ blkIdx t = j),
          (coef (blkIdx t)) ^ p =
          ∑ _t ∈ Finset.univ.filter (fun t : Fin (m * N) ↦ blkIdx t = j), (coef j) ^ p :=
        Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.1 ht).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_blk_fiber hN j]
    simp_rw [hfib, ← Finset.mul_sum]
    have hnn : 0 ≤ (S : ℝ) * (1 - q ^ (-p)) := by positivity
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef_up hN_pos.le) hnn).trans_eq
      (by ring)
  have hcomp : (N : ℝ) * ((S : ℝ) * (1 - q ^ (-p))) ≤
      (2 * (S : ℝ) / (H : ℝ)) * ((M0 : ℝ) * E_Yp) := by
    have hME : (N : ℝ) * (H : ℝ) * (1 - q ^ (-p)) / 2 ≤ (M0 : ℝ) * E_Yp := by
      dsimp [E_Yp]
      have hP0_ne : P0 ≠ 0 := hP0_pos.ne'
      have : (N : ℝ) * P0 / 2 * ((H : ℝ) * (1 - q ^ (-p)) / P0) =
          (N : ℝ) * (H : ℝ) * (1 - q ^ (-p)) / 2 := by field_simp [hP0_ne]
      rw [← this]
      exact mul_le_mul_of_nonneg_right hM0_ge (by positivity)
    have hmul : (2 * (S : ℝ) / (H : ℝ)) * ((N : ℝ) * (H : ℝ) * (1 - q ^ (-p)) / 2) =
        (N : ℝ) * ((S : ℝ) * (1 - q ^ (-p))) := by field_simp [hH_pos.ne']
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left hME (by positivity)
  have hS_nn : 0 ≤ 2 * K ^ 2 * (2 * (S : ℝ) / (H : ℝ)) ^ (1 / p) := by positivity
  calc finExpect (fun _ ↦ paretoW q p L) (fun ω : Fin (m * N) → Fin (L + 1) ↦
          μ (finVec fun t ↦ badVal q H L (sh (blkIdx t)) (ω t)))
      ≤ K * ((2 * (S : ℝ) / (H : ℝ)) * ((M0 : ℝ) * E_Yp)) ^ (1 / p) :=
        h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (finExpect_nonneg (fun _ ↦ hwP) fun ω ↦
            Finset.sum_nonneg fun t _ ↦ Real.rpow_nonneg (badVal_nonneg hq_pos H L _ _) p)
            (hsum_bad.trans hcomp) (by positivity)) hK.le)
    _ = 2 * K ^ 2 * (2 * (S : ℝ) / (H : ℝ)) ^ (1 / p) *
          ((1 / 2 : ℝ) * K⁻¹ * ((M0 : ℝ) * E_Yp) ^ (1 / p)) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        field_simp [hK.ne']
    _ ≤ (η / (40 * T)) * fInt M0 :=
        mul_le_mul hH_bd hfInt_low (by positivity) (hS_nn.trans hH_bd)

/-- Variance concentration bound `Var(μ(goodVec)) ≤ ((η / 4) * fInt M0) ^ 2 / (4 * T)`. -/
private lemma pareto_good_var_le {m S H N M0 : ℕ} {q p K η T : ℝ}
    (hq : 1 < q) (hp : 1 < p) (hK : 0 < K) (hH : 1 ≤ H) (hN : 1 ≤ N)
    (hη : 0 < η) (hT : 0 < T) (μ : LpSpreadingNorm p K)
    (sh : Fin m → Option ℕ)
    (hM0_ge : (N : ℝ) * (1 - q ^ (-(p * (H : ℝ)))) / 2 ≤ (M0 : ℝ))
    (hN_var : 4 * T * (4 / η) ^ 2 * 4 * K ^ 4 * (q ^ (S + H)) ^ 2 *
        (if p < 2 then (m : ℝ) else 1) <
      (N : ℝ) ^ (if p < 2 then 2 / p - 1 else 2 / p) *
        ((1 - q ^ (-(p * (H : ℝ)))) / 2 *
          ((H : ℝ) * (1 - q ^ (-p)) / (1 - q ^ (-(p * (H : ℝ)))))) ^ (2 / p))
    (hfInt_low : (1 / 2 : ℝ) * K⁻¹ *
      ((M0 : ℝ) * ((H : ℝ) * (1 - q ^ (-p)) / (1 - q ^ (-(p * (H : ℝ)))))) ^ (1 / p) ≤
      finExpect (M := M0) (fun _ ↦ intW q p H)
        (fun η' ↦ μ (finVec fun u ↦ intVal q H (η' u)))) :
    let L := S + H
    let fInt : ℕ → ℝ := fun k ↦
      finExpect (M := k) (fun _ ↦ intW q p H) (fun η' ↦ μ (finVec fun u ↦ intVal q H (η' u)))
    finVar (fun _ ↦ paretoW q p L) (fun ω : Fin (m * N) → Fin (L + 1) ↦
        μ (finVec fun t ↦ goodVal q H L (sh (blkIdx t)) (ω t))) ≤
      ((η / 4) * fInt M0) ^ 2 / (4 * T) := by
  intro L fInt
  obtain ⟨hq_pos, hp_pos, hH_pos, hN_pos, hP0_pos, h1mqp_pos⟩ := pareto_params_pos hq hp hH hN
  let P0 : ℝ := 1 - q ^ (-(p * (H : ℝ)))
  let E_Yp : ℝ := (H : ℝ) * (1 - q ^ (-p)) / P0
  have hE_pos : 0 < E_Yp := div_pos (mul_pos hH_pos h1mqp_pos) hP0_pos
  have hwP := paretoW_nonneg hq hp_pos L
  have hsumP := sum_paretoW (p := p) hq L
  have hv := finVar_mu_finVec_le (M := m * N) (fun _ ↦ hwP) (fun _ ↦ hsumP) hp μ
    (fun (t : Fin (m * N)) x ↦ goodVal q H L (sh (blkIdx t)) x)
    fun (t : Fin (m * N)) x ↦ by
      rw [abs_of_nonneg (goodVal_nonneg hq_pos.le H L _ x)]
      exact goodVal_le hq.le H L _ x
  refine hv.trans ?_
  have hlow_sq : (1 / 4 : ℝ) * K ^ (-2 : ℤ) * ((M0 : ℝ) * E_Yp) ^ (2 / p) ≤ (fInt M0) ^ 2 := by
    have hsq : ((1 / 2 : ℝ) * K⁻¹ * ((M0 : ℝ) * E_Yp) ^ (1 / p)) ^ 2 ≤ (fInt M0) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hfInt_low 2
    refine le_trans ?_ hsq
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (((M0 : ℝ) * E_Yp) ^ (1 / p)) 2,
      ← Real.rpow_mul (by positivity)]
    have hpow2 : (K⁻¹) ^ 2 = K ^ (-2 : ℤ) := by rw [zpow_neg, zpow_two, inv_pow, sq]
    rw [hpow2]
    norm_num; ring_nf; rfl
  have hME_pow : (N : ℝ) ^ (2 / p) * (P0 / 2 * E_Yp) ^ (2 / p) ≤ ((M0 : ℝ) * E_Yp) ^ (2 / p) := by
    rw [← Real.mul_rpow hN_pos.le (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have : (N : ℝ) * (P0 / 2 * E_Yp) = ((N : ℝ) * P0 / 2) * E_Yp := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hM0_ge hE_pos.le
  let C_var : ℝ := 4 * T * (4 / η) ^ 2 * 4 * K ^ 4 * (q ^ L) ^ 2 * (if p < 2 then (m : ℝ) else 1)
  let α_exp : ℝ := if p < 2 then 2 / p - 1 else 2 / p
  have hkey : (if p < 2 then ((m * N : ℕ) : ℝ) else 1) * K ^ 2 * (q ^ L) ^ 2 ≤
      ((η / 4) ^ 2 * ((1 / 4 : ℝ) * K ^ (-2 : ℤ) * ((M0 : ℝ) * E_Yp) ^ (2 / p))) / (4 * T) := by
    rw [le_div_iff₀ (by positivity)]
    have hbound1 : (if p < 2 then ((m * N : ℕ) : ℝ) else 1) * K ^ 2 * (q ^ L) ^ 2 *
          (4 * T) * (4 / η) ^ 2 * 4 * K ^ 2 ≤ ((M0 : ℝ) * E_Yp) ^ (2 / p) := by
      have hmul : C_var * (N : ℝ) ^ (if p < 2 then (1 : ℝ) else 0) ≤
          (N : ℝ) ^ (2 / p) * (P0 / 2 * E_Yp) ^ (2 / p) := by
        have hex : (N : ℝ) ^ (if p < 2 then (1 : ℝ) else 0) * (N : ℝ) ^ α_exp =
            (N : ℝ) ^ (2 / p) := by
          rw [← Real.rpow_add hN_pos]
          congr 1; dsimp [α_exp]; split_ifs <;> ring
        calc C_var * (N : ℝ) ^ (if p < 2 then (1 : ℝ) else 0)
            ≤ ((N : ℝ) ^ α_exp * (P0 / 2 * E_Yp) ^ (2 / p)) *
                (N : ℝ) ^ (if p < 2 then (1 : ℝ) else 0) :=
              mul_le_mul_of_nonneg_right hN_var.le (Real.rpow_nonneg hN_pos.le _)
          _ = (N : ℝ) ^ (if p < 2 then (1 : ℝ) else 0) * (N : ℝ) ^ α_exp *
                (P0 / 2 * E_Yp) ^ (2 / p) := by ring
          _ = (N : ℝ) ^ (2 / p) * (P0 / 2 * E_Yp) ^ (2 / p) := by rw [hex]
      have heq_lhs : (if p < 2 then ((m * N : ℕ) : ℝ) else 1) * K ^ 2 * (q ^ L) ^ 2 *
            (4 * T) * (4 / η) ^ 2 * 4 * K ^ 2 =
          C_var * (N : ℝ) ^ (if p < 2 then (1 : ℝ) else 0) := by
        dsimp [C_var]
        split_ifs with hp2
        · rw [Real.rpow_one]; push_cast; ring
        · rw [Real.rpow_zero]; ring
      rw [heq_lhs]
      exact hmul.trans hME_pow
    have hfactor : ((η / 4) ^ 2 * ((1 / 4 : ℝ) * K ^ (-2 : ℤ) * ((M0 : ℝ) * E_Yp) ^ (2 / p))) =
        ((M0 : ℝ) * E_Yp) ^ (2 / p) / ((4 / η) ^ 2 * 4 * K ^ 2) := by
      rw [zpow_neg, zpow_two]
      field_simp [hη.ne', hK.ne']
    rw [hfactor, le_div_iff₀ (by positivity)]
    linarith
  exact hkey.trans (div_le_div_of_nonneg_right
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hlow_sq (sq_nonneg _)) (by positivity))

/-- Deterministic normalization and net-to-sphere transfer for disjointly supported raw blocks. -/
private lemma extract_ordered_blocks_of_raw_approx
    {p K ε η scale : ℝ} {m N Q : ℕ}
    (hp : 1 < p) (hm : 1 ≤ m) (hN : 1 ≤ N) (hε : 0 < ε)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 8) (hη_eps : η ≤ ε / (16 * (1 + ε)))
    (hscale_pos : 0 < scale) (μ : LpSpreadingNorm p K)
    (val : Fin (m * N) → ℝ)
    (netVec coef : (Fin m → Fin Q) → Fin m → ℝ)
    (hnet_approx : ∀ x : Fin m → ℝ, (∀ j, 0 ≤ x j) → ∑ j : Fin m, (x j) ^ p = 1 →
      ∃ g : Fin m → Fin Q, ∀ j : Fin m, |netVec g j - x j| ≤ η / (2 * (m : ℝ)))
    (hcoef_nn : ∀ g j, 0 ≤ coef g j)
    (hcoef_approx : ∀ g j, |netVec g j - coef g j| ≤ η / (2 * (m : ℝ)))
    (hraw_bounds : ∀ j : Fin m,
      (1 - η) * scale ≤ μ (finVec fun t : Fin (m * N) ↦ if blkIdx t = j then val t else 0) ∧
        μ (finVec fun t : Fin (m * N) ↦ if blkIdx t = j then val t else 0) ≤
          (1 + η) * scale)
    (hnet_bounds : ∀ g : Fin m → Fin Q,
      (1 - η) * scale ≤
          μ (∑ j : Fin m, coef g j •
            finVec fun t : Fin (m * N) ↦ if blkIdx t = j then val t else 0) ∧
        μ (∑ j : Fin m, coef g j •
          finVec fun t : Fin (m * N) ↦ if blkIdx t = j then val t else 0) ≤
          (1 + η) * scale) :
    ∃ w : Fin m → ℕ →₀ ℝ,
      (∀ j, (w j).support.Nonempty) ∧
      (∀ ⦃j₁ j₂ : Fin m⦄, j₁ < j₂ → ∀ u ∈ (w j₁).support, ∀ v ∈ (w j₂).support, u < v) ∧
      (∀ j, μ (w j) = 1) ∧
      ∀ b : Fin m → ℝ,
        (1 + ε)⁻¹ * (∑ j : Fin m, |b j| ^ p) ^ (1 / p) ≤ μ (∑ j : Fin m, b j • w j) ∧
          μ (∑ j : Fin m, b j • w j) ≤ (1 + ε) * (∑ j : Fin m, |b j| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have h1mη_pos : 0 < 1 - η := by linarith
  have h1pη_pos : 0 < 1 + η := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  let rawBlock : Fin m → ℕ →₀ ℝ := fun j ↦
    finVec fun t : Fin (m * N) ↦ if blkIdx t = j then val t else 0
  have hraw_pos : ∀ j : Fin m, 0 < μ (rawBlock j) := fun j ↦
    lt_of_lt_of_le (by nlinarith) (hraw_bounds j).1
  let u : Fin m → ℕ →₀ ℝ := fun j ↦ (μ (rawBlock j))⁻¹ • rawBlock j
  have hu_norm : ∀ j : Fin m, μ (u j) = 1 := fun j ↦ by
    dsimp [u]
    rw [μ.map_smul, abs_of_pos (inv_pos.2 (hraw_pos j)), inv_mul_cancel₀ (hraw_pos j).ne']
  have hu_supp_sub : ∀ j : Fin m, ∀ k ∈ (u j).support, j.val * N ≤ k ∧ k < (j.val + 1) * N := by
    intro j k hk
    rw [Finsupp.mem_support_iff] at hk
    dsimp [u, rawBlock] at hk
    rw [smul_apply, finVec_apply] at hk
    have hk_lt : k < m * N := by by_contra h; exact hk (by simp [h])
    simp only [hk_lt, ↓reduceDIte] at hk
    have hblk : blkIdx ⟨k, hk_lt⟩ = j := by by_contra h; exact hk (by simp [h])
    have hdiv : k / N = j.val := congrArg Fin.val hblk
    have hmod : k % N < N := Nat.mod_lt k hN
    have heq : N * (k / N) + k % N = k := Nat.div_add_mod k N
    rw [hdiv, mul_comm] at heq
    have hadd : (j.val + 1) * N = j.val * N + N := by ring
    omega
  have hu_ne : ∀ j : Fin m, (u j).support.Nonempty := fun j ↦ by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
    have h1 := hu_norm j
    rw [hempty, μ.map_zero] at h1
    norm_num at h1
  have hu_ord : ∀ ⦃j₁ j₂ : Fin m⦄, j₁ < j₂ →
      ∀ a ∈ (u j₁).support, ∀ b ∈ (u j₂).support, a < b := by
    intro j₁ j₂ hj a ha b hb
    have ha_bd := hu_supp_sub j₁ a ha
    have hb_bd := hu_supp_sub j₂ b hb
    have hmul : (j₁.val + 1) * N ≤ j₂.val * N := Nat.mul_le_mul_right N hj
    omega
  refine ⟨u, hu_ne, hu_ord, hu_norm, ?_⟩
  have hdisj : ∀ k : ℕ, ∀ (a₁ a₂ : Fin m → ℝ),
      (∀ j, |a₁ j| ≤ |a₂ j|) →
      |(∑ j : Fin m, a₁ j • rawBlock j) k| ≤ |(∑ j : Fin m, a₂ j • rawBlock j) k| := by
    intro k a₁ a₂ ha
    by_cases hk : k < m * N
    · simp only [sum_apply, smul_apply, smul_eq_mul, rawBlock, finVec_apply,
        hk, ↓reduceDIte]
      rw [Finset.sum_eq_single (blkIdx ⟨k, hk⟩) (fun j _ hj ↦ by simp [Ne.symm hj])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (blkIdx ⟨k, hk⟩) (fun j _ hj ↦ by simp [Ne.symm hj])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, abs_mul]
      exact mul_le_mul_of_nonneg_right (ha (blkIdx ⟨k, hk⟩)) (abs_nonneg _)
    · simp [rawBlock, finVec_apply, hk]
  have hunit : ∀ b : Fin m → ℝ, (∀ j, 0 ≤ b j) → ∑ j : Fin m, (b j) ^ p = 1 →
      (1 + ε)⁻¹ ≤ μ (∑ j : Fin m, b j • u j) ∧
        μ (∑ j : Fin m, b j • u j) ≤ 1 + ε := by
    intro b hb0 hbsum
    obtain ⟨g, hg⟩ := hnet_approx b hb0 hbsum
    have hnet_diff :
        |μ (∑ j : Fin m, b j • u j) - μ (∑ j : Fin m, coef g j • u j)| ≤ η := by
      have hsub : (∑ j : Fin m, b j • u j) - (∑ j : Fin m, coef g j • u j) =
          ∑ j : Fin m, (b j - coef g j) • u j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
      have htri_sum : ∀ (s : Finset (Fin m)) (c : Fin m → ℝ),
          μ (∑ j ∈ s, c j • u j) ≤ ∑ j ∈ s, |c j| := by
        intro s c
        induction s using Finset.induction_on with
        | empty => simp [μ.map_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          refine (μ.triangle _ _).trans (add_le_add ?_ ih)
          rw [μ.map_smul, hu_norm a, mul_one]
      refine (μ.abs_sub_le _ _).trans ?_
      rw [hsub]
      refine (htri_sum Finset.univ _).trans ?_
      have hterm : ∀ j : Fin m, |b j - coef g j| ≤ η / (m : ℝ) := fun j ↦ by
        have h1 : |b j - netVec g j| ≤ η / (2 * (m : ℝ)) := by rw [abs_sub_comm]; exact hg j
        have h2 : |netVec g j - coef g j| ≤ η / (2 * (m : ℝ)) := hcoef_approx g j
        have hsplit : b j - coef g j = (b j - netVec g j) + (netVec g j - coef g j) := by ring
        calc |b j - coef g j|
            ≤ |b j - netVec g j| + |netVec g j - coef g j| := by rw [hsplit]; exact abs_add_le _ _
          _ ≤ η / (2 * (m : ℝ)) + η / (2 * (m : ℝ)) := add_le_add h1 h2
          _ = η / (m : ℝ) := by ring
      calc ∑ j : Fin m, |b j - coef g j|
          ≤ ∑ _j : Fin m, η / (m : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = η := by simp [mul_div_cancel₀ _ hm_pos.ne']
    have hcomp_u : (1 - η) / (1 + η) ≤ μ (∑ j : Fin m, coef g j • u j) ∧
        μ (∑ j : Fin m, coef g j • u j) ≤ (1 + η) / (1 - η) := by
      have hu_rew : ∑ j : Fin m, coef g j • u j =
          ∑ j : Fin m, (coef g j * (μ (rawBlock j))⁻¹) • rawBlock j :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp [u]; rw [smul_smul]
      have hmono_low :
          ((1 + η) * scale)⁻¹ * μ (∑ j : Fin m, coef g j • rawBlock j) ≤
            μ (∑ j : Fin m, coef g j • u j) := by
        rw [← abs_of_pos (inv_pos.2 (mul_pos h1pη_pos hscale_pos)), ← μ.map_smul,
          Finset.smul_sum, hu_rew]
        refine μ.mono_abs fun k ↦ ?_
        have hsm : ∑ j : Fin m, ((1 + η) * scale)⁻¹ • (coef g j • rawBlock j) =
            ∑ j : Fin m, (((1 + η) * scale)⁻¹ * coef g j) • rawBlock j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
        rw [hsm]
        refine hdisj k _ _ fun j ↦ ?_
        have hc_nn := hcoef_nn g j
        have hraw_p := hraw_pos j
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), mul_comm _ (coef g j)]
        exact mul_le_mul_of_nonneg_left
          ((inv_le_inv₀ (by positivity) hraw_p).2 (hraw_bounds j).2) hc_nn
      have hmono_up : μ (∑ j : Fin m, coef g j • u j) ≤
          ((1 - η) * scale)⁻¹ * μ (∑ j : Fin m, coef g j • rawBlock j) := by
        rw [← abs_of_pos (inv_pos.2 (mul_pos h1mη_pos hscale_pos)), ← μ.map_smul,
          Finset.smul_sum, hu_rew]
        refine μ.mono_abs fun k ↦ ?_
        have hsm : ∑ j : Fin m, ((1 - η) * scale)⁻¹ • (coef g j • rawBlock j) =
            ∑ j : Fin m, (((1 - η) * scale)⁻¹ * coef g j) • rawBlock j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
        rw [hsm]
        refine hdisj k _ _ fun j ↦ ?_
        have hc_nn := hcoef_nn g j
        have hraw_p := hraw_pos j
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), mul_comm _ (coef g j)]
        exact mul_le_mul_of_nonneg_left
          ((inv_le_inv₀ hraw_p (by positivity)).2 (hraw_bounds j).1) hc_nn
      have ⟨hgl, hgu⟩ := hnet_bounds g
      refine ⟨?_, ?_⟩
      · calc (1 - η) / (1 + η)
            = ((1 + η) * scale)⁻¹ * ((1 - η) * scale) := by
              field_simp [hscale_pos.ne', h1pη_pos.ne']
          _ ≤ ((1 + η) * scale)⁻¹ * μ (∑ j : Fin m, coef g j • rawBlock j) :=
              mul_le_mul_of_nonneg_left hgl (by positivity)
          _ ≤ μ (∑ j : Fin m, coef g j • u j) := hmono_low
      · calc μ (∑ j : Fin m, coef g j • u j)
            ≤ ((1 - η) * scale)⁻¹ * μ (∑ j : Fin m, coef g j • rawBlock j) := hmono_up
          _ ≤ ((1 - η) * scale)⁻¹ * ((1 + η) * scale) :=
              mul_le_mul_of_nonneg_left hgu (by positivity)
          _ = (1 + η) / (1 - η) := by
              field_simp [hscale_pos.ne', h1mη_pos.ne']
    have ⟨hdl, hdu⟩ := abs_le.1 hnet_diff
    have hlow_alg : (1 + ε)⁻¹ ≤ (1 - η) / (1 + η) - η := by
      have h1 : 1 - 2 * η ≤ (1 - η) / (1 + η) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg η]
      have h2 : (1 + ε)⁻¹ ≤ 1 - 3 * η := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        have h3 : 16 * (1 + ε) * η ≤ ε := by
          have := (le_div_iff₀ (by positivity : 0 < 16 * (1 + ε))).1 hη_eps; linarith
        nlinarith
      linarith
    have hup_alg : (1 + η) / (1 - η) + η ≤ 1 + ε := by
      have h1 : (1 + η) / (1 - η) ≤ 1 + 3 * η := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg η]
      have h2 : 4 * η ≤ ε := by
        have h3 : 16 * (1 + ε) * η ≤ ε := by
          have := (le_div_iff₀ (by positivity : 0 < 16 * (1 + ε))).1 hη_eps; linarith
        nlinarith
      linarith
    exact ⟨by linarith [hcomp_u.1], by linarith [hcomp_u.2]⟩
  intro b
  have hsign : μ (∑ j : Fin m, b j • u j) = μ (∑ j : Fin m, |b j| • u j) := by
    have hpt : ∀ k : ℕ, |(∑ j : Fin m, b j • u j) k| = |(∑ j : Fin m, |b j| • u j) k| := fun k ↦ by
      by_cases hk : k < m * N
      · simp only [sum_apply, smul_apply, smul_eq_mul,
          u, rawBlock, finVec_apply, hk, ↓reduceDIte]
        rw [Finset.sum_eq_single (blkIdx ⟨k, hk⟩) (fun j _ hj ↦ by simp [Ne.symm hj])
            (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single (blkIdx ⟨k, hk⟩) (fun j _ hj ↦ by simp [Ne.symm hj])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [abs_mul]
      · simp [u, rawBlock, finVec_apply, hk]
    exact le_antisymm (μ.mono_abs fun k ↦ (hpt k).le) (μ.mono_abs fun k ↦ (hpt k).symm.le)
  rw [hsign]
  set r : ℝ := (∑ j : Fin m, |b j| ^ p) ^ (1 / p)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
  by_cases hr0 : r = 0
  · have hb0 : ∀ j : Fin m, |b j| = 0 := fun j ↦ by
      have hsum0 : ∑ i : Fin m, |b i| ^ p = 0 := by
        by_contra hne
        have hpos : 0 < ∑ i : Fin m, |b i| ^ p :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
            (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos _).ne' hr0
      have hle : |b j| ^ p ≤ 0 := by
        rw [← hsum0]
        exact Finset.single_le_sum (f := fun i ↦ |b i| ^ p)
          (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ j)
      by_contra hbj
      have hpos : 0 < |b j| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hbj)
      linarith [Real.rpow_pos_of_pos hpos p]
    simp [hb0, hr0, μ.map_zero]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    let c : Fin m → ℝ := fun j ↦ |b j| / r
    have hc_sum : ∑ j : Fin m, (c j) ^ p = 1 := by
      have hrp : r ^ p = ∑ j : Fin m, |b j| ^ p := by
        dsimp [r]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
          one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have hsum_pos : 0 < ∑ j : Fin m, |b j| ^ p := by
        rw [← hrp]; exact Real.rpow_pos_of_pos hr_pos p
      have hterm : ∀ j, (c j) ^ p = |b j| ^ p / ∑ i : Fin m, |b i| ^ p := fun j ↦ by
        dsimp [c]; rw [Real.div_rpow (abs_nonneg _) hr_pos.le, hrp]
      simp_rw [hterm, ← Finset.sum_div]
      exact div_self hsum_pos.ne'
    have ⟨hul, huu⟩ := hunit c (fun j ↦ div_nonneg (abs_nonneg _) hr_pos.le) hc_sum
    have hscale : ∑ j : Fin m, |b j| • u j = r • ∑ j : Fin m, c j • u j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      symm
      dsimp only [c]
      rw [smul_smul, mul_div_cancel₀ _ hr_pos.ne']
    rw [hscale, μ.map_smul, abs_of_pos hr_pos]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hul hr_pos.le],
      by nlinarith [mul_le_mul_of_nonneg_left huu hr_pos.le]⟩

/-- Finite union bound combining Markov's inequality on `badNorm` and Chebyshev's inequality
on `goodNorm` over a finite index type `Idx`. -/
private lemma exists_good_omega_of_bounds
    {Idx : Type*} [Fintype Idx] {M L : ℕ} {w : Fin (L + 1) → ℝ} {δ : ℝ}
    (hw : ∀ r, 0 ≤ w r) (hsum : ∑ r, w r = 1) (hδ : 0 < δ)
    (hT : (0 : ℝ) < (Fintype.card Idx : ℝ))
    (goodNorm badNorm : Idx → (Fin M → Fin (L + 1)) → ℝ)
    (hbad_nn : ∀ idx ω, 0 ≤ badNorm idx ω)
    (hbad_exp : ∀ idx, finExpect (fun _ ↦ w) (badNorm idx) ≤ δ / (10 * (Fintype.card Idx : ℝ)))
    (hgood_var : ∀ idx,
      finVar (fun _ ↦ w) (goodNorm idx) ≤ δ ^ 2 / (4 * (Fintype.card Idx : ℝ))) :
    ∃ ω : Fin M → Fin (L + 1), ∀ idx : Idx,
      badNorm idx ω < δ ∧ |goodNorm idx ω - finExpect (fun _ ↦ w) (goodNorm idx)| < δ := by
  let T : ℕ := Fintype.card Idx
  have hT_pos : (0 : ℝ) < (T : ℝ) := hT
  let badEvent : Idx → (Fin M → Fin (L + 1)) → Prop := fun idx ω ↦
    δ ≤ badNorm idx ω ∨ δ ≤ |goodNorm idx ω - finExpect (fun _ ↦ w) (goodNorm idx)|
  have hprob_each : ∀ idx : Idx,
      finExpect (fun _ ↦ w) (fun ω ↦ if badEvent idx ω then (1 : ℝ) else 0) ≤
        1 / (10 * (T : ℝ)) + 1 / (4 * (T : ℝ)) := by
    intro idx
    have hpt : ∀ ω, (if badEvent idx ω then (1 : ℝ) else 0) ≤
        (if δ ≤ badNorm idx ω then (1 : ℝ) else 0) +
          (if δ ≤ |goodNorm idx ω - finExpect (fun _ ↦ w) (goodNorm idx)| then (1 : ℝ) else 0) :=
      fun ω ↦ by
        dsimp [badEvent]
        by_cases h1 : δ ≤ badNorm idx ω <;>
          by_cases h2 : δ ≤ |goodNorm idx ω - finExpect (fun _ ↦ w) (goodNorm idx)| <;>
          simp [h1, h2]
    refine (finExpect_le_finExpect (fun _ ↦ hw) hpt).trans ?_
    rw [finExpect_add]
    have hmarkov :
        finExpect (fun _ ↦ w) (fun ω ↦ if δ ≤ badNorm idx ω then (1 : ℝ) else 0) ≤
          1 / (10 * (T : ℝ)) := by
      refine (finProb_ge_le_div (fun _ ↦ hw) hδ (hbad_nn idx)).trans ?_
      rw [div_le_iff₀ hδ]
      calc finExpect (fun _ ↦ w) (badNorm idx)
          ≤ δ / (10 * (T : ℝ)) := hbad_exp idx
        _ = 1 / (10 * (T : ℝ)) * δ := by ring
    have hcheb :
        finExpect (fun _ ↦ w)
          (fun ω ↦ if δ ≤ |goodNorm idx ω - finExpect (fun _ ↦ w) (goodNorm idx)|
            then (1 : ℝ) else 0) ≤ 1 / (4 * (T : ℝ)) := by
      refine (finProb_abs_sub_ge_le (fun _ ↦ hw) hδ (goodNorm idx)).trans ?_
      rw [div_le_iff₀ (sq_pos_of_pos hδ)]
      calc finVar (fun _ ↦ w) (goodNorm idx)
          ≤ δ ^ 2 / (4 * (T : ℝ)) := hgood_var idx
        _ = 1 / (4 * (T : ℝ)) * δ ^ 2 := by ring
    exact add_le_add hmarkov hcheb
  have hex : ∃ ω : Fin M → Fin (L + 1), ∀ idx : Idx, ¬ badEvent idx ω := by
    by_contra hno
    push Not at hno
    have hge1 : (1 : ℝ) ≤
        finExpect (fun _ ↦ w) (fun ω ↦ ∑ idx : Idx, if badEvent idx ω then (1 : ℝ) else 0) := by
      calc (1 : ℝ) = finExpect (fun _ ↦ w) (fun _ ↦ (1 : ℝ)) :=
            (finExpect_const (fun _ ↦ hsum) 1).symm
        _ ≤ finExpect (fun _ ↦ w)
            (fun ω ↦ ∑ idx : Idx, if badEvent idx ω then (1 : ℝ) else 0) := by
          refine finExpect_le_finExpect (fun _ ↦ hw) fun ω ↦ ?_
          obtain ⟨idx₀, hidx₀⟩ := hno ω
          have h1 : (if badEvent idx₀ ω then (1 : ℝ) else 0) ≤
              ∑ idx : Idx, if badEvent idx ω then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun idx ↦ if badEvent idx ω then (1 : ℝ) else 0)
              (fun idx _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ idx₀)
          simp only [hidx₀, ↓reduceIte] at h1
          exact h1
    rw [finExpect_sum] at hge1
    have hle : ∑ idx : Idx,
        finExpect (fun _ ↦ w) (fun ω ↦ if badEvent idx ω then (1 : ℝ) else 0) ≤
        (T : ℝ) * (1 / (10 * (T : ℝ)) + 1 / (4 * (T : ℝ))) := by
      calc ∑ idx : Idx, finExpect (fun _ ↦ w) (fun ω ↦ if badEvent idx ω then (1 : ℝ) else 0)
          ≤ ∑ _idx : Idx, (1 / (10 * (T : ℝ)) + 1 / (4 * (T : ℝ))) :=
            Finset.sum_le_sum fun idx _ ↦ hprob_each idx
        _ = (T : ℝ) * (1 / (10 * (T : ℝ)) + 1 / (4 * (T : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hlt1 : (T : ℝ) * (1 / (10 * (T : ℝ)) + 1 / (4 * (T : ℝ))) = 7 / 20 := by
      field_simp [hT_pos.ne']; ring
    linarith
  obtain ⟨ω, hω⟩ := hex
  refine ⟨ω, fun idx ↦ ?_⟩
  have hnot := hω idx
  dsimp [badEvent] at hnot
  push Not at hnot
  exact hnot

/-- **Truncated-Pareto Ordered Block Theorem for Spreading Norms**:
for `1 < p < ∞`, `K ≥ 1`, `m ≥ 1`, and `ε > 0`, every `1`-unconditional spreading norm `μ`
on `ℕ →₀ ℝ` satisfying `K⁻¹ * lpNorm p a ≤ μ a ≤ K * lpNorm p a` admits normalized strictly
ordered blocks `w : Fin m → ℕ →₀ ℝ` that are `(1 + ε)`-equivalent to `ℓ_p^m`. -/
theorem exists_lp_orderedBlock_of_spreading
    {p K : ℝ} (hp : 1 < p) (hK : 1 ≤ K) {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (μ : (ℕ →₀ ℝ) → ℝ)
    (hzero : μ 0 = 0)
    (hsmul : ∀ (c : ℝ) (a : ℕ →₀ ℝ), μ (c • a) = |c| * μ a)
    (htri : ∀ a b : ℕ →₀ ℝ, μ (a + b) ≤ μ a + μ b)
    (hmono : ∀ a b : ℕ →₀ ℝ, (∀ k, |a k| ≤ |b k|) → μ a ≤ μ b)
    (hspread : ∀ (a : ℕ →₀ ℝ) (φ : ℕ → ℕ), StrictMono φ → μ (a.mapDomain φ) = μ a)
    (hlow : ∀ a : ℕ →₀ ℝ, K⁻¹ * (∑ k ∈ a.support, |a k| ^ p) ^ (1 / p) ≤ μ a)
    (hup : ∀ a : ℕ →₀ ℝ, μ a ≤ K * (∑ k ∈ a.support, |a k| ^ p) ^ (1 / p)) :
    ∃ w : Fin m → ℕ →₀ ℝ,
      (∀ j, (w j).support.Nonempty) ∧
      (∀ ⦃j₁ j₂ : Fin m⦄, j₁ < j₂ → ∀ u ∈ (w j₁).support, ∀ v ∈ (w j₂).support, u < v) ∧
      (∀ j, μ (w j) = 1) ∧
      ∀ b : Fin m → ℝ,
        (1 + ε)⁻¹ * (∑ j : Fin m, |b j| ^ p) ^ (1 / p) ≤ μ (∑ j : Fin m, b j • w j) ∧
          μ (∑ j : Fin m, b j • w j) ≤ (1 + ε) * (∑ j : Fin m, |b j| ^ p) ^ (1 / p) := by
  let _ := hzero
  let μS : LpSpreadingNorm p K := LpSpreadingNorm.of μ hsmul htri hmono hspread hlow hup
  have hμS : ∀ a : ℕ →₀ ℝ, μS a = μ a := fun a ↦
    LpSpreadingNorm.of_apply μ hsmul htri hmono hspread hlow hup a
  have hp_pos : 0 < p := by linarith
  have hK_pos : 0 < K := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  -- Step 0: Choose tolerance η, finite positive net, and shell ratio q > 1.
  let η : ℝ := min (1 / 8) (ε / (16 * (1 + ε)))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη_le : η ≤ 1 / 8 := min_le_left _ _
  have hη_eps : η ≤ ε / (16 * (1 + ε)) := min_le_right _ _
  obtain ⟨Q, hQ1, netVec, hnet_pos, hnet_sum, hnet_approx⟩ :=
    exists_pos_lp_sphere_net hm hp.le (by positivity : 0 < η / (2 * (m : ℝ)))
  let θ : ℝ := min (1 / 2) (min (η / (2 * (m : ℝ))) ((η / (16 * K ^ 2)) ^ p))
  have hθ_pos : 0 < θ := lt_min (by norm_num)
    (lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) p))
  have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
  have h1mθ_pos : 0 < 1 - θ := by linarith
  have h1mθ_lt1 : 1 - θ < 1 := by linarith
  let q : ℝ := (1 - θ) ^ (-(1 / p))
  have hq_gt1 : 1 < q := by
    dsimp [q]
    have h1 : 1 < ((1 - θ)⁻¹) ^ (1 / p) :=
      Real.one_lt_rpow ((one_lt_inv₀ h1mθ_pos).2 h1mθ_lt1) (by positivity)
    rwa [Real.inv_rpow h1mθ_pos.le, ← Real.rpow_neg h1mθ_pos.le] at h1
  have hq_pos : 0 < q := by linarith
  have hq_negp : q ^ (-p) = 1 - θ := by
    dsimp [q]
    rw [← Real.rpow_mul h1mθ_pos.le]
    have hexp : -(1 / p) * -p = 1 := by field_simp [hp_pos.ne']
    rw [hexp, Real.rpow_one]
  have h1m_qinv : 1 - q⁻¹ ≤ η / (2 * (m : ℝ)) := by
    have hqinv : q⁻¹ = (1 - θ) ^ (1 / p) := by
      dsimp [q]
      rw [← Real.rpow_neg h1mθ_pos.le, neg_neg]
    have hge : 1 - θ ≤ (1 - θ) ^ (1 / p) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' h1mθ_pos.le h1mθ_lt1.le (by positivity)
        (div_le_one_of_le₀ hp.le hp_pos.le)
    have hθ_m : θ ≤ η / (2 * (m : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hq_err : 2 * K ^ 2 * (2 * (1 - q ^ (-p))) ^ (1 / p) ≤ η / 4 := by
    rw [hq_negp, sub_sub_cancel]
    have h2 : (2 * θ) ^ (1 / p) ≤ 2 * θ ^ (1 / p) := by
      rw [Real.mul_rpow (by norm_num) hθ_pos.le]
      have h2le : (2 : ℝ) ^ (1 / p) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (div_le_one_of_le₀ hp.le hp_pos.le)
      exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hθ_pos.le _)
    have hθ_K : θ ^ (1 / p) ≤ η / (16 * K ^ 2) := by
      have hle : θ ≤ (η / (16 * K ^ 2)) ^ p := (min_le_right _ _).trans (min_le_right _ _)
      have h1 := Real.rpow_le_rpow hθ_pos.le hle (by positivity : 0 ≤ 1 / p)
      rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
    have : 2 * K ^ 2 * (2 * θ) ^ (1 / p) ≤ 4 * K ^ 2 * (η / (16 * K ^ 2)) := by
      nlinarith [sq_pos_of_pos hK_pos]
    calc 2 * K ^ 2 * (2 * θ) ^ (1 / p)
        ≤ 4 * K ^ 2 * (η / (16 * K ^ 2)) := this
      _ = η / 4 := by field_simp [hK_pos.ne']; ring
  -- Step 1: Quantize each net vector `netVec g` to `(q ^ s)⁻¹` via `Nat.find`.
  have hex_shift : ∀ g j, ∃ s : ℕ, (q ^ s)⁻¹ ≤ netVec g j := fun g j ↦ by
    obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one (hnet_pos g j).1 ((inv_lt_one₀ hq_pos).2 hq_gt1)
    rw [inv_pow] at hs
    exact ⟨s, hs.le⟩
  let shiftOf : (Fin m → Fin Q) → Fin m → ℕ := fun g j ↦ Nat.find (hex_shift g j)
  have hshift_le : ∀ g j, (q ^ shiftOf g j)⁻¹ ≤ netVec g j := fun g j ↦
    Nat.find_spec (hex_shift g j)
  have hshift_ge : ∀ g j, q⁻¹ * netVec g j ≤ (q ^ shiftOf g j)⁻¹ := fun g j ↦ by
    cases h : shiftOf g j with
    | zero =>
      rw [pow_zero, inv_one]
      have hle1 := (hnet_pos g j).2
      have hqinv1 : q⁻¹ ≤ 1 := (inv_le_one₀ hq_pos).2 hq_gt1.le
      nlinarith [(hnet_pos g j).1]
    | succ s' =>
      have hlt : s' < Nat.find (hex_shift g j) := by change s' < shiftOf g j; omega
      have hnot : ¬ (q ^ s')⁻¹ ≤ netVec g j := Nat.find_min (hex_shift g j) hlt
      push Not at hnot
      rw [pow_succ, mul_inv, mul_comm (q ^ s')⁻¹]
      exact mul_le_mul_of_nonneg_left hnot.le (inv_nonneg.2 hq_pos.le)
  let S : ℕ := Finset.univ.sup (fun p : (Fin m → Fin Q) × Fin m ↦ shiftOf p.1 p.2)
  have hshift_le_S : ∀ g j, shiftOf g j ≤ S := fun g j ↦
    Finset.le_sup (f := fun p : (Fin m → Fin Q) × Fin m ↦ shiftOf p.1 p.2)
      (Finset.mem_univ (g, j))
  let Idx := Fin m ⊕ (Fin m → Fin Q)
  let T : ℕ := Fintype.card Idx
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have : 0 < T := Fintype.card_pos_iff.2 ⟨Sum.inl ⟨0, hm⟩⟩
    exact Nat.cast_pos.2 this
  let shIdx : Idx → Fin m → Option ℕ := fun idx j ↦
    match idx with
    | Sum.inl j₀ => if j = j₀ then some 0 else none
    | Sum.inr g => some (shiftOf g j)
  let coefIdx : Idx → Fin m → ℝ := fun idx j ↦
    match shIdx idx j with
    | none => 0
    | some s => (q ^ s)⁻¹
  have hshIdx_le : ∀ idx j s, shIdx idx j = some s → s ≤ S := by
    intro idx j s h
    cases idx with
    | inl j₀ =>
      dsimp [shIdx] at h
      by_cases hj : j = j₀
      · simp only [hj, ↓reduceIte, Option.some.injEq] at h; omega
      · simp only [hj, ↓reduceIte, reduceCtorEq] at h
    | inr g =>
      dsimp [shIdx] at h
      injection h with hs
      rw [← hs]; exact hshift_le_S g j
  have hcoef_sum : ∀ idx : Idx, q ^ (-p) ≤ ∑ j : Fin m, (coefIdx idx j) ^ p ∧
      ∑ j : Fin m, (coefIdx idx j) ^ p ≤ 1 := by
    intro idx
    cases idx with
    | inl j₀ =>
      have h1 : ∑ j : Fin m, (coefIdx (Sum.inl j₀) j) ^ p = 1 := by
        rw [Finset.sum_eq_single j₀]
        · simp [coefIdx, shIdx]
        · intro j _ hj; simp [coefIdx, shIdx, hj, Real.zero_rpow hp_pos.ne']
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [h1]
      exact ⟨Real.rpow_le_one_of_one_le_of_nonpos hq_gt1.le (by linarith), le_rfl⟩
    | inr g =>
      refine ⟨?_, ?_⟩
      · calc q ^ (-p) = ∑ j : Fin m, q ^ (-p) * (netVec g j) ^ p := by
              rw [← Finset.mul_sum, hnet_sum g, mul_one]
          _ ≤ ∑ j : Fin m, (coefIdx (Sum.inr g) j) ^ p := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hqinvp : q ^ (-p) * (netVec g j) ^ p = (q⁻¹ * netVec g j) ^ p := by
                rw [Real.mul_rpow (inv_nonneg.2 hq_pos.le) (hnet_pos g j).1.le,
                  Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le]
              rw [hqinvp]
              exact Real.rpow_le_rpow
                (mul_nonneg (inv_nonneg.2 hq_pos.le) (hnet_pos g j).1.le)
                (hshift_ge g j) hp_pos.le
      · calc ∑ j : Fin m, (coefIdx (Sum.inr g) j) ^ p
            ≤ ∑ j : Fin m, (netVec g j) ^ p := Finset.sum_le_sum fun j _ ↦
              Real.rpow_le_rpow (by positivity) (hshift_le g j) hp_pos.le
          _ = 1 := hnet_sum g
  -- Step 2: Choose interior height `H ≥ 1` so `P0 ≥ 1/2` and boundary contribution is tiny.
  obtain ⟨H₁, hH₁⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) h1mθ_lt1
  obtain ⟨H₂, hH₂⟩ := exists_nat_gt (2 * (S : ℝ) / (η / (80 * (T : ℝ) * K ^ 2)) ^ p)
  let H : ℕ := max 1 (max H₁ H₂)
  have hH1 : 1 ≤ H := le_max_left _ _
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.2 hH1
  let L : ℕ := S + H
  let P0 : ℝ := 1 - q ^ (-(p * (H : ℝ)))
  have hP0_ge : 1 / 2 ≤ P0 := by
    have hpow : q ^ (-(p * (H : ℝ))) = (1 - θ) ^ H := by
      rw [← hq_negp, ← Real.rpow_natCast (q ^ (-p)) H, ← Real.rpow_mul hq_pos.le]
      congr 1; ring
    have hle : (1 - θ) ^ H ≤ (1 - θ) ^ H₁ :=
      pow_le_pow_of_le_one h1mθ_pos.le h1mθ_lt1.le ((le_max_left _ _).trans (le_max_right _ _))
    dsimp [P0]
    linarith [hpow, hle, hH₁]
  have hP0_pos : 0 < P0 := by linarith
  let E_Yp : ℝ := (H : ℝ) * (1 - q ^ (-p)) / P0
  have hE_pos : 0 < E_Yp := by
    have h1 : 0 < 1 - q ^ (-p) := by rw [hq_negp]; linarith
    exact div_pos (mul_pos hH_pos h1) hP0_pos
  have hH_bd : 2 * K ^ 2 * (2 * (S : ℝ) / (H : ℝ)) ^ (1 / p) ≤ η / (40 * (T : ℝ)) := by
    have hden_pos : 0 < (η / (80 * (T : ℝ) * K ^ 2)) ^ p :=
      Real.rpow_pos_of_pos (by positivity) p
    have hH2_le : (H₂ : ℝ) ≤ (H : ℝ) :=
      Nat.cast_le.2 ((le_max_right _ _).trans (le_max_right _ _))
    have hratio : 2 * (S : ℝ) / (H : ℝ) ≤ (η / (80 * (T : ℝ) * K ^ 2)) ^ p := by
      rw [div_le_iff₀ hH_pos]
      have hgt := (div_lt_iff₀ hden_pos).1 hH₂
      nlinarith
    have h1 := Real.rpow_le_rpow (by positivity) hratio (by positivity : 0 ≤ 1 / p)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
    calc 2 * K ^ 2 * (2 * (S : ℝ) / (H : ℝ)) ^ (1 / p)
        ≤ 2 * K ^ 2 * (η / (80 * (T : ℝ) * K ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = η / (40 * (T : ℝ)) := by field_simp [hK_pos.ne', hT_pos.ne']; ring
  -- Step 3: Choose block size `N ≥ 1` large enough for Chebyshev lower bound, bias, and variance.
  obtain ⟨N₁, hN₁⟩ :=
    exists_nat_gt (max (2 / P0) (128 * (q ^ L) ^ (2 * p) / (P0 * E_Yp ^ 2)))
  have h1mqp_pos : 0 < 1 - q ^ (-p) := by rw [hq_negp]; linarith
  let c_bias : ℝ := (1 - q ^ (-p)) * P0 / 4
  have hc_bias_pos : 0 < c_bias := by positivity
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max (2 / c_bias) (4 * (m : ℝ) / c_bias ^ 2))
  let C_var : ℝ :=
    4 * (T : ℝ) * (4 / η) ^ 2 * 4 * K ^ 4 * (q ^ L) ^ 2 * (if p < 2 then (m : ℝ) else 1)
  have hC_var_pos : 0 < C_var := by
    dsimp [C_var]
    have hif : 0 < (if p < 2 then (m : ℝ) else 1) := by split_ifs <;> positivity
    positivity
  let α_exp : ℝ := if p < 2 then 2 / p - 1 else 2 / p
  have hα_pos : 0 < α_exp := by
    dsimp [α_exp]
    split_ifs with hp2
    · rw [sub_pos, one_lt_div hp_pos]; exact hp2
    · exact div_pos two_pos hp_pos
  have hbase_pos : 0 < (P0 / 2 * E_Yp) ^ (2 / p) := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((C_var / ((P0 / 2 * E_Yp) ^ (2 / p))) ^ (1 / α_exp))
  let N : ℕ := max 1 (max N₁ (max N₂ N₃))
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN1
  let M0 : ℕ := ⌊(N : ℝ) * P0⌋₊
  have hNP0_ge2 : 2 ≤ (N : ℝ) * P0 := by
    have hlt : 2 / P0 < (N : ℝ) :=
      (le_max_left _ _).trans_lt
        (hN₁.trans_le (Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))))
    exact ((div_lt_iff₀ hP0_pos).1 hlt).le
  have hM0_gt : (N : ℝ) * P0 - 1 < (M0 : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) * P0); linarith
  have hM0_ge_half : (N : ℝ) * P0 / 2 ≤ (M0 : ℝ) := by linarith
  have hM0_le : (M0 : ℝ) ≤ (N : ℝ) * P0 := Nat.floor_le (by positivity)
  have hM0_ge1 : 1 ≤ M0 := by
    have : (1 : ℝ) ≤ (M0 : ℝ) := by linarith
    exact_mod_cast this
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := Nat.cast_pos.2 hM0_ge1
  let fInt : ℕ → ℝ := fun k ↦
    finExpect (M := k) (fun _ ↦ intW q p H) (fun η' ↦ μS (finVec fun u ↦ intVal q H (η' u)))
  have hfInt_low : (1 / 2 : ℝ) * K⁻¹ * ((M0 : ℝ) * E_Yp) ^ (1 / p) ≤ fInt M0 := by
    refine fInt_lower_bound (S := S) hq_gt1 hp hK_pos hH1 hM0_ge1 μS ?_
    have hlt : 128 * (q ^ L) ^ (2 * p) / (P0 * E_Yp ^ 2) < (N : ℝ) :=
      (le_max_right _ _).trans_lt
        (hN₁.trans_le (Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))))
    have hmul := (div_lt_iff₀ (by positivity : 0 < P0 * E_Yp ^ 2)).1 hlt
    have : 64 * (q ^ L) ^ (2 * p) ≤ ((N : ℝ) * P0 / 2) * E_Yp ^ 2 := by
      have : (N : ℝ) * (P0 * E_Yp ^ 2) = 2 * (((N : ℝ) * P0 / 2) * E_Yp ^ 2) := by ring
      linarith
    exact this.trans (mul_le_mul_of_nonneg_right hM0_ge_half (sq_nonneg E_Yp))
  have hfInt_pos : 0 < fInt M0 := lt_of_lt_of_le (by positivity) hfInt_low
  have hN2_le : max (2 / c_bias) (4 * (m : ℝ) / c_bias ^ 2) < (N : ℝ) :=
    hN₂.trans_le (Nat.cast_le.2
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have h1_le : 1 ≤ (1 - q ^ (-p)) * P0 * (N : ℝ) / 8 := by
    have hlt : 2 / c_bias < (N : ℝ) := (le_max_left _ _).trans_lt hN2_le
    have := (div_lt_iff₀ hc_bias_pos).1 hlt
    dsimp [c_bias] at this; linarith
  have hsqrt_le : Real.sqrt ((m : ℝ) * (N : ℝ)) ≤ (1 - q ^ (-p)) * P0 * (N : ℝ) / 8 := by
    have hlt : 4 * (m : ℝ) / c_bias ^ 2 < (N : ℝ) := (le_max_right _ _).trans_lt hN2_le
    have h1 := (div_lt_iff₀ (sq_pos_of_pos hc_bias_pos)).1 hlt
    have hsq : (m : ℝ) * (N : ℝ) ≤ (c_bias * (N : ℝ) / 2) ^ 2 := by
      calc (m : ℝ) * (N : ℝ)
          ≤ ((N : ℝ) * c_bias ^ 2 / 4) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hN_pos.le
        _ = (c_bias * (N : ℝ) / 2) ^ 2 := by ring
    have heq : c_bias * (N : ℝ) / 2 = (1 - q ^ (-p)) * P0 * (N : ℝ) / 8 := by
      dsimp [c_bias]; ring
    rw [← heq]
    exact Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩
  have hN_var : C_var < (N : ℝ) ^ α_exp * (P0 / 2 * E_Yp) ^ (2 / p) := by
    have hN3_le : (N₃ : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.2 ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hlt : (C_var / ((P0 / 2 * E_Yp) ^ (2 / p))) ^ (1 / α_exp) < (N : ℝ) :=
      hN₃.trans_le hN3_le
    have h1 := Real.rpow_lt_rpow (by positivity) hlt hα_pos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one] at h1
    exact (div_lt_iff₀ hbase_pos).1 h1
  -- Step 4: Invoke the three concentration bounds for every `idx : Idx`.
  let goodVec : Idx → (Fin (m * N) → Fin (L + 1)) → ℕ →₀ ℝ := fun idx ω ↦
    finVec fun t : Fin (m * N) ↦ goodVal q H L (shIdx idx (blkIdx t)) (ω t)
  let badVec : Idx → (Fin (m * N) → Fin (L + 1)) → ℕ →₀ ℝ := fun idx ω ↦
    finVec fun t : Fin (m * N) ↦ badVal q H L (shIdx idx (blkIdx t)) (ω t)
  have hwP := paretoW_nonneg hq_gt1 hp_pos L
  have hsumP := sum_paretoW (p := p) hq_gt1 L
  have hgood_bias : ∀ idx : Idx,
      |finExpect (fun _ ↦ paretoW q p L) (fun ω ↦ μS (goodVec idx ω)) - fInt M0| ≤
        (η / 4) * fInt M0 :=
    fun idx ↦ pareto_good_bias_le hq_gt1 hp hK_pos hH1 hN1 μS (shIdx idx) (hshIdx_le idx)
      (hcoef_sum idx).1 (hcoef_sum idx).2 hM0_le hM0_gt h1_le hsqrt_le hq_err hfInt_low
  have hbad_expect : ∀ idx : Idx,
      finExpect (fun _ ↦ paretoW q p L) (fun ω ↦ μS (badVec idx ω)) ≤
        (η / (40 * (T : ℝ))) * fInt M0 :=
    fun idx ↦ pareto_bad_expect_le hq_gt1 hp hK_pos hH1 hN1 μS (shIdx idx) (hshIdx_le idx)
      (hcoef_sum idx).2 hM0_ge_half hH_bd hfInt_low
  have hgood_var : ∀ idx : Idx,
      finVar (fun _ ↦ paretoW q p L) (fun ω ↦ μS (goodVec idx ω)) ≤
        ((η / 4) * fInt M0) ^ 2 / (4 * (T : ℝ)) :=
    fun idx ↦ pareto_good_var_le hq_gt1 hp hK_pos hH1 hN1 hη_pos hT_pos μS (shIdx idx)
      hM0_ge_half hN_var hfInt_low
  -- Step 5: Union bound over all `idx : Idx` yields a deterministic realization `ω`.
  have hbad_exp' : ∀ idx : Idx,
      finExpect (fun _ ↦ paretoW q p L) (fun ω ↦ μS (badVec idx ω)) ≤
        ((η / 4) * fInt M0) / (10 * (Fintype.card Idx : ℝ)) := fun idx ↦
    (hbad_expect idx).trans (by dsimp [T]; ring_nf; exact le_rfl)
  obtain ⟨ω, hω⟩ := exists_good_omega_of_bounds hwP hsumP
    (by positivity : 0 < (η / 4) * fInt M0) hT_pos
    (fun idx ω ↦ μS (goodVec idx ω)) (fun idx ω ↦ μS (badVec idx ω))
    (fun idx ω ↦ μS.nonneg _) hbad_exp' hgood_var
  -- Step 6: Extract ordered blocks, normalize to `u`, and transfer equivalence from the net.
  let rawBlock : Fin m → ℕ →₀ ℝ := fun j ↦
    finVec fun t : Fin (m * N) ↦ if blkIdx t = j then paretoVal q L (ω t) else 0
  have hcomb_eq : ∀ idx : Idx,
      ∑ j : Fin m, coefIdx idx j • rawBlock j = goodVec idx ω + badVec idx ω := fun idx ↦ by
    ext k
    rw [sum_apply, add_apply]
    by_cases hk : k < m * N
    · simp only [smul_apply, smul_eq_mul, rawBlock, goodVec, badVec, finVec_apply,
        hk, ↓reduceDIte]
      rw [Finset.sum_eq_single (blkIdx ⟨k, hk⟩)]
      · simp only [↓reduceIte]
        exact (goodVal_add_badVal hq_pos H L (shIdx idx (blkIdx ⟨k, hk⟩)) (ω ⟨k, hk⟩)).symm
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ (blkIdx ⟨k, hk⟩)) h
    · simp [rawBlock, goodVec, badVec, finVec_apply, hk]
  have hidx_approx : ∀ idx : Idx,
      (1 - η) * fInt M0 ≤ μS (∑ j : Fin m, coefIdx idx j • rawBlock j) ∧
        μS (∑ j : Fin m, coefIdx idx j • rawBlock j) ≤ (1 + η) * fInt M0 := by
    intro idx
    have ⟨hb_lt, hg_lt⟩ := hω idx
    have hbias := hgood_bias idx
    have hdiff_gb :
        |μS (goodVec idx ω + badVec idx ω) - μS (goodVec idx ω)| ≤ μS (badVec idx ω) := by
      simpa using μS.abs_sub_le (goodVec idx ω + badVec idx ω) (goodVec idx ω)
    rw [hcomb_eq idx]
    have htot : |μS (goodVec idx ω + badVec idx ω) - fInt M0| ≤ η * fInt M0 := by
      have h1 : μS (goodVec idx ω + badVec idx ω) - fInt M0 =
          (μS (goodVec idx ω + badVec idx ω) - μS (goodVec idx ω)) +
            (μS (goodVec idx ω) -
              finExpect (fun _ ↦ paretoW q p L) (fun ω' ↦ μS (goodVec idx ω'))) +
            (finExpect (fun _ ↦ paretoW q p L) (fun ω' ↦ μS (goodVec idx ω')) - fInt M0) := by
          ring
      rw [h1]
      have htri1 := abs_add_le
        ((μS (goodVec idx ω + badVec idx ω) - μS (goodVec idx ω)) +
          (μS (goodVec idx ω) -
            finExpect (fun _ ↦ paretoW q p L) (fun ω' ↦ μS (goodVec idx ω'))))
        (finExpect (fun _ ↦ paretoW q p L) (fun ω' ↦ μS (goodVec idx ω')) - fInt M0)
      have htri2 := abs_add_le
        (μS (goodVec idx ω + badVec idx ω) - μS (goodVec idx ω))
        (μS (goodVec idx ω) -
          finExpect (fun _ ↦ paretoW q p L) (fun ω' ↦ μS (goodVec idx ω')))
      linarith [mul_pos hη_pos hfInt_pos]
    have ⟨hlo, hhi⟩ := abs_le.1 htot
    exact ⟨by linarith, by linarith⟩
  have hraw_eq : ∀ j : Fin m,
      ∑ i : Fin m, coefIdx (Sum.inl j) i • rawBlock i = rawBlock j := fun j ↦ by
    rw [Finset.sum_eq_single j]
    · simp [coefIdx, shIdx]
    · intro i _ hi; simp [coefIdx, shIdx, hi]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hraw_bounds : ∀ j : Fin m,
      (1 - η) * fInt M0 ≤ μS (rawBlock j) ∧ μS (rawBlock j) ≤ (1 + η) * fInt M0 := fun j ↦ by
    simpa [hraw_eq j] using hidx_approx (Sum.inl j)
  have hcoef_approx : ∀ g j, |netVec g j - coefIdx (Sum.inr g) j| ≤ η / (2 * (m : ℝ)) := by
    intro g j
    have hle := hshift_le g j
    have hge := hshift_ge g j
    change (q ^ shiftOf g j)⁻¹ ≤ netVec g j at hle
    rw [show coefIdx (Sum.inr g) j = (q ^ shiftOf g j)⁻¹ from rfl,
      abs_of_nonneg (sub_nonneg.2 hle)]
    have hnet1 := (hnet_pos g j).2
    have h1 : netVec g j - (q ^ shiftOf g j)⁻¹ ≤ netVec g j * (1 - q⁻¹) := by
      have hmul : netVec g j * (1 - q⁻¹) = netVec g j - q⁻¹ * netVec g j := by ring
      rw [hmul]
      exact sub_le_sub_left hge (netVec g j)
    have h2 : netVec g j * (1 - q⁻¹) ≤ 1 * (η / (2 * (m : ℝ))) :=
      mul_le_mul hnet1 h1m_qinv (sub_nonneg.2 ((inv_le_one₀ hq_pos).2 hq_gt1.le)) zero_le_one
    exact h1.trans (by simpa using h2)
  simpa only [hμS] using extract_ordered_blocks_of_raw_approx (scale := fInt M0) hp hm hN1 hε
    hη_pos hη_le hη_eps hfInt_pos μS (fun t ↦ paretoVal q L (ω t)) netVec
    (fun g j ↦ coefIdx (Sum.inr g) j)
    hnet_approx (fun g j ↦ by dsimp [coefIdx, shIdx]; positivity) hcoef_approx
    hraw_bounds (fun g ↦ hidx_approx (Sum.inr g))

end ParetoBlock

end PaperLib

end

end
