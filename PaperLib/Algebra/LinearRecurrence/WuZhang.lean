module

public import PaperLib.Algebra.LinearRecurrence.AntitonePoly
public import PaperLib.Algebra.LinearRecurrence.DominantRoot
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.NumberTheory.Pisot.Basic

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Wu–Zhang Unit-Disk Localization and Pisot Property

This module completes the Wu–Zhang (2013) root-localization theorem for antitone recurrence
polynomials `antitoneRecurrencePoly m a` (`2 ≤ m`, `a₀ ≥ a₁ ≥ ⋯ ≥ a_{m-1} > 0`, `1 < ∑ j, a j`):

1. Every complex root `z ≠ (antitoneDominantRoot m a : ℂ)` lies strictly inside the open unit
   disk (`‖z‖ < 1`), proved unconditionally under standard Lean axioms via Rouché's theorem
   (`TauCeti.rouche_add`) applied to `(z - 1) * f(z)` on circles `|z| = R` for
   `1 < R < antitoneDominantRoot m a`, followed by exclusion of the unit circle `|z| = 1`.
2. `antitoneDominantRoot m a` is a simple root (`rootMultiplicity = 1`), hence the unique simple
   dominant root (`Polynomial.IsUniqueSimpleDominantRoot`).
3. In the integer specialization `a₀ ≥ a₁ ≥ ⋯ ≥ a_{m-1} ≥ 1` (`a j : ℤ`), the dominant root is a
   Pisot number (`TauCeti.IsPisot`).

## Main declarations

* `Polynomial.norm_lt_one_of_isRoot_antitoneRecurrencePoly`: open unit-disk bound `‖z‖ < 1` for
  all complex roots `z ≠ (antitoneDominantRoot m a : ℂ)`.
* `Polynomial.rootMultiplicity_antitoneDominantRoot_eq_one`,
  `Polynomial.isUniqueSimpleDominantRoot_antitoneRecurrencePoly`: simplicity of the dominant root
  and `Polynomial.IsUniqueSimpleDominantRoot` classification.
* `Polynomial.existsUnique_pos_isRoot_antitoneRecurrencePoly_int`,
  `Polynomial.norm_lt_one_of_isRoot_antitoneRecurrencePoly_int`,
  `Polynomial.isPisot_antitoneDominantRoot_int`: integer specialization and `TauCeti.IsPisot`
  bridge.
* `Polynomial.antitoneDominantRoot_fib_eq_goldenRatio`,
  `Polynomial.not_lt_antitoneDominantRoot_half_half`,
  `Polynomial.not_exists_pos_isRoot_one_neg_one`: positive golden-ratio witness and hypothesis
  sharpness witnesses when `1 < ∑ a j` or `0 < a (m - 1)` fails.

## References

* Gersica Freitas, Alessandra Kreutz, Jean Lelis, Elaine Silva, *On the Sequences of
  $(q,k)$-Generalized Fibonacci Numbers*, arXiv:2211.08941 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Finset Metric Polynomial

namespace Polynomial

section RoucheUnitDisk

private lemma a_pos_of_antitone_lt {m : ℕ} {a : Fin m → ℝ}
    (ha_anti : Antitone a) {h : m - 1 < m} (ha_pos : 0 < a ⟨m - 1, h⟩) (j : Fin m) : 0 < a j :=
  ha_pos.trans_le (ha_anti (Fin.mk_le_mk.mpr (by have := j.isLt; omega)))

private lemma eval_neg_of_lt_antitoneDominantRoot {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha_anti : Antitone a) (ha_pos : 0 < a ⟨m - 1, by omega⟩) (ha_sum : 1 < ∑ j : Fin m, a j)
    {R : ℝ} (hR0 : 0 < R) (hRα : R < antitoneDominantRoot m a) :
    (antitoneRecurrencePoly m a).eval R < 0 := by
  have hα_pos := antitoneDominantRoot_pos hm ha_anti ha_pos ha_sum
  have hrew (t : ℝ) (ht : 0 < t) :
      (antitoneRecurrencePoly m a).eval t / t ^ m =
        1 - ∑ j : Fin m, a j / t ^ ((j : ℕ) + 1) := by
    rw [eval_antitoneRecurrencePoly, sub_div, div_self (pow_ne_zero m ht.ne'),
      div_eq_mul_inv, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := j.isLt
    have hpow : t ^ m = t ^ (m - 1 - (j : ℕ)) * t ^ ((j : ℕ) + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [← div_eq_mul_inv, hpow, mul_comm (t ^ (m - 1 - (j : ℕ))) _,
      mul_div_mul_right _ _ (pow_ne_zero _ ht.ne')]
  have hmono : (antitoneRecurrencePoly m a).eval R / R ^ m <
      (antitoneRecurrencePoly m a).eval (antitoneDominantRoot m a) /
        antitoneDominantRoot m a ^ m := by
    rw [hrew R hR0, hrew (antitoneDominantRoot m a) hα_pos, sub_lt_sub_iff_left]
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
    · have ha_j : 0 < a j := a_pos_of_antitone_lt ha_anti ha_pos j
      exact div_le_div_of_nonneg_left ha_j.le (pow_pos hR0 _)
        (pow_le_pow_left₀ hR0.le hRα.le ((j : ℕ) + 1))
    · have ha0 : 0 < a ⟨0, by omega⟩ := a_pos_of_antitone_lt ha_anti ha_pos ⟨0, by omega⟩
      simpa only [Fin.val_zero, zero_add, pow_one] using div_lt_div_of_pos_left ha0 hR0 hRα
  rw [(isRoot_antitoneDominantRoot hm ha_anti ha_pos ha_sum).eq_zero, zero_div] at hmono
  have hRm : 0 < R ^ m := pow_pos hR0 m
  by_contra hle
  push Not at hle
  have hnonneg : 0 ≤ (antitoneRecurrencePoly m a).eval R / R ^ m := div_nonneg hle hRm.le
  linarith

private lemma analyticAt_poly_eval (p : ℂ[X]) (z₀ : ℂ) :
    AnalyticAt ℂ (fun z ↦ p.eval z) z₀ := by
  have heq : (fun z ↦ p.eval z) =
      fun z ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * z ^ i := by
    ext z
    exact eval_eq_sum_range z
  rw [heq]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ (analyticAt_const.mul (analyticAt_id.pow i))

private lemma analyticOrderAt_poly_eval_eq_rootMultiplicity {p : ℂ[X]} (hp : p ≠ 0) (z₀ : ℂ) :
    analyticOrderAt (fun z ↦ p.eval z) z₀ = p.rootMultiplicity z₀ := by
  set k := p.rootMultiplicity z₀
  set q := p /ₘ (X - C z₀) ^ k
  have hfac : (X - C z₀) ^ k * q = p := pow_mul_divByMonic_rootMultiplicity_eq p z₀
  have hq0 : q.eval z₀ ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero z₀ hp
  have hq_an : AnalyticAt ℂ (fun z ↦ q.eval z) z₀ := analyticAt_poly_eval q z₀
  rw [(analyticAt_poly_eval p z₀).analyticOrderAt_eq_natCast]
  refine ⟨fun z ↦ q.eval z, hq_an, hq0, Filter.Eventually.of_forall fun z ↦ ?_⟩
  rw [← hfac, eval_mul, eval_pow, eval_sub, eval_X, eval_C, smul_eq_mul]

private lemma analyticOrderNatAt_poly_eval_eq_rootMultiplicity {p : ℂ[X]} (hp : p ≠ 0)
    (z₀ : ℂ) :
    analyticOrderNatAt (fun z ↦ p.eval z) z₀ = p.rootMultiplicity z₀ := by
  rw [analyticOrderNatAt, analyticOrderAt_poly_eval_eq_rootMultiplicity hp z₀, ENat.toNat_natCast]

private lemma analyticOrderNatAt_const_mul_pow {c : ℂ} (hc : c ≠ 0) (m : ℕ) (z₀ : ℂ) :
    analyticOrderNatAt (fun z : ℂ ↦ c * z ^ m) z₀ = if z₀ = 0 then m else 0 := by
  by_cases hz : z₀ = 0
  · subst hz
    rw [ite_eq_left rfl, analyticOrderNatAt]
    have hord : analyticOrderAt (fun z : ℂ ↦ c * z ^ m) 0 = m := by
      rw [(by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ c * z ^ m) 0).analyticOrderAt_eq_natCast]
      exact ⟨fun _ ↦ c, analyticAt_const, hc, Filter.Eventually.of_forall fun z ↦ by
        simp [smul_eq_mul, mul_comm]⟩
    rw [hord, ENat.toNat_natCast]
  · rw [ite_eq_right hz, analyticOrderNatAt]
    have hne : c * z₀ ^ m ≠ 0 := mul_ne_zero hc (pow_ne_zero m hz)
    have hord : analyticOrderAt (fun z : ℂ ↦ c * z ^ m) z₀ = 0 :=
      (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ c * z ^ m) z₀).analyticOrderAt_eq_zero.mpr hne
    rw [hord]
    rfl

private lemma finsum_analyticOrderNatAt_const_mul_pow_ball {c : ℂ} (hc : c ≠ 0) (m : ℕ)
    {R : ℝ} (hR : 0 < R) :
    (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt (fun z : ℂ ↦ c * z ^ m) z) = m := by
  classical
  refine (finsum_mem_eq_sum_of_subset (t := ({0} : Finset ℂ)) _ ?_ ?_).trans ?_
  · rintro z ⟨_, hz_sup⟩
    simp only [Finset.mem_coe, Finset.mem_singleton]
    by_contra hz
    rw [Function.mem_support, analyticOrderNatAt_const_mul_pow hc m z,
      ite_eq_right hz] at hz_sup
    exact hz_sup rfl
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_singleton] at hz
    subst hz
    exact mem_ball_self hR
  · simp [analyticOrderNatAt_const_mul_pow hc m 0]

private lemma eval_antitoneRecurrencePoly_map_complex_at_domRoot {m : ℕ} (hm : 2 ≤ m)
    {a : Fin m → ℝ} (ha_anti : Antitone a) (ha_pos : 0 < a ⟨m - 1, by omega⟩)
    (ha_sum : 1 < ∑ j : Fin m, a j) :
    ((antitoneRecurrencePoly m a).map (algebraMap ℝ ℂ)).eval
      (antitoneDominantRoot m a : ℂ) = 0 := by
  have hr := (isRoot_antitoneDominantRoot hm ha_anti ha_pos ha_sum).eq_zero
  rw [eval_antitoneRecurrencePoly] at hr
  rw [map_antitoneRecurrencePoly, eval_antitoneRecurrencePoly]
  have hc := congrArg (algebraMap ℝ ℂ) hr
  simpa using hc

private lemma ball_root_count_antitoneRecurrencePoly {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha_anti : Antitone a) (ha_pos : 0 < a ⟨m - 1, by omega⟩) (ha_sum : 1 < ∑ j : Fin m, a j)
    {R : ℝ} (hR1 : 1 < R) (hRα : R < antitoneDominantRoot m a) :
    let fC := (antitoneRecurrencePoly m a).map (algebraMap ℝ ℂ)
    (∀ z ∈ fC.roots, z ≠ (antitoneDominantRoot m a : ℂ) → z ∈ ball (0 : ℂ) R) ∧
      fC.rootMultiplicity (antitoneDominantRoot m a : ℂ) = 1 := by
  classical
  dsimp only
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  let f := antitoneRecurrencePoly (n + 1) a
  let fC := f.map (algebraMap ℝ ℂ)
  let aC : Fin (n + 1) → ℂ := fun j ↦ (a j : ℂ)
  have hfC_ne : fC ≠ 0 := by
    dsimp only [fC, f]
    rw [map_antitoneRecurrencePoly]
    exact antitoneRecurrencePoly_ne_zero (n + 1) aC
  have ha0_pos : 0 < a 0 := a_pos_of_antitone_lt ha_anti ha_pos 0
  have ha_last_pos : 0 < a (Fin.last n) := by
    have hlast : a (Fin.last n) = a ⟨(n + 1) - 1, by omega⟩ := rfl
    rw [hlast]
    exact ha_pos
  let c₀ : ℂ := -((a 0 + 1 : ℝ) : ℂ)
  have hc₀_ne : c₀ ≠ 0 := by
    dsimp only [c₀]
    rw [neg_ne_zero, Complex.ofReal_ne_zero]
    linarith
  let P : ℂ → ℂ := fun z ↦ c₀ * z ^ (n + 1)
  let Q : ℂ → ℂ := fun z ↦
    z ^ (n + 2) + ∑ j : Fin n, ((a j.castSucc - a j.succ : ℝ) : ℂ) * z ^ (n - (j : ℕ)) +
      ((a (Fin.last n) : ℝ) : ℂ)
  have hPQ : ∀ z : ℂ, P z + Q z = (z - 1) * fC.eval z := by
    intro z
    have hid := congrArg (eval z) (sub_one_mul_antitoneRecurrencePoly n aC)
    have hmap : fC = antitoneRecurrencePoly (n + 1) aC := map_antitoneRecurrencePoly _ _ _
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_add, eval_pow, eval_C,
      eval_finsetSum] at hid
    rw [hmap, hid]
    simp only [P, Q, c₀, aC]
    push_cast
    ring
  have hR_pos : 0 < R := zero_lt_one.trans hR1
  have hgR_neg : (R - 1) * f.eval R < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hR1)
      (eval_neg_of_lt_antitoneDominantRoot hm ha_anti ha_pos ha_sum hR_pos hRα)
  have hbound : ∀ z ∈ sphere (0 : ℂ) R, ‖Q z‖ < ‖P z‖ := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have htri1 : ‖Q z‖ ≤
        ‖z ^ (n + 2) +
          ∑ j : Fin n, ((a j.castSucc - a j.succ : ℝ) : ℂ) * z ^ (n - (j : ℕ))‖ +
        ‖((a (Fin.last n) : ℝ) : ℂ)‖ := norm_add_le _ _
    have htri2 :
        ‖z ^ (n + 2) +
          ∑ j : Fin n, ((a j.castSucc - a j.succ : ℝ) : ℂ) * z ^ (n - (j : ℕ))‖ ≤
        ‖z ^ (n + 2)‖ +
          ‖∑ j : Fin n, ((a j.castSucc - a j.succ : ℝ) : ℂ) * z ^ (n - (j : ℕ))‖ :=
      norm_add_le _ _
    have htri3 :
        ‖∑ j : Fin n, ((a j.castSucc - a j.succ : ℝ) : ℂ) * z ^ (n - (j : ℕ))‖ ≤
          ∑ j : Fin n, ‖((a j.castSucc - a j.succ : ℝ) : ℂ) * z ^ (n - (j : ℕ))‖ :=
      norm_sum_le _ _
    have hsum_norm :
        (∑ j : Fin n, ‖((a j.castSucc - a j.succ : ℝ) : ℂ) * z ^ (n - (j : ℕ))‖) =
          ∑ j : Fin n, (a j.castSucc - a j.succ) * R ^ (n - (j : ℕ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_mul, norm_pow, hz, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (ha_anti (Fin.castSucc_le_succ j)))]
    have hlast_norm : ‖((a (Fin.last n) : ℝ) : ℂ)‖ = a (Fin.last n) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_last_pos]
    have hQR : ‖Q z‖ ≤
        R ^ (n + 2) + ∑ j : Fin n, (a j.castSucc - a j.succ) * R ^ (n - (j : ℕ)) +
          a (Fin.last n) := by
      have hzn2 : ‖z ^ (n + 2)‖ = R ^ (n + 2) := by rw [norm_pow, hz]
      linarith
    have hidR := congrArg (eval R) (sub_one_mul_antitoneRecurrencePoly n a)
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_add, eval_pow, eval_C,
      eval_finsetSum] at hidR
    have hPnorm : ‖P z‖ = (a 0 + 1) * R ^ (n + 1) := by
      dsimp only [P, c₀]
      rw [norm_mul, norm_neg, norm_pow, hz, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    rw [hPnorm]
    have heqR : R ^ (n + 2) + ∑ j : Fin n, (a j.castSucc - a j.succ) * R ^ (n - (j : ℕ)) +
          a (Fin.last n) =
        (R - 1) * f.eval R + (a 0 + 1) * R ^ (n + 1) := by
      change _ = (R - 1) * (antitoneRecurrencePoly (n + 1) a).eval R + (a 0 + 1) * R ^ (n + 1)
      rw [hidR]
      ring
    linarith
  have hP_an : AnalyticOnNhd ℂ P (closedBall 0 R) := fun z _ ↦
    analyticAt_const.mul (analyticAt_id.pow (n + 1))
  have hQ_an : AnalyticOnNhd ℂ Q (closedBall 0 R) := fun z _ ↦ by
    refine ((analyticAt_id.pow (n + 2)).add ?_).add analyticAt_const
    exact Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul (analyticAt_id.pow _)
  have hrouche := TauCeti.rouche_add hP_an hQ_an hbound
  rw [finsum_analyticOrderNatAt_const_mul_pow_ball hc₀_ne (n + 1) hR_pos] at hrouche
  have hPQ_eq : (fun w ↦ P w + Q w) = fun w ↦ ((X - C (1 : ℂ)) * fC).eval w := by
    ext w
    rw [hPQ, eval_mul, eval_sub, eval_X, eval_C]
  have hprod_ne : (X - C (1 : ℂ)) * fC ≠ 0 := mul_ne_zero (X_sub_C_ne_zero 1) hfC_ne
  have horder_eq : ∀ w : ℂ,
      analyticOrderNatAt (fun z ↦ P z + Q z) w = ((X - C (1 : ℂ)) * fC).rootMultiplicity w := by
    intro w
    rw [hPQ_eq]
    exact analyticOrderNatAt_poly_eval_eq_rootMultiplicity hprod_ne w
  have hf1_ne : fC.eval 1 ≠ 0 := by
    have hev : fC.eval 1 = ((f.eval 1 : ℝ) : ℂ) := by
      dsimp only [fC, f]
      rw [map_antitoneRecurrencePoly, eval_antitoneRecurrencePoly, eval_antitoneRecurrencePoly]
      push_cast
      rfl
    rw [hev, Complex.ofReal_ne_zero, eval_one_antitoneRecurrencePoly]
    linarith
  have hmult_one : ((X - C (1 : ℂ)) * fC).rootMultiplicity 1 = 1 := by
    rw [rootMultiplicity_mul hprod_ne, rootMultiplicity_X_sub_C_self,
      rootMultiplicity_eq_zero (by simpa [IsRoot.def] using hf1_ne), add_zero]
  have hmult_ne : ∀ w : ℂ, w ≠ 1 →
      ((X - C (1 : ℂ)) * fC).rootMultiplicity w = fC.rootMultiplicity w := by
    intro w hw
    rw [rootMultiplicity_mul hprod_ne,
      rootMultiplicity_eq_zero (by simpa [IsRoot.def, sub_eq_zero] using hw), zero_add]
  have hPQ_an : AnalyticOnNhd ℂ (fun w ↦ P w + Q w) (closedBall 0 R) := hP_an.add hQ_an
  have hPQ_nz : (fun w ↦ P w + Q w) R ≠ 0 := by
    intro h0
    have hmem : (R : ℂ) ∈ sphere (0 : ℂ) R := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
    have hlt := hbound R hmem
    have heq : P (R : ℂ) = -Q (R : ℂ) := eq_neg_of_add_eq_zero_left h0
    rw [heq, norm_neg] at hlt
    exact lt_irrefl _ hlt
  have hR_mem : (R : ℂ) ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
  obtain ⟨S, hS_iff, hS_sum⟩ := hPQ_an.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
    hR_mem hPQ_nz
  rw [hS_sum] at hrouche
  have h1_memS : (1 : ℂ) ∈ S := by
    have hPQ1 := congrFun hPQ_eq 1
    rw [hS_iff, mem_ball_zero_iff, norm_one]
    exact ⟨hR1, by rw [hPQ1]; simp⟩
  have hsum_split :
      (∑ z ∈ S, analyticOrderNatAt (fun w ↦ P w + Q w) z) =
        1 + ∑ z ∈ S.erase 1, fC.rootMultiplicity z := by
    rw [← Finset.add_sum_erase S _ h1_memS, horder_eq 1, hmult_one]
    congr 1
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [horder_eq z, hmult_ne z (Finset.ne_of_mem_erase hz)]
  have hball_sum : (∑ z ∈ S.erase 1, fC.rootMultiplicity z) = n := by omega
  have hS_sub : S.erase 1 ⊆ fC.roots.toFinset := by
    intro z hz
    have hne1 := Finset.ne_of_mem_erase hz
    have hzS := (hS_iff z).mp (Finset.mem_of_mem_erase hz)
    have hev0 : fC.eval z = 0 := by
      have hmul := hzS.2
      have hPQz := congrFun hPQ_eq z
      rw [hPQz, eval_mul, eval_sub, eval_X, eval_C] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)
    exact Multiset.mem_toFinset.mpr ((mem_roots hfC_ne).mpr hev0)
  have hroots_sum : ∑ z ∈ fC.roots.toFinset, fC.rootMultiplicity z = n + 1 := by
    have hcard := (IsAlgClosed.splits fC).natDegree_eq_card_roots
    have hdeg : fC.natDegree = n + 1 := by
      dsimp only [fC, f]
      rw [map_antitoneRecurrencePoly, natDegree_antitoneRecurrencePoly]
    have hcount : ∑ z ∈ fC.roots.toFinset, fC.rootMultiplicity z = fC.roots.card := by
      simp only [← count_roots]
      exact Multiset.toFinset_sum_count_eq fC.roots
    omega
  have hα_mem : (antitoneDominantRoot (n + 1) a : ℂ) ∈ fC.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hfC_ne]
    exact eval_antitoneRecurrencePoly_map_complex_at_domRoot hm ha_anti ha_pos ha_sum
  have hα_not_mem : (antitoneDominantRoot (n + 1) a : ℂ) ∉ S.erase 1 := by
    intro hmem
    have hball := ((hS_iff _).mp (Finset.mem_of_mem_erase hmem)).1
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (antitoneDominantRoot_pos hm ha_anti ha_pos ha_sum)] at hball
    linarith
  have hα_pos_mult : 1 ≤ fC.rootMultiplicity (antitoneDominantRoot (n + 1) a : ℂ) :=
    (rootMultiplicity_pos hfC_ne).mpr ((mem_roots hfC_ne).mp (Multiset.mem_toFinset.mp hα_mem))
  have hS_sub_erase : S.erase 1 ⊆ fC.roots.toFinset.erase (antitoneDominantRoot (n + 1) a : ℂ) := by
    intro z hz
    refine Finset.mem_erase.mpr ⟨fun heq ↦ hα_not_mem (heq ▸ hz), hS_sub hz⟩
  have hsub_all : fC.roots.toFinset.erase (antitoneDominantRoot (n + 1) a : ℂ) ⊆ S.erase 1 := by
    intro z hz
    by_contra hnot
    have hz_mem : z ∈ fC.roots.toFinset := Finset.mem_of_mem_erase hz
    have hz_ne_α : z ≠ (antitoneDominantRoot (n + 1) a : ℂ) := Finset.ne_of_mem_erase hz
    have hz_pos_mult : 1 ≤ fC.rootMultiplicity z :=
      (rootMultiplicity_pos hfC_ne).mpr ((mem_roots hfC_ne).mp (Multiset.mem_toFinset.mp hz_mem))
    have hdisj : Disjoint (S.erase 1) ({z, (antitoneDominantRoot (n + 1) a : ℂ)} : Finset ℂ) := by
      rw [Finset.disjoint_right]
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hle : ∑ w ∈ S.erase 1 ∪ {z, (antitoneDominantRoot (n + 1) a : ℂ)},
          fC.rootMultiplicity w ≤ ∑ w ∈ fC.roots.toFinset, fC.rootMultiplicity w := by
      refine Finset.sum_le_sum_of_subset fun w hw ↦ ?_
      rw [Finset.mem_union] at hw
      rcases hw with hw | hw
      · exact hS_sub hw
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
    rw [Finset.sum_union hdisj, Finset.sum_pair hz_ne_α, hball_sum] at hle
    omega
  have hS_eq : S.erase 1 = fC.roots.toFinset.erase (antitoneDominantRoot (n + 1) a : ℂ) :=
    Finset.Subset.antisymm hS_sub_erase hsub_all
  have hsplit_sum := Finset.add_sum_erase fC.roots.toFinset fC.rootMultiplicity hα_mem
  rw [hroots_sum, ← hS_eq, hball_sum] at hsplit_sum
  have hα_mult_eq : fC.rootMultiplicity (antitoneDominantRoot (n + 1) a : ℂ) = 1 := by omega
  refine ⟨fun z hz hzne ↦ ?_, hα_mult_eq⟩
  have hz' : z ∈ fC.roots.toFinset.erase (antitoneDominantRoot (n + 1) a : ℂ) :=
    Finset.mem_erase.mpr ⟨hzne, Multiset.mem_toFinset.mpr hz⟩
  exact ((hS_iff z).mp (Finset.mem_of_mem_erase (hsub_all hz'))).1

/-- **Wu–Zhang unit-disk theorem**: for `2 ≤ m`, nonincreasing positive `a : Fin m → ℝ` with
`1 < ∑ j, a j`, every complex root `z` of `(antitoneRecurrencePoly m a).map (algebraMap ℝ ℂ)`
other than `(antitoneDominantRoot m a : ℂ)` satisfies `‖z‖ < 1`. -/
theorem norm_lt_one_of_isRoot_antitoneRecurrencePoly {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha_anti : Antitone a) (ha_pos : 0 < a ⟨m - 1, by omega⟩) (ha_sum : 1 < ∑ j : Fin m, a j)
    {z : ℂ} (hz : ((antitoneRecurrencePoly m a).map (algebraMap ℝ ℂ)).IsRoot z)
    (hne : z ≠ (antitoneDominantRoot m a : ℂ)) :
    ‖z‖ < 1 := by
  let fC := (antitoneRecurrencePoly m a).map (algebraMap ℝ ℂ)
  have hfC_ne : fC ≠ 0 := by
    rw [show fC = antitoneRecurrencePoly m (fun j ↦ (a j : ℂ)) from
      map_antitoneRecurrencePoly _ _ _]
    exact antitoneRecurrencePoly_ne_zero m _
  have hz_mem : z ∈ fC.roots := (mem_roots hfC_ne).mpr hz
  have hα_gt : 1 < antitoneDominantRoot m a :=
    one_lt_antitoneDominantRoot hm ha_anti ha_pos ha_sum
  have hle_one : ‖z‖ ≤ 1 := by
    by_contra! hgt
    let R : ℝ := min ((1 + antitoneDominantRoot m a) / 2) ((1 + ‖z‖) / 2)
    have hR1 : 1 < R := lt_min (by linarith) (by linarith)
    have hRα : R < antitoneDominantRoot m a := (min_le_left _ _).trans_lt (by linarith)
    have hRz : R < ‖z‖ := (min_le_right _ _).trans_lt (by linarith)
    have hball :=
      (ball_root_count_antitoneRecurrencePoly hm ha_anti ha_pos ha_sum hR1 hRα).1 z hz_mem hne
    rw [mem_ball_zero_iff] at hball
    linarith
  rcases lt_or_eq_of_le hle_one with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
    let aC : Fin (n + 1) → ℂ := fun j ↦ (a j : ℂ)
    have hmap : fC = antitoneRecurrencePoly (n + 1) aC := map_antitoneRecurrencePoly _ _ _
    have hid := congrArg (eval z) (sub_one_mul_antitoneRecurrencePoly n aC)
    have hfz : (antitoneRecurrencePoly (n + 1) aC).eval z = 0 := by
      have hz' : fC.eval z = 0 := hz
      rwa [hmap] at hz'
    rw [eval_mul, hfz, mul_zero] at hid
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_finsetSum] at hid
    have hrel : (((a 0 + 1 : ℝ) : ℂ) - z) * z ^ (n + 1) =
        (∑ j : Fin n, ((a j.castSucc - a j.succ : ℝ) : ℂ) * z ^ (n - (j : ℕ))) +
          ((a (Fin.last n) : ℝ) : ℂ) := by
      have hid' : (0 : ℂ) =
          z ^ (n + 2) - ((a 0 + 1 : ℝ) : ℂ) * z ^ (n + 1) +
            ∑ j : Fin n, ((a j.castSucc - a j.succ : ℝ) : ℂ) * z ^ (n - (j : ℕ)) +
            ((a (Fin.last n) : ℝ) : ℂ) := by
        simpa only [aC, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sub] using hid
      have hpow : z ^ (n + 2) = z * z ^ (n + 1) := pow_succ' z (n + 1)
      linear_combination hid' + hpow
    have hnorm_lhs : ‖(((a 0 + 1 : ℝ) : ℂ) - z) * z ^ (n + 1)‖ =
        ‖((a 0 + 1 : ℝ) : ℂ) - z‖ := by
      rw [norm_mul, norm_pow, heq, one_pow, mul_one]
    have hnorm_rhs :
        ‖(∑ j : Fin n, ((a j.castSucc - a j.succ : ℝ) : ℂ) * z ^ (n - (j : ℕ))) +
            ((a (Fin.last n) : ℝ) : ℂ)‖ ≤ a 0 := by
      have htri1 :
          ‖(∑ j : Fin n, ((a j.castSucc - a j.succ : ℝ) : ℂ) * z ^ (n - (j : ℕ))) +
              ((a (Fin.last n) : ℝ) : ℂ)‖ ≤
            (∑ j : Fin n, ‖((a j.castSucc - a j.succ : ℝ) : ℂ) * z ^ (n - (j : ℕ))‖) +
              ‖((a (Fin.last n) : ℝ) : ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
      have hsum_eq :
          (∑ j : Fin n, ‖((a j.castSucc - a j.succ : ℝ) : ℂ) * z ^ (n - (j : ℕ))‖) =
            ∑ j : Fin n, (a j.castSucc - a j.succ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, norm_pow, heq, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (ha_anti (Fin.castSucc_le_succ j)))]
      have hlast_eq : ‖((a (Fin.last n) : ℝ) : ℂ)‖ = a (Fin.last n) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
        have hlast : a (Fin.last n) = a ⟨(n + 1) - 1, by omega⟩ := rfl
        rw [hlast]; exact ha_pos
      have htel : (∑ j : Fin n, (a j.castSucc - a j.succ)) + a (Fin.last n) = a 0 := by
        have h1 : ∑ j : Fin (n + 1), a j = (∑ j : Fin n, a j.castSucc) + a (Fin.last n) :=
          Fin.sum_univ_castSucc a
        have h2 : ∑ j : Fin (n + 1), a j = a 0 + ∑ j : Fin n, a j.succ :=
          Fin.sum_univ_succ a
        rw [Finset.sum_sub_distrib]
        linarith
      linarith [htri1, hsum_eq, hlast_eq, htel]
    have hle_a0 : ‖((a 0 + 1 : ℝ) : ℂ) - z‖ ≤ a 0 := by
      rw [← hnorm_lhs, hrel]
      exact hnorm_rhs
    have ha0_pos : 0 < a 0 := a_pos_of_antitone_lt ha_anti ha_pos 0
    have hsq : ‖((a 0 + 1 : ℝ) : ℂ) - z‖ ^ 2 ≤ (a 0) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle_a0 2
    have hz_normSq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h1 : Complex.normSq z = 1 := by
        rw [Complex.normSq_eq_norm_sq, heq, one_pow]
      rwa [Complex.normSq_apply, ← sq, ← sq] at h1
    have hdiff_sq : ‖((a 0 + 1 : ℝ) : ℂ) - z‖ ^ 2 = (a 0 + 1 - z.re) ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    rw [hdiff_sq] at hsq
    have hz_re : 1 ≤ z.re := by nlinarith
    have hz_im : z.im = 0 := by nlinarith
    have hz1 : z = 1 := by
      have : z.re = 1 := by nlinarith
      exact Complex.ext this hz_im
    rw [hz1] at hz
    have hev1 : fC.eval 1 = ((1 - ∑ j : Fin (n + 1), a j : ℝ) : ℂ) := by
      rw [hmap, eval_one_antitoneRecurrencePoly]
      push_cast
      rfl
    rw [IsRoot.def, hev1, Complex.ofReal_eq_zero] at hz
    linarith

/-- Under the Wu–Zhang hypotheses, `(antitoneDominantRoot m a : ℂ)` is a simple root
(`rootMultiplicity = 1`) of `(antitoneRecurrencePoly m a).map (algebraMap ℝ ℂ)`. -/
theorem rootMultiplicity_antitoneDominantRoot_eq_one {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha_anti : Antitone a) (ha_pos : 0 < a ⟨m - 1, by omega⟩) (ha_sum : 1 < ∑ j : Fin m, a j) :
    ((antitoneRecurrencePoly m a).map (algebraMap ℝ ℂ)).rootMultiplicity
      (antitoneDominantRoot m a : ℂ) = 1 := by
  have hα_gt : 1 < antitoneDominantRoot m a :=
    one_lt_antitoneDominantRoot hm ha_anti ha_pos ha_sum
  exact (ball_root_count_antitoneRecurrencePoly hm ha_anti ha_pos ha_sum
    (R := (1 + antitoneDominantRoot m a) / 2) (by linarith) (by linarith)).2

/-- Under the Wu–Zhang hypotheses, `(antitoneRecurrencePoly m a).map (algebraMap ℝ ℂ)` has
`(antitoneDominantRoot m a : ℂ)` as its unique simple dominant root
(`Polynomial.IsUniqueSimpleDominantRoot`). -/
theorem isUniqueSimpleDominantRoot_antitoneRecurrencePoly {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha_anti : Antitone a) (ha_pos : 0 < a ⟨m - 1, by omega⟩) (ha_sum : 1 < ∑ j : Fin m, a j) :
    ((antitoneRecurrencePoly m a).map (algebraMap ℝ ℂ)).IsUniqueSimpleDominantRoot
      (antitoneDominantRoot m a : ℂ) := by
  let fC := (antitoneRecurrencePoly m a).map (algebraMap ℝ ℂ)
  have hfC_ne : fC ≠ 0 := by
    rw [show fC = antitoneRecurrencePoly m (fun j ↦ (a j : ℂ)) from
      map_antitoneRecurrencePoly _ _ _]
    exact antitoneRecurrencePoly_ne_zero m _
  rw [isUniqueSimpleDominantRoot_iff]
  refine ⟨hfC_ne, rootMultiplicity_antitoneDominantRoot_eq_one hm ha_anti ha_pos ha_sum,
    fun w hw hne ↦ ?_⟩
  have hw_root : fC.IsRoot w := by
    rw [mem_rootSet_of_ne hfC_ne, aeval_def, Algebra.algebraMap_self, eval₂_id] at hw
    exact hw
  have hlt1 := norm_lt_one_of_isRoot_antitoneRecurrencePoly hm ha_anti ha_pos ha_sum hw_root hne
  have hα_gt := one_lt_antitoneDominantRoot hm ha_anti ha_pos ha_sum
  have hnorm_α : ‖(antitoneDominantRoot m a : ℂ)‖ = antitoneDominantRoot m a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hα_gt)]
  linarith

end RoucheUnitDisk

section WuZhangInteger

private lemma int_cast_wuZhang_hyps {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℤ}
    (ha_anti : Antitone a) (ha_one : 1 ≤ a ⟨m - 1, by omega⟩) :
    let aR : Fin m → ℝ := fun j ↦ (a j : ℝ)
    Antitone aR ∧ 0 < aR ⟨m - 1, by omega⟩ ∧ 1 < ∑ j : Fin m, aR j := by
  let aR : Fin m → ℝ := fun j ↦ (a j : ℝ)
  have haR_anti : Antitone aR := fun i j hij ↦ Int.cast_le.mpr (ha_anti hij)
  have haR_one : 1 ≤ aR ⟨m - 1, by omega⟩ := by
    simpa only [aR, Int.cast_one] using Int.cast_le (R := ℝ).mpr ha_one
  exact ⟨haR_anti, zero_lt_one.trans_le haR_one,
    one_lt_sum_of_antitone_of_one_le hm haR_anti haR_one⟩

/-- **Wu–Zhang (2013) dominant-root theorem for integer coefficients**: for `2 ≤ m` and integer
coefficients `a₀ ≥ a₁ ≥ ⋯ ≥ a_{m-1} ≥ 1`, `antitoneRecurrencePoly m a` has a unique positive real
root `α`, and `(a 0 : ℝ) < α < (a 0 : ℝ) + 1`. -/
theorem existsUnique_pos_isRoot_antitoneRecurrencePoly_int {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℤ}
    (ha_anti : Antitone a) (ha_one : 1 ≤ a ⟨m - 1, by omega⟩) :
    (∃! α : ℝ, 0 < α ∧ ((antitoneRecurrencePoly m a).map (algebraMap ℤ ℝ)).IsRoot α) ∧
      (a ⟨0, by omega⟩ : ℝ) < antitoneDominantRoot m (fun j ↦ (a j : ℝ)) ∧
      antitoneDominantRoot m (fun j ↦ (a j : ℝ)) < (a ⟨0, by omega⟩ : ℝ) + 1 := by
  let aR : Fin m → ℝ := fun j ↦ (a j : ℝ)
  obtain ⟨haR_anti, haR_pos, haR_sum⟩ := int_cast_wuZhang_hyps hm ha_anti ha_one
  have hmap : (antitoneRecurrencePoly m a).map (algebraMap ℤ ℝ) = antitoneRecurrencePoly m aR :=
    map_antitoneRecurrencePoly _ _ _
  rw [hmap]
  exact ⟨existsUnique_pos_isRoot_antitoneRecurrencePoly hm haR_anti haR_pos haR_sum,
    lt_antitoneDominantRoot hm haR_anti haR_pos haR_sum,
    antitoneDominantRoot_lt_add_one hm haR_anti haR_pos haR_sum⟩

/-- Every complex root `z ≠ (antitoneDominantRoot m (fun j ↦ (a j : ℝ)) : ℂ)` of an integer
Wu–Zhang polynomial lies strictly inside the open unit disk (`‖z‖ < 1`). -/
theorem norm_lt_one_of_isRoot_antitoneRecurrencePoly_int {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℤ}
    (ha_anti : Antitone a) (ha_one : 1 ≤ a ⟨m - 1, by omega⟩) {z : ℂ}
    (hz : ((antitoneRecurrencePoly m a).map (algebraMap ℤ ℂ)).IsRoot z)
    (hne : z ≠ (antitoneDominantRoot m (fun j ↦ (a j : ℝ)) : ℂ)) :
    ‖z‖ < 1 := by
  let aR : Fin m → ℝ := fun j ↦ (a j : ℝ)
  obtain ⟨haR_anti, haR_pos, haR_sum⟩ := int_cast_wuZhang_hyps hm ha_anti ha_one
  have hmap : (antitoneRecurrencePoly m a).map (algebraMap ℤ ℂ) =
      (antitoneRecurrencePoly m aR).map (algebraMap ℝ ℂ) := by
    rw [map_antitoneRecurrencePoly, map_antitoneRecurrencePoly]
    rfl
  rw [hmap] at hz
  exact norm_lt_one_of_isRoot_antitoneRecurrencePoly hm haR_anti haR_pos haR_sum hz hne

/-- **Pisot property for Wu–Zhang dominant roots**: for `2 ≤ m` and integer coefficients
`a₀ ≥ a₁ ≥ ⋯ ≥ a_{m-1} ≥ 1`, the dominant real root
`Polynomial.antitoneDominantRoot m (fun j ↦ (a j : ℝ))` is a Pisot number (`TauCeti.IsPisot`). -/
theorem isPisot_antitoneDominantRoot_int {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℤ}
    (ha_anti : Antitone a) (ha_one : 1 ≤ a ⟨m - 1, by omega⟩) :
    TauCeti.IsPisot (antitoneDominantRoot m (fun j ↦ (a j : ℝ))) := by
  let aR : Fin m → ℝ := fun j ↦ (a j : ℝ)
  obtain ⟨haR_anti, haR_pos, haR_sum⟩ := int_cast_wuZhang_hyps hm ha_anti ha_one
  let P : ℤ[X] := antitoneRecurrencePoly m a
  have hP_mon : P.Monic := monic_antitoneRecurrencePoly m a
  have hα_root : aeval (antitoneDominantRoot m aR) P = 0 := by
    rw [aeval_def, ← eval_map, map_antitoneRecurrencePoly]
    exact isRoot_antitoneDominantRoot hm haR_anti haR_pos haR_sum
  have hα_gt : 1 < antitoneDominantRoot m aR :=
    one_lt_antitoneDominantRoot hm haR_anti haR_pos haR_sum
  refine TauCeti.IsPisot.of_monic hP_mon hα_root hα_gt fun z hz hne ↦ ?_
  have hP_ne : P.map (algebraMap ℤ ℂ) ≠ 0 := (hP_mon.map _).ne_zero
  rw [aroots_def, mem_roots hP_ne] at hz
  exact norm_lt_one_of_isRoot_antitoneRecurrencePoly_int hm ha_anti ha_one hz hne

end WuZhangInteger

section Witnesses

/-- Positive witness: for `m = 2` and `a = ![1, 1]` (Fibonacci polynomial `X ^ 2 - X - 1`),
the Wu–Zhang dominant root equals `Real.goldenRatio`, which is a Pisot number with
`1 < φ < 2`. -/
theorem antitoneDominantRoot_fib_eq_goldenRatio :
    antitoneDominantRoot 2 ![1, 1] = Real.goldenRatio ∧
      TauCeti.IsPisot (antitoneDominantRoot 2 ![1, 1]) := by
  let a : Fin 2 → ℤ := ![1, 1]
  let aR : Fin 2 → ℝ := fun j ↦ (a j : ℝ)
  have ha_anti : Antitone a := fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp [a]
  have ha_one : 1 ≤ a ⟨2 - 1, by omega⟩ := by simp [a]
  have haR_anti : Antitone aR := fun i j hij ↦ Int.cast_le.mpr (ha_anti hij)
  have haR_pos : 0 < aR ⟨2 - 1, by omega⟩ := by simp [aR, a]
  have haR_sum : 1 < ∑ j : Fin 2, aR j := by
    simp [aR, a, Fin.sum_univ_two]
  have hφ_root : (antitoneRecurrencePoly 2 aR).IsRoot Real.goldenRatio := by
    rw [IsRoot.def, eval_antitoneRecurrencePoly, Fin.sum_univ_two]
    simp only [aR, a, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_one, one_mul]
    norm_num
  have heq : Real.goldenRatio = antitoneDominantRoot 2 aR :=
    antitoneDominantRoot_unique (by decide) haR_anti haR_pos haR_sum Real.goldenRatio_pos hφ_root
  have haR_eq : aR = ![1, 1] := by
    ext i; fin_cases i <;> simp [aR, a]
  refine ⟨haR_eq ▸ heq.symm, ?_⟩
  exact haR_eq ▸ isPisot_antitoneDominantRoot_int (by decide) ha_anti ha_one

/-- Sharpness witness for `1 < ∑ j, a j`: for `m = 2` and `a = ![1/2, 1/2]`, `Antitone a` and
`0 < a 1` hold, yet `∑ j, a j = 1` gives `IsRoot 1` and `antitoneDominantRoot 2 ![1/2, 1/2] = 0`.
-/
theorem not_lt_antitoneDominantRoot_half_half :
    let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    Antitone a ∧ 0 < a ⟨1, by decide⟩ ∧ (antitoneRecurrencePoly 2 a).IsRoot 1 ∧
      antitoneDominantRoot 2 a = 0 := by
  dsimp only
  let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have ha_anti : Antitone a := fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp [a]
  have ha_pos : 0 < a ⟨1, by decide⟩ := by simp [a]
  have hroot1 : (antitoneRecurrencePoly 2 a).IsRoot 1 := by
    rw [IsRoot.def, eval_one_antitoneRecurrencePoly, Fin.sum_univ_two]
    norm_num [a]
  have hnot : ¬ ∃ (_ : 2 ≤ 2), Antitone a ∧ 0 < a ⟨2 - 1, by decide⟩ ∧ 1 < ∑ j : Fin 2, a j := by
    rintro ⟨-, -, -, hsum⟩
    rw [Fin.sum_univ_two] at hsum
    norm_num [a] at hsum
  exact ⟨ha_anti, ha_pos, hroot1, antitoneDominantRoot_of_not hnot⟩

/-- Sharpness witness for positivity `0 < a (m - 1)`: for `m = 2` and `a = ![1, -1]`,
`Antitone a` holds and `X ^ 2 - X + 1` has no real roots and has complex roots on the unit circle
`‖z‖ = 1`. -/
theorem not_exists_pos_isRoot_one_neg_one :
    let a : Fin 2 → ℝ := ![1, -1]
    Antitone a ∧ (∀ x : ℝ, ¬ (antitoneRecurrencePoly 2 a).IsRoot x) ∧
      ∃ z : ℂ, ((antitoneRecurrencePoly 2 a).map (algebraMap ℝ ℂ)).IsRoot z ∧ ‖z‖ = 1 := by
  dsimp only
  let a : Fin 2 → ℝ := ![1, -1]
  have ha_anti : Antitone a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  have hno : ∀ x : ℝ, ¬ (antitoneRecurrencePoly 2 a).IsRoot x := fun x hx ↦ by
    rw [IsRoot.def, eval_antitoneRecurrencePoly, Fin.sum_univ_two] at hx
    simp only [a, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul] at hx
    norm_num at hx
    nlinarith [sq_nonneg (x - 1 / 2)]
  let z : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
  have hz_root : ((antitoneRecurrencePoly 2 a).map (algebraMap ℝ ℂ)).IsRoot z := by
    rw [IsRoot.def, map_antitoneRecurrencePoly, eval_antitoneRecurrencePoly, Fin.sum_univ_two]
    simp only [a, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    rw [sq]
    apply Complex.ext
    · simp only [z, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.one_re,
        Complex.zero_re]
      norm_num
      linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · simp only [z, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.one_im,
        Complex.zero_im]
      norm_num
      ring
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [z]
      norm_num
      linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [norm_nonneg z]
  exact ⟨ha_anti, hno, z, hz_root, hz_norm⟩

end Witnesses

end Polynomial
