/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Portmanteau
import PaperLib.MeasureTheory.OptimalTransport.SmoothCostDisplacement
import PaperLib.MeasureTheory.OptimalTransport.StrictlyConvexCost
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Stability

/-!
# Smooth Approximation & Exhaustion for Power-Cost Displacement Density Bounds

This module completes the standard-Lean-axioms proof of the Gangbo–McCann–Ohta–Villani
displacement interpolation density bound for $\ell_q^r$ power costs ($1 \le p$, $1 < q < \infty$,
$1 < r$) on $\mathbb{R}^p$:

1. **Strict convexity of $\ell_q^p$ and smooth strongly convex approximation**: proves
   `StrictConvexOn` for $z \mapsto \|z\|_q^r$, constructs $C^2$ strongly convex upper
   approximations $h_\varepsilon(z) = (\varepsilon^q + \sum_i (z_i^2 + \varepsilon^2)^{q/2})^{r/q}
   + \varepsilon \|z\|_2^2$, and passes to the weak limit on compact supports via stability,
   uniqueness of optimal plans, the Portmanteau theorem, and outer regularity of Lebesgue measure.
2. **Unbounded-support exhaustion**: restricts a global optimal coupling of finite $W_{q,r}^r$ cost
   to compact product balls $B_k \times B_k$, glues the compact-support optimal transport maps into
   a global measurable optimal transport map $T$, and passes to the monotone limit for the
   displacement interpolation density bound.

## References

* W. Gangbo and R. J. McCann, *The geometry of optimal transportation*, Acta Math. **177** (1996),
  no. 2, 113–161, Theorems 1.2 and 4.4, doi:10.1007/BF02392620.
* S. Ohta, *Finsler interpolation inequalities*, Calc. Var. Partial Differential Equations **36**
  (2009), no. 2, 211–249, Theorem 1.1.
* C. Villani, *Optimal Transport: Old and New*, Springer (2008), Theorems 10.28 and 17.15.
* Edgar Dobriban, *Solving a Research Problem in Mathematical Statistics with AI Assistance*,
  arXiv:2511.18828 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Strict Convexity & Smooth Strongly Convex Approximation of `‖·‖_q^r` -/

section SmoothApproximation

/-- For `1 < q < ∞`, `PiLp q (fun _ : Fin p ↦ ℝ)` is a strictly convex normed space. -/
private lemma strictConvexSpace_piLp_fin {p : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq1 : 1 < q) (hq_top : q ≠ ∞) :
    StrictConvexSpace ℝ (PiLp q (fun _ : Fin p ↦ ℝ)) := by
  have hq0_gt : 1 < q.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).2 hq1
    simpa using this
  have hq0_pos : 0 < q.toReal := zero_lt_one.trans hq0_gt
  refine StrictConvexSpace.of_norm_add_ne_two fun x y hx hy hne ↦ ?_
  have hsum_eq : ∀ u : PiLp q (fun _ : Fin p ↦ ℝ), ‖u‖ = 1 →
      ∑ i : Fin p, ‖u i‖ ^ q.toReal = 1 := fun u hu ↦ by
    have hn := PiLp.norm_eq_sum hq0_pos u
    rw [hu] at hn
    have hnn : 0 ≤ ∑ i : Fin p, ‖u i‖ ^ q.toReal :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hpow := congrArg (fun t : ℝ ↦ t ^ q.toReal) hn.symm
    rw [← Real.rpow_mul hnn, one_div_mul_cancel hq0_pos.ne', Real.rpow_one, Real.one_rpow] at hpow
    exact hpow
  have hx_sum : ∑ i : Fin p, ‖x i‖ ^ q.toReal = 1 := hsum_eq x hx
  have hy_sum : ∑ i : Fin p, ‖y i‖ ^ q.toReal = 1 := hsum_eq y hy
  have hex : ∃ i : Fin p, x i ≠ y i := by
    by_contra hall
    push Not at hall
    exact hne (PiLp.ext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hsc := TauCeti.strictConvexOn_norm_rpow (E := ℝ) hq0_gt
  have hle_i : ∀ i : Fin p,
      ‖((1 / 2 : ℝ) • (x + y)) i‖ ^ q.toReal ≤
        (1 / 2 : ℝ) * ‖x i‖ ^ q.toReal + (1 / 2 : ℝ) * ‖y i‖ ^ q.toReal := fun i ↦ by
    have h1 := hsc.convexOn.2 (mem_univ (x i)) (mem_univ (y i)) (by positivity) (by positivity)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simpa only [PiLp.smul_apply, PiLp.add_apply, smul_add, smul_eq_mul] using h1
  have hlt_i₀ :
      ‖((1 / 2 : ℝ) • (x + y)) i₀‖ ^ q.toReal <
        (1 / 2 : ℝ) * ‖x i₀‖ ^ q.toReal + (1 / 2 : ℝ) * ‖y i₀‖ ^ q.toReal := by
    have h1 := hsc.2 (mem_univ (x i₀)) (mem_univ (y i₀)) hi₀ (by positivity) (by positivity)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simpa only [PiLp.smul_apply, PiLp.add_apply, smul_add, smul_eq_mul] using h1
  have hsum_lt : ∑ i : Fin p, ‖((1 / 2 : ℝ) • (x + y)) i‖ ^ q.toReal < 1 := by
    calc ∑ i : Fin p, ‖((1 / 2 : ℝ) • (x + y)) i‖ ^ q.toReal
        < ∑ i : Fin p, ((1 / 2 : ℝ) * ‖x i‖ ^ q.toReal + (1 / 2 : ℝ) * ‖y i‖ ^ q.toReal) :=
          Finset.sum_lt_sum (fun i _ ↦ hle_i i) ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩
      _ = (1 / 2 : ℝ) * (∑ i : Fin p, ‖x i‖ ^ q.toReal) +
          (1 / 2 : ℝ) * (∑ i : Fin p, ‖y i‖ ^ q.toReal) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 1 := by rw [hx_sum, hy_sum]; ring
  have hnorm_lt : ‖(1 / 2 : ℝ) • (x + y)‖ < 1 := by
    rw [PiLp.norm_eq_sum hq0_pos]
    have hnn : 0 ≤ ∑ i : Fin p, ‖((1 / 2 : ℝ) • (x + y)) i‖ ^ q.toReal :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    calc (∑ i : Fin p, ‖((1 / 2 : ℝ) • (x + y)) i‖ ^ q.toReal) ^ (1 / q.toReal)
        < 1 ^ (1 / q.toReal) := Real.rpow_lt_rpow hnn hsum_lt (by positivity)
      _ = 1 := Real.one_rpow _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hnorm_lt
  linarith

/-- For `1 < q < ∞` and `1 < r`, the power cost `z ↦ ‖WithLp.toLp q (WithLp.ofLp z)‖ ^ r` is
strictly convex on `EuclideanSpace ℝ (Fin p)`. -/
private lemma strictConvexOn_powerCost {p : ℕ} {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {r : ℝ} (hr : 1 < r) :
    StrictConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin p) ↦
      ‖WithLp.toLp q (WithLp.ofLp z)‖ ^ r) := by
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  have : StrictConvexSpace ℝ (PiLp q (fun _ : Fin p ↦ ℝ)) := strictConvexSpace_piLp_fin hq1 hq_top
  have hsc := TauCeti.strictConvexOn_norm_rpow (E := PiLp q (fun _ : Fin p ↦ ℝ)) hr
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hne : WithLp.toLp q (WithLp.ofLp x) ≠ WithLp.toLp q (WithLp.ofLp y) := fun h ↦
    hxy (by
      have h1 := congrArg WithLp.ofLp h
      exact (WithLp.ofLp_injective 2) h1)
  have hs := hsc.2 (mem_univ _) (mem_univ _) hne ha hb hab
  have hlin : WithLp.toLp q (WithLp.ofLp (a • x + b • y)) =
      a • WithLp.toLp q (WithLp.ofLp x) + b • WithLp.toLp q (WithLp.ofLp y) := by
    ext i; rfl
  simpa only [hlin] using hs

/-- Smooth convex approximation of `z ↦ ‖z‖_q^r` before adding the quadratic regularization. -/
private def powerCostBase {p : ℕ} (q₀ r ε : ℝ) (z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (ε ^ q₀ + ∑ i : Fin p, ((z i) ^ 2 + ε ^ 2) ^ (q₀ / 2)) ^ (r / q₀)

/-- Smooth `(2 * ε)`-strongly convex upper approximation of `z ↦ ‖z‖_q^r`. -/
private def powerCostApprox {p : ℕ} (q₀ r ε : ℝ) (z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  powerCostBase q₀ r ε z + ε * ‖z‖ ^ 2

private lemma powerCost_le_powerCostBase {p : ℕ} {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {r ε : ℝ} (hr : 1 < r) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin p)) :
    ‖WithLp.toLp q (WithLp.ofLp z)‖ ^ r ≤ powerCostBase q.toReal r ε z := by
  have hq0_gt : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).2 hq1
  have hq0_pos : 0 < q.toReal := zero_lt_one.trans hq0_gt
  have hr_pos : 0 < r := zero_lt_one.trans hr
  rw [PiLp.norm_eq_sum hq0_pos]
  have hsum_nn : 0 ≤ ∑ i : Fin p, ‖(WithLp.toLp q (WithLp.ofLp z)) i‖ ^ q.toReal :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_mul hsum_nn, one_div_mul_eq_div]
  dsimp only [powerCostBase]
  refine Real.rpow_le_rpow hsum_nn ?_ (by positivity)
  calc ∑ i : Fin p, ‖(WithLp.toLp q (WithLp.ofLp z)) i‖ ^ q.toReal
      ≤ ∑ i : Fin p, ((z i) ^ 2 + ε ^ 2) ^ (q.toReal / 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hsq : ‖(WithLp.toLp q (WithLp.ofLp z)) i‖ ^ q.toReal =
            ((z i) ^ 2) ^ (q.toReal / 2) := by
          have h1 : ‖(WithLp.toLp q (WithLp.ofLp z)) i‖ = |z i| := rfl
          rw [h1, ← Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow, ← Real.rpow_mul (sq_nonneg _)]
          ring_nf
        rw [hsq]
        exact Real.rpow_le_rpow (sq_nonneg _) (by linarith [sq_nonneg ε]) (by positivity)
    _ ≤ ε ^ q.toReal + ∑ i : Fin p, ((z i) ^ 2 + ε ^ 2) ^ (q.toReal / 2) := by
        linarith [Real.rpow_nonneg hε.le q.toReal]

private lemma powerCost_le_powerCostApprox {p : ℕ} {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {r ε : ℝ} (hr : 1 < r) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin p)) :
    ‖WithLp.toLp q (WithLp.ofLp z)‖ ^ r ≤ powerCostApprox q.toReal r ε z :=
  (powerCost_le_powerCostBase hq1 hq_top hr hε z).trans
    (le_add_of_nonneg_right (mul_nonneg hε.le (sq_nonneg _)))

private lemma powerCostApprox_nonneg {p : ℕ} {q₀ r ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin p)) : 0 ≤ powerCostApprox q₀ r ε z := by
  dsimp only [powerCostApprox, powerCostBase]
  have h1 : 0 ≤ ε ^ q₀ + ∑ i : Fin p, ((z i) ^ 2 + ε ^ 2) ^ (q₀ / 2) :=
    add_nonneg (Real.rpow_nonneg hε.le _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
  exact add_nonneg (Real.rpow_nonneg h1 _) (by positivity)

private lemma contDiff_powerCostApprox {p : ℕ} {q₀ r ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (powerCostApprox (p := p) q₀ r ε) := by
  have hterm : ∀ i : Fin p,
      ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin p) ↦ ((z i) ^ 2 + ε ^ 2) ^ (q₀ / 2)) := fun i ↦ by
    have hcoord : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin p) ↦ z i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin p) i).contDiff
    have hbase : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin p) ↦ (z i) ^ 2 + ε ^ 2) :=
      (hcoord.pow 2).add contDiff_const
    exact hbase.rpow_const_of_ne fun z ↦ by positivity
  have hsum : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin p) ↦
      ε ^ q₀ + ∑ i : Fin p, ((z i) ^ 2 + ε ^ 2) ^ (q₀ / 2)) :=
    contDiff_const.add (ContDiff.sum fun i _ ↦ hterm i)
  have hbase_c2 : ContDiff ℝ 2 (powerCostBase (p := p) q₀ r ε) :=
    hsum.rpow_const_of_ne fun z ↦ by
      have h1 : 0 < ε ^ q₀ := Real.rpow_pos_of_pos hε q₀
      have h2 : 0 ≤ ∑ i : Fin p, ((z i) ^ 2 + ε ^ 2) ^ (q₀ / 2) :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
      linarith
  have hquad : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin p) ↦ ε * ‖z‖ ^ 2) := by
    have hsq : (fun z : EuclideanSpace ℝ (Fin p) ↦ ‖z‖ ^ 2) = fun z ↦ inner ℝ z z :=
      funext fun z ↦ (real_inner_self_eq_norm_sq z).symm
    rw [show (fun z : EuclideanSpace ℝ (Fin p) ↦ ε * ‖z‖ ^ 2) =
      fun z ↦ ε * inner ℝ z z by ext z; rw [real_inner_self_eq_norm_sq]]
    exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
  exact hbase_c2.add hquad

/-- `powerCostBase q.toReal r ε` is convex on `Set.univ`, so `powerCostApprox q.toReal r ε` is
`(2 * ε)`-strongly convex. -/
private lemma convexOn_powerCostBase {p : ℕ} {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {r ε : ℝ} (hr : 1 < r) (hε : 0 < ε) :
    ConvexOn ℝ univ (powerCostBase (p := p) q.toReal r ε) := by
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  have hq0_gt : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).2 hq1
  have hq0_pos : 0 < q.toReal := zero_lt_one.trans hq0_gt
  let g : EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦
    (ε ^ q.toReal + ∑ i : Fin p, ((z i) ^ 2 + ε ^ 2) ^ (q.toReal / 2)) ^ (1 / q.toReal)
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦
    Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hε.le _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)) _
  have hbase_eq : ∀ z, powerCostBase q.toReal r ε z = (g z) ^ r := fun z ↦ by
    dsimp only [powerCostBase, g]
    have hnn : 0 ≤ ε ^ q.toReal + ∑ i : Fin p, ((z i) ^ 2 + ε ^ 2) ^ (q.toReal / 2) :=
      add_nonneg (Real.rpow_nonneg hε.le _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
    rw [← Real.rpow_mul hnn, one_div_mul_eq_div]
  have hg_conv : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    let emb : EuclideanSpace ℝ (Fin p) → PiLp q (fun _ : Option (Fin p) ↦ ℝ) := fun z ↦
      WithLp.toLp q fun o : Option (Fin p) ↦ match o with
        | none => ε
        | some i => Real.sqrt ((z i) ^ 2 + ε ^ 2)
    have hemb_norm : ∀ z, ‖emb z‖ = g z := fun z ↦ by
      rw [PiLp.norm_eq_sum hq0_pos, Fintype.sum_option]
      dsimp only [emb, g]
      congr 1
      congr 1
      · simp [Real.norm_of_nonneg hε.le]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsqrt_nn : 0 ≤ Real.sqrt ((z i) ^ 2 + ε ^ 2) := Real.sqrt_nonneg _
        change ‖Real.sqrt ((z i) ^ 2 + ε ^ 2)‖ ^ q.toReal = _
        rw [Real.norm_of_nonneg hsqrt_nn, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (by positivity : 0 ≤ (z i) ^ 2 + ε ^ 2)]
        ring_nf
    have hcoord_le : ∀ o : Option (Fin p),
        0 ≤ (emb (a • x + b • y)) o ∧
          (emb (a • x + b • y)) o ≤ (a • emb x + b • emb y) o := fun o ↦ by
      cases o with
      | none =>
        refine ⟨hε.le, ?_⟩
        change ε ≤ a * ε + b * ε
        nlinarith
      | some i =>
        refine ⟨Real.sqrt_nonneg _, ?_⟩
        change Real.sqrt (((a • x + b • y) i) ^ 2 + ε ^ 2) ≤
          a * Real.sqrt ((x i) ^ 2 + ε ^ 2) + b * Real.sqrt ((y i) ^ 2 + ε ^ 2)
        have hcomb : (a • x + b • y) i = a * x i + b * y i := rfl
        rw [hcomb]
        have hrhs_nn : 0 ≤ a * Real.sqrt ((x i) ^ 2 + ε ^ 2) + b * Real.sqrt ((y i) ^ 2 + ε ^ 2) :=
          by positivity
        rw [← Real.sqrt_sq hrhs_nn]
        refine Real.sqrt_le_sqrt ?_
        have hcs : x i * y i + ε ^ 2 ≤
            Real.sqrt ((x i) ^ 2 + ε ^ 2) * Real.sqrt ((y i) ^ 2 + ε ^ 2) := by
          rw [← Real.sqrt_mul (by positivity)]
          by_cases hneg : x i * y i + ε ^ 2 ≤ 0
          · exact hneg.trans (Real.sqrt_nonneg _)
          · push Not at hneg
            rw [← Real.sqrt_sq hneg.le]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x i * ε - y i * ε)])
        have hsq1 : Real.sqrt ((x i) ^ 2 + ε ^ 2) ^ 2 = (x i) ^ 2 + ε ^ 2 :=
          Real.sq_sqrt (by positivity)
        have hsq2 : Real.sqrt ((y i) ^ 2 + ε ^ 2) ^ 2 = (y i) ^ 2 + ε ^ 2 :=
          Real.sq_sqrt (by positivity)
        have hexp : (a * Real.sqrt ((x i) ^ 2 + ε ^ 2) + b * Real.sqrt ((y i) ^ 2 + ε ^ 2)) ^ 2 =
            a ^ 2 * ((x i) ^ 2 + ε ^ 2) + b ^ 2 * ((y i) ^ 2 + ε ^ 2) +
              2 * (a * b) * (Real.sqrt ((x i) ^ 2 + ε ^ 2) * Real.sqrt ((y i) ^ 2 + ε ^ 2)) := by
          calc (a * Real.sqrt ((x i) ^ 2 + ε ^ 2) + b * Real.sqrt ((y i) ^ 2 + ε ^ 2)) ^ 2
              = a ^ 2 * Real.sqrt ((x i) ^ 2 + ε ^ 2) ^ 2 +
                  b ^ 2 * Real.sqrt ((y i) ^ 2 + ε ^ 2) ^ 2 +
                  2 * (a * b) * (Real.sqrt ((x i) ^ 2 + ε ^ 2) * Real.sqrt ((y i) ^ 2 + ε ^ 2)) :=
                by ring
            _ = _ := by rw [hsq1, hsq2]
        have heps : ε ^ 2 = (a + b) ^ 2 * ε ^ 2 := by rw [hab]; ring
        rw [hexp]
        nlinarith [mul_nonneg ha hb]
    have hnorm_le : ‖emb (a • x + b • y)‖ ≤ ‖a • emb x + b • emb y‖ := by
      rw [PiLp.norm_eq_sum hq0_pos, PiLp.norm_eq_sum hq0_pos]
      refine Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.sum_le_sum fun o _ ↦ ?_) (by positivity)
      have ho := hcoord_le o
      rw [Real.norm_of_nonneg ho.1, Real.norm_of_nonneg (ho.1.trans ho.2)]
      exact Real.rpow_le_rpow ho.1 ho.2 hq0_pos.le
    calc g (a • x + b • y)
        = ‖emb (a • x + b • y)‖ := (hemb_norm _).symm
      _ ≤ ‖a • emb x + b • emb y‖ := hnorm_le
      _ ≤ ‖a • emb x‖ + ‖b • emb y‖ := norm_add_le _ _
      _ = a * g x + b * g y := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
            hemb_norm, hemb_norm]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, hbase_eq]
  have h1 : g (a • x + b • y) ≤ a * g x + b * g y := by
    simpa only [smul_eq_mul] using hg_conv.2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 := (convexOn_rpow hr.le).2 (hg_nn x) (hg_nn y) ha hb hab
  simp only [smul_eq_mul] at h2
  exact (Real.rpow_le_rpow (hg_nn _) h1 (zero_lt_one.trans hr).le).trans h2

/-- Pointwise convergence `powerCostApprox q.toReal r (1 / (n + 1)) z → ‖z‖_q^r`. -/
private lemma tendsto_powerCostApprox {p : ℕ} {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {r : ℝ} (hr : 1 < r) (z : EuclideanSpace ℝ (Fin p)) :
    Tendsto (fun n : ℕ ↦ powerCostApprox q.toReal r (1 / ((n : ℝ) + 1)) z)
      atTop (𝓝 (‖WithLp.toLp q (WithLp.ofLp z)‖ ^ r)) := by
  have hq0_gt : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).2 hq1
  have hq0_pos : 0 < q.toReal := zero_lt_one.trans hq0_gt
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hε : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcont_base : Continuous (fun ε : ℝ ↦ powerCostBase q.toReal r ε z) := by
    unfold powerCostBase
    have h1 : Continuous (fun ε : ℝ ↦ ε ^ q.toReal) := Real.continuous_rpow_const hq0_pos.le
    have h2 : Continuous (fun ε : ℝ ↦ ∑ i : Fin p, ((z i) ^ 2 + ε ^ 2) ^ (q.toReal / 2)) := by
      have hterm : ∀ i : Fin p, Continuous (fun ε : ℝ ↦ ((z i) ^ 2 + ε ^ 2) ^ (q.toReal / 2)) :=
        fun i ↦ (Real.continuous_rpow_const (by positivity)).comp
          (continuous_const.add (continuous_pow 2))
      refine Finset.univ.induction_on (by simpa using continuous_const) fun i s hi ih ↦ ?_
      have hadd : Continuous fun ε : ℝ ↦
          ((z i) ^ 2 + ε ^ 2) ^ (q.toReal / 2) + ∑ x ∈ s, ((z x) ^ 2 + ε ^ 2) ^ (q.toReal / 2) :=
        (hterm i).add ih
      simpa only [Finset.sum_insert hi] using hadd
    exact (Real.continuous_rpow_const (by positivity)).comp (h1.add h2)
  have h3 : Tendsto (fun n : ℕ ↦ powerCostBase q.toReal r (1 / ((n : ℝ) + 1)) z) atTop
      (𝓝 ((∑ i : Fin p, ((z i) ^ 2) ^ (q.toReal / 2)) ^ (r / q.toReal))) := by
    have h0 : powerCostBase q.toReal r 0 z =
        (∑ i : Fin p, ((z i) ^ 2) ^ (q.toReal / 2)) ^ (r / q.toReal) := by
      simp [powerCostBase, Real.zero_rpow hq0_pos.ne']
    rw [← h0]
    exact hcont_base.continuousAt.tendsto.comp hε
  have hlim_eq : (∑ i : Fin p, ((z i) ^ 2) ^ (q.toReal / 2)) ^ (r / q.toReal) =
      ‖WithLp.toLp q (WithLp.ofLp z)‖ ^ r := by
    rw [PiLp.norm_eq_sum hq0_pos]
    have hsum_nn : 0 ≤ ∑ i : Fin p, ‖(WithLp.toLp q (WithLp.ofLp z)) i‖ ^ q.toReal :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [← Real.rpow_mul hsum_nn, one_div_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ‖(WithLp.toLp q (WithLp.ofLp z)) i‖ = |z i| := rfl
    rw [h1, ← Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow, ← Real.rpow_mul (sq_nonneg _)]
    ring_nf
  have h4 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * ‖z‖ ^ 2) atTop (𝓝 0) := by
    simpa using hε.mul_const (‖z‖ ^ 2)
  rw [hlim_eq] at h3
  simpa [powerCostApprox] using h3.add h4

private lemma powerCostApprox_mono_eps {p : ℕ} {q₀ r ε₁ ε₂ : ℝ} (hq₀ : 0 < q₀) (hr : 0 < r)
    (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) (z : EuclideanSpace ℝ (Fin p)) :
    powerCostApprox q₀ r ε₁ z ≤ powerCostApprox q₀ r ε₂ z := by
  dsimp only [powerCostApprox, powerCostBase]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
  refine Real.rpow_le_rpow
    (add_nonneg (Real.rpow_nonneg hε₁.le _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _))
    (add_le_add (Real.rpow_le_rpow hε₁.le hle hq₀.le)
      (Finset.sum_le_sum fun i _ ↦
        Real.rpow_le_rpow (by positivity)
          (add_le_add le_rfl (pow_le_pow_left₀ hε₁.le hle 2)) (by positivity)))
    (by positivity)

/-- **Compact-Support Power-Cost Displacement Density Bound.**
For compactly supported probability measures `μ, ν` on `E = EuclideanSpace ℝ (Fin p)` (`1 ≤ p`)
with `μ ≤ ENNReal.ofReal M • volume` and `ν ≤ ENNReal.ofReal M • volume`, and `1 < q < ∞`, `1 < r`,
the unique optimal coupling `π` of `(μ, ν)` for `(x, y) ↦ ‖x - y‖_q^r` satisfies
`π.map (fun z ↦ (1 - t) • z.1 + t • z.2) ≤ ENNReal.ofReal M • volume` for every `t ∈ (0, 1)`. -/
private theorem compactSupport_powerCost_displacement_density_le {p : ℕ} (hp : 1 ≤ p)
    {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞) {r : ℝ} (hr : 1 < r)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R)
    {μ ν : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_le : μ ≤ ENNReal.ofReal M • volume) (hν_le : ν ≤ ENNReal.ofReal M • volume)
    (hμK : μ (Metric.closedBall 0 R)ᶜ = 0) (hνK : ν (Metric.closedBall 0 R)ᶜ = 0)
    {π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p))}
    (hπ : TauCeti.IsOptimalCoupling
      (fun z ↦ ENNReal.ofReal (‖WithLp.toLp q (WithLp.ofLp (z.1 - z.2))‖ ^ r)) π μ ν) :
    ∀ t ∈ Ioo (0 : ℝ) 1,
      π.map (fun z ↦ (1 - t) • z.1 + t • z.2) ≤ ENNReal.ofReal M • volume := by
  classical
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  let E := EuclideanSpace ℝ (Fin p)
  let K : Set E := Metric.closedBall 0 R
  have hK_comp : IsCompact K := isCompact_closedBall 0 R
  have hq0_gt : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).2 hq1
  have hq0_pos : 0 < q.toReal := zero_lt_one.trans hq0_gt
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hμ_ac : μ ≪ volume :=
    (Measure.absolutelyContinuous_of_le hμ_le).trans (Measure.AbsolutelyContinuous.smul_left
      Measure.AbsolutelyContinuous.rfl _)
  let h : E → ℝ := fun z ↦ ‖WithLp.toLp q (WithLp.ofLp z)‖ ^ r
  have hh_strict : StrictConvexOn ℝ univ h := strictConvexOn_powerCost hq1 hq_top hr
  have hh_cont : Continuous h := hh_strict.convexOn.locallyLipschitz.continuous
  have hh₀ : ∀ z, 0 ≤ h z := fun z ↦ by dsimp only [h]; exact Real.rpow_nonneg (norm_nonneg _) _
  let c : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (h (z.1 - z.2))
  have hc_cont : Continuous c :=
    ENNReal.continuous_ofReal.comp (hh_cont.comp (continuous_fst.sub continuous_snd))
  -- Sequence of smooth `(2 / (n + 1))`-strongly convex approximations.
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε_le1 : ∀ n, ε n ≤ 1 := fun n ↦ by
    dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
  let hn : ℕ → E → ℝ := fun n z ↦ powerCostApprox q.toReal r (ε n) z
  let cn : ℕ → E × E → ℝ≥0∞ := fun n z ↦ ENNReal.ofReal (hn n (z.1 - z.2))
  have hcn_cont : ∀ n, Continuous (cn n) := fun n ↦
    ENNReal.continuous_ofReal.comp
      (((contDiff_powerCostApprox (hε_pos n)).continuous).comp (continuous_fst.sub continuous_snd))
  -- For each `n`, pick an optimal coupling `πn n` of `(μ, ν)` for `cn n`.
  have hex_opt : ∀ n, ∃ σ : Measure (E × E), TauCeti.IsOptimalCoupling (cn n) σ μ ν := fun n ↦
    TauCeti.exists_isOptimalCoupling μ ν (hcn_cont n).lowerSemicontinuous
  choose πn hπn using hex_opt
  have hπn_prob : ∀ n, IsProbabilityMeasure (πn n) := fun n ↦
    (hπn n).toIsCoupling.isProbabilityMeasure
  let μP : ProbabilityMeasure E := ⟨μ, inferInstance⟩
  let νP : ProbabilityMeasure E := ⟨ν, inferInstance⟩
  let πs : ℕ → ProbabilityMeasure (E × E) := fun n ↦ ⟨πn n, hπn_prob n⟩
  -- Stability hypotheses: `c ≤ cn n` and `limsup transportCost (cn n) ≤ transportCost c`.
  have hliminf_stab : TauCeti.IsCostLiminfStable atTop cn (fun _ ↦ μP) (fun _ ↦ νP) c :=
    TauCeti.isCostLiminfStable_of_le hc_cont.lowerSemicontinuous (Eventually.of_forall fun n z ↦
      ENNReal.ofReal_le_ofReal (powerCost_le_powerCostApprox hq1 hq_top hr (hε_pos n) _))
  have hπ_supp : π (K ×ˢ K)ᶜ = 0 := by
    have hsub : (K ×ˢ K)ᶜ ⊆ (Kᶜ ×ˢ (univ : Set E)) ∪ ((univ : Set E) ×ˢ Kᶜ) := by
      rintro ⟨x, y⟩ hxy
      simp only [mem_compl_iff, mem_prod, not_and, mem_union, mem_univ, and_true, true_and] at hxy ⊢
      by_cases hx : x ∈ K
      · exact Or.inr (hxy hx)
      · exact Or.inl hx
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Set.prod_univ, ← Measure.fst_apply hK_comp.isClosed.measurableSet.compl,
        hπ.toIsCoupling.fst_eq]
      exact hμK
    · rw [Set.univ_prod, ← Measure.snd_apply hK_comp.isClosed.measurableSet.compl,
        hπ.toIsCoupling.snd_eq]
      exact hνK
  have hval : limsup (fun n ↦ TauCeti.transportCost (cn n) μP νP) atTop ≤
      TauCeti.transportCost c μP νP := by
    have hle_π : ∀ n, TauCeti.transportCost (cn n) μ ν ≤ ∫⁻ z, cn n z ∂π := fun n ↦
      TauCeti.transportCost_le_lintegral hπ.toIsCoupling (cn n)
    have htend : Tendsto (fun n ↦ ∫⁻ z, cn n z ∂π) atTop (𝓝 (∫⁻ z, c z ∂π)) := by
      have hbd_cont : Continuous fun z : E × E ↦ powerCostApprox q.toReal r 1 (z.1 - z.2) :=
        ((contDiff_powerCostApprox (by norm_num : (0 : ℝ) < 1)).continuous).comp
          (continuous_fst.sub continuous_snd)
      obtain ⟨C₀, hC₀⟩ := ((hK_comp.prod hK_comp).image hbd_cont).bddAbove
      -- Restrict to `K ×ˢ K` where `cn n ≤ ENNReal.ofReal C₀`.
      have hπ_rest : ∀ g : E × E → ℝ≥0∞, ∫⁻ z, g z ∂π =
          ∫⁻ z, (if z ∈ K ×ˢ K then g z else 0) ∂π := fun g ↦
        lintegral_congr_ae ((ae_iff.2 hπ_supp).mono fun z hz ↦ by
          have hz' : z ∈ K ×ˢ K := by simpa using hz
          simp [hz'])
      rw [hπ_rest c]
      have hfun_eq : (fun n ↦ ∫⁻ z, cn n z ∂π) =
          fun n ↦ ∫⁻ z, (if z ∈ K ×ˢ K then cn n z else 0) ∂π := funext fun n ↦ hπ_rest (cn n)
      rw [hfun_eq]
      have hKK_m : MeasurableSet (K ×ˢ K) :=
        hK_comp.isClosed.measurableSet.prod hK_comp.isClosed.measurableSet
      refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ ENNReal.ofReal C₀)
        (fun n ↦ ((hcn_cont n).measurable.ite hKK_m measurable_const))
        (fun n ↦ Eventually.of_forall fun z ↦ ?_) ?_
        (Eventually.of_forall fun z ↦ ?_)
      · by_cases hz : z ∈ K ×ˢ K
        · simp only [hz, ↓reduceIte]
          exact ENNReal.ofReal_le_ofReal
            ((powerCostApprox_mono_eps hq0_pos hr_pos (hε_pos n) (hε_le1 n) _).trans
              (hC₀ ⟨z, hz, rfl⟩))
        · simp [hz]
      · have : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
        simp
      · by_cases hz : z ∈ K ×ˢ K
        · simp only [hz, ↓reduceIte]
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_powerCostApprox hq1 hq_top hr (z.1 - z.2))
        · simp [hz]
    calc limsup (fun n ↦ TauCeti.transportCost (cn n) μP νP) atTop
        ≤ limsup (fun n ↦ ∫⁻ z, cn n z ∂π) atTop :=
          limsup_le_limsup (Eventually.of_forall hle_π)
      _ = ∫⁻ z, c z ∂π := htend.limsup_eq
      _ = TauCeti.transportCost c μP νP := hπ.lintegral_eq
  -- Extract weakly convergent subsequence `πs ∘ φ → π_lim` optimal for `c`.
  have hπs_opt : ∀ n, TauCeti.IsOptimalCoupling (cn n) (πs n) μP νP := hπn
  obtain ⟨π_lim, φ, -, hφ_tend, hπ_lim_opt⟩ :=
    TauCeti.exists_isOptimalCoupling_tendsto_of_polishSpace hliminf_stab hval
      (tendsto_const_nhds (x := μP)) (tendsto_const_nhds (x := νP))
      (Eventually.of_forall hπs_opt)
  -- By uniqueness on compact support, `π_lim.toMeasure = π`.
  have hπ_lim_eq : π_lim.toMeasure = π :=
    eq_of_isOptimalCoupling_compact_strictConvexOn hμ_ac hK_comp hμK hνK hh₀ hh_strict
      hπ_lim_opt hπ
  -- Apply Stage 1 to each `πn n` and pass to the weak limit via Portmanteau + outer regularity.
  have hstage1 : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1,
      (πn n).map (fun z ↦ (1 - t) • z.1 + t • z.2) ≤ ENNReal.ofReal M • volume := fun n ↦ by
    have hstrong : ConvexOn ℝ univ fun z ↦ hn n z - ((2 * ε n) / 2) * ‖z‖ ^ 2 := by
      have heq : (fun z ↦ hn n z - ((2 * ε n) / 2) * ‖z‖ ^ 2) =
          powerCostBase q.toReal r (ε n) := funext fun z ↦ by
        dsimp only [hn, powerCostApprox]; ring
      rw [heq]
      exact convexOn_powerCostBase hq1 hq_top hr (hε_pos n)
    exact smooth_strongConvex_displacement_density_le hp hM hR (by positivity : 0 < 2 * ε n)
      hμ_le hν_le hμK hνK (powerCostApprox_nonneg (hε_pos n))
      (contDiff_powerCostApprox (hε_pos n)) hstrong (hπn n)
  intro t ht
  let St : E × E → E := fun z ↦ (1 - t) • z.1 + t • z.2
  have hSt_cont : Continuous St :=
    ((continuous_const (y := 1 - t)).smul continuous_fst).add
      ((continuous_const (y := t)).smul continuous_snd)
  have hmap_tend : Tendsto (fun k ↦ (πs (φ k)).map St) atTop (𝓝 (π_lim.map St)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (πs ∘ φ) π_lim hφ_tend hSt_cont
  have hopen : ∀ U : Set E, IsOpen U → (π.map St) U ≤ (ENNReal.ofReal M • volume) U := fun U hU ↦ by
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hmap_tend hU
    simp only [ProbabilityMeasure.toMeasure_map, hπ_lim_eq] at h1
    refine h1.trans ?_
    have hle_k : ∀ k, ((πs (φ k) : Measure (E × E)).map St) U ≤ (ENNReal.ofReal M • volume) U :=
      fun k ↦ Measure.le_iff.1 (hstage1 (φ k) t ht) U hU.measurableSet
    exact (liminf_le_liminf (Eventually.of_forall hle_k)).trans_eq (liminf_const _)
  have : Measure.OuterRegular (ENNReal.ofReal M • (volume : Measure E)) :=
    Measure.OuterRegular.smul volume ENNReal.ofReal_ne_top
  refine Measure.le_iff.2 fun A _ ↦ ?_
  rw [Set.measure_eq_iInf_isOpen A (ENNReal.ofReal M • volume)]
  exact le_iInf fun U ↦ le_iInf fun hAU ↦ le_iInf fun hU ↦
    (measure_mono hAU).trans (hopen U hU)

end SmoothApproximation

/-! ### 2. Unbounded-Support Exhaustion & Full Gangbo–McCann–Ohta–Villani Bound -/

section UnboundedExhaustion

/-- Restricting an optimal coupling of finite total cost to any measurable set yields an optimal
coupling between its marginals. -/
private lemma isOptimalCoupling_restrict {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hπ : TauCeti.IsOptimalCoupling c π μ ν) (hfin : ∫⁻ z, c z ∂π ≠ ∞)
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    TauCeti.IsOptimalCoupling c (π.restrict E) (π.restrict E).fst (π.restrict E).snd := by
  have hcoup : TauCeti.IsCoupling (π.restrict E) (π.restrict E).fst (π.restrict E).snd :=
    ⟨rfl, rfl⟩
  refine ⟨hcoup, le_antisymm ?_ (TauCeti.transportCost_le_lintegral hcoup c)⟩
  refine TauCeti.le_transportCost fun σ hσ ↦ ?_
  have hsplit : π = π.restrict E + π.restrict Eᶜ := (Measure.restrict_add_restrict_compl hE).symm
  have hsum_coup : TauCeti.IsCoupling (σ + π.restrict Eᶜ) μ ν := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst_add, hσ.fst_eq, ← Measure.fst_add, ← hsplit, hπ.toIsCoupling.fst_eq]
    · rw [Measure.snd_add, hσ.snd_eq, ← Measure.snd_add, ← hsplit, hπ.toIsCoupling.snd_eq]
  have hle := hπ.lintegral_le hsum_coup
  conv_lhs at hle => rw [hsplit]
  rw [lintegral_add_measure, lintegral_add_measure] at hle
  have hrem_fin : ∫⁻ z, c z ∂π.restrict Eᶜ ≠ ∞ := by
    have : ∫⁻ z, c z ∂π.restrict Eᶜ ≤ ∫⁻ z, c z ∂π :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    exact (this.trans_lt (lt_top_iff_ne_top.2 hfin)).ne
  exact (ENNReal.add_le_add_iff_right hrem_fin).1 hle

/-- Scaling an optimal coupling by a finite nonzero scalar `a` yields an optimal coupling between
the scaled marginals. -/
private lemma isOptimalCoupling_smul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hπ : TauCeti.IsOptimalCoupling c π μ ν) {a : ℝ≥0∞} (ha0 : a ≠ 0) (ha_top : a ≠ ∞) :
    TauCeti.IsOptimalCoupling c (a • π) (a • μ) (a • ν) := by
  have hcoup : TauCeti.IsCoupling (a • π) (a • μ) (a • ν) := by
    refine ⟨?_, ?_⟩
    · change (a • π).map Prod.fst = a • μ
      rw [Measure.map_smul a measurable_fst.aemeasurable]
      exact congrArg (a • ·) hπ.toIsCoupling.fst_eq
    · change (a • π).map Prod.snd = a • ν
      rw [Measure.map_smul a measurable_snd.aemeasurable]
      exact congrArg (a • ·) hπ.toIsCoupling.snd_eq
  refine ⟨hcoup, le_antisymm ?_ (TauCeti.transportCost_le_lintegral hcoup c)⟩
  refine TauCeti.le_transportCost fun σ hσ ↦ ?_
  have hσ_coup : TauCeti.IsCoupling (a⁻¹ • σ) μ ν := by
    refine ⟨?_, ?_⟩
    · change (a⁻¹ • σ).map Prod.fst = μ
      rw [Measure.map_smul a⁻¹ measurable_fst.aemeasurable]
      change a⁻¹ • σ.fst = μ
      rw [hσ.fst_eq, smul_smul, ENNReal.inv_mul_cancel ha0 ha_top, one_smul]
    · change (a⁻¹ • σ).map Prod.snd = ν
      rw [Measure.map_smul a⁻¹ measurable_snd.aemeasurable]
      change a⁻¹ • σ.snd = ν
      rw [hσ.snd_eq, smul_smul, ENNReal.inv_mul_cancel ha0 ha_top, one_smul]
  have hle := hπ.lintegral_le hσ_coup
  simp only [lintegral_smul_measure, smul_eq_mul] at hle ⊢
  calc a * ∫⁻ z, c z ∂π
      ≤ a * (a⁻¹ * ∫⁻ z, c z ∂σ) := by gcongr
    _ = ∫⁻ z, c z ∂σ := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 ha_top, one_mul]

/-- **Power-Cost Displacement Interpolation Density Bound (Unconditional).**
Proves `PaperLib.MeasureTheory.gangboMcCann_powerCost_displacement_density_le` directly under
standard Lean axioms via smooth strongly convex approximation, Alexandrov's theorem, Minkowski's
determinant inequality, stability of optimal couplings, and compact-ball exhaustion. -/
theorem powerCost_displacement_density_le
    {p : ℕ} (hp : 1 ≤ p) {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {r : ℝ} (hr : 1 < r) {M₁ M₂ : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₁_int : Integrable f₁ volume)
    (hf₁_one : ∫ x, f₁ x = 1)
    (hf₂_nonneg : ∀ x, 0 ≤ f₂ x) (hf₂_int : Integrable f₂ volume)
    (hf₂_one : ∫ x, f₂ x = 1)
    (hf₁_bdd : ∀ x, f₁ x ≤ M₁) (hf₂_bdd : ∀ x, f₂ x ≤ M₂)
    (hfin : TauCeti.wassersteinEDist (ENNReal.ofReal r)
      ((volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).map
        (WithLp.toLp q ∘ WithLp.ofLp))
      ((volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x)).map
        (WithLp.toLp q ∘ WithLp.ofLp)) ≠ ∞) :
    ∃ T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p),
      Measurable T ∧
      (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).map T =
        volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x)) ∧
      Integrable
        (fun y ↦ ‖WithLp.toLp q (WithLp.ofLp (T y - y))‖ ^ r * f₁ y) volume ∧
      ENNReal.ofReal
          (∫ y, ‖WithLp.toLp q (WithLp.ofLp (T y - y))‖ ^ r * f₁ y) ≤
        TauCeti.wassersteinEDist (ENNReal.ofReal r)
          ((volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).map
            (WithLp.toLp q ∘ WithLp.ofLp))
          ((volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x)).map
            (WithLp.toLp q ∘ WithLp.ofLp)) ^ r ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).map
          (fun y ↦ (1 - t) • y + t • T y) ≤
          ENNReal.ofReal (max M₁ M₂) • volume := by
  classical
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  let E := EuclideanSpace ℝ (Fin p)
  let Eq := PiLp q (fun _ : Fin p ↦ ℝ)
  let μ₁ : Measure E := volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)
  let μ₂ : Measure E := volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x)
  have hμ₁_prob : IsProbabilityMeasure μ₁ :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf₁_int (ae_of_all _ hf₁_nonneg), hf₁_one,
      ENNReal.ofReal_one]⟩
  have hμ₂_prob : IsProbabilityMeasure μ₂ :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf₂_int (ae_of_all _ hf₂_nonneg), hf₂_one,
      ENNReal.ofReal_one]⟩
  let M : ℝ := max M₁ M₂
  have hM_nn : 0 ≤ M := ((hf₁_nonneg 0).trans (hf₁_bdd 0)).trans (le_max_left _ _)
  have hμ₁_le : μ₁ ≤ ENNReal.ofReal M • volume := by
    rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun x ↦
      ENNReal.ofReal_le_ofReal ((hf₁_bdd x).trans (le_max_left _ _)))
  have hμ₂_le : μ₂ ≤ ENNReal.ofReal M • volume := by
    rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun x ↦
      ENNReal.ofReal_le_ofReal ((hf₂_bdd x).trans (le_max_right _ _)))
  have hμ₁_ac : μ₁ ≪ volume := withDensity_absolutelyContinuous _ _
  -- Step 1: Identify `W_{q,r}^r` with the `E`-transport cost for `h(z) = ‖toLp q (ofLp z)‖^r`.
  have hr_pos : 0 < r := zero_lt_one.trans hr
  let φq : E → Eq := WithLp.toLp q ∘ WithLp.ofLp
  let ψq : Eq → E := WithLp.toLp 2 ∘ WithLp.ofLp
  have hφq_cont : Continuous φq :=
    (PiLp.continuous_toLp q (fun _ : Fin p ↦ ℝ)).comp (PiLp.continuous_ofLp 2 _)
  have hψq_cont : Continuous ψq :=
    (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp (PiLp.continuous_ofLp q _)
  have hφψ : ∀ w : Eq, φq (ψq w) = w := fun _ ↦ rfl
  have hψφ : ∀ x : E, ψq (φq x) = x := fun _ ↦ rfl
  let h : E → ℝ := fun z ↦ ‖φq z‖ ^ r
  have hh_strict : StrictConvexOn ℝ univ h := strictConvexOn_powerCost hq1 hq_top hr
  have hh_cont : Continuous h := hh_strict.convexOn.locallyLipschitz.continuous
  have hh₀ : ∀ z, 0 ≤ h z := fun z ↦ by dsimp only [h]; exact Real.rpow_nonneg (norm_nonneg _) _
  let c : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (h (z.1 - z.2))
  have hc_cont : Continuous c :=
    ENNReal.continuous_ofReal.comp (hh_cont.comp (continuous_fst.sub continuous_snd))
  have hW_eq : TauCeti.transportCost c μ₁ μ₂ =
      TauCeti.wassersteinEDist (ENNReal.ofReal r) (μ₁.map φq) (μ₂.map φq) ^ r := by
    have hpr : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr_pos.le
    have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr_pos).ne'
    have hW := TauCeti.wassersteinEDist_rpow_eq_transportCost
      (continuous_edist.measurable) hp0 ENNReal.ofReal_ne_top (μ₁.map φq) (μ₂.map φq)
    rw [hpr] at hW
    rw [hW]
    have hed_eq : ∀ z : E × E, edist (φq z.1) (φq z.2) ^ r = c z := fun z ↦ by
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
      rfl
    refine le_antisymm ?_ ?_
    · refine TauCeti.le_transportCost fun σ hσ ↦ ?_
      have hpull : TauCeti.IsCoupling (σ.map (Prod.map ψq ψq)) μ₁ μ₂ := by
        refine ⟨?_, ?_⟩
        · rw [Measure.fst,
            Measure.map_map measurable_fst (hψq_cont.measurable.prodMap hψq_cont.measurable)]
          have : (Prod.fst ∘ Prod.map ψq ψq) = ψq ∘ Prod.fst := rfl
          rw [this, ← Measure.map_map hψq_cont.measurable measurable_fst, ← Measure.fst, hσ.fst_eq,
            Measure.map_map hψq_cont.measurable hφq_cont.measurable]
          have hid : ψq ∘ φq = id := funext hψφ
          rw [hid, Measure.map_id]
        · rw [Measure.snd,
            Measure.map_map measurable_snd (hψq_cont.measurable.prodMap hψq_cont.measurable)]
          have : (Prod.snd ∘ Prod.map ψq ψq) = ψq ∘ Prod.snd := rfl
          rw [this, ← Measure.map_map hψq_cont.measurable measurable_snd, ← Measure.snd, hσ.snd_eq,
            Measure.map_map hψq_cont.measurable hφq_cont.measurable]
          have hid : ψq ∘ φq = id := funext hψφ
          rw [hid, Measure.map_id]
      refine (TauCeti.transportCost_le_lintegral hpull c).trans_eq ?_
      rw [lintegral_map hc_cont.measurable (hψq_cont.measurable.prodMap hψq_cont.measurable)]
      exact lintegral_congr fun w ↦ by
        have := hed_eq (ψq w.1, ψq w.2)
        simp only [hφψ] at this ⊢
        exact this.symm
    · refine TauCeti.le_transportCost fun σ hσ ↦ ?_
      have hpush : TauCeti.IsCoupling (σ.map (Prod.map φq φq)) (μ₁.map φq) (μ₂.map φq) := by
        refine ⟨?_, ?_⟩
        · rw [Measure.fst,
            Measure.map_map measurable_fst (hφq_cont.measurable.prodMap hφq_cont.measurable)]
          have : (Prod.fst ∘ Prod.map φq φq) = φq ∘ Prod.fst := rfl
          rw [this, ← Measure.map_map hφq_cont.measurable measurable_fst, ← Measure.fst, hσ.fst_eq]
        · rw [Measure.snd,
            Measure.map_map measurable_snd (hφq_cont.measurable.prodMap hφq_cont.measurable)]
          have : (Prod.snd ∘ Prod.map φq φq) = φq ∘ Prod.snd := rfl
          rw [this, ← Measure.map_map hφq_cont.measurable measurable_snd, ← Measure.snd, hσ.snd_eq]
      refine (TauCeti.transportCost_le_lintegral hpush _).trans_eq ?_
      rw [lintegral_map (continuous_edist.measurable.pow_const r)
        (hφq_cont.measurable.prodMap hφq_cont.measurable)]
      exact lintegral_congr fun z ↦ hed_eq z
  have hcost_fin : TauCeti.transportCost c μ₁ μ₂ ≠ ∞ := by
    rw [hW_eq]
    exact ENNReal.rpow_ne_top_of_nonneg hr_pos.le hfin
  -- Step 2: Obtain global optimal coupling `π` of `(μ₁, μ₂)` for `c`.
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling μ₁ μ₂ hc_cont.lowerSemicontinuous
  have hπ_fin : ∫⁻ z, c z ∂π ≠ ∞ := by rwa [hπ.lintegral_eq]
  have : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  -- Step 3: Exhaust by compact product balls `E_k = B_k ×ˢ B_k`.
  let Bk : ℕ → Set E := fun k ↦ Metric.closedBall 0 ((k : ℝ) + 1)
  let Ek : ℕ → Set (E × E) := fun k ↦ Bk k ×ˢ Bk k
  have hBk_comp : ∀ k, IsCompact (Bk k) := fun k ↦ isCompact_closedBall 0 _
  have hEk_m : ∀ k, MeasurableSet (Ek k) := fun k ↦
    (hBk_comp k).isClosed.measurableSet.prod (hBk_comp k).isClosed.measurableSet
  have hEk_mono : Monotone Ek := fun i j hij z hz ↦ by
    have hle : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    exact ⟨Metric.closedBall_subset_closedBall hle hz.1,
      Metric.closedBall_subset_closedBall hle hz.2⟩
  have hEk_union : (⋃ k : ℕ, Ek k) = univ := by
    ext ⟨x, y⟩
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_gt (max ‖x‖ ‖y‖)
    refine ⟨k, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      linarith [le_max_left ‖x‖ ‖y‖]
    · rw [Metric.mem_closedBall, dist_zero_right]
      linarith [le_max_right ‖x‖ ‖y‖]
  let πk : ℕ → Measure (E × E) := fun k ↦ π.restrict (Ek k)
  let μ1k : ℕ → Measure E := fun k ↦ (πk k).fst
  let μ2k : ℕ → Measure E := fun k ↦ (πk k).snd
  have hπk_le : ∀ k, πk k ≤ π := fun _ ↦ Measure.restrict_le_self
  have hπk_mono : Monotone πk := fun _ _ hij ↦ Measure.restrict_mono (hEk_mono hij) le_rfl
  have hμ1k_le : ∀ k, μ1k k ≤ μ₁ := fun k ↦ by
    rw [← hπ.toIsCoupling.fst_eq]
    exact Measure.map_mono (hπk_le k) measurable_fst
  have hμ2k_le : ∀ k, μ2k k ≤ μ₂ := fun k ↦ by
    rw [← hπ.toIsCoupling.snd_eq]
    exact Measure.map_mono (hπk_le k) measurable_snd
  have hμ1k_ac : ∀ k, μ1k k ≪ volume := fun k ↦
    (Measure.absolutelyContinuous_of_le (hμ1k_le k)).trans hμ₁_ac
  have hμ1k_supp : ∀ k, μ1k k (Bk k)ᶜ = 0 := fun k ↦ by
    rw [Measure.fst_apply (hBk_comp k).isClosed.measurableSet.compl]
    dsimp only [πk]
    rw [Measure.restrict_apply (measurable_fst (hBk_comp k).isClosed.measurableSet.compl)]
    have hempty : Prod.fst ⁻¹' (Bk k)ᶜ ∩ Ek k = ∅ := by
      ext z; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_prod, mem_empty_iff_false,
        Ek]; tauto
    rw [hempty, measure_empty]
  have hμ2k_supp : ∀ k, μ2k k (Bk k)ᶜ = 0 := fun k ↦ by
    rw [Measure.snd_apply (hBk_comp k).isClosed.measurableSet.compl]
    dsimp only [πk]
    rw [Measure.restrict_apply (measurable_snd (hBk_comp k).isClosed.measurableSet.compl)]
    have hempty : Prod.snd ⁻¹' (Bk k)ᶜ ∩ Ek k = ∅ := by
      ext z; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_prod, mem_empty_iff_false,
        Ek]; tauto
    rw [hempty, measure_empty]
  have hπk_opt : ∀ k, TauCeti.IsOptimalCoupling c (πk k) (μ1k k) (μ2k k) := fun k ↦
    isOptimalCoupling_restrict hπ hπ_fin (hEk_m k)
  -- For each `k`, get both: (a) a measurable optimal map `Tk` with `πk k = graphPlan Tk (μ1k k)`
  -- and (b) the displacement density bound `(πk k).map S_t ≤ ENNReal.ofReal M • volume`.
  have hk_data : ∀ k : ℕ, (∃ Tk : E → E, Measurable Tk ∧ πk k = TauCeti.graphPlan Tk (μ1k k)) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        (πk k).map (fun z : E × E ↦ (1 - t) • z.1 + t • z.2) ≤ ENNReal.ofReal M • volume := by
    intro k
    by_cases h0 : πk k univ = 0
    · have hπ0 : πk k = 0 := Measure.measure_univ_eq_zero.1 h0
      have hμ0 : μ1k k = 0 := by simp [μ1k, hπ0]
      refine ⟨⟨id, measurable_id, by simp [hπ0, hμ0, TauCeti.graphPlan_def]⟩, fun t _ ↦ ?_⟩
      simp only [hπ0, Measure.map_zero]
      exact Measure.zero_le _
    · set α : ℝ≥0∞ := πk k univ
      have hα_top : α ≠ ∞ := ((hπk_le k univ).trans_lt (by simp)).ne
      have hα_pos : 0 < α.toReal := ENNReal.toReal_pos h0 hα_top
      let π' : Measure (E × E) := α⁻¹ • πk k
      let μ' : Measure E := α⁻¹ • μ1k k
      let ν' : Measure E := α⁻¹ • μ2k k
      have hπ'_prob : IsProbabilityMeasure π' := ⟨by
        dsimp only [π']
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.inv_mul_cancel h0 hα_top⟩
      have hμ'_prob : IsProbabilityMeasure μ' := ⟨by
        dsimp only [μ', μ1k]
        rw [smul_apply, smul_eq_mul, Measure.fst_apply MeasurableSet.univ, preimage_univ]
        exact ENNReal.inv_mul_cancel h0 hα_top⟩
      have hν'_prob : IsProbabilityMeasure ν' := ⟨by
        dsimp only [ν', μ2k]
        rw [smul_apply, smul_eq_mul, Measure.snd_apply MeasurableSet.univ, preimage_univ]
        exact ENNReal.inv_mul_cancel h0 hα_top⟩
      have hπ'_opt : TauCeti.IsOptimalCoupling c π' μ' ν' :=
        isOptimalCoupling_smul (hπk_opt k) (ENNReal.inv_ne_zero.2 hα_top) (ENNReal.inv_ne_top.2 h0)
      have hμ'_ac : μ' ≪ volume := (hμ1k_ac k).smul_left α⁻¹
      have hμ'_supp : μ' (Bk k)ᶜ = 0 := by simp [μ', hμ1k_supp k]
      have hν'_supp : ν' (Bk k)ᶜ = 0 := by simp [ν', hμ2k_supp k]
      have hM'_eq : ENNReal.ofReal (α.toReal⁻¹ * M) = α⁻¹ * ENNReal.ofReal M := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hα_pos.le),
          ENNReal.ofReal_inv_of_pos hα_pos, ENNReal.ofReal_toReal hα_top]
      have hμ'_le : μ' ≤ ENNReal.ofReal (α.toReal⁻¹ * M) • volume := by
        rw [hM'_eq, mul_smul]
        exact Measure.le_iff'.2 fun s ↦ by
          simp only [μ', smul_apply, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (Measure.le_iff'.1 ((hμ1k_le k).trans hμ₁_le) s)
            zero_le
      have hν'_le : ν' ≤ ENNReal.ofReal (α.toReal⁻¹ * M) • volume := by
        rw [hM'_eq, mul_smul]
        exact Measure.le_iff'.2 fun s ↦ by
          simp only [ν', smul_apply, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (Measure.le_iff'.1 ((hμ2k_le k).trans hμ₂_le) s)
            zero_le
      refine ⟨?_, ?_⟩
      · obtain ⟨Tk, hTkm, hTkopt, -⟩ :=
          MeasureTheory.exists_isKantorovichOptimalTransportMap_of_strictConvexOn
            (ρ := (volume : Measure E)) (μ := μ') (ν := ν')
            (by rw [measure_univ, measure_univ]) hμ'_ac (hBk_comp k) (hBk_comp k)
            hμ'_supp hν'_supp hh_strict hh₀
        have hTkgraph : TauCeti.IsOptimalCoupling c (TauCeti.graphPlan Tk μ') μ' ν' :=
          (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hTkopt.toHasLaw
            hc_cont.measurable.aemeasurable).1 hTkopt
        have hπ'_eq : π' = TauCeti.graphPlan Tk μ' :=
          eq_of_isOptimalCoupling_compact_strictConvexOn hμ'_ac (hBk_comp k) hμ'_supp hν'_supp
            hh₀ hh_strict hπ'_opt hTkgraph
        refine ⟨Tk, hTkm, ?_⟩
        have hscale := congrArg (α • ·) hπ'_eq
        have hgr_m : Measurable (fun x : E ↦ (x, Tk x)) := measurable_id.prodMk hTkm
        dsimp only [π', μ'] at hscale
        rw [smul_smul, ENNReal.mul_inv_cancel h0 hα_top, one_smul, TauCeti.graphPlan_def,
          Measure.map_smul α⁻¹ hgr_m.aemeasurable, smul_smul,
          ENNReal.mul_inv_cancel h0 hα_top, one_smul, ← TauCeti.graphPlan_def] at hscale
        exact hscale
      · intro t ht
        have hbd := compactSupport_powerCost_displacement_density_le hp hq1 hq_top hr
          (mul_nonneg (inv_nonneg.2 hα_pos.le) hM_nn) (by positivity : 0 < (k : ℝ) + 1)
          hμ'_le hν'_le hμ'_supp hν'_supp hπ'_opt t ht
        rw [hM'_eq, mul_smul] at hbd
        have hSt_m : Measurable (fun z : E × E ↦ (1 - t) • z.1 + t • z.2) :=
          ((measurable_const (a := 1 - t)).smul measurable_fst).add
            ((measurable_const (a := t)).smul measurable_snd)
        have hbd2 : α • (π'.map (fun z : E × E ↦ (1 - t) • z.1 + t • z.2)) ≤
            α • (α⁻¹ • (ENNReal.ofReal M • volume)) :=
          Measure.le_iff'.2 fun s ↦ by
            simp only [smul_apply, smul_eq_mul]
            exact mul_le_mul_of_nonneg_left (Measure.le_iff'.1 hbd s) zero_le
        dsimp only [π'] at hbd2
        rw [Measure.map_smul α⁻¹ hSt_m.aemeasurable, smul_smul, smul_smul,
          ENNReal.mul_inv_cancel h0 hα_top, one_smul, one_smul] at hbd2
        exact hbd2
  choose Tk hTk_m hTk_graph using fun k ↦ (hk_data k).1
  have hπk_dens : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1,
      (πk k).map (fun z : E × E ↦ (1 - t) • z.1 + t • z.2) ≤ ENNReal.ofReal M • volume :=
    fun k ↦ (hk_data k).2
  -- Step 4: Glue `Tk` on pairwise-disjoint measurable supports `Ak` to obtain global `T`.
  let Dk : ℕ → Set E := fun k ↦ {x : E | 0 < (μ1k k).rnDeriv volume x}
  have hDk_m : ∀ k, MeasurableSet (Dk k) := fun k ↦
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)
  have hμ1k_Dk : ∀ k, μ1k k (Dk k)ᶜ = 0 := fun k ↦ by
    rw [← Measure.setLIntegral_rnDeriv (hμ1k_ac k) (Dk k)ᶜ]
    refine (setLIntegral_congr_fun (hDk_m k).compl fun x hx ↦ ?_).trans lintegral_zero
    simp only [Dk, mem_compl_iff, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hx
    exact hx
  let Ak : ℕ → Set E := fun k ↦ Dk k \ ⋃ j < k, Dk j
  have hAk_m : ∀ k, MeasurableSet (Ak k) := fun k ↦
    (hDk_m k).diff (MeasurableSet.biUnion (to_countable _) fun j _ ↦ hDk_m j)
  have hAk_disj : Pairwise (Function.onFun Disjoint Ak) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (mem_iUnion₂.2 ⟨i, hlt, hxi.1⟩)
    · exact hxi.2 (mem_iUnion₂.2 ⟨j, hgt, hxj.1⟩)
  have hDk_sub_Ak : ∀ k, Dk k ⊆ ⋃ j ≤ k, Ak j := fun k x hx ↦ by
    have hex : ∃ j, x ∈ Dk j := ⟨k, hx⟩
    let j₀ := Nat.find hex
    have hj₀_le : j₀ ≤ k := Nat.find_min' hex hx
    have hj₀_mem : x ∈ Ak j₀ := ⟨Nat.find_spec hex, by
      simp only [mem_iUnion, exists_prop, not_exists, not_and]
      intro i hi
      exact Nat.find_min hex hi⟩
    exact mem_iUnion₂.2 ⟨j₀, hj₀_le, hj₀_mem⟩
  let T : E → E := fun x ↦ if h : ∃ k, x ∈ Ak k then Tk (Nat.find h) x else x
  have hT_eq_on : ∀ k, ∀ x ∈ Ak k, T x = Tk k x := fun k x hx ↦ by
    have hex : ∃ j, x ∈ Ak j := ⟨k, hx⟩
    have hfind : Nat.find hex = k := by
      have hspec := Nat.find_spec hex
      by_contra hne
      exact Set.disjoint_left.1 (hAk_disj hne) hspec hx
    simp only [T, hex, ↓reduceDIte, hfind]
  have hT_m : Measurable T := by
    intro s hs
    have hpre : T ⁻¹' s = (⋃ k : ℕ, Ak k ∩ Tk k ⁻¹' s) ∪ ((⋃ k : ℕ, Ak k)ᶜ ∩ s) := by
      ext x
      simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
      by_cases hex : ∃ k, x ∈ Ak k
      · obtain ⟨k, hk⟩ := hex
        rw [hT_eq_on k x hk]
        constructor
        · intro hxs; exact Or.inl ⟨k, hk, hxs⟩
        · rintro (⟨j, hj, hjs⟩ | ⟨hno, _⟩)
          · have hjk : j = k := by
              by_contra hne
              exact Set.disjoint_left.1 (hAk_disj hne) hj hk
            rwa [← hjk]
          · exact absurd ⟨k, hk⟩ hno
      · have hTx : T x = x := by simp only [T, hex, ↓reduceDIte]
        rw [hTx]
        constructor
        · intro hxs; exact Or.inr ⟨hex, hxs⟩
        · rintro (⟨j, hj, _⟩ | ⟨_, hxs⟩)
          · exact absurd ⟨j, hj⟩ hex
          · exact hxs
    rw [hpre]
    exact (MeasurableSet.iUnion fun k ↦ (hAk_m k).inter (hTk_m k hs)).union
      ((MeasurableSet.iUnion hAk_m).compl.inter hs)
  -- Show `∀ᵐ z ∂π, z.2 = T z.1` by verifying it on every `πk k`.
  have hπk_ae_T : ∀ k, ∀ᵐ z ∂(πk k), z.2 = T z.1 := fun k ↦ by
    have hπk_Tk : ∀ᵐ z ∂(πk k), z.2 = Tk k z.1 := by
      rw [hTk_graph k, TauCeti.graphPlan_def]
      exact (ae_map_iff (measurable_id.prodMk (hTk_m k)).aemeasurable
        (measurableSet_eq_fun measurable_snd ((hTk_m k).comp measurable_fst))).2
        (Eventually.of_forall fun _ ↦ rfl)
    have hT_eq_Tk : ∀ᵐ x ∂(μ1k k), T x = Tk k x := by
      have hbad_j : ∀ j ≤ k, μ1k k (Ak j ∩ {x | Tk j x ≠ Tk k x}) = 0 := fun j hjk ↦ by
        have hπj_Tk : ∀ᵐ z ∂(πk j), z.2 = Tk k z.1 :=
          (Measure.absolutelyContinuous_of_le (hπk_mono hjk)).ae_le hπk_Tk
        have hπj_Tj : ∀ᵐ z ∂(πk j), z.2 = Tk j z.1 := by
          rw [hTk_graph j, TauCeti.graphPlan_def]
          exact (ae_map_iff (measurable_id.prodMk (hTk_m j)).aemeasurable
            (measurableSet_eq_fun measurable_snd ((hTk_m j).comp measurable_fst))).2
            (Eventually.of_forall fun _ ↦ rfl)
        have hπj_eq : ∀ᵐ z ∂(πk j), Tk j z.1 = Tk k z.1 := by
          filter_upwards [hπj_Tj, hπj_Tk] with z h1 h2; exact h1.symm.trans h2
        rw [hTk_graph j] at hπj_eq
        have hμj_eq : ∀ᵐ x ∂(μ1k j), Tk j x = Tk k x :=
          TauCeti.ae_of_ae_graphPlan (hTk_m j).aemeasurable hπj_eq
        let N := Ak j ∩ {x | Tk j x ≠ Tk k x}
        have hN_m : MeasurableSet N :=
          (hAk_m j).inter (measurableSet_eq_fun (hTk_m j) (hTk_m k)).compl
        have hμj_N : μ1k j N = 0 :=
          measure_mono_null inter_subset_right (ae_iff.1 hμj_eq)
        have hvol_N : volume N = 0 := by
          have hint : ∫⁻ x in N, (μ1k j).rnDeriv volume x ∂volume = 0 := by
            rw [Measure.setLIntegral_rnDeriv (hμ1k_ac j) N, hμj_N]
          rw [lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)] at hint
          have hpos_N : ∀ᵐ x ∂(volume.restrict N), 0 < (μ1k j).rnDeriv volume x :=
            (ae_restrict_mem hN_m).mono fun x hx ↦ hx.1.1
          have hzero : volume.restrict N = 0 := by
            rw [← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ]
            have hfalse : ∀ᵐ x ∂(volume.restrict N), False := by
              filter_upwards [hint, hpos_N] with x h0 hpos
              exact (hpos.ne' h0).elim
            have := ae_iff.1 hfalse
            simpa using this
          simpa [Measure.restrict_apply_univ] using congrArg (fun m : Measure E ↦ m univ) hzero
        exact hμ1k_ac k hvol_N
      have hsub : {x | T x ≠ Tk k x} ⊆ (Dk k)ᶜ ∪ ⋃ j ≤ k, (Ak j ∩ {x | Tk j x ≠ Tk k x}) := by
        intro x hx
        by_cases hxD : x ∈ Dk k
        · obtain ⟨j, hjk, hxA⟩ := mem_iUnion₂.1 (hDk_sub_Ak k hxD)
          refine Or.inr (mem_iUnion₂.2 ⟨j, hjk, hxA, ?_⟩)
          change Tk j x ≠ Tk k x
          rwa [← hT_eq_on j x hxA]
        · exact Or.inl hxD
      exact ae_iff.2 (measure_mono_null hsub (measure_union_null (hμ1k_Dk k)
        (measure_iUnion_null fun j ↦ measure_iUnion_null fun hjk ↦ hbad_j j hjk)))
    have hπk_T_Tk : ∀ᵐ z ∂(πk k), T z.1 = Tk k z.1 := by
      rw [ae_iff]
      have hm : MeasurableSet {x | T x ≠ Tk k x} :=
        (measurableSet_eq_fun hT_m (hTk_m k)).compl
      change πk k (Prod.fst ⁻¹' {x | T x ≠ Tk k x}) = 0
      rw [← Measure.fst_apply hm]
      exact ae_iff.1 hT_eq_Tk
    filter_upwards [hπk_Tk, hπk_T_Tk] with z h1 h2
    exact h1.trans h2.symm
  have hπ_ae_T : ∀ᵐ z ∂π, z.2 = T z.1 := by
    rw [ae_iff]
    let Bad := {z : E × E | z.2 ≠ T z.1}
    have hBad_m : MeasurableSet Bad :=
      (measurableSet_eq_fun measurable_snd (hT_m.comp measurable_fst)).compl
    have hBad_eq : Bad = ⋃ k : ℕ, (Bad ∩ Ek k) := by
      rw [← inter_iUnion, hEk_union, inter_univ]
    change π Bad = 0
    rw [hBad_eq]
    refine measure_iUnion_null fun k ↦ ?_
    have h1 : (π.restrict (Ek k)) Bad = 0 := ae_iff.1 (hπk_ae_T k)
    rwa [Measure.restrict_apply hBad_m] at h1
  have hπ_graph : π = TauCeti.graphPlan T μ₁ := by
    have h1 : π.map (fun z : E × E ↦ (z.1, T z.1)) = π := by
      calc π.map (fun z : E × E ↦ (z.1, T z.1))
          = π.map id := Measure.map_congr (hπ_ae_T.mono fun z hz ↦ by ext <;> simp [hz])
        _ = π := Measure.map_id
    rw [← h1, TauCeti.graphPlan_def, ← hπ.toIsCoupling.fst_eq, Measure.fst]
    exact (Measure.map_map (measurable_id.prodMk hT_m) measurable_fst).symm
  -- Step 5: Read off all five conclusions for `T`.
  have hlin_eq : ∫⁻ y, ENNReal.ofReal (‖φq (T y - y)‖ ^ r * f₁ y) ∂volume =
      TauCeti.transportCost c μ₁ μ₂ := by
    calc ∫⁻ y, ENNReal.ofReal (‖φq (T y - y)‖ ^ r * f₁ y) ∂volume
        = ∫⁻ y, ENNReal.ofReal (f₁ y) * ENNReal.ofReal (‖φq (T y - y)‖ ^ r) ∂volume := by
          refine lintegral_congr fun y ↦ ?_
          rw [mul_comm, ENNReal.ofReal_mul (hf₁_nonneg y)]
      _ = ∫⁻ y, ENNReal.ofReal (‖φq (T y - y)‖ ^ r) ∂μ₁ :=
          (lintegral_withDensity_eq_lintegral_mul₀
            hf₁_int.aemeasurable.ennreal_ofReal
            ((hh_cont.measurable.comp (hT_m.sub measurable_id)).ennreal_ofReal.aemeasurable)).symm
      _ = ∫⁻ y, c (y, T y) ∂μ₁ := by
          refine lintegral_congr fun y ↦ ?_
          dsimp only [c, h]
          have hneg : φq (T y - y) = -(φq (y - T y)) := PiLp.ext fun i ↦ by
            change (T y - y).ofLp i = -((y - T y).ofLp i)
            exact (neg_sub (y.ofLp i) ((T y).ofLp i)).symm
          rw [hneg, norm_neg]
      _ = ∫⁻ z, c z ∂π := by
          have hgr_m : Measurable (fun x : E ↦ (x, T x)) := measurable_id.prodMk hT_m
          rw [hπ_graph, TauCeti.graphPlan_def, lintegral_map hc_cont.measurable hgr_m]
      _ = TauCeti.transportCost c μ₁ μ₂ := hπ.lintegral_eq
  have hint : Integrable (fun y ↦ ‖φq (T y - y)‖ ^ r * f₁ y) volume := by
    have haesm : AEStronglyMeasurable (fun y ↦ ‖φq (T y - y)‖ ^ r * f₁ y) volume :=
      ((hh_cont.measurable.comp (hT_m.sub measurable_id)).aestronglyMeasurable).mul
        hf₁_int.aestronglyMeasurable
    refine ⟨haesm, ?_⟩
    rw [HasFiniteIntegral]
    have hnn_eq : ∀ y, ‖‖φq (T y - y)‖ ^ r * f₁ y‖ₑ =
        ENNReal.ofReal (‖φq (T y - y)‖ ^ r * f₁ y) := fun y ↦ by
      rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf₁_nonneg y))]
    simp_rw [hnn_eq]
    rw [hlin_eq]
    exact lt_top_iff_ne_top.2 hcost_fin
  refine ⟨T, hT_m, ?_, hint, ?_, ?_⟩
  · have hmap : (μ₁.map (fun x ↦ (x, T x))).map Prod.snd = μ₁.map T :=
      Measure.map_map measurable_snd (measurable_id.prodMk hT_m)
    rw [← hmap, ← TauCeti.graphPlan_def, ← hπ_graph]
    exact hπ.toIsCoupling.snd_eq
  · change ENNReal.ofReal (∫ y, ‖φq (T y - y)‖ ^ r * f₁ y) ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal r) (μ₁.map φq) (μ₂.map φq) ^ r
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun y ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf₁_nonneg y)),
      hlin_eq, hW_eq]
  · intro t ht
    let St : E × E → E := fun z ↦ (1 - t) • z.1 + t • z.2
    have hSt_m : Measurable St :=
      ((measurable_const (a := 1 - t)).smul measurable_fst).add
        ((measurable_const (a := t)).smul measurable_snd)
    have hmap_eq : μ₁.map (fun y ↦ (1 - t) • y + t • T y) = π.map St := by
      rw [hπ_graph, TauCeti.graphPlan_def]
      exact (Measure.map_map hSt_m (measurable_id.prodMk hT_m)).symm
    rw [hmap_eq]
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.map_apply hSt_m hs, smul_apply, smul_eq_mul]
    have hpre_eq : St ⁻¹' s = ⋃ k : ℕ, (St ⁻¹' s ∩ Ek k) := by
      rw [← inter_iUnion, hEk_union, inter_univ]
    have hmono_s : Monotone fun k ↦ St ⁻¹' s ∩ Ek k := fun _ _ hij ↦
      inter_subset_inter_right _ (hEk_mono hij)
    rw [hpre_eq, hmono_s.measure_iUnion]
    refine iSup_le fun k ↦ ?_
    calc π (St ⁻¹' s ∩ Ek k)
        = (πk k) (St ⁻¹' s) := (Measure.restrict_apply (hSt_m hs)).symm
      _ = ((πk k).map St) s := (Measure.map_apply hSt_m hs).symm
      _ ≤ ENNReal.ofReal M * volume s := Measure.le_iff.1 (hπk_dens k t ht) s hs

end UnboundedExhaustion

end PaperLib.MeasureTheory
