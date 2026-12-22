module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hilbert-Space Rademacher Symmetrization and Heavy-Tailed Mini-Batch Concentration

This module develops Hilbert-space Rademacher orthogonality, the deterministic $\ell_2 \le \ell_p$
comparison ($0 < p \le 2$), product-measure Rademacher symmetrization, and $p$-th bounded central
moment ($p$-BCM, $p \in (1, 2]$) concentration bounds for mini-batch stochastic estimators in real
inner product spaces:

1. **Deterministic $\ell_2 \le \ell_p$ and Hilbert-space Rademacher averages**: for nonnegative
   finite families and $0 < p \le 2$, $(\sum_i a_i^2)^{1/2} \le (\sum_i a_i^p)^{1/p}$. In any real
   inner product space $H$, exact Rademacher orthogonality over $\{\pm 1\}^b$ yields
   $\sum_{\varepsilon \in \{\pm 1\}^b} \|\sum_{i=1}^b \varepsilon_i v_i\|^2 = 2^b \sum_{i=1}^b
   \|v_i\|^2$, and Cauchy–Schwarz implies $2^{-b} \sum_\varepsilon \|\sum_i \varepsilon_i v_i\|
   \le (\sum_i \|v_i\|^2)^{1/2} \le (\sum_i \|v_i\|^p)^{1/p}$.
2. **Product-measure Rademacher symmetrization and $L^p$ sum bounds**: for independent centered
   integrable $H$-valued fluctuations $\delta_i$ on a finite product probability space,
   $\mathbb{E}[\|\sum_i \delta_i\|] \le 2 \, \mathbb{E}_\varepsilon \mathbb{E}[\|\sum_i
   \varepsilon_i \delta_i\|]$. Combining this with the Rademacher $\ell_p$ bound and concave
   Jensen's inequality for $x \mapsto x^{1/p}$ ($1 \le p \le 2$) yields
   $\mathbb{E}[\|\sum_i \delta_i\|] \le 2 \, \mathbb{E}[(\sum_i \|\delta_i\|^p)^{1/p}] \le
   2 (\sum_i \mathbb{E}[\|\delta_i\|^p])^{1/p}$ (together with the weaker $2 \sqrt{2}$ constant
   variants).
3. **Mini-batch i.i.d. sample-mean $p$-BCM bounds and `Bool` examples**: for $b \ge 1$ i.i.d.
   draws from a $p$-BCM oracle ($1 < p \le 2$, $\mathbb{E}[g(Z)] = m$,
   $\mathbb{E}[\|g(Z) - m\|^p] \le \sigma^p$), the mini-batch mean satisfies
   $\mathbb{E}[\|b^{-1} \sum_{i=1}^b g(Z_i) - m\|] \le 2 \sigma / b^{1 - 1/p} \le
   2 \sqrt{2} \sigma / b^{1 - 1/p}$. Fair-coin examples on `Bool` illustrate the hypotheses and
   show that the bound fails when the zero-mean centering condition $\mathbb{E}[g(Z)] = m$ is
   omitted.

## Main declarations

- `ProbabilityTheory.sqrt_sum_sq_le_rpow_sum_rpow`: deterministic $\ell_2 \le \ell_p$ inequality
  $\sqrt{\sum_i a_i^2} \le (\sum_i a_i^p)^{1/p}$ for $a_i \ge 0$ and $0 < p \le 2$.
- `ProbabilityTheory.rademacher_sum_norm_sq`: Hilbert-space Rademacher second-moment identity
  $\sum_{\varepsilon} \|\sum_i \varepsilon_i v_i\|^2 = 2^b \sum_i \|v_i\|^2$.
- `ProbabilityTheory.rademacher_avg_norm_sum_le_sqrt`,
  `ProbabilityTheory.rademacher_avg_norm_sum_le_lp`: Rademacher average norm bounds in real inner
  product spaces.
- `ProbabilityTheory.integral_norm_sum_pi_le_two_mul_rademacher`: product-measure Rademacher
  symmetrization inequality with factor $2$.
- `ProbabilityTheory.integral_norm_sum_pi_le_lp`,
  `ProbabilityTheory.integral_norm_sum_pi_le_two_sqrt_two_lp`,
  `ProbabilityTheory.integral_rpow_sum_norm_rpow_pi_le`,
  `ProbabilityTheory.integral_norm_sum_pi_le_rpow_sum_integral`,
  `ProbabilityTheory.integral_norm_sum_pi_le_two_sqrt_two_rpow_sum_integral`: product-measure
  vector $\ell_p$ expectation bounds for centered fluctuations ($1 \le p \le 2$).
- `ProbabilityTheory.integral_norm_minibatch_sub_le`,
  `ProbabilityTheory.integral_norm_minibatch_sub_le_two_sqrt_two`: $p$-BCM mini-batch sample-mean
  deviation bounds with rates $2 \sigma / b^{1 - 1/p}$ and $2 \sqrt{2} \sigma / b^{1 - 1/p}$.
- `ProbabilityTheory.exists_nontrivial_minibatch_rademacher_bool`,
  `ProbabilityTheory.exists_biased_minibatch_counterexample_bool`: fair-coin examples on `Bool`
  illustrating the bound and showing necessity of the zero-mean hypothesis.

## References

* Yanpeng Liang, Luo Luo, *On the Complexity of Finding Stationary Points in Stochastic $(L_0,
  L_1)$-Smooth Nonconvex Optimization*, arXiv:2610.21692 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Deterministic $\ell_2 \le \ell_p$ and Hilbert-space Rademacher averages -/

section DeterministicRademacher

/-- Deterministic $\ell_2 \le \ell_p$ comparison for nonnegative finite families: for any finite
index type `ι`, `a : ι → ℝ` with `∀ i, 0 ≤ a i`, and `0 < p ≤ 2`,
`√(∑ i, a i ^ 2) ≤ (∑ i, a i ^ p) ^ (1 / p)`. -/
theorem sqrt_sum_sq_le_rpow_sum_rpow {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) :
    Real.sqrt (∑ i : ι, a i ^ 2) ≤ (∑ i : ι, a i ^ p) ^ (1 / p) := by
  set S : ℝ := ∑ i : ι, a i ^ p
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) p
  rcases eq_or_lt_of_le hS_nonneg with hS_zero | hS_pos
  · have ha_zero : ∀ i : ι, a i = 0 := fun i ↦ by
      have hip : a i ^ p = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Real.rpow_nonneg (ha j) p).mp hS_zero.symm
          i (Finset.mem_univ i)
      by_contra hne
      have hpos : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos p).ne' hip
    simp only [ha_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Real.sqrt_zero]
    exact Real.rpow_nonneg hS_nonneg (1 / p)
  · set R : ℝ := S ^ (1 / p)
    have hR_pos : 0 < R := Real.rpow_pos_of_pos hS_pos (1 / p)
    have hRp : R ^ p = S := by
      rw [← Real.rpow_mul hS_pos.le, one_div_mul_cancel hp₀.ne', Real.rpow_one]
    refine Real.sqrt_le_iff.mpr ⟨hR_pos.le, ?_⟩
    have hdiv_le : ∑ i : ι, (a i / R) ^ 2 ≤ 1 := by
      calc ∑ i : ι, (a i / R) ^ 2
          ≤ ∑ i : ι, (a i / R) ^ p := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rcases eq_or_lt_of_le (ha i) with hai | hai
            · simp [← hai, Real.zero_rpow hp₀.ne']
            · have hu_pos : 0 < a i / R := div_pos hai hR_pos
              have hu_le : a i / R ≤ 1 := by
                refine (div_le_one hR_pos).mpr ?_
                have hle : a i ^ p ≤ S :=
                  Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (ha j) p) (Finset.mem_univ i)
                calc a i = (a i ^ p) ^ (1 / p) := by
                      rw [← Real.rpow_mul (ha i), mul_one_div_cancel hp₀.ne', Real.rpow_one]
                  _ ≤ S ^ (1 / p) :=
                      Real.rpow_le_rpow (Real.rpow_nonneg (ha i) p) hle (by positivity)
              simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le hp₂
        _ = (∑ i : ι, a i ^ p) / R ^ p := by
            simp_rw [Real.div_rpow (ha _) hR_pos.le]
            rw [← Finset.sum_div]
        _ = 1 := by rw [hRp, div_self hS_pos.ne']
    have hmul := mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg R)
    have hsum_eq : (∑ i : ι, (a i / R) ^ 2) * R ^ 2 = ∑ i : ι, a i ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hR_pos.ne']
    rwa [hsum_eq, one_mul] at hmul

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact Rademacher orthogonality in a real inner product space: summing the squared norm of
$\sum_{i=0}^{b-1} \varepsilon_i v_i$ over all sign vectors $\varepsilon \in \{\pm 1\}^b$ yields
$2^b \sum_{i=0}^{b-1} \|v_i\|^2$. -/
theorem rademacher_sum_norm_sq {b : ℕ} (v : Fin b → H) :
    ∑ ε : Fin b → Bool, ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • v i‖ ^ 2 =
      (2 : ℝ) ^ b * ∑ i : Fin b, ‖v i‖ ^ 2 := by
  induction b with
  | zero => simp
  | succ n ih =>
    let e : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool :=
      { toFun := fun ε ↦ (fun i ↦ ε i.castSucc, ε (Fin.last n))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun ε ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc]
        right_inv := fun ⟨ε₀, s⟩ ↦ by ext i <;> simp [Fin.snoc] }
    rw [Fintype.sum_equiv e _ (fun p ↦
      ‖∑ i : Fin (n + 1), (if e.symm p i then (1 : ℝ) else -1) • v i‖ ^ 2)
      (fun ε ↦ by simp), Fintype.sum_prod_type]
    have hstep : ∀ ε₀ : Fin n → Bool,
        (∑ s : Bool,
          ‖∑ i : Fin (n + 1), (if e.symm (ε₀, s) i then (1 : ℝ) else -1) • v i‖ ^ 2) =
        2 * ‖∑ i : Fin n, (if ε₀ i then (1 : ℝ) else -1) • v i.castSucc‖ ^ 2 +
          2 * ‖v (Fin.last n)‖ ^ 2 := fun ε₀ ↦ by
      set u : H := ∑ i : Fin n, (if ε₀ i then (1 : ℝ) else -1) • v i.castSucc
      set w : H := v (Fin.last n)
      rw [Fintype.sum_bool]
      have htrue : (∑ i : Fin (n + 1), (if e.symm (ε₀, true) i then (1 : ℝ) else -1) • v i) =
          u + w := by
        rw [Fin.sum_univ_castSucc]
        simp [e, Fin.snoc, u, w]
      have hfalse : (∑ i : Fin (n + 1), (if e.symm (ε₀, false) i then (1 : ℝ) else -1) • v i) =
          u - w := by
        rw [Fin.sum_univ_castSucc, sub_eq_add_neg]
        simp [e, Fin.snoc, u, w]
      rw [htrue, hfalse, norm_add_sq_real, norm_sub_sq_real]
      ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih (fun i ↦ v i.castSucc), Finset.sum_const,
      Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Fin.sum_univ_castSucc, pow_succ]
    push_cast
    ring

/-- Cauchy–Schwarz Rademacher average bound in a real inner product space:
$2^{-b} \sum_{\varepsilon \in \{\pm 1\}^b} \|\sum_{i=0}^{b-1} \varepsilon_i v_i\| \le
\sqrt{\sum_{i=0}^{b-1} \|v_i\|^2}$. -/
theorem rademacher_avg_norm_sum_le_sqrt {b : ℕ} (v : Fin b → H) :
    ((2 : ℝ) ^ b)⁻¹ *
        ∑ ε : Fin b → Bool, ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • v i‖ ≤
      Real.sqrt (∑ i : Fin b, ‖v i‖ ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin b → Bool))
    (fun _ ↦ (1 : ℝ)) (fun ε ↦ ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • v i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat, rademacher_sum_norm_sq] at hcs
  refine Real.le_sqrt_of_sq_le ?_
  have hpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  rw [mul_pow, inv_pow, inv_mul_le_iff₀ (pow_pos hpos 2)]
  nlinarith

/-- Hilbert-space Rademacher average $\ell_p$ bound for $0 < p \le 2$:
$2^{-b} \sum_{\varepsilon \in \{\pm 1\}^b} \|\sum_{i=0}^{b-1} \varepsilon_i v_i\| \le
(\sum_{i=0}^{b-1} \|v_i\|^p)^{1/p}$. -/
theorem rademacher_avg_norm_sum_le_lp {b : ℕ} (v : Fin b → H) {p : ℝ}
    (hp₀ : 0 < p) (hp₂ : p ≤ 2) :
    ((2 : ℝ) ^ b)⁻¹ *
        ∑ ε : Fin b → Bool, ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • v i‖ ≤
      (∑ i : Fin b, ‖v i‖ ^ p) ^ (1 / p) :=
  (rademacher_avg_norm_sum_le_sqrt v).trans
    (sqrt_sum_sq_le_rpow_sum_rpow (fun i ↦ norm_nonneg (v i)) hp₀ hp₂)

end DeterministicRademacher

/-! ### 2. Product-measure Rademacher symmetrization and $p$-BCM mini-batch concentration -/

section ProductSymmetrizationHelpers

private lemma le_one_add_rpow_of_one_le {u p : ℝ} (hu : 0 ≤ u) (hp : 1 ≤ p) :
    u ≤ 1 + u ^ p := by
  rcases le_or_gt u 1 with hu1 | hu1
  · linarith [Real.rpow_nonneg hu p]
  · have hup : u ≤ u ^ p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu1.le hp
    linarith

private lemma rpow_le_one_add_of_le_one {s q : ℝ} (hs : 0 ≤ s) (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    s ^ q ≤ 1 + s := by
  rcases le_or_gt s 1 with hs1 | hs1
  · linarith [Real.rpow_le_one hs hs1 hq₀.le]
  · have hsq : s ^ q ≤ s := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hs1.le hq₁
    linarith

private lemma integrable_comp_measurePreserving {α β F : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup F] {μa : Measure α} {μb : Measure β} {e : α → β}
    (he : MeasurePreserving e μa μb) {g : β → F} (hg : Integrable g μb) :
    Integrable (fun a ↦ g (e a)) μa := by
  have hg_map : Integrable g (μa.map e) := by rwa [he.map_eq]
  exact (integrable_map_measure hg_map.aestronglyMeasurable he.measurable.aemeasurable).mp hg_map

private lemma integral_comp_measurePreserving {α β F : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μa : Measure α} {μb : Measure β} {e : α → β}
    (he : MeasurePreserving e μa μb) {g : β → F} (hg : Integrable g μb) :
    ∫ a, g (e a) ∂μa = ∫ b, g b ∂μb := by
  have hg_map : Integrable g (μa.map e) := by rwa [he.map_eq]
  exact (integral_map he.measurable.aemeasurable hg_map.aestronglyMeasurable).symm.trans
    (by rw [he.map_eq])

private lemma measurePreserving_swap_prod_pi {E : Type*} [MeasurableSpace E] {b : ℕ}
    (ν : Fin b → Measure E) [∀ i, SigmaFinite (ν i)] (ε : Fin b → Bool) :
    MeasurePreserving
      (fun p : (Fin b → E) × (Fin b → E) ↦
        (fun i ↦ if ε i then p.1 i else p.2 i, fun i ↦ if ε i then p.2 i else p.1 i))
      ((Measure.pi ν).prod (Measure.pi ν)) ((Measure.pi ν).prod (Measure.pi ν)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow E E (Fin b)
  have he := measurePreserving_arrowProdEquivProdArrow E E (Fin b) ν ν
  let sw : (i : Fin b) → E × E → E × E := fun i ↦ if ε i then id else Prod.swap
  have hsw : ∀ i, MeasurePreserving (sw i) ((ν i).prod (ν i)) ((ν i).prod (ν i)) := fun i ↦ by
    cases hε : ε i
    · simpa [sw, hε] using Measure.measurePreserving_swap (μ := ν i) (ν := ν i)
    · simpa [sw, hε] using MeasurePreserving.id ((ν i).prod (ν i))
  have hcomp := he.comp ((measurePreserving_pi _ _ hsw).comp he.symm)
  convert hcomp using 1
  ext p i <;> cases hε : ε i <;> simp [sw, hε, MeasurableEquiv.arrowProdEquivProdArrow]

end ProductSymmetrizationHelpers

section BanachSymmetrization

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

private lemma integral_norm_sum_pi_homogeneous_le_two_mul_rademacher {b : ℕ}
    (ν : Fin b → Measure H) [∀ i, IsProbabilityMeasure (ν i)]
    (hν_int : ∀ i, Integrable (id : H → H) (ν i))
    (hν_mean : ∀ i, ∫ x, x ∂(ν i) = 0) :
    ∫ x : Fin b → H, ‖∑ i : Fin b, x i‖ ∂(Measure.pi ν) ≤
      2 * (((2 : ℝ) ^ b)⁻¹ *
        ∑ ε : Fin b → Bool,
          ∫ x : Fin b → H,
            ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • x i‖ ∂(Measure.pi ν)) := by
  set P : Measure (Fin b → H) := Measure.pi ν
  have hcoord_int : ∀ i : Fin b, Integrable (fun x : Fin b → H ↦ x i) P := fun i ↦
    integrable_comp_measurePreserving (measurePreserving_eval ν i) (hν_int i)
  have hsum_int : Integrable (fun x : Fin b → H ↦ ∑ i : Fin b, x i) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hcoord_int i
  have hsum_mean : ∫ y : Fin b → H, (∑ i : Fin b, y i) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact (integral_comp_measurePreserving (measurePreserving_eval ν i) (hν_int i)).trans
      (hν_mean i)
  have hfst_int : Integrable (fun p : (Fin b → H) × (Fin b → H) ↦ ∑ i : Fin b, p.1 i)
      (P.prod P) :=
    integrable_comp_measurePreserving (measurePreserving_fst (μ := P) (ν := P)) hsum_int
  have hsnd_int : Integrable (fun p : (Fin b → H) × (Fin b → H) ↦ ∑ i : Fin b, p.2 i)
      (P.prod P) :=
    integrable_comp_measurePreserving (measurePreserving_snd (μ := P) (ν := P)) hsum_int
  have hdiff_int :
      Integrable (fun p : (Fin b → H) × (Fin b → H) ↦ ‖∑ i : Fin b, (p.1 i - p.2 i)‖)
        (P.prod P) := by
    simp_rw [Finset.sum_sub_distrib]
    exact (hfst_int.sub hsnd_int).norm
  have hdesym : ∫ x : Fin b → H, ‖∑ i : Fin b, x i‖ ∂P ≤
      ∫ p : (Fin b → H) × (Fin b → H), ‖∑ i : Fin b, (p.1 i - p.2 i)‖ ∂(P.prod P) := by
    rw [integral_prod _ hdiff_int]
    refine integral_mono hsum_int.norm hdiff_int.integral_prod_left fun x ↦ ?_
    have hx_eq : ∑ i : Fin b, x i = ∫ y : Fin b → H, (∑ i : Fin b, (x i - y i)) ∂P := by
      simp_rw [Finset.sum_sub_distrib]
      rw [integral_sub (integrable_const _) hsum_int, integral_const, probReal_univ, one_smul,
        hsum_mean, sub_zero]
    calc ‖∑ i : Fin b, x i‖
        = ‖∫ y : Fin b → H, (∑ i : Fin b, (x i - y i)) ∂P‖ := congrArg norm hx_eq
      _ ≤ ∫ y : Fin b → H, ‖∑ i : Fin b, (x i - y i)‖ ∂P := norm_integral_le_integral_norm _
  have hcont_diff :
      Continuous (fun p : (Fin b → H) × (Fin b → H) ↦ ‖∑ i : Fin b, (p.1 i - p.2 i)‖) :=
    continuous_norm.comp (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).sub ((continuous_apply i).comp continuous_snd))
  have hper_sign : ∀ ε : Fin b → Bool,
      ∫ p : (Fin b → H) × (Fin b → H), ‖∑ i : Fin b, (p.1 i - p.2 i)‖ ∂(P.prod P) ≤
        2 * ∫ x : Fin b → H,
          ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • x i‖ ∂P := fun ε ↦ by
    have hmp := measurePreserving_swap_prod_pi ν ε
    have hswap :
        ∫ p : (Fin b → H) × (Fin b → H), ‖∑ i : Fin b, (p.1 i - p.2 i)‖ ∂(P.prod P) =
          ∫ p : (Fin b → H) × (Fin b → H),
            ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • (p.1 i - p.2 i)‖ ∂(P.prod P) := by
      have h1 := integral_map hmp.measurable.aemeasurable hcont_diff.aestronglyMeasurable
        (μ := P.prod P)
      rw [hmp.map_eq] at h1
      refine h1.trans (integral_congr_ae (.of_forall fun p ↦ congrArg norm ?_))
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases hε : ε i <;> simp [hε]
    have hε_vec_int : Integrable
        (fun x : Fin b → H ↦ ∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • x i) P :=
      integrable_finsetSum Finset.univ fun i _ ↦
        (hcoord_int i).smul (if ε i then (1 : ℝ) else -1)
    have hε_int : Integrable
        (fun x : Fin b → H ↦ ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • x i‖) P :=
      hε_vec_int.norm
    have hε_fst : Integrable
        (fun p : (Fin b → H) × (Fin b → H) ↦
          ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • p.1 i‖) (P.prod P) :=
      integrable_comp_measurePreserving (measurePreserving_fst (μ := P) (ν := P)) hε_int
    have hε_snd : Integrable
        (fun p : (Fin b → H) × (Fin b → H) ↦
          ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • p.2 i‖) (P.prod P) :=
      integrable_comp_measurePreserving (measurePreserving_snd (μ := P) (ν := P)) hε_int
    have hε_diff_int : Integrable
        (fun p : (Fin b → H) × (Fin b → H) ↦
          ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • (p.1 i - p.2 i)‖) (P.prod P) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]
      exact ((integrable_comp_measurePreserving (measurePreserving_fst (μ := P) (ν := P))
          hε_vec_int).sub
        (integrable_comp_measurePreserving (measurePreserving_snd (μ := P) (ν := P))
          hε_vec_int)).norm
    rw [hswap]
    calc ∫ p : (Fin b → H) × (Fin b → H),
            ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • (p.1 i - p.2 i)‖ ∂(P.prod P)
        ≤ ∫ p : (Fin b → H) × (Fin b → H),
            (‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • p.1 i‖ +
              ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • p.2 i‖) ∂(P.prod P) := by
          refine integral_mono hε_diff_int (hε_fst.add hε_snd) fun p ↦ ?_
          simp_rw [smul_sub, Finset.sum_sub_distrib]
          exact norm_sub_le _ _
      _ = (∫ p : (Fin b → H) × (Fin b → H),
            ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • p.1 i‖ ∂(P.prod P)) +
          ∫ p : (Fin b → H) × (Fin b → H),
            ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • p.2 i‖ ∂(P.prod P) :=
          integral_add hε_fst hε_snd
      _ = 2 * ∫ x : Fin b → H, ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • x i‖ ∂P := by
          rw [integral_comp_measurePreserving (measurePreserving_fst (μ := P) (ν := P)) hε_int,
            integral_comp_measurePreserving (measurePreserving_snd (μ := P) (ν := P)) hε_int,
            two_mul]
  have hsum_le :
      (2 : ℝ) ^ b *
          ∫ p : (Fin b → H) × (Fin b → H), ‖∑ i : Fin b, (p.1 i - p.2 i)‖ ∂(P.prod P) ≤
        ∑ ε : Fin b → Bool,
          2 * ∫ x : Fin b → H, ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • x i‖ ∂P := by
    calc (2 : ℝ) ^ b *
            ∫ p : (Fin b → H) × (Fin b → H), ‖∑ i : Fin b, (p.1 i - p.2 i)‖ ∂(P.prod P)
        = ∑ _ε : Fin b → Bool,
            ∫ p : (Fin b → H) × (Fin b → H), ‖∑ i : Fin b, (p.1 i - p.2 i)‖ ∂(P.prod P) := by
          simp [Fintype.card_pi, Fintype.card_bool]
      _ ≤ ∑ ε : Fin b → Bool,
            2 * ∫ x : Fin b → H, ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • x i‖ ∂P :=
          Finset.sum_le_sum fun ε _ ↦ hper_sign ε
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ b)⁻¹)
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, ← Finset.mul_sum] at hmul
  exact hdesym.trans (by linarith)

/-- Product-measure Rademacher symmetrization in a real separable Banach space: for independent
coordinates $\omega_i \sim \mu_i$ and measurable integrable zero-mean maps $\delta_i : Z_i \to H$,
$\int \|\sum_i \delta_i(\omega_i)\| \, d(\bigotimes_i \mu_i) \le
2 \cdot 2^{-b} \sum_{\varepsilon \in \{\pm 1\}^b}
\int \|\sum_i \varepsilon_i \delta_i(\omega_i)\| \, d(\bigotimes_i \mu_i)$. -/
theorem integral_norm_sum_pi_le_two_mul_rademacher {b : ℕ} {Z : Fin b → Type*}
    [∀ i, MeasurableSpace (Z i)] {μ : ∀ i, Measure (Z i)} [∀ i, IsProbabilityMeasure (μ i)]
    {δ : ∀ i, Z i → H} (hδ_meas : ∀ i, Measurable (δ i))
    (hδ_int : ∀ i, Integrable (δ i) (μ i))
    (hδ_mean : ∀ i, ∫ z, δ i z ∂(μ i) = 0) :
    ∫ ω, ‖∑ i : Fin b, δ i (ω i)‖ ∂(Measure.pi μ) ≤
      2 * (((2 : ℝ) ^ b)⁻¹ *
        ∑ ε : Fin b → Bool,
          ∫ ω, ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • δ i (ω i)‖ ∂(Measure.pi μ)) := by
  let ν : Fin b → Measure H := fun i ↦ (μ i).map (δ i)
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hδ_meas i).aemeasurable).mpr inferInstance
  let Φ : (∀ i : Fin b, Z i) → (Fin b → H) := fun ω i ↦ δ i (ω i)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun i ↦ (hδ_meas i).comp (measurable_pi_apply i)
  have hmap : (Measure.pi μ).map Φ = Measure.pi ν :=
    Measure.pi_map_pi fun i ↦ (hδ_meas i).aemeasurable
  have hν_int : ∀ i, Integrable (id : H → H) (ν i) := fun i ↦
    (integrable_map_measure aestronglyMeasurable_id (hδ_meas i).aemeasurable).mpr (hδ_int i)
  have hν_mean : ∀ i, ∫ x, x ∂(ν i) = 0 := fun i ↦
    (integral_map (hδ_meas i).aemeasurable aestronglyMeasurable_id).trans (hδ_mean i)
  have hlhs : ∫ ω, ‖∑ i : Fin b, δ i (ω i)‖ ∂(Measure.pi μ) =
      ∫ x : Fin b → H, ‖∑ i : Fin b, x i‖ ∂(Measure.pi ν) := by
    rw [← hmap]
    symm
    exact integral_map hΦ_meas.aemeasurable
      (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦
        continuous_apply i)).aestronglyMeasurable
  have hrhs : ∀ ε : Fin b → Bool,
      ∫ ω, ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • δ i (ω i)‖ ∂(Measure.pi μ) =
        ∫ x : Fin b → H, ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • x i‖ ∂(Measure.pi ν) :=
    fun ε ↦ by
      rw [← hmap]
      symm
      exact integral_map hΦ_meas.aemeasurable
        (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦
          continuous_const.smul (continuous_apply i))).aestronglyMeasurable
  rw [hlhs]
  simp_rw [hrhs]
  exact integral_norm_sum_pi_homogeneous_le_two_mul_rademacher ν hν_int hν_mean

end BanachSymmetrization

section LpJensenPi

variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]

private lemma integrable_rpow_sum_norm_rpow_pi {b : ℕ} {Z : Fin b → Type*}
    [∀ i, MeasurableSpace (Z i)] {μ : ∀ i, Measure (Z i)} [∀ i, IsProbabilityMeasure (μ i)]
    {δ : ∀ i, Z i → H} {p : ℝ} (hp₁ : 1 ≤ p)
    (hδ_meas : ∀ i, Measurable (δ i))
    (hδ_int : ∀ i, Integrable (fun z ↦ ‖δ i z‖ ^ p) (μ i)) :
    Integrable (fun ω : ∀ i, Z i ↦ (∑ i : Fin b, ‖δ i (ω i)‖ ^ p) ^ (1 / p))
      (Measure.pi μ) := by
  have hp_pos : 0 < p := by linarith
  have hS_int : Integrable (fun ω : ∀ i, Z i ↦ ∑ i : Fin b, ‖δ i (ω i)‖ ^ p)
      (Measure.pi μ) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_comp_measurePreserving (measurePreserving_eval μ i) (hδ_int i)
  have hS_meas : Measurable (fun ω : ∀ i, Z i ↦ ∑ i : Fin b, ‖δ i (ω i)‖ ^ p) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      ((continuous_norm.measurable.comp (hδ_meas i)).comp (measurable_pi_apply i)).pow_const p
  refine ((integrable_const (1 : ℝ)).add hS_int).mono'
    (hS_meas.pow_const (1 / p)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  have hS_nn : 0 ≤ ∑ i : Fin b, ‖δ i (ω i)‖ ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hS_nn (1 / p))]
  exact rpow_le_one_add_of_le_one hS_nn (one_div_pos.mpr hp_pos)
    (div_le_one_of_le₀ hp₁ hp_pos.le)

/-- Concave Jensen bound for the $\ell_p$ norm functional on a product probability space: for
$1 \le p$ and measurable maps $\delta_i : Z_i \to H$ with integrable $p$-th moments,
$\int (\sum_i \|\delta_i(\omega_i)\|^p)^{1/p} \, d(\bigotimes_i \mu_i) \le
(\sum_i \int \|\delta_i(z)\|^p \, d\mu_i(z))^{1/p}$. -/
theorem integral_rpow_sum_norm_rpow_pi_le {b : ℕ} {Z : Fin b → Type*}
    [∀ i, MeasurableSpace (Z i)] {μ : ∀ i, Measure (Z i)} [∀ i, IsProbabilityMeasure (μ i)]
    {δ : ∀ i, Z i → H} {p : ℝ} (hp₁ : 1 ≤ p)
    (hδ_meas : ∀ i, Measurable (δ i))
    (hδ_int : ∀ i, Integrable (fun z ↦ ‖δ i z‖ ^ p) (μ i)) :
    ∫ ω, (∑ i : Fin b, ‖δ i (ω i)‖ ^ p) ^ (1 / p) ∂(Measure.pi μ) ≤
      (∑ i : Fin b, ∫ z, ‖δ i z‖ ^ p ∂(μ i)) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hq₀ : 0 ≤ 1 / p := by positivity
  have hq₁ : 1 / p ≤ 1 := div_le_one_of_le₀ hp₁ hp_pos.le
  have hcoord_int : ∀ i : Fin b, Integrable (fun ω : ∀ j, Z j ↦ ‖δ i (ω i)‖ ^ p)
      (Measure.pi μ) := fun i ↦
    integrable_comp_measurePreserving (measurePreserving_eval μ i) (hδ_int i)
  have hS_int : Integrable (fun ω : ∀ j, Z j ↦ ∑ i : Fin b, ‖δ i (ω i)‖ ^ p)
      (Measure.pi μ) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hcoord_int i
  have hSR_int := integrable_rpow_sum_norm_rpow_pi hp₁ hδ_meas hδ_int
  have hjensen := (Real.concaveOn_rpow hq₀ hq₁).le_map_integral
    ((continuous_id.rpow_const fun _ ↦ Or.inr hq₀).continuousOn)
    isClosed_Ici
    (.of_forall fun ω ↦ mem_Ici.mpr
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
    hS_int hSR_int
  have hsum_int_eq : ∫ ω, (∑ i : Fin b, ‖δ i (ω i)‖ ^ p) ∂(Measure.pi μ) =
      ∑ i : Fin b, ∫ z, ‖δ i z‖ ^ p ∂(μ i) := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact integral_comp_measurePreserving (measurePreserving_eval μ i) (hδ_int i)
  simpa only [Function.comp_def, hsum_int_eq] using hjensen

end LpJensenPi

section HilbertMiniBatch

private lemma integrable_of_integrable_norm_rpow {E α : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} {p : ℝ} (hp₁ : 1 ≤ p)
    (hf_meas : Measurable f) (hf_int : Integrable (fun a ↦ ‖f a‖ ^ p) μ) :
    Integrable f μ :=
  (((integrable_const (1 : ℝ)).add hf_int).mono' hf_meas.aestronglyMeasurable
    (.of_forall fun a ↦ by
      simp only [Pi.add_apply]
      exact le_one_add_rpow_of_one_le (norm_nonneg (f a)) hp₁))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Hilbert-space product-measure $\ell_p$ sum expectation bound ($1 \le p \le 2$): for
independent coordinates $\omega_i \sim \mu_i$ and measurable zero-mean maps $\delta_i : Z_i \to H$
with integrable $p$-th moments,
$\int \|\sum_i \delta_i(\omega_i)\| \, d(\bigotimes_i \mu_i) \le
2 \int (\sum_i \|\delta_i(\omega_i)\|^p)^{1/p} \, d(\bigotimes_i \mu_i)$. -/
theorem integral_norm_sum_pi_le_lp {b : ℕ} {Z : Fin b → Type*}
    [∀ i, MeasurableSpace (Z i)] {μ : ∀ i, Measure (Z i)} [∀ i, IsProbabilityMeasure (μ i)]
    {δ : ∀ i, Z i → H} {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (hδ_meas : ∀ i, Measurable (δ i))
    (hδ_int : ∀ i, Integrable (fun z ↦ ‖δ i z‖ ^ p) (μ i))
    (hδ_mean : ∀ i, ∫ z, δ i z ∂(μ i) = 0) :
    ∫ ω, ‖∑ i : Fin b, δ i (ω i)‖ ∂(Measure.pi μ) ≤
      2 * ∫ ω, (∑ i : Fin b, ‖δ i (ω i)‖ ^ p) ^ (1 / p) ∂(Measure.pi μ) := by
  have hp₀ : 0 < p := by linarith
  have hδ_L1 : ∀ i, Integrable (δ i) (μ i) := fun i ↦
    integrable_of_integrable_norm_rpow hp₁ (hδ_meas i) (hδ_int i)
  have hsym := integral_norm_sum_pi_le_two_mul_rademacher hδ_meas hδ_L1 hδ_mean
  have hcoord_L1 : ∀ i : Fin b, Integrable (fun ω : ∀ j, Z j ↦ δ i (ω i)) (Measure.pi μ) :=
    fun i ↦ integrable_comp_measurePreserving (measurePreserving_eval μ i) (hδ_L1 i)
  have hε_int : ∀ ε : Fin b → Bool,
      Integrable (fun ω : ∀ j, Z j ↦
        ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • δ i (ω i)‖) (Measure.pi μ) := fun ε ↦
    (integrable_finsetSum Finset.univ fun i _ ↦
      (hcoord_L1 i).smul (if ε i then (1 : ℝ) else -1)).norm
  have hrad_eq :
      ((2 : ℝ) ^ b)⁻¹ *
          ∑ ε : Fin b → Bool,
            ∫ ω, ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • δ i (ω i)‖ ∂(Measure.pi μ) =
        ∫ ω, ((2 : ℝ) ^ b)⁻¹ *
          ∑ ε : Fin b → Bool,
            ‖∑ i : Fin b, (if ε i then (1 : ℝ) else -1) • δ i (ω i)‖ ∂(Measure.pi μ) := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun ε _ ↦ hε_int ε]
  rw [hrad_eq] at hsym
  refine hsym.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact integral_mono
    ((integrable_finsetSum Finset.univ fun ε _ ↦ hε_int ε).const_mul ((2 : ℝ) ^ b)⁻¹)
    (integrable_rpow_sum_norm_rpow_pi hp₁ hδ_meas hδ_int)
    fun ω ↦ rademacher_avg_norm_sum_le_lp (fun i ↦ δ i (ω i)) hp₀ hp₂

/-- Variant of `ProbabilityTheory.integral_norm_sum_pi_le_lp` with constant $2 \sqrt{2}$:
$\int \|\sum_i \delta_i(\omega_i)\| \, d(\bigotimes_i \mu_i) \le
2 \sqrt{2} \int (\sum_i \|\delta_i(\omega_i)\|^p)^{1/p} \, d(\bigotimes_i \mu_i)$. -/
theorem integral_norm_sum_pi_le_two_sqrt_two_lp {b : ℕ} {Z : Fin b → Type*}
    [∀ i, MeasurableSpace (Z i)] {μ : ∀ i, Measure (Z i)} [∀ i, IsProbabilityMeasure (μ i)]
    {δ : ∀ i, Z i → H} {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (hδ_meas : ∀ i, Measurable (δ i))
    (hδ_int : ∀ i, Integrable (fun z ↦ ‖δ i z‖ ^ p) (μ i))
    (hδ_mean : ∀ i, ∫ z, δ i z ∂(μ i) = 0) :
    ∫ ω, ‖∑ i : Fin b, δ i (ω i)‖ ∂(Measure.pi μ) ≤
      2 * Real.sqrt 2 * ∫ ω, (∑ i : Fin b, ‖δ i (ω i)‖ ^ p) ^ (1 / p) ∂(Measure.pi μ) := by
  refine (integral_norm_sum_pi_le_lp hp₁ hp₂ hδ_meas hδ_int hδ_mean).trans ?_
  have hint_nn : 0 ≤ ∫ ω, (∑ i : Fin b, ‖δ i (ω i)‖ ^ p) ^ (1 / p) ∂(Measure.pi μ) :=
    integral_nonneg fun ω ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (1 / p)
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  nlinarith

/-- Product-measure $L^p$ moment bound for independent centered Hilbert-space fluctuations
($1 \le p \le 2$):
$\int \|\sum_i \delta_i(\omega_i)\| \, d(\bigotimes_i \mu_i) \le
2 (\sum_i \int \|\delta_i(z)\|^p \, d\mu_i(z))^{1/p}$. -/
theorem integral_norm_sum_pi_le_rpow_sum_integral {b : ℕ} {Z : Fin b → Type*}
    [∀ i, MeasurableSpace (Z i)] {μ : ∀ i, Measure (Z i)} [∀ i, IsProbabilityMeasure (μ i)]
    {δ : ∀ i, Z i → H} {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (hδ_meas : ∀ i, Measurable (δ i))
    (hδ_int : ∀ i, Integrable (fun z ↦ ‖δ i z‖ ^ p) (μ i))
    (hδ_mean : ∀ i, ∫ z, δ i z ∂(μ i) = 0) :
    ∫ ω, ‖∑ i : Fin b, δ i (ω i)‖ ∂(Measure.pi μ) ≤
      2 * (∑ i : Fin b, ∫ z, ‖δ i z‖ ^ p ∂(μ i)) ^ (1 / p) :=
  (integral_norm_sum_pi_le_lp hp₁ hp₂ hδ_meas hδ_int hδ_mean).trans
    (mul_le_mul_of_nonneg_left (integral_rpow_sum_norm_rpow_pi_le hp₁ hδ_meas hδ_int) zero_le_two)

/-- Variant of `ProbabilityTheory.integral_norm_sum_pi_le_rpow_sum_integral` with constant
$2 \sqrt{2}$:
$\int \|\sum_i \delta_i(\omega_i)\| \, d(\bigotimes_i \mu_i) \le
2 \sqrt{2} (\sum_i \int \|\delta_i(z)\|^p \, d\mu_i(z))^{1/p}$. -/
theorem integral_norm_sum_pi_le_two_sqrt_two_rpow_sum_integral {b : ℕ} {Z : Fin b → Type*}
    [∀ i, MeasurableSpace (Z i)] {μ : ∀ i, Measure (Z i)} [∀ i, IsProbabilityMeasure (μ i)]
    {δ : ∀ i, Z i → H} {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (hδ_meas : ∀ i, Measurable (δ i))
    (hδ_int : ∀ i, Integrable (fun z ↦ ‖δ i z‖ ^ p) (μ i))
    (hδ_mean : ∀ i, ∫ z, δ i z ∂(μ i) = 0) :
    ∫ ω, ‖∑ i : Fin b, δ i (ω i)‖ ∂(Measure.pi μ) ≤
      2 * Real.sqrt 2 * (∑ i : Fin b, ∫ z, ‖δ i z‖ ^ p ∂(μ i)) ^ (1 / p) :=
  (integral_norm_sum_pi_le_two_sqrt_two_lp hp₁ hp₂ hδ_meas hδ_int hδ_mean).trans
    (mul_le_mul_of_nonneg_left (integral_rpow_sum_norm_rpow_pi_le hp₁ hδ_meas hδ_int)
      (by positivity))

/-- Mini-batch i.i.d. sample-mean $p$-BCM concentration inequality in a real inner product space:
if $g : Z \to H$ is measurable on a probability space $(Z, D)$ with mean $\int g \, dD = m$ and
$p$-th central moment $\int \|g(z) - m\|^p \, dD(z) \le \sigma^p$ ($1 < p \le 2$, $\sigma \ge 0$),
then for any mini-batch size $b \ge 1$,
$\int \|b^{-1} \sum_{i=0}^{b-1} g(\omega_i) - m\| \, dD^{\otimes b}(\omega) \le
2 \sigma / b^{1 - 1/p}$. -/
theorem integral_norm_minibatch_sub_le {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    [IsProbabilityMeasure D] {g : Z → H} {m : H} {b : ℕ} {p σ : ℝ}
    (hb : 1 ≤ b) (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hσ : 0 ≤ σ)
    (hg_meas : Measurable g)
    (hg_int : Integrable (fun z ↦ ‖g z - m‖ ^ p) D)
    (hg_mean : ∫ z, g z ∂D = m)
    (hg_bcm : ∫ z, ‖g z - m‖ ^ p ∂D ≤ σ ^ p) :
    ∫ ω : Fin b → Z, ‖(b : ℝ)⁻¹ • (∑ i : Fin b, g (ω i)) - m‖ ∂(Measure.pi fun _ : Fin b ↦ D) ≤
      2 * σ / (b : ℝ) ^ (1 - 1 / p) := by
  have hp₀ : 0 < p := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  let δ : Z → H := fun z ↦ g z - m
  have hδ_meas : Measurable δ := (continuous_sub_right m).measurable.comp hg_meas
  have hδ_L1 : Integrable δ D := integrable_of_integrable_norm_rpow hp₁.le hδ_meas hg_int
  have hg_L1 : Integrable g D := by
    refine (hδ_L1.add (integrable_const m)).congr (.of_forall fun z ↦ ?_)
    simp [δ]
  have hδ_mean : ∫ z, δ z ∂D = 0 := by
    rw [show δ = fun z ↦ g z - m from rfl, integral_sub hg_L1 (integrable_const m),
      hg_mean, integral_const, probReal_univ, one_smul, sub_self]
  have hnorm_eq : ∀ ω : Fin b → Z,
      ‖(b : ℝ)⁻¹ • (∑ i : Fin b, g (ω i)) - m‖ =
        (b : ℝ)⁻¹ * ‖∑ i : Fin b, δ (ω i)‖ := fun ω ↦ by
    have hvec : (b : ℝ)⁻¹ • (∑ i : Fin b, g (ω i)) - m =
        (b : ℝ)⁻¹ • ∑ i : Fin b, δ (ω i) := by
      simp_rw [δ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul]
    rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le)]
  simp_rw [hnorm_eq]
  rw [integral_const_mul]
  have hsum_bound := integral_norm_sum_pi_le_rpow_sum_integral
    (μ := fun _ : Fin b ↦ D) (δ := fun _ ↦ δ) hp₁.le hp₂
    (fun _ ↦ hδ_meas) (fun _ ↦ hg_int) (fun _ ↦ hδ_mean)
  have hmom_nn : 0 ≤ ∫ z, ‖δ z‖ ^ p ∂D :=
    integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hrpow_bound :
      (∑ _i : Fin b, ∫ z, ‖δ z‖ ^ p ∂D) ^ (1 / p) ≤ (b : ℝ) ^ (1 / p) * σ := by
    calc (∑ _i : Fin b, ∫ z, ‖δ z‖ ^ p ∂D) ^ (1 / p)
        = ((b : ℝ) * ∫ z, ‖δ z‖ ^ p ∂D) ^ (1 / p) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((b : ℝ) * σ ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (mul_nonneg hb_pos.le hmom_nn)
            (mul_le_mul_of_nonneg_left hg_bcm hb_pos.le) (by positivity)
      _ = (b : ℝ) ^ (1 / p) * (σ ^ p) ^ (1 / p) :=
          Real.mul_rpow hb_pos.le (Real.rpow_nonneg hσ p)
      _ = (b : ℝ) ^ (1 / p) * σ := by
          rw [← Real.rpow_mul hσ, mul_one_div_cancel hp₀.ne', Real.rpow_one]
  calc (b : ℝ)⁻¹ * ∫ ω : Fin b → Z, ‖∑ i : Fin b, δ (ω i)‖ ∂(Measure.pi fun _ : Fin b ↦ D)
      ≤ (b : ℝ)⁻¹ * (2 * ((b : ℝ) ^ (1 / p) * σ)) :=
        mul_le_mul_of_nonneg_left
          (hsum_bound.trans (mul_le_mul_of_nonneg_left hrpow_bound zero_le_two))
          (inv_nonneg.mpr hb_pos.le)
    _ = 2 * σ * ((b : ℝ) ^ (1 / p) / (b : ℝ) ^ (1 : ℝ)) := by
        rw [Real.rpow_one]; ring
    _ = 2 * σ * (b : ℝ) ^ (1 / p - 1) := by
        rw [← Real.rpow_sub hb_pos]
    _ = 2 * σ / (b : ℝ) ^ (1 - 1 / p) := by
        have hexp : (1 / p - 1 : ℝ) = -(1 - 1 / p) := by ring
        rw [hexp, Real.rpow_neg hb_pos.le, ← div_eq_mul_inv]

/-- Variant of `ProbabilityTheory.integral_norm_minibatch_sub_le` with constant $2 \sqrt{2}$:
$\int \|b^{-1} \sum_{i=0}^{b-1} g(\omega_i) - m\| \, dD^{\otimes b}(\omega) \le
2 \sqrt{2} \sigma / b^{1 - 1/p}$. -/
theorem integral_norm_minibatch_sub_le_two_sqrt_two {Z : Type*} [MeasurableSpace Z]
    {D : Measure Z} [IsProbabilityMeasure D] {g : Z → H} {m : H} {b : ℕ} {p σ : ℝ}
    (hb : 1 ≤ b) (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hσ : 0 ≤ σ)
    (hg_meas : Measurable g)
    (hg_int : Integrable (fun z ↦ ‖g z - m‖ ^ p) D)
    (hg_mean : ∫ z, g z ∂D = m)
    (hg_bcm : ∫ z, ‖g z - m‖ ^ p ∂D ≤ σ ^ p) :
    ∫ ω : Fin b → Z, ‖(b : ℝ)⁻¹ • (∑ i : Fin b, g (ω i)) - m‖ ∂(Measure.pi fun _ : Fin b ↦ D) ≤
      2 * Real.sqrt 2 * σ / (b : ℝ) ^ (1 - 1 / p) := by
  refine (integral_norm_minibatch_sub_le hb hp₁ hp₂ hσ hg_meas hg_int hg_mean hg_bcm).trans ?_
  have hb_rpow_pos : (0 : ℝ) < (b : ℝ) ^ (1 - 1 / p) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hb) (1 - 1 / p)
  refine div_le_div_of_nonneg_right ?_ hb_rpow_pos.le
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  nlinarith

end HilbertMiniBatch

/-! ### 3. Fair-coin examples on `Bool` -/

section Witnesses

private noncomputable def mbFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_mbFairCoinMeasure :
    IsProbabilityMeasure mbFairCoinMeasure where
  measure_univ := by
    simp only [mbFairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_mbFairCoinMeasure (f : Bool → ℝ) :
    ∫ z, f z ∂mbFairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [mbFairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

/-- Fair-coin example on `Bool` with $H = \mathbb{R}$: the Rademacher estimator
$g(\mathrm{true}) = 1$, $g(\mathrm{false}) = -1$ with $m = 0$ and $\sigma = 1$ satisfies the
$p$-BCM mini-batch hypotheses for every $1 < p \le 2$ and attains expected deviation
$1 \le 2 \cdot 1 / 1^{1 - 1/p}$ at batch size $b = 1$. -/
theorem exists_nontrivial_minibatch_rademacher_bool :
    ∃ (D : Measure Bool) (g : Bool → ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure D ∧ Measurable g ∧
      (∫ z, g z ∂D = (0 : ℝ)) ∧
      ∀ p : ℝ, 1 < p → p ≤ 2 →
        Integrable (fun z ↦ ‖g z - (0 : ℝ)‖ ^ p) D ∧
        (∫ z, ‖g z - (0 : ℝ)‖ ^ p ∂D ≤ (1 : ℝ) ^ p) ∧
        (∫ ω : Fin 1 → Bool,
          ‖((1 : ℕ) : ℝ)⁻¹ • (∑ i : Fin 1, g (ω i)) - (0 : ℝ)‖
            ∂(Measure.pi fun _ : Fin 1 ↦ D) = 1) ∧
        ∫ ω : Fin 1 → Bool,
          ‖((1 : ℕ) : ℝ)⁻¹ • (∑ i : Fin 1, g (ω i)) - (0 : ℝ)‖
            ∂(Measure.pi fun _ : Fin 1 ↦ D) ≤
          2 * (1 : ℝ) / ((1 : ℕ) : ℝ) ^ (1 - 1 / p) := by
  have : IsProbabilityMeasure mbFairCoinMeasure := isProbabilityMeasure_mbFairCoinMeasure
  let g : Bool → ℝ := fun z ↦ if z then 1 else -1
  have hg_meas : Measurable g := Measurable.of_discrete
  have hg_mean : ∫ z, g z ∂mbFairCoinMeasure = 0 := by
    rw [integral_mbFairCoinMeasure]; simp [g]
  refine ⟨mbFairCoinMeasure, g, inferInstance, isProbabilityMeasure_mbFairCoinMeasure, hg_meas,
    hg_mean, fun p hp₁ hp₂ ↦ ?_⟩
  have hmom : ∫ z, ‖g z - (0 : ℝ)‖ ^ p ∂mbFairCoinMeasure ≤ (1 : ℝ) ^ p := by
    have hpt : ∀ z : Bool, ‖g z - (0 : ℝ)‖ ^ p = 1 := fun z ↦ by
      cases z <;> simp [g]
    simp_rw [hpt]
    rw [integral_mbFairCoinMeasure, Real.one_rpow]
    norm_num
  refine ⟨Integrable.of_finite, hmom, ?_,
    integral_norm_minibatch_sub_le le_rfl hp₁ hp₂ zero_le_one hg_meas Integrable.of_finite
      hg_mean hmom⟩
  have hpt : ∀ ω : Fin 1 → Bool,
      ‖((1 : ℕ) : ℝ)⁻¹ • (∑ i : Fin 1, g (ω i)) - (0 : ℝ)‖ = 1 := fun ω ↦ by
    rw [Fin.sum_univ_one]
    cases ω 0 <;> simp [g]
  simp_rw [hpt, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Counterexample on the fair-coin probability space over `Bool` with $H = \mathbb{R}$ showing
necessity of the zero-mean hypothesis: the biased constant estimator $g \equiv 1$ with target
$m = 0$ and $\sigma = 1$ satisfies measurability, integrability, and the $p$-BCM moment bound
$\int \|g - m\|^2 \, dD = 1 \le 1^2$ at $p = 2$, but violates $\int g \, dD = m$, and at batch
size $b = 8$ its mini-batch deviation equals $1 > 2 \cdot 1 / 8^{1 - 1/2}$. -/
theorem exists_biased_minibatch_counterexample_bool :
    ∃ (D : Measure Bool) (g : Bool → ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure D ∧ Measurable g ∧
      Integrable (fun z ↦ ‖g z - (0 : ℝ)‖ ^ (2 : ℝ)) D ∧
      (∫ z, ‖g z - (0 : ℝ)‖ ^ (2 : ℝ) ∂D ≤ (1 : ℝ) ^ (2 : ℝ)) ∧
      (∫ z, g z ∂D ≠ (0 : ℝ)) ∧
      (∫ ω : Fin 8 → Bool,
        ‖((8 : ℕ) : ℝ)⁻¹ • (∑ i : Fin 8, g (ω i)) - (0 : ℝ)‖
          ∂(Measure.pi fun _ : Fin 8 ↦ D) = 1) ∧
      2 * (1 : ℝ) / ((8 : ℕ) : ℝ) ^ (1 - 1 / (2 : ℝ)) <
        ∫ ω : Fin 8 → Bool,
          ‖((8 : ℕ) : ℝ)⁻¹ • (∑ i : Fin 8, g (ω i)) - (0 : ℝ)‖
            ∂(Measure.pi fun _ : Fin 8 ↦ D) := by
  have : IsProbabilityMeasure mbFairCoinMeasure := isProbabilityMeasure_mbFairCoinMeasure
  let g : Bool → ℝ := fun _ ↦ 1
  have hlhs : ∫ ω : Fin 8 → Bool,
      ‖((8 : ℕ) : ℝ)⁻¹ • (∑ i : Fin 8, g (ω i)) - (0 : ℝ)‖
        ∂(Measure.pi fun _ : Fin 8 ↦ mbFairCoinMeasure) = 1 := by
    have hpt : ∀ ω : Fin 8 → Bool,
        ‖((8 : ℕ) : ℝ)⁻¹ • (∑ i : Fin 8, g (ω i)) - (0 : ℝ)‖ = 1 := fun _ ↦ by
      simp [g]
    simp_rw [hpt, integral_const, probReal_univ, smul_eq_mul, mul_one]
  refine ⟨mbFairCoinMeasure, g, inferInstance, isProbabilityMeasure_mbFairCoinMeasure,
    measurable_const, Integrable.of_finite, ?_, ?_, hlhs, ?_⟩
  · rw [integral_mbFairCoinMeasure]
    norm_num [g]
  · rw [integral_mbFairCoinMeasure]
    norm_num [g]
  · rw [hlhs, show (1 - 1 / (2 : ℝ)) = (1 / 2 : ℝ) by norm_num, mul_one, Nat.cast_ofNat,
      ← Real.sqrt_eq_rpow]
    have hsqrt : (2 : ℝ) < Real.sqrt 8 := by
      rw [← Real.sqrt_sq (zero_le_two : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpos : 0 < Real.sqrt 8 := by positivity
    rw [div_lt_one hpos]
    exact hsqrt

end Witnesses

end ProbabilityTheory
