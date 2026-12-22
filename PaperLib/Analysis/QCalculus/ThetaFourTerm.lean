module

public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Transformation Laws, Uniqueness, and Four-Term Identity for $q$-Theta Products

Analytic transformation laws, a one-variable uniqueness theorem, and the symmetric four-term
$q$-theta identity for the canonical $q$-theta product `TauCeti.qTheta`:

1. **Transformation laws and zero locus**: inversion `QCalculus.qTheta_inv`, arbitrary integer
   $q$-shift `QCalculus.qTheta_mul_zpow`, and the exact zero characterization
   `QCalculus.qTheta_eq_zero_iff`.
2. **One-variable $q$-theta uniqueness**: `QCalculus.eq_const_mul_qTheta_of_mul_q` shows that any
   function holomorphic on $\mathbb{C} \setminus \{0\}$ satisfying
   $f(q z) = -(c z)^{-1} f(z)$ is a constant multiple of `TauCeti.qTheta q (c * z)`.
3. **Symmetric four-term $q$-theta identity**: `QCalculus.qTheta_fourTerm_mul` (cleared-denominator
   form for all nonzero $A : \mathrm{Fin}\, 4 \to \mathbb{C}$) and `QCalculus.qTheta_fourTerm_sum`
   (quotient form under pairwise nonvanishing of $\theta_q(A_k / A_j)$).

## Main declarations

* `QCalculus.qTheta_inv`, `QCalculus.qTheta_mul_zpow`, `QCalculus.qTheta_eq_zero_iff`.
* `QCalculus.eq_const_mul_qTheta_of_mul_q`.
* `QCalculus.qTheta_fourTerm_mul`, `QCalculus.qTheta_fourTerm_sum`.

## Formalization notes

All proofs use standard Lean axioms only.
-/

public section

namespace QCalculus

/-! ### Basic transformation laws and zero locus of `TauCeti.qTheta` -/

section BasicLaws

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Inversion law for the $q$-theta product:
$\theta_q(w^{-1}) = -w^{-1} \theta_q(w)$ for $\lVert q \rVert < 1$ and $w \ne 0$. -/
theorem qTheta_inv {q w : 𝕜} (hq : ‖q‖ < 1) (hw : w ≠ 0) :
    TauCeti.qTheta q w⁻¹ = -w⁻¹ * TauCeti.qTheta q w := by
  rw [TauCeti.qTheta_eq_mul_tprod_mul_tprod hq w⁻¹, TauCeti.qTheta_eq_mul_tprod_mul_tprod hq w,
    inv_inv]
  have h1 : (1 : 𝕜) - w⁻¹ = -w⁻¹ * (1 - w) := by field_simp [hw]; ring
  rw [h1]
  ring

/-- Quasi-periodicity of the $q$-theta product under arbitrary integer powers of $q$:
$\theta_q(q^k w) = (-1)^k q^{-k(k-1)/2} w^{-k} \theta_q(w)$ for $q \ne 0$, $\lVert q \rVert < 1$,
and $w \ne 0$. -/
theorem qTheta_mul_zpow {q w : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hw : w ≠ 0) (k : ℤ) :
    TauCeti.qTheta q (q ^ k * w) =
      (-1 : 𝕜) ^ k * q ^ (-(k * (k - 1) / 2)) * w ^ (-k) * TauCeti.qTheta q w := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hqn : q ^ (n : ℤ) * w ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hw
    have hstep : q ^ ((n : ℤ) + 1) * w = q * (q ^ (n : ℤ) * w) := by
      rw [zpow_add_one₀ hq0]; ring
    rw [hstep, TauCeti.qTheta_mul_left hq hq0 hqn, ih]
    have hdiv : ((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) / 2 = (n : ℤ) * ((n : ℤ) - 1) / 2 + n := by
      have h2 : (2 : ℤ) ∣ (n : ℤ) * ((n : ℤ) - 1) := by
        rcases Int.even_or_odd (n : ℤ) with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨m * ((n : ℤ) - 1), by nlinarith⟩
        · exact ⟨(n : ℤ) * m, by nlinarith⟩
      have h1 : ((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) = (n : ℤ) * ((n : ℤ) - 1) + 2 * n := by ring
      rw [h1, Int.add_mul_ediv_left _ _ (by decide : (2 : ℤ) ≠ 0)]
    have hqpow : q ^ (-(((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) / 2)) =
        q ^ (-(n : ℤ)) * q ^ (-((n : ℤ) * ((n : ℤ) - 1) / 2)) := by
      rw [hdiv, neg_add, add_comm, zpow_add₀ hq0]
    have h1pow : (-1 : 𝕜) ^ ((n : ℤ) + 1) = -((-1 : 𝕜) ^ (n : ℤ)) := by
      rw [zpow_add_one₀ (by norm_num : (-1 : 𝕜) ≠ 0)]; ring
    have hwpow : w ^ (-((n : ℤ) + 1)) = w⁻¹ * w ^ (-(n : ℤ)) := by
      rw [neg_add, zpow_add₀ hw, zpow_neg_one, mul_comm]
    rw [hqpow, h1pow, hwpow, mul_inv_rev]
    simp only [zpow_neg]
    ring
  | pred n ih =>
    have hqn : q ^ (-(n : ℤ) - 1) * w ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hw
    have hstep : q * (q ^ (-(n : ℤ) - 1) * w) = q ^ (-(n : ℤ)) * w := by
      calc q * (q ^ (-(n : ℤ) - 1) * w)
          = (q ^ (-(n : ℤ) - 1) * q) * w := by ring
        _ = q ^ (-(n : ℤ) - 1 + 1) * w := by rw [← zpow_add_one₀ hq0]
        _ = q ^ (-(n : ℤ)) * w := by ring_nf
    have hmul := TauCeti.qTheta_mul_left hq hq0 hqn
    rw [hstep, ih] at hmul
    have hsolve : TauCeti.qTheta q (q ^ (-(n : ℤ) - 1) * w) =
        -(q ^ (-(n : ℤ) - 1) * w) *
          ((-1 : 𝕜) ^ (-(n : ℤ)) * q ^ (-(-(n : ℤ) * (-(n : ℤ) - 1) / 2)) *
            w ^ (-(-(n : ℤ))) * TauCeti.qTheta q w) := by
      have h := congrArg (fun x ↦ -(q ^ (-(n : ℤ) - 1) * w) * x) hmul
      calc TauCeti.qTheta q (q ^ (-(n : ℤ) - 1) * w)
          = -(q ^ (-(n : ℤ) - 1) * w) *
              (-(q ^ (-(n : ℤ) - 1) * w)⁻¹ * TauCeti.qTheta q (q ^ (-(n : ℤ) - 1) * w)) := by
            field_simp [hqn]
        _ = _ := h.symm
    rw [hsolve]
    have hdiv : (-(n : ℤ) - 1) * (-(n : ℤ) - 1 - 1) / 2 =
        -(n : ℤ) * (-(n : ℤ) - 1) / 2 + ((n : ℤ) + 1) := by
      have h1 : (-(n : ℤ) - 1) * (-(n : ℤ) - 1 - 1) =
          -(n : ℤ) * (-(n : ℤ) - 1) + 2 * ((n : ℤ) + 1) := by ring
      rw [h1, Int.add_mul_ediv_left _ _ (by decide : (2 : ℤ) ≠ 0)]
    have hqpow : q ^ (-((-(n : ℤ) - 1) * (-(n : ℤ) - 1 - 1) / 2)) =
        q ^ (-(n : ℤ) - 1) * q ^ (-(-(n : ℤ) * (-(n : ℤ) - 1) / 2)) := by
      rw [hdiv, neg_add, show -((n : ℤ) + 1) = -(n : ℤ) - 1 by omega, add_comm, zpow_add₀ hq0]
    have h1pow : (-1 : 𝕜) ^ (-(n : ℤ) - 1) = -((-1 : 𝕜) ^ (-(n : ℤ))) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), zpow_neg_one]; ring
    have hwpow : w ^ (-(-(n : ℤ) - 1)) = w * w ^ (-(-(n : ℤ))) := by
      rw [show -(-(n : ℤ) - 1) = (n : ℤ) + 1 by omega, neg_neg, zpow_add_one₀ hw, mul_comm]
    rw [hqpow, h1pow, hwpow]
    ring

/-- Exact zero locus of the $q$-theta product: for $q \ne 0$, $\lVert q \rVert < 1$, and $w \ne 0$,
$\theta_q(w) = 0$ if and only if $w = q^k$ for some $k \in \mathbb{Z}$. -/
theorem qTheta_eq_zero_iff {q w : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hw : w ≠ 0) :
    TauCeti.qTheta q w = 0 ↔ ∃ k : ℤ, w = q ^ k := by
  constructor
  · intro h0
    by_contra hne
    push Not at hne
    exact TauCeti.qTheta_ne_zero hq1 hne h0
  · rintro ⟨k, rfl⟩
    have h := qTheta_mul_zpow hq0 hq1 (one_ne_zero : (1 : 𝕜) ≠ 0) k
    rw [mul_one, TauCeti.qTheta_one, mul_zero] at h
    exact h

end BasicLaws

/-! ### One-variable $q$-theta uniqueness theorem -/

section Uniqueness

open Complex Filter Topology Metric Set
open scoped Real

private lemma circleIntegral_mul_q_eq {q : ℂ} {R : ℝ} (hR : 0 < R)
    {h : ℂ → ℂ} (hper : ∀ z : ℂ, ‖z‖ = R → h (q * z) * q = h z) :
    (∮ z in C(0, ‖q‖ * R), h z) = ∮ z in C(0, R), h z := by
  let F : ℝ → ℂ := fun θ ↦ deriv (circleMap 0 (‖q‖ * R)) θ • h (circleMap 0 (‖q‖ * R) θ)
  have hFper : Function.Periodic F (2 * π) := by
    intro θ
    dsimp only [F]
    rw [deriv_circleMap, deriv_circleMap, periodic_circleMap 0 (‖q‖ * R) θ]
  have hshift : ∫ θ in (0 : ℝ)..2 * π, F (θ + Complex.arg q) = ∫ θ in (0 : ℝ)..2 * π, F θ := by
    rw [intervalIntegral.integral_comp_add_right F (Complex.arg q), zero_add, add_comm (2 * π)]
    simpa [zero_add] using hFper.intervalIntegral_add_eq (Complex.arg q) 0
  rw [circleIntegral, circleIntegral, ← hshift]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hmap : circleMap 0 (‖q‖ * R) (θ + Complex.arg q) = q * circleMap 0 R θ := by
    simp only [circleMap, zero_add, ofReal_mul, ofReal_add]
    calc (‖q‖ : ℂ) * (R : ℂ) * cexp (((θ : ℂ) + (Complex.arg q : ℂ)) * I)
        = ((‖q‖ : ℂ) * cexp ((Complex.arg q : ℂ) * I)) * ((R : ℂ) * cexp ((θ : ℂ) * I)) := by
          rw [add_mul, Complex.exp_add]; ring
      _ = q * ((R : ℂ) * cexp ((θ : ℂ) * I)) := by rw [Complex.norm_mul_exp_arg_mul_I]
  have hnorm : ‖circleMap 0 R θ‖ = R := by
    rw [norm_circleMap_zero, abs_of_pos hR]
  dsimp only [F]
  rw [deriv_circleMap, deriv_circleMap, hmap]
  simp only [smul_eq_mul]
  calc q * circleMap 0 R θ * I * h (q * circleMap 0 R θ)
      = circleMap 0 R θ * I * (h (q * circleMap 0 R θ) * q) := by ring
    _ = circleMap 0 R θ * I * h (circleMap 0 R θ) := by rw [hper _ hnorm]

private lemma norm_zpow_not_mem_annulus {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {k : ℤ}
    (hk : k ≠ 0) :
    ¬ (Real.sqrt ‖q‖ ≤ ‖q‖ ^ k ∧ ‖q‖ ^ k ≤ (Real.sqrt ‖q‖)⁻¹) := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hsqpos : 0 < Real.sqrt ‖q‖ := Real.sqrt_pos.mpr hqpos
  have hsqlt : Real.sqrt ‖q‖ < 1 := by
    calc Real.sqrt ‖q‖ < Real.sqrt 1 := Real.sqrt_lt_sqrt hqpos.le hq1
      _ = 1 := Real.sqrt_one
  have hqlt_sq : ‖q‖ < Real.sqrt ‖q‖ := by
    calc ‖q‖ = Real.sqrt ‖q‖ * Real.sqrt ‖q‖ := (Real.mul_self_sqrt hqpos.le).symm
      _ < Real.sqrt ‖q‖ * 1 := mul_lt_mul_of_pos_left hsqlt hsqpos
      _ = Real.sqrt ‖q‖ := mul_one _
  rintro ⟨hlo, hhi⟩
  rcases Int.lt_or_gt_of_ne hk with hkneg | hkpos
  · have hle : (1 : ℤ) ≤ -k := by omega
    have hpow : ‖q‖ ^ (-k) ≤ ‖q‖ := by
      have := zpow_le_zpow_right_of_le_one₀ hqpos hq1.le hle
      simpa using this
    have hinv : ‖q‖⁻¹ ≤ ‖q‖ ^ k := by
      rw [← inv_inv (‖q‖ ^ k), ← zpow_neg]
      exact (inv_le_inv₀ hqpos (zpow_pos hqpos _)).mpr hpow
    have hsqinv : (Real.sqrt ‖q‖)⁻¹ < ‖q‖⁻¹ :=
      (inv_lt_inv₀ hsqpos hqpos).mpr hqlt_sq
    linarith
  · have hle : (1 : ℤ) ≤ k := by omega
    have hpow : ‖q‖ ^ k ≤ ‖q‖ := by
      have := zpow_le_zpow_right_of_le_one₀ hqpos hq1.le hle
      simpa using this
    linarith

private lemma apply_inv_eq_zero_of_mul_q {q c : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hc : c ≠ 0)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    (hper : ∀ z : ℂ, z ≠ 0 → f (q * z) = -(c * z)⁻¹ * f z) : f c⁻¹ = 0 := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hsqpos : 0 < Real.sqrt ‖q‖ := Real.sqrt_pos.mpr hqpos
  have hsqlt : Real.sqrt ‖q‖ < 1 := by
    calc Real.sqrt ‖q‖ < Real.sqrt 1 := Real.sqrt_lt_sqrt hqpos.le hq1
      _ = 1 := Real.sqrt_one
  set R : ℝ := ‖c‖⁻¹ / Real.sqrt ‖q‖
  set r : ℝ := ‖q‖ * R
  have hRpos : 0 < R := div_pos (inv_pos.mpr hcpos) hsqpos
  have hrpos : 0 < r := mul_pos hqpos hRpos
  have hr_eq : r = ‖c‖⁻¹ * Real.sqrt ‖q‖ := by
    dsimp only [r, R]
    field_simp [hsqpos.ne']
    rw [Real.sq_sqrt hqpos.le]
  have hrlt : r < ‖c⁻¹‖ := by
    rw [norm_inv, hr_eq]
    exact mul_lt_of_lt_one_right (inv_pos.mpr hcpos) hsqlt
  have hltR : ‖c⁻¹‖ < R := by
    rw [norm_inv]
    exact lt_div_iff₀ hsqpos |>.mpr (mul_lt_of_lt_one_right (inv_pos.mpr hcpos) hsqlt)
  have hrleR : r ≤ R := (hrlt.trans hltR).le
  set d₀ : ℂ := -(∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2
  have hd₀ : d₀ ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hq1))
  have hcd₀ : c * d₀ ≠ 0 := mul_ne_zero hc hd₀
  set L : ℂ := f c⁻¹ / d₀
  let B : ℂ → ℂ := fun z ↦ TauCeti.qTheta q (c * z)
  have hBdiff : DifferentiableOn ℂ B {0}ᶜ := fun z hz ↦
    ((TauCeti.differentiableOn_qTheta hq1).differentiableAt
      (isOpen_compl_singleton.mem_nhds (mul_ne_zero hc hz))).comp z
      (differentiableAt_const c |>.mul differentiableAt_id) |>.differentiableWithinAt
  have hBzero : B c⁻¹ = 0 := by simp [B, mul_inv_cancel₀ hc]
  have hBd : HasDerivAt B (c * d₀) c⁻¹ := by
    have hlin : HasDerivAt (fun z ↦ c * z) c c⁻¹ := by
      simpa using (hasDerivAt_id c⁻¹).const_mul c
    have hq1_at : HasDerivAt (TauCeti.qTheta q) d₀ (c * c⁻¹) := by
      rw [mul_inv_cancel₀ hc]; exact TauCeti.hasDerivAt_qTheta_one hq1
    have hcomp := hq1_at.comp c⁻¹ hlin
    rw [mul_comm]
    exact hcomp
  let φ : ℂ → ℂ := dslope B c⁻¹
  let N : ℂ → ℂ := fun z ↦ z⁻¹ * f z - L * φ z
  let h : ℂ → ℂ := fun z ↦ z⁻¹ * (f z / B z)
  let g : ℂ → ℂ := fun z ↦ dslope N c⁻¹ z / φ z
  have hBne : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 r, z ≠ c⁻¹ → B z ≠ 0 := by
    intro z hz hzne h0
    have hz0 : z ≠ 0 := by
      intro hz0
      subst hz0
      simp only [Set.mem_sdiff, mem_ball, dist_zero_right, norm_zero, not_lt] at hz
      linarith
    rw [qTheta_eq_zero_iff hq0 hq1 (mul_ne_zero hc hz0)] at h0
    obtain ⟨k, hk⟩ := h0
    by_cases hk0 : k = 0
    · subst hk0
      rw [zpow_zero] at hk
      exact hzne (by calc z = c⁻¹ * (c * z) := (inv_mul_cancel_left₀ hc z).symm
        _ = c⁻¹ := by rw [hk, mul_one])
    · apply norm_zpow_not_mem_annulus hq0 hq1 hk0
      have hznorm : ‖q‖ ^ k = ‖c‖ * ‖z‖ := by
        rw [← norm_zpow, ← hk, norm_mul]
      simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] at hz
      constructor
      · rw [hznorm]
        calc Real.sqrt ‖q‖ = ‖c‖ * r := by rw [hr_eq]; field_simp [hcpos.ne']
          _ ≤ ‖c‖ * ‖z‖ := mul_le_mul_of_nonneg_left hz.2 hcpos.le
      · rw [hznorm]
        calc ‖c‖ * ‖z‖ ≤ ‖c‖ * R := mul_le_mul_of_nonneg_left hz.1 hcpos.le
          _ = (Real.sqrt ‖q‖)⁻¹ := by dsimp only [R]; field_simp [hcpos.ne', hsqpos.ne']
  have hφ_c : φ c⁻¹ = c * d₀ := by dsimp only [φ]; rw [dslope_same, hBd.deriv]
  have hφ_ana : AnalyticAt ℂ φ c⁻¹ :=
    (hBdiff.analyticAt (isOpen_compl_singleton.mem_nhds (inv_ne_zero hc))).dslope c⁻¹
  have hN_c : N c⁻¹ = 0 := by
    simp only [N, inv_inv, hφ_c, L]
    field_simp [hd₀]
    ring
  have hN_diff_c : DifferentiableAt ℂ N c⁻¹ := by
    have hf_c : DifferentiableAt ℂ f c⁻¹ :=
      hf.differentiableAt (isOpen_compl_singleton.mem_nhds (inv_ne_zero hc))
    have hinv_c : DifferentiableAt ℂ (fun w ↦ w⁻¹) c⁻¹ :=
      (differentiableAt_id (x := c⁻¹)).inv (inv_ne_zero hc)
    exact (hinv_c.mul hf_c).sub ((differentiableAt_const (x := c⁻¹) L).mul hφ_ana.differentiableAt)
  have hg_eq : ∀ z, z ≠ c⁻¹ → B z ≠ 0 → g z = h z - L * (z - c⁻¹)⁻¹ := by
    intro z hzc hBz
    have hsub : z - c⁻¹ ≠ 0 := sub_ne_zero.mpr hzc
    have hφz : φ z = B z / (z - c⁻¹) := by
      dsimp only [φ]
      rw [dslope_of_ne _ hzc, slope_def_field, hBzero, sub_zero]
    have hNz : dslope N c⁻¹ z = N z / (z - c⁻¹) := by
      rw [dslope_of_ne _ hzc, slope_def_field, hN_c, sub_zero]
    dsimp only [g, h]
    rw [hNz, hφz]
    dsimp only [N]
    rw [hφz]
    generalize z - c⁻¹ = w at hsub ⊢
    field_simp [hsub, hBz]
  have hcont_g : ContinuousOn g (closedBall 0 R \ ball 0 r) := by
    intro z hz
    by_cases hzc : z = c⁻¹
    · subst hzc
      have hdN : ContinuousAt (dslope N c⁻¹) c⁻¹ :=
        (continuousAt_dslope_same).mpr hN_diff_c
      exact (hdN.div hφ_ana.continuousAt (by rw [hφ_c]; exact hcd₀)).continuousWithinAt
    · have hz0 : z ≠ 0 := by
        intro hz0
        subst hz0
        simp only [Set.mem_sdiff, mem_ball, dist_zero_right, norm_zero, not_lt] at hz
        linarith
      have hBz : B z ≠ 0 := hBne z hz hzc
      have hgd : DifferentiableAt ℂ (fun w ↦ h w - L * (w - c⁻¹)⁻¹) z := by
        have hfw : DifferentiableAt ℂ f z :=
          hf.differentiableAt (isOpen_compl_singleton.mem_nhds hz0)
        have hBw : DifferentiableAt ℂ B z :=
          hBdiff.differentiableAt (isOpen_compl_singleton.mem_nhds hz0)
        exact ((differentiableAt_id.inv hz0).mul (hfw.div hBw hBz)).sub
          (differentiableAt_const L |>.mul
            ((differentiableAt_id.sub_const c⁻¹).inv (sub_ne_zero.mpr hzc)))
      have hev : g =ᶠ[𝓝 z] fun w ↦ h w - L * (w - c⁻¹)⁻¹ := by
        have h1 : ∀ᶠ w in 𝓝 z, w ≠ c⁻¹ := isOpen_ne.mem_nhds hzc
        have h2 : ∀ᶠ w in 𝓝 z, B w ≠ 0 :=
          (hBdiff.differentiableAt
            (isOpen_compl_singleton.mem_nhds hz0)).continuousAt.eventually_ne hBz
        filter_upwards [h1, h2] with w hw1 hw2
        exact hg_eq w hw1 hw2
      exact (hgd.congr_of_eventuallyEq hev).continuousAt.continuousWithinAt
  have hdiff_g : ∀ z ∈ (ball (0 : ℂ) R \ closedBall 0 r) \ {c⁻¹}, DifferentiableAt ℂ g z := by
    intro z hz
    have hzc : z ≠ c⁻¹ := hz.2
    have hzan : z ∈ closedBall (0 : ℂ) R \ ball 0 r :=
      ⟨ball_subset_closedBall hz.1.1, fun h ↦ hz.1.2 (ball_subset_closedBall h)⟩
    have hz0 : z ≠ 0 := by
      intro hz0
      subst hz0
      simp only [Set.mem_sdiff, mem_ball, dist_zero_right, norm_zero, not_lt] at hzan
      linarith
    have hBz : B z ≠ 0 := hBne z hzan hzc
    have hgd : DifferentiableAt ℂ (fun w ↦ h w - L * (w - c⁻¹)⁻¹) z := by
      have hfw : DifferentiableAt ℂ f z := hf.differentiableAt (isOpen_compl_singleton.mem_nhds hz0)
      have hBw : DifferentiableAt ℂ B z :=
        hBdiff.differentiableAt (isOpen_compl_singleton.mem_nhds hz0)
      exact ((differentiableAt_id.inv hz0).mul (hfw.div hBw hBz)).sub
        (differentiableAt_const L |>.mul
          ((differentiableAt_id.sub_const c⁻¹).inv (sub_ne_zero.mpr hzc)))
    have hev : g =ᶠ[𝓝 z] fun w ↦ h w - L * (w - c⁻¹)⁻¹ := by
      have h1 : ∀ᶠ w in 𝓝 z, w ≠ c⁻¹ := isOpen_ne.mem_nhds hzc
      have h2 : ∀ᶠ w in 𝓝 z, B w ≠ 0 :=
        (hBdiff.differentiableAt
          (isOpen_compl_singleton.mem_nhds hz0)).continuousAt.eventually_ne hBz
      filter_upwards [h1, h2] with w hw1 hw2
      exact hg_eq w hw1 hw2
    exact hgd.congr_of_eventuallyEq hev
  have hg_int_eq : (∮ z in C(0, R), g z) = ∮ z in C(0, r), g z :=
    Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hrpos hrleR
      (countable_singleton c⁻¹) hcont_g hdiff_g
  have hsphere_R : ∀ z ∈ sphere (0 : ℂ) R, g z = h z - L * (z - c⁻¹)⁻¹ := by
    intro z hz
    have hzn : ‖z‖ = R := by simpa [mem_sphere_zero_iff_norm] using hz
    have hzc : z ≠ c⁻¹ := fun h ↦ by subst h; linarith
    have hzan : z ∈ closedBall (0 : ℂ) R \ ball 0 r := by
      simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, hzn, not_lt]
      exact ⟨le_rfl, hrleR⟩
    exact hg_eq z hzc (hBne z hzan hzc)
  have hsphere_r : ∀ z ∈ sphere (0 : ℂ) r, g z = h z - L * (z - c⁻¹)⁻¹ := by
    intro z hz
    have hzn : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz
    have hzc : z ≠ c⁻¹ := fun h ↦ by subst h; linarith
    have hzan : z ∈ closedBall (0 : ℂ) R \ ball 0 r := by
      simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, hzn, not_lt]
      exact ⟨hrleR, le_rfl⟩
    exact hg_eq z hzc (hBne z hzan hzc)
  have hcont_h_R : ContinuousOn h (sphere 0 R) := by
    intro z hz
    have hzn : ‖z‖ = R := by simpa [mem_sphere_zero_iff_norm] using hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hzn.symm ▸ hRpos.ne')
    have hzc : z ≠ c⁻¹ := fun h ↦ by subst h; linarith
    have hzan : z ∈ closedBall (0 : ℂ) R \ ball 0 r := by
      simp [mem_closedBall, mem_ball, dist_zero_right, hzn, hrleR]
    have hfw := (hf.differentiableAt (isOpen_compl_singleton.mem_nhds hz0)).continuousAt
    have hBw := (hBdiff.differentiableAt (isOpen_compl_singleton.mem_nhds hz0)).continuousAt
    exact ((continuousAt_id.inv₀ hz0).mul (hfw.div hBw (hBne z hzan hzc))).continuousWithinAt
  have hcont_h_r : ContinuousOn h (sphere 0 r) := by
    intro z hz
    have hzn : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hzn.symm ▸ hrpos.ne')
    have hzc : z ≠ c⁻¹ := fun h ↦ by subst h; linarith
    have hzan : z ∈ closedBall (0 : ℂ) R \ ball 0 r := by
      simp [mem_closedBall, mem_ball, dist_zero_right, hzn, hrleR]
    have hfw := (hf.differentiableAt (isOpen_compl_singleton.mem_nhds hz0)).continuousAt
    have hBw := (hBdiff.differentiableAt (isOpen_compl_singleton.mem_nhds hz0)).continuousAt
    exact ((continuousAt_id.inv₀ hz0).mul (hfw.div hBw (hBne z hzan hzc))).continuousWithinAt
  have hcont_p_R : ContinuousOn (fun z ↦ L * (z - c⁻¹)⁻¹) (sphere 0 R) := by
    intro z hz
    have hzn : ‖z‖ = R := by simpa [mem_sphere_zero_iff_norm] using hz
    have hzc : z ≠ c⁻¹ := fun h ↦ by subst h; linarith
    exact (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
      (sub_ne_zero.mpr hzc))).continuousWithinAt
  have hcont_p_r : ContinuousOn (fun z ↦ L * (z - c⁻¹)⁻¹) (sphere 0 r) := by
    intro z hz
    have hzn : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz
    have hzc : z ≠ c⁻¹ := fun h ↦ by subst h; linarith
    exact (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
      (sub_ne_zero.mpr hzc))).continuousWithinAt
  have hgR : (∮ z in C(0, R), g z) =
      (∮ z in C(0, R), h z) - ∮ z in C(0, R), L * (z - c⁻¹)⁻¹ := by
    rw [circleIntegral.integral_congr hRpos.le hsphere_R,
      circleIntegral.integral_sub (hcont_h_R.circleIntegrable hRpos.le)
        (hcont_p_R.circleIntegrable hRpos.le)]
  have hgr : (∮ z in C(0, r), g z) =
      (∮ z in C(0, r), h z) - ∮ z in C(0, r), L * (z - c⁻¹)⁻¹ := by
    rw [circleIntegral.integral_congr hrpos.le hsphere_r,
      circleIntegral.integral_sub (hcont_h_r.circleIntegrable hrpos.le)
        (hcont_p_r.circleIntegrable hrpos.le)]
  have hh_eq : (∮ z in C(0, r), h z) = ∮ z in C(0, R), h z := by
    refine circleIntegral_mul_q_eq hRpos fun z hzn ↦ ?_
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hzn.symm ▸ hRpos.ne')
    have hcz : c * z ≠ 0 := mul_ne_zero hc hz0
    have hBq : B (q * z) = -(c * z)⁻¹ * B z := by
      dsimp only [B]
      rw [show c * (q * z) = q * (c * z) by ring, TauCeti.qTheta_mul_left hq1 hq0 hcz]
    dsimp only [h]
    rw [hper z hz0, hBq, mul_div_mul_left _ _ (neg_ne_zero.mpr (inv_ne_zero hcz))]
    field_simp [hq0, hz0]
  have hp_R : (∮ z in C(0, R), L * (z - c⁻¹)⁻¹) = (2 * π * I : ℂ) * L := by
    have h1 := (diffContOnCl_const (c := L) (s := ball (0 : ℂ) R)).circleIntegral_sub_inv_smul
      (by simpa [mem_ball_zero_iff] using hltR : c⁻¹ ∈ ball (0 : ℂ) R)
    simpa [smul_eq_mul, mul_comm] using h1
  have hp_r : (∮ z in C(0, r), L * (z - c⁻¹)⁻¹) = 0 := by
    refine DiffContOnCl.circleIntegral_eq_zero hrpos.le ?_
    have hsub : ∀ z ∈ closedBall (0 : ℂ) r, z - c⁻¹ ≠ 0 := by
      intro z hz h0
      have hzc : z = c⁻¹ := sub_eq_zero.mp h0
      subst hzc
      simp only [mem_closedBall, dist_zero_right] at hz
      linarith
    refine ⟨fun z hz ↦ (differentiableAt_const L |>.mul
        ((differentiableAt_id.sub_const c⁻¹).inv
          (hsub z (ball_subset_closedBall hz)))).differentiableWithinAt,
      ?_⟩
    rw [closure_ball 0 hrpos.ne']
    exact fun z hz ↦ (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
      (hsub z hz))).continuousWithinAt
  rw [hgR, hgr, hh_eq, hp_R, hp_r, sub_zero] at hg_int_eq
  have h2piL : (2 * π * I : ℂ) * L = 0 := by linear_combination -hg_int_eq
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hL0 : L = 0 := (mul_eq_zero.mp h2piL).resolve_left h2pi
  exact (div_eq_zero_iff.mp hL0).resolve_right hd₀

private lemma exists_zpow_mul_mem_annulus {q z : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz : z ≠ 0) :
    ∃ k : ℤ, ‖q‖ ≤ ‖q ^ k * z‖ ∧ ‖q ^ k * z‖ ≤ 1 := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hLpos : 0 < -Real.log ‖q‖ := neg_pos.mpr (Real.log_neg hqpos hq1)
  set k : ℤ := ⌈Real.log ‖z‖ / (-Real.log ‖q‖)⌉
  refine ⟨k, ?_, ?_⟩
  · have hlt : (k : ℝ) < Real.log ‖z‖ / (-Real.log ‖q‖) + 1 := Int.ceil_lt_add_one _
    have h1 : (k : ℝ) * (-Real.log ‖q‖) < Real.log ‖z‖ + (-Real.log ‖q‖) := by
      have := mul_lt_mul_of_pos_right hlt hLpos
      rwa [add_mul, div_mul_cancel₀ _ hLpos.ne', one_mul] at this
    have hlog : Real.log ‖q‖ ≤ (k : ℝ) * Real.log ‖q‖ + Real.log ‖z‖ := by linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hqpos, Real.exp_add, Real.exp_log hzpos] at hexp
    rw [norm_mul, norm_zpow, ← Real.rpow_intCast, Real.rpow_def_of_pos hqpos,
      mul_comm (Real.log ‖q‖)]
    exact hexp
  · have hle : Real.log ‖z‖ / (-Real.log ‖q‖) ≤ (k : ℝ) := Int.le_ceil _
    have h1 : Real.log ‖z‖ ≤ (k : ℝ) * (-Real.log ‖q‖) := by
      have := mul_le_mul_of_nonneg_right hle hLpos.le
      rwa [div_mul_cancel₀ _ hLpos.ne'] at this
    have hlog : (k : ℝ) * Real.log ‖q‖ + Real.log ‖z‖ ≤ 0 := by linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_zero, Real.exp_add, Real.exp_log hzpos] at hexp
    rw [norm_mul, norm_zpow, ← Real.rpow_intCast, Real.rpow_def_of_pos hqpos,
      mul_comm (Real.log ‖q‖)]
    exact hexp

/-- **One-variable $q$-theta uniqueness theorem**: if $q \ne 0$, $\lVert q \rVert < 1$, $c \ne 0$,
and $f : \mathbb{C} \to \mathbb{C}$ is holomorphic on $\mathbb{C} \setminus \{0\}$ with
$f(q z) = -(c z)^{-1} f(z)$ for all $z \ne 0$, then $f(z) = C\,\theta_q(c z)$ for a constant
$C \in \mathbb{C}$. -/
theorem eq_const_mul_qTheta_of_mul_q {q c : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hc : c ≠ 0)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    (hper : ∀ z : ℂ, z ≠ 0 → f (q * z) = -(c * z)⁻¹ * f z) :
    ∃ C : ℂ, ∀ z : ℂ, z ≠ 0 → f z = C * TauCeti.qTheta q (c * z) := by
  have hfc : f c⁻¹ = 0 := apply_inv_eq_zero_of_mul_q hq0 hq1 hc hf hper
  set d₀ : ℂ := -(∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2
  have hd₀ : d₀ ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hq1))
  have hcd₀ : c * d₀ ≠ 0 := mul_ne_zero hc hd₀
  let B : ℂ → ℂ := fun z ↦ TauCeti.qTheta q (c * z)
  have hBdiff : DifferentiableOn ℂ B {0}ᶜ := fun z hz ↦
    ((TauCeti.differentiableOn_qTheta hq1).differentiableAt
      (isOpen_compl_singleton.mem_nhds (mul_ne_zero hc hz))).comp z
      (differentiableAt_const c |>.mul differentiableAt_id) |>.differentiableWithinAt
  have hBd : HasDerivAt B (c * d₀) c⁻¹ := by
    have hlin : HasDerivAt (fun z ↦ c * z) c c⁻¹ := by
      simpa using (hasDerivAt_id c⁻¹).const_mul c
    have hq1_at : HasDerivAt (TauCeti.qTheta q) d₀ (c * c⁻¹) := by
      rw [mul_inv_cancel₀ hc]; exact TauCeti.hasDerivAt_qTheta_one hq1
    have hcomp := hq1_at.comp c⁻¹ hlin
    rw [mul_comm]
    exact hcomp
  let C₀ : ℂ := deriv f c⁻¹ / (c * d₀)
  classical
  let G : ℂ → ℂ := fun z ↦ if ∃ k : ℤ, c * z = q ^ k then C₀ else f z / B z
  have hG_q : ∀ z : ℂ, z ≠ 0 → G (q * z) = G z := by
    intro z hz
    have hex : (∃ k : ℤ, c * (q * z) = q ^ k) ↔ (∃ k : ℤ, c * z = q ^ k) := by
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k - 1, ?_⟩
        rw [zpow_sub_one₀ hq0]
        calc c * z = (c * (q * z)) * q⁻¹ := by field_simp [hq0]
          _ = q ^ k * q⁻¹ := by rw [hk]
      · rintro ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        rw [zpow_add_one₀ hq0]
        calc c * (q * z) = (c * z) * q := by ring
          _ = q ^ k * q := by rw [hk]
    dsimp only [G]
    by_cases h1 : ∃ k : ℤ, c * z = q ^ k
    · rw [ite_eq_left (hex.mpr h1), ite_eq_left h1]
    · rw [ite_eq_right (mt hex.mp h1), ite_eq_right h1]
      have hcz : c * z ≠ 0 := mul_ne_zero hc hz
      have hBq : B (q * z) = -(c * z)⁻¹ * B z := by
        dsimp only [B]
        rw [show c * (q * z) = q * (c * z) by ring, TauCeti.qTheta_mul_left hq1 hq0 hcz]
      rw [hper z hz, hBq, mul_div_mul_left _ _ (neg_ne_zero.mpr (inv_ne_zero hcz))]
  have hG_zpow : ∀ (k : ℤ) (z : ℂ), z ≠ 0 → G (q ^ k * z) = G z := by
    intro k
    induction k using Int.induction_on with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      rw [zpow_add_one₀ hq0, show q ^ (n : ℤ) * q * z = q * (q ^ (n : ℤ) * z) by ring,
        hG_q _ (mul_ne_zero (zpow_ne_zero _ hq0) hz), ih z hz]
    | pred n ih =>
      intro z hz
      have hqn : q ^ (-(n : ℤ) - 1) * z ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hz
      have hstep : q * (q ^ (-(n : ℤ) - 1) * z) = q ^ (-(n : ℤ)) * z := by
        calc q * (q ^ (-(n : ℤ) - 1) * z)
            = (q ^ (-(n : ℤ) - 1) * q) * z := by ring
          _ = q ^ (-(n : ℤ) - 1 + 1) * z := by rw [← zpow_add_one₀ hq0]
          _ = q ^ (-(n : ℤ)) * z := by ring_nf
      rw [← hG_q _ hqn, hstep, ih z hz]
  have hG_diff_c : DifferentiableAt ℂ G c⁻¹ := by
    have hA : AnalyticAt ℂ f c⁻¹ := hf.analyticAt (isOpen_compl_singleton.mem_nhds (inv_ne_zero hc))
    have hB : AnalyticAt ℂ B c⁻¹ :=
      hBdiff.analyticAt (isOpen_compl_singleton.mem_nhds (inv_ne_zero hc))
    have hB0 : B c⁻¹ = 0 := by simp [B, mul_inv_cancel₀ hc]
    have hdA : HasDerivAt f (C₀ * (c * d₀)) c⁻¹ := by
      have h1 : C₀ * (c * d₀) = deriv f c⁻¹ := div_mul_cancel₀ _ hcd₀
      rw [h1]
      exact hA.differentiableAt.hasDerivAt
    have hGc : G c⁻¹ = C₀ := ite_eq_left ⟨0, by simp [mul_inv_cancel₀ hc]⟩
    have hGev : ∀ᶠ z in 𝓝[≠] c⁻¹, G z = f z / B z := by
      have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      have hsqpos : 0 < Real.sqrt ‖q‖ := Real.sqrt_pos.mpr hqpos
      have hsqlt : Real.sqrt ‖q‖ < 1 := by
        calc Real.sqrt ‖q‖ < Real.sqrt 1 := Real.sqrt_lt_sqrt hqpos.le hq1
          _ = 1 := Real.sqrt_one
      set U : Set ℂ := {z | Real.sqrt ‖q‖ < ‖c * z‖ ∧ ‖c * z‖ < (Real.sqrt ‖q‖)⁻¹}
      have hUopen : IsOpen U :=
        (isOpen_lt continuous_const (continuous_const.mul continuous_id).norm).inter
          (isOpen_lt (continuous_const.mul continuous_id).norm continuous_const)
      have hcU : c⁻¹ ∈ U := by
        simp only [U, mem_ofPred_eq, mul_inv_cancel₀ hc, norm_one]
        exact ⟨hsqlt, one_lt_inv₀ hsqpos |>.mpr hsqlt⟩
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hUopen.mem_nhds hcU),
        self_mem_nhdsWithin] with z hzU hzne
      refine ite_eq_right ?_
      rintro ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst hk0
        rw [zpow_zero] at hk
        exact hzne (by calc z = c⁻¹ * (c * z) := (inv_mul_cancel_left₀ hc z).symm
          _ = c⁻¹ := by rw [hk, mul_one])
      · apply norm_zpow_not_mem_annulus hq0 hq1 hk0
        have hzn : ‖q‖ ^ k = ‖c * z‖ := by rw [← norm_zpow, ← hk]
        exact ⟨hzn ▸ hzU.1.le, hzn ▸ hzU.2.le⟩
    exact TauCeti.differentiableAt_of_eventuallyEq_div hA hB hfc hB0 hdA hBd hcd₀ hGc hGev
  have hGdiff : DifferentiableOn ℂ G {0}ᶜ := by
    intro z hz
    by_cases hex : ∃ k : ℤ, c * z = q ^ k
    · obtain ⟨k, hk⟩ := hex
      have hshift : q ^ (-k) * z = c⁻¹ := by
        calc q ^ (-k) * z = c⁻¹ * (q ^ (-k) * (c * z)) := by field_simp [hc]
          _ = c⁻¹ * (q ^ (-k) * q ^ k) := by rw [hk]
          _ = c⁻¹ := by rw [← zpow_add₀ hq0, neg_add_cancel, zpow_zero, mul_one]
      have hcomp : DifferentiableAt ℂ (fun w ↦ G (q ^ (-k) * w)) z :=
        (hshift ▸ hG_diff_c).comp z (differentiableAt_const (q ^ (-k)) |>.mul differentiableAt_id)
      have hev : G =ᶠ[𝓝 z] fun w ↦ G (q ^ (-k) * w) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
        exact (hG_zpow (-k) w hw).symm
      exact (hcomp.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hBz : B z ≠ 0 := by
        rw [Ne, qTheta_eq_zero_iff hq0 hq1 (mul_ne_zero hc hz)]
        exact hex
      have hfw : DifferentiableAt ℂ f z := hf.differentiableAt (isOpen_compl_singleton.mem_nhds hz)
      have hBw : DifferentiableAt ℂ B z :=
        hBdiff.differentiableAt (isOpen_compl_singleton.mem_nhds hz)
      have hev : G =ᶠ[𝓝 z] fun w ↦ f w / B w := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hz, hBw.continuousAt.eventually_ne hBz]
          with w hw hBwne
        refine ite_eq_right ?_
        rintro ⟨k, hk⟩
        exact hBwne ((qTheta_eq_zero_iff hq0 hq1 (mul_ne_zero hc hw)).mpr ⟨k, hk⟩)
      exact ((hfw.div hBw hBz).congr_of_eventuallyEq hev).differentiableWithinAt
  let K : Set ℂ := closedBall 0 1 \ ball 0 ‖q‖
  have hKcomp : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).diff isOpen_ball
  have hKsub : K ⊆ {0}ᶜ := by
    intro z hz hz0
    subst hz0
    simp only [K, Set.mem_sdiff, mem_ball, dist_zero_right, norm_zero, not_lt] at hz
    linarith [norm_pos_iff.mpr hq0]
  obtain ⟨M, hM⟩ := hKcomp.exists_bound_of_continuousOn (hGdiff.continuousOn.mono hKsub)
  have hHdiff : Differentiable ℂ (fun w ↦ G (cexp w)) := fun w ↦
    (hGdiff.differentiableAt (isOpen_compl_singleton.mem_nhds (Complex.exp_ne_zero w))).comp w
      (Complex.differentiableAt_exp)
  have hHbdd : ∀ w : ℂ, ‖G (cexp w)‖ ≤ M := by
    intro w
    obtain ⟨k, hlo, hhi⟩ := exists_zpow_mul_mem_annulus hq0 hq1 (Complex.exp_ne_zero w)
    rw [← hG_zpow k (cexp w) (Complex.exp_ne_zero w)]
    refine hM (q ^ k * cexp w) ?_
    simp only [K, Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt]
    exact ⟨hhi, hlo⟩
  have hconst : ∀ z : ℂ, z ≠ 0 → G z = G 1 := by
    intro z hz
    have h1 := hHdiff.apply_eq_apply_of_bounded
      (isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨w, rfl⟩; exact hHbdd w⟩)
      (Complex.log z) 0
    simpa [Complex.exp_log hz, Complex.exp_zero] using h1
  refine ⟨G 1, fun z hz ↦ ?_⟩
  by_cases hex : ∃ k : ℤ, c * z = q ^ k
  · obtain ⟨k, hk⟩ := hex
    have hBz : TauCeti.qTheta q (c * z) = 0 :=
      (qTheta_eq_zero_iff hq0 hq1 (mul_ne_zero hc hz)).mpr ⟨k, hk⟩
    have hf_zpow : ∀ (m : ℤ), f (q ^ m * c⁻¹) = 0 := by
      intro m
      induction m using Int.induction_on with
      | zero => simpa using hfc
      | succ n ih =>
        rw [zpow_add_one₀ hq0, show q ^ (n : ℤ) * q * c⁻¹ = q * (q ^ (n : ℤ) * c⁻¹) by ring,
          hper _ (mul_ne_zero (zpow_ne_zero _ hq0) (inv_ne_zero hc)), ih, mul_zero]
      | pred n ih =>
        have hqn : q ^ (-(n : ℤ) - 1) * c⁻¹ ≠ 0 :=
          mul_ne_zero (zpow_ne_zero _ hq0) (inv_ne_zero hc)
        have hstep : q * (q ^ (-(n : ℤ) - 1) * c⁻¹) = q ^ (-(n : ℤ)) * c⁻¹ := by
          calc q * (q ^ (-(n : ℤ) - 1) * c⁻¹)
              = (q ^ (-(n : ℤ) - 1) * q) * c⁻¹ := by ring
            _ = q ^ (-(n : ℤ) - 1 + 1) * c⁻¹ := by rw [← zpow_add_one₀ hq0]
            _ = q ^ (-(n : ℤ)) * c⁻¹ := by ring_nf
        have hmul := hper _ hqn
        rw [hstep, ih] at hmul
        exact (mul_eq_zero.mp hmul.symm).resolve_left
          (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hc hqn)))
    have hz_eq : z = q ^ k * c⁻¹ := by
      calc z = (c * z) * c⁻¹ := by field_simp [hc]
        _ = q ^ k * c⁻¹ := by rw [hk]
    rw [hz_eq, hf_zpow k, ← hz_eq, hBz, mul_zero]
  · have hBz : B z ≠ 0 := by
      rw [Ne, qTheta_eq_zero_iff hq0 hq1 (mul_ne_zero hc hz)]
      exact hex
    have hGz : G z = f z / B z := ite_eq_right hex
    rw [← hconst z hz, hGz, div_mul_cancel₀ _ hBz]

end Uniqueness

/-! ### Symmetric four-term $q$-theta identity -/

section FourTerm

open Complex Filter Topology Set

private lemma qTheta_div_q {q w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hw : w ≠ 0) :
    TauCeti.qTheta q (w / q) = -q⁻¹ * w * TauCeti.qTheta q w := by
  have hwq : w / q ≠ 0 := div_ne_zero hw hq0
  have h := TauCeti.qTheta_mul_left hq1 hq0 hwq
  rw [mul_div_cancel₀ w hq0] at h
  have hmul := congrArg (fun x ↦ -(w / q) * x) h
  calc TauCeti.qTheta q (w / q)
      = -(w / q) * (-(w / q)⁻¹ * TauCeti.qTheta q (w / q)) := by field_simp [hw, hq0]
    _ = -(w / q) * TauCeti.qTheta q w := hmul.symm
    _ = -q⁻¹ * w * TauCeti.qTheta q w := by ring

private lemma qTheta_inv_sq_mul_q {q z : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz : z ≠ 0) :
    TauCeti.qTheta q (((q * z) ^ 2)⁻¹) =
      q ^ (-3 : ℤ) * z ^ (-4 : ℤ) * TauCeti.qTheta q ((z ^ 2)⁻¹) := by
  have harg : ((q * z) ^ 2)⁻¹ = q ^ (-2 : ℤ) * (z ^ 2)⁻¹ := by
    rw [mul_pow, mul_inv, zpow_neg, zpow_two, sq]
  rw [harg, qTheta_mul_zpow hq0 hq1 (inv_ne_zero (pow_ne_zero 2 hz)) (-2)]
  have h1 : (-1 : ℂ) ^ (-2 : ℤ) = 1 := by norm_num
  have h2 : (-((-2 : ℤ) * (-2 - 1) / 2) : ℤ) = -3 := by norm_num
  have h3 : ((z ^ 2)⁻¹ : ℂ) ^ (-(-2 : ℤ)) = z ^ (-4 : ℤ) := by
    rw [neg_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, inv_pow, ← pow_mul,
      show (2 * 2 : ℕ) = 4 by rfl, zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast]
  rw [h1, h2, h3, one_mul]

private lemma differentiableAt_qTheta {q w : ℂ} (hq1 : ‖q‖ < 1) (hw : w ≠ 0) :
    DifferentiableAt ℂ (TauCeti.qTheta q) w :=
  (TauCeti.differentiableOn_qTheta hq1).differentiableAt (isOpen_compl_singleton.mem_nhds hw)

private lemma continuousAt_qTheta {q w : ℂ} (hq1 : ‖q‖ < 1) (hw : w ≠ 0) :
    ContinuousAt (TauCeti.qTheta q) w :=
  (differentiableAt_qTheta hq1 hw).continuousAt

private lemma hasDerivAt_qTheta_div_ne_zero {q a z : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha : a ≠ 0) (hz : z ≠ 0) (h0 : TauCeti.qTheta q (a / z) = 0) :
    deriv (fun w ↦ TauCeti.qTheta q (a / w)) z ≠ 0 := by
  obtain ⟨k, hk⟩ := (qTheta_eq_zero_iff hq0 hq1 (div_ne_zero ha hz)).mp h0
  set u : ℂ := q ^ (-k) * a
  have hu : u ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) ha
  have huz : u / z = 1 := by
    dsimp only [u]
    calc q ^ (-k) * a / z = q ^ (-k) * (a / z) := by ring
      _ = q ^ (-k) * q ^ k := by rw [hk]
      _ = 1 := by rw [← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
  set c₀ : ℂ := (-1 : ℂ) ^ k * q ^ (-(k * (k - 1) / 2))
  have hc₀ : c₀ ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ hq0)
  let g : ℂ → ℂ := fun w ↦ c₀ * (w / u) ^ k
  let h : ℂ → ℂ := fun w ↦ TauCeti.qTheta q (u / w)
  have hev : (fun w ↦ TauCeti.qTheta q (a / w)) =ᶠ[𝓝 z] fun w ↦ g w * h w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
    have haw : a / w = q ^ k * (u / w) := by
      dsimp only [u]
      calc a / w = (q ^ k * q ^ (-k)) * (a / w) := by
            rw [← zpow_add₀ hq0, add_neg_cancel, zpow_zero, one_mul]
        _ = q ^ k * (q ^ (-k) * a / w) := by ring
    rw [haw, qTheta_mul_zpow hq0 hq1 (div_ne_zero hu hw) k]
    have hpow : (u / w) ^ (-k) = (w / u) ^ k := by rw [zpow_neg, ← inv_zpow, inv_div]
    dsimp only [g, h, c₀]
    rw [hpow]
  have hg_diff : DifferentiableAt ℂ g z := by
    have hdiv : DifferentiableAt ℂ (fun w ↦ w / u) z := differentiableAt_id.div_const u
    have hval : z / u ≠ 0 := div_ne_zero hz hu
    exact differentiableAt_const c₀ |>.mul (hdiv.zpow (Or.inl hval))
  set d₀ : ℂ := -(∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2
  have hd₀ : d₀ ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hq1))
  have hh_deriv : HasDerivAt h (d₀ * (u * -(z ^ 2)⁻¹)) z := by
    have hinv : HasDerivAt (fun w ↦ u / w) (u * -(z ^ 2)⁻¹) z := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hz).const_mul u
    have hq1_at : HasDerivAt (TauCeti.qTheta q) d₀ (u / z) := by
      rw [huz]; exact TauCeti.hasDerivAt_qTheta_one hq1
    exact hq1_at.comp z hinv
  have hh0 : h z = 0 := by simp [h, huz]
  have hprod : HasDerivAt (fun w ↦ g w * h w) (g z * (d₀ * (u * -(z ^ 2)⁻¹))) z := by
    have h1 := hg_diff.hasDerivAt.fun_mul hh_deriv
    rw [hh0, mul_zero, zero_add] at h1
    exact h1
  rw [(hprod.congr_of_eventuallyEq hev).deriv]
  have hgz : g z ≠ 0 := mul_ne_zero hc₀ (zpow_ne_zero _ (div_ne_zero hz hu))
  exact mul_ne_zero hgz (mul_ne_zero hd₀ (mul_ne_zero hu (neg_ne_zero.mpr (inv_ne_zero
    (pow_ne_zero 2 hz)))))

private lemma deriv_mul_ne_zero_of_zero_left {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (hf0 : f z = 0) (hfd : deriv f z ≠ 0) (hgne : g z ≠ 0) :
    deriv (fun w ↦ f w * g w) z ≠ 0 := by
  rw [(hf.hasDerivAt.fun_mul hg.hasDerivAt).deriv, hf0, zero_mul, add_zero]
  exact mul_ne_zero hfd hgne

private lemma eventually_ne_zero_of_hasDerivAt_ne_zero {f : ℂ → ℂ} {z d : ℂ}
    (hd : HasDerivAt f d z) (hf0 : f z = 0) (hd0 : d ≠ 0) :
    ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
  have htend : Tendsto (slope f z) (𝓝[≠] z) (𝓝 d) := hasDerivAt_iff_tendsto_slope.mp hd
  filter_upwards [htend.eventually_ne hd0, self_mem_nhdsWithin] with w hw _ hfw
  apply hw
  simp [slope_def_field, hfw, hf0]

private noncomputable def fourTermLHS (q b₀ b₁ b₂ b₃ : ℂ) : ℂ :=
  TauCeti.qTheta q ((b₀ ^ 2)⁻¹) * TauCeti.qTheta q (b₁ * b₂) * TauCeti.qTheta q (b₁ * b₃) *
    TauCeti.qTheta q (b₂ * b₃) * TauCeti.qTheta q (b₂ / b₁) * TauCeti.qTheta q (b₃ / b₁) *
    TauCeti.qTheta q (b₃ / b₂) +
  (-(b₁ / b₀)) * TauCeti.qTheta q ((b₁ ^ 2)⁻¹) * TauCeti.qTheta q (b₀ * b₂) *
    TauCeti.qTheta q (b₀ * b₃) * TauCeti.qTheta q (b₂ * b₃) * TauCeti.qTheta q (b₂ / b₀) *
    TauCeti.qTheta q (b₃ / b₀) * TauCeti.qTheta q (b₃ / b₂) +
  (b₂ ^ 2 / (b₀ * b₁)) * TauCeti.qTheta q ((b₂ ^ 2)⁻¹) * TauCeti.qTheta q (b₀ * b₁) *
    TauCeti.qTheta q (b₀ * b₃) * TauCeti.qTheta q (b₁ * b₃) * TauCeti.qTheta q (b₁ / b₀) *
    TauCeti.qTheta q (b₃ / b₀) * TauCeti.qTheta q (b₃ / b₁) +
  (-(b₃ ^ 3 / (b₀ * b₁ * b₂))) * TauCeti.qTheta q ((b₃ ^ 2)⁻¹) * TauCeti.qTheta q (b₀ * b₁) *
    TauCeti.qTheta q (b₀ * b₂) * TauCeti.qTheta q (b₁ * b₂) * TauCeti.qTheta q (b₁ / b₀) *
    TauCeti.qTheta q (b₂ / b₀) * TauCeti.qTheta q (b₂ / b₁)

private noncomputable def fourTermRHS (q b₀ b₁ b₂ b₃ : ℂ) : ℂ :=
  2 * TauCeti.qTheta q (b₀ * b₁ * b₂ * b₃) * TauCeti.qTheta q (b₁ / b₀) *
    TauCeti.qTheta q (b₂ / b₀) * TauCeti.qTheta q (b₃ / b₀) * TauCeti.qTheta q (b₂ / b₁) *
    TauCeti.qTheta q (b₃ / b₁) * TauCeti.qTheta q (b₃ / b₂)

private lemma qTheta_fourTerm_mul_generic {q b₀ b₁ b₂ b₃ : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hb0 : b₀ ≠ 0) (hb1 : b₁ ≠ 0) (hb2 : b₂ ≠ 0) (hb3 : b₃ ≠ 0)
    (h12 : ∀ k : ℤ, b₂ / b₁ ≠ q ^ k) (h13 : ∀ k : ℤ, b₃ / b₁ ≠ q ^ k)
    (h23 : ∀ k : ℤ, b₃ / b₂ ≠ q ^ k) (hb1sq : ∀ k : ℤ, b₁ ^ 2 ≠ q ^ k)
    (hb12 : ∀ k : ℤ, b₁ * b₂ ≠ q ^ k) (hb13 : ∀ k : ℤ, b₁ * b₃ ≠ q ^ k)
    (hb23 : ∀ k : ℤ, b₂ * b₃ ≠ q ^ k) :
    fourTermLHS q b₀ b₁ b₂ b₃ = fourTermRHS q b₀ b₁ b₂ b₃ := by
  let F : ℂ → ℂ := fun z ↦ fourTermLHS q z b₁ b₂ b₃
  let D : ℂ → ℂ := fun z ↦
    TauCeti.qTheta q (b₁ / z) * TauCeti.qTheta q (b₂ / z) * TauCeti.qTheta q (b₃ / z)
  have hDiff_mul : ∀ {a z : ℂ}, a ≠ 0 → z ≠ 0 →
      DifferentiableAt ℂ (fun w ↦ TauCeti.qTheta q (w * a)) z := fun {a z} ha hz ↦
    (differentiableAt_qTheta hq1 (mul_ne_zero hz ha)).comp z (differentiableAt_id.mul_const a)
  have hDiff_div : ∀ {a z : ℂ}, a ≠ 0 → z ≠ 0 →
      DifferentiableAt ℂ (fun w ↦ TauCeti.qTheta q (a / w)) z := fun {a z} ha hz ↦
    (differentiableAt_qTheta hq1 (div_ne_zero ha hz)).comp z
      (differentiableAt_const a |>.div differentiableAt_id hz)
  have hDiff_inv_sq : ∀ {z : ℂ}, z ≠ 0 →
      DifferentiableAt ℂ (fun w ↦ TauCeti.qTheta q ((w ^ 2)⁻¹)) z := fun {z} hz ↦
    (differentiableAt_qTheta hq1 (inv_ne_zero (pow_ne_zero 2 hz))).comp z
      ((differentiableAt_id.pow 2).inv (pow_ne_zero 2 hz))
  have hFdiff : DifferentiableOn ℂ F {0}ᶜ := by
    intro z hz
    have ht0 : DifferentiableAt ℂ (fun w ↦ TauCeti.qTheta q ((w ^ 2)⁻¹) *
        TauCeti.qTheta q (b₁ * b₂) * TauCeti.qTheta q (b₁ * b₃) * TauCeti.qTheta q (b₂ * b₃) *
        TauCeti.qTheta q (b₂ / b₁) * TauCeti.qTheta q (b₃ / b₁) *
        TauCeti.qTheta q (b₃ / b₂)) z := by
      exact ((((((hDiff_inv_sq hz).mul_const _).mul_const _).mul_const _).mul_const _).mul_const
        _).mul_const _
    have ht1 : DifferentiableAt ℂ (fun w ↦ (-(b₁ / w)) * TauCeti.qTheta q ((b₁ ^ 2)⁻¹) *
        TauCeti.qTheta q (w * b₂) * TauCeti.qTheta q (w * b₃) * TauCeti.qTheta q (b₂ * b₃) *
        TauCeti.qTheta q (b₂ / w) * TauCeti.qTheta q (b₃ / w) *
        TauCeti.qTheta q (b₃ / b₂)) z := by
      exact (((((((((differentiableAt_const b₁).div differentiableAt_id hz).neg).mul_const
        _).mul (hDiff_mul hb2 hz)).mul (hDiff_mul hb3 hz)).mul_const _).mul
        (hDiff_div hb2 hz)).mul (hDiff_div hb3 hz)).mul_const _
    have hdiv2 : DifferentiableAt ℂ (fun w ↦ b₂ ^ 2 / (w * b₁)) z :=
      (differentiableAt_const (b₂ ^ 2)).div (differentiableAt_id.mul_const b₁) (mul_ne_zero hz hb1)
    have ht2 : DifferentiableAt ℂ (fun w ↦ (b₂ ^ 2 / (w * b₁)) * TauCeti.qTheta q ((b₂ ^ 2)⁻¹) *
        TauCeti.qTheta q (w * b₁) * TauCeti.qTheta q (w * b₃) * TauCeti.qTheta q (b₁ * b₃) *
        TauCeti.qTheta q (b₁ / w) * TauCeti.qTheta q (b₃ / w) *
        TauCeti.qTheta q (b₃ / b₁)) z := by
      exact ((((((hdiv2.mul_const _).mul (hDiff_mul hb1 hz)).mul (hDiff_mul hb3 hz)).mul_const
        _).mul (hDiff_div hb1 hz)).mul (hDiff_div hb3 hz)).mul_const _
    have hden3 : DifferentiableAt ℂ (fun w ↦ w * b₁ * b₂) z :=
      (differentiableAt_id.mul_const b₁).mul_const b₂
    have hdiv3 : DifferentiableAt ℂ (fun w ↦ -(b₃ ^ 3 / (w * b₁ * b₂))) z :=
      ((differentiableAt_const (b₃ ^ 3)).div hden3 (mul_ne_zero (mul_ne_zero hz hb1) hb2)).neg
    have ht3 : DifferentiableAt ℂ (fun w ↦ (-(b₃ ^ 3 / (w * b₁ * b₂))) *
        TauCeti.qTheta q ((b₃ ^ 2)⁻¹) * TauCeti.qTheta q (w * b₁) * TauCeti.qTheta q (w * b₂) *
        TauCeti.qTheta q (b₁ * b₂) * TauCeti.qTheta q (b₁ / w) * TauCeti.qTheta q (b₂ / w) *
        TauCeti.qTheta q (b₂ / b₁)) z := by
      exact ((((((hdiv3.mul_const _).mul (hDiff_mul hb1 hz)).mul (hDiff_mul hb2 hz)).mul_const
        _).mul (hDiff_div hb1 hz)).mul (hDiff_div hb2 hz)).mul_const _
    exact (((ht0.add ht1).add ht2).add ht3).differentiableWithinAt
  have hDdiff : DifferentiableOn ℂ D {0}ᶜ := fun z hz ↦
    (((hDiff_div hb1 hz).mul (hDiff_div hb2 hz)).mul (hDiff_div hb3 hz)).differentiableWithinAt
  have hF_q : ∀ z : ℂ, z ≠ 0 → F (q * z) = q ^ (-3 : ℤ) * z ^ (-4 : ℤ) * F z := by
    intro z hz
    have hq_mul : ∀ a : ℂ, a ≠ 0 →
        TauCeti.qTheta q (q * z * a) = -(z * a)⁻¹ * TauCeti.qTheta q (z * a) := fun a ha ↦ by
      rw [mul_assoc, TauCeti.qTheta_mul_left hq1 hq0 (mul_ne_zero hz ha)]
    have hq_div : ∀ a : ℂ, a ≠ 0 →
        TauCeti.qTheta q (a / (q * z)) = -q⁻¹ * (a / z) * TauCeti.qTheta q (a / z) := fun a ha ↦ by
      rw [show a / (q * z) = (a / z) / q by ring, qTheta_div_q hq0 hq1 (div_ne_zero ha hz)]
    dsimp only [F, fourTermLHS]
    rw [qTheta_inv_sq_mul_q hq0 hq1 hz, hq_mul b₁ hb1, hq_mul b₂ hb2, hq_mul b₃ hb3,
      hq_div b₁ hb1, hq_div b₂ hb2, hq_div b₃ hb3]
    have hq3 : q ^ (-3 : ℤ) = (q ^ 3)⁻¹ := by
      rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
    have hz4 : z ^ (-4 : ℤ) = (z ^ 4)⁻¹ := by
      rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast]
    rw [hq3, hz4]
    field_simp [hq0, hz, hb1, hb2, hb3]
  have hD_q : ∀ z : ℂ, z ≠ 0 →
      D (q * z) = -(q ^ (-3 : ℤ) * b₁ * b₂ * b₃ * z ^ (-3 : ℤ)) * D z := by
    intro z hz
    have hq_div : ∀ a : ℂ, a ≠ 0 →
        TauCeti.qTheta q (a / (q * z)) = -q⁻¹ * (a / z) * TauCeti.qTheta q (a / z) := fun a ha ↦ by
      rw [show a / (q * z) = (a / z) / q by ring, qTheta_div_q hq0 hq1 (div_ne_zero ha hz)]
    dsimp only [D]
    rw [hq_div b₁ hb1, hq_div b₂ hb2, hq_div b₃ hb3]
    have hq3 : q ^ (-3 : ℤ) = (q ^ 3)⁻¹ := by
      rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
    have hz3 : z ^ (-3 : ℤ) = (z ^ 3)⁻¹ := by
      rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
    rw [hq3, hz3]
    field_simp [hq0, hz]
  have hFb1 : F b₁ = 0 := by
    dsimp only [F, fourTermLHS]
    rw [div_self hb1, TauCeti.qTheta_one]
    ring
  have hFb2 : F b₂ = 0 := by
    dsimp only [F, fourTermLHS]
    rw [div_self hb2, TauCeti.qTheta_one]
    have hinv : TauCeti.qTheta q (b₁ / b₂) = -(b₁ / b₂) * TauCeti.qTheta q (b₂ / b₁) := by
      rw [← inv_div b₂ b₁, qTheta_inv hq1 (div_ne_zero hb2 hb1), inv_div]
    rw [hinv, mul_comm b₂ b₁]
    field_simp [hb1, hb2]
    ring
  have hFb3 : F b₃ = 0 := by
    dsimp only [F, fourTermLHS]
    rw [div_self hb3, TauCeti.qTheta_one]
    have hinv1 : TauCeti.qTheta q (b₁ / b₃) = -(b₁ / b₃) * TauCeti.qTheta q (b₃ / b₁) := by
      rw [← inv_div b₃ b₁, qTheta_inv hq1 (div_ne_zero hb3 hb1), inv_div]
    have hinv2 : TauCeti.qTheta q (b₂ / b₃) = -(b₂ / b₃) * TauCeti.qTheta q (b₃ / b₂) := by
      rw [← inv_div b₃ b₂, qTheta_inv hq1 (div_ne_zero hb3 hb2), inv_div]
    rw [hinv1, hinv2, mul_comm b₃ b₁, mul_comm b₃ b₂]
    field_simp [hb1, hb2, hb3]
    ring
  have hF_zpow_zero : ∀ {w : ℂ}, w ≠ 0 → F w = 0 → ∀ k : ℤ, F (q ^ k * w) = 0 := by
    intro w hw hFw k
    induction k using Int.induction_on with
    | zero => simpa using hFw
    | succ n ih =>
      rw [zpow_add_one₀ hq0, show q ^ (n : ℤ) * q * w = q * (q ^ (n : ℤ) * w) by ring,
        hF_q _ (mul_ne_zero (zpow_ne_zero _ hq0) hw), ih, mul_zero]
    | pred n ih =>
      have hqn : q ^ (-(n : ℤ) - 1) * w ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hw
      have hstep : q * (q ^ (-(n : ℤ) - 1) * w) = q ^ (-(n : ℤ)) * w := by
        calc q * (q ^ (-(n : ℤ) - 1) * w)
            = (q ^ (-(n : ℤ) - 1) * q) * w := by ring
          _ = q ^ (-(n : ℤ) - 1 + 1) * w := by rw [← zpow_add_one₀ hq0]
          _ = q ^ (-(n : ℤ)) * w := by ring_nf
      have hmul := hF_q _ hqn
      rw [hstep, ih] at hmul
      exact (mul_eq_zero.mp hmul.symm).resolve_left
        (mul_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ hqn))
  have hF_zero_of_D_zero : ∀ z : ℂ, z ≠ 0 → D z = 0 → F z = 0 := by
    intro z hz hDz
    dsimp only [D] at hDz
    rcases mul_eq_zero.mp hDz with h12z | h3z
    · rcases mul_eq_zero.mp h12z with h1z | h2z
      · obtain ⟨k, hk⟩ := (qTheta_eq_zero_iff hq0 hq1 (div_ne_zero hb1 hz)).mp h1z
        have hz_eq : z = q ^ (-k) * b₁ := by
          rw [zpow_neg, ← hk]; field_simp [hb1, hz]
        rw [hz_eq]; exact hF_zpow_zero hb1 hFb1 (-k)
      · obtain ⟨k, hk⟩ := (qTheta_eq_zero_iff hq0 hq1 (div_ne_zero hb2 hz)).mp h2z
        have hz_eq : z = q ^ (-k) * b₂ := by
          rw [zpow_neg, ← hk]; field_simp [hb2, hz]
        rw [hz_eq]; exact hF_zpow_zero hb2 hFb2 (-k)
    · obtain ⟨k, hk⟩ := (qTheta_eq_zero_iff hq0 hq1 (div_ne_zero hb3 hz)).mp h3z
      have hz_eq : z = q ^ (-k) * b₃ := by
        rw [zpow_neg, ← hk]; field_simp [hb3, hz]
      rw [hz_eq]; exact hF_zpow_zero hb3 hFb3 (-k)
  have hD_deriv_ne_zero : ∀ z : ℂ, z ≠ 0 → D z = 0 → deriv D z ≠ 0 := by
    intro z hz hDz
    dsimp only [D] at hDz
    rcases mul_eq_zero.mp hDz with h12z | h3z
    · rcases mul_eq_zero.mp h12z with h1z | h2z
      · obtain ⟨k, hk⟩ := (qTheta_eq_zero_iff hq0 hq1 (div_ne_zero hb1 hz)).mp h1z
        have h2ne : TauCeti.qTheta q (b₂ / z) ≠ 0 := by
          intro h0
          obtain ⟨m, hm⟩ := (qTheta_eq_zero_iff hq0 hq1 (div_ne_zero hb2 hz)).mp h0
          apply h12 (m - k)
          rw [zpow_sub₀ hq0, ← hm, ← hk]; field_simp [hb1, hz]
        have h3ne : TauCeti.qTheta q (b₃ / z) ≠ 0 := by
          intro h0
          obtain ⟨m, hm⟩ := (qTheta_eq_zero_iff hq0 hq1 (div_ne_zero hb3 hz)).mp h0
          apply h13 (m - k)
          rw [zpow_sub₀ hq0, ← hm, ← hk]; field_simp [hb1, hz]
        have hEq : D = fun w ↦
            TauCeti.qTheta q (b₁ / w) * (TauCeti.qTheta q (b₂ / w) * TauCeti.qTheta q (b₃ / w))
              := by
          ext w; dsimp only [D]; ring
        rw [hEq]
        exact deriv_mul_ne_zero_of_zero_left (hDiff_div hb1 hz)
          ((hDiff_div hb2 hz).mul (hDiff_div hb3 hz)) h1z
          (hasDerivAt_qTheta_div_ne_zero hq0 hq1 hb1 hz h1z) (mul_ne_zero h2ne h3ne)
      · obtain ⟨k, hk⟩ := (qTheta_eq_zero_iff hq0 hq1 (div_ne_zero hb2 hz)).mp h2z
        have h1ne : TauCeti.qTheta q (b₁ / z) ≠ 0 := by
          intro h0
          obtain ⟨m, hm⟩ := (qTheta_eq_zero_iff hq0 hq1 (div_ne_zero hb1 hz)).mp h0
          apply h12 (k - m)
          rw [zpow_sub₀ hq0, ← hk, ← hm]; field_simp [hb1, hz]
        have h3ne : TauCeti.qTheta q (b₃ / z) ≠ 0 := by
          intro h0
          obtain ⟨m, hm⟩ := (qTheta_eq_zero_iff hq0 hq1 (div_ne_zero hb3 hz)).mp h0
          apply h23 (m - k)
          rw [zpow_sub₀ hq0, ← hm, ← hk]; field_simp [hb2, hz]
        have hEq : D = fun w ↦
            TauCeti.qTheta q (b₂ / w) * (TauCeti.qTheta q (b₁ / w) * TauCeti.qTheta q (b₃ / w))
              := by
          ext w; dsimp only [D]; ring
        rw [hEq]
        exact deriv_mul_ne_zero_of_zero_left (hDiff_div hb2 hz)
          ((hDiff_div hb1 hz).mul (hDiff_div hb3 hz)) h2z
          (hasDerivAt_qTheta_div_ne_zero hq0 hq1 hb2 hz h2z) (mul_ne_zero h1ne h3ne)
    · obtain ⟨k, hk⟩ := (qTheta_eq_zero_iff hq0 hq1 (div_ne_zero hb3 hz)).mp h3z
      have h1ne : TauCeti.qTheta q (b₁ / z) ≠ 0 := by
        intro h0
        obtain ⟨m, hm⟩ := (qTheta_eq_zero_iff hq0 hq1 (div_ne_zero hb1 hz)).mp h0
        apply h13 (k - m)
        rw [zpow_sub₀ hq0, ← hk, ← hm]; field_simp [hb1, hz]
      have h2ne : TauCeti.qTheta q (b₂ / z) ≠ 0 := by
        intro h0
        obtain ⟨m, hm⟩ := (qTheta_eq_zero_iff hq0 hq1 (div_ne_zero hb2 hz)).mp h0
        apply h23 (k - m)
        rw [zpow_sub₀ hq0, ← hk, ← hm]; field_simp [hb2, hz]
      have hEq : D = fun w ↦
          TauCeti.qTheta q (b₃ / w) * (TauCeti.qTheta q (b₁ / w) * TauCeti.qTheta q (b₂ / w)) := by
        ext w; dsimp only [D]; ring
      rw [hEq]
      exact deriv_mul_ne_zero_of_zero_left (hDiff_div hb3 hz)
        ((hDiff_div hb1 hz).mul (hDiff_div hb2 hz)) h3z
        (hasDerivAt_qTheta_div_ne_zero hq0 hq1 hb3 hz h3z) (mul_ne_zero h1ne h2ne)
  classical
  let H : ℂ → ℂ := fun z ↦ if D z = 0 then deriv F z / deriv D z else F z / D z
  have hHdiff : DifferentiableOn ℂ H {0}ᶜ := by
    intro z hz
    have hFz : DifferentiableAt ℂ F z :=
      hFdiff.differentiableAt (isOpen_compl_singleton.mem_nhds hz)
    have hDz_diff : DifferentiableAt ℂ D z :=
      hDdiff.differentiableAt (isOpen_compl_singleton.mem_nhds hz)
    by_cases hDz : D z = 0
    · have hA : AnalyticAt ℂ F z := hFdiff.analyticAt (isOpen_compl_singleton.mem_nhds hz)
      have hB : AnalyticAt ℂ D z := hDdiff.analyticAt (isOpen_compl_singleton.mem_nhds hz)
      have hDd : deriv D z ≠ 0 := hD_deriv_ne_zero z hz hDz
      have hdA : HasDerivAt F ((deriv F z / deriv D z) * deriv D z) z := by
        rw [div_mul_cancel₀ _ hDd]; exact hFz.hasDerivAt
      have hHev : ∀ᶠ w in 𝓝[≠] z, H w = F w / D w := by
        filter_upwards [eventually_ne_zero_of_hasDerivAt_ne_zero hDz_diff.hasDerivAt hDz hDd]
          with w hw
        exact ite_eq_right hw
      have hHz : H z = deriv F z / deriv D z := ite_eq_left hDz
      exact (TauCeti.differentiableAt_of_eventuallyEq_div hA hB (hF_zero_of_D_zero z hz hDz) hDz
        hdA hDz_diff.hasDerivAt hDd hHz hHev).differentiableWithinAt
    · have hev : H =ᶠ[𝓝 z] fun w ↦ F w / D w := by
        filter_upwards [hDz_diff.continuousAt.eventually_ne hDz] with w hw
        exact ite_eq_right hw
      exact ((hFz.div hDz_diff hDz).congr_of_eventuallyEq hev).differentiableWithinAt
  have hH_q_ne : ∀ z : ℂ, z ≠ 0 → D z ≠ 0 → H (q * z) = -(b₁ * b₂ * b₃ * z)⁻¹ * H z := by
    intro z hz hDz
    have hDqz : D (q * z) ≠ 0 := by
      rw [hD_q z hz]
      exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (zpow_ne_zero _ hq0) hb1) hb2) hb3) (zpow_ne_zero _ hz))) hDz
    dsimp only [H]
    rw [ite_eq_right hDqz, ite_eq_right hDz, hF_q z hz, hD_q z hz]
    have hz4 : z ^ (-4 : ℤ) = z⁻¹ * z ^ (-3 : ℤ) := by
      rw [← zpow_neg_one, ← zpow_add₀ hz]; norm_num
    rw [hz4]
    have hq3 : q ^ (-3 : ℤ) ≠ 0 := zpow_ne_zero _ hq0
    have hz3 : z ^ (-3 : ℤ) ≠ 0 := zpow_ne_zero _ hz
    field_simp [hq3, hz3, hb1, hb2, hb3, hz, hDz]
  have hH_q : ∀ z : ℂ, z ≠ 0 → H (q * z) = -(b₁ * b₂ * b₃ * z)⁻¹ * H z := by
    intro z hz
    by_cases hDz : D z = 0
    · have hDz_diff : DifferentiableAt ℂ D z :=
        hDdiff.differentiableAt (isOpen_compl_singleton.mem_nhds hz)
      have hDd : deriv D z ≠ 0 := hD_deriv_ne_zero z hz hDz
      have hev : (fun w ↦ H (q * w)) =ᶠ[𝓝[≠] z] fun w ↦ -(b₁ * b₂ * b₃ * w)⁻¹ * H w := by
        filter_upwards
          [eventually_nhdsWithin_of_eventually_nhds (isOpen_compl_singleton.mem_nhds hz),
           eventually_ne_zero_of_hasDerivAt_ne_zero hDz_diff.hasDerivAt hDz hDd] with w hw hDw
        exact hH_q_ne w hw hDw
      have hL : ContinuousAt (fun w ↦ H (q * w)) z :=
        ((hHdiff.differentiableAt (isOpen_compl_singleton.mem_nhds (mul_ne_zero hq0 hz))).comp z
          (differentiableAt_const q |>.mul differentiableAt_id)).continuousAt
      have hR : ContinuousAt (fun w ↦ -(b₁ * b₂ * b₃ * w)⁻¹ * H w) z :=
        (((continuousAt_const.fun_mul continuousAt_id).inv₀
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hb1 hb2) hb3) hz)).neg).fun_mul
          (hHdiff.differentiableAt (isOpen_compl_singleton.mem_nhds hz)).continuousAt
      exact tendsto_nhds_unique (hL.continuousWithinAt (s := {z}ᶜ)).tendsto
        ((hR.continuousWithinAt (s := {z}ᶜ)).tendsto.congr' hev.symm)
    · exact hH_q_ne z hz hDz
  have hprod_ne : b₁ * b₂ * b₃ ≠ 0 := mul_ne_zero (mul_ne_zero hb1 hb2) hb3
  obtain ⟨C, hC⟩ := eq_const_mul_qTheta_of_mul_q hq0 hq1 hprod_ne hHdiff hH_q
  set Δ₁₂₃ : ℂ :=
    TauCeti.qTheta q (b₂ / b₁) * TauCeti.qTheta q (b₃ / b₁) * TauCeti.qTheta q (b₃ / b₂)
  have hFb1inv : F b₁⁻¹ = 2 * TauCeti.qTheta q (b₁ ^ 2) * TauCeti.qTheta q (b₁ * b₂) *
      TauCeti.qTheta q (b₁ * b₃) * TauCeti.qTheta q (b₂ * b₃) * Δ₁₂₃ := by
    dsimp only [F, fourTermLHS, Δ₁₂₃]
    rw [inv_mul_cancel₀ hb1, TauCeti.qTheta_one]
    have hinv_sq : ((b₁⁻¹ ^ 2)⁻¹ : ℂ) = b₁ ^ 2 := by rw [inv_pow, inv_inv]
    have hth_inv : TauCeti.qTheta q ((b₁ ^ 2)⁻¹) = -(b₁ ^ 2)⁻¹ * TauCeti.qTheta q (b₁ ^ 2) :=
      qTheta_inv hq1 (pow_ne_zero 2 hb1)
    have h1 : b₁⁻¹ * b₂ = b₂ / b₁ := by rw [div_eq_mul_inv, mul_comm]
    have h2 : b₁⁻¹ * b₃ = b₃ / b₁ := by rw [div_eq_mul_inv, mul_comm]
    have h3 : b₂ / b₁⁻¹ = b₁ * b₂ := by rw [div_inv_eq_mul, mul_comm]
    have h4 : b₃ / b₁⁻¹ = b₁ * b₃ := by rw [div_inv_eq_mul, mul_comm]
    rw [hinv_sq, hth_inv, h1, h2, h3, h4]
    field_simp [hb1]
    ring
  have hDb1inv : D b₁⁻¹ =
      TauCeti.qTheta q (b₁ ^ 2) * TauCeti.qTheta q (b₁ * b₂) * TauCeti.qTheta q (b₁ * b₃) := by
    dsimp only [D]
    rw [div_inv_eq_mul, div_inv_eq_mul, div_inv_eq_mul, sq, mul_comm b₂ b₁, mul_comm b₃ b₁]
  have hDb1inv_ne : D b₁⁻¹ ≠ 0 := by
    rw [hDb1inv]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · rw [Ne, qTheta_eq_zero_iff hq0 hq1 (pow_ne_zero 2 hb1)]; exact not_exists.mpr hb1sq
    · rw [Ne, qTheta_eq_zero_iff hq0 hq1 (mul_ne_zero hb1 hb2)]; exact not_exists.mpr hb12
    · rw [Ne, qTheta_eq_zero_iff hq0 hq1 (mul_ne_zero hb1 hb3)]; exact not_exists.mpr hb13
  have htb23_ne : TauCeti.qTheta q (b₂ * b₃) ≠ 0 := by
    rw [Ne, qTheta_eq_zero_iff hq0 hq1 (mul_ne_zero hb2 hb3)]; exact not_exists.mpr hb23
  have hC_val : C = 2 * Δ₁₂₃ := by
    have h1 := hC b₁⁻¹ (inv_ne_zero hb1)
    have harg : b₁ * b₂ * b₃ * b₁⁻¹ = b₂ * b₃ := by field_simp [hb1]
    rw [harg] at h1
    have hHb1 : H b₁⁻¹ = 2 * TauCeti.qTheta q (b₂ * b₃) * Δ₁₂₃ := by
      dsimp only [H]
      rw [ite_eq_right hDb1inv_ne, hFb1inv, hDb1inv]
      have hsq_ne : TauCeti.qTheta q (b₁ ^ 2) ≠ 0 := by
        rw [Ne, qTheta_eq_zero_iff hq0 hq1 (pow_ne_zero 2 hb1)]; exact not_exists.mpr hb1sq
      have h12_ne : TauCeti.qTheta q (b₁ * b₂) ≠ 0 := by
        rw [Ne, qTheta_eq_zero_iff hq0 hq1 (mul_ne_zero hb1 hb2)]; exact not_exists.mpr hb12
      have h13_ne : TauCeti.qTheta q (b₁ * b₃) ≠ 0 := by
        rw [Ne, qTheta_eq_zero_iff hq0 hq1 (mul_ne_zero hb1 hb3)]; exact not_exists.mpr hb13
      field_simp [hsq_ne, h12_ne, h13_ne]
    rw [hHb1] at h1
    have h2 : (C - 2 * Δ₁₂₃) * TauCeti.qTheta q (b₂ * b₃) = 0 := by linear_combination -h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right htb23_ne)
  have hRHS_eq : fourTermRHS q b₀ b₁ b₂ b₃ =
      2 * Δ₁₂₃ * TauCeti.qTheta q (b₁ * b₂ * b₃ * b₀) * D b₀ := by
    dsimp only [fourTermRHS, D, Δ₁₂₃]
    rw [show b₀ * b₁ * b₂ * b₃ = b₁ * b₂ * b₃ * b₀ by ring]
    ring
  rw [hRHS_eq]
  change F b₀ = _
  by_cases hDb0 : D b₀ = 0
  · rw [hF_zero_of_D_zero b₀ hb0 hDb0, hDb0, mul_zero]
  · have hHb0 : F b₀ / D b₀ = 2 * Δ₁₂₃ * TauCeti.qTheta q (b₁ * b₂ * b₃ * b₀) := by
      have h1 := hC b₀ hb0
      dsimp only [H] at h1
      rw [ite_eq_right hDb0, hC_val] at h1
      exact h1
    calc F b₀ = (F b₀ / D b₀) * D b₀ := (div_mul_cancel₀ _ hDb0).symm
      _ = 2 * Δ₁₂₃ * TauCeti.qTheta q (b₁ * b₂ * b₃ * b₀) * D b₀ := by rw [hHb0]

private lemma eq_of_eq_on_compl_countable {f g : ℂ → ℂ} {x : ℂ} {S : Set ℂ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hS : S.Countable)
    (heq : ∀ y ∉ S, f y = g y) : f x = g x := by
  have hdense : Dense Sᶜ := hS.dense_compl ℂ
  have hx : x ∈ closure Sᶜ := hdense x
  rw [mem_closure_iff_clusterPt] at hx
  have : (𝓝[Sᶜ] x).NeBot := hx
  exact tendsto_nhds_unique (hf.continuousWithinAt (s := Sᶜ)).tendsto
    ((hg.continuousWithinAt (s := Sᶜ)).tendsto.congr' (by
      filter_upwards [self_mem_nhdsWithin] with y hy using (heq y hy).symm))

private lemma continuousAt_qTheta_comp {q : ℂ} (hq1 : ‖q‖ < 1) {g : ℂ → ℂ} {x : ℂ}
    (hg : ContinuousAt g x) (hgx : g x ≠ 0) :
    ContinuousAt (fun w ↦ TauCeti.qTheta q (g w)) x :=
  (continuousAt_qTheta hq1 hgx).comp hg

private lemma continuousAt_fourTermLHS_b3 {q b₀ b₁ b₂ b₃ : ℂ} (hq1 : ‖q‖ < 1)
    (hb0 : b₀ ≠ 0) (hb1 : b₁ ≠ 0) (hb2 : b₂ ≠ 0) (hb3 : b₃ ≠ 0) :
    ContinuousAt (fun w ↦ fourTermLHS q b₀ b₁ b₂ w) b₃ := by
  have hm : ∀ {a : ℂ}, a ≠ 0 → ContinuousAt (fun w ↦ TauCeti.qTheta q (a * w)) b₃ := fun ha ↦
    continuousAt_qTheta_comp hq1 (continuousAt_const.fun_mul continuousAt_id) (mul_ne_zero ha hb3)
  have hd : ∀ {a : ℂ}, a ≠ 0 → ContinuousAt (fun w ↦ TauCeti.qTheta q (w / a)) b₃ := fun ha ↦
    continuousAt_qTheta_comp hq1 (continuousAt_id.div continuousAt_const ha) (div_ne_zero hb3 ha)
  have hsq : ContinuousAt (fun w ↦ TauCeti.qTheta q ((w ^ 2)⁻¹)) b₃ :=
    continuousAt_qTheta_comp hq1 ((continuousAt_id.fun_pow 2).inv₀ (pow_ne_zero 2 hb3))
      (inv_ne_zero (pow_ne_zero 2 hb3))
  have hrat : ContinuousAt (fun w ↦ -(w ^ 3 / (b₀ * b₁ * b₂))) b₃ :=
    ((continuousAt_id.fun_pow 3).div continuousAt_const
      (mul_ne_zero (mul_ne_zero hb0 hb1) hb2)).neg
  dsimp only [fourTermLHS]
  refine ContinuousAt.fun_add (ContinuousAt.fun_add (ContinuousAt.fun_add ?_ ?_) ?_) ?_
  · exact ((((continuousAt_const.fun_mul (hm hb1)).fun_mul (hm hb2)).fun_mul
      continuousAt_const).fun_mul (hd hb1)).fun_mul (hd hb2)
  · exact ((((continuousAt_const.fun_mul (hm hb0)).fun_mul (hm hb2)).fun_mul
      continuousAt_const).fun_mul (hd hb0)).fun_mul (hd hb2)
  · exact ((((continuousAt_const.fun_mul (hm hb0)).fun_mul (hm hb1)).fun_mul
      continuousAt_const).fun_mul (hd hb0)).fun_mul (hd hb1)
  · exact ((((((hrat.fun_mul hsq).fun_mul continuousAt_const).fun_mul
      continuousAt_const).fun_mul continuousAt_const).fun_mul continuousAt_const).fun_mul
      continuousAt_const).fun_mul continuousAt_const

private lemma continuousAt_fourTermRHS_b3 {q b₀ b₁ b₂ b₃ : ℂ} (hq1 : ‖q‖ < 1)
    (hb0 : b₀ ≠ 0) (hb1 : b₁ ≠ 0) (hb2 : b₂ ≠ 0) (hb3 : b₃ ≠ 0) :
    ContinuousAt (fun w ↦ fourTermRHS q b₀ b₁ b₂ w) b₃ := by
  have hd : ∀ {a : ℂ}, a ≠ 0 → ContinuousAt (fun w ↦ TauCeti.qTheta q (w / a)) b₃ := fun ha ↦
    continuousAt_qTheta_comp hq1 (continuousAt_id.div continuousAt_const ha) (div_ne_zero hb3 ha)
  have hprod : ContinuousAt (fun w ↦ TauCeti.qTheta q (b₀ * b₁ * b₂ * w)) b₃ :=
    continuousAt_qTheta_comp hq1 (continuousAt_const.fun_mul continuousAt_id)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 hb1) hb2) hb3)
  dsimp only [fourTermRHS]
  exact ((((((continuousAt_const.fun_mul hprod).fun_mul continuousAt_const).fun_mul
    continuousAt_const).fun_mul (hd hb0)).fun_mul continuousAt_const).fun_mul (hd hb1)).fun_mul
    (hd hb2)

private lemma continuousAt_fourTermLHS_b2 {q b₀ b₁ b₂ b₃ : ℂ} (hq1 : ‖q‖ < 1)
    (hb0 : b₀ ≠ 0) (hb1 : b₁ ≠ 0) (hb2 : b₂ ≠ 0) (hb3 : b₃ ≠ 0) :
    ContinuousAt (fun w ↦ fourTermLHS q b₀ b₁ w b₃) b₂ := by
  have hml : ∀ {a : ℂ}, a ≠ 0 → ContinuousAt (fun w ↦ TauCeti.qTheta q (a * w)) b₂ := fun ha ↦
    continuousAt_qTheta_comp hq1 (continuousAt_const.fun_mul continuousAt_id) (mul_ne_zero ha hb2)
  have hmr : ∀ {a : ℂ}, a ≠ 0 → ContinuousAt (fun w ↦ TauCeti.qTheta q (w * a)) b₂ := fun ha ↦
    continuousAt_qTheta_comp hq1 (continuousAt_id.fun_mul continuousAt_const) (mul_ne_zero hb2 ha)
  have hdl : ∀ {a : ℂ}, a ≠ 0 → ContinuousAt (fun w ↦ TauCeti.qTheta q (a / w)) b₂ := fun ha ↦
    continuousAt_qTheta_comp hq1 (continuousAt_const.div continuousAt_id hb2) (div_ne_zero ha hb2)
  have hdr : ∀ {a : ℂ}, a ≠ 0 → ContinuousAt (fun w ↦ TauCeti.qTheta q (w / a)) b₂ := fun ha ↦
    continuousAt_qTheta_comp hq1 (continuousAt_id.div continuousAt_const ha) (div_ne_zero hb2 ha)
  have hsq : ContinuousAt (fun w ↦ TauCeti.qTheta q ((w ^ 2)⁻¹)) b₂ :=
    continuousAt_qTheta_comp hq1 ((continuousAt_id.fun_pow 2).inv₀ (pow_ne_zero 2 hb2))
      (inv_ne_zero (pow_ne_zero 2 hb2))
  have hrat2 : ContinuousAt (fun w ↦ w ^ 2 / (b₀ * b₁)) b₂ :=
    (continuousAt_id.fun_pow 2).div continuousAt_const (mul_ne_zero hb0 hb1)
  have hrat3 : ContinuousAt (fun w ↦ -(b₃ ^ 3 / (b₀ * b₁ * w))) b₂ :=
    (continuousAt_const.div (continuousAt_const.fun_mul continuousAt_id)
      (mul_ne_zero (mul_ne_zero hb0 hb1) hb2)).neg
  dsimp only [fourTermLHS]
  refine ContinuousAt.fun_add (ContinuousAt.fun_add (ContinuousAt.fun_add ?_ ?_) ?_) ?_
  · exact (((((continuousAt_const.fun_mul (hml hb1)).fun_mul continuousAt_const).fun_mul
      (hmr hb3)).fun_mul (hdr hb1)).fun_mul continuousAt_const).fun_mul (hdl hb3)
  · exact (((((continuousAt_const.fun_mul (hml hb0)).fun_mul continuousAt_const).fun_mul
      (hmr hb3)).fun_mul (hdr hb0)).fun_mul continuousAt_const).fun_mul (hdl hb3)
  · exact ((((((hrat2.fun_mul hsq).fun_mul continuousAt_const).fun_mul
      continuousAt_const).fun_mul continuousAt_const).fun_mul continuousAt_const).fun_mul
      continuousAt_const).fun_mul continuousAt_const
  · exact ((((((hrat3.fun_mul continuousAt_const).fun_mul continuousAt_const).fun_mul
      (hml hb0)).fun_mul (hml hb1)).fun_mul continuousAt_const).fun_mul (hdr hb0)).fun_mul
      (hdr hb1)

private lemma continuousAt_fourTermRHS_b2 {q b₀ b₁ b₂ b₃ : ℂ} (hq1 : ‖q‖ < 1)
    (hb0 : b₀ ≠ 0) (hb1 : b₁ ≠ 0) (hb2 : b₂ ≠ 0) (hb3 : b₃ ≠ 0) :
    ContinuousAt (fun w ↦ fourTermRHS q b₀ b₁ w b₃) b₂ := by
  have hdl : ∀ {a : ℂ}, a ≠ 0 → ContinuousAt (fun w ↦ TauCeti.qTheta q (a / w)) b₂ := fun ha ↦
    continuousAt_qTheta_comp hq1 (continuousAt_const.div continuousAt_id hb2) (div_ne_zero ha hb2)
  have hdr : ∀ {a : ℂ}, a ≠ 0 → ContinuousAt (fun w ↦ TauCeti.qTheta q (w / a)) b₂ := fun ha ↦
    continuousAt_qTheta_comp hq1 (continuousAt_id.div continuousAt_const ha) (div_ne_zero hb2 ha)
  have hprod : ContinuousAt (fun w ↦ TauCeti.qTheta q (b₀ * b₁ * w * b₃)) b₂ :=
    continuousAt_qTheta_comp hq1
      ((continuousAt_const.fun_mul continuousAt_id).fun_mul continuousAt_const)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 hb1) hb2) hb3)
  dsimp only [fourTermRHS]
  exact ((((((continuousAt_const.fun_mul hprod).fun_mul continuousAt_const).fun_mul
    (hdr hb0)).fun_mul continuousAt_const).fun_mul (hdr hb1)).fun_mul continuousAt_const).fun_mul
    (hdl hb3)

private lemma continuousAt_fourTermLHS_b1 {q b₀ b₁ b₂ b₃ : ℂ} (hq1 : ‖q‖ < 1)
    (hb0 : b₀ ≠ 0) (hb1 : b₁ ≠ 0) (hb2 : b₂ ≠ 0) (hb3 : b₃ ≠ 0) :
    ContinuousAt (fun w ↦ fourTermLHS q b₀ w b₂ b₃) b₁ := by
  have hml : ∀ {a : ℂ}, a ≠ 0 → ContinuousAt (fun w ↦ TauCeti.qTheta q (a * w)) b₁ := fun ha ↦
    continuousAt_qTheta_comp hq1 (continuousAt_const.fun_mul continuousAt_id) (mul_ne_zero ha hb1)
  have hmr : ∀ {a : ℂ}, a ≠ 0 → ContinuousAt (fun w ↦ TauCeti.qTheta q (w * a)) b₁ := fun ha ↦
    continuousAt_qTheta_comp hq1 (continuousAt_id.fun_mul continuousAt_const) (mul_ne_zero hb1 ha)
  have hdl : ∀ {a : ℂ}, a ≠ 0 → ContinuousAt (fun w ↦ TauCeti.qTheta q (a / w)) b₁ := fun ha ↦
    continuousAt_qTheta_comp hq1 (continuousAt_const.div continuousAt_id hb1) (div_ne_zero ha hb1)
  have hdr : ∀ {a : ℂ}, a ≠ 0 → ContinuousAt (fun w ↦ TauCeti.qTheta q (w / a)) b₁ := fun ha ↦
    continuousAt_qTheta_comp hq1 (continuousAt_id.div continuousAt_const ha) (div_ne_zero hb1 ha)
  have hsq : ContinuousAt (fun w ↦ TauCeti.qTheta q ((w ^ 2)⁻¹)) b₁ :=
    continuousAt_qTheta_comp hq1 ((continuousAt_id.fun_pow 2).inv₀ (pow_ne_zero 2 hb1))
      (inv_ne_zero (pow_ne_zero 2 hb1))
  have hrat1 : ContinuousAt (fun w ↦ -(w / b₀)) b₁ :=
    (continuousAt_id.div continuousAt_const hb0).neg
  have hrat2 : ContinuousAt (fun w ↦ b₂ ^ 2 / (b₀ * w)) b₁ :=
    continuousAt_const.div (continuousAt_const.fun_mul continuousAt_id) (mul_ne_zero hb0 hb1)
  have hrat3 : ContinuousAt (fun w ↦ -(b₃ ^ 3 / (b₀ * w * b₂))) b₁ :=
    (continuousAt_const.div
      ((continuousAt_const.fun_mul continuousAt_id).fun_mul continuousAt_const)
      (mul_ne_zero (mul_ne_zero hb0 hb1) hb2)).neg
  dsimp only [fourTermLHS]
  refine ContinuousAt.fun_add (ContinuousAt.fun_add (ContinuousAt.fun_add ?_ ?_) ?_) ?_
  · exact (((((continuousAt_const.fun_mul (hmr hb2)).fun_mul (hmr hb3)).fun_mul
      continuousAt_const).fun_mul (hdl hb2)).fun_mul (hdl hb3)).fun_mul continuousAt_const
  · exact ((((((hrat1.fun_mul hsq).fun_mul continuousAt_const).fun_mul
      continuousAt_const).fun_mul continuousAt_const).fun_mul continuousAt_const).fun_mul
      continuousAt_const).fun_mul continuousAt_const
  · exact ((((((hrat2.fun_mul continuousAt_const).fun_mul (hml hb0)).fun_mul
      continuousAt_const).fun_mul (hmr hb3)).fun_mul (hdr hb0)).fun_mul continuousAt_const).fun_mul
      (hdl hb3)
  · exact ((((((hrat3.fun_mul continuousAt_const).fun_mul (hml hb0)).fun_mul
      continuousAt_const).fun_mul (hmr hb2)).fun_mul (hdr hb0)).fun_mul continuousAt_const).fun_mul
      (hdl hb2)

private lemma continuousAt_fourTermRHS_b1 {q b₀ b₁ b₂ b₃ : ℂ} (hq1 : ‖q‖ < 1)
    (hb0 : b₀ ≠ 0) (hb1 : b₁ ≠ 0) (hb2 : b₂ ≠ 0) (hb3 : b₃ ≠ 0) :
    ContinuousAt (fun w ↦ fourTermRHS q b₀ w b₂ b₃) b₁ := by
  have hdl : ∀ {a : ℂ}, a ≠ 0 → ContinuousAt (fun w ↦ TauCeti.qTheta q (a / w)) b₁ := fun ha ↦
    continuousAt_qTheta_comp hq1 (continuousAt_const.div continuousAt_id hb1) (div_ne_zero ha hb1)
  have hdr : ∀ {a : ℂ}, a ≠ 0 → ContinuousAt (fun w ↦ TauCeti.qTheta q (w / a)) b₁ := fun ha ↦
    continuousAt_qTheta_comp hq1 (continuousAt_id.div continuousAt_const ha) (div_ne_zero hb1 ha)
  have hprod : ContinuousAt (fun w ↦ TauCeti.qTheta q (b₀ * w * b₂ * b₃)) b₁ :=
    continuousAt_qTheta_comp hq1
      (((continuousAt_const.fun_mul continuousAt_id).fun_mul continuousAt_const).fun_mul
        continuousAt_const)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 hb1) hb2) hb3)
  dsimp only [fourTermRHS]
  exact ((((((continuousAt_const.fun_mul hprod).fun_mul (hdr hb0)).fun_mul
    continuousAt_const).fun_mul continuousAt_const).fun_mul (hdl hb2)).fun_mul (hdl hb3)).fun_mul
    continuousAt_const

private lemma qTheta_fourTerm_mul_step3 {q b₀ b₁ b₂ b₃ : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hb0 : b₀ ≠ 0) (hb1 : b₁ ≠ 0) (hb2 : b₂ ≠ 0) (hb3 : b₃ ≠ 0)
    (h12 : ∀ k : ℤ, b₂ / b₁ ≠ q ^ k) (hb1sq : ∀ k : ℤ, b₁ ^ 2 ≠ q ^ k)
    (hb12 : ∀ k : ℤ, b₁ * b₂ ≠ q ^ k) :
    fourTermLHS q b₀ b₁ b₂ b₃ = fourTermRHS q b₀ b₁ b₂ b₃ := by
  let S₃ : Set ℂ := ({0} ∪ ⋃ k : ℤ, {q ^ k * b₁}) ∪ (⋃ k : ℤ, {q ^ k * b₂}) ∪
    (⋃ k : ℤ, {q ^ k * b₁⁻¹}) ∪ (⋃ k : ℤ, {q ^ k * b₂⁻¹})
  have hS₃ : S₃.Countable :=
    ((((countable_singleton 0).union (countable_iUnion fun _ ↦ countable_singleton _)).union
      (countable_iUnion fun _ ↦ countable_singleton _)).union
      (countable_iUnion fun _ ↦ countable_singleton _)).union
      (countable_iUnion fun _ ↦ countable_singleton _)
  refine eq_of_eq_on_compl_countable (f := fun w ↦ fourTermLHS q b₀ b₁ b₂ w)
    (g := fun w ↦ fourTermRHS q b₀ b₁ b₂ w) (continuousAt_fourTermLHS_b3 hq1 hb0 hb1 hb2 hb3)
    (continuousAt_fourTermRHS_b3 hq1 hb0 hb1 hb2 hb3) hS₃ fun w hw ↦ ?_
  simp only [S₃, mem_union, mem_singleton_iff, mem_iUnion, not_or, not_exists] at hw
  refine qTheta_fourTerm_mul_generic hq0 hq1 hb0 hb1 hb2 hw.1.1.1.1 h12 ?_ ?_ hb1sq hb12 ?_ ?_
  · intro k h; exact hw.1.1.1.2 k (by rw [← h]; field_simp [hb1])
  · intro k h; exact hw.1.1.2 k (by rw [← h]; field_simp [hb2])
  · intro k h; exact hw.1.2 k (by rw [← h]; field_simp [hb1])
  · intro k h; exact hw.2 k (by rw [← h]; field_simp [hb2])

private lemma qTheta_fourTerm_mul_step2 {q b₀ b₁ b₂ b₃ : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hb0 : b₀ ≠ 0) (hb1 : b₁ ≠ 0) (hb2 : b₂ ≠ 0) (hb3 : b₃ ≠ 0)
    (hb1sq : ∀ k : ℤ, b₁ ^ 2 ≠ q ^ k) :
    fourTermLHS q b₀ b₁ b₂ b₃ = fourTermRHS q b₀ b₁ b₂ b₃ := by
  let S₂ : Set ℂ := ({0} ∪ ⋃ k : ℤ, {q ^ k * b₁}) ∪ (⋃ k : ℤ, {q ^ k * b₁⁻¹})
  have hS₂ : S₂.Countable :=
    ((countable_singleton 0).union (countable_iUnion fun _ ↦ countable_singleton _)).union
      (countable_iUnion fun _ ↦ countable_singleton _)
  refine eq_of_eq_on_compl_countable (f := fun w ↦ fourTermLHS q b₀ b₁ w b₃)
    (g := fun w ↦ fourTermRHS q b₀ b₁ w b₃) (continuousAt_fourTermLHS_b2 hq1 hb0 hb1 hb2 hb3)
    (continuousAt_fourTermRHS_b2 hq1 hb0 hb1 hb2 hb3) hS₂ fun w hw ↦ ?_
  simp only [S₂, mem_union, mem_singleton_iff, mem_iUnion, not_or, not_exists] at hw
  refine qTheta_fourTerm_mul_step3 hq0 hq1 hb0 hb1 hw.1.1 hb3 ?_ hb1sq ?_
  · intro k h; exact hw.1.2 k (by rw [← h]; field_simp [hb1])
  · intro k h; exact hw.2 k (by rw [← h]; field_simp [hb1])

/-- **Cleared-denominator symmetric four-term $q$-theta identity**: for all nonzero
$q, b_0, b_1, b_2, b_3 \in \mathbb{C}$ with $\lVert q \rVert < 1$, clearing denominators in the
four-term $q$-theta sum yields an unconditional identity on $(\mathbb{C} \setminus \{0\})^4$. -/
theorem qTheta_fourTerm_mul {q b₀ b₁ b₂ b₃ : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hb0 : b₀ ≠ 0) (hb1 : b₁ ≠ 0) (hb2 : b₂ ≠ 0) (hb3 : b₃ ≠ 0) :
    TauCeti.qTheta q ((b₀ ^ 2)⁻¹) * TauCeti.qTheta q (b₁ * b₂) * TauCeti.qTheta q (b₁ * b₃) *
      TauCeti.qTheta q (b₂ * b₃) * TauCeti.qTheta q (b₂ / b₁) * TauCeti.qTheta q (b₃ / b₁) *
      TauCeti.qTheta q (b₃ / b₂) +
    (-(b₁ / b₀)) * TauCeti.qTheta q ((b₁ ^ 2)⁻¹) * TauCeti.qTheta q (b₀ * b₂) *
      TauCeti.qTheta q (b₀ * b₃) * TauCeti.qTheta q (b₂ * b₃) * TauCeti.qTheta q (b₂ / b₀) *
      TauCeti.qTheta q (b₃ / b₀) * TauCeti.qTheta q (b₃ / b₂) +
    (b₂ ^ 2 / (b₀ * b₁)) * TauCeti.qTheta q ((b₂ ^ 2)⁻¹) * TauCeti.qTheta q (b₀ * b₁) *
      TauCeti.qTheta q (b₀ * b₃) * TauCeti.qTheta q (b₁ * b₃) * TauCeti.qTheta q (b₁ / b₀) *
      TauCeti.qTheta q (b₃ / b₀) * TauCeti.qTheta q (b₃ / b₁) +
    (-(b₃ ^ 3 / (b₀ * b₁ * b₂))) * TauCeti.qTheta q ((b₃ ^ 2)⁻¹) * TauCeti.qTheta q (b₀ * b₁) *
      TauCeti.qTheta q (b₀ * b₂) * TauCeti.qTheta q (b₁ * b₂) * TauCeti.qTheta q (b₁ / b₀) *
      TauCeti.qTheta q (b₂ / b₀) * TauCeti.qTheta q (b₂ / b₁) =
    2 * TauCeti.qTheta q (b₀ * b₁ * b₂ * b₃) * TauCeti.qTheta q (b₁ / b₀) *
      TauCeti.qTheta q (b₂ / b₀) * TauCeti.qTheta q (b₃ / b₀) * TauCeti.qTheta q (b₂ / b₁) *
      TauCeti.qTheta q (b₃ / b₁) * TauCeti.qTheta q (b₃ / b₂) := by
  change fourTermLHS q b₀ b₁ b₂ b₃ = fourTermRHS q b₀ b₁ b₂ b₃
  let S₁ : Set ℂ := {0} ∪ ⋃ k : ℤ, {w : ℂ | w ^ 2 = q ^ k}
  have hS₁ : S₁.Countable := by
    refine (countable_singleton 0).union (countable_iUnion fun k ↦ ?_)
    by_cases hne : ({w : ℂ | w ^ 2 = q ^ k} : Set ℂ).Nonempty
    · obtain ⟨w₀, hw₀⟩ := hne
      refine ((countable_singleton w₀).union (countable_singleton (-w₀))).mono ?_
      intro w hw
      have hsq : w ^ 2 = w₀ ^ 2 := hw.trans hw₀.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rw [not_nonempty_iff_eq_empty.mp hne]; exact countable_empty
  refine eq_of_eq_on_compl_countable (f := fun w ↦ fourTermLHS q b₀ w b₂ b₃)
    (g := fun w ↦ fourTermRHS q b₀ w b₂ b₃) (continuousAt_fourTermLHS_b1 hq1 hb0 hb1 hb2 hb3)
    (continuousAt_fourTermRHS_b1 hq1 hb0 hb1 hb2 hb3) hS₁ fun w hw ↦ ?_
  simp only [S₁, mem_union, mem_singleton_iff, mem_iUnion, mem_ofPred_eq, not_or,
    not_exists] at hw
  exact qTheta_fourTerm_mul_step2 hq0 hq1 hb0 hw.1 hb2 hb3 hw.2

/-- **Symmetric four-term $q$-theta identity in quotient form**: for $q \ne 0$,
$\lVert q \rVert < 1$, and $b : \mathrm{Fin}\, 4 \to \mathbb{C}$ with $b_j \ne 0$ and
$\theta_q(b_k / b_j) \ne 0$ for $j \ne k$,
$$\sum_{j=0}^{3}
  \frac{\theta_q(b_j^{-2}) \prod_{\substack{r < s \\ r,s \ne j}} \theta_q(b_r b_s)}
  {\prod_{k \ne j} \theta_q(b_k / b_j)} = 2\,\theta_q(b_0 b_1 b_2 b_3).$$ -/
theorem qTheta_fourTerm_sum {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {b : Fin 4 → ℂ}
    (hb : ∀ j : Fin 4, b j ≠ 0)
    (hpair : ∀ j k : Fin 4, j ≠ k → TauCeti.qTheta q (b k / b j) ≠ 0) :
    (∑ j : Fin 4,
      TauCeti.qTheta q ((b j ^ 2)⁻¹) *
        (∏ r ∈ Finset.univ.erase j, ∏ s ∈ (Finset.univ.erase j).filter (r < ·),
          TauCeti.qTheta q (b r * b s)) /
        (∏ k ∈ Finset.univ.erase j, TauCeti.qTheta q (b k / b j))) =
      2 * TauCeti.qTheta q (∏ i : Fin 4, b i) := by
  have hmul := qTheta_fourTerm_mul hq0 hq1 (hb 0) (hb 1) (hb 2) (hb 3)
  have hinv : ∀ i j : Fin 4,
      TauCeti.qTheta q (b i / b j) = -(b i / b j) * TauCeti.qTheta q (b j / b i) := fun i j ↦ by
    rw [← inv_div (b j) (b i), qTheta_inv hq1 (div_ne_zero (hb j) (hb i)), inv_div]
  have hne01 : TauCeti.qTheta q (b 1 / b 0) ≠ 0 := hpair 0 1 (by decide)
  have hne02 : TauCeti.qTheta q (b 2 / b 0) ≠ 0 := hpair 0 2 (by decide)
  have hne03 : TauCeti.qTheta q (b 3 / b 0) ≠ 0 := hpair 0 3 (by decide)
  have hne12 : TauCeti.qTheta q (b 2 / b 1) ≠ 0 := hpair 1 2 (by decide)
  have hne13 : TauCeti.qTheta q (b 3 / b 1) ≠ 0 := hpair 1 3 (by decide)
  have hne23 : TauCeti.qTheta q (b 3 / b 2) ≠ 0 := hpair 2 3 (by decide)
  rw [Fin.sum_univ_four, Fin.prod_univ_four]
  have he0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  have he1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
  have he2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
  have he3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
  rw [he0, he1, he2, he3]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, Finset.filter_insert, Finset.filter_singleton,
    Fin.reduceLT, ite_true, ite_false, Finset.prod_empty, mul_one]
  rw [hinv 0 1, hinv 0 2, hinv 1 2, hinv 0 3, hinv 1 3, hinv 2 3]
  set t0 := TauCeti.qTheta q ((b 0 ^ 2)⁻¹)
  set t1 := TauCeti.qTheta q ((b 1 ^ 2)⁻¹)
  set t2 := TauCeti.qTheta q ((b 2 ^ 2)⁻¹)
  set t3 := TauCeti.qTheta q ((b 3 ^ 2)⁻¹)
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  have hb3 := hb 3
  have hmul' :
      t0 * TauCeti.qTheta q (b 1 * b 2) * TauCeti.qTheta q (b 1 * b 3) *
        TauCeti.qTheta q (b 2 * b 3) * TauCeti.qTheta q (b 2 / b 1) * TauCeti.qTheta q (b 3 / b 1) *
        TauCeti.qTheta q (b 3 / b 2) * (b 0 * b 1 * b 2) +
      (-(b 1 ^ 2 * b 2)) * t1 * TauCeti.qTheta q (b 0 * b 2) * TauCeti.qTheta q (b 0 * b 3) *
        TauCeti.qTheta q (b 2 * b 3) * TauCeti.qTheta q (b 2 / b 0) * TauCeti.qTheta q (b 3 / b 0) *
        TauCeti.qTheta q (b 3 / b 2) +
      (b 2 ^ 3) * t2 * TauCeti.qTheta q (b 0 * b 1) * TauCeti.qTheta q (b 0 * b 3) *
        TauCeti.qTheta q (b 1 * b 3) * TauCeti.qTheta q (b 1 / b 0) * TauCeti.qTheta q (b 3 / b 0) *
        TauCeti.qTheta q (b 3 / b 1) +
      (-(b 3 ^ 3)) * t3 * TauCeti.qTheta q (b 0 * b 1) * TauCeti.qTheta q (b 0 * b 2) *
        TauCeti.qTheta q (b 1 * b 2) * TauCeti.qTheta q (b 1 / b 0) * TauCeti.qTheta q (b 2 / b 0) *
        TauCeti.qTheta q (b 2 / b 1) =
      2 * TauCeti.qTheta q (b 0 * b 1 * b 2 * b 3) * TauCeti.qTheta q (b 1 / b 0) *
        TauCeti.qTheta q (b 2 / b 0) * TauCeti.qTheta q (b 3 / b 0) * TauCeti.qTheta q (b 2 / b 1) *
        TauCeti.qTheta q (b 3 / b 1) * TauCeti.qTheta q (b 3 / b 2) * (b 0 * b 1 * b 2) := by
    have h := congrArg (· * (b 0 * b 1 * b 2)) hmul
    change _ * (b 0 * b 1 * b 2) = _ at h
    rw [← h]
    field_simp [hb0, hb1, hb2]
  field_simp [hb0, hb1, hb2, hb3, hne01, hne02, hne03, hne12, hne13, hne23]
  rw [mul_comm (b 2) (b 0), mul_comm (b 3) (b 0), mul_comm (b 1) (b 0),
    show b 1 * b 2 * b 3 * b 0 = b 0 * b 1 * b 2 * b 3 by ring]
  linear_combination hmul'

end FourTerm

end QCalculus
