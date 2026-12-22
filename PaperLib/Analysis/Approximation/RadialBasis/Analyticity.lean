module

public import PaperLib.Analysis.Approximation.RadialBasis.Defs
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real Analyticity, Center Singularity, and Quadratic Rigidity of Radial Basis Kernels

This module establishes off-center real analyticity, center non-analyticity, open-set linear
independence of radial translates, and non-existence of local real-analytic quadratic relations for
the thin-plate spline (`PaperLib.RadialBasis.tpsKernel`) and radial power
(`PaperLib.RadialBasis.radialPowerKernel`) kernels on `EuclideanSpace ℝ (Fin d)`.

## Main results

* `PaperLib.RadialBasis.analyticAt_norm_sq_sub`,
  `PaperLib.RadialBasis.analyticOnNhd_norm_sq_sub`:
  global real analyticity of the squared Euclidean distance $x \mapsto \|x - c\|_2^2$.
* `PaperLib.RadialBasis.analyticAt_tpsKernel_norm_sub`,
  `PaperLib.RadialBasis.analyticOnNhd_tpsKernel_norm_sub`,
  `PaperLib.RadialBasis.analyticAt_radialPowerKernel_norm_sub`,
  `PaperLib.RadialBasis.analyticOnNhd_radialPowerKernel_norm_sub`:
  real analyticity of $x \mapsto \phi_k(\|x - c\|_2)$ and $x \mapsto \psi_\nu(\|x - c\|_2)$ on
  $\mathbb{R}^d \setminus \{c\}$.
* `PaperLib.RadialBasis.not_analyticAt_tpsKernel_norm_sub`,
  `PaperLib.RadialBasis.not_analyticAt_radialPowerKernel_norm_sub`:
  failure of real analyticity at the center $c$ for $d \ge 1$ when $k \ge 1$ or
  $0 < \nu \notin 2\mathbb{N}$.
* `PaperLib.RadialBasis.linearIndependent_tpsKernel_on_open`,
  `PaperLib.RadialBasis.linearIndependent_radialPowerKernel_on_open`:
  linear independence of distinct radial translates on any open subset $U \subseteq \mathbb{R}^d$.
* `PaperLib.RadialBasis.exists_analyticAt_eqOn_Ioo_of_sq_eq_quadratic`:
  real-analytic square-root branch extraction on a right neighborhood $(t_0, t_0 + \delta')$ for
  continuous solutions of local real-analytic quadratic equations $g(t)^2 = \alpha(t) g(t) +
  \beta(t)$.
* `PaperLib.RadialBasis.not_eventuallyEq_tpsKernel_quadratic`,
  `PaperLib.RadialBasis.not_eventuallyEq_radialPowerKernel_quadratic`:
  impossibility of local real-analytic quadratic identities for $t \mapsto \phi_k(|t - t_0|)$
  ($k \ge 1$) and $t \mapsto \psi_\nu(|t - t_0|)$ ($\nu > 0$, $\nu \notin \mathbb{Z}$).

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge Monographs on Applied and Computational
  Mathematics, Cambridge University Press, 2004, `doi:10.1017/cbo9780511617539`.
* C. A. Micchelli, *Interpolation of scattered data: Distance matrices and conditionally positive
  definite functions*, *Constructive Approximation* **2** (1986), no. 1, 11–22,
  `doi:10.1007/bf01893414`.
* D. E. Myers, *Kriging, cokriging, radial basis functions and the role of positive definiteness*,
  *Computers & Mathematics with Applications* **24** (1992), no. 12, 139–148,
  `doi:10.1016/0898-1221(92)90176-i`.
* G. Casciola, D. Lazzaro, L. B. Montefusco, and S. Morigi, *Fast surface reconstruction and hole
  filling using positive definite radial basis functions*, *Numerical Algorithms* **39** (2005),
  no. 1–3, 289–305, `doi:10.1007/s11075-004-3643-8`.
* Len Bos, Alvise Sommariva, Marco Vianello, *A note on polynomial-free unisolvence of
  polyharmonic splines at random points*, arXiv:2312.13710 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Real
open scoped Topology

namespace PaperLib.RadialBasis

/-! ### Off-Center Real Analyticity -/

/-- The squared Euclidean distance $x \mapsto \|x - c\|_2^2$ is real analytic at every point of
`EuclideanSpace ℝ (Fin d)`. -/
theorem analyticAt_norm_sq_sub {d : ℕ} (c y : EuclideanSpace ℝ (Fin d)) :
    AnalyticAt ℝ (fun x ↦ ‖x - c‖ ^ 2) y := by
  have hcoord : ∀ i : Fin d, AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) y := by
    intro i
    let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
    exact proj.analyticAt y
  have hsum : AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, (x i - c i) ^ 2) y :=
    Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ ((hcoord i).sub analyticAt_const).pow 2
  refine hsum.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [PiLp.sub_apply]

/-- The squared Euclidean distance $x \mapsto \|x - c\|_2^2$ is real analytic on all of
`EuclideanSpace ℝ (Fin d)`. -/
theorem analyticOnNhd_norm_sq_sub {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (fun x ↦ ‖x - c‖ ^ 2) Set.univ :=
  fun y _ ↦ analyticAt_norm_sq_sub c y

/-- For every `k : ℕ`, the thin-plate spline translate $x \mapsto \phi_k(\|x - c\|_2)$ is real
analytic at every point `y ≠ c`. -/
theorem analyticAt_tpsKernel_norm_sub (k : ℕ) {d : ℕ} {c y : EuclideanSpace ℝ (Fin d)}
    (hyc : y ≠ c) : AnalyticAt ℝ (fun x ↦ tpsKernel k ‖x - c‖) y := by
  have hy_pos : 0 < ‖y - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyc))
  have hsq : AnalyticAt ℝ (fun x ↦ ‖x - c‖ ^ 2) y := analyticAt_norm_sq_sub c y
  have hlog_an : AnalyticAt ℝ (fun x ↦ Real.log (‖x - c‖ ^ 2)) y :=
    (analyticAt_log hy_pos).comp (f := fun x ↦ ‖x - c‖ ^ 2) hsq
  have hform : AnalyticAt ℝ
      (fun x ↦ (‖x - c‖ ^ 2) ^ k * ((1 / 2 : ℝ) * Real.log (‖x - c‖ ^ 2))) y :=
    (hsq.pow k).mul (analyticAt_const.mul hlog_an)
  refine hform.congr ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hyc] with x hx
  have hx_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [tpsKernel_def]
  have hlog : Real.log (‖x - c‖ ^ 2) = 2 * Real.log ‖x - c‖ := by
    rw [sq, Real.log_mul hx_pos.ne' hx_pos.ne']
    ring
  rw [hlog, ← pow_mul']
  ring

/-- For every `k : ℕ`, the thin-plate spline translate $x \mapsto \phi_k(\|x - c\|_2)$ is real
analytic on `{c}ᶜ`. -/
theorem analyticOnNhd_tpsKernel_norm_sub (k : ℕ) {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (fun x ↦ tpsKernel k ‖x - c‖) ({c}ᶜ) :=
  fun _ hy ↦ analyticAt_tpsKernel_norm_sub k hy

/-- For every `ν : ℝ`, the radial power translate $x \mapsto \psi_\nu(\|x - c\|_2)$ is real
analytic at every point `y ≠ c`. -/
theorem analyticAt_radialPowerKernel_norm_sub (ν : ℝ) {d : ℕ} {c y : EuclideanSpace ℝ (Fin d)}
    (hyc : y ≠ c) : AnalyticAt ℝ (fun x ↦ radialPowerKernel ν ‖x - c‖) y := by
  have hy_pos : 0 < ‖y - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyc))
  have hsq : AnalyticAt ℝ (fun x ↦ ‖x - c‖ ^ 2) y := analyticAt_norm_sq_sub c y
  have hlog_an : AnalyticAt ℝ (fun x ↦ Real.log (‖x - c‖ ^ 2)) y :=
    (analyticAt_log hy_pos).comp (f := fun x ↦ ‖x - c‖ ^ 2) hsq
  have hform : AnalyticAt ℝ (fun x ↦ Real.exp ((ν / 2) * Real.log (‖x - c‖ ^ 2))) y :=
    (analyticAt_const.mul hlog_an).rexp'
  refine hform.congr ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hyc] with x hx
  have hx_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [radialPowerKernel_def, Real.rpow_def_of_pos hx_pos]
  have hlog : Real.log (‖x - c‖ ^ 2) = 2 * Real.log ‖x - c‖ := by
    rw [sq, Real.log_mul hx_pos.ne' hx_pos.ne']
    ring
  rw [hlog]
  ring_nf

/-- For every `ν : ℝ`, the radial power translate $x \mapsto \psi_\nu(\|x - c\|_2)$ is real
analytic on `{c}ᶜ`. -/
theorem analyticOnNhd_radialPowerKernel_norm_sub (ν : ℝ) {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (fun x ↦ radialPowerKernel ν ‖x - c‖) ({c}ᶜ) :=
  fun _ hy ↦ analyticAt_radialPowerKernel_norm_sub ν hy

/-! ### Iterated Derivative Helpers for Center Singularity and Quadratic Rigidity -/

private lemma continuousAt_iteratedDeriv_of_analyticAt {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : AnalyticAt ℝ f t₀) (m : ℕ) :
    ContinuousAt (iteratedDeriv m f) t₀ := by
  obtain ⟨u, hu_nhds, hu_cd⟩ :=
    (hf.contDiffAt (n := (⊤ : WithTop ℕ∞))).contDiffOn (m := m) le_top (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have hball_cd : ContDiffOn ℝ m f (Metric.ball t₀ r) := hu_cd.mono hr_sub
  have hcont_within :
      ContinuousOn (iteratedDerivWithin m f (Metric.ball t₀ r)) (Metric.ball t₀ r) :=
    hball_cd.continuousOn_iteratedDerivWithin le_rfl Metric.isOpen_ball.uniqueDiffOn
  have hcont_on : ContinuousOn (iteratedDeriv m f) (Metric.ball t₀ r) :=
    hcont_within.congr fun y hy ↦ (iteratedDerivWithin_of_isOpen Metric.isOpen_ball hy).symm
  exact hcont_on.continuousAt (Metric.ball_mem_nhds t₀ hr_pos)

private def tpsLogCoeff (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => tpsLogCoeff k m * ((2 * k - m : ℕ) : ℝ)

private def tpsConstCoeff (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => tpsLogCoeff k m + tpsConstCoeff k m * ((2 * k - m : ℕ) : ℝ)

private lemma tpsLogCoeff_pos (k : ℕ) : ∀ m ≤ 2 * k, 0 < tpsLogCoeff k m
  | 0, _ => zero_lt_one
  | m + 1, hm => by
    have hm_lt : m < 2 * k := Nat.lt_of_succ_le hm
    have hpos : (0 : ℝ) < ((2 * k - m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hm_lt)
    exact mul_pos (tpsLogCoeff_pos k m hm_lt.le) hpos

private lemma iteratedDerivWithin_tps_Ioo (t₀ δ : ℝ) (k : ℕ) :
    ∀ m ≤ 2 * k, ∀ t ∈ Set.Ioo t₀ (t₀ + δ),
      iteratedDerivWithin m (fun y ↦ (y - t₀) ^ (2 * k) * Real.log (y - t₀))
        (Set.Ioo t₀ (t₀ + δ)) t =
        (tpsLogCoeff k m * Real.log (t - t₀) + tpsConstCoeff k m) * (t - t₀) ^ (2 * k - m)
  | 0, _, t, _ => by
    simp [tpsLogCoeff, tpsConstCoeff, mul_comm]
  | m + 1, hm, t, ht => by
    have hm_le : m ≤ 2 * k := Nat.le_of_succ_le hm
    have ih := iteratedDerivWithin_tps_Ioo t₀ δ k m hm_le
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih t ht)]
    set u : ℝ := t - t₀
    have hu_pos : 0 < u := sub_pos.mpr ht.1
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have hsub : HasDerivAt (fun y : ℝ ↦ y - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    have hlog := hsub.log hu_ne
    have hlin := (hlog.const_mul (tpsLogCoeff k m)).add_const (tpsConstCoeff k m)
    have hpow := hsub.pow (2 * k - m)
    have hmul := hlin.mul hpow
    have hderiv :
        derivWithin (fun x ↦ (tpsLogCoeff k m * Real.log (x - t₀) + tpsConstCoeff k m) *
          (x - t₀) ^ (2 * k - m)) (Set.Ioo t₀ (t₀ + δ)) t =
          (tpsLogCoeff k m * (1 / u)) * u ^ (2 * k - m) +
            (tpsLogCoeff k m * Real.log u + tpsConstCoeff k m) *
              (((2 * k - m : ℕ) : ℝ) * u ^ (2 * k - m - 1) * 1) :=
      hmul.hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht)
    rw [hderiv]
    have hr_succ : 2 * k - m = (2 * k - (m + 1)) + 1 := by omega
    have hr_sub : 2 * k - m - 1 = 2 * k - (m + 1) := by omega
    rw [hr_sub]
    have hpow_eq : u ^ (2 * k - m) = u ^ (2 * k - (m + 1)) * u := by
      rw [hr_succ, pow_succ]
    have hterm1 : (tpsLogCoeff k m * (1 / u)) * u ^ (2 * k - m) =
        tpsLogCoeff k m * u ^ (2 * k - (m + 1)) := by
      rw [hpow_eq, one_div]
      calc
        (tpsLogCoeff k m * u⁻¹) * (u ^ (2 * k - (m + 1)) * u)
          = tpsLogCoeff k m * u ^ (2 * k - (m + 1)) * (u⁻¹ * u) := by ring
        _ = tpsLogCoeff k m * u ^ (2 * k - (m + 1)) := by rw [inv_mul_cancel₀ hu_ne, mul_one]
    rw [hterm1]
    simp only [tpsLogCoeff, tpsConstCoeff]
    ring

private lemma not_exists_analyticAt_eqOn_Ioo_tps (k : ℕ) (t₀ δ : ℝ) (hδ : 0 < δ) :
    ¬ ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ t₀ ∧
      Set.EqOn (fun t ↦ tpsKernel k |t - t₀|) ψ (Set.Ioo t₀ (t₀ + δ)) := by
  rintro ⟨ψ, hψ, heq⟩
  set m : ℕ := 2 * k
  have hcont : ContinuousAt (iteratedDeriv m ψ) t₀ :=
    continuousAt_iteratedDeriv_of_analyticAt hψ m
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  set A : ℝ := tpsLogCoeff k m
  have hA : 0 < A := tpsLogCoeff_pos k m le_rfl
  set B : ℝ := tpsConstCoeff k m
  set L : ℝ := iteratedDeriv m ψ t₀
  set ε : ℝ := min (δ / 2) (min (r₁ / 2) (Real.exp ((L - 1 - B) / A) / 2))
  have hε : 0 < ε := by positivity
  set t : ℝ := t₀ + ε
  have ht_Ioo : t ∈ Set.Ioo t₀ (t₀ + δ) := by
    refine ⟨by linarith, ?_⟩
    have hε_le : ε ≤ δ / 2 := min_le_left _ _
    linarith
  have ht_r₁ : dist t t₀ < r₁ := by
    rw [Real.dist_eq]
    have hε_le : ε ≤ r₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hsub : t - t₀ = ε := by ring
    rw [hsub, abs_of_pos hε]
    linarith
  have h_lower : L - 1 < iteratedDeriv m ψ t := by
    have habs : |iteratedDeriv m ψ t - L| < 1 := by
      simpa [Real.dist_eq, L] using hr₁ ht_r₁
    linarith [(abs_sub_lt_iff.mp habs).2]
  have h_eq_deriv : iteratedDeriv m ψ t = A * Real.log ε + B := by
    rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo ht_Ioo]
    have hcongr : Set.EqOn ψ (fun y ↦ (y - t₀) ^ (2 * k) * Real.log (y - t₀))
        (Set.Ioo t₀ (t₀ + δ)) := by
      intro y hy
      have hψy : ψ y = tpsKernel k |y - t₀| := (heq hy).symm
      rw [hψy, tpsKernel_def, abs_of_pos (sub_pos.mpr hy.1)]
    rw [iteratedDerivWithin_congr hcongr ht_Ioo,
      iteratedDerivWithin_tps_Ioo t₀ δ k m le_rfl t ht_Ioo]
    have hsub : t - t₀ = ε := by ring
    have hm_sub : 2 * k - m = 0 := Nat.sub_self (2 * k)
    rw [hsub, hm_sub, pow_zero, mul_one]
  have h_upper : A * Real.log ε + B < L - 1 := by
    have hε_lt : ε < Real.exp ((L - 1 - B) / A) := by
      have hε_le : ε ≤ Real.exp ((L - 1 - B) / A) / 2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith [Real.exp_pos ((L - 1 - B) / A)]
    have hlog_lt : Real.log ε < (L - 1 - B) / A := (Real.log_lt_iff_lt_exp hε).mpr hε_lt
    have hmul_lt : A * Real.log ε < L - 1 - B := by
      rw [mul_comm]
      exact (lt_div_iff₀ hA).mp hlog_lt
    linarith
  linarith

private def rpCoeff (ν : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => rpCoeff ν m * (ν - (m : ℝ))

private lemma rpCoeff_ne_zero {ν : ℝ} (hν_not_int : ∀ m : ℤ, ν ≠ m) :
    ∀ m : ℕ, rpCoeff ν m ≠ 0
  | 0 => one_ne_zero
  | m + 1 => mul_ne_zero (rpCoeff_ne_zero hν_not_int m) (sub_ne_zero.mpr (hν_not_int m))

private lemma one_le_rpCoeff_nat (N : ℕ) : ∀ m ≤ N, (1 : ℝ) ≤ rpCoeff (N : ℝ) m
  | 0, _ => le_rfl
  | m + 1, hm => by
    have hm_lt : m < N := Nat.lt_of_succ_le hm
    have h1 : (1 : ℝ) ≤ (N : ℝ) - (m : ℝ) := by
      have hm_cast : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hm
      linarith
    have h2 : (1 : ℝ) ≤ rpCoeff (N : ℝ) m := one_le_rpCoeff_nat N m hm_lt.le
    simpa [rpCoeff] using one_le_mul_of_one_le_of_one_le h2 h1

private lemma iteratedDerivWithin_rpow_Ioo (ν t₀ δ : ℝ) :
    ∀ m : ℕ, ∀ t ∈ Set.Ioo t₀ (t₀ + δ),
      iteratedDerivWithin m (fun y ↦ (y - t₀) ^ ν) (Set.Ioo t₀ (t₀ + δ)) t =
        rpCoeff ν m * (t - t₀) ^ (ν - (m : ℝ))
  | 0, t, _ => by
    simp [rpCoeff]
  | m + 1, t, ht => by
    have ih := iteratedDerivWithin_rpow_Ioo ν t₀ δ m
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih t ht)]
    have hu_pos : 0 < t - t₀ := sub_pos.mpr ht.1
    have hsub : HasDerivAt (fun y : ℝ ↦ y - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    have hrpow := hsub.rpow_const (p := ν - (m : ℝ)) (Or.inl hu_pos.ne')
    have hmul := hrpow.const_mul (rpCoeff ν m)
    have hderiv :
        derivWithin (fun x ↦ rpCoeff ν m * (x - t₀) ^ (ν - (m : ℝ))) (Set.Ioo t₀ (t₀ + δ)) t =
          rpCoeff ν m * (1 * (ν - (m : ℝ)) * (t - t₀) ^ (ν - (m : ℝ) - 1)) :=
      hmul.hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht)
    rw [hderiv]
    simp only [rpCoeff, Nat.cast_add, Nat.cast_one]
    have hexp : ν - ((m : ℝ) + 1) = ν - (m : ℝ) - 1 := by ring
    rw [hexp]
    ring

private lemma iteratedDerivWithin_pow_Ioo (N : ℕ) (a b : ℝ) :
    ∀ m ≤ N, ∀ t ∈ Set.Ioo a b,
      iteratedDerivWithin m (fun y : ℝ ↦ y ^ N) (Set.Ioo a b) t =
        rpCoeff (N : ℝ) m * t ^ (N - m)
  | 0, _, t, _ => by
    simp [rpCoeff]
  | m + 1, hm, t, ht => by
    have hm_le : m ≤ N := Nat.le_of_succ_le hm
    have ih := iteratedDerivWithin_pow_Ioo N a b m hm_le
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih t ht)]
    have hpow := (hasDerivAt_id t).pow (N - m)
    have hmul := hpow.const_mul (rpCoeff (N : ℝ) m)
    have hderiv :
        derivWithin (fun x ↦ rpCoeff (N : ℝ) m * x ^ (N - m)) (Set.Ioo a b) t =
          rpCoeff (N : ℝ) m * (((N - m : ℕ) : ℝ) * t ^ (N - m - 1) * 1) :=
      hmul.hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht)
    rw [hderiv]
    have hcast : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hm_le
    have hr_sub : N - m - 1 = N - (m + 1) := by omega
    rw [hcast, hr_sub]
    simp only [rpCoeff]
    ring

private lemma not_exists_analyticAt_eqOn_Ioo_rpow {ν : ℝ}
    (hν_not_int : ∀ m : ℤ, ν ≠ m) (t₀ δ : ℝ) (hδ : 0 < δ) :
    ¬ ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ t₀ ∧
      Set.EqOn (fun t ↦ radialPowerKernel ν |t - t₀|) ψ (Set.Ioo t₀ (t₀ + δ)) := by
  rintro ⟨ψ, hψ, heq⟩
  set N : ℕ := Nat.floor ν + 1
  have hν_lt : ν < (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one ν
    simpa [N] using hlt
  set α : ℝ := (N : ℝ) - ν
  have hα : 0 < α := sub_pos.mpr hν_lt
  set P : ℝ := rpCoeff ν N
  have hP_pos : 0 < |P| := abs_pos.mpr (rpCoeff_ne_zero hν_not_int N)
  have hcont : ContinuousAt (iteratedDeriv N ψ) t₀ :=
    continuousAt_iteratedDeriv_of_analyticAt hψ N
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  set L : ℝ := iteratedDeriv N ψ t₀
  have hL_nonneg : 0 ≤ |L| := abs_nonneg L
  set M : ℝ := (|L| + 1) / |P|
  have : 0 < M := by positivity
  set ε : ℝ := min (δ / 2) (min (r₁ / 2) ((1 / (2 * M)) ^ (1 / α)))
  have hε : 0 < ε := by positivity
  set t : ℝ := t₀ + ε
  have ht_Ioo : t ∈ Set.Ioo t₀ (t₀ + δ) := by
    refine ⟨by linarith, ?_⟩
    have hε_le : ε ≤ δ / 2 := min_le_left _ _
    linarith
  have ht_r₁ : dist t t₀ < r₁ := by
    rw [Real.dist_eq]
    have hε_le : ε ≤ r₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hsub : t - t₀ = ε := by ring
    rw [hsub, abs_of_pos hε]
    linarith
  have h_upper : |iteratedDeriv N ψ t| < |L| + 1 := by
    have habs : |iteratedDeriv N ψ t - L| < 1 := by
      simpa [Real.dist_eq, L] using hr₁ ht_r₁
    calc
      |iteratedDeriv N ψ t| = |(iteratedDeriv N ψ t - L) + L| := by ring_nf
      _ ≤ |iteratedDeriv N ψ t - L| + |L| := abs_add_le _ _
      _ < 1 + |L| := by linarith
      _ = |L| + 1 := add_comm 1 |L|
  have h_eq_deriv : iteratedDeriv N ψ t = P * ε ^ (-α) := by
    rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo ht_Ioo]
    have hcongr : Set.EqOn ψ (fun y ↦ (y - t₀) ^ ν) (Set.Ioo t₀ (t₀ + δ)) := by
      intro y hy
      have hψy : ψ y = radialPowerKernel ν |y - t₀| := (heq hy).symm
      rw [hψy, radialPowerKernel_def, abs_of_pos (sub_pos.mpr hy.1)]
    rw [iteratedDerivWithin_congr hcongr ht_Ioo,
      iteratedDerivWithin_rpow_Ioo ν t₀ δ N t ht_Ioo]
    have hsub : t - t₀ = ε := by ring
    have hexp : ν - (N : ℝ) = -α := by simp [α]
    rw [hsub, hexp]
  have hε_rpow_le : ε ^ α ≤ 1 / (2 * M) := by
    have hε_le : ε ≤ (1 / (2 * M)) ^ (1 / α) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc
      ε ^ α ≤ ((1 / (2 * M)) ^ (1 / α)) ^ α := Real.rpow_le_rpow hε.le hε_le hα.le
      _ = (1 / (2 * M)) ^ ((1 / α) * α) := by rw [← Real.rpow_mul (by positivity)]
      _ = (1 / (2 * M)) ^ (1 : ℝ) := by rw [one_div_mul_cancel hα.ne']
      _ = 1 / (2 * M) := Real.rpow_one _
  have h_inv_ge : 2 * M ≤ ε ^ (-α) := by
    rw [Real.rpow_neg hε.le, ← one_div]
    have hεα_pos : 0 < ε ^ α := Real.rpow_pos_of_pos hε α
    have hdiv := one_div_le_one_div_of_le hεα_pos hε_rpow_le
    simpa [one_div_one_div] using hdiv
  have h_lower : 2 * (|L| + 1) ≤ |iteratedDeriv N ψ t| := by
    rw [h_eq_deriv, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε (-α))]
    calc
      2 * (|L| + 1) = |P| * (2 * M) := by
        simp [M]
        field_simp [hP_pos.ne']
      _ ≤ |P| * ε ^ (-α) := mul_le_mul_of_nonneg_left h_inv_ge hP_pos.le
  linarith

/-! ### Center Singularity -/

/-- For `k ≥ 1` and `d ≥ 1`, the thin-plate spline translate $x \mapsto \phi_k(\|x - c\|_2)$ is
not real analytic at its center `c`. -/
theorem not_analyticAt_tpsKernel_norm_sub {k : ℕ} (hk : 1 ≤ k) {d : ℕ} (hd : 1 ≤ d)
    (c : EuclideanSpace ℝ (Fin d)) : ¬ AnalyticAt ℝ (fun x ↦ tpsKernel k ‖x - c‖) c := by
  intro hc
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he_norm : ‖e‖ = 1 := by
    simp [e, PiLp.norm_single]
  have hγ : AnalyticAt ℝ (fun t : ℝ ↦ c + t • e) 0 :=
    analyticAt_const.add (((ContinuousLinearMap.id ℝ ℝ).smulRight e).analyticAt 0)
  have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ tpsKernel k ‖(c + t • e) - c‖) 0 :=
    hc.comp_of_eq hγ (by simp)
  let ψ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else tpsKernel k |t|
  have hψ : AnalyticAt ℝ ψ 0 := by
    refine hcomp.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [ψ]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
    split_ifs with ht
    · rw [ht, abs_zero, tpsKernel_zero hk]
    · rfl
  refine not_exists_analyticAt_eqOn_Ioo_tps k 0 1 zero_lt_one ⟨ψ, hψ, fun t ht ↦ ?_⟩
  dsimp only [ψ]
  rw [sub_zero, ite_eq_right ht.1.ne']

/-- For `ν > 0` not an even natural number and `d ≥ 1`, the radial power translate
$x \mapsto \psi_\nu(\|x - c\|_2)$ is not real analytic at its center `c`. -/
theorem not_analyticAt_radialPowerKernel_norm_sub {ν : ℝ} (hν_pos : 0 < ν)
    (hν_not_even : ¬ ∃ m : ℕ, ν = 2 * (m : ℝ)) {d : ℕ} (hd : 1 ≤ d)
    (c : EuclideanSpace ℝ (Fin d)) :
    ¬ AnalyticAt ℝ (fun x ↦ radialPowerKernel ν ‖x - c‖) c := by
  intro hc
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he_norm : ‖e‖ = 1 := by
    simp [e, PiLp.norm_single]
  have hγ : AnalyticAt ℝ (fun t : ℝ ↦ c + t • e) 0 :=
    analyticAt_const.add (((ContinuousLinearMap.id ℝ ℝ).smulRight e).analyticAt 0)
  have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ radialPowerKernel ν ‖(c + t • e) - c‖) 0 :=
    hc.comp_of_eq hγ (by simp)
  have hψ : AnalyticAt ℝ (fun t : ℝ ↦ radialPowerKernel ν |t|) 0 := by
    refine hcomp.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
  by_cases hint : ∃ m : ℤ, ν = m
  · obtain ⟨m, rfl⟩ := hint
    have hm_pos : 0 < m := Int.cast_pos.mp hν_pos
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n := ⟨m.toNat, (Int.toNat_of_nonneg hm_pos.le).symm⟩
    rcases Nat.even_or_odd n with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · refine hν_not_even ⟨p, ?_⟩
      push_cast
      ring
    · set N : ℕ := 2 * p + 1
      have hcont : ContinuousAt (iteratedDeriv N (fun t : ℝ ↦ radialPowerKernel (N : ℝ) |t|)) 0 :=
        continuousAt_iteratedDeriv_of_analyticAt hψ N
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
      have h_right :
          iteratedDeriv N (fun t : ℝ ↦ radialPowerKernel (N : ℝ) |t|) (r / 2) =
            rpCoeff (N : ℝ) N := by
        have ht_mem : r / 2 ∈ Set.Ioo 0 r := ⟨by linarith, by linarith⟩
        rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo ht_mem]
        have hcongr : Set.EqOn (fun t : ℝ ↦ radialPowerKernel (N : ℝ) |t|)
            (fun t : ℝ ↦ t ^ N) (Set.Ioo 0 r) := by
          intro y hy
          dsimp only
          rw [radialPowerKernel_def, abs_of_pos hy.1, Real.rpow_natCast]
        rw [iteratedDerivWithin_congr hcongr ht_mem,
          iteratedDerivWithin_pow_Ioo N 0 r N le_rfl (r / 2) ht_mem, Nat.sub_self, pow_zero,
          mul_one]
      have h_left :
          iteratedDeriv N (fun t : ℝ ↦ radialPowerKernel (N : ℝ) |t|) (-(r / 2)) =
            -rpCoeff (N : ℝ) N := by
        have ht_mem : -(r / 2) ∈ Set.Ioo (-r) 0 := ⟨by linarith, by linarith⟩
        rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo ht_mem]
        have hcongr : Set.EqOn (fun t : ℝ ↦ radialPowerKernel (N : ℝ) |t|)
            (fun t : ℝ ↦ (-1 : ℝ) * (t ^ N)) (Set.Ioo (-r) 0) := by
          intro y hy
          dsimp only
          rw [radialPowerKernel_def, abs_of_neg hy.2, Real.rpow_natCast,
            (Odd.neg_pow ⟨p, rfl⟩ y : (-y) ^ N = -(y ^ N))]
          ring
        rw [iteratedDerivWithin_congr hcongr ht_mem]
        change iteratedDerivWithin N ((-1 : ℝ) • fun t : ℝ ↦ t ^ N) (Set.Ioo (-r) 0) (-(r / 2)) =
          -rpCoeff (N : ℝ) N
        rw [iteratedDerivWithin_const_smul_field,
          iteratedDerivWithin_pow_Ioo N (-r) 0 N le_rfl (-(r / 2)) ht_mem, Nat.sub_self, pow_zero,
          mul_one, smul_eq_mul, neg_one_mul]
      have hd_right : dist (r / 2) 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith
      have hd_left : dist (-(r / 2)) 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
        linarith
      have habs_r : |rpCoeff (N : ℝ) N -
          iteratedDeriv N (fun t : ℝ ↦ radialPowerKernel (N : ℝ) |t|) 0| < 1 / 2 := by
        simpa [Real.dist_eq, h_right] using hr hd_right
      have habs_l : |-rpCoeff (N : ℝ) N -
          iteratedDeriv N (fun t : ℝ ↦ radialPowerKernel (N : ℝ) |t|) 0| < 1 / 2 := by
        simpa [Real.dist_eq, h_left] using hr hd_left
      have h1 : (1 : ℝ) ≤ rpCoeff (N : ℝ) N := one_le_rpCoeff_nat N N le_rfl
      linarith [(abs_lt.mp habs_r).2, (abs_lt.mp habs_l).1]
  · push Not at hint
    exact not_exists_analyticAt_eqOn_Ioo_rpow hint 0 1 zero_lt_one
      ⟨fun t ↦ radialPowerKernel ν |t|, hψ, fun t _ ↦ by simp⟩

/-! ### Linear Independence on Open Subsets -/

/-- Translates of the thin-plate spline kernel `tpsKernel k` (`k ≥ 1`) at pairwise distinct
centers in an open subset `U ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) are linearly independent on `U`.
-/
theorem linearIndependent_tpsKernel_on_open {k : ℕ} (hk : 1 ≤ k) {d : ℕ} (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx_mem : ∀ i, x i ∈ U)
    (hx_inj : Function.Injective x) {a : Fin n → ℝ}
    (ha : ∀ y ∈ U, ∑ i, a i * tpsKernel k ‖y - x i‖ = 0) : ∀ i, a i = 0 := by
  intro i
  by_contra hai
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ ∑ j ∈ Finset.univ.erase i, (-(a j / a i)) * tpsKernel k ‖y - x j‖
  have hg_an : AnalyticAt ℝ g (x i) := by
    refine Finset.analyticAt_fun_sum (Finset.univ.erase i) fun j hj ↦ ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    exact analyticAt_const.mul (analyticAt_tpsKernel_norm_sub k (hx_inj.ne hji.symm))
  have h_eq : (fun y ↦ tpsKernel k ‖y - x i‖) =ᶠ[𝓝 (x i)] g := by
    filter_upwards [hU.mem_nhds (hx_mem i)] with y hy
    have hsum : a i * tpsKernel k ‖y - x i‖ +
        ∑ j ∈ Finset.univ.erase i, a j * tpsKernel k ‖y - x j‖ = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun j ↦ a j * tpsKernel k ‖y - x j‖)
        (Finset.mem_univ i)]
      exact ha y hy
    have hdiv : tpsKernel k ‖y - x i‖ =
        -(∑ j ∈ Finset.univ.erase i, a j * tpsKernel k ‖y - x j‖) / a i := by
      field_simp [hai]
      linarith
    rw [hdiv]
    simp only [g, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact not_analyticAt_tpsKernel_norm_sub hk hd (x i) (hg_an.congr h_eq.symm)

/-- Translates of the radial power kernel `radialPowerKernel ν` (`0 < ν ∉ 2ℕ`) at pairwise distinct
centers in an open subset `U ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) are linearly independent on `U`.
-/
theorem linearIndependent_radialPowerKernel_on_open {ν : ℝ} (hν_pos : 0 < ν)
    (hν_not_even : ¬ ∃ m : ℕ, ν = 2 * (m : ℝ)) {d : ℕ} (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx_mem : ∀ i, x i ∈ U)
    (hx_inj : Function.Injective x) {a : Fin n → ℝ}
    (ha : ∀ y ∈ U, ∑ i, a i * radialPowerKernel ν ‖y - x i‖ = 0) : ∀ i, a i = 0 := by
  intro i
  by_contra hai
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ ∑ j ∈ Finset.univ.erase i, (-(a j / a i)) * radialPowerKernel ν ‖y - x j‖
  have hg_an : AnalyticAt ℝ g (x i) := by
    refine Finset.analyticAt_fun_sum (Finset.univ.erase i) fun j hj ↦ ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    exact analyticAt_const.mul (analyticAt_radialPowerKernel_norm_sub ν (hx_inj.ne hji.symm))
  have h_eq : (fun y ↦ radialPowerKernel ν ‖y - x i‖) =ᶠ[𝓝 (x i)] g := by
    filter_upwards [hU.mem_nhds (hx_mem i)] with y hy
    have hsum : a i * radialPowerKernel ν ‖y - x i‖ +
        ∑ j ∈ Finset.univ.erase i, a j * radialPowerKernel ν ‖y - x j‖ = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun j ↦ a j * radialPowerKernel ν ‖y - x j‖)
        (Finset.mem_univ i)]
      exact ha y hy
    have hdiv : radialPowerKernel ν ‖y - x i‖ =
        -(∑ j ∈ Finset.univ.erase i, a j * radialPowerKernel ν ‖y - x j‖) / a i := by
      field_simp [hai]
      linarith
    rw [hdiv]
    simp only [g, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact not_analyticAt_radialPowerKernel_norm_sub hν_pos hν_not_even hd (x i)
    (hg_an.congr h_eq.symm)

/-! ### Non-Existence of Local Analytic Quadratic Relations -/

/-- If `α` and `β` are real analytic at `t₀`, `g` is continuous on `(t₀, t₀ + δ)`, and
`g(t)^2 = α(t) g(t) + β(t)` in a neighborhood of `t₀`, then `g` agrees on `(t₀, t₀ + δ')` for some
`0 < δ' ≤ δ` with a function `ψ` real analytic at `t₀`. -/
theorem exists_analyticAt_eqOn_Ioo_of_sq_eq_quadratic {t₀ δ : ℝ} (hδ : 0 < δ)
    {g α β : ℝ → ℝ} (hα : AnalyticAt ℝ α t₀) (hβ : AnalyticAt ℝ β t₀)
    (hg : ContinuousOn g (Set.Ioo t₀ (t₀ + δ)))
    (heq : ∀ᶠ t in 𝓝 t₀, g t ^ 2 = α t * g t + β t) :
    ∃ δ' > 0, δ' ≤ δ ∧ ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ t₀ ∧ Set.EqOn g ψ (Set.Ioo t₀ (t₀ + δ')) := by
  let Δ : ℝ → ℝ := fun t ↦ α t ^ 2 + 4 * β t
  have hΔ_an : AnalyticAt ℝ Δ t₀ := (hα.pow 2).add (analyticAt_const.mul hβ)
  have hsq : ∀ᶠ t in 𝓝 t₀, (2 * g t - α t) ^ 2 = Δ t := by
    filter_upwards [heq] with t ht
    have hcalc : (2 * g t - α t) ^ 2 = 4 * (g t ^ 2) - 4 * α t * g t + α t ^ 2 := by ring
    rw [hcalc, ht]
    simp only [Δ]
    ring
  have hΔ_nonneg : ∀ᶠ t in 𝓝 t₀, 0 ≤ Δ t := by
    filter_upwards [hsq] with t ht
    rw [← ht]
    exact sq_nonneg _
  by_cases htop : analyticOrderAt Δ t₀ = ⊤
  · have hΔ_zero : ∀ᶠ t in 𝓝 t₀, Δ t = 0 := analyticOrderAt_eq_top.mp htop
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hsq.and hΔ_zero)
    refine ⟨min δ r, lt_min hδ hr_pos, min_le_left _ _, fun t ↦ (1 / 2 : ℝ) * α t,
      analyticAt_const.mul hα, fun t ht ↦ ?_⟩
    have hdist : dist t t₀ < r := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      have hlt : t - t₀ < min δ r := by linarith [ht.2]
      exact hlt.trans_le (min_le_right _ _)
    obtain ⟨hsq_t, hzero_t⟩ := hr hdist
    have hlin : 2 * g t - α t = 0 := sq_eq_zero_iff.mp (hsq_t.trans hzero_t)
    linarith
  · obtain ⟨h, hh_an, hh0, hΔ_eq⟩ := hΔ_an.analyticOrderAt_ne_top.mp htop
    set m : ℕ := analyticOrderNatAt Δ t₀
    have hh_pos : 0 < h t₀ := by
      by_contra hle
      push Not at hle
      have hh_neg : h t₀ < 0 := lt_of_le_of_ne hle hh0
      have h_ev : ∀ᶠ t in 𝓝 t₀, Δ t = (t - t₀) ^ m * h t ∧ 0 ≤ Δ t ∧ h t < 0 :=
        hΔ_eq.and (hΔ_nonneg.and (hh_an.continuousAt.eventually_lt continuousAt_const hh_neg))
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp h_ev
      have hdist : dist (t₀ + r / 2) t₀ < r := by
        rw [Real.dist_eq]
        have hsub : (t₀ + r / 2) - t₀ = r / 2 := by ring
        rw [hsub, abs_of_pos (by linarith)]
        linarith
      obtain ⟨h1, h2, h3⟩ := hr hdist
      have hsub_pos : 0 < (t₀ + r / 2) - t₀ := by linarith
      have hprod_neg : ((t₀ + r / 2) - t₀) ^ m * h (t₀ + r / 2) < 0 :=
        mul_neg_of_pos_of_neg (pow_pos hsub_pos m) h3
      linarith
    have hm_even : Even m := by
      by_contra hnot
      have hm_odd : Odd m := Nat.not_even_iff_odd.mp hnot
      have h_lt : ∀ᶠ t in 𝓝 t₀, 0 < h t :=
        (continuousAt_const (y := (0 : ℝ))).eventually_lt hh_an.continuousAt hh_pos
      have h_ev : ∀ᶠ t in 𝓝 t₀, Δ t = (t - t₀) ^ m * h t ∧ 0 ≤ Δ t ∧ 0 < h t :=
        hΔ_eq.and (hΔ_nonneg.and h_lt)
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp h_ev
      have hdist : dist (t₀ - r / 2) t₀ < r := by
        rw [Real.dist_eq]
        have hsub : (t₀ - r / 2) - t₀ = -(r / 2) := by ring
        rw [hsub, abs_neg, abs_of_pos (by linarith)]
        linarith
      obtain ⟨h1, h2, h3⟩ := hr hdist
      have hpow_neg : ((t₀ - r / 2) - t₀) ^ m < 0 := by
        have hsub : (t₀ - r / 2) - t₀ = -(r / 2) := by ring
        rw [hsub, hm_odd.neg_pow]
        linarith [pow_pos (by linarith : 0 < r / 2) m]
      have hprod_neg : ((t₀ - r / 2) - t₀) ^ m * h (t₀ - r / 2) < 0 :=
        mul_neg_of_neg_of_pos hpow_neg h3
      linarith
    obtain ⟨p, hp⟩ := hm_even
    have hm_eq : m = 2 * p := by omega
    let q : ℝ → ℝ := fun t ↦ Real.exp ((1 / 2 : ℝ) * Real.log (h t))
    let w : ℝ → ℝ := fun t ↦ (t - t₀) ^ p * q t
    have hq_an : AnalyticAt ℝ q t₀ :=
      (analyticAt_const.mul ((analyticAt_log hh_pos).comp hh_an)).rexp'
    have hw_an : AnalyticAt ℝ w t₀ := ((analyticAt_id.sub analyticAt_const).pow p).mul hq_an
    have h_lt : ∀ᶠ t in 𝓝 t₀, 0 < h t :=
      (continuousAt_const (y := (0 : ℝ))).eventually_lt hh_an.continuousAt hh_pos
    have h_ev : ∀ᶠ t in 𝓝 t₀,
        (2 * g t - α t) ^ 2 = Δ t ∧ Δ t = (t - t₀) ^ m * h t ∧ 0 < h t ∧
          ContinuousAt α t ∧ ContinuousAt q t :=
      hsq.and (hΔ_eq.and (h_lt.and
        ((hα.eventually_analyticAt.mono fun _ ht ↦ ht.continuousAt).and
          (hq_an.eventually_analyticAt.mono fun _ ht ↦ ht.continuousAt))))
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp h_ev
    set δ' : ℝ := min δ r
    have hδ' : 0 < δ' := lt_min hδ hr_pos
    have hδ'_le : δ' ≤ δ := min_le_left _ _
    have hw_pos : ∀ t ∈ Set.Ioo t₀ (t₀ + δ'), 0 < w t := by
      intro t ht
      exact mul_pos (pow_pos (sub_pos.mpr ht.1) p) (Real.exp_pos _)
    have hw_sq : ∀ t ∈ Set.Ioo t₀ (t₀ + δ'), (2 * g t - α t) ^ 2 = w t ^ 2 := by
      intro t ht
      have hdist : dist t t₀ < r := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
        have hlt : t - t₀ < δ' := by linarith [ht.2]
        exact hlt.trans_le (min_le_right _ _)
      obtain ⟨hsq_t, hΔ_t, hh_t, _⟩ := hr hdist
      have hq_sq : q t ^ 2 = h t := by
        simp only [q]
        rw [← exp_natCast_mul]
        have hexp : (2 : ℕ) * ((1 / 2 : ℝ) * Real.log (h t)) = Real.log (h t) := by ring
        rw [hexp, Real.exp_log hh_t]
      rw [hsq_t, hΔ_t, hm_eq]
      calc
        (t - t₀) ^ (2 * p) * h t = ((t - t₀) ^ p) ^ 2 * q t ^ 2 := by
          rw [mul_comm 2 p, ← pow_mul, hq_sq]
        _ = ((t - t₀) ^ p * q t) ^ 2 := by ring
        _ = w t ^ 2 := rfl
    let s : ℝ → ℝ := fun t ↦ (2 * g t - α t) / w t
    have hs_val : ∀ t ∈ Set.Ioo t₀ (t₀ + δ'), s t = 1 ∨ s t = -1 := by
      intro t ht
      have hw_ne : w t ≠ 0 := (hw_pos t ht).ne'
      have hsq1 : s t ^ 2 = 1 := by
        simp only [s, div_pow, hw_sq t ht, div_self (pow_ne_zero 2 hw_ne)]
      exact sq_eq_one_iff.mp hsq1
    have hs_cont : ContinuousOn s (Set.Ioo t₀ (t₀ + δ')) := by
      have hg' : ContinuousOn g (Set.Ioo t₀ (t₀ + δ')) :=
        hg.mono (Set.Ioo_subset_Ioo_right (by linarith))
      have hα_cont : ContinuousOn α (Set.Ioo t₀ (t₀ + δ')) := by
        refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
        have hdist : dist t t₀ < r := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
          have hlt : t - t₀ < δ' := by linarith [ht.2]
          exact hlt.trans_le (min_le_right _ _)
        exact (hr hdist).2.2.2.1
      have hw_cont : ContinuousOn w (Set.Ioo t₀ (t₀ + δ')) := by
        refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
        have hdist : dist t t₀ < r := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
          have hlt : t - t₀ < δ' := by linarith [ht.2]
          exact hlt.trans_le (min_le_right _ _)
        exact ((continuousAt_id.sub continuousAt_const).pow p).mul (hr hdist).2.2.2.2
      exact ((continuousOn_const.mul hg').sub hα_cont).div hw_cont fun t ht ↦ (hw_pos t ht).ne'
    by_cases h_all_one : ∀ t ∈ Set.Ioo t₀ (t₀ + δ'), s t = 1
    · refine ⟨δ', hδ', hδ'_le, fun t ↦ (1 / 2 : ℝ) * (α t + w t),
        analyticAt_const.mul (hα.add hw_an), fun t ht ↦ ?_⟩
      have hs1 : (2 * g t - α t) / w t = 1 := h_all_one t ht
      have hw_ne : w t ≠ 0 := (hw_pos t ht).ne'
      have hlin : 2 * g t - α t = w t := (div_eq_one_iff_eq hw_ne).mp hs1
      linarith
    · push Not at h_all_one
      obtain ⟨t₁, ht₁, hst₁⟩ := h_all_one
      have hst₁_neg : s t₁ = -1 := (hs_val t₁ ht₁).resolve_left hst₁
      have h_all_neg : ∀ t ∈ Set.Ioo t₀ (t₀ + δ'), s t = -1 := by
        by_contra hnot
        push Not at hnot
        obtain ⟨t₂, ht₂, hst₂⟩ := hnot
        have hst₂_pos : s t₂ = 1 := (hs_val t₂ ht₂).resolve_right hst₂
        have hivt : (0 : ℝ) ∈ s '' Set.uIcc t₁ t₂ := by
          refine intermediate_value_uIcc
            (hs_cont.mono (Set.ordConnected_Ioo.uIcc_subset ht₁ ht₂)) ?_
          rw [hst₁_neg, hst₂_pos]
          simp
        obtain ⟨t₃, ht₃_uIcc, hst₃⟩ := hivt
        have ht₃ : t₃ ∈ Set.Ioo t₀ (t₀ + δ') := Set.ordConnected_Ioo.uIcc_subset ht₁ ht₂ ht₃_uIcc
        rcases hs_val t₃ ht₃ with h1 | h1 <;> linarith
      refine ⟨δ', hδ', hδ'_le, fun t ↦ (1 / 2 : ℝ) * (α t - w t),
        analyticAt_const.mul (hα.sub hw_an), fun t ht ↦ ?_⟩
      have hs_neg : (2 * g t - α t) / w t = -1 := h_all_neg t ht
      have hw_ne : w t ≠ 0 := (hw_pos t ht).ne'
      have hlin : 2 * g t - α t = -w t := (div_eq_iff hw_ne).mp hs_neg |>.trans (by ring)
      linarith

/-- For `k ≥ 1` and `t₀ : ℝ`, `t ↦ tpsKernel k |t - t₀|` does not satisfy any quadratic equation
with coefficients real analytic at `t₀`. -/
theorem not_eventuallyEq_tpsKernel_quadratic {k : ℕ} (hk : 1 ≤ k) (t₀ : ℝ) :
    ¬ ∃ α β : ℝ → ℝ, AnalyticAt ℝ α t₀ ∧ AnalyticAt ℝ β t₀ ∧
      ∀ᶠ t in 𝓝 t₀, tpsKernel k |t - t₀| ^ 2 = α t * tpsKernel k |t - t₀| + β t := by
  rintro ⟨α, β, hα, hβ, heq⟩
  have hg_cont : ContinuousOn (fun t : ℝ ↦ tpsKernel k |t - t₀|) (Set.Ioo t₀ (t₀ + 1)) :=
    ((continuous_tpsKernel hk).comp (continuous_abs.comp (continuous_sub_right t₀))).continuousOn
  obtain ⟨δ', hδ', _, ψ, hψ, hEqOn⟩ :=
    exists_analyticAt_eqOn_Ioo_of_sq_eq_quadratic zero_lt_one hα hβ hg_cont heq
  exact not_exists_analyticAt_eqOn_Ioo_tps k t₀ δ' hδ' ⟨ψ, hψ, hEqOn⟩

/-- For `ν > 0` with `ν ∉ ℤ` and `t₀ : ℝ`, `t ↦ radialPowerKernel ν |t - t₀|` does not satisfy
any quadratic equation with coefficients real analytic at `t₀`. -/
theorem not_eventuallyEq_radialPowerKernel_quadratic {ν : ℝ} (hν_pos : 0 < ν)
    (hν_not_int : ∀ m : ℤ, ν ≠ m) (t₀ : ℝ) :
    ¬ ∃ α β : ℝ → ℝ, AnalyticAt ℝ α t₀ ∧ AnalyticAt ℝ β t₀ ∧
      ∀ᶠ t in 𝓝 t₀,
        radialPowerKernel ν |t - t₀| ^ 2 = α t * radialPowerKernel ν |t - t₀| + β t := by
  rintro ⟨α, β, hα, hβ, heq⟩
  have hg_cont :
      ContinuousOn (fun t : ℝ ↦ radialPowerKernel ν |t - t₀|) (Set.Ioo t₀ (t₀ + 1)) :=
    ((continuous_radialPowerKernel_abs hν_pos).comp (continuous_sub_right t₀)).continuousOn
  obtain ⟨δ', hδ', _, ψ, hψ, hEqOn⟩ :=
    exists_analyticAt_eqOn_Ioo_of_sq_eq_quadratic zero_lt_one hα hβ hg_cont heq
  exact not_exists_analyticAt_eqOn_Ioo_rpow hν_not_int t₀ δ' hδ' ⟨ψ, hψ, hEqOn⟩

end PaperLib.RadialBasis
