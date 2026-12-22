module

public import PaperLib.Analysis.PDE.SemilinearParabolicODE.SpectralBasis

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Analytic Dirichlet Heat Semigroup and Duhamel Operator on `H₀¹(0, l)`

Diagonal spectral construction of the analytic Dirichlet heat semigroup `dirichletHeatOp` and its
time-derivative operator `dirichletHeatDerivOp` on `SemilinearParabolicODE.DirichletH10Space l`
($l > 0$) via the Dirichlet sine Hilbert basis `dirichletH10Basis`, together with contraction and
smoothing estimates, strong continuity, and continuity, restart, `1/2`-Hölder regularity, and
left-endpoint Cauchy convergence of the Duhamel operator `dirichletDuhamel`. All declarations in
this file are proved under standard Lean axioms.

## Main declarations

* `PaperLib.SemilinearParabolicODE.dirichletDecayRate`,
  `PaperLib.SemilinearParabolicODE.dirichletModalMulL`:
  spectral decay rates $\mu_k = a^2 \lambda_k$ and bounded diagonal multiplier operators on
  `DirichletH10Space l`.
* `PaperLib.SemilinearParabolicODE.dirichletHeatOp`:
  contraction heat semigroup $S(t)$ with $S(0) = \mathrm{id}$, semigroup law, smoothing bounds
  $\|S(t) - S(s)\| \le (t - s)/s$ and $\le \sqrt{t - s}/\sqrt{s}$, and joint continuity.
* `PaperLib.SemilinearParabolicODE.dirichletHeatDerivOp`:
  generator--semigroup composition $A S(t)$ for $t > 0$ with $\|A S(t)\| \le 1 / t$,
  $\|A S(t) - A S(s)\| \le 2(t - s)/s^2$, and joint continuity on $[\delta, \infty) \times H_0^1$.
* `PaperLib.SemilinearParabolicODE.dirichletDuhamel`:
  mild Duhamel operator $S(t - t_0) x_0 + \int_{t_0}^t S(t - s) g(s)\,ds$, modal formula,
  continuity on $[t_0, T]$, restart identity, `1/2`-Hölder continuity on $[t_1, t_2]$, and
  left-endpoint convergence as $t \to T^-$ for bounded continuous forcing on $[t_0, T)$.

## References

* Sergey Dashkovskiy, Vitalii Slynko, *Dwell-time stability conditions for infinite dimensional
  impulsive systems*, arXiv:2106.11224 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open SemilinearParabolicODE

namespace PaperLib.SemilinearParabolicODE

open Filter MeasureTheory Metric Set Topology intervalIntegral
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Elementary Exponential Bounds -/

private lemma mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  calc x * Real.exp (-x)
      ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma sq_mul_exp_neg_le_two {x : ℝ} (hx : 0 ≤ x) : x ^ 2 * Real.exp (-x) ≤ 2 := by
  have hsum : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h
    linarith
  calc x ^ 2 * Real.exp (-x)
      ≤ (2 * Real.exp x) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma exp_neg_sub_exp_neg_le {μ s t : ℝ} (hμ : 0 ≤ μ) (hs : 0 < s) (hst : s ≤ t) :
    |Real.exp (-μ * t) - Real.exp (-μ * s)| ≤ (t - s) / s := by
  have hle : Real.exp (-μ * t) ≤ Real.exp (-μ * s) := Real.exp_le_exp.mpr (by nlinarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have hfac : Real.exp (-μ * s) - Real.exp (-μ * t) =
      Real.exp (-μ * s) * (1 - Real.exp (-(μ * (t - s)))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have h1 : 1 - Real.exp (-(μ * (t - s))) ≤ μ * (t - s) := by
    linarith [Real.add_one_le_exp (-(μ * (t - s)))]
  rw [hfac]
  calc Real.exp (-μ * s) * (1 - Real.exp (-(μ * (t - s))))
      ≤ Real.exp (-μ * s) * (μ * (t - s)) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (μ * s * Real.exp (-(μ * s))) * ((t - s) / s) := by rw [neg_mul]; field_simp [hs.ne']
    _ ≤ 1 * ((t - s) / s) :=
        mul_le_mul_of_nonneg_right (mul_exp_neg_le_one (μ * s))
          (div_nonneg (sub_nonneg.mpr hst) hs.le)
    _ = (t - s) / s := one_mul _

private lemma exp_neg_sub_exp_neg_le_sqrt {μ s t : ℝ} (hμ : 0 ≤ μ) (hs : 0 < s) (hst : s ≤ t) :
    |Real.exp (-μ * t) - Real.exp (-μ * s)| ≤ Real.sqrt (t - s) / Real.sqrt s := by
  set d := |Real.exp (-μ * t) - Real.exp (-μ * s)|
  have hd_le_one : d ≤ 1 := by
    have hle : Real.exp (-μ * t) ≤ Real.exp (-μ * s) := Real.exp_le_exp.mpr (by nlinarith)
    have h1 : Real.exp (-μ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hpos := Real.exp_pos (-μ * t)
    dsimp only [d]; rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; linarith
  have hsq : d ^ 2 ≤ (Real.sqrt (t - s) / Real.sqrt s) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (sub_nonneg.mpr hst), Real.sq_sqrt hs.le, sq]
    simpa only [one_mul] using mul_le_mul hd_le_one (exp_neg_sub_exp_neg_le hμ hs hst)
      (abs_nonneg _) zero_le_one
  exact le_of_sq_le_sq hsq (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma deriv_exp_sub_le {μ s t : ℝ} (hμ : 0 ≤ μ) (hs : 0 < s) (hst : s ≤ t) :
    |-μ * Real.exp (-μ * t) - -μ * Real.exp (-μ * s)| ≤ 2 * (t - s) / s ^ 2 := by
  have heq : -μ * Real.exp (-μ * t) - -μ * Real.exp (-μ * s) =
      μ * Real.exp (-μ * s) * (1 - Real.exp (-(μ * (t - s)))) := by
    rw [mul_sub, mul_one, mul_assoc, ← Real.exp_add]
    have harg : -μ * s + -(μ * (t - s)) = -μ * t := by ring
    rw [harg]; ring
  have hnn : 0 ≤ 1 - Real.exp (-(μ * (t - s))) := by
    linarith [Real.exp_le_one_iff.mpr (show -(μ * (t - s)) ≤ 0 by nlinarith)]
  rw [heq, abs_of_nonneg (mul_nonneg (mul_nonneg hμ (Real.exp_pos _).le) hnn)]
  have h1 : 1 - Real.exp (-(μ * (t - s))) ≤ μ * (t - s) := by
    linarith [Real.add_one_le_exp (-(μ * (t - s)))]
  calc μ * Real.exp (-μ * s) * (1 - Real.exp (-(μ * (t - s))))
      ≤ μ * Real.exp (-μ * s) * (μ * (t - s)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hμ (Real.exp_pos _).le)
    _ = ((μ * s) ^ 2 * Real.exp (-(μ * s))) * ((t - s) / s ^ 2) := by
        rw [neg_mul]; field_simp [hs.ne']
    _ ≤ 2 * ((t - s) / s ^ 2) :=
        mul_le_mul_of_nonneg_right (sq_mul_exp_neg_le_two (mul_nonneg hμ hs.le))
          (div_nonneg (sub_nonneg.mpr hst) (sq_nonneg s))
    _ = 2 * (t - s) / s ^ 2 := by ring

/-! ### 2. Decay Rates and Bounded Diagonal Spectral Multipliers -/

/-- Spectral decay rate `a ^ 2 * dirichletEigVal l k` for the `k`-th Dirichlet sine mode. -/
def dirichletDecayRate (l a : ℝ) (k : ℕ) : ℝ :=
  a ^ 2 * dirichletEigVal l k

/-- Definitional unfolding of `dirichletDecayRate`. -/
theorem dirichletDecayRate_def (l a : ℝ) (k : ℕ) :
    dirichletDecayRate l a k = a ^ 2 * dirichletEigVal l k := by
  rfl

/-- Strict positivity of `dirichletDecayRate l a k` when `0 < l` and `a ≠ 0`. -/
theorem dirichletDecayRate_pos {l a : ℝ} (hl : 0 < l) (ha : a ≠ 0) (k : ℕ) :
    0 < dirichletDecayRate l a k := by
  rw [dirichletDecayRate_def]
  exact mul_pos (sq_pos_of_ne_zero ha) (dirichletEigVal_pos hl k)

/-- Nonnegativity of `dirichletDecayRate l a k` when `0 < l`. -/
theorem dirichletDecayRate_nonneg {l : ℝ} (hl : 0 < l) (a : ℝ) (k : ℕ) :
    0 ≤ dirichletDecayRate l a k := by
  rw [dirichletDecayRate_def]
  exact mul_nonneg (sq_nonneg a) (dirichletEigVal_pos hl k).le

private lemma memℓp_mul_of_bounded {m : ℕ → ℝ} {M : ℝ} (hm : ∀ k, |m k| ≤ M)
    (c : lp (fun _ : ℕ ↦ ℝ) 2) : Memℓp (fun k ↦ m k * c k) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  have hc : Summable (fun k ↦ ‖c k‖ ^ (2 : ℝ)) := by
    simpa only [ENNReal.toReal_ofNat] using (memℓp_gen_iff hp).mp c.memℓp
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hc.mul_left (M ^ 2))
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_mul, Real.rpow_two, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hm k) 2) (sq_nonneg _)

private lemma norm_lp_mul_le {m : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hm : ∀ k, |m k| ≤ M)
    (c : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖(⟨fun k ↦ m k * c k, memℓp_mul_of_bounded hm c⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ ≤ M * ‖c‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  set mc : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun k ↦ m k * c k, memℓp_mul_of_bounded hm c⟩
  have hsq : ‖mc‖ ^ 2 ≤ (M * ‖c‖) ^ 2 := by
    have hmc : ‖mc‖ ^ 2 = ∑' k, ‖mc k‖ ^ (2 : ℝ) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum hp mc
    have hc : ‖c‖ ^ 2 = ∑' k, ‖c k‖ ^ (2 : ℝ) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum hp c
    have hsum_c : Summable (fun k ↦ ‖c k‖ ^ (2 : ℝ)) := by
      simpa only [ENNReal.toReal_ofNat] using (memℓp_gen_iff hp).mp c.memℓp
    have hsum_mc : Summable (fun k ↦ ‖mc k‖ ^ (2 : ℝ)) := by
      simpa only [ENNReal.toReal_ofNat] using (memℓp_gen_iff hp).mp mc.memℓp
    rw [hmc, mul_pow, hc, ← tsum_mul_left]
    refine hsum_mc.tsum_le_tsum (fun k ↦ ?_) (hsum_c.mul_left (M ^ 2))
    change |m k * c k| ^ (2 : ℝ) ≤ M ^ 2 * |c k| ^ (2 : ℝ)
    rw [Real.rpow_two, Real.rpow_two, abs_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hm k) 2) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hM (norm_nonneg c))

/-- Bounded diagonal multiplier operator on `DirichletH10Space l` multiplying the `k`-th
Dirichlet sine coordinate by `m k`. -/
def dirichletModalMulL {l : ℝ} (hl : 0 < l) (m : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ k, |m k| ≤ M) : DirichletH10Space l →L[ℝ] DirichletH10Space l :=
  let b := dirichletH10Basis hl
  let f : DirichletH10Space l →ₗ[ℝ] DirichletH10Space l :=
    { toFun := fun u ↦ b.repr.symm ⟨fun k ↦ m k * b.repr u k, memℓp_mul_of_bounded hm (b.repr u)⟩
      map_add' := fun u v ↦ by
        rw [← map_add]; congr 1; ext k
        change m k * (b.repr (u + v) k) =
          ((⟨fun k ↦ m k * b.repr u k, memℓp_mul_of_bounded hm (b.repr u)⟩ +
            ⟨fun k ↦ m k * b.repr v k, memℓp_mul_of_bounded hm (b.repr v)⟩ :
              lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ) k
        simp only [FunLike.coe_add, Pi.add_apply, map_add, lp.coe_mk]
        ring
      map_smul' := fun r u ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; ext k
        change m k * (b.repr (r • u) k) =
          ((r • (⟨fun k ↦ m k * b.repr u k, memℓp_mul_of_bounded hm (b.repr u)⟩ :
              lp (fun _ : ℕ ↦ ℝ) 2)) : ℕ → ℝ) k
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_smul, lp.coe_mk]
        ring }
  f.mkContinuous M fun u ↦ by
    change ‖b.repr.symm ⟨fun k ↦ m k * b.repr u k, _⟩‖ ≤ M * ‖u‖
    rw [LinearIsometryEquiv.norm_map, ← LinearIsometryEquiv.norm_map b.repr u]
    exact norm_lp_mul_le hM hm (b.repr u)

/-- Modal action of `dirichletModalMulL` on Dirichlet sine inner products. -/
@[simp]
theorem inner_dirichletModalMulL_dirichletSinMode {l : ℝ} (hl : 0 < l) (m : ℕ → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hm : ∀ k, |m k| ≤ M) (u : DirichletH10Space l) (k : ℕ) :
    ⟪dirichletModalMulL hl m hM hm u, dirichletSinMode hl k⟫_ℝ =
      m k * ⟪u, dirichletSinMode hl k⟫_ℝ := by
  have hrepr : (dirichletH10Basis hl).repr (dirichletModalMulL hl m hM hm u) k =
      m k * (dirichletH10Basis hl).repr u k := by
    rw [dirichletModalMulL]
    simp [LinearMap.mkContinuous_apply]
  rw [real_inner_comm, ← dirichletH10Basis_apply hl k, ← HilbertBasis.repr_apply_apply, hrepr,
    HilbertBasis.repr_apply_apply, dirichletH10Basis_apply hl k, real_inner_comm]

/-- Operator-norm bound `‖dirichletModalMulL hl m hM hm‖ ≤ M`. -/
theorem norm_dirichletModalMulL_le {l : ℝ} (hl : 0 < l) (m : ℕ → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hm : ∀ k, |m k| ≤ M) :
    ‖dirichletModalMulL hl m hM hm‖ ≤ M := by
  rw [dirichletModalMulL]
  exact LinearMap.mkContinuous_norm_le _ hM _

/-- Operator-norm difference bound for two bounded diagonal multipliers. -/
theorem norm_dirichletModalMulL_sub_le {l : ℝ} (hl : 0 < l) {m₁ m₂ : ℕ → ℝ} {M₁ M₂ D : ℝ}
    (hM₁ : 0 ≤ M₁) (hm₁ : ∀ k, |m₁ k| ≤ M₁) (hM₂ : 0 ≤ M₂) (hm₂ : ∀ k, |m₂ k| ≤ M₂)
    (hD : 0 ≤ D) (hdiff : ∀ k, |m₁ k - m₂ k| ≤ D) :
    ‖dirichletModalMulL hl m₁ hM₁ hm₁ - dirichletModalMulL hl m₂ hM₂ hm₂‖ ≤ D := by
  have heq : dirichletModalMulL hl m₁ hM₁ hm₁ - dirichletModalMulL hl m₂ hM₂ hm₂ =
      dirichletModalMulL hl (fun k ↦ m₁ k - m₂ k) hD hdiff := by
    refine ContinuousLinearMap.ext fun u ↦ eq_of_inner_dirichletSinMode_eq hl fun k ↦ ?_
    rw [sub_apply, inner_sub_left, inner_dirichletModalMulL_dirichletSinMode,
      inner_dirichletModalMulL_dirichletSinMode, inner_dirichletModalMulL_dirichletSinMode, sub_mul]
  rw [heq]
  exact norm_dirichletModalMulL_le hl _ hD hdiff

/-! ### 3. The Analytic Dirichlet Heat Semigroup `dirichletHeatOp` -/

private lemma abs_exp_neg_decay_le_one {l : ℝ} (hl : 0 < l) (a t : ℝ) (k : ℕ) :
    |Real.exp (-(dirichletDecayRate l a k) * max t 0)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr
    (by nlinarith [dirichletDecayRate_nonneg hl a k, le_max_right t 0])

/-- Diagonal analytic Dirichlet heat semigroup `S(t)` on `DirichletH10Space l` (`0 < l`),
acting on mode `k` by `exp (-a² λ_k max t 0)`. -/
def dirichletHeatOp {l : ℝ} (hl : 0 < l) (a t : ℝ) :
    DirichletH10Space l →L[ℝ] DirichletH10Space l :=
  dirichletModalMulL hl (fun k ↦ Real.exp (-(dirichletDecayRate l a k) * max t 0))
    zero_le_one (abs_exp_neg_decay_le_one hl a t)

/-- Modal action of `dirichletHeatOp hl a t` for `0 ≤ t`. -/
theorem inner_dirichletHeatOp_dirichletSinMode {l : ℝ} (hl : 0 < l) (a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (u : DirichletH10Space l) (k : ℕ) :
    ⟪dirichletHeatOp hl a t u, dirichletSinMode hl k⟫_ℝ =
      Real.exp (-dirichletDecayRate l a k * t) * ⟪u, dirichletSinMode hl k⟫_ℝ := by
  rw [dirichletHeatOp, inner_dirichletModalMulL_dirichletSinMode, max_eq_left ht]

/-- Identity at `t = 0`: `dirichletHeatOp hl a 0 = ContinuousLinearMap.id`. -/
@[simp]
theorem dirichletHeatOp_zero {l : ℝ} (hl : 0 < l) (a : ℝ) :
    dirichletHeatOp hl a 0 = ContinuousLinearMap.id ℝ (DirichletH10Space l) := by
  refine ContinuousLinearMap.ext fun u ↦ eq_of_inner_dirichletSinMode_eq hl fun k ↦ ?_
  rw [inner_dirichletHeatOp_dirichletSinMode hl a le_rfl]
  simp

/-- Semigroup law for `0 ≤ t` and `0 ≤ s`. -/
theorem dirichletHeatOp_add {l : ℝ} (hl : 0 < l) (a : ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (u : DirichletH10Space l) :
    dirichletHeatOp hl a (t + s) u = dirichletHeatOp hl a t (dirichletHeatOp hl a s u) := by
  refine eq_of_inner_dirichletSinMode_eq hl fun k ↦ ?_
  rw [inner_dirichletHeatOp_dirichletSinMode hl a (add_nonneg ht hs),
    inner_dirichletHeatOp_dirichletSinMode hl a ht,
    inner_dirichletHeatOp_dirichletSinMode hl a hs, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Contraction bound `‖dirichletHeatOp hl a t‖ ≤ 1`. -/
theorem norm_dirichletHeatOp_le {l : ℝ} (hl : 0 < l) (a t : ℝ) :
    ‖dirichletHeatOp hl a t‖ ≤ 1 :=
  norm_dirichletModalMulL_le hl _ zero_le_one (abs_exp_neg_decay_le_one hl a t)

/-- Pointwise contraction bound `‖dirichletHeatOp hl a t u‖ ≤ ‖u‖`. -/
theorem norm_dirichletHeatOp_apply_le {l : ℝ} (hl : 0 < l) (a t : ℝ) (u : DirichletH10Space l) :
    ‖dirichletHeatOp hl a t u‖ ≤ ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ u).trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (norm_dirichletHeatOp_le hl a t)
      (norm_nonneg u)

/-- Smoothing difference estimate `‖S(t) - S(s)‖ ≤ (t - s) / s` for `0 < s ≤ t`. -/
theorem norm_dirichletHeatOp_sub_le {l : ℝ} (hl : 0 < l) (a : ℝ) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) :
    ‖dirichletHeatOp hl a t - dirichletHeatOp hl a s‖ ≤ (t - s) / s := by
  refine norm_dirichletModalMulL_sub_le hl zero_le_one _ zero_le_one _
    (div_nonneg (sub_nonneg.mpr hst) hs.le) fun k ↦ ?_
  rw [max_eq_left (hs.le.trans hst), max_eq_left hs.le]
  exact exp_neg_sub_exp_neg_le (dirichletDecayRate_nonneg hl a k) hs hst

/-- Square-root smoothing difference estimate `‖S(t) - S(s)‖ ≤ √(t - s) / √s` for `0 < s ≤ t`. -/
theorem norm_dirichletHeatOp_sub_le_sqrt {l : ℝ} (hl : 0 < l) (a : ℝ) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) :
    ‖dirichletHeatOp hl a t - dirichletHeatOp hl a s‖ ≤ Real.sqrt (t - s) / Real.sqrt s := by
  refine norm_dirichletModalMulL_sub_le hl zero_le_one _ zero_le_one _
    (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) fun k ↦ ?_
  rw [max_eq_left (hs.le.trans hst), max_eq_left hs.le]
  exact exp_neg_sub_exp_neg_le_sqrt (dirichletDecayRate_nonneg hl a k) hs hst

private lemma exists_delta_norm_dirichletHeatOp_sub_lt {l : ℝ} (hl : 0 < l) (a : ℝ)
    (u : DirichletH10Space l) (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
      ‖dirichletHeatOp hl a t u - dirichletHeatOp hl a t₀ u‖ < ε := by
  let b := dirichletH10Basis hl
  let c := b.repr u
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hc_sum : HasSum (fun k : ℕ ↦ ‖c k‖ ^ 2) (‖c‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm hp c
  obtain ⟨N, hN⟩ := (hc_sum.tendsto_sum_nat.eventually (Ioo_mem_nhds
    (show ‖c‖ ^ 2 - ε ^ 2 / 2 < ‖c‖ ^ 2 by linarith [sq_pos_of_pos hε])
    (lt_add_one (‖c‖ ^ 2)))).exists
  have htail : ∑' k, ‖c (k + N)‖ ^ 2 < ε ^ 2 / 2 := by
    have hsplit := hc_sum.summable.sum_add_tsum_nat_add N
    rw [hc_sum.tsum_eq] at hsplit; linarith [hN.1]
  let m : ℝ → ℕ → ℝ := fun t k ↦ Real.exp (-(dirichletDecayRate l a k) * max t 0)
  have hm_sq : ∀ t k, (m t k - m t₀ k) ^ 2 ≤ 1 := fun t k ↦ by
    have hm1 := Real.exp_le_one_iff.mpr
      (show -(dirichletDecayRate l a k) * max t 0 ≤ 0 by
        nlinarith [dirichletDecayRate_nonneg hl a k, le_max_right t 0])
    have hm2 := Real.exp_le_one_iff.mpr
      (show -(dirichletDecayRate l a k) * max t₀ 0 ≤ 0 by
        nlinarith [dirichletDecayRate_nonneg hl a k, le_max_right t₀ 0])
    have habs : |m t k - m t₀ k| ≤ 1 :=
      abs_le.mpr ⟨by linarith [Real.exp_pos (-(dirichletDecayRate l a k) * max t 0)],
        by linarith [Real.exp_pos (-(dirichletDecayRate l a k) * max t₀ 0)]⟩
    rw [← sq_abs]; nlinarith [abs_nonneg (m t k - m t₀ k)]
  let F : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range N, (m t k - m t₀ k) ^ 2 * ‖c k‖ ^ 2
  have hF_cont : Continuous F := by
    have hsum : ∀ n : ℕ, Continuous
        (fun t ↦ ∑ k ∈ Finset.range n, (m t k - m t₀ k) ^ 2 * ‖c k‖ ^ 2) := fun n ↦ by
      induction n with
      | zero => simp [continuous_const]
      | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        refine ih.add (((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.max continuous_const))).sub
          continuous_const).pow 2 |>.mul continuous_const)
    exact hsum N
  have hF0 : F t₀ = 0 := by simp [F]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hF_cont t₀ (ε ^ 2 / 2) (by positivity)
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  have hnorm_sq : ‖dirichletHeatOp hl a t u - dirichletHeatOp hl a t₀ u‖ ^ 2 =
      ∑' k, (m t k - m t₀ k) ^ 2 * ‖c k‖ ^ 2 := by
    rw [← LinearIsometryEquiv.norm_map b.repr]
    have hts := lp.norm_rpow_eq_tsum hp
      (b.repr (dirichletHeatOp hl a t u - dirichletHeatOp hl a t₀ u))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hts
    rw [hts]
    refine tsum_congr fun k ↦ ?_
    have hk : b.repr (dirichletHeatOp hl a t u - dirichletHeatOp hl a t₀ u) k =
        (m t k - m t₀ k) * c k := by
      rw [HilbertBasis.repr_apply_apply, dirichletH10Basis_apply hl k, real_inner_comm,
        inner_sub_left, dirichletHeatOp, dirichletHeatOp,
        inner_dirichletModalMulL_dirichletSinMode, inner_dirichletModalMulL_dirichletSinMode,
        ← sub_mul]
      congr 1; dsimp only [c]
      rw [HilbertBasis.repr_apply_apply, dirichletH10Basis_apply hl k, real_inner_comm]
    rw [hk, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hsumm : Summable (fun k ↦ (m t k - m t₀ k) ^ 2 * ‖c k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ by nlinarith [hm_sq t k, sq_nonneg ‖c k‖]) hc_sum.summable
  have hsplit := hsumm.sum_add_tsum_nat_add N
  have htail_le : ∑' k, (m t (k + N) - m t₀ (k + N)) ^ 2 * ‖c (k + N)‖ ^ 2 ≤
      ∑' k, ‖c (k + N)‖ ^ 2 :=
    (hsumm.comp_injective (add_left_injective N)).tsum_le_tsum
      (fun k ↦ by nlinarith [hm_sq t (k + N), sq_nonneg ‖c (k + N)‖])
      (hc_sum.summable.comp_injective (add_left_injective N))
  have hF_lt : F t < ε ^ 2 / 2 := by
    have h := hδ t (by rwa [Real.dist_eq])
    rwa [hF0, Real.dist_eq, sub_zero, abs_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ by positivity)] at h
  have hlt_sq : ‖dirichletHeatOp hl a t u - dirichletHeatOp hl a t₀ u‖ ^ 2 < ε ^ 2 := by
    rw [hnorm_sq, ← hsplit]; dsimp only [F] at hF_lt; linarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt_sq

private lemma norm_dirichletHeatOp_apply_sub_le {l : ℝ} (hl : 0 < l) (a t t₀ : ℝ)
    (u u₀ : DirichletH10Space l) :
    ‖dirichletHeatOp hl a t u - dirichletHeatOp hl a t₀ u₀‖ ≤
      ‖u - u₀‖ + ‖dirichletHeatOp hl a t u₀ - dirichletHeatOp hl a t₀ u₀‖ := by
  calc ‖dirichletHeatOp hl a t u - dirichletHeatOp hl a t₀ u₀‖
      ≤ ‖dirichletHeatOp hl a t u - dirichletHeatOp hl a t u₀‖ +
          ‖dirichletHeatOp hl a t u₀ - dirichletHeatOp hl a t₀ u₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖dirichletHeatOp hl a t (u - u₀)‖ +
          ‖dirichletHeatOp hl a t u₀ - dirichletHeatOp hl a t₀ u₀‖ := by rw [map_sub]
    _ ≤ ‖u - u₀‖ + ‖dirichletHeatOp hl a t u₀ - dirichletHeatOp hl a t₀ u₀‖ := by
        have h1 := norm_dirichletHeatOp_apply_le hl a t (u - u₀)
        linarith

/-- Joint continuity of `(t, u) ↦ dirichletHeatOp hl a t u` on `ℝ × DirichletH10Space l`. -/
theorem continuous_dirichletHeatOp_apply {l : ℝ} (hl : 0 < l) (a : ℝ) :
    Continuous (fun p : ℝ × DirichletH10Space l ↦ dirichletHeatOp hl a p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, u₀⟩
  rw [ContinuousAt, nhds_prod_eq, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    exists_delta_norm_dirichletHeatOp_sub_lt hl a u₀ t₀ (half_pos hε)
  refine Filter.mem_of_superset
    (Filter.prod_mem_prod (Metric.ball_mem_nhds t₀ hδ₁_pos) (Metric.ball_mem_nhds u₀ (half_pos hε)))
    ?_
  rintro ⟨t, u⟩ ⟨ht, hu⟩
  rw [Metric.mem_ball, Real.dist_eq] at ht
  rw [Metric.mem_ball, dist_eq_norm] at hu
  change dist (dirichletHeatOp hl a t u) (dirichletHeatOp hl a t₀ u₀) < ε
  rw [dist_eq_norm]
  exact (norm_dirichletHeatOp_apply_sub_le hl a t t₀ u u₀).trans_lt
    (by linarith [hδ₁ t ht])

/-! ### 4. Generator--Semigroup Composition `dirichletHeatDerivOp` -/

private lemma abs_decay_mul_exp_neg_le {l : ℝ} (hl : 0 < l) (a : ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    |-(dirichletDecayRate l a k) * Real.exp (-(dirichletDecayRate l a k) * t)| ≤ 1 / t := by
  have hμ := dirichletDecayRate_nonneg hl a k
  rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hμ (Real.exp_pos _).le)]
  calc dirichletDecayRate l a k * Real.exp (-(dirichletDecayRate l a k) * t)
      = (dirichletDecayRate l a k * t * Real.exp (-(dirichletDecayRate l a k * t))) / t := by
        rw [neg_mul]; field_simp [ht.ne']
    _ ≤ 1 / t := div_le_div_of_nonneg_right (mul_exp_neg_le_one _) ht.le

/-- Diagonal generator--semigroup composition `A S(t)` on `DirichletH10Space l` (`0 < l`, `0 < t`),
acting on mode `k` by `-a² λ_k exp (-a² λ_k t)`. -/
def dirichletHeatDerivOp {l : ℝ} (hl : 0 < l) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    DirichletH10Space l →L[ℝ] DirichletH10Space l :=
  dirichletModalMulL hl
    (fun k ↦ -(dirichletDecayRate l a k) * Real.exp (-(dirichletDecayRate l a k) * t))
    (one_div_nonneg.mpr ht.le) (abs_decay_mul_exp_neg_le hl a ht)

/-- Modal action of `dirichletHeatDerivOp hl a ht`. -/
@[simp]
theorem inner_dirichletHeatDerivOp_dirichletSinMode {l : ℝ} (hl : 0 < l) (a : ℝ) {t : ℝ}
    (ht : 0 < t) (u : DirichletH10Space l) (k : ℕ) :
    ⟪dirichletHeatDerivOp hl a ht u, dirichletSinMode hl k⟫_ℝ =
      -(dirichletDecayRate l a k) * Real.exp (-dirichletDecayRate l a k * t) *
        ⟪u, dirichletSinMode hl k⟫_ℝ := by
  rw [dirichletHeatDerivOp, inner_dirichletModalMulL_dirichletSinMode]

/-- Operator-norm smoothing bound `‖dirichletHeatDerivOp hl a ht‖ ≤ 1 / t`. -/
theorem norm_dirichletHeatDerivOp_le {l : ℝ} (hl : 0 < l) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖dirichletHeatDerivOp hl a ht‖ ≤ 1 / t :=
  norm_dirichletModalMulL_le hl _ (one_div_nonneg.mpr ht.le) (abs_decay_mul_exp_neg_le hl a ht)

/-- Pointwise smoothing bound `‖dirichletHeatDerivOp hl a ht u‖ ≤ (1 / t) * ‖u‖`. -/
theorem norm_dirichletHeatDerivOp_apply_le {l : ℝ} (hl : 0 < l) (a : ℝ) {t : ℝ} (ht : 0 < t)
    (u : DirichletH10Space l) :
    ‖dirichletHeatDerivOp hl a ht u‖ ≤ (1 / t) * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (norm_dirichletHeatDerivOp_le hl a ht) (norm_nonneg u))

/-- Operator-norm difference bound `‖A S(t) - A S(s)‖ ≤ 2 * (t - s) / s ^ 2` for `0 < s ≤ t`. -/
theorem norm_dirichletHeatDerivOp_sub_le {l : ℝ} (hl : 0 < l) (a : ℝ) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hst : s ≤ t) :
    ‖dirichletHeatDerivOp hl a ht - dirichletHeatDerivOp hl a hs‖ ≤ 2 * (t - s) / s ^ 2 :=
  norm_dirichletModalMulL_sub_le hl (one_div_nonneg.mpr ht.le) _ (one_div_nonneg.mpr hs.le) _
    (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hst)) (sq_nonneg s)) fun k ↦
      deriv_exp_sub_le (dirichletDecayRate_nonneg hl a k) hs hst

/-- Joint continuity of `(t, u) ↦ dirichletHeatDerivOp hl a ht u` on `[δ, ∞) × H₀¹(0, l)` for
`0 < δ`. -/
theorem continuousOn_dirichletHeatDerivOp_apply {l : ℝ} (hl : 0 < l) (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn
      (fun p : ℝ × DirichletH10Space l ↦
        if ht : 0 < p.1 then dirichletHeatDerivOp hl a ht p.2 else 0)
      (Set.Ici δ ×ˢ Set.univ) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, u₀⟩ ⟨ht₀_mem, _⟩ ε hε
  have ht₀_ge : δ ≤ t₀ := ht₀_mem
  have ht₀ : 0 < t₀ := hδ.trans_le ht₀_ge
  let L : ℝ := 1 / δ + (2 / δ ^ 2) * ‖u₀‖ + 1
  have hL_pos : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL_pos, ?_⟩
  rintro ⟨t, u⟩ ⟨ht_mem, _⟩ hdist
  rw [Prod.dist_eq] at hdist
  have ht_ge : δ ≤ t := ht_mem
  have ht : 0 < t := hδ.trans_le ht_ge
  have hdt : |t - t₀| < ε / L := by
    rw [← Real.dist_eq]; exact (le_max_left (dist t t₀) (dist u u₀)).trans_lt hdist
  have hdu : ‖u - u₀‖ < ε / L := by
    rw [← dist_eq_norm]; exact (le_max_right (dist t t₀) (dist u u₀)).trans_lt hdist
  have hop_diff : ‖dirichletHeatDerivOp hl a ht - dirichletHeatDerivOp hl a ht₀‖ ≤
      (2 / δ ^ 2) * |t - t₀| := by
    rcases le_total t₀ t with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      calc ‖dirichletHeatDerivOp hl a ht - dirichletHeatDerivOp hl a ht₀‖
          ≤ 2 * (t - t₀) / t₀ ^ 2 := norm_dirichletHeatDerivOp_sub_le hl a ht₀ ht hle
        _ ≤ 2 * (t - t₀) / δ ^ 2 := by gcongr
        _ = (2 / δ ^ 2) * (t - t₀) := by ring
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      calc ‖dirichletHeatDerivOp hl a ht₀ - dirichletHeatDerivOp hl a ht‖
          ≤ 2 * (t₀ - t) / t ^ 2 := norm_dirichletHeatDerivOp_sub_le hl a ht ht₀ hle
        _ ≤ 2 * (t₀ - t) / δ ^ 2 := by gcongr
        _ = (2 / δ ^ 2) * (t₀ - t) := by ring
  simp only [ht, ht₀, ↓reduceDIte, dist_eq_norm]
  calc ‖dirichletHeatDerivOp hl a ht u - dirichletHeatDerivOp hl a ht₀ u₀‖
      = ‖dirichletHeatDerivOp hl a ht (u - u₀) +
          (dirichletHeatDerivOp hl a ht - dirichletHeatDerivOp hl a ht₀) u₀‖ := by
        simp [map_sub]
    _ ≤ ‖dirichletHeatDerivOp hl a ht (u - u₀)‖ +
          ‖(dirichletHeatDerivOp hl a ht - dirichletHeatDerivOp hl a ht₀) u₀‖ := norm_add_le _ _
    _ ≤ (1 / t) * ‖u - u₀‖ + ((2 / δ ^ 2) * |t - t₀|) * ‖u₀‖ :=
        add_le_add (norm_dirichletHeatDerivOp_apply_le hl a ht _)
          ((ContinuousLinearMap.le_opNorm _ u₀).trans
            (mul_le_mul_of_nonneg_right hop_diff (norm_nonneg u₀)))
    _ ≤ (1 / δ) * ‖u - u₀‖ + ((2 / δ ^ 2) * ‖u₀‖) * |t - t₀| := by
        have h1 : 1 / t ≤ 1 / δ := one_div_le_one_div_of_le hδ ht_ge
        nlinarith [norm_nonneg (u - u₀), abs_nonneg (t - t₀)]
    _ < L * (ε / L) := by
        have h1 : (1 / δ) * ‖u - u₀‖ ≤ (1 / δ) * (ε / L) :=
          mul_le_mul_of_nonneg_left hdu.le (by positivity)
        have h2 : ((2 / δ ^ 2) * ‖u₀‖) * |t - t₀| ≤ ((2 / δ ^ 2) * ‖u₀‖) * (ε / L) :=
          mul_le_mul_of_nonneg_left hdt.le (by positivity)
        dsimp only [L]; linarith [div_pos hε hL_pos]
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

/-! ### 5. The Duhamel Operator `dirichletDuhamel` -/

/-- Mild Duhamel operator `S(t - t₀) x₀ + ∫ s in t₀..t, S(t - s) (g s)` in
`DirichletH10Space l` (`0 < l`). -/
def dirichletDuhamel {l : ℝ} (hl : 0 < l) (a t₀ : ℝ)
    (x₀ : DirichletH10Space l) (g : ℝ → DirichletH10Space l) (t : ℝ) : DirichletH10Space l :=
  dirichletHeatOp hl a (t - t₀) x₀ + ∫ s in t₀..t, dirichletHeatOp hl a (t - s) (g s)

/-- Definitional unfolding of `dirichletDuhamel`. -/
theorem dirichletDuhamel_def {l : ℝ} (hl : 0 < l) (a t₀ : ℝ)
    (x₀ : DirichletH10Space l) (g : ℝ → DirichletH10Space l) (t : ℝ) :
    dirichletDuhamel hl a t₀ x₀ g t =
      dirichletHeatOp hl a (t - t₀) x₀ + ∫ s in t₀..t, dirichletHeatOp hl a (t - s) (g s) := by
  rfl

/-- Initial value of `dirichletDuhamel`: at `t = t₀`, it equals `x₀`. -/
@[simp]
theorem dirichletDuhamel_init {l : ℝ} (hl : 0 < l) (a t₀ : ℝ)
    (x₀ : DirichletH10Space l) (g : ℝ → DirichletH10Space l) :
    dirichletDuhamel hl a t₀ x₀ g t₀ = x₀ := by
  rw [dirichletDuhamel_def, sub_self, dirichletHeatOp_zero, ContinuousLinearMap.id_apply,
    intervalIntegral.integral_same, add_zero]

private lemma intervalIntegrable_heatOp_comp {l : ℝ} (hl : 0 < l) (a t α β : ℝ)
    (hαβ : α ≤ β) {g : ℝ → DirichletH10Space l} (hg : ContinuousOn g (Icc α β)) :
    IntervalIntegrable (fun s ↦ dirichletHeatOp hl a (t - s) (g s)) volume α β := by
  have h1 : ContinuousOn (fun s : ℝ ↦ (t - s, g s)) (Icc α β) :=
    (continuousOn_const.sub continuousOn_id).prodMk hg
  exact ((continuous_dirichletHeatOp_apply hl a).continuousOn.comp h1
    (mapsTo_univ _ _)).intervalIntegrable_of_Icc hαβ

/-- Modal formula for `dirichletDuhamel` on `[t₀, t]`. -/
theorem inner_dirichletDuhamel_dirichletSinMode {l : ℝ} (hl : 0 < l) (a t₀ : ℝ)
    (x₀ : DirichletH10Space l) {g : ℝ → DirichletH10Space l} {t : ℝ} (ht : t₀ ≤ t)
    (hg : ContinuousOn g (Icc t₀ t)) (k : ℕ) :
    ⟪dirichletDuhamel hl a t₀ x₀ g t, dirichletSinMode hl k⟫_ℝ =
      Real.exp (-dirichletDecayRate l a k * (t - t₀)) * ⟪x₀, dirichletSinMode hl k⟫_ℝ +
        ∫ s in t₀..t,
          Real.exp (-dirichletDecayRate l a k * (t - s)) * ⟪g s, dirichletSinMode hl k⟫_ℝ := by
  rw [dirichletDuhamel_def, inner_add_left,
    inner_dirichletHeatOp_dirichletSinMode hl a (sub_nonneg.mpr ht)]
  congr 1
  let L : DirichletH10Space l →L[ℝ] ℝ := innerSL ℝ (dirichletSinMode hl k)
  have hL : ∀ u : DirichletH10Space l, L u = ⟪u, dirichletSinMode hl k⟫_ℝ := fun u ↦ by
    dsimp only [L]; rw [innerSL_apply_apply, real_inner_comm]
  rw [← hL, ← L.intervalIntegral_comp_comm (intervalIntegrable_heatOp_comp hl a t t₀ t ht hg)]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  rw [hL, inner_dirichletHeatOp_dirichletSinMode hl a (sub_nonneg.mpr hs.2)]

/-- Restart (semigroup cocycle) identity for `dirichletDuhamel`. -/
theorem dirichletDuhamel_restart {l : ℝ} (hl : 0 < l) (a t₀ t₁ t : ℝ)
    (ht₀₁ : t₀ ≤ t₁) (ht₁t : t₁ ≤ t) (x₀ : DirichletH10Space l)
    {g : ℝ → DirichletH10Space l} (hg : ContinuousOn g (Icc t₀ t)) :
    dirichletDuhamel hl a t₀ x₀ g t =
      dirichletDuhamel hl a t₁ (dirichletDuhamel hl a t₀ x₀ g t₁) g t := by
  rw [dirichletDuhamel_def, dirichletDuhamel_def, dirichletDuhamel_def, map_add, add_assoc]
  have h1 : dirichletHeatOp hl a (t - t₀) x₀ =
      dirichletHeatOp hl a (t - t₁) (dirichletHeatOp hl a (t₁ - t₀) x₀) := by
    rw [← dirichletHeatOp_add hl a (sub_nonneg.mpr ht₁t) (sub_nonneg.mpr ht₀₁)]; congr 2; ring
  rw [h1]; congr 1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_heatOp_comp hl a t t₀ t₁ ht₀₁ (hg.mono (Icc_subset_Icc_right ht₁t)))
    (intervalIntegrable_heatOp_comp hl a t t₁ t ht₁t (hg.mono (Icc_subset_Icc_left ht₀₁)))]
  congr 1
  rw [← (dirichletHeatOp hl a (t - t₁)).intervalIntegral_comp_comm
    (intervalIntegrable_heatOp_comp hl a t₁ t₀ t₁ ht₀₁ (hg.mono (Icc_subset_Icc_right ht₁t)))]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht₀₁] at hs
  rw [← dirichletHeatOp_add hl a (sub_nonneg.mpr ht₁t) (sub_nonneg.mpr hs.2)]; congr 2; ring

private lemma norm_duhamelIntegral_sub_le {l : ℝ} (hl : 0 < l) (a t₀ τ₁ τ₂ M η : ℝ)
    (h1 : t₀ ≤ τ₁) (h12 : τ₁ ≤ τ₂) (hM : 0 ≤ M) (hη : 0 < η)
    {g : ℝ → DirichletH10Space l} (hg : ContinuousOn g (Icc t₀ τ₂))
    (hgb : ∀ s ∈ Icc t₀ τ₂, ‖g s‖ ≤ M) :
    ‖(∫ s in t₀..τ₂, dirichletHeatOp hl a (τ₂ - s) (g s)) -
        (∫ s in t₀..τ₁, dirichletHeatOp hl a (τ₁ - s) (g s))‖ ≤
      M * (τ₂ - τ₁) + 2 * M * η + M * (τ₁ - t₀) * ((τ₂ - τ₁) / η) := by
  have hint2a := intervalIntegrable_heatOp_comp hl a τ₂ t₀ τ₁ h1
    (hg.mono (Icc_subset_Icc_right h12))
  have hint2b := intervalIntegrable_heatOp_comp hl a τ₂ τ₁ τ₂ h12
    (hg.mono (Icc_subset_Icc_left h1))
  have hint1 := intervalIntegrable_heatOp_comp hl a τ₁ t₀ τ₁ h1
    (hg.mono (Icc_subset_Icc_right h12))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint2a hint2b, add_sub_right_comm,
    ← intervalIntegral.integral_sub hint2a hint1]
  have htail : ‖∫ s in τ₁..τ₂, dirichletHeatOp hl a (τ₂ - s) (g s)‖ ≤ M * (τ₂ - τ₁) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := τ₁) (b := τ₂)
      (f := fun s ↦ dirichletHeatOp hl a (τ₂ - s) (g s)) fun s hs ↦ by
        rw [uIoc_of_le h12] at hs
        exact (norm_dirichletHeatOp_apply_le hl a _ _).trans (hgb s ⟨h1.trans hs.1.le, hs.2⟩)
    rwa [abs_of_nonneg (sub_nonneg.mpr h12)] at hb
  set m := max t₀ (τ₁ - η)
  have hm1 : t₀ ≤ m := le_max_left _ _
  have hm2 : m ≤ τ₁ := max_le h1 (by linarith)
  have hdiff1 := (intervalIntegrable_heatOp_comp hl a τ₂ t₀ m hm1
    (hg.mono (Icc_subset_Icc_right (hm2.trans h12)))).sub
    (intervalIntegrable_heatOp_comp hl a τ₁ t₀ m hm1
      (hg.mono (Icc_subset_Icc_right (hm2.trans h12))))
  have hdiff2 := (intervalIntegrable_heatOp_comp hl a τ₂ m τ₁ hm2
    (hg.mono (Icc_subset_Icc hm1 h12))).sub
    (intervalIntegrable_heatOp_comp hl a τ₁ m τ₁ hm2 (hg.mono (Icc_subset_Icc hm1 h12)))
  have hfar : ‖∫ s in t₀..m,
        dirichletHeatOp hl a (τ₂ - s) (g s) - dirichletHeatOp hl a (τ₁ - s) (g s)‖ ≤
      M * (τ₁ - t₀) * ((τ₂ - τ₁) / η) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ((τ₂ - τ₁) / η) * M) (a := t₀) (b := m)
      (f := fun s ↦ dirichletHeatOp hl a (τ₂ - s) (g s) - dirichletHeatOp hl a (τ₁ - s) (g s))
      fun s hs ↦ by
        rw [uIoc_of_le hm1] at hs
        have hs_η : η ≤ τ₁ - s := by
          rcases le_total t₀ (τ₁ - η) with hle | hle
          · have hm_eq : m = τ₁ - η := max_eq_right hle
            linarith [hs.2]
          · have hm_eq : m = t₀ := max_eq_left hle
            linarith [hs.1, hs.2]
        change ‖(dirichletHeatOp hl a (τ₂ - s) - dirichletHeatOp hl a (τ₁ - s)) (g s)‖ ≤ _
        refine (ContinuousLinearMap.le_opNorm _ (g s)).trans ?_
        have hop := (norm_dirichletHeatOp_sub_le hl a (hη.trans_le hs_η) (by linarith)).trans
          (show ((τ₂ - s) - (τ₁ - s)) / (τ₁ - s) ≤ (τ₂ - τ₁) / η by
            rw [show (τ₂ - s) - (τ₁ - s) = τ₂ - τ₁ by ring]
            exact div_le_div_of_nonneg_left (sub_nonneg.mpr h12) hη hs_η)
        exact mul_le_mul hop (hgb s ⟨hs.1.le, hs.2.trans (hm2.trans h12)⟩)
          (norm_nonneg _) (div_nonneg (sub_nonneg.mpr h12) hη.le)
    rw [abs_of_nonneg (sub_nonneg.mpr hm1)] at hb
    calc _ ≤ ((τ₂ - τ₁) / η) * M * (m - t₀) := hb
      _ ≤ ((τ₂ - τ₁) / η) * M * (τ₁ - t₀) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hm2 t₀)
            (mul_nonneg (div_nonneg (sub_nonneg.mpr h12) hη.le) hM)
      _ = M * (τ₁ - t₀) * ((τ₂ - τ₁) / η) := by ring
  have hnear : ‖∫ s in m..τ₁,
        dirichletHeatOp hl a (τ₂ - s) (g s) - dirichletHeatOp hl a (τ₁ - s) (g s)‖ ≤
      2 * M * η := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M) (a := m) (b := τ₁)
      (f := fun s ↦ dirichletHeatOp hl a (τ₂ - s) (g s) - dirichletHeatOp hl a (τ₁ - s) (g s))
      fun s hs ↦ by
        rw [uIoc_of_le hm2] at hs
        have hgs := hgb s ⟨hm1.trans hs.1.le, hs.2.trans h12⟩
        have h1' := norm_dirichletHeatOp_apply_le hl a (τ₂ - s) (g s)
        have h2' := norm_dirichletHeatOp_apply_le hl a (τ₁ - s) (g s)
        linarith [norm_sub_le (dirichletHeatOp hl a (τ₂ - s) (g s))
          (dirichletHeatOp hl a (τ₁ - s) (g s))]
    rw [abs_of_nonneg (sub_nonneg.mpr hm2)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (by linarith [le_max_right t₀ (τ₁ -
      η)]) (by linarith))
  have hmid : ‖∫ s in t₀..τ₁,
        dirichletHeatOp hl a (τ₂ - s) (g s) - dirichletHeatOp hl a (τ₁ - s) (g s)‖ ≤
      M * (τ₁ - t₀) * ((τ₂ - τ₁) / η) + 2 * M * η := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hdiff1 hdiff2]
    exact (norm_add_le _ _).trans (add_le_add hfar hnear)
  calc _ ≤ ‖∫ s in t₀..τ₁,
          dirichletHeatOp hl a (τ₂ - s) (g s) - dirichletHeatOp hl a (τ₁ - s) (g s)‖ +
          ‖∫ s in τ₁..τ₂, dirichletHeatOp hl a (τ₂ - s) (g s)‖ := norm_add_le _ _
    _ ≤ M * (τ₂ - τ₁) + 2 * M * η + M * (τ₁ - t₀) * ((τ₂ - τ₁) / η) := by linarith

private lemma norm_duhamelIntegral_sub_lt {l : ℝ} (hl : 0 < l) (a t₀ T M ε : ℝ)
    (hT : t₀ ≤ T) (hM : 0 < M) (hε : 0 < ε) {g : ℝ → DirichletH10Space l}
    {τ₁ τ₂ : ℝ} (h1 : t₀ ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2T : τ₂ ≤ T)
    (hg : ContinuousOn g (Icc t₀ τ₂)) (hgb : ∀ s ∈ Icc t₀ τ₂, ‖g s‖ ≤ M)
    (hlt : τ₂ - τ₁ < ε / (3 * (M + M * (T - t₀) / (ε / (6 * M)) + 1))) :
    ‖(∫ s in t₀..τ₂, dirichletHeatOp hl a (τ₂ - s) (g s)) -
        (∫ s in t₀..τ₁, dirichletHeatOp hl a (τ₁ - s) (g s))‖ < ε := by
  let η : ℝ := ε / (6 * M)
  have hη : 0 < η := by positivity
  let D : ℝ := M + M * (T - t₀) / η + 1
  have hD : 0 < D := by
    have : 0 ≤ M * (T - t₀) / η := by positivity [sub_nonneg.mpr hT]
    linarith
  have hb := norm_duhamelIntegral_sub_le hl a t₀ τ₁ τ₂ M η h1 h12 hM.le hη hg hgb
  have h2m : 2 * M * η = ε / 3 := by dsimp only [η]; field_simp [hM.ne']; ring
  have hmul : M * (τ₁ - t₀) * ((τ₂ - τ₁) / η) ≤ (M * (T - t₀) / η) * (τ₂ - τ₁) := by
    rw [show (M * (T - t₀) / η) * (τ₂ - τ₁) = M * (T - t₀) * ((τ₂ - τ₁) / η) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) hM.le)
      (div_nonneg (sub_nonneg.mpr h12) hη.le)
  have hDlt : D * (τ₂ - τ₁) < ε / 3 := by
    have := mul_lt_mul_of_pos_left hlt hD
    rwa [show D * (ε / (3 * D)) = ε / 3 by field_simp [hD.ne']] at this
  have hmain : M * (τ₂ - τ₁) + (M * (T - t₀) / η) * (τ₂ - τ₁) ≤ D * (τ₂ - τ₁) := by
    dsimp only [D]; nlinarith [sub_nonneg.mpr h12]
  linarith

/-- Continuity of `dirichletDuhamel hl a t₀ x₀ g` on `[t₀, T]` for `g` continuous on `[t₀, T]`. -/
theorem continuousOn_dirichletDuhamel {l : ℝ} (hl : 0 < l) (a t₀ T : ℝ) (hT : t₀ ≤ T)
    (x₀ : DirichletH10Space l) {g : ℝ → DirichletH10Space l} (hg : ContinuousOn g (Icc t₀ T)) :
    ContinuousOn (dirichletDuhamel hl a t₀ x₀ g) (Icc t₀ T) := by
  have hhom : ContinuousOn (fun t ↦ dirichletHeatOp hl a (t - t₀) x₀) (Icc t₀ T) :=
    ((continuous_dirichletHeatOp_apply hl a).comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)).continuousOn
  have hint : ContinuousOn (fun t ↦ ∫ s in t₀..t, dirichletHeatOp hl a (t - s) (g s)) (Icc t₀ T) :=
    by
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    set M := max M₀ 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [Metric.continuousOn_iff]
    intro τ hτ ε hε
    let D : ℝ := M + M * (T - t₀) / (ε / (6 * M)) + 1
    have hD : 0 < D := by
      have : 0 ≤ M * (T - t₀) / (ε / (6 * M)) := by positivity [sub_nonneg.mpr hT]
      dsimp only [D]; linarith
    refine ⟨ε / (3 * D), by positivity, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist; rw [dist_eq_norm]
    rcases le_total τ t with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
      exact norm_duhamelIntegral_sub_lt hl a t₀ T M ε hT hM hε hτ.1 hle ht.2
        (hg.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ (hM₀ s ⟨hs.1, hs.2.trans ht.2⟩).trans (le_max_left _ _)) hdist
    · rw [norm_sub_rev]
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hdist
      exact norm_duhamelIntegral_sub_lt hl a t₀ T M ε hT hM hε ht.1 hle hτ.2
        (hg.mono (Icc_subset_Icc_right hτ.2))
        (fun s hs ↦ (hM₀ s ⟨hs.1, hs.2.trans hτ.2⟩).trans (le_max_left _ _)) hdist
  exact hhom.add hint

/-- `1/2`-Hölder continuity of `dirichletDuhamel hl a t₀ x₀ g` on `[t₁, t₂]` for `t₀ < t₁ < t₂`. -/
theorem dirichletDuhamel_holder_half {l : ℝ} (hl : 0 < l) (a t₀ t₁ t₂ : ℝ)
    (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂) (x₀ : DirichletH10Space l)
    {g : ℝ → DirichletH10Space l} (hg : ContinuousOn g (Icc t₀ t₂)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ₁ ∈ Icc t₁ t₂, ∀ τ₂ ∈ Icc t₁ t₂,
      ‖dirichletDuhamel hl a t₀ x₀ g τ₁ - dirichletDuhamel hl a t₀ x₀ g τ₂‖ ≤
        C * Real.sqrt |τ₁ - τ₂| := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  let C : ℝ := ‖x₀‖ / Real.sqrt (t₁ - t₀) + M * Real.sqrt (t₂ - t₀) + 2 * M + M * (t₂ - t₀)
  have hC : 0 ≤ C := by
    have : 0 ≤ t₂ - t₀ := by linarith
    dsimp only [C]; positivity
  have hstep : ∀ τ₁ τ₂, τ₁ ∈ Icc t₁ t₂ → τ₂ ∈ Icc t₁ t₂ → τ₁ ≤ τ₂ →
      ‖dirichletDuhamel hl a t₀ x₀ g τ₂ - dirichletDuhamel hl a t₀ x₀ g τ₁‖ ≤
        C * Real.sqrt (τ₂ - τ₁) := by
    intro τ₁ τ₂ h1 h2 h12
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp
    have hη : 0 < Real.sqrt (τ₂ - τ₁) := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
    have hhom : ‖dirichletHeatOp hl a (τ₂ - t₀) x₀ - dirichletHeatOp hl a (τ₁ - t₀) x₀‖ ≤
        (‖x₀‖ / Real.sqrt (t₁ - t₀)) * Real.sqrt (τ₂ - τ₁) := by
      change ‖(dirichletHeatOp hl a (τ₂ - t₀) - dirichletHeatOp hl a (τ₁ - t₀)) x₀‖ ≤ _
      refine (ContinuousLinearMap.le_opNorm _ x₀).trans ?_
      have hop := (norm_dirichletHeatOp_sub_le_sqrt hl a (by linarith [h1.1]) (by linarith)).trans
        (show Real.sqrt ((τ₂ - t₀) - (τ₁ - t₀)) / Real.sqrt (τ₁ - t₀) ≤
            Real.sqrt (τ₂ - τ₁) / Real.sqrt (t₁ - t₀) by
          rw [show (τ₂ - t₀) - (τ₁ - t₀) = τ₂ - τ₁ by ring]
          exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
            (Real.sqrt_pos.mpr (sub_pos.mpr ht₀₁)) (Real.sqrt_le_sqrt (by linarith [h1.1])))
      calc _ ≤ (Real.sqrt (τ₂ - τ₁) / Real.sqrt (t₁ - t₀)) * ‖x₀‖ :=
            mul_le_mul_of_nonneg_right hop (norm_nonneg x₀)
        _ = (‖x₀‖ / Real.sqrt (t₁ - t₀)) * Real.sqrt (τ₂ - τ₁) := by ring
    have hint := norm_duhamelIntegral_sub_le hl a t₀ τ₁ τ₂ M (Real.sqrt (τ₂ - τ₁))
      (ht₀₁.le.trans h1.1) h12 hM hη (hg.mono (Icc_subset_Icc_right h2.2))
      fun s hs ↦ (hM₀ s ⟨hs.1, hs.2.trans h2.2⟩).trans (le_max_left _ _)
    rw [show (τ₂ - τ₁) / Real.sqrt (τ₂ - τ₁) = Real.sqrt (τ₂ - τ₁) by
      rw [div_eq_iff hη.ne', Real.mul_self_sqrt (sub_nonneg.mpr h12)]] at hint
    have hlin : τ₂ - τ₁ ≤ Real.sqrt (t₂ - t₀) * Real.sqrt (τ₂ - τ₁) :=
      calc τ₂ - τ₁ = Real.sqrt (τ₂ - τ₁) * Real.sqrt (τ₂ - τ₁) :=
            (Real.mul_self_sqrt (sub_nonneg.mpr h12)).symm
        _ ≤ Real.sqrt (t₂ - t₀) * Real.sqrt (τ₂ - τ₁) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [h1.1, h2.2]))
              (Real.sqrt_nonneg _)
    have hdecomp : dirichletDuhamel hl a t₀ x₀ g τ₂ - dirichletDuhamel hl a t₀ x₀ g τ₁ =
        (dirichletHeatOp hl a (τ₂ - t₀) x₀ - dirichletHeatOp hl a (τ₁ - t₀) x₀) +
          ((∫ s in t₀..τ₂, dirichletHeatOp hl a (τ₂ - s) (g s)) -
            (∫ s in t₀..τ₁, dirichletHeatOp hl a (τ₁ - s) (g s))) := by
      simp only [dirichletDuhamel_def]; abel
    rw [hdecomp]
    have hna := norm_add_le
      (dirichletHeatOp hl a (τ₂ - t₀) x₀ - dirichletHeatOp hl a (τ₁ - t₀) x₀)
      ((∫ s in t₀..τ₂, dirichletHeatOp hl a (τ₂ - s) (g s)) -
        (∫ s in t₀..τ₁, dirichletHeatOp hl a (τ₁ - s) (g s)))
    have h_a : M * (τ₂ - τ₁) ≤ M * (Real.sqrt (t₂ - t₀) * Real.sqrt (τ₂ - τ₁)) :=
      mul_le_mul_of_nonneg_left hlin hM
    have h_b : M * (τ₁ - t₀) * Real.sqrt (τ₂ - τ₁) ≤ M * (t₂ - t₀) * Real.sqrt (τ₂ - τ₁) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [h1.2]) hM)
        (Real.sqrt_nonneg _)
    dsimp only [C]; linarith
  refine ⟨C, hC, fun τ₁ h1 τ₂ h2 ↦ ?_⟩
  rcases le_total τ₁ τ₂ with hle | hle
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; exact hstep τ₁ τ₂ h1 h2 hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hstep τ₂ τ₁ h2 h1 hle

/-- Left-endpoint limit of `dirichletDuhamel hl a t₀ x₀ g` as `t → T⁻` when `g` is continuous and
uniformly bounded on `[t₀, T)`. -/
theorem tendsto_dirichletDuhamel_left {l : ℝ} (hl : 0 < l) (a t₀ T : ℝ) (hT : t₀ < T)
    (x₀ : DirichletH10Space l) {g : ℝ → DirichletH10Space l} (hg : ContinuousOn g (Ico t₀ T))
    {M : ℝ} (hM : 0 ≤ M) (hgb : ∀ s ∈ Ico t₀ T, ‖g s‖ ≤ M) :
    ∃ xStar : DirichletH10Space l,
      Tendsto (dirichletDuhamel hl a t₀ x₀ g) (𝓝[<] T) (𝓝 xStar) := by
  let I : ℝ → DirichletH10Space l := fun t ↦ ∫ s in t₀..t, dirichletHeatOp hl a (t - s) (g s)
  have hI_cauchy : Cauchy ((𝓝[<] T).map I) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.NeBot.map inferInstance I, fun ε hε ↦ ?_⟩
    set M₁ := M + 1
    have hM₁ : 0 < M₁ := by linarith
    let D : ℝ := M₁ + M₁ * (T - t₀) / (ε / (6 * M₁)) + 1
    have hD : 0 < D := by
      have : 0 ≤ M₁ * (T - t₀) / (ε / (6 * M₁)) := by positivity [sub_nonneg.mpr hT.le]
      dsimp only [D]; linarith
    let δ : ℝ := min (T - t₀) (ε / (3 * D))
    have hδ : 0 < δ := lt_min (sub_pos.mpr hT) (by positivity)
    refine ⟨I '' Ioo (T - δ) T, image_mem_map
      (mem_of_superset (Ioo_mem_nhdsLT (sub_lt_self T hδ)) Subset.rfl), ?_⟩
    rintro _ ⟨τ₁, h1, rfl⟩ _ ⟨τ₂, h2, rfl⟩
    have h1m : τ₁ ∈ Ico t₀ T := ⟨by linarith [h1.1, min_le_left (T - t₀) (ε / (3 * D))], h1.2⟩
    have h2m : τ₂ ∈ Ico t₀ T := ⟨by linarith [h2.1, min_le_left (T - t₀) (ε / (3 * D))], h2.2⟩
    have hδ2 : δ ≤ ε / (3 * D) := min_le_right _ _
    dsimp only [D] at hδ2
    rw [dist_eq_norm]
    rcases le_total τ₁ τ₂ with hle | hle
    · rw [norm_sub_rev]
      have hsub : Icc t₀ τ₂ ⊆ Ico t₀ T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt h2m.2⟩
      exact norm_duhamelIntegral_sub_lt hl a t₀ T M₁ ε hT.le hM₁ hε h1m.1 hle h2m.2.le
        (hg.mono hsub) (fun s hs ↦ (hgb s (hsub hs)).trans (by linarith)) (by linarith [h1.1, h2.2])
    · have hsub : Icc t₀ τ₁ ⊆ Ico t₀ T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt h1m.2⟩
      exact norm_duhamelIntegral_sub_lt hl a t₀ T M₁ ε hT.le hM₁ hε h2m.1 hle h1m.2.le
        (hg.mono hsub) (fun s hs ↦ (hgb s (hsub hs)).trans (by linarith)) (by linarith [h2.1, h1.2])
  obtain ⟨yStar, hyStar⟩ := cauchy_map_iff_exists_tendsto.mp hI_cauchy
  refine ⟨dirichletHeatOp hl a (T - t₀) x₀ + yStar, ?_⟩
  have hhom : Tendsto (fun t ↦ dirichletHeatOp hl a (t - t₀) x₀) (𝓝[<] T)
      (𝓝 (dirichletHeatOp hl a (T - t₀) x₀)) :=
    (((continuous_dirichletHeatOp_apply hl a).comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)).continuousAt.tendsto
      ).mono_left nhdsWithin_le_nhds
  exact hhom.add hyStar

end PaperLib.SemilinearParabolicODE

end
