module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Finite-Rank Canonical Weierstrass Products and Root-of-$(-1)$ Decompositions

This module constructs the rank-$m$ canonical Weierstrass entire products $\tilde{f}_m(z)$ at
negative fractional-power nodes $-k^{1/m}$ ($k \ge 1$) together with their locally uniform
convergence, entireness, and zero characterizations, defines the complex $m_1$-th roots of $-1$
and the Dirichlet-node entire product $F_q(z) = \prod_{k=1}^\infty (1 + z k^{-q})$, and proves the
root-of-$(-1)$ product decomposition
$F_{m_1/m_2}(1) = \prod_{l=1}^{m_1} \tilde{f}_{m_2}(-\alpha_l(m_1))$ for rational exponents
$m_1 / m_2 > 1$, following.

## Main declarations

- `Complex.weierstrassElemFactor`, `Complex.finiteRankWeierstrass`: rank-$m$ Weierstrass elementary
  factor at $-k^{1/m}$ and canonical infinite product $\tilde{f}_m(z)$
- `Complex.differentiable_finiteRankWeierstrass`, `Complex.finiteRankWeierstrass_eq_zero_iff`,
  `Complex.finiteRankWeierstrass_neg_one`, `Complex.finiteRankWeierstrass_zero_ne_zero`: entireness,
  zero locus, and separation witnesses for $\tilde{f}_m(z)$
- `Complex.negOneRoot`, `Complex.weierstrassPowerProduct`: complex $m_1$-th roots of $-1$ and
  Dirichlet-node product $F_q(z) = \prod_{k=1}^\infty (1 + z k^{-q})$
- `Complex.weierstrassPowerProduct_one_eq_prod_finiteRankWeierstrass`,
  `Complex.weierstrassPowerProduct_one_eq_tprod_prod_negOneRoot`: root-of-$(-1)$ product
  decompositions for rational exponents $m_1 / m_2 > 1$
-/

@[expose] public section

namespace Complex

/-! ### Finite-Rank Canonical Weierstrass Products -/

section WeierstrassElementaryFactor

open Finset Filter Set
open scoped Topology

/-- The rank-$m$ Weierstrass elementary factor at the negative fractional-power node $-k^{1/m}$:
for $m, k \in \mathbb{N}$ and $z \in \mathbb{C}$,
$W_{m,k}(z) = \left(1 + \frac{z}{k^{1/m}}\right)
  \exp\left(\sum_{p=1}^m \frac{(-z)^p}{p\, k^{p/m}}\right).$ -/
noncomputable def weierstrassElemFactor (m k : ℕ) (z : ℂ) : ℂ :=
  (1 + z / (((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ)) *
    Complex.exp
      (∑ p ∈ Icc 1 m, (-z) ^ p / ((p : ℂ) * (((k : ℝ) ^ ((p : ℝ) / (m : ℝ)) : ℝ) : ℂ)))

/-- The finite-rank canonical Weierstrass product at negative fractional-power nodes $-k^{1/m}$
($k \ge 1$):
$\tilde{f}_m(z) = \prod_{k=1}^\infty W_{m,k}(z)
  = \prod_{j=0}^\infty W_{m,j+1}(z).$ -/
noncomputable def finiteRankWeierstrass (m : ℕ) (z : ℂ) : ℂ :=
  ∏' j : ℕ, weierstrassElemFactor m (j + 1) z

/-- Definitional expansion of `Complex.weierstrassElemFactor`. -/
lemma weierstrassElemFactor_def (m k : ℕ) (z : ℂ) :
    weierstrassElemFactor m k z =
      (1 + z / (((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ)) *
        Complex.exp
          (∑ p ∈ Icc 1 m,
            (-z) ^ p / ((p : ℂ) * (((k : ℝ) ^ ((p : ℝ) / (m : ℝ)) : ℝ) : ℂ))) := rfl

/-- Definitional expansion of `Complex.finiteRankWeierstrass` as an infinite product. -/
lemma finiteRankWeierstrass_def (m : ℕ) (z : ℂ) :
    finiteRankWeierstrass m z = ∏' j : ℕ, weierstrassElemFactor m (j + 1) z := rfl

/-- At $z = 0$, every Weierstrass elementary factor evaluates to $W_{m,k}(0) = 1$. -/
@[simp, grind =]
lemma weierstrassElemFactor_zero_right (m k : ℕ) :
    weierstrassElemFactor m k 0 = 1 := by
  rw [weierstrassElemFactor_def]
  have hsum : ∑ p ∈ Icc 1 m, (-0 : ℂ) ^ p /
      ((p : ℂ) * (((k : ℝ) ^ ((p : ℝ) / (m : ℝ)) : ℝ) : ℂ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    have hp0 : p ≠ 0 := by rw [Finset.mem_Icc] at hp; omega
    simp [zero_pow hp0]
  rw [hsum, zero_div, add_zero, Complex.exp_zero, mul_one]

/-- At $z = 0$, the finite-rank canonical Weierstrass product evaluates to $\tilde{f}_m(0) = 1$. -/
@[simp, grind =]
lemma finiteRankWeierstrass_zero_right (m : ℕ) :
    finiteRankWeierstrass m 0 = 1 := by
  rw [finiteRankWeierstrass_def]
  simp only [weierstrassElemFactor_zero_right, tprod_one]

/-- At $z = 0$, the finite-rank canonical Weierstrass product $\tilde{f}_m(0)$ is nonzero. -/
theorem finiteRankWeierstrass_zero_ne_zero (m : ℕ) :
    finiteRankWeierstrass m 0 ≠ 0 := by
  rw [finiteRankWeierstrass_zero_right]
  exact one_ne_zero

/-- For $k \ge 1$, the Weierstrass elementary factor $W_{m,k}(z)$ vanishes if and only if
$z = -k^{1/m}$. -/
lemma weierstrassElemFactor_eq_zero_iff {m k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    weierstrassElemFactor m k z = 0 ↔ z = -(((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) := by
  rw [weierstrassElemFactor_def, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hr_ne : (((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hk_pos _).ne'
  constructor
  · intro h
    have h1 : z / (((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) = -1 := eq_neg_of_add_eq_zero_right h
    rw [div_eq_iff hr_ne] at h1
    linear_combination h1
  · rintro rfl
    rw [neg_div, div_self hr_ne, add_neg_cancel]

private lemma logTaylor_succ_eq_neg_sum (m : ℕ) (w : ℂ) :
    Complex.logTaylor (m + 1) w = -∑ p ∈ Icc 1 m, (-w) ^ p / (p : ℂ) := by
  induction m with
  | zero => simp [Complex.logTaylor_succ, Complex.logTaylor_zero]
  | succ m ih =>
    rw [Complex.logTaylor_succ, Pi.add_apply, ih, sum_Icc_succ_top (Nat.succ_pos m),
      neg_add, ← sub_eq_add_neg]
    have hterm : (-1 : ℂ) ^ (m + 1 + 1) * w ^ (m + 1) / ((m + 1 : ℕ) : ℂ) =
        -((-w) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) := by
      rw [neg_pow w (m + 1), pow_succ (-1 : ℂ) (m + 1)]
      ring
    rw [hterm]
    rfl

private lemma norm_one_add_mul_exp_sum_sub_one_le (m : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖(1 + w) * Complex.exp (∑ p ∈ Icc 1 m, (-w) ^ p / (p : ℂ)) - 1‖ ≤
      4 * ‖w‖ ^ (m + 1) := by
  have hw_lt : ‖w‖ < 1 := lt_of_le_of_lt hw (by norm_num)
  have h1w_ne : 1 + w ≠ 0 := by
    intro h
    have hnorm : ‖w‖ = 1 := by
      have hw_eq : w = -1 := eq_neg_of_add_eq_zero_right h
      simp [hw_eq]
    linarith
  have hexp : (1 + w) * Complex.exp (∑ p ∈ Icc 1 m, (-w) ^ p / (p : ℂ)) =
      Complex.exp (Complex.log (1 + w) - Complex.logTaylor (m + 1) w) := by
    rw [logTaylor_succ_eq_neg_sum, sub_neg_eq_add, Complex.exp_add, Complex.exp_log h1w_ne]
  rw [hexp]
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlog_le : ‖Complex.log (1 + w) - Complex.logTaylor (m + 1) w‖ ≤ 2 * ‖w‖ ^ (m + 1) := by
    calc ‖Complex.log (1 + w) - Complex.logTaylor (m + 1) w‖
        ≤ ‖w‖ ^ (m + 1) * (1 - ‖w‖)⁻¹ / ((m : ℝ) + 1) :=
          Complex.norm_log_sub_logTaylor_le m hw_lt
      _ ≤ ‖w‖ ^ (m + 1) * (1 - ‖w‖)⁻¹ / 1 := by gcongr
      _ = ‖w‖ ^ (m + 1) * (1 - ‖w‖)⁻¹ := div_one _
      _ ≤ ‖w‖ ^ (m + 1) * 2 := by gcongr
      _ = 2 * ‖w‖ ^ (m + 1) := mul_comm _ _
  have hpow_le : ‖w‖ ^ (m + 1) ≤ 1 / 2 := by
    calc ‖w‖ ^ (m + 1)
        ≤ (1 / 2 : ℝ) ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg w) hw (m + 1)
      _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos m)
      _ = 1 / 2 := pow_one _
  have harg_le_one : ‖Complex.log (1 + w) - Complex.logTaylor (m + 1) w‖ ≤ 1 :=
    le_trans hlog_le (by linarith)
  calc ‖Complex.exp (Complex.log (1 + w) - Complex.logTaylor (m + 1) w) - 1‖
      ≤ 2 * ‖Complex.log (1 + w) - Complex.logTaylor (m + 1) w‖ :=
        Complex.norm_exp_sub_one_le harg_le_one
    _ ≤ 2 * (2 * ‖w‖ ^ (m + 1)) := by gcongr
    _ = 4 * ‖w‖ ^ (m + 1) := by ring

private lemma weierstrassElemFactor_eq_model (m k : ℕ) (z : ℂ) :
    weierstrassElemFactor m k z =
      (1 + z / (((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ)) *
        Complex.exp
          (∑ p ∈ Icc 1 m,
            (-(z / (((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ))) ^ p / (p : ℂ)) := by
  rw [weierstrassElemFactor_def]
  congr 2
  refine sum_congr rfl fun p _ ↦ ?_
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hrpow : ((((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ)) ^ p =
      (((k : ℝ) ^ ((p : ℝ) / (m : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hk_nonneg, one_div_mul_eq_div]
  rw [← neg_div, div_pow, hrpow, div_div, mul_comm]

/-- Uniform tail estimate for $W_{m,k}(z) - 1$ on the closed disk $\|z\| \le R$ whenever
$m \ge 1$, $k \ge 1$, and $(2R)^m \le k$:
$\|W_{m,k}(z) - 1\| \le 4 R^{m+1} k^{-(m+1)/m}$. -/
lemma norm_weierstrassElemFactor_sub_one_le {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k) {R : ℝ}
    (hRk : (2 * R) ^ m ≤ (k : ℝ)) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖weierstrassElemFactor m k z - 1‖ ≤
      4 * R ^ (m + 1) * (k : ℝ) ^ (-((m + 1 : ℝ) / (m : ℝ))) := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_pos : 0 < (k : ℝ) ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos hk_pos _
  have h2R_le : 2 * R ≤ (k : ℝ) ^ (1 / (m : ℝ)) := by
    calc 2 * R = ((2 * R) ^ m) ^ (1 / (m : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hm_pos.ne',
            Real.rpow_one]
      _ ≤ (k : ℝ) ^ (1 / (m : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hRk (by positivity)
  let w : ℂ := z / (((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ)
  have hw_norm : ‖w‖ = ‖z‖ / (k : ℝ) ^ (1 / (m : ℝ)) := by
    rw [norm_div, Complex.norm_of_nonneg hr_pos.le]
  have hw_half : ‖w‖ ≤ 1 / 2 := by
    rw [hw_norm, div_le_iff₀ hr_pos]
    linarith
  rw [weierstrassElemFactor_eq_model m k z]
  calc ‖(1 + w) * Complex.exp (∑ p ∈ Icc 1 m, (-w) ^ p / (p : ℂ)) - 1‖
      ≤ 4 * ‖w‖ ^ (m + 1) := norm_one_add_mul_exp_sum_sub_one_le m hw_half
    _ = 4 * (‖z‖ / (k : ℝ) ^ (1 / (m : ℝ))) ^ (m + 1) := by rw [hw_norm]
    _ ≤ 4 * (R / (k : ℝ) ^ (1 / (m : ℝ))) ^ (m + 1) := by gcongr
    _ = 4 * R ^ (m + 1) / ((k : ℝ) ^ (1 / (m : ℝ))) ^ (m + 1) := by
        rw [div_pow, mul_div_assoc]
    _ = 4 * R ^ (m + 1) * (k : ℝ) ^ (-((m + 1 : ℝ) / (m : ℝ))) := by
        rw [← Real.rpow_natCast ((k : ℝ) ^ (1 / (m : ℝ))), ← Real.rpow_mul hk_pos.le,
          one_div_mul_eq_div, Nat.cast_add, Nat.cast_one, div_eq_mul_inv,
          ← Real.rpow_neg hk_pos.le]

end WeierstrassElementaryFactor

section FiniteRankWeierstrassConvergence

open Finset Filter Set
open scoped Topology

private lemma exists_nonneg_norm_le_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ K, ‖z‖ ≤ R := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right R 0, fun z hz ↦ ?_⟩
  have hzR : dist z 0 ≤ R := Metric.mem_closedBall.mp (hR hz)
  rw [dist_zero_right] at hzR
  exact hzR.trans (le_max_left R 0)

private lemma summable_weierstrass_majorant {m : ℕ} (hm : 0 < m) (C : ℝ) (s : ℕ) :
    Summable (fun j : ℕ ↦ C * ((j + s : ℕ) : ℝ) ^ (-((m + 1 : ℝ) / (m : ℝ)))) := by
  have hexp_lt : -((m + 1 : ℝ) / (m : ℝ)) < -1 := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [neg_lt_neg_iff, one_lt_div hm_pos]
    linarith
  exact ((summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ (-((m + 1 : ℝ) / (m : ℝ)))) s).mpr
    (Real.summable_nat_rpow.mpr hexp_lt)).mul_left C

/-- Every Weierstrass elementary factor $z \mapsto W_{m,k}(z)$ is entire on $\mathbb{C}$. -/
lemma differentiable_weierstrassElemFactor (m k : ℕ) :
    Differentiable ℂ (weierstrassElemFactor m k) := by
  have hfun : weierstrassElemFactor m k = fun z ↦
      (1 + z / (((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ)) *
        Complex.exp
          (∑ p ∈ Icc 1 m, (-z) ^ p / ((p : ℂ) * (((k : ℝ) ^ ((p : ℝ) / (m : ℝ)) : ℝ) : ℂ))) := by
    ext z; exact weierstrassElemFactor_def m k z
  rw [hfun]
  refine Differentiable.mul ?_ (Differentiable.cexp ?_)
  · exact (differentiable_const 1).add (differentiable_id.div_const _)
  · refine Differentiable.fun_sum fun p _ ↦ ?_
    exact ((differentiable_id.neg).pow p).div_const _

/-- For $m \ge 1$, the product $\prod_{j=0}^\infty W_{m,j+1}(z)$ converges uniformly to
$\tilde{f}_m(z)$ on every compact subset $K \subseteq \mathbb{C}$. -/
lemma hasProdUniformlyOn_weierstrassElemFactor_compact {m : ℕ} (hm : 0 < m) {K : Set ℂ}
    (hK : IsCompact K) :
    HasProdUniformlyOn (fun j z ↦ weierstrassElemFactor m (j + 1) z)
      (finiteRankWeierstrass m) K := by
  obtain ⟨R', _, hKR'⟩ := exists_nonneg_norm_le_of_isCompact hK
  have hu := summable_weierstrass_majorant hm (4 * R' ^ (m + 1)) 1
  let f : ℕ → ℂ → ℂ := fun j z ↦ weierstrassElemFactor m (j + 1) z - 1
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * R') ^ m)
  have hbound : ∀ᶠ j in atTop, ∀ z ∈ K,
      ‖f j z‖ ≤ 4 * R' ^ (m + 1) * ((j + 1 : ℕ) : ℝ) ^ (-((m + 1 : ℝ) / (m : ℝ))) := by
    filter_upwards [eventually_ge_atTop N] with j hj z hz
    have hRj : (2 * R') ^ m ≤ ((j + 1 : ℕ) : ℝ) := by
      calc (2 * R') ^ m ≤ (N : ℝ) := hN
        _ ≤ (j : ℝ) := Nat.cast_le.mpr hj
        _ ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact norm_weierstrassElemFactor_sub_one_le hm (Nat.le_add_left 1 j) hRj (hKR' z hz)
  have hcts : ∀ j, ContinuousOn (f j) K := fun j ↦
    ((differentiable_weierstrassElemFactor m (j + 1)).sub
      (differentiable_const 1)).continuous.continuousOn
  have hprod := Summable.hasProdUniformlyOn_nat_one_add hK hu hbound hcts
  have h1 : (fun j z ↦ 1 + f j z) = (fun j z ↦ weierstrassElemFactor m (j + 1) z) := by
    ext j z; simp [f]
  have h2 : (fun z ↦ ∏' i : ℕ, (1 + f i z)) = finiteRankWeierstrass m := by
    ext z; simp [f, finiteRankWeierstrass_def]
  rwa [h1, h2] at hprod

/-- For $m \ge 1$, the product $\prod_{j=0}^\infty W_{m,j+1}(z)$ converges locally uniformly to
$\tilde{f}_m(z)$ on $\mathbb{C}$. -/
lemma hasProdLocallyUniformlyOn_weierstrassElemFactor {m : ℕ} (hm : 0 < m) :
    HasProdLocallyUniformlyOn (fun j z ↦ weierstrassElemFactor m (j + 1) z)
      (finiteRankWeierstrass m) univ := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
  exact hasProdUniformlyOn_weierstrassElemFactor_compact hm hK

/-- For every $m \ge 1$ and $z \in \mathbb{C}$, the Weierstrass elementary factors
$W_{m,j+1}(z)$ are multipliable. -/
theorem multipliable_weierstrassElemFactor {m : ℕ} (hm : 0 < m) (z : ℂ) :
    Multipliable (fun j : ℕ ↦ weierstrassElemFactor m (j + 1) z) :=
  ⟨finiteRankWeierstrass m z,
    (hasProdUniformlyOn_weierstrassElemFactor_compact hm isCompact_singleton).hasProd
      (mem_singleton z)⟩

/-- For every $m \ge 1$ and $z \in \mathbb{C}$, the infinite product of Weierstrass elementary
factors $W_{m,j+1}(z)$ converges to $\tilde{f}_m(z)$. -/
theorem hasProd_weierstrassElemFactor {m : ℕ} (hm : 0 < m) (z : ℂ) :
    HasProd (fun j : ℕ ↦ weierstrassElemFactor m (j + 1) z) (finiteRankWeierstrass m z) :=
  (multipliable_weierstrassElemFactor hm z).hasProd

/-- For every $m \ge 1$ and $z \in \mathbb{C}$, the partial products
$\prod_{k=1}^n W_{m,k}(z)$ converge to $\tilde{f}_m(z)$ as $n \to \infty$. -/
theorem tendsto_prod_weierstrassElemFactor {m : ℕ} (hm : 0 < m) (z : ℂ) :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Icc 1 n, weierstrassElemFactor m k z) atTop
      (𝓝 (finiteRankWeierstrass m z)) := by
  have hrange := ((multipliable_weierstrassElemFactor hm z).hasProd_iff_tendsto_nat).mp
    (hasProd_weierstrassElemFactor hm z)
  refine hrange.congr fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, prod_Icc_succ_top (Nat.succ_pos n), ih]

/-- For every $m \ge 1$, the canonical Weierstrass product $\tilde{f}_m(z)$ is an entire function
on $\mathbb{C}$. -/
theorem differentiable_finiteRankWeierstrass {m : ℕ} (hm : 0 < m) :
    Differentiable ℂ (finiteRankWeierstrass m) := by
  rw [← differentiableOn_univ]
  have hloc :=
    (hasProdLocallyUniformlyOn_weierstrassElemFactor hm).tendstoLocallyUniformlyOn_finsetRange
  refine hloc.differentiableOn (Eventually.of_forall fun n ↦ ?_) isOpen_univ
  refine Differentiable.differentiableOn ?_
  exact Differentiable.fun_finsetProd fun j _ ↦ differentiable_weierstrassElemFactor m (j + 1)

/-- For every $m \ge 1$ and $z \in \mathbb{C}$, $\tilde{f}_m(z) = 0$ if and only if
$z = -k^{1/m}$ for some integer $k \ge 1$. -/
theorem finiteRankWeierstrass_eq_zero_iff {m : ℕ} (hm : 0 < m) (z : ℂ) :
    finiteRankWeierstrass m z = 0 ↔
      ∃ k : ℕ, 1 ≤ k ∧ z = -(((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) := by
  constructor
  · intro hz0
    by_contra! hne
    have hfactor_ne : ∀ j : ℕ, weierstrassElemFactor m (j + 1) z ≠ 0 := by
      intro j hj0
      rw [weierstrassElemFactor_eq_zero_iff (Nat.le_add_left 1 j)] at hj0
      exact hne (j + 1) (Nat.le_add_left 1 j) hj0
    let R : ℝ := ‖z‖
    obtain ⟨N, hN⟩ := exists_nat_ge ((2 * R) ^ m)
    let g : ℕ → ℂ := fun i ↦ weierstrassElemFactor m (i + N + 1) z - 1
    have hg_sum : Summable (fun i : ℕ ↦ ‖g i‖) := by
      have hdom := summable_weierstrass_majorant hm (4 * R ^ (m + 1)) (N + 1)
      refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
      have hRi : (2 * R) ^ m ≤ ((i + N + 1 : ℕ) : ℝ) := by
        calc (2 * R) ^ m ≤ (N : ℝ) := hN
          _ ≤ ((i + N + 1 : ℕ) : ℝ) := by push_cast; linarith
      simpa only [g, Nat.add_assoc] using
        norm_weierstrassElemFactor_sub_one_le hm (by omega) hRi le_rfl
    have h1g : (fun i : ℕ ↦ 1 + g i) = (fun i : ℕ ↦ weierstrassElemFactor m (i + N + 1) z) := by
      ext i; simp [g]
    have htail_ne : ∏' i : ℕ, weierstrassElemFactor m (i + N + 1) z ≠ 0 := by
      rw [← h1g]
      exact tprod_one_add_ne_zero_of_summable
        (fun i ↦ by rw [congr_fun h1g i]; exact hfactor_ne (i + N)) hg_sum
    have hsplit : (∏ j ∈ range N, weierstrassElemFactor m (j + 1) z) *
        (∏' i : ℕ, weierstrassElemFactor m (i + N + 1) z) = finiteRankWeierstrass m z := by
      have hmul : Multipliable (fun i : ℕ ↦ weierstrassElemFactor m (i + N + 1) z) := by
        rw [← h1g]
        exact multipliable_one_add_of_summable hg_sum
      rw [finiteRankWeierstrass_def]
      exact Multipliable.prod_mul_tprod_nat_mul'
        (f := fun j ↦ weierstrassElemFactor m (j + 1) z) (k := N)
        (by simpa only [Nat.add_right_comm] using hmul)
    have hfin_ne : ∏ j ∈ range N, weierstrassElemFactor m (j + 1) z ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hfactor_ne j
    exact mul_ne_zero hfin_ne htail_ne (hsplit.trans hz0)
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm 1 j]
    let z0 : ℂ := -((((j + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ)
    have hj0 : weierstrassElemFactor m (j + 1) z0 = 0 :=
      (weierstrassElemFactor_eq_zero_iff (Nat.le_add_left 1 j) z0).mpr rfl
    have hprod := tendsto_prod_weierstrassElemFactor hm z0
    have hev0 : ∀ᶠ n : ℕ in atTop, ∏ i ∈ Icc 1 n, weierstrassElemFactor m i z0 = 0 := by
      filter_upwards [eventually_ge_atTop (j + 1)] with n hn
      exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 j, hn⟩) hj0
    exact tendsto_nhds_unique hprod (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))

/-- For every $m \ge 1$, the canonical Weierstrass product $\tilde{f}_m$ vanishes at $z = -1$
(the $k = 1$ node $-1^{1/m} = -1$). -/
theorem finiteRankWeierstrass_neg_one {m : ℕ} (hm : 1 ≤ m) :
    finiteRankWeierstrass m (-1) = 0 := by
  rw [finiteRankWeierstrass_eq_zero_iff hm]
  exact ⟨1, le_rfl, by simp⟩

end FiniteRankWeierstrassConvergence

/-! ### Roots of $-1$ and Dirichlet-Node Product Decompositions -/

section RootOfMinusOneDecomposition

open Finset Polynomial

/-- For $m_1, l \in \mathbb{N}$, the $l$-th complex $m_1$-th root of $-1$ is
$\alpha_l(m_1) = \exp\left(\frac{(2l - 1)\pi i}{m_1}\right)
  = \exp\left(\frac{(2(l : \mathbb{C}) - 1)\,\pi i}{m_1}\right).$ -/
noncomputable def negOneRoot (m₁ l : ℕ) : ℂ :=
  Complex.exp (((2 * (l : ℂ) - 1) * Real.pi * Complex.I) / (m₁ : ℂ))

/-- For $q \in \mathbb{R}$ and $z \in \mathbb{C}$, the Dirichlet-node Weierstrass product is
$F_q(z) = \prod_{k=1}^\infty \left(1 + \frac{z}{k^q}\right)
  = \prod_{j=0}^\infty \left(1 + \frac{z}{(j + 1)^q}\right).$ -/
noncomputable def weierstrassPowerProduct (q : ℝ) (z : ℂ) : ℂ :=
  ∏' j : ℕ, (1 + z / ((((j + 1 : ℕ) : ℝ) ^ q : ℝ) : ℂ))

/-- Definitional expansion of `Complex.negOneRoot`. -/
lemma negOneRoot_def (m₁ l : ℕ) :
    negOneRoot m₁ l =
      Complex.exp (((2 * (l : ℂ) - 1) * Real.pi * Complex.I) / (m₁ : ℂ)) := rfl

/-- Definitional expansion of `Complex.weierstrassPowerProduct` as an infinite product. -/
lemma weierstrassPowerProduct_def (q : ℝ) (z : ℂ) :
    weierstrassPowerProduct q z =
      ∏' j : ℕ, (1 + z / ((((j + 1 : ℕ) : ℝ) ^ q : ℝ) : ℂ)) := rfl

/-- At $z = 0$, the Dirichlet-node Weierstrass product evaluates to $F_q(0) = 1$. -/
@[simp, grind =]
lemma weierstrassPowerProduct_zero_right (q : ℝ) :
    weierstrassPowerProduct q 0 = 1 := by
  rw [weierstrassPowerProduct_def]
  simp

/-- Index-shifted formula $\alpha_{j+1}(m_1) = \exp(((2j + 1)\pi i) / m_1)$. -/
lemma negOneRoot_succ (m₁ j : ℕ) :
    negOneRoot m₁ (j + 1) =
      Complex.exp (((2 * (j : ℂ) + 1) * Real.pi * Complex.I) / (m₁ : ℂ)) := by
  rw [negOneRoot_def]
  congr 1
  push_cast
  ring

/-- Every $\alpha_l(m_1)$ ($m_1 \ge 1, l \in \mathbb{N}$) is an $m_1$-th root of $-1$:
$(\alpha_l(m_1))^{m_1} = -1$. -/
theorem negOneRoot_pow_eq_neg_one {m₁ : ℕ} (hm₁ : 0 < m₁) (l : ℕ) :
    negOneRoot m₁ l ^ m₁ = -1 := by
  rw [negOneRoot_def, ← exp_natCast_mul]
  have hm_ne : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm₁.ne'
  have hexp : (m₁ : ℂ) * (((2 * (l : ℂ) - 1) * Real.pi * Complex.I) / (m₁ : ℂ)) =
      (l : ℂ) * (2 * Real.pi * Complex.I) - Real.pi * Complex.I := by
    field_simp [hm_ne]
  rw [hexp, Complex.exp_sub, exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow,
    Complex.exp_pi_mul_I, div_neg, div_one]

private lemma prod_Icc_succ_eq_prod_range {M : Type*} [CommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∏ l ∈ Icc 1 n, g l = ∏ j ∈ range n, g (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_Icc_succ_top (Nat.succ_pos n), prod_range_succ, ih]

private lemma sum_Icc_succ_eq_sum_range {A : Type*} [AddCommMonoid A] (n : ℕ) (g : ℕ → A) :
    ∑ l ∈ Icc 1 n, g l = ∑ j ∈ range n, g (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (Nat.succ_pos n), sum_range_succ, ih]

/-- For every $m_1 \ge 1$ and $w \in \mathbb{C}$, the linear factors at $\alpha_l(m_1)$ satisfy
$\prod_{l=1}^{m_1} (1 - \alpha_l(m_1) w) = 1 + w^{m_1}$. -/
theorem prod_one_sub_negOneRoot_mul {m₁ : ℕ} (hm₁ : 0 < m₁) (w : ℂ) :
    ∏ l ∈ Icc 1 m₁, (1 - negOneRoot m₁ l * w) = 1 + w ^ m₁ := by
  rw [prod_Icc_succ_eq_prod_range]
  let α : ℂ := Complex.exp (Real.pi * Complex.I / (m₁ : ℂ))
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m₁ : ℂ))
  have hζ : IsPrimitiveRoot ζ m₁ := Complex.isPrimitiveRoot_exp m₁ hm₁.ne'
  have hm_ne : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm₁.ne'
  have hα : α ^ m₁ = -1 := by
    rw [← exp_natCast_mul]
    have hexp : (m₁ : ℂ) * (Real.pi * Complex.I / (m₁ : ℂ)) = Real.pi * Complex.I := by
      field_simp [hm_ne]
    rw [hexp, Complex.exp_pi_mul_I]
  have hpoly := X_pow_sub_C_eq_prod hζ hm₁ hα
  by_cases hw : w = 0
  · subst hw
    simp [zero_pow hm₁.ne']
  · have heval := congr_arg (Polynomial.eval w⁻¹) hpoly
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at heval
    have hmul : w ^ m₁ * (w⁻¹ ^ m₁ - -1) = 1 + w ^ m₁ := by
      rw [inv_pow, mul_sub, mul_inv_cancel₀ (pow_ne_zero m₁ hw)]
      ring
    have hpow : w ^ m₁ = ∏ _ ∈ range m₁, w := by
      rw [prod_const, card_range]
    rw [← hmul, heval, hpow, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    have hj : ζ ^ j * α = negOneRoot m₁ (j + 1) := by
      rw [negOneRoot_succ]
      simp only [ζ, α, ← exp_natCast_mul, ← Complex.exp_add]
      congr 1
      field_simp [hm_ne]
    rw [hj, mul_sub, mul_inv_cancel₀ hw]
    ring

/-- Power-sum orthogonality of $m_1$-th roots of $-1$: for every $1 \le p < m_1$,
$\sum_{l=1}^{m_1} (\alpha_l(m_1))^p = 0$. -/
theorem sum_negOneRoot_pow_eq_zero {m₁ p : ℕ} (hp_pos : 1 ≤ p) (hp_lt : p < m₁) :
    ∑ l ∈ Icc 1 m₁, negOneRoot m₁ l ^ p = 0 := by
  have hm₁ : 0 < m₁ := by omega
  rw [sum_Icc_succ_eq_sum_range]
  let αp : ℂ := Complex.exp ((p : ℂ) * Real.pi * Complex.I / (m₁ : ℂ))
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m₁ : ℂ))
  have hζ : IsPrimitiveRoot ζ m₁ := Complex.isPrimitiveRoot_exp m₁ hm₁.ne'
  have hm_ne : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm₁.ne'
  have hrew : ∑ j ∈ range m₁, negOneRoot m₁ (j + 1) ^ p =
      αp * ∑ j ∈ range m₁, (ζ ^ p) ^ j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [negOneRoot_succ]
    simp only [αp, ζ, ← exp_natCast_mul, ← Complex.exp_add]
    congr 1
    field_simp [hm_ne]
    ring
  have hζp_ne : ζ ^ p ≠ 1 :=
    ((IsPrimitiveRoot.iff hm₁).mp hζ).2 p (by omega) hp_lt
  have hζp_pow : (ζ ^ p) ^ m₁ = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [hrew, geom_sum_eq hζp_ne, hζp_pow, sub_self, zero_div, mul_zero]

/-- Complex conjugation pairs the $m_1$-th roots of $-1$ via
$\overline{\alpha_l(m_1)} = \alpha_{m_1 + 1 - l}(m_1)$ for $1 \le l \le m_1$. -/
theorem conj_negOneRoot {m₁ l : ℕ} (hl1 : 1 ≤ l) (hl : l ≤ m₁) :
    starRingEnd ℂ (negOneRoot m₁ l) = negOneRoot m₁ (m₁ + 1 - l) := by
  rw [negOneRoot_def, negOneRoot_def, ← Complex.exp_conj]
  have hm0 : m₁ ≠ 0 := by omega
  have hm_ne : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hexp : starRingEnd ℂ (((2 * (l : ℂ) - 1) * Real.pi * Complex.I) / (m₁ : ℂ)) =
      (((2 * ((m₁ + 1 - l : ℕ) : ℂ) - 1) * Real.pi * Complex.I) / (m₁ : ℂ)) -
        2 * Real.pi * Complex.I := by
    rw [Nat.cast_sub (by omega : l ≤ m₁ + 1), Nat.cast_add, Nat.cast_one]
    simp only [map_div₀, map_mul, map_sub, map_ofNat, map_natCast, map_one,
      Complex.conj_ofReal, Complex.conj_I]
    field_simp [hm_ne]
    ring
  rw [hexp, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- For odd degree $2m + 1$, the middle root $\alpha_{m+1}(2m + 1)$ equals $-1$. -/
@[simp, grind =]
theorem negOneRoot_mid_odd (m : ℕ) :
    negOneRoot (2 * m + 1) (m + 1) = -1 := by
  rw [negOneRoot_def]
  have hne : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ((2 * ((m + 1 : ℕ) : ℂ) - 1) * Real.pi * Complex.I) / ((2 * m + 1 : ℕ) : ℂ) =
      Real.pi * Complex.I := by
    rw [div_eq_iff hne]
    push_cast
    ring
  rw [hexp, Complex.exp_pi_mul_I]

end RootOfMinusOneDecomposition

section WeierstrassPowerProductDecomposition

open Finset Filter Set
open scoped Topology

private lemma summable_powerProduct_majorant {q : ℝ} (hq : 1 < q) (C : ℝ) :
    Summable (fun j : ℕ ↦ C * ((j + 1 : ℕ) : ℝ) ^ (-q)) :=
  ((summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ (-q)) 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith))).mul_left C

/-- For $q > 1$, the product $\prod_{j=0}^\infty (1 + z (j + 1)^{-q})$ converges uniformly to
$F_q(z)$ on every compact subset $K \subseteq \mathbb{C}$. -/
lemma hasProdUniformlyOn_weierstrassPowerProduct_compact {q : ℝ} (hq : 1 < q) {K : Set ℂ}
    (hK : IsCompact K) :
    HasProdUniformlyOn (fun j z ↦ 1 + z / ((((j + 1 : ℕ) : ℝ) ^ q : ℝ) : ℂ))
      (weierstrassPowerProduct q) K := by
  obtain ⟨R', _, hKR'⟩ := exists_nonneg_norm_le_of_isCompact hK
  have hu := summable_powerProduct_majorant hq R'
  let f : ℕ → ℂ → ℂ := fun j z ↦ z / ((((j + 1 : ℕ) : ℝ) ^ q : ℝ) : ℂ)
  have hbound : ∀ᶠ j in atTop, ∀ z ∈ K, ‖f j z‖ ≤ R' * ((j + 1 : ℕ) : ℝ) ^ (-q) := by
    refine Eventually.of_forall fun j z hz ↦ ?_
    have hj_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have hr_pos : 0 < ((j + 1 : ℕ) : ℝ) ^ q := Real.rpow_pos_of_pos hj_pos q
    dsimp [f]
    rw [norm_div, Complex.norm_of_nonneg hr_pos.le, div_eq_mul_inv, ← Real.rpow_neg hj_pos.le]
    gcongr
    exact hKR' z hz
  have hcts : ∀ j, ContinuousOn (f j) K := fun j ↦
    (differentiable_id.div_const _).continuous.continuousOn
  exact Summable.hasProdUniformlyOn_nat_one_add hK hu hbound hcts

/-- For $q > 1$, the product $\prod_{j=0}^\infty (1 + z (j + 1)^{-q})$ converges locally uniformly
to $F_q(z)$ on $\mathbb{C}$. -/
lemma hasProdLocallyUniformlyOn_weierstrassPowerProduct {q : ℝ} (hq : 1 < q) :
    HasProdLocallyUniformlyOn (fun j z ↦ 1 + z / ((((j + 1 : ℕ) : ℝ) ^ q : ℝ) : ℂ))
      (weierstrassPowerProduct q) univ := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
  exact hasProdUniformlyOn_weierstrassPowerProduct_compact hq hK

/-- For $q > 1$ and $z \in \mathbb{C}$, the factors $1 + z (j + 1)^{-q}$ are multipliable. -/
theorem multipliable_weierstrassPowerProduct {q : ℝ} (hq : 1 < q) (z : ℂ) :
    Multipliable (fun j : ℕ ↦ 1 + z / ((((j + 1 : ℕ) : ℝ) ^ q : ℝ) : ℂ)) :=
  ⟨weierstrassPowerProduct q z,
    (hasProdUniformlyOn_weierstrassPowerProduct_compact hq isCompact_singleton).hasProd
      (mem_singleton z)⟩

/-- For $q > 1$ and $z \in \mathbb{C}$, the infinite product
$\prod_{j=0}^\infty (1 + z (j + 1)^{-q})$ converges to $F_q(z)$. -/
theorem hasProd_weierstrassPowerProduct {q : ℝ} (hq : 1 < q) (z : ℂ) :
    HasProd (fun j : ℕ ↦ 1 + z / ((((j + 1 : ℕ) : ℝ) ^ q : ℝ) : ℂ))
      (weierstrassPowerProduct q z) :=
  (multipliable_weierstrassPowerProduct hq z).hasProd

/-- For $q > 1$ and $z \in \mathbb{C}$, the partial products $\prod_{k=1}^n (1 + z k^{-q})$
converge to $F_q(z)$ as $n \to \infty$. -/
theorem tendsto_prod_weierstrassPowerProduct {q : ℝ} (hq : 1 < q) (z : ℂ) :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Icc 1 n, (1 + z / (((k : ℝ) ^ q : ℝ) : ℂ))) atTop
      (𝓝 (weierstrassPowerProduct q z)) := by
  have hrange := ((multipliable_weierstrassPowerProduct hq z).hasProd_iff_tendsto_nat).mp
    (hasProd_weierstrassPowerProduct hq z)
  refine hrange.congr fun n ↦ ?_
  exact (prod_Icc_succ_eq_prod_range n fun k ↦ 1 + z / (((k : ℝ) ^ q : ℝ) : ℂ)).symm

/-- For every $q > 1$, $F_q(z) = \prod_{k=1}^\infty (1 + z k^{-q})$ is an entire function on
$\mathbb{C}$. -/
theorem differentiable_weierstrassPowerProduct {q : ℝ} (hq : 1 < q) :
    Differentiable ℂ (weierstrassPowerProduct q) := by
  rw [← differentiableOn_univ]
  have hloc :=
    (hasProdLocallyUniformlyOn_weierstrassPowerProduct hq).tendstoLocallyUniformlyOn_finsetRange
  refine hloc.differentiableOn (Eventually.of_forall fun n ↦ ?_) isOpen_univ
  refine Differentiable.differentiableOn ?_
  exact Differentiable.fun_finsetProd fun j _ ↦
    (differentiable_const 1).add (differentiable_id.div_const _)

/-- For $q > 1$ and $z \in \mathbb{C}$, $F_q(z) = 0$ if and only if $z = -k^q$ for some integer
$k \ge 1$. -/
theorem weierstrassPowerProduct_eq_zero_iff {q : ℝ} (hq : 1 < q) (z : ℂ) :
    weierstrassPowerProduct q z = 0 ↔
      ∃ k : ℕ, 1 ≤ k ∧ z = -(((k : ℝ) ^ q : ℝ) : ℂ) := by
  have hsum : Summable (fun j : ℕ ↦ ‖z / ((((j + 1 : ℕ) : ℝ) ^ q : ℝ) : ℂ)‖) := by
    refine (summable_powerProduct_majorant hq ‖z‖).congr fun j ↦ ?_
    have hj_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have hr_pos : 0 < ((j + 1 : ℕ) : ℝ) ^ q := Real.rpow_pos_of_pos hj_pos q
    rw [norm_div, Complex.norm_of_nonneg hr_pos.le, div_eq_mul_inv, ← Real.rpow_neg hj_pos.le]
  constructor
  · intro hz0
    rw [weierstrassPowerProduct_def] at hz0
    by_contra! hne
    have hne_term : ∀ j : ℕ, 1 + z / ((((j + 1 : ℕ) : ℝ) ^ q : ℝ) : ℂ) ≠ 0 := by
      intro j hj0
      have hj_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
      have hr_ne : ((((j + 1 : ℕ) : ℝ) ^ q : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hj_pos q).ne'
      have h1 : z / ((((j + 1 : ℕ) : ℝ) ^ q : ℝ) : ℂ) = -1 := eq_neg_of_add_eq_zero_right hj0
      rw [div_eq_iff hr_ne] at h1
      exact hne (j + 1) (Nat.le_add_left 1 j) (by linear_combination h1)
    exact tprod_one_add_ne_zero_of_summable hne_term hsum hz0
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm 1 j]
    let z0 : ℂ := -((((j + 1 : ℕ) : ℝ) ^ q : ℝ) : ℂ)
    have hj_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have hr_ne : ((((j + 1 : ℕ) : ℝ) ^ q : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hj_pos q).ne'
    have hj0 : 1 + z0 / ((((j + 1 : ℕ) : ℝ) ^ q : ℝ) : ℂ) = 0 := by
      dsimp [z0]
      rw [neg_div, div_self hr_ne, add_neg_cancel]
    have hprod := tendsto_prod_weierstrassPowerProduct hq z0
    have hev0 : ∀ᶠ n : ℕ in atTop, ∏ i ∈ Icc 1 n, (1 + z0 / (((i : ℝ) ^ q : ℝ) : ℂ)) = 0 := by
      filter_upwards [eventually_ge_atTop (j + 1)] with n hn
      exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 j, hn⟩) hj0
    exact tendsto_nhds_unique hprod (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))

/-- Finite-factor cancellation identity: for $m_1 > m_2 \ge 1$ and $k \in \mathbb{N}$,
$\prod_{l=1}^{m_1} W_{m_2,k}(-\alpha_l(m_1)) = 1 + k^{-m_1/m_2}$. -/
lemma prod_weierstrassElemFactor_neg_negOneRoot {m₁ m₂ : ℕ} (k : ℕ) (hm₂ : 0 < m₂)
    (hm : m₂ < m₁) :
    ∏ l ∈ Icc 1 m₁, weierstrassElemFactor m₂ k (-negOneRoot m₁ l) =
      1 + 1 / (((k : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ)) : ℝ) : ℂ) := by
  have hm₁ : 0 < m₁ := lt_trans hm₂ hm
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hfactor : ∀ l ∈ Finset.Icc 1 m₁, weierstrassElemFactor m₂ k (-negOneRoot m₁ l) =
      (1 - negOneRoot m₁ l * (1 / (((k : ℝ) ^ (1 / (m₂ : ℝ)) : ℝ) : ℂ))) *
        Complex.exp (∑ p ∈ Icc 1 m₂,
          negOneRoot m₁ l ^ p /
            ((p : ℂ) * (((k : ℝ) ^ ((p : ℝ) / (m₂ : ℝ)) : ℝ) : ℂ))) := by
    intro l _
    rw [weierstrassElemFactor_def]
    congr 1
    · ring
    · congr 1
      refine sum_congr rfl fun p _ ↦ ?_
      rw [neg_neg]
  rw [prod_congr rfl hfactor, prod_mul_distrib, ← Complex.exp_sum]
  have hexp_zero : ∑ l ∈ Icc 1 m₁, ∑ p ∈ Icc 1 m₂,
      negOneRoot m₁ l ^ p /
        ((p : ℂ) * (((k : ℝ) ^ ((p : ℝ) / (m₂ : ℝ)) : ℝ) : ℂ)) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_Icc] at hp
    rw [← sum_div, sum_negOneRoot_pow_eq_zero hp.1 (lt_of_le_of_lt hp.2 hm), zero_div]
  rw [hexp_zero, Complex.exp_zero, mul_one, prod_one_sub_negOneRoot_mul hm₁, one_div_pow]
  congr 2
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hk_nonneg, one_div_mul_eq_div]

/-- Root-of-$(-1)$ product decomposition for rational-exponent Dirichlet products: for all
integers $m_1 > m_2 \ge 1$,
$\prod_{k=1}^\infty \left(1 + \frac{1}{k^{m_1 / m_2}}\right)
  = \prod_{l=1}^{m_1} \tilde{f}_{m_2}(-\alpha_l(m_1)).$ -/
theorem weierstrassPowerProduct_one_eq_prod_finiteRankWeierstrass {m₁ m₂ : ℕ}
    (hm₂ : 0 < m₂) (hm : m₂ < m₁) :
    weierstrassPowerProduct ((m₁ : ℝ) / (m₂ : ℝ)) 1 =
      ∏ l ∈ Icc 1 m₁, finiteRankWeierstrass m₂ (-negOneRoot m₁ l) := by
  have hq : 1 < (m₁ : ℝ) / (m₂ : ℝ) :=
    (one_lt_div (Nat.cast_pos.mpr hm₂)).mpr (Nat.cast_lt.mpr hm)
  have hlhs := tendsto_prod_weierstrassPowerProduct hq 1
  have hrhs : Tendsto
      (fun n : ℕ ↦ ∏ l ∈ Icc 1 m₁, ∏ k ∈ Icc 1 n, weierstrassElemFactor m₂ k (-negOneRoot m₁ l))
      atTop (𝓝 (∏ l ∈ Icc 1 m₁, finiteRankWeierstrass m₂ (-negOneRoot m₁ l))) :=
    tendsto_finsetProd (Icc 1 m₁) fun l _ ↦
      tendsto_prod_weierstrassElemFactor hm₂ (-negOneRoot m₁ l)
  refine tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ ?_)
  rw [Finset.prod_comm]
  exact prod_congr rfl fun k _ ↦ prod_weierstrassElemFactor_neg_negOneRoot k hm₂ hm

/-- Infinite product decomposition over roots of $-1$ before introducing exponential convergence
factors: for all integers $m_1 > m_2 \ge 1$,
$F_{m_1/m_2}(1) = \prod_{j=0}^\infty \prod_{l=1}^{m_1}
  \left(1 - \frac{\alpha_l(m_1)}{(j + 1)^{1/m_2}}\right).$ -/
theorem weierstrassPowerProduct_one_eq_tprod_prod_negOneRoot {m₁ m₂ : ℕ}
    (hm₂ : 0 < m₂) (hm : m₂ < m₁) :
    weierstrassPowerProduct ((m₁ : ℝ) / (m₂ : ℝ)) 1 =
      ∏' j : ℕ, ∏ l ∈ Icc 1 m₁,
        (1 - negOneRoot m₁ l / ((((j + 1 : ℕ) : ℝ) ^ (1 / (m₂ : ℝ)) : ℝ) : ℂ)) := by
  have hm₁ : 0 < m₁ := lt_trans hm₂ hm
  have hq : 1 < (m₁ : ℝ) / (m₂ : ℝ) :=
    (one_lt_div (Nat.cast_pos.mpr hm₂)).mpr (Nat.cast_lt.mpr hm)
  have hfun : (fun j : ℕ ↦ ∏ l ∈ Icc 1 m₁,
      (1 - negOneRoot m₁ l / ((((j + 1 : ℕ) : ℝ) ^ (1 / (m₂ : ℝ)) : ℝ) : ℂ))) =
      fun j : ℕ ↦ 1 + 1 / ((((j + 1 : ℕ) : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ)) : ℝ) : ℂ) := by
    ext j
    have hj_nonneg : (0 : ℝ) ≤ (j + 1 : ℕ) := Nat.cast_nonneg _
    have hrew : ∏ l ∈ Icc 1 m₁,
        (1 - negOneRoot m₁ l / ((((j + 1 : ℕ) : ℝ) ^ (1 / (m₂ : ℝ)) : ℝ) : ℂ)) =
        ∏ l ∈ Icc 1 m₁,
          (1 - negOneRoot m₁ l * (1 / ((((j + 1 : ℕ) : ℝ) ^ (1 / (m₂ : ℝ)) : ℝ) : ℂ))) := by
      refine prod_congr rfl fun l _ ↦ ?_
      ring
    rw [hrew, prod_one_sub_negOneRoot_mul hm₁, one_div_pow, ← Complex.ofReal_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul hj_nonneg, one_div_mul_eq_div]
  have hhas : HasProd
      (fun j : ℕ ↦ ∏ l ∈ Icc 1 m₁,
        (1 - negOneRoot m₁ l / ((((j + 1 : ℕ) : ℝ) ^ (1 / (m₂ : ℝ)) : ℝ) : ℂ)))
      (weierstrassPowerProduct ((m₁ : ℝ) / (m₂ : ℝ)) 1) :=
    hfun ▸ hasProd_weierstrassPowerProduct hq 1
  exact hhas.tprod_eq.symm

end WeierstrassPowerProductDecomposition

end Complex
