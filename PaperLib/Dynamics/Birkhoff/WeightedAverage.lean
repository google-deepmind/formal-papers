module

public import PaperLib.Dynamics.Circle.MapLift
public import PaperLib.Dynamics.Torus.SkewShift
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.PSeries

/-!
# Exponentially Weighted Birkhoff Averages and Super-Polynomial Convergence

Smooth compactly supported exponential bump weights (`Dynamics.birkhoffBumpWeight`), normalized
discrete bump weights (`Dynamics.birkhoffWeightSum`, `Dynamics.birkhoffNormWeight`), the
exponentially weighted Birkhoff operator (`Dynamics.expWeightedBirkhoffAvg`), universal
$O_M(B N^{-M})$ iterated-coboundary bounds on arbitrary real normed spaces, and Das–Sander–Yorke
super-polynomial $O_M(N^{-M})$ convergence along Diophantine quasiperiodic rotations and smoothly
conjugate circle maps, paired with rational breakdown at $\rho = 1/2$ vs. $\rho = \sqrt{2} - 1$.

## Main declarations

- `Dynamics.birkhoffBumpWeight`, `Dynamics.support_birkhoffBumpWeight`,
  `Dynamics.hasCompactSupport_birkhoffBumpWeight`, `Dynamics.contDiff_birkhoffBumpWeight`,
  `Dynamics.exists_bound_iteratedDeriv_birkhoffBumpWeight`, `Dynamics.birkhoffWeightSum`,
  `Dynamics.birkhoffWeightSum_pos`, `Dynamics.exists_mul_le_birkhoffWeightSum`,
  `Dynamics.birkhoffNormWeight`, `Dynamics.sum_birkhoffNormWeight_eq_one`
- `Dynamics.expWeightedBirkhoffAvg`, `Function.Semiconj.expWeightedBirkhoffAvg_eq`,
  `Dynamics.koopmanDiff`, `Dynamics.birkhoffCoboundaryConst`,
  `Dynamics.norm_expWeightedBirkhoffAvg_sub_le_birkhoffCoboundaryConst`,
  `Dynamics.norm_expWeightedBirkhoffAvg_sub_le_of_iterated_koopmanDiff`
- `Dynamics.norm_expWeightedBirkhoffAvg_periodic_complex_sub_integral_le`,
  `Dynamics.norm_expWeightedBirkhoffAvg_periodic_real_sub_integral_le`,
  `Dynamics.norm_expWeightedBirkhoffAvg_periodic_prod_sub_integral_le`,
  `Dynamics.norm_expWeightedBirkhoffAvg_periodic_sub_integral_le`,
  `Dynamics.tendsto_expWeightedBirkhoffAvg_periodic`,
  `Dynamics.norm_expWeightedBirkhoffAvg_circleRotation_sub_integral_le`,
  `Dynamics.tendsto_expWeightedBirkhoffAvg_circleRotation`,
  `Dynamics.norm_expWeightedBirkhoffAvg_semiconj_circleRotation_sub_integral_le`,
  `Dynamics.tendsto_expWeightedBirkhoffAvg_semiconj_circleRotation`
- `Dynamics.integral_cos_four_pi_zero_one`, `Dynamics.expWeightedBirkhoffAvg_half_cos_four_pi`,
  `Dynamics.not_tendsto_expWeightedBirkhoffAvg_half_cos_four_pi`,
  `Dynamics.exists_bound_expWeightedBirkhoffAvg_sqrt_two_sub_one_cos_four_pi`

## References

* David Blessing, J. D. Mireles James, *Weighted Birkhoff Averages and the Parameterization
  Method*, arXiv:2306.16597 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace Dynamics

/-! ### 1. Smooth Compactly Supported Exponential Bump Weight -/

/-- Smooth compactly supported exponential bump weight $w(t) = \mathrm{expNegInvGlue}(t(1 - t))$
on $\mathbb{R}$, equal to $\exp(-1/(t(1 - t)))$ on $(0, 1)$ and $0$ outside $(0, 1)$. -/
noncomputable def birkhoffBumpWeight (t : ℝ) : ℝ := expNegInvGlue (t * (1 - t))

/-- Definitional unfolding of `Dynamics.birkhoffBumpWeight`. -/
theorem birkhoffBumpWeight_def (t : ℝ) : birkhoffBumpWeight t = expNegInvGlue (t * (1 - t)) := rfl

/-- On $(0, 1)$, `birkhoffBumpWeight t` equals $\exp(-1 / (t(1 - t)))$. -/
theorem birkhoffBumpWeight_eq_exp_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    birkhoffBumpWeight t = Real.exp (-1 / (t * (1 - t))) := by
  have hpos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  simp only [birkhoffBumpWeight_def, expNegInvGlue, not_le.mpr hpos, ↓reduceIte, neg_div, one_div]

/-- `birkhoffBumpWeight` vanishes for $t \le 0$. -/
theorem birkhoffBumpWeight_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : birkhoffBumpWeight t = 0 :=
  expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ht (by linarith))

/-- `birkhoffBumpWeight` vanishes for $1 \le t$. -/
theorem birkhoffBumpWeight_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : birkhoffBumpWeight t = 0 :=
  expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr ht))

/-- Evaluation of `birkhoffBumpWeight` at $0$. -/
@[simp, grind =] theorem birkhoffBumpWeight_zero : birkhoffBumpWeight 0 = 0 :=
  birkhoffBumpWeight_eq_zero_of_nonpos le_rfl

/-- Evaluation of `birkhoffBumpWeight` at $1$. -/
@[simp, grind =] theorem birkhoffBumpWeight_one : birkhoffBumpWeight 1 = 0 :=
  birkhoffBumpWeight_eq_zero_of_one_le le_rfl

/-- `birkhoffBumpWeight t` is strictly positive if and only if $0 < t < 1$. -/
theorem birkhoffBumpWeight_pos_iff {t : ℝ} : 0 < birkhoffBumpWeight t ↔ 0 < t ∧ t < 1 :=
  ⟨fun h ↦ ⟨not_le.mp fun ht ↦ h.ne' (birkhoffBumpWeight_eq_zero_of_nonpos ht),
    not_le.mp fun ht ↦ h.ne' (birkhoffBumpWeight_eq_zero_of_one_le ht)⟩,
    fun ⟨h0, h1⟩ ↦ expNegInvGlue.pos_of_pos (mul_pos h0 (sub_pos.mpr h1))⟩

/-- `birkhoffBumpWeight t` vanishes if and only if $t \le 0$ or $1 \le t$. -/
theorem birkhoffBumpWeight_eq_zero_iff {t : ℝ} : birkhoffBumpWeight t = 0 ↔ t ≤ 0 ∨ 1 ≤ t := by
  rw [birkhoffBumpWeight_def, expNegInvGlue.zero_iff_nonpos]
  refine ⟨fun h ↦ by by_contra! hc; linarith [mul_pos hc.1 (sub_pos.mpr hc.2)], ?_⟩
  rintro (ht | ht)
  · exact mul_nonpos_of_nonpos_of_nonneg ht (by linarith)
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr ht)

/-- `birkhoffBumpWeight` is nonnegative everywhere on $\mathbb{R}$. -/
theorem birkhoffBumpWeight_nonneg (t : ℝ) : 0 ≤ birkhoffBumpWeight t := expNegInvGlue.nonneg _

/-- Reflection symmetry $w(1 - t) = w(t)$ of `birkhoffBumpWeight`. -/
theorem birkhoffBumpWeight_symm (t : ℝ) : birkhoffBumpWeight (1 - t) = birkhoffBumpWeight t := by
  rw [birkhoffBumpWeight_def, birkhoffBumpWeight_def]; congr 1; ring

/-- The open support of `birkhoffBumpWeight` is $(0, 1)$. -/
theorem support_birkhoffBumpWeight : support birkhoffBumpWeight = Ioo 0 1 := by
  ext t; rw [mem_support, ne_eq, birkhoffBumpWeight_eq_zero_iff, mem_Ioo]; push Not; rfl

/-- `birkhoffBumpWeight` has compact topological support contained in $[0, 1]$. -/
theorem hasCompactSupport_birkhoffBumpWeight : HasCompactSupport birkhoffBumpWeight := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht ↦ ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  exact ht.elim (fun h ↦ birkhoffBumpWeight_eq_zero_of_nonpos h.le)
    fun h ↦ birkhoffBumpWeight_eq_zero_of_one_le h.le

/-- `birkhoffBumpWeight` is $C^\infty$ on $\mathbb{R}$. -/
@[fun_prop] theorem contDiff_birkhoffBumpWeight : ContDiff ℝ ∞ birkhoffBumpWeight :=
  expNegInvGlue.contDiff.comp (contDiff_id.mul (contDiff_const.sub contDiff_id))

private lemma contDiff_iteratedDeriv_of_infty {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hg : ContDiff ℝ ∞ g) : ∀ m : ℕ, ContDiff ℝ ∞ (iteratedDeriv m g)
  | 0 => by simpa using hg
  | m + 1 => by
    rw [iteratedDeriv_succ']
    exact contDiff_iteratedDeriv_of_infty (contDiff_infty_iff_deriv.mp hg).2 m

private lemma iteratedDeriv_birkhoffBumpWeight_eq_zero_of_not_mem_Icc (M : ℕ) {t : ℝ}
    (ht : t ∉ Icc (0 : ℝ) 1) : iteratedDeriv M birkhoffBumpWeight t = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  have hev : birkhoffBumpWeight =ᶠ[𝓝 t] (0 : ℝ → ℝ) := by
    rcases ht with ht | ht
    · filter_upwards [Iio_mem_nhds ht] with y hy using birkhoffBumpWeight_eq_zero_of_nonpos hy.le
    · filter_upwards [Ioi_mem_nhds ht] with y hy using birkhoffBumpWeight_eq_zero_of_one_le hy.le
  simpa using Filter.EventuallyEq.iteratedDeriv_eq M hev

/-- Every $M$-th derivative of `birkhoffBumpWeight` is globally bounded on $\mathbb{R}$. -/
theorem exists_bound_iteratedDeriv_birkhoffBumpWeight (M : ℕ) :
    ∃ K > 0, ∀ t : ℝ, ‖iteratedDeriv M birkhoffBumpWeight t‖ ≤ K := by
  have hcont := (contDiff_iteratedDeriv_of_infty contDiff_birkhoffBumpWeight M).continuous
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hC t ht).trans (le_max_left C 1)
  · rw [iteratedDeriv_birkhoffBumpWeight_eq_zero_of_not_mem_Icc M ht, norm_zero]
    exact zero_le_one.trans (le_max_right C 1)

/-! ### 2. Normalized Discrete Bump Weights -/

/-- Unnormalized discrete bump partition sum $W_N = \sum_{j = 0}^N w(j / N)$. -/
noncomputable def birkhoffWeightSum (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), birkhoffBumpWeight ((j : ℝ) / (N : ℝ))

/-- Definitional unfolding of `Dynamics.birkhoffWeightSum`. -/
theorem birkhoffWeightSum_def (N : ℕ) :
    birkhoffWeightSum N = ∑ j ∈ Finset.range (N + 1), birkhoffBumpWeight ((j : ℝ) / (N : ℝ)) := rfl

/-- `birkhoffWeightSum N` equals the sum over `Finset.range N`. -/
theorem birkhoffWeightSum_eq_sum_range (N : ℕ) :
    birkhoffWeightSum N = ∑ j ∈ Finset.range N, birkhoffBumpWeight ((j : ℝ) / (N : ℝ)) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [birkhoffWeightSum_def]
  · rw [birkhoffWeightSum_def, Finset.sum_range_succ, div_self (Nat.cast_ne_zero.mpr hN),
      birkhoffBumpWeight_one, add_zero]

/-- `birkhoffWeightSum N` is nonnegative for every $N \in \mathbb{N}$. -/
theorem birkhoffWeightSum_nonneg (N : ℕ) : 0 ≤ birkhoffWeightSum N :=
  Finset.sum_nonneg fun _ _ ↦ birkhoffBumpWeight_nonneg _

/-- For $N \ge 2$, `birkhoffWeightSum N` is strictly positive. -/
theorem birkhoffWeightSum_pos {N : ℕ} (hN : 2 ≤ N) : 0 < birkhoffWeightSum N := by
  rw [birkhoffWeightSum_eq_sum_range]
  refine Finset.sum_pos' (fun _ _ ↦ birkhoffBumpWeight_nonneg _)
    ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
  have hN_pos : (0 : ℝ) < N := by positivity
  refine birkhoffBumpWeight_pos_iff.mpr ⟨by positivity, ?_⟩
  rw [div_lt_one hN_pos]; exact_mod_cast (show 1 < N by omega)

/-- Uniform linear lower bound $W_N \ge c_0 N$ on `birkhoffWeightSum N` for all $N \ge 2$. -/
theorem exists_mul_le_birkhoffWeightSum :
    ∃ c₀ > 0, ∀ N : ℕ, 2 ≤ N → c₀ * (N : ℝ) ≤ birkhoffWeightSum N := by
  have hw4_pos : 0 < birkhoffBumpWeight (1 / 4) :=
    birkhoffBumpWeight_pos_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨birkhoffBumpWeight (1 / 4) / 4, by positivity, fun N hN ↦ ?_⟩
  let a : ℕ := (N + 3) / 4; let b : ℕ := (3 * N) / 4
  have hbN : b < N := by omega
  have hNa : N ≤ 4 * a := by omega
  have hb3 : 4 * b ≤ 3 * N := by omega
  have hcard : N ≤ 4 * (b + 1 - a) := by omega
  have hsub : Finset.Icc a b ⊆ Finset.range N := fun j hj ↦
    Finset.mem_range.mpr ((Finset.mem_Icc.mp hj).2.trans_lt hbN)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hterm : ∀ j ∈ Finset.Icc a b,
      birkhoffBumpWeight (1 / 4) ≤ birkhoffBumpWeight ((j : ℝ) / (N : ℝ)) := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨hja, hjb⟩
    have h1 : (N : ℝ) ≤ 4 * (j : ℝ) := by exact_mod_cast hNa.trans (Nat.mul_le_mul_left 4 hja)
    have h2 : 4 * (j : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast (Nat.mul_le_mul_left 4 hjb).trans hb3
    have ht_lo : (1 : ℝ) / 4 ≤ (j : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hN_pos]; linarith
    have ht_hi : (j : ℝ) / (N : ℝ) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
    rw [birkhoffBumpWeight_def, birkhoffBumpWeight_def]; exact expNegInvGlue.monotone (by nlinarith)
  rw [birkhoffWeightSum_eq_sum_range]
  have hcardR : (N : ℝ) ≤ 4 * ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast hcard
  refine (show birkhoffBumpWeight (1 / 4) / 4 * (N : ℝ) ≤
      ∑ _ ∈ Finset.Icc a b, birkhoffBumpWeight (1 / 4) by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; nlinarith [hw4_pos.le]).trans
    ((Finset.sum_le_sum hterm).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ birkhoffBumpWeight_nonneg _))

/-- Normalized discrete bump weight $\omega_{N, n} = w(n / N) / W_N$. -/
noncomputable def birkhoffNormWeight (N n : ℕ) : ℝ :=
  birkhoffBumpWeight ((n : ℝ) / (N : ℝ)) / birkhoffWeightSum N

/-- Definitional unfolding of `Dynamics.birkhoffNormWeight`. -/
theorem birkhoffNormWeight_def (N n : ℕ) :
    birkhoffNormWeight N n = birkhoffBumpWeight ((n : ℝ) / (N : ℝ)) / birkhoffWeightSum N := rfl

/-- Evaluation of `birkhoffNormWeight N` at $n = 0$. -/
@[simp, grind =] theorem birkhoffNormWeight_zero (N : ℕ) : birkhoffNormWeight N 0 = 0 := by
  simp [birkhoffNormWeight_def]

/-- `birkhoffNormWeight N n` vanishes whenever $N \le n$. -/
theorem birkhoffNormWeight_eq_zero_of_le {N n : ℕ} (hn : N ≤ n) : birkhoffNormWeight N n = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [birkhoffNormWeight_def]
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [birkhoffNormWeight_def,
      birkhoffBumpWeight_eq_zero_of_one_le ((one_le_div hN_pos).mpr (Nat.cast_le.mpr hn)), zero_div]

/-- Evaluation of `birkhoffNormWeight N` at $n = N$. -/
@[simp, grind =] theorem birkhoffNormWeight_self (N : ℕ) : birkhoffNormWeight N N = 0 :=
  birkhoffNormWeight_eq_zero_of_le le_rfl

/-- `birkhoffNormWeight N n` is nonnegative for all $N, n \in \mathbb{N}$. -/
theorem birkhoffNormWeight_nonneg (N n : ℕ) : 0 ≤ birkhoffNormWeight N n :=
  div_nonneg (birkhoffBumpWeight_nonneg _) (birkhoffWeightSum_nonneg N)

/-- For $N \ge 2$ and $0 < n < N$, `birkhoffNormWeight N n` is strictly positive. -/
theorem birkhoffNormWeight_pos {N n : ℕ} (hN : 2 ≤ N) (hn0 : 0 < n) (hnN : n < N) :
    0 < birkhoffNormWeight N n := by
  have hN_pos : (0 : ℝ) < N := by positivity
  exact div_pos (birkhoffBumpWeight_pos_iff.mpr
    ⟨div_pos (Nat.cast_pos.mpr hn0) hN_pos, (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hnN)⟩)
    (birkhoffWeightSum_pos hN)

/-- Reflection symmetry $\omega_{N, N - n} = \omega_{N, n}$ for $n \le N$. -/
theorem birkhoffNormWeight_symm {N n : ℕ} (hn : n ≤ N) :
    birkhoffNormWeight N (N - n) = birkhoffNormWeight N n := by
  rcases eq_or_ne N 0 with rfl | hN
  · obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn; rfl
  · rw [birkhoffNormWeight_def, birkhoffNormWeight_def, Nat.cast_sub hn, sub_div,
      div_self (Nat.cast_ne_zero.mpr hN), birkhoffBumpWeight_symm]

/-- For $N \ge 2$, the normalized discrete bump weights sum to $1$ over `Finset.range N`. -/
theorem sum_birkhoffNormWeight_eq_one {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ Finset.range N, birkhoffNormWeight N n = 1 := by
  simp_rw [birkhoffNormWeight_def, ← Finset.sum_div, ← birkhoffWeightSum_eq_sum_range]
  exact div_self (birkhoffWeightSum_pos hN).ne'

/-! ### 3. Exponentially Weighted Birkhoff Operator and Iterated-Coboundary Bound -/

section OperatorMonoid
variable {X E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- $N$-step exponentially weighted Birkhoff average
$\mathcal{B}_N^T f(x) = \sum_{n = 0}^{N - 1} \omega_{N, n} f(T^n x)$. -/
noncomputable def expWeightedBirkhoffAvg (N : ℕ) (T : X → X) (f : X → E) (x : X) : E :=
  ∑ n ∈ Finset.range N, birkhoffNormWeight N n • f (T^[n] x)

/-- Definitional unfolding of `Dynamics.expWeightedBirkhoffAvg`. -/
theorem expWeightedBirkhoffAvg_def (N : ℕ) (T : X → X) (f : X → E) (x : X) :
    expWeightedBirkhoffAvg N T f x =
      ∑ n ∈ Finset.range N, birkhoffNormWeight N n • f (T^[n] x) := rfl

/-- Additivity of `expWeightedBirkhoffAvg` in the observable. -/
theorem expWeightedBirkhoffAvg_add (N : ℕ) (T : X → X) (f g : X → E) (x : X) :
    expWeightedBirkhoffAvg N T (fun y ↦ f y + g y) x =
      expWeightedBirkhoffAvg N T f x + expWeightedBirkhoffAvg N T g x := by
  simp_rw [expWeightedBirkhoffAvg_def, smul_add, Finset.sum_add_distrib]

/-- Scalar-multiplication homogeneity of `expWeightedBirkhoffAvg`. -/
theorem expWeightedBirkhoffAvg_smul {𝕜 : Type*} [DistribSMul 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (N : ℕ) (T : X → X) (c : 𝕜) (f : X → E) (x : X) :
    expWeightedBirkhoffAvg N T (fun y ↦ c • f y) x = c • expWeightedBirkhoffAvg N T f x := by
  simp_rw [expWeightedBirkhoffAvg_def, smul_comm _ c, ← Finset.smul_sum]

/-- For $N \ge 2$, `expWeightedBirkhoffAvg` reproduces constant observables identically. -/
theorem expWeightedBirkhoffAvg_const {N : ℕ} (hN : 2 ≤ N) (T : X → X) (c : E) (x : X) :
    expWeightedBirkhoffAvg N T (fun _ ↦ c) x = c := by
  rw [expWeightedBirkhoffAvg_def, ← Finset.sum_smul, sum_birkhoffNormWeight_eq_one hN, one_smul]

end OperatorMonoid

end Dynamics

/-- Any $\mathbb{R}$-linear map commutes with `Dynamics.expWeightedBirkhoffAvg`. -/
theorem LinearMap.map_expWeightedBirkhoffAvg {X E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (L : E →ₗ[ℝ] F) (N : ℕ) (T : X → X) (f : X → E) (x : X) :
    L (Dynamics.expWeightedBirkhoffAvg N T f x) =
      Dynamics.expWeightedBirkhoffAvg N T (L ∘ f) x := by
  simp_rw [Dynamics.expWeightedBirkhoffAvg_def, map_sum, map_smul, Function.comp_apply]

/-- Equivariance of `Dynamics.expWeightedBirkhoffAvg` under a semiconjugacy $h \circ T = S \circ h$.
-/
theorem Function.Semiconj.expWeightedBirkhoffAvg_eq {X Y E : Type*} [AddCommMonoid E] [Module ℝ E]
    {h : X → Y} {T : X → X} {S : Y → Y} (hsemi : Semiconj h T S) (N : ℕ) (f : Y → E) (x : X) :
    Dynamics.expWeightedBirkhoffAvg N S f (h x) =
      Dynamics.expWeightedBirkhoffAvg N T (f ∘ h) x := by
  simp_rw [Dynamics.expWeightedBirkhoffAvg_def, Function.comp_apply, (hsemi.iterate_right _).eq]

namespace Dynamics

section OperatorGroup

/-- Subtraction preservation of `expWeightedBirkhoffAvg` in the observable. -/
theorem expWeightedBirkhoffAvg_sub {X E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : ℕ) (T : X → X) (f g : X → E) (x : X) :
    expWeightedBirkhoffAvg N T (fun y ↦ f y - g y) x =
      expWeightedBirkhoffAvg N T f x - expWeightedBirkhoffAvg N T g x := by
  simp_rw [expWeightedBirkhoffAvg_def, smul_sub, Finset.sum_sub_distrib]

/-- Uniform norm contraction of `expWeightedBirkhoffAvg` for $N \ge 2$. -/
theorem norm_expWeightedBirkhoffAvg_le {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 2 ≤ N) (T : X → X) {f : X → E} {B : ℝ} (hf : ∀ y : X, ‖f y‖ ≤ B) (x : X) :
    ‖expWeightedBirkhoffAvg N T f x‖ ≤ B := by
  rw [expWeightedBirkhoffAvg_def]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, sum_birkhoffNormWeight_eq_one hN, one_mul]))
  rw [norm_smul, Real.norm_of_nonneg (birkhoffNormWeight_nonneg N n)]
  exact mul_le_mul_of_nonneg_left (hf (T^[n] x)) (birkhoffNormWeight_nonneg N n)

/-- Koopman forward difference operator $(\Delta_T g)(x) = g(T x) - g(x)$. -/
def koopmanDiff {X E : Type*} [AddCommGroup E] (T : X → X) (g : X → E) (x : X) : E :=
  g (T x) - g x

/-- Definitional unfolding of `Dynamics.koopmanDiff`. -/
theorem koopmanDiff_def {X E : Type*} [AddCommGroup E] (T : X → X) (g : X → E) :
    koopmanDiff T g = fun x ↦ g (T x) - g x := rfl

/-- Pointwise evaluation of `Dynamics.koopmanDiff`. -/
@[simp, grind =] theorem koopmanDiff_apply {X E : Type*} [AddCommGroup E] (T : X → X) (g : X → E)
    (x : X) : koopmanDiff T g x = g (T x) - g x := rfl

end OperatorGroup

section IteratedCoboundary

private def backDiff (h : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := φ x - φ (x - h)

private lemma contDiff_backDiff {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h : ℝ) :
    ContDiff ℝ ∞ (backDiff h φ) := hφ.sub (hφ.comp (contDiff_id.sub contDiff_const))

private lemma iteratedDeriv_backDiff {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h : ℝ) :
    ∀ (m : ℕ) (t : ℝ),
      iteratedDeriv m (backDiff h φ) t = iteratedDeriv m φ t - iteratedDeriv m φ (t - h)
  | 0, t => by simp [backDiff]
  | m + 1, t => by
    have hdiff_m : Differentiable ℝ (iteratedDeriv m φ) :=
      (contDiff_infty_iff_deriv.mp (contDiff_iteratedDeriv_of_infty hφ m)).1
    rw [iteratedDeriv_succ, funext (iteratedDeriv_backDiff hφ h m), iteratedDeriv_succ]
    have hd2 := (hdiff_m (t - h)).hasDerivAt.comp t ((hasDerivAt_id t).sub_const h)
    rw [mul_one] at hd2; exact ((hdiff_m t).hasDerivAt.sub hd2).deriv

private lemma norm_iterate_backDiff_le (M : ℕ) :
    ∀ {φ : ℝ → ℝ} {K h : ℝ}, ContDiff ℝ ∞ φ → 0 ≤ K → 0 ≤ h →
      (∀ t : ℝ, ‖iteratedDeriv M φ t‖ ≤ K) → ∀ x : ℝ, ‖(backDiff h)^[M] φ x‖ ≤ K * h ^ M := by
  induction M with
  | zero => intro φ K h _ _ _ hK x; simpa using hK x
  | succ M ih =>
    intro φ K h hφ hK0 hh0 hK x; rw [Function.iterate_succ_apply]
    have hG_diff : Differentiable ℝ (iteratedDeriv M φ) :=
      (contDiff_infty_iff_deriv.mp (contDiff_iteratedDeriv_of_infty hφ M)).1
    have hG_deriv : ∀ s : ℝ, ‖deriv (iteratedDeriv M φ) s‖ ≤ K := fun s ↦ by
      rw [← iteratedDeriv_succ]; exact hK s
    have hstep : ∀ t : ℝ, ‖iteratedDeriv M (backDiff h φ) t‖ ≤ K * h := fun t ↦ by
      rw [iteratedDeriv_backDiff hφ h M t]
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (fun s _ ↦ hG_diff s) (fun s _ ↦ hG_deriv s) convex_univ (mem_univ (t - h)) (mem_univ t)
      rwa [sub_sub_cancel, Real.norm_of_nonneg hh0] at hmvt
    exact (ih (contDiff_backDiff hφ h) (mul_nonneg hK0 hh0) hh0 hstep x).trans_eq (by ring)

private def intBackDiff (u : ℤ → ℝ) (k : ℤ) : ℝ := u k - u (k - 1)

private lemma intBackDiff_vanish {u : ℤ → ℝ} {R : ℕ}
    (hu0 : ∀ k : ℤ, k ≤ 0 → u k = 0) (huR : ∀ k : ℤ, (R : ℤ) ≤ k → u k = 0) :
    (∀ k : ℤ, k ≤ 0 → intBackDiff u k = 0) ∧
      (∀ k : ℤ, ((R + 1 : ℕ) : ℤ) ≤ k → intBackDiff u k = 0) :=
  ⟨fun k hk ↦ by simp [intBackDiff, hu0 k hk, hu0 (k - 1) (by omega)],
    fun k hk ↦ by simp [intBackDiff, huR k (by omega), huR (k - 1) (by omega)]⟩

private def natFwdDiff {E : Type*} [AddCommGroup E] (v : ℕ → E) (k : ℕ) : E := v (k + 1) - v k

private lemma sum_by_parts_step {E : Type*} [AddCommGroup E] [Module ℝ E] {u : ℤ → ℝ} {R : ℕ}
    (hu0 : ∀ k : ℤ, k ≤ 0 → u k = 0) (huR : ∀ k : ℤ, (R : ℤ) ≤ k → u k = 0) (w : ℕ → E) :
    ∑ k ∈ Finset.range R, u (k : ℤ) • natFwdDiff w k =
      -∑ j ∈ Finset.range (R + 1), intBackDiff u (j : ℤ) • w j := by
  have h1 : ∑ j ∈ Finset.range (R + 1), u ((j : ℤ) - 1) • w j =
      ∑ k ∈ Finset.range R, u (k : ℤ) • w (k + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_sub, hu0 (-1) (by omega), zero_smul, add_zero, Nat.cast_add,
      Nat.cast_one, add_sub_cancel_right]
  have h2 : ∑ j ∈ Finset.range (R + 1), u (j : ℤ) • w j =
      ∑ k ∈ Finset.range R, u (k : ℤ) • w k := by
    rw [Finset.sum_range_succ, huR R le_rfl, zero_smul, add_zero]
  simp_rw [natFwdDiff, smul_sub]
  rw [Finset.sum_sub_distrib, ← h1, ← h2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sub_smul, ← neg_smul]; congr 1; simp only [intBackDiff]; ring

private lemma sum_by_parts_iterate {E : Type*} [AddCommGroup E] [Module ℝ E] (M : ℕ) :
    ∀ {u : ℤ → ℝ} {R : ℕ}, (∀ k : ℤ, k ≤ 0 → u k = 0) →
      (∀ k : ℤ, (R : ℤ) ≤ k → u k = 0) → ∀ v : ℕ → E,
      ∑ k ∈ Finset.range R, u (k : ℤ) • ((natFwdDiff)^[M] v k) =
        (-1 : ℝ) ^ M • ∑ k ∈ Finset.range (R + M), ((intBackDiff)^[M] u (k : ℤ)) • v k := by
  induction M with
  | zero => intro u R _ _ v; simp
  | succ M ih =>
    intro u R hu0 huR v; obtain ⟨hu0', huR'⟩ := intBackDiff_vanish hu0 huR
    rw [Function.iterate_succ_apply' natFwdDiff M v, sum_by_parts_step hu0 huR, ih hu0' huR' v,
      show R + 1 + M = R + (M + 1) by omega, ← Function.iterate_succ_apply intBackDiff M u,
      pow_succ', neg_one_mul, neg_smul]

private lemma iterate_intBackDiff_sample (M : ℕ) {N : ℕ} :
    ∀ (φ : ℝ → ℝ) (k : ℤ),
      (intBackDiff)^[M] (fun j : ℤ ↦ φ ((j : ℝ) / (N : ℝ))) k =
        (backDiff (1 / (N : ℝ)))^[M] φ ((k : ℝ) / (N : ℝ)) := by
  induction M with
  | zero => intro φ k; rfl
  | succ M ih =>
    intro φ k
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih (backDiff (1 / (N : ℝ)) φ) k]
    refine congrFun (congrArg ((intBackDiff)^[M]) (funext fun j ↦ ?_)) k
    simp only [intBackDiff, backDiff, Int.cast_sub, Int.cast_one, sub_div]

private lemma iterate_koopmanDiff_orbit {X E : Type*} [AddCommGroup E] (T : X → X) (x : X)
    (M : ℕ) : ∀ (g : X → E) (k : ℕ),
      ((koopmanDiff T)^[M] g) (T^[k] x) = (natFwdDiff)^[M] (fun j : ℕ ↦ g (T^[j] x)) k := by
  induction M with
  | zero => intro g k; rfl
  | succ M ih =>
    intro g k
    rw [Function.iterate_succ_apply', koopmanDiff_apply, ← Function.iterate_succ_apply' T k x,
      ih g (k + 1), ih g k]
    change natFwdDiff ((natFwdDiff)^[M] (fun j : ℕ ↦ g (T^[j] x))) k = _
    rw [← Function.iterate_succ_apply' natFwdDiff M]

/-- Universal positive constant $K_M > 0$ governing the $M$-th iterated-coboundary error bound. -/
noncomputable def birkhoffCoboundaryConst (M : ℕ) : ℝ :=
  (1 + (M : ℝ)) * Classical.choose (exists_bound_iteratedDeriv_birkhoffBumpWeight M) /
    Classical.choose exists_mul_le_birkhoffWeightSum

/-- Definitional unfolding of `Dynamics.birkhoffCoboundaryConst`. -/
theorem birkhoffCoboundaryConst_def (M : ℕ) :
    birkhoffCoboundaryConst M =
      (1 + (M : ℝ)) * Classical.choose (exists_bound_iteratedDeriv_birkhoffBumpWeight M) /
        Classical.choose exists_mul_le_birkhoffWeightSum := rfl

/-- `birkhoffCoboundaryConst M` is strictly positive for every $M \in \mathbb{N}$. -/
theorem birkhoffCoboundaryConst_pos (M : ℕ) : 0 < birkhoffCoboundaryConst M := by
  have hD := (Classical.choose_spec (exists_bound_iteratedDeriv_birkhoffBumpWeight M)).1
  have hc₀ := (Classical.choose_spec exists_mul_le_birkhoffWeightSum).1
  rw [birkhoffCoboundaryConst_def]; positivity

/-- Explicit universal $M$-th iterated-coboundary bound with `Dynamics.birkhoffCoboundaryConst M`:
if $(\Delta_T^M g)(y) = f(y) - c$ and $\|g(y)\| \le B$ ($B \ge 0$) on a real normed space $E$,
then $\|\mathcal{B}_N^T f(x) - c\| \le K_M B / N^M$ for all $N \ge 2$ and $x \in X$. -/
theorem norm_expWeightedBirkhoffAvg_sub_le_birkhoffCoboundaryConst {X E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (M : ℕ) (T : X → X) (f g : X → E) (c : E) {B : ℝ}
    (hB : 0 ≤ B) (hcob : ∀ y : X, (koopmanDiff T)^[M] g y = f y - c) (hg : ∀ y : X, ‖g y‖ ≤ B)
    {N : ℕ} (hN : 2 ≤ N) (x : X) :
    ‖expWeightedBirkhoffAvg N T f x - c‖ ≤ birkhoffCoboundaryConst M * B / (N : ℝ) ^ M := by
  set D := Classical.choose (exists_bound_iteratedDeriv_birkhoffBumpWeight M)
  have hD_spec := Classical.choose_spec (exists_bound_iteratedDeriv_birkhoffBumpWeight M)
  have hD_pos : 0 < D := hD_spec.1
  set c₀ := Classical.choose exists_mul_le_birkhoffWeightSum
  have hc₀_spec := Classical.choose_spec exists_mul_le_birkhoffWeightSum
  have hc₀_pos : 0 < c₀ := hc₀_spec.1
  have hc₀_bd : c₀ * (N : ℝ) ≤ birkhoffWeightSum N := hc₀_spec.2 N hN
  have hconst : birkhoffCoboundaryConst M = (1 + (M : ℝ)) * D / c₀ := rfl
  have hN_pos : (0 : ℝ) < N := by positivity
  have hW_pos : 0 < birkhoffWeightSum N := birkhoffWeightSum_pos hN
  let u₀ : ℤ → ℝ := fun k ↦ birkhoffBumpWeight ((k : ℝ) / (N : ℝ))
  let v : ℕ → E := fun k ↦ g (T^[k] x)
  have hu₀_le : ∀ k : ℤ, k ≤ 0 → u₀ k = 0 := fun k hk ↦
    birkhoffBumpWeight_eq_zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hk) hN_pos.le)
  have hu₀_ge : ∀ k : ℤ, (N : ℤ) ≤ k → u₀ k = 0 := fun k hk ↦
    birkhoffBumpWeight_eq_zero_of_one_le ((one_le_div hN_pos).mpr (by exact_mod_cast hk))
  have hdiff_eq : expWeightedBirkhoffAvg N T f x - c = (birkhoffWeightSum N)⁻¹ •
      ((-1 : ℝ) ^ M • ∑ k ∈ Finset.range (N + M), ((intBackDiff)^[M] u₀ (k : ℤ)) • v k) := by
    rw [← expWeightedBirkhoffAvg_const hN T c x, ← expWeightedBirkhoffAvg_sub,
      expWeightedBirkhoffAvg_def]
    have hrew : ∑ k ∈ Finset.range N, birkhoffNormWeight N k • (f (T^[k] x) - c) =
        (birkhoffWeightSum N)⁻¹ • ∑ k ∈ Finset.range N, u₀ (k : ℤ) • ((natFwdDiff)^[M] v k) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hcob (T^[k] x), iterate_koopmanDiff_orbit T x M g k, smul_smul, birkhoffNormWeight_def,
        div_eq_inv_mul]; rfl
    rw [hrew, sum_by_parts_iterate M hu₀_le hu₀_ge v]
  have hterm_bd : ∀ k ∈ Finset.range (N + M),
      ‖((intBackDiff)^[M] u₀ (k : ℤ)) • v k‖ ≤ D * (1 / (N : ℝ)) ^ M * B := fun k _ ↦ by
    rw [norm_smul, iterate_intBackDiff_sample M birkhoffBumpWeight (k : ℤ)]
    exact mul_le_mul
      (norm_iterate_backDiff_le M contDiff_birkhoffBumpWeight hD_pos.le
        (one_div_nonneg.mpr hN_pos.le) hD_spec.2 ((k : ℝ) / (N : ℝ)))
      (hg (T^[k] x)) (norm_nonneg _) (by positivity)
  have hsum_bd : ‖∑ k ∈ Finset.range (N + M), ((intBackDiff)^[M] u₀ (k : ℤ)) • v k‖ ≤
      (1 + (M : ℝ)) * (N : ℝ) * (D * (1 / (N : ℝ)) ^ M * B) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_bd).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    push_cast; nlinarith
  rw [hdiff_eq, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW_pos.le), norm_pow,
    norm_neg, norm_one, one_pow, one_mul, ← div_eq_inv_mul]
  refine (div_le_div₀ (by positivity) hsum_bd (by positivity) hc₀_bd).trans_eq ?_
  rw [hconst, one_div_pow]
  have hN_neR : (N : ℝ) ≠ 0 := hN_pos.ne'; have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'; field_simp

/-- **Iterated-Coboundary Super-Polynomial Error Bound**: for every $M \in \mathbb{N}$, there
exists $K_M > 0$ such that for every type $X$, real normed space $E$, $T : X \to X$,
$f, g : X \to E$, $c \in E$, and $B \ge 0$, if $(\Delta_T^M g)(x) = f(x) - c$ and $\|g(x)\| \le B$
everywhere, then $\|\mathcal{B}_N^T f(x) - c\| \le K_M B / N^M$ for all $N \ge 2$ and $x \in X$. -/
theorem norm_expWeightedBirkhoffAvg_sub_le_of_iterated_koopmanDiff.{u, v} (M : ℕ) :
    ∃ K_M > 0, ∀ {X : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (T : X → X) (f g : X → E) (c : E) {B : ℝ},
      0 ≤ B → (∀ x : X, (koopmanDiff T)^[M] g x = f x - c) → (∀ x : X, ‖g x‖ ≤ B) →
      ∀ {N : ℕ}, 2 ≤ N → ∀ x : X,
        ‖expWeightedBirkhoffAvg N T f x - c‖ ≤ K_M * B / (N : ℝ) ^ M := by
  refine ⟨birkhoffCoboundaryConst M, birkhoffCoboundaryConst_pos M, ?_⟩
  intro X E _ _ T f g c B hB hcob hg N hN x
  exact norm_expWeightedBirkhoffAvg_sub_le_birkhoffCoboundaryConst M T f g c hB hcob hg hN x

end IteratedCoboundary

/-! ### 4. Das–Sander–Yorke Super-Polynomial Convergence for Diophantine Orbits -/

section DiophantineSuperconvergence

private lemma periodic_deriv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hper : Periodic g 1) : Periodic (deriv g) 1 := fun x ↦ by
  rw [← deriv_comp_add_const g 1 x, show (fun y : ℝ ↦ g (y + 1)) = g from funext hper]

private lemma fourier_unitAddCircle_coe_eq_stdExp (n : ℤ) (x : ℝ) :
    AddCircle.fourier (T := (1 : ℝ)) n (x : UnitAddCircle) = CircleMethod.stdExp ((n : ℝ) * x) := by
  rw [AddCircle.fourier_coe_apply, CircleMethod.stdExp_def]; push_cast; ring_nf

private lemma integral_periodic_mul_stdExp_step {g : ℝ → ℂ} (hper : Periodic g 1)
    (hg : ContDiff ℝ ∞ g) {n : ℤ} (hn : n ≠ 0) :
    ∫ t in (0 : ℝ)..1, g t * CircleMethod.stdExp ((-n : ℤ) * t) =
      (2 * Real.pi * Complex.I * (n : ℂ))⁻¹ *
        ∫ t in (0 : ℝ)..1, deriv g t * CircleMethod.stdExp ((-n : ℤ) * t) := by
  have hg_diff : Differentiable ℝ g := (contDiff_infty_iff_deriv.mp hg).1
  have hg'_cont : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hg).2.continuous
  let c : ℂ := (-2 * Real.pi * Complex.I * (n : ℂ))⁻¹
  have hden_ne : (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero, hn]
  let v : ℝ → ℂ := fun t ↦ c * CircleMethod.stdExp ((-n : ℤ) * t)
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (CircleMethod.stdExp ((-n : ℤ) * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ ((-n : ℤ) : ℝ) * s) ((-n : ℤ) : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul ((-n : ℤ) : ℝ)
    refine (((CircleMethod.hasDerivAt_stdExp (((-n : ℤ) : ℝ) * t)).scomp t h1).const_mul
      c).congr_deriv ?_
    have hrew : (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))⁻¹ *
        (((-n : ℤ) : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I * CircleMethod.stdExp (((-n : ℤ) : ℝ) * t))) =
        ((-2 * Real.pi * Complex.I * (n : ℂ))⁻¹ * (-2 * Real.pi * Complex.I * (n : ℂ))) *
          CircleMethod.stdExp (((-n : ℤ) : ℝ) * t) := by push_cast; ring
    dsimp [c]; rw [hrew, inv_mul_cancel₀ hden_ne, one_mul]
  have hexp_int : IntervalIntegrable (fun t ↦ CircleMethod.stdExp ((-n : ℤ) * t)) volume 0 1 :=
    (CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id)).intervalIntegrable
      0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := g) (u' := deriv g) (v := v) (v' := fun t ↦ CircleMethod.stdExp ((-n : ℤ) * t))
    (fun t _ ↦ (hg_diff t).hasDerivAt) (fun t _ ↦ hv_deriv t)
    (hg'_cont.intervalIntegrable 0 1) hexp_int
  have hv_eq : v 1 = v 0 := by
    dsimp [v]; rw [mul_one, mul_zero, CircleMethod.stdExp_intCast, CircleMethod.stdExp_zero]
  have hg_eq : g 1 = g 0 := by simpa using hper 0
  rw [hibp, hg_eq, hv_eq, sub_self, zero_sub]
  simp_rw [v, ← mul_assoc, mul_comm (deriv g _) c, mul_assoc, intervalIntegral.integral_const_mul]
  rw [← neg_mul]; congr 1; dsimp [c]; rw [← inv_neg]; congr 1; ring

private lemma exists_bound_integral_mul_stdExp (L : ℕ) :
    ∀ {g : ℝ → ℂ}, Periodic g 1 → ContDiff ℝ ∞ g →
      ∃ B ≥ 0, ∀ n : ℤ, n ≠ 0 →
        ‖∫ t in (0 : ℝ)..1, g t * CircleMethod.stdExp ((-n : ℤ) * t)‖ ≤ B / |(n : ℝ)| ^ L := by
  induction L with
  | zero =>
    intro g _ hg
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuous.continuousOn
    refine ⟨max C 0, le_max_right C 0, fun n _ ↦ ?_⟩; rw [pow_zero, div_one]
    have hbd : ∀ t ∈ uIoc (0 : ℝ) 1,
        ‖g t * CircleMethod.stdExp ((-n : ℤ) * t)‖ ≤ max C 0 := fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht; rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
      exact (hC t ⟨ht.1.le, ht.2⟩).trans (le_max_left C 0)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := max C 0) hbd
  | succ L ih =>
    intro g hper hg
    obtain ⟨B, hB0, hB⟩ := ih (periodic_deriv_one hper) (contDiff_infty_iff_deriv.mp hg).2
    refine ⟨B / (2 * Real.pi), div_nonneg hB0 (by positivity), fun n hn ↦ ?_⟩
    rw [integral_periodic_mul_stdExp_step hper hg hn, norm_mul, norm_inv, norm_mul, norm_mul,
      norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, Complex.norm_intCast]
    exact (mul_le_mul_of_nonneg_left (hB n hn) (by positivity)).trans_eq (by rw [pow_succ]; ring)

private lemma fourierCoeff_lift_eq_integral_stdExp {F : ℝ → ℂ} (hper : Periodic F 1)
    (hcont : Continuous F) (n : ℤ) :
    AddCircle.fourierCoeff (⟨hper.lift, continuous_coinduced_dom.2 hcont⟩ : C(UnitAddCircle, ℂ)) n =
      ∫ t in (0 : ℝ)..1, F t * CircleMethod.stdExp ((-n : ℤ) * t) := by
  let fCircle : C(UnitAddCircle, ℂ) := ⟨hper.lift, continuous_coinduced_dom.2 hcont⟩
  rw [AddCircle.fourierCoeff_eq_intervalIntegral fCircle n 0, one_div_one, one_smul, zero_add]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change AddCircle.fourier (T := (1 : ℝ)) (-n) (t : UnitAddCircle) *
      hper.lift (t : UnitAddCircle) = _
  rw [hper.lift_coe, fourier_unitAddCircle_coe_eq_stdExp (-n) t, mul_comm]

private lemma summable_one_div_abs_int_sq : Summable (fun n : ℤ ↦ 1 / |(n : ℝ)| ^ 2) := by
  simp_rw [sq_abs]; exact Real.summable_one_div_int_pow.mpr one_lt_two

private noncomputable def fourierSynthReal (a : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑' n : ℤ, a n * CircleMethod.stdExp ((n : ℝ) * θ)

private lemma iterate_koopmanDiff_fourierSynthReal (ρ : ℝ) (m : ℕ) :
    ∀ {a : ℤ → ℂ}, Summable (fun n : ℤ ↦ ‖a n‖) → ∀ θ : ℝ,
      (koopmanDiff (fun x : ℝ ↦ x + ρ))^[m] (fourierSynthReal a) θ =
        fourierSynthReal (fun n : ℤ ↦ a n * (CircleMethod.stdExp ((n : ℝ) * ρ) - 1) ^ m) θ := by
  induction m with
  | zero => intro a _ θ; simp [fourierSynthReal]
  | succ m ih =>
    intro a ha θ
    have ha' : Summable (fun n : ℤ ↦ ‖a n * (CircleMethod.stdExp ((n : ℝ) * ρ) - 1)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (ha.mul_left 2)
      rw [norm_mul, mul_comm 2 ‖a n‖]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by norm_num)) (norm_nonneg _)
    have hstep : koopmanDiff (fun x : ℝ ↦ x + ρ) (fourierSynthReal a) =
        fourierSynthReal (fun n : ℤ ↦ a n * (CircleMethod.stdExp ((n : ℝ) * ρ) - 1)) := by
      ext y
      have hs1 : Summable (fun n : ℤ ↦ a n * CircleMethod.stdExp ((n : ℝ) * (y + ρ))) :=
        .of_norm (by simpa using ha)
      have hs2 : Summable (fun n : ℤ ↦ a n * CircleMethod.stdExp ((n : ℝ) * y)) :=
        .of_norm (by simpa using ha)
      rw [koopmanDiff_apply, fourierSynthReal, fourierSynthReal, ← hs1.tsum_sub hs2,
        fourierSynthReal]
      exact tsum_congr fun n ↦ by rw [mul_add, CircleMethod.stdExp_add]; ring
    rw [Function.iterate_succ_apply, hstep, ih ha' θ]; simp_rw [mul_assoc, ← pow_succ']

/-- **Das–Sander–Yorke Super-Polynomial Convergence ($\mathbb{C}$-valued periodic form)**: for any
$1$-periodic $C^\infty$ observable $F : \mathbb{R} \to \mathbb{C}$, Diophantine shift $\rho$
satisfying $DC(\gamma, \tau)$, and $M \in \mathbb{N}$, there exists $C_M > 0$ such that
$\|\mathcal{B}_N^{\theta' \mapsto \theta' + \rho} F(\theta) - \int_0^1 F\| \le C_M / N^M$ for all
$N \ge 2$ and $\theta \in \mathbb{R}$. -/
theorem norm_expWeightedBirkhoffAvg_periodic_complex_sub_integral_le {F : ℝ → ℂ} {γ τ ρ : ℝ}
    (hper : Periodic F 1) (hF : ContDiff ℝ ∞ F) (hρ : Real.IsDiophantineWith γ τ ρ) (M : ℕ) :
    ∃ C_M > 0, ∀ N : ℕ, 2 ≤ N → ∀ θ : ℝ,
      ‖expWeightedBirkhoffAvg N (fun x ↦ x + ρ) F θ - ∫ t in (0 : ℝ)..1, F t‖ ≤
        C_M / (N : ℝ) ^ M := by
  rcases Real.isDiophantineWith_iff.mp hρ with ⟨hγ, _, hdioph⟩
  let fCircle : C(UnitAddCircle, ℂ) := ⟨hper.lift, continuous_coinduced_dom.2 hF.continuous⟩
  have hcoeff_eq (n : ℤ) : AddCircle.fourierCoeff fCircle n =
      ∫ t in (0 : ℝ)..1, F t * CircleMethod.stdExp ((-n : ℤ) * t) :=
    fourierCoeff_lift_eq_integral_stdExp hper hF.continuous n
  have hcoeff_zero : AddCircle.fourierCoeff fCircle 0 = ∫ t in (0 : ℝ)..1, F t := by
      rw [hcoeff_eq 0]; simp
  have hsum_F : Summable (AddCircle.fourierCoeff fCircle) := by
    obtain ⟨B₂, _, hB₂⟩ := exists_bound_integral_mul_stdExp 2 hper hF
    refine .of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_one_div_abs_int_sq.mul_left B₂).add
        (hasSum_ite_eq (0 : ℤ) ‖AddCircle.fourierCoeff fCircle 0‖).summable)
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte, add_zero]; rw [hcoeff_eq n]
      exact (hB₂ n hn).trans_eq (div_eq_mul_one_div _ _)
  let τ_nat : ℕ := Nat.ceil τ; let L : ℕ := M * τ_nat + 2
  obtain ⟨B_L, hB_L0, hB_L⟩ := exists_bound_integral_mul_stdExp L hper hF
  have hsmall : ∀ {n : ℤ}, n ≠ 0 →
      4 * γ / |(n : ℝ)| ^ τ ≤ ‖CircleMethod.stdExp ((n : ℝ) * ρ) - 1‖ := fun {n} hn ↦ by
    rw [← mul_div_assoc']
    exact (mul_le_mul_of_nonneg_left (hdioph n hn) (by norm_num)).trans
      (CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one ((n : ℝ) * ρ))
  have hdenom_ne : ∀ {n : ℤ}, n ≠ 0 → CircleMethod.stdExp ((n : ℝ) * ρ) - 1 ≠ 0 :=
    fun {n} hn h0 ↦ by
      have hpos : 0 < 4 * γ / |(n : ℝ)| ^ τ :=
        div_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hn)) τ)
      have hle := hsmall hn; rw [h0, norm_zero] at hle; linarith
  let gCoeff : ℤ → ℂ := fun n ↦
    if n = 0 then 0 else AddCircle.fourierCoeff fCircle n / (CircleMethod.stdExp ((n : ℝ) * ρ) -
        1) ^ M
  have hsum_g : Summable (fun n : ℤ ↦ ‖gCoeff n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_one_div_abs_int_sq.mul_left (B_L / (4 * γ) ^ M))
    by_cases hn : n = 0
    · subst hn; simp [gCoeff]
    · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hn_pos : (0 : ℝ) < |(n : ℝ)| := by positivity
      have hrpow_le : |(n : ℝ)| ^ τ ≤ |(n : ℝ)| ^ τ_nat :=
        (Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil τ)).trans_eq (Real.rpow_natCast _ _)
      have hpow_lb : (4 * γ) ^ M / |(n : ℝ)| ^ (M * τ_nat) ≤
          ‖(CircleMethod.stdExp ((n : ℝ) * ρ) - 1) ^ M‖ := by
        rw [norm_pow, show (4 * γ) ^ M / |(n : ℝ)| ^ (M * τ_nat) =
          (4 * γ / |(n : ℝ)| ^ τ_nat) ^ M by rw [div_pow, pow_mul']]
        have hpos_rpow : 0 < |(n : ℝ)| ^ τ := Real.rpow_pos_of_pos hn_pos τ
        exact (pow_le_pow_left₀ (by positivity) (by gcongr) M).trans
          (pow_le_pow_left₀ (by positivity) (hsmall hn) M)
      have hnum_ub : ‖AddCircle.fourierCoeff fCircle n‖ ≤ B_L / |(n : ℝ)| ^ L := by
        rw [hcoeff_eq n]; exact hB_L n hn
      simp only [gCoeff, hn, ↓reduceIte, norm_div]
      refine (div_le_div₀ (div_nonneg hB_L0 (by positivity)) hnum_ub (by positivity)
        hpow_lb).trans_eq ?_
      have hne : |(n : ℝ)| ≠ 0 := hn_pos.ne'; have h4γ : (4 * γ) ^ M ≠ 0 := by positivity
      dsimp [L]; rw [pow_add]; field_simp
  let G : ℝ → ℂ := fourierSynthReal gCoeff; let B_G : ℝ := ∑' n : ℤ, ‖gCoeff n‖
  have hB_G0 : 0 ≤ B_G := tsum_nonneg fun _ ↦ norm_nonneg _
  have hG_bd : ∀ θ : ℝ, ‖G θ‖ ≤ B_G := fun θ ↦
    (norm_tsum_le_tsum_norm (hsum_g.congr fun n ↦ by
      rw [norm_mul, CircleMethod.norm_stdExp, mul_one])).trans_eq
      (tsum_congr fun n ↦ by rw [norm_mul, CircleMethod.norm_stdExp, mul_one])
  have hcob : ∀ θ : ℝ, (koopmanDiff (fun x : ℝ ↦ x + ρ))^[M] G θ =
      F θ - ∫ t in (0 : ℝ)..1, F t := fun θ ↦ by
    rw [iterate_koopmanDiff_fourierSynthReal ρ M hsum_g θ]
    have hterm : (fun n : ℤ ↦ gCoeff n * (CircleMethod.stdExp ((n : ℝ) * ρ) - 1) ^ M) =
        fun n : ℤ ↦ if n = 0 then 0 else AddCircle.fourierCoeff fCircle n := by
      ext n; by_cases hn : n = 0
      · simp [gCoeff, hn]
      · simp only [gCoeff, hn, ↓reduceIte, div_mul_cancel₀ _ (pow_ne_zero M (hdenom_ne hn))]
    rw [hterm, fourierSynthReal]
    have hpt' : HasSum (fun n : ℤ ↦ AddCircle.fourierCoeff fCircle n * CircleMethod.stdExp
        ((n : ℝ) * θ))
        (F θ) :=
      (AddCircle.hasSum_fourier_series_apply_of_summable hsum_F (θ : UnitAddCircle)).congr_fun
        fun n ↦ by rw [smul_eq_mul, fourier_unitAddCircle_coe_eq_stdExp]
    have h0 : HasSum
        (fun n : ℤ ↦
          if n = 0 then AddCircle.fourierCoeff fCircle 0 * CircleMethod.stdExp ((0 : ℝ) * θ) else 0)
        (∫ t in (0 : ℝ)..1, F t) := by
      simpa [hcoeff_zero] using
        hasSum_ite_eq (0 : ℤ) (AddCircle.fourierCoeff fCircle 0 * CircleMethod.stdExp ((0 : ℝ) * θ))
    exact (tsum_congr fun n ↦ by by_cases hn : n = 0 <;> simp [hn]).trans (hpt'.sub h0).tsum_eq
  have hKM_pos := birkhoffCoboundaryConst_pos M
  refine ⟨birkhoffCoboundaryConst M * B_G + 1, by positivity, fun N hN θ ↦ ?_⟩
  exact (norm_expWeightedBirkhoffAvg_sub_le_birkhoffCoboundaryConst M (fun x ↦ x + ρ) F G
    (∫ t in (0 : ℝ)..1, F t) hB_G0 hcob hG_bd hN θ).trans (by gcongr; linarith)

private lemma map_clm_expWeightedBirkhoffAvg {X E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (N : ℕ)
    (T : X → X) (f : X → E) (x : X) :
    L (expWeightedBirkhoffAvg N T f x) = expWeightedBirkhoffAvg N T (L ∘ f) x :=
  L.toLinearMap.map_expWeightedBirkhoffAvg N T f x

/-- **Das–Sander–Yorke Super-Polynomial Convergence ($\mathbb{R}$-valued periodic form)** along a
Diophantine shift $\rho$ satisfying $DC(\gamma, \tau)$. -/
theorem norm_expWeightedBirkhoffAvg_periodic_real_sub_integral_le {F : ℝ → ℝ} {γ τ ρ : ℝ}
    (hper : Periodic F 1) (hF : ContDiff ℝ ∞ F) (hρ : Real.IsDiophantineWith γ τ ρ) (M : ℕ) :
    ∃ C_M > 0, ∀ N : ℕ, 2 ≤ N → ∀ θ : ℝ,
      ‖expWeightedBirkhoffAvg N (fun x ↦ x + ρ) F θ - ∫ t in (0 : ℝ)..1, F t‖ ≤
        C_M / (N : ℝ) ^ M := by
  let Fc : ℝ → ℂ := Complex.ofRealCLM ∘ F
  obtain ⟨C_M, hC_pos, hC⟩ :=
    norm_expWeightedBirkhoffAvg_periodic_complex_sub_integral_le (F := Fc)
      (fun t ↦ congrArg Complex.ofReal (hper t)) (Complex.ofRealCLM.contDiff.comp hF) hρ M
  refine ⟨C_M, hC_pos, fun N hN θ ↦ ?_⟩
  have havg : expWeightedBirkhoffAvg N (fun x ↦ x + ρ) Fc θ =
      ((expWeightedBirkhoffAvg N (fun x ↦ x + ρ) F θ : ℝ) : ℂ) :=
    (map_clm_expWeightedBirkhoffAvg Complex.ofRealCLM N (fun x ↦ x + ρ) F θ).symm
  have hint : ∫ t in (0 : ℝ)..1, Fc t = ((∫ t in (0 : ℝ)..1, F t : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  have h := hC N hN θ; rwa [havg, hint, ← Complex.ofReal_sub, Complex.norm_real] at h

private lemma tendsto_of_norm_sub_le_div {E : Type*} [NormedAddCommGroup E] {a : ℕ → E} {L : E}
    {C : ℝ} (hbd : ∀ N : ℕ, 2 ≤ N → ‖a N - L‖ ≤ C / (N : ℝ)) : Tendsto a atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2] with N hN using hbd N hN

section FiniteDimensional
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Das–Sander–Yorke Super-Polynomial Convergence (finite-dimensional Banach periodic form)**
along a Diophantine shift $\rho$ satisfying $DC(\gamma, \tau)$. -/
theorem norm_expWeightedBirkhoffAvg_periodic_sub_integral_le {F : ℝ → E} {γ τ ρ : ℝ}
    (hper : Periodic F 1) (hF : ContDiff ℝ ∞ F) (hρ : Real.IsDiophantineWith γ τ ρ) (M : ℕ) :
    ∃ C_M > 0, ∀ N : ℕ, 2 ≤ N → ∀ θ : ℝ,
      ‖expWeightedBirkhoffAvg N (fun x ↦ x + ρ) F θ - ∫ t in (0 : ℝ)..1, F t‖ ≤
        C_M / (N : ℝ) ^ M := by
  let b := Module.finBasis ℝ E
  let φ : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i ↦ (b.coord i).toContinuousLinearMap
  have hex (i : Fin (Module.finrank ℝ E)) :=
    norm_expWeightedBirkhoffAvg_periodic_real_sub_integral_le (F := φ i ∘ F)
      (fun t ↦ congrArg (φ i) (hper t)) ((φ i).contDiff.comp hF) hρ M
  let C : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ Classical.choose (hex i)
  have hC_pos (i) : 0 < C i := (Classical.choose_spec (hex i)).1
  have hC_bd (i) := (Classical.choose_spec (hex i)).2
  let C_tot : ℝ := (∑ i : Fin (Module.finrank ℝ E), C i * ‖b i‖) + 1
  have hC_tot_pos : 0 < C_tot := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC_pos i).le (norm_nonneg _)) zero_lt_one
  have hint_F : IntervalIntegrable F volume 0 1 := hF.continuous.intervalIntegrable 0 1
  refine ⟨C_tot, hC_tot_pos, fun N hN θ ↦ ?_⟩
  set v : E := expWeightedBirkhoffAvg N (fun x ↦ x + ρ) F θ - ∫ t in (0 : ℝ)..1, F t
  have hφ_v (i) : φ i v = expWeightedBirkhoffAvg N (fun x ↦ x + ρ) (φ i ∘ F) θ -
      ∫ t in (0 : ℝ)..1, (φ i ∘ F) t := by
    rw [map_sub, map_clm_expWeightedBirkhoffAvg, ← (φ i).intervalIntegral_comp_comm hint_F]; rfl
  rw [← b.sum_repr v]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i ↦ (C i / (N : ℝ) ^ M) * ‖b i‖)
    fun i _ ↦ ?_).trans ?_)
  · change ‖(φ i v) • b i‖ ≤ (C i / (N : ℝ) ^ M) * ‖b i‖
    rw [norm_smul, Real.norm_eq_abs, ← Real.norm_eq_abs, hφ_v i]
    exact mul_le_mul_of_nonneg_right (hC_bd i N hN θ) (norm_nonneg _)
  · simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    gcongr; dsimp [C_tot]; linarith

/-- Convergence of `expWeightedBirkhoffAvg` to $\int_0^1 F(t)\,\mathrm{d}t$ for any $1$-periodic
$C^\infty$ observable $F : \mathbb{R} \to E$ along a Diophantine shift $\rho$. -/
theorem tendsto_expWeightedBirkhoffAvg_periodic {F : ℝ → E} {γ τ ρ : ℝ} (hper : Periodic F 1)
    (hF : ContDiff ℝ ∞ F) (hρ : Real.IsDiophantineWith γ τ ρ) (θ : ℝ) :
    Tendsto (fun N : ℕ ↦ expWeightedBirkhoffAvg N (fun x ↦ x + ρ) F θ) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, F t)) := by
  obtain ⟨C, -, hC⟩ := norm_expWeightedBirkhoffAvg_periodic_sub_integral_le hper hF hρ 1
  exact tendsto_of_norm_sub_le_div fun N hN ↦ by simpa using hC N hN θ

/-- **Das–Sander–Yorke Super-Polynomial Convergence on `UnitAddCircle`** for `circleRotation ρ`
under $DC(\gamma, \tau)$ whenever $t \mapsto f(t : \mathrm{UnitAddCircle})$ is $C^\infty$. -/
theorem norm_expWeightedBirkhoffAvg_circleRotation_sub_integral_le {f : UnitAddCircle → E}
    {γ τ ρ : ℝ} (hf : ContDiff ℝ ∞ (fun t : ℝ ↦ f (t : UnitAddCircle)))
    (hρ : Real.IsDiophantineWith γ τ ρ) (M : ℕ) :
    ∃ C_M > 0, ∀ N : ℕ, 2 ≤ N → ∀ z : UnitAddCircle,
      ‖expWeightedBirkhoffAvg N (circleRotation ρ) f z -
        ∫ w : UnitAddCircle, f w ∂AddCircle.haarAddCircle‖ ≤ C_M / (N : ℝ) ^ M := by
  let F : ℝ → E := fun t ↦ f (t : UnitAddCircle)
  have hper : Periodic F 1 := fun t ↦ by
    change f (((t + 1 : ℝ) : UnitAddCircle)) = f (t : UnitAddCircle); rw [AddCircle.coe_add_period]
  have hsemi : Semiconj ((↑) : ℝ → UnitAddCircle) (fun x : ℝ ↦ x + ρ) (circleRotation ρ) :=
    fun x ↦ by rw [circleRotation_coe, add_comm]
  have hint : ∫ w : UnitAddCircle, f w ∂AddCircle.haarAddCircle = ∫ t in (0 : ℝ)..1, F t := by
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
      ← AddCircle.intervalIntegral_preimage 1 0 f, zero_add]
  obtain ⟨C_M, hC_pos, hC⟩ := norm_expWeightedBirkhoffAvg_periodic_sub_integral_le hper hf hρ M
  refine ⟨C_M, hC_pos, fun N hN z ↦ ?_⟩
  induction z using QuotientAddGroup.induction_on with | _ θ =>
  rw [hsemi.expWeightedBirkhoffAvg_eq, hint]; exact hC N hN θ

/-- Pointwise convergence of `expWeightedBirkhoffAvg` under `Dynamics.circleRotation ρ` to the
Haar integral on `UnitAddCircle` under $DC(\gamma, \tau)$. -/
theorem tendsto_expWeightedBirkhoffAvg_circleRotation {f : UnitAddCircle → E} {γ τ ρ : ℝ}
    (hf : ContDiff ℝ ∞ (fun t : ℝ ↦ f (t : UnitAddCircle))) (hρ : Real.IsDiophantineWith γ τ ρ)
    (z : UnitAddCircle) :
    Tendsto (fun N : ℕ ↦ expWeightedBirkhoffAvg N (circleRotation ρ) f z) atTop
      (𝓝 (∫ w : UnitAddCircle, f w ∂AddCircle.haarAddCircle)) := by
  obtain ⟨C, -, hC⟩ := norm_expWeightedBirkhoffAvg_circleRotation_sub_integral_le hf hρ 1
  exact tendsto_of_norm_sub_le_div fun N hN ↦ by simpa using hC N hN z

/-- **Das–Sander–Yorke Super-Polynomial Convergence for Smoothly Conjugate Circle Maps**: if
$h : \mathrm{UnitAddCircle} \simeq_{\mathrm{t}} \mathrm{UnitAddCircle}$ satisfies
$h \circ R_\rho = T \circ h$ with $\rho$ satisfying $DC(\gamma, \tau)$, and
$t \mapsto f(h(t : \mathrm{UnitAddCircle}))$ is $C^\infty$, then $\mathcal{B}_N^T f(z)$ converges
to $\int f\,\mathrm{d}(h_* \mu_{\mathrm{Haar}})$ at rate $O_M(N^{-M})$ uniformly in $z$. -/
theorem norm_expWeightedBirkhoffAvg_semiconj_circleRotation_sub_integral_le
    {T : UnitAddCircle → UnitAddCircle} {h : UnitAddCircle ≃ₜ UnitAddCircle}
    {f : UnitAddCircle → E} {γ τ ρ : ℝ} (hsemi : Semiconj h (circleRotation ρ) T)
    (hρ : Real.IsDiophantineWith γ τ ρ)
    (hf : ContDiff ℝ ∞ (fun t : ℝ ↦ f (h (t : UnitAddCircle)))) (M : ℕ) :
    ∃ C_M > 0, ∀ N : ℕ, 2 ≤ N → ∀ z : UnitAddCircle,
      ‖expWeightedBirkhoffAvg N T f z -
        ∫ w : UnitAddCircle, f w ∂(Measure.map h AddCircle.haarAddCircle)‖ ≤
        C_M / (N : ℝ) ^ M := by
  have hg_cont : Continuous (f ∘ h) := continuous_coinduced_dom.mpr hf.continuous
  have hf_cont : Continuous f := by
    rw [show f = (f ∘ h) ∘ h.symm from funext fun w ↦ by simp]; exact hg_cont.comp h.symm.continuous
  have hint : ∫ w : UnitAddCircle, f w ∂(Measure.map h AddCircle.haarAddCircle) =
      ∫ u : UnitAddCircle, (f ∘ h) u ∂AddCircle.haarAddCircle :=
    integral_map h.continuous.aemeasurable hf_cont.aestronglyMeasurable
  obtain ⟨C_M, hC_pos, hC⟩ :=
    norm_expWeightedBirkhoffAvg_circleRotation_sub_integral_le (f := f ∘ h) hf hρ M
  refine ⟨C_M, hC_pos, fun N hN z ↦ ?_⟩
  rw [← h.apply_symm_apply z, hsemi.expWeightedBirkhoffAvg_eq, hint]; exact hC N hN (h.symm z)

/-- Convergence of `expWeightedBirkhoffAvg` to $\int f\,\mathrm{d}(h_* \mu_{\mathrm{Haar}})$ for
circle maps conjugate via $h$ to a Diophantine rotation $R_\rho$ whenever
$t \mapsto f(h(t : \mathrm{UnitAddCircle}))$ is $C^\infty$. -/
theorem tendsto_expWeightedBirkhoffAvg_semiconj_circleRotation {T : UnitAddCircle → UnitAddCircle}
    {h : UnitAddCircle ≃ₜ UnitAddCircle} {f : UnitAddCircle → E} {γ τ ρ : ℝ}
    (hsemi : Semiconj h (circleRotation ρ) T) (hρ : Real.IsDiophantineWith γ τ ρ)
    (hf : ContDiff ℝ ∞ (fun t : ℝ ↦ f (h (t : UnitAddCircle)))) (z : UnitAddCircle) :
    Tendsto (fun N : ℕ ↦ expWeightedBirkhoffAvg N T f z) atTop
      (𝓝 (∫ w : UnitAddCircle, f w ∂(Measure.map h AddCircle.haarAddCircle))) := by
  obtain ⟨C, -, hC⟩ :=
    norm_expWeightedBirkhoffAvg_semiconj_circleRotation_sub_integral_le hsemi hρ hf 1
  exact tendsto_of_norm_sub_le_div fun N hN ↦ by simpa using hC N hN z

end FiniteDimensional

/-- **Das–Sander–Yorke Super-Polynomial Convergence ($\mathbb{R} \times \mathbb{R}$-valued periodic
form)** along a Diophantine shift $\rho$ satisfying $DC(\gamma, \tau)$. -/
theorem norm_expWeightedBirkhoffAvg_periodic_prod_sub_integral_le {F : ℝ → ℝ × ℝ} {γ τ ρ : ℝ}
    (hper : Periodic F 1) (hF : ContDiff ℝ ∞ F) (hρ : Real.IsDiophantineWith γ τ ρ) (M : ℕ) :
    ∃ C_M > 0, ∀ N : ℕ, 2 ≤ N → ∀ θ : ℝ,
      ‖expWeightedBirkhoffAvg N (fun x ↦ x + ρ) F θ - ∫ t in (0 : ℝ)..1, F t‖ ≤
        C_M / (N : ℝ) ^ M :=
  norm_expWeightedBirkhoffAvg_periodic_sub_integral_le hper hF hρ M
end DiophantineSuperconvergence

/-! ### 5. Rational Breakdown vs. Diophantine Superconvergence Sharpness -/

section Sharpness

/-- The unit-period space average of $\theta \mapsto \cos(4\pi\theta)$ on $[0, 1]$ vanishes. -/
theorem integral_cos_four_pi_zero_one : (∫ t in (0 : ℝ)..1, Real.cos (4 * Real.pi * t)) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.sin (4 * Real.pi * s) / (4 * Real.pi))
        (Real.cos (4 * Real.pi * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * s) (4 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
    exact (((Real.hasDerivAt_sin (4 * Real.pi * t)).comp t h1).div_const
      (4 * Real.pi)).congr_deriv (mul_div_cancel_right₀ _ (by positivity))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  have hsin4 : Real.sin (4 * Real.pi) = 0 := by simpa using Real.sin_int_mul_pi 4
  rw [mul_one, hsin4, mul_zero, Real.sin_zero, zero_div, sub_self]

private lemma iterate_add_half_zero : ∀ n : ℕ, (fun x : ℝ ↦ x + 1 / 2)^[n] 0 = (n : ℝ) / 2
  | 0 => by simp
  | n + 1 => by rw [Function.iterate_succ_apply', iterate_add_half_zero n]; push_cast; ring

/-- Under the rational shift $\rho = 1 / 2$, `expWeightedBirkhoffAvg` of $\cos(4\pi\theta)$ at
$\theta = 0$ equals $1$ for every horizon $N \ge 2$. -/
theorem expWeightedBirkhoffAvg_half_cos_four_pi {N : ℕ} (hN : 2 ≤ N) :
    expWeightedBirkhoffAvg N (fun x : ℝ ↦ x + 1 / 2)
      (fun θ : ℝ ↦ Real.cos (4 * Real.pi * θ)) 0 = 1 := by
  have horb : ∀ n : ℕ, Real.cos (4 * Real.pi * ((fun x : ℝ ↦ x + 1 / 2)^[n] 0)) = 1 := fun n ↦ by
    rw [iterate_add_half_zero n,
      show 4 * Real.pi * ((n : ℝ) / 2) = 0 + (n : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
  rw [expWeightedBirkhoffAvg_def]; simp_rw [horb, smul_eq_mul, mul_one]
  exact sum_birkhoffNormWeight_eq_one hN

/-- **Hypothesis sharpness**: at $\rho = 1 / 2$, `expWeightedBirkhoffAvg` of $\cos(4\pi\theta)$ at
$0$ fails to converge to $\int_0^1 \cos(4\pi t)\,\mathrm{d}t$. -/
theorem not_tendsto_expWeightedBirkhoffAvg_half_cos_four_pi :
    ¬ Tendsto (fun N : ℕ ↦ expWeightedBirkhoffAvg N (fun x : ℝ ↦ x + 1 / 2)
      (fun θ : ℝ ↦ Real.cos (4 * Real.pi * θ)) 0)
      atTop (𝓝 (∫ t in (0 : ℝ)..1, Real.cos (4 * Real.pi * t))) := by
  rw [integral_cos_four_pi_zero_one]; intro h0
  have h1 : Tendsto (fun N : ℕ ↦ expWeightedBirkhoffAvg N (fun x : ℝ ↦ x + 1 / 2)
      (fun θ : ℝ ↦ Real.cos (4 * Real.pi * θ)) 0) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 2] with N hN
      exact (expWeightedBirkhoffAvg_half_cos_four_pi hN).symm)
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

/-- **Intended-domain Diophantine witness**: along $\rho = \sqrt{2} - 1$, `expWeightedBirkhoffAvg`
of $\cos(4\pi\theta)$ decays at rate $O_M(N^{-M})$ uniformly over $\theta \in \mathbb{R}$. -/
theorem exists_bound_expWeightedBirkhoffAvg_sqrt_two_sub_one_cos_four_pi (M : ℕ) :
    ∃ C_M > 0, ∀ N : ℕ, 2 ≤ N → ∀ θ : ℝ,
      |expWeightedBirkhoffAvg N (fun x : ℝ ↦ x + (Real.sqrt 2 - 1))
        (fun s : ℝ ↦ Real.cos (4 * Real.pi * s)) θ| ≤ C_M / (N : ℝ) ^ M := by
  have hper : Periodic (fun s : ℝ ↦ Real.cos (4 * Real.pi * s)) 1 := fun s ↦ by
    dsimp only
    rw [show 4 * Real.pi * (s + 1) = 4 * Real.pi * s + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hcd : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.cos (4 * Real.pi * s)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  obtain ⟨C_M, hC_pos, hC⟩ := norm_expWeightedBirkhoffAvg_periodic_real_sub_integral_le hper hcd
    (Real.isDiophantineWith_sqrt_two_sub_one le_rfl) M
  refine ⟨C_M, hC_pos, fun N hN θ ↦ ?_⟩
  have h := hC N hN θ; rwa [integral_cos_four_pi_zero_one, sub_zero, Real.norm_eq_abs] at h

end Sharpness
end Dynamics
