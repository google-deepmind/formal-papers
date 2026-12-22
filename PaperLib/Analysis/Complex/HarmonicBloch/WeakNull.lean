module

public import PaperLib.Analysis.Complex.HarmonicBloch.Basic
public import PaperLib.Analysis.Complex.HarmonicBloch.RadialWeight
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Sequences

/-!
# Weak-Null Normalized Monomials and Weight-Ratio Criterion on $\mathcal{HB}(\alpha)$

Establishes the exact harmonic $\alpha$-Bloch norms and asymptotics of the symmetric harmonic
monomials $u_n(z) = z^n + \bar z^n$ for $\alpha > 0$, defines their unit-normalized counterparts
in $\mathcal{HB}(\alpha)$ and $\mathcal{HB}_0(\alpha)$, proves lacunary Cesàro annihilation and
compact-operator annihilation along normalized symmetric monomials, introduces the analytic
rational Bloch test family, and derives the necessary weighted-distortion ratio bound for bounded
composition operators on $\mathcal{HB}_0(\alpha)$ and $\mathcal{HB}(\alpha)$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Complex.HarmonicBlochSpace.seminorm_symmMonomial_of_one_le`,
  `Complex.HarmonicBlochSpace.norm_symmMonomial_of_one_le`,
  `Complex.HarmonicBlochSpace.norm_symmMonomial_pos`,
  `Complex.HarmonicBlochSpace.tendsto_rpow_mul_norm_symmMonomial`:
  exact seminorm, norm, positivity, and peak asymptotics of `symmMonomial hα.le n` for
  `α > 0` and `1 ≤ n`.
* `Complex.HarmonicBlochSpace.normSymmMonomial`,
  `Complex.HarmonicBlochSpace.littleNormSymmMonomial`,
  `Complex.HarmonicBlochSpace.harmonicBlochWeight_normSymmMonomial_eq`,
  `Complex.HarmonicBlochSpace.harmonicBlochWeight_normSymmMonomial_ge_on_annulus`:
  unit-normalized symmetric harmonic monomials in $\mathcal{HB}(\alpha)$ and
  $\mathcal{HB}_0(\alpha)$, exact weight formula, and annular lower bound on $[r_n, r_{n+1}]$.
* `Complex.HarmonicBlochSpace.exists_lacunary_cesaro_norm_normSymmMonomial_le`,
  `Complex.HarmonicBlochSpace.tendsto_compact_normSymmMonomial_zero`,
  `Complex.HarmonicBlochSpace.tendsto_compact_littleNormSymmMonomial_zero`:
  uniform $O(1/N)$ Cesàro norm decay along lacunary subsequences and annihilation by every
  compact operator on $\mathcal{HB}(\alpha)$ and $\mathcal{HB}_0(\alpha)$.
* `Complex.HarmonicBlochSpace.blochRationalTestFun`,
  `Complex.HarmonicBlochSpace.blochRationalTest`,
  `Complex.HarmonicBlochSpace.bloWeightRatio_le_of_littleComp_le`,
  `Complex.HarmonicBlochSpace.bloWeightRatio_le_of_compCLM`,
  `Complex.HarmonicBlochSpace.bloWeightRatio_le_of_littleCompCLM`:
  analytic rational test functions in $\mathcal{HB}_0(\alpha)$ and the necessary weight-ratio
  bound for boundedness of composition operators.

## References

* Y. Estaremi, S. Esmaeili, A. Ebadian, *Essential norm of composition operators Harmonic Bloch
  spaces*, arXiv:2202.04326 (2022) (source licensed under CC0 1.0).
-/

public section

namespace Complex

open Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate Real

namespace HarmonicBlochSpace

/-! ### Private Helpers -/

section Helpers

private lemma one_sub_norm_sq_pos' {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma harmonicBlochWeight_add_le' (α : ℝ) {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    harmonicBlochWeight α (fun w ↦ f₁ w + f₂ w) z ≤
      harmonicBlochWeight α f₁ z + harmonicBlochWeight α f₂ z := by
  rw [harmonicBlochWeight_apply, harmonicBlochWeight_apply, harmonicBlochWeight_apply,
    planarWirtingerDeriv_add h₁ h₂, planarWirtingerDerivBar_add h₁ h₂]
  nlinarith [norm_add_le (planarWirtingerDeriv f₁ z) (planarWirtingerDeriv f₂ z),
    norm_add_le (planarWirtingerDerivBar f₁ z) (planarWirtingerDerivBar f₂ z),
    Real.rpow_nonneg (one_sub_norm_sq_pos' hz).le α]

private lemma sum_apply_hb {ι : Type*} {α : ℝ} (s : Finset ι)
    (f : ι → HarmonicBlochSpace α) (z : ℂ) : (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma harmonicBlochWeight_sum_le {ι : Type*} (α : ℝ) (s : Finset ι)
    (f : ι → HarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight α (⇑(∑ i ∈ s, f i)) z ≤ ∑ i ∈ s, harmonicBlochWeight α (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : (⇑(0 : HarmonicBlochSpace α) : ℂ → ℂ) = 0 := funext zero_apply
    rw [Finset.sum_empty, Finset.sum_empty, hzero]
    simp [harmonicBlochWeight_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfun : (⇑(f a + ∑ i ∈ s, f i) : ℂ → ℂ) = fun w ↦ f a w + (∑ i ∈ s, f i) w := rfl
    rw [hfun]
    have hadd := harmonicBlochWeight_add_le' α hz ((f a).differentiableAt_real hz)
      ((∑ i ∈ s, f i).differentiableAt_real hz)
    linarith

private lemma lacunary_ge_two {m : ℕ → ℕ} (hm0 : 2 ≤ m 0)
    (hm_lac : ∀ k : ℕ, 2 * m k ≤ m (k + 1)) (k : ℕ) : 2 ≤ m k := by
  induction k with
  | zero => exact hm0
  | succ k ih => have hk := hm_lac k; omega

private lemma lacunary_mono {m : ℕ → ℕ} (hm_lac : ∀ k : ℕ, 2 * m k ≤ m (k + 1)) :
    Monotone m :=
  monotone_nat_of_le_succ fun k ↦ by linarith [hm_lac k]

private lemma tendsto_cesaro_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : ℕ → E} {y : E} (hu : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) • ∑ k ∈ Finset.range N, u k) atTop (𝓝 y) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hu (ε / 2) (half_pos hε)
  let B₀ : ℝ := ∑ k ∈ Finset.range K₀, ‖u k - y‖
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * B₀ / ε)
  refine ⟨max 1 (max K₀ N₁), fun N hN ↦ ?_⟩
  have hN_pos : 1 ≤ N := (le_max_left _ _).trans hN
  have hK₀N : K₀ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN₁N : N₁ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN_real : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_y : ((N : ℂ)⁻¹) • ∑ _k ∈ Finset.range N, y = y := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ N y, smul_smul,
      inv_mul_cancel₀ hN_ne, one_smul]
  have hdiff : ((N : ℂ)⁻¹) • (∑ k ∈ Finset.range N, u k) - y =
      ((N : ℂ)⁻¹) • ∑ k ∈ Finset.range N, (u k - y) := by
    conv_lhs => rw [← hsum_y]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  have htail : ‖∑ k ∈ Finset.Ico K₀ N, (u k - y)‖ ≤ (N - K₀ : ℕ) * (ε / 2) := by
    calc ‖∑ k ∈ Finset.Ico K₀ N, (u k - y)‖
        ≤ ∑ k ∈ Finset.Ico K₀ N, ‖u k - y‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Ico K₀ N, (ε / 2) := Finset.sum_le_sum fun k hk ↦ by
          simpa [dist_eq_norm] using (hK₀ k (Finset.mem_Ico.mp hk).1).le
      _ = (N - K₀ : ℕ) * (ε / 2) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hnorm_sum : ‖∑ k ∈ Finset.range N, (u k - y)‖ ≤ B₀ + (N : ℝ) * (ε / 2) := by
    rw [← Finset.sum_range_add_sum_Ico _ hK₀N]
    have hNK : ((N - K₀ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N K₀
    linarith [norm_add_le (∑ k ∈ Finset.range K₀, (u k - y)) (∑ k ∈ Finset.Ico K₀ N, (u k - y)),
      norm_sum_le (Finset.range K₀) (fun k ↦ u k - y),
      mul_le_mul_of_nonneg_right hNK (by positivity : 0 ≤ ε / 2)]
  have hB_lt : B₀ / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hN_real]
    have h2 : 2 * B₀ < (N : ℝ) * ε := (div_lt_iff₀ hε).mp (hN₁.trans_le (by exact_mod_cast hN₁N))
    linarith
  rw [dist_eq_norm, hdiff, norm_smul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, (u k - y)‖
      ≤ (N : ℝ)⁻¹ * (B₀ + (N : ℝ) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr hN_real.le)
    _ = B₀ / (N : ℝ) + ε / 2 := by field_simp [hN_real.ne']
    _ < ε := by linarith

private lemma tendsto_compact_of_lacunary_cesaro {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : ℕ → E) (hf_bd : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1)
    (hces : ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ → ℕ}, 2 ≤ m 0 → (∀ k : ℕ, 2 * m k ≤ m (k + 1)) →
      ∀ N : ℕ, 1 ≤ N → ‖((N : ℂ)⁻¹) • ∑ k ∈ Finset.range N, f (m k)‖ ≤ C / (N : ℝ))
    {K : E →L[ℂ] E} (hK : IsCompactOperator K) :
    Tendsto (fun n : ℕ ↦ ‖K (f n)‖) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hstep : ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ ε ≤ ‖K (f n)‖ := fun M ↦ by
    obtain ⟨n, hnM, hdist⟩ := hfreq M
    exact ⟨n, hnM, by simpa [dist_eq_norm, norm_norm] using hdist⟩
  let m : ℕ → ℕ :=
    Nat.rec (Classical.choose (hstep 2)) (fun _ prev ↦ Classical.choose (hstep (2 * prev)))
  have hm0 : 2 ≤ m 0 := (Classical.choose_spec (hstep 2)).1
  have hm_lac : ∀ k : ℕ, 2 * m k ≤ m (k + 1) :=
    fun k ↦ (Classical.choose_spec (hstep (2 * m k))).1
  have hm_norm : ∀ k : ℕ, ε ≤ ‖K (f (m k))‖ := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hstep 2)).2
    | succ k => exact (Classical.choose_spec (hstep (2 * m k))).2
  obtain ⟨S, hS_cpt, hS_sub⟩ := hK.image_closedBall_subset_compact (1 : ℝ)
  have hmemS : ∀ k : ℕ, K (f (m k)) ∈ S := fun k ↦ hS_sub ⟨f (m k),
    mem_closedBall_zero_iff.mpr (hf_bd _ (by have := lacunary_ge_two hm0 hm_lac k; omega)), rfl⟩
  obtain ⟨y, _, φ, hφ_mono, hy_lim⟩ := hS_cpt.tendsto_subseq hmemS
  have hy_norm : ε ≤ ‖y‖ :=
    ge_of_tendsto hy_lim.norm (Eventually.of_forall fun k ↦ hm_norm (φ k))
  let m' : ℕ → ℕ := fun k ↦ m (φ k)
  have hy_lim' : Tendsto (fun k ↦ K (f (m' k))) atTop (𝓝 y) := hy_lim
  have hm'0 : 2 ≤ m' 0 := hm0.trans (lacunary_mono hm_lac (Nat.zero_le _))
  have hm'_lac : ∀ k : ℕ, 2 * m' k ≤ m' (k + 1) :=
    fun k ↦ (hm_lac (φ k)).trans (lacunary_mono hm_lac (hφ_mono (Nat.lt_succ_self k)))
  obtain ⟨C, _, hC⟩ := hces
  let A : ℕ → E := fun N ↦ ((N : ℂ)⁻¹) • ∑ k ∈ Finset.range N, f (m' k)
  have hA_zero : Tendsto A atTop (𝓝 0) :=
    squeeze_zero_norm' (eventually_ge_atTop 1 |>.mono fun N hN ↦ hC hm'0 hm'_lac N hN)
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
  have hKA_zero : Tendsto (fun N ↦ K (A N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (K.continuous.tendsto 0).comp hA_zero
  have hKA_y : Tendsto (fun N ↦ K (A N)) atTop (𝓝 y) :=
    (tendsto_cesaro_of_tendsto hy_lim').congr fun N ↦ by dsimp only [A]; rw [map_smul, map_sum]
  have hy0 : y = 0 := tendsto_nhds_unique hKA_y hKA_zero
  rw [hy0, norm_zero] at hy_norm
  linarith

end Helpers

/-! ### 1. Exact Norms and Normalized Symmetric Harmonic Monomials -/

section NormalizedMonomials

/-- Exact pointwise harmonic $\alpha$-Bloch weight of `symmMonomial hα n` inside
`Metric.ball (0 : ℂ) 1`. -/
theorem harmonicBlochWeight_symmMonomial_eq {α : ℝ} (hα : 0 ≤ α) (n : ℕ) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight α (symmMonomial hα n) w =
      2 * (n : ℝ) * harmonicBlochRadialWeight n α ‖w‖ := by
  rw [harmonicBlochWeight_apply, planarWirtingerDeriv_symmMonomial_of_mem hα n hw,
    planarWirtingerDerivBar_symmMonomial_of_mem hα n hw, norm_mul, norm_mul,
    Complex.norm_natCast, norm_pow, norm_pow, norm_star, harmonicBlochRadialWeight_apply]
  ring

/-- Exact seminorm of the symmetric harmonic monomial `symmMonomial hα.le n` for `α > 0` and
`1 ≤ n`. -/
theorem seminorm_symmMonomial_of_one_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    (symmMonomial hα.le n).seminorm =
      2 * (n : ℝ) * harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α) := by
  refine le_antisymm ?_ ?_
  · refine (seminorm_le_iff _).mpr fun w hw ↦ ?_
    rw [harmonicBlochWeight_symmMonomial_eq hα.le n hw]
    exact mul_le_mul_of_nonneg_left
      (harmonicBlochRadialWeight_le_peak hn hα (norm_nonneg w) (mem_ball_zero_iff.mp hw).le)
      (by positivity)
  · set r : ℝ := harmonicBlochRadialPeak n α
    have hr0 : 0 ≤ r := harmonicBlochRadialPeak_nonneg n α
    have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]
      exact harmonicBlochRadialPeak_lt_one n hα
    have hle := (symmMonomial hα.le n).harmonicBlochWeight_le_seminorm hr_mem
    rwa [harmonicBlochWeight_symmMonomial_eq hα.le n hr_mem,
      Complex.norm_of_nonneg hr0] at hle

/-- Exact norm of `symmMonomial hα.le n` for `α > 0` and `1 ≤ n`. -/
theorem norm_symmMonomial_of_one_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ‖symmMonomial hα.le n‖ =
      2 * (n : ℝ) * harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α) := by
  rw [norm_eq_norm_zero_add_seminorm,
    symmMonomial_apply_of_mem hα.le n (mem_ball_self one_pos),
    zero_pow (by omega), star_zero, zero_pow (by omega), add_zero, norm_zero, zero_add,
    seminorm_symmMonomial_of_one_le hα hn]

/-- Strict positivity of `‖symmMonomial hα.le n‖` for `α > 0` and `1 ≤ n`. -/
theorem norm_symmMonomial_pos {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    0 < ‖symmMonomial hα.le n‖ := by
  rw [norm_symmMonomial_of_one_le hα hn]
  exact mul_pos (mul_pos two_pos (by positivity)) (harmonicBlochRadialWeight_peak_pos hn hα)

/-- Asymptotic growth rate `n ^ (α - 1) * ‖symmMonomial hα.le n‖ → 2 * (2α / e) ^ α` for
`α > 0`. -/
theorem tendsto_rpow_mul_norm_symmMonomial {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α - 1) * ‖symmMonomial hα.le n‖) atTop
      (𝓝 (2 * (2 * α / Real.exp 1) ^ α)) := by
  have heq :
      (fun n : ℕ ↦ (n : ℝ) ^ (α - 1) * ‖symmMonomial hα.le n‖) =ᶠ[atTop]
      (fun n : ℕ ↦
        2 * ((n : ℝ) ^ α * harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [norm_symmMonomial_of_one_le hα hn,
      show (n : ℝ) ^ (α - 1) * (2 * (n : ℝ) * harmonicBlochRadialWeight n α
        (harmonicBlochRadialPeak n α)) = 2 * (((n : ℝ) ^ (α - 1) * (n : ℝ) ^ (1 : ℝ)) *
        harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α)) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hn_pos, sub_add_cancel]
  exact ((tendsto_rpow_mul_harmonicBlochRadialWeight_peak hα).const_mul 2).congr' heq.symm

/-- Unit-normalized symmetric harmonic monomial in `HarmonicBlochSpace α`. -/
noncomputable def normSymmMonomial {α : ℝ} (hα : 0 < α) (n : ℕ) : HarmonicBlochSpace α :=
  (‖symmMonomial hα.le n‖⁻¹ : ℂ) • symmMonomial hα.le n

/-- Definitional unfolding of `HarmonicBlochSpace.normSymmMonomial`. -/
lemma normSymmMonomial_def {α : ℝ} (hα : 0 < α) (n : ℕ) :
    normSymmMonomial hα n = (‖symmMonomial hα.le n‖⁻¹ : ℂ) • symmMonomial hα.le n := by
  rw [normSymmMonomial]

/-- Pointwise evaluation of `HarmonicBlochSpace.normSymmMonomial` inside
`Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma normSymmMonomial_apply_of_mem {α : ℝ} (hα : 0 < α) (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    normSymmMonomial hα n z =
      (‖symmMonomial hα.le n‖ : ℂ)⁻¹ * (z ^ n + (star z) ^ n) := by
  rw [normSymmMonomial_def, smul_apply, symmMonomial_apply_of_mem hα.le n hz]

/-- `normSymmMonomial hα n` has unit norm for `α > 0` and `1 ≤ n`. -/
theorem norm_normSymmMonomial_of_one_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ‖normSymmMonomial hα n‖ = 1 := by
  rw [normSymmMonomial_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_symmMonomial_pos hα hn).ne'

/-- `normSymmMonomial hα n` belongs to `littleHarmonicBlochSubmodule α` for `α > 0`. -/
theorem normSymmMonomial_mem_littleHarmonicBlochSubmodule {α : ℝ} (hα : 0 < α) (n : ℕ) :
    normSymmMonomial hα n ∈ littleHarmonicBlochSubmodule α := by
  rw [normSymmMonomial_def]
  exact Submodule.smul_mem _ _ (symmMonomial_mem_littleHarmonicBlochSubmodule hα n)

/-- Unit-normalized symmetric harmonic monomial in `LittleHarmonicBlochSpace α`. -/
noncomputable def littleNormSymmMonomial {α : ℝ} (hα : 0 < α) (n : ℕ) :
    LittleHarmonicBlochSpace α :=
  ⟨normSymmMonomial hα n, normSymmMonomial_mem_littleHarmonicBlochSubmodule hα n⟩

/-- Definitional unfolding of `HarmonicBlochSpace.littleNormSymmMonomial`. -/
lemma littleNormSymmMonomial_def {α : ℝ} (hα : 0 < α) (n : ℕ) :
    littleNormSymmMonomial hα n =
      ⟨normSymmMonomial hα n, normSymmMonomial_mem_littleHarmonicBlochSubmodule hα n⟩ := by
  rw [littleNormSymmMonomial]

/-- Coercion of `littleNormSymmMonomial hα n` to `HarmonicBlochSpace α`. -/
@[simp, grind =]
lemma coe_littleNormSymmMonomial {α : ℝ} (hα : 0 < α) (n : ℕ) :
    (littleNormSymmMonomial hα n : HarmonicBlochSpace α) = normSymmMonomial hα n := by
  rw [littleNormSymmMonomial_def]

/-- `littleNormSymmMonomial hα n` has unit norm for `α > 0` and `1 ≤ n`. -/
theorem norm_littleNormSymmMonomial_of_one_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ‖littleNormSymmMonomial hα n‖ = 1 := by
  rw [← Submodule.norm_coe, coe_littleNormSymmMonomial]
  exact norm_normSymmMonomial_of_one_le hα hn

/-- Exact pointwise harmonic $\alpha$-Bloch weight of `normSymmMonomial hα n` inside
`Metric.ball (0 : ℂ) 1`. -/
theorem harmonicBlochWeight_normSymmMonomial_eq {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight α (normSymmMonomial hα n) w =
      harmonicBlochRadialWeight n α ‖w‖ /
        harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α) := by
  let c : ℂ := (‖symmMonomial hα.le n‖⁻¹ : ℂ)
  have heq : EqOn (normSymmMonomial hα n) (fun z ↦ c * symmMonomial hα.le n z) (ball 0 1) :=
    fun z _ ↦ by rw [normSymmMonomial_def, smul_apply]
  have hwt : harmonicBlochWeight α (fun z ↦ c * symmMonomial hα.le n z) w =
      ‖c‖ * harmonicBlochWeight α (symmMonomial hα.le n) w := by
    rw [harmonicBlochWeight_apply, planarWirtingerDeriv_const_mul_apply,
      planarWirtingerDerivBar_const_mul_apply, norm_mul, norm_mul, harmonicBlochWeight_apply]
    ring
  rw [harmonicBlochWeight_congr α heq hw, hwt,
    harmonicBlochWeight_symmMonomial_eq hα.le n hw]
  have hc : ‖c‖ = ‖symmMonomial hα.le n‖⁻¹ := by
    dsimp only [c]
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  rw [hc, norm_symmMonomial_of_one_le hα hn]
  field_simp [hn_pos.ne']

/-- Lower bound on `harmonicBlochWeight α (normSymmMonomial hα n) w` across the peak annulus
`r_n(α) ≤ ‖w‖ ≤ r_{n+1}(α)`. -/
theorem harmonicBlochWeight_normSymmMonomial_ge_on_annulus {α : ℝ} (hα : 0 < α) {n : ℕ}
    (hn : 1 ≤ n) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hlo : harmonicBlochRadialPeak n α ≤ ‖w‖)
    (hhi : ‖w‖ ≤ harmonicBlochRadialPeak (n + 1) α) :
    harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α) /
        harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α) ≤
      harmonicBlochWeight α (normSymmMonomial hα n) w := by
  rw [harmonicBlochWeight_normSymmMonomial_eq hα hn hw]
  exact div_le_div_of_nonneg_right
    (isMinOn_harmonicBlochRadialWeight_peak_succ hn hα ⟨hlo, hhi⟩)
    (harmonicBlochRadialWeight_peak_pos hn hα).le

end NormalizedMonomials

/-! ### 2. Lacunary Cesàro Annihilation and Compact Operator Annihilation -/

section LacunaryAndCompact

/-- Uniform $O(1/N)$ Cesàro norm decay along any lacunary subsequence of normalized symmetric
harmonic monomials for `α > 0`. -/
theorem exists_lacunary_cesaro_norm_normSymmMonomial_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ → ℕ}, 2 ≤ m 0 → (∀ k : ℕ, 2 * m k ≤ m (k + 1)) →
      ∀ N : ℕ, 1 ≤ N →
        ‖((N : ℂ)⁻¹) • ∑ k ∈ Finset.range N, normSymmMonomial hα (m k)‖ ≤ C / (N : ℝ) := by
  obtain ⟨C, hC_nn, hC_sum⟩ := exists_lacunary_sum_harmonicBlochRadialWeight_div_peak_le hα
  refine ⟨C, hC_nn, fun {m} hm0 hm_lac N hN ↦ ?_⟩
  set S : HarmonicBlochSpace α := ∑ k ∈ Finset.range N, normSymmMonomial hα (m k)
  have hS0 : S 0 = 0 := by
    dsimp only [S]
    rw [sum_apply_hb]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hmk : 2 ≤ m k := lacunary_ge_two hm0 hm_lac k
    rw [normSymmMonomial_apply_of_mem hα (m k) (mem_ball_self one_pos),
      zero_pow (by omega), star_zero, zero_pow (by omega), add_zero, mul_zero]
  have hS_sem : S.seminorm ≤ C := (seminorm_le_iff _).mpr fun w hw ↦
    (harmonicBlochWeight_sum_le α (Finset.range N) (fun k ↦ normSymmMonomial hα (m k)) hw).trans
      (by
        have h_eq : ∑ k ∈ Finset.range N, harmonicBlochWeight α (normSymmMonomial hα (m k)) w =
            ∑ k ∈ Finset.range N, harmonicBlochRadialWeight (m k) α ‖w‖ /
              harmonicBlochRadialWeight (m k) α (harmonicBlochRadialPeak (m k) α) :=
          Finset.sum_congr rfl fun k _ ↦
            harmonicBlochWeight_normSymmMonomial_eq hα
              (by have := lacunary_ge_two hm0 hm_lac k; omega) hw
        rw [h_eq]
        exact hC_sum hm0 hm_lac N ‖w‖ (norm_nonneg w) (mem_ball_zero_iff.mp hw))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [norm_smul, norm_inv, Complex.norm_natCast, norm_eq_norm_zero_add_seminorm, hS0,
    norm_zero, zero_add, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hS_sem hN_pos.le

/-- Every compact operator on `HarmonicBlochSpace α` (`α > 0`) maps the normalized symmetric
harmonic monomials weakly-to-norm zero. -/
theorem tendsto_compact_normSymmMonomial_zero {α : ℝ} (hα : 0 < α)
    {K : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α} (hK : IsCompactOperator K) :
    Tendsto (fun n : ℕ ↦ ‖K (normSymmMonomial hα n)‖) atTop (𝓝 0) :=
  tendsto_compact_of_lacunary_cesaro (normSymmMonomial hα)
    (fun _ hn ↦ (norm_normSymmMonomial_of_one_le hα hn).le)
    (exists_lacunary_cesaro_norm_normSymmMonomial_le hα) hK

/-- Every compact operator on `LittleHarmonicBlochSpace α` (`α > 0`) sends
`littleNormSymmMonomial hα n` to zero in norm. -/
theorem tendsto_compact_littleNormSymmMonomial_zero {α : ℝ} (hα : 0 < α)
    {K : LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α}
    (hK : IsCompactOperator K) :
    Tendsto (fun n : ℕ ↦ ‖K (littleNormSymmMonomial hα n)‖) atTop (𝓝 0) := by
  refine tendsto_compact_of_lacunary_cesaro (littleNormSymmMonomial hα)
    (fun _ hn ↦ (norm_littleNormSymmMonomial_of_one_le hα hn).le) ?_ hK
  obtain ⟨C, hC_nn, hC⟩ := exists_lacunary_cesaro_norm_normSymmMonomial_le hα
  refine ⟨C, hC_nn, fun {m} hm0 hm_lac N hN ↦ ?_⟩
  rw [← Submodule.norm_coe, Submodule.coe_smul, Submodule.coe_sum]
  simp only [coe_littleNormSymmMonomial]
  exact hC hm0 hm_lac N hN

end LacunaryAndCompact

/-! ### 3. Analytic Rational Bloch Test Family and Weight-Ratio Criterion -/

section RationalTestAndWeightRatio

/-- Analytic rational test function
$f_{a, \alpha}(z) = (1 - |a|^2)^{m(\alpha) + 1 - \alpha} (1 - \bar a z)^{-m(\alpha)}$,
where $m(\alpha) = \max(1, \lceil \alpha \rceil)$. -/
noncomputable def blochRationalTestFun (α : ℝ) (a : ℂ) (z : ℂ) : ℂ :=
  (((1 - ‖a‖ ^ 2) ^ ((max 1 (Nat.ceil α) : ℝ) + 1 - α) : ℝ) : ℂ) *
    ((1 - star a * z) ^ max 1 (Nat.ceil α))⁻¹

/-- Definitional unfolding of `HarmonicBlochSpace.blochRationalTestFun`. -/
lemma blochRationalTestFun_def (α : ℝ) (a z : ℂ) :
    blochRationalTestFun α a z =
      (((1 - ‖a‖ ^ 2) ^ ((max 1 (Nat.ceil α) : ℝ) + 1 - α) : ℝ) : ℂ) *
        ((1 - star a * z) ^ max 1 (Nat.ceil α))⁻¹ := by
  rw [blochRationalTestFun]

/-- Pointwise evaluation of `HarmonicBlochSpace.blochRationalTestFun`. -/
@[simp, grind =]
lemma blochRationalTestFun_apply (α : ℝ) (a z : ℂ) :
    blochRationalTestFun α a z =
      (((1 - ‖a‖ ^ 2) ^ ((max 1 (Nat.ceil α) : ℝ) + 1 - α) : ℝ) : ℂ) *
        ((1 - star a * z) ^ max 1 (Nat.ceil α))⁻¹ := by
  rw [blochRationalTestFun_def]

/-- Evaluation of `blochRationalTestFun α a` at `0`. -/
lemma blochRationalTestFun_zero (α : ℝ) (a : ℂ) :
    blochRationalTestFun α a 0 =
      (((1 - ‖a‖ ^ 2) ^ ((max 1 (Nat.ceil α) : ℝ) + 1 - α) : ℝ) : ℂ) := by
  simp

private lemma one_le_max_ceil (α : ℝ) : 1 ≤ max 1 (Nat.ceil α) := le_max_left 1 _

private lemma cast_max_one_ceil (α : ℝ) :
    ((max 1 (Nat.ceil α) : ℕ) : ℝ) = max 1 (Nat.ceil α : ℝ) := by push_cast; rfl

private lemma one_le_max_ceil_add_one_sub (α : ℝ) :
    (1 : ℝ) ≤ (max 1 (Nat.ceil α) : ℝ) + 1 - α := by
  linarith [Nat.le_ceil α, le_max_right (1 : ℝ) (Nat.ceil α : ℝ)]

private lemma one_sub_norm_le_norm_one_sub_star_mul (a : ℂ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : 1 - ‖a‖ ≤ ‖1 - star a * z‖ := by
  have hrev := norm_sub_norm_le (1 : ℂ) (star a * z)
  rw [norm_one, norm_mul, norm_star] at hrev
  linarith [mul_le_of_le_one_right (norm_nonneg a) (mem_closedBall_zero_iff.mp hz)]

private lemma one_sub_norm_le_norm_one_sub_star_mul' {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (z : ℂ) : 1 - ‖z‖ ≤ ‖1 - star a * z‖ := by
  have hrev := norm_sub_norm_le (1 : ℂ) (star a * z)
  rw [norm_one, norm_mul, norm_star] at hrev
  linarith [mul_le_of_le_one_left (norm_nonneg z) (mem_ball_zero_iff.mp ha).le]

/-- Nonvanishing of `1 - star a * z` for `a ∈ Metric.ball (0 : ℂ) 1` and
`z ∈ Metric.closedBall (0 : ℂ) 1`. -/
lemma one_sub_star_mul_ne_zero {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ closedBall (0 : ℂ) 1) : 1 - star a * z ≠ 0 :=
  norm_pos_iff.mp <| lt_of_lt_of_le (sub_pos.mpr (mem_ball_zero_iff.mp ha))
    (one_sub_norm_le_norm_one_sub_star_mul a hz)

/-- Complex derivative of `blochRationalTestFun α a` at any `z ∈ Metric.closedBall (0 : ℂ) 1`
when `a ∈ Metric.ball (0 : ℂ) 1`. -/
lemma hasDerivAt_blochRationalTestFun (α : ℝ) {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    HasDerivAt (blochRationalTestFun α a)
      ((((1 - ‖a‖ ^ 2) ^ ((max 1 (Nat.ceil α) : ℝ) + 1 - α) : ℝ) : ℂ) *
        (((max 1 (Nat.ceil α) : ℕ) : ℂ) * star a /
          (1 - star a * z) ^ (max 1 (Nat.ceil α) + 1))) z := by
  set m : ℕ := max 1 (Nat.ceil α)
  have hm1 : 1 ≤ m := one_le_max_ceil α
  set c : ℂ := (((1 - ‖a‖ ^ 2) ^ ((max 1 (Nat.ceil α) : ℝ) + 1 - α) : ℝ) : ℂ)
  have hu_ne : 1 - star a * z ≠ 0 := one_sub_star_mul_ne_zero ha hz
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - star a * w) (-star a) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).const_mul (star a))
  have hpow : HasDerivAt (fun w : ℂ ↦ (1 - star a * w) ^ m)
      ((m : ℂ) * (1 - star a * z) ^ (m - 1) * (-star a)) z := by
    simpa [Nat.cast_sub hm1] using hlin.fun_pow m
  have hinv' : HasDerivAt (fun w : ℂ ↦ ((1 - star a * w) ^ m)⁻¹)
      ((m : ℂ) * star a / (1 - star a * z) ^ (m + 1)) z := by
    refine (hpow.fun_inv (pow_ne_zero m hu_ne)).congr_deriv ?_
    have hm2 : (1 - star a * z) ^ (2 * m) =
        (1 - star a * z) ^ (m - 1) * (1 - star a * z) ^ (m + 1) := by
      rw [← pow_add, show (m - 1) + (m + 1) = 2 * m by omega]
    rw [← pow_mul, mul_comm m 2, hm2]
    field_simp [pow_ne_zero (m - 1) hu_ne, pow_ne_zero (m + 1) hu_ne]
  exact (hinv'.const_mul c).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by rw [blochRationalTestFun_def])

/-- Complex differentiability of `blochRationalTestFun α a` on `Metric.ball (0 : ℂ) 1` when
`a ∈ Metric.ball (0 : ℂ) 1`. -/
lemma differentiableOn_blochRationalTestFun (α : ℝ) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (blochRationalTestFun α a) (ball (0 : ℂ) 1) := fun _ hz ↦
  (hasDerivAt_blochRationalTestFun α ha (ball_subset_closedBall hz)).differentiableAt
    |>.differentiableWithinAt

/-- Harmonicity of `blochRationalTestFun α a` on `Metric.ball (0 : ℂ) 1` when
`a ∈ Metric.ball (0 : ℂ) 1`. -/
lemma harmonicOnNhd_blochRationalTestFun {α : ℝ} {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    HarmonicOnNhd (blochRationalTestFun α a) (ball (0 : ℂ) 1) := by
  have han : AnalyticOnNhd ℂ (blochRationalTestFun α a) (ball (0 : ℂ) 1) :=
    (differentiableOn_blochRationalTestFun α ha).analyticOnNhd isOpen_ball
  exact fun z hz ↦ AnalyticAt.harmonicAt (han z hz)

private lemma harmonicBlochWeight_blochRationalTestFun_of_mem (α : ℝ) {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight α (blochRationalTestFun α a) z =
      (1 - ‖z‖ ^ 2) ^ α *
        ((1 - ‖a‖ ^ 2) ^ ((max 1 (Nat.ceil α) : ℝ) + 1 - α) *
          (((max 1 (Nat.ceil α) : ℕ) : ℝ) * ‖a‖ /
            ‖1 - star a * z‖ ^ (max 1 (Nat.ceil α) + 1))) := by
  have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos' ha
  have hd := hasDerivAt_blochRationalTestFun α ha (ball_subset_closedBall hz)
  have hdiff := hd.differentiableAt
  rw [harmonicBlochWeight_apply, planarWirtingerDeriv_of_differentiableAt hdiff,
    planarWirtingerDerivBar_of_differentiableAt hdiff, norm_zero, add_zero, hd.deriv,
    norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast, norm_star,
    Complex.norm_of_nonneg (Real.rpow_nonneg h1a.le _)]

/-- Exact derivative norm of `blochRationalTestFun α a` at `z = a` for
`a ∈ Metric.ball (0 : ℂ) 1`:
`‖deriv (blochRationalTestFun α a) a‖ = m(α) * ‖a‖ * (1 - ‖a‖ ^ 2) ^ (-α)`. -/
theorem norm_deriv_blochRationalTestFun_self (α : ℝ) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ‖deriv (blochRationalTestFun α a) a‖ =
      (max 1 (Nat.ceil α) : ℝ) * ‖a‖ * (1 - ‖a‖ ^ 2) ^ (-α) := by
  set m : ℕ := max 1 (Nat.ceil α)
  have hm_cast : (m : ℝ) = max 1 (Nat.ceil α : ℝ) := cast_max_one_ceil α
  have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos' ha
  have hd := hasDerivAt_blochRationalTestFun α ha (ball_subset_closedBall ha)
  have hstar_a : 1 - star a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    have hconj : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.star_def] using Complex.conj_mul' a
    rw [hconj, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hd.deriv, hstar_a, ← Complex.ofReal_pow, norm_mul, norm_div, norm_mul,
    Complex.norm_natCast, norm_star, Complex.norm_of_nonneg (Real.rpow_nonneg h1a.le _),
    Complex.norm_of_nonneg (pow_nonneg h1a.le _)]
  have hpow : (1 - ‖a‖ ^ 2) ^ (m + 1) = (1 - ‖a‖ ^ 2) ^ ((m : ℝ) + 1) := by
    rw [← Real.rpow_natCast (1 - ‖a‖ ^ 2) (m + 1)]; push_cast; rfl
  have hpow_ne : (1 - ‖a‖ ^ 2) ^ ((m : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos h1a _).ne'
  rw [hpow, ← hm_cast, show ((m : ℝ) + 1 - α) = ((m : ℝ) + 1) + (-α) by ring,
    Real.rpow_add h1a ((m : ℝ) + 1) (-α)]
  dsimp only [m]; field_simp [hpow_ne]

/-- Exact harmonic $\alpha$-Bloch weight of `blochRationalTestFun α a` at `z = a` for
`a ∈ Metric.ball (0 : ℂ) 1`. -/
theorem harmonicBlochWeight_blochRationalTestFun_self (α : ℝ) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight α (blochRationalTestFun α a) a = (max 1 (Nat.ceil α) : ℝ) * ‖a‖ := by
  have hd := (hasDerivAt_blochRationalTestFun α ha (ball_subset_closedBall ha)).differentiableAt
  have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos' ha
  rw [harmonicBlochWeight_apply, planarWirtingerDeriv_of_differentiableAt hd,
    planarWirtingerDerivBar_of_differentiableAt hd, norm_zero, add_zero,
    norm_deriv_blochRationalTestFun_self α ha, ← mul_assoc,
    mul_right_comm ((1 - ‖a‖ ^ 2) ^ α) ((max 1 (Nat.ceil α) : ℝ) * ‖a‖) ((1 - ‖a‖ ^ 2) ^ (-α)),
    ← Real.rpow_add h1a, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Uniform harmonic $\alpha$-Bloch weight upper bound for `blochRationalTestFun α a` across all
`a, z ∈ Metric.ball (0 : ℂ) 1` when `α > 0`. -/
theorem harmonicBlochWeight_blochRationalTestFun_le {α : ℝ} (hα : 0 < α) {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight α (blochRationalTestFun α a) z ≤
      (max 1 (Nat.ceil α) : ℝ) * 2 ^ (max 1 (Nat.ceil α) + 1) := by
  set m : ℕ := max 1 (Nat.ceil α)
  have hm_cast : (m : ℝ) = max 1 (Nat.ceil α : ℝ) := cast_max_one_ceil α
  have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos' ha
  have h1z : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos' hz
  set D : ℝ := ‖1 - star a * z‖
  have hD_pos : 0 < D :=
    norm_pos_iff.mpr (one_sub_star_mul_ne_zero ha (ball_subset_closedBall hz))
  have h1a_le : 1 - ‖a‖ ^ 2 ≤ 2 * D := by
    have h1 := one_sub_norm_le_norm_one_sub_star_mul a (ball_subset_closedBall hz)
    nlinarith [mem_ball_zero_iff.mp ha, norm_nonneg a]
  have h1z_le : 1 - ‖z‖ ^ 2 ≤ 2 * D := by
    have h1 := one_sub_norm_le_norm_one_sub_star_mul' ha z
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hexp_nn : 0 ≤ (m : ℝ) + 1 - α := by
    rw [hm_cast]; exact zero_le_one.trans (one_le_max_ceil_add_one_sub α)
  have h2D_pos : 0 < 2 * D := by positivity
  have hprod : (1 - ‖z‖ ^ 2) ^ α * (1 - ‖a‖ ^ 2) ^ ((m : ℝ) + 1 - α) ≤ (2 * D) ^ (m + 1) := by
    calc (1 - ‖z‖ ^ 2) ^ α * (1 - ‖a‖ ^ 2) ^ ((m : ℝ) + 1 - α)
        ≤ (2 * D) ^ α * (2 * D) ^ ((m : ℝ) + 1 - α) :=
          mul_le_mul (Real.rpow_le_rpow h1z.le h1z_le hα.le)
            (Real.rpow_le_rpow h1a.le h1a_le hexp_nn)
            (Real.rpow_nonneg h1a.le _) (Real.rpow_nonneg h2D_pos.le _)
      _ = (2 * D) ^ (α + ((m : ℝ) + 1 - α)) := (Real.rpow_add h2D_pos _ _).symm
      _ = (2 * D) ^ ((m + 1 : ℕ) : ℝ) := by push_cast; ring_nf
      _ = (2 * D) ^ (m + 1) := Real.rpow_natCast (2 * D) (m + 1)
  have hm_norm_le : (m : ℝ) * ‖a‖ / D ^ (m + 1) ≤ (m : ℝ) / D ^ (m + 1) :=
    div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (Nat.cast_nonneg m) (mem_ball_zero_iff.mp ha).le)
      (pow_nonneg hD_pos.le _)
  rw [harmonicBlochWeight_blochRationalTestFun_of_mem α ha hz, ← hm_cast]
  calc (1 - ‖z‖ ^ 2) ^ α *
        ((1 - ‖a‖ ^ 2) ^ ((m : ℝ) + 1 - α) * ((m : ℝ) * ‖a‖ / D ^ (m + 1)))
      = ((1 - ‖z‖ ^ 2) ^ α * (1 - ‖a‖ ^ 2) ^ ((m : ℝ) + 1 - α)) *
          ((m : ℝ) * ‖a‖ / D ^ (m + 1)) := by ring
    _ ≤ (2 * D) ^ (m + 1) * ((m : ℝ) / D ^ (m + 1)) :=
        mul_le_mul hprod hm_norm_le (by positivity) (pow_nonneg h2D_pos.le _)
    _ = (m : ℝ) * 2 ^ (m + 1) := by
        rw [mul_pow]; field_simp [(pow_pos hD_pos (m + 1)).ne']

/-- Membership of `blochRationalTestFun α a` in `SatisfiesLittleHarmonicBlochBound α` for
`α > 0` and `a ∈ Metric.ball (0 : ℂ) 1`. -/
theorem satisfiesLittleHarmonicBlochBound_blochRationalTestFun {α : ℝ} (hα : 0 < α) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    SatisfiesLittleHarmonicBlochBound α (blochRationalTestFun α a) := by
  set m : ℕ := max 1 (Nat.ceil α)
  have hm_cast : (m : ℝ) = max 1 (Nat.ceil α : ℝ) := cast_max_one_ceil α
  have h1a_pos : 0 < 1 - ‖a‖ := sub_pos.mpr (mem_ball_zero_iff.mp ha)
  have h1a2_pos : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos' ha
  let K : ℝ := (1 - ‖a‖ ^ 2) ^ ((m : ℝ) + 1 - α) * ((m : ℝ) * ‖a‖) / (1 - ‖a‖) ^ (m + 1)
  rw [satisfiesLittleHarmonicBlochBound_iff_tendsto]
  have hlim : Tendsto (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ α * K)
      (Filter.comap norm (𝓝[<] (1 : ℝ))) (𝓝 (0 : ℝ)) := by
    have hsub : Tendsto (fun x : ℝ ↦ 1 - x ^ 2) (𝓝 (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hcont : Continuous (fun x : ℝ ↦ 1 - x ^ 2) := continuous_const.sub (continuous_pow 2)
      simpa using hcont.tendsto (1 : ℝ)
    have hrpow : ContinuousAt (fun y : ℝ ↦ y ^ α) 0 :=
      Real.continuousAt_rpow_const 0 α (Or.inr hα.le)
    have h0 : (0 : ℝ) ^ α * K = 0 := by rw [Real.zero_rpow hα.ne', zero_mul]
    have h1 : Tendsto (fun x : ℝ ↦ (1 - x ^ 2) ^ α * K) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      rw [← h0]
      exact ((hrpow.tendsto.comp hsub).mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    exact h1.comp tendsto_comap
  refine squeeze_zero'
    (Filter.mem_comap.mpr ⟨Ico (-1) 1, Ico_mem_nhdsLT (by norm_num),
      fun z hz ↦ harmonicBlochWeight_nonneg α _ (mem_ball_zero_iff.mpr hz.2)⟩)
    (Filter.mem_comap.mpr ⟨Ico (-1) 1, Ico_mem_nhdsLT (by norm_num), fun z hz ↦ ?_⟩) hlim
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz.2
  change harmonicBlochWeight α (blochRationalTestFun α a) z ≤ (1 - ‖z‖ ^ 2) ^ α * K
  rw [harmonicBlochWeight_blochRationalTestFun_of_mem α ha hz_ball, ← hm_cast]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (one_sub_norm_sq_pos' hz_ball).le α)
  have hden : (1 - ‖a‖) ^ (m + 1) ≤ ‖1 - star a * z‖ ^ (m + 1) :=
    pow_le_pow_left₀ h1a_pos.le
      (one_sub_norm_le_norm_one_sub_star_mul a (ball_subset_closedBall hz_ball)) _
  have hdiv := div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg m) (norm_nonneg a))
    (pow_pos h1a_pos _) hden
  calc (1 - ‖a‖ ^ 2) ^ ((m : ℝ) + 1 - α) * ((m : ℝ) * ‖a‖ / ‖1 - star a * z‖ ^ (m + 1))
      ≤ (1 - ‖a‖ ^ 2) ^ ((m : ℝ) + 1 - α) * ((m : ℝ) * ‖a‖ / (1 - ‖a‖) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg h1a2_pos.le _)
    _ = K := by dsimp only [K]; ring

/-- Boundedness of `blochRationalTestFun α a` in `HarmonicBlochSpace α` for `α > 0` and
`a ∈ Metric.ball (0 : ℂ) 1`. -/
theorem satisfiesHarmonicBlochBound_blochRationalTestFun {α : ℝ} (hα : 0 < α) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    SatisfiesHarmonicBlochBound α (blochRationalTestFun α a) :=
  ⟨(max 1 (Nat.ceil α) : ℝ) * 2 ^ (max 1 (Nat.ceil α) + 1),
    fun _ hz ↦ harmonicBlochWeight_blochRationalTestFun_le hα ha hz⟩

/-- Analytic rational test function `blochRationalTestFun α a` packaged as an element of
`LittleHarmonicBlochSpace α` for `α > 0` and `a ∈ Metric.ball (0 : ℂ) 1`. -/
noncomputable def blochRationalTest {α : ℝ} (hα : 0 < α) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    LittleHarmonicBlochSpace α :=
  ⟨mkOfHarmonicOnNhd α (blochRationalTestFun α a)
      (harmonicOnNhd_blochRationalTestFun ha)
      (satisfiesHarmonicBlochBound_blochRationalTestFun hα ha),
    by
      rw [mem_littleHarmonicBlochSubmodule_iff]
      exact (satisfiesLittleHarmonicBlochBound_blochRationalTestFun hα ha).congr
        fun _ hw ↦ (mkOfHarmonicOnNhd_of_mem α _ _ _ hw).symm⟩

/-- Definitional unfolding of `HarmonicBlochSpace.blochRationalTest`. -/
lemma blochRationalTest_def {α : ℝ} (hα : 0 < α) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    (blochRationalTest hα ha : HarmonicBlochSpace α) =
      mkOfHarmonicOnNhd α (blochRationalTestFun α a)
        (harmonicOnNhd_blochRationalTestFun ha)
        (satisfiesHarmonicBlochBound_blochRationalTestFun hα ha) := by
  rw [blochRationalTest]

/-- Pointwise evaluation of `HarmonicBlochSpace.blochRationalTest` inside
`Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma coe_blochRationalTest_apply_of_mem {α : ℝ} (hα : 0 < α) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (blochRationalTest hα ha : HarmonicBlochSpace α) z = blochRationalTestFun α a z := by
  rw [blochRationalTest_def, mkOfHarmonicOnNhd_of_mem α _ _ _ hz]

/-- Exact weight of `blochRationalTest hα ha` at `z = a`. -/
theorem harmonicBlochWeight_blochRationalTest_self {α : ℝ} (hα : 0 < α) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight α (blochRationalTest hα ha : HarmonicBlochSpace α) a =
      (max 1 (Nat.ceil α) : ℝ) * ‖a‖ := by
  have hcongr : EqOn (blochRationalTest hα ha : HarmonicBlochSpace α)
      (blochRationalTestFun α a) (ball (0 : ℂ) 1) :=
    fun _ hw ↦ coe_blochRationalTest_apply_of_mem hα ha hw
  rw [harmonicBlochWeight_congr α hcongr ha, harmonicBlochWeight_blochRationalTestFun_self α ha]

/-- Uniform norm upper bound for `blochRationalTest hα ha` in `LittleHarmonicBlochSpace α`. -/
theorem norm_blochRationalTest_le {α : ℝ} (hα : 0 < α) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ‖blochRationalTest hα ha‖ ≤
      1 + (max 1 (Nat.ceil α) : ℝ) * 2 ^ (max 1 (Nat.ceil α) + 1) := by
  have hnorm0 : ‖(blochRationalTest hα ha : HarmonicBlochSpace α) 0‖ ≤ 1 := by
    rw [coe_blochRationalTest_apply_of_mem hα ha (mem_ball_self one_pos),
      blochRationalTestFun_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos' ha).le _)]
    exact Real.rpow_le_one (one_sub_norm_sq_pos' ha).le
      (by nlinarith [sq_nonneg ‖a‖]) (zero_le_one.trans (one_le_max_ceil_add_one_sub α))
  have hsem : (blochRationalTest hα ha : HarmonicBlochSpace α).seminorm ≤
      (max 1 (Nat.ceil α) : ℝ) * 2 ^ (max 1 (Nat.ceil α) + 1) :=
    (seminorm_le_iff _).mpr fun z hz ↦ by
      rw [harmonicBlochWeight_congr α
        (fun _ hw ↦ coe_blochRationalTest_apply_of_mem hα ha hw) hz]
      exact harmonicBlochWeight_blochRationalTestFun_le hα ha hz
  rw [← Submodule.norm_coe, norm_eq_norm_zero_add_seminorm]
  linarith

/-- Weight-ratio necessity criterion for composition operators bounded on
`LittleHarmonicBlochSpace α` (`α > 0`): if the composition weights of every
`f : LittleHarmonicBlochSpace α` are uniformly bounded by `C * ‖f‖`, then the hyperbolic-weight
distortion ratio `(1 - ‖z‖^2)^α / (1 - ‖φ z‖^2)^α * ‖φ' z‖` is uniformly bounded on
`Metric.ball (0 : ℂ) 1`. -/
theorem bloWeightRatio_le_of_littleComp_le {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {C : ℝ}
    (hC : ∀ f : LittleHarmonicBlochSpace α, ∀ z ∈ ball (0 : ℂ) 1,
      harmonicBlochWeight α (fun w ↦ (f : ℂ → ℂ) (φ w)) z ≤ C * ‖f‖) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖ ≤ M := by
  let f₁ : LittleHarmonicBlochSpace α :=
    ⟨monomial hα.le 1, monomial_mem_littleHarmonicBlochSubmodule hα 1⟩
  have hf₁_norm : ‖f₁‖ = 1 := by rw [← Submodule.norm_coe]; exact norm_monomial_one hα.le
  have hC_nn : 0 ≤ C := by
    have h0 := hC f₁ 0 (mem_ball_self one_pos)
    have hnn := harmonicBlochWeight_nonneg α (fun w ↦ (f₁ : ℂ → ℂ) (φ w))
      (mem_ball_self one_pos)
    rw [hf₁_norm, mul_one] at h0
    exact hnn.trans h0
  let B : ℝ := 1 + (max 1 (Nat.ceil α) : ℝ) * 2 ^ (max 1 (Nat.ceil α) + 1)
  let M : ℝ := max (C * (4 / 3 : ℝ) ^ α) (2 * (C * B))
  refine ⟨M, le_max_of_le_left (mul_nonneg hC_nn (Real.rpow_nonneg (by positivity) α)),
    fun z hz ↦ ?_⟩
  have hφz_ball : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
  have hφ_at : DifferentiableAt ℂ φ z := hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have hratio_nn : 0 ≤ (1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖ :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos' hz).le α)
      (Real.rpow_nonneg (one_sub_norm_sq_pos' hφz_ball).le α)) (norm_nonneg _)
  by_cases hhalf : ‖φ z‖ < 1 / 2
  · have hcomp := harmonicBlochWeight_comp_eq_div_mul α
      ((f₁ : HarmonicBlochSpace α).differentiableAt_real hφz_ball) hφ_at hφz_ball
    have hf₁_wt : harmonicBlochWeight α (f₁ : HarmonicBlochSpace α) (φ z) =
        (1 - ‖φ z‖ ^ 2) ^ α := by
      change harmonicBlochWeight α (monomial hα.le 1) (φ z) = (1 - ‖φ z‖ ^ 2) ^ α
      rw [harmonicBlochWeight_apply, planarWirtingerDeriv_monomial_of_mem hα.le 1 hφz_ball,
        planarWirtingerDerivBar_monomial_of_mem hα.le 1 hφz_ball]
      simp
    have hlow : (3 / 4 : ℝ) ^ α ≤ (1 - ‖φ z‖ ^ 2) ^ α :=
      Real.rpow_le_rpow (by norm_num) (by nlinarith [norm_nonneg (φ z), hhalf]) hα.le
    have hbd := hC f₁ z hz
    change harmonicBlochWeight α ((f₁ : HarmonicBlochSpace α) ∘ φ) z ≤ C * ‖f₁‖ at hbd
    rw [hcomp, hf₁_wt, hf₁_norm, mul_one] at hbd
    have hstep1 :
        ((1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖) * (3 / 4 : ℝ) ^ α ≤ C :=
      (mul_le_mul_of_nonneg_left hlow hratio_nn).trans hbd
    have hinv : C / (3 / 4 : ℝ) ^ α = C * (4 / 3 : ℝ) ^ α := by
      rw [div_eq_mul_inv, ← Real.inv_rpow (by norm_num),
        show ((3 / 4 : ℝ)⁻¹) = (4 / 3 : ℝ) by norm_num]
    exact ((le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) α)).mpr hstep1).trans
      (hinv.symm ▸ le_max_left _ _)
  · push Not at hhalf
    let f₂ : LittleHarmonicBlochSpace α := blochRationalTest hα hφz_ball
    have hlow : (1 / 2 : ℝ) ≤ (max 1 (Nat.ceil α) : ℝ) * ‖φ z‖ := by
      nlinarith [le_max_left (1 : ℝ) (Nat.ceil α : ℝ)]
    have hcomp := harmonicBlochWeight_comp_eq_div_mul α
      ((f₂ : HarmonicBlochSpace α).differentiableAt_real hφz_ball) hφ_at hφz_ball
    have hbd := hC f₂ z hz
    change harmonicBlochWeight α ((f₂ : HarmonicBlochSpace α) ∘ φ) z ≤ C * ‖f₂‖ at hbd
    rw [hcomp, harmonicBlochWeight_blochRationalTest_self hα hφz_ball] at hbd
    have hstep1 :
        ((1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖) * (1 / 2 : ℝ) ≤ C * B :=
      (mul_le_mul_of_nonneg_left hlow hratio_nn).trans
        (hbd.trans (mul_le_mul_of_nonneg_left (norm_blochRationalTest_le hα hφz_ball) hC_nn))
    exact (show (1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖ ≤ 2 * (C * B) by
      linarith).trans (le_max_right _ _)

/-- Bounded-operator weight-ratio corollary on `HarmonicBlochSpace α` (`α > 0`): if
`T : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α` acts as composition by `φ` on
`Metric.ball (0 : ℂ) 1`, then `(1 - ‖z‖^2)^α / (1 - ‖φ z‖^2)^α * ‖φ' z‖` is uniformly
bounded on `Metric.ball (0 : ℂ) 1`. -/
theorem bloWeightRatio_le_of_compCLM {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (T : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α)
    (hT : ∀ f : HarmonicBlochSpace α, ∀ z ∈ ball (0 : ℂ) 1, T f z = f (φ z)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖ ≤ M := by
  refine bloWeightRatio_le_of_littleComp_le hα hφ_diff hφ_maps (C := ‖T‖) fun f z hz ↦ ?_
  have hcongr : EqOn (T (f : HarmonicBlochSpace α)) (fun w ↦ (f : ℂ → ℂ) (φ w))
      (ball (0 : ℂ) 1) :=
    hT (f : HarmonicBlochSpace α)
  rw [← harmonicBlochWeight_congr α hcongr hz]
  exact ((T (f : HarmonicBlochSpace α)).harmonicBlochWeight_le_norm hz).trans
    ((T.le_opNorm (f : HarmonicBlochSpace α)).trans_eq (by rw [Submodule.norm_coe]))

/-- Bounded-operator weight-ratio corollary on `LittleHarmonicBlochSpace α` (`α > 0`): if
`T : LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α` acts as composition by `φ` on
`Metric.ball (0 : ℂ) 1`, then `(1 - ‖z‖^2)^α / (1 - ‖φ z‖^2)^α * ‖φ' z‖` is uniformly
bounded on `Metric.ball (0 : ℂ) 1`. -/
theorem bloWeightRatio_le_of_littleCompCLM {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (T : LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α)
    (hT : ∀ f : LittleHarmonicBlochSpace α, ∀ z ∈ ball (0 : ℂ) 1,
      (T f : HarmonicBlochSpace α) z = (f : HarmonicBlochSpace α) (φ z)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖ ≤ M := by
  refine bloWeightRatio_le_of_littleComp_le hα hφ_diff hφ_maps (C := ‖T‖) fun f z hz ↦ ?_
  have hcongr : EqOn (T f : HarmonicBlochSpace α) (fun w ↦ (f : ℂ → ℂ) (φ w)) (ball (0 : ℂ) 1) :=
    hT f
  rw [← harmonicBlochWeight_congr α hcongr hz]
  have hnorm : ‖(T f : HarmonicBlochSpace α)‖ = ‖T f‖ := Submodule.norm_coe (T f)
  exact ((T f : HarmonicBlochSpace α).harmonicBlochWeight_le_norm hz).trans
    (hnorm ▸ T.le_opNorm f)

end RationalTestAndWeightRatio

end HarmonicBlochSpace

end Complex
