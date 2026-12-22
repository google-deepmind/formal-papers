module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# $L^2(\mu)$ Orthogonal Series Integration and Triangular Summation Infrastructure

Develops generic $L^2(\mu)$ Cauchy–Schwarz integrability, term-by-term Bochner integral exchange,
and orthogonal coefficient extraction for complex-valued orthogonal series expansions, together with
triangular Fubini/Tonelli summation lemmas for upper-triangular coefficient majorants and concrete
non-vacuity and sharpness witnesses.

## Main declarations

- `MeasureTheory.integral_norm_mul_le_of_sq_le`:
  integrability of `f * g` and the $L^2(\mu)$ Cauchy–Schwarz bound `∫ ‖f * g‖ ≤ sf * sg` from
  `∫ ‖f‖^2 ≤ sf^2` and `∫ ‖g‖^2 ≤ sg^2`.
- `MeasureTheory.integrable_mul_of_hasSum_l2`:
  integrability of `F * p k` when `F` is an a.e. pointwise sum `∑' n, d n * p n` with
  `Summable (fun n ↦ ‖d n‖ * s n)`.
- `MeasureTheory.hasSum_integral_mul_of_hasSum_l2`:
  term-by-term integral exchange `HasSum (fun n ↦ d n * ∫ p n * p k) (∫ F * p k)`.
- `MeasureTheory.integral_mul_eq_of_orthogonal`:
  orthogonal coefficient extraction `∫ F * p k = d k * ∫ p k * p k` when `∫ p n * p k = 0` for
  `n ≠ k`.
- `MeasureTheory.summable_norm_tsum_add_mul_of_triangular`:
  weighted $\ell^1$ summability `Summable (fun k ↦ ‖d k‖ * s k)` from an upper-triangular
  nonnegative majorant `A n k`.
- `MeasureTheory.tsum_sum_range_eq_tsum_add`:
  Fubini-type rearrangement `∑' n, ∑ k ∈ range (n + 1), a n k = ∑' k, ∑' m, a (k + m) k` under
  absolute triangular summability.
- Positive and sharpness witnesses:
  `MeasureTheory.orthogonalSeries_cos_Icc_witness`,
  `MeasureTheory.orthogonalSeries_count_witness`,
  `MeasureTheory.exists_not_integrable_mul_of_not_summable`,
  `MeasureTheory.exists_not_integral_mul_eq_of_orthogonal_of_not_summable`.

## References

* Michael A. Baeder, Howard S. Cohl, Hans Volkmer, *Generalizations of generating functions for
  higher continuous hypergeometric orthogonal polynomials in the Askey scheme*, arXiv:1405.1918
  (2014) (source licensed under CC-PDDC).
-/

public section

open Filter Finset Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. $L^2(\mu)$ Cauchy–Schwarz and term-by-term integral exchange -/

section L2OrthogonalSeries

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Cauchy–Schwarz integrability and norm-product estimate in $L^2(\mu)$: if $f, g \in L^2(\mu)$
satisfy $\int \|f\|^2\,d\mu \le s_f^2$ and $\int \|g\|^2\,d\mu \le s_g^2$ with $s_f, s_g \ge 0$,
then $f \cdot g \in L^1(\mu)$ and $\int \|f \cdot g\|\,d\mu \le s_f s_g$. -/
theorem integral_norm_mul_le_of_sq_le {f g : α → ℂ} {sf sg : ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hsf : 0 ≤ sf) (hsg : 0 ≤ sg)
    (hf_sq : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ sf ^ 2) (hg_sq : ∫ x, ‖g x‖ ^ 2 ∂μ ≤ sg ^ 2) :
    Integrable (fun x ↦ f x * g x) μ ∧ ∫ x, ‖f x * g x‖ ∂μ ≤ sf * sg := by
  refine ⟨?_, ?_⟩
  · exact hf.integrable_mul hg
  · have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    have hholder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (h2 ▸ hf) (h2 ▸ hg)
    have hnorm : (fun x ↦ ‖f x * g x‖) = fun x ↦ ‖f x‖ * ‖g x‖ := funext fun x ↦ norm_mul _ _
    have hsq_f : (fun x ↦ ‖f x‖ ^ (2 : ℝ)) = fun x ↦ ‖f x‖ ^ (2 : ℕ) :=
      funext fun x ↦ by exact_mod_cast Real.rpow_natCast ‖f x‖ 2
    have hsq_g : (fun x ↦ ‖g x‖ ^ (2 : ℝ)) = fun x ↦ ‖g x‖ ^ (2 : ℕ) :=
      funext fun x ↦ by exact_mod_cast Real.rpow_natCast ‖g x‖ 2
    rw [hnorm]
    rw [hsq_f, hsq_g, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hholder
    refine hholder.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) hsf)
    · exact (Real.sqrt_le_sqrt hf_sq).trans_eq (Real.sqrt_sq hsf)
    · exact (Real.sqrt_le_sqrt hg_sq).trans_eq (Real.sqrt_sq hsg)

private lemma aestronglyMeasurable_of_hasSum_l2 {p : ℕ → α → ℂ} {d : ℕ → ℂ} {F : α → ℂ}
    (hp_mem : ∀ n, MemLp (p n) 2 μ)
    (hF : ∀ᵐ x ∂μ, HasSum (fun n ↦ d n * p n x) (F x)) :
    AEStronglyMeasurable F μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun N x ↦ ∑ n ∈ range N, d n * p n x)
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
      (hp_mem n).aestronglyMeasurable.const_mul (d n)) ?_
  filter_upwards [hF] with x hx
  exact hx.tendsto_sum_nat

private lemma hasSum_l2_dominated_aux {p : ℕ → α → ℂ} {d : ℕ → ℂ} {s : ℕ → ℝ}
    (hp_mem : ∀ n, MemLp (p n) 2 μ) (hs_nonneg : ∀ n, 0 ≤ s n)
    (hs_bound : ∀ n, ∫ x, ‖p n x‖ ^ 2 ∂μ ≤ (s n) ^ 2)
    (hd_sum : Summable (fun n ↦ ‖d n‖ * s n)) (k : ℕ) :
    (∀ n, Integrable (fun x ↦ d n * (p n x * p k x)) μ) ∧
      (∀ᵐ x ∂μ, Summable (fun n ↦ ‖d n * (p n x * p k x)‖)) ∧
      Integrable (fun x ↦ ∑' n, ‖d n * (p n x * p k x)‖) μ := by
  have hprod : ∀ n, Integrable (fun x ↦ p n x * p k x) μ ∧
      ∫ x, ‖p n x * p k x‖ ∂μ ≤ s n * s k := fun n ↦
    integral_norm_mul_le_of_sq_le (hp_mem n) (hp_mem k) (hs_nonneg n) (hs_nonneg k)
      (hs_bound n) (hs_bound k)
  have hterm_int : ∀ n, Integrable (fun x ↦ d n * (p n x * p k x)) μ :=
    fun n ↦ (hprod n).1.const_mul (d n)
  have hnorm_sum : Summable (fun n ↦ ∫ x, ‖d n * (p n x * p k x)‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun x ↦ norm_nonneg _)
      (fun n ↦ ?_) (hd_sum.mul_right (s k))
    have hmul_eq : (fun x ↦ ‖d n * (p n x * p k x)‖) = fun x ↦ ‖d n‖ * ‖p n x * p k x‖ :=
      funext fun x ↦ norm_mul _ _
    rw [hmul_eq, integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hprod n).2 (norm_nonneg (d n))
  have hae_enorm : ∀ n, AEMeasurable (fun x ↦ ‖d n * (p n x * p k x)‖ₑ) μ :=
    fun n ↦ (hterm_int n).1.eNorm
  have htsum_enorm_ne_top : ∑' n, ∫⁻ x, ‖d n * (p n x * p k x)‖ₑ ∂μ ≠ ⊤ := by
    have h_eq : (fun n ↦ ∫⁻ x, ‖d n * (p n x * p k x)‖ₑ ∂μ) =
        fun n ↦ (Real.toNNReal (∫ x, ‖d n * (p n x * p k x)‖ ∂μ) : ℝ≥0∞) := by
      ext n
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hterm_int n)]
      rfl
    rw [h_eq]
    refine ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 ?_)
    exact hnorm_sum.congr fun n ↦ (Real.coe_toNNReal _ (integral_nonneg fun _ ↦ norm_nonneg _)).symm
  have hlint_ne_top : ∫⁻ x, ∑' n, ‖d n * (p n x * p k x)‖ₑ ∂μ ≠ ⊤ := by
    rwa [lintegral_tsum hae_enorm]
  have hae_summable : ∀ᵐ x ∂μ, Summable (fun n ↦ ‖d n * (p n x * p k x)‖) := by
    refine (ae_lt_top' (AEMeasurable.tsum hae_enorm) hlint_ne_top).mono fun x hx ↦ ?_
    exact tsum_eNorm_ne_top_iff_summable_norm.1 hx.ne
  have hG_meas : AEStronglyMeasurable (fun x ↦ ∑' n, ‖d n * (p n x * p k x)‖) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N x ↦ ∑ n ∈ range N, ‖d n * (p n x * p k x)‖)
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ (hterm_int n).1.norm) ?_
    filter_upwards [hae_summable] with x hx
    exact hx.hasSum.tendsto_sum_nat
  have hG_fin : HasFiniteIntegral (fun x ↦ ∑' n, ‖d n * (p n x * p k x)‖) μ := by
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hlint_ne_top.lt_top
    simpa only [eNorm_norm] using eNorm_tsum_le_tsum_eNorm (f := fun n ↦ ‖d n * (p n x * p k x)‖)
  exact ⟨hterm_int, hae_summable, ⟨hG_meas, hG_fin⟩⟩

/-- Integrability against a fixed $L^2(\mu)$ test vector `p k` when `F` is represented a.e. by an
$L^2$-bounded series `∑' n, d n * p n` with `Summable (fun n ↦ ‖d n‖ * s n)`. -/
theorem integrable_mul_of_hasSum_l2 {p : ℕ → α → ℂ} {d : ℕ → ℂ} {F : α → ℂ} {s : ℕ → ℝ}
    (hp_mem : ∀ n, MemLp (p n) 2 μ) (hs_nonneg : ∀ n, 0 ≤ s n)
    (hs_bound : ∀ n, ∫ x, ‖p n x‖ ^ 2 ∂μ ≤ (s n) ^ 2)
    (hd_sum : Summable (fun n ↦ ‖d n‖ * s n))
    (hF : ∀ᵐ x ∂μ, HasSum (fun n ↦ d n * p n x) (F x)) (k : ℕ) :
    Integrable (fun x ↦ F x * p k x) μ := by
  have hF_meas := aestronglyMeasurable_of_hasSum_l2 hp_mem hF
  obtain ⟨_, hae_sum, hG_int⟩ := hasSum_l2_dominated_aux hp_mem hs_nonneg hs_bound hd_sum k
  refine hG_int.mono' (hF_meas.mul (hp_mem k).aestronglyMeasurable) ?_
  filter_upwards [hF, hae_sum] with x hxF hxsum
  have hmul : HasSum (fun n ↦ d n * (p n x * p k x)) (F x * p k x) := by
    simpa only [mul_assoc] using hxF.mul_right (p k x)
  exact hmul.norm_le_of_bounded hxsum.hasSum fun _ ↦ le_rfl

/-- Term-by-term Bochner integral exchange for an a.e. $L^2(\mu)$-series representation
`HasSum (fun n ↦ d n * p n x) (F x)` under `Summable (fun n ↦ ‖d n‖ * s n)`. -/
theorem hasSum_integral_mul_of_hasSum_l2 {p : ℕ → α → ℂ} {d : ℕ → ℂ} {F : α → ℂ} {s : ℕ → ℝ}
    (hp_mem : ∀ n, MemLp (p n) 2 μ) (hs_nonneg : ∀ n, 0 ≤ s n)
    (hs_bound : ∀ n, ∫ x, ‖p n x‖ ^ 2 ∂μ ≤ (s n) ^ 2)
    (hd_sum : Summable (fun n ↦ ‖d n‖ * s n))
    (hF : ∀ᵐ x ∂μ, HasSum (fun n ↦ d n * p n x) (F x)) (k : ℕ) :
    HasSum (fun n ↦ d n * ∫ x, p n x * p k x ∂μ) (∫ x, F x * p k x ∂μ) := by
  obtain ⟨hterm_int, hae_sum, hG_int⟩ := hasSum_l2_dominated_aux hp_mem hs_nonneg hs_bound hd_sum k
  have hlim : ∀ᵐ x ∂μ, HasSum (fun n ↦ d n * (p n x * p k x)) (F x * p k x) :=
    hF.mono fun x hx ↦ by simpa only [mul_assoc] using hx.mul_right (p k x)
  have hsum := hasSum_integral_of_dominated_convergence (fun n x ↦ ‖d n * (p n x * p k x)‖)
    (fun n ↦ (hterm_int n).1) (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    hae_sum hG_int hlim
  simpa only [integral_const_mul] using hsum

/-- Orthogonal coefficient extraction for an a.e. $L^2(\mu)$-series representation: if
`∫ x, p n x * p k x ∂μ = 0` for all `n ≠ k`, then
`∫ x, F x * p k x ∂μ = d k * ∫ x, p k x * p k x ∂μ`. -/
theorem integral_mul_eq_of_orthogonal {p : ℕ → α → ℂ} {d : ℕ → ℂ} {F : α → ℂ} {s : ℕ → ℝ}
    (hp_mem : ∀ n, MemLp (p n) 2 μ) (hs_nonneg : ∀ n, 0 ≤ s n)
    (hs_bound : ∀ n, ∫ x, ‖p n x‖ ^ 2 ∂μ ≤ (s n) ^ 2)
    (hd_sum : Summable (fun n ↦ ‖d n‖ * s n))
    (hF : ∀ᵐ x ∂μ, HasSum (fun n ↦ d n * p n x) (F x)) (k : ℕ)
    (horth : ∀ n, n ≠ k → ∫ x, p n x * p k x ∂μ = 0) :
    ∫ x, F x * p k x ∂μ = d k * ∫ x, p k x * p k x ∂μ := by
  have hsum := hasSum_integral_mul_of_hasSum_l2 hp_mem hs_nonneg hs_bound hd_sum hF k
  have hsingle : HasSum (fun n ↦ d n * ∫ x, p n x * p k x ∂μ)
      (d k * ∫ x, p k x * p k x ∂μ) :=
    hasSum_single k fun n hn ↦ by simp [horth n hn]
  exact hsum.unique hsingle

end L2OrthogonalSeries

/-! ### 2. Triangular summation bounds and Fubini rearrangement -/

section TriangularSummation

private def triangularEquiv : ℕ × ℕ ≃ Σ n : ℕ, Fin (n + 1) where
  toFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  invFun q := (q.2.val, q.1 - q.2.val)
  left_inv p := by
    ext <;> dsimp
    exact Nat.add_sub_cancel_left p.1 p.2
  right_inv q := by
    rcases q with ⟨n, ⟨k, hk⟩⟩
    have hkn : k + (n - k) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hk)
    refine Sigma.ext hkn ?_
    exact (Fin.heq_ext_iff (by dsimp; rw [hkn])).mpr rfl

private lemma triangularEquiv_apply (p : ℕ × ℕ) :
    (triangularEquiv p).1 = p.1 + p.2 ∧ (triangularEquiv p).2.val = p.1 :=
  ⟨rfl, rfl⟩

/-- Weighted $\ell^1$ summability from an upper-triangular nonnegative majorant: if
`‖d k‖ ≤ ∑' m, A (k + m) k` and the row sums `∑ k ∈ range (n + 1), A n k * s k` are summable,
then `fun k ↦ ‖d k‖ * s k` is summable. -/
theorem summable_norm_tsum_add_mul_of_triangular {A : ℕ → ℕ → ℝ} {s : ℕ → ℝ} {d : ℕ → ℂ}
    (hA_nonneg : ∀ n k, 0 ≤ A n k) (hs_nonneg : ∀ k, 0 ≤ s k)
    (hA_sum : ∀ k, Summable (fun m ↦ A (k + m) k))
    (hd_le : ∀ k, ‖d k‖ ≤ ∑' m, A (k + m) k)
    (hrow_sum : Summable (fun n ↦ ∑ k ∈ range (n + 1), A n k * s k)) :
    Summable (fun k ↦ ‖d k‖ * s k) := by
  let f : (Σ n : ℕ, Fin (n + 1)) → ℝ := fun q ↦ A q.1 q.2.val * s q.2.val
  have hf_nonneg : ∀ q, 0 ≤ f q := fun q ↦ mul_nonneg (hA_nonneg q.1 q.2.val) (hs_nonneg q.2.val)
  have hf_sum : Summable f := by
    refine (summable_sigma_of_nonneg hf_nonneg).2 ⟨fun n ↦ hasSum_fintype _ |>.summable, ?_⟩
    have hsum_eq : (fun n ↦ ∑' k : Fin (n + 1), f ⟨n, k⟩) =
        fun n ↦ ∑ k ∈ range (n + 1), A n k * s k := by
      ext n
      rw [tsum_fintype]
      exact Fin.sum_univ_eq_sum_range (fun k ↦ A n k * s k) (n + 1)
    rw [hsum_eq]
    exact hrow_sum
  have hprod_sum : Summable (fun p : ℕ × ℕ ↦ A (p.1 + p.2) p.1 * s p.1) := by
    simpa only [Function.comp_def, f, triangularEquiv_apply] using
      triangularEquiv.summable_iff.2 hf_sum
  have hcol_sum : Summable (fun k ↦ ∑' m, A (k + m) k * s k) :=
    ((summable_prod_of_nonneg fun p ↦ mul_nonneg (hA_nonneg _ _) (hs_nonneg _)).1 hprod_sum).2
  have hcol_eq : (fun k ↦ ∑' m, A (k + m) k * s k) = fun k ↦ (∑' m, A (k + m) k) * s k :=
    funext fun k ↦ (hA_sum k).tsum_mul_right (s k)
  rw [hcol_eq] at hcol_sum
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg (d k)) (hs_nonneg k))
    (fun k ↦ mul_le_mul_of_nonneg_right (hd_le k) (hs_nonneg k)) hcol_sum

/-- Fubini-type rearrangement for an absolutely summable triangular double series: if
`Summable (fun n ↦ ∑ k ∈ range (n + 1), ‖a n k‖)`, then every column `m ↦ a (k + m) k` is
summable, the column sums are summable, and
`∑' n, ∑ k ∈ range (n + 1), a n k = ∑' k, ∑' m, a (k + m) k`. -/
theorem tsum_sum_range_eq_tsum_add {a : ℕ → ℕ → ℂ}
    (ha : Summable (fun n ↦ ∑ k ∈ range (n + 1), ‖a n k‖)) :
    (∀ k, Summable (fun m ↦ a (k + m) k)) ∧
      Summable (fun k ↦ ∑' m, a (k + m) k) ∧
      ∑' n, ∑ k ∈ range (n + 1), a n k = ∑' k, ∑' m, a (k + m) k := by
  let g : (Σ n : ℕ, Fin (n + 1)) → ℂ := fun q ↦ a q.1 q.2.val
  have hg_norm : Summable (fun q ↦ ‖g q‖) := by
    refine (summable_sigma_of_nonneg fun q ↦ norm_nonneg (g q)).2
      ⟨fun n ↦ hasSum_fintype _ |>.summable, ?_⟩
    have hsum_eq : (fun n ↦ ∑' k : Fin (n + 1), ‖g ⟨n, k⟩‖) =
        fun n ↦ ∑ k ∈ range (n + 1), ‖a n k‖ := by
      ext n
      rw [tsum_fintype]
      exact Fin.sum_univ_eq_sum_range (fun k ↦ ‖a n k‖) (n + 1)
    rw [hsum_eq]
    exact ha
  have hg : Summable g := hg_norm.of_norm
  have hprod : Summable (fun p : ℕ × ℕ ↦ a (p.1 + p.2) p.1) := by
    simpa only [Function.comp_def, g, triangularEquiv_apply] using
      triangularEquiv.summable_iff.2 hg
  refine ⟨hprod.prod_factor, hprod.prod, ?_⟩
  have hrow : ∑' n, ∑ k ∈ range (n + 1), a n k = ∑' q, g q := by
    rw [hg.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ a n k) (n + 1)).symm
  have hcol : ∑' q, g q = ∑' k, ∑' m, a (k + m) k := by
    rw [← triangularEquiv.tsum_eq g]
    simpa only [Function.comp_def, g, triangularEquiv_apply] using hprod.tsum_prod
  exact hrow.trans hcol

end TriangularSummation

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma intervalIntegral_cos_int_mul (m : ℤ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * x) =
      if m = 0 then 2 * Real.pi else 0 := by
  by_cases hm : m = 0
  · simp [hm]
  · have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ Real.sin ((m : ℝ) * t) / (m : ℝ)) (Real.cos ((m : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) (m : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (m : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin ((m : ℝ) * t) / (m : ℝ))
          (Real.cos ((m : ℝ) * x) * (m : ℝ) / (m : ℝ)) x :=
        ((Real.hasDerivAt_sin ((m : ℝ) * x)).comp x h1).div_const (m : ℝ)
      rwa [mul_div_cancel_right₀ _ hm'] at h2
    have hint : IntervalIntegrable (fun x ↦ Real.cos ((m : ℝ) * x)) volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, Real.sin_zero,
      zero_div, sub_zero]
    have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * m)
    simp [hm, hsin]

private lemma integral_cos_mul_cos_Icc (n k : ℕ) :
    ∫ x in Icc (0 : ℝ) (2 * Real.pi),
        (Real.cos ((n : ℝ) * x) : ℂ) * (Real.cos ((k : ℝ) * x) : ℂ) =
      if n = k then if k = 0 then (2 * Real.pi : ℂ) else (Real.pi : ℂ) else 0 := by
  have h02pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hreal : ∀ x : ℝ, (Real.cos ((n : ℝ) * x) : ℂ) * (Real.cos ((k : ℝ) * x) : ℂ) =
      ((Real.cos ((n : ℝ) * x) * Real.cos ((k : ℝ) * x) : ℝ) : ℂ) := fun x ↦ by push_cast; rfl
  simp_rw [hreal]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h02pi,
    intervalIntegral.integral_ofReal]
  have hid : (fun x : ℝ ↦ Real.cos ((n : ℝ) * x) * Real.cos ((k : ℝ) * x)) =
      fun x ↦ (Real.cos (((n - k : ℤ) : ℝ) * x) + Real.cos (((n + k : ℤ) : ℝ) * x)) / 2 := by
    ext x
    have h2 := Real.two_mul_cos_mul_cos ((n : ℝ) * x) ((k : ℝ) * x)
    have hsub : (n : ℝ) * x - (k : ℝ) * x = ((n - k : ℤ) : ℝ) * x := by push_cast; ring
    have hadd : (n : ℝ) * x + (k : ℝ) * x = ((n + k : ℤ) : ℝ) * x := by push_cast; ring
    rw [hsub, hadd] at h2
    linarith
  have hi1 : IntervalIntegrable (fun x ↦ Real.cos (((n - k : ℤ) : ℝ) * x)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ Real.cos (((n + k : ℤ) : ℝ) * x)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [hid, intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral_cos_int_mul (n - k), intervalIntegral_cos_int_mul (n + k)]
  by_cases hnk : n = k
  · subst hnk
    by_cases hk : n = 0
    · subst hk; simp
    · have hadd_ne : (n : ℤ) + n ≠ 0 := by omega
      simp [hk, hadd_ne]
  · have hsub_ne : (n : ℤ) - k ≠ 0 := by omega
    have hadd_ne : (n : ℤ) + k ≠ 0 := by omega
    simp [hnk, hsub_ne, hadd_ne]

private lemma hasSum_poisson_cos (x : ℝ) :
    HasSum (fun n : ℕ ↦ ((1 / 2 : ℂ) ^ n) * (Real.cos ((n : ℝ) * x) : ℂ))
      ((((1 - (1 / 2 : ℂ) * Complex.exp (Complex.I * x))⁻¹).re : ℝ) : ℂ) := by
  let z : ℂ := (1 / 2 : ℂ) * Complex.exp (Complex.I * x)
  have hz_norm : ‖z‖ < 1 := by
    have hexp : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
      simpa only [mul_comm] using Complex.norm_exp_ofReal_mul_I x
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [norm_mul, hhalf, hexp, mul_one]
    norm_num
  have hgeom : HasSum (fun n : ℕ ↦ z ^ n) (1 - z)⁻¹ := hasSum_geometric_of_norm_lt_one hz_norm
  have hre : HasSum (fun n : ℕ ↦ (z ^ n).re) ((1 - z)⁻¹).re := Complex.reCLM.hasSum hgeom
  have hofReal : HasSum (fun n : ℕ ↦ ((z ^ n).re : ℂ)) ((((1 - z)⁻¹).re : ℝ) : ℂ) :=
    Complex.ofRealCLM.hasSum hre
  refine hofReal.congr_fun fun n ↦ ?_
  have hzn : z ^ n = (1 / 2 : ℂ) ^ n * Complex.exp ((((n : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_natCast_mul]
    congr 2
    push_cast
    ring
  rw [hzn]
  have hhalf_pow : (1 / 2 : ℂ) ^ n = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hhalf_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  push_cast
  rfl

/-- Concrete positive witness on $[0, 2\pi]$ (`volume.restrict (Set.Icc 0 (2 * Real.pi))`) with
the orthogonal cosine family `p n x = cos (n x)` and geometric coefficients `d n = (1 / 2) ^ n`,
evaluating the Poisson-kernel Fourier integral against every mode `k : ℕ`. -/
theorem orthogonalSeries_cos_Icc_witness (k : ℕ) :
    let μ := volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))
    let p : ℕ → ℝ → ℂ := fun n x ↦ (Real.cos ((n : ℝ) * x) : ℂ)
    let d : ℕ → ℂ := fun n ↦ (1 / 2 : ℂ) ^ n
    let F : ℝ → ℂ := fun x ↦
      ((((1 - (1 / 2 : ℂ) * Complex.exp (Complex.I * x))⁻¹).re : ℝ) : ℂ)
    Integrable (fun x ↦ F x * p k x) μ ∧
      HasSum (fun n ↦ d n * ∫ x, p n x * p k x ∂μ) (∫ x, F x * p k x ∂μ) ∧
      ∫ x, F x * p k x ∂μ =
        (1 / 2 : ℂ) ^ k * (if k = 0 then (2 * Real.pi : ℂ) else (Real.pi : ℂ)) := by
  intro μ p d F
  let s : ℕ → ℝ := fun _ ↦ Real.sqrt (2 * Real.pi)
  have hp_mem : ∀ n, MemLp (p n) 2 μ := by
    intro n
    have hcont : Continuous (p n) :=
      Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 ?_
    exact (hcont.norm.pow 2).continuousOn.integrableOn_Icc
  have hs_nonneg : ∀ n, 0 ≤ s n := fun _ ↦ Real.sqrt_nonneg _
  have hs_bound : ∀ n, ∫ x, ‖p n x‖ ^ 2 ∂μ ≤ (s n) ^ 2 := by
    intro n
    have hcont : Continuous (fun x ↦ ‖p n x‖ ^ 2) :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).norm.pow 2
    have hint1 : Integrable (fun x ↦ ‖p n x‖ ^ 2) μ := hcont.continuousOn.integrableOn_Icc
    have hint2 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hmono : ∫ x, ‖p n x‖ ^ 2 ∂μ ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ := by
      refine integral_mono hint1 hint2 fun x ↦ ?_
      simp only [p, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact Real.cos_sq_le_one _
    have hconst : ∫ _ : ℝ, (1 : ℝ) ∂μ = 2 * Real.pi := by
      simp only [μ, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
        sub_zero]
      exact ENNReal.toReal_ofReal (by positivity)
    exact hmono.trans_eq (hconst.trans (Real.sq_sqrt (by positivity)).symm)
  have hd_sum : Summable (fun n ↦ ‖d n‖ * s n) := by
    have hnorm : ∀ n : ℕ, ‖d n‖ = (1 / 2 : ℝ) ^ n := by
      intro n
      rw [norm_pow]
      norm_num
    simp_rw [hnorm]
    exact summable_geometric_two.mul_right (Real.sqrt (2 * Real.pi))
  have hF : ∀ᵐ x ∂μ, HasSum (fun n ↦ d n * p n x) (F x) :=
    Eventually.of_forall fun x ↦ hasSum_poisson_cos x
  have horth : ∀ n, n ≠ k → ∫ x, p n x * p k x ∂μ = 0 := by
    intro n hn
    rw [integral_cos_mul_cos_Icc n k, ite_eq_right hn]
  refine ⟨integrable_mul_of_hasSum_l2 hp_mem hs_nonneg hs_bound hd_sum hF k,
    hasSum_integral_mul_of_hasSum_l2 hp_mem hs_nonneg hs_bound hd_sum hF k, ?_⟩
  rw [integral_mul_eq_of_orthogonal hp_mem hs_nonneg hs_bound hd_sum hF k horth,
    integral_cos_mul_cos_Icc k k, ite_eq_left rfl]

/-- Concrete positive witness on counting measure over `ℕ` with orthonormal basis
`p n m = if m = n then 1 else 0` and geometric coefficients `d n = (1 / 2) ^ n`. -/
theorem orthogonalSeries_count_witness (k : ℕ) :
    let μ : Measure ℕ := Measure.count
    let p : ℕ → ℕ → ℂ := fun n m ↦ if m = n then 1 else 0
    let d : ℕ → ℂ := fun n ↦ (1 / 2 : ℂ) ^ n
    let F : ℕ → ℂ := fun m ↦ (1 / 2 : ℂ) ^ m
    Integrable (fun m ↦ F m * p k m) μ ∧
      HasSum (fun n ↦ d n * ∫ m, p n m * p k m ∂μ) (∫ m, F m * p k m ∂μ) ∧
      ∫ m, F m * p k m ∂μ = (1 / 2 : ℂ) ^ k := by
  intro μ p d F
  let s : ℕ → ℝ := fun _ ↦ 1
  have hp_mem : ∀ n, MemLp (p n) 2 μ := by
    intro n
    refine (memLp_two_iff_integrable_sq_norm (measurable_of_countable _).aestronglyMeasurable).2 ?_
    refine integrable_count_iff.2 (summable_of_ne_finset_zero (s := {n}) fun m hm ↦ ?_)
    have hmn : m ≠ n := by simpa using hm
    simp [p, hmn]
  have hs_nonneg : ∀ n, 0 ≤ s n := fun _ ↦ zero_le_one
  have hs_bound : ∀ n, ∫ m, ‖p n m‖ ^ 2 ∂μ ≤ (s n) ^ 2 := by
    intro n
    have hint : Integrable (fun m ↦ ‖p n m‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (hp_mem n).aestronglyMeasurable).1 (hp_mem n)
    rw [integral_countable hint]
    have hsingle : ∀ m : ℕ, m ≠ n → μ.real {m} • ‖p n m‖ ^ 2 = 0 := by
      intro m hm
      simp [p, hm]
    rw [tsum_eq_single n hsingle]
    simp [μ, p, s]
  have hd_sum : Summable (fun n ↦ ‖d n‖ * s n) := by
    have hnorm : (fun n : ℕ ↦ ‖d n‖ * s n) = fun n ↦ (1 / 2 : ℝ) ^ n := by
      ext n
      simp [d, s]
    rw [hnorm]
    exact summable_geometric_two
  have hF : ∀ᵐ m ∂μ, HasSum (fun n ↦ d n * p n m) (F m) := by
    refine Eventually.of_forall fun m ↦ ?_
    have hsingle : HasSum (fun n ↦ d n * p n m) (d m * p m m) :=
      hasSum_single m fun n hn ↦ by simp [p, Ne.symm hn]
    simpa [d, p, F] using hsingle
  have horth : ∀ n, n ≠ k → ∫ m, p n m * p k m ∂μ = 0 := by
    intro n hn
    have hzero : (fun m ↦ p n m * p k m) = 0 := by
      ext m
      by_cases hm : m = k
      · subst hm; simp [p, hn.symm]
      · simp [p, hm]
    simp [hzero]
  have hdiag : ∫ m, p k m * p k m ∂μ = 1 := by
    have hint : Integrable (fun m ↦ p k m * p k m) μ := (hp_mem k).integrable_mul (hp_mem k)
    rw [integral_countable hint, tsum_eq_single k (fun m hm ↦ by simp [p, hm])]
    simp [μ, p]
  refine ⟨integrable_mul_of_hasSum_l2 hp_mem hs_nonneg hs_bound hd_sum hF k,
    hasSum_integral_mul_of_hasSum_l2 hp_mem hs_nonneg hs_bound hd_sum hF k, ?_⟩
  rw [integral_mul_eq_of_orthogonal hp_mem hs_nonneg hs_bound hd_sum hF k horth, hdiag, mul_one]

private lemma norm_natCast_add_nat (m k : ℕ) : ‖((m : ℂ) + (k : ℂ))‖ = (m : ℝ) + k := by
  have hcast : ((m : ℂ) + (k : ℂ)) = ((((m : ℝ) + k : ℝ) : ℂ)) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma memLp_inv_nat_add_one_count :
    MemLp (fun m : ℕ ↦ ((m : ℂ) + 1)⁻¹) 2 Measure.count := by
  refine (memLp_two_iff_integrable_sq_norm (measurable_of_countable _).aestronglyMeasurable).2 ?_
  refine integrable_count_iff.2 ?_
  have h1 : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) := Real.summable_one_div_nat_pow.2 one_lt_two
  have h2 : Summable (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ ^ 2) := by
    simpa [one_div, add_comm] using (summable_nat_add_iff 1).2 h1
  refine h2.congr fun m ↦ ?_
  have hnorm1 : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
    simpa using norm_natCast_add_nat m 1
  rw [norm_pow, norm_inv, hnorm1, Real.norm_of_nonneg (by positivity)]

private lemma integral_sq_inv_nat_add_one_count :
    ∫ m : ℕ, ‖((m : ℂ) + 1)⁻¹‖ ^ 2 ∂Measure.count =
      (Real.sqrt (∑' m : ℕ, ‖((m : ℂ) + 1)⁻¹‖ ^ 2)) ^ 2 := by
  have hint : Integrable (fun m : ℕ ↦ ‖((m : ℂ) + 1)⁻¹‖ ^ 2) Measure.count :=
    (memLp_two_iff_integrable_sq_norm memLp_inv_nat_add_one_count.aestronglyMeasurable).1
      memLp_inv_nat_add_one_count
  rw [integral_countable hint]
  have hcnt : (fun m : ℕ ↦ (Measure.count : Measure ℕ).real {m} • ‖((m : ℂ) + 1)⁻¹‖ ^ 2) =
      fun m : ℕ ↦ ‖((m : ℂ) + 1)⁻¹‖ ^ 2 := by
    ext m; simp
  rw [hcnt]
  exact (Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)).symm

/-- Sharpness witness showing that dropping `Summable (fun n ↦ ‖d n‖ * s n)` allows
`Integrable (fun x ↦ F x * p k x) μ` to fail even when all $L^2$ and pointwise `HasSum`
hypotheses hold. -/
theorem exists_not_integrable_mul_of_not_summable :
    ∃ (p : ℕ → ℕ → ℂ) (d : ℕ → ℂ) (F : ℕ → ℂ) (s : ℕ → ℝ),
      (∀ n, MemLp (p n) 2 Measure.count) ∧
      (∀ n, 0 ≤ s n) ∧
      (∀ n, ∫ m, ‖p n m‖ ^ 2 ∂Measure.count ≤ (s n) ^ 2) ∧
      (∀ᵐ m ∂(Measure.count : Measure ℕ), HasSum (fun n ↦ d n * p n m) (F m)) ∧
      ¬ Summable (fun n ↦ ‖d n‖ * s n) ∧
      ¬ Integrable (fun m ↦ F m * p 0 m) Measure.count := by
  let p : ℕ → ℕ → ℂ := fun n m ↦ match n with
    | 0 => ((m : ℂ) + 1)⁻¹
    | j + 1 => if m = j then 1 else 0
  let d : ℕ → ℂ := fun n ↦ match n with
    | 0 => 0
    | _ + 1 => 1
  let F : ℕ → ℂ := fun _ ↦ 1
  let s : ℕ → ℝ := fun n ↦ match n with
    | 0 => Real.sqrt (∑' m : ℕ, ‖p 0 m‖ ^ 2)
    | _ + 1 => 1
  have hp_mem : ∀ n, MemLp (p n) 2 Measure.count := by
    intro n
    cases n with
    | zero => exact memLp_inv_nat_add_one_count
    | succ j =>
      refine (memLp_two_iff_integrable_sq_norm
        (measurable_of_countable _).aestronglyMeasurable).2 ?_
      refine integrable_count_iff.2 (summable_of_ne_finset_zero (s := {j}) fun m hm ↦ ?_)
      have hmj : m ≠ j := by simpa using hm
      simp [p, hmj]
  have hs_nonneg : ∀ n, 0 ≤ s n := by
    intro n
    cases n with
    | zero => exact Real.sqrt_nonneg _
    | succ _ => exact zero_le_one
  have hs_bound : ∀ n, ∫ m, ‖p n m‖ ^ 2 ∂Measure.count ≤ (s n) ^ 2 := by
    intro n
    cases n with
    | zero => exact le_of_eq integral_sq_inv_nat_add_one_count
    | succ j =>
      have hint : Integrable (fun m ↦ ‖p (j + 1) m‖ ^ 2) Measure.count :=
        (memLp_two_iff_integrable_sq_norm (hp_mem (j + 1)).aestronglyMeasurable).1
          (hp_mem (j + 1))
      rw [integral_countable hint, tsum_eq_single j fun m hm ↦ by simp [p, hm]]
      simp [p, s]
  have hF : ∀ᵐ m ∂(Measure.count : Measure ℕ), HasSum (fun n ↦ d n * p n m) (F m) := by
    refine Eventually.of_forall fun m ↦ ?_
    have hsng := hasSum_single (m + 1) (f := fun n ↦ d n * p n m) fun n hn ↦ by
      cases n with
      | zero => simp [d]
      | succ j =>
        have hjm : j ≠ m := fun h ↦ hn (congrArg Nat.succ h)
        simp [d, p, hjm.symm]
    simpa [d, p, F] using hsng
  have hnot_sum : ¬ Summable (fun n ↦ ‖d n‖ * s n) := by
    intro hsum
    have htend := hsum.tendsto_atTop_zero
    have hconst : (fun n : ℕ ↦ ‖d (n + 1)‖ * s (n + 1)) = fun _ ↦ (1 : ℝ) := by
      ext n
      simp [d, s]
    have hlim1 : Tendsto (fun n : ℕ ↦ ‖d (n + 1)‖ * s (n + 1)) atTop (𝓝 0) :=
      htend.comp (tendsto_add_atTop_nat 1)
    rw [hconst] at hlim1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim1)
  have hnot_int : ¬ Integrable (fun m ↦ F m * p 0 m) Measure.count := by
    rw [integrable_count_iff]
    have hnorm : (fun m : ℕ ↦ ‖F m * p 0 m‖) = fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ := by
      ext m
      dsimp only [F, p]
      rw [one_mul, norm_inv, show ((m : ℂ) + 1) = ((m : ℂ) + (1 : ℕ)) by norm_num,
        norm_natCast_add_nat]
      norm_num
    rw [hnorm]
    intro hsum
    have h0 : Summable (fun m : ℕ ↦ (m : ℝ)⁻¹) :=
      (summable_nat_add_iff 1).1 (by simpa [one_div, add_comm] using hsum)
    exact Real.not_summable_natCast_inv h0
  exact ⟨p, d, F, s, hp_mem, hs_nonneg, hs_bound, hF, hnot_sum, hnot_int⟩

/-- Sharpness witness showing that even when orthogonality `horth` and product integrability
`Integrable (fun x ↦ F x * p 0 x) μ` both hold, dropping `Summable (fun n ↦ ‖d n‖ * s n)` allows
both `hasSum_integral_mul_of_hasSum_l2` and `integral_mul_eq_of_orthogonal` to fail (`1 ≠ 0`). -/
theorem exists_not_integral_mul_eq_of_orthogonal_of_not_summable :
    ∃ (p : ℕ → ℕ → ℂ) (d : ℕ → ℂ) (F : ℕ → ℂ) (s : ℕ → ℝ),
      (∀ n, MemLp (p n) 2 Measure.count) ∧
      (∀ n, 0 ≤ s n) ∧
      (∀ n, ∫ m, ‖p n m‖ ^ 2 ∂Measure.count ≤ (s n) ^ 2) ∧
      (∀ᵐ m ∂(Measure.count : Measure ℕ), HasSum (fun n ↦ d n * p n m) (F m)) ∧
      (∀ n, n ≠ 0 → ∫ m, p n m * p 0 m ∂Measure.count = 0) ∧
      Integrable (fun m ↦ F m * p 0 m) Measure.count ∧
      ¬ Summable (fun n ↦ ‖d n‖ * s n) ∧
      ¬ HasSum (fun n ↦ d n * ∫ m, p n m * p 0 m ∂Measure.count)
        (∫ m, F m * p 0 m ∂Measure.count) ∧
      ∫ m, F m * p 0 m ∂Measure.count ≠ d 0 * ∫ m, p 0 m * p 0 m ∂Measure.count := by
  let p : ℕ → ℕ → ℂ := fun n m ↦ match n with
    | 0 => ((m : ℂ) + 1)⁻¹
    | j + 1 => if m = j then ((j : ℂ) + 1) else if m = j + 1 then -((j : ℂ) + 2) else 0
  let d : ℕ → ℂ := fun n ↦ match n with
    | 0 => 0
    | _ + 1 => 1
  let F : ℕ → ℂ := fun m ↦ if m = 0 then 1 else 0
  let s : ℕ → ℝ := fun n ↦ match n with
    | 0 => Real.sqrt (∑' m : ℕ, ‖p 0 m‖ ^ 2)
    | j + 1 => 2 * ((j : ℝ) + 2)
  have hp_mem : ∀ n, MemLp (p n) 2 Measure.count := by
    intro n
    cases n with
    | zero => exact memLp_inv_nat_add_one_count
    | succ j =>
      refine (memLp_two_iff_integrable_sq_norm
        (measurable_of_countable _).aestronglyMeasurable).2 ?_
      refine integrable_count_iff.2 (summable_of_ne_finset_zero (s := {j, j + 1}) fun m hm ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      dsimp only [p]
      rw [ite_eq_right hm.1, ite_eq_right hm.2]
      simp
  have hs_nonneg : ∀ n, 0 ≤ s n := by
    intro n
    cases n with
    | zero => exact Real.sqrt_nonneg _
    | succ j => dsimp [s]; positivity
  have hs_bound : ∀ n, ∫ m, ‖p n m‖ ^ 2 ∂Measure.count ≤ (s n) ^ 2 := by
    intro n
    cases n with
    | zero => exact le_of_eq integral_sq_inv_nat_add_one_count
    | succ j =>
      have hint : Integrable (fun m ↦ ‖p (j + 1) m‖ ^ 2) Measure.count :=
        (memLp_two_iff_integrable_sq_norm (hp_mem (j + 1)).aestronglyMeasurable).1
          (hp_mem (j + 1))
      rw [integral_countable hint]
      have hsupp : ∀ m ∉ ({j, j + 1} : Finset ℕ),
          (Measure.count : Measure ℕ).real {m} • ‖p (j + 1) m‖ ^ 2 = 0 := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        dsimp only [p]
        rw [ite_eq_right hm.1, ite_eq_right hm.2, norm_zero, zero_pow two_ne_zero, smul_zero]
      rw [tsum_eq_sum hsupp, sum_pair (Nat.ne_of_lt (Nat.lt_succ_self j))]
      have h1 : ‖p (j + 1) j‖ = (j : ℝ) + 1 := by
        dsimp only [p]
        rw [ite_eq_left rfl, show ((j : ℂ) + 1) = ((j : ℂ) + (1 : ℕ)) by norm_num,
          norm_natCast_add_nat]
        norm_num
      have h2 : ‖p (j + 1) (j + 1)‖ = (j : ℝ) + 2 := by
        have hne : j + 1 ≠ j := Nat.ne_of_gt (Nat.lt_succ_self j)
        dsimp only [p]
        rw [ite_eq_right hne, ite_eq_left rfl, norm_neg,
          show ((j : ℂ) + 2) = ((j : ℂ) + (2 : ℕ)) by norm_num, norm_natCast_add_nat]
        norm_num
      simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
      rw [h1, h2]
      dsimp [s]
      nlinarith
  have hF : ∀ᵐ m ∂(Measure.count : Measure ℕ), HasSum (fun n ↦ d n * p n m) (F m) := by
    refine Eventually.of_forall fun m ↦ ?_
    cases m with
    | zero =>
      have hsupp : ∀ n ∉ ({1} : Finset ℕ), d n * p n 0 = 0 := by
        intro n hn
        have hn1 : n ≠ 1 := by simpa using hn
        rcases n with _ | _ | k
        · simp [d]
        · exact absurd rfl hn1
        · simp [d, p]
      rw [show F 0 = ∑ n ∈ ({1} : Finset ℕ), d n * p n 0 by simp [F, d, p]]
      exact hasSum_sum_of_ne_finset_zero hsupp
    | succ m' =>
      have hsupp : ∀ n ∉ ({m' + 1, m' + 2} : Finset ℕ), d n * p n (m' + 1) = 0 := by
        intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        cases n with
        | zero => simp [d]
        | succ j =>
          have h1 : m' + 1 ≠ j := by omega
          have h2 : m' + 1 ≠ j + 1 := by omega
          dsimp only [d, p]
          rw [one_mul, ite_eq_right h1, ite_eq_right h2]
      have hsum_val : ∑ n ∈ ({m' + 1, m' + 2} : Finset ℕ), d n * p n (m' + 1) = F (m' + 1) := by
        rw [sum_pair (by omega)]
        simp [F, d, p]
        ring
      rw [← hsum_val]
      exact hasSum_sum_of_ne_finset_zero hsupp
  have horth : ∀ n, n ≠ 0 → ∫ m, p n m * p 0 m ∂Measure.count = 0 := by
    intro n hn
    rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨j, rfl⟩
    have hint : Integrable (fun m ↦ p (j + 1) m * p 0 m) Measure.count :=
      (hp_mem (j + 1)).integrable_mul (hp_mem 0)
    rw [integral_countable hint]
    have hsupp : ∀ m ∉ ({j, j + 1} : Finset ℕ),
        (Measure.count : Measure ℕ).real {m} • (p (j + 1) m * p 0 m) = 0 := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      dsimp only [p]
      rw [ite_eq_right hm.1, ite_eq_right hm.2, zero_mul, smul_zero]
    rw [tsum_eq_sum hsupp, sum_pair (Nat.ne_of_lt (Nat.lt_succ_self j))]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    have h1 : p (j + 1) j * p 0 j = 1 := by
      dsimp only [p]
      rw [ite_eq_left rfl]
      exact mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero j)
    have h2 : p (j + 1) (j + 1) * p 0 (j + 1) = -1 := by
      have hne : j + 1 ≠ j := Nat.ne_of_gt (Nat.lt_succ_self j)
      dsimp only [p]
      rw [ite_eq_right hne, ite_eq_left rfl, neg_mul]
      have hne0 : (j : ℂ) + 2 ≠ 0 := by
        rw [show (j : ℂ) + 2 = (((j + 2 : ℕ) : ℂ)) by push_cast; rfl]
        exact Nat.cast_ne_zero.mpr (by omega)
      rw [show (((j + 1 : ℕ) : ℂ) + 1) = (j : ℂ) + 2 by push_cast; ring,
        mul_inv_cancel₀ hne0]
    rw [h1, h2, add_neg_cancel]
  have hF_int : Integrable (fun m ↦ F m * p 0 m) Measure.count := by
    refine integrable_count_iff.2 (summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_)
    have hm0 : m ≠ 0 := by simpa using hm
    simp [F, hm0]
  have hF_val : ∫ m, F m * p 0 m ∂Measure.count = 1 := by
    rw [integral_countable hF_int, tsum_eq_single 0 fun m hm ↦ by simp [F, hm]]
    simp [F, p]
  have hnot_sum : ¬ Summable (fun n ↦ ‖d n‖ * s n) := by
    intro hsum
    have htend := (hsum.tendsto_atTop_zero).comp (tendsto_add_atTop_nat 1)
    have hge : ∀ n : ℕ, (1 : ℝ) ≤ ‖d (n + 1)‖ * s (n + 1) := by
      intro n
      simp only [d, norm_one, one_mul, s]
      linarith
    have h1 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hge)
    linarith
  have hnot_hasSum : ¬ HasSum (fun n ↦ d n * ∫ m, p n m * p 0 m ∂Measure.count)
      (∫ m, F m * p 0 m ∂Measure.count) := by
    intro hhs
    have hzero : (fun n ↦ d n * ∫ m, p n m * p 0 m ∂Measure.count) = 0 := by
      ext n
      cases n with
      | zero => simp [d]
      | succ j => simp [horth (j + 1) (Nat.succ_ne_zero j)]
    rw [hzero, hF_val] at hhs
    exact one_ne_zero (hhs.unique hasSum_zero)
  have hne_eq : ∫ m, F m * p 0 m ∂Measure.count ≠ d 0 * ∫ m, p 0 m * p 0 m ∂Measure.count := by
    rw [hF_val]
    simp [d]
  exact ⟨p, d, F, s, hp_mem, hs_nonneg, hs_bound, hF, horth, hF_int, hnot_sum,
    hnot_hasSum, hne_eq⟩

end Witnesses

end MeasureTheory
