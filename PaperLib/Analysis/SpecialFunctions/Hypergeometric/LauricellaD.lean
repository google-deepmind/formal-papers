module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BetaEuler
public import PaperLib.RingTheory.PowerSeries.LauricellaSeries.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Analytic Lauricella Hypergeometric Function $F_D$ and Euler Integral Representations

This module develops the complex- and real-analytic theory of Lauricella's fourth multivariate
hypergeometric function $F_D^{(n)}$ in arbitrary finite index types `σ` (`[Fintype σ]`):

1. **Analytic Lauricella $F_D$ series**: `Hypergeometric.lauricellaD`, definitional and origin
   API, index-equivalence invariance, absolute and unconditional convergence
   (`Hypergeometric.summable_norm_lauricellaD`, `Hypergeometric.summable_lauricellaD`,
   `Hypergeometric.hasSum_lauricellaD`) on `∀ i, ‖z i‖ < 1` for `∀ k : ℕ, c + k ≠ 0`, and
   one-variable reduction `Hypergeometric.lauricellaD_finOne_eq_ordinaryHypergeometric`.
2. **Complete Euler integral representation (Picard–Lauricella)**:
   `Hypergeometric.lauricellaDEuler` and `Hypergeometric.lauricellaDEulerReal`, integrability
   on `[0, 1]`, real-to-complex compatibility `Hypergeometric.lauricellaDEuler_eq_of_real`,
   conjugate-pair quadratic factor identity `Hypergeometric.lauricellaDEuler_conj_pair`, and
   complete Euler integral identifications `Hypergeometric.lauricellaDEuler_eq_lauricellaD` and
   `Hypergeometric.lauricellaDEulerReal_eq_lauricellaD`.
3. **Incomplete Lauricella Euler integral identities**: `[0, w]` incomplete Euler integrals
   (`Option σ` and `Fin.snoc` forms) and `[0, 1]` rescaled Euler integrals valid for any real
   `w < 1` (including `w < 0`) and complex conjugate pairs.
4. **Non-vacuity and sharpness witnesses**: closed-form evaluations and boundary counterexamples
   at `a = 0` and `ξ₀ = 1`.

## Main declarations

* `Hypergeometric.lauricellaD`, `Hypergeometric.lauricellaD_def`,
  `Hypergeometric.lauricellaD_zero`, `Hypergeometric.lauricellaD_comp_equiv`,
  `Hypergeometric.summable_norm_lauricellaD`, `Hypergeometric.summable_lauricellaD`,
  `Hypergeometric.hasSum_lauricellaD`,
  `Hypergeometric.lauricellaD_finOne_eq_ordinaryHypergeometric`.
* `Hypergeometric.lauricellaDEuler`, `Hypergeometric.lauricellaDEuler_def`,
  `Hypergeometric.lauricellaDEuler_comp_equiv`, `Hypergeometric.lauricellaDEulerReal`,
  `Hypergeometric.lauricellaDEulerReal_def`, `Hypergeometric.lauricellaDEulerReal_comp_equiv`,
  `Hypergeometric.intervalIntegrable_lauricellaDEulerIntegrand`,
  `Hypergeometric.intervalIntegrable_lauricellaDEulerRealIntegrand`,
  `Hypergeometric.lauricellaDEuler_zero`, `Hypergeometric.lauricellaDEulerReal_zero`,
  `Hypergeometric.lauricellaDEuler_eq_of_real`, `Hypergeometric.lauricellaDEuler_conj_pair`,
  `Hypergeometric.lauricellaDEuler_eq_lauricellaD`,
  `Hypergeometric.lauricellaDEulerReal_eq_lauricellaD`,
  `Hypergeometric.lauricellaDEulerReal_finOne_eq_ordinaryHypergeometric`.
* `Hypergeometric.intervalIntegrable_incompleteEulerRealIntegrand`,
  `Hypergeometric.intervalIntegrable_rescaledIncompleteEulerRealIntegrand`,
  `Hypergeometric.integral_rescaled_incompleteEulerReal_eq_lauricellaDEulerReal`,
  `Hypergeometric.integral_rpow_mul_one_sub_rpow_mul_prod_eq_lauricellaDEulerReal`,
  `Hypergeometric.integral_rpow_mul_one_sub_rpow_mul_prod_eq_lauricellaDEulerReal_snoc`,
  `Hypergeometric.intervalIntegrable_rescaledIncompleteEulerIntegrand`,
  `Hypergeometric.integral_rescaled_incompleteEuler_eq_lauricellaDEuler`,
  `Hypergeometric.integral_cpow_mul_one_sub_cpow_mul_prod_eq_lauricellaDEuler`,
  `Hypergeometric.integral_rescaled_incompleteEuler_quad_eq_lauricellaDEuler`.
* `Hypergeometric.lauricellaDEulerReal_finOne_witness`,
  `Hypergeometric.incompleteEulerReal_optionEmpty_witness`,
  `Hypergeometric.incompleteEulerReal_neg_arg_witness`,
  `Hypergeometric.not_intervalIntegrable_lauricellaDEulerReal_a_zero`,
  `Hypergeometric.not_integrable_and_not_summable_lauricellaD_boundary_one`.

## References

* Mohsen Fathi, J. R. Villanueva, Thiago R. P. Caramês, Alejandro Morales-Díaz, *Null geodesics
  around a black hole with weakly coupled global monopole charge*, arXiv:2409.17031 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial
open scoped BigOperators Nat Topology

namespace Hypergeometric

section Helpers

private lemma norm_ascPochhammer_eval_le (a : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c + k ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      ‖(ascPochhammer ℂ m).eval a‖ ≤ C * (1 + ε) ^ m * ‖(ascPochhammer ℂ m).eval c‖ := by
  have hpc_pos : ∀ m : ℕ, 0 < ‖(ascPochhammer ℂ m).eval c‖ := by
    intro m
    refine norm_pos_iff.mpr fun h ↦ ?_
    rw [ascPochhammer_eval_eq_zero_iff] at h
    rcases h with ⟨k, _, hkc⟩
    exact hc k (by linear_combination hkc)
  obtain ⟨K, hK⟩ := exists_nat_ge (‖c‖ + max 1 (‖a - c‖ / ε))
  have hstep : ∀ j : ℕ, K ≤ j → ‖a + j‖ ≤ (1 + ε) * ‖c + j‖ := by
    intro j hj
    have hj' : ‖c‖ + max 1 (‖a - c‖ / ε) ≤ j := hK.trans (Nat.cast_le.mpr hj)
    have htri : (j : ℝ) ≤ ‖c + j‖ + ‖c‖ := by
      simpa [sub_eq_add_neg] using norm_sub_le (c + (j : ℂ)) c
    have hcj_ge : max 1 (‖a - c‖ / ε) ≤ ‖c + j‖ := by linarith
    have hdiv_le : ‖a - c‖ ≤ ‖c + j‖ * ε :=
      (div_le_iff₀ hε).mp (le_trans (le_max_right _ _) hcj_ge)
    have ha_le : ‖a + j‖ ≤ ‖c + j‖ + ‖a - c‖ :=
      calc ‖a + j‖ = ‖(c + j) + (a - c)‖ := by ring_nf
        _ ≤ ‖c + j‖ + ‖a - c‖ := norm_add_le _ _
    calc ‖a + j‖
        ≤ ‖c + j‖ + ‖a - c‖ := ha_le
      _ ≤ ‖c + j‖ + ‖c + j‖ * ε := by linarith
      _ = (1 + ε) * ‖c + j‖ := by ring
  let C₀ : ℝ := (range (K + 1)).sup' nonempty_range_add_one
    fun m ↦ ‖(ascPochhammer ℂ m).eval a‖ / ‖(ascPochhammer ℂ m).eval c‖
  have hC₀_ge_one : 1 ≤ C₀ := by
    simpa using le_sup' (fun m ↦ ‖(ascPochhammer ℂ m).eval a‖ / ‖(ascPochhammer ℂ m).eval c‖)
      (mem_range.mpr (Nat.succ_pos K))
  refine ⟨C₀, lt_of_lt_of_le zero_lt_one hC₀_ge_one, fun m ↦ ?_⟩
  by_cases hm : m ≤ K
  · have hm_le : ‖(ascPochhammer ℂ m).eval a‖ / ‖(ascPochhammer ℂ m).eval c‖ ≤ C₀ :=
      le_sup' (fun k ↦ ‖(ascPochhammer ℂ k).eval a‖ / ‖(ascPochhammer ℂ k).eval c‖)
        (mem_range.mpr (Nat.lt_succ_of_le hm))
    have hm_mul : ‖(ascPochhammer ℂ m).eval a‖ ≤ C₀ * ‖(ascPochhammer ℂ m).eval c‖ :=
      (div_le_iff₀ (hpc_pos m)).mp hm_le
    calc ‖(ascPochhammer ℂ m).eval a‖
        ≤ C₀ * ‖(ascPochhammer ℂ m).eval c‖ := hm_mul
      _ = C₀ * 1 * ‖(ascPochhammer ℂ m).eval c‖ := by ring
      _ ≤ C₀ * (1 + ε) ^ m * ‖(ascPochhammer ℂ m).eval c‖ := by
          gcongr
          exact one_le_pow₀ (by linarith)
  · refine Nat.le_induction ?_ ?_ m (Nat.le_of_not_le hm)
    · have hK_le : ‖(ascPochhammer ℂ K).eval a‖ / ‖(ascPochhammer ℂ K).eval c‖ ≤ C₀ :=
        le_sup' (fun k ↦ ‖(ascPochhammer ℂ k).eval a‖ / ‖(ascPochhammer ℂ k).eval c‖)
          (mem_range.mpr (Nat.lt_succ_self K))
      have hK_mul : ‖(ascPochhammer ℂ K).eval a‖ ≤ C₀ * ‖(ascPochhammer ℂ K).eval c‖ :=
        (div_le_iff₀ (hpc_pos K)).mp hK_le
      calc ‖(ascPochhammer ℂ K).eval a‖
          ≤ C₀ * ‖(ascPochhammer ℂ K).eval c‖ := hK_mul
        _ = C₀ * 1 * ‖(ascPochhammer ℂ K).eval c‖ := by ring
        _ ≤ C₀ * (1 + ε) ^ K * ‖(ascPochhammer ℂ K).eval c‖ := by
            gcongr
            exact one_le_pow₀ (by linarith)
    · intro k hk ih
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul, norm_mul]
      calc ‖(ascPochhammer ℂ k).eval a‖ * ‖a + k‖
          ≤ (C₀ * (1 + ε) ^ k * ‖(ascPochhammer ℂ k).eval c‖) * ((1 + ε) * ‖c + k‖) :=
            mul_le_mul ih (hstep k hk) (norm_nonneg _)
              (mul_nonneg (mul_nonneg (le_trans zero_le_one hC₀_ge_one)
                (pow_nonneg (by linarith) k)) (norm_nonneg _))
        _ = C₀ * (1 + ε) ^ (k + 1) * (‖(ascPochhammer ℂ k).eval c‖ * ‖c + k‖) := by
            rw [pow_succ]; ring

private lemma summable_norm_ascPochhammer_div_factorial_mul_pow (b : ℂ) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ ‖(ascPochhammer ℂ k).eval b / (k ! : ℂ)‖ * r ^ k := by
  have hmem : (r : ℂ) ∈ Metric.eball (0 : ℂ)
      (ordinaryHypergeometricSeries ℂ b (1 : ℂ) (1 : ℂ)).radius :=
    Metric.eball_subset_eball (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ b 1 1) (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr]
      exact ENNReal.ofReal_lt_one.mpr hr1)
  refine ((ordinaryHypergeometricSeries ℂ b (1 : ℂ) (1 : ℂ)).summable_norm_apply hmem).congr
    fun k ↦ ?_
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, ascPochhammer_eval_one, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  congr 1
  field_simp [hk_ne]

private lemma hasSum_prod_fin_of_summable_norm :
    ∀ {d : ℕ} (f : Fin d → ℕ → ℂ),
      (∀ i : Fin d, Summable fun k : ℕ ↦ ‖f i k‖) →
      Summable (fun v : Fin d → ℕ ↦ ‖∏ i : Fin d, f i (v i)‖) ∧
        HasSum (fun v : Fin d → ℕ ↦ ∏ i : Fin d, f i (v i)) (∏ i : Fin d, ∑' k : ℕ, f i k) := by
  intro d
  induction d with
  | zero =>
    intro f _
    have h1 : HasSum (fun _ : Fin 0 → ℕ ↦ (1 : ℝ)) 1 :=
      (hasSum_ite_eq (0 : Fin 0 → ℕ) (1 : ℝ)).congr_fun fun v ↦ by
        rw [Subsingleton.elim v 0]; simp
    refine ⟨h1.summable.congr fun v ↦ by simp, ?_⟩
    simp
  | succ d ih =>
    intro f hf
    have hih := ih (fun i : Fin d ↦ f i.castSucc) fun i ↦ hf i.castSucc
    have hlast_norm : Summable fun k : ℕ ↦ ‖f (Fin.last d) k‖ := hf (Fin.last d)
    have hmul_norm : Summable fun p : ℕ × (Fin d → ℕ) ↦
        ‖f (Fin.last d) p.1 * ∏ i : Fin d, f i.castSucc (p.2 i)‖ :=
      hlast_norm.mul_norm hih.1
    have hmul_sum : HasSum
        (fun p : ℕ × (Fin d → ℕ) ↦ f (Fin.last d) p.1 * ∏ i : Fin d, f i.castSucc (p.2 i))
        ((∑' k : ℕ, f (Fin.last d) k) * ∏ i : Fin d, ∑' k : ℕ, f i.castSucc k) := by
      rw [← hih.2.tsum_eq, tsum_mul_tsum_of_summable_norm hlast_norm hih.1]
      exact hmul_norm.of_norm.hasSum
    let e : ℕ × (Fin d → ℕ) ≃ (Fin (d + 1) → ℕ) := Fin.snocEquiv (fun _ : Fin (d + 1) ↦ ℕ)
    have hprod_eq : ∀ p : ℕ × (Fin d → ℕ),
        (∏ i : Fin (d + 1), f i (e p i)) =
          f (Fin.last d) p.1 * ∏ i : Fin d, f i.castSucc (p.2 i) := by
      intro p
      dsimp only [e]
      rw [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, mul_comm]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    refine ⟨(Equiv.summable_iff e).mp (hmul_norm.congr fun p ↦ by
        dsimp only [Function.comp_apply]; rw [hprod_eq p]), ?_⟩
    rw [Fin.prod_univ_castSucc, mul_comm]
    exact (Equiv.hasSum_iff e).mp (hmul_sum.congr_fun fun p ↦ by
      dsimp only [Function.comp_apply]; rw [hprod_eq p])

private lemma hasSum_prod_finsupp_of_summable_norm {σ : Type*} [Fintype σ]
    (f : σ → ℕ → ℂ) (hf : ∀ i : σ, Summable fun k : ℕ ↦ ‖f i k‖) :
    Summable (fun n : σ →₀ ℕ ↦ ‖∏ i : σ, f i (n i)‖) ∧
      HasSum (fun n : σ →₀ ℕ ↦ ∏ i : σ, f i (n i)) (∏ i : σ, ∑' k : ℕ, f i k) := by
  let eσ : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  let eFin : (Fin (Fintype.card σ) → ℕ) ≃ (σ → ℕ) := Equiv.piCongrLeft (fun _ ↦ ℕ) eσ
  let e : (Fin (Fintype.card σ) → ℕ) ≃ (σ →₀ ℕ) := eFin.trans Finsupp.equivFunOnFinite.symm
  have hfin := hasSum_prod_fin_of_summable_norm (fun j : Fin (Fintype.card σ) ↦ f (eσ j))
    fun j ↦ hf (eσ j)
  have hprod_eq : ∀ v : Fin (Fintype.card σ) → ℕ,
      ∏ i : σ, f i (e v i) = ∏ j : Fin (Fintype.card σ), f (eσ j) (v j) := by
    intro v
    refine (Fintype.prod_equiv eσ _ _ fun j ↦ ?_).symm
    dsimp only [e, eFin]
    simp [Equiv.piCongrLeft_apply]
  have hprod_sum : ∏ i : σ, ∑' k : ℕ, f i k =
      ∏ j : Fin (Fintype.card σ), ∑' k : ℕ, f (eσ j) k :=
    (Fintype.prod_equiv eσ _ _ fun _ ↦ rfl).symm
  refine ⟨(Equiv.summable_iff e).mp (hfin.1.congr fun v ↦ by
      dsimp only [Function.comp_apply]; rw [hprod_eq v]), ?_⟩
  rw [hprod_sum]
  exact (Equiv.hasSum_iff e).mp (hfin.2.congr_fun fun v ↦ by
    dsimp only [Function.comp_apply]; rw [hprod_eq v])

private lemma add_natCast_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) (k : ℕ) :
    w + (k : ℂ) ≠ 0 := by
  intro h
  have hre : w.re + (k : ℝ) = 0 := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma ne_neg_natCast_of_re_pos {w : ℂ} (hw : 0 < w.re) (k : ℕ) :
    w ≠ -(k : ℂ) := by
  intro h
  have hre : w.re = -(k : ℝ) := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma one_sub_mul_mem_slitPlane {w : ℂ} (hw : w.im ≠ 0 ∨ w.re < 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - w * (t : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · left; simp
  · rcases hw with him | hre
    · right; simp [mul_ne_zero him ht_pos.ne']
    · left
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      by_cases hw0 : w.re ≤ 0
      · linarith [mul_nonpos_of_nonpos_of_nonneg hw0 ht0]
      · linarith [(mul_le_of_le_one_right (lt_of_not_ge hw0).le ht1).trans_lt hre]

private lemma one_sub_real_mul_pos {ξ t : ℝ} (hξ : ξ < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < 1 - ξ * t := by
  by_cases hξ0 : ξ ≤ 0
  · linarith [mul_nonpos_of_nonpos_of_nonneg hξ0 ht0]
  · linarith [(mul_le_of_le_one_right (lt_of_not_ge hξ0).le ht1).trans_lt hξ]

private lemma betaIntegral_eq_gamma_div {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    Complex.betaIntegral u v = Complex.Gamma u * Complex.Gamma v / Complex.Gamma (u + v) := by
  have huv : 0 < (u + v).re := by rw [Complex.add_re]; exact add_pos hu hv
  have hGuv : Complex.Gamma (u + v) ≠ 0 := Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos huv)
  rw [eq_div_iff hGuv, mul_comm, ← Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv]

private lemma continuousOn_finset_prod {ι α R : Type*} [TopologicalSpace α]
    [CommSemiring R] [TopologicalSpace R] [ContinuousMul R]
    {s : Finset ι} {f : ι → α → R} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end Helpers

/-! ### 1. Analytic Lauricella `F_D` Series -/

section Series

/-- Lauricella's `n`-variable hypergeometric function of type `D` (`F_D`):
`lauricellaD a b c z = ∑' n : σ →₀ ℕ, PaperLib.MvPowerSeries.lauricellaCoeff a b c n *`
`∏ i, z i ^ n i`. -/
def lauricellaD {σ : Type*} [Fintype σ] (a : ℂ) (b : σ → ℂ) (c : ℂ) (z : σ → ℂ) : ℂ :=
  ∑' n : σ →₀ ℕ, PaperLib.MvPowerSeries.lauricellaCoeff a b c n * ∏ i, z i ^ n i

/-- Definitional expansion of `Hypergeometric.lauricellaD`. -/
theorem lauricellaD_def {σ : Type*} [Fintype σ] (a : ℂ) (b : σ → ℂ) (c : ℂ) (z : σ → ℂ) :
    lauricellaD a b c z =
      ∑' n : σ →₀ ℕ, PaperLib.MvPowerSeries.lauricellaCoeff a b c n * ∏ i, z i ^ n i := by
  rfl

/-- Origin evaluation `lauricellaD a b c 0 = 1`. -/
@[simp, grind =]
theorem lauricellaD_zero {σ : Type*} [Fintype σ] (a : ℂ) (b : σ → ℂ) (c : ℂ) :
    lauricellaD a b c 0 = 1 := by
  rw [lauricellaD_def, tsum_eq_single 0]
  · simp
  · intro n hn
    have hne : ∃ i : σ, n i ≠ 0 := by
      by_contra h
      push Not at h
      exact hn (Finsupp.ext h)
    rcases hne with ⟨i, hi⟩
    simp only [Pi.zero_apply]
    rw [Finset.prod_eq_zero (mem_univ i) (zero_pow hi), mul_zero]

/-- Invariance of `Hypergeometric.lauricellaD` under reindexing `σ` along an equivalence. -/
theorem lauricellaD_comp_equiv {σ τ : Type*} [Fintype σ] [Fintype τ] (e : τ ≃ σ)
    (a : ℂ) (b : σ → ℂ) (c : ℂ) (z : σ → ℂ) :
    lauricellaD a (b ∘ e) c (z ∘ e) = lauricellaD a b c z := by
  rw [lauricellaD_def, lauricellaD_def, ← (Finsupp.domCongr e).toEquiv.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  have hdeg : (Finsupp.domCongr e m).degree = m.degree := by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
    exact (Fintype.sum_equiv e _ _ fun i ↦ by simp).symm
  have hprod_b : (∏ j : σ, (ascPochhammer ℂ ((Finsupp.domCongr e m) j)).eval (b j)) =
      ∏ i : τ, (ascPochhammer ℂ (m i)).eval (b (e i)) :=
    (Fintype.prod_equiv e _ _ fun i ↦ by simp).symm
  have hprod_one : (∏ j : σ, (ascPochhammer ℂ ((Finsupp.domCongr e m) j)).eval (1 : ℂ)) =
      ∏ i : τ, (ascPochhammer ℂ (m i)).eval (1 : ℂ) :=
    (Fintype.prod_equiv e _ _ fun i ↦ by simp).symm
  have hprod_z : (∏ j : σ, z j ^ (Finsupp.domCongr e m) j) = ∏ i : τ, (z (e i)) ^ m i :=
    (Fintype.prod_equiv e _ _ fun i ↦ by simp).symm
  rw [show (Finsupp.domCongr e).toEquiv m = Finsupp.domCongr e m from rfl]
  rw [PaperLib.MvPowerSeries.lauricellaCoeff_def, PaperLib.MvPowerSeries.lauricellaCoeff_def,
    hdeg, hprod_b, hprod_one, hprod_z]
  simp only [Function.comp_apply]

/-- Absolute summability of the Lauricella `F_D` series on the unit polydisk `∀ i, ‖z i‖ < 1`
whenever `∀ k : ℕ, c + k ≠ 0`. -/
theorem summable_norm_lauricellaD {σ : Type*} [Fintype σ] (a : ℂ) (b : σ → ℂ) {c : ℂ}
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : σ → ℂ} (hz : ∀ i, ‖z i‖ < 1) :
    Summable fun n : σ →₀ ℕ ↦
      ‖PaperLib.MvPowerSeries.lauricellaCoeff a b c n * ∏ i, z i ^ n i‖ := by
  let r : ℝ := ((Finset.univ.sup fun i : σ ↦ ‖z i‖₊ : NNReal) : ℝ)
  have hr_lt : r < 1 := by
    change ((Finset.univ.sup fun i : σ ↦ ‖z i‖₊ : NNReal) : ℝ) < 1
    rw [← NNReal.coe_one, NNReal.coe_lt_coe, Finset.sup_lt_iff zero_lt_one]
    exact fun i _ ↦ hz i
  let ε : ℝ := (1 - r) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hprod_lt : ∀ i : σ, (1 + ε) * ‖z i‖ < 1 := by
    intro i
    have hzi_le : ‖z i‖ ≤ r :=
      NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : σ ↦ ‖z j‖₊) (mem_univ i))
    have h1r : (1 + ε) * r < 1 := by
      have hsub : 0 ≤ 1 - r := sub_nonneg.mpr hr_lt.le
      dsimp only [ε]
      nlinarith
    exact (mul_le_mul_of_nonneg_left hzi_le (by linarith)).trans_lt h1r
  obtain ⟨C, _, hC⟩ := norm_ascPochhammer_eval_le a hc hε_pos
  have hC_div : ∀ m : ℕ,
      ‖(ascPochhammer ℂ m).eval a‖ / ‖(ascPochhammer ℂ m).eval c‖ ≤ C * (1 + ε) ^ m := by
    intro m
    have hm_pos : 0 < ‖(ascPochhammer ℂ m).eval c‖ := norm_pos_iff.mpr fun h ↦ by
      rw [ascPochhammer_eval_eq_zero_iff] at h
      rcases h with ⟨k, _, hkc⟩
      exact hc k (by linear_combination hkc)
    exact (div_le_iff₀ hm_pos).mpr (hC m)
  let f : σ → ℕ → ℂ := fun i k ↦
    ((ascPochhammer ℂ k).eval (b i) / (k ! : ℂ)) * (((1 + ε) * ‖z i‖ : ℝ) : ℂ) ^ k
  have hf_sum : ∀ i : σ, Summable fun k : ℕ ↦ ‖f i k‖ := by
    intro i
    refine (summable_norm_ascPochhammer_div_factorial_mul_pow (b i)
      (mul_nonneg (by linarith) (norm_nonneg _)) (hprod_lt i)).congr fun k ↦ ?_
    simp only [f, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 + ε), norm_norm]
  have hprod_sum : Summable fun n : σ →₀ ℕ ↦ C * ‖∏ i : σ, f i (n i)‖ :=
    (hasSum_prod_finsupp_of_summable_norm f hf_sum).1.mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hprod_sum
  have hdeg : (1 + ε) ^ n.degree = ∏ i : σ, (1 + ε) ^ n i := by
    rw [Finsupp.degree_eq_sum, prod_pow_eq_pow_sum]
  have hcoeff : ‖PaperLib.MvPowerSeries.lauricellaCoeff a b c n * ∏ i, z i ^ n i‖ =
      (‖(ascPochhammer ℂ n.degree).eval a‖ / ‖(ascPochhammer ℂ n.degree).eval c‖) *
        ∏ i : σ, ‖(ascPochhammer ℂ (n i)).eval (b i) / ((n i)! : ℂ)‖ * ‖z i‖ ^ n i := by
    rw [PaperLib.MvPowerSeries.lauricellaCoeff_def, norm_mul, norm_div, norm_mul, norm_mul,
      norm_prod, norm_prod, norm_prod]
    have h1 : (∏ i : σ, ‖(ascPochhammer ℂ (n i)).eval (1 : ℂ)‖) = ∏ i : σ, ((n i)! : ℝ) :=
      prod_congr rfl fun i _ ↦ by rw [ascPochhammer_eval_one, Complex.norm_natCast]
    have hzprod : (∏ i : σ, ‖z i ^ n i‖) = ∏ i : σ, ‖z i‖ ^ n i :=
      prod_congr rfl fun i _ ↦ norm_pow _ _
    have hdivprod : (∏ i : σ, ‖(ascPochhammer ℂ (n i)).eval (b i)‖) / (∏ i : σ, ((n i)! : ℝ)) =
        ∏ i : σ, ‖(ascPochhammer ℂ (n i)).eval (b i) / ((n i)! : ℂ)‖ := by
      rw [← prod_div_distrib]
      exact prod_congr rfl fun i _ ↦ by rw [norm_div, Complex.norm_natCast]
    rw [h1, hzprod, mul_div_mul_comm, hdivprod, mul_assoc, ← prod_mul_distrib]
  have hprod_nn : 0 ≤ ∏ i : σ,
      ‖(ascPochhammer ℂ (n i)).eval (b i) / ((n i)! : ℂ)‖ * ‖z i‖ ^ n i :=
    prod_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
  have hrhs_eq : C * ‖∏ i : σ, f i (n i)‖ =
      C * (1 + ε) ^ n.degree *
        ∏ i : σ, ‖(ascPochhammer ℂ (n i)).eval (b i) / ((n i)! : ℂ)‖ * ‖z i‖ ^ n i := by
    rw [norm_prod, hdeg, mul_assoc C, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    simp only [f, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 + ε), norm_norm, mul_pow]
    ring
  rw [hcoeff, hrhs_eq]
  exact mul_le_mul_of_nonneg_right (hC_div n.degree) hprod_nn

/-- Unconditional summability of the Lauricella `F_D` series on `∀ i, ‖z i‖ < 1` whenever
`∀ k : ℕ, c + k ≠ 0`. -/
theorem summable_lauricellaD {σ : Type*} [Fintype σ] (a : ℂ) (b : σ → ℂ) {c : ℂ}
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : σ → ℂ} (hz : ∀ i, ‖z i‖ < 1) :
    Summable fun n : σ →₀ ℕ ↦
      PaperLib.MvPowerSeries.lauricellaCoeff a b c n * ∏ i, z i ^ n i :=
  (summable_norm_lauricellaD a b hc hz).of_norm

/-- `HasSum` witness for `Hypergeometric.lauricellaD` on `∀ i, ‖z i‖ < 1` when
`∀ k : ℕ, c + k ≠ 0`. -/
theorem hasSum_lauricellaD {σ : Type*} [Fintype σ] (a : ℂ) (b : σ → ℂ) {c : ℂ}
    (hc : ∀ k : ℕ, c + k ≠ 0) {z : σ → ℂ} (hz : ∀ i, ‖z i‖ < 1) :
    HasSum (fun n : σ →₀ ℕ ↦
      PaperLib.MvPowerSeries.lauricellaCoeff a b c n * ∏ i, z i ^ n i)
      (lauricellaD a b c z) :=
  (summable_lauricellaD a b hc hz).hasSum

/-- One-variable specialization (`σ = Fin 1`): `lauricellaD` coincides with Gauss's
`ordinaryHypergeometric`. -/
theorem lauricellaD_finOne_eq_ordinaryHypergeometric (a : ℂ) (b : Fin 1 → ℂ) (c : ℂ)
    (z : Fin 1 → ℂ) :
    lauricellaD a b c z = ordinaryHypergeometric a (b 0) c (z 0) := by
  let e : ℕ ≃ (Fin 1 →₀ ℕ) :=
    { toFun := Finsupp.single (0 : Fin 1)
      invFun := fun n ↦ n 0
      left_inv := fun _ ↦ Finsupp.single_eq_same
      right_inv := fun n ↦ Finsupp.ext fun i ↦ by fin_cases i; simp }
  have hb : b = ![b 0] := funext fun i ↦ by fin_cases i; rfl
  have he_app : ∀ m, e m = Finsupp.single (0 : Fin 1) m := fun _ ↦ rfl
  rw [lauricellaD_def, ← e.tsum_eq, ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [he_app m, hb,
    PaperLib.MvPowerSeries.lauricellaCoeff_finOne_eq_ordinaryHypergeometricCoefficient]
  simp [ordinaryHypergeometricCoefficient, smul_eq_mul]

end Series

/-! ### 2. Complete Euler Integral Representation -/

section CompleteEuler

/-- Complex Euler integral representation of Lauricella's `F_D`:
`Γ(c) / (Γ(a) * Γ(c - a))` times
`∫ t in 0..1, t^(a - 1) * (1 - t)^(c - a - 1) * ∏ i, (1 - z i * t)^(-b i)`. -/
def lauricellaDEuler {σ : Type*} [Fintype σ] (a : ℂ) (b : σ → ℂ) (c : ℂ) (z : σ → ℂ) : ℂ :=
  (Complex.Gamma c / (Complex.Gamma a * Complex.Gamma (c - a))) *
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (c - a - 1) *
      ∏ i, (1 - z i * (t : ℂ)) ^ (-b i)

/-- Definitional expansion of `Hypergeometric.lauricellaDEuler`. -/
theorem lauricellaDEuler_def {σ : Type*} [Fintype σ] (a : ℂ) (b : σ → ℂ) (c : ℂ)
    (z : σ → ℂ) :
    lauricellaDEuler a b c z =
      (Complex.Gamma c / (Complex.Gamma a * Complex.Gamma (c - a))) *
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (c - a - 1) *
          ∏ i, (1 - z i * (t : ℂ)) ^ (-b i) := by
  rfl

/-- Reindexing invariance for `Hypergeometric.lauricellaDEuler`. -/
theorem lauricellaDEuler_comp_equiv {σ τ : Type*} [Fintype σ] [Fintype τ] (e : τ ≃ σ)
    (a : ℂ) (b : σ → ℂ) (c : ℂ) (z : σ → ℂ) :
    lauricellaDEuler a (b ∘ e) c (z ∘ e) = lauricellaDEuler a b c z := by
  simp only [lauricellaDEuler_def]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1
  exact Fintype.prod_equiv e (fun i ↦ (1 - z (e i) * (t : ℂ)) ^ (-b (e i)))
    (fun j ↦ (1 - z j * (t : ℂ)) ^ (-b j)) fun _ ↦ rfl

/-- Real Euler integral representation of Lauricella's `F_D`:
`Γ(c) / (Γ(a) * Γ(c - a))` times
`∫ t in 0..1, t^(a - 1) * (1 - t)^(c - a - 1) * ∏ i, (1 - ξ i * t)^(-b i)`. -/
def lauricellaDEulerReal {σ : Type*} [Fintype σ] (a : ℝ) (b : σ → ℝ) (c : ℝ)
    (ξ : σ → ℝ) : ℝ :=
  (Real.Gamma c / (Real.Gamma a * Real.Gamma (c - a))) *
    ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (c - a - 1) * ∏ i, (1 - ξ i * t) ^ (-b i)

/-- Definitional expansion of `Hypergeometric.lauricellaDEulerReal`. -/
theorem lauricellaDEulerReal_def {σ : Type*} [Fintype σ] (a : ℝ) (b : σ → ℝ) (c : ℝ)
    (ξ : σ → ℝ) :
    lauricellaDEulerReal a b c ξ =
      (Real.Gamma c / (Real.Gamma a * Real.Gamma (c - a))) *
        ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (c - a - 1) *
          ∏ i, (1 - ξ i * t) ^ (-b i) := by
  rfl

/-- Reindexing invariance for `Hypergeometric.lauricellaDEulerReal`. -/
theorem lauricellaDEulerReal_comp_equiv {σ τ : Type*} [Fintype σ] [Fintype τ] (e : τ ≃ σ)
    (a : ℝ) (b : σ → ℝ) (c : ℝ) (ξ : σ → ℝ) :
    lauricellaDEulerReal a (b ∘ e) c (ξ ∘ e) = lauricellaDEulerReal a b c ξ := by
  simp only [lauricellaDEulerReal_def]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1
  exact Fintype.prod_equiv e (fun i ↦ (1 - ξ (e i) * t) ^ (-b (e i)))
    (fun j ↦ (1 - ξ j * t) ^ (-b j)) fun _ ↦ rfl

/-- Interval integrability on `[0, 1]` of the complex Lauricella Euler integrand whenever
`0 < a.re`, `a.re < c.re`, and every `z i` avoids `[1, ∞)` (i.e. `(z i).im ≠ 0 ∨ (z i).re < 1`).
-/
theorem intervalIntegrable_lauricellaDEulerIntegrand {σ : Type*} [Fintype σ] {a : ℂ}
    (b : σ → ℂ) {c : ℂ} (ha : 0 < a.re) (hac : a.re < c.re) {z : σ → ℂ}
    (hz : ∀ i, (z i).im ≠ 0 ∨ (z i).re < 1) :
    IntervalIntegrable
      (fun t : ℝ ↦
        (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (c - a - 1) * ∏ i, (1 - z i * (t : ℂ)) ^ (-b i))
      volume 0 1 := by
  have hca : 0 < (c - a).re := by rw [Complex.sub_re]; linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ ∏ i : σ, (1 - z i * (t : ℂ)) ^ (-b i))
      (Set.uIcc 0 1) := by
    refine continuousOn_finset_prod fun i _ ↦ ?_
    refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ContinuousAt.cpow (by fun_prop) (by fun_prop)
      (one_sub_mul_mem_slitPlane (hz i) ht.1 ht.2)
  exact (Complex.betaIntegral_convergent ha hca).mul_continuousOn hcont

/-- Interval integrability on `[0, 1]` of the real Lauricella Euler integrand whenever
`0 < a`, `a < c`, and `∀ i, ξ i < 1`. -/
theorem intervalIntegrable_lauricellaDEulerRealIntegrand {σ : Type*} [Fintype σ] {a : ℝ}
    (b : σ → ℝ) {c : ℝ} (ha : 0 < a) (hac : a < c) {ξ : σ → ℝ} (hξ : ∀ i, ξ i < 1) :
    IntervalIntegrable
      (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (c - a - 1) * ∏ i, (1 - ξ i * t) ^ (-b i))
      volume 0 1 := by
  have hca : 0 < c - a := sub_pos.mpr hac
  have hbeta := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hca (u := 0) (v := 1)
  have hcont : ContinuousOn (fun t : ℝ ↦ ∏ i : σ, (1 - ξ i * t) ^ (-b i)) (Set.uIcc 0 1) := by
    refine continuousOn_finset_prod fun i _ ↦ ?_
    refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ContinuousAt.rpow (by fun_prop) (by fun_prop)
      (Or.inl (one_sub_real_mul_pos (hξ i) ht.1 ht.2).ne')
  exact hbeta.mul_continuousOn hcont

/-- Origin evaluation `lauricellaDEuler a b c 0 = 1` for `0 < a.re < c.re`. -/
theorem lauricellaDEuler_zero {σ : Type*} [Fintype σ] {a : ℂ} (b : σ → ℂ) {c : ℂ}
    (ha : 0 < a.re) (hac : a.re < c.re) :
    lauricellaDEuler a b c 0 = 1 := by
  have hca : 0 < (c - a).re := by rw [Complex.sub_re]; linarith
  have hc : 0 < c.re := ha.trans hac
  have hGa : Complex.Gamma a ≠ 0 := Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos ha)
  have hGca : Complex.Gamma (c - a) ≠ 0 := Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hca)
  have hGc : Complex.Gamma c ≠ 0 := Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hc)
  have hint : (∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (c - a - 1) *
        ∏ i : σ, (1 - (0 : σ → ℂ) i * (t : ℂ)) ^ (-b i)) =
      Complex.betaIntegral a (c - a) := by
    rw [Complex.betaIntegral]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp
  rw [lauricellaDEuler_def, hint, betaIntegral_eq_gamma_div ha hca, show a + (c - a) = c by ring]
  field_simp [hGa, hGca, hGc]

/-- Origin evaluation `lauricellaDEulerReal a b c 0 = 1` for `0 < a < c`. -/
theorem lauricellaDEulerReal_zero {σ : Type*} [Fintype σ] {a : ℝ} (b : σ → ℝ) {c : ℝ}
    (ha : 0 < a) (hac : a < c) :
    lauricellaDEulerReal a b c 0 = 1 := by
  have hca : 0 < c - a := sub_pos.mpr hac
  have hc : 0 < c := ha.trans hac
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGca : Real.Gamma (c - a) ≠ 0 := (Real.Gamma_pos_of_pos hca).ne'
  have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  have hint : (∫ t in (0 : ℝ)..1,
      t ^ (a - 1) * (1 - t) ^ (c - a - 1) * ∏ i : σ, (1 - (0 : σ → ℝ) i * t) ^ (-b i)) =
      ProbabilityTheory.beta a (c - a) := by
    rw [← TauCeti.integral_rpow_mul_one_sub_rpow ha hca]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp
  rw [lauricellaDEulerReal_def, hint, ProbabilityTheory.beta, show a + (c - a) = c by ring]
  field_simp [hGa, hGca, hGc]

/-- Real-to-complex compatibility of the Euler integral representation for `0 < a < c` and
`∀ i, ξ i < 1`. -/
theorem lauricellaDEuler_eq_of_real {σ : Type*} [Fintype σ] {a : ℝ} (b : σ → ℝ) {c : ℝ}
    (ha : 0 < a) (hac : a < c) {ξ : σ → ℝ} (hξ : ∀ i, ξ i < 1) :
    lauricellaDEuler (a : ℂ) (fun i ↦ (b i : ℂ)) (c : ℂ) (fun i ↦ (ξ i : ℂ)) =
      (lauricellaDEulerReal a b c ξ : ℂ) := by
  have h_congr :
      (∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((c : ℂ) - (a : ℂ) - 1) *
          ∏ i, (1 - (ξ i : ℂ) * (t : ℂ)) ^ (-(b i : ℂ))) =
      ∫ t in (0 : ℝ)..1,
        Complex.ofRealCLM
          (t ^ (a - 1) * (1 - t) ^ (c - a - 1) * ∏ i, (1 - ξ i * t) ^ (-b i)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hprod : (∏ i : σ, (1 - (ξ i : ℂ) * (t : ℂ)) ^ (-(b i : ℂ))) =
        ((∏ i : σ, (1 - ξ i * t) ^ (-b i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine prod_congr rfl fun i _ ↦ ?_
      have hpos : 0 ≤ 1 - ξ i * t := (one_sub_real_mul_pos (hξ i) ht.1 ht.2).le
      rw [show (1 - (ξ i : ℂ) * (t : ℂ)) = ((1 - ξ i * t : ℝ) : ℂ) by push_cast; rfl,
        show (-(b i : ℂ)) = ((-b i : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hpos (-b i)]
    rw [show ((a : ℂ) - 1) = ((a - 1 : ℝ) : ℂ) by push_cast; rfl,
      show ((c : ℂ) - (a : ℂ) - 1) = ((c - a - 1 : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow ht.1 (a - 1),
      ← Complex.ofReal_cpow (sub_nonneg.mpr ht.2) (c - a - 1), hprod]
    simp [Complex.ofRealCLM_apply]
  have hint_real := Complex.ofRealCLM.intervalIntegral_comp_comm
    (intervalIntegrable_lauricellaDEulerRealIntegrand b ha hac hξ)
  rw [lauricellaDEuler_def, lauricellaDEulerReal_def, h_congr, hint_real,
    show ((c : ℂ) - (a : ℂ)) = ((c - a : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  simp [Complex.ofRealCLM_apply]

/-- Conjugate-pair quadratic collapse for complex powers: for `w : ℂ` with `w.im ≠ 0` and
`r, t : ℝ`, `(1 - w * t) ^ r * (1 - star w * t) ^ r` equals
`((1 - 2 * w.re * t + Complex.normSq w * t ^ 2) ^ r : ℂ)`. -/
theorem lauricellaDEuler_conj_pair {w : ℂ} (hw : w.im ≠ 0) (r t : ℝ) :
    (1 - w * (t : ℂ)) ^ (r : ℂ) * (1 - star w * (t : ℂ)) ^ (r : ℂ) =
      (((1 - 2 * w.re * t + Complex.normSq w * t ^ 2) ^ r : ℝ) : ℂ) := by
  let u : ℂ := 1 - w * (t : ℂ)
  have hu_conj : 1 - star w * (t : ℂ) = star u := by
    dsimp only [u]
    simp only [star_sub, star_one, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
  have hu_arg : u.arg ≠ Real.pi := by
    by_cases ht : t = 0
    · simp [u, ht, Real.pi_ne_zero.symm]
    · have hu_im : u.im ≠ 0 := by dsimp only [u]; simp [mul_ne_zero hw ht]
      intro harg
      exact hu_im (Complex.arg_eq_pi_iff.mp harg).2
  have hconj_cpow : (star u) ^ (r : ℂ) = star (u ^ (r : ℂ)) := by
    have h1 := Complex.cpow_conj u (r : ℂ) hu_arg
    rw [Complex.conj_ofReal] at h1
    simpa using (congrArg star h1).symm
  have hsq : u ^ (r : ℂ) * star (u ^ (r : ℂ)) = ((‖u ^ (r : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm_u : ‖u ^ (r : ℂ)‖ ^ 2 = Complex.normSq u ^ r := by
    rw [Complex.norm_cpow_real, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg u),
      mul_comm r 2, Real.rpow_mul (norm_nonneg u), Real.rpow_two, Complex.normSq_eq_norm_sq]
  have hnormSq_u : Complex.normSq u = 1 - 2 * w.re * t + Complex.normSq w * t ^ 2 := by
    dsimp only [u]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hu_conj, hconj_cpow, hsq, hnorm_u, hnormSq_u]

/-- **Picard–Lauricella complete Euler integral theorem**: for `0 < a.re`, `a.re < c.re`, and
`∀ i, ‖z i‖ < 1`, `lauricellaDEuler a b c z = lauricellaD a b c z`. -/
theorem lauricellaDEuler_eq_lauricellaD {σ : Type*} [Fintype σ] {a : ℂ} (b : σ → ℂ) {c : ℂ}
    (ha : 0 < a.re) (hac : a.re < c.re) {z : σ → ℂ} (hz : ∀ i, ‖z i‖ < 1) :
    lauricellaDEuler a b c z = lauricellaD a b c z := by
  have hca : 0 < (c - a).re := by rw [Complex.sub_re]; linarith
  have hc_re : 0 < c.re := ha.trans hac
  have hB_ne : Complex.betaIntegral a (c - a) ≠ 0 := by
    rw [betaIntegral_eq_gamma_div ha hca, show a + (c - a) = c by ring]
    exact div_ne_zero
      (mul_ne_zero (Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos ha))
        (Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hca)))
      (Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos hc_re))
  have hCount : Countable (σ →₀ ℕ) :=
    ((Finsupp.equivFunOnFinite.trans
      (Equiv.piCongrLeft (fun _ ↦ ℕ) (Fintype.equivFin σ).symm).symm).injective).countable
  let coeff : σ → ℕ → ℂ := fun i k ↦ ((ascPochhammer ℂ k).eval (b i) / (k ! : ℂ)) * z i ^ k
  have hcoeff_sum : ∀ i : σ, Summable fun k : ℕ ↦ ‖coeff i k‖ := fun i ↦
    (summable_norm_ascPochhammer_div_factorial_mul_pow (b i)
      (norm_nonneg (z i)) (hz i)).congr fun k ↦ by simp only [coeff, norm_mul, norm_pow]
  let F : (σ →₀ ℕ) → ℝ → ℂ := fun n t ↦
    (∏ i : σ, coeff i (n i)) *
      ((t : ℂ) ^ (a + n.degree - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - 1))
  have hF_int : ∀ n : σ →₀ ℕ,
      Integrable (F n) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro n
    have han : 0 < (a + n.degree).re := by
      rw [Complex.add_re, Complex.natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) n.degree]
    have hbi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent han hca)
    exact (hbi.congr_fun (fun t _ ↦ by push_cast; rfl) measurableSet_Ioo).const_mul _
  have hreal_int : IntegrableOn (fun t : ℝ ↦ t ^ (a.re - 1) * (1 - t) ^ ((c - a).re - 1))
      (Set.Ioo (0 : ℝ) 1) volume :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hca⟩
  have hC_sum : Summable fun n : σ →₀ ℕ ↦ ‖∏ i : σ, coeff i (n i)‖ :=
    (hasSum_prod_finsupp_of_summable_norm coeff hcoeff_sum).1
  have hF_sum : Summable fun n : σ →₀ ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_)
      (hC_sum.mul_right (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a.re - 1) * (1 - t) ^ ((c - a).re - 1)))
    have hnorm_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ‖F n t‖ ≤ ‖∏ i : σ, coeff i (n i)‖ * (t ^ (a.re - 1) * (1 - t) ^ ((c - a).re - 1)) := by
      intro t ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
        Complex.norm_cpow_eq_rpow_re_of_pos h1t, Complex.sub_re, Complex.add_re,
        Complex.natCast_re, Complex.one_re]
      have ht_pow : t ^ (a.re + (n.degree : ℝ) - 1) ≤ t ^ (a.re - 1) := by
        rw [show a.re + (n.degree : ℝ) - 1 = (a.re - 1) + n.degree by ring,
          Real.rpow_add ht.1, Real.rpow_natCast]
        exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
          (pow_le_one₀ ht.1.le ht.2.le)
      have h1t_nn : 0 ≤ (1 - t) ^ ((c - a).re - 1) := Real.rpow_nonneg h1t.le _
      gcongr
    calc ∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖
        ≤ ∫ t in Set.Ioo (0 : ℝ) 1,
            ‖∏ i : σ, coeff i (n i)‖ * (t ^ (a.re - 1) * (1 - t) ^ ((c - a).re - 1)) :=
          setIntegral_mono_on (hF_int n).norm (hreal_int.const_mul _) measurableSet_Ioo hnorm_le
      _ = ‖∏ i : σ, coeff i (n i)‖ *
            ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a.re - 1) * (1 - t) ^ ((c - a).re - 1) :=
          integral_const_mul _ _
  have htsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hpointwise : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∑' n : σ →₀ ℕ, F n t) =
        (t : ℂ) ^ (a - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - 1) *
          ∏ i : σ, (1 - z i * (t : ℂ)) ^ (-b i) := by
    intro t ht
    let ft : σ → ℕ → ℂ := fun i k ↦ coeff i k * (t : ℂ) ^ k
    have hft_norm : ∀ i : σ, Summable fun k : ℕ ↦ ‖ft i k‖ := fun i ↦
      (hcoeff_sum i).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
        have htn : ‖(t : ℂ) ^ k‖ ≤ 1 := by
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
          exact pow_le_one₀ ht.1.le ht.2.le
        simpa [ft, norm_mul] using mul_le_of_le_one_right (norm_nonneg _) htn
    have hft_sum : ∀ i : σ, (∑' k : ℕ, ft i k) = (1 - z i * (t : ℂ)) ^ (-b i) := by
      intro i
      have hzt : ‖z i * (t : ℂ)‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
        exact (mul_le_of_le_one_right (norm_nonneg (z i)) ht.2.le).trans_lt (hz i)
      refine ((Complex.hasSum_one_sub_cpow_neg (b i) hzt).congr_fun fun k ↦ ?_).tsum_eq
      dsimp only [ft, coeff]; rw [mul_pow]; ring
    have hprod_ft := (hasSum_prod_finsupp_of_summable_norm ft hft_norm).2.tsum_eq
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hF_eq : ∀ n : σ →₀ ℕ,
        F n t = ((t : ℂ) ^ (a - 1) * ((1 - t : ℝ) : ℂ) ^ (c - a - 1)) * ∏ i : σ, ft i (n i) := by
      intro n
      have hdeg_t : (∏ i : σ, (t : ℂ) ^ n i) = (t : ℂ) ^ n.degree := by
        rw [Finsupp.degree_eq_sum, prod_pow_eq_pow_sum]
      have hprod_split :
          (∏ i : σ, ft i (n i)) = (∏ i : σ, coeff i (n i)) * (t : ℂ) ^ n.degree := by
        simp only [ft, prod_mul_distrib, hdeg_t]
      have hcpow : (t : ℂ) ^ (a - 1) * (t : ℂ) ^ n.degree = (t : ℂ) ^ (a + n.degree - 1) := by
        rw [← Complex.cpow_natCast (t : ℂ) n.degree, ← Complex.cpow_add _ _ ht_ne]; congr 1; ring
      dsimp only [F]
      rw [hprod_split, ← hcpow]; ring
    simp_rw [hF_eq, tsum_mul_left, hprod_ft, hft_sum]
  have hint_eq : (∫ t in Set.Ioo (0 : ℝ) 1, ∑' n : σ →₀ ℕ, F n t) =
      ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (c - a - 1) * ∏ i, (1 - z i * (t : ℂ)) ^ (-b i) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact (setIntegral_congr_fun measurableSet_Ioo hpointwise).trans
      (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by push_cast; rfl)
  rw [hint_eq] at htsum_int
  have hscaled := htsum_int.mul_left (Complex.betaIntegral a (c - a))⁻¹
  have hgamma_eq : Complex.Gamma c / (Complex.Gamma a * Complex.Gamma (c - a)) =
      (Complex.betaIntegral a (c - a))⁻¹ := by
    rw [betaIntegral_eq_gamma_div ha hca, show a + (c - a) = c by ring, inv_div]
  have hhc : ∀ k : ℕ, c + k ≠ 0 := add_natCast_ne_zero_of_re_pos hc_re
  have h_euler_hasSum : HasSum
      (fun n : σ →₀ ℕ ↦ (Complex.betaIntegral a (c - a))⁻¹ * ∫ t in Set.Ioo (0 : ℝ) 1, F n t)
      (lauricellaDEuler a b c z) := by
    rw [lauricellaDEuler_def, hgamma_eq]; exact hscaled
  refine h_euler_hasSum.unique ((hasSum_lauricellaD a b hhc hz).congr_fun fun n ↦ ?_)
  have hFn_int : (∫ t in Set.Ioo (0 : ℝ) 1, F n t) =
      (∏ i : σ, coeff i (n i)) * Complex.betaIntegral (a + n.degree) (c - a) := by
    dsimp only [F]; rw [integral_const_mul]; congr 1
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by push_cast; rfl
  have hpc : (ascPochhammer ℂ n.degree).eval c ≠ 0 := by
    intro h; rw [ascPochhammer_eval_eq_zero_iff] at h
    rcases h with ⟨k, _, hkc⟩; exact hhc k (by linear_combination hkc)
  have hfac_prod : (∏ i : σ, ((n i)! : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (n i).factorial_ne_zero
  have hcoeff_prod : (∏ i : σ, coeff i (n i)) =
      ((∏ i : σ, (ascPochhammer ℂ (n i)).eval (b i)) / ∏ i : σ, ((n i)! : ℂ)) *
        ∏ i : σ, z i ^ n i := by
    simp only [coeff, prod_mul_distrib, prod_div_distrib]
  have h1_prod : (∏ i : σ, (ascPochhammer ℂ (n i)).eval (1 : ℂ)) = ∏ i : σ, ((n i)! : ℂ) :=
    prod_congr rfl fun i _ ↦ by rw [ascPochhammer_eval_one]
  rw [hFn_int, Complex.betaIntegral_add_nat_left ha hca n.degree,
    PaperLib.MvPowerSeries.lauricellaCoeff_def, hcoeff_prod, h1_prod]
  field_simp [hB_ne, hpc, hfac_prod]

/-- Real specialization of the Picard–Lauricella complete Euler integral theorem:
for `0 < a`, `a < c`, and `∀ i, |ξ i| < 1`,
`(lauricellaDEulerReal a b c ξ : ℂ) =`
`lauricellaD (a : ℂ) (fun i ↦ (b i : ℂ)) (c : ℂ) (fun i ↦ (ξ i : ℂ))`. -/
theorem lauricellaDEulerReal_eq_lauricellaD {σ : Type*} [Fintype σ] {a : ℝ} (b : σ → ℝ)
    {c : ℝ} (ha : 0 < a) (hac : a < c) {ξ : σ → ℝ} (hξ : ∀ i, |ξ i| < 1) :
    (lauricellaDEulerReal a b c ξ : ℂ) =
      lauricellaD (a : ℂ) (fun i ↦ (b i : ℂ)) (c : ℂ) (fun i ↦ (ξ i : ℂ)) := by
  have hξ_lt : ∀ i, ξ i < 1 := fun i ↦ lt_of_le_of_lt (le_abs_self (ξ i)) (hξ i)
  have hz : ∀ i, ‖(ξ i : ℂ)‖ < 1 := fun i ↦ by simpa [Complex.norm_real] using hξ i
  rw [← lauricellaDEuler_eq_of_real b ha hac hξ_lt]
  exact lauricellaDEuler_eq_lauricellaD (fun i ↦ (b i : ℂ)) ha hac hz

/-- One-variable specialization of `lauricellaDEulerReal`: for `0 < a < c` and `|x| < 1`,
`lauricellaDEulerReal a ![b₀] c ![x] = ordinaryHypergeometric a b₀ c x`. -/
theorem lauricellaDEulerReal_finOne_eq_ordinaryHypergeometric {a : ℝ} (b₀ : ℝ) {c x : ℝ}
    (ha : 0 < a) (hac : a < c) (hx : |x| < 1) :
    lauricellaDEulerReal a ![b₀] c ![x] = ordinaryHypergeometric a b₀ c x := by
  rw [Real.ordinaryHypergeometric_eq_euler_integral b₀ ha hac hx, lauricellaDEulerReal_def]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp

end CompleteEuler

/-! ### 3. Incomplete Lauricella Euler Integral Identities -/

section IncompleteEuler

private lemma gamma_add_one_div_gamma_mul_gamma_one {a : ℂ} (ha : a ≠ 0)
    (hGa : Complex.Gamma a ≠ 0) :
    Complex.Gamma (a + 1) / (Complex.Gamma a * Complex.Gamma (a + 1 - a)) = a := by
  have ha1 : a + 1 - a = 1 := by ring
  rw [ha1, Complex.Gamma_one, mul_one, Complex.Gamma_add_one a ha]
  field_simp [hGa]

private lemma real_gamma_add_one_div_gamma_mul_gamma_one {a : ℝ} (ha : 0 < a) :
    Real.Gamma (a + 1) / (Real.Gamma a * Real.Gamma (a + 1 - a)) = a := by
  have ha1 : a + 1 - a = 1 := by ring
  rw [ha1, Real.Gamma_one, mul_one, Real.Gamma_add_one ha.ne']
  field_simp [(Real.Gamma_pos_of_pos ha).ne']

/-- Interval integrability on `[0, w]` of the real incomplete Lauricella Euler integrand for
`0 < a`, `0 ≤ w < 1`, and `∀ i, ξ i * w < 1`. -/
theorem intervalIntegrable_incompleteEulerRealIntegrand {σ : Type*} [Fintype σ] {a : ℝ}
    (b : σ → ℝ) (c : ℝ) {w : ℝ} {ξ : σ → ℝ} (ha : 0 < a) (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hξ : ∀ i, ξ i * w < 1) :
    IntervalIntegrable
      (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (c - a - 1) * ∏ i, (1 - ξ i * t) ^ (-b i))
      volume 0 w := by
  rcases hw0.eq_or_lt with rfl | hw_pos
  · exact IntervalIntegrable.refl
  · have h_rpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1)) volume 0 w := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hw0,
        intervalIntegral.integrableOn_Ioo_rpow_iff hw_pos]
      linarith
    have hcont : ContinuousOn
        (fun t : ℝ ↦ (1 - t) ^ (c - a - 1) * ∏ i : σ, (1 - ξ i * t) ^ (-b i))
        (Set.uIcc 0 w) := by
      rw [Set.uIcc_of_le hw0]
      refine ContinuousOn.mul ?_ ?_
      · refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
        exact ContinuousAt.rpow (by fun_prop) (by fun_prop)
          (Or.inl (by linarith [ht.2] : 0 < 1 - t).ne')
      · refine continuousOn_finset_prod fun i _ ↦ ?_
        refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
        have hpos : 0 < 1 - ξ i * t := by
          by_cases hξ0 : ξ i ≤ 0
          · linarith [mul_nonpos_of_nonpos_of_nonneg hξ0 ht.1]
          · linarith [mul_le_mul_of_nonneg_left ht.2 (lt_of_not_ge hξ0).le, hξ i]
        exact ContinuousAt.rpow (by fun_prop) (by fun_prop) (Or.inl hpos.ne')
    exact (h_rpow.mul_continuousOn hcont).congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)

/-- Interval integrability on `[0, 1]` of the rescaled real incomplete Euler integrand for any
real `w < 1`, `0 < a`, and `∀ i, w * ξ i < 1`. -/
theorem intervalIntegrable_rescaledIncompleteEulerRealIntegrand {σ : Type*} [Fintype σ]
    {a : ℝ} (b : σ → ℝ) (c : ℝ) {w : ℝ} {ξ : σ → ℝ} (ha : 0 < a) (hw : w < 1)
    (hξ : ∀ i, w * ξ i < 1) :
    IntervalIntegrable
      (fun s : ℝ ↦ s ^ (a - 1) * (1 - w * s) ^ (c - a - 1) * ∏ i, (1 - (w * ξ i) * s) ^ (-b i))
      volume 0 1 := by
  have hint := intervalIntegrable_lauricellaDEulerRealIntegrand
    (Option.elim' (1 + a - c) b) ha (by linarith : a < a + 1)
    ((Option.forall (p := fun j ↦ Option.elim' w (fun i ↦ w * ξ i) j < 1)).mpr ⟨hw, hξ⟩)
  refine hint.congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [show a + 1 - a - 1 = (0 : ℝ) by ring, Real.rpow_zero, mul_one, Fintype.prod_option,
    Option.elim'_none, Option.elim'_some, show -(1 + a - c) = c - a - 1 by ring]
  ring

/-- **Rescaled `[0, 1]` real incomplete Lauricella Euler integral identity**: valid for any real
`w < 1` (including `w < 0`) and `0 < a`:
`∫ s in 0..1, s^(a - 1) * (1 - w * s)^(c - a - 1) * ∏ i, (1 - (w * ξ i) * s)^(-b i) =`
`(1 / a) * lauricellaDEulerReal a (Option.elim' (1 + a - c) b) (a + 1)`
`(Option.elim' w (fun i ↦ w * ξ i))`. -/
theorem integral_rescaled_incompleteEulerReal_eq_lauricellaDEulerReal {σ : Type*} [Fintype σ]
    {a : ℝ} (b : σ → ℝ) (c : ℝ) (w : ℝ) (ξ : σ → ℝ) (ha : 0 < a) :
    ∫ s in (0 : ℝ)..1,
        s ^ (a - 1) * (1 - w * s) ^ (c - a - 1) * ∏ i, (1 - (w * ξ i) * s) ^ (-b i) =
      (1 / a) *
        lauricellaDEulerReal a (Option.elim' (1 + a - c) b) (a + 1)
          (Option.elim' w (fun i ↦ w * ξ i)) := by
  rw [lauricellaDEulerReal_def, real_gamma_add_one_div_gamma_mul_gamma_one ha]
  have hint_eq :
      (∫ s in (0 : ℝ)..1,
        s ^ (a - 1) * (1 - s) ^ (a + 1 - a - 1) *
          ∏ j : Option σ,
            (1 - Option.elim' w (fun i ↦ w * ξ i) j * s) ^
              (-(Option.elim' (1 + a - c) b j))) =
      ∫ s in (0 : ℝ)..1,
        s ^ (a - 1) * (1 - w * s) ^ (c - a - 1) * ∏ i, (1 - (w * ξ i) * s) ^ (-b i) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [show a + 1 - a - 1 = (0 : ℝ) by ring, Real.rpow_zero, mul_one,
      Fintype.prod_option, Option.elim'_none, Option.elim'_some,
      show -(1 + a - c) = c - a - 1 by ring]
    ring
  rw [hint_eq, ← mul_assoc, one_div, inv_mul_cancel₀ ha.ne', one_mul]

/-- **Incomplete Lauricella Euler integral identity on `[0, w]`** (`Option σ` form):
for `0 < a` and `0 ≤ w`,
`∫ t in 0..w, t^(a - 1) * (1 - t)^(c - a - 1) * ∏ i, (1 - ξ i * t)^(-b i) =`
`(w ^ a / a) * lauricellaDEulerReal a (Option.elim' (1 + a - c) b) (a + 1)`
`(Option.elim' w (fun i ↦ w * ξ i))`. -/
theorem integral_rpow_mul_one_sub_rpow_mul_prod_eq_lauricellaDEulerReal {σ : Type*} [Fintype σ]
    {a : ℝ} (b : σ → ℝ) (c : ℝ) {w : ℝ} (ξ : σ → ℝ) (ha : 0 < a) (hw0 : 0 ≤ w) :
    ∫ t in (0 : ℝ)..w,
        t ^ (a - 1) * (1 - t) ^ (c - a - 1) * ∏ i, (1 - ξ i * t) ^ (-b i) =
      (w ^ a / a) *
        lauricellaDEulerReal a (Option.elim' (1 + a - c) b) (a + 1)
          (Option.elim' w (fun i ↦ w * ξ i)) := by
  rcases hw0.eq_or_lt with rfl | hw_pos
  · simp [Real.zero_rpow ha.ne']
  · have hsub := intervalIntegral.smul_integral_comp_mul_left
      (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (c - a - 1) * ∏ i : σ, (1 - ξ i * t) ^ (-b i))
      w (a := 0) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul] at hsub
    have hpull :
        (∫ s in (0 : ℝ)..1,
          (w * s) ^ (a - 1) * (1 - w * s) ^ (c - a - 1) *
            ∏ i : σ, (1 - ξ i * (w * s)) ^ (-b i)) =
        w ^ (a - 1) *
          ∫ s in (0 : ℝ)..1,
            s ^ (a - 1) * (1 - w * s) ^ (c - a - 1) * ∏ i : σ, (1 - (w * ξ i) * s) ^ (-b i) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [Real.mul_rpow hw_pos.le hs.1]
      have hprod : (∏ i : σ, (1 - ξ i * (w * s)) ^ (-b i)) =
          ∏ i : σ, (1 - (w * ξ i) * s) ^ (-b i) :=
        prod_congr rfl fun i _ ↦ by ring_nf
      rw [hprod]
      ring
    have hwa : w * w ^ (a - 1) = w ^ a := by
      calc w * w ^ (a - 1) = w ^ (1 : ℝ) * w ^ (a - 1) := by rw [Real.rpow_one]
        _ = w ^ (1 + (a - 1)) := (Real.rpow_add hw_pos 1 (a - 1)).symm
        _ = w ^ a := by ring_nf
    rw [← hsub, hpull, ← mul_assoc, hwa,
      integral_rescaled_incompleteEulerReal_eq_lauricellaDEulerReal b c w ξ ha]
    ring

/-- **Incomplete Lauricella Euler integral identity on `[0, w]`** (`Fin.snoc` form):
for `n : ℕ`, `0 < a`, `0 ≤ w`, `b, ξ : Fin n → ℝ`,
`∫ t in 0..w, t^(a - 1) * (1 - t)^(c - a - 1) * ∏ i, (1 - ξ i * t)^(-b i) =`
`(w ^ a / a) * lauricellaDEulerReal a (Fin.snoc b (1 + a - c)) (a + 1)`
`(Fin.snoc (fun i ↦ w * ξ i) w)`. -/
theorem integral_rpow_mul_one_sub_rpow_mul_prod_eq_lauricellaDEulerReal_snoc {n : ℕ}
    {a : ℝ} (b : Fin n → ℝ) (c : ℝ) {w : ℝ} (ξ : Fin n → ℝ) (ha : 0 < a) (hw0 : 0 ≤ w) :
    ∫ t in (0 : ℝ)..w,
        t ^ (a - 1) * (1 - t) ^ (c - a - 1) * ∏ i, (1 - ξ i * t) ^ (-b i) =
      (w ^ a / a) *
        lauricellaDEulerReal a (Fin.snoc b (1 + a - c)) (a + 1)
          (Fin.snoc (fun i ↦ w * ξ i) w) := by
  rw [integral_rpow_mul_one_sub_rpow_mul_prod_eq_lauricellaDEulerReal b c ξ ha hw0]
  congr 1
  simp only [lauricellaDEulerReal_def]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  congr 1
  rw [Fintype.prod_option, Fin.prod_univ_castSucc, mul_comm]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Interval integrability on `[0, 1]` of the rescaled complex incomplete Lauricella Euler
integrand for `0 < a.re`, any real `w < 1`, and `∀ i, (z i).im ≠ 0 ∨ w * (z i).re < 1`. -/
theorem intervalIntegrable_rescaledIncompleteEulerIntegrand {σ : Type*} [Fintype σ] {a : ℂ}
    (b : σ → ℂ) (c : ℂ) {w : ℝ} (hw : w < 1) {z : σ → ℂ} (ha : 0 < a.re)
    (hz : ∀ i, (z i).im ≠ 0 ∨ w * (z i).re < 1) :
    IntervalIntegrable
      (fun s : ℝ ↦
        (s : ℂ) ^ (a - 1) * (1 - (w : ℂ) * (s : ℂ)) ^ (c - a - 1) *
          ∏ i, (1 - ((w : ℂ) * z i) * (s : ℂ)) ^ (-b i))
      volume 0 1 := by
  have hz' : ∀ j : Option σ,
      (Option.elim' (w : ℂ) (fun i ↦ (w : ℂ) * z i) j).im ≠ 0 ∨
        (Option.elim' (w : ℂ) (fun i ↦ (w : ℂ) * z i) j).re < 1 := by
    rw [Option.forall]
    refine ⟨Or.inr (by simpa using hw), fun i ↦ ?_⟩
    rcases hz i with him | hre
    · by_cases hw0 : w = 0
      · right; simp [hw0]
      · left; simp [mul_ne_zero hw0 him]
    · right; simpa using hre
  have hint := intervalIntegrable_lauricellaDEulerIntegrand (Option.elim' (1 + a - c) b)
    (c := a + 1) ha (by rw [Complex.add_re, Complex.one_re]; linarith) hz'
  refine hint.congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [show a + 1 - a - 1 = (0 : ℂ) by ring, Complex.cpow_zero, mul_one,
    Fintype.prod_option, Option.elim'_none, Option.elim'_some,
    show -(1 + a - c) = c - a - 1 by ring]
  ring

/-- **Rescaled `[0, 1]` complex incomplete Lauricella Euler integral identity**: valid for
`0 < a.re`, `b : σ → ℂ`, `c : ℂ`, any `w : ℂ` (in particular any real `w < 1` including
`w < 0`), and `z : σ → ℂ`:
`∫ s in 0..1, s^(a - 1) * (1 - w * s)^(c - a - 1) * ∏ i, (1 - (w * z i) * s)^(-b i) =`
`(1 / a) * lauricellaDEuler a (Option.elim' (1 + a - c) b) (a + 1)`
`(Option.elim' w (fun i ↦ w * z i))`. -/
theorem integral_rescaled_incompleteEuler_eq_lauricellaDEuler {σ : Type*} [Fintype σ]
    {a : ℂ} (b : σ → ℂ) (c w : ℂ) (z : σ → ℂ) (ha : 0 < a.re) :
    ∫ s in (0 : ℝ)..1,
        (s : ℂ) ^ (a - 1) * (1 - w * (s : ℂ)) ^ (c - a - 1) *
          ∏ i, (1 - (w * z i) * (s : ℂ)) ^ (-b i) =
      (1 / a) *
        lauricellaDEuler a (Option.elim' (1 + a - c) b) (a + 1)
          (Option.elim' w (fun i ↦ w * z i)) := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hGa : Complex.Gamma a ≠ 0 := Complex.Gamma_ne_zero (ne_neg_natCast_of_re_pos ha)
  rw [lauricellaDEuler_def, gamma_add_one_div_gamma_mul_gamma_one ha_ne hGa]
  have hint_eq :
      (∫ s in (0 : ℝ)..1,
        (s : ℂ) ^ (a - 1) * (1 - (s : ℂ)) ^ (a + 1 - a - 1) *
          ∏ j : Option σ,
            (1 - Option.elim' w (fun i ↦ w * z i) j * (s : ℂ)) ^
              (-(Option.elim' (1 + a - c) b j))) =
      ∫ s in (0 : ℝ)..1,
        (s : ℂ) ^ (a - 1) * (1 - w * (s : ℂ)) ^ (c - a - 1) *
          ∏ i, (1 - (w * z i) * (s : ℂ)) ^ (-b i) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [show a + 1 - a - 1 = (0 : ℂ) by ring, Complex.cpow_zero, mul_one,
      Fintype.prod_option, Option.elim'_none, Option.elim'_some,
      show -(1 + a - c) = c - a - 1 by ring]
    ring
  rw [hint_eq, ← mul_assoc, one_div, inv_mul_cancel₀ ha_ne, one_mul]

/-- **Complex incomplete Lauricella Euler integral identity on `[0, w]`**: for `0 < a.re` and
`0 ≤ w`,
`∫ t in 0..w, t^(a - 1) * (1 - t)^(c - a - 1) * ∏ i, (1 - z i * t)^(-b i) =`
`(w^a / a) * lauricellaDEuler a (Option.elim' (1 + a - c) b) (a + 1)`
`(Option.elim' w (fun i ↦ w * z i))`. -/
theorem integral_cpow_mul_one_sub_cpow_mul_prod_eq_lauricellaDEuler {σ : Type*} [Fintype σ]
    {a : ℂ} (b : σ → ℂ) (c : ℂ) {w : ℝ} (z : σ → ℂ) (ha : 0 < a.re) (hw0 : 0 ≤ w) :
    ∫ t in (0 : ℝ)..w,
        (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (c - a - 1) * ∏ i, (1 - z i * (t : ℂ)) ^ (-b i) =
      ((w : ℂ) ^ a / a) *
        lauricellaDEuler a (Option.elim' (1 + a - c) b) (a + 1)
          (Option.elim' (w : ℂ) (fun i ↦ (w : ℂ) * z i)) := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  rcases hw0.eq_or_lt with rfl | hw_pos
  · simp [Complex.zero_cpow ha_ne]
  · have hsub := intervalIntegral.smul_integral_comp_mul_left
      (fun t : ℝ ↦
        (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (c - a - 1) * ∏ i : σ, (1 - z i * (t : ℂ)) ^ (-b i))
      w (a := 0) (b := 1)
    rw [mul_zero, mul_one, Complex.real_smul] at hsub
    have hpull :
        (∫ s in (0 : ℝ)..1,
          ((w * s : ℝ) : ℂ) ^ (a - 1) * (1 - ((w * s : ℝ) : ℂ)) ^ (c - a - 1) *
            ∏ i : σ, (1 - z i * ((w * s : ℝ) : ℂ)) ^ (-b i)) =
        (w : ℂ) ^ (a - 1) *
          ∫ s in (0 : ℝ)..1,
            (s : ℂ) ^ (a - 1) * (1 - (w : ℂ) * (s : ℂ)) ^ (c - a - 1) *
              ∏ i : σ, (1 - ((w : ℂ) * z i) * (s : ℂ)) ^ (-b i) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hw_pos.le (s : ℂ) (a - 1)]
      have hprod : (∏ i : σ, (1 - z i * ((w : ℂ) * (s : ℂ))) ^ (-b i)) =
          ∏ i : σ, (1 - ((w : ℂ) * z i) * (s : ℂ)) ^ (-b i) :=
        prod_congr rfl fun i _ ↦ by ring_nf
      rw [hprod]
      ring
    have hwa : (w : ℂ) * (w : ℂ) ^ (a - 1) = (w : ℂ) ^ a := by
      have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
      calc (w : ℂ) * (w : ℂ) ^ (a - 1)
          = (w : ℂ) ^ (1 : ℂ) * (w : ℂ) ^ (a - 1) := by rw [Complex.cpow_one]
        _ = (w : ℂ) ^ (1 + (a - 1)) := (Complex.cpow_add 1 (a - 1) hw_ne).symm
        _ = (w : ℂ) ^ a := by ring_nf
    rw [← hsub, hpull, ← mul_assoc, hwa,
      integral_rescaled_incompleteEuler_eq_lauricellaDEuler b c (w : ℂ) z ha]
    ring

/-- **Real-and-conjugate-pair rescaled `[0, 1]` incomplete Euler integral representation**:
for any real `w < 1` (covering `w < 0` as well as `0 ≤ w < 1`), real `0 < a`, `c : ℝ`, real linear
roots `ξ : σ → ℝ` with `∀ i, w * ξ i < 1`, and non-real conjugate-pair roots `u : τ → ℂ` with
`∀ j, (u j).im ≠ 0`, the real rescaled Euler integral over `[0, 1]` equals `(1 / a)` times
`lauricellaDEuler` with `Option (σ ⊕ τ ⊕ τ)` arguments. -/
theorem integral_rescaled_incompleteEuler_quad_eq_lauricellaDEuler {σ τ : Type*}
    [Fintype σ] [Fintype τ] {a : ℝ} (b : σ → ℝ) (d : τ → ℝ) (c : ℝ) {w : ℝ} (ξ : σ → ℝ)
    {u : τ → ℂ} (ha : 0 < a) (hw : w < 1) (hξ : ∀ i, w * ξ i < 1) (hu : ∀ j, (u j).im ≠ 0) :
    ((∫ s in (0 : ℝ)..1,
        s ^ (a - 1) * (1 - w * s) ^ (c - a - 1) *
          (∏ i : σ, (1 - (w * ξ i) * s) ^ (-b i)) *
          (∏ j : τ, (1 - 2 * w * (u j).re * s + w ^ 2 * Complex.normSq (u j) * s ^ 2) ^
            (-d j)) : ℝ) : ℂ) =
      (1 / (a : ℂ)) *
        lauricellaDEuler (a : ℂ)
          (Option.elim' ((1 + a - c : ℝ) : ℂ)
            (Sum.elim (fun i ↦ (b i : ℂ))
              (Sum.elim (fun j ↦ (d j : ℂ)) (fun j ↦ (d j : ℂ)))))
          ((a : ℂ) + 1)
          (Option.elim' (w : ℂ)
            (Sum.elim (fun i ↦ ((w * ξ i : ℝ) : ℂ))
              (Sum.elim (fun j ↦ (w : ℂ) * u j) (fun j ↦ (w : ℂ) * star (u j))))) := by
  let bC : σ ⊕ τ ⊕ τ → ℂ :=
    Sum.elim (fun i ↦ (b i : ℂ)) (Sum.elim (fun j ↦ (d j : ℂ)) (fun j ↦ (d j : ℂ)))
  let zC : σ ⊕ τ ⊕ τ → ℂ :=
    Sum.elim (fun i ↦ (ξ i : ℂ)) (Sum.elim u (fun j ↦ star (u j)))
  have hreal_to_complex :
      ((∫ s in (0 : ℝ)..1,
        s ^ (a - 1) * (1 - w * s) ^ (c - a - 1) *
          (∏ i : σ, (1 - (w * ξ i) * s) ^ (-b i)) *
          (∏ j : τ, (1 - 2 * w * (u j).re * s + w ^ 2 * Complex.normSq (u j) * s ^ 2) ^
            (-d j)) : ℝ) : ℂ) =
      ∫ s in (0 : ℝ)..1,
        (s : ℂ) ^ ((a : ℂ) - 1) * (1 - (w : ℂ) * (s : ℂ)) ^ (((c : ℂ) - (a : ℂ) - 1)) *
          ∏ j : σ ⊕ τ ⊕ τ, (1 - ((w : ℂ) * zC j) * (s : ℂ)) ^ (-bC j) := by
    have hint_real : IntervalIntegrable
        (fun s : ℝ ↦
          s ^ (a - 1) * (1 - w * s) ^ (c - a - 1) *
            (∏ i : σ, (1 - (w * ξ i) * s) ^ (-b i)) *
            ∏ j : τ,
              (1 - 2 * w * (u j).re * s + w ^ 2 * Complex.normSq (u j) * s ^ 2) ^ (-d j))
        volume 0 1 := by
      have h1 := intervalIntegrable_rescaledIncompleteEulerRealIntegrand b c ha hw hξ
      have h2 : ContinuousOn
          (fun s : ℝ ↦
            ∏ j : τ,
              (1 - 2 * w * (u j).re * s + w ^ 2 * Complex.normSq (u j) * s ^ 2) ^ (-d j))
          (Set.uIcc 0 1) := by
        refine continuousOn_finset_prod fun j _ ↦ ?_
        refine continuousOn_of_forall_continuousAt fun s _ ↦ ?_
        have hpos : 0 < 1 - 2 * w * (u j).re * s + w ^ 2 * Complex.normSq (u j) * s ^ 2 := by
          have him : (1 - (w : ℂ) * u j * (s : ℂ)).im = -(w * (u j).im * s) := by simp
          have hnormSq : Complex.normSq (1 - (w : ℂ) * u j * (s : ℂ)) =
              1 - 2 * w * (u j).re * s + w ^ 2 * Complex.normSq (u j) * s ^ 2 := by
            simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
              Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im]
            ring
          rw [← hnormSq, Complex.normSq_pos]
          by_cases hws0 : w * s = 0
          · have h1u : 1 - (w : ℂ) * u j * (s : ℂ) = 1 := by
              have hwsC : (w : ℂ) * (s : ℂ) = 0 := by exact_mod_cast hws0
              calc 1 - (w : ℂ) * u j * (s : ℂ)
                  = 1 - u j * ((w : ℂ) * (s : ℂ)) := by ring
                _ = 1 := by rw [hwsC, mul_zero, sub_zero]
            rw [h1u]; exact one_ne_zero
          · intro hz0
            have him0 : (1 - (w : ℂ) * u j * (s : ℂ)).im = 0 := by rw [hz0]; simp
            rw [him] at him0
            exact (mul_ne_zero hws0 (hu j)) (by linarith)
        exact ContinuousAt.rpow (by fun_prop) (by fun_prop) (Or.inl hpos.ne')
      exact h1.mul_continuousOn h2
    have h_ofReal :
        ((∫ s in (0 : ℝ)..1,
          s ^ (a - 1) * (1 - w * s) ^ (c - a - 1) *
            (∏ i : σ, (1 - (w * ξ i) * s) ^ (-b i)) *
            ∏ j : τ,
              (1 - 2 * w * (u j).re * s + w ^ 2 * Complex.normSq (u j) * s ^ 2) ^
                (-d j) : ℝ) : ℂ) =
        ∫ s in (0 : ℝ)..1,
          ((s ^ (a - 1) * (1 - w * s) ^ (c - a - 1) *
            (∏ i : σ, (1 - (w * ξ i) * s) ^ (-b i)) *
            ∏ j : τ,
              (1 - 2 * w * (u j).re * s + w ^ 2 * Complex.normSq (u j) * s ^ 2) ^
                (-d j) : ℝ) : ℂ) := by
      simpa [Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.intervalIntegral_comp_comm hint_real).symm
    rw [h_ofReal]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have hws : 0 ≤ 1 - w * s := (one_sub_real_mul_pos hw hs0 hs1).le
    have hprod_lin :
        ((∏ i : σ, (1 - (w * ξ i) * s) ^ (-b i) : ℝ) : ℂ) =
          ∏ i : σ, (1 - ((w : ℂ) * (ξ i : ℂ)) * (s : ℂ)) ^ (-(b i : ℂ)) := by
      rw [Complex.ofReal_prod]
      refine prod_congr rfl fun i _ ↦ ?_
      have hpos : 0 ≤ 1 - (w * ξ i) * s := (one_sub_real_mul_pos (hξ i) hs0 hs1).le
      rw [show (1 - ((w : ℂ) * (ξ i : ℂ)) * (s : ℂ)) = ((1 - (w * ξ i) * s : ℝ) : ℂ) by
          push_cast; rfl,
        show (-(b i : ℂ)) = ((-b i : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_cpow hpos (-b i)]
    have hprod_quad :
        ((∏ j : τ, (1 - 2 * w * (u j).re * s + w ^ 2 * Complex.normSq (u j) * s ^ 2) ^
            (-d j) : ℝ) : ℂ) =
          (∏ j : τ, (1 - ((w : ℂ) * u j) * (s : ℂ)) ^ (-(d j : ℂ))) *
            ∏ j : τ, (1 - ((w : ℂ) * star (u j)) * (s : ℂ)) ^ (-(d j : ℂ)) := by
      rw [Complex.ofReal_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ ↦ ?_
      by_cases hw0 : w = 0
      · simp [hw0]
      · have hwuj_im : ((w : ℂ) * u j).im ≠ 0 := by simp [mul_ne_zero hw0 (hu j)]
        have hcp := (lauricellaDEuler_conj_pair hwuj_im (-d j) s).symm
        have hre : ((w : ℂ) * u j).re = w * (u j).re := by simp
        have hnsq : Complex.normSq ((w : ℂ) * u j) = w ^ 2 * Complex.normSq (u j) := by
          rw [map_mul, Complex.normSq_ofReal, sq]
        have hstar : star ((w : ℂ) * u j) = (w : ℂ) * star (u j) := by
          simp [mul_comm]
        rw [hre, hnsq, hstar, ← show (-(d j : ℂ)) = ((-d j : ℝ) : ℂ) by push_cast; rfl] at hcp
        simpa [mul_assoc] using hcp
    have hsum_prod : (∏ j : σ ⊕ τ ⊕ τ, (1 - ((w : ℂ) * zC j) * (s : ℂ)) ^ (-bC j)) =
        (∏ i : σ, (1 - ((w : ℂ) * (ξ i : ℂ)) * (s : ℂ)) ^ (-(b i : ℂ))) *
          ((∏ j : τ, (1 - ((w : ℂ) * u j) * (s : ℂ)) ^ (-(d j : ℂ))) *
            ∏ j : τ, (1 - ((w : ℂ) * star (u j)) * (s : ℂ)) ^ (-(d j : ℂ))) := by
      simp only [bC, zC, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [hsum_prod, ← hprod_quad, ← hprod_lin, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_mul,
      show ((a : ℂ) - 1) = ((a - 1 : ℝ) : ℂ) by push_cast; rfl,
      show ((c : ℂ) - (a : ℂ) - 1) = ((c - a - 1 : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (w : ℂ) * (s : ℂ)) = ((1 - w * s : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow hs0 (a - 1), Complex.ofReal_cpow hws (c - a - 1)]
    ring
  rw [hreal_to_complex,
    integral_rescaled_incompleteEuler_eq_lauricellaDEuler bC (c : ℂ) (w : ℂ) zC ha]
  have hcomp_b : Option.elim' ((1 + a - c : ℝ) : ℂ)
      (Sum.elim (fun i ↦ (b i : ℂ)) (Sum.elim (fun j ↦ (d j : ℂ)) (fun j ↦ (d j : ℂ)))) =
      Option.elim' (1 + (a : ℂ) - (c : ℂ)) bC := by
    ext x; cases x <;> simp [bC]
  have hcomp_z : Option.elim' (w : ℂ)
      (Sum.elim (fun i ↦ ((w * ξ i : ℝ) : ℂ))
        (Sum.elim (fun j ↦ (w : ℂ) * u j) (fun j ↦ (w : ℂ) * star (u j)))) =
      Option.elim' (w : ℂ) (fun j ↦ (w : ℂ) * zC j) := by
    ext x
    cases x with
    | none => rfl
    | some j =>
      rcases j with i | j
      · simp [zC]
      · rcases j with j | j <;> simp [zC]
  rw [hcomp_b, hcomp_z]

end IncompleteEuler

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete evaluation witness: at `a = 1`, `b = ![2]`, `c = 2`, `ξ = ![1 / 2]`, both
`lauricellaDEulerReal` and `lauricellaD` evaluate to `2`. -/
theorem lauricellaDEulerReal_finOne_witness :
    lauricellaDEulerReal 1 ![2] 2 ![1 / 2] = 2 ∧
      lauricellaD 1 ![2] 2 ![1 / 2] = 2 := by
  have h_eu : lauricellaDEulerReal 1 ![2] 2 ![1 / 2] = 2 := by
    rw [lauricellaDEulerReal_finOne_eq_ordinaryHypergeometric 2 one_pos (by norm_num)
      (by norm_num), ordinaryHypergeometric_eq_tsum]
    have hterm : ∀ n : ℕ,
        ((n !⁻¹ : ℝ) * (ascPochhammer ℝ n).eval 1 * (ascPochhammer ℝ n).eval 2 *
          ((ascPochhammer ℝ n).eval 2)⁻¹) • (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
      intro n
      have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have h2_ne : (ascPochhammer ℝ n).eval (2 : ℝ) ≠ 0 :=
        (ascPochhammer_pos n 2 (by norm_num)).ne'
      simp only [smul_eq_mul, ascPochhammer_eval_one]
      field_simp [hn_ne, h2_ne]
    simp_rw [hterm]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  refine ⟨h_eu, ?_⟩
  have heq := lauricellaDEulerReal_eq_lauricellaD (![2] : Fin 1 → ℝ) (a := 1) (c := 2)
    (ξ := ![1 / 2]) one_pos (by norm_num)
    (fun i ↦ by fin_cases i; norm_num [Matrix.cons_val_zero])
  have hb : (fun i : Fin 1 ↦ ((![2] : Fin 1 → ℝ) i : ℂ)) = ![2] := by
    ext i; fin_cases i; rfl
  have hξ : (fun i : Fin 1 ↦ ((![1 / 2] : Fin 1 → ℝ) i : ℂ)) = ![1 / 2] := by
    ext i; fin_cases i; norm_num
  rw [hb, hξ, h_eu] at heq
  simpa using heq.symm

/-- Non-vacuity witness for the `[0, w]` incomplete Euler integral over `Option Empty`:
for `a = 1`, `c = 3`, `w = 1 / 2`, both sides equal `3 / 8`. -/
theorem incompleteEulerReal_optionEmpty_witness :
    (∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((3 : ℝ) - 1 - 1) *
          ∏ i : Empty, (1 - Empty.elim i * t) ^ (-(Empty.elim i : ℝ))) = 3 / 8 ∧
      ((1 / 2 : ℝ) ^ (1 : ℝ) / 1) *
        lauricellaDEulerReal 1 (Option.elim' (1 + 1 - 3) Empty.elim) (1 + 1)
          (Option.elim' (1 / 2) (fun i ↦ (1 / 2 : ℝ) * Empty.elim i)) = 3 / 8 := by
  have hint :
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((3 : ℝ) - 1 - 1) *
          ∏ i : Empty, (1 - Empty.elim i * t) ^ (-(Empty.elim i : ℝ))) = 3 / 8 := by
    have hcongr :
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ),
          t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((3 : ℝ) - 1 - 1) *
            ∏ i : Empty, (1 - Empty.elim i * t) ^ (-(Empty.elim i : ℝ))) =
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [show (3 : ℝ) - 1 - 1 = 1 by norm_num]
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
    norm_num
  have hid := integral_rpow_mul_one_sub_rpow_mul_prod_eq_lauricellaDEulerReal
    (σ := Empty) (a := 1) Empty.elim 3 (w := 1 / 2) Empty.elim one_pos (by norm_num)
  exact ⟨hint, hid.symm.trans hint⟩

/-- Non-vacuity witness for the rescaled `[0, 1]` identity at negative `w = -1 < 0`:
for `a = 1`, `c = 3`, `σ = Empty`, `w = -1`, both sides equal `3 / 2`. -/
theorem incompleteEulerReal_neg_arg_witness :
    (∫ s in (0 : ℝ)..1,
        s ^ ((1 : ℝ) - 1) * (1 - (-1 : ℝ) * s) ^ ((3 : ℝ) - 1 - 1) *
          ∏ i : Empty, (1 - ((-1 : ℝ) * Empty.elim i) * s) ^ (-(Empty.elim i : ℝ))) =
        3 / 2 ∧
      (1 / (1 : ℝ)) *
        lauricellaDEulerReal 1 (Option.elim' (1 + 1 - 3) Empty.elim) (1 + 1)
          (Option.elim' (-1) (fun i ↦ (-1 : ℝ) * Empty.elim i)) = 3 / 2 := by
  have hint :
      (∫ s in (0 : ℝ)..1,
        s ^ ((1 : ℝ) - 1) * (1 - (-1 : ℝ) * s) ^ ((3 : ℝ) - 1 - 1) *
          ∏ i : Empty, (1 - ((-1 : ℝ) * Empty.elim i) * s) ^ (-(Empty.elim i : ℝ))) =
        3 / 2 := by
    have hcongr :
        (∫ s in (0 : ℝ)..1,
          s ^ ((1 : ℝ) - 1) * (1 - (-1 : ℝ) * s) ^ ((3 : ℝ) - 1 - 1) *
            ∏ i : Empty, (1 - ((-1 : ℝ) * Empty.elim i) * s) ^ (-(Empty.elim i : ℝ))) =
        ∫ s in (0 : ℝ)..1, (1 + s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [show (3 : ℝ) - 1 - 1 = 1 by norm_num]
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
    norm_num
  have hid := integral_rescaled_incompleteEulerReal_eq_lauricellaDEulerReal
    (σ := Empty) (a := 1) Empty.elim 3 (-1) Empty.elim one_pos
  exact ⟨hint, hid.symm.trans hint⟩

/-- Boundary sharpness witness at `a = 0`: the real Euler integrand at
`(a, b, c, ξ) = (0, ![1], 1, ![0])` reduces to `t⁻¹` and fails to be interval integrable on
`[0, 1]`. -/
theorem not_intervalIntegrable_lauricellaDEulerReal_a_zero :
    ¬ IntervalIntegrable
      (fun t : ℝ ↦ t ^ ((0 : ℝ) - 1) * (1 - t) ^ ((1 : ℝ) - 0 - 1) *
        ∏ i : Fin 1, (1 - (![0] : Fin 1 → ℝ) i * t) ^ (-(![1] : Fin 1 → ℝ) i))
      volume 0 1 := by
  intro hint
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hint
  have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume :=
    hint.congr_fun (fun t _ ↦ by simp) measurableSet_Ioo
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hrpow
  linarith

/-- Boundary sharpness witness at `ξ₀ = 1`: at `(a, b, c, ξ) = (1, ![1], 2, ![1])`, the Euler
integrand reduces to `(1 - t)⁻¹` and is not interval integrable on `[0, 1]`, and the complex
Lauricella `F_D` series fails to be summable. -/
theorem not_integrable_and_not_summable_lauricellaD_boundary_one :
    (¬ IntervalIntegrable
      (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((2 : ℝ) - 1 - 1) *
        ∏ i : Fin 1, (1 - (![1] : Fin 1 → ℝ) i * t) ^ (-(![1] : Fin 1 → ℝ) i))
      volume 0 1) ∧
    (¬ Summable fun n : Fin 1 →₀ ℕ ↦
      PaperLib.MvPowerSeries.lauricellaCoeff (1 : ℂ) ![1] 2 n *
        ∏ i : Fin 1, (![1] : Fin 1 → ℂ) i ^ n i) := by
  constructor
  · intro hint
    have hcongr : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-1 : ℝ)) volume 0 1 :=
      hint.congr_ae (Filter.Eventually.of_forall fun t ↦ by
        simp [show (2 : ℝ) - 1 - 1 = 0 by norm_num])
    have hsub : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 : ℝ)) volume 0 1 := by
      simpa using (hcongr.comp_sub_left 1).symm
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
      intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hsub
    linarith
  · intro hsum
    have hinj : Function.Injective (Finsupp.single (0 : Fin 1) : ℕ → Fin 1 →₀ ℕ) :=
      fun m₁ m₂ h ↦ by simpa using Finsupp.ext_iff.mp h 0
    have hsum1 : Summable fun m : ℕ ↦
        PaperLib.MvPowerSeries.lauricellaCoeff (1 : ℂ) ![1] 2 (Finsupp.single 0 m) *
          ∏ i : Fin 1, (![1] : Fin 1 → ℂ) i ^ (Finsupp.single 0 m) i :=
      hsum.comp_injective hinj
    have hterm : (fun m : ℕ ↦
        PaperLib.MvPowerSeries.lauricellaCoeff (1 : ℂ) ![1] 2 (Finsupp.single 0 m) *
          ∏ i : Fin 1, (![1] : Fin 1 → ℂ) i ^ (Finsupp.single 0 m) i) =
        fun m : ℕ ↦ (((m : ℝ) + 1)⁻¹ : ℂ) := by
      funext m
      rw [PaperLib.MvPowerSeries.lauricellaCoeff_finOne_eq_ordinaryHypergeometricCoefficient]
      have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have h2m : (ascPochhammer ℂ m).eval (2 : ℂ) = ((m + 1)! : ℂ) := by
        have h1 : (ascPochhammer ℂ (m + 1)).eval (1 : ℂ) =
            (1 : ℂ) * (ascPochhammer ℂ m).eval ((1 : ℂ) + 1) := by
          have hX : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
          rw [ascPochhammer_succ_left, eval_mul, eval_X, hX, ascPochhammer_eval_comp]
          simp
        rw [ascPochhammer_eval_one, one_mul, show (1 : ℂ) + 1 = 2 by norm_num] at h1
        exact h1.symm
      simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one, h2m,
        Fin.prod_univ_one, Finsupp.single_eq_same, Matrix.cons_val_zero, one_pow, mul_one,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hm1_ne : ((m : ℂ) + 1) ≠ 0 := by
        intro h
        have hre : (m : ℝ) + 1 = 0 := by simpa using congrArg Complex.re h
        linarith [Nat.cast_nonneg (α := ℝ) m]
      field_simp [hm_ne, hm1_ne]
      push_cast
      rfl
    rw [hterm] at hsum1
    have hreal_sum : Summable fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ :=
      (Complex.reCLM.summable hsum1).congr fun m ↦ by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_inv,
          Complex.reCLM_apply, Complex.ofReal_re]
    have hharm : Summable fun m : ℕ ↦ ((m : ℝ))⁻¹ :=
      (summable_nat_add_iff 1).mp (hreal_sum.congr fun m ↦ by push_cast; rfl)
    exact Real.not_summable_natCast_inv hharm

end Witnesses

end Hypergeometric

end
